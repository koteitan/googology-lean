import Googology.Trans.BMS.BMS.ZeroRow
import Googology.Goals.Basic
import Googology.Cofinal
import Googology.Trans.DBMS.BMS.LexReachThree
import Googology.Trans.BMS.ExBuchholz.PSS.Rank

/-!
# Dictionary order on standard BMS and DBMS matrices of arbitrary height

The arguments use the dictionary order of lists of columns. The only
difference between the two systems is the sequence of generators.
-/

namespace Googology.Trans.MatrixOrders

open Googology.Trans.BMS Googology.Trans.DBMS Googology.Trans.PSS
open Ordinal Relation
abbrev Matrix := List (List ℕ)

/-- A collection closed under expansion, all of whose pairs have a common ancestor. -/
structure Domain (r : ℕ) (P : Matrix → Prop) : Prop where
  valid : ∀ a, P a → Valid r a
  closed : ∀ a, P a → ∀ n, P (expandRL (r + 1) n a)
  ancestor : ∀ a b, P a → P b → ∃ c, Valid r c ∧
    ReflTransGen (CStep r) c a ∧ ReflTransGen (CStep r) c b

variable {r : ℕ} {P : Matrix → Prop}
namespace Domain

variable (d : Domain r P)
include d

theorem reach {a b} (ha : P a) (hb : P b) :
    ReflTransGen (CStep r) a b ↔ b ≤ a := by
  refine ⟨rt_lex_le (d.valid _ ha), fun h => ?_⟩
  obtain ⟨c, hv, hca, hcb⟩ := d.ancestor a b ha hb
  rcases rt_total_of_rt hv hca hcb with p | p
  · exact p
  · rw [le_antisymm h (rt_lex_le (d.valid _ hb) p)]

theorem strict {a b} (ha : P a) (hb : P b) (h : a < b) : rkL r a < rkL r b := by
  have w := (d.reach hb ha).mpr h.le
  rcases w.cases_head with e | ⟨_, ⟨k, rfl⟩, p⟩
  · exact absurd e h.ne.symm
  have hn : b ≠ [] := fun he => List.not_lt_nil _ (he ▸ h)
  exact lt_of_le_of_lt (rkL_le_of_rt (valid_expandRL (d.valid _ hb) k) p).1
    (rkL_lt (d.valid _ hb) hn k)

theorem order (a b : Subtype P) : a < b ↔ rkL r a.1 < rkL r b.1 := by
  refine ⟨d.strict a.2 b.2, fun h => ?_⟩
  rcases lt_trichotomy a b with h' | h' | h'
  · exact h'
  · subst b; exact False.elim (lt_irrefl _ h)
  · exact False.elim (lt_asymm h (d.strict b.2 a.2 h'))

theorem inj : Function.Injective (fun a : Subtype P => rkL r a.1) :=
  injective_of_iff _ _ lt_trichotomy d.order

theorem wo : IsWellOrder (Subtype P) (· < ·) :=
  isWellOrder_of_iff _ _ d.inj d.order

theorem initial (a : Subtype P) (β : Ordinal.{0}) (h : β < rkL r a.1) :
    ∃ b : Subtype P, rkL r b.1 = β := by
  induction a using WellFounded.induction d.wo.wf with
  | h a ih =>
    have hn : a.1 ≠ [] := by
      intro e
      rw [e, rkL_nil] at h
      exact not_lt_of_ge zero_le h
    rw [rkL_step (d.valid _ a.2) hn] at h
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp h
    let b : Subtype P := ⟨_, d.closed _ a.2 k⟩
    have hb : b < a := (d.order _ _).mpr (rkL_lt (d.valid _ a.2) hn k)
    rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hk) with hl | he
    · exact ih b hb hl
    · exact ⟨b, he.symm⟩

theorem typein_eq (a : Subtype P) :
    @Ordinal.typein (Subtype P) (· < ·) d.wo a = rkL r a.1 := by
  letI := d.wo
  exact typein_eq_of_iff _ _ d.inj d.order d.initial a

end Domain

open BM4 Pat Googology.Notation.DBMS

def BStd (r : ℕ) (a : Matrix) : Prop :=
  ∃ A : Arr (r + 1), Std (r + 1) A ∧ entriesR A = a

abbrev diag (r n : ℕ) := ((bmsLStd r).gen n).1
abbrev ddiag (r n : ℕ) := ((dbmsLStd r).gen n).1

theorem b_valid (a : Matrix) (ha : BStd r a) : Valid r a := by
  obtain ⟨A, _, rfl⟩ := ha
  exact entriesR_col_len A

theorem reaches_b {a : Matrix} (ha : BStd r a) :
    ∃ n, ReflTransGen (CStep r) (diag r n) a := by
  obtain ⟨A, h, rfl⟩ := ha
  induction h with
  | init n => rw [entriesR_stair]; exact ⟨n, .refl⟩
  | step k _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.tail ⟨k, entriesR_expand (Nat.succ_pos r) _ _⟩⟩

theorem reaches_d {a : Matrix} (ha : DStdL r a) :
    ∃ n, ReflTransGen (CStep r) (ddiag r n) a := by
  obtain ⟨A, h, rfl⟩ := ha
  induction h with
  | init n => rw [entriesR_dstair]; exact ⟨n, .refl⟩
  | step k _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.tail ⟨k, entriesR_expand (Nat.succ_pos r) _ _⟩⟩

theorem gen_chain (f : ℕ → List ℕ)
    (hv : ∀ k, Valid r ((List.range (k+1)).map f)) {m n : ℕ} (h : m ≤ n) :
    ReflTransGen (CStep r) ((List.range (n+1)).map f) ((List.range (m+1)).map f) := by
  induction h with
  | refl => exact .refl
  | @step k _ ih =>
    have step := rt_prefix ((List.range (k+1)).map f) [f (k+1)] (r := r)
    rw [List.range_succ (n := k+1), List.map_append, List.map_singleton]
    exact (step (by simpa only [List.range_succ (n := k+1), List.map_append,
      List.map_singleton] using hv (k+1))).trans ih

theorem b_domain (r : ℕ) : Domain r (BStd r) where
  valid := b_valid
  closed a ha n := bmsL_step_ok ⟨a, ha⟩ n
  ancestor a b ha hb := by
    obtain ⟨m, hm⟩ := reaches_b ha
    obtain ⟨n, hn⟩ := reaches_b hb
    have hv (k : ℕ) : Valid r (diag r k) := b_valid _ ((bmsLStd r).gen k).2
    have gen {u v : ℕ} (h : u ≤ v) := gen_chain (fun i => List.replicate (r+1) i) (r := r) hv h
    exact ⟨_, hv (max m n), (gen (le_max_left m n)).trans hm,
      (gen (le_max_right m n)).trans hn⟩

theorem d_domain (r : ℕ) : Domain r (DStdL r) where
  valid a ha := valid_of_state (r := r) ⟨a, ha⟩
  closed a ha n := dbmsL_step_ok ⟨a, ha⟩ n
  ancestor a b ha hb := by
    obtain ⟨m, hm⟩ := reaches_d ha
    obtain ⟨n, hn⟩ := reaches_d hb
    have hv (k : ℕ) : Valid r (ddiag r k) := valid_of_state ((dbmsLStd r).gen k)
    have gen {u v : ℕ} (h : u ≤ v) := gen_chain (fun i => (List.range (r+1)).map (fun k => i-k)) (r := r) hv h
    exact ⟨_, hv (max m n), (gen (le_max_left m n)).trans hm,
      (gen (le_max_right m n)).trans hn⟩

theorem c_domain (r : ℕ) : Domain r (CReach r) where
  valid _ ha := ha.valid
  closed _ ha n := .step n ha
  ancestor a b ha hb := by
    obtain ⟨m, hm⟩ := ha.exists_rt
    obtain ⟨n, hn⟩ := hb.exists_rt
    exact ⟨_, valid_cgen r (max m n), (rt_cgen_of_le r (le_max_left m n)).trans hm,
      (rt_cgen_of_le r (le_max_right m n)).trans hn⟩

theorem content_injective (r : ℕ) : RkInj r := by
  intro a b ha hb he
  exact congrArg Subtype.val ((c_domain r).inj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)

/-- The order type of the lexicographic predecessors, defined independently
of the expansion rank. -/
noncomputable def value (d : Domain r P) (a : Subtype P) : Ordinal.{0} :=
  @Ordinal.typein (Subtype P) (· < ·) d.wo a

noncomputable def height (d : Domain r P) : Ordinal.{0} :=
  @Ordinal.type (Subtype P) (· < ·) d.wo

theorem range_value (d : Domain r P) : Set.range (value d) = Set.Iio (height d) := by
  letI := d.wo
  ext β
  exact Ordinal.mem_range_typein_iff (α := Subtype P) (· < ·)

def bmsStep (r : ℕ) : StepHom (bmsL r) (bmsAllL r) where
  map := (bmsLSim r).map
  reindex := id
  map_step := fun _ _ => rfl
  map_halted := fun _ h => h

theorem rank_bmsL (r : ℕ) (a : (bmsL r).State) :
    Rewrite.rank (bmsL_wf r) a = rkL r a.1 := by
  haveI : IsWellFounded (bmsL r).State (bmsL r).Rel := ⟨bmsL_wf r⟩
  haveI : IsWellFounded (bmsAllL r).State (bmsAllL r).Rel := ⟨bmsAllL_wf r⟩
  rw [Rewrite.rank_def, show rkL r a.1 = rkL r ((bmsStep r).map a).1 from rfl,
    rkL_eq ((bmsStep r).map a)]
  exact ((bmsStep r).rank_map (fun k => ⟨k, rfl⟩) (fun _ => Iff.rfl) a).symm

/-- Read the columns right to left. A zero in row zero closes the current
block. All other columns belong to the content of the block. -/
def split : Matrix → Matrix × List Matrix
  | [] => ([], [])
  | c :: cs =>
    let t := split cs
    match c with
    | (n+1) :: v => ((n :: v) :: t.1, t.2)
    | _ => ([], t.1 :: t.2)

theorem split_up {M : Matrix} (hv : Valid r M) (cs : Matrix) :
    split (M.map up0 ++ cs) = (M ++ (split cs).1, (split cs).2) := by
  induction M with
  | nil => simp
  | cons c m ih =>
    have e := ih (fun v h => hv v (by simp [h]))
    cases c with
    | nil => have := hv [] (by simp); simp at this
    | cons a l =>
      rw [List.map_cons, List.cons_append, show up0 (a :: l) = (a+1) :: l by rfl, split, e]
      rfl

theorem split_blocks (ms : List Matrix) (h : ∀ m ∈ ms, Valid r m) :
    split (blocksR r ms) = ([], ms) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [blocksR_cons, blkR, List.cons_append, zcol, List.replicate_succ, split, split_up (h m (by simp)),
      ih (fun x hx => h x (by simp [hx]))]
    all_goals simp

def term (a : (dbmsL r).State) : List Matrix := (split a.1).2

theorem term_spec (a : (dbmsL r).State) : DLex r (term a) ∧ a.1 = blocksR r (term a) := by
  obtain ⟨ms, hm, e⟩ := (dstdL_iff_dlex r _).mp a.2
  have t : term a = ms := by
    rw [term, e, split_blocks ms (fun m h => (hm.1 m h).valid)]
  rw [t]
  exact ⟨hm, e⟩

/-- The exponent notation is the dictionary order of standard contents. -/
noncomputable def exponent (r : ℕ) (m : Matrix) : Ordinal.{0} := by
  classical
  exact if h : CReach r m then value (c_domain r) ⟨m,h⟩ else 0

theorem exponent_eq {m : Matrix} (hm : CReach r m) : exponent r m = rkL r m := by
  rw [exponent, dif_pos hm]
  exact (c_domain r).typein_eq ⟨m, hm⟩

noncomputable def dbmsValue (r : ℕ) (a : (dbmsL r).State) : Ordinal.{0} :=
  oSum ((term a).map (exponent r))

theorem dbms_eq (a : (dbmsL r).State) : dbmsValue r a = rkL r a.1 := by
  obtain ⟨h, e⟩ := term_spec a
  unfold dbmsValue
  conv_rhs => rw [e, rkL_blocksR r h.1]
  exact congrArg oSum (List.map_congr_left (fun m hm => exponent_eq (h.1 m hm)))

theorem content_range (r : ℕ) (β : Ordinal.{0}) :
    β < height (c_domain r) ↔ ∃ m, CReach r m ∧ rkL r m = β := by
  change β ∈ Set.Iio (height (c_domain r)) ↔ _
  rw [← range_value]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, m.2, ((c_domain r).typein_eq m).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, (c_domain r).typein_eq ⟨m, hm⟩⟩

theorem dbms_range (r : ℕ) :
    Set.range (dbmsValue r) = Set.Iio (ω ^ height (c_domain r)) := by
  ext β
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨h, e⟩ := term_spec a
    obtain ⟨n, hn⟩ := exists_gen_above h.1
    rw [← e, ← rank_dbmsL_eq_rkL r (genL r n), rank_genL_eq] at hn
    rw [dbms_eq]
    exact lt_trans hn ((opow_lt_opow_iff_right one_lt_omega0).mpr
      ((content_range r _).mpr ⟨_, .gen n, rfl⟩))
  · intro h
    have hp := (content_range r _).mpr ⟨_, .gen 0, rfl⟩
    have hne := (lt_of_le_of_lt zero_le hp).ne'
    obtain ⟨m, hm, he⟩ := (content_range r _).mp (lt_log_of_lt_opow hne h)
    obtain ⟨n, hn⟩ := hm.exists_lt_cgen
    rw [he] at hn
    have hb := lt_opow_of_log_lt one_lt_omega0 hn
    rw [← rank_genL_eq, rank_dbmsL_eq_rkL] at hb
    obtain ⟨a, ha⟩ := (d_domain r).initial (genL r n) β hb
    exact ⟨a, (dbms_eq a).trans ha⟩

theorem dbms_order (r : ℕ) (a b : (dbmsL r).State) :
    a.1 < b.1 ↔ dbmsValue r a < dbmsValue r b := by
  rw [dbms_eq, dbms_eq]
  exact (d_domain r).order a b

theorem dbms_rank (r : ℕ) (a : (dbmsL r).State) :
    dbmsValue r a = Rewrite.rank (dbmsL_wf r) a := by
  rw [dbms_eq, rank_dbmsL_eq_rkL]

/-- The expansion rank on all states gives the same benchmark for evaluating
a candidate on a system whose states are already the standard forms. -/
@[macro_inline] def ordRecord {I : Type} (sys : I → Rewrite) (std : (i : I) → (sys i).Std)
    (allStd : ∀ i a, (std i).Standard a)
    (o : (i : I) → (sys i).State → Ordinal.{0})
    (bound : I → Ordinal.{0})
    (ord : (i : I) → (sys i).State → (sys i).State → Prop)
    (wf : ∀ i, (sys i).WF)
    (hrank : ∀ i a, o i a = Rewrite.rank (wf i) a)
    (hinj : ∀ i, Function.Injective (o i))
    (hsurj : ∀ i, Set.range (o i) = Set.Iio (bound i))
    (hord : ∀ i a b, ord i a b ↔ o i a < o i b)
    (en ja : String) :
    OrdGoals sys std o (fun i => Set.Iio (bound i)) ord where
  labelEn := en
  labelJa := ja
  injective := .proved fun i _ _ _ _ h => hinj i h
  surjective := .proved fun i => by
    rw [← hsurj i]
    ext β
    exact ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, allStd i a, e⟩⟩
  decreasing := .proved fun i a b _ _ h => by
    rw [hrank, hrank]
    exact (Rewrite.rankEval (wf i)).val_lt a b h
  cofinal := .proved fun i a _ β h => by
    letI : IsWellFounded (sys i).State (sys i).Rel := ⟨wf i⟩
    rw [hrank, Rewrite.rank_def, IsWellFounded.rank_eq] at h
    obtain ⟨⟨b, hb⟩, hβ⟩ := Ordinal.lt_iSup_iff.mp h
    refine ⟨b, allStd i b, hb, ?_⟩
    rw [hrank, Rewrite.rank_def]
    exact Order.lt_succ_iff.mp hβ
  rank := .proved fun i => ⟨(std i).wf_of_wf (wf i), fun a ha =>
    (hrank i a).trans ((std i).rank_eq (wf i) a ha).symm⟩
  order := .proved fun i a b _ _ => hord i a b

theorem dbms_injective (r : ℕ) : Function.Injective (dbmsValue r) := by
  intro a b e
  rw [dbms_eq, dbms_eq] at e
  exact (d_domain r).inj (a₁ := a) (a₂ := b) e

def dbmsOrd := ordRecord (fun i : ℕ => dbmsL (i+2)) (fun i => dbmsLStd (i+2))
  (fun _ _ => trivial) (fun i => dbmsValue (i+2))
  (fun i => ω ^ height (c_domain (i+2))) (fun _ a b => a.1 < b.1)
  (fun i => dbmsL_wf (i+2)) (fun i => dbms_rank (i+2)) (fun i => dbms_injective (i+2))
  (fun i => dbms_range (i+2)) (fun i => dbms_order (i+2))
  "DBMS with 3 rows or more" "3 行以上の DBMS"

/-- The next row count provides a single upper endpoint, the two-column
generator. The bracket number selects a diagonal of the smaller system. -/
def boundary (r : ℕ) : (bmsL (r+1)).State := (bmsLStd (r+1)).gen 1

theorem boundary_step (r n : ℕ) :
    expandRL (r+2) n (boundary r).1 = zeroRow (diag r n) :=
  expandRL_gen (r+1) n (Nat.succ_pos r)

theorem boundary_pos (r : ℕ) : (boundary r).1 ≠ [] := by
  change [List.replicate (r+2) 0, List.replicate (r+2) 1] ≠ []
  simp

theorem zero_rank (r : ℕ) (a : (bmsL r).State) :
    rkL (r+1) (zeroRow a.1) = rkL r a.1 := by
  letI : IsWellFounded (bmsL r).State (bmsL r).Rel := ⟨bmsL_wf r⟩
  letI : IsWellFounded (bmsL (r+1)).State (bmsL (r+1)).Rel := ⟨bmsL_wf (r+1)⟩
  change rkL (r+1) ((bmsL_homSucc r).map a).1 = _
  rw [← rank_bmsL, ← rank_bmsL, Rewrite.rank_def, Rewrite.rank_def]
  exact (bmsL_homSucc r).rank_map (fun k => ⟨k, rfl⟩) (fun s => (zeroRow_nil_iff s.1).symm) a

/-- Sort the standard matrices with one additional row lexicographically.
Read the input with a trailing zero in each column in this well-order. -/
noncomputable def bmsValue (r : ℕ) (a : (bmsL r).State) : Ordinal.{0} :=
  value (b_domain (r+1)) ((bmsL_homSucc r).map a)

noncomputable def bmsBound (r : ℕ) : Ordinal.{0} :=
  value (b_domain (r+1)) (boundary r)

theorem bms_eq (r : ℕ) (a : (bmsL r).State) : bmsValue r a = rkL r a.1 :=
  ((b_domain (r+1)).typein_eq ((bmsL_homSucc r).map a)).trans (zero_rank r a)

theorem bms_rank (r : ℕ) (a : (bmsL r).State) :
    bmsValue r a = Rewrite.rank (bmsL_wf r) a :=
  (bms_eq r a).trans (rank_bmsL r a).symm

theorem bms_order (r : ℕ) (a b : (bmsL r).State) :
    a.1 < b.1 ↔ bmsValue r a < bmsValue r b := by
  rw [bms_eq, bms_eq]
  exact (b_domain r).order a b

theorem bms_injective (r : ℕ) : Function.Injective (bmsValue r) := by
  intro a b e
  rw [bms_eq, bms_eq] at e
  exact (b_domain r).inj (a₁ := a) (a₂ := b) e

theorem bms_range (r : ℕ) : Set.range (bmsValue r) = Set.Iio (bmsBound r) := by
  ext β
  change (∃ a, bmsValue r a = β) ↔ β < bmsBound r
  have e : bmsBound r = rkL (r+1) (boundary r).1 := (b_domain (r+1)).typein_eq (boundary r)
  have hv := (b_domain (r+1)).valid _ (boundary r).2
  rw [e]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := reaches_b a.2
    have lt := rkL_lt hv (boundary_pos r) n
    rw [boundary_step, zero_rank r ((bmsLStd r).gen n)] at lt
    rw [bms_eq]
    exact lt_of_le_of_lt (rkL_le_of_rt (b_valid _ ((bmsLStd r).gen n).2) hn).1 lt
  · intro h
    rw [rkL_step hv (boundary_pos r)] at h
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp h
    rw [boundary_step, zero_rank r ((bmsLStd r).gen n)] at hn
    rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hn) with hl | he
    · obtain ⟨a, ha⟩ := (b_domain r).initial ((bmsLStd r).gen n) β hl
      exact ⟨a, (bms_eq r a).trans ha⟩
    · exact ⟨_, (bms_eq r ((bmsLStd r).gen n)).trans he.symm⟩

theorem zeroRow_image (r : ℕ) (c : (bmsL (r+1)).State) :
    (∃ a : (bmsL r).State, (bmsL_homSucc r).map a = c) ↔ c.1 < (boundary r).1 := by
  have h := (b_domain (r+1)).order c (boundary r)
  rw [← show bmsBound r = rkL (r+1) (boundary r).1 from (b_domain (r+1)).typein_eq (boundary r)] at h
  change _ ↔ (show Subtype (BStd (r+1)) from c) < boundary r
  rw [h]
  change _ ↔ rkL (r+1) c.1 ∈ Set.Iio (bmsBound r)
  rw [← bms_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (b_domain (r+1)).typein_eq ((bmsL_homSucc r).map a)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (b_domain (r+1)).inj (a₁ := (bmsL_homSucc r).map a) (a₂ := c)
      (((b_domain (r+1)).typein_eq _).symm.trans ha)⟩

def bmsOrd := ordRecord (fun i : ℕ => bmsL (i+2)) (fun i => bmsLStd (i+2))
  (fun _ _ => trivial) (fun i => bmsValue (i+2))
  (fun i => bmsBound (i+2)) (fun _ a b => a.1 < b.1)
  (fun i => bmsL_wf (i+2)) (fun i => bms_rank (i+2)) (fun i => bms_injective (i+2))
  (fun i => bms_range (i+2)) (fun i => bms_order (i+2))
  "BMS with 3 rows or more" "3 行以上の BMS"

end Googology.Trans.MatrixOrders
