import Googology.Notation.OmegaY.Prefix
import Googology.Notation.OmegaY.WellOrder.OmegaY.Official.Recon.Regions
import Googology.Notation.OmegaY.WellOrder.OmegaY.Expansion.Finish

/-!
# Expansion of the ω-Y seeds with one copy

For the input (1, v), the second column has stored rows 1, 2, ω, ω², ...
and values v, v-1, ..., 1. The lower items emit the rows up to the penultimate
one, and backfilling places v-1 at the bottom. This links consecutive seeds.
Together with comparison below one seed this gives totality on standard words.
-/
set_option backward.do.legacy false
namespace OmegaY.Official.Seeds
open Canonical Recon Dimension

def power (i : Nat) := Row.bump 0 i
def sr : Nat → Row
  | 0 => 1
  | 1 => 2
  | n+2 => power (n+1)

theorem pc (i j : Nat) : (power i).coeff j = if j = i then 1 else 0 := by
  unfold power
  rw [Row.coeff_bump, Row.coeff_zero]
  split_ifs <;> omega

theorem plen (i : Nat) : len (power i) = i+1 := by
  apply Nat.le_antisymm
  · exact len_le_iff.mpr (fun j hj => by rw [pc, if_neg (by omega)])
  · by_contra! h
    have e := coeff_len (a := power i) (k := i) (by omega)
    simp [pc] at e

theorem p0 : power 0 = 1 := Row.ext (fun i => by rw [pc, coeff_one'])

theorem sr_off (i : Nat) : official (sr (i+1)) = power i := by
  cases i with
  | zero => rw [p0]; rfl
  | succ k => simp [sr, official, isFinite, plen]

theorem sr_next (i : Nat) : Row.B (sr i) 1 = sr (i+1) := by
  cases i with
  | zero =>
    simp only [sr, Row.B, Row.jump_self]
    apply Row.ext
    intro j
    change _ = Row.coeff ((2 : Nat) : Row) j
    rw [Row.coeff_bump, coeff_one', Row.coeff_nat]; split_ifs <;> omega
  | succ k =>
    have hi (j : Nat) (h : k < j) : (sr (k+1)).coeff j = 0 := by
      cases k
      · change Row.coeff ((2 : Nat) : Row) j = 0
        rw [Row.coeff_nat, if_neg (by omega)]
      · rw [sr, pc, if_neg (by omega)]
    have hj : Row.jump (sr (k+1)) 1 = k+1 := by
      apply Nat.le_antisymm
      · apply Row.jump_le_iff.mpr
        intro j h
        rw [hi j h, coeff_one', if_neg (by omega)]
      · by_contra! h
        have e := Row.jump_le_iff.mp (Nat.le_of_lt_succ h) k le_rfl
        cases k
        · contradiction
        · simp [sr, pc, coeff_one'] at e
    rw [Row.B, hj, sr]
    apply Row.ext
    intro j
    rw [Row.coeff_bump, pc]
    split_ifs <;> first | omega | simp [hi j (by omega)]

def first := initialColumn 0 1
def node (v i : Nat) : Cell := ⟨sr i, v - i, some ⟨0, if i = 0 then 0 else 1⟩⟩
def cells (v k : Nat) := phantom :: (List.range k).map (node v)
def col (v k : Nat) := (cells v k).toArray
def source (v : Nat) : Mountain := #[first, col v v]

theorem col_push (v k : Nat) : col v (k+1) = (col v k).push (node v k) := by
  apply Array.toList_inj.mp
  simp [col, cells, List.range_succ]

theorem parent (v k : Nat) (h : k + 1 < v) :
    findParent (#[first].push (col v (k+1))) ⟨1, (col v (k+1)).size-1⟩ = .ok ⟨0,1⟩ := by
  have he : cellAt (#[first].push (col v (k+1))) ⟨1, (col v (k+1)).size-1⟩ =
      .ok (node v k) := by
    simp [cellAt, col_push]
  unfold findParent
  rw [he]
  change findParentAux _ (v-k) 1 _ = _
  rw [findParentAux]
  unfold nextCandidate
  rw [he]
  suffices (if 0 < 1 ∧ 1 < v-k then (Except.ok ⟨0,1⟩ : Except BuildError Ref)
           else .error .searchExhausted) = .ok ⟨0,1⟩ by
    cases k <;> exact this
  rw [if_pos (by omega)]

theorem grow (v k : Nat) (h : k < v) :
    growColumn #[first] (v - (k+1)) (col v (k+1)) = .ok (col v v) := by
  generalize hd : v - (k+1) = d
  induction d generalizing k with
  | zero =>
    have hb : (col v (k+1)).back? = some (node v k) := by rw [col_push]; simp
    rw [growColumn, hb]
    simp [node, show v-k = 1 by omega, show k+1 = v by omega]
  | succ d ih =>
    have hb : (col v (k+1)).back? = some (node v k) := by rw [col_push]; simp
    rw [growColumn, hb]
    simp only [node, show v-k ≠ 1 by omega, show v-k ≠ 0 by omega, ↓reduceIte]
    have he := parent v k (by omega)
    rw [show (#[first] : Mountain).size = 1 by rfl, he]
    change growColumn #[first] d ((col v (k+1)).push ⟨Row.B (sr k) 1, v-k-1, some ⟨0,1⟩⟩) = _
    rw [sr_next, Nat.sub_sub]
    have hh := ih (k+1) (by omega) (by omega)
    rw [col_push v (k+1)] at hh
    exact hh

theorem built (n : Nat) : build [1,n+1] = .ok (source (n+1)) := by
  have h : buildColumn #[first] (n+1) = .ok (col (n+1) (n+1)) := by
    rw [buildColumn, if_neg (by omega)]
    exact grow (n+1) 0 (by omega)
  rw [build, if_pos (by simp)]
  change (buildColumn #[first] (n+1) >>= fun c => buildFrom (#[first].push c) []) = _
  rw [h]
  rfl

def point (v i : Nat) : Ref × Cell := (⟨1,i+1⟩, node v i)
def ctx (v : Nat) : Context := ⟨source v, #[first], 1, 0, 0, 1, 1⟩
def base : Ref × Cell := (⟨0,1⟩, ⟨1,1,none⟩)

theorem real (v : Nat) : realNodes (source v) 1 = (List.range v).map (point v) := by
  have e (xs : List Nat) : xs.zip xs = xs.map (fun a => (a,a)) := by
    induction xs <;> simp_all
  simp [realNodes, source, col, cells, List.range_succ_eq_map, List.zip_map, e]
  exact fun _ _ => rfl

theorem point_succ (v k : Nat) : official (point v (k+1)).2.row = power k := sr_off k
theorem point_zero (v : Nat) : official (point v 0).2.row = 0 := rfl

theorem ppos (i : Nat) : (0 : Row) < power i := Row.lt_bump _ _
theorem pinj : Function.Injective power := (Row.bump_strictMono_exponent 0).injective

theorem top_zero (v d : Nat) (h : d < v) :
    topIn (source v) 1 (d+1) 0 = some (point v d) := by
  have reg (i : Nat) : inRegion (d+1) 0 (official (point v i).2.row) = true ↔ i ≤ d := by
    cases i with
    | zero => simp [point_zero, inRegion_zero_zero]
    | succ k =>
      rw [point_succ, inRegion_zero_iff]
      constructor
      · intro e
        by_contra! hn
        have := e k (by omega)
        simp [pc] at this
      · intro e j hj
        rw [pc, if_neg (by omega)]
  unfold topIn
  rw [real]
  suffices ∀ m, d < m → (((List.range m).map (point v)).filter fun p =>
      inRegion (d+1) 0 (official p.2.row)).getLast? = some (point v d) from this v h
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [List.range_succ, reg]
  | succ k hk ih =>
    have hn : inRegion (d+1) 0 (official (point v k).2.row) = false :=
      Bool.eq_false_iff.mpr (mt (reg k).mp (by omega))
    simpa [List.range_succ, hn] using ih

theorem top_one (v d k : Nat) (h : k+1 < v) (hd : d ≤ k) :
    topIn (source v) 1 (d+1) (power k) = some (point v (k+1)) := by
  have reg (i : Nat) :
      inRegion (d+1) (power k) (official (point v i).2.row) = true ↔ i = k+1 := by
    rw [inRegion_iff]
    constructor
    · intro e
      have he := e k (by omega)
      cases i with
      | zero => simp [point_zero, pc] at he
      | succ l =>
        simp [point_succ, pc] at he
        omega
    · rintro rfl j _
      rw [point_succ]
  unfold topIn
  rw [real]
  suffices ∀ m, k+1 < m → (((List.range m).map (point v)).filter fun p =>
      inRegion (d+1) (power k) (official p.2.row)).getLast? = some (point v (k+1)) from this v h
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [List.range_succ, reg]
  | succ l hl ih =>
    have hn : inRegion (d+1) (power k) (official (point v l).2.row) = false :=
      Bool.eq_false_iff.mpr (mt (reg l).mp (by omega))
    simpa [List.range_succ, hn] using ih

theorem at_zero (v : Nat) (hv : 0 < v) : nodeAt (source v) 1 0 = some (point v 0) := by
  obtain _|v := v
  · omega
  rw [nodeAt, real, List.range_succ_eq_map, List.map_cons, List.find?_cons, point_zero]
  simp

theorem at_one (v k : Nat) (h : k+1 < v) :
    nodeAt (source v) 1 (power k) = some (point v (k+1)) := by
  unfold nodeAt
  rw [real, show List.range v = List.range (k+1+1+(v-(k+1+1))) by congr 1; omega]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [point_succ], ?_⟩
  rw [List.range_add, List.range_succ (n := k+1), List.map_append, List.map_append,
    List.map_singleton, List.append_assoc, List.singleton_append]
  refine ⟨_, _, rfl, ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  simp only [List.mem_range] at hi
  cases i with
  | zero => simp [point_zero, (ppos k).ne]
  | succ i => simp [point_succ, pinj.ne (show i ≠ k by omega)]

theorem root_zero (v d : Nat) : topIn (source v) 0 d 0 = some base := by
  rw [topIn, show realNodes (source v) 0 = [base] from rfl]
  simp [show official base.2.row = 0 from rfl, inRegion_zero_zero]

theorem root_one (v d k : Nat) (hd : d ≤ k) : topIn (source v) 0 (d+1) (power k) = none := by
  rw [topIn, show realNodes (source v) 0 = [base] from rfl]
  have hn : inRegion (d+1) (power k) 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    rw [inRegion_iff] at e
    have := e k (by omega)
    simp [pc] at this
  simp [show official base.2.row = 0 from rfl, hn]

theorem asc (v : Nat) (hv : 2 ≤ v) : ascends (ctx v) (some base) = .ok true := by
  unfold ascends
  simp only [ctx, show referenceRow (official base.2.row) = 0 from rfl, at_zero v (by omega)]
  obtain _|_|v := v
  · omega
  · omega
  have e : col (v+2) (v+2) =
      (phantom :: node (v+2) 0 :: node (v+2) 1 :: ((List.range v).map
        (fun i => node (v+2) (i+2)))).toArray := by
    simp only [col, cells, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  unfold source
  rw [e]
  rfl

def item (r : Row) : Item := ⟨r,r,none,0,false⟩
def emit (i : Nat) : Emit := ⟨official (sr i), some 0⟩

theorem slot_one (d : Nat) : slot (d+2) 0 1 = power d := by
  apply Row.ext
  intro j
  rw [coeff_slot, Row.coeff_zero, pc]
  split_ifs <;> omega

theorem slot_keep (k d : Nat) (h : d < k) : slot (d+2) (power k) 0 = power k := by
  apply Row.ext
  intro j
  rw [coeff_slot, pc]
  split_ifs <;> omega

theorem child_one (v k d : Nat) (h : k+1 < v) (hd : d < k) :
    childItems (ctx v) (d+2) (item (power k)) = .ok [item (power k)] := by
  unfold childItems
  simp only [item, ctx, top_one v (d+1) k h hd, root_one v (d+1) k hd,
    height, Nat.add_sub_cancel, point_succ, pc, if_neg (ne_of_lt hd)]
  have hs := slot_keep k d hd
  change Except.ok (ε := Error) (α := List Item) [⟨slot (d+2) (power k) 0, slot (d+2) (power k) 0, none, 0, false⟩] = _
  rw [hs]

theorem child_zero (v d : Nat) (h : d+1 < v) :
    childItems (ctx v) (d+2) (item 0) = .ok
      [⟨0,0,if d = 0 then some 0 else none,0,false⟩, item (power d)] := by
  unfold childItems
  have ha := asc v (by omega)
  unfold ctx at ha
  simp only [item, ctx, top_zero v (d+1) h, root_zero, heightOf,
    height, Nat.add_sub_cancel, point_succ, pc, ha,
    show official base.2.row = 0 from rfl, Row.coeff_zero]
  cases d with
  | zero => rw [p0]; rfl
  | succ d =>
    change Except.ok (ε := Error) (α := List Item) [⟨slot (d+3) 0 0,slot (d+3) 0 0,none,0,false⟩,
      ⟨slot (d+3) 0 1,slot (d+3) 0 1,none,0,false⟩] = _
    rw [slot_zero_zero, slot_one]
    rfl

theorem bind_eq {α β : Type} (a : α) (f : α → Result β) : (Except.ok a >>= f) = f a := rfl

theorem run_one (v k d : Nat) (h : k+1 < v) (hd : d ≤ k) :
    runItem (ctx v) (d+1) (item (power k)) = .ok [emit (k+1)] := by
  induction d with
  | zero =>
    rw [runItem, levelOne]
    simp only [ctx, item, at_one v k h, if_neg (ppos k).ne']
    rw [emit, sr_off]
    rfl
  | succ d ih =>
    rw [runItem, child_one v k d h hd, bind_eq, List.mapM_cons, ih (by omega)]
    rfl

theorem run_zero (v k : Nat) (h : k+1 < v) :
    runItem (ctx v) (k+2) (item 0) = .ok ((List.range (k+2)).map emit) := by
  induction k with
  | zero =>
    have e : runItem (ctx v) 1 ⟨0,0,some 0,0,false⟩ = .ok [emit 0] := by
      rw [runItem, levelOne]
      simp only [ctx, at_zero v (by omega)]
      rfl
    rw [runItem, child_zero v 0 h, bind_eq, List.mapM_cons, List.mapM_cons,
      if_pos rfl, e, run_one v 0 0 h le_rfl]
    rfl
  | succ k ih =>
    rw [runItem, child_zero v (k+1) h, if_neg (by omega), bind_eq, List.mapM_cons, List.mapM_cons,
      show (⟨0,0,none,0,false⟩ : Item) = item 0 by rfl, ih (by omega),
      run_one v (k+1) (k+1) h le_rfl, List.range_succ (n := k+2), List.map_append]
    change Except.ok (ε := Error) (((List.range (k+2)).map emit) ++ ([emit (k+2)] ++ [])) = _
    simp

theorem lower (d : Nat) : lowerItems (power d) = [(d+1, item 0)] := by
  have he : slot (d+2) (power d) 0 = 0 := by
    apply Row.ext
    intro i
    rw [coeff_slot, pc, Row.coeff_zero]
    split_ifs <;> omega
  unfold lowerItems
  rw [plen, List.range_succ, List.reverse_append, List.flatMap_append]
  have hz : ((List.range d).reverse.flatMap fun k =>
      (List.range ((power d).coeff k)).map fun j =>
        (k + 1, item (slot (k+2) (power d) j))) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    simp [pc, ne_of_lt hi]
  unfold item at hz
  rw [hz]
  simp [he, pc, List.range_succ, item]

theorem cells_succ (v k : Nat) : cells v (k+1) = cells v k ++ [node v k] := by
  simp [cells, List.range_succ]

theorem sr_mono : StrictMono sr := strictMono_nat_of_lt_succ fun i => by
  rw [← sr_next]
  exact Row.lt_B _ _

theorem sr_pos (i : Nat) : (0 : Row) < sr i :=
  lt_of_lt_of_le (show (0 : Row) < sr 0 by decide) (sr_mono.monotone (Nat.zero_le i))

theorem back (v k : Nat) (h : k < v) :
    Expansion.backfill #[first] (node v k) (cells 0 k).reverse =
      .ok (cells v k).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cells_succ, cells_succ v, List.reverse_append, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    rw [Expansion.backfill, if_neg (show (node 0 k).row ≠ 0 from (sr_pos k).ne')]
    have hh := ih (by omega)
    have hn : (⟨sr k, v - (k+1) + 1, (node 0 k).left⟩ : Cell) = node v k := by
      unfold node
      rw [show v-(k+1)+1 = v-k by omega]
    change (Expansion.backfill #[first] ⟨sr k,v-(k+1)+1,(node 0 k).left⟩
      (cells 0 k).reverse >>= fun l => pure
      (⟨sr k,v-(k+1)+1,(node 0 k).left⟩ :: l)) = _
    rw [hn, hh]
    rfl

theorem sorted (k : Nat) : (cells 0 k).Pairwise (fun a b => a.row < b.row) := by
  rw [cells, List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact sr_pos i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_range, List.getElem_range]
    exact sr_mono hij

theorem adjacent {α : Type} {r : α → α → Prop} {l : List α} (h : l.Pairwise r)
    (p : α × α) (hp : p ∈ l.zip l.tail) : r p.1 p.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip, List.getElem_tail]
  exact List.pairwise_iff_getElem.mp h _ _ _ _ (by omega)

theorem finish (k : Nat) : Expansion.finish #[first] (cells 0 (k+1)) =
    .ok (col (k+1) (k+1)) := by
  rw [Expansion.finish, List.mergeSort_of_pairwise
    ((sorted (k+1)).imp (fun {_ _} h => decide_eq_true h.le))]
  have hv : Expansion.validateColumnRows (cells 0 (k+1)) = .ok () :=
    Expansion.validateColumnRows_correct rfl fun p hp => (adjacent (sorted (k+1)) p hp).ne
  rw [hv]
  change Expansion.finishSorted #[first] (cells 0 (k+1)) = _
  rw [Expansion.finishSorted, cells_succ, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append,
    if_neg (show (node 0 k).row ≠ 0 from (sr_pos k).ne')]
  have he : (⟨(node 0 k).row,1,(node 0 k).left⟩ : Cell) = node (k+1) k := by simp [node]
  simp only [he, back (k+1) k (by omega)]
  change Except.ok (ε := Expansion.Error) ((node (k+1) k :: (cells (k+1) k).reverse).reverse.toArray) = _
  rw [col, cells_succ]
  simp

theorem stored_sr (i : Nat) : stored (official (sr i)) = sr i := by
  cases i with
  | zero => rfl
  | succ n =>
    rw [sr_off]
    cases n with
    | zero => rw [p0]; rfl
    | succ k => simp [stored, isFinite, plen, sr]

theorem parent_below (i : Nat) :
    Expansion.below #[first] 0 (sr i) = .ok ⟨0, if i = 0 then 0 else 1⟩ := by
  cases i with
  | zero => rfl
  | succ i =>
    have hi := sr_pos (i+1)
    have hj : (1 : Row) < sr (i+1) := sr_mono (Nat.zero_lt_succ i)
    simp [Expansion.below, Expansion.columnAt, first, initialColumn, List.range_succ,
      List.forIn_cons, Expansion.lookup, cellAt, Except.mapError, Bind.bind, Except.bind,
      pure, Except.pure, phantom, hi, hj]

theorem emit_sorted (k : Nat) :
    ((List.range k).map emit).Pairwise (fun a b => a.row < b.row) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_range, List.getElem_range]
  exact official_strictMono (sr_mono.monotone (Nat.zero_le i)) (sr_mono hij)

theorem skip {α β : Type} (l : List α) (z : β) (f : α → β → Result (ForInStep β))
    (h : ∀ a ∈ l, f a z = .ok (.yield z)) : forIn l z f = .ok z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons, h x (by simp)]
    exact ih (fun a ha => h a (by simp [ha]))

theorem mapped {α β γ : Type} (l : List α) (g : α → β) (f : β → Result γ) (t : α → γ)
    (h : ∀ a, f (g a) = .ok (t a)) : (l.map g).mapM f = .ok (l.map t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.mapM_cons, h, ih]
    rfl

theorem assembled (v k : Nat) :
    assemble (ctx v) ((List.range (k+1)).map emit) = .ok (col (k+1) (k+1)) := by
  have hn : ((List.range (k+1)).map emit).isEmpty = false := by simp
  unfold assemble
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rw [skip, bind_eq, mapped (t := node 0), bind_eq]
  · change liftE (Expansion.finish #[first] (cells 0 (k+1))) = _
    rw [finish]
    rfl
  · intro i
    simp only [emit, ctx, stored_sr, Nat.mul_zero, Nat.add_zero, le_refl, ↓reduceIte,
      parent_below]
    simp only [node, Nat.zero_sub]
    rfl
  · intro p hp
    simp only [adjacent (emit_sorted (k+1)) p hp, not_true_eq_false, ↓reduceIte]
    rfl

theorem copied (n : Nat) :
    copyColumn (ctx (n+3)) (power (n+1)) = .ok (col (n+2) (n+2)) := by
  rw [copyColumn, lower, List.forIn_cons]
  simp only [run_zero (n+3) n (by omega), bind_eq, List.nil_append]
  have hb : realNodes (ctx (n+3)).source
      (if (ctx (n+3)).x = (ctx (n+3)).lastColumn then (ctx (n+3)).rootColumn
        else (ctx (n+3)).x) = [base] := rfl
  simp only [hb, List.forIn_cons, pure_bind, List.forIn_nil]
  simp only [show official base.2.row = 0 from rfl,
    if_neg (not_le_of_gt (ppos (n+1)))]
  exact assembled (n+3) (n+1)

theorem diagram (n : Nat) :
    expandDiagram [1,n+3] 1 = .ok (source (n+2)) := by
  have htop : Expansion.top (col (n+3) (n+3)) = .ok (node (n+3) (n+2)) := by
    rw [Expansion.top, col_push, Array.back?_push]
  have hcol : Expansion.columnAt (source (n+3)) 1 = .ok (col (n+3) (n+3)) := rfl
  have he : (source (n+3)).extract 0 1 = #[first] := rfl
  have hl : Expansion.leftOf (node (n+3) (n+2)) = .ok ⟨0,1⟩ := rfl
  have ho : official (node (n+3) (n+2)).row = power (n+1) := sr_off (n+1)
  have hc := copied n
  unfold ctx at hc
  simp only [expandDiagram, built (n+2), liftE, Except.mapError, bind_eq,
    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    show (source (n+3)).size - 1 = 1 from rfl, hcol, htop, ho,
    (ppos (n+1)).ne', Nat.one_ne_zero, or_self, hl,
    show 0 < 1 by decide, not_true_eq_false, he, show List.range (1+1) = [0,1] from rfl,
    List.forIn_cons, show blockColumns 0 1 1 0 = [1] from rfl,
    show blockColumns 0 1 1 1 = [] from rfl,
    List.forIn_nil, pure_bind, hc]
  rfl

/-- The expansion with one copy links successive generators. -/
theorem seed_step (n : Nat) : expand [1,n+3] 1 = .ok [1,n+2] := by
  rw [expand, diagram, bind_eq, PrefixProof.read_of_values (build_bottom_values (built (n+1)))]
  rfl

end OmegaY.Official.Seeds

namespace Googology.Notation.OmegaY
open Relation

theorem rel_of_success {x y : List Nat} (hne : x ≠ []) (n : Nat)
    (he : _root_.OmegaY.Official.expand x n = .ok y) : omegaYAll.Rel y x :=
  ⟨hne,n,(expand_eq_of_ok he).symm⟩

theorem seed_down (i j : Nat) (h : i ≤ j) : Down [1,j+2] [1,i+2] := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    have hs := rel_of_success (x := [1,j+3]) (by simp) 1 (_root_.OmegaY.Official.Seeds.seed_step j)
    exact .head hs ih

theorem down_from_seed {x : List Nat} (hx : OmegaYStd x) : ∃ i, Down [1,i+2] x := by
  induction hx with
  | init i => exact ⟨i, .refl⟩
  | @step x k hx ih =>
    obtain ⟨i, hi⟩ := ih
    by_cases e : x = []
    · subst x
      exact ⟨i, hi⟩
    · exact ⟨i, hi.tail ⟨e, k, rfl⟩⟩

theorem std_comparable (wf : omegaYAll.WF) {a b : List Nat} (ha : OmegaYStd a)
    (hb : OmegaYStd b) : Down a b ∨ Down b a := by
  obtain ⟨i, hi⟩ := down_from_seed ha
  obtain ⟨j, hj⟩ := down_from_seed hb
  exact down_total wf [1,max i j+2]
    ((seed_down i _ (le_max_left i j)).trans hi)
    ((seed_down j _ (le_max_right i j)).trans hj)

theorem down_lift (s a : omegaYSys.State) (p : Down s.1 a.1) :
    a = s ∨ TransGen omegaYSys.Rel a s := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨a, ha⟩ := a
  change Down s a at p
  induction p with
  | refl => exact .inl rfl
  | @tail b c path e ih =>
    have hb : OmegaYStd b := by
      clear ih e ha
      induction path with
      | refl => exact hs
      | tail _ h ih =>
        obtain ⟨_, n, rfl⟩ := h
        exact .step n ih
    have he : omegaYSys.Rel ⟨c,ha⟩ ⟨b,hb⟩ := by
      obtain ⟨hn, n, rfl⟩ := e
      exact ⟨hn, n, rfl⟩
    rcases ih hb with eq | hp
    · rw [eq] at he
      exact .inr (.single he)
    · exact .inr (.head he hp)

end Googology.Notation.OmegaY
