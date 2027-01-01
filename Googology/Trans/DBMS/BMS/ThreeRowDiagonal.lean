import Googology.Trans.DBMS.BMS.MatrixOrders
import Googology.Trans.DBMS.BMS.ThreeRowUpperShort

/-!
# Equal order types of three-row DBMS and BMS

Increase each entry by the number of strictly positive entries above it
in the same column. The resulting map takes the DBMS staircase to the BMS
diagonal of the same length. It is a cofinal order embedding, but already
on the first nontrivial generator the rank increases strictly.

* Inside a copy and across its seam, the row-zero parent step has size one
  and the row-one entry increases by at most one. Thus the bad root has
  positive entries above the selected row. On each relevant ancestor chain
  the increment of an entry agrees with the increment at its parent.
* The image can have additional parents in higher-numbered rows. Select
  the original row by repeatedly expanding and truncating. Rank decreases
  strictly while all data needed for the original row stay fixed.
* Each original expansion now agrees with one expansion of the adjusted
  image. This proves the rank upper bound. The lower bound in ThreeRowLower
  gives equality of the suprema. The resulting rank-preserving order
  isomorphism is noncomputable.

The sharper comparison for individual content generators in ThreeRowUpper
uses a different indexing and does not follow from the equality of suprema.
-/

namespace Googology.Trans.DBMS.Diagonal
open Googology.Trans.BMS Ordinal Order Classical Relation Googology.Trans.MatrixOrders

abbrev Mat := List (List Nat)
variable {C : Mat} {r N L q s : Nat}

def Smooth (C : Mat) : Prop := R0 C ∧ R1 C

def Good (C : Mat) : Prop :=
  Smooth C ∧ Low2 C ∧ ∀ i : Nat, (C[i]!)[0]! ≤ 1 → (C[i]!)[1]! = 0

def Edge (D : Mat) (j i : Nat) : Prop :=
  (D[j]!)[0]! + 1 = (D[i]!)[0]! ∧ (D[i]!)[1]! ≤ (D[j]!)[1]! + 1

theorem Smooth.edge (h : Smooth C) {j i : Nat} (hp : ParR C 0 j i) : Edge C j i :=
  ⟨h.1 _ _ hp,h.2 _ _ hp⟩

theorem root_anc (hb : badRootR 3 C = some r) : AncR C 0 r (C.length-1) :=
  AncR_zero_of (Relation.TransGen.single (badRootR_ParR hb) : AncR C (m0L 3 C) r _)

theorem root_anc1 (hb : badRootR 3 C = some r) (hm : 1 < m0L 3 C) :
    AncR C 1 r (C.length-1) := by
  have hp := badRootR_ParR hb
  have := m0L_lt (by decide : 0 < 3) C
  rw [show m0L 3 C = 2 by omega] at hp
  exact ((ParR_two_iff' _ _ _).mp hp).2.1

def Shift (C : Mat) (r q s : Nat) (D : Mat) (i : Nat) : Prop :=
  (D[i]!)[0]! = (C[r+s]!)[0]! +
    (if 0 < m0L 3 C then q * ((C[C.length-1]!)[0]! - (C[r]!)[0]!) else 0) ∧
  (D[i]!)[1]! ≤ (C[r+s]!)[1]! +
    (if 1 < m0L 3 C ∧ (s = 0 ∨ AncR C 1 r (r+s))
     then q * ((C[C.length-1]!)[1]! - (C[r]!)[1]!) else 0)

theorem shift_edge (h : Smooth C) {D : Mat} {b : Nat} (hs : 0 < s)
    (h0 : ∀ t ≤ s, (D[b+t]!)[0]! = (C[r+t]!)[0]! +
      (if 0 < m0L 3 C then q * ((C[C.length-1]!)[0]! - (C[r]!)[0]!) else 0))
    (h1 : ∀ t < s, (D[b+t]!)[1]! = (C[r+t]!)[1]! +
      (if 1 < m0L 3 C ∧ (t = 0 ∨ AncR C 1 r (r+t))
       then q * ((C[C.length-1]!)[1]! - (C[r]!)[1]!) else 0))
    (hi : Shift C r q s D (b+s)) (hlt : (C[r]!)[0]! < (C[r+s]!)[0]!)
    {j : Nat} (hp : ParR D 0 j (b+s)) : Edge D j (b+s) := by
  have hj := ParR_lt hp
  have hbj : b ≤ j := by
    by_contra! he
    have H := hp.2.2 b he (by omega)
    have eq := h0 0 (by omega)
    simp only [Nat.add_zero] at eq
    rw [eq,hi.1] at H
    omega
  obtain ⟨t,rfl⟩ : ∃ t, j = b+t := ⟨j-b,by omega⟩
  have ht : t < s := by omega
  have he : ParR C 0 (r+t) (r+s) := by
    refine ⟨by omega,?_,fun u hu hu' => ?_⟩
    · have H := hp.2.1
      rw [h0 t ht.le,hi.1] at H
      omega
    · obtain ⟨v,rfl⟩ : ∃ v, u = r+v := ⟨u-r,by omega⟩
      have H := hp.2.2 (b+v) (by omega) (by omega)
      rw [h0 v (by omega),hi.1] at H
      omega
  have e := h.1 _ _ he
  have f := h.2 _ _ he
  constructor
  · rw [h0 t ht.le,hi.1]; omega
  · refine hi.2.trans ?_
    rw [h1 t ht]
    split_ifs with hu hv hv
    · omega
    · exfalso
      exact hv ⟨hu.1, or_iff_not_imp_left.mpr fun hn =>
        AncR1_of_between (hu.2.resolve_left hs.ne') (.single he) (by omega)⟩
    · omega
    · omega

theorem inside (h : Smooth C) (hb : badRootR 3 C = some r)
    (hL : C.length-1-r = L) (hq : q ≤ N) (hs : 0 < s) (ht : s < L)
    {j : Nat} (hp : ParR (expandRL 3 N C) 0 j (r+(q*L+s))) :
    Edge (expandRL 3 N C) j (r+(q*L+s)) := by
  have hr := badRootR_lt hb
  rw [← Nat.add_assoc] at hp ⊢
  apply shift_edge (r := r) (q := q) h hs _ _ _ _ hp
  · intro t u
    rw [Nat.add_assoc]
    exact row0_cpos hb hL hq (by omega)
  · intro t u
    rw [Nat.add_assoc]
    exact expandRL_get_cpos hb hL hq (by omega) 1 (by omega)
  · rw [Nat.add_assoc]
    exact ⟨row0_cpos hb hL hq ht,le_of_eq (expandRL_get_cpos hb hL hq ht 1 (by omega))⟩
  · exact AncR_entry_lt (AncR_zero_between (root_anc hb) _ (by omega) (by omega))

theorem seam (h : Smooth C) (hb : badRootR 3 C = some r)
    (hL : C.length-1-r = L) (hq : q+1 ≤ N) (hm : 0 < m0L 3 C)
    {j : Nat} (hp : ParR (expandRL 3 N C) 0 j (r+((q+1)*L+0))) :
    Edge (expandRL 3 N C) j (r+((q+1)*L+0)) := by
  have hr := badRootR_lt hb
  have hl : 0 < L := by omega
  have eq : r+L = C.length-1 := by omega
  have e0 := row0_cpos hb hL hq hl
  have e1 := expandRL_get_cpos hb hL hq hl 1 (by omega)
  rw [Nat.add_zero,Nat.succ_mul,← Nat.add_assoc] at hp ⊢
  have ht := AncR_entry_lt (root_anc hb)
  apply shift_edge (r := r) (q := q) h hl _ _ _ _ hp
  · intro t u
    rw [Nat.add_assoc]
    rcases eq_or_lt_of_le u with rfl|lt
    · rw [← Nat.succ_mul, eq, if_pos hm]
      simp only [Nat.add_zero, if_pos hm, Nat.succ_mul] at e0 ⊢
      omega
    · exact row0_cpos hb hL (by omega) lt
  · intro t u
    rw [Nat.add_assoc]
    exact expandRL_get_cpos hb hL (by omega) u 1 (by omega)
  · rw [Nat.add_assoc,← Nat.succ_mul]
    unfold Shift
    rw [eq,if_pos hm]
    simp only [Nat.add_zero,if_pos hm,Nat.succ_mul] at e0 e1 ⊢
    refine ⟨by omega,?_⟩
    by_cases h2 : 1 < m0L 3 C
    · have hA := root_anc1 hb h2
      have := AncR_entry_lt hA
      rw [if_pos ⟨h2,Or.inr hA⟩]
      rw [if_pos ⟨h2,Or.inl trivial⟩] at e1
      omega
    · have hpar := badRootR_ParR hb
      rw [show m0L 3 C = 1 by omega] at hpar
      have := ((ParR_one_iff _ _ _).mp hpar).2.2.1
      rw [if_neg (fun w => h2 w.1)] at e1 ⊢
      omega
  · rwa [eq]

theorem edge_prefix (h : Smooth C) {D : Mat} {j i : Nat} (hp : ParR D 0 j i)
    (he : ∀ u ≤ i, D[u]! = C[u]!) : Edge D j i := by
  have h' := (ParR_congr_upto D C 0 i (fun m k hm _ => by rw [he m hm]) j).mp hp
  unfold Edge
  rw [he j (ParR_lt hp).le,he i le_rfl]
  exact h.edge h'

theorem base (h : Smooth C) (hb : badRootR 3 C = some r)
    (hL : C.length-1-r = L) (hq : q ≤ N) (hm : q = 0 ∨ m0L 3 C = 0)
    {j : Nat} (hp : ParR (expandRL 3 N C) 0 j (r+(q*L+0))) :
    Edge (expandRL 3 N C) j (r+(q*L+0)) := by
  have hr := badRootR_lt hb
  have hl : 0 < L := by omega
  have hv (k : Nat) (hk : k ≤ 1) :
      ((expandRL 3 N C)[r+(q*L+0)]!)[k]! = (C[r]!)[k]! := by
    rw [expandRL_get_cpos hb hL hq hl k (by omega)]
    rcases hm with e | e
    · simp [e]
    · simp [e]
  have hj : j < r := by
    by_contra! hj
    have hl' := expandRL_length_some hb N
    rw [hL] at hl'
    have h1 := cpos_lt hq hl
    have h2 := ParR_lt hp
    have h3 := Rbase_D (N := N) hb hj (by omega)
    have h4 := hp.2.1
    rw [hv 0 (by decide)] at h4
    omega
  have he : ParR C 0 j r := by
    refine ⟨hj,?_,fun u hu hu' => ?_⟩
    · have H := hp.2.1
      rwa [expandRL_get_pre hb N hj,hv 0 (by decide)] at H
    · have H := hp.2.2 u hu (by omega)
      rwa [expandRL_get_pre hb N hu',hv 0 (by decide)] at H
  unfold Edge
  rw [expandRL_get_pre hb N hj,hv 0 (by decide),hv 1 le_rfl]
  exact h.edge he

theorem Smooth.step (h : Smooth C) (n : Nat) : Smooth (expandRL 3 n C) := by
  suffices ∀ j i, ParR (expandRL 3 n C) 0 j i → Edge (expandRL 3 n C) j i from
    ⟨fun j i hp => (this j i hp).1,fun j i hp => (this j i hp).2⟩
  intro j i hp
  have hi : i < (expandRL 3 n C).length := by
    by_contra! hn
    have H := hp.2.1
    rw [getElem!_default_of_ge _ hn] at H
    exact Nat.not_lt_zero _ H
  cases hb : badRootR 3 C with
  | none =>
    apply edge_prefix h hp
    rw [expandRL,hb] at hi ⊢
    simp only [List.length_dropLast] at hi
    intro u hu
    rw [getElem!_dropLast',if_pos (by omega)]
  | some r =>
    by_cases hir : i < r
    · exact edge_prefix h hp fun u hu => expandRL_get_pre hb n (by omega)
    let L := C.length - 1 - r
    have hL : C.length-1-r = L := rfl
    have := badRootR_lt hb
    have hl : 0 < L := by omega
    rw [expandRL_length_some hb n,hL] at hi
    obtain ⟨q,s,hs,rfl⟩ : ∃ q s, s < L ∧ i = r+(q*L+s) :=
      ⟨(i-r)/L,(i-r)%L,Nat.mod_lt _ hl,by rw [Nat.div_add_mod'];omega⟩
    have hq : q ≤ n := by
      by_contra! e
      have := Nat.mul_le_mul_right L (show n+1 ≤ q from e)
      omega
    rcases Nat.eq_zero_or_pos s with rfl|hs'
    · by_cases hm : q = 0 ∨ m0L 3 C = 0
      · exact base h hb hL hq hm hp
      cases q with
      | zero => exact (hm (Or.inl rfl)).elim
      | succ q => exact seam h hb hL hq (by omega) hp
    · exact inside h hb hL hq hs' hs hp

theorem Good.step (h : Good C) (n : Nat) : Good (expandRL 3 n C) := by
  refine ⟨h.1.step n,low2_expandRL h.2.1 n,fun i hi => ?_⟩
  by_cases ht : i < (expandRL 3 n C).length
  · cases hb : badRootR 3 C with
    | none =>
      rw [expandRL,hb] at ht hi ⊢
      rw [List.length_dropLast] at ht
      rw [getElem!_dropLast',if_pos ht] at hi ⊢
      exact h.2.2 _ hi
    | some r =>
      by_cases hir : i < r
      · rw [expandRL_get_pre hb n hir] at hi ⊢
        exact h.2.2 _ hi
      let L := C.length - 1 - r
      have hL : C.length-1-r = L := rfl
      have := badRootR_lt hb
      have hl : 0 < L := by omega
      rw [expandRL_length_some hb n,hL] at ht
      obtain ⟨q,s,hs,rfl⟩ : ∃ q s, s < L ∧ i = r+(q*L+s) :=
        ⟨(i-r)/L,(i-r)%L,Nat.mod_lt _ hl,by rw [Nat.div_add_mod'];omega⟩
      have hq : q ≤ n := by
        by_contra! e
        have := Nat.mul_le_mul_right L (show n+1 ≤ q from e)
        omega
      rw [row0_cpos hb hL hq hs] at hi
      have hz := h.2.2 (r+s) (by omega)
      by_contra! e
      have := row1_cpos_pos h.2.1 h.1.2 hb hL hq hs (by omega)
      omega
  · rw [getElem!_default_of_ge _ (not_lt.mp ht)]; rfl

theorem Good.gen (n : Nat) : Good (dsE 3 n) := by
  have hv (j k : Nat) (hj : j < n+1) (hk : k < 3) :
      ((dsE 3 n)[j]!)[k]! = j-k := by
    rw [dsE,getElem!_map_range _ _ hj,getElem!_map_range _ _ hk]
  have hl : (dsE 3 n).length = n+1 := by simp [dsE]
  have hu (j : Nat) (hj : n+1 ≤ j) : (dsE 3 n)[j]! = [] :=
    getElem!_default_of_ge _ (by omega)
  have hs (j i : Nat) (hp : ParR (dsE 3 n) 0 j i) : Edge (dsE 3 n) j i := by
    have hji := ParR_lt hp
    have hi : i < n+1 := by
      by_contra! hn
      have H := hp.2.1
      rw [hu i hn] at H
      exact Nat.not_lt_zero _ H
    have h : j+1 = i := by
      by_contra! he
      have H := hp.2.2 (j+1) (by omega) (by omega)
      rw [hv i 0 hi (by decide),hv (j+1) 0 (by omega) (by decide)] at H
      omega
    unfold Edge
    rw [hv i 0 hi (by decide),hv j 0 (by omega) (by decide),
        hv i 1 hi (by decide),hv j 1 (by omega) (by decide)]
    omega
  refine ⟨⟨fun j i hp => (hs j i hp).1,fun j i hp => (hs j i hp).2⟩,?_,?_⟩
  · intro i hi
    by_cases e : i < n+1
    · rw [hv i 1 e (by decide)] at hi
      rw [hv i 2 e (by decide)]
      omega
    · rw [hu i (by omega)]; rfl
  · intro i hi
    by_cases e : i < n+1
    · rw [hv i 0 e (by decide)] at hi
      rw [hv i 1 e (by decide)]
      omega
    · rw [hu i (by omega)]; rfl

/-! ## The column map and its action on parents -/

def bit (a : Nat) : Nat := if a = 0 then 0 else 1
def col (v : List Nat) := [v[0]!,v[1]!+bit v[0]!,v[2]!+bit v[0]!+bit v[1]!]
def lift (C : Mat) := C.map col

@[simp] theorem len (C : Mat) : (lift C).length = C.length := List.length_map col

theorem lift_valid (C : Mat) : Valid 2 (lift C) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  rfl

theorem lift_get (C : Mat) (i : Nat) (hi : i < C.length) : (lift C)[i]! = col C[i]! := by
  rw [getElem!_pos (lift C) i (by simpa using hi : i < (lift C).length),getElem!_pos C i hi]
  simp [lift]

theorem entry0 (C : Mat) (i : Nat) : ((lift C)[i]!)[0]! = (C[i]!)[0]! := by
  by_cases hi : i < C.length
  · rw [lift_get C i hi]; rfl
  · rw [getElem!_default_of_ge C (not_lt.mp hi),
        getElem!_default_of_ge (lift C) (by rw [len];omega)]

theorem entry1 (C : Mat) (i : Nat) :
    ((lift C)[i]!)[1]! = (C[i]!)[1]! + bit (C[i]!)[0]! := by
  by_cases hi : i < C.length
  · rw [lift_get C i hi]; rfl
  · rw [getElem!_default_of_ge C (not_lt.mp hi),
        getElem!_default_of_ge (lift C) (by rw [len];omega)]
    rfl

theorem entry2 (C : Mat) (i : Nat) :
    ((lift C)[i]!)[2]! = (C[i]!)[2]! + bit (C[i]!)[0]! + bit (C[i]!)[1]! := by
  by_cases hi : i < C.length
  · rw [lift_get C i hi]; rfl
  · rw [getElem!_default_of_ge C (not_lt.mp hi),
        getElem!_default_of_ge (lift C) (by rw [len];omega)]
    rfl

theorem anc0 (C : Mat) (p i : Nat) : AncR (lift C) 0 p i ↔ AncR C 0 p i := by
  simp only [AncR0_iff,entry0]

theorem anc1 {p i : Nat} (ha : 0 < (C[p]!)[0]!) : AncR (lift C) 1 p i ↔ AncR C 1 p i := by
  rw [AncR1_iff,AncR1_iff,anc0]
  refine and_congr_right fun h => ?_
  have he (u) (hu : AncR C 0 p u) :
      ((lift C)[p]!)[1]! < ((lift C)[u]!)[1]! ↔ (C[p]!)[1]! < (C[u]!)[1]! := by
    have := AncR_entry_lt hu
    simp only [entry1,bit,if_neg ha.ne',if_neg (by omega : (C[u]!)[0]! ≠ 0),Nat.add_lt_add_iff_right]
  rw [he _ h]
  refine and_congr_right fun _ => ?_
  simp only [anc0]
  exact forall_congr' fun m => forall_congr' fun hpm => forall_congr' fun _ =>
    forall_congr' fun hm => he m (AncR0_mid h hm hpm)

theorem pos1 (h : Good C) {p i : Nat} (hp : ParR C 1 p i) : 0 < (C[p]!)[0]! := by
  obtain ⟨hpi,ha,hlt,hmin⟩ := (ParR_one_iff _ _ _).mp hp
  obtain ⟨u,hu,he⟩ := transGen_head_split ha
  have h0 := h.1.1 _ _ hu
  by_contra! hn
  have h1 := h.2.2 u (by omega)
  rcases he with rfl | he
  · omega
  · have := hmin u (ParR_lt hu) (transGen_lt (fun _ _ a => ParR_lt a) he) he
    omega

theorem pos2 (h : Good C) {p i : Nat} (hp : ParR C 2 p i) :
    0 < (C[p]!)[0]! ∧ 0 < (C[p]!)[1]! := by
  have h1 := not_ParR_two_of_row1_zero h.2.1 h.1.2 hp
  exact ⟨by by_contra! e; exact h1 (h.2.2 _ (by omega)),Nat.pos_of_ne_zero h1⟩

theorem par_lift (h : Good C) {p i k : Nat} (hk : k < 3) (hp : ParR C k p i) :
    ParR (lift C) k p i := by
  interval_cases k
  · exact (ParR_congr_upto (lift C) C 0 i (fun m k _ e => by
      rw [show k = 0 by omega,entry0]) p).mpr hp
  · have h0 := pos1 h hp
    obtain ⟨hpi,ha,hlt,hmin⟩ := (ParR_one_iff _ _ _).mp hp
    have hai : AncR C 0 p i := ha
    have hi := AncR_entry_lt hai
    refine (ParR_one_iff _ _ _).mpr ⟨hpi,(anc0 _ _ _).mpr ha,?_,fun m u v w => ?_⟩
    · simp only [entry1,bit,if_neg h0.ne',if_neg (by omega : (C[i]!)[0]! ≠ 0)]
      omega
    · have hmi := (anc0 _ _ _).mp w
      have := hmin m u v hmi
      have := AncR_entry_lt (AncR0_mid hai hmi u)
      simp only [entry1,bit,if_neg (by omega : (C[m]!)[0]! ≠ 0)]
      split <;> omega
  · obtain ⟨h0,h1⟩ := pos2 h hp
    obtain ⟨hpi,ha,hlt,hmin⟩ := (ParR_two_iff' _ _ _).mp hp
    have hai : AncR C 1 p i := ha
    have hi := AncR_entry_lt (AncR_zero_of hai)
    have hi1 := AncR_entry_lt hai
    refine (ParR_two_iff' _ _ _).mpr ⟨hpi,(anc1 h0).mpr ha,?_,fun m u v w => ?_⟩
    · simp only [entry2,bit,if_neg h0.ne',if_neg h1.ne']
      split_ifs <;> omega
    · have hmi := (anc0 _ _ _).mp (AncR_zero_of (show AncR (lift C) 1 m i from w))
      have hm0 := AncR_entry_lt (AncR0_mid (AncR_zero_of hai) hmi u)
      have hm1 := AncR_entry_lt (AncR1_of_between hai hmi u)
      have := hmin m u v ((anc1 (by omega : 0 < (C[m]!)[0]!)).mp w)
      simp only [entry2,bit]
      split_ifs <;> omega

/-! ## Selection of the original row in the image -/

structure Same (S D : Mat) (k : Nat) : Prop where
  len : D.length = S.length
  pre : ∀ i, i < S.length-1 → D[i]! = S[i]!
  low : ∀ j, j ≤ k → (D[S.length-1]!)[j]! = (S[S.length-1]!)[j]!

theorem Same.trans {S D E : Mat} {k : Nat} (h : Same S D k) (g : Same D E k) :
    Same S E k := by
  refine ⟨g.len.trans h.len,fun i hi => ?_,fun j hj => ?_⟩
  · rw [g.pre i (by rw [h.len];exact hi),h.pre i hi]
  · have := g.low j hj
    rw [h.len] at this
    exact this.trans (h.low _ hj)

theorem select {S : Mat} (hv : Valid 2 S) {k p : Nat} (hk : k < 3)
    (hp : ParR S k p (S.length-1)) :
    ∃ D, Valid 2 D ∧ Same S D k ∧ ReflTransGen (CStep 2) S D ∧
      badRootR 3 D = some p ∧ m0L 3 D = k := by
  generalize he : rkL 2 S = o
  induction o using WellFoundedLT.induction generalizing S with
  | _ o ih =>
    obtain ⟨hle,r,hb⟩ := root_ge hk hp
    rcases eq_or_lt_of_le hle with e | e
    · have h := badRootR_ParR hb
      rw [← e] at h
      rw [ParR_unique hp h]
      exact ⟨S,hv,⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩,.refl,hb,e.symm⟩
    let D := (expandRL 3 1 S).take S.length
    have hr := badRootR_lt hb
    have hvd := valid_take (valid_expandRL hv 1) S.length
    have hlen : D.length = S.length := by
      unfold D
      rw [List.length_take,expandRL_length_some hb 1]
      omega
    have hsame : Same S D k := by
      refine ⟨hlen,fun i hi => ?_,fun j hj => ?_⟩
      · obtain ⟨Z,hZ⟩ := expandRL_eq_dropLast_append 1 hv
        unfold D
        rw [getElem!_take_of_lt _ (by omega),hZ,getElem!_append_left _ _
          (by rw [List.length_dropLast];exact hi),getElem!_dropLast',if_pos hi]
      · unfold D
        rw [getElem!_take_of_lt _ (by omega),root_first hb j (by omega),if_pos (by omega)]
    have hpd : ParR D k p (D.length-1) := by
      rw [hlen]
      apply (ParR_congr_upto S D k _ _ p).mp hp
      intro i j hi hj
      rcases eq_or_lt_of_le hi with rfl | lt
      · exact (hsame.low j hj).symm
      · rw [hsame.pre i lt]
    have hl : rkL 2 D < o := by
      rw [← he]
      exact lt_of_le_of_lt (rkL_take_le (valid_expandRL hv 1) _)
        (rkL_lt hv (by rintro rfl; simp at hr) 1)
    obtain ⟨E,hve,hs,he',hroot,hm⟩ := ih _ hl hvd hpd rfl
    have hd : ReflTransGen (CStep 2) S D := by
      apply ReflTransGen.head (show CStep 2 S (expandRL 3 1 S) from ⟨1,rfl⟩)
      have H := rt_prefix D ((expandRL 3 1 S).drop S.length) (r := 2)
      unfold D at H ⊢
      rw [List.take_append_drop] at H
      exact H (valid_expandRL hv 1)
    exact ⟨E,hve,hsame.trans hs,hd.trans he',hroot,hm⟩

variable {D : Mat}

theorem anc_prefix {S D : Mat} {p i : Nat} (he : ∀ j ≤ i, D[j]! = S[j]!) :
    AncR D 1 p i ↔ AncR S 1 p i := by
  have e0 (m : Nat) : AncR D 0 m i ↔ AncR S 0 m i := by
    rw [AncR0_iff,AncR0_iff]
    refine and_congr_right fun hm => ?_
    exact forall_congr' fun u => forall_congr' fun _ => forall_congr' fun hu => by
      rw [he m hm.le,he u hu]
  rw [AncR1_iff,AncR1_iff,e0]
  refine and_congr_right fun h => ?_
  rw [he p ((AncR0_iff _ _ _).mp h).1.le,he i le_rfl]
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun m => forall_congr' fun _ => forall_congr' fun hm => by
    rw [e0,he m hm.le]

theorem bridge {k : Nat} (ha : Same (lift C) D k) : Same (lift C) D k ∧
    D.length = C.length ∧ (∀ i, i < C.length-1 → D[i]! = (lift C)[i]!) ∧
    ∀ j, j ≤ k → (D[C.length-1]!)[j]! = ((lift C)[C.length-1]!)[j]! := by
  exact ⟨ha,by rw [ha.len,len],by simpa using ha.pre,by simpa using ha.low⟩

theorem pos_root (h : Good C) (hb : badRootR 3 C = some r) (hm : 0 < m0L 3 C) :
    0 < (C[r]!)[0]! := by
  have hp := badRootR_ParR hb
  have ht := m0L_lt (by omega : 0 < 3) C
  rcases (show m0L 3 C = 1 ∨ m0L 3 C = 2 by omega) with e | e <;> rw [e] at hp
  · exact pos1 h hp
  · exact (pos2 h hp).1

/-! ## Agreement on every copied column -/

theorem copy_eq (h : Good C) (hb : badRootR 3 C = some r)
    (hd : badRootR 3 D = some r) (ha : Same (lift C) D (m0L 3 C))
    (hm : m0L 3 D = m0L 3 C) (hL : C.length-1-r = L)
    (hq : q ≤ N) (hs : s < L) (k : Nat) (hk : k < 3) :
    ((expandRL 3 N D)[r+(q*L+s)]!)[k]! = ((lift (expandRL 3 N C))[r+(q*L+s)]!)[k]! := by
  obtain ⟨_,hl,he,hlast⟩ := bridge ha
  have hr := badRootR_lt hb
  have hdL : D.length-1-r = L := by rw [hl,hL]
  have hu : r+s < C.length-1 := by omega
  have hv : bit ((expandRL 3 N C)[r+(q*L+s)]!)[0]! = bit (C[r+s]!)[0]! := by
    rw [row0_cpos hb hL hq hs]
    split
    · rename_i hm'
      have := pos_root h hb hm'
      have := Rbase hb hu
      simp only [bit]; split_ifs <;> omega
    · rw [Nat.add_zero]
  interval_cases k
  · rw [entry0,row0_cpos hb hL hq hs,row0_cpos hd hdL hq hs,he _ hu,
      he r (by omega),hl,hlast 0 (by omega),entry0,entry0,entry0,hm]
  · rw [entry1,hv,expandRL_get_cpos hd hdL hq hs 1 (by omega),
      expandRL_get_cpos hb hL hq hs 1 (by omega),he _ hu,entry1,hm]
    by_cases h2 : 1 < m0L 3 C
    · have hp := pos_root h hb (by omega)
      have h0 := AncR_entry_lt (root_anc hb)
      have e := anc_prefix (D := D) (S := lift C) (p := r) (i := r+s)
        (fun j hj => he _ (by omega))
      rw [e,anc1 hp,he r (by omega),hl,hlast 1 h2.le,entry1,entry1]
      have diff : (C[C.length-1]!)[1]! + bit (C[C.length-1]!)[0]! -
          ((C[r]!)[1]! + bit (C[r]!)[0]!) = (C[C.length-1]!)[1]! - (C[r]!)[1]! := by
        simp only [bit,if_neg hp.ne',if_neg (show (C[C.length-1]!)[0]! ≠ 0 by omega)]
        omega
      rw [diff]
      omega
    · rw [if_neg (fun w => h2 w.1),if_neg (fun w => h2 w.1)]
      omega
  · have h1 : bit ((expandRL 3 N C)[r+(q*L+s)]!)[1]! = bit (C[r+s]!)[1]! := by
      have := row1_cpos (N := N) h.2.1 h.1.2 hb hL hq hs
      unfold bit
      split_ifs <;> first | rfl | (have hnew := this.2 (by omega); omega)
    rw [entry2,hv,h1,row2_cpos hb hL hq hs,row2_cpos hd hdL hq hs,he _ hu,entry2]

theorem commute (h : Good C) (hb : badRootR 3 C = some r)
    (hd : badRootR 3 D = some r) (ha : Same (lift C) D (m0L 3 C))
    (hm : m0L 3 D = m0L 3 C) (hv : Valid 2 D) (n : Nat) :
    expandRL 3 n D = lift (expandRL 3 n C) := by
  obtain ⟨_,hl,he,_⟩ := bridge ha
  have hr := badRootR_lt hb
  have e : (expandRL 3 n D).length = (lift (expandRL 3 n C)).length := by
    rw [len,expandRL_length_some hd n,expandRL_length_some hb n,hl]
  apply ext_getElem!' e
  intro i hi
  rw [e,len,expandRL_length_some hb n] at hi
  by_cases hir : i < r
  · rw [expandRL_get_pre hd n hir,he _ (by omega),lift_get _ _ (by omega),
      lift_get _ _ (by rw [expandRL_length_some hb n];exact hi),expandRL_get_pre hb n hir]
  let L := C.length-1-r
  have hL : C.length-1-r = L := rfl
  have hl' : 0 < L := by omega
  rw [hL] at hi
  obtain ⟨q,s,hs,rfl⟩ : ∃ q s, s < L ∧ i = r+(q*L+s) :=
    ⟨(i-r)/L,(i-r)%L,Nat.mod_lt _ hl',by rw [Nat.div_add_mod'];omega⟩
  have hq : q ≤ n := by
    by_contra! u
    have := Nat.mul_le_mul_right L (show n+1 ≤ q from u)
    omega
  have hidx : r+(q*L+s) < (expandRL 3 n D).length := by
    rw [e,len,expandRL_length_some hb n,hL];exact hi
  exact col_ext3 (valid_expandRL hv n _ (getElem!_mem _ _ hidx))
    (lift_valid _ _ (getElem!_mem _ _ (e ▸ hidx))) (copy_eq h hb hd ha hm hL hq hs)

theorem simulate (h : Good C) (hne : C ≠ []) (n : Nat) :
    ReflTransGen (CStep 2) (lift C) (lift (expandRL 3 n C)) ∧
    rkL 2 (lift (expandRL 3 n C)) < rkL 2 (lift C) := by
  have hn : lift C ≠ [] := by simpa [lift] using hne
  cases hb : badRootR 3 C with
  | none =>
    have e : expandRL 3 n C = C.dropLast := by rw [expandRL,hb]
    have he : lift (expandRL 3 n C) = expandRL 3 0 (lift C) := by
      rw [e,expandRL_zero _ _ (lift_valid C)]
      simp [lift]
    rw [he]
    exact ⟨.single ⟨0,rfl⟩,rkL_lt (lift_valid C) hn 0⟩
  | some r =>
    have hk := m0L_lt (by omega : 0 < 3) C
    have hp := par_lift h hk (badRootR_ParR hb)
    rw [← len C] at hp
    obtain ⟨D,hv,ha,hle,hd,hm⟩ := select (lift_valid C) hk hp
    have hdne : D ≠ [] := by
      have := ha.len
      have := List.length_pos_iff.mpr hn
      exact List.length_pos_iff.mp (by omega)
    rw [← commute h hb hd ha hm hv n]
    exact ⟨hle.tail ⟨n,rfl⟩,lt_of_lt_of_le (rkL_lt hv hdne n)
      (rkL_le_of_rt (lift_valid C) hle).1⟩

/-! ## Comparison of ranks -/

theorem rank_aux : ∀ M : AllLState 2, Good M.1 → rkL 2 M.1 ≤ rkL 2 (lift M.1) := by
  intro M
  induction M using WellFounded.induction (bmsAllL_wf 2) with
  | _ M ih =>
    intro h
    by_cases hn : M.1 = []
    · rw [hn,rkL_nil]; exact zero_le
    rw [rkL_step M.2 hn]
    refine Ordinal.iSup_le fun n => succ_le_of_lt ?_
    exact lt_of_le_of_lt (ih ((bmsAllL 2).step M n) (rel_of_ne M hn n) (h.step n))
      (simulate h hn n).2

theorem lift_gen (n : Nat) : lift (dsE 3 n) = bgen3 n := by
  rw [lift,dsE,List.map_map,bgen3]
  apply List.map_congr_left
  intro i _
  change [i, i-1+bit i,i-2+bit i+bit (i-1)] = [i,i,i]
  simp only [List.cons.injEq,bit]
  split_ifs <;> simp <;> omega

theorem gen_le (n : Nat) :
    Rewrite.rank (dbmsL_wf 2) (genL 2 n) ≤ rkL 2 (bgen3 n) := by
  rw [rank_dbmsL_eq_rkL,genL_val,← lift_gen]
  exact rank_aux ⟨dsE 3 n,by intro v hv;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv;simp⟩ (Good.gen n)

theorem upper :
    ⨆ l : (dbmsL 2).State, succ (Rewrite.rank (dbmsL_wf 2) l)
      ≤ ⨆ l : (bmsL 2).State, succ (@IsWellFounded.rank _ (bmsL 2).Rel ⟨bmsL_wf 2⟩ l) := by
  haveI : IsWellFounded (bmsL 2).State (bmsL 2).Rel := ⟨bmsL_wf 2⟩
  refine Ordinal.iSup_le fun l => ?_
  obtain ⟨n,hn⟩ := rank_le_gen 2 l
  refine le_trans (succ_le_succ ?_) (Ordinal.le_iSup
    (fun l : (bmsL 2).State => succ (IsWellFounded.rank (bmsL 2).Rel l)) ((bmsLStd 2).gen n))
  rw [rank_bmsL_gen_eq_rkL]
  exact le_trans hn (gen_le n)

theorem heights_eq :
    (⨆ l : (dbmsL 2).State, succ (Rewrite.rank (dbmsL_wf 2) l)) =
      ⨆ l : (bmsL 2).State, succ (@IsWellFounded.rank _ (bmsL 2).Rel ⟨bmsL_wf 2⟩ l) :=
  le_antisymm upper iSup_rank_bmsL_two_le_dbmsL

/-! ## The computable embedding and the order isomorphism -/

theorem standard {C : Mat} (hc : DStdL 2 C) : Good C ∧ BStd 2 (lift C) := by
  obtain ⟨n,hr⟩ := reaches_d hc
  clear hc
  induction hr with
  | refl =>
    refine ⟨Good.gen n,?_⟩
    change BStd 2 (lift (dsE 3 n))
    rw [lift_gen]
    exact ((bmsLStd 2).gen n).2
  | @tail A B _ step ih =>
    obtain ⟨m,rfl⟩ := step
    obtain ⟨h,hs⟩ := ih
    refine ⟨h.step m,?_⟩
    by_cases e : A = []
    · subst A;exact hs
    have path := (simulate h e m).1
    clear h
    generalize lift (expandRL 3 m A) = Z at path ⊢
    induction path with
    | refl => exact hs
    | tail _ s ih =>
      obtain ⟨k,rfl⟩ := s
      exact (b_domain 2).closed _ ih k

theorem col_strict {a b : List Nat} (ha : a.length = 3) (hb : b.length = 3)
    (hab : a < b) : col a < col b := by
  obtain ⟨u,v,w,rfl⟩ : ∃ u v w, a = [u,v,w] := by
    exact ⟨a[0]!,a[1]!,a[2]!,col_ext3 ha rfl (by intro i hi; interval_cases i <;> rfl)⟩
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, b = [x,y,z] := by
    exact ⟨b[0]!,b[1]!,b[2]!,col_ext3 hb rfl (by intro i hi; interval_cases i <;> rfl)⟩
  have e : ¬ ([] : List Nat) < [] := lt_irrefl _
  change [u,v+bit u,w+bit u+bit v] < [x,y+bit x,z+bit x+bit y]
  simp only [List.cons_lt_cons_iff,e] at hab ⊢
  rcases hab with h | ⟨rfl,h | ⟨rfl,h | ⟨_,h⟩⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl,Or.inl (by omega)⟩
  · exact Or.inr ⟨rfl,Or.inr ⟨rfl,Or.inl (by omega)⟩⟩
  · contradiction

theorem strict {C D : Mat} (hc : Valid 2 C) (hd : Valid 2 D) (h : C < D) : lift C < lift D := by
  change List.Lex (· < ·) C D at h
  induction h with
  | nil => exact List.Lex.nil
  | @rel a b l l' h =>
    exact List.Lex.rel (col_strict (hc _ (by simp)) (hd _ (by simp)) h)
  | @cons a l l' _ ih =>
    exact List.Lex.cons (ih (fun x h => hc x (List.mem_cons_of_mem _ h))
      (fun x h => hd x (List.mem_cons_of_mem _ h)))

def embed (a : Subtype (DStdL 2)) : Subtype (BStd 2) := ⟨lift a.1,(standard a.2).2⟩

theorem embed_mono : StrictMono embed := fun a b h =>
  strict ((d_domain 2).valid _ a.2) ((d_domain 2).valid _ b.2) h

theorem miss : ¬Function.Surjective embed := by
  have h : BStd 2 [[0,0,0],[1,1,0]] :=
    (b_domain 2).closed _ (show BStd 2 (bgen3 1) from ((bmsLStd 2).gen 1).2) 1
  intro hs
  obtain ⟨a,ha⟩ := hs ⟨_,h⟩
  have he : lift a.1 = [[0,0,0],[1,1,0]] := congrArg Subtype.val ha
  have h0 := entry0 a.1 1
  have h2 := entry2 a.1 1
  rw [he] at h0 h2
  change 1 = _ at h0
  change 0 = _ at h2
  rw [← h0,show bit 1 = 1 by rfl] at h2
  omega

theorem height_formula {P : Mat → Prop} (d : Domain 2 P) :
    height d = ⨆ x : Subtype P, succ (rkL 2 x.1) := by
  apply le_antisymm
  · by_contra! h
    have he := (range_value d).symm ▸ (show _ ∈ Set.Iio (height d) from h)
    obtain ⟨a,ha⟩ := he
    have hl := Ordinal.le_iSup (fun x : Subtype P => succ (rkL 2 x.1)) a
    change @Ordinal.typein (Subtype P) (· < ·) d.wo a = _ at ha
    rw [d.typein_eq] at ha
    exact (lt_succ _).not_ge (hl.trans ha.ge)
  · refine Ordinal.iSup_le fun a => succ_le_of_lt ?_
    rw [← d.typein_eq]
    letI := d.wo
    exact typein_lt_type _ _

theorem same_type : height (d_domain 2) = height (b_domain 2) := by
  rw [height_formula,height_formula]
  have hd : (fun l : (dbmsL 2).State => Rewrite.rank (dbmsL_wf 2) l) =
      (fun l : Subtype (DStdL 2) => rkL 2 l.1) := funext (rank_dbmsL_eq_rkL 2)
  have hb : (fun l : (bmsL 2).State => @IsWellFounded.rank _ (bmsL 2).Rel ⟨bmsL_wf 2⟩ l) =
      (fun l : Subtype (BStd 2) => rkL 2 l.1) := funext (rank_bmsL 2)
  have h := heights_eq
  simp only [funext_iff] at hd hb
  simp_rw [hd,hb] at h
  exact h

noncomputable def iso : Subtype (DStdL 2) ≃o Subtype (BStd 2) := by
  letI := (d_domain 2).wo
  letI := (b_domain 2).wo
  exact OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp same_type))

theorem iso_rank (a : Subtype (DStdL 2)) : rkL 2 (iso a).1 = rkL 2 a.1 := by
  letI := (d_domain 2).wo
  letI := (b_domain 2).wo
  rw [← (d_domain 2).typein_eq,← (b_domain 2).typein_eq]
  exact typein_apply iso.toRelIsoLT.toInitialSeg a

theorem generator_one_strict :
    rkL 2 (dsE 3 1) < rkL 2 (lift (dsE 3 1)) := by
  have h : Valid 2 [[0,0,0],[1,1,0]] := by simp [Valid]
  exact lt_trans (rkL_lt h (by simp) 1)
    (rkL_lt (lift_valid (dsE 3 1)) (by simp [lift,dsE]) 1)

theorem cofinal (a : Subtype (BStd 2)) : ∃ b, a ≤ embed b := by
  obtain ⟨n,hn⟩ := reaches_b a.2
  have hv : DStdL 2 (dsE 3 n) := ((dbmsLStd 2).gen n).2
  refine ⟨⟨_,hv⟩,?_⟩
  change a.1 ≤ lift (dsE 3 n)
  rw [lift_gen]
  exact rt_lex_le (valid_bgen3 n) hn


/-! ## The unique rank-preserving correspondence

The two orders agree on reachability and both maps are cofinal on
immediate successors. In the reverse direction, the zeroth expansion
of 000 111 requires exactly three steps from 000 100 210 321. In the
forward direction the zeroth expansion at 000 100 forces a uniform
reindexing to fix zero, which is impossible at 000 100 210 321.
-/

section Correspondence

abbrev D3 := Subtype (DStdL 2)
abbrev B3 := Subtype (BStd 2)

theorem iso_reach (a b : D3) :
    ReflTransGen (CStep 2) a.1 b.1 ↔ ReflTransGen (CStep 2) (iso a).1 (iso b).1 := by
  rw [(d_domain 2).reach a.2 b.2,(b_domain 2).reach (iso a).2 (iso b).2]
  exact (iso.le_iff_le (x := b) (y := a)).symm

theorem iso_unique (f : D3 → B3) (h : ∀ a, rkL 2 (f a).1 = rkL 2 a.1) : f = iso := by
  funext a
  exact (b_domain 2).inj ((h a).trans (iso_rank a).symm)

theorem iso_eq {a : D3} {b : B3} (h : rkL 2 a.1 = rkL 2 b.1) : iso a = b :=
  (b_domain 2).inj ((iso_rank a).trans h)

abbrev source (n : ℕ) : D3 := (dbmsLStd 2).gen n
abbrev target (n : ℕ) : B3 := (bmsLStd 2).gen n

theorem iso_gen : iso (source 3) = target 1 := by
  apply iso_eq
  have h := rank_genL_two_three_eq_bms
  change Rewrite.rank (dbmsL_wf 2) (genL 2 3) = Rewrite.rank (bmsL_wf 2) ((bmsLStd 2).gen 1) at h
  rw [rank_dbmsL_eq_rkL,rank_bmsL] at h
  exact h

abbrev dstep (a : D3) (n : ℕ) : D3 := ⟨_,(d_domain 2).closed _ a.2 n⟩
abbrev bstep (a : B3) (n : ℕ) : B3 := ⟨_,(b_domain 2).closed _ a.2 n⟩

theorem iso_first : iso (source 1) = bstep (bstep (target 1) 1) 1 := iso_eq rfl

theorem iso_zero : iso (source 0) = target 0 := iso_eq rfl

theorem reverse_skip (n : ℕ) :
    dstep (iso.symm (target 1)) n ≠ iso.symm (bstep (target 1) 0) := by
  have h : bstep (target 1) 0 = target 0 := rfl
  rw [h,← iso_gen, ← iso_zero,iso.symm_apply_apply,iso.symm_apply_apply]
  intro he
  have e : (expandRL 3 n (dsE 3 3)).length = 1 := congrArg (fun a : D3 => a.val.length) he
  rw [expandRL_length_some (badRootR_dsE 2),dsE_length] at e
  omega

theorem reverse_three :
    dstep (dstep (dstep (iso.symm (target 1)) 0) 0) 0 = iso.symm (bstep (target 1) 0) := by
  have h : bstep (target 1) 0 = target 0 := rfl
  rw [h,← iso_gen, ← iso_zero,iso.symm_apply_apply,iso.symm_apply_apply]
  rfl

theorem no_reindex :
    ¬ ∃ ρ : ℕ → ℕ, ∀ (a : D3) n, iso (dstep a n) = bstep (iso a) (ρ n) := by
  rintro ⟨ρ,hρ⟩
  have h := hρ (source 1) 0
  rw [show dstep (source 1) 0 = source 0 by rfl,iso_zero,iso_first] at h
  have e : 1 = (expandRL 3 (ρ 0) [[0,0,0],[1,0,0]]).length :=
    congrArg (fun a : B3 => a.val.length) h
  rw [expandRL_length_some (show badRootR 3 [[0,0,0],[1,0,0]] = some 0 by rfl)] at e
  simp at e
  have h3 := hρ (source 3) 0
  rw [iso_gen,e] at h3
  exact reverse_skip 0 (by rw [← h3, ← iso_gen, iso.symm_apply_apply, iso.symm_apply_apply])

theorem step_length (a : Mat) (n : ℕ) : a.length - 1 ≤ (expandRL 3 n a).length := by
  cases e : badRootR 3 a with
  | none => simp [expandRL,e]
  | some p =>
    rw [expandRL_length_some e]
    have h := Nat.le_mul_of_pos_left (a.length - 1 - p) (show 0 < n + 1 by omega)
    omega

theorem reverse_skip_two (m n : ℕ) :
    dstep (dstep (iso.symm (target 1)) m) n ≠ iso.symm (bstep (target 1) 0) := by
  have h : bstep (target 1) 0 = target 0 := rfl
  rw [h,← iso_gen, ← iso_zero,iso.symm_apply_apply,iso.symm_apply_apply]
  intro he
  have e : (expandRL 3 n (expandRL 3 m (dsE 3 3))).length = 1 :=
    congrArg (fun a : D3 => a.val.length) he
  have hu := step_length (expandRL 3 m (dsE 3 3)) n
  have hv := step_length (dsE 3 3) m
  rw [e] at hu
  rw [dsE_length] at hv
  omega

theorem iso_empty (a : D3) : (iso a).1 = [] ↔ a.1 = [] := by
  have e : iso (dstep (source 0) 0) = bstep (target 0) 0 := iso_eq rfl
  exact ⟨fun h => congrArg Subtype.val (iso.injective ((show iso a = bstep (target 0) 0 from
    Subtype.ext h).trans e.symm)), fun h => congrArg Subtype.val
      ((congrArg iso (show a = dstep (source 0) 0 from Subtype.ext h)).trans e)⟩

theorem iso_cofinal (a : D3) (n : ℕ) :
    ∃ m, ReflTransGen (CStep 2) (iso (dstep a m)).1 (bstep (iso a) n).1 := by
  by_cases h : a.1 = []
  · refine ⟨0, ?_⟩
    have ed : dstep a 0 = a := Subtype.ext (show expandRL 3 0 a.1 = a.1 by rw [h,expandRL_nil])
    rw [ed]
    change ReflTransGen _ (iso a).1 (expandRL 3 n (iso a).1)
    rw [(iso_empty a).mpr h,expandRL_nil]
  have hb : bstep (iso a) n < iso a :=
    ((b_domain 2).order _ _).mpr (rkL_lt (b_valid _ (iso a).2) (mt (iso_empty a).mp h) n)
  let b := iso.symm (bstep (iso a) n)
  have hl : b < a := iso.lt_iff_lt.mp (by simp only [b,iso.apply_symm_apply]; exact hb)
  have hr := ((d_domain 2).reach a.2 b.2).mpr hl.le
  rcases hr.cases_head with he|⟨_,⟨k,rfl⟩,hp⟩
  · exact absurd (Subtype.ext he) hl.ne'
  · refine ⟨k,?_⟩
    simpa only [b,iso.apply_symm_apply] using (iso_reach (dstep a k) b).mp hp

theorem inverse_cofinal (a : B3) (n : ℕ) :
    ∃ m, ReflTransGen (CStep 2) (iso.symm (bstep a m)).1 (dstep (iso.symm a) n).1 := by
  obtain ⟨a, rfl⟩ := iso.surjective a
  rw [iso.symm_apply_apply]
  by_cases h : a.1 = []
  · refine ⟨0, ?_⟩
    have eb : bstep (iso a) 0 = iso a := Subtype.ext
      (show expandRL 3 0 (iso a).1 = (iso a).1 by rw [(iso_empty a).mpr h,expandRL_nil])
    rw [eb,iso.symm_apply_apply]
    change ReflTransGen _ a.1 (expandRL 3 n a.1)
    rw [h,expandRL_nil]
  have hl : dstep a n < a :=
    ((d_domain 2).order _ _).mpr (rkL_lt ((d_domain 2).valid _ a.2) h n)
  have hr := ((b_domain 2).reach (iso a).2 (iso (dstep a n)).2).mpr (iso.strictMono hl).le
  rcases hr.cases_head with he|⟨_,⟨k,rfl⟩,hp⟩
  · exact absurd (iso.injective (Subtype.ext he)) hl.ne'
  · refine ⟨k, (iso_reach _ _).mpr ?_⟩
    rw [iso.apply_symm_apply]
    exact hp

end Correspondence
end Googology.Trans.DBMS.Diagonal
