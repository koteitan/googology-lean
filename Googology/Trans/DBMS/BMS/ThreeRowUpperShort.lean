import Googology.Trans.DBMS.BMS.ThreeRowUpperPushBMS

/-!
# Choosing the parent row and short pushes of trio matrices

When a row of the last column has a parent, a standard prefix can use
that row for the first copied column. Truncate after the new column
and repeat while the actual expansion uses a higher row. The lower rows
up to the chosen row stay the same, and the rank strictly decreases.

This gives two operations on adjacent columns: duplicate the first or
inherit its last two entries. These operations settle the distance-two
case in the reduction for the second diagonal generator. Matching windows
of any length, in particular all trio generators, are prefixes of one
ordinary expansion. The remaining condition is stated in T3nLongPush.
-/
namespace Googology.Trans.DBMS
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Classical

variable {S : List (List Nat)} {x y : Nat}

theorem root_ge {S : List (List Nat)} {k p : Nat} (hk : k < 3)
    (hp : ParR S k p (S.length-1)) :
    k ≤ m0L 3 S ∧ ∃ r, badRootR 3 S = some r := by
  have he : (parAtR S k (S.length-1)).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨p,(parAtR_eq_some _ _ _ _).mpr hp⟩
  have hl := ParR_lt hp
  have hn : S.isEmpty = false := by simp; rintro rfl; simp at hl
  refine ⟨Nat.le_findGreatest (by omega : k ≤ 3-1) he, ?_⟩
  rw [badRootR, hn]
  exact Option.isSome_iff_exists.mp (Nat.findGreatest_spec
    (P := fun i => (parAtR S i (S.length-1)).isSome = true) (by omega : k ≤ 3-1) he)

theorem root_first {S : List (List Nat)} {p : Nat} (hb : badRootR 3 S = some p)
    (k : Nat) (hk : k < 3) :
    ((expandRL 3 1 S)[S.length-1]!)[k]! =
      if k < m0L 3 S then (S[S.length-1]!)[k]! else (S[p]!)[k]! := by
  have hp := badRootR_lt hb
  have he := expandRL_get_cpos (N := 1) hb rfl (q := 1) le_rfl
    (by omega : 0 < S.length - 1 - p) k hk
  rw [Nat.one_mul, Nat.one_mul, Nat.add_zero, Nat.add_zero,
    Nat.add_sub_of_le (by omega : p ≤ S.length-1)] at he
  simp only [true_or, and_true] at he
  rw [he]
  split
  · rename_i h
    have ha : AncR S k p (S.length-1) := by
      have hm := m0L_lt (by omega : 0 < 3) S
      have hr := badRootR_ParR hb
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact AncR_zero_of (Relation.TransGen.single hr : AncR S (m0L 3 S) p _)
      rw [show k = 1 by omega]
      rw [show m0L 3 S = 2 by omega] at hr
      exact (ParR_two_iff' S _ _).mp hr |>.2.1
    exact Nat.add_sub_of_le (AncR_entry_lt ha).le
  · exact Nat.add_zero _

theorem peel_first {P : List (List Nat)} {a : List Nat} {r : Nat}
    (hs : TrioStdL (P ++ [a])) (hb : badRootR 3 (P ++ [a]) = some r) :
    ∃ b, TrioStdL (P ++ [b]) ∧ rkL 2 (P ++ [b]) < rkL 2 (P ++ [a]) ∧
      ∀ k, k < 3 → b[k]! = if k < m0L 3 (P ++ [a]) then a[k]! else (P[r]!)[k]! := by
  let S := P ++ [a]
  have hr := badRootR_lt hb
  simp only [List.length_append,List.length_singleton] at hr
  have hl : S.length = P.length+1 := by simp [S]
  have he : P.length < (expandRL 3 1 S).length := by
    rw [expandRL_length_some hb 1, hl]; omega
  have hv := valid_trioStdL hs
  obtain ⟨Z,hZ⟩ := expandRL_eq_dropLast_append 1 hv
  rw [List.dropLast_concat] at hZ
  have ht : (expandRL 3 1 S).take (P.length+1) = P ++ [(expandRL 3 1 S)[P.length]!] := by
    rw [getElem!_pos (expandRL 3 1 S) _ he, List.take_succ_eq_append_getElem he]
    congr 1
    change (expandRL 3 1 (P ++ [a])).take P.length = P
    rw [hZ, List.take_left]
  refine ⟨_, ht ▸ trioStdL_take (.step 1 hs) (P.length+1), ?_, ?_⟩
  · rw [← ht]
    exact lt_of_le_of_lt (rkL_take_le (valid_expandRL hv 1) _) (rkL_lt hv (by simp) 1)
  · intro k hk
    have e := root_first hb k hk
    rw [hl, Nat.add_sub_cancel, getElem!_append_left _ _ (by omega : r < P.length),
      show (P ++ [a])[P.length]! = a from getElem!_append_right P [a] 0] at e
    exact e

/-- The first copied column is available at any row where a parent exists. -/
theorem choose_row {P : List (List Nat)} {a : List Nat} {k p : Nat}
    (hs : TrioStdL (P ++ [a])) (hk : k < 3) (hp : ParR (P ++ [a]) k p P.length) :
    ∃ b, TrioStdL (P ++ [b]) ∧
      ∀ i, i < 3 → b[i]! = if i < k then a[i]! else (P[p]!)[i]! := by
  generalize he : rkL 2 (P ++ [a]) = o
  induction o using WellFoundedLT.induction generalizing a with
  | _ o ih =>
    have hp'' : ParR (P ++ [a]) k p ((P ++ [a]).length-1) := by simpa using hp
    obtain ⟨hm, r, hb⟩ := root_ge hk hp''
    obtain ⟨b, hsb, hl, hv⟩ := peel_first hs hb
    rcases eq_or_lt_of_le hm with eq | lt
    · have hr := badRootR_ParR hb
      rw [← eq] at hr
      rw [ParR_unique hp'' hr, eq]
      exact ⟨b, hsb, hv⟩
    · have hlow (i : Nat) (hi : i ≤ k) : b[i]! = a[i]! := by
        rw [hv i (by omega), if_pos (by omega)]
      have hp2 : ParR (P ++ [b]) k p P.length := by
        refine (ParR_congr_upto _ _ k P.length ?_ p).mp hp
        intro m i hm hi
        rcases eq_or_lt_of_le hm with rfl | h
        · rw [show (P ++ [a])[P.length]! = a from getElem!_append_right P [a] 0,
              show (P ++ [b])[P.length]! = b from getElem!_append_right P [b] 0, hlow i hi]
        · rw [getElem!_append_left _ _ h, getElem!_append_left _ _ h]
      rw [he] at hl
      obtain ⟨c,hsc,hc⟩ := ih _ hl hsb hp2 rfl
      refine ⟨c,hsc,fun i hi => ?_⟩
      rw [hc i hi]
      split
      · exact hlow i (by omega)
      · rfl

theorem duplicate {P : List (List Nat)} {a b : List Nat}
    (hs : TrioStdL (P ++ [a,b])) (hlt : a[0]! < b[0]!) :
    TrioStdL (P ++ [a,a]) := by
  have hd : (P ++ [a] ++ [b])[(P ++ [a]).length]! = b :=
    getElem!_append_right _ [b] 0
  have ha : (P ++ [a])[P.length]! = a := getElem!_append_right _ [a] 0
  have h : TrioStdL (P ++ [a] ++ [b]) := by simpa using hs
  have hp : ParR (P ++ [a] ++ [b]) 0 P.length (P ++ [a]).length := by
    have hl : P.length < (P ++ [a]).length := by simp
    refine ⟨hl, ?_, ?_⟩
    · rw [hd, getElem!_append_left _ _ hl, ha]
      exact hlt
    · simp
      intros
      omega
  obtain ⟨c,hc,hv⟩ := choose_row h (by omega) hp
  have e : c = a := by
    refine col_ext3 (valid_trioStdL hc _ (by simp)) (valid_trioStdL hs _ (by simp)) ?_
    intro i hi
    rw [hv i hi, if_neg (by omega),ha]
  subst c
  simpa using hc

theorem inherit {P : List (List Nat)} {a b : List Nat}
    (hs : TrioStdL (P ++ [a,b])) (hlt : a[0]! < b[0]!) (hlt' : a[1]! < b[1]!) :
    TrioStdL (P ++ [a,[b[0]!,a[1]!,a[2]!]]) := by
  have hd : (P ++ [a] ++ [b])[(P ++ [a]).length]! = b :=
    getElem!_append_right _ [b] 0
  have ha : (P ++ [a])[P.length]! = a := getElem!_append_right _ [a] 0
  have h : TrioStdL (P ++ [a] ++ [b]) := by simpa using hs
  have hp : ParR (P ++ [a] ++ [b]) 1 P.length (P ++ [a]).length := by
    have hl : P.length < (P ++ [a]).length := by simp
    apply (ParR_one_iff _ _ _).mpr
    refine ⟨hl, .single ⟨hl,?_,?_⟩,?_,?_⟩
    · rw [hd, getElem!_append_left _ _ hl, ha]; exact hlt
    · simp; intros; omega
    · rw [hd, getElem!_append_left _ _ hl, ha]; exact hlt'
    · simp; intros; omega
  obtain ⟨c,hc,hv⟩ := choose_row h (by omega) hp
  have e : c = [b[0]!,a[1]!,a[2]!] := by
    refine col_ext3 (valid_trioStdL hc _ (by simp)) rfl ?_
    intro i hi
    rw [hv i hi, ha]
    interval_cases i <;> rfl
  subst c
  simpa using hc

/-- Entry of the copy of the u-th column after p, with the copy of p set to
the old last column with its third entry cleared. -/
noncomputable def translated (S : List (List Nat)) (p u k : Nat) : Nat :=
  if u = 0 then if k < 2 then (S[S.length - 1]!)[k]! else 0
  else (S[p+u]!)[k]! + if k < 2 ∧ AncR S k p (p+u)
    then (S[S.length - 1]!)[k]! - (S[p]!)[k]! else 0

theorem push_get (hne : S ≠ []) {u : Nat} (hu : u ≤ S.length - 1 - y) :
    (pushS S y)[S.length - 1 + u]! =
      [translated S y u 0, translated S y u 1, translated S y u 2] := by
  have hl := List.length_pos_iff.mpr hne
  cases u with
  | zero =>
    rw [Nat.add_zero, pushS_get_root hne]
    rfl
  | succ u =>
    rw [show S.length - 1 + (u+1) = S.length + u by omega, pushS_get_win hne (by omega)]
    simp [translated, ancAtR_iff, Nat.add_assoc]

theorem expand_get (hS : TrioStdL S) (hx : ParR S 2 x (S.length-1))
    (hz : (S[x]!)[2]! = 0) {u : Nat} (hu : u < S.length - 1 - x) :
    (expandRL 3 1 S)[S.length - 1 + u]! =
      [translated S x u 0, translated S x u 1, translated S x u 2] := by
  have H := pushHyp_of hx
  have hl := expandRL_length_some H.hb 1
  have hi : S.length - 1 + u < (expandRL 3 1 S).length := by omega
  have hc : ((expandRL 3 1 S)[S.length - 1 + u]!).length = 3 := by
    rw [getElem!_pos (expandRL 3 1 S) _ hi]
    exact valid_expandRL (valid_trioStdL hS) 1 _ (List.getElem_mem hi)
  apply col_ext3 hc rfl
  intro k hk
  have he := expandRL_get_cpos (N := 1) H.hb rfl (q := 1) le_rfl hu k hk
  rw [H.hm, Nat.one_mul, Nat.one_mul,
    show x + (S.length-1-x+u) = S.length-1+u by omega] at he
  rw [he]
  by_cases e : u = 0
  · subst u
    have h0 := H.d0
    have h1 := H.d1
    interval_cases k <;> simp only [translated, Nat.add_zero, true_or, and_true,
      if_pos (show 0 < 2 by omega), if_pos (show 1 < 2 by omega), if_neg (lt_irrefl 2), hz,
      Nat.add_sub_of_le h0.le, Nat.add_sub_of_le h1.le] <;> rfl
  · interval_cases k <;> simp [translated, e]

theorem push_prefix (hS : TrioStdL S) (hx : ParR S 2 x (S.length-1))
    (hz : (S[x]!)[2]! = 0) (hxy : x < y)
    (matchCols : ∀ u, 0 < u → u ≤ S.length-1-y → ∀ k, k < 3 →
      translated S x u k = translated S y u k) :
    pushS S y <+: expandRL 3 1 S := by
  have H := pushHyp_of hx
  have hxl := H.yl
  have hne : S ≠ [] := by rintro rfl; simp at hxl
  have hlen := pushS_length (y := y) hne
  have hlen' := expandRL_length_some H.hb 1
  rw [List.prefix_iff_eq_take]
  apply ext_getElem!' (by rw [List.length_take]; omega)
  intro i hi
  rw [getElem!_take_of_lt _ hi]
  by_cases hlo : i < S.length-1
  · obtain ⟨Z,hZ⟩ := expandRL_eq_dropLast_append 1 (valid_trioStdL hS)
    rw [pushS_get_lt hlo, hZ, getElem!_append_left _ _ (by simpa using hlo), getElem!_dropLast', if_pos hlo]
  let u := i - (S.length-1)
  have he : i = S.length-1+u := by omega
  rw [he, push_get hne (by omega), expand_get hS hx hz (by omega)]
  by_cases e : u = 0
  · rw [e]; rfl
  · rw [matchCols u (by omega) (by omega) 0 (by omega),
        matchCols u (by omega) (by omega) 1 (by omega),
        matchCols u (by omega) (by omega) 2 (by omega)]

def Ramp (S : List (List Nat)) (p n : Nat) : Prop :=
  ∀ u, 0 < u → u ≤ n → S[p+u]! = [(S[p]!)[0]!+u, (S[p]!)[1]!+u, 1]

theorem Ramp.anc {p n u : Nat} (h : Ramp S p n) (hu : 0 < u) (hn : u ≤ n) :
    AncR S 1 p (p+u) := by
  have hcols (m : Nat) (hpm : p < m) (hm : m ≤ p+u) :
      (S[p]!)[0]! < (S[m]!)[0]! ∧ (S[p]!)[1]! < (S[m]!)[1]! := by
    have he := h (m-p) (by omega) (by omega)
    rw [Nat.add_sub_of_le hpm.le] at he
    rw [he]
    exact ⟨Nat.lt_add_of_pos_right (by omega),Nat.lt_add_of_pos_right (by omega)⟩
  exact (AncR1_iff _ _ _).mpr ⟨(AncR0_iff _ _ _).mpr
      ⟨by omega,fun m a b => (hcols m a b).1⟩, (hcols _ (by omega) le_rfl).2,
      fun m a b _ => (hcols m a b.le).2⟩

theorem Ramp.copy {p n u : Nat} (h : Ramp S p n) (hu : 0 < u) (hn : u ≤ n)
    (ha : AncR S 1 p (S.length-1)) (k : Nat) (hk : k < 3) :
    translated S p u k = if k < 2 then (S[S.length-1]!)[k]! + u else 1 := by
  have h1 := h.anc hu hn
  have h0 := AncR_zero_of h1
  have hl0 := AncR_entry_lt (AncR_zero_of ha)
  have hl1 := AncR_entry_lt ha
  rw [translated, if_neg hu.ne', h u hu hn]
  interval_cases k
  · rw [if_pos ⟨by omega,h0⟩, if_pos (by omega)]
    change (S[p]!)[0]! + u + _ = _
    omega
  · rw [if_pos ⟨by omega,h1⟩, if_pos (by omega)]
    change (S[p]!)[1]! + u + _ = _
    omega
  · rw [if_neg (by omega), if_neg (by omega)]
    rfl

theorem trioPush_ramps (hS : TrioStdL S) (hx : ParR S 2 x (S.length-1))
    (hz : (S[x]!)[2]! = 0) (hxy : x < y) (hy : AncR S 1 y (S.length-1))
    (hrx : Ramp S x (S.length-1-y)) (hry : Ramp S y (S.length-1-y)) :
    TrioStdL (pushS S y) := by
  have hp := push_prefix hS hx hz hxy (fun u hu hn k hk =>
    (hrx.copy hu hn (pushHyp_of hx).hyz k hk).trans (hry.copy hu hn hy k hk).symm)
  obtain ⟨l,hl⟩ := hp
  apply trioStdL_prefix' l
  rw [hl]
  exact .step 1 hS

theorem ramp_gen (v p n : Nat) (h : p+n ≤ v) : Ramp (trioGen v) p n := by
  intro u hu hn
  rw [trioGen, getElem!_map_range _ _ (by omega), getElem!_map_range _ _ (by omega)]
  rw [min_eq_right (by omega : 1 ≤ p+u)]
  rfl

theorem trioPush_gen (v : Nat) (hx : ParR (trioGen v) 2 x ((trioGen v).length-1))
    (hxy : x < y) (hy : AncR (trioGen v) 1 y ((trioGen v).length-1)) :
    TrioStdL (pushS (trioGen v) y) := by
  have hl : (trioGen v).length = v+1 := by simp [trioGen]
  have hyl := transGen_lt (fun _ _ h => ParR_lt h) hy
  have hlt := (pushHyp_of hx).hlt2
  have hz : ((trioGen v)[x]!)[2]! = 0 := by
    rw [hl, trioGen, getElem!_map_range _ _ (by omega), getElem!_map_range _ _ (by omega)] at hlt
    change min x 1 < min (v+1-1) 1 at hlt
    rw [trioGen, getElem!_map_range _ _ (by omega)]
    change min x 1 = 0
    omega
  exact trioPush_ramps (.gen v) hx hz hxy hy (ramp_gen v _ _ (by omega))
    (ramp_gen v _ _ (by omega))

noncomputable def headAt (S : List (List Nat)) (p u : Nat) : List Nat :=
  [translated S p u 0, translated S p u 1, translated S p u 2]

theorem take3 {l : List (List Nat)} {i : Nat} (h : i+2 < l.length) :
    l.take (i+3) = l.take i ++ [l[i]!,l[i+1]!,l[i+2]!] := by
  rw [List.take_succ_eq_append_getElem h, List.take_succ_eq_append_getElem (by omega),
      List.take_succ_eq_append_getElem (by omega), getElem!_pos l i (by omega),
      getElem!_pos l (i+1) (by omega), getElem!_pos l (i+2) h]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem first3 (hS : TrioStdL S) (hx : ParR S 2 x (S.length-1))
    (hz : (S[x]!)[2]! = 0) (hl : 2 < S.length-1-x) :
    TrioStdL (S.dropLast ++ [headAt S x 0,headAt S x 1,headAt S x 2]) := by
  have h := trioStdL_take (TrioStdL.step 1 hS) (S.length-1+3)
  have he := expandRL_length_some (pushHyp_of hx).hb 1
  have ht : (expandRL 3 1 S).take (S.length-1) = S.dropLast := by
    obtain ⟨Z,e⟩ := expandRL_eq_dropLast_append 1 (valid_trioStdL hS)
    rw [e, ← List.length_dropLast (xs := S), List.take_left]
  erw [take3 (by omega), ht, expand_get hS hx hz (u := 0) (by omega),
    expand_get hS hx hz (u := 1) (by omega), expand_get hS hx hz (u := 2) hl] at h
  exact h

theorem push_two (h : y+3 = S.length) :
    pushS S y = S.dropLast ++ [headAt S y 0,headAt S y 1,headAt S y 2] := by
  have hne : S ≠ [] := by rintro rfl; simp at h
  have hl := pushS_length (y := y) hne
  have ht : (pushS S y).take (S.length-1) = S.dropLast := by
    rw [pushS, List.append_assoc, ← List.length_dropLast (xs := S), List.take_left]
  have he := take3 (l := pushS S y) (i := S.length-1) (by omega)
  erw [List.take_of_length_le (by omega), ht, push_get (y := y) hne (u := 0) (by omega),
    push_get (y := y) hne (u := 1) (by omega), push_get (y := y) hne (u := 2) (by omega)] at he
  exact he

theorem ramp_head {p n u : Nat} (h : Ramp S p n) (hu : 0 < u) (hn : u ≤ n)
    (ha : AncR S 1 p (S.length-1)) :
    headAt S p u = [(S[S.length-1]!)[0]!+u,(S[S.length-1]!)[1]!+u,1] := by
  rw [headAt, h.copy hu hn ha 0 (by omega), h.copy hu hn ha 1 (by omega),
    h.copy hu hn ha 2 (by omega)]
  rfl

theorem short_fork {P : List (List Nat)} {a b d e : Nat}
    (hs : TrioStdL (P ++ [[a+1,b+1,1],[a+2,b+2,1]]))
    (hd : 1 ≤ d) (hd' : d ≤ 2) (he : 1 ≤ e) (he' : e ≤ d) :
    TrioStdL (P ++ [[a+1,b+1,1],[a+d,b+e,1]]) := by
  interval_cases d
  · rw [show e = 1 by omega]
    exact duplicate hs (Nat.lt_succ_self _)
  · interval_cases e
    · exact inherit hs (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    · exact hs

theorem push_gap_two (hS : TrioStdL S) (hx : ParR S 2 x (S.length-1))
    (hz : (S[x]!)[2]! = 0) (hxy : x < y) (hy : AncR S 1 y (S.length-1))
    (hgap : y+3 = S.length) (hrx : Ramp S x 2) (hry : Ramp S y 1)
    (hlast : (S[S.length-1]!)[2]! = 1)
    (hd : (S[S.length-1]!)[0]! ≤ (S[y]!)[0]!+2)
    (he : (S[S.length-1]!)[1]! - (S[y]!)[1]! ≤ (S[S.length-1]!)[0]! - (S[y]!)[0]!) :
    TrioStdL (pushS S y) := by
  have H := pushHyp_of hx
  have ht := first3 hS hx hz (by omega)
  rw [ramp_head hrx (u := 1) (by omega) (by omega) H.hyz,
      ramp_head hrx (u := 2) (by omega) (by omega) H.hyz] at ht
  rw [push_two hgap, ramp_head hry (u := 1) (by omega) (by omega) hy]
  have e : headAt S y 2 = [(S[S.length-1]!)[0]! + ((S[S.length-1]!)[0]! - (S[y]!)[0]!),
       (S[S.length-1]!)[1]! + ((S[S.length-1]!)[1]! - (S[y]!)[1]!),1] := by
    simp only [headAt, translated, show 2 ≠ 0 by omega, ↓reduceIte,
      show y+2 = S.length-1 by omega]
    rw [if_pos ⟨by omega,AncR_zero_of hy⟩, if_pos ⟨by omega,hy⟩,
      if_neg (by omega), hlast]
  rw [e]
  have hd' := AncR_entry_lt (AncR_zero_of hy)
  have he' := AncR_entry_lt hy
  rw [show headAt S y 0 = headAt S x 0 from rfl]
  simpa only [List.append_assoc, List.singleton_append] using short_fork (P := S.dropLast ++ [headAt S x 0])
    (by simpa only [List.append_assoc, List.singleton_append] using ht)
    (by omega) (by omega) (by omega) he

theorem gap_bounds {C : List (List Nat)} (hC : SReach C) (hy : Rz C y)
    (h : AncR C 1 y (y+2)) :
    (C[y+2]!)[0]! ≤ (C[y]!)[0]!+2 ∧
    (C[y+2]!)[1]! - (C[y]!)[1]! ≤ (C[y+2]!)[0]! - (C[y]!)[0]! := by
  have ha := AncR_entry_lt (AncR_zero_of h)
  obtain ⟨_,hy1,_,hc0,hc1,_⟩ := hy
  by_cases e : (C[y+1]!)[0]! < (C[y+2]!)[0]!
  · have hp : ParR C 0 (y+1) (y+2) := ⟨by omega, e, by intros; omega⟩
    have e0 := r0_of_sReach hC _ _ hp
    have e1 := r1_of_sReach hC _ _ hp
    omega
  · have hp : ParR C 0 y (y+2) := by
      refine ⟨by omega, ha, ?_⟩
      intro j hj hk
      rw [show j = y+1 by omega]
      omega
    have e1 := r1_of_sReach hC _ _ hp
    omega

theorem ramp_y {C : List (List Nat)} (hC : SReach C) (hy : Rz C y) :
    Ramp (t3n C) y 1 := by
  intro u h1 h2
  rw [show u = 1 by omega]
  have hn : ¬ Rz C (y+1) := by
    intro h
    have := hy.2.2.2.2.1
    have := h.2.1
    omega
  rw [t3n_get_of_not hn, t3n_entry_low _ _ 0 (by omega), t3n_entry_low _ _ 1 (by omega)]
  obtain ⟨h,hy1,_,h0,h1,h2⟩ := hy
  refine col_ext3 (hC.valid _ (getElem!_mem _ _ h)) rfl ?_
  intro k hk
  interval_cases k
  · exact h0
  · rw [hy1]; exact h1
  · exact h2

theorem ramp_x {C : List (List Nat)} (hC : SReach C) (hy : Rz C y)
    (hxy : x < y) (hx : ParR (t3n C) 2 x (C.length-1))
    (ha : AncR (t3n C) 1 y (C.length-1)) :
    ((t3n C)[x]!)[2]! = 0 ∧ Ramp (t3n C) x 2 := by
  have hax := ((ParR_two_iff' _ _ _).mp hx).2.1
  have hA := (AncR_t3n_low C 1 le_rfl _ _).mp
    (AncR1_of_between hax (AncR_zero_of ha) hxy)
  have hy1 := hy.2.1
  have hl := AncR_entry_lt hA
  have hx1 : (C[x]!)[1]! = 0 := by omega
  have hp : ParR C 1 x y := by
    obtain ⟨i,hi,e⟩ := transGen_head_split hA
    rcases e with rfl | e
    · exact hi
    · have := AncR_entry_lt (Relation.TransGen.single hi : AncR C 1 x i)
      have := AncR_entry_lt e
      omega
  have hr := sReach_rStrong hC _ _ hy hp
  have hl1 := hr.1
  have h0' := AncR_zero_of ((AncR_t3n_low C 1 le_rfl _ _).mp hax)
  have he := r0_of_sReach hC _ _ (ParR_of_AncR_succ
    (AncR_zero_between h0' (x+1) (by omega) (by omega)))
  have hn : ¬ Rz C x := fun h => by have := h.2.1; omega
  constructor
  · rw [t3n_get_of_not hn]
    exact low2_of_sReach hC x (by omega)
  · intro u hu hu'
    rw [t3n_get_of_not hn, hx1]
    interval_cases u
    · rw [t3n_get (by omega), if_pos hr, he]
    · have e := ramp_y hC hr 1 (by omega) le_rfl
      rw [t3n_get (by omega : x+1 < C.length), if_pos hr, ← he] at e
      exact e

theorem push_gap_two_reached {C : List (List Nat)} (hC : SReach C)
    (hyp : ParR C 2 y (C.length-1)) (hy : Rz C y) (hn : ¬ Rz C (C.length-2))
    (hs : TrioStdL (t3n C)) (hg : y+3 = C.length) : TrioStdL (t3n (pushL C y)) := by
  obtain ⟨x,hx,hxy,ha⟩ := pushHypS_of hC hyp hy
  obtain ⟨hz,hr⟩ := ramp_x hC hy hxy hx ha
  have hlast : (C[C.length-1]!)[2]! = 1 := by
    have := row2Le1_of_sReach hC (C.length-1)
    have := (pushHyp_of hyp).hlt2
    omega
  have he : y+2 = C.length-1 := by omega
  have hd := gap_bounds hC hy (by rw [he]; exact (pushHyp_of hyp).hyz)
  rw [he] at hd
  rw [t3n_pushL_eq hC.valid hyp hy hn]
  refine push_gap_two hs (x := x) (by rwa [t3n_length]) hz hxy (by rwa [t3n_length])
    (by rwa [t3n_length]) hr (ramp_y hC hy) ?_ ?_ ?_
  · rw [t3n_length, t3n_get_of_not (not_Rz_last C), hlast]
  · rw [t3n_length, t3n_entry_low _ _ 0 (by omega), t3n_entry_low _ _ 0 (by omega)]
    exact hd.1
  · simp only [t3n_length,t3n_entry_low _ _ 0 (by omega),t3n_entry_low _ _ 1 le_rfl]
    exact hd.2

/-- It suffices to handle long windows that do not match the first copy. -/
def T3nLongPush : Prop :=
  ∀ C y, SReach C → ParR C 2 y (C.length - 1) → Rz C y → y + 3 < C.length →
    TrioStdL (t3n C) → ¬ pushS (t3n C) y <+: expandRL 3 1 (t3n C) →
    TrioStdL (t3n (pushL C y))

theorem push_of_long (h : T3nLongPush) : T3nPushStd := by
  intro C y hC hyp hy hn hs
  have hl := hy.1
  have hne : y ≠ C.length-2 := fun e => hn (e ▸ hy)
  rcases Nat.eq_or_lt_of_le (by omega : y+3 ≤ C.length) with e | lt
  · exact push_gap_two_reached hC hyp hy hn hs e
  · by_cases hm : pushS (t3n C) y <+: expandRL 3 1 (t3n C)
    · obtain ⟨l,hp⟩ := hm
      rw [t3n_pushL_eq hC.valid hyp hy hn]
      apply trioStdL_prefix' l
      rw [hp]
      exact .step 1 hs
    · exact h C y hC hyp hy lt hs hm

theorem rkL_cgen_two_four_eq_of_long (h : T3nLongPush) :
    rkL 2 (cgen 2 4) = rkL 2 (bgen3 2) :=
  rkL_cgen_two_four_eq_of_push (push_of_long h)

end Googology.Trans.DBMS

#print axioms Googology.Trans.DBMS.choose_row
#print axioms Googology.Trans.DBMS.trioPush_gen
#print axioms Googology.Trans.DBMS.push_gap_two_reached
#print axioms Googology.Trans.DBMS.rkL_cgen_two_four_eq_of_long
