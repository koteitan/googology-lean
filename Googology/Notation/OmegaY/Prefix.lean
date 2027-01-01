import Googology.Notation.OmegaY.Basic
import Googology.Notation.OmegaY.WellOrder.OmegaY.Official.Reconstruction
import Googology.Rank

/-!
# Comparing descendants of an official ω-Y expansion

Positive copy counts differ only by a suffix of the block traversal.
A successful traversal with fewer copies therefore yields a prefix.
Zero copies remove the last entry. An error in the wrapper yields the empty
prefix. Thus any two one-step outputs can be compared by reachability.
Well-founded induction gives the same property for descendants.
-/
set_option backward.do.legacy false

namespace OmegaY.Official.PrefixProof

open Canonical Reconstruction

theorem read_of_values {M : Mountain} {s : List Nat}
    (h : Canonical.bottomValues M = s.map some) : Expansion.valuesOf M = .ok s := by
  unfold Expansion.valuesOf
  unfold Canonical.bottomValues at h
  generalize M.toList = cs at h ⊢
  induction cs generalizing s with
  | nil => cases s <;> simp_all
  | cons c cs ih =>
    cases s with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq, Canonical.bottomValue] at h
      rw [List.mapM_cons]
      have hb := h.1
      cases he : c[1]? with
      | none => simp [he] at hb
      | some b =>
        simp [he] at hb
        subst x
        rw [ih h.2]
        rfl

theorem drop_zero {s : List Nat} {M : Mountain} (h : Canonical.build s = .ok M)
    (hs : s ≠ []) : expand s 0 = .ok s.dropLast := by
  have hv := Canonical.build_valid_of_success h
  have pos := List.length_pos_of_ne_nil hs
  have hsz := Canonical.build_size h
  have hlast : M.size - 1 < M.size := by omega
  let col := M[M.size-1]
  have hc : Expansion.columnAt M (M.size-1) = .ok col := by
    simp [Expansion.columnAt, Array.getElem?_eq_getElem hlast, col]
  have hlen : 2 ≤ col.size := (hv _ hlast).size_ge_two
  have hb : col.back? = some col[col.size-1] := by
    simp [Array.back?, Array.getElem?_eq_getElem (show col.size-1 < col.size by omega)]
  have ht : Expansion.top col = .ok col[col.size-1] := by rw [Expansion.top, hb]
  have hvpop := read_of_values (Canonical.build_bottom_values (build_dropLast h))
  have e : expandDiagram s 0 = .ok M.pop := by
    simp [expandDiagram, h, liftE, hs, hc, ht, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  rw [expand, e]
  change liftE (Expansion.valuesOf M.pop) = _
  rw [hvpop]
  rfl

abbrev Action := Nat → Mountain → Result (ForInStep Mountain)
def Extends (f : Action) : Prop :=
  ∀ i R y, f i R = .ok y → ∃ S, y = .yield S ∧ R.toList <+: S.toList

theorem grow {f : Action} (hf : Extends f) {R S : Mountain} {l : List Nat}
    (h : forIn l R f = .ok S) : R.toList <+: S.toList := by
  refine forIn_invariant (fun A : Mountain => R.toList <+: A.toList) ?_ (by simp) h
  intro i _ B y hb hy
  obtain ⟨C, ey, hbc⟩ := hf _ _ _ hy
  exact ⟨C, ey, hb.trans hbc⟩

theorem common {f g : Action} {l l₁ l₂ : List Nat} (hf : Extends f)
    (he : ∀ i ∈ l, f i = g i) {R S T : Mountain}
    (h : forIn (l ++ l₁) R f = .ok S) (h' : forIn (l ++ l₂) R g = .ok T) :
    ∃ V, forIn l₁ V f = .ok S ∧ forIn l₂ V g = .ok T := by
  induction l generalizing R with
  | nil => exact ⟨R, h, h'⟩
  | cons i l ih =>
    rw [List.cons_append, List.forIn_cons] at h h'
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨V, rfl, _⟩ := hf i R y hy
    rw [← he i (by simp), hy] at h'
    exact ih (fun j hj => he j (by simp [hj])) (R := V) h h'

theorem grow_prefix {f : Action} (hf : Extends f) {l l' : List Nat}
    (hle : l <+: l') {R S T : Mountain} (h : forIn l R f = .ok S)
    (h' : forIn l' R f = .ok T) : S.toList <+: T.toList := by
  obtain ⟨u, rfl⟩ := hle
  obtain ⟨V, hv, ht⟩ := common (l₁ := []) hf (fun _ _ => rfl) (by simpa using h) h'
  have ev : Except.ok V = (Except.ok S : Result Mountain) := hv
  cases ev
  exact grow hf ht

def block (f : Nat → Action) (cr x0 n i : Nat) (R : Mountain) :
    Result (ForInStep Mountain) := do
  let S ← forIn (blockColumns cr x0 n i) R (f i)
  pure (.yield S)

theorem block_extends {f : Nat → Action} (hf : ∀ i, Extends (f i)) (cr x0 n : Nat) :
    Extends (block f cr x0 n) := by
  intro i R y h
  unfold block at h
  obtain ⟨S, hs, e⟩ := bind_ok h
  cases e
  exact ⟨_, rfl, grow (hf i) hs⟩

theorem loop_prefix {f : Nat → Action} (hf : ∀ i, Extends (f i)) {cr x0 n m : Nat}
    (hle : n ≤ m) {R S T : Mountain}
    (h : forIn (List.range (n+1)) R (block f cr x0 n) = .ok S)
    (h' : forIn (List.range (m+1)) R (block f cr x0 m) = .ok T) : S.toList <+: T.toList := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [List.range_succ] at h
  rw [Nat.add_assoc, List.range_add, List.range_succ (n := d)] at h'
  have he : ∀ i ∈ List.range n, block f cr x0 n i = block f cr x0 (n+d) i := by
    intro i hi
    have hi' := List.mem_range.mp hi
    unfold block
    simp only [blockColumns, if_pos hi', if_pos (show i < n+d by omega)]
  obtain ⟨V, hs, ht⟩ := common (block_extends hf _ _ _) he h h'
  have eq : (List.range d ++ [d]).map (fun x => n + x) =
      n :: (List.range' (n+1) d) := by
    rw [← List.range_succ, ← List.range'_eq_map_range, List.range'_succ]
  rw [eq, List.forIn_cons] at ht
  rw [List.forIn_cons] at hs
  obtain ⟨y, hy, hs⟩ := bind_ok hs
  obtain ⟨z, hz, ht⟩ := bind_ok ht
  unfold block at hy hz
  obtain ⟨A, ha, ea⟩ := bind_ok hy
  obtain ⟨B, hb, eb⟩ := bind_ok hz
  cases ea; cases eb
  have esa : (Except.ok A : Result Mountain) = .ok S := hs
  cases esa
  refine (grow_prefix (hf n) ?_ ha hb).trans (grow (block_extends hf cr x0 (n+d))
    (R := B) (l := List.range' (n+1) d) ht)
  unfold blockColumns
  split
  · exact List.prefix_rfl
  · rw [if_neg (lt_irrefl n)]
    split
    · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show x0-cr-1 ≤ x0-cr by omega)
      exact ⟨List.range' (cr+1+1*(x0-cr-1)) j, by rw [List.range'_append, ← e]⟩
    · exact List.prefix_rfl

def push (M : Mountain) (τ : Row) (cr x0 i x : Nat) (R : Mountain) :
    Result (ForInStep Mountain) := do
  if R.size ≠ x + (x0-cr)*i then throw (.expansion .misplacedFill)
  let col ← copyColumn ⟨M, R, x, i, cr, x0-cr, x0⟩ τ
  pure (.yield (R.push col))

theorem push_extends (M : Mountain) (τ : Row) (cr x0 i : Nat) :
    Extends (push M τ cr x0 i) := by
  intro x R y h
  unfold push at h
  split at h
  · obtain ⟨_, hc, _⟩ := bind_ok h
    cases hc
  · obtain ⟨c, _, hy⟩ := bind_ok h
    cases hy
    exact ⟨_, rfl, by simp⟩

theorem diagram_pos {s : List Nat} {n m : Nat} (hn : 0 < n) (hle : n ≤ m)
    {S T : Mountain} (h : expandDiagram s n = .ok S)
    (h' : expandDiagram s m = .ok T) : S.toList <+: T.toList := by
  unfold expandDiagram at h h'
  obtain ⟨M, hM, h⟩ := bind_ok h
  obtain ⟨M', hM', h'⟩ := bind_ok h'
  rw [hM] at hM'; cases hM'
  split at h
  · rename_i hs
    rw [if_pos hs] at h'
    cases h; cases h'; exact List.prefix_rfl
  · rename_i hs
    rw [if_neg hs] at h'
    obtain ⟨c, hc, h⟩ := bind_ok h
    obtain ⟨c', hc', h'⟩ := bind_ok h'
    rw [hc] at hc'; cases hc'
    obtain ⟨t, ht, h⟩ := bind_ok h
    obtain ⟨t', ht', h'⟩ := bind_ok h'
    rw [ht] at ht'; cases ht'
    dsimp only at h h'
    split at h
    · rename_i hτ
      rw [if_pos (Or.inl (hτ.resolve_right (by omega)))] at h'
      cases h; cases h'; exact List.prefix_rfl
    · rename_i hτ
      rw [if_neg (not_or.mpr ⟨(not_or.mp hτ).1, by omega⟩)] at h'
      obtain ⟨root, hr, h⟩ := bind_ok h
      obtain ⟨root', hr', h'⟩ := bind_ok h'
      rw [hr] at hr'; cases hr'
      split at h
      · obtain ⟨_, he, _⟩ := bind_ok h
        cases he
      · rename_i hcr
        rw [if_neg hcr] at h'
        obtain ⟨A, hA, eA⟩ := bind_ok h
        obtain ⟨B, hB, eB⟩ := bind_ok h'
        cases eA; cases eB
        exact loop_prefix (push_extends M (official t.row) root.column (M.size-1))
          (cr := root.column) (x0 := M.size-1) (R := M.extract 0 (M.size-1)) hle hA hB

theorem read_prefix {R T : Mountain} {a b : List Nat} (hr : Expansion.valuesOf R = .ok a)
    (ht : Expansion.valuesOf T = .ok b) (hp : R.toList <+: T.toList) : a <+: b := by
  have he := hp.map Canonical.bottomValue
  change Canonical.bottomValues R <+: Canonical.bottomValues T at he
  rw [valuesOf_ok hr, valuesOf_ok ht, List.prefix_iff_eq_take, List.length_map,
    ← List.map_take] at he
  exact List.prefix_iff_eq_take.mpr (map_some_inj he)

theorem front {s : List Nat} {n : Nat} {T : Mountain} (hs : s ≠ [])
    (h : expandDiagram s n = .ok T) : ∃ M, build s = .ok M ∧ M.pop.toList <+: T.toList := by
  obtain ⟨M, hm, e⟩ := expandDiagram_cases h
  refine ⟨M, hm, ?_⟩
  rcases e with ⟨he, _⟩ | ⟨_, _, _, _, _, e⟩
  · exact absurd he hs
  rcases e with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, good⟩
  · exact List.prefix_rfl
  rw [List.prefix_iff_eq_take, Array.toList_pop, List.length_dropLast,
    List.dropLast_eq_take, Array.length_toList]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < M.size - 1
  · simp [hi, good.2.1 i hi]
  · simp [hi]

theorem outputs {s a b : List Nat} {i j : Nat} (hs : s ≠ []) (hij : i ≤ j)
    (ha : expand s i = .ok a) (hb : expand s j = .ok b) : a <+: b := by
  obtain ⟨R, hr, hra⟩ := expand_ok ha
  obtain ⟨T, ht, htb⟩ := expand_ok hb
  by_cases hi : i = 0
  · subst i
    obtain ⟨M, hm, hpre⟩ := front hs ht
    have e := drop_zero hm hs
    rw [ha] at e
    cases e
    exact read_prefix (read_of_values (build_bottom_values (build_dropLast hm))) htb hpre
  exact read_prefix hra htb (diagram_pos (by omega) hij hr ht)

end OmegaY.Official.PrefixProof

namespace Googology.Notation.OmegaY
open Relation _root_.OmegaY _root_.OmegaY.Official.PrefixProof

abbrev Down := ReflTransGen (fun a b : List Nat => omegaYAll.Rel b a)

theorem reach_prefix {a b : List Nat} {M : Canonical.Mountain}
    (hm : Canonical.build b = .ok M) (h : a <+: b) : Down b a := by
  obtain ⟨s, rfl⟩ := h
  induction s using List.reverseRecOn generalizing M with
  | nil => rw [List.append_nil]
  | append_singleton s c ih =>
    rw [← List.append_assoc] at hm ⊢
    have hp := Official.Reconstruction.build_dropLast hm
    have hz := expand_eq_of_ok (drop_zero hm (by simp))
    rw [List.dropLast_concat] at hp hz
    exact .head ⟨by simp [omegaYAll], 0, hz.symm⟩ (ih hp)

theorem compare_outputs {s : List Nat} (hs : s ≠ []) (i j : Nat) :
    Down (expand s i) (expand s j) ∨ Down (expand s j) (expand s i) := by
  cases hi : Official.expand s i with
  | error _ =>
    rw [expand_eq_nil_of_error hi]
    cases hj : Official.expand s j with
    | error _ => rw [expand_eq_nil_of_error hj]; exact .inl .refl
    | ok t =>
      rw [expand_eq_of_ok hj]
      obtain ⟨_, h, _⟩ := Official.Reconstruction.expand_build_ok hj
      exact .inr (reach_prefix h (by simp))
  | ok t =>
    rw [expand_eq_of_ok hi]
    obtain ⟨_, ht, _⟩ := Official.Reconstruction.expand_build_ok hi
    cases hj : Official.expand s j with
    | error _ =>
      rw [expand_eq_nil_of_error hj]
      exact .inl (reach_prefix ht (by simp))
    | ok u =>
      rw [expand_eq_of_ok hj]
      obtain ⟨_, hu, _⟩ := Official.Reconstruction.expand_build_ok hj
      rcases le_total i j with h | h
      · exact .inr (reach_prefix hu (outputs hs h hi hj))
      · exact .inl (reach_prefix ht (outputs hs h hj hi))

theorem down_total (wf : omegaYAll.WF) (s : List Nat) {a b : List Nat}
    (ha : Down s a) (hb : Down s b) : Down a b ∨ Down b a := by
  induction s using WellFounded.induction wf with
  | h s ih =>
    rcases ha.cases_head with rfl | ⟨x, e, hx⟩
    · exact .inl hb
    rcases hb.cases_head with rfl | ⟨y, f, hy⟩
    · exact .inr ha
    have cmp : Down x y ∨ Down y x := by
      obtain ⟨hs, i, rfl⟩ := e
      obtain ⟨_, j, rfl⟩ := f
      exact compare_outputs hs i j
    rcases cmp with h | h
    · exact ih x e hx (h.trans hy)
    · exact ih y f (h.trans hx) hy

theorem downRank (wf : omegaYAll.WF) {s a : List Nat} (h : Down s a) :
    a = s ∨ Rewrite.rank wf a < Rewrite.rank wf s := by
  letI : IsWellFounded omegaYAll.State omegaYAll.Rel := ⟨wf⟩
  induction h with
  | refl => exact .inl rfl
  | @tail b c _ e ih =>
    have he : Rewrite.rank wf c < Rewrite.rank wf b := IsWellFounded.rank_lt_of_rel e
    rcases ih with rfl | h'
    · exact .inr he
    · exact .inr (he.trans h')

theorem down_injective (wf : omegaYAll.WF) (s : List Nat) {a b : List Nat}
    (ha : Down s a) (hb : Down s b) (he : Rewrite.rank wf a = Rewrite.rank wf b) :
    a = b := by
  rcases down_total wf s ha hb with h | h
  · exact ((downRank wf h).resolve_right (not_lt_of_ge he.le)).symm
  · exact (downRank wf h).resolve_right (not_lt_of_ge he.ge)

end Googology.Notation.OmegaY
