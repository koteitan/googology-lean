import Googology.Notation.OmegaY.Seeds
import Googology.Notation.OmegaY.WellOrder.OmegaY.Official.Recon.FinalStageF
import Googology.Notation.OmegaY.WellOrder.OmegaY.Canonical.ShapeLocality

/-!
# Lexicographic descent for the official ω-Y expansion

A successful splice preserves the prefix before the last entry. The
canonical input and reconstructed output agree on the lower cells of
the next column up to their values. If the new bottom value were at least
the old one, subtraction of the same parent values would propagate this
inequality up the column. At the cut, either the new cell is already the
top (value one), or its next parent lies strictly farther left. The latter
is impossible since increasing a search threshold can only move the
first accepted parent to the right. Thus every step strictly decreases
ordinary dictionary order. Comparability of standard descendants gives
the converse for reachability.
-/

set_option backward.do.legacy false

namespace OmegaY.Official
open Canonical Reconstruction Recon Classification

namespace Lexical

theorem first_mono {M : Mountain} {x y : Nat} (le : x ≤ y) {i p q : Ref}
    (h : FirstSmaller M x i p) (g : FirstSmaller M y i q) : p.column ≤ q.column := by
  induction h generalizing q with
  | @hit curr p c hq hc hp hs =>
    cases g with
    | hit e => rw [hq] at e; cases e; exact le_rfl
    | skip e k hn =>
      rw [hq] at e
      cases e
      rw [hc] at k
      cases k
      exact (hn ⟨hp,hs.trans_le le⟩).elim
  | skip hq _ _ hrest ih =>
    cases g with
    | hit e => rw [hq] at e; cases e; exact hrest.column_lt.le
    | skip e _ _ rest => rw [hq] at e; cases e; exact ih rest

theorem search_mono {M R : Mountain} {x y : Cell} {a p q : Ref}
    (hx : cellAt M a = .ok x) (hy : cellAt R a = .ok y)
    (hr : y.row = x.row) (hl : y.left = x.left)
    (hc : ∀ c, c < a.column → R[c]? = M[c]?) (hv : x.value ≤ y.value)
    (hp : findParent M a = .ok p) (hq : findParent R a = .ok q) : p.column ≤ q.column := by
  simp only [findParent,hx,except_bind_ok] at hp
  simp only [findParent,hy,except_bind_ok] at hq
  rw [findParentAux_eq_of_same_shape hy hx hr hl hc] at hq
  exact first_mono hv (findParentAux_sound hp) (findParentAux_sound hq)

theorem descent {M R : Mountain} {a b : Column} {j : Nat} {p : Ref}
    (hc : ∀ c, c < j → R[c]? = M[c]?)
    (ha : M[j]? = some a) (hb : R[j]? = some b)
    (hma : ColumnSteps M j a) (hmb : ColumnSteps R j b)
    (hF : TopOne b) (hsize : 3 ≤ a.size) (hle : a.size - 1 ≤ b.size)
    (htop : a[a.size-1].left = some p)
    (hsame : ∀ k, 1 ≤ k → k ≤ a.size - 2 → ∃ (h1 : k < b.size) (h2 : k < a.size),
      b[k].row = a[k].row ∧ b[k].left = a[k].left)
    (hnext : ∀ h : a.size - 1 < b.size, ∃ r, b[a.size - 1].left = some r ∧
      r.column < p.column) :
    b[1].value < a[1].value := by
  by_contra! h
  have grow (k) (hk : 1 ≤ k) (hl : k ≤ a.size - 2) : a[k].value ≤ b[k].value := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases he : k = 0
      · subst k; exact h
      have hi := ih (by omega) (by omega)
      have H := hma k _ _ (Array.getElem?_eq_getElem (by omega)) (Array.getElem?_eq_getElem (by omega)) (by omega)
      have G := hmb k _ _ (Array.getElem?_eq_getElem (by omega)) (Array.getElem?_eq_getElem (by omega)) (by omega)
      obtain ⟨_,x,u,hx,_,hu,_,eva,exa⟩ := H
      obtain ⟨_,y,v,_,_,hv,_,evb,exb⟩ := G
      obtain ⟨_,_,_,ee⟩ := hsame (k+1) (by omega) hl
      rw [exa,exb] at ee
      obtain rfl := Option.some.inj ee
      rw [cellAt_eq_of_column_eq (ref := _) (hc _ hx),hu] at hv
      cases hv
      rw [eva,evb]
      exact Nat.sub_le_sub_right hi _
  let k := a.size-2
  have hk : 0 < k := by unfold k;omega
  have ek : a.size-1 = k+1 := by unfold k;omega
  have hi := grow k hk le_rfl
  obtain ⟨hlarge,x,_,_,hx,_,_,_,ex⟩ := hma k _ _ (Array.getElem?_eq_getElem (by omega))
    (Array.getElem?_eq_getElem (by omega)) hk
  simp only [ek] at htop
  rw [htop] at ex
  obtain rfl := Option.some.inj ex
  by_cases ht : k+1 < b.size
  · obtain ⟨_,y,_,_,hy,_,_,_,ey⟩ := hmb k _ _ (Array.getElem?_eq_getElem (by omega))
      (Array.getElem?_eq_getElem ht) hk
    obtain ⟨_,_,hr,hl⟩ := hsame k hk le_rfl
    have hle' := search_mono (a := ⟨j,k⟩) (cellAt_ok_iff.mpr ⟨a,ha, Array.getElem?_eq_getElem (by omega)⟩)
      (cellAt_ok_iff.mpr ⟨b,hb,Array.getElem?_eq_getElem (by omega)⟩) hr hl hc hi hx hy
    obtain ⟨r,he,hr'⟩ := hnext (by omega)
    simp only [ek,ey] at he
    cases he
    exact hr'.not_ge hle'
  · obtain ⟨z,hz,h1⟩ := hF
    rw [Array.back?_eq_getElem?, show b.size - 1 = k by omega, Array.getElem?_eq_getElem (by omega)] at hz
    exact (hlarge.trans_le hi).ne (h1.symm.trans (congrArg Cell.value (Option.some.inj hz).symm))

theorem read {s : List Nat} {M : Mountain} {a : Column} {i x : Nat} (h : build s = .ok M)
    (ha : M[i]? = some a) (hx : s[i]? = some x) (hle : 1 < a.size) : a[1].value = x := by
  obtain ⟨_,hcol,hv⟩ := build_bottom_at h hx
  rw [ha] at hcol
  obtain rfl := Option.some.inj hcol
  simpa [bottomValue,Array.getElem?_eq_getElem hle] using hv

theorem first_lt {u v : List Nat} {x y n : Nat}
    (h : expand (u ++ [y]) n = .ok (u ++ [x] ++ v)) : x < y := by
  obtain ⟨R,hr,ho⟩ := expand_ok h
  have hb := FinalStageF.reconstructionHolds _ _ _ _ hr ho
  have hlen := build_size hb
  have hi : u.length < R.size := by simp at hlen; omega
  obtain ⟨M,a,t,root,hm,ha,ht,hT,hC,hI⟩ := run_new_column hr hi (by simp)
  have e : M.size-1 = u.length := by simp [build_size hm]
  have hj : M.size-1 < R.size := e ▸ hi
  obtain ⟨i,c,_,hc,hX,hh⟩ := hC.2.2 _ hj le_rfl
  obtain ⟨rfl,rfl⟩ := CrossPlain.block_zero_of_le hT.lt hc hX le_rfl
  obtain ⟨es,hes,hasm⟩ := copyColumn_emitsT hh
  have hrcol := Array.getElem?_eq_getElem hj
  obtain ⟨_,hle,hcells,hnext⟩ := CrossPlain.block0_cells hr hT ha hI hj hes hrcol hasm
  obtain ⟨hk,he⟩ := column_of_getElem? ha
  have hcva : ColumnValid M (M.size-1) a := he ▸ build_valid_of_success hm _ hk
  have hma : ColumnSteps M (M.size-1) a := he ▸ build_steps hm _ hk
  have h2 := hcva.size_ge_two
  rw [Array.back?_eq_getElem?] at ht
  have h3 : 3 ≤ a.size := by
    by_contra! hu
    rw [show a.size-1 = 1 by omega] at ht
    exact hT.real (by rw [hcva.bottom_row _ ht,official_one])
  obtain ⟨_,hm',_,hF⟩ := build_total (expand_legal h)
  rw [hb] at hm'
  cases hm'
  have he' := (Array.getElem?_eq_some_iff.mp ht).choose_spec
  have hlt := descent hI.2.1 ha hrcol hma (build_steps hb _ hj) (hF _ hj) h3 hle
    (by rw [he']; exact hT.left) hcells hnext
  rw [read hm ha (x := y) (by simp [e]) (by omega),
      read hb hrcol (x := x) (by simp [e]) (by omega)] at hlt
  exact hlt

end Lexical
end OmegaY.Official

namespace Googology.Notation.OmegaY
open Relation _root_.OmegaY
open _root_.OmegaY.Official.PrefixProof

theorem expand_lt {a : List Nat} (ha : a ≠ []) (n : Nat) : expand a n < a := by
  cases he : Official.expand a n with
  | error _ =>
    rw [expand_eq_nil_of_error he]
    cases a with
    | nil => contradiction
    | cons => exact (List.lt_iff_lex_lt _ _).mpr .nil
  | ok t =>
    rw [expand_eq_of_ok he]
    obtain ⟨_,h,_⟩ := Official.Reconstruction.expand_ok he
    obtain ⟨N,hn,_⟩ := Official.Reconstruction.expandDiagram_cases h
    obtain ⟨v,rfl⟩ := outputs ha (Nat.zero_le n) (drop_zero hn ha) he
    obtain ⟨u,y,rfl⟩ := (show ∃ u y, a = u ++ [y] from ⟨_,_,(List.dropLast_append_getLast ha).symm⟩)
    simp at he ⊢
    cases v with
    | nil => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.nil (a := y) (l := [])) u)
    | cons x v =>
      have hxy := Official.Lexical.first_lt (v := v) (x := x) (y := y) (n := n) (u := u) (by simpa using he)
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel hxy) u)

theorem down_le {a b : List Nat} (h : Down a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih =>
    obtain ⟨hn,n,rfl⟩ := he
    exact (expand_lt hn n).le.trans ih

def StdLt (a b : omegaYSys.State) := a.1 < b.1

theorem word_iff (wf : omegaYAll.WF) {a b : List Nat} (ha : OmegaYStd a) (hb : OmegaYStd b) :
    a < b ↔ Down b a ∧ a ≠ b := by
  refine ⟨fun h => ⟨?_,h.ne⟩,fun ⟨h,e⟩ => lt_of_le_of_ne (down_le h) e⟩
  exact (std_comparable wf ha hb).resolve_left fun p => h.not_ge (down_le p)

theorem lt_path (wf : omegaYAll.WF) (a b : omegaYSys.State) :
    StdLt a b ↔ TransGen omegaYSys.Rel a b := by
  constructor
  · intro h
    obtain ⟨p,ne⟩ := (word_iff wf a.2 b.2).mp h
    exact (down_lift b a p).resolve_left (fun eq => ne (congrArg Subtype.val eq))
  · intro h
    have single {x y : omegaYSys.State} (e : omegaYSys.Rel x y) : x.1 < y.1 := by
      obtain ⟨hn,n,rfl⟩ := e
      exact expand_lt hn n
    unfold StdLt
    induction h with
    | single e => exact single e
    | tail _ e ih => exact ih.trans (single e)

end Googology.Notation.OmegaY
