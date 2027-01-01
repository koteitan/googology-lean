import Googology.Trans.BMS.PoR.PSS.Main.Least

/-!
# The Main Theorem: `ι(Φ(M)) = o(M)`

`proof/PROOF.md` (§0–§7) with `PROOF-2.md` (§11–§12), `PROOF-3.md` (§13–§14) and
`PROOF-4.md` (§15) prove that the isominimal realization of the pattern `Φ(M)` of
a standard pair sequence `M` puts its point at `o(M) = 1 + val(pairTerm M)`.

## Contents

* `Main/Loc.lean`: localization ([W07a] Def 4.6) and bar ([CW12] Def 5.1) on `T¹`.
* `Main/Components.lean`: Carlson's relation via finite copies, [W07b] Lemma 2.1,
  Theorem 2.2, Lemmas 3.3 and 3.4. `Main/Cited.lean` assumes Corollary 5.10.
* `core_eq_psi`: the upper bound follows by comparison with towers on diagonal
  pair sequences and finite copies. Least realizations give the lower bound.
* `Main/Basic.lean`, `Main/Nodes.lean`: consequences; the ordinals of nodes
  (Lemma 2.2, `o(add(a, b)) = o(a) + o(b)`).
* `Main/Fold.lean`: **Lemma F** and **Prop 4.3** (the fold computes the reach,
  given E1 and E2).
* `Main/Cited2.lean`: **the cited facts for E1 and E2 as axioms** — `ι_{τ,α}`, `t^α_τ`,
  `ζ^τ`, `λ^τ` on `T¹` ([W07a] Def 7.1, 6.2, 4.11, 7.5); [W07a] Cor 7.3, Lemma 6.3 and the
  remark after Def 7.5; [W07b] Theorem 5.3 and Cor 5.9.
* `Main/EpsCore.lean`: small facts on roots used by KEY and NS.
* `Main/TIota.lean`: `t^α_τ ∘ ι_{τ,α}` as a map `J` on `T¹`, and `λ_α = val J(Δ) + ζ_α`
  (`lam_eq_jS`).
* `Main/CI.lean`, `Main/CIAux*.lean`: **Lemma CI** (`ci`).
* `Main/E1T.lean`, `Main/E1TAux*.lean`: **`E1_T`** (`e1T`), from CI and NS.
* `Main/PL.lean`, `Main/PLAux*.lean`: **Lemma PL** (`pl`), from KEY and Lemma 10.
* `Main/E12.lean`: **E1** and **E2**.
* `Main/Reach.lean`: **Lemma 4.2** and **Lemma L** (`lemmaL`), by induction along
  the provenance invariant of Theorem T.
* `Main/Pattern.lean`: `V_M`, the pattern `Φ(M)`, `ι`, **Lemma 5.1**.
* `Main/Iso.lean`: `ι` at a least realization (`iotaPat_eq_least`).
* `Main/Cited3.lean`: inverse base change from the forward isomorphism in
  `R2.Cited`. Assumptions for S⁺ and FIN include the action on κ, [CW12]
  Lemma 5.7.1 (epsilon case), `ht` ([W07a] Thm 3.23, Lemma 3.27; [W07b] Lemma 4.5).
* `Main/SPlus.lean`: **Theorem S⁺** (`splus`), rigidity at every base `σ ≥ 1`.
* `Main/Fin.lean`: **Theorem FIN** (`finite_P1`), `P_1(α)` is finite.
* `Main/Least.lean`: **Theorem LEAST** (`ordV_least`): `o[V_M] ≤_pw` every copy.
* `Main/LocSpec.lean`, `Main/FactBar.lean`, `Main/FactBar1.lean`: localization as
  suffix maxima, **Fact BAR** (bar from [CW12] Def 5.1).
* `Main/BarNonEps.lean`, `Main/AF.lean`: bar-closure and **Lemma AF** for
  non-epsilon roots (Lemmas G, H).
* `Main/EpsRoots.lean`, `Main/BarEps.lean`: **`Bar_T`** for epsilon roots
  (`barEps`), from the lemma KEY, EL and [W07a] Lemma 6.4 (a) on `T¹`.
* `Main/VF.lean`: **Lemma AF**, **Theorem VF** (`V_M` finite).
* `Main/BarClosure.lean`: **bar-closure** of `o[V_M]`.
* This file: **Theorem 7.1** (`mainTheorem`,
  `mainTheorem_mat`), **Cor 7.2** (`cor72a`, `cor72b`, `cor72b_core`).

## Status

No `sorry`.  `#print axioms mainTheorem_mat`: `propext`, `Classical.choice`,
`Quot.sound`, and the cited facts of `TR/Cited.lean`, `Main/Cited.lean`,
`Main/Cited2.lean`, `Main/Cited3.lean` and `R2/Cited.lean`.  The Core Structure Theorem and [CW12] Cor 6.3
are not used.
-/

namespace Googology.Trans.PSS.Main

open TR Ordinal Order Phi Forest
open Bijectivity (CTPS)

/-! ## `P_1(o(M)) ⊆ o[V_M]` -/

/-- `P_1(o(M)) ⊆ o[V_M]` ([CW12] Theorem 6.2, `proof/PROOF-2.md` §11.2 step 3):
`o[V_M]` contains `0`, `1`, `o(M)` and is closed under additive decomposition,
`lh` (Lemma L) and bar (bar-closure). -/
theorem P1_sub_V {M : List Tm} (hM : StdOrd M) {β : Ordinal.{0}} (h : InP1 (ordOf M) β) :
    β ∈ ordOf '' {x | InV M x} := by
  have hC := closed_ordV hM
  induction h with
  | zero => exact ⟨[], InV.nil, ordOf_nil⟩
  | one => exact ⟨[Tm.node 0 []], InV.one, ordOf_leaf_eq⟩
  | self => exact ⟨M, InV.self, rfl⟩
  | comp hl _ x hx ih => exact (hC.2 _ hl ih).1 x hx
  | psum hl _ i ih => exact (hC.2 _ hl ih).2 i
  | lh _ h1 _ hδ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    have hxs := stdOrd_of_inV hM hx
    by_cases hs : ∃ t, x = [t]
    · obtain ⟨t, rfl⟩ := hs
      have ht : Std t := ((stdOrd_iff _).mp hxs).2 t (by simp)
      rw [hδ.unique (lemmaL ht)]
      exact ⟨lh t, InV.lh hx, rfl⟩
    · push Not at hs
      rw [hδ.unique (isLh_self_of_not_single hxs hs)]
      exact ⟨x, hx, rfl⟩
  | bar _ hP h1 _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    have hxs := stdOrd_of_inV hM hx
    rcases x with _ | ⟨t, _ | ⟨t', S⟩⟩
    · rw [ordOf_nil] at h1; exact absurd h1 (not_lt.mpr zero_le_one)
    · obtain ⟨w, hw, e⟩ := barClosure hM hx h1
      exact ⟨w, hw, e⟩
    · exact absurd hP (not_pr_of_two hxs)

/-! ## The case `M = (0,0)` -/

theorem inV_leaf {x : List Tm} (hx : InV [Tm.node 0 []] x) : x = [] ∨ x = [Tm.node 0 []] := by
  induction hx with
  | nil => exact Or.inl rfl
  | one => exact Or.inr rfl
  | self => exact Or.inr rfl
  | take _ i ih =>
    rcases ih with rfl | rfl
    · exact Or.inl (List.take_nil)
    · rcases i with _ | i
      · exact Or.inl rfl
      · exact Or.inr (by simp)
  | seg _ t ht ih =>
    rcases ih with rfl | rfl
    · simp at ht
    · rw [List.mem_singleton.mp ht]; exact Or.inr rfl
  | anc _ ha ih =>
    rcases ih with h | h
    · simp at h
    · rw [List.cons.inj h |>.1] at ha; simp [anchor] at ha
  | lh _ ih =>
    rcases ih with h | h
    · simp at h
    · rw [List.cons.inj h |>.1]; right; decide

theorem closed_zero_one : ClosedSet ({0, 1} : Set Ordinal.{0}) := by
  refine ⟨by simp, fun l hl hs => ?_⟩
  rcases hs with hs | hs
  · -- `l.sum = 0`
    have : l = [] := anf_unique hl ⟨by simp, List.Pairwise.nil⟩ (by rw [hs]; rfl)
    subst this; exact ⟨by simp, fun i => by simp⟩
  · -- `l.sum = 1`
    have hs' : l.sum = ([1] : List Ordinal.{0}).sum := by rw [Set.mem_singleton_iff.mp hs]; simp
    have : l = [1] := anf_unique hl ⟨by simpa using pr_one, List.pairwise_singleton _ _⟩ hs'
    subst this
    refine ⟨by simp, fun i => ?_⟩
    rcases i with _ | i <;> simp

theorem isominimal_zero_one : Isominimal ({0, 1} : Finset Ordinal.{0}) := by
  refine ⟨by simpa using closed_zero_one, fun Y _ hpw => ?_⟩
  obtain ⟨f, hf, _, hfy⟩ := hpw
  have hsub : ∀ y ∈ (Y : Set Ordinal.{0}), y = 0 ∨ y = 1 := by
    intro y hy
    have h1 := hfy y hy
    have h2 : f y = 0 ∨ f y = 1 := by simpa using hf.mapsTo hy
    rcases h2 with h2 | h2
    · rw [h2] at h1; exact Or.inl (le_antisymm h1 (zero_le))
    · rw [h2] at h1
      rcases h1.lt_or_eq with h | h
      · exact Or.inl (Order.lt_one_iff.mp h)
      · exact Or.inr h
  -- `0 ∈ Y` and `1 ∈ Y`
  have h0 : (0 : Ordinal.{0}) ∈ (Y : Set Ordinal.{0}) := by
    obtain ⟨y, hy, e⟩ := hf.surjOn (show (0 : Ordinal.{0}) ∈ (({0, 1} : Finset Ordinal.{0}) :
      Set Ordinal.{0}) by simp)
    have := hfy y hy
    rw [e] at this
    rwa [le_antisymm this zero_le] at hy
  have h1 : (1 : Ordinal.{0}) ∈ (Y : Set Ordinal.{0}) := by
    obtain ⟨y, hy, e⟩ := hf.surjOn (show (1 : Ordinal.{0}) ∈ (({0, 1} : Finset Ordinal.{0}) :
      Set Ordinal.{0}) by simp)
    rcases hsub y hy with rfl | rfl
    · exfalso
      obtain ⟨y', hy', e'⟩ := hf.surjOn (show (0 : Ordinal.{0}) ∈ (({0, 1} : Finset Ordinal.{0}) :
        Set Ordinal.{0}) by simp)
      have := hfy y' hy'
      rw [e'] at this
      have hy0 : y' = 0 := le_antisymm this zero_le
      rw [hy0, e] at e'
      exact one_ne_zero e'
    · exact hy
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy; exact hsub y hy
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

/-! ## Theorem 7.1 -/

/-- `V_M` is finite for every nonempty standard node `M`. -/
theorem finite_V_of_ne {M : List Tm} (hM : StdOrd M) (hne : M ≠ []) : {x | InV M x}.Finite := by
  have hpos : 0 < ordOf M := by
    have := (ordOf_lt_iff stdOrd_nil hM).mp (by
      obtain ⟨t, M', rfl⟩ := List.exists_cons_of_ne_nil hne; simp)
    rwa [ordOf_nil] at this
  rcases (Order.one_le_iff_pos.mpr hpos).lt_or_eq with h1 | h1
  · exact finite_V hM h1
  · have hMl : M = [Tm.node 0 []] := ordOf_inj hM (stdOrd_single std_leaf)
      (by rw [← h1, ordOf_leaf_eq])
    subst hMl
    exact (Set.toFinite ({[], [Tm.node 0 []]} : Set (List Tm))).subset (fun x hx => by
      rcases inV_leaf hx with rfl | rfl <;> simp)

/-- **Theorem 7.1 (the Main Theorem)**: for every node `M` (a standard pair sequence,
as its list of root terms), `ι(Φ(M)) = o(M)`.  By Lemma 5.1, `o` is an isomorphism of `Φ(M)`
onto the finite closed set `o[V_M]`, and by Theorem LEAST every isomorphism of `o[V_M]` onto
a set of ordinals is `≥ id`; so `o[V_M]` is the isominimal realization (`iotaPat_eq_least`). -/
theorem mainTheorem {M : List Tm} (hM : StdOrd M) (hne : M ≠ []) :
    iotaPat (phiPat M) M = ordOf M := by
  have hfo := (finite_V_of_ne hM hne).image ordOf
  set X := hfo.toFinset with hXdef
  have hX : (X : Set Ordinal.{0}) = ordOf '' {x | InV M x} := hfo.coe_toFinset
  have h51 := lemma51 hM
  rw [← hX] at h51
  exact iotaPat_eq_least h51 (hX ▸ closed_ordV hM) (fun Y g hg => ordV_least hM hX hg) InV.self

/-- **Theorem 7.1 on matrices**: for a standard pair sequence `M`,
`ι(Φ(M)) = o(M) = 1 + val(pairTerm M)`. -/
theorem mainTheorem_mat {M : PS} (hM : CTPS M) :
    iotaPat (phiPat (nodeOf M)) (nodeOf M) = pairOrdL M ∧
      pairOrdL M = 1 + Googology.Notation.ExBuchholz.Term.val (pairTerm M) := by
  obtain ⟨hS, hSm⟩ := nodeOf_spec hM
  have hne : nodeOf M ≠ [] := by
    intro h; rw [h] at hSm; exact ctps_ne_nil hM hSm.symm
  refine ⟨?_, pairOrdL_of_ne (ctps_ne_nil hM)⟩
  rw [mainTheorem hS hne, ordOf, hSm]

/-! ## Corollary 7.2 -/

/-- **Cor 7.2 (a)**: `Φ` keeps the order:
`M <_p M' ↔ ι(Φ(M)) < ι(Φ(M'))`. -/
theorem cor72a {M M' : PS} (hM : CTPS M) (hM' : CTPS M') :
    Bijectivity.ltPS M M' ↔
      iotaPat (phiPat (nodeOf M)) (nodeOf M) < iotaPat (phiPat (nodeOf M')) (nodeOf M') := by
  rw [(mainTheorem_mat hM).1, (mainTheorem_mat hM').1]
  exact ltPS_iff_pairOrdL_lt (isPair_of_ctps hM) (isPair_of_ctps hM')

/-- **Cor 7.2 (b)**: the image of `ι ∘ Φ` is `[1, ψ_0(Ω_ω))` (with the library's
`ψ_0(Ω_ω)`, `Ord.psi (Ord.Omega ω) 0`). -/
theorem cor72b : Set.range (fun M : {M : PS // CTPS M} =>
    iotaPat (phiPat (nodeOf M.1)) (nodeOf M.1)) =
      Set.Ico 1 (Googology.Notation.ExBuchholz.Ord.psi
        (Googology.Notation.ExBuchholz.Ord.Omega ω) 0) := by
  rw [← val_psiOmegaOmega]
  ext β
  constructor
  · rintro ⟨⟨M, hM⟩, rfl⟩
    simp only
    rw [(mainTheorem_mat hM).1]
    exact ⟨Order.one_le_iff_pos.mpr (pairOrdL_pos (ctps_ne_nil hM)), pairOrdL_lt_bound hM⟩
  · rintro ⟨h1, h2⟩
    have hβ : β ∈ Set.range pairOrdEval.val := by rw [range_pairOrd]; exact h2
    obtain ⟨⟨l, hl⟩, e⟩ := hβ
    have hl0 : l ≠ [] := by
      rintro rfl
      have : pairOrdL [] = β := e
      rw [pairOrdL_nil] at this
      rw [← this] at h1
      exact absurd h1 (not_le.mpr zero_lt_one)
    have hC : CTPS l := ((isPair_iff l).mp hl).resolve_left hl0
    exact ⟨⟨l, hC⟩, by simp only; rw [(mainTheorem_mat hC).1]; exact e⟩

/-! ## The core and the bound of the pair notation

A term with at most n nodes at level m is smaller than the tower
of n+1 successive levels starting at m. Such towers are translations
of the diagonal pair sequences. Thus the countable part of the notation
system is bounded by the value of the Buchholz term for the pair limit.

Every point represented by a nonempty standard pair sequence belongs to
an isominimal set. In the opposite direction the finite copy criterion at
T1bound moves any points above or at T1bound down, fixing everything below.
-/

namespace Towers

def tower (k : ℕ) : ℕ → WP
  | 0 => .th k []
  | n+1 => .th k [tower (k+1) n]

theorem lvl (k n : ℕ) : (tower k n).lvl = k := by cases n <;> rfl

theorem nf (k n : ℕ) : NFP (tower k n) := by
  induction n generalizing k with
  | zero => exact .th (by simp) (by simp) .nil
  | succ n ih =>
    rw [tower]
    exact .th (by simpa using ih (k+1)) (by simp [lvl]) (by simp)


theorem bound (p : WP) (hp : NFP p) (n : ℕ) (hn : p.size ≤ n) :
    p.val < (tower p.lvl n).val := by
  induction p using WellFounded.induction (measure WP.size).wf generalizing n with
  | h p ih =>
    obtain ⟨k,a⟩ := p
    have hp' := WP.size_pos (.th k a)
    obtain _|n := n
    · omega
    change (WP.th k a).val < (tower k (n+1)).val
    refine (val_lt_val_iff hp (show NFP (.th k [tower (k+1) n]) from nf k (n+1))).mpr
      (Or.inl ⟨?_,?_⟩)
    · rw [WP.valS_cons,WP.valS_nil,add_zero]
      refine valS_lt_of_forall (val_isPrincipal (nf _ _)) (val_pos (nf _ _)) fun q hq => ?_
      have hlt := WP.size_lt_of_mem (m := k) hq
      have hq' := hp.of_mem hq
      rcases (hp.lvl_le hq).eq_or_lt with e|e
      · have H := ih q hlt hq' n (by omega)
        rwa [e] at H
      · exact val_lt_of_lvl_lt hq' (nf _ _) (by rw [lvl];exact e)
    · intro s hs
      obtain ⟨hs',he,hsize⟩ := starS_spec k a hp.nfs s hs
      have hl : s.size < (WP.th k a).size := by simp;omega
      have H := ih s hl hs' (n+1) (hl.le.trans hn)
      rw [he] at H
      exact H

def chain (k : ℕ) : ℕ → Tm
  | 0 => .node k []
  | n+1 => .node k [chain (k+1) n]

theorem cy (k n : ℕ) : (chain k n).y = k := by cases n <;> rfl

theorem log_tower (k n : ℕ) : logOmega (tower (k+1) n) = [tower (k+1) n] := by
  cases n with
  | zero => simp [logOmega,tower,isEpsLevel,isEpsPlusN,addS]
  | succ n =>
    apply logOmega_of_eps
    simp [isEpsLevel,tower,lvl]

theorem tm (k n : ℕ) : trTm (chain k n) = tower k n := by
  induction n generalizing k with
  | zero => exact trTm_leaf _
  | succ n ih =>
    rw [chain,trTm_eps (by simp) (by simp [cy]),List.map_singleton,ih,tower]
    simp [epsImg,log_tower,splitLevel,lvl,runStart,expLvl,omegaExp,TR.addAll,addS,minusOnePlus,TR.one]

theorem cols (k n : ℕ) : shUp k (mat [chain k n]) = _root_.PSS.diagSeq k (k+n) := by
  induction n generalizing k with
  | zero => simp [chain,mat_single,shUp,_root_.PSS.diagSeq,List.range'_succ]
  | succ n ih =>
    have e (x : PS) : shUp k (shUp 1 x) = shUp (k+1) x := by
      simp [shUp,List.map_map,Function.comp_def]; intros;omega
    rw [chain,mat_single',Tm.cols_eq]
    change (0+k,k) :: shUp k (shUp 1 (mat [chain (k+1) n])) = _
    rw [e,ih,Nat.zero_add]
    simp [_root_.PSS.diagSeq,show k+1+n-k = n+1 by omega,show k+(n+1)+1-k=n+1+1 by omega,List.range'_succ]


theorem diagonal (n : ℕ) : mat [chain 0 n] = _root_.PSS.diagSeq 0 n := by
  simpa [shUp] using cols 0 n

theorem tower_lt (n : ℕ) : (tower 0 n).val < psiOmegaOmega.val := by
  have h : CTPS (mat [chain 0 n]) := by rw [diagonal];exact Bijectivity.ctps_diagSeq _
  have he := tr [chain 0 n] (Or.inr h)
  rw [valS_trNode,List.map_singleton,List.sum_singleton,tm] at he
  rw [he]
  exact pairOrdL_lt_bound h

theorem val_le_valS {q : WP} {a : List WP} (hq : q ∈ a) : q.val ≤ WP.valS a := by
  induction a with
  | nil => simp at hq
  | cons v a ih =>
    rw [WP.valS_cons]
    rcases List.mem_cons.mp hq with rfl|h
    · exact le_self_add
    · exact (ih h).trans le_add_self


theorem bound_le : T1bound ≤ psiOmegaOmega.val := by
  refine csSup_le ⟨0,[],NFS.nil,by rw [WP.valS_nil];exact Om_pos _,WP.valS_nil⟩ ?_
  rintro _ ⟨a,ha,h1,rfl⟩
  have hl (q : WP) (hq : q ∈ a) : q.lvl = 0 := by
    by_contra! hc
    have hc' := (Om_strictMono.monotone (show 1 ≤ q.lvl by omega)).trans (val_level (ha.1 q hq)).1
    exact h1.not_ge (hc'.trans (val_le_valS hq))
  have hn := nf 0 (WP.sizeS a)
  refine (valS_lt_of_forall (val_isPrincipal hn) (val_pos hn) ?_).le.trans (tower_lt _).le
  intro q hq
  have H := bound q (ha.1 q hq) _ (WP.size_le_sizeS hq)
  rwa [hl q hq] at H


theorem in_core {M : List Tm} (hM : StdOrd M) (hne : M ≠ []) :
    0 ∈ CoreR1 ∧ ordOf M ∈ CoreR1 := by
  have hfo := (finite_V_of_ne hM hne).image ordOf
  let X := hfo.toFinset
  have hx : (X : Set Ordinal.{0}) = ordOf '' {x | InV M x} := hfo.coe_toFinset
  have hc : ClosedSet (X : Set Ordinal.{0}) := hx ▸ closed_ordV hM
  have hm : Isominimal X := by
    refine ⟨hc,fun Y ⟨g,hg⟩ hpw => ?_⟩
    have he := PwLe.antisymm hpw ⟨g,hg.1,hg.2.1,ordV_least hM hx hg⟩
    exact_mod_cast he
  refine ⟨⟨X,hm,hc.1⟩,⟨X,hm,?_⟩⟩
  change ordOf M ∈ (X : Set Ordinal.{0})
  rw [hx]
  exact ⟨M,InV.self,rfl⟩

theorem lower : Set.Iio psiOmegaOmega.val ⊆ CoreR1 := by
  intro β hβ
  rcases eq_or_ne β 0 with rfl|he
  · exact (in_core (stdOrd_single std_leaf) (by simp)).1
  have hr : β ∈ Set.Ico 1 (Googology.Notation.ExBuchholz.Ord.psi
      (Googology.Notation.ExBuchholz.Ord.Omega ω) 0) :=
    ⟨Order.one_le_iff_ne_zero.mpr he,by rw [← val_psiOmegaOmega];exact hβ⟩
  rw [← cor72b] at hr
  obtain ⟨⟨M,hM⟩,rfl⟩ := hr
  obtain ⟨hS, hSm⟩ := nodeOf_spec hM
  have hn : nodeOf M ≠ [] := by
    intro h; rw [h] at hSm; exact ctps_ne_nil hM hSm.symm
  simp only
  rw [mainTheorem hS hn]
  exact (in_core hS hn).2

open Googology.Trans.PoR.InaccPsi in
theorem upper :
    CoreR1 ⊆ Set.Iio T1bound := by
  rintro x ⟨B,hB,hx⟩
  let b := max T1bound (succ (B.sup id))
  have hu (y) (hy : y ∈ B) : y < b :=
    (lt_succ_of_le (Finset.le_sup (f := id) hy)).trans_le (le_max_right _ _)
  obtain ⟨f,hf,hfix,hm,ha,hr⟩ :=
    ((R2.le1R_iff _ _).mp (le1_T1bound (show T1bound ≤ b from le_max_left _ _))).2 B hu
  let A := B.image f
  have hb : Set.BijOn f ↑B ↑A := by
    unfold A
    rw [Finset.coe_image]
    exact ⟨Set.mapsTo_image _ _,hm.injOn,fun _ h => h⟩
  have hg : IsoVia ↑B ↑A f := ⟨hb,hm,ha,hr⟩
  have hp : PwLe ↑A ↑B := by
    let g := Function.invFunOn f (B : Set Ordinal.{0})
    have hi : Set.InvOn g f ↑B ↑A := hb.invOn_invFunOn
    have hg' := hb.symm hi.symm
    refine ⟨g,hg',fun u h v k hlt => ?_,fun u h => ?_⟩
    · exact (hm.lt_iff_lt (hg'.mapsTo h) (hg'.mapsTo k)).mp (by
        rw [hi.2 h,hi.2 k];exact hlt)
    · obtain ⟨v,hv,rfl⟩ := hb.surjOn h
      rw [hi.1 hv]
      rcases lt_or_ge v T1bound with e|e
      · exact (hfix v hv e).le
      · exact (hf v hv).le.trans e
  have he := hB.2 A ⟨f,hg⟩ hp
  obtain ⟨y,hy,rfl⟩ := hb.surjOn (show x ∈ (A : Set Ordinal.{0}) by rw [he];exact hx)
  exact hf y hy

end Towers

theorem T1bound_eq_psi : T1bound = psiOmegaOmega.val := by
  exact le_antisymm Towers.bound_le (le_of_not_gt fun h =>
    (lt_irrefl T1bound) (Towers.upper (Towers.lower (show T1bound ∈ Set.Iio _ from h))))

/-- The core equality for the library's own definitions, with no identification
of external ordinal notations as an additional hypothesis. -/
theorem core_eq_psi : CoreR1 = Set.Iio (Googology.Notation.ExBuchholz.Ord.psi
    (Googology.Notation.ExBuchholz.Ord.Omega ω) 0) := by
  rw [← val_psiOmegaOmega]
  exact Set.Subset.antisymm (T1bound_eq_psi ▸ Towers.upper) Towers.lower

/-- **Cor 7.2 (b)**: the image of `ι ∘ Φ` is the nonzero part of the core. -/
theorem cor72b_core : Set.range (fun M : {M : PS // CTPS M} =>
    iotaPat (phiPat (nodeOf M.1)) (nodeOf M.1)) = CoreR1 \ {0} := by
  rw [cor72b, core_eq_psi]
  ext β
  simp only [Set.mem_Ico, Set.mem_diff, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (lt_of_lt_of_le zero_lt_one h1).ne'⟩
  · rintro ⟨h2, h0⟩; exact ⟨Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h0), h2⟩

end Googology.Trans.PSS.Main
