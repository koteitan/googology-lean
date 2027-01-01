import Googology.Trans.PoR.InaccPsi.R2.Loc
import Googology.Trans.PoR.InaccPsi.R2.CitedC09

/-!
# The core of `R₂^C` after [C09] Theorems 14.10 and 14.14

[C09] T. J. Carlson, "Patterns of resemblance of order 2", APAL 158 (2009) 90–124.

The following results are now proved in `R2.CitedC09`:

* `Iso.symm_exists`, `Iso.toCov`: an isomorphism has an inverse isomorphism; it is a covering.
* `pwLe_le`: if a strictly increasing bijection `h : B → Q` of finite sets has `B ≤pw Q`, then
  `b ≤ h(b)` for every `b ∈ B`.
* `isominimal_least`: an isominimal set of `R₂^C` is pointwise below every closed covering of it
  ([C09] Thm 14.10 (2), for `P*` = the set itself; this is the step "an isominimal set is its own
  least realization" of the paper proof of Theorem CP).

Here we deduce:

* `core_downward`: the core is `Iio κ` for the least `κ ≤₁ ∞`, or `ORD`; in particular an
  initial segment ([C09] Thm 14.14).
* `exists_reach_of_core`: a point of the core has a reach `lh(x) = max{γ | x ≤₁ γ}`.
* `core_subset_of_agree_C`: LOC's corollary without its hypothesis on the core: if `R'` agrees with
  `R₂^C` below the least `κ ≤₁ ∞`, then `Core(R₂^C) ⊆ Core(R')`.
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal

theorem exists_isLeast_leInfC (h : ∃ κ, LeInfC κ) : ∃ κ, IsLeast {k | LeInfC k} κ :=
  ⟨sInf {k | LeInfC k}, csInf_mem h, fun _ hk => csInf_le' hk⟩

/-- [C09] Thm 14.14: the core of `R₂^C` is an initial segment. -/
theorem core_downward {x y : Ordinal.{0}} (hx : x ∈ Core R2C) (hyx : y ≤ x) : y ∈ Core R2C := by
  exact C09_core_initial hyx hx

/-- A point of the core of `R₂^C` has a reach ([C09] Thm 14.14 with `exists_reach`). -/
theorem exists_reach_of_core {x : Ordinal.{0}} (hx : x ∈ Core R2C) : ∃ r, IsReach R2C x r := by
  by_contra hno
  have hinf : LeInfC x := fun g hg => ltInf_iff.1 hno g hg
  obtain ⟨κ, hκ⟩ := exists_isLeast_leInfC ⟨x, hinf⟩
  have hc := C09_thm14_14.1 κ hκ
  rw [hc] at hx
  exact absurd (hκ.2 hinf) (not_le.2 hx)

/-- **LOC's corollary for `R₂^C`, with no hypothesis on the core**: if `R'` agrees with `R₂^C` on all
pairs below the least `κ ≤₁ ∞`, then `Core(R₂^C) ⊆ Core(R')`. -/
theorem core_subset_of_agree_C {R' : Str} {κ : Ordinal.{0}} (hκ : IsLeast {k | LeInfC k} κ)
    (hA : ∀ x y, x < κ → y < κ → (R2C.le1 x y ↔ R'.le1 x y) ∧ (R2C.le2 x y ↔ R'.le2 x y)) :
    Core R2C ⊆ Core R' :=
  core_subset_of_agree (by rw [C09_thm14_14.1 κ hκ]) hA

end Googology.Trans.PoR.InaccPsi.R2
