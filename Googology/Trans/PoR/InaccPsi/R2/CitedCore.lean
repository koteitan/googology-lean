import Googology.Trans.PoR.InaccPsi.R2.NestReflection
import Googology.Trans.PoR.InaccPsi.R2.Cited

/-!
# Countability of the core and finite nests in Carlson’s structure

See FiniteReflection for the antichain argument and NestReflection for the construction.
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal

/-- The countable-ordinal consequence of [C09] Corollary 15.15.
Only the initial segment assertion uses a cited fact. -/
theorem C09_cor15_15 : ∃ κ, κ < Om1 ∧ Core R2C = Set.Iio κ := by
  have hc := Reflection.countable_core R2C
  have hne : ((Core R2C)ᶜ).Nonempty := by
    by_contra hn
    have hall : Set.Iio Om1 ⊆ Core R2C := fun x _ => Classical.byContradiction fun h => hn ⟨x,h⟩
    exact (lt_irrefl Om1) (Reflection.small_initial (hc.mono hall))
  let a := sInf (Core R2C)ᶜ
  have he : Core R2C = Set.Iio a := by
    ext y
    exact ⟨fun hy => lt_of_not_ge (fun h => (csInf_mem hne) (C09_core_initial h hy)),
      fun hy => Classical.byContradiction fun h => hy.not_ge (csInf_le' (show y ∈ (Core R2C)ᶜ from h))⟩
  exact ⟨a,Reflection.small_initial (he ▸ hc),he⟩

/-- The finite nests used in [C09] §15, obtained by reflection. -/
theorem C09_nestk : ∀ k : ℕ, ∃ a b : ℕ → Ordinal.{0}, NestSeq k a b := Reflection.nests

end Googology.Trans.PoR.InaccPsi.R2
