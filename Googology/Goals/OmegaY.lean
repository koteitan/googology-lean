import Googology.Notation.OmegaY
import Googology.Goals.SequenceOrders

namespace Googology.Notation.OmegaY
open SequenceOrders Relation

theorem omegaOrdered : Ordered omegaYSys StdLt where
  wf := omegaYSys_wf
  tri x y := by
    by_cases e : x = y
    · exact .inr (.inl e)
    have ne : x.1 ≠ y.1 := fun h => e (Subtype.ext h)
    rcases std_comparable omegaYAll_wf x.2 y.2 with h | h
    · exact .inr (.inr ((word_iff omegaYAll_wf y.2 x.2).mpr ⟨h,ne.symm⟩))
    · exact .inl ((word_iff omegaYAll_wf x.2 y.2).mpr ⟨h,ne⟩)
  iff_path := lt_path omegaYAll_wf

noncomputable def omegaValue : omegaYSys.State → Ordinal.{0} := index omegaOrdered

noncomputable def omegaBound : Ordinal.{0} :=
  @Ordinal.type omegaYSys.State StdLt (wo omegaOrdered)

theorem omega_rank (a : omegaYSys.State) : omegaValue a = Rewrite.rank omegaYSys_wf a :=
  index_eq omegaOrdered a

theorem omega_order (a b : omegaYSys.State) : StdLt a b ↔ omegaValue a < omegaValue b := by
  rw [omega_rank, omega_rank]
  exact ranked omegaOrdered a b

theorem omega_injective : Function.Injective omegaValue := by
  intro a b e
  rw [omega_rank, omega_rank] at e
  exact inj omegaOrdered e

theorem omega_range : Set.range omegaValue = Set.Iio omegaBound := index_range omegaOrdered

theorem seed_lt (n : Nat) : StdLt (omegaYStd.gen n) (omegaYStd.gen (n+1)) := by
  apply (word_iff omegaYAll_wf (OmegaYStd.init n) (OmegaYStd.init (n+1))).mpr
  exact ⟨seed_down n _ (by omega), by simp⟩

theorem omega_bound_eq : omegaBound = ⨆ n : Nat, omegaValue (omegaYStd.gen n) := by
  apply le_antisymm
  · by_contra! hβ
    have hm : (⨆ n : Nat, omegaValue (omegaYStd.gen n)) ∈ Set.range omegaValue := by
      rw [omega_range]; exact hβ
    obtain ⟨a,ha⟩ := hm
    obtain ⟨n,h⟩ := down_from_seed a.2
    have le : omegaValue a ≤ omegaValue (omegaYStd.gen n) := by
      by_cases e : a = omegaYStd.gen n
      · exact le_of_eq (congrArg _ e)
      exact ((omega_order _ _).mp ((word_iff omegaYAll_wf a.2 (omegaYStd.gen n).2).mpr
        ⟨h, fun he => e (Subtype.ext he)⟩)).le
    have lt := le.trans_lt ((omega_order _ _).mp (seed_lt n))
    rw [ha] at lt
    exact (not_lt_of_ge (Ordinal.le_iSup (fun k => omegaValue (omegaYStd.gen k)) (n+1))) lt
  · apply Ordinal.iSup_le
    intro n
    have hm : omegaValue (omegaYStd.gen n) ∈ Set.range omegaValue := ⟨_,rfl⟩
    rw [omega_range] at hm
    exact (show omegaValue (omegaYStd.gen n) < omegaBound from hm).le

def omegaOrd := Trans.MatrixOrders.ordRecord (fun _ : Unit => omegaYSys) (fun _ => omegaYStd)
  (fun _ _ => trivial) (fun _ => omegaValue) (fun _ => omegaBound) (fun _ => StdLt)
  (fun _ => omegaYSys_wf) (fun _ => omega_rank) (fun _ => omega_injective)
  (fun _ => omega_range) (fun _ => omega_order) "ω-Y" "ω-Y"

end Googology.Notation.OmegaY
