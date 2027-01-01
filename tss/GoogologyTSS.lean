import Googology.Goals
import Inverse.Correspondence

/-!
# Countable extended Buchholz terms and standard BM4 trio sequences below SRO

The two maps and their proofs come from koteitan/trio. The additional
statements here relate them to the old restricted map and the ordinal
evaluation interface of Googology.
-/

namespace Googology.TSS

open Notation.ExBuchholz Term Goals
open Trans.BMS (exbE0)
open Ytosk.Inverse

export Ytosk.Inverse (trio bm4_wf bm4_rank embed)
export Ytosk.Inverse.Correspondence
  (toTrio toPsi equivalence toPsi_toTrio toTrio_toPsi graph order reach reverse_reach
   cofinal reverse_cofinal rank rank_eq_val matrix_rank not_one_step reverse_not_one_step
   toAll image standardGoals reverseGoals allGoals)

/-- The old formula for ψ₀(Ω_α) agrees with the total translation exactly
at the positive indices in its domain. At zero it maps ω to the empty matrix. -/
theorem agrees_iff (α : exbE0.State) :
    toAll (trioSource α) = exbToTrio (trioSource α) ↔ α.1 ≠ .nil := by
  rw [toAll, ← Index.embed_eq, embed_injective.eq_iff, graph]
  exact Index.val_iff α

/-- This settles the successor cases left by trioSource_rank_reduction. -/
theorem rank_iff (α : exbE0.State) : TrioRankAt α ↔ α.1 ≠ .nil := by
  refine ⟨fun h e => trioSource_not_rank_zero α e h, fun h => ?_⟩
  rw [TrioRankAt, ← (agrees_iff α).mpr h]
  exact (bm4_rank _).symm.trans (rank _)

/-- The measure reads the matrix as a term, then takes its ordinal value. -/
noncomputable def evaluation : Eval trio (· < · : Ordinal.{0} → Ordinal.{0} → Prop) where
  val M := val (toPsi M).1
  val_lt M N h := val_lt_val (toPsi N).2.1 (toPsi M).2.1
    ((Trans.PSS.exbOT_transGen_iff _ _).mp ((reverse_reach M N).mpr (.single h)))

theorem terminates : trio.Terminates := evaluation.terminates Ordinal.lt_wf

/-- SRO itself can start an expansion chain even though it has no term. -/
theorem wf_with_sro : WellFounded Ytosk.Step' :=
  Ytosk.terminates_of_desc3 Correspondence.descent

theorem evaluation_cofinal : evaluation.Cofinal := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  exact Eval.cofinal_of_rank_eq evaluation matrix_rank

/-- Standardness and exclusion of SRO are part of the state type.
The generators are the expansions of SRO with every copy count. -/
def standard : trio.Std where
  Standard _ := True
  gen n := ⟨Ytosk.expand Ytosk.SRO n, .exp n .sro, Ytosk.expand_ne_SRO .sro n⟩
  gen_std _ := trivial
  step_std _ _ _ := trivial

def systemGoals : NotationGoals (fun _ : Unit => trio) (fun _ => standard) where
  labelEn := "standard BM4 trio sequences below SRO"
  labelJa := "SRO 未満の標準トリオ数列 (BM4)"
  expansion := some fun _ => {
    Code := Ytosk.Mat
    enc := Subtype.val
    run := Ytosk.expand
    halt := List.isEmpty
    enc_step := fun _ _ => rfl
    halt_iff := fun _ => List.isEmpty_iff
    source := "Ytosk.expand in koteitan/trio, including copy count zero" }
  wf := .proved fun _ => standard.wf_of_wf bm4_wf

theorem value_image :
    {β | ∃ M, standard.Standard M ∧ evaluation.val M = β} = Set.Iio (Ord.psi Lam 0) := by
  rw [← exbOT_image]
  ext β
  constructor
  · rintro ⟨M, _, rfl⟩
    exact ⟨toPsi M, trivial, rfl⟩
  · rintro ⟨a, _, rfl⟩
    exact ⟨toTrio a, trivial, by change val (toPsi (toTrio a)).1 = _; rw [toPsi_toTrio]⟩

def ordinalGoals : OrdGoals (fun _ : Unit => trio) (fun _ => standard)
    (fun _ => evaluation.val) (fun _ => Set.Iio (Ord.psi Lam 0))
    (fun _ M N => TRIO.seqlex M.1 N.1) where
  labelEn := systemGoals.labelEn
  labelJa := systemGoals.labelJa
  injective := .proved fun _ M N _ _ h => equivalence.symm.injective
    (Subtype.ext (val_inj_of_OT (toPsi M).2.1 (toPsi N).2.1 h))
  surjective := .proved fun _ => value_image
  decreasing := .proved fun _ M N _ _ => evaluation.val_lt M N
  cofinal := .proved fun _ => evaluation_cofinal.std standard
  rank := .proved fun _ => ⟨standard.wf_of_wf bm4_wf, fun M h =>
    (matrix_rank M).symm.trans (standard.rank_eq bm4_wf M h).symm⟩
  order := .proved fun _ M N _ _ => by
    have h := order (toPsi M) (toPsi N)
    rw [toTrio_toPsi, toTrio_toPsi] at h
    exact h.trans (lt_iff_val_lt (toPsi M).2.1 (toPsi N).2.1)

end Googology.TSS
