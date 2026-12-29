import GoogologyTSS
import Lean

namespace Googology.TSS
open Notation.ExBuchholz Term Ytosk.Inverse.Witness

#guard (toTrio (num 0)).1 == []
#guard (toTrio (num 3)).1 == [(0,0,0),(0,0,0),(0,0,0)]
#guard (toTrio low).1 == [(0,0,0),(1,0,0)]
#guard (toTrio high).1 == [(0,0,0),(1,1,1)]
#guard (toPsi highM).1 == high.1
#guard (toPsi (toTrio low)).1 == low.1

/-- The upstream records are noncomputable. Build executable audit lines
directly from the two directions of the proved equivalence. -/
private def directions {R Q : Rewrite} (F : R.State ≃ Q.State)
    (srcEn srcJa dstEn dstJa : String)
    (noStep : ¬ ∀ a b, R.Rel b a → Q.Rel (F b) (F a))
    (cof : ∀ a c, Q.Rel c (F a) → ∃ b, R.Rel b a ∧ Relation.ReflTransGen Q.Rel c (F b))
    (hR : R.WF) (hQ : Q.WF) (eq : ∀ a, Rewrite.rank hQ (F a) = Rewrite.rank hR a) :
    TransGoals (fun _ : Unit => R) (fun _ => Q) (fun _ _ => True) (fun _ => F) where
  sourceEn := srcEn
  sourceJa := srcJa
  targetEn := dstEn
  targetJa := dstJa
  preserves := .refuted fun h => noStep fun a b => h () a b trivial trivial
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply noStep
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun e => hne ((h ()).2 a trivial e), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => F.injective h
  surjective := .proved fun _ c => ⟨F.symm c, trivial, F.apply_symm_apply c⟩
  cofinal := .proved fun _ a _ c h => by
    obtain ⟨b, hb, hr⟩ := cof a c h
    exact ⟨b, trivial, hb, hr⟩
  rank := .proved fun _ => ⟨hR, hQ, fun a _ => eq a⟩

open Goals in
def forward := directions (R := exbOT) (Q := trio) equivalence
  exbNotation.labelEn exbNotation.labelJa systemGoals.labelEn systemGoals.labelJa
  not_one_step cofinal exbOT_wf bm4_wf rank

open Goals in
def backward := directions (R := trio) (Q := exbOT) equivalence.symm
  systemGoals.labelEn systemGoals.labelJa exbNotation.labelEn exbNotation.labelJa
  reverse_not_one_step reverse_cofinal bm4_wf exbOT_wf
  (fun M => by simpa using (rank (toPsi M)).symm)

def audit : List AuditLine :=
  systemGoals.lines (toString ``systemGoals) ++
  ordinalGoals.lines (toString ``ordinalGoals) ++
  forward.lines (toString ``forward) ++
  backward.lines (toString ``backward)

#eval do
  IO.println "Googology.TSS.audit"
  AuditLine.printAll audit

open Lean Elab Command in
elab "#tss_axioms" : command => do
  let axs ← liftCoreM <| collectAxioms ``Googology.TSS.audit
  let names := (axs.map toString).qsort (· < ·)
  logInfo m!"TSS audit axioms\nGOALS-AXIOMS\t{",".intercalate names.toList}"

#tss_axioms
#print axioms terminates
#print axioms wf_with_sro
#print axioms agrees_iff
#print axioms rank_iff

end Googology.TSS
