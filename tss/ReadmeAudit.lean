import GoogologyTSS
import Lean

/-! Audit the root README tables in the TSS project, where both sets of proofs are available. -/

namespace Googology.TSS

/-- Use the matrix from the expansion rule as the boundary in both row labels. -/
def readmeAudit : List AuditLine :=
  let sro := String.join <| Ytosk.SRO.map fun (a, b, c) => s!"({a},{b},{c})"
  let row := { ordinalGoals with
    labelEn := s!"3-row BMS below `{sro}`"
    labelJa := s!"`{sro}` 未満の 3 行の BMS" }
  Goals.audit ++ row.lines (toString ``Googology.TSS.ordinalGoals)

#eval do
  IO.println "Googology.TSS.readmeAudit"
  AuditLine.printAll readmeAudit

open Lean Elab Command in
elab "#readme_axioms" : command => do
  let axs ← liftCoreM <| collectAxioms ``Googology.TSS.readmeAudit
  let names := (axs.map toString).qsort (· < ·)
  logInfo m!"README audit axioms\nGOALS-AXIOMS\t{",".intercalate names.toList}"

#readme_axioms

end Googology.TSS
