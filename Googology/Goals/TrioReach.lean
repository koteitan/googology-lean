import Googology.Goals.Basic
import Googology.Trans
import Googology.Trans.ExBuchholz.BMS.Trio.TrioSucc
import Googology.Trans.BMS.ExBuchholz.PSS.StepBound
import Googology.Trans.DBMS.BMS.ThreeRowLift

/-!
# Extended Buchholz terms → trio sequences

This file defines the map and domain used by `exbToTrioGoals` in `Googology.Goals`.
Write M(α) for the image of ψ₀(Ω_α), α < ε₀.

* `exbToTrioChecked` records the proofs and counterexamples for all fields.
  The image of ω is empty, and no image has length one. One-step preservation
  already fails for the positive indices ω+1 and ω.
* `exbToTrio_transGen_iff` and `exbToTrio_rank_lt_iff` give the equivalences
  for reachability and strict comparison of ranks. Only the endpoints have
  to lie in the domain. Steps use the bracket numbering of `bmsAllL 2`.
* `trioSource_cofinal_iff` characterizes cofinality pointwise. At zero
  cofinality holds vacuously because the target is halted.
* `trioSource_succ_min_steps` gives the exact cost at successors.
  `TrioCost.min_steps` proves that one step at ω^(n+1) · 2 can cost n+2
  target steps, with no shorter path.
* `trioSource_rank_iff_of_le_omega` settles the ranks through ω.
  `trioSource_rank_reduction` leaves only successor indices above ω to check.
-/

namespace Googology.Goals

open Googology.Trans.BMS Googology.Trans.PSS
open Googology.Notation.ExBuchholz Googology.Notation.ExBuchholz.Term
open Relation TrioCofinal TrioCofPsi TrioSucc

/-- The trio matrix of `ψ_0(Ω_α)` by `omegaIndexMatrix`, and `[]` on every
other term. -/
def omegaIndexOf : Term → List (List Nat)
  | .cons .nil (.cons α .nil .nil) .nil => omegaIndexMatrix α
  | _ => []

theorem omegaIndexOf_col_len (X : Term) : ∀ c ∈ omegaIndexOf X, c.length = 2 + 1 := by
  unfold omegaIndexOf
  split
  · exact fun c hc => (WF3_omegaIndexMatrix _ c hc).1
  · intro c hc
    exact absurd hc (by simp)

/-- Extended Buchholz's ψ → trio sequences, as a map into all three-row
matrices on the entries. -/
def exbToTrio (A : exbOT.State) : (bmsAllL 2).State :=
  ⟨omegaIndexOf A.1, omegaIndexOf_col_len A.1⟩

/-- The terms `ψ_0(Ω_α)` with `α < ε₀`: where `exbToTrio` is about. -/
def TrioDom (A : exbOT.State) : Prop :=
  ∃ α, OT α ∧ α < te0 ∧ A.1 = psi nil (psi α nil)

/-- On its domain, `exbToTrio` is one to one (`omegaIndexMatrix_injective`,
`Trans/ExBuchholz/BMS/Trio/TrioMono.lean`). -/
theorem exbToTrio_injective : ∀ (_ : Unit) (a b : exbOT.State), TrioDom a → TrioDom b →
    exbToTrio a = exbToTrio b → a = b := by
  rintro _ a b ⟨α, hα, hαe, ha⟩ ⟨β, hβ, hβe, hb⟩ h
  have h1 : omegaIndexOf a.1 = omegaIndexOf b.1 := congrArg Subtype.val h
  rw [ha, hb] at h1
  have h2 : omegaIndexMatrix α = omegaIndexMatrix β := h1
  have h3 := omegaIndexMatrix_injective (α := ⟨α, hα, hαe⟩) (β := ⟨β, hβ, hβe⟩) h2
  have hαβ : α = β := congrArg Subtype.val h3
  subst hαβ
  exact Subtype.ext (ha.trans hb.symm)

/-- Reachability on the trio fragment, using the target of exbToTrio. -/
theorem trio_transGen_iff (a b : (bmsAllL 2).State)
    (ha : TrioStdL a.1) (hb : TrioStdL b.1) :
    TransGen (bmsAllL 2).Rel b a ↔ b.1 < a.1 := by
  constructor
  · intro h
    suffices TrioStdL b.1 ∧ b.1 < a.1 from this.2
    clear hb
    induction h using TransGen.head_induction_on with
    | single h =>
      obtain ⟨hne, n, rfl⟩ := h
      exact ⟨.step n ha, trio_expand_lt ha hne n⟩
    | head h _ ih =>
      obtain ⟨hne, n, rfl⟩ := h
      exact ⟨.step n ih.1, _root_.lt_trans (trio_expand_lt ih.1 hne n) ih.2⟩
  · induction a using WellFounded.induction (bmsAllL_wf 2) with
    | h a ih =>
      intro hlt
      have hne : a.1 ≠ [] := fun he => List.not_lt_nil b.1 (he ▸ hlt)
      obtain ⟨n, hn⟩ := trio_cofinal ha hb hlt
      have hs : (bmsAllL 2).Rel ((bmsAllL 2).step a n) a := ⟨hne, n, rfl⟩
      rcases hn with he | hlt'
      · rw [show b = (bmsAllL 2).step a n from Subtype.ext he]
        exact .single hs
      · exact .tail (ih _ hs (.step n ha) hlt') hs

/-- Standardness in the precise z < 2 fragment. -/
theorem exbToTrio_std {a : exbOT.State} (ha : TrioDom a) :
    TrioStdL (exbToTrio a).1 := by
  obtain ⟨α, hα, hlt, he⟩ := ha
  change TrioStdL (omegaIndexOf a.1)
  rw [he]
  exact trioStdL_omegaIndexMatrix ⟨α, hα, hlt⟩

theorem exbToTrio_lt_iff {a b : exbOT.State} (ha : TrioDom a) (hb : TrioDom b) :
    (exbToTrio b).1 < (exbToTrio a).1 ↔ b.1 < a.1 := by
  obtain ⟨α, hα, hαe, he⟩ := ha
  obtain ⟨β, hβ, hβe, hf⟩ := hb
  change omegaIndexOf b.1 < omegaIndexOf a.1 ↔ _
  rw [he, hf]
  exact (omegaIndexMatrix_lt_iff ⟨β, hβ, hβe⟩ ⟨α, hα, hαe⟩).trans psiOmega_lt_iff.symm

/-- Intermediate states of either chain may be outside the image. -/
theorem exbToTrio_transGen_iff {a b : exbOT.State} (ha : TrioDom a) (hb : TrioDom b) :
    TransGen (bmsAllL 2).Rel (exbToTrio b) (exbToTrio a) ↔ TransGen exbOT.Rel b a := by
  rw [trio_transGen_iff _ _ (exbToTrio_std ha) (exbToTrio_std hb),
    exbOT_transGen_iff, exbToTrio_lt_iff ha hb]

theorem exbToTrio_preserves_transGen {a b : exbOT.State} (ha : TrioDom a) (hb : TrioDom b)
    (h : exbOT.Rel b a) : TransGen (bmsAllL 2).Rel (exbToTrio b) (exbToTrio a) :=
  (exbToTrio_transGen_iff ha hb).mpr (.single h)

/-- The order of ranks is preserved even though equality of ranks fails. -/
theorem exbToTrio_rank_lt_iff {a b : exbOT.State} (ha : TrioDom a) (hb : TrioDom b) :
    Rewrite.rank (bmsAllL_wf 2) (exbToTrio b) < Rewrite.rank (bmsAllL_wf 2) (exbToTrio a) ↔
    Rewrite.rank exbOT_wf b < Rewrite.rank exbOT_wf a := by
  rw [Rewrite.rank_def, Rewrite.rank_def, Rewrite.rank_def, Rewrite.rank_def,
    ← transGen_iff_rank_lt rank_exbOT_injective]
  constructor
  · intro h
    rcases lt_trichotomy b.1 a.1 with hlt | he | hgt
    · exact (exbOT_transGen_iff a b).mpr hlt
    · have : b = a := Subtype.ext he
      subst b
      exact absurd h (_root_.lt_irrefl _)
    · exact absurd (rank_lt_of_transGen
        ((exbToTrio_transGen_iff hb ha).mpr ((exbOT_transGen_iff b a).mpr hgt)))
        (not_lt_of_ge h.le)
  · exact fun h => rank_lt_of_transGen ((exbToTrio_transGen_iff ha hb).mpr h)

/-- A term in the domain, packaged as a state. -/
def trioSource (α : exbE0.State) : exbOT.State :=
  ⟨psiOmega α.1, OT_psiOmega_state α, psi_lt_psi_iff.mpr (.inl (by decide))⟩

theorem trioSource_dom (α : exbE0.State) : TrioDom (trioSource α) :=
  ⟨_, α.2.1, α.2.2, rfl⟩

theorem trioSource_image (α : exbE0.State) :
    (exbToTrio (trioSource α)).1 = omegaIndexMatrix α.1 := rfl

/-- At a successor index the step with bracket zero removes one level. -/
theorem trioSource_succ_step (α β : exbE0.State) (h : α.1 = addT β.1 t1) :
    exbOT.step (trioSource α) 0 = trioSource β := by
  apply Subtype.ext
  change fs (psiOmega α.1) (idx (psiOmega α.1) 0) = psiOmega β.1
  rw [h, fs_psiOmega_succ]
  rfl

/-- For a nonzero limit predecessor, every target step still has an extra
column after the predecessor's image. -/
theorem trioSource_succ_gap (α β : exbE0.State) (h : α.1 = addT β.1 t1)
    (hne : β.1 ≠ nil) (hz : sZ β.1 = false) (n : Nat) :
    (exbToTrio (trioSource β)).1 <
      ((bmsAllL 2).step (exbToTrio (trioSource α)) n).1 := by
  change omegaIndexMatrix β.1 < expandRL 3 n (omegaIndexMatrix α.1)
  rw [h, expand_succ_lim hne hz, ladder_succ_left]
  exact lt_append_cons _ _ _

private def idxW : exbE0.State := ⟨Term.tw, by decide, by decide⟩
private def idxW1 : exbE0.State := ⟨addT Term.tw t1, by decide, by decide⟩

/-- The counterexample has positive indices ω+1 and ω. -/
theorem exbToTrio_not_preserves : ¬ (∀ (_ : Unit) (a b : exbOT.State),
    TrioDom a → TrioDom b → exbOT.Rel b a →
      (bmsAllL 2).Rel (exbToTrio b) (exbToTrio a)) := by
  intro h
  have hr : exbOT.Rel (trioSource idxW) (trioSource idxW1) :=
    ⟨(by intro he; cases he), 0, (trioSource_succ_step idxW1 idxW rfl).symm⟩
  obtain ⟨_, n, hn⟩ := h () _ _ (trioSource_dom _) (trioSource_dom _) hr
  exact (trioSource_succ_gap idxW1 idxW rfl (by decide) (by decide) n).ne
    (congrArg Subtype.val hn)

theorem exbToTrio_not_commutes : ¬ (∃ ρ : Unit → Nat → Nat, ∀ i,
    (∀ (a : exbOT.State) k, TrioDom a → TrioDom (exbOT.step a k) ∧
      exbToTrio (exbOT.step a k) = (bmsAllL 2).step (exbToTrio a) (ρ i k)) ∧
    (∀ a, TrioDom a → (bmsAllL 2).halted (exbToTrio a) → exbOT.halted a)) := by
  rintro ⟨ρ, h⟩
  apply exbToTrio_not_preserves
  rintro i a _ ha _ ⟨hne, n, rfl⟩
  exact ⟨fun hh => hne ((h i).2 a ha hh), ρ i n, ((h i).1 a n ha).2⟩

/-- No image has exactly one column, even among standard targets. -/
theorem exbToTrio_length_ne_one {a : exbOT.State} (ha : TrioDom a) :
    (exbToTrio a).1.length ≠ 1 := by
  obtain ⟨α, _, _, he⟩ := ha
  change (omegaIndexOf a.1).length ≠ 1
  rw [he]
  change (omegaIndexMatrix α).length ≠ 1
  cases α with
  | nil => decide
  | cons p q r =>
    by_cases h : q = nil <;> simp [omegaIndexMatrix, addUnits, bodyU, h]

theorem exbToTrio_not_surjective : ¬ (∀ (_ : Unit) (c : (bmsAllL 2).State),
    ∃ a, TrioDom a ∧ exbToTrio a = c) := by
  intro h
  obtain ⟨a, ha, e⟩ := h () ⟨[[0, 0, 0]], by simp⟩
  apply exbToTrio_length_ne_one ha
  rw [e]
  rfl

/-- M(0) = [], whereas the source is ψ₀(1) = ω. -/
theorem trioSource_not_rank_zero (α : exbE0.State) (he : α.1 = nil) :
    Rewrite.rank (bmsAllL_wf 2) (exbToTrio (trioSource α)) ≠
    Rewrite.rank exbOT_wf (trioSource α) := by
  have hh : (bmsAllL 2).halted (exbToTrio (trioSource α)) := by
    change omegaIndexMatrix α.1 = []
    rw [he]
    rfl
  rw [Rewrite.rank_def, Rewrite.rank_def, Rewrite.rank_halted hh, rank_exbOT_eq_val]
  rw [← val_nil]
  exact (val_lt_val (by decide) (trioSource α).2.1 (nil_lt_cons _ _ _)).ne

theorem exbToTrio_not_rank : ¬ (∀ (_ : Unit), ∃ (hR : exbOT.WF) (hQ : (bmsAllL 2).WF),
    ∀ a, TrioDom a → Rewrite.rank hQ (exbToTrio a) = Rewrite.rank hR a) := by
  intro h
  obtain ⟨_, _, he⟩ := h ()
  let z : exbE0.State := ⟨nil, by decide, by decide⟩
  exact trioSource_not_rank_zero z rfl (he _ (trioSource_dom z))

/-- Pointwise version of the cofinality field of TransGoals. -/
def TrioCofinalAt (a : exbOT.State) : Prop :=
  ∀ c, (bmsAllL 2).Rel c (exbToTrio a) →
    ∃ b, TrioDom b ∧ exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel c (exbToTrio b)

/-- For a limit index the two-sided comparison of fundamental sequences
gives actual finite reachability, with a witness on the source side. -/
theorem trioSource_cofinal_limit (α : exbE0.State) (hd : dom α.1 = Term.tw) :
    TrioCofinalAt (trioSource α) := by
  rintro _ ⟨_, k, rfl⟩
  obtain ⟨n, hn⟩ := (trioPsi_fs α hd).2.2.2.2 k
  refine ⟨trioSource (exbE0.step α n), trioSource_dom _,
    ⟨(by intro h; cases h), n+1, Subtype.ext ((trioPsi_fs α hd).1 n).symm⟩, ?_⟩
  rcases hn with he | hlt
  · exact reflTransGen_iff_eq_or_transGen.mpr (.inl (Subtype.ext he.symm))
  · exact ((trio_transGen_iff _ _ (exbToTrio_std (trioSource_dom _))
      (.step k (exbToTrio_std (trioSource_dom α)))).mpr hlt).to_reflTransGen

/-- At a successor index, bracket zero is the only step back into TrioDom. -/
theorem trioSource_succ_rel {α : exbE0.State} {β : Term} (he : α.1 = addT β t1)
    {b : exbOT.State} (hb : TrioDom b) (hr : exbOT.Rel b (trioSource α)) :
    b.1 = psiOmega β := by
  obtain ⟨_, n, hn⟩ := hr
  have h : b.1 = fs (psiOmega α.1) (idx (psiOmega α.1) n) := congrArg Subtype.val hn
  rw [he, fs_psiOmega_succ] at h
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨γ, _, _, hg⟩ := hb
    rw [hg] at h
    simp [towerT] at h

/-- Every successor index has an expansion above all in-domain members. -/
theorem trioSource_not_cofinal_succ (α : exbE0.State) {β : Term}
    (he : α.1 = addT β t1) : ¬ TrioCofinalAt (trioSource α) := by
  intro h
  have hlt : omegaIndexMatrix β < towerMatrix β 1 := by
    by_cases hβ : β = nil
    · subst β
      exact List.nil_lt_cons _ _
    · rcases omegaIndexMatrix_le_towerMatrix hβ 0 with e | l
      · rw [e]; exact towerMatrix_lt_succ β 0
      · exact _root_.lt_trans l (towerMatrix_lt_succ β 0)
  obtain ⟨n, hn⟩ := towerMatrix_le_expand β 1
  have hh : omegaIndexMatrix β < expandRL 3 n (omegaIndexMatrix α.1) := by
    rw [he]
    rcases hn with e | l
    · rw [← e]; exact hlt
    · exact _root_.lt_trans hlt l
  have hne : ¬ (bmsAllL 2).halted (exbToTrio (trioSource α)) :=
    omegaIndexMatrix_ne_nil (by rw [he]; exact addT_one_ne_nil β)
  obtain ⟨b, hb, hr, hreach⟩ := h _ ⟨hne, n, rfl⟩
  have hmat : (exbToTrio b).1 = omegaIndexMatrix β := by
    change omegaIndexOf b.1 = _
    rw [trioSource_succ_rel he hb hr]
    rfl
  rw [← hmat] at hh
  rcases reflTransGen_iff_eq_or_transGen.mp hreach with e | l
  · exact hh.ne (congrArg Subtype.val e)
  · exact hh.not_gt ((trio_transGen_iff _ _ (exbToTrio_std hb)
      (.step n (exbToTrio_std (trioSource_dom α)))).mp l)

theorem trioSource_cofinal_iff (α : exbE0.State) :
    TrioCofinalAt (trioSource α) ↔ dom α.1 ≠ t1 := by
  constructor
  · intro h hd
    obtain ⟨β, he⟩ := eq_addT_one_of_dom _ hd
    exact trioSource_not_cofinal_succ α he h
  · intro hd
    by_cases h : α.1 = nil
    · have he : (bmsAllL 2).halted (exbToTrio (trioSource α)) := by
        change omegaIndexMatrix α.1 = []
        rw [h]; rfl
      exact fun _ hr => absurd he hr.1
    · exact trioSource_cofinal_limit α
        ((dom_eq_one_or_tw _ α.2.1 (Term.lt_trans α.2.2 te0_lt_tW) h).resolve_left hd)

theorem exbToTrio_not_cofinal : ¬ (∀ (_ : Unit) a, TrioDom a → TrioCofinalAt a) :=
  fun h => trioSource_not_cofinal_succ idxW1 (β := Term.tw) rfl (h () _ (trioSource_dom _))

/-- Completed record for the original map on its original domain. -/
def exbToTrioChecked : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => TrioDom) (fun _ => exbToTrio) where
  sourceEn := "extended Buchholz's ψ"
  sourceJa := "拡張ブーフホルツ ψ"
  targetEn := "trio sequences"
  targetJa := "トリオ数列"
  preserves := .refuted exbToTrio_not_preserves
  commutes := .refuted exbToTrio_not_commutes
  injective := .proved exbToTrio_injective
  surjective := .refuted exbToTrio_not_surjective
  cofinal := .refuted exbToTrio_not_cofinal
  rank := .refuted exbToTrio_not_rank

/-- Extended Buchholz's ψ → trio sequences: `omegaIndexMatrix`, transcribed
from koteitan/trio, on the terms `ψ_0(Ω_α)` with `α < ε₀`, into all
three-row matrices. -/
def exbToTrioGoals : TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2)
    (fun _ => TrioDom) (fun _ => exbToTrio) := exbToTrioChecked

open StepBound (Steps)

/-- A step drops at most one column, even outside the standard fragment. -/
theorem trio_steps_length {m : Nat} {a b : (bmsAllL 2).State}
    (h : Steps (bmsAllL 2).Rel m a b) : a.1.length ≤ b.1.length + m := by
  induction m generalizing a with
  | zero =>
    change a = b at h
    simp [h]
  | succ m ih =>
    obtain ⟨_, ⟨_, k, rfl⟩, hs⟩ := h
    have hl := (expandRL_prefix_le 3 a.1 (Nat.zero_le k)).length_le
    rw [TrioStd.expandRL_zero _ _ a.2, List.length_dropLast] at hl
    have hu : (expandRL 3 k a.1).length ≤ b.1.length + m := ih hs
    omega

/-- Removing a suffix by zero brackets takes exactly its length in steps. -/
theorem trio_prefix_steps {a b : (bmsAllL 2).State} (s : List (List Nat))
    (e : a.1 = b.1 ++ s) : Steps (bmsAllL 2).Rel s.length a b := by
  induction s using List.reverseRecOn generalizing a with
  | nil => exact Subtype.ext (by simpa using e)
  | append_singleton s c ih =>
    rw [← List.append_assoc] at e
    rw [List.length_append, List.length_singleton]
    refine ⟨(bmsAllL 2).step a 0, ⟨?_, 0, rfl⟩, ih ?_⟩
    · change a.1 ≠ []
      simp [e]
    · change expandRL 3 0 a.1 = _
      rw [TrioStd.expandRL_zero _ _ a.2, e, List.dropLast_concat]

theorem trio_prefix_min_steps {a b : (bmsAllL 2).State} (s : List (List Nat))
    (e : a.1 = b.1 ++ s) (k : Nat) (hk : s.length = k) :
    Steps (bmsAllL 2).Rel k a b ∧ ∀ m, Steps (bmsAllL 2).Rel m a b → k ≤ m := by
  subst k
  refine ⟨trio_prefix_steps s e, fun m hm => ?_⟩
  have hl := trio_steps_length hm
  rw [e, List.length_append] at hl
  omega

/-- The exact cost of the in-domain step at every successor index. -/
theorem trioSource_succ_min_steps (α β : exbE0.State) (he : α.1 = addT β.1 t1) :
    let k := if sZ β.1 then 1 else 2
    Steps (bmsAllL 2).Rel k (exbToTrio (trioSource α)) (exbToTrio (trioSource β)) ∧
    ∀ m, Steps (bmsAllL 2).Rel m (exbToTrio (trioSource α)) (exbToTrio (trioSource β)) →
      k ≤ m := by
  apply trio_prefix_min_steps _ (show omegaIndexMatrix α.1 = _ from
    he ▸ omegaIndexMatrix_succ β.1)
  split <;> simp_all

namespace TrioCost

private theorem dom_pos (n : Nat) : dom (numeral (n + 1)) = t1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral_succ, numeral_succ, dom_cons_cons]; exact ih

private theorem ot_power (n : Nat) : OT (psi nil (numeral (n+1))) := by
  apply OT_psi_of (by decide) (OT_numeral _)
  intro x hx
  rw [G_numeral_eq_nil _ _ _ hx, numeral_succ]
  exact nil_lt_cons _ _ _

private theorem power_lt (n : Nat) : psi nil (numeral (n+1)) < te0 :=
  psi_lt_psi_iff.mpr (.inr ⟨rfl, Term.lt_trans (numeral_lt_tw _) (by decide)⟩)

/-- ω^(n+1) -/
def single (n : Nat) : exbE0.State := ⟨psi nil (numeral (n+1)), ot_power n, power_lt n⟩

/-- ω^(n+1) · 2 -/
def double (n : Nat) : exbE0.State :=
  ⟨cons nil (numeral (n+1)) (psi nil (numeral (n+1))),
    OT_repeatPrin (ot_power n) 2, cons_lt_psi_iff.mpr (power_lt n)⟩

theorem source_step (n : Nat) : exbOT.step (trioSource (double n)) 0 = trioSource (single n) := by
  have hd : dom (double n).1 = Term.tw :=
    (dom_cons_cons _ _ _ _ _).trans (dom_psi_of_one (dom_pos n))
  apply Subtype.ext
  change fs (psiOmega (double n).1) (idx (psiOmega (double n).1) 0) = psiOmega (single n).1
  rw [idx_psiOmega hd, idx_of_dom_tw hd, fs_psiOmega hd]
  congr 1
  change fs (cons nil (numeral (n+1)) (cons nil (numeral (n+1)) nil)) (numeral 0) = _
  rw [fs, fs_psi_of_one_numeral (dom_pos n)]
  rfl

private theorem peel_num (n : Nat) : peelOne (numeral (n+1)) = numeral n := by
  have h : ∀ m, isFiniteT (numeral m) = true := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [numeral_succ, isFiniteT, ih]
  simp only [peelOne, h, if_true]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral_succ, dropLastT, if_neg (by simp [numeral_succ]), ih]
    rfl

private theorem mul_length (n : Nat) : (mulUnits 3 2 (numeral n)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral_succ, mulUnits]
    change ([_] ++ mulUnits 3 2 (numeral n)).length = _
    simp [ih]

theorem min_steps (n : Nat) :
    let a := exbToTrio (trioSource (double n))
    let b := exbToTrio (trioSource (single n))
    Steps (bmsAllL 2).Rel (n+2) a b ∧ ∀ m, Steps (bmsAllL 2).Rel m a b → n+2 ≤ m := by
  apply trio_prefix_min_steps ([2, 1, 0] :: bodyU (numeral (n+1)) 3 2)
  · rw [trioSource_image, trioSource_image]
    simp [double, single, omegaIndexMatrix, addUnits, numeral_succ]
  · simp [bodyU, peel_num, mul_length]

end TrioCost

/-- Even with both indices positive, no constant bounds the simulation cost. -/
theorem exbToTrio_steps_unbounded :
    ¬ ∃ K : Nat, ∀ a b : exbOT.State, TrioDom a → TrioDom b → exbOT.Rel b a →
      ∃ m ≤ K, Steps (bmsAllL 2).Rel m (exbToTrio a) (exbToTrio b) := by
  rintro ⟨K, hK⟩
  obtain ⟨m, hm, hs⟩ := hK _ _ (trioSource_dom (TrioCost.double K))
    (trioSource_dom (TrioCost.single K)) ⟨(by intro he; cases he), 0, (TrioCost.source_step K).symm⟩
  have := (TrioCost.min_steps K).2 m hs
  omega

/-- At a finite positive index the matrix is the pair generator with a zero row. -/
theorem trioSource_nat_image (α : exbE0.State) (n : Nat) (he : α.1 = numeral (n+1)) :
    exbToTrio (trioSource α) = (bmsAllL_homSucc 1).map
      ((bmsLHomAll 1).map (bmsOfPairHom.map (pairStd.gen (n+1)))) := by
  have hr : ∀ k : Nat, numeral k = TrioStd.repT nil k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [numeral_succ, ih]; rfl
  apply Subtype.ext
  change omegaIndexMatrix α.1 =
    zeroRow ((pairStd.gen (n+1)).1.map (fun x => [x.1, x.2]))
  rw [he, hr, omegaIndexMatrix, TrioStd.addUnits_ones 0 0 0 n, pairStd_gen]
  simp [zeroRow, _root_.PSS.diagSeq, List.range_eq_range', Function.comp_def]

theorem trioSource_nat_rank (α : exbE0.State) (n : Nat) (he : α.1 = numeral (n+1)) :
    Rewrite.rank (bmsAllL_wf 2) (exbToTrio (trioSource α)) =
      Rewrite.rank exbOT_wf (trioSource α) := by
  have hd : (pairStd.gen (n+1)).1 = _root_.PSS.runSeq 0 (n+1) 1 := by
    rw [pairStd_gen, _root_.PSS.diagSeq, _root_.PSS.runSeq]
    simp only [Nat.sub_zero, Nat.zero_add, ← List.range_eq_range']
    apply List.map_congr_left
    intro i hi
    rw [min_eq_left (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  rw [trioSource_nat_image α n he, Rewrite.rank_def, Rewrite.rank_def, rank_exbOT_eq_val]
  refine (rank_zeroRow_all 1 _).trans ((rank_bmsAllL_of_bmsL 1 _).trans
    ((rank_bmsL_of_pairL _).trans ?_))
  rw [rank_pairL_eq, ← val_pairOrdTerm (pairStd.gen (n+1)).2, hd,
    StepBound.pairOrdTerm_runSeq (Nat.succ_pos n) (by decide)]
  change val (psiOmega (numeral (n+1))) = val (psiOmega α.1)
  rw [he]

/-- Rank preservation up through the first limit index, with the unique
exception of zero (where the image is empty). -/
theorem trioSource_rank_iff_of_le_omega (α : exbE0.State) (hle : α.1 ≤ Term.tw) :
    Rewrite.rank (bmsAllL_wf 2) (exbToTrio (trioSource α)) =
      Rewrite.rank exbOT_wf (trioSource α) ↔ α.1 ≠ nil := by
  constructor
  · exact fun h he => trioSource_not_rank_zero α he h
  · intro hne
    rcases (Term.le_iff_lt_or_eq.mp hle).symm with he | hl
    · have hut : exbToTrio (trioSource α) = (bmsLHomAll 2).map ((bmsLStd 2).gen 1) := by
        apply Subtype.ext
        rw [trioSource_image, he]
        rfl
      rw [hut, Rewrite.rank_def, Rewrite.rank_def, rank_exbOT_eq_val, rank_bmsAllL_of_bmsL,
        Googology.Trans.DBMS.rank_bmsL_gen_three_one]
      change val psiOmegaOmega = val (psiOmega α.1)
      rw [he]
    · obtain ⟨n, he⟩ := eq_numeral_of_lt_tw α.2.1 hl
      cases n with
      | zero => exact absurd he hne
      | succ n => exact trioSource_nat_rank α n he

/-- All brackets, including zero, stay in the domain at a limit index. -/
theorem trioSource_limit_step_dom (α : exbE0.State) (hd : dom α.1 = Term.tw) (n : Nat) :
    TrioDom (exbOT.step (trioSource α) n) := by
  have hn := (lim_of_dom _ (allNil_of_state α) hd).1
  have hi := idx_lt_dom α.2.1 (Term.lt_trans α.2.2 te0_lt_tW) hn n
  refine ⟨fs α.1 (idx α.1 n), OTFS_thm _ _ α.2.1 hi (OT_idx _ _),
    Term.lt_trans (fs_lt hi) α.2.2, ?_⟩
  change fs (psiOmega α.1) (idx (psiOmega α.1) n) = _
  rw [idx_psiOmega hd, fs_psiOmega hd]

private theorem intermediate_successor (α : exbE0.State) (hd : dom α.1 = Term.tw)
    {b : exbOT.State} (hb : TrioDom b) (hr : exbOT.Rel b (trioSource α)) :
    ∃ γ : exbE0.State, dom γ.1 = t1 ∧ γ.1 < α.1 ∧
      TransGen exbOT.Rel b (trioSource γ) ∧ TransGen exbOT.Rel (trioSource γ) (trioSource α) := by
  obtain ⟨β, hot, hlt, he⟩ := hb
  have hl : b.1 < psiOmega α.1 := (exbOT_Rel_lt hr).2.2
  rw [he] at hl
  have hs := addT_t1_lt hd (psiOmega_lt_iff.mp hl)
  let γ : exbE0.State := ⟨addT β t1, OT_addT_t1 hot (allNil_of_state ⟨β, hot, hlt⟩),
    Term.lt_trans hs α.2.2⟩
  refine ⟨γ, dom_addT_one β, hs, (exbOT_transGen_iff _ _).mpr ?_,
    (exbOT_transGen_iff _ _).mpr (psiOmega_lt_iff.mpr hs)⟩
  rw [he]
  exact psiOmega_lt_iff.mpr (lt_addT_t1 β)

/-- Rank equality at a single index. -/
def TrioRankAt (α : exbE0.State) : Prop :=
  Rewrite.rank (bmsAllL_wf 2) (exbToTrio (trioSource α)) =
    Rewrite.rank exbOT_wf (trioSource α)

/-- At a limit, it suffices to know the ranks at smaller successors.
No hypothesis is needed at zero or any smaller limit. -/
theorem trioSource_rank_limit (α : exbE0.State) (hd : dom α.1 = Term.tw)
    (h : ∀ γ : exbE0.State, dom γ.1 = t1 → γ.1 < α.1 → TrioRankAt γ) : TrioRankAt α := by
  unfold TrioRankAt at *
  simp only [Rewrite.rank_def] at *
  refine le_antisymm ?_ ?_
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨c, hc⟩
    obtain ⟨b, hb, hr, hrb⟩ := trioSource_cofinal_limit α hd c hc
    obtain ⟨γ, hg, hl, hbg, hga⟩ := intermediate_successor α hd hb hr
    have htg := (exbToTrio_transGen_iff (trioSource_dom γ) hb).mpr hbg
    have hcg : TransGen (bmsAllL 2).Rel c (exbToTrio (trioSource γ)) := by
      rcases reflTransGen_iff_eq_or_transGen.mp hrb with he | ht
      · rwa [← he]
      · exact ht.trans htg
    have hlt := rank_lt_of_transGen hcg
    rw [h γ hg hl] at hlt
    exact Order.succ_le_of_lt (_root_.lt_trans hlt (rank_lt_of_transGen hga))
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le ?_
    rintro ⟨b, hr⟩
    have hb : TrioDom b := by
      obtain ⟨_, n, rfl⟩ := hr
      exact trioSource_limit_step_dom α hd n
    obtain ⟨γ, hg, hl, hbg, hga⟩ := intermediate_successor α hd hb hr
    have hlt := rank_lt_of_transGen hbg
    rw [← h γ hg hl] at hlt
    exact Order.succ_le_of_lt (_root_.lt_trans hlt (rank_lt_of_transGen
      ((exbToTrio_transGen_iff (trioSource_dom α) (trioSource_dom γ)).mpr hga)))

/-- The remaining positive-index rank problem reduces exactly to successors
strictly above ω. -/
theorem trioSource_rank_reduction :
    (∀ α : exbE0.State, α.1 ≠ nil → TrioRankAt α) ↔
    (∀ α : exbE0.State, Term.tw < α.1 → dom α.1 = t1 → TrioRankAt α) := by
  constructor
  · intro h α _ hd
    exact h α (by intro he; rw [he] at hd; cases hd)
  · intro h α hn
    have hs : ∀ γ : exbE0.State, dom γ.1 = t1 → TrioRankAt γ := by
      intro γ hd
      by_cases hw : Term.tw < γ.1
      · exact h γ hw hd
      · have hle : γ.1 ≤ Term.tw := Term.le_iff_lt_or_eq.mpr
          ((or_assoc.mpr (Term.lt_trichotomy _ _)).resolve_right hw)
        exact (trioSource_rank_iff_of_le_omega γ hle).mpr (by intro he; rw [he] at hd; cases hd)
    rcases dom_eq_one_or_tw _ α.2.1 (Term.lt_trans α.2.2 te0_lt_tW) hn with hd | hd
    · exact hs α hd
    · exact trioSource_rank_limit α hd (fun γ hg _ => hs γ hg)

#print axioms trioSource_rank_reduction
#print axioms trioSource_rank_iff_of_le_omega
#print axioms exbToTrio_steps_unbounded
#print axioms trioSource_succ_min_steps
#print axioms exbToTrioChecked
#print axioms exbToTrio_transGen_iff
#print axioms exbToTrio_rank_lt_iff
#print axioms trioSource_cofinal_iff

end Googology.Goals
