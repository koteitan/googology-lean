import Googology.Notation.Y.WellFounded
import Googology.Trans.DBMS.BMS.MatrixOrders

/-!
# Order type evaluation for the Y sequence

On the sequences reachable from seeds, a strict dictionary comparison
is equivalent to a nonempty expansion path. Interpret each sequence by
the order type of its predecessors. The expansion rank is then determined
by this independent order.
-/
namespace Googology
open Ordinal Relation Trans.PSS

namespace SequenceOrders

/-- Properties needed to convert the given order into an ordinal evaluation. -/
structure Ordered (R : Rewrite) (lt : R.State → R.State → Prop) : Prop where
  wf : R.WF
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  iff_path : ∀ x y, lt x y ↔ TransGen R.Rel x y

variable {R : Rewrite} {lt : R.State → R.State → Prop} (d : Ordered R lt)
include d

theorem ranked (x y : R.State) :
    lt x y ↔ Rewrite.rank d.wf x < Rewrite.rank d.wf y := by
  letI : IsWellFounded R.State R.Rel := ⟨d.wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  have down : ∀ a b, lt a b → IsWellFounded.rank R.Rel a < IsWellFounded.rank R.Rel b :=
    fun a b h => rank_lt_of_transGen ((d.iff_path a b).mp h)
  refine ⟨down _ _, fun h => ?_⟩
  rcases d.tri x y with e | e | e
  · exact e
  · subst y; exact False.elim (lt_irrefl _ h)
  · exact False.elim (lt_asymm h (down _ _ e))

theorem inj : Function.Injective (Rewrite.rank d.wf) :=
  injective_of_iff _ _ d.tri (ranked d)

theorem wo : IsWellOrder R.State lt := isWellOrder_of_iff _ _ (inj d) (ranked d)

omit d in
theorem rank_initial (h : R.WF) (a : R.State) (β : Ordinal.{0}) (hβ : β < Rewrite.rank h a) :
    ∃ b, Rewrite.rank h b = β := by
  letI : IsWellFounded R.State R.Rel := ⟨h⟩
  induction a using WellFounded.induction h with
  | h a ih =>
    rw [Rewrite.rank_def, IsWellFounded.rank_eq] at hβ
    obtain ⟨⟨b, hb⟩, he⟩ := Ordinal.lt_iSup_iff.mp hβ
    have hle : β ≤ Rewrite.rank h b := Order.lt_succ_iff.mp he
    rcases lt_or_eq_of_le hle with hl | he
    · exact ih b hb hl
    · exact ⟨b, he.symm⟩

noncomputable def index (a : R.State) : Ordinal.{0} := @Ordinal.typein R.State lt (wo d) a

theorem index_eq (a : R.State) : index d a = Rewrite.rank d.wf a := by
  letI := wo d
  exact typein_eq_of_iff _ _ (inj d) (ranked d) (rank_initial d.wf) a

theorem index_range : Set.range (index d) = Set.Iio (@Ordinal.type R.State lt (wo d)) := by
  letI := wo d
  ext β
  exact Ordinal.mem_range_typein_iff lt

end SequenceOrders

namespace Notation.Y
open OneY.Numeric SequenceOrders

def generated (a : ySys.State) : GeneratedExpr :=
  ⟨⟨a.1, a.2.legal⟩, (yStd_iff_generated _ a.2.legal).mp a.2⟩

theorem expr_map_step (a : ySys.State) (n : ℕ) :
    (generated (ySys.step a n)).1 = OneY.Numeric.expand (generated a).1 n :=
  toExpr_step (stdSim.map a) n

theorem lift_path {x y : ZeroY.Expr} (p : StrictDescent x y) (a : ySys.State)
    (h : (generated a).1 = y) : ∃ b, (generated b).1 = x ∧ TransGen ySys.Rel b a := by
  induction p generalizing a with
  | single e =>
    rw [← h] at e
    obtain ⟨hne, n, he⟩ := step_iff_nonempty.mp e
    exact ⟨_, (expr_map_step a n).trans he, .single ⟨hne, n, rfl⟩⟩
  | tail _ e ih =>
    rw [← h] at e
    obtain ⟨hne, n, he⟩ := step_iff_nonempty.mp e
    obtain ⟨b, hb, p⟩ := ih _ ((expr_map_step a n).trans he)
    exact ⟨b, hb, .tail p ⟨hne, n, rfl⟩⟩

theorem to_step {a b : ySys.State} (e : ySys.Rel a b) :
    Step (generated a).1 (generated b).1 := by
  obtain ⟨hne, k, rfl⟩ := e
  apply step_iff_nonempty.mpr
  exact ⟨hne, k, (expr_map_step b k).symm⟩

theorem y_lt_iff (a b : ySys.State) : YStdLt a b ↔ TransGen ySys.Rel a b := by
  have eq := generated_exprLt_iff Por.expansion_wellFounded (generated a) (generated b)
  refine ⟨fun h => ?_, fun p => eq.mpr ?_⟩
  · obtain ⟨c, hc, hp⟩ := lift_path (eq.mp h) b rfl
    have ec : c = a := Subtype.ext (congrArg ZeroY.Expr.values hc)
    exact ec ▸ hp
  · change StrictDescent (generated a).1 (generated b).1
    clear eq
    induction p with
    | single h => exact .single (to_step h)
    | tail _ h ih => exact .tail ih (to_step h)

theorem y_ordered : Ordered ySys YStdLt where
  wf := ySys_wf
  tri x y := by
    rcases yStd_strictWellOrder.trichotomy x y with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)
  iff_path := y_lt_iff

theorem seed_lt (n : ℕ) : YStdLt (yStd.gen n) (yStd.gen (n+1)) :=
  .tail 1 (.head (by omega : n+1 < n+1+1))

theorem seed_above (a : ySys.State) : ∃ n, YStdLt a (yStd.gen n) := by
  obtain ⟨s, hs⟩ := a
  induction hs with
  | init n => exact ⟨n+1, seed_lt n⟩
  | @step s k hs ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases he : s = []
    · subst s
      change ∃ n, ZeroY.SeqLt (expand [] k) [1, n+1]
      rw [expand_nil]
      exact ⟨0, .nil _ _⟩
    · exact ⟨n, ZeroY.SeqLt.trans ((y_lt_iff _ _).mpr
        (.single (show ySys.Rel (ySys.step ⟨s, hs⟩ k) ⟨s, hs⟩ from ⟨he, k, rfl⟩))) hn⟩

noncomputable def yValue : ySys.State → Ordinal.{0} := index y_ordered

noncomputable def yBound : Ordinal.{0} := ⨆ n : ℕ, yValue (yStd.gen n)

theorem y_rank (a : ySys.State) : yValue a = Rewrite.rank ySys_wf a :=
  index_eq y_ordered a

theorem y_order (a b : ySys.State) : YStdLt a b ↔ yValue a < yValue b := by
  rw [y_rank, y_rank]
  exact ranked y_ordered a b

theorem y_injective : Function.Injective yValue := by
  intro a b e
  rw [y_rank, y_rank] at e
  exact inj y_ordered e

theorem y_range : Set.range yValue = Set.Iio yBound := by
  ext β
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := seed_above a
    exact lt_of_lt_of_le ((y_order _ _).mp hn)
      (Ordinal.le_iSup (fun k => yValue (yStd.gen k)) n)
  · intro h
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (show β < yBound from h)
    change β < yValue (yStd.gen n) at hn
    rw [y_rank] at hn
    obtain ⟨a, ha⟩ := rank_initial ySys_wf _ β hn
    exact ⟨a, (y_rank a).trans ha⟩

def yOrd := Trans.MatrixOrders.ordRecord (fun _ : Unit => ySys) (fun _ => yStd)
  (fun _ _ => trivial) (fun _ => yValue) (fun _ => yBound) (fun _ => YStdLt)
  (fun _ => ySys_wf) (fun _ => y_rank) (fun _ => y_injective) (fun _ => y_range)
  (fun _ => y_order) "Y sequence" "Y 数列"

end Notation.Y
end Googology
