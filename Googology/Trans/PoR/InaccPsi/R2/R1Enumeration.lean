import Googology.Trans.PoR.InaccPsi.R2.FiniteReflection
import Googology.Trans.PoR.InaccPsi.R2.Cited

/-!
# Enumeration of the unbounded R₁⁺ points

Use the characterization in [W07b] Corollary 5.10 as the definition of
the sequence. Reflection gives unboundedness. The finite copy criterion
at a supremum follows by fixing the finitely many parameters at one stage.
The connection with Wilken's notation systems at countable bases still uses
T_inter_Om1 and T_inter_Om1_one.
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal Order

namespace Reflection

def test1 (X : Word) (i : Code) (_ : Ordinal.{0}) (Y : Word) : Prop :=
  Separated X Y ∧ code ⟨le1R,fun _ _ => False⟩ (fun _ => False) (X ∪ Y) = i

theorem first {a : Ordinal.{0}} (ha : Reflect test1 a) : LtInf1 a := by
  intro b hab
  refine (le1R_iff _ _).mpr ⟨hab,fun A _ => ?_⟩
  let X := A.filter (· < a)
  let Y := A.filter (¬ · < a)
  have hxy : X ∪ Y = A := Finset.filter_union_filter_not_eq ..
  have hx : Under X a := fun x h => (Finset.mem_filter.mp h).2
  have hs : Separated X Y := fun x h y u =>
    (hx x h).trans_le (le_of_not_gt (Finset.mem_filter.mp u).2)
  obtain ⟨Z,hz,hs',he⟩ := (ha.2 X hx _).1 0 ha.1
    ⟨Y,show test1 X (code ⟨le1R,fun _ _ => False⟩ (fun _ => False) (X ∪ Y)) 0 Y from ⟨hs,rfl⟩⟩
  obtain ⟨g,hg,h1,_,_⟩ := decode he.symm
  have fix : ∀ x ∈ X, g x = x := by
    apply fix_initial (S := ↑X) hg.1 hg.2.1
    · exact fun _ h => Finset.mem_union_left _ h
    · exact fun _ h => Finset.mem_union_left _ h
    · exact fun y h hn x u => hs x u y ((Finset.mem_union.mp h).resolve_left hn)
    · exact fun y h hn x u => hs' x u y ((Finset.mem_union.mp h).resolve_left hn)
  rw [hxy] at hg h1
  exact ⟨g,fun _ h => mem_union_lt hx hz _ (hg.1.1 h),
    fun x h h' => fix x (Finset.mem_filter.mpr ⟨h,h'⟩),hg.2.1,hg.2.2,h1⟩

theorem unbounded : ¬BddAbove {a | LtInf1 a} := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ha,h⟩ := above test1 b
  exact ha.not_ge (hb (show a ∈ {x | LtInf1 x} from first h))

theorem closed1 (s : Set Ordinal.{0}) (hs : s ⊆ {a | LtInf1 a}) (hne : s.Nonempty)
    (hb : BddAbove s) : LtInf1 (sSup s) := by
  intro b hab
  refine (le1R_iff _ _).mpr ⟨hab,fun A hA => ?_⟩
  have hi (X : Word) : ∃ a ∈ s, ∀ x ∈ X, x < sSup s → x < a := by
    induction X using Finset.induction_on with
    | empty => exact ⟨_,hne.choose_spec,by simp⟩
    | @insert x X _ ih =>
      obtain ⟨a,ha,h⟩ := ih
      by_cases hx : x < sSup s
      · obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hx
        refine ⟨max a y,max_rec (p := fun z => z ∈ s) (fun _ => ha) (fun _ => hy),fun z hz hz' => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | u
        · exact hxy.trans_le (le_max_right _ _)
        · exact (h z u hz').trans_le (le_max_left _ _)
      · refine ⟨a,ha,fun z hz hz' => ?_⟩
        exact h _ ((Finset.mem_insert.mp hz).resolve_left (fun e => hx (e ▸ hz'))) hz'
  obtain ⟨a,ha,h⟩ := hi A
  have hl := le_csSup hb ha
  have ha' : LtInf1 a := hs ha
  obtain ⟨f,hf,hfix,hm,hadd,hr⟩ := ((le1R_iff _ _).mp (ha' b (hl.trans hab))).2 A hA
  exact ⟨f,fun x u => (hf x u).trans_le hl,fun x u v => hfix x u (h x u v),hm,hadd,hr⟩

open scoped Ordinal Cardinal

theorem eps_countable : (ε₀ : Ordinal.{0}) < Om1 := by
  let f (n : ℕ) := (fun a : Ordinal.{0} => ω ^ a)^[n] 0
  have hf (n : ℕ) : (f n).card ≤ ℵ₀ := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [show f (n+1) = ω ^ f n from Function.iterate_succ_apply' _ _ _]
      exact (Ordinal.card_opow_le _ _).trans (by simp [ih])
  have hb (n : ℕ) : f n < omega 1 := by
    rw [← Cardinal.ord_aleph,Cardinal.lt_ord,← Cardinal.succ_aleph0,Order.lt_succ_iff]
    exact hf n
  apply lt_of_le_of_lt _ (Ordinal.iSup_lt_omega_one hb)
  by_contra! hn
  obtain ⟨n,hu⟩ := lt_epsilon_zero.mp hn
  exact hu.not_ge (Ordinal.le_iSup f n)

end Reflection

/-- Increasing enumeration of all a with a ≤₁ b for every b ≥ a in R₁⁺. -/
noncomputable def tauW := enumOrd {a | LtInf1 a}

theorem tauW_normal : Order.IsNormal tauW := isNormal_enumOrd Reflection.closed1 Reflection.unbounded

theorem ltInf1_iff_tauW (a : Ordinal.{0}) : LtInf1 a ↔ ∃ ρ, a = tauW ρ := by
  change a ∈ {x | LtInf1 x} ↔ _
  rw [← range_enumOrd Reflection.unbounded]
  exact ⟨fun ⟨i,h⟩ => ⟨i,h.symm⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩⟩

end Googology.Trans.PoR.InaccPsi.R2
