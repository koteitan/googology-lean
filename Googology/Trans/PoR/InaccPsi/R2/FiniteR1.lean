import Googology.Trans.PoR.InaccPsi.R2.Arith

/-!
# Carlson's R₁⁺ via finite partial isomorphisms

Use the finite-set condition stated in R2.CitedR1 ([G20], Prop. 21.6).
The graph of addition determines zero by x + x = x. The copy fixes every
point of the finite sample below the smaller ordinal. The recursive test
on pairs only reads columns with strictly smaller right endpoint.

The one-sample form splits into the fixed part and its complement in
le1R_copy. Composition of copies gives transitivity. An upper bound for
each finite sample gives continuity at limits. A proper left endpoint
is a limit of additive principal ordinals by copying a two-point sample.
-/

namespace Googology.Trans.PoR.InaccPsi.R2
open Ordinal

def FiniteCopy (R : Ordinal.{0} → Ordinal.{0} → Prop) (a b : Ordinal.{0}) : Prop :=
  a ≤ b ∧ ∀ X : Finset Ordinal.{0}, (∀ x ∈ X, x < b) →
    ∃ f : Ordinal.{0} → Ordinal.{0}, (∀ x ∈ X, f x < a) ∧
      (∀ x ∈ X, x < a → f x = x) ∧ StrictMonoOn f ↑X ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, (x + y = z ↔ f x + f y = f z)) ∧
      (∀ x ∈ X, ∀ y ∈ X, (R x y ↔ R (f x) (f y)))

noncomputable def r1Col : Ordinal.{0} → Ordinal.{0} → Prop :=
  (wellFounded_lt (α := Ordinal.{0})).fix fun b ih a =>
    FiniteCopy (fun x y => ∃ h : y < b, ih y h x) a b

def le1R (a b : Ordinal.{0}) : Prop := r1Col b a

theorem le1R_iff (a b : Ordinal.{0}) : le1R a b ↔ FiniteCopy le1R a b := by
  change r1Col b a ↔ _
  unfold r1Col
  rw [WellFounded.fix_eq]
  change FiniteCopy (fun x y => ∃ _ : y < b, le1R x y) a b ↔ FiniteCopy le1R a b
  have e (x y : Ordinal.{0}) (hy : y < b) : (∃ _ : y < b, le1R x y) ↔ le1R x y :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨hy,h⟩⟩
  constructor <;> rintro ⟨hle,h⟩ <;> refine ⟨hle,fun X hx => ?_⟩ <;>
    obtain ⟨f, hlt, hfix, hm, hadd, hrel⟩ := h X hx <;>
    refine ⟨f,hlt,hfix,hm,hadd,fun x h1 y h2 => ?_⟩
  · exact (e x y (hx y h2)).symm.trans
      ((hrel x h1 y h2).trans (e _ _ ((hlt y h2).trans_le hle)))
  · exact (e x y (hx y h2)).trans
      ((hrel x h1 y h2).trans (e _ _ ((hlt y h2).trans_le hle)).symm)

attribute [irreducible] le1R

theorem le1R_le {a b : Ordinal.{0}} (h : le1R a b) : a ≤ b := ((le1R_iff _ _).mp h).1

theorem le1R_refl (a : Ordinal.{0}) : le1R a a :=
  (le1R_iff _ _).mpr ⟨le_rfl, fun _ h => ⟨id,h,fun _ _ _ => rfl,strictMono_id.strictMonoOn _,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩⟩

theorem le1R_of_le {a b c : Ordinal.{0}} (h1 : a ≤ b) (h2 : b ≤ c) (h : le1R a c) : le1R a b :=
  (le1R_iff _ _).mpr ⟨h1, fun X hx => ((le1R_iff _ _).mp h).2 X
    (fun x h => (hx x h).trans_le h2)⟩

theorem le1R_trans {a b c : Ordinal.{0}} (hab : le1R a b) (hbc : le1R b c) : le1R a c := by
  have le := le1R_le hab
  refine (le1R_iff _ _).mpr ⟨le.trans (le1R_le hbc), fun X hX => ?_⟩
  obtain ⟨g,hg,gfix,gmono,gadd,grel⟩ := ((le1R_iff _ _).mp hbc).2 X hX
  have hgX : ∀ y ∈ X.image g, y < b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hg _ hx
  obtain ⟨f,hf,ffix,fmono,fadd,frel⟩ := ((le1R_iff _ _).mp hab).2 _ hgX
  have h (x : Ordinal.{0}) (hx : x ∈ X) : g x ∈ X.image g := Finset.mem_image_of_mem g hx
  refine ⟨fun x => f (g x),fun x hx => hf _ (h _ hx),?_,?_,?_,?_⟩
  · intro x hx hl
    have e := gfix x hx (hl.trans_le le)
    exact (ffix _ (h x hx) (e.symm ▸ hl)).trans e
  · exact fun x hx y hy hxy => fmono (h x hx) (h y hy) (gmono hx hy hxy)
  · exact fun x hx y hy z hz => (gadd x hx y hy z hz).trans
      (fadd _ (h x hx) _ (h y hy) _ (h z hz))
  · exact fun x hx y hy => (grel x hx y hy).trans (frel _ (h x hx) _ (h y hy))

theorem le1R_limit {a l : Ordinal.{0}} (hl : Order.IsSuccLimit l) (hal : a < l)
    (h : ∀ b, a ≤ b → b < l → le1R a b) : le1R a l := by
  refine (le1R_iff _ _).mpr ⟨hal.le, fun X hx => ?_⟩
  obtain ⟨y,hy,hmax⟩ := (insert a X).exists_max_image id (by simp)
  have hay : a ≤ y := hmax a (by simp)
  have hyl : y < l := by
    rcases Finset.mem_insert.mp hy with rfl | e
    · exact hal
    · exact hx _ e
  exact ((le1R_iff a _).mp (h (Order.succ y) (hay.trans (Order.le_succ _))
    (hl.succ_lt hyl))).2 X fun z hz => Order.lt_succ_of_le (hmax _ (Finset.mem_insert_of_mem hz))

theorem le1R_copy {a b : Ordinal.{0}} (h : le1R a b) (X Y : Finset Ordinal.{0})
    (hX : ∀ x ∈ X, x < a) (hY : ∀ y ∈ Y, a ≤ y ∧ y < b) :
    ∃ Yt : Finset Ordinal.{0}, (∀ y ∈ Yt, y < a) ∧ ∃ φ : Ordinal.{0} → Ordinal.{0},
      Set.BijOn φ ↑(X ∪ Y) ↑(X ∪ Yt) ∧ (∀ x ∈ X, φ x = x) ∧ StrictMonoOn φ ↑(X ∪ Y) ∧
      (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, ∀ z ∈ X ∪ Y, (x + y = z ↔ φ x + φ y = φ z)) ∧
      (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, (le1R x y ↔ le1R (φ x) (φ y))) := by
  have hZ : ∀ z ∈ X ∪ Y, z < b := by
    intro z hz
    rcases Finset.mem_union.mp hz with e | e
    · exact (hX z e).trans_le (le1R_le h)
    · exact (hY z e).2
  obtain ⟨f,hf,hfix,hm,ha,hr⟩ := ((le1R_iff a b).mp h).2 (X ∪ Y) hZ
  have e (x : Ordinal.{0}) (hx : x ∈ X) := hfix x (Finset.mem_union_left Y hx) (hX x hx)
  refine ⟨Y.image f, ?_, f, ?_, e, hm, ha, hr⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hf _ (Finset.mem_union_right X hy)
  · have he : f '' (X : Set Ordinal.{0}) = X := Set.EqOn.image_eq_self e
    simpa only [Finset.coe_union, Set.image_union, he, Finset.coe_image] using hm.injOn.bijOn_image

theorem le1R_indec {a b : Ordinal.{0}} (h : le1R a b) (hab : a < b) : Indec a := by
  rintro (rfl | ⟨u,v,hu,hv,he⟩)
  · obtain ⟨f,hf,_⟩ := ((le1R_iff _ _).mp h).2 {0} (by simp [hab])
    exact (not_lt_of_ge bot_le) (hf 0 (by simp))
  · have hu' := hu.trans hab
    have hv' := hv.trans hab
    obtain ⟨f,hf,hfix,_,hadd,_⟩ := ((le1R_iff _ _).mp h).2 {u,v,a} (by simp [hab,hu',hv'])
    have e := (hadd u (by simp) v (by simp) a (by simp)).mp he
    rw [hfix u (by simp) hu, hfix v (by simp) hv, he] at e
    exact (hf a (by simp)).ne e.symm

theorem le1R_lim_P {a b : Ordinal.{0}} (h : le1R a b) (hab : a < b) :
    0 < a ∧ ∀ c < a, ∃ p, c < p ∧ p < a ∧ Indec p := by
  have hi := le1R_indec h hab
  refine ⟨hi.pos,fun c hc => ?_⟩
  obtain ⟨f,hf,hfix,hm,hadd,_⟩ := ((le1R_iff _ _).mp h).2 {c,a} (by simp [hc.trans hab,hab])
  have hca := hm (show c ∈ ({c,a} : Finset Ordinal.{0}) by simp) (by simp) hc
  have hfa := hf a (by simp)
  have e := (hadd c (by simp) a (by simp) a (by simp)).mp (hi.add_eq hc)
  rw [hfix c (by simp) hc] at e hca
  refine ⟨ω ^ log ω (f a), ?_, lt_of_le_of_lt
      (opow_log_le_self ω (pos_of_gt hca).ne') hfa, indec_opow _⟩
  by_contra! he
  have hle := le_trans (mul_le_mul_left he ω) (add_eq_right_iff_mul_omega0_le.mp e)
  have hlt := lt_opow_succ_log_self one_lt_omega0 (f a)
  rw [opow_succ] at hlt
  exact hlt.not_ge hle

#print axioms le1R_of_le
#print axioms le1R_le
#print axioms le1R_trans
#print axioms le1R_refl
#print axioms le1R_limit
#print axioms le1R_copy
#print axioms le1R_lim_P
end Googology.Trans.PoR.InaccPsi.R2
