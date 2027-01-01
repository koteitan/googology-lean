import Googology.Trans.PoR.InaccPsi.R2.Basic

/-!
# Finite diagrams and reflection on ordinals

Record addition, two relations and one colour by truth tables in increasing order.
Equal codes give isomorphisms. For each fixed diagram the isominimal realizations
are an antichain of tuples of ordinals, hence finite by the product wqo theorem.

For a small family of tests, close an ordinal successively under finite witnesses
and the first failed bounds, then take the supremum of these countably many stages.
At this supremum each finite set of parameters already occurs at one stage.
This proves both clauses of Reflect without a reflection axiom.
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal Order

namespace Reflection

abbrev Shape (n : Nat) :=
  (Fin n → Fin n → Fin n → Prop) × (Fin n → Fin n → Prop) × (Fin n → Fin n → Prop) × (Fin n → Prop)

abbrev Code := Σ n : Nat, Shape n

def shape (R : Str) (U : Ordinal.{0} → Prop) {n : Nat} (e : Fin n → Ordinal.{0}) : Shape n :=
  (fun i j k => e i + e j = e k, fun i j => R.le1 (e i) (e j),
   fun i j => R.le2 (e i) (e j), fun i => U (e i))

noncomputable def code (R : Str) (U : Ordinal.{0} → Prop) (A : Finset Ordinal.{0}) : Code :=
  ⟨A.card,shape R U (A.orderEmbOfFin rfl)⟩

theorem transport {n : Nat} {A B : Finset Ordinal.{0}} {R T : Str}
    {U V : Ordinal.{0} → Prop} (e : Fin n ≃o A) (f : Fin n ≃o B)
    (he : shape R U (fun i => e i) = shape T V (fun i => f i)) :
    ∃ g, ArithIso ↑A ↑B g ∧
      (∀ x ∈ A, ∀ y ∈ A, (R.le1 x y ↔ T.le1 (g x) (g y))) ∧
      (∀ x ∈ A, ∀ y ∈ A, (R.le2 x y ↔ T.le2 (g x) (g y))) ∧
      (∀ x ∈ A, U x ↔ V (g x)) := by
  let g (x : Ordinal.{0}) := if hx : x ∈ A then (f (e.symm ⟨x,hx⟩)).val else 0
  have hg (i : Fin n) : g (e i) = f i := by simp [g]
  have onA (x : Ordinal.{0}) (hx : x ∈ A) : ∃ i, (e i).val = x :=
    ⟨e.symm ⟨x,hx⟩,by simp⟩
  have hm : StrictMonoOn g ↑A := by
    intro x hx y hy h
    obtain ⟨i,rfl⟩ := onA x hx
    obtain ⟨j,rfl⟩ := onA y hy
    rw [hg,hg]
    exact f.strictMono (e.lt_iff_lt.mp h)
  simp only [shape,Prod.mk.injEq] at he
  refine ⟨g,⟨⟨?_,hm.injOn,?_⟩,hm,?_⟩,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := onA x hx
    rw [hg]; exact (f i).2
  · intro y hy
    refine ⟨e (f.symm ⟨y,hy⟩), (e _).2, ?_⟩
    rw [hg, f.apply_symm_apply]
  · intro x hx y hy z hz
    obtain ⟨i,rfl⟩ := onA x hx
    obtain ⟨j,rfl⟩ := onA y hy
    obtain ⟨k,rfl⟩ := onA z hz
    rw [hg,hg,hg]
    exact Iff.of_eq (congrFun (congrFun (congrFun he.1 i) j) k)
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := onA x hx
    obtain ⟨j,rfl⟩ := onA y hy
    rw [hg,hg]
    exact Iff.of_eq (congrFun (congrFun he.2.1 i) j)
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := onA x hx
    obtain ⟨j,rfl⟩ := onA y hy
    rw [hg,hg]
    exact Iff.of_eq (congrFun (congrFun he.2.2.1 i) j)
  · intro x hx
    obtain ⟨i,rfl⟩ := onA x hx
    rw [hg]
    exact Iff.of_eq (congrFun he.2.2.2 i)

theorem decode {A B : Finset Ordinal.{0}} {R T : Str} {U V : Ordinal.{0} → Prop}
    (he : code R U A = code T V B) :
    ∃ g, ArithIso ↑A ↑B g ∧
      (∀ x ∈ A, ∀ y ∈ A, (R.le1 x y ↔ T.le1 (g x) (g y))) ∧
      (∀ x ∈ A, ∀ y ∈ A, (R.le2 x y ↔ T.le2 (g x) (g y))) ∧
      (∀ x ∈ A, U x ↔ V (g x)) := by
  have eq := congrArg Sigma.fst he
  change A.card = B.card at eq
  apply transport (A.orderIsoOfFin rfl) (B.orderIsoOfFin eq.symm)
  have aux (n : Nat) (h : B.card = n) :
      code T V B = ⟨n,shape T V (fun i => B.orderIsoOfFin h i)⟩ := by subst n; rfl
  rw [aux _ eq.symm] at he
  exact eq_of_heq (Sigma.mk.inj he).2

theorem pw_compare {A B : Finset Ordinal.{0}} {n : Nat}
    (ha : A.card = n) (hb : B.card = n)
    (he : (A.orderEmbOfFin ha : Fin n → Ordinal.{0}) ≤ B.orderEmbOfFin hb) : PwLe A B := by
  subst n
  refine ⟨hb.symm, fun i => ?_⟩
  have e : B.orderEmbOfFin rfl (Fin.cast hb.symm i) = B.orderEmbOfFin hb i := by
    rw [Finset.orderEmbOfFin_apply,Finset.orderEmbOfFin_apply]; rfl
  rw [e]
  exact he i

theorem finite_code (R : Str) (c : Code) :
    {A : Finset Ordinal.{0} | Isominimal R A ∧ code R (fun _ => False) A = c}.Finite := by
  let s := {A : Finset Ordinal.{0} | Isominimal R A ∧ code R (fun _ => False) A = c}
  have eq (A : s) : A.1.card = c.1 := congrArg Sigma.fst A.2.2
  let f : s → Fin c.1 → Ordinal.{0} := fun A => A.1.orderEmbOfFin (eq A)
  have h (A B : s) (he : f A ≤ f B) : A = B := by
    obtain ⟨g,hg,h1,h2,_⟩ := decode (B.2.2.trans A.2.2.symm)
    exact Subtype.ext (B.2.1.2 A.1 A.2.1.1 ⟨g,hg,h1,h2⟩ (pw_compare (eq A) (eq B) he))
  have hf : IsAntichain (· ≤ ·) (Set.range f) := by
    rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ hn he
    exact hn (congrArg f (h A B he))
  have hr := WellQuasiOrderedLE.finite_of_isAntichain hf
  letI : Finite (Set.range f) := hr.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective (Set.rangeFactorization f)
    (fun a b e => h a b (le_of_eq (congrArg Subtype.val e))))

theorem countable_core (R : Str) : (Core R).Countable := by
  have h : {B : Finset Ordinal.{0} | Isominimal R B}.Countable := by
    refine (Set.countable_iUnion (fun c => (finite_code R c).countable)).mono ?_
    exact fun B hb => Set.mem_iUnion.mpr ⟨_,hb,rfl⟩
  letI : Countable {B : Finset Ordinal.{0} // Isominimal R B} := h.to_subtype
  refine (Set.countable_iUnion
    (fun B : {B : Finset Ordinal.{0} // Isominimal R B} => B.1.countable_toSet)).mono ?_
  rintro x ⟨B,hB,hx⟩
  exact Set.mem_iUnion.mpr ⟨⟨B,hB⟩,hx⟩

theorem small_initial {a : Ordinal.{0}} (h : (Set.Iio a).Countable) : a < omega 1 := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    ← Order.lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph] at h
  exact h

abbrev Word := Finset Ordinal.{0}
def Under (X : Word) (a : Ordinal.{0}) : Prop := ∀ x ∈ X, x < a

theorem smallWords (a : Ordinal.{0}) : Small.{0} {X : Word // Under X a} := by
  letI : Small.{0} (Finset (Set.Iio a)) :=
    small_of_injective (Finset.map_injective (equivShrink.{0} (Set.Iio a)).toEmbedding)
  let f (X : {X : Word // Under X a}) : Finset (Set.Iio a) :=
    X.1.attach.image (fun x => ⟨x.1, X.2 x.1 x.2⟩)
  have e (X : {X : Word // Under X a}) : (f X).image Subtype.val = X.1 := by
    simp [f,Finset.image_image,Function.comp_def]
  exact small_of_injective (f := f) fun X Y h =>
    Subtype.ext (by rw [← e X, ← e Y, h])

variable {I : Type} (T : Word → I → Ordinal.{0} → Word → Prop)

def Reflect (a : Ordinal.{0}) : Prop :=
  0 < a ∧ ∀ X, Under X a → ∀ i,
    (∀ q < a, (∃ Y, T X i q Y) → ∃ Y, Under Y a ∧ T X i q Y) ∧
    ((∀ q < a, ∃ Y, T X i q Y) → ∀ q, ∃ Y, T X i q Y)

theorem word_bound (X : Word) : ∃ b : Ordinal.{0}, Under X b := by
  refine ⟨succ (X.sup id),fun x hx => lt_succ_of_le ?_⟩
  exact Finset.le_sup (f := id) hx

theorem bound_one (X : Word) (i : I) (q : Ordinal.{0}) :
    ∃ b, ((∃ Y, T X i q Y) → ∃ Y, Under Y b ∧ T X i q Y) ∧
      ((∀ r < b, ∃ Y, T X i r Y) → ∀ r, ∃ Y, T X i r Y) := by
  obtain ⟨b,hb⟩ : ∃ b, (∀ r < b, ∃ Y, T X i r Y) → ∀ r, ∃ Y, T X i r Y := by
    by_cases h : ∀ r, ∃ Y, T X i r Y
    · exact ⟨0, fun _ => h⟩
    · push Not at h
      obtain ⟨r,hr⟩ := h
      exact ⟨succ r, fun h => by obtain ⟨Y,hy⟩ := h r (lt_succ _); exact (hr Y hy).elim⟩
  by_cases h : ∃ Y, T X i q Y
  · obtain ⟨Y,hY⟩ := h
    obtain ⟨c,hc⟩ := word_bound Y
    exact ⟨max b c,fun _ => ⟨Y,fun y hy => (hc y hy).trans_le (le_max_right _ _),hY⟩,
      fun h => hb (fun r hr => h r (hr.trans_le (le_max_left _ _)))⟩
  · exact ⟨b,fun hh => (h hh).elim,hb⟩

theorem under_iSup {X : Word} {s : Nat → Ordinal.{0}} (hs : Monotone s)
    (hx : Under X (⨆ n, s n)) : ∃ n, Under X (s n) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0,by simp [Under]⟩
  | @insert a A _ ih =>
    obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp (hx a (by simp))
    obtain ⟨n,hn⟩ := ih fun x h => hx _ (Finset.mem_insert_of_mem h)
    refine ⟨max m n,fun x h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hm.trans_le (hs (le_max_left _ _))
    · exact (hn _ h).trans_le (hs (le_max_right _ _))

theorem above (o : Ordinal.{0}) : ∃ a, o < a ∧ Reflect T a := by
  choose b hb using bound_one T
  let F (a : Ordinal.{0}) :=
    max (succ a) (⨆ X : {X : Word // Under X a}, ⨆ i : I, ⨆ q : Set.Iio a, b X.1 i q)
  have bound (a : Ordinal.{0}) (X : Word) (hx : Under X a) (i : I) (q : Ordinal.{0}) (hq : q < a) :
      b X i q ≤ F a := by
    letI := smallWords a
    refine le_trans ?_ (le_max_right _ _)
    exact le_trans (Ordinal.le_iSup (fun q : Set.Iio a => b X i q) ⟨q,hq⟩)
      (le_trans (Ordinal.le_iSup (fun i : I => ⨆ q : Set.Iio a, b X i q) i)
        (Ordinal.le_iSup (fun Y : {Y : Word // Under Y a} => ⨆ i : I, ⨆ q : Set.Iio a, b Y.1 i q)
          ⟨X,hx⟩))
  let s (n : Nat) := F^[n] o
  have step (n : Nat) : s (n+1) = F (s n) := Function.iterate_succ_apply' _ _ _
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [step]
    exact (lt_succ _).trans_le (le_max_left _ _)
  let a := ⨆ n, s n
  have ho : o < a := lt_of_lt_of_le (hs (Nat.zero_lt_succ 0)) (Ordinal.le_iSup s 1)
  have ha : 0 < a := zero_le.trans_lt ho
  refine ⟨a,ho,ha,fun X hx i => ?_⟩
  have aux (q : Ordinal.{0}) (hq : q < a) : b X i q ≤ a := by
    obtain ⟨n,hn⟩ := under_iSup hs.monotone (X := insert q X) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hq
      · exact hx _ h)
    refine (bound (s n) X (fun x h => hn _ (Finset.mem_insert_of_mem h)) i q
      (hn q (by simp))).trans ?_
    rw [← step]
    exact Ordinal.le_iSup s _
  constructor
  · intro q hq h
    obtain ⟨Y,hy,he⟩ := (hb X i q).1 h
    exact ⟨Y,fun y h => (hy y h).trans_le (aux q hq),he⟩
  · intro h
    exact (hb X i 0).2 fun r hr => h r (hr.trans_le (aux 0 ha))

def Far (q : Ordinal.{0}) (Y : Word) := ∀ y ∈ Y, q < y
def Separated (X Y : Word) := ∀ x ∈ X, ∀ y ∈ Y, x < y

end Reflection

end Googology.Trans.PoR.InaccPsi.R2
