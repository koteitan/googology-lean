import Googology.Trans.PoR.InaccPsi.R2.Basic

/-!
# Carlson 2009 on minimal realizations and the core of the Lean `R₂^C`

[C09] T. J. Carlson, "Patterns of resemblance of order 2", APAL 158 (2009) 90–124.

`R₂^C` (`R2C`) is defined in `R2.Defs` literally from [C09] Def 5.3–5.4, so the two assumptions below
are statements about a defined object.  They are stated for the special case that is used
(a covered pattern that is a finite closed substructure of `R₂`), in the forms used below.  If the Lean `R₂^C` differed from Carlson's `R₂`, these axioms could be false; the audit of
`R2.Defs` found the definitions literal.

* `C09_thm14_10`: [C09] Theorem 14.10, parts 1–3.
* `C09_core_initial`: the initial segment assertion in the proof of [C09] Theorem 14.14.
  It uses the fair sequence construction, Lemma 14.9. The rest of Theorem 14.14
  follows below by fixing the finite parameter set with isominimal supports.

Conventions: a finite closed substructure of `R₂` is a pattern ([C09] Lemma 5.7 (2)) and is covered
(the identity is a covering, [C09] Def 5.2, Def 14.1); "`Q` is a covering of `P`" means that some
covering of `P` is onto `Q` ([C09] Def 5.2); `≤pw` is `PwLe` ([C09] §1); the core of `R₂` is
`Core R2C` ([C09] Def 2.6); "`κ ≤₁ ∞`" means `κ ≤₁ α` for all `α ≥ κ` ([C09] §1, end).
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal Order

/-- `κ ≤₁ ∞` in `R₂^C`: `κ ≤₁ α` for every `α ≥ κ` ([C09] §1: "we have written `κ ≤₁ ∞` to indicate
`κ ≤₁ α` for all `α ≥ κ`"). -/
def LeInfC (κ : Ordinal.{0}) : Prop := ∀ a, κ ≤ a → le1 κ a

/-- **[C09] Theorem 14.10**, parts 1–3: "If `P` is a covered pattern then there is a substructure
`P*` of `R₂` such that 1. `P*` is isomorphic to `P`. 2. `|P*| ≤pw |Q|` whenever `Q` is a closed
substructure of `R₂` which is a covering of `P*`. 3. `P*` is an isominimal substructure of `R₂`."
Stated for `P` the finite closed substructure of `R₂` with universe `A` (a pattern by [C09]
Lemma 5.7 (2), covered by the identity).  The case `0 ∉ A` (allowed by `Closed`) follows from the case
`0 ∈ A`: apply the theorem to `A ∪ {0}` and remove `0` from the copy; in `R₂` the relation `0 ≤ᵢ b`
holds only for `b = 0` (the clause of [C09] Def 5.3 with `Y = {0}` fails), and isomorphisms and
coverings send `0` to `0`, the only `x` with `x + x = x`. -/
axiom C09_thm14_10 {A : Finset Ordinal.{0}} (hA : Closed ↑A) :
    ∃ Ps : Finset Ordinal.{0}, (∃ g, Iso R2C ↑A ↑Ps g) ∧
      (∀ Q : Finset Ordinal.{0}, Closed ↑Q → (∃ h, Cov R2C R2C ↑Ps ↑Q h) → PwLe Ps Q) ∧
      Isominimal R2C Ps

/-- [C09], proof of Theorem 14.14, second paragraph. -/
axiom C09_core_initial : IsLowerSet (Core R2C)

theorem Iso.toCov {R : Str} {A B : Set Ordinal.{0}} {g : Ordinal.{0} → Ordinal.{0}}
    (hg : Iso R A B g) : Cov R R A B g :=
  ⟨hg.1, fun x hx y hy h => (hg.2.1 x hx y hy).1 h, fun x hx y hy h => (hg.2.2 x hx y hy).1 h⟩

theorem Iso.symm_exists {R : Str} {A B : Set Ordinal.{0}} {g : Ordinal.{0} → Ordinal.{0}}
    (hg : Iso R A B g) : ∃ g', Iso R B A g' := by
  classical
  have hinv : Set.InvOn (Function.invFunOn g A) g A B := hg.1.1.invOn_invFunOn
  have hbij : Set.BijOn (Function.invFunOn g A) B A := hg.1.1.symm hinv.symm
  set g' := Function.invFunOn g A
  have hgg : ∀ y ∈ B, g (g' y) = y := fun y hy => hinv.2 hy
  refine ⟨g', ⟨hbij, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← hg.1.2.1.lt_iff_lt (hbij.mapsTo hx) (hbij.mapsTo hy), hgg x hx, hgg y hy]
    exact hxy
  · intro x hx y hy z hz
    rw [hg.1.2.2 _ (hbij.mapsTo hx) _ (hbij.mapsTo hy) _ (hbij.mapsTo hz), hgg x hx, hgg y hy,
      hgg z hz]
  · intro x hx y hy
    rw [hg.2.1 _ (hbij.mapsTo hx) _ (hbij.mapsTo hy), hgg x hx, hgg y hy]
  · intro x hx y hy
    rw [hg.2.2 _ (hbij.mapsTo hx) _ (hbij.mapsTo hy), hgg x hx, hgg y hy]

/-- For a strictly increasing bijection `h` of `B` onto `Q`, the `i`-th element of `Q` is `h` of the
`i`-th element of `B`. -/
theorem orderEmbOfFin_map {B Q : Finset Ordinal.{0}} {h : Ordinal.{0} → Ordinal.{0}}
    (hb : Set.BijOn h ↑B ↑Q) (hm : StrictMonoOn h ↑B) (hc : B.card = Q.card) (i : Fin B.card) :
    Q.orderEmbOfFin rfl (Fin.cast hc i) = h (B.orderEmbOfFin rfl i) := by
  set F : Fin Q.card → Ordinal.{0} := fun j => h (B.orderEmbOfFin rfl (Fin.cast hc.symm j))
  have hF : F = Q.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun j => hb.mapsTo (Finset.orderEmbOfFin_mem B rfl _))
      ?_
    intro j k hjk
    exact hm (Finset.orderEmbOfFin_mem B rfl _) (Finset.orderEmbOfFin_mem B rfl _)
      ((B.orderEmbOfFin rfl).strictMono (show Fin.cast hc.symm j < Fin.cast hc.symm k from hjk))
  have := congrFun hF (Fin.cast hc i)
  have hi : Fin.cast hc.symm (Fin.cast hc i) = i := Fin.ext rfl
  rw [← this]
  show h (B.orderEmbOfFin rfl (Fin.cast hc.symm (Fin.cast hc i))) = _
  rw [hi]

/-- If `B ≤pw Q` and `h` is a strictly increasing bijection of `B` onto `Q`, then `b ≤ h(b)`. -/
theorem pwLe_le {B Q : Finset Ordinal.{0}} {h : Ordinal.{0} → Ordinal.{0}}
    (hb : Set.BijOn h ↑B ↑Q) (hm : StrictMonoOn h ↑B) (hpw : PwLe B Q) : ∀ b ∈ B, b ≤ h b := by
  obtain ⟨hc, hle⟩ := hpw
  intro b hbB
  have hr : b ∈ Set.range (B.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hbB
  obtain ⟨i, rfl⟩ := hr
  have := hle i
  rwa [orderEmbOfFin_map hb hm hc i] at this

/-- An isominimal set of `R₂^C` is pointwise below every closed covering of it ([C09] Thm 14.10 (2)
and Def 2.6). -/
theorem isominimal_least {B : Finset Ordinal.{0}} (hB : Isominimal R2C B) {Q : Finset Ordinal.{0}}
    (hQ : Closed ↑Q) (hcov : ∃ h, Cov R2C R2C ↑B ↑Q h) : PwLe B Q := by
  obtain ⟨Ps, ⟨g, hg⟩, hmin, hPs⟩ := C09_thm14_10 hB.1
  obtain ⟨g', hg'⟩ := hg.symm_exists
  have hPsB : Ps = B := hB.2 Ps hPs.1 ⟨g, hg⟩ (hmin B hB.1 ⟨g', hg'.toCov⟩)
  subst hPsB
  exact hmin Q hQ hcov

namespace CoreCut

abbrev W := Finset Ordinal.{0}

theorem upper {a : Ordinal.{0}} (ha : LeInfC a) : Core R2C ⊆ Set.Iio a := by
  rintro x ⟨B,hB,hx⟩
  let X := B.filter (· < a)
  let Y := B.filter (¬ · < a)
  have e : X ∪ Y = B := Finset.filter_union_filter_not_eq ..
  have hX : ∀ x ∈ X, x < a := fun _ h => (Finset.mem_filter.mp h).2
  let b := max a (succ (B.sup id))
  have hY : ∀ y ∈ Y, a ≤ y ∧ y < b := by
    intro y h
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp h
    exact ⟨le_of_not_gt hy',(lt_succ_of_le (Finset.le_sup (f := id) hy)).trans_le (le_max_right _ _)⟩
  obtain ⟨Z,hz,_,hc,g,hg⟩ := (le1_iff.mp (ha b (le_max_left _ _))).2 X Y hX hY (e ▸ hB.1)
  rw [e] at hg
  exact lt_of_le_of_lt (pwLe_le hg.1.1 hg.1.2.1 (isominimal_least hB hc ⟨g,hg⟩) x hx)
    (mem_union_lt hX hz _ (hg.1.1.mapsTo hx))

theorem support (X : W) (hx : (↑X : Set Ordinal.{0}) ⊆ Core R2C) :
    ∃ S : W, Closed ↑S ∧ ∀ x ∈ X, ∃ B : W, B ⊆ S ∧ Isominimal R2C B ∧ x ∈ B := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅,by simpa using closed_empty,by simp⟩
  | @insert x X _ ih =>
    obtain ⟨S,hS,hs⟩ := ih fun _ h => hx (Finset.mem_insert_of_mem h)
    obtain ⟨B,hB,hb⟩ := hx (show x ∈ insert x X by simp)
    refine ⟨B ∪ S, by rw [Finset.coe_union]; exact hB.1.union hS, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact ⟨B,Finset.subset_union_left,hB,hb⟩
    obtain ⟨A,ha,hA,hy⟩ := hs _ h
    exact ⟨A,ha.trans Finset.subset_union_right,hA,hy⟩

theorem relative {X A : W} (hx : (↑X : Set Ordinal.{0}) ⊆ Core R2C)
    (hxa : X ⊆ A) (hc : Closed ↑A) :
    ∃ g : Ordinal.{0} → Ordinal.{0}, Cov R2C R2C ↑A (g '' ↑A) g ∧ Closed (g '' ↑A) ∧
      (∀ x ∈ X, g x = x) ∧ ∀ y ∈ A, g y ∈ Core R2C ∧ g y ≤ y := by
  obtain ⟨S,hS,hs⟩ := support X hx
  have hu : Closed ↑(S ∪ A) := by rw [Finset.coe_union]; exact hS.union hc
  obtain ⟨P,⟨g,hg⟩,hp,hP⟩ := C09_thm14_10 hu
  obtain ⟨f,hf⟩ := hg.symm_exists
  have hpw := hp _ hu ⟨f,hf.toCov⟩
  have hle (y) (hy : y ∈ S ∪ A) : g y ≤ y := by
    have hc' : (S ∪ A).card = P.card := hpw.choose.symm
    obtain ⟨i,rfl⟩ : y ∈ Set.range ((S ∪ A).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hy
    rw [← orderEmbOfFin_map hg.1.1 hg.1.2.1 hc']
    simpa using hpw.choose_spec (Fin.cast hc' i)
  have hA : (↑A : Set Ordinal.{0}) ⊆ ↑(S ∪ A) := fun _ h => Finset.mem_union_right _ h
  refine ⟨g,hg.toCov.restrict hA,closed_image hg.1 hP.1 hA hc,fun x h => ?_,
    fun y u => ⟨⟨P,hP,hg.1.1.mapsTo (hA u)⟩, hle y (hA u)⟩⟩
  obtain ⟨B,hb,hB,hxB⟩ := hs x h
  have he : (↑B : Set Ordinal.{0}) ⊆ ↑(S ∪ A) := fun _ u => Finset.mem_union_left _ (hb u)
  have hQ : Closed ↑(B.image g) := by rw [Finset.coe_image]; exact closed_image hg.1 hP.1 he hB.1
  have hcov : Cov R2C R2C ↑B ↑(B.image g) g := by rw [Finset.coe_image]; exact hg.toCov.restrict he
  exact le_antisymm (hle x (hA (hxa h)))
    (pwLe_le hcov.1.1 hcov.1.2.1 (isominimal_least hB hQ ⟨g,hcov⟩) x hxB)

theorem least_hole {a : Ordinal.{0}} (he : Core R2C = Set.Iio a) : LeInfC a := by
  intro b hab
  refine le1_iff.mpr ⟨hab, fun X Y hx hy hc => ?_⟩
  have hX : (↑X : Set Ordinal.{0}) ⊆ Core R2C := by rw [he]; exact fun _ h => hx _ h
  obtain ⟨g,hg,hd,hfix,hbound⟩ := relative hX (Finset.subset_union_left (s₂ := Y)) hc
  have eq : (↑(X ∪ Y.image g) : Set Ordinal.{0}) = g '' ↑(X ∪ Y) := by
    rw [Finset.coe_union,Finset.coe_image,Finset.coe_union,Set.image_union,
        Set.EqOn.image_eq_self (show Set.EqOn g id ↑X from fun _ h => hfix _ h)]
  refine ⟨Y.image g,?_,?_,by rw [eq]; exact hd, g,by rw [eq]; exact hg⟩
  · intro z hz
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp hz
    exact show g y ∈ Set.Iio a from (he ▸ (hbound y (Finset.mem_union_right _ h)).1)
  · intro x u z hz
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp hz
    exact (hfix x u) ▸ hg.1.2.1 (Finset.mem_union_left _ u) (Finset.mem_union_right _ h)
      ((hx x u).trans_le (hy y h).1)

theorem characterize (hd : IsLowerSet (Core R2C)) :
    (∀ κ, IsLeast {k | LeInfC k} κ → Core R2C = Set.Iio κ) ∧
      ((¬ ∃ κ, LeInfC κ) → Core R2C = Set.univ) := by
  have aux (x : Ordinal.{0}) (hx : x ∉ Core R2C) : ∃ a, LeInfC a ∧ a ≤ x := by
    have hne : ((Core R2C)ᶜ).Nonempty := ⟨x,hx⟩
    let a := sInf (Core R2C)ᶜ
    refine ⟨a,least_hole ?_,csInf_le' hx⟩
    ext y
    exact ⟨fun hy => lt_of_not_ge (fun h => (csInf_mem hne) (hd h hy)),
      fun hy => Classical.byContradiction fun h => hy.not_ge (csInf_le' (show y ∈ (Core R2C)ᶜ from h))⟩
  constructor
  · intro k hk
    refine Set.Subset.antisymm (upper hk.1) fun x h => ?_
    by_contra hx
    obtain ⟨a,ha,hal⟩ := aux x hx
    exact (show x < k from h).not_ge ((hk.2 ha).trans hal)
  · intro hn
    refine Set.eq_univ_of_forall fun x => ?_
    by_contra hx
    obtain ⟨a,ha,_⟩ := aux x hx
    exact hn ⟨a,ha⟩

end CoreCut

/-- **[C09] Theorem 14.14**: "If there exists a `κ` such that `κ ≤₁ ∞` then the least such `κ` is the
core of `R₂`.  Otherwise, the core of `R₂` is ORD." -/
theorem C09_thm14_14 :
    (∀ κ, IsLeast {k | LeInfC k} κ → Core R2C = Set.Iio κ) ∧
      ((¬ ∃ κ, LeInfC κ) → Core R2C = Set.univ) :=
  CoreCut.characterize C09_core_initial

end Googology.Trans.PoR.InaccPsi.R2
