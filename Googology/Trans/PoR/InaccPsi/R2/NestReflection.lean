import Googology.Trans.PoR.InaccPsi.R2.FiniteReflection
import Googology.Trans.PoR.InaccPsi.R2.CitedC09
import Googology.Trans.PoR.InaccPsi.R2.NestDef

/-!
# Nests of arbitrary finite depth

The first test copies a separated diagram preserving the colour "below every
larger ordinal in the first relation". The second records a covering of an
arbitrary finite pattern. The witness and failed-bound clauses of reflection
give both directions needed for the cofinality test. Any two increasing
reflection points are therefore related by the second relation.
-/

namespace Googology.Trans.PoR.InaccPsi.R2

open Ordinal Order

namespace Reflection

def test (X : Word) (i : Bool × Code) (q : Ordinal.{0}) (Y : Word) : Prop :=
  Far q Y ∧ Closed ↑(X ∪ Y) ∧
    if i.1 then Separated X Y ∧ code R2C LeInfC (X ∪ Y) = i.2
    else ∃ (P : Str) (Z : Word), code P (fun _ => False) Z = i.2 ∧
      ∃ f, Cov P R2C ↑Z ↑(X ∪ Y) f

abbrev Good := Reflect test

theorem copy {a : Ordinal.{0}} (ha : Good a) {X Y : Word} (hx : Under X a)
    (hy : ∀ y ∈ Y, a ≤ y) (hc : Closed ↑(X ∪ Y)) :
    ∃ Z, Under Z a ∧ Separated X Z ∧ Closed ↑(X ∪ Z) ∧
      ∃ g, Cov R2C R2C ↑(X ∪ Y) ↑(X ∪ Z) g ∧ ∀ y ∈ Y, LeInfC y → LeInfC (g y) := by
  have h : test X (true,code R2C LeInfC (X ∪ Y)) 0 Y :=
    ⟨fun y h => ha.1.trans_le (hy y h),hc,by
      simp only [if_true]; exact ⟨fun x u y v => (hx x u).trans_le (hy y v),trivial⟩⟩
  obtain ⟨Z,hz,_,hc',he⟩ := (ha.2 X hx _).1 0 ha.1 ⟨Y,h⟩
  simp only [if_true] at he
  obtain ⟨g,hg,h1,h2,h3⟩ := decode he.2.symm
  exact ⟨Z,hz,he.1,hc',g,⟨hg,fun x u y v => (h1 x u y v).mp,
    fun x u y v => (h2 x u y v).mp⟩,fun y v => (h3 y (Finset.mem_union_right _ v)).mp⟩

theorem infinite {a : Ordinal.{0}} (ha : Good a) : LeInfC a := by
  intro b hab
  refine le1_iff.mpr ⟨hab, fun X Y hx hy hc => ?_⟩
  obtain ⟨Z,hz,hs,hc',g,hg,_⟩ := copy ha hx (fun y h => (hy y h).1) hc
  exact ⟨Z,hz,hs,hc',g,hg⟩

theorem relates {a b : Ordinal.{0}} (ha : Good a) (hb : Good b) (hab : a ≤ b) : le2 a b := by
  refine le2_iff.mpr ⟨hab,?_,?_⟩
  · intro X Y hx hy hc
    obtain ⟨Z,hz,hs,hc',g,hg,hi⟩ := copy ha hx (fun y h => (hy y h).1) hc
    refine ⟨Z,hz,hs,hc',g,hg,fun y h hyb => hi y h ?_ a
      (mem_union_lt hx hz _ (hg.1.1.1 (Finset.mem_union_right _ h))).le⟩
    intro c hyc
    rcases le_total c b with hcb|hbc
    · exact le1_of_le_of_le1 hyc hcb hyb
    · exact le1_trans hyb (infinite hb c hbc)
  · intro X hx Z P _ hp q hq
    let i := (false, code P (fun _ => False) Z)
    have h : ∀ r < a, ∃ Y, test X i r Y := by
      intro r hr
      obtain ⟨Y,hy,hc,hg⟩ := hp r hr
      refine ⟨Y,fun y h => (hy y h).1,hc,?_⟩
      simp only [i,Bool.false_eq_true,if_false]
      exact ⟨P,Z,rfl,hg⟩
    obtain ⟨Y,hy,hf,hc,he⟩ := (hb.2 X (fun x u => (hx x u).trans_le hab) i).1 q hq
      ((ha.2 X hx i).2 h q)
    simp only [i,Bool.false_eq_true,if_false] at he
    obtain ⟨P',Z',he,g,hg⟩ := he
    obtain ⟨f,hf',h1,h2,_⟩ := decode he.symm
    have hcov : Cov P P' ↑Z ↑Z' f :=
      ⟨hf',fun x u y v => (h1 x u y v).mp,fun x u y v => (h2 x u y v).mp⟩
    exact ⟨Y,fun y u => ⟨hf y u,hy y u⟩,hc,_,hcov.comp hg⟩

theorem nests (k : ℕ) : ∃ a b : ℕ → Ordinal.{0}, NestSeq k a b := by
  choose F hF using above test
  let s (i : ℕ) := F^[i+1] 0
  have hs (i : ℕ) : s i = F (F^[i] 0) := Function.iterate_succ_apply' _ _ _
  have hm : StrictMono s := strictMono_nat_of_lt_succ (fun i => by rw [hs (i+1)]; exact (hF _).1)
  have hg (i : ℕ) : Good (s i) := by rw [hs]; exact (hF _).2
  refine ⟨s,fun i => s (2*k-i),fun i hi => ⟨hm (by omega),hm (by omega)⟩,fun i hi => ?_⟩
  have h := hm (show i < 2*k-i by omega)
  exact ⟨h,relates (hg _) (hg _) h.le⟩

end Reflection

end Googology.Trans.PoR.InaccPsi.R2
