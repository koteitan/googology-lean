import Googology.Notation.SSOSS.System

/-!
# The order and exact range of SSOSS below (0,0,2)

One copy at a limit replaces the last 1 by 0. Erasing the 0 then
reaches the immediate prefix. Thus each expansion with more copies
reaches every expansion with fewer copies. The same holds for generators.
Induction on the source shows that reachability compares any two standard
forms. Both dictionary order and ordinal value decrease along every step.
-/

namespace Googology.Notation.SSOSS

open Relation
namespace OrderProof

abbrev Path := ReflTransGen (fun a b : List ℕ => Below002.Rel b a)

theorem at_limit {a : List ℕ} (ha : Standard a) (hp : 0 < Seq.entry a a.length) :
    BinaryLimit a := by
  refine ⟨standard_binary ha, ?_, ?_⟩
  · obtain ⟨u, p, _, rfl⟩ := standard_block ha hp
    exact ⟨_, rfl⟩
  · have := binary_entry a (standard_binary ha) a.length
    omega

theorem copies_eq {a : List ℕ} (ha : Standard a) (hp : 0 < Seq.entry a a.length)
    (k : ℕ) : Seq.fs a (k + 1) =
      a.dropLast ++ (0 :: (List.replicate k (Seq.bad a)).flatten) := by
  have hb := at_limit ha hp
  have hn : a ≠ [] := by rintro rfl; simp [Seq.entry] at hp
  have ht : a.take (Seq.cut a) = a.dropLast.take (Seq.cut a) := by
    have hl := Seq.cut_lt_length_binary a hb
    rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
  have he : a.isEmpty = false := by simpa using hn
  rw [Seq.fs, he, if_neg (by decide : ¬false = true), if_neg (by omega),
    List.replicate_succ, List.flatten_cons]
  unfold Seq.good
  rw [ht]
  have hbad : Seq.bad a = a.dropLast.drop (Seq.cut a) ++ [0] := by
    simp [Seq.bad, hb.last]
  rw [hbad, ← List.append_assoc, ← List.append_assoc, List.take_append_drop]
  simp

theorem drop {a : List ℕ} (ha : Standard a) : Path a a.dropLast := by
  by_cases hn : a = []
  · subst a; exact .refl
  by_cases hp : 0 < Seq.entry a a.length
  · have hs : Below002.Rel (Seq.fs a 1) a := .inr ⟨hp, 1, le_rfl, rfl⟩
    rw [copies_eq ha hp 0] at hs
    refine .head hs (.single (.inl ⟨by simp, entry_append_zero _, ?_⟩))
    simp
  · exact .single (.inl ⟨hn, by omega, rfl⟩)

theorem path_std {u v : List ℕ} (p : Path u v) (hu : Standard u) : Standard v := by
  induction p with
  | refl => exact hu
  | tail _ e ih => exact Below002.closure ih e

theorem reach_prefix (a s : List ℕ) (ha : Standard (a ++ s)) : Path (a ++ s) a := by
  induction s using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton s c ih =>
    rw [← List.append_assoc] at ha ⊢
    have h := drop ha
    rw [List.dropLast_concat] at h
    refine h.trans (ih ?_)
    exact path_std h ha

theorem compare_steps {a b c : List ℕ} (ha : Standard a)
    (hb : Below002.Rel b a) (hc : Below002.Rel c a) :
    Path b c ∨ Path c b := by
  rcases hb with ⟨_, hz, rfl⟩ | ⟨hp, k, hk, rfl⟩
  · rcases hc with ⟨_, _, rfl⟩ | ⟨hp, _⟩
    · exact .inl .refl
    · omega
  rcases hc with ⟨_, hz, _⟩ | ⟨_, j, hj, rfl⟩
  · omega
  have mono : ∀ m n, 1 ≤ m → m ≤ n → Path (Seq.fs a n) (Seq.fs a m) := by
    intro m n hm hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h := Standard.expand ha hp (m + d) (by omega)
    have eq : Seq.fs a (m + d) = Seq.fs a m ++ (List.replicate d (Seq.bad a)).flatten := by
      have hn : a.isEmpty = false := by
        cases a <;> simp_all [Seq.entry]
      simp [Seq.fs, hn, Nat.ne_of_gt hp, List.replicate_add, -List.replicate_append_replicate]
    rw [eq] at h ⊢
    exact reach_prefix _ _ h
  exact (le_total k j).elim (fun h => .inr (mono k j hk h)) (fun h => .inl (mono j k hj h))

theorem compare_paths (a : Below002.Std) {b c : List ℕ} (hb : Path a.1 b) (hc : Path a.1 c) :
    Path b c ∨ Path c b := by
  induction a using WellFounded.induction Below002.wf with
  | h a ih =>
    rcases hb.cases_head with rfl | ⟨u, hu, pu⟩
    · exact .inl hc
    rcases hc.cases_head with rfl | ⟨v, hv, pv⟩
    · exact .inr hb
    rcases compare_steps a.2 hu hv with h | h
    · exact ih ⟨u, Below002.closure a.2 hu⟩ hu pu (h.trans pv)
    · exact ih ⟨v, Below002.closure a.2 hv⟩ hv (h.trans pu) pv

theorem from_gen {a : List ℕ} (ha : Standard a) : ∃ n, Path (gen n) a := by
  induction ha with
  | tower n => exact ⟨n, .refl⟩
  | expand _ hp k hk ih =>
    obtain ⟨n, p⟩ := ih
    exact ⟨n, p.tail (.inr ⟨hp, k, hk, rfl⟩)⟩
  | erase _ ih =>
    obtain ⟨n, p⟩ := ih
    exact ⟨n, p.tail (.inl ⟨by simp, entry_append_zero _, by simp⟩)⟩

theorem gen_mono {m n : ℕ} (h : m ≤ n) : Path (gen n) (gen m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : Standard (gen (m + d)) := Standard.tower _
  rw [gen, List.replicate_add, ← List.append_assoc] at hs ⊢
  exact reach_prefix _ _ hs

theorem total {a b : List ℕ} (ha : Standard a) (hb : Standard b) : Path a b ∨ Path b a := by
  obtain ⟨m, hm⟩ := from_gen ha
  obtain ⟨n, hn⟩ := from_gen hb
  exact compare_paths ⟨gen (max m n), Standard.tower _⟩
    ((gen_mono (le_max_left m n)).trans hm) ((gen_mono (le_max_right m n)).trans hn)

theorem step_lt {a b : List ℕ} (ha : Standard a) (h : Below002.Rel b a) : b < a := by
  have he : a ≠ [] := by
    rintro rfl
    rcases h with ⟨hn, _⟩ | ⟨hp, _⟩
    · exact hn rfl
    · simp [Seq.entry] at hp
  have e := Below002.eq_dropLast_append he
  rcases h with ⟨_, _, rfl⟩ | ⟨hp, k, hk, rfl⟩
  · conv_rhs => rw [e]
    simpa only [List.append_nil] using
      (List.Lex.append_left (· < ·) (List.Lex.nil (a := Seq.entry a a.length) (l := [])) a.dropLast)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [copies_eq ha hp]
    conv_rhs => rw [e]
    exact List.Lex.append_left _ (.rel hp) _

theorem bounds {a b : List ℕ} (ha : Standard a) (h : Path a b) :
    Standard b ∧ (b = a ∨ (b < a ∧ o b < o a)) := by
  induction h with
  | refl => exact ⟨ha, .inl rfl⟩
  | tail _ hs ih =>
    have hl := step_lt ih.1 hs
    have ho := Below002.decreasing ih.1 hs
    refine ⟨Below002.closure ih.1 hs, .inr ?_⟩
    rcases ih.2 with rfl | ⟨ht, hu⟩
    · exact ⟨hl, ho⟩
    · exact ⟨hl.trans ht, ho.trans hu⟩

theorem gen_val (n : ℕ) : o (gen n) = 2 + vs (tower n) := by
  simpa only [gen, treeOrdinal, encode, flat_tower] using o_encode _ (canonical_tower n)

theorem occurs (a : Below002.Std) (β : Ordinal.{0}) (h : β ≤ o a.1) :
    ∃ b, Standard b ∧ o b = β := by
  induction a using WellFounded.induction Below002.wf with
  | h a ih =>
    rcases lt_or_eq_of_le h with hl | he
    · obtain ⟨b, hb, hle⟩ := Below002.cofinal a.2 β hl
      exact ih ⟨b, Below002.closure a.2 hb⟩ hb hle
    · exact ⟨a.1, a.2, he.symm⟩

end OrderProof
open OrderProof

theorem ssoss_lt_iff {a b : List ℕ} (ha : Standard a) (hb : Standard b) :
    a < b ↔ o a < o b := by
  rcases total ha hb with h | h
  · rcases (bounds ha h).2 with rfl | ⟨hl, ho⟩
    · simp
    · exact iff_of_false (not_lt_of_ge hl.le) (not_lt_of_ge ho.le)
  · rcases (bounds hb h).2 with rfl | ⟨hl, ho⟩
    · simp
    · exact iff_of_true hl ho

theorem ssoss_injective {a b : List ℕ} (ha : Standard a) (hb : Standard b)
    (he : o a = o b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (((ssoss_lt_iff ha hb).mp h).ne he)
  · exact h
  · exact False.elim (((ssoss_lt_iff hb ha).mp h).ne he.symm)

theorem ssoss_range :
    {β | ∃ a, Standard a ∧ o a = β} = Set.Iio (Ordinal.epsilon 0) := by
  ext β
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := from_gen ha
    have ht : o (gen n) < Ordinal.epsilon 0 := by rw [gen_val]; exact tower_lt_epsilon n
    rcases (bounds (Standard.tower n) hn).2 with he | ⟨_, hl⟩
    · rw [he]; exact ht
    · exact hl.trans ht
  · intro h
    obtain ⟨n, hn⟩ := tower_cof_epsilon β h
    rw [← gen_val] at hn
    exact occurs ⟨gen n, Standard.tower n⟩ β hn.le

end Googology.Notation.SSOSS
