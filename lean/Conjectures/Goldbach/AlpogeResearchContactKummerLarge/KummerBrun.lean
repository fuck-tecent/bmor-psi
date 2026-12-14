import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerBase
import Conjectures.Goldbach.AlpogeResearchContactKummerLarge.KummerRoots

namespace KummerLarge
open ProbeSieve Finset

theorem kumBrun {d N : ℕ} (hd : d ∣ N) (hp : 0 < N) :
    ∃ R : ℕ → Finset ℕ, Valid (ps (N/d) N) R 2 ∧
    ((input N d).card:ℝ) ≤ (sift (N/d) (ps (N/d) N) R).card + 12 * cut (N/d) := by
  classical
  obtain ⟨R, hR, hhit⟩ := roots N d hd
  refine ⟨R, hR, ?_⟩
  have hdpos := Nat.pos_of_dvd_of_pos hd hp
  let P := Icc 1 ⌊cut (N/d)⌋₊
  let X := P.image (fun p => (p - 1) / d)
  let Y := P.image (fun p => (N - p - 1) / d)
  let S := sift (N/d) (ps (N/d) N) R
  have hs : input N d ⊆ S ∪ (X ∪ Y) := by
    intro k hk
    obtain ⟨hk, hx, hy⟩ := mem_filter.mp hk
    rw [mem_union]
    by_cases h : k ∈ X ∪ Y
    · exact Or.inr h
    refine Or.inl (mem_filter.mpr ⟨hk, ?_⟩)
    intro p hp' he
    obtain ⟨hb, hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp').1
    have hm : p ∈ P := mem_Icc.mpr ⟨hpr.pos, hb⟩
    apply h
    rw [mem_union]
    rcases hhit k (mem_range.mp hk) p hp' he with h₁ | h₂
    · have ha := ((Nat.dvd_prime hx).mp h₁).resolve_left hpr.ne_one
      refine Or.inl (mem_image.mpr ⟨p, hm, ?_⟩)
      rw [ha, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hdpos]
    · have ha := ((Nat.dvd_prime hy).mp h₂).resolve_left hpr.ne_one
      have ht := hy.pos
      have hb' : N - p - 1 = d * k := by omega
      refine Or.inr (mem_image.mpr ⟨p, hm, ?_⟩)
      rw [hb', Nat.mul_div_cancel_left _ hdpos]
  have hx : X.card ≤ P.card := card_image_le
  have hy : Y.card ≤ P.card := card_image_le
  have hn : (input N d).card ≤ S.card + (P.card + P.card) :=
    (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hx hy)) _))
  have hP : P.card = ⌊cut (N/d)⌋₊ := by simp [P, Nat.card_Icc]
  rw [hP] at hn
  have hc : 0 ≤ cut (N/d) := (Real.exp_pos _).le
  have hf := Nat.floor_le hc
  have hm : ((input N d).card:ℝ) ≤ (S.card:ℝ) +
      (⌊cut (N/d)⌋₊ + (⌊cut (N/d)⌋₊ : ℝ)) := by exact_mod_cast hn
  change ((input N d).card:ℝ) ≤ (S.card:ℝ) + 12 * cut (N/d)
  linarith

end KummerLarge
