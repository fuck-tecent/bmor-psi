import Conjectures.TriangleLogSaving.Lc3.PRemove

noncomputable section
namespace TwP
open Complex Finset Goldbach GoldbachSmoothing LC3 ArithmeticFunction
open scoped Classical

lemma p_prefix (hg : GRH) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 100≤N → ∀ χ : DirichletCharacter ℂ 73, χ≠1 →
      ∀ t : ℝ, |t| ≤ N → ∀ m : ℕ, 1 ≤ m → m ≤ N →
        ‖∑ n ∈ (range (m+1)).filter Nat.Prime, amp χ t n‖ ≤ C * Real.log N ^ 4 := by
  obtain ⟨K,hK,h⟩ := mangoldt_bound hg
  let C := 16 * (2*K+4)
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro N hN χ hχ t ht m hm hmN
  have h0 : 100 ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hmN
  let B := (N:ℝ)^2
  have hB : 4 ≤ B := by unfold B; nlinarith
  have hb : (m:ℝ)+1 ≤ B := by unfold B; nlinarith
  have hw : ‖∑ n ∈ range (m+1), w n • a χ t n‖ ≤ 2 * (K * Real.log B ^ 4) := by
    refine abel_weight _ _ (by positivity) _ ?_
    intro j hj
    by_cases h0' : j=0
    · simpa [h0',a,twistedCoefficient_zero] using
        (show 0 ≤ K * Real.log B ^ 4 by positivity)
    exact h 73 χ hχ j B t (Nat.pos_of_ne_zero h0') (by linarith only [hb, (Nat.cast_le.mpr hj : (j:ℝ) ≤ m)]) hB
      (by norm_num; unfold B; nlinarith) (by unfold B; nlinarith)
  have he := (rem χ t m hm).trans (cube_est m B hm hb hB)
  have hz := norm_le_norm_sub_add (∑ n ∈ (range (m+1)).filter Nat.Prime, amp χ t n)
    (∑ n ∈ range (m+1), w n • a χ t n)
  have hl : Real.log B = 2 * Real.log N := by
    unfold B
    rw [Real.log_pow]; norm_num
  rw [hl] at hw he
  unfold C; linarith only [hw,hz,he]

lemma pdiff (N : ℕ) (Y : ℝ) (hy0 : 0 ≤ Y) (hNY : Y ≤ (N:ℝ)) (f : ℕ → ℂ) :
    (∑ p ∈ primes N Y, f p) = (∑ p ∈ (range (N+1)).filter Nat.Prime, f p) -
      ∑ p ∈ (range (⌊Y⌋₊+1)).filter Nat.Prime, f p := by
  have hy : ⌊Y⌋₊ ≤ N := Nat.floor_le_of_le hNY
  have hs : (range (⌊Y⌋₊+1)).filter Nat.Prime ⊆ (range (N+1)).filter Nat.Prime :=
    filter_subset_filter Nat.Prime (range_mono (Nat.succ_le_succ hy))
  have he : primes N Y =
      (range (N+1)).filter Nat.Prime \ (range (⌊Y⌋₊+1)).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime
    · simp only [primes,mem_sdiff,mem_filter,mem_range,hp,and_true,true_and,
        Nat.lt_succ_iff,not_le,Nat.floor_lt hy0]
    · simp [primes,hp]
  rw [he,eq_sub_iff_add_eq,sum_sdiff hs]

end TwP
namespace LC3
open Goldbach

theorem prime_bound (hg : GRH) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (Y : ℝ), 100 ≤ N → 2 ≤ Y → Y ≤ N →
      ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ t : ℝ, |t| ≤ N →
      ‖∑ p ∈ primes N Y, amp χ t p‖ ≤ C * Real.log N ^ 4 := by
  obtain ⟨C,hC,h⟩ := TwP.p_prefix hg
  refine ⟨2*C,by linarith,?_⟩
  intro N Y hN hY hYN χ hχ t ht
  have h0 := h N hN χ hχ t ht
  have h1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num;linarith)
  rw [TwP.pdiff N Y (by linarith) hYN]
  exact (norm_sub_le _ _).trans ((add_le_add (h0 N (by omega) le_rfl)
    (h0 ⌊Y⌋₊ h1 (Nat.floor_le_of_le hYN))).trans (le_of_eq (by ring)))

end LC3
end
