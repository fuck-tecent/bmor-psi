import Conjectures.Goldbach.Ogp12FactorWeighted.FwPHarmonic

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
open PDisp (Point T Rough)
noncomputable section

structure FwFactors (X B P G : ℝ) (Q : Finset ℕ) (c : ℕ) (d : ℕ → ℕ) : Prop where
  size : ∀ q ∈ Q, 1 ≤ q ∧ (q:ℝ) ≤ X
  unit : ∀ q ∈ Q, c.Coprime q
  divisor : ∀ q ∈ Q, d q ∣ q
  cop : ∀ q ∈ Q, (d q).Coprime (q / d q)
  sf : ∀ q ∈ Q, Squarefree (q / d q)
  rough : ∀ q ∈ Q, Rough P (q / d q)
  fit : ∀ q ∈ Q, ((d q * (q / d q) * (q / d q) : ℕ) : ℝ) ≤ B
  multi : ∀ q ∈ Q, T q ≤ G ^ 4

lemma fwHarmonic {X G : ℝ} (hx : 1 ≤ X) (hg : 1 + Real.log X ≤ G)
    {S : Finset ℕ} (hs : ∀ s ∈ S, 1 ≤ s ∧ (s:ℝ) ≤ X) :
    (∑ s ∈ S, (1:ℝ)/s) ≤ G := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := fun s h =>
    mem_Icc.mpr ⟨(hs s h).1, Nat.le_floor (hs s h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (PDisp.reciprocal_sum hn).trans (le_trans ?_ hg)
  exact add_le_add_right (Real.log_le_log (by positivity) (Nat.floor_le (by linarith))) _

lemma fwT_dvd {q d : ℕ} (hq : 1 ≤ q) (hd : d ∣ q) : T d ≤ T q :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (by omega : q ≠ 0) hd))

lemma fwLarge_saving {G L C H K : ℝ} {N : ℕ} (hG : 1000000 ≤ G) (hL : G ^ 100 ≤ L)
    (_hc : 0 ≤ C) (hc' : C ≤ G) (hH : 0 ≤ H) (hK : 0 < K)
    (hh : H/K ≤ L) (hk : 1/K ≤ 1/L^100)
    (hn : 1 ≤ N) (hn' : 1 + Real.log N ≤ G) :
    (C * (L^100) ^ (-(1:ℝ)/8)) * (1+Real.log N)^2 +
      (1+Real.log N)^3 * (1/K + 100 * (H/K) * G^4 / L^100) ≤ G^4 / L^3 := by
  have hg : 1 ≤ G := by linarith
  have hgl : G ≤ L := (le_self_pow₀ hg (by decide : 100 ≠ 0)).trans hL
  have hl : 1 ≤ L := hg.trans hgl
  have hl0 : 0 < L := by linarith
  have hp : (L^100) ^ (-(1:ℝ)/8) ≤ 1 / L^3 := by
    rw [← Real.rpow_natCast_mul hl0.le, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hl0.le]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have ht : 1/K ≤ 1/L^3 :=
    hk.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl (by decide)))
  have he : 100 * (H/K) * G^4 / L^100 ≤ 1/L^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans (b := L * L * L^4 * L^3) ?_ ?_
    · have h' : 100 ≤ L := by linarith
      gcongr
    rw [show L * L * L^4 * L^3 = L^9 by ring]
    exact pow_le_pow_right₀ hl (by decide)
  have hn₀ : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N)
    linarith
  calc
    _ ≤ (G * (1/L^3)) * G^2 + G^3 * (1/L^3 + 1/L^3) := by gcongr
    _ = 3 * G^3 / L^3 := by ring
    _ ≤ _ := by
      rw [show G^4 = G * G^3 by ring]
      have h' : (3:ℝ) ≤ G := by linarith
      gcongr

lemma fwNumeric {G L X A B : ℝ} {r : ℕ} (hG : 1000000 ≤ G) (hL : G^100 ≤ L)
    (hT : T r ≤ G^4) (hx : A^2 * B^2 ≤ X) {E : ℝ} (he : E ≤ G^4 / L^3) :
    10000000 * T r ^ 3 * (G^4) ^ 6 * A ^ 2 * B ^ 2 / (r:ℝ) * E ≤
      X/L * (1/(r:ℝ)) := by
  have hg : 1 ≤ G := by linarith
  have hl : 1 ≤ L := (one_le_pow₀ hg).trans hL
  have hl0 : 0 < L := by linarith
  have ht := PDisp.T_nonneg r
  have hG₂ : 10000000 ≤ G ^ 2 := by nlinarith
  have hG₄ : G ^ 42 ≤ L ^ 2 :=
    (pow_le_pow_right₀ hg (by decide : 42 ≤ 100)).trans (hL.trans (le_self_pow₀ hl (by decide)))
  calc
    _ ≤ 10000000 * T r ^ 3 * (G^4) ^ 6 * A ^ 2 * B ^ 2 / (r:ℝ) * (G^4 / L^3) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ G^2 * (G^4)^3 * (G^4)^6 * A^2 * B^2 / (r:ℝ) * (G^4 / L^3) := by gcongr
    _ = G^42 * (A^2 * B^2) / L^3 * (1/(r:ℝ)) := by ring
    _ ≤ L^2 * X / L^3 * (1/(r:ℝ)) := by gcongr
    _ = _ := by rw [show L^2 * X / L^3 = X/L by field_simp]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
