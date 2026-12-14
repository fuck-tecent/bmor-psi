import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadPrimes
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.FourLocal
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

/- A fourfold majorant, and estimates converting its progression mass into a
weighted second moment. The modulus D may contain primes beyond the W-trick. -/
namespace GBDiag.Four
noncomputable section
open GreenTao Finset Filter
open scoped BigOperators

def weight (W b D Z : ℕ) (u v x : ℤ) : ℝ :=
  ∏ i : Fin 4, (nu D Z (W * (x + shift u v i) + b) + 1)

private theorem nn (D Z : ℕ) (n : ℤ) : 0 ≤ nu D Z n :=
  mul_nonneg (selbergG_nonneg _ _) (sq_nonneg _)

theorem weight_pos (W b D Z : ℕ) (u v x : ℤ) : 0 < weight W b D Z u v x :=
  prod_pos fun _ _ => add_pos_of_nonneg_of_pos (nn _ _ _) zero_lt_one

theorem bad_eq (w : ℕ) (J : ℤ) :
    (∏ p ∈ J.natAbs.primeFactors.filter (fun p => ¬ p ∣ gtW w), (1 + 2 / (p : ℝ))) =
      ell w 2 J := by
  unfold ell
  have he : J.natAbs.primeFactors.filter (fun p => ¬ p ∣ gtW w) =
      J.natAbs.primeFactors.filter (w < ·) := by
    refine filter_congr (fun p hp => ?_)
    rw [gtW, TZPS.prime_dvd_primorial_iff (Nat.prime_of_mem_primeFactors hp), not_le]
  rw [he]

theorem scale (w : ℕ) : ∀ᶠ m : ℕ in atTop,
    1 ≤ level m ∧ level m ≤ m ∧ 0 < H w m ∧
      32 * (level m : ℝ) ^ 20 ≤ (m : ℝ) ^ (1 / 2 : ℝ) ∧
        (m : ℝ) ^ (1 / 2 : ℝ) ≤ H w m := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (gtW w),
    ht.eventually (eventually_ge_atTop 32)] with m hm hw hbig
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hH : m ≤ H w m := by
    apply (Nat.le_div_iff_mul_le (show 0 < gtW w from TZPS.primorial_pos w)).mpr
    calc
      m * gtW w ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hw
      _ ≤ m ^ 5 := Nat.pow_le_pow_right hm (by decide)
      _ ≤ 2 * X m := by unfold X; omega
  have hle : ∀ e : ℝ, e ≤ 1 → (m : ℝ) ^ e ≤ m := fun e he =>
    (Real.rpow_le_rpow_of_exponent_le hm' he).trans_eq (Real.rpow_one _)
  refine ⟨Nat.floor_pos.mpr (Real.one_le_rpow hm' (by positivity)),
    Nat.floor_le_of_le (hle _ (by norm_num [gtExpo])), hm.trans hH, ?_,
    (hle _ (by norm_num)).trans (Nat.cast_le.mpr hH)⟩
  have hpow : (level m : ℝ) ^ 20 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hf : (level m : ℝ) ≤ (m : ℝ) ^ (1 / (gtExpo 6 : ℝ)) :=
      Nat.floor_le (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hf 20).trans ?_
    rw [← Real.rpow_mul_natCast hm0.le]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num [gtExpo])
  refine (mul_le_mul hbig hpow (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hm0]
  norm_num

private theorem prime_value {D Z : ℕ} {n : ℕ} (hp : n.Prime) (hz : Z < n) :
    nu D Z (n : ℤ) = selbergG D Z := by
  simpa [selbergNu, nu] using
    (selbergNu_of_prime D Z n 0 (by simpa using hp) (by simpa using hz))

private theorem single_major {w b m D : ℕ} {C B : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hZ : level m ≤ m)
    (hG : selbergG (gtW w) (level m) ≤ B * selbergG D (level m))
    (hb : ∀ x ∈ seg (H w m),
      delta (gtW w) * truncTheta m (gtW w * x.toNat + b) ≤ C * selbergG (gtW w) (level m))
    (x : ℤ) :
    |bal w b m x| ≤ C * B * (nu D (level m) (gtW w * x + b) + 1) := by
  have hCB := one_le_mul_of_one_le_of_one_le hC hB
  have hCB0 := zero_le_one.trans hCB
  have hv := nn D (level m) (gtW w * x + b)
  by_cases hx : x ∈ seg (H w m)
  · have hx' := (mem_Icc.mp hx).1
    let n := gtW w * x.toNat + b
    have hnn : (0 : ℝ) ≤ delta (gtW w) * truncTheta m n := by
      apply mul_nonneg (by unfold delta; positivity)
      unfold truncTheta theta
      split_ifs with _ hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      all_goals exact le_rfl
    have hsel : delta (gtW w) * truncTheta m n ≤
        C * B * nu D (level m) (gtW w * x + b) := by
      by_cases hp : m < n ∧ n.Prime
      · have hn : (n : ℤ) = gtW w * x + b := by
          simp [n, Int.toNat_of_nonneg (show 0 ≤ x by omega)]
        rw [← hn, prime_value hp.2 (hZ.trans_lt hp.1), mul_assoc]
        exact (hb x hx).trans (mul_le_mul_of_nonneg_left hG (zero_le_one.trans hC))
      · have hzero : truncTheta m n = 0 := by
          unfold truncTheta theta
          split_ifs <;> first | rfl | tauto
        rw [hzero, mul_zero]
        exact mul_nonneg hCB0 hv
    rw [bal, ite_eq_left hx, mul_add, mul_one]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hnn, abs_one]
    exact add_le_add hsel hCB
  · rw [bal, ite_eq_right hx, abs_zero]
    exact mul_nonneg hCB0 (by positivity)

theorem major {w b m D : ℕ} {C B : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hZ : level m ≤ m)
    (hG : selbergG (gtW w) (level m) ≤ B * selbergG D (level m))
    (hb : ∀ x ∈ seg (H w m),
      delta (gtW w) * truncTheta m (gtW w * x.toNat + b) ≤ C * selbergG (gtW w) (level m))
    (u v x : ℤ) :
    |quad (bal w b m) x u v| ≤ (C * B) ^ 4 * weight (gtW w) b D (level m) u v x := by
  have hq : quad (bal w b m) x u v = ∏ i : Fin 4, bal w b m (x + shift u v i) := by
    simp [Fin.prod_univ_four, shift, quad, add_assoc]
  rw [hq, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun i _ => single_major hC hB hZ hG hb (x + shift u v i))).trans_eq ?_
  simp [prod_mul_distrib, weight]

theorem mass_bound {N : ℕ} {V : ℤ → ℝ} {μ : ℝ} (hN : 0 < N) (hμ : μ ≤ 32)
    (h : |∑ r ∈ range N, (V (1 + (r : ℤ) * ↑(1 : ℕ)) - μ)| ≤ (N : ℝ)) :
    (𝔼 x ∈ seg N, V x) ≤ 33 := by
  have hc : (seg N).card = N := by simp [seg]
  have hsum : ∑ r ∈ range N, (V (1 + (r : ℤ) * ↑(1 : ℕ)) - μ) =
      ∑ x ∈ seg N, (V x - μ) := by
    refine sum_bij (fun r _ => 1 + (r : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_range] at hr
      exact mem_Icc.mpr (by omega)
    · intro r _ t _ he
      omega
    · intro x hx
      have hx' := mem_Icc.mp hx
      exact ⟨(x - 1).toNat, mem_range.mpr (by omega), by omega⟩
    · intro r _
      simp
  rw [hsum, sum_sub_distrib, sum_const, nsmul_eq_mul, hc] at h
  rw [expect_eq_sum_div_card, hc, div_le_iff₀ (by exact_mod_cast hN : 0 < (N : ℝ))]
  linarith [(le_abs_self _).trans h, mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) N)]

theorem norm_bound (N : ℕ) (V F : ℤ → ℝ) (C B : ℝ)
    (hV : ∀ x, 0 < V x) (hm : (𝔼 x ∈ seg N, V x) ≤ 33)
    (hF : ∀ x, |F x| ≤ (C * B) ^ 4 * V x) :
    (𝔼 x ∈ seg N, F x ^ 2 / V x) ≤ 33 * C ^ 8 * B ^ 8 := by
  calc
    _ ≤ (C * B) ^ 8 * (𝔼 x ∈ seg N, V x) := by
      rw [mul_expect]
      apply expect_le_expect
      intro x _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hF x) 2
      rw [sq_abs] at hsq
      rw [div_le_iff₀ (hV x)]
      exact hsq.trans_eq (by ring)
    _ ≤ (C * B) ^ 8 * 33 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end
end GBDiag.Four
