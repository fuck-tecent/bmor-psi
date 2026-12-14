import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25FirstBV.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27.First
open Q27MaxCore Finset Filter GoldbachRoughFifth OAI.LargePrimeGaps

lemma h4_tendsto_two_mul_nat :
    Tendsto (fun T : ℕ => 2 * (T : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b; obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun n hn => by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith⟩

lemma h4_tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp h4_tendsto_two_mul_nat

lemma h4_eventually_L_ge (M : ℝ) : ∀ᶠ T : ℕ in atTop, M ≤ L T :=
  (tendsto_atTop.mp h4_tendsto_L) M

lemma h4_eventually_L_rpow_le (k α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (L T) ^ k ≤ ε * (T : ℝ) ^ α := by
  set c : ℝ := ε / (2 : ℝ) ^ α
  have h1 := h4_tendsto_two_mul_nat.eventually
    ((isLittleO_log_rpow_rpow_atTop k hα).bound (by positivity : 0 < c))
  filter_upwards [h1, eventually_ge_atTop 2] with T hT hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2T : (1 : ℝ) < 2 * (T : ℝ) := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have hLpos : 0 < L T := Real.log_pos h2T
  change ‖(L T) ^ k‖ ≤ c * ‖(2 * (T : ℝ)) ^ α‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos k),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) α),
    Real.mul_rpow (by norm_num) hTpos.le] at hT
  have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
  calc (L T) ^ k ≤ c * ((2 : ℝ) ^ α * (T : ℝ) ^ α) := hT
    _ = ε * (T : ℝ) ^ α := by dsimp [c]; field_simp [h2α]

lemma pow_small (k : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, L T ^ k ≤ c * (T:ℝ)^a := by
  simpa only [Real.rpow_natCast] using h4_eventually_L_rpow_le (k:ℝ) a c ha hc

lemma first_err (k q r : ℕ) (hr : r < q) (hcop : Nat.Coprime r q) :
    |bvAPMass bvPrimeWeight 0 k q r - (k : ℝ) / q.totient| ≤
      (endpointError k q : ℝ) + (Chebyshev.psi k - Chebyshev.theta k) := by
  have hres : bvAPMass ArithmeticFunction.vonMangoldt 0 k q r =
      residuePrefix ArithmeticFunction.vonMangoldt k q r := by
    unfold bvAPMass residuePrefix residueSlice
    rw [Nat.mod_eq_of_lt hr]
  obtain ⟨hpos,hgap⟩ := bvAPMass_primePower_gap (x := 0) (y := k) (le_refl k) q r
  have hend := endpointClassError_le k hr hcop
  rw [← hres] at hend
  set ψap := bvAPMass ArithmeticFunction.vonMangoldt 0 k q r
  set θap := bvAPMass bvPrimeWeight 0 k q r
  rw [show θap - (k : ℝ) / (q.totient : ℝ) = (ψap - (k : ℝ) / (q.totient : ℝ)) - (ψap - θap) by ring]
  exact (abs_sub _ _).trans (add_le_add hend ((abs_of_nonneg hpos).le.trans hgap))

lemma uniform_bv (V : ℕ) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ q r k : ℕ, r < q → Nat.Coprime r q →
      (q:ℝ) ≤ (T:ℝ)^(1/4:ℝ) → T ≤ k → k ≤ V*T^2 →
        |bvAPMass bvPrimeWeight 0 k q r - (k : ℝ) / q.totient| ≤
          C * (T:ℝ)^2 / (L T)^220 := by
  obtain ⟨M, hM, hbv⟩ := roughFifthBVSubHalf (1 / 4) 220 (by norm_num) (by norm_num)
  obtain ⟨A,hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hbv
  have hv : (0:ℝ) < V := by exact_mod_cast hV
  refine ⟨M*V*2^220 + |A| *Real.sqrt V, by positivity, ?_⟩
  have hTx0 : ∀ᶠ T : ℕ in atTop, x₀ ≤ (T : ℝ) :=
    (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) x₀
  filter_upwards [hTx0, eventually_ge_atTop 2, h4_eventually_L_ge 1,
    pow_small 220 1 1 (by norm_num) (by norm_num)] with T hTx ht hl hp
  rw [Real.rpow_one, one_mul] at hp
  have hT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlp : 0 < L T := by linarith
  intro q r k hr hc hq htk hkv
  have hTk : (T:ℝ) ≤ k := by exact_mod_cast htk
  have hk : (k:ℝ) ≤ (V:ℝ)*T^2 := by exact_mod_cast hkv
  have hqm : q ∈ Icc 1 ⌊(k:ℝ)^(1/4:ℝ)⌋₊ :=
    mem_Icc.mpr ⟨by omega, Nat.le_floor (hq.trans (Real.rpow_le_rpow hT.le hTk (by norm_num)))⟩
  have hsingle := single_le_sum (fun q' _ => (endpointError (k:ℝ) q').coe_nonneg) hqm
  have hlogk : 1/2 * L T ≤ Real.log (k:ℝ) := by
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast ht : (2:ℝ) ≤ T)
    have hlt : L T = Real.log 2 + Real.log (T:ℝ) := Real.log_mul (by norm_num) hT.ne'
    linarith [Real.log_le_log hT hTk]
  have hrp : (Real.log (k : ℝ)) ^ (-220 : ℝ) ≤ (2 : ℝ)^220 / L T ^ 220 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * L T)
      hlogk (by norm_num : (-220 : ℝ) ≤ 0)
    refine h1.trans_eq ?_
    rw [Real.rpow_neg (by positivity), show (220:ℝ) = ((220:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, mul_pow, one_div, inv_pow, mul_inv, inv_inv, div_eq_mul_inv]
  have he : (endpointError k q : ℝ) ≤ M*V*2^220 * (T:ℝ)^2 / (L T)^220 := by
    calc
      _ ≤ M * (k : ℝ) * (Real.log (k : ℝ)) ^ (-220 : ℝ) := hsingle.trans (hx₀ _ (hTx.trans hTk))
      _ ≤ M * ((V:ℝ)*T^2) * ((2:ℝ)^220 / L T ^ 220) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk hM.le) hrp (by positivity) (by positivity)
      _ = _ := by ring
  have hg : Chebyshev.psi k - Chebyshev.theta k ≤ |A| * Real.sqrt V * (T:ℝ)^2 / (L T)^220 := by
    calc
      _ ≤ A * Real.sqrt k := hA _
      _ ≤ |A| * Real.sqrt ((V:ℝ)*T^2) := mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt hk)
        (Real.sqrt_nonneg _) (abs_nonneg _)
      _ = |A| * Real.sqrt V * T := by rw [Real.sqrt_mul hv.le, Real.sqrt_sq hT.le, mul_assoc]
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity), mul_assoc (_ * _) (T:ℝ), sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hT.le) (by positivity)
  exact (first_err k q r hr hc).trans ((add_le_add he hg).trans_eq (by rw [add_mul, add_div]))

end Q27.First
