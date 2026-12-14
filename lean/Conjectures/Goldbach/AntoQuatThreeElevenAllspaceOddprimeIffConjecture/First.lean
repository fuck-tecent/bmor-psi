import Conjectures.Goldbach.AntoQuatThreeElevenAllspaceOddprimeIffConjecture.Common
import Conjectures.Goldbach.RoughFifthMass

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311.First
open Q311MaxCore Finset Filter GoldbachRoughFifth OAI.LargePrimeGaps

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

end Q311.First

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311.First
open Q311MaxCore Finset
private lemma h4_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma h4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma h4_norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos θ - 1 := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
    nlinarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := θ / 2)
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    simpa [sq_abs] using h2
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

private lemma h4_norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← h4_e_add, add_sub_cancel]
  rw [hfac, norm_mul, h4_norm_e, one_mul]
  have heq : e (x - y) = Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [heq]
  calc ‖Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := h4_norm_exp_I_sub_one _
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos (by positivity)]

private lemma h4_continuous_e : Continuous e := by unfold e; fun_prop

private lemma h4_abel_sum (E f : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    ∑ k ∈ range N, (E (k + 1) - E k) * f (k + 1) =
      E N * f (N + 1) - ∑ k ∈ range N, E (k + 1) * (f (k + 2) - f (k + 1)) := by
  induction N with
  | zero => simp [hE0]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

private lemma h4_interval_sum_split (g : ℝ → ℂ) (hg : Continuous g) (a : ℝ) (N : ℕ) :
    ∫ t in a..(a + (N : ℝ)), g t =
      ∑ k ∈ range N, ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), g t := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

noncomputable def mass (w : ℕ → ℝ) (s k : ℕ) : ℝ := ∑ n ∈ Ioc s (s+k), w n

lemma mass_step (w : ℕ → ℝ) (s k : ℕ) :
    mass w s (k+1) - mass w s k = w (s+(k+1)) := by
  have he : Ioc s (s+(k+1)) = insert (s+(k+1)) (Ioc s (s+k)) := by
    ext; simp only [mem_Ioc, mem_insert]; omega
  rw [mass, mass, he, sum_insert (by simp)]
  ring

lemma abelBound (w : ℕ → ℝ) (s U : ℕ) (β M_err δ : ℝ) (hM : 0 ≤ M_err)
    (herr : ∀ k ≤ U, |mass w s k - (k : ℝ) * δ| ≤ M_err) :
    ‖(∑ n ∈ Ioc s (s + U), (w n : ℂ) * e (-β * (n : ℝ))) -
      (δ:ℂ) * (∫ t in (s:ℝ)..((s:ℝ) + U), e (-β * t))‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) + |δ| * (2 * Real.pi * |β| * U) := by
  set f : ℕ → ℂ := fun k => e (-β * ((s:ℝ)+(k:ℝ)))
  set E : ℕ → ℂ := fun k => ((mass w s k - (k : ℝ) * δ : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, mass]
  have hEnorm : ∀ k ≤ U, ‖E k‖ ≤ M_err := fun k hk => by
    dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]; exact herr k hk
  have heq : (∑ n ∈ Ioc s (s + U), (w n : ℂ) * e (-β * (n : ℝ))) =
      ∑ k ∈ range U, ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) * f (k + 1) := by
    symm
    apply sum_bij (fun k _ => s+(k+1))
    · intro k hk
      exact mem_Ioc.mpr (by have := mem_range.mp hk; omega)
    · intros; omega
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      exact ⟨n-s-1, mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [mass_step]
      simp only [f, Nat.cast_add]
  rw [heq]
  have hsplit : ∑ k ∈ range U, ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) * f (k + 1) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * (∑ k ∈ range U, f (k + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hinc : ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) =
        (E (k + 1) - E k) + (δ:ℂ) := by
      dsimp [E]; push_cast; ring
    rw [hinc]; ring
  rw [hsplit, show (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * (∑ k ∈ range U, f (k + 1)) -
      ((δ:ℂ)) * (∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t)) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
        ∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t)) by ring]
  have hA : ‖∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) := by
    rw [h4_abel_sum E f hE0 U]
    have ht1 : ‖E U * f (U + 1)‖ ≤ M_err := by
      rw [norm_mul, h4_norm_e, mul_one]; exact hEnorm U le_rfl
    have ht2 : ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖ ≤
        M_err * (2 * Real.pi * |β| * U) := by
      calc ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
          ≤ ∑ k ∈ range U, ‖E (k + 1) * (f (k + 2) - f (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, M_err * (2 * Real.pi * |β|) := sum_le_sum fun k hk => by
            rw [norm_mul]
            have hd : ‖f (k + 2) - f (k + 1)‖ ≤ 2 * Real.pi * |β| := by
              have h1 := h4_norm_e_sub_e (-β * ((s:ℝ) + ((k + 2 : ℕ) : ℝ))) (-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)))
              rw [show -β * ((s:ℝ) + ((k + 2 : ℕ) : ℝ)) - -β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) = -β by push_cast; ring,
                abs_neg] at h1
              exact h1
            exact mul_le_mul (hEnorm (k + 1) (mem_range.mp hk)) hd (norm_nonneg _) hM
        _ = M_err * (2 * Real.pi * |β| * U) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc ‖E U * f (U + 1) - ∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
        ≤ M_err + M_err * (2 * Real.pi * |β| * U) := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
      _ = M_err * (1 + 2 * Real.pi * |β| * U) := by ring
  have hB : ‖((δ:ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
      ∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t))‖ ≤ |δ| * (2 * Real.pi * |β| * U) := by
    have hcont : Continuous (fun t : ℝ => e (-β * t)) := h4_continuous_e.comp (by fun_prop)
    have hsplitI := h4_interval_sum_split (fun t => e (-β * t)) hcont (s:ℝ) U
    rw [hsplitI]
    have hsub : (∑ k ∈ range U, f (k + 1)) -
        ∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), e (-β * t) =
        ∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hc : ∫ _t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), f (k + 1) = f (k + 1) := by
        rw [intervalIntegral.integral_const,
          show ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ)) = 1 by push_cast; ring, one_smul]
      conv_lhs => rw [← hc]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [hsub, norm_mul]
    have hsum_le : ‖∑ k ∈ range U,
        ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖ ≤ 2 * Real.pi * |β| * U := by
      calc ‖∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖
          ≤ ∑ k ∈ range U, ‖∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, (2 * Real.pi * |β|) := sum_le_sum fun k _ => by
            have hb : ∀ t ∈ Set.uIoc ((s:ℝ)+(k : ℝ)) ((s:ℝ) + ((k + 1 : ℕ) : ℝ)),
                ‖f (k + 1) - e (-β * t)‖ ≤ 2 * Real.pi * |β| := fun t ht => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
              have h1 := h4_norm_e_sub_e (-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ))) (-β * t)
              have hdt : |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t| ≤ 1 := by
                rw [abs_le]; have hk1 : ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) = ((s:ℝ)+(k : ℝ)) + 1 := by push_cast; ring
                constructor <;> linarith [ht.1, ht.2]
              have h2 : |-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - -β * t| ≤ |β| := by
                rw [show -β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - -β * t = -β * (((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t) by ring,
                  abs_mul, abs_neg]
                calc |β| * |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t| ≤ |β| * 1 := mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                  _ = |β| := mul_one _
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
            have hlen : |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ))| = 1 := by
              rw [show ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ)) = 1 by push_cast; ring, abs_one]
            simpa [hlen] using hint
        _ = 2 * Real.pi * |β| * U := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add hA hB)

end Q311.First

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311.First

open Finset GoldbachRoughFifth
open scoped Classical
noncomputable section

def wt (P : Params) (q j n : ℕ) : ℝ :=
  if (n:ZMod q) = j then θ (P.c + P.D*n) else 0

def leftEnd (P : Params) (s : ℕ) : ℕ := (P.c + P.D*s).toNat

def residue (P : Params) (q j : ℕ) : ZMod (P.D*q) :=
  ((P.c + P.D*j : ℤ) : ZMod (P.D*q))

lemma endEq (P : Params) (s : ℕ) (hb : 0 < leftEnd P s) :
    (leftEnd P s:ℤ) = P.c + (P.D:ℤ)*s := by
  unfold leftEnd at *
  omega

lemma convertEq (P : Params) (q j n : ℕ) :
    ((P.c + (P.D:ℤ)*n:ℤ) : ZMod (P.D*q)) = residue P q j ↔ (n:ZMod q) = j := by
  have hd : (0:ℤ) < P.D := by exact_mod_cast P.hD
  unfold residue
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  rw [show P.c + (P.D:ℤ)*j - (P.c + (P.D:ℤ)*n) = (P.D:ℤ)*((j:ℤ)-n) by ring,
    mul_dvd_mul_iff_left hd.ne', ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

lemma massAP (P : Params) (s k q j : ℕ) [NeZero (P.D*q)] (hb : 0 < leftEnd P s) :
    mass (wt P q j) s k = bvAPMass bvPrimeWeight (leftEnd P s)
      (leftEnd P s + P.D*k) (P.D*q) (residue P q j).val := by
  have h0 := endEq P s hb
  have hd : (0:ℤ) < P.D := by exact_mod_cast P.hD
  have hlo (n : ℕ) (hn : n ∈ Ioc s (s+k)) :
      (leftEnd P s:ℤ) < P.c + (P.D:ℤ)*n ∧
      P.c + (P.D:ℤ)*n ≤ (↑(leftEnd P s + P.D*k:ℕ):ℤ) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hl' : (s:ℤ) < n := by exact_mod_cast hl
    have hu' : (n:ℤ) ≤ s + (k:ℤ) := by exact_mod_cast hu
    push_cast
    rw [h0]
    constructor <;> nlinarith
  have he (n : ℕ) (hn : n ∈ Ioc s (s+k)) : (leftEnd P n:ℤ) = P.c + (P.D:ℤ)*n := by
    unfold leftEnd
    exact Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (hlo n hn).1.le)
  have hc (m : ℕ) : m % (P.D*q) = (residue P q j).val % (P.D*q) ↔
      ((m:ℤ) : ZMod (P.D*q)) = residue P q j := by
    rw [Int.cast_natCast]
    change Nat.ModEq (P.D*q) m (residue P q j).val ↔ _
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  unfold mass wt bvAPMass
  rw [← sum_filter]
  refine sum_bij (fun n _ => leftEnd P n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨ht,hj⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    constructor
    · obtain ⟨h1,h2⟩ := hlo n ht
      have := he n ht
      exact mem_Ioc.mpr (by omega)
    · rw [hc, he n ht, convertEq]
      exact hj
  · intro m hm n hn hh
    have h1 := he m (mem_filter.mp hm).1
    have h2 := he n (mem_filter.mp hn).1
    have hmn : (P.D:ℤ)*m = (P.D:ℤ)*n := by omega
    exact_mod_cast mul_left_cancel₀ hd.ne' hmn
  · intro p hp
    obtain ⟨hp',hres⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp'
    rw [hc] at hres
    have hdiv : (P.D:ℤ) ∣ (p:ℤ)-P.c := by
      have hh := hres.symm
      unfold residue at hh
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hh
      push_cast at hh
      have h1 := (dvd_mul_right (P.D:ℤ) (q:ℤ)).trans hh
      convert dvd_add h1 (dvd_mul_right (P.D:ℤ) (j:ℤ)) using 1
      ring
    obtain ⟨n,hn⟩ := hdiv
    have hl' : (P.D:ℤ)*s < (P.D:ℤ)*n := by omega
    have hu' : (P.D:ℤ)*n ≤ (P.D:ℤ)*(s+k) := by
      rw [mul_add]
      have hut : (p:ℤ) ≤ leftEnd P s + (P.D:ℤ)*k := by exact_mod_cast hu
      omega
    have h1 := (mul_lt_mul_iff_right₀ hd).mp hl'
    have h2 := (mul_le_mul_iff_right₀ hd).mp hu'
    have hm : n.toNat ∈ Ioc s (s+k) := mem_Ioc.mpr (by omega)
    have hpn : P.c + (P.D:ℤ)*(n.toNat:ℤ) = p := by rw [Int.toNat_of_nonneg (by omega)]; omega
    refine ⟨n.toNat, mem_filter.mpr ⟨hm, ?_⟩, by have := he n.toNat hm; omega⟩
    rw [← convertEq, hpn]
    exact hres
  · intro n hn
    have h1 := he n (mem_filter.mp hn).1
    unfold θ bvPrimeWeight
    rw [show P.c + P.D*n = (leftEnd P n:ℤ) by exact h1.symm]
    simp

lemma nonunit_zero (x y q : ℕ) (a : ZMod q) [NeZero q]
    (hx : q ≤ x) (ha : ¬ IsUnit a) :
    bvAPMass bvPrimeWeight x y q a.val = 0 := by
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  have hqm := hx.trans_lt (mem_Ioc.mp hm).1
  have hm' : ¬ m.Prime := by
    intro hprime
    apply ha
    have he' : (m:ZMod q) = a := by
      have h := (ZMod.natCast_eq_natCast_iff m a.val q).mpr he
      rwa [ZMod.natCast_zmod_val] at h
    rw [← he', ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hqm
  simp [bvPrimeWeight, hm']

end

noncomputable def density (P : Params) (q j : ℕ) : ℝ :=
  if IsUnit (residue P q j) then (P.D:ℝ)/(P.D*q).totient else 0

lemma density_bound (P : Params) (q j : ℕ) (hq : 0 < q) :
    |density P q j| ≤ (P.D:ℝ) := by
  unfold density
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos P.hD hq))
  · simp

lemma classErr (P : Params) (s k q j T V : ℕ) (hq : 0 < q) (hqm : P.D*q ≤ T)
    (ht : T ≤ leftEnd P s) (hu : leftEnd P s + P.D*k ≤ V*T^2)
    (hr : (↑(P.D*q:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ)) (A : ℝ) (ha : 0 ≤ A)
    (hBV : ∀ u r n : ℕ, r < u → Nat.Coprime r u → (u:ℝ) ≤ (T:ℝ)^(1/4:ℝ) →
      T ≤ n → n ≤ V*T^2 →
        |bvAPMass bvPrimeWeight 0 n u r - (n : ℝ) / u.totient| ≤ A) :
    |mass (wt P q j) s k - (k:ℝ) * density P q j| ≤ 2*A := by
  have hpos := Nat.mul_pos P.hD hq
  have : NeZero (P.D*q) := ⟨hpos.ne'⟩
  rw [massAP P s k q j (by omega), density]
  split
  next h =>
    have hcop : Nat.Coprime (residue P q j).val (P.D*q) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact h
    have hrlt := (residue P q j).val_lt
    have hHi := hBV _ _ _ hrlt hcop hr (by omega) hu
    have hLo := hBV _ _ _ hrlt hcop hr ht (by omega)
    rw [bvAPMass_prefix_difference bvPrimeWeight (by omega)]
    rw [show (k:ℝ) * ((P.D : ℝ) / (P.D*q).totient) =
        (↑(leftEnd P s + P.D*k:ℕ):ℝ) / (P.D*q).totient -
        (leftEnd P s:ℝ) / (P.D*q).totient by push_cast; ring]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hHi hLo).trans_eq (two_mul A).symm)
  next h =>
    rw [nonunit_zero _ _ _ _ (hqm.trans ht) h]
    simpa using (show 0 ≤ 2*A by positivity)

end Q311.First

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q311
open Q311MaxCore Finset Filter
open scoped Classical

namespace First

def scale (P : Params) : ℕ := P.c.natAbs + P.D * (5 * P.W)

lemma scale_pos (P : Params) : 0 < scale P := by
  have := P.hD
  have hw : 0 < P.W := by unfold Params.W; have := P.ha; omega
  unfold scale
  positivity

lemma span (P : Params) (T : ℕ) (ht : P.c.natAbs+4 ≤ T) :
    T ≤ leftEnd P (P.lo T) ∧ P.lo T ≤ P.hi T ∧
      ∀ k ≤ P.hi T - P.lo T, leftEnd P (P.lo T) + P.D*k ≤ scale P * T^2 := by
  have hw : 3 ≤ P.W := by unfold Params.W; have := P.ha; have := P.hb; have := P.hb4; omega
  have hh : 2*T ≤ P.lo T := by
    unfold Params.lo
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      _ ≤ 3 * 3 * T^2 := by nlinarith [show 4 ≤ T by omega]
      _ ≤ 3 * P.W * T^2 := by gcongr
  have hle : P.lo T ≤ P.hi T := by
    unfold Params.lo Params.hi
    exact (Nat.div_le_self _ _).trans (by gcongr; omega)
  have hit : P.lo T ≤ P.D * P.lo T :=
    Nat.le_mul_of_pos_left _ P.hD
  have hlow : T ≤ leftEnd P (P.lo T) := by
    unfold leftEnd
    have hcast : (P.lo T:ℤ) ≤ (P.D:ℤ) * P.lo T := by exact_mod_cast hit
    omega
  refine ⟨hlow, hle, ?_⟩
  intro k hk
  have h1 : leftEnd P (P.lo T) ≤ P.c.natAbs + P.D * P.lo T := by
    unfold leftEnd
    have hcast : (↑(P.D*P.lo T:ℕ):ℤ) = (P.D:ℤ) * P.lo T := by push_cast; rfl
    omega
  have h2 : P.lo T + k ≤ P.hi T := by omega
  calc
    _ ≤ P.c.natAbs + P.D * P.lo T + P.D*k := Nat.add_le_add_right h1 _
    _ = P.c.natAbs + P.D*(P.lo T+k) := by ring
    _ ≤ P.c.natAbs * T^2 + P.D*(P.hi T) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) (Nat.mul_le_mul_left _ h2)
    _ = _ := by unfold scale Params.hi; ring

noncomputable def osc (P : Params) : ℝ := 2 * Real.pi * (5 * P.W)

lemma budget (P : Params) (T : ℕ) (β δ C : ℝ)
    (ht : 1 ≤ T) (hl : 1 ≤ L T) (hpow : L T ^ 220 ≤ (T:ℝ))
    (hβ : |β| ≤ Δ T) (hd : |δ| ≤ P.D) (hc : 0 < C) :
    2 * (C * (T:ℝ)^2 / L T ^ 220) *
      (1 + 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ)) +
        |δ| * (2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ)) ≤
      (2*C*(1+osc P)+(P.D:ℝ)*osc P) * (T:ℝ)^2 / L T ^ 200 := by
  have htt : (1:ℝ) ≤ T := by exact_mod_cast ht
  have htp : (0:ℝ) < T := zero_lt_one.trans_le htt
  have hlp : 0 < L T := zero_lt_one.trans_le hl
  have hr : 1 ≤ (T:ℝ)^2 / L T ^ 220 :=
    (one_le_div (by positivity)).mpr (hpow.trans (by nlinarith only [htt]))
  have hm : (↑(P.hi T-P.lo T : ℕ):ℝ) ≤ 5*(P.W:ℝ)*T^2 := by
    exact_mod_cast (show P.hi T-P.lo T ≤ 5*P.W*T^2 from Nat.sub_le _ _)
  have hosc : 0 ≤ osc P := by unfold osc; positivity
  have hB : 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ) ≤ osc P * L T ^ 20 := by
    calc
      _ ≤ 2 * Real.pi * Δ T * (5 * (P.W:ℝ)*T^2) := by
        have := (abs_nonneg β).trans hβ
        gcongr
      _ = _ := by unfold Δ osc; field_simp
  have h1 : 1 + 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ) ≤
      (1+osc P) * L T ^ 20 := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hl) hB
  have h2 : |δ| ≤ (P.D:ℝ) * ((T:ℝ)^2 / L T ^ 220) :=
    hd.trans (le_mul_of_one_le_right (by positivity) hr)
  calc
    _ ≤ 2 * (C * (T:ℝ)^2 / L T ^ 220) * ((1+osc P) * L T ^ 20) +
        (P.D:ℝ) * ((T:ℝ)^2 / L T ^ 220) * (osc P * L T ^ 20) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul h2 hB (by positivity) (by positivity))
    _ = _ := by
      rw [show L T ^ 220 = L T ^ 200 * L T ^ 20 from pow_add _ 200 20]
      field_simp

end First

open First

theorem firstMajor (P : Params) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ q ∈ Icc 1 (Qcut T),
      ∀ j ∈ range q, ∀ β : ℝ, |β| ≤ Δ T →
      ‖(∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = j),
        (θ (P.c + P.D*n) : ℂ) * e (-β * (n:ℝ))) -
      (if IsUnit ((P.c + P.D*j : ℤ) : ZMod (P.D*q)) then (P.D:ℂ)/(P.D*q).totient else 0) *
        (∫ x in (P.lo T:ℝ)..(P.hi T:ℝ), e (-β*x))‖ ≤ C * (T:ℝ)^2 / L T ^ 200 := by
  obtain ⟨C,hC,hbv⟩ := uniform_bv (scale P) (scale_pos P)
  have ho : 0 ≤ osc P := by unfold osc; positivity
  have hd : (0:ℝ) < P.D := by exact_mod_cast P.hD
  refine ⟨2*C*(1+osc P)+(P.D:ℝ)*osc P, by positivity, ?_⟩
  filter_upwards [hbv, h4_eventually_L_ge 1, eventually_ge_atTop (P.c.natAbs + 4),
    pow_small 20 (1/4) (1/P.D) (by norm_num) (by positivity),
    pow_small 220 1 1 (by norm_num) (by norm_num)] with T hBV hl ht hqmax hpow
  rw [Real.rpow_one, one_mul] at hpow
  have hlp : 0 < L T := zero_lt_one.trans_le hl
  have htr : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  obtain ⟨hx,hlo,hmax⟩ := span P T ht
  intro q hq j _ β hβ
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have hmod : (↑(P.D*q:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ) := by
    have hq' : (q:ℝ) ≤ L T ^ 20 :=
      (show (q:ℝ) ≤ Qcut T by exact_mod_cast hq2).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_mul]
    have he := mul_le_mul_of_nonneg_left (hq'.trans hqmax) hd.le
    rwa [← mul_assoc, mul_one_div, div_self hd.ne', one_mul] at he
  have hqm : P.D*q ≤ T := by
    have h1 := hmod.trans (Real.rpow_le_rpow_of_exponent_le htr (by norm_num : (1/4:ℝ) ≤ 1))
    rw [Real.rpow_one] at h1
    exact_mod_cast h1
  have hE := abelBound (wt P q j) (P.lo T) (P.hi T - P.lo T) β
    (2 * (C * (T:ℝ)^2 / L T^220)) (density P q j) (by positivity)
    (fun k hk => classErr P (P.lo T) k q j T (scale P) hq1 hqm hx (hmax k hk)
      hmod _ (by positivity) hBV)
  have hfinal := hE.trans (budget P T β (density P q j) C (by omega) hl hpow hβ
    (density_bound P q j hq1) hC)
  rw [Nat.add_sub_of_le hlo, ← Nat.cast_add, Nat.add_sub_of_le hlo] at hfinal
  have eqS :
      (∑ n ∈ Ioc (P.lo T) (P.hi T), (wt P q j n : ℂ) * e (-β * (n:ℝ))) =
        ∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = j),
          (θ (P.c + P.D*n) : ℂ) * e (-β * (n:ℝ)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold wt
    split <;> simp
  have eqD : (density P q j : ℂ) =
      (if IsUnit ((P.c + P.D*j : ℤ) : ZMod (P.D*q)) then (P.D:ℂ)/(P.D*q).totient else 0) := by
    unfold density residue
    split <;> simp
  rw [eqS, eqD] at hfinal
  exact hfinal

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Q311MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

lemma d2_bound (P : Params) {q : ℕ} (i j : ℕ) (hq : 1 ≤ q) :
    ‖D2 P q i j‖ ≤ (P.D:ℝ)*P.A := by
  unfold D2
  split
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_self (by positivity) (by
      exact_mod_cast (show 1 ≤ (P.D*P.A*q).totient from
        Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos P.hD P.hA) hq)))
  · rw [norm_zero]; positivity

lemma combine_tile {I : Finset ℕ} {u g : ℕ → ℂ} {δ φ d Jm : ℂ} {T : ℕ} {C E B : ℝ}
    (hB : 0 ≤ B) (hδ : ‖δ‖ ≤ B) (hφ : ‖φ‖ = 1)
    (h₁ : ‖(∑ n ∈ I,u n)-d*Jm‖ ≤ C*(T:ℝ)^2/L T^200)
    (h₂ : ‖∑ n ∈ I, u n*(g n - δ*(H T:ℂ))‖ ≤ E * H T * (T:ℝ)^2 / L T ^ 200) :
    ‖φ * (∑ n ∈ I,u n*g n) - φ*δ*d*Jm*(H T:ℂ)‖ ≤ (E+B*C)*H T*(T:ℝ)^2/L T ^200 := by
  have hiden : φ * (∑ n ∈ I,u n*g n) - φ*δ*d*Jm*(H T:ℂ) =
      φ *((∑ n ∈ I,u n*(g n-δ*H T)) + δ*H T*((∑ n ∈ I,u n)-d*Jm)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hiden,norm_mul,hφ,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact (add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_right hδ (by positivity)) h₁
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

end
end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open Q311MaxCore Finset Filter
open scoped Classical

theorem approx (P : Params) (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, TileBound P C T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Δ T →
        ‖P.poly.Psum T ((a : ℝ) / q + β) - M P q a * P.poly.Jint T β‖ ≤
          C * (T : ℝ)^2 / (L T)^110 := by
  obtain ⟨C, hC, htiles⟩ := h
  refine ⟨5 * (P.W:ℝ) + C, by positivity, ?_⟩
  filter_upwards [eventually_ready P, htiles] with T hT htile
  intro q hq a ha β hβ
  have hl := hT.logpos
  have h1 : 1 ≤ L T := by linarith [hT.hL]
  have hh : (0 : ℝ) < H T := by exact_mod_cast hT.hpos
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hqL : (q:ℝ) ≤ L T ^ 20 :=
    (show (q:ℝ) ≤ (Qcut T:ℝ) by exact_mod_cast (mem_Icc.mp hq).2).trans
      (Nat.floor_le (by positivity))
  have hq2 : (q:ℝ)^2 ≤ L T ^ 90 := by
    refine (pow_le_pow_left₀ (by positivity) hqL 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  have hcoef : 5 * (P.W:ℝ) + (q:ℝ)^2 * C ≤
      (5 * (P.W:ℝ) + C) * L T ^ 90 := by
    rw [add_mul, mul_comm C]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
      (mul_le_mul_of_nonneg_right hq2 hC.le)
  let S := ∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β
  have hgroup : ‖S - M P q a * P.poly.Jint T β * (H T:ℂ)‖ ≤
      (q:ℝ)^2 * (C * H T * (T:ℝ)^2 / (L T)^200) := by
    unfold S
    rw [M_tiles]
    simp only [sum_mul]
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ range q, ∑ _j ∈ range q, C * H T * (T:ℝ)^2 / (L T)^200 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum (htile q hq a ha β hβ i hi))
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = ‖(P.poly.Psum T ((a:ℝ) / q + β) - M P q a * P.poly.Jint T β) * (H T:ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    _ ≤ 5 * (P.W:ℝ) * H T * (T:ℝ)^2 / L T ^ 200 +
          (q:ℝ)^2 * (C * H T * (T:ℝ)^2 / (L T)^200) := by
      rw [sub_mul, poly_expand P T hT]
      exact (norm_sub_le_norm_sub_add_norm_sub _ S _).trans
        (add_le_add (partition_phase P T q a β hT hq0 hβ) hgroup)
    _ = (5 * (P.W:ℝ) + (q:ℝ)^2 * C) * ((H T:ℝ) * (T:ℝ)^2 / L T ^ 200) := by ring
    _ ≤ ((5 * (P.W:ℝ) + C) * L T ^ 90) * ((H T:ℝ) * (T:ℝ)^2 / L T ^ 200) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by field_simp

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q311
open Finset ArithmeticFunction
open scoped Classical

lemma primePower_slice {I : Finset ℕ} {V : ℕ} (b : ℕ → ℤ)
    (hi : Set.InjOn b I) (hb : ∀ n ∈ I, 0 < b n ∧ b n ≤ V) :
    (∑ n ∈ I, ‖(θ (b n) : ℂ) - (vonMangoldt (b n).toNat : ℂ)‖) ≤
      Chebyshev.psi V - Chebyshev.theta V := by
  let f := fun n => (b n).toNat
  have inj : Set.InjOn f I := by
    intro n hn m hm he
    have h1 := (hb n hn).1
    have h2 := (hb m hm).1
    apply hi hn hm
    unfold f at he
    omega
  have sub : I.image f ⊆ Ioc 0 V := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    have h := hb n hn
    rw [mem_Ioc]
    unfold f
    omega
  let g (k : ℕ) : ℝ := if ¬k.Prime then vonMangoldt k else 0
  have hg : ∀ k, 0 ≤ g k := by
    intro k
    unfold g
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  change _ ≤ ∑ k ∈ Ioc 0 V, g k
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := g) (fun k _ _ => hg k))
  rw [Finset.sum_image inj]
  apply sum_congr rfl
  intro n hn
  have hx := (hb n hn).1
  have he : (b n).natAbs = (b n).toNat := by omega
  unfold θ g f
  rw [he]
  by_cases h : (b n).toNat.Prime
  · simp [h,vonMangoldt_apply_prime h]
  · simp [h, Complex.norm_real, abs_of_nonneg vonMangoldt_nonneg]

lemma primePower_cut {I J : Finset ℕ} {V : ℕ} (u : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ n ∈ I, ‖u n‖ ≤ B)
    (b : ℕ → ℕ → ℤ) (hi : ∀ t ∈ J, Set.InjOn (fun n => b n t) I)
    (hb : ∀ t ∈ J, ∀ n ∈ I, 0 < b n t ∧ b n t ≤ V) :
    ‖∑ n ∈ I, u n * ((∑ t ∈ J, (θ (b n t) : ℂ)) -
       ((∑ t ∈ J, vonMangoldt (b n t).toNat : ℝ) : ℂ))‖ ≤
       (J.card : ℝ)* (B * (Chebyshev.psi V - Chebyshev.theta V)) := by
  simp only [Complex.ofReal_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (primePower_slice (fun n => b n t)
    (hi t ht) (hb t ht)) hB)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu n hn) (norm_nonneg _)

end Q311

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).

namespace Q311
open scoped Classical

lemma unit_integer_iff (x : ℤ) (m : ℕ) :
    IsUnit (x : ZMod m) ↔ x.natAbs.Coprime m := by
  rw [← ZMod.isUnit_iff_coprime, ← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Int.cast_neg]
    exact ⟨fun hu => hu.neg, fun hu => by simpa using hu.neg⟩

lemma unit_mod_mul_iff (z : ℤ) (a b : ℕ) :
    IsUnit (z : ZMod (a*b)) ↔ IsUnit (z : ZMod a) ∧ IsUnit (z : ZMod b) := by
  simp only [unit_integer_iff, Nat.coprime_mul_iff_right]

lemma right_support (P : Params) (n : ℤ) :
    IsUnit ((P.c' + (P.D : ℤ)*n : ℤ) : ZMod (P.D*P.A)) := by
  have hD : IsUnit ((P.c' + (P.D : ℤ)*n : ℤ) : ZMod P.D) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
      unit_integer_iff]
    exact P.hcop'.symm
  rw [unit_integer_iff] at hD ⊢
  refine Nat.coprime_of_dvd fun p hp hx hd => ?_
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx _ hD
  rcases hp.dvd_mul.mp hd with h|h
  · exact h
  · exact P.hsupp p hp (dvd_mul_of_dvd_right h _)

lemma right_unit (P : Params) {q i j n t : ℕ} (hn : (n:ZMod q) = i) (ht : (t:ZMod q) = j) :
    IsUnit ((P.c'+(P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t) : ℤ) : ZMod (P.D*P.A*q)) ↔
    IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ) - (P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) := by
  rw [unit_mod_mul_iff _ (P.D*P.A) q, unit_mod_mul_iff _ (P.D*P.A) q, and_iff_right (right_support P _),
      and_iff_right (right_support P _)]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hn, ht]

lemma theta_zero_nonunit {x : ℤ} {m : ℕ} (hm : 0 < m) (hx : (m:ℤ) < x)
    (hu : ¬IsUnit (x : ZMod m)) : θ x = 0 := by
  unfold θ
  apply ite_eq_right
  intro hp
  apply hu
  rw [unit_integer_iff]
  exact hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hm hd; omega

end Q311

end
