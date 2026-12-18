import Conjectures.Erdos.P1057.Part005

section
namespace Bounty
open scoped Topology BigOperators
section
open scoped BigOperators InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pairing_moment (A : E →ₗ[ℂ] E) (f g : E) {R : ℕ} (hR : 1 ≤ R) :
    ‖inner ℂ f (A g)‖ ≤
      ‖g‖ * ‖f‖ ^ (1 - 1 / (R : ℝ)) *
        (inner ℂ f (((A * A.adjoint) ^ R) f)).re ^ (1 / (2 * (R : ℝ))) := by
  have hN : 2 * R ≠ 0 := by omega
  have hRzero : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have hpos (v : E) : 0 ≤ (inner ℂ v ((A * A.adjoint) v)).re := by
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
  have hmpos := positive_spectral_moment_nonneg (A * A.adjoint)
    (LinearMap.isSymmetric_self_comp_adjoint A) hpos R f
  have h := Real.rpow_le_rpow (pow_nonneg (norm_nonneg (inner ℂ f (A g))) (2 * R))
    (finite_pairing_moment_power A f g hR)
    (show 0 ≤ (((2 * R : ℕ) : ℝ)⁻¹) by positivity)
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) hN,
    Real.mul_rpow (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (norm_nonneg _) _)) hmpos,
    Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _),
    Real.pow_rpow_inv_natCast (norm_nonneg _) hN] at h
  have hexp : ((2 * (R - 1) : ℕ) : ℝ) * (((2 * R : ℕ) : ℝ)⁻¹) =
      1 - 1 / (R : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hR]
    push_cast
    field_simp
  have hf : (‖f‖ ^ (2 * (R - 1))) ^ (((2 * R : ℕ) : ℝ)⁻¹) =
      ‖f‖ ^ (1 - 1 / (R : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hexp]
  rw [hf] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div] using h
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def natRealRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_rpow_summable_and_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : Nat.factoredNumbers P => (n.val : ℝ) ^ (-s)) ∧
      (∑' n : Nat.factoredNumbers P, (n.val : ℝ) ^ (-s)) =
        ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hp : ∀ {p : ℕ}, p.Prime → ‖natRealRpowHom (-s) p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ) ^ (-s)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  obtain ⟨hsum, hval⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hp P
  have heq : P.filter Nat.Prime = P := filter_eq_self.mpr hP
  constructor
  · simpa only [natRealRpowHom, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hsum
  · simpa only [natRealRpowHom, MonoidHom.coe_mk, OneHom.coe_mk, heq] using hval.tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_geometric_factor {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    (1 - p ^ (-s))⁻¹ = 1 + 1 / (p ^ s - 1) := by
  have hps : 1 < p ^ s := Real.one_lt_rpow hp hs
  rw [Real.rpow_neg (by linarith)]
  have h0 : p ^ s ≠ 0 := ne_of_gt (by linarith)
  have h1 : p ^ s - 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [h0, h1]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_rpow_sum_le_exp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {s K : ℝ} (hs : 0 < s)
    (hlocal : ∀ p ∈ P, 1 / ((p : ℝ) ^ s - 1) ≤ K / (p : ℝ)) :
    (∑' n : Nat.factoredNumbers P, (n.val : ℝ) ^ (-s)) ≤
      Real.exp (K * ∑ p ∈ P, 1 / (p : ℝ)) := by
  rw [(smooth_rpow_summable_and_sum P hP hs).2]
  have hnonneg (p : ℕ) (hp : p ∈ P) : 0 ≤ (1 - (p : ℝ) ^ (-s))⁻¹ := by
    rw [smooth_geometric_factor (by exact_mod_cast (hP p hp).one_lt) hs]
    have := Real.one_lt_rpow (by exact_mod_cast (hP p hp).one_lt : (1:ℝ) < p) hs
    positivity
  calc
    (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) ≤ ∏ p ∈ P, Real.exp (K / (p : ℝ)) := by
      apply prod_le_prod₀ hnonneg
      intro p hp
      rw [smooth_geometric_factor (by exact_mod_cast (hP p hp).one_lt) hs]
      have h1 := hlocal p hp
      have h2 := Real.add_one_le_exp (K / (p : ℝ))
      linarith
    _ = Real.exp (K * ∑ p ∈ P, 1 / (p : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_sum, mul_one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_reciprocal_le_tilt {n X theta w M : ℝ}
    (hX : 0 < X) (hn : X ≤ n) (htheta : 0 ≤ theta)
    (hw : 0 ≤ w) (hwM : w ≤ M) :
    w / n ≤ (M * X ^ (-theta)) * n ^ (-(1 - theta)) := by
  have hn0 : 0 < n := hX.trans_le hn
  have hM : 0 ≤ M := hw.trans hwM
  have hpow : n ^ (-theta) ≤ X ^ (-theta) :=
    Real.rpow_le_rpow_of_nonpos hX hn (by linarith)
  have hid : n ^ (-theta) * n ^ (-(1-theta)) = n⁻¹ := by
    rw [← Real.rpow_add hn0]
    have he : -theta + -(1-theta) = (-1 : ℝ) := by ring
    rw [he, Real.rpow_neg_one]
  calc
    w / n ≤ M / n := div_le_div_of_nonneg_right hwM hn0.le
    _ = (M * n ^ (-theta)) * n ^ (-(1-theta)) := by rw [mul_assoc, hid, div_eq_mul_inv]
    _ ≤ (M * X ^ (-theta)) * n ^ (-(1-theta)) := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def weightedSmoothTailTerm (P : Finset ℕ) (W : ℕ → ℝ) (X : ℝ)
    (n : Nat.factoredNumbers P) : ℝ :=
  if X ≤ (n.val : ℝ) then W n.val / (n.val : ℝ) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_smooth_tail_summable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (W : ℕ → ℝ) {M X theta : ℝ} (hM : 0 ≤ M) (hX : 0 < X)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw0 : ∀ n ∈ Nat.factoredNumbers P, 0 ≤ W n)
    (hwM : ∀ n ∈ Nat.factoredNumbers P, W n ≤ M) :
    Summable (weightedSmoothTailTerm P W X) := by
  apply Summable.of_nonneg_of_le (f := fun n : Nat.factoredNumbers P =>
    (M * X ^ (-theta)) * (n.val : ℝ) ^ (-(1-theta)))
  · intro n
    unfold weightedSmoothTailTerm
    have hw := hw0 n.val n.property
    split_ifs <;> positivity
  · intro n
    unfold weightedSmoothTailTerm
    split_ifs with hn
    · exact weighted_reciprocal_le_tilt hX hn htheta0 (hw0 n.val n.property) (hwM n.val n.property)
    · positivity
  · exact (smooth_rpow_summable_and_sum P hP (by linarith : 0 < 1-theta)).1.mul_left _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_smooth_tail_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (W : ℕ → ℝ) {M X theta K : ℝ} (hM : 0 ≤ M) (hX : 0 < X)
    (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hw0 : ∀ n ∈ Nat.factoredNumbers P, 0 ≤ W n)
    (hwM : ∀ n ∈ Nat.factoredNumbers P, W n ≤ M)
    (hlocal : ∀ p ∈ P, 1 / ((p : ℝ) ^ (1-theta) - 1) ≤ K / (p : ℝ)) :
    (∑' n : Nat.factoredNumbers P, weightedSmoothTailTerm P W X n) ≤
      (M * X ^ (-theta)) * Real.exp (K * ∑ p ∈ P, 1 / (p : ℝ)) := by
  have hsum := weighted_smooth_tail_summable P hP W hM hX htheta0 htheta1 hw0 hwM
  calc
    (∑' n : Nat.factoredNumbers P, weightedSmoothTailTerm P W X n) ≤
        ∑' n : Nat.factoredNumbers P, (M * X ^ (-theta)) * (n.val : ℝ) ^ (-(1-theta)) := by
      apply hsum.tsum_le_tsum
      · intro n
        unfold weightedSmoothTailTerm
        split_ifs with hn
        · exact weighted_reciprocal_le_tilt hX hn htheta0 (hw0 n.val n.property) (hwM n.val n.property)
        · positivity
      · exact (smooth_rpow_summable_and_sum P hP (by linarith : 0 < 1-theta)).1.mul_left _
    _ = (M * X ^ (-theta)) * (∑' n : Nat.factoredNumbers P, (n.val : ℝ) ^ (-(1-theta))) := tsum_mul_left
    _ ≤ (M * X ^ (-theta)) * Real.exp (K * ∑ p ∈ P, 1 / (p : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (smooth_rpow_sum_le_exp P hP (by linarith) hlocal) (by positivity)
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tilt_geometric_factor_bound {p theta A : ℝ}
    (hp : 0 < p) (hlog : theta * Real.log p ≤ A) (hlarge : 2 * Real.exp A ≤ p) :
    0 ≤ 1 / (p^(1 - theta) - 1) ∧
      1 / (p^(1 - theta) - 1) ≤ 2 * Real.exp A / p := by
  have htpos : 0 < p^theta := Real.rpow_pos_of_pos hp theta
  have hrpos : 0 < p^(1 - theta) := Real.rpow_pos_of_pos hp (1 - theta)
  have htbound : p^theta ≤ Real.exp A := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm] using hlog)
  have hprod : p^(1 - theta) * p^theta = p := by
    rw [Real.rpow_sub hp, Real.rpow_one, div_mul_cancel₀ _ htpos.ne']
  have hpbound : p ≤ Real.exp A * p^(1 - theta) := by
    nlinarith [mul_le_mul_of_nonneg_left htbound hrpos.le]
  have hexp : 0 < Real.exp A := Real.exp_pos A
  have hr : 2 ≤ p^(1 - theta) := by nlinarith
  have hden : 0 < p^(1 - theta) - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_iff₀ hden hp).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_tilt_factor_bounds {c d sigma : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hsigma : 0 < sigma) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 0 < sigma / L^d ∧ sigma / L^d < 1 ∧
      ∀ p : ℝ, Real.exp (L^c) ≤ p → p ≤ Real.exp (L^d) →
        0 ≤ 1 / (p^(1 - sigma / L^d) - 1) ∧
          1 / (p^(1 - sigma / L^d) - 1) ≤ 2 * Real.exp sigma / p := by
  have hlower : Tendsto (fun L : ℝ => Real.exp (L^c)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_gt_atTop sigma),
    hlower.eventually (eventually_ge_atTop (2 * Real.exp sigma))] with L hL hpow hlarge
  have hpow0 : 0 < L^d := Real.rpow_pos_of_pos hL d
  have htheta : 0 < sigma / L^d := div_pos hsigma hpow0
  refine ⟨hL, htheta, (div_lt_one hpow0).mpr hpow, ?_⟩
  intro p hlo hhi
  have hp : 0 < p := (Real.exp_pos _).trans_le hlo
  have hlogp : Real.log p ≤ L^d := by
    simpa only [Real.log_exp] using Real.log_le_log hp hhi
  have hlog : sigma / L^d * Real.log p ≤ sigma := by
    calc
      _ ≤ sigma / L^d * L^d := mul_le_mul_of_nonneg_left hlogp htheta.le
      _ = sigma := div_mul_cancel₀ _ hpow0.ne'
  exact prime_tilt_geometric_factor_bound hp hlog (hlarge.trans hlo)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def markedDivisorFactor (q V : ℝ) (omega t : ℕ) : ℝ :=
  ((omega.descFactorial t : ℝ) * q^(omega - t)) / V^t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def markedDivisorWeight {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ) : ℝ :=
  ∏ g ∈ groups, markedDivisorFactor q (V g) (physicalOmega P g n) (t g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def markedDivisorBound (q v : ℝ) (T : ℕ) : ℝ :=
  max 1 (((T.factorial : ℝ) * (max 1 (1 / v))^T) / (1 - q)^(T + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_markedDivisorBound (q v : ℝ) (T : ℕ) :
    1 ≤ markedDivisorBound q v T := le_max_left _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_factor_zero_of_lt (q V : ℝ) {omega t : ℕ} (h : omega < t) :
    markedDivisorFactor q V omega t = 0 := by
  simp only [markedDivisorFactor, Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, zero_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_factor_nonneg {q V : ℝ} (hq : 0 ≤ q) (hV : 0 ≤ V)
    (omega t : ℕ) : 0 ≤ markedDivisorFactor q V omega t := by
  unfold markedDivisorFactor
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_factor_le_bound {q v V : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (hV : v ≤ V)
    (T omega t : ℕ) (ht : t ≤ T) :
    markedDivisorFactor q V omega t ≤ markedDivisorBound q v T := by
  by_cases hto : t ≤ omega
  · have he := uniform_damped_descFactorial_bound hq0 hq1 hv hV T (omega - t) t ht
    have hsum : omega - t + t = omega := Nat.sub_add_cancel hto
    rw [hsum] at he
    exact he.trans (le_max_right _ _)
  · rw [marked_divisor_factor_zero_of_lt q V (Nat.lt_of_not_ge hto)]
    exact zero_le_one.trans (one_le_markedDivisorBound q v T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_nonneg {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) {q : ℝ} (hq : 0 ≤ q) (V : G → ℝ) (t : G → ℕ)
    (hV : ∀ g ∈ groups, 0 ≤ V g) (n : ℤ) :
    0 ≤ markedDivisorWeight groups P q V t n := by
  exact prod_nonneg (fun g hg => marked_divisor_factor_nonneg hq (hV g hg) _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_le_pow {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g ∈ groups, v ≤ V g) (ht : ∀ g ∈ groups, t g ≤ T) (n : ℤ) :
    markedDivisorWeight groups P q V t n ≤ (markedDivisorBound q v T)^groups.card := by
  calc
    _ ≤ ∏ _g ∈ groups, markedDivisorBound q v T := by
      exact prod_le_prod₀
        (fun g hg => marked_divisor_factor_nonneg hq0 (hv.le.trans (hV g hg)) _ _)
        (fun g hg => marked_divisor_factor_le_bound hq0 hq1 hv (hV g hg) T _ _ (ht g hg))
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_le_rpow {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) {q v L K : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (hL : 0 < L) (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g ∈ groups, v ≤ V g) (ht : ∀ g ∈ groups, t g ≤ T)
    (hcard : (groups.card : ℝ) ≤ K * Real.log L) (n : ℤ) :
    markedDivisorWeight groups P q V t n ≤ L^(K * Real.log (markedDivisorBound q v T)) := by
  exact group_product_bound_of_log_card groups
    (fun g => markedDivisorFactor q (V g) (physicalOmega P g n) (t g))
    (one_le_markedDivisorBound q v T) hL
    (fun g hg => marked_divisor_factor_nonneg hq0 (hv.le.trans (hV g hg)) _ _)
    (fun g hg => marked_divisor_factor_le_bound hq0 hq1 hv (hV g hg) T _ _ (ht g hg)) hcard
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_cutoff_tilt_identity {L : ℝ} (hL : 0 < L) (κ σ d : ℝ) :
    (Real.exp (κ * L)) ^ (-(σ / L^d)) = Real.exp (-(κ * σ) * L^(1-d)) := by
  rw [← Real.exp_mul, Real.rpow_sub hL, Real.rpow_one]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilted_tail_bound_to_power {L M S T K H D κ σ d : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K)
    (hML : M ≤ L^D) (hS : S ≤ H * Real.log L)
    (hT : T ≤ M * (Real.exp (κ * L)) ^ (-(σ / L^d)) * Real.exp (K * S)) :
    T ≤ Real.exp (-(κ * σ) * L^(1-d)) * L^(D + K * H) := by
  rw [exponential_cutoff_tilt_identity hL] at hT
  have hm : Real.exp (K * S) ≤ L^(K * H) := by
    rw [Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hS hK]
  apply hT.trans
  calc
    M * Real.exp (-(κ * σ) * L^(1-d)) * Real.exp (K * S) ≤
        L^D * Real.exp (-(κ * σ) * L^(1-d)) * L^(K * H) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hML (Real.exp_pos _).le)
        hm (Real.exp_pos _).le (mul_nonneg (Real.rpow_pos_of_pos hL D).le (Real.exp_pos _).le)
    _ = Real.exp (-(κ * σ) * L^(1-d)) * L^(D + K * H) := by
      rw [Real.rpow_add hL]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exp_neg_rpow_mul_rpow_le {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (D A : ℝ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-c * L^b) * L^D ≤ L^(-A) := by
  filter_upwards [eventually_mul_rpow_log_add_le_rpow (a := 0) hb hb hc (D + A) 0,
    eventually_gt_atTop (0 : ℝ)] with L h hL
  simp only [Real.rpow_zero, mul_one, add_zero] at h
  rw [Real.rpow_def_of_pos hL D, Real.rpow_def_of_pos hL (-A), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_weighted_smooth_tail_bound {c d σ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ) (κ H D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (W : ℕ → ℝ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, Real.exp (L^c) ≤ (p : ℝ)) →
      (∀ p ∈ P, (p : ℝ) ≤ Real.exp (L^d)) →
      (∑ p ∈ P, 1 / (p : ℝ)) ≤ H * Real.log L →
      (∀ n ∈ Nat.factoredNumbers P, 0 ≤ W n) →
      (∀ n ∈ Nat.factoredNumbers P, W n ≤ L^D) →
      (∑' n : Nat.factoredNumbers P, weightedSmoothTailTerm P W (Real.exp (κ * L)) n) ≤
        Real.exp (-(κ * σ) * L^(1-d)) * L^(D + 2 * Real.exp σ * H) := by
  filter_upwards [eventually_prime_tilt_factor_bounds hc hd hσ] with L hL
  intro P W hP hmin hmax hmass hw0 hwM
  have hlocal : ∀ p ∈ P, 1 / ((p : ℝ)^(1 - σ / L^d) - 1) ≤
      (2 * Real.exp σ) / (p : ℝ) := by
    intro p hp
    exact (hL.2.2.2 (p : ℝ) (hmin p hp) (hmax p hp)).2
  have htail := weighted_smooth_tail_le P hP W
    (Real.rpow_pos_of_pos hL.1 D).le (Real.exp_pos (κ * L)) hL.2.1.le hL.2.2.1 hw0 hwM hlocal
  exact tilted_tail_bound_to_power hL.1 (by positivity) le_rfl hmass htail
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le {b c K : ℝ}
    (hb : (1/2 : ℝ) < b) (hc : 0 < c) (hK : 0 ≤ K) (D A : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      (Real.exp (-c * L^b) * L^D) * Real.exp (K * Real.sqrt L) ≤ L^(-A) := by
  have hb0 : 0 < b := lt_trans (by norm_num) hb
  have hc2 : 0 < c / 2 := by positivity
  filter_upwards [eventually_mul_rpow_log_add_le_rpow (a := 0) hb0 hb0 hc2 (D + A) 0,
    eventually_mul_rpow_log_add_le_rpow hb0 hb hc2 K 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with L hpoly hsqrt hlog hL
  simp only [Real.rpow_zero, mul_one, add_zero] at hpoly
  simp only [add_zero] at hsqrt
  have hKsqrt : K * Real.sqrt L ≤ K * L^(1/2 : ℝ) * Real.log L := by
    rw [Real.sqrt_eq_rpow]
    exact le_mul_of_one_le_right (mul_nonneg hK (Real.rpow_nonneg hL.le _)) hlog
  rw [Real.rpow_def_of_pos hL D, Real.rpow_def_of_pos hL (-A),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def markedSmoothTail {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ) (q : ℝ) (mass : G → ℝ)
    (t : G → ℕ) (X : ℝ) : ℝ :=
  ∑' n : Nat.factoredNumbers (groups.biUnion P),
    weightedSmoothTailTerm (groups.biUnion P)
      (fun m : ℕ => markedDivisorWeight groups P q mass t (m : ℤ)) X n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_prime_pool_harmonic_bound {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ)
    (hdisj : (groups : Set G).PairwiseDisjoint P) {V C L : ℝ} (hV : 0 ≤ V)
    (hmass : ∀ g ∈ groups, (∑ p ∈ P g, 1 / (p : ℝ)) ≤ V)
    (hcard : (groups.card : ℝ) ≤ C * Real.log L) :
    (∑ p ∈ groups.biUnion P, 1 / (p : ℝ)) ≤ (C * V) * Real.log L := by
  calc
    _ ≤ (groups.card : ℝ) * V := prime_group_harmonic_bound groups P hdisj V hmass
    _ ≤ (C * Real.log L) * V := mul_le_mul_of_nonneg_right hcard hV
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_marked_smooth_tail_bound {q v V c d σ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (hV : 0 ≤ V)
    (hc : 0 < c) (hd : 0 < d) (hσ : 0 < σ) (κ C : ℝ) (T : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [DecidableEq G]
      (groups : Finset G) (P : G → Finset ℕ) (mass : G → ℝ) (t : G → ℕ),
      (groups : Set G).PairwiseDisjoint P →
      (∀ g ∈ groups, ∀ p ∈ P g, p.Prime) →
      (∀ g ∈ groups, ∀ p ∈ P g, Real.exp (L^c) ≤ (p : ℝ)) →
      (∀ g ∈ groups, ∀ p ∈ P g, (p : ℝ) ≤ Real.exp (L^d)) →
      (∀ g ∈ groups, (∑ p ∈ P g, 1 / (p : ℝ)) ≤ V) →
      (∀ g ∈ groups, v ≤ mass g) →
      (∀ g ∈ groups, t g ≤ T) →
      (groups.card : ℝ) ≤ C * Real.log L →
      markedSmoothTail groups P q mass t (Real.exp (κ * L)) ≤
        Real.exp (-(κ * σ) * L^(1-d)) *
          L^(C * Real.log (markedDivisorBound q v T) + 2 * Real.exp σ * (C * V)) := by
  filter_upwards [eventually_weighted_smooth_tail_bound hc hd hσ κ (C * V)
    (C * Real.log (markedDivisorBound q v T)), eventually_gt_atTop (0 : ℝ)] with L htail hL
  intro G _ groups P mass t hdisj hprime hmin hmax hmass hnorm ht hcard
  apply htail (groups.biUnion P) (fun m : ℕ => markedDivisorWeight groups P q mass t (m : ℤ))
  · intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp hp
    exact hprime g hg p hpg
  · intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp hp
    exact hmin g hg p hpg
  · intro p hp
    obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp hp
    exact hmax g hg p hpg
  · exact marked_prime_pool_harmonic_bound groups P hdisj hV hmass hcard
  · intro n _
    exact marked_divisor_weight_nonneg groups P hq0 mass t
      (fun g hg => hv.le.trans (hnorm g hg)) (n : ℤ)
  · intro n _
    exact marked_divisor_weight_le_rpow groups P hq0 hq1 hv hL mass t T hnorm ht hcard (n : ℤ)
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMarkedSmoothTail (s L q : ℝ) (ell : ℕ) (X : ℝ) : ℝ :=
  markedSmoothTail (candidatePIndices s L) (candidatePBand (s * L)) q
    (fun j => ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) (fun _ => ell) X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_marked_smooth_tail_exp_bound {s q κ : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q < 1) (ell : ℕ) :
    ∃ D : ℝ, ∀ᶠ L : ℝ in atTop,
      candidateMarkedSmoothTail s L q ell (Real.exp (κ * L)) ≤
        Real.exp (-κ * L^(3/5 : ℝ)) * L^D := by
  obtain ⟨v, V, hv, hV, hpool⟩ := exists_candidate_P_pool_bounds hs
  let C : ℝ := 2 / (5 * Real.log 2)
  refine ⟨C * Real.log (markedDivisorBound q v ell) + 2 * Real.exp 1 * (C * V), ?_⟩
  filter_upwards [hpool,
    eventually_marked_smooth_tail_bound (c := (1/10 : ℝ)) (d := (2/5 : ℝ)) (σ := 1)
      hq0 hq1 hv hV.le (by norm_num) (by norm_num) (by norm_num) κ C ell] with L hp ht
  rcases hp with ⟨_, _, _, hcard, hpair, hdata⟩
  have hdisj : (candidatePIndices s L : Set ℕ).PairwiseDisjoint (candidatePBand (s * L)) := by
    intro i _ j _ hij
    exact hpair hij
  have htail := ht ℕ (candidatePIndices s L) (candidatePBand (s * L))
    (fun j => ∑ p ∈ candidatePBand (s * L) j, 1 / (p : ℝ)) (fun _ => ell) hdisj
    (fun j hj p hp => ((hdata j hj).2.2 p hp).1)
    (fun j hj p hp => ((hdata j hj).2.2 p hp).2.1.le)
    (fun j hj p hp => ((hdata j hj).2.2 p hp).2.2)
    (fun j hj => (hdata j hj).2.1) (fun j hj => (hdata j hj).1)
    (fun _ _ => le_rfl) hcard
  norm_num only [mul_one, show (1 : ℝ) - 2/5 = 3/5 by norm_num] at htail
  exact htail
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_marked_smooth_tail_power_saving {s q κ : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q < 1) (hκ : 0 < κ) (ell : ℕ) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      candidateMarkedSmoothTail s L q ell (Real.exp (κ * L)) ≤ L^(-A) := by
  obtain ⟨D, htail⟩ := exists_candidate_marked_smooth_tail_exp_bound (κ := κ) hs hq0 hq1 ell
  filter_upwards [htail,
    eventually_exp_neg_rpow_mul_rpow_le (by norm_num : (0 : ℝ) < 3/5) hκ D A]
    with L ht hdecay
  exact ht.trans hdecay
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primePoolPart (P : Finset ℕ) (n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => p ∈ P)).prod (fun p k => p ^ k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primePoolFreePart (P : Finset ℕ) (n : ℕ) : ℕ :=
  n / primePoolPart P n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pool_factorization_filter_le (P : Finset ℕ) (n : ℕ) :
    n.factorization.filter (fun p => p ∈ P) ≤ n.factorization := by
  intro p
  by_cases hp : p ∈ P <;> simp [hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_dvd (P : Finset ℕ) (n : ℕ) : primePoolPart P n ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (pool_factorization_filter_le P n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_ne_zero (P : Finset ℕ) (n : ℕ) : primePoolPart P n ≠ 0 := by
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  have hp' : p ∈ n.primeFactors := (mem_filter.mp hp).1
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_mul_primePoolFreePart (P : Finset ℕ) (n : ℕ) :
    primePoolPart P n * primePoolFreePart P n = n :=
  Nat.mul_div_cancel' (primePoolPart_dvd P n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_primePoolPart (P : Finset ℕ) (n : ℕ) :
    (primePoolPart P n).factorization = n.factorization.filter (fun p => p ∈ P) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (pool_factorization_filter_le P n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorization_primePoolFreePart (P : Finset ℕ) (n : ℕ) :
    (primePoolFreePart P n).factorization = n.factorization.filter (fun p => p ∉ P) := by
  rw [primePoolFreePart, Nat.factorization_div (primePoolPart_dvd P n), factorization_primePoolPart]
  ext p
  by_cases hp : p ∈ P <;> simp [hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_mem_factoredNumbers (P : Finset ℕ) (n : ℕ) :
    primePoolPart P n ∈ Nat.factoredNumbers P := by
  apply Nat.mem_factoredNumbers_of_primeFactors_subset (primePoolPart_ne_zero P n)
  intro p hp
  rw [← Nat.support_factorization, factorization_primePoolPart, Finsupp.support_filter] at hp
  exact (mem_filter.mp hp).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_factoredNumbers_iff_primePoolFreePart_eq_one (P : Finset ℕ) (n : ℕ) :
    n ∈ Nat.factoredNumbers P ↔ primePoolFreePart P n = 1 := by
  constructor
  · intro hn
    have hn0 := Nat.ne_zero_of_mem_factoredNumbers hn
    have hsupport := Nat.primeFactors_subset_of_mem_factoredNumbers hn
    have hf : n.factorization.filter (fun p => p ∈ P) = n.factorization := by
      apply (Finsupp.filter_eq_self_iff _ _).mpr
      intro p hp
      exact hsupport (Finsupp.mem_support_iff.mpr hp)
    have heq : primePoolPart P n = n := by
      rw [primePoolPart, hf, Nat.prod_factorization_pow_eq_self hn0]
    rw [primePoolFreePart, heq, Nat.div_self (Nat.pos_of_ne_zero hn0)]
  · intro hn
    have heq := primePoolPart_mul_primePoolFreePart P n
    rw [hn, mul_one] at heq
    exact heq ▸ primePoolPart_mem_factoredNumbers P n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_ne_zero (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    primePoolFreePart P n ≠ 0 := by
  intro h
  have heq := primePoolPart_mul_primePoolFreePart P n
  rw [h, mul_zero] at heq
  exact hn heq.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_primeFactors_disjoint (P : Finset ℕ) (n : ℕ) :
    Disjoint (primePoolFreePart P n).primeFactors P := by
  apply disjoint_left.mpr
  intro p hp hpP
  rw [← Nat.support_factorization, factorization_primePoolFreePart, Finsupp.support_filter] at hp
  exact (mem_filter.mp hp).2 hpP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_eq_prod (P : Finset ℕ) (n : ℕ) :
    primePoolPart P n = ∏ p ∈ P, p ^ n.factorization p := by
  unfold primePoolPart
  rw [Finsupp.prod_of_support_subset _ (s := P) (by
    intro p hp
    exact (mem_filter.mp hp).2) _ (by intros; simp)]
  apply prod_congr rfl
  intro p hp
  simp [hp]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseMixedStep {R : Type*} [Fintype R] [DecidableEq R]
    (isVisit atgt asrc : Bool) (htgt hsrc : R) (η β : ℝ)
    (z w : GhostPhaseState R) : ℝ :=
  if isVisit then ghostPhaseVisit atgt htgt η β z w
  else ghostPhaseEdge atgt asrc htgt hsrc β z w
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteChronologicalPrefix {X 𝕜 : Type*} [CommMonoid 𝕜]
    (K : ℕ → X → X → 𝕜) (f : X → 𝕜) (n : ℕ) (x : Fin (n + 1) → X) : 𝕜 :=
  f (x 0) * ∏ j : Fin n, K j.val (x j.succ) (x j.castSucc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_chronological_prefix_snoc {X 𝕜 : Type*} [CommMonoid 𝕜]
    (K : ℕ → X → X → 𝕜) (f : X → 𝕜) (n : ℕ)
    (x : Fin (n + 1) → X) (z : X) :
    finiteChronologicalPrefix K f (n + 1) (Fin.snoc x z) =
      K n z (x (Fin.last n)) * finiteChronologicalPrefix K f n x := by
  unfold finiteChronologicalPrefix
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc,
    Fin.val_last, Fin.succ_last, Fin.snoc_last]
  have hzero : (Fin.snoc (α := fun _ : Fin (n + 2) => X) x z) 0 = x 0 := by
    exact Fin.snoc_castSucc (α := fun _ : Fin (n + 2) => X) z x 0
  rw [hzero]
  ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_chronological_trace_expansion {X 𝕜 : Type*}
    [Fintype X] [CommSemiring 𝕜]
    (K : ℕ → X → X → 𝕜) (f q : X → 𝕜) (n : ℕ) :
    (∑ x : Fin (n + 1) → X, q (x (Fin.last n)) * finiteChronologicalPrefix K f n x) =
      ∑ z, q z * finitePathAction K f n z := by
  classical
  induction n generalizing q with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 1 => X)).sum_comp]
    simp [finiteChronologicalPrefix, finitePathAction, Fin.snocEquiv,
      Fin.snoc_zero, Fintype.sum_prod_type, Fintype.prod_empty]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => X)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.snocEquiv, Equiv.coe_fn_mk,
      Fin.snoc_last, finite_chronological_prefix_snoc]
    simp_rw [← mul_assoc, mul_assoc (q _) (K n _ _) _, ← mul_sum, ih]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteAlternatingKernel {X 𝕜 : Type*}
    (G E : ℕ → X → X → 𝕜) (j : ℕ) : X → X → 𝕜 :=
  if j % 2 = 0 then G (j / 2) else E (j / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_kernel_even {X 𝕜 : Type*}
    (G E : ℕ → X → X → 𝕜) (j : ℕ) :
    finiteAlternatingKernel G E (2 * j) = G j := by
  simp [finiteAlternatingKernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_kernel_odd {X 𝕜 : Type*}
    (G E : ℕ → X → X → 𝕜) (j : ℕ) :
    finiteAlternatingKernel G E (2 * j + 1) = E j := by
  simp [finiteAlternatingKernel, Nat.add_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_action {X 𝕜 : Type*} [Fintype X] [CommSemiring 𝕜]
    (G E : ℕ → X → X → 𝕜) (f : X → 𝕜) (n : ℕ) (x : X) :
    finitePathAction (finiteAlternatingKernel G E) f (2 * n + 1) x =
      finitePathAction (fun j x y => ∑ z, G (j + 1) x z * E j z y)
        (fun x => ∑ y, G 0 x y * f y) n x := by
  induction n generalizing x with
  | zero => simp [finitePathAction, finiteAlternatingKernel]
  | succ n ih =>
    have hstep (y : X) :
        finitePathAction (finiteAlternatingKernel G E) f (2 * n + 1 + 1) y =
          ∑ z, E n y z * finitePathAction
            (fun j x y => ∑ z, G (j + 1) x z * E j z y)
            (fun x => ∑ y, G 0 x y * f y) n z := by
      rw [finitePathAction, finite_alternating_kernel_odd]
      simp only [ih]
    have hn : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
    rw [hn, finitePathAction]
    have he : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [show finiteAlternatingKernel G E (2 * n + 1 + 1) = G (n + 1) by
      rw [he, finite_alternating_kernel_even]]
    simp_rw [hstep]
    rw [finitePathAction]
    simp only [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseFiniteTraceWeight {R : Type*} [Fintype R] [DecidableEq R]
    (isVisit atgt asrc : ℕ → Bool) (htgt hsrc : ℕ → R) (η β : ℕ → ℝ)
    (a0 : Bool) (β0 : ℝ) (an : Bool) {n : ℕ}
    (x : Fin (n + 1) → GhostPhaseState R) : ℝ :=
  ghostPhaseInitial a0 β0 (x 0) *
    (∏ j : Fin n, ghostPhaseMixedStep (isVisit j) (atgt j) (asrc j)
      (htgt j) (hsrc j) (η j) (β j) (x j.succ) (x j.castSucc)) *
    ghostPhaseTerminal an (x (Fin.last n))
end
section
open Finset
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostChoiceFinsetEquiv {I : Type*} [Fintype I] [DecidableEq I] :
    (I → Bool) ≃ Finset I where
  toFun c := univ.filter (fun i => c i = true)
  invFun S i := decide (i ∈ S)
  left_inv c := by funext i; simp
  right_inv S := by ext i; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_choice_sum_subsets {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (y u : (i : I) → X i) (r w : I → ℝ)
    (Q : Finset I) (hw : ∀ i, i ∉ Q → w i = 0)
    (F : ((i : I) → X i) → ℝ) :
    (∑ c : I → Bool, (∏ i, if c i then w i else r i) *
      F (fun i => if c i then u i else y i)) =
      ∑ S ∈ Q.powerset, (∏ i, if i ∈ S then w i else r i) *
        F (fun i => if i ∈ S then u i else y i) := by
  classical
  have he := ghostChoiceFinsetEquiv.symm.sum_comp
    (fun c : I → Bool => (∏ i, if c i then w i else r i) *
      F (fun i => if c i then u i else y i))
  have hall : (∑ c : I → Bool, (∏ i, if c i then w i else r i) *
      F (fun i => if c i then u i else y i)) =
      ∑ S : Finset I, (∏ i, if i ∈ S then w i else r i) *
        F (fun i => if i ∈ S then u i else y i) := by
    simpa only [ghostChoiceFinsetEquiv, Equiv.symm_mk, Equiv.coe_fn_mk,
      decide_eq_true_eq] using he.symm
  rw [hall]
  symm
  apply sum_subset (subset_univ _)
  intro S hS hnot
  have hnot' : ¬ S ⊆ Q := by simpa only [mem_powerset] using hnot
  obtain ⟨i, hi, hiQ⟩ := not_subset.mp hnot'
  have hp : (∏ j, if j ∈ S then w j else r j) = 0 := by
    apply prod_eq_zero (mem_univ i)
    simp only [if_pos hi, hw i hiQ]
  rw [hp, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_sum_powerset_disjoint_union {I : Type*} [DecidableEq I]
    (D U : Finset I) (hDU : Disjoint D U) (F : Finset I → ℝ) :
    (∑ S ∈ (D ∪ U).powerset, F S) =
      ∑ A ∈ D.powerset, ∑ B ∈ U.powerset, F (A ∪ B) := by
  classical
  rw [← sum_product D.powerset U.powerset (fun p => F (p.1 ∪ p.2))]
  symm
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset (hp.1.trans subset_union_left) (hp.2.trans subset_union_right)
  · intro p hp q hq hpq
    simp only [mem_product, mem_powerset] at hp hq
    have hdis := disjoint_left.mp hDU
    apply Prod.ext <;> ext i
    · have hu : i ∈ p.1 ∪ p.2 ↔ i ∈ q.1 ∪ q.2 := by rw [hpq]
      simp only [mem_union] at hu
      constructor
      · intro hip
        rcases hu.mp (Or.inl hip) with hiq | hiq
        · exact hiq
        · exact (hdis (hp.1 hip) (hq.2 hiq)).elim
      · intro hiq
        rcases hu.mpr (Or.inl hiq) with hip | hip
        · exact hip
        · exact (hdis (hq.1 hiq) (hp.2 hip)).elim
    · have hu : i ∈ p.1 ∪ p.2 ↔ i ∈ q.1 ∪ q.2 := by rw [hpq]
      simp only [mem_union] at hu
      constructor
      · intro hip
        rcases hu.mp (Or.inr hip) with hiq | hiq
        · exact (hdis (hq.1 hiq) (hp.2 hip)).elim
        · exact hiq
      · intro hiq
        rcases hu.mpr (Or.inr hiq) with hip | hip
        · exact (hdis (hp.1 hip) (hq.2 hiq)).elim
        · exact hip
  · intro S hS
    have hsub := mem_powerset.mp hS
    refine ⟨(S ∩ D, S ∩ U), ?_, ?_⟩
    · simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, inter_subset_right⟩
    · ext i
      have hs : i ∈ S → i ∈ D ∨ i ∈ U := fun hi => mem_union.mp (hsub hi)
      simp only [mem_union, mem_inter]
      aesop
  · intro p hp
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostVisitDeaths {I : Type*} [Fintype I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (y : (i : I) → GhostPhaseState (R i)) : Finset I := by
  classical
  exact univ.filter (fun i => a i = false ∧ y i = some (some (some (h i))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostVisitBirths {I : Type*} [Fintype I]
    {R : I → Type*} (a : I → Bool) (y : (i : I) → GhostPhaseState (R i)) : Finset I := by
  classical
  exact univ.filter (fun i => a i = false ∧ y i = some none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_eligible_disjoint {I : Type*} [Fintype I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (y : (i : I) → GhostPhaseState (R i)) :
    Disjoint (ghostVisitDeaths a h y) (ghostVisitBirths a y) := by
  classical
  apply disjoint_left.mpr
  intro i hiD hiU
  simp only [ghostVisitDeaths, ghostVisitBirths, mem_filter, mem_univ, true_and] at hiD hiU
  rw [hiD.2] at hiU
  simp at hiU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_endpoint_zero_outside {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (η β ρ : I → ℝ)
    (y : (i : I) → GhostPhaseState (R i)) (i : I)
    (hi : i ∉ ghostVisitDeaths a h y ∪ ghostVisitBirths a y) :
    ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i) = 0 := by
  by_contra hn
  obtain ⟨ha, hy⟩ := ghost_phase_endpoint_weight_support (a i) (h i) (η i) (β i) (ρ i) (y i) hn
  apply hi
  simp only [ghostVisitDeaths, ghostVisitBirths, mem_union, mem_filter, mem_univ, true_and]
  rcases hy with hy | hy
  · exact Or.inr ⟨ha, hy⟩
  · exact Or.inl ⟨ha, hy⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostVisitBatchOutput {I : Type*} [DecidableEq I]
    {R : I → Type*} (h : (i : I) → R i) (y : (i : I) → GhostPhaseState (R i))
    (A B : Finset I) : (i : I) → GhostPhaseState (R i) :=
  fun i => if i ∈ A then some (some none)
    else if i ∈ B then some (some (some (h i))) else y i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_retain_valid {R : Type*} [DecidableEq R]
    (a : Bool) (h : R) (η ρ : ℝ) (y : GhostPhaseState R)
    (hy : y.isSome = !a) :
    ghostPhaseRetain a h η ρ y =
      if a = false ∧ y = some (some (some h)) then (1 - η) / ρ ^ 2 else 1 := by
  cases a <;> rcases y with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseRetain, ghostPhaseDampedVisit, ghostPhaseVisit,
      ghostFiniteKernel, ghostPhaseDiagonal, pow_two]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_retain_eq {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (η ρ : I → ℝ)
    (y : (i : I) → GhostPhaseState (R i)) (hy : ghostPhaseMask a y) (i : I) :
    ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i) =
      if i ∈ ghostVisitDeaths a h y then (1 - η i) / (ρ i) ^ 2 else 1 := by
  simpa only [ghostVisitDeaths, mem_filter, mem_univ, true_and] using
    ghost_phase_retain_valid (a i) (h i) (η i) (ρ i) (y i) (hy i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_batch_output_eq {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (y : (i : I) → GhostPhaseState (R i))
    (A B : Finset I) (hA : A ⊆ ghostVisitDeaths a h y) (hB : B ⊆ ghostVisitBirths a y) :
    (fun i => if i ∈ A ∪ B then ghostPhaseEndpoint (h i) (y i) else y i) =
      ghostVisitBatchOutput h y A B := by
  funext i
  by_cases hiA : i ∈ A
  · have hi := hA hiA
    simp only [ghostVisitDeaths, mem_filter, mem_univ, true_and] at hi
    simp [ghostVisitBatchOutput, hiA, hi.2, ghostPhaseEndpoint]
  · by_cases hiB : i ∈ B
    · have hi := hB hiB
      simp only [ghostVisitBirths, mem_filter, mem_univ, true_and] at hi
      simp [ghostVisitBatchOutput, hiA, hiB, hi.2, ghostPhaseEndpoint]
    · simp [ghostVisitBatchOutput, hiA, hiB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostVisitBatchWeight {I : Type*} [DecidableEq I]
    (D A B : Finset I) (η β ρ : I → ℝ) : ℝ :=
  (∏ i ∈ A, -η i / ρ i) * (∏ i ∈ D \ A, (1 - η i) / (ρ i) ^ 2) *
    ∏ i ∈ B, -β i * η i / ρ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_batch_weight_eq {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (η β ρ : I → ℝ)
    (y : (i : I) → GhostPhaseState (R i)) (hy : ghostPhaseMask a y)
    (A B : Finset I) (hA : A ⊆ ghostVisitDeaths a h y) (hB : B ⊆ ghostVisitBirths a y) :
    (∏ i, if i ∈ A ∪ B then ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i)
      else ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i)) =
      ghostVisitBatchWeight (ghostVisitDeaths a h y) A B η β ρ := by
  classical
  have hdis := disjoint_left.mp (ghost_visit_eligible_disjoint a h y)
  have hp (i : I) :
      (if i ∈ A ∪ B then ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i)
        else ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i)) =
      (if i ∈ A then -η i / ρ i else 1) *
        (if i ∈ ghostVisitDeaths a h y \ A then (1 - η i) / (ρ i) ^ 2 else 1) *
        (if i ∈ B then -β i * η i / ρ i else 1) := by
    by_cases hiA : i ∈ A
    · have hiD := hA hiA
      have hiB : i ∉ B := fun hi => hdis hiD (hB hi)
      have hi := hiD
      simp only [ghostVisitDeaths, mem_filter, mem_univ, true_and] at hi
      simp [hiA, hiB, hi.1, hi.2, ghostPhaseEndpointWeight]
    · by_cases hiB : i ∈ B
      · have hiU := hB hiB
        have hiD : i ∉ ghostVisitDeaths a h y := fun hi => hdis hi hiU
        have hi := hiU
        simp only [ghostVisitBirths, mem_filter, mem_univ, true_and] at hi
        simp [hiA, hiB, hiD, hi.1, hi.2, ghostPhaseEndpointWeight]
      · simp [hiA, hiB, ghost_visit_retain_eq a h η ρ y hy i]
  simp_rw [hp]
  simp only [prod_mul_distrib, Fintype.prod_ite_mem, ghostVisitBatchWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_transition_batches {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (a : I → Bool) (h : (i : I) → R i) (η β ρ : I → ℝ)
    (y : (i : I) → GhostPhaseState (R i)) (hy : ghostPhaseMask a y)
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ x, (∏ i, ghostPhaseDampedVisit (a i) (h i) (η i) (β i) (ρ i) (x i) (y i)) * F x) =
      ∑ A ∈ (ghostVisitDeaths a h y).powerset,
        ∑ B ∈ (ghostVisitBirths a y).powerset,
          ghostVisitBatchWeight (ghostVisitDeaths a h y) A B η β ρ *
            F (ghostVisitBatchOutput h y A B) := by
  classical
  rw [ghost_phase_tensor_visit_choices]
  rw [ghost_choice_sum_subsets y (fun i => ghostPhaseEndpoint (h i) (y i))
    (fun i => ghostPhaseRetain (a i) (h i) (η i) (ρ i) (y i))
    (fun i => ghostPhaseEndpointWeight (a i) (h i) (η i) (β i) (ρ i) (y i))
    (ghostVisitDeaths a h y ∪ ghostVisitBirths a y)
    (ghost_visit_endpoint_zero_outside a h η β ρ y) F]
  rw [ghost_sum_powerset_disjoint_union _ _ (ghost_visit_eligible_disjoint a h y)]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  rw [ghost_visit_batch_weight_eq a h η β ρ y hy A B (mem_powerset.mp hA) (mem_powerset.mp hB),
    ghost_visit_batch_output_eq a h y A B (mem_powerset.mp hA) (mem_powerset.mp hB)]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseEdgeBaseTarget {R : Type*} (atgt asrc : Bool)
    (w : GhostPhaseState R) : GhostPhaseState R :=
  match atgt, asrc with
  | true, _ => none
  | false, true => some (some none)
  | false, false => w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseEdgeStoreTarget {R : Type*} (hsrc : R) : GhostPhaseState R :=
  some (some (some hsrc))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseEdgeBaseWeight {R : Type*} [DecidableEq R]
    (atgt asrc : Bool) (htgt hsrc : R) (β ρtgt ρsrc : ℝ)
    (w : GhostPhaseState R) : ℝ :=
  match atgt, asrc, w with
  | true, true, none => if hsrc = htgt then 1 else 0
  | false, true, none => 1
  | true, false, some c => ghostActiveInput htgt β c * ghostPhaseDiagonal hsrc ρsrc (some c)
  | false, false, some c =>
      ghostPhaseDiagonal htgt ρtgt (some c) * ghostPhaseDiagonal hsrc ρsrc (some c)
  | _, _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseEdgeStoreWeight {R : Type*} [DecidableEq R]
    (atgt asrc : Bool) (htgt hsrc : R) (ρtgt : ℝ) (w : GhostPhaseState R) : ℝ :=
  match atgt, asrc, w with
  | false, true, none => if hsrc = htgt then ρtgt else 1
  | _, _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_edge_sparse {R : Type*} [Fintype R] [DecidableEq R]
    (atgt asrc : Bool) (htgt hsrc : R) (β ρtgt ρsrc : ℝ)
    (z w : GhostPhaseState R) :
    ghostPhaseDampedEdge atgt asrc htgt hsrc β ρtgt ρsrc z w =
      ghostPhaseEdgeBaseWeight atgt asrc htgt hsrc β ρtgt ρsrc w *
        (if z = ghostPhaseEdgeBaseTarget atgt asrc w then 1 else 0) +
      ghostPhaseEdgeStoreWeight atgt asrc htgt hsrc ρtgt w *
        (if z = ghostPhaseEdgeStoreTarget hsrc then 1 else 0) := by
  cases atgt <;> cases asrc <;>
    rcases z with _ | (_ | (_ | r)) <;> rcases w with _ | (_ | (_ | s)) <;>
      simp [ghostPhaseDampedEdge, ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter,
        ghostActiveInput, ghostActiveOutput, ghostPhaseDiagonal,
        ghostPhaseEdgeBaseWeight, ghostPhaseEdgeStoreWeight,
        ghostPhaseEdgeBaseTarget, ghostPhaseEdgeStoreTarget]
  all_goals split <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_edge_store_supported {R : Type*} [DecidableEq R]
    (atgt asrc : Bool) (htgt hsrc : R) (ρtgt : ℝ) (w : GhostPhaseState R)
    (hn : ghostPhaseEdgeStoreWeight atgt asrc htgt hsrc ρtgt w ≠ 0) :
    atgt = false ∧ asrc = true ∧ w = none := by
  cases atgt <;> cases asrc <;> cases w <;> simp_all [ghostPhaseEdgeStoreWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_tensor_edge_action_expansion {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (atgt asrc : I → Bool) (htgt hsrc : (i : I) → R i) (β ρtgt ρsrc : I → ℝ)
    (w : (i : I) → GhostPhaseState (R i))
    (F : ((i : I) → GhostPhaseState (R i)) → ℝ) :
    (∑ z : (i : I) → GhostPhaseState (R i),
      (∏ i, ghostPhaseDampedEdge (atgt i) (asrc i) (htgt i) (hsrc i)
        (β i) (ρtgt i) (ρsrc i) (z i) (w i)) * F z) =
      ∑ c : I → Bool,
        (∏ i, if c i then ghostPhaseEdgeStoreWeight (atgt i) (asrc i) (htgt i) (hsrc i)
            (ρtgt i) (w i)
          else ghostPhaseEdgeBaseWeight (atgt i) (asrc i) (htgt i) (hsrc i)
            (β i) (ρtgt i) (ρsrc i) (w i)) *
        F (fun i => if c i then ghostPhaseEdgeStoreTarget (hsrc i)
          else ghostPhaseEdgeBaseTarget (atgt i) (asrc i) (w i)) := by
  simp_rw [ghost_phase_damped_edge_sparse]
  exact finite_binary_kernel_expansion
    (fun i => ghostPhaseEdgeBaseTarget (atgt i) (asrc i) (w i))
    (fun i => ghostPhaseEdgeStoreTarget (hsrc i))
    (fun i => ghostPhaseEdgeBaseWeight (atgt i) (asrc i) (htgt i) (hsrc i)
      (β i) (ρtgt i) (ρsrc i) (w i))
    (fun i => ghostPhaseEdgeStoreWeight (atgt i) (asrc i) (htgt i) (hsrc i)
      (ρtgt i) (w i)) F
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def distinctPromotionEmbedding {S J P : Type*}
    (f : J → P) (t : S → P) (ht : Function.Injective t)
    (hin : ∀ s, ∃ j, f j = t s) : S ↪ J where
  toFun s := Classical.choose (hin s)
  inj' := by
    intro s r hsr
    apply ht
    exact (Classical.choose_spec (hin s)).symm.trans
      ((congrArg f hsr).trans (Classical.choose_spec (hin r)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_promotion_embedding_spec {S J P : Type*}
    (f : J → P) (t : S → P) (ht : Function.Injective t)
    (hin : ∀ s, ∃ j, f j = t s) (s : S) :
    f (distinctPromotionEmbedding f t ht hin s) = t s :=
  Classical.choose_spec (hin s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_promotion_embedding_unique {S J P : Type*}
    (f : J → P) (t : S → P) (hf : Function.Injective f) (ht : Function.Injective t)
    (hin : ∀ s, ∃ j, f j = t s) (e : S ↪ J)
    (he : ∀ s, f (e s) = t s) : e = distinctPromotionEmbedding f t ht hin := by
  ext s
  exact hf ((he s).trans (distinct_promotion_embedding_spec f t ht hin s).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def matchingPromotionEmbeddings {S J P : Type*}
    [Fintype S] [Fintype J] (f : J → P) (t : S → P) : Finset (S ↪ J) := by
  classical
  exact univ.filter (fun e => ∀ s, f (e s) = t s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matching_promotion_embeddings_eq_singleton {S J P : Type*}
    [Fintype S] [Fintype J]
    (f : J → P) (t : S → P) (hf : Function.Injective f) (ht : Function.Injective t)
    (hin : ∀ s, ∃ j, f j = t s) :
    matchingPromotionEmbeddings f t = {distinctPromotionEmbedding f t ht hin} := by
  classical
  ext e
  simp only [matchingPromotionEmbeddings, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact distinct_promotion_embedding_unique f t hf ht hin e
  · intro he
    rw [he]
    exact distinct_promotion_embedding_spec f t ht hin
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestAffectedOperations {n : ℕ} {Op : Type*}
    (code : BirthForestCode n) (operation : Fin n → Op) : Finset Op :=
  (birthForestTouched code).image operation
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestAffectedOperations_card_le {n : ℕ} {Op : Type*}
    (code : BirthForestCode n) (operation : Fin n → Op) :
    (birthForestAffectedOperations code operation).card ≤ 2 * birthForestRank code :=
  card_image_le.trans (birthForestTouched_card_le code)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestOperationMultiplier {n : ℕ} {Op : Type*}
    (code : BirthForestCode n) (operation : Fin n → Op)
    (θ : (Fin n × Fin n) → ℝ) (performed : Fin n → Prop)
    (f : Fin n → ℤ) (o : Op) : ℂ :=
  ∏ j ∈ univ.filter (fun j => operation j = o),
    if j ∈ birthForestTouched code → performed j then
      physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) else 0
section
variable
  {n : ℕ}
  {Op : Type*}
  (code : BirthForestCode n)
  (operation : Fin n → Op)
  (θ : (Fin n × Fin n) → ℝ)
  (performed : Fin n → Prop)
  (f : Fin n → ℤ)
  (o : Op)
include n Op code operation θ performed f o
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestOperationMultiplier_norm_le_one  :
    ‖birthForestOperationMultiplier code operation θ performed f o‖ ≤ 1 := by
  unfold birthForestOperationMultiplier
  rw [norm_prod]
  apply prod_le_one₀ (fun j _ => norm_nonneg _)
  intro j _
  split_ifs
  · rw [physicalReturnPhase_norm]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestOperationMultiplier_eq_one
    (ho : o ∉ birthForestAffectedOperations code operation) :
    birthForestOperationMultiplier code operation θ performed f o = 1 := by
  apply prod_eq_one
  intro j hj
  have heq : operation j = o := (mem_filter.mp hj).2
  have hjnot : j ∉ birthForestTouched code := by
    intro h
    exact ho (mem_image.mpr ⟨j, h, heq⟩)
  rw [if_pos (fun h => False.elim (hjnot h))]
  exact birth_forest_phase_eq_one_of_not_touched code θ f j hjnot
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestOperationMultiplier_product {n : ℕ} {Op : Type*} [Fintype Op]
    (code : BirthForestCode n) (operation : Fin n → Op)
    (θ : (Fin n × Fin n) → ℝ) (performed : Fin n → Prop)
    (f : Fin n → ℤ) :
    (∏ o : Op, birthForestOperationMultiplier code operation θ performed f o) =
      if ∀ j ∈ birthForestTouched code, performed j then
        ∏ j : Fin n, physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) else 0 := by
  classical
  unfold birthForestOperationMultiplier
  rw [prod_fiberwise univ operation (fun j =>
    if j ∈ birthForestTouched code → performed j then
      physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) else 0)]
  rw [Fintype.prod_ite_zero]
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestTouched_performed_iff {n : ℕ}
    (code : BirthForestCode n) (performed : Fin n → Prop) :
    (∀ j ∈ birthForestTouched code, performed j) ↔
      ∀ e ∈ birthForestEdges code, performed e.1 ∧ performed e.2 := by
  constructor
  · intro h e he
    exact ⟨h e.1 (mem_union.mpr (Or.inl (mem_image.mpr ⟨e, he, rfl⟩))),
      h e.2 (mem_union.mpr (Or.inr (mem_image.mpr ⟨e, he, rfl⟩)))⟩
  · intro h j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      exact (h e he).1
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      exact (h e he).2
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem edge_scalar_product_eq {N : ℕ} (bad : Finset (Fin N)) {q A : ℝ} (hq : q ≠ 0) :
    (∏ j : Fin N, if j ∈ bad then A else q) = q ^ N * (A / q) ^ bad.card := by
  have hp (j : Fin N) : (if j ∈ bad then A else q) =
      q * (if j ∈ bad then A / q else 1) := by
    split_ifs <;> field_simp
  simp_rw [hp]
  rw [prod_mul_distrib, prod_ite]
  simp [div_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthForestAffectedEdges {n N : ℕ} (code : BirthForestCode n)
    (edgeOf : Fin n → Option (Fin N)) : Finset (Fin N) :=
  (birthForestTouched code).biUnion (fun j => (edgeOf j).toFinset)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_birthForestAffectedEdges {n N : ℕ} (code : BirthForestCode n)
    (edgeOf : Fin n → Option (Fin N)) (e : Fin N) :
    e ∈ birthForestAffectedEdges code edgeOf ↔
      ∃ j ∈ birthForestTouched code, edgeOf j = some e := by
  simp [birthForestAffectedEdges, Option.mem_toFinset]
end
section
open Finset Classical MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthFourierIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthFourierIntervalMeasure_probability :
    IsProbabilityMeasure birthFourierIntervalMeasure := by
  constructor
  simp [birthFourierIntervalMeasure, Set.univ_inter, Real.volume_Ioc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def birthFourierCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => birthFourierIntervalMeasure)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthFourierCubeMeasure_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (birthFourierCubeMeasure ι) := by
  let _ : IsProbabilityMeasure birthFourierIntervalMeasure := birthFourierIntervalMeasure_probability
  unfold birthFourierCubeMeasure
  infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_interval_phase_integrable (h : ℤ) :
    Integrable (fun t => physicalReturnPhase t h) birthFourierIntervalMeasure := by
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (physicalReturnPhase_intervalIntegrable h 0 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_interval_phase_integral (h : ℤ) :
    (∫ t, physicalReturnPhase t h ∂birthFourierIntervalMeasure) = if h = 0 then 1 else 0 := by
  change (∫ t in Set.Ioc (0 : ℝ) 1, physicalReturnPhase t h) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), physicalReturnPhase_integral]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_cube_phase_integrable {ι : Type*} [Fintype ι] (h : ι → ℤ) :
    Integrable (fun θ : ι → ℝ => ∏ i, physicalReturnPhase (θ i) (h i))
      (birthFourierCubeMeasure ι) := by
  let _ : IsProbabilityMeasure birthFourierIntervalMeasure := birthFourierIntervalMeasure_probability
  exact Integrable.fintype_prod (fun i => birth_fourier_interval_phase_integrable (h i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_cube_phase_integral {ι : Type*} [Fintype ι] (h : ι → ℤ) :
    (∫ θ : ι → ℝ, ∏ i, physicalReturnPhase (θ i) (h i) ∂birthFourierCubeMeasure ι) =
      if ∀ i, h i = 0 then 1 else 0 := by
  let _ : IsProbabilityMeasure birthFourierIntervalMeasure := birthFourierIntervalMeasure_probability
  unfold birthFourierCubeMeasure
  rw [integral_fintype_prod_eq_prod (fun (i : ι) (t : ℝ) => physicalReturnPhase t (h i))]
  simp_rw [birth_fourier_interval_phase_integral]
  exact Fintype.prod_boole
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_finite_sum_integral {Ω ι : Type*} [Fintype ι]
    (paths : Finset Ω) (w : Ω → ℂ) (h : Ω → ι → ℤ) :
    (∫ θ : ι → ℝ, ∑ ω ∈ paths, w ω * ∏ i, physicalReturnPhase (θ i) (h ω i)
      ∂birthFourierCubeMeasure ι) =
      ∑ ω ∈ paths, if ∀ i, h ω i = 0 then w ω else 0 := by
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro ω _
    rw [integral_const_mul, birth_fourier_cube_phase_integral]
    split_ifs <;> simp
  · intro ω _
    exact (birth_fourier_cube_phase_integrable (h ω)).const_mul (w ω)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestEdgeDifference {n : ℕ} (code : BirthForestCode n)
    (f : Fin n → ℤ) (e : Fin n × Fin n) : ℤ :=
  if e ∈ birthForestEdges code then f e.2 - f e.1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestEdgeDifference_zero_iff {n : ℕ} (code : BirthForestCode n)
    (f : Fin n → ℤ) :
    (∀ e, birthForestEdgeDifference code f e = 0) ↔
      ∀ e ∈ birthForestEdges code, f e.2 = f e.1 := by
  constructor
  · intro h e he
    simpa only [birthForestEdgeDifference, if_pos he, sub_eq_zero] using h e
  · intro h e
    by_cases he : e ∈ birthForestEdges code
    · simp only [birthForestEdgeDifference, if_pos he, h e he, sub_self]
    · simp only [birthForestEdgeDifference, if_neg he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestEdgeDifference_phase_product {n : ℕ} (code : BirthForestCode n)
    (f : Fin n → ℤ) (θ : (Fin n × Fin n) → ℝ) :
    (∏ e, physicalReturnPhase (θ e) (birthForestEdgeDifference code f e)) =
      ∏ j, physicalReturnPhase (birthForestLocalFrequency code θ j) (f j) := by
  calc
    _ = ∏ e ∈ birthForestEdges code, physicalReturnPhase (θ e) (f e.2 - f e.1) := by
      simp only [birthForestEdgeDifference, apply_ite, physicalReturnPhase_zero, prod_ite_mem_eq]
    _ = _ := birth_forest_phases_eq_local_phases code θ f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCompatible_iff_touched_equalities {n : ℕ}
    (code : BirthForestCode n) (performed : Fin n → Prop) (f : Fin n → ℤ) :
    birthForestCompatible performed f code ↔
      (∀ j ∈ birthForestTouched code, performed j) ∧
        ∀ e ∈ birthForestEdges code, f e.2 = f e.1 := by
  rw [birthForestCompatible_iff_edges, birthForestTouched_performed_iff]
  constructor
  · intro h
    exact ⟨fun e he => ⟨(h e.1 e.2 he).1, (h e.1 e.2 he).2.1⟩,
      fun e he => (h e.1 e.2 he).2.2.symm⟩
  · rintro ⟨hp, hf⟩ i j hij
    exact ⟨(hp (i, j) hij).1, (hp (i, j) hij).2, (hf (i, j) hij).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestPathSum_fourier_integral {Ω : Type*} {n : ℕ}
    (paths : Finset Ω) (w : Ω → ℂ) (performed : Ω → Fin n → Prop)
    (f : Ω → Fin n → ℤ) (code : BirthForestCode n) :
    (∫ θ : (Fin n × Fin n) → ℝ,
      ∑ ω ∈ paths, if ∀ j ∈ birthForestTouched code, performed ω j then
        w ω * ∏ j, physicalReturnPhase (birthForestLocalFrequency code θ j) (f ω j) else 0
      ∂birthFourierCubeMeasure (Fin n × Fin n)) =
      birthForestPathSum paths w performed f code := by
  let w' : Ω → ℂ := fun ω =>
    if ∀ j ∈ birthForestTouched code, performed ω j then w ω else 0
  have hphase : ∀ θ, (∑ ω ∈ paths, w' ω *
      ∏ e, physicalReturnPhase (θ e) (birthForestEdgeDifference code (f ω) e)) =
      ∑ ω ∈ paths, if ∀ j ∈ birthForestTouched code, performed ω j then
        w ω * ∏ j, physicalReturnPhase (birthForestLocalFrequency code θ j) (f ω j) else 0 := by
    intro θ
    apply sum_congr rfl
    intro ω _
    rw [birthForestEdgeDifference_phase_product]
    simp only [w', ite_mul, zero_mul]
  rw [← show (fun θ => ∑ ω ∈ paths, w' ω *
      ∏ e, physicalReturnPhase (θ e) (birthForestEdgeDifference code (f ω) e)) =
      (fun θ => ∑ ω ∈ paths, if ∀ j ∈ birthForestTouched code, performed ω j then
        w ω * ∏ j, physicalReturnPhase (birthForestLocalFrequency code θ j) (f ω j) else 0)
      from funext hphase]
  rw [birth_fourier_finite_sum_integral]
  unfold birthForestPathSum
  apply sum_congr rfl
  intro ω _
  by_cases hp : ∀ j ∈ birthForestTouched code, performed ω j
  · by_cases he : ∀ e ∈ birthForestEdges code, f ω e.2 = f ω e.1
    · have hc := (birthForestCompatible_iff_touched_equalities code (performed ω) (f ω)).mpr ⟨hp, he⟩
      have hz := (birthForestEdgeDifference_zero_iff code (f ω)).mpr he
      simp only [if_pos hz, if_pos hc, w', if_pos hp]
    · have hc : ¬ birthForestCompatible (performed ω) (f ω) code :=
        fun hc => he ((birthForestCompatible_iff_touched_equalities code (performed ω) (f ω)).mp hc).2
      have hz : ¬ ∀ e, birthForestEdgeDifference code (f ω) e = 0 :=
        fun hz => he ((birthForestEdgeDifference_zero_iff code (f ω)).mp hz)
      simp only [if_neg hz, if_neg hc]
  · have hc : ¬ birthForestCompatible (performed ω) (f ω) code :=
      fun hc => hp ((birthForestCompatible_iff_touched_equalities code (performed ω) (f ω)).mp hc).1
    simp only [w', if_neg hp, hc, if_false, ite_self]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_birthForestRank_head (n r₀ : ℕ) (B : ℕ → ℝ) :
    (∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => birthForestRank code < r₀), B (birthForestRank code)) =
      ∑ r ∈ range r₀, (birthForestCodesOfRank n r).card * B r := by
  have hmem : ∀ code ∈ (univ : Finset (BirthForestCode n)).filter
      (fun code => birthForestRank code < r₀), birthForestRank code ∈ range r₀ := by
    intro code hc
    exact mem_range.mpr (mem_filter.mp hc).2
  rw [← sum_fiberwise_of_maps_to' hmem B]
  apply sum_congr rfl
  intro r hr
  have he : ((univ : Finset (BirthForestCode n)).filter
      (fun code => birthForestRank code < r₀)).filter (fun code => birthForestRank code = r) =
      birthForestCodesOfRank n r := by
    ext code
    simp only [mem_filter, mem_univ, true_and, birthForestCodesOfRank]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.mp hr, h⟩⟩
  rw [he, sum_const, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForest_rank_head_norm_le {n : ℕ} (F : BirthForestCode n → ℂ)
    (r₀ : ℕ) (B : ℕ → ℝ) (hB : ∀ r ∈ range r₀, 0 ≤ B r)
    (hF : ∀ code, birthForestRank code < r₀ → ‖F code‖ ≤ B (birthForestRank code)) :
    ‖∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => birthForestRank code < r₀),
      (-1 : ℂ) ^ birthForestRank code * F code‖ ≤
      ∑ r ∈ range r₀, (n : ℝ) ^ (2 * r) * B r := by
  calc
    _ ≤ ∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => birthForestRank code < r₀), ‖F code‖ := by
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        using norm_sum_le ((univ : Finset (BirthForestCode n)).filter
          (fun code => birthForestRank code < r₀))
          (fun code => (-1 : ℂ) ^ birthForestRank code * F code)
    _ ≤ ∑ code ∈ (univ : Finset (BirthForestCode n)).filter
        (fun code => birthForestRank code < r₀), B (birthForestRank code) :=
      sum_le_sum (fun code hc => hF code (mem_filter.mp hc).2)
    _ = ∑ r ∈ range r₀, (birthForestCodesOfRank n r).card * B r :=
      sum_birthForestRank_head n r₀ B
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right _ (hB r hr)
      exact_mod_cast birthForestCodesOfRank_card_le_pow n r
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalFirstMarks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) : Finset ℕ :=
  univ.map (Function.Embedding.inl.trans (physicalGroupMarkEmbedding labels g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalLastMarks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) : Finset ℕ :=
  univ.map (Function.Embedding.inr.trans (physicalGroupMarkEmbedding labels g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_first_marks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) (p : ℕ) :
    p ∈ physicalFirstMarks labels g ↔ ∃ j : Fin J, (labels g (Sum.inl j)).val = p := by
  simp only [physicalFirstMarks, mem_map, mem_univ, true_and]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_last_marks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) (p : ℕ) :
    p ∈ physicalLastMarks labels g ↔ ∃ j : Fin ell, (labels g (Sum.inr j)).val = p := by
  simp only [physicalLastMarks, mem_map, mem_univ, true_and]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_sdiff_last {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) :
    physicalGroupMarks labels g \ physicalLastMarks labels g = physicalFirstMarks labels g := by
  ext p
  rw [mem_sdiff, mem_physical_group_marks, mem_physical_first_marks]
  constructor
  · rintro ⟨⟨s, hs⟩, hnot⟩
    cases s with
    | inl j => exact ⟨j, hs⟩
    | inr j => exact False.elim (hnot ((mem_physical_last_marks labels g p).mpr ⟨j, hs⟩))
  · rintro ⟨j, hj⟩
    refine ⟨⟨Sum.inl j, hj⟩, ?_⟩
    intro hp
    obtain ⟨k, hk⟩ := (mem_physical_last_marks labels g p).mp hp
    have he : Sum.inl j = Sum.inr k := (labels g).injective (Subtype.ext (hj.trans hk.symm))
    cases he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_groupD_eq_first_product {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (labels : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P C) (g : G) (hC : C g = ∅) :
    physicalGroupD C labels aux g = ∏ p ∈ physicalFirstMarks labels g, p := by
  let : IsEmpty ↥(C g) := ⟨fun j => by simpa only [hC, notMem_empty] using j.property⟩
  have haux : (∏ j : C g, (aux g j).val) = 1 := by simp
  rw [physicalGroupD, haux, mul_one]
  simp [hC, physicalFirstMarks, physicalGroupMarkEmbedding]
end
section
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gram_norm_sum_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ι → ℂ) (u : ι → E) :
    ‖∑ i, c i • u i‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := by
  have htriangle : ‖∑ i, c i • u i‖ ≤ ∑ i, ‖c i‖ * ‖u i‖ := by
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => c i • u i)
  exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖u i‖))
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_quadratic_gram_bound {ι : Type*} [Fintype ι]
    (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hpos : ∀ f : E, 0 ≤ (inner ℂ f (T f)).re) (c : ι → ℂ) (u : ι → E) :
    (inner ℂ (∑ i, c i • u i) (T (∑ i, c i • u i))).re ≤
      (∑ i, ‖c i‖ ^ 2) * ∑ i, (inner ℂ (u i) (T (u i))).re := by
  have hsplit (v : E) : (inner ℂ v (T v)).re =
      ∑ j, ‖inner ℂ (hT.eigenvectorBasis rfl j) v‖ ^ 2 * hT.eigenvalues rfl j := by
    simpa only [pow_one] using spectral_moment_eq_sum T hT 1 v
  have hl (j : Fin (Module.finrank ℂ E)) : 0 ≤ hT.eigenvalues rfl j :=
    eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues rfl j) hpos
  have hcoord (j : Fin (Module.finrank ℂ E)) :
      ‖inner ℂ (hT.eigenvectorBasis rfl j) (∑ i, c i • u i)‖ ^ 2 ≤
      (∑ i, ‖c i‖ ^ 2) * ∑ i, ‖inner ℂ (hT.eigenvectorBasis rfl j) (u i)‖ ^ 2 := by
    simpa only [inner_sum, inner_smul_right, smul_eq_mul] using
      finite_gram_norm_sum_sq c (fun i => inner ℂ (hT.eigenvectorBasis rfl j) (u i))
  rw [hsplit]
  calc
    _ ≤ ∑ j, ((∑ i, ‖c i‖ ^ 2) *
        ∑ i, ‖inner ℂ (hT.eigenvectorBasis rfl j) (u i)‖ ^ 2) *
          hT.eigenvalues rfl j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcoord j) (hl j))
    _ = (∑ i, ‖c i‖ ^ 2) *
        ∑ i, ∑ j, ‖inner ℂ (hT.eigenvectorBasis rfl j) (u i)‖ ^ 2 *
          hT.eigenvalues rfl j := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp only [← hsplit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gram_power_quadratic_bound {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℂ] E) (R : ℕ) (c : ι → ℂ) (u : ι → E) :
    (inner ℂ (∑ i, c i • u i) (((A * A.adjoint) ^ R) (∑ i, c i • u i))).re ≤
      (∑ i, ‖c i‖ ^ 2) *
        ∑ i, (inner ℂ (u i) (((A * A.adjoint) ^ R) (u i))).re := by
  have hsym : (A * A.adjoint).IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint A
  have hpos (v : E) : 0 ≤ (inner ℂ v ((A * A.adjoint) v)).re := by
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
  exact positive_quadratic_gram_bound ((A * A.adjoint) ^ R) (hsym.pow R)
    (positive_spectral_moment_nonneg (A * A.adjoint) hsym hpos R) c u
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def integerBlock (H j : ℤ) : Finset ℤ :=
  Finset.Ico (j * H) ((j + 1) * H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev integerBlockNear (H j x : ℤ) : Prop :=
  |x / H - j| ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def integerBlockMask {α E : Type*} [Zero E]
    (pos : α → ℤ) (H j : ℤ) (f : α → E) (x : α) : E :=
  if pos x / H = j then f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def integerBlockNearMask {α E : Type*} [Zero E]
    (pos : α → ℤ) (H j : ℤ) (f : α → E) (x : α) : E :=
  if integerBlockNear H j (pos x) then f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_integerBlock_iff {H j x : ℤ} (hH : 0 < H) :
    x ∈ integerBlock H j ↔ x / H = j := by
  rw [integerBlock, Finset.mem_Ico, Int.ediv_eq_iff_of_pos hH]
  rw [add_mul, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlock_card (H j : ℤ) :
    (integerBlock H j).card = H.toNat := by
  rw [integerBlock, Int.card_Ico]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlock_filter_card_le (s : Finset ℤ) {H j : ℤ} (hH : 0 < H) :
    (s.filter fun x => x / H = j).card ≤ H.toNat := by
  rw [← integerBlock_card H j]
  apply Finset.card_le_card
  intro x hx
  exact (mem_integerBlock_iff hH).mpr (Finset.mem_filter.mp hx).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlockNear_of_abs_sub_le {H x y : ℤ} (hH : 0 < H)
    (hxy : |x - y| ≤ H) : integerBlockNear H (x / H) y := by
  have habs := abs_le.mp hxy
  have hl := Int.ediv_le_ediv hH (show x - H ≤ y by omega)
  have hu := Int.ediv_le_ediv hH (show y ≤ x + H by omega)
  rw [Int.sub_ediv_of_dvd x (dvd_refl H), Int.ediv_self (ne_of_gt hH)] at hl
  rw [Int.add_ediv_of_dvd_right (dvd_refl H), Int.ediv_self (ne_of_gt hH)] at hu
  exact abs_le.mpr ⟨by omega, by omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlockNear_iff {H j x : ℤ} :
    integerBlockNear H j x ↔ x / H - 1 ≤ j ∧ j ≤ x / H + 1 := by
  unfold integerBlockNear
  rw [abs_le]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlockNear_filter_card_le (J : Finset ℤ) (H x : ℤ) :
    (J.filter fun j => integerBlockNear H j x).card ≤ 3 := by
  have hs : (J.filter fun j => integerBlockNear H j x) ⊆
      Finset.Icc (x / H - 1) (x / H + 1) := by
    intro j hj
    exact Finset.mem_Icc.mpr (integerBlockNear_iff.mp (Finset.mem_filter.mp hj).2)
  calc
    _ ≤ (Finset.Icc (x / H - 1) (x / H + 1)).card := Finset.card_le_card hs
    _ = 3 := by rw [Int.card_Icc]; omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_integerBlock_fibers {α E : Type*} [AddCommMonoid E]
    (s : Finset α) (pos : α → ℤ) (H : ℤ) (f : α → E) :
    ∑ j ∈ s.image (fun x => pos x / H), ∑ x ∈ s with pos x / H = j, f x =
      ∑ x ∈ s, f x := by
  classical
  apply Finset.sum_fiberwise_of_maps_to
  intro x hx
  exact Finset.mem_image_of_mem _ hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_integerBlock_masks {α E : Type*} [AddCommMonoid E]
    (s : Finset α) (pos : α → ℤ) (H : ℤ) (f : α → E) :
    ∑ j ∈ s.image (fun x => pos x / H), ∑ x ∈ s, integerBlockMask pos H j f x =
      ∑ x ∈ s, f x := by
  classical
  simp only [integerBlockMask, ← Finset.sum_filter]
  exact sum_integerBlock_fibers s pos H f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_integerBlockNear_weights_le {α : Type*}
    (s : Finset α) (J : Finset ℤ) (pos : α → ℤ) (H : ℤ)
    (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∑ j ∈ J, ∑ x ∈ s with integerBlockNear H j (pos x), w x ≤
      3 * ∑ x ∈ s, w x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  calc
    (∑ j ∈ J, if integerBlockNear H j (pos x) then w x else 0) =
        ((J.filter fun j => integerBlockNear H j (pos x)).card : ℝ) * w x := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * w x := by
      apply mul_le_mul_of_nonneg_right _ (hw x hx)
      exact_mod_cast integerBlockNear_filter_card_le J H (pos x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_integerBlockNear_sq_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    (s : Finset α) (J : Finset ℤ) (pos : α → ℤ) (H : ℤ)
    (w : α → ℝ) (g : α → E) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∑ j ∈ J, ∑ x ∈ s, w x * ‖integerBlockNearMask pos H j g x‖ ^ 2 ≤
      3 * ∑ x ∈ s, w x * ‖g x‖ ^ 2 := by
  classical
  convert sum_integerBlockNear_weights_le s J pos H (fun x => w x * ‖g x‖ ^ 2)
    (fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)) using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : integerBlockNear H j (pos x)
  · simp [integerBlockNearMask, h]
  · simp [integerBlockNearMask, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlock_kernel_localization {α : Type*}
    (s : Finset α) (pos : α → ℤ) {H : ℤ} (hH : 0 < H)
    (j : ℤ) (K : α → α → ℂ) (f g : α → ℂ)
    (hK : ∀ x ∈ s, ∀ y ∈ s, H < |pos x - pos y| → K x y = 0) :
    (∑ x ∈ s, star (integerBlockMask pos H j f x) *
      ∑ y ∈ s, K x y * g y) =
    ∑ x ∈ s, star (integerBlockMask pos H j f x) *
      ∑ y ∈ s, K x y * integerBlockNearMask pos H j g y := by
  classical
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hblock : pos x / H = j
  · congr 1
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hnear : integerBlockNear H j (pos y)
    · simp [integerBlockNearMask, hnear]
    · have hfar : H < |pos x - pos y| := by
        by_contra h
        apply hnear
        rw [← hblock]
        exact integerBlockNear_of_abs_sub_le hH (le_of_not_gt h)
      simp [integerBlockNearMask, hnear, hK x hx y hy hfar]
  · simp [integerBlockMask, hblock]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_integerBlockMask_eq {α E : Type*} [AddCommMonoid E]
    (s : Finset α) (pos : α → ℤ) (H : ℤ) (f : α → E)
    {x : α} (hx : x ∈ s) :
    ∑ j ∈ s.image (fun y => pos y / H), integerBlockMask pos H j f x = f x := by
  classical
  rw [Finset.sum_eq_single (pos x / H)]
  · simp [integerBlockMask]
  · intro j _ hj
    simp [integerBlockMask, Ne.symm hj]
  · intro h
    exact (h (Finset.mem_image_of_mem (fun y => pos y / H) hx)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integerBlock_sq_norm_le_card_mul {E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ℤ) {H : ℤ} (hH : 0 < H) (j : ℤ) (f : ℤ → E)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ s, ‖f x‖ ≤ M) :
    ∑ x ∈ s with x / H = j, ‖f x‖ ^ 2 ≤ (H.toNat : ℝ) * M ^ 2 := by
  calc
    _ ≤ ∑ _x ∈ s with _x / H = j, M ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (hf x (Finset.mem_filter.mp hx).1)
    _ = ((s.filter fun x => x / H = j).card : ℝ) * M ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast integerBlock_filter_card_le s hH (j := j)) (sq_nonneg M)
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_geometric_sum_le {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∑ i, (x i) ^ θ * (y i) ^ (1 - θ) ≤
      (∑ i, x i) ^ θ * (∑ i, y i) ^ (1 - θ) := by
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (lt_div_iff₀ hθ).2 (by linarith)
    · simp
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
    (fun i _ => Real.rpow_nonneg (hx i) θ)
    (fun i _ => Real.rpow_nonneg (hy i) (1 - θ))
  have hxpow (i : ι) : ((x i) ^ θ) ^ (1 / θ) = x i := by
    rw [← Real.rpow_mul (hx i), mul_one_div_cancel hθ.ne', Real.rpow_one]
  have hypow (i : ι) : ((y i) ^ (1 - θ)) ^ (1 / (1 - θ)) = y i := by
    rw [← Real.rpow_mul (hy i), mul_one_div_cancel (by linarith : 1 - θ ≠ 0),
      Real.rpow_one]
  simpa only [hxpow, hypow, one_div_one_div] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_block_holder {ι : Type*} [Fintype ι]
    (g f d : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ i, 0 ≤ d i) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∑ i, g i * (f i) ^ θ * (d i) ^ ((1 - θ) / 2) ≤
      (∑ i, (g i) ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i, (f i) ^ 2) ^ (θ / 2) * (∑ i, d i) ^ ((1 - θ) / 2) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
    (fun i _ => hg i)
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hf i) θ)
      (Real.rpow_nonneg (hd i) ((1 - θ) / 2)))
  have hpower (i : ι) : ((f i) ^ θ * (d i) ^ ((1 - θ) / 2)) ^ (2 : ℝ) =
      ((f i) ^ 2) ^ θ * (d i) ^ (1 - θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hf i) θ)
      (Real.rpow_nonneg (hd i) ((1 - θ) / 2)),
      ← Real.rpow_mul (hf i), ← Real.rpow_mul (hd i)]
    rw [show (1 - θ) / 2 * 2 = 1 - θ by ring]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i)]
    congr 1
    ring
  simp only [hpower, Real.rpow_two] at hcs
  have hgeom := finite_geometric_sum_le (fun i => (f i) ^ 2) d
    (fun i => sq_nonneg _) hd hθ hθ1
  have hmono := Real.rpow_le_rpow
    (Finset.sum_nonneg (fun i _ => mul_nonneg (Real.rpow_nonneg (sq_nonneg _) θ)
      (Real.rpow_nonneg (hd i) (1 - θ)))) hgeom (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmul := mul_le_mul_of_nonneg_left hmono
    (Real.rpow_nonneg (show 0 ≤ ∑ i, (g i) ^ 2 from
      Finset.sum_nonneg (fun i _ => sq_nonneg (g i))) (1 / 2))
  have hx : 0 ≤ ∑ i, (f i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hy : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  rw [Real.mul_rpow (Real.rpow_nonneg hx θ) (Real.rpow_nonneg hy (1 - θ)),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hmul
  simp only [mul_one_div] at hmul
  simpa only [mul_assoc] using hcs.trans hmul
end
section
open scoped BigOperators InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pairing_gram_bound {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℂ] E) (f g : E) (c : ι → ℂ) (u : ι → E)
    (hf : f = ∑ i, c i • u i) {C : ℝ} (hC : ∑ i, ‖c i‖ ^ 2 ≤ C)
    {R : ℕ} (hR : 1 ≤ R) :
    ‖inner ℂ f (A g)‖ ≤
      C ^ (1 / (2 * (R : ℝ))) *
        (‖g‖ * ‖f‖ ^ (1 - 1 / (R : ℝ)) *
          (∑ i, (inner ℂ (u i) (((A * A.adjoint) ^ R) (u i))).re) ^
            (1 / (2 * (R : ℝ)))) := by
  have hsym : (A * A.adjoint).IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint A
  have hpos (v : E) : 0 ≤ (inner ℂ v ((A * A.adjoint) v)).re := by
    rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
  have hmpos (v : E) : 0 ≤ (inner ℂ v (((A * A.adjoint) ^ R) v)).re :=
    positive_spectral_moment_nonneg (A * A.adjoint) hsym hpos R v
  have hd : 0 ≤ ∑ i, (inner ℂ (u i) (((A * A.adjoint) ^ R) (u i))).re :=
    Finset.sum_nonneg (fun i _ => hmpos (u i))
  have hCpos : 0 ≤ C := (Finset.sum_nonneg (fun i _ => sq_nonneg ‖c i‖)).trans hC
  have hm : (inner ℂ f (((A * A.adjoint) ^ R) f)).re ≤
      C * ∑ i, (inner ℂ (u i) (((A * A.adjoint) ^ R) (u i))).re := by
    rw [hf]
    exact (gram_power_quadratic_bound A R c u).trans
      (mul_le_mul_of_nonneg_right hC hd)
  have hp := Real.rpow_le_rpow (hmpos f) hm
    (by positivity : 0 ≤ 1 / (2 * (R : ℝ)))
  rw [Real.mul_rpow hCpos hd] at hp
  calc
    ‖inner ℂ f (A g)‖ ≤ ‖g‖ * ‖f‖ ^ (1 - 1 / (R : ℝ)) *
        (inner ℂ f (((A * A.adjoint) ^ R) f)).re ^ (1 / (2 * (R : ℝ))) :=
      finite_pairing_moment A f g hR
    _ ≤ ‖g‖ * ‖f‖ ^ (1 - 1 / (R : ℝ)) *
        (C ^ (1 / (2 * (R : ℝ))) *
          (∑ i, (inner ℂ (u i) (((A * A.adjoint) ^ R) (u i))).re) ^
            (1 / (2 * (R : ℝ)))) :=
      mul_le_mul_of_nonneg_left hp
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_endpoint_block_bound {J ι : Type*} [Fintype J] [Fintype ι]
    (A : E →ₗ[ℂ] E) (f g : J → E) (c : J → ι → ℂ) (u : J → ι → E)
    (hf : ∀ j, f j = ∑ i, c j i • u j i)
    {C : ℝ} (hC : ∀ j, ∑ i, ‖c j i‖ ^ 2 ≤ C)
    {R : ℕ} (hR : 2 ≤ R) :
    ∑ j, ‖inner ℂ (f j) (A (g j))‖ ≤
      C ^ (1 / (2 * (R : ℝ))) *
      (∑ j, ‖g j‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∑ j, ‖f j‖ ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
      (∑ j, ∑ i, (inner ℂ (u j i) (((A * A.adjoint) ^ R) (u j i))).re) ^
        (1 / (2 * (R : ℝ))) := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · letI := hJ
    simp [Fintype.sum_empty]
  · let j₀ : J := Classical.choice hJ
    have hCpos : 0 ≤ C :=
      (Finset.sum_nonneg (fun i _ => sq_nonneg ‖c j₀ i‖)).trans (hC j₀)
    have hsym : (A * A.adjoint).IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint A
    have hpos (v : E) : 0 ≤ (inner ℂ v ((A * A.adjoint) v)).re := by
      rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
      exact inner_self_nonneg (𝕜 := ℂ) (x := A.adjoint v)
    let d : J → ℝ := fun j =>
      ∑ i, (inner ℂ (u j i) (((A * A.adjoint) ^ R) (u j i))).re
    have hd (j : J) : 0 ≤ d j := Finset.sum_nonneg (fun i _ =>
      positive_spectral_moment_nonneg (A * A.adjoint) hsym hpos R (u j i))
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hRone : (1 : ℝ) < R := by exact_mod_cast hR
    have hθ : 0 < 1 - 1 / (R : ℝ) := by
      have := (div_lt_one hRpos).2 hRone
      linarith
    have hθ1 : 1 - 1 / (R : ℝ) < 1 := by
      have := one_div_pos.mpr hRpos
      linarith
    have hexp : (1 - (1 - 1 / (R : ℝ))) / 2 = 1 / (2 * (R : ℝ)) := by ring
    have hh := finite_block_holder (fun j => ‖g j‖) (fun j => ‖f j‖) d
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hd hθ hθ1
    rw [hexp] at hh
    calc
      ∑ j, ‖inner ℂ (f j) (A (g j))‖ ≤
          ∑ j, C ^ (1 / (2 * (R : ℝ))) *
            (‖g j‖ * ‖f j‖ ^ (1 - 1 / (R : ℝ)) * (d j) ^ (1 / (2 * (R : ℝ)))) :=
        Finset.sum_le_sum (fun j _ =>
          finite_pairing_gram_bound A (f j) (g j) (c j) (u j) (hf j) (hC j) (by omega))
      _ = C ^ (1 / (2 * (R : ℝ))) *
          ∑ j, ‖g j‖ * ‖f j‖ ^ (1 - 1 / (R : ℝ)) * (d j) ^ (1 / (2 * (R : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ (1 / (2 * (R : ℝ))) *
          ((∑ j, ‖g j‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ j, ‖f j‖ ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
          (∑ j, d j) ^ (1 / (2 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hCpos _)
      _ = _ := by dsimp only [d]; ring
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_root_le_exp_of_log {M R C : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hlog : Real.log M ≤ R * C) : M ^ (1 / R) ≤ Real.exp C := by
  rw [Real.rpow_def_of_pos hM]
  apply Real.exp_le_exp.mpr
  rw [mul_one_div]
  exact (div_le_iff₀ hR).mpr (by nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_block_sup_moment_bound {a d C : ℝ}
    (ha : (1 / 2 : ℝ) < a) (hd : d < a) (hC : 0 ≤ C) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, 0 < H →
      Real.log H ≤ D * T ^ d * Real.log T →
      (H * Real.exp (C * Real.sqrt T) ^ 2) ^
        (1 / (2 * (Nat.ceil (T ^ a) : ℝ))) ≤ Real.exp 1 := by
  have ha0 : 0 < a := by linarith
  filter_upwards [eventually_mul_rpow_log_add_le_rpow ha0 hd
      (show (0 : ℝ) < 1 by norm_num) D 0,
    eventually_mul_rpow_log_add_le_rpow ha0 ha
      (show (0 : ℝ) < 1 by norm_num) (2 * C) 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with T hD hCbound hlogT hT
  intro H hH hlogH
  have hsqrt : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hClog : 2 * C * Real.sqrt T ≤ 2 * C * T ^ (1 / 2 : ℝ) * Real.log T := by
    rw [hsqrt]
    exact le_mul_of_one_le_right (by positivity) hlogT
  have hceil : T ^ a ≤ (Nat.ceil (T ^ a) : ℝ) := Nat.le_ceil _
  have hR : 0 < 2 * (Nat.ceil (T ^ a) : ℝ) := by
    have : 0 < T ^ a := Real.rpow_pos_of_pos hT a
    linarith
  apply moment_root_le_exp_of_log (mul_pos hH (sq_pos_of_pos (Real.exp_pos _))) hR
  rw [Real.log_mul hH.ne' (pow_ne_zero 2 (Real.exp_ne_zero _)),
    Real.log_pow, Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  nlinarith
end
section
open scoped BigOperators
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (K : PhysicalState P J ell → PhysicalState P J ell → ℂ)
  (x y : PhysicalState P J ell)
include G sharedInstance1 sharedInstance2 P J ell K x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_symmetric_kernel_conjugate  :
    physicalSymmetricKernel (fun a b => (starRingEnd ℂ) (K a b)) x y =
      (starRingEnd ℂ) (physicalSymmetricKernel K x y) := by
  rw [physical_symmetric_kernel_double_sum, physical_symmetric_kernel_double_sum]
  simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_symmetric_kernel_adjoint  :
    physicalSymmetricKernel (fun a b => (starRingEnd ℂ) (K b a)) x y =
      (starRingEnd ℂ) (physicalSymmetricKernel K y x) := by
  rw [physical_symmetric_kernel_conjugate, physical_symmetric_kernel_transpose]
end
end
section
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteKernelOperator {X : Type*} [Fintype X] (K : X → X → ℂ) :
    EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X := by
  classical
  exact Matrix.toEuclideanLin K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_kernel_operator_apply {X : Type*} [Fintype X]
    (K : X → X → ℂ) (v : EuclideanSpace ℂ X) (x : X) :
    finiteKernelOperator K v x = ∑ y, K x y * v y := by
  classical
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_kernel_operator_adjoint {X : Type*} [Fintype X] (K : X → X → ℂ) :
    (finiteKernelOperator K).adjoint = finiteKernelOperator (fun x y => star (K y x)) := by
  classical
  exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint K).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteGramAlternatingKernel {X : Type*} (K : X → X → ℂ)
    (j : ℕ) (x y : X) : ℂ :=
  if j % 2 = 0 then star (K y x) else K x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gram_alternating_kernel_even {X : Type*} (K : X → X → ℂ)
    (r : ℕ) (x y : X) : finiteGramAlternatingKernel K (2 * r) x y = star (K y x) := by
  simp [finiteGramAlternatingKernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gram_alternating_kernel_odd {X : Type*} (K : X → X → ℂ)
    (r : ℕ) (x y : X) : finiteGramAlternatingKernel K (2 * r + 1) x y = K x y := by
  simp [finiteGramAlternatingKernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_action_eq_gram_power {X : Type*} [Fintype X]
    (K : X → X → ℂ) (terminal : X → ℂ) (R : ℕ) (x : X) :
    finitePathAction (finiteGramAlternatingKernel K) terminal (2 * R) x =
      (((finiteKernelOperator K * (finiteKernelOperator K).adjoint) ^ R)
        (WithLp.toLp 2 terminal)) x := by
  induction R generalizing x with
  | zero => rfl
  | succ R ih =>
    rw [show 2 * (R + 1) = (2 * R + 1) + 1 by omega,
      finitePathAction, pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      finite_kernel_operator_apply]
    apply Finset.sum_congr rfl
    intro y _
    rw [finite_gram_alternating_kernel_odd, finitePathAction,
      finite_kernel_operator_adjoint, finite_kernel_operator_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [finite_gram_alternating_kernel_even, ih]
    simp only [finite_kernel_operator_adjoint]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cutoff_alternating_action_eq_gram_power {X : Type*}
    (rows : Finset X) (K : X → X → ℂ) (terminal : X → ℂ) (R : ℕ) (x : rows) :
    finiteCutoffAction rows (finiteGramAlternatingKernel K) terminal (2 * R) x.val =
      (((finiteKernelOperator (fun a b : rows => K a.val b.val) *
          (finiteKernelOperator (fun a b : rows => K a.val b.val)).adjoint) ^ R)
        (WithLp.toLp 2 (fun a : rows => terminal a.val))) x := by
  rw [finite_cutoff_action_eq_finite]
  exact finite_alternating_action_eq_gram_power
    (fun a b : rows => K a.val b.val) (fun a : rows => terminal a.val) R x
end
section
open scoped BigOperators InnerProductSpace
variable {X : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFiberIndicator (position : X → ℤ) (n : ℤ) :
    EuclideanSpace ℂ X :=
  WithLp.toLp 2 (fun x => if position x = n then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFiberVector (position : X → ℤ) (mass : ℝ) (n : ℤ) :
    EuclideanSpace ℂ X :=
  (Real.sqrt mass : ℂ) • finiteFiberIndicator position n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFiberIndicator_apply (position : X → ℤ) (n : ℤ) (x : X) :
    finiteFiberIndicator position n x = if position x = n then 1 else 0 := rfl
variable [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFiberIndicator_inner (position : X → ℤ) (n : ℤ)
    (v : EuclideanSpace ℂ X) :
    inner ℂ (finiteFiberIndicator position n) v =
      ∑ x ∈ Finset.univ.filter (fun x => position x = n), v x := by
  rw [PiLp.inner_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : position x = n <;>
    simp [finiteFiberIndicator_apply, hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFiberVector_inner_operator (position : X → ℤ) {mass : ℝ}
    (hmass : 0 ≤ mass) (n : ℤ)
    (T : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X) :
    inner ℂ (finiteFiberVector position mass n) (T (finiteFiberVector position mass n)) =
      (mass : ℂ) * ∑ x ∈ Finset.univ.filter (fun x => position x = n),
        T (finiteFiberIndicator position n) x := by
  simp only [finiteFiberVector, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hmass,
    finiteFiberIndicator_inner]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_finiteFiberVector_inner_operator (position : X → ℤ) {mass : ℝ}
    (hmass : 0 ≤ mass) (starts : Finset ℤ)
    (T : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X) :
    (∑ n ∈ starts, inner ℂ (finiteFiberVector position mass n)
      (T (finiteFiberVector position mass n))) =
      (mass : ℂ) * ∑ n ∈ starts, ∑ x ∈ Finset.univ.filter (fun x => position x = n),
        T (finiteFiberIndicator position n) x := by
  simp only [finiteFiberVector_inner_operator position hmass, Finset.mul_sum]
end
section
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cutoff_fiber_gram_eq_return_root {X : Type*}
    (rows : Finset X) (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass)
    (K : X → X → ℂ) (starts : Finset ℤ) (R : ℕ) :
    (∑ n ∈ starts, inner ℂ (finiteFiberVector (fun x : rows => position x.val) mass n)
      (((finiteKernelOperator (fun a b : rows => K a.val b.val) *
          (finiteKernelOperator (fun a b : rows => K a.val b.val)).adjoint) ^ R)
        (finiteFiberVector (fun x : rows => position x.val) mass n))) =
      (mass : ℂ) * ∑ n ∈ starts, ∑ x ∈ rows.filter (fun x => position x = n),
        finiteCutoffAction rows (finiteGramAlternatingKernel K)
          (fun y => if position y = n then 1 else 0) (2 * R) x := by
  classical
  rw [sum_finiteFiberVector_inner_operator (fun x : rows => position x.val) hmass]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort rows]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · exact (finite_cutoff_alternating_action_eq_gram_power rows K
      (fun y => if position y = n then 1 else 0) R x).symm
  · rfl
end
section
open scoped BigOperators ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFourierSynthesis {R : Type*} [AddCommGroup R] [Fintype R]
    (c : AddChar R ℂ → ℂ) (r : R) : ℂ :=
  ∑ χ, c χ * χ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFourierCoefficients {R : Type*} [AddCommGroup R] [Fintype R]
    (f : R → ℂ) (χ : AddChar R ℂ) : ℂ :=
  (AddChar.complexBasis R).repr f χ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanTranslatedOperator {X R : Type*} [Fintype X]
    [AddCommGroup R] (K : X → X → ℂ) (δ : X → X → R)
    (f : X → R → ℂ) (x : X) (r : R) : ℂ :=
  ∑ y, K x y * f y (r + δ x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFourierBlock {X R : Type*} [Fintype X]
    [AddCommGroup R] (K : X → X → ℂ) (δ : X → X → R)
    (χ : AddChar R ℂ) (v : X → ℂ) (x : X) : ℂ :=
  ∑ y, (K x y * χ (δ x y)) * v y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_synthesis_coefficients {R : Type*} [AddCommGroup R] [Fintype R]
    (f : R → ℂ) (r : R) :
    cleanFourierSynthesis (cleanFourierCoefficients f) r = f r := by
  have h := congr_fun ((AddChar.complexBasis R).sum_repr f) r
  simpa only [cleanFourierSynthesis, cleanFourierCoefficients, AddChar.complexBasis_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_character_orthogonality {R : Type*} [AddCommGroup R] [Fintype R]
    (χ ψ : AddChar R ℂ) :
    ∑ r, χ r * conj (ψ r) = if χ = ψ then (Fintype.card R : ℂ) else 0 := by
  classical
  have h := AddChar.sum_eq_ite (χ - ψ)
  simpa only [AddChar.sub_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
    sub_eq_zero] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_synthesis_pairing {R : Type*} [AddCommGroup R] [Fintype R]
    (c d : AddChar R ℂ → ℂ) :
    ∑ r, cleanFourierSynthesis c r * conj (cleanFourierSynthesis d r) =
      (Fintype.card R : ℂ) * ∑ χ, c χ * conj (d χ) := by
  classical
  simp only [cleanFourierSynthesis, map_sum, map_mul, Fintype.sum_mul_sum]
  calc
    ∑ r, ∑ χ, ∑ ψ, c χ * χ r * (conj (d ψ) * conj (ψ r)) =
        ∑ χ, ∑ ψ, (c χ * conj (d ψ)) * ∑ r, χ r * conj (ψ r) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ψ hψ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (Fintype.card R : ℂ) * ∑ χ, c χ * conj (d χ) := by
      simp_rw [clean_character_orthogonality]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_synthesis_energy {R : Type*} [AddCommGroup R] [Fintype R]
    (c : AddChar R ℂ → ℂ) :
    ∑ r, ‖cleanFourierSynthesis c r‖ ^ 2 =
      (Fintype.card R : ℝ) * ∑ χ, ‖c χ‖ ^ 2 := by
  have h := clean_fourier_synthesis_pairing c c
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_translated_synthesis {X R : Type*} [Fintype X]
    [AddCommGroup R] [Fintype R] (K : X → X → ℂ) (δ : X → X → R)
    (c : AddChar R ℂ → X → ℂ) (x : X) (r : R) :
    cleanTranslatedOperator K δ (fun y => cleanFourierSynthesis (fun χ => c χ y)) x r =
      cleanFourierSynthesis (fun χ => cleanFourierBlock K δ χ (c χ) x) r := by
  simp only [cleanTranslatedOperator, cleanFourierBlock, cleanFourierSynthesis,
    AddChar.map_add_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro y hy
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_fourier_weighted_energy {X R : Type*} [Fintype X]
    [AddCommGroup R] [Fintype R] (w : X → ℝ) (c : AddChar R ℂ → X → ℂ) :
    ∑ x, w x * ∑ r, ‖cleanFourierSynthesis (fun χ => c χ x) r‖ ^ 2 =
      (Fintype.card R : ℝ) * ∑ χ, ∑ x, w x * ‖c χ x‖ ^ 2 := by
  simp_rw [clean_fourier_synthesis_energy, ← mul_assoc, mul_comm (w _) (Fintype.card R : ℝ), mul_assoc,
    Finset.mul_sum]
  rw [Finset.sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanWeightedNorm {X R : Type*} [Fintype X] [Fintype R]
    (w : X → ℝ) (f : X → R → ℂ) : ℝ :=
  Real.sqrt (∑ x, w x * ∑ r, ‖f x r‖ ^ 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanActiveNorm {X : Type*} [Fintype X]
    (w : X → ℝ) (v : X → ℂ) : ℝ :=
  Real.sqrt (∑ x, w x * ‖v x‖ ^ 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_sq {X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (v : X → ℂ) :
    cleanActiveNorm w v ^ 2 = ∑ x, w x * ‖v x‖ ^ 2 := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
end
section
open scoped BigOperators InnerProductSpace
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalHilbertOperator {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (positions : Finset ℤ) :
    EuclideanSpace ℂ (physicalCutoff P J ell positions) →ₗ[ℂ]
      EuclideanSpace ℂ (physicalCutoff P J ell positions) :=
  finiteKernelOperator (fun x y : physicalCutoff P J ell positions =>
    physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
      physicalPatternKernel V (C i) q (ζ i) (k i) (K i) s t) x.val y.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_symmetric_alternating_kernel {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) :
    (fun j x y => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
      physicalPatternKernel V (C i) q
        (if j % 2 = 0 then -ζ i else ζ i) (if j % 2 = 0 then -k i else k i)
        (fun a b aux => if j % 2 = 0 then (starRingEnd ℂ) (K i b a aux) else K i a b aux)
        s t) x y) =
      finiteGramAlternatingKernel (fun x y => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
        physicalPatternKernel V (C i) q (ζ i) (k i) (K i) s t) x y) := by
  funext j x y
  unfold finiteGramAlternatingKernel
  by_cases hj : j % 2 = 0
  · simp only [if_pos hj]
    exact (by
      have heq : (fun s t => ∑ i ∈ patterns,
          physicalPatternKernel V (C i) q (-ζ i) (-k i)
            (fun a b f => (starRingEnd ℂ) (K i b a f)) s t) =
          (fun s t => (starRingEnd ℂ) (∑ i ∈ patterns,
            physicalPatternKernel V (C i) q (ζ i) (k i) (K i) t s)) := by
        funext s t
        simp only [physical_pattern_reverse, map_sum]
      rw [heq, physical_symmetric_kernel_adjoint]
      rfl
    )
  · simp only [if_neg hj]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_fiber_sum_eq_ite {G R : Type*} [Fintype G] [DecidableEq G]
    [AddCommMonoid R] (P : G → Finset ℕ) (J ell : ℕ) (I : Finset ℤ) (n : ℤ)
    (f : PhysicalState P J ell → R) :
    (∑ x ∈ (physicalCutoff P J ell I).filter (fun x => x.1 = n), f x) =
      if n ∈ I then ∑ L : PhysicalMarksAt P J ell n, f ⟨n, L⟩ else 0 := by
  classical
  rw [sum_filter, physical_cutoff_sum]
  have hs (m : ℤ) :
      (∑ L : PhysicalMarksAt P J ell m, if m = n then f ⟨m, L⟩ else 0) =
        if m = n then ∑ L : PhysicalMarksAt P J ell n, f ⟨n, L⟩ else 0 := by
    by_cases hm : m = n
    · subst m
      simp
    · simp [hm]
  simp only [hs]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_fiber_sum {G R : Type*} [Fintype G] [DecidableEq G]
    [AddCommMonoid R] (P : G → Finset ℕ) (J ell : ℕ) (I : Finset ℤ) (n : ℤ)
    (hn : n ∈ I) (f : PhysicalState P J ell → R) :
    (∑ x ∈ (physicalCutoff P J ell I).filter (fun x => x.1 = n), f x) =
      ∑ L : PhysicalMarksAt P J ell n, f ⟨n, L⟩ := by
  rw [physical_cutoff_fiber_sum_eq_ite, if_pos hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_reachable_positions_self {I : Finset ℤ} {n : ℤ}
    (hn : n ∈ I) (radius : ℕ) : n ∈ reachablePositions I radius := by
  exact mem_reachable_positions hn (by simp)
end
section
open scoped BigOperators InnerProductSpace
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (hV : ∀ g, 0 < V g)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  (q : ℝ)
  (ζ : I → ℝ)
  (k : I → ℤ)
  (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
  (starts : Finset ℤ)
  (R b : ℕ)
  (hR : 0 < R)
include G I sharedInstance1 sharedInstance2 P J ell V hV patterns C q ζ k K starts R b hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_moment_eq_fiber_gram  :
    let positions := reachablePositions starts (2 * R * b)
    let A := physicalHilbertOperator V patterns C q ζ k K positions
    let u : ℤ → EuclideanSpace ℂ (physicalCutoff P J ell positions) :=
      fun n => finiteFiberVector (fun x : physicalCutoff P J ell positions => x.val.1)
        (physicalStateMass V J ell) n
    physicalRootMoment V patterns C q
      (fun j i => if j % 2 = 0 then -ζ i else ζ i)
      (fun j i => if j % 2 = 0 then -k i else k i)
      (fun j i a c aux => if j % 2 = 0 then (starRingEnd ℂ) (K i c a aux) else K i a c aux)
      starts (2 * R - 1) b =
      (∑ n ∈ starts, inner ℂ (u n) (((A * A.adjoint) ^ R) (u n))) /
        (starts.card : ℂ) := by
  dsimp only
  have hlen : 2 * R - 1 + 1 = 2 * R := by omega
  have hmass := (physical_state_mass_pos V hV J ell).le
  let base : PhysicalState P J ell → PhysicalState P J ell → ℂ :=
    fun x y => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
      physicalPatternKernel V (C i) q (ζ i) (k i) (K i) s t) x y
  have hg := finite_cutoff_fiber_gram_eq_return_root
    (physicalCutoff P J ell (reachablePositions starts (2 * R * b)))
    (fun x : PhysicalState P J ell => x.1) hmass base starts R
  have hs : (∑ n ∈ starts,
      ∑ x ∈ (physicalCutoff P J ell (reachablePositions starts (2 * R * b))).filter
        (fun x => x.1 = n),
      finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts (2 * R * b)))
        (finiteGramAlternatingKernel base) (fun y => if y.1 = n then 1 else 0) (2 * R) x) =
      ∑ n ∈ starts, ∑ L : PhysicalMarksAt P J ell n,
      finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts (2 * R * b)))
        (finiteGramAlternatingKernel base) (fun y => if y.1 = n then 1 else 0) (2 * R) ⟨n, L⟩ := by
    apply Finset.sum_congr rfl
    intro n hn
    exact physical_cutoff_fiber_sum P J ell (reachablePositions starts (2 * R * b)) n
      (mem_reachable_positions hn (by simp)) _
  rw [hs] at hg
  unfold physicalRootMoment
  rw [hlen, physical_symmetric_alternating_kernel]
  exact congrArg (fun z : ℂ => z / (starts.card : ℂ)) hg.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_moment_re_eq_fiber_gram  :
    let positions := reachablePositions starts (2 * R * b)
    let A := physicalHilbertOperator V patterns C q ζ k K positions
    let u : ℤ → EuclideanSpace ℂ (physicalCutoff P J ell positions) :=
      fun n => finiteFiberVector (fun x : physicalCutoff P J ell positions => x.val.1)
        (physicalStateMass V J ell) n
    (physicalRootMoment V patterns C q
      (fun j i => if j % 2 = 0 then -ζ i else ζ i)
      (fun j i => if j % 2 = 0 then -k i else k i)
      (fun j i a c aux => if j % 2 = 0 then (starRingEnd ℂ) (K i c a aux) else K i a c aux)
      starts (2 * R - 1) b).re =
      (∑ n ∈ starts, (inner ℂ (u n) (((A * A.adjoint) ^ R) (u n))).re) /
        (starts.card : ℝ) := by
  dsimp only
  have h := congrArg Complex.re
    (physical_root_moment_eq_fiber_gram V hV patterns C q ζ k K starts R b hR)
  simpa only [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum] using h
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeOccupancyWeight (q : ℝ) (n : ℕ) : ℝ :=
  q^n.primeFactors.card / (n : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_weight_one (q : ℝ) : primeOccupancyWeight q 1 = 1 := by
  simp [primeOccupancyWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_weight_mul (q : ℝ) {m n : ℕ} (h : m.Coprime n) :
    primeOccupancyWeight q (m * n) = primeOccupancyWeight q m * primeOccupancyWeight q n := by
  simp only [primeOccupancyWeight, h.primeFactors_mul,
    card_union_of_disjoint h.disjoint_primeFactors, pow_add, Nat.cast_mul, mul_div_mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_prime_occupancy_weight (q : ℝ) (n : ℕ) :
    ‖primeOccupancyWeight q n‖ = primeOccupancyWeight ‖q‖ n := by
  simp [primeOccupancyWeight, norm_div, norm_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_weight_prime_pow_succ (q : ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primeOccupancyWeight q (p^(e + 1)) = q / (p : ℝ)^(e + 1) := by
  simp [primeOccupancyWeight, Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasSum_prime_occupancy_prime_powers (q : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => primeOccupancyWeight q (p^e)) (1 + q / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp0).mpr hp1
  have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hpinv
  have htail : HasSum (fun e : ℕ => primeOccupancyWeight q (p^(e + 1)))
      (q / ((p : ℝ) - 1)) := by
    have he : (fun e : ℕ => primeOccupancyWeight q (p^(e + 1))) =
        (fun e : ℕ => (q / (p : ℝ)) * (p : ℝ)⁻¹^e) := by
      funext e
      rw [prime_occupancy_weight_prime_pow_succ q hp e, pow_succ]
      simp only [div_eq_mul_inv, mul_inv, inv_pow]
      ring
    have hv : (q / (p : ℝ)) * (1 - (p : ℝ)⁻¹)⁻¹ = q / ((p : ℝ) - 1) := by
      field_simp
    rw [he, ← hv]
    exact hgeo.mul_left (q / (p : ℝ))
  have hh := (hasSum_nat_add_iff (f := fun e => primeOccupancyWeight q (p^e)) 1).mp htail
  simpa [prime_occupancy_weight_one, add_comm] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_prime_powers_summable_norm (q : ℝ) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖primeOccupancyWeight q (p^e)‖) := by
  simpa only [norm_prime_occupancy_weight] using
    (hasSum_prime_occupancy_prime_powers ‖q‖ hp).summable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_summable_and_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (q : ℝ) :
    Summable (fun n : Nat.factoredNumbers P => ‖primeOccupancyWeight q n.val‖) ∧
      (∑' n : Nat.factoredNumbers P, primeOccupancyWeight q n.val) =
        ∏ p ∈ P, (1 + q / ((p : ℝ) - 1)) := by
  obtain ⟨hsum, hvalue⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (prime_occupancy_weight_one q) (prime_occupancy_weight_mul q)
      (prime_occupancy_prime_powers_summable_norm q) P
  refine ⟨hsum, ?_⟩
  rw [hvalue.tsum_eq, filter_eq_self.mpr hP]
  apply prod_congr rfl
  intro p hp
  exact (hasSum_prime_occupancy_prime_powers q (hP p hp)).tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_occupancy_euler_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (q : ℝ) :
    (∑' n : Nat.factoredNumbers P, q^n.val.primeFactors.card / (n.val : ℝ)) =
      ∏ p ∈ P, (1 + q / ((p : ℝ) - 1)) :=
  (prime_occupancy_summable_and_sum P hP q).2
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_euler_log_lower {p q : ℝ} (hp : 1 < p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q / p ≤ Real.log (1 + q / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden : 0 < p - 1 := sub_pos.mpr hp
  have hsum : 0 < p - 1 + q := by positivity
  have hfactor : 0 < 1 + q / (p - 1) := by positivity
  calc
    q / p ≤ q / (p - 1 + q) :=
      div_le_div_of_nonneg_left hq0 hsum (by linarith)
    _ = 1 - (1 + q / (p - 1))⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hfactor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_euler_product_lower (P : Finset ℕ)
    (hP : ∀ p ∈ P, (1 : ℝ) < p) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (q * ∑ p ∈ P, 1 / (p : ℝ)) ≤
      ∏ p ∈ P, (1 + q / ((p : ℝ) - 1)) := by
  rw [mul_sum]
  simp only [mul_one_div]
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro p hp
  have hden : 0 < (p : ℝ) - 1 := sub_pos.mpr (hP p hp)
  exact (Real.le_log_iff_exp_le (by positivity)).mp
    (prime_euler_log_lower (hP p hp) hq0 hq1)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_subset_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (q : ℝ) (a : α → ℝ) :
    (∑ S ∈ P.powerset, (S.card : ℝ) * q^(S.card - 1) * ∏ p ∈ S, a p) =
      ∑ p ∈ P, a p * ∏ r ∈ P.erase p, (1 + q * a r) := by
  classical
  have he : (fun x : ℝ => ∑ S ∈ P.powerset, x^S.card * ∏ p ∈ S, a p) =
      (fun x : ℝ => ∏ p ∈ P, (1 + x * a p)) := by
    funext x
    simpa only [one_pow, mul_one] using subset_weighted_product_expansion P x 1 a
  have hleft : HasDerivAt
      (fun x : ℝ => ∑ S ∈ P.powerset, x^S.card * ∏ p ∈ S, a p)
      (∑ S ∈ P.powerset, (S.card : ℝ) * q^(S.card - 1) * ∏ p ∈ S, a p) q := by
    exact HasDerivAt.fun_sum (fun S _ => (hasDerivAt_pow S.card q).mul_const _)
  have hlocal : ∀ p ∈ P, HasDerivAt (fun x : ℝ => 1 + x * a p) (a p) q := by
    intro p _
    simpa only [id_eq, one_mul] using ((hasDerivAt_id q).mul_const (a p)).const_add 1
  have hright : HasDerivAt (fun x : ℝ => ∏ p ∈ P, (1 + x * a p))
      (∑ p ∈ P, a p * ∏ r ∈ P.erase p, (1 + q * a r)) q := by
    simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hlocal
  rw [he] at hleft
  exact hleft.unique hright
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_subset_factor {α : Type*} (P : Finset α) (q : ℝ) (a : α → ℝ)
    (hn : ∀ p ∈ P, 1 + q * a p ≠ 0) :
    (∑ S ∈ P.powerset, (S.card : ℝ) * q^(S.card - 1) * ∏ p ∈ S, a p) =
      (∏ p ∈ P, (1 + q * a p)) * ∑ p ∈ P, a p / (1 + q * a p) := by
  classical
  rw [finite_marked_subset_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [← prod_erase_mul P (fun r => 1 + q * a r) hp]
  have hn' : 1 + a p * q ≠ 0 := by simpa only [mul_comm] using hn p hp
  field_simp [hn p hp, hn']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_mark_ratio {x q : ℝ} (hx : 1 < x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 / x ≤ (1 / (x - 1)) / (1 + q * (1 / (x - 1))) := by
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hden : 0 < x - 1 + q := by linarith
  have hfac : 0 < 1 + q * (1 / (x - 1)) := by positivity
  have he : (1 / (x - 1)) / (1 + q * (1 / (x - 1))) = 1 / (x - 1 + q) := by
    field_simp
  rw [he]
  exact one_div_le_one_div_of_le hden (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_prime_subset_lower_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 < p) {q V : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hV : 0 < V) (hmass : (∑ p ∈ P, 1 / (p : ℝ)) = V) :
    (∏ p ∈ P, (1 + q / ((p : ℝ) - 1))) ≤
      (∑ S ∈ P.powerset, (S.card : ℝ) * q^(S.card - 1) *
        ∏ p ∈ S, 1 / ((p : ℝ) - 1)) / V := by
  have hpos : ∀ p ∈ P, 0 < 1 + q * (1 / ((p : ℝ) - 1)) := by
    intro p hp
    have hx : (1 : ℝ) < p := by exact_mod_cast hP p hp
    have hx1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hx
    positivity
  have he := finite_marked_subset_factor P q (fun p => 1 / ((p : ℝ) - 1))
    (fun p hp => (hpos p hp).ne')
  rw [he]
  have hsum : V ≤ ∑ p ∈ P, (1 / ((p : ℝ) - 1)) / (1 + q * (1 / ((p : ℝ) - 1))) := by
    rw [← hmass]
    exact sum_le_sum (fun p hp => reciprocal_prime_mark_ratio (by exact_mod_cast hP p hp) hq0 hq1)
  have hprod : 0 ≤ ∏ p ∈ P, (1 + q * (1 / ((p : ℝ) - 1))) :=
    prod_nonneg (fun p hp => (hpos p hp).le)
  simp only [div_eq_mul_inv, one_mul] at *
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hV).mpr
  exact mul_le_mul_of_nonneg_left hsum hprod
end
section
open Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_power_norm_le {y B : ℝ} (hB : 1 ≤ B) (hy : |y| ≤ B)
    {m N : ℕ} (hm : m ≤ N) : ‖y^m‖ ≤ B^N := by
  rw [norm_pow, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg y) hy m).trans (pow_le_pow_right₀ hB hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_bounded_powers {ι : Type*} (a : ι → ℝ)
    (ha : Summable (fun i => ‖a i‖)) (m : ι → ℕ) (N : ℕ)
    (hm : ∀ i, m i ≤ N) (q : ℝ) : Summable (fun i => a i * q^(m i)) := by
  apply (ha.mul_right ((|q| + 1)^N)).of_norm_bounded
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (bounded_power_norm_le (by linarith [abs_nonneg q]) (by linarith) (hm i)) (norm_nonneg _)
end
end Bounty
end
