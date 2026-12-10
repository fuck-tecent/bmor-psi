import Mathlib
import Conjectures.Goldbach.QuadraticFieldsChenPairSupport
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen

namespace QfChenLogSupportAux

lemma factorial_le_prod_of_pos (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    s.card.factorial ≤ ∏ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hn, Finset.prod_empty]
    exact le_rfl
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨hs x hx, Finset.le_max' s x hx⟩
    have hn1_le_m : n + 1 ≤ m := by
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    have herase_card : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hn]
      omega
    have hih : n.factorial ≤ ∏ x ∈ s.erase m, x :=
      ih (s.erase m) (fun x hx => hs x (Finset.mem_erase.mp hx).2) herase_card
    have hprod_eq : m * ∏ x ∈ s.erase m, x = ∏ x ∈ s, x :=
      Finset.mul_prod_erase s (fun x => x) hm_mem
    rw [Nat.factorial_succ, ← hprod_eq]
    exact Nat.mul_le_mul hn1_le_m hih

lemma prod_range_succ_eq_factorial (n : ℕ) :
    (∏ k ∈ Finset.range n, (k + 1)) = n.factorial := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

lemma prod_range_rev_eq_factorial (n : ℕ) :
    (∏ k ∈ Finset.range n, (n - k)) = n.factorial := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ']
    have hcongr : (∏ k ∈ Finset.range n, ((n + 1) - (k + 1))) = ∏ k ∈ Finset.range n, (n - k) := by
      refine Finset.prod_congr rfl ?_
      intro k _
      omega
    rw [hcongr, ih, Nat.sub_zero, Nat.factorial_succ, mul_comm]

lemma pow_le_factorial_sq (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by
  calc
    n ^ n = ∏ _k ∈ Finset.range n, n := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ k ∈ Finset.range n, ((k + 1) * (n - k)) := by
      refine Finset.prod_le_prod ?_
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      have hpos : 1 ≤ n - k := by omega
      have hmul : k * 1 ≤ k * (n - k) := Nat.mul_le_mul_left k hpos
      calc
        n = k * 1 + (n - k) := by omega
        _ ≤ k * (n - k) + (n - k) := Nat.add_le_add_right hmul (n - k)
        _ = (k + 1) * (n - k) := by ring
    _ = (∏ k ∈ Finset.range n, (k + 1)) * (∏ k ∈ Finset.range n, (n - k)) :=
      Finset.prod_mul_distrib
    _ = n.factorial * n.factorial := by
      rw [prod_range_succ_eq_factorial, prod_range_rev_eq_factorial]
    _ = n.factorial ^ 2 := by ring

lemma choose_two_le_sq_div_two (n : ℕ) :
    ((Nat.choose n 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * Nat.choose n 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := by omega
    have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h3 : n * n = n ^ 2 := by ring
    omega
  have hreal : (2 : ℝ) * ((Nat.choose n 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hcast : ((2 * Nat.choose n 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_pow] at hcast
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rwa [h2] at hcast
  linarith

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt
  push_neg at hlt
  have hsq : b ^ 2 < a ^ 2 := by nlinarith
  linarith

lemma le_of_pow8_le_pow8_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 8 ≤ b ^ 8) :
    a ≤ b := by
  have h4 : a ^ 4 ≤ b ^ 4 := by
    apply le_of_sq_le_sq_nonneg (by positivity) (by positivity)
    linarith [show (a ^ 4) ^ 2 = a ^ 8 by ring, show (b ^ 4) ^ 2 = b ^ 8 by ring]
  have h2 : a ^ 2 ≤ b ^ 2 := by
    apply le_of_sq_le_sq_nonneg (by positivity) (by positivity)
    linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (b ^ 2) ^ 2 = b ^ 4 by ring]
  exact le_of_sq_le_sq_nonneg ha hb h2

end QfChenLogSupportAux

theorem Conjectures.Goldbach.QuadraticFieldsChenLogSupportFloor : (by
    classical
    exact
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → 12 ∣ N →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
        ∀ M : ℕ, 0 < M →
          (∀ p ∈ Finset.Icc (N/3) (2*N/3), p.Prime → ∀ q r : ℕ,
            q.Prime → r.Prime → q<r → N-p=q*r → q ∣ M ∧ r ∣ M) →
          c * Real.sqrt ((N : ℝ)/Real.log (Real.log (N : ℝ))) ≤ Real.log (M : ℝ)) := by
  classical
  have hchen_pair := Conjectures.Goldbach.QuadraticFieldsChenPairSupport (by
    obtain ⟨c, hc, N₀, hN₀, hgood⟩ := Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen
    refine ⟨c, hc, N₀, hN₀, ?_⟩
    intro N hN h12
    refine le_trans (hgood N hN h12) (le_of_eq ?_)
    refine congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_)
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter])
  obtain ⟨c₀, hc₀, N₀, hN₀, hchoose⟩ := hchen_pair
  let K : ℕ := Nat.ceil (256 / c₀) + 1
  let N₁ : ℕ := max N₀ (max 12 (K ^ 8))
  refine ⟨Real.sqrt (2 * c₀) / 8, by positivity, N₁, le_trans (le_max_left 12 (K ^ 8)) (le_max_right N₀ _), ?_⟩
  intro N hN h12 hnog M hM hMem
  have hN_ge_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_12 : 12 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_ge_K8 : K ^ 8 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  let x : ℝ := (N : ℝ)
  let ω : ℕ := M.primeFactors.card
  let y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hx_ge_12 : (12 : ℝ) ≤ x := by
    have hcast : ((12 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_12
    have h12r : ((12 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
    rwa [h12r] at hcast
  have hx_pos : (0 : ℝ) < x := by linarith
  have hexp_lt : Real.exp 1 < x := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
  have hlogx_gt_1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlogx_pos : 0 < Real.log x := by linarith
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt_1
  have hdenom_pos : 0 < (Real.log x) ^ 2 * Real.log (Real.log x) := by positivity
  have hy_pos : 0 < y :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
  have hy2 : y ^ 2 = Real.sqrt (Real.sqrt x) :=
    Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt x))
  have hy4 : y ^ 4 = Real.sqrt x := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt x)) ^ 2 := by rw [hy2]
      _ = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy8 : y ^ 8 = x := by
    calc
      y ^ 8 = (y ^ 4) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hy4]
      _ = x := Real.sq_sqrt hx_pos.le
  have hK8_le_y8 : (K : ℝ) ^ 8 ≤ y ^ 8 := by
    rw [hy8]
    have hcast : ((K ^ 8 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_K8
    rwa [Nat.cast_pow] at hcast
  have hK_le_y : (K : ℝ) ≤ y :=
    QfChenLogSupportAux.le_of_pow8_le_pow8_nonneg (by positivity) hy_pos.le hK8_le_y8
  have hceil_le : 256 / c₀ ≤ (K : ℝ) := by
    have h1 : 256 / c₀ ≤ (Nat.ceil (256 / c₀) : ℝ) := Nat.le_ceil (256 / c₀)
    have h2 : (K : ℝ) = (Nat.ceil (256 / c₀) : ℝ) + 1 := by
      simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  have h256_le : 256 ≤ c₀ * y := by
    have hdiv_le : 256 / c₀ ≤ y := le_trans hceil_le hK_le_y
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hc₀.le
    rw [div_mul_cancel₀ (256 : ℝ) hc₀.ne'] at hmul
    linarith
  have h512_le : 512 * y ^ 3 ≤ 2 * c₀ * y ^ 4 := by
    have h := mul_le_mul_of_nonneg_right
      (show (512 : ℝ) ≤ 2 * c₀ * y by linarith) (by positivity : (0 : ℝ) ≤ y ^ 3)
    linarith [show 2 * c₀ * y * y ^ 3 = 2 * c₀ * y ^ 4 by ring]
  have hlogx_eq : Real.log x = 8 * Real.log y := by
    rw [← hy8, Real.log_pow y 8]
    have h8 : ((8 : ℕ) : ℝ) = (8 : ℝ) := by norm_num
    rw [h8]
  have hlogy_le : Real.log y ≤ y := by
    have h := Real.log_le_sub_one_of_pos hy_pos
    linarith
  have hlogx_le : Real.log x ≤ 8 * y := by linarith
  have hllx_le : Real.log (Real.log x) ≤ 8 * y := by
    have h := Real.log_le_sub_one_of_pos hlogx_pos
    linarith
  have hlogx_sq_le : (Real.log x) ^ 2 ≤ (8 * y) ^ 2 := by
    have h := mul_le_mul hlogx_le hlogx_le hlogx_pos.le (by positivity)
    linarith [show (Real.log x) ^ 2 = Real.log x * Real.log x by ring,
              show (8 * y) ^ 2 = (8 * y) * (8 * y) by ring]
  have hdenom_le : (Real.log x) ^ 2 * Real.log (Real.log x) ≤ 512 * y ^ 3 := by
    have h := mul_le_mul hlogx_sq_le hllx_le hllx_pos.le (by positivity)
    linarith [show (8 * y) ^ 2 * (8 * y) = 512 * y ^ 3 by ring]
  have hdenom_le_2c0 : (Real.log x) ^ 2 * Real.log (Real.log x) ≤ 2 * c₀ * y ^ 4 :=
    le_trans hdenom_le h512_le
  have hch := hchoose N hN_ge_N₀ h12 hnog M hM hMem
  have hch_upper := QfChenLogSupportAux.choose_two_le_sq_div_two ω
  have hsq_div : c₀ * x / ((Real.log x) ^ 2 * Real.log (Real.log x)) ≤ (ω : ℝ) ^ 2 / 2 :=
    le_trans hch hch_upper
  have hsq_mul : 2 * c₀ * x ≤ (ω : ℝ) ^ 2 * ((Real.log x) ^ 2 * Real.log (Real.log x)) := by
    have h1 := mul_le_mul_of_nonneg_right hsq_div hdenom_pos.le
    rw [div_mul_cancel₀ (c₀ * x) hdenom_pos.ne'] at h1
    linarith
  have hy4_le_w2 : y ^ 4 ≤ (ω : ℝ) ^ 2 := by
    have hmul_y4 := mul_le_mul_of_nonneg_right hdenom_le_2c0 (by positivity : (0 : ℝ) ≤ y ^ 4)
    have h1 : y ^ 4 * ((Real.log x) ^ 2 * Real.log (Real.log x)) ≤
        (ω : ℝ) ^ 2 * ((Real.log x) ^ 2 * Real.log (Real.log x)) := by
      calc
        y ^ 4 * ((Real.log x) ^ 2 * Real.log (Real.log x))
          = ((Real.log x) ^ 2 * Real.log (Real.log x)) * y ^ 4 := by ring
        _ ≤ (2 * c₀ * y ^ 4) * y ^ 4 := hmul_y4
        _ = 2 * c₀ * y ^ 8 := by ring
        _ = 2 * c₀ * x := by rw [hy8]
        _ ≤ (ω : ℝ) ^ 2 * ((Real.log x) ^ 2 * Real.log (Real.log x)) := hsq_mul
    exact le_of_mul_le_mul_right h1 hdenom_pos
  have hy2_le_w : y ^ 2 ≤ (ω : ℝ) := by
    apply QfChenLogSupportAux.le_of_sq_le_sq_nonneg (by positivity) (by positivity)
    linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring]
  have hlogw_ge : Real.log x / 4 ≤ Real.log (ω : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < y ^ 2) hy2_le_w
    rw [Real.log_pow y 2] at h
    have h2r : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2r] at h
    linarith
  have htarget_sq :
      (Real.sqrt (2 * c₀) * Real.sqrt (x / Real.log (Real.log x))) ^ 2 ≤
        ((ω : ℝ) * Real.log x) ^ 2 := by
    have h1 : (Real.sqrt (2 * c₀) * Real.sqrt (x / Real.log (Real.log x))) ^ 2 =
        2 * c₀ * (x / Real.log (Real.log x)) := by
      calc
        (Real.sqrt (2 * c₀) * Real.sqrt (x / Real.log (Real.log x))) ^ 2
          = (Real.sqrt (2 * c₀)) ^ 2 * (Real.sqrt (x / Real.log (Real.log x))) ^ 2 := by ring
        _ = (2 * c₀) * (x / Real.log (Real.log x)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [h1]
    have hmul_llx : 2 * c₀ * (x / Real.log (Real.log x)) * Real.log (Real.log x) ≤
        ((ω : ℝ) * Real.log x) ^ 2 * Real.log (Real.log x) := by
      calc
        2 * c₀ * (x / Real.log (Real.log x)) * Real.log (Real.log x)
          = 2 * c₀ * (x / Real.log (Real.log x) * Real.log (Real.log x)) := by ring
        _ = 2 * c₀ * x := by rw [div_mul_cancel₀ x hllx_pos.ne']
        _ ≤ (ω : ℝ) ^ 2 * ((Real.log x) ^ 2 * Real.log (Real.log x)) := hsq_mul
        _ = ((ω : ℝ) * Real.log x) ^ 2 * Real.log (Real.log x) := by ring
    exact le_of_mul_le_mul_right hmul_llx hllx_pos
  have hw_logx :
      Real.sqrt (2 * c₀) * Real.sqrt (x / Real.log (Real.log x)) ≤ (ω : ℝ) * Real.log x :=
    QfChenLogSupportAux.le_of_sq_le_sq_nonneg (by positivity) (by positivity) htarget_sq
  have hfact_le_M : ω.factorial ≤ M := by
    have h1 : ω.factorial ≤ ∏ p ∈ M.primeFactors, p :=
      QfChenLogSupportAux.factorial_le_prod_of_pos M.primeFactors
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    exact le_trans h1 (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M))
  have hpow_le_M2 : ω ^ ω ≤ M ^ 2 := by
    have hsq : ω.factorial ^ 2 ≤ M ^ 2 := by
      calc
        ω.factorial ^ 2 = ω.factorial * ω.factorial := by ring
        _ ≤ M * M := Nat.mul_le_mul hfact_le_M hfact_le_M
        _ = M ^ 2 := by ring
    exact le_trans (QfChenLogSupportAux.pow_le_factorial_sq ω) hsq
  have hpow_real : (ω : ℝ) ^ ω ≤ (M : ℝ) ^ 2 := by
    have hcast : ((ω ^ ω : ℕ) : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hpow_le_M2
    rwa [Nat.cast_pow, Nat.cast_pow] at hcast
  have hw_pos : (0 : ℝ) < (ω : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < y ^ 2) hy2_le_w
  have hlogM_ge : (ω : ℝ) * Real.log (ω : ℝ) ≤ 2 * Real.log (M : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (ω : ℝ) ^ ω) hpow_real
    rw [Real.log_pow (ω : ℝ) ω, Real.log_pow (M : ℝ) 2] at h
    have h2r : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rwa [h2r] at h
  have hfinal : (ω : ℝ) * Real.log x / 4 ≤ 2 * Real.log (M : ℝ) := by
    have h1 : (ω : ℝ) * (Real.log x / 4) ≤ (ω : ℝ) * Real.log (ω : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hlogw_ge hw_pos.le
      linarith
    linarith [show (ω : ℝ) * (Real.log x / 4) = (ω : ℝ) * Real.log x / 4 by ring]
  linarith [show Real.sqrt (2 * c₀) / 8 * Real.sqrt (x / Real.log (Real.log x)) =
              Real.sqrt (2 * c₀) * Real.sqrt (x / Real.log (Real.log x)) / 8 by ring]
