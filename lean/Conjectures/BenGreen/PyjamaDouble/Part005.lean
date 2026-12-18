import Conjectures.BenGreen.PyjamaDouble.Part004

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)




















namespace OMA.Port25

open Complex ComplexConjugate




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def gRe (e : ℂ) (φ : ℝ) : ℝ := e.re * Real.cos φ - e.im * Real.sin φ


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def gIm (e : ℂ) (φ : ℝ) : ℝ := e.re * Real.sin φ + e.im * Real.cos φ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exp_mul_I_mul (e : ℂ) (φ : ℝ) :
    Complex.exp (φ * I) * e = ⟨gRe e φ, gIm e φ⟩ := by
  apply Complex.ext
  · simp only [gRe, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [gIm, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRe_eq (e : ℂ) (φ : ℝ) : gRe e φ = (Complex.exp (φ * I) * e).re := by
  rw [exp_mul_I_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma continuous_gRe (e : ℂ) : Continuous (gRe e) := by
  unfold gRe; fun_prop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hasDerivAt_gRe (e : ℂ) (φ : ℝ) : HasDerivAt (gRe e) (-gIm e φ) φ := by
  have h := ((Real.hasDerivAt_cos φ).const_mul e.re).sub ((Real.hasDerivAt_sin φ).const_mul e.im)
  have h' : -gIm e φ = e.re * -Real.sin φ - e.im * Real.cos φ := by unfold gIm; ring
  rw [h']
  exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRe_sq_add_gIm_sq (e : ℂ) (φ : ℝ) : gRe e φ ^ 2 + gIm e φ ^ 2 = ‖e‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hs := Real.sin_sq_add_cos_sq φ
  simp only [gRe, gIm]
  nlinarith [hs]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (a * I) - Complex.exp (b * I)‖ ≤ |a - b| := by
  have h : Complex.exp (a * I) - Complex.exp (b * I) =
      Complex.exp (b * I) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma abs_gRe_sub_le (e : ℂ) (a b : ℝ) : |gRe e a - gRe e b| ≤ ‖e‖ * |a - b| := by
  rw [gRe_eq, gRe_eq, ← Complex.sub_re, ← sub_mul]
  calc |((Complex.exp (a * I) - Complex.exp (b * I)) * e).re|
      ≤ ‖(Complex.exp (a * I) - Complex.exp (b * I)) * e‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.exp (a * I) - Complex.exp (b * I)‖ * ‖e‖ := norm_mul _ _
    _ ≤ |a - b| * ‖e‖ := by gcongr; exact norm_exp_sub_exp_le a b
    _ = ‖e‖ * |a - b| := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma abs_gIm_sub_le (e : ℂ) (a b : ℝ) : |gIm e a - gIm e b| ≤ ‖e‖ * |a - b| := by
  have ha : gIm e a = (Complex.exp (a * I) * e).im := by rw [exp_mul_I_mul]
  have hb : gIm e b = (Complex.exp (b * I) * e).im := by rw [exp_mul_I_mul]
  rw [ha, hb, ← Complex.sub_im, ← sub_mul]
  calc |((Complex.exp (a * I) - Complex.exp (b * I)) * e).im|
      ≤ ‖(Complex.exp (a * I) - Complex.exp (b * I)) * e‖ := Complex.abs_im_le_norm _
    _ = ‖Complex.exp (a * I) - Complex.exp (b * I)‖ * ‖e‖ := norm_mul _ _
    _ ≤ |a - b| * ‖e‖ := by gcongr; exact norm_exp_sub_exp_le a b
    _ = ‖e‖ * |a - b| := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRe_neg_pi_div_two (e : ℂ) : gRe e (-(Real.pi / 2)) = e.im := by
  simp [gRe]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRe_pi_div_two (e : ℂ) : gRe e (Real.pi / 2) = -e.im := by
  simp [gRe]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_zero_gRe (e : ℂ) :
    ∃ φ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), gRe e φ₀ = 0 := by
  have hab : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hc : ContinuousOn (gRe e) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (continuous_gRe e).continuousOn
  rcases le_total 0 e.im with h | h
  · have hmem : (0 : ℝ) ∈ Set.Icc (gRe e (Real.pi / 2)) (gRe e (-(Real.pi / 2))) := by
      rw [gRe_pi_div_two, gRe_neg_pi_div_two]; constructor <;> linarith
    obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc' hab hc hmem
    exact ⟨φ, hφ, h0⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (gRe e (-(Real.pi / 2))) (gRe e (Real.pi / 2)) := by
      rw [gRe_pi_div_two, gRe_neg_pi_div_two]; constructor <;> linarith
    obtain ⟨φ, hφ, h0⟩ := intermediate_value_Icc hab hc hmem
    exact ⟨φ, hφ, h0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma abs_gIm_of_gRe_eq_zero {e : ℂ} {φ : ℝ} (h : gRe e φ = 0) : |gIm e φ| = ‖e‖ := by
  have h2 := gRe_sq_add_gIm_sq e φ
  rw [h] at h2
  have h3 : gIm e φ ^ 2 = ‖e‖ ^ 2 := by linarith
  rw [← Real.sqrt_sq (norm_nonneg e), ← h3, Real.sqrt_sq_eq_abs]



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_near_int_of_up {ε : ℝ} (y : ℕ → ℝ) (M : ℕ)
    (hstep : ∀ m < M, |y (m + 1) - y m| < ε) (hspan : y 0 + 1 ≤ y M) :
    ∃ m ≤ M, ∃ n : ℤ, |y m - n| < ε / 2 := by
  classical
  set n : ℤ := ⌈y 0⌉ with hn
  have hn1 : y 0 ≤ n := Int.le_ceil _
  have hn2 : (n : ℝ) < y 0 + 1 := Int.ceil_lt_add_one _
  have hex : ∃ m, (n : ℝ) ≤ y m ∧ m ≤ M := ⟨M, by linarith, le_refl _⟩
  obtain ⟨hm₀a, hm₀b⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · refine ⟨0, Nat.zero_le _, n, ?_⟩
    rw [h0] at hm₀a
    have hε : 0 < ε := by
      have := hstep 0 (by
        rcases Nat.eq_zero_or_pos M with hM | hM
        · rw [hM] at hspan; linarith
        · exact hM)
      linarith [abs_nonneg (y 1 - y 0)]
    rw [abs_lt]; constructor <;> linarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hm] at hm₀a hm₀b
    have hprev : ¬ ((n : ℝ) ≤ y m ∧ m ≤ M) := Nat.find_min hex (by omega)
    have hmM : m < M := by omega
    have hlt : y m < n := by
      by_contra hc
      exact hprev ⟨le_of_not_gt hc, hmM.le⟩
    have hs := hstep m hmM
    rw [abs_lt] at hs
    by_cases hcase : y (m + 1) - n < n - y m
    · refine ⟨m + 1, hm₀b, n, ?_⟩
      rw [abs_lt]; constructor <;> linarith
    · refine ⟨m, hmM.le, n, ?_⟩
      rw [abs_lt]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_near_int_of_steps {ε : ℝ} (y : ℕ → ℝ) (M : ℕ)
    (hstep : ∀ m < M, |y (m + 1) - y m| < ε) (hspan : 1 ≤ |y M - y 0|) :
    ∃ m ≤ M, ∃ n : ℤ, |y m - n| < ε / 2 := by
  rcases le_or_gt 0 (y M - y 0) with h | h
  · rw [abs_of_nonneg h] at hspan
    exact exists_near_int_of_up y M hstep (by linarith)
  · rw [abs_of_neg h] at hspan
    have hstep' : ∀ m < M, |(-y (m + 1)) - (-y m)| < ε := by
      intro m hm
      rw [show (-y (m + 1)) - (-y m) = -(y (m + 1) - y m) by ring, abs_neg]
      exact hstep m hm
    obtain ⟨m, hm, n, hn⟩ := exists_near_int_of_up (fun m => -y m) M hstep' (by simp; linarith)
    refine ⟨m, hm, -n, ?_⟩
    rw [show y m - ((-n : ℤ) : ℝ) = -((-y m) - n) by push_cast; ring, abs_neg]
    exact hn




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def cφ (q : ℕ) (φ : ℝ) : GaussianInt :=
  gRound ((q : ℂ) * Complex.exp (((φ / 2 : ℝ) : ℂ) * I))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_gRound_sub_le (x : ℂ) : ‖(gRound x : ℂ) - x‖ ≤ 1 := by
  calc ‖(gRound x : ℂ) - x‖ ≤ |((gRound x : ℂ) - x).re| + |((gRound x : ℂ) - x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / 2 + 1 / 2 := by
        rw [Complex.sub_re, Complex.sub_im, gRound_re, gRound_im]
        gcongr
        · rw [abs_sub_comm]; exact abs_sub_round _
        · rw [abs_sub_comm]; exact abs_sub_round _
    _ = 1 := by norm_num

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rat_rot_approx {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    (cφ q φ : ℂ) ≠ 0 ∧ ‖(cφ q φ : ℂ)‖ ≤ q + 1 ∧
      ‖(cφ q φ : ℂ) / conj (cφ q φ : ℂ) - Complex.exp (φ * I)‖ ≤ 2 / (q - 1) := by
  set w₀ : ℂ := Complex.exp (((φ / 2 : ℝ) : ℂ) * I) with hw₀
  have hw : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  set c : ℂ := (cφ q φ : ℂ) with hc
  set d : ℂ := c - q * w₀ with hd
  have hd1 : ‖d‖ ≤ 1 := norm_gRound_sub_le _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqw : ‖(q : ℂ) * w₀‖ = q := by rw [norm_mul, hw, mul_one, Complex.norm_natCast]
  have hcd : c = q * w₀ + d := by rw [hd]; ring
  have hc_lo : (q : ℝ) - 1 ≤ ‖c‖ := by
    have h1 : ‖(q : ℂ) * w₀‖ ≤ ‖c‖ + ‖d‖ := by
      calc ‖(q : ℂ) * w₀‖ = ‖c - d‖ := by rw [hcd]; ring_nf
        _ ≤ ‖c‖ + ‖d‖ := norm_sub_le _ _
    linarith
  have hc_hi : ‖c‖ ≤ q + 1 := by
    calc ‖c‖ = ‖(q : ℂ) * w₀ + d‖ := by rw [hcd]
      _ ≤ ‖(q : ℂ) * w₀‖ + ‖d‖ := norm_add_le _ _
      _ ≤ q + 1 := by rw [hqw]; linarith
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc_lo
    linarith
  refine ⟨hc0, hc_hi, ?_⟩
  have hcc0 : conj c ≠ 0 := (map_ne_zero _).mpr hc0
  have hw0 : w₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  have hww : w₀ * conj w₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  have hcw0 : conj w₀ ≠ 0 := (map_ne_zero _).mpr hw0
  have hsq : Complex.exp (φ * I) = w₀ ^ 2 := by
    rw [hw₀, sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  set z : ℂ := c * conj w₀ with hz
  have hzc : conj z = conj c * w₀ := by rw [hz, map_mul, Complex.conj_conj]
  have hident : c / conj c - Complex.exp (φ * I) = (z - conj z) / (conj c * conj w₀) := by
    rw [hsq, hzc, hz]
    field_simp
    linear_combination (-(conj c * w₀)) * hww
  have hzim : z.im = (d * conj w₀).im := by
    have : z = (q : ℂ) + d * conj w₀ := by
      rw [hz, hcd, add_mul, mul_assoc, hww, mul_one]
    rw [this, Complex.add_im, Complex.natCast_im, zero_add]
  have hden : ‖conj c * conj w₀‖ = ‖c‖ := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_conj, hw, mul_one]
  rw [hident, Complex.sub_conj, norm_div, hden]
  have hnum : ‖((2 * z.im : ℝ) : ℂ) * I‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2), hzim]
    have : |(d * conj w₀).im| ≤ 1 := by
      calc |(d * conj w₀).im| ≤ ‖d * conj w₀‖ := Complex.abs_im_le_norm _
        _ = ‖d‖ := by rw [norm_mul, Complex.norm_conj, hw, mul_one]
        _ ≤ 1 := hd1
    linarith
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  calc ‖((2 * z.im : ℝ) : ℂ) * I‖ / ‖c‖ ≤ 2 / ‖c‖ := by gcongr
    _ ≤ 2 / (q - 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hc_lo


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def rotPair (q : ℕ) (φ : ℝ) : GaussianInt × GaussianInt :=
  (cφ q φ, star (cφ q φ))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rotPair_div (q : ℕ) (φ : ℝ) :
    ((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ) = (cφ q φ : ℂ) / conj (cφ q φ : ℂ) := by
  simp [rotPair, GaussianInt.toComplex_star]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma re_rotPair_close {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) (e : ℂ) :
    |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re - gRe e φ| ≤ 2 / (q - 1) * ‖e‖ := by
  rw [rotPair_div, gRe_eq, ← Complex.sub_re, ← sub_mul]
  obtain ⟨_, _, h3⟩ := rat_rot_approx hq φ
  calc |(((cφ q φ : ℂ) / conj (cφ q φ : ℂ) - Complex.exp (φ * I)) * e).re|
      ≤ ‖((cφ q φ : ℂ) / conj (cφ q φ : ℂ) - Complex.exp (φ * I)) * e‖ :=
        Complex.abs_re_le_norm _
    _ = ‖(cφ q φ : ℂ) / conj (cφ q φ : ℂ) - Complex.exp (φ * I)‖ * ‖e‖ := norm_mul _ _
    _ ≤ 2 / (q - 1) * ‖e‖ := by gcongr




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma exists_nat_near {x : ℝ} (hx : 0 ≤ x) : ∃ m : ℕ, |(m : ℝ) - x| ≤ 1 / 2 ∧ (m : ℝ) ≤ x + 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋₊, ?_, Nat.floor_le (by linarith)⟩
  have h1 := Nat.floor_le (show 0 ≤ x + 1 / 2 by linarith)
  have h2 := Nat.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma small_disc {ε : ℝ} (hε : 0 < ε) {e : ℂ} (he : ‖e‖ ≤ 16) :
    ∃ m ∈ Finset.range (⌈16 * Real.pi / ε⌉₊ + 1),
      |gRe e (-(Real.pi / 2) + m * (ε / 16))| ≤ ε / 2 := by
  obtain ⟨φ₀, ⟨hφ1, hφ2⟩, hz⟩ := exists_zero_gRe e
  have hε16 : 0 < ε / 16 := by positivity
  set x : ℝ := (φ₀ + Real.pi / 2) / (ε / 16) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hε16.le
  obtain ⟨m, hm1, hm2⟩ := exists_nat_near hx0
  refine ⟨m, ?_, ?_⟩
  · rw [Finset.mem_range]
    have hxle : x ≤ 16 * Real.pi / ε := by
      rw [hx, div_le_div_iff₀ hε16 hε]
      nlinarith [Real.pi_pos]
    have hc := Nat.le_ceil (16 * Real.pi / ε)
    have : (m : ℝ) < ⌈16 * Real.pi / ε⌉₊ + 1 := by linarith
    exact_mod_cast this
  · have hdist : |(-(Real.pi / 2) + m * (ε / 16)) - φ₀| ≤ ε / 32 := by
      have : (-(Real.pi / 2) + m * (ε / 16)) - φ₀ = ((m : ℝ) - x) * (ε / 16) := by
        rw [hx]; field_simp; ring
      rw [this, abs_mul, abs_of_pos hε16]
      nlinarith [hm1]
    calc |gRe e (-(Real.pi / 2) + m * (ε / 16))|
        = |gRe e (-(Real.pi / 2) + m * (ε / 16)) - gRe e φ₀| := by rw [hz, sub_zero]
      _ ≤ ‖e‖ * |(-(Real.pi / 2) + m * (ε / 16)) - φ₀| := abs_gRe_sub_le e _ _
      _ ≤ 16 * (ε / 32) := by gcongr
      _ = ε / 2 := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma annulus {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) {k : ℕ} (hk : 4 ≤ k) {e : ℂ}
    (he1 : (2 : ℝ) ^ k ≤ ‖e‖) (he2 : ‖e‖ < 2 ^ (k + 1)) :
    ∃ i ∈ Finset.range 17, ∃ m ∈ Finset.range (⌈4 / ε⌉₊ + 1), ∃ n : ℤ,
      |gRe e (-(Real.pi / 2) + i * (Real.pi / 16) + m * (ε / 2 ^ (k + 1))) - n| < ε / 2 := by
  obtain ⟨φ₀, ⟨hφ1, hφ2⟩, hz⟩ := exists_zero_gRe e
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  have hpi16 : 0 < Real.pi / 16 := by positivity
  set x : ℝ := (φ₀ + Real.pi / 2) / (Real.pi / 16) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hpi16.le
  obtain ⟨i, hi1, hi2⟩ := exists_nat_near hx0
  have hx16 : x ≤ 16 := by
    rw [hx, div_le_iff₀ hpi16]; linarith
  have hi16 : i < 17 := by
    have : (i : ℝ) < 17 := by linarith
    exact_mod_cast this
  set β : ℝ := -(Real.pi / 2) + i * (Real.pi / 16) with hβ
  have hβφ : |β - φ₀| ≤ Real.pi / 32 := by
    have : β - φ₀ = ((i : ℝ) - x) * (Real.pi / 16) := by
      rw [hβ, hx]; field_simp; ring
    rw [this, abs_mul, abs_of_pos hpi16]
    nlinarith [hi1]
  set M : ℕ := ⌈4 / ε⌉₊ with hM
  have h2k : (32 : ℝ) ≤ 2 ^ (k + 1) := by
    have : (2 : ℝ) ^ 5 ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  have h2kpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  set dk : ℝ := ε / 2 ^ (k + 1) with hdk
  have hdk0 : 0 < dk := by positivity
  have hMge : 4 / ε ≤ M := Nat.le_ceil _
  have hMle : (M : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMdk_lo : 2 / 2 ^ k ≤ M * dk := by
    have : 4 / ε * dk = 2 / 2 ^ k := by
      rw [hdk, pow_succ]; field_simp; ring
    rw [← this]; gcongr
  have hMdk_hi : M * dk ≤ 0.13 := by
    have h1 : M * dk ≤ (4 / ε + 1) * dk := by gcongr
    have h2 : (4 / ε + 1) * dk = (4 + ε) / 2 ^ (k + 1) := by
      rw [hdk]; field_simp
    rw [h2] at h1
    have h3 : (4 + ε) / 2 ^ (k + 1) ≤ (4 + ε) / 32 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) h2k
    linarith
  
  set y : ℕ → ℝ := fun m => gRe e (β + m * dk) with hy
  have hstep : ∀ m < M, |y (m + 1) - y m| < ε := by
    intro m _
    have h := abs_gRe_sub_le e (β + ((m + 1 : ℕ) : ℝ) * dk) (β + m * dk)
    have hd : |(β + ((m + 1 : ℕ) : ℝ) * dk) - (β + m * dk)| = dk := by
      push_cast; rw [show β + (m + 1) * dk - (β + m * dk) = dk by ring, abs_of_pos hdk0]
    rw [hd] at h
    have : ‖e‖ * dk < ε := by
      calc ‖e‖ * dk < 2 ^ (k + 1) * dk := by gcongr
        _ = ε := by rw [hdk]; field_simp
    exact lt_of_le_of_lt h this
  have hspan : 1 ≤ |y M - y 0| := by
    have hlt : β < β + M * dk := by
      have : 0 < (M : ℝ) * dk := by
        have : (0 : ℝ) < 2 / 2 ^ k := by positivity
        linarith
      linarith
    obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (gRe e) (fun x => -gIm e x) hlt
      (continuous_gRe e).continuousOn (fun x _ => hasDerivAt_gRe e x)
    have hMdkpos : 0 < (M : ℝ) * dk := by
      have : (0 : ℝ) < 2 / 2 ^ k := by positivity
      linarith
    have hyM : y M - y 0 = -gIm e ξ * (M * dk) := by
      have hden : β + M * dk - β = M * dk := by ring
      rw [hden] at hξ
      simp only [hy, Nat.cast_zero, zero_mul, add_zero]
      rw [hξ, div_mul_cancel₀ _ hMdkpos.ne']
    have hξφ : |ξ - φ₀| ≤ 0.23 := by
      have h1 : |ξ - β| ≤ M * dk := by
        rw [abs_le]; constructor <;> linarith
      calc |ξ - φ₀| = |(ξ - β) + (β - φ₀)| := by ring_nf
        _ ≤ |ξ - β| + |β - φ₀| := abs_add_le _ _
        _ ≤ 0.13 + Real.pi / 32 := by linarith
        _ ≤ 0.23 := by linarith
    have hgI : ‖e‖ / 2 ≤ |gIm e ξ| := by
      have h0 := abs_gIm_of_gRe_eq_zero hz
      have h1 := abs_gIm_sub_le e ξ φ₀
      have h2 : |gIm e φ₀| ≤ |gIm e ξ| + |gIm e ξ - gIm e φ₀| := by
        calc |gIm e φ₀| = |gIm e ξ - (gIm e ξ - gIm e φ₀)| := by ring_nf
          _ ≤ |gIm e ξ| + |gIm e ξ - gIm e φ₀| := abs_sub _ _
      have h3 : ‖e‖ * |ξ - φ₀| ≤ ‖e‖ * 0.23 := by gcongr
      nlinarith [norm_nonneg e]
    rw [hyM, abs_mul, abs_neg, abs_of_pos hMdkpos]
    calc (1 : ℝ) = (2 ^ k / 2) * (2 / 2 ^ k) := by field_simp
      _ ≤ (‖e‖ / 2) * (M * dk) := by
          gcongr
      _ ≤ |gIm e ξ| * (M * dk) := by
          have : 0 ≤ (M : ℝ) * dk := by positivity
          gcongr
  obtain ⟨m, hm, n, hn⟩ := exists_near_int_of_steps y M hstep hspan
  refine ⟨i, Finset.mem_range.mpr hi16, m, Finset.mem_range.mpr (by omega), n, ?_⟩
  simpa [hy, hβ, add_assoc] using hn




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def smallAngles (ε : ℝ) : Finset ℝ :=
  (Finset.range (⌈16 * Real.pi / ε⌉₊ + 1)).image (fun m : ℕ => -(Real.pi / 2) + m * (ε / 16))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def annAngles (ε R : ℝ) : Finset ℝ :=
  ((Finset.Icc 4 (Nat.log 2 ⌊R⌋₊)) ×ˢ (Finset.range 17 ×ˢ Finset.range (⌈4 / ε⌉₊ + 1))).image
    (fun x : ℕ × ℕ × ℕ => -(Real.pi / 2) + x.2.1 * (Real.pi / 16) + x.2.2 * (ε / 2 ^ (x.1 + 1)))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def qPar (ε R : ℝ) : ℕ := ⌈128 * R / ε⌉₊ + 2


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def discSet (ε R : ℝ) : Finset (GaussianInt × GaussianInt) := by
  classical
  exact insert (1, 1) ((smallAngles ε ∪ annAngles ε R).image (rotPair (qPar ε R)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mem_discSet_of_angle {ε R φ : ℝ} (h : φ ∈ smallAngles ε ∪ annAngles ε R) :
    rotPair (qPar ε R) φ ∈ discSet ε R := by
  classical
  unfold discSet
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨φ, h, rfl⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem disc_cover {ε R : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 10) (hR : 16 ≤ R) :
    ((1 : GaussianInt), (1 : GaussianInt)) ∈ discSet ε R ∧
    (∀ p ∈ discSet ε R, (p.2 : ℂ) ≠ 0 ∧ ‖(p.1 : ℂ)‖ = ‖(p.2 : ℂ)‖ ∧
      ‖(p.2 : ℂ)‖ ≤ 128 * R / ε + 4) ∧
    (∀ e : ℂ, ‖e‖ ≤ R → ∃ p ∈ discSet ε R, InStripe ε ((p.1 : ℂ) / p.2) e) ∧
    ((discSet ε R).card : ℝ) ≤
      3 + 16 * Real.pi / ε + 17 * (4 / ε + 2) * ((Nat.log 2 ⌊R⌋₊ : ℝ) + 1) := by
  classical
  have hR0 : 0 < R := by linarith
  set q := qPar ε R with hqdef
  have hq2 : 2 ≤ q := by rw [hqdef, qPar]; omega
  have hqr : (q : ℝ) ≤ 128 * R / ε + 3 := by
    rw [hqdef, qPar]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 128 * R / ε by positivity)
    linarith
  have hqr' : 128 * R / ε + 1 ≤ (q : ℝ) - 1 := by
    rw [hqdef, qPar]; push_cast
    have := Nat.le_ceil (128 * R / ε)
    linarith
  
  have happrox : ∀ φ : ℝ, ∀ e : ℂ, ‖e‖ ≤ R →
      |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re - gRe e φ| ≤ ε / 64 := by
    intro φ e he
    refine (re_rotPair_close hq2 φ e).trans ?_
    have hq1 : 0 < (q : ℝ) - 1 := by linarith [show (0:ℝ) < 128 * R / ε + 1 by positivity]
    calc 2 / ((q : ℝ) - 1) * ‖e‖ ≤ 2 / ((q : ℝ) - 1) * R := by gcongr
      _ ≤ 2 / (128 * R / ε) * R := by
          gcongr
          linarith
      _ = ε / 64 := by field_simp; ring
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · 
    intro p hp
    unfold discSet at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine ⟨by simp [GaussianInt.toComplex_one], rfl, ?_⟩
      rw [GaussianInt.toComplex_one, norm_one]
      have : 0 ≤ 128 * R / ε := by positivity
      linarith
    · obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨h1, h2, _⟩ := rat_rot_approx hq2 φ
      simp only [rotPair, GaussianInt.toComplex_star]
      refine ⟨(map_ne_zero _).mpr h1, (Complex.norm_conj _).symm, ?_⟩
      rw [Complex.norm_conj]
      linarith
  · 
    intro e he
    by_cases hsmall : ‖e‖ ≤ 16
    · obtain ⟨m, hm, hg⟩ := small_disc hε hsmall
      set φ := -(Real.pi / 2) + m * (ε / 16)
      have hφ : φ ∈ smallAngles ε ∪ annAngles ε R :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      refine ⟨rotPair q φ, mem_discSet_of_angle hφ, 0, ?_⟩
      have h := happrox φ e he
      push_cast
      rw [sub_zero]
      calc |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re|
          ≤ |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re - gRe e φ| + |gRe e φ| := by
            have := abs_sub_abs_le_abs_sub
              ((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re (gRe e φ)
            linarith
        _ ≤ ε / 64 + ε / 2 := add_le_add h hg
        _ < ε := by linarith
    · push Not at hsmall
      set k := Nat.log 2 ⌊‖e‖⌋₊ with hk
      have hfl16 : 16 ≤ ⌊‖e‖⌋₊ := Nat.le_floor (by exact_mod_cast hsmall.le)
      have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hfl16)
      have hflpos : ⌊‖e‖⌋₊ ≠ 0 := by omega
      have he1 : (2 : ℝ) ^ k ≤ ‖e‖ := by
        have h1 : 2 ^ k ≤ ⌊‖e‖⌋₊ := Nat.pow_log_le_self 2 hflpos
        have h2 : (⌊‖e‖⌋₊ : ℝ) ≤ ‖e‖ := Nat.floor_le (norm_nonneg _)
        calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ⌊‖e‖⌋₊ := by exact_mod_cast h1
          _ ≤ ‖e‖ := h2
      have he2 : ‖e‖ < 2 ^ (k + 1) := by
        have h1 : ⌊‖e‖⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have h2 : ‖e‖ < ⌊‖e‖⌋₊ + 1 := Nat.lt_floor_add_one _
        have h3 : ((⌊‖e‖⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h3
        linarith
      have hkR : k ≤ Nat.log 2 ⌊R⌋₊ := Nat.log_mono_right (Nat.floor_le_floor he)
      obtain ⟨i, hi, m, hm, n, hn⟩ := annulus hε hε1 hk4 he1 he2
      set φ := -(Real.pi / 2) + i * (Real.pi / 16) + m * (ε / 2 ^ (k + 1))
      have hφ : φ ∈ smallAngles ε ∪ annAngles ε R := by
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(k, i, m), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hk4, hkR⟩, hi, hm⟩
      refine ⟨rotPair q φ, mem_discSet_of_angle hφ, n, ?_⟩
      have h := happrox φ e he
      calc |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re - n|
          ≤ |((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re - gRe e φ| +
            |gRe e φ - n| := by
            have := abs_sub_le ((((rotPair q φ).1 : ℂ) / ((rotPair q φ).2 : ℂ)) * e).re
              (gRe e φ) n
            linarith
        _ < ε / 64 + ε / 2 := by linarith
        _ < ε := by linarith
  · 
    have hc1 : ((smallAngles ε).card : ℝ) ≤ 16 * Real.pi / ε + 2 := by
      have h1 : (smallAngles ε).card ≤ ⌈16 * Real.pi / ε⌉₊ + 1 := by
        unfold smallAngles
        exact Finset.card_image_le.trans (by rw [Finset.card_range])
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.pi / ε by positivity)
      have h3 : ((smallAngles ε).card : ℝ) ≤ ⌈16 * Real.pi / ε⌉₊ + 1 := by exact_mod_cast h1
      linarith
    have hc2 : ((annAngles ε R).card : ℝ) ≤ 17 * (4 / ε + 2) * ((Nat.log 2 ⌊R⌋₊ : ℝ) + 1) := by
      have h1 : (annAngles ε R).card ≤
          (Nat.log 2 ⌊R⌋₊ + 1) * (17 * (⌈4 / ε⌉₊ + 1)) := by
        unfold annAngles
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Nat.card_Icc]
        gcongr
        omega
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ 4 / ε by positivity)
      have h3 : ((annAngles ε R).card : ℝ) ≤
          ((Nat.log 2 ⌊R⌋₊ : ℝ) + 1) * (17 * (⌈4 / ε⌉₊ + 1)) := by exact_mod_cast h1
      have h4 : (17 : ℝ) * (⌈4 / ε⌉₊ + 1) ≤ 17 * (4 / ε + 2) := by linarith
      have h5 : 0 ≤ (Nat.log 2 ⌊R⌋₊ : ℝ) + 1 := by positivity
      nlinarith
    have hU : (discSet ε R).card ≤ 1 + ((smallAngles ε).card + (annAngles ε R).card) := by
      unfold discSet
      calc _ ≤ ((smallAngles ε ∪ annAngles ε R).image (rotPair q)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (smallAngles ε ∪ annAngles ε R).card + 1 := by gcongr; exact Finset.card_image_le
        _ ≤ ((smallAngles ε).card + (annAngles ε R).card) + 1 := by
            gcongr; exact Finset.card_union_le _ _
        _ = 1 + ((smallAngles ε).card + (annAngles ε R).card) := by ring
    have hU' : ((discSet ε R).card : ℝ) ≤ 1 + ((smallAngles ε).card + (annAngles ε R).card) := by
      exact_mod_cast hU
    linarith

end OMA.Port25
