import Mathlib
import Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum

noncomputable section
open Finset Filter
open scoped Topology

namespace VoronoiDivisorProof

def saw (t : ℝ) : ℝ := Int.fract t - 1 / 2

def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma saw_abs (t : ℝ) : |saw t| ≤ 1 / 2 :=
  abs_le.mpr ⟨by unfold saw; linarith [Int.fract_nonneg t],
    by unfold saw; linarith [Int.fract_lt_one t]⟩

private lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add, phase, phase]

private lemma phase_exp (x : ℝ) :
    phase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold phase
  push_cast
  ring_nf

private lemma phase_re (x : ℝ) : (phase x).re = Real.cos (2 * Real.pi * x) := by
  rw [phase_exp, mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma phase_sub_one (x : ℝ) : ‖phase x - 1‖ ≤ min 2 (2 * Real.pi * |x|) := by
  rw [phase_exp]
  refine le_min ?_ ?_
  · have he : ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    calc
      _ ≤ ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [he, norm_one]; norm_num
  · simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x))

-- Adapted from lixiang90, AnalyticNumberTheory, SawtoothApproximation.
private def primitive (t : ℝ) : ℝ := ((Int.fract t) ^ 2 - Int.fract t + 1 / 6) / 2

private def partialPrimitive (H : ℕ) (t : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 H, Real.cos (2 * Real.pi * n * t) / (n : ℝ) ^ 2) / (2 * Real.pi ^ 2)

private lemma partialPrimitive_error {H : ℕ} (hH : 1 ≤ H) (t : ℝ) :
    |partialPrimitive H t - primitive t| ≤ (H : ℝ)⁻¹ / (2 * Real.pi ^ 2) := by
  let f (n : ℕ) := Real.cos (2 * Real.pi * n * t) / (n : ℝ) ^ 2
  have hcos (n : ℕ) :
      Real.cos (2 * Real.pi * n * Int.fract t) = Real.cos (2 * Real.pi * n * t) := by
    rw [show 2 * Real.pi * n * Int.fract t =
        2 * Real.pi * n * t - ((n : ℤ) * ⌊t⌋ : ℤ) * (2 * Real.pi) by
          rw [Int.fract]; push_cast; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  have hs : HasSum f ((2 * Real.pi ^ 2) * primitive t) := by
    convert hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide)
      (show Int.fract t ∈ Set.Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) using 1
    · ext n
      change Real.cos (2 * Real.pi * n * t) / (n : ℝ) ^ 2 =
        1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * n * Int.fract t)
      rw [hcos]
      ring
    · change _ = _ * bernoulliFun (2 * 1) (Int.fract t)
      norm_num [primitive, bernoulliFun_two]
      ring
  have ht : Tendsto (fun J : ℕ => ∑ n ∈ Icc 1 J, f n) atTop
      (𝓝 ((2 * Real.pi ^ 2) * primitive t)) := by
    have hr (J : ℕ) : ∑ n ∈ range (J + 1), f n = ∑ n ∈ Icc 1 J, f n := by
      rw [range_eq_Ico, ← insert_Ico_add_one_left_eq_Ico (Nat.succ_pos J),
        sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
      exact sum_congr (by ext n; simp) (fun _ _ => rfl)
    have hh := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun J : ℕ => ∑ n ∈ range (J + 1), f n) atTop _ at hh
    simpa only [hr] using hh
  have htail (J : ℕ) (hHJ : H ≤ J) :
      |(∑ n ∈ Icc 1 H, f n) - ∑ n ∈ Icc 1 J, f n| ≤ (H : ℝ)⁻¹ - (J : ℝ)⁻¹ := by
    induction J, hHJ using Nat.le_induction with
    | base => simp
    | succ J hJ ih =>
      have hj : (0 : ℝ) < J := Nat.cast_pos.mpr (hH.trans hJ)
      have hsuc : (0 : ℝ) < (J : ℝ) + 1 := by positivity
      have hstep : |f (J + 1)| ≤ (J : ℝ)⁻¹ - ((J : ℝ) + 1)⁻¹ := by
        simp only [f, Nat.cast_succ, abs_div, abs_of_nonneg (sq_nonneg ((J : ℝ) + 1))]
        apply (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)).trans
        field_simp [hj.ne', hsuc.ne']
        nlinarith
      rw [sum_Icc_succ_top (show 1 ≤ J + 1 by omega), ← sub_sub]
      have htri := abs_sub_le ((∑ n ∈ Icc 1 H, f n) - ∑ n ∈ Icc 1 J, f n) 0 (f (J + 1))
      rw [sub_zero, zero_sub, abs_neg] at htri
      push_cast
      linarith only [htri, ih, hstep]
  have hlim : |(∑ n ∈ Icc 1 H, f n) - (2 * Real.pi ^ 2) * primitive t| ≤ (H : ℝ)⁻¹ := by
    refine le_of_tendsto ((tendsto_const_nhds.sub ht).abs) ?_
    filter_upwards [eventually_ge_atTop H] with J hJ
    exact (htail J hJ).trans (sub_le_self _ (by positivity))
  have hp : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [partialPrimitive, div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right hlim hp.le

private lemma primitive_step (t : ℝ) {u : ℝ} (hu : 0 ≤ u) (hu₁ : u < 1) :
    u * saw (t + u) - u ^ 2 / 2 ≤ primitive (t + u) - primitive t ∧
      primitive (t + u) - primitive t ≤ u * saw t + u ^ 2 / 2 := by
  have hfract : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu, hu₁⟩
  simp only [primitive, saw]
  rcases Int.fract_add_eq_or t u with h | h <;> rw [hfract] at h <;> rw [h]
  · constructor <;> linarith only
  · have hafter := Int.fract_nonneg (t + u)
    rw [h] at hafter
    constructor <;> linarith only [hafter, Int.fract_lt_one t]

set_option maxHeartbeats 800000 in
private lemma partialPrimitive_shift {ι : Type*} (s : Finset ι) (t : ι → ℝ) (H : ℕ) (u : ℝ) :
    |∑ i ∈ s, (partialPrimitive H (t i + u) - partialPrimitive H (t i))| ≤
      (∑ n ∈ Icc 1 H, min 2 (2 * Real.pi * n * |u|) *
        ‖∑ i ∈ s, phase (n * t i)‖ / (n : ℝ) ^ 2) / (2 * Real.pi ^ 2) := by
  have hcos (n : ℕ) :
      ∑ i ∈ s, (Real.cos (2 * Real.pi * n * (t i + u)) - Real.cos (2 * Real.pi * n * t i)) =
        ((phase (n * u) - 1) * ∑ i ∈ s, phase (n * t i)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_mul, one_mul, Complex.sub_re, ← phase_add, phase_re, phase_re]
    rw [show 2 * Real.pi * n * (t i + u) = 2 * Real.pi * (n * u + n * t i) by ring,
      mul_assoc (2 * Real.pi) (n : ℝ) (t i)]
  simp only [partialPrimitive, ← sub_div, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_div, Finset.sum_comm, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← Finset.sum_div, hcos, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ‖(phase (n * u) - 1) * ∑ i ∈ s, phase (n * t i)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa [abs_mul, mul_assoc] using phase_sub_one (n * u)

lemma saw_sum_bound {ι : Type*} (s : Finset ι) (t : ι → ℝ) {K H : ℕ} (hK : 2 ≤ K)
    (hH : 1 ≤ H) :
    |∑ n ∈ s, saw (t n)| ≤ (s.card : ℝ) * ((K : ℝ) / H / Real.pi ^ 2 + 1 / (2 * K)) +
      (∑ h ∈ Icc 1 H, (K : ℝ) * min 2 (2 * Real.pi * h / K) *
        ‖∑ n ∈ s, phase (h * t n)‖ / (h : ℝ) ^ 2) / (2 * Real.pi ^ 2) := by
  let u := (K : ℝ)⁻¹
  have hK₁ : (1 : ℝ) < K := by exact_mod_cast hK
  have hu : 0 < u := inv_pos.mpr (zero_lt_one.trans hK₁)
  have hu₁ : u < 1 := inv_lt_one_of_one_lt₀ hK₁
  let T := partialPrimitive H
  let R := (H : ℝ)⁻¹ / Real.pi ^ 2 + u ^ 2 / 2
  have enclosure (x : ℝ) :
      (T (x + u) - T x) - R ≤ u * saw x ∧ u * saw x ≤ -(T (x - u) - T x) + R := by
    have hf := (primitive_step x hu.le hu₁).2
    have hb := (primitive_step (x - u) hu.le hu₁).1
    rw [sub_add_cancel] at hb
    have hp := (abs_le.mp (partialPrimitive_error hH (x + u))).2
    have hm := (abs_le.mp (partialPrimitive_error hH (x - u))).2
    have hx := (abs_le.mp (partialPrimitive_error hH x)).1
    have he : (H : ℝ)⁻¹ / Real.pi ^ 2 = 2 * ((H : ℝ)⁻¹ / (2 * Real.pi ^ 2)) := by ring
    dsimp only [T, R]
    constructor <;> linarith only [hf, hb, hp, hm, hx, he]
  have hup := sum_le_sum (s := s) (fun i _ => (enclosure (t i)).2)
  have hlo := sum_le_sum (s := s) (fun i _ => (enclosure (t i)).1)
  rw [← mul_sum, sum_add_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul] at hup
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hlo
  have hpos := (abs_le.mp (partialPrimitive_shift s t H u)).1
  have hneg := (abs_le.mp (partialPrimitive_shift s t H (-u))).1
  simp only [abs_neg, abs_of_pos hu, ← sub_eq_add_neg] at hpos hneg
  let W (h : ℕ) := min 2 (2 * Real.pi * h * u) * ‖∑ n ∈ s, phase (h * t n)‖ / (h : ℝ) ^ 2
  have scaled : u * |∑ n ∈ s, saw (t n)| ≤ s.card * R +
      (∑ h ∈ Icc 1 H, W h) / (2 * Real.pi ^ 2) := by
    dsimp only [T] at hup hlo
    dsimp only [W]
    rw [show u * |∑ n ∈ s, saw (t n)| = |u * ∑ n ∈ s, saw (t n)| by
      rw [abs_mul, abs_of_pos hu], abs_le]
    constructor <;> linarith only [hup, hlo, hpos, hneg]
  have hK₀ : (K : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans hK₁)
  have hKR : (K : ℝ) * R = (K : ℝ) / H / Real.pi ^ 2 + 1 / (2 * K) := by
    dsimp [R, u]
    field_simp
  have hscaled := mul_le_mul_of_nonneg_left scaled (Nat.cast_nonneg K)
  rw [← mul_assoc, mul_inv_cancel₀ hK₀, one_mul] at hscaled
  refine hscaled.trans_eq ?_
  rw [mul_add, mul_left_comm (K : ℝ) (s.card : ℝ), hKR, ← mul_div_assoc, mul_sum]
  simp only [W, u, div_eq_mul_inv, mul_assoc]

private lemma real_harmonic (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  simp [harmonic_eq_sum_Icc, Rat.cast_sum, one_div]

lemma harmonic_limit :
    Tendsto (fun M : ℕ => (∑ k ∈ Icc 1 M, (1 : ℝ) / (k : ℝ)) - Real.log (M : ℝ))
      atTop (nhds Real.eulerMascheroniConstant) := by
  simpa only [real_harmonic] using Real.tendsto_harmonic_sub_log

private lemma log_trapezoid {m : ℝ} (hm : 0 < m) :
    0 ≤ (m⁻¹ + (m + 1)⁻¹) / 2 - (Real.log (m + 1) - Real.log m) ∧
    (m⁻¹ + (m + 1)⁻¹) / 2 - (Real.log (m + 1) - Real.log m) ≤
      1 / (8 * m ^ 2) - 1 / (8 * (m + 1) ^ 2) := by
  let t := (2 * m + 1)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    exact inv_lt_one_of_one_lt₀ (by linarith : 1 < 2 * m + 1)
  have hm1 : 0 < m + 1 := by positivity
  have hRat : (1 + t) / (1 - t) = (m + 1) / m := by
    dsimp [t]
    field_simp
    ring
  have hLog : Real.log ((1 + t) / (1 - t)) = Real.log (m + 1) - Real.log m := by
    rw [hRat, Real.log_div hm1.ne' hm.ne']
  have hUpper := Real.log_div_le_sum_range_add ht.le ht1 0
  simp only [range_zero, sum_empty, zero_add, Nat.mul_zero, zero_add, pow_one, hLog] at hUpper
  have hLower := Real.sum_range_le_log_div ht.le ht1 1
  norm_num [hLog] at hLower
  have hU : 2 * t / (1 - t ^ 2) = (m⁻¹ + (m + 1)⁻¹) / 2 := by
    dsimp [t]
    have h : 0 < (2 * m + 1) ^ 2 - 1 := by nlinarith [sq_nonneg m]
    field_simp [h.ne']
    ring
  have hD : (m⁻¹ + (m + 1)⁻¹) / 2 - 2 * t ≤
      1 / (8 * m ^ 2) - 1 / (8 * (m + 1) ^ 2) := by
    dsimp [t]
    field_simp
    ring_nf
    linarith
  constructor
  · have hu := mul_le_mul_of_nonneg_left hUpper (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_div_assoc, hU] at hu
    linarith
  · linarith

private lemma harmonic_error (n : ℕ) :
    |(harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
        Real.eulerMascheroniConstant - 1 / (2 * ((n + 1 : ℕ) : ℝ))| ≤
      1 / (8 * (((n + 1 : ℕ) : ℝ)) ^ 2) := by
  let w (k : ℕ) := (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
      1 / (2 * ((k + 1 : ℕ) : ℝ))
  let u (k : ℕ) := 1 / (8 * (((k + 1 : ℕ) : ℝ)) ^ 2)
  have hstep (k : ℕ) : 0 ≤ w (k + 1) - w k ∧ w (k + 1) - w k ≤ u k - u (k + 1) := by
    have hh := log_trapezoid (m := ((k + 1 : ℕ) : ℝ)) (by positivity)
    have he : w (k + 1) - w k = (((k + 1 : ℕ) : ℝ)⁻¹ + (((k + 1 : ℕ) : ℝ) + 1)⁻¹) / 2 -
        (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [w]
      rw [harmonic_succ]
      push_cast
      simp only [one_div, mul_inv_rev]
      ring
    rw [he]
    simpa only [u, Nat.cast_add, Nat.cast_one] using hh
  have hwmono : Monotone w := monotone_nat_of_le_succ fun k => sub_nonneg.mp (hstep k).1
  have humono : Antitone (fun k => w k + u k) :=
    antitone_nat_of_succ_le fun k => by linarith [(hstep k).2]
  have hins : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hwlim : Tendsto w atTop (nhds Real.eulerMascheroniConstant) := by
    have h := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub
      (hins.const_mul (1 / 2))
    simpa [w, Function.comp_def, div_eq_mul_inv, mul_inv_rev, mul_comm] using h
  have hulim : Tendsto u atTop (nhds 0) := by
    simpa [u, one_div, mul_inv_rev, inv_pow] using (hins.pow 2).mul_const (8⁻¹ : ℝ)
  have h₁ := hwmono.ge_of_tendsto hwlim n
  have h₂ := humono.le_of_tendsto (by simpa using hwlim.add hulim) n
  rw [show (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
      Real.eulerMascheroniConstant - 1 / (2 * ((n + 1 : ℕ) : ℝ)) =
      w n - Real.eulerMascheroniConstant by dsimp [w]; ring]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁, show 0 ≤ u n by dsimp [u]; positivity]⟩

private lemma Ioc_zero_eq_Icc_one (n : ℕ) : Ioc 0 n = Icc 1 n := by
  ext
  simp only [mem_Ioc, mem_Icc]
  omega

-- Count the two strips of lattice points and their common square.
open ArithmeticFunction in
private lemma divisor_hyperbola (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) =
      2 * (∑ n ∈ Icc 1 N.sqrt, ((N / n : ℕ) : ℝ)) - (N.sqrt : ℝ) ^ 2 := by
  classical
  let M := N.sqrt
  let S := ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun p => p.1 * p.2 ≤ N)
  let A := ((Ioc 0 M) ×ˢ (Ioc 0 N)).filter (fun p => p.1 * p.2 ≤ N)
  let B := A.map (Equiv.prodComm ℕ ℕ).toEmbedding
  have hMN : M ≤ N := Nat.sqrt_le_self _
  have hML : M * M ≤ N := Nat.sqrt_le _
  have hMU : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt _
  have hB (i j : ℕ) : (i, j) ∈ B ↔ (j, i) ∈ A := mem_map_equiv
  have hUnion : A ∪ B = S := by
    ext ⟨i, j⟩
    simp only [mem_union, hB, A, S, mem_filter, mem_product, mem_Ioc, mul_comm j i]
    constructor
    · omega
    · rintro ⟨⟨⟨hi, hiN⟩, ⟨hj, hjN⟩⟩, hij⟩
      by_cases hiM : i ≤ M
      · left
        omega
      · right
        have hjM : j ≤ M := by
          by_contra! hh
          exact hMU.not_ge ((Nat.mul_le_mul (by omega) (by omega)).trans hij)
        omega
  have hInter : A ∩ B = Ioc 0 M ×ˢ Ioc 0 M := by
    ext ⟨i, j⟩
    simp only [mem_inter, hB, A, mem_filter, mem_product, mem_Ioc, mul_comm j i]
    constructor
    · omega
    · rintro ⟨⟨hi, hiM⟩, hj, hjM⟩
      have := (Nat.mul_le_mul hiM hjM).trans hML
      omega
  have hStrip : A.card = ∑ n ∈ Ioc 0 M, N / n := by
    simp only [A, card_eq_sum_ones, sum_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter, ← card_eq_sum_ones]
    have hi0 := (mem_Ioc.mp hi).1
    have hrow : (Ioc 0 N).filter (fun j => i * j ≤ N) = Ioc 0 (N / i) := by
      ext j
      simp only [mem_filter, mem_Ioc]
      have hmul : j ≤ N / i ↔ i * j ≤ N := by
        simpa only [mul_comm] using (Nat.le_div_iff_mul_le (x := j) (y := N) hi0)
      exact ⟨fun ⟨⟨hj, _⟩, hm⟩ => ⟨hj, hmul.mpr hm⟩,
        fun ⟨hj, hd⟩ => ⟨⟨hj, hd.trans (Nat.div_le_self N i)⟩, hmul.mp hd⟩⟩
    rw [hrow, Nat.card_Ioc, Nat.sub_zero]
  have hS : ∑ n ∈ Ioc 0 N, (Nat.divisors n).card = S.card := by
    simp only [S, ← sigma_zero_apply, ← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta,
      sum_Ioc_mul_eq_sum_prod_filter]
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun p hp => ?_
    have hm := mem_product.mp (mem_filter.mp hp).1
    simp [zeta_apply_ne (mem_Ioc.mp hm.1).1.ne', zeta_apply_ne (mem_Ioc.mp hm.2).1.ne']
  have hcount := card_union_add_card_inter A B
  rw [hUnion, hInter, show B.card = A.card from card_map _, hStrip,
    ← hS, card_product, Nat.card_Ioc, Nat.sub_zero] at hcount
  simp only [Ioc_zero_eq_Icc_one] at hcount
  have hcount' :
      (∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) + (M : ℝ) * M =
        (∑ n ∈ Icc 1 M, ((N / n : ℕ) : ℝ)) + ∑ n ∈ Icc 1 M, ((N / n : ℕ) : ℝ) := by
    exact_mod_cast hcount
  simpa only [pow_two, two_mul, eq_sub_iff_add_eq] using hcount'

private lemma main_term_error (N : ℕ) (hN : 2 ≤ N) :
    |((∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) -
      ((N : ℝ) * Real.log (N : ℝ) + (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ))) +
      2 * (∑ n ∈ Icc 1 N.sqrt, saw ((N : ℝ) / n))| ≤ 20 := by
  let x : ℝ := N
  let m : ℝ := N.sqrt
  let q := x - m ^ 2
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hmN : 0 < N.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hm : 1 ≤ m := Nat.cast_le.mpr hmN
  have hm0 : 0 < m := by linarith
  have hq : 0 ≤ q := by
    have hh : m * m ≤ x := by
      dsimp only [m, x]
      exact_mod_cast Nat.sqrt_le N
    dsimp only [q]
    linarith only [hh, pow_two m]
  have hq2 : q ≤ 2 * m := by
    have hh : x ≤ m * m + m + m := by
      dsimp only [m, x]
      exact_mod_cast Nat.sqrt_le_add N
    dsimp only [q]
    linarith only [hh, pow_two m]
  have hqdiv : q / m ≤ 2 := (div_le_iff₀ hm0).2 hq2
  have hqdiv0 : 0 ≤ q / m := div_nonneg hq hm0.le
  have hxm : x ≤ 4 * m ^ 2 := by
    dsimp only [q] at hq2
    nlinarith only [hq2, mul_nonneg hm0.le (sub_nonneg.mpr hm)]
  let ε := (harmonic N.sqrt : ℝ) - Real.log m - Real.eulerMascheroniConstant - 1 / (2 * m)
  have hε : |ε| ≤ 1 / (8 * m ^ 2) := by
    have hh := harmonic_error (N.sqrt - 1)
    rw [show N.sqrt - 1 + 1 = N.sqrt by omega] at hh
    exact hh
  have hεx : 2 * x * |ε| ≤ 1 := by
    calc
      _ ≤ 2 * x * (1 / (8 * m ^ 2)) := by gcongr
      _ ≤ 1 := by
        rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 8 * m ^ 2), one_mul]
        linarith only [hxm]
  have hlog : q ≤ x * Real.log (x / m ^ 2) ∧ x * Real.log (x / m ^ 2) ≤ q + 4 := by
    have hz : 0 < x / m ^ 2 := by positivity
    constructor
    · calc
        q = x * (1 - (x / m ^ 2)⁻¹) := by dsimp [q]; rw [inv_div]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hx.le
    · calc
        _ ≤ x * (x / m ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hx.le
        _ = q + (q / m) ^ 2 := by dsimp [q]; field_simp; ring
        _ ≤ q + 4 := by nlinarith only [mul_nonneg hqdiv0 (sub_nonneg.mpr hqdiv), hqdiv]
  have hfloor (n : ℕ) : ((N / n : ℕ) : ℝ) = x / n - 1 / 2 - saw (x / n) := by
    have h := Int.natCast_floor_eq_floor (show 0 ≤ x / (n : ℝ) by positivity)
    change (⌊(N : ℝ) / (n : ℝ)⌋₊ : ℤ) = _ at h
    rw [Nat.floor_div_eq_div] at h
    have hc := congrArg (fun k : ℤ => (k : ℝ)) h
    simp only [Int.cast_natCast] at hc
    unfold saw Int.fract
    linarith only [hc]
  have hsum :
      ∑ n ∈ Icc 1 N.sqrt, ((N / n : ℕ) : ℝ) =
        x * (harmonic N.sqrt : ℝ) - m / 2 - ∑ n ∈ Icc 1 N.sqrt, saw (x / n) := by
    simp_rw [hfloor, sum_sub_distrib]
    rw [real_harmonic, mul_sum]
    have hc : (Icc 1 N.sqrt).card = N.sqrt := by simp [Nat.card_Icc]
    simp only [sum_const, hc, nsmul_eq_mul, mul_one_div, m]
  have hrewrite :
      ((∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)) +
        2 * (∑ n ∈ Icc 1 N.sqrt, saw (x / n)) =
        2 * x * ε + q / m + (q - x * Real.log (x / m ^ 2)) := by
    rw [divisor_hyperbola, hsum, Real.log_div hx.ne' (by positivity), Real.log_pow]
    dsimp only [ε, q, m]
    field_simp
    ring
  change |((∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) -
    (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)) +
    2 * (∑ n ∈ Icc 1 N.sqrt, saw (x / n))| ≤ 20
  rw [hrewrite]
  have ht := abs_add_le (2 * x * ε) (q / m)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * x by positivity), abs_of_nonneg hqdiv0] at ht
  have ht' := abs_add_le (2 * x * ε + q / m) (q - x * Real.log (x / m ^ 2))
  rw [abs_of_nonpos (sub_nonpos.mpr hlog.1)] at ht'
  linarith only [ht, ht', hεx, hqdiv, hlog.2]

private lemma reciprocal_vdc :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 < A → ∀ {a b : ℕ}, 0 < a → a ≤ b → b ≤ 2 * a →
      ‖∑ n ∈ Ioc a b, phase (A / n)‖ ≤
        C * (8 * a * Real.sqrt (A / (4 * (a : ℝ) ^ 3)) +
          (Real.sqrt (A / (4 * (a : ℝ) ^ 3)))⁻¹) := by
  obtain ⟨C, hC, hbound⟩ := Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
  refine ⟨C, hC, ?_⟩
  intro A hA a b ha hab hb
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
    positivity
  let lam := A / (4 * (a : ℝ) ^ 3)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hf₁ {t : ℝ} (ht : t ≠ 0) :
      deriv (fun z : ℝ => A / z) t = -A / t ^ 2 := by
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using
      ((hasDerivAt_const t A).fun_div (hasDerivAt_id t) ht).deriv
  have hf₂ {t : ℝ} (ht : 0 < t) :
      deriv (deriv (fun z : ℝ => A / z)) t = 2 * A / t ^ 3 := by
    have heq : deriv (fun z : ℝ => A / z) =ᶠ[nhds t] (fun z => -A / z ^ 2) := by
      filter_upwards [lt_mem_nhds ht] with z hz
      exact hf₁ hz.ne'
    rw [heq.deriv_eq]
    have h := ((hasDerivAt_const t (-A)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht.ne')).deriv
    rw [h]
    field_simp [ht.ne']
    ring
  have hnat : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
  have h := hbound (a : ℤ) (b : ℤ) hnat lam 8 hlam (by norm_num) (fun t => A / t)
    (by
      apply contDiffOn_const.div contDiffOn_id
      intro t ht
      exact (ha0.trans_le (by simpa using ht.1)).ne')
    (fun t ht => by
      have hlo : (a : ℝ) ≤ t := by simpa using ht.1
      have hhi : t ≤ 2 * (a : ℝ) := (by simpa using ht.2 : t ≤ (b : ℝ)).trans (by exact_mod_cast hb)
      have ht0 := ha0.trans_le hlo
      rw [hf₂ ht0, abs_of_pos (by positivity)]
      constructor
      · apply (div_le_div_iff₀ (by positivity : 0 < 4 * (a : ℝ) ^ 3) (by positivity)).2
        calc A * t ^ 3 ≤ A * (2 * (a : ℝ)) ^ 3 := by gcongr
             _ = 2 * A * (4 * (a : ℝ) ^ 3) := by ring
      · calc 2 * A / t ^ 3 ≤ 2 * A / (a : ℝ) ^ 3 := by gcongr
             _ = 8 * lam := by dsimp [lam]; ring)
  have hsum : (∑ n ∈ Ioc a b, phase (A / n)) =
      ∑ n ∈ Ioc (a : ℤ) (b : ℤ), phase (A / n) := by
    refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      simpa using hn
    · intro n hn m hm he
      exact_mod_cast he
    · intro n hn
      have hn0 : 0 ≤ n := (Int.natCast_nonneg a).trans (mem_Ioc.mp hn).1.le
      refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
      have he := Int.toNat_of_nonneg hn0
      exact mem_Ioc.mpr ⟨by exact_mod_cast ((mem_Ioc.mp hn).1.trans_eq he.symm),
        by exact_mod_cast (he.le.trans (mem_Ioc.mp hn).2)⟩
    · intro n hn
      simp
  rw [hsum]
  apply h.trans
  simp only [Int.cast_sub, Int.cast_natCast, one_div]
  have hlen : (b : ℝ) - a ≤ a := by
    have : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb
    linarith
  gcongr

-- Reciprocal-power estimates adapted from lixiang90’s AnalyticNumberTheory.
private lemma sum_Icc_inv_sqrt_le (K : ℕ) :
    ∑ n ∈ Icc 1 K, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt K := by
  rw [show Icc 1 K = Ioc 0 K by rw [← Icc_add_one_left_eq_Ioc, zero_add]]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have hs : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
      rw [← one_div, div_le_iff₀ hs]
      have hnew := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))
      have hold := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast at *
      nlinarith only [hnew, hold, sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k)]
    linarith only [ih, hstep]

private lemma sum_Ioc_inv_mul_sqrt_le {K H : ℕ} (hK : 1 ≤ K) (hKH : K ≤ H) :
    ∑ n ∈ Ioc K H, 1 / ((n : ℝ) * Real.sqrt n) ≤ 2 / Real.sqrt K - 2 / Real.sqrt H := by
  induction H, hKH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (hK.trans hm)
    let a := Real.sqrt ((m + 1 : ℕ) : ℝ)
    let b := Real.sqrt (m : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb : 0 < b := Real.sqrt_pos.2 hm'
    have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have ha2 : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm'.le
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / b - 2 / a := by
      rw [← ha2]
      have hdiff : (a - b) * (a + b) = 1 := by
        push_cast at ha2
        nlinarith only [ha2, hb2]
      field_simp [ha.ne', hb.ne']
      nlinarith only [show 0 ≤ (a - b) * ((a - b) * (2 * a + b)) by positivity,
        congrArg (fun r : ℝ => r * b) hdiff, sub_nonneg.mpr hab]
    change _ + 1 / (((m + 1 : ℕ) : ℝ) * a) ≤ 2 / Real.sqrt K - 2 / a
    change _ ≤ 2 / Real.sqrt K - 2 / b at ih
    linarith only [ih, hstep]

/-- The low- and high-frequency terms in the smoothed second derivative estimate.
The bound is uniform in the upper Fourier cutoff once `H ≥ K`. -/
private lemma sum_smoothed_frequencies_le {K H : ℕ} (hK : 1 ≤ K) (hKH : K ≤ H)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (∑ n ∈ Icc 1 H, (K : ℝ) * min 2 (2 * Real.pi * n / K) *
      (U * Real.sqrt n + V / Real.sqrt n) / (n : ℝ) ^ 2) ≤
      U * ((4 * Real.pi + 4) * Real.sqrt K) + V * (6 * Real.pi) := by
  let w (n : ℕ) := (K : ℝ) * min 2 (2 * Real.pi * n / K)
  let f (n : ℕ) := w n * Real.sqrt n / (n : ℝ) ^ 2
  let g (n : ℕ) := w n / Real.sqrt n / (n : ℝ) ^ 2
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hw (n : ℕ) : w n ≤ 2 * Real.pi * n := by
    calc w n ≤ K * (2 * Real.pi * n / K) := mul_le_mul_of_nonneg_left (min_le_right ..) hKpos.le
         _ = _ := by field_simp
  have hfsmall (n : ℕ) (hn : 1 ≤ n) : f n ≤ 2 * Real.pi * (Real.sqrt n)⁻¹ := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs := Real.sq_sqrt hn0.le
    calc f n ≤ (2 * Real.pi * n) * Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [f]; gcongr; exact hw n
         _ = _ := by field_simp; exact hs
  have hflarge (n : ℕ) (hn : 1 ≤ n) : f n ≤ (2 * K) * (1 / ((n : ℝ) * Real.sqrt n)) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs := Real.sq_sqrt hn0.le
    calc f n ≤ ((K : ℝ) * 2) * Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [f, w]; gcongr; exact min_le_left ..
         _ = _ := by field_simp; exact hs
  have hg (n : ℕ) (hn : 1 ≤ n) : g n ≤ (2 * Real.pi) * (1 / ((n : ℝ) * Real.sqrt n)) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc g n ≤ (2 * Real.pi * n) / Real.sqrt n / (n : ℝ) ^ 2 := by
           dsimp only [g]; gcongr; exact hw n
         _ = _ := by field_simp
  have hsplit : (∑ n ∈ Icc 1 K, f n) + ∑ n ∈ Ioc K H, f n = ∑ n ∈ Icc 1 H, f n := by
    simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using sum_Ioc_consecutive f (Nat.zero_le K) hKH
  have hf1 : (∑ n ∈ Icc 1 K, f n) ≤ 2 * Real.pi * (2 * Real.sqrt K) := by
    calc _ ≤ ∑ n ∈ Icc 1 K, 2 * Real.pi * (Real.sqrt n)⁻¹ :=
           sum_le_sum fun n hn => hfsmall n (mem_Icc.mp hn).1
         _ ≤ _ := by rw [← mul_sum]; gcongr; exact sum_Icc_inv_sqrt_le K
  have hf2 : (∑ n ∈ Ioc K H, f n) ≤ 4 * Real.sqrt K := by
    calc _ ≤ ∑ n ∈ Ioc K H, (2 * K : ℝ) * (1 / ((n : ℝ) * Real.sqrt n)) :=
           sum_le_sum fun n hn => hflarge n (hK.trans (mem_Ioc.mp hn).1.le)
         _ ≤ (2 * K : ℝ) * (2 / Real.sqrt K) := by
           rw [← mul_sum]
           gcongr
           exact (sum_Ioc_inv_mul_sqrt_le hK hKH).trans (sub_le_self _ (by positivity))
         _ = _ := by field_simp; nlinarith only [Real.sq_sqrt hKpos.le]
  have hf : ∑ n ∈ Icc 1 H, f n ≤ (4 * Real.pi + 4) * Real.sqrt K := by
    rw [← hsplit]
    linarith only [hf1, hf2]
  have hg' : ∑ n ∈ Icc 1 H, g n ≤ 6 * Real.pi := by
    calc _ ≤ ∑ n ∈ Icc 1 H, 2 * Real.pi * (1 / ((n : ℝ) * Real.sqrt n)) :=
           sum_le_sum fun n hn => hg n (mem_Icc.mp hn).1
         _ ≤ (2 * Real.pi) * 3 := by
           rw [← mul_sum]
           gcongr
           rw [← add_sum_Ioc_eq_sum_Icc (hK.trans hKH)]
           have htail := sum_Ioc_inv_mul_sqrt_le (K := 1) le_rfl (hK.trans hKH)
           norm_num at htail ⊢
           linarith only [htail, show (0 : ℝ) ≤ 2 / Real.sqrt H by positivity]
         _ = _ := by ring
  calc _ = U * (∑ n ∈ Icc 1 H, f n) + V * ∑ n ∈ Icc 1 H, g n := by
         rw [mul_sum, mul_sum, ← sum_add_distrib]
         exact sum_congr rfl fun n _ => by dsimp [f, g, w]; ring
       _ ≤ _ := by gcongr

private lemma dyadic_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {x y : ℝ}, 1 ≤ y → y ^ 3 = x →
      ∀ {a b : ℕ}, 0 < a → a ≤ b → b ≤ 2 * a → (a : ℝ) ^ 2 ≤ x →
        |∑ n ∈ Ioc a b, saw (x / n)| ≤ B * y := by
  obtain ⟨C, hC, hrec⟩ := reciprocal_vdc
  refine ⟨2 + 208 * C, by positivity, ?_⟩
  intro x y hy hyx a b ha hab hb hasq
  have hy0 : 0 < y := by linarith
  have hx : 0 < x := hyx ▸ pow_pos hy0 _
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hlen : ((b - a : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : b - a ≤ a)
  by_cases hsmall : (a : ℝ) ≤ y
  · calc _ ≤ ∑ _n ∈ Ioc a b, (1 / 2 : ℝ) :=
           (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => saw_abs _)
         _ = ((b - a : ℕ) : ℝ) * (1 / 2) := by simp
         _ ≤ (2 + 208 * C) * y := by nlinarith [mul_pos hC hy0]
  let K := ⌈2 * (a : ℝ) / y⌉₊
  have hKlow : 2 * (a : ℝ) ≤ K * y := (div_le_iff₀ hy0).mp (Nat.le_ceil _)
  have hK : 2 ≤ K := by
    apply (Nat.add_one_le_ceil_iff (n := 1)).mpr
    rw [lt_div_iff₀ hy0]
    push_cast
    linarith
  have hKhigh : (K : ℝ) * y ≤ 3 * a := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (a : ℝ) / y)
    have hh := mul_lt_mul_of_pos_right hceil hy0
    rw [add_mul, div_mul_cancel₀ _ hy0.ne', one_mul] at hh
    change (⌈2 * (a : ℝ) / y⌉₊ : ℝ) * y ≤ 3 * a
    linarith
  let r := Real.sqrt (x / (4 * (a : ℝ) ^ 3))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = x / (4 * (a : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfirst : (a : ℝ) * r * Real.sqrt K ≤ y := by
    apply (sq_le_sq₀ (by positivity) hy0.le).mp
    rw [mul_pow, mul_pow, hrsq, Real.sq_sqrt hK0.le]
    have hKx : (K : ℝ) * x ≤ 3 * a * y ^ 2 := by
      rw [← hyx]
      calc (K : ℝ) * y ^ 3 = (K * y) * y ^ 2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hKhigh (sq_nonneg _)
    calc _ = K * x / (4 * (a : ℝ)) := by field_simp
         _ ≤ y ^ 2 := by
           apply (div_le_iff₀ (by positivity : 0 < 4 * (a : ℝ))).2
           nlinarith only [hKx, mul_nonneg ha0.le (sq_nonneg y)]
  have hale : (a : ℝ) ≤ y ^ 2 := by
    apply (sq_le_sq₀ ha0.le (sq_nonneg y)).mp
    rw [← hyx] at hasq
    nlinarith only [hasq, mul_nonneg (pow_nonneg hy0.le 3) (sub_nonneg.mpr hy)]
  have hsecond : r⁻¹ ≤ 2 * y := by
    apply (sq_le_sq₀ (inv_nonneg.mpr hr.le) (by positivity)).mp
    rw [inv_pow, hrsq, inv_div]
    apply (div_le_iff₀ hx).2
    have h := mul_le_mul hasq hale ha0.le hx.le
    rw [← hyx] at h ⊢
    nlinarith only [h]
  let U := 8 * (a : ℝ) * r
  let V := r⁻¹
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := inv_nonneg.mpr hr.le
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hsum := saw_sum_bound (Ioc a b) (fun n => x / n) (K := K) (H := K ^ 2) hK (by omega)
  have hterm (n : ℕ) (hn : n ∈ Icc 1 (K ^ 2)) :
      ‖∑ m ∈ Ioc a b, phase (n * (x / m))‖ ≤ C * (U * Real.sqrt n + V / Real.sqrt n) := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    simp_rw [← mul_div_assoc (n : ℝ) x]
    specialize hrec (mul_pos hn0 hx) ha hab hb
    rw [mul_div_assoc (n : ℝ) x, Real.sqrt_mul hn0.le] at hrec
    convert hrec using 1
    dsimp only [U, V, r, div_eq_mul_inv]
    rw [mul_inv_rev]
    ring
  have hweights := sum_smoothed_frequencies_le (K := K) (H := K ^ 2) (by omega) hKsq hU hV
  have hweighted :
      (∑ h ∈ Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * h / K) *
        ‖∑ n ∈ Ioc a b, phase (h * (x / n))‖ / (h : ℝ) ^ 2) ≤ 208 * C * y := by
    calc _ ≤ ∑ h ∈ Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * h / K) *
            (C * (U * Real.sqrt h + V / Real.sqrt h)) / (h : ℝ) ^ 2 :=
           sum_le_sum fun h hh => by gcongr; exact hterm h hh
         _ = C * ∑ h ∈ Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * h / K) *
            (U * Real.sqrt h + V / Real.sqrt h) / (h : ℝ) ^ 2 := by
           rw [mul_sum]
           exact sum_congr rfl fun _ _ => by ring
         _ ≤ C * (U * ((4 * Real.pi + 4) * Real.sqrt K) + V * (6 * Real.pi)) :=
           mul_le_mul_of_nonneg_left hweights hC.le
         _ ≤ 208 * C * y := by
           have hU' : U * Real.sqrt K ≤ 8 * y := by dsimp [U]; nlinarith only [hfirst]
           rw [mul_comm (4 * Real.pi + 4) (Real.sqrt K), ← mul_assoc]
           have hpi := Real.pi_lt_four
           calc _ ≤ C * (8 * y * 20 + (2 * y) * 24) := by
                  gcongr <;> linarith only [hpi]
                _ = _ := by ring
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hconst : (K : ℝ) / (↑(K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * K) ≤ 2 / K := by
    have haux : (K : ℝ) / (↑(K ^ 2 : ℕ) : ℝ) = 1 / K := by
      push_cast
      field_simp
    rw [haux]
    have hdiv := div_le_self (show (0 : ℝ) ≤ 1 / K by positivity) hpi
    have hhalf : 1 / (2 * (K : ℝ)) = (1 / K) / 2 := by ring
    rw [hhalf, show (2 : ℝ) / K = 2 * (1 / K) by ring]
    linarith [show (0 : ℝ) ≤ 1 / K by positivity]
  refine hsum.trans ?_
  rw [Nat.card_Ioc]
  have hp : ((b - a : ℕ) : ℝ) * 2 / K ≤ y := (div_le_iff₀ hK0).mpr (by linarith)
  have hmain : ((b - a : ℕ) : ℝ) *
      ((K : ℝ) / (↑(K ^ 2 : ℕ) : ℝ) / Real.pi ^ 2 + 1 / (2 * K)) ≤ y := by
    exact (mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg _)).trans
      (by rwa [← mul_div_assoc])
  have hfreq : (∑ h ∈ Icc 1 (K ^ 2), (K : ℝ) * min 2 (2 * Real.pi * h / K) *
      ‖∑ n ∈ Ioc a b, phase (h * (x / n))‖ / (h : ℝ) ^ 2) / (2 * Real.pi ^ 2) ≤ 208 * C * y :=
    (div_le_div_of_nonneg_right hweighted (by positivity)).trans
      (div_le_self (by positivity) (by linarith))
  linarith only [hmain, hfreq, hy0]

-- Split at powers of two, with the last interval truncated at m.
-- Adapted from lixiang90, AnalyticNumberTheory, DyadicBlocks.
private lemma dyadic_sum (f : ℕ → ℝ) {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ 2 ^ k) :
    ∑ n ∈ Icc 1 m, f n =
      f 1 + ∑ j ∈ range k, ∑ n ∈ Ioc (2 ^ j) (min m (2 ^ (j + 1))), f n := by
  have split (j : ℕ) :
      ∑ n ∈ Ioc 0 (min m (2 ^ j)), f n =
        f 1 + ∑ i ∈ range j, ∑ n ∈ Ioc (2 ^ i) (min m (2 ^ (i + 1))), f n := by
    induction j with
    | zero => simp [min_eq_right hm, Nat.Ioc_succ_singleton]
    | succ j ih =>
      rw [sum_range_succ, ← add_assoc, ← ih]
      have hpow : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
      by_cases h : 2 ^ j ≤ m
      · rw [min_eq_right h]
        exact (sum_Ioc_consecutive f (Nat.zero_le _) (le_min h hpow)).symm
      · have h' : m ≤ 2 ^ j := le_of_not_ge h
        simp [min_eq_left h', min_eq_left (h'.trans hpow), Ioc_eq_empty_of_le h']
  simpa only [min_eq_left hk, ← Icc_add_one_left_eq_Ioc, zero_add] using split k

private lemma divisor_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) -
        ((N : ℝ) * Real.log (N : ℝ) + (2 * Real.eulerMascheroniConstant - 1) * (N : ℝ))| ≤
      C * (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) := by
  obtain ⟨B, hB, block⟩ := dyadic_bound
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(21 + 4 * B) / Real.log 2, by positivity, ?_⟩
  intro N hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let x : ℝ := N
  let y := x ^ ((1 : ℝ) / 3)
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hyx : y ^ 3 = x := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ x)]
    norm_num
  let m := N.sqrt
  have hm : 1 ≤ m := Nat.sqrt_pos.mpr (by omega)
  have hmN : m ≤ N := Nat.sqrt_le_self _
  let k := m.log2 + 1
  have hmk : m ≤ 2 ^ k := Nat.lt_log2_self.le
  let t := Real.log x / Real.log 2
  have ht : 1 ≤ t := (one_le_div hl).2 (Real.log_le_log (by norm_num) hN')
  have hpow : (2 : ℝ) ^ m.log2 ≤ x := by
    dsimp only [x]; exact_mod_cast (Nat.log2_self_le (by omega : m ≠ 0)).trans hmN
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ m.log2) hpow
  rw [Real.log_pow] at hlog
  have hk : (k : ℝ) ≤ 2 * t := by
    have hj := (le_div_iff₀ hl).2 hlog
    dsimp only [k]
    push_cast
    linarith
  let S := ∑ n ∈ Icc 1 m, saw (x / n)
  have hs : |S| ≤ 1 / 2 + k * (B * y) := by
    dsimp only [S]
    rw [dyadic_sum _ hm hmk]
    have hblocks (j : ℕ) : |∑ n ∈ Ioc (2 ^ j) (min m (2 ^ (j + 1))), saw (x / n)| ≤ B * y := by
      let a : ℕ := 2 ^ j
      let b := min m (2 ^ (j + 1))
      change |∑ n ∈ Ioc a b, saw (x / n)| ≤ B * y
      by_cases hab : a ≤ b
      · apply block hy hyx (by dsimp [a]; positivity) hab
        · simpa only [b, a, pow_succ, Nat.mul_comm] using min_le_right m (2 ^ (j + 1))
        · have ham : a ≤ m := hab.trans (min_le_left ..)
          have ham' : (a : ℝ) ≤ m := by exact_mod_cast ham
          calc (a : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
               _ ≤ x := by simp only [m, x, pow_two]; exact_mod_cast (Nat.sqrt_le N)
      · simp [Ioc_eq_empty_of_le (le_of_not_ge hab), show 0 ≤ B * y by positivity]
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s := range k) fun j _ => hblocks j)
    rw [sum_const, card_range, nsmul_eq_mul] at hsum
    have htri := abs_add_le (saw (x / 1))
      (∑ j ∈ range k, ∑ n ∈ Ioc (2 ^ j) (min m (2 ^ (j + 1))), saw (x / n))
    linarith only [htri, hsum, saw_abs (x / 1), show (1 : ℝ) = ↑(1 : ℕ) by norm_num]
  let D := (∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) -
    (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)
  have hmain : |D + 2 * S| ≤ 20 := main_term_error N hN
  change |D| ≤ _
  calc
    |D| = |(D + 2 * S) - 2 * S| := by ring_nf
    _ ≤ |D + 2 * S| + 2 * |S| := by
      simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_sub (D + 2 * S) (2 * S)
    _ ≤ 21 + 2 * (k * (B * y)) := by linarith only [hmain, hs]
    _ ≤ 21 + 2 * ((2 * t) * (B * y)) := by gcongr
    _ ≤ (21 + 4 * B) * (y * t) := by
      nlinarith only [one_le_mul_of_one_le_of_one_le hy ht]
    _ = _ := by dsimp only [t, y, x]; ring

end VoronoiDivisorProof

theorem Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound : (letI := Classical.propDecidable;
∃ γ C : ℝ, 0 < C ∧
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ N : ℕ, 2 ≤ N →
    |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
      ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
      C * ((N : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (N : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := VoronoiDivisorProof.divisor_error_bound
  exact ⟨Real.eulerMascheroniConstant, C, hC, VoronoiDivisorProof.harmonic_limit, hbound⟩
