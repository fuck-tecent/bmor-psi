import Mathlib
import Main
import Conjectures.NegMoments.MertensLiouvilleRhClosure

noncomputable section
namespace JordanHyperbola
open Finset ArithmeticFunction Filter Topology
open scoped ArithmeticFunction.Moebius

def m (d : ℕ) : ℝ := μ d
def M (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, m d

lemma m_le (n : ℕ) : |m n| ≤ 1 := by
  unfold m
  exact_mod_cast (abs_moebius_le_one (n := n))

lemma M_le (n : ℕ) : |M n| ≤ n := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => m_le i).trans ?_)
  simp [Nat.card_Icc]

lemma decomp (g : ℕ → ℝ) {D N : ℕ} (h : D ≤ N) :
    ∑ i ∈ Icc 1 N, g i = ∑ i ∈ Icc 1 D, g i + ∑ i ∈ Ioc D N, g i := by
  induction N, h using Nat.le_induction with
  | base => rw [Ioc_self, sum_empty, add_zero]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), sum_Ioc_succ_top hn, ih, add_assoc]

lemma abel (w : ℕ → ℝ) (D N : ℕ) (hDN : D ≤ N) (B : ℝ)
    (hb : ∀ i, D ≤ i → i ≤ N → |M i| ≤ B)
    (hw : ∀ i, D ≤ i → 0 ≤ w i)
    (hd : ∀ i, D ≤ i → w (i+1) ≤ w i) :
    |∑ i ∈ Ioc D N, m i * w i| ≤ 2 * B * w D := by
  have aux : |(∑ i ∈ Ioc D N, m i * w i) - M N * w N| ≤ 2 * B * w D - B * w N := by
    induction N, hDN using Nat.le_induction with
    | base =>
      simp only [Ioc_self, sum_empty, zero_sub, abs_neg, abs_mul, abs_of_nonneg (hw D le_rfl)]
      linarith [mul_le_mul_of_nonneg_right (hb D le_rfl le_rfl) (hw D le_rfl)]
    | succ n hn ih =>
      specialize ih (fun i hi hi' => hb i hi (by omega))
      have hM : M (n+1) = M n + m (n+1) := sum_Icc_succ_top (by omega) _
      rw [sum_Ioc_succ_top hn, hM, show (∑ i ∈ Ioc D n, m i * w i) + m (n+1) * w (n+1) -
          (M n + m (n+1)) * w (n+1) =
          ((∑ i ∈ Ioc D n, m i * w i) - M n * w n) + M n * (w n - w (n+1)) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hd n hn))]
      linarith [mul_le_mul_of_nonneg_right (hb n hn (by omega)) (sub_nonneg.mpr (hd n hn))]
  calc
    _ = |((∑ i ∈ Ioc D N, m i * w i) - M N * w N) + M N * w N| := by rw [sub_add_cancel]
    _ ≤ _ := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (hw N hDN)]
      linarith [mul_le_mul_of_nonneg_right (hb N hDN le_rfl) (hw N hDN)]

lemma sixteen : (16 : ℝ) ^ (-(1/4:ℝ)) = 1/2 := by
  rw [Real.rpow_neg (by norm_num), show (16:ℝ) = 2 ^ (4:ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num)]
  norm_num

lemma tail (w : ℕ → ℝ) {B Y : ℝ} (hB : 0 < B) (hY : 0 ≤ Y)
    (hM : ∀ n : ℕ, 1 ≤ n → |M n| ≤ B * (n:ℝ) ^ (3/4:ℝ))
    (hw : ∀ i, 1 ≤ i → 0 ≤ w i)
    (hd : ∀ i, 1 ≤ i → w (i+1) ≤ w i)
    (hu : ∀ i, 1 ≤ i → w i ≤ Y / (i:ℝ))
    (N D : ℕ) (hD : 1 ≤ D) :
    |∑ i ∈ Ioc D N, m i * w i| ≤ 64 * B * Y * (D:ℝ)^(-(1/4:ℝ)) := by
  by_cases h : D ≤ N
  · have hDp : (0:ℝ) < D := by exact_mod_cast hD
    have block (n : ℕ) (hn : D ≤ n) (hnt : n ≤ 16 * D) :
        |∑ i ∈ Ioc D n, m i * w i| ≤ 32 * B * Y * (D:ℝ)^(-(1/4:ℝ)) := by
      have hb : ∀ i, D ≤ i → i ≤ n → |M i| ≤ B * (16 * (D:ℝ)) ^ (3/4:ℝ) := by
        intro i hi hi'
        refine (hM i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast hi'.trans hnt
      apply (abel w D n hn _ hb (fun i hi => hw i (by omega)) (fun i hi => hd i (by omega))).trans
      rw [Real.mul_rpow (by norm_num) hDp.le]
      have h16 : (16:ℝ) ^ (3/4:ℝ) ≤ 16 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) (by norm_num : (3:ℝ)/4 ≤ 1)
      calc
        _ ≤ 2 * (B * (16 * (D:ℝ) ^ (3/4:ℝ))) * (Y / D) := by
          have := hw D hD
          have := hu D hD
          gcongr
        _ = _ := by
          rw [show -(1/4:ℝ) = 3/4 - 1 by norm_num, Real.rpow_sub hDp, Real.rpow_one]
          ring
    by_cases hl : 16 * D ≤ N
    · rw [← sum_Ioc_consecutive _ (show D ≤ 16*D by omega) hl]
      apply (abs_add_le ..).trans
      have hrec := tail w hB hY hM hw hd hu N (16*D) (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hDp.le, sixteen] at hrec
      linarith only [block (16*D) (by omega) le_rfl, hrec]
    · apply (block N h (by omega)).trans
      gcongr
      norm_num
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty, abs_zero]
    positivity
termination_by N - D
decreasing_by omega

def u (Y : ℕ) (a : ℝ) (d : ℕ) := (d:ℝ)^(-a) * ((Y / d : ℕ) : ℝ)
def v (Y : ℕ) (a : ℝ) (d : ℕ) := (d:ℝ)^(-a) * ((Y:ℝ) / d)

def S (Y : ℕ) (a : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 Y, ∏ p ∈ r.primeFactors, (1 - (p:ℝ)^(-a))

lemma expand (Y : ℕ) {a : ℝ} (ha : 0 < a) :
    S Y a = ∑ d ∈ Icc 1 Y, m d * u Y a d := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (n:ℝ)^(-a), by simp [Real.zero_rpow (neg_ne_zero.mpr ha.ne')]⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change ((↑(1:ℕ)):ℝ)^(-a) = 1
      simp
    · intro i j _
      change ((↑(i*j:ℕ)):ℝ)^(-a) = (i:ℝ)^(-a) * (j:ℝ)^(-a)
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = ∑ r ∈ Icc 1 Y, ∑ d ∈ Icc 1 Y, if d ∣ r then m d * f d else 0 := by
      apply sum_congr rfl
      intro r hr
      have hr' := mem_Icc.mp hr
      have he : r.divisors = (Icc 1 Y).filter (fun d => d ∣ r) := by
        ext d
        rw [mem_filter, mem_Icc]
        constructor
        · intro h
          exact ⟨⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans hr'.2⟩,
            Nat.dvd_of_mem_divisors h⟩
        · exact fun h => Nat.mem_divisors.mpr ⟨h.2, by omega⟩
      rw [← sum_filter, ← he]
      simpa only [ArithmeticFunction.intCoe_apply] using!
        hf.prodPrimeFactors_one_sub f (show r ≠ 0 by omega)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have he : (Icc 1 Y).filter (fun r => d ∣ r) =
          (range Y.succ).filter (fun r => r ≠ 0 ∧ d ∣ r) := by
        ext r
        simp only [mem_filter, mem_Icc, mem_range]
        omega
      rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul]
      change _ * (m d * (d:ℝ)^(-a)) = _
      unfold u
      ring

lemma series (Y : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => ((∑ d ∈ Icc 1 N, m d * v Y a d : ℝ) : ℂ)) atTop
      (𝓝 ((Y:ℂ) / riemannZeta ((1+a:ℝ):ℂ))) := by
  let s : ℂ := ((1+a:ℝ):ℂ)
  let f : ℕ → ℂ := fun n => μ n
  have hs : 1 < s.re := by simp [s, ha]
  have hz : riemannZeta s * LSeries f s = 1 := by
    rw [← LSeries_zeta_eq_riemannZeta hs]
    exact LSeries_zeta_mul_Lseries_moebius hs
  have he : (Y:ℂ) / riemannZeta s = (Y:ℂ) * LSeries f s := by
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hz]
  have hsum : HasSum (LSeries.term f s) (LSeries f s) :=
    (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  rw [he]
  refine ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (Y:ℂ)).congr' ?_
  filter_upwards with N
  change (Y:ℂ) * (∑ d ∈ range (N+1), LSeries.term f s d) = _
  rw [show range (N+1) = insert 0 (Icc 1 N) by
        ext i
        simp only [mem_insert, mem_range, mem_Icc]
        omega, sum_insert (by simp), LSeries.term_zero, zero_add, mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hdp : (0:ℝ) < d := by positivity
  rw [LSeries.term_of_ne_zero hd0.ne']
  have hc : (d:ℂ)^s = Complex.ofReal ((d:ℝ)^(1+a:ℝ)) := by
    rw [Complex.ofReal_cpow hdp.le, Complex.ofReal_natCast]
  rw [hc, Real.rpow_add hdp, Real.rpow_one]
  simp only [v, m, f, Real.rpow_neg hdp.le, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_intCast]
  ring

lemma short (Y D : ℕ) {a : ℝ} (ha : 0 < a) :
    |(∑ d ∈ Icc 1 D, m d * u Y a d) - ∑ d ∈ Icc 1 D, m d * v Y a d| ≤ D := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd1 := (mem_Icc.mp hd).1
      have hp : 0 < d := hd1
      have hdp : (0:ℝ) < d := by positivity
      have hw := Real.rpow_le_one_of_one_le_of_nonpos
        (show (1:ℝ) ≤ d by exact_mod_cast hd1) (neg_nonpos.mpr ha.le)
      have hfloor : (Y:ℝ) / d ≤ ((Y / d : ℕ):ℝ) + 1 := by
        rw [div_le_iff₀ hdp, add_mul, one_mul]
        exact_mod_cast (Nat.lt_div_mul_add (a := Y) hp).le
      unfold u v
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hdp (-a)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
      apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (m_le d)
      apply le_trans (mul_le_of_le_one_right (by positivity) ?_) hw
      linarith
    _ = _ := by simp [Nat.card_Icc]

lemma bound {Y D : ℕ} (hD : 1 ≤ D) (hDY : D ≤ Y)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hM : ∀ n : ℕ, 1 ≤ n → |M n| ≤ B * (n:ℝ) ^ (3/4:ℝ)) :
    ‖(S Y a : ℂ) - (Y:ℂ) / riemannZeta ((1+a:ℝ):ℂ)‖ ≤
      (D:ℝ) + 128 * B * Y * (D:ℝ)^(-(1/4:ℝ)) := by
  have hw (i : ℕ) (hi : 1 ≤ i) : (i:ℝ)^(-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hi) (by linarith)
  have hm (i : ℕ) (hi : 1 ≤ i) : ((↑(i+1:ℕ)):ℝ)^(-a) ≤ (i:ℝ)^(-a) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_cast; omega) (by linarith)
  have hu := tail (u Y a) hB (Nat.cast_nonneg Y) hM
    (fun i _ => by unfold u; positivity)
    (fun i hi => mul_le_mul (hm i hi)
      (Nat.cast_le.mpr (Nat.div_le_div_left (by omega) hi)) (by positivity) (by positivity))
    (fun i hi => (mul_le_of_le_one_left (by positivity) (hw i hi)).trans Nat.cast_div_le) Y D hD
  apply le_of_tendsto ((tendsto_const_nhds (x := (S Y a : ℂ))).sub (series Y ha)).norm
  filter_upwards [eventually_ge_atTop D] with N hN
  have hv := tail (v Y a) hB (Nat.cast_nonneg Y) hM
    (fun i _ => by unfold v; positivity)
    (fun i hi => mul_le_mul (hm i hi)
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_cast; omega))
      (by positivity) (by positivity))
    (fun i hi => mul_le_of_le_one_left (by positivity) (hw i hi)) N D hD
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [expand Y ha, decomp _ hDY, decomp _ hN, add_sub_add_comm]
  apply (abs_add_le ..).trans
  apply add_le_add (short Y D ha)
  exact (abs_sub _ _).trans (by linarith only [hu,hv])

lemma power {Y : ℕ} (hY : 2 ≤ Y) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hM : ∀ n : ℕ, 1 ≤ n → |M n| ≤ B * (n:ℝ) ^ (3/4:ℝ)) :
    ‖(S Y a : ℂ) - (Y:ℂ) / riemannZeta ((1+a:ℝ):ℂ)‖ ≤
      (2 + 128*B) * (Y:ℝ) ^ (7/8:ℝ) := by
  have h1 : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hy : (0:ℝ) < Y := by linarith
  let x := (Y:ℝ)^(1/2:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow h1 (by norm_num)
  have hxy : x ≤ (Y:ℝ) := by
    simpa only [x, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/2 ≤ 1)
  let D := ⌈x⌉₊
  have hd : x ≤ (D:ℝ) := Nat.le_ceil x
  have hD : 1 ≤ D := by exact_mod_cast hx.trans hd
  apply (bound hD (Nat.ceil_le.mpr hxy) ha hB hM).trans
  rw [add_mul, mul_assoc 128 B]
  apply add_le_add
  · have hx' : x ≤ (Y:ℝ)^(7/8:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    change (↑⌈x⌉₊ : ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  · have he : (Y:ℝ) * x^(-(1/4:ℝ)) = (Y:ℝ)^(7/8:ℝ) := by
      unfold x
      rw [← Real.rpow_mul hy.le, show (7/8:ℝ) = 1 + 1/2 * -(1/4) by norm_num,
        Real.rpow_add hy, Real.rpow_one]
    rw [← he]
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < x by linarith) hd
      (by norm_num : -(1/4:ℝ) ≤ 0)
    simp only [mul_assoc]
    gcongr

lemma logs (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 < x → (Real.log x)^A ≤ K * x^(1/8:ℝ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop A (show (0:ℝ) < 1/8 by norm_num)).bound one_pos)
  let K := 1 + (Real.log (max T 2))^A
  have hp : 0 ≤ Real.log (max T 2) := Real.log_nonneg (by linarith [le_max_right T (2:ℝ)])
  have hk : 1 ≤ K := le_add_of_nonneg_right (Real.rpow_nonneg hp _)
  refine ⟨K, by linarith, fun x hx => ?_⟩
  have hl := Real.log_pos hx
  have hx' : 0 < x := by linarith
  by_cases ht : T ≤ x
  · have h := hT x ht
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hx' (1/8:ℝ)),
      abs_of_pos (Real.rpow_pos_of_pos hl A)] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) hk)
  · have h := Real.log_le_log hx' ((le_of_not_ge ht).trans (le_max_left T 2))
    apply (Real.rpow_le_rpow hl.le h hA.le).trans
    apply le_trans (show (Real.log (max T 2))^A ≤ K from le_add_of_nonneg_left zero_le_one)
    exact le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hx.le (by norm_num))

lemma conclusion (A : ℝ) (hA : 0 < A)
    {B : ℝ} (hB : 0 < B) (hM : ∀ n : ℕ, 1 ≤ n → |M n| ≤ B * (n:ℝ) ^ (3/4:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (a : ℝ), 2 ≤ Y → 0 < a →
      ‖(S Y a : ℂ) - (Y:ℂ) / riemannZeta ((1+a:ℝ):ℂ)‖ ≤ C * Y / (Real.log Y)^A := by
  obtain ⟨K,hK,h⟩ := logs A hA
  refine ⟨(2+128*B)*K, by positivity, fun Y a hY ha => ?_⟩
  have hy : (1:ℝ) < Y := by exact_mod_cast hY
  have hy' : (0:ℝ) < Y := by linarith
  apply (power hY ha hB hM).trans
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hy) A)]
  apply (mul_le_mul_of_nonneg_left (h Y hy) (by positivity : 0 ≤ (2+128*B) * (Y:ℝ)^(7/8:ℝ))).trans_eq
  have he : (Y:ℝ)^(7/8:ℝ) * (Y:ℝ)^(1/8:ℝ) = (Y:ℝ) := by
    rw [← Real.rpow_add hy']; norm_num
  calc
    _ = (2+128*B)*K*((Y:ℝ)^(7/8:ℝ) * (Y:ℝ)^(1/8:ℝ)) := by ring
    _ = _ := by rw [he]

lemma mertens {C K X : ℝ} (hC : 0 < C) (hK : 0 < K)
    (h : ∀ x : ℝ, X ≤ x → |M ⌊x⌋₊| ≤
      K * Real.sqrt x * Real.exp (C * Real.sqrt (Real.log x) / Real.log (Real.log x))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → |M n| ≤ B * (n:ℝ) ^ (3/4:ℝ) := by
  let T := max X (Real.exp (Real.exp 1))
  have ht : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (le_max_right ..)
  refine ⟨max T (K * Real.exp (C^2)), lt_of_lt_of_le ht (le_max_left ..), fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  by_cases hs : (n:ℝ) ≤ T
  · apply (M_le n).trans
    exact (hs.trans (le_max_left ..)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by norm_num)))
  have hnt := le_of_not_ge hs
  have hnX : X ≤ (n:ℝ) := (le_max_left ..).trans hnt
  have hnE : Real.exp (Real.exp 1) ≤ (n:ℝ) := (le_max_right ..).trans hnt
  have hL : Real.exp 1 ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le hn0).mpr hnE
  have hL0 : 0 < Real.log (n:ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLL := (Real.le_log_iff_exp_le hL0).mpr hL
  have hex : C * Real.sqrt (Real.log n) / Real.log (Real.log n) ≤ C^2 + Real.log n / 4 := by
    refine (div_le_self (by positivity) hLL).trans ?_
    nlinarith [Real.sq_sqrt hL0.le, sq_nonneg (C - Real.sqrt (Real.log n)/2)]
  have hm := h n hnX
  rw [Nat.floor_natCast] at hm
  apply hm.trans
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
    (show 0 ≤ K * Real.sqrt n by positivity)).trans
  rw [Real.exp_add, Real.sqrt_eq_rpow,
    show Real.log n / 4 = Real.log n * (1/4:ℝ) by ring, ← Real.rpow_def_of_pos hn0]
  calc
    _ = K * Real.exp (C^2) * ((n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/4:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hn0, show (1/2:ℝ)+1/4 = 3/4 by norm_num]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end JordanHyperbola
end

open JordanHyperbola

theorem Conjectures.Goldbach.FixedEvenJordanProductUniformHyperbolaMean : (by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (Y : ℕ) (α : ℝ), 2 ≤ Y → 0 < α →
    let J := fun r : ℕ => ∏ p ∈ r.primeFactors, (1 - Real.rpow (p : ℝ) (-α))
    ‖((∑ r ∈ Finset.Icc 1 Y, J r : ℝ) : ℂ) -
        (Y : ℂ) / riemannZeta (((1+α : ℝ)) : ℂ)‖
       ≤ C * (Y : ℝ) / Real.rpow (Real.log (Y : ℝ)) A) := by
  intro A hA
  obtain ⟨C,K,X,hC,hK,_,h⟩ :=
    Conjectures.NegMoments.MertensLiouvilleRhClosure riemannHypothesis
  obtain ⟨B,hB,hm⟩ := mertens (X := X) hC hK (fun x hx => (h x hx).1)
  exact conclusion A hA hB hm
