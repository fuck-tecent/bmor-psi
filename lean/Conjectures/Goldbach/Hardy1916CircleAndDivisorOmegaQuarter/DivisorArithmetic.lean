import Mathlib

noncomputable section
open Finset Filter
open scoped Topology

namespace Hardy1916Divisor

def saw (x : ℝ) : ℝ := Int.fract x - 1 / 2

lemma saw_abs (x : ℝ) : |saw x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by unfold saw; linarith [Int.fract_nonneg x],
    by unfold saw; linarith [Int.fract_lt_one x]⟩

def divisorMain (x : ℝ) : ℝ :=
  x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x

def divisorError (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) - divisorMain N

def divisorErrorReal (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊, ((Nat.divisors n).card : ℝ)) - divisorMain x

-- Harmonic and hyperbola estimates adapted from l1ssandra’s Voronoi1904DirichletDivisorOneThirdBound proof.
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

lemma floor_sq_eq (u : ℝ) (hu : 0 ≤ u) : ⌊u ^ 2⌋₊.sqrt = ⌊u⌋₊ := by
  have hlow : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu
  have hhigh : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  symm
  apply Nat.eq_sqrt'.mpr
  constructor
  · apply Nat.le_floor
    push_cast
    gcongr
  · apply (Nat.floor_lt' (by positivity : (⌊u⌋₊ + 1) ^ 2 ≠ 0)).mpr
    push_cast
    gcongr

lemma abs_divisorErrorReal_add_saw (u : ℝ) (hu : 1 ≤ u) :
    |divisorErrorReal (u ^ 2) + 2 * ∑ n ∈ Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)| ≤ 20 := by
  let x : ℝ := u ^ 2
  let N : ℕ := ⌊x⌋₊
  let m : ℝ := N.sqrt
  let q := x - m ^ 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hsqrt : N.sqrt = ⌊u⌋₊ := floor_sq_eq u (by linarith)
  have hmN : 1 ≤ N.sqrt := hsqrt ▸ (Nat.one_le_floor_iff u).mpr hu
  have hm : 1 ≤ m := Nat.cast_le.mpr hmN
  have hm0 : 0 < m := by linarith
  have hq : 0 ≤ q := by
    have hh : m ^ 2 ≤ (N : ℝ) := by
      dsimp only [m]
      exact_mod_cast Nat.sqrt_le' N
    exact sub_nonneg.mpr (hh.trans (Nat.floor_le hx.le))
  have hq2 : q ≤ 2 * m + 1 := by
    have hh : x < (m + 1) ^ 2 := by
      have h : N + 1 ≤ (N.sqrt + 1) ^ 2 := Nat.succ_le_succ_sqrt' N
      have hc : (N : ℝ) + 1 ≤ (m + 1) ^ 2 := by
        dsimp only [m]
        exact_mod_cast h
      exact (Nat.lt_floor_add_one x).trans_le hc
    dsimp only [q]
    nlinarith only [hh]
  have hqdiv : q / m ≤ 3 := (div_le_iff₀ hm0).2 (by linarith)
  have hqdiv0 : 0 ≤ q / m := div_nonneg hq hm0.le
  have hxm : x ≤ 4 * m ^ 2 := by
    dsimp only [q] at hq2
    nlinarith only [hq2, hm, mul_nonneg hm0.le (sub_nonneg.mpr hm)]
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
  have hlog : q ≤ x * Real.log (x / m ^ 2) ∧ x * Real.log (x / m ^ 2) ≤ q + 9 := by
    have hz : 0 < x / m ^ 2 := by positivity
    constructor
    · calc
        q = x * (1 - (x / m ^ 2)⁻¹) := by dsimp [q]; rw [inv_div]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hz) hx.le
    · calc
        _ ≤ x * (x / m ^ 2 - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz) hx.le
        _ = q + (q / m) ^ 2 := by dsimp [q]; field_simp; ring
        _ ≤ q + 9 := by nlinarith only [mul_nonneg hqdiv0 (sub_nonneg.mpr hqdiv), hqdiv]
  have hfloor (n : ℕ) : ((N / n : ℕ) : ℝ) = x / n - 1 / 2 - saw (x / n) := by
    have h := Int.natCast_floor_eq_floor (show 0 ≤ x / (n : ℝ) by positivity)
    rw [Nat.floor_div_natCast] at h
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
  change |(∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) - divisorMain x +
    2 * ∑ n ∈ Icc 1 ⌊u⌋₊, saw (x / n)| ≤ 20
  rw [← hsqrt]
  have hrewrite :
      (∑ n ∈ Icc 1 N, ((Nat.divisors n).card : ℝ)) - divisorMain x +
        2 * (∑ n ∈ Icc 1 N.sqrt, saw (x / n)) =
      2 * x * ε + q / m + (q - x * Real.log (x / m ^ 2)) := by
    rw [divisor_hyperbola, hsum, divisorMain, Real.log_div hx.ne' (pow_ne_zero 2 hm0.ne'),
      Real.log_pow m]
    dsimp only [ε, q, m]
    field_simp
    ring
  rw [hrewrite]
  have ht := abs_add_le (2 * x * ε) (q / m)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * x by positivity), abs_of_nonneg hqdiv0] at ht
  have ht' := abs_add_le (2 * x * ε + q / m) (q - x * Real.log (x / m ^ 2))
  rw [abs_of_nonpos (sub_nonpos.mpr hlog.1)] at ht'
  linarith only [ht, ht', hεx, hqdiv, hlog.2]

lemma abs_divisorMain_sub_floor (x : ℝ) (hx : 1 ≤ x) :
    |divisorMain x - divisorMain ⌊x⌋₊| ≤ Real.log x + 1 + |2 * Real.eulerMascheroniConstant - 1| := by
  let y : ℝ := (⌊x⌋₊ : ℕ)
  have hy : 1 ≤ y := by
    dsimp only [y]
    exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have hyx : y ≤ x := Nat.floor_le (by linarith)
  have hd : x - y ≤ 1 := by
    have h := Nat.lt_floor_add_one x
    dsimp only [y]
    linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogyx : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
  have hnonneg : 0 ≤ x * Real.log x - y * Real.log y := sub_nonneg.mpr
    (mul_le_mul hyx hlogyx hlogy hx0.le)
  have hlogdiff : y * (Real.log x - Real.log y) ≤ x - y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    calc
      _ ≤ y * (x / y - 1) := by
        gcongr
        exact Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
      _ = x - y := by field_simp
  have hbound : x * Real.log x - y * Real.log y ≤ Real.log x + 1 := by
    have he : (x - y) * Real.log x ≤ Real.log x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hd hlogx
    linarith only [he, hlogdiff, hd]
  change |divisorMain x - divisorMain y| ≤ _
  rw [show divisorMain x - divisorMain y =
      (x * Real.log x - y * Real.log y) + (2 * Real.eulerMascheroniConstant - 1) * (x - y) by
    unfold divisorMain
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hnonneg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hyx)]
  gcongr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (abs_nonneg (2 * Real.eulerMascheroniConstant - 1))

lemma abs_divisorErrorReal_le (x : ℝ) (hx : 1 ≤ x) :
    |divisorErrorReal x| ≤ |divisorError ⌊x⌋₊| +
      (Real.log x + 1 + |2 * Real.eulerMascheroniConstant - 1|) := by
  rw [show divisorErrorReal x = divisorError ⌊x⌋₊ - (divisorMain x - divisorMain ⌊x⌋₊) by
    unfold divisorErrorReal divisorError
    ring]
  rw [sub_eq_add_neg]
  calc
    _ ≤ |divisorError ⌊x⌋₊| + |-(divisorMain x - divisorMain ⌊x⌋₊)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; gcongr; exact abs_divisorMain_sub_floor x hx

def sawSum (u : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊u⌋₊, saw (u ^ 2 / n)

def divisorTest (u : ℝ) : ℂ :=
  (sawSum u : ℂ) * Complex.exp ((-4 * Real.pi * u : ℝ) * Complex.I)

private lemma abs_sawSum_le (u : ℝ) (hu : 0 ≤ u) : |sawSum u| ≤ u / 2 := by
  unfold sawSum
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊u⌋₊, |saw (u ^ 2 / n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 ⌊u⌋₊, (1 / 2 : ℝ) := Finset.sum_le_sum fun _ _ => saw_abs _
    _ = (⌊u⌋₊ : ℝ) / 2 := by simp [Nat.card_Icc, div_eq_mul_inv]
    _ ≤ u / 2 := by gcongr; exact Nat.floor_le hu

private lemma sqrt_sqrt_eq_rpow (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  norm_num

private lemma sawSum_bound_of_discrete (c : ℝ) (hc : 0 < c) (X : ℕ)
    (hX : ∀ N ≥ X, |divisorError N| ≤ c * (N : ℝ) ^ ((1 : ℝ) / 4)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, 1 ≤ u → |sawSum u| ≤ c * Real.sqrt u + A := by
  have hlogO := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
    (show 0 < c / 2 by positivity)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlogO
  let M := max 1 (max (X : ℝ) B)
  let A := M / 2 + (21 + |2 * Real.eulerMascheroniConstant - 1|) / 2
  have hM : 1 ≤ M := le_max_left _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A, hA, fun u hu => ?_⟩
  rcases le_or_gt M u with hMu | huM
  · have hu0 : 0 ≤ u := by linarith
    have hx : 1 ≤ u ^ 2 := by nlinarith only [hu, mul_nonneg hu0 (sub_nonneg.mpr hu)]
    have hNu : X ≤ ⌊u ^ 2⌋₊ := Nat.le_floor (calc
      (X : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      _ ≤ u := hMu
      _ ≤ u ^ 2 := by nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hu)])
    have hpower : (⌊u ^ 2⌋₊ : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt u := by
      rw [← sqrt_sqrt_eq_rpow _ (Nat.cast_nonneg _)]
      simpa only [Real.sqrt_sq hu0] using
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.floor_le (sq_nonneg u)))
    have hlog : Real.log u ≤ c / 2 * Real.sqrt u := by
      have h := hB u ((le_max_right _ _).trans ((le_max_right _ _).trans hMu))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu),
        ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg u)] using h
    have hlog' : 2 * Real.log u ≤ c * Real.sqrt u := by
      convert mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2) using 1
      ring
    have hErr := abs_divisorErrorReal_le (u ^ 2) hx
    rw [Real.log_pow] at hErr
    norm_num at hErr
    have hdisc := (hX _ hNu).trans (mul_le_mul_of_nonneg_left hpower hc.le)
    have htriangle := abs_add_le (divisorErrorReal (u ^ 2) + 2 * sawSum u) (-divisorErrorReal (u ^ 2))
    have hcancel : divisorErrorReal (u ^ 2) + 2 * sawSum u + -divisorErrorReal (u ^ 2) =
        2 * sawSum u := by ring
    rw [hcancel, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htriangle
    have hreal : |divisorErrorReal (u ^ 2) + 2 * sawSum u| ≤ 20 :=
      abs_divisorErrorReal_add_saw u hu
    have hMA : (21 + |2 * Real.eulerMascheroniConstant - 1|) / 2 ≤ A :=
      le_add_of_nonneg_left (by positivity)
    linarith only [hErr, hdisc, htriangle, hreal, hMA, hlog']
  · have h := (abs_sawSum_le u (by linarith)).trans (by linarith : u / 2 ≤ M / 2)
    have h₁ : M / 2 ≤ A := le_add_of_nonneg_right (by positivity)
    have h₂ : 0 ≤ c * Real.sqrt u := by positivity
    linarith only [h, h₁, h₂]

open MeasureTheory in
lemma divisorOmega_of_integral
    (h : ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℕ in atTop,
      a * (T : ℝ) * Real.sqrt T ≤ ‖∫ u in (1 : ℝ)..(T : ℝ), divisorTest u‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ |divisorError N| := by
  obtain ⟨a, ha, hlower⟩ := h
  refine ⟨a / 2, by positivity, fun X => ?_⟩
  by_contra! hnone
  obtain ⟨A, hA, hupper⟩ := sawSum_bound_of_discrete _ (by positivity) X
    (fun n hn => (hnone n hn).le)
  have hsqrt : Tendsto (fun T : ℕ => Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hlT, hT, hbig⟩ := (hlower.and ((eventually_ge_atTop (1 : ℕ)).and
    (hsqrt.eventually_gt_atTop (A / (a / 2))))).exists
  have hTreal : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : 0 < (T : ℝ) := by linarith
  have htest : ‖∫ u in (1 : ℝ)..(T : ℝ), divisorTest u‖ ≤
      ((a / 2) * Real.sqrt T + A) * ((T : ℝ) - 1) := by
    have hn (u : ℝ) (hu : u ∈ Set.uIoc (1 : ℝ) T) :
        ‖divisorTest u‖ ≤ (a / 2) * Real.sqrt T + A := by
      rw [Set.uIoc_of_le hTreal] at hu
      rw [divisorTest, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact (hupper u hu.1.le).trans (by gcongr; exact hu.2)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hTreal)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hn
  have hsmall : (a / 2) * Real.sqrt T + A < a * Real.sqrt T := by
    have h' := (div_lt_iff₀ (by positivity : 0 < a / 2)).mp hbig
    linarith only [h']
  have hupper' : ‖∫ u in (1 : ℝ)..(T : ℝ), divisorTest u‖ ≤
      ((a / 2) * Real.sqrt T + A) * T :=
    htest.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (not_lt_of_ge hlT) (hupper'.trans_lt (by
    rw [mul_right_comm a]
    exact mul_lt_mul_of_pos_right hsmall hTpos))

end Hardy1916Divisor
