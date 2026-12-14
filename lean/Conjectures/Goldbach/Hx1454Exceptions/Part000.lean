import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.GoldbachTransfer -/
section
namespace HXEX19

open Finset ArithmeticFunction GoldbachDensity GoldbachDensityTransfer Filter
open scoped Topology

noncomputable def ramanujanMass (n q : ℕ) : ℂ :=
  (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a

noncomputable def singularSeries (n : ℕ) : ℝ :=
  ∑' q : ℕ, (ramanujanMass n q).re

private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private theorem ramanujanMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    ramanujanMass n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : (∑ a ∈ (range q).filter (fun a => a.Coprime q), rationalPhase n q a) =
      ∏ p∈S, ((if p∣n then (p:ℂ) else 0)-1) := squarefree_ramanujan_sum S hS n
  change (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 * _ = _
  rw [div_pow,hμ,hR,hφ,← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

private theorem ramanujanMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    ramanujanMass n q = 0 := by
  simp [ramanujanMass,moebius_eq_zero_of_not_squarefree h]

theorem sum_by_support (n P : ℕ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    (∑ q ∈ range (P + 1), f (ramanujanMass n q)) =
    ∑ s ∈ (primesThrough P).powerset,
      if modulusOf s ≤ P then f (localProduct n s : ℂ) else 0 := by
  classical
  let T := (range (P + 1)).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      have hqu : q ≤ P := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2),hsqp⟩
  have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, f (ramanujanMass n q) := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      rw [ramanujanMass_nonSquarefree n hs, hf]
    _ = ∑ s ∈ U, f (ramanujanMass n (modulusOf s)) := by rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, f (localProduct n s : ℂ) :=
      sum_congr rfl (fun _ hs => by rw [ramanujanMass_support n (hprime hs)])
    _ = _ := sum_filter ..

theorem ramanujanMass_summable {n : ℕ} (hn : 0 < n) :
    Summable (ramanujanMass n) := by
  obtain ⟨C, hC, hbound⟩ := weighted_euler_bound (show (0 : ℝ) < 1 by norm_num)
  refine summable_norm_iff.mp (summable_of_sum_range_le (c := C * (n : ℝ) ^ (1 : ℝ))
    (fun _ => norm_nonneg _) ?_)
  rintro (_ | P)
  · rw [range_zero, sum_empty]
    positivity
  rw [sum_by_support n P (fun z => ‖z‖) (by simp)]
  refine le_trans ?_ ((weighted_singular_sum n P).le.trans (hbound n P hn))
  refine sum_le_sum fun s hs => ?_
  have hprime : ∀ p ∈ s, Nat.Prime p :=
    fun _ hp => (mem_filter.mp ((mem_powerset.mp hs) hp)).2
  have hpos : 1 ≤ modulusOf s := prod_pos fun p hp => (hprime p hp).pos
  have hsq : 1 ≤ Real.sqrt (modulusOf s) := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hsq
  · positivity

theorem singularSeries_hasSum {n : ℕ} (hn : 0 < n) :
    HasSum (ramanujanMass n) (singularSeries n : ℂ) := by
  have heq : (singularSeries n : ℂ) = ∑' q : ℕ, ramanujanMass n q := by
    rw [singularSeries, Complex.ofReal_tsum]
    refine tsum_congr fun q => ?_
    by_cases hq : Squarefree q
    · have hprime : ∀ p ∈ q.primeFactors, Nat.Prime p :=
        fun _ hp => (Nat.mem_primeFactors.mp hp).1
      have h := ramanujanMass_support n hprime
      rw [show modulusOf q.primeFactors = q from Nat.prod_primeFactors_of_squarefree hq] at h
      rw [h, Complex.ofReal_re]
    · simp [ramanujanMass_nonSquarefree n hq]
  rw [heq]
  exact (ramanujanMass_summable hn).hasSum

theorem sum_ramanujanMass (n P : ℕ) :
    ∑ q ∈ range (P + 1), ramanujanMass n q = (truncatedSingular n P : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum, sum_by_support n P Complex.re (by simp)]
    simp only [Complex.ofReal_re, truncatedSingular]
  · rw [Complex.im_sum, sum_by_support n P Complex.im (by simp)]
    simp

theorem truncatedSingular_tendsto {n : ℕ} (hn : 0 < n) :
    Tendsto (truncatedSingular n) atTop (𝓝 (singularSeries n)) := by
  have hs := Complex.hasSum_re (singularSeries_hasSum hn)
  rw [Complex.ofReal_re] at hs
  refine (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr' ?_
  refine Eventually.of_forall fun P => ?_
  change (∑ q ∈ range (P + 1), (ramanujanMass n q).re) = truncatedSingular n P
  rw [sum_by_support n P Complex.re (by simp)]
  simp only [Complex.ofReal_re, truncatedSingular]

theorem singularSeries_lower {n : ℕ} (hn : 0 < n) (he : Even n) :
    1 / 2 ≤ singularSeries n := by
  obtain ⟨P₀,hP₀⟩ := truncated_singular_positive
  refine ge_of_tendsto (truncatedSingular_tendsto hn) ?_
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop n] with P hP hpn
  have h1 : 1 ≤ P := by omega
  exact hP₀ P hP n hn (hpn.trans (le_self_pow₀ h1 (by norm_num))) he

theorem exceptionalCount_of_meanSquare19_8 {ε : ℝ} (hε : 0 < ε)
    (hMS : ∃ A : ℝ, ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
      ∑ n ∈ Ioc Y (2 * Y), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        A * (Y : ℝ) ^ (19 / 8 + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) := by
  obtain ⟨A,N,hmean⟩ := hMS
  obtain ⟨N₁,hprime⟩ := exceptional_mangoldt_eventually (1 / 4) (by norm_num)
  refine exceptionalCount_of_half_intervals (K := 64 * max A 0)
    (show 0 < 3 / 8 + ε by linarith) (2 * (N + N₁ + 1)) ?_
  intro X hX
  have hXr : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let S := exceptionSet X \ exceptionSet (X / 2)
  
  have hsub : S ⊆ Ioc (X / 2) (2 * (X / 2)) := by
    intro n hn
    obtain ⟨hmem, hout⟩ := mem_sdiff.mp hn
    obtain ⟨hr, he⟩ := mem_filter.mp hmem
    have hle : n ≤ X := Nat.le_of_lt_succ (mem_range.mp hr)
    have hgt : X / 2 < n := by
      by_contra! h
      exact hout (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),he⟩)
    have hev : n % 2 = 0 := he.2.1
    exact mem_Ioc.mpr ⟨hgt, by omega⟩
  have hgap (n : ℕ) (hn : n ∈ S) :
      (X : ℝ) / 8 ≤ |mangoldtConvolution n - (n : ℝ) * singularSeries n| := by
    have he : exceptional n := (mem_filter.mp (mem_sdiff.mp hn).1).2
    have hgt := (mem_Ioc.mp (hsub hn)).1
    have hx2n : (X : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : X ≤ 2 * n)
    have h₁ := hprime n (by omega) he
    have h₂ := mul_le_mul_of_nonneg_left
      (singularSeries_lower (by omega : 0 < n) (Nat.even_iff.mpr he.2.1)) (Nat.cast_nonneg n)
    rw [abs_sub_comm]
    exact le_trans (by linarith only [hx2n, h₁, h₂]) (le_abs_self _)
  have hpow : ((X / 2 : ℕ) : ℝ) ^ (19 / 8 + ε) ≤ (X : ℝ) ^ (19 / 8 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self X 2) (by linarith)
  have htot : (S.card : ℝ) * ((X : ℝ) / 8) ^ 2 ≤ max A 0 * (X : ℝ) ^ (19 / 8 + ε) := by
    calc
      _ = ∑ _n ∈ S, ((X : ℝ) / 8) ^ 2 := by simp
      _ ≤ ∑ n ∈ S, |mangoldtConvolution n - (n : ℝ) * singularSeries n| ^ 2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hgap n hn) 2
      _ = ∑ n ∈ S, (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 :=
        sum_congr rfl fun _ _ => sq_abs _
      _ ≤ ∑ n ∈ Ioc (X / 2) (2 * (X / 2)),
          (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ A * ((X / 2 : ℕ) : ℝ) ^ (19 / 8 + ε) := hmean (X / 2) (by omega)
      _ ≤ _ := mul_le_mul (le_max_left _ _) hpow
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (le_max_right _ _)
  rw [show 19 / 8 + ε = 2 + (3 / 8 + ε) by ring, Real.rpow_add hXr, Real.rpow_two] at htot
  change (S.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hXr)
  calc
    _ = 64 * ((S.card : ℝ) * ((X : ℝ) / 8) ^ 2) := by ring
    _ ≤ 64 * (max A 0 * ((X : ℝ) ^ 2 * (X : ℝ) ^ (3 / 8 + ε))) :=
      mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = _ := by ring

end HXEX19
end

/- Goldbach19.FourierTransfer -/
section
namespace HXEX19.FourierTransfer

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensityTransfer GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem flat_weight_coefficient (X : ℕ) (w : ℕ → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hflat : ∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ))
    {n : ℕ} (hn : n ≤ 2 * X) :
    fourierCoeff (fun t => positiveFrequencySeries w t ^ 2) (n : ℤ) =
      (mangoldtConvolution n : ℂ) := by
  rw [square_series_coefficient hw, mangoldtConvolution]
  push_cast
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [hflat j (by omega), hflat (n - j) (by omega)]

private theorem norm_five (a b c d : ℂ) :
    ‖a + b + b + c + d‖ ^ 2 ≤
      5 * (‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have ht : ‖a + b + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    linarith only [norm_add_le a b, norm_add_le (a+b) b,
      norm_add_le (a+b+b) c, norm_add_le (a+b+b+c) d]
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  linarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
    sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
    sq_nonneg (‖c‖ - ‖d‖)]

theorem dyadic_fourier_bound (X : ℕ) (w : ℕ → ℂ)
    (hw : Summable (fun n => ‖w n‖))
    (hflat : ∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ))
    (D M G : AddCircle (1 : ℝ) → ℂ)
    (hsplit : ∀ t, positiveFrequencySeries w t = D t + M t)
    (hD : MemLp (fun t => D t ^ 2) 2 haarAddCircle)
    (hMix : MemLp (fun t => M t * D t) 2 haarAddCircle)
    (hRest : MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle)
    (hG : Integrable G haarAddCircle) :
    ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
      5 * ((∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) +
        2 * (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) +
        (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) +
        ∑ n ∈ Ioc X (2 * X),
          ‖fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2) := by
  let A := fun t => D t ^ 2
  let B := fun t => M t * D t
  let C := fun t => M t ^ 2 - G t
  have ha : Integrable A haarAddCircle := hD.integrable (by norm_num)
  have hb : Integrable B haarAddCircle := hMix.integrable (by norm_num)
  have hc : Integrable C haarAddCircle := hRest.integrable (by norm_num)
  have hf : (fun t => positiveFrequencySeries w t ^ 2) = A + B + B + C + G := by
    funext t
    simp only [A, B, C, Pi.add_apply, hsplit]
    ring
  let E := Ioc X (2 * X)
  let err := fun n : ℕ => fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)
  have hstep (n : ℕ) (hn : n ∈ E) :
      (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        5 * (‖fourierCoeff A (n : ℤ)‖ ^ 2 + 2 * ‖fourierCoeff B (n : ℤ)‖ ^ 2 +
              ‖fourierCoeff C (n : ℤ)‖ ^ 2 + ‖err n‖ ^ 2) := by
    have hcoeff := flat_weight_coefficient X w hw hflat (mem_Ioc.mp hn).2
    rw [hf, fourierCoeff.add (((ha.add hb).add hb).add hc) hG,
      fourierCoeff.add ((ha.add hb).add hb) hc, fourierCoeff.add (ha.add hb) hb,
      fourierCoeff.add ha hb] at hcoeff
    simp only [Pi.add_apply] at hcoeff
    have hid : (((mangoldtConvolution n - (n : ℝ) * singularSeries n : ℝ)) : ℂ) =
        fourierCoeff A (n : ℤ) + fourierCoeff B (n : ℤ) + fourierCoeff B (n : ℤ) +
          fourierCoeff C (n : ℤ) + err n := by
      rw [Complex.ofReal_sub, ← hcoeff]
      unfold err
      ring
    have hz := norm_five (fourierCoeff A (n : ℤ)) (fourierCoeff B (n : ℤ))
      (fourierCoeff C (n : ℤ)) (err n)
    rwa [← hid, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hz
  apply (sum_le_sum hstep).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfirst : ∑ n ∈ E, ‖fourierCoeff A (n : ℤ)‖ ^ 2 ≤
      ∫ t, ‖D t‖ ^ 4 ∂haarAddCircle := by
    apply (nat_fourier_bessel E A hD).trans
    exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp [A]
      rw [norm_pow, ← pow_mul]))
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add (add_le_add hfirst
      (mul_le_mul_of_nonneg_left (nat_fourier_bessel E B hMix) (by norm_num)))
      (nat_fourier_bessel E C hRest)) _) (by norm_num)

def HasFourierBounds (X : ℕ) (B : ℝ) : Prop :=
  ∃ (w : ℕ → ℂ) (D M G : AddCircle (1 : ℝ) → ℂ),
    Summable (fun n => ‖w n‖) ∧
    (∀ j ≤ 2 * X, w j = (vonMangoldt j : ℂ)) ∧
    (∀ t, positiveFrequencySeries w t = D t + M t) ∧
    MemLp (fun t => D t ^ 2) 2 haarAddCircle ∧
    MemLp (fun t => M t * D t) 2 haarAddCircle ∧
    MemLp (fun t => M t ^ 2 - G t) 2 haarAddCircle ∧
    Integrable G haarAddCircle ∧
    (∫ t, ‖D t‖ ^ 4 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t * D t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∫ t, ‖M t ^ 2 - G t‖ ^ 2 ∂haarAddCircle) ≤ B ∧
    (∑ n ∈ Ioc X (2 * X),
      ‖fourierCoeff G (n : ℤ) - (((n : ℝ) * singularSeries n : ℝ) : ℂ)‖ ^ 2) ≤ B

theorem mean_square_of_fourier_bounds {X : ℕ} {B : ℝ} (h : HasFourierBounds X B) :
    ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
      25 * B := by
  obtain ⟨w, D, M, G, hw, hflat, hsplit, hD, hMix, hRest, hG, h₁, h₂, h₃, h₄⟩ := h
  apply (dyadic_fourier_bound X w hw hflat D M G hsplit hD hMix hRest hG).trans
  linarith only [h₁, h₂, h₃, h₄]

theorem exceptionalCount_of_fourier_bounds {ε : ℝ} (hε : 0 < ε)
    (h : ∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      HasFourierBounds X (A * (X : ℝ) ^ (19 / 8 + ε))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((exceptionSet X).card : ℝ) ≤ C * (X : ℝ) ^ (3 / 8 + ε) := by
  obtain ⟨A, N, h⟩ := h
  apply exceptionalCount_of_meanSquare19_8 hε
  refine ⟨25 * A, N, fun X hX => ?_⟩
  rw [mul_assoc]
  exact mean_square_of_fourier_bounds (h X hX)

end HXEX19.FourierTransfer
end

/- Goldbach19.FourierScope -/
section
namespace HXEX19.FourierTransfer

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensityTransfer GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem fourier_bounds_of_mean_square {X : ℕ} {B : ℝ}
    (h : ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤ B) :
    HasFourierBounds X B := by
  let w := fun j : ℕ => if j ≤ 2 * X then (vonMangoldt j : ℂ) else 0
  have hw : Summable (fun j => ‖w j‖) := by
    apply summable_of_ne_finset_zero (s := range (2 * X + 1))
    intro j hj
    simp only [mem_range] at hj
    simp [w, show ¬ j ≤ 2 * X by omega]
  have hflat (j : ℕ) (hj : j ≤ 2 * X) : w j = (vonMangoldt j : ℂ) := ite_eq_left hj
  have hB : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans h
  let M := positiveFrequencySeries w
  refine ⟨w, fun _ => 0, M, fun t => M t ^ 2, hw, hflat, fun t => (zero_add _).symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · exact ((series_continuous hw).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simpa using hB
  · simpa using hB
  · simpa using hB
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun n hn => ?_
  unfold M
  rw [flat_weight_coefficient X w hw hflat (mem_Ioc.mp hn).2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem eventual_fourier_bounds_iff (ε : ℝ) :
    (∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      HasFourierBounds X (A * (X : ℝ) ^ (19 / 8 + ε))) ↔
    (∃ A : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Ioc X (2 * X), (mangoldtConvolution n - (n : ℝ) * singularSeries n) ^ 2 ≤
        A * (X : ℝ) ^ (19 / 8 + ε)) := by
  constructor
  · rintro ⟨A, N, h⟩
    refine ⟨25 * A, N, fun X hX => ?_⟩
    rw [mul_assoc]
    exact mean_square_of_fourier_bounds (h X hX)
  · rintro ⟨A, N, h⟩
    exact ⟨A, N, fun X hX => fourier_bounds_of_mean_square (h X hX)⟩

end HXEX19.FourierTransfer
end

/- Goldbach19.ExtendedModel -/
section
namespace HXEX19.ExtendedModel

open Finset MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure Flat (X : ℕ) (w : ℕ → ℂ) : Prop where
  summable : Summable fun j => ‖w j‖
  zero : w 0 = 0
  one : ∀ j : ℕ, 0 < j → j ≤ 2 * X → w j = 1

noncomputable def square (w : ℕ → ℂ) (t : AddCircle (1 : ℝ)) : ℂ :=
  positiveFrequencySeries w t ^ 2

theorem square_coeff {X n : ℕ} {w : ℕ → ℂ} (hw : Flat X w) (hn : 0 < n) (hx : n ≤ 2 * X) :
    fourierCoeff (square w) (n : ℤ) = (n : ℂ) - 1 := by
  unfold square
  rw [square_series_coefficient hw.summable, sum_range_succ, Nat.sub_self, hw.zero, mul_zero, add_zero]
  obtain _ | k := n
  · omega
  rw [sum_range_succ', hw.zero, zero_mul, add_zero]
  have he : (∑ j ∈ range k, w (j + 1) * w (k + 1 - (j + 1))) = ∑ _j ∈ range k, (1 : ℂ) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [hw.one _ (by omega) (by omega), hw.one _ (by omega) (by omega), one_mul]
  rw [he]
  simp

noncomputable def translate (w : ℕ → ℂ) (q a : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) ^ 2 *
    square w (t - (arcCenter (q,a) : AddCircle (1 : ℝ)))

noncomputable def block (w : ℕ → ℂ) (q : ℕ) :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), translate w q a

noncomputable def model (w : ℕ → ℂ) (P : ℕ) :=
  ∑ q ∈ range (P + 1), block w q

variable {X : ℕ} {w : ℕ → ℂ}

private theorem translate_integrable (hw : Flat X w) (q a : ℕ) :
    Integrable (translate w q a) haarAddCircle := by
  have hc : Continuous (translate w q a) :=
    continuous_const.mul (((series_continuous hw.summable).pow 2).comp
      (continuous_id.sub continuous_const))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem block_integrable (hw : Flat X w) (q : ℕ) :
    Integrable (block w q) haarAddCircle :=
  integrable_finsetSum' _ (fun a _ => translate_integrable hw q a)

theorem model_integrable (hw : Flat X w) (P : ℕ) :
    Integrable (model w P) haarAddCircle :=
  integrable_finsetSum' _ (fun q _ => block_integrable hw q)

private theorem phase (q a n : ℕ) :
    fourier (-(n : ℤ)) (arcCenter (q,a) : AddCircle (1 : ℝ)) = rationalPhase n q a := by
  rw [fourier_coe_apply, rationalPhase, arcCenter]
  push_cast
  congr 1
  ring

theorem model_coeff {n : ℕ} (hw : Flat X w) (hn : 0 < n) (hx : n ≤ 2 * X) (P : ℕ) :
    fourierCoeff (model w P) (n : ℤ) =
      (((n : ℝ) - 1) * truncatedSingular n P : ℝ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast,
    ← sum_ramanujanMass, model, fourierCoeff.sum _ _ (fun q _ => block_integrable hw q),
    Finset.sum_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  rw [block, fourierCoeff.sum _ _ (fun a _ => translate_integrable hw q a), Finset.sum_apply,
    ramanujanMass, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  unfold translate
  rw [fourierCoeff.const_mul, fourierCoeff_translate, phase, square_coeff hw hn hx]
  ring

end HXEX19.ExtendedModel
end
