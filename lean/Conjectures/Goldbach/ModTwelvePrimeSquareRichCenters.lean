import Mathlib
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve
import Conjectures.Goldbach.KcDeviationSingularSeriesSquareAverage

namespace ModTwelveCenters
open Finset Filter Real
open scoped Topology
noncomputable section

def pref (y : ℝ) := (Ioc 0 ⌊y⌋₊).filter fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD 12]
def band (y : ℝ) := pref (3 / 2 * y) \ pref y

theorem band_lower : ∀ᶠ y : ℝ in atTop, y / 20 ≤ ((band y).card : ℝ) * log y := by
  have t : Tendsto (fun y : ℝ => ((pref y).card : ℝ) * log y / y) atTop (𝓝 (1/4)) := by
    have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 12) (a := 1) (by decide)
    rw [show Nat.totient 12 = 4 by decide] at ht
    simpa [pref, one_div] using ht
  have tu := t.comp (tendsto_id.const_mul_atTop (show (0:ℝ) < 3/2 by norm_num))
  filter_upwards [t.eventually_lt_const (show (1:ℝ)/4 < 26/100 by norm_num),
    tu.eventually_const_lt (show (24:ℝ)/100 < 1/4 by norm_num),
    eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (10 * log (3/2))]
    with y hlo hhi hy hlog
  have hy0 : 0 < y := by linarith
  change 24/100 < ((pref (3 / 2 * y)).card : ℝ) * log (3 / 2 * y) / (3 / 2 * y) at hhi
  have hu := (lt_div_iff₀ (by positivity : 0 < 3 / 2 * y)).mp hhi
  rw [Real.log_mul (by norm_num) hy0.ne'] at hu
  have hl := (div_lt_iff₀ hy0).mp hlo
  have hs : pref y ⊆ pref (3 / 2 * y) := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_right (Nat.floor_mono (by linarith : y ≤ 3 / 2 * y)) hp,h⟩
  rw [band, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  linarith only [hu, hl, hy0, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (pref (3/2*y)).card)]

theorem band_mem {y : ℝ} (hy : 0 ≤ y) {p : ℕ} (hp : p ∈ band y) :
    p.Prime ∧ p ≡ 1 [MOD 12] ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ 3/2*y := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  obtain ⟨hi,hp,hm⟩ := mem_filter.mp h
  refine ⟨hp,hm,(Nat.floor_lt hy).mp ?_,(Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hi).2⟩
  exact lt_of_not_ge fun he => h' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,he⟩,hp,hm⟩)

def bases (X : ℕ) := band (sqrt X / 4)
def centers (X : ℕ) := (Ioc X (2*X)).filter fun n => n ≡ 11 [MOD 12]
def count (X n : ℕ) : ℝ := ((bases X).filter fun q => (n-9-q^2).Prime).card

theorem base_mem {X q : ℕ} (hq : q ∈ bases X) :
    q.Prime ∧ q ≡ 1 [MOD 12] ∧ X ≤ 16*q^2 ∧ 4*q^2 ≤ X := by
  obtain ⟨hp,hm,hl,hu⟩ := band_mem (by positivity : 0 ≤ sqrt X / 4) hq
  refine ⟨hp,hm,?_,?_⟩
  · have h := pow_le_pow_left₀ (by positivity) hl.le 2
    exact_mod_cast (show (X:ℝ) ≤ 16*(q:ℝ)^2 by nlinarith [Real.sq_sqrt (Nat.cast_nonneg X)])
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg q) hu 2
    exact_mod_cast (show 4*(q:ℝ)^2 ≤ X by nlinarith [Real.sq_sqrt (Nat.cast_nonneg X)])

theorem mass {X : ℕ} (hX : 36 ≤ X) :
    ((bases X).card : ℝ) * (band X).card ≤ ∑ n ∈ centers X, count X n := by
  unfold count
  simp_rw [← Finset.sum_boole (R := ℝ)]
  rw [sum_comm]
  calc
    _ = ∑ _q ∈ bases X, ((band X).card : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun q hq => ?_
      rw [sum_boole]
      apply Nat.cast_le.mpr
      obtain ⟨_,hm,_,hu⟩ := base_mem hq
      apply card_le_card_of_injOn (fun p => p+9+q^2)
      · intro p hp
        obtain ⟨hp,he,hl,hr⟩ := band_mem (Nat.cast_nonneg X) hp
        have hl' : X < p := by exact_mod_cast hl
        have hr' : 2*p ≤ 3*X := by exact_mod_cast (show 2*(p:ℝ) ≤ 3*X by linarith)
        change p+9+q^2 ∈ _
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
        · exact (he.add_right 9).add (hm.pow 2)
        · rwa [show p+9+q^2-9-q^2 = p by omega]
      · intro a _ b _ hab
        exact Nat.add_right_cancel (Nat.add_right_cancel hab)

theorem mass_lower : ∀ᶠ X : ℕ in atTop,
    (X : ℝ) * sqrt X / 1600 ≤ ∑ n ∈ centers X, count X n * log X ^ 2 := by
  have tt := tendsto_natCast_atTop_atTop (R := ℝ)
  have ts := (Real.tendsto_sqrt_atTop.comp tt).atTop_div_const (by norm_num : (0:ℝ) < 4)
  filter_upwards [eventually_ge_atTop (36:ℕ), tt.eventually band_lower, ts.eventually band_lower]
    with X hX hp hq
  have hx : (36:ℝ) ≤ X := by exact_mod_cast hX
  have hs : sqrt X / 4 ≤ (X:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg X)]
  have hl := Real.log_le_log (by positivity) hs
  have hb : sqrt X / 4 / 20 ≤ ((bases X).card : ℝ) * log X :=
    hq.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  rw [← sum_mul]
  calc
    _ = sqrt X / 4 / 20 * (X / 20 : ℝ) := by ring
    _ ≤ ((bases X).card : ℝ) * log X * (((band X).card : ℝ) * log X) :=
      mul_le_mul hb hp (by positivity) (by positivity)
    _ = ((bases X).card : ℝ) * (band X).card * log X ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mass hX) (sq_nonneg _)

theorem many {X : ℕ} (hX : 0 < X) {K c : ℝ} (hK : 0 < K)
    (hc : 0 < c) (hc₁ : c ≤ 1 / 3200) (hc₂ : c ≤ 1 / (3200^2 * K))
    (h₁ : (X : ℝ) * sqrt X / 1600 ≤ ∑ n ∈ centers X, count X n * log X ^ 2)
    (h₂ : (∑ n ∈ centers X, count X n ^ 2) * log X ^ 4 ≤ K * (X:ℝ)^2) :
    c * X ≤ (((centers X).filter fun n => c * sqrt X ≤ count X n * log X ^ 2).card : ℝ) := by
  let f (n : ℕ) := count X n * log X ^ 2
  let P (n : ℕ) := c * sqrt X ≤ f n
  let T := (centers X).filter P
  let U := (centers X).filter fun n => ¬ P n
  have hU : (U.card : ℝ) ≤ X := by
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega))
  have hsmall : ∑ n ∈ U, f n ≤ (X:ℝ) * sqrt X / 3200 := calc
    _ ≤ ∑ _n ∈ U, c * sqrt X := sum_le_sum fun n hn => (lt_of_not_ge (mem_filter.mp hn).2).le
    _ = (U.card : ℝ) * (c * sqrt X) := by simp
    _ ≤ (X:ℝ) * (1 / 3200 * sqrt X) := by gcongr
    _ = _ := by ring
  have ht : (X:ℝ) * sqrt X / 3200 ≤ ∑ n ∈ T, f n := by
    have he : ∑ n ∈ T, f n + ∑ n ∈ U, f n = ∑ n ∈ centers X, f n :=
      sum_filter_add_sum_filter_not _ P f
    change _ ≤ ∑ n ∈ centers X, f n at h₁
    linarith
  have hs : (∑ n ∈ T, f n)^2 ≤ (T.card : ℝ) * ∑ n ∈ T, f n ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  have h₂' : ∑ n ∈ T, f n ^ 2 ≤ K * (X:ℝ)^2 := calc
    _ ≤ ∑ n ∈ centers X, f n ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = (∑ n ∈ centers X, count X n ^ 2) * log X ^ 4 := by
      rw [sum_mul]
      exact sum_congr rfl fun n _ => by unfold f; ring
    _ ≤ _ := h₂
  apply le_of_mul_le_mul_right _ (show 0 < K * (X:ℝ)^2 by positivity)
  calc
    _ ≤ 1 / (3200^2 * K) * X * (K * (X:ℝ)^2) := by gcongr
    _ = ((X:ℝ) * sqrt X / 3200)^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
      field_simp
    _ ≤ (∑ n ∈ T, f n)^2 := pow_le_pow_left₀ (by positivity) ht _
    _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg _))

open KcDev.SingularWheel MeasureTheory

def joint (X q r : ℕ) : ℝ := ((centers X).filter fun n =>
  (n-9-q^2).Prime ∧ (n-9-r^2).Prime).card

def weight (q r : ℕ) : ℝ := S ((2*(q:ℤ)^2 - 2*(r:ℤ)^2).natAbs) ^ 2

theorem moment (X : ℕ) : (∑ n ∈ centers X, count X n ^ 2) =
    ∑ q ∈ bases X, ∑ r ∈ bases X, joint X q r := by
  let f (n q : ℕ) : ℝ := if (n-9-q^2).Prime then 1 else 0
  have he (n : ℕ) : count X n ^ 2 = ∑ q ∈ bases X, ∑ r ∈ bases X, f n q * f n r := by
    rw [← sum_mul_sum,← sq]
    simp [f,count,sum_boole]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  unfold joint
  rw [← sum_boole (R := ℝ)]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : (n-9-q^2).Prime <;> simp [h,f]

theorem weight_eq {q r : ℕ} (h : r < q) : weight q r =
    (2 * C2 * CentralSelberg.singular (q^2-r^2))^2 := by
  have hh : r^2 < q^2 := Nat.pow_lt_pow_left h (by decide)
  have he : (2*(q:ℤ)^2 - 2*(r:ℤ)^2).natAbs = 2*(q^2-r^2) := by
    rw [← mul_sub, Int.natAbs_mul]
    have he' := Int.natAbs_natCast_sub_natCast_of_ge hh.le
    push_cast at he'
    rw [he']; rfl
  rw [weight,he,S_eq_two_C2_singular]
  have hf : (2*(q^2-r^2)).primeFactors.filter (fun p => 2 < p) =
      (q^2-r^2).primeFactors.filter (fun p => 2 < p) := by
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors]
    ext p
    simp only [mem_filter,mem_union,mem_singleton]
    exact ⟨fun ⟨h,hp⟩ => ⟨h.resolve_left (by omega),hp⟩,fun ⟨h,hp⟩ => ⟨Or.inr h,hp⟩⟩
  unfold CentralSelberg.singular
  rw [hf]

theorem pairs : ∀ᶠ X : ℕ in atTop, ∀ q ∈ bases X, ∀ r ∈ bases X, r < q →
    joint X q r * log X ^ 2 ≤ (8228 / (2*C2)^2) * X * weight q r := by
  obtain ⟨L,_,hs⟩ := KcDev.IntervalSieve.shifted_prime_pairs_2d
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (36:ℕ)] with X hL hX
  intro q hq r hr h
  have hh : r^2 < q^2 := Nat.pow_lt_pow_left h (by decide)
  obtain ⟨_,hm,_,hu⟩ := base_mem hq
  have hd : 2 ∣ q^2-r^2 := (Nat.modEq_iff_dvd' hh.le).mp
    ((((base_mem hr).2.1.pow 2).trans (hm.pow 2).symm).of_dvd (by decide))
  have hs' := hs 0 (2*X) (q^2-r^2) (by omega) (by omega) hd
  have hj : joint X q r ≤ 4114 * ((2*X:ℕ):ℝ) * CentralSelberg.singular (q^2-r^2) /
      log ((2*X:ℕ):ℝ)^2 := by
    refine le_trans ?_ hs'
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun n => n-9-q^2)
    · intro n hn
      obtain ⟨hc,hp,ht⟩ := mem_filter.mp hn
      obtain ⟨hl,hh'⟩ := mem_Ioc.mp (mem_filter.mp hc).1
      change n-9-q^2 ∈ _
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hp,?_⟩
      rwa [show n-9-q^2+(q^2-r^2) = n-9-r^2 by omega]
    · intro n hn m hm' he
      have hn' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hm'' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm').1).1).1
      change n-9-q^2 = m-9-q^2 at he
      omega
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hxx : (X:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast (show X ≤ 2*X by omega)
  have ht := CentralSelberg.singular_one_le (q^2-r^2)
  have hc := C2_pos
  rw [weight_eq h]
  calc
    _ ≤ joint X q r * log ((2*X:ℕ):ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by unfold joint; positivity)
      exact pow_le_pow_left₀ (log_pos hx).le (log_le_log (by positivity) hxx) _
    _ ≤ _ := by
      have h' := (le_div_iff₀ (pow_pos (log_pos (hx.trans_le hxx)) 2)).mp hj
      refine h'.trans ?_
      push_cast
      field_simp
      nlinarith

theorem pair_row : ∀ᶠ X : ℕ in atTop, ∀ q ∈ bases X,
    (∑ r ∈ bases X, joint X q r) * log X ^ 2 ≤
      X * log X ^ 2 + (8228 / (2*C2)^2) * X * ∑ r ∈ bases X, weight q r := by
  filter_upwards [pairs] with X hs
  intro q hq
  have heq : (X:ℝ) * log X ^ 2 = ∑ r ∈ bases X, if q = r then (X:ℝ) * log X ^ 2 else 0 := by simp [hq]
  rw [sum_mul,mul_sum,heq,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  by_cases he : q = r
  · subst r
    rw [ite_eq_left rfl]
    have h : joint X q q ≤ X := by
      apply Nat.cast_le.mpr
      exact (card_filter_le _ _).trans ((card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega))
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by unfold weight; positivity)
  rw [ite_eq_right he,zero_add]
  rcases lt_or_gt_of_ne he with h|h
  · have hj : joint X q r = joint X r q := by
      unfold joint
      congr 2
      exact filter_congr fun _ _ => and_comm
    have hw : weight q r = weight r q := by unfold weight; rw [← Int.natAbs_neg,neg_sub]
    rw [hj,hw]
    exact hs r hr q hq h
  exact hs q hq r hr h

theorem integral_upper {Y : ℝ} (hY : 2 ≤ Y) :
    (∫ z in Y..(2 * Y), (1 / log z)) ≤ Y / log Y := by
  have hy : 1 < Y := by linarith
  have he : Y ≤ 2*Y := by linarith
  have hg : IntervalIntegrable (fun z : ℝ => 1 / log z) volume Y (2 * Y) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le he]
    intro z hz
    have hz1 := hy.trans_le hz.1
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos hz1).ne').continuousWithinAt
  have hc : IntervalIntegrable (fun _ : ℝ => 1 / log Y) volume Y (2 * Y) :=
    continuous_const.intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on he hg hc (fun z hz =>
    div_le_div_of_nonneg_left zero_le_one (log_pos hy) (log_le_log (by linarith) hz.1))
  rw [intervalIntegral.integral_const, show 2 * Y - Y = Y by ring] at hi
  simpa [smul_eq_mul,div_eq_mul_inv] using hi

set_option maxHeartbeats 800000 in
theorem estimates : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ X : ℕ in atTop,
    ((bases X).card : ℝ) * log X ≤ A * sqrt X ∧
    ∀ q ∈ bases X, (∑ r ∈ bases X, weight q r) * log X ≤ B * sqrt X := by
  obtain ⟨A,hA,hcnt⟩ := SingSquareAP.unconditional_count
  obtain ⟨B,M₀,hB,_,havg⟩ := Conjectures.Goldbach.KcDeviationSingularSeriesSquareAverage 2 (by decide)
  refine ⟨A,B,hA,hB,?_⟩
  have tt := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [tt.eventually_ge_atTop (8*M₀),
    (Real.tendsto_sqrt_atTop.comp tt).eventually_ge_atTop 16] with X hM hx
  change 16 ≤ sqrt X at hx
  let Y := sqrt X / 4
  have hy : 4 ≤ Y := by unfold Y; linarith
  have hy2 : 2 ≤ Y := by linarith
  have hy0 : 0 < Y := by linarith
  have hl : 0 < log Y := log_pos (by linarith)
  have hs : sqrt X = 4*Y := by unfold Y; ring
  have hlog : log X ≤ 4 * log Y := by
    have h := Real.log_sqrt (Nat.cast_nonneg X)
    rw [hs,log_mul (by norm_num) hy0.ne'] at h
    linarith [log_le_log (by norm_num : (0:ℝ) < 4) hy]
  have sub : bases X ⊆ SingSquareAP.primes Y := by
    intro q hq
    obtain ⟨hp,_,h₁,h₂⟩ := band_mem hy0.le hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.floor_lt hy0.le).mpr h₁,
      Nat.le_floor (by linarith : (q:ℝ) ≤ 2*Y)⟩,hp⟩
  have scale {u C : ℝ} (hu : 0 ≤ u) (hb : u ≤ C * (Y / log Y)) : u * log X ≤ C * sqrt X := by
    calc
      _ ≤ C * (Y / log Y) * (4 * log Y) := mul_le_mul hb hlog (Real.log_natCast_nonneg _) (hu.trans hb)
      _ = _ := by rw [hs]; field_simp
  constructor
  · exact scale (Nat.cast_nonneg (bases X).card) ((Nat.cast_le.mpr (card_le_card sub)).trans (SingSquareAP.card_primes_le hcnt hy2))
  intro q hq
  obtain ⟨_,_,hq₁,hq₂⟩ := band_mem hy0.le hq
  let M := 2*q^2
  have hm : (M:ℝ) = 2*(q:ℝ)^2 := by unfold M; push_cast; rfl
  have hmq : M₀ ≤ (M:ℝ) := by
    have h : (X:ℝ) ≤ 16*(q:ℝ)^2 := by exact_mod_cast (base_mem hq).2.2.1
    rw [hm]; linarith
  have hmq' : Y ≤ 3*(M:ℝ) := by rw [hm]; nlinarith
  have hlo : (M:ℝ) ^ (1 / (4 * (↑(2:ℕ):ℝ))) ≤ Y := by
    have hh : (M:ℝ) ≤ Y^8 := by
      rw [hm]
      have h4 : 16 ≤ Y^2 := by nlinarith
      have h8 : Y^4 ≤ Y^8 := pow_le_pow_right₀ (by linarith : 1 ≤ Y) (by decide)
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg q) hq₂ 2, mul_le_mul_of_nonneg_right h4 (sq_nonneg Y)]
    refine (Real.rpow_le_rpow (Nat.cast_nonneg M) hh (by positivity : 0 ≤ 1 / (4 * (↑(2:ℕ):ℝ)))).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hy0.le]
    norm_num
  have ha := havg M ⟨q^2,by unfold M; omega⟩ hmq Y hlo hmq' (-1) (Or.inr rfl)
  have he (r : ℕ) : (M:ℤ) + 2 * (-1) * (r:ℤ)^2 = 2*(q:ℤ)^2 - 2*(r:ℤ)^2 := by
    unfold M; push_cast; ring
  change (∑ r ∈ SingSquareAP.primes Y, S ((M:ℤ) + 2 * (-1) * (r:ℤ)^2).natAbs ^ 2) ≤ _ at ha
  simp_rw [he] at ha
  refine scale (u := ∑ r ∈ bases X, weight q r) (C := B) (sum_nonneg fun _ _ => sq_nonneg _) ?_
  refine (sum_le_sum_of_subset_of_nonneg (f := weight q) sub (fun _ _ _ => sq_nonneg _)).trans ?_
  exact ha.trans (mul_le_mul_of_nonneg_left (integral_upper hy2) hB.le)

theorem log_small : ∀ᶠ X : ℕ in atTop, log X ^ 3 ≤ sqrt X := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ) < 1 / 2 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with X hx
  change ‖log X ^ (3:ℝ)‖ ≤ 1 * ‖(X:ℝ) ^ (1 / 2 : ℝ)‖ at hx
  rw [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),one_mul,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hx
  exact (le_abs_self _).trans hx

theorem second : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ centers X, count X n ^ 2) * log X ^ 4 ≤ K * (X:ℝ)^2 := by
  obtain ⟨A,B,hA,hB,hest⟩ := estimates
  let D := 8228 / (2*C2)^2
  have hc := C2_pos
  have hd : 0 < D := by unfold D; positivity
  refine ⟨A*(1+D*B),by positivity,?_⟩
  filter_upwards [hest,pair_row,log_small] with X he hrow hsmall
  have hl := Real.log_natCast_nonneg X
  have h (q : ℕ) (hq : q ∈ bases X) :
      (∑ r ∈ bases X, joint X q r) * log X ^ 3 ≤ (1+D*B)*X*sqrt X := by
    calc
      _ = ((∑ r ∈ bases X, joint X q r) * log X ^ 2) * log X := by ring
      _ ≤ ((X:ℝ) * log X ^ 2 + D * X * ∑ r ∈ bases X, weight q r) * log X :=
        mul_le_mul_of_nonneg_right (hrow q hq) hl
      _ = (X:ℝ) * log X ^ 3 + D * X * ((∑ r ∈ bases X, weight q r) * log X) := by ring
      _ ≤ (X:ℝ) * sqrt X + D * X * (B * sqrt X) := add_le_add
        (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg X))
        (mul_le_mul_of_nonneg_left (he.2 q hq) (by positivity))
      _ = _ := by ring
  rw [moment,show log X ^ 4 = log X ^ 3 * log X by ring,← mul_assoc,sum_mul]
  calc
    _ ≤ (∑ _q ∈ bases X, (1+D*B)*X*sqrt X) * log X := mul_le_mul_of_nonneg_right (sum_le_sum h) hl
    _ = ((bases X).card * log X) * ((1+D*B)*X*sqrt X) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ A * sqrt X * ((1+D*B)*X*sqrt X) := mul_le_mul_of_nonneg_right he.1 (by positivity)
    _ = A * (1+D*B) * (X:ℝ)^2 := by
      calc
        _ = A * (1+D*B) * X * sqrt X ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg X)]; ring

end
end ModTwelveCenters

open ModTwelveCenters Finset Filter Real

theorem Conjectures.Goldbach.ModTwelvePrimeSquareRichCenters : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let W := fun n : ℕ => ((Finset.Icc 2 X).filter fun q =>
        Nat.Prime q ∧ X ≤ 16*q^2 ∧ 4*q^2 ≤ X ∧ Nat.Prime (n-9-q^2)).card
      c * (X : ℝ) ≤ (((Finset.Ioc X (2*X)).filter fun n =>
        Nat.mod n 12 = 11 ∧ c * Real.sqrt X ≤ (W n : ℝ)*Real.log X ^ 2).card : ℝ)) := by
  classical
  obtain ⟨K,hK,hest⟩ := ModTwelveCenters.second
  let c : ℝ := min (1/3200) (1/(3200^2*K))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,eventually_atTop.mp ?_⟩
  filter_upwards [ModTwelveCenters.mass_lower,hest,eventually_gt_atTop (0:ℕ)] with X h₁ h₂ hX
  intro W
  refine (ModTwelveCenters.many hX hK hc (min_le_left _ _) (min_le_right _ _) h₁ h₂).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hs⟩ := mem_filter.mp hn
  obtain ⟨hn,hm⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,hm,hs.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hq,hp⟩ := mem_filter.mp hq
  obtain ⟨hprime,_,hl,hu⟩ := ModTwelveCenters.base_mem hq
  have hh : q ≤ q^2 := by nlinarith [hprime.two_le]
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,by omega⟩,hprime,hl,hu,hp⟩
