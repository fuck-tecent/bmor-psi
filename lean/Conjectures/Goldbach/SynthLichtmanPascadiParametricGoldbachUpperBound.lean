import Mathlib
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

open scoped Topology

namespace ParametricGoldbach

noncomputable section

open Finset Dyadic2k.RI

def siftingPrimes (N z : ℕ) : Finset ℕ :=
  (Ico 3 z).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 2 * N)

def primeBase (N : ℕ) : Finset ℕ :=
  (Icc 2 (2 * N)).filter Nat.Prime

theorem primeBase_card (N : ℕ) : (primeBase N).card = Nat.primeCounting (2 * N) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [primeBase, mem_filter, mem_Icc, mem_range]
  exact ⟨fun ⟨hp, hprime⟩ => ⟨by omega, hprime⟩,
    fun ⟨hp, hprime⟩ => ⟨⟨hprime.two_le, by omega⟩, hprime⟩⟩

def primeDivisibility (N d : ℕ) : Finset ℕ :=
  (Icc 2 (2 * N)).filter (fun p => Nat.Prime p ∧ d ∣ 2 * N - p)

def goldbachPairs (N : ℕ) : Finset ℕ :=
  (Icc 2 (2 * N)).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * N - p))

theorem sifting_mem {N z p : ℕ} (hp : p ∈ siftingPrimes N z) :
    3 ≤ p ∧ p < z ∧ p.Prime ∧ ¬ p ∣ 2 * N := by
  obtain ⟨hi, hpr, hndvd⟩ := mem_filter.mp hp
  exact ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2, hpr, hndvd⟩

theorem weight_support (N D z : ℕ) {d : ℕ}
    (hd : rosserArithmeticWeight (siftingPrimes N z) D true d ≠ 0) :
    1 ≤ d ∧ d < D ∧ Odd d ∧ Nat.Coprime d (2 * N) := by
  have hP (p : ℕ) (hp : p ∈ siftingPrimes N z) : p.Prime ∧ Odd p := by
    obtain ⟨hp3, _, hprime, _⟩ := sifting_mem hp
    exact ⟨hprime, Nat.odd_iff.mpr (hprime.eq_two_or_odd.resolve_left (by omega))⟩
  obtain ⟨hdvd, ho, hlt, hsub⟩ :=
    rosserArithmeticWeight_support (siftingPrimes N z) D true hP hd
  have hpos := Nat.pos_of_mem_divisors hdvd
  refine ⟨hpos, hlt, ho, Nat.coprime_of_dvd ?_⟩
  intro p hprime hpdvd
  exact (sifting_mem (hsub (Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, by omega⟩))).2.2.2

private theorem pointwise (N D z : ℕ) (hD : 1 < D) (hzD : z ≤ D)
    (n : ℕ) (hn : n ≠ 0) :
    sieveSetIndicator (siftingPrimes N z) n ≤
      divisorSum (rosserArithmeticWeight (siftingPrimes N z) D true) n :=
  (rosser_divisor_sum_sandwich (siftingPrimes N z) D hn
    (fun _ hp => (sifting_mem hp).2.2.1)
    (fun _ hp => (sifting_mem hp).2.1.trans_le hzD) hD).2

theorem weight_divisor_majorant (N D z : ℕ) (hD : 1 < D) (hzD : z ≤ D)
    (n : ℕ) (hn : 1 ≤ n) :
    (if n = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ n.divisors, rosserArithmeticWeight (siftingPrimes N z) D true d := by
  refine le_trans ?_ (pointwise N D z hD hzD n (by omega))
  by_cases hn1 : n = 1
  · have hs : ∀ p ∈ siftingPrimes N z, ¬ p ∣ n := by
      intro p hp
      simpa [hn1] using (sifting_mem hp).2.2.1.not_dvd_one
    rw [ite_eq_left hn1, sieveSetIndicator, ite_eq_left hs]
  · simp only [sieveSetIndicator, ite_eq_right hn1]
    split <;> norm_num

theorem finite_bound (N D z : ℕ) (hN : 16 ≤ N) (hD : 1 < D) (hzD : z ≤ D)
    (hDX : D ≤ 2 * N) {E : ℝ}
    (hRem : |∑ d ∈ Icc 1 (2 * N),
      if Nat.Coprime d (2 * N) then
        rosserArithmeticWeight (siftingPrimes N z) D true d *
          (((primeDivisibility N d).card : ℝ) - ((primeBase N).card : ℝ) / (d.totient : ℝ))
      else 0| ≤ E) :
    ((goldbachPairs N).card : ℝ) ≤ (z : ℝ) +
      ((primeBase N).card : ℝ) * oddTotientMass D (rosserArithmeticWeight (siftingPrimes N z) D true) + E := by
  classical
  let Q := primeBase N
  let w := rosserArithmeticWeight (siftingPrimes N z) D true
  let M := Icc 1 (2 * N)
  let S := Q.filter fun p => Nat.Prime (2 * N - p) ∧ 2 * N - p ≤ z
  have hp_bounds {p : ℕ} (hp : p ∈ Q) : 2 ≤ p ∧ p < 2 * N := by
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    obtain ⟨hplo, hphi⟩ := mem_Icc.mp hI
    refine ⟨hplo, lt_of_le_of_ne hphi ?_⟩
    intro he
    have hp2 : 2 ∣ p := ⟨N, he⟩
    rcases (Nat.dvd_prime hprime).mp hp2 with h | h <;> omega
  have hsmall : (S.card : ℝ) ≤ z := by
    have hi : Set.InjOn (fun p : ℕ => 2 * N - p) S := by
      intro p hp q hq he
      have hpb := hp_bounds (mem_filter.mp (show p ∈ S from hp)).1
      have hqb := hp_bounds (mem_filter.mp (show q ∈ S from hq)).1
      dsimp at he
      omega
    have hsub : S.image (fun p => 2 * N - p) ⊆ Icc 1 z := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨hpQ, hprime, hpz⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hprime.pos, hpz⟩
    have hh := card_le_card hsub
    rw [card_image_of_injOn hi, Nat.card_Icc] at hh
    exact_mod_cast (show S.card ≤ z by omega)
  have hcount : ((goldbachPairs N).card : ℝ) ≤
      (S.card : ℝ) + ∑ p ∈ Q, divisorSum w (2 * N - p) := by
    have hpair : goldbachPairs N = Q.filter (fun p => Nat.Prime (2 * N - p)) := by
      simp [goldbachPairs, Q, primeBase, filter_filter]
    rw [hpair, ← sum_boole, show (S.card : ℝ) =
      ∑ p ∈ Q, if Nat.Prime (2 * N - p) ∧ 2 * N - p ≤ z then (1 : ℝ) else 0 from by
        rw [sum_boole], ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpb := hp_bounds hp
    have hpoint := pointwise N D z hD hzD (2 * N - p) (by omega)
    have hnonneg : 0 ≤ divisorSum w (2 * N - p) := by
      refine le_trans ?_ hpoint
      unfold sieveSetIndicator
      split <;> norm_num
    by_cases hprime : Nat.Prime (2 * N - p)
    · by_cases hpz : 2 * N - p ≤ z
      · simpa [hprime, hpz] using le_add_of_nonneg_right (a := (1 : ℝ)) hnonneg
      · have hrough : ∀ q ∈ siftingPrimes N z, ¬q ∣ 2 * N - p := by
          intro q hq hdiv
          have hqs := sifting_mem hq
          rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega
        have hone : 1 ≤ divisorSum w (2 * N - p) := by
          rw [sieveSetIndicator, ite_eq_left hrough] at hpoint
          exact hpoint
        simpa [hprime, hpz] using hone
    · simpa [hprime] using hnonneg
  have hswap : (∑ p ∈ Q, divisorSum w (2 * N - p)) =
      ∑ d ∈ M, w d * ((primeDivisibility N d).card : ℝ) := by
    have each (p : ℕ) (hp : p ∈ Q) : divisorSum w (2 * N - p) =
        ∑ d ∈ M, if d ∣ 2 * N - p then w d else 0 := by
      have hpb := hp_bounds hp
      unfold divisorSum
      rw [← sum_filter]
      symm
      apply sum_subset
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
      · intro d hd hnot
        by_contra! hnz
        obtain ⟨hd1, hdD, _, _⟩ := weight_support N D z hnz
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdD.le.trans hDX⟩,
          (Nat.mem_divisors.mp hd).1⟩)
    rw [sum_congr rfl each, sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter]
    simp [Q, primeBase, primeDivisibility, filter_filter, mul_comm]
  have hmain : (Q.card : ℝ) * oddTotientMass D w =
      ∑ d ∈ M, (Q.card : ℝ) * (w d / d.totient) := by
    unfold oddTotientMass
    rw [mul_sum]
    apply sum_subset
    · intro d hd
      obtain ⟨hd1, hdD⟩ := mem_Icc.mp (mem_filter.mp hd).1
      exact mem_Icc.mpr ⟨hd1, hdD.trans hDX⟩
    · intro d _ hnot
      have hw : w d = 0 := by
        by_contra! hnz
        obtain ⟨hd1, hdD, ho, _⟩ := weight_support N D z hnz
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdD.le⟩, ho⟩)
      simp [hw]
  have hsplit : (∑ d ∈ M, w d * ((primeDivisibility N d).card : ℝ)) =
      (Q.card : ℝ) * oddTotientMass D w +
      ∑ d ∈ M, if Nat.Coprime d (2 * N) then
        w d * (((primeDivisibility N d).card : ℝ) - (Q.card : ℝ) / (d.totient : ℝ)) else 0 := by
    rw [hmain, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases hcop : Nat.Coprime d (2 * N)
    · rw [ite_eq_left hcop]
      ring
    · have hw : w d = 0 := by
        by_contra! hnz
        exact hcop (weight_support N D z hnz).2.2.2
      simp [hcop, hw]
  have hE := le_of_abs_le hRem
  rw [hswap, hsplit] at hcount
  exact le_trans hcount (by linarith only [hsmall, hE])

end

end ParametricGoldbach

namespace ParametricGoldbachScale

open Filter
open scoped Topology

def x (N : ℕ) : ℝ := ((2 * N : ℕ) : ℝ)

noncomputable def level (θ : ℝ) (N : ℕ) : ℕ := ⌊x N ^ θ⌋₊

noncomputable def radius (θ : ℝ) (N : ℕ) : ℕ := ⌈(level θ N : ℝ) ^ (1 / 2 : ℝ)⌉₊

noncomputable def cutoff (N : ℕ) : ℕ := max 3 ⌊Real.log (x N)⌋₊

theorem x_tendsto : Tendsto x atTop atTop := by
  convert (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by norm_num : 0 < (2 : ℝ)) using 1
  funext N
  simp [x, Nat.cast_mul]

theorem log_x_tendsto : Tendsto (fun N => Real.log (x N)) atTop atTop :=
  Real.tendsto_log_atTop.comp x_tendsto

theorem level_tendsto {θ : ℝ} (hθ : 0 < θ) : Tendsto (level θ) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [((tendsto_rpow_atTop hθ).comp x_tendsto).eventually_ge_atTop
    (K : ℝ)] with N hN
  exact Nat.le_floor hN

private theorem radius_floor_bounds {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ N in atTop,
    x N ^ (θ / 2) / 4 ≤ ((radius θ N - 1 : ℕ) : ℝ) ∧
    ((radius θ N - 1 : ℕ) : ℝ) ≤ x N ^ (θ / 2) := by
  filter_upwards [((tendsto_rpow_atTop (by linarith : 0 < θ / 2)).comp
    x_tendsto).eventually_ge_atTop (4 : ℝ)] with N hu
  let U := x N ^ (θ / 2)
  let V := Real.sqrt (level θ N : ℝ)
  change 4 ≤ U at hu
  have hx : 0 ≤ x N := Nat.cast_nonneg _
  have hsq : U ^ 2 = x N ^ θ := by
    dsimp only [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hvl : U / 2 ≤ V := by
    apply (Real.le_sqrt (by linarith) (Nat.cast_nonneg _)).2
    have h := Nat.lt_floor_add_one (x N ^ θ)
    change x N ^ θ < (level θ N : ℝ) + 1 at h
    rw [← hsq] at h
    nlinarith [sq_nonneg (U - 4)]
  have hvu : V ≤ U := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ U)).2
    rw [hsq]
    exact Nat.floor_le (Real.rpow_nonneg hx _)
  have hz : radius θ N = ⌈V⌉₊ := by simp only [radius, V, Real.sqrt_eq_rpow]
  have hZ : 1 ≤ radius θ N := by
    rw [hz]
    exact Nat.lt_ceil.mpr (by linarith : (0 : ℝ) < V)
  rw [Nat.cast_sub hZ, Nat.cast_one, hz]
  have hlow := Nat.le_ceil V
  have hhigh := Nat.ceil_lt_add_one (Real.sqrt_nonneg (level θ N : ℝ))
  exact ⟨by linarith, by linarith⟩

theorem radius_sub_one_tendsto {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N => radius θ N - 1) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [radius_floor_bounds hθ, ((tendsto_rpow_atTop
    (by linarith : 0 < θ / 2)).comp x_tendsto).eventually_ge_atTop (4 * (K : ℝ))]
    with N hN hlarge
  exact_mod_cast (show (K : ℝ) ≤ ((radius θ N - 1 : ℕ) : ℝ) by
    change 4 * (K : ℝ) ≤ x N ^ (θ / 2) at hlarge
    linarith [hN.1])

theorem scales_eventually {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∀ᶠ N in atTop, 1 < level θ N ∧ radius θ N ≤ level θ N ∧
      level θ N ≤ 2 * N ∧ 3 ≤ cutoff N ∧ cutoff N ≤ radius θ N - 1 := by
  have hhalf : 0 < θ / 2 := by linarith
  have hlog := ((isLittleO_log_rpow_atTop hhalf).comp_tendsto x_tendsto).bound
    (by norm_num : 0 < (1 / 4 : ℝ))
  filter_upwards [(level_tendsto hθ).eventually_ge_atTop 2,
    x_tendsto.eventually_gt_atTop (1 : ℝ), (radius_sub_one_tendsto hθ).eventually_ge_atTop 3,
    radius_floor_bounds hθ, hlog] with N hD hx hZ hb hl
  have hzD : radius θ N ≤ level θ N := by
    apply Nat.ceil_le.mpr
    rw [← Real.sqrt_eq_rpow]
    have hcast : (1 : ℝ) ≤ (level θ N : ℝ) := by exact_mod_cast (show 1 ≤ level θ N by omega)
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg ((level θ N : ℝ) - 1)]
  have hDX : level θ N ≤ 2 * N := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hx.le hθ₁.le).trans_eq (Real.rpow_one _)
  change ‖Real.log (x N)‖ ≤ 1 / 4 * ‖x N ^ (θ / 2)‖ at hl
  rw [Real.norm_of_nonneg (Real.log_nonneg hx.le),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.le) _)] at hl
  refine ⟨by omega, hzD, hDX, le_max_left _ _, max_le hZ (Nat.floor_le_of_le ?_)⟩
  linarith [hb.1]

theorem log_radius_tendsto {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N => Real.log ((radius θ N - 1 : ℕ) : ℝ) / Real.log (x N))
      atTop (𝓝 (θ / 2)) := by
  have hl : Tendsto (fun N => Real.log (4 : ℝ) / Real.log (x N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_x_tendsto
  have hlim : Tendsto (fun N => θ / 2 - Real.log 4 / Real.log (x N)) atTop (𝓝 (θ / 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := θ / 2)).sub hl
  have hbounds : ∀ᶠ N in atTop,
      θ / 2 - Real.log 4 / Real.log (x N) ≤
        Real.log ((radius θ N - 1 : ℕ) : ℝ) / Real.log (x N) ∧
      Real.log ((radius θ N - 1 : ℕ) : ℝ) / Real.log (x N) ≤ θ / 2 := by
    filter_upwards [radius_floor_bounds hθ, x_tendsto.eventually_gt_atTop (1 : ℝ)]
      with N hB hx
    have hxpos := zero_lt_one.trans hx
    have hU := Real.rpow_pos_of_pos hxpos (θ / 2)
    have hl := Real.log_pos hx
    have hlo := Real.log_le_log (div_pos hU (by norm_num)) hB.1
    have hhi := Real.log_le_log ((div_pos hU (by norm_num)).trans_le hB.1) hB.2
    rw [Real.log_div hU.ne' (by norm_num), Real.log_rpow hxpos] at hlo
    rw [Real.log_rpow hxpos] at hhi
    constructor
    · apply (le_div_iff₀ hl).2
      rwa [sub_mul, div_mul_cancel₀ _ hl.ne']
    · exact (div_le_iff₀ hl).2 hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

theorem radius_error_tendsto {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    Tendsto (fun N => (radius θ N : ℝ) * Real.log (x N) ^ 2 / x N) atTop (𝓝 0) := by
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hhalf).tendsto_div_nhds_zero.comp
    x_tendsto
  have hup : Tendsto (fun N => 2 * (Real.log (x N) ^ 2 / x N ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply, Real.rpow_two] using hsmall.const_mul 2
  have hbounds : ∀ᶠ N in atTop, 0 ≤ (radius θ N : ℝ) * Real.log (x N) ^ 2 / x N ∧
      (radius θ N : ℝ) * Real.log (x N) ^ 2 / x N ≤
        2 * (Real.log (x N) ^ 2 / x N ^ (1 / 2 : ℝ)) := by
    filter_upwards [scales_eventually hθ hθ₁, x_tendsto.eventually_gt_atTop (1 : ℝ)]
      with N hN hx
    have hxpos := zero_lt_one.trans hx
    have hV : 0 < Real.sqrt (x N) := Real.sqrt_pos.2 hxpos
    have hs : Real.sqrt (x N) ^ 2 = x N := Real.sq_sqrt hxpos.le
    have hR := Nat.ceil_lt_add_one (Real.sqrt_nonneg (level θ N : ℝ))
    rw [Real.sqrt_eq_rpow] at hR
    change (radius θ N : ℝ) < (level θ N : ℝ) ^ (1 / 2 : ℝ) + 1 at hR
    have hL : (level θ N : ℝ) ≤ x N := by
      change (level θ N : ℝ) ≤ ((2 * N : ℕ) : ℝ)
      exact_mod_cast hN.2.2.1
    have hL' := Real.sqrt_le_sqrt hL
    rw [← Real.sqrt_eq_rpow] at hR
    have h1 : 1 ≤ Real.sqrt (x N) := (Real.le_sqrt (by norm_num) hxpos.le).2 (by nlinarith)
    have hupper : (radius θ N : ℝ) ≤ 2 * Real.sqrt (x N) := by linarith
    refine ⟨by positivity, ?_⟩
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ 2 * Real.sqrt (x N) * Real.log (x N) ^ 2 / x N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hupper (sq_nonneg _)) hxpos.le
      _ = 2 * Real.sqrt (x N) * Real.log (x N) ^ 2 / Real.sqrt (x N) ^ 2 := by rw [hs]
      _ = _ := by field_simp [hV.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

theorem prime_ratio_tendsto : Tendsto (fun N =>
    ((((Finset.Icc 2 (2 * N)).filter Nat.Prime).card : ℝ) / (x N / Real.log (x N))))
      atTop (𝓝 1) := by
  have hden : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact (div_pos (zero_lt_one.trans hy) (Real.log_pos hy)).ne'
  have h := ((Asymptotics.isEquivalent_iff_tendsto_one hden).mp
    Nat.isEquivalent_primeCounting).comp x_tendsto
  refine h.congr fun N => ?_
  change (Nat.primeCounting ⌊x N⌋₊ : ℝ) / (x N / Real.log (x N)) = _
  rw [show ⌊x N⌋₊ = 2 * N from Nat.floor_natCast _, ← Nat.primesLE_eq_filter_Icc_two,
    Nat.primesLE_card_eq_primeCounting]

end ParametricGoldbachScale

namespace ParametricGoldbachSingular

open Filter Finset
open scoped BigOperators Topology

noncomputable def twinFactor (p : ℕ) : ℝ := 1 - 1 / (((p : ℝ) - 1) ^ 2)

noncomputable def divisorFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def truncatedSingular (x P : ℕ) : ℝ :=
  2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p) *
    (∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x), divisorFactor p)

noncomputable def mertensProduct (Z : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 Z).filter Nat.Prime, (1 - 1 / (p : ℝ))

noncomputable def sieveProduct (x Z : ℕ) : ℝ :=
  ∏ p ∈ (Icc 3 Z).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ x),
    (1 - 1 / ((p : ℝ) - 1))

private theorem twinFactor_pos {p : ℕ} (hp : 3 ≤ p) : 0 < twinFactor p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold twinFactor
  have hbase : 0 < (p : ℝ) - 1 := by linarith
  have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith only [h, sq_nonneg ((p : ℝ) - 2)]
  exact sub_pos.mpr ((div_lt_one (pow_pos hbase 2)).mpr hsq)

private theorem twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  exact sub_le_self _ (by positivity)

private theorem one_le_divisorFactor {p : ℕ} (hp : 3 ≤ p) : 1 ≤ divisorFactor p := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold divisorFactor
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem twinFactor_telescopes (P : ℕ) (hP : 2 ≤ P) :
    (∏ p ∈ Icc 3 P, twinFactor p) = (P : ℝ) / (2 * ((P : ℝ) - 1)) := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [show Icc 3 2 = ∅ by decide]
  | succ P hP ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have h : (2 : ℝ) ≤ P := by exact_mod_cast hP
    have h0 : (P : ℝ) ≠ 0 := by linarith
    have h1 : (P : ℝ) - 1 ≠ 0 := by linarith
    simp only [twinFactor, Nat.cast_succ, add_sub_cancel_right]
    field_simp
    ring

theorem one_le_truncatedSingular (x P : ℕ) : 1 ≤ truncatedSingular x P := by
  have ht : (1 / 2 : ℝ) ≤ ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p := by
    by_cases hP : 2 ≤ P
    · have h : (2 : ℝ) ≤ P := by exact_mod_cast hP
      calc
        (1 / 2 : ℝ) ≤ (P : ℝ) / (2 * ((P : ℝ) - 1)) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        _ = ∏ p ∈ Icc 3 P, twinFactor p := (twinFactor_telescopes P hP).symm
        _ ≤ ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p := by
          exact prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
            (fun p hp => (twinFactor_pos (mem_Icc.mp hp).1).le)
            (fun p _ _ => twinFactor_le_one p)
    · have he : Icc 3 P = ∅ := Icc_eq_empty_of_lt (by omega)
      norm_num [he]
  have hd : (1 : ℝ) ≤ ∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x),
      divisorFactor p := one_le_prod₀ (fun p hp => one_le_divisorFactor (mem_Icc.mp (mem_filter.mp hp).1).1)
  unfold truncatedSingular
  exact (show (1 : ℝ) ≤ 2 * (∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p) by linarith).trans
    (le_mul_of_one_le_right (by linarith) hd)

private theorem localEulerFactor (x p : ℕ) (hp : 3 ≤ p) :
    (if p ∣ x then (1 : ℝ) else 1 - 1 / ((p : ℝ) - 1)) =
      twinFactor p * (1 - 1 / (p : ℝ)) * (if p ∣ x then divisorFactor p else 1) := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  by_cases hd : p ∣ x
  · simp only [ite_eq_left hd, twinFactor, divisorFactor]
    field_simp
    ring
  · simp only [ite_eq_right hd, twinFactor, mul_one]
    field_simp
    ring

theorem sieveProduct_eq (x Z : ℕ) (hZ : 2 ≤ Z) :
    sieveProduct x Z = truncatedSingular x Z * mertensProduct Z := by
  classical
  let S := (Icc 3 Z).filter Nat.Prime
  have hs : (Icc 2 Z).filter Nat.Prime = insert 2 S := by
    ext p
    simp only [S, mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨hp₂, hpZ⟩, hp⟩
      rcases eq_or_lt_of_le hp₂ with he | hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨⟨by omega, hpZ⟩, hp⟩
    · rintro (rfl | ⟨⟨hp3, hpZ⟩, hp⟩)
      · exact ⟨⟨le_rfl, hZ⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpZ⟩, hp⟩
  have hnot : 2 ∉ S := by simp [S]
  have ha : (Icc 3 Z).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ x) =
      S.filter (fun p : ℕ => ¬ p ∣ x) := by simp only [S, filter_filter]
  have hb : (Icc 3 Z).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x) =
      S.filter (fun p : ℕ => p ∣ x) := by simp only [S, filter_filter]
  unfold sieveProduct truncatedSingular mertensProduct
  rw [ha, hb, hs, prod_insert hnot]
  change (∏ p ∈ S.filter (fun p : ℕ => ¬ p ∣ x), (1 - 1 / ((p : ℝ) - 1))) =
    2 * (∏ p ∈ S, twinFactor p) * (∏ p ∈ S.filter (fun p : ℕ => p ∣ x), divisorFactor p) *
      ((1 - 1 / (2 : ℝ)) * ∏ p ∈ S, (1 - 1 / (p : ℝ)))
  rw [prod_filter (fun p : ℕ => ¬ p ∣ x), prod_filter (fun p : ℕ => p ∣ x)]
  simp only [ite_not]
  calc
    _ = ∏ p ∈ S, twinFactor p * (1 - 1 / (p : ℝ)) * (if p ∣ x then divisorFactor p else 1) :=
      prod_congr rfl (fun p hp => localEulerFactor x p (mem_Icc.mp (mem_filter.mp hp).1).1)
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib]
      norm_num
      ring

/-- The product of the prime divisors above the cutoff divides the target. -/
private theorem divisorTail_le (x P Z : ℕ) (hx : 1 ≤ x) (hP : 3 ≤ P) :
    (∏ p ∈ (Icc 3 Z).filter (fun p : ℕ => (Nat.Prime p ∧ p ∣ x) ∧ ¬ p ≤ P),
        divisorFactor p) ≤ Real.exp (Real.log x / (Real.log P * ((P : ℝ) - 2))) := by
  let S := (Icc 3 Z).filter (fun p : ℕ => (Nat.Prime p ∧ p ∣ x) ∧ ¬ p ≤ P)
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∣ x ∧ P < p := by
    obtain ⟨_, ⟨hpr, hdvd⟩, hlt⟩ := mem_filter.mp hp
    exact ⟨hpr, hdvd, lt_of_not_ge hlt⟩
  have hx₀ : x ≠ 0 := by omega
  have hS : S ⊆ x.primeFactors := fun p h => Nat.mem_primeFactors.mpr ⟨(hp p h).1, (hp p h).2.1, hx₀⟩
  have hdvd : (∏ p ∈ S, p) ∣ x :=
    (Finset.prod_dvd_prod_of_subset _ _ id hS).trans (Nat.prod_primeFactors_dvd x)
  have hle : (∏ p ∈ S, p) ≤ x := Nat.le_of_dvd hx hdvd
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hPlog : 0 < Real.log P := Real.log_pos (by linarith)
  have hPsub : (0 : ℝ) < (P : ℝ) - 2 := by linarith
  have hprod : 0 < ∏ p ∈ S, (p : ℝ) := prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
  have hlog : (S.card : ℝ) * Real.log P ≤ Real.log x := by
    calc
      (S.card : ℝ) * Real.log P = ∑ p ∈ S, Real.log P := by simp
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := sum_le_sum (fun p h =>
        Real.log_le_log (by linarith) (by exact_mod_cast (hp p h).2.2.le))
      _ = Real.log (∏ p ∈ S, (p : ℝ)) := (Real.log_prod (fun p h =>
        by exact_mod_cast (hp p h).1.ne_zero)).symm
      _ ≤ Real.log x := Real.log_le_log hprod (by
        rw [← Nat.cast_prod]
        exact_mod_cast hle)
  have hcard : (S.card : ℝ) / ((P : ℝ) - 2) ≤ Real.log x / (Real.log P * ((P : ℝ) - 2)) := by
    rw [div_le_div_iff₀ hPsub (mul_pos hPlog hPsub)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hlog hPsub.le
  change (∏ p ∈ S, divisorFactor p) ≤ _
  calc
    (∏ p ∈ S, divisorFactor p) ≤ ∏ p ∈ S, Real.exp (1 / ((P : ℝ) - 2)) := by
      apply prod_le_prod₀
      · exact fun p h => zero_le_one.trans (one_le_divisorFactor (hP.trans (hp p h).2.2.le))
      · intro p h
        have hpp : (P : ℝ) ≤ p := by exact_mod_cast (hp p h).2.2.le
        have hps : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have hEq : divisorFactor p = 1 + 1 / ((p : ℝ) - 2) := by
          unfold divisorFactor
          field_simp
          ring
        have hdiv : (1 : ℝ) / ((p : ℝ) - 2) ≤ 1 / ((P : ℝ) - 2) :=
          div_le_div_of_nonneg_left zero_le_one hPsub (sub_le_sub_right hpp 2)
        rw [hEq]
        refine (add_le_add_right hdiv 1).trans ?_
        simpa only [add_comm] using Real.add_one_le_exp (1 / ((P : ℝ) - 2))
    _ = Real.exp ((S.card : ℝ) / ((P : ℝ) - 2)) := by
      rw [← Real.exp_sum]
      simp [sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := Real.exp_le_exp.mpr hcard

theorem sieveProduct_le (x P Z : ℕ) (hx : 1 ≤ x) (hP : 3 ≤ P) (hPZ : P ≤ Z) :
    sieveProduct x Z ≤ truncatedSingular x P * mertensProduct Z *
      Real.exp (Real.log x / (Real.log P * ((P : ℝ) - 2))) := by
  classical
  let S := (Icc 3 Z).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x)
  have hs : S.filter (fun p => p ≤ P) = (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x) := by
    ext p
    simp only [S, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp3, _⟩, hpr⟩, hpP⟩
      exact ⟨⟨hp3, hpP⟩, hpr⟩
    · rintro ⟨⟨hp3, hpP⟩, hpr⟩
      exact ⟨⟨⟨hp3, hpP.trans hPZ⟩, hpr⟩, hpP⟩
  have ht : S.filter (fun p => ¬ p ≤ P) =
      (Icc 3 Z).filter (fun p : ℕ => (Nat.Prime p ∧ p ∣ x) ∧ ¬ p ≤ P) := by
    simp only [S, filter_filter]
  have hd : (∏ p ∈ S, divisorFactor p) =
      (∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x), divisorFactor p) *
      (∏ p ∈ (Icc 3 Z).filter (fun p : ℕ => (Nat.Prime p ∧ p ∣ x) ∧ ¬ p ≤ P), divisorFactor p) := by
    rw [← hs, ← ht, prod_filter_mul_prod_filter_not]
  have htwins : (∏ p ∈ (Icc 3 Z).filter Nat.Prime, twinFactor p) ≤
      ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · exact filter_subset_filter _ (Icc_subset_Icc le_rfl hPZ)
    · exact fun p hp => (twinFactor_pos (mem_Icc.mp (mem_filter.mp hp).1).1).le
    · exact fun p _ _ => twinFactor_le_one p
  have hvar : 0 ≤ ∏ p ∈ S, divisorFactor p := prod_nonneg (fun p hp =>
    zero_le_one.trans (one_le_divisorFactor (mem_Icc.mp (mem_filter.mp hp).1).1))
  have hmer : 0 ≤ mertensProduct Z := by
    apply prod_nonneg
    intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have htwins₀ : 0 ≤ 2 * ∏ p ∈ (Icc 3 P).filter Nat.Prime, twinFactor p :=
    mul_nonneg (by norm_num) (prod_nonneg fun p hp =>
      (twinFactor_pos (mem_Icc.mp (mem_filter.mp hp).1).1).le)
  have hdivp : 0 ≤ ∏ p ∈ (Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ x), divisorFactor p :=
    prod_nonneg (fun p hp => zero_le_one.trans
      (one_le_divisorFactor (mem_Icc.mp (mem_filter.mp hp).1).1))
  rw [sieveProduct_eq x Z (by omega)]
  unfold truncatedSingular
  change 2 * (∏ p ∈ (Icc 3 Z).filter Nat.Prime, twinFactor p) * (∏ p ∈ S, divisorFactor p) *
    mertensProduct Z ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htwins (by norm_num)) hvar) hmer).trans ?_
  rw [hd]
  rw [show ∀ a b c d : ℝ, a * (b * c) * d = a * b * d * c by intros; ring]
  exact mul_le_mul_of_nonneg_left (divisorTail_le x P Z hx hP) (by positivity)

theorem tendsto_divisorCorrection : Tendsto
    (fun x : ℕ => let P := max 3 (Nat.floor (Real.log (x : ℝ)))
      Real.exp (Real.log x / (Real.log P * ((P : ℝ) - 2)))) atTop (𝓝 1) := by
  let P (x : ℕ) := max 3 (Nat.floor (Real.log (x : ℝ)))
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hP : Tendsto P atTop atTop := tendsto_atTop_mono
    (fun x => le_max_right 3 (Nat.floor (Real.log (x : ℝ)))) (tendsto_nat_floor_atTop.comp hlog)
  have hlogP : Tendsto (fun x => Real.log (P x : ℝ)) atTop atTop := hlog.comp hP
  have hu : Tendsto (fun x => (2 : ℝ) / Real.log (P x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogP
  have ht : Tendsto (fun (x : ℕ) => Real.log (x : ℝ) / (Real.log (P x : ℝ) * ((P x : ℝ) - 2)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall (fun (x : ℕ) => div_nonneg (Real.log_natCast_nonneg x)
        (mul_nonneg (Real.log_natCast_nonneg (P x))
          (sub_nonneg.mpr (by exact_mod_cast ((by norm_num : 2 ≤ 3).trans (le_max_left 3 _))))))
    · filter_upwards [hP.eventually_ge_atTop 5] with x hx
      have hpx : (5 : ℝ) ≤ P x := by exact_mod_cast hx
      have hp0 : 0 < Real.log (P x : ℝ) := Real.log_pos (by linarith)
      have hp1 : (0 : ℝ) < (P x : ℝ) - 2 := by linarith
      have hf : (Nat.floor (Real.log (x : ℝ)) : ℝ) ≤ (P x : ℝ) := by
        exact_mod_cast (le_max_right 3 (Nat.floor (Real.log (x : ℝ))))
      have hsmall : Real.log (x : ℝ) ≤ 2 * ((P x : ℝ) - 2) := by
        have := Nat.lt_floor_add_one (Real.log (x : ℝ))
        linarith only [hf, hpx, this]
      rw [div_le_div_iff₀ (mul_pos hp0 hp1) hp0]
      calc
        Real.log (x : ℝ) * Real.log (P x : ℝ) ≤ 2 * ((P x : ℝ) - 2) * Real.log (P x : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall hp0.le
        _ = _ := by ring
  simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp ht)

end ParametricGoldbachSingular

namespace ParametricGoldbach

open Filter Finset Asymptotics
open ParametricGoldbachSingular

private theorem mertens_limit :
    Tendsto (fun Z : ℕ => Real.log (Z : ℝ) * mertensProduct Z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hne : ∀ᶠ x : ℝ in atTop, Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 :=
    (eventually_ge_atTop (2 : ℝ)).mono fun x hx =>
      div_ne_zero (Real.exp_ne_zero _) (Real.log_pos (by linarith)).ne'
  have hm := (isEquivalent_iff_tendsto_one hne).mp Mertens.E₃.bound''
  have hc := ((hm.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
    (Real.exp (-Real.eulerMascheroniConstant)))
  rw [one_mul] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with Z hZ
  have hI : (Ioc 0 Z).filter Nat.Prime = (Icc 2 Z).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨⟨hp.two_le, hle⟩, hp⟩
    · rintro ⟨⟨hlo, hle⟩, hp⟩
      exact ⟨⟨by omega, hle⟩, hp⟩
  simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast, hI, mertensProduct]
  have hlog : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  field_simp [hlog.ne', Real.exp_ne_zero]

private theorem close_bound {count z pi mass S X L Z M T K C b ε : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hZ : 0 < Z)
    (hS : 1 ≤ S) (hpi : 0 ≤ pi) (hε : 0 ≤ ε)
    (hcount : count ≤ z + pi * mass + C * X / L ^ 3)
    (hmass : mass ≤ S * M * T * K)
    (hmain : pi / (X / L) * (Z * M) * T / (Z / L) * K ≤ b + ε / 2)
    (hsmall : z * L ^ 2 / X + C / L ≤ ε / 2) :
    count ≤ (b + ε) * S * X / L ^ 2 := by
  have hL2 : 0 < L ^ 2 := pow_pos hL _
  have hSn : 0 ≤ S := zero_le_one.trans hS
  have hmajor : pi * mass ≤ pi * (S * M * T * K) :=
    mul_le_mul_of_nonneg_left hmass hpi
  have hscaled :
      count * L ^ 2 / X ≤ (b + ε) * S := calc
    _ ≤ (z + pi * (S * M * T * K) + C * X / L ^ 3) * L ^ 2 / X :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hcount.trans (add_le_add (add_le_add le_rfl hmajor) le_rfl)) hL2.le) hX.le
    _ = (pi / (X / L) * (Z * M) * T / (Z / L) * K) * S +
        (z * L ^ 2 / X + C / L) := by
      field_simp [hX.ne', hL.ne', hZ.ne']
      ring
    _ ≤ (b + ε / 2) * S + (ε / 2) * S := add_le_add
        (mul_le_mul_of_nonneg_right hmain hSn)
        (hsmall.trans (le_mul_of_one_le_right (by positivity) hS))
    _ = (b + ε) * S := by ring
  exact (le_div_iff₀ hL2).mpr ((div_le_iff₀ hX).mp hscaled)

end ParametricGoldbach

open Filter Finset Dyadic2k.RI ParametricGoldbach ParametricGoldbachScale
  ParametricGoldbachSingular in
theorem Conjectures.Goldbach.SynthLichtmanPascadiParametricGoldbachUpperBound : (letI := Classical.propDecidable;
∀ (θ : ℝ), (1 : ℝ) / 2 < θ → θ < 1 →
  (∀ (A : ℝ), 0 < A →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N : ℕ) (lam_up : ℕ → ℝ), 16 ≤ N →
        (∀ d : ℕ, |lam_up d| ≤ 1) →
        (∀ d : ℕ, ((2 * N : ℕ) : ℝ) ^ θ < (d : ℝ) → lam_up d = 0) →
        (∀ n : ℕ, 1 ≤ n →
          (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ Nat.divisors n, lam_up d) →
        |∑ d ∈ Finset.Icc 1 (2 * N),
          if Nat.Coprime d (2 * N) then
            lam_up d * ((((Finset.Icc 2 (2 * N)).filter
              (fun p : ℕ => Nat.Prime p ∧ d ∣ (2 * N - p))).card : ℝ) -
              (((Finset.Icc 2 (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))
          else 0| ≤ C * ((2 * N : ℕ) : ℝ) / ((Real.log ((2 * N : ℕ) : ℝ)) ^ A)) →
  ∀ (ε : ℝ), 0 < ε →
    ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
        let sing : ℝ :=
          2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
              (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
                (((p : ℝ) - 1) / ((p : ℝ) - 2)));
        (((Finset.Icc 2 (2 * N)).filter
          (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))).card : ℝ) ≤
          ((2 / θ) + ε) * sing * ((2 * N : ℕ) : ℝ) / ((Real.log ((2 * N : ℕ) : ℝ)) ^ 2)) := by
  classical
  intro θ hθ hθ₁ hRem ε hε
  let δ : ℝ := ε * θ * Real.exp Real.eulerMascheroniConstant / 8
  have hθ0 : 0 < θ := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, _, hRem⟩ := hRem 3 (by norm_num)
  let Z (N : ℕ) := radius θ N - 1
  let correction (N : ℕ) :=
    Real.exp (Real.log (x N) / (Real.log (cutoff N) * ((cutoff N : ℝ) - 2)))
  have hXnat : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) tendsto_id
  have hcorrection : Tendsto correction atTop (𝓝 1) :=
    tendsto_divisorCorrection.comp hXnat
  have hmain :
      ∀ᶠ N : ℕ in atTop,
        (primeBase N).card / (x N / Real.log (x N)) *
          (Real.log (Z N) * mertensProduct (Z N)) * correction N /
          (Real.log (Z N) / Real.log (x N)) *
          (Real.exp Real.eulerMascheroniConstant + δ) ≤ 2 / θ + ε / 2 := by
    have hm := mertens_limit.comp (radius_sub_one_tendsto hθ0)
    have hratio := (((prime_ratio_tendsto.mul hm).mul hcorrection).div
      (log_radius_tendsto hθ0) (by positivity)).mul_const
      (Real.exp Real.eulerMascheroniConstant + δ)
    have hvalue :
        (1 * Real.exp (-Real.eulerMascheroniConstant) * 1) / (θ / 2) *
          (Real.exp Real.eulerMascheroniConstant + δ) = 2 / θ + ε / 4 := by
      rw [Real.exp_neg]
      dsimp only [δ]
      field_simp [hθ0.ne', Real.exp_ne_zero]
      ring
    rw [hvalue] at hratio
    exact (hratio.eventually (eventually_lt_nhds
      (show 2 / θ + ε / 4 < 2 / θ + ε / 2 by linarith))).mono
      fun _ h => h.le
  have hsmall :
      ∀ᶠ N : ℕ in atTop,
        (radius θ N : ℝ) * Real.log (x N) ^ 2 / x N + C / Real.log (x N) ≤ ε / 2 := by
    have hc : Tendsto (fun N => C / Real.log (x N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop log_x_tendsto
    have hsum := (radius_error_tendsto hθ0 hθ₁).add hc
    rw [add_zero] at hsum
    exact (hsum.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))).mono
      fun _ h => h.le
  have hupper := (level_tendsto hθ0).eventually
    (rosser_upper_density (s := 2) (by norm_num) (by norm_num) hδ)
  have hfull : ∀ᶠ N : ℕ in atTop,
      (goldbachPairs N).card ≤ (2 / θ + ε) *
        truncatedSingular (2 * N) (cutoff N) * x N / Real.log (x N) ^ 2 := by
    filter_upwards [scales_eventually hθ0 hθ₁, hupper, hmain, hsmall,
      eventually_ge_atTop (16 : ℕ)] with N hs hupper hmain hsmall hN
    obtain ⟨hD, hzD, hDX, hP, hPZ⟩ := hs
    let D := level θ N
    let z := radius θ N
    let P := siftingPrimes N z
    let w := rosserArithmeticWeight P D true
    have hx : 0 < x N := by
      change (0 : ℝ) < ((2 * N : ℕ) : ℝ)
      exact_mod_cast (by omega : 0 < 2 * N)
    have hlog : 0 < Real.log (x N) := by
      apply Real.log_pos
      change (1 : ℝ) < ((2 * N : ℕ) : ℝ)
      exact_mod_cast (by omega : 1 < 2 * N)
    have hlogZ : 0 < Real.log (Z N) :=
      Real.log_pos (by exact_mod_cast (show 1 < Z N from
        (by norm_num : 1 < 3).trans_le (hP.trans hPZ)))
    have hcut : ∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ :=
      fun _ hp => (sifting_mem hp).2.1
    have hprime : ∀ p ∈ P, p.Prime ∧ 2 < p := by
      intro p hp
      have hh := sifting_mem hp
      exact ⟨hh.2.2.1, by omega⟩
    have hdens := hupper P hprime hcut
    rw [Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CentralUpperSieve.at_two] at hdens
    have hEuler : rosserDensityProduct P = sieveProduct (2 * N) (Z N) := by
      unfold rosserDensityProduct sieveProduct
      congr 1
    have hmass : oddTotientMass D w ≤ truncatedSingular (2 * N) (cutoff N) *
        mertensProduct (Z N) * correction N * (Real.exp Real.eulerMascheroniConstant + δ) := by
      rw [hEuler] at hdens
      exact hdens.trans (mul_le_mul_of_nonneg_right
        (sieveProduct_le (2 * N) (cutoff N) (Z N) (by omega) hP hPZ) (by positivity))
    have hr := hRem N w hN (rosserArithmeticWeight_abs_le_one P D true)
      (fun d hd => by
        by_contra! hw
        have hsmallD := (weight_support N D z hw).2.1
        have hdD : (d : ℝ) ≤ D := by exact_mod_cast hsmallD.le
        exact (not_lt_of_ge (hdD.trans (Nat.floor_le (Real.rpow_nonneg hx.le θ)))) hd)
      (fun n hn => by
        have hb := weight_divisor_majorant N D z hD hzD n hn
        by_cases he : n = 1
        · simpa only [ite_eq_left he] using hb
        · simpa only [ite_eq_right he] using hb)
    rw [show Real.log ((2 * N : ℕ) : ℝ) ^ (3 : ℝ) =
        Real.log ((2 * N : ℕ) : ℝ) ^ (3 : ℕ) from
      Real.rpow_natCast _ 3] at hr
    have hr' : |∑ d ∈ Icc 1 (2 * N),
        if Nat.Coprime d (2 * N) then
          w d * ((primeDivisibility N d).card - (primeBase N).card / (d.totient : ℝ))
        else 0| ≤ C * ((2 * N : ℕ) : ℝ) / Real.log ((2 * N : ℕ) : ℝ) ^ 3 := by
      convert hr using 2
      apply sum_congr rfl
      intro d _
      by_cases hc : d.Coprime (2 * N)
      · simp only [ite_eq_left hc, primeDivisibility, primeBase]
        congr
      · simp only [ite_eq_right hc]
    have hcount := finite_bound N D z hN hD hzD hDX hr'
    exact close_bound hx hlog hlogZ (one_le_truncatedSingular (2 * N) (cutoff N))
      (by positivity) hε.le hcount hmass hmain hsmall
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfull
  refine ⟨max 16 N₀, le_max_left _ _, ?_⟩
  intro N hN
  dsimp only
  convert hN₀ N ((le_max_right _ _).trans hN) using 1 <;>
    simp only [goldbachPairs, truncatedSingular, cutoff, x, twinFactor, divisorFactor] <;> congr
