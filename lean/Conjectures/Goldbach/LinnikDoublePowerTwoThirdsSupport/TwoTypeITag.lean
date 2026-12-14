import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTypeIFinite
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurMinor
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsLevel
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceError
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTrunc

/- TwoTypeI -/
section

/-! A uniform Type I bound. The detector is used at the top scale.
Here the pointwise divisor loss can be paid from a fixed power saving. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate Topology
noncomputable section

private theorem typeI_logs (C : ℝ) (hC : 0 ≤ C) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C * logScale N ^ k ≤ (N:ℝ)^δ := by
  have hu : Tendsto (fun N : ℕ => (Real.log N)^k/(N:ℝ)^δ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hδ).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hv : Tendsto (fun N : ℕ => (C * 4^k) * ((Real.log N)^k/(N:ℝ)^δ))
      atTop (𝓝 0) := by simpa only [mul_zero] using hu.const_mul (C * 4^k)
  filter_upwards [hv.eventually_lt_const zero_lt_one, eventually_ge_atTop (4:ℕ)] with N h hN
  have hn : 0 < N := by omega
  have hlog : 1 ≤ Real.log N := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 4) (by exact_mod_cast hN))
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9]
  have hle : logScale N ≤ 4 * Real.log N := by linarith only [logScale_le hn, hlog]
  have hnn : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hn)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle k) hC).trans ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  rw [mul_pow, ← mul_assoc]
  exact h.le

private theorem typeI_cost {N : ℕ} {A : Set ℝ} (P : Detector N A) {M η α : ℝ}
    (hn : 1 ≤ (N:ℝ)) (hM : 1 ≤ M) (hη : 0 < η) (hη' : η ≤ 1/10)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card:ℝ) ≤ M * (n:ℝ)^(η/256))
    (hp : P.good ⌊(N:ℝ)^α⌋₊ η) :
    P.cost ⌊(N:ℝ)^α⌋₊ ≤ M * (N:ℝ)^(η/256) * ((N:ℝ)^α)^(1-η) := by
  let Z := ⌊(N:ℝ)^α⌋₊
  have hm : 1 ≤ M * (N:ℝ)^(η/256) := one_le_mul_of_one_le_of_one_le hM
    (Real.one_le_rpow hn (by positivity))
  have hmb := zero_le_one.trans hm
  have hh (h : ℤ) (hh : h ∈ P.freq) :
      (h.natAbs.divisors.card:ℝ) ≤ M * (N:ℝ)^(η/256) := by
    by_cases h0 : h.natAbs = 0
    · simpa only [h0, Nat.divisors_zero, card_empty, Nat.cast_zero] using hmb
    exact (hτ h.natAbs (Nat.pos_of_ne_zero h0)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (P.small h hh))
          (by positivity)) (zero_le_one.trans hM))
  calc
    _ ≤ M * (N:ℝ)^(η/256) * ((Z:ℝ)^2 * ‖P.coeff 0‖ + P.total) := by
      rw [Detector.cost, Detector.total, mul_add, mul_sum]
      exact add_le_add (le_mul_of_one_le_left (by positivity) hm)
        (sum_le_sum fun h hx => mul_le_mul_of_nonneg_right (hh h hx) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp.trans (Real.rpow_le_rpow (by positivity)
      (Nat.floor_le (by positivity)) (by linarith only [hη']))) hmb

private theorem typeI_powers {n D Z M C R L η α cost : ℝ} (k : ℕ)
    (hn : 1 ≤ n) (hD : 0 ≤ D) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hL : 0 < L) (hy : 0 ≤ cost)
    (hη : 0 < η) (hα : 1/16 ≤ α)
    (hd : D ≤ n^((1+α)/2 + α*η/16)) (hz : n^α ≤ 2 * Z)
    (hcost : cost ≤ M * n^(η/256) * (n^α)^(1-η))
    (hlog : (1536 * C * R^2 * M) * L^(7+2*k) ≤ n^(η/32)) :
    384 * C * (R * n^(α*η/16))^2 * n * D^2 * L^7 * cost / Z^2 ≤ (n/L^k)^2 := by
  have hn' := zero_lt_one.trans_le hn
  let u := α*η/16
  let v := (1+α)/2 + α*η/16
  let b := u*2 + 1 + v*2 + η/256 + α*(1-η)
  have hd' : D ≤ n^v := hd
  have hb : n^b = (n^u)^2 * n * (n^v)^2 * n^(η/256) * (n^α)^(1-η) := by
    dsimp only [b]
    rw [Real.rpow_add hn', Real.rpow_add hn', Real.rpow_add hn', Real.rpow_add hn',
      Real.rpow_one, Real.rpow_mul hn'.le u, Real.rpow_mul hn'.le v,
      Real.rpow_mul hn'.le α, Real.rpow_two, Real.rpow_two]
  have hs : η/32 + b ≤ 2 + α*2 := by
    dsimp only [b,u,v]
    nlinarith only [hη, mul_le_mul_of_nonneg_right hα hη.le]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 384 * C * (R * n^u)^2 * n * (n^v)^2 * L^7 *
        (M * n^(η/256) * (n^α)^(1-η)) * (L^k)^2 := by
      gcongr
    _ = (1536 * C * R^2 * M) * L^(7+2*k) * n^b / 4 := by
      rw [hb, pow_add, mul_comm 2 k, pow_mul]
      ring
    _ ≤ n^(η/32) * n^b / 4 := by gcongr
    _ = n^(η/32+b) / 4 := by rw [Real.rpow_add hn' (η/32) b]
    _ ≤ n^((2:ℝ)+α*2) / 4 :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn hs) (by norm_num)
    _ = n^2 * (n^α)^2 / 4 := by
      rw [Real.rpow_add hn', Real.rpow_two, Real.rpow_mul hn'.le, Real.rpow_two]
    _ ≤ n^2 * (2*Z)^2 / 4 := by gcongr
    _ = _ := by ring

theorem typeI (H : ℕ) (hH : 0 < H) (F R : ℝ) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/10) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, 1/16 ≤ α → α ≤ 1/3 →
      ∀ D : ℕ, (N:ℝ)^(0.51:ℝ) ≤ D →
      (D:ℝ) ≤ (N:ℝ)^((1+α)/2 + α*η/16) →
      ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ minor H N →
      ∀ P : Detector N A, P.good ⌊(N:ℝ)^α⌋₊ η →
      ∀ {f G : ℝ → ℂ}, Continuous f → Continuous G →
      (∀ x ∈ A, ‖f x‖ ≤ F * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
      ∀ j : ℤ, (∀ x ∈ A, ‖G x‖ ≤ R * (N:ℝ)^(α*η/16) *
        ∑ d ∈ Icc 1 D, ‖B (N/d) ((d:ℝ)*(x+(j:ℝ)/H))‖) →
      ‖∫ x in A, conj (f x) * G x‖ ≤ (N:ℝ) / logScale N ^ k := by
  obtain ⟨C, hC, hkernel⟩ := shifted_kernel H hH F hF
  obtain ⟨M, hM, hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (η/256) (by positivity)
  have hM' := zero_lt_one.trans_le hM
  have hlogs := typeI_logs (1536 * C * R^2 * M) (by positivity) (7+2*k)
    (by positivity : 0 < η/32)
  filter_upwards [hkernel, hlogs, eventually_ge_atTop (1:ℕ)] with N hc hl hN
  intro α hα hα' D hd hD A hm ha P hp f G hf hg hdom j hle
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hL := zero_lt_one.trans_le (one_le_logScale hN)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) hα
  let Z := ⌊(N:ℝ)^α⌋₊
  let T := max D (Z^2)
  have hz : 0 < Z := Nat.floor_pos.mpr (Real.one_le_rpow hn hα0.le)
  have hZ : (N:ℝ)^α ≤ 2 * Z := by
    have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast hz
    have hZ2 : (N:ℝ)^α < (Z:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hZ1,hZ2]
  have hT : (T:ℝ) ≤ (N:ℝ)^((1+α)/2 + α*η/16) := by
    rw [show T = max D (Z^2) from rfl, Nat.cast_max, Nat.cast_pow]
    apply max_le hD
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show (Z:ℝ) ≤ (N:ℝ)^α from Nat.floor_le (by positivity)) 2).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [hα', mul_nonneg hα0.le hη.le])
  have ht : T ≤ N := by
    have hu : (1+α)/2 + α*η/16 ≤ 1 := by
      linarith only [hα', mul_le_mul_of_nonneg_left hη' hα0.le]
    exact Nat.cast_le.mp (hT.trans ((Real.rpow_le_rpow_of_exponent_le hn hu).trans_eq
      (Real.rpow_one _)))
  have he : (N:ℝ)^(0.51:ℝ) ≤ T := hd.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hy : 0 ≤ P.cost Z := by unfold Detector.cost; positivity
  have hw := typeI_cost P hn hM hη hη' hτ hp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hk := hc hm ha hf hdom
  refine (typeI_finite (ha.trans (minor_subset _ _)) hm P hf hg
    (u := (j:ℝ)/H) (R := R*(N:ℝ)^(α*η/16)) hC.le ht he
    (le_max_right D (Z^2)) hz (fun r k hr hk' hrk => hk r k hr hk' hrk j) ?_).trans ?_
  · intro x hx
    refine (hle x hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (le_max_left D (Z^2))) (fun _ _ _ => norm_nonneg _)
  · exact typeI_powers k hn (by positivity) (by positivity) hC.le hL hy hη hα hT hZ hw hl

end
end Lin2

end

/- TwoTypeITag -/
section

/-! Type I estimate for a truncated sieve times the row profile.
The small primes and the tagged primes belong to disjoint intervals.
Their product recovers both divisors uniquely. The geometric progression
identity is from TwoMinorKernel. -/

namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate
open private Lin2.multiples_phase from Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMinorKernel

noncomputable section
namespace TypeITag

private def pairs (R : Tag.Row) (N y j : ℕ) : Finset (ℕ × Finset ℕ) :=
  ((Icc 1 N).filter (fun d => R.coeff N d ≠ 0)) ×ˢ
    (y.primesBelow.powerset.filter (fun s => s.card < j))

private def key (v : ℕ × Finset ℕ) : ℕ := v.1 * ∏ p ∈ v.2, p

private def weight (R : Tag.Row) (N : ℕ) (v : ℕ × Finset ℕ) : ℝ :=
  R.coeff N v.1 * (-1:ℝ)^v.2.card

variable {R : Tag.Row} {N y j : ℕ} {v : ℕ × Finset ℕ}

private theorem parts (hv : v ∈ pairs R N y j) :
    0 < v.1 ∧ R.coeff N v.1 ≠ 0 ∧ (∀ p ∈ v.2, p < y ∧ Nat.Prime p) ∧ v.2.card < j := by
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  obtain ⟨hd,hc⟩ := mem_filter.mp h1
  obtain ⟨hs,hj⟩ := mem_filter.mp h2
  exact ⟨(mem_Icc.mp hd).1,hc,fun _ hp => Nat.mem_primesBelow.mp
    (mem_powerset.mp hs hp),hj⟩

private theorem small_pos (hv : v ∈ pairs R N y j) : 0 < ∏ p ∈ v.2, p :=
  prod_pos fun p hp => ((parts hv).2.2.1 p hp).2.pos

private theorem key_pos (hv : v ∈ pairs R N y j) : 0 < key v :=
  Nat.mul_pos (parts hv).1 (small_pos hv)

private theorem not_small (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (hv : v ∈ pairs R N y j)
    {p : ℕ} (hp : p ∈ v.1.primeFactors) : y ≤ p :=
  Nat.cast_le.mp (hy.trans ((Tag.Row.coeff_rough (parts hv).2.1).2 p hp))

private theorem coprime (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (hv : v ∈ pairs R N y j) :
    v.1.Coprime (∏ p ∈ v.2, p) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨hlt,hp'⟩ := (parts hv).2.2.1 p hp
  exact (hp'.coprime_iff_not_dvd.mpr fun h => hlt.not_ge (not_small hy hv
    (Nat.mem_primeFactors.mpr ⟨hp', h, (parts hv).1.ne'⟩))).symm

private theorem recover (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (hv : v ∈ pairs R N y j) :
    (key v).primeFactors.filter (· < y) = v.2 := by
  rw [key, Nat.primeFactors_mul (parts hv).1.ne' (small_pos hv).ne',
    Nat.primeFactors_prod (fun p hp => ((parts hv).2.2.1 p hp).2)]
  ext p
  rw [mem_filter, mem_union]
  exact ⟨fun h => h.1.resolve_left fun hp => h.2.not_ge (not_small hy hv hp),
    fun hp => ⟨Or.inr hp, ((parts hv).2.2.1 p hp).1⟩⟩

private theorem injective (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (j : ℕ) :
    Set.InjOn key (pairs R N y j) := by
  intro u hu v hv he
  have hs : u.2 = v.2 := by rw [← recover hy hu, ← recover hy hv, he]
  apply Prod.ext _ hs
  rw [key, key, hs] at he
  exact Nat.mul_right_cancel (small_pos hv) he

private theorem pairs_divide (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha)
    {n : ℕ} (hn : n ∈ Icc 1 N) (j : ℕ) :
    ((pairs R N y j).filter fun v => key v ∣ n) =
      (n.divisors.filter (fun d => R.coeff N d ≠ 0)) ×ˢ
        ((n.primeFactors.filter fun p => p < y).powerset.filter fun s => s.card < j) := by
  obtain ⟨hn,hle⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  ext v
  constructor
  · intro hv
    obtain ⟨hv,hk⟩ := mem_filter.mp hv
    have hd : v.1 ∣ n := dvd_trans (dvd_mul_right _ _) hk
    refine mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn0⟩,
      (parts hv).2.1⟩, mem_filter.mpr ⟨mem_powerset.mpr ?_,(parts hv).2.2.2⟩⟩
    intro p hp
    have ht : p ∈ (key v).primeFactors.filter (· < y) := by rwa [recover hy hv]
    exact mem_filter.mpr ⟨Nat.primeFactors_mono hk hn0 (mem_filter.mp ht).1,
      (mem_filter.mp ht).2⟩
  · intro hv
    obtain ⟨h1,h2⟩ := mem_product.mp hv
    obtain ⟨hd,hc⟩ := mem_filter.mp h1
    obtain ⟨hs,hj⟩ := mem_filter.mp h2
    have hsub := mem_powerset.mp hs
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hv : v ∈ pairs R N y j := by
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd hn hdiv).trans hle⟩, hc⟩, mem_filter.mpr ⟨mem_powerset.mpr ?_,hj⟩⟩
      intro p hp
      obtain ⟨hpn,hpy⟩ := mem_filter.mp (hsub hp)
      exact Nat.mem_primesBelow.mpr ⟨hpy,Nat.prime_of_mem_primeFactors hpn⟩
    exact mem_filter.mpr ⟨hv, (coprime hy hv).mul_dvd_of_dvd_of_dvd hdiv
      ((prod_dvd_prod_of_subset _ _ (fun p => p) (hsub.trans (filter_subset _ _))).trans
        (Nat.prod_primeFactors_dvd n))⟩

private theorem weights (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha)
    {n : ℕ} (hn : n ∈ Icc 1 N) (j : ℕ) :
    R.g N n * Trunc.partialSum y j n =
      ∑ v ∈ pairs R N y j, if key v ∣ n then weight R N v else 0 := by
  have he : R.g N n = ∑ d ∈ n.divisors.filter (fun d => R.coeff N d ≠ 0), R.coeff N d := by
    rw [Tag.Row.g, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split <;> simp_all
  rw [he, ← sum_filter, pairs_divide hy hn, sum_product, Trunc.partialSum, sum_mul_sum]
  rfl

private theorem sharp_eq (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (j : ℕ) (t : ℝ) :
    sharpSum N (fun n => R.g N n * Trunc.partialSum y j n) t =
      ∑ v ∈ pairs R N y j, (weight R N v : ℂ) *
        (B (N / key v) ((key v:ℝ)*t) * phase ((key v:ℝ)*t)) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ v ∈ pairs R N y j,
        if key v ∣ n then (weight R N v:ℂ) * phase ((n:ℝ)*t) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [weights hy hn, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      rw [← sum_filter, ← mul_sum, Lin2.multiples_phase _ _ (key_pos hv)]

private theorem key_le (hR : R.Valid) (hN : 2 ≤ N) (hy : 0 < y)
    (hv : v ∈ pairs R N y j) :
    (key v:ℝ) ≤ (N:ℝ)^R.theta * (y:ℝ)^j := by
  have hs : (∏ p ∈ v.2, p) ≤ y^j :=
    (prod_le_pow_card _ _ y (fun p hp => ((parts hv).2.2.1 p hp).1.le)).trans
      (Nat.pow_le_pow_right hy (parts hv).2.2.2.le)
  rw [key, Nat.cast_mul]
  exact mul_le_mul (Tag.Row.coeff_support hR hN (parts hv).2.1) (by exact_mod_cast hs)
    (by positivity) (by positivity)

private theorem bounded (hR : R.Valid) (hN : 2 ≤ N)
    (hy : (y:ℝ) ≤ (N:ℝ)^R.alpha) (hy0 : 0 < y) {D : ℕ}
    (hD : ⌊(N:ℝ)^R.theta * (y:ℝ)^j⌋₊ ≤ D) (t : ℝ) :
    ‖sharpSum N (fun n => R.g N n * Trunc.partialSum y j n) t‖ ≤
      2 * ∑ d ∈ Icc 1 D, ‖B (N/d) ((d:ℝ)*t)‖ := by
  rw [sharp_eq hy, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum_of_injOn key (injective hy j) ?_ ?_ ?_)
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨key_pos hv, (Nat.le_floor (key_le hR hN hy0 hv)).trans hD⟩
  · intro v _
    rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      weight, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right (R.coeff_bound N v.1) (norm_nonneg _)
  · intro d _ _
    positivity

private theorem theta_le (hR : R.Valid) : R.theta ≤ (1+R.alpha)/2 := by
  have hk : (0:ℝ) < R.K := Nat.cast_pos.mpr (Tag.Row.K_pos hR)
  have ht : 2 * (R.T:ℝ) ≤ R.K + (R.A:ℝ) := by
    exact_mod_cast Nat.mul_div_le (R.K + R.A) 2
  unfold Tag.Row.theta Tag.Row.alpha
  field_simp
  linarith only [ht]

private theorem length (R : Tag.Row) (hR : R.Valid) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ D : ℕ, (N:ℝ)^(0.51:ℝ) ≤ D ∧
      (D:ℝ) ≤ (N:ℝ)^((1+R.alpha)/2 + R.alpha*η/16) ∧
      ⌊(N:ℝ)^R.theta * (Trunc.y N:ℝ)^(Trunc.j N)⌋₊ ≤ D := by
  have hα := (Tag.Row.alpha_bounds hR).1
  have hα0 := Tag.Row.alpha_pos hR
  have hδ : 0 < R.alpha*η/16 := by positivity
  have hg : Tendsto (fun N : ℕ => (N:ℝ)^(0.02:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop 2), Trunc.yj_le hδ,
    eventually_ge_atTop (1:ℕ)] with N h2 hy hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans_le hn
  let t := (1+R.alpha)/2 + R.alpha*η/16
  refine ⟨⌊(N:ℝ)^t⌋₊, ?_, Nat.floor_le (by positivity), ?_⟩
  · have h : (N:ℝ)^(0.51:ℝ) + 1 ≤ (N:ℝ)^t := by
      calc
        _ ≤ (N:ℝ)^(0.51:ℝ) * 2 := by
          linarith only [Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 0.51)]
        _ ≤ (N:ℝ)^(0.51:ℝ) * (N:ℝ)^(0.02:ℝ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add hn0]
          exact Real.rpow_le_rpow_of_exponent_le hn (by unfold t; linarith only [hδ,hα])
    linarith only [h, Nat.lt_floor_add_one ((N:ℝ)^t)]
  · apply Nat.floor_mono
    unfold t
    rw [Real.rpow_add hn0]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn (theta_le hR)) hy
      (by positivity) (by positivity)

end TypeITag

theorem typeI_tag (R : Tag.Row) (hR : R.Valid) (H : ℕ) (hH : 0 < H)
    (F : ℝ) (hF : 0 ≤ F) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/10) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ minor H N →
      ∀ P : Detector N A, P.good ⌊(N:ℝ)^R.alpha⌋₊ η →
      ∀ {f : ℝ → ℂ}, Continuous f →
      (∀ x ∈ A, ‖f x‖ ≤ F * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
      ∀ j : ℤ, ‖∫ x in A, conj (f x) * sharpSum N
        (fun n => R.g N n * Trunc.partialSum (Trunc.y N) (Trunc.j N) n)
        (x+(j:ℝ)/H)‖ ≤ (N:ℝ) / logScale N ^ k := by
  obtain ⟨hα,hα'⟩ := Tag.Row.alpha_bounds hR
  have hα0 := Tag.Row.alpha_pos hR
  filter_upwards [typeI H hH F 2 hF (by norm_num) η hη hη' k, TypeITag.length R hR η hη,
    Trunc.y_le hα0, eventually_ge_atTop (2:ℕ)] with N ht hd hy hN
  obtain ⟨D,hl,hu,hd⟩ := hd
  intro A hm ha P hp f hf hdom j
  let s := fun n => R.g N n * Trunc.partialSum (Trunc.y N) (Trunc.j N) n
  let G := fun x : ℝ => sharpSum N s (x+(j:ℝ)/H)
  have hg : Continuous G := (continuous_sharpSum N s).comp (continuous_id'.add continuous_const)
  refine ht R.alpha (by linarith only [hα]) hα' D hl hu hm ha P hp hf hg hdom j ?_
  intro x _
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine (TypeITag.bounded hR hN hy (Trunc.y_pos N) hd (x+(j:ℝ)/H)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_rpow hn (by positivity))) (by positivity)

end
end Lin2

end
