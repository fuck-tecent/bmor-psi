import Conjectures.Goldbach.Ogp12FiPrimes.Core
import Conjectures.Goldbach.Ogp12FiWeighted.EnergySaving

namespace Conjectures.Goldbach.Ogp12FiPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter ArithmeticFunction
open GaussianChen (gnorm)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def secondSum1 (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ primitivePairs X q c, typeII (smallCut X θ) (largeCut X) (normSq z)

def bilinear1 (X θ : ℝ) (q c : ℕ) : ℝ :=
  ∑ p ∈ gaussianPairs X θ q c, (moebius (gnorm p.1) : ℝ) * beta (smallCut X θ) (gnorm p.2)

def indexWeight1 (X θ : ℝ) (i : Σ _ : ℕ × ℤ, ℕ) : ℝ :=
  (moebius i.2 : ℝ) * beta (smallCut X θ) (normSq i.1 / i.2)

lemma secondSum1_eq_indices (X θ : ℝ) (q c : ℕ) : secondSum1 X θ q c =
    ∑ i ∈ indices X θ q c, indexWeight1 X θ i := by
  rw [secondSum1, indices, sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [typeII]
  symm
  refine sum_subset (s₁ := active X θ t) ?_ ?_
  · intro b hb
    obtain ⟨hd, hl, _⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hd, hl⟩
  · intro b hb hnot
    obtain ⟨hd, hl⟩ := mem_filter.mp hb
    by_cases hs : Squarefree b
    · have ht : normSq t / b ≤ smallCut X θ :=
        le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hd, hl, hs, h⟩)
      simp only [indexWeight1, beta_zero ht, mul_zero]
    · simp [indexWeight1, moebius_eq_zero_of_not_squarefree hs]

theorem secondSum1_eq_bilinear1 {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    secondSum1 X θ q c = bilinear1 X θ q c := by
  rw [secondSum1_eq_indices, bilinear1]
  symm
  refine sum_bij (fun p _ => indexOf p) (fun p hp => index_mem hx hp)
    (fun p hp r hr he => index_inj hx hp hr he) ?_ ?_
  · intro i hi
    obtain ⟨p, hp, he⟩ := index_surj hi
    exact ⟨p, hp, he⟩
  intro p hp
  have hb : 0 < gnorm p.1 := lt_of_le_of_lt (Nat.zero_le _) (mem_gaussianPairs.mp hp).2.2.2.1
  have hd : normSq (indexOf p).1 / (indexOf p).2 = gnorm p.2 := by
    rw [index_norm hp]; exact Nat.mul_div_cancel_left _ hb
  rw [indexWeight1, hd]
  rfl

def coefficient1 (X θ : ℝ) (w z : ℤ × ℤ) : ℂ := by
  classical
  let ℓ := (proj w z).toNat
  exact if activeAxis X ℓ then ((beta (smallCut X θ) (rad w) : ℝ) : ℂ) else 0

lemma coefficient1_le {X θ : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    {w : ℤ × ℤ} (hw : w ∈ directions X θ) (z : ℤ × ℤ) :
    ‖coefficient1 X θ w z‖ ≤ Real.log X ^ 2 := by
  classical
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := direction_size hw
  unfold coefficient1
  dsimp only
  split
  next =>
    have hbeta := beta_bounds (smallCut X θ) (rad w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbeta.1]
    have hlog : Real.log (rad w) ≤ Real.log X :=
      Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx'))
    exact (hbeta.2.trans hlog).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))
  next => rw [norm_zero]; exact sq_nonneg _

lemma coefficient1_pos_norm {X θ : ℝ} {w z : ℤ × ℤ} (hc : coefficient1 X θ w z ≠ 0) :
    0 < rad z := by
  classical
  by_contra! h
  have hn : (rad z : ℤ) = 0 := by omega
  rw [rad_int] at hn
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1]
  exact hc (by simp [coefficient1, proj, h1, h2, activeAxis, Nat.not_prime_zero])

lemma pair_of_term1 {X θ : ℝ} {q c : ℕ} {w z : ℤ × ℤ} (hw : w ∈ directions X θ)
    (ht : coefficient1 X θ w z * mask q c w (amplitude X w) z ≠ 0) :
    (lattice.symm z, lattice.symm w) ∈ gaussianPairs X θ q c := by
  classical
  obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨hmod, ha⟩ := mask_ne hmask
  obtain ⟨ho, hb, hn, hsf⟩ := amplitude_bound ha
  obtain ⟨_, hpr, _, hd, _⟩ := mem_filter.mp hw
  have hax : activeAxis X (proj w z).toNat := by
    by_contra h
    exact hcoeff (by simp [coefficient1, h])
  rw [mul_comm] at hn hmod
  exact mem_gaussianPairs.mpr ⟨hpr, ho, hsf, hb, hd, hn, hmod, hax.1, hax.2.1⟩

lemma term1_eq {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) :
    coefficient1 X θ (lattice p.2) (lattice p.1) *
      mask q c (lattice p.2) (amplitude X (lattice p.2)) (lattice p.1) =
      (((moebius (gnorm p.1) : ℝ) * beta (smallCut X θ) (gnorm p.2) : ℝ) : ℂ) := by
  classical
  obtain ⟨_, ho, _, hb, _, hn, hm, _⟩ := mem_gaussianPairs.mp hp
  have hax : activeAxis X (proj (lattice p.2) (lattice p.1)).toNat := (direction_of_pair hx hp).2.2
  rw [mul_comm] at hn hm
  simp only [coefficient1, hax, ite_true, mask, amplitude, rad, Equiv.symm_apply_apply, hm, ho,
    hb, hn, and_self, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

theorem bilinear1_eq_lines {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    (bilinear1 X θ q c : ℂ) = ∑ w ∈ directions X θ,
      ∑' z, coefficient1 X θ w z * mask q c w (amplitude X w) z := by
  classical
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    coefficient1 X θ t.1 t.2 * mask q c t.1 (amplitude X t.1) t.2
  let idx := fun t : (ℤ × ℤ) × (ℤ × ℤ) => (lattice.symm t.2, lattice.symm t.1)
  let S := directions X θ ×ˢ disc X
  let T := S.filter fun t => idx t ∈ gaussianPairs X θ q c
  calc
    _ = ∑ t ∈ T, F t := by
      rw [bilinear1, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (lattice p.2, lattice p.1)) (fun t _ => idx t)
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun p hp => (term1_eq hx hp).symm)
      intro p hp
      obtain ⟨hw, hz, _⟩ := direction_of_pair hx hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      exact of_not_not fun h => hnot (mem_filter.mpr ⟨ht, pair_of_term1 (mem_product.mp ht).1 h⟩)
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (amplitude_support (direction_size hw).1
        (mask_ne (mul_ne_zero_iff.mp h).2).2)

lemma line_summable1 {X θ : ℝ} (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w) :
    Summable fun z => coefficient1 X θ w z * mask q c w (amplitude X w) z := by
  refine summable_of_ne_finset_zero (s := disc X) fun z hz => ?_
  exact of_not_not fun h => hz (amplitude_support hw (mask_ne (mul_ne_zero_iff.mp h).2).2)

theorem average_pairing1 {X θ : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    (∑' z, coefficient1 X θ w z * average X q c w p z) =
      ∑' z, coefficient1 X θ w z * mask q c w (amplitude X w) z := by
  let F := fun z => coefficient1 X θ w z * mask q c w (amplitude X w) z
  let K := hp.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
  have he (z : ℤ × ℤ) : coefficient1 X θ w z * average X q c w p z =
      ∑ k ∈ K, p k * F (shift q w k z) := by
    rw [average, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff : coefficient1 X θ w (shift q w k z) = coefficient1 X θ w z := by
      unfold coefficient1; rw [(shift_invariants hq w k z).1]
    unfold F; rw [hcoeff, mul_left_comm]
  have hfin : ∀ k ∈ K, Summable fun z => p k * F (shift q w k z) := by
    intro k _
    have hs : Summable F := line_summable1 q c hw
    exact (hs.comp_injective (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective).mul_left (p k)
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, F z) := by
      refine sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turn w)).tsum_eq F)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

theorem average_window1 {X θ : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : 0 < rad w) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    (∑' z, coefficient1 X θ w z * mask q c w (amplitude X w) z) =
      ∑ z ∈ window (4 * X) q c w, coefficient1 X θ w z * average X q c w p z := by
  rw [← average_pairing1 hq c hw hp]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, ha⟩ := mul_ne_zero_iff.mp h
  exact hz (mem_window.mpr ⟨Nat.mul_pos hw (coefficient1_pos_norm hc), average_support hx hq c hp ha⟩)

theorem line_cost1 {X θ T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : w ∈ directions X θ)
    {p : ℤ → ℂ} (hp : Kernel X q w p) :
    ‖∑' z, coefficient1 X θ w z * mask q c w (amplitude X w) z‖ ≤
      ((window (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * energy X q c w p := by
  have hw' := (direction_size hw).1
  rw [average_window1 hx hq c hw' hp, ← energy_eq hq c hw' hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ window (4 * X) q c w, (Real.log X ^ 4 / T + T * ‖average X q c w p z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (coefficient1_le hx hl hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖average X q c w p z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖average X q c w p z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((average_summable hx hq c hw' hp).sum_le_tsum
        _ (fun _ _ => sq_nonneg _)) ht.le) _

theorem bilinear1_bound {X θ T : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (ht : 0 < T)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hp : ∀ q ∈ unitModuli X θ c, ∀ w ∈ directions X θ, Kernel X q w (p q w)) :
    ∑ q ∈ unitModuli X θ c, |bilinear1 X θ q (c q)| ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T) +
      T * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directions X θ, energy X q (c q) w (p q w)) := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right (window_count hx hθ hθ' c
    (directions X θ)) (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, bilinear1_eq_lines hx, sum_mul, mul_sum, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w hw => line_cost1 hx hl ht hq' (c q) hw (hp q hq w hw))

theorem second_estimate1 {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X => secondSum1 X θ := by
  intro j
  let m := 68 + (j + 1)
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large (192 * 2 ^ 64 + 1), energy_saving hθ hθ' (m + (j + 1))] with X hx hl hl' he
  intro c
  obtain ⟨p, hp, he⟩ := he c
  have hlog := Real.log_pos hx
  have hl1 : 1 ≤ Real.log X := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hx' : 0 < X := by linarith
  have hu : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hu' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  simp_rw [secondSum1_eq_bilinear1 hx.le]
  refine (bilinear1_bound hx.le hl1 (by positivity : 0 < Real.log X ^ m) hθ hθ' c p hp).trans ?_
  calc
    _ ≤ 192 * X * (2 * Real.log X) ^ 64 * (Real.log X ^ 4 / Real.log X ^ m) +
        Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by gcongr
    _ = (192 * 2 ^ 64 + 1) * (X / Real.log X ^ (j + 1)) := by
      rw [pow_add _ m, show Real.log X ^ m = Real.log X ^ 68 * Real.log X ^ (j + 1) from pow_add _ _ _,
        mul_pow]
      field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12FiPrimes_aux
