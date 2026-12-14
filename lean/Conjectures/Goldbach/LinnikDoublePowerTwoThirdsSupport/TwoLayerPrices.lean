import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoWFourier
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleEnergy
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRoughPair
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserWeight
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceMass

/- TwoPairTransfer -/
section

/-! Transfer a small pairing with the von Mangoldt proxy to a spectral
comparison. Completing the square avoids any a priori energy bound for
the residual. The discrete Fourier expansion is that of TwoWFourier. -/

namespace Lin2.PairTransfer
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate Topology
noncomputable section

private theorem pointwise (a b c : ℂ) :
    ‖a‖^2 ≤ ‖b‖^2 + ‖a - c‖^2 + 2 * (conj c * (a - b)).re := by
  have h : ‖a‖^2 + ‖b - c‖^2 =
      ‖b‖^2 + ‖a - c‖^2 + 2 * (conj c * (a - b)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h

private theorem integrable_on {A : Set ℝ} (ha : A ⊆ line) {f : ℝ → ℂ}
    (hf : Continuous f) : IntegrableOn f A :=
  hf.integrableOn_Icc.mono_set (ha.trans Set.Ioc_subset_Icc_self)

private theorem compare {A : Set ℝ} (ha : A ⊆ line) (N : ℕ) {f g u : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    energy N A f ≤ energy N A g + energy N A (fun x => f x - u x) +
      4 / (N:ℝ) * ‖∫ x in A, conj (u x) * (f x - g x)‖ := by
  have hi {v : ℝ → ℂ} (h : Continuous v) : IntegrableOn (fun x => ‖v x‖^2) A :=
    (h.norm.pow 2).integrableOn_Icc.mono_set (ha.trans Set.Ioc_subset_Icc_self)
  let V (x : ℝ) := conj (u x) * (f x - g x)
  have hV : IntegrableOn V A := integrable_on ha ((continuous_star.comp hu).mul (hf.sub hg))
  have hr : IntegrableOn (fun x => (V x).re) A := hV.re
  have hd : IntegrableOn (fun x => ‖f x - u x‖ ^ 2) A := hi (hf.sub hu)
  have hsum : IntegrableOn (fun x => ‖g x‖ ^ 2 + ‖f x - u x‖ ^ 2) A := (hi hg).add hd
  have hm : (∫ x in A, (V x).re) = (∫ x in A, V x).re := integral_re hV
  have h := integral_mono (hi hf) (hsum.add (hr.const_mul 2))
    (fun x => pointwise (f x) (g x) (u x))
  simp only [Pi.add_apply] at h
  rw [integral_add hsum (hr.const_mul 2), integral_add (hi hg) hd, integral_const_mul, hm] at h
  unfold energy
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / (N:ℝ))).trans ?_
  have hz := Complex.re_le_norm (∫ x in A, V x)
  change _ ≤ _ + 4 / (N:ℝ) * ‖∫ x in A, V x‖
  rw [mul_add, mul_add, ← mul_assoc _ 2, show 2 / (N:ℝ) * 2 = 4 / N by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))

def budget (H : ℕ) (W : ℕ → ℝ) : ℝ := ∑ j ∈ range H, ‖wCoeff H W j‖

theorem budget_nonneg (H : ℕ) (W : ℕ → ℝ) : 0 ≤ budget H W :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem bound_periodic {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ}
    (hw : Function.Periodic W H) (n : ℕ) : |W n| ≤ budget H W := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, w_inversion hH hw]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul, norm_phase, mul_one, budget]

-- Same finite-sum identity as Lin2.Pole.twice_proxy in TwoPoleExpand.
private theorem proxy_norm (N : ℕ) (x : ℝ) :
    ‖sharpSum N (proxy N) x‖ ≤ ‖SΛ N x‖ := by
  have h : 2 * sharpSum N (proxy N) x = SΛ N x := by
    rw [SΛ, sharpSum, sharpSum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [proxy, ite_eq_left (mem_Icc.mp hn).2, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [← h, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

private theorem proxy_test {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (N L : ℕ) (x : ℝ) :
    ‖wave W N L (proxy N) x‖ ≤ budget H W * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖ := by
  rw [wave_eq hH hw (proxy_small _), budget, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((mul_le_of_le_one_left (norm_nonneg _) (z_bound _ _)).trans (proxy_norm N _)).trans
    (single_le_sum (f := fun i : ℕ => ‖SΛ N (x+(i:ℝ)/H)‖) (fun _ _ => norm_nonneg _) hi)

private def rough (R : Tag.Row) (N n : ℕ) : ℝ :=
  R.g N n * Trunc.sift ⌈(N:ℝ)^R.alpha⌉₊ n

private theorem rough_eq (R : Tag.Row) (N : ℕ) (x : ℝ) :
    sharpSum N (fun n => prime N n - R.residual N n) x =
      ((Real.log N / 2 : ℝ) : ℂ) * sharpSum N (rough R N) x := by
  rw [sharpSum, sharpSum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Tag.Row.residual, ite_eq_left hn, sub_sub_cancel, rough]
  push_cast
  ring

private theorem small_sub {N : ℕ} {f g : ℕ → ℝ} (hf : Small N f) (hg : Small N g) :
    Small N (fun n => f n - g n) :=
  ⟨by simp only [hf.1, hg.1, sub_zero], fun n hn => by simp only [hf.2 n hn, hg.2 n hn, sub_zero]⟩

private def test (H N L : ℕ) (W : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  wave W N L (proxy N) x * conj (z L (x + (j:ℝ)/H))

private theorem test_cont (H N L : ℕ) (W : ℕ → ℝ) (j : ℕ) :
    Continuous (test H N L W j) := by
  have hz : Continuous (z L) := by unfold z phase; fun_prop
  exact (continuous_sharpSum _ _).mul
    (continuous_star.comp (hz.comp (continuous_id'.add continuous_const)))

private theorem cross_eq (R : Tag.Row) {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ}
    (hw : Function.Periodic W H) (N L : ℕ) (x : ℝ) :
    conj (wave W N L (proxy N) x) * (wave W N L (prime N) x - wave W N L (R.residual N) x) =
      ∑ j ∈ range H, (wCoeff H W j * ((Real.log N / 2 : ℝ) : ℂ)) *
        (conj (test H N L W j x) * sharpSum N (rough R N) (x+(j:ℝ)/H)) := by
  rw [wave_sub, wave_eq hH hw (small_sub (small_prime N) (R.residual_small N)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [rough_eq, test, map_mul, starRingEnd_self_apply]
  ring

private theorem bound_cross (R : Tag.Row) {H : ℕ} (hH : 0 < H)
    {W : ℕ → ℝ} (hw : Function.Periodic W H)
    {N L : ℕ} {A : Set ℝ} (ha : A ⊆ line)
    (h : ∀ {f : ℝ → ℂ}, Continuous f →
      (∀ x ∈ A, ‖f x‖ ≤ budget H W * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
      ∀ j : ℤ, ‖∫ x in A, conj (f x) * sharpSum N (rough R N)
        (x+(j:ℝ)/H)‖ ≤ (N:ℝ) / logScale N ^ 2) :
    ‖∫ x in A, conj (wave W N L (proxy N) x) *
      (wave W N L (prime N) x - wave W N L (R.residual N) x)‖ ≤
        budget H W * (Real.log N / 2) * ((N:ℝ) / logScale N ^ 2) := by
  have hi (j : ℕ) : IntegrableOn (fun x => (wCoeff H W j * ((Real.log N / 2 : ℝ) : ℂ)) *
      (conj (test H N L W j x) * sharpSum N (rough R N) (x+(j:ℝ)/H))) A :=
    integrable_on ha (continuous_const.mul ((continuous_star.comp (test_cont _ _ _ _ _)).mul
      ((continuous_sharpSum _ _).comp (continuous_id'.add continuous_const))))
  simp only [cross_eq R hH hw]
  rw [integral_finsetSum _ (fun j _ => hi j), budget, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [integral_const_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg (div_nonneg (Real.log_natCast_nonneg N) (by norm_num))]
  have hj := h (test_cont H N L W j) (fun x _ => by
    rw [test, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (z_bound _ _)).trans
      (proxy_test hH hw N L x)) j
  rw [Int.cast_natCast] at hj
  exact mul_le_mul_of_nonneg_left hj (mul_nonneg (norm_nonneg _)
    (div_nonneg (Real.log_natCast_nonneg N) (by norm_num)))

private theorem cost_le {N : ℕ} (hn : 0 < N) (B : ℝ) (hB : 0 ≤ B) :
    4 / (N:ℝ) * (B * (Real.log N / 2) * ((N:ℝ) / logScale N ^ 2)) ≤
      (2 * B) / logScale N := by
  have hl : 0 < logScale N := zero_lt_one.trans_le (one_le_logScale hn)
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (log_le_logScale hn le_rfl) hB
  field_simp
  linarith only [hh]

private theorem scale_lim : Tendsto logScale atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  exact log_le_logScale hn le_rfl

private theorem diff_le {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ}
    (hw : Function.Periodic W H) (N L : ℕ) {A : Set ℝ} (ha : A ⊆ line) :
    energy N A (fun x => wave W N L (prime N) x - wave W N L (proxy N) x) ≤
      budget H W ^ 2 * mass N N (fun n => prime N n - proxy N n) := by
  have h := mass_weighted_le (small_sub (small_prime N) (proxy_small N)) W
    (bound_periodic hH hw) L
  rw [parseval] at h
  simp only [wave_sub]
  exact (energy_mono ha (Set.Subset.refl line) (continuous_sharpSum _ _)).trans h

end
end Lin2.PairTransfer

namespace Lin2
open Filter PairTransfer LinnikK3Outside.SteppedVariance
open scoped Topology

theorem pair_transfer (R : Tag.Row) (hR : R.Valid) (H : ℕ) (hH : 0 < H)
    (W : ℕ → ℝ) (hw : Function.Periodic W H) {r : ℝ} (hd : Digital R.alpha r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      energy N (minor H N ∩ band (len N) r) (wave W N (len N) (prime N)) ≤
        mass N (pad N (len N)) (weighted W (len N) (R.residual N)) + ε := by
  have hb := budget_nonneg H W
  have hlim := proxy_diff.const_mul (budget H W ^ 2)
  rw [mul_zero] at hlim
  have hcost := scale_lim.const_div_atTop (2 * budget H W)
  have hhalf := half_pos hε
  filter_upwards [rough_pair R hR H hH (budget H W) hb hd 2, eventually_gt_atTop (0:ℕ),
    hlim.eventually_lt_const hhalf, hcost.eventually_lt_const hhalf] with N hp hn he hc
  let A := minor H N ∩ band (len N) r
  have ha : A ⊆ line := Set.inter_subset_left.trans (minor_subset H N)
  let L := len N
  have hcross := bound_cross R hH hw (N := N) (L := L) ha hp
  have hcross' := (mul_le_mul_of_nonneg_left hcross (by positivity : (0:ℝ) ≤ 4 / (N:ℝ))).trans
    ((cost_le hn _ hb).trans hc.le)
  have hdiff := (diff_le hH hw N L ha).trans he.le
  have hg : energy N A (wave W N L (R.residual N)) ≤
      mass N (pad N L) (weighted W L (R.residual N)) := by
    rw [parseval]
    exact energy_mono ha (Set.Subset.refl line) (continuous_sharpSum _ _)
  have hcomp := PairTransfer.compare ha N (f := wave W N L (prime N))
    (g := wave W N L (R.residual N)) (u := wave W N L (proxy N))
    (continuous_sharpSum _ _) (continuous_sharpSum _ _) (continuous_sharpSum _ _)
  exact hcomp.trans ((add_le_add (add_le_add hg hdiff) hcross').trans_eq (by ring))

end Lin2

end

/- TwoLayerPricesCore -/
section

/-! A detector at a given level can be used at all smaller levels.
Combining the physical residual estimate with the Fourier comparison
costs two independent half-errors on each sufficiently full wheel. -/
namespace Lin2
open Filter

theorem Digital.mono {α β r : ℝ} (h : Digital α r) (hle : β ≤ α) : Digital β r := by
  obtain ⟨η, hη, hu, hdet⟩ := h
  refine ⟨η, hη, hu, ?_⟩
  filter_upwards [hdet, eventually_ge_atTop (1 : ℕ)] with N hN hn
  intro Z hy hZ
  exact hN Z hy (hZ.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle))

private theorem wheel_price {H : ℕ} [NeZero H] {W : ℕ → ℝ}
    (hf : Wheel.Fits H W) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      c * Wheel.joint H W (len N) + factor * Wheel.diag H W (len N) ≤
        c * 1.0272 + 0.46787625 := by
  let δ := (0.46787625 - factor * 1.35) / c
  have hδ : 0 < δ := div_pos (by linarith only [factor_le]) hc
  have hcost : c * δ = 0.46787625 - factor * 1.35 := mul_div_cancel₀ _ hc.ne'
  have hfac : 0 ≤ factor := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  filter_upwards [len_grows.eventually (hf.2.2.2.2.2 δ hδ)] with N hN
  refine (add_le_add (mul_le_mul_of_nonneg_left hN hc.le)
    (mul_le_mul_of_nonneg_left (Pole.diag_le hf (len N)) hfac)).trans ?_
  linarith only [hcost]

theorem row_price_of_mass {W : ℕ → ℝ} {R : Tag.Row} (hR : R.Valid)
    {s r : ℝ} (hl : 3 ≤ s) (hd : Digital R.alpha r) {ε : ℝ} (he : 0 < ε)
    (hm : Uniform W (fun H _ N =>
      mass N (pad N (len N)) (weighted W (len N) (R.residual N)) ≤
        R.cost * (Rosser.cost R.alpha s * Wheel.joint H W (len N) +
          factor * Wheel.diag H W (len N)) + ε/2)) :
    Uniform W (fun H _ N =>
      energy N (minor H N ∩ band (len N) r) (wave W N (len N) (prime N)) ≤
        R.cost * (Rosser.cost R.alpha s * 1.0272 + 0.46787625) + ε) := by
  obtain ⟨Y, hY⟩ := hm
  refine ⟨Y, ?_⟩
  intro H _ hf hfull
  have hc : 0 < Rosser.cost R.alpha s :=
    mul_pos (lt_max_of_lt_left (by norm_num)) (Rosser.price_pos hl)
  filter_upwards [hY H hf hfull, pair_transfer R hR H (NeZero.pos H) W hf.1 hd (ε/2)
    (half_pos he), wheel_price hf hc] with N hm ht hw
  have h := mul_le_mul_of_nonneg_left hw R.cost_nonneg
  exact ht.trans ((add_le_add_left (hm.trans (add_le_add_left h _)) _).trans_eq
    (by rw [add_assoc, add_halves]))

end Lin2

end

/- TwoLayerPrices -/
section

/-! The normalized price of a fixed row on its minor-arc band. -/
namespace Lin2

theorem row_price {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {R : Tag.Row} (hR : R.Valid)
    {s r : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) (hd : Digital R.alpha r) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H _ N =>
      energy N (minor H N ∩ band (len N) r) (wave W N (len N) (prime N)) ≤
        R.cost * (Rosser.cost R.alpha s * 1.0272 + 0.46787625) + ε) :=
  row_price_of_mass hR hl hd he (Source.residual_mass hW hR hl hs (half_pos he))

end Lin2

end
