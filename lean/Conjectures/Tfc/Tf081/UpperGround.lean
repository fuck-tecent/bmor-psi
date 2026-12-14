import Conjectures.Tfc.Tf081.DataRegular

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TfcTf000.AlphaZero
open TF082.Seq (hi_compact exact_interact hiNear hiFar)
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

lemma order_small {k e : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e<1/2) :
    0 < k*e^2 ∧ k*e^2 < 1 := by
  have h := mul_le_mul_of_nonneg_right hk' (sq_nonneg e)
  exact ⟨mul_pos (by linarith) (pow_pos he 2), by nlinarith⟩

lemma order_limit {k e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hk : ∀ n, 1/2 ≤ k n) (hk' : ∀ n, k n ≤ 2) :
    Tendsto (fun n => k n * e n^2) atTop (𝓝 0) := by
  have h : Tendsto (fun n => 2 * e n^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (he.pow 2).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => mul_nonneg (by linarith [hk n]) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg _))

set_option maxHeartbeats 600000 in
theorem profile_identity {a b : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) :
    Integrable (hiNear (k j * e j ^ 2) (profile e u y j)) μ ∧
    Integrable (hiFar (k j * e j ^ 2) (profile e u y j)) μ ∧
    TF082Q.interact (k j * e j ^ 2) (profile e u y j) = kernelMassFactor 3 (k j * e j ^ 2) *
      (1 + k j * e j ^ 2 / σ * ((∫ z, hiFar (k j * e j ^ 2) (profile e u y j) z ∂μ) -
        (∫ z, hiNear (k j * e j ^ 2) (profile e u y j) z ∂μ)/2)) := by
  obtain ⟨hk,hk',he,he',hs,_,hu,_⟩ := hd j
  obtain ⟨hp,hq⟩ := density_pair hk hk' he he' (ha.trans_le hs) hu (y j)
  obtain ⟨hα,hα'⟩ := order_small hk hk' he he'
  exact exact_interact hα hα' (profile_regular ha hd j).1 hp hq

theorem profile_decreasing {a b : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (j : ℕ) : decreasing (profile e u y j) := by
  obtain ⟨g,hg,hg'⟩ := (profile_regular ha hd j).2.1
  exact ⟨g,hg.mono Ioi_subset_Ici_self,hg'⟩

theorem profile_compact {a b C D : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hd : data a b k e s u y) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ j, M (profile e u y j) ≤ C)
    (hn : ∀ j, (∫ z, hiNear (k j * e j ^ 2) (profile e u y j) z ∂μ) ≤ D)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
    Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
      (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
    (∀ r : ℝ, r < (H f).toReal → ∀ᶠ n in atTop,
      r < ∫ z, hiNear (k (sub (j n)) * e (sub (j n)) ^ 2) (profile e u y (sub (j n))) z ∂μ) := by
  have hα : Tendsto (fun n => k (sub n) * e (sub n)^2) atTop (𝓝 0) := by
    exact (order_limit he (fun n => (hd n).1) (fun n => (hd n).2.1)).comp hsub.tendsto_atTop
  exact hi_compact (F := fun n => profile e u y (sub n)) (α := fun n => k (sub n) * e (sub n)^2)
    (C := C) (D := D) hα (fun n => (profile_regular ha hd (sub n)).1)
    (fun n => profile_decreasing ha hd (sub n)) (fun n => hm (sub n))
    (fun n => (profile_identity ha hd (sub n)).1) (fun n => hn (sub n))

end TF081
