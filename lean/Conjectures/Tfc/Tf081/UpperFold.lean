import Conjectures.Tfc.Tf081.UpperCore

/- Adapted from Tf082SmoothTests.GroundProfile and Estimates.
   The interaction order is k*e^2, while the perturbed exponents still use e. -/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace TF081
open TF082 TfcTf000.AlphaZero
open TF082.Seq (hiNear hiFar caps excess)
open TF086transfer (μ near near_nn near_meas far far_eq far_int H_iff adm_iff Espace)
open TF082Q (profile)

set_option maxHeartbeats 1000000 in
theorem upperFold {a b t r : ℝ} {k e s : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (ha : 0 < a) (hk : Tendsto k atTop (𝓝 r))
    (he : Tendsto e atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (hd : data a b k e s u y)
    (hmb : ∃ C, ∀ j, M (profile e u y j) ≤ C)
    (heb : ∃ D, ∀ j, (∫ z, hiNear (k j * e j^2) (profile e u y j) z ∂μ) ≤ D)
    (hem : Tendsto (fun j => excess (e j) (s j) (profile e u y j)) atTop (𝓝 1))
    (hp : ∀ j, caps (e j) (s j) (profile e u y j))
    (hw : ∀ j, scaled k e s u y j + log (den (k j) (e j) (s j) (profile e u y j))/(k j*e j^2) ≤
      (kernelMassFactor 3 (k j*e j^2)-1)/(k j*e j^2) +
        ((∫ z, hiFar (k j * e j^2) (profile e u y j) z ∂μ) -
        (∫ z, hiNear (k j * e j^2) (profile e u y j) z ∂μ)/2)/σ)
    (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ valid f ∧ decreasing f ∧
      Tendsto (fun n => eLpNorm (fun x => profile e u y (sub (j n)) x - f x)
        (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => profile e u y (sub (j n)) x) atTop (𝓝 (f x))) ∧
      (∀ z : ℝ, TF082Q.F (t/r) f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) < z) ∧
      (∀ z : ℝ, TF082Q.J f < z → ∀ᶠ n in atTop, scaled k e s u y (sub (j n)) +
        Real.log (den (k (sub (j n))) (e (sub (j n))) (s (sub (j n))) (profile e u y (sub (j n)))) /
        (k (sub (j n)) * (e (sub (j n)))^2) < z) := by
  have ht : 0 < t := ha.trans_le (ge_of_tendsto' hs fun n => (hd n).2.2.2.2.1)
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (ge_of_tendsto' hk fun n => (hd n).1)
  obtain ⟨C,hC⟩ := hmb
  obtain ⟨D,hD⟩ := heb
  obtain ⟨j,f,hj,hf,hdec,hstrong,hl,hn⟩ := profile_compact ha hd he hC hD hsub
  refine ⟨j,f,hj,hf,hdec,hstrong,hl,?_⟩
  let i := fun n => sub (j n)
  have hi : StrictMono i := hsub.comp hj
  let c := min 1 a
  have hc : 0 < c := lt_min zero_lt_one ha
  have he' : Tendsto (fun n => e (i n)) atTop (𝓝 0) := he.comp hi.tendsto_atTop
  have hs' : Tendsto (fun n => s (i n)) atTop (𝓝 t) := hs.comp hi.tendsto_atTop
  have hk' : Tendsto (fun n => k (i n)) atTop (𝓝 r) := hk.comp hi.tendsto_atTop
  have hp' (n : ℕ) : 0 < e (i n) := (hd (i n)).2.2.1
  have hsp (n : ℕ) : c ≤ s (i n) := (min_le_right _ _).trans (hd (i n)).2.2.2.2.1
  have hF (n : ℕ) := (profile_regular ha hd (i n)).1
  have hR (n : ℕ) := profile_decreasing ha hd (i n)
  have hcap (n : ℕ) := hp (i n)
  have hfar (n : ℕ) := (profile_identity ha hd (i n)).2.1
  have hm : Tendsto (fun n => excess (e (i n)) (s (i n)) (profile e u y (i n)))
      atTop (𝓝 1) := hem.comp hi.tendsto_atTop
  have hkl (n : ℕ) : 1/2 ≤ k (i n) := (hd (i n)).1
  have hku (n : ℕ) : k (i n) ≤ 2 := (hd (i n)).2.1
  have hfar' := farPass (k:=fun n => k (i n)) hkl hku hc (min_le_left _ _) he' hp'
    hsp hF hR hf hcap hfar (fun n => hC (i n)) hl hm
  have hd' := denLower hr ht hk' he' hs' hp' hF hf hcap hl hm
  have hα : Tendsto (fun n => k (i n) * e (i n)^2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨order_limit he' hkl hku,
      .of_forall fun n => (order_small (hkl n) (hku n) (hp' n) (hd (i n)).2.2.2.1).1⟩
  have hjt : Tendsto (fun n => (kernelMassFactor 3 (k (i n)*e (i n)^2)-1) /
      (k (i n)*e (i n)^2)) atTop (𝓝 TF082Q.κ) := by
    rw [← TF082Q.first_eq]
    exact (kernelMassFactor_first_order (by decide : 1 ≤ 3)).comp hα
  exact upperCore (W:=fun n => scaled k e s u y (i n)) hf hjt hn hfar' hd'
    (fun n => hw (i n))
end TF081
