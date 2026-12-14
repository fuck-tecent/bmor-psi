import Conjectures.Tfc.Tf022Part01.RadialMomentBound
import Conjectures.Tfc.Tf022Part01.RieszLimitRows
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set Topology
namespace CriticalScale
theorem density_row_integrable {N : ℕ} (hn : 1≤N) {α d C : ℝ} (ha : 0<α) (han : α<N) (hd : α<d)
    (hdN : d<N) (hC : 0≤C) {f : ℕ → Profile N} {g : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (f n) (lebesgue N))
    (hb : ∀ n y, 0≤f n y ∧ f n y≤1) (ht : ∀ᶠ n in atTop, ∀ y, y≠0 → f n y≤C*‖y‖^(-d))
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*g y) (lebesgue N) := by
  obtain ⟨G,hG,hbound⟩ := row_majorant hn ha han hd hdN hC x
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ y ∂lebesgue N, y≠0 := volume.ae_ne _
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop hm (ae_of_all _ hl)
  apply hG.mono' (((rieszKernel_measurable N α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hgm)
  exact hne.mono fun y hy => le_of_tendsto ((hl y).const_mul (rieszKernel N α (x-y))).norm
    (ht.mono fun n h => hbound y hy _ (hb n y).1 (hb n y).2 (h y hy))
theorem critical_row_integrable {N : ℕ} (hn : 1≤N) {α p r : ℝ} (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr : r=2*N*p/((N:ℝ)+α)) {w : ℕ → Profile N} {b : Profile N}
    (hw : ∀ n y, 0≤w n y ∧ w n y≤1)
    (hmono : ∀ n {x y}, ‖x‖≤‖y‖ → w n y≤w n x)
    (hi : ∀ n, Integrable (absPow p (w n)) (lebesgue N))
    {B : ℝ} (hB : ∀ᶠ n in atTop, localLq r (w n)≤B)
    (hpoint : ∀ y, Tendsto (fun n => w n y) atTop (𝓝 (b y))) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N) := by
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let d := ((N:ℝ)+α)/2
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ht : 1<t := by dsimp [t]; rw [lt_div_iff₀ (add_pos hn0 ha)]; linarith
  have ht0 := zero_lt_one.trans ht
  have hpt : p*t=r := by rw [hr]; dsimp [t]; ring
  have hdt : (N:ℝ)/t=d := by dsimp [t,d]; field_simp <;> ring
  let f := fun n => absPow p (w n)
  have hnns n y : 0≤f n y := Real.rpow_nonneg (abs_nonneg _) _
  have hcap n y : f n y≤1 := by
    change |w n y|^p≤1
    rw [abs_of_nonneg (hw n y).1]
    exact Real.rpow_le_one (hw n y).1 (hw n y).2 hp.le
  have hm n {x y : Space N} (h : ‖x‖≤‖y‖) : f n y≤f n x := by
    change |w n y|^p≤|w n x|^p
    rw [abs_of_nonneg (hw n y).1,abs_of_nonneg (hw n x).1]
    exact Real.rpow_le_rpow (hw n y).1 (hmono n h) hp.le
  let C := max 0 ((B/AlphaZero.unitVolume N)^t⁻¹)
  apply density_row_integrable hn ha han (d:=d) (by dsimp [d]; linarith) (by dsimp [d]; linarith) (le_max_left 0 _ : 0≤C)
    (fun n => (hi n).aestronglyMeasurable) (fun n y => ⟨hnns n y,hcap n y⟩)
  · filter_upwards [hB] with n hnB
    have hI : Integrable (absPow t (f n)) (lebesgue N) := by
      apply (hi n).mono' ((hi n).aestronglyMeasurable.aemeasurable.abs.pow_const t).aestronglyMeasurable
      apply ae_of_all
      intro y
      change ‖|f n y|^t‖≤f n y
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hnns _ _)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (hnns n y) (hcap n y) zero_le_one ht.le
    have heq : absPow t (f n)=absPow r (w n) := by
      funext y
      change |f n y|^t=|w n y|^r
      rw [abs_of_nonneg (hnns n y)]
      change (|w n y|^p)^t=_
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    have hB' : localLq t (f n)≤B := by simpa only [localLq,heq] using (show (∫ y, absPow r (w n) y ∂lebesgue N)≤B from hnB)
    intro y hy
    have H := radial_moment_bound ht0 (hnns n) (fun h => hm n h) hI hB' hy
    rw [hdt] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro y
    exact (hpoint y).abs.rpow_const (Or.inr hp.le)
end CriticalScale
