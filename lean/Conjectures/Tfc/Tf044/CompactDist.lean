import Conjectures.Tfc.Tf044.CompactWeak
import Conjectures.Tfc.Tf044.CompactAverage
noncomputable section
open MeasureTheory Metric Set
namespace TF44.Rellich

theorem dist_bound {δ ε R : ℝ} (hd : 0 < δ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (tf : ∀ z : ℝ, |z| < δ → (∫ x, (f x-f (x-z))^2) ≤ ε)
    (tg : ∀ z : ℝ, |z| < δ → (∫ x, (g x-g (x-z))^2) ≤ ε)
    (uf : (∫ x in (ball (0:ℝ) R)ᶜ,f x^2) ≤ ε)
    (ug : (∫ x in (ball (0:ℝ) R)ᶜ,g x^2) ≤ ε)
    (hc : (∫ x in ball (0:ℝ) R,(avg δ f x-avg δ g x)^2) ≤
      (volume.real (ball (0:ℝ) δ))^2 * ε) :
    (∫ x, ‖f x-g x‖^2) ≤ 13*ε := by
  let m := volume.real (ball (0:ℝ) δ)
  have hm : 0 < m := by unfold m;rw [Real.volume_real_ball hd.le];positivity
  let S := ball (0:ℝ) R
  let D (v : ℝ → ℝ) x := m*v x-avg δ v x
  obtain ⟨hf',h1⟩ := avg_error hf tf
  obtain ⟨hg',h2⟩ := avg_error hg tg
  have hI : Integrable (fun x => (f x-g x)^2) volume := (hf.sub hg).integrable_sq
  have hD : Integrable (fun x => (D f x)^2) volume := hf'.integrable_sq
  have hE : Integrable (fun x => (D g x)^2) volume := hg'.integrable_sq
  have hF : MemLp (avg δ f) 2 volume := by
    have h : MemLp (D f) 2 volume := hf'
    simpa only [D,Pi.sub_def,sub_sub_cancel] using (hf.const_mul m).sub h
  have hG : MemLp (avg δ g) 2 volume := by
    have h : MemLp (D g) 2 volume := hg'
    simpa only [D,Pi.sub_def,sub_sub_cancel] using (hg.const_mul m).sub h
  have hJ : Integrable (fun x => (avg δ f x-avg δ g x)^2) volume := (hF.sub hG).integrable_sq
  have h3 : (∫ x in S, D f x^2) ≤ m^2 * ε :=
    (setIntegral_le_integral hD (.of_forall fun _ => sq_nonneg _)).trans h1
  have h4 : (∫ x in S, D g x^2) ≤ m^2 * ε :=
    (setIntegral_le_integral hE (.of_forall fun _ => sq_nonneg _)).trans h2
  have hin : (∫ x in S, (f x-g x)^2) ≤ 9*ε := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    rw [←integral_const_mul]
    apply le_trans (b:=∫ x in S, 3*(D f x^2+D g x^2+(avg δ f x-avg δ g x)^2))
    · refine integral_mono (hI.integrableOn.const_mul _)
        (((hD.integrableOn.add hE.integrableOn).add hJ.integrableOn).const_mul _) ?_
      intro x
      have e : m*(f x-g x) = D f x-D g x+(avg δ f x-avg δ g x) := by unfold D;ring
      dsimp only
      rw [← mul_pow,e]
      nlinarith only [sq_nonneg (D f x+D g x),sq_nonneg (D f x-(avg δ f x-avg δ g x)),
        sq_nonneg (D g x+(avg δ f x-avg δ g x))]
    have hde : Integrable (fun x => D f x^2+D g x^2) (volume.restrict S) := (hD.add hE).integrableOn
    rw [integral_const_mul,integral_add hde hJ.integrableOn,
      integral_add hD.integrableOn hE.integrableOn]
    change (∫ x in S,(avg δ f x-avg δ g x)^2) ≤ m^2 * ε at hc
    linarith only [h3,h4,hc]
  have hout : (∫ x in Sᶜ, (f x-g x)^2) ≤ 4*ε := by
    apply le_trans (b:=∫ x in Sᶜ, 2*(f x^2+g x^2))
    · refine integral_mono hI.integrableOn
        ((hf.integrable_sq.integrableOn.add hg.integrable_sq.integrableOn).const_mul _) ?_
      intro x
      dsimp only
      nlinarith [sq_nonneg (f x+g x)]
    rw [integral_const_mul,integral_add hf.integrable_sq.integrableOn hg.integrable_sq.integrableOn]
    exact (mul_le_mul_of_nonneg_left (add_le_add uf ug) zero_le_two).trans_eq (by ring)
  simp only [Real.norm_eq_abs,sq_abs]
  rw [← integral_add_compl (show MeasurableSet S from measurableSet_ball) hI]
  linarith only [hin,hout]
end TF44.Rellich
