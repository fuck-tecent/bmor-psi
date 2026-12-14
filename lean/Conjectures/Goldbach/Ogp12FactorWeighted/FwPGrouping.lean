import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSpectral

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

variable {ι κ β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

lemma fold {A : Type} [AddCommMonoid A]
    (I : Finset ι) (J : Finset κ) (u : ι → β) (v : κ → γ) (W : ι → κ → A) :
    (∑ i ∈ I, ∑ j ∈ J, W i j) =
      ∑ x, ∑ y, ∑ i ∈ I with u i = x, ∑ j ∈ J with v j = y, W i j := by
  rw [← sum_fiberwise I u]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := univ)]
  simp_rw [sum_fiberwise]

lemma separated (I : Finset ι) (J : Finset κ) (u : ι → β) (v : κ → γ)
    (W : β → γ → ℂ) (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, f i * g j * W (u i) (v j)) =
      ∑ x, (∑ i ∈ I with u i = x, f i) * ∑ y, W x y * (∑ j ∈ J with v j = y, g j) := by
  rw [fold I J u v]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
  ring

def Fib (I : Finset ι) (u : ι → β) (H : ℝ) : Prop :=
  ∀ x, ((I.filter (fun i => u i = x)).card : ℝ) ≤ H

lemma fiber_bound (I : Finset ι) (u : ι → β) (f : ι → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1)
    {H : ℝ} (hu : Fib I u H) (x : β) : ‖∑ i ∈ I with u i = x, f i‖ ≤ H := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (s := I.filter fun i => u i = x)
    (f := fun i => ‖f i‖) (g := fun _ => (1:ℝ)) fun i hi => hf i (mem_filter.mp hi).1) ?_
  simpa using hu x

lemma lifted {p : ℕ} [Fact p.Prime] {C H : ℝ} (hC : 0 ≤ C) (hs : Spec C) (hp : 2 < p)
    (hH : 0 ≤ H) (a : ZMod p) (ha : a ≠ 0) (I : Finset ι) (J : Finset κ)
    (u : ι → V p) (v : κ → V p) (f : ι → ℂ) (g : κ → ℂ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ j ∈ J, ‖g j‖ ≤ 1) (hu : Fib I u H) (hv : Fib J v H) :
    ‖∑ i ∈ I, ∑ j ∈ J, f i * g j * hit a (u i) (v j)‖ ≤
      H^2 * (p : ℝ)^3 * (C * (p : ℝ)^(-(1:ℝ)/8)) := by
  rw [separated]
  exact bilinear hC hs hp hH a ha _ _ (fiber_bound I u f hf hu) (fiber_bound J v g hg hv)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
