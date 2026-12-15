import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing

noncomputable section
namespace Fermat529.HalfPlane
open NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.EmberEdisonNumberTheory
open scoped Classical

theorem completed_ne {K : Type} [Field K] [NumberField K] (ψ : CFT.Hecke K)
    {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (he : ∀ z : ℂ, (ψ = 1 → z ≠ 0 ∧ z ≠ 1) → H z =
      (if ψ = 1 then z * (z-1) else 1) * ((Complex.ofReal |(NumberField.discr K : ℝ)| : ℂ) ^ (z/2)) *
        Thesis.Z ψ.standard ψ z) (z : ℂ) (hz : 1/2 < z.re) : H z ≠ 0 := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  let d : ℂ := Complex.ofReal |(NumberField.discr K : ℝ)|
  have nd : d ≠ 0 := Complex.ofReal_ne_zero.mpr
    (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have dp : d ^ (z/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl nd)
  by_cases hp : z ≠ 1 ∨ ψ ≠ 1
  · have nz : z ≠ 0 := by rintro rfl; norm_num at hz
    have hL := OaiHeckeRightHalfFromOpenStrip OaiErhHeckeOpenStripNonvanishing K ψ ∅ z hz hp
    rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne (by linarith : 0 < z.re))] at hL
    rw [he z (fun h => ⟨nz, hp.resolve_right (not_not.mpr h)⟩)]
    refine mul_ne_zero (mul_ne_zero ?_ dp) (right_ne_zero_of_mul hL)
    split
    · next h => exact mul_ne_zero nz (sub_ne_zero.mpr (hp.resolve_right (not_not.mpr h)))
    · exact one_ne_zero
  push Not at hp
  obtain ⟨rfl,rfl⟩ := hp
  obtain ⟨g,hg⟩ := exists_of_trivialL K
  let ψ : CFT.Hecke K := 1
  have heq : (fun w => H w * ψ.invArch w) =ᶠ[𝓝[≠] (1:ℂ)]
      (fun w => w * d ^ (w/2) * g w) := by
    have ht : ∀ᶠ w : ℂ in 𝓝 1, 0 < w.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht, self_mem_nhdsWithin] with w hw hw'
    have hw1 : w ≠ 1 := hw'
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hval : g w / (w-1) = ψ.invArch w * Thesis.Z ψ.standard ψ w :=
      (congrFun hg.meromorphicZeta_eq_L w).trans (ψ.L_eq_arch_mul_Z (ψ.invArch_ne hw))
    rw [he w (fun _ => ⟨hw0,hw1⟩),ite_eq_left rfl]
    change w * (w-1) * d ^ (w/2) * Thesis.Z ψ.standard ψ w * ψ.invArch w = _
    rw [(div_eq_iff (sub_ne_zero.mpr hw1)).mp hval]
    ring
  have hcp : ContinuousAt (fun w : ℂ => d ^ (w/2)) 1 :=
    (((hasDerivAt_id' (1:ℂ)).div_const 2).const_cpow (Or.inl nd)).continuousAt
  have hl := ((hd 1).continuousAt.mul (ψ.analyticAt_invArch 1).continuousAt).continuousWithinAt
    (s := ({1}ᶜ : Set ℂ))
  have hr := ((continuousAt_id.mul hcp).mul (hg.entire 1).continuousAt).continuousWithinAt
    (s := ({1}ᶜ : Set ℂ))
  have h1 : H 1 * ψ.invArch 1 = 1 * d ^ ((1:ℂ)/2) * g 1 :=
    tendsto_nhds_unique_of_eventuallyEq hl hr heq
  apply left_ne_zero_of_mul (b := ψ.invArch 1)
  rw [h1,one_mul]
  exact mul_ne_zero dp hg.one_ne_zero

end Fermat529.HalfPlane
end
