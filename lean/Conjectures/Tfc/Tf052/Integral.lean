import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf052.Prior45Recover
import Conjectures.Tfc.Tf042.Obstruction
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

def Penalty (m A t : ℝ) (f : Profile N) (x : TfcTf000.Space N) :=
  A*|f x|^m + t*ent (f x)

lemma penaltyInt (hm : 0 < m) (ht : Proper t f) (hf : MemLp f (ENNReal.ofReal m) volume) (A : ℝ) :
    Integrable (Penalty m A t f) volume ∧
    (∫ x, Penalty m A t f x) = A*localLq m f+t*entropy f := by
  have hi : Integrable (fun x => |f x|^m) volume := finite_power_integrable hm hf
  have hj : Integrable (fun x => t*ent (f x)) volume := by
    by_cases h : t = 0
    · simp [h]
    exact (ht h).const_mul _
  refine ⟨(hi.const_mul A).add hj, ?_⟩
  unfold Penalty
  rw [integral_add (hi.const_mul A) hj,integral_const_mul,integral_const_mul]
  rfl

lemma integrateGap (hm : 1 < m) (hA : 0 ≤ A-t*K)
    (hf : MemLp f (ENNReal.ofReal m) volume) (hg : MemLp g (ENNReal.ofReal m) volume)
    (nf : NonnegativeAE f) (ng : NonnegativeAE g)
    (pf : Proper t f) (pg : Proper t g)
    (mf : localLq m f = 1) (mg : localLq m g = 1)
    (hR : AEMeasurable R volume)
    (hfg : ∀ᵐ x ∂volume, 0 < R x ∧ f x ≤ R x ∧ g x ≤ R x)
    (hs : ∀ a b r : ℝ, 0 ≤ a → 0 ≤ b → 0 < r → a ≤ r → b ≤ r →
      (A-t*K)*m*(m-1)*r^(m-2)*(a-b)^2/8 ≤
      A*((a^m+b^m)/2-((a+b)/2)^m)+t*((ent a+ent b)/2-ent ((a+b)/2))) :
    let w := fun x=> (f x+g x)/2
    let D := (A-t*K)*m*(m-1)/2
    MemLp w (ENNReal.ofReal m) volume → Proper t w →
    Integrable (fun x => D*R x^(m-2)*(f x-g x)^2) volume ∧
      (∫ x, D*R x^(m-2)*(f x-g x)^2) ≤
      4*(A*(1-localLq m w)+t*((entropy f+entropy g)/2-entropy w)) := by
  intro w D hw pw
  have hm0 := zero_lt_one.trans hm
  obtain ⟨iF,eF⟩ := penaltyInt hm0 pf hf A
  obtain ⟨iG,eG⟩ := penaltyInt hm0 pg hg A
  obtain ⟨iW,eW⟩ := penaltyInt hm0 pw hw A
  let B := fun x => 4*((Penalty m A t f x+Penalty m A t g x)/2-Penalty m A t w x)
  have ib : Integrable B volume := (((iF.add iG).div_const 2).sub iW).const_mul _
  let d := fun x => D*R x^(m-2)*(f x-g x)^2
  have le : ∀ᵐ x ∂volume, 0 ≤ d x ∧ d x ≤ B x := by
    filter_upwards [nf,ng,hfg] with x hx hy hr
    obtain ⟨hr,ha,hb⟩ := hr
    constructor
    · unfold d D
      have := sub_pos.mpr hm
      positivity
    · unfold d D B Penalty w
      rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (by positivity : 0 ≤ (f x+g x)/2)]
      linarith only [hs _ _ _ hx hy hr ha hb]
  have id' : Integrable d volume := by
    refine ib.mono' ?_ ?_
    · exact ((aemeasurable_const.mul (hR.pow_const _)).mul
        ((hf.aemeasurable.sub hg.aemeasurable).pow_const _)).aestronglyMeasurable
    filter_upwards [le] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨id', (integral_mono_ae id' ib (le.mono fun _ h => h.2)).trans_eq ?_⟩
  unfold B
  have iz : Integrable (fun x => (Penalty m A t f x+Penalty m A t g x)/2) volume :=
    (iF.add iG).div_const _
  rw [integral_const_mul, integral_sub iz iW,integral_div,
    integral_add iF iG,eF,eG,eW,mf,mg]
  ring
end TF52
