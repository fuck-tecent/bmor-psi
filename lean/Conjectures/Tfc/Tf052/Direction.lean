import Conjectures.Tfc.Tf052.Orth
import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf042.Obstruction
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

open Dot042

theorem direction (hf : Champion p t f) (hg : Champion p t g) (hne : ¬ g =ᵐ[volume] f) :
    ∃ (d : Profile N) (s : ℝ), Domain (2/p) d ∧ massL2 d=1 ∧ 0<s ∧
      (∀ x, s*d x=f x-g x) ∧ ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, d x=F ‖x‖ := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have dg : Domain (2/p) g := ⟨hg.lm,hg.l2,hg.near⟩
  have hpos : 0 < massL2 (f-g) := by
    refine lt_of_le_of_ne (massL2_nonneg _) ?_
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg |(f-g) x|)
      (sq_int (df.sub dg).l2)).mp he.symm
    apply hne
    filter_upwards [he'] with x hx
    exact (sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm
  let r := Real.sqrt (massL2 (f-g))
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  refine ⟨P2Mass.amplitude r⁻¹ (f-g),r,(df.sub dg).scale _,?_,hr,fun x =>
    mul_inv_cancel_left₀ hr.ne' _,?_⟩
  · rw [P2Mass.massL2_amplitude,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  obtain ⟨F,_,hF⟩ := hf.center
  obtain ⟨G,_,hG⟩ := hg.center
  refine ⟨fun y => r⁻¹*(F y-G y),?_⟩
  filter_upwards [hF,hG] with x hx hy
  change r⁻¹*(f x-g x)=_
  rw [hx,hy]


variable {f g d : ℕ → Profile N} {u h : Profile N} {t s : ℕ → ℝ}

lemma restrictStrong (hf : Strong f u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Strong (f ∘ φ) u :=
  ⟨hf.mem,hf.unit,hf.lim.comp hφ.tendsto_atTop,hf.point.mono fun _ hx => hx.comp hφ.tendsto_atTop⟩

lemma radial (hd : Strong d h)
    (hr : ∀ i, ∃ F : ℝ → ℝ, ∀ᵐ x ∂volume, d i x = F ‖x‖) :
    ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ := by
  choose F e using hr
  refine ⟨fun r => limUnder atTop (fun i => F i r),?_⟩
  filter_upwards [hd.point, ae_all_iff.mpr e] with x hx ex
  exact (hx.congr' (Eventually.of_forall ex)).limUnder_eq.symm
end TF52
