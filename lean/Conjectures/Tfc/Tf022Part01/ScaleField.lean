import Conjectures.Tfc.Tf022Part01.FrozenScale
import Conjectures.Tfc.Tf000.Covariance
open TfcTf000 MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
namespace CriticalScale
theorem scaled_potential (a : Parameters) (u : Profile a.N) {M l : ℝ} (hM : 0<M) (hl : 0<l)
    (x : Space a.N) :
    potential a (fun y => u (l • y)/M) x = M^(-a.p)*l^(-a.alpha)*potential a u (l • x) := by
  have he : potential a (fun y => u (l • y)/M) x = M^(-a.p)*potential a (dilate l⁻¹ u) x := by
    unfold potential
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [absPow,dilate,inv_inv,abs_div,abs_of_pos hM,
      Real.div_rpow (abs_nonneg _) hM.le,Real.rpow_neg hM.le]
    simp only [div_eq_mul_inv]
    ring
  rw [he,potential_dilate a u (inv_pos.mpr hl),inv_inv,Real.inv_rpow hl.le,Real.rpow_neg hl.le]
  ring
theorem peak_scale_field (a : Parameters) (u : Profile a.N) {M : ℝ} (hM : 0<M) (ha : 0<a.alpha) :
    let l := M^((a.q-2*a.p)/a.alpha)
    ∀ x, potential a (fun y => u (l • y)/M) x=M^(a.p-a.q)*potential a u (l • x) := by
  intro l x
  rw [scaled_potential a u hM (Real.rpow_pos_of_pos hM _)]
  have h : l^(-a.alpha)=M^(2*a.p-a.q) := by
    dsimp [l]; rw [←Real.rpow_mul hM.le]; congr 1; field_simp [ha.ne']; ring
  rw [h,←Real.rpow_add hM]
  congr 2; ring

theorem normalized_equation_scalar {p q M t V : ℝ} (hM : 0<M) (ht : 0≤t)
    (he : t+t^(q-1)=V*t^(p-1)) :
    M^(2-q)*(t/M)+(t/M)^(q-1)=(M^(p-q)*V)*(t/M)^(p-1) := by
  have h1 : M^(2-q)/M=M^(1-q) := by
    calc
      M^(2-q)/M=M^(2-q)/M^(1:ℝ) := by rw [Real.rpow_one]
      _ = M^(1-q) := by rw [←Real.rpow_sub hM]; congr 1; ring
  have h2 : (M^(q-1))⁻¹=M^(1-q) := by rw [←Real.rpow_neg hM.le]; congr 1; ring
  have h3 : M^(p-q)*(M^(p-1))⁻¹=M^(1-q) := by rw [←Real.rpow_neg hM.le,←Real.rpow_add hM]; congr 1; ring
  rw [Real.div_rpow ht hM.le,Real.div_rpow ht hM.le]
  calc
    _ = (M^(2-q)/M)*t+(M^(q-1))⁻¹*t^(q-1) := by ring
    _ = M^(1-q)*(t+t^(q-1)) := by rw [h1,h2]; ring
    _ = (M^(p-q)*(M^(p-1))⁻¹)*(V*t^(p-1)) := by rw [h3,he]
    _ = _ := by ring

theorem peak_scale_equation {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u) {M : ℝ} (hM : 0<M) :
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => u (l • x)/M
    ∀ᵐ x ∂lebesgue a.N, M^(2-a.q)*w x+(w x)^(a.q-1)=potential a w x*(w x)^(a.p-1) := by
  intro l w
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hm := quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  have hs := hu.isSolution
  filter_upwards [hm.ae hs.2.2.2,hm.ae hs.2.1] with x hx hn
  rw [peak_scale_field a u hM hu.isAdmissible.alpha_pos x]
  exact normalized_equation_scalar hM hn hx
end CriticalScale
