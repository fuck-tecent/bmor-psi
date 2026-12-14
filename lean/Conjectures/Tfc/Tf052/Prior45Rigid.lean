import Conjectures.Tfc.Tf052.Prior45Tangent
import Conjectures.Tfc.Tf052.Prior45Plateau
import Conjectures.Tfc.Tf052.Prior45Low
import Conjectures.Tfc.Tf052.Prior45Gap

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042

namespace TF45
variable {N : ℕ} {m : ℝ} {f g : Profile N}

theorem noMode (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (h : HasMode f (jac m f)) : False := by
  obtain ⟨w,hw,h1,ho,hd,hnear,hi,he⟩ := h
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  obtain ⟨hw',hl,ht⟩ := tangent hn hm hu hf (hs.mono hp) hw hnear hi hd
  obtain ⟨hg,hf'⟩ := domain_max hn (zero_lt_one.trans hm) hu hf
  have hz := oneZero hn hm hu hf (h:=w) (hf'.l2.integrable_mul hw)
    (test_int hm hf' hw' hg.1.nonnegative) hd (ht (le_antisymm hl he)).1 ho
  have hzero : (fun x => |w x|^2) =ᵐ[volume] 0 := by
    filter_upwards [hz] with x hx
    simp [hx]
  unfold massL2 lebesgue at h1
  rw [integral_congr_ae hzero] at h1
  simp at h1

theorem jacCross (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : Domain m g) (hd : dot f g = 0)
    (ht : testPair m f g = 0) : (∫ x, jac m f x*f x*g x) = 0 := by
  obtain ⟨hg',hf'⟩ := domain_max hn (zero_lt_one.trans hm) hu hf
  have hi : Integrable (fun x => f x*g x) volume := hf'.l2.integrable_mul hg.l2
  have hj := test_int hm hf' hg hg'.1.nonnegative
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  calc
    _ = ∫ x, (criticalForm f-lam N m)*(f x*g x) +
        lam N m*(m-1)*(f x^(m-1)*g x) := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      rw [show f x^(m-1) = f x^(m-2)*f x by
        rw [← Real.rpow_add_one (hp x hx).ne',show m-2+1=m-1 by ring]]
      unfold jac
      ring
    _ = 0 := by
      unfold dot at hd
      unfold testPair at ht
      rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
        integral_const_mul,hd,ht,mul_zero,mul_zero,add_zero]

theorem jacSelfInt (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) : Integrable (fun x => jac m f x*f x^2) volume := by
  obtain ⟨_,hs,hp,_⟩ := noPlateau hn hm hu hf
  have hm0 := zero_lt_one.trans hm
  have hf' := (domain_max hn hm0 hu hf).2
  apply jacInt hf'.l2
  apply (finite_power_integrable hm0 hf'.lm).congr
  filter_upwards [hs] with x hx
  have he := hp x hx
  simp only [absPow,abs_of_pos he,rpow_sub he,rpow_two,div_mul_cancel₀ _ (sq_pos_of_pos he).ne']

end TF45
