import Conjectures.Tfc.Tf052.Prior45Sec
import Conjectures.Tfc.Tf052.Prior45Recover
noncomputable section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 Dot042
namespace TF45
variable {N : ℕ} {m : ℝ} {f g h : Profile N}

theorem collisionTest (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : maxer (offset N) m g)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hq : ∀ᵐ x ∂volume, 0 < g x)
    (hd : Domain m h) (h1 : massL2 h = 1) {t : ℝ} (ht : 0 < t)
    (he : ∀ x, t*h x=f x-g x) (C : ℝ) :
    let L := m/((N:ℝ)*(2-m))
    Test 0 (L*(C+1)-criticalForm f) (fun x => L*(secPower (m-1) (f x) (g x)+C)) h := by
  intro L
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hm' := zero_lt_one.trans hm
  let s := fun x => secPower (m-1) (f x) (g x)
  have hi : Integrable (fun x => s x*h x^2) volume := by
    have hh := secInt hm (domain_max hn hm' hu hf).2.lm (domain_max hn hm' hu hg).2.lm hp hq
    apply (hh.div_const (t^2)).congr
    filter_upwards with x
    unfold s
    rw [←he x,mul_pow]
    field_simp
  have hh := hd.l2.integrable_sq
  have hm2 : (∫ x, h x^2) = 1 := by simpa only [massL2,lebesgue,sq_abs] using h1
  have heq : (fun x => L*(s x+C)*h x^2) = (fun x => L*(s x*h x^2+C*h x^2)) := by
    ext x; ring
  refine ⟨le_rfl,hn0,hd.l2,?_,?_,fun _ => ⟨hd.near,?_⟩,fun a => (lt_irrefl _ a).elim⟩
  · exact h1
  · rw [heq]
    exact (hi.add (hh.const_mul C)).const_mul L
  have hl := linear_eq hn hm hu hf hg hd hd ht he
  have hmixed : mixed h h = criticalForm h := by
    unfold mixed
    rw [show h+h = (fun x => 2*h x) by ext x; simp [two_mul],energy_scale hn hm' hu hd]
    ring
  have hdot : dot h h = 1 := by simpa only [dot, sq] using hm2
  have heq' : dot (fun x => coef m (f x) (g x)*h x) h =
      m/(2-m)*((∫ x, s x*h x^2) - 1) := by
    rw [← hm2,← integral_sub hi hh,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold coef s
    ring
  rw [hmixed,hdot,heq',mul_one] at hl
  rw [heq,integral_const_mul, integral_add hi (hh.const_mul C),integral_const_mul,hm2]
  have he' : (N:ℝ) * L = m/(2-m) := by
    unfold L; field_simp
  rw [←he'] at hl
  apply le_of_mul_le_mul_left _ hn0
  linarith
end TF45
