import Conjectures.Tfc.Tf052.Integral
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

variable {d : Profile N} {D C s E : ℝ}

lemma makeTest (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hd : Dot042.Domain m d) (nd : massL2 d = 1) (hs : 0 < s)
    (he : ∀ x, s*d x=f x-g x)
    (hi : Integrable (fun x => D*R x^(m-2)*(f x-g x)^2) volume)
    (hl : (∫ x, D*R x^(m-2)*(f x-g x)^2) ≤ criticalForm (f-g)-E*massL2 (f-g)) (C : ℝ) :
    Test 0 (D*C-E) (fun x=>D*(R x^(m-2)+C)) d := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have eq : (fun x => D*R x^(m-2)*(f x-g x)^2) =
      (fun x => s^2*(D*R x^(m-2)*d x^2)) := by
    ext x
    rw [← he]
    ring
  have eq' : f-g = P2Mass.amplitude s d := funext fun x => (he x).symm
  rw [eq] at hi hl
  rw [integral_const_mul, eq',P2Mass.massL2_amplitude,nd,
    show P2Mass.amplitude s d = fun x => s*d x from rfl,Dot042.energy_scale hn hm hu hd] at hl
  have hl' : (∫ x,D*R x^(m-2)*d x^2) ≤ criticalForm d-E := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    linarith
  have hi' : Integrable (fun x => D*R x^(m-2)*d x^2) volume := by
    apply (hi.div_const (s^2)).congr
    filter_upwards with x
    field_simp
  have nd' : (∫ x,d x^2)=1 := by simpa only [massL2,lebesgue,sq_abs] using nd
  have hv : (fun x => D*(R x^(m-2)+C)*d x^2) =
      (fun x => D*R x^(m-2)*d x^2+D*C*d x^2) := by ext; ring
  refine ⟨le_rfl,hn',hd.l2,nd,?_,fun _ => ⟨hd.near,?_⟩,fun a => (lt_irrefl _ a).elim⟩
  · rw [hv]
    exact hi'.add (hd.l2.integrable_sq.const_mul _)
  rw [hv, integral_add hi' (hd.l2.integrable_sq.const_mul _), integral_const_mul,nd']
  linarith

def coeff (p t K : ℝ) (f g : Profile N) :=
  (1-massL2 (f-g)/4)*liftA N p t-t*K

def strength (p t K : ℝ) (f g : Profile N) :=
  coeff p t K f g*(2/p)*(2/p-1)/2

end TF52
