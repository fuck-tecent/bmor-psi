import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralIntegrable
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.HatRule

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

def nodeSize (l h : ℝ) (f : RealL2) := energyGauge (spectralMap l) (localError (eps*h)) f

def nodeOp (h : ℝ) := Real.sqrt (4+localError (eps*h))

def nodeFrac (n j : ℕ) := (j:ℝ)/((n:ℝ)+1)

def innerNodes (n : ℕ) (l h s : ℝ) :=
  Mesh.hatSum n (fun j ↦ nodeSize l h (diffL (s*(j:ℝ)/((n:ℝ)+1)) (diffL s Bvec)))

def oneNodes (n : ℕ) (s : ℝ) :=
  Mesh.hatSum n (fun j ↦ nodeSize s s (diffL (s*(j:ℝ)/((n:ℝ)+1)) Bvec))

def innerLoss (n : ℕ) (h : ℝ) :=
  nodeOp h*h^2*min (2*‖B2vec‖) (variationNumber*Real.sqrt h)*Mesh.hatLoss n

def outerLoss (n : ℕ) (l h : ℝ) := nodeOp h*‖B2vec‖*(h-l)^2/8 *
  Mesh.hatSum n (fun j ↦ 1+(nodeFrac n j)^2+(1+nodeFrac n j)^2)

def twoInner (s : ℝ) := ∫ x in Ioo (0:ℝ) s, spectralSize s (stepDiff x (stepDiff s B))/x

theorem nodeError_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ localError (eps*h) := by
  unfold localError eps
  positivity

theorem nodeError_mono {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) : localError (eps*s) ≤ localError (eps*h) := by
  have he : 0 ≤ eps := by norm_num [eps]
  unfold localError
  gcongr

theorem nodeSize_nonneg (l h : ℝ) (f : RealL2) : 0 ≤ nodeSize l h f := Real.sqrt_nonneg _

theorem nodeSize_zero (l h : ℝ) : nodeSize l h 0 = 0 := by simp [nodeSize,energyGauge]

theorem nodeSize_le {h : ℝ} (hh : 0 ≤ h) (l : ℝ) (f : RealL2) : nodeSize l h f ≤ nodeOp h*‖f‖ := by
  simpa only [nodeSize,nodeOp,show (2:ℝ)^2=4 by norm_num] using energyGauge_le _ (nodeError_nonneg hh) (spectralMap_norm l) f

theorem nodeFrac_nonneg (n j : ℕ) : 0 ≤ nodeFrac n j := by unfold nodeFrac; positivity

theorem innerNodes_nonneg (n : ℕ) (l h s : ℝ) : 0 ≤ innerNodes n l h s := Mesh.hatSum_nonneg _ (fun _ ↦ nodeSize_nonneg _ _ _)

theorem outerLoss_nonneg (n : ℕ) (l h : ℝ) : 0 ≤ outerLoss n l h := by
  have hw := Mesh.hatSum_nonneg n (V := fun j ↦ 1+(nodeFrac n j)^2+(1+nodeFrac n j)^2) (fun _ ↦ by positivity)
  unfold outerLoss nodeOp
  positivity

theorem innerLoss_nonneg (n : ℕ) (h : ℝ) : 0 ≤ innerLoss n h := by
  have hv : 0 ≤ variationNumber := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have ht := Mesh.hatLoss_nonneg n
  unfold innerLoss nodeOp
  positivity

theorem twoInner_nonneg {s : ℝ} : 0 ≤ twoInner s :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ div_nonneg (Real.sqrt_nonneg _) hx.1.le))

end Fit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem quadError_add {f g p q : ℝ → E} {A B : ℝ} (hf : quadError f p A) (hg : quadError g q B) :
    quadError (fun t ↦ f t + g t) (fun t ↦ p t + q t) (A+B) := by
  intro x y
  have he : (f y+g y)-(f x+g x)-(y-x) • (p x+q x) =
      (f y-f x-(y-x) • p x) + (g y-g x-(y-x) • q x) := by rw [smul_add]; abel
  change ‖(f y+g y)-(f x+g x)-(y-x) • (p x+q x)‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (hf x y) (hg x y)).trans_eq (by ring))

theorem quadError_sub {f g p q : ℝ → E} {A B : ℝ} (hf : quadError f p A) (hg : quadError g q B) :
    quadError (fun t ↦ f t - g t) (fun t ↦ p t - q t) (A+B) := by
  intro x y
  have he : (f y-g y)-(f x-g x)-(y-x) • (p x-q x) =
      (f y-f x-(y-x) • p x) - (g y-g x-(y-x) • q x) := by rw [smul_sub]; abel
  change ‖(f y-g y)-(f x-g x)-(y-x) • (p x-q x)‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hf x y) (hg x y)).trans_eq (by ring))

theorem orbit_diff_quad {u v w : RealL2} (h₁ : orbitSlope u v) (h₂ : orbitSlope v w) (b : ℝ) :
    quadError (fun t ↦ diffL (b*t) u) (fun t ↦ -(b • translateL (b*t) v)) (b^2*‖w‖) := by
  intro x y
  have h := orbit_square_error h₁ h₂ (b*x) (b*y)
  have he : diffL (b*y) u - diffL (b*x) u - (y-x) • -(b • translateL (b*x) v) =
      -(translateL (b*y) u-translateL (b*x) u-(b*y-b*x) • translateL (b*x) v) := by
    rw [smul_neg,smul_smul,show (y-x)*b=b*y-b*x by ring]
    unfold diffL
    abel
  change ‖diffL (b*y) u - diffL (b*x) u - (y-x) • -(b • translateL (b*x) v)‖ ≤ _
  rw [he,norm_neg]
  exact h.trans_eq (by ring)

theorem orbit_double_quad {u v w : RealL2} (h₁ : orbitSlope u v) (h₂ : orbitSlope v w) (b : ℝ) :
    ∃ p : ℝ → RealL2, quadError (fun t ↦ diffL (t*b) (diffL t u)) p ((1+b^2+(1+b)^2)*‖w‖) := by
  have h := quadError_sub (quadError_add (orbit_diff_quad h₁ h₂ 1) (orbit_diff_quad h₁ h₂ b))
    (orbit_diff_quad h₁ h₂ (1+b))
  have he (t : ℝ) : diffL (1*t) u + diffL (b*t) u - diffL ((1+b)*t) u = diffL (t*b) (diffL t u) := by
    simp only [diffL,map_sub,← translateL_add,one_mul,show b*t=t*b by ring,show (1+b)*t=t*b+t by ring]
    abel
  obtain ⟨r,hr⟩ : ∃ p : ℝ → RealL2, quadError (fun t ↦ diffL (1*t) u+diffL (b*t) u-diffL ((1+b)*t) u) p
      ((1:ℝ)^2*‖w‖+b^2*‖w‖+(1+b)^2*‖w‖) := ⟨_,h⟩
  refine ⟨r,?_⟩
  simpa only [he,show (1:ℝ)^2*‖w‖+b^2*‖w‖+(1+b)^2*‖w‖=(1+b^2+(1+b)^2)*‖w‖ by ring] using hr

end AquilaSpline
