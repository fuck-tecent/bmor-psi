import Conjectures.Tfc.Tf022Part01.SphereCrossKernel
import Conjectures.Tfc.Tf022Part01.ExteriorPairIntegral
import Conjectures.Tfc.Tf000.PolarizationAlgebra
open TfcTf000 EuclideanGeometry PolarizationAlgebra
namespace CriticalScale
theorem sphere_quartet {N : ℕ} {α R : ℝ} (han : α<N) (hR : 0<R) (c : Space N)
    (f : Profile N) (x y : Space N) (hx : x≠c) (hy : y≠c) :
    let K := rieszKernel N α
    let I := inversion c R
    let F := fun a b => K (a-b)*f a*f b
    let J := fun z => ((R/dist z c)^2)^N
    F x y + J x * F (I x) y + J y * (F x (I y) + J x * F (I x) (I y)) =
      quartet (K (x-y)) ((R/dist y c)^((N:ℝ)-α)*K (x-I y))
        (f x) (kelvin ((N:ℝ)+α) c R f x) (f y) (kelvin ((N:ℝ)+α) c R f y) := by
  intro K I F J
  let a := fun z => (R/dist z c)^((N:ℝ)+α)
  let b := fun z => (R/dist z c)^((N:ℝ)-α)
  have hj (z : Space N) (hz : z≠c) : J z = a z*b z := by
    have h := div_pos hR (dist_pos.mpr hz)
    dsimp only [J,a,b]
    rw [←Real.rpow_add h,←Real.rpow_natCast ((R/dist z c)^2) N,←Real.rpow_two,←Real.rpow_mul h.le]
    congr 1; ring
  have hcan (z : Space N) (hz : z≠c) : b z * (R/dist z c)^(α-(N:ℝ))=1 := by
    dsimp only [b]
    rw [←Real.rpow_add (div_pos hR (dist_pos.mpr hz)),show (N:ℝ)-α+(α-(N:ℝ))=0 by ring,Real.rpow_zero]
  have hii : b x*b y*K (I x-I y)=K (x-y) := by
    change b x*b y*rieszKernel N α (inversion c R x-inversion c R y) = _
    rw [inversion_kernel han hR hx hy]
    calc
      _ = (b x*(R/dist x c)^(α-(N:ℝ)))*(b y*(R/dist y c)^(α-(N:ℝ)))*K (x-y) := by dsimp only [K]; ring
      _ = _ := by rw [hcan x hx,hcan y hy,one_mul,one_mul]
  have hc : b x*K (I x-y)=b y*K (x-I y) := cross_kernel_symm han hR c x y hx hy
  rw [hj x hx,hj y hy]
  change _ = quartet _ _ (f x) (a x * f (I x)) (f y) (a y * f (I y))
  unfold quartet
  dsimp only [F]
  linear_combination a x*f (I x)*f y*hc + a x*a y*f (I x)*f (I y)*hii
end CriticalScale
