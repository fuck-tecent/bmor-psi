import Conjectures.Tfc.Tf022Part01.CriticalMass
import Conjectures.Tfc.Tf000.RestorationConsumer
open TfcTf000 Filter Topology
namespace CriticalScale
theorem critical_amplitude_restoration {N α p r A B D c : ℝ} (hα : 0<α) (hN : 0<N)
    (hr : r=2*N*p/(N+α)) (hc : 0<c) (hp : 0<p) (hA : 0≤A) (hB : 0<B) (hD : 0<D) :
    Restoration.restoredEnergy N α p (c^(2:ℝ)*A/2+c^r*B/r) (c^(2*p)*D)=
      Restoration.restoredEnergy N α p (c^(2-r)*A/2+B/r) D := by
  let L := c^(2-r)*A/2+B/r
  have hr0 : 0<r := hr ▸ div_pos (by positivity) (add_pos hN hα)
  have hL : 0<L := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) hA) two_pos.le) (div_pos hB hr0)
  have hlocal : c^(2:ℝ)*A/2+c^r*B/r=c^r*L := by
    dsimp [L]
    have he : c^r*c^(2-r)=c^(2:ℝ) := by rw [←Real.rpow_add hc]; congr 1; ring
    linear_combination -(A/2)*he
  let T := Restoration.restoringRatio N α p L D
  have hratio : Restoration.restoringRatio N α p (c^r*L) (c^(2*p)*D)=c^(r-2*p)*T := by
    unfold T Restoration.restoringRatio
    rw [Real.rpow_sub hc]
    field_simp [(Real.rpow_pos_of_pos hc (2*p)).ne',(add_pos hN hα).ne',hD.ne'] <;> ring
  have hex : r+(r-2*p)*(N/α)=0 := by rw [hr]; field_simp; ring
  have hcancel : c^r*(c^(r-2*p))^(N/α)=1 := by
    rw [←Real.rpow_mul hc.le,←Real.rpow_add hc,hex,Real.rpow_zero]
  unfold Restoration.restoredEnergy
  rw [hlocal,hratio,Real.mul_rpow (Real.rpow_nonneg hc.le _) (Restoration.restoringRatio_pos hN hα hp hL hD).le]
  change _=α/(N+α)*L*T^(N/α)
  linear_combination (α/(N+α)*L*T^(N/α))*hcancel
end CriticalScale
