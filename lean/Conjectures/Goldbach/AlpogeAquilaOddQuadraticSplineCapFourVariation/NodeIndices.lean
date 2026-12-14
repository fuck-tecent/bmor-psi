import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeHats
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramNorms
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EndpointBounds

noncomputable section

namespace AquilaSpline
namespace NodeCert

open KernelCert

def gridInt (k : ℕ) : ℤ := 32*(2:ℤ)^(k/32)*(32+(Nat.mod k 32:ℤ))

def sampleV (s : ℤ) (j : ℕ) := s*(j:ℤ)/32

def wide : ℤ := 20971520

def sampleTick (q : ℕ) (l s v : ℤ) (m : ℕ) (b : Bool) := rootTick (rawNormNum q l s v m b) (rawNormDen q b)

def capTick (l : ℤ) := curvatureTick l (sampleTick 1 l 0 0 3 true)

def fieldTick (l h s v : ℤ) (m : ℕ) :=
  sizeTick l h s v m (sampleTick 5 l s v m false) (sampleTick 1 l s v m false)
    (sampleTick 5 l s v m true) (capTick l)

def calcNone := displayTick (fieldTick wide wide wide 0 0)

def calcOne := hatTick (fun j ↦ fieldTick wide wide wide (sampleV wide j) 1)

def calcShort (k : ℕ) := shortTickCalc (gridInt k) (gridInt (k+1)) (sampleTick 1 (gridInt k) 0 0 3 true)

def sideTick (l h s : ℤ) := hatTick (fun j ↦ fieldTick l h s (sampleV s j) 2)

def calcLeft (k : ℕ) := sideTick (gridInt k) (gridInt (k+1)) (gridInt k)

def calcRight (k : ℕ) := sideTick (gridInt k) (gridInt (k+1)) (gridInt (k+1))

structure EndpointTicks : Prop where
  none : calcNone ≤ Mesh.noneTick
  one : calcOne ≤ Mesh.oneTick
  short : ∀ k : ℕ, k < 192 → calcShort k ≤ Mesh.shortTick k
  left : ∀ k : ℕ, 192 ≤ k → k < 456 → calcLeft k ≤ Mesh.leftTick k
  right : ∀ k : ℕ, 192 ≤ k → k < 456 → calcRight k ≤ Mesh.rightTick k

theorem wide_position : position wide = 5 := by norm_num [position,wide,posUnit]

theorem gridInt_position (k : ℕ) : position (gridInt k) = Mesh.gridReal k := by
  unfold gridInt position posUnit Mesh.gridReal Mesh.gridQ Mesh.gridNumber
  push_cast
  ring

theorem gridInt_positive (k : ℕ) : 0 < gridInt k := by unfold gridInt; positivity

theorem gridInt_dvd (k : ℕ) : (32:ℤ) ∣ gridInt k :=
  ⟨(2:ℤ)^(k/32)*(32+(Nat.mod k 32:ℤ)), by unfold gridInt; ring⟩

theorem sampleV_position {s : ℤ} (hd : 32 ∣ s) (j : ℕ) : position (sampleV s j) = position s*(j:ℝ)/32 := by
  have ht : (32:ℤ) ∣ s*(j:ℤ) := dvd_mul_of_dvd_left hd _
  have he : ((sampleV s j:ℤ):ℝ)*32 = (s:ℝ)*(j:ℝ) := by exact_mod_cast Int.ediv_mul_cancel ht
  unfold position
  have hj : ((sampleV s j:ℤ):ℝ) = (s:ℝ)*(j:ℝ)/32 := (eq_div_iff (by norm_num)).mpr he
  rw [hj]
  ring

theorem sampleV_nonneg {s : ℤ} (hs : 0 ≤ s) (j : ℕ) : 0 ≤ sampleV s j := by unfold sampleV; positivity

theorem tickQ_value (n : ℕ) : (Mesh.tickQ n : ℝ) = rowValue n := by
  unfold Mesh.tickQ rowValue Mesh.endpointUnit rowUnit
  push_cast
  rfl

theorem rowValue_mono {a b : ℕ} (h : a ≤ b) : rowValue a ≤ rowValue b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by exact_mod_cast rowUnit_pos.le)

end NodeCert
end AquilaSpline
