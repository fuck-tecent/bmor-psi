import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MomentChecks
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.AtomCorr
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Packed
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowCol1
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowCol3
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.WindowCol5

namespace AquilaSpline
namespace KernelCert

def windowRadix : ℤ := 2^256

def windowWidth : ℕ → ℕ
  | 0 => 71
  | 1 => 76
  | 2 => 84
  | 3 => 92
  | 4 => 103
  | _ => 111

def windowBias (p : ℕ) : ℤ := 2^(windowWidth p-1)

def windowDense (p k : ℕ) := match p with
  | 0 => windowCol0 k
  | 1 => windowCol1 k
  | 2 => windowCol2 k
  | 3 => windowCol3 k
  | 4 => windowCol4 k
  | _ => windowCol5 k

def widenMomentStep (w d x : ℕ) : ℕ :=
  let mask := (2^(d*w)-1)*((2^16384-1)/(2^(512*d)-1))
  let lo := Nat.land x mask
  lo + Nat.shiftLeft (x-lo) (d*(256-w))

def momentBlock (p k : ℕ) : ℤ :=
  let step := widenMomentStep (windowWidth p)
  step 1 (step 2 (step 4 (step 8 (step 16 (step 32 (windowDense p k))))))

def windowValue (p j : ℕ) : ℤ := cumMoment (min 2049 (2081-j)) p

def windowBlockTest (p k : ℕ) : Bool :=
  let f := fun i ↦ windowValue p (64*k+i) + windowBias p
  (momentBlock p k == signedPack windowRadix f 64 0) &&
    (List.range 64).all (fun i ↦ decide (0 ≤ f i ∧ f i < windowRadix))

theorem windowBlock_verified {p k : ℕ} (h : windowBlockTest p k = true) :
    momentBlock p k = Packed.pack windowRadix 64 (fun i ↦ windowValue p (64*k+i)+windowBias p) ∧
    ∀ i < 64, 0 ≤ windowValue p (64*k+i)+windowBias p ∧ windowValue p (64*k+i)+windowBias p < windowRadix := by
  rw [windowBlockTest,Bool.and_eq_true] at h
  refine ⟨?_,?_⟩
  · rw [beq_iff_eq.mp h.1,signedPack_zero]
    rfl
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

end KernelCert
end AquilaSpline
