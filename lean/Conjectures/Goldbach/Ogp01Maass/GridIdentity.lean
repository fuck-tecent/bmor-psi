import Conjectures.Goldbach.Ogp01Maass.CircleIdentity
import Conjectures.Goldbach.Anon01Shift.Modular

noncomputable section
namespace MaassReduction.Harcos

open MaassMode Finset
open scoped ComplexConjugate

def gridSample (a : ℕ → ℂ) (T p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) (q m : ℕ) : ℂ :=
  DeltaShift.phase q (-b*m) * (packet a T r W (-(m:ℝ)/q) * conj (packet a T p G (-(m:ℝ)/q)))

theorem grid_phase (j : ℤ) (q m : ℕ) :
    DeltaShift.phase q (j*m) = e ((j:ℝ) * (-(m:ℝ)/q)) := by
  rw [DeltaShift.phase, e]
  push_cast
  congr 1
  ring

-- The spectrum and fiber decomposition adapt DeltaShift.coeff_eval
-- from Conjectures.Goldbach.Anon01Shift.Fourier by lovelytoady.
theorem grid_identity (a : ℕ → ℂ) (T p r : ℕ) (b : ℤ) (W G : ℝ → ℝ) (D : ℕ)
    (hs : (r+p)*T + b.natAbs ≤ D) :
    ∃ c : ℤ → ℂ, (∫ x in (0:ℝ)..1, e (-(b:ℝ)*x) *
      (packet a T r W x * conj (packet a T p G x))) = c 0 ∧
      ∀ q : ℕ, DeltaShift.evaluate D c q = gridSample a T p r b W G q := by
  let S := Icc 1 T ×ˢ Icc 1 T
  let f := fun uv : ℕ × ℕ => (r:ℤ)*uv.1 - (p:ℤ)*uv.2 - b
  let w := fun uv : ℕ × ℕ =>
    ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))
  let c := fun j : ℤ => ∑ uv ∈ S.filter (fun uv => f uv = j), w uv
  have hm (uv : ℕ × ℕ) (huv : uv ∈ S) : f uv ∈ DeltaShift.spectrum D := by
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have hr : (r:ℤ)*uv.1 ≤ (r*T:ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left r (mem_Icc.mp hu).2
    have hp : (p:ℤ)*uv.2 ≤ (p*T:ℕ) := by
      exact_mod_cast Nat.mul_le_mul_left p (mem_Icc.mp hv).2
    have hu0 : (0:ℤ) ≤ (r:ℤ)*uv.1 := by positivity
    have hv0 : (0:ℤ) ≤ (p:ℤ)*uv.2 := by positivity
    rw [add_mul] at hs
    apply mem_Icc.mpr
    unfold f
    omega
  refine ⟨c,?_,?_⟩
  · rw [← packet_identity]
    simp only [c,S,f,w,sub_eq_zero]
  intro q
  funext m
  rw [gridSample,grid_phase,Int.cast_neg,packet_expansion,DeltaShift.evaluate]
  change _ = ∑ uv ∈ S, w uv * e ((f uv:ℝ) * (-(m:ℝ)/q))
  rw [← sum_fiberwise_of_maps_to hm (fun uv => w uv * e ((f uv:ℝ) * (-(m:ℝ)/q)))]
  refine sum_congr rfl fun j _ => ?_
  unfold c
  rw [grid_phase,sum_mul]
  refine sum_congr rfl fun uv huv => ?_
  rw [show f uv = j from (mem_filter.mp huv).2]

end MaassReduction.Harcos
end
