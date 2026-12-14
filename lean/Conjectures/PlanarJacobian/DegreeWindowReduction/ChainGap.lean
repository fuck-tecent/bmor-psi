import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains
import Conjectures.PlanarJacobian.DegreeWindowReduction.FaceGap

namespace DegreeWindow.Chain
open Polynomial
variable {k : Type*} [Field k] {s : State} {ρ σ : ℤ}
variable {dx dy d : ℕ} {f : k[X]}

private theorem ordinate_divisor {m j : ℕ}
    (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d)
    (hm : m ∈ f.support) (hj : j ∈ f.support) (le : m ≤ j) :
    dy ∣ dx*(j-m) := by
  obtain ⟨x,hx⟩ := grid _ hm
  obtain ⟨y,hy⟩ := grid _ hj
  rw [hr,hs] at hx hy
  have div : (dy:ℤ) ∣ (dx:ℤ)*((j-m:ℕ):ℤ) := by
    refine ⟨y-x+((s.ell:ℤ)-1)*((j:ℤ)-m), ?_⟩
    rw [Nat.cast_sub le]
    linear_combination hx - hy
  exact_mod_cast div

/-- A single-root row with a lower term must contain the penultimate
    degree. Hence no additional ramification is needed to translate it. -/
theorem single_root_gap [CharZero k] [IsAlgClosed k]
    (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (nf : f ≠ 0)
    (deg : f.natDegree = s.b) (bot : f.rootMultiplicity 0 = s.b-dy)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d)
    (one : ¬∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) : dy ∣ dx := by
  have low : ∃ j ∈ f.support, j < s.b := by
    refine ⟨f.rootMultiplicity 0, ?_, by omega⟩
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_mem_support_of_ne_zero nf
  have key : s.b-1 ∈ f.support := mem_support_iff.mpr fun h =>
    one (two_roots_of_gap deg low h)
  have top : s.b ∈ f.support := deg ▸ natDegree_mem_support_of_ne_zero nf
  have div := ordinate_divisor hr hs grid key top (Nat.sub_le _ _)
  rwa [show s.b-(s.b-1) = 1 by omega, Nat.mul_one] at div

/-- The actual lattice length is gcd(dx,dy), even after earlier
    changes of denominator. The horizontal shear does not alter the gap. -/
theorem gap_decomposition (hr : ρ = (dy:ℤ)) (hs : σ = ((s.ell:ℤ)-1)*dy-dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (nf : f ≠ 0)
    (deg : f.natDegree = s.b) (bot : f.rootMultiplicity 0 = s.b-dy)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d) :
    ∃ R : k[X], R.eval 0 ≠ 0 ∧ R.natDegree = Nat.gcd dx dy ∧
      f = X^(s.b-dy) * R.comp (X^(dy/Nat.gcd dx dy)) := by
  let n := Nat.gcd dx dy
  let gap := dy/n
  have pos : 0 < gap := by
    change 0 < dy/Nat.gcd dx dy
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left dx hy
  have mem : s.b-dy ∈ f.support := by
    rw [← bot,rootMultiplicity_eq_natTrailingDegree']
    exact natTrailingDegree_mem_support_of_ne_zero nf
  have lattice (j : ℕ) (hj : j ∈ f.support) :
      ∃ x : ℤ, (gap:ℤ)*x + (↑(1:ℕ):ℤ)*j = ((s.b-dy:ℕ):ℤ) := by
    have le := natTrailingDegree_le_of_mem_supp _ hj
    rw [← rootMultiplicity_eq_natTrailingDegree', bot] at le
    have div := reduced_denominator hy (ordinate_divisor hr hs grid mem hj le)
    rw [Nat.gcd_comm dy dx] at div
    obtain ⟨z,hz⟩ := div
    have eq : ((j-(s.b-dy):ℕ):ℤ) = (gap:ℤ)*z := by exact_mod_cast hz
    rw [Nat.cast_sub le] at eq
    refine ⟨-(z:ℤ), ?_⟩
    rw [Nat.cast_one,one_mul,mul_neg]
    omega
  obtain ⟨R,h0,shape⟩ := face_gap pos (Nat.coprime_one_right _) nf lattice
  rw [bot] at shape
  have balance := face_gap_degree nf deg shape
  have total : gap*n = dy := Nat.div_mul_cancel (Nat.gcd_dvd_right dx dy)
  exact ⟨R,h0,Nat.eq_of_mul_eq_mul_left pos (by omega : gap*R.natDegree=gap*n),shape⟩

end DegreeWindow.Chain
