import Conjectures.Goldbach.Anon16Fermat7p11.Part7QSize
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QTests

noncomputable section
namespace F711.D0
open scoped nonZeroDivisors

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

/-- A certificate can account for nontrivial class group 2-torsion by
adding more independent tests. The tests only have to be checked on
irreducible factors of reduced pairs. -/
structure Certificate (B : Type) [CommGroup B] where
  n : ℕ
  H : Subgroup ClModTwo
  cover : ∀ I : (Ideal O)⁰, I.val.IsPrime → (154:O) ∉ I.val →
    (Ideal.absNorm I.val : ℝ) ≤ minkowski → cls2 I ∈ H
  bound : Nat.card H * 32768 ≤ 2^n
  basis : Fin n → Global K L
  test : Fin n → SC Lˣ →* B
  dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j
  vanish : ∀ i, Vanishes (test i)

variable {B : Type} [CommGroup B]

def of_principal_multiples
    (hc : ∀ I : (Ideal O)⁰, I.val.IsPrime → (154:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O))
    (basis : Fin 15 → Global K L) (test : Fin 15 → SC Lˣ →* B)
    (dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j)
    (vanish : ∀ i, Vanishes (test i)) : Certificate B where
  n := 15
  H := ⊥
  cover := by
    intro I hi hp hn
    obtain ⟨J,hJ⟩ := hc I hi hp hn
    exact Subgroup.mem_bot.mpr (class_of_principal_multiple I J hJ)
  bound := by rw [Subgroup.card_bot]; decide
  basis := basis
  test := test
  dual := dual
  vanish := vanish

theorem Certificate.trivial (c : Certificate B) (x : Global K L)
    (hx : ∀ i, c.test i x.val = 1) : x.val = 1 := by
  apply tests_zero c.basis c.test c.dual _ x hx
  rw [class_two_card c.H c.cover]
  exact c.bound

theorem Certificate.double (c : Certificate B) (P : Jac d0) : ∃ Q, P = 2 • Q := by
  apply (kernel P).mp
  obtain ⟨x,hx⟩ := image_global P
  apply Additive.toMul.injective
  rw [← hx]
  apply c.trivial
  intro i
  rw [hx]
  exact test_all _ (c.vanish i) P

theorem rankD0_of_certificate (c : Certificate B) (hg : Growth d0) (P : Jac d0) :
    Torsion P := torsion_of_growth Descent.d0_irreducible d0_degree hg c.double P

theorem rankD0_of_finite_generation (c : Certificate B) (fg : Module.Finite ℤ (Jac d0))
    (P : Jac d0) : Torsion P := Descent.torsion_of_doubling c.double P

end F711.D0
end
