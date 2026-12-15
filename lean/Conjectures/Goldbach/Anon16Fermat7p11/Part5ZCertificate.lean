import Conjectures.Goldbach.Anon16Fermat7p11.Part5XIdeal
import Conjectures.Goldbach.Anon16Fermat7p11.Part5YBound

/- The binary products and dual test argument follow the D0 builder's
Part7QTests. In the rank-one problem the tests may miss one dimension. -/
noncomputable section
namespace F711.Descent
open Polynomial
open scoped nonZeroDivisors

section
variable {n : ℕ} (basis : Fin n → D0.Global K L)

def combine (b : Fin n → Bool) : D0.Global K L :=
  ⟨∏ i, if b i then (basis i).val else 1, by
    constructor
    · rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      split
      · exact (basis i).prop.1
      · exact map_one _
    · rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      split
      · exact (basis i).prop.2
      · exact map_one _⟩

variable {B : Type} [CommGroup B] (test : Fin n → D0.SC Lˣ →* B)
  (dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j)

include dual in
theorem combine_test (i : Fin n) (b : Fin n → Bool) :
    test i (combine basis b).val = 1 ↔ b i = false := by
  change test i (∏ j, if b j then (basis j).val else 1) = 1 ↔ _
  rw [map_prod, Finset.prod_eq_single i]
  · cases hi : b i <;> simp [dual]
  · intro j _ hji
    split
    · exact (dual i j).mpr hji.symm
    · exact map_one _
  · simp

include dual in
theorem combine_injective : Function.Injective (fun b => fun i => test i (combine basis b).val) := by
  intro a b h
  funext i
  have he : a i = false ↔ b i = false := by
    rw [← combine_test basis test dual, ← combine_test basis test dual]
    exact iff_of_eq (congrArg (fun a : B => a = 1) (congrFun h i))
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr he)

include dual in
theorem rankC_of_basis (fg : Module.Finite ℤ (Jac c3))
    (hc : Nat.card (D0.ClTwo L) * 16384 ≤ 2^n)
    (ht : ∀ A V : K[X], A.Monic → IsCoprime c3 A → A ∣ c3 - V^2 →
      A.natDegree ≤ 5 → V.natDegree < A.natDegree + 1 →
      ∀ i, test i (sc (candidate A)).toMul = 1) (P Q : Jac c3) : Dependent P Q := by
  let f : D0.SC Lˣ →* (Fin n → B) := MonoidHom.pi test
  refine rankC_of_tests fg (combine basis) f ?_ (combine_injective basis test dual) ?_ P Q
  · rw [Nat.card_fun,Nat.card_fin]
    simpa using hc
  · intro A V ha hc hv hd hdv
    exact funext (ht A V ha hc hv hd hdv)
end

/-- An odd class number, fourteen independent local obstructions and
a Northcott height with bounded parallelogram error suffice for C. -/
theorem rankC_of_certificate {h : Jac c3 → ℝ} {C : ℝ} [Northcott h]
    (hn : ∀ x, 0 ≤ h x) (hp : ∀ x y, |h (x+y) + h (x-y) - 2 * (h x + h y)| ≤ C)
    (hc : ∀ I : (Ideal O)⁰, I.val.IsPrime → (22:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O))
    {B : Type} [CommGroup B] (basis : Fin 14 → D0.Global K L)
    (test : Fin 14 → D0.SC Lˣ →* B)
    (dual : ∀ i j, test i (basis j).val = 1 ↔ i ≠ j)
    (ht : ∀ A V : K[X], A.Monic → IsCoprime c3 A → A ∣ c3 - V^2 →
      A.natDegree ≤ 5 → V.natDegree < A.natDegree + 1 →
      ∀ i, test i (sc (candidate A)).toMul = 1) (P Q : Jac c3) : Dependent P Q := by
  refine rankC_of_basis basis test dual (fg_of_height hn hp) ?_ ht P Q
  rw [class_two_of_principal_multiples hc]
  decide

end F711.Descent
end
