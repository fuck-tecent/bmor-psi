import Conjectures.Goldbach.Anon16Fermat7p11.Part7QDescent
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QIdeal

noncomputable section
namespace F711.D0
open NumberField
open scoped Polynomial
open scoped nonZeroDivisors

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

/-- Every relative unit class supplies a global candidate, so a cardinality
bound on the class group alone cannot force vanishing. -/
theorem global_lower : 32768 ≤ Nat.card (Global K L) := by
  have := finite_global
  have h (u : USC L) : push (principal L) (fromUnit L u) = 1 := by
    induction u using QuotientGroup.induction_on with
    | _ u =>
      apply even_principal
      intro v
      refine ⟨1, ?_⟩
      rw [map_one,one_pow]
      apply v.valuation_eq_one_iff_notMem.mpr
      exact fun hm => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u.isUnit)
  let f : (unitNorm K L).ker → Global K L :=
    fun u => ⟨fromUnit L u.val, by rw [← norm_of_unit, MonoidHom.mem_ker.mp u.prop, map_one],
      h _⟩
  rw [← relative_unit_classes]
  apply Nat.card_le_card_of_injective f
  intro a b he
  have hv : fromUnit L a.val = fromUnit L b.val := congrArg (fun c : Global K L => c.val) he
  exact Subtype.ext (div_eq_one.mp (fromUnit_trivial L (a.val / b.val)
    (by rw [map_div,hv,div_self'])))

theorem global_card_if_odd (h : Nat.card (ClTwo L) = 1) :
    Nat.card (Global K L) = 32768 := by
  have hu := global_bound
  rw [h, one_mul] at hu
  exact le_antisymm hu global_lower

/-- The small-prime check can use a square multiple of the ideal. -/
theorem class_of_principal_multiple (I J : (Ideal O)⁰)
    (h : Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    cls2 I = 1 := by
  have he : ClassGroup.mk0 (I*J^2) = 1 := (ClassGroup.mk0_eq_one_iff _).mpr h
  rw [map_mul,map_pow] at he
  apply (trivial_iff (ClassGroup.mk0 I)).mpr
  exact ⟨(ClassGroup.mk0 J)⁻¹, by rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left he).symm⟩

theorem class_two_of_principal_multiples
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (154:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    Nat.card (ClTwo L) = 1 := by
  have h' : Nat.card (ClTwo L) = Nat.card (⊥ : Subgroup ClModTwo) := by
    apply class_two_card
    intro I hi hp hn
    obtain ⟨J,hJ⟩ := h I hi hp hn
    exact Subgroup.mem_bot.mpr (class_of_principal_multiple I J hJ)
  rw [h',Subgroup.card_bot]

section
variable {n : ℕ} (basis : Fin n → Global K L)

def combine (b : Fin n → Bool) : Global K L :=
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

variable {B : Type} [CommGroup B] (test : Fin n → SC Lˣ →* B)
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
theorem tests_zero (hc : Nat.card (ClTwo L) * 32768 ≤ 2^n) :
    ∀ c : Global K L, (∀ i, test i c.val = 1) → c.val = 1 := by
  have hi : Function.Injective (combine basis) :=
    fun _ _ he => combine_injective basis test dual (congrArg
      (fun c : Global K L => fun i => test i c.val) he)
  have hs := exhaust (combine basis) hi (by rw [Nat.card_fun,Nat.card_fin]; simpa using hc)
  intro c ht
  obtain ⟨b,rfl⟩ := hs c
  have hb : ∀ i, b i = false := fun i => (combine_test basis test dual i b).mp (ht i)
  change (∏ i, if b i then (basis i).val else 1) = 1
  simp [hb]

include dual in
theorem torsion_of_basis (fg : Module.Finite ℤ (Jac d0))
    (hc : Nat.card (ClTwo L) * 32768 ≤ 2^n)
    (local_zero : ∀ u v : K[X], u.Monic → IsCoprime d0 u → u ∣ d0-v^2 →
      ∀ i, test i (Descent.sc (signed u)).toMul = 1) (P : Jac d0) : Torsion P := by
  refine Descent.torsion_of_doubling ?_ P
  intro X
  obtain ⟨u,v,hu,hco,hv,he⟩ := image X
  obtain ⟨c,hc'⟩ := image_global X
  apply (kernel X).mp
  apply Additive.toMul.injective
  rw [← hc']
  apply tests_zero basis test dual hc
  rw [hc',he]
  exact local_zero u v hu hco hv

end
end F711.D0
end
