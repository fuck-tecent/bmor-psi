import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyEvaluation
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterConstant

namespace SelectionLeinster

open BigOperators LeinsterLattice

set_option maxHeartbeats 1200000 in
private theorem even_sum_of_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 1200000 in
private theorem odd_prod_of_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
  (d l : S → ℕ) (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

set_option maxHeartbeats 1200000 in
theorem family_card_factor_center (N : Subgroup (familyConstruction d l M)) [N.Normal] :
    Nat.card N = Nat.card (familyCentral d l M N) * familyNormalCoefficient d l M N := by
  classical
  let K := familyKernel d l M
  let R : ℕ := Nat.card (K.map (QuotientGroup.mk' N))
  have hA : Nat.card N * R = Nat.card K * familyNormalCoefficient d l M N := by
    exact (card_normal_mul_image_quotient N K).trans (card_sup_eq_kernel_mul_quotient N K)
  have hB : R * Nat.card (familyCentral d l M N) = Nat.card K := by
    rw [CentralExtension.card_constructionKernel]
    exact CentralExtension.card_image_center_mul_central _ _ _ N
  have hR : 0 < R := Nat.card_pos (α := K.map (QuotientGroup.mk' N))
  rw [← hB] at hA
  apply Nat.eq_of_mul_eq_mul_left hR
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hA

open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem family_order_sum_by_center :
    letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
    (∑ N : NormalSubgroups (familyConstruction d l M), Nat.card N.1) =
      ∑ Z : Submodule (ZMod 2) (γ → ZMod 2),
        Nat.card Z * ∑ N : FamilyNormalAt d l M Z, familyNormalCoefficient d l M N.1 := by
  classical
  letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
  have he := Fintype.sum_equiv (familyNormalFiberEquiv d l M)
    (fun N => Nat.card N.1)
    (fun N : Σ Z, FamilyNormalAt d l M Z =>
      Nat.card N.1*familyNormalCoefficient d l M N.2.1)
    (by intro N; exact family_card_factor_center d l M N.1)
  rw [he, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro Z _
  rw [Finset.mul_sum]

set_option maxHeartbeats 1200000 in
theorem family_normal_order_sum_odd [Nonempty γ] (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) :
    letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
    Odd (∑ N : NormalSubgroups (familyConstruction d l M), Nat.card N.1) := by
  classical
  rw [family_order_sum_by_center]
  have hne : (⊥ : Submodule (ZMod 2) (γ → ZMod 2)) ≠ ⊤ := bot_ne_top
  let F := fun Z : Submodule (ZMod 2) (γ → ZMod 2) =>
    Nat.card Z * ∑ N : FamilyNormalAt d l M Z, familyNormalCoefficient d l M N.1
  change Odd (∑ Z, F Z)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊥ : Submodule (ZMod 2) (γ → ZMod 2)))]
  apply Odd.add_even
  · have hbot : Nat.card (⊥ : Submodule (ZMod 2) (γ → ZMod 2)) = 1 := by simp
    simp only [F, hbot, one_mul]
    rw [family_normal_coefficient_sum d l M ⊥ hd hM hne]
    apply odd_prod_of_odd
    intro s _
    have h2 : Even (2^(d s)) := even_two.pow_of_ne_zero (by have := hd s; omega)
    exact (phi_odd _ _ h2).mul (phi_odd _ _ h2)
  · apply even_sum_of_even
    intro Z hZ
    have hn : Z ≠ ⊥ := (Finset.mem_erase.mp hZ).1
    letI : Nontrivial Z := (Submodule.nontrivial_iff_ne_bot).2 hn
    have hpos : 0 < Module.finrank (ZMod 2) Z := Module.finrank_pos
    letI : Fintype Z := Fintype.ofFinite _
    have hc : Nat.card Z = 2^(Module.finrank (ZMod 2) Z) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2)]
      simp
    have hh : Even (Nat.card Z) := hc ▸ even_two.pow_of_ne_zero hpos.ne'
    exact hh.mul_right _

end SelectionLeinster
