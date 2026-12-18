import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyStats
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAsymptoticSplice

namespace SelectionLeinster

open BigOperators LeinsterLattice LeinsterSplice Polynomial

variable {S γ : Type} [Fintype S] [DecidableEq S] [Fintype γ]
  (d l : S → ℕ) (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

set_option maxHeartbeats 1000000 in
def moduleExponent : ℕ := ∑ s, 2*d s*l s

set_option maxHeartbeats 1000000 in
def linearExponent : ℕ := ∑ s, d s*d s

set_option maxHeartbeats 1000000 in
theorem familyFactorCard_bounds :
    (2:ℝ)^(moduleExponent d l + linearExponent d) / (2:ℝ)^(2*Fintype.card S) ≤
      (familyFactorCard d l : ℝ) ∧
    (familyFactorCard d l : ℝ) ≤ (2:ℝ)^(moduleExponent d l + linearExponent d) := by
  unfold familyFactorCard moduleExponent linearExponent
  rw [Nat.cast_prod,← Finset.sum_add_distrib]
  constructor
  · have he : (2:ℝ)^(∑ s, (2*d s*l s + d s*d s)) / 2^(2*Fintype.card S) =
        ∏ s, (1/4:ℝ)*2^(2*d s*l s+d s*d s) := by
      rw [Finset.prod_mul_distrib,prod_pow_binary,Finset.prod_const,Finset.card_univ]
      rw [pow_mul, div_eq_mul_inv, ← inv_pow, mul_comm]
      norm_num
    rw [he]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun s _ => (single_factor_card_bounds _ _).1)
  · rw [← prod_pow_binary]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun s _ => (single_factor_card_bounds _ _).2)

set_option maxHeartbeats 1000000 in
theorem familyCard_lower (A : ℕ)
    (h : A+2*Fintype.card S ≤ Fintype.card γ+moduleExponent d l+linearExponent d) :
    (2:ℝ)^A ≤ Nat.card (fc d l M) := by
  rw [familyGroup_card, Nat.cast_mul]
  push_cast
  calc
    _ = (2:ℝ)^(A+2*Fintype.card S)/(2:ℝ)^(2*Fintype.card S) := by
      rw [pow_add,mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (2:ℝ)^(Fintype.card γ+moduleExponent d l+linearExponent d)/(2:ℝ)^(2*Fintype.card S) :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    _ = (2:ℝ)^(Fintype.card γ)*((2:ℝ)^(moduleExponent d l+linearExponent d)/(2:ℝ)^(2*Fintype.card S)) := by
      rw [add_assoc,pow_add,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (familyFactorCard_bounds d l).1 (by positivity)

set_option maxHeartbeats 1000000 in
theorem familyCard_upper (A : ℕ)
    (h : Fintype.card γ+moduleExponent d l+linearExponent d ≤ A) :
    (Nat.card (fc d l M) : ℝ) ≤ (2:ℝ)^A := by
  rw [familyGroup_card,Nat.cast_mul]
  push_cast
  calc
    _ ≤ (2:ℝ)^(Fintype.card γ)*(2:ℝ)^(moduleExponent d l+linearExponent d) :=
      mul_le_mul_of_nonneg_left (familyFactorCard_bounds d l).2 (by positivity)
    _ = (2:ℝ)^(Fintype.card γ+moduleExponent d l+linearExponent d) := by
      exact (pow_add _ _ _).symm.trans (congrArg (fun a : ℕ => (2:ℝ)^a) (Nat.add_assoc _ _ _).symm)
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

open scoped Classical in
set_option maxHeartbeats 1000000 in
theorem card_submodules_binary :
    Fintype.card (Submodule (ZMod 2) (γ → ZMod 2)) = phi (Fintype.card γ) 1 := by
  classical
  let m := Fintype.card γ
  let e := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Fintype.equivFin γ).symm
  have he : Submodule (ZMod 2) (γ → ZMod 2) ≃ Submodule (ZMod 2) (BinarySpace m) :=
    (Submodule.orderIsoMapComap e).toEquiv
  rw [Fintype.card_congr he, Fintype.card_congr (rankedSubspaceEquiv m).symm, Fintype.card_sigma]
  unfold phi
  simp only [mul_one,one_pow]
  change (∑ j : Fin (m+1), Fintype.card (DimSubspace m j)) = ∑ j ∈ Finset.range (m+1), Gaussian m j
  rw [← Fin.sum_univ_eq_sum_range (Gaussian m)]
  apply Finset.sum_congr rfl
  intro j _
  exact (Nat.card_eq_fintype_card (α := DimSubspace m j)).symm

set_option maxHeartbeats 1000000 in
theorem exponent_right_common (s : S) (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    Module.finrank (ZMod 2) (commonRightKernel (M s) Z) ≤ l s := by
  simpa using (Submodule.finrank_le (commonRightKernel (M s) Z))

set_option maxHeartbeats 1000000 in
theorem exponent_left_common (s : S) (Z : Submodule (ZMod 2) (γ → ZMod 2)) :
    Module.finrank (ZMod 2) (commonLeftKernel (M s) Z) ≤ l s := by
  simpa using (Submodule.finrank_le (commonLeftKernel (M s) Z))

set_option maxHeartbeats 1000000 in
private theorem ratio_of_exponents {ν D m S T : ℕ}
    (h : m^2/4+8*S+5+T ≤ D) :
    32*(2:ℝ)^(m^2/4)*(2:ℝ)^(6*S+ν) /
      ((2:ℝ)^(ν+D)/(2:ℝ)^(2*S)) ≤ 1/(2:ℝ)^T := by
  have hL : (0:ℝ) < (2:ℝ)^(ν+D)/(2:ℝ)^(2*S) := by positivity
  apply (div_le_div_iff₀ hL (by positivity : (0:ℝ) < 2^T)).2
  rw [one_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^(2*S))).2
  calc
    _ = (2:ℝ)^(ν+(m^2/4+8*S+5+T)) := by
      have h32 : (32:ℝ)=(2:ℝ)^5 := by norm_num
      rw [h32]
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left h _)

open scoped Classical in
set_option maxHeartbeats 1000000 in
theorem family_E_ratio (b T : ℕ)
    (hd : ∀ s, 3 ≤ d s) (hl : ∀ s, l s ≤ d s) (hb : ∀ s, b ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s)))
    (hsize : (Fintype.card γ)^2/4+8*Fintype.card S+5+T ≤ linearExponent d) :
    (WeightedSquareCenter (fc d l M) : ℝ) / (Nat.card (fc d l M) : ℝ) ≤
      Real.exp ((Fintype.card S : ℝ)*256/(2:ℝ)^(b*b)) + 1/(2:ℝ)^T := by
  let m := Fintype.card γ
  let ν := moduleExponent d l
  let C₀ := ∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℝ) +
    (phi (l s) (2^(d s)) : ℝ)^2)
  let Q := fun Z : Submodule (ZMod 2) (γ → ZMod 2) =>
    ∏ s, (phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) : ℝ) *
      (phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) : ℝ)
  have hE : (WeightedSquareCenter (fc d l M) : ℝ) =
      (2:ℝ)^m*(C₀ + ∑ Z ∈ (Finset.univ : Finset (Submodule (ZMod 2) (γ → ZMod 2))).erase ⊤, Q Z) := by
    have h := family_E_eq d l M hd
    rw [familyPolynomial_count_formula d l M hd hM] at h
    simp only [eval_add,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X,one_pow,mul_one] at h
    have hh := congrArg (fun x : ℚ => (x:ℝ)) h
    push_cast at hh
    simpa only [m,C₀,Q] using hh
  have hG : (Nat.card (fc d l M) : ℝ) = (2:ℝ)^m*(familyFactorCard d l : ℝ) := by
    exact_mod_cast familyGroup_card d l M
  rw [hE,hG,mul_div_mul_left _ _ (by positivity : (2:ℝ)^m ≠ 0),add_div]
  have hC := product_constant_ratio d l b hl hb
  have hK : 0 < (familyFactorCard d l : ℝ) := lt_of_lt_of_le (by positivity) (familyFactorCard_bounds d l).1
  apply add_le_add
  · simpa only [C₀,familyFactorCard,Nat.cast_prod] using hC
  · have hQ : ∀ Z, Q Z ≤ (2:ℝ)^(6*Fintype.card S+ν) := fun Z =>
      paired_weight_of_dims d l _ _ hl (fun s => exponent_right_common l M s Z)
        (fun s => exponent_left_common l M s Z)
    have hsum : (∑ Z ∈ (Finset.univ : Finset (Submodule (ZMod 2) (γ → ZMod 2))).erase ⊤, Q Z) ≤
        32*(2:ℝ)^(m^2/4)*(2:ℝ)^(6*Fintype.card S+ν) := by
      calc
        _ ≤ ∑ Z : Submodule (ZMod 2) (γ → ZMod 2), Q Z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; dsimp [Q]; positivity)
        _ ≤ ∑ _Z : Submodule (ZMod 2) (γ → ZMod 2), (2:ℝ)^(6*Fintype.card S+ν) :=
          Finset.sum_le_sum fun Z _ => hQ Z
        _ = (phi m 1 : ℝ)*(2:ℝ)^(6*Fintype.card S+ν) := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_submodules_binary]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using (phi_growth_square m 0 (Nat.zero_le m)).2
    exact ((div_le_div_of_nonneg_right hsum hK.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (familyFactorCard_bounds d l).1)).trans
        (ratio_of_exponents hsize)

end SelectionLeinster
