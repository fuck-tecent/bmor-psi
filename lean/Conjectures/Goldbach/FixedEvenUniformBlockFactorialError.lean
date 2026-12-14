import Mathlib
open Finset
namespace BlockFactorial
open Nat (factorial factorial_succ)

-- Adapted from Conjectures.Goldbach.KcOmegaWeightTail, goldbach-proofs, Apache-2.0.
private lemma elem_symm_mul_factorial_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    (factorial k : ℝ) * (∑ A ∈ P.powersetCard k, ∏ p ∈ A, f p) ≤ (∑ p ∈ P, f p) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep :
        ((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p) ≤
          (∑ p ∈ P, f p) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q) := by
      have hlhs :
          ((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p) =
            ∑ A ∈ P.powersetCard (m + 1), ∑ p ∈ A, f p * ∏ q ∈ A.erase p, f q := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have hcard : A.card = m + 1 := (mem_powersetCard.mp hA).2
        have hinner : ∀ p ∈ A, f p * ∏ q ∈ A.erase p, f q = ∏ q ∈ A, f q := fun p hp =>
          mul_prod_erase A f hp
        rw [sum_congr rfl hinner, sum_const, hcard, nsmul_eq_mul]
      have hbij :
          (∑ A ∈ P.powersetCard (m + 1), ∑ p ∈ A, f p * ∏ q ∈ A.erase p, f q) =
            ∑ p ∈ P, ∑ B ∈ (P.powersetCard m).filter (fun B => p ∉ B), f p * ∏ q ∈ B, f q := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun x => ⟨x.2, x.1.erase x.2⟩) (fun y => ⟨insert y.1 y.2, y.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_sigma, mem_powersetCard, mem_filter] at hx ⊢
          rcases hx with ⟨⟨hsub, hcard⟩, hpA⟩
          refine ⟨hsub hpA, ⟨?_, ?_⟩, notMem_erase x.2 x.1⟩
          · exact Finset.Subset.trans (erase_subset _ _) hsub
          · rw [card_erase_of_mem hpA, hcard]; omega
        · intro y hy
          simp only [mem_sigma, mem_powersetCard, mem_filter] at hy ⊢
          rcases hy with ⟨hpP, ⟨hsub, hcard⟩, hpB⟩
          refine ⟨⟨insert_subset_iff.mpr ⟨hpP, hsub⟩, ?_⟩, mem_insert_self y.1 y.2⟩
          rw [card_insert_of_notMem hpB, hcard]
        · intro x hx
          simp only [mem_sigma] at hx
          cases x
          simp [insert_erase hx.2]
        · intro y hy
          simp only [mem_sigma, mem_filter] at hy
          cases y
          simp [erase_insert hy.2.2]
        · intro _ _
          rfl
      rw [hlhs, hbij, sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hf p hp)
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro B hB _
      exact prod_nonneg fun q hq => hf q ((mem_powersetCard.mp hB).1 hq)
    have hSnn : 0 ≤ ∑ p ∈ P, f p := sum_nonneg hf
    have hfac : (factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (factorial m : ℝ) := by
      rw [factorial_succ]
      push_cast
      ring
    calc
      (factorial (m + 1) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p)
        = (factorial m : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p)) := by
            rw [hfac]; ring
      _ ≤ (factorial m : ℝ) * ((∑ p ∈ P, f p) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ p ∈ P, f p) * ((factorial m : ℝ) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ m := mul_le_mul_of_nonneg_left ih hSnn
      _ = (∑ p ∈ P, f p) ^ (m + 1) := by rw [pow_succ']
private lemma survival (B : Finset ℕ) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ i ∈ B, 0 ≤ a i ∧ a i ≤ 1/2) (hs : (∑ i ∈ B, a i) ≤ C) :
    Real.exp (-2*C) ≤ ∏ i ∈ B, (1-a i) := by
  calc
    _ ≤ Real.exp (∑ i ∈ B, -2*a i) := Real.exp_le_exp.mpr (by rw [←mul_sum];linarith)
    _ = ∏ i ∈ B, Real.exp (-2*a i) := Real.exp_sum _ _
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro i hi
      obtain ⟨h0,h1⟩ := ha i hi
      rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp (2*a i)
      nlinarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-a i),
        mul_nonneg h0 (show 0 ≤ 1-2*a i by linarith)]

private lemma tail (h m : ℕ) (C : ℝ) (hC : 0 ≤ C) (hc : C ≤ (m:ℝ)+1) :
    (∑ j : Fin h, C^(2*(m+j.val)+1)/(factorial (2*(m+j.val)+1):ℝ)) ≤
    2*C^(2*m+1)/(factorial (2*m+1):ℝ) := by
  let f (j : ℕ) := C^(2*(m+j)+1)/(factorial (2*(m+j)+1):ℝ)
  have half (j : ℕ) : 2*f (j+1) ≤ f j := by
    let n := 2*(m+j)+1
    have he : 2*(m+(j+1))+1=n+1+1 := by unfold n;omega
    have h1 : 2*C ≤ (n:ℝ)+1 := by unfold n;push_cast;linarith
    have h2 : 2*C^2 ≤ ((n:ℝ)+1+1)*((n:ℝ)+1) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hC n)
    unfold f
    rw [he, factorial_succ (n+1),factorial_succ n,pow_succ _ (n+1),pow_succ _ n]
    change 2*(C^n*C*C/(((↑((n+1+1)*((n+1)*factorial n)):ℝ)))) ≤ C^n/(factorial n:ℝ)
    push_cast
    field_simp
    linarith only [h3]
  change (∑ j : Fin h, f j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  have hh := sum_le_sum (s:=range h) (fun j _ =>
    (show f j ≤ 2*f j - 2*f (j+1) by linarith only [half j]))
  rw [sum_range_sub' (fun j => 2*f j)] at hh
  have hn : 0 ≤ f h := by unfold f; positivity
  exact hh.trans ((sub_le_self _ (by positivity)).trans_eq (by simp [f,mul_div_assoc]))

end BlockFactorial

open BlockFactorial

private theorem block_price (h : ℕ) (V D U : Fin h → ℝ) (ρ : ℝ)
    (hv : ∀ j, 0 < V j) (hd : ∀ j, 0 ≤ D j)
    (hu : ∀ j, 0 ≤ U j ∧ U j ≤ V j + D j)
    (hr : (∑ j, D j / V j) ≤ ρ) :
    (∑ j, D j * (∏ l ∈ Finset.univ.erase j, U l)) ≤ (∏ j, V j) * Real.exp ρ * ρ := by
  have hs (j : Fin h) : 0 ≤ D j / V j := div_nonneg (hd j) (hv j).le
  have h1 (l : Fin h) : U l ≤ V l * Real.exp (D l/V l) := by
    refine (hu l).2.trans ?_
    have hp := hv l
    calc
      _ = V l*(D l / V l + 1) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le
  have h2 (j : Fin h) : (∏ l ∈ univ.erase j, U l) ≤
      (∏ l ∈ univ.erase j, V l) * Real.exp ρ := by
    have he : (∑ l ∈ univ.erase j, D l / V l) ≤ ρ :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset j univ) (fun l _ _ => hs l)).trans hr
    have hx := prod_le_prod₀ (s:=univ.erase j) (fun l _ => (hu l).1) (fun l _ => h1 l)
    rw [prod_mul_distrib,←Real.exp_sum] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
      (prod_nonneg fun l _ => (hv l).le))
  have hp : 0 ≤ ∏ j, V j := prod_nonneg fun l _ => (hv l).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr
    (mul_nonneg hp (Real.exp_pos ρ).le))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_left (h2 j) (hd j)).trans_eq ?_
  rw [←mul_prod_erase univ V (mem_univ j)]
  have hj := hv j
  field_simp

theorem Conjectures.Goldbach.FixedEvenUniformBlockFactorialError : (by
  classical
  exact ∀ (h m : ℕ) (B : Fin h → Finset ℕ) (a : Fin h → ℕ → ℝ)
    (U : Fin h → ℝ) (C : ℝ), 0 ≤ C → C ≤ (m : ℝ)+1 →
    (∀ j : Fin h, (∀ i ∈ B j, 0 ≤ a j i ∧ a j i ≤ 1/2) ∧
      (∑ i ∈ B j, a j i) ≤ C) →
    let k := fun j : Fin h => 2*(m+j.val)+1
    let V := fun j : Fin h => ∏ i ∈ B j, (1-a j i)
    let D := fun j : Fin h => ∑ S ∈ (B j).powersetCard (k j), ∏ i ∈ S, a j i
    (∀ j : Fin h, 0 ≤ U j ∧ U j ≤ V j + D j) →
    let R := ∑ j, D j / V j
    let ρ := 2 * Real.exp (2*C) * C^(2*m+1) / (Nat.factorial (2*m+1) : ℝ)
    let W := ∑ j, D j * (∏ l ∈ Finset.univ.erase j, U l)
    (∀ j : Fin h, Real.exp (-2*C) ≤ V j ∧
      D j ≤ C^(k j) / (Nat.factorial (k j) : ℝ)) ∧
    0 ≤ R ∧ R ≤ ρ ∧ 0 ≤ W ∧ W ≤ (∏ j, V j) * Real.exp ρ * ρ) := by
  classical
  intro h m B a U C hC hc ha k V D hU R ρ W
  have h0 (j : Fin h) : ∀ i ∈ B j, 0 ≤ a j i := fun i hi => ((ha j).1 i hi).1
  have hD (j : Fin h) : 0 ≤ D j := sum_nonneg fun S hS =>
    prod_nonneg fun i hi => h0 j i ((mem_powersetCard.mp hS).1 hi)
  have bound (j : Fin h) : Real.exp (-2*C) ≤ V j ∧
      D j ≤ C^(k j) / (Nat.factorial (k j) : ℝ) := by
    refine ⟨survival (B j) (a j) C (ha j).1 (ha j).2,?_⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (elem_symm_mul_factorial_le (B j) (a j) (h0 j) (k j)).trans
      (pow_le_pow_left₀ (sum_nonneg (h0 j)) (ha j).2 _)
  have hV (j : Fin h) : 0 < V j := (Real.exp_pos _).trans_le (bound j).1
  have hR : R ≤ ρ := by
    unfold R ρ
    calc
      _ ≤ ∑ j : Fin h, Real.exp (2*C) * (C^(k j)/(Nat.factorial (k j):ℝ)) := by
        apply sum_le_sum
        intro j _
        refine (div_le_div_of_nonneg_left (hD j) (Real.exp_pos _) (bound j).1).trans ?_
        rw [neg_mul,Real.exp_neg,div_inv_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (bound j).2 (Real.exp_pos _).le
      _ = Real.exp (2*C) * ∑ j : Fin h, C^(k j)/(Nat.factorial (k j):ℝ) := (mul_sum ..).symm
      _ ≤ Real.exp (2*C) * (2*C^(2*m+1)/(Nat.factorial (2*m+1):ℝ)) :=
        mul_le_mul_of_nonneg_left (BlockFactorial.tail h m C hC hc) (Real.exp_pos _).le
      _ = _ := by ring
  exact ⟨bound,sum_nonneg (fun j _ => div_nonneg (hD j) (hV j).le),hR,
    sum_nonneg (fun j _ => mul_nonneg (hD j) (prod_nonneg (fun l _ => (hU l).1))),
    block_price h V D U ρ hV hD hU hR⟩
