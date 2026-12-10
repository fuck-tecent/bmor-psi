import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergNormalizer
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergResidues

open Finset BuchstabSwitching OAI.Problem337

namespace KcShiftTuple

/-- A Selberg upper sieve on the actual integer cofactors, valid for any
set of good primes. The elementary progression errors cost at most ξ^8. -/
theorem tuple_selberg {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (l X : ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ r+1 < p ∧ ¬p ∣ tupleDiscriminant N a)
    {ξ : ℕ} (hξ : 1 < ξ) (hm : 2 * ∑ p ∈ P, (((r : ℝ)+1)/p) * Real.log p ≤ Real.log ξ) :
    (((Ico l (l+X)).filter fun n : ℕ => ∀ p ∈ P, ¬p ∣ (sieveValue N a (n : ℤ)).natAbs).card : ℝ) ≤
      2 * X * (∏ p ∈ P, (1-((r : ℝ)+1)/p)) + (ξ : ℝ)^8 := by
  classical
  let V := Ico l (l+X)
  let f := fun n : ℕ => (sieveValue N a (n : ℤ)).natAbs
  let I := V.image f
  let W := PrimePairSieve.fiberWeight V f
  let g := fun p : ℕ => ((r : ℝ)+1)/p
  have hpr (p : ℕ) (hp : p ∈ P) := (hP p hp).1
  have hg (p : ℕ) (hp : p ∈ P) : 0 < g p ∧ g p < 1 := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hpr _ hp).pos
    exact ⟨div_pos (by positivity) hpos,(div_lt_one hpos).mpr (by exact_mod_cast (hP _ hp).2.1)⟩
  have hmass : sieveMass I W = X := by
    have h := PrimePairSieve.sum_fiberWeight_indicator V f (fun _ => True)
    simpa [sieveMass,I,W,V] using h
  have hc : sieveCount I W P = ((V.filter (fun n => ∀ p ∈ P, ¬p ∣ f n)).card : ℝ) := by
    simpa only [sieveCount,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f
      (fun n => ∀ p ∈ P, ¬p ∣ n)
  have hS := selberg_optimal_upper_bound I P W g ξ hpr hg
    (fun n _ => PrimePairSieve.fiberWeight_nonneg _ _ n) hξ.le
  rw [hmass,hc] at hS
  have hden := selberg_normalizer_lower hpr g hg hξ hm
  let Z := ∏ p ∈ P, (1-g p)
  have hZ : 0 < Z := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  rw [prod_inv_distrib] at hden
  change Z⁻¹ ≤ 2 * selbergJ g P ξ at hden
  have hj : 0 < selbergJ g P ξ := zero_lt_one.trans_le (selbergJ_pos hpr hg hξ.le)
  have hmain : (X : ℝ) / selbergJ g P ξ ≤ 2*X*Z := by
    have h := (inv_le_iff_one_le_mul₀ hZ).mp hden
    rw [div_le_iff₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X)]
  have hrem (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : |sieveRem I W (gProd g) d| ≤ d := by
    have ds := squarefree_of_mem_D_xi hpr hd
    have : NeZero d := ⟨ds.ne_zero⟩
    have hs := primeFactors_subset_of_mem_D_xi hpr hd
    have heq : gProd g d = (sieveRootCount N a d : ℝ) / d := by
      rw [sieve_count_squarefree N a ds,Nat.cast_prod]
      unfold gProd
      rw [show (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree ds],
        ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [roots_off_discriminant (hpr p (hs hp)) N a (hP p (hs hp)).2.2,Nat.cast_add_one]
    have hdv : sieveDivMass I W d = ((V.filter (fun n => d ∣ f n)).card : ℝ) := by
      simpa only [sieveDivMass,sum_filter] using PrimePairSieve.sum_fiberWeight_indicator V f (fun n => d ∣ n)
    rw [sieveRem,hmass,hdv,heq]
    have hb := tuple_interval_remainder (d := d) N a l X
    have hn : sieveRootCount N a d ≤ d := by
      dsimp [sieveRootCount]
      exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq (Nat.card_zmod _)
    convert hb.trans (by exact_mod_cast hn : (sieveRootCount N a d : ℝ) ≤ d) using 2
    ring
  have hweight (d : ℕ) (hd : d ∈ D_xi P (ξ^2)) : (3 : ℝ)^d.primeFactors.card ≤ (d : ℝ)^2 := by
    have hs := squarefree_of_mem_D_xi hpr hd
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    push_cast
    rw [← prod_pow]
    calc (3 : ℝ)^d.primeFactors.card = ∏ _p ∈ d.primeFactors, (3 : ℝ) := (prod_const _).symm
         _ ≤ _ := prod_le_prod₀ (by intros; positivity) (fun p h => by
                    have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
                    nlinarith)
  have hsub : D_xi P (ξ^2) ⊆ Icc 1 (ξ^2) := fun d hd => mem_Icc.mpr
    ⟨pos_of_mem_D_xi hpr hd, (mem_D_xi_iff P _ d).mp hd |>.2⟩
  have herr : (∑ d ∈ D_xi P (ξ^2), (3 : ℝ)^d.primeFactors.card * |sieveRem I W (gProd g) d|) ≤ (ξ : ℝ)^8 := calc
    _ ≤ ∑ _d ∈ D_xi P (ξ^2), ((ξ : ℝ)^2)^3 := by
      apply sum_le_sum
      intro d hd
      have hb : (d : ℝ) ≤ (ξ : ℝ)^2 := by exact_mod_cast (mem_Icc.mp (hsub hd)).2
      calc _ ≤ (d : ℝ)^2 * d := mul_le_mul (hweight d hd) (hrem d hd) (abs_nonneg _) (by positivity)
           _ = (d : ℝ)^3 := by ring
           _ ≤ _ := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ ((ξ : ℝ)^2)*(((ξ : ℝ)^2)^3) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc' := card_le_card hsub
      simpa using (show ((D_xi P (ξ^2)).card : ℝ) ≤ ((Icc 1 (ξ^2)).card : ℝ) by exact_mod_cast hc')
    _ = _ := by ring
  exact hS.trans (add_le_add hmain herr)

end KcShiftTuple
