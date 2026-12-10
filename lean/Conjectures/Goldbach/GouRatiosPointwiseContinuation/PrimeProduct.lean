import Mathlib
open scoped Topology
open Set Filter
namespace GouPrimeProduct
noncomputable section

theorem bound {A ε:ℝ} (hA:1 ≤ A) (hε:0<ε) : ∃ C:ℝ,0<C ∧ ∀ n:ℕ,0<n → ∀ f:ℕ→ℝ,
    (∀p∈n.primeFactors,0 ≤ f p ∧ f p ≤ A) → ∏p∈n.primeFactors,f p ≤ C*(n:ℝ)^ε := by
  have ht:=tendsto_rpow_atTop hε
  obtain ⟨B,hB⟩:=eventually_atTop.mp (ht.eventually (eventually_ge_atTop A))
  obtain ⟨K,hK⟩:=exists_nat_gt B
  refine ⟨A^K,by positivity,?_⟩
  intro n hn f hf
  let S:=n.primeFactors.filter (fun p=>p<K)
  have hScard:S.card ≤ K:=by
    apply (Finset.card_le_card (show S⊆Finset.range K from ?_)).trans_eq (Finset.card_range K)
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hp1 (p:ℕ) (hp:p∈n.primeFactors) : 1 ≤ (p:ℝ):=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have hpoint (p:ℕ) (hp:p∈n.primeFactors) : f p ≤ (if p<K then A else 1)*(p:ℝ)^ε:=by
    split_ifs with hk
    · exact (hf p hp).2.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (hp1 p hp) hε.le))
    · rw [one_mul]
      exact (hf p hp).2.trans (hB p (hK.le.trans (by exact_mod_cast (Nat.le_of_not_gt hk))))
  have hprod:(∏p∈n.primeFactors,(if p<K then A else 1))=A^S.card:=by
    rw [← Finset.prod_filter]
    exact Finset.prod_const _
  have hrad:(∏p∈n.primeFactors,(p:ℝ)) ≤ (n:ℝ):=by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  calc
    _ ≤ ∏p∈n.primeFactors,(if p<K then A else 1)*(p:ℝ)^ε :=
      Finset.prod_le_prod₀ (fun p hp=>(hf p hp).1) hpoint
    _ = A^S.card*(∏p∈n.primeFactors,(p:ℝ))^ε := by
      have he (T:Finset ℕ) : (∏p∈T,(p:ℝ)^ε)=(∏p∈T,(p:ℝ))^ε := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hp ih =>
          rw [Finset.prod_insert hp,Finset.prod_insert hp,ih,Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg fun _ _=>by positivity)]
      rw [Finset.prod_mul_distrib,hprod,he]
    _ ≤ A^K*(n:ℝ)^ε := by
      apply mul_le_mul (pow_le_pow_right₀ hA hScard) (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _=>by positivity) hrad hε.le) (by positivity) (by positivity)

end
end GouPrimeProduct
