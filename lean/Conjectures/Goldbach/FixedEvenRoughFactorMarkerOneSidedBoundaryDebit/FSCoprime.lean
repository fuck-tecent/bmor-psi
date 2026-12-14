import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSPay
open Finset Filter Real MeasureTheory ChenG3SwitchedUpper
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {M K n t : ℕ} {z : ℝ} {A D : Finset ℕ}

structure SmoothRows (A : Finset ℕ) (M : ℕ) (z : ℝ) : Prop where
  sub : A ⊆ Icc 1 M
  rough : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → z ≤ p

lemma row_card (h : SmoothRows A M z) : (A.card:ℝ) ≤ M := by
  exact_mod_cast (show A.card ≤ M by simpa using card_le_card h.sub)

lemma divisible_card (h : SmoothRows A M z) (hz : 0 < z) (ht : t.Prime) :
    ((A.filter fun a => t ∣ a).card:ℝ) ≤ M / z := by
  rcases (A.filter fun a => t ∣ a).eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨ha,h'⟩ := mem_filter.mp ha
  have hsub : (A.filter fun a => t ∣ a) ⊆ (range (M+1)).filter (fun a => a ≠ 0 ∧ t ∣ a) := by
    intro b hb
    obtain ⟨hb,ht⟩ := mem_filter.mp hb
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (h.sub hb)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ht⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [Nat.card_multiples']
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity) hz (h.rough a ha t ht h'))

def excluded (A D : Finset ℕ) (n : ℕ) :=
  (A ×ˢ D).filter (fun v => ¬ Nat.Coprime (v.1*v.2) n)

lemma excluded_card (hm : SmoothRows A M z) (hk : SmoothRows D K z) (hz : 0 < z) (hn : 0 < n) :
    ((excluded A D n).card:ℝ) ≤ n.divisors.card * (2*(M:ℝ)*K/z) := by
  let F := fun t => ((A.filter (fun a => t ∣ a)) ×ˢ D) ∪ (A ×ˢ D.filter (fun d => t ∣ d))
  have hsub : excluded A D n ⊆ n.primeFactors.biUnion F := by
    intro v hv
    obtain ⟨hv,hc⟩ := mem_filter.mp hv
    obtain ⟨ha,hd⟩ := mem_product.mp hv
    obtain ⟨t,ht,ha',hn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    refine mem_biUnion.mpr ⟨t,Nat.mem_primeFactors.mpr ⟨ht,hn',hn.ne'⟩,mem_union.mpr ?_⟩
    rcases ht.dvd_mul.mp ha' with ha'|hd'
    · exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨ha,ha'⟩,hd⟩)
    exact Or.inr (mem_product.mpr ⟨ha,mem_filter.mpr ⟨hd,hd'⟩⟩)
  apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _t ∈ n.primeFactors, 2*(M:ℝ)*K/z := by
      apply sum_le_sum
      intro t ht
      have hp := Nat.prime_of_mem_primeFactors ht
      unfold F
      apply (Nat.cast_le.mpr (card_union_le _ _)).trans
      rw [card_product,card_product,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
      apply le_trans (b:=(M/z) * K + (M:ℝ)*(K/z))
      · exact add_le_add (mul_le_mul (divisible_card hm hz hp) (row_card hk)
          (by positivity) (by positivity)) (mul_le_mul (row_card hm)
            (divisible_card hk hz hp) (by positivity) (by positivity))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hs : n.primeFactors ⊆ n.divisors := by
        intro p hp
        exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1,hn.ne'⟩
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

end Upper
end PrimeSimplex
end
