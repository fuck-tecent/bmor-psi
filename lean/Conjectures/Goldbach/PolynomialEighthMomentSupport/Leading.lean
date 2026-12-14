import Mathlib

-- EightTop
section
/-! The top coefficient in the logarithmic Cartier argument.
For finitely many variables and any integral characteristic-p coefficient domain,
the selected monomial survives whenever the sum of the weights equals the
degree, and that degree divides p-1. -/
noncomputable section
namespace EightTop
open MvPolynomial

variable {k σ : Type} [CommRing k] [IsDomain k] [Fintype σ]

def sep (P : Polynomial k) (c : σ → k) : MvPolynomial σ k :=
  ∑ i, c i • Polynomial.aeval (X i : MvPolynomial σ k) P

def top (P : Polynomial k) (c : σ → k) : MvPolynomial σ k :=
  expand P.natDegree (∑ i, (c i * P.leadingCoeff) • X i)

theorem top_degree (P : Polynomial k) (c : σ → k) :
    (top P c).totalDegree ≤ P.natDegree := by
  unfold top
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [map_smul,expand_X]
  exact (totalDegree_smul_le ..).trans (totalDegree_X_pow _ _).le

theorem sep_top (P : Polynomial k) (c : σ → k) (hd : 0 < P.natDegree) :
    (sep P c - top P c).totalDegree < P.natDegree := by
  unfold sep top
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt _ (Nat.sub_lt hd (by decide : 0 < 1))
  apply totalDegree_finsetSum_le
  intro i _
  rw [map_smul,expand_X, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    ← Polynomial.leadingCoeff,add_comm,smul_add,smul_smul,add_sub_cancel_left]
  apply (totalDegree_smul_le ..).trans
  apply totalDegree_finsetSum_le
  intro j hj
  apply (totalDegree_smul_le ..).trans
  rw [totalDegree_X_pow]
  have := Finset.mem_range.mp hj
  omega

omit [IsDomain k] [Fintype σ] in
theorem pow_top {F G : MvPolynomial σ k} {d : ℕ}
    (h : (F - G).totalDegree < d) (hg : G.totalDegree ≤ d) (n : ℕ) (hn : 0 < n) :
    (F ^ n - G ^ n).totalDegree < n * d := by
  have hf : F.totalDegree ≤ d := by
    rw [← sub_add_cancel F G]
    exact (totalDegree_add _ _).trans (max_le h.le hg)
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · simpa [hn'] using h
    have ih' := ih (by omega)
    rw [pow_succ,pow_succ, show F ^ n * F - G ^ n * G =
      (F ^ n - G ^ n) * F + G ^ n * (F - G) by ring,Nat.succ_mul]
    apply (totalDegree_add _ _).trans_lt
    apply max_lt
    · exact (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_lt_of_le ih' hf)
    · exact (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_le_of_lt
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hg)) h)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

omit [IsDomain k] [Fintype σ] in
theorem multi_ne (s : σ →₀ ℕ) (hs : s.degree = p - 1) : (s.multinomial : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  intro h
  have hf : p ∣ (p - 1).factorial := by
    rw [← hs,Finsupp.degree_apply,← Nat.multinomial_spec]
    exact dvd_mul_of_dvd_right h _
  have hp : p.Prime := Fact.out
  exact (Nat.not_le_of_lt (Nat.sub_lt hp.pos (by decide : 0 < 1))) (hp.dvd_factorial.mp hf)

theorem coeff_sep_ne (P : Polynomial k) (c : σ → k) (hc : ∀ i, c i ≠ 0)
    (a : σ →₀ ℕ) (ha : a.degree = P.natDegree) (hd : 0 < P.natDegree)
    (hp : P.natDegree ∣ p - 1) :
    (monomial a 1 * sep P c ^ (p - 1)).coeff (p • a) ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hprime.one_lt
  have hF : (sep P c ^ (p - 1)).coeff ((p - 1) • a) =
      (top P c ^ (p - 1)).coeff ((p - 1) • a) := by
    rw [← sub_eq_zero,← coeff_sub]
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply,map_nsmul,smul_eq_mul,ha]
    exact pow_top (sep_top P c hd) (top_degree P c) _ hn
  have hshift : p • a = a + (p - 1) • a := by
    rw [add_comm,← succ_nsmul,Nat.sub_add_cancel hprime.pos]
  rw [hshift,coeff_monomial_mul,one_mul,hF]
  obtain ⟨h,hh⟩ := hp
  let s := h • a
  have hs : s.degree = p - 1 := by
    rw [show s = h • a from rfl,map_nsmul,smul_eq_mul,ha,Nat.mul_comm,← hh]
  have hm : (p - 1) • a = P.natDegree • s := by rw [hh,mul_smul]
  have hdeg : s.sum (fun _ m => m) = p - 1 := hs
  rw [hm,top,←map_pow,coeff_expand_smul _ hd.ne',
    coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg]
  refine mul_ne_zero (multi_ne s hs) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact pow_ne_zero _ (mul_ne_zero (hc i)
    (Polynomial.leadingCoeff_ne_zero.mpr <| Polynomial.ne_zero_of_natDegree_gt hd))

def weights (d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d-3,1,1,1]

theorem weights_degree {d : ℕ} (hd : 4 ≤ d) : (weights d).degree = d := by
  rw [Finsupp.degree_apply,Finset.sum_subset (Finset.subset_univ (weights d).support) (by
    intro i _ h
    exact Finsupp.notMem_support_iff.mp h)]
  simp [Fin.sum_univ_four,weights]
  omega

end EightTop
end

end
