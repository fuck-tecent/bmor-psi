import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget.Local
import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget.Multiples

open Finset
namespace PositiveDivisors
noncomputable section

private theorem major {d : ℕ} {P : Finset ℕ} (hP : d.primeFactors ⊆ P) :
    a d*(d:ℝ) ≤ ∑ s ∈ P.powerset, if r s ∣ d then B s else 0 := by
  classical
  by_cases hd : Odd d ∧ Squarefree d
  · have he : (∏ p ∈ d.primeFactors, (p:ℝ))=d := by
      simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_of_squarefree hd.2)
    calc
      _ = ∏ p ∈ d.primeFactors, ((1/((p:ℝ)-2))*(p:ℝ)) := by
        rw [prod_mul_distrib,he,a,if_pos hd]
      _ = ∏ p ∈ d.primeFactors, (1+b p) := by
        apply prod_congr rfl
        intro p hp
        have hg := good_of_odd hd.1 hp
        have h₀ : (2:ℝ)<p := by exact_mod_cast hg.2
        rw [b,if_pos hg]
        field_simp [show (p:ℝ)-2≠0 by linarith]; ring
      _ = ∑ s ∈ d.primeFactors.powerset, B s := prod_one_add _
      _ = ∑ s ∈ d.primeFactors.powerset, if r s ∣ d then B s else 0 := by
        refine sum_congr rfl fun s hs => ?_
        have h := prod_dvd_prod_of_subset s d.primeFactors (fun i : ℕ => i) (mem_powerset.mp hs)
        rw [Nat.prod_primeFactors_of_squarefree hd.2] at h
        rw [if_pos (show r s ∣ d from h)]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr ((mem_powerset.mp hs).trans hP))
        intro s _ _
        split_ifs <;> first | exact B_nonneg _ | rfl
  · rw [a,if_neg hd,zero_mul]
    exact sum_nonneg fun s _ => by split_ifs <;> first | exact B_nonneg _ | rfl

private theorem sum_major (S : Finset ℕ) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ d ∈ S, 0 ≤ w d)
    (hb : ∀ n : ℕ, 0<n → (∑ d ∈ S, if n ∣ d then w d else 0) ≤ C/(n:ℝ)) :
    (∑ d ∈ S, (a d*(d:ℝ))*w d) ≤ 3*C := by
  classical
  let P := S.biUnion Nat.primeFactors
  have hpos (s : Finset ℕ) (hs : s ∈ P.powerset) : 0 < r s := by
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨d,_,hpd⟩ := mem_biUnion.mp (mem_powerset.mp hs hp)
    exact Nat.pos_of_mem_primeFactors hpd
  calc
    _ ≤ ∑ d ∈ S, (∑ s ∈ P.powerset, if r s ∣ d then B s else 0)*w d :=
      sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
        (major (subset_biUnion_of_mem Nat.primeFactors hd)) (hw d hd)
    _ = ∑ s ∈ P.powerset, B s*(∑ d ∈ S, if r s ∣ d then w d else 0) := by
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    _ ≤ ∑ s ∈ P.powerset, B s*(C/(r s:ℝ)) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hb _ (hpos s hs)) (B_nonneg s)
    _ = (∑ s ∈ P.powerset, B s/(r s:ℝ))*C := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mass P) hC

theorem estimates (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N, a d) ≤ 3*(1+Real.log (N:ℝ)) ∧
    (∑' d : ℕ, if N<d then a d/(d:ℝ) else 0) ≤ 6/(N:ℝ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · have he := sum_major (Icc 1 N) (fun d => 1/(d:ℝ)) (1+Real.log N)
      (by linarith [Real.log_nonneg hN']) (fun d _ => by positivity) (prefix_mult N)
    refine le_trans (le_of_eq ?_) he
    apply sum_congr rfl
    intro d hd
    have hd' : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hd).1)
    field_simp
  · have hfinite (s : Finset ℕ) :
        (∑ d ∈ s, if N<d then a d/(d:ℝ) else 0) ≤ 6/(N:ℝ) := by
      rw [← sum_filter]
      let T := s.filter (fun d => N<d)
      have hT (d : ℕ) (hd : d ∈ T) := (mem_filter.mp hd).2
      have he := sum_major T (fun d => 1/(d:ℝ)^2) (2/(N:ℝ)) (by positivity)
        (fun d _ => by positivity) (fun r hr => tail_mult T N r hN hr hT)
      calc
        _ = ∑ d ∈ T, (a d*(d:ℝ))*(1/(d:ℝ)^2) := by
          refine sum_congr rfl fun d hd => ?_
          have hp : 0<d := lt_of_le_of_lt (Nat.zero_le _) (hT d hd)
          have he' : (d:ℝ)≠0 := by exact_mod_cast hp.ne'
          field_simp
        _ ≤ _ := he.trans_eq (by ring)
    have hn (d : ℕ) : 0 ≤ (if N<d then a d/(d:ℝ) else 0) := by
      split_ifs
      · exact div_nonneg (a_nonneg _) (Nat.cast_nonneg _)
      · rfl
    exact (summable_of_sum_le hn hfinite).tsum_le_of_sum_le hfinite

end
end PositiveDivisors

