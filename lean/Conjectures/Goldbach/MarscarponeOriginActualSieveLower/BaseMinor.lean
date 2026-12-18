import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseWindow

-- Adapted from the Goldbach community proof Greaves1982WeightedSieveRoughP2Goldbach.
namespace OriginSieve
open Finset Filter MeasureTheory intervalIntegral
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped BigOperators Classical Topology
noncomputable section

lemma sum_inv_sq_Ico_le (z y : ℕ) (hz : 2 ≤ z) :
    ∑ q ∈ Finset.Ico z y, (1 / ((q : ℝ) ^ 2)) ≤ 1 / ((z : ℝ) - 1) := by
  by_cases hzy : z ≤ y
  · have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k,
        (1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ)) =
        1 / ((z : ℝ) - 1) - 1 / (((z + k : ℕ) : ℝ) - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : (((z + m : ℕ) : ℝ)) = (((z + (m + 1) : ℕ) : ℝ) - 1) := by push_cast; ring
        rw [← heq]
        ring
    have hbij : ∑ q ∈ Finset.Ico z y, (1 / ((q : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_bij (fun q _ => q - z)
        (fun q hq => by simp only [mem_Ico, mem_range] at hq ⊢; omega)
        (fun q₁ hq₁ q₂ hq₂ heq => by simp only [mem_Ico] at hq₁ hq₂; omega)
        (fun j hj => ⟨z + j, by simp only [mem_Ico, mem_range] at hj ⊢; omega, by omega⟩)
        (fun q hq => by simp only [mem_Ico] at hq; rw [show z + (q - z) = q by omega])
    rw [hbij]
    have hpt : ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) ^ 2)) ≤
        ∑ j ∈ Finset.range (y - z), (1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hq2 : (2 : ℝ) ≤ ((z + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z + j)
      have hqpos : (0 : ℝ) < ((z + j : ℕ) : ℝ) := by linarith
      have hqm1 : (0 : ℝ) < ((z + j : ℕ) : ℝ) - 1 := by linarith
      have hdiff : 1 / (((z + j : ℕ) : ℝ) - 1) - 1 / ((z + j : ℕ) : ℝ) =
          1 / (((z + j : ℕ) : ℝ) * (((z + j : ℕ) : ℝ) - 1)) := by
        field_simp [hqpos.ne', hqm1.ne']; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hqpos hqm1) (by nlinarith)
    have hend_nn : 0 ≤ 1 / (((z + (y - z) : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((z + (y - z) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ z + (y - z))
      exact div_nonneg zero_le_one (by linarith)
    linarith [htel (y - z)]
  · have hemp : Finset.Ico z y = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact div_nonneg zero_le_one (by linarith)

lemma divcount (N T d : ℕ) (hd : 0 < d) :
    (((pool N T).filter (fun n => d ∣ n)).card : ℝ) ≤ 2*T/(d : ℝ) + 2 := by
  let A := N-2*T
  let S := (pool N T).filter (fun n => d ∣ n)
  have hcard : S.card ≤ (Icc (A/d) (N/d)).card := by
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hn).1
      have := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (by dsimp [A]; omega), Nat.div_le_div_right (by omega)⟩
    · intro n hn k hk h
      change n/d = k/d at h
      exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
        ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hk).2))
  have hle : A/d ≤ N/d := Nat.div_le_div_right (Nat.sub_le ..)
  rw [Nat.card_Icc] at hcard
  have hmul := Nat.mul_le_mul_left d (show S.card + A/d ≤ N/d + 1 by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
  have hfin : S.card*d ≤ 2*T+2*d := by
    have := Nat.mod_add_div A d
    have hm := Nat.mod_lt A hd
    have hu := Nat.mul_div_le N d
    rw [Nat.mul_comm S.card]
    dsimp [A] at *
    omega
  change (S.card : ℝ) ≤ _
  have hcast : (S.card : ℝ)*d ≤ 2*T+2*(d : ℝ) := by exact_mod_cast hfin
  rw [div_add' _ _ _ (by positivity : (d : ℝ) ≠ 0), le_div_iff₀ (by positivity)]
  linarith

lemma square_le (N T : ℕ) (hz : 2 ≤ z N) :
    count (pool N T) (squares N) ≤ 2*T * (1 / ((z N : ℝ)-1)) + (y N : ℝ)*2 := by
  let A := Ico (z N) (y N)
  let M := fun q : ℕ => (pool N T).filter (fun n => q^2 ∣ n)
  have hsub : (pool N T).filter (squares N) ⊆ A.biUnion M := by
    intro n hn
    obtain ⟨hn,q,hzq,hqy,hd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨q,mem_Ico.mpr ⟨hzq,hqy⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  calc
    _ ≤ ((∑ q ∈ A, (M q).card : ℕ) : ℝ) := Nat.cast_le.mpr
      ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ q ∈ A, (2*(T : ℝ) * (1/(q : ℝ)^2) + 2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < q := lt_of_lt_of_le (by omega) (mem_Ico.mp hq).1
      have h := divcount N T (q^2) (by positivity)
      rw [Nat.cast_pow, ← mul_one_div] at h
      exact h
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le _ _ hz) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simp [A])) (by norm_num))

lemma bad_le {N T : ℕ} (hN : 2 ≤ N) (ht : 2*T ≤ N) :
    count (pool N T) (fun n => ¬ Nat.Coprime N n) ≤ 2*Real.log N := by
  rw [transfer N T ht]
  have hsub : (win T).filter (fun p => p.Prime ∧ ¬ N.Coprime (N-p)) ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hi,hp,hn⟩ := mem_filter.mp hp
    have := mem_Ioc.mp hi
    rw [Nat.coprime_self_sub_right (by omega : p ≤ N), Nat.coprime_comm, hp.coprime_iff_not_dvd] at hn
    exact hp.mem_primeFactors (not_not.mp hn) (by omega)
  have hb : (( (win T).filter (fun p => p.Prime ∧ ¬ N.Coprime (N-p))).card : ℝ) ≤ Nat.log 2 N := Nat.cast_le.mpr ((card_le_card hsub).trans (primeFactors_card_le_log2 hN))
  refine le_trans (b := ((Nat.log 2 N : ℕ) : ℝ)) ?_ ?_
  · convert! hb using 1 <;> congr!
  refine (nat_log2_le_real_log_div hN).trans ?_
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_two_gt_d9, Real.log_natCast_nonneg N]

end
end OriginSieve
