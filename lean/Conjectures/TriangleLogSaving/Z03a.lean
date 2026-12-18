import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.Z03a : (∀ (c1 C1 C2 : ℝ),
  0 ≤ c1 → 0 ≤ C1 → 0 ≤ C2 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N K : ℕ) (aH : ℝ) (Λ : ℕ → ℝ),
      16 ≤ N →
      (2 : ℝ) ^ K ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 →
      |aH| ≤ C1 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 →
      (∀ i : ℕ, i < K →
        0 ≤ Λ i ∧
        Λ i ≤ C1 * (N : ℝ) * (Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i)) ^ 2 +
              C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) →
      let J0 : ℝ := Real.rpow (Real.log (2 * (N : ℝ))) (2 / 3 : ℝ) +
        Real.log (Real.log (N : ℝ)) + c1
      |aH| +
        ∑ i ∈ (Finset.range K).filter
          (fun i : ℕ => Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i) ≤ J0), Λ i
        ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro c1 C1 C2 hc h1 h2
  let A := 3+c1
  have pa : 0 < A := by unfold A; linarith
  refine ⟨1+C1+8*C1*A^3+C2, by positivity, ?_⟩
  intro N K aH Λ hn hk ha hΛ J
  have hn' : (16:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < (N:ℝ) := by linarith
  have l2 : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  let L := Real.log (N:ℝ)
  have hl : 1 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4) (show (2:ℝ)^4 ≤ N by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    unfold L
    linarith
  have pl : 0 < L := by linarith
  let R := Real.log (2*(N:ℝ))
  have hR : R = Real.log 2 + L := Real.log_mul (by norm_num) np.ne'
  have pr : 0 < R := by linarith
  have r2 : R ≤ 2*L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let T := R ^ (2/3:ℝ)
  have ht : 1 ≤ T := Real.one_le_rpow (by linarith : 1 ≤ R) (by norm_num)
  have pt : 0 < T := by linarith
  have cube : T^3 ≤ 4*L^2 := by
    unfold T
    rw [← Real.rpow_mul_natCast pr.le, show (2/3:ℝ)*(↑(3:ℕ):ℝ) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
    nlinarith
  have jbound : J ≤ A*T := by
    have h := Real.log_le_sub_one_of_pos pt
    rw [show Real.log T = (2/3:ℝ)*Real.log R from Real.log_rpow pr _] at h
    change T + Real.log L + c1 ≤ (3+c1)*T
    nlinarith [Real.log_le_log pl (by linarith : L ≤ R)]
  have kp : (2:ℝ)^K ≤ N := by
    refine hk.trans ((div_le_iff₀ (by positivity : 0 < L^2)).mpr ?_)
    exact le_mul_of_one_le_right np.le (by nlinarith)
  have kl : (K:ℝ)*Real.log 2 ≤ L := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) kp
  let S := (Finset.range K).filter (fun i => Real.log (2*(N:ℝ)/(2:ℝ)^i) ≤ J)
  have logs (i : ℕ) (hi : i ∈ S) :
      0 ≤ Real.log (2*(N:ℝ)/(2:ℝ)^i) ∧ (K:ℝ) - i ≤ 2*A*T := by
    obtain ⟨hi',hj⟩ := Finset.mem_filter.mp hi
    have hiK : (i:ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hi').le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hj ⊢
    change R - (i:ℝ)*Real.log 2 ≤ J at hj
    change 0 ≤ R - (i:ℝ)*Real.log 2 ∧ _
    constructor <;> nlinarith only [hiK,hj,kl,hR,jbound,l2, mul_le_mul_of_nonneg_left l2 (sub_nonneg.mpr hiK)]
  have card : (S.card:ℝ) ≤ 2*A*T := by
    by_cases h : S.Nonempty
    · let j := S.min' h
      have hj : j ∈ S := S.min'_mem h
      have hjK := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hs : S ⊆ Finset.Ico j K := fun i hi =>
        Finset.mem_Ico.mpr ⟨S.min'_le i hi, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩
      have hcard := Finset.card_le_card hs
      rw [Nat.card_Ico] at hcard
      have h' : (S.card:ℝ) ≤ ↑(K-j) := by exact_mod_cast hcard
      rw [Nat.cast_sub hjK.le] at h'
      exact h'.trans (logs j hj).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
      positivity
  have geom (n : ℕ) : ∑ i ∈ Finset.range n, (2:ℝ)^i ≤ (2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  have sg : ∑ i ∈ S, (2:ℝ)^i ≤ (2:ℝ)^K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by positivity)).trans (geom K)
  have bs : (∑ i ∈ S, Λ i) ≤ 8*C1*A^3*N*L^2 + C2*N*L^2 := by
    calc
      _ ≤ ∑ i ∈ S, (C1*N*(A*T)^2 + C2*L^4*(2:ℝ)^i) := by
        apply Finset.sum_le_sum
        intro i hi
        refine (hΛ i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.trans ?_
        refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (logs i hi).1
          ((Finset.mem_filter.mp hi).2.trans jbound) 2) (by positivity)) (le_of_eq ?_)
        unfold L
        ring
      _ = (S.card:ℝ)*(C1*N*(A*T)^2) + C2*L^4 * ∑ i ∈ S, (2:ℝ)^i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ _ := by
        apply add_le_add
        · refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ C1*N*(A*T)^2)).trans ?_
          linarith only [mul_le_mul_of_nonneg_left cube (by positivity : 0 ≤ 2*C1*N*A^3)]
        · refine (mul_le_mul_of_nonneg_left sg (by positivity : 0 ≤ C2*L^4)).trans ?_
          have hn2 : (2:ℝ)^K*L^2 ≤ N := (le_div_iff₀ (by positivity : 0 < L^2)).mp hk
          linarith only [mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ C2*L^2)]
  change |aH| + ∑ i ∈ S, Λ i ≤ (1+C1+8*C1*A^3+C2)*N*L^2
  change |aH| ≤ C1*N*L^2 at ha
  linarith only [ha,bs,show 0 ≤ (N:ℝ)*L^2 by positivity]
