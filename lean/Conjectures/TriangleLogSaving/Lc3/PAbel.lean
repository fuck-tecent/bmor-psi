import Conjectures.TriangleLogSaving.Lc3.PVm
import Conjectures.TriangleLogSaving.Lc3.FreqBase

noncomputable section
namespace TwP
open Complex Finset Goldbach GoldbachSmoothing LC3 ArithmeticFunction
open scoped Classical

def w (n : ℕ) : ℝ := (Real.log (↑(max 2 n) : ℝ))⁻¹

lemma w_pos (n : ℕ) : 0 < w n :=
  inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < max 2 n by omega)))

lemma w_anti : Antitone w := by
  intro x y h
  have h' : 1 < (↑(max 2 x):ℝ) := by exact_mod_cast (show 1 < max 2 x by omega)
  unfold w
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (Real.log_pos h') (Real.log_le_log (by linarith) _)
  exact Nat.cast_le.mpr (max_le_max le_rfl h)

lemma w_le : w 0 ≤ 2 := by
  norm_num [w]
  rw [inv_le_iff_one_le_mul₀ (by linarith only [Real.log_two_gt_d9])]
  linarith only [Real.log_two_gt_d9]

theorem abel_weight (f : ℕ → ℂ) (C : ℝ) (hC : 0≤C) (N : ℕ)
    (hc : ∀ j ≤ N, ‖∑ n ∈ range (j+1), f n‖ ≤ C) :
    ‖∑ n ∈ range (N+1), w n • f n‖ ≤ 2*C := by
  rw [sum_range_by_parts, Nat.add_sub_cancel]
  apply (norm_sub_le _ _).trans
  have h : ‖∑ i ∈ range N, (w (i+1) - w i) • ∑ n ∈ range (i+1), f n‖ ≤
      (w 0 - w N) * C := by
    apply (norm_sum_le _ _).trans
    rw [← neg_sub (w N), ← sum_range_sub, ← sum_neg_distrib, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (w_anti (Nat.le_succ i)))]
    exact mul_le_mul_of_nonneg_left (hc i (mem_range.mp hi).le)
      (neg_nonneg.mpr (sub_nonpos.mpr (w_anti (Nat.le_succ i))))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (w_pos N)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hc N le_rfl) (w_pos N).le) h).trans
    (by linarith only [mul_le_mul_of_nonneg_right w_le hC])

lemma harmonic_aux (N : ℕ) :
    (∑ p ∈ Icc 1 N, (p:ℝ)⁻¹) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

lemma log_aux (N : ℕ) (hN : 0<N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  have h : (2:ℝ)^(Nat.log 2 N) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hp := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]

lemma badpowers (N : ℕ) (hN : 0<N) :
    (∑ n ∈ (range (N+1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime),
      (Real.sqrt n)⁻¹) ≤ 2 * Real.log N * (1+Real.log N) := by
  classical
  let s := (range (N+1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let t := (Icc 1 (Nat.log 2 N)) ×ˢ Icc 1 N
  have hh (n : ℕ) (hn : n ∈ s) : ∃ a ∈ t, a.2^a.1=n ∧ a.2^2≤n := by
    obtain ⟨hn,hp,hq⟩ := mem_filter.mp hn
    obtain ⟨p,k,pp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hp1 := pp.one_lt
    have hk' : 2≤k := by
      by_contra! hk'
      have := show k=1 by omega
      exact hq (by rwa [this,pow_one])
    have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
    have hpn := (Nat.le_self_pow hk.ne' p).trans hn'
    have hkn := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left pp.two_le k).trans hn')
    exact ⟨(k,p),mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkn⟩,mem_Icc.mpr ⟨pp.pos,hpn⟩⟩,
      rfl,Nat.pow_le_pow_right pp.pos hk'⟩
  choose! a ha hb hc using hh
  calc
    _ ≤ ∑ i ∈ t, (i.2:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn a
      · intro i hi j hj he
        rw [← hb i hi,← hb j hj, he]
      · intro i hi
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
        exact ha n hn
      · intro i hi
        have hp : 0 < ((a i).2:ℝ) := by
          exact_mod_cast (mem_Icc.mp (mem_product.mp (ha i hi)).2).1
        have hp' : ((a i).2:ℝ) ≤ Real.sqrt i := by
          rw [← Real.sqrt_sq hp.le]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hc i hi)
        simpa only [one_div] using one_div_le_one_div_of_le hp hp'
      · intro _ _ _; positivity
    _ ≤ _ := by
      unfold t
      simp only [sum_product,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      exact mul_le_mul (log_aux N hN) (harmonic_aux N)
        (by positivity) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

end TwP
end
