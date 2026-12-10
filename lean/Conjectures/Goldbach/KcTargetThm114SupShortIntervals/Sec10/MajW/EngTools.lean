import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base

/-! 抄自 KcTargetThm113SmallRadical/Major/EngTools.lean（作者 KUH2），只改了 namespace。
KUH2：能量 KcMaj.eng 的线性工具（Frame 用），以及 ℤ 上 1/(1+n²) 的有限和与尾部界。 -/

noncomputable section
open Finset
open scoped Classical

namespace KcSec10.MajW

/-- 能量里的内层和。 -/
def inner (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then f b m n else 0

theorem eng_eq (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    KcMaj.eng R A I J f = ∑ y ∈ range R, ‖inner R A I J f y‖ ^ 2 := rfl

theorem inner_sum {ι : Type*} (S : Finset ι) (R : ℕ) (A I J : Finset ℕ) (c : ι → ℂ)
    (g : ι → ℕ → ℕ → ℕ → ℂ) (y : ℕ) :
    inner R A I J (fun b m n => ∑ i ∈ S, c i * g i b m n) y =
      ∑ i ∈ S, c i * inner R A I J (g i) y := by
  unfold inner
  simp_rw [Finset.mul_sum]
  have e : ∀ b m n, (if b * m * n % R = y then ∑ i ∈ S, c i * g i b m n else 0) =
      ∑ i ∈ S, c i * (if b * m * n % R = y then g i b m n else 0) := by
    intro b m n; split_ifs <;> simp
  simp_rw [e]
  refine ((sum_congr rfl fun b _ => (sum_congr rfl fun m _ => Finset.sum_comm))).trans ?_
  refine ((sum_congr rfl fun b _ => Finset.sum_comm)).trans ?_
  exact Finset.sum_comm

theorem inner_add (R : ℕ) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ) (y : ℕ) :
    inner R A I J (fun b m n => f b m n + g b m n) y = inner R A I J f y + inner R A I J g y := by
  unfold inner
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem weighted_sq {ι : Type*} (S : Finset ι) (a x : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, a i * x i) ^ 2 ≤ (∑ i ∈ S, a i) * ∑ i ∈ S, a i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * x i)
  have e1 : ∀ i ∈ S, Real.sqrt (a i) * (Real.sqrt (a i) * x i) = a i * x i := by
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have e2 : ∀ i ∈ S, Real.sqrt (a i) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
  have e3 : ∀ i ∈ S, (Real.sqrt (a i) * x i) ^ 2 = a i * x i ^ 2 := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  exact h

/-- 加权的 Cauchy-Schwarz：eng(Σ c_i g_i) ≤ (Σ‖c_i‖)(Σ‖c_i‖ eng g_i)。 -/
theorem eng_sum_le {ι : Type*} (S : Finset ι) (R : ℕ) (A I J : Finset ℕ) (c : ι → ℂ)
    (g : ι → ℕ → ℕ → ℕ → ℂ) :
    KcMaj.eng R A I J (fun b m n => ∑ i ∈ S, c i * g i b m n) ≤
      (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * KcMaj.eng R A I J (g i) := by
  simp_rw [eng_eq, inner_sum S R A I J c g]
  have key : ∀ y ∈ range R, ‖∑ i ∈ S, c i * inner R A I J (g i) y‖ ^ 2 ≤
      (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * ‖inner R A I J (g i) y‖ ^ 2 := by
    intro y _
    have h1 : ‖∑ i ∈ S, c i * inner R A I J (g i) y‖ ≤
        ∑ i ∈ S, ‖c i‖ * ‖inner R A I J (g i) y‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => norm_mul _ _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (weighted_sq S (fun i => ‖c i‖) _ (fun i _ => norm_nonneg _))
  refine (sum_le_sum key).trans (le_of_eq ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem eng_add_le (R : ℕ) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ) :
    KcMaj.eng R A I J (fun b m n => f b m n + g b m n) ≤
      2 * KcMaj.eng R A I J f + 2 * KcMaj.eng R A I J g := by
  simp_rw [eng_eq, inner_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h := norm_add_le (inner R A I J f y) (inner R A I J g y)
  have h0 := norm_nonneg (inner R A I J f y)
  have h0' := norm_nonneg (inner R A I J g y)
  nlinarith [sq_nonneg (‖inner R A I J f y‖ - ‖inner R A I J g y‖),
    pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem eng_le_const (R : ℕ) (A I J : Finset ℕ) (G : ℕ → ℕ → ℕ → ℂ) (M : ℝ)
    (hG : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, ‖G b m n‖ ≤ M) :
    KcMaj.eng R A I J G ≤ M ^ 2 * KcMaj.eng R A I J (fun _ _ _ => 1) := by
  simp_rw [eng_eq, Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hc : inner R A I J (fun _ _ _ => 1) y =
      ((∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    unfold inner; push_cast
    refine sum_congr rfl fun b _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hn : ‖inner R A I J (fun _ _ _ => 1) y‖ =
      ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, if b * m * n % R = y then (1 : ℝ) else 0 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split_ifs <;> norm_num
  have h1 : ‖inner R A I J G y‖ ≤ M * ‖inner R A I J (fun _ _ _ => 1) y‖ := by
    rw [hn, Finset.mul_sum]
    unfold inner
    refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn' => ?_)
    split_ifs
    · simpa using hG b hb m hm n hn'
    · simp
  calc ‖inner R A I J G y‖ ^ 2 ≤ (M * ‖inner R A I J (fun _ _ _ => 1) y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by ring

theorem eng_const_mul (R : ℕ) (A I J : Finset ℕ) (c : ℂ) (g : ℕ → ℕ → ℕ → ℂ) :
    KcMaj.eng R A I J (fun b m n => c * g b m n) = ‖c‖ ^ 2 * KcMaj.eng R A I J g := by
  simp_rw [eng_eq, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have : inner R A I J (fun b m n => c * g b m n) y = c * inner R A I J g y := by
    unfold inner
    simp_rw [Finset.mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [this, norm_mul, mul_pow]

theorem eng_congr (R : ℕ) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ)
    (h : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, f b m n = g b m n) :
    KcMaj.eng R A I J f = KcMaj.eng R A I J g := by
  simp_rw [eng_eq]
  refine sum_congr rfl fun y _ => ?_
  unfold inner
  congr 2
  refine sum_congr rfl fun b hb => sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [h b hb m hm n hn]

theorem eng_nonneg (R : ℕ) (A I J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    0 ≤ KcMaj.eng R A I J f := by
  rw [eng_eq]; positivity

/-! ## ℤ 上 1/(1+n²) 的和 -/

/-- 非负项：对 k ≥ 1，1/(1+k²) ≤ 1/k − 1/(k+1) 的两倍。 -/
theorem inv_sq_le (k : ℕ) (hk : 1 ≤ k) :
    1 / (1 + (k : ℝ) ^ 2) ≤ 2 * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

/-- 自然数尾部：Σ_{k ∈ (R, M]} 1/(1+k²) ≤ 2/(R+1)。 -/
theorem nat_tail_le (R M : ℕ) :
    (∑ k ∈ Ioc R M, 1 / (1 + (k : ℝ) ^ 2)) ≤ 2 / ((R : ℝ) + 1) := by
  by_cases hRM : R ≤ M
  · have strong : ∀ M' : ℕ, R ≤ M' →
        (∑ k ∈ Ioc R M', 1 / (1 + (k : ℝ) ^ 2)) ≤ 2 / ((R : ℝ) + 1) - 2 / ((M' : ℝ) + 1) := by
      intro M' hM'
      induction M', hM' using Nat.le_induction with
      | base => simp
      | succ M' hM' ih' =>
        rw [Finset.sum_Ioc_succ_top (by omega)]
        have h := inv_sq_le (M' + 1) (by omega)
        push_cast at h ⊢
        have e : 2 * (1 / ((M' : ℝ) + 1) - 1 / ((M' : ℝ) + 1 + 1)) =
            2 / ((M' : ℝ) + 1) - 2 / ((M' : ℝ) + 1 + 1) := by ring
        linarith
    have h1 := strong M hRM
    have : 0 ≤ 2 / ((M : ℝ) + 1) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty]; positivity

/-- ℤ 上任意有限集，限于 |n| > R 的部分：Σ 1/(1+n²) ≤ 4/(R+1)。 -/
theorem int_tail_le (R : ℕ) (F : Finset ℤ) :
    (∑ n ∈ F.filter (fun n : ℤ => (R : ℤ) < |n|), 1 / (1 + (n : ℝ) ^ 2)) ≤ 4 / ((R : ℝ) + 1) := by
  set M : ℕ := ∑ n ∈ F, n.natAbs
  have hsub : F.filter (fun n : ℤ => (R : ℤ) < |n|) ⊆
      ((Ioc R M).image (fun k : ℕ => (k : ℤ))) ∪ ((Ioc R M).image (fun k : ℕ => -(k : ℤ))) := by
    intro n hn
    obtain ⟨hnF, hnR⟩ := mem_filter.mp hn
    have hle : n.natAbs ≤ M := Finset.single_le_sum (f := fun n : ℤ => n.natAbs)
      (fun _ _ => Nat.zero_le _) hnF
    have hR : R < n.natAbs := by
      have : ((R : ℕ) : ℤ) < ((n.natAbs : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact hnR
      exact_mod_cast this
    rcases Int.natAbs_eq n with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨n.natAbs, mem_Ioc.mpr ⟨hR, hle⟩, h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n.natAbs, mem_Ioc.mpr ⟨hR, hle⟩, by omega⟩)
  calc _ ≤ ∑ n ∈ ((Ioc R M).image (fun k : ℕ => (k : ℤ))) ∪
          ((Ioc R M).image (fun k : ℕ => -(k : ℤ))), 1 / (1 + (n : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (∑ n ∈ (Ioc R M).image (fun k : ℕ => (k : ℤ)), 1 / (1 + (n : ℝ) ^ 2)) +
          ∑ n ∈ (Ioc R M).image (fun k : ℕ => -(k : ℤ)), 1 / (1 + (n : ℝ) ^ 2) :=
        by
          have h := Finset.sum_union_inter (s₁ := (Ioc R M).image (fun k : ℕ => (k : ℤ)))
            (s₂ := (Ioc R M).image (fun k : ℕ => -(k : ℤ))) (f := fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2))
          have h0 : 0 ≤ ∑ n ∈ (Ioc R M).image (fun k : ℕ => (k : ℤ)) ∩
              (Ioc R M).image (fun k : ℕ => -(k : ℤ)), 1 / (1 + (n : ℝ) ^ 2) :=
            sum_nonneg fun _ _ => by positivity
          linarith
    _ = (∑ k ∈ Ioc R M, 1 / (1 + (k : ℝ) ^ 2)) + ∑ k ∈ Ioc R M, 1 / (1 + (k : ℝ) ^ 2) := by
        rw [sum_image (fun x _ y _ h => by exact_mod_cast h),
          sum_image (fun x _ y _ h => by simpa using h)]
        push_cast
        congr 1
        refine sum_congr rfl fun k _ => by ring
    _ ≤ 2 / ((R : ℝ) + 1) + 2 / ((R : ℝ) + 1) := add_le_add (nat_tail_le R M) (nat_tail_le R M)
    _ = 4 / ((R : ℝ) + 1) := by ring

/-- ℤ 上任意有限集：Σ 1/(1+n²) ≤ 5。 -/
theorem int_sum_le (F : Finset ℤ) : (∑ n ∈ F, 1 / (1 + (n : ℝ) ^ 2)) ≤ 5 := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun n : ℤ => ((0 : ℕ) : ℤ) < |n|)]
  have h1 := int_tail_le 0 F
  have h2 : (∑ n ∈ F.filter (fun n : ℤ => ¬ (((0 : ℕ) : ℤ) < |n|)), 1 / (1 + (n : ℝ) ^ 2)) ≤ 1 := by
    have hs : F.filter (fun n : ℤ => ¬ (((0 : ℕ) : ℤ) < |n|)) ⊆ {0} := by
      intro n hn
      have := (mem_filter.mp hn).2
      simp only [Nat.cast_zero, abs_pos, not_not] at this
      simp [this]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    simp
  push_cast at h1
  linarith

/-- 尾部（tsum 版）：若 ‖f n‖ ≤ D/(1+n²)，则 |n| > R 部分的 tsum 范数 ≤ 4D/(R+1)。 -/
theorem tsum_tail_le (f : ℤ → ℂ) (D : ℝ) (hD : 0 ≤ D) (hf : ∀ n, ‖f n‖ ≤ D / (1 + (n : ℝ) ^ 2))
    (R : ℕ) :
    ‖∑' n : ℤ, (if (R : ℤ) < |n| then f n else 0)‖ ≤ 4 * D / ((R : ℝ) + 1) := by
  set g : ℤ → ℝ := fun n => if (R : ℤ) < |n| then D / (1 + (n : ℝ) ^ 2) else 0
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [g]; split_ifs <;> positivity
  have hfin : ∀ F : Finset ℤ, (∑ n ∈ F, g n) ≤ 4 * D / ((R : ℝ) + 1) := by
    intro F
    simp only [g]
    rw [← Finset.sum_filter]
    have := int_tail_le R F
    calc (∑ n ∈ F.filter (fun n : ℤ => (R : ℤ) < |n|), D / (1 + (n : ℝ) ^ 2))
        = D * ∑ n ∈ F.filter (fun n : ℤ => (R : ℤ) < |n|), 1 / (1 + (n : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun n _ => by ring
      _ ≤ D * (4 / ((R : ℝ) + 1)) := mul_le_mul_of_nonneg_left this hD
      _ = _ := by ring
  have hgs : Summable g := summable_of_sum_le hg0 hfin
  have hnorm : ∀ n, ‖(if (R : ℤ) < |n| then f n else 0)‖ ≤ g n := by
    intro n; simp only [g]; split_ifs
    · exact hf n
    · simp
  have hs : Summable (fun n : ℤ => (if (R : ℤ) < |n| then f n else 0)) :=
    Summable.of_norm_bounded hgs hnorm
  calc _ ≤ ∑' n : ℤ, ‖(if (R : ℤ) < |n| then f n else 0)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℤ, g n := hs.norm.tsum_le_tsum hnorm hgs
    _ ≤ _ := Real.tsum_le_of_sum_le (fun n => hg0 n) hfin

end KcSec10.MajW
