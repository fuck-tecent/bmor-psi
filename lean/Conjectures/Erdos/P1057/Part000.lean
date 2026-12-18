import Main

/-
数学证明：Jensen Kohlmeyer、Liam Kruer、Will Howe 和 Grant Huffman。
形式化：Jensen Kohlmeyer 和 Liam Kruer。
公开完整来源：https://github.com/JENW1N/erdos1057-lean
对应接受结果：https://conjectures.io/results/4b28b5fa-7e89-47ae-8eb1-1ffd8fcbe516
原始完整源码 SHA-256：0fdd6c710864ba7b3c9ac1aad78b1348d1c1f6db104d9ac35f6c447bff9beb98
原码中的 OAI 模块来自 OpenAI/math，保留其数学与代码贡献。
受信 Main 的证明作者为 Levent Alpöge（with Claude）。
本次适配以 Main 的半平面非零定理证明实际所需的两个 23/24 接口。
-/

/-- 冻结来源中的 Carmichael 数定义。 --/
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

namespace Erdos1057
noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)
end Erdos1057

namespace Erdos1057Adapter
abbrev rootAddLeAdd := @add_le_add
abbrev rootContinuousAbs := @continuous_abs
abbrev rootAbsAbs := @abs_abs
end Erdos1057Adapter

namespace OAI.ShortDraft
theorem riemannZeta_ne_zero_of_re_gt (s : ℂ)
    (hs : (23/24 : ℝ) < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  simpa using LFunction_ne_zero_of_half_lt_re 1 1 s (by linarith) (Or.inr hs1)
end OAI.ShortDraft

section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bounty.NextSourceAux.atomic_index_seed {n : ℕ}
    (i : ℕ) (hi : i < 2 * n + 1) : True := by
  by_cases hp : i % 2 = 0
  · let j : Fin (n + 1) := ⟨i / 2, by omega⟩
    have hi' : i = 2 * j.val := by dsimp [j]; omega
    trivial
  · let j : Fin n := ⟨i / 2, by omega⟩
    have hi' : i = 2 * j.val + 1 := by dsimp [j]; omega
    trivial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bounty.NextSourceAux.coarse_index_seed {n : ℕ}
    (i : ℕ) (hi : i < 2 * n + 1) (he : ¬ i % 2 = 0) : True := by
  let j : Fin n := ⟨i / 2, by omega⟩
  have hiEq : i = 2 * j.val + 1 := by dsimp [j]; omega
  have hnext : 2 * j.val + 1 + 1 = 2 * j.succ.val := by simp only [Fin.val_succ]; omega
  trivial
namespace Bounty.PntSourceAux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_assoc_seed.{u} {α : Type u} [AddSemigroup α] (a b c : α) :
    a + (b + c) = (a + b) + c := by
  simp only [← add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_coe_seed.{u} {α : Type u} (s : Finset α) (x : α) :
    (x ∈ (s : Set α)) ↔ x ∈ s := by
  simp only [Finset.mem_coe]
end Bounty.PntSourceAux
section
open scoped BigOperators
namespace Bounty.CleanSourceAux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_add_seed.{u,v} {α : Type u} {β : Type v} [AddCommMonoid β]
    (s : Finset α) (f g : α → β) :
    (∑ x ∈ s, f x) + (∑ x ∈ s, g x) = ∑ x ∈ s, (f x + g x) := by
  simp only [← Finset.sum_add_distrib]
end Bounty.CleanSourceAux
end
section
open scoped BigOperators ComplexOrder
namespace Bounty.SourceAuxPreload
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_prod.{u} {α : Type u} (s : Finset α) (f : α → ℝ) :
    (∏ i ∈ s, (f i : ℂ)) = ((∏ i ∈ s, f i) : ℂ) := by
  simp only [← Complex.ofReal_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_region {z : ℂ} {s t : Set ℝ} :
    (z ∈ s ×ℂ t) ↔ (z.re ∈ s ∧ z.im ∈ t) := by
  simp only [Complex.mem_reProdIm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem metric_ball.{u} {α : Type u} [PseudoMetricSpace α]
    {x y : α} {ε : ℝ} : (y ∈ Metric.ball x ε) ↔ dist y x < ε := by
  simp only [Metric.mem_ball]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_ceil.{u} {α : Type u} [Semiring α] [PartialOrder α] [FloorSemiring α]
    {a : α} {n : ℕ} : Nat.ceil a ≤ n ↔ a ≤ (n : α) := by
  simp only [Nat.ceil_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_mul (r s : ℝ) : (r : ℂ) * (s : ℂ) = ((r * s : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_sum.{u} {α : Type u} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, (f i : ℂ)) = ((∑ i ∈ s, f i) : ℂ) := by
  simp only [← Complex.ofReal_sum]
end Bounty.SourceAuxPreload
end
namespace OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PrimitiveComplexCharacter where
  modulus : ℕ
  positive : 0 < modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive
  nontrivial : character ≠ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def PrimitiveComplexCharacter.L (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  @DirichletCharacter.LFunction χ.modulus ⟨χ.positive.ne'⟩ χ.character
end OAI.Ostmann
namespace OAI
namespace Ostmann
open Finset Filter
open scoped Classical BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.period_sum (χ : PrimitiveComplexCharacter) :
    (∑ n ∈ range χ.modulus, χ.character (n : ZMod χ.modulus)) = 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hsum : (∑ n ∈ range χ.modulus, χ.character (n : ZMod χ.modulus)) =
      ∑ a : ZMod χ.modulus, χ.character a := by
    apply sum_bij (t := (univ : Finset (ZMod χ.modulus)))
      (fun (n : ℕ) _ => (n : ZMod χ.modulus))
    · intro n hn
      exact mem_univ _
    · intro n hn m hm he
      have h := congrArg ZMod.val he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),
        ZMod.val_natCast_of_lt (mem_range.mp hm)] using h
    · intro a ha
      exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · intro n hn
      rfl
  rw [hsum]
  exact MulChar.sum_eq_zero_of_ne_one χ.nontrivial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.period_blocks_sum (χ : PrimitiveComplexCharacter) (k : ℕ) :
    (∑ n ∈ range (k * χ.modulus), χ.character (n : ZMod χ.modulus)) = 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, zero_add]
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      using χ.period_sum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.prefix_remainder (χ : PrimitiveComplexCharacter) (N : ℕ) :
    (∑ n ∈ range N, χ.character (n : ZMod χ.modulus)) =
      ∑ n ∈ range (N % χ.modulus), χ.character (n : ZMod χ.modulus) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hN : N = (N / χ.modulus) * χ.modulus + N % χ.modulus := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  conv_lhs => rw [hN]
  rw [sum_range_add, χ.period_blocks_sum, zero_add]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.prefix_bound (χ : PrimitiveComplexCharacter) (N : ℕ) :
    ‖∑ n ∈ range N, χ.character (n : ZMod χ.modulus)‖ ≤ χ.modulus := by
  rw [χ.prefix_remainder]
  calc
    _ ≤ ∑ n ∈ range (N % χ.modulus), ‖χ.character (n : ZMod χ.modulus)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range (N % χ.modulus), (1 : ℝ) := sum_le_sum (fun _ _ => χ.character.norm_le_one _)
    _ = (N % χ.modulus : ℕ) := by simp
    _ ≤ (χ.modulus : ℝ) := by exact_mod_cast (Nat.mod_lt N χ.positive).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.prefix_Icc_bound (χ : PrimitiveComplexCharacter) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ.character (n : ZMod χ.modulus)‖ ≤ χ.modulus + 1 := by
  have he : (∑ n ∈ range (N + 1), χ.character (n : ZMod χ.modulus)) =
      χ.character 0 + ∑ n ∈ Icc 1 N, χ.character (n : ZMod χ.modulus) := by
    rw [Nat.range_succ_eq_Icc_zero,
      ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), sum_insert (by simp)]
    simp
  have hb := χ.prefix_bound (N + 1)
  have hn := norm_sub_le (∑ n ∈ range (N + 1), χ.character (n : ZMod χ.modulus)) (χ.character 0)
  rw [he] at hn hb
  simpa only [add_sub_cancel_left] using hn.trans
    (add_le_add hb (χ.character.norm_le_one 0))
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open MeasureTheory Filter
open scoped Classical BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lSeries_norm_bound_re_two (f : ℕ → ℂ)
    (hf : ∀ n : ℕ, n ≠ 0 → ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re hf (by rw [hs]; norm_num)
  have hpoint (n : ℕ) : ‖LSeries.term f s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    rw [LSeries.norm_term_eq, hs, Real.rpow_two]
    split_ifs with hn
    · simp [hn]
    · exact div_le_div_of_nonneg_right (hf n hn) (sq_nonneg _)
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 :=
      hsum.norm.tsum_le_tsum hpoint hasSum_zeta_two.summable
    _ = _ := hasSum_zeta_two.tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_lower_re_two (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : s.re = 2) : 1 / 3 ≤ ‖χ.L s‖ := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  let f : ℕ → ℂ := fun n => χ.character (n : ZMod χ.modulus) * ArithmeticFunction.moebius n
  have hf (n : ℕ) (hn : n ≠ 0) : ‖f n‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    exact (mul_le_mul (χ.character.norm_le_one _) hm (norm_nonneg _) (by norm_num)).trans_eq
      (one_mul 1)
  have hb := lSeries_norm_bound_re_two f hf s hs
  have he : χ.L s * LSeries f s = 1 := by
    rw [PrimitiveComplexCharacter.L, DirichletCharacter.LFunction_eq_LSeries _ (by rw [hs]; norm_num)]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ.character (by rw [hs]; norm_num)
  have hn := congrArg norm he
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by
    have h := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have hmul := mul_le_mul_of_nonneg_left (hb.trans hpi) (norm_nonneg (χ.L s))
  rw [hn] at hmul
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.partial_sum_bigO (χ : PrimitiveComplexCharacter) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ.character (n : ZMod χ.modulus)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (χ.modulus + 1 : ℝ)
  filter_upwards with N
  simpa using χ.prefix_Icc_bound N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_integral_right (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) :
    χ.L s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  rw [PrimitiveComplexCharacter.L, DirichletCharacter.LFunction_eq_LSeries _ hs]
  apply LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith)
    (χ.character.LSeriesSummable_of_one_lt_re hs)
  simpa only [Real.rpow_zero] using χ.partial_sum_bigO
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterSummatory (χ : PrimitiveComplexCharacter) (t : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator
    (fun t => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_zero (χ : PrimitiveComplexCharacter) {t : ℝ} (ht : t ≤ 1) :
    characterSummatory χ t = 0 := by simp [characterSummatory, not_lt.mpr ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_bound (χ : PrimitiveComplexCharacter) (t : ℝ) :
    ‖characterSummatory χ t‖ ≤ χ.modulus + 1 := by
  by_cases ht : 1 < t
  · simpa [characterSummatory, ht] using χ.prefix_Icc_bound ⌊t⌋₊
  · rw [characterSummatory_zero χ (le_of_not_gt ht), norm_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_locallyIntegrable (χ : PrimitiveComplexCharacter) :
    LocallyIntegrableOn (characterSummatory χ) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  refine ⟨Icc (t / 2) (t + 1), nhdsWithin_le_nhds
    (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  have hi := integrableOn_mul_sum_Icc
    (fun n => χ.character (n : ZMod χ.modulus)) (m := 1)
    (show 0 ≤ t / 2 by linarith) (b := t + 1)
    (show IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Icc (t / 2) (t + 1)) from
      continuousOn_const.integrableOn_Icc)
  simp only [one_mul] at hi
  exact hi.indicator measurableSet_Ioi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_bigO (χ : PrimitiveComplexCharacter) :
    characterSummatory χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (χ.modulus + 1 : ℝ)
  filter_upwards with t
  simpa using characterSummatory_bound χ t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_zero_bigO (χ : PrimitiveComplexCharacter) (b : ℝ) :
    characterSummatory χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with t ht
  simp [characterSummatory_zero χ ht.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterSummatory_mellin (χ : PrimitiveComplexCharacter) (s : ℂ) :
    mellin (characterSummatory χ) (-s) = ∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-s - 1) * characterSummatory χ t
  have hF (t : ℝ) (ht : t ≤ 1) : F t = 0 := by
    simp [F, characterSummatory_zero χ ht]
  change (∫ t in Ioi (0 : ℝ), F t) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => hF t (by
    simp only [mem_Ioi, not_lt] at ht; linarith))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi (1 : ℝ)) (fun t ht => hF t (le_of_not_gt ht))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [F, characterSummatory, indicator_of_mem ht]
  rw [show -s - 1 = -(s + 1) by ring]
  exact mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterMellinL (χ : PrimitiveComplexCharacter) (s : ℂ) : ℂ :=
  s * mellin (characterSummatory χ) (-s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterMellinL_differentiableAt (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : 0 < s.re) : DifferentiableAt ℂ (characterMellinL χ) s := by
  have hm := mellin_differentiableAt_of_isBigO_rpow
    (characterSummatory_locallyIntegrable χ) (characterSummatory_bigO χ)
    (s := -s) (by simpa using neg_neg_of_pos hs)
    (characterSummatory_zero_bigO χ (-s.re - 1)) (by simp)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterMellinL_eq_L (χ : PrimitiveComplexCharacter) (s : ℂ) (hs : 0 < s.re) :
    characterMellinL χ s = χ.L s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (characterMellinL χ) {s : ℂ | 0 < s.re} :=
    (show DifferentiableOn ℂ (characterMellinL χ) {s : ℂ | 0 < s.re} from
      fun s hs => (characterMellinL_differentiableAt χ s hs).differentiableWithinAt).analyticOnNhd hopen
  have hg : AnalyticOnNhd ℂ χ.L {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction χ.nontrivial).differentiableOn.analyticOnNhd hopen
  have he : characterMellinL χ =ᶠ[𝓝 (2 : ℂ)] χ.L := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    rw [characterMellinL, characterSummatory_mellin, χ.L_integral_right z hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected (by norm_num : (2 : ℂ) ∈ {s : ℂ | 0 < s.re})
    he hs
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open MeasureTheory Set
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_integral_positive (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) :
    χ.L s = s * ∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1)) := by
  rw [← characterMellinL_eq_L χ s hs, characterMellinL, characterSummatory_mellin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_norm_bound_positive (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 0 < s.re) :
    ‖χ.L s‖ ≤ ‖s‖ * ((χ.modulus : ℝ) + 1) / s.re := by
  have hg : IntegrableOn (fun t : ℝ => ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1))
      (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hmean : ‖∫ t in Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character (n : ZMod χ.modulus)) *
        (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [show -(s.re + 1) = -s.re - 1 by ring]
    exact mul_le_mul_of_nonneg_right (χ.prefix_Icc_bound _) (Real.rpow_nonneg ht0.le _)
  have heval : (∫ t in Ioi (1 : ℝ), ((χ.modulus : ℝ) + 1) * t ^ (-s.re - 1)) =
      ((χ.modulus : ℝ) + 1) / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1)]
    simp only [Real.one_rpow]
    field_simp [hs.ne']
    ring
  rw [χ.L_integral_positive s hs, norm_mul]
  calc
    _ ≤ ‖s‖ * (((χ.modulus : ℝ) + 1) / s.re) :=
      mul_le_mul_of_nonneg_left (hmean.trans_eq heval) (norm_nonneg _)
    _ = _ := by ring
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Metric Set MeromorphicOn
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterZeroCenter (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterLocalZeroMass (χ : PrimitiveComplexCharacter) (t : ℝ) : ℤ :=
  ∑ᶠ z, divisor χ.L (closedBall (characterZeroCenter t) (13 / 8 : ℝ)) z
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Metric Set MeromorphicOn
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_analytic (χ : PrimitiveComplexCharacter) (z : ℂ) :
    AnalyticAt ℂ χ.L z := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact (DirichletCharacter.differentiable_LFunction χ.nontrivial).analyticAt z
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Metric Set
open scoped BigOperators Classical
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Metric Set
open scoped BigOperators Classical
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open scoped BigOperators
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Filter Set
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def PrimitiveComplexCharacter.inverse (χ : PrimitiveComplexCharacter) :
    PrimitiveComplexCharacter := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact {
    modulus := χ.modulus
    positive := χ.positive
    character := χ.character⁻¹
    primitive := by
      simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        using χ.primitive
    nontrivial := inv_ne_one.mpr χ.nontrivial }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def PrimitiveComplexCharacter.completed (χ : PrimitiveComplexCharacter) : ℂ → ℂ :=
  @DirichletCharacter.completedLFunction χ.modulus ⟨χ.positive.ne'⟩ χ.character
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Filter Set
open scoped Topology
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Set
open scoped BigOperators Classical
end Ostmann
end OAI
namespace OAI
noncomputable section
open scoped Classical BigOperators
namespace SevenEighths.CenteredMomentFirstSecondLossParameters
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def depth (Mcap σ:ℝ):ℕ:=⌈2*Mcap/σ⌉₊+1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma depth_covers (Mcap σ:ℝ)(hσ:0 < σ):Mcap < (depth Mcap σ:ℝ)*σ/2 := by
  have hh:=Nat.le_ceil (2*Mcap/σ)
  have hn:2*Mcap ≤ (⌈2*Mcap/σ⌉₊:ℝ)*σ:=(div_le_iff₀ hσ).mp hh
  simp only [depth,Nat.cast_add,Nat.cast_one]
  nlinarith
end SevenEighths.CenteredMomentFirstSecondLossParameters
namespace SevenEighths.CenteredMomentSuccessorPaidParameters
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edge (epsChild epsRemove delta epsilon delta1 delta2 theta kappa mesh : ℝ) : ℝ :=
  epsChild+epsRemove+2*delta+epsilon+delta2+delta1/6+kappa*mesh+7*theta/3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exceptional (sigma deltafr epsilon delta B theta : ℝ) : ℝ :=
  3*sigma+5*deltafr/6+2*epsilon+2*delta+2*(5*B+1)*theta
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mesh_cost (kappa reserve : ℝ) (hk : 0 ≤ kappa) (hr : 0 ≤ reserve) :
    kappa*(reserve/(kappa+1)) ≤ reserve := by
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < kappa+1)).mpr
  nlinarith
end SevenEighths.CenteredMomentSuccessorPaidParameters
namespace SevenEighths.CenteredMomentEnergyWidthSchedule
open CenteredMomentSuccessorPaidParameters CenteredMomentFirstSecondLossParameters
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def amplification (ε:ℝ):ℝ := min 1 (ε/16000)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def count (M ε:ℝ):ℕ := depth M (amplification ε)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scale (M B ε:ℝ):ℝ := (count M ε:ℝ)+M+10*B+30
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reserve (M B ε:ℝ):ℝ :=
  min (amplification ε/100) (ε/(1000000*scale M B ε))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mesh (M B κ ε:ℝ):ℝ := reserve M B ε/(κ+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def width (M B ε:ℝ)(k:ℕ):ℝ := reserve M B ε/16+(k:ℝ)*amplification ε/2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def loss (M B ε:ℝ)(k:ℕ):ℝ := reserve M B ε+64*(k:ℝ)*reserve M B ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounds (M B κ ε:ℝ)(hM:0 ≤ M)(hB:0 ≤ B)(hκ:0 ≤ κ)(hε:0 < ε):
    0 < amplification ε ∧ amplification ε ≤ 1 ∧ amplification ε ≤ ε/16000 ∧
    0 < reserve M B ε ∧ 0 < mesh M B κ ε ∧ mesh M B κ ε ≤ reserve M B ε ∧
    κ*mesh M B κ ε ≤ reserve M B ε ∧
    20*reserve M B ε ≤ amplification ε/2 ∧
    M < width M B ε (count M ε) ∧
    loss M B ε (count M ε) ≤ ε/1000 :=by
  have hs:0 < amplification ε:=lt_min (by norm_num) (by positivity)
  have hs1:amplification ε ≤ 1:=min_le_left _ _
  have hse:amplification ε ≤ ε/16000:=min_le_right _ _
  have hn:0 ≤ (count M ε:ℝ):=Nat.cast_nonneg _
  have hL:0 < scale M B ε:=by unfold scale;positivity
  have hr:0 < reserve M B ε:=lt_min (by positivity) (by positivity)
  have hrs:reserve M B ε ≤ amplification ε/100:=min_le_left _ _
  have hre:reserve M B ε ≤ ε/(1000000*scale M B ε):=min_le_right _ _
  have hp:reserve M B ε*(1000000*scale M B ε) ≤ ε:=
    (le_div_iff₀ (by positivity)).mp hre
  have hnL:(count M ε:ℝ) ≤ scale M B ε:=by unfold scale;linarith
  have h1L:1 ≤ scale M B ε:=by unfold scale;linarith
  have hnR:(count M ε:ℝ)*reserve M B ε ≤ ε/1000000:=by
    have hh:=mul_le_mul_of_nonneg_right hnL hr.le
    nlinarith
  have hR:reserve M B ε ≤ ε/1000000:=by
    have hh:=mul_le_mul_of_nonneg_right h1L hr.le
    nlinarith
  have hm:0 < mesh M B κ ε:=by unfold mesh;positivity
  have hmr:mesh M B κ ε ≤ reserve M B ε:=by
    unfold mesh
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hkm:κ*mesh M B κ ε ≤ reserve M B ε:=mesh_cost κ _ hκ hr.le
  have hw:M < width M B ε (count M ε):=by
    have hd:=depth_covers M (amplification ε) hs
    change M < (count M ε:ℝ)*amplification ε/2 at hd
    unfold width
    linarith
  refine ⟨hs,hs1,hse,hr,hm,hmr,hkm,by linarith,hw,?_⟩
  unfold loss
  linarith
end SevenEighths.CenteredMomentEnergyWidthSchedule
end
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszPrimeTest (u : ℝ) : ℂ := (max (1 - u) 0 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszMellinKernel (s : ℂ) : ℂ := 1 / (s * (s + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszPrimeTest_continuous : Continuous rieszPrimeTest := by
  unfold rieszPrimeTest
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszPrimeTest_hasMellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin rieszPrimeTest s (rieszMellinKernel s) := by
  let f : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => 1)
  let g : ℝ → ℂ := indicator (Ioc 0 1) (fun u => (u : ℂ) ^ (1 : ℂ))
  have hf : HasMellin f s (1 / s) := hasMellin_one_Ioc hs
  have hg : HasMellin g s (1 / (s + 1)) :=
    hasMellin_cpow_Ioc 1 (by simpa using (show 0 < s.re + 1 by linarith))
  have hsub := hasMellin_sub hf.1 hg.1
  rw [hf.2, hg.2] at hsub
  have heq : EqOn (fun u => f u - g u) rieszPrimeTest (Ioi 0) := by
    intro u hu
    change 0 < u at hu
    by_cases hle : u ≤ 1
    · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, hle⟩
      simp [f, g, hm, rieszPrimeTest,
        max_eq_left (sub_nonneg.mpr hle), Complex.ofReal_sub]
    · have hn : u ∉ Ioc (0 : ℝ) 1 := fun h => hle h.2
      simp [f, g, indicator_of_notMem hn, rieszPrimeTest,
        max_eq_right (by linarith : 1 - u ≤ 0)]
  refine ⟨hsub.1.congr_fun (fun u hu =>
    congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu)) measurableSet_Ioi, ?_⟩
  have hi : mellin rieszPrimeTest s = mellin (fun u => f u - g u) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu).symm
  rw [hi, hsub.2]
  have hsn : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  dsimp [rieszMellinKernel]
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinKernel_line_bound (σ t : ℝ) (hσ : 1 ≤ σ) :
    ‖rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (1 + |t|) ^ (-(2 : ℝ)) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have h1 : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re, hsre] at hh
    linarith
  have ht1 : |t| ≤ ‖s‖ := by simpa only [hsim] using Complex.abs_im_le_norm s
  have ht2 : |t| ≤ ‖s + 1‖ := by simpa [hsim] using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |t| := by positivity
  have hp : (1 + |t|) ^ 2 ≤ 4 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |t| ≤ 2 * ‖s‖ by linarith)
      (show 1 + |t| ≤ 2 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  change ‖1 / (s * (s + 1))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
    Real.rpow_two]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinKernel_verticalIntegrable (σ : ℝ) (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable rieszMellinKernel σ := by
  have hmajor : Integrable (fun t : ℝ => 4 * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul 4
  have hc : Continuous (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    unfold rieszMellinKernel
    apply continuous_const.div
    · fun_prop
    · intro t
      apply mul_ne_zero
      · intro h
        have hh := congrArg Complex.re h
        simp at hh
        linarith
      · intro h
        have hh := congrArg Complex.re h
        simp at hh
        linarith
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using rieszMellinKernel_line_bound σ t hσ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszPrimeTest_mellin_inversion (σ x : ℝ) (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ rieszMellinKernel x = rieszPrimeTest x := by
  have hσp : 0 < σ := by linarith
  have hF : Complex.VerticalIntegrable (mellin rieszPrimeTest) σ := by
    have hfun : (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
      funext t
      exact (rieszPrimeTest_hasMellin _ (by simpa using hσp)).2
    change Integrable (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I))
    rw [hfun]
    exact rieszMellinKernel_verticalIntegrable σ hσ
  have hi := mellinInv_mellin_eq σ rieszPrimeTest hx
    (rieszPrimeTest_hasMellin (σ : ℂ) hσp).1 hF rieszPrimeTest_continuous.continuousAt
  rw [← hi]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [(rieszPrimeTest_hasMellin ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσp)).2]
end Ostmann
end OAI
namespace OAI.Ostmann
open Complex MeasureTheory Set
open scoped BigOperators Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterMangoldtCoefficient (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  χ.character (n : ZMod χ.modulus) * (ArithmeticFunction.vonMangoldt n : ℂ)
end OAI.Ostmann
namespace OAI.Ostmann
open Complex MeasureTheory Set
open scoped BigOperators Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.mangoldt_LSeries_eq (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (characterMangoldtCoefficient χ) s = -deriv χ.L s / χ.L s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  change LSeries (characterMangoldtCoefficient χ) s =
    -deriv (DirichletCharacter.LFunction χ.character) s / DirichletCharacter.LFunction χ.character s
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ.character hs,
    DirichletCharacter.LFunction_eq_LSeries χ.character hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ.character hs
end OAI.Ostmann
namespace OAI.Ostmann
open Complex MeasureTheory Set
open scoped BigOperators Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PrimitiveComplexCharacter.L_ne_zero_one_le_re (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 1 ≤ z.re) : χ.L z ≠ 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ.character (.inl χ.nontrivial) hz
end OAI.Ostmann
namespace OAI
namespace Ostmann
open Complex MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszMellinLine (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinLine_re (σ t : ℝ) : (rieszMellinLine σ t).re = σ := by
  simp [rieszMellinLine]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinLine_continuous (σ : ℝ) : Continuous (rieszMellinLine σ) := by
  unfold rieszMellinLine
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinKernel_analyticAt_pos (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ rieszMellinKernel s := by
  unfold rieszMellinKernel
  apply (analyticAt_const (v := (1 : ℂ))).div
    ((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) s).mul
      ((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) s).add
        (analyticAt_const (v := (1 : ℂ)))))
  apply mul_ne_zero
  · intro h
    change s = 0 at h
    simp [h] at hs
  · intro h
    change s + 1 = 0 at h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszVerticalWeight (X σ t : ℝ) : ℂ :=
  (X : ℂ) ^ rieszMellinLine σ t * rieszMellinKernel (rieszMellinLine σ t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszVerticalWeight_continuous (X σ : ℝ) (hX : 0 < X) (hσ : 0 < σ) :
    Continuous (rieszVerticalWeight X σ) := by
  apply Continuous.mul
  · exact (rieszMellinLine_continuous σ).const_cpow (.inl (by exact_mod_cast hX.ne'))
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact ((rieszMellinKernel_analyticAt_pos _ (by simpa [rieszMellinLine] using hσ)).continuousAt).comp
      (rieszMellinLine_continuous σ).continuousAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszVerticalWeight_norm (X σ t : ℝ) (hX : 0 < X) :
    ‖rieszVerticalWeight X σ t‖ = X ^ σ * ‖rieszMellinKernel (rieszMellinLine σ t)‖ := by
  rw [rieszVerticalWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    rieszMellinLine_re]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszVerticalWeight_integrable (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) :
    Integrable (rieszVerticalWeight X σ) := by
  have hk : Integrable (fun t => rieszMellinKernel (rieszMellinLine σ t)) :=
    rieszMellinKernel_verticalIntegrable σ hσ
  apply (hk.norm.const_mul (X ^ σ)).mono'
    (rieszVerticalWeight_continuous X σ hX (by linarith)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (rieszVerticalWeight_norm X σ t hX).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterMangoldt_riesz_term_norm (χ : PrimitiveComplexCharacter)
    (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq, rieszMellinLine]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterMangoldt_riesz_term_continuous (χ : PrimitiveComplexCharacter)
    (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div ((rieszMellinLine_continuous σ).const_cpow
      (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
        (.inl (by exact_mod_cast hn)))
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterRieszMean (χ : PrimitiveComplexCharacter) (X : ℝ) : ℂ :=
  ∑' n : ℕ, characterMangoldtCoefficient χ n * rieszPrimeTest (n / X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def characterRieszVerticalTerm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n *
    rieszVerticalWeight X σ t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszVerticalTerm_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) :
    ‖characterRieszVerticalTerm χ X σ n t‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ *
        ‖rieszVerticalWeight X σ t‖ := by
  rw [characterRieszVerticalTerm, norm_mul, characterMangoldt_riesz_term_norm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszVerticalTerm_integrable (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    Integrable (characterRieszVerticalTerm χ X σ n) := by
  apply ((rieszVerticalWeight_integrable X σ hX hσ).norm.const_mul
    ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖).mono'
  · exact ((characterMangoldt_riesz_term_continuous χ σ n).mul
      (rieszVerticalWeight_continuous X σ hX (by linarith))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => (characterRieszVerticalTerm_norm χ X σ n t).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszVerticalTerm_summable_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n => ∫ t : ℝ, ‖characterRieszVerticalTerm χ X σ n t‖) := by
  have hsum : LSeriesSummable (characterMangoldtCoefficient χ) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by simpa [rieszMellinLine] using hσ)
  have hs := hsum.norm.mul_right (∫ t : ℝ, ‖rieszVerticalWeight X σ t‖)
  apply hs.congr
  intro n
  simp only [characterRieszVerticalTerm_norm, integral_const_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterMangoldt_riesz_term_inversion (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, characterRieszVerticalTerm χ X σ n t) =
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / X) := by
  by_cases hn : n = 0
  · subst n
    simp [characterRieszVerticalTerm, characterMangoldtCoefficient]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkernel (t : ℝ) : characterRieszVerticalTerm χ X σ n t =
      characterMangoldtCoefficient χ n *
        (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
          rieszMellinKernel (rieszMellinLine σ t) := by
    rw [characterRieszVerticalTerm, LSeries.term_of_ne_zero hn, rieszVerticalWeight,
      Complex.cpow_neg, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
    push_cast
    ring
  simp_rw [hkernel, mul_assoc]
  rw [integral_const_mul]
  have hinv := rieszPrimeTest_mellin_inversion σ ((n : ℝ) / X) hσ (div_pos hnR hX)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
      rieszMellinKernel (rieszMellinLine σ t)) = _ at hinv
  rw [← hinv]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszMean_eq_vertical_logDerivative (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 < σ) :
    characterRieszMean χ X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        (-logDeriv χ.L (rieszMellinLine σ t)) * rieszVerticalWeight X σ t := by
  unfold characterRieszMean
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t :=
      tsum_congr (fun n => (characterMangoldt_riesz_term_inversion χ X σ hX hσ.le n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑' n : ℕ, characterRieszVerticalTerm χ X σ n t := by
      rw [integral_tsum_of_summable_integral_norm
        (characterRieszVerticalTerm_integrable χ X σ hX hσ.le)
        (characterRieszVerticalTerm_summable_norm χ X σ hσ)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [show (∑' n : ℕ, characterRieszVerticalTerm χ X σ n t) =
        LSeries (characterMangoldtCoefficient χ) (rieszMellinLine σ t) * rieszVerticalWeight X σ t from tsum_mul_right]
      rw [χ.mangoldt_LSeries_eq _ (by simpa [rieszMellinLine] using hσ)]
      simp only [logDeriv_apply, neg_div]
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open scoped BigOperators ComplexOrder
open Complex LSeries
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_one_eq_vonMangoldt :
    ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) = ArithmeticFunction.vonMangoldt := by
  funext n
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_vonMangoldt_series_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ)‖ ≤ 1 / (s - 1) + C := by
  let F := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)
  have hcont : ContinuousOn (fun s : ℝ => F (s : ℂ)) (Set.Icc 1 2) := by
    apply ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1) |>.comp
      Complex.continuous_ofReal.continuousOn
    intro s hs
    exact hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs hs2
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hunit
    (show (s : ℂ) ∈ {z : ℂ | 1 < z.re} by exact hs)
  rw [residue_one_eq_vonMangoldt] at heq
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at heq
  have he : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) =
      F (s : ℂ) + 1 / ((s : ℂ) - 1) := by
    change F (s : ℂ) = _ at heq
    rw [heq]
    ring
  have hnorm : ‖1 / ((s : ℂ) - 1)‖ = 1 / (s - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [he]
  have hb := norm_add_le (F (s : ℂ)) (1 / ((s : ℂ) - 1))
  rw [hnorm] at hb
  have hg := hM s ⟨hs.le, hs2⟩
  have hMabs := le_abs_self M
  linarith
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex LSeries
open scoped ComplexOrder
 theorem character_logDeriv_right_pole_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), 1 < s.re → s.re ≤ 2 →
      ‖logDeriv χ.L s‖ ≤ 1 / (s.re - 1) + C := by
  obtain ⟨C, hC, hb⟩ := exists_vonMangoldt_series_bound
  refine ⟨C, hC, ?_⟩
  intro χ s hs hs2
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have ha : LSeriesSummable a (s.re : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character hs
  have hsame (n : ℕ) : ‖LSeries.term a s n‖ = ‖LSeries.term a (s.re : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  have hn (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term a (s.re : ℂ) n‖ := by
    rw [← hsame n]
    apply LSeries.norm_term_le
    change ‖χ.character (n : ZMod χ.modulus) * a n‖ ≤ ‖a n‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  have hr (n : ℕ) : ‖LSeries.term a (s.re : ℂ) n‖ =
      (LSeries.term a (s.re : ℂ) n).re := by
    have hp : (0 : ℂ) ≤ a n := by
      change (0 : ℂ) ≤ (ArithmeticFunction.vonMangoldt n : ℂ)
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hh := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (LSeries.term_nonneg hp s.re))
    simpa only [Complex.ofReal_re] using hh.symm
  calc
    _ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s hs, logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ := norm_tsum_le_tsum_norm ht.norm
    _ ≤ ∑' n, ‖LSeries.term a (s.re : ℂ) n‖ := ht.norm.tsum_le_tsum hn ha.norm
    _ = (LSeries a (s.re : ℂ)).re := by simp_rw [hr]; exact (Complex.re_tsum ha).symm
    _ ≤ ‖LSeries a (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ _ := hb s.re hs hs2
end Ostmann
end OAI
namespace OAI.Ostmann
open Complex MeasureTheory Set
open scoped BigOperators Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))
end OAI.Ostmann
namespace OAI.Ostmann
open Complex MeasureTheory Set
open scoped BigOperators Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rectangleBoundaryIntegral_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : AnalyticOnNhd ℂ f (uIcc a b ×ℂ uIcc c d)) :
    rectangleBoundaryIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) (by simpa using hf.differentiableOn)
  simpa [rectangleBoundaryIntegral, smul_eq_mul] using h
end OAI.Ostmann
namespace OAI
namespace Ostmann
open Complex Set
open scoped Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszContourWeight (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * rieszMellinKernel s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszContourWeight_analyticAt (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (rieszContourWeight X) s := by
  exact ((differentiable_id.const_cpow (.inl (by exact_mod_cast hX.ne'))).analyticAt s).mul
    (rieszMellinKernel_analyticAt_pos s hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszContour_rectangle_zero (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hne : ∀ s ∈ uIcc a b ×ℂ uIcc c d, χ.L s ≠ 0) :
    rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
      a b c d = 0 := by
  apply rectangleBoundaryIntegral_eq_zero
  intro s hs
  have hspos : 0 < s.re := ha.trans_le ((uIcc_of_le hab) ▸ hs.1).1
  have hl : AnalyticAt ℂ (fun s => -logDeriv χ.L s) s := by
    exact ((χ.L_analytic s).deriv.div (χ.L_analytic s) (hne s hs)).neg
  exact hl.mul (rieszContourWeight_analyticAt X hX s hspos)
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinKernel_im_bound (s : ℂ) (ht : 0 < |s.im|) :
    ‖rieszMellinKernel s‖ ≤ 1 / |s.im| ^ 2 := by
  have hs : 0 < ‖s‖ := ht.trans_le (Complex.abs_im_le_norm s)
  have hs1 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hprod : |s.im| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [pow_two] using mul_le_mul (Complex.abs_im_le_norm s) hs1 ht.le (norm_nonneg s)
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul]
  exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ht) hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rightRieszIntegrand (χ : PrimitiveComplexCharacter)
    (X σ t : ℝ) : ℂ :=
  -logDeriv χ.L (rieszMellinLine σ t) * rieszVerticalWeight X σ t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rightRieszIntegrand_tail : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X σ T : ℝ), 0 < X → 1 < σ → σ ≤ 2 → 0 < T →
      ‖∫ t in Ioi T, rightRieszIntegrand χ X σ t‖ ≤
        (1 / (σ - 1) + C) * X ^ σ / T := by
  obtain ⟨C, hC, hb⟩ := character_logDeriv_right_pole_bound
  refine ⟨C, hC, ?_⟩
  intro χ X σ T hX hσ hσ2 hT
  let K := (1 / (σ - 1) + C) * X ^ σ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, rightRieszIntegrand χ X σ t‖ ≤
      ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := hT.trans ht
    have hlog := hb χ (rieszMellinLine σ t) (by simpa [rieszMellinLine] using hσ) (by simpa [rieszMellinLine] using hσ2)
    simp only [rieszMellinLine_re] at hlog
    have hkernel := rieszMellinKernel_im_bound (rieszMellinLine σ t) (by simpa [rieszMellinLine, abs_of_pos htp] using htp)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, abs_of_pos htp] at hkernel
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X σ t hX]
    calc
      _ ≤ (1 / (σ - 1) + C) * (X ^ σ * (1 / t ^ 2)) := by
        exact mul_le_mul hlog (mul_le_mul_of_nonneg_left hkernel (Real.rpow_nonneg hX.le _))
          (by positivity) (by positivity)
      _ = K * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg htp.le, Real.rpow_two]
        dsimp [K]
        ring
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  dsimp [K]
  ring
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rightRieszIntegrand_negative_tail : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X σ T : ℝ), 0 < X → 1 < σ → σ ≤ 2 → 0 < T →
      ‖∫ t in Iic (-T), rightRieszIntegrand χ X σ t‖ ≤
        (1 / (σ - 1) + C) * X ^ σ / T := by
  obtain ⟨C, hC, hb⟩ := character_logDeriv_right_pole_bound
  refine ⟨C, hC, ?_⟩
  intro χ X σ T hX hσ hσ2 hT
  rw [← integral_comp_neg_Ioi T (rightRieszIntegrand χ X σ)]
  let K := (1 / (σ - 1) + C) * X ^ σ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, rightRieszIntegrand χ X σ (-t)‖ ≤
      ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := hT.trans ht
    have hlog := hb χ (rieszMellinLine σ (-t)) (by simpa [rieszMellinLine] using hσ) (by simpa [rieszMellinLine] using hσ2)
    simp only [rieszMellinLine_re] at hlog
    have hkernel := rieszMellinKernel_im_bound (rieszMellinLine σ (-t)) (by simpa [rieszMellinLine, abs_neg, abs_of_pos htp] using htp)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, abs_neg, abs_of_pos htp] at hkernel
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X σ (-t) hX]
    calc
      _ ≤ (1 / (σ - 1) + C) * (X ^ σ * (1 / t ^ 2)) := by
        exact mul_le_mul hlog (mul_le_mul_of_nonneg_left hkernel (Real.rpow_nonneg hX.le _))
          (by positivity) (by positivity)
      _ = K * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg htp.le, Real.rpow_two]
        dsimp [K]
        ring
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  dsimp [K]
  ring
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem riesz_horizontal_segment_bound (χ : PrimitiveComplexCharacter)
    (X a b t M : ℝ) (hX : 1 ≤ X) (hab : a ≤ b) (ht : 0 < |t|) (hM : 0 ≤ M)
    (hb : ∀ σ ∈ Icc a b, ‖logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (M * X ^ b / t ^ 2) * (b - a) := by
  have hXp : 0 < X := by linarith
  have hpoint : ∀ σ ∈ Ι a b,
      ‖-logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * X ^ b / t ^ 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc a b := by
      have hh := uIoc_subset_uIcc hσ
      rwa [uIcc_of_le hab] at hh
    have hk := rieszMellinKernel_im_bound ((σ : ℂ) + (t : ℂ) * I) (by simpa using ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sq_abs] at hk
    have hx : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσ'.2
    rw [norm_mul, norm_neg, rieszContourWeight, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hXp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hh := mul_le_mul (hb σ hσ') (mul_le_mul hx hk (norm_nonneg _) (Real.rpow_nonneg hXp.le _))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rectangle_vertical_shift_norm_bound (f : ℂ → ℂ) (a b c d : ℝ)
    (hzero : rectangleBoundaryIntegral f a b c d = 0) :
    ‖∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)‖ ≤
      ‖∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)‖ := by
  let R := ∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)
  let L := ∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)
  let U := ∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)
  let D := ∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)
  have he : I * R = I * L + U - D := by
    dsimp [rectangleBoundaryIntegral] at hzero
    dsimp [R, L, U, D]
    linear_combination hzero
  change ‖R‖ ≤ ‖L‖ + ‖U‖ + ‖D‖
  calc
    ‖R‖ = ‖I * R‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖I * L + U - D‖ := by rw [he]
    _ ≤ ‖I * L + U‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖I * L‖ + ‖U‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rightRieszIntegrand_integrable (χ : PrimitiveComplexCharacter)
    (X b : ℝ) (hX : 0 < X) (hb : 1 < b) (hb2 : b ≤ 2) :
    Integrable (rightRieszIntegrand χ X b) := by
  obtain ⟨C, hC, hbound⟩ := character_logDeriv_right_pole_bound
  have hcL : Continuous χ.L := continuous_iff_continuousAt.mpr
    (fun s => (χ.L_analytic s).continuousAt)
  have hcD : Continuous (deriv χ.L) := continuous_iff_continuousAt.mpr
    (fun s => (χ.L_analytic s).deriv.continuousAt)
  have hn (t : ℝ) : χ.L (rieszMellinLine b t) ≠ 0 :=
    χ.L_ne_zero_one_le_re _ (by simpa [rieszMellinLine] using hb.le)
  have hcont : Continuous (rightRieszIntegrand χ X b) := by
    change Continuous (fun t => -(deriv χ.L (rieszMellinLine b t) /
      χ.L (rieszMellinLine b t)) * rieszVerticalWeight X b t)
    exact ((hcD.comp (rieszMellinLine_continuous b)).div
      (hcL.comp (rieszMellinLine_continuous b)) hn).neg.mul
      (rieszVerticalWeight_continuous X b hX (by linarith))
  apply ((rieszVerticalWeight_integrable X b hX hb.le).norm.const_mul
    (1 / (b - 1) + C)).mono' hcont.aestronglyMeasurable
  filter_upwards with t
  rw [rightRieszIntegrand, norm_mul, norm_neg]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [rieszMellinLine_re] using hbound χ (rieszMellinLine b t)
    (by simpa [rieszMellinLine] using hb) (by simpa [rieszMellinLine] using hb2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_three_parts (f : ℝ → ℂ) (hf : Integrable f) (T : ℝ) :
    (∫ t : ℝ, f t) = (∫ t in Iic (-T), f t) + (∫ t in -T..T, f t) +
      (∫ t in Ioi T, f t) := by
  have hfull := intervalIntegral.integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn
  have hseg := intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T)
    hf.integrableOn hf.integrableOn
  linear_combination hseg - hfull
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszMean_truncation : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X b T : ℝ), 0 < X → 1 < b → b ≤ 2 → 0 < T →
      ‖characterRieszMean χ X‖ ≤
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
          2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨C1, hC1, hpos⟩ := rightRieszIntegrand_tail
  obtain ⟨C2, hC2, hneg⟩ := rightRieszIntegrand_negative_tail
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro χ X b T hX hb hb2 hT
  have hp := hpos χ X b T hX hb hb2 hT
  have hn := hneg χ X b T hX hb hb2 hT
  have hf := rightRieszIntegrand_integrable χ X b hX hb hb2
  have hnorm : ‖characterRieszMean χ X‖ ≤ ‖∫ t : ℝ, rightRieszIntegrand χ X b t‖ := by
    rw [characterRieszMean_eq_vertical_logDerivative χ X b hX hb, norm_mul]
    have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hsum : ‖∫ t : ℝ, rightRieszIntegrand χ X b t‖ ≤
      ‖∫ t in Iic (-T), rightRieszIntegrand χ X b t‖ +
      ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
      ‖∫ t in Ioi T, rightRieszIntegrand χ X b t‖ := by
    rw [integral_three_parts _ hf T]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hbase : 0 ≤ X ^ b / T := div_nonneg (Real.rpow_nonneg hX.le _) hT.le
  have hslack := mul_nonneg (show 0 ≤ C1 + C2 by positivity) hbase
  calc
    _ ≤ ‖∫ t in Iic (-T), rightRieszIntegrand χ X b t‖ +
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
        ‖∫ t in Ioi T, rightRieszIntegrand χ X b t‖ := hnorm.trans hsum
    _ ≤ ((1 / (b - 1) + C2) * X ^ b / T) +
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
        ((1 / (b - 1) + C1) * X ^ b / T) :=
      (add_le_add) (add_le_add hn le_rfl) hp
    _ ≤ _ := by
      apply sub_nonneg.mp
      calc
        0 ≤ (C1 + C2) * (X ^ b / T) := hslack
        _ = _ := by ring
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rieszLineMajorant (t : ℝ) : ℝ := 9 * (1 + |t|) ^ (-(2 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszLineMajorant_nonneg (t : ℝ) : 0 ≤ rieszLineMajorant t := by
  unfold rieszLineMajorant
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszLineMajorant_integrable : Integrable rieszLineMajorant := by
  have hp : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (μ := volume) (E := ℝ)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  change Integrable (fun t : ℝ => 9 * (1 + |t|) ^ (-(2 : ℝ)))
  simpa only [Real.norm_eq_abs] using hp.const_mul 9
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rieszMellinKernel_half_strip (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖rieszMellinKernel s‖ ≤ rieszLineMajorant s.im := by
  have h1 : 1 ≤ 2 * ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ 2 * ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith
  have hsp : 0 < ‖s‖ := by linarith
  have hsp1 : 0 < ‖s + 1‖ := by linarith
  have ht1 := Complex.abs_im_le_norm s
  have ht2 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |s.im| := by positivity
  have hp : (1 + |s.im|) ^ 2 ≤ 9 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |s.im| ≤ 3 * ‖s‖ by linarith)
      (show 1 + |s.im| ≤ 3 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul, rieszLineMajorant,
    Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), Real.rpow_two, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem leftRieszIntegrand_segment_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a T M : ℝ), 0 < X → 1 / 2 ≤ a → 0 ≤ M →
      (∀ t ∈ Icc (-T) T, ‖logDeriv χ.L (rieszMellinLine a t)‖ ≤ M) →
      ‖∫ t in Icc (-T) T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
  let J := ∫ t : ℝ, rieszLineMajorant t
  have hJ : 0 ≤ J := integral_nonneg rieszLineMajorant_nonneg
  refine ⟨J + 1, by linarith, ?_⟩
  intro χ X a T M hX ha hM hb
  have hg : Integrable (fun t : ℝ => (M * X ^ a) * rieszLineMajorant t) :=
    rieszLineMajorant_integrable.const_mul _
  have hnorm : ‖∫ t in Icc (-T) T, rightRieszIntegrand χ X a t‖ ≤
      ∫ t in Icc (-T) T, (M * X ^ a) * rieszLineMajorant t := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hk := rieszMellinKernel_half_strip (rieszMellinLine a t) (by simpa [rieszMellinLine] using ha)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add] at hk
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X a t hX]
    have hh := mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le a))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hfull := setIntegral_le_integral hg
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by positivity) (rieszLineMajorant_nonneg t)))
    (s := Icc (-T) T)
  simp only [integral_const_mul] at hnorm hfull
  apply (hnorm.trans hfull).trans
  dsimp only [J] at hJ ⊢
  nlinarith [mul_nonneg hM (Real.rpow_nonneg hX.le a)]
end Ostmann
end OAI
namespace OAI
namespace Ostmann
open Complex MeasureTheory Set
open scoped Interval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem characterRieszMean_rectangle_bound : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a b T M : ℝ),
      1 ≤ X → 1 / 2 ≤ a → a ≤ b → 1 < b → b ≤ 2 → 0 < T → 0 ≤ M →
      (∀ z ∈ uIcc a b ×ℂ uIcc (-T) T, χ.L z ≠ 0) →
      (∀ z ∈ uIcc a b ×ℂ uIcc (-T) T, ‖logDeriv χ.L z‖ ≤ M) →
      ‖characterRieszMean χ X‖ ≤ K * M * X ^ a +
        2 * (M * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨K, hK, hleft⟩ := leftRieszIntegrand_segment_bound
  obtain ⟨C, hC, htrunc⟩ := characterRieszMean_truncation
  refine ⟨K, C, hK, hC, ?_⟩
  intro χ X a b T M hX ha hab hb hb2 hT hM hne hbound
  have hXp : 0 < X := by linarith
  have hpt (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      ‖logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    apply hbound _ ⟨?_, ?_⟩
    · simpa [uIcc_of_le hab] using hσ
    · simpa [uIcc_of_le (show -T ≤ T by linarith)] using ht
  have hl := hleft χ X a T M hXp ha hM (fun t ht => hpt a t ⟨le_rfl, hab⟩ ht)
  have hl' : ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      integral_Icc_eq_integral_Ioc] using hl
  have hu := riesz_horizontal_segment_bound χ X a b T M hX hab
    (by rwa [abs_of_pos hT]) hM (fun σ hσ => hpt σ T hσ ⟨by linarith, le_rfl⟩)
  have hd := riesz_horizontal_segment_bound χ X a b (-T) M hX hab
    (by rwa [abs_neg, abs_of_pos hT]) hM (fun σ hσ => hpt σ (-T) hσ ⟨le_rfl, by linarith⟩)
  rw [neg_sq] at hd
  have hz := rieszContour_rectangle_zero χ X hXp a b (-T) T (by linarith) hab hne
  have hv := rectangle_vertical_shift_norm_bound _ a b (-T) T hz
  change ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ ≤
    ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ + _ + _ at hv
  have hm := htrunc χ X b T hXp hb hb2 hT
  linarith
end Ostmann
end OAI
namespace Bounty
open scoped Topology BigOperators
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCarmichael_of_korselt {n : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1) : IsCarmichael n := by
  intro b hb hcoprime
  refine ⟨?_, hcomp, hn⟩
  change n ∣ b ^ (n - 1) - 1
  by_cases hz : b ^ (n - 1) - 1 = 0
  · simp [hz]
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [Nat.prod_primeFactors_dvd_iff hz]
  intro p hp
  have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpn : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp', ?_, hz⟩
  obtain ⟨k, hk⟩ := hdiv p hp' hpn
  have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hp' (hcoprime.of_dvd_left hpn).symm
  have hpow := hfermat.pow k
  rw [← pow_mul, ← hk, one_pow] at hpow
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hpow)
section
variable
  {s : Finset ℕ}
  {L : ℕ}
  (hprime : ∀ p ∈ s, p.Prime)
  (hcard : 2 ≤ s.card)
  (hL : ∀ p ∈ s, p - 1 ∣ L)
include s L hprime hcard hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCarmichael_prod_of_dvd
    (hprod : L ∣ (∏ p ∈ s, p) - 1) : IsCarmichael (∏ p ∈ s, p) := by
  have hfactor : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hprime
  have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  have hgt : 1 < ∏ p ∈ s, p := Nat.nonempty_primeFactors.mp (hfactor.symm ▸ hnonempty)
  have hsq : Squarefree (∏ p ∈ s, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp)
        (hprime q hq)).mpr hpq)
    · intro p hp
      exact (hprime p hp).squarefree
  have hcomp : ¬ (∏ p ∈ s, p).Prime := by
    intro hp
    have hs : s = {∏ p ∈ s, p} := hfactor.symm.trans hp.primeFactors
    have : s.card = 1 := by
      simpa only [Finset.card_singleton] using congrArg Finset.card hs
    omega
  apply isCarmichael_of_korselt hsq hgt hcomp
  intro p hp hpn
  have hps : p ∈ s := by
    rw [← hfactor]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  exact (hL p hps).trans hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isCarmichael_prod_of_modEq
    (hprod : Nat.ModEq L (∏ p ∈ s, p) 1) : IsCarmichael (∏ p ∈ s, p) := by
  exact isCarmichael_prod_of_dvd hprime hcard hL hprod.symm.dvd'
end
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_subset_product_injective {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) {s | s ⊆ P} := by
  intro s hs t ht hst
  have hs' : ∀ p ∈ s, Nat.Prime p := fun p hp => hP p (hs hp)
  have ht' : ∀ p ∈ t, Nat.Prime p := fun p hp => hP p (ht hp)
  simpa only [Nat.primeFactors_prod hs', Nat.primeFactors_prod ht'] using
    congrArg Nat.primeFactors hst
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_family_card_le_carmichaelCounting {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (A : Finset (Finset ℕ)) (x : ℝ)
    (hsub : ∀ s ∈ A, s ⊆ P)
    (hcar : ∀ s ∈ A, IsCarmichael (∏ p ∈ s, p))
    (hbound : ∀ s ∈ A, ((∏ p ∈ s, p : ℕ) : ℝ) ≤ x) :
    (A.card : ℝ) ≤ Erdos1057.carmichaelCounting x := by
  have hfinite : Set.Finite {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} := by
    apply (Set.finite_Iic ⌊x⌋₊).subset
    intro n hn
    exact Nat.le_floor hn.2
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (A : Set (Finset ℕ)) := by
    intro s hs t ht hst
    exact prime_subset_product_injective hP (hsub s hs) (hsub t ht) hst
  have hcard := Set.ncard_le_ncard_of_injOn
    (fun s : Finset ℕ => ∏ p ∈ s, p)
    (fun s hs => And.intro (hcar s hs) (hbound s hs)) hinj hfinite
  simp only [Set.ncard_coe_finset] at hcard
  unfold Erdos1057.carmichaelCounting
  exact_mod_cast hcard
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lcm_prime_power_le_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : s.Nonempty) (hne : ∀ i ∈ s, f i ≠ 0) {B : ℕ}
    (hbound : ∀ i ∈ s, f i ≤ B) (q : ℕ) :
    q ^ (s.lcm f).factorization q ≤ B := by
  rw [Finset.factorization_lcm hne q]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup s hs (fun i => (f i).factorization q)
  rw [heq]
  exact (Nat.ordProj_le q (hne i hi)).trans (hbound i hi)
section
variable
  {ι : Type*}
  (s : Finset ι)
  (f : ι → ℕ)
  (hne : ∀ i ∈ s, f i ≠ 0)
include ι s f hne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lcm_le_pow_primeFactors_card  {B : ℕ} (hbound : ∀ i ∈ s, f i ≤ B) :
    s.lcm f ≤ B ^ (s.lcm f).primeFactors.card := by
  classical
  by_cases hs : s.Nonempty
  · have hL : s.lcm f ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
    calc
      s.lcm f = ∏ q ∈ (s.lcm f).primeFactors, q ^ (s.lcm f).factorization q :=
        Nat.prod_primeFactors_pow_factorization hL
      _ ≤ ∏ _q ∈ (s.lcm f).primeFactors, B := by
        exact Finset.prod_le_prod' (fun q _ => lcm_prime_power_le_bound s f hs hne hbound q)
      _ = B ^ (s.lcm f).primeFactors.card := by simp
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hempty]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeFactors_lcm_le  {K : ℕ}
    (hsmooth : ∀ i ∈ s, ∀ q : ℕ, q.Prime → q ∣ f i → q ≤ K)
    {q : ℕ} (hq : q ∈ (s.lcm f).primeFactors) : q ≤ K := by
  classical
  by_cases hs : s.Nonempty
  · have hpos : (s.lcm f).factorization q ≠ 0 := Finsupp.mem_support_iff.mp hq
    rw [Finset.factorization_lcm hne q] at hpos
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup s hs (fun i => (f i).factorization q)
    rw [heq] at hpos
    exact hsmooth i hi q (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_factorization_pos hpos)
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hempty] at hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_lcm_le_pow  {B K : ℕ} (hB : 1 ≤ B)
    (hbound : ∀ i ∈ s, f i ≤ B)
    (hsmooth : ∀ i ∈ s, ∀ q : ℕ, q.Prime → q ∣ f i → q ≤ K) :
    s.lcm f ≤ B ^ K := by
  classical
  have hsub : (s.lcm f).primeFactors ⊆ Finset.Icc 1 K := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).one_le,
      primeFactors_lcm_le s f hne hsmooth hq⟩
  have hcard : (s.lcm f).primeFactors.card ≤ K := by
    have h := Finset.card_le_card hsub
    simpa using h
  exact (lcm_le_pow_primeFactors_card s f hne hbound).trans
    (pow_le_pow_right₀ hB hcard)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_smooth_lcm_le  {B K : ℕ} (hB : 1 ≤ B)
    (hbound : ∀ i ∈ s, f i ≤ B)
    (hsmooth : ∀ i ∈ s, ∀ q : ℕ, q.Prime → q ∣ f i → q ≤ K) :
    Real.log ((s.lcm f : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (B : ℝ) := by
  have hL : 0 < ((s.lcm f : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr hne)
  have hbound' : ((s.lcm f : ℕ) : ℝ) ≤ (B : ℝ) ^ K := by
    exact_mod_cast smooth_lcm_le_pow s f hne hB hbound hsmooth
  simpa using Real.log_le_log hL hbound'
end
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primePredecessorLCM (P : Finset ℕ) : ℕ := P.lcm (fun p => p - 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePredecessorLCM_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < primePredecessorLCM P := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  have := (hP p hp).two_le
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem predecessor_dvd_primePredecessorLCM {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    p - 1 ∣ primePredecessorLCM P := Finset.dvd_lcm hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePredecessorLCM_smooth {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {K : ℕ} (hsmooth : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ K)
    {q : ℕ} (hq : q ∈ (primePredecessorLCM P).primeFactors) : q ≤ K := by
  apply primeFactors_lcm_le P (fun p => p - 1) _ hsmooth hq
  intro p hp
  have := (hP p hp).two_le
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_primePredecessorLCM_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {B K : ℕ} (hB : 1 ≤ B) (hbound : ∀ p ∈ P, p - 1 ≤ B)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ K) :
    Real.log (primePredecessorLCM P : ℝ) ≤ (K : ℝ) * Real.log (B : ℝ) := by
  apply log_smooth_lcm_le P (fun p => p - 1) _ hB hbound hsmooth
  intro p hp
  have := (hP p hp).two_le
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_coprime_of_primeFactors_lt {p L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hsmall : ∀ q ∈ L.primeFactors, q < p) : p.Coprime L := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  have hmem : p ∈ L.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (ne_of_gt hL)).mpr ⟨hp, hdiv⟩
  exact (Nat.lt_irrefl p) (hsmall p hmem)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_zmod_units_le {L : ℕ} (hL : 0 < L) : Nat.card (ZMod L)ˣ ≤ L := by
  let : NeZero L := ⟨ne_of_gt hL⟩
  have h := Nat.card_le_card_of_injective (fun u : (ZMod L)ˣ => (u : ZMod L))
    Units.val_injective
  simpa only [Nat.card_zmod] using h
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_positive_nat_finset_le_floor {S : Finset ℕ} {x : ℝ}
    (hpos : ∀ p ∈ S, 0 < p) (hbound : ∀ p ∈ S, (p : ℝ) ≤ x) :
    S.card ≤ ⌊x⌋₊ := by
  have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hpos p hp, Nat.le_floor (hbound p hp)⟩
  simpa using Finset.card_le_card hsub
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_interval_card_le_floor {S : Finset ℕ} {y : ℝ}
    (hprime : ∀ p ∈ S, p.Prime) (hbound : ∀ p ∈ S, (p : ℝ) ≤ 5 * y) :
    S.card ≤ ⌊5 * y⌋₊ :=
  card_positive_nat_finset_le_floor (fun p hp => (hprime p hp).pos) hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_interval_card_le {S : Finset ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hprime : ∀ p ∈ S, p.Prime) (hbound : ∀ p ∈ S, (p : ℝ) ≤ 5 * y) :
    (S.card : ℝ) ≤ 5 * y := by
  have hcard : (S.card : ℝ) ≤ (⌊5 * y⌋₊ : ℝ) := by
    exact_mod_cast prime_interval_card_le_floor hprime hbound
  exact hcard.trans (Nat.floor_le (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_primePredecessorLCM_le_real {P : Finset ℕ} {y δ : ℝ}
    (hy : 1 ≤ y) (hprime : ∀ p ∈ P, p.Prime)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ 5 * y)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ y ^ δ) :
    Real.log (primePredecessorLCM P : ℝ) ≤ y ^ δ * Real.log (5 * y) := by
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hB : 1 ≤ ⌊5 * y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hbound' : ∀ p ∈ P, p - 1 ≤ ⌊5 * y⌋₊ := by
    intro p hp
    exact (Nat.sub_le p 1).trans (Nat.le_floor (hbound p hp))
  have hsmooth' : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ≤ ⌊y ^ δ⌋₊ := by
    intro p hp q hq hdiv
    exact Nat.le_floor (hsmooth p hp q hq hdiv)
  have hlog := log_primePredecessorLCM_le hprime hB hbound' hsmooth'
  have hBpos : (0 : ℝ) < (⌊5 * y⌋₊ : ℕ) := by exact_mod_cast hB
  have hBreal : (⌊5 * y⌋₊ : ℝ) ≤ 5 * y := Nat.floor_le (by positivity)
  have hKreal : (⌊y ^ δ⌋₊ : ℝ) ≤ y ^ δ :=
    Nat.floor_le (Real.rpow_nonneg hypos.le _)
  have hlogB : 0 ≤ Real.log (⌊5 * y⌋₊ : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hB
  exact hlog.trans (mul_le_mul hKreal (Real.log_le_log hBpos hBreal)
    hlogB (Real.rpow_nonneg hypos.le _))
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dirichletOfUnitCharacter {L : ℕ} (ξ : (ZMod L)ˣ →* ℂ) :
    DirichletCharacter ℂ L :=
  MulChar.ofUnitHom ξ.toHomUnits
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichletOfUnitCharacter_apply {L : ℕ} (ξ : (ZMod L)ˣ →* ℂ)
    (u : (ZMod L)ˣ) : dirichletOfUnitCharacter ξ (u : ZMod L) = ξ u := by
  exact MulChar.ofUnitHom_coe ξ.toHomUnits u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichletOfUnitCharacter_eq_one_iff {L : ℕ} (ξ : (ZMod L)ˣ →* ℂ) :
    dirichletOfUnitCharacter ξ = 1 ↔ ξ = 1 := by
  constructor
  · intro h
    ext u
    have hu := congrArg (fun χ : DirichletCharacter ℂ L => χ (u : ZMod L)) h
    simpa only [dirichletOfUnitCharacter_apply, MulChar.one_apply_coe,
      MonoidHom.one_apply] using hu
  · intro h
    apply MulChar.ext
    intro u
    rw [dirichletOfUnitCharacter_apply, MulChar.one_apply_coe, h, MonoidHom.one_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichletOfUnitCharacter_ne_one {L : ℕ} {ξ : (ZMod L)ˣ →* ℂ}
    (hξ : ξ ≠ 1) : dirichletOfUnitCharacter ξ ≠ 1 :=
  fun h => hξ ((dirichletOfUnitCharacter_eq_one_iff ξ).mp h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichletOfUnitCharacter_apply_label {L : ℕ} (ξ : (ZMod L)ˣ →* ℂ)
    {g : ℕ → (ZMod L)ˣ} {p : ℕ} (hcompat : (g p : ZMod L) = p) :
    dirichletOfUnitCharacter ξ (p : ZMod L) = ξ (g p) := by
  rw [← hcompat, dirichletOfUnitCharacter_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichletOfUnitCharacter_sum_eq {L : ℕ} (ξ : (ZMod L)ˣ →* ℂ)
    (S : Finset ℕ) (g : ℕ → (ZMod L)ˣ)
    (hcompat : ∀ p ∈ S, (g p : ZMod L) = p) :
    ∑ p ∈ S, dirichletOfUnitCharacter ξ (p : ZMod L) = ∑ p ∈ S, ξ (g p) := by
  apply Finset.sum_congr rfl
  intro p hp
  exact dirichletOfUnitCharacter_apply_label ξ (hcompat p hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unitCharacter_sum_bound_of_dirichlet {L : ℕ} (S : Finset ℕ)
    (g : ℕ → (ZMod L)ˣ) (hcompat : ∀ p ∈ S, (g p : ZMod L) = p) {R : ℝ}
    (hbound : ∀ χ : DirichletCharacter ℂ L, χ ≠ 1 → ‖∑ p ∈ S, χ (p : ZMod L)‖ ≤ R)
    (ξ : (ZMod L)ˣ →* ℂ) (hξ : ξ ≠ 1) : ‖∑ p ∈ S, ξ (g p)‖ ≤ R := by
  rw [← dirichletOfUnitCharacter_sum_eq ξ S g hcompat]
  exact hbound _ (dirichletOfUnitCharacter_ne_one hξ)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_complex_character {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂ) :
    ∃ ξ : G →* ℂ, ∀ h : H, ξ h = χ h := by
  obtain ⟨ξ, hξ⟩ := MonoidHom.domRestrict_surjective ℂ H χ.toHomUnits
  refine ⟨(Units.coeHom ℂ).comp ξ, ?_⟩
  intro h
  have heq := DFunLike.congr_fun hξ h
  exact congrArg (fun z : ℂˣ => (z : ℂ)) heq
end
section
open OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PrimitiveZeroFreeHalfPlane : Prop :=
  ∀ χ : PrimitiveComplexCharacter, ∀ s : ℂ,
    (7 / 8 : ℝ) < s.re → χ.L s ≠ 0
end
section
open Finset
end
section
open Complex Filter Metric Set
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_normalized_log_on_ball (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball 0 R, HasDerivAt F (logDeriv g z) z) ∧
      ∀ z ∈ ball 0 R, g z = g 0 * exp (F z) := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := by
    intro z hz
    exact ((hg z hz).deriv.div (hg z hz) (hne z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F, hF0, hF, ?_⟩
  let H : ℂ → ℂ := fun z => g z * exp (-F z)
  have hH (z : ℂ) (hz : z ∈ ball 0 R) : HasDerivAt H 0 z := by
    have h := (hg z hz).differentiableAt.hasDerivAt.mul ((hF z hz).neg.cexp)
    have he : deriv g z * exp (-F z) + g z * (exp (-F z) * -logDeriv g z) = 0 := by
      rw [logDeriv_apply]
      field_simp [hne z hz]
      ring
    change HasDerivAt H (deriv g z * exp (-F z) + g z * (exp (-F z) * -logDeriv g z)) z at h
    rw [he] at h
    exact h
  have hHD : DifferentiableOn ℂ H (ball 0 R) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    hHD (fun w hw => (hH w hw).deriv) hz (mem_ball_self hR)
  change g z * exp (-F z) = g 0 * exp (-F 0) at hc
  rw [hF0, neg_zero, exp_zero, mul_one, exp_neg] at hc
  have hmul := congrArg (fun w : ℂ => w * exp (F z)) hc
  simpa [mul_assoc, exp_ne_zero] using hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_log_re (g F : ℂ → ℂ) (z : ℂ) (hg0 : g 0 ≠ 0)
    (he : g z = g 0 * exp (F z)) :
    (F z).re = Real.log ‖g z‖ - Real.log ‖g 0‖ := by
  have hnorm := congrArg norm he
  rw [norm_mul, norm_exp] at hnorm
  have hh := congrArg Real.log hnorm
  rw [Real.log_mul (norm_ne_zero_iff.mpr hg0) (Real.exp_ne_zero _), Real.log_exp] at hh
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logDeriv_norm_le_margin_disk (g : ℂ → ℂ) (R A δ : ℝ)
    (hR : 0 < R) (hA : 0 < A) (hδ : 0 < δ)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ R - δ) : ‖logDeriv g w‖ ≤ 8 * A * R / δ ^ 2 := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (δ / 2)) : ‖v‖ ≤ R - δ / 2 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ δ / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (δ / 2)) : v ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (δ / 2)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (δ / 2), ‖F v‖ ≤ 4 * A * R / δ := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < R - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR (hvball v hvC) hF0
    apply hh.trans
    calc
      2 * A * ‖v‖ / (R - ‖v‖) ≤ 2 * A * R / (R - ‖v‖) := by
        apply div_le_div_of_nonneg_right _ hden.le
        gcongr
        linarith
      _ ≤ 2 * A * R / (δ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp; ring
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < δ / 2) hdc hbound
  have hwball : w ∈ ball 0 R := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1
  field_simp
  ring
end
section
open Complex Metric Set OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_logDeriv_bound (hZ : PrimitiveZeroFreeHalfPlane)
    (χ : PrimitiveComplexCharacter) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (s : ℂ) (hs : 7 / 8 + ε ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖logDeriv χ.L s‖ ≤ (36 / ε ^ 2) *
      Real.log (24 * (χ.modulus : ℝ) * (|s.im| + 2)) := by
  let c : ℂ := 2 + (s.im : ℂ) * I
  let R : ℝ := 9 / 8 - ε / 2
  let g : ℂ → ℂ := fun z => χ.L (z + c)
  let A : ℝ := Real.log (24 * (χ.modulus : ℝ) * (|s.im| + 2))
  have hc : c.re = 2 := by simp [c]
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hq0 : (0 : ℝ) < χ.modulus := by linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hR2 : R < 2 := by dsimp [R]; linarith
  have hA : 0 < A := by
    apply Real.log_pos
    nlinarith [abs_nonneg s.im]
  have hg : AnalyticOnNhd ℂ g (ball 0 R) := by
    intro z hz
    exact (χ.L_analytic (z + c)).comp (f := fun w : ℂ => w + c) (x := z) (by fun_prop)
  have hre (z : ℂ) (hz : z ∈ ball 0 R) : 7 / 8 < (z + c).re := by
    have hn : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hr := (abs_le.mp (abs_re_le_norm z)).1
    simp only [add_re, hc]
    dsimp [R] at hn
    linarith
  have hne : ∀ z ∈ ball 0 R, g z ≠ 0 := fun z hz => hZ χ (z + c) (hre z hz)
  have hcnorm : ‖c‖ ≤ 2 + |s.im| := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
      _ = _ := by simp
  have hnorm (z : ℂ) (hz : z ∈ ball 0 R) :
      ‖g z‖ ≤ 8 * (χ.modulus : ℝ) * (|s.im| + 2) := by
    have hn : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
    have hzn : ‖z + c‖ ≤ 2 * (|s.im| + 2) := by
      have hh := norm_add_le z c
      linarith [abs_nonneg s.im]
    have hzr : 1 / 2 ≤ (z + c).re := by linarith [hre z hz]
    calc
      ‖g z‖ ≤ ‖z + c‖ * ((χ.modulus : ℝ) + 1) / (z + c).re :=
        χ.L_norm_bound_positive (z + c) (by linarith)
      _ ≤ (2 * (|s.im| + 2)) * (2 * (χ.modulus : ℝ)) / (1 / 2) := by
        apply div_le_div₀ (by positivity) _ (by norm_num) hzr
        exact mul_le_mul hzn (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A := by
    intro z hz
    have h0 : 1 / 3 ≤ ‖g 0‖ := by simpa [g] using χ.L_lower_re_two c hc
    have h0pos : 0 < ‖g 0‖ := by linarith
    have hzpos : 0 < ‖g z‖ := norm_pos_iff.mpr (hne z hz)
    rw [← Real.log_div (ne_of_gt hzpos) (ne_of_gt h0pos)]
    apply Real.log_le_log (div_pos hzpos h0pos)
    apply (div_le_iff₀ h0pos).mpr
    have hh := mul_le_mul_of_nonneg_left h0
      (show 0 ≤ 24 * (χ.modulus : ℝ) * (|s.im| + 2) by positivity)
    nlinarith [hnorm z hz]
  have hw : ‖s - c‖ ≤ R - ε / 2 := by
    have heq : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [heq, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp [R]
    linarith
  have hb := logDeriv_norm_le_margin_disk g R A (ε / 2) hR hA
    (by positivity) hg hne hlog (s - c) hw
  have hcomp : logDeriv g (s - c) = logDeriv χ.L s := by
    have hh := logDeriv_comp (f := χ.L) (g := fun z : ℂ => z + c) (x := s - c)
      (χ.L_analytic ((s - c) + c)).differentiableAt
      (show DifferentiableAt ℂ (fun z : ℂ => z + c) (s - c) by fun_prop)
    simpa [g, Function.comp_def] using hh
  rw [hcomp] at hb
  calc
    _ ≤ 8 * A * R / (ε / 2) ^ 2 := hb
    _ ≤ 8 * A * (9 / 8) / (ε / 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      gcongr
      dsimp [R]
      linarith
    _ = _ := by dsimp [A]; field_simp; ring
end
section
open OAI.Ostmann Complex Metric Set
end
section
open Finset
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_row_weighted_cauchy {ι : Type*} (s : Finset ι)
    (K f : ι → ℂ) (v : ι → ℝ) (hv : ∀ j ∈ s, 0 < v j) :
    ‖∑ j ∈ s, K j * f j‖ ^ 2 ≤
      (∑ j ∈ s, ‖K j‖ * v j) * ∑ j ∈ s, ‖K j‖ * ‖f j‖ ^ 2 / v j := by
  have hnorm : ‖∑ j ∈ s, K j * f j‖ ≤ ∑ j ∈ s, ‖K j‖ * ‖f j‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun j => K j * f j)
  have hsq : ‖∑ j ∈ s, K j * f j‖ ^ 2 ≤ (∑ j ∈ s, ‖K j‖ * ‖f j‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => by positivity)).mpr hnorm
  refine hsq.trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s ?_ ?_ ?_)
  · intro j hj
    exact mul_nonneg (norm_nonneg _) (hv j hj).le
  · intro j hj
    exact div_nonneg (by positivity) (hv j hj).le
  · intro j hj
    have hvj : v j ≠ 0 := (hv j hj).ne'
    apply le_of_eq
    field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_schur_transition {ι : Type*} (s : Finset ι)
    (μ v : ι → ℝ) (K : ι → ι → ℂ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hv : ∀ i ∈ s, 0 < v i)
    {A B : ℝ}
    (hrow : ∀ i ∈ s, (∑ j ∈ s, ‖K i j‖ * v j) ≤ A * v i)
    (hcol : ∀ j ∈ s, (∑ i ∈ s, μ i * ‖K i j‖ * v i) ≤ B * μ j * v j)
    (f : ι → ℂ) :
    (∑ i ∈ s, μ i * ‖∑ j ∈ s, K i j * f j‖ ^ 2) ≤
      A * B * ∑ j ∈ s, μ j * ‖f j‖ ^ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hA : 0 ≤ A := by
    have hsum : 0 ≤ ∑ j ∈ s, ‖K i₀ j‖ * v j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (norm_nonneg _) (hv j hj).le
    have hAv : 0 ≤ A * v i₀ := hsum.trans (hrow i₀ hi₀)
    exact nonneg_of_mul_nonneg_left hAv (hv i₀ hi₀)
  have hpoint : ∀ i ∈ s, ‖∑ j ∈ s, K i j * f j‖ ^ 2 ≤
      A * v i * ∑ j ∈ s, ‖K i j‖ * ‖f j‖ ^ 2 / v j := by
    intro i hi
    exact (complex_row_weighted_cauchy s (K i) f v hv).trans
      (mul_le_mul_of_nonneg_right (hrow i hi)
        (Finset.sum_nonneg fun j hj => div_nonneg (by positivity) (hv j hj).le))
  calc
    (∑ i ∈ s, μ i * ‖∑ j ∈ s, K i j * f j‖ ^ 2) ≤
        ∑ i ∈ s, μ i * (A * v i * ∑ j ∈ s, ‖K i j‖ * ‖f j‖ ^ 2 / v j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hμ i hi)
    _ = A * ∑ j ∈ s, (‖f j‖ ^ 2 / v j) * ∑ i ∈ s, μ i * ‖K i j‖ * v i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ A * ∑ j ∈ s, (‖f j‖ ^ 2 / v j) * (B * μ j * v j) := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hcol j hj) (div_nonneg (sq_nonneg _) (hv j hj).le)
    _ = A * B * ∑ j ∈ s, μ j * ‖f j‖ ^ 2 := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hvj : v j ≠ 0 := (hv j hj).ne'
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_schur_of_transpose {ι : Type*} (s : Finset ι)
    (μ v : ι → ℝ) (K K' : ι → ι → ℂ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hv : ∀ i ∈ s, 0 < v i)
    (htranspose : ∀ i ∈ s, ∀ j ∈ s,
      (μ i : ℂ) * K i j = (μ j : ℂ) * K' j i)
    {A B : ℝ}
    (hrow : ∀ i ∈ s, (∑ j ∈ s, ‖K i j‖ * v j) ≤ A * v i)
    (hrow' : ∀ j ∈ s, (∑ i ∈ s, ‖K' j i‖ * v i) ≤ B * v j)
    (f : ι → ℂ) :
    (∑ i ∈ s, μ i * ‖∑ j ∈ s, K i j * f j‖ ^ 2) ≤
      A * B * ∑ j ∈ s, μ j * ‖f j‖ ^ 2 := by
  apply finite_weighted_schur_transition s μ v K hμ hv hrow
  intro j hj
  calc
    (∑ i ∈ s, μ i * ‖K i j‖ * v i) =
        μ j * ∑ i ∈ s, ‖K' j i‖ * v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hn : μ i * ‖K i j‖ = μ j * ‖K' j i‖ := by
        have he := congrArg norm (htranspose i hi j hj)
        simpa [abs_of_nonneg (hμ i hi), abs_of_nonneg (hμ j hj)] using he
      rw [hn, mul_assoc]
    _ ≤ μ j * (B * v j) := mul_le_mul_of_nonneg_left (hrow' j hj) (hμ j hj)
    _ = B * μ j * v j := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_schur_transition_norm {ι : Type*} (s : Finset ι)
    (μ v : ι → ℝ) (K : ι → ι → ℂ)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hv : ∀ i ∈ s, 0 < v i)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, ‖K i j‖ * v j) ≤ A * v i)
    (hcol : ∀ j ∈ s, (∑ i ∈ s, μ i * ‖K i j‖ * v i) ≤ B * μ j * v j)
    (f : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, μ i * ‖∑ j ∈ s, K i j * f j‖ ^ 2) ≤
      Real.sqrt (A * B) * Real.sqrt (∑ j ∈ s, μ j * ‖f j‖ ^ 2) := by
  have h := Real.sqrt_le_sqrt (finite_weighted_schur_transition s μ v K hμ hv hrow hcol f)
  simpa only [Real.sqrt_mul (mul_nonneg hA hB)] using h
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def tensorSchurWeight {ι α : Type*} [Fintype ι]
    (v : ι → α → ℝ) (x : ι → α) : ℝ := ∏ i, v i (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def tensorSchurKernel {ι α : Type*} [Fintype ι]
    (K : ι → α → α → ℂ) (x y : ι → α) : ℂ := ∏ i, K i (x i) (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorSchurWeight_nonneg {ι α : Type*} [Fintype ι]
    (v : ι → α → ℝ) (hv : ∀ i a, 0 ≤ v i a) (x : ι → α) :
    0 ≤ tensorSchurWeight v x :=
  Finset.prod_nonneg fun i _ => hv i (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensorSchurWeight_pos {ι α : Type*} [Fintype ι]
    (v : ι → α → ℝ) (hv : ∀ i a, 0 < v i a) (x : ι → α) :
    0 < tensorSchurWeight v x :=
  Finset.prod_pos fun i _ => hv i (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensor_schur_row_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : ι → α → α → ℂ) (v : ι → α → ℝ) (x : ι → α) :
    (∑ y : ι → α, ‖tensorSchurKernel K x y‖ * tensorSchurWeight v y) =
      ∏ i, ∑ b, ‖K i (x i) b‖ * v i b := by
  classical
  unfold tensorSchurKernel tensorSchurWeight
  simp_rw [norm_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => ‖K i (x i) b‖ * v i b).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensor_schur_row_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (K : ι → α → α → ℂ) (v : ι → α → ℝ) (A : ι → ℝ)
    (hv : ∀ i a, 0 ≤ v i a)
    (hrow : ∀ i a, (∑ b, ‖K i a b‖ * v i b) ≤ A i * v i a)
    (x : ι → α) :
    (∑ y : ι → α, ‖tensorSchurKernel K x y‖ * tensorSchurWeight v y) ≤
      (∏ i, A i) * tensorSchurWeight v x := by
  rw [tensor_schur_row_sum]
  unfold tensorSchurWeight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀
    (fun i _ => Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (hv i b))
    (fun i _ => hrow i (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensor_schur_weighted_transpose {ι α : Type*} [Fintype ι]
    (μ : ι → α → ℝ) (K K' : ι → α → α → ℂ)
    (htranspose : ∀ i a b, (μ i a : ℂ) * K i a b = (μ i b : ℂ) * K' i b a)
    (x y : ι → α) :
    (tensorSchurWeight μ x : ℂ) * tensorSchurKernel K x y =
      (tensorSchurWeight μ y : ℂ) * tensorSchurKernel K' y x := by
  unfold tensorSchurWeight tensorSchurKernel
  simp only [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => htranspose i (x i) (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_schur_cutoff {α : Type*} [Fintype α]
    (S : Finset α) (μ v : α → ℝ) (K K' : α → α → ℂ)
    (hμ : ∀ a, 0 ≤ μ a) (hv : ∀ a, 0 < v a)
    (htranspose : ∀ a b, (μ a : ℂ) * K a b = (μ b : ℂ) * K' b a)
    {A B : ℝ}
    (hrow : ∀ a, (∑ b, ‖K a b‖ * v b) ≤ A * v a)
    (hrow' : ∀ a, (∑ b, ‖K' a b‖ * v b) ≤ B * v a)
    (f : α → ℂ) :
    (∑ a ∈ S, μ a * ‖∑ b ∈ S, K a b * f b‖ ^ 2) ≤
      A * B * ∑ b ∈ S, μ b * ‖f b‖ ^ 2 := by
  apply finite_weighted_schur_of_transpose S μ v K K'
    (fun a _ => hμ a) (fun a _ => hv a)
    (fun a _ b _ => htranspose a b)
  · intro a ha
    exact (Finset.sum_le_univ_sum_of_nonneg
      (fun b => mul_nonneg (norm_nonneg _) (hv b).le)).trans (hrow a)
  · intro a ha
    exact (Finset.sum_le_univ_sum_of_nonneg
      (fun b => mul_nonneg (norm_nonneg _) (hv b).le)).trans (hrow' a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tensor_schur_cutoff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (S : Finset (ι → α)) (μ v : ι → α → ℝ) (K K' : ι → α → α → ℂ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hv : ∀ i a, 0 < v i a)
    (htranspose : ∀ i a b, (μ i a : ℂ) * K i a b = (μ i b : ℂ) * K' i b a)
    (A B : ι → ℝ)
    (hrow : ∀ i a, (∑ b, ‖K i a b‖ * v i b) ≤ A i * v i a)
    (hrow' : ∀ i a, (∑ b, ‖K' i a b‖ * v i b) ≤ B i * v i a)
    (f : (ι → α) → ℂ) :
    (∑ x ∈ S, tensorSchurWeight μ x *
      ‖∑ y ∈ S, tensorSchurKernel K x y * f y‖ ^ 2) ≤
      (∏ i, A i) * (∏ i, B i) * ∑ y ∈ S, tensorSchurWeight μ y * ‖f y‖ ^ 2 := by
  apply finite_weighted_schur_cutoff S (tensorSchurWeight μ) (tensorSchurWeight v)
    (tensorSchurKernel K) (tensorSchurKernel K')
    (tensorSchurWeight_nonneg μ hμ) (tensorSchurWeight_pos v hv)
    (tensor_schur_weighted_transpose μ K K' htranspose)
  · exact tensor_schur_row_bound K v A (fun i a => (hv i a).le) hrow
  · exact tensor_schur_row_bound K' v B (fun i a => (hv i a).le) hrow'
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostWeight (ν : ℝ) (n : ℕ) : ℝ := ν ^ n / (n.factorial : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostKernel (A D C ν : ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ range (min n m + 1),
    (n.choose k : ℝ) * A ^ k * D ^ (n - k) * (C * ν) ^ (m - k) /
      ((m - k).factorial : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostWeight_mul_choose (ν : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ghostWeight ν n * (n.choose k : ℝ) =
      ν ^ n / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold ghostWeight
  field_simp
  linear_combination (ν ^ n) * hfac
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostKernel_weighted_transpose (A D C ν : ℝ) (n m : ℕ) :
    ghostWeight ν n * ghostKernel A D C ν n m =
      ghostWeight ν m * ghostKernel A C D ν m n := by
  unfold ghostKernel
  rw [mul_sum, mul_sum, min_comm m n]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := (Nat.le_min.mp (Nat.le_of_lt_succ (mem_range.mp hk))).1
  have hkm : k ≤ m := (Nat.le_min.mp (Nat.le_of_lt_succ (mem_range.mp hk))).2
  have hn : ν ^ n = ν ^ k * ν ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hm : ν ^ m = ν ^ k * ν ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  calc
    ghostWeight ν n * ((n.choose k : ℝ) * A ^ k * D ^ (n - k) *
        (C * ν) ^ (m - k) / ((m - k).factorial : ℝ)) =
      (ghostWeight ν n * (n.choose k : ℝ)) * A ^ k * D ^ (n - k) *
        (C * ν) ^ (m - k) / ((m - k).factorial : ℝ) := by ring
    _ = (ghostWeight ν m * (m.choose k : ℝ)) * A ^ k * C ^ (m - k) *
        (D * ν) ^ (n - k) / ((n - k).factorial : ℝ) := by
      rw [ghostWeight_mul_choose ν hkn, ghostWeight_mul_choose ν hkm, hn, hm, mul_pow, mul_pow]
      ring
    _ = ghostWeight ν m * ((m.choose k : ℝ) * A ^ k * C ^ (m - k) *
        (D * ν) ^ (n - k) / ((n - k).factorial : ℝ)) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_triangular_sum (f : ℕ → ℕ → ℝ) (n B : ℕ) :
    (∑ m ∈ range (B + 1), ∑ k ∈ range (min n m + 1), f k (m - k)) =
      ∑ k ∈ range (n + 1), ∑ b ∈ range (B + 1 - k), f k b := by
  have hinner (m : ℕ) :
      (∑ k ∈ range (min n m + 1), f k (m - k)) =
        ∑ k ∈ range (n + 1), if k ≤ m then f k (m - k) else 0 := by
    calc
      _ = ∑ k ∈ range (min n m + 1), if k ≤ m then f k (m - k) else 0 := by
        apply sum_congr rfl
        intro k hk
        have hkm : k ≤ m := (Nat.le_min.mp (Nat.le_of_lt_succ (mem_range.mp hk))).2
        rw [if_pos hkm]
      _ = _ := by
        apply sum_subset
        · intro k hk
          simp only [mem_range] at *
          omega
        · intro k hk hnot
          simp only [mem_range] at hk hnot
          rw [if_neg (by omega)]
  simp_rw [hinner]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← sum_filter]
  have hfilter : (range (B + 1)).filter (fun m => k ≤ m) = Ico k (B + 1) := by
    ext m
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilter, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro b hb
  rw [Nat.add_sub_cancel_left]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostKernel_row_sum (A D C ν v : ℝ) (n B : ℕ) :
    (∑ m ∈ range (B + 1), ghostKernel A D C ν n m * v ^ m) =
      ∑ k ∈ range (n + 1),
        ((n.choose k : ℝ) * A ^ k * D ^ (n - k) * v ^ k) *
          ∑ b ∈ range (B + 1 - k), (C * ν * v) ^ b / (b.factorial : ℝ) := by
  calc
    _ = ∑ m ∈ range (B + 1), ∑ k ∈ range (min n m + 1),
        ((n.choose k : ℝ) * A ^ k * D ^ (n - k) * v ^ k) *
          ((C * ν * v) ^ (m - k) / ((m - k).factorial : ℝ)) := by
      apply sum_congr rfl
      intro m hm
      unfold ghostKernel
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkm : k ≤ m := (Nat.le_min.mp (Nat.le_of_lt_succ (mem_range.mp hk))).2
      have hv : v ^ m = v ^ k * v ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hv, mul_pow]
      ring
    _ = ∑ k ∈ range (n + 1), ∑ b ∈ range (B + 1 - k),
        ((n.choose k : ℝ) * A ^ k * D ^ (n - k) * v ^ k) *
          ((C * ν * v) ^ b / (b.factorial : ℝ)) :=
      ghost_triangular_sum (fun k b =>
        ((n.choose k : ℝ) * A ^ k * D ^ (n - k) * v ^ k) *
          ((C * ν * v) ^ b / (b.factorial : ℝ))) n B
    _ = _ := by simp_rw [mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostKernel_row_le (A D C ν v : ℝ) (n B : ℕ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hν : 0 ≤ ν) (hv : 0 ≤ v) :
    (∑ m ∈ range (B + 1), ghostKernel A D C ν n m * v ^ m) ≤
      Real.exp (C * ν * v) * (A * v + D) ^ n := by
  rw [ghostKernel_row_sum]
  calc
    _ ≤ ∑ k ∈ range (n + 1),
        ((n.choose k : ℝ) * A ^ k * D ^ (n - k) * v ^ k) * Real.exp (C * ν * v) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left
      · exact Real.sum_le_exp_of_nonneg (by positivity) _
      · positivity
    _ = Real.exp (C * ν * v) * (A * v + D) ^ n := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_pow]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostWeight_pos {ν : ℝ} (hν : 0 < ν) (n : ℕ) : 0 < ghostWeight ν n := by
  unfold ghostWeight
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_ghostKernel_le (A D C ν : ℝ) (n m : ℕ) :
    |ghostKernel A D C ν n m| ≤ ghostKernel |A| |D| |C| |ν| n m := by
  unfold ghostKernel
  calc
    _ ≤ ∑ k ∈ range (min n m + 1),
        |(n.choose k : ℝ) * A ^ k * D ^ (n - k) * (C * ν) ^ (m - k) /
          ((m - k).factorial : ℝ)| := abs_sum_le_sum_abs _ _
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      simp only [abs_div, abs_mul, abs_pow, Nat.abs_cast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostKernel_abs_row_le {A ν v : ℝ} (D C : ℝ) (n B : ℕ)
    (hA : 0 ≤ A) (hν : 0 ≤ ν) (hv : 0 < v) :
    (∑ m ∈ range (B + 1), |ghostKernel A D C ν n m| * v ^ m) ≤
      Real.exp (|C| * ν * v) * (A + |D| / v) ^ n * v ^ n := by
  calc
    _ ≤ ∑ m ∈ range (B + 1), ghostKernel A |D| |C| ν n m * v ^ m := by
      apply sum_le_sum
      intro m hm
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv.le _)
      simpa only [abs_of_nonneg hA, abs_of_nonneg hν] using abs_ghostKernel_le A D C ν n m
    _ ≤ Real.exp (|C| * ν * v) * (A * v + |D|) ^ n :=
      ghostKernel_row_le A |D| |C| ν v n B hA (abs_nonneg _) (abs_nonneg _) hν hv.le
    _ = Real.exp (|C| * ν * v) * (A + |D| / v) ^ n * v ^ n := by
      have heq : A * v + |D| = (A + |D| / v) * v := by field_simp
      rw [heq, mul_pow]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostKernel_abs_row_le_of_damping {A ν v : ℝ} (D C : ℝ) (n B : ℕ)
    (hA : 0 ≤ A) (hν : 0 ≤ ν) (hv : 0 < v) (hdamp : A + |D| / v ≤ 1) :
    (∑ m ∈ range (B + 1), |ghostKernel A D C ν n m| * v ^ m) ≤
      Real.exp (|C| * ν * v) * v ^ n := by
  apply (ghostKernel_abs_row_le D C n B hA hν hv).trans
  have hp : (A + |D| / v) ^ n ≤ 1 := pow_le_one₀ (by positivity) hdamp
  nlinarith [mul_nonneg (Real.exp_pos (|C| * ν * v)).le (pow_nonneg hv.le n),
    mul_le_mul_of_nonneg_left hp
      (mul_nonneg (Real.exp_pos (|C| * ν * v)).le (pow_nonneg hv.le n))]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostMemoryWeight {ι : Type*} [Fintype ι] {B : ℕ}
    (ν : ι → ℝ) (x : ι → Fin (B + 1)) : ℝ :=
  ∏ i, ghostWeight (ν i) (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostMemoryKernel {ι : Type*} [Fintype ι] {B : ℕ}
    (A D C ν : ι → ℝ) (x y : ι → Fin (B + 1)) : ℂ :=
  ∏ i, (ghostKernel (A i) (D i) (C i) (ν i) (x i) (y i) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostMemoryAction {ι : Type*} [Fintype ι] {B : ℕ}
    (S : Finset (ι → Fin (B + 1))) (A D C ν : ι → ℝ)
    (f : (ι → Fin (B + 1)) → ℂ) (x : ι → Fin (B + 1)) : ℂ :=
  ∑ y ∈ S, ghostMemoryKernel A D C ν x y * f y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostMemory_l2_sq_le {ι : Type*} [Fintype ι] {B : ℕ}
    (S : Finset (ι → Fin (B + 1))) (A D C ν v : ι → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hν : ∀ i, 0 < ν i) (hv : ∀ i, 0 < v i)
    (hD : ∀ i, A i + |D i| / v i ≤ 1)
    (hC : ∀ i, A i + |C i| / v i ≤ 1)
    (f : (ι → Fin (B + 1)) → ℂ) :
    (∑ x ∈ S, ghostMemoryWeight ν x * ‖ghostMemoryAction S A D C ν f x‖ ^ 2) ≤
      Real.exp (∑ i, (|C i| + |D i|) * ν i * v i) *
        ∑ y ∈ S, ghostMemoryWeight ν y * ‖f y‖ ^ 2 := by
  classical
  let μ : ι → Fin (B + 1) → ℝ := fun i n => ghostWeight (ν i) n
  let w : ι → Fin (B + 1) → ℝ := fun i n => v i ^ (n : ℕ)
  let K : ι → Fin (B + 1) → Fin (B + 1) → ℂ :=
    fun i n m => (ghostKernel (A i) (D i) (C i) (ν i) n m : ℂ)
  let K' : ι → Fin (B + 1) → Fin (B + 1) → ℂ :=
    fun i n m => (ghostKernel (A i) (C i) (D i) (ν i) n m : ℂ)
  have hμ : ∀ i n, 0 ≤ μ i n := fun i n => (ghostWeight_pos (hν i) n).le
  have hw : ∀ i n, 0 < w i n := fun i n => pow_pos (hv i) n
  have htranspose : ∀ i n m, (μ i n : ℂ) * K i n m = (μ i m : ℂ) * K' i m n := by
    intro i n m
    simpa only [μ, K, K', Complex.ofReal_mul] using
      congrArg (fun t : ℝ => (t : ℂ))
        (ghostKernel_weighted_transpose (A i) (D i) (C i) (ν i) n m)
  have hrow : ∀ i n, (∑ m, ‖K i n m‖ * w i m) ≤
      Real.exp (|C i| * ν i * v i) * w i n := by
    intro i n
    simp only [K, w, Complex.norm_real, Real.norm_eq_abs]
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ => |ghostKernel (A i) (D i) (C i) (ν i) (n : ℕ) m| * v i ^ m) (B + 1)]
    exact ghostKernel_abs_row_le_of_damping (D i) (C i) n B (hA i) (hν i).le (hv i) (hD i)
  have hrow' : ∀ i n, (∑ m, ‖K' i n m‖ * w i m) ≤
      Real.exp (|D i| * ν i * v i) * w i n := by
    intro i n
    simp only [K', w, Complex.norm_real, Real.norm_eq_abs]
    rw [Fin.sum_univ_eq_sum_range
      (fun m : ℕ => |ghostKernel (A i) (C i) (D i) (ν i) (n : ℕ) m| * v i ^ m) (B + 1)]
    exact ghostKernel_abs_row_le_of_damping (C i) (D i) n B (hA i) (hν i).le (hv i) (hC i)
  have h := tensor_schur_cutoff S μ w K K' hμ hw htranspose
    (fun i => Real.exp (|C i| * ν i * v i))
    (fun i => Real.exp (|D i| * ν i * v i)) hrow hrow' f
  have hprod : (∏ i, Real.exp (|C i| * ν i * v i)) *
      (∏ i, Real.exp (|D i| * ν i * v i)) =
        Real.exp (∑ i, (|C i| + |D i|) * ν i * v i) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simpa only [hprod, tensorSchurWeight, tensorSchurKernel,
    ghostMemoryWeight, ghostMemoryAction, ghostMemoryKernel, μ, K] using h
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_suffix_telescoping {A : Type*} [CommRing A]
    (a : ℕ → A) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - a i)) =
      1 - ∑ j ∈ Finset.range n, a j * ∏ t ∈ Finset.Ioo j n, (1 - a t) := by
  have h := Finset.prod_one_sub_ordered (ι := OrderDual ℕ) (Finset.range n) a
  change (∏ i ∈ Finset.range n, (1 - a i)) =
    1 - ∑ j ∈ Finset.range n, a j *
      ∏ t ∈ (Finset.range n).filter (fun t => j < t), (1 - a t) at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have he : (Finset.range n).filter (fun t => j < t) = Finset.Ioo j n := by
    ext t
    simp [and_comm]
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lifespan_residue_pair_sum {R : Type*} [Fintype R] [DecidableEq R]
    (h : ℕ → R) (η : ℕ → ℝ) (j i : ℕ) :
    (∑ r : R, (η j * (if r = h j then 1 else 0)) *
      (η i * (if r = h i then 1 else 0)) *
        ∏ t ∈ Finset.Ioo j i, (1 - η t * (if r = h t then 1 else 0))) =
      η j * η i * (if h j = h i then
        ∏ t ∈ Finset.Ioo j i, (1 - η t * (if h t = h j then 1 else 0)) else 0) := by
  classical
  rw [Finset.sum_eq_single (h j)]
  · by_cases hij : h j = h i <;> simp [hij, eq_comm]
  · intro r hr hneq
    simp [hneq]
  · simp
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def tupleOccupancy {ι : Type*} [DecidableEq ι] {n : ℕ}
    (p : Fin n → ι) : ι → ℕ :=
  ∑ j, Pi.single (p j) 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tupleOccupancy_apply {ι : Type*} [DecidableEq ι] {n : ℕ}
    (p : Fin n → ι) (i : ι) :
    tupleOccupancy p i = (univ.filter (fun j => p j = i)).card := by
  simp [tupleOccupancy, Finset.sum_apply, Pi.single_apply, eq_comm]
section
variable
  {ι : Type*}
  [sharedInstance1 : Fintype ι]
  [sharedInstance2 : DecidableEq ι]
  (ν : ι → ℝ)
  (n : ℕ)
include ι sharedInstance1 sharedInstance2 ν n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tuple_occupancy_generating_identity  :
    (∑ p : Fin n → ι,
      AddMonoidAlgebra.single (tupleOccupancy p) (∏ j, ν (p j))) =
    ∑ k ∈ (univ : Finset ι).piAntidiag n,
      AddMonoidAlgebra.single k
        ((Nat.multinomial univ k : ℝ) * ∏ i, ν i ^ k i) := by
  let z : ι → AddMonoidAlgebra ℝ (ι → ℕ) :=
    fun i => AddMonoidAlgebra.single (Pi.single i 1) (ν i)
  have htuple : (∑ i, z i) ^ n =
      ∑ p : Fin n → ι,
        AddMonoidAlgebra.single (tupleOccupancy p) (∏ j, ν (p j)) := by
    rw [Finset.sum_pow']
    simp only [Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro p hp
    exact AddMonoidAlgebra.prod_single univ (fun j => Pi.single (p j) 1)
      (fun j => ν (p j))
  rw [← htuple, Finset.sum_pow_eq_sum_piAntidiag]
  apply Finset.sum_congr rfl
  intro k hk
  have hexp : (∑ i, k i • Pi.single i (1 : ℕ)) = k := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [z, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, hexp]
  rw [← nsmul_eq_mul]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_tuple_eq_multinomial  (F : (ι → ℕ) → ℝ) :
    (∑ p : Fin n → ι, (∏ j, ν (p j)) * F (tupleOccupancy p)) =
      ∑ k ∈ (univ : Finset ι).piAntidiag n,
        (Nat.multinomial univ k : ℝ) * (∏ i, ν i ^ k i) * F k := by
  let T : AddMonoidAlgebra ℝ (ι → ℕ) →+ ℝ :=
    (Finsupp.liftAddHom (fun k => AddMonoidHom.mulRight (F k))).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hT (k : ι → ℕ) (r : ℝ) : T (AddMonoidAlgebra.single k r) = r * F k := by
    simp [T]
  have h := congrArg T (tuple_occupancy_generating_identity ν n)
  simpa only [map_sum, hT] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_tuple_div_factorial_eq_occupancy  (F : (ι → ℕ) → ℝ) :
    (∑ p : Fin n → ι, (∏ j, ν (p j)) * F (tupleOccupancy p)) /
        (n.factorial : ℝ) =
      ∑ k ∈ (univ : Finset ι).piAntidiag n,
        (∏ i, ν i ^ k i / ((k i).factorial : ℝ)) * F k := by
  rw [sum_tuple_eq_multinomial, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hsum : ∑ i, k i = n := (Finset.mem_piAntidiag.mp hk).1
  have hfac : (∏ i, ((k i).factorial : ℝ)) * (Nat.multinomial univ k : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec univ k).trans (congrArg Nat.factorial hsum)
  have hd : (∏ i, ((k i).factorial : ℝ)) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib]
  field_simp
  linear_combination ((∏ i, ν i ^ k i) * F k) * hfac
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure GhostLifespanState (R : Type*) where
  pending : R → ℝ
  completed : ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostLifespanStep {R : Type*} [DecidableEq R]
    (hit : R) (η β : ℝ) (s : GhostLifespanState R) : GhostLifespanState R where
  pending := fun r => s.pending r * (1 - η * (if r = hit then 1 else 0)) -
    β * η * (if r = hit then 1 else 0)
  completed := s.completed - η * s.pending hit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostLifespanRun {R : Type*} [DecidableEq R]
    (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) : ℕ → GhostLifespanState R
  | 0 => ⟨fun _ => 0, 0⟩
  | n + 1 => ghostLifespanStep (h n) (η n) β (ghostLifespanRun h η β n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostLifespan_completed_balance {R : Type*} [Fintype R] [DecidableEq R]
    (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    (ghostLifespanRun h η β n).completed =
      (∑ r : R, (ghostLifespanRun h η β n).pending r) + β * ∑ i ∈ range n, η i := by
  induction n with
  | zero => simp [ghostLifespanRun]
  | succ n ih =>
      have hstep : (∑ r : R, (ghostLifespanRun h η β (n + 1)).pending r) =
          (∑ r : R, (ghostLifespanRun h η β n).pending r) -
            η n * (ghostLifespanRun h η β n).pending (h n) - β * η n := by
        simp only [ghostLifespanRun, ghostLifespanStep, mul_sub, mul_one, sum_sub_distrib]
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
        ring
      change (ghostLifespanRun h η β n).completed -
        η n * (ghostLifespanRun h η β n).pending (h n) = _
      rw [hstep, ih, sum_range_succ]
      ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeResidueWeight {R : Type*} [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ) (r : R) : ℝ :=
  (∏ i ∈ active, if r = h i then 1 else 0) *
    ∏ i ∈ visits \ active, (1 - η i * (if r = h i then 1 else 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_lifespan_residue_sum {R : Type*} [Fintype R] [DecidableEq R]
    (visits active : Finset ℕ) (h : ℕ → R) (η : ℕ → ℝ)
    (a : ℕ) (ha : a ∈ active) :
    (∑ r : R, activeResidueWeight visits active h η r) =
      if ∀ i ∈ active, h i = h a then
        ∏ i ∈ visits \ active, (1 - η i * (if h i = h a then 1 else 0))
      else 0 := by
  classical
  rw [sum_eq_single (h a)]
  · simp only [activeResidueWeight, prod_boole]
    have he : (∀ i ∈ active, h a = h i) ↔ (∀ i ∈ active, h i = h a) := by
      constructor <;> intro hh i hi <;> exact (hh i hi).symm
    simp only [he]
    split <;> simp_all [eq_comm]
  · intro r hr hne
    have hh : ¬ (∀ i ∈ active, r = h i) := fun hc => hne (hc a ha)
    simp [activeResidueWeight, prod_boole, hh]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_lifespan_split_product (s : Finset ℕ) (f : ℕ → ℝ)
    {a z : ℕ} (haz : a ≤ z) :
    (∏ i ∈ s, f i) =
      (∏ i ∈ s.filter (fun i => i < a), f i) *
      (∏ i ∈ s.filter (fun i => a ≤ i ∧ i ≤ z), f i) *
      ∏ i ∈ s.filter (fun i => z < i), f i := by
  have h₁ := prod_filter_mul_prod_filter_not s (fun i => i < a) f
  have h₂ := prod_filter_mul_prod_filter_not
    (s.filter (fun i => ¬ i < a)) (fun i => i ≤ z) f
  have hm : (s.filter (fun i => ¬ i < a)).filter (fun i => i ≤ z) =
      s.filter (fun i => a ≤ i ∧ i ≤ z) := by
    ext i
    simp only [mem_filter, not_lt, and_assoc]
  have ht : (s.filter (fun i => ¬ i < a)).filter (fun i => ¬ i ≤ z) =
      s.filter (fun i => z < i) := by
    ext i
    simp only [mem_filter, not_lt, not_le]
    constructor
    · rintro ⟨⟨hi, _⟩, hzi⟩
      exact ⟨hi, hzi⟩
    · rintro ⟨hi, hzi⟩
      exact ⟨⟨hi, by omega⟩, hzi⟩
  rw [hm, ht] at h₂
  rw [← h₁, ← h₂, mul_assoc]
end
end Bounty
end
