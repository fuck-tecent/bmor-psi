import Mathlib
import Conjectures.Goldbach.KcTargetThm15TwoLiouville

/- Adapted from KcTargetThm15TwoLiouville by @socralee in goldbach-proofs, Apache-2.0.
   The typical and exceptional estimates do not consume the outer
   zero-free hypothesis, so the final assembly works for every target. -/

open KcLiouvilleParity
namespace CorradiLiouvilleAssemble
noncomputable section
open Finset
open scoped Classical
private lemma log_double {H : ℕ} (hH : 4 ≤ H) :
    Real.log (H : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) ∧
    Real.log ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ H by exact_mod_cast (show 2 ≤ H by omega))
  push_cast
  rw [Real.log_mul (by norm_num) hpos.ne']
  constructor <;> linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma sum_Ioo_involution {H : ℕ} (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P n), f n * f (H - n)) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n) := by
  refine Finset.sum_bij (fun n _ => H - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa [Nat.sub_sub_self (le_of_lt hn.1.2)] using hn.2
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Ioo] at ha hb
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hm
    refine ⟨H - m, ?_, Nat.sub_sub_self (le_of_lt hm.1.2)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [Nat.sub_sub_self (le_of_lt hn.1.2), mul_comm]
private lemma three_way_reflected_bound {H : ℕ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] {B₁ B₂ B₃ : ℝ}
    (h1 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n)| ≤ B₁)
    (h2 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| ≤ B₂)
    (h3 : (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) ≤ B₃) :
    |∑ n ∈ Finset.Ioo 0 H, f n * f (H - n)| ≤ B₁ + B₂ + B₃ := by
  classical
  let I := Finset.Ioo 0 H
  have hsplit1 :
      (∑ n ∈ I, f n * f (H - n)) =
        (∑ n ∈ I.filter P, f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not I P (fun n => f n * f (H - n))).symm
  have hsplit2 :
      (∑ n ∈ I.filter (fun n => ¬ P n), f n * f (H - n)) =
        (∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)), f n * f (H - n)) +
          ∑ n ∈ (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)), f n * f (H - n) :=
    (Finset.sum_filter_add_sum_filter_not (I.filter (fun n => ¬ P n))
      (fun n => P (H - n)) (fun n => f n * f (H - n))).symm
  have hf2 :
      (I.filter (fun n => ¬ P n)).filter (fun n => P (H - n)) =
        I.filter (fun n => P (H - n) ∧ ¬ P n) := by
    ext n; simp only [Finset.mem_filter]; tauto
  have hf3 :
      (I.filter (fun n => ¬ P n)).filter (fun n => ¬ P (H - n)) =
        I.filter (fun n => ¬ P n ∧ ¬ P (H - n)) := by
    ext n; simp only [Finset.mem_filter]; tauto
  rw [hsplit1, hsplit2, hf2, hf3, sum_Ioo_involution f P]
  have hterm3 :
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| ≤ B₃ := by
    calc
      |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|
          ≤ ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), |f n * f (H - n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h1' := hf n
            have h2' := hf (H - n)
            nlinarith [abs_nonneg (f n), abs_nonneg (f (H - n))]
      _ = ((I.filter (fun n => ¬ P n ∧ ¬ P (H - n))).card : ℝ) := by simp
      _ ≤ B₃ := h3
  calc
    |(∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)) +
        ((∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
          ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n))|
        ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
            |(∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)) +
              ∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)| :=
          abs_add_le _ _
    _ ≤ |∑ n ∈ I.filter (fun n => P (H - n)), f n * f (H - n)| +
          (|∑ n ∈ I.filter (fun n => P (H - n) ∧ ¬ P n), f n * f (H - n)| +
            |∑ n ∈ I.filter (fun n => ¬ P n ∧ ¬ P (H - n)), f n * f (H - n)|) := by
          gcongr; exact abs_add_le _ _
    _ ≤ B₁ + (B₂ + B₃) := by linarith
    _ = B₁ + B₂ + B₃ := by ring
private lemma abs_liouville_real_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    simp

private def selected {α : Type*} (s : Finset α) (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun a => Classical.propDecidable (P a)) s

private theorem filter_eq_selected {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    s.filter P = selected s P := by
  unfold selected
  congr

end
end CorradiLiouvilleAssemble
open scoped Classical

theorem Conjectures.Goldbach.PortCorradiReflectedLiouvilleAllTargets : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.range N,
        (ArithmeticFunction.liouville n : ℝ) *
        (ArithmeticFunction.liouville (N - n) : ℝ)| ≤ δ * (N : ℝ)) := by
  classical
  intro ε hε
  obtain ⟨k, hk, C, hC, H₁, hH₁, good⟩ :=
    ChowlaLiouvilleTop.kcl_typical_all (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (1 - (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨D, hD, H₂, hH₂, bad⟩ :=
    Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (1 / 2 : ℝ) (by norm_num)
      (by norm_num) (2 * k + 2) (by omega)
  let E := 2 * C + 2 * D
  have hE : 0 < E := by dsimp [E]; positivity
  let T := max (max H₁ H₂) ⌈Real.exp ((E / ε) ^ 2)⌉₊
  refine ⟨T, ?_⟩
  intro H hHT
  have h₁ : H₁ ≤ H := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hHT
  have h₂ : H₂ ≤ H := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hHT
  have hH : 4 ≤ H := hH₁.trans h₁
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let L := Real.log (H : ℝ)
  let e : ℝ := 1 - 1 / 2
  have hLp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hden : 0 < L ^ e := Real.rpow_pos_of_pos hLp _
  have double_even : Even (2 * H) := ⟨H, by omega⟩
  have hb := bad (2 * H) (by omega) double_even
  have hbad : ((exceptional (2 * H) (2 * k + 2)).card : ℝ) ≤
      D * ((2 * H : ℕ) : ℝ) / (Real.log ((2 * H : ℕ) : ℝ)) ^ e := by
    simpa only [exceptional, typical, indices, hits, bandCount, scale, e,
      CorradiLiouvilleAssemble.filter_eq_selected] using hb
  have hsub : ((exceptional H k).card : ℝ) ≤ ((exceptional (2 * H) (2 * k + 2)).card : ℝ) :=
    by exact_mod_cast exceptional_card_double hH k
  have hexc : ((exceptional H k).card : ℝ) ≤ 2 * D * (H : ℝ) / L ^ e := by
    apply (hsub.trans hbad).trans
    push_cast
    rw [show D * (2 * (H : ℝ)) = 2 * D * H by ring]
    apply div_le_div_of_nonneg_left (by positivity) hden
    apply Real.rpow_le_rpow hLp.le _ (by norm_num [e])
    simpa [L] using (CorradiLiouvilleAssemble.log_double hH).1
  have ht : ∀ b : Bool, |∑ n ∈ (Finset.Ioo 0 H).filter (fun n =>
    typical H k (H - n) ∧ (b = true → ¬ typical H k n)),
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤
      C * H / L ^ e := by
    intro b
    have hraw := good H h₁ b
    simpa only [typical, indices, hits, bandCount, scale, L, e,
      CorradiLiouvilleAssemble.filter_eq_selected] using hraw
  have hfalse := ht false
  have htrue := ht true
  simp only [Bool.false_eq_true, false_implies, and_true] at hfalse
  simp only [eq_self, true_implies] at htrue
  have hsum := CorradiLiouvilleAssemble.three_way_reflected_bound (H := H)
    (fun n => (ArithmeticFunction.liouville n : ℝ)) CorradiLiouvilleAssemble.abs_liouville_real_le_one
    (typical H k) hfalse htrue hexc
  have heq : (∑ n ∈ Finset.Ioo 0 H,
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)) =
    ∑ n ∈ Finset.range H,
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ) := by
    apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (Finset.mem_Ioo.mp hn).2
    · intro n hn hm
      have hn' := Finset.mem_range.mp hn
      have hz : n = 0 := by
        by_contra h
        exact hm (Finset.mem_Ioo.mpr ⟨by omega, hn'⟩)
      simp [hz]
  rw [heq] at hsum
  have hbound : (E / ε) ^ 2 ≤ L := by
    apply (Real.le_log_iff_exp_le hpos).2
    apply (Nat.le_ceil _).trans
    exact_mod_cast ((le_max_right _ _).trans hHT : ⌈Real.exp ((E / ε) ^ 2)⌉₊ ≤ H)
  have hs : E / ε ≤ L ^ e := by
    rw [show e = (1 / 2 : ℝ) by norm_num [e], ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hbound
  have hc : E ≤ L ^ e * ε := (div_le_iff₀ hε).mp hs
  calc
    _ ≤ C * (H : ℝ) / L ^ e + C * H / L ^ e + 2 * D * H / L ^ e := hsum
    _ = (E * (H : ℝ)) / L ^ e := by dsimp [E]; ring
    _ ≤ ε * H := (div_le_iff₀ hden).2 (by nlinarith only [mul_le_mul_of_nonneg_right hc hpos.le])
