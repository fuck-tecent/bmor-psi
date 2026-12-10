import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Block (c), assembly lemmas, part D (owner KTc): the lower bound for `w(T,l)` under the
hypothesis of Proposition 10.20, eventual inequalities, and the cutting of the ends. -/

namespace KcSec10.TypeI

open Finset Filter
open Classical

/-- Under `w(T,l) ≤ l L^c`: `l ≥ N / (2 L^(4c))` and `w(T,l) ≥ N / (2 L^(3c))`. -/
theorem wTl_lower (N : ℕ) (Pm Pp l c : ℝ) (hL : 0 < Real.log (N : ℝ)) (hPm : 0 ≤ Pm)
    (hPp : Pp ≤ (N : ℝ)) (hl : 1 ≤ l) (hlT : l ≤ Pp - Pm)
    (hw : KcThm114.wTl N Pm Pp l ≤ l * Real.log (N : ℝ) ^ c) :
    (N : ℝ) / (2 * Real.log (N : ℝ) ^ (4 * c)) ≤ l ∧
    (N : ℝ) / (2 * Real.log (N : ℝ) ^ (3 * c)) ≤ KcThm114.wTl N Pm Pp l := by
  set L := Real.log (N : ℝ)
  set X := Pp * ((N : ℝ) - Pm) with hX
  have hl0 : 0 < l := by linarith
  have hX1 : (N : ℝ) * l / 2 ≤ X := by
    rcases le_total ((N : ℝ) / 2) Pp with h | h
    · have : l ≤ (N : ℝ) - Pm := by linarith
      calc (N : ℝ) * l / 2 = ((N : ℝ) / 2) * l := by ring
        _ ≤ Pp * ((N : ℝ) - Pm) := mul_le_mul h this hl0.le (by linarith)
    · have h2 : (N : ℝ) / 2 ≤ (N : ℝ) - Pm := by linarith
      have : l ≤ Pp := by linarith
      calc (N : ℝ) * l / 2 = l * ((N : ℝ) / 2) := by ring
        _ ≤ Pp * ((N : ℝ) - Pm) := mul_le_mul this h2 (by linarith) (by linarith)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hw4 : KcThm114.wTl N Pm Pp l ^ 4 = l ^ 2 * X := by
    unfold KcThm114.wTl
    rw [mul_pow, ← hX]
    congr 1
    · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hl0.le]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]; norm_num
  have hLc : 0 < L ^ c := Real.rpow_pos_of_pos hL c
  have hw0 : 0 ≤ KcThm114.wTl N Pm Pp l := by unfold KcThm114.wTl; positivity
  -- X ≤ l^2 L^(4c)
  have hXle : X ≤ l ^ 2 * L ^ (4 * c) := by
    have h1 : KcThm114.wTl N Pm Pp l ^ 4 ≤ (l * L ^ c) ^ 4 := pow_le_pow_left₀ hw0 hw 4
    rw [hw4] at h1
    have h2 : (l * L ^ c) ^ 4 = l ^ 2 * (l ^ 2 * L ^ (4 * c)) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ c), ← Real.rpow_mul hL.le]; push_cast; ring_nf
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hL4 : 0 < L ^ (4 * c) := Real.rpow_pos_of_pos hL _
  have hl_low : (N : ℝ) / (2 * L ^ (4 * c)) ≤ l := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨hl_low, ?_⟩
  -- w^4 ≥ l^3 N / 2 ≥ (N / (2 L^(3c)))^4
  have hL3 : 0 < L ^ (3 * c) := Real.rpow_pos_of_pos hL _
  have hrel : (L ^ (4 * c)) ^ 3 = (L ^ (3 * c)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le]
    congr 1; push_cast; ring
  have hgoal4 : ((N : ℝ) / (2 * L ^ (3 * c))) ^ 4 ≤ KcThm114.wTl N Pm Pp l ^ 4 := by
    rw [hw4]
    have hl3 : ((N : ℝ) / (2 * L ^ (4 * c))) ^ 3 ≤ l ^ 3 :=
      pow_le_pow_left₀ (by positivity) hl_low 3
    calc ((N : ℝ) / (2 * L ^ (3 * c))) ^ 4
        = ((N : ℝ) / (2 * L ^ (4 * c))) ^ 3 * ((N : ℝ) / 2) := by
          rw [div_pow, div_pow, mul_pow, mul_pow, hrel]
          field_simp
      _ ≤ l ^ 3 * ((N : ℝ) / 2) := mul_le_mul_of_nonneg_right hl3 (by positivity)
      _ = l ^ 2 * ((N : ℝ) * l / 2) := by ring
      _ ≤ l ^ 2 * X := mul_le_mul_of_nonneg_left hX1 (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) hw0 (by norm_num)).mp hgoal4

/-- `K (log x)^c ≤ x^ε` eventually (real variable). -/
theorem ev_real (K c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ c ≤ x ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop c hε).bound (c := 1 / (|K| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog c),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hx
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have hp := Real.rpow_nonneg hlog c
  calc K * Real.log x ^ c ≤ (|K| + 1) * Real.log x ^ c := mul_le_mul_of_nonneg_right hK hp
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * x ^ ε) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = x ^ ε := by field_simp

/-- `K (log N)^c ≤ N^ε` eventually along the integers. -/
theorem ev_nat (K c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K * Real.log (N : ℝ) ^ c ≤ (N : ℝ) ^ ε :=
  tendsto_natCast_atTop_atTop.eventually (ev_real K c ε hε)

/-- `K (log log N)^c ≤ (log N)^ε` eventually along the integers. -/
theorem ev_nat_loglog (K c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K * Real.log (Real.log (N : ℝ)) ^ c ≤ Real.log (N : ℝ) ^ ε :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (ev_real K c ε hε)

/-- Terms of `R_a` are nonnegative. -/
theorem rsum_nonneg (N a : ℕ) (x y : ℝ) : 0 ≤ KcThm114.Rsum N a x y := by
  unfold KcThm114.Rsum
  exact sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)

theorem rsum_mono (N a : ℕ) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y' ≤ y) :
    KcThm114.Rsum N a x' y' ≤ KcThm114.Rsum N a x y := by
  unfold KcThm114.Rsum
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)
  intro p hp
  obtain ⟨hI, h1, h2, h3, h4, h5⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hI, h1, by linarith, by linarith, h4, h5⟩

theorem rsum_empty (N a : ℕ) {x y : ℝ} (h : y < x) : KcThm114.Rsum N a x y = 0 := by
  unfold KcThm114.Rsum
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨_, _, h2, h3, _, _⟩ := mem_filter.mp hp
  linarith

/-- Cutting the ends: `R_a([x,y]) ≤ R_a([x',y']) + R_a([0,e]) + R_a([N-e,N])`. -/
theorem rsum_cut (N a : ℕ) (x y e : ℝ) :
    KcThm114.Rsum N a x y ≤ KcThm114.Rsum N a (max x e) (min y ((N : ℝ) - e)) +
      KcThm114.Rsum N a 0 e + KcThm114.Rsum N a ((N : ℝ) - e) N := by
  unfold KcThm114.Rsum
  set g : ℕ → ℝ := fun p => Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)
  have hg : ∀ p, 0 ≤ g p := fun p => mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg _)
  set F := fun (u v : ℝ) => (Icc 1 N).filter (fun p => Nat.Prime p ∧ u ≤ (p : ℝ) ∧
      (p : ℝ) ≤ v ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))
  change ∑ p ∈ F x y, g p ≤ ∑ p ∈ F (max x e) (min y ((N : ℝ) - e)), g p + ∑ p ∈ F 0 e, g p +
    ∑ p ∈ F ((N : ℝ) - e) N, g p
  have hsub : F x y ⊆ F (max x e) (min y ((N : ℝ) - e)) ∪ F 0 e ∪ F ((N : ℝ) - e) N := by
    intro p hp
    obtain ⟨hI, h1, h2, h3, h4, h5⟩ := mem_filter.mp hp
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hI).2
    by_cases hlo : (p : ℝ) < e
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hI, h1, by positivity, hlo.le, h4, h5⟩))
    by_cases hhi : (N : ℝ) - e < (p : ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hI, h1, hhi.le, hpN, h4, h5⟩)
    push Not at hlo hhi
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hI, h1, max_le h2 hlo, le_min h3 hhi, h4, h5⟩))
  have hU : ∀ s t : Finset ℕ, ∑ p ∈ s ∪ t, g p ≤ ∑ p ∈ s, g p + ∑ p ∈ t, g p := by
    intro s t
    rw [← sum_union_inter]
    linarith [sum_nonneg (fun p (_ : p ∈ s ∩ t) => hg p)]
  calc ∑ p ∈ F x y, g p ≤ ∑ p ∈ F (max x e) (min y ((N : ℝ) - e)) ∪ F 0 e ∪ F ((N : ℝ) - e) N, g p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hg p
    _ ≤ _ := by
        refine (hU _ _).trans ?_
        linarith [hU (F (max x e) (min y ((N : ℝ) - e))) (F 0 e)]

end KcSec10.TypeI
