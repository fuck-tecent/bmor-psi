import Mathlib

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.Rankin.
Source SHA256 034d80825c79ce98127409f65f2ae54ffed164343f4bf5e0b982423764de170e; Git blob bd7db8c0c682f67e24bfb04e3677abb4ef03cd19.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Euler products over `factoredNumbers` and Rankin's trick (KOTM)
-/

namespace KcSatheTarget
namespace TIM

noncomputable section

open Finset
open scoped BigOperators Classical

/-- `∏_{p ∈ P} (1 - p^(-τ))⁻¹` -/
def PiP (P : Finset ℕ) (τ : ℝ) : ℝ := ∏ p ∈ P with Nat.Prime p, (1 - (p:ℝ) ^ (-τ))⁻¹

/-- `n^(-τ)` restricted to `P`-factored numbers -/
def facW (P : Finset ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.factoredNumbers P then (n:ℝ) ^ (-τ) else 0

lemma facW_nonneg (P : Finset ℕ) (τ : ℝ) (n : ℕ) : 0 ≤ facW P τ n := by
  unfold facW; split_ifs <;> positivity

lemma hasSum_facW (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : HasSum (facW P τ) (PiP P τ) := by
  set f : ℕ → ℝ := fun n => (n:ℝ) ^ (-τ) with hf
  have h1 : f 1 = 1 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n _
    simp only [hf, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hp : ∀ {p : ℕ}, p.Prime → Summable (fun n => ‖f (p ^ n)‖) := by
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => ‖f (p ^ n)‖) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    rw [e]
    apply summable_geometric_of_lt_one (by positivity)
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  obtain ⟨_, hs⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum h1 hmul hp P
  have hv : ∀ p ∈ P.filter Nat.Prime, ∑' n : ℕ, f (p ^ n) = (1 - (p:ℝ) ^ (-τ))⁻¹ := by
    intro p hpP
    have hp := (mem_filter.mp hpP).2
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => f (p ^ n)) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [e, tsum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))]
  rw [prod_congr rfl hv] at hs
  have hs' := (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P) (f := f)).mp hs
  have e2 : (Nat.factoredNumbers P).indicator f = facW P τ := by
    funext n; simp only [Set.indicator_apply, facW, hf]
  rw [e2] at hs'
  exact hs'

lemma sum_facW_le (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) (s : Finset ℕ) :
    ∑ n ∈ s, facW P τ n ≤ PiP P τ :=
  sum_le_hasSum s (fun n _ => facW_nonneg P τ n) (hasSum_facW P τ hτ)

lemma PiP_nonneg (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : 0 ≤ PiP P τ :=
  (hasSum_facW P τ hτ).nonneg (facW_nonneg P τ)

lemma facW_one_eq (P : Finset ℕ) (n : ℕ) :
    facW P 1 n = if n ∈ Nat.factoredNumbers P then 1 / (n:ℝ) else 0 := by
  unfold facW; split_ifs
  · rw [Real.rpow_neg_one, one_div]
  · rfl

/-- Rankin: `1/n ≤ Y^(-σ) n^(σ-1)` for `n > Y`. -/
lemma rankin_term (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hY : 0 < Y) (n : ℕ) (hn : Y < n) :
    facW P 1 n ≤ Y ^ (-σ) * facW P (1 - σ) n := by
  unfold facW
  split_ifs
  · have hn0 : (0:ℝ) < n := lt_trans hY hn
    have h1 : (n:ℝ) ^ (-(1:ℝ)) = (n:ℝ) ^ (-σ) * (n:ℝ) ^ (-(1 - σ)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hY hn.le (by linarith)
  · simp

lemma rankin_sum (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hY : 0 < Y) (s : Finset ℕ) :
    ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n ≤ Y ^ (-σ) * PiP P (1 - σ) := by
  calc ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n
      ≤ ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), Y ^ (-σ) * facW P (1 - σ) n :=
        sum_le_sum fun n hn => rankin_term P σ Y hσ hY n (mem_filter.mp hn).2
    _ = Y ^ (-σ) * ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P (1 - σ) n := by rw [mul_sum]
    _ ≤ Y ^ (-σ) * PiP P (1 - σ) :=
        mul_le_mul_of_nonneg_left (sum_facW_le P (1 - σ) (by linarith) _) (by positivity)

/-- the complete sum minus a truncated sum -/
lemma rankin_tail (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y : ℕ) (hY : 1 ≤ Y) :
    0 ≤ PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ∧
    PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ≤ (Y:ℝ) ^ (-σ) * PiP P (1 - σ) := by
  have hE := hasSum_facW P 1 one_pos
  have hfin : HasSum (fun n => if n ∈ Icc 1 Y then facW P 1 n else 0)
      (∑ n ∈ Icc 1 Y, facW P 1 n) := by
    have : HasSum (fun n : ℕ => if n ∈ Icc 1 Y then facW P 1 n else 0)
        (∑ n ∈ Icc 1 Y, if n ∈ Icc 1 Y then facW P 1 n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rw [sum_congr rfl (fun n hn => (if_pos hn : (if n ∈ Icc 1 Y then facW P 1 n else 0) = facW P 1 n))] at this
    exact this
  have hg := hE.sub hfin
  set g : ℕ → ℝ := fun n => facW P 1 n - if n ∈ Icc 1 Y then facW P 1 n else 0 with hgdef
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n; simp only [hgdef]; split_ifs
    · simp
    · simp only [sub_zero]; exact facW_nonneg P 1 n
  have hYpos : (0:ℝ) < Y := by exact_mod_cast hY
  have hgle : ∀ n, g n ≤ (Y:ℝ) ^ (-σ) * facW P (1 - σ) n := by
    intro n; simp only [hgdef]; split_ifs with hn
    · simp only [sub_self]; exact mul_nonneg (by positivity) (facW_nonneg P _ n)
    · simp only [sub_zero]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; unfold facW
        have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
        simp [this]
      · have hYn : (Y:ℝ) < n := by
          have : Y < n := by
            by_contra hc; exact hn (mem_Icc.mpr ⟨hpos, by omega⟩)
          exact_mod_cast this
        exact rankin_term P σ Y hσ hYpos n hYn
  have hR := (hasSum_facW P (1 - σ) (by linarith)).mul_left ((Y:ℝ) ^ (-σ))
  exact ⟨hg.nonneg hg0, hasSum_le hgle hg hR⟩

end

end TIM
end KcSatheTarget

end SourcePart001

