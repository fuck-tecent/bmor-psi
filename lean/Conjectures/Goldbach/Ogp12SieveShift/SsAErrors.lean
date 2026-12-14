import Conjectures.Goldbach.Ogp12SieveShift.SsPSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter
open scoped Classical
noncomputable section

lemma ss_nine_prod {δ : ℝ} {B : ℕ} (hB : ∀ p : ℕ, B ≤ p → 9 ≤ (p:ℝ)^δ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, B ≤ p) :
    (9:ℝ)^s.card ≤ ((∏ p ∈ s, p : ℕ) : ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), pow_succ']
    exact mul_le_mul (hB p (hs p (mem_insert_self ..)))
      (ih (fun q hq => hs q (mem_insert_of_mem hq))) (by positivity) (by positivity)

lemma ss_nine {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, Squarefree m → m ≤ X →
      (3:ℝ) * 9^m.primeFactors.card ≤ (X:ℝ)^(δ+δ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 9))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (3*9^B:ℝ))]
    with X hX hlarge
  intro m hm hmx
  let s := m.primeFactors.filter (fun p => p < B)
  let t := m.primeFactors.filter (fun p => ¬ p < B)
  have hcard : s.card + t.card = m.primeFactors.card := card_filter_add_card_filter_not ..
  have hs : s.card ≤ B := by
    rw [← card_range B]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hfactor : ∏ p ∈ t,p ∣ m := by
    have ht' : t ⊆ m.primeFactors := filter_subset _ _
    exact (Finset.prod_dvd_prod_of_subset t m.primeFactors id ht').trans
      (Nat.prod_primeFactors_of_squarefree hm).dvd
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  rw [← hcard, pow_add, ← mul_assoc, Real.rpow_add hx]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 9) hs) (by norm_num : (0:ℝ) ≤ 3)) hlarge
  · refine (ss_nine_prod (δ:=δ) hB t (fun p hp => le_of_not_gt (mem_filter.mp hp).2)).trans ?_
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hfactor).trans hmx) hδ.le

theorem ss_errors (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) →
    ∀ U : ℕ, (U : ℝ) ≤ (X:ℝ)^(0.30:ℝ) →
    ssErrorSum A (fun m => (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε)) U ≤
      (X:ℝ)^(1/2+2*ε)*U^2 := by
  filter_upwards [ss_nine (δ:=ε/2) (by positivity), eventually_ge_atTop 1] with X h hX
  intro A ha U hu
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hu' : U^2 ≤ X := by
    have h₁ : (U:ℝ)^2 ≤ (X:ℝ) := by
      calc
        _ ≤ ((X:ℝ)^(0.30:ℝ))^2 := by gcongr
        _ = (X:ℝ)^((0.30:ℝ)+(0.30:ℝ)) := by rw [sq,Real.rpow_add hx]
        _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = _ := Real.rpow_one _
    exact_mod_cast h₁
  have hcard : (ssD A (U^2)).card ≤ U^2 := by
    have hs : ssD A (U^2) ⊆ Icc 1 (U^2) := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
    simpa using card_le_card hs
  unfold ssErrorSum
  calc
    _ ≤ ∑ _ ∈ ssD A (U^2), (X:ℝ)^(1/2+2*ε) := by
      refine sum_le_sum fun m hm => ?_
      have hb := h m (SComp.sqD ha hm) ((mem_filter.mp hm).2.trans hu')
      calc
        _ = (3 * (9:ℝ)^m.primeFactors.card) * (X:ℝ)^(1/2+ε) := by
          dsimp only
          rw [show (9:ℝ) = 3 * 3 by norm_num, mul_pow, pow_succ]
          ring
        _ ≤ (X:ℝ)^(ε/2+ε/2) * (X:ℝ)^(1/2+ε) := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; ring_nf
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
