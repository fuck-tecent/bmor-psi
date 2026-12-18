import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Filter

private lemma product_floor :
    (9:ℝ)/16 ≤ ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1 := by
  let f := fun p : ℕ => if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
  -- Shift the summable majorant as in LiuPcAlinear.
  let d := fun p : ℕ => if p.Prime ∧ 2 < p then 1/((p : ℝ)-1)^2 else 0
  have hs : Summable d := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).of_nonneg_of_le ?_ ?_
    · intro n
      unfold d
      split <;> positivity
    · intro n
      simp only [d, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      split
      · exact le_rfl
      · positivity
  have hm : Multipliable f := by
    refine (multipliable_one_sub_of_summable hs.norm).congr ?_
    intro p
    simp only [f, d]
    split <;> simp
  have aux (k : ℕ) :
      9/16 * (((k:ℝ)+4)/(k+3)) ≤ ∏ p ∈ Finset.range (k+5), f p := by
    induction k with
    | zero => norm_num [Finset.prod_range_succ, f, (by decide : ¬ Nat.Prime 4), Nat.prime_three]
    | succ k ih =>
      rw [show k.succ + 5 = k + 5 + 1 by omega, Finset.prod_range_succ]
      have hf : 1 - 1/((k:ℝ)+4)^2 ≤ f (k+5) := by
        unfold f
        split
        · push_cast
          rw [show (k:ℝ)+5-1=k+4 by ring]
        · exact sub_le_self _ (by positivity)
      have ha : 0 ≤ 1 - 1/((k:ℝ)+4)^2 := by
        rw [sub_nonneg, div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ = 9/16 * (((k:ℝ)+4)/(k+3)) * (1 - 1/((k:ℝ)+4)^2) := by
          push_cast
          field_simp
          ring
        _ ≤ _ := mul_le_mul ih hf ha ((show 0 ≤ (9:ℝ)/16 * ((k+4)/(k+3:ℝ)) by positivity).trans ih)
  apply ge_of_tendsto (hm.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 5))
  refine Eventually.of_forall fun k => le_trans ?_ (aux k)
  exact le_mul_of_one_le_right (by norm_num) ((one_le_div (by positivity)).2 (by linarith))

private lemma overlap (w : ℝ → ℝ) (hc : Continuous w) (hn : ∀ x, 0 ≤ w x)
    (hz : ∀ x, x ∉ Set.Icc (0:ℝ) 1 → w x = 0)
    (ho : ∀ x, 1/3 ≤ x → x ≤ 2/3 → w x = 1)
    (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/27) :
    8/27 ≤ ∫ u in Set.Ioi (0:ℝ), w (u+y)*w u := by
  let g := fun u => w (u+y)*w u
  have hg : Continuous g := (hc.comp (continuous_id.add continuous_const)).mul hc
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1))
    intro x hx
    simp only [g, hz x hx, mul_zero]
  have hi : IntegrableOn g (Set.Ioi 0) := (hg.integrable_of_hasCompactSupport hk).integrableOn
  calc
    (8:ℝ)/27 = ∫ _ in Set.Icc (1/3:ℝ) (17/27), (1:ℝ) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      norm_num
    _ = ∫ u in Set.Icc (1/3:ℝ) (17/27), g u := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      obtain ⟨h1,h2⟩ := hx
      dsimp [g]
      rw [ho (x+y) (by linarith) (by linarith), ho x h1 (by linarith), one_mul]
    _ ≤ _ := by
      apply setIntegral_mono_set hi (Eventually.of_forall (fun u => mul_nonneg (hn (u+y)) (hn u)))
      refine Eventually.of_forall fun x hx => ?_
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hx.1

theorem Conjectures.Goldbach.LiuLinkTmain : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    ∃ M : ℕ, ∀ n : ℕ, M≤n → (1:ℝ)/3 ≤ S 2 * (J W (2/(n:ℝ))).re) := by
  intro twin S V R Good Small D J w W
  have ht : 9/16 ≤ twin := product_floor
  have hS : (9:ℝ)/8 ≤ S 2 := by
    simp only [S, ite_eq_left (by decide : Even 2), Nat.prime_two.primeFactors,
      Finset.prod_singleton, lt_self_iff_false, ite_false, mul_one]
    linarith
  have hc : Continuous w :=
    (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
      (Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hn (x : ℝ) : 0 ≤ w x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hz (x : ℝ) (hx : x ∉ Set.Icc (0:ℝ) 1) : w x = 0 := by
    unfold w
    by_cases h : 0 ≤ x
    · have h' : ¬ x ≤ 1 := fun h' => hx ⟨h,h'⟩
      rw [Real.smoothTransition.zero_of_nonpos (show 5-6*x ≤ 0 by linarith), mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (show 6*x-1 ≤ 0 by linarith), zero_mul]
  have ho (x : ℝ) (h : 1/3 ≤ x) (h' : x ≤ 2/3) : w x = 1 := by
    unfold w
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 6*x-1 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ 5-6*x by linarith), mul_one]
  refine ⟨54, fun n h => ?_⟩
  have h54 : (54:ℝ) ≤ n := by exact_mod_cast h
  have hy : 2/(n:ℝ) ≤ 1/27 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).2 (by linarith)
  have hj : 8/27 ≤ (J W (2/(n:ℝ))).re := by
    simp only [J, W, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      integral_complex_ofReal, Complex.ofReal_re]
    exact overlap w hc hn hz ho _ (by positivity) hy
  calc
    (1:ℝ)/3 = 9/8 * (8/27) := by norm_num
    _ ≤ _ := mul_le_mul hS hj (by norm_num) (by linarith)
