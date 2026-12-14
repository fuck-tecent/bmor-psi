import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Filter Finset
open scoped BigOperators Topology

private theorem delange_convolution (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf_mul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ∃ g : ArithmeticFunction ℂ, g.IsMultiplicative ∧
      (∀ p k : ℕ, p.Prime → 2 ≤ k → ‖g (p ^ k)‖ ≤ 2) ∧
      (∀ p : ℕ, p.Prime → g p = f p - 1) ∧
      (∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, g d = f n) := by
  classical
  let a : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩
  have ha_apply {n : ℕ} (hn : n ≠ 0) : a n = f n := by
    simp [a, hn]
  have ha : a.IsMultiplicative := by
    refine ⟨(ha_apply Nat.one_ne_zero).trans hf1, ?_⟩
    intro m n hmn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [ha_apply (mul_ne_zero hm hn), ha_apply hm, ha_apply hn]
    exact hf_mul m n hmn
  let g : ArithmeticFunction ℂ := (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * a
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast.mul ha
  have hsum (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, g d = f n := by
    rw [← ArithmeticFunction.coe_zeta_mul_apply]
    change ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * a)) n = f n
    rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]
    exact ha_apply hn.ne'
  have hpow (p k : ℕ) (hp : p.Prime) :
      g (p ^ (k + 1)) = f (p ^ (k + 1)) - f (p ^ k) := by
    have hsucc := hsum (p ^ (k + 1)) (pow_pos hp.pos _)
    have hprev := hsum (p ^ k) (pow_pos hp.pos _)
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, ← Nat.sum_divisors_prime_pow hp] at hsucc
    rw [hprev] at hsucc
    rw [add_comm] at hsucc
    exact eq_sub_of_add_eq hsucc
  refine ⟨g, hg, ?_, ?_, hsum⟩
  · intro p k hp hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_eq_add_one, hpow p j hp]
    calc
      ‖f (p ^ (j + 1)) - f (p ^ j)‖ ≤ ‖f (p ^ (j + 1))‖ + ‖f (p ^ j)‖ :=
        norm_sub_le _ _
      _ ≤ 2 := by simpa only [one_add_one_eq_two] using add_le_add (hf_norm _) (hf_norm _)
  · intro p hp
    simpa [hf1] using hpow p 0 hp

private theorem delange_summable (g : ArithmeticFunction ℂ) (hg : g.IsMultiplicative)
    (hpow : ∀ p k : ℕ, p.Prime → 2 ≤ k → ‖g (p ^ k)‖ ≤ 2)
    (hprime : ∃ B : ℝ, ∀ X : ℕ,
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, ‖g p‖ / (p : ℝ)) ≤ B) :
    Summable (fun n : ℕ => ‖g n‖ / (n : ℝ)) := by
  classical
  let w (n : ℕ) := ‖g n‖ / (n : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hw1 : w 1 = 1 := by simp [w, hg.1]
  have hwm {m n : ℕ} (h : Nat.Coprime m n) : w (m * n) = w m * w n := by
    simp [w, hg.2 h, Nat.cast_mul, mul_div_mul_comm]
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeomval : (∑' k : ℕ, (1 / 2 : ℝ) ^ k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  have hlocal (p : ℕ) (hp : p.Prime) :
      Summable (fun k : ℕ => w (p ^ k)) ∧
      (∑' k : ℕ, w (p ^ k)) ≤ 1 + (w p + 4 / (p : ℝ) ^ 2) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
    let b (k : ℕ) := (2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k
    have hbs : Summable b := hgeom.mul_left _
    have hdom (k : ℕ) : w (p ^ (k + 2)) ≤ b k := by
      have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hp2
      calc
        w (p ^ (k + 2)) ≤ 2 / (p : ℝ) ^ (k + 2) := by
          simp only [w, Nat.cast_pow]
          exact div_le_div_of_nonneg_right (hpow p (k + 2) hp (by omega)) (by positivity)
        _ = (2 / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ k := by
          rw [pow_add, inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
          ring
        _ ≤ b k := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)
    have htail := Summable.of_nonneg_of_le (fun k => hw (p ^ (k + 2))) hdom hbs
    have hs : Summable (fun k : ℕ => w (p ^ k)) := (summable_nat_add_iff 2).mp htail
    have hl := htail.tsum_le_tsum hdom hbs
    have hbval : (∑' k : ℕ, b k) = 4 / (p : ℝ) ^ 2 := by
      rw [show b = fun k : ℕ => (2 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k from rfl,
        tsum_mul_left, hgeomval]
      ring
    rw [hbval] at hl
    refine ⟨hs, ?_⟩
    calc
      (∑' k : ℕ, w (p ^ k)) = 1 + w p + (∑' k : ℕ, w (p ^ (k + 2))) := by
        simpa [Finset.sum_range_succ, hw1] using (hs.sum_add_tsum_nat_add 2).symm
      _ ≤ 1 + (w p + 4 / (p : ℝ) ^ 2) := by linarith
  obtain ⟨B, hB⟩ := hprime
  have hsquare : Summable (fun p : ℕ => 4 / (p : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left (4 : ℝ)
  let C := B + ∑' p : ℕ, 4 / (p : ℝ) ^ 2
  change Summable w
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c := Real.exp C) (fun n => hw (n + 1))
  intro N
  let s := Icc 2 N
  have hfin := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := w) hw1 hwm (fun {p} hp => by simpa only [Real.norm_of_nonneg (hw _)] using (hlocal p hp).1) s
  have hsum : Summable (fun m : Nat.factoredNumbers s => w m) := by
    simpa only [Real.norm_of_nonneg (hw _)] using hfin.1
  have hbound : ∑ n ∈ range N, w (n + 1) ≤ (∑' m : Nat.factoredNumbers s, w m) := by
    let j : {n // n ∈ range N} ↪ Nat.factoredNumbers s :=
      { toFun := fun n => ⟨n.1 + 1, Nat.mem_factoredNumbers_iff_forall_le.mpr <| by
        refine ⟨by omega, fun p hp hpp _ => ?_⟩
        exact mem_Icc.mpr ⟨hpp.two_le, hp.trans (Nat.succ_le_of_lt (mem_range.mp n.2))⟩⟩
        inj' := fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h) }
    let t := (range N).attach.map j
    have ht := hsum.sum_le_tsum t (fun m _ => hw m)
    rw [show t = (range N).attach.map j from rfl, sum_map] at ht
    change (∑ n ∈ (range N).attach, w (n.1 + 1)) ≤ _ at ht
    exact (sum_attach (range N) (fun n => w (n + 1))).symm.trans_le ht
  calc
    _ ≤ _ := hbound
    _ = ∏ p ∈ s with p.Prime, ∑' k : ℕ, w (p ^ k) := hfin.2.tsum_eq
    _ ≤ ∏ p ∈ s with p.Prime, (1 + (w p + 4 / (p : ℝ) ^ 2)) := by
      apply prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => hw _))
      exact fun p hp => (hlocal p (mem_filter.mp hp).2).2
    _ ≤ Real.exp (∑ p ∈ s with p.Prime, (w p + 4 / (p : ℝ) ^ 2)) :=
      Real.prod_one_add_le_exp_sum _ (fun p => add_nonneg (hw p) (by positivity))
    _ ≤ Real.exp C := by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib]
      exact add_le_add (hB N) (hsquare.sum_le_tsum _ (fun _ _ => by positivity))

private theorem delange_div_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnd : Tendsto (fun N : ℕ => (N : ℝ) / (d : ℝ)) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (inv_pos.mpr hdR)
  have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hnd).div_const (d : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [Function.comp_apply, Nat.floor_div_eq_div]
  field_simp

private theorem delange_mean (f : ℕ → ℂ) (g : ArithmeticFunction ℂ)
    (hdiv : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, g d = f n)
    (hsum : Summable (fun d : ℕ => ‖g d‖ / (d : ℝ))) :
    ∃ M : ℂ, ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
      ‖((∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)) - M‖ ≤ ε := by
  classical
  let term : ℕ → ℕ → ℂ := fun N d => g d * (((N / d : ℕ) : ℂ) / (N : ℂ))
  have hterm (d : ℕ) :
      Tendsto (term · d) atTop (𝓝 (g d * (1 / (d : ℂ)))) := by
    by_cases hd : d = 0
    · subst d
      simp [term]
    · have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
          (delange_div_ratio d (Nat.pos_of_ne_zero hd))
      simpa [term, Function.comp_def] using h.const_mul (g d)
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, ‖term N d‖ ≤ ‖g d‖ / (d : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN d
    by_cases hd : d = 0
    · simp [term, hd]
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hd)
    have hquot : ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (d : ℝ) := by
      apply (div_le_iff₀ hNR).mpr
      rw [one_div, inv_mul_eq_div, ← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.floor_le (div_nonneg (by positivity) hdR.le)
    simp only [term, norm_mul, norm_div, Complex.norm_natCast]
    calc
      _ ≤ ‖g d‖ * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left hquot (norm_nonneg _)
      _ = _ := (div_eq_mul_one_div _ _).symm
  have hlim := tendsto_tsum_of_dominated_convergence hsum hterm hbound
  have hmean (N : ℕ) :
      ∑' d, term N d = (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
    · have hi : Finset.Icc 1 N = Finset.Ioc 0 N := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hi]
      have hswap : ∑ n ∈ Finset.Ioc 0 N, f n =
          ∑ n ∈ Finset.Ioc 0 N, g n * ((N / n : ℕ) : ℂ) := by
        rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum g N]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [ArithmeticFunction.coe_mul_zeta_apply]
        exact (hdiv n (Finset.mem_Ioc.mp hn).1).symm
      rw [hswap, Finset.sum_div]
      exact Finset.sum_congr rfl (fun d _ => (mul_div_assoc _ _ _).symm)
    · intro d hd
      simp only [Finset.mem_Ioc, not_and_or] at hd
      rcases hd with hd | hd
      · have : d = 0 := by omega
        simp [term, this]
      · have hzero : N / d = 0 := Nat.div_eq_of_lt (lt_of_not_ge hd)
        simp [term, hzero]
  simp_rw [hmean] at hlim
  refine ⟨∑' d, g d * (1 / (d : ℂ)), fun ε hε => ?_⟩
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K, hK⟩ := hlim ε hε
  refine ⟨max K 1, le_max_right _ _, fun N hN => ?_⟩
  exact (by simpa only [dist_eq_norm] using hK N ((le_max_left _ _).trans hN) :
    ‖((∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)) -
      (∑' d, g d * (1 / (d : ℂ)))‖ < ε).le

theorem Conjectures.Goldbach.Delange1961MultiplicativeMeanValueConvergence : (letI := Classical.propDecidable;
∀ f : ℕ → ℂ, f 1 = 1 →
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
  (∀ n : ℕ, ‖f n‖ ≤ 1) →
  (∃ B : ℝ, ∀ X : ℕ, (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, ‖1 - f p‖ / (p : ℝ)) ≤ B) →
  ∃ M : ℂ, ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
    ‖((∑ n ∈ Finset.Icc 1 N, f n) / (N : ℂ)) - M‖ ≤ ε) := by
  classical
  intro f hf1 hmul hnorm hprime
  obtain ⟨g, hgmul, hgpow, hgprime, hgdiv⟩ := delange_convolution f hf1 hmul hnorm
  have hprimeG : ∃ B : ℝ, ∀ X : ℕ,
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, ‖g p‖ / (p : ℝ)) ≤ B := by
    obtain ⟨B, hB⟩ := hprime
    refine ⟨B, fun X => ?_⟩
    convert hB X using 1
    refine Finset.sum_congr (by ext p; simp) (fun p hp => ?_)
    simp only [Finset.mem_filter] at hp
    rw [hgprime p hp.2, norm_sub_rev]
  exact delange_mean f g hgdiv (delange_summable g hgmul hgpow hprimeG)
