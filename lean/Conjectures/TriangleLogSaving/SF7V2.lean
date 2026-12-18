import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.ContDiff.Basic

section
open Nat ArithmeticFunction Finset Filter
open scoped Topology
namespace ScaleF7
noncomputable section

def fac (p : ℕ) : ℝ :=
  let x := (p:ℝ)
  let u := (x/(x-1))^2
  u/((1-1/x)*(1+u/x))

def base (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun t => if Squarefree t ∧ n.Coprime t then (∏ p ∈ t.primeFactors, fac p)^2 else 0,
   by simp⟩

theorem base_formula (n t : ℕ) :
    base n t = if Squarefree t ∧ n.Coprime t then (∏ p ∈ t.primeFactors, fac p)^2 else 0 :=
  rfl

theorem base_nonneg (n t : ℕ) : 0 ≤ base n t := by
  rw [base_formula]
  split <;> positivity

theorem base_mul (n : ℕ) : (base n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [base_formula], ?_⟩
  intro a b ha hb hab
  simp only [base_formula, Nat.squarefree_mul hab,
    Nat.coprime_mul_iff_right, Nat.primeFactors_mul ha hb, prod_union hab.disjoint_primeFactors, mul_pow]
  split_ifs <;> simp_all only [zero_mul,mul_zero] <;> tauto

def diff (n : ℕ) : ArithmeticFunction ℝ := base n * (moebius : ArithmeticFunction ℝ)

theorem diff_mul (n : ℕ) : (diff n).IsMultiplicative :=
  (base_mul n).mul isMultiplicative_moebius.intCast

theorem sum_diff (n t : ℕ) : (∑ d ∈ t.divisors, diff n d) = base n t := by
  rw [← coe_mul_zeta_apply, diff, mul_assoc, coe_moebius_mul_coe_zeta, mul_one]

theorem diff_pp (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    diff n (p^(k+1)) = base n (p^(k+1)) - base n (p^k) := by
  rw [← sum_diff, ← sum_diff n (p^k), Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
    sum_range_succ]
  ring

theorem base_vanish (n : ℕ) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    base n (p^k) = 0 := by
  rw [base_formula, ite_eq_right]
  exact fun h => (show k ≠ 1 by omega) ((Nat.squarefree_pow_iff hp.ne_one (by omega)).mp h.1).2

def ratio (n d : ℕ) : ℝ := diff n d / (d:ℝ)

@[simp] theorem ratio_zero (n : ℕ) : ratio n 0 = 0 := by simp [ratio]
@[simp] theorem ratio_one (n : ℕ) : ratio n 1 = 1 := by simp [ratio,(diff_mul n).map_one]

theorem ratio_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) :
    ratio n (a*b) = ratio n a * ratio n b := by
  unfold ratio
  rw [(diff_mul n).map_mul_of_coprime h, Nat.cast_mul, mul_div_mul_comm]

theorem ratio_p (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ratio n p = (base n p - 1) / (p:ℝ) := by
  have h := diff_pp n hp 0
  rw [pow_zero,pow_one,(base_mul n).map_one] at h
  rw [ratio,h]

theorem ratio_p2 (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ratio n (p^2) = -(base n p) / (p:ℝ)^2 := by
  rw [ratio, diff_pp n hp 1, base_vanish n hp (by omega), pow_one, zero_sub, Nat.cast_pow]

theorem ratio_vanish (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ∉ range 3) :
    ratio n (p^k) = 0 := by
  rw [mem_range] at hk
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [hm, ratio, diff_pp n hp m, base_vanish n hp (by omega),
    base_vanish n hp (by omega), sub_zero, zero_div]

theorem fac_bounds {p : ℕ} (hp : p.Prime) : 1 ≤ fac p ^ 2 ∧ fac p ^ 2 ≤ 1 + 100/(p:ℝ) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨z,hz,he⟩ := exists_nonneg_add_of_le hp2
  unfold fac
  dsimp only
  rw [← he, show (2:ℝ)+z-1 = 1+z by ring]
  have hden : 0 < 1 - 1/((2:ℝ)+z) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have heq : (((2:ℝ)+z)/(1+z))^2 /
      ((1 - 1/(2+z))*(1+((2+z)/(1+z))^2/(2+z))) =
      (2+z)^3/((1+z)*((1+z)^2+(2+z))) := by
    field_simp
    ring_nf
    field_simp
    ring
  rw [heq]
  constructor <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

def major (n d : ℕ) : ℝ := (201+(n:ℝ))/(d:ℝ)^2

theorem major_nonneg (n d : ℕ) : 0 ≤ major n d := by unfold major; positivity

theorem major_sum (n : ℕ) : Summable (major n) := by
  unfold major
  simpa only [← mul_div_assoc, mul_one] using
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (201+(n:ℝ))

theorem ratio_bound {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : p.Prime) :
    |ratio n p| + |ratio n (p^2)| ≤ major n p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hf := fac_bounds hp
  have hf' : fac p ^ 2 ≤ 101 := by
    have hb : 100/(p:ℝ) ≤ 100 := by
      rw [div_le_iff₀ hp0]
      linarith
    linarith [hf.2]
  have hboth : |base n p - 1| ≤ (100+(n:ℝ))/(p:ℝ) ∧ base n p ≤ 101 := by
    rw [base_formula]
    by_cases hc : n.Coprime p
    · rw [ite_eq_left (And.intro hp.prime.squarefree hc), hp.primeFactors, prod_singleton,
        abs_of_nonneg (sub_nonneg.mpr hf.1)]
      exact ⟨(sub_le_iff_le_add'.mpr hf.2).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp0.le), hf'⟩
    · have hd : p ∣ n := by
        by_contra h
        exact hc (hp.coprime_iff_not_dvd.mpr h).symm
      have hle : (p:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hd
      rw [ite_eq_right (fun h => hc h.2), zero_sub, abs_neg, abs_one, le_div_iff₀ hp0]
      constructor <;> linarith
  rw [ratio_p n hp, ratio_p2 n hp, abs_div, abs_div, abs_neg, abs_of_pos hp0,
    abs_of_nonneg (sq_nonneg (p:ℝ)), abs_of_nonneg (base_nonneg n p)]
  calc
    _ ≤ ((100+(n:ℝ))/(p:ℝ))/(p:ℝ) + 101/(p:ℝ)^2 := by
      exact add_le_add (div_le_div_of_nonneg_right hboth.1 hp0.le)
        (div_le_div_of_nonneg_right hboth.2 (sq_nonneg _))
    _ = major n p := by unfold major; field_simp; ring

theorem ratio_sum {n : ℕ} (hn : 0 < n) : Summable (fun d : ℕ => |ratio n d|) := by
  have hlocal : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖|ratio n (p^k)|‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := range 3)
    intro k hk
    rw [ratio_vanish n hp k hk,abs_zero,norm_zero]
  have hprod := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun d => |ratio n d|) (by simp)
    (by intro a b hab; rw [ratio_mul n hab, abs_mul]) hlocal
  apply summable_of_sum_range_le (fun _ => abs_nonneg _) (c := Real.exp (∑' p, major n p))
  intro N
  have ht := (hprod N).2
  have hmem : ∀ d ∈ (range N).erase 0, d ∈ N.smoothNumbers := by
    intro d hd
    exact Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (mem_erase.mp hd).1)
      (mem_range.mp (mem_erase.mp hd).2)
  have he : (∑ d ∈ (range N).erase 0, |ratio n d|) = ∑ d ∈ range N, |ratio n d| := by
    refine sum_subset (erase_subset _ _) ?_
    intro d hd hn0
    have hz : d = 0 := by by_contra h; exact hn0 (mem_erase.mpr ⟨h,hd⟩)
    simp [hz]
  rw [← he,
    ← sum_subtype_of_mem (fun d => |ratio n d|) hmem]
  calc
    _ ≤ ∑' d : N.smoothNumbers, |ratio n d| :=
      ht.summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, |ratio n (p^k)| := ht.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (major n p) := by
      refine Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => abs_nonneg _)) ?_
      intro p hp'
      have hp := Nat.prime_of_mem_primesBelow hp'
      rw [tsum_eq_sum (s := range 3) (by
        intro k hk
        rw [ratio_vanish n hp k hk,abs_zero])]
      simp only [sum_range_succ, sum_range_zero, pow_zero, ratio_one, abs_one, zero_add, pow_one]
      linarith [ratio_bound hn hp,Real.add_one_le_exp (major n p)]
    _ ≤ Real.exp (∑' p, major n p) := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact (major_sum n).sum_le_tsum _ (fun _ _ => major_nonneg _ _)

def eulerTerm (n p : ℕ) : ℝ :=
  if p.Prime then (1-1/(p:ℝ))*(1+base n p/(p:ℝ)) else 1

theorem eulerTerm_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    eulerTerm n p = 1 + ratio n p + ratio n (p^2) := by
  rw [eulerTerm, ite_eq_left hp, ratio_p n hp, ratio_p2 n hp]
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  field_simp
  ring

theorem eulerTerm_pos (n p : ℕ) : 0 < eulerTerm n p := by
  unfold eulerTerm
  split
  · rename_i hp
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have h1 : (0:ℝ) < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')
    have h2 := base_nonneg n p
    exact mul_pos h1 (by positivity)
  · exact one_pos

theorem euler_prod {n : ℕ} (hn : 0 < n) :
    HasProd (eulerTerm n) (∑' d, ratio n d) := by
  have hs : Summable (fun d => ‖ratio n d‖) := by
    simp only [Real.norm_eq_abs]
    exact ratio_sum hn
  have ht := EulerProduct.eulerProduct_hasProd_mulIndicator (ratio_one n)
    (ratio_mul n) hs (ratio_zero n)
  have he : eulerTerm n = Set.mulIndicator {p | Nat.Prime p}
      (fun p => ∑' k : ℕ, ratio n (p^k)) := by
    funext p
    by_cases hp : p.Prime
    · rw [Set.mulIndicator_of_mem (show p ∈ {p | Nat.Prime p} from hp), eulerTerm_prime n hp,
        tsum_eq_sum (s := range 3) (ratio_vanish n hp)]
      simp only [sum_range_succ, sum_range_zero, pow_zero, ratio_one, zero_add, pow_one]
    · rw [Set.mulIndicator_of_notMem (show p ∉ {p | Nat.Prime p} from hp),
        eulerTerm, ite_eq_right hp]
  rwa [he]

theorem euler_pos {n : ℕ} (hn : 0 < n) : 0 < ∏' p, eulerTerm n p := by
  have hsum : Summable (fun p => eulerTerm n p - 1) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (major_sum n)
    intro p
    by_cases hp : p.Prime
    · rw [Real.norm_eq_abs, eulerTerm_prime n hp, add_assoc, add_sub_cancel_left]
      exact (abs_add_le _ _).trans (ratio_bound hn hp)
    · simp only [eulerTerm, ite_eq_right hp, sub_self, norm_zero]
      exact major_nonneg _ _
  have hlogs : Summable (fun p => Real.log (eulerTerm n p)) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hsum
  rw [← Real.rexp_tsum_eq_tprod (eulerTerm_pos n) hlogs]
  exact Real.exp_pos _

theorem prefix_eq (n T : ℕ) :
    (∑ t ∈ Icc 1 T, base n t) = ∑ d ∈ Icc 1 T, diff n d * ((T/d:ℕ):ℝ) := by
  have hhead : (Icc 1 T : Finset ℕ) = Ico 1 (T+1) := by
    ext k
    simp only [mem_Icc,mem_Ico]
    omega
  conv_lhs => rw [hhead,sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ = ∑ k ∈ range T, ∑ d ∈ Icc 1 T, if d ∣ k+1 then diff n d else 0 := by
      refine sum_congr rfl ?_
      intro k hk
      have hkt := mem_range.mp hk
      rw [add_comm, ← sum_diff, ← sum_filter]
      have hd : (k+1).divisors = (Icc 1 T).filter (fun d => d ∣ k+1) := by
        ext d
        rw [Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hdiv,hne⟩
          have h1 := Nat.le_of_dvd (show 0 < k+1 by omega) hdiv
          have h0 : d ≠ 0 := by intro h; simp [h] at hdiv
          exact ⟨⟨by omega, by omega⟩, hdiv⟩
        · rintro ⟨_,hdiv⟩
          exact ⟨hdiv,by omega⟩
      rw [hd]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro d _
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_comm]

theorem fraction_le (T d : ℕ) :
    ((T/d:ℕ):ℝ)/(T:ℝ) ≤ 1/(d:ℝ) := by
  rcases T.eq_zero_or_pos with hT | hT
  · simp [hT]
  have hpos : (0:ℝ) < T := by exact_mod_cast hT
  calc
    _ ≤ ((T:ℝ)/(d:ℝ))/(T:ℝ) := div_le_div_of_nonneg_right Nat.cast_div_le hpos.le
    _ = 1/(d:ℝ) := by rw [div_right_comm, div_self hpos.ne']

theorem fraction_lim (d : ℕ) :
    Tendsto (fun T : ℕ => ((T/d:ℕ):ℝ)/(T:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
  rcases d.eq_zero_or_pos with hd | hd
  · simp [hd]
  have hpos : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : Tendsto (fun T : ℕ => 1/(d:ℝ)-1/(T:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := 1/(d:ℝ))).sub
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall (fun T => fraction_le T d))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  have hTp : (0:ℝ) < T := by exact_mod_cast hT
  have hle : T ≤ d*(T/d)+d := by
    have hm := Nat.mod_lt T hd
    have he := Nat.div_add_mod T d
    omega
  have hle' : (T:ℝ) ≤ (d:ℝ)*((T/d:ℕ):ℝ)+(d:ℝ) := by exact_mod_cast hle
  field_simp
  linarith

theorem mean_lim {n : ℕ} (hn : 0 < n) :
    Tendsto (fun T : ℕ => (∑ t ∈ Icc 1 T, base n t)/(T:ℝ)) atTop
      (𝓝 (∏' p, eulerTerm n p)) := by
  let H : ℕ → ℕ → ℝ := fun T d => diff n d * (((T/d:ℕ):ℝ)/(T:ℝ))
  have hl : ∀ d, Tendsto (fun T => H T d) atTop (𝓝 (ratio n d)) := by
    intro d
    simpa only [H,ratio, mul_one_div] using
      (tendsto_const_nhds (x := diff n d)).mul (fraction_lim d)
  have hb : ∀ T d, ‖H T d‖ ≤ |ratio n d| := by
    intro T d
    dsimp only [H,ratio]
    rw [Real.norm_eq_abs, abs_mul,abs_of_nonneg (show 0 ≤ ((T/d:ℕ):ℝ)/(T:ℝ) by positivity),
      abs_div,abs_of_nonneg (show 0 ≤ (d:ℝ) by positivity)]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (fraction_le T d) (abs_nonneg (diff n d))
  have hs := tendsto_tsum_of_dominated_convergence (ratio_sum hn) hl (Eventually.of_forall hb)
  rw [(euler_prod hn).tprod_eq]
  refine hs.congr' (Eventually.of_forall (fun T => ?_))
  dsimp only
  rw [prefix_eq, Finset.sum_div, tsum_eq_sum (s := Icc 1 T)]
  · simp only [H,mul_div_assoc]
  · intro d hd
    unfold H
    rw [mem_Icc] at hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · rw [Nat.div_eq_of_lt (by omega),Nat.cast_zero,zero_div,mul_zero]

theorem uniform_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ n T : ℕ, (∑ t ∈ Icc 1 T, base n t) ≤ C*(T:ℝ) := by
  obtain ⟨M,hM⟩ := (mean_lim (show 0 < 1 by decide)).bddAbove_range
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro n T
  rcases T.eq_zero_or_pos with hT | hT
  · simp [hT]
  calc
    _ ≤ ∑ t ∈ Icc 1 T, base 1 t := by
      refine sum_le_sum ?_
      intro t _
      rw [base_formula,base_formula]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact (h2 ⟨h1.1, Nat.coprime_one_left _⟩).elim
      · exact sq_nonneg _
      · exact le_rfl
    _ ≤ max M 1 * (T:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < (T:ℝ))).mp
      exact (hM (Set.mem_range_self T)).trans (le_max_left _ _)

end
end ScaleF7
end

section
open MeasureTheory Filter Topology
namespace ScaleF7

noncomputable def slab (f : ℕ → ℝ) (a x : ℝ) :=
  (1/x) * ∑ t ∈ Finset.Icc 1 ⌊a*x⌋₊, f t

noncomputable def sampled (f : ℕ → ℝ) (G : ℝ → ℝ) (a x : ℝ) :=
  slab (fun t => f t * G ((t:ℝ)/x)) a x

theorem slab_lim {f : ℕ → ℝ} {ρ : ℝ}
    (havg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, f t)/(T:ℝ)) atTop (𝓝 ρ))
    {a : ℝ} (ha : 0 ≤ a) : Tendsto (slab f a) atTop (𝓝 (ρ * a)) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have hz : slab f 0 = (fun _ => 0) := by
      funext x
      simp [slab]
    rw [hz, mul_zero]
    exact tendsto_const_nhds
  have hax : Tendsto (fun x : ℝ => a*x) atTop atTop :=
    tendsto_id.const_mul_atTop h
  have hmain := havg.comp (tendsto_nat_floor_atTop.comp hax)
  have hscale := ((tendsto_nat_floor_div_atTop.comp hax).mul_const a)
  rw [one_mul] at hscale
  refine (hmain.mul hscale).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hax.eventually (eventually_ge_atTop 1)] with x hx hax1
  have hf : (0:ℝ) < (⌊a*x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hax1
  dsimp only [Function.comp_apply, slab]
  field_simp

theorem slab_delta {a b x : ℝ} (hab : a ≤ b) (hx : 0 < x) (g : ℕ → ℝ) :
    slab g b x - slab g a x =
      (1/x) * ∑ t ∈ Finset.Icc 1 ⌊b*x⌋₊ \ Finset.Icc 1 ⌊a*x⌋₊, g t := by
  have hsub : Finset.Icc 1 ⌊a*x⌋₊ ⊆ Finset.Icc 1 ⌊b*x⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_right hab hx.le))
  rw [Finset.sum_sdiff_eq_sub hsub, mul_sub]
  rfl

theorem sample_delta {f : ℕ → ℝ} {G : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    {a b x lo hi : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hG : ∀ u ∈ Set.Icc a b, lo ≤ G u ∧ G u ≤ hi) :
    lo * (slab f b x - slab f a x) ≤ sampled f G b x - sampled f G a x ∧
    sampled f G b x - sampled f G a x ≤ hi * (slab f b x - slab f a x) := by
  have hpoint : ∀ t ∈ Finset.Icc 1 ⌊b*x⌋₊ \ Finset.Icc 1 ⌊a*x⌋₊,
      lo ≤ G ((t:ℝ)/x) ∧ G ((t:ℝ)/x) ≤ hi := by
    intro t ht
    obtain ⟨htb, hta⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp htb
    have h3 : ⌊a*x⌋₊ < t := lt_of_not_ge fun he => hta (Finset.mem_Icc.mpr ⟨ht1, he⟩)
    apply hG
    exact ⟨(le_div_iff₀ hx).mpr ((Nat.floor_lt (mul_nonneg ha hx.le)).mp h3).le,
      (div_le_iff₀ hx).mpr ((Nat.le_floor_iff (mul_nonneg (ha.trans hab) hx.le)).mp ht2)⟩
  unfold sampled
  rw [slab_delta hab hx f, slab_delta hab hx (fun t => f t * G ((t:ℝ)/x)),
      mul_left_comm lo, mul_left_comm hi]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_comm lo]
    exact mul_le_mul_of_nonneg_left (hpoint t ht).1 (hf t)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_comm hi]
    exact mul_le_mul_of_nonneg_left (hpoint t ht).2 (hf t)

theorem piece_control {f : ℕ → ℝ} {G : ℝ → ℝ} {ρ : ℝ}
    (hf : ∀ t, 0 ≤ f t) (hρ : 0 < ρ)
    (havg : Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, f t)/(T:ℝ)) atTop (𝓝 ρ))
    (hG : ContinuousOn G (Set.Icc 0 1))
    {a b η : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hη : 0 < η)
    (hclose : ∀ u ∈ Set.Icc a b, G a - η ≤ G u ∧ G u ≤ G a + η) :
    ∀ᶠ x in atTop, |sampled f G b x - sampled f G a x -
      ρ * (∫ u in a..b, G u)| ≤ 3 * η * ρ * (b-a) := by
  have hint : IntervalIntegrable G volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le (hG.mono (Set.Icc_subset_Icc ha hb))
  have hlo : (b-a) * (G a - η) ≤ ∫ u in a..b, G u := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (c := G a - η))
        hint (fun u hu => (hclose u hu).1)
  have hhi : (∫ u in a..b, G u) ≤ (b-a) * (G a + η) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le hint (intervalIntegrable_const (c := G a + η))
        (fun u hu => (hclose u hu).2)
  have gap := mul_pos (mul_pos hη hρ) (sub_pos.mpr hab)
  have hlim := (slab_lim havg (ha.trans hab.le)).sub (slab_lim havg ha)
  have lower : ρ * (∫ u in a..b, G u) - 3 * η * ρ * (b-a) <
      (G a - η) * (ρ * b - ρ * a) := by
    linarith only [mul_le_mul_of_nonneg_left hhi hρ.le, gap]
  have upper : (G a + η) * (ρ * b - ρ * a) <
      ρ * (∫ u in a..b, G u) + 3 * η * ρ * (b-a) := by
    linarith only [mul_le_mul_of_nonneg_left hlo hρ.le, gap]
  filter_upwards [eventually_gt_atTop (0:ℝ), (hlim.const_mul _).eventually_const_lt lower,
    (hlim.const_mul _).eventually_lt_const upper] with x hx h₁ h₂
  obtain ⟨hs₁, hs₂⟩ := sample_delta hf ha hab.le hx hclose
  exact abs_le.mpr ⟨by linarith only [h₁, hs₁], by linarith only [h₂, hs₂]⟩

theorem weighted (f : ℕ → ℝ) (G : ℝ → ℝ) (ρ : ℝ)
    (hf0 : f 0 = 0) (hf : ∀ t, 0 ≤ f t) (hρ : 0 < ρ)
    (havg : Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, f t)/(T:ℝ))
      Filter.atTop (nhds ρ))
    (hG : ContinuousOn G (Set.Icc 0 1)) (hsupp : ∀ t : ℝ, 1 ≤ t → G t = 0) :
    Filter.Tendsto (fun x : ℝ => (1/x) * ∑ᶠ t : ℕ, f t * G ((t:ℝ)/x))
      Filter.atTop (nhds (ρ * (∫ t in (0:ℝ)..1, G t))) := by
  have hfin : ∀ x : ℝ, 0 < x →
      (1/x) * (∑ᶠ t : ℕ, f t * G ((t:ℝ)/x)) = sampled f G 1 x := by
    intro x hx
    unfold sampled slab
    rw [one_mul]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro t ht
    change f t * G ((t:ℝ)/x) ≠ 0 at ht
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra! hh
      have : t = 0 := by omega
      exact ht (by rw [this, hf0, zero_mul])
    · apply Nat.le_floor
      by_contra! hh
      exact ht (by rw [hsupp _ ((one_le_div hx).mpr hh.le), mul_zero])
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(4*ρ)
  have hη : 0 < η := by unfold η; positivity
  have hηε : 3*η*ρ < ε := by
    unfold η
    field_simp
    linarith
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hG) η hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let p : ℕ → ℝ := fun i => (i:ℝ)/((n:ℝ)+1)
  have p0 : p 0 = 0 := by simp [p]
  have p1 : p (n+1) = 1 := by
    unfold p
    push_cast
    exact div_self (by positivity)
  have pmono : StrictMono p := by
    intro i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)
  have total : ∀ i : ℕ, i ≤ n + 1 →
      ∀ᶠ x in atTop, |sampled f G (p i) x - ρ * (∫ u in (0:ℝ)..p i, G u)| ≤ 3*η*ρ*p i := by
    intro i
    induction i with
    | zero =>
      intro _
      filter_upwards with x
      simp [p0, sampled, slab]
    | succ i ih =>
      intro hi
      have ha : 0 ≤ p i := p0.symm.trans_le (pmono.monotone (Nat.zero_le i))
      have hab : p i < p (i+1) := pmono (Nat.lt_succ_self _)
      have hb : p (i+1) ≤ 1 := (pmono.monotone hi).trans_eq p1
      have hs : p (i+1) - p i < δ := by
        rw [show p (i+1) - p i = 1/((n:ℝ)+1) by unfold p; push_cast; ring]
        exact hn
      have close : ∀ u ∈ Set.Icc (p i) (p (i+1)), G (p i) - η ≤ G u ∧ G u ≤ G (p i) + η := by
        intro u h
        have hdist : dist u (p i) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
          exact lt_of_le_of_lt (sub_le_sub h.2 le_rfl) hs
        have hv := hu u ⟨ha.trans h.1, h.2.trans hb⟩ (p i) ⟨ha, hab.le.trans hb⟩ hdist
        rw [Real.dist_eq, abs_lt] at hv
        constructor <;> linarith
      have hctrl := piece_control hf hρ havg hG ha hab hb hη close
      have i₁ : IntervalIntegrable G volume 0 (p i) :=
        ContinuousOn.intervalIntegrable_of_Icc ha
          (hG.mono (Set.Icc_subset_Icc le_rfl (hab.le.trans hb)))
      have i₂ : IntervalIntegrable G volume (p i) (p (i+1)) :=
        ContinuousOn.intervalIntegrable_of_Icc hab.le (hG.mono (Set.Icc_subset_Icc ha hb))
      filter_upwards [ih (by omega), hctrl] with x hx hy
      rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
      rw [abs_le] at hx hy ⊢
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have ht := total (n+1) le_rfl
  rw [p1] at ht
  filter_upwards [ht, eventually_gt_atTop (0:ℝ)] with x hx hp
  rw [Real.dist_eq, hfin x hp]
  exact hx.trans_lt (by simpa only [mul_one] using hηε)

end ScaleF7
end

section
open Filter Topology
namespace ScaleF7

theorem scale (f : ℕ → ℝ) (J : ℝ → ℝ) (ρ I : ℝ)
    (hlim : Filter.Tendsto (fun x : ℝ => (1/x) * ∑ᶠ t : ℕ,
      f t * (J (1/((t:ℝ)/x)^2)/((t:ℝ)/x)^4)) Filter.atTop (nhds (ρ * I)))
    (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    Filter.Tendsto (fun h : ℝ => h^(3/2:ℝ) * ∑ᶠ t : ℕ,
      f t / (t:ℝ)^4 * J (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))) Filter.atTop
      (nhds (ρ*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let X : ℝ → ℝ := fun h => Real.sqrt (h*((r:ℝ)/(m:ℝ)))
  have hX : Tendsto X atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const (div_pos hr' hm'))
  let c := ((m:ℝ)/(r:ℝ))^(3/2:ℝ)
  rw [show ρ*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I = c*(ρ*I) by unfold c; ring]
  refine ((hlim.comp hX).const_mul c).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have hp : 0 < h*((r:ℝ)/(m:ℝ)) := by positivity
  have hx : 0 < X h := Real.sqrt_pos_of_pos hp
  have hx2 : (X h)^2 = h*((r:ℝ)/(m:ℝ)) := Real.sq_sqrt hp.le
  have hc : c * (X h)^3 = h^(3/2:ℝ) := by
    have hs : (X h)^3 = (h*((r:ℝ)/(m:ℝ)))^(3/2:ℝ) := by
      unfold X
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
      norm_num
    rw [hs]
    unfold c
    rw [← Real.mul_rpow (div_pos hm' hr').le hp.le]
    congr 1
    field_simp
  have hfactor : (∑ᶠ t : ℕ, f t * (J (1/((t:ℝ)/X h)^2)/((t:ℝ)/X h)^4)) =
      (X h)^4 * (∑ᶠ t : ℕ, f t / (t:ℝ)^4 * J (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))) := by
    rw [mul_finsum]
    apply finsum_congr
    intro t
    have he : 1 / ((t:ℝ) / X h)^2 = h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2) := by
      rw [div_pow, one_div, inv_div, hx2]
      ring
    rw [he, div_pow, div_div_eq_mul_div]
    ring
  dsimp only [Function.comp_apply]
  rw [hfactor, ← hc]
  exact (fun (R : ℝ) => show c * (1 / X h * ((X h)^4 * R)) = c * (X h)^3 * R by
    field_simp) _

end ScaleF7
end

section
open MeasureTheory Set
open scoped Interval
namespace ScaleF7

noncomputable def clipf (Φ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  let u := max t (1/4)
  let v := max y 1
  (Φ ((1/u^2)/v^2))^2/u^4

theorem cclipf (Φ : ℝ → ℝ) (hc : Continuous Φ) :
    Continuous (Function.uncurry (clipf Φ)) := by
  change Continuous (fun x : ℝ × ℝ => (Φ ((1/(max x.1 (1/4))^2)/(max x.2 1)^2))^2/(max x.1 (1/4))^4)
  fun_prop (disch := intros; positivity)

theorem lower_zero (Φ : ℝ → ℝ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    Φ ((1/t^2)/y^2) = 0 := by
  apply hz
  by_cases h : t = 0
  · simp [h]
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hty : t*y ≤ 1/2 := by
    calc
      _ ≤ 1/4*(2:ℝ) := mul_le_mul ht' hy.2 hy0.le (by norm_num)
      _ = _ := by norm_num
  intro hh
  have hi := hh.2
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at hi
  nlinarith [pow_le_pow_left₀ (mul_nonneg ht hy0.le) hty 2]

theorem clipf_eq (Φ : ℝ → ℝ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) (t : ℝ) (ht : 0 ≤ t) :
    clipf Φ t y = (Φ ((1/t^2)/y^2))^2/t^4 := by
  unfold clipf
  simp only [max_eq_left hy.1]
  rcases le_total t (1/4) with h | h
  · rw [max_eq_right h, lower_zero Φ hz y hy t ht h, lower_zero Φ hz y hy (1/4) (by norm_num) le_rfl]
    simp
  · rw [max_eq_left h]

theorem clipf_support (Φ : ℝ → ℝ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) (t : ℝ) (hne : clipf Φ t y ≠ 0) :
    (y * Real.sqrt 2)⁻¹ < t ∧ t < y⁻¹ := by
  have ht : 1/4 < t := by
    by_contra! h
    apply hne
    simp only [clipf, max_eq_left hy.1, max_eq_right h, lower_zero Φ hz y hy (1/4) (by norm_num) le_rfl]
    simp
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have ht0 : 0 < t := by linarith
  have hi : (1/t^2)/y^2 ∈ Ioo (1:ℝ) 2 := by
    by_contra h
    apply hne
    rw [clipf_eq Φ hz y hy t ht0.le, hz _ h]
    simp
  obtain ⟨h1,h2⟩ := hi
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at h2
  constructor
  · rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    by_contra! he
    have hh := pow_le_pow_left₀ (by positivity) he 2
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hh
    nlinarith
  · rw [← one_div, lt_div_iff₀ hy0]
    by_contra! he
    nlinarith [pow_le_pow_left₀ zero_le_one he 2]
set_option maxHeartbeats 800000 in
theorem change_range (Φ : ℝ → ℝ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) :
    (∫ t : ℝ in Icc (0:ℝ) 1, clipf Φ t y) =
    ∫ t in (y * Real.sqrt 2)⁻¹..(y * Real.sqrt 1)⁻¹, clipf Φ t y := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  let f := fun x : ℝ => (y * Real.sqrt x)⁻¹
  let g := fun t : ℝ => clipf Φ t y
  have h1 : f 1 = y⁻¹ := by simp [f]
  have h12 : f 2 ≤ f 1 := by
    rw [h1]
    exact inv_anti₀ hy0 <| by
      change y ≤ y * Real.sqrt 2
      exact le_mul_of_one_le_right hy0.le (Real.one_le_sqrt.mpr (by norm_num))
  have hs (t : ℝ) (ht : g t ≠ 0) : t ∈ Ioc (f 2) (f 1) := by
    rw [h1]
    exact ⟨(clipf_support Φ hz y hy t ht).1,(clipf_support Φ hz y hy t ht).2.le⟩
  have hcompact : (∫ t : ℝ in Icc (0:ℝ) 1, g t) = ∫ t in f 2..f 1, g t := by
    rw [intervalIntegral.integral_of_le h12]
    trans (∫ t : ℝ, g t)
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      by_contra he
      have hst := hs t he
      apply ht
      refine ⟨(show 0 < f 2 by unfold f; positivity).le.trans hst.1.le, hst.2.trans ?_⟩
      rw [h1]
      exact inv_le_one_of_one_le₀ hy.1
    · symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      exact not_ne_iff.mp fun he => ht (hs t he)
  exact hcompact

theorem jac_ok (y : ℝ) (hy0 : 0 < y) :
  let f := fun x : ℝ => (y * Real.sqrt x)⁻¹
  let f' := fun x : ℝ => -(y * (1 / (2 * Real.sqrt x))) / (y * Real.sqrt x)^2
  (∀ x ∈ [[(1:ℝ),2]], HasDerivAt f (f' x) x) ∧ ContinuousOn f' [[(1:ℝ),2]] := by
  intro f f'
  have hpos (x : ℝ) (hx : x ∈ [[(1:ℝ),2]]) : 0 < x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    exact zero_lt_one.trans_le hx.1
  have hder : ∀ x ∈ [[(1:ℝ),2]], HasDerivAt f (f' x) x := by
    intro x hx
    have hp := hpos x hx
    exact (((hasDerivAt_id' x).sqrt hp.ne').const_mul y).inv (by positivity)
  have hcont : ContinuousOn f' [[(1:ℝ),2]] := by
    have hsqr : ContinuousOn Real.sqrt [[(1:ℝ),2]] := Real.continuous_sqrt.continuousOn
    have hn (x : ℝ) (hx : x ∈ [[(1:ℝ),2]]) : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (hpos _ hx)).ne'
    exact (continuousOn_const.mul (continuousOn_const.div (continuousOn_const.mul hsqr)
      (fun x hx => mul_ne_zero (by norm_num) (hn x hx)))).neg.div
      ((continuousOn_const.mul hsqr).pow 2) (fun x hx => pow_ne_zero _ (mul_ne_zero hy0.ne' (hn x hx)))
  exact ⟨hder,hcont⟩

theorem jac_comp (Φ : ℝ → ℝ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) :
  let f := fun x : ℝ => (y * Real.sqrt x)⁻¹
  let f' := fun x : ℝ => -(y * (1 / (2 * Real.sqrt x))) / (y * Real.sqrt x)^2
  let g := fun t : ℝ => clipf Φ t y
  (∫ x in (1:ℝ)..2, (g ∘ f) x * f' x) =
    ∫ x in (1:ℝ)..2, -(y^3/2)*(Real.sqrt x * (Φ x)^2) := by
  intro f f' g
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  have hpos (x : ℝ) (hx : x ∈ [[(1:ℝ),2]]) : 0 < x := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
    exact zero_lt_one.trans_le hx.1
  have heq : (∫ x in (1:ℝ)..2, (g ∘ f) x * f' x) =
      ∫ x in (1:ℝ)..2, -(y^3/2)*(Real.sqrt x * (Φ x)^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hp := hpos x hx
    have hp' : 0 < Real.sqrt x := by positivity
    have he : (1 / (f x)^2)/y^2 = x := by
      unfold f
      rw [inv_pow, one_div, inv_inv, mul_pow, Real.sq_sqrt hp.le]
      field_simp
    change clipf Φ (f x) y * f' x = _
    rw [clipf_eq Φ hz y hy (f x) (by unfold f; positivity), he]
    unfold f f'
    field_simp
  exact heq

theorem change_one (Φ : ℝ → ℝ) (hc : Continuous Φ) (hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0)
    (y : ℝ) (hy : y ∈ Icc (1:ℝ) 2) :
    (∫ t : ℝ in Icc (0:ℝ) 1, clipf Φ t y) =
    (y^3 / 2) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
  let f := fun x : ℝ => (y * Real.sqrt x)⁻¹
  let f' := fun x : ℝ => -(y * (1 / (2 * Real.sqrt x))) / (y * Real.sqrt x)^2
  let g := fun t : ℝ => clipf Φ t y
  have hcompact : (∫ t : ℝ in Icc (0:ℝ) 1, clipf Φ t y) = ∫ t in f 2..f 1, g t := change_range Φ hz y hy
  have hj : (∀ x ∈ [[(1:ℝ),2]], HasDerivAt f (f' x) x) ∧ ContinuousOn f' [[(1:ℝ),2]] := jac_ok y hy0
  have hg : Continuous g := by
    change Continuous (fun t : ℝ => (Φ ((1/(max t (1/4))^2)/(max y 1)^2))^2/(max t (1/4))^4)
    fun_prop (disch := intros; positivity)
  have hsub : (∫ x in (1:ℝ)..2, (g ∘ f) x * f' x) = ∫ t in f 1..f 2, g t :=
    intervalIntegral.integral_comp_mul_deriv (f := f) (f' := f') (g := g) hj.1 hj.2 hg
  have hsupp : (∫ x in (1:ℝ)..2, Real.sqrt x * (Φ x)^2) =
      ∫ x : ℝ, Real.sqrt x * (Φ x)^2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hz x fun h => hx ⟨h.1,h.2.le⟩]
  calc
    _ = ∫ t in f 2..f 1, g t := hcompact
    _ = -(∫ t in f 1..f 2, g t) := intervalIntegral.integral_symm _ _
    _ = -(∫ x in (1:ℝ)..2, (g ∘ f) x * f' x) := congrArg Neg.neg hsub.symm
    _ = -(∫ x in (1:ℝ)..2, -(y^3/2)*(Real.sqrt x * (Φ x)^2)) :=
      congrArg Neg.neg (jac_comp Φ hz y hy)
    _ = _ := by rw [intervalIntegral.integral_const_mul, hsupp, neg_mul, neg_neg]

theorem kernel_pos (Φ W : ℝ → ℝ) (hφ : Continuous Φ) (hw : Continuous W)
    (hh : ∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
      (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    (hne : ∃ x, Φ x ≠ 0) (hpos : ∃ x, 0 < W x) :
    0 < (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := hpos
  have hy0 : 0 < y := lt_trans zero_lt_one (show y ∈ Ioo (1:ℝ) (3/2) from
      Classical.byContradiction fun h => hy.ne' ((hh y).2.1 h)).1
  have hx0 : 0 < x := lt_trans zero_lt_one (show x ∈ Ioo (1:ℝ) 2 from
      Classical.byContradiction fun h => hx ((hh x).1 h)).1
  apply div_pos _ (by norm_num)
  apply mul_pos
  · have hc : Continuous (fun u : ℝ => W u * u^3) := by fun_prop
    refine integral_pos_of_integrable_nonneg_ne_zero (x := y) hc ?_ ?_ (mul_ne_zero hy.ne' (pow_ne_zero 3 hy0.ne'))
    · apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (1:ℝ)) (b := 3/2))
      intro z hz
      by_contra hn
      apply hz
      simp [(hh z).2.1 (fun h => hn (Ioo_subset_Icc_self h))]
    · intro z
      change 0 ≤ W z * z^3
      by_cases hn : z ∈ Ioo (1:ℝ) (3/2)
      · exact mul_nonneg (hh z).2.2.1 (pow_nonneg (zero_le_one.trans hn.1.le) 3)
      · simp [(hh z).2.1 hn]
  · have hc : Continuous (fun u : ℝ => Real.sqrt u * (Φ u)^2) := by fun_prop
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x) hc ?_ ?_ (mul_ne_zero (Real.sqrt_pos.mpr hx0).ne' (pow_ne_zero 2 hx))
    · apply hc.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (1:ℝ)) (b := 2))
      intro z hz
      by_contra hn
      apply hz
      simp [(hh z).1 (fun h => hn (Ioo_subset_Icc_self h))]
    · intro z
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 900000 in
theorem kernel (Φ W : ℝ → ℝ) (hΦ : ∀ order : ℕ, ContDiff ℝ order Φ)
    (hW : ∀ order : ℕ, ContDiff ℝ order W)
    (hh : ∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
      (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    (hne : ∃ x, Φ x ≠ 0) (hpos : ∃ x, 0 < W x) :
    let J : ℝ → ℝ := fun v => ∫ y : ℝ, W y * (Φ (v/y^2))^2
    let I : ℝ := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
    let G : ℝ → ℝ := fun t => J (1/t^2)/t^4
    0 < I ∧ ContinuousOn G (Set.Icc 0 1) ∧ (∀ t : ℝ, 1 ≤ t → G t = 0) ∧
      (∫ t in (0:ℝ)..1, G t) = I := by
  intro J I G
  have hφ := (hΦ 0).continuous
  have hw := (hW 0).continuous
  have hz : ∀ x, x ∉ Ioo (1:ℝ) 2 → Φ x = 0 := fun x => (hh x).1
  have hwz (y : ℝ) (hy : y ∉ Icc (1:ℝ) 2) : W y = 0 := by
    apply (hh y).2.1
    intro he
    exact hy ⟨he.1.le,by linarith [he.2]⟩
  let F := fun t y : ℝ => W y * clipf Φ t y
  have hc : Continuous (Function.uncurry F) :=
    (hw.comp continuous_snd).mul (cclipf Φ hφ)
  have hrep (t : ℝ) (ht : 0 ≤ t) : G t = ∫ y in Icc (1:ℝ) 2, F t y := by
    unfold G J
    rw [← integral_div]
    have hr : (∫ y in Icc (1:ℝ) 2, W y * Φ (1/t^2/y^2)^2 / t^4) =
        ∫ y : ℝ, W y * Φ (1/t^2/y^2)^2 / t^4 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [hwz y hy]
    rw [← hr]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp only [F, clipf_eq Φ hz y hy t ht, mul_div_assoc]
  refine ⟨kernel_pos Φ W hφ hw hh hne hpos, ?_, ?_, ?_⟩
  · have hp : Continuous (fun t => ∫ y in Icc (1:ℝ) 2, F t y) :=
      continuous_parametric_integral_of_continuous hc isCompact_Icc
    exact hp.continuousOn.congr fun t ht => hrep t ht.1
  · intro t ht
    rw [hrep t (zero_le_one.trans ht)]
    trans (∫ _ in Icc (1:ℝ) 2, (0:ℝ))
    · apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      have he : clipf Φ t y = 0 := by
        by_contra hn
        have hyt := (clipf_support Φ hz y hy t hn).2
        exact (not_lt_of_ge (le_trans (inv_le_one_of_one_le₀ hy.1) ht)) hyt
      simp [F, he]
    · simp
  · have hint : Integrable (Function.uncurry F)
        ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (1:ℝ) 2))) := by
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    trans ∫ t in Icc (0:ℝ) 1, ∫ y in Icc (1:ℝ) 2, F t y
    · exact setIntegral_congr_fun measurableSet_Icc fun t ht => hrep t ht.1
    rw [integral_integral_swap hint]
    let J₀ := ∫ x : ℝ, Real.sqrt x * (Φ x)^2
    trans ∫ y in Icc (1:ℝ) 2, W y * y^3 * J₀ / 2
    · apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      simp only [F, J₀, integral_const_mul, change_one Φ hφ hz y hy]
      ring
    · have hcut : (∫ y in Icc (1:ℝ) 2, W y * y^3) = ∫ y : ℝ, W y * y^3 := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        simp [hwz y hy]
      rw [integral_div, integral_mul_const, hcut]

end ScaleF7
end

open MeasureTheory
theorem Conjectures.TriangleLogSaving.SF7V2 : 
∀ Φ W : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order Φ) → (∀ order : ℕ, ContDiff ℝ order W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let L : ℕ → ℝ := fun t => ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
let f : ℕ → ℕ → ℝ := fun n t =>
 if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
let ρ : ℕ → ℝ := fun n =>
 ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
let J : ℝ → ℝ := fun v => ∫ y : ℝ, W y * (Φ (v/y^2))^2
let I : ℝ := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
0 < I ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
  Multipliable (fun p : ℕ => if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1) ∧
  0 < ρ n ∧ (∀ T : ℕ, (∑ t ∈ Finset.Icc 1 T, f n t) ≤ C*(T:ℝ)) ∧
  Filter.Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, f n t)/(T:ℝ)) Filter.atTop (nhds (ρ n)) ∧
  ∀ r m : ℕ, 0 < r → 0 < m →
   Filter.Tendsto (fun h : ℝ => h^(3/2:ℝ) * ∑ᶠ t : ℕ,
    f n t / (t:ℝ)^4 * J (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))) Filter.atTop
    (nhds (ρ n*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I)) := by
  intro Φ W hΦ hW hh hne hpos L f ρ J I
  obtain ⟨hi,hcont,hout,hintegral⟩ := ScaleF7.kernel Φ W hΦ hW hh hne hpos
  obtain ⟨C,hC,hprefix⟩ := ScaleF7.uniform_prefix
  refine ⟨hi,C,hC,?_⟩
  intro n hn
  have havg := ScaleF7.mean_lim hn
  have hρ := ScaleF7.euler_pos hn
  refine ⟨(ScaleF7.euler_prod hn).multipliable,hρ,hprefix n,havg,?_⟩
  have hlim := ScaleF7.weighted (f n) (fun t => J (1/t^2)/t^4) (ρ n)
    (show ScaleF7.base n 0 = 0 by simp) (ScaleF7.base_nonneg n) hρ havg hcont hout
  change (∫ t in (0:ℝ)..1, J (1/t^2)/t^4) = I at hintegral
  rw [hintegral] at hlim
  exact ScaleF7.scale (f n) J (ρ n) I hlim
