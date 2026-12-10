import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace LiuChenDeletion

private noncomputable def weight (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then (3/5)*t^2*(1-t) else 0

private theorem weight_bounds (t : ℝ) :
    0 ≤ weight t ∧ weight t ≤ 4/45 ∧ weight t ≤ (3/5)*t^2 := by
  unfold weight
  split_ifs with h
  · obtain ⟨lo, hi⟩ := h
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hi), ?_, ?_⟩
    · nlinarith only [mul_nonneg (sq_nonneg (t-2/3)) (show 0 ≤ t+1/3 by linarith)]
    · nlinarith only [mul_nonneg (sq_nonneg t) lo]
  · exact ⟨le_rfl, by norm_num, by positivity⟩

private noncomputable def primesTo (z : ℝ) := (Ioc 0 ⌊z⌋₊).filter Nat.Prime

private lemma mem_primesTo {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : (p : ℝ) ≤ z) :
    p ∈ primesTo z := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hz⟩, hp⟩

private noncomputable def mass (s : Finset ℕ) (k b : ℕ) : ℝ :=
  ∑ p ∈ s, if p^k = b then Real.log p else 0

private lemma mass_nonneg (s : Finset ℕ) (k b : ℕ) : 0 ≤ mass s k b := by
  apply sum_nonneg
  intro p _
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma mass_pay {p k : ℕ} {s : Finset ℕ} (hp : p ∈ s) :
    Real.log p ≤ mass s k (p^k) := by
  unfold mass
  simpa only [ite_true] using single_le_sum (s := s)
    (f := fun q : ℕ => if q^k = p^k then Real.log (q:ℝ) else 0)
    (fun q _ => by split_ifs; exact Real.log_natCast_nonneg _; exact le_rfl) hp

private lemma mass_sum (a s : Finset ℕ) (k : ℕ) :
    ∑ b ∈ a, mass s k b ≤ ∑ p ∈ s, Real.log p := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

private noncomputable def layers (s : Finset ℕ) (K b : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 K, mass s k b

private lemma layers_nonneg (s : Finset ℕ) (K b : ℕ) : 0 ≤ layers s K b :=
  sum_nonneg fun _ _ => mass_nonneg _ _ _

private lemma layers_pay {p k K : ℕ} {s : Finset ℕ} (hp : p ∈ s) (hk : k ∈ Icc 1 K) :
    Real.log p ≤ layers s K (p^k) :=
  (mass_pay hp).trans (single_le_sum (fun j _ => mass_nonneg s j (p^k)) hk)

private lemma layers_sum (a s : Finset ℕ) (K : ℕ) :
    ∑ b ∈ a, layers s K b ≤ (K:ℝ) * ∑ p ∈ s, Real.log p := by
  unfold layers
  rw [sum_comm]
  calc
    _ ≤ ∑ _k ∈ Icc 1 K, ∑ p ∈ s, Real.log p :=
      sum_le_sum fun _ _ => mass_sum _ _ _
    _ = _ := by simp

private lemma primesTo_sum {z : ℝ} (hz : 0 ≤ z) :
    ∑ p ∈ primesTo z, Real.log p ≤ Real.log 4 * z :=
  Chebyshev.theta_le_log4_mul_x hz

private lemma factors_sum {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  rw [← Real.log_prod (s := N.primeFactors) (f := fun p : ℕ => (p:ℝ))
    (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
  have hp : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Real.log_le_log (by exact_mod_cast hp)
  exact_mod_cast Nat.le_of_dvd hN N.prod_primeFactors_dvd

private lemma root_mem {p k j N : ℕ} (hp : p.Prime) (hj : 0 < j) (hjk : j ≤ k)
    (hn : p^k ≤ N) : p ∈ primesTo ((N:ℝ)^(1/(j:ℝ))) := by
  apply mem_primesTo hp
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hj),
    Real.rpow_natCast]
  exact_mod_cast (Nat.pow_le_pow_right hp.one_lt.le hjk).trans hn

private lemma exponent_le {p k N : ℕ} (hp : p.Prime) (hn : p^k ≤ N) :
    k ≤ ⌊Real.log (N:ℝ) / Real.log 2⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (Nat.pow_le_pow_left hp.two_le k).trans hn

private noncomputable def scale (N : ℕ) (z : ℝ) : ℝ := (3/5)*(z/(N:ℝ))^2

private lemma weight_le_scale {N b : ℕ} {z : ℝ} (hz : (b:ℝ) ≤ z) :
    weight ((b:ℝ)/N) ≤ scale N z := by
  apply (weight_bounds _).2.2.trans
  unfold scale
  gcongr

private noncomputable def budget (N : ℕ) (Y : ℝ) (b : ℕ) : ℝ :=
  let K := ⌊Real.log (N:ℝ) / Real.log 2⌋₊
  scale N Y * mass (primesTo Y) 1 b +
    scale N (Y^2) * mass (primesTo Y) 2 b +
    (4/45) * mass (primesTo ((N:ℝ)^(1/3:ℝ))) 3 b +
    (4/45) * layers (primesTo ((N:ℝ)^(1/4:ℝ))) K b +
    (4/45) * layers N.primeFactors K b

private lemma scale_nonneg (N : ℕ) (z : ℝ) : 0 ≤ scale N z := by
  unfold scale
  positivity

private lemma budget_nonneg (N b : ℕ) (Y : ℝ) : 0 ≤ budget N Y b := by
  unfold budget
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (scale_nonneg _ _) (mass_nonneg _ _ _))
    (mul_nonneg (scale_nonneg _ _) (mass_nonneg _ _ _)))
    (mul_nonneg (by norm_num) (mass_nonneg _ _ _)))
    (mul_nonneg (by norm_num) (layers_nonneg _ _ _)))
    (mul_nonneg (by norm_num) (layers_nonneg _ _ _))

private lemma pay_prime_power {N p k : ℕ} {Y : ℝ} (hN : 2 ≤ N)
    (hp : p.Prime) (hk : 0 < k) (hb : p^k ≤ N)
    (bad : (p:ℝ) ≤ Y ∨ p ∣ N) :
    Real.log p * weight (((p^k:ℕ):ℝ)/N) ≤ budget N Y (p^k) := by
  let K := ⌊Real.log (N:ℝ) / Real.log 2⌋₊
  have hK : k ∈ Icc 1 K := mem_Icc.mpr ⟨hk, exponent_le hp hb⟩
  have peak : Real.log p * weight (((p^k:ℕ):ℝ)/N) ≤ (4/45)*Real.log p := by
    rw [mul_comm (Real.log _)]
    exact mul_le_mul_of_nonneg_right (weight_bounds _).2.1 (Real.log_natCast_nonneg _)
  have h1 := mul_nonneg (scale_nonneg N Y) (mass_nonneg (primesTo Y) 1 (p^k))
  have h2 := mul_nonneg (scale_nonneg N (Y^2)) (mass_nonneg (primesTo Y) 2 (p^k))
  have h3 := mass_nonneg (primesTo ((N:ℝ)^(1/3:ℝ))) 3 (p^k)
  have h4 := layers_nonneg (primesTo ((N:ℝ)^(1/4:ℝ))) K (p^k)
  have hd := layers_nonneg N.primeFactors K (p^k)
  unfold budget
  change _ ≤ _ + _ + _ + (4/45)* layers _ K _ + (4/45)*layers _ K _
  rcases bad with hsmall | hdiv
  · have hmem := mem_primesTo hp hsmall
    by_cases e1 : k = 1
    · subst k
      have hw := weight_le_scale (N := N) (b := p^1) (by simpa using hsmall)
      have bound := mul_le_mul hw (mass_pay (k := 1) hmem)
        (Real.log_natCast_nonneg p) (scale_nonneg N Y)
      rw [mul_comm (Real.log _)]
      linarith only [bound, h2, h3, h4, hd]
    by_cases e2 : k = 2
    · subst k
      have hsq : ((p^2:ℕ):ℝ) ≤ Y^2 := by push_cast; gcongr
      have hw := weight_le_scale (N := N) hsq
      have bound := mul_le_mul hw (mass_pay (k := 2) hmem)
        (Real.log_natCast_nonneg p) (scale_nonneg N (Y^2))
      rw [mul_comm (Real.log _)]
      linarith only [bound, h1, h3, h4, hd]
    by_cases e3 : k = 3
    · subst k
      have pay := mass_pay (k := 3) (root_mem hp (j := 3) (by decide) le_rfl hb)
      linarith only [peak, pay, h1, h2, h4, hd]
    · have he : 4 ≤ k := by omega
      have pay := layers_pay (root_mem hp (j := 4) (by decide) he hb) hK
      linarith only [peak, pay, h1, h2, h3, hd]
  · have hm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, by omega⟩
    have pay := layers_pay hm hK
    linarith only [peak, pay, h1, h2, h3, h4]

private lemma total_budget {N : ℕ} (hN : 2 ≤ N) {Y : ℝ} (hY : 2 ≤ Y) (a : Finset ℕ) :
    ∑ b ∈ a, budget N Y b ≤
      (3*Real.log 4)/(5*(N:ℝ)^2)*(Y^3+Y^5) +
      (4/45)*Real.log 4*((N:ℝ)^(1/3:ℝ) +
        (Real.log (N:ℝ)/Real.log 2)*(N:ℝ)^(1/4:ℝ)) +
      (4/45)*(Real.log (N:ℝ))^2/Real.log 2 := by
  let K := ⌊Real.log (N:ℝ) / Real.log 2⌋₊
  have hlog := Real.log_natCast_nonneg N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (K:ℝ) ≤ Real.log (N:ℝ)/Real.log 2 := Nat.floor_le (div_nonneg hlog hlog2.le)
  have first := mul_le_mul_of_nonneg_left
    ((mass_sum a (primesTo Y) 1).trans (primesTo_sum (by linarith))) (scale_nonneg N Y)
  have second := mul_le_mul_of_nonneg_left
    ((mass_sum a (primesTo Y) 2).trans (primesTo_sum (by linarith))) (scale_nonneg N (Y^2))
  have third := (mass_sum a (primesTo ((N:ℝ)^(1/3:ℝ))) 3).trans (primesTo_sum (by positivity))
  have high := (layers_sum a (primesTo ((N:ℝ)^(1/4:ℝ))) K).trans
    (mul_le_mul hK (primesTo_sum (by positivity)) (Chebyshev.theta_nonneg _)
      (div_nonneg hlog hlog2.le))
  have divisors := (layers_sum a N.primeFactors K).trans
    (mul_le_mul hK (factors_sum (by omega : 0 < N))
      (sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (div_nonneg hlog hlog2.le))
  simp only [budget, sum_add_distrib, ← mul_sum]
  have combine := add_le_add (add_le_add (add_le_add (add_le_add first second)
    (mul_le_mul_of_nonneg_left third (by norm_num : (0:ℝ) ≤ 4/45)))
    (mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ) ≤ 4/45)))
    (mul_le_mul_of_nonneg_left divisors (by norm_num : (0:ℝ) ≤ 4/45))
  apply combine.trans
  unfold scale
  apply le_of_eq
  ring

end LiuChenDeletion

open LiuChenDeletion

theorem Conjectures.Goldbach.AlpogeLiuChenDirectSourceDeletionBudget : (by
  classical
  exact
    let W := fun t : ℝ => if t ∈ Set.Icc (0 : ℝ) 1 then (3/5)*t^2*(1-t) else 0
    let keep := fun (N : ℕ) (Y : ℝ) (b : ℕ) =>
      Y < (b.minFac : ℝ) ∧ ¬ b.minFac ∣ N
    ∀ (N : ℕ) (Y : ℝ) (χ : ℕ → ℂ),
      2 ≤ N → 2 ≤ Y → (∀ b ∈ Finset.Ico 1 N, ‖χ b‖ ≤ 1) →
      let base := fun (b : ℕ) =>
        ((ArithmeticFunction.vonMangoldt b * W ((b : ℝ)/(N : ℝ)) : ℝ) : ℂ)*χ b
      let L := Real.log (N : ℝ)
      let P : ℝ := 4/45
      ‖(∑ b ∈ Finset.Ico 1 N, base b) -
         ∑ b ∈ (Finset.Ico 1 N).filter (keep N Y), base b‖ ≤
        (3*Real.log 4)/(5*(N : ℝ)^2)*(Y^3+Y^5) +
          P*Real.log 4*((N : ℝ)^(1/3 : ℝ) + (L/Real.log 2)*(N : ℝ)^(1/4 : ℝ)) +
          P*L^2/Real.log 2)  := by
  classical
  dsimp only
  intro N Y χ hN hY hχ
  let kept := fun b : ℕ => Y < (b.minFac:ℝ) ∧ ¬ b.minFac ∣ N
  let term := fun b : ℕ => ((ArithmeticFunction.vonMangoldt b * weight ((b:ℝ)/N) : ℝ) : ℂ) * χ b
  let a := (Finset.Ico 1 N).filter (fun b => ¬ kept b)
  change ‖(∑ b ∈ Ico 1 N, term b) - ∑ b ∈ (Ico 1 N).filter kept, term b‖ ≤ _
  have splitSum := Finset.sum_filter_add_sum_filter_not (Ico 1 N) kept term
  have rearrange : (∑ b ∈ Ico 1 N, term b) - ∑ b ∈ (Ico 1 N).filter kept, term b =
      ∑ b ∈ a, term b := by
    apply sub_eq_iff_eq_add.mpr
    simpa [a, add_comm] using splitSum.symm
  rw [rearrange]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (g := fun b => budget N Y b) ?_) (total_budget hN hY a)
  intro b hb
  obtain ⟨hbN, hbad⟩ := mem_filter.mp hb
  by_cases hpow : IsPrimePow b
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff b).mp hpow
    have bad : (p:ℝ) ≤ Y ∨ p ∣ N := by
      by_contra! h
      exact hbad (by simpa [kept, hp.pow_minFac hk.ne'] using h)
    have pay := pay_prime_power hN hp hk (mem_Ico.mp hbN).2.le bad
    have hmass := mul_nonneg (Real.log_natCast_nonneg p) (weight_bounds ((((p^k):ℕ):ℝ)/N)).1
    change ‖((ArithmeticFunction.vonMangoldt (p^k) * weight _ : ℝ) : ℂ) * χ (p^k)‖ ≤ _
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hmass]
    exact (mul_le_of_le_one_right hmass (hχ _ hbN)).trans pay
  · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow
    simpa [term, hz] using budget_nonneg N b Y
