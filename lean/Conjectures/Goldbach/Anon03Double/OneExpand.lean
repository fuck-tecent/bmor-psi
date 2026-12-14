import Conjectures.Goldbach.Anon03Single.AsIBox
import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Single.AsITau
import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsIExpandCount
import Conjectures.Goldbach.Anon03Single.AsIReprPoint
import Conjectures.Goldbach.Anon03Single.AsIRc

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsIBox,
Anon03Single.AsIAmp,
Anon03Single.AsIReindex,
Anon03Single.AsIExpandPoint,
Anon03Single.AsIExpand,
Anon03Single.AsIReprCount,
Anon03Single.AsIRepr,
Anon03Single.AsIBigEq,
Anon03Single.AsIBilEq.

We allow a bounded weight on the smooth part and use the positive translate.
-/

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Ix)
variable [Weight]

lemma wt_le (i : Ix) : |wt i| ≤ 1 := by
  have hm (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast abs_moebius_le_one (n := d)
  have step {x : ℝ} (hx : |x| ≤ 1) (d : ℕ) : |x * (moebius d : ℝ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm d)).trans hx
  exact step (step (step (Weight.bd i.1)
    i.2.1) i.2.2.1) i.2.2.2

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Ix rough smooth scale box Lg scale_pos scale_le scale_cop fiber_le tau_harm)
variable [Weight]

lemma amp_cop {z S W h p r : ℕ} (ha : amp z S W h p r ≠ 0) :
    p.Coprime r ∧ h.Coprime r := by
  rw [amp, ← sum_filter] at ha
  obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨hb, hp, hr⟩ := mem_filter.mp hi
  exact ⟨hp.of_dvd_right hr, (scale_cop hb).symm.of_dvd_right hr⟩

private lemma amp_major (z S W h p r : ℕ) :
    |amp z S W h p r| ≤
      ∑ i ∈ (box z S W h).filter (fun i => r ∣ scale i), (1 : ℝ) / scale i := by
  rw [amp, ← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ (box z S W h).filter
    (fun i => p.Coprime (scale i) ∧ r ∣ scale i), (1 : ℝ) / scale i) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (wt_le i) (Nat.cast_nonneg _)
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩

lemma amp_coarse {z S W h X : ℕ} (hX : 1 ≤ X) (hS : S ≤ X) (hW : W ≤ X) (p r : ℕ) :
    |amp z S W h p r| ≤ Lg X ^ 4 := by
  let J := Icc 1 X
  have hsub : (box z S W h).filter (fun i => r ∣ scale i) ⊆ J ×ˢ J ×ˢ J ×ˢ J := by
    intro i hi
    have hi' := (mem_filter.mp hi).1
    simp only [ASingle.TI.box, ASingle.TI.smooth, ASingle.TI.rough, mem_product, mem_filter, mem_Icc] at hi'
    simp only [J, mem_product, mem_Icc]
    exact ⟨⟨hi'.1.1.1, hi'.1.1.2.trans hS⟩, ⟨hi'.2.1.1.1, hi'.2.1.1.2.trans hS⟩,
      ⟨hi'.2.2.1.1.1, hi'.2.2.1.1.2.trans hW⟩, hi'.2.2.2.1.1, hi'.2.2.2.1.2.trans hW⟩
  refine (amp_major z S W h p r).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine le_trans (b := (∑ n ∈ J, (1 : ℝ) / n) ^ 4) ?_
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      (ChowlaCore.harmonic_sum_le X hX) 4)
  apply le_of_eq
  simp only [sum_product, scale, Nat.cast_mul, show (4 : ℕ) = 1 + (1 + (1 + 1)) by rfl,
    pow_add, pow_one, sum_mul_sum, mul_assoc]
  simp only [mul_sum, div_mul_div_comm, one_mul]

lemma amp_fine {z S W h X r : ℕ} (hX : 1 ≤ X) (hQ : S*S*W*W ≤ X) (hr : 1 ≤ r) (p : ℕ) :
    |amp z S W h p r| ≤ (r.divisors.card:ℝ)^3 * Lg X ^ 8 / (r:ℝ) := by
  let U := (box z S W h).filter fun i => r ∣ scale i
  have hmap : ∀ i ∈ U, scale i / r ∈ Icc 1 X := by
    intro i hi
    obtain ⟨hb, hd⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (scale_pos hb) hd) hr,
      (Nat.div_le_self _ _).trans ((scale_le hb).trans hQ)⟩
  refine (amp_major z S W h p r).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun i => scale i / r) hmap, mul_comm _ (Lg X ^ 8),
    mul_div_assoc, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm 3 hX) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  let V := U.filter fun i => scale i / r = m
  have hf (i : Ix) (hi : i ∈ V) : scale i = r*m := by
    obtain ⟨hu, hm⟩ := mem_filter.mp hi
    rw [← hm, Nat.mul_div_cancel' (mem_filter.mp hu).2]
  have hcard : V.card ≤ (r.divisors.card * m.divisors.card)^3 := by
    refine le_trans ?_ ((fiber_le z S W h (r*m)).trans
      (Nat.pow_le_pow_left (ChowlaCore.divisors_card_mul_le r m) 3))
    refine card_le_card fun i hi => mem_filter.mpr ⟨?_, hf i hi⟩
    exact (mem_filter.mp (mem_filter.mp hi).1).1
  rw [sum_congr (s₂ := V) (g := fun _ => (1 : ℝ) / (↑(r*m : ℕ) : ℝ)) rfl
    (fun i hi => by rw [hf i hi]), sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_mul_div_comm, ← mul_pow, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (rough smooth scale box)
variable [Weight]

/-- Change from a cofactor to the full integer in a bounded sum. -/
private lemma move_mul {d : ℕ} (hd : 0 < d) (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ Ioc 0 (X / d), f (d*m) m) =
    ∑ n ∈ Icc 1 X, if d ∣ n then f n (n/d) else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun m => d*m) (fun n => n/d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩, dvd_mul_right d m⟩
  · intro n hn
    obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨hn,hu⟩ := mem_Icc.mp hn
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdiv) hd, Nat.div_le_div_right hu⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hd
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    simp only [Nat.mul_div_cancel_left _ hd]

private lemma rotate (T U V : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ n ∈ T, ∑ s ∈ U, ∑ u ∈ V, ∑ v ∈ V, f n s u v) =
      ∑ s ∈ U, ∑ u ∈ V, ∑ v ∈ V, ∑ n ∈ T, f n s u v := by
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

private lemma combo_comm (z S W h X : ℕ) (F : ℕ → ℂ) :
    (combos z S W h X F).re =
      ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h, ∑ e ∈ smooth z S h,
        wt (s,e,d₁,d₂) * ∑ m ∈ Ioc 0 ((X-1) / scale (s,e,d₁,d₂)),
          (F (scale (s,e,d₁,d₂) * m + h)).re := by
  simp only [combos, ASingle.TI.box, sum_product, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d₁ _ => sum_comm

private lemma combo_fiber (z S h X s d₁ d₂ : ℕ) (F : ℕ → ℂ)
    (hd : 0 < s*d₁*d₂) :
    (∑ e ∈ smooth z S h,
        wt (s,e,d₁,d₂) * ∑ m ∈ Ioc 0 ((X-1) / scale (s,e,d₁,d₂)),
          (F (scale (s,e,d₁,d₂) * m + h)).re) =
      ∑ n ∈ Icc 1 (X-1), if s*d₁*d₂ ∣ n then
        (Weight.val s) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ((∑ e ∈ smooth z S h, if e ∣ n / (s*d₁*d₂) then (moebius e : ℝ) else 0) *
            (F (n + h)).re)
      else 0 := by
  trans ∑ e ∈ smooth z S h, ∑ n ∈ Icc 1 (X-1),
    wt (s,e,d₁,d₂) * (if s*d₁*d₂*e ∣ n then (F (n + h)).re else 0)
  · refine sum_congr rfl fun e he => ?_
    have he0 : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
    have hscale : scale (s,e,d₁,d₂) = s*d₁*d₂*e := by simp only [scale]; ring
    simp only [hscale]
    rw [← mul_sum]
    exact congrArg (wt (s,e,d₁,d₂) * ·) (move_mul (Nat.mul_pos hd he0)
      (X-1) (fun n _ => (F (n + h)).re))
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hdn : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hdn, sum_mul, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Nat.dvd_div_iff_mul_dvd hdn]
    simp only [wt]
    split <;> ring
  · rw [ite_eq_right hdn]
    refine sum_eq_zero fun e _ => ?_
    rw [ite_eq_right (fun h' => hdn (dvd_trans (dvd_mul_right _ _) h')), mul_zero]

lemma first_sub_combos (z S W h X : ℕ) (F : ℕ → ℂ) :
    let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    first z S W h X F - (combos z S W h X F).re =
      ∑ n ∈ Icc 1 (X-1), ∑ s ∈ smooth z S h, ∑ d₁ ∈ rough z W h, ∑ d₂ ∈ rough z W h,
        if s*d₁*d₂ ∣ n then
          (Weight.val s) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
            ((if (n / (s*d₁*d₂)).Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ n / (s*d₁*d₂)) ∧
                  W < d₁*d₂*(n / (s*d₁*d₂)) then (F (n + h)).re else 0) -
              (∑ e ∈ smooth z S h,
                if e ∣ n / (s*d₁*d₂) then (moebius e : ℝ) else 0) * (F (n + h)).re)
        else 0 := by
  intro P₁
  rw [combo_comm, rotate]
  unfold first
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun s hs => sum_congr rfl fun d₁ h₁ => sum_congr rfl fun d₂ h₂ => ?_
  have hs0 : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
  have hd₁ : 0 < d₁ := (mem_Icc.mp (mem_filter.mp h₁).1).1
  have hd₂ : 0 < d₂ := (mem_Icc.mp (mem_filter.mp h₂).1).1
  have hd := Nat.mul_pos (Nat.mul_pos hs0 hd₁) hd₂
  rw [combo_fiber z S h X s d₁ d₂ F hd, move_mul hd (X-1)
      (fun n m => if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁*d₂*m then
        (F (n + h)).re else 0), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hdn : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hdn, ite_eq_left hdn, ite_eq_left hdn, mul_sub]
  · rw [ite_eq_right hdn, ite_eq_right hdn, ite_eq_right hdn, mul_zero, sub_zero]

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (smooth tailSet)
open ChowlaCore

private lemma divides_smooth {z n e : ℕ} (hn : 1 ≤ n) :
    e ∣ smoothPart z n ↔ e ∣ n ∧ isSmooth z e := by
  have hs := smoothPart_isSmooth z n
  have hr := roughPart_isRough z n
  have heq := smoothPart_mul_roughPart z n hn
  constructor
  · intro hd
    have hen : e ∣ n := heq ▸ dvd_mul_of_dvd_left hd _
    refine ⟨hen, Nat.pos_of_dvd_of_pos hd hs.1, fun p hp => hs.2 p ?_⟩
    exact Nat.primeFactors_mono hd (Nat.ne_of_gt hs.1) hp
  · rintro ⟨hd, hsm⟩
    rw [← heq] at hd
    exact (coprime_of_isSmooth_isRough hsm hr).dvd_of_dvd_mul_right hd

private lemma sum_smooth {z S h m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : m ∣ n)
    (hc : m.Coprime h) (ht : smoothPart z n < S) :
    (∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0) =
    if ∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬p ∣ m then 1 else 0 := by
  have hs := smoothPart_isSmooth z m
  have hs0 := Nat.ne_of_gt hs.1
  have hdiv : smoothPart z m ∣ m := ((divides_smooth hm).mp (dvd_refl _)).1
  have hset : (smooth z S h).filter (fun e => e ∣ m) = (smoothPart z m).divisors := by
    ext e
    simp only [smooth, mem_filter, mem_Icc, Nat.mem_divisors, hs0, ne_eq, not_false_eq_true,
      and_true, divides_smooth hm]
    constructor
    · exact fun he => ⟨he.2, he.1.2.1⟩
    · rintro ⟨he, hsm⟩
      have hes := (divides_smooth hn).mpr ⟨he.trans hd,hsm⟩
      have hle := Nat.le_of_dvd (smoothPart_isSmooth z n).1 hes
      exact ⟨⟨⟨hsm.1, hle.trans ht.le⟩,hsm,hc.of_dvd_left he⟩,he⟩
  have hiff : smoothPart z m = 1 ↔
      ∀ p ∈ (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬p ∣ m := by
    constructor
    · intro he p hp hpm
      obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
      have hsm : isSmooth z p := by
        refine ⟨hpr.one_le, ?_⟩
        rw [hpr.primeFactors]
        simpa using (mem_Icc.mp hi).2
      have hpdiv := (divides_smooth hm).mpr ⟨hpm,hsm⟩
      exact hpr.not_dvd_one (he ▸ hpdiv)
    · intro hno
      by_contra he
      obtain ⟨p,hpr,hp⟩ := Nat.exists_prime_and_dvd he
      have hpz := hs.2 p (Nat.mem_primeFactors.mpr ⟨hpr,hp,hs0⟩)
      exact hno p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le,hpz⟩,hpr,
        hc.of_dvd_left (hp.trans hdiv)⟩) (hp.trans hdiv)
  rw [← sum_filter, hset]
  have hsum := congrArg (fun f : ArithmeticFunction ℝ => f (smoothPart z m))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply, hiff] using hsum

private lemma sum_smooth_abs {m n : ℕ} (hn : 1 ≤ n) (hd : m ∣ n) (z S h : ℕ) :
    |∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0| ≤
      (n.divisors.card : ℝ) := by
  have hsub : (smooth z S h).filter (fun e => e ∣ m) ⊆ n.divisors :=
    fun _ he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2.trans hd, Nat.ne_of_gt hn⟩
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ (smooth z S h).filter (fun e => e ∣ m), (1 : ℝ) :=
      sum_le_sum fun e _ => by exact_mod_cast abs_moebius_le_one (n := e)
    _ ≤ (n.divisors.card : ℝ) := by simpa using Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)

lemma expand_point {z S W h X s d₁ d₂ m : ℕ}
    (hs : s ∈ smooth z S h) (hm : 1 ≤ m) (hx : s*d₁*d₂*m ≤ X)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (F : ℕ → ℂ) (hF0 : F 0 = 0) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hFC : ∀ v, F v ≠ 0 → v.Coprime h) :
    let n := s*d₁*d₂*m
    let P₁ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    |(if m.Coprime h ∧ (∀ p ∈ P₁, ¬p ∣ m) ∧ W < d₁*d₂*m then (F (n + h)).re else 0) -
      (∑ e ∈ smooth z S h, if e ∣ m then (moebius e : ℝ) else 0) * (F (n + h)).re| ≤
      if n ≤ S*W ∨ n ∈ tailSet z S X then 2 * (n.divisors.card : ℝ) else 0 := by
  intro n P₁
  obtain ⟨hs1,hsS⟩ := mem_Icc.mp (mem_filter.mp hs).1
  have hn : 1 ≤ n := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs1 hd₁) hd₂) hm
  have hd : m ∣ n := dvd_mul_left _ _
  by_cases he : n ≤ S*W ∨ n ∈ tailSet z S X
  · rw [ite_eq_left he]
    have hb := (Complex.abs_re_le_norm _).trans (hF (n + h))
    have ht : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hn⟩⟩ :
        0 < n.divisors.card)
    refine (abs_sub _ _).trans ?_
    rw [two_mul, abs_mul]
    apply add_le_add
    · split
      · exact hb.trans ht
      · simp
    · exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (sum_smooth_abs hn hd z S h)
  rw [ite_eq_right he]
  by_cases hne : F (n + h) = 0
  · simp [hne]
  have hc : m.Coprime h := (Nat.coprime_add_self_left.mp (hFC _ hne)).of_dvd_left hd
  have ht : smoothPart z n < S := by
    by_contra! hl
    exact he (.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hx⟩,hl⟩))
  have hw : W < d₁*d₂*m := by
    by_contra! hl
    apply he
    left
    exact (show n = s*(d₁*d₂*m) by unfold n; ring).trans_le (Nat.mul_le_mul hsS hl)
  rw [sum_smooth hm hn hd hc ht]
  dsimp only [P₁]
  split_ifs with h₁ h₂ h₃
  · simp
  · exact (h₂ h₁.2.1).elim
  · exact (h₁ ⟨hc,h₃,hw⟩).elim
  · simp

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Lg tailSet expand_count)
variable [Weight]

private lemma abs_total {I : Type} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private lemma abs_first_weight (s d₁ d₂ : ℕ) :
    |(Weight.val s) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ)| ≤ 1 := by
  have hb (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast abs_moebius_le_one (n := d)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hb d₂)).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb d₁)).trans
    (Weight.bd s)

lemma first_expand {X h z S W : ℕ} (hX : 1 ≤ X) (_hh : 1 ≤ h) (_hz : 1 ≤ z)
    (_hS : 1 ≤ S) (_hW : 1 ≤ W) (F : ℕ → ℂ) (hF0 : F 0 = 0) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hFC : ∀ v, F v ≠ 0 → v.Coprime h) :
    |first z S W h X F - (combos z S W h X F).re| ^ 2 ≤
      10 * (((S*W : ℕ):ℝ) + ((tailSet z S X).card:ℝ)) * (X:ℝ) * Lg X ^ 256 := by
  -- Membership already supplies the positivity of the tuple factors.
  rw [first_sub_combos]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans
    (expand_count (z := z) (S := S) (W := W) (h := h) hX)
  refine abs_total fun n hn => abs_total fun s hs =>
    abs_total fun d₁ hd₁ => abs_total fun d₂ hd₂ => ?_
  by_cases hd : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_first_weight s d₁ d₂)).trans ?_
    let m := n / (s*d₁*d₂)
    have he : s*d₁*d₂*m = n := Nat.mul_div_cancel' hd
    obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (he.symm ▸ hn₁ : 0 < s*d₁*d₂*m)
    have hprod : s*d₁*d₂*m ≤ X := he.le.trans (hnX.trans (Nat.sub_le _ _))
    have hp := expand_point (W := W) hs hm hprod (mem_Icc.mp (mem_filter.mp hd₁).1).1
      (mem_Icc.mp (mem_filter.mp hd₂).1).1 F hF0 hF hFC
    dsimp only at hp
    rw [he] at hp
    exact hp
  · rw [ite_eq_right hd, ite_eq_right hd, abs_zero]

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (Lg tau_sum)

/-- A positive multiple of a square has a positive quotient. This avoids
an endpoint error when the square exceeds the length of the interval. -/
private lemma repr_square_card {X h R : ℕ} (hX : 1 ≤ X) (hh : h ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) :
    (((Icc 1 X).filter (fun n => 1 ≤ n + h ∧ ∃ p ∈ P, p ^ 2 ∣ n + h)).card : ℝ) ≤
      (2*(X : ℝ)) / R * Lg X := by
  let S (p : ℕ) := (Icc 1 (2*X / p ^ 2)).image fun j => p ^ 2 * j - h
  have hsub : (Icc 1 X).filter (fun n => 1 ≤ n + h ∧ ∃ p ∈ P, p ^ 2 ∣ n + h) ⊆ P.biUnion S := by
    intro n hn
    obtain ⟨hnX, hn, p, hp, hd⟩ := mem_filter.mp hn
    have hn1 : 0 < n + h := hn
    have hp2 := Nat.pos_of_dvd_of_pos hd hn1
    refine mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨(n + h) / p ^ 2,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hp2,
        Nat.div_le_div_right (by have := (mem_Icc.mp hnX).2; omega)⟩, ?_⟩⟩
    rw [Nat.mul_div_cancel' hd, Nat.add_sub_cancel]
  have hS (p : ℕ) (hp : p ∈ P) : ((S p).card : ℝ) ≤ (2*(X : ℝ)) / R * (1 / p) := by
    have hpR := (mem_Ioc.mp (hP hp)).1
    have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
    have hp' : (R : ℝ) ≤ p := Nat.cast_le.mpr hpR.le
    have hp0 := hr.trans_le hp'
    calc
      _ ≤ ((2*X / p ^ 2 : ℕ) : ℝ) := by
        exact Nat.cast_le.mpr (card_image_le.trans (by simp [Nat.card_Icc]))
      _ ≤ (2*(X : ℝ)) / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2*X) (p ^ 2)
      _ ≤ (2*(X : ℝ)) / R * (1 / p) := by
        rw [div_mul_div_comm, mul_one, sq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hp' hp0.le)
  have hpx : P ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨hR.trans (mem_Ioc.mp (hP hp)).1.le, (mem_Ioc.mp (hP hp)).2⟩
  calc
    _ ≤ ((∑ p ∈ P, (S p).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ P, ((S p).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ p ∈ P, (2*(X : ℝ)) / R * (1 / p) := sum_le_sum hS
    _ ≤ (2*(X : ℝ)) / R * Lg X := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hpx (fun _ _ _ => by positivity)).trans
          (ChowlaCore.harmonic_sum_le X hX)) (by positivity)

/-- The square-exception contribution with the fourth divisor-power weight. -/
lemma repr_count {X h R : ℕ} (hX : 1 ≤ X) (hh : h ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) :
    (∑ n ∈ (Icc 1 X).filter (fun n => 1 ≤ n + h ∧ ∃ p ∈ P, p ^ 2 ∣ n + h),
      2 * (n.divisors.card : ℝ) ^ 4) ^ 2 ≤
      8 * (X : ℝ) ^ 2 * Lg X ^ 257 / R := by
  let E := (Icc 1 X).filter (fun n => 1 ≤ n + h ∧ ∃ p ∈ P, p ^ 2 ∣ n + h)
  have hc : (E.card : ℝ) ≤ (2*(X : ℝ)) / R * Lg X := repr_square_card hX hh hR P hP
  have hm : (∑ n ∈ E, ((n.divisors.card : ℝ) ^ 4) ^ 2) ≤ (X : ℝ) * Lg X ^ 256 := by
    simp_rw [← pow_mul]
    exact (sum_le_sum_of_subset_of_nonneg (show E ⊆ Icc 1 X from filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (tau_sum 8 hX)
  rw [← mul_sum, mul_pow]
  calc
    _ ≤ 2 ^ 2 * ((E.card : ℝ) * ∑ n ∈ E, ((n.divisors.card : ℝ) ^ 4) ^ 2) :=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by norm_num)
    _ ≤ 2 ^ 2 * (((2*(X : ℝ)) / R * Lg X) * ((X : ℝ) * Lg X ^ 256)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hc hm (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hc))
        (by norm_num)
    _ = _ := by ring

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (scale box HitOne Lg repr scale_pos repr_point)
variable [Weight]

/-- For a positive output index all four coordinates of a contributing box
tuple divide that index. -/
private lemma boxes_dvd (z S W h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((box z S W h).filter (fun i => scale i ∣ n)).card ≤ n.divisors.card ^ 4 := by
  let D := n.divisors
  have hcard : (D ×ˢ D ×ˢ D ×ˢ D).card = n.divisors.card ^ 4 := by
    simp only [card_product, D]
    ring
  rw [← hcard]
  apply card_le_card
  intro i hi
  have hd := (mem_filter.mp hi).2
  have mem {d : ℕ} (h : d ∣ scale i) : d ∈ D :=
    Nat.mem_divisors.mpr ⟨dvd_trans h hd, Nat.ne_of_gt hn⟩
  simp only [mem_product]
  exact ⟨mem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
    mem (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
    mem (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), mem (dvd_mul_left _ _)⟩

/-- Put the multiples of a fixed scale into one common interval. -/
private lemma sum_multiples {d : ℕ} (hd : 1 ≤ d) (X : ℕ) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) :
    (∑ m ∈ Ioc 0 ((X - 1) / d), g (d * m)) ≤
      ∑ n ∈ Icc 1 X, if d ∣ n then g n else 0 := by
  let T := Ioc 0 ((X - 1) / d)
  have hinj : Set.InjOn (fun m => d * m) (T : Set ℕ) := by
    intro m _ n _ he
    exact Nat.mul_left_cancel hd he
  have hsub : T.image (fun m => d * m) ⊆ (Icc 1 X).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm' := mem_Ioc.mp hm
    have hle : d * m ≤ X - 1 := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hm'.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hm'.1, hle.trans (Nat.sub_le X 1)⟩,
      dvd_mul_right _ _⟩
  rw [← sum_filter, ← sum_image (f := g) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)

private lemma combos_norm_sub (z S W h X : ℕ) (F G : ℕ → ℂ) :
    ‖combos z S W h X F - combos z S W h X G‖ ≤
      ∑ n ∈ Icc 1 X, (((box z S W h).filter (fun i => scale i ∣ n)).card : ℝ) *
        ‖F (n + h) - G (n + h)‖ := by
  let g : ℕ → ℝ := fun n => ‖F (n + h) - G (n + h)‖
  unfold combos
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ box z S W h, ∑ n ∈ Icc 1 X, if scale i ∣ n then g n else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (wt_le i)).trans ?_
      exact (norm_sum_le _ _).trans (sum_multiples (scale_pos hi) X g fun _ => norm_nonneg _)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The exceptional positive differences contribute only via the square
divisors from P. The divisor multiplicity is taken before squaring. -/
lemma repr_error {X h z S W R : ℕ} (hX : 1 ≤ X) (hh : h ≤ X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) (hpr : ∀ p ∈ P, p.Prime)
    (F σ G : ℕ → ℂ) (hF : HitOne P F σ G) :
    ‖combos z S W h X F - combos z S W h X (repr P σ G)‖ ^ 2 ≤
      8 * (X:ℝ)^2 * Lg X ^ 257 / R := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (repr_count (h := h) hX hh hR P hP)
  refine (combos_norm_sub z S W h X F (repr P σ G)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun n hn => ?_
  have hpt := repr_point hpr hF (n + h)
  by_cases he : 1 ≤ n + h ∧ ∃ p ∈ P, p ^ 2 ∣ n + h
  · rw [ite_eq_left he] at hpt ⊢
    have hcard : (((box z S W h).filter (fun i => scale i ∣ n)).card : ℝ) ≤
        (n.divisors.card : ℝ) ^ 4 := by
      exact_mod_cast boxes_dvd z S W h (mem_Icc.mp hn).1
    rw [mul_comm]
    exact mul_le_mul hpt hcard (Nat.cast_nonneg _) (by norm_num)
  · rw [ite_eq_right he] at hpt ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hpt

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (scale box big scale_pos scale_le rc_sum)
variable [Weight]

/-- The divisors of each scale give the exact expansion of its divisibility
indicator. The factor coprime to the shift need not be prime. -/
lemma sum_box_eq_big {z S W h Q p y : ℕ} (hQ : S*S*W*W ≤ Q)
    (hp : p.Coprime y) (t : ℕ) :
    (∑ i ∈ box z S W h, if scale i ∣ p*t+y then wt i else 0) =
      big 0 Q (amp z S W h) y p t := by
  unfold big amp
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hm : 0 < scale i := scale_pos hi
  by_cases hc : p.Coprime (scale i)
  · have he : (Ioc 0 Q).filter (fun r => p.Coprime (scale i) ∧ r ∣ scale i) =
        (scale i).divisors := by
      ext r
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun a => ⟨a.2.2, hm.ne'⟩, fun a =>
        ⟨⟨Nat.pos_of_dvd_of_pos a.1 hm, (Nat.le_of_dvd hm a.1).trans
          ((scale_le hi).trans hQ)⟩, hc, a.1⟩⟩
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, he, ← mul_sum, rc_sum hm]
    split
    · exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')).symm
    · exact (mul_zero _).symm
  · have hn : ¬ scale i ∣ p*t+y :=
      fun hd => hc (((Nat.coprime_mul_left_add_right p y t).mpr hp).coprime_dvd_right hd)
    simp [hn, hc]

end ADouble.TI
end
end

section
open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ADouble.TI
open ASingle.TI (scale box big repr divwt scale_pos scale_le)
variable [Weight]

/-- Split the complete range of moduli into two consecutive intervals. -/
private lemma bil_partition {R Q : ℕ} (hR : R ≤ Q) (X h y : ℕ) (P : Finset ℕ)
    (σ G : ℕ → ℂ) (a : ℕ → ℕ → ℝ) :
    bil X h P σ G (big 0 Q a y) =
      bil X h P σ G (big 0 R a y) + bil X h P σ G (big R Q a y) := by
  unfold bil big
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_Ioc_consecutive _ (Nat.zero_le R) hR, Complex.ofReal_add, mul_add]

/-- The representation by one marked prime produces the full Ramanujan expansion
after reindexing the cofactor and summing the box weights. -/
lemma repr_eq {X h z S W Q R : ℕ} (hX : 1 ≤ X)
    (hQ : S*S*W*W ≤ Q) (hR : R ≤ Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime h) (hpr : ∀ p ∈ P, h < p) (hPQ : ∀ p ∈ P, p ≤ Q) (σ G : ℕ → ℂ) :
    combos z S W h X (repr P σ G) =
      bil X h P σ (divwt P G) (big 0 R (amp z S W h) (offset Q h)) +
      bil X h P σ (divwt P G) (big R Q (amp z S W h) (offset Q h)) := by
  rw [← bil_partition hR]
  calc
    _ = ∑ i ∈ box z S W h, ∑ p ∈ P, ∑ t ∈ Icc 1 (endpt X h p),
        σ p * divwt P G t * ((if scale i ∣ p*t+offset Q h then wt i else 0 : ℝ) : ℂ) := by
      unfold combos ASingle.TI.repr
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      let F := fun t => σ p * divwt P G t
      change (wt i : ℂ) * (∑ m ∈ Ioc 0 ((X - 1) / scale i),
        if p ∣ scale i * m + h ∧ 1 ≤ scale i * m + h then F ((scale i * m + h) / p) else 0) = _
      rw [repr_reindex hX (scale_pos hi) (hP p hp).1 (hpr p hp)
        (offset_dvd h (scale_pos hi) ((scale_le hi).trans hQ)) F, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · exact mul_comm _ _
      · rw [Complex.ofReal_zero, mul_zero, mul_zero]
    _ = _ := by
      unfold bil
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_box_eq_big hQ (offset_coprime (hP p hp).1.pos (hPQ p hp) (hP p hp).2.symm).symm t, Complex.ofReal_sum, mul_sum]

end ADouble.TI
end
end
