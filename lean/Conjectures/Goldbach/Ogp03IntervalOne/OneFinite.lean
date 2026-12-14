import Conjectures.Goldbach.Ogp03IntervalOne.OneExpand
import Conjectures.Goldbach.Anon03Double.One
import Conjectures.Goldbach.Anon03Single.AsIFinite
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsIRepr, AsISmall, AsIBigEq, AsIBilEq, AsIFinite.
Keep the coefficient on the smooth factor throughout the negative shift expansion.
-/

open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp.Bwd
open ASingle.TI (Ix rough smooth scale box rc kern big HitOne roughD Lg repr divwt tailSet
  scale_pos scale_le scale_cop fiber_le rc_sum tau_sum tau_harm expand_count repr_point
  masked_hit divwt_bound Funds cutoff topQ epsD bil endpt repr_reindex repr_count bil_big expand_point)
open ADouble.TI (Weight wt amp wt_le amp_cop amp_coarse amp_fine amp_small)
variable [Weight]
open private ASingle.TI.harmonic_sub from Conjectures.Goldbach.Anon03Single.AsISmall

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
        ‖F (n - h) - G (n - h)‖ := by
  let g : ℕ → ℝ := fun n => ‖F (n - h) - G (n - h)‖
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
lemma repr_error {X h z S W R : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : P ⊆ Ioc R X) (hpr : ∀ p ∈ P, p.Prime)
    (F σ G : ℕ → ℂ) (hF : HitOne P F σ G) :
    ‖combos z S W h X F - combos z S W h X (repr P σ G)‖ ^ 2 ≤
      4 * (X:ℝ)^2 * Lg X ^ 257 / R := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (repr_count (h := h) hX hR P hP)
  refine (combos_norm_sub z S W h X F (repr P σ G)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  have hpt := repr_point hpr hF (n - h)
  simp only [show 1 ≤ n - h ↔ h < n by omega] at hpt
  by_cases he : h < n ∧ ∃ p ∈ P, p ^ 2 ∣ n - h
  · rw [ite_eq_left he] at hpt ⊢
    have hcard : (((box z S W h).filter (fun i => scale i ∣ n)).card : ℝ) ≤
        (n.divisors.card : ℝ) ^ 4 := by
      exact_mod_cast boxes_dvd z S W h (hh.trans he.1.le)
    rw [mul_comm]
    exact mul_le_mul hpt hcard (Nat.cast_nonneg _) (by norm_num)
  · rw [ite_eq_right he] at hpt ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hpt

private lemma small_rc {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R) (v : ℕ) :
    |rc r v| ≤ (R : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ r.divisors, (R : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      split
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        exact (mul_le_of_le_one_left (Nat.cast_nonneg d)
          (by exact_mod_cast abs_moebius_le_one (n := r / d))).trans
          (Nat.cast_le.mpr ((Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hrR))
      · rw [abs_zero]
        exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.card_divisors_le_self r).trans hrR)) (Nat.cast_nonneg _)

lemma bil_small {z S W h X R : ℕ} (hX : 1 ≤ X) (hS : S ≤ X) (hR : R ≤ z)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z) (hpX : P ⊆ Icc 1 X)
    (σ G : ℕ → ℂ) (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖bil X h P σ G (big 0 R (amp z S W h) h)‖ ≤
      (X : ℝ) * Lg X ^ 3 * (R : ℝ) ^ 3 * |roughD z W h| ^ 2 := by
  let B := Lg X ^ 2 * |roughD z W h| ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hbig (p : ℕ) (hp : p ∈ P) (t : ℕ) :
      |big 0 R (amp z S W h) h p t| ≤ B * (R : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 R, B * (R : ℝ) ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        obtain ⟨hr0, hrR⟩ := mem_Ioc.mp hr
        rw [abs_mul]
        exact mul_le_mul (amp_small hX hS (hP p hp).1 (hP p hp).2 hr0 (hrR.trans hR))
          (small_rc hr0 hrR _) (abs_nonneg _) hB
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]; ring
  calc
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) * ((X : ℝ) * (B * (R : ℝ) ^ 3)) := by
      refine norm_sum_le_of_le P fun p hp => ?_
      have hend : (endpt X h p : ℝ) ≤ X / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (hP p hp).1.pos)]
        exact_mod_cast (Nat.div_mul_le_self (X - 1 - h) p).trans (by omega : X - 1 - h ≤ X)
      calc
        _ ≤ ∑ _ ∈ Icc 1 (endpt X h p), B * (R : ℝ) ^ 3 := by
          refine norm_sum_le_of_le _ fun t _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsg : ‖σ p‖ * ‖G t‖ ≤ 1 := by
            simpa using mul_le_mul (hσ p) (hG t) (norm_nonneg _) zero_le_one
          exact (mul_le_of_le_one_left (abs_nonneg _) hsg).trans (hbig p hp t)
        _ = (endpt X h p : ℝ) * (B * (R : ℝ) ^ 3) := by
          simp [Nat.card_Icc]
        _ ≤ X / (p : ℝ) * (B * (R : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hend (by positivity)
        _ = _ := by ring
    _ ≤ Lg X * ((X : ℝ) * (B * (R : ℝ) ^ 3)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (ASingle.TI.harmonic_sub hX hpX) (by positivity)
    _ = _ := by unfold B; ring


/-- The divisors of each scale give the exact expansion of its divisibility
indicator. The factor coprime to the shift need not be prime. -/
lemma sum_box_eq_big {z S W h Q p : ℕ} (hQ : S*S*W*W ≤ Q)
    (hp : p.Coprime h) (t : ℕ) :
    (∑ i ∈ box z S W h, if scale i ∣ p*t+h then wt i else 0) =
      big 0 Q (amp z S W h) h p t := by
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
  · have hn : ¬ scale i ∣ p*t+h :=
      fun hd => hc (((Nat.coprime_mul_left_add_right p h t).mpr hp).coprime_dvd_right hd)
    simp [hn, hc]


/-- Split the complete range of moduli into two consecutive intervals. -/
private lemma bil_partition {R Q : ℕ} (hR : R ≤ Q) (X h : ℕ) (P : Finset ℕ)
    (σ G : ℕ → ℂ) (a : ℕ → ℕ → ℝ) :
    bil X h P σ G (big 0 Q a h) =
      bil X h P σ G (big 0 R a h) + bil X h P σ G (big R Q a h) := by
  unfold bil big
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_Ioc_consecutive _ (Nat.zero_le R) hR, Complex.ofReal_add, mul_add]

/-- The representation by one marked prime produces the full Ramanujan expansion
after reindexing the cofactor and summing the box weights. -/
lemma repr_eq {X h z S W Q R : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h)
    (hQ : S*S*W*W ≤ Q) (hR : R ≤ Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime h) (σ G : ℕ → ℂ) :
    combos z S W h X (repr P σ G) =
      bil X h P σ (divwt P G) (big 0 R (amp z S W h) h) +
      bil X h P σ (divwt P G) (big R Q (amp z S W h) h) := by
  rw [← bil_partition hR]
  calc
    _ = ∑ i ∈ box z S W h, ∑ p ∈ P, ∑ t ∈ Icc 1 (endpt X h p),
        σ p * divwt P G t * ((if scale i ∣ p*t+h then wt i else 0 : ℝ) : ℂ) := by
      unfold combos ASingle.TI.repr
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      let F := fun t => σ p * divwt P G t
      change (wt i : ℂ) * (∑ m ∈ Ioc 0 ((X - 1) / scale i),
        if p ∣ scale i * m - h ∧ 1 ≤ scale i * m - h then F ((scale i * m - h) / p) else 0) = _
      rw [repr_reindex hX hh (scale_pos hi) (hP p hp).1 F, mul_sum]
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
      rw [← sum_box_eq_big hQ (hP p hp).2 t, Complex.ofReal_sum, mul_sum]


private lemma together {v E : ℝ} {w u a b : ℂ} (hu : u = a + b)
    (h₁ : |v - w.re| ^ 2 ≤ 20 * E) (h₂ : ‖w - u‖ ^ 2 ≤ 4 * E)
    (h₃ : ‖a‖ ^ 2 ≤ E) (h₄ : ‖b‖ ^ 2 ≤ 20 * E) :
    |v| ^ 2 ≤ 1000 * E := by
  have hs : |v| ≤ |v - w.re| + ‖w - u‖ + ‖a‖ + ‖b‖ := by
    have h0 : v = (v - w.re) + (w - u).re + a.re + b.re := by
      rw [hu, Complex.sub_re, Complex.add_re]
      ring
    calc
      |v| = |(v - w.re) + (w - u).re + a.re + b.re| := congrArg abs h0
      _ ≤ |v - w.re| + |(w - u).re| + |a.re| + |b.re| := by
        exact (abs_add_le _ _).trans (add_le_add_left
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        gcongr
        all_goals exact Complex.abs_re_le_norm _
  refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
  have hsq (x y : ℝ) : (x + y)^2 ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
  have hE : 0 ≤ E := (sq_nonneg _).trans h₃
  have h12 := hsq |v - w.re| ‖w-u‖
  have h34 := hsq ‖a‖ ‖b‖
  rw [add_assoc (|v - w.re| + ‖w - u‖)]
  refine (hsq _ _).trans ?_
  linarith only [h12, h34, h₁, h₂, h₃, h₄, hE]

private lemma small_scale {x L r D : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hD : |D| ≤ 1 / r ^ 2) :
    (x * L ^ 3 * r ^ 3 * |D| ^ 2) ^ 2 ≤ x ^ 2 * L ^ 257 / r := by
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ (x * L ^ 3 * r ^ 3 * (1 / r ^ 2) ^ 2) ^ 2 := by gcongr
    _ = x ^ 2 * L ^ 6 / (r * r) := by field_simp
    _ ≤ _ := by
      have hrr : r ≤ r * r := le_mul_of_one_le_right hr0.le hr
      gcongr
      norm_num

lemma finite_bound {X h z S W R Q : ℕ} (b : Funds X h z S W R Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime h ∧ R < p ∧ p ≤ z)
    (F σ G : ℕ → ℂ) (hf : HitOne P F σ G) (hcop : ∀ v, F v ≠ 0 → v.Coprime h) :
    |first z S W h X F| ^ 2 ≤ 1000 * ((X:ℝ)^2 * Lg X ^ 257 / R) := by
  have hpos : 1 ≤ Lg X := by
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast b.x))
  have hr : (1:ℝ) ≤ R := by exact_mod_cast b.r
  have hsub : P ⊆ Ioc R Q := fun p hp =>
    mem_Ioc.mpr ⟨(hP p hp).2.2.1, (hP p hp).2.2.2.trans b.zq⟩
  have hsub' : P ⊆ Ioc R X := hsub.trans (Ioc_subset_Ioc_right b.qx)
  have hsub'' : P ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨(hP p hp).1.pos, (mem_Ioc.mp (hsub' hp)).2⟩
  have he := repr_eq (z := z) b.x b.hpos b.qq (b.rz.trans b.zq) P
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) σ G
  have ht := divwt_bound P G hf.2.2.2.1
  refine together (w := combos z S W h X F) he ?_ ?_ ?_ ?_
  · refine (first_expand b.x b.hpos (b.r.trans b.rz) b.s b.w F hf.1 hf.2.1 hcop).trans ?_
    calc
      _ ≤ 10 * ((X:ℝ)/R + (X:ℝ)/R) * X * Lg X ^ 257 := by
        gcongr
        · exact b.small
        · exact b.tail
        · norm_num
      _ = _ := by ring
  · refine (repr_error (z := z) (S := S) (W := W) b.x b.hpos b.r P hsub'
      (fun p hp => (hP p hp).1) F σ G hf).trans ?_
    exact le_of_eq (by ring)
  · have hsm := bil_small (W := W) (h := h) b.x b.sx b.rz P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2.2⟩) hsub'' σ (divwt P G) hf.2.2.1 ht
    exact (pow_le_pow_left₀ (norm_nonneg _) hsm 2).trans
      (small_scale (Nat.cast_nonneg _) hpos hr b.canc)
  · refine (bil_big (h := h) b.x b.r b.qx P hsub σ (divwt P G) hf.2.2.1 ht
      (amp z S W h) (fun _ _ _ _ ha => amp_cop ha)
      (fun p _ r _ => amp_coarse b.x b.sx b.wx p r)
      (fun p _ r hmem => amp_fine b.x (b.qq.trans b.qx) (b.r.trans (mem_Ioc.mp hmem).1.le) p)).trans ?_
    calc
      _ ≤ 10 * Lg X ^ 257 * ((X:ℝ)^2 / R + X * ((X:ℝ) / R)) := by
        have hQ := b.grow
        gcongr
        norm_num
      _ = _ := by ring


end Ogp.Bwd
end
