import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough1
import Mathlib

section

open Filter ArithmeticFunction Finset
open scoped Classical Topology ArithmeticFunction Moebius
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

namespace B33CopiedB22Aux
def logScale (n : ℕ) : ℝ := 1+Real.log n
theorem one_le_logScale (n : ℕ) : 1 ≤ logScale n := by
  dsimp [logScale]; linarith [Real.log_natCast_nonneg n]
theorem rescale_multiples (X d : ℕ) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ b ∈ (Ioc 0 X).filter (fun b => d ∣ b), F b) =
      ∑ y ∈ Ioc 0 (X/d), F (d*y) := B33AffineSquare.sum_multiples_rescale X d hd F
end B33CopiedB22Aux
open B33CopiedB22Aux

namespace B33CopiedB22AffineSieve
theorem two_residue_euler_upper (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (1 - 2 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ S, 2 / (p : ℝ))) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p _ => Real.one_sub_le_exp_neg (2 / (p : ℝ)))
  have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
  have hp₀ : (0 : ℝ) < p := by linarith
  exact sub_nonneg.mpr ((div_le_one hp₀).2 h₂)

end B33CopiedB22AffineSieve

namespace B33CopiedB22RoughMoment

noncomputable section

def supportWeight (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, w p

theorem weighted_union (w : ℕ → ℝ) (s t : Finset ℕ)
    (hnz : ∀ p ∈ s ∩ t, w p ≠ 0) :
    supportWeight w (s ∪ t) =
      supportWeight w s * supportWeight w t *
        ∑ u ∈ (s ∩ t).powerset, supportWeight (fun p => (w p)⁻¹ - 1) u := by
  rw [supportWeight, supportWeight, supportWeight]
  simp only [supportWeight]
  rw [← prod_one_add, ← prod_union_inter]
  have h :
      (∏ p ∈ s ∩ t, w p) * (∏ p ∈ s ∩ t, (1 + ((w p)⁻¹ - 1))) = 1 := by
    rw [← prod_mul_distrib]
    calc
      _ = ∏ p ∈ s ∩ t, (1 : ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        rw [show (1 : ℝ) + ((w p)⁻¹ - 1) = (w p)⁻¹ by ring, mul_inv_cancel₀ (hnz p hp)]
      _ = 1 := prod_const_one
  rw [mul_assoc, h, mul_one]

theorem weighted_correlation {s r : Finset ℕ} {P : ℕ → Finset ℕ} (x w : ℕ → ℝ)
    (hP : ∀ a ∈ s, P a ⊆ r) (hnz : ∀ p ∈ r, w p ≠ 0) :
    (∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (P a ∪ P b)) =
      ∑ u ∈ r.powerset, supportWeight (fun p => (w p)⁻¹ - 1) u *
        (∑ a ∈ s, if u ⊆ P a then x a * supportWeight w (P a) else 0) ^ 2 := by
  classical
  let c (a : ℕ) := x a * supportWeight w (P a)
  let k (u : Finset ℕ) := supportWeight (fun p => (w p)⁻¹ - 1) u
  let f (a : ℕ) (u : Finset ℕ) := if u ⊆ P a then c a else 0
  have hpoint (a b : ℕ) (ha : a ∈ s) :
      x a * x b * supportWeight w (P a ∪ P b) =
        ∑ u ∈ r.powerset, k u * f a u * f b u := by
    rw [weighted_union w _ _ (fun p hp => hnz p (hP a ha (mem_inter.mp hp).1))]
    have hf : (r.powerset.filter fun u => u ⊆ P a ∧ u ⊆ P b) =
        (P a ∩ P b).powerset := by
      ext u
      simp only [mem_filter, mem_powerset, subset_inter_iff]
      exact ⟨And.right, fun h => ⟨h.1.trans (hP a ha), h⟩⟩
    calc
      _ = c a * c b * ∑ u ∈ (P a ∩ P b).powerset, k u := by
        dsimp [c, k]
        ring
      _ = c a * c b *
          ∑ u ∈ r.powerset, if u ⊆ P a ∧ u ⊆ P b then k u else 0 := by
        rw [← sum_filter, hf]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        by_cases h₁ : u ⊆ P a <;> by_cases h₂ : u ⊆ P b <;>
          simp [f, h₁, h₂, mul_comm, mul_left_comm, mul_assoc]
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, ∑ u ∈ r.powerset, k u * f a u * f b u := by
      exact sum_congr rfl fun a ha => sum_congr rfl fun b _ => hpoint a b ha
    _ = ∑ a ∈ s, ∑ u ∈ r.powerset, ∑ b ∈ s, k u * f a u * f b u :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u ∈ r.powerset, ∑ a ∈ s, ∑ b ∈ s, k u * f a u * f b u := sum_comm
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      change _ = k u * (∑ a ∈ s, f a u) ^ 2
      simp only [pow_two, sum_mul, mul_sum, mul_assoc]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (f a u) (f b u)]

theorem primeFactors_lcm_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  classical
  have hl : Nat.lcm a b ≠ 0 := (Nat.lcm_pos ha hb).ne'
  ext p
  rw [mem_union, Nat.mem_primeFactors_of_ne_zero hl,
    Nat.mem_primeFactors_of_ne_zero ha.ne', Nat.mem_primeFactors_of_ne_zero hb.ne']
  constructor
  · rintro ⟨hp, hd⟩
    exact (hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b))).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left ..)⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right ..)⟩

theorem lcm_quadratic (s r : Finset ℕ) (x w : ℕ → ℝ)
    (hs : ∀ a ∈ s, 0 < a) (hr : ∀ a ∈ s, a.primeFactors ⊆ r) (hnz : ∀ p ∈ r, w p ≠ 0) :
    (∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (Nat.lcm a b).primeFactors) =
      ∑ u ∈ r.powerset, supportWeight (fun p => (w p)⁻¹ - 1) u *
        (∑ a ∈ s, if u ⊆ a.primeFactors then x a * supportWeight w a.primeFactors else 0) ^ 2 := by
  calc
    _ = ∑ a ∈ s, ∑ b ∈ s, x a * x b * supportWeight w (a.primeFactors ∪ b.primeFactors) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      rw [primeFactors_lcm_of_pos (hs a ha) (hs b hb)]
    _ = _ := weighted_correlation x w hr hnz

theorem abs_sum_sq_le_weighted {ι : Type*} (s : Finset ι) (F w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, |F i|) ^ 2 ≤ (∑ i ∈ s, w i * (F i) ^ 2) * ∑ i ∈ s, (w i)⁻¹ := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact mul_nonneg (hw i hi).le (sq_nonneg _)
  · intro i hi
    exact inv_nonneg.mpr (hw i hi).le
  · intro i hi
    rw [sq_abs, mul_comm (w i) ((F i) ^ 2), mul_assoc, mul_inv_cancel₀ (hw i hi).ne', mul_one]

theorem abs_moment_of_tilt_bounds {ι : Type*} (s : Finset ι) (F : ι → ℝ) (j : ι → ℕ)
    {u X W R C₂ C₁ : ℝ} (hu : 0 < u) (hX : 0 ≤ X) (hW : 0 < W)
    (hR : 0 < R) (hC₂ : 0 ≤ C₂)
    (h₂ : ∑ i ∈ s, u ^ j i * (F i) ^ 2 ≤ C₂ * (X / W) * R ^ (2 * u - 2))
    (h₁ : ∑ i ∈ s, u⁻¹ ^ j i ≤ C₁ * (X / W) * R ^ (u⁻¹ - 1)) :
    (∑ i ∈ s, |F i|) ^ 2 ≤ (C₂ * C₁) * (X / W) ^ 2 * R ^ (2 * u + u⁻¹ - 3) := by
  have hc := abs_sum_sq_le_weighted s F (fun i => u ^ j i)
    (fun i _ => pow_pos hu _)
  calc
    _ ≤ (∑ i ∈ s, u ^ j i * (F i) ^ 2) * (∑ i ∈ s, u⁻¹ ^ j i) := by
      simpa only [inv_pow] using hc
    _ ≤ (C₂ * (X / W) * R ^ (2 * u - 2)) * (C₁ * (X / W) * R ^ (u⁻¹ - 1)) := by
      refine mul_le_mul h₂ h₁ ?_ (by positivity)
      exact sum_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr hu.le) (j i)
    _ = (C₂ * C₁) * (X / W) ^ 2 * (R ^ (2 * u - 2) * R ^ (u⁻¹ - 1)) := by ring
    _ = _ := by rw [← Real.rpow_add hR, show (2 * u - 2) + (u⁻¹ - 1) = 2 * u + u⁻¹ - 3 by ring]

theorem optimal_tilt_margin :
    (7 / 100 : ℝ) < (3 - 2 * Real.sqrt 2) / 2 := by
  have ht : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : Real.sqrt (2 : ℝ) < 143 / 100 := by
    by_contra! h
    have hm := mul_le_mul h h (by norm_num) ht
    nlinarith only [hm, hsq]
  linarith only [hb]

private theorem sum_powerset_insert_split {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : ι} (hp : p ∉ s) (f : Finset ι → ℝ) :
    (∑ t ∈ (insert p s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert p t) := by
  have hdis : Disjoint s.powerset (s.powerset.image (insert p)) := by
    refine Finset.disjoint_left.mpr fun t ht hIm => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hIm
    exact hp (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image]
  intro x hx y hy he
  have hx' := Finset.notMem_of_mem_powerset_of_notMem hx hp
  have hy' := Finset.notMem_of_mem_powerset_of_notMem hy hp
  simpa only [Finset.erase_insert hx', Finset.erase_insert hy'] using
    congrArg (fun t : Finset ι => t.erase p) he

def weightedTrunc {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then (-1 : ℝ) ^ t.card * (∏ i ∈ t, w i) else 0

def weightedLayer {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card = k then ∏ i ∈ t, w i else 0

private theorem weightedTrunc_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedTrunc w s 0 = 1 := by
  unfold weightedTrunc
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedLayer_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedLayer w s 0 = 1 := by
  unfold weightedLayer
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedTrunc_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedTrunc w (insert p s) (k + 1) = weightedTrunc w s (k + 1) - w p * weightedTrunc w s k := by
  unfold weightedTrunc
  rw [sum_powerset_insert_split hp, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ_le_succ_iff, Finset.prod_insert hpt, pow_succ]
  by_cases hk : t.card ≤ k
  · simp [hk]
    ring
  · simp [hk]

private theorem weightedLayer_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedLayer w (insert p s) (k + 1) = weightedLayer w s (k + 1) + w p * weightedLayer w s k := by
  unfold weightedLayer
  rw [sum_powerset_insert_split hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ.injEq, Finset.prod_insert hpt]
  by_cases hk : t.card = k <;> simp [hk]

def weightedRemainder {ι : Type*} (w : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * ((∏ i ∈ s, (1 - w i)) - weightedTrunc w s k)

theorem weightedRemainder_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    0 ≤ weightedRemainder w s k ∧ weightedRemainder w s k ≤ weightedLayer w s (k + 1) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [weightedRemainder, weightedTrunc, weightedLayer]
  | insert p s hp ih =>
    have hwp := hw p (Finset.mem_insert_self _ _)
    have hws := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hbase := ih hws k
    cases k with
    | zero =>
      have hP₀ : 0 ≤ ∏ i ∈ s, (1 - w i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hws i hi).2
      have hP₁ : (∏ i ∈ s, (1 - w i)) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hws i hi).2)
          (fun i hi => sub_le_self _ (hws i hi).1)
      have hf :
          weightedRemainder w (insert p s) 0 =
            weightedRemainder w s 0 + w p * (∏ i ∈ s, (1 - w i)) := by
        simp only [weightedRemainder, weightedTrunc_zero, Finset.prod_insert hp, zero_add, pow_one]
        ring
      rw [hf, weightedLayer_insert_succ w hp 0, weightedLayer_zero, mul_one]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hP₀),
        (add_le_add) hbase.2 (mul_le_of_le_one_right hwp.1 hP₁)⟩
    | succ k =>
      have hprev := ih hws k
      have hf : weightedRemainder w (insert p s) (k + 1) =
          weightedRemainder w s (k + 1) + w p * weightedRemainder w s k := by
        simp only [weightedRemainder, weightedTrunc_insert_succ w hp, Finset.prod_insert hp, pow_succ]
        ring
      change 0 ≤ weightedRemainder w (insert p s) (k + 1) ∧
        weightedRemainder w (insert p s) (k + 1) ≤ weightedLayer w (insert p s) ((k + 1) + 1)
      rw [hf, weightedLayer_insert_succ w hp (k + 1)]
      exact ⟨add_nonneg hbase.1 (mul_nonneg hwp.1 hprev.1),
        (add_le_add) hbase.2 (mul_le_mul_of_nonneg_left hprev.2 hwp.1)⟩

theorem weighted_bonferroni {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| ≤
      ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
  obtain ⟨h₀, h⟩ := weightedRemainder_bounds s w hw k
  have he : |weightedRemainder w s k| = |(∏ i ∈ s, (1 - w i)) - weightedTrunc w s k| := by
    simp only [weightedRemainder, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hf : weightedLayer w s (k + 1) = ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, w i := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← he, abs_of_nonneg h₀, ← hf]
  exact h

def restrictedWeight (w : ℕ → ℝ) (m p : ℕ) : ℝ := if p ∣ m then w p else 0

private theorem prod_restrictedWeight (w : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0)
    {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, restrictedWeight w m p) =
      if (∏ p ∈ t, p) ∣ m then ∏ p ∈ t, w p else 0 := by
  let d := ∏ p ∈ t, p
  have hdf : d.primeFactors = t := Nat.primeFactors_prod ht
  have hiff : d ∣ m ↔ ∀ p ∈ t, p ∣ m := by
    have h := Nat.prod_primeFactors_dvd_iff (n := d) hm
    rw [hdf] at h
    exact h.trans ⟨fun h p hp => (Nat.mem_primeFactors.mp (h hp)).2.1,
      fun h p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩⟩
  change _ = if d ∣ m then _ else _
  by_cases hd : d ∣ m
  · rw [ite_eq_left hd]
    exact Finset.prod_congr rfl fun p hp => by simp [restrictedWeight, hiff.mp hd p hp]
  · rw [ite_eq_right hd]
    have hn : ¬∀ p ∈ t, p ∣ m := fun h => hd (hiff.mpr h)
    push Not at hn
    obtain ⟨p, hp, hpd⟩ := hn
    exact Finset.prod_eq_zero hp (by simp [restrictedWeight, hpd])

private theorem sum_prod_restrictedWeight (w : ℕ → ℝ) (X : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∑ m ∈ Ioc 0 X, ∏ p ∈ t, restrictedWeight w m p) =
      (X / (∏ p ∈ t, p) : ℕ) * (∏ p ∈ t, w p) := by
  calc
    _ = ∑ m ∈ Ioc 0 X, if (∏ p ∈ t, p) ∣ m then ∏ p ∈ t, w p else 0 :=
      sum_congr rfl fun m hm => prod_restrictedWeight w (mem_Ioc.mp hm).1.ne' ht
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

theorem real_div_rounding (X d : ℕ) (hd : 0 < d) :
    (X / d : ℕ) ≤ (X : ℝ) / d ∧ |((X / d : ℕ) : ℝ) - (X : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod : ((X % d : ℕ) : ℝ) + (d : ℝ) * (X / d : ℕ) = X := by
    exact_mod_cast Nat.mod_add_div X d
  have hlt : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd
  have hlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    apply (le_div_iff₀ hd').2
    nlinarith only [hmod, Nat.cast_nonneg (α := ℝ) (X % d)]
  refine ⟨hlo, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hd').2
  nlinarith only [hmod, hlt]

theorem bonferroni_from_intersections {ι σ : Type*} (S : Finset ι) (A : Finset σ)
    (b : σ → ι → ℝ) (v : ι → ℝ) (X : ℝ) (hX : 0 ≤ X) (k : ℕ)
    (hb : ∀ y ∈ A, ∀ p ∈ S, 0 ≤ b y p ∧ b y p ≤ 1)
    (hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ 1) (E F : Finset ι → ℝ)
    (h₀ : ∀ t ∈ S.powerset.filter (fun t => t.card ≤ k),
      |(∑ y ∈ A, ∏ p ∈ t, b y p) - X * ∏ p ∈ t, v p| ≤ E t)
    (h₁ : ∀ t ∈ S.powersetCard (k + 1),
      (∑ y ∈ A, ∏ p ∈ t, b y p) ≤ X * (∏ p ∈ t, v p) + F t) :
    |(∑ y ∈ A, ∏ p ∈ S, (1 - b y p)) - X * ∏ p ∈ S, (1 - v p)| ≤
      2 * X * (∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, v p) +
        (∑ t ∈ S.powerset.filter (fun t => t.card ≤ k), E t) +
        ∑ t ∈ S.powersetCard (k + 1), F t := by
  let T := S.powerset.filter (fun t => t.card ≤ k)
  let U := S.powersetCard (k + 1)
  let D := ∑ t ∈ U, ∏ p ∈ t, v p
  let W (y : σ) := ∏ p ∈ S, (1 - b y p)
  have htail :
      |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| ≤ X * D + ∑ t ∈ U, F t := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ y ∈ A, |W y - weightedTrunc (b y) S k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ A, ∑ t ∈ U, ∏ p ∈ t, b y p :=
        sum_le_sum fun y hy => weighted_bonferroni S _ (hb y hy) k
      _ = ∑ t ∈ U, ∑ y ∈ A, ∏ p ∈ t, b y p := sum_comm
      _ ≤ ∑ t ∈ U, (X * (∏ p ∈ t, v p) + F t) := sum_le_sum h₁
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  have hmain :
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * weightedTrunc v S k| ≤ ∑ t ∈ T, E t := by
    simp only [weightedTrunc, ← sum_filter]
    change |(∑ y ∈ A, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, b y p) -
      X * ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, v p| ≤ _
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    rw [← mul_sum, mul_comm X, mul_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [mul_comm (∏ p ∈ t, v p) X] using h₀ t ht
  have hmodel : |X * weightedTrunc v S k - X * ∏ p ∈ S, (1 - v p)| ≤ X * D := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hX, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (weighted_bonferroni S v hv k) hX
  calc
    _ ≤ |(∑ y ∈ A, W y) - ∑ y ∈ A, weightedTrunc (b y) S k| +
      |(∑ y ∈ A, weightedTrunc (b y) S k) - X * ∏ p ∈ S, (1 - v p)| := abs_sub_le _ _ _
    _ ≤ (X * D + ∑ t ∈ U, F t) + (∑ t ∈ T, E t) + X * D := by
      have hh := (abs_sub_le (∑ y ∈ A, weightedTrunc (b y) S k)
        (X * weightedTrunc v S k) _).trans (add_le_add hmain hmodel)
      linarith only [htail, hh]
    _ = _ := by ring

theorem rough_count_bonferroni (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (X k : ℕ) :
    |(∑ m ∈ Ioc 0 X, ∏ p ∈ S, (1 - restrictedWeight w m p)) -
        (X : ℝ) * ∏ p ∈ S, (1 - w p / p)| ≤
      2 * (X : ℝ) * (∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, w p / p) +
        ((S.powerset.filter (fun t => t.card ≤ k)).card : ℝ) := by
  let E := ∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, w p / p
  let F (m : ℕ) := ∏ p ∈ S, (1 - restrictedWeight w m p)
  let T := S.powerset.filter (fun t => t.card ≤ k)
  let v (p : ℕ) := w p / p
  have hval {t : Finset ℕ} (ht : t ⊆ S) :
      0 < (∏ p ∈ t, p) ∧ 0 ≤ (∏ p ∈ t, w p) ∧ (∏ p ∈ t, w p) ≤ 1 :=
    ⟨Finset.prod_pos fun p hp => (hS p (ht hp)).pos,
      Finset.prod_nonneg fun p hp => (hw p (ht hp)).1,
      Finset.prod_le_one₀ (fun p hp => (hw p (ht hp)).1) (fun p hp => (hw p (ht hp)).2)⟩
  have hV {t : Finset ℕ} : (∏ p ∈ t, v p) = (∏ p ∈ t, w p) / ((∏ p ∈ t, p) : ℕ) := by
    simp only [v, Finset.prod_div_distrib, Nat.cast_prod]
  have hlocal (m : ℕ) (p : ℕ) (hp : p ∈ S) :
      0 ≤ restrictedWeight w m p ∧ restrictedWeight w m p ≤ 1 := by
    by_cases h : p ∣ m <;> simp [restrictedWeight, h, (hw p hp).1, (hw p hp).2]
  have htail :
      |(∑ m ∈ Ioc 0 X, F m) - ∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k| ≤ (X : ℝ) * E := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ m ∈ Ioc 0 X, |F m - weightedTrunc (restrictedWeight w m) S k| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Ioc 0 X, ∑ t ∈ S.powersetCard (k + 1), ∏ p ∈ t, restrictedWeight w m p :=
        sum_le_sum fun m _ => weighted_bonferroni S _ (hlocal m) k
      _ = ∑ t ∈ S.powersetCard (k + 1),
        ((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p := by
        rw [sum_comm]
        exact sum_congr rfl fun t ht => sum_prod_restrictedWeight w X
          (fun p hp => hS p ((mem_powersetCard.mp ht).1 hp))
      _ ≤ ∑ t ∈ S.powersetCard (k + 1), (X : ℝ) * ∏ p ∈ t, v p := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hd, hn, _⟩ := hval (mem_powersetCard.mp ht).1
        rw [hV]
        exact (mul_le_mul_of_nonneg_right (real_div_rounding X _ hd).1 hn).trans_eq (by ring)
      _ = _ := (mul_sum ..).symm
  have hv (p : ℕ) (hp : p ∈ S) : 0 ≤ v p ∧ v p ≤ 1 := by
    have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
    exact ⟨div_nonneg (hw p hp).1 hpos.le,
      (div_le_one hpos).mpr ((hw p hp).2.trans (by exact_mod_cast (hS p hp).one_le))⟩
  have hmain :
      |(∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) -
          (X : ℝ) * weightedTrunc v S k| ≤ (T.card : ℝ) := by
    simp only [weightedTrunc, ← Finset.sum_filter]
    change |(∑ m ∈ Ioc 0 X, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, restrictedWeight w m p) -
      (X : ℝ) * ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, v p| ≤ _
    have hsum :
        (∑ m ∈ Ioc 0 X, ∑ t ∈ T, (-1 : ℝ) ^ t.card * ∏ p ∈ t, restrictedWeight w m p) =
        ∑ t ∈ T, (-1 : ℝ) ^ t.card *
          (((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p) := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← mul_sum, sum_prod_restrictedWeight w X
        (fun p hp => hS p (mem_powerset.mp (mem_filter.mp ht).1 hp))]
    rw [hsum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _t ∈ T, (1 : ℝ) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨hd, hn, hle⟩ := hval (mem_powerset.mp (mem_filter.mp ht).1)
        rw [hV]
        have hrewrite :
            (-1 : ℝ) ^ t.card * (((X / (∏ p ∈ t, p) : ℕ) : ℝ) * ∏ p ∈ t, w p) -
              (X : ℝ) * ((-1 : ℝ) ^ t.card * ((∏ p ∈ t, w p) / ((∏ p ∈ t, p) : ℕ))) =
            (-1 : ℝ) ^ t.card * ((∏ p ∈ t, w p) *
                (((X / (∏ p ∈ t, p) : ℕ) : ℝ) - (X : ℝ) / ((∏ p ∈ t, p) : ℕ))) := by ring
        rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg hn]
        exact (mul_le_mul_of_nonneg_left (real_div_rounding X _ hd).2 hn).trans
          (by simpa only [mul_one] using hle)
      _ = _ := by simp
  have hmodel : |(X : ℝ) * weightedTrunc v S k - (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤ (X : ℝ) * E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg X), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (weighted_bonferroni S v hv k) (Nat.cast_nonneg X)
  change |(∑ m ∈ Ioc 0 X, F m) - (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤
    2 * (X : ℝ) * E + (T.card : ℝ)
  have hlast :
      |(∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) -
          (X : ℝ) * ∏ p ∈ S, (1 - v p)| ≤ (T.card : ℝ) + (X : ℝ) * E :=
    (abs_sub_le _ ((X : ℝ) * weightedTrunc v S k) _).trans (add_le_add hmain hmodel)
  exact ((abs_sub_le _ (∑ m ∈ Ioc 0 X, weightedTrunc (restrictedWeight w m) S k) _).trans
    (add_le_add htail hlast)).trans_eq (by ring)

private theorem binomial_linear_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k ≤ (A + B) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : 0 ≤ (k + 1 : ℕ) * B ^ 2 * A ^ k := by positivity
    calc
      _ ≤ (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) := by
        have he :
            (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) =
              (A ^ ((k + 1) + 1) + ((k + 1) + 1 : ℕ) * B * A ^ (k + 1)) +
                (k + 1 : ℕ) * B ^ 2 * A ^ k := by
          push_cast
          simp only [pow_succ]
          ring
        rw [he]
        exact le_add_of_nonneg_right hterm
      _ ≤ (A + B) ^ (k + 1) * (A + B) := mul_le_mul_of_nonneg_right ih (add_nonneg hA hB)
      _ = _ := (pow_succ _ _).symm

theorem factorial_layer_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * weightedLayer w s k ≤ (∑ p ∈ s, w p) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k => simp [weightedLayer]
  | insert p s hp ih =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k =>
      let A := ∑ i ∈ s, w i
      have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
      have hwp : 0 ≤ w p := hw p (mem_insert_self _ _)
      have hA : 0 ≤ A := sum_nonneg hws
      rw [weightedLayer_insert_succ w hp k, sum_insert hp]
      calc
        _ = ((k + 1).factorial : ℝ) * weightedLayer w s (k + 1) +
            ((k + 1 : ℕ) * w p) * ((k.factorial : ℝ) * weightedLayer w s k) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ A ^ (k + 1) + ((k + 1 : ℕ) * w p) * A ^ k :=
          (add_le_add) (ih hws (k + 1))
            (mul_le_mul_of_nonneg_left (ih hws k) (by positivity))
        _ ≤ (A + w p) ^ (k + 1) := binomial_linear_le A (w p) hA hwp k
        _ = _ := by rw [add_comm]

theorem powersetCard_weight_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p) ≤ (∑ p ∈ s, w p) ^ k / k.factorial := by
  have hE : weightedLayer w s k = ∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← hE]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).2
  rw [mul_comm]
  exact factorial_layer_bound s w hw k

theorem factorial_even_tail {x : ℝ} {r : ℕ} (hr : 0 < r) (hx : x ^ 2 ≤ (r : ℝ) / 2) :
    x ^ (2 * r) / ((2 * r).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
  have hfac : r ^ r ≤ (2 * r).factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (show r ≤ 2 * r by omega)
    have hdiff : 2 * r - r = r := by omega
    rw [hdiff] at h
    exact (Nat.le_mul_of_pos_left (r ^ r) (Nat.factorial_pos r)).trans h
  have hf : (r : ℝ) ^ r ≤ ((2 * r).factorial : ℝ) := by exact_mod_cast hfac
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrp : 0 < (r : ℝ) ^ r := pow_pos hr₀ _
  rw [pow_mul]
  calc
    _ ≤ ((r : ℝ) / 2) ^ r / ((2 * r).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hx _) (by positivity)
    _ ≤ ((r : ℝ) / 2) ^ r / (r : ℝ) ^ r :=
      div_le_div_of_nonneg_left (by positivity) hrp hf
    _ = _ := by rw [← div_pow]; congr 1; field_simp

theorem rough_count_bonferroni_tail (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) (X k : ℕ) :
    |(∑ m ∈ Ioc 0 X, ∏ p ∈ S, (1 - restrictedWeight w m p)) -
        (X : ℝ) * ∏ p ∈ S, (1 - w p / p)| ≤
      2 * (X : ℝ) * ((∑ p ∈ S, w p / p) ^ (k + 1) / (k + 1).factorial) +
        ((S.powerset.filter (fun t => t.card ≤ k)).card : ℝ) := by
  refine (rough_count_bonferroni S w hS hw X k).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact powersetCard_weight_bound S (fun p => w p / p)
    (fun p hp => div_nonneg (hw p hp).1 (Nat.cast_nonneg _)) (k + 1)

end

end B33CopiedB22RoughMoment

namespace B33CopiedB22SquarefreeCount

noncomputable section

open scoped Classical

def squarefreeWeight (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if Squarefree m then ∏ p ∈ m.primeFactors, f p else 0

theorem weight_nonneg {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (m : ℕ) :
    0 ≤ squarefreeWeight f m := by
  unfold squarefreeWeight
  split_ifs
  · exact prod_nonneg fun p _ => hf p
  · exact le_rfl

theorem weight_prime_mul_le {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) {p : ℕ}
    (hp : p.Prime) (d : ℕ) :
    squarefreeWeight f (p*d) ≤ f p * squarefreeWeight f d := by
  by_cases h : Squarefree (p*d)
  · have hcop := Nat.coprime_of_squarefree_mul h
    rw [squarefreeWeight, ite_eq_left h, squarefreeWeight, ite_eq_left h.of_mul_right,
      hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
    simp [hp.primeFactors]
  · rw [squarefreeWeight, ite_eq_right h]
    exact mul_nonneg (hf p) (weight_nonneg hf d)

theorem rescale_multiples (X p : ℕ) (hp : 0 < p) (W : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => p ∣ m), W m) =
      ∑ d ∈ Ioc 0 (X/p), W (p*d) := by
  refine sum_bij' (fun m _ => m/p) (fun d _ => p*d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hdiv⟩ := mem_filter.mp hm
    obtain ⟨hm₀, hmX⟩ := mem_Ioc.mp hm
    have h := Nat.mul_div_cancel' hdiv
    have hp' : 0 < m/p := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
      omega
    exact mem_Ioc.mpr ⟨hp', Nat.div_le_div_right hmX⟩
  · intro d hd
    obtain ⟨hd₀, hdX⟩ := mem_Ioc.mp hd
    have hle : p*d ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hdX
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hd₀, hle⟩, dvd_mul_right _ _⟩
  · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro d _
    rw [mul_comm p d, Nat.mul_div_cancel _ hp]
  · intro m hm
    rw [Nat.mul_div_cancel' (mem_filter.mp hm).2]

private theorem log_prod_squarefree {m : ℕ} (hm : Squarefree m) :
    Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

set_option maxHeartbeats 1000000 in

theorem squarefree_log_sum_le {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m * Real.log (m : ℝ)) ≤
      (K * Real.log 4 * (X:ℝ)) * ∑ d ∈ Ioc 0 X, squarefreeWeight f d / (d : ℝ) := by
  let P (Y : ℕ) := (Ioc 0 Y).filter Nat.Prime
  let W := squarefreeWeight f
  have hlog (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hW (m : ℕ) : 0 ≤ W m := weight_nonneg hf m
  have hP (m : ℕ) (hm : m ∈ Ioc 0 X) : (P X).filter (fun p => p ∣ m) = m.primeFactors := by
    ext p
    obtain ⟨hm₀, hmX⟩ := mem_Ioc.mp hm
    simp only [P, mem_filter, mem_Ioc, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, hpm⟩ => ⟨hp, hpm, hm₀.ne'⟩,
      fun ⟨hp, hpm, _⟩ => ⟨⟨⟨hp.pos, (Nat.le_of_dvd hm₀ hpm).trans hmX⟩,hp⟩,hpm⟩⟩
  have hm (m : ℕ) (hm : m ∈ Ioc 0 X) :
      W m * Real.log (m : ℝ) =
        ∑ p ∈ P X, if p ∣ m then W m * Real.log (p : ℝ) else 0 := by
    rw [← sum_filter, hP m hm, ← mul_sum]
    by_cases hs : Squarefree m
    · rw [log_prod_squarefree hs]
    · simp [W,squarefreeWeight,hs]
  have hp (p : ℕ) (hPp : p ∈ P X) :
      (∑ m ∈ Ioc 0 X, if p ∣ m then W m * Real.log (p : ℝ) else 0) ≤
        ∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ) := by
    have hprime := (mem_filter.mp hPp).2
    rw [← sum_filter, rescale_multiples X p hprime.pos]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
      ((weight_prime_mul_le hf hprime d).trans
        (mul_le_mul_of_nonneg_right (hfK p hprime) (hW d))) (hlog p hprime)
  have hmove (p : ℕ) (hPp : p ∈ P X) :
      (∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ)) =
        ∑ d ∈ Ioc 0 X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    have hp₀ := (mem_filter.mp hPp).2.pos
    constructor
    · intro hd
      obtain ⟨hd₀, hdX⟩ := mem_Ioc.mp hd
      have hpd := (Nat.le_div_iff_mul_le hp₀).mp hdX
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd₀, hdX.trans (Nat.div_le_self _ _)⟩, ?_⟩
      apply (Nat.le_div_iff_mul_le hd₀).mpr
      simpa only [Nat.mul_comm] using hpd
    · intro hd
      obtain ⟨hd, hpd⟩ := mem_filter.mp hd
      have hd₀ := (mem_Ioc.mp hd).1
      apply mem_Ioc.mpr
      refine ⟨hd₀,(Nat.le_div_iff_mul_le hp₀).mpr ?_⟩
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd₀).mp hpd
  have hTheta (d : ℕ) : (∑ p ∈ P (X/d), Real.log (p : ℝ)) ≤
      Real.log 4 * (X:ℝ)/(d:ℝ) := by
    have hθ : (∑ p ∈ P (X/d), Real.log (p : ℝ)) ≤ Real.log 4 * ((X/d : ℕ) : ℝ) := by
      simpa [Chebyshev.theta,P] using
        (Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ (X/d : ℕ) by positivity))
    have hdiv : ((X/d : ℕ) : ℝ) ≤ (X:ℝ)/(d:ℝ) := Nat.cast_div_le
    rw [mul_div_assoc]
    exact hθ.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
  calc
    _ = ∑ m ∈ Ioc 0 X, ∑ p ∈ P X, if p ∣ m then W m * Real.log (p : ℝ) else 0 :=
      sum_congr rfl hm
    _ = ∑ p ∈ P X, ∑ m ∈ Ioc 0 X, if p ∣ m then W m * Real.log (p : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ p ∈ P X, ∑ d ∈ Ioc 0 (X/p), K * W d * Real.log (p : ℝ) := sum_le_sum hp
    _ = ∑ p ∈ P X, ∑ d ∈ Ioc 0 X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 :=
      sum_congr rfl hmove
    _ = ∑ d ∈ Ioc 0 X, ∑ p ∈ P X, if p ≤ X/d then K * W d * Real.log (p : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 X, (K * W d) * ∑ p ∈ P (X/d), Real.log (p : ℝ) := by
      refine sum_congr rfl fun d _ => ?_
      rw [←sum_filter, mul_sum]
      congr 1
      ext p
      simp only [mem_filter, P, mem_Ioc]
      have hd := Nat.div_le_self X d
      exact ⟨fun ⟨⟨⟨h₀, _⟩, hp⟩, hpd⟩ => ⟨⟨h₀,hpd⟩,hp⟩,
        fun ⟨⟨h₀,hpd⟩,hp⟩ => ⟨⟨⟨h₀,hpd.trans hd⟩,hp⟩,hpd⟩⟩
    _ ≤ ∑ d ∈ Ioc 0 X, (K * W d) * (Real.log 4 * (X:ℝ)/(d:ℝ)) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hTheta d) (mul_nonneg hK (hW d))
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring

theorem squarefree_harmonic_euler {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (X : ℕ) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m / (m:ℝ)) ≤
      ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1 + f p/(p:ℝ)) := by
  let S := (Ioc 0 X).filter Squarefree
  let P := (Ioc 0 X).filter Nat.Prime
  let g (t : Finset ℕ) := ∏ p ∈ t, f p/(p:ℝ)
  have hinj : Set.InjOn Nat.primeFactors S := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', he]
  have hsub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨hm₀,hmX⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    refine mem_powerset.mpr fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,
      (Nat.le_of_dvd hm₀ (Nat.dvd_of_mem_primeFactors hp)).trans hmX⟩,hp'⟩
  calc
    _ = ∑ m ∈ S, squarefreeWeight f m / (m:ℝ) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : Squarefree m <;> simp [squarefreeWeight, hm]
    _ = ∑ m ∈ S, g m.primeFactors := by
      refine sum_congr rfl fun m hm => ?_
      dsimp only [g]
      rw [squarefreeWeight, ite_eq_left (mem_filter.mp hm).2, prod_div_distrib,
        ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2]
    _ = ∑ t ∈ S.image Nat.primeFactors, g t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ P.powerset, g t := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
      prod_nonneg fun p _ => div_nonneg (hf p) (Nat.cast_nonneg _)
    _ = _ := (Finset.prod_one_add (f := fun p => f p/(p:ℝ)) P).symm

theorem squarefree_weight_le_sqrt {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p:ℝ)) (m : ℕ) :
    squarefreeWeight f m ≤ Real.sqrt (m:ℝ) := by
  by_cases hm : Squarefree m
  · rw [squarefreeWeight, ite_eq_left hm]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, Real.sqrt (p:ℝ) :=
        prod_le_prod₀ (fun p _ => hf p) fun p hp => hfs p (Nat.prime_of_mem_primeFactors hp)
      _ = _ := by
        rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hm]
  · rw [squarefreeWeight, ite_eq_right hm]
    exact Real.sqrt_nonneg _

set_option maxHeartbeats 1000000 in

theorem squarefree_count_le {f : ℕ → ℝ} {K : ℝ} (hf : ∀ p, 0 ≤ f p)
    (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p:ℝ))
    (X : ℕ) (hX : 1 < X) :
    (∑ m ∈ Ioc 0 X, squarefreeWeight f m) ≤
      Real.sqrt (X:ℝ)*Real.sqrt (Real.sqrt (X:ℝ)) +
      (2*K*Real.log 4*(X:ℝ)/Real.log (X:ℝ)) *
        ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1+f p/(p:ℝ)) := by
  let W := squarefreeWeight f
  let I := Ioc 0 X
  let S := I.filter (fun m : ℕ => (m:ℝ) ≤ Real.sqrt (X:ℝ))
  let T := I.filter (fun m : ℕ => ¬ (m:ℝ) ≤ Real.sqrt (X:ℝ))
  have hXr : 1 < (X:ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := zero_lt_one.trans hXr
  have hx := Real.sqrt_pos_of_pos hX₀
  have hlog := Real.log_pos hXr
  have hw (m : ℕ) : 0 ≤ W m := weight_nonneg hf m
  have hSc : (S.card:ℝ) ≤ Real.sqrt (X:ℝ) := by
    have hsub : S ⊆ Ioc 0 ⌊Real.sqrt (X:ℝ)⌋₊ := by
      intro m hm
      obtain ⟨hmI, hms⟩ := mem_filter.mp hm
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hmI).1,
        (Nat.le_floor_iff hx.le).mpr hms⟩
    have hcard : (S.card:ℝ) ≤ (⌊Real.sqrt (X:ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (show S.card ≤ ⌊Real.sqrt (X:ℝ)⌋₊ from by
        simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub)
    exact hcard.trans (Nat.floor_le hx.le)
  have hsmall : (∑ m ∈ S, W m) ≤ Real.sqrt (X:ℝ)*Real.sqrt (Real.sqrt (X:ℝ)) := by
    calc
      _ ≤ ∑ _m ∈ S, Real.sqrt (Real.sqrt (X:ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        exact (squarefree_weight_le_sqrt hf hfs m).trans
          (Real.sqrt_le_sqrt ((mem_filter.mp hm).2))
      _ = (S.card:ℝ) * Real.sqrt (Real.sqrt (X:ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hSc (Real.sqrt_nonneg _)
  have hlHS : 0 ≤ 2/Real.log (X:ℝ) := by positivity
  have hlarge : (∑ m ∈ T, W m) ≤ (2/Real.log (X:ℝ)) *
      ∑ m ∈ I, W m * Real.log (m:ℝ) := by
    calc
      _ ≤ ∑ m ∈ T, (2/Real.log (X:ℝ))*(W m*Real.log (m:ℝ)) := by
        refine sum_le_sum fun m hm => ?_
        have hl : Real.log (X:ℝ)/2 ≤ Real.log (m:ℝ) := by
          rw [← Real.log_sqrt hX₀.le]
          exact Real.log_le_log hx (le_of_not_ge (mem_filter.mp hm).2)
        have hmul := mul_le_mul_of_nonneg_right hl (hw m)
        calc
          W m = (2/Real.log (X:ℝ))*(W m*(Real.log (X:ℝ)/2)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hlHS
      _ = (2/Real.log (X:ℝ))*∑ m ∈ T, W m*Real.log (m:ℝ) := (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlHS
        refine sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
        have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (mem_Ioc.mp hm).1
        exact mul_nonneg (hw _) (Real.log_nonneg hm₁)
  have hlogs := squarefree_log_sum_le hf hK hfK X
  have heul := squarefree_harmonic_euler hf X
  have hK₀ : 0 ≤ K * Real.log 4 * (X:ℝ) := by positivity
  change (∑ m ∈ I, W m) ≤ _
  rw [← sum_filter_add_sum_filter_not I (fun m : ℕ => (m:ℝ) ≤ Real.sqrt (X:ℝ)) W]
  refine add_le_add hsmall (hlarge.trans ?_)
  calc
    _ ≤ (2/Real.log (X:ℝ))*((K*Real.log 4*(X:ℝ)) *
        ∏ p ∈ (Ioc 0 X).filter Nat.Prime, (1+f p/(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (hlogs.trans (mul_le_mul_of_nonneg_left heul hK₀)) hlHS
    _ = _ := by ring

end
end B33CopiedB22SquarefreeCount

namespace B33CopiedB22PrimeProduct

open B33CopiedMertens

noncomputable section

def intervalPrimes (X Y : ℕ) : Finset ℕ := (Ioc X Y).filter Nat.Prime

theorem interval_primes_reciprocal {X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) =
      primeReciprocalSum Y - primeReciprocalSum X := by
  have hu : primesUpTo X ∪ intervalPrimes X Y = primesUpTo Y := by
    ext p
    simp only [primesUpTo, intervalPrimes, mem_union, mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro (hp | hp)
      · exact ⟨by omega, hp.2⟩
      · exact ⟨by omega, hp.2⟩
    · rintro ⟨hpY,hp⟩
      by_cases h : p ≤ X
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩,hp⟩
  have hd : Disjoint (primesUpTo X) (intervalPrimes X Y) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [primesUpTo, intervalPrimes, mem_filter, mem_Ioc, mem_range] at hp hq
    omega
  unfold primeReciprocalSum
  rw [← hu, sum_union hd]
  ring

theorem mertens_prime_interval :
    ∃ C > (0:ℝ), ∀ X Y : ℕ, 2 ≤ X → X ≤ Y →
      |(∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) -
          (Real.log (Real.log (Y:ℝ)) - Real.log (Real.log (X:ℝ)))| ≤ C := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2*(C/Real.log 2), by positivity, fun X Y hX hXY => ?_⟩
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hY' : (2:ℝ) ≤ Y := by exact_mod_cast hX.trans hXY
  have hXlog := Real.log_le_log (by norm_num) hX'
  have hYlog := Real.log_le_log (by norm_num) hY'
  have hx := hM (X:ℝ) hX'
  have hy := hM (Y:ℝ) hY'
  rw [Nat.floor_natCast] at hx hy
  have hcx := hx.trans (div_le_div_of_nonneg_left hC.le hlog2 hXlog)
  have hcy := hy.trans (div_le_div_of_nonneg_left hC.le hlog2 hYlog)
  rw [interval_primes_reciprocal hX hXY, abs_le]
  obtain ⟨hxl,hxr⟩ := abs_le.mp hcx
  obtain ⟨hyl,hyr⟩ := abs_le.mp hcy
  constructor <;> linarith

theorem prime_interval_tilt_product :
    ∃ C > (0:ℝ), ∀ X Y : ℕ, 2 ≤ X → X ≤ Y → ∀ u : ℝ, 0 ≤ u →
      (∏ p ∈ intervalPrimes X Y, (1+u/(p:ℝ))) ≤
        Real.exp (C*u) * (Real.log (Y:ℝ) / Real.log (X:ℝ)) ^ u := by
  obtain ⟨C,hC,hM⟩ := mertens_prime_interval
  refine ⟨C,hC,fun X Y hX hXY u hu => ?_⟩
  have hx : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hy : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  calc
    _ ≤ ∏ p ∈ intervalPrimes X Y, Real.exp (u/(p:ℝ)) :=
      prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
        simpa only [add_comm] using Real.add_one_le_exp (u/(p:ℝ))
    _ = Real.exp (u * ∑ p ∈ intervalPrimes X Y, (1:ℝ)/(p:ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p _ => by rw [mul_one_div]
    _ ≤ Real.exp (u*(Real.log (Real.log (Y:ℝ)) - Real.log (Real.log (X:ℝ)) + C)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hu
      linarith [(abs_le.mp (hM X Y hX hXY)).2]
    _ = _ := by
      rw [Real.rpow_def_of_pos (div_pos hy hx), Real.log_div hy.ne' hx.ne',
        ← Real.exp_add]
      congr 1
      ring

end
end B33CopiedB22PrimeProduct

namespace B33CopiedB22AffineDensity

open B33CopiedMertens
open B33CopiedB22AffineSieve

noncomputable section

theorem prime_factor_divisor_card_log {N : ℕ} (hN : 0 < N) :
    (N.primeFactors.card:ℝ)*Real.log 2 ≤ Real.log (N:ℝ) := by
  have hprod : 2^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _p ∈ N.primeFactors, (2:ℕ) := (prod_const (s := N.primeFactors) (2:ℕ)).symm
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd _)
  have hl := Real.log_le_log (show (0:ℝ) < (2:ℝ)^N.primeFactors.card by positivity)
    (show (2:ℝ)^N.primeFactors.card ≤ (N:ℝ) by exact_mod_cast hprod)
  simpa [Real.log_pow] using hl

theorem reciprocal_divisor_primes_cut {N J : ℕ} (hJ : 0 < J) :
    (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤
      primeReciprocalSum J + (N.primeFactors.card:ℝ)/(J:ℝ) := by
  have h₁ : (N.primeFactors.filter (· ≤ J)) ⊆ primesUpTo J := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    simp [primesUpTo, Nat.lt_succ_of_le hp₂, Nat.prime_of_mem_primeFactors hp₁]
  rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ J)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg h₁ fun p _ _ => by positivity
  · calc
      _ ≤ ∑ _p ∈ N.primeFactors.filter (fun p => ¬ p ≤ J), (1:ℝ)/(J:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hJ)
          (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hp).2).le)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul, ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast card_filter_le N.primeFactors (fun p => ¬p≤J)) (Nat.cast_nonneg J)

set_option maxHeartbeats 1000000 in
theorem reciprocal_divisor_primes_mertens :
    ∃ C : ℝ, ∀ N : ℕ, 4 ≤ N →
      let J := ⌈Real.log (N:ℝ)⌉₊ + 2
      (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) ≤ Real.log (Real.log (J:ℝ)) + C := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨mertensSecondConstant + (C+1)/Real.log 2, ?_⟩
  intro N hN J
  have hN₀ : 0 < N := by omega
  have hJ : 2 ≤ J := by unfold J; omega
  have hJr : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hJL : Real.log (N:ℝ) ≤ (J:ℝ) := by
    unfold J
    push_cast
    linarith [Nat.le_ceil (Real.log (N:ℝ))]
  have hJ₀ : (0:ℝ) < J := by positivity
  have hcard := prime_factor_divisor_card_log hN₀
  have hf : (N.primeFactors.card:ℝ)/(J:ℝ) ≤ 1/Real.log 2 := by
    rw [div_le_div_iff₀ hJ₀ hlog₂,one_mul]
    exact hcard.trans hJL
  have hm := hM (J:ℝ) hJr
  rw [Nat.floor_natCast] at hm
  have hb := (abs_le.mp hm).2
  have hClog : C/Real.log (J:ℝ) ≤ C/Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hlog₂ (Real.log_le_log (by norm_num) hJr)
  have haux : (C+1)/Real.log 2 = C/Real.log 2 + 1/Real.log 2 := add_div _ _ _
  rw [haux]
  linarith [reciprocal_divisor_primes_cut (N := N) (J := J) (show 0<J from by omega),hf,hClog]

set_option maxHeartbeats 1000000 in

theorem two_residue_density_fixed_target :
    ∃ C > (0:ℝ), ∀ (Z N : ℕ), 2 ≤ Z → N ≠ 0 →
      ∀ S ⊆ primesUpTo Z, (∀ p ∈ primesUpTo Z \ S, p ∣ N) →
        (∏ p ∈ S, (1-2/(p:ℝ))) ≤
          C*(Real.log (Z:ℝ))^(-2:ℝ) * Real.exp (2*∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) := by
  obtain ⟨M,hM,hMertens⟩ := mertensSecond
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m := mertensSecondConstant - M/Real.log 2
  refine ⟨Real.exp (-2*m),Real.exp_pos _,fun Z N hZ hN S hS hbad => ?_⟩
  have hZr : (2:ℝ) ≤ Z := by exact_mod_cast hZ
  have hlogZ : 0 < Real.log (Z:ℝ) := Real.log_pos (by linarith)
  have hh := hMertens (Z:ℝ) hZr
  rw [Nat.floor_natCast] at hh
  have hlow : Real.log (Real.log (Z:ℝ)) + m ≤ primeReciprocalSum Z := by
    have hl := (abs_le.mp hh).1
    have hfrac := div_le_div_of_nonneg_left hM.le hlog₂ (Real.log_le_log (by norm_num) hZr)
    unfold m
    linarith
  have hd : ∀ p ∈ S, 2 ≤ p := fun p hp => (mem_filter.mp (hS hp)).2.two_le
  have hbs : primesUpTo Z \ S ⊆ N.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_sdiff.mp hp).1).2,hbad p hp,hN⟩
  have hsum : (∑ p ∈ primesUpTo Z \ S, (1:ℝ)/(p:ℝ)) + (∑ p ∈ S, (1:ℝ)/(p:ℝ)) =
      primeReciprocalSum Z := by
    unfold primeReciprocalSum
    exact sum_sdiff hS
  have hbad' : (∑ p ∈ primesUpTo Z \ S, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hbs fun p _ _ => by positivity
  calc
    _ ≤ Real.exp (-(∑ p ∈ S, 2/(p:ℝ))) := two_residue_euler_upper S hd
    _ = Real.exp (-2*∑ p ∈ S, (1:ℝ)/(p:ℝ)) := by
      rw [mul_sum, ← sum_neg_distrib]
      exact congrArg Real.exp (sum_congr rfl fun p _ => by ring)
    _ ≤ Real.exp (-2*m + (Real.log (Real.log (Z:ℝ))*(-2)) +
        2*∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hlogZ]

end
end B33CopiedB22AffineDensity

namespace B33CopiedB22TiltConvolution

noncomputable section

def roughMoebius (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul
    (ArithmeticFunction.prodPrimeFactors fun p => if allow p then w p else 0)

def tiltCorrection (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p => if allow p then 1 - w p else 0

theorem roughMoebius_multiplicative (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    (roughMoebius allow w).IsMultiplicative := by
  unfold roughMoebius
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _)

theorem tiltCorrection_multiplicative (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    (tiltCorrection allow w).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

private theorem conv_prime_power (f g : ArithmeticFunction ℝ) {p k : ℕ} (hp : p.Prime) :
    (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  have hsum : j + (k - j) = k := Nat.add_sub_of_le (by have := mem_range.mp hj; omega)
  have he : p ^ k / p ^ j = p ^ (k - j) := by
    nth_rw 1 [← hsum]
    rw [pow_add, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  rw [he]

private theorem roughMoebius_prime_power (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    roughMoebius allow w (p ^ k) = if k = 1 ∧ allow p then -w p else 0 := by
  rw [roughMoebius, pmul_apply, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk hp, prod_singleton]
  simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime_pow hp hk]
  by_cases h : k = 1 <;> by_cases ha : allow p <;> simp [h, ha]

private theorem tiltCorrection_prime_power (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    tiltCorrection allow w (p ^ k) = if allow p then 1 - w p else 0 := by
  rw [tiltCorrection, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow hk hp, prod_singleton]

theorem roughMoebius_eq_convolution (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) :
    roughMoebius allow w = roughMoebius allow (fun _ => 1) * tiltCorrection allow w := by
  let f := roughMoebius allow w
  let g := roughMoebius allow (fun _ => 1)
  let h := tiltCorrection allow w
  have hf := roughMoebius_multiplicative allow w
  have hg := roughMoebius_multiplicative allow (fun _ => 1)
  have hh := tiltCorrection_multiplicative allow w
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers f hf (g * h) (hg.mul hh)).2 fun p k hp => ?_
  change f (p ^ k) = (g * h) (p ^ k)
  have hf₁ : f 1 = 1 := hf.map_one
  have hg₁ : g 1 = 1 := hg.map_one
  have hh₁ : h 1 = 1 := hh.map_one
  have hgp (j : ℕ) (hj : j ≠ 0) :
      g (p ^ j) = if j = 1 ∧ allow p then -1 else 0 :=
    roughMoebius_prime_power allow (fun _ => 1) hp hj
  have hhp (j : ℕ) (hj : j ≠ 0) :
      h (p ^ j) = if allow p then 1 - w p else 0 :=
    tiltCorrection_prime_power allow w hp hj
  have hfp (j : ℕ) (hj : j ≠ 0) :
      f (p ^ j) = if j = 1 ∧ allow p then -w p else 0 :=
    roughMoebius_prime_power allow w hp hj
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, hf₁, mul_apply_one, hg₁, hh₁, mul_one]
  rw [conv_prime_power g h hp, hfp k hk]
  have hsum :
      (∑ j ∈ range (k + 1), g (p ^ j) * h (p ^ (k - j))) =
        h (p ^ k) + g (p ^ 1) * h (p ^ (k - 1)) := by
    rw [sum_range_succ', Nat.sub_zero, pow_zero, hg₁, one_mul]
    rw [add_comm]
    congr 1
    calc
      _ = ∑ j ∈ range k, if j = 0 then g (p ^ 1) * h (p ^ (k - 1)) else 0 := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = 0
        · simp [hj]
        · simp [hj, hgp (j + 1) (by omega)]
      _ = _ := by simp [Nat.pos_of_ne_zero hk]
  rw [hsum, hhp k hk, hgp 1 (by decide)]
  by_cases h₁ : k = 1
  · subst k
    by_cases ha : allow p
    · simp [ha, hh₁]
      ring
    · simp [ha, hh₁]
  · rw [hhp (k - 1) (by omega)]
    by_cases ha : allow p <;> simp [h₁, ha]

def harmonicWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

theorem harmonicWeight_mul (f g : ArithmeticFunction ℝ) :
    harmonicWeight (f * g) = harmonicWeight f * harmonicWeight g := by
  ext n
  change (f * g) n / (n : ℝ) = (harmonicWeight f * harmonicWeight g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have h := (Nat.mem_divisorsAntidiagonal.mp hx).1
  change f x.1 * g x.2 / (n : ℝ) = (f x.1 / (x.1 : ℝ)) * (g x.2 / (x.2 : ℝ))
  rw [← mul_div_mul_comm, ← Nat.cast_mul, h]

theorem tilted_harmonic_sum (allow : ℕ → Prop) [DecidablePred allow] (w : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, roughMoebius allow w n / (n : ℝ)) =
      ∑ d ∈ Ioc 0 X, tiltCorrection allow w d / (d : ℝ) *
        ∑ m ∈ Ioc 0 (X / d), roughMoebius allow (fun _ => 1) m / (m : ℝ) := by
  let h := tiltCorrection allow w
  let g := roughMoebius allow (fun _ => 1)
  change (∑ n ∈ Ioc 0 X, harmonicWeight (roughMoebius allow w) n) =
    ∑ d ∈ Ioc 0 X, harmonicWeight h d * ∑ m ∈ Ioc 0 (X / d), harmonicWeight g m
  rw [roughMoebius_eq_convolution, harmonicWeight_mul, mul_comm]
  exact sum_Ioc_mul_eq_sum_sum _ _ _

theorem rough_harmonic_sum (allow : ℕ → Prop) [DecidablePred allow] (X : ℕ) :
    (∑ n ∈ Ioc 0 X, roughMoebius allow (fun _ => 1) n / (n : ℝ)) =
      ∑ d ∈ Ioc 0 X, ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1) d /
        (d : ℝ) * ∑ m ∈ Ioc 0 (X / d), ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m : ℝ) := by
  let w (p : ℕ) : ℝ := if allow p then 1 else 0
  have hall : roughMoebius (fun _ => True) w = roughMoebius allow (fun _ => 1) := by
    simp [roughMoebius, w]
  have hmu : roughMoebius (fun _ => True) (fun _ => 1) =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [roughMoebius, pmul_apply, prodPrimeFactors_apply hm]
  have he : tiltCorrection (fun _ => True) w =
      ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1) := by
    unfold tiltCorrection
    congr 1
    funext p
    by_cases hp : allow p <;> simp [w, hp]
  simpa only [hall, hmu, he, intCoe_apply] using tilted_harmonic_sum (fun _ => True) w X

end

end B33CopiedB22TiltConvolution

namespace B33CopiedB22HarmonicMoebius
def mobiusR : ArithmeticFunction ℝ := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
end B33CopiedB22HarmonicMoebius

namespace B33CopiedB22RoughHarmonicBound

noncomputable section

open B33CopiedB22TiltConvolution B33CopiedB22HarmonicMoebius

def forbiddenSupportWeight (allow : ℕ → Prop) [DecidablePred allow] : ℕ → ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => if allow p then (0 : ℝ) else 1)

theorem forbiddenSupportWeight_nonneg (allow : ℕ → Prop) [DecidablePred allow] (d : ℕ) :
    0 ≤ forbiddenSupportWeight allow d := by
  by_cases hd : d = 0
  · simp [forbiddenSupportWeight, hd]
  · rw [forbiddenSupportWeight, prodPrimeFactors_apply hd]
    exact prod_nonneg fun p _ => by split_ifs <;> norm_num

theorem ordinary_harmonic_verified : ∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
    |∑ d ∈ Ioc 0 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ)/(d : ℝ)| ≤
      C*(D : ℝ)^(-1/10 : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := B33MobiusReciprocalTail.real_reciprocal_bound hRHFact.out
  refine ⟨C,hC,?_⟩
  intro D hD
  have hset : Ioc 0 D = Icc 1 D := by ext d; simp only [mem_Ioc,mem_Icc]; omega
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [hset]
  apply (hbound D).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    ((D+1 : ℕ) : ℝ)^(-(1/4) : ℝ) ≤ (D : ℝ)^(-(1/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hDR (by exact_mod_cast Nat.le_succ D) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)

theorem harmonic_rankin_tail (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (T D : ℕ)
    (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) :
    (∑ d ∈ Ioc T D, F d / (d : ℝ)) ≤
      (T : ℝ)^(-s) * ∑ d ∈ Ioc 0 D, F d * (d : ℝ)^(-1+s) := by
  rw [Finset.mul_sum]
  have hsub : Ioc T D ⊆ Ioc 0 D := fun d hd =>
    mem_Ioc.mpr ⟨hT.trans (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩
  calc
    _ ≤ ∑ d ∈ Ioc T D, (T : ℝ)^(-s) * (F d * (d : ℝ)^(-1+s)) := by
      refine sum_le_sum fun d hd => ?_
      have hTd : (T : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1.le
      have hTr : (0 : ℝ) < T := by exact_mod_cast hT
      have hd' : (0 : ℝ) < d := hTr.trans_le hTd
      have hpow := Real.rpow_le_rpow hTr.le hTd hs
      have hpay : 1 ≤ (T : ℝ)^(-s) * (d : ℝ)^s := by
        rw [Real.rpow_neg hTr.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hTr _), one_mul]
        exact hpow
      calc
        _ ≤ (F d / (d : ℝ)) * ((T : ℝ)^(-s) * (d : ℝ)^s) :=
          le_mul_of_one_le_right (div_nonneg (hF d) hd'.le) hpay
        _ = _ := by
          rw [Real.rpow_add hd', Real.rpow_neg_one, div_eq_mul_inv]
          ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (hF d)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem rough_harmonic_split_verified : ∃ C > (0 : ℝ),
    ∀ (allow : ℕ → Prop) [DecidablePred allow] (D T : ℕ), 0 < T → T ≤ D →
      |∑ n ∈ Ioc 0 D, roughMoebius allow (fun _ => 1) n / (n : ℝ)| ≤
        C * ((D/T : ℕ) : ℝ)^(-1/10 : ℝ) *
          (∑ d ∈ Ioc 0 D, forbiddenSupportWeight allow d / (d : ℝ)) +
        C * ∑ d ∈ Ioc T D, forbiddenSupportWeight allow d / (d : ℝ) := by
  obtain ⟨C, hC, hOrd⟩ := ordinary_harmonic_verified
  refine ⟨C, hC, fun allow _ D T hT hTD => ?_⟩
  let f (d : ℕ) := forbiddenSupportWeight allow d / (d : ℝ)
  let A (m : ℕ) := ∑ d ∈ Ioc 0 m, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)
  let B : ℝ := C * ((D/T : ℕ) : ℝ)^(-1/10 : ℝ)
  have hf (d : ℕ) : 0 ≤ f d := div_nonneg (forbiddenSupportWeight_nonneg allow d) (Nat.cast_nonneg _)
  have hDT : 0 < D/T := Nat.div_pos hTD hT
  have hDTr : (0 : ℝ) < (D/T : ℕ) := by exact_mod_cast hDT
  have hinner (d : ℕ) (hd : 0 < d) (hD : d ≤ D) : |A (D/d)| ≤ C := by
    have hd' : 0 < D/d := Nat.div_pos hD hd
    have hd'' : (1 : ℝ) ≤ (D/d : ℕ) := by exact_mod_cast hd'
    exact (hOrd _ hd').trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one_of_one_le_of_nonpos hd'' (by norm_num)))
  have hsmall (d : ℕ) (hd : 0 < d) (h : d ≤ T) : |A (D/d)| ≤ B := by
    have hd' := Nat.div_pos (h.trans hTD) hd
    have hdiv : ((D/T : ℕ) : ℝ) ≤ (D/d : ℕ) := by
      exact_mod_cast Nat.div_le_div_left h hd
    exact (hOrd _ hd').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hDTr hdiv (by norm_num)) hC.le)
  rw [rough_harmonic_sum]
  change |∑ d ∈ Ioc 0 D, f d * A (D/d)| ≤
    B * (∑ d ∈ Ioc 0 D, f d) + C * ∑ d ∈ Ioc T D, f d
  have hcut : Ioc T D = (Ioc 0 D).filter (fun d => T < d) := by
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  rw [hcut, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, |f d * A (D/d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hI := mem_Ioc.mp hd
      rw [abs_mul, abs_of_nonneg (hf d)]
      by_cases h : d ≤ T
      · rw [ite_eq_right (not_lt_of_ge h), mul_zero, add_zero, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hsmall d hI.1 h) (hf d)
      · rw [ite_eq_left (lt_of_not_ge h)]
        have hb : 0 ≤ B := by unfold B; positivity
        exact ((mul_le_mul_of_nonneg_left (hinner d hI.1 hI.2) (hf d)).trans_eq
          (mul_comm (f d) C)).trans (le_add_of_nonneg_left (mul_nonneg hb (hf d)))

end
end B33CopiedB22RoughHarmonicBound

namespace B33CopiedB22RoughMoment

noncomputable section
open scoped Classical

def roughWeight (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ S, (1 - restrictedWeight w m p)

def tiltSieveWeight (small : Finset ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ∈ small then 1 else 1 - u

theorem roughWeight_tilt (small middle : Finset ℕ) (hd : Disjoint small middle) (u : ℝ) (y : ℕ) :
    roughWeight (small ∪ middle) (tiltSieveWeight small u) y =
      if ∀ p ∈ small, ¬p ∣ y then u ^ (middle.filter (fun p => p ∣ y)).card else 0 := by
  have hmiddle :
      (∏ p ∈ middle, (1 - restrictedWeight (tiltSieveWeight small u) y p)) =
        u ^ (middle.filter (fun p => p ∣ y)).card := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun p hp => ?_
    have hnp : p ∉ small := fun h => Finset.disjoint_left.mp hd h hp
    by_cases h : p ∣ y
    · simp [restrictedWeight, tiltSieveWeight, hnp, h]
    · simp [restrictedWeight, h]
  rw [roughWeight, prod_union hd, hmiddle]
  by_cases h : ∀ p ∈ small, ¬p ∣ y
  · have he : (∏ p ∈ small, (1 - restrictedWeight (tiltSieveWeight small u) y p)) = 1 :=
      prod_eq_one fun p hp => by simp [restrictedWeight, h p hp]
    rw [he, one_mul, ite_eq_left h]
  · have hex : ∃ p, ∃ _ : p ∈ small, p ∣ y := by
      simpa only [not_forall, not_imp, not_not] using h
    obtain ⟨p, hp, hy⟩ := hex
    have hzero : 1 - restrictedWeight (tiltSieveWeight small u) y p = 0 := by
      simp [restrictedWeight, tiltSieveWeight, hp, hy]
    rw [prod_eq_zero hp hzero, zero_mul, ite_eq_right h]

open B33CopiedB22Aux in
theorem roughWeight_mul (S : Finset ℕ) (w : ℕ → ℝ) (k y : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    roughWeight S w (k * y) =
      (∏ p ∈ S.filter (fun p => p ∣ k), (1 - w p)) *
        roughWeight (S.filter (fun p => ¬p ∣ k)) w y := by
  unfold roughWeight
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ k)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hk := (Finset.mem_filter.mp hp).2
    simp [restrictedWeight, dvd_mul_of_dvd_left hk]
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hp
    have he : p ∣ k * y ↔ p ∣ y := (hS p hs).dvd_mul.trans (or_iff_right hk)
    simp [restrictedWeight, he]

theorem sum_multiples_rescale (X k : ℕ) (hk : 0 < k) (F : ℕ → ℝ) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), F m) = ∑ y ∈ Ioc 0 (X / k), F (k * y) := by
  refine Finset.sum_bij' (fun m _ => m / k) (fun y _ => k * y) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hdiv⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hm
    have he := Nat.mul_div_cancel' hdiv
    have hp : 0 < m / k := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
      omega
    exact Finset.mem_Ioc.mpr ⟨hp, Nat.div_le_div_right hle⟩
  · intro y hy
    obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hy
    have hle' : k * y ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk).1 hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hk hpos, hle'⟩, dvd_mul_right _ _⟩
  · intro m hm
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
  · intro y _
    rw [mul_comm k y, Nat.mul_div_cancel _ hk]
  · intro m hm
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2]

theorem weighted_progression_bonferroni (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (X k J : ℕ) (hk : 0 < k) :
    let S₀ := S.filter (fun p => p ∣ k)
    let S₁ := S.filter (fun p => ¬p ∣ k)
    let v₀ := ∏ p ∈ S₀, (1 - w p)
    |(∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) -
        v₀ * ((X : ℝ) / k) * ∏ p ∈ S₁, (1 - w p / p)| ≤
      v₀ * (2 * ((X : ℝ) / k) * ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial) +
        ((S₁.powerset.filter (fun t => t.card ≤ J)).card : ℝ) + 1) := by
  dsimp only
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  let V := ∏ p ∈ S₁, (1 - w p / p)
  let v₀ := ∏ p ∈ S₀, (1 - w p)
  let t := X / k
  let R := ∑ y ∈ Ioc 0 t, roughWeight S₁ w y
  let E := ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial)
  let B := (S₁.powerset.filter (fun u => u.card ≤ J)).card
  change |(∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) - v₀ * (↑X / ↑k) * V| ≤
    v₀ * (2 * (↑X / ↑k) * E + (B : ℝ) + 1)
  have hv₀ : 0 ≤ v₀ := Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hw p (mem_filter.mp hp).1).2
  have hv (p : ℕ) (hp : p ∈ S₁) : 0 ≤ 1 - w p / p ∧ 1 - w p / p ≤ 1 := by
    have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p (mem_filter.mp hp).1).pos
    obtain ⟨h₀, h₁⟩ := hw p (mem_filter.mp hp).1
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (hS p (mem_filter.mp hp).1).one_le
    exact ⟨sub_nonneg.mpr ((div_le_one hp₀).mpr (h₁.trans hp₁)), sub_le_self _ (div_nonneg h₀ hp₀.le)⟩
  have hV₀ : 0 ≤ V := Finset.prod_nonneg fun p hp => (hv p hp).1
  have hV₁ : V ≤ 1 := Finset.prod_le_one₀ (fun p hp => (hv p hp).1) (fun p hp => (hv p hp).2)
  have hE : 0 ≤ E := by
    have hn : 0 ≤ ∑ p ∈ S₁, w p / p := Finset.sum_nonneg fun p hp =>
      div_nonneg (hw p (mem_filter.mp hp).1).1 (Nat.cast_nonneg _)
    dsimp [E]
    positivity
  have hsum :
      (∑ m ∈ (Ioc 0 X).filter (fun m => k ∣ m), roughWeight S w m) = v₀ * R := by
    rw [sum_multiples_rescale X k hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => roughWeight_mul S w k y hS
  have hinner : |R - (t : ℝ) * V| ≤ 2 * (t : ℝ) * E + (B : ℝ) :=
    rough_count_bonferroni_tail S₁ _ (fun p hp => hS p (mem_filter.mp hp).1)
      (fun p hp => hw p (mem_filter.mp hp).1) t J
  have hdiff : |(t : ℝ) * V - ((X : ℝ) / k) * V| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hV₀]
    exact (mul_le_mul_of_nonneg_right (real_div_rounding X k hk).2 hV₀).trans (by simpa only [one_mul] using hV₁)
  have hlarge : 2 * (t : ℝ) * E + (B : ℝ) ≤ 2 * ((X : ℝ) / k) * E + (B : ℝ) := by
    have h := (real_div_rounding X k hk).1
    gcongr
  rw [hsum, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hv₀]
  apply mul_le_mul_of_nonneg_left _ hv₀
  exact (abs_sub_le _ ((t : ℝ) * V) _).trans (add_le_add (hinner.trans hlarge) hdiff)

theorem weighted_cutoff_square_expand (X : ℕ) (D : Finset ℕ) (v : ℕ → ℝ) (F : ℕ → ℝ) :
    (∑ y ∈ Ioc 0 X, F y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, v d * v e *
        (∑ y ∈ (Ioc 0 X).filter (fun y => Nat.lcm d e ∣ y), F y) := by
  have hpoint (y : ℕ) :
      F y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2 =
        ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ y then v d * v e * F y else 0 := by
    rw [sum_filter, pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ y <;> by_cases he : e ∣ y <;>
      simp [Nat.lcm_dvd_iff, hd, he, mul_comm, mul_left_comm]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]

def sieveDensity (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∏ p ∈ S, (1 - w p / p)

def localDensity (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ S then (1 - w p) / (1 - w p / p) else 1

private theorem sieveFactor_pos {p : ℕ} {w : ℝ} (hp : p.Prime) (hw : w ≤ 1) :
    0 < 1 - w / (p : ℝ) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one hp₀).mpr (hw.trans_lt hp₁))

theorem progression_main_density (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, w p ≤ 1)
    (X : ℝ) (k : ℕ) (hk : Squarefree k) :
    (∏ p ∈ S.filter (fun p => p ∣ k), (1 - w p)) * (X / k) *
        ∏ p ∈ S.filter (fun p => ¬p ∣ k), (1 - w p / p) =
      X * sieveDensity S w *
        supportWeight (fun p => localDensity S w p / p) k.primeFactors := by
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  have hfilter : k.primeFactors.filter (fun p => p ∈ S) = S₀ := by
    ext p
    simp only [S₀, mem_filter, Nat.mem_primeFactors_of_ne_zero hk.ne_zero]
    exact ⟨fun ⟨⟨_, hd⟩, hs⟩ => ⟨hs, hd⟩, fun ⟨hs, hd⟩ => ⟨⟨hS p hs, hd⟩, hs⟩⟩
  have hlocal :
      (∏ p ∈ k.primeFactors, localDensity S w p) =
        ∏ p ∈ S₀, (1 - w p) / (1 - w p / p) := by
    simp only [localDensity, ← prod_filter, hfilter]
  have hsplit : sieveDensity S w =
      (∏ p ∈ S₀, (1 - w p / p)) * ∏ p ∈ S₁, (1 - w p / p) :=
    (prod_filter_mul_prod_filter_not S (fun p => p ∣ k) _).symm
  have hcancel :
      (∏ p ∈ S₀, (1 - w p / p)) * (∏ p ∈ S₀, (1 - w p) / (1 - w p / p)) =
        ∏ p ∈ S₀, (1 - w p) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hs, _⟩ := mem_filter.mp hp
    have hn := (sieveFactor_pos (hS p hs) (hw p hs)).ne'
    field_simp
  have hprod : (∏ p ∈ k.primeFactors, (p : ℝ)) = (k : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk]
  change (∏ p ∈ S₀, (1 - w p)) * (X / k) * ∏ p ∈ S₁, (1 - w p / p) =
    X * sieveDensity S w * supportWeight (fun p => localDensity S w p / p) k.primeFactors
  rw [supportWeight, prod_div_distrib, hprod, hlocal, hsplit, ← hcancel]
  ring

private theorem squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  let P := (Nat.lcm d e).primeFactors
  have hPd : d.primeFactors ⊆ P := by
    unfold P
    rw [primeFactors_lcm_of_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)]
    exact subset_union_left
  have hPe : e.primeFactors ⊆ P := by
    unfold P
    rw [primeFactors_lcm_of_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)]
    exact subset_union_right
  have hdvd : Nat.lcm d e ∣ ∏ p ∈ P, p := Nat.lcm_dvd
    (by rw [← Nat.prod_primeFactors_of_squarefree hd]; exact prod_dvd_prod_of_subset _ _ _ hPd)
    (by rw [← Nat.prod_primeFactors_of_squarefree he]; exact prod_dvd_prod_of_subset _ _ _ hPe)
  exact (Nat.lcm d e).squarefree_prod_primeFactors.squarefree_of_dvd hdvd

def progressionError (S : Finset ℕ) (w : ℕ → ℝ) (X k J : ℕ) : ℝ :=
  let S₀ := S.filter (fun p => p ∣ k)
  let S₁ := S.filter (fun p => ¬p ∣ k)
  (∏ p ∈ S₀, (1 - w p)) *
    (2 * ((X : ℝ) / k) * ((∑ p ∈ S₁, w p / p) ^ (J + 1) / (J + 1).factorial) +
      ((S₁.powerset.filter (fun t => t.card ≤ J)).card : ℝ) + 1)

theorem weighted_cutoff_square_main (S D : Finset ℕ) (w v : ℕ → ℝ) (X J : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1)
    (hD : ∀ d ∈ D, Squarefree d) :
    |(∑ y ∈ Ioc 0 X, roughWeight S w y * (∑ d ∈ D.filter (fun d => d ∣ y), v d) ^ 2) -
      ((X : ℝ) * sieveDensity S w) *
        ∑ d ∈ D, ∑ e ∈ D, v d * v e *
          supportWeight (fun p => localDensity S w p / p) (Nat.lcm d e).primeFactors| ≤
      ∑ d ∈ D, ∑ e ∈ D, |v d * v e| * progressionError S w X (Nat.lcm d e) J := by
  let K (d e : ℕ) := supportWeight (fun p => localDensity S w p / p) (Nat.lcm d e).primeFactors
  let F (d e : ℕ) := ∑ y ∈ (Ioc 0 X).filter (fun y => Nat.lcm d e ∣ y), roughWeight S w y
  let M := (X : ℝ) * sieveDensity S w
  have hstep (d e : ℕ) (hd : d ∈ D) (he : e ∈ D) :
      |F d e - M * K d e| ≤ progressionError S w X (Nat.lcm d e) J := by
    have hsq := squarefree_lcm (hD d hd) (hD e he)
    have h := weighted_progression_bonferroni S w hS hw X (Nat.lcm d e) J
      (Nat.pos_of_ne_zero hsq.ne_zero)
    dsimp only at h
    rw [progression_main_density S w hS (fun p hp => (hw p hp).2) _ _ hsq] at h
    exact h
  rw [weighted_cutoff_square_expand]
  change |(∑ d ∈ D, ∑ e ∈ D, v d * v e * F d e) -
    M * ∑ d ∈ D, ∑ e ∈ D, v d * v e * K d e| ≤ _
  simp_rw [mul_sum, ← sum_sub_distrib, show ∀ d e : ℕ,
      v d * v e * F d e - M * (v d * v e * K d e) = (v d * v e) * (F d e - M * K d e) by
        intro d e
        ring]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d hd => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun e he => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hstep d e hd he) (abs_nonneg _)

end

end B33CopiedB22RoughMoment

end

end
