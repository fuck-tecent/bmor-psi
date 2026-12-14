import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart5A

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/

section
/-! A uniform finite set of units relates all balanced generators of the same ideal. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem height_mul (a b : 𝓞 E) : height (a*b) ≤ height a * height b := by
  obtain ⟨w,e⟩ := height_at (a*b)
  rw [e]
  change w ((a:E)*(b:E)) ≤ _
  rw [place_mul]
  exact mul_le_mul (le_height a w) (le_height b w) (place_nn _ _) (height_nn _)

theorem unit_low (u : (𝓞 E)ˣ) : floorAbs u.val ≤ 1 := by
  obtain ⟨w,h⟩ := height_at (u⁻¹).val
  have le := unit_high u⁻¹
  rw [h] at le
  apply (floor_le u.val w).trans
  apply le_trans (le_mul_of_one_le_right (place_nn w (u.val:E)) le)
  rw [← place_mul,← NumberField.Units.coe_mul,mul_inv_cancel]
  exact le_of_eq (show w (1:E) = 1 from map_one w.val)

theorem unit_le_low (u : (𝓞 E)ˣ) (a : 𝓞 E) : floorAbs (u.val*a) ≤ height a := by
  obtain ⟨w,e⟩ := floor_at u.val
  have le := unit_low u
  rw [e] at le
  apply (floor_le _ w).trans
  change w ((u.val:E)*(a:E)) ≤ _
  rw [place_mul]
  exact (mul_le_of_le_one_left (place_nn _ _) le).trans (le_height _ _)

theorem high_unit (u : (𝓞 E)ˣ) (a : 𝓞 E) : height u.val * floorAbs a ≤ height (u.val*a) := by
  obtain ⟨w,e⟩ := height_at u.val
  apply le_trans _ (le_height _ w)
  change _ ≤ w ((u.val:E)*(a:E))
  rw [place_mul,e]
  exact mul_le_mul_of_nonneg_left (floor_le _ _) (place_nn _ _)

theorem bounded_units (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (K : ℝ) :
    {u : (𝓞 E)ˣ | height u.val ≤ K}.Finite := by
  have h := (Embeddings.finite_of_norm_le E ℂ K).preimage
    (NumberField.Units.coe_injective E).injOn
  apply h.subset
  exact fun u hu => ⟨u.val.property,fun φ => (le_height u.val (InfinitePlace.mk φ)).trans hu⟩

structure Cutoff (E : Type) [Field E] [NumberField E] where
  K : ℝ
  large : 1 ≤ K
  cover : ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ, 2 * height (u.val*a) ≤ K * floorAbs (u.val*a)

theorem cutoff_exists (E : Type) [Field E] [NumberField E] [IsTotallyReal E] : Nonempty (Cutoff E) := by
  obtain ⟨C,hC,h⟩ := balanced_exists E
  refine ⟨2*C,by linarith,fun a na => ?_⟩
  obtain ⟨u,e⟩ := h a na
  exact ⟨u,by rw [mul_assoc]; linarith⟩

namespace Cutoff
variable (c : Cutoff E)
theorem kp : 0 < c.K := zero_lt_one.trans_le c.large

def bump (a : 𝓞 E) := max 0 (c.K * floorAbs a - height a)

theorem bump_nn (a : 𝓞 E) : 0 ≤ c.bump a := le_max_left _ _

theorem bump_bal {a : 𝓞 E} (h : c.bump a ≠ 0) : height a < c.K * floorAbs a := by
  by_contra! bad
  exact h (max_eq_left (sub_nonpos.mpr bad))

theorem height_bound {a : 𝓞 E} {u : (𝓞 E)ˣ} (h : c.bump a ≠ 0) (g : c.bump (u.val*a) ≠ 0) :
    height u.val ≤ c.K ^ 2 := by
  have b := c.bump_bal h
  have p : 0 < floorAbs a := pos_of_mul_pos_right ((height_nn _).trans_lt b) c.kp.le
  apply le_of_mul_le_mul_right _ p
  rw [sq,mul_assoc]
  exact (high_unit u a).trans ((c.bump_bal g).le.trans (mul_le_mul_of_nonneg_left
    ((unit_le_low u a).trans b.le) c.kp.le))
end Cutoff

end SawinTower.Factor

end
end

section
/-! A finite sum on each orbit normalizes the weights to total one. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

def near : Finset (𝓞 E)ˣ := (bounded_units E (c.K^2)).toFinset

theorem mem_near {u : (𝓞 E)ˣ} : u ∈ c.near ↔ height u.val ≤ c.K^2 := by
  simp [near]

theorem zero_bump : c.bump 0 = 0 := by
  have a : height (0 : 𝓞 E) = 0 := by obtain ⟨w,h⟩ := height_at (0:𝓞 E); rw [h]; exact map_zero w.val
  have b := (floor_nn (0:𝓞 E)).antisymm ((floor_height _).trans a.le)
  simp [bump,a,← b]

theorem orbit_pos {a : 𝓞 E} (na : a ≠ 0) :
    ∃ v : (𝓞 E)ˣ, floorAbs a ≤ c.bump (v.val*a) := by
  obtain ⟨v,h⟩ := c.cover a na
  refine ⟨v,le_trans ?_ (le_max_right _ _)⟩
  have t := (le_mul_of_one_le_left (floor_nn a) (unit_high v)).trans (high_unit v a)
  linarith

theorem off_near {a : 𝓞 E} (ha : c.bump a ≠ 0) (u : (𝓞 E)ˣ) (hu : u ∉ c.near) :
    c.bump (u.val*a) = 0 := by
  by_contra h
  exact hu (c.mem_near.mpr (c.height_bound ha h))

theorem orbit_sum (a : 𝓞 E) : Summable (fun u : (𝓞 E)ˣ => c.bump (u.val*a)) := by
  by_cases na : a = 0
  · subst a; simp [zero_bump]
  obtain ⟨v,hv⟩ := c.orbit_pos na
  have nz := ((floor_pos na).trans_le hv).ne'
  apply (Equiv.mulRight v).summable_iff.mp
  exact summable_of_ne_finset_zero (s:=c.near) fun u hu => by
    change c.bump ((u*v).val*a) = 0
    rw [Units.val_mul,mul_assoc]
    exact c.off_near nz u hu

def total (a : 𝓞 E) := ∑' u : (𝓞 E)ˣ, c.bump (u.val*a)
def share (a : 𝓞 E) := c.bump a / c.total a

theorem floor_total {a : 𝓞 E} (na : a ≠ 0) : floorAbs a ≤ c.total a := by
  obtain ⟨v,h⟩ := c.orbit_pos na
  exact h.trans ((c.orbit_sum a).le_tsum v fun _ _ => c.bump_nn _)

theorem total_pos {a : 𝓞 E} (na : a ≠ 0) : 0 < c.total a :=
  (floor_pos na).trans_le (c.floor_total na)

theorem total_unit (a : 𝓞 E) (v : (𝓞 E)ˣ) : c.total (v.val*a) = c.total a := by
  simpa only [total,Equiv.coe_mulRight,Units.val_mul,mul_assoc] using
    (Equiv.mulRight v).tsum_eq (fun u : (𝓞 E)ˣ => c.bump (u.val*a))

theorem share_sum {a : 𝓞 E} (na : a ≠ 0) :
    ∑' u : (𝓞 E)ˣ, c.share (u.val*a) = 1 := by
  simp_rw [share,total_unit]
  rw [tsum_div_const]
  exact div_self (c.total_pos na).ne'

theorem share_nn (a : 𝓞 E) : 0 ≤ c.share a :=
  div_nonneg (c.bump_nn a) (tsum_nonneg fun _ => c.bump_nn _)

theorem share_le (a : 𝓞 E) : c.share a ≤ 1 := by
  by_cases h : a = 0
  · simp [share,h,zero_bump]
  apply (div_le_one (c.total_pos h)).mpr
  simpa only [total,Units.val_one,one_mul] using (c.orbit_sum a).le_tsum 1 (fun _ _ => c.bump_nn _)

theorem share_total (a : 𝓞 E) : c.share a * c.total a = c.bump a := by
  by_cases h : a = 0
  · simp [share,h,zero_bump]
  exact div_mul_cancel₀ _ (c.total_pos h).ne'

end Cutoff

end SawinTower.Factor

end
end

section
/-! The unit partition varies slowly under translation by a fixed element. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem height_neg (a : 𝓞 E) : height (-a) = height a := by
  simp only [height,show ((-a : 𝓞 E):E) = -(a:E) from rfl,place_neg]

theorem height_sub_comm (a b : 𝓞 E) : height (a-b) = height (b-a) := by
  rw [← height_neg,neg_sub]

theorem place_change (a b : 𝓞 E) (w : InfinitePlace E) :
    w (a:E) ≤ w (b:E) + height (a-b) := by
  have e : (a:E) = (b:E) + ((a-b:𝓞 E):E) := by
    change (a:E) = (b:E) + ((a:E)-(b:E)); ring
  exact (congrArg (fun x : E => w x) e).le.trans
    ((place_tri w _ _).trans (add_le_add le_rfl (le_height _ w)))

theorem floor_change (a b : 𝓞 E) : floorAbs a ≤ floorAbs b + height (a-b) := by
  obtain ⟨w,h⟩ := floor_at b
  rw [h]
  exact (floor_le a w).trans (place_change a b w)

theorem height_change (a b : 𝓞 E) : height a ≤ height b + height (a-b) := by
  obtain ⟨w,h⟩ := height_at a
  rw [h]
  exact (place_change a b w).trans (add_le_add (le_height b w) le_rfl)

namespace Cutoff
variable (c : Cutoff E)

theorem bump_change (a b : 𝓞 E) :
    c.bump a - c.bump b ≤ (c.K + 1) * height (a-b) := by
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (mul_nonneg (by linarith [c.kp]) (height_nn _)) (c.bump_nn _)
  have e := height_change b a
  rw [height_sub_comm b a] at e
  have h := mul_le_mul_of_nonneg_left (floor_change a b) c.kp.le
  have t : c.K * floorAbs b - height b ≤ c.bump b := le_max_right _ _
  linarith

def coeff := (c.K+1) * c.K^2 * c.near.card

theorem coeff_nn : 0 ≤ c.coeff := by
  have := c.kp
  unfold coeff; positivity

theorem total_change (a b : 𝓞 E) (h : c.bump b ≠ 0) :
    c.total b - c.total a ≤ c.coeff * height (a-b) := by
  have ta := (c.orbit_sum a).sum_le_tsum c.near (fun _ _ => c.bump_nn _)
  unfold total
  rw [tsum_eq_sum (c.off_near h)]
  apply (sub_le_sub_left ta _).trans
  rw [← Finset.sum_sub_distrib]
  have t (u : (𝓞 E)ˣ) (hu : u ∈ c.near) :
      c.bump (u.val*b) - c.bump (u.val*a) ≤ (c.K+1) * (c.K^2 * height (a-b)) := by
    apply (c.bump_change _ _).trans
    rw [← mul_sub,height_sub_comm a b]
    exact mul_le_mul_of_nonneg_left ((height_mul _ _).trans
      (mul_le_mul_of_nonneg_right (c.mem_near.mp hu) (height_nn _))) (by linarith [c.kp])
  apply (Finset.sum_le_card_nsmul _ _ _ t).trans
  rw [nsmul_eq_mul,coeff]
  exact le_of_eq (by ring)

theorem share_change (a b : 𝓞 E) :
    (c.share a - c.share b) * floorAbs a ≤ (c.K+1+c.coeff) * height (a-b) := by
  have nn := height_nn (a-b)
  have kk := c.kp
  have cn := c.coeff_nn
  by_cases le : c.share a ≤ c.share b
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (floor_nn a)).trans (by positivity)
  have na : a ≠ 0 := by
    intro h
    apply le
    simpa [h,share,zero_bump] using c.share_nn b
  apply (mul_le_mul_of_nonneg_left (c.floor_total na) (sub_nonneg.mpr (le_of_not_ge le))).trans
  have sub : c.share b * (c.total b - c.total a) ≤ c.coeff * height (a-b) := by
    by_cases hb : c.bump b = 0
    · rw [share,hb,zero_div,zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left (c.total_change a b hb) (c.share_nn b)).trans
      (mul_le_of_le_one_left (by positivity) (c.share_le b))
  linarith [c.share_total a,c.share_total b,c.bump_change a b]

end Cutoff
end SawinTower.Factor

end
end

section
/-! Control the change in inverse powers of the norm by a Bernoulli inequality. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem inv_bernoulli {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 - n*x ≤ ((1+x)⁻¹)^n := by
  have p : 0 < 1+x := by linarith
  have h : 1-x ≤ (1+x)⁻¹ := by rw [← one_div,le_div_iff₀ p]; nlinarith [sq_nonneg x]
  have t := one_add_mul_le_pow (show -2 ≤ (1+x)⁻¹ - 1 by linarith [inv_pos.mpr p]) n
  rw [show 1+((1+x)⁻¹-1) = (1+x)⁻¹ by ring] at t
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]) t

theorem mass_change (a b : 𝓞 E) (na : a ≠ 0) :
    mass b ≤ mass a * (1 + height (a-b) / floorAbs a) ^ finrank ℚ E := by
  have p := floor_pos na
  have nn := height_nn (a-b)
  rw [mass_eq,mass_eq,← real_place_card E,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => place_nn _ _)
  intro w _
  have h := place_change b a w
  rw [height_sub_comm b a] at h
  rw [mul_add,mul_one]
  apply h.trans
  apply add_le_add le_rfl
  rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
  exact mul_le_mul_of_nonneg_right (floor_le _ w) nn

theorem mass_decay {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) {a b : 𝓞 E} (na : a ≠ 0) (nb : b ≠ 0) :
    (mass a)^(-s) - (mass b)^(-s) ≤
      (mass a)^(-s) * ((2 * finrank ℚ E : ℕ) * (height (a-b) / floorAbs a)) := by
  let x := height (a-b) / floorAbs a
  have nx : 0 ≤ x := div_nonneg (height_nn _) (floor_nn _)
  have p : 0 < 1 + x := by linarith
  have pa := (zero_lt_one.trans_le (mass_one na) : 0 < mass a)
  have pb := (zero_lt_one.trans_le (mass_one nb) : 0 < mass b)
  have low := Real.rpow_le_rpow_of_nonpos pb (mass_change a b na) (show -s ≤ 0 by linarith)
  rw [Real.mul_rpow pa.le (by positivity),← Real.rpow_natCast_mul (by positivity)] at low
  have t : ((1+x)⁻¹) ^ (2 * finrank ℚ E) ≤ (1+x) ^ ((finrank ℚ E:ℝ) * -s) := by
    rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg p.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) (finrank ℚ E))]
  have u := (mul_le_mul_of_nonneg_left ((inv_bernoulli nx _).trans t)
    (Real.rpow_pos_of_pos pa (-s)).le).trans low
  change _ ≤ mass a ^ (-s) * ((2 * finrank ℚ E : ℕ) * x)
  linarith

end SawinTower.Factor

end
end

section
/-! One-sided translation errors are dominated by a fixed summable exponent. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

def exponent (E : Type) [Field E] [NumberField E] : ℝ := 1 + (finrank ℚ E:ℝ)⁻¹

theorem exponent_gt (E : Type) [Field E] [NumberField E] : 1 < exponent E := by
  have h : 0 < finrank ℚ E := finrank_pos
  unfold exponent
  exact lt_add_of_pos_right _ (by positivity)

def weighted (s : ℝ) (a : 𝓞 E) := c.share a * (mass a)^(-s)
def major (s : ℝ) (a : 𝓞 E) := if c.bump a = 0 then 0 else (mass a)^(-s)
def slope := (c.K+1+c.coeff + (↑(2 * finrank ℚ E : ℕ):ℝ)) * c.K

theorem slope_nn : 0 ≤ c.slope := by
  have := c.kp
  have := c.coeff_nn
  unfold slope; positivity

theorem major_nn (s : ℝ) (a : 𝓞 E) : 0 ≤ c.major s a := by
  unfold major
  split
  · exact le_rfl
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem weighted_nn (s : ℝ) (a : 𝓞 E) : 0 ≤ c.weighted s a :=
  mul_nonneg (c.share_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weighted_le (s : ℝ) (a : 𝓞 E) : c.weighted s a ≤ c.major s a := by
  unfold weighted major
  split
  · next h => simp [share,h]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.share_le a)

theorem major_shift {s : ℝ} (hs : 1 ≤ s) {a : 𝓞 E} (ha : c.bump a ≠ 0) :
    (mass a)^(-s) / floorAbs a ≤ c.K * c.major (exponent E) a := by
  have na : a ≠ 0 := fun h => ha (h ▸ c.zero_bump)
  have pa := zero_lt_one.trans_le (mass_one na)
  have d : 0 < (finrank ℚ E:ℝ) := Nat.cast_pos.mpr finrank_pos
  have e : (mass a)^((finrank ℚ E:ℝ)⁻¹) ≤ c.K * floorAbs a := by
    apply le_trans _ (c.bump_bal ha).le
    rw [Real.rpow_inv_le_iff_of_pos pa.le (height_nn _) d,Real.rpow_natCast]
    exact mass_hi a
  rw [major,if_neg ha,div_le_iff₀ (floor_pos na)]
  calc
    _ ≤ (mass a)^(-(exponent E)) * (mass a)^((finrank ℚ E:ℝ)⁻¹) := by
      rw [← Real.rpow_add pa]
      exact Real.rpow_le_rpow_of_exponent_le (mass_one na) (by unfold exponent; linarith)
    _ ≤ _ := by
      rw [mul_comm c.K,mul_assoc]
      exact mul_le_mul_of_nonneg_left e (Real.rpow_pos_of_pos pa _).le

theorem weighted_shift {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (a b : 𝓞 E) :
    c.weighted s a - c.weighted s b ≤ c.slope * height (a-b) * c.major (exponent E) a := by
  have z := c.major_nn (exponent E) a
  have t := height_nn (a-b)
  have l := c.slope_nn
  by_cases h : c.bump a = 0
  · have q : c.weighted s a = 0 := by simp [weighted,share,h]
    rw [q]
    exact (sub_nonpos.mpr (c.weighted_nn s b)).trans (by positivity)
  have na : a ≠ 0 := by rintro rfl; exact h c.zero_bump
  have p := floor_pos na
  have m := Real.rpow_pos_of_pos (zero_lt_one.trans_le (mass_one na)) (-s)
  have u := (le_div_iff₀ p).mpr (c.share_change a b)
  have v : c.share b * ((mass a)^(-s)-(mass b)^(-s)) ≤
      (mass a)^(-s) * ((2 * finrank ℚ E : ℕ) * (height (a-b) / floorAbs a)) := by
    by_cases nb : b = 0
    · subst b; rw [share,zero_bump,zero_div,zero_mul]; positivity
    exact (mul_le_mul_of_nonneg_left (mass_decay hs hs' na nb) (c.share_nn b)).trans
      (mul_le_of_le_one_left (by positivity) (c.share_le b))
  let A := c.K+1+c.coeff + (↑(2 * finrank ℚ E : ℕ):ℝ)
  have nn : 0 ≤ A := by unfold A; linarith [c.kp,c.coeff_nn, Nat.cast_nonneg (α:=ℝ) (2 * finrank ℚ E)]
  calc
    _ ≤ A * height (a-b) * ((mass a)^(-s) / floorAbs a) := by
      unfold weighted A
      linear_combination (mass a)^(-s) * u + v
    _ ≤ A * height (a-b) * (c.K * c.major (exponent E) a) :=
      mul_le_mul_of_nonneg_left (c.major_shift hs h) (mul_nonneg nn t)
    _ = _ := by unfold slope A; ring

end Cutoff

end SawinTower.Factor

end
end

section
/-! Regroup functions supported on nonzero generators into principal ideal fibers. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def generated (a : 𝓞 E) : NI E :=
  if ha : a = 0 then 1 else ⟨Ideal.span {a},mem_nonZeroDivisors_of_ne_zero (span_nz ha)⟩

theorem generated_val {a : 𝓞 E} (na : a ≠ 0) : (generated a).val = Ideal.span {a} := by
  simp [generated,na]

theorem generated_mk (a : 𝓞 E) : ClassGroup.mk0 (generated a) = 1 := by
  by_cases h : a = 0
  · simp [generated,h]
  exact (ClassGroup.mk0_eq_one_iff (generated a).property).mpr ⟨a,generated_val h⟩

theorem gen_wt {a : 𝓞 E} (na : a ≠ 0) (s : ℝ) : wt s (generated a) = (mass a)^(-s) := by
  rw [wt,generated_val na,mass]

theorem gen_unit {a : 𝓞 E} (na : a ≠ 0) (u : (𝓞 E)ˣ) : generated (u.val*a) = generated a := by
  apply Subtype.ext
  rw [generated_val (mul_ne_zero u.ne_zero na),generated_val na,mul_comm,
    Ideal.span_singleton_mul_right_unit u.isUnit]

theorem gen_sum {I : NI E} {a : 𝓞 E} (na : a ≠ 0) (e : generated a = I)
    (f : 𝓞 E → ℝ) (z : f 0 = 0) {v : ℝ} :
    HasSum (fun y : {x // generated x = I} => f y.val) v ↔
      HasSum (fun u : (𝓞 E)ˣ => f (u.val*a)) v := by
  let j (u : (𝓞 E)ˣ) : {x // generated x = I} := ⟨u.val*a,(gen_unit na u).trans e⟩
  have inj : Function.Injective j := fun _ _ h =>
    Units.ext (mul_right_cancel₀ na (congrArg (fun x : {x // generated x = I} => x.val) h))
  refine (inj.hasSum_iff (f:=fun x => f x.val) ?_).symm
  rintro ⟨x,hx⟩ h
  by_cases nx : x = 0
  · exact nx.symm ▸ z
  have t := congrArg Subtype.val (e.trans hx.symm)
  rw [generated_val na,generated_val nx,Ideal.span_singleton_eq_span_singleton] at t
  obtain ⟨u,hu⟩ := t
  exact (h ⟨u,Subtype.ext ((mul_comm _ _).trans hu)⟩).elim

namespace Cutoff
variable (c : Cutoff E)

theorem zero_major (s : ℝ) : c.major s 0 = 0 := by simp [major,zero_bump]
theorem zero_weighted (s : ℝ) : c.weighted s 0 = 0 := by simp [weighted,share,zero_bump]

theorem major_fiber (s : ℝ) (I : NI E) :
    ∃ v : ℝ, HasSum (fun y : {x // generated x = I} => c.major s y.val) v ∧
      v ≤ (c.near.card : ℝ) * wt s I := by
  by_cases ex : ∃ a, generated a = I ∧ c.bump a ≠ 0
  · obtain ⟨a,e,ha⟩ := ex
    have na : a ≠ 0 := by rintro rfl; exact ha c.zero_bump
    refine ⟨∑ u ∈ c.near, c.major s (u.val*a), (gen_sum na e _ (c.zero_major s)).mpr ?_,?_⟩
    · exact hasSum_sum_of_ne_finset_zero (fun u hu => by simp [major,c.off_near ha u hu])
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro u _
    rw [← e,← gen_unit na u,gen_wt (mul_ne_zero u.ne_zero na),major]
    split <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have z : (fun y : {x // generated x = I} => c.major s y.val) = fun _ => 0 := by
    funext y
    exact if_pos (by by_contra h; exact ex ⟨_,y.property,h⟩)
  rw [z]
  exact ⟨0,hasSum_zero,mul_nonneg (Nat.cast_nonneg _) (wt_pos _ _).le⟩

theorem summable_major {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : Summable (c.major s) := by
  choose v hv le using c.major_fiber s
  apply (summable_fibers generated (c.major_nn s)).mpr
  refine ⟨fun i => (hv i).summable,?_⟩
  simp_rw [(hv _).tsum_eq]
  exact Summable.of_nonneg_of_le (fun i => (hv i).tsum_eq ▸ tsum_nonneg (fun x => c.major_nn _ _))
    le (h.mul_left _)

end Cutoff
end SawinTower.Factor

end
end

section
/-! Summing weighted generators in one ideal computes a restricted zeta function. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def partZ (C : Cl E) (s : ℝ) := ∑' I : NI E, if ClassGroup.mk0 I = C then wt s I else 0

theorem partZ_sum (C : Cl E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable fun I : NI E => if ClassGroup.mk0 I = C then wt s I else 0 := by
  apply Summable.of_nonneg_of_le _ _ h <;> intro I <;> split <;> first | exact (wt_pos s I).le | exact le_rfl

theorem partZ_pos (C : Cl E) (s : ℝ) : 0 ≤ partZ C s :=
  tsum_nonneg fun I => by split <;> first | exact (wt_pos s I).le | exact le_rfl

theorem partZ_le (C : Cl E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : partZ C s ≤ Z E s := by
  exact (partZ_sum C h).tsum_le_tsum (fun I => by split <;> first | exact le_rfl | exact (wt_pos _ _).le) h

theorem partZ_scale (J : NI E) (s : ℝ) :
    (∑' I : NI E, if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0) =
      wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  let f (I : NI E) := if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0
  have inj : Function.Injective (fun I : NI E => J*I) := fun _ _ h => mul_left_cancel h
  have supp : Function.support f ⊆ Set.range (fun I : NI E => J*I) := by
    intro I h
    by_cases d : J.val ∣ I.val
    · obtain ⟨A,hA⟩ := d
      have na : A ≠ 0 := by intro z; apply nonZeroDivisors.ne_zero I.property; rw [hA,z,mul_zero]
      exact ⟨⟨A,mem_nonZeroDivisors_of_ne_zero na⟩,Subtype.ext hA.symm⟩
    exact (h (by simp [f,d])).elim
  rw [← inj.tsum_eq supp,partZ,← tsum_mul_left]
  apply tsum_congr
  intro I
  have d : J.val ∣ (J*I).val := dvd_mul_right _ _
  have e : ClassGroup.mk0 (J*I) = 1 ↔ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := by
    rw [map_mul,mul_eq_one_iff_eq_inv']
  simp only [f,e,d,and_true,wt_mul,mul_ite,mul_zero]

namespace Cutoff
variable (c : Cutoff E)

theorem weighted_sum {s : ℝ} (h : Summable (wt s : NI E → ℝ)) : Summable (c.weighted s) :=
  Summable.of_nonneg_of_le (c.weighted_nn s) (c.weighted_le s) (c.summable_major h)

def inIdeal (J : NI E) (s : ℝ) (a : 𝓞 E) := if a ∈ J.val then c.weighted s a else 0

theorem ideal_sum (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (c.inIdeal J s) := by
  apply Summable.of_nonneg_of_le _ _ (c.weighted_sum h) <;> intro a <;>
    unfold inIdeal <;> split <;> first | exact le_rfl | exact c.weighted_nn _ _

theorem weighted_fiber (J I : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    (∑' a : {x // generated x = I}, c.inIdeal J s a.val) =
      if ClassGroup.mk0 I = 1 ∧ J.val ∣ I.val then wt s I else 0 := by
  split
  · next e =>
    obtain ⟨a,na,eq⟩ := principal_rep I e.1
    have gen : generated a = I := Subtype.ext ((generated_val na).trans eq)
    have sum := (c.ideal_sum J h).comp_injective
      (Subtype.val_injective (p:=fun x => generated x = I))
    apply HasSum.tsum_eq
    apply (gen_sum na gen _ (by simp [inIdeal,zero_weighted])).mpr
    have each (u : (𝓞 E)ˣ) : c.inIdeal J s (u.val*a) = c.share (u.val*a)*wt s I := by
      have g := (gen_unit na u).trans gen
      have n := mul_ne_zero u.ne_zero na
      have mem : u.val*a ∈ J.val := by
        rw [← span_singleton_le_iff_mem,← generated_val n,g]
        exact Ideal.dvd_iff_le.mp e.2
      rw [inIdeal,if_pos mem,weighted,← gen_wt n,g]
    have t := (gen_sum na gen _ (by simp [inIdeal,zero_weighted])).mp sum.hasSum
    have u := t.summable
    have val : (∑' u : (𝓞 E)ˣ, c.inIdeal J s (u.val*a)) = wt s I := by
      simp_rw [each]; rw [tsum_mul_right,c.share_sum na,one_mul]
    exact val ▸ u.hasSum
  · next e =>
    refine (tsum_congr (g:=fun _ => (0:ℝ)) ?_).trans tsum_zero
    rintro ⟨a,g⟩
    change c.inIdeal J s a = 0
    by_cases na : a = 0
    · simp [na,inIdeal,zero_weighted]
    apply if_neg
    intro mem
    apply e
    rw [← g,generated_mk,generated_val na]
    exact ⟨rfl,Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr mem)⟩

theorem ideal_identity (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    (∑' a, c.inIdeal J s a) = wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  rw [sum_fibers generated (c.ideal_sum J h),← partZ_scale]
  exact tsum_congr fun I => c.weighted_fiber J I h

end Cutoff
end SawinTower.Factor

end
end

section
/-! Translates of one ideal have uniformly bounded differences of weighted sums. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

namespace Cutoff
variable (c : Cutoff E)

theorem error_sum : Summable (c.major (exponent E)) := by
  have near : ∀ᶠ s in 𝓝[>] (1:ℝ), s < exponent E := nhdsWithin_le_nhds (gt_mem_nhds (exponent_gt E))
  obtain ⟨s,h,he⟩ := ((wt_eventual E).and near).exists
  apply c.summable_major
  refine Summable.of_nonneg_of_le (fun i => (wt_pos _ i).le) ?_ h
  intro i
  have gt : 1 ≤ (absNorm i.val:ℝ) := by exact_mod_cast (absNorm_pos_of_nonZeroDivisors i : 1 ≤ _)
  exact Real.rpow_le_rpow_of_exponent_le gt (neg_le_neg he.le)

def cosetW (J : NI E) (r : (𝓞 E) ⧸ J.val) (s : ℝ) (a : 𝓞 E) :=
  if Ideal.Quotient.mk J.val a = r then c.weighted s a else 0
def sliceZ (J : NI E) (r : (𝓞 E) ⧸ J.val) (s : ℝ) := ∑' a, c.cosetW J r s a

theorem coset_sum (J : NI E) (r : (𝓞 E) ⧸ J.val) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (c.cosetW J r s) := by
  apply Summable.of_nonneg_of_le _ _ (c.weighted_sum h) <;> intro a <;>
    unfold cosetW <;> split <;> first | exact le_rfl | exact c.weighted_nn _ _

theorem slice_zero (J : NI E) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    c.sliceZ J 0 s = wt s J * partZ (ClassGroup.mk0 J)⁻¹ s := by
  simpa only [sliceZ,cosetW,Ideal.Quotient.eq_zero_iff_mem,inIdeal] using c.ideal_identity J h

theorem slice_change (J : NI E) (r t : (𝓞 E) ⧸ J.val) (z : 𝓞 E) (hz : Ideal.Quotient.mk J.val z = r-t)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (h : Summable (wt s : NI E → ℝ)) :
    c.sliceZ J r s - c.sliceZ J t s ≤ c.slope * height z * ∑' a, c.major (exponent E) a := by
  let f := Equiv.addRight z
  have a := (c.coset_sum J r h).comp_injective f.injective
  have b := (c.error_sum.comp_injective f.injective).mul_left (c.slope * height z)
  unfold sliceZ
  rw [← f.tsum_eq (c.cosetW J r s),← f.tsum_eq (c.major (exponent E)),← tsum_mul_left]
  change (∑' x, (c.cosetW J r s ∘ f) x) - _ ≤ _
  rw [← a.tsum_sub (c.coset_sum J t h)]
  apply (a.sub (c.coset_sum J t h)).tsum_le_tsum _ b
  intro x
  have e : Ideal.Quotient.mk J.val (x+z) = r ↔ Ideal.Quotient.mk J.val x = t := by
    rw [map_add,hz]; constructor <;> intro eq <;> linear_combination eq
  change c.cosetW J r s (x+z) - c.cosetW J t s x ≤ c.slope * height z * c.major (exponent E) (x+z)
  unfold cosetW
  by_cases eq : Ideal.Quotient.mk J.val x = t
  · rw [if_pos (e.mpr eq),if_pos eq]
    simpa only [add_sub_cancel_left] using c.weighted_shift hs hs' (x+z) x
  rw [if_neg (mt e.mp eq),if_neg eq,sub_zero]
  exact mul_nonneg (mul_nonneg c.slope_nn (height_nn _)) (c.major_nn _ _)

theorem slice_bounded (J : NI E) (r : (𝓞 E) ⧸ J.val) :
    BoundedAtOne (fun s => c.sliceZ J r s - c.sliceZ J 0 s) := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (I:=J.val) r
  refine ⟨c.slope * height z * ∑' a, c.major (exponent E) a,?_⟩
  filter_upwards [wt_eventual E,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with s h lo hi
  have a : 1 ≤ s := le_of_lt lo
  have b : s ≤ 2 := le_of_lt hi
  rw [abs_sub_le_iff]
  refine ⟨c.slice_change J r 0 z (by simp [hz]) a b h,?_⟩
  simpa only [height_neg] using c.slice_change J 0 r (-z) (by simp [hz]) a b h

end Cutoff

end SawinTower.Factor

end
end

section
/-! All restricted zeta functions have the same singular part. First compare after rescaling by the norm of the modulus. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

theorem BoundedAtOne.sum {X : Type} [Fintype X] (f : X → ℝ → ℝ)
    (h : ∀ x, BoundedAtOne (f x)) : BoundedAtOne fun s => ∑ x, f x s := by
  unfold BoundedAtOne at h
  choose C hc using h
  refine ⟨∑ x, C x,?_⟩
  filter_upwards [Filter.eventually_all.mpr hc] with s hs
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hs x)

theorem BoundedAtOne.congr {f g : ℝ → ℝ} (hf : BoundedAtOne f) (e : ∀ᶠ s in 𝓝[>] (1:ℝ), f s = g s) :
    BoundedAtOne g := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨A,?_⟩
  filter_upwards [hA,e] with s h t
  exact t ▸ h

theorem BoundedAtOne.sub {f g : ℝ → ℝ} (hf : BoundedAtOne f) (hg : BoundedAtOne g) :
    BoundedAtOne fun s => f s - g s := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with s h t
  exact (abs_sub _ _).trans (add_le_add h t)

theorem bounded_const (a : ℝ) : BoundedAtOne fun _ => a := ⟨|a|,Eventually.of_forall fun _ => le_rfl⟩

namespace Cutoff
variable (c : Cutoff E)

theorem total_weighted {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    ∑' a, c.weighted s a = partZ (1 : Cl E) s := by
  simpa [inIdeal] using c.ideal_identity 1 h

theorem scaled_class (c : Cutoff E) (J : NI E) :
    BoundedAtOne fun s => partZ (1 : Cl E) s -
      (absNorm J.val:ℝ)^(1-s) * partZ (ClassGroup.mk0 J)⁻¹ s := by
  have card : Nat.card (𝓞 E ⧸ J.val) = absNorm J.val := (Ideal.absNorm_eq_natCard J.val).symm
  let : Finite (𝓞 E ⧸ J.val) := Nat.finite_of_card_ne_zero (card ▸ absNorm_ne_zero_of_nonZeroDivisors J)
  let : Fintype (𝓞 E ⧸ J.val) := Fintype.ofFinite _
  have aux := BoundedAtOne.sum (fun r s => c.sliceZ J r s - c.sliceZ J 0 s) (c.slice_bounded J)
  apply aux.congr
  filter_upwards [wt_eventual E] with s h
  have e : ∑ r, c.sliceZ J r s = partZ (1:Cl E) s := by
    unfold sliceZ
    rw [← Summable.tsum_finsetSum (f:=fun r => c.cosetW J r s) (fun r _ => c.coset_sum J r h),
      ← c.total_weighted h]
    exact tsum_congr fun a => by simp [cosetW]
  rw [Finset.sum_sub_distrib,e,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,card,nsmul_eq_mul,
    c.slice_zero J h,wt,Real.rpow_sub (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)),
    Real.rpow_one,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,mul_assoc]

end Cutoff
end SawinTower.Factor

end
end

section
/-! Cancel the common pole of the restricted zeta functions. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]
theorem remove_scaling (C : Cl E) {M : ℝ} (m : 1 ≤ M) :
    BoundedAtOne fun s => partZ C s - M^(1-s)*partZ C s := by
  refine ⟨Real.log M * (dedekindZeta_residue E + 1),?_⟩
  filter_upwards [wt_eventual E,self_mem_nhdsWithin,(Z_limit E).eventually
    (gt_mem_nhds (show dedekindZeta_residue E < dedekindZeta_residue E + 1 by linarith))] with s h hs hu
  have h1 : 1 ≤ s := le_of_lt hs
  have h2 : (s-1)*Z E s ≤ dedekindZeta_residue E + 1 := le_of_lt hu
  have a := Real.rpow_le_rpow_of_exponent_le m (show 1-s ≤ 0 by linarith)
  rw [Real.rpow_zero] at a
  have p := sub_nonneg.mpr a
  have q : 1 - M^(1-s) ≤ Real.log M * (s-1) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le m)]
    linarith [Real.add_one_le_exp (Real.log M*(1-s))]
  rw [show partZ C s - M^(1-s)*partZ C s = (1-M^(1-s))*partZ C s by ring,
    abs_of_nonneg (mul_nonneg p (partZ_pos C s))]
  apply (mul_le_mul_of_nonneg_left (partZ_le C h) p).trans
  apply (mul_le_mul_of_nonneg_right q ((partZ_pos C s).trans (partZ_le C h))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Real.log_nonneg m)

theorem class_diff (C : Cl E) : BoundedAtOne fun s => partZ (1:Cl E) s - partZ C s := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨c⟩ := cutoff_exists E
  have a := c.scaled_class J
  rw [hJ,inv_inv] at a
  have m : 1 ≤ (absNorm J.val:ℝ) := by exact_mod_cast (absNorm_pos_of_nonZeroDivisors J : 1 ≤ _)
  apply (a.sub (remove_scaling C m)).congr
  exact Eventually.of_forall fun s => by ring

theorem char_sum_zero [Fintype (Cl E)] (χ : Cl E →* ℝ) (ne : χ ≠ 1) :
    ∑ x, χ x = 0 := by
  obtain ⟨g,ng⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! a
    exact ne (MonoidHom.ext a)
  have e := Equiv.sum_comp (Equiv.mulLeft g) χ
  simp only [Equiv.coe_mulLeft,map_mul,← Finset.mul_sum] at e
  exact (mul_eq_zero.mp (show (χ g-1)*(∑ x,χ x)=0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr ng)

theorem expand_classL [Fintype (Cl E)] (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    classL χ s = ∑ x, χ x * partZ x s := by
  unfold classL partZ
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=fun x I => χ x * (if ClassGroup.mk0 I = x then wt s I else 0))
    (fun x _ => (partZ_sum x h).mul_left _)]
  exact tsum_congr fun I => by simp [twistW,mul_ite]

theorem class_regular (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : ClassRegular K := by
  letI := Fintype.ofFinite (Cl K)
  intro χ ne
  apply (BoundedAtOne.sum (fun x s => (-χ x)*(partZ (1:Cl K) s - partZ x s))
    (fun x => (bounded_const _).mul (class_diff x))).congr
  filter_upwards [wt_eventual K] with s h
  rw [expand_classL χ h]
  simp_rw [neg_mul,mul_sub,neg_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,char_sum_zero χ ne,zero_mul,sub_zero]

theorem solved : Erdos90.SawinExplicitStatement :=
  from_regular (fun K _ _ _ => class_regular K)

end SawinTower.Factor

end
end

theorem OMA.solution : Erdos90.SawinExplicitStatement :=
  SawinTower.Factor.solved


