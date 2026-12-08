import Conjectures.TwinPrimes.ChenAllRangeGrh.Core2G

namespace MidZoneNatLib
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperMass ChenSections.UpperSupportProof
open SwitchedMainTermProto SwitchedFold19Proto Low25NatLibProto
open MidZoneSwarDp MidZoneBinBounds MidZoneSwCell
open scoped Classical
theorem sqrtCeil_sound (n : ℕ) : Real.sqrt (n : ℝ) ≤ (sqrtCeil n : ℝ) := by
  unfold sqrtCeil
  set r := Nat.sqrt n
  by_cases h : r * r = n
  · rw [ite_eq_left h]
    have hn : (n : ℝ) = (r : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h.symm
    rw [hn, Real.sqrt_sq (Nat.cast_nonneg r)]
  · rw [ite_eq_right h]
    have hlt : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    have hle : (n : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hlt.le
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
theorem ePosStepUB_sound : Real.exp (1 / 64 : ℝ) ≤ (ePosStepUB : ℝ) / (S12 : ℝ) := by
  have h := Real.exp_bound' (x := (1 / 64 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, ePosStepUB, S12] at h ⊢
  linarith
private theorem expPosPowUBAux_sound :
    ∀ (fuel base d acc : ℕ) (b a : ℝ),
      0 ≤ b → 0 ≤ a →
      b ≤ (base : ℝ) / (S12 : ℝ) →
      a ≤ (acc : ℝ) / (S12 : ℝ) →
      d < 2 ^ fuel →
      a * b ^ d ≤ (expPosPowUBAux fuel base d acc : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hmul_ceil : ∀ (x y : ℝ) (nx ny : ℕ), 0 ≤ x → 0 ≤ y →
      x ≤ (nx : ℝ) / (S12 : ℝ) → y ≤ (ny : ℝ) / (S12 : ℝ) →
      x * y ≤ (divCeil (nx * ny) S12 : ℝ) / (S12 : ℝ) := fun x y nx ny hx hy hnx hny => by
    have h1 := mul_le_mul hnx hny hy (by positivity)
    have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := nx * ny) (b := S12) (by unfold S12; decide)) hS12.le
    refine h1.trans (le_trans (le_of_eq ?_) h2)
    push_cast; ring
  intro fuel
  induction fuel with
  | zero =>
    intro base d acc b a _ _ _ ha hd
    have hd0 : d = 0 := by omega
    subst hd0; simp only [pow_zero, mul_one, expPosPowUBAux]; exact ha
  | succ f ih =>
    intro base d acc b a hb ha hbase hacc hd
    simp only [expPosPowUBAux]
    by_cases hd0 : d = 0
    · rw [ite_eq_left hd0]; subst hd0; simpa using hacc
    · rw [ite_eq_right hd0]
      have hd_half : d / 2 < 2 ^ f := by
        rw [pow_succ] at hd; omega
      have hsq : b * b ≤ (divCeil (base * base) S12 : ℝ) / (S12 : ℝ) :=
        hmul_ceil b b base base hb hb hbase hbase
      by_cases hodd : Nat.mod d 2 = 1
      · rw [ite_eq_left hodd]
        have hd_eq : d = 2 * (d / 2) + 1 := by
          have := Nat.div_add_mod d 2; change d % 2 = 1 at hodd; omega
        have hpow : a * b ^ d = (a * b) * (b * b) ^ (d / 2) := by
          conv_lhs => rw [hd_eq, pow_succ, mul_comm 2 (d / 2), pow_mul, sq]
          ring
        rw [hpow]
        exact ih _ _ _ (b * b) (a * b) (mul_nonneg hb hb) (mul_nonneg ha hb) hsq
          (hmul_ceil a b acc base ha hb hacc hbase) hd_half
      · rw [ite_eq_right hodd]
        have heven : Nat.mod d 2 = 0 := by change d % 2 ≠ 1 at hodd; change d % 2 = 0; omega
        have hd_eq : d = 2 * (d / 2) := by
          have := Nat.div_add_mod d 2; change d % 2 = 0 at heven; omega
        have hpow : a * b ^ d = a * (b * b) ^ (d / 2) := by
          conv_lhs => rw [hd_eq, pow_mul, sq]
        rw [hpow]
        exact ih _ _ _ (b * b) a (mul_nonneg hb hb) ha hsq hacc hd_half
theorem expPos64UB_sound {d : ℕ} (hd : d < 65536) :
    Real.exp ((d : ℝ) / 64) ≤ (expPos64UB d : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold expPos64UB
  have h := expPosPowUBAux_sound 16 ePosStepUB d S12 (Real.exp (1 / 64 : ℝ)) 1
    (Real.exp_pos _).le zero_le_one ePosStepUB_sound (by rw [div_self hS12.ne']) (by omega)
  refine (le_of_eq ?_).trans h
  rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring
theorem expSigned64UB_sound {pos neg : ℕ} (hcap : pos - neg < 65536) :
    Real.exp (((pos : ℝ) - (neg : ℝ)) / 64) ≤ (expSigned64UB pos neg : ℝ) / (S12 : ℝ) := by
  unfold expSigned64UB
  by_cases h : pos ≤ neg
  · rw [ite_eq_left h]
    have heq : ((pos : ℝ) - (neg : ℝ)) / 64 = -((neg - pos : ℕ) : ℝ) / 64 := by
      rw [Nat.cast_sub h]; ring
    rw [heq]; exact expUB64_sound (neg - pos)
  · rw [ite_eq_right h]
    have hlt : neg ≤ pos := by omega
    have heq : ((pos : ℝ) - (neg : ℝ)) / 64 = ((pos - neg : ℕ) : ℝ) / 64 := by
      rw [Nat.cast_sub hlt]
    rw [heq]; exact expPos64UB_sound hcap
private theorem log_one_add_atanh_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x := t / (2 + t)
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log (1 + t) ∧
    Real.log (1 + t) ≤ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 6) := by
  have ht2 : (0 : ℝ) < 2 + t := by linarith
  have ht1p : (0 : ℝ) < 1 + t := by linarith
  have hx_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u / (2 + u) := fun u hu => div_nonneg hu (by linarith)
  have hx_le_third : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u / (2 + u) ≤ 1 / 3 := fun u hu hu1 => by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hderiv_x : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (fun s : ℝ => s / (2 + s)) (2 / (2 + u) ^ 2) u := fun u hu => by
    have hd1 : HasDerivAt (fun s : ℝ => s) 1 u := hasDerivAt_id u
    have hd2 : HasDerivAt (fun s : ℝ => (2 : ℝ) + s) 1 u := (hasDerivAt_id u).const_add (2 : ℝ)
    have h := hd1.div hd2 (by linarith)
    refine h.congr_deriv ?_; field_simp [show 2 + u ≠ 0 by linarith]; ring
  have hderiv_log1 : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + u)) u := fun u hu => by
    have hd1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
    exact hd1.log (by linarith)
  have h1mx2 : ∀ u : ℝ, 0 ≤ u → 1 - (u / (2 + u)) ^ 2 = 4 * (1 + u) / (2 + u) ^ 2 := fun u hu => by
    field_simp [show 2 + u ≠ 0 by linarith]; ring
  have halg_lb : ∀ u : ℝ, 0 ≤ u →
      1 / (1 + u) - 2 * (2 / (2 + u) ^ 2 + (u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2) +
        (u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2)) =
      4 / (2 + u) ^ 2 * ((u / (2 + u)) ^ 6 / (1 - (u / (2 + u)) ^ 2)) := fun u hu => by
    set x := u / (2 + u)
    have hx2 : 1 - x ^ 2 = 4 * (1 + u) / (2 + u) ^ 2 := h1mx2 u hu
    have h1u : (1 + u) ≠ 0 := by linarith
    have h2u : (2 + u) ≠ 0 := by linarith
    have h1m : 1 - x ^ 2 ≠ 0 := by rw [hx2]; positivity
    have h1inv : 1 / (1 + u) = 4 / (2 + u) ^ 2 * (1 / (1 - x ^ 2)) := by
      rw [hx2]; field_simp [h1u, h2u]
    rw [h1inv]
    have hpoly : 2 * (2 / (2 + u) ^ 2 + x ^ 2 * (2 / (2 + u) ^ 2) + x ^ 4 * (2 / (2 + u) ^ 2)) =
        4 / (2 + u) ^ 2 * (1 + x ^ 2 + x ^ 4) := by ring
    rw [hpoly]
    field_simp [h1m, h2u]; ring
  have halg_ub : ∀ u : ℝ, 0 ≤ u →
      2 * (2 / (2 + u) ^ 2 + (u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2) +
        (u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2) + (7 / 6 : ℝ) * (u / (2 + u)) ^ 6 * (2 / (2 + u) ^ 2)) -
        1 / (1 + u) =
      4 / (2 + u) ^ 2 * ((u / (2 + u)) ^ 6 * (7 / 6 - 1 / (1 - (u / (2 + u)) ^ 2))) := fun u hu => by
    set x := u / (2 + u)
    have hx2 : 1 - x ^ 2 = 4 * (1 + u) / (2 + u) ^ 2 := h1mx2 u hu
    have h1u : (1 + u) ≠ 0 := by linarith
    have h2u : (2 + u) ≠ 0 := by linarith
    have h1m : 1 - x ^ 2 ≠ 0 := by rw [hx2]; positivity
    have h1inv : 1 / (1 + u) = 4 / (2 + u) ^ 2 * (1 / (1 - x ^ 2)) := by
      rw [hx2]; field_simp [h1u, h2u]
    rw [h1inv]
    have hpoly : 2 * (2 / (2 + u) ^ 2 + x ^ 2 * (2 / (2 + u) ^ 2) + x ^ 4 * (2 / (2 + u) ^ 2) +
          (7 / 6 : ℝ) * x ^ 6 * (2 / (2 + u) ^ 2)) =
        4 / (2 + u) ^ 2 * (1 + x ^ 2 + x ^ 4 + (7 / 6) * x ^ 6) := by ring
    rw [hpoly]
    field_simp [h1m, h2u]; ring
  constructor
  · let f : ℝ → ℝ := fun u => Real.log (1 + u) -
      2 * (u / (2 + u) + (u / (2 + u)) ^ 3 / 3 + (u / (2 + u)) ^ 5 / 5)
    have hdf : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt f (4 / (2 + u) ^ 2 * ((u / (2 + u)) ^ 6 / (1 - (u / (2 + u)) ^ 2))) u := fun u hu => by
      have hu0 : 0 ≤ u := hu.1
      have hlog := hderiv_log1 u hu0
      have hdx := hderiv_x u hu0
      have hp3 : HasDerivAt (fun s : ℝ => (s / (2 + s)) ^ 3 / 3) ((u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2)) u := by
        refine ((hdx.pow 3).div_const 3).congr_deriv ?_; push_cast; ring
      have hp5 : HasDerivAt (fun s : ℝ => (s / (2 + s)) ^ 5 / 5) ((u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2)) u := by
        refine ((hdx.pow 5).div_const 5).congr_deriv ?_; push_cast; ring
      have hpoly : HasDerivAt (fun s : ℝ => 2 * (s / (2 + s) + (s / (2 + s)) ^ 3 / 3 + (s / (2 + s)) ^ 5 / 5))
          (2 * (2 / (2 + u) ^ 2 + (u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2) + (u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2))) u :=
        ((hdx.add hp3).add hp5).const_mul (2 : ℝ)
      exact (hlog.sub hpoly).congr_deriv (halg_lb u hu0)
    have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun u hu => (hdf u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hdf u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have huI := interior_subset hu
        rw [(hdf u huI).deriv]
        have hx0 := hx_nonneg u huI.1
        have hx3 := hx_le_third u huI.1 huI.2
        have h1m : 0 < 1 - (u / (2 + u)) ^ 2 := by nlinarith
        positivity
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
    simp only [f] at h0; norm_num at h0; linarith
  · let g : ℝ → ℝ := fun u =>
      2 * (u / (2 + u) + (u / (2 + u)) ^ 3 / 3 + (u / (2 + u)) ^ 5 / 5 + (u / (2 + u)) ^ 7 / 6) -
      Real.log (1 + u)
    have hdg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (4 / (2 + u) ^ 2 * ((u / (2 + u)) ^ 6 * (7 / 6 - 1 / (1 - (u / (2 + u)) ^ 2)))) u := fun u hu => by
      have hu0 : 0 ≤ u := hu.1
      have hlog := hderiv_log1 u hu0
      have hdx := hderiv_x u hu0
      have hp3 : HasDerivAt (fun s : ℝ => (s / (2 + s)) ^ 3 / 3) ((u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2)) u := by
        refine ((hdx.pow 3).div_const 3).congr_deriv ?_; push_cast; ring
      have hp5 : HasDerivAt (fun s : ℝ => (s / (2 + s)) ^ 5 / 5) ((u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2)) u := by
        refine ((hdx.pow 5).div_const 5).congr_deriv ?_; push_cast; ring
      have hp7 : HasDerivAt (fun s : ℝ => (s / (2 + s)) ^ 7 / 6) ((7 / 6 : ℝ) * (u / (2 + u)) ^ 6 * (2 / (2 + u) ^ 2)) u := by
        refine ((hdx.pow 7).div_const 6).congr_deriv ?_; push_cast; ring
      have hpoly : HasDerivAt (fun s : ℝ => 2 * (s / (2 + s) + (s / (2 + s)) ^ 3 / 3 + (s / (2 + s)) ^ 5 / 5 + (s / (2 + s)) ^ 7 / 6))
          (2 * (2 / (2 + u) ^ 2 + (u / (2 + u)) ^ 2 * (2 / (2 + u) ^ 2) + (u / (2 + u)) ^ 4 * (2 / (2 + u) ^ 2) +
            (7 / 6 : ℝ) * (u / (2 + u)) ^ 6 * (2 / (2 + u) ^ 2))) u :=
        (((hdx.add hp3).add hp5).add hp7).const_mul (2 : ℝ)
      exact (hpoly.sub hlog).congr_deriv (halg_ub u hu0)
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun u hu => (hdg u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have huI := interior_subset hu
        rw [(hdg u huI).deriv]
        have hx0 := hx_nonneg u huI.1
        have hx3 := hx_le_third u huI.1 huI.2
        have hx2 : (u / (2 + u)) ^ 2 ≤ 1 / 9 := by nlinarith
        have h1m : 8 / 9 ≤ 1 - (u / (2 + u)) ^ 2 := by linarith
        have hinv : 1 / (1 - (u / (2 + u)) ^ 2) ≤ 9 / 8 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hpos : 0 ≤ 7 / 6 - 1 / (1 - (u / (2 + u)) ^ 2) := by linarith
        positivity
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
    simp only [g] at h0; norm_num at h0; linarith
theorem logSmall12_sound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) :
    (logSmallLB12 a b : ℝ) / (S12 : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) ∧
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (logSmallUB12 a b : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  by_cases heq : b ≤ a
  · have hba : b = a := by omega
    subst hba
    simp only [logSmallLB12, logSmallUB12, ↓reduceIte, Nat.cast_zero, zero_div,
      div_self haR.ne', Real.log_one, le_rfl, and_self]
  · have hlt : a < b := by omega
    set t : ℝ := ((b - a : ℕ) : ℝ) / (a : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [div_le_one haR, Nat.cast_sub hab]
      have : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
      linarith
    have h1t : 1 + t = (b : ℝ) / (a : ℝ) := by
      dsimp [t]; rw [Nat.cast_sub hab]; field_simp [haR.ne']; ring
    have hx_eq : t / (2 + t) = ((b - a : ℕ) : ℝ) / ((b + a : ℕ) : ℝ) := by
      dsimp [t]; rw [Nat.cast_sub hab, Nat.cast_add]
      have h2t : 2 + ((b : ℝ) - (a : ℝ)) / (a : ℝ) = ((b : ℝ) + (a : ℝ)) / (a : ℝ) := by
        field_simp [haR.ne']; ring
      rw [h2t, div_div_div_cancel_right₀ haR.ne']
    have hbd := log_one_add_atanh_bounds ht0 ht1
    rw [h1t, hx_eq] at hbd
    set x : ℝ := ((b - a : ℕ) : ℝ) / ((b + a : ℕ) : ℝ)
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hden_pos : 0 < b + a := by omega
    have hdenR : (0 : ℝ) < ((b + a : ℕ) : ℝ) := by exact_mod_cast hden_pos
    have hfl_mul : ∀ (u v : ℝ) (nu nv : ℕ), 0 ≤ u → 0 ≤ v →
        (nu : ℝ) / (S12 : ℝ) ≤ u → (nv : ℝ) / (S12 : ℝ) ≤ v →
        (((nu * nv) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ u * v := fun u v nu nv _ _ hnu hnv => by
      have h1 := div_le_div_of_nonneg_right (divFloor_sound (a := nu * nv) (b := S12) (by unfold S12; decide)) hS12.le
      refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul hnu hnv (by positivity) (by positivity)))
      push_cast; ring
    have hcl_mul : ∀ (u v : ℝ) (nu nv : ℕ), 0 ≤ u → 0 ≤ v →
        u ≤ (nu : ℝ) / (S12 : ℝ) → v ≤ (nv : ℝ) / (S12 : ℝ) →
        u * v ≤ (divCeil (nu * nv) S12 : ℝ) / (S12 : ℝ) := fun u v nu nv _ hv hnu hnv => by
      have h1 := mul_le_mul hnu hnv hv (by positivity)
      have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := nu * nv) (b := S12) (by unfold S12; decide)) hS12.le
      refine h1.trans (le_trans (le_of_eq ?_) h2)
      push_cast; ring
    constructor
    · unfold logSmallLB12; rw [ite_eq_right heq]; dsimp only
      set x1 := ((b - a) * S12) / (b + a)
      set x2 := (x1 * x1) / S12
      set x3 := (x1 * x2) / S12
      set x5 := (x3 * x2) / S12
      have h1 : (x1 : ℝ) / (S12 : ℝ) ≤ x := by
        have h := div_le_div_of_nonneg_right (divFloor_sound (a := (b - a) * S12) (b := b + a) hden_pos) hS12.le
        refine h.trans_eq ?_; dsimp [x]; push_cast; field_simp [hS12.ne', hdenR.ne']
      have h2 : (x2 : ℝ) / (S12 : ℝ) ≤ x ^ 2 := by rw [sq]; exact hfl_mul x x x1 x1 hx_nn hx_nn h1 h1
      have h3 : (x3 : ℝ) / (S12 : ℝ) ≤ x ^ 3 := by
        rw [show x ^ 3 = x * x ^ 2 by ring]; exact hfl_mul x (x ^ 2) x1 x2 hx_nn (sq_nonneg x) h1 h2
      have h5 : (x5 : ℝ) / (S12 : ℝ) ≤ x ^ 5 := by
        rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]; exact hfl_mul (x ^ 3) (x ^ 2) x3 x2 (pow_nonneg hx_nn 3) (sq_nonneg x) h3 h2
      have hd3 : ((x3 / 3 : ℕ) : ℝ) / (S12 : ℝ) ≤ x ^ 3 / 3 := by
        have h := div_le_div_of_nonneg_right (divFloor_sound (a := x3) (b := 3) (by decide)) hS12.le
        refine h.trans ?_; push_cast; rw [div_right_comm]; exact div_le_div_of_nonneg_right h3 (by norm_num)
      have hd5 : ((x5 / 5 : ℕ) : ℝ) / (S12 : ℝ) ≤ x ^ 5 / 5 := by
        have h := div_le_div_of_nonneg_right (divFloor_sound (a := x5) (b := 5) (by decide)) hS12.le
        refine h.trans ?_; push_cast; rw [div_right_comm]; exact div_le_div_of_nonneg_right h5 (by norm_num)
      refine le_trans ?_ hbd.1
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, mul_div_assoc, add_div, add_div]
      linarith
    · unfold logSmallUB12; rw [ite_eq_right heq]; dsimp only
      set x1 := divCeil ((b - a) * S12) (b + a)
      set x2 := divCeil (x1 * x1) S12
      set x3 := divCeil (x1 * x2) S12
      set x5 := divCeil (x3 * x2) S12
      set x7 := divCeil (x5 * x2) S12
      have h1 : x ≤ (x1 : ℝ) / (S12 : ℝ) := by
        have h := div_le_div_of_nonneg_right (divCeil_sound (a := (b - a) * S12) (b := b + a) hden_pos) hS12.le
        refine le_trans (le_of_eq ?_) h; dsimp [x]; push_cast; field_simp [hS12.ne', hdenR.ne']
      have h2 : x ^ 2 ≤ (x2 : ℝ) / (S12 : ℝ) := by rw [sq]; exact hcl_mul x x x1 x1 hx_nn hx_nn h1 h1
      have h3 : x ^ 3 ≤ (x3 : ℝ) / (S12 : ℝ) := by
        rw [show x ^ 3 = x * x ^ 2 by ring]; exact hcl_mul x (x ^ 2) x1 x2 hx_nn (sq_nonneg x) h1 h2
      have h5 : x ^ 5 ≤ (x5 : ℝ) / (S12 : ℝ) := by
        rw [show x ^ 5 = x ^ 3 * x ^ 2 by ring]; exact hcl_mul (x ^ 3) (x ^ 2) x3 x2 (pow_nonneg hx_nn 3) (sq_nonneg x) h3 h2
      have h7 : x ^ 7 ≤ (x7 : ℝ) / (S12 : ℝ) := by
        rw [show x ^ 7 = x ^ 5 * x ^ 2 by ring]; exact hcl_mul (x ^ 5) (x ^ 2) x5 x2 (pow_nonneg hx_nn 5) (sq_nonneg x) h5 h2
      have hd3 : x ^ 3 / 3 ≤ (divCeil x3 3 : ℝ) / (S12 : ℝ) := by
        have h := div_le_div_of_nonneg_right (divCeil_sound (a := x3) (b := 3) (by decide)) hS12.le
        exact (div_le_div_of_nonneg_right h3 (by norm_num)).trans (by rw [div_right_comm]; push_cast at h ⊢; exact h)
      have hd5 : x ^ 5 / 5 ≤ (divCeil x5 5 : ℝ) / (S12 : ℝ) := by
        have h := div_le_div_of_nonneg_right (divCeil_sound (a := x5) (b := 5) (by decide)) hS12.le
        exact (div_le_div_of_nonneg_right h5 (by norm_num)).trans (by rw [div_right_comm]; push_cast at h ⊢; exact h)
      have hd7 : x ^ 7 / 6 ≤ (divCeil x7 6 : ℝ) / (S12 : ℝ) := by
        have h := div_le_div_of_nonneg_right (divCeil_sound (a := x7) (b := 6) (by decide)) hS12.le
        exact (div_le_div_of_nonneg_right h7 (by norm_num)).trans (by rw [div_right_comm]; push_cast at h ⊢; exact h)
      refine hbd.2.trans ?_
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, mul_div_assoc, add_div, add_div, add_div]
      linarith
theorem logMid12_sound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) :
    (logMidLB12 a b : ℝ) / (S12 : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) ∧
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (logMidUB12 a b : ℝ) / (S12 : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  set m0 := 4 * a; set m1 := 3 * a + b; set m2 := 2 * a + 2 * b; set m3 := a + 3 * b; set m4 := 4 * b
  have hm0 : 0 < m0 := by omega
  have hm1 : 0 < m1 := by omega
  have hm2 : 0 < m2 := by omega
  have hm3 : 0 < m3 := by omega
  have h1 := logSmall12_sound hm0 (by omega : m0 ≤ m1) (by omega : m1 ≤ 2 * m0)
  have h2 := logSmall12_sound hm1 (by omega : m1 ≤ m2) (by omega : m2 ≤ 2 * m1)
  have h3 := logSmall12_sound hm2 (by omega : m2 ≤ m3) (by omega : m3 ≤ 2 * m2)
  have h4 := logSmall12_sound hm3 (by omega : m3 ≤ m4) (by omega : m4 ≤ 2 * m3)
  have htel : Real.log ((b : ℝ) / (a : ℝ)) =
      Real.log ((m1 : ℝ) / (m0 : ℝ)) + Real.log ((m2 : ℝ) / (m1 : ℝ)) +
      Real.log ((m3 : ℝ) / (m2 : ℝ)) + Real.log ((m4 : ℝ) / (m3 : ℝ)) := by
    have p0 : (m0 : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    have p1 : (m1 : ℝ) ≠ 0 := by exact_mod_cast hm1.ne'
    have p2 : (m2 : ℝ) ≠ 0 := by exact_mod_cast hm2.ne'
    have p3 : (m3 : ℝ) ≠ 0 := by exact_mod_cast hm3.ne'
    have p4 : (m4 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < m4 by omega).ne'
    rw [Real.log_div p1 p0, Real.log_div p2 p1, Real.log_div p3 p2, Real.log_div p4 p3,
      Real.log_div hbR.ne' haR.ne']
    have hr : Real.log (m4 : ℝ) - Real.log (m0 : ℝ) = Real.log (b : ℝ) - Real.log (a : ℝ) := by
      dsimp only [m4, m0]; push_cast
      rw [Real.log_mul (by norm_num) hbR.ne', Real.log_mul (by norm_num) haR.ne']; ring
    linarith
  unfold logMidLB12 logMidUB12
  simp only [Nat.cast_add, add_div]
  rw [htel]
  exact ⟨by linarith [h1.1, h2.1, h3.1, h4.1], by linarith [h1.2, h2.2, h3.2, h4.2]⟩
theorem log2_12_bounds :
    (log2LB12 : ℝ) / (S12 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2UB12 : ℝ) / (S12 : ℝ) := by
  unfold log2LB12 log2UB12 S12
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
theorem logRat12_sound {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hcap : b ≤ 2 ^ 25 * a) :
    (logRatLB12 a b : ℝ) / (S12 : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) ∧
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (logRatUB12 a b : ℝ) / (S12 : ℝ) := by
  have haux : ∀ (fuel a b : ℕ), 0 < a → a ≤ b → b ≤ 2 ^ (fuel + 1) * a →
      (logRatLB12Aux fuel a b : ℝ) / (S12 : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) ∧
      Real.log ((b : ℝ) / (a : ℝ)) ≤ (logRatUB12Aux fuel a b : ℝ) / (S12 : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro a b ha' hab' hc'
      exact logMid12_sound ha' hab' (by simpa using hc')
    | succ f ih =>
      intro a b ha' hab' hc'
      simp only [logRatLB12Aux, logRatUB12Aux]
      by_cases h2 : b ≤ 2 * a
      · rw [ite_eq_left h2, ite_eq_left h2]; exact logMid12_sound ha' hab' h2
      · rw [ite_eq_right h2, ite_eq_right h2]
        have hc2 : b ≤ 2 ^ (f + 1) * (2 * a) := by
          rw [pow_succ] at hc'; linarith
        have hsub := ih (2 * a) b (by omega) (by omega) hc2
        have hsplit : Real.log ((b : ℝ) / (a : ℝ)) = Real.log 2 + Real.log ((b : ℝ) / ((2 * a : ℕ) : ℝ)) := by
          have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha'
          have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_div hbR.ne' haR.ne',
            Real.log_div hbR.ne' (by positivity), Real.log_mul (by norm_num) haR.ne']
          ring
        rw [hsplit, Nat.cast_add, add_div, Nat.cast_add, add_div]
        exact ⟨add_le_add log2_12_bounds.1 hsub.1, add_le_add log2_12_bounds.2 hsub.2⟩
  exact haux 24 a b ha hab hcap
noncomputable def cut256 (u256 : ℕ) : ℕ := ⌊Real.exp ((u256 : ℝ) / 256)⌋₊
theorem cut256_mul16 (k : ℕ) : cut256 (16 * k) = CellSpec.cut k := by
  unfold cut256 CellSpec.cut; congr 2; push_cast; ring
theorem cut256_mono {a b : ℕ} (hab : a ≤ b) : cut256 a ≤ cut256 b := by
  unfold cut256
  exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)))
theorem cut256_ge_24M {u256 : ℕ} (hu : 4352 ≤ u256) : 24154952 ≤ cut256 u256 := by
  have h1 := SwitchedPrincipalBridgeProto.cut_ge_24M (k := 272) le_rfl
  rw [← cut256_mul16 272] at h1
  exact h1.trans (cut256_mono (by omega))
theorem cut256_log_bounds {u256 : ℕ} (hu : 256 ≤ u256) :
    (u256 : ℝ) / 256 - 2 * Real.exp (-(u256 : ℝ) / 256) ≤ Real.log (cut256 u256 : ℝ) ∧
    Real.log (cut256 u256 : ℝ) ≤ (u256 : ℝ) / 256 := by
  have huR : (256 : ℝ) ≤ (u256 : ℝ) := by exact_mod_cast hu
  have he2 : (2 : ℝ) < Real.exp ((u256 : ℝ) / 256) := by
    have : Real.exp 1 ≤ Real.exp ((u256 : ℝ) / 256) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_d9]
  have hfl_le : (cut256 u256 : ℝ) ≤ Real.exp ((u256 : ℝ) / 256) := by
    unfold cut256; exact Nat.floor_le (Real.exp_pos _).le
  have hfl_gt : Real.exp ((u256 : ℝ) / 256) - 1 < (cut256 u256 : ℝ) := by
    unfold cut256; linarith [Nat.lt_floor_add_one (Real.exp ((u256 : ℝ) / 256))]
  have hcut_pos : (0 : ℝ) < (cut256 u256 : ℝ) := by linarith
  constructor
  · have hratio : 1 - 1 / Real.exp ((u256 : ℝ) / 256) < (cut256 u256 : ℝ) / Real.exp ((u256 : ℝ) / 256) := by
      rw [one_sub_div (Real.exp_pos _).ne', div_lt_div_iff_of_pos_right (Real.exp_pos _)]; exact hfl_gt
    have ht_pos : 0 < 1 - 1 / Real.exp ((u256 : ℝ) / 256) := by
      rw [sub_pos, div_lt_one (Real.exp_pos _)]; linarith
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at h1
    have hsub : (1 - 1 / Real.exp ((u256 : ℝ) / 256))⁻¹ - 1 = 1 / (Real.exp ((u256 : ℝ) / 256) - 1) := by
      field_simp [show Real.exp ((u256 : ℝ) / 256) - 1 ≠ 0 by linarith, (Real.exp_pos _).ne']; ring
    rw [hsub] at h1
    have h2 : 1 / (Real.exp ((u256 : ℝ) / 256) - 1) ≤ 2 * Real.exp (-(u256 : ℝ) / 256) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]; linarith
    have hlog_lt := Real.log_lt_log ht_pos hratio
    rw [Real.log_div hcut_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_lt
    linarith
  · exact (Real.log_le_iff_le_exp hcut_pos).mpr hfl_le
theorem rhDensityErr12_mono_right {a256 b1 b2 : ℕ} (h : b1 ≤ b2) :
    rhDensityErr12 a256 b1 ≤ rhDensityErr12 a256 b2 := by
  unfold rhDensityErr12
  dsimp only
  have hmul : b1 * expUB64 (a256 / 8) ≤ b2 * expUB64 (a256 / 8) := Nat.mul_le_mul_right _ h
  have hd : divCeil (b1 * expUB64 (a256 / 8)) 1278 ≤ divCeil (b2 * expUB64 (a256 / 8)) 1278 := by
    unfold divCeil; exact Nat.div_le_div_right (by omega)
  omega
theorem primeBinList_density_abs_rh (H : ChenMidRange.GRH) {a256 b256 : ℕ}
    (ha : 4352 ≤ a256) (hab : a256 ≤ b256) :
    |((primeBinList (cut256 a256) (cut256 b256)).map primeDensity).sum -
      Real.log ((b256 : ℝ) / (a256 : ℝ))| ≤ (rhDensityErr12 a256 b256 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  by_cases heq : b256 ≤ a256
  · have hba : b256 = a256 := by omega
    rw [hba, primeBinList_map_sum, div_self (by exact_mod_cast (show 0 < a256 by omega).ne'), Real.log_one]
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, sub_zero, abs_zero]
    positivity
  · have hlt : a256 < b256 := by omega
    have hA24 := cut256_ge_24M ha
    have hA_ge : 2657 ≤ cut256 a256 := by omega
    have hAB : cut256 a256 ≤ cut256 b256 := cut256_mono hab
    have hrh := primeBinList_density_rh H hA_ge hAB
    have ha_pos : 0 < a256 := by omega
    have hA_R : (24154952 : ℝ) ≤ (cut256 a256 : ℝ) := by exact_mod_cast hA24
    have hlogA_bd := cut256_log_bounds (u256 := a256) (by omega)
    have hlogB_bd := cut256_log_bounds (u256 := b256) (by omega)
    have hexp_a : (24154952 : ℝ) ≤ Real.exp ((a256 : ℝ) / 256) :=
      hA_R.trans (by unfold cut256; exact Nat.floor_le (Real.exp_pos _).le)
    have hexp_b : (24154952 : ℝ) ≤ Real.exp ((b256 : ℝ) / 256) :=
      hexp_a.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)))
    have ha17 : (17 : ℝ) ≤ (a256 : ℝ) / 256 := by
      have : (4352 : ℝ) ≤ (a256 : ℝ) := by exact_mod_cast ha
      linarith
    have hA_ge_half_exp : Real.exp ((a256 : ℝ) / 256) / 2 ≤ (cut256 a256 : ℝ) := by
      have hgt : Real.exp ((a256 : ℝ) / 256) - 1 < (cut256 a256 : ℝ) := by
        unfold cut256; linarith [Nat.lt_floor_add_one (Real.exp ((a256 : ℝ) / 256))]
      linarith
    have hA_inv : 1 / (cut256 a256 : ℝ) ≤ 2 * Real.exp (-(a256 : ℝ) / 256) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]; linarith
    have hsqA_inv : 1 / Real.sqrt (cut256 a256 : ℝ) ≤ (1001 / 1000 : ℝ) * Real.exp (-(a256 : ℝ) / 512) := by
      have hgt : Real.exp ((a256 : ℝ) / 256) - 1 < (cut256 a256 : ℝ) := by
        unfold cut256; linarith [Nat.lt_floor_add_one (Real.exp ((a256 : ℝ) / 256))]
      have hsq_ge : (1000 / 1001 : ℝ) * Real.exp ((a256 : ℝ) / 512) ≤ Real.sqrt (cut256 a256 : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by linarith), mul_pow, ← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * ((a256 : ℝ) / 512) = (a256 : ℝ) / 256 := by push_cast; ring
        rw [h1]; nlinarith
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos _)]
      nlinarith
    have hlogA16 : (16 : ℝ) ≤ Real.log (cut256 a256 : ℝ) := by
      have : 2 * Real.exp (-(a256 : ℝ) / 256) ≤ 1 := by
        rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      linarith [hlogA_bd.1]
    have hlog_ratio_diff :
        |Real.log (Real.log (cut256 b256 : ℝ) / Real.log (cut256 a256 : ℝ)) -
          Real.log ((b256 : ℝ) / (a256 : ℝ))| ≤ (100000 : ℝ) / (S12 : ℝ) := by
      have hsingle : ∀ u : ℕ, 4352 ≤ u → (24154952 : ℝ) ≤ Real.exp ((u : ℝ) / 256) →
          -((50000 : ℝ) / (S12 : ℝ)) ≤ Real.log (Real.log (cut256 u : ℝ) / ((u : ℝ) / 256)) ∧
          Real.log (Real.log (cut256 u : ℝ) / ((u : ℝ) / 256)) ≤ 0 := fun u hu hexp => by
        have hbd := cut256_log_bounds (u256 := u) (by omega)
        have hu17 : (17 : ℝ) ≤ (u : ℝ) / 256 := by
          have : (4352 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
          linarith
        have hlu_pos : 0 < Real.log (cut256 u : ℝ) := by
          have : 2 * Real.exp (-(u : ℝ) / 256) ≤ 1 := by
            rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
          linarith [hbd.1]
        constructor
        · have hrat_ge : (1 : ℝ) - 1 / 40000000 ≤ Real.log (cut256 u : ℝ) / ((u : ℝ) / 256) := by
            rw [le_div_iff₀ (by linarith)]
            have h2e : 2 * Real.exp (-(u : ℝ) / 256) ≤ ((u : ℝ) / 256) / 40000000 := by
              rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
              nlinarith
            linarith [hbd.1]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 40000000))
          rw [Real.log_inv] at h1
          have hnum : (1 - 1 / 40000000 : ℝ)⁻¹ - 1 ≤ (50000 : ℝ) / (S12 : ℝ) := by unfold S12; norm_num
          have hm := Real.log_le_log (by norm_num) hrat_ge
          linarith [h1, hnum, hm]
        · exact Real.log_nonpos (div_nonneg hlu_pos.le (by linarith)) ((div_le_one (by linarith)).mpr hbd.2)
      have ha_s := hsingle a256 ha hexp_a
      have hb_s := hsingle b256 (ha.trans hab) hexp_b
      have hrew : Real.log (Real.log (cut256 b256 : ℝ) / Real.log (cut256 a256 : ℝ)) -
          Real.log ((b256 : ℝ) / (a256 : ℝ)) =
          Real.log (Real.log (cut256 b256 : ℝ) / ((b256 : ℝ) / 256)) -
          Real.log (Real.log (cut256 a256 : ℝ) / ((a256 : ℝ) / 256)) := by
        have pA : Real.log (cut256 a256 : ℝ) ≠ 0 := by linarith
        have pB : Real.log (cut256 b256 : ℝ) ≠ 0 := by
          have := Real.log_le_log (by linarith) (by exact_mod_cast hAB : (cut256 a256 : ℝ) ≤ (cut256 b256 : ℝ))
          linarith
        have pa0 : (a256 : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
        have pb0 : (b256 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < b256 by omega).ne'
        rw [Real.log_div pB pA, Real.log_div pb0 pa0,
          Real.log_div pB (by positivity), Real.log_div pA (by positivity),
          Real.log_div pb0 (by norm_num : (256 : ℝ) ≠ 0),
          Real.log_div pa0 (by norm_num : (256 : ℝ) ≠ 0)]; ring
      have h100 : (100000 : ℝ) / (S12 : ℝ) = (50000 : ℝ) / (S12 : ℝ) + (50000 : ℝ) / (S12 : ℝ) := by ring
      rw [hrew, abs_le, h100]; constructor <;> linarith [ha_s.1, ha_s.2, hb_s.1, hb_s.2]
    have heA : Real.exp (-(a256 : ℝ) / 256) ≤ (expUB64 (a256 / 4) : ℝ) / (S12 : ℝ) := by
      have hd : ((a256 / 4 : ℕ) : ℝ) / 64 ≤ (a256 : ℝ) / 256 := by
        have : 4 * (a256 / 4) ≤ a256 := Nat.mul_div_le a256 4
        have : (4 : ℝ) * ((a256 / 4 : ℕ) : ℝ) ≤ (a256 : ℝ) := by exact_mod_cast this
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64_sound _)
    have heAh : Real.exp (-(a256 : ℝ) / 512) ≤ (expUB64 (a256 / 8) : ℝ) / (S12 : ℝ) := by
      have hd : ((a256 / 8 : ℕ) : ℝ) / 64 ≤ (a256 : ℝ) / 512 := by
        have : 8 * (a256 / 8) ≤ a256 := Nat.mul_div_le a256 8
        have : (8 : ℝ) * ((a256 / 8 : ℕ) : ℝ) ≤ (a256 : ℝ) := by exact_mod_cast this
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64_sound _)
    have herr_le :
        1 / ((cut256 a256 : ℝ) * Real.log (cut256 a256 : ℝ)) +
        Real.log (cut256 b256 : ℝ) / (5 * Real.sqrt (cut256 a256 : ℝ)) +
        1 / (cut256 a256 : ℝ) + (100000 : ℝ) / (S12 : ℝ) ≤
        (rhDensityErr12 a256 b256 : ℝ) / (S12 : ℝ) := by
      have ht1 : 1 / ((cut256 a256 : ℝ) * Real.log (cut256 a256 : ℝ)) ≤
          (divCeil (expUB64 (a256 / 4)) 16 : ℝ) / (S12 : ℝ) := by
        have h1 : 1 / ((cut256 a256 : ℝ) * Real.log (cut256 a256 : ℝ)) ≤
            Real.exp (-(a256 : ℝ) / 256) / 16 := by
          have hA2 : 1 / (cut256 a256 : ℝ) ≤ Real.exp (-(a256 : ℝ) / 256) * (1 + 1 / 1000) := by
            have hgt : Real.exp ((a256 : ℝ) / 256) - 1 < (cut256 a256 : ℝ) := by
              unfold cut256; linarith [Nat.lt_floor_add_one (Real.exp ((a256 : ℝ) / 256))]
            rw [neg_div, Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (Real.exp_pos _)]
            nlinarith
          have hlog169 : (169 / 10 : ℝ) ≤ Real.log (cut256 a256 : ℝ) := by
            have : 2 * Real.exp (-(a256 : ℝ) / 256) ≤ 1 / 10 := by
              rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
            linarith [hlogA_bd.1]
          have h2 : 1 / ((cut256 a256 : ℝ) * Real.log (cut256 a256 : ℝ)) ≤
              (Real.exp (-(a256 : ℝ) / 256) * (1 + 1 / 1000)) / (169 / 10) := by
            calc 1 / ((cut256 a256 : ℝ) * Real.log (cut256 a256 : ℝ))
                ≤ 1 / ((cut256 a256 : ℝ) * (169 / 10)) :=
                  one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog169 (by linarith))
              _ = (1 / (cut256 a256 : ℝ)) / (169 / 10) := by ring
              _ ≤ _ := div_le_div_of_nonneg_right hA2 (by norm_num)
          have h3 : (1 + 1 / 1000 : ℝ) / (169 / 10) ≤ 1 / 16 := by norm_num
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(a256 : ℝ) / 256)).le
          linarith
        have h2 := h1.trans (div_le_div_of_nonneg_right heA (by norm_num))
        have h3 := div_le_div_of_nonneg_right (divCeil_sound (a := expUB64 (a256 / 4)) (b := 16) (by decide)) hS12.le
        exact h2.trans (by rw [div_right_comm]; push_cast at h3 ⊢; exact h3)
      have ht2 : Real.log (cut256 b256 : ℝ) / (5 * Real.sqrt (cut256 a256 : ℝ)) ≤
          (divCeil (b256 * expUB64 (a256 / 8)) 1278 : ℝ) / (S12 : ℝ) := by
        have h1 : Real.log (cut256 b256 : ℝ) / (5 * Real.sqrt (cut256 a256 : ℝ)) ≤
            ((b256 : ℝ) / 256) * ((1001 / 1000 : ℝ) * Real.exp (-(a256 : ℝ) / 512)) / 5 := by
          have : Real.log (cut256 b256 : ℝ) / (5 * Real.sqrt (cut256 a256 : ℝ)) =
              Real.log (cut256 b256 : ℝ) * (1 / Real.sqrt (cut256 a256 : ℝ)) / 5 := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (mul_le_mul hlogB_bd.2 hsqA_inv (by positivity) (by positivity)) (by norm_num)
        have h2 : ((b256 : ℝ) / 256) * ((1001 / 1000 : ℝ) * Real.exp (-(a256 : ℝ) / 512)) / 5 ≤
            ((b256 : ℝ) * ((expUB64 (a256 / 8) : ℝ) / (S12 : ℝ))) / 1278 := by
          have hnum : (1001 : ℝ) / (256 * 1000 * 5) ≤ 1 / 1278 := by norm_num
          have h3 : ((b256 : ℝ) / 256) * ((1001 / 1000 : ℝ) * Real.exp (-(a256 : ℝ) / 512)) / 5 ≤
              (b256 : ℝ) * Real.exp (-(a256 : ℝ) / 512) / 1278 := by
            have := mul_le_mul_of_nonneg_left hnum (mul_nonneg (Nat.cast_nonneg b256) (Real.exp_pos (-(a256 : ℝ) / 512)).le)
            linarith
          have h4 := mul_le_mul_of_nonneg_left heAh (by positivity : (0 : ℝ) ≤ (b256 : ℝ) / 1278)
          linarith
        have h3 := div_le_div_of_nonneg_right (divCeil_sound (a := b256 * expUB64 (a256 / 8)) (b := 1278) (by decide)) hS12.le
        exact (h1.trans h2).trans (by push_cast at h3 ⊢; refine (le_of_eq ?_).trans h3; ring)
      have ht3 : 1 / (cut256 a256 : ℝ) ≤ (2 * expUB64 (a256 / 4) : ℝ) / (S12 : ℝ) := by
        rw [mul_div_assoc]; exact hA_inv.trans (mul_le_mul_of_nonneg_left heA (by norm_num))
      unfold rhDensityErr12
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
      linarith
    have hA_inv_nn : (0 : ℝ) ≤ 1 / (cut256 a256 : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith [hrh.1, hrh.2, (abs_le.mp hlog_ratio_diff).1, (abs_le.mp hlog_ratio_diff).2, herr_le, hA_inv_nn]
theorem densityRH12_sound (H : ChenMidRange.GRH) {a256 b256 : ℕ}
    (ha : 4352 ≤ a256) (hab : a256 ≤ b256) (hcap : b256 ≤ 2 ^ 25 * a256) :
    (densityRH_LB12 a256 b256 : ℝ) / (S12 : ℝ) ≤
      ((primeBinList (cut256 a256) (cut256 b256)).map primeDensity).sum ∧
    ((primeBinList (cut256 a256) (cut256 b256)).map primeDensity).sum ≤
      (densityRH_UB12 a256 b256 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  by_cases heq : b256 ≤ a256
  · have hba : b256 = a256 := by omega
    subst hba
    simp only [densityRH_LB12, densityRH_UB12, le_refl, ↓reduceIte, Nat.cast_zero, zero_div]
    rw [primeBinList_map_sum]; simp
  · have habs := abs_le.mp (primeBinList_density_abs_rh H ha hab)
    have hlog := logRat12_sound (by omega : 0 < a256) hab hcap
    unfold densityRH_LB12 densityRH_UB12
    rw [ite_eq_right heq, ite_eq_right heq]
    constructor
    · by_cases hsub : logRatLB12 a256 b256 ≤ rhDensityErr12 a256 b256
      · rw [Nat.sub_eq_zero_of_le hsub, Nat.cast_zero, zero_div, primeBinList_map_sum]
        refine Finset.sum_nonneg fun p hp => ?_
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hA24 := cut256_ge_24M ha
        unfold primeDensity
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
        exact div_nonneg zero_le_one (by linarith)
      · rw [Nat.cast_sub (by omega), sub_div]
        linarith [habs.1, hlog.1]
    · rw [Nat.cast_add, add_div]
      linarith [habs.2, hlog.2]
private theorem gridCut_72_eq : SmallArithmetic.gridCut 72 = 90 := by decide +kernel
private theorem expUB64_zero_eq : expUB64 0 = S12 := by decide +kernel
private theorem bmEntry_ok0 :
    (List.range 100).all (fun i =>
      let k := 72 + i
      let e := bmEntry k
      decide (e.1 = SmallArithmetic.gridCut k ∧
        SmallArithmetic.fastLookup? (SmallArithmetic.gridCut k) = some (e.2.1, e.2.2))) = true := by
  decide +kernel
private theorem bmEntry_ok1 :
    (List.range 101).all (fun i =>
      let k := 172 + i
      let e := bmEntry k
      decide (e.1 = SmallArithmetic.gridCut k ∧
        SmallArithmetic.fastLookup? (SmallArithmetic.gridCut k) = some (e.2.1, e.2.2))) = true := by
  decide +kernel
theorem bmEntry_spec {k : ℕ} (hk1 : 72 ≤ k) (hk2 : k ≤ 272) :
    (bmEntry k).1 = SmallArithmetic.gridCut k ∧
    SmallArithmetic.fastLookup? (SmallArithmetic.gridCut k) = some ((bmEntry k).2.1, (bmEntry k).2.2) := by
  by_cases hlt : k < 172
  · have h := List.all_eq_true.mp bmEntry_ok0 (k - 72) (List.mem_range.mpr (by omega))
    rw [show 72 + (k - 72) = k by omega] at h
    exact of_decide_eq_true h
  · have h := List.all_eq_true.mp bmEntry_ok1 (k - 172) (List.mem_range.mpr (by omega))
    rw [show 172 + (k - 172) = k by omega] at h
    exact of_decide_eq_true h
def bitmapDensityUB12_ref (kA kB : ℕ) : Option ℕ :=
  match SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA),
        SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
  | some (cA, sA), some (cB, sB) =>
    let A := SmallArithmetic.gridCut kA
    let B := SmallArithmetic.gridCut kB
    if 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 ∧ cA ≤ cB ∧ sA ≤ sB then
      let C := cB - cA
      let Sp := sB - sA
      if Sp ≤ C * (A + B) then some (divCeil ((C * (A + B) - Sp) * S12) (A * (B - 1)))
      else none
    else none
  | _, _ => none
def bitmapDensityLB12_ref (kA kB : ℕ) : Option ℕ :=
  match SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA),
        SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
  | some (cA, sA), some (cB, sB) =>
    if 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 ∧ cA ≤ cB ∧ sA ≤ sB then
      let C := cB - cA
      let Sp := sB - sA
      if C = 0 then some 0
      else if C < Sp then some ((C * C * S12) / (Sp - C))
      else none
    else none
  | _, _ => none
def bitmapCard_ref (kA kB : ℕ) : Option ℕ :=
  match SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA),
        SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
  | some (cA, _), some (cB, _) =>
    if 72 ≤ kA ∧ kA ≤ kB ∧ kB ≤ 272 ∧ cA ≤ cB then some (cB - cA) else none
  | _, _ => none
private theorem bitmapDensityUB12_eq_ref (kA kB : ℕ) :
    bitmapDensityUB12 kA kB = bitmapDensityUB12_ref kA kB := by
  unfold bitmapDensityUB12 bitmapDensityUB12_ref
  by_cases h : 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272
  · rw [ite_eq_left h]
    obtain ⟨hA1, hA2⟩ := bmEntry_spec h.1 (by omega)
    obtain ⟨hB1, hB2⟩ := bmEntry_spec (by omega) h.2.2
    rw [hA2, hB2]; dsimp only
    rw [← hA1, ← hB1]
    by_cases hcs : (bmEntry kA).2.1 ≤ (bmEntry kB).2.1 ∧ (bmEntry kA).2.2 ≤ (bmEntry kB).2.2
    · rw [ite_eq_left hcs]
      conv_rhs => rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, hcs.1, hcs.2⟩]
    · rw [ite_eq_right hcs]
      conv_rhs => rw [ite_eq_right (fun hc => hcs ⟨hc.2.2.2.1, hc.2.2.2.2⟩)]
  · rw [ite_eq_right h]
    cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
    | none => rfl
    | some pA =>
      cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
      | none => rfl
      | some pB =>
        dsimp only
        rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩)]
private theorem bitmapDensityLB12_eq_ref (kA kB : ℕ) :
    bitmapDensityLB12 kA kB = bitmapDensityLB12_ref kA kB := by
  unfold bitmapDensityLB12 bitmapDensityLB12_ref
  by_cases h : 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272
  · rw [ite_eq_left h]
    obtain ⟨_, hA2⟩ := bmEntry_spec h.1 (by omega)
    obtain ⟨_, hB2⟩ := bmEntry_spec (by omega) h.2.2
    rw [hA2, hB2]; dsimp only
    by_cases hcs : (bmEntry kA).2.1 ≤ (bmEntry kB).2.1 ∧ (bmEntry kA).2.2 ≤ (bmEntry kB).2.2
    · rw [ite_eq_left hcs]
      conv_rhs => rw [ite_eq_left ⟨h.1, h.2.1, h.2.2, hcs.1, hcs.2⟩]
    · rw [ite_eq_right hcs]
      conv_rhs => rw [ite_eq_right (fun hc => hcs ⟨hc.2.2.2.1, hc.2.2.2.2⟩)]
  · rw [ite_eq_right h]
    cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
    | none => rfl
    | some pA =>
      cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
      | none => rfl
      | some pB =>
        dsimp only
        rw [ite_eq_right (fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩)]
private theorem bitmapCard_eq_ref (kA kB : ℕ) :
    bitmapCard kA kB = bitmapCard_ref kA kB := by
  unfold bitmapCard bitmapCard_ref
  by_cases h : 72 ≤ kA ∧ kA ≤ kB ∧ kB ≤ 272
  · rw [ite_eq_left h]
    obtain ⟨_, hA2⟩ := bmEntry_spec h.1 (by omega)
    obtain ⟨_, hB2⟩ := bmEntry_spec (by omega) h.2.2
    rw [hA2, hB2]; dsimp only
    by_cases hc : (bmEntry kA).2.1 ≤ (bmEntry kB).2.1
    · rw [ite_eq_left hc, ite_eq_left ⟨h.1, h.2.1, h.2.2, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun hx => hc hx.2.2.2)]
  · rw [ite_eq_right h]
    cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
    | none => rfl
    | some pA =>
      cases SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
      | none => rfl
      | some pB =>
        dsimp only
        rw [ite_eq_right (fun hx => h ⟨hx.1, hx.2.1, hx.2.2.1⟩)]
theorem bitmapDensity_sound {kA kB uB lB : ℕ}
    (hu : bitmapDensityUB12 kA kB = some uB)
    (hl : bitmapDensityLB12 kA kB = some lB) :
    72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 ∧
    (lB : ℝ) / (S12 : ℝ) ≤ ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum ∧
    ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum ≤ (uB : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  rw [bitmapDensityUB12_eq_ref] at hu
  unfold bitmapDensityUB12_ref at hu
  cases hA : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
  | none => simp [hA] at hu
  | some pA =>
    rcases pA with ⟨cA, sA⟩
    cases hB : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
    | none => simp [hA, hB] at hu
    | some pB =>
      rcases pB with ⟨cB, sB⟩
      simp only [hA, hB] at hu
      split_ifs at hu with h1 h2
      obtain ⟨hk72, hkAB, hk272, hcAB, hsAB⟩ := h1
      have hcutA : CellSpec.cut kA = SmallArithmetic.gridCut kA :=
        SmallArithmetic.gridCut_eq (by change 72 ≤ kA; omega) (by change kA ≤ 272; omega)
      have hcutB : CellSpec.cut kB = SmallArithmetic.gridCut kB :=
        SmallArithmetic.gridCut_eq (by change 72 ≤ kB; omega) (by change kB ≤ 272; omega)
      have hpA := SmallArithmetic.fastLookup_correct hA
      have hpB := SmallArithmetic.fastLookup_correct hB
      have hA90 : 90 ≤ SmallArithmetic.gridCut kA := by
        have hm : CellSpec.cut 72 ≤ CellSpec.cut kA := by
          unfold CellSpec.cut
          exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
        rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide), gridCut_72_eq, hcutA] at hm; exact hm
      have hAB_lt : SmallArithmetic.gridCut kA < SmallArithmetic.gridCut kB := by
        have h1' : (SmallArithmetic.gridCut kA : ℝ) ≤ Real.exp ((kA : ℝ) / 16) := by
          rw [← hcutA]; unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
        have h2' : Real.exp ((kB : ℝ) / 16) - 1 < (SmallArithmetic.gridCut kB : ℝ) := by
          rw [← hcutB]; unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kB : ℝ) / 16))]
        have hexp_gap : Real.exp ((kA : ℝ) / 16) + 1 ≤ Real.exp ((kB : ℝ) / 16) := by
          have hk1 : ((kA : ℝ) + 1) / 16 ≤ (kB : ℝ) / 16 := by
            have : (kA : ℝ) + 1 ≤ (kB : ℝ) := by exact_mod_cast hkAB
            linarith
          have he16 : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
          have hA_exp : (90 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) := by
            have : (90 : ℝ) ≤ (SmallArithmetic.gridCut kA : ℝ) := by exact_mod_cast hA90
            linarith
          have hstep : Real.exp ((kA : ℝ) / 16) * (1 + 1 / 16) ≤ Real.exp ((kB : ℝ) / 16) := by
            calc Real.exp ((kA : ℝ) / 16) * (1 + 1 / 16)
                ≤ Real.exp ((kA : ℝ) / 16) * Real.exp (1 / 16) := mul_le_mul_of_nonneg_left he16 (Real.exp_pos _).le
              _ = Real.exp (((kA : ℝ) + 1) / 16) := (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
              _ ≤ Real.exp ((kB : ℝ) / 16) := Real.exp_le_exp.mpr hk1
          linarith
        have hltR : (SmallArithmetic.gridCut kA : ℝ) < (SmallArithmetic.gridCut kB : ℝ) := by linarith
        exact_mod_cast hltR
      generalize hgA : SmallArithmetic.gridCut kA = A at hA h2 hu hcutA hpA hA90 hAB_lt hl
      generalize hgB : SmallArithmetic.gridCut kB = B at hB h2 hu hcutB hpB hAB_lt hl
      have hu_eq : divCeil (((cB - cA) * (A + B) - (sB - sA)) * S12) (A * (B - 1)) = uB := Option.some.inj hu
      obtain ⟨hcard, hsum, _, _⟩ := primeBinList_card_sum_of_prefixStats (by omega) hAB_lt.le hpA hpB
      have hub_raw := primeBinList_density_sum_ub (A := A) (B := B) (by omega) hAB_lt
      dsimp only at hub_raw
      rw [hcard, hsum] at hub_raw
      have hub_fin : ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum ≤ (uB : ℝ) / (S12 : ℝ) := by
        rw [hcutA, hcutB, ← hu_eq]
        refine hub_raw.trans ?_
        have hden_pos : 0 < A * (B - 1) := Nat.mul_pos (by omega) (by omega)
        have hc := div_le_div_of_nonneg_right (divCeil_sound (a := ((cB - cA) * (A + B) - (sB - sA)) * S12)
          (b := A * (B - 1)) hden_pos) hS12.le
        refine (le_of_eq ?_).trans hc
        rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
        have hA_R : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
        have hB1_R : (0 : ℝ) < (B : ℝ) - 1 := by
          have : (90 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA90
          have : (A : ℝ) < (B : ℝ) := by exact_mod_cast hAB_lt
          linarith
        field_simp [hS12.ne', hA_R.ne', hB1_R.ne']
      have hlb_fin : (lB : ℝ) / (S12 : ℝ) ≤ ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum := by
        rw [bitmapDensityLB12_eq_ref] at hl
        unfold bitmapDensityLB12_ref at hl
        rw [hgA, hgB] at hl
        simp only [hA, hB] at hl
        rw [ite_eq_left ⟨hk72, hkAB, hk272, hcAB, hsAB⟩] at hl
        split_ifs at hl with hc0 hcs
        · have : lB = 0 := (Option.some.inj hl).symm
          subst this; rw [Nat.cast_zero, zero_div, primeBinList_map_sum]
          exact Finset.sum_nonneg fun p hp => by
            have hpr := (Finset.mem_filter.mp hp).2
            unfold primeDensity
            have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
            exact div_nonneg zero_le_one (by linarith)
        · have hl_eq : (cB - cA) * (cB - cA) * S12 / ((sB - sA) - (cB - cA)) = lB := Option.some.inj hl
          rw [hcutA, hcutB, ← hl_eq]
          have hlb_raw := primeBinList_density_sum_lb (A := A) (B := B) (by omega)
          dsimp only at hlb_raw; rw [hcard, hsum] at hlb_raw
          refine le_trans ?_ hlb_raw
          have hden_pos : 0 < (sB - sA) - (cB - cA) := by omega
          have hf := div_le_div_of_nonneg_right (divFloor_sound (a := (cB - cA) * (cB - cA) * S12) (b := (sB - sA) - (cB - cA)) hden_pos) hS12.le
          refine hf.trans_eq ?_
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hcs.le, sq]
          have hdenR : ((sB - sA : ℕ) : ℝ) - ((cB - cA : ℕ) : ℝ) ≠ 0 := by
            have : ((cB - cA : ℕ) : ℝ) < ((sB - sA : ℕ) : ℝ) := by exact_mod_cast hcs
            linarith
          field_simp [hS12.ne', hdenR]
      exact ⟨hk72, hkAB, hk272, hlb_fin, hub_fin⟩
theorem bitmapCard_sound {kA kB C : ℕ} (h : bitmapCard kA kB = some C) :
    72 ≤ kA ∧ kA ≤ kB ∧ kB ≤ 272 ∧
    (primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).length = C := by
  rw [bitmapCard_eq_ref] at h
  unfold bitmapCard_ref at h
  cases hA : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
  | none => simp [hA] at h
  | some pA =>
    rcases pA with ⟨cA, sA⟩
    cases hB : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
    | none => simp [hA, hB] at h
    | some pB =>
      rcases pB with ⟨cB, sB⟩
      simp only [hA, hB] at h
      split_ifs at h with h1
      obtain ⟨hk72, hkAB, hk272, hcAB⟩ := h1
      have hC : cB - cA = C := Option.some.inj h
      have hcutA := SmallArithmetic.gridCut_eq (by change 72 ≤ kA; omega) (by change kA ≤ 272; omega)
      have hcutB := SmallArithmetic.gridCut_eq (by change 72 ≤ kB; omega) (by change kB ≤ 272; omega)
      have hAB : SmallArithmetic.gridCut kA ≤ SmallArithmetic.gridCut kB := by
        rw [← hcutA, ← hcutB]; unfold CellSpec.cut
        exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hkAB) (by norm_num)))
      have hA90 : 2 ≤ SmallArithmetic.gridCut kA := by
        have hm : CellSpec.cut 72 ≤ CellSpec.cut kA := by
          unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
        rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide), gridCut_72_eq, hcutA] at hm; omega
      obtain ⟨hlen, _, _, _⟩ := primeBinList_card_sum_of_prefixStats hA90 hAB
        (SmallArithmetic.fastLookup_correct hA) (SmallArithmetic.fastLookup_correct hB)
      exact ⟨hk72, hkAB, hk272, by rw [hcutA, hcutB, hlen, hC]⟩
theorem bitmapDensityUB12_sound {kA kB uB : ℕ}
    (hu : bitmapDensityUB12 kA kB = some uB) :
    72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 ∧
    ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum ≤ (uB : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  rw [bitmapDensityUB12_eq_ref] at hu
  unfold bitmapDensityUB12_ref at hu
  cases hA : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kA) with
  | none => simp [hA] at hu
  | some pA =>
    rcases pA with ⟨cA, sA⟩
    cases hB : SmallArithmetic.fastLookup? (SmallArithmetic.gridCut kB) with
    | none => simp [hA, hB] at hu
    | some pB =>
      rcases pB with ⟨cB, sB⟩
      simp only [hA, hB] at hu
      split_ifs at hu with h1 h2
      obtain ⟨hk72, hkAB, hk272, hcAB, hsAB⟩ := h1
      have hcutA := SmallArithmetic.gridCut_eq (by change 72 ≤ kA; omega) (by change kA ≤ 272; omega)
      have hcutB := SmallArithmetic.gridCut_eq (by change 72 ≤ kB; omega) (by change kB ≤ 272; omega)
      have hpA := SmallArithmetic.fastLookup_correct hA
      have hpB := SmallArithmetic.fastLookup_correct hB
      have hA90 : 90 ≤ SmallArithmetic.gridCut kA := by
        have hm : CellSpec.cut 72 ≤ CellSpec.cut kA := by
          unfold CellSpec.cut
          exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hk72) (by norm_num)))
        rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide), gridCut_72_eq, hcutA] at hm; exact hm
      have hAB_lt : SmallArithmetic.gridCut kA < SmallArithmetic.gridCut kB := by
        have h1' : (SmallArithmetic.gridCut kA : ℝ) ≤ Real.exp ((kA : ℝ) / 16) := by
          rw [← hcutA]; unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
        have h2' : Real.exp ((kB : ℝ) / 16) - 1 < (SmallArithmetic.gridCut kB : ℝ) := by
          rw [← hcutB]; unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kB : ℝ) / 16))]
        have hexp_gap : Real.exp ((kA : ℝ) / 16) + 1 ≤ Real.exp ((kB : ℝ) / 16) := by
          have hk1 : ((kA : ℝ) + 1) / 16 ≤ (kB : ℝ) / 16 := by
            have : (kA : ℝ) + 1 ≤ (kB : ℝ) := by exact_mod_cast hkAB
            linarith
          have he16 : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
          have hA_exp : (90 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) := by
            have : (90 : ℝ) ≤ (SmallArithmetic.gridCut kA : ℝ) := by exact_mod_cast hA90
            linarith
          have hstep : Real.exp ((kA : ℝ) / 16) * (1 + 1 / 16) ≤ Real.exp ((kB : ℝ) / 16) := by
            calc Real.exp ((kA : ℝ) / 16) * (1 + 1 / 16)
                ≤ Real.exp ((kA : ℝ) / 16) * Real.exp (1 / 16) := mul_le_mul_of_nonneg_left he16 (Real.exp_pos _).le
              _ = Real.exp (((kA : ℝ) + 1) / 16) := (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
              _ ≤ Real.exp ((kB : ℝ) / 16) := Real.exp_le_exp.mpr hk1
          linarith
        have hltR : (SmallArithmetic.gridCut kA : ℝ) < (SmallArithmetic.gridCut kB : ℝ) := by linarith
        exact_mod_cast hltR
      generalize hgA : SmallArithmetic.gridCut kA = A at hA h2 hu hcutA hpA hA90 hAB_lt
      generalize hgB : SmallArithmetic.gridCut kB = B at hB h2 hu hcutB hpB hAB_lt
      have hu_eq : divCeil (((cB - cA) * (A + B) - (sB - sA)) * S12) (A * (B - 1)) = uB := Option.some.inj hu
      obtain ⟨hcard, hsum, _, _⟩ := primeBinList_card_sum_of_prefixStats (by omega) hAB_lt.le hpA hpB
      have hub_raw := primeBinList_density_sum_ub (A := A) (B := B) (by omega) hAB_lt
      dsimp only at hub_raw; rw [hcard, hsum] at hub_raw
      refine ⟨hk72, hkAB, hk272, ?_⟩
      rw [hcutA, hcutB, ← hu_eq]
      refine hub_raw.trans ?_
      have hden_pos : 0 < A * (B - 1) := Nat.mul_pos (by omega) (by omega)
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := ((cB - cA) * (A + B) - (sB - sA)) * S12)
        (b := A * (B - 1)) hden_pos) hS12.le
      refine (le_of_eq ?_).trans hc
      rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      have hA_R : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
      have hB1_R : (0 : ℝ) < (B : ℝ) - 1 := by
        have : (90 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA90
        have : (A : ℝ) < (B : ℝ) := by exact_mod_cast hAB_lt
        linarith
      field_simp [hS12.ne', hA_R.ne', hB1_R.ne']
private theorem sumStep2Aux_sound {f : ℕ → ℕ → Option ℕ} {kB : ℕ}
    (hf : ∀ a b v, f a b = some v →
      ((primeBinList (CellSpec.cut a) (CellSpec.cut b)).map primeDensity).sum ≤ (v : ℝ) / (S12 : ℝ)) :
    ∀ (fuel cur val : ℕ), kB - cur ≤ fuel →
      sumStep2Aux f kB fuel cur = some val →
      ((primeBinList (CellSpec.cut cur) (CellSpec.cut kB)).map primeDensity).sum ≤ (val : ℝ) / (S12 : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur val hle h
    have hge : kB ≤ cur := by omega
    simp only [sumStep2Aux] at h
    have hv : val = 0 := (Option.some.inj h).symm; subst hv
    rw [primeBinList_map_sum, Nat.cast_zero, zero_div]
    have hcut : CellSpec.cut kB ≤ CellSpec.cut cur := by
      unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hge) (by norm_num)))
    have hemp : Finset.Ioc (CellSpec.cut cur) (CellSpec.cut kB) = ∅ := by ext p; simp; omega
    rw [hemp]; simp
  | succ m ih =>
    intro cur val hle h
    simp only [sumStep2Aux] at h
    by_cases hge : kB ≤ cur
    · rw [ite_eq_left hge] at h
      have hv : val = 0 := (Option.some.inj h).symm; subst hv
      rw [primeBinList_map_sum, Nat.cast_zero, zero_div]
      have hcut : CellSpec.cut kB ≤ CellSpec.cut cur := by
        unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hge) (by norm_num)))
      have hemp : Finset.Ioc (CellSpec.cut cur) (CellSpec.cut kB) = ∅ := by ext p; simp; omega
      rw [hemp]; simp
    · rw [ite_eq_right hge] at h
      set nxt := min kB (cur + 2)
      cases hv1 : f cur nxt with
      | none => simp [hv1] at h
      | some v1 =>
        simp only [hv1] at h
        cases hvr : sumStep2Aux f kB m nxt with
        | none => simp [hvr] at h
        | some vr =>
          simp only [hvr] at h
          have hv_eq : v1 + vr = val := Option.some.inj h
          have hb1 := hf cur nxt v1 hv1
          have hbr := ih nxt vr (by omega) hvr
          have hcut1 : CellSpec.cut cur ≤ CellSpec.cut nxt := by
            unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : cur ≤ nxt)) (by norm_num)))
          have hcut2 : CellSpec.cut nxt ≤ CellSpec.cut kB := by
            unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : nxt ≤ kB)) (by norm_num)))
          have hsp : ((primeBinList (CellSpec.cut cur) (CellSpec.cut kB)).map primeDensity).sum =
              ((primeBinList (CellSpec.cut cur) (CellSpec.cut nxt)).map primeDensity).sum +
              ((primeBinList (CellSpec.cut nxt) (CellSpec.cut kB)).map primeDensity).sum := by
            rw [primeBinList_map_sum, primeBinList_map_sum, primeBinList_map_sum]
            have hu : (Finset.Ioc (CellSpec.cut cur) (CellSpec.cut kB)).filter Nat.Prime =
                (Finset.Ioc (CellSpec.cut cur) (CellSpec.cut nxt)).filter Nat.Prime ∪
                (Finset.Ioc (CellSpec.cut nxt) (CellSpec.cut kB)).filter Nat.Prime := by
              ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨ha, hb⟩, hp⟩
                by_cases hm : p ≤ CellSpec.cut nxt
                · exact Or.inl ⟨⟨ha, hm⟩, hp⟩
                · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
              · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
                · exact ⟨⟨ha, hb.trans hcut2⟩, hp⟩
                · exact ⟨⟨hcut1.trans_lt ha, hb⟩, hp⟩
            have hd : Disjoint ((Finset.Ioc (CellSpec.cut cur) (CellSpec.cut nxt)).filter Nat.Prime)
                ((Finset.Ioc (CellSpec.cut nxt) (CellSpec.cut kB)).filter Nat.Prime) :=
              Finset.disjoint_left.mpr fun p h1 h2 => by
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
                have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
            rw [hu, Finset.sum_union hd]
          rw [← hv_eq, Nat.cast_add, add_div, hsp]
          exact add_le_add hb1 hbr
theorem bitmapDensitySumUB12_sound {kA kB val : ℕ}
    (h : bitmapDensitySumUB12 kA kB = some val) :
    72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 ∧
    ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map primeDensity).sum ≤ (val : ℝ) / (S12 : ℝ) := by
  unfold bitmapDensitySumUB12 at h
  by_cases hc : 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272
  · rw [show (!(decide (72 ≤ kA ∧ kA < kB ∧ kB ≤ 272))) = false by rw [decide_eq_true hc]; rfl,
      ite_eq_right (by decide)] at h
    exact ⟨hc.1, hc.2.1, hc.2.2,
      sumStep2Aux_sound (fun _ _ _ hv => (bitmapDensityUB12_sound hv).2.2.2) (kB - kA) kA val le_rfl h⟩
  · rw [show (!(decide (72 ≤ kA ∧ kA < kB ∧ kB ≤ 272))) = true by rw [decide_eq_false hc]; rfl,
      ite_eq_left rfl] at h; simp at h
theorem recipPrimeUB12_sound (H : ChenMidRange.GRH) {a256 b256 val : ℕ}
    (hcap : b256 ≤ 2 ^ 25 * max 1 a256)
    (h : recipPrimeUB12 a256 b256 = some val) :
    (∑ p ∈ (Finset.Ioc (cut256 a256) (cut256 b256)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (val : ℝ) / (S12 : ℝ) := by
  have hstep_dens : ∀ A B : ℕ, 2 ≤ A →
      (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      ((primeBinList A B).map primeDensity).sum := fun A B hA => sum_recip_le_primeDensity_sum hA
  unfold recipPrimeUB12 at h
  by_cases hle : b256 ≤ a256
  · rw [ite_eq_left hle] at h
    have hv : val = 0 := (Option.some.inj h).symm
    subst hv
    have hemp : Finset.Ioc (cut256 a256) (cut256 b256) = ∅ := by
      have hm := cut256_mono hle; ext p; simp; omega
    rw [hemp]; simp
  · rw [ite_eq_right hle] at h
    by_cases hrh : 4352 ≤ a256
    · rw [ite_eq_left hrh] at h
      have hv : densityRH_UB12 a256 b256 = val := Option.some.inj h
      rw [← hv]
      have hA2 : 2 ≤ cut256 a256 := by have := cut256_ge_24M hrh; omega
      have hcap' : b256 ≤ 2 ^ 25 * a256 := by simpa [show max 1 a256 = a256 by omega] using hcap
      exact (hstep_dens _ _ hA2).trans (densityRH12_sound H hrh (by omega) hcap').2
    · rw [ite_eq_right hrh] at h
      by_cases hbm : b256 ≤ 4352
      · rw [ite_eq_left hbm] at h
        split_ifs at h with hmod
        obtain ⟨hmA, hmB⟩ := hmod
        have ha_eq : 16 * (a256 / 16) = a256 := by
          have := Nat.div_add_mod a256 16; change a256 % 16 = 0 at hmA; omega
        have hb_eq : 16 * (b256 / 16) = b256 := by
          have := Nat.div_add_mod b256 16; change b256 % 16 = 0 at hmB; omega
        have hbd := bitmapDensitySumUB12_sound h
        rw [← ha_eq, ← hb_eq, cut256_mul16, cut256_mul16]
        have hA2 : 2 ≤ CellSpec.cut (a256 / 16) := by
          have hm : CellSpec.cut 72 ≤ CellSpec.cut (a256 / 16) := by
            unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hbd.1) (by norm_num)))
          rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide), gridCut_72_eq] at hm; omega
        exact (hstep_dens _ _ hA2).trans hbd.2.2.2
      · rw [ite_eq_right hbm] at h
        split_ifs at h with hmod
        cases h1 : bitmapDensitySumUB12 (a256 / 16) 272 with
        | none => simp [h1] at h
        | some v1 =>
          simp only [h1] at h
          have hv : v1 + densityRH_UB12 4352 b256 = val := Option.some.inj h
          have ha_eq : 16 * (a256 / 16) = a256 := by
            have := Nat.div_add_mod a256 16; change a256 % 16 = 0 at hmod; omega
          have hbd1 := bitmapDensitySumUB12_sound h1
          have hA2 : 2 ≤ cut256 a256 := by
            rw [← ha_eq, cut256_mul16]
            have hm : CellSpec.cut 72 ≤ CellSpec.cut (a256 / 16) := by
              unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hbd1.1) (by norm_num)))
            rw [SmallArithmetic.gridCut_eq (k := 72) (by decide) (by decide), gridCut_72_eq] at hm; omega
          have hpart1 : (∑ p ∈ (Finset.Ioc (cut256 a256) (cut256 4352)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
              (v1 : ℝ) / (S12 : ℝ) := by
            have h4352 : cut256 4352 = CellSpec.cut 272 := by
              rw [show (4352 : ℕ) = 16 * 272 by decide, cut256_mul16]
            rw [← ha_eq, cut256_mul16, h4352]
            exact (hstep_dens _ _ (by rwa [← ha_eq, cut256_mul16] at hA2)).trans hbd1.2.2.2
          have hpart2 : (∑ p ∈ (Finset.Ioc (cut256 4352) (cut256 b256)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
              (densityRH_UB12 4352 b256 : ℝ) / (S12 : ℝ) := by
            have hA2' : 2 ≤ cut256 4352 := by have := cut256_ge_24M le_rfl; omega
            have hcap2 : b256 ≤ 2 ^ 25 * 4352 := by
              have : a256 < 4352 := by omega
              have : max 1 a256 ≤ 4352 := by omega
              nlinarith
            exact (hstep_dens _ _ hA2').trans (densityRH12_sound H le_rfl (by omega) hcap2).2
          have hsplit : (Finset.Ioc (cut256 a256) (cut256 b256)).filter Nat.Prime =
              (Finset.Ioc (cut256 a256) (cut256 4352)).filter Nat.Prime ∪
              (Finset.Ioc (cut256 4352) (cut256 b256)).filter Nat.Prime := by
            have hle1 : cut256 a256 ≤ cut256 4352 := cut256_mono (by omega)
            have hle2 : cut256 4352 ≤ cut256 b256 := cut256_mono (by omega)
            ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
            constructor
            · rintro ⟨⟨h1', h2'⟩, hp⟩
              by_cases hmid : p ≤ cut256 4352
              · exact Or.inl ⟨⟨h1', hmid⟩, hp⟩
              · exact Or.inr ⟨⟨by omega, h2'⟩, hp⟩
            · rintro (⟨⟨h1', h2'⟩, hp⟩ | ⟨⟨h1', h2'⟩, hp⟩)
              · exact ⟨⟨h1', h2'.trans hle2⟩, hp⟩
              · exact ⟨⟨lt_of_le_of_lt hle1 h1', h2'⟩, hp⟩
          have hdisj : Disjoint ((Finset.Ioc (cut256 a256) (cut256 4352)).filter Nat.Prime)
              ((Finset.Ioc (cut256 4352) (cut256 b256)).filter Nat.Prime) := by
            refine Finset.disjoint_left.mpr fun p h1' h2' => ?_
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1').1).2
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2').1).1; omega
          rw [hsplit, Finset.sum_union hdisj, ← hv, Nat.cast_add, add_div]
          exact add_le_add hpart1 hpart2
private theorem gq1DivExpRH12_r3_le {kA kB eA eB : ℕ}
    (h272 : 272 ≤ kA) (hAB : kA < kB)
    (heA : Real.exp (-(kA : ℝ) / 32) ≤ (eA : ℝ) / (S12 : ℝ))
    (heB : Real.exp (-(kB : ℝ) / 32) ≤ (eB : ℝ) / (S12 : ℝ))
    (hB_exp : Real.sqrt (CellSpec.cut kB : ℝ) ≤ Real.exp ((kB : ℝ) / 32))
    (hsqA_lb : (999999 / 1000000 : ℝ) * Real.exp ((kA : ℝ) / 32) ≤ Real.sqrt (CellSpec.cut kA : ℝ)) :
    ((Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
      (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) +
        (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) / Real.exp ((kB : ℝ) / 32) ≤
    (divCeil (kB * (4 * eA + divCeil ((kB - kA + 32) * eB) 32)) 400 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hA24 := SwitchedPrincipalBridgeProto.cut_ge_24M h272
  have hA_R : (24154952 : ℝ) ≤ (CellSpec.cut kA : ℝ) := by exact_mod_cast hA24
  have hAB_cut : CellSpec.cut kA ≤ CellSpec.cut kB := by
    unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hAB.le) (by norm_num)))
  have hexpB_pos : 0 < Real.exp ((kB : ℝ) / 32) := Real.exp_pos _
  have hlogB_ub : Real.log (CellSpec.cut kB : ℝ) ≤ (kB : ℝ) / 16 :=
    (SwitchedPrincipalBridgeProto.cut_log_bounds (k := kB) (by omega)).2
  have hpi8 : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]
  have hpf : Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi) ≤ (kB : ℝ) / 400 :=
    (div_le_div_of_nonneg_right hlogB_ub (by positivity)).trans
      ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi8).trans_eq (by ring))
  have hsqBA : 2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) ≤
      4 * ((eA : ℝ) / (S12 : ℝ)) := by
    rw [Real.sqrt_div (by linarith)]
    have h1 : Real.sqrt (CellSpec.cut kB : ℝ) / Real.sqrt (CellSpec.cut kA : ℝ) / Real.exp ((kB : ℝ) / 32) ≤
        2 * Real.exp (-(kA : ℝ) / 32) := by
      have hrew : Real.sqrt (CellSpec.cut kB : ℝ) / Real.sqrt (CellSpec.cut kA : ℝ) / Real.exp ((kB : ℝ) / 32) =
          (Real.sqrt (CellSpec.cut kB : ℝ) / Real.exp ((kB : ℝ) / 32)) * (1 / Real.sqrt (CellSpec.cut kA : ℝ)) := by ring
      rw [hrew]
      have hB1 : Real.sqrt (CellSpec.cut kB : ℝ) / Real.exp ((kB : ℝ) / 32) ≤ 1 := (div_le_one hexpB_pos).mpr hB_exp
      have hinvA : 1 / Real.sqrt (CellSpec.cut kA : ℝ) ≤ 2 * Real.exp (-(kA : ℝ) / 32) := by
        rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos _)]
        nlinarith [hsqA_lb, Real.exp_pos ((kA : ℝ) / 32)]
      exact (mul_le_of_le_one_left (by positivity) hB1).trans hinvA
    have h2 : 2 * (Real.sqrt (CellSpec.cut kB : ℝ) / Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) =
        2 * (Real.sqrt (CellSpec.cut kB : ℝ) / Real.sqrt (CellSpec.cut kA : ℝ) / Real.exp ((kB : ℝ) / 32)) := by ring
    rw [h2]
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left heA (by norm_num : (0 : ℝ) ≤ 4)]
  have hlogBA : ((1 / 2 : ℝ) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 32) ≤
      (divCeil ((kB - kA + 32) * eB) 32 : ℝ) / (S12 : ℝ) := by
    have hlog_le : Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) ≤ ((kB - kA : ℕ) : ℝ) / 16 + 2 := by
      have hBpos : (0 : ℝ) < (CellSpec.cut kB : ℝ) := by exact_mod_cast (show 0 < CellSpec.cut kB by omega)
      rw [Real.log_div hBpos.ne' (by linarith)]
      have hlogA1 : (kA : ℝ) / 16 - 2 ≤ Real.log (CellSpec.cut kA : ℝ) := by
        have hbd := SwitchedPrincipalBridgeProto.cut_log_bounds (k := kA) (by omega)
        have h2 : 2 / Real.exp ((kA : ℝ) / 16) ≤ 2 := by
          have : (1 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) := Real.one_le_exp (by positivity)
          rw [div_le_iff₀ (Real.exp_pos _)]; linarith
        linarith [hbd.1]
      rw [Nat.cast_sub hAB.le]; linarith
    have h1 : ((1 / 2 : ℝ) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 32) ≤
        (((kB - kA + 32 : ℕ) : ℝ) / 32) * ((eB : ℝ) / (S12 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_div]
      have hnn : 0 ≤ (1 / 2 : ℝ) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) := by
        have : (1 : ℝ) ≤ (CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ) :=
          (one_le_div (by linarith)).mpr (by exact_mod_cast hAB_cut)
        exact mul_nonneg (by norm_num) (Real.log_nonneg this)
      have hhalf : (1 / 2 : ℝ) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) ≤
          ((kB - kA + 32 : ℕ) : ℝ) / 32 := by rw [Nat.cast_add]; norm_num only [Nat.cast_ofNat]; linarith
      exact mul_le_mul hhalf heB (Real.exp_pos _).le (by positivity)
    refine h1.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := (kB - kA + 32) * eB) (b := 32) (by decide)) hS12.le
    refine (le_of_eq ?_).trans hc; rw [Nat.cast_mul]; norm_num only [Nat.cast_ofNat]; ring
  have hmul : ((Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) +
          (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) / Real.exp ((kB : ℝ) / 32) ≤
      ((kB : ℝ) / 400) * (4 * ((eA : ℝ) / (S12 : ℝ)) + (divCeil ((kB - kA + 32) * eB) 32 : ℝ) / (S12 : ℝ)) := by
    have hrew : ((Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
          (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) +
            (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) / Real.exp ((kB : ℝ) / 32) =
        (Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
          (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) +
            ((1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 32)) := by ring
    rw [hrew]
    have hsum_nn : 0 ≤ 2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) +
        ((1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ))) / Real.exp ((kB : ℝ) / 32) := by
      have : (1 : ℝ) ≤ (CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ) :=
        (one_le_div (by linarith)).mpr (by exact_mod_cast hAB_cut)
      have := Real.log_nonneg this
      positivity
    exact mul_le_mul hpf (add_le_add hsqBA hlogBA) hsum_nn (by positivity)
  refine hmul.trans ?_
  have hc := div_le_div_of_nonneg_right (divCeil_sound (a := kB * (4 * eA + divCeil ((kB - kA + 32) * eB) 32)) (b := 400) (by decide)) hS12.le
  refine (le_of_eq ?_).trans hc
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul]; norm_num only [Nat.cast_ofNat]; ring
theorem gq1DivExpRH12_sound (H : ChenMidRange.GRH) {kA kB : ℕ}
    (h272 : 272 ≤ kA) (hAB : kA < kB) (hcap : kB ≤ 2 ^ 25 * kA) :
    ((primeBinList (CellSpec.cut kA) (CellSpec.cut kB)).map g_q1).sum / Real.exp ((kB : ℝ) / 32) ≤
      (gq1DivExpRH12 kA kB : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hA24 := SwitchedPrincipalBridgeProto.cut_ge_24M h272
  have hAB_cut : CellSpec.cut kA ≤ CellSpec.cut kB := by
    unfold CellSpec.cut; exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hAB.le) (by norm_num)))
  have hdens := densityRH12_sound H (a256 := 16 * kA) (b256 := 16 * kB) (by omega) (by omega) (by omega)
  rw [cut256_mul16, cut256_mul16] at hdens
  have hinvsq := primeBinList_inv_sqrt_rh H (A := CellSpec.cut kA) (B := CellSpec.cut kB) (by omega) hAB_cut
  have hgq := primeBinList_gq1_rh (A := CellSpec.cut kA) (B := CellSpec.cut kB) (by omega) hdens.2 hinvsq
  have hA_R : (24154952 : ℝ) ≤ (CellSpec.cut kA : ℝ) := by exact_mod_cast hA24
  have hsqrt2 : Real.sqrt (2 * ((CellSpec.cut kA : ℝ) + 1) / (CellSpec.cut kA : ℝ)) ≤ (1414214 / 1000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    rw [div_le_iff₀ (by linarith)]; norm_num; linarith
  have hexpB_pos : 0 < Real.exp ((kB : ℝ) / 32) := Real.exp_pos _
  have heB : Real.exp (-(kB : ℝ) / 32) ≤ (expUB64 (2 * kB) : ℝ) / (S12 : ℝ) := by
    have heq : -(kB : ℝ) / 32 = -((2 * kB : ℕ) : ℝ) / 64 := by push_cast; ring
    rw [heq]; exact expUB64_sound _
  have heA : Real.exp (-(kA : ℝ) / 32) ≤ (expUB64 (2 * kA) : ℝ) / (S12 : ℝ) := by
    have heq : -(kA : ℝ) / 32 = -((2 * kA : ℕ) : ℝ) / 64 := by push_cast; ring
    rw [heq]; exact expUB64_sound _
  have heDiff : (expLB64 (2 * (kB - kA)) : ℝ) / (S12 : ℝ) ≤ Real.exp (-((kB - kA : ℕ) : ℝ) / 32) := by
    have heq : -((kB - kA : ℕ) : ℝ) / 32 = -((2 * (kB - kA) : ℕ) : ℝ) / 64 := by push_cast; ring
    rw [heq]; exact expLB64_sound _
  have hB_exp : Real.sqrt (CellSpec.cut kB : ℝ) ≤ Real.exp ((kB : ℝ) / 32) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * ((kB : ℝ) / 32) = (kB : ℝ) / 16 := by push_cast; ring
    rw [h1]; unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hA_exp_lb : Real.exp ((kA : ℝ) / 16) * (1 - 1 / 1000000) ≤ (CellSpec.cut kA : ℝ) := by
    have hgt : Real.exp ((kA : ℝ) / 16) - 1 < (CellSpec.cut kA : ℝ) := by
      unfold CellSpec.cut; linarith [Nat.lt_floor_add_one (Real.exp ((kA : ℝ) / 16))]
    have hex : (24154952 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) :=
      hA_R.trans (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
    linarith
  have hsqA_lb : (999999 / 1000000 : ℝ) * Real.exp ((kA : ℝ) / 32) ≤ Real.sqrt (CellSpec.cut kA : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by linarith), mul_pow, ← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * ((kA : ℝ) / 32) = (kA : ℝ) / 16 := by push_cast; ring
    rw [h1]
    have hsq : (999999 / 1000000 : ℝ) ^ 2 ≤ 1 - 1 / 1000000 := by norm_num
    nlinarith [Real.exp_pos ((kA : ℝ) / 16)]
  have hlogA_lb : ((1000 * kA - 1 : ℕ) : ℝ) / 16000 ≤ Real.log (CellSpec.cut kA : ℝ) := by
    have hbd := SwitchedPrincipalBridgeProto.cut_log_bounds (k := kA) (by omega)
    have hex : (24154952 : ℝ) ≤ Real.exp ((kA : ℝ) / 16) :=
      hA_R.trans (by unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le)
    have h2e : 2 / Real.exp ((kA : ℝ) / 16) ≤ 1 / 16000 := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [Nat.cast_sub (by omega : 1 ≤ 1000 * kA)]; push_cast; linarith [hbd.1]
  have hlogA_pos : 0 < Real.log (CellSpec.cut kA : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((1000 * kA - 1 : ℕ) : ℝ) / 16000 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 1000 * kA)]; push_cast
      have hkA_R : (272 : ℝ) ≤ (kA : ℝ) := by exact_mod_cast h272
      linarith
    linarith
  have hlogB_ub : Real.log (CellSpec.cut kB : ℝ) ≤ (kB : ℝ) / 16 :=
    (SwitchedPrincipalBridgeProto.cut_log_bounds (k := kB) (by omega)).2
  have hpi8 : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]

  unfold gq1DivExpRH12; dsimp only
  generalize heB_def : expUB64 (2 * kB) = eB at heB ⊢
  generalize heA_def : expUB64 (2 * kA) = eA at heA ⊢
  generalize heD_def : expLB64 (2 * (kB - kA)) = eDiff at heDiff ⊢
  generalize hB_def : densityRH_UB12 (16 * kA) (16 * kB) = B_ub at hdens hgq ⊢
  have ht1 : ((B_ub : ℝ) / (S12 : ℝ)) / Real.exp ((kB : ℝ) / 32) ≤ (divCeil (B_ub * eB) S12 : ℝ) / (S12 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_div]
    have h1 := mul_le_mul_of_nonneg_left heB (by positivity : (0 : ℝ) ≤ (B_ub : ℝ) / (S12 : ℝ))
    have h2 := div_le_div_of_nonneg_right (divCeil_sound (a := B_ub * eB) (b := S12) (by unfold S12; decide)) hS12.le
    exact h1.trans (le_trans (le_of_eq (by push_cast; ring)) h2)
  set subDiff := (eDiff * 999999) / 1000000
  set oneMinus := S12 - min S12 subDiff
  have hr1 : (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
      Real.exp ((kB : ℝ) / 32) ≤ (divCeil (32000 * oneMinus) (1000 * kA - 1) : ℝ) / (S12 : ℝ) := by
    have hrat : (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) ≤
        (oneMinus : ℝ) / (S12 : ℝ) := by
      have hdiff_lb : (subDiff : ℝ) / (S12 : ℝ) ≤ (999999 / 1000000 : ℝ) * Real.exp (-((kB - kA : ℕ) : ℝ) / 32) := by
        have hfl := div_le_div_of_nonneg_right (divFloor_sound (a := eDiff * 999999) (b := 1000000) (by decide)) hS12.le
        refine hfl.trans ?_
        have hm := mul_le_mul_of_nonneg_left heDiff (by norm_num : (0 : ℝ) ≤ 999999 / 1000000)
        refine (le_of_eq ?_).trans hm; push_cast; ring
      have hAB_ratio : (999999 / 1000000 : ℝ) * Real.exp (-((kB - kA : ℕ) : ℝ) / 32) ≤
          Real.sqrt (CellSpec.cut kA : ℝ) / Real.exp ((kB : ℝ) / 32) := by
        rw [le_div_iff₀ hexpB_pos, mul_assoc, ← Real.exp_add]
        have hsum : -((kB - kA : ℕ) : ℝ) / 32 + (kB : ℝ) / 32 = (kA : ℝ) / 32 := by
          rw [Nat.cast_sub hAB.le]; ring
        rw [hsum]; exact hsqA_lb
      have hnum : (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) ≤
          1 - (subDiff : ℝ) / (S12 : ℝ) := by
        rw [sub_div]
        have hB1 : Real.sqrt (CellSpec.cut kB : ℝ) / Real.exp ((kB : ℝ) / 32) ≤ 1 := (div_le_one hexpB_pos).mpr hB_exp
        linarith
      by_cases hleS : S12 ≤ subDiff
      · have : (1 : ℝ) ≤ (subDiff : ℝ) / (S12 : ℝ) := (one_le_div hS12).mpr (by exact_mod_cast hleS)
        have hneg : (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32) ≤ 0 := by linarith
        exact hneg.trans (by positivity)
      · have hsub_le : subDiff ≤ S12 := le_of_not_ge hleS
        have hmin : min S12 subDiff = subDiff := Nat.min_eq_right hsub_le
        have hsub_eq : (oneMinus : ℝ) / (S12 : ℝ) = 1 - (subDiff : ℝ) / (S12 : ℝ) := by
          dsimp only [oneMinus]; rw [hmin, Nat.cast_sub hsub_le, sub_div, div_self hS12.ne']
        rw [hsub_eq]; exact hnum
    have hstep : (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
        Real.exp ((kB : ℝ) / 32) ≤ 2 * ((oneMinus : ℝ) / (S12 : ℝ)) / (((1000 * kA - 1 : ℕ) : ℝ) / 16000) := by
      have hrew : (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
          Real.exp ((kB : ℝ) / 32) =
          (2 * ((Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.exp ((kB : ℝ) / 32))) /
            Real.log (CellSpec.cut kA : ℝ) := by ring
      rw [hrew]
      have hden_pos : (0 : ℝ) < ((1000 * kA - 1 : ℕ) : ℝ) / 16000 := by
        have : 0 < 1000 * kA - 1 := by omega
        exact div_pos (by exact_mod_cast this) (by norm_num)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num)) hlogA_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hden_pos hlogA_lb)
    refine hstep.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 32000 * oneMinus) (b := 1000 * kA - 1) (by omega)) hS12.le
    refine (le_of_eq ?_).trans hc
    have hne : ((1000 * kA - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 1000 * kA - 1 ≠ 0 by omega)
    push_cast; field_simp [hne, hS12.ne']; ring
  have hr2 : ((1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
      Real.exp ((kB : ℝ) / 32) ≤ (divCeil (eA * eB) (8 * S12) : ℝ) / (S12 : ℝ) := by
    have hlog16 : (16 : ℝ) ≤ Real.log (CellSpec.cut kA : ℝ) := by
      have : (16 : ℝ) ≤ ((1000 * kA - 1 : ℕ) : ℝ) / 16000 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 1000 * kA)]; push_cast
        have hkA_R : (272 : ℝ) ≤ (kA : ℝ) := by exact_mod_cast h272
        linarith
      linarith
    have hinvA : 1 / Real.sqrt (CellSpec.cut kA : ℝ) ≤ 2 * Real.exp (-(kA : ℝ) / 32) := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos _)]
      nlinarith [hsqA_lb, Real.exp_pos ((kA : ℝ) / 32)]
    have h1 : (1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ) ≤
        (2 * Real.exp (-(kA : ℝ) / 32)) / 16 := by
      have hnum : 1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ) ≤ 2 * Real.exp (-(kA : ℝ) / 32) := by
        have : (0 : ℝ) ≤ 1 / Real.sqrt (CellSpec.cut kB : ℝ) := by positivity
        linarith
      exact (div_le_div_of_nonneg_right hnum hlogA_pos.le).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog16)
    have h2 : ((1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ)) /
        Real.exp ((kB : ℝ) / 32) ≤ ((eA : ℝ) / (S12 : ℝ)) * ((eB : ℝ) / (S12 : ℝ)) / 8 := by
      have h1' := div_le_div_of_nonneg_right h1 hexpB_pos.le
      rw [div_eq_mul_inv (2 * Real.exp (-(kA : ℝ) / 32) / 16), ← Real.exp_neg, ← neg_div] at h1'
      have hm := mul_le_mul heA heB (Real.exp_pos _).le (by positivity)
      linarith
    refine h2.trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := eA * eB) (b := 8 * S12) (by unfold S12; decide)) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; ring
  have hr3 := gq1DivExpRH12_r3_le h272 hAB heA heB hB_exp hsqA_lb
  have hdiv_all := div_le_div_of_nonneg_right hgq hexpB_pos.le
  refine hdiv_all.trans ?_
  rw [add_div, mul_div_assoc]
  have hR_nn : 0 ≤ (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
      (1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
      (Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) + (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) /
      Real.exp ((kB : ℝ) / 32) := by
    have h1 : Real.sqrt (CellSpec.cut kA : ℝ) ≤ Real.sqrt (CellSpec.cut kB : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hAB_cut)
    have h2 : 1 / Real.sqrt (CellSpec.cut kB : ℝ) ≤ 1 / Real.sqrt (CellSpec.cut kA : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) h1
    have h3 : (1 : ℝ) ≤ (CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ) :=
      (one_le_div (by linarith)).mpr (by exact_mod_cast hAB_cut)
    have h4 := Real.log_nonneg h3
    have h5 : 0 ≤ Real.log (CellSpec.cut kB : ℝ) := Real.log_natCast_nonneg _
    have h6 : 0 ≤ (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ))) / Real.log (CellSpec.cut kA : ℝ) :=
      div_nonneg (by linarith) hlogA_pos.le
    have h7 : 0 ≤ (1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ) :=
      div_nonneg (by linarith) hlogA_pos.le
    have h8 : 0 ≤ (Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) + (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ))) :=
      mul_nonneg (by positivity) (by positivity)
    exact div_nonneg (by linarith) hexpB_pos.le
  set r1v := divCeil (32000 * oneMinus) (1000 * kA - 1)
  set r2v := divCeil (eA * eB) (8 * S12)
  set r3v := divCeil (kB * (4 * eA + divCeil ((kB - kA + 32) * eB) 32)) 400
  have hR_le : (2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
      (1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
      (Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) + (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) /
      Real.exp ((kB : ℝ) / 32) ≤ ((r1v + r2v + r3v : ℕ) : ℝ) / (S12 : ℝ) := by
    rw [add_div, add_div, Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact add_le_add (add_le_add hr1 hr2) hr3
  have ht2 : Real.sqrt (2 * ((CellSpec.cut kA : ℝ) + 1) / (CellSpec.cut kA : ℝ)) *
      ((2 * (Real.sqrt (CellSpec.cut kB : ℝ) - Real.sqrt (CellSpec.cut kA : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
        (1 / Real.sqrt (CellSpec.cut kA : ℝ) - 1 / Real.sqrt (CellSpec.cut kB : ℝ)) / Real.log (CellSpec.cut kA : ℝ) +
        (Real.log (CellSpec.cut kB : ℝ) / (8 * Real.pi)) *
          (2 * Real.sqrt ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)) + (1 / 2) * Real.log ((CellSpec.cut kB : ℝ) / (CellSpec.cut kA : ℝ)))) /
        Real.exp ((kB : ℝ) / 32)) ≤
      (divCeil (1414214 * (r1v + r2v + r3v)) 1000000 : ℝ) / (S12 : ℝ) := by
    refine (mul_le_mul hsqrt2 hR_le hR_nn (by norm_num)).trans ?_
    have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 1414214 * (r1v + r2v + r3v)) (b := 1000000) (by decide)) hS12.le
    refine (le_of_eq ?_).trans hc; push_cast; ring
  rw [Nat.cast_add]
  have hrad : ((divCeil (B_ub * eB) S12 : ℝ) + (divCeil (1414214 * (r1v + r2v + r3v)) 1000000 : ℝ)) / (S12 : ℝ) =
      (divCeil (B_ub * eB) S12 : ℝ) / (S12 : ℝ) + (divCeil (1414214 * (r1v + r2v + r3v)) 1000000 : ℝ) / (S12 : ℝ) := add_div _ _ _
  rw [hrad]
  exact add_le_add ht1 ht2
theorem errPk_errQk_Mid12_sound {u64 : ℕ} (hu16 : 1024 ≤ u64) (k : ℕ) :
    errPkReal ((u64 : ℝ) / 64) k ≤ (errPkMid12 u64 k : ℝ) / (S12 : ℝ) ∧
    errQkReal ((u64 : ℝ) / 64) k ≤ (errQkMid12 u64 k : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold errPkMid12 errQkMid12
  by_cases hlt : u64 < 2048
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    have hraw := errPk_errQk_Nat12_sound hu16 le_rfl k
    unfold errPkReal errQkReal
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk1]
    exact ⟨(le_of_eq (by ring)).trans hraw.1, (le_of_eq (by ring)).trans hraw.2⟩
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have he1 : Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤ (expUB64 (u64 / 2) : ℝ) / (S12 : ℝ) := by
      have hd : ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) / 2 := by
        have : 2 * (u64 / 2) ≤ u64 := Nat.mul_div_le u64 2
        have : (2 : ℝ) * ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) := by exact_mod_cast this
        linarith
      exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64_sound _)
    have he2 : Real.exp (-(((k + 1 : ℕ) : ℝ)) * ((u64 : ℝ) / 64 - 8)) ≤
        (expUB64 ((k + 1) * (u64 - 512)) : ℝ) / (S12 : ℝ) := by
      have hsub : (((k + 1) * (u64 - 512) : ℕ) : ℝ) / 64 = ((k + 1 : ℕ) : ℝ) * ((u64 : ℝ) / 64 - 8) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 512 ≤ u64)]; push_cast; ring
      have hle : -(((k + 1 : ℕ) : ℝ)) * ((u64 : ℝ) / 64 - 8) = -(((k + 1) * (u64 - 512) : ℕ) : ℝ) / 64 := by
        rw [neg_div, hsub]; ring
      rw [hle]; exact expUB64_sound _
    constructor
    · unfold errPkReal; dsimp only
      have hc : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25 = (4 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) * 25) := by
        field_simp [hk2.ne']; ring
      have ht1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * ((u64 : ℝ) / 64) / 25 * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
          (divCeil ((4 * k + 1) * u64 * expUB64 (u64 / 2)) ((2 * k + 1) * 1600) : ℝ) / (S12 : ℝ) := by
        have h1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * ((u64 : ℝ) / 64) / 25 * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
            ((4 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) * 25)) * ((u64 : ℝ) / 64) * ((expUB64 (u64 / 2) : ℝ) / (S12 : ℝ)) := by
          rw [← hc]
          have hrew : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * ((u64 : ℝ) / 64) / 25 * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) =
              ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25 * ((u64 : ℝ) / 64)) * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_left he1 (by positivity)
        refine h1.trans ?_
        have hcl := div_le_div_of_nonneg_right (divCeil_sound (a := (4 * k + 1) * u64 * expUB64 (u64 / 2))
          (b := (2 * k + 1) * 1600) (by positivity)) hS12.le
        refine (le_of_eq ?_).trans hcl; push_cast; field_simp [hk2.ne', hS12.ne']; ring
      have hrhs : ((divCeil ((4 * k + 1) * u64 * expUB64 (u64 / 2)) ((2 * k + 1) * 1600) +
            2 * expUB64 ((k + 1) * (u64 - 512)) : ℕ) : ℝ) / (S12 : ℝ) =
          (divCeil ((4 * k + 1) * u64 * expUB64 (u64 / 2)) ((2 * k + 1) * 1600) : ℝ) / (S12 : ℝ) +
          2 * ((expUB64 ((k + 1) * (u64 - 512)) : ℝ) / (S12 : ℝ)) := by
        rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      rw [hrhs]
      exact add_le_add ((le_of_eq (by ring)).trans ht1) (mul_le_mul_of_nonneg_left he2 (by norm_num))
    · unfold errQkReal; dsimp only
      have hc : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25 =
          (82 * (k : ℝ) + 21) / (20 * (2 * (k : ℝ) + 1) * 25) := by
        field_simp [hk2.ne']; ring
      have ht1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * ((u64 : ℝ) / 64) ^ 2 / 25 *
            Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
          (divCeil ((82 * k + 21) * u64 * u64 * expUB64 (u64 / 2)) (20 * (2 * k + 1) * 4096 * 25) : ℝ) / (S12 : ℝ) := by
        have h1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * ((u64 : ℝ) / 64) ^ 2 / 25 *
              Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
            ((82 * (k : ℝ) + 21) / (20 * (2 * (k : ℝ) + 1) * 25)) * ((u64 : ℝ) / 64) ^ 2 *
              ((expUB64 (u64 / 2) : ℝ) / (S12 : ℝ)) := by
          rw [← hc]
          have hrew : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * ((u64 : ℝ) / 64) ^ 2 / 25 *
                Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) =
              ((1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25 * ((u64 : ℝ) / 64) ^ 2) *
                Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_left he1 (by positivity)
        refine h1.trans ?_
        have hcl := div_le_div_of_nonneg_right (divCeil_sound (a := (82 * k + 21) * u64 * u64 * expUB64 (u64 / 2))
          (b := 20 * (2 * k + 1) * 4096 * 25) (by positivity)) hS12.le
        refine (le_of_eq ?_).trans hcl; push_cast; field_simp [hk2.ne', hS12.ne']; ring
      have hrhs : ((divCeil ((82 * k + 21) * u64 * u64 * expUB64 (u64 / 2)) (20 * (2 * k + 1) * 4096 * 25) +
            2 * expUB64 ((k + 1) * (u64 - 512)) : ℕ) : ℝ) / (S12 : ℝ) =
          (divCeil ((82 * k + 21) * u64 * u64 * expUB64 (u64 / 2)) (20 * (2 * k + 1) * 4096 * 25) : ℝ) / (S12 : ℝ) +
          2 * ((expUB64 ((k + 1) * (u64 - 512)) : ℝ) / (S12 : ℝ)) := by
        rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
      rw [hrhs]
      exact add_le_add ((le_of_eq (by ring)).trans ht1) (mul_le_mul_of_nonneg_left he2 (by norm_num))
theorem pqRemMid12_sound {u64 : ℕ} (hu16 : 1024 ≤ u64) :
    P_rem_ub ((u64 : ℝ) / 64) ≤ (pRemMid12 u64 : ℝ) / (S12 : ℝ) ∧
    Q_rem_ub ((u64 : ℝ) / 64) ≤ (qRemMid12 u64 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hu64_pos : (0 : ℝ) < (u64 : ℝ) := by exact_mod_cast (show 0 < u64 by omega)
  have he1 : Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤ (expUB64 (u64 / 2) : ℝ) / (S12 : ℝ) := by
    have hd : ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) / 2 := by
      have : 2 * (u64 / 2) ≤ u64 := Nat.mul_div_le u64 2
      have : (2 : ℝ) * ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) := by exact_mod_cast this
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64_sound _)
  have he2 : Real.exp (-2 * ((u64 : ℝ) / 64 - 8)) ≤ (expUB64 (2 * (u64 - 512)) : ℝ) / (S12 : ℝ) := by
    have hsub : ((2 * (u64 - 512) : ℕ) : ℝ) / 64 = 2 * ((u64 : ℝ) / 64 - 8) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 512 ≤ u64)]; push_cast; ring
    have hle : -2 * ((u64 : ℝ) / 64 - 8) = -((2 * (u64 - 512) : ℕ) : ℝ) / 64 := by
      rw [neg_div, hsub]; ring
    rw [hle]; exact expUB64_sound _
  constructor
  · unfold P_rem_ub pRemMid12; dsimp only
    have h2 : 5 / (36 * ((u64 : ℝ) / 64) ^ 2) ≤ (divCeil (5120 * S12) (9 * u64 * u64) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 5120 * S12) (b := 9 * u64 * u64) (by positivity)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; field_simp [hu64_pos.ne', hS12.ne']; ring
    have h3 : 19 / (108 * ((u64 : ℝ) / 64) ^ 3) ≤ (divCeil (19 * 65536 * S12) (27 * u64 * u64 * u64) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 19 * 65536 * S12) (b := 27 * u64 * u64 * u64) (by positivity)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; field_simp [hu64_pos.ne', hS12.ne']; ring
    have h4 : 23 / (54 * ((u64 : ℝ) / 64) ^ 4) ≤ (divCeil (23 * 8388608 * S12) (27 * u64 * u64 * u64 * u64) : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 23 * 8388608 * S12) (b := 27 * u64 * u64 * u64 * u64) (by positivity)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; field_simp [hu64_pos.ne', hS12.ne']; ring
    have ht1 : (52 / 375 : ℝ) * ((u64 : ℝ) / 64) * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
        (divCeil (52 * u64 * expUB64 (u64 / 2)) (375 * 64) : ℝ) / (S12 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ (52 / 375 : ℝ) * ((u64 : ℝ) / 64))
      refine h1.trans ?_
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 52 * u64 * expUB64 (u64 / 2)) (b := 375 * 64) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; ring
    have ht2 : 4 * Real.exp (-2 * ((u64 : ℝ) / 64 - 8)) ≤ (4 * expUB64 (2 * (u64 - 512)) : ℝ) / (S12 : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he2 (by norm_num)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
    linarith
  · unfold Q_rem_ub qRemMid12; dsimp only
    have ht1 : (107 / 750 : ℝ) * ((u64 : ℝ) / 64) ^ 2 * Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤
        (divCeil (107 * u64 * u64 * expUB64 (u64 / 2)) (750 * 4096) : ℝ) / (S12 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ (107 / 750 : ℝ) * ((u64 : ℝ) / 64) ^ 2)
      refine h1.trans ?_
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := 107 * u64 * u64 * expUB64 (u64 / 2)) (b := 750 * 4096) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; ring
    have ht2 : 4 * Real.exp (-2 * ((u64 : ℝ) / 64 - 8)) ≤ (4 * expUB64 (2 * (u64 - 512)) : ℝ) / (S12 : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he2 (by norm_num)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
    linarith
theorem normPk_normQk_BoxNat12_sound {rLo64 rHi64 : ℕ} (hr16 : 1024 ≤ rLo64) (hrr : rLo64 ≤ rHi64) :
    (normPkLoBoxNat12 rLo64 rHi64 : ℝ) / (S12 : ℝ) ≤ max 0 (normPkLoBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64)) ∧
    normPkHi ((rLo64 : ℝ) / 64) 2 ≤ (normPkHi2BoxNat12 rLo64 : ℝ) / (S12 : ℝ) ∧
    (normQkLo1BoxNat12 rLo64 : ℝ) / (S12 : ℝ) ≤ max 0 (normQkLo ((rLo64 : ℝ) / 64) 1) ∧
    normQkHi ((rLo64 : ℝ) / 64) 2 ≤ (normQkHi2BoxNat12 rLo64 : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hrLo_nat : 0 < rLo64 := by omega
  have hrHi_nat : 0 < rHi64 := by omega
  have hrLo_pos : (0 : ℝ) < (rLo64 : ℝ) := by exact_mod_cast hrLo_nat
  have hrHi_pos : (0 : ℝ) < (rHi64 : ℝ) := by exact_mod_cast hrHi_nat
  have he1 := errPk_errQk_Mid12_sound hr16 1
  have he2 := errPk_errQk_Mid12_sound hr16 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold normPkLoBoxNat12 normPkLoBoxLB
    set p := (32 * S12) / rHi64 + (1024 * S12) / (rHi64 * rHi64) +
      (65536 * S12) / (rHi64 * rHi64 * rHi64) + (6291456 * S12) / (rHi64 * rHi64 * rHi64 * rHi64)
    by_cases hsub : p ≤ errPkMid12 rLo64 1
    · rw [Nat.sub_eq_zero_of_le hsub]; simp
    · refine le_trans ?_ (le_max_right _ _)
      rw [Nat.cast_sub (by omega), sub_div]
      have f1 := div_le_div_of_nonneg_right (divFloor_sound (a := 32 * S12) (b := rHi64) hrHi_nat) hS12.le
      have f2 := div_le_div_of_nonneg_right (divFloor_sound (a := 1024 * S12) (b := rHi64 * rHi64) (by positivity)) hS12.le
      have f3 := div_le_div_of_nonneg_right (divFloor_sound (a := 65536 * S12) (b := rHi64 * rHi64 * rHi64) (by positivity)) hS12.le
      have f4 := div_le_div_of_nonneg_right (divFloor_sound (a := 6291456 * S12) (b := rHi64 * rHi64 * rHi64 * rHi64) (by positivity)) hS12.le
      have hsum_le : (p : ℝ) / (S12 : ℝ) ≤
          (1 + 1 / (2 * ((rHi64 : ℝ) / 64)) + 2 / (2 * ((rHi64 : ℝ) / 64)) ^ 2) / (2 * ((rHi64 : ℝ) / 64)) +
          6 / (2 * ((rHi64 : ℝ) / 64)) ^ 4 := by
        have halg : (1 + 1 / (2 * ((rHi64 : ℝ) / 64)) + 2 / (2 * ((rHi64 : ℝ) / 64)) ^ 2) / (2 * ((rHi64 : ℝ) / 64)) =
            1 / (2 * ((rHi64 : ℝ) / 64)) + 1 / (2 * ((rHi64 : ℝ) / 64)) ^ 2 + 2 / (2 * ((rHi64 : ℝ) / 64)) ^ 3 := by
          field_simp [hrHi_pos.ne']
        rw [halg]
        have hp_eq : (p : ℝ) / (S12 : ℝ) =
            ((32 * S12 / rHi64 : ℕ) : ℝ) / (S12 : ℝ) + ((1024 * S12 / (rHi64 * rHi64) : ℕ) : ℝ) / (S12 : ℝ) +
            ((65536 * S12 / (rHi64 * rHi64 * rHi64) : ℕ) : ℝ) / (S12 : ℝ) +
            ((6291456 * S12 / (rHi64 * rHi64 * rHi64 * rHi64) : ℕ) : ℝ) / (S12 : ℝ) := by
          dsimp only [p]; simp only [Nat.cast_add, add_div]
        rw [hp_eq]
        push_cast at f1 f2 f3 f4
        have eq1 : (32 : ℝ) * (S12 : ℝ) / (rHi64 : ℝ) / (S12 : ℝ) = 1 / (2 * ((rHi64 : ℝ) / 64)) := by field_simp [hS12.ne', hrHi_pos.ne']; ring
        have eq2 : (1024 : ℝ) * (S12 : ℝ) / ((rHi64 : ℝ) * (rHi64 : ℝ)) / (S12 : ℝ) = 1 / (2 * ((rHi64 : ℝ) / 64)) ^ 2 := by field_simp [hS12.ne', hrHi_pos.ne']; ring
        have eq3 : (65536 : ℝ) * (S12 : ℝ) / ((rHi64 : ℝ) * (rHi64 : ℝ) * (rHi64 : ℝ)) / (S12 : ℝ) = 2 / (2 * ((rHi64 : ℝ) / 64)) ^ 3 := by field_simp [hS12.ne', hrHi_pos.ne']; ring
        have eq4 : (6291456 : ℝ) * (S12 : ℝ) / ((rHi64 : ℝ) * (rHi64 : ℝ) * (rHi64 : ℝ) * (rHi64 : ℝ)) / (S12 : ℝ) = 6 / (2 * ((rHi64 : ℝ) / 64)) ^ 4 := by field_simp [hS12.ne', hrHi_pos.ne']; ring
        rw [eq1] at f1; rw [eq2] at f2; rw [eq3] at f3; rw [eq4] at f4
        linarith
      have he1' := he1.1; unfold errPkReal at he1'; push_cast at he1' ⊢
      linarith
  · unfold normPkHi2BoxNat12 normPkHi; dsimp only
    have c1 := div_le_div_of_nonneg_right (divCeil_sound (a := 64 * S12) (b := 3 * rLo64) (by omega)) hS12.le
    have c2 := div_le_div_of_nonneg_right (divCeil_sound (a := 4096 * S12) (b := 9 * rLo64 * rLo64) (by positivity)) hS12.le
    have c3 := div_le_div_of_nonneg_right (divCeil_sound (a := 524288 * S12) (b := 27 * rLo64 * rLo64 * rLo64) (by positivity)) hS12.le
    have c4 := div_le_div_of_nonneg_right (divCeil_sound (a := 134217728 * S12) (b := 81 * rLo64 * rLo64 * rLo64 * rLo64) (by positivity)) hS12.le
    push_cast at c1 c2 c3 c4
    have eq1 : (64 : ℝ) * (S12 : ℝ) / (3 * (rLo64 : ℝ)) / (S12 : ℝ) = 1 / (3 * ((rLo64 : ℝ) / 64)) := by field_simp [hS12.ne', hrLo_pos.ne']
    have eq2 : (4096 : ℝ) * (S12 : ℝ) / (9 * (rLo64 : ℝ) * (rLo64 : ℝ)) / (S12 : ℝ) = 1 / (3 * ((rLo64 : ℝ) / 64)) ^ 2 := by field_simp [hS12.ne', hrLo_pos.ne']; ring
    have eq3 : (524288 : ℝ) * (S12 : ℝ) / (27 * (rLo64 : ℝ) * (rLo64 : ℝ) * (rLo64 : ℝ)) / (S12 : ℝ) = 2 / (3 * ((rLo64 : ℝ) / 64)) ^ 3 := by field_simp [hS12.ne', hrLo_pos.ne']; ring
    have eq4 : (134217728 : ℝ) * (S12 : ℝ) / (81 * (rLo64 : ℝ) * (rLo64 : ℝ) * (rLo64 : ℝ) * (rLo64 : ℝ)) / (S12 : ℝ) = 8 / (3 * ((rLo64 : ℝ) / 64)) ^ 4 := by field_simp [hS12.ne', hrLo_pos.ne']; norm_num
    rw [eq1] at c1; rw [eq2] at c2; rw [eq3] at c3; rw [eq4] at c4
    have h21_nat : ((2 + 1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h21_nat]
    have halg : (1 + 1 / (3 * ((rLo64 : ℝ) / 64)) + 2 / (3 * ((rLo64 : ℝ) / 64)) ^ 2) /
          (3 * ((rLo64 : ℝ) / 64)) + 8 / (3 * ((rLo64 : ℝ) / 64)) ^ 4 =
        1 / (3 * ((rLo64 : ℝ) / 64)) + 1 / (3 * ((rLo64 : ℝ) / 64)) ^ 2 +
        2 / (3 * ((rLo64 : ℝ) / 64)) ^ 3 + 8 / (3 * ((rLo64 : ℝ) / 64)) ^ 4 := by
      field_simp [hrLo_pos.ne']
    rw [halg]
    have hrhs_eq : ((divCeil (64 * S12) (3 * rLo64) + divCeil (4096 * S12) (9 * rLo64 * rLo64) +
          divCeil (524288 * S12) (27 * rLo64 * rLo64 * rLo64) +
          divCeil (134217728 * S12) (81 * rLo64 * rLo64 * rLo64 * rLo64) + errPkMid12 rLo64 2 : ℕ) : ℝ) / (S12 : ℝ) =
        (divCeil (64 * S12) (3 * rLo64) : ℝ) / (S12 : ℝ) +
        (divCeil (4096 * S12) (9 * rLo64 * rLo64) : ℝ) / (S12 : ℝ) +
        (divCeil (524288 * S12) (27 * rLo64 * rLo64 * rLo64) : ℝ) / (S12 : ℝ) +
        (divCeil (134217728 * S12) (81 * rLo64 * rLo64 * rLo64 * rLo64) : ℝ) / (S12 : ℝ) +
        (errPkMid12 rLo64 2 : ℝ) / (S12 : ℝ) := by simp only [Nat.cast_add, add_div]
    rw [hrhs_eq]
    have he2' := he2.1; unfold errPkReal at he2'; rw [h21_nat] at he2'
    linarith
  · unfold normQkLo1BoxNat12 normQkLo
    by_cases hsub : S12 / 2 ≤ errQkMid12 rLo64 1
    · rw [Nat.sub_eq_zero_of_le hsub]; simp
    · refine le_trans ?_ (le_max_right _ _)
      rw [Nat.cast_sub (by omega), sub_div]
      have hhalf : ((S12 / 2 : ℕ) : ℝ) / (S12 : ℝ) = 1 / 2 := by unfold S12; norm_num
      have he1' := he1.2; unfold errQkReal at he1'; push_cast at he1' ⊢
      linarith
  · unfold normQkHi2BoxNat12 normQkHi
    simp only [Nat.cast_add, add_div]
    have hthird : (1 / 3 : ℝ) ≤ (divCeil S12 3 : ℝ) / (S12 : ℝ) := by
      have hc := div_le_div_of_nonneg_right (divCeil_sound (a := S12) (b := 3) (by decide)) hS12.le
      refine (le_of_eq ?_).trans hc; push_cast; field_simp [hS12.ne']
    have he2' := he2.2; unfold errQkReal at he2'; push_cast at he2' ⊢
    linarith
theorem twinPrefixBoxNat12_sound {rLo64 rHi64 uMin64 uHi64 hi64 : ℕ}
    (hr16 : 1024 ≤ rLo64) (hrr : rLo64 ≤ rHi64) (hhi : 0 < hi64) :
    (twinPrefixBoxNat12 rLo64 rHi64 uMin64 uHi64 hi64 : ℝ) / (S12 : ℝ) ≤
      twinPrefixBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) ((uMin64 : ℝ) / 64) ((uHi64 : ℝ) / 64) ((hi64 : ℝ) / 64) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hhi_pos : (0 : ℝ) < (hi64 : ℝ) := by exact_mod_cast hhi
  unfold twinPrefixBoxNat12
  by_cases hskip : uHi64 < rLo64 ∨ uHi64 < uMin64 ∨ hi64 < uHi64 ∨ rLo64 + 191 < uHi64
  · rw [ite_eq_left hskip, Nat.cast_zero, zero_div]
    unfold twinPrefixBoxLB; positivity
  · rw [ite_eq_right hskip]
    have hru : rLo64 ≤ uHi64 := by omega
    have humh : uMin64 ≤ uHi64 := by omega
    have huh : uHi64 ≤ hi64 := by omega
    obtain ⟨hpkA, hpkB, hqkA, hqkB⟩ := normPk_normQk_BoxNat12_sound hr16 hrr
    set e1 := expLB64 (uHi64 - rLo64)
    set e2 := expUB64 (uMin64 - rHi64)
    have he1_le : (e1 : ℝ) / (S12 : ℝ) ≤ Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) := by
      have heq : (rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64 = -((uHi64 - rLo64 : ℕ) : ℝ) / 64 := by
        rw [Nat.cast_sub hru]; ring
      rw [heq]; exact expLB64_sound _
    have he2_ge : Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) ≤ (e2 : ℝ) / (S12 : ℝ) := by
      by_cases hru2 : rHi64 ≤ uMin64
      · have hmin : min (0 : ℝ) ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64) = -((uMin64 - rHi64 : ℕ) : ℝ) / 64 := by
          have hleR : (rHi64 : ℝ) ≤ (uMin64 : ℝ) := by exact_mod_cast hru2
          rw [min_eq_right (by linarith), Nat.cast_sub hru2]; ring
        rw [hmin]; exact expUB64_sound _
      · have hleR : (uMin64 : ℝ) ≤ (rHi64 : ℝ) := by exact_mod_cast (show uMin64 ≤ rHi64 by omega)
        have hmin : min (0 : ℝ) ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64) = 0 := min_eq_left (by linarith)
        have hsub0 : uMin64 - rHi64 = 0 := by omega
        rw [hmin, Real.exp_zero]; dsimp only [e2]; rw [hsub0, expUB64_zero_eq, div_self hS12.ne']
    have h12_e : Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) ≤
        Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) := by
      refine Real.exp_le_exp.mpr (le_min ?_ ?_)
      · have : (rLo64 : ℝ) ≤ (uHi64 : ℝ) := by exact_mod_cast hru
        linarith
      · have h1 : (rLo64 : ℝ) ≤ (rHi64 : ℝ) := by exact_mod_cast hrr
        have h2 : (uMin64 : ℝ) ≤ (uHi64 : ℝ) := by exact_mod_cast humh
        linarith
    have hcub_pair : ∀ (An Bn : ℕ) (AR BR : ℝ),
        (An : ℝ) / (S12 : ℝ) ≤ max 0 AR → BR ≤ (Bn : ℝ) / (S12 : ℝ) → 0 ≤ BR →
        ((min (cubicLB12 An Bn e1) (cubicLB12 An Bn e2) : ℕ) : ℝ) / (S12 : ℝ) ≤
          max 0 (min (Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) ^ 2 * (AR - Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) * BR))
            (Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) ^ 2 * (AR - Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) * BR))) := by
      intro An Bn AR BR hA hB hBnn
      by_cases hAR0 : AR ≤ 0
      · have hAn0 : An = 0 := by
          rw [max_eq_left hAR0] at hA
          have h1 : (An : ℝ) ≤ 0 := by nlinarith [div_mul_cancel₀ (An : ℝ) hS12.ne']
          have h2 : An ≤ 0 := by exact_mod_cast h1
          omega
        subst hAn0
        have hc0 : cubicLB12 0 Bn e1 = 0 := by unfold cubicLB12; simp
        rw [hc0, Nat.zero_min, Nat.cast_zero, zero_div]; exact le_max_left _ _
      · have hAR : (An : ℝ) / (S12 : ℝ) ≤ AR := by rwa [max_eq_right (by linarith)] at hA
        have hcubic_pt : ∀ (en : ℕ), ((cubicLB12 An Bn en : ℕ) : ℝ) / (S12 : ℝ) ≤
            ((en : ℝ) / (S12 : ℝ)) ^ 2 * ((An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((en : ℝ) / (S12 : ℝ))) ∨
            cubicLB12 An Bn en = 0 := fun en => by
          unfold cubicLB12; dsimp only
          by_cases hle : An ≤ divCeil (Bn * en) S12
          · rw [ite_eq_left hle]; exact Or.inr rfl
          · rw [ite_eq_right hle]; left
            have hbe : ((Bn : ℝ) / (S12 : ℝ)) * ((en : ℝ) / (S12 : ℝ)) ≤ (divCeil (Bn * en) S12 : ℝ) / (S12 : ℝ) := by
              have hc := div_le_div_of_nonneg_right (divCeil_sound (a := Bn * en) (b := S12) (by unfold S12; decide)) hS12.le
              refine (le_of_eq ?_).trans hc; push_cast; ring
            have he2_fl : (((en * en) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ ((en : ℝ) / (S12 : ℝ)) ^ 2 := by
              have hf := div_le_div_of_nonneg_right (divFloor_sound (a := en * en) (b := S12) (by unfold S12; decide)) hS12.le
              refine hf.trans_eq ?_; push_cast; rw [sq]; ring
            have htot := div_le_div_of_nonneg_right (divFloor_sound (a := ((en * en) / S12) * (An - divCeil (Bn * en) S12))
              (b := S12) (by unfold S12; decide)) hS12.le
            refine htot.trans ?_
            have hsubR : ((An - divCeil (Bn * en) S12 : ℕ) : ℝ) / (S12 : ℝ) ≤
                (An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((en : ℝ) / (S12 : ℝ)) := by
              rw [Nat.cast_sub (by omega), sub_div]; linarith
            have hm := mul_le_mul he2_fl hsubR (by positivity) (by positivity)
            refine (le_of_eq ?_).trans hm; push_cast; ring
        by_cases hm0 : min (cubicLB12 An Bn e1) (cubicLB12 An Bn e2) = 0
        · rw [hm0, Nat.cast_zero, zero_div]; exact le_max_left _ _
        · have hc1 : ((cubicLB12 An Bn e1 : ℕ) : ℝ) / (S12 : ℝ) ≤
              ((e1 : ℝ) / (S12 : ℝ)) ^ 2 * ((An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((e1 : ℝ) / (S12 : ℝ))) :=
            (hcubic_pt e1).resolve_right (by omega)
          have hc2 : ((cubicLB12 An Bn e2 : ℕ) : ℝ) / (S12 : ℝ) ≤
              ((e2 : ℝ) / (S12 : ℝ)) ^ 2 * ((An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((e2 : ℝ) / (S12 : ℝ))) :=
            (hcubic_pt e2).resolve_right (by omega)
          refine le_trans ?_ (le_max_right _ _)
          have hgoal_each : ∀ eR : ℝ, (e1 : ℝ) / (S12 : ℝ) ≤ eR → eR ≤ (e2 : ℝ) / (S12 : ℝ) →
              ((min (cubicLB12 An Bn e1) (cubicLB12 An Bn e2) : ℕ) : ℝ) / (S12 : ℝ) ≤ eR ^ 2 * (AR - eR * BR) := by
            intro eR hge1 hle2
            have hcub := SwitchedPrincipalAssemblyProto.cubic_min_at_endpoints
              (A := (An : ℝ) / (S12 : ℝ)) (B := (Bn : ℝ) / (S12 : ℝ)) (by positivity) (by positivity) hge1 hle2
            have hm1 : ((min (cubicLB12 An Bn e1) (cubicLB12 An Bn e2) : ℕ) : ℝ) / (S12 : ℝ) ≤
                min (((e1 : ℝ) / (S12 : ℝ)) ^ 2 * ((An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((e1 : ℝ) / (S12 : ℝ))))
                    (((e2 : ℝ) / (S12 : ℝ)) ^ 2 * ((An : ℝ) / (S12 : ℝ) - ((Bn : ℝ) / (S12 : ℝ)) * ((e2 : ℝ) / (S12 : ℝ)))) :=
              le_min ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) hS12.le).trans hc1)
                ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right _ _) hS12.le).trans hc2)
            refine (hm1.trans hcub).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg eR))
            have heR_nn : 0 ≤ eR := le_trans (by positivity) hge1
            nlinarith
          exact le_min (hgoal_each _ he1_le (h12_e.trans he2_ge)) (hgoal_each _ (he1_le.trans h12_e) he2_ge)
    have hpkB_nn : 0 ≤ normPkHi ((rLo64 : ℝ) / 64) 2 := by unfold normPkHi; positivity
    have hqkB_nn : 0 ≤ normQkHi ((rLo64 : ℝ) / 64) 2 := by unfold normQkHi; positivity
    have hpl := hcub_pair (normPkLoBoxNat12 rLo64 rHi64) (normPkHi2BoxNat12 rLo64) _ _ hpkA hpkB hpkB_nn
    have hlg := hcub_pair (normQkLo1BoxNat12 rLo64) (normQkHi2BoxNat12 rLo64) _ _ hqkA hqkB hqkB_nn
    set plain := min (cubicLB12 (normPkLoBoxNat12 rLo64 rHi64) (normPkHi2BoxNat12 rLo64) e1)
      (cubicLB12 (normPkLoBoxNat12 rLo64 rHi64) (normPkHi2BoxNat12 rLo64) e2)
    set logged := min (cubicLB12 (normQkLo1BoxNat12 rLo64) (normQkHi2BoxNat12 rLo64) e1)
      (cubicLB12 (normQkLo1BoxNat12 rLo64) (normQkHi2BoxNat12 rLo64) e2)
    have ht1 : (((plain * (hi64 - uHi64)) / hi64 : ℕ) : ℝ) / (S12 : ℝ) ≤
        max 0 (min (Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) ^ 2 *
              (normPkLoBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) -
                Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) * normPkHi ((rLo64 : ℝ) / 64) 2))
            (Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) ^ 2 *
              (normPkLoBoxLB ((rLo64 : ℝ) / 64) ((rHi64 : ℝ) / 64) -
                Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) * normPkHi ((rLo64 : ℝ) / 64) 2))) *
          max 0 (1 - ((uHi64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) := by
      have hf := div_le_div_of_nonneg_right (divFloor_sound (a := plain * (hi64 - uHi64)) (b := hi64) hhi) hS12.le
      have hrat : ((hi64 - uHi64 : ℕ) : ℝ) / (hi64 : ℝ) = max 0 (1 - ((uHi64 : ℝ) / 64) / ((hi64 : ℝ) / 64)) := by
        have h1u : 0 ≤ 1 - ((uHi64 : ℝ) / 64) / ((hi64 : ℝ) / 64) := by
          have : (uHi64 : ℝ) ≤ (hi64 : ℝ) := by exact_mod_cast huh
          rw [sub_nonneg, div_le_one (by positivity)]; linarith
        rw [max_eq_right h1u, Nat.cast_sub huh]; field_simp [hhi_pos.ne']
      refine hf.trans ?_
      rw [← hrat]
      have hm := mul_le_mul_of_nonneg_right hpl (by positivity : (0 : ℝ) ≤ ((hi64 - uHi64 : ℕ) : ℝ) / (hi64 : ℝ))
      refine (le_of_eq ?_).trans hm; push_cast; ring
    have ht2 : (((logged * 64) / hi64 : ℕ) : ℝ) / (S12 : ℝ) ≤
        max 0 (min (Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) ^ 2 *
              (normQkLo ((rLo64 : ℝ) / 64) 1 - Real.exp ((rLo64 : ℝ) / 64 - (uHi64 : ℝ) / 64) * normQkHi ((rLo64 : ℝ) / 64) 2))
            (Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) ^ 2 *
              (normQkLo ((rLo64 : ℝ) / 64) 1 - Real.exp (min 0 ((rHi64 : ℝ) / 64 - (uMin64 : ℝ) / 64)) * normQkHi ((rLo64 : ℝ) / 64) 2))) /
          ((hi64 : ℝ) / 64) := by
      have hf := div_le_div_of_nonneg_right (divFloor_sound (a := logged * 64) (b := hi64) hhi) hS12.le
      refine hf.trans ?_
      have hd := div_le_div_of_nonneg_right hlg (by positivity : (0 : ℝ) ≤ (hi64 : ℝ) / 64)
      refine (le_of_eq ?_).trans hd; push_cast; field_simp [hS12.ne', hhi_pos.ne']
    unfold twinPrefixBoxLB
    rw [Nat.cast_add, add_div]
    exact add_le_add ht1 ht2
end MidZoneNatLib
