import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part008
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPPrime073
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough069

section PsLibPTwo074Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Two074
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of TwoChar, TwoGeom, TwoKernel, TwoFrequency, TwoRect.
section SourceTwoChar

namespace Pascal.Two

open Finset InverseCompletion
open scoped BigOperators

noncomputable def e (q : ℕ) [NeZero q] (x : ZMod q) : ℂ := ZMod.stdAddChar x

theorem e_intCast (q : ℕ) [NeZero q] (j : ℤ) :
    e q (j : ZMod q) = eC ((j : ℝ) / q) := by
  rw [e, ZMod.stdAddChar_coe, eC]
  congr 1
  push_cast
  ring

theorem e_natCast (q : ℕ) [NeZero q] (j : ℕ) :
    e q (j : ZMod q) = eC ((j : ℝ) / q) := by
  simpa using e_intCast q j

theorem e_val (q : ℕ) [NeZero q] (x : ZMod q) :
    e q x = eC ((x.val : ℝ) / q) := by
  rw [← e_natCast, ZMod.natCast_zmod_val]

theorem e_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    e q (x+y) = e q x * e q y := (ZMod.stdAddChar (N := q)).map_add_eq_mul x y

theorem e_zero (q : ℕ) [NeZero q] : e q 0 = 1 := (ZMod.stdAddChar (N := q)).map_zero_eq_one

theorem e_norm (q : ℕ) [NeZero q] (x : ZMod q) : ‖e q x‖ = 1 :=
  (congrArg norm (e_val q x)).trans (norm_eC _)

theorem sum_residues {R : Type*} [AddCommMonoid R] (q : ℕ) [NeZero q] (f : ZMod q → R) :
    ∑ k ∈ range q, f (k : ZMod q) = ∑ x : ZMod q, f x := by
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ZMod q))]
  rw [← (ZMod.finEquiv q).toEquiv.sum_comp f]
  refine sum_congr rfl fun i _ => ?_
  have h : (ZMod.finEquiv q i).val = (i : ℕ) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  change f (i : ℕ) = f (ZMod.finEquiv q i)
  rw [← h, ZMod.natCast_zmod_val]

theorem sum_e_mul (q : ℕ) [NeZero q] (x : ZMod q) :
    ∑ j ∈ range q, e q ((j : ZMod q) * x) = if x = 0 then (q : ℂ) else 0 := by
  rw [sum_residues q (fun j => e q (j*x))]
  simpa only [ZMod.card, e, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)

theorem orthogonality (q : ℕ) [NeZero q] (x y : ZMod q) :
    (if x = y then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ j ∈ range q, e q ((j : ZMod q) * (x-y)) := by
  rw [sum_e_mul]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  by_cases h : x = y <;> simp [sub_eq_zero, h, hq]

theorem truncate_period {R : Type*} [AddCommMonoid R] {q : ℕ} (hq : 0 < q)
    (f : ℕ → R) (hp : ∀ t, f (q+t) = f t) (hz : ∑ t ∈ range q, f t = 0) (L : ℕ) :
    ∑ t ∈ range L, f t = ∑ t ∈ range (L % q), f t := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases hL : L < q
    · simp [Nat.mod_eq_of_lt hL]
    · have h := ih (L-q) (by omega)
      calc
        _ = ∑ t ∈ range q, f t + ∑ t ∈ range (L-q), f (q+t) := by
          conv_lhs => rw [show L = q+(L-q) by omega, sum_range_add]
        _ = _ := by
          simp only [hz, hp, zero_add, h]
          congr 2
          have hLq : L = (L-q)+q := by omega
          exact (congrArg (· % q) hLq).trans (Nat.add_mod_right _ _) |>.symm

end Pascal.Two

end SourceTwoChar

section SourceTwoGeom

namespace Pascal.Two

open Finset InverseCompletion
open scoped BigOperators

noncomputable def geom (q L h : ℕ) : ℂ :=
  ∑ t ∈ range L, eC ((0 - (h : ℝ) / (q : ℝ)) * (t : ℝ))

private theorem geom_mod {q h : ℕ} (hq : 0 < q) (hh : h ∈ (range q).erase 0) (L : ℕ) :
    geom q L h = geom q (L % q) h := by
  let : NeZero q := ⟨hq.ne'⟩
  have hh₀ := (mem_erase.mp hh).1
  have hhq := mem_range.mp (mem_erase.mp hh).2
  have hchar : ∀ t : ℕ, eC ((0 - (h : ℝ)/q) * (t : ℝ)) =
      e q ((t : ZMod q) * -(h : ZMod q)) := by
    intro t
    rw [← Int.cast_natCast (R := ZMod q) t, ← Int.cast_natCast (R := ZMod q) h,
      ← Int.cast_neg, ← Int.cast_mul, e_intCast]
    push_cast
    congr 1
    ring
  unfold geom
  simp_rw [hchar]
  apply truncate_period hq
  · intro t
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  · have hn : -(h : ZMod q) ≠ 0 := by
      intro hzero
      have hzero' := congrArg ZMod.val (neg_eq_zero.mp hzero)
      rw [ZMod.val_natCast_of_lt hhq, ZMod.val_zero] at hzero'
      exact hh₀ hzero'
    rw [sum_e_mul, ite_eq_right hn]

private theorem geom_erased_bound (q L : ℕ) (hq : 0 < q) :
    ∑ h ∈ (range q).erase 0, ‖geom q L h‖ ≤ (q : ℝ) * (2 * Real.log q + 5) := by
  have hsum := sum_geom_eC_mod_q_le q (L % q) (by omega) 0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hLq : ((L % q : ℕ) : ℝ) / q ≤ 1 := by
    exact (div_le_one hq').mpr (by exact_mod_cast (Nat.mod_lt L hq).le)
  have hmean : (1 / (q : ℝ)) * ∑ r ∈ range q, ‖geom q (L % q) r‖ ≤
      2 * Real.log q + 5 := by
    change (1 / (q : ℝ)) * ∑ r ∈ range q, ‖geom q (L % q) r‖ ≤
      ((L % q : ℕ) : ℝ) / (q : ℝ) + 2 * (Real.log (q : ℝ) + 2) at hsum
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmean hq'.le
  rw [← mul_assoc, mul_one_div_cancel hq'.ne', one_mul] at hmul
  calc
    _ = ∑ h ∈ (range q).erase 0, ‖geom q (L % q) h‖ :=
      sum_congr rfl fun h hh => congrArg norm (geom_mod hq hh L)
    _ ≤ ∑ h ∈ range q, ‖geom q (L % q) h‖ :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => norm_nonneg _)
    _ ≤ _ := hmul

set_option maxHeartbeats 2000000 in
private theorem geom_on_multiples {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (L : ℕ) :
    ∑ h ∈ ((range q).erase 0).filter (d ∣ ·), ‖geom q L h‖ ≤
      ((q / d : ℕ) : ℝ) * (2 * Real.log q + 5) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨m, hm⟩ := hd
  have hm0 : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega] at hm
    omega
  have hm_eq : q / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
  have hm_le : m ≤ q := by
    rw [hm]
    exact Nat.le_mul_of_pos_left _ hd0
  have hsum :
      ∑ h ∈ ((range q).erase 0).filter (d ∣ ·), ‖geom q L h‖ =
        ∑ t ∈ (range m).erase 0, ‖geom m L t‖ := by
    symm
    refine sum_nbij' (fun t => d*t) (fun h => h/d) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht0, htlt⟩ := mem_erase.mp ht
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨Nat.mul_ne_zero hd0.ne' ht0,
        mem_range.mpr (hm ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp htlt) hd0)⟩, dvd_mul_right d t⟩
    · intro h hh
      obtain ⟨⟨hh0, hhq⟩, hdh⟩ := mem_filter.mp hh |>.imp_left mem_erase.mp
      have hdiv : d * (h / d) = h := Nat.mul_div_cancel' hdh
      refine mem_erase.mpr ⟨by intro h0; simp [h0] at hdiv; omega, mem_range.mpr ?_⟩
      apply (Nat.mul_lt_mul_left hd0).mp
      simpa only [hdiv, ← hm] using mem_range.mp hhq
    · intro t _
      exact Nat.mul_div_cancel_left _ hd0
    · intro h hh
      exact Nat.mul_div_cancel' (mem_filter.mp hh).2
    · intro t _
      congr 1
      unfold geom
      refine sum_congr rfl fun j _ => ?_
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have he : ((d*t : ℕ) : ℝ) / (q : ℝ) = (t : ℝ) / m := by
        rw [hm, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hdR]
      rw [he]
  rw [hsum, hm_eq]
  have hlog : Real.log (m : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hm_le)
  exact (geom_erased_bound m L hm0).trans (mul_le_mul_of_nonneg_left
    (by linarith only [hlog])
    (Nat.cast_nonneg _))

theorem weighted_geom (q L : ℕ) (hq : 0 < q) :
    (∑ h ∈ (range q).erase 0, ‖geom q L h‖ * Real.sqrt (Nat.gcd h q)) ≤
      (q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 5) := by
  have hterm : ∀ h : ℕ, Real.sqrt (Nat.gcd h q) ≤
      ∑ d ∈ q.divisors, if d ∣ h then Real.sqrt (d : ℝ) else 0 := by
    intro h
    have hmem : Nat.gcd h q ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h q, hq.ne'⟩
    have hdvd := Nat.gcd_dvd_left h q
    convert single_le_sum (s := q.divisors)
      (f := fun d => if d ∣ h then Real.sqrt (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem using 1
    rw [ite_eq_left hdvd]
  calc
    _ ≤ ∑ h ∈ (range q).erase 0,
        ∑ d ∈ q.divisors, (if d ∣ h then ‖geom q L h‖ * Real.sqrt (d : ℝ) else 0) := by
      refine sum_le_sum fun h _ => ?_
      refine (mul_le_mul_of_nonneg_left (hterm h) (norm_nonneg _)).trans_eq ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, (∑ h ∈ ((range q).erase 0).filter (d ∣ ·), ‖geom q L h‖) *
        Real.sqrt (d : ℝ) := by simp [sum_comm (s := (range q).erase 0), sum_filter, sum_mul, ite_mul]
    _ ≤ ∑ _d ∈ q.divisors, (q : ℝ) * (2 * Real.log q + 5) := by
      refine sum_le_sum fun d hd => ?_
      have hdv := (Nat.mem_divisors.mp hd).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdv hq
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hd0' : 0 ≤ (d : ℝ) := by positivity
      have hsqrt : Real.sqrt d ≤ (d : ℝ) := (Real.sqrt_le_iff).mpr
        ⟨hd0', by simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hd1' hd0'⟩
      have hlog0 : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
      have hmul : ((q / d : ℕ) : ℝ) * (d : ℝ) = q := by
        exact_mod_cast Nat.div_mul_cancel hdv
      calc
        _ ≤ ((q/d : ℕ) : ℝ) * (2 * Real.log q + 5) * Real.sqrt (d : ℝ) :=
          mul_le_mul_of_nonneg_right (geom_on_multiples hq hdv L) (Real.sqrt_nonneg _)
        _ ≤ ((q/d : ℕ) : ℝ) * (2 * Real.log q + 5) * d :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = _ := by rw [mul_right_comm, hmul]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end Pascal.Two

end SourceTwoGeom

section SourceTwoKernel

namespace Pascal.Two

open Finset InverseCompletion
open Goldbach.Dyadic2k.HighModulus
open scoped BigOperators

noncomputable def center (q : ℕ) [NeZero q] (b x y : ZMod q) : ℂ :=
  (if x*y = b then 1 else 0) -
    if IsUnit x ∧ IsUnit y then ((q.totient : ℕ) : ℂ)⁻¹ else 0

theorem center_symm (q : ℕ) [NeZero q] (b x y : ZMod q) :
    center q b x y = center q b y x := by simp [center, mul_comm, and_comm]

theorem center_hb (a q u x y : ℕ) [NeZero q]
    (hu : u.Coprime q) :
    (hbKernel a q (u*x*y) : ℂ) =
      center q ((a : ZMod q) * (u : ZMod q)⁻¹) x y := by
  have hu' := (ZMod.isUnit_iff_coprime u q).mpr hu
  have hunit : ((u : ZMod q) : ZMod q) * (u : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu'
  have hiff : (u*x*y) % q = a % q ↔
      (x : ZMod q) * (y : ZMod q) = (a : ZMod q) * (u : ZMod q)⁻¹ := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    constructor
    · intro h
      calc
        _ = (((u : ZMod q) * x) * y) * (u : ZMod q)⁻¹ := by
          rw [show (((u : ZMod q) * x) * y) * (u : ZMod q)⁻¹ =
            ((u : ZMod q) * (u : ZMod q)⁻¹) * ((x : ZMod q) * (y : ZMod q)) by ring, hunit, one_mul]
        _ = _ := by rw [h]
    · intro h
      calc
        _ = (u : ZMod q) * ((x : ZMod q) * (y : ZMod q)) := by ring
        _ = _ := by
          rw [h, show (u : ZMod q) * ((a : ZMod q) * (u : ZMod q)⁻¹) =
            ((u : ZMod q) * (u : ZMod q)⁻¹) * (a : ZMod q) by ring, hunit, one_mul]
  have hcop : (u*x*y).Coprime q ↔ IsUnit (x : ZMod q) ∧ IsUnit (y : ZMod q) := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, ← ZMod.isUnit_iff_coprime x q,
      ← ZMod.isUnit_iff_coprime y q]
    tauto
  unfold hbKernel center
  rw [Complex.ofReal_sub]
  split_ifs <;> simp only [Complex.ofReal_inv, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_natCast]
  all_goals exfalso; tauto

theorem hb_not_coprime (a q u x y : ℕ) [NeZero q] (ha : a.Coprime q)
    (hu : ¬ u.Coprime q) : hbKernel a q (u*x*y) = 0 := by
  have hcop : ¬ (u*x*y).Coprime q := by
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    tauto
  have hnmod : (u*x*y) % q ≠ a % q := by
    intro h
    apply hcop
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mpr h]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ha
  simp [hbKernel, hnmod, hcop]

theorem center_row (q : ℕ) [NeZero q] (b x y : ZMod q)
    (hb : IsUnit b) :
    center q b x y =
      if IsUnit y then (if x = b * y⁻¹ then 1 else 0) -
        (if IsUnit x then ((q.totient : ℕ) : ℂ)⁻¹ else 0) else 0 := by
  unfold center
  by_cases hy : IsUnit y
  · have he : x*y = b ↔ x = b*y⁻¹ := by
      constructor
      · intro h
        calc
          x = (x*y)*y⁻¹ := by rw [mul_assoc, ZMod.mul_inv_of_unit _ hy, mul_one]
          _ = _ := by rw [h]
      · intro h
        rw [h, mul_assoc, mul_comm y⁻¹ y, ZMod.mul_inv_of_unit _ hy, mul_one]
    simp only [hy, and_true, ite_true, he]
  · have he : x*y ≠ b := fun h => hy (((Commute.all x y).isUnit_mul_iff.mp (h ▸ hb)).2)
    simp [hy, he]

theorem sum_units_indicator (q : ℕ) [NeZero q] (x : ZMod q) :
    ∑ z : (ZMod q)ˣ, (if x = (z : ZMod q) then (1 : ℂ) else 0) =
      if IsUnit x then 1 else 0 := by
  classical
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx]
    rw [Finset.sum_eq_single hx.unit]
    · rw [hx.unit_spec, ite_eq_left rfl]
    · intro z _ hz
      apply ite_eq_right
      intro h
      exact hz (Units.ext (h.symm.trans hx.unit_spec.symm))
    · simp
  · rw [ite_eq_right hx]
    refine sum_eq_zero fun z _ => ite_eq_right ?_
    intro h
    exact hx (h.symm ▸ z.isUnit)

theorem sum_center (q : ℕ) [NeZero q] (b y : ZMod q) (hb : IsUnit b) :
    ∑ t ∈ range q, center q b (t : ZMod q) y = 0 := by
  classical
  rw [sum_residues q (fun x => center q b x y)]
  simp_rw [center_row q b _ y hb]
  by_cases hy : IsUnit y
  · simp only [hy, ite_true, sum_sub_distrib]
    have h1 (w : ZMod q) : (∑ x : ZMod q, if x = w then (1 : ℂ) else 0) = 1 := by simp
    rw [h1]
    have ht0 : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have h2 : (∑ x : ZMod q, if IsUnit x then ((q.totient : ℕ) : ℂ)⁻¹ else 0) = 1 := by
      calc
        _ = ∑ x : ZMod q, ((q.totient : ℕ) : ℂ)⁻¹ *
            ∑ z : (ZMod q)ˣ, (if x = (z : ZMod q) then (1 : ℂ) else 0) := by
          simp_rw [sum_units_indicator]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
        _ = _ := by
          rw [← mul_sum, sum_comm]
          simp_rw [h1]
          simp [ZMod.card_units_eq_totient, ht0]
    rw [h2, sub_self]
  · simp [hy]

theorem sum_center_shift (q : ℕ) [NeZero q] (b y : ZMod q) (r : ℕ) (hb : IsUnit b) :
    ∑ t ∈ range q, center q b ((t : ZMod q)+r) y = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (r : ZMod q)) (fun x => center q b x y)
  rw [sum_residues q (fun x => center q b (x+r) y)]
  exact h.trans ((sum_residues q (fun x => center q b x y)).symm.trans (sum_center q b y hb))

theorem sum_center_truncate (q : ℕ) [NeZero q] (b y : ZMod q) (r L : ℕ) (hb : IsUnit b) :
    ∑ t ∈ range L, center q b ((t : ZMod q)+r) y =
      ∑ t ∈ range (L % q), center q b ((t : ZMod q)+r) y := by
  apply truncate_period (NeZero.pos q)
  · intro t
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
  · exact sum_center_shift q b y r hb

theorem sum_Ioc_eq_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (l r : ℕ) :
    ∑ n ∈ Ioc l r, f n = ∑ t ∈ range (r-l), f (t+(l+1)) := by
  symm
  refine sum_nbij' (fun t => t+(l+1)) (fun n => n-(l+1)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_range.mp ht
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    exact mem_range.mpr (by omega)
  · intro t _
    omega
  · intro n hn
    have := (mem_Ioc.mp hn).1
    omega
  · intro t _
    rfl

end Pascal.Two

end SourceTwoKernel

section SourceTwoFrequency

namespace Pascal.Two

open Finset InverseCompletion
open scoped BigOperators

noncomputable def charMean (q h : ℕ) [NeZero q] : ℂ :=
  ((q.totient : ℕ) : ℂ)⁻¹ * ∑ z : (ZMod q)ˣ, e q ((h : ZMod q) * (z : ZMod q))

noncomputable def freqTerm (q h : ℕ) [NeZero q] (b y : ZMod q) : ℂ :=
  if IsUnit y then e q ((h : ZMod q) * (b*y⁻¹)) - charMean q h else 0

theorem freq_zero (q : ℕ) [NeZero q] (b y : ZMod q) :
    freqTerm q 0 b y = 0 := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [freqTerm, charMean, Nat.cast_zero, zero_mul, e_zero]
  simp [ZMod.card_units_eq_totient, hφ]

theorem center_fourier (q : ℕ) [NeZero q] (b x y : ZMod q) (hb : IsUnit b) :
    center q b x y = (q : ℂ)⁻¹ * ∑ h ∈ range q, e q (-(h : ZMod q)*x) * freqTerm q h b y := by
  rw [center_row q b x y hb]
  by_cases hy : IsUnit y
  · simp only [hy, ite_true, freqTerm]
    have hunit : (if IsUnit x then ((q.totient : ℕ) : ℂ)⁻¹ else 0) =
        ((q.totient : ℕ) : ℂ)⁻¹ *
          ∑ z : (ZMod q)ˣ, (if x = (z : ZMod q) then (1 : ℂ) else 0) := by
      rw [sum_units_indicator]
      split_ifs <;> simp
    have fourier_delta (z : ZMod q) : (if x = z then (1 : ℂ) else 0) =
        (q : ℂ)⁻¹ * ∑ h ∈ range q, e q (-(h : ZMod q)*x) * e q ((h : ZMod q)*z) := by
      rw [orthogonality q x z]
      congr 1
      rw [sum_e_mul]
      simp_rw [← e_add, show ∀ k : ZMod q, -k*x+k*z = k*(z-x) by intro k; ring]
      rw [sum_e_mul q (z-x)]
      simp [sub_eq_zero, eq_comm]
    rw [hunit]
    simp only [fourier_delta, mul_sub, sum_sub_distrib, charMean, ← mul_sum]
    congr 1
    rw [sum_comm (s := (univ : Finset (ZMod q)ˣ)) (t := range q)]
    rw [mul_left_comm ((q.totient : ℕ) : ℂ)⁻¹ ((q : ℂ)⁻¹)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← mul_sum]
    ring
  · simp [freqTerm, hy]

noncomputable def firstFreq (q r L h : ℕ) [NeZero q] : ℂ :=
  ∑ t ∈ range L, e q (-(h : ZMod q) * ((t : ZMod q) + r))

theorem firstFreq_norm (q r L h : ℕ) [NeZero q] : ‖firstFreq q r L h‖ = ‖geom q L h‖ := by
  unfold firstFreq geom
  have he : ∀ t : ℕ, e q (-(h : ZMod q)*((t : ZMod q)+r)) =
      e q (-(h : ZMod q)*r) * eC ((0-(h : ℝ)/q)*(t : ℝ)) := by
    intro t
    rw [mul_add, e_add, mul_comm]
    congr 1
    rw [← Int.cast_natCast (R := ZMod q) h, ← Int.cast_natCast (R := ZMod q) t,
      ← Int.cast_neg, ← Int.cast_mul, e_intCast]
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [← mul_sum, norm_mul, e_norm, one_mul]

noncomputable def secondFreq (q r L h : ℕ) [NeZero q] (b : ZMod q) : ℂ :=
  ∑ t ∈ range L, freqTerm q h b ((t : ZMod q)+r)

private theorem unit_count (q r L : ℕ) [NeZero q] (hL : L ≤ q) :
    ((range L).filter (fun t : ℕ => IsUnit ((t : ZMod q)+r))).card ≤ q.totient := by
  classical
  rw [← ZMod.card_units_eq_totient q, ← card_univ]
  let f (t : ℕ) : (ZMod q)ˣ := if h : IsUnit ((t : ZMod q)+r) then h.unit else 1
  refine card_le_card_of_injOn f (by simp) ?_
  intro s hs t ht he
  obtain ⟨hsL, hsu⟩ := mem_filter.mp hs
  obtain ⟨htL, htu⟩ := mem_filter.mp ht
  have h := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) he
  simp only [f, dite_eq_left hsu, dite_eq_left htu, IsUnit.unit_spec] at h
  have h := congrArg ZMod.val (add_right_cancel h)
  simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hsL).trans_le hL),
    ZMod.val_natCast_of_lt ((mem_range.mp htL).trans_le hL)] using h

private theorem mean_norm (q h : ℕ) [NeZero q] :
    ‖charMean q h‖ ≤ ((q.totient : ℝ)⁻¹) *
      (q.divisors.card : ℝ) * (Nat.gcd h q : ℝ) := by
  have he : ∀ z : (ZMod q)ˣ, e q ((h : ZMod q)*(z : ZMod q)) =
      eC (((h : ℝ) * ((z : ZMod q).val : ℝ)) / (q : ℝ)) := by
    intro z
    rw [← Nat.cast_mul (α := ℝ), ← e_natCast q (h*(z : ZMod q).val)]
    exact congrArg (e q) (by rw [Nat.cast_mul, ZMod.natCast_zmod_val])
  simp_rw [charMean, he, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Int.natAbs_natCast, Int.cast_natCast] using norm_ramanujan_sum_le q (h : ℤ)

set_option maxHeartbeats 2500000 in
theorem secondFreq_bound (q r L h : ℕ) [NeZero q] (hL : L ≤ q)
    (b : ZMod q) (hb : IsUnit b) :
    ‖secondFreq q r L h b‖ ≤
      7 * (q.divisors.card : ℝ) * (1+Real.log q) * Real.sqrt q *
        Real.sqrt (Nat.gcd h q) := by
  classical
  let T := (range L).filter (fun t : ℕ => IsUnit ((t : ZMod q)+r))
  let A : ℕ := h*b.val
  have hbval : b.val.Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rwa [ZMod.natCast_zmod_val]
  have hA : Nat.gcd A q = Nat.gcd h q := by
    unfold A
    simpa only [Nat.gcd_comm] using Nat.Coprime.gcd_mul_right_cancel_right h hbval
  have hIncomplete := incomplete_kloosterman_ap_bound q L 1 (r : ℤ) (A : ℤ) 0 (by simp)
  simp only [Int.natAbs_natCast, Int.cast_natCast, hA, Int.cast_add,
    Nat.cast_one, one_mul, zero_mul, eC_zero] at hIncomplete
  have he (t : ℕ) : e q ((h : ZMod q) * (b * (((t : ZMod q) + r)⁻¹))) =
      eC (((A : ℝ) * ((((t : ZMod q) + r)⁻¹).val : ℝ)) / (q : ℝ)) := by
    rw [← Nat.cast_mul (α := ℝ), ← e_natCast q (A * ((((t : ZMod q) + r)⁻¹).val))]
    exact congrArg (e q) (by
      simp only [A, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc])
  have hInc : ‖∑ t ∈ T, e q ((h : ZMod q) * (b * (((t : ZMod q) + r)⁻¹)))‖ ≤
      ((L : ℝ)/(q : ℝ)) * (q.divisors.card : ℝ) * (Nat.gcd h q : ℝ) +
        (q.divisors.card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ)*(q : ℝ)) *
          ((L : ℝ)/(q : ℝ) + 2*(Real.log q + 2)) := by
    simpa only [T, he] using hIncomplete
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlog : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from NeZero.pos q))
  have hL' : (L : ℝ)/(q : ℝ) ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hL)
  have hL0 : 0 ≤ (L : ℝ)/(q : ℝ) := by positivity
  have hgq : (Nat.gcd h q : ℝ) ≤ q := by
    exact_mod_cast Nat.gcd_le_right h (NeZero.pos q)
  let g : ℝ := Nat.gcd h q
  let D : ℝ := q.divisors.card
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hgs : g ≤ Real.sqrt (g*(q : ℝ)) := by
    apply (Real.le_sqrt hg (by positivity)).mpr
    simpa only [sq] using mul_le_mul_of_nonneg_left hgq hg
  have hcard : (T.card : ℝ) ≤ q.totient := Nat.cast_le.mpr (unit_count q r L hL)
  have hnorm : ‖(T.card : ℂ) * charMean q h‖ ≤ D * g := by
    rw [norm_mul, Complex.norm_natCast]
    have hbd := mul_le_mul hcard (mean_norm q h) (norm_nonneg _) hφ.le
    refine hbd.trans_eq ?_
    field_simp
    rfl
  have hk : secondFreq q r L h b =
      (∑ t ∈ T, e q ((h : ZMod q) * (b * (((t : ZMod q) + r)⁻¹)))) -
        (T.card : ℂ) * charMean q h := by
    unfold secondFreq freqTerm T
    rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hk]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ((L : ℝ)/(q : ℝ)) * D * g +
          D * Real.sqrt (g*(q : ℝ)) * ((L : ℝ)/(q : ℝ) + 2*(Real.log q+2)) +
          D * g := add_le_add hInc hnorm
    _ ≤ (2 * Real.log q + 7) * D * Real.sqrt (g*(q : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hL' (mul_nonneg hD hg)
      have h2 := mul_le_mul_of_nonneg_left
        (show (L : ℝ)/(q : ℝ)+2*(Real.log q+2) ≤ 2*Real.log q+5 by linarith)
        (show 0 ≤ D*Real.sqrt (g*(q : ℝ)) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hgs hD
      nlinarith only [h1, h2, h3]
    _ ≤ _ := by
      rw [Real.sqrt_mul hg]
      have h := mul_le_mul_of_nonneg_right
        (show (2 * Real.log q + 7) ≤ 7*(1+Real.log q) by linarith)
        (show 0 ≤ D * Real.sqrt g * Real.sqrt q by positivity)
      convert h using 1 <;> ring

end Pascal.Two

end SourceTwoFrequency

section SourceTwoRect

namespace Pascal.Two

open Finset
open Goldbach.Dyadic2k.HighModulus
open scoped BigOperators

noncomputable def rect (q r₁ L₁ r₂ L₂ : ℕ) [NeZero q] (b : ZMod q) : ℂ :=
  ∑ s ∈ range L₁, ∑ t ∈ range L₂,
    center q b ((s : ZMod q)+r₁) ((t : ZMod q)+r₂)

private theorem rect_truncate (q r₁ L₁ r₂ L₂ : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    rect q r₁ L₁ r₂ L₂ b = rect q r₁ (L₁ % q) r₂ (L₂ % q) b := by
  have h₁ : rect q r₁ L₁ r₂ L₂ b = rect q r₁ (L₁ % q) r₂ L₂ b := by
    unfold rect
    rw [sum_comm (s := range L₁) (t := range L₂),
      sum_comm (s := range (L₁ % q)) (t := range L₂)]
    exact sum_congr rfl fun t _ => sum_center_truncate q b _ r₁ L₁ hb
  have h₂ : rect q r₁ (L₁ % q) r₂ L₂ b = rect q r₁ (L₁ % q) r₂ (L₂ % q) b := by
    unfold rect
    refine sum_congr rfl fun s _ => ?_
    simp only [center_symm q b ((s : ZMod q)+r₁)]
    exact sum_center_truncate q b _ r₂ L₂ hb
  exact h₁.trans h₂

private theorem rect_fourier (q r₁ L₁ r₂ L₂ : ℕ) [NeZero q] (b : ZMod q) (hb : IsUnit b) :
    rect q r₁ L₁ r₂ L₂ b = (q : ℂ)⁻¹ * ∑ h ∈ (range q).erase 0,
      firstFreq q r₁ L₁ h * secondFreq q r₂ L₂ h b := by
  let x (s : ℕ) : ZMod q := (s : ZMod q)+r₁
  let y (t : ℕ) : ZMod q := (t : ZMod q)+r₂
  let A (h s : ℕ) : ℂ := e q (-(h : ZMod q) * x s)
  let B (h t : ℕ) : ℂ := freqTerm q h b (y t)
  have h₀ : 0 ∈ range q := mem_range.mpr (NeZero.pos q)
  calc
    _ = ∑ s ∈ range L₁, ∑ t ∈ range L₂, (q : ℂ)⁻¹ * ∑ h ∈ range q, A h s * B h t :=
      sum_congr rfl fun s _ => sum_congr rfl fun t _ => center_fourier q b (x s) (y t) hb
    _ = (q : ℂ)⁻¹ * ∑ s ∈ range L₁, ∑ h ∈ range q, ∑ t ∈ range L₂, A h s * B h t := by
      simp only [← mul_sum, sum_comm (s := range L₂) (t := range q)]
    _ = (q : ℂ)⁻¹ * ∑ h ∈ range q, firstFreq q r₁ L₁ h * secondFreq q r₂ L₂ h b := by
      rw [sum_comm (s := range L₁) (t := range q)]
      congr 1
      refine sum_congr rfl fun h _ => ?_
      simp only [← mul_sum, ← sum_mul]
      rfl
    _ = _ := by
      have h : secondFreq q r₂ L₂ 0 b = 0 := by simp [secondFreq, freq_zero]
      rw [← add_sum_erase _ _ h₀, h, mul_zero, zero_add]

private theorem rect_bound_short (q r₁ L₁ r₂ L₂ : ℕ) [NeZero q] (hL₂ : L₂ ≤ q)
    (b : ZMod q) (hb : IsUnit b) :
    ‖rect q r₁ L₁ r₂ L₂ b‖ ≤
      35 * (q.divisors.card : ℝ)^2 * (1+Real.log q)^2 * Real.sqrt q := by
  let T := (q.divisors.card : ℝ)
  let V := 1 + Real.log (q : ℝ)
  let K := 7*T*V*Real.sqrt q
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hlog : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from NeZero.pos q))
  have hK : 0 ≤ K := by unfold K T V; positivity
  have hgeom := weighted_geom q L₁ (NeZero.pos q)
  have hgeom' : (∑ h ∈ (range q).erase 0, ‖geom q L₁ h‖ * Real.sqrt (Nat.gcd h q)) ≤
      5*(q : ℝ)*T*V := by
    refine hgeom.trans ?_
    have hv : 2*Real.log q+5 ≤ 5*V := by unfold V; linarith
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ (q : ℝ)*T by unfold T; positivity)
    convert h using 1
    ring
  have htriangle : ‖∑ h ∈ (range q).erase 0,
      firstFreq q r₁ L₁ h * secondFreq q r₂ L₂ h b‖ ≤ K*(5*(q : ℝ)*T*V) := by
    calc
      _ ≤ ∑ h ∈ (range q).erase 0, ‖firstFreq q r₁ L₁ h * secondFreq q r₂ L₂ h b‖ :=
        norm_sum_le _ _
      _ ≤ ∑ h ∈ (range q).erase 0, K * (‖geom q L₁ h‖ * Real.sqrt (Nat.gcd h q)) := by
        refine sum_le_sum fun h _ => ?_
        rw [norm_mul, firstFreq_norm]
        refine (mul_le_mul_of_nonneg_left (secondFreq_bound q r₂ L₂ h hL₂ b hb)
          (norm_nonneg _)).trans_eq ?_
        ring
      _ = K * ∑ h ∈ (range q).erase 0, ‖geom q L₁ h‖ * Real.sqrt (Nat.gcd h q) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom' hK
  rw [rect_fourier q r₁ L₁ r₂ L₂ b hb, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left htriangle (by positivity)).trans_eq ?_
  unfold K V T
  field_simp
  ring

theorem rectangle_bound (a q u l₁ r₁ l₂ r₂ : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    |∑ v₁ ∈ Ioc l₁ r₁, ∑ v₂ ∈ Ioc l₂ r₂, hbKernel a q (u*v₁*v₂)| ≤
      35 * (q.divisors.card : ℝ)^2 * (1+Real.log q)^2 * Real.sqrt q := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases hu : u.Coprime q
  · let b := ((a : ZMod q) * (u : ZMod q)⁻¹)
    have hu' := (ZMod.isUnit_iff_coprime u q).mpr hu
    have hb : IsUnit b := ((ZMod.isUnit_iff_coprime a q).mpr ha).mul (by
      refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
      exact ZMod.inv_mul_of_unit _ hu')
    have hcle : ((∑ v₁ ∈ Ioc l₁ r₁, ∑ v₂ ∈ Ioc l₂ r₂, hbKernel a q (u*v₁*v₂) : ℝ) : ℂ) =
        rect q (l₁+1) (r₁-l₁) (l₂+1) (r₂-l₂) b := by
      push_cast
      simp_rw [center_hb a q u _ _ hu]
      rw [sum_Ioc_eq_range]
      unfold rect
      refine sum_congr rfl fun s _ => ?_
      rw [sum_Ioc_eq_range]
      exact sum_congr rfl fun t _ => by push_cast; rfl
    have he := congrArg norm hcle
    rw [Complex.norm_real, Real.norm_eq_abs] at he
    rw [he, rect_truncate _ _ _ _ _ _ hb]
    exact rect_bound_short q (l₁+1) ((r₁-l₁) % q) (l₂+1) ((r₂-l₂) % q)
      (Nat.mod_lt _ hq).le b hb
  · simp_rw [hb_not_coprime a q u _ _ ha hu, sum_const_zero, abs_zero]
    positivity

end Pascal.Two

end SourceTwoRect

end PsLibPTwo074Scope

section PsLibPTwo076Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Two076
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of TwoPower.
namespace Pascal.Two

open Finset Goldbach.Dyadic2k.HighModulus
open scoped BigOperators

theorem rectangle_bound_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a q u l₁ r₁ l₂ r₂ : ℕ, 0 < q → a.Coprime q →
      |∑ v₁ ∈ Ioc l₁ r₁, ∑ v₂ ∈ Ioc l₂ r₂, hbKernel a q (u*v₁*v₂)| ≤
        C * (q : ℝ) ^ (1/2 + ε) := by
  let α := ε / 4
  have hα : 0 < α := by positivity
  obtain ⟨M, hM, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow α hα
  let B := 1 + 1 / α
  have hB : 0 < B := by unfold B; positivity
  refine ⟨35 * M^2 * B^2, by positivity, fun a q u l₁ r₁ l₂ r₂ hq ha => ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hqpos : (0 : ℝ) < q := by linarith
  let t := (q : ℝ) ^ α
  have ht : 1 ≤ t := Real.one_le_rpow hq' hα.le
  have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq'
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  rw [show Real.log t = α * Real.log q from Real.log_rpow hqpos _] at hlog
  have hlog' : Real.log (q : ℝ) ≤ t / α := (le_div_iff₀ hα).mpr (by linarith)
  have hBt : B*t = t+t/α := by unfold B; ring
  have hlog'' : 1+Real.log (q : ℝ) ≤ B*t := by rw [hBt]; linarith
  have hdiv' : (q.divisors.card : ℝ) ≤ M*t := hdiv q hq
  have hnn : 0 ≤ (q : ℝ) := hqpos.le
  have ht4 : t^4 = (q : ℝ)^ε := by
    rw [show t^4 = (q : ℝ)^(α*(4 : ℝ)) from (Real.rpow_mul_natCast hnn _ _).symm]
    congr 1
    dsimp [α]
    ring
  calc
    _ ≤ 35 * (q.divisors.card : ℝ)^2 * (1+Real.log q)^2 * Real.sqrt q :=
      rectangle_bound a q u l₁ r₁ l₂ r₂ hq ha
    _ ≤ 35 * (M*t)^2 * (B*t)^2 * Real.sqrt q := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hdiv' 2
      have h2 := pow_le_pow_left₀ (show 0 ≤ 1+Real.log q by positivity) hlog'' 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
          (by positivity)) (Real.sqrt_nonneg _)
    _ = (35*M^2*B^2) * (Real.sqrt q * t^4) := by ring
    _ = _ := by rw [ht4, Real.sqrt_eq_rpow, ← Real.rpow_add hqpos]

end Pascal.Two

end PsLibPTwo076Scope

section PsLibPPrime075Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime075
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeTwoRows.
namespace Pascal.Prime

open Finset
open Goldbach.Dyadic2k.HighModulus (hbKernel r3_abel_bound)
open SingleSmoothHighModulus.Task3.Bonferroni (trunc divisor trunc_eq_signed_layers)
open SingleSmoothHighModulus.Task3.R2Rows (interval_multiples_sum retained_layer_card)
open scoped Pointwise

noncomputable section

theorem interval_weighted_of_prefix (K F : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hm : Monotone F) (hF0 : F 0 = 0) (L U : ℕ)
    (hK : ∀ Y, |∑ v ∈ range Y, K v| ≤ B) :
    |∑ v ∈ Ico L U, F v * K v| ≤ 2 * B * F U := by
  by_cases hU : U = 0
  · simp [hU,hF0]
  let G (v : ℕ) : ℝ := if L ≤ v then F v else 0
  have hG0 : G 0 = 0 := by simp [G,hF0]
  have hG : Monotone G := by
    intro v w hvw
    dsimp [G]
    split_ifs with hv hw
    · exact hm hvw
    · exact (hw (hv.trans hvw)).elim
    · exact hF0 ▸ hm (Nat.zero_le w)
    · exact le_rfl
  have he : (∑ v ∈ Ico L U, F v * K v) =
      ∑ v ∈ range U, G v * K v := by
    simp only [G, ite_mul, zero_mul, ← sum_filter]
    congr 1
    ext v
    simp [and_comm]
  rw [he]
  let c := 2/B
  have hc : 0 < c := by dsimp [c]; positivity
  have hp (N : ℕ) : |∑ v ∈ range N, c * K v| ≤ 2 := by
    rw [← mul_sum, abs_mul, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left (hK N) hc.le).trans_eq (by dsimp [c]; field_simp)
  have hh := r3_abel_bound G (fun n => c*K n) hG hG0 hp (U-1)
  simp only [show ∀ v, G v * (c*K v) = c*(G v*K v) from fun _ => by ring,
    ← mul_sum, abs_mul, abs_of_pos hc] at hh
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hU)] at hh
  have hlast : G (U-1) ≤ F U := by
    dsimp only [G]
    split
    · exact hm (Nat.sub_le _ _)
    · exact hF0 ▸ hm (Nat.zero_le U)
  apply (le_of_mul_le_mul_left ?_ hc)
  refine hh.trans ((mul_le_mul_of_nonneg_left hlast (by norm_num)).trans_eq ?_)
  dsimp [c]
  field_simp
  ring

def RectangleBound (a q : ℕ) (B : ℝ) : Prop :=
  ∀ u L U L' U' : ℕ,
    |∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', hbKernel a q (u*v*w)| ≤ B

private theorem Ico_as_Ioc {L U : ℕ} (hL : 0 < L) (hU : 0 < U) :
    Ico L U = Ioc (L-1) (U-1) := by
  ext n
  simp only [mem_Ico,mem_Ioc]
  omega

theorem rectangle_of_positive {a q : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    RectangleBound a q
      (35*(q.divisors.card:ℝ)^2*(1+Real.log q)^2*Real.sqrt q) := by
  let B := 35*(q.divisors.card:ℝ)^2*(1+Real.log q)^2*Real.sqrt q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  intro u L U L' U'
  by_cases hU : U = 0
  · simpa [hU, Ico_eq_empty_of_le] using hB
  by_cases hU' : U' = 0
  · simpa [hU', Ico_eq_empty_of_le] using hB
  let LA := max 1 L
  let LB := max 1 L'
  have hLA : 0 < LA := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hLB : 0 < LB := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hI (V W : ℕ) : (Ico V W).erase 0 = Ico (max 1 V) W := by
    ext n
    simp only [mem_erase, mem_Ico, max_le_iff]
    omega
  have hzero : hbKernel a q 0 = 0 := by
    rcases eq_or_ne q 1 with rfl | hq₁
    · simp [hbKernel, Nat.mod_one]
    have hz : ¬ 0 = a % q := by
      intro h
      have hd : q ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by simpa using h.symm)
      exact hq₁ (by simpa [Nat.gcd_eq_right hd] using ha.gcd_eq_one)
    simp [hbKernel,hz,hq₁]
  have hcut : (∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U', hbKernel a q (u*v*w')) =
      ∑ v ∈ Ico LA U, ∑ w' ∈ Ico LB U', hbKernel a q (u*v*w') := by
    rw [← hI, ← hI]
    rw [sum_subset (erase_subset _ _)]
    · refine sum_congr rfl fun v _ => ?_
      exact (sum_subset (erase_subset _ _) (fun w' _ h => by
        have hz : w' = 0 := by
          by_contra hn; exact h (mem_erase.mpr ⟨hn, ‹w' ∈ Ico L' U'›⟩)
        simp [hz,hzero])).symm
    · intro v hv h
      have hz : v = 0 := by
        by_contra hn; exact h (mem_erase.mpr ⟨hn,hv⟩)
      simp [hz,hzero]
  rw [hcut, Ico_as_Ioc hLA (Nat.pos_of_ne_zero hU), Ico_as_Ioc hLB (Nat.pos_of_ne_zero hU')]
  exact Pascal.Two.rectangle_bound a q u _ _ _ _ hq ha

theorem rectangle_weighted {a q : ℕ} {B : ℝ} (hB : 0 < B) (hR : RectangleBound a q B)
    (u L U L' U' : ℕ) (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', F v * G w * hbKernel a q (u*v*w)| ≤
      4 * B * F U * G U' := by
  let K := fun v => ∑ w ∈ Ico L' U', G w * hbKernel a q (u*v*w)
  have he : (∑ v ∈ Ico L U, ∑ w ∈ Ico L' U', F v * G w * hbKernel a q (u*v*w)) =
      ∑ v ∈ Ico L U, F v*K v := by
    simp [K, mul_sum, mul_assoc]
  rw [he]
  by_cases hz : G U' = 0
  · have hzero : ∀ w ∈ Ico L' U', G w = 0 := by
      intro w hw
      exact le_antisymm ((hG (mem_Ico.mp hw).2.le).trans_eq hz)
        (hG0 ▸ hG (Nat.zero_le w))
    have hK (v : ℕ) : K v = 0 := by
      exact sum_eq_zero fun w hw => by rw [hzero w hw, zero_mul]
    simp [hK, hz]
  have hGU : 0 < G U' := lt_of_le_of_ne (hG0 ▸ hG (Nat.zero_le U')) (Ne.symm hz)
  have hp (Y : ℕ) : |∑ v ∈ range Y, K v| ≤ 2*B*G U' := by
    have he' : (∑ v ∈ range Y, K v) = ∑ w ∈ Ico L' U',
        G w * ∑ v ∈ range Y, hbKernel a q (u*v*w) := by
      dsimp [K]
      rw [sum_comm]
      simp only [mul_sum]
    rw [he']
    refine interval_weighted_of_prefix _ G hB hG hG0 L' U' fun Z => ?_
    rw [sum_comm]
    have hI (n : ℕ) : Ico 0 n = range n := by ext j; simp
    simpa only [hI] using hR u 0 Y 0 Z
  exact (interval_weighted_of_prefix K F (by positivity) hF hF0 L U hp).trans_eq (by ring)

 
theorem rectangle_divisor_weighted {a q : ℕ} {B : ℝ} (hB : 0 < B)
    (hR : RectangleBound a q B) (u L U L' U' d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ (Ico L U).filter (fun v => d ∣ v),
      ∑ w ∈ (Ico L' U').filter (fun w => e ∣ w),
        F v * G w * hbKernel a q (u*v*w)| ≤ 4 * B * F U * G U' := by
  rw [interval_multiples_sum _ _ _ hd]
  simp_rw [interval_multiples_sum L' U' e he]
  let F' (v : ℕ) := F (min U (d*v))
  let G' (w : ℕ) := G (min U' (e*w))
  have hp : Monotone F' := fun _ _ h => hF (min_le_min_left U (Nat.mul_le_mul_left d h))
  have hq : Monotone G' := fun _ _ h => hG (min_le_min_left U' (Nat.mul_le_mul_left e h))
  have hp₀ : F' 0 = 0 := by simp [F',hF0]
  have hq₀ : G' 0 = 0 := by simp [G',hG0]
  have heq : (∑ v ∈ Ico (L ⌈/⌉ d) (U ⌈/⌉ d),
      ∑ w ∈ Ico (L' ⌈/⌉ e) (U' ⌈/⌉ e), F (d*v) * G (e*w) * hbKernel a q (u*(d*v)*(e*w))) =
      ∑ v ∈ Ico (L ⌈/⌉ d) (U ⌈/⌉ d), ∑ w ∈ Ico (L' ⌈/⌉ e) (U' ⌈/⌉ e),
        F' v * G' w * hbKernel a q ((u*d*e)*v*w) := by
    refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
    have hv' : d*v < U := by
      by_contra! h
      exact (mem_Ico.mp hv).2.not_ge ((ceilDiv_le_iff_le_mul hd).mpr h)
    have hw' : e*w < U' := by
      by_contra! h
      exact (mem_Ico.mp hw).2.not_ge ((ceilDiv_le_iff_le_mul he).mpr h)
    change _ = F (min U (d*v)) * G (min U' (e*w)) * hbKernel a q ((u*d*e)*v*w)
    rw [min_eq_right hv'.le,min_eq_right hw'.le,
      show u*(d*v)*(e*w) = (u*d*e)*v*w by ring]
  rw [heq]
  refine (rectangle_weighted hB hR _ _ _ _ _ F' G' hp hq hp₀ hq₀).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF (min_le_left _ _)) (by positivity))
    (hG (min_le_left _ _)) (hq₀ ▸ hq (Nat.zero_le _))
    (by have hf := hF0 ▸ hF (Nat.zero_le U); positivity)

private theorem signed_layers_bound (P w D : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w) (V : Finset ℕ) (K : ℕ → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ t, 0 < t → |∑ v ∈ V.filter (fun v => t ∣ v), K v| ≤ C) :
    |∑ v ∈ V, (trunc P D v : ℝ)*K v| ≤ (D+1:ℝ)*(w:ℝ)^D*C := by
  have hex (v : ℕ) :
      (trunc P D v : ℝ) =
      ∑ j ∈ range (D+1), ∑ s ∈ P.primeFactors.powersetCard j,
        if divisor s ∣ v then (-1:ℝ)^j else 0 := by
    rw [trunc_eq_signed_layers]
    push_cast
    rfl
  simp_rw [hex, sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (D+1), (w:ℝ)^D*C := by
      apply sum_le_sum
      intro j hj
      rw [sum_comm]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _s ∈ P.primeFactors.powersetCard j, C := by
          apply sum_le_sum
          intro s hs
          have hd : 0 < divisor s := Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors ((mem_powersetCard.mp hs).1 hp)).pos
          simp_rw [ite_mul, zero_mul, ← sum_filter, ← mul_sum, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul]
          exact hK _ hd
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hC
          exact_mod_cast retained_layer_card P w D j hw hP (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp; ring

theorem truncated_two_row {a q : ℕ} {B : ℝ} (hB : 0 < B)
    (hR : RectangleBound a q B) (P w D u L U L' U' : ℕ) (hw : 0 < w)
    (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ) * (trunc P D w':ℝ) *
          (F v * G w' * hbKernel a q (u*v*w'))| ≤
      ((D+1:ℝ)*(w:ℝ)^D)^2 * (4*B*F U*G U') := by
  let C := 4*B*F U*G U'
  have hFU : 0 ≤ F U := hF0 ▸ hF (Nat.zero_le _)
  have hGU : 0 ≤ G U' := hG0 ▸ hG (Nat.zero_le _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J := fun v w' => F v * G w' * hbKernel a q (u*v*w')
  let K := fun v => ∑ w' ∈ Ico L' U', (trunc P D w':ℝ) * J v w'
  have he : (∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ) * (trunc P D w':ℝ) * J v w') =
      ∑ v ∈ Ico L U, (trunc P D v:ℝ) * K v := by
    simp only [K, mul_sum, mul_assoc]
  change |(∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
      (trunc P D v:ℝ) * (trunc P D w':ℝ) * J v w')| ≤ _
  rw [he]
  refine (signed_layers_bound P w D hw hP _ K (C := (D+1:ℝ)*(w:ℝ)^D*C)
    (by positivity) (fun d hd => ?_)).trans_eq (by dsimp [C]; ring)
  have he' : (∑ v ∈ (Ico L U).filter (fun v => d ∣ v), K v) =
      ∑ w' ∈ Ico L' U', (trunc P D w':ℝ) *
        ∑ v ∈ (Ico L U).filter (fun v => d ∣ v), J v w' := by
    dsimp only [K]
    rw [sum_comm]
    simp only [mul_sum]
  rw [he']
  refine signed_layers_bound P w D hw hP _ _ hC (fun e he => ?_)
  rw [sum_comm]
  exact rectangle_divisor_weighted hB hR u L U L' U' d e hd he F G hF hG hF0 hG0

end

end Pascal.Prime

end PsLibPPrime075Scope

section PsLibPPrime077Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime077
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of PrimeSmoothBudget, PrimeMaskBudget, PrimeSmoothAtoms, PrimeSmoothTriple, PrimeLongBudget.
section SourcePrimeSmoothBudget

namespace Pascal.Prime

open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3.Bonferroni
open scoped Classical

noncomputable section

theorem one_row_sum {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1)
    (P w D u L U : ℕ) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F : ℕ → ℝ) (hm : Monotone F) (hF0 : F 0 = 0) :
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, (trunc P D (u*v):ℝ)*(F v*hbKernel a q (u*v))| ≤
      (⌊Q⌋₊:ℝ) * ((D+1:ℝ)*(w:ℝ)^D*(4*F U)) := by
  let E := (D+1:ℝ)*(w:ℝ)^D*(4*F U)
  have hE : 0 ≤ E := by
    have h := hF0 ▸ hm (Nat.zero_le U)
    unfold E; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ sourceModuli a Q, E := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq₁,ha⟩ := mem_filter.mp hq
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq₁).1⟩
      rw [abs_mul]
      exact (mul_le_mul (hc q hq) (truncated_one_row ha.symm P w D u L U hw hP F hm hF0)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = ((sourceModuli a Q).card:ℝ)*E := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast ((card_filter_le _ _).trans (show (Icc 1 ⌊Q⌋₊).card ≤ ⌊Q⌋₊ by simp))

theorem two_row_sum {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1) {B : ℕ → ℝ}
    (hB : ∀ q ∈ sourceModuli a Q, 0 < B q ∧ RectangleBound a q (B q))
    (P w D u L U L' U' : ℕ) (hw : 0 < w) (hP : ∀ p ∈ P.primeFactors, p ≤ w)
    (F G : ℕ → ℝ) (hF : Monotone F) (hG : Monotone G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| ≤
      ((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U') * (∑ q ∈ sourceModuli a Q, B q) := by
  let R := ((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U')
  calc
    _ ≤ ∑ q ∈ sourceModuli a Q, |c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ sourceModuli a Q, R*B q := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      obtain ⟨hpos,hrect⟩ := hB q hq
      refine (mul_le_mul (hc q hq) (truncated_two_row hpos hrect P w D u L U L' U'
        hw hP F G hF hG hF0 hG0) (abs_nonneg _) zero_le_one).trans_eq ?_
      dsimp [R]; ring
    _ = _ := by rw [mul_sum]

theorem two_row_weil (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ {a : ℕ} {Q : ℝ} {c : ℕ → ℝ}, 0 < Q →
    (∀ q ∈ sourceModuli a Q, |c q| ≤ 1) →
    ∀ (P w D u L U L' U' : ℕ), 0 < w → (∀ p ∈ P.primeFactors, p ≤ w) →
    ∀ (F G : ℕ → ℝ), Monotone F → Monotone G → F 0 = 0 → G 0 = 0 →
    |∑ q ∈ sourceModuli a Q, c q *
      ∑ v ∈ Ico L U, ∑ w' ∈ Ico L' U',
        (trunc P D v:ℝ)*(trunc P D w':ℝ)*(F v*G w'*hbKernel a q (u*v*w'))| ≤
      C*Q^(3/2+ε)*((D+1:ℝ)*(w:ℝ)^D)^2*(4*F U*G U') := by
  obtain ⟨C,hC,hpow⟩ := Pascal.Two.rectangle_bound_rpow ε hε
  refine ⟨C,hC,?_⟩
  intro a Q c hQ hc P w D u L U L' U' hw hP F G hF hG hF0 hG0
  let B (q : ℕ) := C*(q:ℝ)^(1/2+ε)
  have hB (q : ℕ) (hq : q ∈ sourceModuli a Q) : 0 < B q ∧ RectangleBound a q (B q) := by
    obtain ⟨hQq,ha⟩ := mem_filter.mp hq
    have hp : 0 < q := (mem_Icc.mp hQq).1
    have hq' : (0:ℝ) < q := by exact_mod_cast hp
    refine ⟨mul_pos hC (rpow_pos_of_pos hq' _),?_⟩
    intro z L1 U1 L2 U2
    let V1 := Ico L1 U1
    let V2 := Ico L2 U2
    have he (L U : ℕ) : (Ico L U).erase 0 = Ioc (L-1) (U-1) := by
      ext n
      simp only [mem_erase,mem_Ico,mem_Ioc]
      omega
    have hzero : hbKernel a q 0 = 0 := by
      rcases eq_or_ne q 1 with rfl | hq₁
      · simp [hbKernel,Nat.mod_one]
      have hz : ¬ 0 = a % q := by
        intro h
        have hd : q ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h.symm
        exact hq₁ (by simpa [Nat.gcd_eq_right hd] using ha.symm.gcd_eq_one)
      simp [hbKernel,hz,hq₁]
    have hI : (∑ v ∈ V1, ∑ w ∈ V2, hbKernel a q (z*v*w)) =
        ∑ v ∈ V1.erase 0, ∑ w ∈ V2.erase 0, hbKernel a q (z*v*w) := by
      rw [sum_subset (erase_subset _ _)]
      · refine sum_congr rfl fun v _ => ?_
        exact (sum_subset (erase_subset _ _) (fun w hw h => by
          have hz : w = 0 := by by_contra hn; exact h (mem_erase.mpr ⟨hn,hw⟩)
          simp [hz,hzero])).symm
      · intro v hv h
        have hz : v = 0 := by by_contra hn; exact h (mem_erase.mpr ⟨hn,hv⟩)
        simp [hz,hzero]
    change |∑ v ∈ V1, ∑ w ∈ V2, hbKernel a q (z*v*w)| ≤ B q
    rw [hI,show V1.erase 0 = Ioc (L1-1) (U1-1) from he _ _,
      show V2.erase 0 = Ioc (L2-1) (U2-1) from he _ _]
    exact hpow a q z _ _ _ _ hp ha.symm
  refine (two_row_sum hc hB P w D u L U L' U' hw hP F G hF hG hF0 hG0).trans ?_
  have hsum : ∑ q ∈ sourceModuli a Q, B q ≤ C*Q^(3/2+ε) := by
    have hc' : ((sourceModuli a Q).card:ℝ) ≤ Q := (by exact_mod_cast
      ((card_filter_le _ _).trans (show (Icc 1 ⌊Q⌋₊).card ≤ ⌊Q⌋₊ by simp)) :
        ((sourceModuli a Q).card:ℝ) ≤ ⌊Q⌋₊).trans (Nat.floor_le hQ.le)
    calc
      _ ≤ ∑ _q ∈ sourceModuli a Q, C*Q^(1/2+ε) := by
        refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ hC.le
        apply rpow_le_rpow (by positivity) _ (by positivity)
        exact (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2 :
          (q:ℝ) ≤ ⌊Q⌋₊).trans (Nat.floor_le hQ.le)
      _ = ((sourceModuli a Q).card:ℝ)*(C*Q^(1/2+ε)) := by simp
      _ ≤ Q*(C*Q^(1/2+ε)) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by
        rw [show (3/2+ε:ℝ) = (1/2+ε)+1 by ring, rpow_add_one hQ.ne']
        ring
  have h1 : 0 ≤ F U := hF0 ▸ hF (Nat.zero_le _)
  have h2 : 0 ≤ G U' := hG0 ▸ hG (Nat.zero_le _)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end

end Pascal.Prime

end SourcePrimeSmoothBudget

section SourcePrimeMaskBudget

namespace Pascal.Prime

open Finset Filter Real
open Goldbach.Dyadic2k.HighModulus
open SingleSmoothHighModulus.Task3Boundary (L)

noncomputable section

def maskDepth (H J : ℕ) : ℕ := ⌈(J:ℝ)*Real.log (L H)/Real.log 2⌉₊

theorem maskDepth_pays (H J : ℕ) : L H^J ≤ (2:ℝ)^maskDepth H J := by
  have hL : 0 < L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have hd := Nat.le_ceil ((J:ℝ)*Real.log (L H)/Real.log 2)
  have hlog : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm := (div_le_iff₀ hlog).mp hd
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  exact hm

theorem eventually_maskCost (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop,
      1 ≤ ablRoughPrimeBound H ∧
      ((maskDepth H J+1:ℕ):ℝ)*(ablRoughPrimeBound H:ℝ)^(maskDepth H J) ≤ (H:ℝ)^δ := by
  let U := fun H : ℕ => Real.log (Real.log (H:ℝ))
  let C := (2:ℝ)*J / Real.log 2 + 1
  have hc : 0 < C := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [C]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have htL := Real.tendsto_log_atTop.comp ht
  have htU := Real.tendsto_log_atTop.comp htL
  filter_upwards [htU.eventually_ge_atTop 1, htU.eventually_ge_atTop (2*C/δ),
    htL.eventually_ge_atTop 2, eventually_gt_atTop (0:ℕ),
    ht.eventually (abl_eventually_logPower_le_roughCutoff 0 (C := 2) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := C+1) (η := δ/2) (by positivity) (by positivity))]
    with H hU hU' hL hHnat hrough hcheap
  change 1 ≤ U H at hU
  change 2*C/δ ≤ U H at hU'
  change 2 ≤ Real.log H at hL
  change (C+1) * Real.log H^1 ≤ (H:ℝ)^(δ/2) at hcheap
  have hL' : 0 < Real.log H := by linarith
  have hU₀ : 0 < U H := by linarith
  have hH : (0:ℝ) < H := by exact_mod_cast hHnat
  have hUlog : U H ≤ Real.log H :=
    (Real.log_le_sub_one_of_pos hL').trans (by linarith)
  have hL1 : 1 ≤ L H := by unfold L; linarith
  have hLbound : Real.log (L H) ≤ 2*U H := by
    have he : L H ≤ (Real.log H)^2 := by unfold L; nlinarith [sq_nonneg (Real.log H - 2)]
    refine (Real.log_le_log (zero_lt_one.trans_le hL1) he).trans_eq ?_
    rw [Real.log_pow]
    rfl
  have hD : (maskDepth H J:ℝ) ≤ C*U H := by
    have harg : 0 ≤ (J:ℝ)*Real.log (L H)/Real.log 2 := by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL1)) hlog2.le
    have he := (Nat.ceil_lt_add_one harg).le
    have hf := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLbound
      (Nat.cast_nonneg (α := ℝ) J)) hlog2.le
    unfold maskDepth
    calc
      _ ≤ (J:ℝ)*Real.log (L H)/Real.log 2+1 := he
      _ ≤ (J:ℝ)*(2*U H)/Real.log 2+1 := add_le_add_left hf 1
      _ = (2*(J:ℝ)/Real.log 2)*U H+1 := by ring
      _ ≤ _ := by dsimp [C]; linarith
  have hcut : 2 ≤ ablRoughCutoff H := by simpa using hrough
  have hw : 1 ≤ ablRoughPrimeBound H := Nat.le_floor (one_le_two.trans hcut)
  refine ⟨hw,?_⟩
  have hcheap' : ((maskDepth H J+1:ℕ):ℝ) ≤ (H:ℝ)^(δ/2) := by
    rw [pow_one] at hcheap
    push_cast
    exact (add_le_add_left hD 1).trans
      ((show C*U H+1 ≤ (C+1)*Real.log H by nlinarith [mul_le_mul_of_nonneg_left hUlog hc.le]).trans hcheap)
  have hbound : (ablRoughPrimeBound H:ℝ) ^ maskDepth H J ≤ (H:ℝ)^(δ/2) := by
    have hw0 : (0:ℝ) < ablRoughPrimeBound H := by exact_mod_cast hw
    apply (Real.log_le_log_iff (pow_pos hw0 _) (by positivity)).mp
    rw [Real.log_pow,Real.log_rpow hH]
    have hd : Real.log (ablRoughPrimeBound H : ℝ) ≤ Real.log H / (U H)^2 := by
      have hh := Real.log_le_log hw0 (Nat.floor_le (Real.exp_nonneg _))
      change Real.log (ablRoughPrimeBound H : ℝ) ≤
        Real.log (Real.exp (Real.log H / (U H)^2)) at hh
      simpa only [Real.log_exp] using hh
    calc
      _ ≤ (C*U H)*(Real.log H/(U H)^2) :=
        mul_le_mul hD hd (Real.log_nonneg (by exact_mod_cast hw)) (by positivity)
      _ = (C/U H)*Real.log H := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hU₀).mpr (by
          have hx := (div_le_iff₀ hδ).mp hU'
          linarith)) hL'.le
  exact (mul_le_mul hcheap' hbound (by positivity) (by positivity)).trans_eq
    (by rw [← Real.rpow_add hH]; congr 1; ring)

end

end Pascal.Prime

end SourcePrimeMaskBudget

section SourcePrimeSmoothAtoms

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open SingleSmoothHighModulus.Task3.Bonferroni (indicator trunc pointwise_tau_remainder_of_dvd)
open scoped Classical

noncomputable section

theorem meshAtom_smooth {H T P j W : ℕ} (hH : 1 < H) (b : Slot j → Fin (depth H))
    (k : Slot j → Fin (r3Count H W)) (i : Slot j) (hi : smoothSlot i) :
    ∃ L U : ℕ, ∃ A : Arith, Monotone A ∧ A 0 = 0 ∧ U ≤ H+1 ∧
      (∀ n, A n ≤ 1+Real.log n) ∧
      (Ico L U ⊆ r3Fiber H W (k i).val) ∧
      (∀ n, hbMeshAtom (T := T) (P := P) W b k i n =
        if n ∈ Ico L U then sift P A n else 0) := by
  let L := max (2^(b i).val) ⌈r3Base H W (k i).val⌉₊
  let U := min (2*2^(b i).val) (min (H+1) ⌈r3Base H W ((k i).val+1)⌉₊)
  have hU : U ≤ H+1 := (min_le_right _ _).trans (min_le_left _ _)
  have he (n : ℕ) (hn : 0 < n) :
      n ∈ Ico L U ↔ n ∈ r3Fiber H W (k i).val ∧ Nat.log 2 n = (b i).val := by
    rw [r3_fiber_interval hH, Nat.log_eq_iff (Or.inr ⟨by decide, hn.ne'⟩), pow_succ, mul_comm _ 2]
    simp only [L,U,mem_Ico,max_le_iff,lt_min_iff]
    tauto
  refine ⟨L,U,hbAtom T j i,?_,ArithmeticFunction.map_zero,hU,?_,?_,?_⟩
  · rcases smooth_atom i hi with h|h
    · rw [h]; exact fun a b hab => by
        by_cases h₀ : a = 0
        · simp [h₀, Real.log_natCast_nonneg]
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h₀) (by exact_mod_cast hab)
    · rw [h]
      intro a b hab
      by_cases ha : a = 0
      · simp [ha, zeta_apply]
        split <;> norm_num
      · have hb : b ≠ 0 := (Nat.pos_of_ne_zero ha).trans_le hab |>.ne'
        norm_num [zeta_apply_ne ha,zeta_apply_ne hb]
  · intro n
    rcases smooth_atom i hi with h|h
    · rw [h]
      simp [log_apply]
    · by_cases hn : n = 0
      · subst n; simp
      · rw [h]
        have hz : (zeta:Arith) n = 1 := by simp [zeta_apply_ne hn]
        rw [hz]
        linarith [Real.log_natCast_nonneg n]
  · intro n hn
    have hpos : 0 < n := (Nat.two_pow_pos (b i).val).trans_le
      ((le_max_left _ _).trans (mem_Ico.mp hn).1)
    exact ((he n hpos).mp hn).1
  · intro n
    by_cases hn : n = 0
    · subst n; simp
    change (if n ∈ r3Fiber H W (k i).val then band (sift P (hbAtom T j i)) (b i).val n else 0) = _
    rw [show band (sift P (hbAtom T j i)) (b i).val n =
      (if Nat.log 2 n = (b i).val then sift P (hbAtom T j i) n else 0) from rfl]
    simp only [he n (Nat.pos_of_ne_zero hn), ite_and]

theorem primeRoughProduct_ne (H : ℕ) : primeRoughProduct H ≠ 0 :=
  Nat.factorial_ne_zero _

theorem primeRoughProduct_factors (H : ℕ) :
    ∀ p ∈ (primeRoughProduct H).primeFactors, p ≤ ablRoughPrimeBound H := by
  intro p hp
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact hprime.dvd_factorial.mp hd

theorem sift_smooth_indicator (P : ℕ) (A : Arith) (n : ℕ) :
    sift P A n = A n * (indicator P n : ℝ) := by
  simp only [sift_apply,indicator,Int.cast_ite,Int.cast_zero,Int.cast_one,mul_ite,mul_zero,mul_one]

theorem rough_indicator_coprime {P u v : ℕ} (hc : u.Coprime P) :
    indicator P (u*v) = indicator P v := by
  by_cases hv : v.Coprime P
  · have h : (u*v).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨hc,hv⟩
    simp only [indicator,ite_eq_left h,ite_eq_left hv]
  · have h : ¬ (u*v).Coprime P := fun hh => hv (Nat.coprime_mul_iff_left.mp hh).2
    simp only [indicator,ite_eq_right h,ite_eq_right hv]

theorem approx_indicator {n d P D : ℕ} (hn : n ≠ 0) (hP : P ≠ 0) (hd : d ∣ n) :
    |(indicator P d : ℝ) - (trunc P D d : ℝ)| ≤ (n.divisors.card:ℝ)^2/(2:ℝ)^D := by
  exact_mod_cast pointwise_tau_remainder_of_dvd hn hd hP D

theorem approx_indicator_pair {n d e P D : ℕ} (hn : n ≠ 0) (hP : P ≠ 0)
    (hd : d ∣ n) (he : e ∣ n) :
    |(indicator P d : ℝ)*(indicator P e : ℝ) - (trunc P D d : ℝ)*(trunc P D e : ℝ)| ≤
      3*((n.divisors.card:ℝ)^4/(2:ℝ)^D) := by
  let Z := (n.divisors.card:ℝ)
  have hZ : 1 ≤ Z := by
    unfold Z
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨n,Nat.mem_divisors_self _ hn⟩)
  have hi (u : ℕ) : |(indicator P u:ℝ)| ≤ 1 := by unfold indicator; split <;> norm_num
  have hd' := approx_indicator (D := D) hn hP hd
  have he' := approx_indicator (D := D) hn hP he
  have htr : |(trunc P D d:ℝ)| ≤ Z^2+1 := by
    calc
      _ ≤ |(indicator P d:ℝ)-(trunc P D d:ℝ)| + |(indicator P d:ℝ)| := by
        have ha := abs_sub (indicator P d:ℝ) ((indicator P d:ℝ)-(trunc P D d:ℝ))
        rw [sub_sub_cancel] at ha
        exact ha.trans_eq (add_comm ..)
      _ ≤ Z^2/(2:ℝ)^D+1 := add_le_add hd' (hi _)
      _ ≤ _ := add_le_add_left (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) 1
  have h1 := mul_le_mul hd' (hi e) (abs_nonneg _) (by positivity : 0 ≤ Z^2/(2:ℝ)^D)
  have h2 := mul_le_mul htr he' (abs_nonneg _) (by positivity : 0 ≤ Z^2+1)
  have heq : (indicator P d : ℝ)*(indicator P e : ℝ) - (trunc P D d : ℝ)*(trunc P D e : ℝ) =
      ((indicator P d : ℝ)-(trunc P D d:ℝ))*(indicator P e:ℝ) +
      (trunc P D d:ℝ)*((indicator P e:ℝ)-(trunc P D e:ℝ)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h1 h2).trans ?_
  field_simp
  have h₃ : Z^3 ≤ Z^4 := pow_le_pow_right₀ hZ (by decide)
  have h₂ : Z^2 ≤ Z^4 := pow_le_pow_right₀ hZ (by decide)
  nlinarith

end

end Pascal.Prime

end SourcePrimeSmoothAtoms

section SourcePrimeSmoothTriple

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open SingleSmoothHighModulus.Task3.Bonferroni (indicator trunc)
open scoped Classical Pointwise

noncomputable section

def signedInterval (D P l u : ℕ) (F : Arith) : Arith :=
  ⟨fun n => if n ∈ Ico l u then (trunc P D n:ℝ)*F n else 0, by simp⟩

def roughInterval (P l u : ℕ) (F : Arith) : Arith :=
  ⟨fun n => if n ∈ Ico l u then (indicator P n:ℝ)*F n else 0, by simp⟩

theorem tri_apply (F G B : Arith) (n : ℕ) :
    (B*(F*G)) n = ∑ u ∈ n.divisors, ∑ v ∈ (n/u).divisors,
      B u * F v * G (n/u/v) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun k z => B k * (F * G) z)]
  refine sum_congr rfl fun u _ => ?_
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem weighted_convolution {V S T : Finset ℕ} {F B : Arith} (W : ℕ → ℝ)
    (hS : ∀ m, B m ≠ 0 → m ∈ S) (hT : ∀ n, F n ≠ 0 → n ∈ T)
    (hP : ∀ m n, B m ≠ 0 → F n ≠ 0 → m*n ∈ V) :
    (∑ k ∈ V, (B*F) k*W k) = ∑ m ∈ S, ∑ n ∈ T, B m*F n*W (m*n) := by
  let K := fun m n => B m * F n * W (m*n)
  calc
    _ = ∑ k ∈ V, ∑ p ∈ (S ×ˢ T).filter (fun p => p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0), K p.1 p.2 := by
      refine sum_congr rfl fun k _ => ?_
      rw [ArithmeticFunction.mul_apply, sum_mul]
      have hsub : (S ×ˢ T).filter (fun p => p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) ⊆
          k.divisorsAntidiagonal := by
        intro p hp
        obtain ⟨_,he,h₁,h₂⟩ := mem_filter.mp hp
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨he,he ▸ mul_ne_zero h₁ h₂⟩
      have heq : (∑ p ∈ k.divisorsAntidiagonal, B p.1*F p.2*W k) =
          ∑ p ∈ k.divisorsAntidiagonal, K p.1 p.2 := by
        refine sum_congr rfl fun p hp => ?_
        simp only [K,(Nat.mem_divisorsAntidiagonal.mp hp).1]
      rw [heq]
      apply (sum_subset hsub ?_).symm
      intro p hp hz
      by_contra hne
      have hp' := left_ne_zero_of_mul hne
      have hp₁ := left_ne_zero_of_mul hp'
      have hp₂ := right_ne_zero_of_mul hp'
      exact hz (mem_filter.mpr ⟨mem_product.mpr ⟨hS _ hp₁,hT _ hp₂⟩,
        (Nat.mem_divisorsAntidiagonal.mp hp).1,
        (fun hv => hp₁ (by simp [hv])),(fun hv => hp₂ (by simp [hv]))⟩)
    _ = ∑ p ∈ S ×ˢ T, K p.1 p.2 := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      by_cases h₁ : p.1 = 0
      · simp [K,h₁]
      by_cases h₂ : p.2 = 0
      · simp [K,h₂]
      rw [show (∑ k ∈ V, if p.1*p.2=k ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 then K p.1 p.2 else 0) =
          ∑ k ∈ V, if p.1*p.2=k then K p.1 p.2 else 0 by
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : p.1*p.2=k <;> simp [hk,h₁,h₂],
        sum_ite_eq]
      split
      · rfl
      · next hnot =>
        by_contra hne
        have hp := left_ne_zero_of_mul (Ne.symm hne)
        exact hnot (hP _ _ (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
    _ = _ := by rw [sum_product']

theorem centered_triple {a q : ℕ} {V S T U : Finset ℕ} {F G B : Arith}
    (hS : ∀ m, B m ≠ 0 → m ∈ S) (hT : ∀ v, F v ≠ 0 → v ∈ T)
    (hU : ∀ w, G w ≠ 0 → w ∈ U)
    (hP : ∀ m v w, B m ≠ 0 → F v ≠ 0 → G w ≠ 0 → m*v*w ∈ V) :
    centeredOn a q V (B*(F*G)) =
      ∑ m ∈ S, ∑ v ∈ T, ∑ w ∈ U, B m*F v*G w*hbKernel a q (m*v*w) := by
  let W := T * U
  have hW (n : ℕ) (hn : (F*G) n ≠ 0) : n ∈ W := by
    obtain ⟨v,w,hvw,hv,hw⟩ := pair_nonzero hn
    rw [← hvw]
    exact mem_mul.mpr ⟨v,hT v hv,w,hU w hw,rfl⟩
  unfold centeredOn
  rw [weighted_convolution (fun n => hbKernel a q n) hS hW]
  · refine sum_congr rfl fun m _ => ?_
    simp_rw [mul_comm (B m),mul_assoc]
    rw [weighted_convolution (fun k => B m*hbKernel a q (m*k)) hT hU]
    · refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      rw [← mul_assoc m v w]
      ring
    · exact fun v w hv hw => mem_mul.mpr ⟨v,hT v hv,w,hU w hw,rfl⟩
  · intro m n hm hn
    obtain ⟨v,w,hvw,hv,hw⟩ := pair_nonzero hn
    rw [← hvw,← mul_assoc]
    exact hP _ _ _ hm hv hw

theorem triple_mask_error {H n P D l₁ u₁ l₂ u₂ b : ℕ} {B F G : Arith}
    (hn : 0 < n) (hH : n ≤ H) (hP : P ≠ 0)
    (hB : ∀ u, 0 < u → u ≤ H → |B u| ≤ L H^b*tau u^b)
    (hF : ∀ v, 0 < v → v ≤ H → |F v| ≤ L H)
    (hG : ∀ w, 0 < w → w ≤ H → |G w| ≤ L H) :
    |(B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) n -
      (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)) n| ≤
      (3*L H^(b+2)/(2:ℝ)^D)*tau n^(b+6) := by
  have hL : 0 ≤ L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have tau_mono {v : ℕ} (hv : v ∣ n) : tau v ≤ tau n := by
    unfold tau
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' hv)
  simp only [tri_apply, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let C := (3*L H^(b+2)/(2:ℝ)^D)*tau n^(b+4)
  have hC : 0 ≤ C := by unfold C tau; positivity
  calc
    _ ≤ ∑ _u ∈ n.divisors, tau n*C := by
      refine sum_le_sum fun u hu => (abs_sum_le_sum_abs _ _).trans ?_
      have hu' := Nat.dvd_of_mem_divisors hu
      have hup := Nat.pos_of_mem_divisors hu
      have hqu := Nat.div_pos (Nat.le_of_dvd hn hu') hup
      have hnorm (v : ℕ) (hv : v ∈ (n/u).divisors) :
          |B u * roughInterval P l₁ u₁ F v * roughInterval P l₂ u₂ G (n/u/v) -
            B u * signedInterval D P l₁ u₁ F v * signedInterval D P l₂ u₂ G (n/u/v)| ≤ C := by
        let w := n/u/v
        have hv' := Nat.dvd_of_mem_divisors hv
        have hvp := Nat.pos_of_mem_divisors hv
        have hwp : 0 < w := Nat.div_pos (Nat.le_of_dvd hqu hv') hvp
        have hdu : n/u ∣ n := Nat.div_dvd_of_dvd hu'
        have hdv : v ∣ n := hv'.trans hdu
        have hdw : w ∣ n := (Nat.div_dvd_of_dvd hv').trans hdu
        have hB' := (hB u hup ((Nat.le_of_dvd hn hu').trans hH)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hu') _) (by positivity))
        have hF' := hF v hvp ((Nat.le_of_dvd hn hdv).trans hH)
        have hG' := hG w hwp ((Nat.le_of_dvd hn hdw).trans hH)
        change |B u * (if v ∈ Ico l₁ u₁ then _ else 0) * (if w ∈ Ico l₂ u₂ then _ else 0) -
          B u * (if v ∈ Ico l₁ u₁ then _ else 0) * (if w ∈ Ico l₂ u₂ then _ else 0)| ≤ C
        split_ifs
        · have heq :
              B u*((indicator P v:ℝ)*F v)*((indicator P w:ℝ)*G w) -
                B u*((trunc P D v:ℝ)*F v)*((trunc P D w:ℝ)*G w) =
              (B u*F v*G w)*((indicator P v:ℝ)*(indicator P w:ℝ) -
                (trunc P D v:ℝ)*(trunc P D w:ℝ)) := by ring
          rw [heq,abs_mul,abs_mul,abs_mul]
          have ht : 0 ≤ tau n := Nat.cast_nonneg _
          refine (mul_le_mul (mul_le_mul (mul_le_mul hB' hF' (abs_nonneg _) (by positivity))
            hG' (abs_nonneg _) (by positivity)) (approx_indicator_pair (D := D) hn.ne' hP hdv hdw)
            (abs_nonneg _) (by positivity)).trans_eq ?_
          dsimp [C,tau] at *
          rw [pow_add (L H) b 2, pow_add _ b 4]
          ring
        all_goals simpa using hC
      calc
        _ ≤ ∑ _v ∈ (n/u).divisors, C := sum_le_sum fun v hv => hnorm v hv
        _ = (((n/u).divisors.card:ℕ):ℝ)*C := by simp
        _ ≤ tau n*C := mul_le_mul_of_nonneg_right (tau_mono (Nat.div_dvd_of_dvd hu')) hC
    _ = tau n*(tau n*C) := by simp [tau]
    _ = _ := by unfold C; rw [show b+6 = (b+4)+1+1 by omega]; simp only [pow_succ]; ring

theorem centered_diff_mask {a H P D l₁ u₁ l₂ u₂ b A : ℕ} {B F G : Arith} {Q : ℝ}
    {c : ℕ → ℝ} {V : Finset ℕ} (hH : 1 ≤ H) (hP : P ≠ 0)
    (hV : V ⊆ Ioc a H) (hQ : sourceModuli a Q ⊆ Icc 1 H)
    (hc : ∀ q ∈ sourceModuli a Q, |c q| ≤ 1)
    (hB : ∀ u, 0 < u → u ≤ H → |B u| ≤ L H^b*tau u^b)
    (hF : ∀ v, 0 < v → v ≤ H → |F v| ≤ L H)
    (hG : ∀ w, 0 < w → w ≤ H → |G w| ≤ L H)
    (hD : L H^(b+2+loss (b+6) 0+A) ≤ (2:ℝ)^D) :
    |∑ q ∈ sourceModuli a Q, c q *
      (centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) -
       centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)))| ≤
      9*H / L H^A := by
  let Z : ℝ := 3*L H^(b+2)/(2:ℝ)^D
  let f := fun n => (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) n -
    (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)) n
  have he : (∑ q ∈ sourceModuli a Q, c q *
      (centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G)) -
       centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G)))) =
      ∑ n ∈ V, f n * weightedKernel a (sourceModuli a Q) c n := by
    simp only [centeredOn, ← sum_sub_distrib, ← sub_mul, mul_sum]
    rw [sum_comm]
    simp only [weightedKernel, f, mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun q _ => by ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((weightedKernel_sparse (W := Z) hH hV hQ
    (by unfold Z L; positivity) hc (b := b+6) (f := f) (fun n hn => ?_)).trans ?_)
  · have hh := mem_Ioc.mp (hV hn)
    exact triple_mask_error ((Nat.zero_le a).trans_lt hh.1) hh.2 hP hB hF hG
  have hL : 0 < L H := by unfold L; linarith [Real.log_natCast_nonneg H]
  have hcard : V.card ≤ H := (card_le_card (show V ⊆ Icc 1 H from fun n hn =>
    let h := mem_Ioc.mp (hV hn)
    mem_Icc.mpr ⟨by omega,h.2⟩)).trans (by simp)
  have hs : Real.sqrt (V.card*(H:ℝ)) ≤ H := by
    apply (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  calc
    _ ≤ 3*Z*H*L H^loss (b+6) 0*L H^A := by gcongr
    _ = (9*H/(2:ℝ)^D)*L H^(b+2+loss (b+6) 0+A) := by
      simp only [Z,pow_add]
      ring
    _ ≤ (9*H/(2:ℝ)^D)*(2:ℝ)^D := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by field_simp

end

end Pascal.Prime

end SourcePrimeSmoothTriple

section SourcePrimeLongBudget

namespace Pascal.Prime

open Finset Filter ArithmeticFunction Real
open Goldbach.Dyadic2k.HighModulus WnqmGoldbach19.Boxes
open SingleSmoothHighModulus.Task3Boundary (L tau loss)
open scoped Classical

noncomputable section

set_option maxHeartbeats 700000 in

 
theorem eventually_long_saving (a A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (l u l₁ u₁ l₂ u₂ : ℕ) (C Q : ℝ) (lam : ℕ → ℝ) (B F G : Arith),
      a ≤ l → u ≤ H → 0 < Q → Q ≤ (H:ℝ)^(5/8:ℝ) → TriplyFactorable Q lam →
      (∀ t, B t ≠ 0 → t ∈ Ioc 0 H) →
      (∀ t, 0 < t → t ≤ H → |B t| ≤ L H^6*tau t^6) →
      (∑ t ∈ Ioc 0 H, |B t|) ≤ C*(H:ℝ)^(6/100:ℝ)*L H^6 → C ≤ 1 →
      Monotone F → Monotone G → F 0 = 0 → G 0 = 0 →
      (∀ n, F n ≤ 1+Real.log n) → (∀ n, G n ≤ 1+Real.log n) →
      u₁ ≤ H+1 → u₂ ≤ H+1 →
      (∀ m v w, B m ≠ 0 → v ∈ Ico l₁ u₁ → w ∈ Ico l₂ u₂ →
        F v ≠ 0 → G w ≠ 0 → m*v*w ∈ Ioc l u) →
      |∑ q ∈ sourceModuli a Q, lam q *
        centeredOn a q (Ioc l u)
          (B*(roughInterval (primeRoughProduct H) l₁ u₁ F *
            roughInterval (primeRoughProduct H) l₂ u₂ G))| ≤ (H:ℝ)/Real.log H^A := by
  let J := 6+2+loss (6+6) 0+(A+1)
  obtain ⟨K,hK,hweil⟩ := two_row_weil (1/2000) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  let δ : ℝ := 1/2000
  let θ : ℝ := (5/8)*(3/2+δ)+2*δ+6/100
  have hθ : θ < 1 := by norm_num [θ,δ]
  filter_upwards [eventually_maskCost J (δ := δ) (by norm_num [δ]), hlog.eventually_ge_atTop 18,
    eventually_ge_atTop 2,
    ht.eventually (abl_eventually_logPower_mul_le_rpow (A+8) (C := 2^13*K)
      (η := 1-θ) (by positivity) (by linarith))]
    with H hmask hL hH hcost
  intro l u l₁ u₁ l₂ u₂ C Q lam B F G ha hu hQ hQ' hlam hBS hB hmass hC
    hF hG hF0 hG0 hF' hG' hU₁ hU₂ hP
  let P := primeRoughProduct H
  let D := maskDepth H J
  let w := ablRoughPrimeBound H
  let V := Ioc l u
  let R := sourceModuli a Q
  let old := fun q => centeredOn a q V (B*(roughInterval P l₁ u₁ F * roughInterval P l₂ u₂ G))
  let new := fun q => centeredOn a q V (B*(signedInterval D P l₁ u₁ F * signedInterval D P l₂ u₂ G))
  have hV : V ⊆ Ioc a H := fun _ hn =>
    mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hu⟩
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH₀ := zero_lt_one.trans_le hH₁
  have hll : 18 ≤ Real.log H := hL
  have hlog₀ : 0 < Real.log H := by linarith
  have hlog₁ : 1 ≤ Real.log H := by linarith
  have hQH : Q ≤ H := hQ'.trans (Real.rpow_le_self_of_one_le hH₁ (by norm_num))
  have hR : R ⊆ Icc 1 H := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans (Nat.floor_le_of_le hQH)⟩
  have hcm (q : ℕ) (hq : q ∈ R) : |lam q| ≤ 1 := hlam.abs_le q (mem_Icc.mp (hR hq)).1
  have hbase (X : Arith) (hx : Monotone X) (hx₀ : X 0 = 0)
      (h : ∀ n, X n ≤ 1+Real.log n) : ∀ n, 0 < n → n ≤ H → |X n| ≤ L H := by
    intro n hn hn'
    rw [abs_of_nonneg (hx₀ ▸ hx (Nat.zero_le n))]
    exact (h n).trans (add_le_add_right
      (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hn')) 1)
  have he := centered_diff_mask (A := A+1) (b := 6) (D := D) (P := P)
    (F := F) (G := G) (B := B) (l₁ := l₁) (u₁ := u₁) (l₂ := l₂) (u₂ := u₂)
    (by omega : 1 ≤ H) (primeRoughProduct_ne H) hV hR hcm hB
    (hbase F hF hF0 hF') (hbase G hG hG0 hG') (maskDepth_pays H J)
  have hshift : |∑ q ∈ R, lam q*(old q-new q)| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    refine he.trans ?_
    have hpow : Real.log H^A ≤ L H^A := pow_le_pow_left₀ hlog₀.le (by unfold L; linarith) _
    rw [pow_succ]
    apply (div_le_div_iff₀ (by unfold L; positivity) (by positivity)).mpr
    have hl9 : (9:ℝ) ≤ (1/2)*L H := by unfold L; linarith
    have hP0 := mul_le_mul hpow hl9 (by norm_num : (0:ℝ) ≤ 9)
      (pow_nonneg (zero_le_one.trans (SingleSmoothHighModulus.Task3Boundary.one_le_L H (by omega))) _)
    exact (by convert mul_le_mul_of_nonneg_left hP0 (Nat.cast_nonneg (α:=ℝ) H) using 1 <;> ring)
  let S := Ioc 0 H
  let row (q m : ℕ) : ℝ := ∑ v ∈ Ico l₁ u₁, ∑ w' ∈ Ico l₂ u₂,
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D v:ℝ) *
        (SingleSmoothHighModulus.Task3.Bonferroni.trunc P D w':ℝ) *
        (F v*G w'*hbKernel a q (m*v*w'))
  have hnew (q : ℕ) : new q = ∑ m ∈ S, B m * row q m := by
    dsimp only [new,row]
    have hf (n : ℕ) (hn : signedInterval D P l₁ u₁ F n ≠ 0) : n ∈ Ico l₁ u₁ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hg (n : ℕ) (hn : signedInterval D P l₂ u₂ G n ≠ 0) : n ∈ Ico l₂ u₂ := by
      by_contra h; exact hn (by simp only [signedInterval,coe_mk,ite_eq_right h])
    have hp (m v w' : ℕ) (hm : B m ≠ 0) (hv : signedInterval D P l₁ u₁ F v ≠ 0)
        (hw : signedInterval D P l₂ u₂ G w' ≠ 0) : m*v*w' ∈ V :=
      hP m v w' hm (hf _ hv) (hg _ hw) (fun h => hv (by simp [signedInterval,h]))
        (fun h => hw (by simp [signedInterval,h]))
    rw [centered_triple hBS hf hg hp]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w' hw => ?_
    simp only [signedInterval,coe_mk,ite_eq_left hv,ite_eq_left hw]
    ring
  have hnorm (X : Arith) (h : ∀ n, X n ≤ 1+Real.log n) (y : ℕ) (hy : y ≤ H+1) :
      X y ≤ 2*L H := by
    by_cases hy₀ : y=0
    · subst y
      simp only [ArithmeticFunction.map_zero]
      unfold L
      positivity
    have h1 := Real.log_le_log (show 0 < (y:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hy₀)
      (show (y:ℝ) ≤ 2*H by exact_mod_cast (hy.trans (by omega : H+1 ≤ 2*H)))
    rw [Real.log_mul (by norm_num) hH₀.ne'] at h1
    unfold L
    linarith [h y,Real.log_two_lt_d9]
  have hWpos : 0 ≤ F u₁ ∧ 0 ≤ G u₂ := ⟨hF0 ▸ hF (Nat.zero_le _),hG0 ▸ hG (Nat.zero_le _)⟩
  have hL0 : 0 ≤ L H := by unfold L; linarith
  have hNew : |∑ q ∈ R, lam q*new q| ≤ (1/2:ℝ)*(H:ℝ)/Real.log H^A := by
    have hs : (∑ q ∈ R, lam q * new q) = ∑ m ∈ S, ∑ q ∈ R, lam q * (B m * row q m) := by
      simp_rw [hnew,mul_sum]
      rw [sum_comm]
    rw [hs]
    have hU (m : ℕ) (_ : m ∈ S) :
        |∑ q ∈ R, lam q * (B m * row q m)| ≤
          |B m| * (16*K*Q^(3/2+δ)*((H:ℝ)^δ)^2*L H^2) := by
      have he : (∑ q ∈ R, lam q * (B m * row q m)) = B m * ∑ q ∈ R, lam q * row q m := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,abs_mul]
      refine mul_le_mul_of_nonneg_left ((hweil hQ hcm P w D m l₁ u₁ l₂ u₂
        (lt_of_lt_of_le Nat.zero_lt_one hmask.1) (primeRoughProduct_factors H) F G hF hG hF0 hG0).trans ?_)
        (abs_nonneg _)
      have hco : ((D+1:ℝ)*(w:ℝ)^D)^2 ≤ ((H:ℝ)^δ)^2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        simpa [D,w] using hmask.2
      calc
        _ ≤ K*Q^(3/2+δ)*((H:ℝ)^δ)^2*(4*(2*L H)*(2*L H)) := by
          dsimp [δ] at hco ⊢
          gcongr <;> first | exact hnorm F hF' u₁ hU₁ | exact hnorm G hG' u₂ hU₂ | exact hWpos.2 | exact mul_nonneg (mul_nonneg (by norm_num) hWpos.1) hWpos.2
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hU).trans ?_)
    rw [← sum_mul]
    have hp : (∑ t ∈ S, |B t|) ≤ (H:ℝ)^(6/100:ℝ)*L H^6 :=
      hmass.trans (calc
        C*(H:ℝ)^(6/100:ℝ)*L H^6 ≤ 1*(H:ℝ)^(6/100:ℝ)*L H^6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hH₀.le _))
            (pow_nonneg hL0 _)
        _ = _ := by rw [one_mul])
    have hqpow : Q^(3/2+δ) ≤ (H:ℝ)^((5/8)*(3/2+δ)) := by
      rw [Real.rpow_mul hH₀.le]
      exact Real.rpow_le_rpow hQ.le hQ' (by dsimp [δ]; positivity)
    have hpoly : L H^8 ≤ 2^8*Real.log H^8 := by
      have h : L H ≤ 2*Real.log H := by unfold L; linarith
      exact (pow_le_pow_left₀ (by unfold L; positivity) h 8).trans_eq (by rw [mul_pow])
    calc
      _ ≤ (H:ℝ)^(6/100:ℝ)*L H^6 * (16*K*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2*L H^2) := by
        gcongr
      _ = (16*K)*L H^8*(H:ℝ)^θ := by
        have hh : (H:ℝ)^θ = (H:ℝ)^(6/100:ℝ)*(H:ℝ)^((5/8)*(3/2+δ))*((H:ℝ)^δ)^2 := by
          rw [← Real.rpow_mul_natCast hH₀.le, ← Real.rpow_add hH₀, ← Real.rpow_add hH₀]
          congr 1
          dsimp [θ]
          ring
        rw [hh,show (8:ℕ)=6+2 by decide,pow_add]
        ring
      _ ≤ (2^12*K)*Real.log H^8*(H:ℝ)^θ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 16*K by positivity))
          (Real.rpow_nonneg hH₀.le θ)
        exact hh.trans_eq (by ring)
      _ ≤ _ := by
        apply (le_div_iff₀ (pow_pos hlog₀ _)).mpr
        change (2:ℝ)^13*K*Real.log H^(A+8) ≤ (H:ℝ)^(1-θ) at hcost
        have he := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hH₀.le θ)
        rw [← Real.rpow_add hH₀,sub_add_cancel,Real.rpow_one,pow_add] at he
        have hhalf := mul_le_mul_of_nonneg_left he (show 0 ≤ (1/2:ℝ) by norm_num)
        convert hhalf using 1; ring
  have hs : (∑ q ∈ R, lam q*old q) =
      (∑ q ∈ R, lam q*(old q-new q)) + (∑ q ∈ R, lam q*new q) := by
    simp only [mul_sub,sum_sub_distrib,sub_add_cancel]
  change |∑ q ∈ R, lam q*old q| ≤ _
  rw [hs]
  exact (abs_add_le _ _).trans ((add_le_add hshift hNew).trans_eq (by ring))

end

end Pascal.Prime

end SourcePrimeLongBudget

end PsLibPPrime077Scope
