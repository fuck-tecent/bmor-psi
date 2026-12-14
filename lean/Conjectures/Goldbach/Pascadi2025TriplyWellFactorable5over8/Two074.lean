import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SieveGh008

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
    simp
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
  split_ifs <;> try simp only [Complex.ofReal_inv, Complex.ofReal_one,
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
    simp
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
        change _ = K * _
        ring
      _ = K * ∑ h ∈ (range q).erase 0, ‖geom q L₁ h‖ * Real.sqrt (Nat.gcd h q) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom' hK
  rw [rect_fourier q r₁ L₁ r₂ L₂ b hb, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left htriangle (by positivity)).trans_eq ?_
  unfold K V T
  field_simp
  <;> ring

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
