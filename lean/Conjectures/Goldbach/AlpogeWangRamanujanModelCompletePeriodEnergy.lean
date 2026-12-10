import Mathlib

open Finset ComplexConjugate

namespace WangDivisorPhase

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E.

noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, cR.

noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E_eq.

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E_add.

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E_zero.

lemma E_zero : E 0 = 1 := by
  simp [E]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E_nat.

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, E_div_eq_one_iff.

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, filter_coprime_Icc_eq_range.

lemma filter_coprime_Icc_eq_range (q : ℕ) (hq : 2 ≤ q) :
    (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hcop⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.coprime_zero_left] at hcop
      omega
    have haq : a ≠ q := by
      intro h1
      rw [h1] at hcop
      have h3 : Nat.gcd q q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [Nat.gcd_self] at h3
      omega
    omega
  · rintro ⟨ha, hcop⟩
    exact ⟨⟨Nat.zero_le a, by omega⟩, hcop⟩

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, sum_E_range_mul.

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [if_pos hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [if_neg hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, sum_moebius_divisors.

lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      simp only [Prod.fst, Prod.snd]
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, sum_moebius_indicator.

lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, sum_indicator_mul.

lemma sum_indicator_mul (q k : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
      = ∑ d ∈ q.divisors, if d ∣ a then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
  by_cases hcop : Nat.Coprime a q
  · rw [if_pos hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_pos hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      exact h2
    calc E ((a : ℝ) * (k : ℝ) / (q : ℝ))
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, one_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring
  · rw [if_neg hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_neg hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      exact h2
    calc (0 : ℂ)
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, zero_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBasics.lean, cR_eq_sum_divisors.

lemma cR_eq_sum_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) := by
  have hq1 : 1 ≤ q := by omega
  have hS : (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := filter_coprime_Icc_eq_range q hq
  unfold cR
  rw [hS, Finset.sum_filter]
  have h1 : ∀ a ∈ Finset.range q,
      (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
    intro a _
    exact sum_indicator_mul q k hq1 a
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
  have hn : 1 ≤ Nat.div q d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range (Nat.div q d),
        E ((j : ℝ) * (k : ℝ) / ((Nat.div q d : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => Nat.div a d) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * Nat.div a d = a := Nat.mul_div_cancel' ha.2
      have e2 : d * Nat.div q d = q := Nat.mul_div_cancel' hdq
      have hlt : d * Nat.div a d < d * Nat.div q d := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range (Nat.div q d) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * Nat.div a d = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : ((Nat.div q d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Nat.div q d ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * ((Nat.div q d : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * ((Nat.div a d : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner, sum_E_range_mul (Nat.div q d) k hn]

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBounds.lean, div_div_cancel.

lemma div_div_cancel {q d : ℕ} (hd : d ∣ q) (hq : q ≠ 0) :
    Nat.div q (Nat.div q d) = d := by
  have hpos : 0 < Nat.div q d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
      (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq))
  have hmul : d * Nat.div q d = q := Nat.mul_div_cancel' hd
  calc Nat.div q (Nat.div q d) = Nat.div (d * Nat.div q d) (Nat.div q d) := by rw [hmul]
    _ = Nat.div (Nat.div q d * d) (Nat.div q d) := by rw [Nat.mul_comm]
    _ = d := Nat.mul_div_cancel_left d hpos

-- Source: goldbach community repository, 6d003e867af9b40493c41a2684201f7b3c2570f2, lean/Conjectures/Goldbach/RamanujanSumBounds.lean, cR_eq_sum_gcd_divisors.

lemma cR_eq_sum_gcd_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ m ∈ (Nat.gcd q k).divisors,
      ((m : ℤ) : ℂ) * ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  rw [cR_eq_sum_divisors q k hq]
  have hmain : ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) =
      ∑ m ∈ q.divisors, ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) *
      (if m ∣ k then ((m : ℕ) : ℂ) else 0) := by
    refine Finset.sum_nbij (fun d => Nat.div q d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hq0⟩
    · intro d1 hd1 d2 hd2 h
      have h1 : d1 ∣ q := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd1)).1
      have h2 : d2 ∣ q := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd2)).1
      have h' : Nat.div q d1 = Nat.div q d2 := h
      have e1 := div_div_cancel h1 hq0
      have e2 := div_div_cancel h2 hq0
      rw [h'] at e1
      exact e1.symm.trans e2
    · intro m hm
      have hm' : m ∣ q ∧ q ≠ 0 := Nat.mem_divisors.mp (Finset.mem_coe.mp hm)
      refine ⟨Nat.div q m, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm'.1, hq0⟩)
      · exact div_div_cancel hm'.1 hq0
    · intro d hd
      have hd' : d ∣ q := (Nat.mem_divisors.mp hd).1
      rw [div_div_cancel hd' hq0]
  rw [hmain]
  have hfilter : ∑ m ∈ q.divisors, ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) *
      (if m ∣ k then ((m : ℕ) : ℂ) else 0) =
      ∑ m ∈ q.divisors.filter (fun m => m ∣ k),
        ((ArithmeticFunction.moebius (Nat.div q m) : ℤ) : ℂ) * ((m : ℕ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m _
    split_ifs <;> ring
  rw [hfilter]
  have hset : q.divisors.filter (fun m => m ∣ k) = (Nat.gcd q k).divisors := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hgpos : 0 < Nat.gcd q k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q k) hqpos
    constructor
    · rintro ⟨⟨hdq, -⟩, hdk⟩
      exact ⟨Nat.dvd_gcd hdq hdk, hgpos.ne'⟩
    · rintro ⟨hdg, -⟩
      have h := Nat.dvd_gcd_iff.mp hdg
      exact ⟨⟨h.1, hq0⟩, h.2⟩
  rw [hset]
  refine Finset.sum_congr rfl ?_
  intro m _
  push_cast
  ring

lemma natPhase (q k : ℕ) (hq : 0 < q) :
    (∑ d ∈ (q.gcd k).divisors, (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)) =
      ∑ b ∈ (range q).filter (Nat.Coprime · q), E ((b:ℝ)*(k:ℝ)/(q:ℝ)) := by
  by_cases he : q=1
  · subst q; simp [E]
  · have ht : 2 ≤ q := by omega
    have h := (cR_eq_sum_gcd_divisors q k ht).symm
    rw [cR,filter_coprime_Icc_eq_range q ht] at h
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rfl

lemma conj_E (x : ℝ) : conj (E x) = E (-x) := by
  rw [E_eq,E_eq,← Complex.exp_conj]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring
end WangDivisorPhase
open WangDivisorPhase

private theorem fullCharacter (q : ℕ) (hq : 0<q) (k : ℤ) :
    ∑ b ∈ range q, E ((b:ℝ)*(k:ℝ)/(q:ℝ)) = if (q:ℤ) ∣ k then (q:ℂ) else 0 := by
  have h := sum_E_range_mul q k.natAbs hq
  have hd : (if (q:ℤ) ∣ k then (q:ℂ) else 0) = (if q ∣ k.natAbs then (q:ℂ) else 0) := if_congr Int.natCast_dvd rfl rfl
  rw [hd]
  rcases Int.natAbs_eq k with hpos|hneg
  · have h' : (k:ℝ) = (k.natAbs:ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℝ)) hpos
    rw [h']; exact h
  · have h' : (k:ℝ) = -(k.natAbs:ℝ) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun a : ℤ => (a:ℝ)) hneg
    rw [h']
    have he := congrArg (starRingEnd ℂ) h
    simp only [map_sum,conj_E] at he
    rw [apply_ite (starRingEnd ℂ),map_natCast,map_zero] at he
    apply Eq.trans _ he
    apply sum_congr rfl
    intro b _
    congr 1
    ring

namespace WangPeriod
private lemma waveOrth {Q : ℕ} (hq : 0<Q) {u v : ℕ} (hu : u<Q) (hv : v<Q) :
  ∑ n ∈ Icc 1 Q, E ((n:ℝ)*u/Q)*star (E ((n:ℝ)*v/Q)) = if u=v then (Q:ℂ) else 0 := by
  classical
  let z := (u:ℤ)-(v:ℤ)
  have hdiv : ((Q:ℤ) ∣ z) ↔ u=v := by
    change (Q:ℤ) ∣ (u:ℤ)-v ↔ _
    rw [← Int.modEq_iff_dvd]
    change (v:ℤ) % Q = (u:ℤ) % Q ↔ _
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hu)]
    omega
  have hterm (n : ℕ) : E ((n:ℝ)*u/Q)*star (E ((n:ℝ)*v/Q)) = E ((n:ℝ)*(z:ℝ)/Q) := by
    change E _ * conj (E _) = _
    rw [conj_E, ← E_add]
    dsimp [z]; push_cast; congr 1; ring
  simp_rw [hterm]
  have hi : Icc 1 Q = (range (Q+1)).erase 0 := by ext n; simp; omega
  have e0 : E 0 = 1 := by simp [E]
  have eq1 : E ((Q:ℝ)*(z:ℝ)/Q) = 1 := by
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne' : (Q:ℝ) ≠ 0)]
    rw [E_eq]
    rw [show (2 * (Real.pi:ℂ) * Complex.I * ((z:ℝ):ℂ)) = (z:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  have he := sum_erase_add (range (Q+1)) (fun n : ℕ => E ((n:ℝ)*(z:ℝ)/Q))
        (show 0 ∈ range (Q+1) by simp)
  rw [sum_range_succ,eq1,fullCharacter Q hq z] at he
  simpa [hi,e0,hdiv,sub_eq_iff_eq_add] using he

private lemma parseval {ι : Type*} [DecidableEq ι] (S : Finset ι) (Q : ℕ) (hQ : 0<Q)
    (F : ι → ℕ) (A : ι → ℂ) (hlt : ∀ i ∈ S, F i < Q) (hinj : Set.InjOn F S) :
    ∑ n ∈ Icc 1 Q, ‖∑ i ∈ S, A i * E ((n:ℝ)*(F i:ℝ)/Q)‖^2 =
    ∑ i ∈ S, (Q:ℝ)*‖A i‖^2 := by
  classical
  let f := fun n i => A i * E ((n:ℝ)*(F i:ℝ)/Q)
  have hdiag (a : ℂ) : (a*star a).re = ‖a‖^2 := by
    change (a*conj a).re = _
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  have hpair (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
    ∑ n ∈ Icc 1 Q, f n i*star (f n j) =
       if i=j then (Q:ℂ)*(A i*star (A i)) else 0 := by
    have hh n : f n i * star (f n j) = (A i*star (A j)) *
        (E ((n:ℝ)*(F i:ℝ)/Q)*star (E ((n:ℝ)*(F j:ℝ)/Q))) := by simp [f,star_mul]; ring
    simp_rw [hh]
    rw [← mul_sum, waveOrth hQ _ _]
    · by_cases he : i=j
      · subst j; simp [mul_comm]
      · simp [he,show F i ≠ F j from fun e => he (hinj hi hj e)]
    · exact hlt i hi
    · exact hlt j hj
  have hs : (∑ n ∈ Icc 1 Q, (∑ i ∈ S, f n i)*star (∑ i ∈ S, f n i)) =
      ∑ i ∈ S, (Q:ℂ)*(A i*star (A i)) := by
    simp_rw [star_sum, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    simpa [hi] using sum_congr (s₁ := S) rfl (hpair i hi)
  have hh := congrArg Complex.re hs
  simpa only [Complex.re_sum,hdiag,← Complex.ofReal_natCast,Complex.re_ofReal_mul] using hh

end WangPeriod

theorem Conjectures.Goldbach.AlpogeWangRamanujanModelCompletePeriodEnergy : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (R Q : ℕ), 0 < Q → (∀ r ∈ Finset.Icc 1 R, r ∣ Q) →
      (∑ n ∈ Finset.Icc 1 Q, ‖g R n‖^2) =
        (Q : ℝ) * ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℝ)^2/(r.totient : ℝ)) := by
  classical
  intro e c g u R Q hQ hdiv
  let D := Icc 1 R
  let U := fun r => (range r).filter (Nat.Coprime · r)
  let S : Finset (Σ _ : ℕ, ℕ) := D.sigma U
  let F := fun i : (Σ _ : ℕ, ℕ) => i.2*(Q/i.1)
  let a := fun r : ℕ => (ArithmeticFunction.moebius r:ℂ)/(r.totient:ℂ)
  have fact {r} (hr : r ∈ D) : Q/r*r=Q := Nat.div_mul_cancel (hdiv r hr)
  have pos {r} (hr : r ∈ D) : 0<Q/r :=
    Nat.div_pos (Nat.le_of_dvd hQ (hdiv r hr)) (mem_Icc.mp hr).1
  have hlt i (hi : i ∈ S) : F i < Q := by
    obtain ⟨hr,hb⟩ := mem_sigma.mp hi
    have h := Nat.mul_lt_mul_of_pos_right (mem_range.mp (mem_filter.mp hb).1) (pos hr)
    simpa [F,Nat.mul_comm i.1 (Q/i.1),fact hr] using h
  have hinj : Set.InjOn F S := by
    rintro ⟨r,b⟩ hi ⟨s,d⟩ hj h
    obtain ⟨hr,hb⟩ := mem_sigma.mp hi
    obtain ⟨hs,hd⟩ := mem_sigma.mp hj
    have hbr := (mem_filter.mp hb).2
    have hds := (mem_filter.mp hd).2
    change b*(Q/r) = d*(Q/s) at h
    have hcross : b*s=d*r := by
      apply Nat.eq_of_mul_eq_mul_right hQ
      calc b*s*Q = (b*(Q/r))*r*s := by calc
             _ = b*s*((Q/r)*r) := by rw [fact hr]
             _ = _ := by ring
           _ = (d*(Q/s))*r*s := by rw [h]
           _ = d*r*Q := by calc
             _ = d*r*((Q/s)*s) := by ring
             _ = _ := by rw [fact hs]
    have hrs : r=s := Nat.dvd_antisymm
      (hbr.symm.dvd_mul_left.mp (hcross ▸ dvd_mul_left r d))
      (hds.symm.dvd_mul_left.mp (hcross.symm ▸ dvd_mul_left s b))
    subst s
    have hbd := Nat.eq_of_mul_eq_mul_right (pos hr) h
    subst d; rfl
  have hg (n : ℕ) : g R n = ∑ i ∈ S, a i.1 * E ((n:ℝ)*(F i:ℝ)/Q) := by
    change (∑ r ∈ D, _ ) = _
    rw [sum_sigma]
    apply sum_congr rfl
    intro r hr
    have hc : c r (n:ℤ) = ∑ b ∈ U r, E ((b:ℝ)*n/r) := by
      simpa only [c,Int.natAbs_natCast] using natPhase r n (mem_Icc.mp hr).1
    rw [hc]
    rw [show (ArithmeticFunction.moebius r:ℂ)*(∑ b ∈ U r, E ((b:ℝ)*n/r))/(r.totient:ℂ) =
          a r*(∑ b ∈ U r, E ((b:ℝ)*n/r)) by dsimp [a]; ring, mul_sum]
    apply sum_congr rfl
    intro b _
    congr 2
    dsimp [F]
    push_cast
    have he : ((Q/r:ℕ):ℝ)*r=Q := by exact_mod_cast fact hr
    have hrp : (0:ℝ)<r := by exact_mod_cast (mem_Icc.mp hr).1
    have hqp : (0:ℝ)<Q := by exact_mod_cast hQ
    field_simp
    linear_combination -b*n*he
  simp_rw [hg]
  rw [WangPeriod.parseval S Q hQ F (fun i => a i.1) hlt hinj, sum_sigma, mul_sum]
  apply sum_congr rfl
  intro r hr
  have hc : (U r).card=r.totient := by simp [U,Nat.totient_eq_card_coprime,Nat.coprime_comm]
  have hrp : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hr).1
  simp [sum_const,hc,a,norm_div,Complex.norm_intCast,Complex.norm_natCast,sq_abs]
  field_simp
  <;> ring
  <;> simp [sq_abs]
