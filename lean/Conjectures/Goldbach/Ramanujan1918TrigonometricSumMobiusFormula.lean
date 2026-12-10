import Mathlib

/- The exponential character and finite divisor expansion below are adapted from
   CGandGameEngineLearner/goldbach-proofs, lean/Conjectures/Goldbach/RamanujanSumBasics.lean
   at ca836ea2, namespace RamanujanSumBasics_aux (Apache-2.0).
   The final theorem uses the interval starting at 1, includes modulus 1,
   and reindexes the result over divisors of the gcd. -/
namespace RamanujanDivisorExpansion
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)


noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn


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



end RamanujanDivisorExpansion
open Finset RamanujanDivisorExpansion
theorem Conjectures.Goldbach.Ramanujan1918TrigonometricSumMobiusFormula : (letI := Classical.propDecidable;
∀ q : ℕ, 1 ≤ q → ∀ n : ℕ,
  Finset.sum ((Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q)) (fun a : ℕ =>
    Complex.exp (2 * Real.pi * Complex.I * (((a * n : ℕ) : ℝ) / (q : ℝ)))) =
    ((Finset.sum (Nat.divisors (Nat.gcd n q)) (fun d : ℕ =>
      (d : ℤ) * (ArithmeticFunction.moebius (q / d) : ℤ)) : ℤ) : ℂ)) := by
  classical
  intro q hq n
  have he (a : ℕ) : Complex.exp (2*Real.pi*Complex.I*(((a*n:ℕ):ℝ)/(q:ℝ))) =
      E ((a:ℝ)*n/q) := by
    rw [E_eq]
    congr 1
    push_cast
    ring
  simp_rw [he]
  by_cases h1 : q=1
  · subst q
    simp [E_nat]
  have hq2 : 2 ≤ q := by omega
  have hc : (∑ a ∈ (Icc 1 q).filter (fun a : ℕ => a.Coprime q), E ((a:ℝ)*n/q)) = cR q n := by
    apply sum_congr _ (fun _ _=>rfl)
    ext a
    simp only [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨_,h⟩,ha⟩;exact ⟨⟨by omega,h⟩,ha⟩
    · rintro ⟨⟨_,h⟩,ha⟩
      have hn : a ≠ 0 := by rintro rfl;apply h1;simpa only [Nat.coprime_zero_left] using ha
      exact ⟨⟨by omega,h⟩,ha⟩
  let F := fun e : ℕ => (e:ℂ) * ((ArithmeticFunction.moebius (q/e):ℤ):ℂ)
  have hd : (q.divisors.filter (fun e=> e ∣ n)) = (n.gcd q).divisors := by
    ext e
    simp only [mem_filter,Nat.mem_divisors]
    have hq0 : q ≠ 0 := by omega
    have hg0 : n.gcd q ≠ 0 := Nat.gcd_ne_zero_right hq0
    simp only [hq0,hg0,ne_eq,not_false_eq_true,and_true]
    exact ⟨fun h=>Nat.dvd_gcd h.2 h.1, fun h=>⟨dvd_trans h (Nat.gcd_dvd_right ..), dvd_trans h (Nat.gcd_dvd_left ..)⟩⟩
  calc
    _ = cR q n := by
      apply Eq.trans _ hc
      apply sum_congr _ (fun _ _=>rfl)
      ext a
      simp
    _ = _ := cR_eq_sum_divisors q n hq2
    _ = ∑ d ∈ q.divisors, (fun e => if e ∣ n then F e else 0) (q/d) := by
      apply sum_congr rfl
      intro d hd
      dsimp only
      by_cases hh : q/d ∣ n
      · simp [F,hh,(show Nat.div q d ∣ n from hh),Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega : q ≠ 0),mul_comm] <;> exact Or.inl rfl
      · simp [hh,(show ¬ Nat.div q d ∣ n from hh)]
    _ = ∑ d ∈ q.divisors, if d ∣ n then F d else 0 := Nat.sum_div_divisors q (fun e : ℕ => if e ∣ n then F e else 0)
    _ = ∑ d ∈ (n.gcd q).divisors, F d := by rw [←hd,sum_filter]
    _ = _ := by simp [F]