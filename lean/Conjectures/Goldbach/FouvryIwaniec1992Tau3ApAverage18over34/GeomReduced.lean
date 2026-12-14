import Mathlib

/-!
## Character sums over the reduced residues

The following lemmas are adapted from lifesize1's RamanujanSumBasics
(eaea817e25a7f1f25c8b3ebbbe8653c4dcba0b74) and RamanujanSumBounds
(d560cb8cff92c5dc4e47fd6d4ffb4e93e1d02628) in goldbach-proofs.
We include the divisor expansion and prime power estimate locally,
restricted to the lemmas used in the cross term at the second cusp.
-/

namespace Dwork.Tau.Mean.Geom.ReducedChar

/-- The additive character `x ↦ exp (2 π i x)` on the reals. -/
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The Ramanujan-type sum of `a ↦ E (a k / q)` over the reduced residue classes modulo `q`. -/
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

lemma E_add_nat (x : ℝ) (m : ℕ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_nat, mul_one]

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have h : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

/-- The character `E (k / n)` is `1` exactly when `n` divides `k`. -/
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

/-- The geometric sum of the character over a full residue system. -/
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
  · rw [ite_eq_left hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [ite_eq_right hdiv]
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

/-- The Moebius function sums to `1` over the divisors of `1` and to `0` otherwise. -/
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
      dsimp only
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

/-- Inclusion-exclusion step: the Moebius sum over the divisors of `q` that divide `a`. -/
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
  · rw [ite_eq_left hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [ite_eq_left hcop] at h3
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
  · rw [ite_eq_right hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [ite_eq_right hcop] at h3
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

/-- Divisor expansion of the Ramanujan-type sum. -/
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

end Dwork.Tau.Mean.Geom.ReducedChar

open Dwork.Tau.Mean.Geom.ReducedChar

namespace Dwork.Tau.Mean.Geom.ReducedBound

/-- For a divisor `d` of `q`, dividing `q` twice by `d` recovers `d`. -/
lemma div_div_cancel {q d : ℕ} (hd : d ∣ q) (hq : q ≠ 0) :
    Nat.div q (Nat.div q d) = d := by
  have hpos : 0 < Nat.div q d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hd)
      (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq))
  have hmul : d * Nat.div q d = q := Nat.mul_div_cancel' hd
  calc Nat.div q (Nat.div q d) = Nat.div (d * Nat.div q d) (Nat.div q d) := by rw [hmul]
    _ = Nat.div (Nat.div q d * d) (Nat.div q d) := by rw [Nat.mul_comm]
    _ = d := Nat.mul_div_cancel_left d hpos

/-- Multiplicativity of the Ramanujan-type sum in the modulus. -/
lemma cR_mul_of_coprime {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    cR (a * b) k = cR a k * cR b k := by
  have hab2 : 2 ≤ a * b := by nlinarith
  rw [cR_eq_sum_divisors (a * b) k hab2, cR_eq_sum_divisors a k ha, cR_eq_sum_divisors b k hb,
    Finset.sum_mul_sum]
  have hsplit : ∀ G : ℕ → ℂ, ∑ d ∈ (a * b).divisors, G d =
      ∑ p ∈ a.divisors ×ˢ b.divisors, G (p.1 * p.2) := by
    intro G
    have h1 : ∑ d ∈ (a * b).divisors, G d =
        ∑ p ∈ (a.divisors ×ˢ b.divisors).attach, G (p.val.1 * p.val.2) := by
      rw [Nat.Coprime.divisors_mul hab]
      exact Finset.sum_map _ _ _
    exact h1.trans (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => G (p.1 * p.2)))
  rw [hsplit, Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro x hx
  refine Finset.sum_congr rfl ?_
  intro y hy
  have hx' : x ∣ a ∧ a ≠ 0 := Nat.mem_divisors.mp hx
  have hy' : y ∣ b ∧ b ≠ 0 := Nat.mem_divisors.mp hy
  have hxycop : Nat.Coprime x y := hab.coprime_dvd_left hx'.1 |>.coprime_dvd_right hy'.1
  have hμZ : (ArithmeticFunction.moebius (x * y) : ℤ) =
      (ArithmeticFunction.moebius x : ℤ) * (ArithmeticFunction.moebius y : ℤ) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hxycop.gcd_eq_one
  have hdiv : Nat.div (a * b) (x * y) = Nat.div a x * Nat.div b y := by
    have hxa : x * Nat.div a x = a := Nat.mul_div_cancel' hx'.1
    have hyb : y * Nat.div b y = b := Nat.mul_div_cancel' hy'.1
    have hmul : a * b = (x * y) * (Nat.div a x * Nat.div b y) := by
      calc a * b = (x * Nat.div a x) * (y * Nat.div b y) :=
            (congrArg₂ (fun u v => u * v) hxa hyb).symm
        _ = (x * y) * (Nat.div a x * Nat.div b y) := by ring
    rw [hmul]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_dvd_of_pos hx'.1 (by omega))
      (Nat.pos_of_dvd_of_pos hy'.1 (by omega)))
  have hdvd : Nat.div a x * Nat.div b y ∣ k ↔ Nat.div a x ∣ k ∧ Nat.div b y ∣ k := by
    have hcop : Nat.Coprime (Nat.div a x) (Nat.div b y) :=
      hab.coprime_dvd_left (Nat.div_dvd_of_dvd hx'.1) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd hy'.1)
    constructor
    · intro h
      exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  rw [hμZ, Int.cast_mul, hdiv]
  by_cases h1 : Nat.div a x ∣ k
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_left (hdvd.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      push_cast
      ring
    · rw [ite_eq_right (fun h => h2 (hdvd.mp h).2), ite_eq_left h1, ite_eq_right h2]
      ring
  · by_cases h2 : Nat.div b y ∣ k
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_left h2]
      ring
    · rw [ite_eq_right (fun h => h1 (hdvd.mp h).1), ite_eq_right h1, ite_eq_right h2]
      ring

/-- Explicit value of the Ramanujan-type sum on a prime power. -/
lemma cR_prime_pow {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    cR (p ^ n) k =
      (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) -
        (if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) := by
  have hnpow : p ^ n = p ^ (n - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact (pow_succ p (n - 1)).symm
  have hq : 2 ≤ p ^ n := by
    rw [hnpow]
    calc 2 ≤ p := hp.two_le
      _ = 1 * p := (one_mul p).symm
      _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p (Nat.one_le_pow (n - 1) p hp.pos)
  rw [cR_eq_sum_divisors (p ^ n) k hq, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ x ∈ Finset.range (n + 1),
      ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) *
        (if Nat.div (p ^ n) (p ^ x) ∣ k then ((Nat.div (p ^ n) (p ^ x) : ℕ) : ℂ) else 0) =
      if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
      else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0)
      else 0 := by
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have h1 : Nat.div (p ^ n) 1 = p ^ n := Nat.div_one (p ^ n)
      rw [pow_zero, ArithmeticFunction.moebius_apply_one, h1, ite_eq_left rfl]
      simp
    · rcases eq_or_ne x 1 with rfl | hx1
      · have hdiv : Nat.div (p ^ n) p = p ^ (n - 1) := by
          calc Nat.div (p ^ n) p = Nat.div (p ^ (n - 1) * p) p := by rw [hnpow]
            _ = Nat.div (p * p ^ (n - 1)) p := by rw [Nat.mul_comm]
            _ = p ^ (n - 1) := Nat.mul_div_cancel_left (p ^ (n - 1)) hp.pos
        rw [pow_one, ArithmeticFunction.moebius_apply_prime hp, hdiv,
          ite_eq_right (by decide : ¬ ((1 : ℕ) = 0)), ite_eq_left rfl]
        push_cast
        ring
      · have hne : x ≠ 0 := by omega
        have hμ : ((ArithmeticFunction.moebius (p ^ x) : ℤ) : ℂ) = 0 := by
          rw [ArithmeticFunction.moebius_apply_prime_pow hp hne, ite_eq_right hx1]
          simp
        rw [hμ, zero_mul, ite_eq_right hne, ite_eq_right hx1]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x : ℕ,
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0)
        else if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) =
      (if x = 0 then (if p ^ n ∣ k then ((p ^ n : ℕ) : ℂ) else 0) else 0) +
        (if x = 1 then -(if p ^ (n - 1) ∣ k then ((p ^ (n - 1) : ℕ) : ℂ) else 0) else 0) := by
    intro x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> simp [h0, h1]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hm0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hm1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [ite_eq_left hm0, ite_eq_left hm1]
  ring

/-- The sharp bound on a prime power modulus. -/
lemma norm_cR_prime_pow_le {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ‖cR (p ^ n) k‖ ≤ (Nat.gcd (p ^ n) k : ℝ) := by
  rw [cR_prime_pow hp hn]
  by_cases hdiv : p ^ n ∣ k
  · have hprev : p ^ (n - 1) ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hdiv
    rw [ite_eq_left hdiv, ite_eq_left hprev]
    have hle : p ^ (n - 1) ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
    rw [← Nat.cast_sub hle, Complex.norm_natCast, Nat.gcd_eq_left hdiv]
    exact_mod_cast Nat.sub_le _ _
  · by_cases hprev : p ^ (n - 1) ∣ k
    · rw [ite_eq_right hdiv, ite_eq_left hprev, zero_sub, norm_neg, Complex.norm_natCast]
      have hg : Nat.gcd (p ^ n) k ∣ p ^ n := Nat.gcd_dvd_left _ _
      obtain ⟨j, hj, hgj⟩ := (Nat.dvd_prime_pow hp).mp hg
      have hle : n - 1 ≤ j := by
        have hd : p ^ (n - 1) ∣ p ^ j := by
          rw [← hgj]
          exact Nat.dvd_gcd (pow_dvd_pow p (by omega)) hprev
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
      have hjn : j ≠ n := by
        intro hjn
        apply hdiv
        have h1 : Nat.gcd (p ^ n) k ∣ k := Nat.gcd_dvd_right _ _
        rw [hgj, hjn] at h1
        exact h1
      have hj1 : j = n - 1 := by omega
      rw [hgj, hj1]
    · rw [ite_eq_right hdiv, ite_eq_right hprev, sub_self]
      simp

/-- The sharp bound by the greatest common divisor. -/
lemma norm_cR_le_gcd (q k : ℕ) (hq : 2 ≤ q) : ‖cR q k‖ ≤ (Nat.gcd q k : ℝ) := by
  revert hq
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    exact norm_cR_prime_pow_le hp hn
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    rw [cR_mul_of_coprime ha2 hb2 hab, norm_mul]
    have h1 := iha ha2
    have h2 := ihb hb2
    have hga : Nat.gcd a k ∣ a := Nat.gcd_dvd_left _ _
    have hgb : Nat.gcd b k ∣ b := Nat.gcd_dvd_left _ _
    have hgk1 : Nat.gcd a k ∣ k := Nat.gcd_dvd_right _ _
    have hgk2 : Nat.gcd b k ∣ k := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime (Nat.gcd a k) (Nat.gcd b k) :=
      hab.coprime_dvd_left hga |>.coprime_dvd_right hgb
    have hprod : Nat.gcd a k * Nat.gcd b k ∣ Nat.gcd (a * b) k :=
      Nat.dvd_gcd (Nat.mul_dvd_mul hga hgb)
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hgk1 hgk2)
    have hpos : 0 < Nat.gcd (a * b) k :=
      Nat.gcd_pos_of_pos_left k (Nat.mul_pos (by omega) (by omega))
    calc ‖cR a k‖ * ‖cR b k‖ ≤ (Nat.gcd a k : ℝ) * (Nat.gcd b k : ℝ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((Nat.gcd a k * Nat.gcd b k : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.gcd (a * b) k : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos hprod

end Dwork.Tau.Mean.Geom.ReducedBound
