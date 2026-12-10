import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDyadicTailBudget
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Mathlib
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Square-root Laplace mean square with a power saving. The major-model proof is from the coordinating Goldbach worktree of Konsviel-von-Einzbern, commit 9db94d4687a1be9079675514d94037675b8543b5. Its original source acknowledgements are retained below. The error and energy comparison use GoldbachDensityCircle.finite_coefficient_error and GoldbachDensity.major_model_energy (GrhGoldbachExceptionDensity, bda6b09d2). The analytic estimates are the community LaplaceSqrtMajorApprox (32549dda), LaplaceSqrtMinorArc (47217c28) and LaplaceSqrtTargetCoefficient. The stated Dirichlet GRH is used as a hypothesis. -/

section

/- Uses the Goldbach community proofs of the Laplace window, the Gamma profile and the dyadic Ramanujan tail from revision 6affe2d9. The finite-window error below is estimated uniformly by summing the normalized reduced-residue coefficients. -/
/- The proofs of the reduced-residue identity and its norm bound below are adapted from RamanujanSumBasics.lean in the Goldbach proof repository, revision 6affe2d9. All the arithmetic steps are included here for kernel verification. -/
namespace LaplacePowerModelAux.Residue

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

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have h : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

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

lemma filter_coprime_Icc_zero :
    (Finset.Icc 0 0).filter (fun a => Nat.Coprime a 0) = ∅ := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, ha⟩, hcop⟩
  have ha0 : a = 0 := by omega
  subst ha0
  exact Nat.not_coprime_zero_zero hcop

lemma card_filter_coprime (q : ℕ) (hq : q ≠ 1) :
    ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [filter_coprime_Icc_zero, Finset.card_empty, Nat.totient_zero]
  · have hq2 : 2 ≤ q := by omega
    rw [filter_coprime_Icc_eq_range q hq2]
    have hset : (Finset.range q).filter (fun a => Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime q a) :=
      Finset.filter_congr (fun a _ => Nat.coprime_comm)
    rw [hset, Nat.totient_eq_card_coprime]

lemma norm_cR_le {q k : ℕ} (hq : q ≠ 1) : ‖cR q k‖ ≤ (Nat.totient q : ℝ) := by
  unfold cR
  calc ‖∑ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          E ((a : ℝ) * (k : ℝ) / (q : ℝ))‖
      ≤ ∑ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          ‖E ((a : ℝ) * (k : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)).card := by
        simp [norm_E]
    _ = (Nat.totient q : ℝ) := by
        rw [card_filter_coprime q hq]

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

end LaplacePowerModelAux.Residue


open scoped ComplexConjugate
open Finset Complex ArithmeticFunction
namespace LaplacePowerModelAux

noncomputable def c (q N : ℕ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d ∣ N), (d : ℝ)*(moebius (q/d):ℝ)

noncomputable def coeff (q N : ℕ) : ℝ :=
  if Squarefree q then c q N/(q.totient:ℝ)^2 else 0

noncomputable def phase (q N a : ℕ) : ℂ :=
  conj (LaplacePowerModelAux.Residue.E ((a:ℝ)*N/q))

open LaplacePowerModelAux.Residue in
theorem reduced_sum {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), phase q N a) = (c q N : ℂ) ∧
    |c q N| ≤ (q.totient:ℝ) := by
  by_cases h1 : q=1
  · subst q
    simp [phase,E,c,sum_filter]
  have h2 : 2 ≤ q := by omega
  have ch : cR q N = (c q N : ℂ) := by
    rw [cR_eq_sum_divisors q N h2]
    let f (d : ℕ) : ℂ := if d ∣ N then (d:ℂ)*(moebius (q/d):ℂ) else 0
    calc
      _ = ∑ d ∈ q.divisors, f (q/d) := by
        apply sum_congr rfl
        intro d hd
        dsimp [f]
        rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hq.ne']
        change (moebius d : ℂ) * (if q/d ∣ N then ((q/d : ℕ) : ℂ) else 0) = _
        by_cases h : q/d ∣ N <;> simp [h, mul_comm]
      _ = ∑ d ∈ q.divisors, f d := Nat.sum_div_divisors q f
      _ = _ := by
        simp only [c,f,sum_filter,Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h : d ∣ N <;> simp [h]
  constructor
  · have h := congrArg (starRingEnd ℂ) ch
    simpa only [cR,filter_coprime_Icc_eq_range q h2,map_sum,Complex.conj_ofReal,phase] using h
  · have h := norm_cR_le (k := N) h1
    rwa [ch, Complex.norm_real,Real.norm_eq_abs] at h

theorem coeff_bound {q : ℕ} (hq : 0 < q) (N : ℕ) : |coeff q N| ≤ 1 := by
  unfold coeff
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (q.totient:ℝ))]
    have ht : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    exact (div_le_one (by positivity)).mpr ((reduced_sum hq N).2.trans (by nlinarith))
  · norm_num

theorem amplitude (q N : ℕ) (hq : 0 < q) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q), phase q N a) *
      ((moebius q : ℂ)/(q.totient:ℂ))^2 = (coeff q N:ℂ) := by
  rw [(reduced_sum hq N).1, div_pow]
  by_cases hf : Squarefree q
  · have hm : (moebius q:ℂ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hf
    rw [hm,coeff,if_pos hf,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  · simp [coeff,hf,moebius_eq_zero_of_not_squarefree hf]

end LaplacePowerModelAux
open MeasureTheory Complex Finset ArithmeticFunction
open GoldbachDensityCircle
namespace LaplacePowerModelAux

noncomputable def wave (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

noncomputable def profile (t : ℝ) : ℂ :=
  ((Real.sqrt Real.pi/2 : ℝ):ℂ) * (1-((2*Real.pi*t : ℝ):ℂ)*Complex.I)^((-(3/2:ℝ)):ℂ)

noncomputable def factor (q : ℕ) : ℂ := (moebius q : ℂ)/(q.totient:ℂ)

noncomputable def model (X : ℝ) (q : ℕ) (b : ℝ) := factor q*(X:ℂ)*profile (X*b)

noncomputable def win (y L : ℝ) : ℂ := ∫ b : ℝ in (-L)..L, profile b^2*wave (-y*b)

noncomputable def mass (y : ℝ) : ℝ := Real.pi*y^2*Real.exp (-y)/8

private theorem phase_eval (q N a : ℕ) :
    fourier (-(N:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ)) = phase q N a := by
  rw [fourier_coe_apply]
  unfold phase LaplacePowerModelAux.Residue.E arcCenter
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 800000 in
private theorem local_integral {X : ℝ} (hX : 0 < X) {q : ℕ} (hq : 0 < q) (N Q : ℕ) :
    (∫ t : ℝ in -(arcWidth X ((Q:ℝ)^2) q)..arcWidth X ((Q:ℝ)^2) q,
      fourier (-(N:ℤ)) (t : AddCircle (1:ℝ))*model X q t^2) =
      ((factor q)^2*(X:ℂ))*win ((N:ℝ)/X) ((Q:ℝ)^2/q) := by
  let w := arcWidth X ((Q:ℝ)^2) q
  let f := fun b : ℝ => profile b^2*wave (-((N:ℝ)/X)*b)
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hw : X*w = (Q:ℝ)^2/q := by unfold w arcWidth; field_simp <;> ring
  have he (t : ℝ) : fourier (-(N:ℤ)) (t : AddCircle (1:ℝ)) = wave (-((N:ℝ)/X)*(X*t)) := by
    have h : -((N:ℝ)/X)*(X*t) = -(N:ℝ)*t := by field_simp <;> ring
    rw [h, fourier_coe_apply]; unfold wave
    push_cast
    congr 1; ring
  calc
    _ = (∫ t : ℝ in (-w)..w, ((factor q)^2*(X:ℂ)^2)*f (X*t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [he]; dsimp only [model,f]; ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hX.ne',
        mul_neg,hw,Complex.real_smul,Complex.ofReal_inv]
      change _ = _ * (∫ b in -((Q:ℝ)^2/q)..((Q:ℝ)^2/q), f b)
      field_simp

noncomputable def arc (X : ℝ) (Q : ℕ) := arcModel X ((Q:ℝ)^2) Q (model X)

private theorem split_coeff (X Q N : ℕ) (hX : 0 < (X:ℝ)) (hsmall : 2*(Q:ℝ)^3 < X) :
    fourierCoeff (fun t : AddCircle (1:ℝ) => (arc X Q t)^2) (N:ℤ) =
      ∑ q ∈ Icc 1 Q, (X:ℂ)*(coeff q N:ℂ)*win ((N:ℝ)/X) ((Q:ℝ)^2/q) := by
  have cp : Continuous profile := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile.1
  have cm (q : ℕ) : Continuous (model (X:ℝ) q) :=
    continuous_const.mul (cp.comp (continuous_const.mul continuous_id))
  unfold arc
  rw [arcModel_square_coeff _ _ _ _ cm hX (sq_nonneg _) (by nlinarith only [hsmall]),sum_arcIndices]
  apply Finset.sum_congr rfl
  intro q hq
  have hp : 0 < q := (Finset.mem_Icc.mp hq).1
  simp_rw [phase_eval,local_integral hX hp]
  rw [← Finset.sum_mul,← amplitude q N hp]
  unfold factor
  push_cast
  ring

private theorem point_error (X Q N : ℕ) (hX : 0 < (X:ℝ)) (hQ : 0 < Q)
    (hsmall : 2*(Q:ℝ)^3 < X) :
    ‖fourierCoeff (fun t : AddCircle (1:ℝ) => (arc X Q t)^2) (N:ℤ) -
      (∑ q ∈ Icc 1 Q, (X:ℂ)*(coeff q N:ℂ)*(mass ((N:ℝ)/X):ℂ))‖ ≤ (X:ℝ)/Q := by
  rw [split_coeff X Q N hX hsmall, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (X:ℝ)/Q^2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
      have hqQ : (q:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
      have hL : (Q:ℝ) ≤ (Q:ℝ)^2/q := (le_div_iff₀ hq').mpr (by nlinarith [mul_le_mul_of_nonneg_left hqQ (by positivity : 0 ≤ (Q:ℝ))])
      have he := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow
        ((N:ℝ)/X) ((Q:ℝ)^2/q) (by positivity) (hQ'.trans hL)
      rw [← mul_sub, norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ((X:ℝ)*1)*(1/((Q:ℝ)^2/q)^2) := mul_le_mul
          (mul_le_mul_of_nonneg_left (coeff_bound (by exact_mod_cast hq') N) (Nat.cast_nonneg _))
          he (norm_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [mul_one,div_eq_mul_inv (X:ℝ)]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2)
    _ = _ := by
      simp only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      field_simp
end LaplacePowerModelAux

open Finset MeasureTheory Complex

namespace LaplacePowerModelAux

private theorem rms {ι : Type*} (S : Finset ι) (D : ι → ℂ) (T : ι → ℝ)
    (X H C z : ℝ) (hX : 0 < X) (hH : 0 ≤ H) (hC : 0 ≤ C) (hz : 0 ≤ z)
    (hc : (S.card : ℝ) ≤ 2*X)
    (ht : Real.sqrt ((∑ i ∈ S, (T i)^2)/X) ≤ C*z)
    (hp : ∀ i ∈ S, ‖D i‖ ≤ X*(z+H*|T i|)) :
    Real.sqrt ((∑ i ∈ S, ‖D i‖^2)/X^3) ≤ 2*(1+H*C)*z := by
  have ha : 0 ≤ (∑ i ∈ S, (T i)^2)/X := by positivity
  have ht' : (∑ i ∈ S, (T i)^2) ≤ X*(C*z)^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt ha] at h
    simpa only [mul_comm X] using (div_le_iff₀ hX).mp h
  have hs : (∑ i ∈ S, ‖D i‖^2) ≤
      2*X^2*((S.card:ℝ)*z^2 + H^2*(∑ i ∈ S, (T i)^2)) := by
    calc
      _ ≤ ∑ i ∈ S, 2*X^2*(z^2+H^2*(T i)^2) := by
        apply sum_le_sum
        intro i hi
        refine (pow_le_pow_left₀ (norm_nonneg _) (hp i hi) 2).trans ?_
        rw [mul_pow]
        have h : (z+H*|T i|)^2 ≤ 2*(z^2+H^2*(T i)^2) := by
          nlinarith only [sq_nonneg (z-H*|T i|), sq_abs (T i),
            congrArg (fun y:ℝ => H^2*y) (sq_abs (T i))]
        nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg X)]
      _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < X^3)).mpr ?_⟩
  calc
    _ ≤ _ := hs
    _ ≤ 2*X^2*((2*X)*z^2 + H^2*(X*(C*z)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))) (by positivity)
    _ ≤ _ := by
      have h : 0 ≤ X^3*z^2*(8*(H*C)+2*(H*C)^2) := by positivity
      nlinarith only [h]

end LaplacePowerModelAux

open LaplacePowerModelAux in
set_option maxHeartbeats 1200000 in
theorem LaplacePower.major_model_input : (by
  classical
  exact
    letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    let M := fun (X : ℝ) (q : ℕ) (b : ℝ) =>
      (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V (X*b)
    let A := fun (X : ℝ) (Q : ℕ) =>
      GoldbachDensityCircle.arcModel X ((Q : ℝ)^2) Q (M X)
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 0 < Q → 2*(Q : ℝ)^3 < (X : ℝ) →
      Real.sqrt ((∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        ‖fourierCoeff (fun t : AddCircle (1 : ℝ) => (A (X : ℝ) Q t)^2) (N : ℤ) -
          ((SS N * (Real.pi/8) * (N : ℝ)^2/(X : ℝ)*Real.exp (-(N : ℝ)/(X : ℝ)) : ℝ) : ℂ)‖^2)/
          (X : ℝ)^3) ≤ C*(Q : ℝ)^(-1/4 : ℝ)) := by
  classical
  intro C₀ SS e V M A
  obtain ⟨C, hC, htail⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanDyadicTailBudget
  refine ⟨2*(1+Real.pi*C), by positivity, ?_⟩
  intro X Q hQ hsmall
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hX : 0 < (X:ℝ) := lt_trans (by positivity) hsmall
  have hXn : 0 < X := by exact_mod_cast hX
  let S := (Finset.Icc X (2*X)).filter (fun N => Even N)
  let z := (Q:ℝ)^(-1/4:ℝ)
  let T := fun N => SS N - ∑ q ∈ Finset.Icc 1 Q, coeff q N
  let goalTerm := fun N : ℕ => (SS N*(Real.pi/8)*(N:ℝ)^2/(X:ℝ)*Real.exp (-(N:ℝ)/(X:ℝ)) : ℝ)
  let D := fun N : ℕ => fourierCoeff (fun t : AddCircle (1:ℝ) => (arc X Q t)^2) (N:ℤ) - (goalTerm N:ℂ)
  change Real.sqrt ((∑ N ∈ S, ‖D N‖^2)/(X:ℝ)^3) ≤ 2*(1+Real.pi*C)*z
  apply rms S D T (X:ℝ) Real.pi C z hX Real.pi_pos.le hC.le (by dsimp [z];positivity)
  · have hc := Finset.card_le_card (Finset.filter_subset (fun N => Even N) (Finset.Icc X (2*X)))
    have hb : S.card ≤ 2*X := by
      change ((Finset.Icc X (2*X)).filter (fun N => Even N)).card ≤ _
      rw [Nat.card_Icc] at hc
      omega
    exact_mod_cast hb
  · exact htail X Q hXn hQ
  · intro N hN
    have hN' := Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1
    let y := (N:ℝ)/X
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hy' : y ≤ 2 := (div_le_iff₀ hX).mpr (by exact_mod_cast hN'.2)
    have he : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm : |mass y| ≤ Real.pi := by
      unfold mass
      rw [abs_of_nonneg (by positivity)]
      have hpow : y^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 2+y by linarith)]
      have hle := mul_le_mul hpow he (Real.exp_pos _).le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hle Real.pi_pos.le, Real.pi_pos]
    have hid : goalTerm N = (X:ℝ) * SS N * mass y := by
      dsimp only [goalTerm,mass,y]
      rw [neg_div]
      field_simp
      <;> ring
    let P : ℂ := ∑ q ∈ Finset.Icc 1 Q, (X:ℂ)*(coeff q N:ℂ)*(mass y:ℂ)
    have herr : ‖fourierCoeff (fun t : AddCircle (1:ℝ) => (arc X Q t)^2) (N:ℤ)-P‖ ≤ (X:ℝ)/Q :=
      point_error X Q N hX hQ hsmall
    have hp : P - (goalTerm N:ℂ) = (((X:ℝ) * (-(T N)) * mass y : ℝ):ℂ) := by
      dsimp only [P,T]
      rw [hid]
      push_cast
      rw [← Finset.sum_mul,← Finset.mul_sum]
      ring
    have hz : 1/(Q:ℝ) ≤ z := by
      dsimp only [z]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQ' (by norm_num)
    calc
      ‖D N‖ ≤ ‖fourierCoeff (fun t : AddCircle (1:ℝ) => (arc X Q t)^2) (N:ℤ)-P‖ + ‖P-(goalTerm N:ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (X:ℝ)*z+(X:ℝ)*|T N| * Real.pi := by
        apply add_le_add
        · apply herr.trans
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hz hX.le
        · rw [hp,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_pos hX]
          exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring

end

section

open Real
namespace LaplacePowerSignal

theorem cutoff {x : ℝ} (hx : 1 ≤ x) :
    let Q := ⌊x^(1/10:ℝ)⌋₊
    0 < Q ∧ x/(Q:ℝ)^(1/4:ℝ)+x^(7/8:ℝ)*(Q:ℝ)^(1/4:ℝ) ≤ 3*x^(39/40:ℝ) := by
  intro Q
  have hx0 : 0 < x := by linarith
  have hy : 1 ≤ x^(1/10:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hQ : 0 < Q := Nat.floor_pos.mpr hy
  have hQ1 : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hqle : (Q:ℝ) ≤ x^(1/10:ℝ) := Nat.floor_le (by positivity)
  have hqge : x^(1/10:ℝ) ≤ 2*(Q:ℝ) := by
    have hh := Nat.lt_floor_add_one (x^(1/10:ℝ))
    change x^(1/10:ℝ)<(Q:ℝ)+1 at hh
    linarith
  have h1 : x^(1/40:ℝ) ≤ 2*(Q:ℝ)^(1/4:ℝ) := calc
    _ = (x^(1/10:ℝ))^(1/4:ℝ) := by rw [←Real.rpow_mul hx0.le];norm_num
    _ ≤ (2*(Q:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hqge (by norm_num)
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) (by positivity)];gcongr;exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h2 : (Q:ℝ)^(1/4:ℝ) ≤ x^(1/40:ℝ) := calc
    _ ≤ (x^(1/10:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hqle (by norm_num)
    _ = _ := by rw [←Real.rpow_mul hx0.le];norm_num
  have h3 : x/(Q:ℝ)^(1/4:ℝ) ≤ 2*x^(39/40:ℝ) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr
    have hh := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le (39/40))
    rw [←Real.rpow_add hx0] at hh
    norm_num at hh
    linarith
  have h4 : x^(7/8:ℝ)*(Q:ℝ)^(1/4:ℝ) ≤ x^(39/40:ℝ) := calc
    _ ≤ x^(7/8:ℝ)*x^(1/40:ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by rw [←Real.rpow_add hx0];exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  exact ⟨hQ,by linarith only [h3,h4]⟩

end LaplacePowerSignal

end

section

open Real MeasureTheory AddCircle Set
namespace LaplacePowerSignal
noncomputable section
private instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
def minor (x : ℝ) (Q : ℕ) (r : ℝ) := ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
    (Q:ℝ)/x < |r-(a:ℝ)/(q:ℝ)|
def coord (t : AddCircle (1:ℝ)) : ℝ := AddCircle.equivIco (1:ℝ) 0 t
def weight (x : ℝ) (n : ℕ) : ℂ := ((sqrt ((n:ℝ)/x)*ArithmeticFunction.vonMangoldt n*exp (-(n:ℝ)/x):ℝ):ℂ)
def phase (r : ℝ) := Complex.exp (((2*Real.pi*r:ℝ):ℂ)*Complex.I)
def wave (x : ℝ) (t : AddCircle (1:ℝ)) : ℂ := ∑' n : ℕ, weight x n * fourier (n:ℤ) t
theorem real_wave (x : ℝ) (t : AddCircle (1:ℝ)) :
    wave x t = ∑' n : ℕ, weight x n * phase (coord t * (n:ℝ)) := by
  unfold wave
  apply tsum_congr;intro n
  congr 1
  have he : ((coord t : ℝ) : AddCircle (1:ℝ)) = t := AddCircle.coe_equivIco
  conv_lhs => rw [←he,fourier_coe_apply]
  unfold phase
  push_cast
  congr 1
  ring

theorem weight_dom {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖weight x n‖ ≤ ‖((ArithmeticFunction.vonMangoldt n*exp (-(n:ℝ)/(2*x)):ℝ):ℂ)‖ := by
  let z := (n:ℝ)/x
  have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hx.le
  have hl : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  simp only [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (mul_nonneg (sqrt_nonneg _) hl) (exp_pos _).le),
    abs_of_nonneg (mul_nonneg hl (exp_pos _).le)]
  have hs : sqrt z ≤ exp (z/2) := by
    rw [Real.exp_half];exact sqrt_le_sqrt (by linarith [Real.add_one_le_exp z])
  change sqrt z*_ *exp (-(n:ℝ)/x) ≤ _
  calc
    _ ≤ exp (z/2)*ArithmeticFunction.vonMangoldt n*exp (-(n:ℝ)/x) := by gcongr
    _ = ArithmeticFunction.vonMangoldt n * exp (z/2 + -(n:ℝ)/x) := by rw [exp_add];ring
    _ = _ := by congr 2;dsimp [z];ring
end
end LaplacePowerSignal

end

section

open Real MeasureTheory AddCircle GoldbachDensityCircle
namespace LaplacePowerSignal
noncomputable section
private instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

private theorem norm_sq_sum {v : ℕ → ℂ} (h : Summable fun n => ‖v n‖) :
    Summable fun n => ‖v n‖^2 := by
  have hh := h.mul_of_nonneg h (fun i => norm_nonneg _) (fun i => norm_nonneg _)
  have hdiag : Function.Injective (fun n : ℕ => (n,n)) := fun _ _ he => congrArg Prod.fst he
  exact (hh.comp_injective hdiag).congr (fun n => by simp [Function.comp,pow_two])

theorem wave_energy {x : ℝ} (hx : 1 ≤ x) :
    Continuous (wave x) ∧ (∫ t, ‖wave x t‖^2 ∂haarAddCircle) ≤ (log (2*x)+2)^2*(2*x+1) := by
  have hx0 : 0 < x := by linarith
  have h₂ : 1 ≤ 2*x := by linarith
  have hm := mangoldtWeight_summable h₂
  have hs : Summable (fun n => ‖weight x n‖) := hm.of_nonneg_of_le (fun _ => norm_nonneg _) (weight_dom hx0)
  have he := mangoldt_series_energy h₂
  rw [series_energy hm] at he
  refine ⟨series_continuous hs,?_⟩
  change (∫ t, ‖positiveFrequencySeries (weight x) t‖^2 ∂haarAddCircle) ≤ _
  rw [series_energy hs]
  exact ((norm_sq_sum hs).tsum_le_tsum (fun n =>
    pow_le_pow_left₀ (norm_nonneg _) (weight_dom hx0 n) 2) (norm_sq_sum hm)).trans he

end
end LaplacePowerSignal

end

section

open Real Finset
namespace LaplacePower

noncomputable def scale (x : ℝ) (n : ℕ) := (n:ℝ)^2/x * exp (-(n:ℝ)/x)

theorem scale_lower {x : ℝ} (hx : 0 < x) {n : ℕ} (hlo : x ≤ n) (hhi : (n:ℝ) ≤ 2*x) :
    x * exp (-2) ≤ scale x n := by
  have hquad : x ≤ (n:ℝ)^2/x := (le_div_iff₀ hx).2 (by nlinarith [sq_nonneg ((n:ℝ)-x),mul_nonneg hx.le (sub_nonneg.mpr hlo)])
  have harg : (-2:ℝ) ≤ -(n:ℝ)/x := (le_div_iff₀ hx).2 (by linarith)
  exact mul_le_mul hquad (exp_le_exp.mpr harg) (exp_pos _).le ((le_trans hx.le hquad))

theorem loss_point {x a u s : ℝ} (hx : 0 ≤ x) (ha : x*exp (-2) ≤ a) (z : ℂ) :
    (x * max 0 (s-u))^2 ≤ 2 * exp 2 ^2 *
      (‖((a*u:ℝ):ℂ)-z‖^2 + ‖z-((a*s:ℝ):ℂ)‖^2) := by
  have ha0 : 0 ≤ a := (mul_nonneg hx (exp_pos _).le).trans ha
  have hxe : x ≤ exp 2 * a := by
    calc
      _ = exp 2 * (x * exp (-2)) := by rw [exp_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (exp_pos _).le
  have hh := dist_triangle (((a*u:ℝ):ℂ)) z (((a*s:ℝ):ℂ))
  simp only [dist_eq_norm] at hh
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg ha0,abs_sub_comm] at hh
  have hm : max 0 (s-u) ≤ |s-u| := max_le (abs_nonneg _) (le_abs_self _)
  have hd : x * max 0 (s-u) ≤ exp 2 * (‖((a*u:ℝ):ℂ)-z‖ + ‖z-((a*s:ℝ):ℂ)‖) := calc
    _ ≤ (exp 2*a)*|s-u| := mul_le_mul hxe hm (le_max_left _ _) (mul_nonneg (exp_pos _).le ha0)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (exp_pos _).le
  have hs := pow_le_pow_left₀ (mul_nonneg hx (le_max_left _ _)) hd 2
  rw [mul_pow] at hs
  have hb := mul_nonneg (sq_nonneg (exp 2)) (sq_nonneg (‖((a*u:ℝ):ℂ)-z‖-‖z-((a*s:ℝ):ℂ)‖))
  nlinarith only [hs,hb]

theorem transfer {X : ℕ} (hx : 0 < X) (E : Finset ℕ) (he : E ⊆ Icc X (2*X))
    (U S : ℕ → ℝ) (T : ℕ → ℂ) :
    (∑ n ∈ E, (max 0 (S n-U n))^2)/(X:ℝ) ≤
      2*exp 2^2*((∑ n ∈ E, ‖((scale X n * U n : ℝ):ℂ)-T n‖^2)/(X:ℝ)^3 +
        (∑ n ∈ E, ‖T n-((scale X n * S n : ℝ):ℂ)‖^2)/(X:ℝ)^3) := by
  have hx0 : 0 < (X:ℝ) := by exact_mod_cast hx
  have term (n : ℕ) (hn : n ∈ E) := loss_point (u:=U n) (s:=S n) hx0.le (scale_lower hx0
    (n:=n) (by exact_mod_cast (mem_Icc.mp (he hn)).1)
    (by exact_mod_cast (mem_Icc.mp (he hn)).2)) (T n)
  have hsum := Finset.sum_le_sum term
  simp only [mul_pow,← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have h := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (X:ℝ)^3)
  convert h using 1 <;> field_simp

end LaplacePower

end

section

open Real Finset AddCircle GoldbachDensityCircle LaplacePowerSignal
namespace LaplacePower
noncomputable section

theorem center_lift {q : ℕ} (hq : 0 < q) (a : ℤ) (hc : a.natAbs.Coprime q) (Q : ℕ) (hqQ : q ≤ Q) :
    ∃ i ∈ majorArcIndices Q, i.1 = q ∧
      ((arcCenter i : ℝ) : AddCircle (1:ℝ)) = (((a:ℝ)/(q:ℝ) : ℝ) : AddCircle (1:ℝ)) := by
  let r := a % (q:ℤ)
  have hqz : (0:ℤ)<q := by exact_mod_cast hq
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hqz.ne'
  have hrl : r < q := Int.emod_lt_of_pos _ hqz
  have hr : (r.natAbs:ℤ) = r := Int.natAbs_of_nonneg hr0
  have hlt : r.natAbs < q := by exact_mod_cast (hr.trans_lt hrl)
  have hg := Int.gcd_emod a (q:ℤ)
  have hcop : r.natAbs.Coprime q := by
    change r.natAbs.gcd q = 1
    exact hg.trans hc
  refine ⟨(q,r.natAbs), mem_majorArcIndices.mpr ⟨hq,hqQ,hlt,hcop⟩, rfl, ?_⟩
  have hrreal : (r.natAbs:ℝ) = (r:ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hr
  have hdecomp : (r:ℝ)+(q:ℝ)*((a/(q:ℤ):ℤ):ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a (q:ℤ)
  have happ : arcCenter (q,r.natAbs) = (a:ℝ)/(q:ℝ)-((a/(q:ℤ):ℤ):ℝ) := by
    change (r.natAbs:ℝ)/(q:ℝ) = _
    rw [hrreal]
    field_simp
    linarith only [hdecomp]
  rw [happ,AddCircle.coe_sub]
  have hz : ((((a/(q:ℤ):ℤ):ℝ)):AddCircle (1:ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨a/(q:ℤ), by simp⟩
  rw [hz,sub_zero]

theorem outside_minor {x : ℝ} (hx : 0 < x) {Q : ℕ} (hs : 2*(Q:ℝ)^2*Q<x)
    (t : AddCircle (1:ℝ)) (ho : ∀ i ∈ majorArcIndices Q, arcWidth x ((Q:ℝ)^2) i.1 < |arcCoordinate i t|) :
    minor x Q (coord t) := by
  intro q a hq hqQ hcop
  obtain ⟨i,hi,hiq,hc⟩ := center_lift hq a hcop Q hqQ
  by_contra! h
  let b := coord t - (a:ℝ)/(q:ℝ)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hw : |b| ≤ arcWidth x ((Q:ℝ)^2) i.1 := by
    rw [hiq,arcWidth]
    apply h.trans
    rw [div_le_div_iff₀ hx (mul_pos hq0 hx)]
    have hqQ' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) hx.le) (sub_nonneg.mpr hqQ')]
  have hm := arcWidth_lt_half hx (sq_nonneg (Q:ℝ)) hs hq hqQ
  have hhalf : |b| < 1/2 := hw.trans_lt (hiq.symm ▸ hm)
  have hlift : t = ((b + arcCenter i:ℝ) : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_add,hc,← AddCircle.coe_add]
    rw [show b+(a:ℝ)/(q:ℝ) = coord t by dsimp [b];ring]
    exact AddCircle.coe_equivIco.symm
  have hh := arcCoordinate_of_lift hhalf hlift
  exact (not_lt_of_ge hw) (hh ▸ ho i hi)

end
end LaplacePower

end

section

open Real Complex MeasureTheory AddCircle GoldbachDensity GoldbachDensityCircle
namespace LaplacePower
noncomputable section

def shape (b : ℝ) : ℂ := 1-((2*Real.pi*b:ℝ):ℂ)*Complex.I
def factor : ℝ := Real.sqrt Real.pi / 2
def profile (x : ℝ) (q : ℕ) (b : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)*(x:ℂ)*
    ((factor:ℂ)*(shape (x*b))^((-(3/2:ℝ)):ℂ))

theorem profile_cont (x : ℝ) (q : ℕ) : Continuous (profile x q) := by
  have hz : Continuous (fun b : ℝ => shape (x*b)) := by unfold shape;fun_prop
  apply continuous_const.mul
  exact continuous_const.mul (hz.cpow continuous_const (fun b => Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [shape]))))

theorem profile_le {x : ℝ} (hx : 0 < x) (q : ℕ) (b : ℝ) :
    ‖profile x q b‖ ≤ factor * ‖majorProfile x q b‖ := by
  let den : ℂ := ((x⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I
  have hden : (x:ℂ)*den = shape (x*b) := by
    dsimp [shape,den];push_cast
    rw [mul_sub,mul_inv_cancel₀ (by exact_mod_cast hx.ne' : (x:ℂ) ≠ 0)]
    ring
  have hn := congrArg norm hden
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hn
  have hz : 1 ≤ ‖shape (x*b)‖ := by simpa [shape] using Complex.re_le_norm (shape (x*b))
  have hd : 0 < ‖den‖ := by
    have h := hx
    by_contra! h0
    rw [le_antisymm h0 (norm_nonneg _),mul_zero] at hn
    linarith only [hz,hn]
  have hpow : ‖shape (x*b)‖^(-(3/2:ℝ)) ≤ ‖shape (x*b)‖⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hc : 0 ≤ factor := by unfold factor;positivity
  let v : ℂ := (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ)
  change ‖v*(x:ℂ)*((factor:ℂ)*(shape (x*b))^((-(3/2:ℝ)):ℂ))‖ ≤ factor*‖v/den‖
  simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_nonneg hc]
  calc
    _ ≤ ‖v‖*x*(factor*‖shape (x*b)‖⁻¹) := by
      gcongr
      rw [← Complex.ofReal_neg,Complex.norm_cpow_real]
      exact hpow
    _ = _ := by rw [←hn];field_simp

theorem model_energy {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ {x P : ℝ} {Q : ℕ}, 1 ≤ x → 0 ≤ P → (Q:ℝ) ≤ x → 2*P*Q<x →
    (∫ t, ‖arcModel x P Q (profile x) t‖^2 ∂haarAddCircle) ≤ C*x^(1+η) := by
  obtain ⟨D,hD,H⟩ := major_model_energy hη
  have hc : 0 < factor := by unfold factor;positivity
  refine ⟨factor^2*D,by positivity,?_⟩
  intro x P Q hx hP hQ hs
  have hx0 := zero_lt_one.trans_le hx
  have hb (t : AddCircle (1:ℝ)) : ‖arcModel x P Q (profile x) t‖ ≤ factor*‖arcModel x P Q (majorProfile x) t‖ := by
    by_cases ht : ∃ i ∈ majorArcIndices Q, |arcCoordinate i t| ≤ arcWidth x P i.1
    · obtain ⟨i,hi,hh⟩ := ht
      rw [arcModel_eq_of_mem _ hx0 hP hs t hi hh,arcModel_eq_of_mem _ hx0 hP hs t hi hh]
      exact profile_le hx0 _ _
    · push Not at ht
      rw [arcModel_eq_zero_of_not_mem _ t ht,arcModel_eq_zero_of_not_mem _ t ht];simp
  have hF := arcModel_memLp x P Q (profile x) (profile_cont x) 2
  have hM := arcModel_memLp x P Q (majorProfile x) (majorProfile_continuous hx0) 2
  calc
    _ ≤ factor^2 * ∫ t, ‖arcModel x P Q (majorProfile x) t‖^2 ∂haarAddCircle := by
      rw [←integral_const_mul]
      apply integral_mono hF.norm.integrable_sq (hM.norm.integrable_sq.const_mul _)
      intro t
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (H hx hP hQ hs) (sq_nonneg _)
end
end LaplacePower

end

section

open Real Set Finset
namespace LaplacePower

theorem rounded {x : ℝ} (hx : 256 ≤ x) :
    let Q := ⌊x^(1/10:ℝ)⌋₊
    0 < Q ∧ (Q:ℝ) ≤ x^(1/10:ℝ) ∧ (Q:ℝ)^2 ≤ x^(1/5:ℝ) ∧
    2*(Q:ℝ)^2*Q < x ∧ (Q:ℝ)^(-1/4:ℝ) ≤ 2*x^(-1/40:ℝ) := by
  intro Q
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hQ : 0 < Q := (LaplacePowerSignal.cutoff hx1).1
  have hQ0 : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hQ1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hh : (Q:ℝ) ≤ x^(1/10:ℝ) := Nat.floor_le (by positivity)
  have hp (e : ℝ) (n : ℕ) : (x^e)^n = x^(e*n) := by rw [←rpow_natCast,←rpow_mul hx0.le]
  have hs : (Q:ℝ)^2 ≤ x^(1/5:ℝ) := (pow_le_pow_left₀ hQ0.le hh 2).trans_eq (by rw [hp];norm_num)
  have h3 : (Q:ℝ)^3 ≤ x^(3/10:ℝ) := (pow_le_pow_left₀ hQ0.le hh 3).trans_eq (by rw [hp];norm_num)
  have h2 : 2 < x^(7/10:ℝ) := calc
    _ < x^(1/2:ℝ) := by
      rw [← sqrt_eq_rpow]
      exact (Real.lt_sqrt (by norm_num)).2 (by linarith)
    _ ≤ _ := rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsep : 2*(Q:ℝ)^2*Q < x := calc
    _ = 2*(Q:ℝ)^3 := by ring
    _ ≤ 2*x^(3/10:ℝ) := by gcongr
    _ < x^(7/10:ℝ)*x^(3/10:ℝ) := mul_lt_mul_of_pos_right h2 (by positivity)
    _ = x := by rw [←rpow_add hx0];norm_num
  have hf := Nat.lt_floor_add_one (x^(1/10:ℝ))
  change x^(1/10:ℝ) < (Q:ℝ)+1 at hf
  have he : x^(1/40:ℝ) ≤ 2*(Q:ℝ)^(1/4:ℝ) := calc
    _ = (x^(1/10:ℝ))^(1/4:ℝ) := by rw [← rpow_mul hx0.le];norm_num
    _ ≤ (2*(Q:ℝ))^(1/4:ℝ) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ ≤ _ := by rw [mul_rpow (by norm_num) hQ0.le];gcongr;exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
  refine ⟨hQ,hh,hs,hsep,?_⟩
  rw [show (-1/4:ℝ) = -(1/4) by ring,show (-1/40:ℝ) = -(1/40) by ring,
    rpow_neg hQ0.le,rpow_neg hx0.le,← one_div,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith only [he])

theorem log_energy {x : ℝ} (hx : 1 ≤ x) :
    (log (2*x)+2)^2*(2*x+1) ≤ (3*80^2)*x^(1+1/40:ℝ) := by
  have hx0 : 0 < x := by linarith
  have he := add_one_le_exp (log x*(1/80))
  rw [←Real.rpow_def_of_pos hx0] at he
  have hlog : log (2*x)+2 ≤ 80*x^(1/80:ℝ) := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),he]
  have hpos : 0 ≤ log (2*x)+2 := by linarith [log_nonneg (show 1≤2*x by linarith)]
  calc
    _ ≤ (80*x^(1/80:ℝ))^2*(3*x) := by gcongr; linarith
    _ = _ := by
      rw [mul_pow,← Real.rpow_natCast (x^(1/80:ℝ)) 2,←rpow_mul hx0.le,rpow_add hx0,rpow_one]
      norm_num
      ring

theorem coefficient_power {x a b : ℝ} (hx : 0 < x) :
    (a*x^(39/40:ℝ))^2*(b*x^(1+1/40:ℝ))/x^3 = (a^2*b)*x^(-1/40:ℝ) := by
  rw [mul_pow,← Real.rpow_natCast (x^(39/40:ℝ)) 2,←rpow_mul hx.le,←Real.rpow_natCast x 3]
  calc
    _ = (a^2*b)*((x^((39/40:ℝ)*(2:ℕ))*x^(1+1/40:ℝ))/x^(3:ℝ)) := by ring
    _ = _ := by rw [←rpow_add hx,←rpow_sub hx];norm_num

theorem extend_finite {K : ℕ} (f : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (h : ∀ X : ℕ, K ≤ X → f X ≤ C*(X:ℝ)^(-1/40:ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 2 ≤ X → f X ≤ D*(X:ℝ)^(-1/40:ℝ) := by
  let g (n : ℕ) := |f n / (n:ℝ)^(-1/40:ℝ)|
  let B := ∑ n ∈ range K, g n
  have hb : 0 ≤ B := sum_nonneg (fun n _ => abs_nonneg _)
  refine ⟨C+B,add_pos_of_pos_of_nonneg hC hb,?_⟩
  intro X hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hp := rpow_pos_of_pos hx (-1/40:ℝ)
  by_cases hl : K ≤ X
  · exact (h X hl).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hp.le)
  · apply (div_le_iff₀ hp).1
    have hsub : g X ≤ B := single_le_sum (f:=g) (fun n _ => abs_nonneg _) (mem_range.mpr (by omega))
    exact (le_abs_self _).trans (hsub.trans (le_add_of_nonneg_left hC.le))

end LaplacePower

end

section

open Real Finset MeasureTheory AddCircle GoldbachDensityCircle LaplacePowerSignal
namespace LaplacePower
noncomputable section

def cutoffN (x : ℝ) := ⌊x^(1/10:ℝ)⌋₊
def model (x : ℝ) := arcModel x ((cutoffN x:ℝ)^2) (cutoffN x) (profile x)
def liftWave (x r : ℝ) : ℂ := ∑' n : ℕ, weight x n * phase (r*(n:ℝ))

theorem wave_coe (x r : ℝ) : wave x (r : AddCircle (1:ℝ)) = liftWave x r := by
  unfold wave liftWave
  apply tsum_congr; intro n
  rw [fourier_coe_apply]
  congr 1
  unfold phase; push_cast;congr 1;ring

theorem uniform_error {x A B : ℝ} (hx : 256 ≤ x) (hA : 0 < A) (hB : 0 < B)
    (major : ∀ (q a : ℕ) (b : ℝ), 0 < q → a.Coprime q → (q:ℝ) ≤ x^(1/10:ℝ) →
      |b| ≤ x^(1/5:ℝ)/((q:ℝ)*x) →
      ‖liftWave x ((a:ℝ)/q+b)-profile x q b‖ ≤ A*x^(15/16:ℝ))
    (minorBound : ∀ r, minor x (cutoffN x) r →
      ‖liftWave x r‖ ≤ B*(x/(cutoffN x:ℝ)^(1/4:ℝ)+x^(7/8:ℝ)*(cutoffN x:ℝ)^(1/4:ℝ))) :
    ∀ t, ‖wave x t - model x t‖ ≤ (A+3*B)*x^(39/40:ℝ) := by
  let Q := cutoffN x
  obtain ⟨hq,hqle,hp,hs,ht⟩ := rounded hx
  change 2*(Q:ℝ)^2*Q < x at hs
  change (Q:ℝ)^2 ≤ _ at hp
  change (Q:ℝ) ≤ _ at hqle
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  intro t
  change ‖wave x t - arcModel x ((Q:ℝ)^2) Q (profile x) t‖ ≤ _
  by_cases hm : ∃ i ∈ majorArcIndices Q, |arcCoordinate i t| ≤ arcWidth x ((Q:ℝ)^2) i.1
  · obtain ⟨i,hi,hh⟩ := hm
    obtain ⟨hi0,hiQ,_,hic⟩ := mem_majorArcIndices.mp hi
    rw [arcModel_eq_of_mem _ hx0 (sq_nonneg _) hs t hi hh]
    have h := major i.1 i.2 (arcCoordinate i t) hi0 hic
      ((Nat.cast_le.mpr hiQ).trans hqle) (hh.trans (div_le_div_of_nonneg_right hp (by positivity)))
    rw [show (i.2:ℝ)/i.1 + arcCoordinate i t = arcCoordinate i t + arcCenter i by unfold arcCenter;ring,
      ←wave_coe,lift_arcCoordinate] at h
    exact h.trans (mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity) (by positivity))
  · push Not at hm
    rw [arcModel_eq_zero_of_not_mem _ t hm,sub_zero,real_wave]
    have h := minorBound (coord t) (outside_minor hx0 hs t hm)
    have hh := mul_le_mul_of_nonneg_left (LaplacePowerSignal.cutoff hx1).2 hB.le
    calc
      _ ≤ _ := h
      _ ≤ B*(3*x^(39/40:ℝ)) := hh
      _ ≤ _ := by nlinarith only [mul_nonneg hA.le (rpow_nonneg hx0.le (39/40:ℝ))]

theorem combined_energy : ∃ C : ℝ, 0<C ∧ ∀ {x:ℝ}, 256 ≤ x →
    (∫ t, ‖wave x t+model x t‖^2 ∂haarAddCircle) ≤ C*x^(1+1/40:ℝ) := by
  obtain ⟨D,hD,H⟩ := model_energy (η:=1/40) (by norm_num)
  refine ⟨2*(3*80^2+D),by positivity,?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hq,hqle,_,hsep,_⟩ := rounded hx
  have hqx : (cutoffN x:ℝ) ≤ x := hqle.trans (rpow_le_self_of_one_le hx1 (by norm_num))
  obtain ⟨hw,hen⟩ := wave_energy hx1
  have hF : MemLp (wave x) 2 haarAddCircle := hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM : MemLp (model x) 2 haarAddCircle := arcModel_memLp _ _ _ _ (profile_cont x) 2
  have hI : (∫ t, ‖wave x t+model x t‖^2 ∂haarAddCircle) ≤ ∫ t, 2*(‖wave x t‖^2+‖model x t‖^2) ∂haarAddCircle := by
    have hadd : MemLp (fun t => wave x t+model x t) 2 haarAddCircle := hF.add hM
    apply integral_mono hadd.norm.integrable_sq ((hF.norm.integrable_sq.add hM.norm.integrable_sq).const_mul 2)
    intro t
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (wave x t) (model x t)) 2
    change ‖_ + _‖^2 ≤ 2*(‖wave x t‖^2+‖model x t‖^2)
    nlinarith only [h,sq_nonneg (‖wave x t‖-‖model x t‖)]
  rw [integral_const_mul,integral_add hF.norm.integrable_sq hM.norm.integrable_sq] at hI
  apply hI.trans
  have hm : (∫ t, ‖model x t‖^2 ∂haarAddCircle) ≤ D*x^(1+1/40:ℝ) := H hx1 (sq_nonneg _) hqx hsep
  linarith only [hm, hen.trans (log_energy hx1)]
end
end LaplacePower

end

section

open Real Finset MeasureTheory AddCircle GoldbachDensityCircle LaplacePowerSignal
namespace LaplacePower
noncomputable section

def evens (X : ℕ) := (Finset.Icc X (2*X)).filter (fun n => Even n)
def u (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1),
  Real.sqrt ((j:ℝ)*((n-j:ℕ):ℝ))/(n:ℝ)^2*ArithmeticFunction.vonMangoldt j*ArithmeticFunction.vonMangoldt (n-j)

def GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

theorem input_error (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ {x : ℝ}, 256 ≤ x → ∀ t, ‖wave x t-model x t‖ ≤ D*x^(39/40:ℝ) := by
  obtain ⟨A,hA,H⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox hGRH
  obtain ⟨B,hB,J⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorArc hGRH
  refine ⟨A+3*B,by positivity,?_⟩
  intro x hx
  apply uniform_error hx hA hB
  · intro q a b hq hc hqle hb
    simpa only [liftWave,weight,phase,profile,shape,factor,Complex.ofReal_mul] using H x q a b hx hq hc hqle hb
  · intro r hr
    have hQ : 0 < cutoffN x := (rounded hx).1
    simpa only [liftWave,weight,phase,Complex.ofReal_mul] using J x (cutoffN x) r (by linarith) hQ hr

theorem output_coeff {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    fourierCoeff (fun t : AddCircle (1:ℝ) => (wave x t)^2) (n:ℤ) = ((scale x n*u n:ℝ):ℂ) := by
  simpa only [wave,weight,u,scale,Complex.ofReal_mul] using Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficient x hx n hn

theorem from_model (S : ℕ → ℝ) (hGRH : GRH)
    (hmain : ∃ M : ℝ, 0<M ∧ ∀ (X : ℕ), 256 ≤ X →
      Real.sqrt ((∑ n ∈ evens X, ‖fourierCoeff (fun t : AddCircle (1:ℝ) => (model X t)^2) (n:ℤ) -
        ((scale X n*S n:ℝ):ℂ)‖^2)/(X:ℝ)^3) ≤ M*(cutoffN X:ℝ)^(-1/4:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ n ∈ evens X, (max 0 (S n-u n))^2)/(X:ℝ) ≤ C*(X:ℝ)^(-1/40:ℝ) := by
  classical
  obtain ⟨D,hD,H⟩ := input_error hGRH
  obtain ⟨B,hB,J⟩ := combined_energy
  obtain ⟨M,hM,K⟩ := hmain
  apply extend_finite (K:=256) _ (2*exp 2^2*(D^2*B+(2*M)^2)) (by positivity)
  intro X hX
  let x := (X:ℝ)
  have hx : 256 ≤ x := by dsimp [x];exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  let E := evens X
  let T (n : ℕ) := fourierCoeff (fun t : AddCircle (1:ℝ) => (model x t)^2) (n:ℤ)
  let loss := (∑ n ∈ E, ‖T n - ((scale x n*S n:ℝ):ℂ)‖^2)/x^3
  have hloss : 0 ≤ loss := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hfour := finite_coefficient_error E (wave x) (model x)
    ((wave_energy hx1).1.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (arcModel_memLp _ _ _ _ (profile_cont x) _) (Filter.Eventually.of_forall (H hx))
  have he : E ⊆ Icc X (2*X) := filter_subset _ _
  have hpoint (n : ℕ) (hn : n ∈ E) := output_coeff hx0 (lt_of_lt_of_le (by omega : 0 < X) (mem_Icc.mp (he hn)).1)
  have hsum : (∑ n ∈ E, ‖((scale x n*u n:ℝ):ℂ)-T n‖^2) ≤ (D*x^(39/40:ℝ))^2*(B*x^(1+1/40:ℝ)) := by
    refine le_trans ?_ (hfour.trans (mul_le_mul_of_nonneg_left (J hx) (sq_nonneg _)))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro n hn
    rw [hpoint n hn]
  have hscale := (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ x^3)).trans_eq (coefficient_power hx0)
  have hround : (cutoffN x:ℝ)^(-1/4:ℝ) ≤ 2*x^(-1/40:ℝ) := (rounded hx).2.2.2.2
  have hk : Real.sqrt loss ≤ (2*M)*x^(-1/40:ℝ) :=
    (K X hX).trans ((mul_le_mul_of_nonneg_left hround hM.le).trans_eq (by ring))
  have hk' := pow_le_pow_left₀ (sqrt_nonneg _) hk 2
  rw [Real.sq_sqrt hloss,mul_pow,←Real.rpow_natCast (x^(-1/40:ℝ)) 2,←Real.rpow_mul hx0.le] at hk'
  have hk'' : loss ≤ (2*M)^2*x^(-1/40:ℝ) := hk'.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (sq_nonneg _))
  have ht := transfer (show 0 < X by omega) E he u S T
  apply ht.trans
  change 2*exp 2^2*(_ + loss) ≤ _
  exact (mul_le_mul_of_nonneg_left (add_le_add hscale hk'') (by positivity)).trans_eq (by ring)
end
end LaplacePower

end

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMeanSquarePower : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let U := fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1),
        Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2 *
          ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
        (max 0 (SS N*(Real.pi/8)-U N))^2)/(X : ℝ) ≤ C*(X : ℝ)^(-1/40 : ℝ)) := by
  classical
  intro C₀ SS U hGRH
  apply LaplacePower.from_model (fun n => SS n*(Real.pi/8)) hGRH
  obtain ⟨M,hM,H⟩ := LaplacePower.major_model_input
  refine ⟨M,hM,?_⟩
  intro X hX
  let Q := LaplacePower.cutoffN (X:ℝ)
  have hx : (256:ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨hq,_,_,hs,_⟩ := LaplacePower.rounded hx
  change 2*(Q:ℝ)^2*Q < (X:ℝ) at hs
  have hsep : 2*(Q:ℝ)^3 < (X:ℝ) := by nlinarith only [hs]
  have h := H X Q hq hsep
  let A (n : ℕ) := fourierCoeff (fun t : AddCircle (1:ℝ) => (LaplacePower.model X t)^2) (n:ℤ)
  change Real.sqrt ((∑ n ∈ LaplacePower.evens X, ‖A n-((SS n*(Real.pi/8)*(n:ℝ)^2/(X:ℝ)*Real.exp (-(n:ℝ)/(X:ℝ)):ℝ):ℂ)‖^2)/(X:ℝ)^3) ≤ M*(Q:ℝ)^(-1/4:ℝ) at h
  convert h using 1
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  have heq : LaplacePower.scale (X:ℝ) n * (SS n*(Real.pi/8)) = SS n*(Real.pi/8)*(n:ℝ)^2/(X:ℝ)*Real.exp (-(n:ℝ)/(X:ℝ)) := by unfold LaplacePower.scale;ring
  rw [heq]
