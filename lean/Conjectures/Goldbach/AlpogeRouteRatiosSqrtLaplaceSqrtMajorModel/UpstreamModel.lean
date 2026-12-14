import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.LaplaceSqrtGammaProfile
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.LaplaceSqrtMajorWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.RamanujanDyadicTailBudget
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

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMeanSquarePower from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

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

end LaplaceMajorModelPackage
