import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace EpsMarkedSmoothPairUnsmoothingAux

private noncomputable def ePhase (α : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * α * (k : ℝ) : ℝ) * Complex.I)

private lemma norm_ePhase (α : ℝ) (k : ℤ) : ‖ePhase α k‖ = 1 := by
  simp only [ePhase]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma ePhase_add (α : ℝ) (a b : ℤ) :
    ePhase α (a + b) = ePhase α a * ePhase α b := by
  simp only [ePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ePhase_sub (α : ℝ) (a b : ℤ) :
    ePhase α (a - b) = ePhase α a * ePhase α (-b) := by
  rw [sub_eq_add_neg, ePhase_add]

private lemma ePhase_neg_right (α : ℝ) (k : ℤ) :
    ePhase (-α) k = ePhase α (-k) := by
  simp only [ePhase]
  congr 1
  push_cast
  ring

private lemma ePhase_zero (α : ℝ) : ePhase α 0 = 1 := by
  simp [ePhase]

private lemma continuous_ePhase (k : ℤ) : Continuous (fun α : ℝ => ePhase α k) := by
  unfold ePhase
  fun_prop

private lemma integral_ePhase (k : ℤ) :
    intervalIntegral (fun α : ℝ => ePhase α k) (-(1 / 2) : ℝ) (1 / 2) MeasureTheory.volume =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [ePhase_zero, ↓reduceIte, intervalIntegral.integral_const]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 :=
      mul_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
            (Int.cast_ne_zero.mpr hk)))
        Complex.I_ne_zero
    have hfun : (fun α : ℝ => ePhase α k) = fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      ext α
      simp only [ePhase, c]
      congr 1
      push_cast
      ring
    rw [hfun]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
      intro x
      have h1 : HasDerivAt (fun α : ℝ => (α : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun α : ℝ => c * (α : ℂ)) c x := by
        simpa [mul_one] using h1.const_mul c
      have h3 : HasDerivAt (fun α : ℝ => Complex.exp (c * (α : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := h2.cexp
      have h4 := h3.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h4
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (c * (α : ℂ)))
        MeasureTheory.volume (-(1 / 2) : ℝ) (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
    have hexp_eq : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-(1 / 2) : ℝ) : ℂ)) := by
      have hdiff : c * ((1 / 2 : ℝ) : ℂ) = c * ((-(1 / 2) : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => Finset.sum s (fun i => f i x)) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hfun : (fun x => Finset.sum (insert i s) (fun j => f j x)) =
        fun x => f i x + Finset.sum s (fun j => f j x) := by
      ext x
      exact Finset.sum_insert hi
    rw [hfun]
    exact hfi.add hfs

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    intervalIntegral (fun x => Finset.sum s (fun i => f i x)) a b MeasureTheory.volume =
      Finset.sum s (fun i => intervalIntegral (f i) a b MeasureTheory.volume) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int := intervalIntegrable_finset_sum s f a b hfs
    have hfun : (fun x => Finset.sum (insert i s) (fun j => f j x)) =
        fun x => f i x + Finset.sum s (fun j => f j x) := by
      ext x
      exact Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add hfi hsum_int, ih hfs, Finset.sum_insert hi]

private def smoothPart (w n : ℕ) : ℕ :=
  Finset.prod (n.primeFactors.filter (fun p => p ≤ w)) (fun p => p ^ n.factorization p)

private lemma smoothPart_pos (w n : ℕ) : 0 < smoothPart w n := by
  unfold smoothPart
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp_prime.pos _

private lemma factorization_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (Finset.prod s f).factorization p = Finset.sum s (fun i => (f i).factorization p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod_ne : Finset.prod s f ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.factorization_mul hfi hprod_ne,
      Finsupp.add_apply, ih hfs]

private lemma smoothPart_factorization (w n p : ℕ) :
    (smoothPart w n).factorization p = if p ≤ w then n.factorization p else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [smoothPart]
  · unfold smoothPart
    rw [factorization_finset_prod _ _ p (fun q hq => by
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact pow_ne_zero _ hqp.ne_zero)]
    have hterm :
        Finset.sum (n.primeFactors.filter (fun q => q ≤ w))
          (fun q => (q ^ n.factorization q).factorization p) =
        Finset.sum (n.primeFactors.filter (fun q => q ≤ w))
          (fun q => if q = p then n.factorization q else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.Prime.factorization_pow hqp, Finsupp.single_apply]
    rw [hterm]
    by_cases hpw : p ≤ w
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpw h)]
      by_cases hp_mem : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          exact ite_eq_right_iff.mpr (fun h => absurd h hqp)
        · intro h
          exact absurd (Finset.mem_filter.mpr ⟨hp_mem, hpw⟩) h
      · have hzero : n.factorization p = 0 := by
          by_contra hne
          exact hp_mem (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
        rw [hzero]
        apply Finset.sum_eq_zero
        intro q hq
        exact ite_eq_right_iff.mpr (fun h => absurd (h ▸ (Finset.mem_filter.mp hq).1) hp_mem)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpw)]
      apply Finset.sum_eq_zero
      intro q hq
      exact ite_eq_right_iff.mpr (fun h => absurd (h ▸ (Finset.mem_filter.mp hq).2) hpw)

private lemma smoothPart_dvd (w n : ℕ) : smoothPart w n ∣ n := by
  by_cases hn : n = 0
  · subst hn
    exact dvd_zero _
  · rw [← Nat.factorization_le_iff_dvd (smoothPart_pos w n).ne' hn]
    intro p
    rw [smoothPart_factorization]
    by_cases hpw : p ≤ w <;> simp [hpw]

private lemma smoothPart_mul (w a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    smoothPart w (a * b) = smoothPart w a * smoothPart w b := by
  apply Nat.eq_of_factorization_eq
  · exact (smoothPart_pos w (a * b)).ne'
  · exact mul_ne_zero (smoothPart_pos w a).ne' (smoothPart_pos w b).ne'
  · intro p
    rw [smoothPart_factorization,
      Nat.factorization_mul (smoothPart_pos w a).ne' (smoothPart_pos w b).ne',
      Finsupp.add_apply, smoothPart_factorization, smoothPart_factorization,
      Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    by_cases hpw : p ≤ w <;> simp [hpw]

private lemma smoothPart_eq_iff {w n q0 : ℕ} (hn : 0 < n) (hq0 : q0 ≠ 0)
    (hqw : ∀ p ∈ q0.primeFactors, p ≤ w) :
    smoothPart w n = q0 ↔
      q0 ∣ n ∧ Nat.Coprime (n / q0) q0 ∧ (∀ p ∈ n.primeFactors, p ≤ w → p ∣ q0) := by
  constructor
  · intro heq
    have hdvd : q0 ∣ n := heq ▸ smoothPart_dvd w n
    have hcop : Nat.Coprime (n / q0) q0 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ n / q0 := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ q0 := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
      have hpw : p ≤ w := hqw p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp2, hq0⟩)
      have hdiv_ne : n / q0 ≠ 0 := by
        intro hz
        have := Nat.mul_div_cancel' hdvd
        rw [hz, mul_zero] at this
        omega
      have hfac_eq : n.factorization p = q0.factorization p := by
        have := smoothPart_factorization w n p
        rw [heq, ite_eq_left_iff.mpr (fun h => absurd hpw h)] at this
        exact this.symm
      have hmul_fac : n.factorization p = q0.factorization p + (n / q0).factorization p := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        rw [Nat.factorization_mul hq0 hdiv_ne, Finsupp.add_apply]
      have hpos : 0 < (n / q0).factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_prime hdiv_ne hp1
      omega
    have hprime_dvd : ∀ p ∈ n.primeFactors, p ≤ w → p ∣ q0 := by
      intro p hp hpw
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < q0.factorization p := by
        have hfeq := smoothPart_factorization w n p
        rw [heq, ite_eq_left_iff.mpr (fun h => absurd hpw h)] at hfeq
        rw [hfeq]
        exact Nat.Prime.factorization_pos_of_dvd hp_prime hn.ne' (Nat.dvd_of_mem_primeFactors hp)
      exact Nat.dvd_of_factorization_pos hpos.ne'
    exact ⟨hdvd, hcop, hprime_dvd⟩
  · rintro ⟨hdvd, hcop, hprime_dvd⟩
    have hdiv_ne : n / q0 ≠ 0 := by
      intro hz
      have := Nat.mul_div_cancel' hdvd
      rw [hz, mul_zero] at this
      omega
    apply Nat.eq_of_factorization_eq (smoothPart_pos w n).ne' hq0
    intro p
    rw [smoothPart_factorization]
    by_cases hpw : p ≤ w
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpw h)]
      by_cases hpdvd : p ∣ n
      · by_cases hp_prime : p.Prime
        · have hpq : p ∣ q0 := hprime_dvd p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpdvd, hn.ne'⟩) hpw
          have hnot_div : ¬ p ∣ n / q0 := by
            intro h1
            have := Nat.dvd_gcd h1 hpq
            rw [hcop.gcd_eq_one] at this
            exact hp_prime.not_dvd_one this
          have hzero : (n / q0).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hnot_div
          conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
          rw [Nat.factorization_mul hq0 hdiv_ne, Finsupp.add_apply, hzero, add_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime n hp_prime,
              Nat.factorization_eq_zero_of_not_prime q0 hp_prime]
      · have hnotq : ¬ p ∣ q0 := fun h => hpdvd (dvd_trans h hdvd)
        rw [Nat.factorization_eq_zero_of_not_dvd hpdvd,
            Nat.factorization_eq_zero_of_not_dvd hnotq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpw)]
      by_contra hne
      have hne' : q0.factorization p ≠ 0 := fun h => hne h.symm
      have hp_mem : p ∈ q0.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne'
      exact hpw (hqw p hp_mem)

private lemma moebius_sum_divisors_eq {q0 n : ℕ} (hq0 : q0 ≠ 0) :
    Finset.sum q0.divisors (fun a =>
      if q0 * a ∣ n then (ArithmeticFunction.moebius a : ℂ) else 0) =
    if q0 ∣ n ∧ Nat.Coprime (n / q0) q0 then (1 : ℂ) else 0 := by
  by_cases hdvd : q0 ∣ n
  · have hq0pos : 0 < q0 := Nat.pos_of_ne_zero hq0
    set m := n / q0
    have hnm : n = q0 * m := (Nat.mul_div_cancel' hdvd).symm
    have hfilt :
        Finset.sum q0.divisors (fun a =>
          if q0 * a ∣ n then (ArithmeticFunction.moebius a : ℂ) else 0) =
        Finset.sum (Nat.gcd m q0).divisors (fun a => (ArithmeticFunction.moebius a : ℂ)) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
      have hgcd_ne : Nat.gcd m q0 ≠ 0 := by
        intro h
        exact hq0 (Nat.gcd_eq_zero_iff.mp h).2
      constructor
      · rintro ⟨⟨haq, _⟩, hqam⟩
        rw [hnm] at hqam
        have ham : a ∣ m := (mul_dvd_mul_iff_left hq0pos.ne').mp hqam
        exact ⟨Nat.dvd_gcd ham haq, hgcd_ne⟩
      · rintro ⟨hag, _⟩
        have ham : a ∣ m := dvd_trans hag (Nat.gcd_dvd_left _ _)
        have haq : a ∣ q0 := dvd_trans hag (Nat.gcd_dvd_right _ _)
        refine ⟨⟨haq, hq0⟩, ?_⟩
        rw [hnm]
        exact mul_dvd_mul_left q0 ham
    rw [hfilt]
    have hsum_int :
        Finset.sum (Nat.gcd m q0).divisors (fun a => (ArithmeticFunction.moebius a : ℤ)) =
          if Nat.gcd m q0 = 1 then (1 : ℤ) else 0 := by
      have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd m q0) =
          Finset.sum (Nat.gcd m q0).divisors (fun a => ArithmeticFunction.moebius a) :=
        ArithmeticFunction.coe_mul_zeta_apply
      have h2 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd m q0) = (1 : ArithmeticFunction ℤ) (Nat.gcd m q0) := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [← h, h2, ArithmeticFunction.one_apply]
    have hcast :
        Finset.sum (Nat.gcd m q0).divisors (fun a => (ArithmeticFunction.moebius a : ℂ)) =
          ((Finset.sum (Nat.gcd m q0).divisors (fun a => (ArithmeticFunction.moebius a : ℤ)) : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, hsum_int]
    by_cases hcop : Nat.Coprime m q0
    · simp [hdvd, hcop]
    · simp [hdvd, hcop]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hdvd)]
    apply Finset.sum_eq_zero
    intro a _
    refine ite_eq_right_iff.mpr (fun h => absurd (dvd_trans (dvd_mul_right q0 a) h) hdvd)

private lemma norm_moebius_le_one (m : ℕ) : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
  by_cases hsf : Squarefree m
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow,
      le_refl]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma exists_crt_residue {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v) :
    ∃ r < u * v, ∀ n : ℕ, (u ∣ n ∧ v ∣ (n + 1)) ↔ Nat.ModEq (u * v) n r := by
  let cr := Nat.chineseRemainder hcop 0 (v - 1)
  let r := Nat.mod cr.1 (u * v)
  have huv : 0 < u * v := mul_pos hu hv
  refine ⟨r, Nat.mod_lt cr.1 huv, fun n => ?_⟩
  have hru : Nat.ModEq u r 0 := by
    have h1 : Nat.ModEq (u * v) r cr.1 := Nat.mod_modEq cr.1 (u * v)
    have h2 : Nat.ModEq u r cr.1 := h1.of_dvd (dvd_mul_right u v)
    exact h2.trans cr.2.1
  have hrv : Nat.ModEq v r (v - 1) := by
    have h1 : Nat.ModEq (u * v) r cr.1 := Nat.mod_modEq cr.1 (u * v)
    have h2 : Nat.ModEq v r cr.1 := h1.of_dvd (dvd_mul_left v u)
    exact h2.trans cr.2.2
  have hv_iff : v ∣ (n + 1) ↔ Nat.ModEq v n (v - 1) := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h1
      have h2 : Nat.ModEq v (n + 1) ((v - 1) + 1) := by
        rw [Nat.sub_add_cancel hv]
        exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      exact Nat.ModEq.add_right_cancel' 1 h2
    · intro hme
      have h1 : Nat.ModEq v (n + 1) ((v - 1) + 1) := hme.add_right 1
      rw [Nat.sub_add_cancel hv] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, hv_iff, ← Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hru.symm, h2.trans hrv.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hru, h2.trans hrv⟩

end EpsMarkedSmoothPairUnsmoothingAux

theorem Conjectures.Erdos.EpsMarkedSmoothPairUnsmoothing : (by
  classical
  exact ∀ (N w : ℕ) (R H E C : ℝ) (η : ℝ → ℂ),
    1 < N → 1 ≤ w → 4 < R → 1 ≤ H → 0 ≤ E → 0 ≤ C →
    Continuous η → (∀ x : ℝ, |x| ≤ 1 → η x = 1) →
    (∀ x : ℝ, ‖1 - η x‖ ≤ C) →
    let e : ℝ → ℤ → ℂ := fun α k =>
      Complex.exp ((2 * Real.pi * α * (k : ℝ) : ℝ) * Complex.I)
    let d : ℕ → ℕ := fun n =>
      Finset.prod (n.primeFactors.filter (fun p => p ≤ w)) (fun p => p ^ n.factorization p)
    let j : ℕ → ℕ × ℕ := fun n => (d n, d (n+1))
    let D : ℕ → ℤ := fun n =>
      (ArithmeticFunction.cardFactors ((n+1) / d (n+1)) : ℤ) -
        (ArithmeticFunction.cardFactors (n / d n) : ℤ)
    let K : ℤ → ℂ := fun k => intervalIntegral
      (fun α : ℝ => η (R*α) * e α k) (-(1/2) : ℝ) (1/2) MeasureTheory.volume
    let mult : (ℕ → ℂ) → Prop := fun f =>
      f 1 = 1 ∧ (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b
    (∀ α : ℝ, 1/R ≤ |α| → |α| ≤ 1/2 →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp (4*R) →
      ∀ r < l, ∀ f g : ℕ → ℂ, mult f → mult g →
      (∀ p : ℕ, p.Prime → w < p → f p = e α 1) →
      ‖Finset.sum (Finset.Ico N (2*N)) (fun n =>
        if Nat.ModEq l n r then f n * g (n+1) else 0)‖ ≤ E) →
    ∀ (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℤ),
      (∀ q ∈ S, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1.Coprime q.2 ∧
        (∀ p ∈ q.1.primeFactors, p ≤ w) ∧ (∀ p ∈ q.2.primeFactors, p ≤ w)) →
      (∀ q ∈ S, (q.1 : ℝ) ≤ Real.exp R ∧ (q.2 : ℝ) ≤ Real.exp R ∧
        (q.1.divisors.card : ℝ) ≤ H ∧ (q.2.divisors.card : ℝ) ≤ H) →
      ‖Finset.sum (Finset.Ico N (2*N)) (fun n =>
        if j n ∈ S then (if D n = t (j n) then (1 : ℂ) else 0) -
          K (D n - t (j n)) else 0)‖ ≤ C * (S.card : ℝ) * H^2 * E) := by
  classical
  intro N w R H E C η hN hw hR hH hE hC hη_cont hη_one hη_bound
    e d j D K mult hbilin S t hS_adm hS_size
  have he_eq : e = EpsMarkedSmoothPairUnsmoothingAux.ePhase := rfl
  have hd_eq : d = EpsMarkedSmoothPairUnsmoothingAux.smoothPart w := rfl
  have hdiff_int : ∀ k : ℤ,
      (if k = 0 then (1 : ℂ) else 0) - K k =
        intervalIntegral (fun α : ℝ => (1 - η (R * α)) * e α k)
          (-(1 / 2) : ℝ) (1 / 2) MeasureTheory.volume := by
    intro k
    change (if k = 0 then (1 : ℂ) else 0) -
      intervalIntegral (fun α : ℝ => η (R * α) * e α k) (-(1 / 2) : ℝ) (1 / 2) MeasureTheory.volume = _
    rw [he_eq, ← EpsMarkedSmoothPairUnsmoothingAux.integral_ePhase k]
    have h1 : IntervalIntegrable (fun α : ℝ => EpsMarkedSmoothPairUnsmoothingAux.ePhase α k)
        MeasureTheory.volume (-(1 / 2) : ℝ) (1 / 2) :=
      (EpsMarkedSmoothPairUnsmoothingAux.continuous_ePhase k).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun α : ℝ => η (R * α) * EpsMarkedSmoothPairUnsmoothingAux.ePhase α k)
        MeasureTheory.volume (-(1 / 2) : ℝ) (1 / 2) := by
      have hcont : Continuous (fun α : ℝ => η (R * α) * EpsMarkedSmoothPairUnsmoothingAux.ePhase α k) :=
        (hη_cont.comp (continuous_const.mul continuous_id)).mul
          (EpsMarkedSmoothPairUnsmoothingAux.continuous_ePhase k)
      exact hcont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1
    ext α
    ring
  have hswap :
      Finset.sum (Finset.Ico N (2 * N)) (fun n =>
        if j n ∈ S then (if D n = t (j n) then (1 : ℂ) else 0) - K (D n - t (j n)) else 0) =
      Finset.sum S (fun q =>
        Finset.sum (Finset.Ico N (2 * N)) (fun n =>
          if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hjn : j n ∈ S
    · rw [ite_eq_left_iff.mpr (fun h => absurd hjn h)]
      rw [Finset.sum_eq_single (j n)]
      · simp [sub_eq_zero]
      · intro q _ hq
        exact ite_eq_right_iff.mpr (fun h => absurd h.symm hq)
      · intro h
        exact absurd hjn h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hjn)]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      exact ite_eq_right_iff.mpr (fun h => absurd (h ▸ hq) hjn)
  have hper_q : ∀ q ∈ S,
      ‖Finset.sum (Finset.Ico N (2 * N)) (fun n =>
        if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0)‖ ≤
      C * H ^ 2 * E := by
    intro q hq
    rcases hS_adm q hq with ⟨hq1_ne, hq2_ne, hq_cop, hq1_w, hq2_w⟩
    rcases hS_size q hq with ⟨hq1_exp, hq2_exp, hq1_div, hq2_div⟩
    have hq1_pos : 0 < q.1 := Nat.pos_of_ne_zero hq1_ne
    have hq2_pos : 0 < q.2 := Nat.pos_of_ne_zero hq2_ne
    have hinner_eq :
        Finset.sum (Finset.Ico N (2 * N)) (fun n =>
          if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0) =
        intervalIntegral (fun α : ℝ =>
          (1 - η (R * α)) * e α (-t q) *
            Finset.sum (Finset.Ico N (2 * N)) (fun n => if j n = q then e α (D n) else 0))
          (-(1 / 2) : ℝ) (1 / 2) MeasureTheory.volume := by
      have hterm_eq : ∀ n ∈ Finset.Ico N (2 * N),
          (if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0) =
          intervalIntegral (fun α : ℝ =>
            if j n = q then (1 - η (R * α)) * e α (-t q) * e α (D n) else 0)
            (-(1 / 2) : ℝ) (1 / 2) MeasureTheory.volume := by
        intro n _
        by_cases hjn : j n = q
        · rw [ite_eq_left_iff.mpr (fun h => absurd hjn h), hdiff_int]
          congr 1
          ext α
          rw [ite_eq_left_iff.mpr (fun h => absurd hjn h), he_eq,
            EpsMarkedSmoothPairUnsmoothingAux.ePhase_sub]
          ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hjn)]
          have hzero : (fun α : ℝ =>
              if j n = q then (1 - η (R * α)) * e α (-t q) * e α (D n) else 0) = fun _ => 0 := by
            ext α
            exact ite_eq_right_iff.mpr (fun h => absurd h hjn)
          rw [hzero, intervalIntegral.integral_zero]
      rw [Finset.sum_congr rfl hterm_eq]
      rw [← EpsMarkedSmoothPairUnsmoothingAux.intervalIntegral_finset_sum]
      · congr 1
        ext α
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hjn : j n = q <;> simp [hjn]
      · intro n _
        by_cases hjn : j n = q
        · have hcont : Continuous (fun α : ℝ =>
              if j n = q then (1 - η (R * α)) * e α (-t q) * e α (D n) else 0) := by
            simp only [hjn, ↓reduceIte, he_eq]
            exact ((continuous_const.sub (hη_cont.comp (continuous_const.mul continuous_id))).mul
              (EpsMarkedSmoothPairUnsmoothingAux.continuous_ePhase (-t q))).mul
              (EpsMarkedSmoothPairUnsmoothingAux.continuous_ePhase (D n))
          exact hcont.intervalIntegrable _ _
        · have hcont : Continuous (fun α : ℝ =>
              if j n = q then (1 - η (R * α)) * e α (-t q) * e α (D n) else 0) := by
            simp only [hjn, ↓reduceIte]
            exact continuous_const
          exact hcont.intervalIntegrable _ _
    rw [hinner_eq]
    have hpt : ∀ α ∈ Set.uIoc (-(1 / 2) : ℝ) (1 / 2),
        ‖(1 - η (R * α)) * e α (-t q) *
          Finset.sum (Finset.Ico N (2 * N)) (fun n => if j n = q then e α (D n) else 0)‖ ≤
        C * H ^ 2 * E := by
      intro α hα
      have hα_abs : |α| ≤ 1 / 2 := by
        rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hα
        exact abs_le.mpr ⟨le_of_lt hα.1, hα.2⟩
      by_cases hsmall : |α| < 1 / R
      · have hRα : |R * α| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < R)]
          have h1 : R * |α| < R * (1 / R) := mul_lt_mul_of_pos_left hsmall (by linarith)
          have h2 : R * (1 / R) = 1 := by field_simp [ne_of_gt (by linarith : 0 < R)]
          linarith
        rw [hη_one (R * α) hRα, sub_self, zero_mul, zero_mul, norm_zero]
        positivity
      · have hbig : 1 / R ≤ |α| := le_of_not_gt hsmall
        let β : ℝ := -α
        have hβ_lo : 1 / R ≤ |β| := by simpa [β, abs_neg] using hbig
        have hβ_hi : |β| ≤ 1 / 2 := by simpa [β, abs_neg] using hα_abs
        let f : ℕ → ℂ := fun n =>
          if n = 0 then 0
          else if ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q.1 then 0
          else e β (ArithmeticFunction.cardFactors (n / d n) : ℤ)
        let g : ℕ → ℂ := fun n =>
          if n = 0 then 0
          else if ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q.2 then 0
          else e α (ArithmeticFunction.cardFactors (n / d n) : ℤ)
        have hmult_mk : ∀ (q0 : ℕ) (γ : ℝ),
            mult (fun n =>
              if n = 0 then 0
              else if ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q0 then 0
              else e γ (ArithmeticFunction.cardFactors (n / d n) : ℤ)) := by
          intro q0 γ
          refine ⟨?_, ?_, ?_⟩
          · have h1d : d 1 = 1 := by simp [hd_eq, EpsMarkedSmoothPairUnsmoothingAux.smoothPart]
            simp only [one_ne_zero, ↓reduceIte, Nat.primeFactors_one, Finset.notMem_empty,
              false_and, exists_false, h1d, Nat.div_one, ArithmeticFunction.cardFactors_one,
              Nat.cast_zero, he_eq, EpsMarkedSmoothPairUnsmoothingAux.ePhase_zero]
          · intro n hn
            by_cases hbad : ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q0
            · simp only [hn.ne', hbad, ↓reduceIte, norm_zero, zero_le_one]
            · simp only [hn.ne', hbad, ↓reduceIte, he_eq,
                EpsMarkedSmoothPairUnsmoothingAux.norm_ePhase, le_refl]
          · intro a b ha hb _hcop
            have hab : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
            have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
              Nat.primeFactors_mul ha.ne' hb.ne'
            have hbad_iff : (∃ p ∈ (a * b).primeFactors, p ≤ w ∧ ¬ p ∣ q0) ↔
                (∃ p ∈ a.primeFactors, p ≤ w ∧ ¬ p ∣ q0) ∨
                  (∃ p ∈ b.primeFactors, p ≤ w ∧ ¬ p ∣ q0) := by
              rw [hpf]
              constructor
              · rintro ⟨p, hp, h1, h2⟩
                rcases Finset.mem_union.mp hp with hpa | hpb
                · exact Or.inl ⟨p, hpa, h1, h2⟩
                · exact Or.inr ⟨p, hpb, h1, h2⟩
              · rintro (⟨p, hpa, h1, h2⟩ | ⟨p, hpb, h1, h2⟩)
                · exact ⟨p, Finset.mem_union_left _ hpa, h1, h2⟩
                · exact ⟨p, Finset.mem_union_right _ hpb, h1, h2⟩
            by_cases hba : ∃ p ∈ a.primeFactors, p ≤ w ∧ ¬ p ∣ q0
            · have hbab : ∃ p ∈ (a * b).primeFactors, p ≤ w ∧ ¬ p ∣ q0 :=
                hbad_iff.mpr (Or.inl hba)
              simp only [hab, ha.ne', hba, hbab, ↓reduceIte, zero_mul]
            · by_cases hbb : ∃ p ∈ b.primeFactors, p ≤ w ∧ ¬ p ∣ q0
              · have hbab : ∃ p ∈ (a * b).primeFactors, p ≤ w ∧ ¬ p ∣ q0 :=
                  hbad_iff.mpr (Or.inr hbb)
                simp only [hab, hb.ne', hbb, hbab, ↓reduceIte, mul_zero]
              · have hnbab : ¬ ∃ p ∈ (a * b).primeFactors, p ≤ w ∧ ¬ p ∣ q0 := by
                  intro h
                  rcases hbad_iff.mp h with h1 | h2
                  · exact hba h1
                  · exact hbb h2
                simp only [hab, ha.ne', hb.ne', hba, hbb, hnbab, ↓reduceIte]
                have hd_mul : d (a * b) = d a * d b :=
                  EpsMarkedSmoothPairUnsmoothingAux.smoothPart_mul w a b ha hb
                have hda_dvd : d a ∣ a := EpsMarkedSmoothPairUnsmoothingAux.smoothPart_dvd w a
                have hdb_dvd : d b ∣ b := EpsMarkedSmoothPairUnsmoothingAux.smoothPart_dvd w b
                have hdiv_eq : (a * b) / d (a * b) = (a / d a) * (b / d b) := by
                  rw [hd_mul]
                  exact Nat.mul_div_mul_comm hda_dvd hdb_dvd
                have ha_div_ne : a / d a ≠ 0 := by
                  intro h
                  have := Nat.mul_div_cancel' hda_dvd
                  rw [h, mul_zero] at this
                  omega
                have hb_div_ne : b / d b ≠ 0 := by
                  intro h
                  have := Nat.mul_div_cancel' hdb_dvd
                  rw [h, mul_zero] at this
                  omega
                rw [hdiv_eq, ArithmeticFunction.cardFactors_mul ha_div_ne hb_div_ne, Nat.cast_add,
                  he_eq, EpsMarkedSmoothPairUnsmoothingAux.ePhase_add]
        have hf_mult : mult f := hmult_mk q.1 β
        have hg_mult : mult g := hmult_mk q.2 α
        have hf_prime : ∀ p : ℕ, p.Prime → w < p → f p = e β 1 := by
          intro p hp hwp
          have hpf : p.primeFactors = {p} := hp.primeFactors
          have hnbad : ¬ ∃ r ∈ p.primeFactors, r ≤ w ∧ ¬ r ∣ q.1 := by
            rintro ⟨r, hr, hrw, _⟩
            rw [hpf, Finset.mem_singleton] at hr
            omega
          have hdp : d p = 1 := by
            simp only [hd_eq, EpsMarkedSmoothPairUnsmoothingAux.smoothPart, hpf]
            have hempty : ({p} : Finset ℕ).filter (fun r => r ≤ w) = ∅ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl, hrw⟩
              omega
            rw [hempty, Finset.prod_empty]
          simp only [f, hp.ne_zero, hnbad, ↓reduceIte, hdp, Nat.div_one,
            ArithmeticFunction.cardFactors_apply_prime hp, Nat.cast_one]
        have hsum_expand :
            Finset.sum (Finset.Ico N (2 * N)) (fun n => if j n = q then e α (D n) else 0) =
            Finset.sum q.1.divisors (fun a1 =>
              Finset.sum q.2.divisors (fun a2 =>
                (ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                  Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                    if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0))) := by
          have hpt_id : ∀ n ∈ Finset.Ico N (2 * N),
              (if j n = q then e α (D n) else 0) =
              Finset.sum q.1.divisors (fun a1 =>
                Finset.sum q.2.divisors (fun a2 =>
                  (ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                    (if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0))) := by
            intro n hn
            have hn_pos : 0 < n := by
              have := (Finset.mem_Ico.mp hn).1
              omega
            have hn1_pos : 0 < n + 1 := Nat.succ_pos n
            have hfac :
                Finset.sum q.1.divisors (fun a1 =>
                  Finset.sum q.2.divisors (fun a2 =>
                    (ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                      (if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0))) =
                (Finset.sum q.1.divisors (fun a1 =>
                  if q.1 * a1 ∣ n then (ArithmeticFunction.moebius a1 : ℂ) else 0)) *
                (Finset.sum q.2.divisors (fun a2 =>
                  if q.2 * a2 ∣ (n + 1) then (ArithmeticFunction.moebius a2 : ℂ) else 0)) *
                (f n * g (n + 1)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro a1 _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro a2 _
              by_cases h1 : q.1 * a1 ∣ n <;> by_cases h2 : q.2 * a2 ∣ (n + 1)
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
            rw [hfac,
              EpsMarkedSmoothPairUnsmoothingAux.moebius_sum_divisors_eq hq1_ne,
              EpsMarkedSmoothPairUnsmoothingAux.moebius_sum_divisors_eq hq2_ne]
            have heq1 := EpsMarkedSmoothPairUnsmoothingAux.smoothPart_eq_iff (w := w) hn_pos hq1_ne hq1_w
            have heq2 := EpsMarkedSmoothPairUnsmoothingAux.smoothPart_eq_iff (w := w) hn1_pos hq2_ne hq2_w
            by_cases hjn : j n = q
            · have hd1 : d n = q.1 := congrArg Prod.fst hjn
              have hd2 : d (n + 1) = q.2 := congrArg Prod.snd hjn
              rcases heq1.mp hd1 with ⟨h11, h12, h13⟩
              rcases heq2.mp hd2 with ⟨h21, h22, h23⟩
              have hnb1 : ¬ ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q.1 := by
                rintro ⟨p, hp, hpw, hnd⟩
                exact hnd (h13 p hp hpw)
              have hnb2 : ¬ ∃ p ∈ (n + 1).primeFactors, p ≤ w ∧ ¬ p ∣ q.2 := by
                rintro ⟨p, hp, hpw, hnd⟩
                exact hnd (h23 p hp hpw)
              have h112 : q.1 ∣ n ∧ Nat.Coprime (n / q.1) q.1 := ⟨h11, h12⟩
              have h212 : q.2 ∣ (n + 1) ∧ Nat.Coprime ((n + 1) / q.2) q.2 := ⟨h21, h22⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hjn h),
                  ite_eq_left_iff.mpr (fun h => absurd h112 h),
                  ite_eq_left_iff.mpr (fun h => absurd h212 h), one_mul, one_mul]
              simp only [f, g, hn_pos.ne', hn1_pos.ne', hnb1, hnb2, ↓reduceIte]
              change e α ((ArithmeticFunction.cardFactors ((n + 1) / d (n + 1)) : ℤ) -
                (ArithmeticFunction.cardFactors (n / d n) : ℤ)) = _
              rw [he_eq, EpsMarkedSmoothPairUnsmoothingAux.ePhase_sub,
                EpsMarkedSmoothPairUnsmoothingAux.ePhase_neg_right]
              ring
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hjn)]
              by_cases hc1 : q.1 ∣ n ∧ Nat.Coprime (n / q.1) q.1
              · by_cases hc2 : q.2 ∣ (n + 1) ∧ Nat.Coprime ((n + 1) / q.2) q.2
                · rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h),
                      ite_eq_left_iff.mpr (fun h => absurd hc2 h), one_mul, one_mul]
                  by_cases hb1 : ∃ p ∈ n.primeFactors, p ≤ w ∧ ¬ p ∣ q.1
                  · simp only [f, hn_pos.ne', hb1, ↓reduceIte, zero_mul]
                  · by_cases hb2 : ∃ p ∈ (n + 1).primeFactors, p ≤ w ∧ ¬ p ∣ q.2
                    · simp only [g, hn1_pos.ne', hb2, ↓reduceIte, mul_zero]
                    · exfalso
                      have hd1 : d n = q.1 := heq1.mpr ⟨hc1.1, hc1.2, fun p hp hpw => by
                        by_contra hnd
                        exact hb1 ⟨p, hp, hpw, hnd⟩⟩
                      have hd2 : d (n + 1) = q.2 := heq2.mpr ⟨hc2.1, hc2.2, fun p hp hpw => by
                        by_contra hnd
                        exact hb2 ⟨p, hp, hpw, hnd⟩⟩
                      exact hjn (Prod.ext hd1 hd2)
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hc2), mul_zero, zero_mul]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1), zero_mul, zero_mul]
          rw [Finset.sum_congr rfl hpt_id]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a2 _
          rw [← Finset.mul_sum]
        have hSq_bound :
            ‖Finset.sum (Finset.Ico N (2 * N)) (fun n => if j n = q then e α (D n) else 0)‖ ≤
              H ^ 2 * E := by
          rw [hsum_expand]
          have hterm_le : ∀ a1 ∈ q.1.divisors, ∀ a2 ∈ q.2.divisors,
              ‖(ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                  if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0)‖ ≤ E := by
            intro a1 ha1 a2 ha2
            have ha1_dvd : a1 ∣ q.1 := (Nat.mem_divisors.mp ha1).1
            have ha2_dvd : a2 ∣ q.2 := (Nat.mem_divisors.mp ha2).1
            have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha1_dvd hq1_pos
            have ha2_pos : 0 < a2 := Nat.pos_of_dvd_of_pos ha2_dvd hq2_pos
            have hcop12 : (q.1 * a1).Coprime (q.2 * a2) := by
              have hc1 : q.1.Coprime a2 := hq_cop.coprime_dvd_right ha2_dvd
              have hc2 : a1.Coprime q.2 := hq_cop.coprime_dvd_left ha1_dvd
              have hc3 : a1.Coprime a2 := hc2.coprime_dvd_right ha2_dvd
              exact (hq_cop.mul_right hc1).mul_left (hc2.mul_right hc3)
            obtain ⟨r, hr_lt, hcrt⟩ :=
              EpsMarkedSmoothPairUnsmoothingAux.exists_crt_residue
                (mul_pos hq1_pos ha1_pos) (mul_pos hq2_pos ha2_pos) hcop12
            let l := (q.1 * a1) * (q.2 * a2)
            have hl_pos : 0 < l := mul_pos (mul_pos hq1_pos ha1_pos) (mul_pos hq2_pos ha2_pos)
            have hl_le : (l : ℝ) ≤ Real.exp (4 * R) := by
              have ha1_le : (a1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd hq1_pos ha1_dvd
              have ha2_le : (a2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast Nat.le_of_dvd hq2_pos ha2_dvd
              have hexp4 : Real.exp (4 * R) =
                  Real.exp R * Real.exp R * (Real.exp R * Real.exp R) := by
                rw [← Real.exp_add, ← Real.exp_add]
                congr 1
                ring
              have hq1_e : (q.1 : ℝ) * (a1 : ℝ) ≤ Real.exp R * Real.exp R :=
                mul_le_mul hq1_exp (ha1_le.trans hq1_exp) (Nat.cast_nonneg _) (Real.exp_nonneg _)
              have hq2_e : (q.2 : ℝ) * (a2 : ℝ) ≤ Real.exp R * Real.exp R :=
                mul_le_mul hq2_exp (ha2_le.trans hq2_exp) (Nat.cast_nonneg _) (Real.exp_nonneg _)
              push_cast [l]
              rw [hexp4]
              exact mul_le_mul hq1_e hq2_e (by positivity) (by positivity)
            have hsum_eq :
                Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                  if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0) =
                Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                  if Nat.ModEq l n r then f n * g (n + 1) else 0) := by
              apply Finset.sum_congr rfl
              intro n _
              by_cases hcond : q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1)
              · have hme : Nat.ModEq l n r := (hcrt n).mp hcond
                simp [hcond, hme]
              · have hnme : ¬ Nat.ModEq l n r := fun h => hcond ((hcrt n).mpr h)
                simp [hcond, hnme]
            have hnorm_sum :
                ‖Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                  if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0)‖ ≤ E := by
              rw [hsum_eq]
              exact hbilin β hβ_lo hβ_hi l hl_pos hl_le r hr_lt f g hf_mult hg_mult hf_prime
            rw [norm_mul, norm_mul]
            calc
              ‖(ArithmeticFunction.moebius a1 : ℂ)‖ * ‖(ArithmeticFunction.moebius a2 : ℂ)‖ *
                  ‖Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                    if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0)‖
                  ≤ (1 * 1) * E := by
                    have h12 : ‖(ArithmeticFunction.moebius a1 : ℂ)‖ *
                        ‖(ArithmeticFunction.moebius a2 : ℂ)‖ ≤ 1 * 1 :=
                      mul_le_mul
                        (EpsMarkedSmoothPairUnsmoothingAux.norm_moebius_le_one a1)
                        (EpsMarkedSmoothPairUnsmoothingAux.norm_moebius_le_one a2)
                        (norm_nonneg _) zero_le_one
                    exact mul_le_mul h12 hnorm_sum (norm_nonneg _) (by norm_num)
              _ = E := by ring
          calc
            ‖Finset.sum q.1.divisors (fun a1 =>
                Finset.sum q.2.divisors (fun a2 =>
                  (ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                    Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                      if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0)))‖
                ≤ Finset.sum q.1.divisors (fun a1 =>
                    Finset.sum q.2.divisors (fun a2 =>
                      ‖(ArithmeticFunction.moebius a1 : ℂ) * (ArithmeticFunction.moebius a2 : ℂ) *
                        Finset.sum (Finset.Ico N (2 * N)) (fun n =>
                          if q.1 * a1 ∣ n ∧ q.2 * a2 ∣ (n + 1) then f n * g (n + 1) else 0)‖)) := by
                  exact (norm_sum_le _ _).trans
                    (Finset.sum_le_sum (fun a1 _ => norm_sum_le _ _))
            _ ≤ Finset.sum q.1.divisors (fun _ => Finset.sum q.2.divisors (fun _ => E)) := by
                  exact Finset.sum_le_sum (fun a1 ha1 =>
                    Finset.sum_le_sum (fun a2 ha2 => hterm_le a1 ha1 a2 ha2))
            _ = (q.1.divisors.card : ℝ) * (q.2.divisors.card : ℝ) * E := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            _ ≤ H * H * E := by
                  have hhh : (q.1.divisors.card : ℝ) * (q.2.divisors.card : ℝ) ≤ H * H :=
                    mul_le_mul hq1_div hq2_div (Nat.cast_nonneg _) (by linarith)
                  exact mul_le_mul_of_nonneg_right hhh hE
            _ = H ^ 2 * E := by ring
        rw [norm_mul, norm_mul, he_eq, EpsMarkedSmoothPairUnsmoothingAux.norm_ePhase, mul_one]
        calc
          ‖1 - η (R * α)‖ *
              ‖Finset.sum (Finset.Ico N (2 * N))
                (fun n => if j n = q then EpsMarkedSmoothPairUnsmoothingAux.ePhase α (D n) else 0)‖
              ≤ C * (H ^ 2 * E) :=
                mul_le_mul (hη_bound (R * α)) hSq_bound (norm_nonneg _) hC
          _ = C * H ^ 2 * E := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(1 / 2 : ℝ) - (-(1 / 2) : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hint_le
    exact hint_le
  rw [hswap]
  calc
    ‖Finset.sum S (fun q =>
        Finset.sum (Finset.Ico N (2 * N)) (fun n =>
          if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0))‖
        ≤ Finset.sum S (fun q =>
            ‖Finset.sum (Finset.Ico N (2 * N)) (fun n =>
              if j n = q then (if D n - t q = 0 then (1 : ℂ) else 0) - K (D n - t q) else 0)‖) :=
          norm_sum_le _ _
    _ ≤ Finset.sum S (fun _ => C * H ^ 2 * E) := Finset.sum_le_sum hper_q
    _ = (S.card : ℝ) * (C * H ^ 2 * E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * (S.card : ℝ) * H ^ 2 * E := by ring
