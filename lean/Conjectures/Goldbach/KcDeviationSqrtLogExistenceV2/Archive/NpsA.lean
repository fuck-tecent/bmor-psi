import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.SqCount
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.VmPart2

/- From KcDeviationWindowPowerManyPairs.NpsA by caciniep, revision 9b400f1bb. -/

namespace KcNPS

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase primeSum kernel unitMean coefficient)

/-- Prime weight: log p on primes. -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Twin-prime local factor. -/
noncomputable def twin (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1

/-- Twin-prime constant. -/
noncomputable def C2 : ℝ := ∏' p : ℕ, twin p

/-- Goldbach singular series. -/
noncomputable def S (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- Distance to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- alpha lies on a major arc of level Q and width tau. -/
def onArcs (Q : ℕ) (τ α : ℝ) : Prop :=
  ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    dZ (α - (a : ℝ) / q) ≤ τ

/-- Generic major-arc model: on the arc around a/q, unitMean q a * f (alpha - a/q). -/
noncomputable def arcSum (Q : ℕ) (τ α : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    if dZ (α - (a : ℝ) / q) ≤ τ then unitMean q a * f (α - (a : ℝ) / q) else 0

/-- Truncated singular series (library coefficients mu^2 c_q(n) / phi(q)^2). -/
noncomputable def Tr (Q n : ℕ) : ℂ := ∑ q ∈ Finset.Icc 1 Q, coefficient q n

/-- Dual polynomial of a set of primes r (targets M - 2 r^d). -/
noncomputable def Kfun (M d : ℕ) (B : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ B, phase (-(((M - 2 * r ^ d : ℕ) : ℝ) * α))

theorem coef_phase_cont (r : ℝ) : Continuous (fun α : ℝ => phase (r * α)) := by
  unfold phase
  fun_prop

theorem coef_int (j : ℤ) :
    (∫ α in (0:ℝ)..1, phase ((j : ℝ) * α)) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    simp [phase]
  · have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    have hc : (2 * (Real.pi : ℂ) * j * Complex.I) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hj', Complex.I_ne_zero]
    have e : ∀ α : ℝ, phase ((j : ℝ) * α) =
        Complex.exp ((2 * (Real.pi : ℂ) * j * Complex.I) * α) := by
      intro α
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * j * Complex.I * ((1:ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    rw [h1]
    simp

theorem arcsplit_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem arcsplit_phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem arcsplit_phase_add_int (x : ℝ) (k : ℤ) : phase (x + k) = phase x := by
  rw [arcsplit_phase_add, arcsplit_phase_int, mul_one]

theorem arcsplit_dZ_le (x : ℝ) (z : ℤ) : dZ x ≤ |x - z| := round_le x z

theorem arcsplit_dZ_add_int (x : ℝ) (k : ℤ) : dZ (x + k) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem arcsplit_dZ_neg (x : ℝ) : dZ (-x) = dZ x := by
  apply le_antisymm
  · refine (arcsplit_dZ_le (-x) (-round x)).trans_eq ?_
    unfold dZ
    push_cast
    rw [← abs_neg]
    congr 1
    ring
  · refine (arcsplit_dZ_le x (-round (-x))).trans_eq ?_
    unfold dZ
    push_cast
    rw [← abs_neg]
    congr 1
    ring

theorem arcsplit_dZ_small {x τ : ℝ} (hτ : τ < 1/2) (hx : |x| ≤ 1/2) (h : dZ x ≤ τ) :
    |x| ≤ τ := by
  unfold dZ at h
  by_cases hr : round x = 0
  · rw [hr] at h
    simpa using h
  · exfalso
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs hr
      exact_mod_cast this
    have h2 : |(round x : ℝ)| ≤ |x - round x| + |x| := by
      calc |(round x : ℝ)| = |x - (x - round x)| := by ring_nf
        _ ≤ |x| + |x - round x| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith

theorem arcsplit_dZ_meas : Measurable dZ := by
  have hr : (fun x : ℝ => ((round x : ℤ) : ℝ)) = fun x => ((⌊x + 1/2⌋ : ℤ) : ℝ) := by
    funext x
    rw [round_eq]
  have hm : Measurable (fun x : ℝ => ((round x : ℤ) : ℝ)) := by
    rw [hr]
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add_const _))
  exact continuous_abs.measurable.comp (measurable_id.sub hm)

theorem kern_harmonic (k : ℤ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), phase ((k:ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    norm_num [phase]
  rw [ite_eq_right hk]
  let c : ℂ := k * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero hk' (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hv (t : ℝ) : phase ((k:ℝ)*t) = Complex.exp (c*t) := by
    unfold phase c
    push_cast
    congr 1
    ring
  simp_rw [hv]
  rw [integral_exp_mul_complex hc]
  have he : Complex.exp (c*((1/2:ℝ):ℂ)) = Complex.exp (c*((-(1/2:ℝ)):ℂ)) := by
    calc
      _ = Complex.exp (c*((-(1/2:ℝ)):ℂ)+c) := by congr 1; push_cast; ring
      _ = _ := by rw [Complex.exp_add, show Complex.exp c = 1 from
        Complex.exp_int_mul_two_pi_mul_I k, mul_one]
  rw [he, Complex.ofReal_neg, sub_self, zero_div]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem singtrunc_coef_nsf {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc in
theorem singtrunc_coef_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((GoldbachDensity.localProduct n s : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one, GoldbachDensity.localProduct]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    have hloc : localCoefficient p n = GoldbachDensity.localTerm n p := by
      unfold localCoefficient GoldbachDensity.localTerm
      split_ifs <;> ring
    rw [Finset.prod_insert hp, coefficient_mul hprime.pos
      (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', GoldbachDensity.localProduct, GoldbachDensity.localProduct,
      Finset.prod_insert hp, hloc, Complex.ofReal_mul]

theorem singtrunc_Tr_eq (Q n : ℕ) :
    KcNPS.Tr Q n = ((GoldbachDensity.truncatedSingular n Q : ℝ) : ℂ) := by
  classical
  unfold KcNPS.Tr GoldbachDensity.truncatedSingular
  push_cast
  have hprime {t : Finset ℕ} (ht : t ∈ (GoldbachDensity.primesThrough Q).powerset) :
      ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos, ?_⟩
    by_contra hc
    exact hnz (by rw [if_neg (show ¬ GoldbachDensity.modulusOf t ≤ Q from hc), Complex.ofReal_zero])
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (singtrunc_coef_nsf n hq'.1 hh)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ (GoldbachDensity.primesThrough Q).powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hc := singtrunc_coef_prod n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    refine ⟨q.primeFactors, hsub, ?_, hprod⟩
    have hm : GoldbachDensity.modulusOf q.primeFactors ≤ Q := by
      simpa [GoldbachDensity.modulusOf, hprod] using hq'.2
    rw [if_pos hm, ← hc]
    exact hnz
  · intro t ht hnz
    have hm : GoldbachDensity.modulusOf t ≤ Q := by
      by_contra hc
      exact hnz (by rw [if_neg hc, Complex.ofReal_zero])
    rw [if_pos hm, singtrunc_coef_prod n t (hprime ht)]

theorem majorP_unique {Q q a r b : ℕ} {τ α : ℝ} (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (haq : a < q) (hac : a.Coprime q)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hbr : b < r) (hbc : b.Coprime r)
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) (h2 : dZ (α - (b : ℝ) / r) ≤ τ) : q = r ∧ a = b := by
  unfold dZ at h1 h2
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have hrp : (0:ℝ) < r := by exact_mod_cast hr
  have hqr : (q:ℝ) * r ≤ (Q:ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hqQ) (by exact_mod_cast hrQ) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  generalize hk1 : round (α - (a : ℝ) / q) = k1 at h1
  generalize hk2 : round (α - (b : ℝ) / r) = k2 at h2
  have hτ : 0 ≤ τ := le_trans (abs_nonneg _) h1
  let z : ℤ := (a:ℤ) * r - (b:ℤ) * q - (k2 - k1) * ((q:ℤ) * r)
  have hid : (z:ℝ) = ((α - (b:ℝ) / r - k2) - (α - (a:ℝ) / q - k1)) * ((q:ℝ) * r) := by
    simp only [z]; push_cast; field_simp; ring
  have hz : |(z:ℝ)| < 1 := by
    rw [hid, abs_mul, abs_of_pos (mul_pos hqp hrp)]
    have hd : |(α - (b:ℝ) / r - k2) - (α - (a:ℝ) / q - k1)| ≤ 2 * τ := by
      have := abs_sub (α - (b:ℝ) / r - k2) (α - (a:ℝ) / q - k1)
      linarith
    calc _ ≤ 2 * τ * (Q:ℝ) ^ 2 := mul_le_mul hd hqr (by positivity) (by positivity)
      _ < 1 := hsep
  have hz0 : z = 0 := by
    have hh : |z| < 1 := by exact_mod_cast hz
    rw [abs_lt] at hh; omega
  have e : (a:ℤ) * r - (b:ℤ) * q = (k2 - k1) * ((q:ℤ) * r) := by
    have : z = 0 := hz0
    simp only [z] at this; linarith
  have hK : k2 - k1 = 0 := by
    have ha' : (a:ℤ) < q := by exact_mod_cast haq
    have hb' : (b:ℤ) < r := by exact_mod_cast hbr
    have hq' : (0:ℤ) < q := by exact_mod_cast hq
    have hr' : (0:ℤ) < r := by exact_mod_cast hr
    have ha0 : (0:ℤ) ≤ a := by positivity
    have hb0 : (0:ℤ) ≤ b := by positivity
    rcases lt_trichotomy (k2 - k1) 0 with hlt | heq | hgt
    · have : k2 - k1 ≤ -1 := by omega
      nlinarith [mul_pos hq' hr']
    · exact heq
    · have : 1 ≤ k2 - k1 := by omega
      nlinarith [mul_pos hq' hr']
  rw [hK, zero_mul] at e
  have hcross : a * r = b * q := by
    have : (a:ℤ) * r = (b:ℤ) * q := by linarith
    exact_mod_cast this
  have hqr' : q ∣ r := hac.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q b)
  have hrq' : r ∣ q := hbc.symm.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr' hrq'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq hcross⟩

theorem majorP_arcSum_single {Q q a : ℕ} {τ α : ℝ} (f : ℝ → ℂ) (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (haq : a < q) (hac : a.Coprime q)
    (h1 : dZ (α - (a : ℝ) / q) ≤ τ) :
    arcSum Q τ α f = unitMean q a * f (α - (a : ℝ) / q) := by
  unfold arcSum
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single a]
    · rw [if_pos h1]
    · intro b hb hba
      obtain ⟨hbl, hbc⟩ := Finset.mem_filter.mp hb
      rw [if_neg]
      intro h2
      exact hba (majorP_unique hsep hq hqQ haq hac hq hqQ (Finset.mem_range.mp hbl) hbc h1 h2).2.symm
    · intro ha
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haq, hac⟩) ha
  · intro r hr hrq
    obtain ⟨hr1, hrQ⟩ := Finset.mem_Icc.mp hr
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨hbl, hbc⟩ := Finset.mem_filter.mp hb
    rw [if_neg]
    intro h2
    exact hrq (majorP_unique hsep hq hqQ haq hac hr1 hrQ (Finset.mem_range.mp hbl) hbc h1 h2).1.symm
  · intro hq'
    exact absurd (Finset.mem_Icc.mpr ⟨hq, hqQ⟩) hq'

theorem majorQ_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem majorQ_phase_int (j : ℤ) : phase (j : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

theorem majorQ_phase_shift (m : ℕ) (x : ℝ) (j : ℤ) :
    phase ((m : ℝ) * (x + j)) = phase ((m : ℝ) * x) := by
  rw [mul_add, majorQ_phase_add,
    show (m : ℝ) * (j : ℝ) = (((m : ℤ) * j : ℤ) : ℝ) by push_cast; ring, majorQ_phase_int, mul_one]

end KcNPS
