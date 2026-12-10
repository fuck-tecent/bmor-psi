import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

namespace OneSidedOscBridge
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset

def sincR (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

def wR (x : ℝ) : ℝ := Real.exp (20 * (1 - x)) * (sincR x) ^ 2

def wC (x : ℝ) : ℂ := ((wR x : ℝ) : ℂ)

def WC (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin wC (s + t + 1)

def lineC (η y : ℝ) : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I

lemma lineC_re (η y : ℝ) : (lineC η y).re = 1 / 2 + η := by
  simp [lineC, Complex.mul_re]

lemma lineC_im (η y : ℝ) : (lineC η y).im = y := by
  simp [lineC, Complex.mul_im]

/-! ### Core definitions -/

def ΔR (q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℝ) else 0

def ΔC (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

def PC (q : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0

def HQ (q : ℕ) : ℝ := 30 * Real.log (2 * (q : ℝ)) + 60

def C0 : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def SS (N : ℕ) : ℝ :=
  2 * C0 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def FF (u : ℝ) : ℝ := (Real.pi / 8) * u ^ 2 * wR u

def weightR (N : ℕ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) / N * ((p.2 : ℝ) / N)) * wR (((p.1 : ℝ) + (p.2 : ℝ)) / N) *
    ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2

def massR (N : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (N + 1),
    (Real.sqrt (m : ℝ) * ArithmeticFunction.vonMangoldt m) *
      (Real.sqrt ((N - m : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (N - m))) / (N : ℝ) ^ 2

def reflA (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2

def reflB (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

def reflE (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, reflB p z) *
    (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then reflA p z else 1)

def reflG (s t : ℂ) : ℂ :=
  let z := s + t - 1
  let R := Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    (Complex.Gamma s * Complex.Gamma t * (s + t))
  (Real.pi : ℂ) * R * (riemannZeta z * riemannZeta (1 + z) / z) *
    ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
    mellin wC (s + t + 1)

def reflS (N : ℕ) (z : ℂ) : ℂ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ΔC q * (q : ℂ) ^ (-z) * reflE q z

def reflF (N : ℕ) (d : ℝ) (p : ℝ × ℝ) : ℂ :=
  let s := (((1 + d) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I
  let t := (((1 + d) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
  let z := s + t - 1
  (N : ℂ) ^ z * reflS N z * reflG s t

/-! ### Section 1: Elementary arithmetic and algebraic identities -/

lemma lineC_eq_half (η y : ℝ) :
    lineC η y = (((1 + 2 * η) / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  unfold lineC
  congr 1
  norm_cast
  ring

lemma ΔR_cast (q : ℕ) : (ΔR q : ℂ) = ΔC q := by
  unfold ΔR ΔC
  split_ifs <;> push_cast <;> rfl

lemma delta_eq_parity_sub (q : ℕ) [NeZero q] :
    ΔC q = (GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ) := by
  rw [← GouDelta.delta_eq_parity q, GouDelta.moebius_formula q (NeZero.pos q)]
  have hq0 : q ≠ 0 := NeZero.ne q
  let f : ℕ × ℕ → ℂ := fun x =>
    (ArithmeticFunction.moebius x.1 : ℂ) * (if x.2 ∣ 2 then (x.2.totient : ℂ) else 0)
  change ΔC q = ∑ x ∈ q.divisorsAntidiagonal, f x
  have hsub :
      (∑ x ∈ q.divisorsAntidiagonal, f x) =
        ∑ x ∈ q.divisorsAntidiagonal.filter (fun x => x.2 ∣ 2), f x := by
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hx
    by_contra h
    exact hx (by simp [f, h])
  rw [hsub]
  by_cases h2 : 2 ∣ q
  · have hset :
        q.divisorsAntidiagonal.filter (fun x => x.2 ∣ 2) = {(q, 1), (q / 2, 2)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, _⟩, hb2⟩
        have hbpos : 0 < b := by
          by_contra hb0
          have hb0' : b = 0 := by omega
          rw [hb0', mul_zero] at hab
          exact hq0 hab.symm
        have hble : b ≤ 2 := Nat.le_of_dvd (by decide) hb2
        have hb12 : b = 1 ∨ b = 2 := by omega
        rcases hb12 with rfl | rfl
        · left; exact ⟨by omega, rfl⟩
        · right; exact ⟨by omega, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨mul_one _, hq0⟩, one_dvd 2⟩
        · exact ⟨⟨Nat.div_mul_cancel h2, hq0⟩, dvd_rfl⟩
    have hne : (q, 1) ≠ (q / 2, 2) := by
      intro h; have := congrArg Prod.snd h; omega
    rw [hset, Finset.sum_pair hne]
    simp [f, ΔC, h2]
  · have hset : q.divisorsAntidiagonal.filter (fun x => x.2 ∣ 2) = {(q, 1)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hab, _⟩, hb2⟩
        have hbpos : 0 < b := by
          by_contra hb0
          have hb0' : b = 0 := by omega
          rw [hb0', mul_zero] at hab
          exact hq0 hab.symm
        have hble : b ≤ 2 := Nat.le_of_dvd (by decide) hb2
        have hb12 : b = 1 ∨ b = 2 := by omega
        rcases hb12 with rfl | rfl
        · exact ⟨by omega, rfl⟩
        · exfalso; exact h2 ⟨a, by omega⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨mul_one _, hq0⟩, one_dvd 2⟩
    rw [hset, Finset.sum_singleton]
    simp [f, ΔC, h2]

lemma num_eq_Me (q : ℕ) [NeZero q] (e : ℕ) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.IsPrimitive ∧ χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card = GouMainAnalytic.Me q e := by
  unfold GouMainAnalytic.Me GouMainAnalytic.P
  congr 1
  ext χ
  simp [Finset.mem_filter]

lemma finiteEuler_one (q : ℕ) :
    GouReciprocalKernel.finiteEuler q 1 = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ)) := by
  unfold GouReciprocalKernel.finiteEuler
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.cpow_neg_one, one_div]

lemma K_eq_kernel (q : ℕ) (s t : ℂ) :
    GouMainAnalytic.Z q (2 - s - t) * GouMainAnalytic.Z q (s + t) *
      GouEulerStrip.A q (1 - t) (1 - s) s t /
      (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2 = GouReflectedKernel.kernel q s t := by
  unfold GouReflectedKernel.kernel
  rw [finiteEuler_one]

lemma K_main_eq_D (q : ℕ) (hq : 3 ≤ q) (z : ℂ) :
    ((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta z *
      (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
        (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2 else 1) *
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) = GouEulerKernel.D q z := by
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
  have hfe1 : GouReciprocalKernel.finiteEuler q 1 = (q.totient : ℂ) / (q : ℂ) := by
    rw [finiteEuler_one]
    have hprod_ne : (∏ p ∈ q.primeFactors, (p : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul : (q.totient : ℂ) * (∏ p ∈ q.primeFactors, (p : ℂ)) =
        (q : ℂ) * (∏ p ∈ q.primeFactors, ((p : ℂ) - 1)) := by
      have hnat := congrArg (fun n : ℕ => (n : ℂ)) (Nat.totient_mul_prod_primeFactors q)
      simp only [Nat.cast_mul, Nat.cast_prod] at hnat
      rw [hnat]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      exact Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
    have hdiv : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) =
        (∏ p ∈ q.primeFactors, ((p : ℂ) - 1)) / (∏ p ∈ q.primeFactors, (p : ℂ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    rw [hdiv, div_eq_div_iff hprod_ne hqC]
    linear_combination -hmul
  have hfe_sub : GouReciprocalKernel.finiteEuler q (1 - z) =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1)) := by
    unfold GouReciprocalKernel.finiteEuler
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show -(1 - z) = z - 1 by ring]
  unfold GouEulerKernel.D GouEulerKernel.FP GouEulerKernel.F
  rw [hfe1, hfe_sub]
  field_simp [hqC, hφC]

lemma invq_eq_invZetaQ (q : ℕ) (z : ℂ) :
    (if z = 1 then 0 else (GouMainAnalytic.Z q z)⁻¹) = GouReciprocalKernel.invZetaQ q z := by
  by_cases hz : z = 1 <;>
    simp [GouReciprocalKernel.invZetaQ, GouReciprocalKernel.invZeta,
      GouMainAnalytic.Z, hz, div_eq_mul_inv, mul_comm]

lemma SS_arith_eq (h : ℕ) (hh : 0 < h) (he : Even h) :
    2 * C0 * (∑ d ∈ (h / 2).divisors,
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) else 0) = SS h := by
  unfold SS
  congr 1
  obtain ⟨k, rfl⟩ := he
  have hk0 : 0 < k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  let S : Finset ℕ := (k + k).primeFactors.filter (fun p => 2 < p)
  have hS_eq : S = k.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, h2⟩
      have hdvd' : p ∣ 2 * k := by simpa [two_mul] using hdvd
      rcases hp.dvd_mul.mp hdvd' with h2p | hpk
      · have := Nat.le_of_dvd (by decide) h2p; omega
      · exact ⟨⟨hp, hpk, hk0.ne'⟩, h2⟩
    · rintro ⟨⟨hp, hpk, _⟩, h2⟩
      exact ⟨⟨hp, dvd_trans hpk ⟨2, by omega⟩, by omega⟩, h2⟩
  have hprod_expand :
      (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∑ t ∈ S.powerset, ∏ p ∈ t, (1 : ℝ) / ((p : ℝ) - 2) := by
    have hstep : (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ S, (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hstep, Finset.prod_one_add]
  rw [hprod_expand]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have htS : t ⊆ S := Finset.mem_powerset.mp ht
    rw [hS_eq] at htS
    have hprime : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (htS hp)).1
    have hgt2 : ∀ p ∈ t, 2 < p := fun p hp => (Finset.mem_filter.mp (htS hp)).2
    have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod hprime
    have hsq : Squarefree (∏ p ∈ t, p) := by
      have h := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
      rwa [hpf] at h
    have hodd : Odd (∏ p ∈ t, p) := by
      refine Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun p hp => ?_
      exact (hprime p hp).odd_of_ne_two (by have := hgt2 p hp; omega)
    have hdvd : (∏ p ∈ t, p) ∣ k := by
      have hsub : t ⊆ k.primeFactors := fun p hp => (Finset.mem_filter.mp (htS hp)).1
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd k)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hk0.ne'⟩, hodd, hsq⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht₂ hp)).1
    rw [← Nat.primeFactors_prod h1, ← Nat.primeFactors_prod h2, heq]
  · intro d hd
    obtain ⟨hdmem, hodd, hsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdk, _⟩ := Nat.mem_divisors.mp hdmem
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    rw [Finset.mem_powerset, hS_eq]
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hgt2 : 2 < p := by
      have h2le := hpr.two_le
      by_contra hle
      have hp2 : p = 2 := by omega
      rw [hp2] at hpd
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := hpd
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans hdk, hk0.ne'⟩, hgt2⟩
  · intro t ht
    have hprime : ∀ p ∈ t, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1
    rw [Nat.primeFactors_prod hprime]

lemma pole_budget (N : ℕ) (hN : 4000000000000000000 ≤ N) :
    20 * Real.exp 20 * (1 + Real.log (N : ℝ)) / (N.totient : ℝ) ≤ 1 / 128 := by
  have hNpos : 0 < N := by omega
  have hNR : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have hexp20 : Real.exp 20 ≤ (3 : ℝ) ^ 20 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 20
  have hlog : 1 + Real.log (N : ℝ) ≤ 161 * (N : ℝ) ^ (1 / 160 : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 160 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hln : Real.log (N : ℝ) ≤ 160 * (N : ℝ) ^ (1 / 160 : ℝ) := by
      have hpow : Real.log ((N : ℝ) ^ (1 / 160 : ℝ)) = (1 / 160 : ℝ) * Real.log (N : ℝ) :=
        Real.log_rpow hNR0 _
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNR0 (1 / 160 : ℝ))
      linarith
    linarith
  have htot : (N : ℝ) / (N.totient : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 160 : ℝ) :=
    SqrtPrincipalEndpoint.totient_bound hNpos
  have hpowN : (10 : ℝ) ^ (17 : ℕ) ≤ (N : ℝ) ^ (79 / 80 : ℝ) := by
    have h1 : ((10 : ℝ) ^ (17 : ℕ)) ^ (80 : ℕ) ≤ (N : ℝ) ^ (79 : ℕ) := by
      calc
        ((10 : ℝ) ^ (17 : ℕ)) ^ (80 : ℕ) = (10 : ℝ) ^ (1360 : ℕ) := by rw [← pow_mul]
        _ ≤ (10 : ℝ) ^ (1422 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((10 : ℝ) ^ (18 : ℕ)) ^ (79 : ℕ) := by rw [← pow_mul]
        _ ≤ (N : ℝ) ^ (79 : ℕ) := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
    have h2 : ((10 : ℝ) ^ (17 : ℕ)) ^ (80 : ℝ) ≤ (N : ℝ) ^ (79 : ℝ) := by
      have h80 : ((80 : ℕ) : ℝ) = (80 : ℝ) := by norm_num
      have h79 : ((79 : ℕ) : ℝ) = (79 : ℝ) := by norm_num
      rw [← h80, ← h79, Real.rpow_natCast, Real.rpow_natCast]
      exact h1
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2
      (by norm_num : (0 : ℝ) ≤ 1 / 80)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hNR0.le] at h3
    norm_num at h3 ⊢
    exact h3
  have hsplit : (N : ℝ) ^ (1 / 160 : ℝ) * (N : ℝ) ^ (1 / 160 : ℝ) / (N : ℝ) =
      1 / (N : ℝ) ^ (79 / 80 : ℝ) := by
    have h79pos : (0 : ℝ) < (N : ℝ) ^ (79 / 80 : ℝ) := Real.rpow_pos_of_pos hNR0 _
    rw [div_eq_div_iff hNR0.ne' h79pos.ne', one_mul]
    rw [← Real.rpow_add hNR0, ← Real.rpow_add hNR0]
    norm_num
  have hratio : 20 * Real.exp 20 * (1 + Real.log (N : ℝ)) / (N.totient : ℝ) =
      20 * Real.exp 20 * ((N : ℝ) / (N.totient : ℝ)) * ((1 + Real.log (N : ℝ)) / (N : ℝ)) := by
    field_simp [hNR0.ne', hφ0.ne']
  rw [hratio]
  calc
    20 * Real.exp 20 * ((N : ℝ) / (N.totient : ℝ)) * ((1 + Real.log (N : ℝ)) / (N : ℝ))
        ≤ 20 * (3 : ℝ) ^ 20 * (8 * (N : ℝ) ^ (1 / 160 : ℝ)) *
            (161 * (N : ℝ) ^ (1 / 160 : ℝ) / (N : ℝ)) := by
          have h1 : 0 ≤ 1 + Real.log (N : ℝ) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ N by linarith)
            linarith
          have h2 : 0 ≤ (N : ℝ) / (N.totient : ℝ) := div_nonneg hNR0.le hφ0.le
          have h3 : 0 ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := div_nonneg h1 hNR0.le
          gcongr
    _ = 25760 * (3 : ℝ) ^ 20 * ((N : ℝ) ^ (1 / 160 : ℝ) * (N : ℝ) ^ (1 / 160 : ℝ) / (N : ℝ)) := by
          ring
    _ = 25760 * (3 : ℝ) ^ 20 / (N : ℝ) ^ (79 / 80 : ℝ) := by
          rw [hsplit]; ring
    _ ≤ 25760 * (3 : ℝ) ^ 20 / (10 : ℝ) ^ (17 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpowN
    _ ≤ 1 / 128 := by norm_num

/-! ### Section 2: Bridge 1 — Primitive projection, coprime part, and induction excess -/

lemma coeff_one (m n : ℕ) : DeletedPrimeProjection.K 1 m n = 1 := by
  simp only [DeletedPrimeProjection.K, one_ne_zero, dite_false]
  have hp : ∀ χ : DirichletCharacter ℂ 1, χ.IsPrimitive := fun χ => by
    rw [Subsingleton.elim χ 1]
    exact DirichletCharacter.conductor_one
  simp only [hp, Finset.filter_true]
  rw [Fintype.sum_subsingleton _ (1 : DirichletCharacter ℂ 1)]
  have hunit : ∀ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x = 1 := fun x => by
    have hx : x = 1 := Subsingleton.elim x 1
    rw [hx, map_one]
  simp [hunit]

lemma coeff_two (m n : ℕ) : DeletedPrimeProjection.K 2 m n = 0 := by
  simp only [DeletedPrimeProjection.K, OfNat.ofNat_ne_zero, dite_false,
    GouPrincipal.prim_two_empty, Finset.sum_empty]

lemma strip_eq_of_coprime {N h : ℕ} (hN : 0 < N) (hcop : h.Coprime N) :
    DeletedPrimeProjection.strip N h = N := by
  unfold DeletedPrimeProjection.strip
  have hfilt : N.primeFactors.filter (fun p => ¬ p ∣ h) = N.primeFactors := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpN := Nat.dvd_of_mem_primeFactors hp
    intro hph
    have hdvd : p ∣ Nat.gcd h N := Nat.dvd_gcd hph hpN
    rw [hcop.gcd_eq_one] at hdvd
    exact hpr.not_dvd_one hdvd
  rw [hfilt]
  exact (Nat.prod_primeFactors_pow_factorization hN.ne').symm

lemma weightR_nonneg (N : ℕ) (p : ℕ × ℕ) : 0 ≤ weightR N p := by
  unfold weightR wR
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg

lemma wR_one : wR 1 = 1 := by
  simp [wR, sincR]

lemma wR_nat_eq_zero {k : ℕ} (hk : k ≠ 1) : wR (k : ℝ) = 0 := by
  unfold wR sincR
  have hkR : (k : ℝ) ≠ 1 := by exact_mod_cast hk
  rw [if_neg hkR]
  have hsin : Real.sin (Real.pi * ((k : ℝ) - 1)) = 0 := by
    by_cases hk0 : k = 0
    · subst hk0; simp [Real.sin_neg, Real.sin_pi]
    · have heq : Real.pi * ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) * Real.pi := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      rw [heq, Real.sin_nat_mul_pi]
  rw [hsin, zero_div]
  ring

lemma coprime_term_eq (N m n : ℕ) (hN : 0 < N) (hcop : (m * n).Coprime N) :
    weightR N (m, n) * (if DeletedPrimeProjection.strip N (m * n) ∣ m + n then
      ((DeletedPrimeProjection.strip N (m * n)).totient : ℝ) else 0) =
    if m + n = N then (N.totient : ℝ) * weightR N (m, n) else 0 := by
  rw [strip_eq_of_coprime hN hcop]
  by_cases hsum : m + n = N
  · rw [if_pos hsum, if_pos (by rw [hsum])]
    ring
  · rw [if_neg hsum]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk1 : k ≠ 1 := by
        intro hk1; subst hk1; omega
      have hdiv : ((m : ℝ) + (n : ℝ)) / (N : ℝ) = (k : ℝ) := by
        have hNR0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have hcast : ((m : ℝ) + (n : ℝ)) = (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rw [hcast, mul_div_cancel_left₀ _ hNR0]
      unfold weightR
      rw [hdiv, wR_nat_eq_zero hk1]
      ring
    · ring

lemma coprime_sum_le_mass (N : ℕ) (hN : 0 < N) :
    let copTerm := fun p : ℕ × ℕ =>
      if (p.1 * p.2).Coprime N ∧ p.1 + p.2 = N then (N.totient : ℝ) * weightR N p else 0
    Summable copTerm ∧ (∑' p : ℕ × ℕ, copTerm p) ≤ (N.totient : ℝ) * (N : ℝ) * massR N := by
  intro copTerm
  let S : Finset (ℕ × ℕ) := (Finset.range (N + 1)).image (fun m => (m, N - m))
  have hsupp : Function.support copTerm ⊆ (S : Set (ℕ × ℕ)) := by
    intro ⟨m, n⟩ hmn
    simp only [Function.mem_support, copTerm, ne_eq, ite_eq_right_iff, not_forall] at hmn
    obtain ⟨⟨_, hadd⟩, _⟩ := hmn
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_range]
    exact ⟨m, by omega, by ext <;> dsimp <;> omega⟩
  have hsum : Summable copTerm := summable_of_ne_finset_zero (s := S) fun p hp => by
    by_contra h
    exact hp (hsupp h)
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum (s := S) fun p hp => by by_contra h; exact hp (hsupp h)]
  have hinj : Set.InjOn (fun m : ℕ => (m, N - m)) (Finset.range (N + 1) : Set ℕ) := by
    intro a _ b _ hab
    exact congrArg Prod.fst hab
  rw [Finset.sum_image hinj]
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  calc
    (∑ m ∈ Finset.range (N + 1), copTerm (m, N - m))
        ≤ ∑ m ∈ Finset.range (N + 1), (N.totient : ℝ) * weightR N (m, N - m) := by
          refine Finset.sum_le_sum fun m _ => ?_
          dsimp only [copTerm]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (Nat.cast_nonneg _) (weightR_nonneg N _)
    _ = (N.totient : ℝ) * (N : ℝ) * massR N := by
          rw [← Finset.mul_sum]
          unfold massR
          have hterm : ∀ m ∈ Finset.range (N + 1),
              weightR N (m, N - m) =
                ((Real.sqrt (m : ℝ) * ArithmeticFunction.vonMangoldt m) *
                  (Real.sqrt ((N - m : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt (N - m))) / (N : ℝ) := by
            intro m hm
            have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hadd : ((m : ℝ) + ((N - m : ℕ) : ℝ)) / (N : ℝ) = 1 := by
              rw [Nat.cast_sub hmN, add_sub_cancel, div_self hNR0.ne']
            unfold weightR
            rw [hadd, wR_one]
            have hsq : Real.sqrt ((m : ℝ) / (N : ℝ) * (((N - m : ℕ) : ℝ) / (N : ℝ))) =
                Real.sqrt (m : ℝ) * Real.sqrt ((N - m : ℕ) : ℝ) / (N : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_div (Nat.cast_nonneg _),
                Real.sqrt_div (Nat.cast_nonneg _)]
              have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
                Real.mul_self_sqrt hNR0.le
              field_simp
              rw [Real.sq_sqrt hNR0.le]
              ring
            rw [hsq]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
          field_simp [hNR0.ne']


/-! ### Section 5: Bridge 3 — Reflected parity algebraic identity -/

lemma sumX_eq (q : ℕ) [NeZero q] (s t : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (ht0 : 0 < t.re) (ht1 : t.re < 1) :
    GouWeightedDecay.sumX q s t =
      (q : ℂ) ^ (-(s + t - 1)) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (s - t) / 2) := by
  have ha : 0 < (1 - t).re := by simp; linarith
  have ha1 : (1 - t).re < 1 := by simp; linarith
  have hb : 0 < (1 - s).re := by simp; linarith
  have hb1 : (1 - s).re < 1 := by simp; linarith
  have h0 := GouMainParity.h_eq_reflected_X q 0 (1 - t) (1 - s) ha ha1 hb hb1
  have h1 := GouMainParity.h_eq_reflected_X q 1 (1 - t) (1 - s) ha ha1 hb hb1
  simp only [sub_sub_cancel] at h0 h1
  unfold GouWeightedDecay.sumX
  rw [← h0, ← h1, GouParityRecovery.parity_numerator (1 - t) (1 - s) ha hb]
  rw [show (1 - t) + (1 - s) - 1 = -(s + t - 1) by ring,
    show (1 - t) - (1 - s) = s - t by ring]

lemma euler_reflected_eq (q : ℕ) (s t : ℂ) :
    GouReflectedKernel.kernel q s t =
      riemannZeta (1 - (s + t - 1)) * riemannZeta (1 + (s + t - 1)) * reflE q (s + t - 1) := by
  set z : ℂ := s + t - 1
  have h2st : 2 - s - t = 1 - z := by dsimp [z]; ring
  have hst : s + t = 1 + z := by dsimp [z]; ring
  unfold GouReflectedKernel.kernel GouMainAnalytic.Z reflE reflB reflA
  rw [h2st, hst, finiteEuler_one]
  have hfin :
      (GouReciprocalKernel.finiteEuler q (1 - z) * GouReciprocalKernel.finiteEuler q (1 + z)) /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2 =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) /
        (1 - 1 / (p : ℂ)) ^ 2 := by
    unfold GouReciprocalKernel.finiteEuler
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show -(1 - z) = -1 + z by ring, show -(1 + z) = -1 - z by ring]
  have hA :
      GouEulerStrip.A q (1 - t) (1 - s) s t =
        ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
          1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1 := by
    unfold GouEulerStrip.A GouEulerStrip.factor
    refine tprod_congr fun p => ?_
    split_ifs with hp
    · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have hp1 : (p : ℂ) - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
        linarith
      have hpinv : 1 - (p : ℂ)⁻¹ ≠ 0 := by
        intro h
        have : ((p : ℂ) - 1) / (p : ℂ) = 0 := by
          have : 1 - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / (p : ℂ) := by field_simp [hp0]
          rw [← this, h]
        exact hp1 ((div_eq_zero_iff.mp this).resolve_right hp0)
      have e1 : -s - t = -1 - z := by dsimp [z]; ring
      have e2 : -(1 - t) - t = (-1 : ℂ) := by ring
      have e3 : -(1 - s) - s = (-1 : ℂ) := by ring
      have hpz : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
        rw [show (-1 - z : ℂ) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ hp0,
          Complex.cpow_neg_one]
      rw [e1, e2, e3, Complex.cpow_neg_one, hpz]
      field_simp [hp0, hp1, hpinv]
      ring
    · rfl
  rw [hA]
  calc
    riemannZeta (1 - z) * GouReciprocalKernel.finiteEuler q (1 - z) *
        (riemannZeta (1 + z) * GouReciprocalKernel.finiteEuler q (1 + z)) *
        (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
          1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1) /
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2
        = riemannZeta (1 - z) * riemannZeta (1 + z) *
            ((GouReciprocalKernel.finiteEuler q (1 - z) * GouReciprocalKernel.finiteEuler q (1 + z)) /
              (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ))) ^ 2 *
              (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
                1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2 else 1)) := by ring
    _ = _ := by rw [hfin]

lemma trig_prod_eq (s t : ℂ) :
    2 * Complex.cos ((Real.pi : ℂ) * (s - t) / 2) *
      Complex.cos ((Real.pi : ℂ) * (s + t - 1) / 2) =
    Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t) := by
  let A : ℂ := (Real.pi : ℂ) * (s - t) / 2
  let B : ℂ := (Real.pi : ℂ) * (s + t - 1) / 2
  have h1 : Complex.cos (A + B) = Complex.sin ((Real.pi : ℂ) * s) := by
    have he : A + B = (Real.pi : ℂ) * s - (Real.pi : ℂ) / 2 := by dsimp [A, B]; ring
    rw [he, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have h2 : Complex.cos (A - B) = Complex.sin ((Real.pi : ℂ) * t) := by
    have he : A - B = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * t := by dsimp [A, B]; ring
    rw [he, Complex.cos_sub, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [← h1, ← h2, Complex.cos_add, Complex.cos_sub]
  ring

lemma deltaMain_eq_refl (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    WC s t * GouWeightedDecay.deltaMain q s t =
      ΔC q * (q : ℂ) ^ (-(s + t - 1)) * reflE q (s + t - 1) * reflG s t := by
  set z : ℂ := s + t - 1
  have hz0 : 0 < z.re := by dsimp [z]; simp [hs, ht]; linarith
  have hz1 : z.re < 1 := by dsimp [z]; simp [hs, ht]; linarith
  have hs0 : 0 < s.re := by linarith
  have hs1 : s.re < 1 := by linarith
  have ht0 : 0 < t.re := by linarith
  have ht1 : t.re < 1 := by linarith
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz_ne : z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hz_ne1 : z ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hzn : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hst_ne : s + t ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hs, ht] at this; linarith
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hGt : Complex.Gamma t ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht0
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz0
  have hG1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG1t : Complex.Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsins : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h
    have hr := Complex.Gamma_mul_Gamma_one_sub s
    rw [h, div_zero] at hr
    exact (mul_ne_zero hGs hG1s) hr
  have hsint : Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := by
    intro h
    have hr := Complex.Gamma_mul_Gamma_one_sub t
    rw [h, div_zero] at hr
    exact (mul_ne_zero hGt hG1t) hr
  have href_s : Complex.Gamma (1 - s) = (Real.pi : ℂ) / (Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * s)) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub s
    field_simp [hGs, hsins] at hr ⊢
    linear_combination hr
  have href_t : Complex.Gamma (1 - t) = (Real.pi : ℂ) / (Complex.Gamma t * Complex.sin ((Real.pi : ℂ) * t)) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub t
    field_simp [hGt, hsint] at hr ⊢
    linear_combination hr
  have hGstp1 : Complex.Gamma (s + t + 1) = (s + t) * z * Complex.Gamma z := by
    rw [show s + t + 1 = (s + t) + 1 by ring, Complex.Gamma_add_one (s + t) hst_ne,
      show s + t = z + 1 by dsimp [z]; ring, Complex.Gamma_add_one z hz_ne]
    ring
  have hzeta : riemannZeta (1 - z) =
      Complex.Gammaℂ z * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z := by
    rw [riemannZeta_one_sub hzn hz_ne1, Complex.Gammaℂ_def]
  unfold GouWeightedDecay.deltaMain
  rw [← delta_eq_parity_sub q, sumX_eq q s t hs0 hs1 ht0 ht1, euler_reflected_eq q s t]
  change WC s t * (ΔC q / 2 *
    ((q : ℂ) ^ (-z) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
      Complex.cos ((Real.pi : ℂ) * (s - t) / 2)) *
    (riemannZeta (1 - z) * riemannZeta (1 + z) * reflE q z)) = _
  rw [hzeta]
  have htriple := GouArchimedeanKernel.gammaC_triple (1 - t) (1 - s) z (by dsimp [z]; ring)
  have htrig := trig_prod_eq s t
  change 2 * Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2) =
    Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t) at htrig
  unfold WC reflG
  change (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / Complex.Gamma (s + t + 1) *
      mellin wC (s + t + 1)) * _ =
    ΔC q * (q : ℂ) ^ (-z) * reflE q z *
      ((Real.pi : ℂ) *
        (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
          (Complex.Gamma s * Complex.Gamma t * (s + t))) *
        (riemannZeta z * riemannZeta (1 + z) / z) *
        ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) *
        mellin wC (s + t + 1))
  rw [hGstp1]
  have hcore :
      (Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) * Complex.Gammaℂ z) *
        (Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) / 2 =
      (Real.pi : ℂ) * Complex.Gamma z / (Complex.Gamma s * Complex.Gamma t) *
        ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹) := by
    rw [htriple, href_s, href_t]
    have hcos : Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2) =
        (Complex.sin ((Real.pi : ℂ) * s) + Complex.sin ((Real.pi : ℂ) * t)) / 2 := by
      linear_combination htrig / 2
    rw [hcos]
    field_simp [hπ, hGs, hGt, hsins, hsint]
    ring
  calc
    (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
        mellin wC (s + t + 1)) *
      (ΔC q / 2 *
        ((q : ℂ) ^ (-z) * Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) *
          Complex.cos ((Real.pi : ℂ) * (s - t) / 2)) *
        (Complex.Gammaℂ z * Complex.cos ((Real.pi : ℂ) * z / 2) * riemannZeta z *
          riemannZeta (1 + z) * reflE q z))
        = (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
            mellin wC (s + t + 1)) *
          (ΔC q * (q : ℂ) ^ (-z) * reflE q z * riemannZeta z * riemannZeta (1 + z)) *
          ((Complex.Gammaℂ (1 - t) * Complex.Gammaℂ (1 - s) * Complex.Gammaℂ z) *
            (Complex.cos ((Real.pi : ℂ) * (s - t) / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) / 2) := by
          ring
    _ = (Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) / ((s + t) * z * Complex.Gamma z) *
            mellin wC (s + t + 1)) *
          (ΔC q * (q : ℂ) ^ (-z) * reflE q z * riemannZeta z * riemannZeta (1 + z)) *
          ((Real.pi : ℂ) * Complex.Gamma z / (Complex.Gamma s * Complex.Gamma t) *
            ((Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹)) := by
          rw [hcore]
    _ = _ := by
          field_simp [hGs, hGt, hGz, hst_ne, hz_ne]

lemma sum_deltaMain_eq_reflF (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (p : ℝ × ℝ) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
      if hq : q = 0 then (0 : ℂ) else
        letI : NeZero q := ⟨hq⟩
        (N : ℂ) ^ (lineC η p.1 + lineC η p.2) *
          WC (lineC η p.1) (lineC η p.2) * GouWeightedDecay.deltaMain q (lineC η p.1) (lineC η p.2)) =
    (N : ℂ) * reflF N (2 * η) p := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set s : ℂ := lineC η p.1
  set t : ℂ := lineC η p.2
  set z : ℂ := s + t - 1
  have hpow : (N : ℂ) ^ (s + t) = (N : ℂ) * (N : ℂ) ^ z := by
    rw [show s + t = 1 + z by dsimp [z]; ring, Complex.cpow_add _ _ hN0, Complex.cpow_one]
  unfold reflF reflS
  rw [← lineC_eq_half η p.1, ← lineC_eq_half η p.2]
  change _ = (N : ℂ) * ((N : ℂ) ^ z *
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), ΔC q * (q : ℂ) ^ (-z) * reflE q z) * reflG s t)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2
  have hq0 : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq0⟩
  rw [dif_neg hq0, mul_assoc, deltaMain_eq_refl q hη hη1 s t (lineC_re η p.1) (lineC_re η p.2), hpow]
  ring

/-! ### Section 6: Integrability helpers and Bridge 4 (Main Barnes reduction) -/

lemma integrable_pow_mul {N : ℕ} (hN : 0 < N) {η : ℝ} {f : ℝ × ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℝ × ℝ => (N : ℂ) ^ (lineC η p.1 + lineC η p.2) * f p) := by
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcont : Continuous (fun p : ℝ × ℝ => (N : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
    refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl hNR0)
    unfold lineC; fun_prop
  refine (hf.norm.const_mul ((N : ℝ) ^ (1 + 2 * η))).mono'
    (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
  have hre : (lineC η p.1 + lineC η p.2).re = 1 + 2 * η := by
    simp [lineC_re]; ring
  rw [hre]

lemma integrable_reflected_combo (q : ℕ) (hq : 3 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (m₀ m₁ : ℂ) :
    Integrable (fun p : ℝ × ℝ =>
      let s := lineC η p.1
      let t := lineC η p.2
      WC s t * (m₀ * GouMainAnalytic.X q 0 s * GouMainAnalytic.X q 0 t +
        m₁ * GouMainAnalytic.X q 1 s * GouMainAnalytic.X q 1 t) *
        GouReflectedKernel.kernel q s t) := by
  have href := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
    q hq η 0 hη hη1 le_rfl m₀ m₁).1
  refine href.congr (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← K_eq_kernel]
  rfl

lemma integrable_direct_q (q : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    Integrable (fun p : ℝ × ℝ =>
      WC (lineC η p.1) (lineC η p.2) * ΔC q * PC q (lineC η p.1 + lineC η p.2)) := by
  let C : ℝ := 16 * (Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) / η ^ 3
  have hdom : Integrable (fun p : ℝ × ℝ => C * BLogTail.product (5 / 4) 1 p) :=
    (BLogTail.product_integrable (by norm_num) (by norm_num)).const_mul C
  have hmeas_W : Continuous (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => lineC η p.1) := by unfold lineC; fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ => lineC η p.2) := by unfold lineC; fun_prop
    have hM : Continuous (fun p : ℝ × ℝ => mellin wC (lineC η p.1 + lineC η p.2 + 1)) := by
      have hw_eq : wC = GouSelectorTransform.weight := by
        funext x
        unfold wC wR sincR GouSelectorTransform.weight GouExactSelector.select
        by_cases hx : x = 1
        · simp [hx]
        · rw [if_neg hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
      rw [hw_eq]
      refine continuous_iff_continuousAt.mpr fun p => ?_
      have hre : 0 < (lineC η p.1 + lineC η p.2 + 1).re := by simp [lineC_re]; linarith
      exact (GouSelectorTransform.weight_mellin_diff hre).continuousAt.comp
        (f := fun q : ℝ × ℝ => lineC η q.1 + lineC η q.2 + 1)
        ((h1.add h2).add continuous_const).continuousAt
    have hG1 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.1 + 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          (h1.add continuous_const).continuousAt
    have hG2 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.2 + 1 / 2)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          (h2.add continuous_const).continuousAt
    have hG3 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (lineC η p.1 + lineC η p.2 + 1)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (GouGammaUniform.gamma_continuousAt (by simp [lineC_re]; linarith)).comp
          ((h1.add h2).add continuous_const).continuousAt
    unfold WC
    refine ((hG1.mul hG2).div hG3 fun p =>
      Complex.Gamma_ne_zero_of_re_pos (by simp [lineC_re]; linarith)).mul hM
  have hmeas_P : Continuous (fun p : ℝ × ℝ => PC q (lineC η p.1 + lineC η p.2)) := by
    let u : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)
    have hu_sum : Summable u := by
      have hbase : Summable (fun n : ℕ => (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
      refine hbase.of_nonneg_of_le (fun n => by dsimp [u]; split_ifs <;> positivity) (fun n => ?_)
      dsimp [u]; split_ifs
      · positivity
      · exact le_rfl
    refine continuous_tsum (fun n => ?_) hu_sum (fun n p => ?_)
    · by_cases hcop : n.Coprime q
      · simp_rw [ite_eq_left hcop]
        by_cases hn0 : n = 0
        · subst hn0; simp [ArithmeticFunction.map_zero]; exact continuous_const
        · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hcp : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
            refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl hnpos)
            unfold lineC; fun_prop
          exact continuous_const.div hcp fun p =>
            Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn0))
      · simp_rw [ite_eq_right hcop]; exact continuous_const
    · dsimp only [u]
      by_cases hn1 : n ≤ 1
      · rw [if_pos hn1]
        have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 := by
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> simp
        simp [hΛ0]
      · rw [if_neg hn1]
        split_ifs
        · have hn2 : 1 ≤ n := by omega
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hzre : (lineC η p.1 + lineC η p.2).re = 1 + 2 * η := by simp [lineC_re]; ring
          have hnrm : ‖(n : ℂ) ^ (lineC η p.1 + lineC η p.2)‖ = (n : ℝ) ^ (1 + 2 * η) := by
            simpa [Complex.ofReal_natCast, hzre] using
              Complex.norm_cpow_eq_rpow_re_of_pos hnpos (lineC η p.1 + lineC η p.2)
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnrm]
          have hlog : (Real.log (n : ℝ)) ^ 2 ≤ 2 * (n : ℝ) ^ η / η ^ 2 := by
            have hb := Real.pow_div_factorial_le_exp (η * Real.log (n : ℝ))
              (mul_nonneg hη.le (Real.log_nonneg hn1R)) 2
            norm_num [Nat.factorial] at hb
            rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) η,
              le_div_iff₀ (by positivity)]
            nlinarith only [hb]
          have hsq := (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
            ArithmeticFunction.vonMangoldt_le_log 2).trans hlog
          calc
            (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) ^ (1 + 2 * η)
                ≤ (2 * (n : ℝ) ^ η / η ^ 2) / (n : ℝ) ^ (1 + 2 * η) := by gcongr
            _ = (2 / η ^ 2) * ((n : ℝ) ^ η / (n : ℝ) ^ (1 + 2 * η)) := by ring
            _ = _ := by rw [← Real.rpow_sub hnpos]; congr 2; ring
        · rw [norm_zero]; positivity
  refine hdom.mono' ((hmeas_W.mul continuous_const).mul hmeas_P).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hW := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope (lineC η p.1) (lineC η p.2)
    (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
    (by rw [lineC_re]; linarith) (by rw [lineC_re]; linarith)
  change ‖WC (lineC η p.1) (lineC η p.2)‖ ≤ _ at hW
  have hre : -((lineC η p.1 + lineC η p.2).re + 1) = -2 - 2 * η := by simp [lineC_re]; ring
  rw [hre, Complex.add_im, lineC_im, lineC_im] at hW
  have hsq (x : ℝ) : Real.sqrt (1 + |x| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |x|) ≤
      2 * BLogTail.poly 1 |x| := by
    have h1 : Real.sqrt (1 + |x| ^ 2) ≤ 1 + |x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg x]
    have h2 : Real.sqrt (1 + 2 * Real.pi * |x|) ≤ 1 + 4 * |x| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (abs_nonneg x), sq_nonneg |x|]
    have h3 : (1 + |x|) * (1 + 4 * |x|) ≤ 2 * BLogTail.poly 1 |x| := by
      unfold BLogTail.poly; nlinarith [abs_nonneg x]
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans h3
  have hexp : Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) +
      Real.arctan (Real.pi / 10) * |p.1 + p.2|) ≤
      Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha : 0 ≤ Real.arctan (Real.pi / 10) := Real.arctan_nonneg.mpr (by positivity)
    have hθ := Real.arctan_le_self (show 0 ≤ Real.pi / 10 by positivity)
    have hd : (5 / 4 : ℝ) ≤ Real.pi / 2 - Real.arctan (Real.pi / 10) := by
      linarith [Real.pi_gt_d2]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le p.1 p.2)),
      mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))]
  have hW_le : ‖WC (lineC η p.1) (lineC η p.2)‖ ≤
      (Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) *
        (2 * BLogTail.poly 1 |p.1|) * (2 * BLogTail.poly 1 |p.2|) *
        (Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|)) := by
    have hamp : 0 < Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η) := by positivity
    refine hW.trans ?_
    have hP1 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.1)
    have hP2 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.2)
    have hstep1 := mul_le_mul_of_nonneg_left (hsq p.1) hamp.le
    have hstep2 := mul_le_mul hstep1 (hsq p.2) (by positivity) (by positivity)
    exact mul_le_mul hstep2 hexp (Real.exp_pos _).le (by positivity)
  have hδ : ‖ΔC q‖ ≤ 2 := SqrtDirectExterior.delta_bound q
  have hP : ‖PC q (lineC η p.1 + lineC η p.2)‖ ≤ 2 / η ^ 3 :=
    SqrtDirectExterior.series_bound hη q (by simp [lineC_re]; ring)
  rw [norm_mul, norm_mul]
  calc
    ‖WC (lineC η p.1) (lineC η p.2)‖ * ‖ΔC q‖ * ‖PC q (lineC η p.1 + lineC η p.2)‖
        ≤ ((Real.exp 20 * (20 : ℝ) ^ (-2 - 2 * η)) *
            (2 * BLogTail.poly 1 |p.1|) * (2 * BLogTail.poly 1 |p.2|) *
            (Real.exp (-(5 / 4 : ℝ) * |p.1|) * Real.exp (-(5 / 4 : ℝ) * |p.2|))) *
            2 * (2 / η ^ 3) := by
          have hP1 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.1)
          have hP2 := BLogTail.poly_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg p.2)
          exact mul_le_mul (mul_le_mul hW_le hδ (norm_nonneg _) (by positivity))
            hP (norm_nonneg _) (by positivity)
    _ = C * BLogTail.product (5 / 4) 1 p := by
          dsimp [C, BLogTail.product, BLogTail.profile]
          ring

lemma main_term_barnes_reduction (N q : ℕ) [NeZero q] (hN : 2 ≤ N) (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    let fMain := fun p : ℝ × ℝ =>
      let s := lineC η p.1
      let t := lineC η p.2
      (N : ℂ) ^ (s + t) * WC s t * ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q s t)
    Integrable fMain ∧
    Integrable (fun y : ℝ =>
      (GouConductorProjection.count q : ℂ) *
        ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) ∧
    (∫ p : ℝ × ℝ, fMain p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ((∫ y : ℝ,
        (GouConductorProjection.count q : ℂ) * ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          ((Real.pi / 8 : ℝ) : ℂ) * mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) /
        ((2 * Real.pi : ℝ) : ℂ)) := by
  intro fMain
  have hNpos : 0 < N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hint : Integrable fMain := by
    have hbase := integrable_reflected_combo q hq hη hη1
      ((GouConductorProjection.count q : ℂ) / 2) (-((GouConductorProjection.count q : ℂ) / 2))
    refine (integrable_pow_mul (η := η) hNpos hbase).congr (Eventually.of_forall fun p => ?_)
    dsimp only [fMain, GouBarnesKernel.core]
    ring
  have hshear_int : Integrable (fun p : ℝ × ℝ => fMain (GouBarnesAssembly.shear p)) :=
    GouBarnesAssembly.shear_preserving.integrable_comp_of_integrable hint
  have hinner (y : ℝ) :
      (∫ u : ℝ, fMain (GouBarnesAssembly.shear (y, u))) / ((2 * Real.pi : ℝ) : ℂ) =
        (N : ℂ) *
          ((GouConductorProjection.count q : ℂ) *
            ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            ((Real.pi / 8 : ℝ) : ℂ) *
            mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
    let z : ℂ := ((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hzre : z.re = 2 * η := by simp [z]
    have hbarnes := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
      z (by rw [hzre]; linarith) (by rw [hzre]; linarith)).2
    have hσ : (1 + z.re) / 2 = 1 / 2 + η := by rw [hzre]; ring
    have hpoint (u : ℝ) :
        fMain (GouBarnesAssembly.shear (y, u)) =
          ((N : ℂ) * ((GouConductorProjection.count q : ℂ) * ((N : ℂ) / (q : ℂ)) ^ z *
            GouEulerKernel.D q z * mellin wC (z + 2))) *
          (Complex.Gamma ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma (1 + z - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) + 1 / 2) *
            Complex.Gamma (1 - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            Complex.Gamma (1 - (1 + z - ((((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) /
            (Complex.Gamma (z + 2) * Complex.Gamma (1 - z))) := by
      set s : ℂ := lineC η u
      set t : ℂ := lineC η (-u + y)
      change (N : ℂ) ^ (s + t) * WC s t *
          ((GouConductorProjection.count q : ℂ) * GouBarnesKernel.core q s t) = _
      have hs_eq : s = (((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
        dsimp [s, lineC]; rw [hσ]
      have ht_eq : t = 1 + z - s := by
        dsimp [s, t, lineC, z]; push_cast; ring
      have hst_eq : s + t = 1 + z := by rw [ht_eq]; ring
      have hcore := GouBarnesKernel.core_eq q hη hη1 s t (lineC_re η u) (lineC_re η (-u + y))
      have hdivNq : ((N : ℂ) / (q : ℂ)) ^ z = (N : ℂ) ^ z * (q : ℂ) ^ (-z) := by
        rw [← Complex.ofReal_natCast N, ← Complex.ofReal_natCast q,
          Complex.div_cpow_ofReal_nonneg hNR0.le hq0.le, Complex.cpow_neg, div_eq_mul_inv]
      rw [hcore, show s + t - 1 = z by rw [hst_eq]; ring, hst_eq,
        Complex.cpow_add _ _ hN0C, Complex.cpow_one, hdivNq]
      unfold WC
      rw [hst_eq, show 1 + z + 1 = z + 2 by ring, ← hs_eq, ← ht_eq]
      ring
    simp_rw [hpoint]
    rw [integral_const_mul, mul_div_assoc, hbarnes]
    ring
  have hy_int : Integrable (fun y : ℝ =>
      (GouConductorProjection.count q : ℂ) *
        ((N : ℂ) / (q : ℂ)) ^ (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        GouEulerKernel.D q (((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        ((Real.pi / 8 : ℝ) : ℂ) *
        mellin wC ((((2 * η : ℝ) : ℂ) + (y : ℂ) * Complex.I) + 2)) := by
    have h1 := ((hshear_int.integral_prod_left).div_const ((2 * Real.pi : ℝ) : ℂ)).const_mul ((N : ℂ)⁻¹)
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hinner y, inv_mul_cancel_left₀ hN0C]
  refine ⟨hint, hy_int, ?_⟩
  have hshear_eq := GouBarnesAssembly.shear_preserving.integral_comp
    GouBarnesAssembly.shear.measurableEmbedding fMain
  rw [← hshear_eq]
  change (∫ p : ℝ × ℝ, fMain (GouBarnesAssembly.shear p) ∂(volume.prod volume)) /
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = _
  rw [MeasureTheory.integral_prod _ hshear_int]
  have hsq : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsq, ← div_div, ← integral_div]
  simp_rw [hinner]
  rw [integral_const_mul, mul_div_assoc]


lemma cpow_lineC_add_eq {N : ℕ} (hN : 0 < N) (η x y : ℝ) :
    (N : ℂ) ^ (lineC η x + lineC η y) =
      (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) *
        Complex.exp (((Real.log (N : ℝ) * (x + y) : ℝ) : ℂ) * Complex.I) := by
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_def_of_ne_zero hNC, Real.rpow_def_of_pos hNR0, Complex.ofReal_exp,
    ← Complex.exp_add]
  have hlog : Complex.log (N : ℂ) = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hNR0.le]
  rw [hlog]
  congr 1
  unfold lineC
  push_cast
  ring

end
end OneSidedOscBridge
