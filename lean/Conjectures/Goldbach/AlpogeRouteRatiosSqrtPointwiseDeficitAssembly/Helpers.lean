import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPointwiseDeficitAssembly.ActualTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
import Conjectures.Goldbach.AlpogeRouteRatiosPrimitiveProjectionDeletedPrimes
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal

/-!
Algebraic, analytic, and Mellin-Barnes reduction helpers for the square-root
pointwise deficit assembly.
-/

namespace SqrtPointwiseDeficitAssembly
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset
open SqrtPointwiseActualTail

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
    norm_num at h3
    have h17 : (10 : ℝ) ^ (17 : ℕ) = 100000000000000000 := by norm_num
    rw [h17]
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
              field_simp
              rw [Real.sq_sqrt hNR0.le]
              ring
            rw [hsq]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
          field_simp [hNR0.ne']

/-! ### Section 3: Key Lemma A — Mixed derivative of directPiece equals PC -/

lemma exp_sub_one_sub_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 1) * Real.exp t + 1 + t
  let g' : ℝ → ℝ := fun t => (t ^ 2 + 2 * t - 1) * Real.exp t + 1
  let g'' : ℝ → ℝ := fun t => (t ^ 2 + 4 * t + 1) * Real.exp t
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) * Real.exp t)
        (2 * t * Real.exp t + (t ^ 2 - 1) * Real.exp t) t :=
      h1.mul (Real.hasDerivAt_exp t)
    have h3 : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) * Real.exp t + 1 + t)
        (2 * t * Real.exp t + (t ^ 2 - 1) * Real.exp t + 1) t :=
      (h2.add_const (1 : ℝ)).add (hasDerivAt_id t)
    have hder : 2 * t * Real.exp t + (t ^ 2 - 1) * Real.exp t + 1 = g' t := by dsimp [g']; ring
    rw [← hder]
    exact h3
  have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t - 1) (2 * t + 2) t := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t) ((2 : ℕ) * t ^ (2 - 1) + 2 * 1) t :=
        (hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul 2)
      have hsub : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t - 1) ((2 : ℕ) * t ^ (2 - 1) + 2 * 1) t :=
        ha.sub_const (1 : ℝ)
      have heq : ((2 : ℕ) : ℝ) * t ^ (2 - 1) + 2 * 1 = 2 * t + 2 := by norm_num
      rwa [heq] at hsub
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + 2 * t - 1) * Real.exp t + 1)
        ((2 * t + 2) * Real.exp t + (t ^ 2 + 2 * t - 1) * Real.exp t) t :=
      (h1.mul (Real.hasDerivAt_exp t)).add_const (1 : ℝ)
    have hder : (2 * t + 2) * Real.exp t + (t ^ 2 + 2 * t - 1) * Real.exp t = g'' t := by
      dsimp [g'']; ring
    rw [← hder]
    exact h2
  have hg'_mono : MonotoneOn g' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg'' t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hg'' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg'' t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      dsimp [g'']
      positivity
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hg' t).differentiableAt.continuousAt).continuousOn
    · exact fun t _ => (hg' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg' t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]
      exact hg'_mono (Set.mem_Ici.mpr le_rfl) ht0 ht0
  have hgx : 0 ≤ g x := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at hgx
  linarith

lemma finset_prod_one_add_sub_one_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + z i)) - 1‖ ≤ Real.exp (∑ i ∈ S, ‖z i‖) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ i ∈ S, (1 + z i)
    set M : ℝ := ∑ i ∈ S, ‖z i‖
    have hident : (1 + z a) * P - 1 = z a * (P - 1) + z a + (P - 1) := by ring
    rw [hident]
    have h1 : ‖z a * (P - 1) + z a + (P - 1)‖ ≤ ‖z a‖ * ‖P - 1‖ + ‖z a‖ + ‖P - 1‖ := by
      have ha1 := norm_add_le (z a * (P - 1) + z a) (P - 1)
      have ha2 := norm_add_le (z a * (P - 1)) (z a)
      rw [norm_mul] at ha2
      linarith
    have h2 : ‖z a‖ * ‖P - 1‖ ≤ ‖z a‖ * (Real.exp M - 1) :=
      mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have h3 : (1 + ‖z a‖) * Real.exp M ≤ Real.exp ‖z a‖ * Real.exp M :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖z a‖]) (Real.exp_pos M).le
    rw [Real.exp_add]
    linarith

lemma finset_prod_one_add_sub_sum_le {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ S, (1 + z i)) - (1 + ∑ i ∈ S, z i)‖ ≤
      Real.exp (∑ i ∈ S, ‖z i‖) - 1 - ∑ i ∈ S, ‖z i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ i ∈ S, (1 + z i)
    set Sz : ℂ := ∑ i ∈ S, z i
    set M : ℝ := ∑ i ∈ S, ‖z i‖
    have hident : (1 + z a) * P - (1 + (z a + Sz)) = z a * (P - 1) + (P - (1 + Sz)) := by ring
    rw [hident]
    have h1 : ‖z a * (P - 1) + (P - (1 + Sz))‖ ≤ ‖z a‖ * ‖P - 1‖ + ‖P - (1 + Sz)‖ := by
      have ha1 := norm_add_le (z a * (P - 1)) (P - (1 + Sz))
      rw [norm_mul] at ha1
      exact ha1
    have hP1 : ‖P - 1‖ ≤ Real.exp M - 1 := finset_prod_one_add_sub_one_le S z
    have h2 : ‖z a‖ * ‖P - 1‖ ≤ ‖z a‖ * (Real.exp M - 1) :=
      mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
    have h3 : (1 + ‖z a‖) * Real.exp M ≤ Real.exp ‖z a‖ * Real.exp M :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖z a‖]) (Real.exp_pos M).le
    rw [Real.exp_add]
    linarith

lemma norm_exp_sub_one_le_mul_exp (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) (Complex.exp ((t : ℂ) * z) * (1 * z)) t := by
    intro t _
    exact (((hasDerivAt_id t).ofReal_comp).mul_const z).cexp
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * z) * (1 * z)) volume 0 1 :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * z) * z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    have hre : ((t : ℂ) * z).re = t * z.re := by simp
    rw [hre]
    calc
      t * z.re ≤ t * |z.re| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
      _ ≤ t * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) ht.1.le
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

lemma norm_one_sub_cpow_neg_le {p : ℕ} (hp : 2 ≤ p) {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖1 - (p : ℂ) ^ (-w)‖ ≤ ‖w‖ * Real.log (p : ℝ) * (p : ℝ) ^ r := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hcpow : (p : ℂ) ^ (-w) = Complex.exp (Complex.log (p : ℂ) * (-w)) :=
    Complex.cpow_def_of_ne_zero hpC (-w)
  have hlogC : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
  rw [hcpow, hlogC, norm_sub_rev]
  have hnorm_arg : ‖((Real.log (p : ℝ) : ℝ) : ℂ) * (-w)‖ = ‖w‖ * Real.log (p : ℝ) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, mul_comm]
  have h1 := norm_exp_sub_one_le_mul_exp (((Real.log (p : ℝ) : ℝ) : ℂ) * (-w))
  rw [hnorm_arg] at h1
  refine h1.trans ?_
  rw [mul_assoc, mul_assoc]
  have hexp : Real.exp (‖w‖ * Real.log (p : ℝ)) ≤ (p : ℝ) ^ r := by
    rw [Real.rpow_def_of_pos hp0, mul_comm (Real.log (p : ℝ)) r]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hlog_nonneg)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hlog_nonneg) (norm_nonneg w)

lemma direct_factor_hasProd (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η)
    {s t u v : ℂ} (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η)
    (hu : ‖u‖ ≤ η / 4) (hv : ‖v‖ ≤ η / 4) :
    let c := fun p : ℕ =>
      if p.Prime ∧ ¬ p ∣ q then
        (p : ℂ) ^ (-(s + t)) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) /
          (1 - (p : ℂ) ^ (-(s + t + u + v)))
      else 0
    HasProd (fun p : ℕ => 1 + c p) (GouDirectKernelBound.directPiece q (s + u) (t + v) s t) := by
  intro c
  have hq0 : q ≠ 0 := NeZero.ne q
  have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have hre_st : 1 < (s + t).re := by simp [hs, ht]; linarith
  have hre_ab : 1 < (s + u + (t + v)).re := by simp [hs, ht]; linarith [huR.1, hvR.1]
  have hre_at : 1 < (s + u + t).re := by simp [hs, ht]; linarith [huR.1]
  have hre_bs : 1 < (t + v + s).re := by simp [hs, ht]; linarith [hvR.1]
  have hZne (z : ℂ) (hz : 1 < z.re) : GouMainAnalytic.Z q z ≠ 0 := by
    refine mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hz.le) ?_
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact GouEulerStrip.small_pow_ne_one p (Nat.prime_of_mem_primeFactors hp).two_le (-z)
      (by simp; linarith)
  have hp_ab := (GouEulerKernel.euler_product q hq0 hre_ab).inv₀ (inv_ne_zero (hZne _ hre_ab))
  rw [inv_inv] at hp_ab
  have hp_st := (GouEulerKernel.euler_product q hq0 hre_st).inv₀ (inv_ne_zero (hZne _ hre_st))
  rw [inv_inv] at hp_st
  have hp_at := GouEulerKernel.euler_product q hq0 hre_at
  have hp_bs := GouEulerKernel.euler_product q hq0 hre_bs
  have hAmult : Multipliable (fun p : ℕ => GouEulerStrip.factor q p (s + u) (t + v) s t) := by
    have hn : Summable (fun p : ℕ => ‖GouEulerStrip.factor q p (s + u) (t + v) s t - 1‖) :=
      ((Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left 64).of_nonneg_of_le
        (fun _ => norm_nonneg _)
        (fun p => GouEulerStrip.factor_bound q p (s + u) (t + v) s t
          (by linarith) (by linarith) (by linarith))
    simpa using multipliable_one_add_of_summable hn
  have hp_A : HasProd (fun p : ℕ => GouEulerStrip.factor q p (s + u) (t + v) s t)
      (GouEulerStrip.A q (s + u) (t + v) s t) := hAmult.hasProd
  have hprod := (((hp_ab.mul hp_st).mul hp_at).mul hp_bs).mul hp_A
  have htarget :
      GouMainAnalytic.Z q (s + u + (t + v)) * GouMainAnalytic.Z q (s + t) *
        (GouMainAnalytic.Z q (s + u + t))⁻¹ * (GouMainAnalytic.Z q (t + v + s))⁻¹ *
        GouEulerStrip.A q (s + u) (t + v) s t =
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t := by
    have hat1 : s + u + t ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hbs1 : t + v + s ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    unfold GouDirectKernelBound.directPiece GouMainAnalytic.B
    rw [← invq_eq_invZetaQ, ← invq_eq_invZetaQ, if_neg hat1, if_neg hbs1]
    ring
  rw [htarget] at hprod
  refine hprod.congr_fun fun p => ?_
  dsimp only [Pi.mul_apply, Pi.inv_apply, c]
  by_cases hp : p.Prime ∧ ¬ p ∣ q
  · simp only [GouEulerKernel.eulerFactor, GouEulerStrip.factor, hp.1, hp.2,
      not_false_eq_true, and_self, ite_true]
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have hne_ab : 1 - (p : ℂ) ^ (-(s + u + (t + v))) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by rw [Complex.neg_re]; linarith)
    have hne_st : 1 - (p : ℂ) ^ (-(s + t)) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by rw [Complex.neg_re]; linarith)
    have hne_at : 1 - (p : ℂ) ^ (-(s + u) - t) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [huR.1])
    have hne_bs : 1 - (p : ℂ) ^ (-(t + v) - s) ≠ 0 :=
      GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [hvR.1])
    have e1 : -(s + u) - t = -(s + u + t) := by ring
    have e2 : -(t + v) - s = -(t + v + s) := by ring
    have e3 : -s - t = -(s + t) := by ring
    have e4 : -(s + u + (t + v)) = -(s + t + u + v) := by ring
    have hpow_u : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-u) = (p : ℂ) ^ (-(s + u + t)) := by
      rw [← Complex.cpow_add _ _ hp0]; congr 1; ring
    have hpow_v : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-v) = (p : ℂ) ^ (-(t + v + s)) := by
      rw [← Complex.cpow_add _ _ hp0]; congr 1; ring
    have hpow_uv : (p : ℂ) ^ (-(s + t)) * (p : ℂ) ^ (-u) * (p : ℂ) ^ (-v) =
        (p : ℂ) ^ (-(s + t + u + v)) := by
      rw [hpow_u, ← Complex.cpow_add _ _ hp0]; congr 1; ring
    rw [e1] at hne_at
    rw [e2] at hne_bs
    rw [e4] at hne_ab
    rw [e1, e2, e3, e4]
    field_simp [hne_ab, hne_st, hne_at, hne_bs]
    rw [← hpow_u, ← hpow_v, ← hpow_uv]
    ring
  · simp [GouEulerKernel.eulerFactor, GouEulerStrip.factor, hp]

lemma summable_log_sq_rpow {η : ℝ} (hη : 0 < η) :
    Summable (fun p : ℕ => 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
  have hsum : Summable (fun p : ℕ => (16 / η ^ 2) * (p : ℝ) ^ (-1 - η)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -1 - η < -1)).mul_left _
  refine hsum.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Nat.cast_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul]
    positivity
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog : (Real.log (p : ℝ)) ^ 2 ≤ 8 * (p : ℝ) ^ (η / 2) / η ^ 2 := by
      have hb := Real.pow_div_factorial_le_exp ((η / 2) * Real.log (p : ℝ))
        (mul_nonneg (by positivity) (Real.log_nonneg hp1)) 2
      norm_num [Nat.factorial] at hb
      rw [Real.rpow_def_of_pos hppos, mul_comm (Real.log (p : ℝ)) (η / 2),
        le_div_iff₀ (by positivity)]
      nlinarith only [hb]
    calc
      2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)
          ≤ 2 * (8 * (p : ℝ) ^ (η / 2) / η ^ 2) * (p : ℝ) ^ (-1 - 3 * η / 2) := by gcongr
      _ = (16 / η ^ 2) * ((p : ℝ) ^ (η / 2) * (p : ℝ) ^ (-1 - 3 * η / 2)) := by ring
      _ = (16 / η ^ 2) * (p : ℝ) ^ (-1 - η) := by
          rw [← Real.rpow_add hppos]
          congr 2; ring

lemma prime_pow_sum_eq_PC (q : ℕ) {z : ℂ} (hz : 1 < z.re) :
    (∑' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
      (p : ℂ) ^ (-z) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-z)) else 0) =
    PC q z := by
  let g : ℕ × ℕ → ℂ := fun pk =>
    if pk.1.Prime ∧ ¬ pk.1 ∣ q then
      ((Real.log (pk.1 : ℝ) : ℝ) : ℂ) ^ 2 / ((pk.1 ^ (pk.2 + 1) : ℕ) : ℂ) ^ z
    else 0
  have hPC_norm : Summable (fun n : ℕ =>
      ‖if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0‖) := by
    have hη : 0 < (z.re - 1) / 2 := by linarith
    have hbase : Summable (fun n : ℕ => (2 / ((z.re - 1) / 2) ^ 2) * (n : ℝ) ^ (-1 - (z.re - 1) / 2)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    split_ifs
    · by_cases hn0 : n = 0
      · subst hn0; simp [ArithmeticFunction.map_zero]; positivity
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have hnrm : ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
          simpa [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hnpos z
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hnrm]
        have hlog : (Real.log (n : ℝ)) ^ 2 ≤
            2 * (n : ℝ) ^ ((z.re - 1) / 2) / ((z.re - 1) / 2) ^ 2 := by
          have hb := Real.pow_div_factorial_le_exp (((z.re - 1) / 2) * Real.log (n : ℝ))
            (mul_nonneg hη.le (Real.log_nonneg hn1)) 2
          norm_num [Nat.factorial] at hb
          rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) _,
            le_div_iff₀ (by positivity)]
          nlinarith only [hb]
        have hsq := (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_le_log 2).trans hlog
        calc
          (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) ^ z.re
              ≤ (2 * (n : ℝ) ^ ((z.re - 1) / 2) / ((z.re - 1) / 2) ^ 2) / (n : ℝ) ^ z.re := by gcongr
          _ = (2 / ((z.re - 1) / 2) ^ 2) * ((n : ℝ) ^ ((z.re - 1) / 2) / (n : ℝ) ^ z.re) := by ring
          _ = _ := by rw [← Real.rpow_sub hnpos]; congr 2; ring
    · rw [norm_zero]; positivity
  let S : Set (ℕ × ℕ) := {pk | pk.1.Prime ∧ ¬ pk.1 ∣ q}
  let φ : S → ℕ := fun pk => pk.1.1 ^ (pk.1.2 + 1)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨p₁, k₁⟩, hp₁, _⟩ ⟨⟨p₂, k₂⟩, hp₂, _⟩ heq
    dsimp only [φ] at heq
    have hdvd : p₁ ∣ p₂ ^ (k₂ + 1) := by
      rw [← heq]
      exact dvd_pow_self p₁ (Nat.succ_ne_zero k₁)
    have hp_eq : p₁ = p₂ :=
      (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
    subst hp_eq
    have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hp₁.two_le heq
    have hk : k₁ = k₂ := by omega
    subst hk
    rfl
  have hPC_term (x : S) :
      (if (φ x).Coprime q then
        ((ArithmeticFunction.vonMangoldt (φ x) : ℝ) : ℂ) ^ 2 / ((φ x : ℕ) : ℂ) ^ z else 0) =
      g x.1 := by
    rcases x with ⟨⟨p, k⟩, hp, hnd⟩
    dsimp only at hp hnd
    have hcop : (p ^ (k + 1)).Coprime q :=
      (hp.coprime_iff_not_dvd.mpr hnd).pow_left (k + 1)
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp only [φ, g, hp, hnd, not_false_eq_true, and_self, ite_true, hΛ]
    rw [ite_eq_left hcop]
  have hPC_zero : ∀ n : ℕ, n ∉ Set.range φ →
      (if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0) = 0 := by
    intro n hn
    split_ifs with hcop
    · by_cases hpp : IsPrimePow n
      · exfalso
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, m, hp, hm, rfl⟩ := hpp
        have hnd : ¬ p ∣ q := by
          intro hpd
          have hdvd : p ∣ Nat.gcd (p ^ m) q := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpd
          rw [hcop.gcd_eq_one] at hdvd
          exact hp.not_dvd_one hdvd
        exact hn ⟨⟨⟨p, m - 1⟩, hp, hnd⟩, by dsimp [φ]; rw [Nat.sub_add_cancel hm]⟩
      · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    · rfl
  have hg_sub_norm : Summable ((fun pk : ℕ × ℕ => ‖g pk‖) ∘ Subtype.val : S → ℝ) := by
    have hcomp := hPC_norm.comp_injective hφ_inj
    refine hcomp.congr fun x => ?_
    simp only [Function.comp_apply, hPC_term x]
  have hg_norm : Summable (fun pk : ℕ × ℕ => ‖g pk‖) := by
    rw [summable_subtype_iff_indicator] at hg_sub_norm
    refine hg_sub_norm.congr fun pk => ?_
    by_cases hmem : pk ∈ S
    · simp [Set.indicator_of_mem hmem]
    · simp only [Set.indicator_of_notMem hmem, g, show ¬ (pk.1.Prime ∧ ¬ pk.1 ∣ q) from hmem,
        ite_false, norm_zero]
  have htsum_eq : (∑' pk : ℕ × ℕ, g pk) = PC q z := by
    unfold PC
    have hsupp : Function.support
        (fun n : ℕ => if n.Coprime q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ z else 0) ⊆
        Set.range φ := by
      intro n hn
      by_contra hnot
      exact hn (hPC_zero n hnot)
    rw [← hφ_inj.tsum_eq hsupp]
    rw [← tsum_subtype_eq_of_support_subset (s := S) (f := g) (by
      intro pk hpk
      by_contra hmem
      exact hpk (by simp [g, show ¬ (pk.1.Prime ∧ ¬ pk.1 ∣ q) from hmem]))]
    exact tsum_congr fun x => (hPC_term x).symm
  rw [← htsum_eq, Summable.tsum_prod' hg_norm.of_norm (fun p => (hg_norm.of_norm.comp_injective
    (fun k₁ k₂ h => by simpa using h : Function.Injective (fun k : ℕ => (p, k)))))]
  refine tsum_congr fun p => ?_
  by_cases hp : p.Prime ∧ ¬ p ∣ q
  · simp only [g, hp.1, hp.2, not_false_eq_true, and_self, ite_true]
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have hnorm_lt : ‖(p : ℂ) ^ (-z)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
      calc
        (p : ℝ) ^ (-z.re) < (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
        _ = 1 := Real.rpow_zero _
    have hterm_k : ∀ k : ℕ,
        ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / ((p ^ (k + 1) : ℕ) : ℂ) ^ z =
          (((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-z)) * ((p : ℂ) ^ (-z)) ^ k := by
      intro k
      have hpow : ((p ^ (k + 1) : ℕ) : ℂ) ^ z = ((p : ℂ) ^ z) ^ (k + 1) := by
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
        rw [Nat.cast_pow, Complex.cpow_def_of_ne_zero (pow_ne_zero _ hpC),
          Complex.cpow_def_of_ne_zero hpC, ← Complex.exp_nat_mul]
        congr 1
        have hlog : Complex.log ((p : ℂ) ^ (k + 1)) = ((k + 1 : ℕ) : ℂ) * Complex.log (p : ℂ) := by
          have hcast1 : (p : ℂ) ^ (k + 1) = (((p : ℝ) ^ (k + 1) : ℝ) : ℂ) := by push_cast; rfl
          have hcast2 : (p : ℂ) = ((p : ℝ) : ℂ) := rfl
          rw [hcast1, hcast2, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log hp0.le,
            Real.log_pow]
          push_cast; ring
        rw [hlog]; ring
      rw [div_eq_mul_inv, hpow, ← inv_pow, ← Complex.cpow_neg, pow_succ']
      ring
    simp_rw [hterm_k]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt]
    ring
  · simp [g, hp]

private lemma hasDerivAt_one_sub_cpow_neg {p : ℕ} (hp : p.Prime) :
    HasDerivAt (fun u : ℂ => 1 - (p : ℂ) ^ (-u)) ((Real.log (p : ℝ) : ℝ) : ℂ) 0 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : HasDerivAt (fun u : ℂ => Complex.exp (Complex.log (p : ℂ) * (-u)))
      (Complex.exp (Complex.log (p : ℂ) * (-0)) * (Complex.log (p : ℂ) * (-1))) 0 :=
    (((hasDerivAt_id (0 : ℂ)).neg).const_mul (Complex.log (p : ℂ))).cexp
  have h2 : (fun u : ℂ => 1 - (p : ℂ) ^ (-u)) =
      fun u => 1 - Complex.exp (Complex.log (p : ℂ) * (-u)) := by
    funext u; rw [Complex.cpow_def_of_ne_zero hpC]
  rw [h2]
  have h3 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub h1
  convert h3 using 1
  rw [neg_zero, mul_zero, Complex.exp_zero, one_mul,
    ← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
  ring

private def directC (q : ℕ) (s t u v : ℂ) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬ p ∣ q then
    (p : ℂ) ^ (-(s + t)) * (1 - (p : ℂ) ^ (-u)) * (1 - (p : ℂ) ^ (-v)) /
      (1 - (p : ℂ) ^ (-(s + t + u + v)))
  else 0

private def directD (q : ℕ) (s t v : ℂ) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬ p ∣ q then
    (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (1 - (p : ℂ) ^ (-v)) /
      (1 - (p : ℂ) ^ (-(s + t + v)))
  else 0

private lemma directC_bound (q : ℕ) {η : ℝ} (hη : 0 < η) {s t u v : ℂ}
    (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η)
    (hu : ‖u‖ ≤ η / 4) (hv : ‖v‖ ≤ η / 4) (p : ℕ) :
    ‖directC q s t u v p‖ ≤ ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
  dsimp only [directC]
  split_ifs with hp
  · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
    have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
    have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
    have hden : (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(s + t + u + v))‖ := by
      have hle : ‖(p : ℂ) ^ (-(s + t + u + v))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
        have hre : (-(s + t + u + v)).re ≤ -1 := by
          simp only [Complex.neg_re, Complex.add_re, hs, ht]; linarith [huR.1, hvR.1]
        calc
          (p : ℝ) ^ (-(s + t + u + v)).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hre
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
          _ = 1 / 2 := by norm_num
      have htr := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(s + t + u + v)))
      rw [norm_one] at htr
      linarith
    have hst_norm : ‖(p : ℂ) ^ (-(s + t))‖ = (p : ℝ) ^ (-1 - 2 * η) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      congr 1; simp [hs, ht]; ring
    have h1 := norm_one_sub_cpow_neg_le hp.1.two_le hu
    have h2 := norm_one_sub_cpow_neg_le hp.1.two_le hv
    rw [norm_div, norm_mul, norm_mul, hst_norm]
    calc
      (p : ℝ) ^ (-1 - 2 * η) * ‖1 - (p : ℂ) ^ (-u)‖ * ‖1 - (p : ℂ) ^ (-v)‖ /
          ‖1 - (p : ℂ) ^ (-(s + t + u + v))‖
          ≤ (p : ℝ) ^ (-1 - 2 * η) * (‖u‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) *
              (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) / (1 / 2) := by
            have hnum_le :
                (p : ℝ) ^ (-1 - 2 * η) * ‖1 - (p : ℂ) ^ (-u)‖ * ‖1 - (p : ℂ) ^ (-v)‖ ≤
                  (p : ℝ) ^ (-1 - 2 * η) * (‖u‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) *
                    (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) := by
              have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
              gcongr
            exact div_le_div₀ (by positivity) hnum_le (by norm_num) hden
      _ = ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 *
            ((p : ℝ) ^ (-1 - 2 * η) * (p : ℝ) ^ (η / 4) * (p : ℝ) ^ (η / 4))) := by ring
      _ = ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
            rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
            congr 3; ring
  · rw [norm_zero]; positivity

private lemma directPiece_prod_err (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η)
    {s t u v : ℂ} (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η)
    (hu : ‖u‖ ≤ η / 4) (hv : ‖v‖ ≤ η / 4) :
    let A := ∑' p : ℕ, 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)
    ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t - (1 + ∑' p : ℕ, directC q s t u v p)‖ ≤
      (‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A) := by
  intro A
  have ha_sum := summable_log_sq_rpow hη
  have hhp : HasProd (fun p : ℕ => 1 + directC q s t u v p)
      (GouDirectKernelBound.directPiece q (s + u) (t + v) s t) :=
    direct_factor_hasProd q hη hs ht hu hv
  have hc_norm_sum : Summable (fun p : ℕ => ‖directC q s t u v p‖) :=
    (ha_sum.mul_left (‖u‖ * ‖v‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (directC_bound q hη hs ht hu hv)
  have hc_sum : Summable (directC q s t u v) := hc_norm_sum.of_norm
  have hM_le : (∑' p : ℕ, ‖directC q s t u v p‖) ≤ ‖u‖ * ‖v‖ * A := by
    calc
      (∑' p : ℕ, ‖directC q s t u v p‖)
          ≤ ∑' p : ℕ, ‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) :=
            hc_norm_sum.tsum_le_tsum (directC_bound q hη hs ht hu hv) (ha_sum.mul_left _)
      _ = ‖u‖ * ‖v‖ * A := tsum_mul_left
  have htend : Tendsto (fun S : Finset ℕ =>
      ‖(∏ p ∈ S, (1 + directC q s t u v p)) - (1 + ∑ p ∈ S, directC q s t u v p)‖) atTop
      (𝓝 ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t -
        (1 + ∑' p : ℕ, directC q s t u v p)‖) :=
    (hhp.sub (tendsto_const_nhds.add hc_sum.hasSum)).norm
  refine le_of_tendsto htend (Eventually.of_forall fun S => ?_)
  have hS_le : (∑ p ∈ S, ‖directC q s t u v p‖) ≤ ‖u‖ * ‖v‖ * A :=
    (hc_norm_sum.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans hM_le
  have hS0 : 0 ≤ ∑ p ∈ S, ‖directC q s t u v p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc
    ‖(∏ p ∈ S, (1 + directC q s t u v p)) - (1 + ∑ p ∈ S, directC q s t u v p)‖
        ≤ Real.exp (∑ p ∈ S, ‖directC q s t u v p‖) - 1 - ∑ p ∈ S, ‖directC q s t u v p‖ :=
          finset_prod_one_add_sub_sum_le S (directC q s t u v)
    _ ≤ (∑ p ∈ S, ‖directC q s t u v p‖) ^ 2 * Real.exp (∑ p ∈ S, ‖directC q s t u v p‖) :=
          exp_sub_one_sub_le _ hS0
    _ ≤ (‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A) :=
          mul_le_mul (pow_le_pow_left₀ hS0 hS_le 2) (Real.exp_le_exp.mpr hS_le)
            (Real.exp_pos _).le (sq_nonneg _)

private lemma directPiece_hasDerivAt_u (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η)
    {s t v : ℂ} (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (hv : ‖v‖ ≤ η / 4) :
    HasDerivAt (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t)
      (∑' p : ℕ, directD q s t v p) 0 := by
  have ha_sum := summable_log_sq_rpow hη
  set A : ℝ := ∑' p : ℕ, 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)
  have hA_nonneg : 0 ≤ A := tsum_nonneg fun _ => by positivity
  have hr : 0 < η / 4 := by positivity
  have hval0 : GouDirectKernelBound.directPiece q (s + 0) (t + v) s t = 1 := by
    have h0 := directPiece_prod_err q hη hs ht (u := 0) (by simp; positivity) hv
    dsimp only at h0
    have hc0 : (∑' p : ℕ, directC q s t 0 v p) = 0 := by
      have hzero : ∀ p, directC q s t 0 v p = 0 := fun p => by simp [directC]
      simp [hzero]
    rw [hc0, add_zero, norm_zero, zero_mul, zero_mul] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
      mul_one, norm_le_zero_iff, sub_eq_zero, add_zero] at h0
    rwa [add_zero]
  rw [hasDerivAt_iff_tendsto_slope_zero, hval0]
  have hterm_tendsto : ∀ p : ℕ,
      Tendsto (fun u : ℂ => u⁻¹ • directC q s t u v p) (𝓝[≠] 0) (𝓝 (directD q s t v p)) := by
    intro p
    dsimp only [directC, directD]
    by_cases hp : p.Prime ∧ ¬ p ∣ q
    · simp only [hp.1, hp.2, not_false_eq_true, and_self, ite_true, smul_eq_mul]
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
      have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
      have hden0 : 1 - (p : ℂ) ^ (-(s + t + v)) ≠ 0 :=
        GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith [hvR.1])
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_one_sub_cpow_neg hp.1)
      simp only [neg_zero, Complex.cpow_zero, sub_self, sub_zero, smul_eq_mul] at hslope
      have hden_cont : Tendsto (fun u : ℂ => 1 - (p : ℂ) ^ (-(s + t + u + v)))
          (𝓝[≠] 0) (𝓝 (1 - (p : ℂ) ^ (-(s + t + v)))) := by
        have hc : Continuous (fun u : ℂ => 1 - (p : ℂ) ^ (-(s + t + u + v))) := by
          refine continuous_const.sub (Continuous.cpow continuous_const ?_ (fun _ => Or.inl hp0))
          fun_prop
        have heq : 1 - (p : ℂ) ^ (-(s + t + 0 + v)) = 1 - (p : ℂ) ^ (-(s + t + v)) := by
          congr 2; ring
        rw [← heq]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcomb := ((((tendsto_const_nhds (x := (p : ℂ) ^ (-(s + t)))).mul hslope).mul
        (tendsto_const_nhds (x := 1 - (p : ℂ) ^ (-v)))).div hden_cont hden0)
      refine hcomb.congr fun u => ?_
      dsimp only [Pi.div_apply, Pi.mul_apply]
      rw [zero_add]
      ring
    · simp only [hp, ite_false, smul_zero]
      exact tendsto_const_nhds
  have hsum_tendsto : Tendsto (fun u : ℂ => ∑' p : ℕ, u⁻¹ • directC q s t u v p) (𝓝[≠] 0)
      (𝓝 (∑' p : ℕ, directD q s t v p)) := by
    refine tendsto_tsum_of_dominated_convergence (ha_sum.mul_left ‖v‖) hterm_tendsto ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u hu p
    have hur : ‖u‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
    by_cases hu0 : u = 0
    · subst hu0; simp [directC]; positivity
    · rw [smul_eq_mul, norm_mul, norm_inv]
      calc
        ‖u‖⁻¹ * ‖directC q s t u v p‖
            ≤ ‖u‖⁻¹ * (‖u‖ * ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2))) :=
              mul_le_mul_of_nonneg_left (directC_bound q hη hs ht hur hv p)
                (inv_nonneg.mpr (norm_nonneg u))
        _ = ‖v‖ * (2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2)) := by
              have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
              field_simp [hu_ne]
  have herr_tendsto : Tendsto (fun u : ℂ =>
      u⁻¹ • (GouDirectKernelBound.directPiece q (s + u) (t + v) s t -
        (1 + ∑' p : ℕ, directC q s t u v p)))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun u : ℂ => ‖u‖ * ((‖v‖ * A) ^ 2 * Real.exp ((η / 4) * ‖v‖ * A)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hcn : Tendsto (fun u : ℂ => ‖u‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa [norm_zero] using
          (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using hcn.mul_const ((‖v‖ * A) ^ 2 * Real.exp ((η / 4) * ‖v‖ * A))
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u hu
    have hur : ‖u‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
    rw [norm_norm]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · rw [smul_eq_mul, norm_mul, norm_inv]
      have h1 := directPiece_prod_err q hη hs ht hur hv
      have hexp : Real.exp (‖u‖ * ‖v‖ * A) ≤ Real.exp ((η / 4) * ‖v‖ * A) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        ‖u‖⁻¹ * ‖GouDirectKernelBound.directPiece q (s + u) (t + v) s t -
            (1 + ∑' p : ℕ, directC q s t u v p)‖
            ≤ ‖u‖⁻¹ * ((‖u‖ * ‖v‖ * A) ^ 2 * Real.exp (‖u‖ * ‖v‖ * A)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg u))
        _ ≤ ‖u‖⁻¹ * ((‖u‖ * ‖v‖ * A) ^ 2 * Real.exp ((η / 4) * ‖v‖ * A)) := by gcongr
        _ = ‖u‖ * ((‖v‖ * A) ^ 2 * Real.exp ((η / 4) * ‖v‖ * A)) := by
              have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
              field_simp [hu_ne]
  have hcomb := hsum_tendsto.add herr_tendsto
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with u _
  simp only [smul_eq_mul, tsum_mul_left, zero_add]
  ring

lemma directPiece_mixed_hasDerivAt (q : ℕ) [NeZero q] {η : ℝ} (hη : 0 < η) (_hη1 : η ≤ 1 / 16)
    (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    HasDerivAt (fun v : ℂ => deriv (fun u : ℂ =>
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0) (PC q (s + t)) 0 := by
  have hr : 0 < η / 4 := by positivity
  have ha_sum := summable_log_sq_rpow hη
  have hev_eq : (fun v : ℂ => deriv (fun u : ℂ =>
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => ∑' p : ℕ, directD q s t v p) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv
    exact (directPiece_hasDerivAt_u q hη hs ht
      (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le).deriv
  have hdv_hasDeriv : HasDerivAt (fun v : ℂ => ∑' p : ℕ, directD q s t v p) (PC q (s + t)) 0 := by
    rw [← prime_pow_sum_eq_PC q (by simp [hs, ht]; linarith)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd0 : (∑' p : ℕ, directD q s t 0 p) = 0 := by
      have hzero : ∀ p, directD q s t 0 p = 0 := fun p => by simp [directD]
      simp [hzero]
    simp_rw [hd0, sub_zero, zero_add]
    have hterm_v : ∀ p : ℕ, Tendsto (fun v : ℂ => v⁻¹ • directD q s t v p) (𝓝[≠] 0)
        (𝓝 (if p.Prime ∧ ¬ p ∣ q then
          (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-(s + t)))
        else 0)) := by
      intro p
      dsimp only [directD]
      by_cases hp : p.Prime ∧ ¬ p ∣ q
      · simp only [hp.1, hp.2, not_false_eq_true, and_self, ite_true, smul_eq_mul]
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
        have hden0 : 1 - (p : ℂ) ^ (-(s + t)) ≠ 0 :=
          GouEulerStrip.small_pow_ne_one p hp.1.two_le _ (by simp [hs, ht]; linarith)
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_one_sub_cpow_neg hp.1)
        simp only [neg_zero, Complex.cpow_zero, sub_self, sub_zero, smul_eq_mul] at hslope
        have hden_cont : Tendsto (fun v : ℂ => 1 - (p : ℂ) ^ (-(s + t + v)))
            (𝓝[≠] 0) (𝓝 (1 - (p : ℂ) ^ (-(s + t)))) := by
          have hc : Continuous (fun v : ℂ => 1 - (p : ℂ) ^ (-(s + t + v))) := by
            refine continuous_const.sub (Continuous.cpow continuous_const ?_ (fun _ => Or.inl hp0))
            fun_prop
          have heq : 1 - (p : ℂ) ^ (-(s + t + 0)) = 1 - (p : ℂ) ^ (-(s + t)) := by
            congr 2; ring
          rw [← heq]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hcomb := (((tendsto_const_nhds (x := (p : ℂ) ^ (-(s + t)) *
          ((Real.log (p : ℝ) : ℝ) : ℂ))).mul hslope).div hden_cont hden0)
        rw [show (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) /
            (1 - (p : ℂ) ^ (-(s + t))) =
            (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-(s + t))) by ring] at hcomb
        refine hcomb.congr fun v => ?_
        dsimp only [Pi.div_apply]
        rw [zero_add]
        ring
      · simp only [hp, ite_false, smul_zero]
        exact tendsto_const_nhds
    have htsum_v : Tendsto (fun v : ℂ => ∑' p : ℕ, v⁻¹ • directD q s t v p) (𝓝[≠] 0)
        (𝓝 (∑' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (p : ℂ) ^ (-(s + t)) * ((Real.log (p : ℝ) : ℝ) : ℂ) ^ 2 / (1 - (p : ℂ) ^ (-(s + t)))
        else 0)) := by
      refine tendsto_tsum_of_dominated_convergence ha_sum hterm_v ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)] with v hv p
      have hvr : ‖v‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
      dsimp only [directD]
      by_cases hv0 : v = 0
      · subst hv0; simp; positivity
      · split_ifs with hp
        · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.pos
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
          have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hvr)
          have hden : (1 / 2 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-(s + t + v))‖ := by
            have hle : ‖(p : ℂ) ^ (-(s + t + v))‖ ≤ 1 / 2 := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
              have hre : (-(s + t + v)).re ≤ -1 := by
                simp only [Complex.neg_re, Complex.add_re, hs, ht]; linarith [hvR.1]
              calc
                (p : ℝ) ^ (-(s + t + v)).re ≤ (p : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hre
                _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
                _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
                _ = 1 / 2 := by norm_num
            have htr := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(s + t + v)))
            rw [norm_one] at htr
            linarith
          have hst_norm : ‖(p : ℂ) ^ (-(s + t))‖ = (p : ℝ) ^ (-1 - 2 * η) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
            congr 1; simp [hs, ht]; ring
          have h1 := norm_one_sub_cpow_neg_le hp.1.two_le hvr
          have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          rw [smul_eq_mul, norm_mul, norm_inv, norm_div, norm_mul, norm_mul, hst_norm,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
          have hnum : (p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * ‖1 - (p : ℂ) ^ (-v)‖ ≤
              (p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) := by
            gcongr
          calc
            ‖v‖⁻¹ * ((p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) * ‖1 - (p : ℂ) ^ (-v)‖ /
                ‖1 - (p : ℂ) ^ (-(s + t + v))‖)
                ≤ ‖v‖⁻¹ * ((p : ℝ) ^ (-1 - 2 * η) * Real.log (p : ℝ) *
                    (‖v‖ * Real.log (p : ℝ) * (p : ℝ) ^ (η / 4)) / (1 / 2)) :=
                  mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by norm_num) hden)
                    (inv_nonneg.mpr (norm_nonneg v))
            _ = 2 * (Real.log (p : ℝ)) ^ 2 * ((p : ℝ) ^ (-1 - 2 * η) * (p : ℝ) ^ (η / 4)) := by
                  have hvne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
                  field_simp [hvne]
            _ ≤ 2 * (Real.log (p : ℝ)) ^ 2 * (p : ℝ) ^ (-1 - 3 * η / 2) := by
                  rw [← Real.rpow_add hp0]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
        · simp; positivity
    refine htsum_v.congr fun v => ?_
    simp only [smul_eq_mul, tsum_mul_left]
  exact hdv_hasDeriv.congr_of_eventuallyEq hev_eq

/-! ### Section 4: Bridge 2 — Mixed derivative of F -/

private lemma finiteEuler_diff (q : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (GouReciprocalKernel.finiteEuler q) z := by
  unfold GouReciprocalKernel.finiteEuler
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      DifferentiableAt ℂ (fun w : ℂ => ∏ p ∈ S, (1 - (p : ℂ) ^ (-w))) z := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simpa using differentiableAt_const (c := (1 : ℂ)) (x := z)
    | @insert a S ha ih =>
      have hfun : (fun w : ℂ => ∏ p ∈ insert a S, (1 - (p : ℂ) ^ (-w))) =
          fun w => (1 - (a : ℂ) ^ (-w)) * ∏ p ∈ S, (1 - (p : ℂ) ^ (-w)) := by
        funext w; exact Finset.prod_insert ha
      rw [hfun]
      have ha0 : (0 : ℝ) < (a : ℂ).re := by
        simp only [Complex.natCast_re]
        exact_mod_cast (hS a (Finset.mem_insert_self a S)).pos
      have hfa : DifferentiableAt ℂ (fun w : ℂ => 1 - (a : ℂ) ^ (-w)) z :=
        (differentiableAt_const (1 : ℂ)).sub
          ((differentiableAt_const (a : ℂ)).cpow (differentiableAt_id.neg) (Or.inl ha0))
      exact hfa.mul (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))
  exact hgen q.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma directPiece_diffAt_u (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q]
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) {s t v : ℂ}
    (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (hvn : ‖v‖ ≤ η / 4) :
    DifferentiableAt ℂ (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 := by
  have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
      GouDirectKernelBound.directPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
    have hZ : DifferentiableOn ℂ (fun u : ℂ => GouMainAnalytic.Z q ((s + u) + (t + v))) (ball 0 (η / 4)) := by
      intro u hu
      have hun : ‖u‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
      have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
      have hne : (s + u) + (t + v) ≠ 1 := by
        intro he
        have hh := congrArg Complex.re he
        rw [Complex.add_re, Complex.one_re] at hh
        linarith [hsu.2.1.1, htv.2.1.1]
      have hZat : DifferentiableAt ℂ (GouMainAnalytic.Z q) ((s + u) + (t + v)) :=
        (differentiableAt_riemannZeta hne).mul (finiteEuler_diff q _)
      have hlin : DifferentiableAt ℂ (fun w : ℂ => (s + w) + (t + v)) u :=
        ((differentiableAt_const s).add differentiableAt_id).add (differentiableAt_const (t + v))
      exact (hZat.comp u hlin).differentiableWithinAt
    have hlin1 : DifferentiableOn ℂ (fun u : ℂ => s + u) (ball 0 (η / 4)) :=
      (differentiableOn_const s).add differentiableOn_id
    have hB := GouMainAnalytic.B_curve_diff hGRH q (U := ball 0 (η / 4)) isOpen_ball
      hlin1 (differentiableOn_const (t + v))
      (c := s) (d := t)
      (by intro u hu
          have hsu := GouDiskBounds.shift_geometry hη hη1 hs
            (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
          rw [Complex.add_re]; linarith [hsu.1.1, ht])
      (by intro u _
          have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
          rw [Complex.add_re]; linarith [htv.1.1, hs])
      (by rw [Complex.add_re]; linarith)
    unfold GouDirectKernelBound.directPiece
    exact hZ.mul hB
  exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))

private lemma reflectedPiece_diffAt_u (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q]
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) {s t v : ℂ}
    (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (hvn : ‖v‖ ≤ η / 4) :
    DifferentiableAt ℂ (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0 := by
  have hdiff : DifferentiableOn ℂ (fun u : ℂ =>
      GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) (ball 0 (η / 4)) := by
    apply GouResidualIdentification.reflected_curve_diff hGRH q hη hη1 isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 hs
        (by simpa [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le).2.1
    · intro _ _
      exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
    · exact hs
    · exact ht
  exact hdiff.differentiableAt (ball_mem_nhds _ (by positivity))

lemma mixed_F_eq (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    let F_loc := fun u v : ℂ =>
      let a := s + u
      let b := t + v
      WC s t * (GouParityRecovery.parityRatio q a b s t -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          GouDirectKernelBound.directPiece q a b s t -
        GouResidualIdentification.reflectedPiece q a b s t)
    deriv (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) 0 =
      WC s t * (GouLogDerivative.logRatioSum q s t -
        ΔC q * PC q (s + t) -
        GouMainParity.signedH q s t * GouReflectedKernel.kernel q s t) := by
  intro F_loc
  have hq1 : 1 < q := by omega
  have h1 := GouLogDerivative.parity_mixed_hasDerivAt q hq1 s t
  have h2 := (directPiece_mixed_hasDerivAt q hη hη1 s t hs ht).const_mul
    ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ))
  have h3 := GouReflectedKernel.reflected_mixed_hasDerivAt q hη hη1 s t hs ht
  have hall := ((h1.sub h2).sub h3).const_mul (WC s t)
  have heq : (fun v : ℂ => deriv (fun u : ℂ => F_loc u v) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => WC s t * (
        deriv (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 -
        ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
          deriv (fun u : ℂ => GouDirectKernelBound.directPiece q (s + u) (t + v) s t) 0 -
        deriv (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < η / 4 by positivity)] with v hv
    have hvn : ‖v‖ ≤ η / 4 := (by simpa [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
    have hp : DifferentiableAt ℂ (fun u : ℂ => GouParityRecovery.parityRatio q (s + u) (t + v) s t) 0 :=
      (GouLogDerivative.parity_curve_diff q hq1 (U := univ)
        ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v)) s t).differentiableAt (by simp)
    have hd := directPiece_diffAt_u hGRH q hη hη1 hs ht hvn
    have hr := reflectedPiece_diffAt_u hGRH q hη hη1 hs ht hvn
    have hhd := (((hp.hasDerivAt.sub
      (hd.hasDerivAt.const_mul ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)))).sub
      hr.hasDerivAt).const_mul (WC s t))
    exact hhd.deriv
  have hg := hall.congr_of_eventuallyEq heq
  rw [hg.deriv, ← delta_eq_parity_sub q]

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
  have hmeas_W : Measurable (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) := by
    have hcont_line : Continuous (lineC η) := by unfold lineC; fun_prop
    have hF : Continuous (fun z : ℂ × (ℝ × ℝ) =>
        Complex.exp (-(DoubleMellinMix.freq z.2 : ℂ) * Complex.I) *
          ((20 : ℂ) - (DoubleMellinMix.freq z.2 : ℂ) * Complex.I) ^ (-z.1)) := by
      have h1 : Continuous (fun z : ℂ × (ℝ × ℝ) =>
          Complex.exp (-(DoubleMellinMix.freq z.2 : ℂ) * Complex.I)) := by
        unfold DoubleMellinMix.freq; fun_prop
      have h2 : Continuous (fun z : ℂ × (ℝ × ℝ) =>
          (20 : ℂ) - (DoubleMellinMix.freq z.2 : ℂ) * Complex.I) := by
        unfold DoubleMellinMix.freq; fun_prop
      exact h1.mul (h2.cpow continuous_fst.neg fun _ => Or.inl (by simp))
    have hmix_meas : Measurable DoubleMellinMix.mixing := by
      have hi := hF.stronglyMeasurable.integral_prod_right' (ν := DoubleMellinMix.box)
      exact (stronglyMeasurable_const.mul hi).measurable
    have hw_eq : wC = fun x : ℝ => (GouExactSelector.select x : ℂ) := by
      funext x
      unfold wC wR sincR GouExactSelector.select
      by_cases hx : x = 1
      · simp [hx]
      · rw [ite_eq_right hx, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
    have hW_eq : (fun p : ℝ × ℝ => WC (lineC η p.1) (lineC η p.2)) =
        fun p => Complex.Gamma (lineC η p.1 + 1 / 2) * Complex.Gamma (lineC η p.2 + 1 / 2) *
          DoubleMellinMix.mixing (lineC η p.1 + lineC η p.2 + 1) := by
      funext p
      unfold WC
      have hre : 0 < (lineC η p.1 + lineC η p.2 + 1).re := by simp [lineC_re]; linarith
      rw [hw_eq, DoubleMellinMix.selector_split _ hre]
      field_simp [Complex.Gamma_ne_zero_of_re_pos hre]
    rw [hW_eq]
    have hG : Continuous (fun y : ℝ => Complex.Gamma (lineC η y + 1 / 2)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hd : DifferentiableAt ℂ Complex.Gamma (lineC η y + 1 / 2) := by
        apply Complex.differentiableAt_Gamma
        intro n hn
        have hr := congrArg Complex.re hn
        simp only [Complex.add_re, lineC_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.neg_re, Complex.natCast_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact hd.continuousAt.comp (f := fun y : ℝ => lineC η y + 1 / 2)
        (hcont_line.add continuous_const).continuousAt
    exact (((hG.measurable.comp measurable_fst).mul (hG.measurable.comp measurable_snd)).mul
      (hmix_meas.comp ((((hcont_line.comp continuous_fst).add
        (hcont_line.comp continuous_snd)).add continuous_const).measurable)))
  have hmeas_P : Continuous (fun p : ℝ × ℝ => PC q (lineC η p.1 + lineC η p.2)) := by
    let u : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)
    have hu_sum : Summable u := by
      have hbase : Summable (fun n : ℕ => (2 / η ^ 2) * (n : ℝ) ^ (-1 - η)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
      refine hbase.of_nonneg_of_le (fun n => by dsimp [u]; split_ifs <;> positivity) (fun n => ?_)
      dsimp [u]; split_ifs
      · positivity
      · exact le_rfl
    unfold PC
    refine continuous_tsum
      (f := fun (n : ℕ) (p : ℝ × ℝ) =>
        if n.Coprime q then
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2)
        else 0)
      (fun n => ?_) hu_sum (fun n p => ?_)
    · by_cases hcop : n.Coprime q
      · have hfeq : (fun p : ℝ × ℝ => if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2) else 0) =
            fun p => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2) := by
          funext p; simp [hcop]
        rw [hfeq]
        by_cases hn0 : n = 0
        · subst hn0; simp [ArithmeticFunction.map_zero]; exact continuous_const
        · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hcp : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (lineC η p.1 + lineC η p.2)) := by
            refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl hnpos)
            unfold lineC; fun_prop
          exact continuous_const.div hcp fun p =>
            Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn0))
      · have hfeq : (fun p : ℝ × ℝ => if n.Coprime q then
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (lineC η p.1 + lineC η p.2) else 0) =
            fun _ => 0 := by
          funext p; simp [hcop]
        rw [hfeq]; exact continuous_const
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
  refine hdom.mono' ((hmeas_W.mul measurable_const).mul hmeas_P.measurable).aestronglyMeasurable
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
      change fMain (u, -u + y) = _
      dsimp only [fMain]
      set s : ℂ := lineC η u
      set t : ℂ := lineC η (-u + y)
      have hs_eq : s = (((1 + z.re) / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
        dsimp [s, lineC]; rw [hσ]
      have ht_eq : t = 1 + z - s := by
        dsimp [s, t, lineC, z]; push_cast; ring
      have hst_eq : s + t = 1 + z := by rw [ht_eq]; ring
      have hcore := GouBarnesKernel.core_eq q hη hη1 s t (lineC_re η u) (lineC_re η (-u + y))
      have hNq : ((N : ℂ) / (q : ℂ)) ^ z = (N : ℂ) ^ z * (q : ℂ) ^ (-z) := by
        rw [← Complex.ofReal_natCast N, ← Complex.ofReal_natCast q,
          Complex.div_cpow_ofReal_nonneg hNR0.le hq0.le, Complex.cpow_neg, div_eq_mul_inv]
      rw [hcore, show s + t - 1 = z by rw [hst_eq]; ring, hst_eq,
        Complex.cpow_add _ _ hN0C, Complex.cpow_one, hNq]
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

end
end SqrtPointwiseDeficitAssembly
