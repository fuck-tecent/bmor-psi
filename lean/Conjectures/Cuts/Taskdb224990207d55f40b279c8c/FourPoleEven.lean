import Conjectures.Goldbach.GmUnsmoothPsiAp
import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Kernels
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

namespace Even4AP.FourPoleEven

open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole

def sixthLoEven (n : ℕ) : ℕ :=
  if 44000000000000 ≤ n then 186
  else if 26000000000000 ≤ n then 170
  else if 18000000000000 ≤ n then 160
  else if 13867245015625 ≤ n then 155
  else if 12332795428864 ≤ n then 152
  else if 11853911588401 ≤ n then 151
  else if 11390625000000 ≤ n then 150
  else if 10942526586601 ≤ n then 149
  else 100

def tenthCubeLoEven (n : ℕ) : ℕ :=
  if 44000000000000 ≤ n then 12388
  else if 26000000000000 ≤ n then 10580
  else if 18000000000000 ≤ n then 9475
  else if 14000000000000 ≤ n then 8786
  else if 11000000000000 ≤ n then 8173
  else 3981

def primeAvgHi1e6Even (d : ℕ) : ℕ :=
  let ph := d.totient
  let tot := ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      let c := (divOut p 7 d).totient - 2
      let s := ceilDiv (1227 * 10 ^ 6) (if p = 2 then 1370 else 10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1))
      c * logHi p * s
    else 0
  ceilDiv tot (ph * 10 ^ 6)

def checkSlabEven (xl xr d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3360 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHi1e6Even d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50170000 + 8 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  let s6 := sixthLoEven xl
  let s4 := Nat.sqrt sx_lo
  let s10 := tenthCubeLoEven xl
  let theta_sub := 2394296 + ceilDiv (2 * logHi xr + 1040000) s6 + ceilDiv 1400000 s4 + ceilDiv (2 * logHi xr) s10
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 3 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    0 < s6 ∧ s6 ^ 6 ≤ xl ∧
    0 < s4 ∧ s4 ^ 4 ≤ xl ∧
    0 < s10 ∧ s10 ^ 10 ≤ xl ^ 3 ∧
    Z_tot + extra + smooth + theta_sub ≤ target)

def slabsEven : ℕ → List (ℕ × ℕ)
  | 12 => [(11960000000000, 12123000000000), (12123000000000, 13482000000000), (13482000000000, 31349000000000), (31349000000000, 110000000000000)]
  | 20 => [(11610000000000, 11712000000000), (11712000000000, 12536000000000), (12536000000000, 21392000000000), (21392000000000, 110000000000000)]
  | 24 => [(11710000000000, 11856000000000), (11856000000000, 13074000000000), (13074000000000, 28212000000000), (28212000000000, 110000000000000)]
  | 28 => [(11610000000000, 11719000000000), (11719000000000, 12601000000000), (12601000000000, 22284000000000), (22284000000000, 110000000000000)]
  | 36 => [(11710000000000, 11831000000000), (11831000000000, 12816000000000), (12816000000000, 24049000000000), (24049000000000, 110000000000000)]
  | 40 => [(11460000000000, 11582000000000), (11582000000000, 12569000000000), (12569000000000, 23829000000000), (23829000000000, 110000000000000)]
  | 44 => [(11680000000000, 11785000000000), (11785000000000, 12634000000000), (12634000000000, 21827000000000), (21827000000000, 110000000000000)]
  | 48 => [(11630000000000, 11741000000000), (11741000000000, 12639000000000), (12639000000000, 22534000000000), (22534000000000, 110000000000000)]
  | 52 => [(11710000000000, 11827000000000), (11827000000000, 12777000000000), (12777000000000, 23459000000000), (23459000000000, 110000000000000)]
  | 56 => [(11460000000000, 11596000000000), (11596000000000, 12703000000000), (12703000000000, 25915000000000), (25915000000000, 110000000000000)]
  | 60 => [(11240000000000, 11368000000000), (11368000000000, 12412000000000), (12412000000000, 24762000000000), (24762000000000, 110000000000000)]
  | 68 => [(11750000000000, 11884000000000), (11884000000000, 12997000000000), (12997000000000, 26257000000000), (26257000000000, 110000000000000)]
  | 72 => [(11570000000000, 11733000000000), (11733000000000, 13075000000000), (13075000000000, 30578000000000), (30578000000000, 110000000000000)]
  | 76 => [(11760000000000, 11885000000000), (11885000000000, 12921000000000), (12921000000000, 24901000000000), (24901000000000, 110000000000000)]
  | 80 => [(11380000000000, 11541000000000), (11541000000000, 12878000000000), (12878000000000, 30318000000000), (30318000000000, 110000000000000)]
  | 84 => [(11270000000000, 11398000000000), (11398000000000, 12458000000000), (12458000000000, 25037000000000), (25037000000000, 110000000000000)]
  | 88 => [(11490000000000, 11601000000000), (11601000000000, 12494000000000), (12494000000000, 22291000000000), (22291000000000, 110000000000000)]
  | 92 => [(11770000000000, 11880000000000), (11880000000000, 12787000000000), (12787000000000, 22766000000000), (22766000000000, 110000000000000)]
  | 96 => [(11580000000000, 11710000000000), (11710000000000, 12767000000000), (12767000000000, 25130000000000), (25130000000000, 110000000000000)]
  | 100 => [(11510000000000, 11640000000000), (11640000000000, 12697000000000), (12697000000000, 25094000000000), (25094000000000, 110000000000000)]
  | 104 => [(11500000000000, 11621000000000), (11621000000000, 12598000000000), (12598000000000, 23656000000000), (23656000000000, 110000000000000)]
  | _ => []

set_option maxHeartbeats 0 in
theorem slabsEven_checked :
    ∀ q ∈ [12, 20, 24, 28, 36, 40, 44, 48, 52, 56, 60, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104], ∀ s ∈ slabsEven q,
      9000000000000 ≤ s.1 ∧ checkSlabEven s.1 s.2 q = true := by decide +kernel

section Analytic
noncomputable section

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux


-- Analytic estimates adapted from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19.
/-! ### Part 5: All-Character Hadamard 4-Pole Bound & Unified Slab Verifier -/

private def harmLo (p q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 60, (10 ^ 9 * q) / (p + j * q)

private def digUb1e9 (p q : ℕ) : ℤ :=
  1000 * (logHi (p + 60 * q) : ℤ) - 1000 * (logLo q : ℤ) - (harmLo p q : ℤ)

private lemma digUb1e9_checks :
    digUb1e9 5 8 + digUb1e9 9 8 ≤ -1824688000 ∧
    digUb1e9 3 2 + digUb1e9 2 1 ≤ 475556000 ∧
    digUb1e9 4 1 + digUb1e9 9 2 ≤ 2660636000 ∧
    digUb1e9 25 1 + digUb1e9 51 2 ≤ 6429480000 := by decide +kernel

def primePoleSumEven (d : ℕ) : ℝ :=
  ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
        ((1227 / 1000 : ℝ) / ((if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)) - 1) +
         (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
         ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1))
    else 0

private lemma all_char_hadamard_4pole_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (Z : DirichletCharacter ℂ d → Finset ℂ)
    (hZ : ∀ χ : DirichletCharacter ℂ d, ∀ s ∈ Z χ,
      0 < s.re ∧ s.re < 1 ∧
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.LFunction s = 0)) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) ≤
      (2242 / 1000 : ℝ) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
      (d.totient : ℝ) * (293973 / 100000 : ℝ) + (6688676 / 1000000 : ℝ) + primePoleSumEven d := by
  classical
  have hL1 : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ ψ : DirichletCharacter ℂ m, ψ.LFunction = riemannZeta := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
    rw [hψ]; exact DirichletCharacter.LFunction_modOne_eq
  have heven_prim : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.Even ↔ χ.Even) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hd1 : 1 ≤ d := by omega
    have hcop : Nat.Coprime (d - 1) d := by
      rw [Nat.coprime_self_sub_left hd1]; exact Nat.coprime_one_left d
    have hneg_eq : χ.primitiveCharacter (-1 : ZMod χ.conductor) = χ (-1 : ZMod d) := by
      have h1 : ((d - 1 : ℕ) : ZMod d) = (-1 : ZMod d) := by
        rw [Nat.cast_sub hd1, ZMod.natCast_self, zero_sub, Nat.cast_one]
      have h2 : ((d - 1 : ℕ) : ZMod χ.conductor) = (-1 : ZMod χ.conductor) := by
        rw [Nat.cast_sub hd1, (ZMod.natCast_eq_zero_iff d χ.conductor).mpr χ.conductor_dvd_level,
          zero_sub, Nat.cast_one]
      rw [← h1, ← h2]
      simpa using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
    change χ.primitiveCharacter (-1 : ZMod χ.conductor) = 1 ↔ χ (-1 : ZMod d) = 1
    rw [hneg_eq]
  -- Single-pole all-character bound
  have h_pole_all : ∀ a : ℝ, 1 / 2 < a →
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) +
        (1 / (a - 1 / 2) + 1 / (a + 1 / 2)) +
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) := by
    intro a ha
    have hper : ∀ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) +
        (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) +
        (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) := by
      intro χ
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp_rw [sq_abs]
      by_cases hχ1 : χ = 1
      · have hq1 : χ.conductor = 1 := by subst hχ1; exact DirichletCharacter.conductor_one
        have hLeq : χ.primitiveCharacter.LFunction = riemannZeta := hL1 hq1 χ.primitiveCharacter
        have hZζ : ∀ s ∈ Z χ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := fun s hs => by
          have := hZ χ s hs; rwa [hLeq] at this
        have hζ := hadamard_riemannZeta hGRH ha (Z χ) hZζ
        have hev1 : χ.Even := by
          subst hχ1
          change (1 : DirichletCharacter ℂ d) (-1 : ZMod d) = 1
          exact MulChar.one_apply isUnit_one.neg
        rw [hLeq, hq1, Nat.cast_one, Real.log_one, zero_sub, ite_eq_left hev1, add_zero, ite_eq_left hχ1]
        linarith only [hζ]
      · have hq2 : 2 ≤ χ.conductor := two_le_conductor_of_ne_one χ hχ1
        have hprim := hadamard_primitive_dirichlet hGRH hq2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive ha
          (Z χ) (hZ χ)
        have hq0 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast (by omega : 0 < χ.conductor)
        have hlogdiv : Real.log ((χ.conductor : ℝ) / Real.pi) = Real.log (χ.conductor : ℝ) - Real.log Real.pi :=
          Real.log_div hq0.ne' Real.pi_pos.ne'
        have hev_iff : χ.primitiveCharacter.Even ↔ χ.Even := heven_prim χ
        have hite_ev : (if χ.primitiveCharacter.Even then (0 : ℝ) else 1) = if χ.Even then (0 : ℝ) else 1 := by
          by_cases h : χ.Even
          · rw [ite_eq_left (hev_iff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h (hev_iff.mp hp)), ite_eq_right h]
        rw [hlogdiv, hite_ev] at hprim
        rw [ite_eq_right hχ1, add_zero]
        exact hprim
    have hsum_all := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper χ
    simp only [Finset.sum_add_distrib] at hsum_all
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have ht1 : ∑ χ : DirichletCharacter ℂ d, (1 / 2 : ℝ) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) =
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, (sum_log_conductor_eq (d := d)).1,
        Finset.sum_const, hcard_univ, nsmul_eq_mul]
    have ht2 : ∑ χ : DirichletCharacter ℂ d,
          (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) := by
      obtain ⟨hcE, hcO, h2φ⟩ := card_even_odd_char (d := d) hd3
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun χ : DirichletCharacter ℂ d => χ.Even)]
      have hE_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_left (Finset.mem_filter.mp hχ).2, add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcE, nsmul_eq_mul]
      have hO_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_right (Finset.mem_filter.mp hχ).2]
          congr 3; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcO, nsmul_eq_mul]
      have h2φR : (2 : ℝ) * ((d.totient / 2 : ℕ) : ℝ) = (d.totient : ℝ) := by exact_mod_cast h2φ
      rw [hE_sum, hO_sum, ← h2φR]; ring
    have ht3 : ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) ≤
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) :=
      sum_logDeriv_prim_le (d := d) (σ := 1 / 2 + a) (by linarith)
    have ht4 : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) =
        1 / (a - 1 / 2) + 1 / (a + 1 / 2) := by
      simp
    linarith only [hsum_all, ht1, ht2, ht3, ht4]
  -- Digamma bounds via digUb1e9
  have hdig_nat : ∀ p q : ℕ, 0 < p → 0 < q →
      (Complex.digamma (((p : ℝ) / (q : ℝ)) : ℂ)).re ≤ (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) := by
    intro p q hp hq
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 := digamma_re_le_shift (x := (p : ℝ) / (q : ℝ)) (by positivity) 60
    have hlog_eq : Real.log ((p : ℝ) / (q : ℝ) + (60 : ℕ)) =
        Real.log ((p + 60 * q : ℕ) : ℝ) - Real.log (q : ℝ) := by
      rw [← Real.log_div (by positivity) hqR.ne']
      congr 1; push_cast; field_simp [hqR.ne']
    have hlog_hi := (logLo_le_log_le_logHi (n := p + 60 * q) (by omega)).2
    have hlog_lo := (logLo_le_log_le_logHi (n := q) (by omega)).1
    have hharm : (harmLo p q : ℝ) / (10 ^ 9 : ℝ) ≤ ∑ j ∈ Finset.range 60, 1 / ((p : ℝ) / (q : ℝ) + (j : ℝ)) := by
      unfold harmLo
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden_pos : (0 : ℝ) < (p : ℝ) + (j : ℝ) * (q : ℝ) := by positivity
      have hdm : (((10 ^ 9 * q) / (p + j * q) : ℕ) : ℝ) * ((p + j * q : ℕ) : ℝ) ≤ ((10 ^ 9 * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (10 ^ 9 * q) (p + j * q)
      push_cast at hdm
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hident : ((p : ℝ) / (q : ℝ) + (j : ℝ)) * (q : ℝ) = (p : ℝ) + (j : ℝ) * (q : ℝ) := by
        field_simp [hqR.ne']
      nlinarith only [hdm, hident, hqR]
    have hdig_cast : (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) =
        ((logHi (p + 60 * q) : ℝ) - (logLo q : ℝ)) / 1000000 - (harmLo p q : ℝ) / (10 ^ 9 : ℝ) := by
      unfold digUb1e9; push_cast; ring
    have harg : ((((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)) :=
      Complex.ofReal_div (p : ℝ) (q : ℝ)
    rw [harg] at h1
    linarith only [h1, hlog_eq, hlog_hi, hlog_lo, hharm, hdig_cast]
  obtain ⟨hd0c, hd1c, hd2c, hd3c⟩ := digUb1e9_checks
  have hdig0 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ -114043 / 250000 := by
    have ha := hdig_nat 5 8 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 8 (by norm_num) (by norm_num)
    have hc : (digUb1e9 5 8 : ℝ) + (digUb1e9 9 8 : ℝ) ≤ -1824688000 := by exact_mod_cast hd0c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig1 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 118889 / 1000000 := by
    have ha := hdig_nat 3 2 (by norm_num) (by norm_num)
    have hb := hdig_nat 2 1 (by norm_num) (by norm_num)
    have hc : (digUb1e9 3 2 : ℝ) + (digUb1e9 2 1 : ℝ) ≤ 475556000 := by exact_mod_cast hd1c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig2 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 665159 / 1000000 := by
    have ha := hdig_nat 4 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 4 1 : ℝ) + (digUb1e9 9 2 : ℝ) ≤ 2660636000 := by exact_mod_cast hd2c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig3 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 160737 / 100000 := by
    have ha := hdig_nat 25 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 51 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 25 1 : ℝ) + (digUb1e9 51 2 : ℝ) ≤ 6429480000 := by exact_mod_cast hd3c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  -- Apply h_pole_all to the 4 poles
  have hp0 := h_pole_all (3 / 4) (by norm_num)
  have hp1 := h_pole_all (5 / 2) (by norm_num)
  have hp2 := h_pole_all (15 / 2) (by norm_num)
  have hp3 := h_pole_all (99 / 2) (by norm_num)
  -- Prime sum bound across the 4 poles
  have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]
    tauto
  have hprime_comb :
      (1227 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
      (573 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1))) +
      (937 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1))) +
      (1747 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) ≤
      primePoleSumEven d := by
    unfold primePoleSumEven
    rw [hpf_eq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpd : p ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2N : 2 ≤ p := hp_prime.two_le
    have hdivOut_eq : d / p ^ d.factorization p = divOut p 7 d := by
      have hlt : d < p ^ 7 := by
        have h27 : (2 : ℕ) ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp2N 7
        omega
      obtain ⟨hr1, hndvd, k, hk⟩ := divOut_spec hp2N (by omega) hlt
      have hfac_eq : d.factorization p = k := by
        rw [hk, Nat.factorization_mul (pow_ne_zero k hp_prime.ne_zero) (by omega),
          Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      conv_lhs => rw [hfac_eq, hk]
      exact Nat.mul_div_cancel_left _ (pow_pos hp_prime.pos k)
    rw [hdivOut_eq]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2N
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hpR])
    let lb0 : ℝ := if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)
    have hrpow0 : lb0 ≤ (p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) := by
      have heq : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
      rw [heq]
      have h4 : lb0 ^ 4 ≤ ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith only [hpR])]
        norm_num
        by_cases hp2 : p = 2
        · subst hp2; dsimp [lb0]; norm_num
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          dsimp [lb0]; rw [if_neg hp2]
          have h131 : (131 / 100 : ℝ) ^ 4 ≤ 3 := by norm_num
          have hp4 : 0 ≤ (p : ℝ) ^ 4 := by positivity
          calc ((131 / 100 : ℝ) * (p : ℝ)) ^ 4 = (131 / 100 : ℝ) ^ 4 * (p : ℝ) ^ 4 := by ring
            _ ≤ 3 * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h131 hp4
            _ ≤ (p : ℝ) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hp3 hp4
            _ = (p : ℝ) ^ 5 := by ring
      by_contra hlt
      have hlt' : (p : ℝ) ^ (5 / 4 : ℝ) < lb0 := lt_of_not_ge hlt
      have hlt4 : ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 < lb0 ^ 4 :=
        pow_lt_pow_left₀ hlt' (Real.rpow_nonneg (by linarith only [hpR]) _) (by norm_num)
      linarith only [h4, hlt4]
    have hrpow1 : (p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) = (p : ℝ) ^ 3 := by
      rw [show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow2 : (p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) = (p : ℝ) ^ 8 := by
      rw [show (1 / 2 : ℝ) + 15 / 2 = (8 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow3 : (p : ℝ) ^ 8 ≤ (p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) + 99 / 2 = (50 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ (by linarith only [hpR]) (by norm_num)
    have hden0 : 0 < lb0 - 1 := by
      dsimp [lb0]
      split_ifs
      · norm_num
      · linarith only [hpR]
    have hden1 : 0 < (p : ℝ) ^ 3 - 1 := by
      have h23 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hpR 3
      linarith only [h23]
    have hden2 : 0 < (p : ℝ) ^ 8 - 1 := by
      have h28 : (2 : ℝ) ^ 8 ≤ (p : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hpR 8
      linarith only [h28]
    by_cases hgt2 : 2 < (divOut p 7 d).totient
    · rw [if_pos hgt2]
      have hcoef_eq : (((divOut p 7 d).totient : ℝ) - 2) = (((divOut p 7 d).totient - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcoef_eq]
      have h0 : 1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) ≤ 1 / (lb0 - 1) :=
        one_div_le_one_div_of_le hden0 (by linarith only [hrpow0])
      have h3 : 1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) ≤ 1 / ((p : ℝ) ^ 8 - 1) :=
        one_div_le_one_div_of_le hden2 (by linarith only [hrpow3])
      rw [hrpow1, hrpow2]
      have hnn : 0 ≤ (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by positivity
      have hcomb :
          (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
          (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
          (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
          (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
          (1227 / 1000 : ℝ) / (lb0 - 1) +
          (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
          ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by
        have h0' : (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) ≤
            (1227 / 1000 : ℝ) * (1 / (lb0 - 1)) :=
          mul_le_mul_of_nonneg_left h0 (by norm_num)
        have h3' : (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
            (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
        have ha0 : (1227 / 1000 : ℝ) * (1 / (lb0 - 1)) =
            (1227 / 1000 : ℝ) / (lb0 - 1) := by ring
        have ha1 : (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) = (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) := by ring
        have ha2 : (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) + (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) =
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by ring
        linarith only [h0', h3', ha0, ha1, ha2]
      have hmul := mul_le_mul_of_nonneg_left hcomb hnn
      rw [← show (1227 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
          (573 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 3 - 1))) +
          (937 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 8 - 1))) +
          (1747 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) =
          ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) *
            ((1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
             (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
             (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
             (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) by ring] at hmul
      dsimp only [lb0] at hmul
      by_cases hp2eq : p = 2 <;> simp only [hp2eq, ↓reduceIte] at hmul ⊢ <;> exact hmul
    · rw [if_neg hgt2]
      have hcoef_np : (((divOut p 7 d).totient : ℝ) - 2) ≤ 0 := by
        have : (divOut p 7 d).totient ≤ 2 := by omega
        have : ((divOut p 7 d).totient : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      have h0 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have h1 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1) := by rw [hrpow1]; exact div_nonneg hlogp_nn hden1.le
      have h2 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1) := by rw [hrpow2]; exact div_nonneg hlogp_nn hden2.le
      have h3 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have hn0 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h0
      have hn1 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h1
      have hn2 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h2
      have hn3 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h3
      linarith only [hn0, hn1, hn2, hn3]
  -- Combine weighted sum over the 4 poles!
  have hH_split :
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) =
      (1227 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (573 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (937 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (1747 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hφ_nn : (0 : ℝ) ≤ (d.totient : ℝ) := Nat.cast_nonneg _
  have hd_mul0 := mul_le_mul_of_nonneg_left hdig0 hφ_nn
  have hd_mul1 := mul_le_mul_of_nonneg_left hdig1 hφ_nn
  have hd_mul2 := mul_le_mul_of_nonneg_left hdig2 hφ_nn
  have hd_mul3 := mul_le_mul_of_nonneg_left hdig3 hφ_nn
  rw [hH_split]
  linarith only [hp0, hp1, hp2, hp3, hd_mul0, hd_mul1, hd_mul2, hd_mul3, hprime_comb]

private lemma sum_zeros_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 2) (hU_ge : 10000 ≤ 2 / δ)
    (hT12 : (10 ^ 12 : ℝ) ≤ T) (hUT : 7 / 5 * (2 / δ) ≤ T)
    (Zf : DirichletCharacter ℂ d → Finset ℂ)
    (hZf : ∀ χ : DirichletCharacter ℂ d, ∀ z : ℂ,
      z ∈ Zf χ ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         χ.primitiveCharacter.LFunction z = 0)) :
    let φ : ℝ := (d.totient : ℝ)
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) * (φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L +
        0.6280 * avgQ - 0.7286 + 6.688676 / φ + primePoleSumEven d / φ)) := by
  classical
  intro φ L avgQ
  set U : ℝ := 2 / δ
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by have := totient_ge_two_of_three_le hd3; omega : 0 < d.totient)
  have hlogpi_lo : (1.144703 : ℝ) ≤ Real.log Real.pi := by
    have h1 : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have h2 : Real.log (3141592 / 1000000 : ℝ) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) h1
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    have ha := (logLo_le_log_le_logHi (n := 3141592) (by norm_num)).1
    have hb := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
    have ha' : 14960233 ≤ logLo 3141592 := by decide +kernel
    have hb' : logHi 1000000 ≤ 13815530 := by decide +kernel
    have haR : (14960233 : ℝ) ≤ (logLo 3141592 : ℝ) := by exact_mod_cast ha'
    have hbR : (logHi 1000000 : ℝ) ≤ 13815530 := by exact_mod_cast hb'
    push_cast at ha hb; linarith only [h2, ha, hb, haR, hbR]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSumEven d / φ
  have hper_split : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) *
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hZm := hZf χ
    rw [← Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)]
    have hflt_gt : (Zf χ).filter (fun z => ¬ |z.im| ≤ 60) = (Zf χ).filter (fun z => 60 < |z.im|) := by
      ext z; simp [not_le]
    rw [hflt_gt]
    have hlow_part :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
            (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have hm1 := (mellinKernel_bound_half hδ0 hδ12 hre).1
      have hnorm_eq : ‖z‖ = Real.sqrt (1 / 4 + |z.im| ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply, hre, sq_abs]; ring_nf
      have hgrid := grid_majorant_ok (abs_nonneg z.im) hz60
      have hinv : 1 / ‖z‖ ≤ H_poles |z.im| := by rw [hnorm_eq]; exact hgrid
      have hm_le : ‖mellinKernel δ z‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm1, sq_nonneg δ]
      have h1' : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := by
        calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
          _ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := mul_le_mul hm_le hinv (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hhi_part :
        ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
            (analyticOrderNatAt χq.LFunction z : ℝ) *
              (if |z.im| ≤ 7 / 5 * U then
                (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
               else U ^ 2 / |z.im| ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have him0 : 0 < |z.im| := by linarith only [hz60]
      have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hinv : 1 / ‖z‖ ≤ 1 / |z.im| := one_div_le_one_div_of_le him0 hnorm_ge
      have hbound : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) *
          (if |z.im| ≤ 7 / 5 * U then
            (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3) := by
        split_ifs with hleU
        · have hmD := mellinKernel_bound_optionD hδ0 hδ12 hre hz60.le hleU
          have hpoly_nn : 0 ≤ 1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4 := by
            have hu_nn : 0 ≤ |z.im| / U := div_nonneg him0.le (by linarith only [hU_ge])
            have hu14 : |z.im| / U ≤ 7 / 5 := by rw [div_le_iff₀ (by linarith only [hU_ge])]; exact hleU
            have hu2 : (|z.im| / U) ^ 2 ≤ 49 / 25 := by nlinarith only [hu_nn, hu14]
            nlinarith only [hu2, pow_nonneg hu_nn 4]
          have hmD' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) *
              (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) :=
            hmD.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg δ]) hpoly_nn)
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4)) * (1 / |z.im|) :=
                mul_le_mul hmD' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * ((1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|) := by ring
        · have hm2 := (mellinKernel_bound_half hδ0 hδ12 hre).2 him0
          have hU2 : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
          have hm2' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2 := by
            have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖z‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖z‖ ^ 2 := by
              rw [← hU2]; ring
            rw [h1] at hm2
            exact hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [him0, hnorm_ge]))
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2) * (1 / |z.im|) :=
                mul_le_mul hm2' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * (U ^ 2 / |z.im| ^ 3) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hH_split_z :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| =
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) := by
      have := Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)
        (fun z => (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|)
      rw [hflt_gt] at this; linarith only [this]
    have htail_H := tail_H_lower_3line_bound χq hχq hT12 (Zf χ) hZm
    have htail_w := tail_w_upper_optionD_bound χq hχq hU_ge hUT (Zf χ) hZm
    have hc8 : 0 ≤ 1 + δ ^ 2 / 8 := by positivity
    have hsum_in :
        (∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) +
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) *
          (if |z.im| ≤ 7 / 5 * U then (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3)) ≤
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
        ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
          0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760) := by
      linarith only [hH_split_z, htail_H, htail_w]
    have hmul := mul_le_mul_of_nonneg_left hsum_in hc8
    linarith only [hlow_part, hhi_part, hmul]
  have hsum_χ := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper_split χ
  rw [← Finset.mul_sum] at hsum_χ
  have hhad := all_char_hadamard_4pole_bound hGRH hd3 hd105 Zf fun χ s hs => by
    have h := (hZf χ s).mp hs
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hQsum : ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) = φ * avgQ := by
    rw [(sum_log_conductor_eq (d := d)).1]; dsimp [avgQ]; field_simp [hφ0.ne']
  have hinner :
      ∑ χ : DirichletCharacter ℂ d,
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) ≤ φ * Z_core := by
    have hrearr :
        ∑ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) +
        ((1 / Real.pi) * L - 1.6140) * (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ)) +
        φ * ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) +
          ((1 / Real.pi) * L - 1.6140) * Real.log (χ.conductor : ℝ) +
          ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := fun χ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      rfl
    rw [hrearr, hQsum]
    have hhad' :
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) ≤
        2.242 * (φ * avgQ - φ * Real.log Real.pi) + φ * 2.93973 + 6.688676 + primePoleSumEven d := by
      have hcond_eq : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) = φ * avgQ := by
        dsimp [avgQ]; field_simp [hφ0.ne']
      rw [hcond_eq] at hhad
      norm_num at hhad ⊢
      exact hhad
    have hbase_le : φ * (2.93973 - 2.242 * Real.log Real.pi - 1.1020) ≤ φ * (-0.7286) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0.le
      linarith only [hlogpi_lo]
    have hZ_alg : φ * Z_core =
        φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ - 0.7286) +
        6.688676 + primePoleSumEven d := by
      dsimp [Z_core]; field_simp [hφ0.ne']
    linarith only [hhad', hbase_le, hZ_alg]
  exact hsum_χ.trans (mul_le_mul_of_nonneg_left hinner (by positivity))

private lemma smoothed_char_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (hpf3 : d.primeFactors.card ≤ 3)
    {x y δ T : ℝ} (hx : (9000000000000 : ℝ) ≤ x)
    (hδ_eq : δ = 4 * (d.totient : ℝ) / Real.sqrt x) (hT_eq : T = x ^ 2)
    (hyl : x * Real.exp (-δ) ≤ y) (hyh : y ≤ x * Real.exp δ)
    (χ : DirichletCharacter ℂ d) :
    ∃ Z : Finset ℂ,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
       ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
           ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
         (if χ = 1 then ((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) else 0)‖ ≤
         Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
         (50.17 + 8 * Real.log x)) := by
  classical
  set φ : ℝ := (d.totient : ℝ)
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 105 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd105
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    rw [hδ_eq, div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by rw [hT_eq]; nlinarith only [hx]
  have hT2 : 2 ≤ T := by linarith only [hT12]
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hy2 : 2 ≤ y := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    nlinarith only [he, hyl, hx, hδ_le]
  have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
      rw [Real.sqrt_mul hx0.le]
      congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    rw [← hsq]; exact Real.sqrt_le_sqrt hyh
  have hlogy_ub : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hyh (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogy_ub2 : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have h1 : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy0 hyh
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h1, hδ0]
  have hlogd_hi : Real.log (d : ℝ) ≤ 4.66 := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : logHi 105 ≤ 4653969 := by decide +kernel
    have h3R : (logHi 105 : ℝ) ≤ 4653969 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  let M_fn : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have h_one_explicit : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
      ∃ Z : Finset ℂ,
        (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * ψ (n : ZMod m)) -
          (M_fn : ℂ) +
          ∑ z ∈ Z, ((analyticOrderNatAt ψ.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
          32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
            (50 + 5 * (Real.log y + δ - 1 / 8)) := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext z; rw [Subsingleton.elim z 1]; simp
    subst hψ
    exact smoothed_explicit_sharp_one hGRH hy2 hδ0 hδ12 hT2
  set q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 3 * (Real.log x + 2 * δ) := by
    have hpfR : (d.primeFactors.card : ℝ) ≤ 3 := by exact_mod_cast hpf3
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith only [this, hy2])
    exact mul_le_mul hpfR hlogy_ub hlog_nn (by norm_num)
  have hgm_small : ∀ q' : ℕ, q' ≤ d →
      32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
    intro q' hq'
    have hexp_d : Real.exp δ ≤ 2 := by
      have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12
      nlinarith only [h1, hδ0, hδ_le]
    have hsy_exp : Real.sqrt y * Real.exp (δ / 2) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y * Real.exp (δ / 2) ≤ Real.sqrt x * Real.exp (δ / 2) * Real.exp (δ / 2) :=
            mul_le_mul_of_nonneg_right hsy_le (Real.exp_pos _).le
        _ = Real.sqrt x * Real.exp δ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.sqrt x * 2 := mul_le_mul_of_nonneg_left hexp_d hsx_pos.le
        _ = 2 * Real.sqrt x := by ring
    have hlog_ub : Real.log ((q' : ℝ) * T) + 6 ≤ x := by
      have hqR : (q' : ℝ) ≤ 105 := by exact_mod_cast (hq'.trans hd105)
      have hlogT : Real.log T ≤ 4 * Real.sqrt x := by
        have hT4 : Real.log T = 4 * Real.log (Real.sqrt x) := by
          rw [hT_eq, ← Real.sq_sqrt hx0.le, show (Real.sqrt x ^ 2) ^ 2 = Real.sqrt x ^ 4 by ring, Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsx_pos
        linarith only [hT4, h2]
      have hlogqT : Real.log ((q' : ℝ) * T) ≤ Real.log (105 * T) := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp only [Nat.cast_zero, zero_mul, Real.log_zero]; exact Real.log_nonneg (by nlinarith only [hT2])
        · have hqp : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          exact Real.log_le_log (mul_pos hqp (by positivity)) (mul_le_mul_of_nonneg_right hqR (by positivity))
      have h100T : Real.log (105 * T) = Real.log 105 + Real.log T := Real.log_mul (by norm_num) (by positivity)
      have h100 : Real.log 105 ≤ 105 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 105)]
      have h4sx : 4 * Real.sqrt x + 111 ≤ x := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
        nlinarith only [hsq, hsx_ge]
      linarith only [hlogT, hlogqT, h100T, h100, h4sx]
    have hden_ge : 64 * x ^ 3 ≤ δ ^ 2 * T ^ 2 := by
      have h1 : δ ^ 2 * T ^ 2 = (4 * φ) ^ 2 * x ^ 3 := by
        rw [hδ_eq, hT_eq, div_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
      have h64 : (64 : ℝ) ≤ (4 * φ) ^ 2 := by nlinarith only [hφ2]
      rw [h1]; exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hx0.le 3)
    have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) ≤ 64 * Real.sqrt x * x := by
      have h1 : 32 * (Real.sqrt y * Real.exp (δ / 2)) ≤ 64 * Real.sqrt x := by linarith only [hsy_exp]
      have hlog_nn : 0 ≤ Real.log ((q' : ℝ) * T) + 6 := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp
        · have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          have hqT1 : (1 : ℝ) ≤ (q' : ℝ) * T := by nlinarith only [hq1, hT2]
          linarith only [Real.log_nonneg hqT1]
      calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6)
          = (32 * (Real.sqrt y * Real.exp (δ / 2))) * (Real.log ((q' : ℝ) * T) + 6) := by ring
        _ ≤ (64 * Real.sqrt x) * x := mul_le_mul h1 hlog_ub hlog_nn (by positivity)
        _ = 64 * Real.sqrt x * x := by ring
    calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2)
        ≤ (64 * Real.sqrt x * x) / (64 * x ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
          have hx2_big : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
          have hx3 : 64 * Real.sqrt x * x ≤ 64 * x ^ 2 := by nlinarith only [hsx_le_x, hx0]
          nlinarith only [hx3, hx2_big, hx]
  have hZs_norm : ∀ (Z : Finset ℂ),
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χq.LFunction z = 0) →
      ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
    intro Z hZm
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ :=
          norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rcases (hZm z).mp hz with ⟨h0, h1, _, hzero⟩
          have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_of_re_eq_half hy0 hre]
          ring
  have hnorm3 : ∀ u v w : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    intro u v w
    have h1 : u = (u - v) + (v + w) - w := by ring
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by dsimp [q]; subst hχ1; exact DirichletCharacter.conductor_one
    obtain ⟨Z, hZm, hZb⟩ := h_one_explicit hq1 χq
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_left hχ1]
    have hgm1 : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
      simpa using hgm_small 1 (by omega)
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) - (M_fn : ℂ))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)) - (M_fn : ℂ))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    rw [sub_sub_sub_cancel_right] at htri
    linarith only [htri, heuler, heuler_ub, hZb, hgm1, hlogy_ub2, hzs, hδ_le]
  · have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hqd : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    obtain ⟨Z, hZm, hZb⟩ := smoothed_explicit_sharp hGRH hq2 hqd χq hχq hy2 hδ0 hδ12 hT2
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_right hχ1, sub_zero]
    have hgm2 := hgm_small q hqd
    have hlow8 : (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 ≤ 50 := by
      have h1 := zeroSum_bound_8 (qmax := d) (by omega)
      linarith only [h1, hlogd_hi]
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    linarith only [htri, heuler, heuler_ub, hZb, hgm2, hlow8, hlogy_ub2, hzs, hδ_le]

lemma psiAP_abs_le_of_all_hadamard (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (hpf3 : d.primeFactors.card ≤ 3)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (9000000000000 : ℝ) ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let δ : ℝ := 4 * φ / Real.sqrt x
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    |psiAP x d a - x / φ| ≤
      Real.sqrt x * (
        (1 + 0.55 * δ) *
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
           0.7286 + 6.688676 / φ + primePoleSumEven d / φ) +
        (50.17 + 8 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * δ)) := by
  classical
  intro φ δ L avgQ
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hsx_ge : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 105 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd105
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ]; rw [div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  set U : ℝ := 2 / δ
  have hU_ge : 10000 ≤ U := by
    dsimp [U, δ]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * φ / Real.sqrt x ≤ 420 / 3000000 := by
      calc 4 * φ / Real.sqrt x ≤ 420 / Real.sqrt x := by gcongr; linarith only [hφ100]
        _ ≤ 420 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  set T : ℝ := x ^ 2
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by dsimp [T]; nlinarith only [hx]
  have hUT : 7 / 5 * U ≤ T := by
    have hU_le_sx : U ≤ Real.sqrt x := by
      dsimp [U, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hφ2, hsx_pos]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    dsimp [T]; nlinarith only [hU_le_sx, hsx_le_x, hx]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSumEven d / φ
  let S_ap (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
  let M_fn (y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have hap_y : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * S_ap y - M_fn y| ≤ φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x) := by
    intro y hyl hyh
    have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
      have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
        rw [Real.sqrt_mul hx0.le]
        congr 1
        refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
        rw [← Real.exp_add]; ring_nf
      rw [← hsq]; exact Real.sqrt_le_sqrt hyh
    have hex_char : ∀ χ : DirichletCharacter ℂ d,
        ∃ Z : Finset ℂ,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
           ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
               ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             (if χ = 1 then (M_fn y : ℂ) else 0)‖ ≤
             Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.17 + 8 * Real.log x)) := fun χ => by
      obtain ⟨Z, hZ1, hZ2⟩ := smoothed_char_all_hadamard hGRH hd3 hd105 hpf3 hx rfl rfl hyl hyh χ
      refine ⟨Z, hZ1, ?_⟩
      convert hZ2
    choose Zf hZf using hex_char
    have hZ_all_sum := sum_zeros_all_hadamard hGRH hd3 hd105 hδ0 hδ12 hU_ge hT12 hUT Zf (fun χ => (hZf χ).1)
    dsimp only at hZ_all_sum
    have hZ_core_nn : 0 ≤ φ * Z_core := by
      have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) :=
        Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun z _ => by positivity
      have hle : 0 ≤ (1 + δ ^ 2 / 8) * (φ * Z_core) := hnn.trans hZ_all_sum
      have hc8 : 0 < 1 + δ ^ 2 / 8 := by positivity
      nlinarith only [hle, hc8]
    have hfac_le : Real.sqrt y * (1 + δ ^ 2 / 8) ≤ Real.sqrt x * (1 + 0.55 * δ) := by
      have hexp2 : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 := by
        have h1 := exp_sub_one_le_of_nonneg_le_half (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
        linarith only [h1]
      have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
        have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
        have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ / 2 + (3 / 8) * δ ^ 2 + (1 / 16) * δ ^ 3 + (1 / 32) * δ ^ 4 := by ring
        have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ_le]
        have hd3 : δ ^ 3 ≤ δ / 10000 := by nlinarith only [hδ0, hδ_le, hd2]
        have hd4 : δ ^ 4 ≤ δ / 1000000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [h1, hexp_alg, hd2, hd3, hd4, hδ0]
      calc Real.sqrt y * (1 + δ ^ 2 / 8)
          ≤ (Real.sqrt x * Real.exp (δ / 2)) * (1 + δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hsy_le (by positivity)
        _ = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) := mul_le_mul_of_nonneg_left hprod hsx_pos.le
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have horth := smooth_orthogonality (d := d) ha y δ
    have hS_ap_eq : ((φ * S_ap y - M_fn y : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
           if χ = 1 then (M_fn y : ℂ) else 0) := by
      have hSapC : ((φ * S_ap y : ℝ) : ℂ) =
          (d.totient : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            if Nat.ModEq d n a then
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
            else 0 := by
        dsimp [φ, S_ap]; push_cast; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
      have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        have hinv : IsUnit (a : ZMod d)⁻¹ := by rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
        exact MulChar.one_apply hinv
      have hM_sum : ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * (if χ = 1 then (M_fn y : ℂ) else 0) =
          (M_fn y : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
        · rw [ha1, one_mul, ite_eq_left rfl]
        · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Complex.ofReal_sub, hSapC, horth]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum]
    have habs_norm : |φ * S_ap y - M_fn y| = ‖((φ * S_ap y - M_fn y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hS_ap_eq]
    calc ‖∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ d, ‖χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ d,
            (Real.sqrt y * (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
              ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.17 + 8 * Real.log x)) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)).trans (hZf χ).2
      _ = Real.sqrt y * (∑ χ : DirichletCharacter ℂ d,
            (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
             ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖)) +
          φ * (50.17 + 8 * Real.log x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * (φ * Z_core)) + φ * (50.17 + 8 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hZ_all_sum (Real.sqrt_nonneg y)) le_rfl
      _ = (Real.sqrt y * (1 + δ ^ 2 / 8)) * (φ * Z_core) + φ * (50.17 + 8 * Real.log x) := by ring
      _ ≤ (Real.sqrt x * (1 + 0.55 * δ)) * (φ * Z_core) + φ * (50.17 + 8 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hfac_le hZ_core_nn) le_rfl
      _ = φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x) := by
          field_simp [hsx_pos.ne']
  -- Combine upper (y = x exp δ) and lower (y = x exp(-δ)) bounds!
  have hsw := smoothPhi_ap_sandwich hx2 hδ0 d a
  have hsinh_eq : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 =
      ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2))) ^ 2 := by ring
  have hsinh_lo : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    rw [hsinh_eq]; exact sinh_div_sq_ge_one (by linarith only [hδ0])
  have hsinh_hi : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    rw [hsinh_eq]
    have h := sinh_div_sq_le (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
    linarith only [h, show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring]
  have hxd_eq : x * δ = 4 * φ * Real.sqrt x := by
    dsimp [δ]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [mul_div_assoc', div_eq_iff hsx_pos.ne', mul_assoc, hsq]
    ring
  rw [abs_le]
  constructor
  · -- Lower bound: y = x * Real.exp (-δ)
    have hy_lo := hap_y (x * Real.exp (-δ)) le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le)
    have hlow1 := (abs_le.mp hy_lo).1
    have hM_lo : x * (1 - δ) ≤ M_fn (x * Real.exp (-δ)) := by
      dsimp [M_fn]
      have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have h1 : x * (1 - δ) ≤ x * Real.exp (-δ) := mul_le_mul_of_nonneg_left he hx0.le
      calc x * (1 - δ) ≤ x * Real.exp (-δ) * 1 := by linarith only [h1]
        _ ≤ x * Real.exp (-δ) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsinh_lo (by positivity)
    have hS_le_psi : S_ap (x * Real.exp (-δ)) ≤ psiAP x d a := hsw.1
    have hφS_le : φ * S_ap (x * Real.exp (-δ)) ≤ φ * psiAP x d a := mul_le_mul_of_nonneg_left hS_le_psi hφ0.le
    have hcomb : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) ≤
        φ * psiAP x d a - x := by
      have h4_le : x * δ ≤ φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by
        rw [hxd_eq]
        have hpos : 0 < φ * Real.sqrt x := mul_pos hφ0 hsx_pos
        nlinarith only [hpos, hδ0]
      linarith only [hlow1, hM_lo, hφS_le, h4_le]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        -(Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) := by
      field_simp [hφ0.ne']
    have hrhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]
  · -- Upper bound: y = x * Real.exp δ
    have hy_hi := hap_y (x * Real.exp δ) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le) le_rfl
    have hhi1 := (abs_le.mp hy_hi).2
    have hM_hi : M_fn (x * Real.exp δ) ≤ x + x * δ * (1 + 1.2 * δ) := by
      dsimp [M_fn]
      have he : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
        have := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12; linarith
      have h1 : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤
          (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
        mul_le_mul he hsinh_hi (by positivity) (by positivity)
      have h2 : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) ≤ 1 + δ * (1 + 1.2 * δ) := by
        have hd3 : δ ^ 3 ≤ δ ^ 2 / 100 := by nlinarith only [hδ0, hδ_le]
        have hd4 : δ ^ 4 ≤ δ ^ 2 / 10000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [hd3, hd4, sq_nonneg δ, show (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ + (9 / 8) * δ ^ 2 + (1 / 8) * δ ^ 3 + (1 / 8) * δ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hx0.le
      linarith only [h3, show x * (Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2) =
          x * Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 by ring]
    have hpsi_le_S : psiAP x d a ≤ S_ap (x * Real.exp δ) := hsw.2
    have hφpsi_le : φ * psiAP x d a ≤ φ * S_ap (x * Real.exp δ) := mul_le_mul_of_nonneg_left hpsi_le_S hφ0.le
    have hcomb : φ * psiAP x d a - x ≤
        φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      have h4_eq : x * δ * (1 + 1.2 * δ) = φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by rw [hxd_eq]; ring
      linarith only [hhi1, hM_hi, hφpsi_le, h4_eq]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    have hrhs : (φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]

theorem slabsEven_cover {q n : ℕ} (hq : Even4AP.Good q)
    (h : Even4AP.threshold q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabsEven q, s.1 ≤ n ∧ n ≤ s.2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 11960000000000 ≤ n at h
    by_cases u : n ≤ 12123000000000
    · exact ⟨(11960000000000, 12123000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 13482000000000
    · exact ⟨(12123000000000, 13482000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 31349000000000
    · exact ⟨(13482000000000, 31349000000000), by decide, by omega, by omega⟩
    exact ⟨(31349000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11610000000000 ≤ n at h
    by_cases u : n ≤ 11712000000000
    · exact ⟨(11610000000000, 11712000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12536000000000
    · exact ⟨(11712000000000, 12536000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 21392000000000
    · exact ⟨(12536000000000, 21392000000000), by decide, by omega, by omega⟩
    exact ⟨(21392000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11710000000000 ≤ n at h
    by_cases u : n ≤ 11856000000000
    · exact ⟨(11710000000000, 11856000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 13074000000000
    · exact ⟨(11856000000000, 13074000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 28212000000000
    · exact ⟨(13074000000000, 28212000000000), by decide, by omega, by omega⟩
    exact ⟨(28212000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11610000000000 ≤ n at h
    by_cases u : n ≤ 11719000000000
    · exact ⟨(11610000000000, 11719000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12601000000000
    · exact ⟨(11719000000000, 12601000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 22284000000000
    · exact ⟨(12601000000000, 22284000000000), by decide, by omega, by omega⟩
    exact ⟨(22284000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11710000000000 ≤ n at h
    by_cases u : n ≤ 11831000000000
    · exact ⟨(11710000000000, 11831000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12816000000000
    · exact ⟨(11831000000000, 12816000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 24049000000000
    · exact ⟨(12816000000000, 24049000000000), by decide, by omega, by omega⟩
    exact ⟨(24049000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11460000000000 ≤ n at h
    by_cases u : n ≤ 11582000000000
    · exact ⟨(11460000000000, 11582000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12569000000000
    · exact ⟨(11582000000000, 12569000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 23829000000000
    · exact ⟨(12569000000000, 23829000000000), by decide, by omega, by omega⟩
    exact ⟨(23829000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11680000000000 ≤ n at h
    by_cases u : n ≤ 11785000000000
    · exact ⟨(11680000000000, 11785000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12634000000000
    · exact ⟨(11785000000000, 12634000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 21827000000000
    · exact ⟨(12634000000000, 21827000000000), by decide, by omega, by omega⟩
    exact ⟨(21827000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11630000000000 ≤ n at h
    by_cases u : n ≤ 11741000000000
    · exact ⟨(11630000000000, 11741000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12639000000000
    · exact ⟨(11741000000000, 12639000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 22534000000000
    · exact ⟨(12639000000000, 22534000000000), by decide, by omega, by omega⟩
    exact ⟨(22534000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11710000000000 ≤ n at h
    by_cases u : n ≤ 11827000000000
    · exact ⟨(11710000000000, 11827000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12777000000000
    · exact ⟨(11827000000000, 12777000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 23459000000000
    · exact ⟨(12777000000000, 23459000000000), by decide, by omega, by omega⟩
    exact ⟨(23459000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11460000000000 ≤ n at h
    by_cases u : n ≤ 11596000000000
    · exact ⟨(11460000000000, 11596000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12703000000000
    · exact ⟨(11596000000000, 12703000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 25915000000000
    · exact ⟨(12703000000000, 25915000000000), by decide, by omega, by omega⟩
    exact ⟨(25915000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11240000000000 ≤ n at h
    by_cases u : n ≤ 11368000000000
    · exact ⟨(11240000000000, 11368000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12412000000000
    · exact ⟨(11368000000000, 12412000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 24762000000000
    · exact ⟨(12412000000000, 24762000000000), by decide, by omega, by omega⟩
    exact ⟨(24762000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11750000000000 ≤ n at h
    by_cases u : n ≤ 11884000000000
    · exact ⟨(11750000000000, 11884000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12997000000000
    · exact ⟨(11884000000000, 12997000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 26257000000000
    · exact ⟨(12997000000000, 26257000000000), by decide, by omega, by omega⟩
    exact ⟨(26257000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11570000000000 ≤ n at h
    by_cases u : n ≤ 11733000000000
    · exact ⟨(11570000000000, 11733000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 13075000000000
    · exact ⟨(11733000000000, 13075000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 30578000000000
    · exact ⟨(13075000000000, 30578000000000), by decide, by omega, by omega⟩
    exact ⟨(30578000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11760000000000 ≤ n at h
    by_cases u : n ≤ 11885000000000
    · exact ⟨(11760000000000, 11885000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12921000000000
    · exact ⟨(11885000000000, 12921000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 24901000000000
    · exact ⟨(12921000000000, 24901000000000), by decide, by omega, by omega⟩
    exact ⟨(24901000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11380000000000 ≤ n at h
    by_cases u : n ≤ 11541000000000
    · exact ⟨(11380000000000, 11541000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12878000000000
    · exact ⟨(11541000000000, 12878000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 30318000000000
    · exact ⟨(12878000000000, 30318000000000), by decide, by omega, by omega⟩
    exact ⟨(30318000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11270000000000 ≤ n at h
    by_cases u : n ≤ 11398000000000
    · exact ⟨(11270000000000, 11398000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12458000000000
    · exact ⟨(11398000000000, 12458000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 25037000000000
    · exact ⟨(12458000000000, 25037000000000), by decide, by omega, by omega⟩
    exact ⟨(25037000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11490000000000 ≤ n at h
    by_cases u : n ≤ 11601000000000
    · exact ⟨(11490000000000, 11601000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12494000000000
    · exact ⟨(11601000000000, 12494000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 22291000000000
    · exact ⟨(12494000000000, 22291000000000), by decide, by omega, by omega⟩
    exact ⟨(22291000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11770000000000 ≤ n at h
    by_cases u : n ≤ 11880000000000
    · exact ⟨(11770000000000, 11880000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12787000000000
    · exact ⟨(11880000000000, 12787000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 22766000000000
    · exact ⟨(12787000000000, 22766000000000), by decide, by omega, by omega⟩
    exact ⟨(22766000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11580000000000 ≤ n at h
    by_cases u : n ≤ 11710000000000
    · exact ⟨(11580000000000, 11710000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12767000000000
    · exact ⟨(11710000000000, 12767000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 25130000000000
    · exact ⟨(12767000000000, 25130000000000), by decide, by omega, by omega⟩
    exact ⟨(25130000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11510000000000 ≤ n at h
    by_cases u : n ≤ 11640000000000
    · exact ⟨(11510000000000, 11640000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12697000000000
    · exact ⟨(11640000000000, 12697000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 25094000000000
    · exact ⟨(12697000000000, 25094000000000), by decide, by omega, by omega⟩
    exact ⟨(25094000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 11500000000000 ≤ n at h
    by_cases u : n ≤ 11621000000000
    · exact ⟨(11500000000000, 11621000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 12598000000000
    · exact ⟨(11621000000000, 12598000000000), by decide, by omega, by omega⟩
    by_cases u : n ≤ 23656000000000
    · exact ⟨(12598000000000, 23656000000000), by decide, by omega, by omega⟩
    exact ⟨(23656000000000, 110000000000000), by decide, by omega, by omega⟩

private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 105, ∑ f ∈ m.divisors, phiPrimComp f = (m.totient : ℤ) := by decide +kernel

private lemma phiPrimComp_eq : ∀ f : ℕ, 1 ≤ f → f ≤ 105 → phiPrimComp f = phiPrimInt f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm105
    have : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm105⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma avgQ_primeAvg_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 ∧
    primePoleSumEven d / (d.totient : ℝ) ≤ (primeAvgHi1e6Even d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  constructor
  · have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
        ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
      have hf100 : f ≤ 105 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans (by omega)
      rw [(phiPrimComp_eq f hf1 hf100).symm]
      obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
      split_ifs with hnn
      · push_cast
        have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
      · push_cast
        have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
    set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
    have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast this
    have hcd := hceil numZ.toNat ph (by omega)
    dsimp [avgQHi1e6]
    calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
        ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
  · have hsum_le : primePoleSumEven d ≤
        ((∑ p ∈ d.divisors.filter Nat.Prime,
          if 2 < (divOut p 7 d).totient then
            ((divOut p 7 d).totient - 2) * logHi p *
              (ceilDiv (1227 * 10 ^ 6) ((if p = 2 then 1370 else 10 * (131 * p - 100))) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
          else 0 : ℕ) : ℝ) / 10 ^ 12 := by
      unfold primePoleSumEven
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 3; norm_num at h; exact h
      have hp8_ge : (256 : ℝ) ≤ (p : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 8; norm_num at h; exact h
      have hden1_pos : 0 < ((if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)) - 1) := by
        split_ifs <;> linarith only [hp2R]
      have hden2_pos : 0 < (p : ℝ) ^ 3 - 1 := by linarith only [hp3_ge]
      have hden3_pos : 0 < (p : ℝ) ^ 8 - 1 := by linarith only [hp8_ge]
      by_cases hgt2 : 2 < (divOut p 7 d).totient
      · simp only [hgt2, ↓reduceIte]
        push_cast
        have hlogp := (logLo_le_log_le_logHi (n := p) (by omega)).2
        have hs1 := hceil (1227 * 10 ^ 6) (if p = 2 then 1370 else 10 * (131 * p - 100)) (by
          split_ifs <;> omega)
        have hs2 := hceil (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) (by
          have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
          omega)
        have hs3 := hceil ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) (by
          have : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8
          omega)
        have he1 : (1227 / 1000 : ℝ) / ((if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)) - 1) =
            ((1227 * 10 ^ 6 : ℕ) : ℝ) / (((if p = 2 then 1370 else 10 * (131 * p - 100)) : ℕ) : ℝ) / 10 ^ 6 := by
          by_cases hp2eq : p = 2
          · subst hp2eq; norm_num
          · have hsub : ((131 * p - 100 : ℕ) : ℝ) = 131 * (p : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hne : (131 : ℝ) * (p : ℝ) - 100 ≠ 0 := by linarith only [hp2R]
            simp only [if_neg hp2eq]
            push_cast; rw [hsub]; field_simp [hne]; ring
        have he2 : (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) =
            ((573 * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 3 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
          have hsub : ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden2_pos.ne']; ring
        have he3 : ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) =
            (((937 + 1747) * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 8 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p (by omega)
          have hsub : ((p ^ 8 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 8 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden3_pos.ne']; ring
        have hs_comb :
            (1227 / 1000 : ℝ) / ((if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) ≤
            ((ceilDiv (1227 * 10 ^ 6) ((if p = 2 then 1370 else 10 * (131 * p - 100))) : ℝ) +
             (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
             (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6 := by
          rw [he1, he2, he3]; linarith only [hs1, hs2, hs3]
        have hs_nn : 0 ≤ (1227 / 1000 : ℝ) / ((if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) + ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by positivity
        have hmul := mul_le_mul hlogp hs_comb hs_nn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) ((divOut p 7 d).totient - 2))
        by_cases hp2eq : p = 2 <;> simp only [hp2eq, ↓reduceIte] at hmul2 ⊢ <;>
          · convert hmul2 using 1 <;> ring
      · simp only [hgt2, ↓reduceIte]; norm_num
    set totP : ℕ := ∑ p ∈ d.divisors.filter Nat.Prime,
      if 2 < (divOut p 7 d).totient then
        ((divOut p 7 d).totient - 2) * logHi p *
          (ceilDiv (1227 * 10 ^ 6) ((if p = 2 then 1370 else 10 * (131 * p - 100))) +
           ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
           ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
      else 0
    have hcd := hceil totP (ph * 10 ^ 6) (by positivity)
    dsimp [primeAvgHi1e6Even]
    calc primePoleSumEven d / φ ≤ ((totP : ℝ) / 10 ^ 12) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((totP : ℝ) / ((ph * 10 ^ 6 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv totP (ph * 10 ^ 6) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)


lemma slab_bound_even (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d)
    (hmod : Even4AP.Good d)
    (hlo : Even4AP.threshold d ≤ n) (hhi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hm : d ∈ [12, 20, 24, 28, 36, 40, 44, 48, 52, 56, 60, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104] := by
    rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨⟨xl, xr⟩, hmem, hxl_n, hn_xr⟩ := slabsEven_cover hmod hlo hhi
  obtain ⟨hxl13, hchk⟩ := slabsEven_checked d hm (xl, xr) hmem
  dsimp only at hxl_n hn_xr hxl13 hchk
  simp only [checkSlabEven, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hnum_nn, hL_ok, hZ_ok, hs6_pos, hs6_pow, hs4_pos, hs4_pow, hs10_pos, hs10_pow, herr_ok⟩ := hchk
  have hpf3 : d.primeFactors.card ≤ 3 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (9000000000000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 9000000000000 ≤ n by omega)
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 (by omega) hpf3 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd105 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  -- 3. L ≤ L_hi / 10^6 and 2 ≤ L
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ105 : φ ≤ 105 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 420 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 420 / Real.sqrt x := by gcongr; linarith only [hφ105]
          _ ≤ 420 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  -- 4. Bound Z_core using monotone quadratic in L and Q!
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6Even d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSumEven d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  -- 5. Bound total error by (Z_tot + extra + smooth) / 10^6 ≤ target / 10^6 ≤ √x / (3361 * log x)
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.17 + 8 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50170000 + 8 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log (by positivity) hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.17 + 8 * Real.log x) / Real.sqrt x ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.17 + 8 * Real.log x) / Real.sqrt x
          ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50170000 + 8 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50170000 + 8 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50170000 + 8 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50170000 + 8 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hx_pos : 0 < x := by linarith only [hx13]
  set s6 : ℕ := sixthLoEven xl
  set s4 : ℕ := Nat.sqrt sx_lo
  set s10 : ℕ := tenthCubeLoEven xl
  set theta_sub : ℕ := 2394296 + ceilDiv (2 * logHi xr + 1040000) s6 + ceilDiv 1400000 s4 + ceilDiv (2 * logHi xr) s10
  have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 :=
    (Real.log_le_log hx_pos hx_xr).trans
      (by simpa [show (10 ^ 6 : ℝ) = 1000000 by norm_num] using (logLo_le_log_le_logHi (n := xr) (by omega)).2)
  have htheta_sub_le :
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤ (theta_sub : ℝ) / 10 ^ 6 := by
    have hs6_r : (s6 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have h1 : ((s6 : ℝ) ^ (6 : ℝ)) ≤ x := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
        exact (by exact_mod_cast hs6_pow : (s6 : ℝ) ^ 6 ≤ (xl : ℝ)).trans hxl_x
      calc (s6 : ℝ) = ((s6 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ x ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hs4_r : (s4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have h1 : ((s4 : ℝ) ^ (4 : ℝ)) ≤ x := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        exact (by exact_mod_cast hs4_pow : (s4 : ℝ) ^ 4 ≤ (xl : ℝ)).trans hxl_x
      calc (s4 : ℝ) = ((s4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hs10_r : (s10 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
      have h1 : ((s10 : ℝ) ^ (10 : ℝ)) ≤ x ^ (3 : ℝ) := by
        rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have hxl3 : (xl : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxl_x 3
        exact (by exact_mod_cast hs10_pow : (s10 : ℝ) ^ 10 ≤ (xl : ℝ) ^ 3).trans hxl3
      calc (s10 : ℝ) = ((s10 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ (x ^ (3 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = x ^ (3 / 10 : ℝ) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
    have hx6_eq : x ^ (1 / 3 : ℝ) / Real.sqrt x = 1 / x ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (1 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hx4_eq : x ^ (1 / 4 : ℝ) / Real.sqrt x = 1 / x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (1 / 4 : ℝ) = x ^ (-(1 / 4 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hx10_eq : x ^ (1 / 5 : ℝ) / Real.sqrt x = 1 / x ^ (3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (3 / 10 : ℝ) = x ^ (-(3 / 10 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hlog4 : Real.log 4 + 1.008 ≤ 2394296 / 10 ^ 6 := by
      have ha := (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
      have hd : logHi 4 ≤ 1386296 := by decide +kernel
      have hdR : (logHi 4 : ℝ) / 1000000 ≤ 1386296 / 1000000 := by
        have h' : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      norm_num at ha ⊢; linarith only [ha, hdR]
    have hc6 := hceil (2 * logHi xr + 1040000) s6 hs6_pos
    have hc4 := hceil 1400000 s4 hs4_pos
    have hc10 := hceil (2 * logHi xr) s10 hs10_pos
    have ht1 : (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤
        (ceilDiv (2 * logHi xr + 1040000) s6 : ℝ) / 10 ^ 6 := by
      have hrew : (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x =
          (1.04 + 2 * Real.log x) / x ^ (1 / 6 : ℝ) := by
        calc _ = (1.04 + 2 * Real.log x) * (x ^ (1 / 3 : ℝ) / Real.sqrt x) := by ring
          _ = (1.04 + 2 * Real.log x) * (1 / x ^ (1 / 6 : ℝ)) := by rw [hx6_eq]
          _ = _ := by ring
      rw [hrew]
      have hnum : 1.04 + 2 * Real.log x ≤ ((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6 := by
        push_cast; linarith only [hlogx]
      have hs6_r_pos : (0 : ℝ) < (s6 : ℝ) := by exact_mod_cast hs6_pos
      have hd1 : (1.04 + 2 * Real.log x) / x ^ (1 / 6 : ℝ) ≤ (((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6) / (s6 : ℝ) :=
        div_le_div₀ (by positivity) hnum hs6_r_pos hs6_r
      have hd2 : (((2 * logHi xr + 1040000 : ℕ) : ℝ) / (s6 : ℝ)) / 10 ^ 6 ≤
          (ceilDiv (2 * logHi xr + 1040000) s6 : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hc6 (by norm_num)
      linarith only [hd1, hd2, show (((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6) / (s6 : ℝ) =
        (((2 * logHi xr + 1040000 : ℕ) : ℝ) / (s6 : ℝ)) / 10 ^ 6 by ring]
    have ht2 : (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x ≤ (ceilDiv 1400000 s4 : ℝ) / 10 ^ 6 := by
      have hrew : (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x = 1.4 / x ^ (1 / 4 : ℝ) := by
        calc _ = 1.4 * (x ^ (1 / 4 : ℝ) / Real.sqrt x) := by ring
          _ = 1.4 * (1 / x ^ (1 / 4 : ℝ)) := by rw [hx4_eq]
          _ = _ := by ring
      rw [hrew]
      have hs4_r_pos : (0 : ℝ) < (s4 : ℝ) := by exact_mod_cast hs4_pos
      have hd1 : 1.4 / x ^ (1 / 4 : ℝ) ≤ 1.4 / (s4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) hs4_r_pos hs4_r
      have hd2 : ((1400000 : ℝ) / (s4 : ℝ)) / 10 ^ 6 ≤ (ceilDiv 1400000 s4 : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right (by simpa using hc4) (by norm_num)
      linarith only [hd1, hd2, show 1.4 / (s4 : ℝ) = ((1400000 : ℝ) / (s4 : ℝ)) / 10 ^ 6 by ring]
    have ht3 : (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x ≤ (ceilDiv (2 * logHi xr) s10 : ℝ) / 10 ^ 6 := by
      have hrew : (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x = (2 * Real.log x) / x ^ (3 / 10 : ℝ) := by
        calc _ = (2 * Real.log x) * (x ^ (1 / 5 : ℝ) / Real.sqrt x) := by ring
          _ = (2 * Real.log x) * (1 / x ^ (3 / 10 : ℝ)) := by rw [hx10_eq]
          _ = _ := by ring
      rw [hrew]
      have hs10_r_pos : (0 : ℝ) < (s10 : ℝ) := by exact_mod_cast hs10_pos
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx13])
      have hnum : 2 * Real.log x ≤ ((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6 := by push_cast; linarith only [hlogx]
      have hd1 : (2 * Real.log x) / x ^ (3 / 10 : ℝ) ≤ (((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6) / (s10 : ℝ) :=
        div_le_div₀ (by positivity) hnum hs10_r_pos hs10_r
      have hd2 : (((2 * logHi xr : ℕ) : ℝ) / (s10 : ℝ)) / 10 ^ 6 ≤
          (ceilDiv (2 * logHi xr) s10 : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hc10 (by norm_num)
      linarith only [hd1, hd2, show (((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6) / (s10 : ℝ) =
        (((2 * logHi xr : ℕ) : ℝ) / (s10 : ℝ)) / 10 ^ 6 by ring]
    dsimp [theta_sub]
    push_cast
    have hsplit_div :
        ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
         1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
         2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x =
        (Real.log 4 + 1.008) +
        (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x +
        (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x +
        (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x := by
      rw [add_div, add_div, add_div, add_div, mul_div_cancel_right₀ _ hsx_pos.ne']; ring
    rw [hsplit_div]
    linarith only [hlog4, ht1, ht2, ht3]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3360 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) * ((3360 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3360 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3360 * Real.log x) := by
      rw [mul_comm 3360 (Real.log (xl : ℝ)), mul_comm 3360 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50170000 + 8 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 +
      (theta_sub : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50170000 + 8 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) + theta_sub : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) +
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) + 1.4 * x ^ (1 / 4 : ℝ) +
       2 * x ^ (1 / 5 : ℝ) * Real.log x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤
      Real.sqrt x / (3360 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, htheta_sub_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3360 * Real.log x)) = x / (3360 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  have hmul_sub :
      Real.sqrt x * (((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x) =
      (Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    exact mul_div_cancel₀ _ hsx_pos.ne'
  rw [mul_add, hsq_eq, hmul_sub] at hfinal
  linarith only [hmain, hfinal]


end
end Analytic
end Even4AP.FourPoleEven
