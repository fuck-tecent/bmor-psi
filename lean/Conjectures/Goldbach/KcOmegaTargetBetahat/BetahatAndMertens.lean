import Mathlib
import Main
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcOmegaBetahatSumV2
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorComparison
import Conjectures.Goldbach.KcTargetThm12Existence.V26Defs

/-! Core definitions, Mertens reciprocal bounds, local VLower / Cor28 / DivisorWeight helpers,
    `betaHat` multinomial continuity, and bucket occupancy reciprocal-sum bounds
    for `L-goldbach-kc-omega-target-betahat`. -/

namespace KcOmegaBH

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Zero-free half-plane and basic twin-prime constant / singular series -/

private lemma sum_triv_char_loc (q : ℕ) [NeZero q] :
    (∑ j : ZMod q, ((1 : DirichletCharacter ℂ q) j)) = (q.totient : ℂ) := by
  have h1 : ∀ j : ZMod q, (1 : DirichletCharacter ℂ q) j = if IsUnit j then (1 : ℂ) else 0 := by
    intro j
    by_cases hu : IsUnit j
    · simp [hu, MulChar.one_apply hu]
    · simp [hu, MulChar.map_nonunit _ hu]
  simp_rw [h1, Finset.sum_boole]
  have hcard : Fintype.card (ZMod q)ˣ = (Finset.univ.filter (fun j : ZMod q => IsUnit j)).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q)) ?_ ?_ ?_
    · intro u _; simp [Units.isUnit]
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨u, rfl⟩ := hj.2
      exact ⟨u, Finset.mem_univ u, rfl⟩
  rw [← hcard, ZMod.card_units_eq_totient]

private lemma sum_triv_odd_eq_zero_loc (q : ℕ) [NeZero q] (s : ℂ) :
    (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
      HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) = 0 := by
  have hneg : (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
      HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) =
      -(∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
        HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) := by
    calc (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s)
        = ∑ j : ZMod q, (1 : DirichletCharacter ℂ q) (-j) *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (-j)) s :=
          (Equiv.sum_comp (Equiv.neg (ZMod q)) _).symm
      _ = ∑ j : ZMod q, -((1 : DirichletCharacter ℂ q) j *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hto : ZMod.toAddCircle (-j) = -ZMod.toAddCircle j := map_neg _ j
          rw [hto, HurwitzZeta.hurwitzZetaOdd_neg]
          have h1 : (1 : DirichletCharacter ℂ q) (-j) = (1 : DirichletCharacter ℂ q) j := by
            by_cases hu : IsUnit j
            · rw [MulChar.one_apply hu, MulChar.one_apply hu.neg]
            · have hnu : ¬ IsUnit (-j) := fun h => hu (by simpa using h.neg)
              rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hnu]
          rw [h1]; ring
      _ = -(∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) := Finset.sum_neg_distrib _
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma q_cpow_mul_LFunction_triv_loc (q : ℕ) [NeZero q] (s : ℂ) :
    (q : ℂ) ^ s * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
      ∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
        HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) s := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  change (q : ℂ) ^ s * ((q : ℂ) ^ (-s) * ∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s) = _
  rw [← mul_assoc, ← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero, one_mul]
  have hsplit : ∀ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
      HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s =
      (1 : DirichletCharacter ℂ q) j * HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) s +
      (1 : DirichletCharacter ℂ q) j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s := by
    intro j; rw [HurwitzZeta.hurwitzZeta, mul_add]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_triv_odd_eq_zero_loc, add_zero]

private lemma euler_prod_val_one_loc (q : ℕ) [NeZero q] :
    (q : ℂ) ^ (1 : ℂ) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(1 : ℂ))) = (q.totient : ℂ) := by
  have hnat : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hC := congrArg (fun r : ℚ => (r : ℂ)) hnat
  push_cast at hC
  rw [Complex.cpow_one]
  refine Eq.trans ?_ hC.symm
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Complex.cpow_neg_one]

private lemma hasDerivAt_finset_prod_loc {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun z => ∏ i ∈ s, f i z)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | @insert a t ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a t)
    have hft := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hft
    have hfun : (fun z => ∏ i ∈ insert a t, f i z) = (fun z => f a z * ∏ i ∈ t, f i z) := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum : ∑ i ∈ t, (∏ j ∈ (insert a t).erase i, f j x) * f' i =
        f a x * ∑ i ∈ t, (∏ j ∈ t.erase i, f j x) * f' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have heq : (insert a t).erase i = insert a (t.erase i) := Finset.erase_insert_of_ne hne
      have hna : a ∉ t.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [heq, Finset.prod_insert hna]; ring
    rw [hsum]; ring

private lemma hasDerivAt_euler_prod_loc (q : ℕ) [NeZero q] :
    HasDerivAt
      (fun s : ℂ => (q : ℂ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)))
      ((q.totient : ℂ) * (Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1))) 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hd1 : HasDerivAt (fun s : ℂ => (q : ℂ) ^ s) ((q : ℂ) ^ (1 : ℂ) * Complex.log (q : ℂ)) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl hq0)
  have hd2 : HasDerivAt
      (fun s : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s)))
      (∑ p ∈ q.primeFactors,
        (∏ r ∈ q.primeFactors.erase p, (1 - (r : ℂ) ^ (-(1 : ℂ)))) *
          ((p : ℂ) ^ (-(1 : ℂ)) * Complex.log (p : ℂ))) 1 := by
    refine hasDerivAt_finset_prod_loc q.primeFactors
      (fun p s => 1 - (p : ℂ) ^ (-s))
      (fun p => (p : ℂ) ^ (-(1 : ℂ)) * Complex.log (p : ℂ)) 1 fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hneg : HasDerivAt (fun s : ℂ => -s) (-1) (1 : ℂ) := (hasDerivAt_id (1 : ℂ)).neg
    have hpow : HasDerivAt (fun s : ℂ => (p : ℂ) ^ (-s))
        ((p : ℂ) ^ (-(1 : ℂ)) * Complex.log (p : ℂ) * (-1)) 1 :=
      hneg.const_cpow (Or.inl hp0)
    have hsub : HasDerivAt (fun s : ℂ => 1 - (p : ℂ) ^ (-s))
        (0 - (p : ℂ) ^ (-(1 : ℂ)) * Complex.log (p : ℂ) * (-1)) 1 :=
      (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub hpow
    convert hsub using 1; ring
  have hmul := hd1.mul hd2
  convert hmul using 1
  have hval := euler_prod_val_one_loc q
  rw [← hval]
  have hterm : ∀ p ∈ q.primeFactors,
      (∏ r ∈ q.primeFactors.erase p, (1 - (r : ℂ) ^ (-(1 : ℂ)))) *
        ((p : ℂ) ^ (-(1 : ℂ)) * Complex.log (p : ℂ)) =
      (∏ r ∈ q.primeFactors, (1 - (r : ℂ) ^ (-(1 : ℂ)))) *
        (Complex.log (p : ℂ) / ((p : ℂ) - 1)) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1 : (p : ℂ) - 1 ≠ 0 := by
      intro h
      have h' : (p : ℂ) = 1 := sub_eq_zero.mp h
      have : p = 1 := by exact_mod_cast h'
      omega
    have hfac : 1 - (p : ℂ) ^ (-(1 : ℂ)) = ((p : ℂ) - 1) / (p : ℂ) := by
      rw [Complex.cpow_neg_one]; field_simp [hp0]
    rw [← Finset.mul_prod_erase q.primeFactors _ hp, hfac, Complex.cpow_neg_one]
    field_simp [hp0, hp1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

private lemma tendsto_finset_sum_loc {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (g : ι → ℂ → ℂ) (l : ι → ℂ) (F : Filter ℂ)
    (hg : ∀ i ∈ t, Tendsto (g i) F (𝓝 (l i))) :
    Tendsto (fun s => ∑ i ∈ t, g i s) F (𝓝 (∑ i ∈ t, l i)) := by
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    simp_rw [Finset.sum_insert ha]
    exact hadd

private lemma continuousAt_Gammaℝ_one_loc : ContinuousAt Complex.Gammaℝ (1 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (1 : ℂ) := by
    have hd : ContinuousAt (fun s : ℂ => -s / 2) (1 : ℂ) := by fun_prop
    exact hd.const_cpow (Or.inl hpi)
  have h2 : ContinuousAt (fun s : ℂ => Complex.Gamma (s / 2)) (1 : ℂ) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma ((1 : ℂ) / 2) := by
      refine Complex.differentiableAt_Gamma _ fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp at hre; linarith
    have hd : ContinuousAt (fun s : ℂ => s / 2) (1 : ℂ) := by fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) hdiff.continuousAt hd
  have hfun : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    ext s; exact Complex.Gammaℝ_def s
  rw [hfun]; exact h1.mul h2

private lemma LFunction_triv_one_eq_loc (q : ℕ) [NeZero q] :
    (q : ℂ) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1 =
      (q.totient : ℂ) *
        (((Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * (Real.pi : ℂ))) / 2 +
          Complex.log (q : ℂ) +
          ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1)) := by
  let F : ℂ → ℂ := fun s => (q : ℂ) ^ s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
  have hlim1 : Tendsto (fun s : ℂ =>
      (q : ℂ) ^ s * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s -
        (q.totient : ℂ) / (s - 1) / Complex.Gammaℝ s)
      (𝓝[≠] 1) (𝓝 ((q : ℂ) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1)) := by
    have hsum_lim : Tendsto (fun s : ℂ =>
        ∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
          (HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) s - 1 / (s - 1) / Complex.Gammaℝ s))
        (𝓝[≠] 1)
        (𝓝 (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
          HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) 1)) := by
      refine tendsto_finset_sum_loc Finset.univ _ _ _ fun j _ => ?_
      exact tendsto_const_nhds.mul
        ((HurwitzZeta.tendsto_hurwitzZetaEven_sub_one_div_nhds_one _).mono_left nhdsWithin_le_nhds)
    have hval1 : (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
        HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) 1) =
        (q : ℂ) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1 := by
      rw [← q_cpow_mul_LFunction_triv_loc, Complex.cpow_one]
    rw [hval1] at hsum_lim
    refine hsum_lim.congr fun s => ?_
    rw [q_cpow_mul_LFunction_triv_loc]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_triv_char_loc]; ring
  have hdF : HasDerivAt F
      ((q.totient : ℂ) * (Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1))) 1 :=
    hasDerivAt_euler_prod_loc q
  have hF1 : F 1 = (q.totient : ℂ) := euler_prod_val_one_loc q
  have hslope : Tendsto (fun s : ℂ => (F s - F 1) / (s - 1)) (𝓝[≠] 1)
      (𝓝 ((q.totient : ℂ) * (Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1)))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hdF
    refine h.congr fun s => ?_; simp [slope_def_field]
  have hGamma : Tendsto Complex.Gammaℝ (𝓝[≠] 1) (𝓝 (1 : ℂ)) := by
    simpa [Complex.Gammaℝ_one] using continuousAt_Gammaℝ_one_loc.tendsto.mono_left nhdsWithin_le_nhds
  have hFcont : Tendsto F (𝓝[≠] 1) (𝓝 (q.totient : ℂ)) := by
    rw [← hF1]; exact hdF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 := (hFcont.mul ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_Gammaℝ).add (hslope.div hGamma one_ne_zero)
  have hcongr : (fun s : ℂ =>
      F s * (riemannZeta s - 1 / Complex.Gammaℝ s / (s - 1)) +
        (F s - F 1) / (s - 1) / Complex.Gammaℝ s) =ᶠ[𝓝[≠] 1]
      (fun s : ℂ =>
        (q : ℂ) ^ s * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s -
          (q.totient : ℂ) / (s - 1) / Complex.Gammaℝ s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have htriv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs
    rw [htriv, hF1]; dsimp only [F]; ring
  rw [tendsto_nhds_unique hlim1 (hlim2.congr' hcongr)]; ring

private lemma LFunction_triv_one_ne_zero_loc (q : ℕ) [NeZero q] :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1 ≠ 0 := by
  by_cases hq1 : q = 1
  · subst hq1; rw [DirichletCharacter.LFunction_modOne_eq]; exact riemannZeta_one_ne_zero
  · have hq2 : 2 ≤ q := by have := NeZero.ne q; omega
    have hEq := LFunction_triv_one_eq_loc q
    intro hz; rw [hz, mul_zero] at hEq
    have htot_ne : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    have hbr : ((Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * (Real.pi : ℂ))) / 2 +
        Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1) = 0 :=
      (mul_eq_zero.mp hEq.symm).resolve_left htot_ne
    have hre := congrArg Complex.re hbr
    simp only [Complex.zero_re, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
      Complex.ofReal_re] at hre
    have hlog4pi : (Complex.log (4 * (Real.pi : ℂ))).re = Real.log (4 * Real.pi) := by
      rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
    have hlogq : (Complex.log (q : ℂ)).re = Real.log (q : ℝ) := by
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
    have hsum_re : (∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1)).re =
        ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by positivity),
        show ((p : ℝ) : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hlog4pi, hlogq, hsum_re] at hre
    have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant := by
      have := Real.one_half_lt_eulerMascheroniConstant; linarith
    have hpi4 : 4 * Real.pi < 16 := by have := Real.pi_lt_four; linarith
    have hlog_lt : Real.log (4 * Real.pi) < Real.log 16 := Real.log_lt_log (by positivity) hpi4
    have hsum_nonneg : 0 ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hmain : Real.log (4 * Real.pi) / 2 <
        Real.log (q : ℝ) + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      by_cases hq4 : 4 ≤ q
      · have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        have h1 : Real.log 16 = 2 * Real.log 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; ring
        have h2 : Real.log 4 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
        linarith
      · have hq23 : q = 2 ∨ q = 3 := by omega
        rcases hq23 with rfl | rfl
        · have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
          rw [hpf, Finset.sum_singleton]
          have h1 : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
          norm_num; linarith
        · have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
          rw [hpf, Finset.sum_singleton]
          have h1 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
          have h2 : Real.log 27 = 3 * Real.log 3 := by
            rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; ring
          norm_num; linarith
    linarith

theorem zeroFree_half :
    ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  refine ⟨1 / 2, by norm_num, fun q _ χ s hs hzero => ?_⟩
  by_cases hs1 : s.re < 1
  · have := LFunction_eq_zero_re q χ s (by linarith) hs1 hzero
    linarith
  · have h1 : 1 ≤ s.re := le_of_not_gt hs1
    by_cases hχ : χ = 1
    · by_cases hseq : s = 1
      · subst hχ hseq; exact LFunction_triv_one_ne_zero_loc q hzero
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hseq) h1 hzero
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1 hzero

def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def Sval (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Hval (j N : ℕ) : ℝ :=
  Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
    (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)

def piJ (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card

def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem C2_pos : 0 < C2 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [f]; split_ifs <;> positivity) (fun p => ?_) major
    simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
    dsimp [f]; split_ifs <;> first | exact le_rfl | positivity
  have hfac : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) = 1 + -f p := by
    intro p; dsimp [f]; split_ifs <;> ring
  have hpos : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    intro p; split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  unfold C2
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfac] using Real.summable_log_one_add_of_summable hf.neg

theorem Sval_eq_SN (N : ℕ) : Sval N = KcSieveInterior.SN N := by
  unfold Sval C2 KcSieveInterior.SN
  congr 1
  rw [Finset.prod_filter]

theorem rho_ge_one (d : ℕ) : 1 ≤ rho d := by
  unfold rho
  calc (1 : ℝ) = ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [one_le_div (by linarith)]; linarith

theorem Sval_ge_two_C2 (N : ℕ) : 2 * C2 ≤ Sval N := by
  unfold Sval
  calc 2 * C2 = 2 * C2 * 1 := (mul_one _).symm
    _ ≤ 2 * C2 * rho N := mul_le_mul_of_nonneg_left (rho_ge_one N) (by positivity [C2_pos])

theorem Sval_pos (N : ℕ) : 0 < Sval N :=
  lt_of_lt_of_le (by positivity [C2_pos]) (Sval_ge_two_C2 N)

theorem piJb_le_piJ (j N : ℕ) : piJb j N ≤ piJ j N := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpR, hpp, hsq, hcard⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpR, hpp, ?_⟩
  have hne : N - p ≠ 0 := hsq.ne_zero
  have hcf : ArithmeticFunction.cardFactors (N - p) = (N - p).primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    calc ∑ q ∈ (N - p).primeFactors, (N - p).factorization q
        = ∑ _q ∈ (N - p).primeFactors, 1 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hge1 : 1 ≤ (N - p).factorization q :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
          have hle1 : (N - p).factorization q ≤ 1 := by
            by_contra hgt
            have hp2 : q ^ 2 ∣ N - p := (hqp.pow_dvd_iff_le_factorization hne).mpr (by omega)
            exact hqp.not_isUnit (hsq q (by simpa [sq] using hp2))
          omega
      _ = (N - p).primeFactors.card := by simp
  omega

/-! ### 2. Mertens reciprocal sums and local `VLowerStmt` / `DivisorWeight` / `Cor28` helpers -/

theorem mertens_second :
    ∃ (C M : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨C, ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant, hC, fun x hx => ?_⟩
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩
  rw [hset]; exact hM x hx

theorem card_primeFactors_le_two_log (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast le_trans h1 h2
  have h4 : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  nlinarith [mul_nonneg (Nat.cast_nonneg N.primeFactors.card) (sub_nonneg.mpr h5.le)]

theorem sum_inv_primes_interval_diff (C M : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ)), (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 2 * C / Real.log a := by
  have hb : 2 ≤ b := ha.trans hab
  have hLa : 0 < Real.log a := Real.log_pos (by linarith)
  have hLab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hsplit : (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ)) =
      ((Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime) \ ((Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hpa⟩
      refine ⟨⟨⟨h1, h2⟩, hp⟩, fun h => ?_⟩
      have : (p : ℝ) ≤ a := (Nat.le_floor_iff (by linarith)).mp h.1.2
      linarith
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hna⟩
      refine ⟨⟨h1, h2⟩, hp, ?_⟩
      by_contra hle; push Not at hle
      exact hna ⟨⟨h1, Nat.le_floor hle⟩, hp⟩
  have hsub : (Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
  rw [hsplit, Finset.sum_sdiff_eq_sub hsub]
  have h1 := hM b hb
  have h2 := hM a ha
  have hCb : C / Real.log b ≤ C / Real.log a := div_le_div_of_nonneg_left hC.le hLa hLab
  have h2C : 2 * C / Real.log a = C / Real.log a + C / Real.log a := by ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem sum_inv_divisors_gt (N : ℕ) (hN : 0 < N) {y : ℝ} (hy : 0 < y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N ∧ y < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) / y := by
  have hsub : S ⊆ N.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.1, hN.ne'⟩
  have h1 : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 1 / y := fun p hp =>
    one_div_le_one_div_of_le hy (hS p hp).2.2.le
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) * (1 / y) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul S (fun p => (1 : ℝ) / (p : ℝ)) (1 / y) h1
    _ ≤ (N.primeFactors.card : ℝ) * (1 / y) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ (2 * Real.log (N : ℝ)) * (1 / y) :=
        mul_le_mul_of_nonneg_right (card_primeFactors_le_two_log N hN) (by positivity)
    _ = 2 * Real.log (N : ℝ) / y := by ring

theorem sum_inv_sq_primes_le_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 2 := by
  have hle : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h0 : 0 < (p : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let M := S.sup id + 2
  have hsub : S ⊆ Finset.Icc 2 M := fun p hp =>
    Finset.mem_Icc.mpr ⟨(hS p hp).two_le, (Finset.le_sup (f := id) hp).trans (by omega)⟩
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ))
      ≤ ∑ p ∈ S, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hle
    _ ≤ ∑ p ∈ Finset.Icc 2 M, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
    _ = ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun p _ => p - 2) ?_ ?_ ?_ ?_
        · intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
        · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p hp; rw [Finset.mem_Icc] at hp
          have h1 : p - 2 + 1 = p - 1 := by omega
          have h2 : p - 2 + 2 = p := by omega
          rw [h1, h2]
    _ = 1 - (1 : ℝ) / ((M : ℕ) : ℝ) := by
        have htel := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (M - 1)
        have hM1 : M - 1 + 1 = M := by omega
        have hcongr : ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (((k + 1) + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hcongr, htel, hM1]; norm_num
    _ ≤ 2 := by
        have hM0 : 0 ≤ (1 : ℝ) / ((M : ℕ) : ℝ) := by positivity
        linarith

theorem sum_inv_prime_excess_le_six (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 := by
  have hle : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).2
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
      ≤ ∑ p ∈ S, 3 * ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) := Finset.sum_le_sum hle
    _ = 3 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_primes_le_two S fun p hp => (hS p hp).1) (by norm_num)
    _ = 6 := by norm_num

/-- Local `VLowerStmt` proved directly from `mertens_second` (drops `VLowerOfRh` and `KcMertensOfRh`). -/
theorem vLower_of_mertens : KcThm26.VLowerStmt := by
  intro _ θ₂ hθ₂ hθ₂'
  obtain ⟨C, M, hC, hM⟩ := mertens_second
  let L0 : ℝ := max 40 (Real.exp (20 * C))
  refine ⟨⌈Real.exp L0⌉₊, fun N hN k lam hfam i => ?_⟩
  obtain ⟨hl1, hlk, hsep⟩ := hfam
  have hNe : Real.exp L0 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
  have hNnat : 0 < N := by exact_mod_cast hNpos
  set L : ℝ := Real.log (N : ℝ)
  have hLL0 : L0 ≤ L := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hL40 : 40 ≤ L := le_trans (le_max_left _ _) hLL0
  have hLexp : Real.exp (20 * C) ≤ L := le_trans (le_max_right _ _) hLL0
  have hlogL20C : 20 * C ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hLexp
    rwa [Real.log_exp] at this
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hpos1 : 0 < lam 1 := by linarith
  have hmono : ∀ m, 1 ≤ m → m ≤ k → lam 1 ≤ lam m ∧ lam m ≤ lam k := by
    have hup : ∀ m, 1 ≤ m → m ≤ k → lam 1 ≤ lam m := by
      intro m hm1 hmk
      induction m, hm1 using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have h1 := ih (by omega); have h2 := hsep m hm (by omega); linarith
    have hdn : ∀ d m, 1 ≤ m → m + d = k → lam m ≤ lam k := by
      intro d; induction d with
      | zero => intro m _ h; simp at h; rw [h]
      | succ d ih =>
        intro m hm h
        have h1 := hup m hm (by omega); have h2 := hsep m hm (by omega)
        have h3 := ih (m + 1) (by omega) (by omega); linarith
    intro m hm1 hmk; exact ⟨hup m hm1 hmk, hdn (k - m) m hm1 (by omega)⟩
  obtain ⟨hlo, hhi⟩ := hmono ((i : ℕ) + 1) (by omega) i.isLt
  set y : ℝ := Real.exp (lam ((i : ℕ) + 1))
  have hy0 : 0 < y := Real.exp_pos _
  have h2exp : Real.exp (2 * lam ((i : ℕ) + 1)) = y ^ 2 := by
    dsimp [y]; rw [sq, ← Real.exp_add]; ring_nf
  have hyL2 : L ^ 2 ≤ y := by
    have hL2 : L ^ 2 = Real.exp (2 * Real.log L) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add, Real.exp_log (by linarith)]; ring
    rw [hL2]; exact Real.exp_le_exp.mpr (le_trans hl1 hlo)
  have hy2 : 2 ≤ y := by nlinarith
  have hyN : y ^ 2 ≤ (N : ℝ) := by
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ₂'.le
    have hsq : 2 * L ^ ((1 : ℝ) / 2) ≤ L := by
      have h1 : Real.sqrt L ≤ L / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      rw [← Real.sqrt_eq_rpow]; linarith
    rw [← h2exp, ← Real.exp_log hNpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiff := sum_inv_primes_interval_diff C M hC hM hy2 (by nlinarith : y ≤ y ^ 2)
  have hlog2eq : Real.log (Real.log (y ^ 2)) - Real.log (Real.log y) = Real.log 2 := by
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hly.ne', add_sub_cancel_right]
  rw [hlog2eq] at hdiff
  have hly : 2 * Real.log L ≤ Real.log y := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < L ^ 2) hyL2
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hCsmall : 2 * C / Real.log y ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log y)]; linarith
  let F := (Finset.Icc 1 ⌊y ^ 2⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ))
  have hmark : KcThm26.markSet N k lam i = F.filter (fun p => ¬ p ∣ N) := by
    ext p; simp only [KcThm26.markSet, F, Finset.mem_filter, Finset.mem_Icc, h2exp]
    constructor
    · rintro ⟨⟨h1, _⟩, hp, hnd, hlo', hhi'⟩
      exact ⟨⟨⟨h1, Nat.le_floor hhi'⟩, hp, hlo'⟩, hnd⟩
    · rintro ⟨⟨⟨h1, hfl⟩, hp, hlo'⟩, hnd⟩
      have hhi' : (p : ℝ) ≤ y ^ 2 := (Nat.le_floor_iff (sq_nonneg y)).mp hfl
      have hpN : p ≤ N := by exact_mod_cast hhi'.trans hyN
      exact ⟨⟨h1, hpN⟩, hp, hnd, hlo', hhi'⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun p => p ∣ N) (fun p => (1 : ℝ) / (p : ℝ))
  have hbad : ∑ p ∈ F.filter (fun p => p ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 / 20 := by
    have h1 := sum_inv_divisors_gt N hNnat hy0 (F.filter (fun p => p ∣ N)) fun p hp => by
      obtain ⟨hpF, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpr, hpy⟩ := Finset.mem_filter.mp hpF
      exact ⟨hpr, hd, hpy⟩
    have h2 : 2 * L / y ≤ 2 * L / L ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hyL2
    have h3 : 2 * L / L ^ 2 ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hF_lo := (abs_le.mp hdiff).1
  rw [hmark]
  linarith

/-! ### 3. Local copies of `DivisorWeightBound` and `Cor28Elementary` -/

private theorem two_pow_primeFactors_card_le {u : ℕ} (hu : 0 < u) : 2 ^ u.primeFactors.card ≤ u := by
  calc _ = ∏ _ ∈ u.primeFactors, (2 : ℕ) := (prod_const (s := u.primeFactors) (2 : ℕ)).symm
    _ ≤ ∏ p ∈ u.primeFactors, p := prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ u := Nat.le_of_dvd hu u.prod_primeFactors_dvd

theorem norm_divisorWeight_le {N k u : ℕ} {lam : ℕ → ℝ} (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (hu : 0 < u) (huN : u ≤ N)
    (hV : ((1 : ℝ) / 2) ^ k ≤ KcThm26.Vmass N k lam) :
    ‖(1 / (KcThm26.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Icc 1 N).filter (fun a => KcThm26.InA N k lam a ∧ a ∣ u), c (u / a)‖ ≤
      (4 : ℝ) ^ k * Real.log (N : ℝ) ^ k := by
  let D := (Icc 1 N).filter (fun a => KcThm26.InA N k lam a ∧ a ∣ u)
  have hinj : Set.InjOn Nat.primeFactors (↑D : Set ℕ) := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1.1,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1.1, he]
  have hmaps : Set.MapsTo Nat.primeFactors (↑D : Set ℕ) (↑(u.primeFactors.powersetCard k) : Set (Finset ℕ)) := by
    intro a ha; obtain ⟨_, haA, hau⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨Nat.primeFactors_mono hau hu.ne', haA.2.1⟩
  have hDcard : D.card ≤ u.primeFactors.card ^ k :=
    (Finset.card_le_card_of_injOn Nat.primeFactors hmaps hinj).trans (by rw [card_powersetCard]; exact Nat.choose_le_pow _ _)
  have hlog : (u.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    (card_primeFactors_le_two_log u hu).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huN)) (by norm_num))
  have hVpos := (by positivity : (0 : ℝ) < ((1 : ℝ) / 2) ^ k).trans_le hV
  have hVin : ‖(1 / (KcThm26.Vmass N k lam : ℂ))‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    calc (1 : ℝ) = (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hsum : ‖∑ a ∈ D, c (u / a)‖ ≤ (2 * Real.log (N : ℝ)) ^ k := by
    calc _ ≤ ∑ a ∈ D, ‖c (u / a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ D, (1 : ℝ) := sum_le_sum fun _ _ => hc _
      _ = (D.card : ℝ) := by simp
      _ ≤ (u.primeFactors.card : ℝ) ^ k := by exact_mod_cast hDcard
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog k
  rw [norm_mul]
  calc _ ≤ (2 : ℝ) ^ k * (2 * Real.log (N : ℝ)) ^ k := mul_le_mul hVin hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow, show (2 : ℝ) * (2 * Real.log (N : ℝ)) = 4 * Real.log (N : ℝ) by ring, mul_pow]

theorem sum_Ioc_cut {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b h K : ℕ) (hab : a ≤ b)
    (hK : b ≤ a + K * h) :
    ∑ m ∈ Finset.Ioc a b, f m =
      ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m := by
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range j,
      ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m =
        ∑ m ∈ Finset.Ioc a (min b (a + j * h)), f m := by
    intro j; induction j with
    | zero => rw [Finset.sum_range_zero, Nat.zero_mul, Nat.add_zero, min_eq_right hab, Finset.Ioc_self, Finset.sum_empty]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ioc_consecutive f (le_min hab (Nat.le_add_right _ _)) (min_le_min_left _ (by nlinarith))
  rw [key K, min_eq_left hK]

theorem lam_nonneg_mono (lam : ℕ → ℝ) (k : ℕ) (h1 : 0 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j ∧ lam j ≤ lam k := by
  have up : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j := by
    intro j hj hjk; induction j, hj using Nat.le_induction with
    | base => exact ⟨h1, le_rfl⟩
    | succ j hj ih => obtain ⟨a, b⟩ := ih (by omega); have := h7 j hj (by omega); constructor <;> linarith
  have down : ∀ d : ℕ, ∀ j : ℕ, 1 ≤ j → j + d = k → lam j ≤ lam k := by
    intro d; induction d with
    | zero => intro j _ h; simp at h; rw [h]
    | succ d ih =>
      intro j hj h; have := h7 j hj (by omega); have h0 := (up j hj (by omega)).1
      have := ih (j + 1) (by omega) (by omega); linarith
  intro j hj hjk; obtain ⟨a, b⟩ := up j hj hjk; exact ⟨a, b, down (k - j) j hj (by omega)⟩

theorem rough_iff {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (h | h)
    · omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast Nat.minFac_le_of_dvd hp'.two_le (Nat.dvd_of_mem_primeFactors hp)
      linarith
  · intro h; right; exact h _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩)

theorem norm_cpow_It {m : ℕ} (hm : 0 < m) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm]; simp

theorem norm_nu_cop_le (p q : Prop) [Decidable p] [Decidable q] (m : ℕ) :
    ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if q then (1 : ℂ) else 0)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have h2 : ‖(if q then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) = (p : ℂ) ^ (I * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 1; rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]; ring

theorem block_cond_d (N a' b' : ℕ) (z L δ A₀ A₁ t Cr : ℝ)
    (h25 : ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
      ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
        ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ Cr → 0 ≤ σ → σ ≤ 1 →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
              ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁))
    (hL0 : 0 < L) (hδa' : (N : ℝ) ^ δ ≤ a') (ha'N : (a' : ℝ) ≤ N) (hb'2 : b' ≤ 2 * a') (_ha1 : 1 ≤ a')
    (ht : |t| ≤ (N : ℝ) ^ Cr) :
    ∀ α : ℕ → ℂ, (α = fun m => if a' < m ∧ m ≤ b' then
        ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) →
        ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤
              (a' : ℝ) * L ^ (-A₁) := by
  intro α hαdef q _ ξ hq t' ht' u₂ v₂ hu₂ hv₂
  have hpos : 0 ≤ (a' : ℝ) * L ^ (-A₁) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _)
  rcases le_or_gt v₂ u₂ with hvu | hvu
  · rw [Finset.Ioc_eq_empty_of_le hvu, Finset.sum_empty, norm_zero]; exact hpos
  rcases le_or_gt b' a' with hba | hba
  · rw [Finset.sum_eq_zero, norm_zero]; exact hpos
    intro m _; rw [hαdef]; simp only [ite_eq_right (show ¬ (a' < m ∧ m ≤ b') by omega), zero_mul]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ha'r : (a' : ℝ) < ((a' + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hb'r : ((b' : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hb'2
  have hu₂r : (a' : ℝ) < ((u₂ + 1 : ℕ) : ℝ) := by
    have h1 : (a' : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast hu₂
    push_cast; linarith
  have hv₂r : ((v₂ : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hv₂
  have key := h25 (a' : ℝ) hδa' ha'N (a' + 1) b' ha'r hb'r (by omega) t 0 ht le_rfl zero_le_one
    q hq1 hq ξ t' ht' (u₂ + 1) v₂ (by omega) hu₂r hv₂r
  refine le_of_eq_of_le (congrArg norm ?_) key
  rw [Finset.Icc_add_one_left_eq_Ioc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ioc] at hm
  have hm2 : 2 ≤ m := by omega
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hexp : (((-0 : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * Complex.I) = Complex.I * (t : ℂ) + Complex.I * (t' : ℂ) := by
    push_cast; ring
  rw [hαdef]; simp only
  by_cases h1 : a' < m ∧ m ≤ b'
  · rw [ite_eq_left h1]
    by_cases h2 : (m = 1 ∨ z < (m.minFac : ℝ))
    · by_cases h3 : Nat.Coprime m N
      · have hP : a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) :=
          ⟨by omega, h1.2, h3, (rough_iff hm2).mp h2⟩
        rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left hP, hexp, Complex.cpow_add _ _ hm0]; ring
      · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) := fun h => h3 h.2.2.1
        rw [ite_eq_right h3, ite_eq_right hP]; ring
    · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
        fun h => h2 ((rough_iff hm2).mpr h.2.2.2)
      rw [ite_eq_right h2, ite_eq_right hP]; ring
  · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
      fun h => h1 ⟨by omega, h.2.1⟩
    rw [ite_eq_right h1, ite_eq_right hP]; ring

/-! ### 4. `betaHat` definitions, multinomial representation, and perturbation continuity -/

def gamma (k : ℕ) : ℝ :=
  if 7 ≤ k then ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) else 0

def phiRec (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
    (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
      (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) n

def betaHat (n : ℕ) : ℝ := 1 - phiRec n n

theorem gamma_nonneg (k : ℕ) : 0 ≤ gamma k := by
  unfold gamma; split_ifs with h
  · have h7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem gamma_lt_half (k : ℕ) : gamma k < 1 / 2 := by
  unfold gamma; split_ifs with h
  · have : (7 : ℝ) ≤ k := by exact_mod_cast h
    rw [div_lt_iff₀ (by linarith)]; linarith
  · norm_num

theorem gamma_mono {a b : ℕ} (hab : a ≤ b) : gamma a ≤ gamma b := by
  unfold gamma; split_ifs with ha hb hb
  · have ha' : (7 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · omega
  · have hb' : (7 : ℝ) ≤ b := by exact_mod_cast hb
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem betaHat_eq_zero_of_le_six {n : ℕ} (hn : n ≤ 6) : betaHat n = 0 := by
  unfold betaHat phiRec
  suffices h : ∀ t : ℕ, t ≤ n →
      (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
        (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
          (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) t) t = 1 by
    rw [h n le_rfl, sub_self]
  intro t ht
  induction t with
  | zero => rfl
  | succ t _ =>
    change (if t + 1 ≤ t then _ else 1 - ∑ i ∈ Finset.Icc 1 (t + 1), _) = 1
    rw [ite_eq_right (by omega)]
    have hsum0 : ∑ i ∈ Finset.Icc 1 (t + 1),
        (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i *
          (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
            (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
              (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) t) (t + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      have harg : n - (t + 1) + i ≤ 6 := by omega
      have hg0 : gamma (n - (t + 1) + i) = 0 := by unfold gamma; rw [ite_eq_right (by omega)]
      rw [hg0, zero_pow (by omega), mul_zero, zero_mul]
    rw [hsum0, sub_zero]

/-- Multinomial coefficient weight for occupancy vector `v : Fin r → ℕ` with `∑ v ≤ r`. -/
def multinomTerm (r : ℕ) (w : Fin r → ℝ) (wout : ℝ) (v : Fin r → ℕ) : ℝ :=
  ((Nat.factorial r : ℝ) / ((∏ i : Fin r, (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin r, v i) : ℝ))) *
    (∏ i : Fin r, (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin r, v i)

/-- Bad-occupancy predicate: `∑ v ≤ r` and for every `K' ∈ [1, r]`, `∑_{i < K'} v i < K'`. -/
def isBadOcc (r : ℕ) (v : Fin r → ℕ) : Prop :=
  (∑ i : Fin r, v i) ≤ r ∧
    ∀ K' ∈ Finset.Icc 1 r, ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < K'), v i < K'

/-- Multinomial probability of bad occupancy under threshold function `θ : ℕ → ℝ` (with `θ 0 = 0`). -/
def multinomBad (r : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v
    else 0

/-- Multinomial probability of good occupancy (`∑ v ≤ r` and `¬ isBadOcc r v`). -/
def multinomGood (r : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v
    else 0

theorem one_sub_betaHat_eq_multinomBad {r : ℕ} (hr : 7 ≤ r) :
    1 - betaHat r = multinomBad r gamma := by
  have h := Conjectures.Goldbach.KcOmegaBetahatSumV2 r hr 0 (Nat.zero_le r)
  simp only [Nat.sub_zero, zero_add] at h
  unfold betaHat phiRec multinomBad multinomTerm isBadOcc gamma
  rw [sub_sub_cancel, h]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> [skip; rfl]
  have hprod : (∏ x : Fin r,
      ((if 7 ≤ 1 + (x : ℕ) then (((1 + (x : ℕ) : ℕ) : ℝ) - 6) / (2 * ((1 + (x : ℕ) : ℕ) : ℝ) + 4) else 0) -
        if 7 ≤ (x : ℕ) then (((x : ℕ) : ℝ) - 6) / (2 * ((x : ℕ) : ℝ) + 4) else 0) ^ v x) =
    ∏ x : Fin r,
      ((if 7 ≤ (x : ℕ) + 1 then ((((x : ℕ) + 1 : ℕ) : ℝ) - 6) / (2 * (((x : ℕ) + 1 : ℕ) : ℝ) + 4) else 0) -
        if 7 ≤ (x : ℕ) then (((x : ℕ) : ℝ) - 6) / (2 * ((x : ℕ) : ℝ) + 4) else 0) ^ v x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_comm 1 (i : ℕ)]
  rw [hprod]

/-- General multinomial identity by induction on the number of buckets `m`. -/
theorem sum_multinom_general (m : ℕ) : ∀ (r : ℕ) (w : Fin m → ℝ) (wout : ℝ),
    ∑ v ∈ (Fintype.piFinset (fun _ : Fin m => Finset.range (r + 1))).filter (fun v => (∑ i : Fin m, v i) ≤ r),
      ((Nat.factorial r : ℝ) / ((∏ i : Fin m, (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin m, v i) : ℝ))) *
        (∏ i : Fin m, (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin m, v i) =
    (∑ i : Fin m, w i + wout) ^ r := by
  induction m with
  | zero =>
    intro r w wout
    have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Finset.range (r + 1))).filter
        (fun v => (∑ i : Fin 0, v i) ≤ r)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, by rw [Fin.sum_univ_zero]; exact Nat.zero_le r⟩
    rw [hcard, Finset.sum_singleton]
    have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero, Fin.prod_univ_zero, Fin.prod_univ_zero,
      Nat.sub_zero, one_mul, div_self hf, one_mul, one_mul, zero_add]
  | succ m ih =>
    intro r w wout
    let w' : Fin m → ℝ := fun i => w i.castSucc
    let wl : ℝ := w (Fin.last m)
    have hsplit_sum : ∑ i : Fin (m + 1), w i + wout = ∑ i : Fin m, w' i + (wl + wout) := by
      rw [Fin.sum_univ_castSucc]; ring
    rw [hsplit_sum, ← ih r w' (wl + wout)]
    let S_m := (Fintype.piFinset (fun _ : Fin m => Finset.range (r + 1))).filter (fun v => (∑ i : Fin m, v i) ≤ r)
    let S_m1 := (Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (r + 1))).filter (fun v => (∑ i : Fin (m + 1), v i) ≤ r)
    change ∑ v ∈ S_m1, _ = ∑ u ∈ S_m, _
    have hmap : ∀ v ∈ S_m1, (fun i : Fin m => v i.castSucc) ∈ S_m := by
      intro v hv
      obtain ⟨hpi, hle⟩ := Finset.mem_filter.mp hv
      rw [Fin.sum_univ_castSucc] at hle
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hpi i.castSucc, by dsimp only; omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hupi, hule⟩ := Finset.mem_filter.mp hu
    let R := r - ∑ i : Fin m, u i
    have hbij : ∑ v ∈ S_m1.filter (fun v => (fun i : Fin m => v i.castSucc) = u),
        ((Nat.factorial r : ℝ) / ((∏ i : Fin (m + 1), (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin (m + 1), v i) : ℝ))) *
          (∏ i : Fin (m + 1), (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin (m + 1), v i) =
      ∑ a ∈ Finset.range (R + 1),
        ((Nat.factorial r : ℝ) / (((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial a : ℝ)) * (Nat.factorial (R - a) : ℝ))) *
          ((∏ i : Fin m, (w' i) ^ (u i)) * wl ^ a) * wout ^ (R - a) := by
      refine Finset.sum_bij (fun v _ => v (Fin.last m)) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨hv1, hveq⟩ := Finset.mem_filter.mp hv
        have hle := (Finset.mem_filter.mp hv1).2
        rw [Fin.sum_univ_castSucc] at hle
        have hsu : ∑ i : Fin m, v i.castSucc = ∑ i : Fin m, u i := by
          refine Finset.sum_congr rfl fun i _ => congrFun hveq i
        rw [Finset.mem_range]; omega
      · intro v₁ hv₁ v₂ hv₂ hlast
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        ext i; refine Fin.lastCases hlast (fun j => ?_) i
        exact (congrFun h1 j).trans (congrFun h2 j).symm
      · intro a ha
        have haR : a ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        let v : Fin (m + 1) → ℕ := Fin.snoc u a
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩, ?_⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [v, Fin.snoc_last, Finset.mem_range]; omega
          · simp only [v, Fin.snoc_castSucc]; exact Fintype.mem_piFinset.mp hupi j
        · rw [Fin.sum_univ_castSucc]; simp only [v, Fin.snoc_castSucc, Fin.snoc_last]; omega
        · ext j; simp [v]
        · simp [v]
      · intro v hv
        have hveq := (Finset.mem_filter.mp hv).2
        have hsu : ∑ i : Fin (m + 1), v i = ∑ i : Fin m, u i + v (Fin.last m) := by
          rw [Fin.sum_univ_castSucc]; congr 1
          exact Finset.sum_congr rfl fun i _ => congrFun hveq i
        have hpf1 : ∏ i : Fin (m + 1), (Nat.factorial (v i) : ℝ) =
            (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial (v (Fin.last m)) : ℝ) := by
          rw [Fin.prod_univ_castSucc]; congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [congrFun hveq i]
        have hpf2 : ∏ i : Fin (m + 1), (w i) ^ (v i) = (∏ i : Fin m, (w' i) ^ (u i)) * wl ^ (v (Fin.last m)) := by
          rw [Fin.prod_univ_castSucc]; congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [congrFun hveq i]
        have hsub : r - ∑ i : Fin (m + 1), v i = R - v (Fin.last m) := by rw [hsu]; dsimp [R]; omega
        rw [hpf1, hpf2, hsub]
    rw [hbij]
    have hbin : (wl + wout) ^ R = ∑ a ∈ Finset.range (R + 1),
        ((Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ))) * wl ^ a * wout ^ (R - a) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haR : a ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hch : (Nat.choose R a : ℝ) = (Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial haR
        have hden : (0 : ℝ) < (Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ) := by positivity
        rw [eq_div_iff hden.ne', ← mul_assoc]; exact_mod_cast hnat
      rw [hch]; ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hR0 : (Nat.factorial R : ℝ) ≠ 0 := by positivity
    have hU0 : (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) ≠ 0 := by positivity
    have ha0 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hra0 : (Nat.factorial (R - a) : ℝ) ≠ 0 := by positivity
    change ((Nat.factorial r : ℝ) / (((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial a : ℝ)) *
        (Nat.factorial (R - a) : ℝ))) * ((∏ i : Fin m, (w' i) ^ (u i)) * wl ^ a) * wout ^ (R - a) =
      (Nat.factorial r : ℝ) / ((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial R : ℝ)) *
        (∏ i : Fin m, (w' i) ^ (u i)) *
        ((Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ)) * wl ^ a * wout ^ (R - a))
    field_simp [hR0, hU0, ha0, hra0]

theorem sum_multinomTerm_eq_pow (r : ℕ) (w : Fin r → ℝ) (wout : ℝ) :
    ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1))).filter (fun v => (∑ i : Fin r, v i) ≤ r),
      multinomTerm r w wout v = (∑ i : Fin r, w i + wout) ^ r :=
  sum_multinom_general r r w wout

theorem multinomBad_add_multinomGood (r : ℕ) (θ : ℕ → ℝ) (h0 : θ 0 = 0) :
    multinomBad r θ + multinomGood r θ = 1 := by
  unfold multinomBad multinomGood
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
      (if isBadOcc r v then multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0) +
      (if (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v then
        multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0) =
      if (∑ i : Fin r, v i) ≤ r then multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0 := by
    intro v _
    by_cases hbad : isBadOcc r v
    · rw [ite_eq_left hbad, ite_eq_right (fun h => h.2 hbad), ite_eq_left hbad.1, add_zero]
    · by_cases hle : (∑ i : Fin r, v i) ≤ r
      · rw [ite_eq_right hbad, ite_eq_left ⟨hle, hbad⟩, ite_eq_left hle, zero_add]
      · rw [ite_eq_right hbad, ite_eq_right (fun h => hle h.1), ite_eq_right hle, add_zero]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, sum_multinomTerm_eq_pow]
  have htel : ∑ i : Fin r, (θ ((i : ℕ) + 1) - θ (i : ℕ)) = θ r - θ 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => θ (k + 1) - θ k) r]
    exact Finset.sum_range_sub θ r
  rw [htel, h0, sub_zero, add_sub_cancel, one_pow]

/-- Perturbed threshold `θ_δ k = gamma k - δ` for `k ≥ 7` and `0` for `k ≤ 6`. -/
def thetaPert (δ : ℝ) (k : ℕ) : ℝ :=
  if 7 ≤ k then gamma k - δ else 0

private theorem continuous_finset_sum_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_thetaPert (k : ℕ) : Continuous (fun δ : ℝ => thetaPert δ k) := by
  unfold thetaPert
  by_cases h : 7 ≤ k
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; exact continuous_const

theorem exists_perturbed_theta {r : ℕ} (hr : 7 ≤ r) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 36 ∧
      |multinomBad r (thetaPert δ) - (1 - betaHat r)| ≤ τ := by
  have hcont : Continuous (fun δ : ℝ => multinomBad r (thetaPert δ)) := by
    unfold multinomBad multinomTerm
    refine continuous_finset_sum_loc _ _ fun v _ => ?_
    by_cases h : isBadOcc r v
    · simp only [ite_eq_left h]
      refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
      · refine continuous_finset_prod_loc (Finset.univ : Finset (Fin r))
          (fun (i : Fin r) (δ : ℝ) => (thetaPert δ ((i : ℕ) + 1) - thetaPert δ (i : ℕ)) ^ v i) fun i _ => ?_
        exact ((continuous_thetaPert _).sub (continuous_thetaPert _)).pow _
      · exact (continuous_const.sub (continuous_thetaPert r)).pow _
    · simp only [ite_eq_right h]; exact continuous_const
  have h0 : thetaPert 0 = gamma := by
    funext k; unfold thetaPert gamma; split_ifs <;> ring
  have hval : multinomBad r (thetaPert 0) = 1 - betaHat r := by
    rw [h0, one_sub_betaHat_eq_multinomBad hr]
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt τ hτ
  let δ := min (η / 2) (1 / 72)
  refine ⟨δ, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hdist : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hb := hball hdist
  rw [Real.dist_eq, hval] at hb
  exact hb.le

/-! ### 5. Elementary `powersetCard` product bounds and bucket occupancy decomposition -/

theorem powersetCard_prod_le {α : Type*} [DecidableEq α] (B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) (m : ℕ) :
    ∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x ≤ (∑ x ∈ B, f x) ^ m / (Nat.factorial m : ℝ) := by
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [le_div_iff₀ hm_pos]
  let injSet := (Fintype.piFinset (fun _ : Fin m => B)).filter (fun g : Fin m → α => Function.Injective g)
  have hfiber : (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) * (Nat.factorial m : ℝ) =
      ∑ g ∈ injSet, ∏ i : Fin m, f (g i) := by
    have hmap : ∀ g ∈ injSet, Finset.univ.image g ∈ B.powersetCard m := by
      intro g hg
      obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ g ∈ injSet.filter (fun g => Finset.univ.image g = S),
        ∏ i : Fin m, f (g i) = ∏ x ∈ S, f x := by
      intro g hg
      obtain ⟨hgi, hge⟩ := Finset.mem_filter.mp hg
      rw [← hge, Finset.prod_image fun i _ j _ h => (Finset.mem_filter.mp hgi).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    -- Cardinality of bijections `Fin m ≃ S` equals `m!`
    have heq_card : (injSet.filter (fun g => Finset.univ.image g = S)).card = Fintype.card (Fin m ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg =>
        Equiv.ofBijective (fun i => ⟨g i, by rw [← (Finset.mem_filter.mp hg).2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
          ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rw [← (Finset.mem_filter.mp hg).2] at hx
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
             exact ⟨i, Subtype.ext hi⟩⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ h; ext i; exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2,
          fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        · ext i; rfl
    rw [heq_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  rw [hfiber]
  calc ∑ g ∈ injSet, ∏ i : Fin m, f (g i)
      ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin m => B), ∏ i : Fin m, f (g i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g hg _ =>
          Finset.prod_nonneg fun i _ => hf (g i) (Fintype.mem_piFinset.mp hg i)
    _ = (∑ x ∈ B, f x) ^ m := by
        rw [← Finset.prod_univ_sum (fun _ : Fin m => B) (fun _ x => f x), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]

theorem powersetCard_prod_ge {α : Type*} [DecidableEq α] (B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) (m : ℕ) :
    (∑ x ∈ B, f x) ^ m / (Nat.factorial m : ℝ) -
        ((m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) / (Nat.factorial m : ℝ) ≤
      ∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x := by
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [← sub_div, div_le_iff₀ hm_pos]
  let P := Fintype.piFinset (fun _ : Fin m => B)
  let injSet := P.filter (fun g : Fin m → α => Function.Injective g)
  let nonInj := P.filter (fun g : Fin m → α => ¬ Function.Injective g)
  have hfiber : (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) * (Nat.factorial m : ℝ) =
      ∑ g ∈ injSet, ∏ i : Fin m, f (g i) := by
    have hmap : ∀ g ∈ injSet, Finset.univ.image g ∈ B.powersetCard m := by
      intro g hg; obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ g ∈ injSet.filter (fun g => Finset.univ.image g = S), ∏ i : Fin m, f (g i) = ∏ x ∈ S, f x := by
      intro g hg; obtain ⟨hgi, hge⟩ := Finset.mem_filter.mp hg
      rw [← hge, Finset.prod_image fun i _ j _ h => (Finset.mem_filter.mp hgi).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have heq_card : (injSet.filter (fun g => Finset.univ.image g = S)).card = Fintype.card (Fin m ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg =>
        Equiv.ofBijective (fun i => ⟨g i, by rw [← (Finset.mem_filter.mp hg).2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
          ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rw [← (Finset.mem_filter.mp hg).2] at hx
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ h; ext i; exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2,
          fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        · ext i; rfl
    rw [heq_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  have htot : (∑ x ∈ B, f x) ^ m = ∑ g ∈ injSet, ∏ i : Fin m, f (g i) + ∑ g ∈ nonInj, ∏ i : Fin m, f (g i) := by
    have hpow : (∑ x ∈ B, f x) ^ m = ∑ g ∈ P, ∏ i : Fin m, f (g i) := by
      symm
      rw [← Finset.prod_univ_sum (fun _ : Fin m => B) (fun _ x => f x), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    exact (Finset.sum_filter_add_sum_filter_not P (fun g => Function.Injective g) _).symm
  rw [hfiber, htot]
  suffices hni : ∑ g ∈ nonInj, ∏ i : Fin m, f (g i) ≤ (m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) by
    linarith
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hemp : nonInj = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun g _ hnot => hnot fun i j _ => ?_
      ext; omega
    rw [hemp, Finset.sum_empty]
    have h1 : 0 ≤ ∑ x ∈ B, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have h2 : 0 ≤ ∑ x ∈ B, f x := Finset.sum_nonneg hf
    positivity
  · let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)
    have hcov : nonInj ⊆ pairs.biUnion (fun ij => P.filter (fun g => g ij.1 = g ij.2)) := by
      intro g hg
      obtain ⟨hgP, hnot⟩ := Finset.mem_filter.mp hg
      unfold Function.Injective at hnot; push Not at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hgP, hij⟩⟩
    have hper : ∀ ij ∈ pairs, ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) =
        (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) := by
      intro ij hij
      have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
      let rest : Finset (Fin m) := Finset.univ.erase ij.1 |>.erase ij.2
      have hrcard : rest.card = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      -- Biject `P.filter (g ij.1 = g ij.2)` with `B × (rest → B)` via `g ↦ (g ij.1, fun k : rest => g k)`
      have hprod_eq : ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) =
          ∑ x ∈ B, ∑ h ∈ Fintype.piFinset (fun _ : rest => B), (f x) ^ 2 * ∏ k : rest, f (h k) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun g _ => (g ij.1, fun k : rest => g k.1)) ?_ ?_ ?_ ?_
        · intro g hg
          have hgP := (Finset.mem_filter.mp hg).1
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hgP ij.1,
            Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hgP k.1⟩
        · intro g₁ hg₁ g₂ hg₂ heq
          have h1 := (Finset.mem_filter.mp hg₁).2
          have h2 := (Finset.mem_filter.mp hg₂).2
          have hfst : g₁ ij.1 = g₂ ij.1 := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          ext k
          by_cases hk1 : k = ij.1
          · rw [hk1, hfst]
          · by_cases hk2 : k = ij.2
            · rw [hk2, ← h1, ← h2, hfst]
            · have hkr : k ∈ rest := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩
              exact congrFun hsnd ⟨k, hkr⟩
        · intro xh hxh
          obtain ⟨hxB, hhP⟩ := Finset.mem_product.mp hxh
          let g : Fin m → α := fun k => if hk : k ∈ rest then xh.2 ⟨k, hk⟩ else xh.1
          have hg1 : g ij.1 = xh.1 := dite_eq_right (by simp [rest])
          have hg2 : g ij.2 = xh.1 := dite_eq_right (by simp [rest])
          refine ⟨g, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, hg1.trans hg2.symm⟩, ?_⟩
          · dsimp only [g]; split_ifs with hk
            · exact Fintype.mem_piFinset.mp hhP ⟨k, hk⟩
            · exact hxB
          · exact Prod.ext hg1 (funext fun k => dite_eq_left k.2)
        · intro g hg
          have heq := (Finset.mem_filter.mp hg).2
          have hsplit : (Finset.univ : Finset (Fin m)) = insert ij.2 (insert ij.1 rest) := by
            ext k; simp only [rest, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, true_iff]; tauto
          have hnot2 : ij.2 ∉ insert ij.1 rest := by simp [rest, hne.symm]
          have hnot1 : ij.1 ∉ rest := by simp [rest]
          rw [hsplit, Finset.prod_insert hnot2, Finset.prod_insert hnot1, ← heq, ← Finset.prod_coe_sort rest]
          ring
      rw [hprod_eq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      rw [← Finset.prod_univ_sum (fun _ : rest => B) (fun _ x => f x), Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hrcard]
    have hbiUnion_le : ∀ (s : Finset (Fin m × Fin m)) (t : Fin m × Fin m → Finset (Fin m → α))
        (F : (Fin m → α) → ℝ), (∀ ij ∈ s, ∀ g ∈ t ij, 0 ≤ F g) →
        ∑ g ∈ s.biUnion t, F g ≤ ∑ ij ∈ s, ∑ g ∈ t ij, F g := by
      intro s t F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 : ∑ g ∈ t a ∪ u.biUnion t, F g ≤ ∑ g ∈ t a, F g + ∑ g ∈ u.biUnion t, F g := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := F)
          have hnn : 0 ≤ ∑ g ∈ t a ∩ u.biUnion t, F g :=
            Finset.sum_nonneg fun g hg => hF a (Finset.mem_insert_self a u) g (Finset.mem_inter.mp hg).1
          linarith
        have h2 := ih fun ij hij => hF ij (Finset.mem_insert_of_mem hij)
        linarith
    calc ∑ g ∈ nonInj, ∏ k : Fin m, f (g k)
        ≤ ∑ g ∈ pairs.biUnion (fun ij => P.filter (fun g => g ij.1 = g ij.2)), ∏ k : Fin m, f (g k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun g hg _ => by
            obtain ⟨ij, _, hij⟩ := Finset.mem_biUnion.mp hg
            exact Finset.prod_nonneg fun k _ => hf (g k) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hij).1 k)
      _ ≤ ∑ ij ∈ pairs, ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) :=
          hbiUnion_le pairs _ _ fun ij _ g hg =>
            Finset.prod_nonneg fun k _ => hf (g k) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 k)
      _ = (pairs.card : ℝ) * ((∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) := by
          rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) := by
          have hpc : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
            have h1 : pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
            have : (pairs.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
            linarith [sq (m : ℝ)]
          have hnn : 0 ≤ (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) :=
            mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Finset.sum_nonneg hf) _)
          exact mul_le_mul_of_nonneg_right hpc hnn
      _ = (m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) := by ring

/-- Exact occupancy decomposition of `powersetCard r U` over `r` disjoint buckets `U_i ⊆ U`
    and the complement `U_out = U \ ⋃ i, U_i`. -/
theorem powersetCard_bucket_decomp {α : Type*} [DecidableEq α] (r : ℕ) (U : Finset α)
    (B : Fin r → Finset α) (hsub : ∀ i, B i ⊆ U)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (f : α → ℝ) (v : Fin r → ℕ) (hv : (∑ i : Fin r, v i) ≤ r) :
    let Bout := U \ Finset.univ.biUnion B
    (∑ S ∈ (U.powersetCard r).filter (fun S => ∀ i : Fin r, (S ∩ B i).card = v i), ∏ x ∈ S, f x) =
      (∏ i : Fin r, ∑ T ∈ (B i).powersetCard (v i), ∏ x ∈ T, f x) *
        (∑ Tout ∈ Bout.powersetCard (r - ∑ i : Fin r, v i), ∏ x ∈ Tout, f x) := by
  intro Bout
  rw [Finset.prod_univ_sum (fun i : Fin r => (B i).powersetCard (v i)) (fun _ T => ∏ x ∈ T, f x),
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hdisj_out : ∀ i : Fin r, Disjoint (B i) Bout := fun i =>
    Finset.disjoint_left.mpr fun x hx hxo => (Finset.mem_sdiff.mp hxo).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  refine Finset.sum_bij (fun S _ => (fun i : Fin r => S ∩ B i, S ∩ Bout)) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSU, hSlen⟩ := Finset.mem_powersetCard.mp hSp
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSc i⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩⟩
    have hpart : S = (Finset.univ.biUnion fun i => S ∩ B i) ∪ (S ∩ Bout) := by
      ext x; simp only [Bout, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (Finset.univ.biUnion fun i => S ∩ B i) (S ∩ Bout) :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hxo).2
    have hd2 : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B i) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard := congrArg Finset.card hpart
    rw [hSlen, Finset.card_union_of_disjoint hd1, Finset.card_biUnion hd2] at hcard
    simp only [hSc] at hcard; dsimp only; omega
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
    have hS₂U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
    have h1 : (fun i : Fin r => S₁ ∩ B i) = (fun i : Fin r => S₂ ∩ B i) := congrArg Prod.fst heq
    have h2 : S₁ ∩ Bout = S₂ ∩ Bout := congrArg Prod.snd heq
    ext x
    have hmem : ∀ S : Finset α, S ⊆ U → (x ∈ S ↔ (∃ i, x ∈ S ∩ B i) ∨ x ∈ S ∩ Bout) := by
      intro S hSU; simp only [Bout, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx; by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hmem S₁ hS₁U, hmem S₂ hS₂U, h2]
    simp only [congrFun h1]
  · intro p hp
    obtain ⟨hpi, hout⟩ := Finset.mem_product.mp hp
    have hTi : ∀ i, p.1 i ⊆ B i ∧ (p.1 i).card = v i := fun i => Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hpi i)
    obtain ⟨hToutU, hToutc⟩ := Finset.mem_powersetCard.mp hout
    let S := (Finset.univ.biUnion p.1) ∪ p.2
    have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint p.1 :=
      fun i _ j _ hij => (hdisj i j hij).mono (hTi i).1 (hTi j).1
    have hdout : Disjoint (Finset.univ.biUnion p.1) p.2 :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) ((hTi i).1 hi) (hToutU hxo)
    have hSBi : ∀ i : Fin r, S ∩ B i = p.1 i := by
      intro i; ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩ | h2, hxi⟩
        · by_cases hji : j = i
          · rwa [← hji]
          · exact False.elim (Finset.disjoint_left.mp (hdisj j i hji) ((hTi j).1 hj) hxi)
        · exact False.elim (Finset.disjoint_left.mp (hdisj_out i) hxi (hToutU h2))
      · intro hx; exact ⟨Or.inl ⟨i, hx⟩, (hTi i).1 hx⟩
    have hSBout : S ∩ Bout = p.2 := by
      ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩ | h2, hxo⟩
        · exact False.elim (Finset.disjoint_left.mp (hdisj_out j) ((hTi j).1 hj) hxo)
        · exact h2
      · intro hx; exact ⟨Or.inr hx, hToutU hx⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, fun i => by rw [hSBi i, (hTi i).2]⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1; exact hsub i ((hTi i).1 hi)
      · exact (Finset.mem_sdiff.mp (hToutU h2)).1
    · rw [Finset.card_union_of_disjoint hdout, Finset.card_biUnion hpw, hToutc]
      simp only [fun i => (hTi i).2]; omega
    · exact Prod.ext (funext hSBi) hSBout
  · intro S hS
    have hSU := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hpart : S = (Finset.univ.biUnion fun i => S ∩ B i) ∪ (S ∩ Bout) := by
      ext x; simp only [Bout, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hx; by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (Finset.univ.biUnion fun i => S ∩ B i) (S ∩ Bout) :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hxo).2
    have hd2 : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B i) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    nth_rw 1 [hpart]
    rw [Finset.prod_union hd1, Finset.prod_biUnion hd2]

end

end KcOmegaBH
