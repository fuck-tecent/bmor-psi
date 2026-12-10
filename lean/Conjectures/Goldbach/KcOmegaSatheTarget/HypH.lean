import Mathlib
import Main
import Conjectures.Goldbach.KcTargetCor28Bilinear
import Conjectures.Goldbach.KcTargetLem105MertensShort
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118

/-!
# Lemma 11.7(ii) of Karalis--Cleveland v4: Hypothesis H(lam/11, A) at the base point N

Obtained from the verified module KcTargetCor28Bilinear (Corollary 2.8 of the source),
with the zero-free half-plane supplied by GRH (the Main package).  The Main package excludes
the trivial character at s = 1; that value (the junk value of Mathlib) is shown to be nonzero
below, following the verified module KcDeviationConverseZeroFree.
-/

namespace KcSatheTarget

open Filter Topology Complex

private lemma sum_triv_char (q : ℕ) [NeZero q] :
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
    · intro u _
      simp [Units.isUnit]
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨u, rfl⟩ := hj.2
      exact ⟨u, Finset.mem_univ u, rfl⟩
  rw [← hcard, ZMod.card_units_eq_totient]

private lemma sum_triv_odd_eq_zero (q : ℕ) [NeZero q] (s : ℂ) :
    (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
      HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) = 0 := by
  have hneg : (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
      HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) =
      -(∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
        HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) := by
    calc (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s)
        = ∑ j : ZMod q, (1 : DirichletCharacter ℂ q) (-j) *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (-j)) s := by
          exact (Equiv.sum_comp (Equiv.neg (ZMod q)) _).symm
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
          rw [h1]
          ring
      _ = -(∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
            HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) s) := Finset.sum_neg_distrib _
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma q_cpow_mul_LFunction_triv (q : ℕ) [NeZero q] (s : ℂ) :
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
    intro j
    rw [HurwitzZeta.hurwitzZeta, mul_add]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_triv_odd_eq_zero, add_zero]

private lemma euler_prod_val_one (q : ℕ) [NeZero q] :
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

private lemma hasDerivAt_finset_prod_aux {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun z => ∏ i ∈ s, f i z)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℂ)
  | @insert a t ha ih =>
    have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a t)
    have hft := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.mul hft
    have hfun : (fun z => ∏ i ∈ insert a t, f i z) = (fun z => f a z * ∏ i ∈ t, f i z) := by
      ext z
      exact Finset.prod_insert ha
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
      rw [heq, Finset.prod_insert hna]
      ring
    rw [hsum]
    ring

private lemma hasDerivAt_euler_prod (q : ℕ) [NeZero q] :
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
    refine hasDerivAt_finset_prod_aux q.primeFactors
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
    convert hsub using 1
    ring
  have hmul := hd1.mul hd2
  convert hmul using 1
  have hval := euler_prod_val_one q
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
      rw [Complex.cpow_neg_one]
      field_simp [hp0]
    rw [← Finset.mul_prod_erase q.primeFactors _ hp, hfac, Complex.cpow_neg_one]
    field_simp [hp0, hp1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

private lemma tendsto_finset_sum_aux {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (g : ι → ℂ → ℂ) (l : ι → ℂ) (F : Filter ℂ)
    (hg : ∀ i ∈ t, Tendsto (g i) F (𝓝 (l i))) :
    Tendsto (fun s => ∑ i ∈ t, g i s) F (𝓝 (∑ i ∈ t, l i)) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    simp_rw [Finset.sum_insert ha]
    exact hadd

private lemma continuousAt_Gammaℝ_one : ContinuousAt Complex.Gammaℝ (1 : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (1 : ℂ) := by
    have hd : ContinuousAt (fun s : ℂ => -s / 2) (1 : ℂ) := by fun_prop
    exact hd.const_cpow (Or.inl hpi)
  have h2 : ContinuousAt (fun s : ℂ => Complex.Gamma (s / 2)) (1 : ℂ) := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma ((1 : ℂ) / 2) := by
      refine Complex.differentiableAt_Gamma _ fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp at hre
      linarith
    have hd : ContinuousAt (fun s : ℂ => s / 2) (1 : ℂ) := by fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) hdiff.continuousAt hd
  have hfun : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    ext s
    exact Complex.Gammaℝ_def s
  rw [hfun]
  exact h1.mul h2

private lemma LFunction_triv_one_eq (q : ℕ) [NeZero q] :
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
      refine tendsto_finset_sum_aux Finset.univ _ _ _ fun j _ => ?_
      exact tendsto_const_nhds.mul
        ((HurwitzZeta.tendsto_hurwitzZetaEven_sub_one_div_nhds_one _).mono_left nhdsWithin_le_nhds)
    have hval1 : (∑ j : ZMod q, (1 : DirichletCharacter ℂ q) j *
        HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) 1) =
        (q : ℂ) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1 := by
      rw [← q_cpow_mul_LFunction_triv, Complex.cpow_one]
    rw [hval1] at hsum_lim
    refine hsum_lim.congr fun s => ?_
    rw [q_cpow_mul_LFunction_triv]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_triv_char]
    ring
  have hdF : HasDerivAt F
      ((q.totient : ℂ) * (Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1))) 1 :=
    hasDerivAt_euler_prod q
  have hF1 : F 1 = (q.totient : ℂ) := euler_prod_val_one q
  have hslope : Tendsto (fun s : ℂ => (F s - F 1) / (s - 1)) (𝓝[≠] 1)
      (𝓝 ((q.totient : ℂ) * (Complex.log (q : ℂ) +
        ∑ p ∈ q.primeFactors, Complex.log (p : ℂ) / ((p : ℂ) - 1)))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hdF
    refine h.congr fun s => ?_
    simp [slope_def_field]
  have hGamma : Tendsto Complex.Gammaℝ (𝓝[≠] 1) (𝓝 (1 : ℂ)) := by
    simpa [Complex.Gammaℝ_one] using continuousAt_Gammaℝ_one.tendsto.mono_left nhdsWithin_le_nhds
  have hFcont : Tendsto F (𝓝[≠] 1) (𝓝 (q.totient : ℂ)) := by
    rw [← hF1]
    exact hdF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hterm1 := hFcont.mul ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_Gammaℝ
  have hterm2 := hslope.div hGamma one_ne_zero
  have hlim2 := hterm1.add hterm2
  have hcongr : (fun s : ℂ =>
      F s * (riemannZeta s - 1 / Complex.Gammaℝ s / (s - 1)) +
        (F s - F 1) / (s - 1) / Complex.Gammaℝ s) =ᶠ[𝓝[≠] 1]
      (fun s : ℂ =>
        (q : ℂ) ^ s * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s -
          (q.totient : ℂ) / (s - 1) / Complex.Gammaℝ s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ≠ 1 := hs
    have htriv : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1
    rw [htriv, hF1]
    dsimp only [F]
    ring
  have hEq := tendsto_nhds_unique hlim1 (hlim2.congr' hcongr)
  rw [hEq]
  ring

private lemma LFunction_triv_one_ne_zero (q : ℕ) [NeZero q] :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) 1 ≠ 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact riemannZeta_one_ne_zero
  · have hq2 : 2 ≤ q := by
      have := NeZero.ne q
      omega
    have hEq := LFunction_triv_one_eq q
    intro hz
    rw [hz, mul_zero] at hEq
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
      have := Real.one_half_lt_eulerMascheroniConstant
      linarith
    have hpi4 : 4 * Real.pi < 16 := by
      have := Real.pi_lt_four
      linarith
    have hlog_lt : Real.log (4 * Real.pi) < Real.log 16 :=
      Real.log_lt_log (by positivity) hpi4
    have hsum_nonneg : 0 ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have hmain : Real.log (4 * Real.pi) / 2 <
        Real.log (q : ℝ) + ∑ p ∈ q.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
      by_cases hq4 : 4 ≤ q
      · have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        have h1 : Real.log 16 = 2 * Real.log 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
          ring
        have h2 : Real.log 4 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hqR
        linarith
      · have hq23 : q = 2 ∨ q = 3 := by omega
        rcases hq23 with rfl | rfl
        · have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
          rw [hpf, Finset.sum_singleton]
          have h1 : Real.log 16 = 4 * Real.log 2 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
            ring
          norm_num
          linarith
        · have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
          rw [hpf, Finset.sum_singleton]
          have h1 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
          have h2 : Real.log 27 = 3 * Real.log 3 := by
            rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
            ring
          norm_num
          linarith
    linarith

/-- GRH in the form `Re s > 1/2`, for every character and every `s` (also `χ = 1, s = 1`) -/
theorem nonvanish_half : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro q _ χ s hs
  by_cases h : χ = 1 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := h
    exact LFunction_triv_one_ne_zero q
  · have h' : χ ≠ 1 ∨ s ≠ 1 := by tauto
    exact LFunction_ne_zero_of_half_lt_re q χ s hs h'

theorem zeroFree_half : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
  ⟨1 / 2, by norm_num, nonvanish_half⟩

/-- the scales `2^(J i - 1) lam0` of a chain, indexed from `1` as in KcTargetCor28Bilinear -/
noncomputable def lamC (k : ℕ) (J : Fin k → ℕ) (lam0 : ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ k then 2 ^ (J ⟨i - 1, by omega⟩ - 1) * lam0 else 0

lemma lamC_succ (k : ℕ) (J : Fin k → ℕ) (lam0 : ℝ) (i : Fin k) :
    lamC k J lam0 ((i : ℕ) + 1) = 2 ^ (J i - 1) * lam0 := by
  have h : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ k := ⟨by omega, i.isLt⟩
  unfold lamC
  split_ifs
  congr 3

lemma two_pow_pred_mul (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    2 * (2 ^ (n - 1) * x) = 2 ^ n * x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

lemma mertens_err_small (Cm : ℝ) (hCm : 0 < Cm) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      Cm * y ^ (max ((1 + 1 / 2 : ℝ) / 2) (5 / 6) - 1) * (Real.log y) ^ 2 ≤ 1 / 2 := by
  have hmax : max ((1 + 1 / 2 : ℝ) / 2) (5 / 6) - 1 = -(1 / 6) := by
    rw [max_eq_right (by norm_num)]
    norm_num
  have ho := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)
  have hb := ho.bound (by positivity : (0 : ℝ) < 1 / (2 * Cm))
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hb
  refine ⟨max Y₁ 3, le_max_right _ _, fun y hy => ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  have h1 := hY₁ y (le_trans (le_max_left _ _) hy)
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
    abs_of_nonneg (Real.rpow_nonneg hy0.le _)] at h1
  rw [hmax]
  have hsq : Real.log y ^ 2 = Real.log y ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [hsq]
  have hpos : 0 < y ^ (-(1 / 6) : ℝ) := Real.rpow_pos_of_pos hy0 _
  have hprod : y ^ (-(1 / 6) : ℝ) * y ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.rpow_add hy0]
    norm_num
  calc Cm * y ^ (-(1 / 6) : ℝ) * Real.log y ^ (2 : ℝ)
      ≤ Cm * y ^ (-(1 / 6) : ℝ) * (1 / (2 * Cm) * y ^ (1 / 6 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity
    _ = 1 / 2 * (y ^ (-(1 / 6) : ℝ) * y ^ (1 / 6 : ℝ)) := by
        field_simp
    _ = 1 / 2 := by rw [hprod, mul_one]


/-- **Lemma 11.7(ii)**: Hypothesis H(lam/11, A) at the base point `N`, for every chain `J` of a
dyadic system formed with `ζ = 99/100` and `2^B lam0 ≤ L^(1/100)`; the bound is `N L^(-A-1)`,
which is stronger than `N L^(-A) (ς(c) + 1/L)`. `k` depends only on `A`. -/
def BlkHypH : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ k : ℕ, 1 ≤ k ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 → ∃ B₂ : ℝ, 4 ≤ B₂ ∧
  ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  let L := Real.log (N : ℝ)
  let z := Real.exp (L ^ ((99 : ℝ) / 100))
  ∀ (lam0 : ℝ) (B : ℕ) (J : Fin k → ℕ), B₂ * Real.log L ≤ lam0 → 2 ^ B * lam0 ≤ L ^ ((1 : ℝ) / 100) →
    (∀ i : Fin k, 1 ≤ J i ∧ J i ≤ B) → (∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → J i + 3 ≤ J j) →
  let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (2 ^ (J i - 1) * lam0) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 ^ J i * lam0))
  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1)
  ∀ M₁ M₂ : ℕ, (N : ℝ) ^ (lam / 11) ≤ (M₁ : ℝ) → (N : ℝ) ^ (lam / 11) ≤ (M₂ : ℝ) →
  ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ 2 * L) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n N) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ z < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
          β n * ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ N - m * n), c ((N - m * n) / a)‖
      ≤ (N : ℝ) * L ^ (-(A + 1))

lemma sum_scale {ι : Type*} (s : Finset ℕ) (t : ℕ → Finset ℕ) (r : ℕ → ℕ → Finset ι)
    (f : ℕ → ℂ) (g : ℕ → ℂ) (h : ℕ → ℕ → ι → ℂ) (w : ℂ) :
    (∑ m ∈ s, f m * ∑ n ∈ t m, g n * (w * ∑ a ∈ r m n, h m n a)) =
      w * ∑ m ∈ s, f m * ∑ n ∈ t m, g n * ∑ a ∈ r m n, h m n a := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun a _ => by ring


lemma final_step (S : ℂ) (V K X : ℝ) (hV0 : 0 < V) (hVK : V ≤ K) (hX : 0 ≤ X)
    (h : ‖1 / (V : ℂ) * S‖ ≤ X) : ‖S‖ ≤ K * X := by
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV0.ne'
  have hn : ‖1 / (V : ℂ) * S‖ = ‖S‖ / V := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0.le]
    ring
  rw [hn, div_le_iff₀ hV0] at h
  calc ‖S‖ ≤ X * V := h
    _ ≤ X * K := mul_le_mul_of_nonneg_left hVK hX
    _ = K * X := mul_comm _ _

theorem blkHypH_proof : BlkHypH := by
  obtain ⟨Cm, hCm, hMert⟩ :=
    Conjectures.Goldbach.KcTargetLem105MertensShort (1 / 2) (by norm_num) nonvanish_half
  obtain ⟨Y₀, hY₀3, hY₀⟩ := mertens_err_small Cm hCm
  intro A hA
  obtain ⟨k, hk1, hk⟩ := Conjectures.Goldbach.KcTargetCor28Bilinear zeroFree_half
    (1 / 100) (99 / 100) (4 / 5) (9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 2 (A + 2) (by norm_num) (by linarith)
  refine ⟨k, hk1, ?_⟩
  intro lam hlam0 hlam1
  obtain ⟨B₀, hB₀, hB⟩ := hk k le_rfl
  refine ⟨max B₀ 4, le_max_right _ _, ?_⟩
  intro η hη0 hη1
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hB (lam / 11) η (by positivity) (by linarith) hη0 hη1
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hLtend.eventually_ge_atTop (max (max Y₀ 3) (2 ^ k * C₀)))
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN
  have hLbig : max (max Y₀ 3) (2 ^ k * C₀) ≤ Real.log (N : ℝ) :=
    hN₂ N (le_trans (le_max_right _ _) hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hL3 : 3 ≤ Real.log (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hLY : Y₀ ≤ Real.log (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLC : 2 ^ k * C₀ ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hLbig
  have h0 := hN₁ N hNN₁
  dsimp only at h0
  intro L z lam0 B J hlam0 hlamB hJ hgap P inA M₁ M₂ hM₁ hM₂ u v hu hv β hβ hβs c hc
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hB4 : (4 : ℝ) ≤ max B₀ 4 := le_max_right _ _
  have hlam0L : Real.log L ≤ lam0 := by nlinarith
  have hlam0nn : 0 ≤ lam0 := le_trans hlogL hlam0L
  have hdbl : ∀ i : Fin k, 2 * (2 ^ (J i - 1) * lam0) = 2 ^ J i * lam0 :=
    fun i => two_pow_pred_mul _ (hJ i).1 _
  -- the conditions of Cor28 for the scales `lamC`
  have hl1 : B₀ * Real.log L ≤ lamC k J lam0 1 := by
    have h := lamC_succ k J lam0 ⟨0, by omega⟩
    change lamC k J lam0 1 = _ at h
    rw [h]
    have h2 : (1 : ℝ) ≤ 2 ^ (J ⟨0, by omega⟩ - 1) := one_le_pow₀ (by norm_num)
    have h3 : B₀ * Real.log L ≤ max B₀ 4 * Real.log L :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL
    nlinarith
  have hl2 : lamC k J lam0 k ≤ L ^ (1 / 100 : ℝ) := by
    have h := lamC_succ k J lam0 ⟨k - 1, by omega⟩
    have hk' : k - 1 + 1 = k := by omega
    simp only [hk'] at h
    rw [h]
    have h2 : (2 : ℝ) ^ (J ⟨k - 1, by omega⟩ - 1) ≤ 2 ^ B :=
      pow_le_pow_right₀ (by norm_num) (by have := (hJ ⟨k - 1, by omega⟩).2; omega)
    have h3 : (1 : ℝ) / 100 = 1 / 100 := rfl
    calc (2 : ℝ) ^ (J ⟨k - 1, by omega⟩ - 1) * lam0 ≤ 2 ^ B * lam0 :=
          mul_le_mul_of_nonneg_right h2 hlam0nn
      _ ≤ L ^ ((1 : ℝ) / 100) := hlamB
  have hl3 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lamC k J lam0 i ≤ lamC k J lam0 (i + 1) := by
    intro i hi1 hik
    have ha := lamC_succ k J lam0 ⟨i - 1, by omega⟩
    have hb := lamC_succ k J lam0 ⟨i, hik⟩
    have hi' : i - 1 + 1 = i := by omega
    simp only [hi'] at ha
    simp only at hb
    rw [ha, hb]
    have hg := hgap ⟨i - 1, by omega⟩ ⟨i, hik⟩ (by simp only; omega)
    have hJa := (hJ ⟨i - 1, by omega⟩).1
    obtain ⟨d, hd⟩ : ∃ d, J ⟨i, hik⟩ - 1 = (J ⟨i - 1, by omega⟩ - 1) + (3 + d) :=
      ⟨J ⟨i, hik⟩ - 1 - (J ⟨i - 1, by omega⟩ - 1) - 3, by omega⟩
    rw [hd, pow_add]
    have e2 : (8 : ℝ) ≤ 2 ^ (3 + d) := by
      rw [pow_add]
      have := one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2) (n := d)
      norm_num
      linarith
    have hp : 0 ≤ (2 : ℝ) ^ (J ⟨i - 1, by omega⟩ - 1) * lam0 := by positivity
    nlinarith
  have h1 := h0 (lamC k J lam0) hl1 hl2 hl3
  simp only [lamC_succ, hdbl] at h1
  have hβ' : ∀ n, ‖β n‖ ≤ L ^ (2 : ℝ) := by
    intro n
    rw [Real.rpow_two]
    nlinarith [hβ n]
  have hβs' : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0 := by
    intro n hn
    apply hβs
    rintro ⟨h₁, h₂, _, h₄⟩
    exact hn ⟨h₁, h₂, h₄⟩
  have h2 := h1 M₁ M₂ hM₁ hM₂ M₁ (2 * M₁) le_rfl le_rfl u v hu hv β hβ' hβs' c hc
  rw [sum_scale (ι := ℕ)] at h2
  have hlogN : Real.log (N : ℝ) = L := rfl
  rw [hlogN] at h2
  have hsum : ∀ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) ≤ 2 := by
    intro i
    set y := Real.exp (2 ^ (J i - 1) * lam0) with hy
    have hyL : L ≤ y := by
      have h2i : (1 : ℝ) ≤ 2 ^ (J i - 1) := one_le_pow₀ (by norm_num)
      have : Real.log L ≤ 2 ^ (J i - 1) * lam0 := by nlinarith
      calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
        _ ≤ y := Real.exp_le_exp.mpr this
    have hy3 : 3 ≤ y := le_trans hL3 hyL
    have hyY : Y₀ ≤ y := le_trans hLY hyL
    have hM := hMert y hy3
    have hE := hY₀ y hyY
    have hsq : Real.exp (2 ^ J i * lam0) = y ^ 2 := by
      rw [← hdbl i, hy, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    have hsub : P i ⊆ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter
        (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)) := by
      intro ℓ hℓ
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
      obtain ⟨⟨h1ℓ, _⟩, hpr, _, hlo, hhi⟩ := hℓ
      refine ⟨⟨h1ℓ, Nat.le_floor ?_⟩, hpr, hlo⟩
      rw [← hsq]
      exact hhi
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ℓ _ _ => by positivity : ∀ ℓ ∈ _, ℓ ∉ P i → (0 : ℝ) ≤ 1 / (ℓ : ℝ))
    have hab := (abs_le.mp hM).2
    have hl2 := Real.log_two_lt_d9
    linarith
  have hsum0 : ∀ i : Fin k, 0 ≤ ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) :=
    fun i => Finset.sum_nonneg fun ℓ _ => by positivity
  have hX : 0 ≤ C₀ * (N : ℝ) * L ^ (-(A + 2)) := by
    have := Real.rpow_nonneg hL0.le (-(A + 2))
    positivity
  have hfin : (2 : ℝ) ^ k * (C₀ * (N : ℝ) * L ^ (-(A + 2))) ≤ (N : ℝ) * L ^ (-(A + 1)) := by
    have hsplit : L ^ (-(A + 2)) = L ^ (-(A + 1)) * L⁻¹ := by
      rw [show -(A + 2) = -(A + 1) + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one]
    have hc : (2 : ℝ) ^ k * C₀ * L⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ hL0]
      linarith
    have ht : 0 ≤ (N : ℝ) * L ^ (-(A + 1)) := by
      have := Real.rpow_nonneg hL0.le (-(A + 1))
      positivity
    rw [hsplit]
    calc (2 : ℝ) ^ k * (C₀ * (N : ℝ) * (L ^ (-(A + 1)) * L⁻¹))
        = ((2 : ℝ) ^ k * C₀ * L⁻¹) * ((N : ℝ) * L ^ (-(A + 1))) := by ring
      _ ≤ 1 * ((N : ℝ) * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_right hc ht
      _ = (N : ℝ) * L ^ (-(A + 1)) := one_mul _
  by_cases hne : ∀ i : Fin k, (P i).Nonempty
  · have hVpos : 0 < ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) := by
      refine Finset.prod_pos fun i _ => Finset.sum_pos (fun ℓ hℓ => ?_) (hne i)
      have : 1 ≤ ℓ := by
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hℓ
        exact hℓ.1.1
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast this
      positivity
    have hVle : ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) ≤ 2 ^ k := by
      calc ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) ≤ ∏ _i : Fin k, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => hsum0 i) (fun i _ => hsum i)
        _ = 2 ^ k := by simp
    exact le_trans (final_step _ _ _ _ hVpos hVle hX h2) hfin
  · simp only [not_forall, Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨i, hi⟩ := hne
    have hnA : ∀ a, ¬ inA a := by
      rintro a ⟨_, _, ha⟩
      have h := ha i
      simp [hi] at h
    have ht : 0 ≤ (N : ℝ) * L ^ (-(A + 1)) := by
      have := Real.rpow_nonneg hL0.le (-(A + 1))
      positivity
    simpa [hnA] using ht

/-! ## Bridge to `HypHT` (the form used for Proposition 11.8) -/

/-- the marks of the `i`-th interval of the chain `J` (exclusion modulus `N`) -/
noncomputable def chainP (N : ℕ) (lam0 : ℝ) {k : ℕ} (J : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (2 ^ (J i - 1) * lam0) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 ^ J i * lam0))

/-- the set `A_J` (one mark from each interval of the chain) -/
noncomputable def chainA (N : ℕ) (lam0 : ℝ) {k : ℕ} (J : Fin k → ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ chainP N lam0 J i)).card = 1))

/-- Lemma 11.7(ii) in the form `HypHT (99/100) (lam/11) A η N (A_J)`. -/
theorem hypHT_chain : ∀ A : ℝ, 1 ≤ A → ∃ k : ℕ, 1 ≤ k ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 4 →
    ∃ B₂ : ℝ, 4 ≤ B₂ ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (lam0 : ℝ) (B : ℕ) (J : Fin k → ℕ), B₂ * Real.log (Real.log (N : ℝ)) ≤ lam0 →
      2 ^ B * lam0 ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 100) →
      (∀ i : Fin k, 1 ≤ J i ∧ J i ≤ B) → (∀ i j : Fin k, (i : ℕ) + 1 = (j : ℕ) → J i + 3 ≤ J j) →
      HypHT (99 / 100) (lam / 11) A η N (chainA N lam0 J) := by
  intro A hA
  obtain ⟨k, hk1, hk⟩ := blkHypH_proof A hA
  refine ⟨k, hk1, fun lam hl0 hl1 => ?_⟩
  obtain ⟨B₂, hB₂, hB⟩ := hk lam hl0 hl1
  refine ⟨B₂, hB₂, fun η hη0 hη1 => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hB η hη0 hη1
  refine ⟨max N₀ 3, fun N hN lam0 B J hlam0 hlamB hJ hgap => ?_⟩
  have hmine := hN₀ N (le_trans (le_max_left _ _) hN) lam0 B J hlam0 hlamB hJ hgap
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  intro M₁ M₂ hM₁ hM₂ u v hu hv β hβ hβs c hc
  have hβs' : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ (n = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) <
      (n.minFac : ℝ)) ∧ Nat.Coprime n N) → β n = 0 := by
    intro n hn
    by_contra hb
    exact hn (hβs n hb)
  have h1 := hmine M₁ M₂ hM₁ hM₂ u v hu hv β hβ hβs' c hc
  refine le_trans (le_of_eq ?_) (le_trans h1 ?_)
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hnu : ((nuz (99 / 100) N m : ℝ) : ℂ) =
        (if m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) := by
      unfold nuz zcut
      split_ifs <;> simp
    rw [hnu]
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hb0 : ¬ Nat.Coprime n N → β n = 0 := by
      intro hcop
      by_contra hb
      exact hcop (hβs n hb).2.2.2
    by_cases hcop : Nat.Coprime n N
    · by_cases hr : u ≤ m * n ∧ m * n ≤ v
      · rw [if_pos hr, if_pos ⟨hcop, hr⟩, chainA, Finset.filter_filter]
        rfl
      · rw [if_neg hr, if_neg (fun h => hr h.2)]
    · rw [hb0 hcop]
      simp
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

end KcSatheTarget
