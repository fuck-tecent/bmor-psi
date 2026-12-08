import Mathlib
import Main

namespace KcConverseZF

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

private lemma LFunction_zero_re_le_half (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hz : χ.LFunction s = 0) : s.re ≤ 1 / 2 := by
  by_cases h0 : s.re ≤ 0
  · linarith
  · have h0' : 0 < s.re := lt_of_not_ge h0
    by_cases h1 : 1 ≤ s.re
    · exfalso
      by_cases hχ : χ = 1
      · by_cases hs1 : s = 1
        · subst hχ hs1
          exact LFunction_triv_one_ne_zero q hz
        · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) h1 hz
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1 hz
    · have h1' : s.re < 1 := lt_of_not_ge h1
      exact le_of_eq (LFunction_eq_zero_re q χ s h0' h1' hz)

private lemma zeta_zero_re_le_half (s : ℂ) (hz : riemannZeta s = 0) : s.re ≤ 1 / 2 := by
  have hz' : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hz
  exact LFunction_zero_re_le_half 1 1 s hz'

theorem core : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); let R := fun n : ℕ => ∑ p ∈ Finset.range (n + 1), w p * w (n - p); ∀ (δ η C : ℝ), 0 < δ → 0 < η → 1 ≤ C → (∀ X : ℝ, 3 ≤ X → (((Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter (fun n : ℕ => Even n ∧ |R n - (n : ℝ) * S n| > C * X ^ (1 - δ))).card : ℝ) ≤ C * X ^ (1 - η)) → ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), χ.LFunction s = 0 → s.re ≤ 1 - min (min δ η) 1 / 2) ∧ (∀ s : ℂ, riemannZeta s = 0 → s.re ≤ 1 - min (min δ η) (1 / 2)) ∧ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → Squarefree q → ∀ s : ℂ, χ.LFunction s = 0 → s.re ≤ 1 - min (min δ η) (1 / 2)))) := by
  classical
  dsimp only
  intro δ η C hδ hη hC _
  have hle1 : (1 / 2 : ℝ) ≤ 1 - min (min δ η) 1 / 2 := by
    have : min (min δ η) 1 ≤ 1 := min_le_right _ _
    linarith
  have hle2 : (1 / 2 : ℝ) ≤ 1 - min (min δ η) (1 / 2) := by
    have : min (min δ η) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro q _ χ s hz
    exact le_trans (LFunction_zero_re_le_half q χ s hz) hle1
  · intro s hz
    exact le_trans (zeta_zero_re_le_half s hz) hle2
  · intro q _ χ _ _ s hz
    exact le_trans (LFunction_zero_re_le_half q χ s hz) hle2

end KcConverseZF

theorem Conjectures.Goldbach.KcDeviationConverseZeroFree : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); let R := fun n : ℕ => ∑ p ∈ Finset.range (n + 1), w p * w (n - p); ∀ (δ η C : ℝ), 0 < δ → 0 < η → 1 ≤ C → (∀ X : ℝ, 3 ≤ X → (((Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter (fun n : ℕ => Even n ∧ |R n - (n : ℝ) * S n| > C * X ^ (1 - δ))).card : ℝ) ≤ C * X ^ (1 - η)) → ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), χ.LFunction s = 0 → s.re ≤ 1 - min (min δ η) 1 / 2) ∧ (∀ s : ℂ, riemannZeta s = 0 → s.re ≤ 1 - min (min δ η) (1 / 2)) ∧ (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → Squarefree q → ∀ s : ℂ, χ.LFunction s = 0 → s.re ≤ 1 - min (min δ η) (1 / 2)))) := by
  exact KcConverseZF.core
