import Mathlib
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardSieveBase
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS3
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore

open Finset BigOperators

namespace Merikoski4

/-!
Uniform asymptotics for squarefree harmonic sums over arbitrary prime-avoidance sets `S`
(covering both `W' = primorial D * W_bad` and `z_* = ⌊(log X)^4⌋`), exact `φ`-Selberg
diagonalization `selbergPhi`, and uniform 1D Maynard-Tao weight integrals `I1S`, `J1S`, `M1S`.
-/

/-- Upper bound `primorial D ≤ exp (6 * D)` from Chebyshev's bound on `psi`. -/
lemma primorial_le_exp_six (D : ℕ) : (TZPS.primorial D : ℝ) ≤ Real.exp (6 * (D : ℝ)) := by
  have hpos : (0 : ℝ) < (TZPS.primorial D : ℝ) := by exact_mod_cast TZPS.primorial_pos D
  rw [← Real.log_le_iff_le_exp hpos]
  unfold TZPS.primorial
  rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero]
  have hle_psi : (∑ p ∈ (Finset.Icc 2 D).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Chebyshev.psi (D : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    have hrew : (∑ p ∈ (Finset.Icc 2 D).filter Nat.Prime, Real.log (p : ℝ)) =
        ∑ p ∈ (Finset.Icc 2 D).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_congr rfl fun p hp =>
        (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rcases Finset.mem_filter.mp hp with ⟨hI, _⟩
    rcases Finset.mem_Icc.mp hI with ⟨h2, hD⟩
    exact Finset.mem_Ioc.mpr ⟨by omega, hD⟩
  have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg D)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  nlinarith

/-- Smooth integers in `Icc 1 u` whose prime factors all lie in `S`. -/
def smoothSet (S : Finset ℕ) (u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 u).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ S)

/-- Squarefree integers in `Icc 1 u` with no prime factor in `S`. -/
def roughSqf (S : Finset ℕ) (u : ℕ) : Finset ℕ :=
  (Finset.Icc 1 u).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ∉ S)

/-- Squarefree totient-reciprocal sum avoiding prime set `S`. -/
noncomputable def roughHarmonic (S : Finset ℕ) (u : ℕ) : ℝ :=
  ∑ d ∈ roughSqf S u, (1 : ℝ) / (d.totient : ℝ)

/-- Inverse Euler product `∏_{p ∈ S} (1 - 1/p)⁻¹`. -/
noncomputable def eulerInv (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹

lemma eulerInv_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < eulerInv S := by
  unfold eulerInv
  refine Finset.prod_pos fun p hp => inv_pos.mpr ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

lemma eulerInv_ge_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 1 ≤ eulerInv S := by
  unfold eulerInv
  have h1 : (1 : ℝ) = ∏ _p ∈ S, (1 : ℝ) := by simp
  conv_lhs => rw [h1]
  refine TZPS.prod_le_prod_nonneg (fun _ _ => zero_le_one) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h1p : 0 < 1 / (p : ℝ) := by positivity
  rw [one_le_inv₀ hpos]; linarith

lemma eulerInv_primeFactors_eq {W : ℕ} (hW : 1 ≤ W) :
    eulerInv W.primeFactors = (W : ℝ) / (W.totient : ℝ) := by
  unfold eulerInv
  have htot := Nat.totient_eq_mul_prod_factors W
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have htotR : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hq : ((W.totient : ℚ) : ℝ) = (((W : ℚ) * ∏ p ∈ W.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      exact_mod_cast htot
    simpa [one_div] using hq
  rw [htotR, Finset.prod_inv_distrib]
  have hprod_pos : 0 < ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  field_simp [hWpos.ne', hprod_pos.ne']

lemma roughSqf_primeFactors_eq {W : ℕ} (hW : 1 ≤ W) (u : ℕ) :
    roughSqf W.primeFactors u = TZPS.CoordSqf u W := by
  ext d
  simp only [roughSqf, TZPS.mem_CoordSqf_iff, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hdu⟩, hsq, hnot⟩
    refine ⟨hd1, hdu, hsq, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hp := Nat.minFac_prime hne
    have hpg := Nat.minFac_dvd (Nat.gcd d W)
    have hpd : (Nat.gcd d W).minFac ∣ d := hpg.trans (Nat.gcd_dvd_left d W)
    have hpW : (Nat.gcd d W).minFac ∣ W := hpg.trans (Nat.gcd_dvd_right d W)
    exact hnot _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
      (Nat.mem_primeFactors.mpr ⟨hp, hpW, by omega⟩)
  · rintro ⟨hd1, hdu, hsq, hcop⟩
    refine ⟨⟨hd1, hdu⟩, hsq, fun p hp hpW => ?_⟩
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpW))

/-- Finite geometric sum over exponent tuples `e : S → range (E + 1)` matches `∏_{p ∈ S} ∑_{k ≤ E} p^{-k*s}`. -/
lemma sum_smooth_pow_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ) (s : ℝ) :
    (∑ e ∈ Fintype.piFinset (fun _ : S => Finset.range (E + 1)),
        (((∏ p : S, (p : ℕ) ^ (e p) : ℕ) : ℝ) ^ (-s))) =
      ∏ p ∈ S, ∑ k ∈ Finset.range (E + 1), ((p : ℝ) ^ (-s)) ^ k := by
  have hpt : ∀ e : S → ℕ,
      (((∏ p : S, (p : ℕ) ^ (e p) : ℕ) : ℝ) ^ (-s)) =
        ∏ p : S, ((p : ℝ) ^ (-s)) ^ (e p) := fun e => by
    have hprod_rpow : ∀ (t : Finset S) (f : S → ℝ), (∀ p ∈ t, 0 ≤ f p) →
        (∏ p ∈ t, f p) ^ (-s) = ∏ p ∈ t, (f p) ^ (-s) := by
      intro t f hf
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a t)) (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)),
          ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
    rw [Nat.cast_prod, hprod_rpow Finset.univ (fun p : S => (((p : ℕ) ^ (e p) : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((p : ℝ) ^ (-s)), ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  simp_rw [hpt]
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_coe_sort S (fun p => ∑ k ∈ Finset.range (E + 1), ((p : ℝ) ^ (-s)) ^ k)

/-- Injectivity of `e ↦ ∏ p^{e p}` on exponent tuples over a finite set of primes `S`. -/
lemma prod_prime_pow_injective {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Function.Injective (fun e : S → ℕ => ∏ p : S, (p : ℕ) ^ (e p)) := by
  intro e1 e2 heq
  funext ⟨q, hq⟩
  have hfac := congrArg (fun n => n.factorization q) heq
  have hcalc : ∀ e : S → ℕ, (∏ p : S, (p : ℕ) ^ (e p)).factorization q = e ⟨q, hq⟩ := fun e => by
    have hne : ∀ p : S, (p : ℕ) ^ (e p) ≠ 0 := fun p => pow_ne_zero _ (hS p.1 p.2).ne_zero
    have hsum_apply : ∀ (t : Finset S) (g : S → ℕ →₀ ℕ),
        (∑ x ∈ t, g x) q = ∑ x ∈ t, g x q := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [Nat.factorization_prod (fun p _ => hne p), hsum_apply]
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q hq).factorization_self, mul_one]
    · intro p _ hpne
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hpq : p.1 ≠ q := fun h => hpne (Subtype.ext h)
      have h0 : (p.1).factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, (hS p.1 p.2).primeFactors]; simp [hpq.symm])
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcalc e1, hcalc e2] at hfac
  exact hfac

/-- Upper bound `∑_{m ∈ smoothSet S u} 1/m ≤ eulerInv S`. -/
lemma sum_inv_smoothSet_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (u : ℕ) :
    (∑ m ∈ smoothSet S u, (1 : ℝ) / (m : ℝ)) ≤ eulerInv S := by
  set E := u
  set Box := Fintype.piFinset (fun _ : S => Finset.range (E + 1))
  let f : (S → ℕ) → ℕ := fun e => ∏ p : S, (p : ℕ) ^ (e p)
  have himg : smoothSet S u ⊆ Box.image f := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, hpf⟩
    rcases Finset.mem_Icc.mp hI with ⟨hm1, hmu⟩
    refine Finset.mem_image.mpr ⟨fun p => m.factorization p.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_range]
      have hpow : (p.1) ^ (m.factorization p.1) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
      have hlt : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
      have h2p : 2 ^ (m.factorization p.1) ≤ (p.1) ^ (m.factorization p.1) :=
        Nat.pow_le_pow_left (hS p.1 p.2).two_le _
      omega
    · dsimp only [f]
      have hfac := Nat.prod_factorization_pow_eq_self (show m ≠ 0 by omega)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [← hfac]
      rw [Finset.prod_coe_sort S (fun p => p ^ (m.factorization p))]
      symm
      refine Finset.prod_subset hpf fun p _ hpnot => ?_
      have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
  have hle1 : (∑ m ∈ smoothSet S u, (1 : ℝ) / (m : ℝ)) ≤
      ∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ) := by
    calc _ ≤ ∑ m ∈ Box.image f, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
      _ = ∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ) :=
          Finset.sum_image (fun e1 _ e2 _ h => prod_prime_pow_injective hS h)
  have hsum_eq : (∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ)) =
      ∏ p ∈ S, ∑ k ∈ Finset.range (E + 1), ((p : ℝ)⁻¹) ^ k := by
    have h1 := sum_smooth_pow_eq_prod hS E 1
    have hrew : (∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ)) =
        ∑ e ∈ Box, (((f e : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Real.rpow_neg_one, one_div]
    rw [hrew, h1]
    refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_neg_one]
  refine hle1.trans (hsum_eq.le.trans ?_)
  unfold eulerInv
  refine TZPS.prod_le_prod_nonneg (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; linarith
  have hgeom := geom_sum_eq (ne_of_lt hpinv_lt) (E + 1)
  rw [hgeom, one_div]
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have hrew : ((p : ℝ)⁻¹ ^ (E + 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ (E + 1)) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq]; ring
  rw [hrew]
  have hpow_nn : 0 ≤ (p : ℝ)⁻¹ ^ (E + 1) := by positivity
  have hle : (1 - (p : ℝ)⁻¹ ^ (E + 1)) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  simpa [one_div] using hle

/-- Universal lower bound `log u / eulerInv S ≤ roughHarmonic S u`. -/
theorem roughHarmonic_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {u : ℕ} (hu : 1 ≤ u) :
    Real.log (u : ℝ) / eulerInv S ≤ roughHarmonic S u := by
  have heu_pos : 0 < eulerInv S := eulerInv_pos hS
  rw [div_le_iff₀ heu_pos]
  -- Every `n ∈ Icc 1 u` factors as `n = m * b` (`m` S-smooth, `b` S-rough),
  -- and `b = d * t` where `d = rad(b) ∈ roughSqf S u` and `t` is `d.primeFactors`-smooth.
  have hlog_le : Real.log (u : ℝ) ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) := by
    have htele : Real.log ((u + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) := by
      induction u, hu using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h ⊢; linarith
      | succ j hj ih =>
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hstep : Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) hj1_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < ((j + 2 : ℕ) : ℝ) by positivity) hj1_pos)
          have h2 : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = 1 / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hj1_pos.ne']; ring
          linarith
        linarith
    exact (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast Nat.le_succ u)).trans htele
  -- Factor every `n ∈ Icc 1 u` into `(m, d, t)` where `m ∈ smoothSet S u`, `d ∈ roughSqf S u`, `t ∈ smoothSet d.primeFactors u`.
  set T := (smoothSet S u) ×ˢ ((roughSqf S u).sigma (fun d => smoothSet d.primeFactors u))
  let mul3 : ℕ × (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 * (x.2.1 * x.2.2)
  have hcov : Finset.Icc 1 u ⊆ T.image mul3 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnu⟩
    have hn0 : n ≠ 0 := by omega
    let m : ℕ := ∏ p ∈ n.primeFactors.filter (· ∈ S), p ^ (n.factorization p)
    let b : ℕ := ∏ p ∈ n.primeFactors.filter (· ∉ S), p ^ (n.factorization p)
    have hnb : m * b = n := by
      have hdisj : Disjoint (n.primeFactors.filter (· ∈ S)) (n.primeFactors.filter (· ∉ S)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : n.primeFactors.filter (· ∈ S) ∪ n.primeFactors.filter (· ∉ S) = n.primeFactors := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      dsimp only [m, b]
      rw [← Finset.prod_union hdisj, hunion]
      have hfac := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at hfac
    have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hb_pos : 1 ≤ b := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hm_le : m ≤ u := (Nat.le_mul_of_pos_right m hb_pos).trans (hnb.le.trans hnu)
    have hb_le : b ≤ u := (Nat.le_mul_of_pos_left b hm_pos).trans (hnb.le.trans hnu)
    have hm_mem : m ∈ smoothSet S u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
      have hqq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have heq := (Nat.prime_dvd_prime_iff_eq hpp hqq).mp (hpp.dvd_of_dvd_pow hpq)
      rw [heq]; exact (Finset.mem_filter.mp hq).2
    let d : ℕ := ∏ p ∈ b.primeFactors, p
    have hd_dvd : d ∣ b := Nat.prod_primeFactors_dvd b
    let t : ℕ := b / d
    have hdt : d * t = b := Nat.mul_div_cancel' hd_dvd
    have hd_pos : 1 ≤ d := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have ht_pos : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hb_pos hd_dvd) hd_pos
    have hd_sqf : Squarefree d := by
      have hsq_prod : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → Squarefree (∏ p ∈ R, p) := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _; simp [squarefree_one]
        | insert p s hps ih =>
          intro hpr
          rw [Finset.prod_insert hps]
          have hp := hpr p (Finset.mem_insert_self p s)
          have hs := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
            Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr fun h => hps (h ▸ hq)
          exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩
      exact hsq_prod b.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hd_pf : d.primeFactors = b.primeFactors := by
      ext p
      constructor
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
        have hqq := Nat.prime_of_mem_primeFactors hq
        rw [(Nat.prime_dvd_prime_iff_eq hpp hqq).mp hpq]; exact hq
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        exact Nat.mem_primeFactors.mpr ⟨hpp, Finset.dvd_prod_of_mem id hp, by omega⟩
    have hd_rough : d ∈ roughSqf S u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hb_pos hd_dvd).trans hb_le⟩,
        hd_sqf, fun p hp => ?_⟩
      rw [hd_pf] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpb := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpb
      have hqq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [(Nat.prime_dvd_prime_iff_eq hpp hqq).mp (hpp.dvd_of_dvd_pow hpq)]
      exact (Finset.mem_filter.mp hq).2
    have ht_mem : t ∈ smoothSet d.primeFactors u := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, (Nat.div_le_self b d).trans hb_le⟩, fun p hp => ?_⟩
      rw [hd_pf]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpt : p ∣ b := (Nat.dvd_of_mem_primeFactors hp).trans ⟨d, by rw [mul_comm, hdt]⟩
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpt, by omega⟩
    refine Finset.mem_image.mpr ⟨(m, ⟨d, t⟩), Finset.mem_product.mpr ⟨hm_mem, Finset.mem_sigma.mpr ⟨hd_rough, ht_mem⟩⟩, ?_⟩
    dsimp only [mul3]; rw [hdt, hnb]
  have hsum_le : (∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ)) ≤
      (∑ m ∈ smoothSet S u, (1 : ℝ) / (m : ℝ)) *
        (∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ) * ∑ t ∈ smoothSet d.primeFactors u, (1 : ℝ) / (t : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ T.image mul3, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ T, (1 : ℝ) / ((mul3 x : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = _ := by
          dsimp only [T, mul3]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          push_cast; ring
  have hinner_le : (∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ) * ∑ t ∈ smoothSet d.primeFactors u, (1 : ℝ) / (t : ℝ)) ≤
      roughHarmonic S u := by
    unfold roughHarmonic
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hsm := sum_inv_smoothSet_le (S := d.primeFactors) (fun p hp => Nat.prime_of_mem_primeFactors hp) u
    rw [eulerInv_primeFactors_eq hd1] at hsm
    have h1 := mul_le_mul_of_nonneg_left hsm (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    refine h1.trans_eq ?_
    field_simp [hd_ne]
  have hm_le := sum_inv_smoothSet_le hS u
  have hrh_nn : 0 ≤ roughHarmonic S u := Finset.sum_nonneg fun _ _ => by positivity
  have hcomb := mul_le_mul hm_le hinner_le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    heu_pos.le
  linarith [hlog_le, hsum_le, hcomb]

/-- Elementary upper bound `∑_{n ∈ Icc 1 N} 1/n ≤ log N + 1` for `1 ≤ N`. -/
lemma harmonic_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
      rw [← Real.log_div hj1pos.ne' hjpos.ne']
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hj1pos hjpos)
      have hrew : 1 - (((j + 1 : ℕ) : ℝ) / (j : ℝ))⁻¹ = 1 / ((j + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hjpos.ne', hj1pos.ne']; ring
      linarith
    linarith

/-- Uniform bound `d / φ(d) ≤ exp (log u / (Z0 * log Z0))` when every prime factor of `d ≤ u` exceeds `Z0 ≥ 2`. -/
lemma self_div_totient_le_exp {d u Z0 : ℕ} (hd1 : 1 ≤ d) (hdu : d ≤ u) (hZ0 : 2 ≤ Z0)
    (hrough : ∀ p ∈ d.primeFactors, Z0 < p) :
    (d : ℝ) / (d.totient : ℝ) ≤ Real.exp (Real.log (u : ℝ) / ((Z0 : ℝ) * Real.log (Z0 : ℝ))) := by
  rw [← eulerInv_primeFactors_eq hd1]
  unfold eulerInv
  have hZ0pos : (0 : ℝ) < (Z0 : ℝ) := by exact_mod_cast (by omega : 0 < Z0)
  have hlogZ0 : 0 < Real.log (Z0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z0))
  have hcard : (d.primeFactors.card : ℝ) ≤ Real.log (u : ℝ) / Real.log (Z0 : ℝ) := by
    rw [le_div_iff₀ hlogZ0]
    have hpow : (Z0 : ℝ) ^ d.primeFactors.card ≤ (u : ℝ) := by
      have hnat : Z0 ^ d.primeFactors.card ≤ d := by
        have h1 : Z0 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, Z0 := by simp
        conv_lhs => rw [h1]
        exact (Finset.prod_le_prod' fun p hp => (hrough p hp).le).trans
          (Nat.le_of_dvd hd1 (Nat.prod_primeFactors_dvd d))
      exact_mod_cast (hnat.trans hdu)
    have hlog := Real.log_le_log (pow_pos hZ0pos _) hpow
    rwa [Real.log_pow] at hlog
  have hprod_le : (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹) ≤
      ∏ _p ∈ d.primeFactors, Real.exp (1 / (Z0 : ℝ)) := by
    refine TZPS.prod_le_prod_nonneg (fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)) fun p hp => ?_
    have hpZ : (Z0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (hrough p hp)
    have hrew : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]; ring
    rw [hrew]
    have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / (Z0 : ℝ) := one_div_le_one_div_of_le hZ0pos (by linarith)
    linarith [Real.add_one_le_exp (1 / (Z0 : ℝ))]
  rw [Finset.prod_const, ← Real.exp_nat_mul] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have h1 := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ 1 / (Z0 : ℝ) by positivity)
  refine h1.trans_eq ?_
  ring

/-- Uniform bound `φ(d) / totient2(d) ≤ exp (2 * log u / (Z0 * log Z0))` for squarefree `d ≤ u`
with all prime factors `> Z0 ≥ 3`. -/
lemma totient_div_totient2_le_exp {d u Z0 : ℕ} (hd1 : 1 ≤ d) (hdu : d ≤ u) (hsq : Squarefree d)
    (hZ0 : 3 ≤ Z0) (hrough : ∀ p ∈ d.primeFactors, Z0 < p) :
    (d.totient : ℝ) / (TZPS.totient2 d : ℝ) ≤
      Real.exp (2 * Real.log (u : ℝ) / ((Z0 : ℝ) * Real.log (Z0 : ℝ))) := by
  have hZ0pos : (0 : ℝ) < (Z0 : ℝ) := by exact_mod_cast (by omega : 0 < Z0)
  have hlogZ0 : 0 < Real.log (Z0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z0))
  have hcard : (d.primeFactors.card : ℝ) ≤ Real.log (u : ℝ) / Real.log (Z0 : ℝ) := by
    rw [le_div_iff₀ hlogZ0]
    have hpow : (Z0 : ℝ) ^ d.primeFactors.card ≤ (u : ℝ) := by
      have hnat : Z0 ^ d.primeFactors.card ≤ d := by
        have h1 : Z0 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, Z0 := by simp
        conv_lhs => rw [h1]
        exact (Finset.prod_le_prod' fun p hp => (hrough p hp).le).trans
          (Nat.le_of_dvd hd1 (Nat.prod_primeFactors_dvd d))
      exact_mod_cast (hnat.trans hdu)
    have hlog := Real.log_le_log (pow_pos hZ0pos _) hpow
    rwa [Real.log_pow] at hlog
  rw [TZPS.totient_eq_prod_primeFactors hsq (by omega), TZPS.totient2]
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hprod_le : (∏ p ∈ d.primeFactors, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ))) ≤
      ∏ _p ∈ d.primeFactors, Real.exp (2 / (Z0 : ℝ)) := by
    refine TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p hp => ?_
    have hp4 : 4 ≤ p := by have := hrough p hp; omega
    have hp4R : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hpZ : (Z0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (hrough p hp)
    have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
    have hsub2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
    rw [hsub1, hsub2]
    have hrew : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
      field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [hrew]
    have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / (Z0 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hZ0pos]
      have : (3 : ℝ) ≤ (Z0 : ℝ) := by exact_mod_cast hZ0
      nlinarith
    linarith [Real.add_one_le_exp (2 / (Z0 : ℝ))]
  rw [Finset.prod_const, ← Real.exp_nat_mul] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  have h1 := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ 2 / (Z0 : ℝ) by positivity)
  refine h1.trans_eq ?_
  ring

/-- Elementary upper bound `∑_{p ≤ N, p prime} log p / p ≤ log N + 6` for `1 ≤ N`. -/
lemma sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log (N : ℝ) + 6 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- `N * ∑_{p ≤ N} log p / p ≤ ∑_{d ≤ N} Λ(d) * (N / d) + ∑_{d ≤ N} Λ(d) ≤ N * log N + 6 * N`
  have hstep1 : (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) +
        ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => add_nonneg
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
          ArithmeticFunction.vonMangoldt_nonneg)
    have hpp := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlt : (N : ℝ) / (p : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
      have h1 : N < p * (N / p + 1) := Nat.lt_mul_div_succ N hpp.pos
      have h2 : (N : ℝ) < (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      exact ((div_lt_iff₀ hp_pos).mpr (by linarith)).le
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hmul := mul_le_mul_of_nonneg_left hlt hlog_nn
    have hre1 : (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) = Real.log (p : ℝ) * ((N : ℝ) / (p : ℝ)) := by ring
    linarith
  have hsum_log : (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
    have heq : (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) := by
      have h1 : (∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
            if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← ArithmeticFunction.vonMangoldt_sum (n := k), ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        have hkI := Finset.mem_Icc.mp hk
        constructor
        · rintro ⟨hdk, _⟩
          have hd0 : d ≠ 0 := fun h0 => by subst h0; simp at hdk; omega
          exact ⟨⟨by omega, (Nat.le_of_dvd (by omega) hdk).trans hkI.2⟩, hdk⟩
        · rintro ⟨_, hdk⟩; exact ⟨hdk, by omega⟩
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hcard : ((Finset.Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
        have hbij : ((Finset.Icc 1 N).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (N / d)).card := by
          refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
          · intro m hm
            rcases Finset.mem_Icc.mp hm with ⟨hm1, hmd⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1,
              (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d m⟩
          · intro m1 _ m2 _ h; exact mul_left_cancel₀ (by omega : d ≠ 0) h
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkI, m, rfl⟩
            rcases Finset.mem_Icc.mp hkI with ⟨h1, h2⟩
            have hm1 : 1 ≤ m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              subst hm0; simp at h1
            exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (by simpa [mul_comm] using h2)⟩, rfl⟩
        rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
      exact_mod_cast hcard.symm
    rw [heq]
    calc ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) ≤ ∑ _k ∈ Finset.Icc 1 N, Real.log (N : ℝ) :=
          Finset.sum_le_sum fun k hk => Real.log_le_log
            (by exact_mod_cast (Finset.mem_Icc.mp hk).1) (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hpsi_le : (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) ≤ 6 * (N : ℝ) := by
    have hpsi_eq : (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi (N : ℝ) := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hpsi_eq]
    have h1 := Chebyshev.psi_le_const_mul_self hNpos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    nlinarith
  have hcomb : (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 6) := by linarith
  exact le_of_mul_le_mul_left hcomb hNpos

/-- Rankin-trick lower bound on `∑_{m ∈ smoothSet S v} 1 / m`. -/
lemma sum_inv_smoothSet_ge_rankin {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Zmax v : ℕ} (hZmax : 4 ≤ Zmax) (hv : 1 ≤ v) (hS_le : ∀ p ∈ S, p ≤ Zmax)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / (4 * Real.log (Zmax : ℝ))) :
    eulerInv S * (1 - (S.card : ℝ) / (2 : ℝ) ^ v -
      (v : ℝ) ^ (-σ) * Real.exp (6 * σ * (Real.log (Zmax : ℝ) + 6))) ≤
      ∑ m ∈ smoothSet S v, (1 : ℝ) / (m : ℝ) := by
  have hZmaxR : (4 : ℝ) ≤ (Zmax : ℝ) := by exact_mod_cast hZmax
  have hlogZmax : 0 < Real.log (Zmax : ℝ) := Real.log_pos (by linarith)
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have heu_pos : 0 < eulerInv S := eulerInv_pos hS
  set E := v
  set Box := Fintype.piFinset (fun _ : S => Finset.range (E + 1))
  let f : (S → ℕ) → ℕ := fun e => ∏ p : S, (p : ℕ) ^ (e p)
  -- Split `Box` into `f e ≤ v` and `v < f e`
  have hsplit := Finset.sum_filter_add_sum_filter_not Box (fun e => f e ≤ v)
    (fun e => (1 : ℝ) / ((f e : ℕ) : ℝ))
  have hgood_le : (∑ e ∈ Box.filter (fun e => f e ≤ v), (1 : ℝ) / ((f e : ℕ) : ℝ)) ≤
      ∑ m ∈ smoothSet S v, (1 : ℝ) / (m : ℝ) := by
    have hsub : (Box.filter (fun e => f e ≤ v)).image f ⊆ smoothSet S v := by
      intro m hm
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
      have hle := (Finset.mem_filter.mp he).2
      have hpos : 1 ≤ f e := Finset.prod_pos fun (p : S) _ => pow_pos (hS p.1 p.2).pos _
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, fun q hq => ?_⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      rcases (TZPS.prime_dvd_finset_prod_iff hqp Finset.univ (fun p : S => (p : ℕ) ^ (e p))).mp (Nat.dvd_of_mem_primeFactors hq) with ⟨⟨p, hpS⟩, _, hqp_dvd⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hqp (hS p hpS)).mp (hqp.dvd_of_dvd_pow hqp_dvd)
      rw [heq]; exact hpS
    have hsum_img : (∑ m ∈ (Box.filter (fun e => f e ≤ v)).image f, (1 : ℝ) / (m : ℝ)) =
        ∑ e ∈ Box.filter (fun e => f e ≤ v), (1 : ℝ) / ((f e : ℕ) : ℝ) :=
      Finset.sum_image (fun e1 _ e2 _ h => prod_prime_pow_injective hS h)
    rw [← hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Lower bound the total box sum `∏_{p ∈ S} ∑_{k=0}^E p^{-k} ≥ eulerInv S * (1 - S.card / 2^v)`
  have htotal_ge : eulerInv S * (1 - (S.card : ℝ) / (2 : ℝ) ^ v) ≤
      ∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ) := by
    have hsum_eq : (∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ)) =
        ∏ p ∈ S, ∑ k ∈ Finset.range (E + 1), ((p : ℝ)⁻¹) ^ k := by
      have h1 := sum_smooth_pow_eq_prod hS E 1
      have hrew : (∑ e ∈ Box, (1 : ℝ) / ((f e : ℕ) : ℝ)) =
          ∑ e ∈ Box, (((f e : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
        Finset.sum_congr rfl fun e _ => by rw [Real.rpow_neg_one, one_div]
      rw [hrew, h1]
      refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by rw [Real.rpow_neg_one]
    rw [hsum_eq]
    have hfactor : ∀ p ∈ S,
        (1 - 1 / (2 : ℝ) ^ v) * (1 - 1 / (p : ℝ))⁻¹ ≤ ∑ k ∈ Finset.range (E + 1), ((p : ℝ)⁻¹) ^ k := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hpinv_lt : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      rw [geom_sum_eq (ne_of_lt hpinv_lt) (E + 1)]
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      have hrew : ((p : ℝ)⁻¹ ^ (E + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - (p : ℝ)⁻¹ ^ (E + 1)) * (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_div, ← neg_div_neg_eq, div_eq_mul_inv]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by rw [one_div]; exact hpos.le))
      have hp_pow : (p : ℝ)⁻¹ ^ (E + 1) ≤ (1 / 2 : ℝ) ^ v := by
        calc (p : ℝ)⁻¹ ^ (E + 1) ≤ (p : ℝ)⁻¹ ^ E := pow_le_pow_of_le_one (by positivity) hpinv_lt.le (Nat.le_succ E)
          _ ≤ (1 / 2 : ℝ) ^ E := pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hp2) E
      rw [one_div_pow] at hp_pow
      linarith
    have hprod_ge : (∏ _p ∈ S, (1 - 1 / (2 : ℝ) ^ v)) * eulerInv S ≤
        ∏ p ∈ S, ∑ k ∈ Finset.range (E + 1), ((p : ℝ)⁻¹) ^ k := by
      unfold eulerInv
      rw [← Finset.prod_mul_distrib]
      refine TZPS.prod_le_prod_nonneg (fun p hp => mul_nonneg ?_ ?_) hfactor
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ v := one_le_pow₀ (by norm_num)
        have h2 : 1 / (2 : ℝ) ^ v ≤ 1 := (div_le_one (by positivity)).mpr h1
        linarith
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        exact inv_nonneg.mpr (by linarith)
    rw [Finset.prod_const] at hprod_ge
    have hbern : 1 - (S.card : ℝ) / (2 : ℝ) ^ v ≤ (1 - 1 / (2 : ℝ) ^ v) ^ S.card := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ v := one_le_pow₀ (by norm_num)
      have h2 : 1 / (2 : ℝ) ^ v ≤ 1 := (div_le_one (by positivity)).mpr h1
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 : ℝ) ^ v) by linarith) S.card
      have hre1 : (1 : ℝ) + -(1 / (2 : ℝ) ^ v) = 1 - 1 / (2 : ℝ) ^ v := by ring
      have hre2 : (1 : ℝ) + (S.card : ℝ) * -(1 / (2 : ℝ) ^ v) = 1 - (S.card : ℝ) / (2 : ℝ) ^ v := by ring
      rw [hre1, hre2] at hb
      exact hb
    calc eulerInv S * (1 - (S.card : ℝ) / (2 : ℝ) ^ v)
        = (1 - (S.card : ℝ) / (2 : ℝ) ^ v) * eulerInv S := mul_comm _ _
      _ ≤ (1 - 1 / (2 : ℝ) ^ v) ^ S.card * eulerInv S := mul_le_mul_of_nonneg_right hbern heu_pos.le
      _ ≤ _ := hprod_ge
  -- Upper bound the tail `f e > v` via Rankin's trick
  have htail_le : (∑ e ∈ Box.filter (fun e => ¬ f e ≤ v), (1 : ℝ) / ((f e : ℕ) : ℝ)) ≤
      eulerInv S * ((v : ℝ) ^ (-σ) * Real.exp (6 * σ * (Real.log (Zmax : ℝ) + 6))) := by
    have hpt_rank : ∀ e ∈ Box.filter (fun e => ¬ f e ≤ v),
        (1 : ℝ) / ((f e : ℕ) : ℝ) ≤ (v : ℝ) ^ (-σ) * (((f e : ℕ) : ℝ) ^ (-(1 - σ))) := by
      intro e he
      have hgt : v < f e := Nat.lt_of_not_ge (Finset.mem_filter.mp he).2
      have hfe_pos : (0 : ℝ) < ((f e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < f e)
      have h1 : (1 : ℝ) ≤ (((f e : ℕ) : ℝ) / (v : ℝ)) ^ σ :=
        Real.one_le_rpow ((one_le_div hvpos).mpr (by exact_mod_cast hgt.le)) hσ0.le
      rw [Real.div_rpow hfe_pos.le hvpos.le, one_le_div (Real.rpow_pos_of_pos hvpos σ)] at h1
      rw [Real.rpow_neg hvpos.le, ← div_eq_inv_mul]
      rw [one_div, le_div_iff₀ (Real.rpow_pos_of_pos hvpos σ)]
      have h2 : ((f e : ℕ) : ℝ)⁻¹ * (v : ℝ) ^ σ ≤ ((f e : ℕ) : ℝ)⁻¹ * ((f e : ℕ) : ℝ) ^ σ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      refine h2.trans_eq ?_
      rw [← Real.rpow_neg_one, ← Real.rpow_add hfe_pos]
      congr 1; ring
    have hstep1 : (∑ e ∈ Box.filter (fun e => ¬ f e ≤ v), (1 : ℝ) / ((f e : ℕ) : ℝ)) ≤
        (v : ℝ) ^ (-σ) * ∑ e ∈ Box, (((f e : ℕ) : ℝ) ^ (-(1 - σ))) := by
      calc _ ≤ ∑ e ∈ Box.filter (fun e => ¬ f e ≤ v), (v : ℝ) ^ (-σ) * (((f e : ℕ) : ℝ) ^ (-(1 - σ))) :=
            Finset.sum_le_sum hpt_rank
        _ = (v : ℝ) ^ (-σ) * ∑ e ∈ Box.filter (fun e => ¬ f e ≤ v), (((f e : ℕ) : ℝ) ^ (-(1 - σ))) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (v : ℝ) ^ (-σ) * ∑ e ∈ Box, (((f e : ℕ) : ℝ) ^ (-(1 - σ))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg hvpos.le _)
    rw [sum_smooth_pow_eq_prod hS E (1 - σ)] at hstep1
    -- Bound each prime factor `(∑_{k=0}^E p^{-k(1-σ)}) ≤ (1 - p⁻¹)⁻¹ * exp(6 σ log p / p)`
    have hprod_bound : (∏ p ∈ S, ∑ k ∈ Finset.range (E + 1), ((p : ℝ) ^ (-(1 - σ))) ^ k) ≤
        eulerInv S * Real.exp (6 * σ * (Real.log (Zmax : ℝ) + 6)) := by
      have hper : ∀ p ∈ S,
          (∑ k ∈ Finset.range (E + 1), ((p : ℝ) ^ (-(1 - σ))) ^ k) ≤
            (1 - 1 / (p : ℝ))⁻¹ * Real.exp (6 * σ * (Real.log (p : ℝ) / (p : ℝ))) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
        have hppos : (0 : ℝ) < (p : ℝ) := by linarith
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        have hlogp_le : Real.log (p : ℝ) ≤ Real.log (Zmax : ℝ) :=
          Real.log_le_log hppos (by exact_mod_cast hS_le p hp)
        have ht_le : σ * Real.log (p : ℝ) ≤ 1 / 4 := by
          calc σ * Real.log (p : ℝ) ≤ (1 / (4 * Real.log (Zmax : ℝ))) * Real.log (Zmax : ℝ) :=
                mul_le_mul hσ_le hlogp_le hlogp_nn (by positivity)
            _ = 1 / 4 := by field_simp [hlogZmax.ne']
        have hpsig : (p : ℝ) ^ σ = Real.exp (σ * Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hppos, mul_comm]
        have hpsig_le : (p : ℝ) ^ σ ≤ 4 / 3 := by
          rw [hpsig]
          have h1 : Real.exp (σ * Real.log (p : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr ht_le
          have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
            have h3 := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num : |(1 / 4 : ℝ)| ≤ 1) (n := 4) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at h3
            rw [abs_le] at h3
            linarith
          linarith
        have hpsig_sub : (p : ℝ) ^ σ - 1 ≤ 2 * σ * Real.log (p : ℝ) := by
          rw [hpsig]
          have ht0 : 0 ≤ σ * Real.log (p : ℝ) := mul_nonneg hσ0.le hlogp_nn
          have h1 := Real.exp_bound (x := σ * Real.log (p : ℝ)) (by rw [abs_of_nonneg ht0]; linarith) (n := 2) (by norm_num)
          simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hσ0.le, abs_of_nonneg hlogp_nn] at h1
          rw [abs_le] at h1
          nlinarith
        have hr_eq : (p : ℝ) ^ (-(1 - σ)) = (p : ℝ) ^ σ / (p : ℝ) := by
          rw [show -(1 - σ) = σ + (-1) by ring, Real.rpow_add hppos, Real.rpow_neg_one, div_eq_mul_inv]
        have hr_lt : (p : ℝ) ^ (-(1 - σ)) < 1 := by
          rw [hr_eq, div_lt_one hppos]; linarith
        rw [geom_sum_eq (ne_of_lt hr_lt) (E + 1)]
        have hpos_r : 0 < 1 - (p : ℝ) ^ (-(1 - σ)) := by linarith
        have hgeom_le : (((p : ℝ) ^ (-(1 - σ))) ^ (E + 1) - 1) / ((p : ℝ) ^ (-(1 - σ)) - 1) ≤
            (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ := by
          have hrew : (((p : ℝ) ^ (-(1 - σ))) ^ (E + 1) - 1) / ((p : ℝ) ^ (-(1 - σ)) - 1) =
              (1 - ((p : ℝ) ^ (-(1 - σ))) ^ (E + 1)) / (1 - (p : ℝ) ^ (-(1 - σ))) := by
            rw [← neg_div_neg_eq]; ring
          rw [hrew, inv_eq_one_div]
          have hpow_nn : 0 ≤ ((p : ℝ) ^ (-(1 - σ))) ^ (E + 1) := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hpos_r.le
        refine hgeom_le.trans ?_
        have hpos_p : 0 < 1 - 1 / (p : ℝ) := by
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        have hratio : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ / (1 - 1 / (p : ℝ))⁻¹ =
            1 + ((p : ℝ) ^ σ - 1) / ((p : ℝ) - (p : ℝ) ^ σ) := by
          rw [hr_eq, div_eq_mul_inv, inv_inv]
          have hden : (p : ℝ) - (p : ℝ) ^ σ ≠ 0 := by linarith
          field_simp [hppos.ne', hden, show 1 - (p : ℝ) ^ σ / (p : ℝ) ≠ 0 by
            rw [← hr_eq]; exact hpos_r.ne']
          ring
        have hstep_exp : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ / (1 - 1 / (p : ℝ))⁻¹ ≤
            Real.exp (6 * σ * (Real.log (p : ℝ) / (p : ℝ))) := by
          rw [hratio]
          have hden_ge : (p : ℝ) / 3 ≤ (p : ℝ) - (p : ℝ) ^ σ := by linarith
          have hfrac : ((p : ℝ) ^ σ - 1) / ((p : ℝ) - (p : ℝ) ^ σ) ≤
              6 * σ * (Real.log (p : ℝ) / (p : ℝ)) := by
            have h1 : ((p : ℝ) ^ σ - 1) / ((p : ℝ) - (p : ℝ) ^ σ) ≤
                (2 * σ * Real.log (p : ℝ)) / ((p : ℝ) / 3) :=
              div_le_div₀ (by positivity) hpsig_sub (by positivity) hden_ge
            refine h1.trans_eq ?_
            field_simp [hppos.ne']; ring
          linarith [Real.add_one_le_exp (6 * σ * (Real.log (p : ℝ) / (p : ℝ)))]
        rwa [div_le_iff₀ (inv_pos.mpr hpos_p), mul_comm] at hstep_exp
      have hprod1 := TZPS.prod_le_prod_nonneg
        (fun p _ => Finset.sum_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) hper
      rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod1
      refine hprod1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) heu_pos.le)
      rw [← Finset.mul_sum]
      have hsub_m : S ⊆ (Finset.Icc 1 Zmax).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS p hp).one_le, hS_le p hp⟩, hS p hp⟩
      have hm1 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (Zmax : ℝ) + 6 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun p hp _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)).trans
          (sum_prime_log_div_le (by omega))
      exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hprod_bound (Real.rpow_nonneg hvpos.le (-σ))
    refine hstep1.trans (h2.trans_eq ?_)
    ring
  linarith

/-- Rankin-trick upper bound on `roughHarmonic S u`. -/
theorem roughHarmonic_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Z0 Zmax u v : ℕ} (hZ0 : 2 ≤ Z0) (hZmax : 4 ≤ Zmax) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hS_lo : ∀ p : ℕ, p.Prime → p ≤ Z0 → p ∈ S)
    (hS_hi : ∀ p ∈ S, p ≤ Zmax)
    {σ δ : ℝ} (hσ0 : 0 < σ) (hσ_le : σ ≤ 1 / (4 * Real.log (Zmax : ℝ)))
    (hδ1 : δ < 1)
    (hδ_ge : (S.card : ℝ) / (2 : ℝ) ^ v +
      (v : ℝ) ^ (-σ) * Real.exp (6 * σ * (Real.log (Zmax : ℝ) + 6)) ≤ δ) :
    roughHarmonic S u ≤
      Real.exp (Real.log (u : ℝ) / ((Z0 : ℝ) * Real.log (Z0 : ℝ))) *
        (Real.log ((u : ℝ) * (v : ℝ)) + 1) / ((1 - δ) * eulerInv S) := by
  have heu_pos : 0 < eulerInv S := eulerInv_pos hS
  have h1mδ : 0 < 1 - δ := by linarith
  -- Inject `(m, d) ∈ smoothSet S v ×ˢ roughSqf S u` into `Icc 1 (u * v)`
  let mul2 : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hinj : Set.InjOn mul2 (((smoothSet S v) ×ˢ (roughSqf S u)) : Set (ℕ × ℕ)) := by
    rintro ⟨m1, d1⟩ h1 ⟨m2, d2⟩ h2 heq
    dsimp only [mul2] at heq
    have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1.1)
    have hd1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1.2)
    have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2.1)
    have hd2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2.2)
    have hcop12 : Nat.Coprime m1 d2 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      have hp := Nat.minFac_prime hne
      have hpg := Nat.minFac_dvd (Nat.gcd m1 d2)
      exact hd2.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by have := (Finset.mem_Icc.mp hd2.1).1; omega⟩)
        (hm1.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_left _ _), by have := (Finset.mem_Icc.mp hm1.1).1; omega⟩))
    have hcop21 : Nat.Coprime m2 d1 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      have hp := Nat.minFac_prime hne
      have hpg := Nat.minFac_dvd (Nat.gcd m2 d1)
      exact hd1.2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by have := (Finset.mem_Icc.mp hd1.1).1; omega⟩)
        (hm2.2 _ (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_left _ _), by have := (Finset.mem_Icc.mp hm2.1).1; omega⟩))
    have hm_eq : m1 = m2 := Nat.dvd_antisymm
      (hcop12.dvd_of_dvd_mul_right ⟨d1, heq.symm⟩)
      (hcop21.dvd_of_dvd_mul_right ⟨d2, heq⟩)
    have hd_eq : d1 = d2 := mul_left_cancel₀ (by have := (Finset.mem_Icc.mp hm1.1).1; omega) (hm_eq ▸ heq)
    exact Prod.ext hm_eq hd_eq
  have hmaps : ((smoothSet S v) ×ˢ (roughSqf S u)).image mul2 ⊆ Finset.Icc 1 (u * v) := by
    intro n hn
    obtain ⟨⟨m, d⟩, hmd, rfl⟩ := Finset.mem_image.mp hn
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmd).1).1
    have hd := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmd).2).1
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm.1 hd.1, by rw [mul_comm u v]; exact Nat.mul_le_mul hm.2 hd.2⟩
  have hprod_sum : (∑ m ∈ smoothSet S v, (1 : ℝ) / (m : ℝ)) * (∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ)) ≤
      Real.log ((u : ℝ) * (v : ℝ)) + 1 := by
    have h1 : (∑ m ∈ smoothSet S v, (1 : ℝ) / (m : ℝ)) * (∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ)) =
        ∑ x ∈ (smoothSet S v) ×ˢ (roughSqf S u), (1 : ℝ) / ((mul2 x : ℕ) : ℝ) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [mul2]; push_cast; ring
    have hsum_img : (∑ n ∈ ((smoothSet S v) ×ˢ (roughSqf S u)).image mul2, (1 : ℝ) / (n : ℝ)) =
        ∑ x ∈ (smoothSet S v) ×ˢ (roughSqf S u), (1 : ℝ) / ((mul2 x : ℕ) : ℝ) :=
      Finset.sum_image (fun x hx y hy h => hinj (by simpa [Finset.coe_product] using hx) (by simpa [Finset.coe_product] using hy) h)
    rw [h1, ← hsum_img]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)).trans ?_
    have hhar := harmonic_le_log_add_one (Nat.mul_pos hu hv)
    simpa [Nat.cast_mul] using hhar
  have hsm_ge : (1 - δ) * eulerInv S ≤ ∑ m ∈ smoothSet S v, (1 : ℝ) / (m : ℝ) := by
    have hrank := sum_inv_smoothSet_ge_rankin hS hZmax hv hS_hi hσ0 hσ_le
    nlinarith
  have hd_le : (∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ)) ≤
      (Real.log ((u : ℝ) * (v : ℝ)) + 1) / ((1 - δ) * eulerInv S) := by
    rw [le_div_iff₀ (mul_pos h1mδ heu_pos)]
    have hnn : 0 ≤ ∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have htot_le : roughHarmonic S u ≤
      Real.exp (Real.log (u : ℝ) / ((Z0 : ℝ) * Real.log (Z0 : ℝ))) *
        ∑ d ∈ roughSqf S u, (1 : ℝ) / (d : ℝ) := by
    unfold roughHarmonic
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rcases Finset.mem_filter.mp hd with ⟨hI, _, hnotS⟩
    rcases Finset.mem_Icc.mp hI with ⟨hd1, hdu⟩
    have hrough : ∀ p ∈ d.primeFactors, Z0 < p := fun p hp => by
      by_contra hle; exact hnotS p hp (hS_lo p (Nat.prime_of_mem_primeFactors hp) (by omega))
    have hrat := self_div_totient_le_exp hd1 hdu hZ0 hrough
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hmul := mul_le_mul_of_nonneg_right hrat (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    have hre : (d : ℝ) / (d.totient : ℝ) * (1 / (d : ℝ)) = 1 / (d.totient : ℝ) := by
      field_simp [hd_pos.ne']
    linarith
  exact htot_le.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd_le (Real.exp_pos _).le)

/-! ### Exact 1D `φ`-Selberg Sieve (`selbergPhi`) and Diagonalization -/

/-- `H2 W Z = ∑_{c ∈ CoordSqf Z W} 1 / totient2 c`. -/
noncomputable def H2 (W Z : ℕ) : ℝ :=
  ∑ c ∈ TZPS.CoordSqf Z W, (1 : ℝ) / (TZPS.totient2 c : ℝ)

/-- For even `W` (`2 ∣ W`), every `c ∈ CoordSqf Z W` is odd so `totient2 c ≥ 1` and `sqfHarmonic W Z ≤ H2 W Z`. -/
lemma totient2_pos_of_coprime_two {c : ℕ} (hcop2 : Nat.Coprime c 2) : 0 < TZPS.totient2 c := by
  unfold TZPS.totient2
  refine Finset.prod_pos fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := fun h => by
    subst h
    exact Nat.prime_two.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) dvd_rfl)
  have hp2 := hpp.two_le
  omega

lemma H2_ge_sqfHarmonic_of_even {W Z : ℕ} (hW2 : 2 ∣ W) :
    TZPS.sqfHarmonic W Z ≤ H2 W Z := by
  unfold TZPS.sqfHarmonic H2
  refine Finset.sum_le_sum fun c hc => ?_
  have hc' := TZPS.mem_CoordSqf_iff.mp hc
  have h2pos := totient2_pos_of_coprime_two (hc'.2.2.2.coprime_dvd_right hW2)
  have ht2_le : TZPS.totient2 c ≤ c.totient := by
    rw [TZPS.totient_eq_prod_primeFactors hc'.2.2.1 (by omega)]
    unfold TZPS.totient2
    exact Finset.prod_le_prod' fun p _ => by omega
  exact one_div_le_one_div_of_le (by exact_mod_cast h2pos) (by exact_mod_cast ht2_le)

lemma H2_ge_one {W Z : ℕ} (hW2 : 2 ∣ W) (hZ : 1 ≤ Z) : (1 : ℝ) ≤ H2 W Z :=
  (TZPS.sqfHarmonic_ge_one hZ).trans (H2_ge_sqfHarmonic_of_even hW2)

lemma H2_le_exp_mul_sqfHarmonic {W Z Z0 : ℕ} (hZ : 1 ≤ Z) (hZ0 : 3 ≤ Z0)
    (hW_lo : ∀ p : ℕ, p.Prime → p ≤ Z0 → p ∣ W) :
    H2 W Z ≤ Real.exp (2 * Real.log (Z : ℝ) / ((Z0 : ℝ) * Real.log (Z0 : ℝ))) * TZPS.sqfHarmonic W Z := by
  unfold H2 TZPS.sqfHarmonic
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hc' := TZPS.mem_CoordSqf_iff.mp hc
  have hrough : ∀ p ∈ c.primeFactors, Z0 < p := fun p hp => by
    by_contra hle
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hc'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        (hW_lo p (Nat.prime_of_mem_primeFactors hp) (by omega)))
  have hrat := totient_div_totient2_le_exp hc'.1 hc'.2.1 hc'.2.2.1 hZ0 hrough
  have htot_pos : (0 : ℝ) < (c.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hc'.1
  have hmul := mul_le_mul_of_nonneg_right hrat (show (0 : ℝ) ≤ 1 / (c.totient : ℝ) by positivity)
  have hre : (c.totient : ℝ) / (TZPS.totient2 c : ℝ) * (1 / (c.totient : ℝ)) = 1 / (TZPS.totient2 c : ℝ) := by
    field_simp [htot_pos.ne']
  linarith

/-- Exact 1D `φ`-Selberg sieve weight supported on `CoordSqf Z W`. -/
noncomputable def selbergPhi (W Z a : ℕ) : ℝ :=
  if a ∈ TZPS.CoordSqf Z W then
    ((ArithmeticFunction.moebius a : ℝ) * (a.totient : ℝ) / H2 W Z) *
      ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (TZPS.totient2 c : ℝ)
  else 0

lemma selbergPhi_one {W Z : ℕ} (hW2 : 2 ∣ W) (hZ : 1 ≤ Z) : selbergPhi W Z 1 = 1 := by
  have h1 : (1 : ℕ) ∈ TZPS.CoordSqf Z W :=
    TZPS.mem_CoordSqf_iff.mpr ⟨le_rfl, hZ, squarefree_one, Nat.coprime_one_left W⟩
  unfold selbergPhi
  simp only [h1, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one,
    Nat.cast_one, mul_one]
  have hfilt : (TZPS.CoordSqf Z W).filter (fun c => 1 ∣ c) = TZPS.CoordSqf Z W := by
    ext c; simp
  rw [hfilt]
  change (1 / H2 W Z) * H2 W Z = 1
  have hpos : 0 < H2 W Z := lt_of_lt_of_le zero_lt_one (H2_ge_one hW2 hZ)
  field_simp [hpos.ne']

lemma selbergPhi_eq_zero_of_not_mem {W Z a : ℕ} (ha : a ∉ TZPS.CoordSqf Z W) : selbergPhi W Z a = 0 := by
  unfold selbergPhi; simp [ha]

/-- Exact Möbius inversion for `selbergPhi`: `∑_{r ∣ a} selbergPhi(a) / φ(a) = μ(r) / (H2 * totient2(r))`. -/
lemma sum_selbergPhi_div_totient {W Z r : ℕ} (hW2 : 2 ∣ W) (hr : r ∈ TZPS.CoordSqf Z W) :
    (∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a), selbergPhi W Z a / (a.totient : ℝ)) =
      (ArithmeticFunction.moebius r : ℝ) / (H2 W Z * (TZPS.totient2 r : ℝ)) := by
  have hstep1 : (∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a), selbergPhi W Z a / (a.totient : ℝ)) =
      (1 / H2 W Z) * ∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a),
        ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c),
          (ArithmeticFunction.moebius a : ℝ) / (TZPS.totient2 c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_mem := (Finset.mem_filter.mp ha).1
    have ha1 := (TZPS.mem_CoordSqf_iff.mp ha_mem).1
    have hphi_ne : (a.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr ha1).ne'
    unfold selbergPhi
    simp only [ha_mem, ↓reduceIte]
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp [hphi_ne]
  rw [hstep1]
  have hswap : (∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a),
        ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c),
          (ArithmeticFunction.moebius a : ℝ) / (TZPS.totient2 c : ℝ)) =
      ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => r ∣ c),
        ((1 : ℝ) / (TZPS.totient2 c : ℝ)) *
          ∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a ∧ a ∣ c), (ArithmeticFunction.moebius a : ℝ) := by
    have h1 : ∀ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a),
        (∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c),
          (ArithmeticFunction.moebius a : ℝ) / (TZPS.totient2 c : ℝ)) =
        ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => r ∣ c),
          if a ∣ c then (ArithmeticFunction.moebius a : ℝ) / (TZPS.totient2 c : ℝ) else 0 := by
      intro a ha
      have hra := (Finset.mem_filter.mp ha).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hc, hac⟩ => ⟨⟨hc, hra.trans hac⟩, hac⟩, fun ⟨⟨hc, _⟩, hac⟩ => ⟨hc, hac⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun a _ => by ring
    ext a; simp only [Finset.mem_filter]; tauto
  rw [hswap]
  have hinner : ∀ c ∈ (TZPS.CoordSqf Z W).filter (fun c => r ∣ c),
      (∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a ∧ a ∣ c), (ArithmeticFunction.moebius a : ℝ)) =
        if c = r then (ArithmeticFunction.moebius r : ℝ) else 0 := by
    intro c hc
    have hc_mem := (Finset.mem_filter.mp hc).1
    have hrc := (Finset.mem_filter.mp hc).2
    have hc' := TZPS.mem_CoordSqf_iff.mp hc_mem
    have hr' := TZPS.mem_CoordSqf_iff.mp hr
    have hbij : (TZPS.CoordSqf Z W).filter (fun a => r ∣ a ∧ a ∣ c) = (c / r).divisors.image (fun t => r * t) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hra, hac⟩
        obtain ⟨t, rfl⟩ := hra
        have ht_dvd : t ∣ c / r := by
          obtain ⟨q, hq⟩ := hac
          refine ⟨q, ?_⟩
          exact Nat.div_eq_of_eq_mul_right hr'.1 (by rw [hq]; ring)
        have hq0 : c / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hc'.1 hrc) hr'.1).ne'
        exact ⟨t, ⟨ht_dvd, hq0⟩, rfl⟩
      · rintro ⟨t, ⟨ht_dvd, _⟩, rfl⟩
        have hrt_dvd : r * t ∣ c := by
          have h1 := Nat.mul_dvd_mul_left r ht_dvd
          rwa [Nat.mul_div_cancel' hrc] at h1
        have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd (Nat.div_pos (Nat.le_of_dvd hc'.1 hrc) hr'.1)
        exact ⟨TZPS.mem_CoordSqf_iff.mpr ⟨Nat.mul_pos hr'.1 ht1,
          (Nat.le_of_dvd hc'.1 hrt_dvd).trans hc'.2.1,
          TZPS.squarefree_of_dvd hc'.2.2.1 hrt_dvd,
          hc'.2.2.2.coprime_dvd_left hrt_dvd⟩, dvd_mul_right r t, hrt_dvd⟩
    rw [hbij, Finset.sum_image (fun t1 _ t2 _ h => mul_left_cancel₀ (by have := hr'.1; omega) h)]
    have hcop_rt : ∀ t ∈ (c / r).divisors, Nat.Coprime r t := fun t ht =>
      (TZPS.coprime_div_of_squarefree hc'.2.2.1 hrc).coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
    have hmu_mul : ∀ t ∈ (c / r).divisors,
        (ArithmeticFunction.moebius (r * t) : ℝ) =
          (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius t : ℝ) := fun t ht => by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_rt t ht)
    rw [Finset.sum_congr rfl hmu_mul, ← Finset.mul_sum,
      TZPS.sum_divisors_moebius_real (Nat.div_pos (Nat.le_of_dvd hc'.1 hrc) hr'.1)]
    by_cases hcr : c = r
    · subst hcr; simp [Nat.div_self hr'.1]
    · have hne1 : c / r ≠ 1 := fun h1 => hcr (by rw [← Nat.mul_div_cancel' hrc, h1, mul_one])
      simp [hcr, hne1]
  rw [Finset.sum_congr rfl (fun c hc => by rw [hinner c hc])]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]; ring
  · intro c _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩) hnot

/-- Exact 1D `φ`-Selberg diagonalization identity:
`∑_{a1, a2 ∈ CoordSqf Z W} selbergPhi a1 * selbergPhi a2 / φ(lcm(a1, a2)) = 1 / H2 W Z`. -/
theorem selbergPhi_quad_eq {W Z : ℕ} (hW2 : 2 ∣ W) (hZ : 1 ≤ Z) :
    (∑ a1 ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W,
        selbergPhi W Z a1 * selbergPhi W Z a2 / ((Nat.lcm a1 a2).totient : ℝ)) =
      1 / H2 W Z := by
  have hterm : ∀ a1 ∈ TZPS.CoordSqf Z W, ∀ a2 ∈ TZPS.CoordSqf Z W,
      selbergPhi W Z a1 * selbergPhi W Z a2 / ((Nat.lcm a1 a2).totient : ℝ) =
        ∑ r ∈ TZPS.CoordSqf Z W,
          if r ∣ a1 ∧ r ∣ a2 then
            (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
              (selbergPhi W Z a2 / (a2.totient : ℝ))
          else 0 := by
    intro a1 ha1 a2 ha2
    have h1 := TZPS.mem_CoordSqf_iff.mp ha1
    have h2 := TZPS.mem_CoordSqf_iff.mp ha2
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
    have hfeq : (TZPS.CoordSqf Z W).filter (fun r => r ∣ a1 ∧ r ∣ a2) = (Nat.gcd a1 a2).divisors := by
      ext r; simp only [Finset.mem_filter, TZPS.mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hgpos : 0 < Nat.gcd a1 a2 := Nat.gcd_pos_of_pos_left a2 h1.1
      constructor
      · rintro ⟨_, hr1, hr2⟩; exact ⟨⟨hr1, hr2⟩, hgpos.ne'⟩
      · rintro ⟨⟨hr1, hr2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hr1 h1.1, (Nat.le_of_dvd h1.1 hr1).trans h1.2.1,
          TZPS.squarefree_of_dvd h1.2.2.1 hr1, h1.2.2.2.coprime_dvd_left hr1⟩, hr1, hr2⟩
    rw [hfeq]
    have hsum_t2 : (∑ r ∈ (Nat.gcd a1 a2).divisors, (TZPS.totient2 r : ℝ)) =
        ((Nat.gcd a1 a2).totient : ℝ) := by
      have hsqg : Squarefree (Nat.gcd a1 a2) := TZPS.squarefree_of_dvd h1.2.2.1 (Nat.gcd_dvd_left a1 a2)
      have hge3 : ∀ p ∈ (Nat.gcd a1 a2).primeFactors, 3 ≤ p := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpa1 : p ∣ a1 := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left a1 a2)
        have hne2 : p ≠ 2 := fun h => by
          subst h; exact Nat.prime_two.not_dvd_one (h1.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpa1 hW2)
        have := hpp.two_le; omega
      exact_mod_cast TZPS.sum_divisors_totient2 hsqg hge3
    rw [hsum_t2]
    -- For squarefree `a1, a2`, `φ(lcm(a1, a2)) * φ(gcd(a1, a2)) = φ(a1) * φ(a2)`.
    have hphi_lcm : ((Nat.lcm a1 a2).totient : ℝ) * ((Nat.gcd a1 a2).totient : ℝ) =
        (a1.totient : ℝ) * (a2.totient : ℝ) := by
      have hcop : Nat.Coprime (a1 / Nat.gcd a1 a2) a2 := by
        have hsq1 := h1.2.2.1
        have hdvd := Nat.gcd_dvd_left a1 a2
        have hg_cop : Nat.Coprime (a1 / Nat.gcd a1 a2) (Nat.gcd a1 a2) :=
          (TZPS.coprime_div_of_squarefree hsq1 hdvd).symm
        have hcop_div : Nat.Coprime (a1 / Nat.gcd a1 a2) (a2 / Nat.gcd a1 a2) :=
          Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a2 h1.1)
        have hmul := hcop_div.mul_right hg_cop
        rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right a1 a2)] at hmul
      have hlcm_eq : Nat.lcm a1 a2 = (a1 / Nat.gcd a1 a2) * a2 := by
        have h := Nat.gcd_mul_lcm a1 a2
        have h2' : Nat.gcd a1 a2 * ((a1 / Nat.gcd a1 a2) * a2) = a1 * a2 := by
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left a1 a2)]
        exact mul_left_cancel₀ (Nat.gcd_pos_of_pos_left a2 h1.1).ne' (h.trans h2'.symm)
      have hnat : (Nat.lcm a1 a2).totient * (Nat.gcd a1 a2).totient = a1.totient * a2.totient := by
        rw [hlcm_eq, Nat.totient_mul hcop, mul_right_comm,
          ← Nat.totient_mul (TZPS.coprime_div_of_squarefree h1.2.2.1 (Nat.gcd_dvd_left a1 a2)).symm,
          Nat.div_mul_cancel (Nat.gcd_dvd_left a1 a2)]
      exact_mod_cast hnat
    have hlcm_ne : ((Nat.lcm a1 a2).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega)))).ne'
    have h1_ne : (a1.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h1.1).ne'
    have h2_ne : (a2.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr h2.1).ne'
    field_simp [hlcm_ne, h1_ne, h2_ne]
    linear_combination selbergPhi W Z a1 * selbergPhi W Z a2 * hphi_lcm.symm
  calc
    (∑ a1 ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W,
        selbergPhi W Z a1 * selbergPhi W Z a2 / ((Nat.lcm a1 a2).totient : ℝ))
      = ∑ a1 ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W, ∑ r ∈ TZPS.CoordSqf Z W,
          if r ∣ a1 ∧ r ∣ a2 then
            (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
              (selbergPhi W Z a2 / (a2.totient : ℝ))
          else 0 := Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 => hterm a1 ha1 a2 ha2
    _ = ∑ r ∈ TZPS.CoordSqf Z W, (TZPS.totient2 r : ℝ) *
          (∑ a ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a), selbergPhi W Z a / (a.totient : ℝ)) ^ 2 := by
        have hswap1 : (∑ a1 ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W, ∑ r ∈ TZPS.CoordSqf Z W,
              if r ∣ a1 ∧ r ∣ a2 then
                (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
                  (selbergPhi W Z a2 / (a2.totient : ℝ))
              else 0) =
            ∑ a1 ∈ TZPS.CoordSqf Z W, ∑ r ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W,
              if r ∣ a1 ∧ r ∣ a2 then
                (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
                  (selbergPhi W Z a2 / (a2.totient : ℝ))
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.mul_sum]
        have hstep : (∑ a1 ∈ TZPS.CoordSqf Z W, ∑ a2 ∈ TZPS.CoordSqf Z W,
              if r ∣ a1 ∧ r ∣ a2 then
                (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
                  (selbergPhi W Z a2 / (a2.totient : ℝ))
              else 0) =
            ∑ a1 ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a),
              (TZPS.totient2 r : ℝ) * (selbergPhi W Z a1 / (a1.totient : ℝ)) *
                ∑ a2 ∈ (TZPS.CoordSqf Z W).filter (fun a => r ∣ a), selbergPhi W Z a2 / (a2.totient : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          by_cases hr1 : r ∣ a1
          · simp only [hr1, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.mul_sum]
          · simp [hr1]
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => by ring
    _ = ∑ r ∈ TZPS.CoordSqf Z W, (1 / (H2 W Z) ^ 2) * (1 / (TZPS.totient2 r : ℝ)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [sum_selbergPhi_div_totient hW2 hr]
        have hr' := TZPS.mem_CoordSqf_iff.mp hr
        have hmu2 := TZPS.moebius_sq_of_squarefree hr'.2.2.1
        have ht2_ne : (TZPS.totient2 r : ℝ) ≠ 0 := by
          exact_mod_cast (totient2_pos_of_coprime_two (hr'.2.2.2.coprime_dvd_right hW2)).ne'
        have hH_ne : H2 W Z ≠ 0 := (lt_of_lt_of_le zero_lt_one (H2_ge_one hW2 hZ)).ne'
        rw [div_pow, mul_pow, hmu2]
        field_simp [ht2_ne, hH_ne]
    _ = 1 / H2 W Z := by
        rw [← Finset.mul_sum]
        change (1 / H2 W Z ^ 2) * H2 W Z = 1 / H2 W Z
        have hH_ne : H2 W Z ≠ 0 := (lt_of_lt_of_le zero_lt_one (H2_ge_one hW2 hZ)).ne'
        field_simp [hH_ne]

/-- Exact evaluation of `selbergPhi W Z p` at a prime `p ∈ CoordSqf Z W`. -/
lemma selbergPhi_prime_eq {W Z p : ℕ} (hW2 : 2 ∣ W) (hp_mem : p ∈ TZPS.CoordSqf Z W) (hp : p.Prime) :
    selbergPhi W Z p =
      -((p.totient : ℝ) / (TZPS.totient2 p : ℝ)) * (H2 (p * W) (Z / p) / H2 W Z) := by
  unfold selbergPhi
  simp only [hp_mem, ↓reduceIte, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
  have hp' := TZPS.mem_CoordSqf_iff.mp hp_mem
  have hsum : (∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => p ∣ c), (1 : ℝ) / (TZPS.totient2 c : ℝ)) =
      (1 / (TZPS.totient2 p : ℝ)) * H2 (p * W) (Z / p) := by
    unfold H2
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c _ => c / p) ?_ ?_ ?_ ?_
    · intro c hc
      have hc_mem := (Finset.mem_filter.mp hc).1
      have hpc := (Finset.mem_filter.mp hc).2
      have hc' := TZPS.mem_CoordSqf_iff.mp hc_mem
      have hcop_p := TZPS.coprime_div_of_squarefree hc'.2.2.1 hpc
      refine TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hc'.1 hpc) hp.pos,
        Nat.div_le_div_right hc'.2.1,
        TZPS.squarefree_of_dvd hc'.2.2.1 ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpc]⟩,
        hcop_p.symm.mul_right (hc'.2.2.2.coprime_dvd_left ⟨p, by rw [mul_comm, Nat.mul_div_cancel' hpc]⟩)⟩
    · intro c1 hc1 c2 hc2 heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hc1).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hc2).2, heq]
    · intro b hb
      have hb' := TZPS.mem_CoordSqf_iff.mp hb
      have hcop_bp : Nat.Coprime b p := hb'.2.2.2.coprime_dvd_right (dvd_mul_right p W)
      have hcop_bW : Nat.Coprime b W := hb'.2.2.2.coprime_dvd_right (dvd_mul_left W p)
      have hpb_le : p * b ≤ Z := (Nat.mul_le_mul_left p hb'.2.1).trans (Nat.mul_div_le Z p)
      refine ⟨p * b, Finset.mem_filter.mpr ⟨TZPS.mem_CoordSqf_iff.mpr
        ⟨Nat.mul_pos hp.pos hb'.1, hpb_le,
          (Nat.squarefree_mul hcop_bp.symm).mpr ⟨hp.squarefree, hb'.2.2.1⟩,
          hp'.2.2.2.mul_left hcop_bW⟩, dvd_mul_right p b⟩, Nat.mul_div_cancel_left b hp.pos⟩
    · intro c hc
      have hc_mem := (Finset.mem_filter.mp hc).1
      have hpc := (Finset.mem_filter.mp hc).2
      have hc' := TZPS.mem_CoordSqf_iff.mp hc_mem
      have hcop := TZPS.coprime_div_of_squarefree hc'.2.2.1 hpc
      have ht2_mul : TZPS.totient2 c = TZPS.totient2 p * TZPS.totient2 (c / p) := by
        have hdisj : Disjoint p.primeFactors (c / p).primeFactors := by
          rw [Finset.disjoint_left]; intro q hq1 hq2
          exact (Nat.prime_of_mem_primeFactors hq1).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) (Nat.dvd_of_mem_primeFactors hq2))
        unfold TZPS.totient2
        conv_lhs => rw [← Nat.mul_div_cancel' hpc]
        rw [Nat.primeFactors_mul hp.ne_zero (Nat.div_pos (Nat.le_of_dvd hc'.1 hpc) hp.pos).ne',
          Finset.prod_union hdisj]
      rw [ht2_mul, Nat.cast_mul]; ring
  rw [hsum]; ring

/-- Uniform bound `|selbergPhi W Z a| ≤ (log Z + 2) ^ 2` for `2 ∣ W`, `∀ p ≤ 3, p.Prime → p ∣ W`. -/
lemma abs_selbergPhi_le {W Z : ℕ} (hW2 : 2 ∣ W) (hZ : 2 ≤ Z) (hW3 : 3 ∣ W) (a : ℕ) :
    |selbergPhi W Z a| ≤ 9 * (Real.log (Z : ℝ) + 1) ^ 2 := by
  unfold selbergPhi
  split_ifs with ha
  · have ha' := TZPS.mem_CoordSqf_iff.mp ha
    have hH1 : (1 : ℝ) ≤ H2 W Z := H2_ge_one hW2 (by omega)
    have hHpos : 0 < H2 W Z := lt_of_lt_of_le zero_lt_one hH1
    have hmu1 : |(ArithmeticFunction.moebius a : ℝ)| = 1 := by
      have hsq := TZPS.moebius_sq_of_squarefree ha'.2.2.1
      nlinarith [sq_abs (ArithmeticFunction.moebius a : ℝ), abs_nonneg (ArithmeticFunction.moebius a : ℝ)]
    have hsum_nn : 0 ≤ ∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (TZPS.totient2 c : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_mul, abs_div, abs_mul, hmu1, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg hHpos.le, abs_of_nonneg hsum_nn]
    have hsum_le : (∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (TZPS.totient2 c : ℝ)) ≤
        (1 / (TZPS.totient2 a : ℝ)) * H2 W Z := by
      have hterm : ∀ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c),
          (1 : ℝ) / (TZPS.totient2 c : ℝ) =
            (1 / (TZPS.totient2 a : ℝ)) * ((1 : ℝ) / (TZPS.totient2 (c / a) : ℝ)) := by
        intro c hc
        have hc' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hc).1
        have hac := (Finset.mem_filter.mp hc).2
        have hcop := TZPS.coprime_div_of_squarefree hc'.2.2.1 hac
        have hdisj : Disjoint a.primeFactors (c / a).primeFactors := by
          rw [Finset.disjoint_left]; intro q hq1 hq2
          exact (Nat.prime_of_mem_primeFactors hq1).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) (Nat.dvd_of_mem_primeFactors hq2))
        have ht2_mul : TZPS.totient2 c = TZPS.totient2 a * TZPS.totient2 (c / a) := by
          unfold TZPS.totient2
          conv_lhs => rw [← Nat.mul_div_cancel' hac]
          rw [Nat.primeFactors_mul (by omega) (Nat.div_pos (Nat.le_of_dvd hc'.1 hac) ha'.1).ne',
            Finset.prod_union hdisj]
        rw [ht2_mul, Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun c : ℕ => c / a) (((TZPS.CoordSqf Z W).filter (fun c => a ∣ c)) : Set ℕ) := by
        intro c1 hc1 c2 hc2 heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hc1)).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hc2)).2, heq]
      have hsub : ((TZPS.CoordSqf Z W).filter (fun c => a ∣ c)).image (fun c => c / a) ⊆ TZPS.CoordSqf Z W := by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        have hc' := TZPS.mem_CoordSqf_iff.mp (Finset.mem_filter.mp hc).1
        have hac := (Finset.mem_filter.mp hc).2
        have hdvd : c / a ∣ c := ⟨a, by rw [mul_comm, Nat.mul_div_cancel' hac]⟩
        exact TZPS.mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hc'.1 hac) ha'.1,
          (Nat.div_le_self _ _).trans hc'.2.1, TZPS.squarefree_of_dvd hc'.2.2.1 hdvd,
          hc'.2.2.2.coprime_dvd_left hdvd⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun b : ℕ => (1 : ℝ) / (TZPS.totient2 b : ℝ)) (fun _ _ _ => by positivity)
      rwa [Finset.sum_image hinj] at hle
    have hstep : (a.totient : ℝ) / H2 W Z *
        (∑ c ∈ (TZPS.CoordSqf Z W).filter (fun c => a ∣ c), (1 : ℝ) / (TZPS.totient2 c : ℝ)) ≤
        (a.totient : ℝ) / (TZPS.totient2 a : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (Nat.cast_nonneg a.totient) hHpos.le)
      refine h1.trans_eq ?_
      field_simp [hHpos.ne']
    -- Bound `φ(a) / totient2(a) ≤ ∏_{p | a} (1 + 1/(p-2)) ≤ ∏_{p | a} (p / (p-2)) ≤ (∑_{d ≤ a} 1/d)^2 ≤ 4 (log Z + 1)^2`
    -- Even simpler: every `p | a` has `p ≥ 5` (since `2 ∣ W` and `3 ∣ W`), so `(p-1)/(p-2) ≤ 4/3 < 2 ≤ √p`?
    -- Better: `(p-1)/(p-2) = 1 + 1/(p-2) ≤ 1 + 2/p ≤ (1 - 1/p)⁻¹ ^ 2`, so `φ(a)/totient2(a) ≤ (a / φ(a))^2`!
    -- Wait: `(1 - 1/p)⁻¹ = 1 + 1/(p-1)`, and for `p ≥ 5`: `1/(p-2) ≤ 2/(p-1)`, so `(p-1)/(p-2) ≤ (p/(p-1))^2`!
    -- And `a / φ(a) ≤ ∑_{d ≤ a} 1/d ≤ log a + 1 ≤ log Z + 1`!
    have ha_rat : (a.totient : ℝ) / (TZPS.totient2 a : ℝ) ≤ ((a : ℝ) / (a.totient : ℝ)) ^ 2 := by
      rw [← eulerInv_primeFactors_eq ha'.1, TZPS.totient_eq_prod_primeFactors ha'.2.2.1 (by omega),
        TZPS.totient2]
      unfold eulerInv
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_pow]
      refine TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp5 : 5 ≤ p := by
        have hp2 := hpp.two_le
        have hne2 : p ≠ 2 := fun h => by
          subst h; exact Nat.prime_two.not_dvd_one
            (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hW2)
        have hne3 : p ≠ 3 := fun h => by
          subst h; exact Nat.prime_three.not_dvd_one
            (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hW3)
        by_contra hlt
        have hp4 : p = 4 := by omega
        subst hp4; exact absurd hpp (by decide)
      have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
      have hsub2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
      rw [hsub1, hsub2]
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hrew : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      have hpm1 : 0 < (p : ℝ) - 1 := by linarith
      rw [hrew, div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have ha_div_phi : (a : ℝ) / (a.totient : ℝ) ≤ 3 * (Real.log (Z : ℝ) + 1) := by
      -- For `a ≤ Z`, `a / φ(a) = ∏_{p | a} (1 - 1/p)⁻¹`: compare with `∏_{p | a} (1 + 1/p) * ∏_{p | a} (1/(1-1/p^2))`
      -- Even easier: `∏_{p | a} (1 + 1/p) = ∑_{d | a} 1/d ≤ ∑_{n ≤ Z} 1/n ≤ log Z + 1`, and `∏_{p ≥ 5} (1 - 1/p^2)⁻¹ ≤ 2`!
      rw [← eulerInv_primeFactors_eq ha'.1]
      unfold eulerInv
      have hprod1 : (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ))⁻¹) =
          (∏ p ∈ a.primeFactors, (1 + 1 / (p : ℝ))) *
            (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith,
          show (p : ℝ) + 1 ≠ 0 by linarith, show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]
        ring
      rw [hprod1]
      have h1 : (∏ p ∈ a.primeFactors, (1 + 1 / (p : ℝ))) ≤ Real.log (Z : ℝ) + 1 := by
        rw [Finset.prod_one_add]
        have hsum_eq : (∑ s ∈ a.primeFactors.powerset, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) =
            ∑ s ∈ a.primeFactors.powerset, (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun s _ => by rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
        rw [hsum_eq]
        have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (a.primeFactors.powerset : Set (Finset ℕ)) := by
          intro s1 hs1 s2 hs2 heq
          dsimp only at heq
          have h1p : ∀ p ∈ s1, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hs1) hp)
          have h2p : ∀ p ∈ s2, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hs2) hp)
          ext q; constructor <;> intro hq
          · have hqd : q ∣ ∏ p ∈ s2, p := heq ▸ Finset.dvd_prod_of_mem id hq
            obtain ⟨r, hr, hqr⟩ := (TZPS.prime_dvd_finset_prod_iff (h1p q hq) _ _).mp hqd
            rwa [(Nat.prime_dvd_prime_iff_eq (h1p q hq) (h2p r hr)).mp hqr]
          · have hqd : q ∣ ∏ p ∈ s1, p := heq.symm ▸ Finset.dvd_prod_of_mem id hq
            obtain ⟨r, hr, hqr⟩ := (TZPS.prime_dvd_finset_prod_iff (h2p q hq) _ _).mp hqd
            rwa [(Nat.prime_dvd_prime_iff_eq (h2p q hq) (h1p r hr)).mp hqr]
        have hsub : (a.primeFactors.powerset).image (fun s => ∏ p ∈ s, p) ⊆ Finset.Icc 1 Z := by
          intro d hd
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
          have hs_sub := Finset.mem_powerset.mp hs
          have hpos : 1 ≤ ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
          have hdvd : (∏ p ∈ s, p) ∣ a :=
            (Finset.prod_dvd_prod_of_subset s a.primeFactors id hs_sub).trans (Nat.prod_primeFactors_dvd a)
          exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd ha'.1 hdvd).trans ha'.2.1⟩
        have hsum_img : (∑ n ∈ (a.primeFactors.powerset).image (fun s => ∏ p ∈ s, p), (1 : ℝ) / (n : ℝ)) =
            ∑ s ∈ a.primeFactors.powerset, (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) := Finset.sum_image hinj
        rw [← hsum_img]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (harmonic_le_log_add_one (by omega))
      have h2 : (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≤ 3 := by
        have hexp : (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) ≤
            Real.exp (∑ p ∈ a.primeFactors, (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
          rw [Real.exp_sum]
          refine TZPS.prod_le_prod_nonneg (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact inv_nonneg.mpr (by have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith); linarith))
            fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hrew : (1 - 1 / (p : ℝ) ^ 2)⁻¹ = 1 + 1 / ((p : ℝ) ^ 2 - 1) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]; ring
          rw [hrew]
          have hle : 1 / ((p : ℝ) ^ 2 - 1) ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
            rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
          linarith [Real.add_one_le_exp (2 / ((p : ℝ) - 1) ^ 2)]
        have hsum_le2 : (∑ p ∈ a.primeFactors, (2 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 := by
          have hsub : a.primeFactors ⊆ (Finset.Ioc 4 Z).filter Nat.Prime := fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hne2 : p ≠ 2 := fun h => by
              subst h; exact Nat.prime_two.not_dvd_one
                (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hW2)
            have hne3 : p ≠ 3 := fun h => by
              subst h; exact Nat.prime_three.not_dvd_one
                (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hW3)
            have hp5 : 5 ≤ p := by
              have hp2 := hpp.two_le; by_contra hlt
              have hp4 : p = 4 := by omega
              subst hp4; exact absurd hpp (by decide)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,
              (Nat.le_of_dvd ha'.1 (Nat.dvd_of_mem_primeFactors hp)).trans ha'.2.1⟩, hpp⟩
          have hrew : (∑ p ∈ a.primeFactors, (2 : ℝ) / ((p : ℝ) - 1) ^ 2) =
              2 * ∑ p ∈ a.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew]
          have htail := TZPS.sum_inv_prime_sub_one_sq_le 4 Z le_rfl
          have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) (fun _ _ _ => by positivity)
          have htail' : (∑ p ∈ (Finset.Ioc 4 Z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 / 2 := by
            have h4 : (2 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 2 := by norm_num
            linarith
          linarith
        have hexp2 : Real.exp (1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
        exact hexp.trans ((Real.exp_le_exp.mpr hsum_le2).trans hexp2)
      have h1nn : 0 ≤ ∏ p ∈ a.primeFactors, (1 + 1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ => by positivity
      nlinarith
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Z by omega))
    have hsq := pow_le_pow_left₀ (by positivity) ha_div_phi 2
    nlinarith [hstep, ha_rat, hsq]
  · simp; positivity

end Merikoski4
