import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughSums

/-!
# Wu (2004) §3 Auxiliary: Proposition 1, `H`/`h` Limit API, and `FactorSpec.insertAlpha`

Proves:
1. `sigmaWeight_le_factorial`: multiplicity bound `σ(d) ≤ k!` for `σ ∈ 𝒰_k(N)`.
2. `prop1_upper` and `prop1_lower`: Wu (2004) Proposition 1 via BJS linear sieve and
   weighted Bombieri-Vinogradov.
3. Full `H_kN` / `h_kN` / `H_k` / `h_k` / `H_lim` / `h_lim` monotonicity, boundedness,
   nonnegativity, and limit API (including Lemma 3.2 `Phi_le_of_H_kN` and `Phi_ge_of_h_kN`).
4. `FactorSpec.insertAlpha`: inserting a new interval cutoff `α` into `spec : FactorSpec k N`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-! ### 1. Multiplicity Bound, `ThetaTerm`, and Monotonicity of `Phi` -/

lemma sigmaWeight_primeFactors_card_le {N : ℕ} (hN : 2 ≤ N) (Vs : List ℝ)
    (hV : ∀ V ∈ Vs, 0 < V) {d : ℕ} (hd : sigmaWeight N Vs d ≠ 0) :
    d.primeFactors.card ≤ Vs.length := by
  induction Vs generalizing d with
  | nil =>
    simp only [sigmaWeight] at hd
    have hd1 : d = 1 := by by_contra hne; simp [hne] at hd
    subst hd1; simp
  | cons V rest ih =>
    simp only [sigmaWeight] at hd
    obtain ⟨p, hpBand, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hpdvd : p ∣ d := by by_contra hnd; simp [hnd] at hpne
    simp only [hpdvd, ↓reduceIte] at hpne
    have hpPrime : p.Prime := (Finset.mem_filter.mp hpBand).2.1
    have hrest : ∀ W ∈ rest, 0 < W := fun W hW => hV W (List.mem_cons_of_mem V hW)
    obtain ⟨hq1, _, _, _, _, _⟩ := sigmaWeight_support hN rest hrest hpne
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpdvd
    have hpf : d.primeFactors = insert p (d / p).primeFactors := by
      conv_lhs => rw [← hd_eq]
      rw [Nat.primeFactors_mul hpPrime.ne_zero (by omega : d / p ≠ 0),
        hpPrime.primeFactors, Finset.singleton_union]
    rw [hpf, List.length_cons]
    exact (Finset.card_insert_le p _).trans (Nat.add_le_add_right (ih hrest hpne) 1)

/-- Multiplicity upper bound: `sigmaWeight N Vs d ≤ (Vs.length)!` for every `d`. -/
theorem sigmaWeight_le_factorial {N : ℕ} (hN : 2 ≤ N) (Vs : List ℝ)
    (hV : ∀ V ∈ Vs, 0 < V) (d : ℕ) :
    sigmaWeight N Vs d ≤ (Vs.length.factorial : ℝ) := by
  induction Vs generalizing d with
  | nil =>
    simp only [sigmaWeight, List.length_nil, Nat.factorial_zero, Nat.cast_one]
    split_ifs <;> norm_num
  | cons V rest ih =>
    by_cases hd0 : sigmaWeight N (V :: rest) d = 0
    · rw [hd0]; positivity
    · have hrest : ∀ W ∈ rest, 0 < W := fun W hW => hV W (List.mem_cons_of_mem V hW)
      obtain ⟨hd1, _, _, _, _, _⟩ := sigmaWeight_support hN (V :: rest) hV hd0
      have hcard_le : d.primeFactors.card ≤ rest.length + 1 := by
        simpa [List.length_cons] using sigmaWeight_primeFactors_card_le hN (V :: rest) hV hd0
      simp only [sigmaWeight, List.length_cons, Nat.factorial_succ, Nat.cast_mul]
      rw [← Finset.sum_filter]
      have hsub : (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d) ⊆ d.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpBand, hpd⟩
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpBand).2.1, hpd, by omega⟩
      calc ∑ p ∈ (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d), sigmaWeight N rest (d / p)
          ≤ ∑ _p ∈ (primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d), (rest.length.factorial : ℝ) :=
            Finset.sum_le_sum fun p _ => ih hrest (d / p)
        _ = ((((primeBand N (V / Δgrid N) V).filter (fun p => p ∣ d)).card : ℕ) : ℝ) *
              (rest.length.factorial : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ (d.primeFactors.card : ℝ) * (rest.length.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ ((rest.length + 1 : ℕ) : ℝ) * (rest.length.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)

/-- Per-divisor main-term factor in `Theta N Vs`. -/
noncomputable def ThetaTerm (N d : ℕ) : ℝ :=
  4 * ChenCore.li2 (N : ℝ) * ChenCore.singularFactor N d /
    ((d.totient : ℝ) * Real.log (dBar N d))

lemma Theta_eq_sum_ThetaTerm (N : ℕ) (Vs : List ℝ) :
    Theta N Vs = ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d * ThetaTerm N d := by
  unfold Theta ThetaTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma ThetaTerm_nonneg {k N d : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    (hd : sigmaWeight N spec.Vs d ≠ 0) : 0 ≤ ThetaTerm N d := by
  have hW : Wlevel k N ≤ dBar N d := dBar_ge_W hN spec hd
  have hW1 : 1 < Wlevel k N := by
    unfold Wlevel
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (pow_pos δ₀_pos _)
  have hlog : 0 < Real.log (dBar N d) := Real.log_pos (lt_of_lt_of_le hW1 hW)
  have hli : 0 ≤ ChenCore.li2 (N : ℝ) := PrimeBV.li2_nonneg _
  have hsf : 0 ≤ ChenCore.singularFactor N d := (ChenCore.singularFactor_pos N d).le
  unfold ThetaTerm
  positivity

lemma Theta_nonneg {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) :
    0 ≤ Theta N spec.Vs := by
  rw [Theta_eq_sum_ThetaTerm]
  refine Finset.sum_nonneg fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · exact mul_nonneg (sigmaWeight_nonneg N spec.Vs d) (ThetaTerm_nonneg hN spec hw)

lemma Phi_nonneg (N : ℕ) (Vs : List ℝ) (s : ℝ) : 0 ≤ Phi N Vs s := by
  unfold Phi
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (sigmaWeight_nonneg N Vs d) (siftCount_nonneg N d _)

lemma Phi_monotone_s {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂) :
    Phi N spec.Vs s₁ ≤ Phi N spec.Vs s₂ := by
  unfold Phi
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
    have hdBar1 : 1 ≤ dBar N d := (Wlevel_ge_one k (by omega)).trans (dBar_ge_W hN spec hw)
    have hexp : 1 / s₂ ≤ 1 / s₁ := one_div_le_one_div_of_le hs₁ h12
    exact siftCount_antitone_z N d (Real.rpow_le_rpow_of_exponent_le hdBar1 hexp)

lemma FactorSpec.Vbar_ge_W {k N : ℕ} (hN : 1 ≤ N) (spec : FactorSpec k N) :
    Wlevel k N ≤ Qlevel N / spec.Vs.prod := by
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN).trans_le (spec.ge_W V hV)
  have hprod_pos : 0 < spec.Vs.prod := List.prod_pos hVpos
  rw [le_div_iff₀ hprod_pos]
  by_cases hne : spec.Vs = []
  · simp only [hne, List.prod_nil, mul_one]
    unfold Wlevel Qlevel
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ?_
    have hδ : δ₀ ^ (1 + k) ≤ δ₀ := by
      rw [pow_add, pow_one]
      exact mul_le_of_le_one_right δ₀_pos.le (pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num))
    unfold δ₀ at *; linarith
  · rw [mul_comm]
    exact spec.prod_mul_W_le_Q hN hne

lemma FactorSpec.dBar_bounds {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) {d : ℕ}
    (hd : sigmaWeight N spec.Vs d ≠ 0) :
    Qlevel N / spec.Vs.prod ≤ dBar N d ∧
      dBar N d ≤ (Qlevel N / spec.Vs.prod) * (Δgrid N) ^ k := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, hdlo, hdhi, _⟩ := sigmaWeight_support hN spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hprod_pos : 0 < spec.Vs.prod := List.prod_pos hVpos
  have hQ_pos : 0 < Qlevel N := Qlevel_pos hN1
  have hΔ1 : 1 ≤ Δgrid N := (Δgrid_gt_one hN).le
  have hΔpow : (Δgrid N) ^ spec.Vs.length ≤ (Δgrid N) ^ k := pow_le_pow_right₀ hΔ1 spec.len_le
  have hΔk_pos : 0 < (Δgrid N) ^ k := pow_pos (Δgrid_pos hN) k
  constructor
  · unfold dBar
    exact div_le_div_of_nonneg_left hQ_pos.le hd_pos hdhi
  · unfold dBar
    have hlo' : spec.Vs.prod / (Δgrid N) ^ k ≤ (d : ℝ) :=
      (div_le_div_of_nonneg_left hprod_pos.le (pow_pos (Δgrid_pos hN) _) hΔpow).trans hdlo
    calc Qlevel N / (d : ℝ)
        ≤ Qlevel N / (spec.Vs.prod / (Δgrid N) ^ k) :=
          div_le_div_of_nonneg_left hQ_pos.le (div_pos hprod_pos hΔk_pos) hlo'
      _ = (Qlevel N / spec.Vs.prod) * (Δgrid N) ^ k := by
          field_simp [hprod_pos.ne', hΔk_pos.ne']

/-- Lift `spec : FactorSpec k₁ N` to `FactorSpec k₂ N` for `k₁ ≤ k₂`, keeping the exact same `Vs`. -/
def FactorSpec.lift_le {k₁ k₂ N : ℕ} (hN : 1 ≤ N) (hk : k₁ ≤ k₂) (spec : FactorSpec k₁ N) :
    FactorSpec k₂ N where
  Vs := spec.Vs
  len_le := spec.len_le.trans hk
  sorted_ge := spec.sorted_ge
  ge_W := fun V hV => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hδ0 : 0 ≤ δ₀ := δ₀_pos.le
    have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
    have hexp : δ₀ ^ (1 + k₂) ≤ δ₀ ^ (1 + k₁) :=
      pow_le_pow_of_le_one hδ0 hδ1 (by omega)
    exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans (spec.ge_W V hV)
  prod_mul_W_le := fun hne => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hδ0 : 0 ≤ δ₀ := δ₀_pos.le
    have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
    have hexp : δ₀ ^ (1 + k₂) ≤ δ₀ ^ (1 + k₁) :=
      pow_le_pow_of_le_one hδ0 hδ1 (by omega)
    have hWle : Wlevel k₂ N ≤ Wlevel k₁ N := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have hprod_nn : 0 ≤ spec.Vs.prod :=
      List.prod_nonneg fun x hx => (Wlevel_pos k₁ hN).le.trans (spec.ge_W x hx)
    exact (mul_le_mul_of_nonneg_left hWle hprod_nn).trans (spec.prod_mul_W_le hne)

/-! ### 2. Remainder Bounds and Proposition 1 (Wu 2004 §3) -/

private lemma prod_totient_of_prime_finset_1978 {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient_1978 {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    BuchstabSwitching.gProd ChenCore.chenG (∏ p ∈ R, p) =
      1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold BuchstabSwitching.gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset_1978 (fun p hp => (hR p hp).1), Nat.cast_prod,
    one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 := (hR p hp).2
  simp only [ChenCore.chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma candSet_sieveDivMass_sub_li2_le {N d : ℕ} {R : Finset ℕ}
    (hN : 4 ≤ N) (hd1 : 1 ≤ d) (hNd : Nat.Coprime N d)
    (hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N * d) :
    let m := ∏ p ∈ R, p
    |BuchstabSwitching.sieveDivMass ((candSet N).filter (fun n => d ∣ n)) (fun _ => (1 : ℝ)) m -
      BuchstabSwitching.gProd ChenCore.chenG m * (ChenCore.li2 (N : ℝ) / (d.totient : ℝ))| ≤
      ChenCore.maxPrimeAPError (N : ℝ) (d * m) + (2 + (Nat.log 2 N : ℝ)) := by
  intro m
  have hm_pos : 0 < m := Finset.prod_pos fun p hp => (hR p hp).1.pos
  have hcop_dm : Nat.Coprime d m := Nat.Coprime.prod_right fun p hp =>
    ((hR p hp).1.coprime_iff_not_dvd.mpr fun h => (hR p hp).2.2 (dvd_mul_of_dvd_right h N)).symm
  have hcop_Nm : Nat.Coprime N m := Nat.Coprime.prod_right fun p hp =>
    ((hR p hp).1.coprime_iff_not_dvd.mpr fun h => (hR p hp).2.2 (dvd_mul_of_dvd_left h d)).symm
  have hmain_eq : BuchstabSwitching.gProd ChenCore.chenG m *
        (ChenCore.li2 (N : ℝ) / (d.totient : ℝ)) =
      ChenCore.li2 (N : ℝ) / ((d * m).totient : ℝ) := by
    rw [gProd_chenG_eq_inv_totient_1978 (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
      Nat.totient_mul hcop_dm, Nat.cast_mul]
    ring
  rw [hmain_eq, BuchstabSwitching.sieveDivMass_const_one]
  set k := d * m
  have hk_pos : 0 < k := Nat.mul_pos (by omega) hm_pos
  have hNk : Nat.Coprime N k := hNd.mul_right hcop_Nm
  have hfilt_dm : ((candSet N).filter (fun n => d ∣ n)).filter (fun n => m ∣ n) =
      (candSet N).filter (fun n => k ∣ n) := by
    ext n; simp only [k, Finset.mem_filter]
    exact ⟨fun ⟨⟨hn, hdn⟩, hmn⟩ => ⟨hn, hcop_dm.mul_dvd_of_dvd_of_dvd hdn hmn⟩,
      fun ⟨hn, h⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right d m) h⟩, dvd_trans (dvd_mul_left m d) h⟩⟩
  have hcard_cand : ((candSet N).filter (fun n => k ∣ n)).card =
      ((ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)).card := by
    have himg : (candSet N).filter (fun n => k ∣ n) =
        ((ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)).image (fun p => N - p) := by
      ext n; simp only [candSet, ChenCore.shiftedCand, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, h⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h⟩
    rw [himg]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => by
      have h1 : p₁ ≤ N := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2; omega
      have h2 : p₂ ≤ N := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2; omega
      omega
  rw [hfilt_dm, hcard_cand]
  set c := N % k
  have hclt : c < k := Nat.mod_lt N hk_pos
  have hccop : Nat.Coprime c k := by
    change (N % k).gcd k = 1
    rw [← Nat.gcd_rec k N, Nat.gcd_comm]
    exact hNk
  have hmod_iff : ∀ p : ℕ, p ≤ N → (k ∣ N - p ↔ Nat.mod p k = c) := fun p hpN => by
    constructor
    · intro hdvd
      have h := (Nat.modEq_zero_iff_dvd.mpr hdvd).add_right p
      rw [Nat.sub_add_cancel hpN, zero_add] at h
      exact h.symm
    · intro hmod
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' p
        (by rw [Nat.sub_add_cancel hpN, zero_add]; exact hmod.symm))
  set A := (ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)
  set B := (Finset.Icc 1 (Nat.floor (N : ℝ))).filter (fun p => p.Prime ∧ Nat.mod p k = c)
  have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hAB : A ⊆ B := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpC, hkp⟩
    rcases Finset.mem_filter.mp hpC with ⟨hIcc, hpP, _, _⟩
    have hI := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by rw [hflN]; omega⟩, hpP, (hmod_iff p (by omega)).mp hkp⟩
  have hsdiff : B \ A ⊆ ({N - 1, N} : Finset ℕ) ∪ N.primeFactors := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hnpA⟩
    rcases Finset.mem_filter.mp hpB with ⟨hIcc, hpP, hpc⟩
    rw [hflN] at hIcc; have hI := Finset.mem_Icc.mp hIcc
    by_cases hbig : p = N - 1 ∨ p = N
    · exact Finset.mem_union_left _ (by rcases hbig with rfl | rfl <;> simp)
    · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
      by_contra hpndvd
      have hkp : k ∣ N - p := (hmod_iff p hI.2).mpr hpc
      have hmod1 : Nat.mod p 1 = 0 := by change p % 1 = 0; exact Nat.mod_one p
      exact hnpA (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hmod1, hpndvd⟩, hkp⟩)
  have hcard_diff : B.card - A.card ≤ 2 + Nat.log 2 N := by
    have hsd : (B \ A).card = B.card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
    rw [← hsd]
    exact (Finset.card_le_card hsdiff).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
        (SieveDirect.primeFactors_card_le_log2 (by omega))))
  have hAB_card := Finset.card_le_card hAB
  have hdiff_R : |(A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ)| ≤
      2 + (Nat.log 2 N : ℝ) := by
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)),
      ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff
  have herr_B := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ)) (x := (N : ℝ))
    (Nat.cast_nonneg N) le_rfl hclt hccop
  have htri : |(A.card : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ)| ≤
      |(A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ)| +
      |(ChenCore.primeAPCount (N : ℝ) k c : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ))
      ((ChenCore.primeAPCount (N : ℝ) k c : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ))
  linarith

private lemma prod_union_injOn_1978 {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) :
        Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases Finset.mem_product.mp h₁ with ⟨hS₁, hT₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := Finset.mem_powerset.mp hS₁
  have hS₂Q := Finset.mem_powerset.mp hS₂
  have hT₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have hT₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (Finset.disjoint_left.mp hdisj (hS₁Q hp))
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (Finset.disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (Finset.disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (Finset.disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private noncomputable def prop1RemSum (N d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (⌊Qlevel N⌋₊ / d),
    (ChenCore.maxPrimeAPError (N : ℝ) (d * m) + (2 + (Nat.log 2 N : ℝ)))

private lemma riRemX_candSet_le {N d : ℕ} {u₀ z D_sieve : ℝ}
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N d z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀) (hN : 4 ≤ N) (hd1 : 1 ≤ d)
    (hNd : Nat.Coprime N d)
    (hD_eq : D_sieve = dBar N d / SieveDirect.prodSmallPrimes u₀)
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    SieveDirect.riRemX ((candSet N).filter (fun n => d ∣ n)) (fun _ => (1 : ℝ))
      (BuchstabSwitching.gProd ChenCore.chenG) (ChenCore.li2 (N : ℝ) / (d.totient : ℝ)) Q P' W ≤
      prop1RemSum N d := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_nn : 0 ≤ D_sieve := by
    rw [hD_eq]
    have hQ := Qlevel_pos (by omega : 1 ≤ N)
    have hC := SieveDirect.prodSmallPrimes_pos u₀
    unfold dBar; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  set F : ℕ → ℝ := fun m => ChenCore.maxPrimeAPError (N : ℝ) (d * m) + (2 + (Nat.log 2 N : ℝ))
  change SieveDirect.riRemX _ _ _ _ _ _ _ ≤ ∑ m ∈ Finset.Icc 1 (⌊Qlevel N⌋₊ / d), F m
  rw [SieveDirect.riRemX, ← Finset.sum_product']
  have hle_F : ∑ ST ∈ dom,
        |BuchstabSwitching.sieveDivMass ((candSet N).filter (fun n => d ∣ n)) (fun _ => (1 : ℝ))
            (∏ p ∈ ST.1 ∪ ST.2, p) -
          BuchstabSwitching.gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) *
            (ChenCore.li2 (N : ℝ) / (d.totient : ℝ))| ≤
      ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := Finset.sum_le_sum fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    exact candSet_sieveDivMass_sub_li2_le hN hd1 hNd fun p hp => by
      have hpS : p ∈ ChenCore.siftPrimes N d z :=
        hQP ▸ Finset.union_subset_union (Finset.mem_powerset.mp hS)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
      rcases Finset.mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      exact ⟨hpP, hp2, hpnd⟩
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 (⌊Qlevel N⌋₊ / d) := fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union (Finset.mem_powerset.mp hS)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < Qlevel N / (d : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ)
          < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = Qlevel N / (d : ℝ) := by
            rw [hD_eq]; unfold dBar
            field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne', hd_pos.ne']
    have hdm_lt : ((d * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < Qlevel N := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hd_pos).mp hm_lt
    exact Finset.mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by simpa [mul_comm] using Nat.le_floor hdm_lt.le)⟩
  refine hle_F.trans ?_
  rw [← Finset.sum_image (prod_union_injOn_1978 hdisj hprime W)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ =>
    le_of_lt (lt_of_lt_of_le (by positivity)
      (le_add_of_nonneg_left (PrimeBV.maxPrimeAPError_nonneg _ _)))

private lemma divisor_regroup_prop1 (M : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n) :
    ∑ d ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M / d), H (d * m) ≤
      ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) * H n := by
  set S := (Finset.Icc 1 M).sigma (fun d => Finset.Icc 1 (M / d))
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Finset.Icc 1 M := fun x hx => by
    rcases Finset.mem_sigma.mp hx with ⟨hd, hm⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd1).mp hmM⟩
  rw [Finset.sum_sigma', ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hfib : (S.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card :=
    Finset.card_le_card_of_injOn (fun x => x.1)
      (fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        have hd1 : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1).1).1
        have hm : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hd1
            (by rw [(Finset.mem_filter.mp hx₁).2, ← (Finset.mem_filter.mp hx₂).2, heq])
        cases x₁; cases x₂; dsimp at heq hm; subst heq; subst hm; rfl)
  calc ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), H (x.1 * x.2)
      = ∑ _x ∈ S.filter (fun x => x.1 * x.2 = n), H n :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = ((S.filter (fun x => x.1 * x.2 = n)).card : ℝ) * H n := by simp [nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * H n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (hH n)

private lemma sum_sigmaWeight_prop1RemSum_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d ≤
        ε * Theta N spec.Vs := by
  obtain ⟨c_lo, hc_lo, N_Th, hNTh4, hTh⟩ := Theta_ge_lower k
  have hσ_lt : (1 / 2 : ℝ) - δ₀ < 1 / 2 := by linarith [δ₀_pos]
  set A_bv : ℝ := ((5 * k + 4 : ℕ) : ℝ)
  have hA_pos : 0 < A_bv := by dsimp [A_bv]; positivity
  obtain ⟨C_bv, hC_bv, hBV⟩ := PrimeBV.max_prime_bv_weighted ((1 / 2 : ℝ) - δ₀) hσ_lt 1 A_bv hA_pos
  obtain ⟨X_bv, hX_bv⟩ := Filter.eventually_atTop.mp hBV
  set fac : ℝ := (k.factorial : ℝ)
  have hfac_pos : 0 < fac := by dsimp [fac]; exact_mod_cast Nat.factorial_pos k
  set L_bv : ℝ := Real.sqrt (2 * fac * C_bv / (ε * c_lo)) + 2
  set N_bv : ℕ := max 4 (max (Nat.ceil X_bv) (Nat.ceil (Real.exp L_bv)))
  have h2δ : 0 < 2 * δ₀ := by linarith [δ₀_pos]
  obtain ⟨N_log, hNlog4, hNlog⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε * c_lo / (8 * fac)) (α := 2 * δ₀) (by positivity) h2δ (5 * k + 3)
  refine ⟨max N_Th (max N_bv N_log), le_trans hNTh4 (le_max_left _ _), fun N hN spec => ?_⟩
  have hN_Th : N_Th ≤ N := (le_max_left _ _).trans hN
  have hN_bv : N_bv ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_log : N_log ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNTh4.trans hN_Th
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h4 : Real.exp 1 ≤ (N : ℝ) := (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans
      (by exact_mod_cast hN4)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  set M : ℕ := ⌊Qlevel N⌋₊
  have hM_leN : M ≤ N := Nat.floor_le_of_le (Qlevel_le_self hN1)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hstep1 : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d ≤
      fac * ∑ d ∈ Finset.Icc 1 M, prop1RemSum N d := by
    have hsub : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d =
        ∑ d ∈ Finset.Icc 1 M, sigmaWeight N spec.Vs d * prop1RemSum N d := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM_leN) fun d hd hdM => ?_
      have hw0 : sigmaWeight N spec.Vs d = 0 := by
        by_contra hw
        obtain ⟨hd1, _, _, _, hdle, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hw
        have hdQ : (d : ℝ) ≤ Qlevel N := hdle.trans (spec.prod_le_Q hN1)
        exact hdM (Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdQ⟩)
      simp [hw0]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have hrem_nn : 0 ≤ prop1RemSum N d := Finset.sum_nonneg fun _ _ =>
      le_of_lt (lt_of_lt_of_le (by positivity)
        (le_add_of_nonneg_left (PrimeBV.maxPrimeAPError_nonneg _ _)))
    have hfac_le : sigmaWeight N spec.Vs d ≤ fac :=
      (sigmaWeight_le_factorial hN2 spec.Vs hVpos d).trans
        (by dsimp only [fac]; exact_mod_cast Nat.factorial_le spec.len_le)
    exact mul_le_mul_of_nonneg_right hfac_le hrem_nn
  have hregroup : ∑ d ∈ Finset.Icc 1 M, prop1RemSum N d ≤
      ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) *
        (ChenCore.maxPrimeAPError (N : ℝ) n + (2 + (Nat.log 2 N : ℝ))) :=
    divisor_regroup_prop1 M _ fun _ => le_of_lt (lt_of_lt_of_le (by positivity)
      (le_add_of_nonneg_left (PrimeBV.maxPrimeAPError_nonneg _ _)))
  have hsplit : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) *
        (ChenCore.maxPrimeAPError (N : ℝ) n + (2 + (Nat.log 2 N : ℝ))) =
      (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ 1) * ChenCore.maxPrimeAPError (N : ℝ) n) +
      (2 + (Nat.log 2 N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hpart1 : fac * (∑ n ∈ Finset.Icc 1 M,
        ((n.divisors.card : ℝ) ^ 1) * ChenCore.maxPrimeAPError (N : ℝ) n) ≤
      (ε / 2) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
    have hNX : X_bv ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN_bv))
    have hbvN := hX_bv (N : ℝ) hNX
    have hlogN_ge_L : L_bv ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp L_bv ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN_bv))
      calc L_bv = Real.log (Real.exp L_bv) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    have hsq_ge : 2 * fac * C_bv / (ε * c_lo) ≤ (Real.log (N : ℝ)) ^ 2 := by
      have hsr : Real.sqrt (2 * fac * C_bv / (ε * c_lo)) ≤ Real.log (N : ℝ) := by
        dsimp [L_bv] at hlogN_ge_L; linarith
      calc 2 * fac * C_bv / (ε * c_lo)
          = (Real.sqrt (2 * fac * C_bv / (ε * c_lo))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr 2
    have hC_le : fac * C_bv ≤ (ε / 2) * c_lo * (Real.log (N : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq_ge (mul_pos hε hc_lo).le
      rw [mul_div_cancel₀ _ (mul_pos hε hc_lo).ne'] at h1
      linarith
    have hpow_eq : (Real.log (N : ℝ)) ^ (-A_bv) =
        1 / ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
      dsimp [A_bv]
      rw [Real.rpow_neg hlogN.le, Real.rpow_natCast, ← one_div,
        show (5 * k + 4 : ℕ) = 2 + (5 * k + 2) by omega, pow_add]
    calc fac * (∑ n ∈ Finset.Icc 1 M,
            ((n.divisors.card : ℝ) ^ 1) * ChenCore.maxPrimeAPError (N : ℝ) n)
        ≤ fac * (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_bv)) :=
          mul_le_mul_of_nonneg_left hbvN hfac_pos.le
      _ = (fac * C_bv) * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
          rw [hpow_eq]; ring
      _ ≤ ((ε / 2) * c_lo * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) /
            ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (5 * k + 2)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hNpos.le) (by positivity)
      _ = (ε / 2) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
          field_simp [hlogN.ne']
  have hpart2 : fac * ((2 + (Nat.log 2 N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ)) ≤
      (ε / 2) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnatlog : 2 + (Nat.log 2 N : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have h1 := SieveDirect.nat_log2_le_real_log_div hN2
      have h2 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hdiv_sum : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ≤ (Qlevel N) ^ 2 := by
      have h1 : ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ≤ (M : ℝ) ^ 2 := by
        calc ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 M, (M : ℝ) := Finset.sum_le_sum fun n hn => by
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
              have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
                Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
              have hc : n.divisors.card ≤ M :=
                (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
              exact_mod_cast hc
          _ = ((Finset.Icc 1 M).card : ℝ) * (M : ℝ) := by simp [nsmul_eq_mul]
          _ = (M : ℝ) ^ 2 := by rw [Nat.card_Icc]; simp [sq]
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Qlevel_pos hN1).le) 2)
    have hQsq : (Qlevel N) ^ 2 = (N : ℝ) / (N : ℝ) ^ (2 * δ₀) := by
      unfold Qlevel
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 / 2 : ℝ) - δ₀)) 2, ← Real.rpow_mul hNpos.le]
      rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos]
      have : ((1 / 2 : ℝ) - δ₀) * (2 : ℕ) + 2 * δ₀ = 1 := by push_cast; ring
      rw [this, Real.rpow_one]
    have hlog_bd := hNlog N hN_log
    have hlog_ratio : 4 * fac * Real.log (N : ℝ) / (N : ℝ) ^ (2 * δ₀) ≤
        (ε / 2) * c_lo / (Real.log (N : ℝ)) ^ (5 * k + 2) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_bd (by positivity : 0 ≤ 4 * fac)
      have hid : 4 * fac * (ε * c_lo / (8 * fac) * (N : ℝ) ^ (2 * δ₀)) =
          (ε / 2) * c_lo * (N : ℝ) ^ (2 * δ₀) := by field_simp [hfac_pos.ne']; ring
      have hpow_eq : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (5 * k + 2) =
          (Real.log (N : ℝ)) ^ (5 * k + 3) := by rw [← pow_succ']
      nlinarith
    calc fac * ((2 + (Nat.log 2 N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ))
        ≤ fac * ((4 * Real.log (N : ℝ)) * (Qlevel N) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
          exact mul_le_mul hnatlog hdiv_sum
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = (4 * fac * Real.log (N : ℝ) / (N : ℝ) ^ (2 * δ₀)) * (N : ℝ) := by rw [hQsq]; ring
      _ ≤ ((ε / 2) * c_lo / (Real.log (N : ℝ)) ^ (5 * k + 2)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_ratio hNpos.le
      _ = (ε / 2) * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by ring
  have hTh_lb := hTh N hN_Th spec
  have htot : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d ≤
      ε * (c_lo * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * k + 2)) := by
    have hmul_reg := mul_le_mul_of_nonneg_left hregroup hfac_pos.le
    rw [hsplit, mul_add] at hmul_reg
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_left hTh_lb hε.le)

private lemma siftCount_prop1_upper_d {N d : ℕ} {s' u₀ ε_s δ_V : ℝ}
    (hN4 : 4 ≤ N) (hd1 : 1 ≤ d) (hNd : Nat.Coprime N d) (hdBar_gt1 : 1 < dBar N d)
    (hs'_pos : 0 < s') (hεs0 : 0 < ε_s) (hεs74 : ε_s ≤ 1 / 74) (hδV_nn : 0 ≤ δ_V)
    (hseff_ge1 : 1 ≤ s' * (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)))
    (hMert : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s'))).filter (fun p => u₀ ≤ (p : ℝ))) (1 + ε_s))
    (hV_le : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s'))) ≤
      (1 + δ_V) * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log ((dBar N d) ^ (1 / s')))) :
    let s_eff := s' * (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d))
    siftCount N d ((dBar N d) ^ (1 / s')) ≤
      (1 + δ_V) * ((s' / s_eff) * A_sieve s_eff + ε_s * SieveDirect.bjsLyapBound * (s' / 2)) *
        ThetaTerm N d + prop1RemSum N d := by
  intro s_eff
  have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hCQ_pos : 0 < SieveDirect.prodSmallPrimes u₀ := SieveDirect.prodSmallPrimes_pos u₀
  set z : ℝ := (dBar N d) ^ (1 / s')
  have hz1 : 1 < z := Real.one_lt_rpow hdBar_gt1 (by positivity)
  set D_sieve : ℝ := dBar N d / SieveDirect.prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := div_pos (by linarith) hCQ_pos
  have hlogz : Real.log z = Real.log (dBar N d) / s' := by
    dsimp [z]; rw [Real.log_rpow (by linarith)]; ring
  have hlogD : Real.log D_sieve =
      (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)) * Real.log (dBar N d) := by
    dsimp [D_sieve]
    rw [Real.log_div (by linarith) hCQ_pos.ne']
    field_simp [hlogdBar_pos.ne']
  have hseff_eq : Real.log D_sieve / Real.log z = s_eff := by
    dsimp [s_eff]; rw [hlogD, hlogz]; field_simp [hlogdBar_pos.ne', hs'_pos.ne']
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos]
    exact (one_le_div (Real.log_pos hz1)).mp (hseff_eq.symm ▸ hseff_ge1)
  set Q : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N d z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩
    rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ BuchstabSwitching.eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set X_d : ℝ := ChenCore.li2 (N : ℝ) / (d.totient : ℝ)
  have hX_nn : 0 ≤ X_d := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
  have hub := SieveDirect.upper_explicit_with_X (I := (candSet N).filter (fun m => d ∣ m))
    hdisj (fun _ => (1 : ℝ)) ChenCore.chenG hX_nn hz1 hDz hεs0 hεs74 (fun _ _ => zero_le_one)
    hprime hQ_V hP'_lt hg hMert
  dsimp only at hub
  rw [hQP, hseff_eq] at hub
  have hrem_bd : SieveDirect.riRemX ((candSet N).filter (fun n => d ∣ n)) (fun _ => (1 : ℝ))
        (BuchstabSwitching.gProd ChenCore.chenG) X_d Q P' (BuchstabSwitching.DPlus D_sieve) ≤
      prop1RemSum N d :=
    riRemX_candSet_le hdisj hQP hQ_sub hN4 hd1 hNd rfl (BuchstabSwitching.DPlus D_sieve)
      fun S hS T hT => (BuchstabSwitching.riRemPlus_modulus_bounds hdisj hprime
        (lt_of_lt_of_le hz1 hDz) hS hT).2.2
  set V_base : ℝ := 2 * ChenCore.singularFactor N d *
    Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hXV_base : X_d * V_base =
      (s' * Real.exp (-Real.eulerMascheroniConstant) / 2) * ThetaTerm N d := by
    dsimp [X_d, V_base, ThetaTerm]
    rw [hlogz]
    have hdtot : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
    field_simp [hdtot, hlogdBar_pos.ne', hs'_pos.ne']; ring
  have hC1_nn : 0 ≤ BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s :=
    tsum_nonneg fun _ => BuchstabSwitching.tauBJS_nonneg hεs0.le
      (fun m hm => (BuchstabSwitching.validDecaySeq_const.1 m hm).1.le) _
  have hF_nn : 0 ≤ BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff := by
    rw [BjsBridge.buchstabF_cBuchstab_eq]
    exact mul_nonneg (Real.exp_pos _).le (by
      rw [BjsBridge.buchstabF_two_eq (by linarith)]
      exact div_nonneg (mul_nonneg (by norm_num) (BjsBridge.u_F_nonneg (by linarith))) (by linarith))
  have hcoeff_nn : 0 ≤ BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff +
      ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
        Real.exp 2 * BuchstabSwitching.h_bjs s_eff := by
    exact add_nonneg hF_nn (mul_nonneg (mul_nonneg (mul_nonneg hεs0.le hC1_nn) (Real.exp_pos 2).le)
      (BuchstabSwitching.h_bjs_nonneg s_eff))
  have hT_nn : 0 ≤ ThetaTerm N d := by
    unfold ThetaTerm
    have := PrimeBV.li2_nonneg (N : ℝ)
    have := (ChenCore.singularFactor_pos N d).le
    positivity
  have hstep := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoeff_nn hX_nn)
  have hrhs_eq : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff +
        ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
          Real.exp 2 * BuchstabSwitching.h_bjs s_eff) * X_d * ((1 + δ_V) * V_base) =
      (1 + δ_V) * ((BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff *
          Real.exp (-Real.eulerMascheroniConstant)) * (s' / 2) +
        (ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
          (Real.exp 2 * BuchstabSwitching.h_bjs s_eff)) *
          Real.exp (-Real.eulerMascheroniConstant) * (s' / 2)) * ThetaTerm N d := by
    calc _ = (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff +
          ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
            Real.exp 2 * BuchstabSwitching.h_bjs s_eff) * ((1 + δ_V) * (X_d * V_base)) := by ring
      _ = _ := by rw [hXV_base]; ring
  rw [hrhs_eq] at hstep
  have hinner : (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s_eff *
        Real.exp (-Real.eulerMascheroniConstant)) * (s' / 2) +
      (ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
        (Real.exp 2 * BuchstabSwitching.h_bjs s_eff)) *
        Real.exp (-Real.eulerMascheroniConstant) * (s' / 2) ≤
      (s' / s_eff) * A_sieve s_eff + ε_s * SieveDirect.bjsLyapBound * (s' / 2) := by
    rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith)]
    have hF_term : (2 * BjsBridge.u_F s_eff / s_eff) * (s' / 2) = (s' / s_eff) * A_sieve s_eff := by
      unfold A_sieve; ring
    have hexp_le1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le1 : Real.exp 2 * BuchstabSwitching.h_bjs s_eff ≤ 1 :=
      SieveDirect.exp_two_mul_h_bjs_le_one (by linarith)
    have hC1_le : BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s ≤
        SieveDirect.bjsLyapBound := SieveDirect.C1_bjs_le_lyapBound hεs0 hεs74
    have h1 : ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
        (Real.exp 2 * BuchstabSwitching.h_bjs s_eff) ≤ ε_s * SieveDirect.bjsLyapBound := by
      calc _ ≤ ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s * 1 :=
            mul_le_mul_of_nonneg_left hh_le1 (mul_nonneg hεs0.le hC1_nn)
        _ = ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s := mul_one _
        _ ≤ ε_s * SieveDirect.bjsLyapBound := mul_le_mul_of_nonneg_left hC1_le hεs0.le
    have h2 : ε_s * BuchstabSwitching.C1_bjs BuchstabSwitching.constDecaySeq ε_s *
        (Real.exp 2 * BuchstabSwitching.h_bjs s_eff) *
        Real.exp (-Real.eulerMascheroniConstant) ≤ ε_s * SieveDirect.bjsLyapBound := by
      calc _ ≤ (ε_s * SieveDirect.bjsLyapBound) * 1 :=
            mul_le_mul h1 hexp_le1 (Real.exp_pos _).le (mul_nonneg hεs0.le SieveDirect.bjsLyapBound_nonneg)
        _ = ε_s * SieveDirect.bjsLyapBound := mul_one _
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ s' / 2)
    linarith
  have hmain := hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner (by linarith)) hT_nn)
  change BuchstabSwitching.sieveCount ((candSet N).filter (fun m => d ∣ m))
    (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N d z) ≤ _
  linarith

private lemma siftCount_prop1_lower_d {N d : ℕ} {s u₀ ε_s δ_V : ℝ}
    (hN4 : 4 ≤ N) (hd1 : 1 ≤ d) (hNd : Nat.Coprime N d) (hdBar_gt1 : 1 < dBar N d)
    (hs_pos : 0 < s) (hεs0 : 0 < ε_s) (hεs74 : ε_s ≤ 1 / 74) (hδV_nn : 0 ≤ δ_V)
    (hseff_ge2 : 2 ≤ s * (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)))
    (hMert : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG
      ((ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s))).filter (fun p => u₀ ≤ (p : ℝ))) (1 + ε_s))
    (hV_ge : (1 - δ_V) * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log ((dBar N d) ^ (1 / s))) ≤
      BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s))))
    (hV_le : BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s))) ≤
      (1 + δ_V) * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log ((dBar N d) ^ (1 / s)))) :
    let s_eff := s * (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d))
    ((1 - δ_V) * ((s / s_eff) * a_sieve s_eff) -
      (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2))) * ThetaTerm N d - prop1RemSum N d ≤
    siftCount N d ((dBar N d) ^ (1 / s)) := by
  intro s_eff
  have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hCQ_pos : 0 < SieveDirect.prodSmallPrimes u₀ := SieveDirect.prodSmallPrimes_pos u₀
  set z : ℝ := (dBar N d) ^ (1 / s)
  have hz1 : 1 < z := Real.one_lt_rpow hdBar_gt1 (by positivity)
  set D_sieve : ℝ := dBar N d / SieveDirect.prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := div_pos (by linarith) hCQ_pos
  have hlogz : Real.log z = Real.log (dBar N d) / s := by
    dsimp [z]; rw [Real.log_rpow (by linarith)]; ring
  have hlogD : Real.log D_sieve =
      (1 - Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)) * Real.log (dBar N d) := by
    dsimp [D_sieve]
    rw [Real.log_div (by linarith) hCQ_pos.ne']
    field_simp [hlogdBar_pos.ne']
  have hseff_eq : Real.log D_sieve / Real.log z = s_eff := by
    dsimp [s_eff]; rw [hlogD, hlogz]; field_simp [hlogdBar_pos.ne', hs_pos.ne']
  have hDz2 : z ^ 2 ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by positivity) hD_pos, Real.log_pow]
    have hseff_ge2' : 2 ≤ Real.log D_sieve / Real.log z := by rw [hseff_eq]; exact hseff_ge2
    have h1 := (le_div_iff₀ (Real.log_pos hz1)).mp hseff_ge2'
    push_cast; linarith
  have hDz : z ≤ D_sieve := (by nlinarith : z ≤ z ^ 2).trans hDz2
  set Q : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N d z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N d z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩
    rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ BuchstabSwitching.eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set X_d : ℝ := ChenCore.li2 (N : ℝ) / (d.totient : ℝ)
  have hX_nn : 0 ≤ X_d := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
  have hlb := SieveDirect.lower_explicit_with_X (I := (candSet N).filter (fun m => d ∣ m))
    hdisj (fun _ => (1 : ℝ)) ChenCore.chenG hX_nn hz1 hDz2 hεs0 hεs74 (fun _ _ => zero_le_one)
    hprime hQ_V hP'_lt hg hMert
  dsimp only at hlb
  rw [hQP, hseff_eq] at hlb
  have hrem_bd : SieveDirect.riRemX ((candSet N).filter (fun n => d ∣ n)) (fun _ => (1 : ℝ))
        (BuchstabSwitching.gProd ChenCore.chenG) X_d Q P' (BuchstabSwitching.DMinus D_sieve) ≤
      prop1RemSum N d :=
    riRemX_candSet_le hdisj hQP hQ_sub hN4 hd1 hNd rfl (BuchstabSwitching.DMinus D_sieve)
      fun S hS T hT => (BuchstabSwitching.riRemMinus_modulus_bounds hdisj hprime
        (lt_of_lt_of_le hz1 hDz) (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS hT).2.2
  set V_base : ℝ := 2 * ChenCore.singularFactor N d *
    Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hXV_base : X_d * V_base =
      (s * Real.exp (-Real.eulerMascheroniConstant) / 2) * ThetaTerm N d := by
    dsimp [X_d, V_base, ThetaTerm]
    rw [hlogz]
    have hdtot : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
    field_simp [hdtot, hlogdBar_pos.ne', hs_pos.ne']; ring
  have hT_nn : 0 ≤ ThetaTerm N d := by
    unfold ThetaTerm
    have := PrimeBV.li2_nonneg (N : ℝ)
    have := (ChenCore.singularFactor_pos N d).le
    positivity
  have hf_nn : 0 ≤ BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff := by
    rw [BjsBridge.buchstabf_cBuchstab_eq]
    exact mul_nonneg (Real.exp_pos _).le (by
      rw [BjsBridge.buchstabf_two_eq (by linarith)]
      exact div_nonneg (mul_nonneg (by norm_num) (BjsBridge.u_f_nonneg _)) (by linarith))
  have hC2_nn : 0 ≤ BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s :=
    tsum_nonneg fun _ => BuchstabSwitching.tauBJS_nonneg hεs0.le
      (fun m hm => (BuchstabSwitching.validDecaySeq_const.1 m hm).1.le) _
  have herr_nn : 0 ≤ ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
      Real.exp 2 * BuchstabSwitching.h_bjs s_eff :=
    mul_nonneg (mul_nonneg (mul_nonneg hεs0.le hC2_nn) (Real.exp_pos 2).le)
      (BuchstabSwitching.h_bjs_nonneg s_eff)
  have hpart_f : (1 - δ_V) * ((s / s_eff) * a_sieve s_eff) * ThetaTerm N d ≤
      BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff *
        X_d * BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) := by
    have h1 := mul_le_mul_of_nonneg_left hV_ge (mul_nonneg hf_nn hX_nn)
    have hlhs : BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff * X_d *
          ((1 - δ_V) * V_base) =
        (1 - δ_V) * ((s / s_eff) * a_sieve s_eff) * ThetaTerm N d := by
      calc _ = BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff *
            ((1 - δ_V) * (X_d * V_base)) := by ring
        _ = (1 - δ_V) * ((BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff *
            Real.exp (-Real.eulerMascheroniConstant)) * (s / 2)) * ThetaTerm N d := by
            rw [hXV_base]; ring
        _ = (1 - δ_V) * ((2 * BjsBridge.u_f s_eff / s_eff) * (s / 2)) * ThetaTerm N d := by
            rw [BjsBridge.buchstabf_cBuchstab_mul_exp_neg_gamma (by linarith)]
        _ = _ := by unfold a_sieve; ring
    linarith
  have hpart_err : ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
        Real.exp 2 * BuchstabSwitching.h_bjs s_eff *
        X_d * BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) ≤
      (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2)) * ThetaTerm N d := by
    have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg herr_nn hX_nn)
    have hrhs : ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
          Real.exp 2 * BuchstabSwitching.h_bjs s_eff * X_d * ((1 + δ_V) * V_base) =
        (1 + δ_V) * ((ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
          (Real.exp 2 * BuchstabSwitching.h_bjs s_eff)) *
          Real.exp (-Real.eulerMascheroniConstant) * (s / 2)) * ThetaTerm N d := by
      calc _ = ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
            Real.exp 2 * BuchstabSwitching.h_bjs s_eff * ((1 + δ_V) * (X_d * V_base)) := by ring
        _ = _ := by rw [hXV_base]; ring
    rw [hrhs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hT_nn)
    have hexp_le1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le1 : Real.exp 2 * BuchstabSwitching.h_bjs s_eff ≤ 1 :=
      SieveDirect.exp_two_mul_h_bjs_le_one (by linarith)
    have hC2_le : BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s ≤
        SieveDirect.bjsLyapBound := SieveDirect.C2_bjs_le_lyapBound hεs0 hεs74
    have h2 : ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
        (Real.exp 2 * BuchstabSwitching.h_bjs s_eff) ≤ ε_s * SieveDirect.bjsLyapBound := by
      calc _ ≤ ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s * 1 :=
            mul_le_mul_of_nonneg_left hh_le1 (mul_nonneg hεs0.le hC2_nn)
        _ = ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s := mul_one _
        _ ≤ ε_s * SieveDirect.bjsLyapBound := mul_le_mul_of_nonneg_left hC2_le hεs0.le
    have h3 : ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
        (Real.exp 2 * BuchstabSwitching.h_bjs s_eff) *
        Real.exp (-Real.eulerMascheroniConstant) ≤ ε_s * SieveDirect.bjsLyapBound := by
      calc _ ≤ (ε_s * SieveDirect.bjsLyapBound) * 1 :=
            mul_le_mul h2 hexp_le1 (Real.exp_pos _).le (mul_nonneg hεs0.le SieveDirect.bjsLyapBound_nonneg)
        _ = ε_s * SieveDirect.bjsLyapBound := mul_one _
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  have hsub_eq : (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff -
        ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
          Real.exp 2 * BuchstabSwitching.h_bjs s_eff) *
        X_d * BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) =
      BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s_eff *
        X_d * BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) -
      ε_s * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε_s *
        Real.exp 2 * BuchstabSwitching.h_bjs s_eff *
        X_d * BuchstabSwitching.eulerProd ChenCore.chenG (ChenCore.siftPrimes N d z) := by ring
  rw [hsub_eq] at hlb
  have hrhs_sub : ((1 - δ_V) * ((s / s_eff) * a_sieve s_eff) -
        (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2))) * ThetaTerm N d =
      (1 - δ_V) * ((s / s_eff) * a_sieve s_eff) * ThetaTerm N d -
      (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2)) * ThetaTerm N d := by ring
  change _ ≤ BuchstabSwitching.sieveCount ((candSet N).filter (fun m => d ∣ m))
    (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N d z)
  linarith

/-- Proposition 1 (upper bound): for any fixed `k`, `s ∈ [1, 10]`, `ε > 0`,
`Phi N spec.Vs s ≤ (A_sieve s + ε) * Theta N spec.Vs` uniformly for all large even `N`. -/
theorem prop1_upper (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ spec : FactorSpec k N,
      Phi N spec.Vs s ≤ (A_sieve s + ε) * Theta N spec.Vs := by
  have hcont : ContinuousAt A_sieve s :=
    (BjsBridge.u_F_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : (0 : ℝ) < s)))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ_c, hδc_pos, hδc⟩ := hcont (ε / 4) (by positivity)
  set η : ℝ := min (1 / 2) (δ_c / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  set s' : ℝ := s + η
  have hs'_ge : 1 + η ≤ s' := by dsimp [s']; linarith
  have hs'_le : s' ≤ 11 := by dsimp [s']; linarith
  have hA_s' : A_sieve s' ≤ A_sieve s + ε / 4 := by
    have hdist : dist s' s < δ_c := by
      rw [Real.dist_eq, show s' - s = η by dsimp [s']; ring, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h1 := hδc hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_le.mp h1.le).2]
  set ε_s : ℝ := min (1 / 74) (ε / (120 * (SieveDirect.bjsLyapBound + 1)))
  have hεs0 : 0 < ε_s :=
    lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hεs74 : ε_s ≤ 1 / 74 := min_le_left _ _
  have hbjs_term : ε_s * SieveDirect.bjsLyapBound * (s' / 2) ≤ ε / 20 := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have h1 : ε_s ≤ ε / (120 * (SieveDirect.bjsLyapBound + 1)) := min_le_right _ _
    have h2 : ε_s * SieveDirect.bjsLyapBound ≤ ε / 120 := by
      calc ε_s * SieveDirect.bjsLyapBound
          ≤ (ε / (120 * (SieveDirect.bjsLyapBound + 1))) * SieveDirect.bjsLyapBound :=
            mul_le_mul_of_nonneg_right h1 hb
        _ ≤ ε / 120 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    nlinarith
  obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hεs0
  set δ_V : ℝ := min (1 / 4) (ε / 120)
  have hδV : 0 < δ_V := lt_min (by norm_num) (by positivity)
  have hδV_14 : δ_V ≤ 1 / 4 := min_le_left _ _
  have hδV_ε : δ_V ≤ ε / 120 := min_le_right _ _
  set α_z : ℝ := δ₀ ^ (1 + k) / 11
  have hαz : 0 < α_z := div_pos (pow_pos δ₀_pos _) (by norm_num)
  obtain ⟨N_V, hNV4, hNV⟩ := eulerProd_asymp_general hαz hδV
  obtain ⟨N_rem, _, hNrem⟩ := sum_sigmaWeight_prop1RemSum_le k (ε := ε / 4) (by positivity)
  set Δ_lim : ℝ := min (η / 22) (ε / 200)
  have hΔlim : 0 < Δ_lim := lt_min (by positivity) (by positivity)
  set L_Q : ℝ := (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / (δ₀ ^ (1 + k) * Δ_lim)
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp L_Q))
  refine ⟨max N_V (max N_rem N_Q), le_trans hNV4 (le_max_left _ _), fun N hN _ spec => ?_⟩
  have hN_V : N_V ≤ N := (le_max_left _ _).trans hN
  have hN_rem : N_rem ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNV4.trans hN_V
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hCQ_ge1 : 1 ≤ SieveDirect.prodSmallPrimes u₀ := SieveDirect.prodSmallPrimes_ge_one u₀
  have hlogW_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤
      Real.log (Wlevel k N) := by
    have hlogN_ge : L_Q ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp L_Q ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)
      calc L_Q = Real.log (Real.exp L_Q) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    unfold Wlevel
    rw [Real.log_rpow hNpos]
    have hmul := mul_le_mul_of_nonneg_left hlogN_ge (pow_pos δ₀_pos (1 + k)).le
    have heq : δ₀ ^ (1 + k) * L_Q = (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim := by
      dsimp [L_Q]; field_simp [(pow_pos δ₀_pos (1 + k)).ne']
    linarith
  have hPhi_le : Phi N spec.Vs s ≤ Phi N spec.Vs s' :=
    Phi_monotone_s hN2 spec (by linarith) (by dsimp [s']; linarith)
  have hpointwise : ∀ d ∈ Finset.Icc 1 N,
      sigmaWeight N spec.Vs d * siftCount N d ((dBar N d) ^ (1 / s')) ≤
      sigmaWeight N spec.Vs d * ((A_sieve s + 3 * ε / 4) * ThetaTerm N d + prop1RemSum N d) := by
    intro d hd
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      obtain ⟨hd1, hdcop, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hw
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hW_le_dBar : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw
      have hdBar_gt1 : 1 < dBar N d :=
        lt_of_lt_of_le (by unfold Wlevel; exact Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) hW_le_dBar
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hlogdBar_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤
          Real.log (dBar N d) :=
        hlogW_ge.trans (Real.log_le_log (Wlevel_pos k hN1) hW_le_dBar)
      set Δ_d : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)
      have hΔd_nn : 0 ≤ Δ_d := div_nonneg (Real.log_nonneg hCQ_ge1) hlogdBar_pos.le
      have hΔd_lt : Δ_d < Δ_lim := by
        dsimp [Δ_d]; rw [div_lt_iff₀ hlogdBar_pos]
        have h1 := mul_le_mul_of_nonneg_left hlogdBar_ge hΔlim.le
        rw [mul_div_cancel₀ _ hΔlim.ne'] at h1
        linarith
      have hΔd_η : Δ_d ≤ η / 22 := hΔd_lt.le.trans (min_le_left _ _)
      have hΔd_ε : Δ_d ≤ ε / 200 := hΔd_lt.le.trans (min_le_right _ _)
      set s_eff : ℝ := s' * (1 - Δ_d)
      have hseff_ge1 : 1 ≤ s_eff := by dsimp [s_eff]; nlinarith
      have hseff_le : s_eff ≤ s' := by dsimp [s_eff]; nlinarith
      have hz_lo : (N : ℝ) ^ α_z ≤ (dBar N d) ^ (1 / s') := by
        calc (N : ℝ) ^ α_z = (Wlevel k N) ^ (1 / 11 : ℝ) := by
              unfold Wlevel α_z; rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          _ ≤ (dBar N d) ^ (1 / 11 : ℝ) := Real.rpow_le_rpow (Wlevel_pos k hN1).le hW_le_dBar (by norm_num)
          _ ≤ (dBar N d) ^ (1 / s') :=
              Real.rpow_le_rpow_of_exponent_le hdBar_gt1.le (one_div_le_one_div_of_le (by linarith) hs'_le)
      have hz_hi : (dBar N d) ^ (1 / s') ≤ (N : ℝ) :=
        (Real.rpow_le_self_of_one_le hdBar_gt1.le (by rw [div_le_one (by linarith)]; linarith)).trans hdBar_leN
      have hV_le : BuchstabSwitching.eulerProd ChenCore.chenG
            (ChenCore.siftPrimes N d ((dBar N d) ^ (1 / s'))) ≤
          (1 + δ_V) * (2 * ChenCore.singularFactor N d * Real.exp (-Real.eulerMascheroniConstant) /
            Real.log ((dBar N d) ^ (1 / s'))) := by
        linarith [(abs_le.mp (hNV N d ((dBar N d) ^ (1 / s')) hN_V hd1 hdN hz_lo hz_hi)).2]
      have hpw := siftCount_prop1_upper_d hN4 hd1 hdcop.symm hdBar_gt1 (by linarith) hεs0 hεs74
        hδV.le hseff_ge1 (hMert N d _) hV_le
      dsimp only at hpw
      have hcoeff_bd : (1 + δ_V) * ((s' / s_eff) * A_sieve s_eff +
            ε_s * SieveDirect.bjsLyapBound * (s' / 2)) ≤ A_sieve s + 3 * ε / 4 := by
        have hA_mono : A_sieve s_eff ≤ A_sieve s' :=
          BjsBridge.u_F_monotoneOn (by simp; linarith) (by simp; linarith) hseff_le
        have hA_le11 : A_sieve s' ≤ 11 := (BjsBridge.u_F_le_self (by linarith)).trans hs'_le
        have hA_nn : 0 ≤ A_sieve s_eff := BjsBridge.u_F_nonneg (by linarith)
        have hA'_nn : 0 ≤ A_sieve s' := BjsBridge.u_F_nonneg (by linarith)
        have hΔd_44 : Δ_d ≤ 1 / 44 := by linarith
        have hrat_le : s' / s_eff ≤ 1 + 2 * Δ_d := by
          rw [div_le_iff₀ (by linarith : 0 < s_eff)]
          have h1 : 1 ≤ (1 + 2 * Δ_d) * (1 - Δ_d) := by nlinarith only [hΔd_nn, hΔd_44]
          calc s' = 1 * s' := (one_mul s').symm
            _ ≤ ((1 + 2 * Δ_d) * (1 - Δ_d)) * s' := mul_le_mul_of_nonneg_right h1 (by linarith)
            _ = (1 + 2 * Δ_d) * s_eff := by dsimp [s_eff]; ring
        have hrat_term : (s' / s_eff) * A_sieve s_eff ≤ A_sieve s' + 22 * Δ_d := by
          calc (s' / s_eff) * A_sieve s_eff
              ≤ (1 + 2 * Δ_d) * A_sieve s' := mul_le_mul hrat_le hA_mono hA_nn (by linarith)
            _ = A_sieve s' + 2 * Δ_d * A_sieve s' := by ring
            _ ≤ A_sieve s' + 22 * Δ_d := by nlinarith only [hA_le11, hΔd_nn]
        have hinner_le : (s' / s_eff) * A_sieve s_eff +
            ε_s * SieveDirect.bjsLyapBound * (s' / 2) ≤ A_sieve s' + ε / 6 := by
          linarith only [hrat_term, hbjs_term, hΔd_ε, hε]
        have hprod1 : δ_V * A_sieve s' ≤ (ε / 120) * 11 := by
          nlinarith only [hδV_ε, hA_le11, hA'_nn, hδV]
        have hprod2 : δ_V * (ε / 6) ≤ (1 / 4) * (ε / 6) := by
          nlinarith only [hδV_14, hε]
        calc (1 + δ_V) * ((s' / s_eff) * A_sieve s_eff +
              ε_s * SieveDirect.bjsLyapBound * (s' / 2))
            ≤ (1 + δ_V) * (A_sieve s' + ε / 6) := mul_le_mul_of_nonneg_left hinner_le (by linarith)
          _ = A_sieve s' + ε / 6 + δ_V * A_sieve s' + δ_V * (ε / 6) := by ring
          _ ≤ A_sieve s + 3 * ε / 4 := by linarith only [hA_s', hprod1, hprod2, hε]
      have hcomb := mul_le_mul_of_nonneg_right hcoeff_bd (ThetaTerm_nonneg hN2 spec hw)
      linarith only [hpw, hcomb]
  have hsum_le : Phi N spec.Vs s' ≤
      (A_sieve s + 3 * ε / 4) * Theta N spec.Vs +
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d := by
    calc Phi N spec.Vs s'
        ≤ ∑ d ∈ Finset.Icc 1 N,
            sigmaWeight N spec.Vs d * ((A_sieve s + 3 * ε / 4) * ThetaTerm N d + prop1RemSum N d) :=
          Finset.sum_le_sum hpointwise
      _ = (A_sieve s + 3 * ε / 4) * (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * ThetaTerm N d) +
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ = (A_sieve s + 3 * ε / 4) * Theta N spec.Vs +
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d := by
          rw [← Theta_eq_sum_ThetaTerm]
  have hrem_tot := hNrem N hN_rem spec
  linarith

/-- Proposition 1 (lower bound): for any fixed `k`, `s ∈ [1, 10]`, `ε > 0`,
`(a_sieve s - ε) * Theta N spec.Vs ≤ Phi N spec.Vs s` uniformly for all large even `N`. -/
theorem prop1_lower (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N → ∀ spec : FactorSpec k N,
      (a_sieve s - ε) * Theta N spec.Vs ≤ Phi N spec.Vs s := by
  by_cases hs2 : s ≤ 2
  · refine ⟨4, le_rfl, fun N hN _ spec => ?_⟩
    have ha0 : a_sieve s = 0 := BjsBridge.u_f_le_two hs2
    rw [ha0, zero_sub, neg_mul]
    have hTh_nn : 0 ≤ Theta N spec.Vs := Theta_nonneg (by omega) spec
    have hPhi_nn : 0 ≤ Phi N spec.Vs s := Phi_nonneg N spec.Vs s
    nlinarith
  · push Not at hs2
    have hcont : ContinuousAt a_sieve s :=
      (BjsBridge.u_f_continuousOn.continuousAt (Ioi_mem_nhds (by linarith : (0 : ℝ) < s)))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ_c, hδc_pos, hδc⟩ := hcont (ε / 4) (by positivity)
    set ε_s : ℝ := min (1 / 74) (ε / (120 * (SieveDirect.bjsLyapBound + 1)))
    have hεs0 : 0 < ε_s :=
      lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
    have hεs74 : ε_s ≤ 1 / 74 := min_le_left _ _
    obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hεs0
    set δ_V : ℝ := min (1 / 4) (ε / 120)
    have hδV : 0 < δ_V := lt_min (by norm_num) (by positivity)
    have hδV_14 : δ_V ≤ 1 / 4 := min_le_left _ _
    have hδV_ε : δ_V ≤ ε / 120 := min_le_right _ _
    have hbjs_term : (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2)) ≤ ε / 16 := by
      have hb := SieveDirect.bjsLyapBound_nonneg
      have h1 : ε_s ≤ ε / (120 * (SieveDirect.bjsLyapBound + 1)) := min_le_right _ _
      have h2 : ε_s * SieveDirect.bjsLyapBound ≤ ε / 120 := by
        calc ε_s * SieveDirect.bjsLyapBound
            ≤ (ε / (120 * (SieveDirect.bjsLyapBound + 1))) * SieveDirect.bjsLyapBound :=
              mul_le_mul_of_nonneg_right h1 hb
          _ ≤ ε / 120 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      have h3 : ε_s * SieveDirect.bjsLyapBound * (s / 2) ≤ (ε / 120) * 5 :=
        mul_le_mul h2 (by linarith) (by linarith) (by positivity)
      calc (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2))
          ≤ (5 / 4) * ((ε / 120) * 5) :=
            mul_le_mul (by linarith) h3 (by positivity) (by norm_num)
        _ ≤ ε / 16 := by linarith
    set α_z : ℝ := δ₀ ^ (1 + k) / 10
    have hαz : 0 < α_z := div_pos (pow_pos δ₀_pos _) (by norm_num)
    obtain ⟨N_V, hNV4, hNV⟩ := eulerProd_asymp_general hαz hδV
    obtain ⟨N_rem, _, hNrem⟩ := sum_sigmaWeight_prop1RemSum_le k (ε := ε / 4) (by positivity)
    set Δ_lim : ℝ := min ((s - 2) / (2 * s)) (δ_c / (2 * s))
    have hΔlim : 0 < Δ_lim := lt_min (div_pos (by linarith) (by linarith)) (div_pos hδc_pos (by linarith))
    set L_Q : ℝ := (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / (δ₀ ^ (1 + k) * Δ_lim)
    set N_Q : ℕ := max 4 (Nat.ceil (Real.exp L_Q))
    refine ⟨max N_V (max N_rem N_Q), le_trans hNV4 (le_max_left _ _), fun N hN _ spec => ?_⟩
    have hN_V : N_V ≤ N := (le_max_left _ _).trans hN
    have hN_rem : N_rem ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hN4 : 4 ≤ N := hNV4.trans hN_V
    have hN1 : 1 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
    have hCQ_ge1 : 1 ≤ SieveDirect.prodSmallPrimes u₀ := SieveDirect.prodSmallPrimes_ge_one u₀
    have hlogW_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤
        Real.log (Wlevel k N) := by
      have hlogN_ge : L_Q ≤ Real.log (N : ℝ) := by
        have h1 : Real.exp L_Q ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)
        calc L_Q = Real.log (Real.exp L_Q) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      unfold Wlevel
      rw [Real.log_rpow hNpos]
      have hmul := mul_le_mul_of_nonneg_left hlogN_ge (pow_pos δ₀_pos (1 + k)).le
      have heq : δ₀ ^ (1 + k) * L_Q = (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim := by
        dsimp [L_Q]; field_simp [(pow_pos δ₀_pos (1 + k)).ne']
      linarith
    have hpointwise : ∀ d ∈ Finset.Icc 1 N,
        sigmaWeight N spec.Vs d * ((a_sieve s - 3 * ε / 4) * ThetaTerm N d - prop1RemSum N d) ≤
        sigmaWeight N spec.Vs d * siftCount N d ((dBar N d) ^ (1 / s)) := by
      intro d hd
      by_cases hw : sigmaWeight N spec.Vs d = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
        obtain ⟨hd1, hdcop, _, _, _, _⟩ := sigmaWeight_support hN2 spec.Vs hVpos hw
        have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
        have hW_le_dBar : Wlevel k N ≤ dBar N d := dBar_ge_W hN2 spec hw
        have hdBar_gt1 : 1 < dBar N d :=
          lt_of_lt_of_le (by unfold Wlevel; exact Real.one_lt_rpow hNgt1 (pow_pos δ₀_pos _)) hW_le_dBar
        have hdBar_leN : dBar N d ≤ (N : ℝ) := by
          unfold dBar
          exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
        have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
        have hlogdBar_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤
            Real.log (dBar N d) :=
          hlogW_ge.trans (Real.log_le_log (Wlevel_pos k hN1) hW_le_dBar)
        set Δ_d : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (dBar N d)
        have hΔd_nn : 0 ≤ Δ_d := div_nonneg (Real.log_nonneg hCQ_ge1) hlogdBar_pos.le
        have hΔd_lt : Δ_d < Δ_lim := by
          dsimp [Δ_d]; rw [div_lt_iff₀ hlogdBar_pos]
          have h1 := mul_le_mul_of_nonneg_left hlogdBar_ge hΔlim.le
          rw [mul_div_cancel₀ _ hΔlim.ne'] at h1
          linarith
        have hΔd_2 : Δ_d ≤ (s - 2) / (2 * s) := hΔd_lt.le.trans (min_le_left _ _)
        have hΔd_c : Δ_d < δ_c / (2 * s) := lt_of_lt_of_le hΔd_lt (min_le_right _ _)
        set s_eff : ℝ := s * (1 - Δ_d)
        have hseff_ge2 : 2 ≤ s_eff := by
          dsimp [s_eff]
          have h1 : s * Δ_d ≤ (s - 2) / 2 := by
            have := mul_le_mul_of_nonneg_left hΔd_2 (by linarith : 0 ≤ s)
            have heq : s * ((s - 2) / (2 * s)) = (s - 2) / 2 := by field_simp [(show s ≠ 0 by linarith)]
            linarith
          linarith
        have hz_lo : (N : ℝ) ^ α_z ≤ (dBar N d) ^ (1 / s) := by
          calc (N : ℝ) ^ α_z = (Wlevel k N) ^ (1 / 10 : ℝ) := by
                unfold Wlevel α_z; rw [← Real.rpow_mul hNpos.le]; congr 1; ring
            _ ≤ (dBar N d) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (Wlevel_pos k hN1).le hW_le_dBar (by norm_num)
            _ ≤ (dBar N d) ^ (1 / s) :=
                Real.rpow_le_rpow_of_exponent_le hdBar_gt1.le (one_div_le_one_div_of_le (by linarith) hs10)
        have hz_hi : (dBar N d) ^ (1 / s) ≤ (N : ℝ) :=
          (Real.rpow_le_self_of_one_le hdBar_gt1.le (by rw [div_le_one (by linarith)]; linarith)).trans hdBar_leN
        have hV_err := abs_le.mp (hNV N d ((dBar N d) ^ (1 / s)) hN_V hd1 hdN hz_lo hz_hi)
        have hpw := siftCount_prop1_lower_d hN4 hd1 hdcop.symm hdBar_gt1 (by linarith) hεs0 hεs74
          hδV.le hseff_ge2 (hMert N d _) (by linarith [hV_err.1]) (by linarith [hV_err.2])
        dsimp only at hpw
        have ha_close : a_sieve s - ε / 4 ≤ a_sieve s_eff := by
          have hdist : dist s_eff s < δ_c := by
            rw [Real.dist_eq, show s_eff - s = -(s * Δ_d) by dsimp [s_eff]; ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hΔd_nn)]
            have := mul_lt_mul_of_pos_left hΔd_c (by linarith : 0 < s)
            have heq : s * (δ_c / (2 * s)) = δ_c / 2 := by field_simp [(show s ≠ 0 by linarith)]
            linarith
          have h1 := hδc hdist
          rw [Real.dist_eq] at h1
          linarith [(abs_le.mp h1.le).1]
        have hrat_ge1 : 1 ≤ s / s_eff := (one_le_div (by linarith)).mpr (by dsimp [s_eff]; nlinarith)
        have ha_eff_nn : 0 ≤ a_sieve s_eff := BjsBridge.u_f_nonneg _
        have ha_s_le10 : a_sieve s ≤ 10 := (BjsBridge.u_f_le_self hs1).trans hs10
        have hcoeff_ge : a_sieve s - 3 * ε / 4 ≤
            (1 - δ_V) * ((s / s_eff) * a_sieve s_eff) -
              (1 + δ_V) * (ε_s * SieveDirect.bjsLyapBound * (s / 2)) := by
          have ha_nn : 0 ≤ a_sieve s := BjsBridge.u_f_nonneg _
          have h1 : a_sieve s_eff ≤ (s / s_eff) * a_sieve s_eff := by
            simpa using mul_le_mul_of_nonneg_right hrat_ge1 ha_eff_nn
          have h2 : (1 - δ_V) * (a_sieve s - ε / 4) ≤ (1 - δ_V) * ((s / s_eff) * a_sieve s_eff) :=
            mul_le_mul_of_nonneg_left (ha_close.trans h1) (by linarith)
          have h3 : δ_V * a_sieve s ≤ (ε / 120) * 10 := by
            nlinarith only [hδV_ε, ha_s_le10, ha_nn, hδV]
          have h4 : 0 ≤ δ_V * (ε / 4) := by positivity
          linarith only [h2, h3, h4, hbjs_term, hε]
        have hcomb := mul_le_mul_of_nonneg_right hcoeff_ge (ThetaTerm_nonneg hN2 spec hw)
        linarith only [hpw, hcomb]
    have hsum_ge : (a_sieve s - 3 * ε / 4) * Theta N spec.Vs -
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d ≤
        Phi N spec.Vs s := by
      calc (a_sieve s - 3 * ε / 4) * Theta N spec.Vs -
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d
          = (a_sieve s - 3 * ε / 4) * (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * ThetaTerm N d) -
              ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d * prop1RemSum N d := by
            rw [Theta_eq_sum_ThetaTerm]
        _ = ∑ d ∈ Finset.Icc 1 N,
              sigmaWeight N spec.Vs d * ((a_sieve s - 3 * ε / 4) * ThetaTerm N d - prop1RemSum N d) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ Phi N spec.Vs s := Finset.sum_le_sum hpointwise
    have hrem_tot := hNrem N hN_rem spec
    linarith

end Chen1978
