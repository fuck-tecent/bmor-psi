import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV

open scoped BigOperators Classical
open Finset

namespace Chen1978

/-!
# Core Definitions for Chen (1978) / Wu (2004) Double Sieve

Fixes `δ₀ = 1 / 10000`, defines the Goldbach candidate set `candSet`, the
sifting function `siftCount`, the well-factorable interval-convolution class
`FactorSpec k N` (`𝒰_k(N)` in Wu 2004 §3), the weighted sums `Phi` and `Theta`,
and the double-sieve improvement functions `H_kN`, `h_kN`, `H_k`, `h_k`, `H`, `h`.
-/

/-- Fixed level-loss parameter `δ₀ = 1 / 10000`. -/
noncomputable def δ₀ : ℝ := 1 / 10000

lemma δ₀_pos : 0 < δ₀ := by unfold δ₀; norm_num
lemma δ₀_lt_tenth : δ₀ < 1 / 10 := by unfold δ₀; norm_num

/-- Level of distribution `Q(N) = N^{1/2 - δ₀}`. -/
noncomputable def Qlevel (N : ℕ) : ℝ := (N : ℝ) ^ ((1 / 2 : ℝ) - δ₀)

/-- Lower prime cutoff `W_k(N) = N^{δ₀^{1 + k}}`. -/
noncomputable def Wlevel (k N : ℕ) : ℝ := (N : ℝ) ^ (δ₀ ^ (1 + k))

/-- Multiplicative grid step `Δ(N) = 1 + 1 / (log N)^4`. -/
noncomputable def Δgrid (N : ℕ) : ℝ := 1 + 1 / (Real.log (N : ℝ)) ^ 4

/-- Residual level `d̄ = Q(N) / d`. -/
noncomputable def dBar (N d : ℕ) : ℝ := Qlevel N / (d : ℝ)

/-- Normalized linear-sieve upper function `A(s) = s F(s) / (2 e^γ) = u_F s`. -/
noncomputable def A_sieve (s : ℝ) : ℝ := BjsBridge.u_F s

/-- Normalized linear-sieve lower function `a(s) = s f(s) / (2 e^γ) = u_f s`. -/
noncomputable def a_sieve (s : ℝ) : ℝ := BjsBridge.u_f s

/-- Shifted Goldbach candidates `{N - p : 2 ≤ p ≤ N - 2, p prime, p ∤ N}`. -/
noncomputable def candSet (N : ℕ) : Finset ℕ := ChenCore.shiftedCand N 1 0

/-- Sifting function `S(𝒜_d; 𝒫(dN), z)` counted on `candSet N`. -/
noncomputable def siftCount (N d : ℕ) (z : ℝ) : ℝ :=
  BuchstabSwitching.sieveCount ((candSet N).filter (fun m => d ∣ m))
    (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N d z)

/-- Primes `p ∈ [lo, hi)` with `2 < p`, `p ≤ N`, and `¬ p ∣ N`. -/
noncomputable def primeBand (N : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)

/-- Recursive Dirichlet convolution `π_{[V₁/Δ, V₁)} * ⋯ * π_{[Vᵢ/Δ, Vᵢ)}` evaluated at `d`. -/
noncomputable def sigmaWeight (N : ℕ) : List ℝ → ℕ → ℝ
  | [], d => if d = 1 then 1 else 0
  | V :: rest, d =>
      ∑ p ∈ primeBand N (V / Δgrid N) V,
        if p ∣ d then sigmaWeight N rest (d / p) else 0

/-- Specification of an element `σ ∈ 𝒰_k(N)` for Bombieri–Vinogradov double sieve
(length `≤ k`, descending sorted cutoffs `≥ W_k(N)`, and total product `V * W_k(N) ≤ Q(N)`). -/
structure FactorSpec (k N : ℕ) where
  Vs : List ℝ
  len_le : Vs.length ≤ k
  sorted_ge : Vs.Pairwise (· ≥ ·)
  ge_W : ∀ V ∈ Vs, Wlevel k N ≤ V
  prod_mul_W_le : Vs ≠ [] → Vs.prod * Wlevel k N ≤ Qlevel N

/-- The trivial specification `Vs = []` (`σ = 1_{{1}}`), valid for all `k, N`. -/
def FactorSpec.empty (k N : ℕ) : FactorSpec k N where
  Vs := []
  len_le := Nat.zero_le k
  sorted_ge := List.Pairwise.nil
  ge_W := by intro _ h; cases h
  prod_mul_W_le := by intro h; exact absurd rfl h

/-- Lift `𝒰_k(N) ⊆ 𝒰_{k+1}(N)` when `1 ≤ N` (since `W_{k+1}(N) ≤ W_k(N)`). -/
def FactorSpec.lift {k N : ℕ} (hN : 1 ≤ N) (spec : FactorSpec k N) : FactorSpec (k + 1) N where
  Vs := spec.Vs
  len_le := spec.len_le.trans (Nat.le_succ k)
  sorted_ge := spec.sorted_ge
  ge_W := fun V hV => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hδ0 : 0 ≤ δ₀ := δ₀_pos.le
    have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
    have hexp : δ₀ ^ (1 + (k + 1)) ≤ δ₀ ^ (1 + k) := by
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hδ0 _) hδ1
    exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans (spec.ge_W V hV)
  prod_mul_W_le := fun hne => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hδ0 : 0 ≤ δ₀ := δ₀_pos.le
    have hδ1 : δ₀ ≤ 1 := by unfold δ₀; norm_num
    have hexp : δ₀ ^ (1 + (k + 1)) ≤ δ₀ ^ (1 + k) := by
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hδ0 _) hδ1
    have hWle : Wlevel (k + 1) N ≤ Wlevel k N := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have hprod_nn : 0 ≤ spec.Vs.prod :=
      List.prod_nonneg fun x hx => (Real.rpow_nonneg (by positivity) _).trans (spec.ge_W x hx)
    exact (mul_le_mul_of_nonneg_left hWle hprod_nn).trans (spec.prod_mul_W_le hne)

/-- Weighted double-sieve count `Φ(N, σ, s)` (Wu 2004 §3). -/
noncomputable def Phi (N : ℕ) (Vs : List ℝ) (s : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, sigmaWeight N Vs d * siftCount N d ((dBar N d) ^ (1 / s))

/-- Weighted main-term scale `Θ(N, σ)` (Wu 2004 §3). -/
noncomputable def Theta (N : ℕ) (Vs : List ℝ) : ℝ :=
  4 * ChenCore.li2 (N : ℝ) *
    ∑ d ∈ Finset.Icc 1 N,
      sigmaWeight N Vs d * ChenCore.singularFactor N d /
        ((d.totient : ℝ) * Real.log (dBar N d))

/-- Finite-threshold upper improvement `H_{k, N₀}(s)` (Wu 2004 §3). -/
noncomputable def H_kN (k N₀ : ℕ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, N₀ ≤ N ∧ Even N ∧ ∃ spec : FactorSpec k N,
    0 < Theta N spec.Vs ∧ r = A_sieve s - Phi N spec.Vs s / Theta N spec.Vs }

/-- Finite-threshold lower improvement `h_{k, N₀}(s)` (Wu 2004 §3). -/
noncomputable def h_kN (k N₀ : ℕ) (s : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ N : ℕ, N₀ ≤ N ∧ Even N ∧ ∃ spec : FactorSpec k N,
    0 < Theta N spec.Vs ∧ r = Phi N spec.Vs s / Theta N spec.Vs - a_sieve s }

/-- Asymptotic level-`k` upper improvement `H_k(s) = lim_{N₀ → ∞} H_{k, N₀}(s)`. -/
noncomputable def H_k (k : ℕ) (s : ℝ) : ℝ :=
  sSup (Set.range (fun N₀ : ℕ => H_kN k N₀ s))

/-- Asymptotic level-`k` lower improvement `h_k(s) = lim_{N₀ → ∞} h_{k, N₀}(s)`. -/
noncomputable def h_k (k : ℕ) (s : ℝ) : ℝ :=
  sSup (Set.range (fun N₀ : ℕ => h_kN k N₀ s))

/-- Limiting double-sieve upper improvement `H(s) = lim_{k → ∞} H_k(s)`. -/
noncomputable def H_lim (s : ℝ) : ℝ :=
  sInf (Set.range (fun k : ℕ => H_k k s))

/-- Limiting double-sieve lower improvement `h(s) = lim_{k → ∞} h_k(s)`. -/
noncomputable def h_lim (s : ℝ) : ℝ :=
  sInf (Set.range (fun k : ℕ => h_k k s))

/-! ### Basic Properties of `Qlevel`, `Wlevel`, `Δgrid`, `siftCount`, and `sigmaWeight` -/

lemma Qlevel_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Qlevel N := by
  unfold Qlevel
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _

lemma Qlevel_le_self {N : ℕ} (hN : 1 ≤ N) : Qlevel N ≤ (N : ℝ) := by
  unfold Qlevel δ₀
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) - 1 / 10000 ≤ 1)

lemma Wlevel_pos (k : ℕ) {N : ℕ} (hN : 1 ≤ N) : 0 < Wlevel k N := by
  unfold Wlevel
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _

lemma Wlevel_ge_one (k : ℕ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Wlevel k N := by
  unfold Wlevel
  exact Real.one_le_rpow (by exact_mod_cast hN) (pow_nonneg δ₀_pos.le _)

lemma Δgrid_gt_one {N : ℕ} (hN : 2 ≤ N) : 1 < Δgrid N := by
  unfold Δgrid
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hpos : 0 < 1 / (Real.log (N : ℝ)) ^ 4 := by positivity
  linarith

lemma Δgrid_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Δgrid N := by
  linarith [Δgrid_gt_one hN]

lemma siftCount_nonneg (N d : ℕ) (z : ℝ) : 0 ≤ siftCount N d z := by
  unfold siftCount BuchstabSwitching.sieveCount
  exact Finset.sum_nonneg fun _ _ => zero_le_one

lemma siftCount_antitone_z (N d : ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    siftCount N d z₂ ≤ siftCount N d z₁ := by
  unfold siftCount BuchstabSwitching.sieveCount
  have hsub : ChenCore.siftPrimes N d z₁ ⊆ ChenCore.siftPrimes N d z₂ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hr, hpr, hp2, hnd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpr, hp2, hnd⟩
    exact lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.ceil_mono hz)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
  exact Finset.mem_filter.mpr ⟨hm1, fun p hp => hm2 p (hsub hp)⟩

lemma sigmaWeight_nonneg (N : ℕ) (Vs : List ℝ) (d : ℕ) : 0 ≤ sigmaWeight N Vs d := by
  induction Vs generalizing d with
  | nil =>
    simp only [sigmaWeight]
    split_ifs <;> norm_num
  | cons V rest ih =>
    simp only [sigmaWeight]
    exact Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact ih _
      · exact le_rfl

lemma sigmaWeight_zero_of_zero (N : ℕ) (Vs : List ℝ) : sigmaWeight N Vs 0 = 0 := by
  induction Vs with
  | nil => simp [sigmaWeight]
  | cons V rest ih =>
    simp only [sigmaWeight]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Nat.zero_div, ih]

/-- Support properties of `sigmaWeight N Vs d`: bounds on `d`, coprimality with `N`,
and oddness. -/
lemma sigmaWeight_support {N : ℕ} (hN : 2 ≤ N) (Vs : List ℝ) (hVpos : ∀ V ∈ Vs, 0 < V)
    {d : ℕ} (hd : sigmaWeight N Vs d ≠ 0) :
    1 ≤ d ∧
    Nat.Coprime d N ∧
    Odd d ∧
    Vs.prod / (Δgrid N) ^ Vs.length ≤ (d : ℝ) ∧
    (d : ℝ) ≤ Vs.prod ∧
    (∀ p ∈ d.primeFactors, ∃ V ∈ Vs, V / Δgrid N ≤ (p : ℝ) ∧ (p : ℝ) < V) := by
  induction Vs generalizing d with
  | nil =>
    simp only [sigmaWeight] at hd
    have hd1 : d = 1 := by by_contra hne; simp [hne] at hd
    subst hd1
    refine ⟨le_rfl, Nat.coprime_one_left N, odd_one, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  | cons V rest ih =>
    simp only [sigmaWeight] at hd
    obtain ⟨p, hpBand, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hpdvd : p ∣ d := by by_contra hnd; simp [hnd] at hpne
    simp only [hpdvd, ↓reduceIte] at hpne
    rcases Finset.mem_filter.mp hpBand with ⟨_, hpPrime, hp2, hpndvdN, hplo, hphi⟩
    have hrest_pos : ∀ W ∈ rest, 0 < W := fun W hW => hVpos W (List.mem_cons_of_mem V hW)
    obtain ⟨hq1, hqcop, hqodd, hqlo, hqhi, hqpf⟩ := ih hrest_pos hpne
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpdvd
    have hp_pos : 0 < p := hpPrime.pos
    have hΔpos : 0 < Δgrid N := Δgrid_pos hN
    have hV_pos : 0 < V := hVpos V List.mem_cons_self
    have hrest_prod_pos : 0 < rest.prod := List.prod_pos hrest_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hd_eq]; exact Nat.mul_pos hp_pos hq1
    · rw [← hd_eq]
      exact (hpPrime.coprime_iff_not_dvd.mpr hpndvdN).mul_left hqcop
    · rw [← hd_eq]
      exact (hpPrime.odd_of_ne_two (by omega)).mul hqodd
    · rw [← hd_eq, Nat.cast_mul, List.prod_cons, List.length_cons, pow_succ',
        show V * rest.prod / (Δgrid N * Δgrid N ^ rest.length) =
          (V / Δgrid N) * (rest.prod / Δgrid N ^ rest.length) by ring]
      exact mul_le_mul hplo hqlo (by positivity) (by positivity)
    · rw [← hd_eq, Nat.cast_mul, List.prod_cons]
      exact mul_le_mul hphi.le hqhi (Nat.cast_nonneg _) hV_pos.le
    · intro r hr
      rw [← hd_eq, Nat.primeFactors_mul hp_pos.ne' (by omega : d / p ≠ 0), Finset.mem_union] at hr
      rcases hr with hrp | hrq
      · rw [hpPrime.primeFactors, Finset.mem_singleton] at hrp
        subst hrp
        exact ⟨V, List.mem_cons_self, hplo, hphi⟩
      · obtain ⟨W, hW, hWlo, hWhi⟩ := hqpf r hrq
        exact ⟨W, List.mem_cons_of_mem V hW, hWlo, hWhi⟩

/-- Convolution unfolding for `sigmaWeight N (V :: rest)` summed over `1 ≤ d ≤ N`,
assuming `V * rest.prod ≤ N`. -/
lemma sum_sigmaWeight_cons {N : ℕ} (hN : 2 ≤ N) {V : ℝ} {rest : List ℝ}
    (hV : 0 < V) (hrest : ∀ W ∈ rest, 0 < W) (hprod : V * rest.prod ≤ (N : ℝ))
    (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N (V :: rest) d * f d =
      ∑ p ∈ primeBand N (V / Δgrid N) V,
        ∑ q ∈ Finset.Icc 1 N, sigmaWeight N rest q * f (p * q) := by
  simp only [sigmaWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hp_pos : 0 < p := hpPrime.pos
  have hphi : (p : ℝ) < V := (Finset.mem_filter.mp hp).2.2.2.2.2
  have hLHS : ∑ d ∈ Finset.Icc 1 N, (if p ∣ d then sigmaWeight N rest (d / p) else 0) * f d =
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => p ∣ d), sigmaWeight N rest (d / p) * f d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [hLHS]
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => p * q) ?_ ?_ ?_ ?_
  · intro q hq hqne
    have hw : sigmaWeight N rest q ≠ 0 := fun h0 => hqne (by simp [h0])
    obtain ⟨hq1, _, _, _, hqhi, _⟩ := sigmaWeight_support hN rest hrest hw
    have hpq_le : ((p * q : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hphi.le hqhi (Nat.cast_nonneg _) hV.le).trans hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_pos hq1, by exact_mod_cast hpq_le⟩,
      dvd_mul_right p q⟩
  · intro q₁ _ _ q₂ _ _ heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos heq
  · intro d hd hne
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hpdvd⟩
    have hdN : d ≤ N := (Finset.mem_Icc.mp hdIcc).2
    have hq_le : d / p ≤ N := (Nat.div_le_self d p).trans hdN
    have hw : sigmaWeight N rest (d / p) ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨hq1, _, _, _, _, _⟩ := sigmaWeight_support hN rest hrest hw
    refine ⟨d / p, Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, ?_, Nat.mul_div_cancel' hpdvd⟩
    rw [Nat.mul_div_cancel' hpdvd]
    exact hne
  · intro q _ _
    rw [Nat.mul_div_cancel_left q hp_pos]

/-- `sigmaWeight` is invariant under permuting the list `Vs` of interval cutoffs. -/
lemma sigmaWeight_perm {N : ℕ} {Vs₁ Vs₂ : List ℝ} (hperm : Vs₁.Perm Vs₂) (d : ℕ) :
    sigmaWeight N Vs₁ d = sigmaWeight N Vs₂ d := by
  induction hperm generalizing d with
  | nil => rfl
  | cons V _ ih =>
    simp only [sigmaWeight]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> [exact ih _; rfl]
  | swap V₁ V₂ l =>
    simp only [sigmaWeight]
    have h1 : ∀ d', (∑ p ∈ primeBand N (V₂ / Δgrid N) V₂,
        if p ∣ d' then ∑ q ∈ primeBand N (V₁ / Δgrid N) V₁,
          if q ∣ d' / p then sigmaWeight N l (d' / p / q) else 0 else 0) =
        ∑ p ∈ primeBand N (V₂ / Δgrid N) V₂, ∑ q ∈ primeBand N (V₁ / Δgrid N) V₁,
          if p * q ∣ d' then sigmaWeight N l (d' / (p * q)) else 0 := by
      intro d'
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
      by_cases hpd : p ∣ d'
      · simp only [hpd, ↓reduceIte]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hiff : q ∣ d' / p ↔ p * q ∣ d' := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have := congrArg (p * ·) hk
            rw [Nat.mul_div_cancel' hpd] at this
            linarith
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp0]
        rw [Nat.div_div_eq_div_mul]
        by_cases hq : q ∣ d' / p
        · simp [hq, hiff.mp hq]
        · simp [hq, mt hiff.mpr hq]
      · simp only [hpd, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        have hnd : ¬ p * q ∣ d' := fun h => hpd (dvd_trans (dvd_mul_right p q) h)
        simp [hnd]
    have h2 : ∀ d', (∑ q ∈ primeBand N (V₁ / Δgrid N) V₁,
        if q ∣ d' then ∑ p ∈ primeBand N (V₂ / Δgrid N) V₂,
          if p ∣ d' / q then sigmaWeight N l (d' / q / p) else 0 else 0) =
        ∑ q ∈ primeBand N (V₁ / Δgrid N) V₁, ∑ p ∈ primeBand N (V₂ / Δgrid N) V₂,
          if q * p ∣ d' then sigmaWeight N l (d' / (q * p)) else 0 := by
      intro d'
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq0 : 0 < q := (Finset.mem_filter.mp hq).2.1.pos
      by_cases hqd : q ∣ d'
      · simp only [hqd, ↓reduceIte]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hiff : p ∣ d' / q ↔ q * p ∣ d' := by
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have := congrArg (q * ·) hk
            rw [Nat.mul_div_cancel' hqd] at this
            linarith
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hq0]
        rw [Nat.div_div_eq_div_mul]
        by_cases hp : p ∣ d' / q
        · simp [hp, hiff.mp hp]
        · simp [hp, mt hiff.mpr hp]
      · simp only [hqd, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        have hnd : ¬ q * p ∣ d' := fun h => hqd (dvd_trans (dvd_mul_right q p) h)
        simp [hnd]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ d).trans (ih₂ d)

/-- Product of all elements in `spec.Vs` is bounded by `Qlevel N` (in fact `≤ Qlevel N / Wlevel k N`
when `Vs` is nonempty). -/
lemma FactorSpec.prod_le_Q {k N : ℕ} (hN : 1 ≤ N) (spec : FactorSpec k N) :
    spec.Vs.prod ≤ Qlevel N := by
  by_cases hne : spec.Vs = []
  · rw [hne, List.prod_nil]
    unfold Qlevel δ₀
    exact Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  · have hprod_nn : 0 ≤ spec.Vs.prod :=
      List.prod_nonneg fun x hx => (Wlevel_pos k hN).le.trans (spec.ge_W x hx)
    have hW1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN
    calc spec.Vs.prod = spec.Vs.prod * 1 := (mul_one _).symm
      _ ≤ spec.Vs.prod * Wlevel k N := mul_le_mul_of_nonneg_left hW1 hprod_nn
      _ ≤ Qlevel N := spec.prod_mul_W_le hne

/-- For any nonempty `spec : FactorSpec k N`, `spec.Vs.prod * Wlevel k N ≤ Qlevel N`. -/
lemma FactorSpec.prod_mul_W_le_Q {k N : ℕ} (_hN : 1 ≤ N) (spec : FactorSpec k N)
    (hne : spec.Vs ≠ []) :
    spec.Vs.prod * Wlevel k N ≤ Qlevel N :=
  spec.prod_mul_W_le hne

/-- For every `d` in the support of `sigmaWeight N spec.Vs`, `Wlevel k N ≤ dBar N d` (when `N ≥ 2`). -/
lemma dBar_ge_W {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N) {d : ℕ}
    (hd : sigmaWeight N spec.Vs d ≠ 0) :
    Wlevel k N ≤ dBar N d := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  obtain ⟨hd1, _, _, _, hd_le, _⟩ := sigmaWeight_support hN spec.Vs hVpos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  unfold dBar
  rw [le_div_iff₀ hd_pos]
  by_cases hne : spec.Vs = []
  · simp only [hne, List.prod_nil] at hd_le
    have h1 : Wlevel k N * (d : ℝ) ≤ Wlevel k N := by nlinarith [Wlevel_pos k hN1]
    have h2 : Wlevel k N ≤ Qlevel N := by
      unfold Wlevel Qlevel
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
      have hδ : δ₀ ^ (1 + k) ≤ δ₀ := by
        rw [pow_add, pow_one]
        exact mul_le_of_le_one_right δ₀_pos.le (pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num))
      unfold δ₀ at *; linarith
    exact h1.trans h2
  · calc Wlevel k N * (d : ℝ)
        ≤ Wlevel k N * spec.Vs.prod := mul_le_mul_of_nonneg_left hd_le (Wlevel_pos k hN1).le
      _ = spec.Vs.prod * Wlevel k N := mul_comm _ _
      _ ≤ Qlevel N := spec.prod_mul_W_le_Q hN1 hne

/-- `Theta N []` is strictly positive for all `N ≥ 4`. -/
lemma Theta_empty_pos {N : ℕ} (hN : 4 ≤ N) : 0 < Theta N [] := by
  unfold Theta
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hli : 0 < ChenCore.li2 (N : ℝ) := by
    rw [PrimeBV.li2_eq_integral hN2.le]
    refine intervalIntegral.integral_pos hN2 (PrimeBV.continuousOn_inv_log (by norm_num))
      (fun u hu => inv_nonneg.mpr (Real.log_nonneg (by linarith [hu.1])))
      ⟨3, ⟨by norm_num, by exact_mod_cast (by omega : 3 ≤ N)⟩,
        inv_pos.mpr (Real.log_pos (by norm_num))⟩
  have hsum : ∑ d ∈ Finset.Icc 1 N,
      sigmaWeight N [] d * ChenCore.singularFactor N d /
        ((d.totient : ℝ) * Real.log (dBar N d)) =
      ChenCore.singularFactor N 1 / Real.log (Qlevel N) := by
    rw [Finset.sum_eq_single 1]
    · simp [sigmaWeight, dBar]
    · intro d _ hd1; simp [sigmaWeight, hd1]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) h1
  rw [hsum]
  have hQ1 : 1 < Qlevel N := by
    unfold Qlevel δ₀
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
  have hlogQ : 0 < Real.log (Qlevel N) := Real.log_pos hQ1
  have hsf : 0 < ChenCore.singularFactor N 1 := ChenCore.singularFactor_pos N 1
  positivity

end Chen1978
