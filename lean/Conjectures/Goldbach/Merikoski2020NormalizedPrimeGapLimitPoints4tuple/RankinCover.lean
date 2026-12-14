import Mathlib
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.GrhConv
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.WAsymp

open Finset BigOperators

namespace Merikoski4

/-!
Rankin `W'`-covering construction avoiding 4 blocks of `m` primes each:
- `card_smoothSet_le_rankin`: Rankin upper bound on `z_1`-smooth integers `≤ Hmax`.
- `greedy_sieve_exists`: greedy congruence selection over primes `p ∈ (z_0, z_1]` avoiding `H`,
  shrinking remaining rough survivors by `∏_{z_0 < p ≤ z_1} (1 - 1 / (2 p))`.
- `crt_prime_set`: Chinese Remainder Theorem over any finite set of primes with prescribed residue
  classes.
- `exists_rankin_four_block_cover`: full 4-block prime tuple + `W' = primorial D * W_bad` + `v0`
  construction for all sufficiently large `X`.
-/

/-- Rankin's trick upper bound on `(smoothSet S N).card` for `S` a set of primes `≤ Zmax`. -/
lemma card_smoothSet_le_rankin {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {Zmax N : ℕ} (hZmax : 4 ≤ Zmax) (hN : 1 ≤ N) (hS_le : ∀ p ∈ S, p ≤ Zmax)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / (4 * Real.log (Zmax : ℝ))) :
    ((smoothSet S N).card : ℝ) ≤
      (N : ℝ) ^ (1 - δ) * eulerInv S * Real.exp (6 * δ * (Real.log (Zmax : ℝ) + 6)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hZmaxR : (4 : ℝ) ≤ (Zmax : ℝ) := by exact_mod_cast hZmax
  have hlogZmax : 0 < Real.log (Zmax : ℝ) := Real.log_pos (by linarith)
  have hδ1 : δ < 1 := by
    have hlog4 : (1 : ℝ) ≤ Real.log (Zmax : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_two_gt_d9]
      exact h1.trans (Real.log_le_log (by norm_num) hZmaxR)
    have h1 : 1 / (4 * Real.log (Zmax : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h1mδ : 0 < 1 - δ := by linarith
  -- Pointwise: `1 ≤ (N / m)^(1 - δ) = N^(1 - δ) * m^(-(1 - δ))`
  have hstep1 : ((smoothSet S N).card : ℝ) ≤
      (N : ℝ) ^ (1 - δ) * ∑ m ∈ smoothSet S N, ((m : ℝ) ^ (-(1 - δ))) := by
    rw [Finset.mul_sum]
    have hcard : ((smoothSet S N).card : ℝ) = ∑ _m ∈ smoothSet S N, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmI.1
    have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmI.2
    have hpow : (m : ℝ) ^ (1 - δ) ≤ (N : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow hmpos.le hle h1mδ.le
    have hm_rpow : (m : ℝ) ^ (1 - δ) * (m : ℝ) ^ (-(1 - δ)) = 1 := by
      rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hmpos.le (-(1 - δ)))
    linarith
  -- Inject `smoothSet S N` into `Box = Fintype.piFinset (fun _ : S => range (N + 1))`
  set Box := Fintype.piFinset (fun _ : S => Finset.range (N + 1))
  let f : (S → ℕ) → ℕ := fun e => ∏ p : S, (p : ℕ) ^ (e p)
  have himg : smoothSet S N ⊆ Box.image f := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hI, hpf⟩
    rcases Finset.mem_Icc.mp hI with ⟨hm1, hmN⟩
    refine Finset.mem_image.mpr ⟨fun p => m.factorization p.1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]; intro p; rw [Finset.mem_range]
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
  have hsum_le : (∑ m ∈ smoothSet S N, ((m : ℝ) ^ (-(1 - δ)))) ≤
      ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-(1 - δ))) ^ k := by
    rw [← sum_smooth_pow_eq_prod hS N (1 - δ)]
    calc ∑ m ∈ smoothSet S N, ((m : ℝ) ^ (-(1 - δ)))
        ≤ ∑ m ∈ Box.image f, ((m : ℝ) ^ (-(1 - δ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ e ∈ Box, (((f e : ℕ) : ℝ) ^ (-(1 - δ))) :=
          Finset.sum_image (fun e1 _ e2 _ h => prod_prime_pow_injective hS h)
  -- Bound the product over `p ∈ S` by `eulerInv S * exp (6 δ (log Zmax + 6))`
  have hprod_bound : (∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-(1 - δ))) ^ k) ≤
      eulerInv S * Real.exp (6 * δ * (Real.log (Zmax : ℝ) + 6)) := by
    have hper : ∀ p ∈ S,
        (∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (-(1 - δ))) ^ k) ≤
          (1 - 1 / (p : ℝ))⁻¹ * Real.exp (6 * δ * (Real.log (p : ℝ) / (p : ℝ))) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (Zmax : ℝ) :=
        Real.log_le_log hppos (by exact_mod_cast hS_le p hp)
      have ht_le : δ * Real.log (p : ℝ) ≤ 1 / 4 := by
        calc δ * Real.log (p : ℝ) ≤ (1 / (4 * Real.log (Zmax : ℝ))) * Real.log (Zmax : ℝ) :=
              mul_le_mul hδ_le hlogp_le hlogp_nn (by positivity)
          _ = 1 / 4 := by field_simp [hlogZmax.ne']
      have hpsig : (p : ℝ) ^ δ = Real.exp (δ * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hppos, mul_comm]
      have hpsig_le : (p : ℝ) ^ δ ≤ 4 / 3 := by
        rw [hpsig]
        have h1 : Real.exp (δ * Real.log (p : ℝ)) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr ht_le
        have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
          have h3 := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num : |(1 / 4 : ℝ)| ≤ 1) (n := 4) (by norm_num)
          simp [Finset.sum_range_succ, Nat.factorial] at h3
          rw [abs_le] at h3; linarith
        linarith
      have hpsig_sub : (p : ℝ) ^ δ - 1 ≤ 2 * δ * Real.log (p : ℝ) := by
        rw [hpsig]
        have ht0 : 0 ≤ δ * Real.log (p : ℝ) := mul_nonneg hδ0.le hlogp_nn
        have h1 := Real.exp_bound (x := δ * Real.log (p : ℝ)) (by rw [abs_of_nonneg ht0]; linarith) (n := 2) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hδ0.le, abs_of_nonneg hlogp_nn] at h1
        rw [abs_le] at h1; nlinarith
      have hr_eq : (p : ℝ) ^ (-(1 - δ)) = (p : ℝ) ^ δ / (p : ℝ) := by
        rw [show -(1 - δ) = δ + (-1) by ring, Real.rpow_add hppos, Real.rpow_neg_one, div_eq_mul_inv]
      have hr_lt : (p : ℝ) ^ (-(1 - δ)) < 1 := by
        rw [hr_eq, div_lt_one hppos]; linarith
      rw [geom_sum_eq (ne_of_lt hr_lt) (N + 1)]
      have hpos_r : 0 < 1 - (p : ℝ) ^ (-(1 - δ)) := by linarith
      have hgeom_le : (((p : ℝ) ^ (-(1 - δ))) ^ (N + 1) - 1) / ((p : ℝ) ^ (-(1 - δ)) - 1) ≤
          (1 - (p : ℝ) ^ (-(1 - δ)))⁻¹ := by
        have hrew : (((p : ℝ) ^ (-(1 - δ))) ^ (N + 1) - 1) / ((p : ℝ) ^ (-(1 - δ)) - 1) =
            (1 - ((p : ℝ) ^ (-(1 - δ))) ^ (N + 1)) / (1 - (p : ℝ) ^ (-(1 - δ))) := by
          rw [← neg_div_neg_eq]; ring
        rw [hrew, inv_eq_one_div]
        have hpow_nn : 0 ≤ ((p : ℝ) ^ (-(1 - δ))) ^ (N + 1) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hpos_r.le
      refine hgeom_le.trans ?_
      have hpos_p : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hratio : (1 - (p : ℝ) ^ (-(1 - δ)))⁻¹ / (1 - 1 / (p : ℝ))⁻¹ =
          1 + ((p : ℝ) ^ δ - 1) / ((p : ℝ) - (p : ℝ) ^ δ) := by
        rw [hr_eq, div_eq_mul_inv, inv_inv]
        have hden : (p : ℝ) - (p : ℝ) ^ δ ≠ 0 := by linarith
        field_simp [hppos.ne', hden, show 1 - (p : ℝ) ^ δ / (p : ℝ) ≠ 0 by
          rw [← hr_eq]; exact hpos_r.ne']
        ring
      have hstep_exp : (1 - (p : ℝ) ^ (-(1 - δ)))⁻¹ / (1 - 1 / (p : ℝ))⁻¹ ≤
          Real.exp (6 * δ * (Real.log (p : ℝ) / (p : ℝ))) := by
        rw [hratio]
        have hden_ge : (p : ℝ) / 3 ≤ (p : ℝ) - (p : ℝ) ^ δ := by linarith
        have hfrac : ((p : ℝ) ^ δ - 1) / ((p : ℝ) - (p : ℝ) ^ δ) ≤
            6 * δ * (Real.log (p : ℝ) / (p : ℝ)) := by
          have h1 : ((p : ℝ) ^ δ - 1) / ((p : ℝ) - (p : ℝ) ^ δ) ≤
              (2 * δ * Real.log (p : ℝ)) / ((p : ℝ) / 3) :=
            div_le_div₀ (by positivity) hpsig_sub (by positivity) hden_ge
          refine h1.trans_eq ?_
          field_simp [hppos.ne']; ring
        linarith [Real.add_one_le_exp (6 * δ * (Real.log (p : ℝ) / (p : ℝ)))]
      rwa [div_le_iff₀ (inv_pos.mpr hpos_p), mul_comm] at hstep_exp
    have hprod1 := TZPS.prod_le_prod_nonneg
      (fun p _ => Finset.sum_nonneg fun _ _ => pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) hper
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod1
    refine hprod1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (eulerInv_pos hS).le)
    rw [← Finset.mul_sum]
    have hsub_m : S ⊆ (Finset.Icc 1 Zmax).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hS p hp).one_le, hS_le p hp⟩, hS p hp⟩
    have hm1 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (Zmax : ℝ) + 6 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg _)).trans
        (sum_prime_log_div_le (by omega))
    exact mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hcomb := hstep1.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hprod_bound) (Real.rpow_nonneg hNpos.le _))
  linarith [hcomb, show (N : ℝ) ^ (1 - δ) * (eulerInv S * Real.exp (6 * δ * (Real.log (Zmax : ℝ) + 6))) =
    (N : ℝ) ^ (1 - δ) * eulerInv S * Real.exp (6 * δ * (Real.log (Zmax : ℝ) + 6)) by ring]

/-- Chinese Remainder Theorem over any finite set of primes `P` with prescribed residue function `a : ℕ → ℕ`. -/
lemma crt_prime_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℕ) :
    ∃ v : ℕ, v < ∏ p ∈ P, p ∧ ∀ p ∈ P, v % p = a p % p := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert q P hq ih =>
    have hqp : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨v1, _, hv1⟩ := ih hP'
    set M := ∏ p ∈ P, p
    have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP' p hp).pos
    have hcop : Nat.Coprime q M :=
      Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hqp (hP' p hp)).mpr fun h => hq (h ▸ hp)
    let res := Nat.chineseRemainder hcop (a q) v1
    have hqM_pos : 0 < q * M := Nat.mul_pos hqp.pos hM_pos
    refine ⟨res.val % (q * M), ?_, ?_⟩
    · rw [Finset.prod_insert hq]; exact Nat.mod_lt _ hqM_pos
    intro p hp
    have hmod_q : res.val % (q * M) ≡ a q [MOD q] :=
      ((Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_right q M)).trans res.property.1
    have hmod_M : res.val % (q * M) ≡ v1 [MOD M] :=
      ((Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_left M q)).trans res.property.2
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · exact hmod_q
    · exact ((hmod_M.of_dvd (Finset.dvd_prod_of_mem id hpP)) : res.val % (q * M) % p = v1 % p).trans (hv1 p hpP)

/-- Elementary modular inverse characterization: for `r < p`, `p ∣ r + x ↔ r = (p - x % p) % p`. -/
lemma dvd_add_iff_eq_neg_mod {p r x : ℕ} (hp : 0 < p) (hr : r < p) :
    p ∣ r + x ↔ r = (p - x % p) % p := by
  have hxm : x % p < p := Nat.mod_lt x hp
  have hmod : (r + x) % p = (r + x % p) % p := by rw [Nat.add_mod, Nat.add_mod r (x % p), Nat.mod_mod]
  constructor
  · intro hdvd
    have h0 : (r + x % p) % p = 0 := by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hdvd
    by_cases hx0 : x % p = 0
    · rw [hx0, Nat.sub_zero, Nat.mod_self]
      rw [hx0, add_zero, Nat.mod_eq_of_lt hr] at h0; exact h0
    · rw [Nat.mod_eq_of_lt (by omega : p - x % p < p)]
      have hdiv : p ∣ r + x % p := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨k, hk⟩ := hdiv
      have hk1 : k = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : k = 0 := by omega
          subst this; omega
        · have : 2 * p ≤ p * k := by nlinarith
          omega
      subst hk1; omega
  · intro hreq
    apply Nat.dvd_of_mod_eq_zero
    rw [hmod, hreq]
    by_cases hx0 : x % p = 0
    · rw [hx0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : p - x % p < p), Nat.sub_add_cancel (by omega : x % p ≤ p), Nat.mod_self]

/-- Single greedy step for a prime `p`: given a surviving set `U` and a forbidden set `H`
with `H.card < p`, pick a residue `r < p` avoiding `{t : ∃ h ∈ H, p ∣ r + h}` that eliminates
at least `(|U| - |{u ∈ U : ∃ h ∈ H, u % p = h % p}|) / p` elements of `U`. -/
lemma greedy_step_prime {p : ℕ} (hp : p.Prime) (U H : Finset ℕ) (hHp : H.card < p) :
    ∃ r : ℕ, r < p ∧ (∀ h ∈ H, ¬ (p ∣ r + h)) ∧
      ((U.filter (fun u => ¬ (p ∣ r + u))).card : ℝ) ≤
        ((U.card : ℝ) -
          (((U.filter (fun u => ∀ h ∈ H, u % p ≠ h % p)).card : ℝ) / (p : ℝ))) := by
  set Ugood := U.filter (fun u => ∀ h ∈ H, u % p ≠ h % p)
  set GoodR := (Finset.range p).filter (fun r => ∀ h ∈ H, ¬ (p ∣ r + h))
  have hGoodR_nonempty : GoodR.Nonempty := by
    set BadR := H.image (fun h => (p - h % p) % p)
    have hBad_card : BadR.card < p := (Finset.card_image_le).trans_lt hHp
    have hsub : BadR ⊆ Finset.range p := fun x hx => by
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    have hsdiff : ((Finset.range p) \ BadR).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := Finset.card_sdiff_of_subset hsub
      rw [hemp, Finset.card_empty, Finset.card_range] at hcard
      omega
    obtain ⟨r, hr⟩ := hsdiff
    rcases Finset.mem_sdiff.mp hr with ⟨hr_lt, hr_nbad⟩
    refine ⟨r, Finset.mem_filter.mpr ⟨hr_lt, fun h hh hdvd => hr_nbad ?_⟩⟩
    refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
    exact ((dvd_add_iff_eq_neg_mod hp.pos (Finset.mem_range.mp hr_lt)).mp hdvd).symm
  -- Every `u ∈ Ugood` is killed by its unique `r_u = (p - u % p) % p ∈ GoodR`.
  have hsum_kills : (∑ r ∈ GoodR, (Ugood.filter (fun u => p ∣ r + u)).card) = Ugood.card := by
    have h1 : ∀ r ∈ GoodR, (Ugood.filter (fun u => p ∣ r + u)).card =
        ∑ u ∈ Ugood, if p ∣ r + u then 1 else 0 := fun _ _ => by simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ u ∈ Ugood, (∑ r ∈ GoodR, if p ∣ r + u then 1 else 0) = 1 := by
      intro u hu
      set r0 := (p - u % p) % p
      have hr0_lt : r0 < p := Nat.mod_lt _ hp.pos
      have hr0_dvd : p ∣ r0 + u := (dvd_add_iff_eq_neg_mod hp.pos hr0_lt).mpr rfl
      have hr0_mem : r0 ∈ GoodR := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_lt, fun h hh hdvd => ?_⟩
        have hne := (Finset.mem_filter.mp hu).2 h hh
        have heq : (p - u % p) % p = (p - h % p) % p :=
          (dvd_add_iff_eq_neg_mod hp.pos hr0_lt).mp hdvd
        have hu' : u % p < p := Nat.mod_lt u hp.pos
        have hh' : h % p < p := Nat.mod_lt h hp.pos
        apply hne
        by_cases hu0 : u % p = 0 <;> by_cases hh0 : h % p = 0
        · omega
        · rw [hu0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : p - h % p < p)] at heq; omega
        · rw [hh0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : p - u % p < p)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega : p - u % p < p), Nat.mod_eq_of_lt (by omega : p - h % p < p)] at heq
          omega
      rw [Finset.sum_eq_single r0]
      · simp [hr0_dvd]
      · intro r hr hne
        have hrp : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hnd : ¬ (p ∣ r + u) := fun hdvd => hne ((dvd_add_iff_eq_neg_mod hp.pos hrp).mp hdvd)
        simp [hnd]
      · intro hnot; exact absurd hr0_mem hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one]
  -- Pigeonhole: there exists `r ∈ GoodR` with `kills(r) ≥ Ugood.card / GoodR.card ≥ Ugood.card / p`.
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image GoodR
    (fun r => (Ugood.filter (fun u => p ∣ r + u)).card) hGoodR_nonempty
  have hsum_le : Ugood.card ≤ GoodR.card * (Ugood.filter (fun u => p ∣ r + u)).card := by
    rw [← hsum_kills]
    calc ∑ x ∈ GoodR, (Ugood.filter (fun u => p ∣ x + u)).card
        ≤ ∑ _x ∈ GoodR, (Ugood.filter (fun u => p ∣ r + u)).card := Finset.sum_le_sum hr_max
      _ = GoodR.card * (Ugood.filter (fun u => p ∣ r + u)).card := by rw [Finset.sum_const, smul_eq_mul]
  have hGood_le : GoodR.card ≤ p := by
    simpa [Finset.card_range] using Finset.card_le_card (Finset.filter_subset _ (Finset.range p))
  have hkill_ge : (Ugood.card : ℝ) / (p : ℝ) ≤ ((Ugood.filter (fun u => p ∣ r + u)).card : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [div_le_iff₀ hp_pos]
    have h1 : (Ugood.card : ℝ) ≤ (GoodR.card : ℝ) * ((Ugood.filter (fun u => p ∣ r + u)).card : ℝ) := by
      exact_mod_cast hsum_le
    have h2 : (GoodR.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hGood_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (Ugood.filter (fun u => p ∣ r + u)).card]
  have hsurv_le : (U.filter (fun u => ¬ (p ∣ r + u))).card + (Ugood.filter (fun u => p ∣ r + u)).card ≤ U.card := by
    have hdisj : Disjoint (U.filter (fun u => ¬ (p ∣ r + u))) (Ugood.filter (fun u => p ∣ r + u)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  refine ⟨r, Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1, (Finset.mem_filter.mp hr_mem).2, ?_⟩
  have hcast : ((U.filter (fun u => ¬ (p ∣ r + u))).card : ℝ) +
      ((Ugood.filter (fun u => p ∣ r + u)).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hsurv_le
  linarith

/-- Iterated greedy sieve over a finite set of primes `P`: if every `u ∈ U` satisfies `u ≤ Hmax`
and every `p ∈ P` satisfies `H.card < p` and `H.card * (Hmax / p + 1) ≤ T / 2`, then there exists
an assignment `a : ℕ → ℕ` avoiding `H` such that the remaining survivors have cardinality
`≤ max T (U.card * ∏_{p ∈ P} (1 - 1 / (2 p)))`. -/
lemma greedy_sieve_finset (P U H : Finset ℕ) (Hmax : ℕ) (T : ℝ)
    (hP : ∀ p ∈ P, p.Prime)
    (hU_le : ∀ u ∈ U, u ≤ Hmax)
    (hHp : ∀ p ∈ P, H.card < p)
    (hT_nn : 0 ≤ T)
    (hOverlap : ∀ p ∈ P, ((H.card * (Hmax / p + 1) : ℕ) : ℝ) ≤ T / 2) :
    ∃ a : ℕ → ℕ, (∀ p ∈ P, ∀ h ∈ H, ¬ (p ∣ a p + h)) ∧
      ((U.filter (fun u => ∀ p ∈ P, ¬ (p ∣ a p + u))).card : ℝ) ≤
        max T ((U.card : ℝ) * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ)))) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun p hp => absurd hp (Finset.notMem_empty p), ?_⟩
    simp only [Finset.prod_empty, mul_one]
    have hfilt : U.filter (fun u => ∀ p ∈ (∅ : Finset ℕ), ¬ (p ∣ 0 + u)) = U := by ext u; simp
    simpa [hfilt] using le_max_right T (U.card : ℝ)
  | insert q P hq ih =>
    have hqp : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨a0, ha0_H, ha0_card⟩ := ih hP' (fun p hp => hHp p (Finset.mem_insert_of_mem hp))
      (fun p hp => hOverlap p (Finset.mem_insert_of_mem hp))
    set S := U.filter (fun u => ∀ p ∈ P, ¬ (p ∣ a0 p + u))
    obtain ⟨rq, hrq_lt, hrq_H, hrq_step⟩ := greedy_step_prime hqp S H (hHp q (Finset.mem_insert_self q P))
    let a : ℕ → ℕ := fun p => if p = q then rq else a0 p
    refine ⟨a, ?_, ?_⟩
    · intro p hp h hh
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · simp [a, hrq_H h hh]
      · have hpq : p ≠ q := fun h1 => hq (h1 ▸ hpP)
        simp [a, hpq, ha0_H p hpP h hh]
    · have hfilt_eq : U.filter (fun u => ∀ p ∈ insert q P, ¬ (p ∣ a p + u)) =
          S.filter (fun u => ¬ (q ∣ rq + u)) := by
        ext u; simp only [S, a, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hu, hall⟩
          refine ⟨⟨hu, fun p hpP => ?_⟩, ?_⟩
          · have hpq : p ≠ q := fun h1 => hq (h1 ▸ hpP)
            have h1 := hall p (Or.inr hpP); simpa [hpq] using h1
          · simpa using hall q (Or.inl rfl)
        · rintro ⟨⟨hu, hall⟩, hnq⟩
          refine ⟨hu, fun p hp => ?_⟩
          rcases hp with rfl | hpP
          · simpa using hnq
          · have hpq : p ≠ q := fun h1 => hq (h1 ▸ hpP)
            simpa [hpq] using hall p hpP
      rw [hfilt_eq, Finset.prod_insert hq]
      -- Bound bad overlap `{u ∈ S : ∃ h ∈ H, u % q = h % q}` by `H.card * (Hmax / q + 1) ≤ T / 2`.
      have hbad_card : ((S.filter (fun u => ¬ ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) ≤ T / 2 := by
        have hnat : (S.filter (fun u => ¬ ∀ h ∈ H, u % q ≠ h % q)).card ≤ H.card * (Hmax / q + 1) := by
          have hsub : S.filter (fun u => ¬ ∀ h ∈ H, u % q ≠ h % q) ⊆
              H.biUnion (fun h => (Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)) := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huS, hnot⟩
            push Not at hnot
            obtain ⟨h, hh, heq⟩ := hnot
            exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le u, hU_le u (Finset.mem_filter.mp huS).1⟩, heq⟩⟩
          refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
          have hper : ∀ h ∈ H, ((Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)).card ≤ Hmax / q + 1 := by
            intro h _
            let enc : ℕ → ℕ := fun u => u / q
            have hinj : Set.InjOn enc (((Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)) : Set ℕ) := by
              intro u1 hu1 u2 hu2 heq
              have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2
              have hd1 := Nat.div_add_mod u1 q
              have hd2 := Nat.div_add_mod u2 q
              dsimp only [enc] at heq
              rw [← hd1, ← hd2, heq, h1, h2]
            have hmaps : ((Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)).image enc ⊆
                Finset.Icc 0 (Hmax / q) := by
              intro k hk
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2⟩
            calc _ = (((Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)).image enc).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.Icc 0 (Hmax / q)).card := Finset.card_le_card hmaps
              _ = Hmax / q + 1 := by simp [Nat.card_Icc]
          calc ∑ h ∈ H, ((Finset.Icc 0 Hmax).filter (fun u => u % q = h % q)).card
              ≤ ∑ _h ∈ H, (Hmax / q + 1) := Finset.sum_le_sum hper
            _ = H.card * (Hmax / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
        exact (by exact_mod_cast hnat : ((S.filter (fun u => ¬ ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) ≤ _).trans
          (hOverlap q (Finset.mem_insert_self q P))
      by_cases hST : (S.card : ℝ) ≤ T
      · exact ((by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          ((S.filter (fun u => ¬ (q ∣ rq + u))).card : ℝ) ≤ (S.card : ℝ)).trans hST).trans (le_max_left _ _)
      · push Not at hST
        have hgood_ge : (S.card : ℝ) / 2 ≤ ((S.filter (fun u => ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) := by
          have hsp := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => ∀ h ∈ H, u % q ≠ h % q)
          have hspR : ((S.filter (fun u => ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) +
              ((S.filter (fun u => ¬ ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) = (S.card : ℝ) := by exact_mod_cast hsp
          linarith
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        have hstep : ((S.filter (fun u => ¬ (q ∣ rq + u))).card : ℝ) ≤
            (1 - 1 / (2 * (q : ℝ))) * (S.card : ℝ) := by
          have hdiv : ((S.card : ℝ) / 2) / (q : ℝ) ≤
              ((S.filter (fun u => ∀ h ∈ H, u % q ≠ h % q)).card : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right hgood_ge hq_pos.le
          have hre : (S.card : ℝ) - ((S.card : ℝ) / 2) / (q : ℝ) = (1 - 1 / (2 * (q : ℝ))) * (S.card : ℝ) := by
            field_simp [hq_pos.ne']
          linarith [hrq_step, hdiv, hre]
        have hS_le_prod : (S.card : ℝ) ≤ (U.card : ℝ) * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := by
          rcases le_max_iff.mp ha0_card with h1 | h2
          · linarith
          · exact h2
        have hfac_nn : 0 ≤ 1 - 1 / (2 * (q : ℝ)) := by
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
          have hq4 : (4 : ℝ) ≤ 2 * (q : ℝ) := by linarith
          have hinv : 1 / (2 * (q : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
          linarith
        have hcomb := hstep.trans (mul_le_mul_of_nonneg_left hS_le_prod hfac_nn)
        refine (hcomb.trans_eq (by ring)).trans (le_max_right _ _)

/-- Assign each survivor `s ∈ S` a distinct prime `p_s ∈ Plarge` such that `∀ h ∈ H, ¬ (p_s ∣ s - h)`
(and `p_s ∤ h - s`), provided `Plarge.card ≥ S.card + H.card * B_div`, where each `|s - h|` has
at most `B_div` prime factors in `Plarge`. -/
lemma assign_distinct_primes_avoiding (S H Plarge : Finset ℕ) (B_div : ℕ)
    (hPlarge : ∀ p ∈ Plarge, p.Prime)
    (hH_disj : Disjoint S H)
    (hH_ndvd : ∀ p ∈ Plarge, ∀ h ∈ H, ¬ (p ∣ h))
    (hdiv_bd : ∀ s ∈ S, ∀ h ∈ H,
      (Plarge.filter (fun p => p ∣ (if h ≤ s then s - h else h - s))).card ≤ B_div)
    (hcard : S.card + H.card * B_div ≤ Plarge.card) :
    ∃ a : ℕ → ℕ, (∀ p ∈ Plarge, ∀ h ∈ H, ¬ (p ∣ a p + h)) ∧
      (∀ s ∈ S, ∃ p ∈ Plarge, p ∣ a p + s) := by
  classical
  -- Induct on `S` keeping `Plarge` shrinking by 1 at each element `s ∈ S`.
  have hgen : ∀ (S0 P0 : Finset ℕ), (∀ p ∈ P0, p.Prime) → Disjoint S0 H →
      (∀ s ∈ S0, ∀ h ∈ H, (P0.filter (fun p => p ∣ (if h ≤ s then s - h else h - s))).card ≤ B_div) →
      S0.card + H.card * B_div ≤ P0.card →
      ∃ (f : ℕ → ℕ), (∀ s ∈ S0, f s ∈ P0) ∧ Set.InjOn f (S0 : Set ℕ) ∧
        (∀ s ∈ S0, ∀ h ∈ H, ¬ (f s ∣ (if h ≤ s then s - h else h - s))) := by
    intro S0
    induction S0 using Finset.induction_on with
    | empty =>
      intro P0 _ _ _ _
      exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert s S0 hs ih =>
      intro P0 hP0 hdisj hbd hcp
      have hsH : s ∉ H := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self s S0)
      set BadP := H.biUnion (fun h => P0.filter (fun p => p ∣ (if h ≤ s then s - h else h - s)))
      have hBad_le : BadP.card ≤ H.card * B_div := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ h ∈ H, (P0.filter (fun p => p ∣ (if h ≤ s then s - h else h - s))).card
            ≤ ∑ _h ∈ H, B_div := Finset.sum_le_sum fun h hh => hbd s (Finset.mem_insert_self s S0) h hh
          _ = H.card * B_div := by rw [Finset.sum_const, smul_eq_mul]
      have hBad_sub : BadP ⊆ P0 := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
        exact (Finset.mem_filter.mp hp').1
      have hS0_card : (insert s S0).card = S0.card + 1 := Finset.card_insert_of_notMem hs
      have hP0_rem : (P0 \ BadP).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := Finset.card_sdiff_of_subset hBad_sub
        rw [hemp, Finset.card_empty] at hc
        omega
      obtain ⟨ps, hps⟩ := hP0_rem
      rcases Finset.mem_sdiff.mp hps with ⟨hps_P0, hps_nbad⟩
      have hdisj' : Disjoint S0 H := Finset.disjoint_of_subset_left (Finset.subset_insert s S0) hdisj
      have hbd' : ∀ x ∈ S0, ∀ h ∈ H, ((P0.erase ps).filter (fun p => p ∣ (if h ≤ x then x - h else h - x))).card ≤ B_div :=
        fun x hx h hh => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset ps P0))).trans
          (hbd x (Finset.mem_insert_of_mem hx) h hh)
      have hcp' : S0.card + H.card * B_div ≤ (P0.erase ps).card := by
        rw [Finset.card_erase_of_mem hps_P0]; omega
      obtain ⟨f0, hf0_mem, hf0_inj, hf0_nd⟩ := ih (P0.erase ps)
        (fun p hp => hP0 p (Finset.mem_of_mem_erase hp)) hdisj' hbd' hcp'
      let f : ℕ → ℕ := fun x => if x = s then ps else f0 x
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS0
        · simp [f, hps_P0]
        · have hxs : x ≠ s := fun h => hs (h ▸ hxS0)
          simp [f, hxs, Finset.mem_of_mem_erase (hf0_mem x hxS0)]
      · intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx1) with h1 | h1 <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx2) with h2 | h2
        · rw [h1, h2]
        · have h2s : x2 ≠ s := fun h => hs (h ▸ h2)
          dsimp only [f] at heq
          rw [if_pos h1, if_neg h2s] at heq
          exact absurd (heq ▸ hf0_mem x2 h2) (Finset.notMem_erase ps P0)
        · have h1s : x1 ≠ s := fun h => hs (h ▸ h1)
          dsimp only [f] at heq
          rw [if_neg h1s, if_pos h2] at heq
          exact absurd (heq.symm ▸ hf0_mem x1 h1) (Finset.notMem_erase ps P0)
        · have h1s : x1 ≠ s := fun h => hs (h ▸ h1)
          have h2s : x2 ≠ s := fun h => hs (h ▸ h2)
          dsimp only [f] at heq
          rw [if_neg h1s, if_neg h2s] at heq
          exact hf0_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) heq
      · intro x hx h hh
        rcases Finset.mem_insert.mp hx with rfl | hxS0
        · simp only [f, ↓reduceIte]
          intro hdvd
          exact hps_nbad (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨hps_P0, hdvd⟩⟩)
        · have hxs : x ≠ s := fun h1 => hs (h1 ▸ hxS0)
          simp only [f, hxs, ↓reduceIte]
          exact hf0_nd x hxS0 h hh
  obtain ⟨f, hf_mem, hf_inj, hf_nd⟩ := hgen S Plarge hPlarge hH_disj hdiv_bd hcard
  let a : ℕ → ℕ := fun p => if hex : ∃ s ∈ S, f s = p then (p - (Classical.choose hex) % p) % p else 0
  refine ⟨a, ?_, ?_⟩
  · intro p hp h hh
    dsimp only [a]
    by_cases hex : ∃ s ∈ S, f s = p
    · simp only [hex, ↓reduceDIte]
      set s := Classical.choose hex
      have hs_spec : s ∈ S ∧ f s = p := Classical.choose_spec hex
      have hp_pr := hPlarge p hp
      intro hdvd
      have hds : p ∣ (p - s % p) % p + s := (dvd_add_iff_eq_neg_mod hp_pr.pos (Nat.mod_lt _ hp_pr.pos)).mpr rfl
      have hnd := hf_nd s hs_spec.1 h hh
      rw [hs_spec.2] at hnd
      apply hnd
      split_ifs with hle
      · have hsub : ((p - s % p) % p + s) - ((p - s % p) % p + h) = s - h := by omega
        rw [← hsub]; exact Nat.dvd_sub hds hdvd
      · have hsub : ((p - s % p) % p + h) - ((p - s % p) % p + s) = h - s := by omega
        rw [← hsub]; exact Nat.dvd_sub hdvd hds
    · simp only [hex, ↓reduceDIte, zero_add]
      exact hH_ndvd p hp h hh
  · intro s hs
    refine ⟨f s, hf_mem s hs, ?_⟩
    have hex : ∃ s' ∈ S, f s' = f s := ⟨s, hs, rfl⟩
    dsimp only [a]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq_s : Classical.choose hex = s :=
      hf_inj (Finset.mem_coe.mpr hch.1) (Finset.mem_coe.mpr hs) hch.2
    rw [heq_s]
    have hp_pr := hPlarge (f s) (hf_mem s hs)
    exact (dvd_add_iff_eq_neg_mod hp_pr.pos (Nat.mod_lt _ hp_pr.pos)).mpr rfl

/-- Pure combinatorial Rankin covering theorem: given `D, Hmax, z0, z1` and a prime set `H ⊆ (D, Hmax]`
satisfying the finite overlap, greedy-decay, smooth-count, and large-prime-capacity bounds, there exists
`v0 < primorial D * Wbad` keeping all `v0 + h` coprime to `W'`, killing every `t ∈ [1, Hmax] \ H`
by a prime factor of `W'`, and making all `{n + h}` pairwise coprime outside `W'`. -/
theorem exists_rankin_cover_of_blocks {D Hmax z0 z1 : ℕ} {H : Finset ℕ}
    (hz0 : 2 ≤ z0) (hz01 : z0 < z1) (hz1D : z1 ≤ D / 2) (hDH : D ≤ Hmax)
    (hH_pr : ∀ h ∈ H, h.Prime ∧ D < h ∧ h ≤ Hmax)
    (hD_rough : 2 * Hmax < D * z0)
    (hH_lt_z0 : H.card < z0)
    (hOverlap : ∀ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime,
      ((H.card * (Hmax / p + 1) : ℕ) : ℝ) ≤
        (((Finset.Ioc (D / 2) D).filter Nat.Prime).card : ℝ) / 8)
    (hDecay : ((((Finset.Ioc (D / 2) Hmax).filter Nat.Prime) \ H).card : ℝ) *
        (∏ p ∈ (Finset.Ioc z0 z1).filter Nat.Prime, (1 - 1 / (2 * (p : ℝ)))) ≤
      (((Finset.Ioc (D / 2) D).filter Nat.Prime).card : ℝ) / 4)
    (hSmooth : (smoothSet ((Finset.Icc 2 z1).filter Nat.Prime) Hmax).card ≤
      ((Finset.Ioc (D / 2) D).filter Nat.Prime).card / 4)
    (hCap : ((Finset.Ioc (D / 2) D).filter Nat.Prime).card / 4 +
        ((Finset.Ioc (D / 2) D).filter Nat.Prime).card / 4 +
        H.card * (Nat.log 2 (Hmax + 1) + 1) ≤
      ((Finset.Ioc (D / 2) D).filter Nat.Prime).card) :
    let Pbad := ((Finset.Ioc D Hmax).filter Nat.Prime).filter
      (fun p => ∃ h1 ∈ H, ∃ h2 ∈ H, h1 < h2 ∧ p ∣ h2 - h1)
    let Wbad := ∏ p ∈ Pbad, p
    let W' := TZPS.primorial D * Wbad
    ∃ v0 : ℕ, v0 < W' ∧
      (∀ h ∈ H, Nat.Coprime (v0 + h) W') ∧
      (∀ t ∈ Finset.Icc 1 Hmax, t ∉ H → ∃ p : ℕ, p.Prime ∧ p ∣ W' ∧ p ∣ v0 + t ∧ p ≤ Hmax) ∧
      (∀ (n a b h1 h2 : ℕ), h1 ∈ H → h2 ∈ H → h1 ≠ h2 →
        a ∣ n + h1 → b ∣ n + h2 → Nat.Coprime a W' → Nat.Coprime a b) := by
  classical
  intro Pbad Wbad W'
  set Psmall := (Finset.Icc 2 z0).filter Nat.Prime
  set Pmid := (Finset.Ioc z0 z1).filter Nat.Prime
  set Pmid2 := (Finset.Ioc z1 (D / 2)).filter Nat.Prime
  set Plarge := (Finset.Ioc (D / 2) D).filter Nat.Prime
  set S1 := (Finset.Icc 2 z1).filter Nat.Prime
  set U := ((Finset.Ioc (D / 2) Hmax).filter Nat.Prime) \ H
  have hPmid_pr : ∀ p ∈ Pmid, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPlarge_pr : ∀ p ∈ Plarge, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hU_le : ∀ u ∈ U, u ≤ Hmax := fun u hu => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1).2
  have hHp_mid : ∀ p ∈ Pmid, H.card < p := fun p hp => lt_trans hH_lt_z0 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  obtain ⟨a_mid, ha_mid_H, ha_mid_card⟩ := greedy_sieve_finset Pmid U H Hmax
    ((Plarge.card : ℝ) / 4) hPmid_pr hU_le hHp_mid (by positivity)
    (fun p hp => by have := hOverlap p hp; linarith)
  set Urem := U.filter (fun u => ∀ p ∈ Pmid, ¬ (p ∣ a_mid p + u))
  have hUrem_card : Urem.card ≤ Plarge.card / 4 := by
    have hle : (Urem.card : ℝ) ≤ (Plarge.card : ℝ) / 4 := by
      refine ha_mid_card.trans (max_le le_rfl hDecay)
    have h4 : 4 * Urem.card ≤ Plarge.card := by
      have hR : (4 : ℝ) * (Urem.card : ℝ) ≤ (Plarge.card : ℝ) := by linarith
      exact_mod_cast hR
    omega
  set Srem := Urem ∪ ((smoothSet S1 Hmax) \ H)
  have hSrem_card : Srem.card ≤ Plarge.card / 4 + Plarge.card / 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hUrem_card ?_)
    exact (Finset.card_le_card Finset.sdiff_subset).trans hSmooth
  have hSrem_disj : Disjoint Srem H := by
    rw [Finset.disjoint_left]; intro s hs hsH
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 hsH
    · exact (Finset.mem_sdiff.mp h2).2 hsH
  have hH_ndvd_large : ∀ p ∈ Plarge, ∀ h ∈ H, ¬ (p ∣ h) := fun p hp h hh hdvd => by
    have hp_le := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hpr := hH_pr h hh
    rcases (Nat.dvd_prime hpr.1).mp hdvd with h1 | h2
    · have := (hPlarge_pr p hp).two_le; omega
    · omega
  have hdiv_bd : ∀ s ∈ Srem, ∀ h ∈ H,
      (Plarge.filter (fun p => p ∣ (if h ≤ s then s - h else h - s))).card ≤ Nat.log 2 (Hmax + 1) + 1 := by
    intro s hs h hh
    have hs_le : s ≤ Hmax := by
      rcases Finset.mem_union.mp hs with h1 | h2
      · exact hU_le s (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2
    have hh_le : h ≤ Hmax := (hH_pr h hh).2.2
    have hne : s ≠ h := fun heq => Finset.disjoint_left.mp hSrem_disj hs (heq ▸ hh)
    set diff := if h ≤ s then s - h else h - s
    have hdiff_pos : 1 ≤ diff := by dsimp only [diff]; split_ifs <;> omega
    have hdiff_le : diff ≤ Hmax + 1 := by dsimp only [diff]; split_ifs <;> omega
    have hsub : Plarge.filter (fun p => p ∣ diff) ⊆ diff.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hPlarge_pr p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, by omega⟩
    have hpow : 2 ^ diff.primeFactors.card ≤ diff := by
      have h1 : 2 ^ diff.primeFactors.card = ∏ _p ∈ diff.primeFactors, 2 := by simp
      rw [h1]
      exact (Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
        (Nat.le_of_dvd hdiff_pos (Nat.prod_primeFactors_dvd diff))
    have hlog : diff.primeFactors.card ≤ Nat.log 2 (Hmax + 1) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow.trans hdiff_le)
    exact (Finset.card_le_card hsub).trans (by omega)
  obtain ⟨a_large, ha_large_H, ha_large_cov⟩ := assign_distinct_primes_avoiding Srem H Plarge
    (Nat.log 2 (Hmax + 1) + 1) hPlarge_pr hSrem_disj hH_ndvd_large hdiv_bd
    ((Nat.add_le_add_right hSrem_card _).trans hCap)
  -- For `p ∈ Pbad`, pick `a_bad p < p` avoiding `H` (since `H.card < z0 < D < p`).
  have hbad_ex : ∀ p ∈ Pbad, ∃ r : ℕ, r < p ∧ ∀ h ∈ H, ¬ (p ∣ r + h) := fun p hp => by
    have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hpD : D < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    obtain ⟨r, hr_lt, hr_H, _⟩ := greedy_step_prime hpp ∅ H (by omega)
    exact ⟨r, hr_lt, hr_H⟩
  let a_all : ℕ → ℕ := fun p =>
    if p ∈ Pmid then a_mid p
    else if p ∈ Plarge then a_large p
    else if hp : p ∈ Pbad then Classical.choose (hbad_ex p hp)
    else 0
  set Pall := ((Finset.Icc 2 D).filter Nat.Prime) ∪ Pbad
  have hPall_disj : Disjoint ((Finset.Icc 2 D).filter Nat.Prime) Pbad := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
    omega
  have hPall_prod : ∏ p ∈ Pall, p = W' := by
    dsimp only [Pall, W', Wbad, TZPS.primorial]
    exact Finset.prod_union hPall_disj
  have hPall_pr : ∀ p ∈ Pall, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  obtain ⟨v0, hv0_lt, hv0_mod⟩ := crt_prime_finset Pall hPall_pr a_all
  rw [hPall_prod] at hv0_lt
  refine ⟨v0, hv0_lt, ?_, ?_, ?_⟩
  · -- (1) `Nat.Coprime (v0 + h) W'` for every `h ∈ H`.
    intro h hh
    rw [← hPall_prod]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hpp := hPall_pr p hp
    refine (hpp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hmod : v0 + h ≡ a_all p + h [MOD p] := Nat.ModEq.add_right h (hv0_mod p hp)
    have hd2 : p ∣ a_all p + h := (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd
    dsimp only [a_all] at hd2
    by_cases h1 : p ∈ Pmid
    · simp only [h1, ↓reduceIte] at hd2; exact ha_mid_H p h1 h hh hd2
    · by_cases h2 : p ∈ Plarge
      · simp only [h1, h2, ↓reduceIte] at hd2; exact ha_large_H p h2 h hh hd2
      · by_cases h3 : p ∈ Pbad
        · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte] at hd2
          exact (Classical.choose_spec (hbad_ex p h3)).2 h hh hd2
        · simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, zero_add] at hd2
          have hp_leD : p ≤ D := by
            rcases Finset.mem_union.mp hp with hI | hB
            · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hI).1).2
            · exact absurd hB h3
          have hpr := hH_pr h hh
          rcases (Nat.dvd_prime hpr.1).mp hd2 with h_eq1 | h_eqh
          · have := hpp.two_le; omega
          · omega
  · -- (2) Every `t ∈ Icc 1 Hmax \ H` is divisible (after `+ v0`) by some prime `p ∣ W'` with `p ≤ Hmax`.
    intro t ht htH
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htHmax⟩
    by_cases hsmall : ∃ p ∈ Psmall, p ∣ t
    · obtain ⟨p, hp, hpt⟩ := hsmall
      have hpp := (Finset.mem_filter.mp hp).2
      have hp_le : p ≤ z0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp_Pall : p ∈ Pall := Finset.mem_union_left Pbad
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, by omega⟩, hpp⟩)
      have hnot1 : p ∉ Pmid := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
      have hnot2 : p ∉ Plarge := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
      have hnot3 : p ∉ Pbad := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1; omega
      have ha0 : a_all p = 0 := by dsimp only [a_all]; simp [hnot1, hnot2, hnot3]
      have hmod : v0 + t ≡ 0 + t [MOD p] := by
        have h1 := Nat.ModEq.add_right t (hv0_mod p hp_Pall); rwa [ha0] at h1
      exact ⟨p, hpp, hPall_prod ▸ Finset.dvd_prod_of_mem id hp_Pall,
        (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr (by simpa using hpt), by omega⟩
    · by_cases hmid2 : ∃ p ∈ Pmid2, p ∣ t
      · obtain ⟨p, hp, hpt⟩ := hmid2
        have hpp := (Finset.mem_filter.mp hp).2
        have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_Pall : p ∈ Pall := Finset.mem_union_left Pbad
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, by omega⟩, hpp⟩)
        have hnot1 : p ∉ Pmid := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2; omega
        have hnot2 : p ∉ Plarge := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hnot3 : p ∉ Pbad := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1; omega
        have ha0 : a_all p = 0 := by dsimp only [a_all]; simp [hnot1, hnot2, hnot3]
        have hmod : v0 + t ≡ 0 + t [MOD p] := by
          have h1 := Nat.ModEq.add_right t (hv0_mod p hp_Pall); rwa [ha0] at h1
        exact ⟨p, hpp, hPall_prod ▸ Finset.dvd_prod_of_mem id hp_Pall,
          (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr (by simpa using hpt), by omega⟩
      · -- Neither `Psmall` nor `Pmid2` divides `t`.
        -- Case A: `t` has a prime factor `q > D / 2` -> since `t` has no prime factor `≤ z0` and `2 Hmax < D z0`, `t = q` is prime, so `t ∈ U`!
        -- Case B: every prime factor of `t` is `≤ z1`, so `t ∈ smoothSet S1 Hmax \ H ⊆ Srem`!
        by_cases hmid_kill : ∃ p ∈ Pmid, p ∣ a_mid p + t
        · obtain ⟨p, hp, hpt⟩ := hmid_kill
          have hpp := hPmid_pr p hp
          have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hp_Pall : p ∈ Pall := Finset.mem_union_left Pbad
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, by omega⟩, hpp⟩)
          have hap : a_all p = a_mid p := by dsimp only [a_all]; simp [hp]
          have hmod : v0 + t ≡ a_mid p + t [MOD p] := by
            have h1 := Nat.ModEq.add_right t (hv0_mod p hp_Pall); rwa [hap] at h1
          exact ⟨p, hpp, hPall_prod ▸ Finset.dvd_prod_of_mem id hp_Pall,
            (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr hpt, by omega⟩
        · have ht_Srem : t ∈ Srem := by
            by_cases hgt : ∃ q ∈ t.primeFactors, D / 2 < q
            · obtain ⟨q, hq, hqD⟩ := hgt
              have hqp := Nat.prime_of_mem_primeFactors hq
              have hqt := Nat.dvd_of_mem_primeFactors hq
              have ht_eq_q : t = q := by
                by_contra hne
                have hquot_gt1 : 1 < t / q := by
                  have hle := Nat.le_of_dvd ht1 hqt
                  have hlt : q < t := lt_of_le_of_ne hle (Ne.symm hne)
                  have hmul := Nat.mul_div_cancel' hqt
                  by_contra hle1
                  have hq1 : t / q ≤ 1 := by omega
                  have hqm : q * (t / q) ≤ q * 1 := Nat.mul_le_mul_left q hq1
                  omega
                set r := (t / q).minFac
                have hrp : r.Prime := Nat.minFac_prime (by omega)
                have hrt : r ∣ t := (Nat.minFac_dvd _).trans ⟨q, by rw [mul_comm, Nat.mul_div_cancel' hqt]⟩
                have hr_le : r ≤ t / q := Nat.minFac_le (by omega)
                have hr_gt_z0 : z0 < r := by
                  by_contra hle
                  exact hsmall ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.two_le, by omega⟩, hrp⟩, hrt⟩
                have hprod_le : q * r ≤ Hmax :=
                  (Nat.mul_le_mul_left q hr_le).trans ((Nat.mul_div_cancel' hqt).le.trans htHmax)
                have hq_ge : D / 2 + 1 ≤ q := hqD
                have h2q : D < 2 * q := by omega
                have h1 : D * z0 < 2 * (q * r) := by nlinarith
                omega
              have htU : t ∈ U := Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ht_eq_q ▸ hqD, htHmax⟩, ht_eq_q ▸ hqp⟩, htH⟩
              refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htU, fun p hp hpd => hmid_kill ⟨p, hp, hpd⟩⟩)
            · push Not at hgt
              have ht_sm : t ∈ smoothSet S1 Hmax := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htHmax⟩, fun p hp => ?_⟩
                have hpp := Nat.prime_of_mem_primeFactors hp
                have hpt := Nat.dvd_of_mem_primeFactors hp
                have hp_leD2 : p ≤ D / 2 := hgt p hp
                have hp_lez1 : p ≤ z1 := by
                  by_contra hgt1
                  exact hmid2 ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp_leD2⟩, hpp⟩, hpt⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hp_lez1⟩, hpp⟩
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht_sm, htH⟩)
          obtain ⟨p, hp, hpt⟩ := ha_large_cov t ht_Srem
          have hpp := hPlarge_pr p hp
          have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hp_Pall : p ∈ Pall := Finset.mem_union_left Pbad
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpI.2⟩, hpp⟩)
          have hnot1 : p ∉ Pmid := fun hm => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2; omega
          have hap : a_all p = a_large p := by dsimp only [a_all]; simp [hnot1, hp]
          have hmod : v0 + t ≡ a_large p + t [MOD p] := by
            have h1 := Nat.ModEq.add_right t (hv0_mod p hp_Pall); rwa [hap] at h1
          exact ⟨p, hpp, hPall_prod ▸ Finset.dvd_prod_of_mem id hp_Pall,
            (Nat.ModEq.dvd_iff hmod dvd_rfl).mpr hpt, by omega⟩
  · -- (3) Pairwise coprimality of divisors of `n + h1` and `n + h2` outside `W'`.
    intro n a b h1 h2 hh1 hh2 hne ha hb hcopW
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set p := (Nat.gcd a b).minFac
    have hpp : p.Prime := Nat.minFac_prime hne1
    have hpg : p ∣ Nat.gcd a b := Nat.minFac_dvd _
    have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
    have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
    have hp_gtD : D < p := by
      by_contra hle
      have hpW : p ∣ W' := dvd_trans ((TZPS.prime_dvd_primorial_iff hpp).mpr (by omega)) (dvd_mul_right _ _)
      exact hpp.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)
    have hp1 : p ∣ n + h1 := hpa.trans ha
    have hp2 : p ∣ n + h2 := hpb.trans hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (n + h2) - (n + h1) = h2 - h1 := by omega
      have hpd : p ∣ h2 - h1 := by rw [← hsub]; exact Nat.dvd_sub hp2 hp1
      have hp_leH : p ≤ Hmax := (Nat.le_of_dvd (by omega) hpd).trans (by have := (hH_pr h2 hh2).2.2; omega)
      have hp_bad : p ∈ Pbad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gtD, hp_leH⟩, hpp⟩, ⟨h1, hh1, h2, hh2, hlt, hpd⟩⟩
      have hpW : p ∣ W' := dvd_trans (Finset.dvd_prod_of_mem id hp_bad) (dvd_mul_left _ _)
      exact hpp.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)
    · have hsub : (n + h1) - (n + h2) = h1 - h2 := by omega
      have hpd : p ∣ h1 - h2 := by rw [← hsub]; exact Nat.dvd_sub hp1 hp2
      have hp_leH : p ≤ Hmax := (Nat.le_of_dvd (by omega) hpd).trans (by have := (hH_pr h1 hh1).2.2; omega)
      have hp_bad : p ∈ Pbad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gtD, hp_leH⟩, hpp⟩, ⟨h2, hh2, h1, hh1, hgt, hpd⟩⟩
      have hpW : p ∣ W' := dvd_trans (Finset.dvd_prod_of_mem id hp_bad) (dvd_mul_left _ _)
      exact hpp.not_dvd_one (hcopW.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)

end Merikoski4
