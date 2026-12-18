import Mathlib
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.HooleyCommon
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley1Kummer
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley2Tails

/-!
# Main Assembly: Inclusion–Exclusion, Euler Product Convergence, and All 4 Artin Theorems

Proves:
1. `inclusion_exclusion_primes`: exact Finset inclusion–exclusion over small prime offenders `q ≤ y`
2. `small_primes_approx`: applies `Beal55SplitHyp` + `kummer_field_exists` to all `2^{π(y)} ≤ X^{0.12}` subsets
3. `euler_product_tendsto`: `∑_{S ⊆ primesLE y} (-1)^|S| / kummerDeg m u (∏ S) → artinDensity m u`
4. `hooley_artin_master`: unified Hooley density theorem for ANY non-square `a : ℤ`, `a ≠ -1`
5. All 4 frozen Artin theorems:
   - `artin_constant_nonpower` (`L-math-encyclopedia-artin-constant-nonpower`, 164pt)
   - `artin_power_plain` (`L-math-encyclopedia-artin-power-plain`, 164pt)
   - `artin_power_entangled` (`L-math-encyclopedia-artin-power-entangled`, 164pt)
   - `artin_positive_density` (`L-math-encyclopedia-artin-positive-density`, 164pt)
-/

namespace ArtinHooleyArtinConstantNonpower

open Finset Filter Real
open scoped BigOperators Topology Classical

/-! ## Step 3a: Exact Finset Inclusion–Exclusion -/

lemma inclusion_exclusion_card (U R : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ q p, Decidable (P q p)] :
    ((U.filter (fun p => ∀ q ∈ R, ¬ P q p)).card : ℝ) =
      ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * ((U.filter (fun p => ∀ q ∈ S, P q p)).card : ℝ) := by
  classical
  have hpoint : ∀ p ∈ U,
      (if ∀ q ∈ R, ¬ P q p then (1 : ℝ) else 0) =
        ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, P q p then (1 : ℝ) else 0) := by
    intro p _
    have hprod_lhs : (if ∀ q ∈ R, ¬ P q p then (1 : ℝ) else 0) =
        ∏ q ∈ R, (1 + -(if P q p then (1 : ℝ) else 0)) := by
      by_cases hall : ∀ q ∈ R, ¬ P q p
      · rw [ite_eq_left hall]
        refine (Finset.prod_eq_one fun q hq => ?_).symm
        simp [hall q hq]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨q0, hq0, hP0⟩ := hall
        refine (Finset.prod_eq_zero hq0 ?_).symm
        simp [hP0]
    rw [hprod_lhs, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg]
    congr 1
    by_cases hS : ∀ q ∈ S, P q p
    · rw [ite_eq_left hS]
      exact Finset.prod_eq_one fun q hq => by simp [hS q hq]
    · rw [ite_eq_right hS]
      push Not at hS
      obtain ⟨q0, hq0, hnP0⟩ := hS
      exact Finset.prod_eq_zero hq0 (by simp [hnP0])
  calc
    ((U.filter (fun p => ∀ q ∈ R, ¬ P q p)).card : ℝ)
        = ∑ p ∈ U, if ∀ q ∈ R, ¬ P q p then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]
    _ = ∑ p ∈ U, ∑ S ∈ R.powerset,
          (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, P q p then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl hpoint
    _ = ∑ S ∈ R.powerset, ∑ p ∈ U,
          (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, P q p then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ S ∈ R.powerset, (-1 : ℝ) ^ S.card * ((U.filter (fun p => ∀ q ∈ S, P q p)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, Finset.sum_boole]

/-! ## Step 3b: Properties of Products of Distinct Primes `k_S = ∏ q ∈ S, q` -/

lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) : 1 ≤ ∏ q ∈ S, q := by
  have : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS q hq).pos
  omega

lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_pr : ∀ r ∈ T, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ T, r) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      exact (Nat.coprime_primes hq_pr (hT_pr r hr)).mpr (fun heq => hq (heq ▸ hr))
    exact (Nat.squarefree_mul hcop).mpr ⟨hq_pr.squarefree, ih hT_pr⟩

lemma prime_dvd_prod_primes_iff {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq
    rwa [heq]
  · intro hpS
    exact Finset.dvd_prod_of_mem _ hpS

lemma prod_primes_totient {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q) = ∏ q ∈ S, (q - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_pr : ∀ r ∈ T, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ T, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hq_pr (hT_pr r hr)).mpr (fun heq => hq (heq ▸ hr))
    rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr, ih hT_pr]

lemma prod_primes_div_gcd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (m : ℕ) :
    (∏ q ∈ S, q) / Nat.gcd (∏ q ∈ S, q) m = ∏ q ∈ S.filter (fun q => ¬ q ∣ m), q := by
  classical
  have hsplit : ∏ q ∈ S, q =
      (∏ q ∈ S.filter (fun q => q ∣ m), q) * (∏ q ∈ S.filter (fun q => ¬ q ∣ m), q) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun q => q ∣ m) id).symm
  have hgcd_eq : Nat.gcd (∏ q ∈ S, q) m = ∏ q ∈ S.filter (fun q => q ∣ m), q := by
    apply Nat.dvd_antisymm
    · -- Any prime power dividing gcd divides ∏ S (squarefree!) and divides m
      have hsqf_g : Squarefree (Nat.gcd (∏ q ∈ S, q) m) :=
        (prod_primes_squarefree hS).squarefree_of_dvd (Nat.gcd_dvd_left _ _)
      rw [← Nat.prod_primeFactors_of_squarefree hsqf_g]
      refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_g := Nat.dvd_of_mem_primeFactors hp
      have hp_S : p ∈ S :=
        (prime_dvd_prod_primes_iff hS hp_pr).mp (hp_g.trans (Nat.gcd_dvd_left _ _))
      have hp_m : p ∣ m := hp_g.trans (Nat.gcd_dvd_right _ _)
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_S, hp_m⟩)
    · refine Nat.dvd_gcd (by rw [hsplit]; exact dvd_mul_right _ _) ?_
      refine Finset.prod_primes_dvd _
        (fun p hp => (hS p (Finset.mem_filter.mp hp).1).prime)
        (fun p hp => (Finset.mem_filter.mp hp).2)
  have hpos : 0 < ∏ q ∈ S.filter (fun q => q ∣ m), q :=
    Finset.prod_pos fun q hq => (hS q (Finset.mem_filter.mp hq).1).pos
  rw [hgcd_eq, hsplit, Nat.mul_div_cancel_left _ hpos]

/-! ## Step 3c: Small Primes Inclusion–Exclusion Approximation -/

/-- The finite inclusion–exclusion main term coefficient at cutoff `y`. -/
noncomputable def finiteArtinSum (m : ℕ) (u : ℤ) (y : ℕ) : ℝ :=
  ∑ S ∈ (Nat.primesLE y).powerset,
    (-1 : ℝ) ^ S.card / (kummerDeg m u (∏ q ∈ S, q) : ℝ)

lemma small_primes_approx (hSplit : Beal55SplitHyp)
    {a b u : ℤ} {m : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let U := (primesIcc X).filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)
      |((U.filter (fun p => ∀ q ∈ Nat.primesLE (hooleyCutoff X), ¬ offender a q p)).card : ℝ) -
          finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ)| ≤
        ε * ((primesIcc X).card : ℝ) := by
  classical
  obtain ⟨C, hC, hCheb⟩ := hSplit
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := tendsto_log_nat_atTop
  -- Need: 100 ≤ X, 2 ≤ log X, 2 * log |a| ≤ log X, max 7 a.natAbs ≤ X^(1/4),
  -- and X^(3/4) * (1 + 4 * C * log X) * log X ≤ ε * log 2 * X
  have hpow_o : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (3 / 4 : ℝ) * (1 + 4 * C * Real.log X) * Real.log X ≤ ε * Real.log 2 * (X : ℝ) := by
    -- Equivalent to (1 + 4*C*log X) * log X ≤ ε * log 2 * X^(1/4)
    have h1 : Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have h0 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
      have hsq : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 8 : ℝ)) ^ 2) atTop (nhds 0) := by
        simpa using (h0.tendsto_div_nhds_zero.pow 2)
      have hcomp := hsq.comp tendsto_natCast_atTop_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      dsimp only [Function.comp_apply]
      have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
      rw [div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hXpos.le]
      norm_num
    have hpos_rhs : 0 < ε * Real.log 2 / (1 + 4 * C) := by positivity
    filter_upwards [
      eventually_ge_atTop 10,
      hlog.eventually (eventually_ge_atTop 1),
      h1.eventually (eventually_lt_nhds hpos_rhs)
    ] with X hX10 hl1 hlt
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hX14_pos : 0 < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hdiv := (div_lt_iff₀ hX14_pos).mp hlt
    have hmul_c : (1 + 4 * C) * (Real.log X) ^ 2 ≤ ε * Real.log 2 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have := (lt_div_iff₀ (show 0 < 1 + 4 * C by positivity)).mp (by
        have h1' : (Real.log (X : ℝ)) ^ 2 / (X : ℝ) ^ (1 / 4 : ℝ) < ε * Real.log 2 / (1 + 4 * C) := hlt
        exact (div_lt_iff₀ hX14_pos).mp h1' |> fun _ => hlt)
      have hstep : (Real.log (X : ℝ)) ^ 2 * (1 + 4 * C) < ε * Real.log 2 * (X : ℝ) ^ (1 / 4 : ℝ) := by
        have := mul_lt_mul_of_pos_right hlt (mul_pos hX14_pos (show 0 < 1 + 4 * C by positivity))
        field_simp [hX14_pos.ne', (show (1 + 4 * C : ℝ) ≠ 0 by positivity)] at this
        linarith
      linarith
    have hsplit_X : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hlin : (1 + 4 * C * Real.log X) * Real.log X ≤ (1 + 4 * C) * (Real.log X) ^ 2 := by
      nlinarith [hl1, hC]
    calc
      (X : ℝ) ^ (3 / 4 : ℝ) * (1 + 4 * C * Real.log X) * Real.log X
          = (X : ℝ) ^ (3 / 4 : ℝ) * ((1 + 4 * C * Real.log X) * Real.log X) := by ring
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * ((1 + 4 * C) * (Real.log X) ^ 2) :=
            mul_le_mul_of_nonneg_left hlin (Real.rpow_nonneg hXpos.le _)
      _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (ε * Real.log 2 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_c (Real.rpow_nonneg hXpos.le _)
      _ = ε * Real.log 2 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = ε * Real.log 2 * (X : ℝ) := by rw [hsplit_X]
  filter_upwards [
    eventually_ge_atTop 100,
    hlog.eventually (eventually_ge_atTop (max 2 (2 * Real.log (a.natAbs : ℝ)))),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp tendsto_natCast_atTop_atTop
      |>.eventually (eventually_ge_atTop (max 7 (a.natAbs : ℝ))),
    hpow_o
  ] with X hX100 hlog_a hX14_big hpow_bound
  dsimp only
  set U := (primesIcc X).filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl2 : 2 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog_a
  have hlpos : 0 < Real.log (X : ℝ) := by linarith
  have hla : 2 * Real.log (a.natAbs : ℝ) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlog_a
  let R := Nat.primesLE (hooleyCutoff X)
  rw [inclusion_exclusion_card U R (offender a)]
  -- Express finiteArtinSum * card as sum over S ∈ R.powerset
  have hmain_eq : finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ) =
      ∑ S ∈ R.powerset,
        (-1 : ℝ) ^ S.card * (((primesIcc X).card : ℝ) / (kummerDeg m u (∏ q ∈ S, q) : ℝ)) := by
    unfold finiteArtinSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hmain_eq, ← Finset.sum_sub_distrib]
  -- Bound each summand S ∈ R.powerset
  have hterm : ∀ S ∈ R.powerset,
      |(-1 : ℝ) ^ S.card * ((U.filter (fun p => ∀ q ∈ S, offender a q p)).card : ℝ) -
        (-1 : ℝ) ^ S.card * (((primesIcc X).card : ℝ) / (kummerDeg m u (∏ q ∈ S, q) : ℝ))| ≤
        (X : ℝ) ^ (1 / 4 : ℝ) + 4 * C * Real.sqrt X * Real.log X := by
    intro S hS_pow
    have hS_sub : S ⊆ R := Finset.mem_powerset.mp hS_pow
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => (Nat.mem_primesLE.mp (hS_sub hq)).2
    let k := ∏ q ∈ S, q
    have hk_pos : 1 ≤ k := prod_primes_pos hS_pr
    have hk_sqf : Squarefree k := prod_primes_squarefree hS_pr
    -- Bound log k ≤ (1/4) * log X using Chebyshev.theta_le_log4_mul_x
    have hlogk : Real.log (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log X := by
      have hprod_log : Real.log (k : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
        dsimp only [k]
        rw [Nat.cast_prod, Real.log_prod (fun q hq => by exact_mod_cast (hS_pr q hq).ne_zero)]
      rw [hprod_log]
      have hth : (∑ q ∈ S, Real.log (q : ℝ)) ≤ Real.log 4 * (hooleyCutoff X : ℝ) := by
        refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := (hooleyCutoff X : ℝ)) (Nat.cast_nonneg _))
        rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
        refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun q hq _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le)
      have hcut_le : (hooleyCutoff X : ℝ) ≤ Real.log X / 6 := Nat.floor_le (by positivity)
      have hlog4_lt : Real.log 4 ≤ 3 / 2 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have := Real.log_pow (2 : ℝ) 2; norm_num at this; exact this
        rw [h4]
        linarith [Real.log_two_lt_d9]
      calc
        ∑ q ∈ S, Real.log (q : ℝ) ≤ Real.log 4 * (hooleyCutoff X : ℝ) := hth
        _ ≤ (3 / 2 : ℝ) * (Real.log X / 6) :=
            mul_le_mul hlog4_lt hcut_le (Nat.cast_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) * Real.log X := by ring
    have hk_le_X14 : (k : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.exp_log (by exact_mod_cast hk_pos : (0 : ℝ) < k),
        Real.rpow_def_of_pos hXpos, mul_comm]
      exact Real.exp_le_exp.mpr hlogk
    -- Obtain Kummer field K_k
    obtain ⟨K, hF, hNF, hGal, hdeg, hdiscr, hsplit_iff⟩ :=
      kummer_field_exists ha hnsq hm1 hmodd hab hb hu_sqf hau hk_pos hk_sqf
    -- Symmetric difference between U.filter (∀ q ∈ S, offender a q) and (primesIcc X).filter (BK.SplitP K)
    -- is contained in Finset.Icc 1 (max 7 (max k a.natAbs))!
    let Aset := U.filter (fun p => ∀ q ∈ S, offender a q p)
    let Bset := (primesIcc X).filter (fun p => BK.SplitP K p)
    let M0 := max 7 (max k a.natAbs)
    have hdiff_sub1 : Aset \ Bset ⊆ Finset.Icc 1 M0 := by
      intro p hp
      obtain ⟨hA, hnotB⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hU, hoffS⟩ := Finset.mem_filter.mp hA
      obtain ⟨hp_mem, hndvd⟩ := Finset.mem_filter.mp hU
      have hp_pr : p.Prime := (mem_primesIcc.mp hp_mem).2
      refine Finset.mem_Icc.mpr ⟨hp_pr.pos, ?_⟩
      by_contra hgt
      push Not at hgt
      have hall : allOffenders a k p := by
        refine ⟨hndvd, fun q hq hqk => ?_⟩
        have hqS : q ∈ S := (prime_dvd_prod_primes_iff hS_pr hq).mp hqk
        exact (hoffS q hqS).2
      have hsp : BK.SplitP K p := (hsplit_iff p hp_pr hgt).mpr hall
      exact hnotB (Finset.mem_filter.mpr ⟨hp_mem, hsp⟩)
    have hdiff_sub2 : Bset \ Aset ⊆ Finset.Icc 1 M0 := by
      intro p hp
      obtain ⟨hB, hnotA⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp_mem, hsp⟩ := Finset.mem_filter.mp hB
      have hp_pr : p.Prime := (mem_primesIcc.mp hp_mem).2
      refine Finset.mem_Icc.mpr ⟨hp_pr.pos, ?_⟩
      by_contra hgt
      push Not at hgt
      have hall : allOffenders a k p := (hsplit_iff p hp_pr hgt).mp hsp
      have hA : p ∈ Aset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hall.1⟩, fun q hqS => ?_⟩
        exact ⟨hall.1, hall.2 q (hS_pr q hqS) (Finset.dvd_prod_of_mem _ hqS)⟩
      exact hnotA hA
    have hAB_diff : |(Aset.card : ℝ) - (Bset.card : ℝ)| ≤ (M0 : ℝ) := by
      have h1 : Aset.card ≤ Bset.card + (Aset \ Bset).card := by
        have := Finset.card_sdiff_add_card_inter Aset Bset
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Aset) (s₂ := Bset))
        omega
      have h2' : Bset.card ≤ Aset.card + (Bset \ Aset).card := by
        have := Finset.card_sdiff_add_card_inter Bset Aset
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Bset) (s₂ := Aset))
        omega
      have hc1 : (Aset \ Bset).card ≤ M0 :=
        (Finset.card_le_card hdiff_sub1).trans (by simp)
      have hc2 : (Bset \ Aset).card ≤ M0 :=
        (Finset.card_le_card hdiff_sub2).trans (by simp)
      rw [abs_le]
      constructor <;> (have : (Aset.card : ℝ) ≤ Bset.card + M0 := by exact_mod_cast (by omega : Aset.card ≤ Bset.card + M0);
                       have : (Bset.card : ℝ) ≤ Aset.card + M0 := by exact_mod_cast (by omega : Bset.card ≤ Aset.card + M0);
                       linarith)
    have hM0_le : (M0 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [M0]
      push_cast
      exact max_le ((le_max_left _ _).trans hX14_big)
        (max_le hk_le_X14 ((le_max_right _ _).trans hX14_big))
    have hEst := hCheb K X hX100
    have hEst_clean : |(Bset.card : ℝ) - ((primesIcc X).card : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := by
      have heq1 : Bset =
          @Finset.filter ℕ (fun p => ∃ J : Fin (Module.finrank ℚ K) → Ideal (NumberField.RingOfIntegers K),
            Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p)
            (fun _ => Classical.propDecidable _)
            (@Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 2 X)) := by
        dsimp only [Bset]
        unfold primesIcc BK.SplitP
        congr 1
      have heq2 : primesIcc X =
          @Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Finset.Icc 2 X) := rfl
      rw [heq1, heq2]
      exact hEst
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      rw [hdeg]
      exact_mod_cast kummerDeg_pos hmodd hk_pos
    have hdiscr_div : Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
        4 * Real.log (k : ℝ) + 2 * Real.log (a.natAbs : ℝ) :=
      (div_le_iff₀ hfin_pos).mpr hdiscr
    have hEst_bound : |(Bset.card : ℝ) - ((primesIcc X).card : ℝ) / (kummerDeg m u k : ℝ)| ≤
        4 * C * Real.sqrt X * Real.log X := by
      have hEst' : |(Bset.card : ℝ) - ((primesIcc X).card : ℝ) / (kummerDeg m u k : ℝ)| ≤
          C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)) := by
        rw [← hdeg]; exact hEst_clean
      refine hEst'.trans ?_
      have hinner : Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
          4 * Real.log X := by linarith
      calc
        C * Real.sqrt X * (Real.log X + Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ))
            ≤ C * Real.sqrt X * (4 * Real.log X) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 4 * C * Real.sqrt X * Real.log X := by ring
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc
      |(Aset.card : ℝ) - ((primesIcc X).card : ℝ) / (kummerDeg m u k : ℝ)|
          = |((Aset.card : ℝ) - Bset.card) + (Bset.card - ((primesIcc X).card : ℝ) / (kummerDeg m u k : ℝ))| := by ring_nf
      _ ≤ |(Aset.card : ℝ) - Bset.card| + |Bset.card - ((primesIcc X).card : ℝ) / (kummerDeg m u k : ℝ)| := abs_add_le _ _
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) + 4 * C * Real.sqrt X * Real.log X :=
            (add_le_add (hAB_diff.trans hM0_le) hEst_bound)
  -- Bound # R.powerset ≤ X^(1/4)
  have hpow_card : (R.powerset.card : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have hR_le : R.card ≤ hooleyCutoff X := by
      have hsub : R ⊆ Finset.Icc 1 (hooleyCutoff X) := fun q hq => by
        obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hq
        exact Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle1 : (2 : ℝ) ^ R.card ≤ (2 : ℝ) ^ (hooleyCutoff X) :=
      pow_le_pow_right₀ (by norm_num) hR_le
    refine hle1.trans ?_
    rw [← Real.rpow_natCast 2, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hcut_le : (hooleyCutoff X : ℝ) ≤ Real.log X / 6 := Nat.floor_le (by positivity)
    have hlog2 : Real.log 2 ≤ 3 / 2 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hX14_le_sqrt : (X : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hcheb := chebyshev_primesIcc_lower (show 4 ≤ X by omega)
  calc
    |∑ S ∈ R.powerset,
        ((-1 : ℝ) ^ S.card * ((U.filter (fun p => ∀ q ∈ S, offender a q p)).card : ℝ) -
          (-1 : ℝ) ^ S.card * (((primesIcc X).card : ℝ) / (kummerDeg m u (∏ q ∈ S, q) : ℝ)))|
        ≤ ∑ S ∈ R.powerset,
            |(-1 : ℝ) ^ S.card * ((U.filter (fun p => ∀ q ∈ S, offender a q p)).card : ℝ) -
              (-1 : ℝ) ^ S.card * (((primesIcc X).card : ℝ) / (kummerDeg m u (∏ q ∈ S, q) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ R.powerset, ((X : ℝ) ^ (1 / 4 : ℝ) + 4 * C * Real.sqrt X * Real.log X) :=
          Finset.sum_le_sum hterm
    _ = (R.powerset.card : ℝ) * ((X : ℝ) ^ (1 / 4 : ℝ) + 4 * C * Real.sqrt X * Real.log X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt X + 4 * C * Real.sqrt X * Real.log X) :=
          mul_le_mul hpow_card (by linarith) (by positivity) (Real.rpow_nonneg hXpos.le _)
    _ = (X : ℝ) ^ (3 / 4 : ℝ) * (1 + 4 * C * Real.log X) := by
          rw [Real.sqrt_eq_rpow]
          have hadd : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          rw [show (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) + 4 * C * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X) =
            ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) * (1 + 4 * C * Real.log X) by ring, hadd]
    _ ≤ ε * ((primesIcc X).card : ℝ) := by
          apply le_of_mul_le_mul_right _ hlpos
          calc
            (X : ℝ) ^ (3 / 4 : ℝ) * (1 + 4 * C * Real.log X) * Real.log X
                ≤ ε * Real.log 2 * (X : ℝ) := hpow_bound
            _ = ε * ((X : ℝ) * Real.log 2) := by ring
            _ ≤ ε * (((primesIcc X).card : ℝ) * Real.log X) :=
                  mul_le_mul_of_nonneg_left hcheb hε.le
            _ = ε * ((primesIcc X).card : ℝ) * Real.log X := by ring

/-! ## Step 3d: Euler Product Convergence `finiteArtinSum m u y → artinDensity m u` -/

lemma prod_primesLE_tendsto_artinConst :
    Tendsto (fun y : ℕ => ∏ q ∈ Nat.primesLE y, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))))
      atTop (nhds artinConst) := by
  classical
  have hprod := multipliable_artinConst.hasProd
  rw [HasProd] at hprod
  -- Map each `y` to the finset of `Nat.Primes` with `p.val ≤ y`, which is cofinal in `Finset Nat.Primes`!
  let sub : ℕ → Finset Nat.Primes := fun y =>
    (Nat.primesLE y).attach.map ⟨fun q => ⟨q.val, (Nat.mem_primesLE.mp q.property).2⟩,
      fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  have hsub_tendsto : Tendsto sub atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    let M := s.sup (fun p : Nat.Primes => p.val)
    refine ⟨M, fun y hy p hp => ?_⟩
    simp only [sub, Finset.mem_map, Finset.mem_attach, true_and]
    have hle : p.val ≤ y := (Finset.le_sup (f := fun q : Nat.Primes => q.val) hp).trans hy
    exact ⟨⟨p.val, Nat.mem_primesLE.mpr ⟨hle, p.property⟩⟩, Subtype.ext rfl⟩
  have hcomp := hprod.comp hsub_tendsto
  refine hcomp.congr fun y => ?_
  dsimp only [Function.comp_apply, sub]
  rw [Finset.prod_map]
  exact Finset.prod_attach (Nat.primesLE y) (fun q => 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))

lemma finiteArtinSum_eq_prod {m y : ℕ} {u : ℤ}
    (hmodd : Odd m) (hu_sqf : Squarefree u) (hu_ne_zero : u ≠ 0)
    (hy : max 2 (max m u.natAbs) ≤ y) :
    finiteArtinSum m u y =
      (∏ q ∈ Nat.primesLE y, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) *
        powerCorr m * entangleCorr m u := by
  classical
  let R := Nat.primesLE y
  let f : ℕ → ℝ := fun q =>
    if q ∣ m then -(1 : ℝ) / ((q : ℝ) - 1) else -(1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
  have hR_pr : ∀ q ∈ R, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  -- For any S ⊆ R, (-1)^|S| / (totient (∏ S) * (∏ S / gcd (∏ S) m)) = ∏ q ∈ S, f q
  have hprod_f : ∀ S ∈ R.powerset,
      (-1 : ℝ) ^ S.card /
          (((Nat.totient (∏ q ∈ S, q) * ((∏ q ∈ S, q) / Nat.gcd (∏ q ∈ S, q) m) : ℕ)) : ℝ) =
        ∏ q ∈ S, f q := by
    intro S hS_pow
    have hS_sub : S ⊆ R := Finset.mem_powerset.mp hS_pow
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hR_pr q (hS_sub hq)
    rw [prod_primes_totient hS_pr, prod_primes_div_gcd hS_pr m]
    have hden_eq :
        (((∏ q ∈ S, (q - 1)) * (∏ q ∈ S.filter (fun q => ¬ q ∣ m), q) : ℕ) : ℝ) =
          ∏ q ∈ S, (if q ∣ m then ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 1)) := by
      push_cast
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ∣ m)
        (fun q => if q ∣ m then ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 1))]
      have h1 : ∏ q ∈ S.filter (fun q => q ∣ m),
          (if q ∣ m then ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 1)) =
          ∏ q ∈ S.filter (fun q => q ∣ m), ((q : ℝ) - 1) :=
        Finset.prod_congr rfl fun q hq => by simp [(Finset.mem_filter.mp hq).2]
      have h2 : ∏ q ∈ S.filter (fun q => ¬ q ∣ m),
          (if q ∣ m then ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 1)) =
          (∏ q ∈ S.filter (fun q => ¬ q ∣ m), ((q : ℝ) - 1)) *
          (∏ q ∈ S.filter (fun q => ¬ q ∣ m), (q : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        simp [(Finset.mem_filter.mp hq).2]; ring
      rw [h1, h2, ← mul_assoc,
        Finset.prod_filter_mul_prod_filter_not S (fun q => q ∣ m) (fun q => ((q : ℝ) - 1))]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Nat.cast_sub (hS_pr q hq).one_lt.le, Nat.cast_one]
    rw [hden_eq]
    have hnum_eq : (-1 : ℝ) ^ S.card = ∏ _q ∈ S, (-1 : ℝ) := by simp
    rw [hnum_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    dsimp only [f]
    split_ifs <;> ring
  -- Factor ∏ q ∈ R, (1 + f q) = (∏ q ∈ R, (1 - 1/(q*(q-1)))) * powerCorr m
  have hbase_prod :
      (∏ q ∈ R, (1 + f q)) =
        (∏ q ∈ R, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) * powerCorr m := by
    have hm_sub : m.primeFactors ⊆ R := fun q hq => by
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      have hm_pos : 0 < m := by
        rcases hmodd with ⟨k, rfl⟩; omega
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd hm_pos hdvd).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hy), hpr⟩
    have hsplit1 : ∏ q ∈ R, (1 + f q) =
        (∏ q ∈ R \ m.primeFactors, (1 + f q)) * (∏ q ∈ m.primeFactors, (1 + f q)) :=
      (Finset.prod_sdiff hm_sub).symm
    have hsplit2 : ∏ q ∈ R, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) =
        (∏ q ∈ R \ m.primeFactors, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) *
          (∏ q ∈ m.primeFactors, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) :=
      (Finset.prod_sdiff hm_sub).symm
    rw [hsplit1, hsplit2, mul_assoc]
    congr 1
    · refine Finset.prod_congr rfl fun q hq => ?_
      have hnotm : ¬ q ∣ m := by
        intro hdvd
        have hqR := (Finset.mem_sdiff.mp hq).1
        have hm0 : m ≠ 0 := by rcases hmodd with ⟨k, rfl⟩; omega
        exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primeFactors.mpr ⟨hR_pr q hqR, hdvd, hm0⟩)
      simp only [f, hnotm, ↓reduceIte]
      ring
    · unfold powerCorr
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      have hq3 : (3 : ℝ) ≤ q := by
        have hne2 : q ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr hdvd)
        exact_mod_cast (show 3 ≤ q by have := hpr.two_le; omega)
      have hden1 : (q : ℝ) ≠ 0 := by linarith
      have hden2 : (q : ℝ) - 1 ≠ 0 := by linarith
      have hden3 : (q : ℝ) ^ 2 - (q : ℝ) - 1 ≠ 0 := by nlinarith
      simp only [f, hdvd, ↓reduceIte]
      rw [neg_div, ← sub_eq_add_neg, one_sub_div hden2, one_sub_div (mul_ne_zero hden1 hden2),
        div_mul_div_comm, div_eq_div_iff hden2 (mul_ne_zero (mul_ne_zero hden1 hden2) hden3)]
      ring
  -- Now split on u % 4 = 1
  unfold finiteArtinSum entangleCorr
  by_cases hmod : u % 4 = 1
  · simp only [hmod, ↓reduceIte]
    -- T = insert 2 u.natAbs.primeFactors ⊆ R
    let T : Finset ℕ := insert 2 u.natAbs.primeFactors
    have hu_odd : Odd u.natAbs := by
      have h2 : ¬ (2 : ℤ) ∣ u := by omega
      have h2n : ¬ 2 ∣ u.natAbs := fun h => h2 (Int.natCast_dvd.mpr h)
      exact Nat.odd_iff.mpr (by omega)
    have h2_not_u : 2 ∉ u.natAbs.primeFactors := fun h =>
      (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
    have hT_sub : T ⊆ R := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Nat.mem_primesLE.mpr ⟨(le_max_left _ _).trans hy, Nat.prime_two⟩
      · have hpr := Nat.prime_of_mem_primeFactors hq'
        have hdvd := Nat.dvd_of_mem_primeFactors hq'
        have hupos : 0 < u.natAbs := Int.natAbs_pos.mpr hu_ne_zero
        exact Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd hupos hdvd).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hy), hpr⟩
    have hT_iff : ∀ S ∈ R.powerset, (2 ∣ ∏ q ∈ S, q ∧ u.natAbs ∣ ∏ q ∈ S, q) ↔ T ⊆ S := by
      intro S hS_pow
      have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hR_pr q (Finset.mem_powerset.mp hS_pow hq)
      have hu_sqf_nat : Squarefree u.natAbs := Int.squarefree_natAbs.mpr hu_sqf
      constructor
      · rintro ⟨h2d, hud⟩ q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact (prime_dvd_prod_primes_iff hS_pr Nat.prime_two).mp h2d
        · exact (prime_dvd_prod_primes_iff hS_pr (Nat.prime_of_mem_primeFactors hq')).mp
            ((Nat.dvd_of_mem_primeFactors hq').trans hud)
      · intro hTS
        refine ⟨Finset.dvd_prod_of_mem _ (hTS (Finset.mem_insert_self 2 _)), ?_⟩
        rw [← Nat.prod_primeFactors_of_squarefree hu_sqf_nat]
        exact Finset.prod_primes_dvd _
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
          (fun q hq => Finset.dvd_prod_of_mem _ (hTS (Finset.mem_insert_of_mem hq)))
    -- Rewrite each term: when T ⊆ S, kummerDeg = (tot * k1) / 2 with 2 ∣ tot * k1, so 1/deg = 2/(tot*k1)
    have hterm_split : ∀ S ∈ R.powerset,
        (-1 : ℝ) ^ S.card / (kummerDeg m u (∏ q ∈ S, q) : ℝ) =
          (∏ q ∈ S, f q) + if T ⊆ S then ∏ q ∈ S, f q else 0 := by
      intro S hS_pow
      have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hR_pr q (Finset.mem_powerset.mp hS_pow hq)
      rw [← hprod_f S hS_pow]
      unfold kummerDeg
      by_cases hTS : T ⊆ S
      · have hcond : u % 4 = 1 ∧ 2 ∣ ∏ q ∈ S, q ∧ u.natAbs ∣ ∏ q ∈ S, q :=
          ⟨hmod, (hT_iff S hS_pow).mpr hTS⟩
        simp only [hcond, and_self, ↓reduceIte, hTS]
        -- 2 ∣ totient (∏ S) * ((∏ S) / gcd (∏ S) m) because 2 ∣ ∏ S and Odd m ⇒ 2 ∣ (∏ S) / gcd
        have h2ndvd_g : ¬ 2 ∣ Nat.gcd (∏ q ∈ S, q) m := fun h =>
          (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr (h.trans (Nat.gcd_dvd_right _ _)))
        have h2_k1 : 2 ∣ (∏ q ∈ S, q) / Nat.gcd (∏ q ∈ S, q) m := by
          have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (∏ q ∈ S, q) m)
          have h2p : 2 ∣ Nat.gcd (∏ q ∈ S, q) m * ((∏ q ∈ S, q) / Nat.gcd (∏ q ∈ S, q) m) :=
            hmul.symm ▸ hcond.2.1
          exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2p |>.resolve_left h2ndvd_g
        have h2_prod : 2 ∣ Nat.totient (∏ q ∈ S, q) * ((∏ q ∈ S, q) / Nat.gcd (∏ q ∈ S, q) m) :=
          dvd_mul_of_dvd_right h2_k1 _
        rw [Nat.cast_div h2_prod (by norm_num), Nat.cast_ofNat]
        ring
      · have hnot : ¬ (u % 4 = 1 ∧ 2 ∣ ∏ q ∈ S, q ∧ u.natAbs ∣ ∏ q ∈ S, q) :=
          fun hc => hTS ((hT_iff S hS_pow).mp hc.2)
        simp [hnot, hTS]
    rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
    have hsum1 : ∑ S ∈ R.powerset, ∏ q ∈ S, f q = ∏ q ∈ R, (1 + f q) :=
      (Finset.prod_one_add R).symm
    have hsum2 : ∑ S ∈ R.powerset, (if T ⊆ S then ∏ q ∈ S, f q else 0) =
        (∏ q ∈ T, f q) * ∏ q ∈ R \ T, (1 + f q) := by
      rw [← Finset.sum_filter, Finset.prod_one_add (R \ T), Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, _⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSp) subset_rfl)
      · intro S1 hS1 S2 hS2 heq
        have hT1 := (Finset.mem_filter.mp hS1).2
        have hT2 := (Finset.mem_filter.mp hS2).2
        rw [← Finset.union_sdiff_of_subset hT1, ← Finset.union_sdiff_of_subset hT2, heq]
      · intro A hA
        have hAsub := Finset.mem_powerset.mp hA
        refine ⟨T ∪ A, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hT_sub (hAsub.trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩, ?_⟩
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxT | hxA, hxnT⟩
          · exact (hxnT hxT).elim
          · exact hxA
        · intro hxA
          exact ⟨Or.inr hxA, (Finset.mem_sdiff.mp (hAsub hxA)).2⟩
      · intro S hS
        have hTS := (Finset.mem_filter.mp hS).2
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTS]
    rw [hsum1, hsum2, ← hbase_prod]
    -- Show (∏ R, 1+f) + (∏ T, f) * (∏ R\T, 1+f) = (∏ R, 1+f) * (1 - ...)
    have h1pf_ne : ∀ q ∈ T, 1 + f q ≠ 0 := by
      intro q hq
      have hpr := hR_pr q (hT_sub hq)
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · have h2nm : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h)
        simp [f, h2nm]; norm_num
      · have hq3 : (3 : ℝ) ≤ q := by
          have hne2 : q ≠ 2 := fun h => h2_not_u (h ▸ hq')
          exact_mod_cast (show 3 ≤ q by have := hpr.two_le; omega)
        dsimp only [f]
        split_ifs
        · have : (q : ℝ) - 1 ≥ 2 := by linarith
          have : 1 / ((q : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          rw [neg_div]; linarith
        · have : (q : ℝ) * ((q : ℝ) - 1) ≥ 6 := by nlinarith
          have : 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) this
          rw [neg_div]; linarith
    have hprod_T_ne : (∏ q ∈ T, (1 + f q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1pf_ne
    have hfactor : (∏ q ∈ R, (1 + f q)) + (∏ q ∈ T, f q) * ∏ q ∈ R \ T, (1 + f q) =
        (∏ q ∈ R, (1 + f q)) * (1 + ∏ q ∈ T, f q / (1 + f q)) := by
      rw [mul_add, mul_one, Finset.prod_div_distrib, ← Finset.prod_sdiff hT_sub (f := fun q => 1 + f q)]
      field_simp [hprod_T_ne]
    rw [hfactor]
    congr 1
    -- Evaluate ∏ q ∈ T, f q / (1 + f q) = - (∏ gcd) * (∏ sdiff)
    have h2nm : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h)
    have hf2 : f 2 / (1 + f 2) = -1 := by simp [f, h2nm]; norm_num
    rw [show T = insert 2 u.natAbs.primeFactors from rfl, Finset.prod_insert h2_not_u, hf2]
    have hg_eq : (u.natAbs.gcd m).primeFactors = u.natAbs.primeFactors ∩ m.primeFactors := by
      ext p
      simp only [Finset.mem_inter, Nat.mem_primeFactors]
      have hm0 : m ≠ 0 := by rcases hmodd with ⟨k, rfl⟩; omega
      have hu0 : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu_ne_zero
      have hg0 : u.natAbs.gcd m ≠ 0 := Nat.gcd_ne_zero_left hu0
      exact ⟨fun ⟨hp, hdg, _⟩ => ⟨⟨hp, hdg.trans (Nat.gcd_dvd_left _ _), hu0⟩,
          ⟨hp, hdg.trans (Nat.gcd_dvd_right _ _), hm0⟩⟩,
        fun ⟨⟨hp, hdu, _⟩, ⟨_, hdm, _⟩⟩ => ⟨hp, Nat.dvd_gcd hdu hdm, hg0⟩⟩
    have hpart : u.natAbs.primeFactors =
        (u.natAbs.primeFactors ∩ m.primeFactors) ∪ (u.natAbs.primeFactors \ m.primeFactors) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (u.natAbs.primeFactors ∩ m.primeFactors)
        (u.natAbs.primeFactors \ m.primeFactors) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hprod_u : ∏ q ∈ u.natAbs.primeFactors, f q / (1 + f q) =
        (∏ p ∈ (u.natAbs.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
        (∏ p ∈ u.natAbs.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)) := by
      conv_lhs => rw [hpart]
      rw [Finset.prod_union hdisj, hg_eq]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hp_u := (Finset.mem_inter.mp hp).1
        have hp_m := (Finset.mem_inter.mp hp).2
        have hpr := Nat.prime_of_mem_primeFactors hp_u
        have hdm := Nat.dvd_of_mem_primeFactors hp_m
        have hp3 : (3 : ℝ) ≤ p := by
          have hne2 : p ≠ 2 := fun h => h2_not_u (h ▸ hp_u)
          exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
        simp only [f, hdm, ↓reduceIte]
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (2 : ℝ) - (p : ℝ) ≠ 0 := by linarith
        have h2' : -2 + (p : ℝ) ≠ 0 := by linarith
        have h1pf : (1 : ℝ) + -1 / ((p : ℝ) - 1) ≠ 0 := by
          rw [neg_div]; have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith); linarith
        rw [div_eq_div_iff h1pf h2]
        field_simp [h1]
        ring
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hp_u := (Finset.mem_sdiff.mp hp).1
        have hp_nm := (Finset.mem_sdiff.mp hp).2
        have hpr := Nat.prime_of_mem_primeFactors hp_u
        have hm0 : m ≠ 0 := by rcases hmodd with ⟨k, rfl⟩; omega
        have hndm : ¬ p ∣ m := fun h => hp_nm (Nat.mem_primeFactors.mpr ⟨hpr, h, hm0⟩)
        have hp3 : (3 : ℝ) ≤ p := by
          have hne2 : p ≠ 2 := fun h => h2_not_u (h ▸ hp_u)
          exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
        simp only [f, hndm, ↓reduceIte]
        have h1 : (p : ℝ) ≠ 0 := by linarith
        have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h3 : (1 : ℝ) + (p : ℝ) - (p : ℝ) ^ 2 ≠ 0 := by nlinarith
        have h1pf : (1 : ℝ) + -1 / ((p : ℝ) * ((p : ℝ) - 1)) ≠ 0 := by
          rw [neg_div]; have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by nlinarith); linarith
        rw [div_eq_div_iff h1pf h3]
        field_simp [h1, h2]
        ring
    rw [hprod_u]
    ring
  · simp only [hmod, ↓reduceIte, mul_one]
    have hterm_eq : ∀ S ∈ R.powerset,
        (-1 : ℝ) ^ S.card / (kummerDeg m u (∏ q ∈ S, q) : ℝ) = ∏ q ∈ S, f q := by
      intro S hS_pow
      rw [← hprod_f S hS_pow]
      simp [kummerDeg, hmod]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.prod_one_add R, hbase_prod]

lemma euler_product_tendsto {m : ℕ} {u : ℤ} (hmodd : Odd m) (hu_sqf : Squarefree u)
    (hu_ne_zero : u ≠ 0) :
    Tendsto (fun y : ℕ => finiteArtinSum m u y) atTop (nhds (artinDensity m u)) := by
  unfold artinDensity
  have h1 : Tendsto (fun y : ℕ =>
      (∏ q ∈ Nat.primesLE y, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) *
        powerCorr m * entangleCorr m u)
      atTop (nhds (artinConst * powerCorr m * entangleCorr m u)) :=
    (prod_primesLE_tendsto_artinConst.mul_const (powerCorr m)).mul_const (entangleCorr m u)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (max m u.natAbs))] with y hy
  exact (finiteArtinSum_eq_prod hmodd hu_sqf hu_ne_zero hy).symm

/-! ## Step 3e: Unified Hooley Master Theorem -/

theorem hooley_artin_master (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp)
    {a b u : ℤ} {m : ℕ}
    (ha : 1 < |a|) (hnsq : ¬ IsSquare a)
    (hm1 : 1 ≤ m) (hmodd : Odd m) (hab : a = b ^ m)
    (hb : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, b ≠ v ^ q)
    (hu_sqf : Squarefree u) (hau : ∃ c : ℤ, a = u * c ^ 2) :
    Tendsto (fun N : ℕ =>
      let P := (Finset.range N).filter Nat.Prime
      ((P.filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) / P.card)
      atTop (nhds (artinDensity m u)) := by
  classical
  have hu_ne_zero : u ≠ 0 := by
    obtain ⟨c, hc⟩ := hau
    intro hu0; rw [hu0, zero_mul] at hc; rw [hc] at ha; norm_num at ha
  -- First prove convergence along primesIcc X
  have hIcc : Tendsto (fun X : ℕ =>
      (((primesIcc X).filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) /
        ((primesIcc X).card : ℝ))
      atTop (nhds (artinDensity m u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    have heuler := (euler_product_tendsto hmodd hu_sqf hu_ne_zero).comp tendsto_hooleyCutoff_atTop
    have hpi_atTop : Tendsto (fun X : ℕ => ((primesIcc X).card : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      have hdiv : Tendsto (fun X : ℕ => (X : ℝ) * Real.log 2 / Real.log X) atTop atTop := by
        have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
        have hcomp := (h0.comp tendsto_natCast_atTop_atTop)
        rw [Filter.tendsto_atTop_atTop]
        intro B
        have hB : 0 < Real.log 2 / (max 1 B) := by positivity
        refine Filter.eventually_atTop.mp ?_
        filter_upwards [eventually_ge_atTop 4, hcomp.eventually (eventually_lt_nhds hB)] with X hX hlt
        have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
        have hlpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
        simp only [Function.comp_apply, Real.rpow_one] at hlt
        have h1 : Real.log X * max 1 B < (X : ℝ) * Real.log 2 := by
          have := mul_lt_mul_of_pos_right hlt (mul_pos hXpos (show 0 < max 1 B by positivity))
          field_simp [hXpos.ne', (show (max 1 B : ℝ) ≠ 0 by positivity)] at this
          linarith
        have h2 : B ≤ max 1 B := le_max_right _ _
        rw [le_div_iff₀ hlpos]
        nlinarith [hlpos]
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdiv.eventually (eventually_ge_atTop M))
      refine ⟨max 4 N, fun X hX => ?_⟩
      have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
      have hlpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hcheb := chebyshev_primesIcc_lower hX4
      have hM := hN X ((le_max_right _ _).trans hX)
      have h1 : M * Real.log X ≤ (X : ℝ) * Real.log 2 := (le_div_iff₀ hlpos).mp hM
      exact le_of_mul_le_mul_right (h1.trans hcheb) hlpos
    have hbad_small : ∀ᶠ X : ℕ in atTop,
        ((a.natAbs : ℝ) + 1) ≤ (ε / 4) * ((primesIcc X).card : ℝ) := by
      filter_upwards [hpi_atTop.eventually (eventually_ge_atTop (((a.natAbs : ℝ) + 1) / (ε / 4)))] with X hX
      have := (div_le_iff₀ hε4).mp hX
      linarith
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [
      eventually_ge_atTop 4,
      small_primes_approx hSplit ha hnsq hm1 hmodd hab hb hu_sqf hau hε4,
      hooley_tails_o_pi hSplit hMV hHuge ha hnsq hm1 hmodd hab hb hu_sqf hau hε4,
      heuler.eventually (Metric.ball_mem_nhds _ hε4),
      hbad_small
    ] with X hX4 hsmall htail heul hbad
    rw [Real.dist_eq]
    have hpi_pos : 0 < ((primesIcc X).card : ℝ) := by
      have hcheb := chebyshev_primesIcc_lower hX4
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      have hlpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    let U := (primesIcc X).filter (fun p : ℕ => ¬ (p : ℤ) ∣ a)
    let Good := (primesIcc X).filter (fun p => orderOf (a : ZMod p) = p - 1)
    let UGood := U.filter (fun p => orderOf (a : ZMod p) = p - 1)
    let USmall := U.filter (fun p => ∀ q ∈ Nat.primesLE (hooleyCutoff X), ¬ offender a q p)
    let Tail := (primesIcc X).filter (fun p => ∃ q : ℕ, q.Prime ∧ hooleyCutoff X < q ∧ offender a q p)
    -- Step 1: |Good.card - UGood.card| ≤ a.natAbs
    have ha_pos : 0 < a.natAbs := by
      rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hGood_U : |(Good.card : ℝ) - (UGood.card : ℝ)| ≤ (a.natAbs : ℝ) := by
      have hsub : UGood ⊆ Good := by
        intro p hp
        obtain ⟨hU, hord⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, hord⟩
      have hdiff_sub : Good \ UGood ⊆ Finset.Icc 1 a.natAbs := by
        intro p hp
        obtain ⟨hG, hnU⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hp_mem, hord⟩ := Finset.mem_filter.mp hG
        have hp_pr := (mem_primesIcc.mp hp_mem).2
        have hdvd : (p : ℤ) ∣ a := by
          by_contra hndvd
          exact hnU (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hndvd⟩, hord⟩)
        have hdvd_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
        exact Finset.mem_Icc.mpr ⟨hp_pr.pos, Nat.le_of_dvd ha_pos hdvd_nat⟩
      have hle_diff : (Good \ UGood).card ≤ a.natAbs :=
        (Finset.card_le_card hdiff_sub).trans (by simp)
      have hcard_eq : Good.card = UGood.card + (Good \ UGood).card :=
        (Finset.card_sdiff_add_card_eq_card hsub).symm.trans (add_comm _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hsub)))]
      have : (Good.card : ℝ) - (UGood.card : ℝ) = ((Good \ UGood).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hcard_eq
        push_cast at this; linarith
      rw [this]
      exact_mod_cast hle_diff
    -- Step 2: UGood ⊆ USmall and USmall \ UGood ⊆ Tail
    have hUG_sub : UGood ⊆ USmall := by
      intro p hp
      obtain ⟨hU, hord⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp_mem, hndvd⟩ := Finset.mem_filter.mp hU
      have hp_pr := (mem_primesIcc.mp hp_mem).2
      refine Finset.mem_filter.mpr ⟨hU, fun q hq => ?_⟩
      exact (primRoot_iff_no_offender hp_pr hndvd).mp hord q (Nat.mem_primesLE.mp hq).2
    have hUS_diff : USmall \ UGood ⊆ Tail := by
      intro p hp
      obtain ⟨hS, hnG⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hU, hno_le⟩ := Finset.mem_filter.mp hS
      obtain ⟨hp_mem, hndvd⟩ := Finset.mem_filter.mp hU
      have hp_pr := (mem_primesIcc.mp hp_mem).2
      have hne_ord : orderOf (a : ZMod p) ≠ p - 1 := fun h => hnG (Finset.mem_filter.mpr ⟨hU, h⟩)
      have hex : ∃ q : ℕ, q.Prime ∧ offender a q p := by
        by_contra hno
        push Not at hno
        exact hne_ord ((primRoot_iff_no_offender hp_pr hndvd).mpr hno)
      obtain ⟨q, hq_pr, hoff⟩ := hex
      have hq_gt : hooleyCutoff X < q := by
        by_contra hle
        exact hno_le q (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, hq_pr⟩) hoff
      exact Finset.mem_filter.mpr ⟨hp_mem, q, hq_pr, hq_gt, hoff⟩
    have hUG_US : |(UGood.card : ℝ) - (USmall.card : ℝ)| ≤ (Tail.card : ℝ) := by
      have hcard_eq : USmall.card = UGood.card + (USmall \ UGood).card :=
        (Finset.card_sdiff_add_card_eq_card hUG_sub).symm.trans (add_comm _ _)
      have hle_tail : (USmall \ UGood).card ≤ Tail.card := Finset.card_le_card hUS_diff
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card hUG_sub)))]
      have : (USmall.card : ℝ) - (UGood.card : ℝ) = ((USmall \ UGood).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hcard_eq
        push_cast at this; linarith
      rw [this]
      exact_mod_cast hle_tail
    -- Combine all 4 pieces via triangle inequality!
    have heul' : |finiteArtinSum m u (hooleyCutoff X) - artinDensity m u| < ε / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using heul
    have hnum_bound :
        |(Good.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| <
          ε * ((primesIcc X).card : ℝ) := by
      have h1 : |(Good.card : ℝ) - (UGood.card : ℝ)| ≤ (ε / 4) * ((primesIcc X).card : ℝ) :=
        hGood_U.trans (by linarith)
      have h2 : |(UGood.card : ℝ) - (USmall.card : ℝ)| ≤ (ε / 4) * ((primesIcc X).card : ℝ) :=
        hUG_US.trans htail
      have h3 : |(USmall.card : ℝ) - finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ)| ≤
          (ε / 4) * ((primesIcc X).card : ℝ) := hsmall
      have h4 : |finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ) -
          artinDensity m u * ((primesIcc X).card : ℝ)| < (ε / 4) * ((primesIcc X).card : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos hpi_pos]
        exact mul_lt_mul_of_pos_right heul' hpi_pos
      have htri :
          |(Good.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| ≤
            |(Good.card : ℝ) - UGood.card| +
            |(UGood.card : ℝ) - USmall.card| +
            |(USmall.card : ℝ) - finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ)| +
            |finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ) -
              artinDensity m u * ((primesIcc X).card : ℝ)| := by
        have hstep1 : |(Good.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| ≤
            |(Good.card : ℝ) - UGood.card| + |(UGood.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| :=
          abs_sub_le _ _ _
        have hstep2 : |(UGood.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| ≤
            |(UGood.card : ℝ) - USmall.card| + |(USmall.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| :=
          abs_sub_le _ _ _
        have hstep3 : |(USmall.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)| ≤
            |(USmall.card : ℝ) - finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ)| +
            |finiteArtinSum m u (hooleyCutoff X) * ((primesIcc X).card : ℝ) -
              artinDensity m u * ((primesIcc X).card : ℝ)| :=
          abs_sub_le _ _ _
        linarith only [hstep1, hstep2, hstep3]
      linarith only [h1, h2, h3, h4, htri]
    have hdiv_eq : (Good.card : ℝ) / ((primesIcc X).card : ℝ) - artinDensity m u =
        ((Good.card : ℝ) - artinDensity m u * ((primesIcc X).card : ℝ)) / ((primesIcc X).card : ℝ) := by
      field_simp [hpi_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hpi_pos, div_lt_iff₀ hpi_pos]
    exact hnum_bound
  -- Shift N ↦ N - 1 via primesRange_eq_primesIcc
  have hshift : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun N hN => by omega⟩
  refine (hIcc.comp hshift).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  dsimp only [Function.comp_apply]
  have hP : (Finset.range N).filter Nat.Prime = primesIcc (N - 1) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, mem_primesIcc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.two_le, by omega⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨by omega, h2⟩⟩
  simp only [hP]

/-! ## Step 3f: The Four Frozen Artin Theorems -/

/-- Target 1 (`L-math-encyclopedia-artin-constant-nonpower`, 164 pts). -/
theorem artin_constant_nonpower (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp) :
    ∀ a u b : ℤ, a = u * b ^ 2 → (∀ (v : ℤ) (j : ℕ), j ≠ 1 → a ≠ v ^ j) →
      Squarefree u → u % 4 ≠ 1 →
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) / P.card
      let A := ∏' p : Nat.Primes, (1 - 1 / ((p.val : ℝ) * (p.val - 1)))
      Filter.Tendsto rate Filter.atTop (nhds A) := by
  intro a u b hau hnonpow hu_sqf hu_mod
  have ha_abs : 1 < |a| := by
    by_contra hle
    have hle' : |a| ≤ 1 := not_lt.mp hle
    rw [abs_le] at hle'
    have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact hnonpow (-1) 3 (by decide) (by norm_num)
    · exact hnonpow 0 2 (by decide) (by norm_num)
    · exact hnonpow 1 2 (by decide) (by norm_num)
  have hnsq : ¬ IsSquare a := by
    rintro ⟨v, hv⟩
    exact hnonpow v 2 (by decide) (by rw [hv, sq])
  have hmain := hooley_artin_master hSplit hMV hHuge (a := a) (b := a) (u := u) (m := 1)
    ha_abs hnsq le_rfl odd_one (pow_one a).symm
    (fun q hq _ v => hnonpow v q hq.ne_one) hu_sqf ⟨b, hau⟩
  have hdens : artinDensity 1 u = artinConst := by
    simp [artinDensity, powerCorr_one, entangleCorr, hu_mod]
  simpa only [hdens, artinConst] using hmain

/-- Target 2 (`L-math-encyclopedia-artin-power-plain`, 164 pts). -/
theorem artin_power_plain (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp) :
    ∀ b m : ℕ, (∀ u v : ℕ, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
      let d := b.factorization.prod (fun p e : ℕ => p ^ (e % 2))
      d % 4 ≠ 1 →
      let a : ℤ := ↑(b ^ m)
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) / P.card
      let A := ∏' p : Nat.Primes, (1 - 1 / ((p.val : ℝ) * (p.val - 1)))
      let B := ∏ p ∈ m.primeFactors, (p : ℝ) * (p - 2) / (p ^ 2 - (p : ℝ) - 1)
      Filter.Tendsto rate Filter.atTop (nhds (A * B)) := by
  intro b m hb hm1 hmodd d hd_mod a
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · exact hb 2 0 (by decide) (by norm_num)
    · exact hb 2 1 (by decide) (by norm_num)
  have ha_abs : 1 < |a| := by
    have h4 : 2 ≤ b ^ m := le_trans hb2 (Nat.le_self_pow (by omega) b)
    dsimp only [a]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 < b ^ m by omega)
  have hnsq : ¬ IsSquare a := by
    rintro ⟨v, hv⟩
    have hnat : b ^ m = v.natAbs ^ 2 := by
      have := congrArg Int.natAbs hv
      simpa [a, sq, Int.natAbs_mul] using this
    -- Since Odd m and b^m = (v.natAbs)^2, every prime exponent of b is even, so b is a square!
    obtain ⟨hd_sqf, c0, hc0⟩ := nat_sqfree_decomp b (by omega)
    change Squarefree d at hd_sqf
    change b = d * c0 ^ 2 at hc0
    have hd_eq1 : d = 1 := by
      by_contra hd1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hodd_b : Odd (b.factorization p) := by
        have h1 : b.factorization p = d.factorization p + 2 * c0.factorization p := by
          have hc0_ne : c0 ≠ 0 := by
            intro h0; rw [h0] at hc0; simp at hc0; omega
          have hd_ne : d ≠ 0 := by
            intro h0; rw [h0] at hc0; simp at hc0; omega
          rw [hc0, Nat.factorization_mul hd_ne (pow_ne_zero 2 hc0_ne),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hd_val : d.factorization p = 1 := by
          have hd_ne : d ≠ 0 := by intro h0; rw [h0] at hc0; simp at hc0; omega
          have hge1 : 1 ≤ d.factorization p :=
            (hp.dvd_iff_one_le_factorization hd_ne).mp hpd
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : p ^ 2 ∣ d := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hd_ne).mp
              (fun q => by
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization]
                by_cases hqp : q = p
                · subst hqp; simp; omega
                · simp [Finsupp.single_eq_of_ne hqp])
            exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp) (by simpa [sq] using h2)
          omega
        rw [h1, hd_val]
        exact ⟨c0.factorization p, by ring⟩
      have hbm_even : Even ((b ^ m).factorization p) := by
        rw [hnat, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact even_two_mul _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hbm_even
      exact (Nat.not_even_iff_odd.mpr (hmodd.mul hodd_b)) hbm_even
    rw [hd_eq1, one_mul] at hc0
    exact hb 2 c0 (by decide) hc0
  have hb_odd_nonpow : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, (b : ℤ) ≠ v ^ q := by
    intro q hq hqodd v hbv
    have hv_nonneg : 0 ≤ v := by
      by_contra hneg
      push Not at hneg
      have hpow_neg : v ^ q < 0 := hqodd.pow_neg hneg
      have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
      omega
    have hnat : b = v.natAbs ^ q := by
      have := congrArg Int.natAbs hbv
      simpa using this
    exact hb q v.natAbs hq.one_lt hnat
  obtain ⟨hd_sqf, c0, hc0⟩ := nat_sqfree_decomp b (by omega)
  change Squarefree d at hd_sqf
  change b = d * c0 ^ 2 at hc0
  obtain ⟨k, hk⟩ := hmodd
  have hau : ∃ c : ℤ, a = (d : ℤ) * c ^ 2 := by
    refine ⟨↑(d ^ k * c0 ^ m), ?_⟩
    have hnat : b ^ m = d * (d ^ k * c0 ^ m) ^ 2 := by
      rw [hc0, mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ',
        show k * 2 + 1 = m by omega, mul_comm 2 m, pow_mul]
    dsimp only [a]
    exact_mod_cast hnat
  have hmain := hooley_artin_master hSplit hMV hHuge (a := a) (b := (b : ℤ)) (u := (d : ℤ)) (m := m)
    ha_abs hnsq (by omega) ⟨k, hk⟩ (by simp [a]) hb_odd_nonpow
    (Int.squarefree_natCast.mpr hd_sqf) hau
  have hmod_int : (d : ℤ) % 4 ≠ 1 := by omega
  have hdens : artinDensity m (d : ℤ) = artinConst * powerCorr m := by
    simp [artinDensity, entangleCorr, hmod_int]
  simpa only [hdens, artinConst, powerCorr] using hmain

/-- Target 3 (`L-math-encyclopedia-artin-power-entangled`, 164 pts). -/
theorem artin_power_entangled (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp) :
    ∀ b m : ℕ, (∀ u v : ℕ, 1 < u → b ≠ v ^ u) → 1 < m → Odd m →
      let d := b.factorization.prod (fun p e : ℕ => p ^ (e % 2))
      d % 4 = 1 →
      let a : ℤ := ↑(b ^ m)
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) / P.card
      let A := ∏' p : Nat.Primes, (1 - 1 / ((p.val : ℝ) * (p.val - 1)))
      let B := ∏ p ∈ m.primeFactors, (p : ℝ) * (p - 2) / (p ^ 2 - (p : ℝ) - 1)
      let E := 1 - (∏ p ∈ (d.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
        (∏ p ∈ d.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - p ^ 2))
      Filter.Tendsto rate Filter.atTop (nhds (A * B * E)) := by
  intro b m hb hm1 hmodd d hd_mod a
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl
    · exact hb 2 0 (by decide) (by norm_num)
    · exact hb 2 1 (by decide) (by norm_num)
  have ha_abs : 1 < |a| := by
    have h4 : 2 ≤ b ^ m := le_trans hb2 (Nat.le_self_pow (by omega) b)
    dsimp only [a]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 < b ^ m by omega)
  obtain ⟨hd_sqf, c0, hc0⟩ := nat_sqfree_decomp b (by omega)
  change Squarefree d at hd_sqf
  change b = d * c0 ^ 2 at hc0
  have hnsq : ¬ IsSquare a := by
    rintro ⟨v, hv⟩
    have hnat : b ^ m = v.natAbs ^ 2 := by
      have := congrArg Int.natAbs hv
      simpa [a, sq, Int.natAbs_mul] using this
    have hd_eq1 : d = 1 := by
      by_contra hd1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hodd_b : Odd (b.factorization p) := by
        have hc0_ne : c0 ≠ 0 := by intro h0; rw [h0] at hc0; simp at hc0; omega
        have hd_ne : d ≠ 0 := by intro h0; rw [h0] at hc0; simp at hc0; omega
        have h1 : b.factorization p = d.factorization p + 2 * c0.factorization p := by
          rw [hc0, Nat.factorization_mul hd_ne (pow_ne_zero 2 hc0_ne),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hd_val : d.factorization p = 1 := by
          have hge1 : 1 ≤ d.factorization p := (hp.dvd_iff_one_le_factorization hd_ne).mp hpd
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have h2 : p ^ 2 ∣ d := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hd_ne).mp
              (fun q => by
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization]
                by_cases hqp : q = p
                · subst hqp; simp; omega
                · simp [Finsupp.single_eq_of_ne hqp])
            exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp) (by simpa [sq] using h2)
          omega
        rw [h1, hd_val]; exact ⟨c0.factorization p, by ring⟩
      have hbm_even : Even ((b ^ m).factorization p) := by
        rw [hnat, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact even_two_mul _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hbm_even
      exact (Nat.not_even_iff_odd.mpr (hmodd.mul hodd_b)) hbm_even
    rw [hd_eq1, one_mul] at hc0
    exact hb 2 c0 (by decide) hc0
  have hb_odd_nonpow : ∀ q : ℕ, q.Prime → Odd q → ∀ v : ℤ, (b : ℤ) ≠ v ^ q := by
    intro q hq hqodd v hbv
    have hv_nonneg : 0 ≤ v := by
      by_contra hneg
      push Not at hneg
      have hpow_neg : v ^ q < 0 := hqodd.pow_neg hneg
      have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
      omega
    have hnat : b = v.natAbs ^ q := by
      have := congrArg Int.natAbs hbv
      simpa using this
    exact hb q v.natAbs hq.one_lt hnat
  obtain ⟨k, hk⟩ := hmodd
  have hau : ∃ c : ℤ, a = (d : ℤ) * c ^ 2 := by
    refine ⟨↑(d ^ k * c0 ^ m), ?_⟩
    have hnat : b ^ m = d * (d ^ k * c0 ^ m) ^ 2 := by
      rw [hc0, mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ',
        show k * 2 + 1 = m by omega, mul_comm 2 m, pow_mul]
    dsimp only [a]
    exact_mod_cast hnat
  have hmain := hooley_artin_master hSplit hMV hHuge (a := a) (b := (b : ℤ)) (u := (d : ℤ)) (m := m)
    ha_abs hnsq (by omega) ⟨k, hk⟩ (by simp [a]) hb_odd_nonpow
    (Int.squarefree_natCast.mpr hd_sqf) hau
  have hmod_int : (d : ℤ) % 4 = 1 := by omega
  have hdens : artinDensity m (d : ℤ) =
      artinConst * powerCorr m *
        (1 - (∏ p ∈ (d.gcd m).primeFactors, 1 / (2 - (p : ℝ))) *
          (∏ p ∈ d.primeFactors \ m.primeFactors, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2))) := by
    simp [artinDensity, entangleCorr, hmod_int]
  simpa only [hdens, artinConst, powerCorr] using hmain

/-- Target 4 (`L-math-encyclopedia-artin-positive-density`, 164 pts). -/
theorem artin_positive_density (hSplit : Beal55SplitHyp) (hMV : MV73Hyp) (hHuge : FiHugeHyp) :
    ∀ a : ℤ, ¬ IsSquare a → a ≠ -1 →
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ) / P.card
      ∃ x : ℝ, 0 < x ∧ Filter.Tendsto rate Filter.atTop (nhds x) := by
  intro a hnsq hne
  obtain ⟨ha_abs, b, u, c, m, hm1, hmodd, hab, hb, hu_sqf, hu_ne_one, hau⟩ :=
    int_canonical_decomp hnsq hne
  exact ⟨artinDensity m u, artinDensity_pos hmodd hu_sqf hu_ne_one,
    hooley_artin_master hSplit hMV hHuge ha_abs hnsq hm1 hmodd hab hb hu_sqf ⟨c, hau⟩⟩

end ArtinHooleyArtinConstantNonpower
