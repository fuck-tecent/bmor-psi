import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3MajorGlobal
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3HighGrid
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrStrips
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step2GrhShortL2A
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.WheelSingular

/-!
# Step 3B-1: Elementary Reductions, Block Averaging, and Singular-Series Tail Bounds

Provides:
1. `ww_shift_sum_err`: exact `(WW)` shift correlation via `B * VMod z B`-periodic block averaging.
2. `abs_S_Bk_sub_Btot_Sq_le`: `|S (B * k) - (B/φ(B)) * Sq (VMod z B) (B * k)| ≤ 2 (B/φ(B)) singular(k) (4 sigmaZ z k + 8/z)`.
3. `sum_Icc_singular_sq_mul_sigmaZ_le`: `∑_{k=1}^K singular(k)^2 * sigmaZ z k ≤ 8 * exp 90 * K / z`.
4. `P_sum_to_fourier_err`: converts `P_sum(k)` to Fourier coefficients of `F_Φ` and `W_Φ` plus `Lphi * (B/φ(B)) * Sq(Vb, d)`.
5. `P_sum_pointwise_le`: pointwise bound on `|P_sum(k)|` for the high-singular truncation `singular(k) > Λ`.
6. `diag_f_sum_le`: diagonal sum bound for `f(p) = trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation KcDev.SingularWheel

noncomputable section

/-! ### 1. Periodic Total-Variation Block Averaging and `(WW)` Shift Correlation -/

private lemma wOdd_le_vonMangoldt (p : ℕ) : wOdd p ≤ vonMangoldt p := by
  refine (wOdd_le_wPrime p).trans ?_
  unfold wPrime; split_ifs with hpr
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  · exact vonMangoldt_nonneg

private lemma prod_le_one_elem {s : Finset ℕ} {f : ℕ → ℝ} (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hf1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hs1 := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx)) (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_one_le_real {s : Finset ℕ} {f : ℕ → ℝ} (hf1 : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf1 a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf1 x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma prod_le_prod_subset_one_le {s t : Finset ℕ} {f : ℕ → ℝ} (hst : s ⊆ t)
    (hf1 : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x := prod_one_le_real fun x hx => hf1 x (Finset.mem_sdiff.mp hx).1
  have h2 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => by linarith [hf1 x (hst hx)]
  nlinarith

private lemma singular_eq_prod_sub (n : ℕ) :
    CentralSelberg.singular n =
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  unfold CentralSelberg.singular
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring

private lemma coprime_B_VMod (z B : ℕ) : Nat.Coprime B (VMod z B) := by
  unfold VMod
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hndvd : ¬ p ∣ B := (Finset.mem_filter.mp hp).2
  exact (hpr.coprime_iff_not_dvd.mpr hndvd).symm

set_option maxHeartbeats 600000 in
private lemma card_range_coprime_pair_eq {z B : ℕ} (hB : 0 < B) (d : ℕ) :
    let Vb := VMod z B
    ((Finset.range (B * Vb)).filter
      (fun r => Nat.Coprime r B ∧ Nat.Coprime r Vb ∧ Nat.Coprime (r + d) Vb)).card =
      B.totient * goldbachCoprimeCount d Vb := by
  intro Vb
  have hVb_pos : 0 < Vb := VMod_pos z B
  haveI : NeZero B := ⟨by omega⟩
  haveI : NeZero Vb := ⟨by omega⟩
  haveI : NeZero (B * Vb) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hcop : Nat.Coprime B Vb := coprime_B_VMod z B
  let e := ZMod.chineseRemainder hcop
  let S := (Finset.range (B * Vb)).filter
    (fun r => Nat.Coprime r B ∧ Nat.Coprime r Vb ∧ Nat.Coprime (r + d) Vb)
  let TB : Finset (ZMod B) := Finset.univ.filter (fun x : ZMod B => IsUnit x)
  let TV : Finset (ZMod Vb) := Finset.univ.filter (fun y : ZMod Vb => IsUnit y ∧ IsUnit ((d : ZMod Vb) - y))
  have hcard_TB : TB.card = B.totient := by
    have hunits : (Finset.univ : Finset (ZMod B)ˣ).card = B.totient := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient]
    rw [← hunits]
    symm
    refine Finset.card_bij (fun (u : (ZMod B)ˣ) _ => (u : ZMod B))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ?_)
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨u, Finset.mem_univ _, rfl⟩
  have hcard_TV : TV.card = goldbachCoprimeCount d Vb := by
    rw [goldbachCoprimeCount_eq_card]
    congr 1; ext y; simp only [TV, Finset.mem_filter, Finset.mem_univ, true_and, mem_goldbachUnitSet]
  rw [← hcard_TB, ← hcard_TV, ← Finset.card_product]
  refine Finset.card_bij (fun r _ => ((r : ZMod B), -((r : ZMod Vb))))
    (fun r hr => ?_) (fun r1 hr1 r2 hr2 heq => ?_) (fun p hp => ?_)
  · obtain ⟨_, hcB, hcV, hcdV⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime r B).mpr hcB⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · exact IsUnit.neg ((ZMod.isUnit_iff_coprime r Vb).mpr hcV)
    · have hsub : (d : ZMod Vb) - -(r : ZMod Vb) = ((r + d : ℕ) : ZMod Vb) := by push_cast; ring
      rw [hsub]
      exact (ZMod.isUnit_iff_coprime (r + d) Vb).mpr hcdV
  · have hr1_lt : r1 < B * Vb := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
    have hr2_lt : r2 < B * Vb := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
    rcases Prod.mk.inj heq with ⟨hB_eq, hV_eq⟩
    have hV_eq' : (r1 : ZMod Vb) = (r2 : ZMod Vb) := neg_inj.mp hV_eq
    have he_eq : e (r1 : ZMod (B * Vb)) = e (r2 : ZMod (B * Vb)) := by
      apply Prod.ext
      · simpa [e, ZMod.chineseRemainder] using hB_eq
      · simpa [e, ZMod.chineseRemainder] using hV_eq'
    have hz_eq : (r1 : ZMod (B * Vb)) = (r2 : ZMod (B * Vb)) := e.injective he_eq
    have hval := congrArg ZMod.val hz_eq
    rwa [ZMod.val_natCast_of_lt hr1_lt, ZMod.val_natCast_of_lt hr2_lt] at hval
  · rcases p with ⟨x, y⟩
    rw [Finset.mem_product] at hp
    have hx := (Finset.mem_filter.mp hp.1).2
    have hy := (Finset.mem_filter.mp hp.2).2
    let z0 : ZMod (B * Vb) := e.symm (x, -y)
    let r : ℕ := z0.val
    have hr_lt : r < B * Vb := ZMod.val_lt z0
    have hr_cast : (r : ZMod (B * Vb)) = z0 := ZMod.natCast_zmod_val z0
    have he_r : e (r : ZMod (B * Vb)) = (x, -y) := by rw [hr_cast]; exact e.apply_symm_apply (x, -y)
    have hrB : (r : ZMod B) = x := by
      have h1 := congrArg Prod.fst he_r
      simpa [e, ZMod.chineseRemainder] using h1
    have hrV : (r : ZMod Vb) = -y := by
      have h2 := congrArg Prod.snd he_r
      simpa [e, ZMod.chineseRemainder] using h2
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_, ?_, ?_⟩, ?_⟩
    · exact (ZMod.isUnit_iff_coprime r B).mp (hrB ▸ hx)
    · exact (ZMod.isUnit_iff_coprime r Vb).mp (hrV ▸ IsUnit.neg hy.1)
    · have hsub : ((r + d : ℕ) : ZMod Vb) = (d : ZMod Vb) - y := by
        push_cast; rw [hrV]; ring
      exact (ZMod.isUnit_iff_coprime (r + d) Vb).mp (hsub ▸ hy.2)
    · exact Prod.ext hrB (by rw [hrV, neg_neg])

private lemma sum_range_periodic_shift {M : ℕ} (hM : 0 < M) {ind : ℕ → ℝ}
    (hper : ∀ p, ind (p + M) = ind p) (a : ℕ) :
    ∑ r ∈ Finset.range M, ind (a + r) = ∑ r ∈ Finset.range M, ind r := by
  have hmod (n : ℕ) : ind n = ind (n % M) := by
    have hdiv := Nat.div_add_mod n M
    have hind : ∀ k : ℕ, ind (n % M + M * k) = ind (n % M) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
    have heq : n = n % M + M * (n / M) := by linarith
    conv_lhs => rw [heq]
    exact hind (n / M)
  refine Finset.sum_bij (fun r _ => (a + r) % M)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hM))
    (fun r1 hr1 r2 hr2 heq => ?_)
    (fun m hm => ?_)
    (fun r _ => hmod (a + r))
  · rw [Finset.mem_range] at hr1 hr2
    have hmod_eq : a + r1 ≡ a + r2 [MOD M] := heq
    have hr_mod : r1 ≡ r2 [MOD M] := Nat.ModEq.add_left_cancel' a hmod_eq
    change r1 % M = r2 % M at hr_mod
    rwa [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hr_mod
  · rw [Finset.mem_range] at hm
    let r : ℕ := (m + M - a % M) % M
    refine ⟨r, Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
    have ha_lt : a % M < M := Nat.mod_lt a hM
    dsimp only [r]
    rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show a % M + (m + M - a % M) = m + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hm]

private lemma periodic_tv_block_sum_err {M a1 b1 : ℕ} (hM : 0 < M)
    {ind g : ℕ → ℝ} (hind01 : ∀ p, 0 ≤ ind p ∧ ind p ≤ 1)
    (hper : ∀ p, ind (p + M) = ind p)
    (hg01 : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (htv : ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p| ≤ 4) :
    let μ : ℝ := (∑ r ∈ Finset.range M, ind r) / (M : ℝ)
    |∑ p ∈ Finset.Ioc a1 b1, g p * (ind p - μ)| ≤ 5 * (M : ℝ) := by
  intro μ
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hμ01 : 0 ≤ μ ∧ μ ≤ 1 := by
    dsimp only [μ]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun r _ => (hind01 r).1) hMR.le
    · rw [div_le_one hMR]
      calc ∑ r ∈ Finset.range M, ind r ≤ ∑ _r ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => (hind01 r).2
        _ = (M : ℝ) := by simp
  have hdiff_le1 (p : ℕ) : |ind p - μ| ≤ 1 := abs_le.mpr ⟨by linarith [(hind01 p).1, hμ01.2],
    by linarith [(hind01 p).2, hμ01.1]⟩
  by_cases hab : b1 ≤ a1
  · have hemp : Finset.Ioc a1 b1 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, abs_zero]; positivity
  · push Not at hab
    set K : ℕ := (b1 - a1) / M
    set rem : ℕ := (b1 - a1) % M
    have hdiv : M * K + rem = b1 - a1 := Nat.div_add_mod (b1 - a1) M
    have hrem_lt : rem < M := Nat.mod_lt (b1 - a1) hM
    -- Partition Ioc a1 b1 into K blocks of length M plus a tail of length rem
    have hpart_sum (F : ℕ → ℝ) :
        ∑ p ∈ Finset.Ioc a1 b1, F p =
        (∑ j ∈ Finset.range K, ∑ r ∈ Finset.range M, F (a1 + j * M + 1 + r)) +
        (∑ r ∈ Finset.range rem, F (a1 + K * M + 1 + r)) := by
      have hfull : ∀ m : ℕ,
          ∑ p ∈ Finset.Ioc a1 (a1 + m * M), F p =
          ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range M, F (a1 + j * M + 1 + r) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih]
          have hdisj : Disjoint (Finset.Ioc a1 (a1 + m * M)) (Finset.Ioc (a1 + m * M) (a1 + (m + 1) * M)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_Ioc] at hx1 hx2; omega
          have hunion : Finset.Ioc a1 (a1 + m * M) ∪ Finset.Ioc (a1 + m * M) (a1 + (m + 1) * M) =
              Finset.Ioc a1 (a1 + (m + 1) * M) := by
            ext x; simp only [Finset.mem_union, Finset.mem_Ioc]
            have : m * M ≤ (m + 1) * M := Nat.mul_le_mul_right M (Nat.le_succ m)
            omega
          rw [← hunion, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_bij (fun p _ => p - (a1 + m * M + 1))
            (fun p hp => by
              rw [Finset.mem_Ioc] at hp; rw [Finset.mem_range]
              rw [Nat.add_mul, one_mul] at hp; omega)
            (fun p1 hp1 p2 hp2 h => by rw [Finset.mem_Ioc] at hp1 hp2; omega)
            (fun r hr => ⟨a1 + m * M + 1 + r, Finset.mem_Ioc.mpr ⟨by omega, by
              rw [Finset.mem_range] at hr; rw [Nat.add_mul, one_mul]; omega⟩, by omega⟩)
            (fun p hp => by rw [Finset.mem_Ioc] at hp; congr 1; omega)
      have hdisj_tail : Disjoint (Finset.Ioc a1 (a1 + K * M)) (Finset.Ioc (a1 + K * M) b1) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ioc] at hx1 hx2; omega
      have hunion_tail : Finset.Ioc a1 (a1 + K * M) ∪ Finset.Ioc (a1 + K * M) b1 = Finset.Ioc a1 b1 := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]
        have : a1 + K * M ≤ b1 := by rw [mul_comm]; omega
        omega
      rw [← hunion_tail, Finset.sum_union hdisj_tail, hfull K]
      congr 1
      refine Finset.sum_bij (fun p _ => p - (a1 + K * M + 1))
        (fun p hp => by rw [Finset.mem_Ioc] at hp; rw [Finset.mem_range]; rw [mul_comm] at hdiv; omega)
        (fun p1 hp1 p2 hp2 h => by rw [Finset.mem_Ioc] at hp1 hp2; omega)
        (fun r hr => ⟨a1 + K * M + 1 + r, Finset.mem_Ioc.mpr ⟨by omega, by
          rw [Finset.mem_range] at hr; rw [mul_comm] at hdiv; omega⟩, by omega⟩)
        (fun p hp => by rw [Finset.mem_Ioc] at hp; congr 1; omega)
    rw [hpart_sum (fun p => g p * (ind p - μ))]
    -- Bound each full block by M * TV on that block
    have hblock (j : ℕ) :
        |∑ r ∈ Finset.range M, g (a1 + j * M + 1 + r) * (ind (a1 + j * M + 1 + r) - μ)| ≤
        (M : ℝ) * ∑ s ∈ Finset.range M, |g (a1 + j * M + 1 + s + 1) - g (a1 + j * M + 1 + s)| := by
      set a0 := a1 + j * M + 1
      have hmean0 : ∑ r ∈ Finset.range M, (ind (a0 + r) - μ) = 0 := by
        rw [Finset.sum_sub_distrib, sum_range_periodic_shift hM hper a0, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        dsimp only [μ]; field_simp [hMR.ne']; ring
      have hsub_eq : ∑ r ∈ Finset.range M, g (a0 + r) * (ind (a0 + r) - μ) =
          ∑ r ∈ Finset.range M, (g (a0 + r) - g a0) * (ind (a0 + r) - μ) := by
        have hzero : ∑ r ∈ Finset.range M, g a0 * (ind (a0 + r) - μ) = 0 := by
          rw [← Finset.mul_sum, hmean0, mul_zero]
        have h1 : (∑ r ∈ Finset.range M, g (a0 + r) * (ind (a0 + r) - μ)) -
            (∑ r ∈ Finset.range M, g a0 * (ind (a0 + r) - μ)) =
            ∑ r ∈ Finset.range M, (g (a0 + r) - g a0) * (ind (a0 + r) - μ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
        linarith
      rw [hsub_eq]
      have hg_diff (r : ℕ) (hr : r < M) :
          |g (a0 + r) - g a0| ≤ ∑ s ∈ Finset.range M, |g (a0 + s + 1) - g (a0 + s)| := by
        have htele : ∀ t : ℕ, |g (a0 + t) - g a0| ≤ ∑ s ∈ Finset.range t, |g (a0 + s + 1) - g (a0 + s)| := fun t => by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ]
            have htri : |g (a0 + (t + 1)) - g a0| ≤ |g (a0 + t + 1) - g (a0 + t)| + |g (a0 + t) - g a0| := by
              have : g (a0 + (t + 1)) - g a0 = (g (a0 + t + 1) - g (a0 + t)) + (g (a0 + t) - g a0) := by
                rw [← Nat.add_assoc]; ring
              rw [this]; exact abs_add_le _ _
            linarith
        exact (htele r).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le)
          (fun _ _ _ => abs_nonneg _))
      calc |∑ r ∈ Finset.range M, (g (a0 + r) - g a0) * (ind (a0 + r) - μ)|
          ≤ ∑ r ∈ Finset.range M, |(g (a0 + r) - g a0) * (ind (a0 + r) - μ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range M, (∑ s ∈ Finset.range M, |g (a0 + s + 1) - g (a0 + s)|) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [abs_mul]
            exact (mul_le_mul (hg_diff r (Finset.mem_range.mp hr)) (hdiff_le1 _) (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (by rw [mul_one])
        _ = (M : ℝ) * ∑ s ∈ Finset.range M, |g (a0 + s + 1) - g (a0 + s)| := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_tv_blocks :
        ∑ j ∈ Finset.range K, ∑ s ∈ Finset.range M, |g (a1 + j * M + 1 + s + 1) - g (a1 + j * M + 1 + s)| ≤ 4 := by
      have hpart_tv := hpart_sum (fun p => |g (p + 1) - g p|)
      have htail_nn : 0 ≤ ∑ r ∈ Finset.range rem, |g (a1 + K * M + 1 + r + 1) - g (a1 + K * M + 1 + r)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have htail_bd : |∑ r ∈ Finset.range rem, g (a1 + K * M + 1 + r) * (ind (a1 + K * M + 1 + r) - μ)| ≤ (M : ℝ) := by
      calc |∑ r ∈ Finset.range rem, g (a1 + K * M + 1 + r) * (ind (a1 + K * M + 1 + r) - μ)|
          ≤ ∑ r ∈ Finset.range rem, |g (a1 + K * M + 1 + r) * (ind (a1 + K * M + 1 + r) - μ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range rem, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (hg01 _).1]
            exact (mul_le_mul (hg01 _).2 (hdiff_le1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
        _ = (rem : ℝ) := by simp
        _ ≤ (M : ℝ) := by exact_mod_cast hrem_lt.le
    calc |(∑ j ∈ Finset.range K, ∑ r ∈ Finset.range M,
              g (a1 + j * M + 1 + r) * (ind (a1 + j * M + 1 + r) - μ)) +
            (∑ r ∈ Finset.range rem, g (a1 + K * M + 1 + r) * (ind (a1 + K * M + 1 + r) - μ))|
        ≤ |∑ j ∈ Finset.range K, ∑ r ∈ Finset.range M,
              g (a1 + j * M + 1 + r) * (ind (a1 + j * M + 1 + r) - μ)| +
          |∑ r ∈ Finset.range rem, g (a1 + K * M + 1 + r) * (ind (a1 + K * M + 1 + r) - μ)| := abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.range K, |∑ r ∈ Finset.range M,
              g (a1 + j * M + 1 + r) * (ind (a1 + j * M + 1 + r) - μ)|) + (M : ℝ) :=
          (add_le_add) (Finset.abs_sum_le_sum_abs _ _) htail_bd
      _ ≤ (∑ j ∈ Finset.range K, (M : ℝ) *
              ∑ s ∈ Finset.range M, |g (a1 + j * M + 1 + s + 1) - g (a1 + j * M + 1 + s)|) + (M : ℝ) :=
          (add_le_add) (Finset.sum_le_sum fun j _ => hblock j) le_rfl
      _ = (M : ℝ) * (∑ j ∈ Finset.range K,
              ∑ s ∈ Finset.range M, |g (a1 + j * M + 1 + s + 1) - g (a1 + j * M + 1 + s)|) + (M : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (M : ℝ) * 4 + (M : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hsum_tv_blocks hMR.le) le_rfl
      _ = 5 * (M : ℝ) := by ring

/-- Exact `(WW)` shift correlation bound via periodic block averaging mod `B * VMod z B`. -/
theorem ww_shift_sum_err {z B a1 b1 L d : ℕ} (hB : 0 < B) (hL : 1 ≤ L) (hBdvd : B ∣ d) :
    let Vb := VMod z B
    let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
    |(∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then
          (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
        else 0) -
      Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq Vb d| ≤
      6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 3 := by
  intro Vb Lphi
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hVbtot : (0 : ℝ) < (Vb.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVb_pos
  let M := B * Vb
  have hM_pos : 0 < M := Nat.mul_pos hB hVb_pos
  let ind : ℕ → ℝ := fun p => if Nat.Coprime p B ∧ Nat.Coprime p Vb ∧ Nat.Coprime (p + d) Vb then 1 else 0
  have hind01 (p : ℕ) : 0 ≤ ind p ∧ ind p ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
  have hper (p : ℕ) : ind (p + M) = ind p := by
    dsimp only [ind, M]
    have h1 : Nat.Coprime (p + B * Vb) B ↔ Nat.Coprime p B := Nat.coprime_add_mul_left_left p B Vb
    have h2 : Nat.Coprime (p + B * Vb) Vb ↔ Nat.Coprime p Vb := by
      rw [mul_comm B Vb]; exact Nat.coprime_add_mul_left_left p Vb B
    have h3 : Nat.Coprime (p + B * Vb + d) Vb ↔ Nat.Coprime (p + d) Vb := by
      have : p + B * Vb + d = (p + d) + Vb * B := by ring
      rw [this]; exact Nat.coprime_add_mul_left_left (p + d) Vb B
    simp only [h1, h2, h3]
  let g : ℕ → ℝ := fun p => trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)
  have hg01 (p : ℕ) : 0 ≤ g p ∧ g p ≤ 1 := by
    dsimp only [g]
    exact ⟨mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _),
      (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _)
        (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)⟩
  have htv : ∑ p ∈ Finset.Ioc a1 b1, |g (p + 1) - g p| ≤ 4 :=
    trapWeight_mul_shift_tv_le a1 b1 L d hL (Finset.Ioc a1 b1)
  have hblock := periodic_tv_block_sum_err hM_pos hind01 hper hg01 htv
  set μ : ℝ := (∑ r ∈ Finset.range M, ind r) / (M : ℝ)
  have hμ_eq : μ = ((B.totient : ℝ) / (B : ℝ)) * ((goldbachCoprimeCount d Vb : ℝ) / (Vb : ℝ)) := by
    dsimp only [μ, ind, M]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_range_coprime_pair_eq hB d]
    push_cast; ring
  have hcoeff_sq_mul_μ : (wheelCoeff z B) ^ 2 * μ = ((B : ℝ) / (B.totient : ℝ)) * Sq Vb d := by
    rw [hμ_eq]
    unfold wheelCoeff Sq
    dsimp only [Vb]
    field_simp [hBR.ne', hBtot.ne', hVbR.ne', hVbtot.ne']
  have hsum_eq :
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then
          (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
        else 0) =
      (wheelCoeff z B) ^ 2 * ∑ p ∈ Finset.Ioc a1 b1, g p * ind p := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hg_zero : ¬ (p + d ≤ b1) → g p = 0 := fun hlt => by
      dsimp only [g]; rw [trapWeight_eq_zero_of_gt (p := p + d) (by omega), mul_zero]
    by_cases hcB : Nat.Coprime p B
    · rw [ite_eq_left hcB]
      by_cases hle : p + d ≤ b1
      · rw [ite_eq_left hle]
        unfold wheelWeight
        dsimp only [g, ind, Vb]
        by_cases hc1 : Nat.Coprime p (VMod z B)
        · by_cases hc2 : Nat.Coprime (p + d) (VMod z B)
          · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ⟨hcB, hc1, hc2⟩]; ring
          · rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_right (fun h => hc2 h.2.2)]; ring
        · rw [ite_eq_right hc1]; simp [hc1]
      · rw [ite_eq_right hle, hg_zero hle, zero_mul, mul_zero]
    · rw [ite_eq_right hcB]; dsimp only [ind]; simp [hcB]
  have hLphi_eq : Lphi = ∑ p ∈ Finset.Ioc a1 b1, g p := by
    dsimp only [Lphi]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hle : p + d ≤ b1
    · rw [ite_eq_left hle]
    · rw [ite_eq_right hle]; dsimp only [g]; rw [trapWeight_eq_zero_of_gt (p := p + d) (by omega), mul_zero]
  have hdiff_eq :
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then
          (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
        else 0) -
      Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq Vb d =
      (wheelCoeff z B) ^ 2 * ∑ p ∈ Finset.Ioc a1 b1, g p * (ind p - μ) := by
    rw [hsum_eq, hLphi_eq, mul_assoc, ← hcoeff_sq_mul_μ]
    have h1 : (∑ p ∈ Finset.Ioc a1 b1, g p) * ((wheelCoeff z B) ^ 2 * μ) =
        (wheelCoeff z B) ^ 2 * ∑ p ∈ Finset.Ioc a1 b1, g p * μ := by
      rw [← Finset.sum_mul]; ring
    rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hwc_le : (wheelCoeff z B) ^ 2 ≤ ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 2 := by
    unfold wheelCoeff
    rw [mul_pow]
    have h1 : (Vb : ℝ) / (Vb.totient : ℝ) ≤ (Vb : ℝ) := by
      have htot1 : (1 : ℝ) ≤ (Vb.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVb_pos
      exact div_le_self hVbR.le htot1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _)
  calc (wheelCoeff z B) ^ 2 * |∑ p ∈ Finset.Ioc a1 b1, g p * (ind p - μ)|
      ≤ (((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 2) * (5 * (M : ℝ)) :=
        mul_le_mul hwc_le hblock (abs_nonneg _) (by positivity)
    _ = 5 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 3 := by
        dsimp only [M]; push_cast; ring
    _ ≤ 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 3 := by
        have : 0 ≤ (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (Vb : ℝ) ^ 3 := by positivity
        linarith

/-! ### 2. Singular Series Difference and `singular^2 * sigmaZ` Sum -/

/-- Exact comparison between `S (B * k)` and `(B / φ(B)) * Sq (VMod z B) (B * k)`. -/
theorem abs_S_Bk_sub_Btot_Sq_le {z B k : ℕ} (hz : 8 ≤ z) (hB : 0 < B) (hBodd : Odd B)
    (hk : 0 < k) (hkeven : Even k) :
    |S (B * k) - ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k)| ≤
      2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k * (4 * sigmaZ z k + 8 / (z : ℝ)) := by
  have hz2 : 2 ≤ z := by omega
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  let S_k := k.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ B)
  let k' : ℕ := 2 * ∏ p ∈ S_k, p
  have hk'_pos : 0 < k' := by
    dsimp only [k']
    exact Nat.mul_pos (by omega) (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  have hk'_even : Even k' := ⟨∏ p ∈ S_k, p, by dsimp only [k']; ring⟩
  have hk'_cop : Nat.Coprime k' (1 * B) := by
    rw [one_mul]
    dsimp only [k']
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        obtain ⟨m, hm⟩ := hBodd; obtain ⟨r, hr⟩ := h; omega)
    · refine Nat.Coprime.prod_left fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact hpr.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2.2
  have hk'_pf : k'.primeFactors.filter (fun p => 2 < p) = S_k := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, S_k]
    constructor
    · rintro ⟨⟨hp, hpk', _⟩, hp2⟩
      dsimp only [k'] at hpk'
      rcases hp.dvd_mul.mp hpk' with h2 | hprod
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2; omega
      · obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hprod
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
        subst heq
        have hqm := Finset.mem_filter.mp hq
        exact ⟨Nat.mem_primeFactors.mp hqm.1, hqm.2⟩
    · rintro ⟨⟨hp, hpk, _⟩, hp2, hndvd⟩
      refine ⟨⟨hp, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) 2, hk'_pos.ne'⟩, hp2⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩, hp2, hndvd⟩
  have hS_eq : S (B * k) = ((B : ℝ) / (B.totient : ℝ)) * SAB 1 B k' := by
    have hu1B : uAB 1 B = (B : ℝ) / (B.totient : ℝ) := by unfold uAB; simp
    have hpf_eq : (B * k).primeFactors.filter (fun p => 2 < p) =
        (1 * B * k').primeFactors.filter (fun p => 2 < p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, one_mul]
      constructor
      · rintro ⟨⟨hp, hpBk, _⟩, hp2⟩
        refine ⟨⟨hp, ?_, Nat.mul_ne_zero hB.ne' hk'_pos.ne'⟩, hp2⟩
        rcases hp.dvd_mul.mp hpBk with hpB | hpk
        · exact dvd_mul_of_dvd_left hpB k'
        · by_cases hpB : p ∣ B
          · exact dvd_mul_of_dvd_left hpB k'
          · refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) 2) B
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩, hp2, hpB⟩
      · rintro ⟨⟨hp, hpBk', _⟩, hp2⟩
        refine ⟨⟨hp, ?_, Nat.mul_ne_zero hB.ne' hk.ne'⟩, hp2⟩
        rcases hp.dvd_mul.mp hpBk' with hpB | hpk'
        · exact dvd_mul_of_dvd_left hpB k
        · have hmem : p ∈ k'.primeFactors.filter (fun p => 2 < p) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpk', hk'_pos.ne'⟩, hp2⟩
          rw [hk'_pf] at hmem
          exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hmem).1).2.1 B
    have hS_eq' : S (B * k) = S (1 * B * k') := by unfold S; rw [hpf_eq]
    rw [hS_eq', ← hu1B]
    unfold SAB
    have hu_pos := uAB_pos (by omega : 0 < 1) hB
    field_simp [hu_pos.ne']
  have hSq_eq : Sq (VMod z B) (B * k) = Sq (VAB z 1 B) k' := by
    have hV_eq : VMod z B = VAB z 1 B := by unfold VMod VAB; simp
    rw [hV_eq]
    have h1 := Sq_VAB_euler (z := z) (A := 1) (B := B) hz2 odd_one hBodd (Even.mul_left hkeven B) (Nat.mul_pos hB hk)
    have h2 := Sq_VAB_euler (z := z) (A := 1) (B := B) hz2 odd_one hBodd hk'_even hk'_pos
    rw [h1, h2]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, one_mul]
    constructor
    · rintro ⟨hp_le, hp2, hndvd, hpBk⟩
      have hpr := Nat.prime_of_mem_primesLE hp_le
      have hpk : p ∣ k := (hpr.dvd_mul.mp hpBk).resolve_left hndvd
      refine ⟨hp_le, hp2, hndvd, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ?_) 2⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk, hk.ne'⟩, hp2, hndvd⟩
    · rintro ⟨hp_le, hp2, hndvd, hpk'⟩
      have hpr := Nat.prime_of_mem_primesLE hp_le
      have hmem : p ∈ k'.primeFactors.filter (fun p => 2 < p) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk', hk'_pos.ne'⟩, hp2⟩
      rw [hk'_pf] at hmem
      exact ⟨hp_le, hp2, hndvd, dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hmem).1).2.1 B⟩
  have hmain := abs_SAB_sub_SqVAB_le hz (by omega : 0 < 1) hB odd_one hBodd hk'_even hk'_pos hk'_cop
  have hSAB_le : SAB 1 B k' ≤ 2 * CentralSelberg.singular k := by
    have h1 := SAB_le_two_singular (by omega : 0 < 1) hB odd_one hBodd hk'_pos hk'_cop
    have hsing_le : CentralSelberg.singular k' ≤ CentralSelberg.singular k := by
      rw [singular_eq_prod_sub, singular_eq_prod_sub]
      have hsub : k'.primeFactors.filter (fun p => 2 < p) ⊆ k.primeFactors.filter (fun p => 2 < p) := by
        rw [hk'_pf]; intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      exact prod_le_prod_subset_one_le hsub fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2; exact_mod_cast this
        rw [one_le_div (by linarith)]; linarith
    linarith
  have hsig_le : sigmaZ z k' ≤ sigmaZ z k := by
    unfold sigmaZ
    have hsub : k'.primeFactors.filter (fun p => z < p) ⊆ k.primeFactors.filter (fun p => z < p) := fun p hp => by
      have hpz : z < p := (Finset.mem_filter.mp hp).2
      have hmem : p ∈ k'.primeFactors.filter (fun p => 2 < p) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by omega⟩
      rw [hk'_pf] at hmem
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1, hpz⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [hS_eq, hSq_eq, ← mul_sub, abs_mul, abs_of_pos (div_pos hBR hBtot)]
  have hfac_le : SAB 1 B k' * (4 * sigmaZ z k' + 8 / (z : ℝ)) ≤
      (2 * CentralSelberg.singular k) * (4 * sigmaZ z k + 8 / (z : ℝ)) := by
    refine mul_le_mul hSAB_le (by linarith) (by
      have : 0 ≤ sigmaZ z k' := Finset.sum_nonneg fun _ _ => by positivity
      positivity) (by have := CentralSelberg.singular_one_le k; positivity)
  calc ((B : ℝ) / (B.totient : ℝ)) * |SAB 1 B k' - Sq (VAB z 1 B) k'|
      ≤ ((B : ℝ) / (B.totient : ℝ)) * (SAB 1 B k' * (4 * sigmaZ z k' + 8 / (z : ℝ))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ ((B : ℝ) / (B.totient : ℝ)) * ((2 * CentralSelberg.singular k) * (4 * sigmaZ z k + 8 / (z : ℝ))) :=
        mul_le_mul_of_nonneg_left hfac_le (by positivity)
    _ = 2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k * (4 * sigmaZ z k + 8 / (z : ℝ)) := by ring

/-- Divisor-swap bound: `∑_{k=1}^K singular(k)^2 * sigmaZ z k ≤ 8 * exp 90 * K / z`. -/
theorem sum_Icc_singular_sq_mul_sigmaZ_le {z : ℕ} (hz : 8 ≤ z) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 2 * sigmaZ z k ≤
      8 * Real.exp 90 * (K : ℝ) / (z : ℝ) := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hsum_inv_sq : ∑ p ∈ Finset.Ioc z K, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (z : ℝ) := by
    have htele : ∀ n : ℕ, ∑ p ∈ Finset.Ioc z n, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (z : ℝ) := fun n => by
      by_cases hzn : n ≤ z
      · have hemp : Finset.Ioc z n = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; positivity
      · push Not at hzn
        have h1 : ∀ m : ℕ, z + 1 ≤ m →
            ∑ p ∈ Finset.Icc (z + 1) m, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((z : ℝ)) - 1 / (m : ℝ) := fun m hm => by
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hmz : m < z + 1
            · have heq : m + 1 = z + 1 := by omega
              rw [heq, Finset.Icc_self, Finset.sum_singleton]
              have hz1 : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ hzR.ne' hz1.ne', one_mul, mul_one,
                div_le_div_iff₀ (pow_pos hz1 2) (mul_pos hzR hz1)]
              push_cast; nlinarith
            · push Not at hmz
              have hsplit : Finset.Icc (z + 1) (m + 1) = insert (m + 1) (Finset.Icc (z + 1) m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : m + 1 ∉ Finset.Icc (z + 1) m := by simp
              rw [hsplit, Finset.sum_insert hnot]
              have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
                rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', one_mul, mul_one,
                  div_le_div_iff₀ (pow_pos hm1pos 2) (mul_pos hmpos hm1pos)]
                push_cast; nlinarith
              linarith [ih hmz]
        have heq_set : Finset.Ioc z n = Finset.Icc (z + 1) n := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [heq_set]
        have h2 := h1 n (by omega)
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        have : 1 / (z : ℝ) ≤ 2 / (z : ℝ) := div_le_div_of_nonneg_right (by norm_num) hzR.le
        linarith
    exact htele K
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 K, (CentralSelberg.singular k) ^ 2 * sigmaZ z k =
      ∑ p ∈ (Finset.Ioc z K).filter Nat.Prime,
        (1 / (p : ℝ)) * ∑ k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k), (CentralSelberg.singular k) ^ 2 := by
    have hinner (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
        (CentralSelberg.singular k) ^ 2 * sigmaZ z k =
        ∑ p ∈ (Finset.Ioc z K).filter Nat.Prime,
          if p ∣ k then (1 / (p : ℝ)) * (CentralSelberg.singular k) ^ 2 else 0 := by
      unfold sigmaZ
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun p _ => by ring)
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Ioc]
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      constructor
      · rintro ⟨⟨hp, hpk, _⟩, hpz⟩
        exact ⟨⟨⟨hpz, (Nat.le_of_dvd hk1 hpk).trans hkK⟩, hp⟩, hpk⟩
      · rintro ⟨⟨⟨hpz, _⟩, hp⟩, hpk⟩
        exact ⟨⟨hp, hpk, by omega⟩, hpz⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hrewrite]
  have hp_bound (p : ℕ) (hp : p ∈ (Finset.Ioc z K).filter Nat.Prime) :
      ∑ k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k), (CentralSelberg.singular k) ^ 2 ≤
      4 * Real.exp 90 * ((K : ℝ) / (p : ℝ)) := by
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have hpz : z < p := (Finset.mem_Ioc.mp hpI).1
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hsub_img : ((Finset.Icc 1 K).filter (fun k => p ∣ k)).image (fun k => k / p) ⊆ Finset.Icc 1 (K / p) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hkF, rfl⟩
      obtain ⟨hkI, hpk⟩ := Finset.mem_filter.mp hkF
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hkI
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hkK⟩
      exact Nat.pos_of_ne_zero fun h0 => by
        have := Nat.mul_div_cancel' hpk; rw [h0, mul_zero] at this; omega
    have hinj : Set.InjOn (fun k : ℕ => k / p) (((Finset.Icc 1 K).filter (fun k => p ∣ k)) : Set ℕ) := by
      intro k1 h1 k2 h2 heq
      dsimp only at heq
      have hd1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have hd2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      calc k1 = p * (k1 / p) := (Nat.mul_div_cancel' hd1).symm
        _ = p * (k2 / p) := by rw [heq]
        _ = k2 := Nat.mul_div_cancel' hd2
    have hsing_step (k : ℕ) (hkF : k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k)) :
        (CentralSelberg.singular k) ^ 2 ≤ 4 * (CentralSelberg.singular (k / p)) ^ 2 := by
      obtain ⟨hkI, hpk⟩ := Finset.mem_filter.mp hkF
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      set m := k / p
      have hkm : k = p * m := (Nat.mul_div_cancel' hpk).symm
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkm; omega
      have hsub : k.primeFactors.filter (fun q => 2 < q) ⊆ insert p (m.primeFactors.filter (fun q => 2 < q)) := by
        intro q hq
        obtain ⟨hqpf, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, hqk, _⟩ := Nat.mem_primeFactors.mp hqpf
        rw [hkm] at hqk
        rcases hqp.dvd_mul.mp hqk with hqp_dvd | hqm_dvd
        · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hpr).mp hqp_dvd))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm_dvd, by omega⟩, hq2⟩))
      have hsing1 : CentralSelberg.singular k ≤ 2 * CentralSelberg.singular m := by
        rw [singular_eq_prod_sub, singular_eq_prod_sub]
        have hle1 : ∏ q ∈ k.primeFactors.filter (fun q => 2 < q), (((q : ℝ) - 1) / ((q : ℝ) - 2)) ≤
            ∏ q ∈ insert p (m.primeFactors.filter (fun q => 2 < q)), (((q : ℝ) - 1) / ((q : ℝ) - 2)) :=
          prod_le_prod_subset_one_le hsub fun q hq => by
            have hq2 : 2 < q := by
              rcases Finset.mem_insert.mp hq with rfl | hm'
              · omega
              · exact (Finset.mem_filter.mp hm').2
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            rw [one_le_div (by linarith)]; linarith
        have hfac : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
          have hp9 : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 9 ≤ p)
          rw [div_le_iff₀ (by linarith)]; linarith
        by_cases hpm : p ∈ m.primeFactors.filter (fun q => 2 < q)
        · rw [Finset.insert_eq_of_mem hpm] at hle1
          have hnn : 0 ≤ ∏ q ∈ m.primeFactors.filter (fun q => 2 < q), (((q : ℝ) - 1) / ((q : ℝ) - 2)) :=
            Finset.prod_nonneg fun q hq => by
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
              exact div_nonneg (by linarith) (by linarith)
          linarith
        · rw [Finset.prod_insert hpm] at hle1
          have hnn : 0 ≤ ∏ q ∈ m.primeFactors.filter (fun q => 2 < q), (((q : ℝ) - 1) / ((q : ℝ) - 2)) :=
            Finset.prod_nonneg fun q hq => by
              have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
              exact div_nonneg (by linarith) (by linarith)
          exact hle1.trans (mul_le_mul_of_nonneg_right hfac hnn)
      have hsq := pow_le_pow_left₀ (by linarith [CentralSelberg.singular_one_le k]) hsing1 2
      rw [mul_pow] at hsq; norm_num at hsq; exact hsq
    calc ∑ k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k), (CentralSelberg.singular k) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k), 4 * (CentralSelberg.singular (k / p)) ^ 2 :=
          Finset.sum_le_sum hsing_step
      _ = 4 * ∑ m ∈ ((Finset.Icc 1 K).filter (fun k => p ∣ k)).image (fun k => k / p),
            (CentralSelberg.singular m) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_image (fun x hx y hy h => hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)]
      _ ≤ 4 * ∑ m ∈ Finset.Icc 1 (K / p), (CentralSelberg.singular m) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => sq_nonneg _)) (by norm_num)
      _ ≤ 4 * (Real.exp 90 * ((K / p : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_singular_sq_le (K / p)) (by norm_num)
      _ ≤ 4 * (Real.exp 90 * ((K : ℝ) / (p : ℝ))) := by gcongr; exact Nat.cast_div_le
      _ = 4 * Real.exp 90 * ((K : ℝ) / (p : ℝ)) := by ring
  calc ∑ p ∈ (Finset.Ioc z K).filter Nat.Prime,
        (1 / (p : ℝ)) * ∑ k ∈ (Finset.Icc 1 K).filter (fun k => p ∣ k), (CentralSelberg.singular k) ^ 2
      ≤ ∑ p ∈ (Finset.Ioc z K).filter Nat.Prime, (1 / (p : ℝ)) * (4 * Real.exp 90 * ((K : ℝ) / (p : ℝ))) :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hp_bound p hp) (by positivity)
    _ = 4 * Real.exp 90 * (K : ℝ) * ∑ p ∈ (Finset.Ioc z K).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 4 * Real.exp 90 * (K : ℝ) * ∑ p ∈ Finset.Ioc z K, (1 : ℝ) / ((p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ 4 * Real.exp 90 * (K : ℝ) * (2 / (z : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    _ = 8 * Real.exp 90 * (K : ℝ) / (z : ℝ) := by ring

/-! ### 3. Prime-Power & `p ∣ B` Reduction of `P_sum(k)` to Fourier Coefficients -/

private lemma sum_prime_dvd_log_le {B : ℕ} (hB : 0 < B) :
    ∑ p ∈ B.primeFactors, Real.log (p : ℝ) ≤ Real.log (B : ℝ) := by
  have h1 : (∏ p ∈ B.primeFactors, (p : ℝ)) ≤ (B : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hB (Nat.prod_primeFactors_dvd B)
  have hpos : (0 : ℝ) < ∏ p ∈ B.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hlog : Real.log (∏ p ∈ B.primeFactors, (p : ℝ)) = ∑ p ∈ B.primeFactors, Real.log (p : ℝ) :=
    Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← hlog]
  exact Real.log_le_log hpos h1

private lemma sum_Ioc_abs_vonMangoldt_sub_wOdd_le (a1 b1 : ℕ) :
    ∑ p ∈ Finset.Ioc a1 b1, |vonMangoldt p - wOdd p| ≤
      (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) := by
  have hlog_ge : ∀ p ∈ Finset.Ioc a1 b1, |vonMangoldt p - wOdd p| ≤
      if (p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p)) then Real.log (3 * (b1 : ℝ) + 3) else 0 := fun p hp => by
    have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
    have hpb : p ≤ b1 := (Finset.mem_Ioc.mp hp).2
    by_cases hcond : p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p)
    · rw [ite_eq_left hcond]
      have hΛ_ge : wOdd p ≤ vonMangoldt p := wOdd_le_vonMangoldt p
      rw [abs_of_nonneg (sub_nonneg.mpr hΛ_ge)]
      have h1 : vonMangoldt p ≤ Real.log (p : ℝ) := vonMangoldt_le_log
      have h2 : Real.log (p : ℝ) ≤ Real.log (3 * (b1 : ℝ) + 3) :=
        Real.log_le_log (by exact_mod_cast hp1) (by
          have : (p : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast hpb
          linarith)
      have h3 : 0 ≤ wOdd p := wOdd_nonneg p
      linarith
    · rw [ite_eq_right hcond]
      push Not at hcond
      have heq : vonMangoldt p = wOdd p := by
        by_cases hpr : Nat.Prime p
        · unfold wOdd wPrime
          rw [ite_eq_right hcond.1, ite_eq_left hpr, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        · have hnotpp : ¬ IsPrimePow p := fun hpp => hcond.2 hpr hpp
          unfold wOdd wPrime
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp]
          split_ifs <;> simp [hpr]
      rw [heq, sub_self, abs_zero]
  have hcard_bad : (((Finset.Ioc a1 b1).filter (fun p => p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p))).card : ℝ) ≤
      16 * Real.sqrt (b1 : ℝ) + 1 := by
    have hsub : (Finset.Ioc a1 b1).filter (fun p => p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p)) ⊆
        insert 2 ((Finset.Icc 1 b1).filter (fun p => ¬ Nat.Prime p ∧ IsPrimePow p)) := fun p hp => by
      obtain ⟨hpI, hcond⟩ := Finset.mem_filter.mp hp
      rcases hcond with rfl | hpp
      · exact Finset.mem_insert_self 2 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, (Finset.mem_Ioc.mp hpI).2⟩, hpp⟩)
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hc2 : (((Finset.Icc 1 b1).filter (fun p => ¬ Nat.Prime p ∧ IsPrimePow p)).card : ℝ) ≤
        16 * Real.sqrt (b1 : ℝ) := card_proper_prime_powers_le b1
    have hcR : (((Finset.Ioc a1 b1).filter (fun p => p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p))).card : ℝ) ≤
        (((Finset.Icc 1 b1).filter (fun p => ¬ Nat.Prime p ∧ IsPrimePow p)).card : ℝ) + 1 := by
      exact_mod_cast hc1
    linarith
  have hlog_nn : 0 ≤ Real.log (3 * (b1 : ℝ) + 3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b1])
  calc ∑ p ∈ Finset.Ioc a1 b1, |vonMangoldt p - wOdd p|
      ≤ ∑ p ∈ Finset.Ioc a1 b1,
          if (p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p)) then Real.log (3 * (b1 : ℝ) + 3) else 0 :=
        Finset.sum_le_sum hlog_ge
    _ = (((Finset.Ioc a1 b1).filter (fun p => p = 2 ∨ (¬ Nat.Prime p ∧ IsPrimePow p))).card : ℝ) *
          Real.log (3 * (b1 : ℝ) + 3) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) :=
        mul_le_mul_of_nonneg_right hcard_bad hlog_nn

set_option maxHeartbeats 800000 in
/-- Reduces the shift correlation `P_sum(k)` to Fourier coefficients of `F_Φ = F_H * K_Φ` and `W_Φ`
plus the exact `(WW)` main term `Lphi * (B/φ(B)) * Sq (VMod z B) (B * k)`. -/
theorem P_sum_to_fourier_err {H : ℝ} (hH : 1 ≤ H) {z B P a1 b1 L k : ℕ}
    (hB : 0 < B) (hL : 1 ≤ L) (hb1_le : b1 ≤ P) (hk : 1 ≤ k) :
    let d := B * k
    let f : ℕ → ℝ := fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)
    let P_sum : ℝ := ∑ p ∈ (Finset.Icc 0 (P - d)).filter (fun p => Nat.Coprime p B), f p * f (p + d)
    let FPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
    let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
    ‖(P_sum : ℂ) -
      ((∫ x : AddCircle (1 : ℝ),
        (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) *
          fourier (-(d : ℤ)) x ∂haarAddCircle) +
       ((Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) d : ℝ) : ℂ))‖ ≤
      2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 +
      2 * (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B +
      2 * Real.log (B : ℝ) * wheelCoeff z B +
      6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 := by
  intro d f P_sum FPhi WPhi Lphi
  have hFPhi_eq (x : AddCircle (1 : ℝ)) :
      FPhi x = ∑ p ∈ Finset.Ioc a1 b1, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x :=
    conv_mangoldt_trapKernel hH a1 b1 L x
  -- Rewrite P_sum over Ioc a1 b1 with condition p + d ≤ b1
  have hP_sum_eq :
      P_sum =
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0) -
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p) else 0) -
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) else 0) +
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) else 0) := by
    have hsupp : P_sum =
        ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
          if p + d ≤ b1 then f p * f (p + d) else 0 := by
      dsimp only [P_sum]
      refine Finset.sum_bij_ne_zero (fun p _ _ => p) (fun p hp hne => ?_)
        (fun _ _ _ _ _ _ h => h) (fun p hp hne => ?_) (fun p _ hne => ?_)
      · obtain ⟨hpI, hcB⟩ := Finset.mem_filter.mp hp
        have hf1 : f p ≠ 0 := left_ne_zero_of_mul hne
        have hf2 : f (p + d) ≠ 0 := right_ne_zero_of_mul hne
        have hgt : a1 < p := by
          by_contra hle; push Not at hle
          exact hf1 (by dsimp only [f]; rw [trapWeight_eq_zero_of_le hle, zero_mul])
        have hle1 : p ≤ b1 := by
          by_contra hgt1; push Not at hgt1
          exact hf1 (by dsimp only [f]; rw [trapWeight_eq_zero_of_gt hgt1, zero_mul])
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle1⟩, hcB⟩
      · obtain ⟨hpI, hcB⟩ := Finset.mem_filter.mp hp
        have hpd : p + d ≤ b1 := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
        have hle_sub : p ≤ P - d := by omega
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, hle_sub⟩, hcB⟩, ?_, rfl⟩
        rwa [ite_eq_left hpd] at hne
      · have hf2 : f (p + d) ≠ 0 := right_ne_zero_of_mul hne
        have hpd : p + d ≤ b1 := by
          by_contra hgt1; push Not at hgt1
          exact hf2 (by dsimp only [f]; rw [trapWeight_eq_zero_of_gt hgt1, zero_mul])
        rw [ite_eq_left hpd]
    rw [hsupp, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpd : p + d ≤ b1
    · rw [ite_eq_left hpd, ite_eq_left hpd, ite_eq_left hpd, ite_eq_left hpd, ite_eq_left hpd]
      dsimp only [f]; ring
    · rw [ite_eq_right hpd, ite_eq_right hpd, ite_eq_right hpd, ite_eq_right hpd, ite_eq_right hpd]; ring
  -- Evaluate the Fourier integral exactly
  have hF_cont : Continuous FPhi := by
    have hF_fun : FPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x :=
      funext hFPhi_eq
    rw [hF_fun]
    have hgen : ∀ (s : Finset ℕ), Continuous (fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ s, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (fourier (a : ℤ)).continuous).add ih
    exact hgen _
  have hW_cont : Continuous WPhi := by
    dsimp only [WPhi]
    have hgen : ∀ (s : Finset ℕ), Continuous (fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ s, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (continuous_const.mul (fourier (a : ℤ)).continuous).add ih
    exact hgen _
  have hint1 : Integrable (fun x : AddCircle (1 : ℝ) => ((‖FPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x) haarAddCircle :=
    ((Complex.continuous_ofReal.comp (hF_cont.norm.pow 2)).mul (fourier (-(d : ℤ))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : AddCircle (1 : ℝ) => (WPhi x * starRingEnd ℂ (FPhi x)) * fourier (-(d : ℤ)) x) haarAddCircle :=
    ((hW_cont.mul (Complex.continuous_conj.comp hF_cont)).mul (fourier (-(d : ℤ))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint3 : Integrable (fun x : AddCircle (1 : ℝ) => (FPhi x * starRingEnd ℂ (WPhi x)) * fourier (-(d : ℤ)) x) haarAddCircle :=
    ((hF_cont.mul (Complex.continuous_conj.comp hW_cont)).mul (fourier (-(d : ℤ))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFourier_eval :
      (∫ x : AddCircle (1 : ℝ),
        (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) *
          fourier (-(d : ℤ)) x ∂haarAddCircle) =
      (((∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0) -
        (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p) else 0) -
        (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) else 0) : ℝ) : ℂ) := by
    have hsplit_int : (fun x : AddCircle (1 : ℝ) =>
        (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) *
          fourier (-(d : ℤ)) x) =
        fun x => (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x -
          (WPhi x * starRingEnd ℂ (FPhi x)) * fourier (-(d : ℤ)) x) -
          (FPhi x * starRingEnd ℂ (WPhi x)) * fourier (-(d : ℤ)) x := by ext x; ring
    have hint12 : Integrable (fun x : AddCircle (1 : ℝ) =>
        ((‖FPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x -
        (WPhi x * starRingEnd ℂ (FPhi x)) * fourier (-(d : ℤ)) x) haarAddCircle :=
      hint1.sub hint2
    rw [hsplit_int, MeasureTheory.integral_sub hint12 hint3, MeasureTheory.integral_sub hint1 hint2]
    have hI1 : (∫ x : AddCircle (1 : ℝ), ((‖FPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x ∂haarAddCircle) =
        ((∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0 : ℝ) : ℂ) := by
      simp_rw [hFPhi_eq]
      have h1 := trig_poly_sq_fourier_coeff (fun p => vonMangoldt p * trapWeight a1 b1 L p) a1 b1 d
      rw [h1]; congr 1; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hI2 : (∫ x : AddCircle (1 : ℝ), (WPhi x * starRingEnd ℂ (FPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) =
        ((∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p) else 0 : ℝ) : ℂ) := by
      simp_rw [hFPhi_eq]
      dsimp only [WPhi]
      rw [trig_poly_cross_fourier_coeff
        (fun p => ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ))
        (fun p => ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ)) a1 b1 d]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [Complex.conj_ofReal]; push_cast; ring
      · simp
    have hI3 : (∫ x : AddCircle (1 : ℝ), (FPhi x * starRingEnd ℂ (WPhi x)) * fourier (-(d : ℤ)) x ∂haarAddCircle) =
        ((∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then
          (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) else 0 : ℝ) : ℂ) := by
      simp_rw [hFPhi_eq]
      dsimp only [WPhi]
      rw [trig_poly_cross_fourier_coeff
        (fun p => ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ))
        (fun p => ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ)) a1 b1 d]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [Complex.conj_ofReal]; push_cast; ring
      · simp
    rw [hI1, hI2, hI3]; push_cast; ring
  rw [hFourier_eval, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hP_sum_eq]
  -- Bound the 4 real differences: (PP), (PW), (WP), (WW)
  have hlog_nn : 0 ≤ Real.log (3 * (b1 : ℝ) + 3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b1])
  have hwc_nn : 0 ≤ wheelCoeff z B := by unfold wheelCoeff; positivity
  have hΛ_le (p : ℕ) (hp : p ∈ Finset.Ioc a1 b1) : vonMangoldt p ≤ Real.log (3 * (b1 : ℝ) + 3) := by
    have h1 : vonMangoldt p ≤ Real.log (p : ℝ) := vonMangoldt_le_log
    have hp1 : 1 ≤ p := by have := (Finset.mem_Ioc.mp hp).1; omega
    have hpb : (p : ℝ) ≤ (b1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp).2
    exact h1.trans (Real.log_le_log (by exact_mod_cast hp1) (by linarith))
  have hwOdd_le (p : ℕ) (hp : p ∈ Finset.Ioc a1 b1) : wOdd p ≤ Real.log (3 * (b1 : ℝ) + 3) :=
    (wOdd_le_vonMangoldt p).trans (hΛ_le p hp)
  -- (1) (PP) difference: dropping (p, B) = 1 changes nothing!
  have hPP_drop_cop :
      (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
        if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0) =
      ∑ p ∈ Finset.Ioc a1 b1,
        if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : Nat.Coprime p B
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      symm
      by_cases hpd : p + d ≤ b1
      · rw [ite_eq_left hpd]
        by_cases hpr : Nat.Prime p
        · have hpB : p ∣ B := by
            by_contra hnd; exact hc (hpr.coprime_iff_not_dvd.mpr hnd)
          have hpd_dvd : p ∣ p + d := dvd_add dvd_rfl (dvd_trans hpB ⟨k, rfl⟩)
          have hpd_not_pr : ¬ Nat.Prime (p + d) := fun hpr2 => by
            have heq := (Nat.prime_dvd_prime_iff_eq hpr hpr2).mp hpd_dvd
            have hd_pos : 0 < d := Nat.mul_pos hB hk
            omega
          unfold wOdd wPrime
          simp [hpd_not_pr]
        · unfold wOdd wPrime; simp [hpr]
      · rw [ite_eq_right hpd]
  have hPP_err :
      |(∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
          if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0) -
        (∑ p ∈ Finset.Ioc a1 b1,
          if p + d ≤ b1 then (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0)| ≤
      2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 := by
    rw [hPP_drop_cop, ← Finset.sum_sub_distrib]
    have hpt (p : ℕ) (hp : p ∈ Finset.Ioc a1 b1) :
        |(if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0) -
         (if p + d ≤ b1 then (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0)| ≤
        Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt p - wOdd p| +
        (if p + d ≤ b1 then Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt (p + d) - wOdd (p + d)| else 0) := by
      by_cases hpd : p + d ≤ b1
      · rw [ite_eq_left hpd, ite_eq_left hpd, ite_eq_left hpd]
        have hpd_mem : p + d ∈ Finset.Ioc a1 b1 :=
          Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hp).1; omega, hpd⟩
        have h1 : (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) -
            (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) =
            -(trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)) *
              ((vonMangoldt p - wOdd p) * wOdd (p + d) + vonMangoldt p * (vonMangoldt (p + d) - wOdd (p + d))) := by ring
        rw [h1, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _))]
        have ht1 : trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) ≤ 1 :=
          (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _)
            (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)
        calc (trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d)) *
              |(vonMangoldt p - wOdd p) * wOdd (p + d) + vonMangoldt p * (vonMangoldt (p + d) - wOdd (p + d))|
            ≤ 1 * (|(vonMangoldt p - wOdd p) * wOdd (p + d)| + |vonMangoldt p * (vonMangoldt (p + d) - wOdd (p + d))|) :=
              mul_le_mul ht1 (abs_add_le _ _) (abs_nonneg _) zero_le_one
          _ = |vonMangoldt p - wOdd p| * wOdd (p + d) + vonMangoldt p * |vonMangoldt (p + d) - wOdd (p + d)| := by
              rw [one_mul, abs_mul, abs_mul, abs_of_nonneg (wOdd_nonneg _), abs_of_nonneg vonMangoldt_nonneg]
          _ ≤ Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt p - wOdd p| +
                Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt (p + d) - wOdd (p + d)| := by
              have ha := mul_le_mul_of_nonneg_left (hwOdd_le (p + d) hpd_mem) (abs_nonneg (vonMangoldt p - wOdd p))
              have hb := mul_le_mul_of_nonneg_right (hΛ_le p hp) (abs_nonneg (vonMangoldt (p + d) - wOdd (p + d)))
              linarith
      · simp only [hpd, ↓reduceIte, sub_self, abs_zero, add_zero]
        exact mul_nonneg hlog_nn (abs_nonneg _)
    have hshift_sum :
        (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0) ≤
        ∑ q ∈ Finset.Ioc a1 b1, |vonMangoldt q - wOdd q| := by
      rw [← Finset.sum_filter]
      have hsub : ((Finset.Ioc a1 b1).filter (fun p => p + d ≤ b1)).image (fun p => p + d) ⊆ Finset.Ioc a1 b1 := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hpF, rfl⟩
        obtain ⟨hpI, hpd⟩ := Finset.mem_filter.mp hpF
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, hpd⟩
      rw [← Finset.sum_image (f := fun q => |vonMangoldt q - wOdd q|) (fun _ _ _ _ h => by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    calc |∑ p ∈ Finset.Ioc a1 b1, ((if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0) -
            (if p + d ≤ b1 then (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0))|
        ≤ ∑ p ∈ Finset.Ioc a1 b1, (Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt p - wOdd p| +
            (if p + d ≤ b1 then Real.log (3 * (b1 : ℝ) + 3) * |vonMangoldt (p + d) - wOdd (p + d)| else 0)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ = Real.log (3 * (b1 : ℝ) + 3) * (∑ p ∈ Finset.Ioc a1 b1, |vonMangoldt p - wOdd p|) +
          Real.log (3 * (b1 : ℝ) + 3) * (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.mul_sum]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      _ ≤ 2 * Real.log (3 * (b1 : ℝ) + 3) * (∑ p ∈ Finset.Ioc a1 b1, |vonMangoldt p - wOdd p|) := by
          have := mul_le_mul_of_nonneg_left hshift_sum hlog_nn; linarith
      _ ≤ 2 * Real.log (3 * (b1 : ℝ) + 3) * ((16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_abs_vonMangoldt_sub_wOdd_le a1 b1) (by positivity)
      _ = 2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 := by ring
  -- Helper for (PW) and (WP)
  have hPW_generic (useShift : Bool) :
      |(∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
          if p + d ≤ b1 then
            (if useShift then
              (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p)
            else
              (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p)) else 0) -
       (∑ p ∈ Finset.Ioc a1 b1,
          if p + d ≤ b1 then
            (if useShift then
              (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p)
            else
              (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p)) else 0)| ≤
      (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B +
      Real.log (B : ℝ) * wheelCoeff z B := by
    -- Split into dropping (p, B) = 1 (cost ≤ log B * wheelCoeff) and wOdd → Λ (cost ≤ (16√b1+1) log * wheelCoeff)
    let g1 (p : ℕ) : ℝ := if p + d ≤ b1 then
      (if useShift then
        (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p)
      else
        (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p)) else 0
    let g2 (p : ℕ) : ℝ := if p + d ≤ b1 then
      (if useShift then
        (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p)
      else
        (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p)) else 0
    have hsplit_g : (∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B), g1 p) -
        (∑ p ∈ Finset.Ioc a1 b1, g2 p) =
        -((∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p)) +
        (∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Ioc a1 b1) (fun p => Nat.Coprime p B) g1
      rw [Finset.sum_sub_distrib]; linarith
    have hdrop : |∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p| ≤
        Real.log (B : ℝ) * wheelCoeff z B := by
      have hww_le (m : ℕ) : 0 ≤ wheelWeight z B m ∧ wheelWeight z B m ≤ wheelCoeff z B := by
        unfold wheelWeight; split_ifs <;> [exact ⟨hwc_nn, le_rfl⟩; exact ⟨le_rfl, hwc_nn⟩]
      have hpt (p : ℕ) (hnc : ¬ Nat.Coprime p B) : |g1 p| ≤
          wheelCoeff z B * (if useShift then
            (if p + d ≤ b1 ∧ Nat.Prime (p + d) ∧ p + d ∣ B then Real.log ((p + d : ℕ) : ℝ) else 0)
          else
            (if Nat.Prime p ∧ p ∣ B then Real.log (p : ℝ) else 0)) := by
        dsimp only [g1]
        by_cases hpd : p + d ≤ b1
        · rw [ite_eq_left hpd]
          cases useShift
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hpr : Nat.Prime p
            · have hpB : p ∣ B := by by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd)
              rw [ite_eq_left ⟨hpr, hpB⟩]
              have hnn : 0 ≤ (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p) :=
                mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1)
                  (mul_nonneg (trapWeight_nonneg _ _ _ _) (wOdd_nonneg _))
              rw [abs_of_nonneg hnn]
              have h1 : trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d) ≤ wheelCoeff z B :=
                (mul_le_mul (trapWeight_le_one _ _ _ _) (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
              have h2 : trapWeight a1 b1 L p * wOdd p ≤ Real.log (p : ℝ) := by
                have hw_le : wOdd p ≤ Real.log (p : ℝ) := (wOdd_le_vonMangoldt p).trans vonMangoldt_le_log
                exact (mul_le_mul (trapWeight_le_one _ _ _ _) hw_le (wOdd_nonneg _) zero_le_one).trans (by rw [one_mul])
              exact mul_le_mul h1 h2 (mul_nonneg (trapWeight_nonneg _ _ _ _) (wOdd_nonneg _)) hwc_nn
            · have h0 : wOdd p = 0 := by unfold wOdd wPrime; simp [hpr]
              rw [h0, mul_zero, mul_zero, abs_zero]
              split_ifs with hcond
              · exact mul_nonneg hwc_nn (Real.log_nonneg (by exact_mod_cast hcond.1.one_le))
              · rw [mul_zero]
          · simp only [↓reduceIte]
            by_cases hpr : Nat.Prime (p + d)
            · have hnc2 : ¬ Nat.Coprime (p + d) B := fun hc2 => hnc (by
                have heq : p + d = p + B * k := rfl
                rw [heq, Nat.coprime_add_mul_left_left] at hc2; exact hc2)
              have hpB : p + d ∣ B := by by_contra hnd; exact hnc2 (hpr.coprime_iff_not_dvd.mpr hnd)
              rw [ite_eq_left ⟨hpd, hpr, hpB⟩]
              have hnn : 0 ≤ (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) :=
                mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (wOdd_nonneg _))
                  (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1)
              rw [abs_of_nonneg hnn]
              have h1 : trapWeight a1 b1 L (p + d) * wOdd (p + d) ≤ Real.log ((p + d : ℕ) : ℝ) := by
                have hw_le : wOdd (p + d) ≤ Real.log ((p + d : ℕ) : ℝ) := (wOdd_le_vonMangoldt _).trans vonMangoldt_le_log
                exact (mul_le_mul (trapWeight_le_one _ _ _ _) hw_le (wOdd_nonneg _) zero_le_one).trans (by rw [one_mul])
              have h2 : trapWeight a1 b1 L p * wheelWeight z B p ≤ wheelCoeff z B :=
                (mul_le_mul (trapWeight_le_one _ _ _ _) (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
              calc (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p)
                  ≤ Real.log ((p + d : ℕ) : ℝ) * wheelCoeff z B :=
                    mul_le_mul h1 h2 (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1)
                      (Real.log_nonneg (by exact_mod_cast hpr.one_le))
                _ = wheelCoeff z B * Real.log ((p + d : ℕ) : ℝ) := mul_comm _ _
            · have h0 : wOdd (p + d) = 0 := by unfold wOdd wPrime; simp [hpr]
              rw [h0, mul_zero, zero_mul, abs_zero]
              split_ifs with hcond
              · exact mul_nonneg hwc_nn (Real.log_nonneg (by exact_mod_cast hcond.2.1.one_le))
              · rw [mul_zero]
        · rw [ite_eq_right hpd, abs_zero]
          cases useShift <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · split_ifs with hc
            · exact mul_nonneg hwc_nn (Real.log_nonneg (by exact_mod_cast hc.1.one_le))
            · rw [mul_zero]
          · split_ifs with hc
            · exact mul_nonneg hwc_nn (Real.log_nonneg (by exact_mod_cast hc.2.1.one_le))
            · rw [mul_zero]
      have hsum_log :
          ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B),
            (if useShift then
              (if p + d ≤ b1 ∧ Nat.Prime (p + d) ∧ p + d ∣ B then Real.log ((p + d : ℕ) : ℝ) else 0)
            else
              (if Nat.Prime p ∧ p ∣ B then Real.log (p : ℝ) else 0)) ≤
          Real.log (B : ℝ) := by
        cases useShift
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← Finset.sum_filter]
          have hsub : ((Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B)).filter (fun p => Nat.Prime p ∧ p ∣ B) ⊆
              B.primeFactors := fun p hp =>
            Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, hB.ne'⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)).trans
            (sum_prime_dvd_log_le hB)
        · simp only [↓reduceIte]
          rw [← Finset.sum_filter]
          let T := ((Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B)).filter
            (fun p => p + d ≤ b1 ∧ Nat.Prime (p + d) ∧ p + d ∣ B)
          have hsub : T.image (fun p => p + d) ⊆ B.primeFactors := fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨p, hpT, rfl⟩
            have hc := (Finset.mem_filter.mp hpT).2
            exact Nat.mem_primeFactors.mpr ⟨hc.2.1, hc.2.2, hB.ne'⟩
          rw [← Finset.sum_image (f := fun q : ℕ => Real.log (q : ℝ)) (fun _ _ _ _ h => by omega)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)).trans
            (sum_prime_dvd_log_le hB)
      calc |∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p|
          ≤ ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), |g1 p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B),
              wheelCoeff z B * (if useShift then
                (if p + d ≤ b1 ∧ Nat.Prime (p + d) ∧ p + d ∣ B then Real.log ((p + d : ℕ) : ℝ) else 0)
              else
                (if Nat.Prime p ∧ p ∣ B then Real.log (p : ℝ) else 0)) :=
            Finset.sum_le_sum fun p hp => hpt p (Finset.mem_filter.mp hp).2
        _ = wheelCoeff z B * ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B),
              (if useShift then
                (if p + d ≤ b1 ∧ Nat.Prime (p + d) ∧ p + d ∣ B then Real.log ((p + d : ℕ) : ℝ) else 0)
              else
                (if Nat.Prime p ∧ p ∣ B then Real.log (p : ℝ) else 0)) := by rw [← Finset.mul_sum]
        _ ≤ wheelCoeff z B * Real.log (B : ℝ) := mul_le_mul_of_nonneg_left hsum_log hwc_nn
        _ = Real.log (B : ℝ) * wheelCoeff z B := mul_comm _ _
    have hpp_diff : |∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)| ≤
        (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B := by
      have hww_le (m : ℕ) : 0 ≤ wheelWeight z B m ∧ wheelWeight z B m ≤ wheelCoeff z B := by
        unfold wheelWeight; split_ifs <;> [exact ⟨hwc_nn, le_rfl⟩; exact ⟨le_rfl, hwc_nn⟩]
      have hpt (p : ℕ) : |g1 p - g2 p| ≤
          wheelCoeff z B * (if useShift then
            (if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0)
          else |vonMangoldt p - wOdd p|) := by
        dsimp only [g1, g2]
        by_cases hpd : p + d ≤ b1
        · rw [ite_eq_left hpd, ite_eq_left hpd]
          cases useShift
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p) -
                (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p) =
                -((trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d) * trapWeight a1 b1 L p) *
                  (vonMangoldt p - wOdd p)) := by ring
            rw [h1, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1) (trapWeight_nonneg _ _ _ _))]
            have hfac : trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d) * trapWeight a1 b1 L p ≤ wheelCoeff z B := by
              have ha : trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d) ≤ wheelCoeff z B :=
                (mul_le_mul (trapWeight_le_one _ _ _ _) (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
              exact (mul_le_mul ha (trapWeight_le_one _ _ _ _) (trapWeight_nonneg _ _ _ _) hwc_nn).trans (by rw [mul_one])
            exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
          · simp only [↓reduceIte, ite_eq_left hpd]
            have h1 : (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) -
                (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) =
                -((trapWeight a1 b1 L (p + d) * trapWeight a1 b1 L p * wheelWeight z B p) *
                  (vonMangoldt (p + d) - wOdd (p + d))) := by ring
            rw [h1, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _)) (hww_le _).1)]
            have hfac : trapWeight a1 b1 L (p + d) * trapWeight a1 b1 L p * wheelWeight z B p ≤ wheelCoeff z B := by
              have ha : trapWeight a1 b1 L (p + d) * trapWeight a1 b1 L p ≤ 1 :=
                (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _) (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)
              exact (mul_le_mul ha (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
            exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
        · rw [ite_eq_right hpd, ite_eq_right hpd, sub_self, abs_zero]
          cases useShift <;> simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hpd] <;> positivity
      have hsum_v :
          ∑ p ∈ Finset.Ioc a1 b1,
            (if useShift then (if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0)
             else |vonMangoldt p - wOdd p|) ≤
          (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) := by
        cases useShift
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sum_Ioc_abs_vonMangoldt_sub_wOdd_le a1 b1
        · simp only [↓reduceIte]
          rw [← Finset.sum_filter]
          have hsub : ((Finset.Ioc a1 b1).filter (fun p => p + d ≤ b1)).image (fun p => p + d) ⊆ Finset.Ioc a1 b1 := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hpF, rfl⟩
            obtain ⟨hpI, hpd⟩ := Finset.mem_filter.mp hpF
            exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, hpd⟩
          rw [← Finset.sum_image (f := fun q => |vonMangoldt q - wOdd q|) (fun _ _ _ _ h => by omega)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
            (sum_Ioc_abs_vonMangoldt_sub_wOdd_le a1 b1)
      calc |∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)|
          ≤ ∑ p ∈ Finset.Ioc a1 b1, |g1 p - g2 p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Finset.Ioc a1 b1, wheelCoeff z B *
              (if useShift then (if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0)
               else |vonMangoldt p - wOdd p|) := Finset.sum_le_sum fun p _ => hpt p
        _ = wheelCoeff z B * ∑ p ∈ Finset.Ioc a1 b1,
              (if useShift then (if p + d ≤ b1 then |vonMangoldt (p + d) - wOdd (p + d)| else 0)
               else |vonMangoldt p - wOdd p|) := by rw [← Finset.mul_sum]
        _ ≤ wheelCoeff z B * ((16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left hsum_v hwc_nn
        _ = (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B := by ring
    rw [hsplit_g]
    calc |-∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p +
            ∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)|
        ≤ |-∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p| +
          |∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)| := abs_add_le _ _
      _ = |∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => ¬ Nat.Coprime p B), g1 p| +
          |∑ p ∈ Finset.Ioc a1 b1, (g1 p - g2 p)| := by rw [abs_neg]
      _ ≤ Real.log (B : ℝ) * wheelCoeff z B +
          (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B := add_le_add hdrop hpp_diff
      _ = (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B +
          Real.log (B : ℝ) * wheelCoeff z B := add_comm _ _
  have hPW_err := hPW_generic false
  have hWP_err := hPW_generic true
  simp only [Bool.false_eq_true, ↓reduceIte] at hPW_err
  simp only [↓reduceIte] at hWP_err
  have hWW_err := ww_shift_sum_err (z := z) (B := B) (a1 := a1) (b1 := b1) (L := L) (d := d) hB hL ⟨k, rfl⟩
  set sPP := ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
    if p + d ≤ b1 then (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) else 0
  set sPW := ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
    if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * wOdd p) else 0
  set sWP := ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
    if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * wOdd (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) else 0
  set sWW := ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
    if p + d ≤ b1 then (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) else 0
  set tPP := ∑ p ∈ Finset.Ioc a1 b1,
    if p + d ≤ b1 then (trapWeight a1 b1 L p * vonMangoldt p) * (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) else 0
  set tPW := ∑ p ∈ Finset.Ioc a1 b1,
    if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) * (trapWeight a1 b1 L p * vonMangoldt p) else 0
  set tWP := ∑ p ∈ Finset.Ioc a1 b1,
    if p + d ≤ b1 then (trapWeight a1 b1 L (p + d) * vonMangoldt (p + d)) * (trapWeight a1 b1 L p * wheelWeight z B p) else 0
  set tWW := Lphi * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) d
  have hrew : (sPP - sPW - sWP + sWW) - (tPP - tPW - tWP + tWW) =
      (sPP - tPP) - (sPW - tPW) - (sWP - tWP) + (sWW - tWW) := by ring
  rw [hrew]
  calc |(sPP - tPP) - (sPW - tPW) - (sWP - tWP) + (sWW - tWW)|
      ≤ |(sPP - tPP) - (sPW - tPW) - (sWP - tWP)| + |sWW - tWW| := abs_add_le _ _
    _ ≤ |(sPP - tPP) - (sPW - tPW)| + |sWP - tWP| + |sWW - tWW| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ |sPP - tPP| + |sPW - tPW| + |sWP - tWP| + |sWW - tWW| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith

/-! ### 4. Pointwise Bound for High-Singular Shifts and Diagonal Bound -/

/-- Pointwise bound on `|P_sum(k)|` for the high-singular tail `singular(k) > Λ`. -/
theorem P_sum_pointwise_le {C_pair : ℝ} (hC0 : 0 < C_pair)
    (hC : ∀ (a L d : ℕ), 2 ≤ L → 0 < d → 2 ∣ d →
      (((Finset.Ioc a (a + L)).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + d))).card : ℝ) ≤
        C_pair * (L : ℝ) * CentralSelberg.singular d / (Real.log (L : ℝ)) ^ 2)
    {z B P a1 b1 L k : ℕ} {h : ℝ} (hz : 2 ≤ z) (hB : 0 < B) (hBodd : Odd B) (hL : 1 ≤ L)
    (hh : 9 ≤ h) (hP : P = Nat.floor h) (hb1_le : b1 ≤ P) (hk : 1 ≤ k) (hkeven : Even k) :
    let d := B * k
    let f : ℕ → ℝ := fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)
    |∑ p ∈ (Finset.Icc 0 (P - d)).filter (fun p => Nat.Coprime p B), f p * f (p + d)| ≤
      (4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
        (CentralSelberg.singular k + (z : ℝ) ^ 2) +
      6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 := by
  intro d f
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hBrat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) :=
    (one_le_div hBtot).mpr (by exact_mod_cast Nat.totient_le B)
  have hP_le : (P : ℝ) ≤ h := hP ▸ Nat.floor_le (by linarith)
  have hP_ge9 : 9 ≤ P := by rw [hP]; exact Nat.le_floor hh
  have hwc_le : wheelCoeff z B ≤ ((B : ℝ) / (B.totient : ℝ)) * (4 * (z : ℝ)) := by
    unfold wheelCoeff
    have h1 : (VMod z B : ℝ) / ((VMod z B).totient : ℝ) ≤ (z : ℝ) := VMod_div_totient_le (by omega)
    have h2 : (z : ℝ) ≤ 4 * (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) z]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hwc_nn : 0 ≤ wheelCoeff z B := by unfold wheelCoeff; positivity
  -- Restrict to Ioc a1 b1 with p + d ≤ b1 (where f p * f (p + d) is supported)
  have hsupp_eq :
      (∑ p ∈ (Finset.Icc 0 (P - d)).filter (fun p => Nat.Coprime p B), f p * f (p + d)) =
      ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B ∧ p + d ≤ b1), f p * f (p + d) := by
    refine Finset.sum_bij_ne_zero (fun p _ _ => p) (fun p hp hne => ?_)
      (fun _ _ _ _ _ _ h => h) (fun p hp hne => ?_) (fun _ _ _ => rfl)
    · obtain ⟨_, hcB⟩ := Finset.mem_filter.mp hp
      have hf1 : f p ≠ 0 := left_ne_zero_of_mul hne
      have hf2 : f (p + d) ≠ 0 := right_ne_zero_of_mul hne
      have hgt : a1 < p := by
        by_contra hle; push Not at hle
        exact hf1 (by dsimp only [f]; rw [trapWeight_eq_zero_of_le hle, zero_mul])
      have hle1 : p ≤ b1 := by
        by_contra hgt1; push Not at hgt1
        exact hf1 (by dsimp only [f]; rw [trapWeight_eq_zero_of_gt hgt1, zero_mul])
      have hpd : p + d ≤ b1 := by
        by_contra hgt1; push Not at hgt1
        exact hf2 (by dsimp only [f]; rw [trapWeight_eq_zero_of_gt hgt1, zero_mul])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle1⟩, hcB, hpd⟩
    · obtain ⟨_, hcB, hpd⟩ := Finset.mem_filter.mp hp
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, by omega⟩, hcB⟩, hne, rfl⟩
  rw [hsupp_eq]
  have hww_le (m : ℕ) : 0 ≤ wheelWeight z B m ∧ wheelWeight z B m ≤ wheelCoeff z B := by
    unfold wheelWeight; split_ifs <;> [exact ⟨hwc_nn, le_rfl⟩; exact ⟨le_rfl, hwc_nn⟩]
  have hwO (m : ℕ) : 0 ≤ wOdd m ∧ wOdd m ≤ wPrime m := ⟨wOdd_nonneg m, wOdd_le_wPrime m⟩
  have hpt (p : ℕ) : |f p * f (p + d)| ≤
      wPrime p * wPrime (p + d) +
      wheelCoeff z B * wPrime p +
      wheelCoeff z B * wPrime (p + d) +
      (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) := by
    dsimp only [f]
    have h1 : (trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) *
        (trapWeight a1 b1 L (p + d) * (wOdd (p + d) - wheelWeight z B (p + d))) =
        (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) -
        (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) -
        (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d)) +
        (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) := by ring
    rw [h1]
    have ha : |(trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d))| ≤ wPrime p * wPrime (p + d) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO p).1)
        (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO (p + d)).1))]
      exact mul_le_mul
        ((mul_le_mul (trapWeight_le_one _ _ _ _) (hwO p).2 (hwO p).1 zero_le_one).trans (by rw [one_mul]))
        ((mul_le_mul (trapWeight_le_one _ _ _ _) (hwO (p + d)).2 (hwO (p + d)).1 zero_le_one).trans (by rw [one_mul]))
        (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO (p + d)).1) (wPrime_nonneg p)
    have hb : |(trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))| ≤
        wheelCoeff z B * wPrime p := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO p).1)
        (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1))]
      have h1' : trapWeight a1 b1 L p * wOdd p ≤ wPrime p :=
        (mul_le_mul (trapWeight_le_one _ _ _ _) (hwO p).2 (hwO p).1 zero_le_one).trans (by rw [one_mul])
      have h2' : trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d) ≤ wheelCoeff z B :=
        (mul_le_mul (trapWeight_le_one _ _ _ _) (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
      exact (mul_le_mul h1' h2' (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1) (wPrime_nonneg p)).trans
        (le_of_eq (mul_comm _ _))
    have hc : |(trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d))| ≤
        wheelCoeff z B * wPrime (p + d) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1)
        (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO (p + d)).1))]
      have h1' : trapWeight a1 b1 L p * wheelWeight z B p ≤ wheelCoeff z B :=
        (mul_le_mul (trapWeight_le_one _ _ _ _) (hww_le _).2 (hww_le _).1 zero_le_one).trans (by rw [one_mul])
      have h2' : trapWeight a1 b1 L (p + d) * wOdd (p + d) ≤ wPrime (p + d) :=
        (mul_le_mul (trapWeight_le_one _ _ _ _) (hwO (p + d)).2 (hwO (p + d)).1 zero_le_one).trans (by rw [one_mul])
      exact mul_le_mul h1' h2' (mul_nonneg (trapWeight_nonneg _ _ _ _) (hwO (p + d)).1) hwc_nn
    have hd : |(trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))| =
        (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) :=
      abs_of_nonneg (mul_nonneg (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1)
        (mul_nonneg (trapWeight_nonneg _ _ _ _) (hww_le _).1))
    set x1 := (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d))
    set x2 := (trapWeight a1 b1 L p * wOdd p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
    set x3 := (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wOdd (p + d))
    set x4 := (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
    calc |x1 - x2 - x3 + x4| ≤ |x1 - x2 - x3| + |x4| := abs_add_le _ _
      _ ≤ |x1 - x2| + |x3| + |x4| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ |x1| + |x2| + |x3| + |x4| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ _ := by linarith
  let S := (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B ∧ p + d ≤ b1)
  have hsing_ge1 : 1 ≤ CentralSelberg.singular k := CentralSelberg.singular_one_le k
  have hsing_mul : CentralSelberg.singular d ≤ Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k := by
    have hsub_pf : d.primeFactors.filter (fun p => 2 < p) ⊆
        B.primeFactors.filter (fun p => 2 < p) ∪ k.primeFactors.filter (fun p => 2 < p) := fun p hp => by
      obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hpf
      rcases hpr.dvd_mul.mp hpd with hpB | hpk
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpB, hB.ne'⟩, hp2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk, by omega⟩, hp2⟩)
    have h1 : CentralSelberg.singular d ≤ CentralSelberg.singular B * CentralSelberg.singular k := by
      rw [singular_eq_prod_sub, singular_eq_prod_sub, singular_eq_prod_sub]
      have hge1 : ∀ p ∈ B.primeFactors.filter (fun p => 2 < p) ∪ k.primeFactors.filter (fun p => 2 < p),
          (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := fun p hp => by
        have hp2 : 2 < p := by
          rcases Finset.mem_union.mp hp with h1 | h2 <;> exact (Finset.mem_filter.mp (by assumption)).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [one_le_div (by linarith)]; linarith
      have hle_u := prod_le_prod_subset_one_le hsub_pf fun p hp => hge1 p hp
      have hprod_u :
          ∏ p ∈ B.primeFactors.filter (fun p => 2 < p) ∪ k.primeFactors.filter (fun p => 2 < p),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
          (∏ p ∈ B.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
        have hpi := Finset.prod_union_inter
          (s₁ := B.primeFactors.filter (fun p => 2 < p))
          (s₂ := k.primeFactors.filter (fun p => 2 < p))
          (f := fun p : ℕ => (((p : ℝ) - 1) / ((p : ℝ) - 2)))
        have hinter_ge1 : (1 : ℝ) ≤ ∏ p ∈ B.primeFactors.filter (fun p => 2 < p) ∩ k.primeFactors.filter (fun p => 2 < p),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          prod_one_le_real fun p hp => hge1 p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
        have hu_nn : 0 ≤ ∏ p ∈ B.primeFactors.filter (fun p => 2 < p) ∪ k.primeFactors.filter (fun p => 2 < p),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          Finset.prod_nonneg fun p hp => by linarith [hge1 p hp]
        nlinarith
      exact hle_u.trans hprod_u
    have hB_sing := singular_le_exp_two_mul_totient_ratio hB
    exact h1.trans (mul_le_mul_of_nonneg_right hB_sing (by linarith))
  -- (1) PP bound: ≤ (4 * C_pair * exp 2 + 16) * (B/φ(B)) * h * singular k
  have hPP_bd : ∑ p ∈ S, wPrime p * wPrime (p + d) ≤
      (4 * C_pair * Real.exp 2 + 16) * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by
    by_cases hPd : P - d ≤ Nat.sqrt P
    · have hsub : S ⊆ Finset.Icc 1 (Nat.sqrt P) := fun p hp => by
        obtain ⟨hpI, _, hpd⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, by omega⟩
      have hcard : (S.card : ℝ) ≤ Real.sqrt (P : ℝ) := by
        have hc : S.card ≤ Nat.sqrt P := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        have hsqrt_le : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le P
        exact (by exact_mod_cast hc : (S.card : ℝ) ≤ (Nat.sqrt P : ℝ)).trans hsqrt_le
      have hpt2 : ∀ p ∈ S, wPrime p * wPrime (p + d) ≤ (Real.log (P : ℝ)) ^ 2 := fun p hp => by
        obtain ⟨hpI, _, hpd⟩ := Finset.mem_filter.mp hp
        have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
        have hw1 : wPrime p ≤ Real.log (P : ℝ) := by
          unfold wPrime; split_ifs with hpr
          · exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (Finset.mem_Ioc.mp hpI).2.trans hb1_le)
          · exact Real.log_nonneg hP1
        have hw2 : wPrime (p + d) ≤ Real.log (P : ℝ) := by
          unfold wPrime; split_ifs with hpr
          · exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpd.trans hb1_le)
          · exact Real.log_nonneg hP1
        calc wPrime p * wPrime (p + d) ≤ Real.log (P : ℝ) * Real.log (P : ℝ) :=
              mul_le_mul hw1 hw2 (wPrime_nonneg _) (Real.log_nonneg hP1)
          _ = (Real.log (P : ℝ)) ^ 2 := (sq _).symm
      have hlog_sq_le : (Real.log (P : ℝ)) ^ 2 ≤ 16 * Real.sqrt (P : ℝ) := by
        have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        have h1 : Real.log (P : ℝ) = 4 * Real.log ((P : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_rpow hP0]; ring
        have h2 : Real.log ((P : ℝ) ^ (1 / 4 : ℝ)) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hP0 _)).trans (by linarith)
        have h3 : Real.log (P : ℝ) ≤ 4 * (P : ℝ) ^ (1 / 4 : ℝ) := by linarith
        have hsq := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))) h3 2
        have hp4 : ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt (P : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, Real.sqrt_eq_rpow]; norm_num
        rw [mul_pow, hp4] at hsq; norm_num at hsq; exact hsq
      calc ∑ p ∈ S, wPrime p * wPrime (p + d)
          ≤ ∑ _p ∈ S, (Real.log (P : ℝ)) ^ 2 := Finset.sum_le_sum hpt2
        _ = (S.card : ℝ) * (Real.log (P : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.sqrt (P : ℝ) * (16 * Real.sqrt (P : ℝ)) :=
            mul_le_mul hcard hlog_sq_le (sq_nonneg _) (Real.sqrt_nonneg _)
        _ = 16 * (P : ℝ) := by rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg P)]
        _ ≤ 16 * h := mul_le_mul_of_nonneg_left hP_le (by norm_num)
        _ ≤ (4 * C_pair * Real.exp 2 + 16) * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by
            have h1 : 16 * h ≤ 16 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by
              have hfac : (1 : ℝ) ≤ ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k := by nlinarith
              nlinarith
            have h2 : 0 ≤ (4 * C_pair * Real.exp 2) * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by positivity
            linarith
    · push Not at hPd
      have hsqrtP_ge3 : 3 ≤ Nat.sqrt P := by
        rw [Nat.le_sqrt]; omega
      have hL2 : 2 ≤ P - d := by omega
      have hd_pos : 0 < d := Nat.mul_pos hB hk
      have hd_even : 2 ∣ d := by
        obtain ⟨m, rfl⟩ := hkeven
        exact ⟨B * m, by dsimp only [d]; ring⟩
      have hsub : S ⊆ Finset.Ioc 0 (0 + (P - d)) := fun p hp => by
        obtain ⟨hpI, _, hpd⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, by omega⟩
      have hsel := sum_Ioc_wPrime_shift_le hC (a := 0) (L := P - d) (d := d) (b := P)
        hL2 hd_pos hd_even (by omega) (by omega)
      have hlog_rat : (Real.log (P : ℝ)) ^ 2 / (Real.log ((P - d : ℕ) : ℝ)) ^ 2 ≤ 4 := by
        have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
        have hsqrt_lt : Real.sqrt (P : ℝ) < ((P - d : ℕ) : ℝ) := by
          have h1 : (P : ℝ) < ((Nat.sqrt P + 1 : ℕ) : ℝ) ^ 2 := by
            have := Nat.lt_succ_sqrt P
            exact_mod_cast (by nlinarith : P < (Nat.sqrt P + 1) ^ 2)
          have h2 : Real.sqrt (P : ℝ) < ((Nat.sqrt P + 1 : ℕ) : ℝ) := by
            calc Real.sqrt (P : ℝ) < Real.sqrt (((Nat.sqrt P + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_lt_sqrt hP0.le h1
              _ = ((Nat.sqrt P + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
          have h3 : ((Nat.sqrt P + 1 : ℕ) : ℝ) ≤ ((P - d : ℕ) : ℝ) := by exact_mod_cast hPd
          linarith
        have hlog_ge : Real.log (P : ℝ) / 2 ≤ Real.log ((P - d : ℕ) : ℝ) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hP0) hsqrt_lt.le
          rwa [Real.log_sqrt hP0.le] at h1
        have hlog_pos : 0 < Real.log ((P - d : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < P - d))
        rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
        have hsq := pow_le_pow_left₀ (by positivity) hlog_ge 2
        rw [div_pow] at hsq; linarith
      have hPd_le : ((P - d : ℕ) : ℝ) ≤ h := (by exact_mod_cast Nat.sub_le P d : ((P - d : ℕ) : ℝ) ≤ (P : ℝ)).trans hP_le
      calc ∑ p ∈ S, wPrime p * wPrime (p + d)
          ≤ ∑ p ∈ Finset.Ioc 0 (0 + (P - d)), wPrime p * wPrime (p + d) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (wPrime_nonneg _) (wPrime_nonneg _)
        _ ≤ C_pair * ((P - d : ℕ) : ℝ) * CentralSelberg.singular d *
              ((Real.log (P : ℝ)) ^ 2 / (Real.log ((P - d : ℕ) : ℝ)) ^ 2) := by
            simpa [mul_div_assoc] using hsel
        _ ≤ C_pair * h * (Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k) * 4 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPd_le hC0.le) hsing_mul
              (by linarith [CentralSelberg.singular_one_le d]) (by positivity)) hlog_rat (by positivity) (by positivity)
        _ = 4 * C_pair * Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by ring
        _ ≤ (4 * C_pair * Real.exp 2 + 16) * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by
            have : 0 ≤ 16 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by positivity
            linarith
  -- (2) PW + WP bound via Chebyshev psi: ≤ 48 * (B/φ(B)) * h * z^2
  have hpsi_P : ∑ p ∈ Finset.Icc 1 P, wPrime p ≤ 6 * h := by
    have hle_psi : ∑ p ∈ Finset.Icc 1 P, wPrime p ≤ ∑ p ∈ Finset.Ioc 0 P, vonMangoldt p := by
      have heq_set : Finset.Icc 1 P = Finset.Ioc 0 P := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [heq_set]
      refine Finset.sum_le_sum fun p _ => ?_
      unfold wPrime; split_ifs with hpr
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      · exact vonMangoldt_nonneg
    have hpsi : ∑ p ∈ Finset.Ioc 0 P, vonMangoldt p = Chebyshev.psi (P : ℝ) := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]
    have hcheb := Chebyshev.psi_le_const_mul_self (x := (P : ℝ)) (Nat.cast_nonneg P)
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h := Real.log_le_log (by norm_num) h4; rw [Real.log_exp] at h; linarith
    have h1 : Chebyshev.psi (P : ℝ) ≤ 6 * (P : ℝ) := hcheb.trans (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg P))
    linarith [mul_le_mul_of_nonneg_left hP_le (by norm_num : (0 : ℝ) ≤ 6)]
  have hPW_bd : ∑ p ∈ S, (wheelCoeff z B * wPrime p + wheelCoeff z B * wPrime (p + d)) ≤
      48 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 := by
    have hs1 : ∑ p ∈ S, wPrime p ≤ ∑ p ∈ Finset.Icc 1 P, wPrime p :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        obtain ⟨hpI, _, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, (Finset.mem_Ioc.mp hpI).2.trans hb1_le⟩)
        fun _ _ _ => wPrime_nonneg _
    have hs2 : ∑ p ∈ S, wPrime (p + d) ≤ ∑ p ∈ Finset.Icc 1 P, wPrime p := by
      have hsub : S.image (fun p => p + d) ⊆ Finset.Icc 1 P := fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨p, hpS, rfl⟩
        obtain ⟨hpI, _, hpd⟩ := Finset.mem_filter.mp hpS
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hpI).1; omega, hpd.trans hb1_le⟩
      rw [← Finset.sum_image (f := wPrime) (fun _ _ _ _ h => by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wPrime_nonneg _
    have hz1 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
      nlinarith
    calc ∑ p ∈ S, (wheelCoeff z B * wPrime p + wheelCoeff z B * wPrime (p + d))
        = wheelCoeff z B * (∑ p ∈ S, wPrime p) + wheelCoeff z B * (∑ p ∈ S, wPrime (p + d)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ wheelCoeff z B * (6 * h) + wheelCoeff z B * (6 * h) :=
          (add_le_add) (mul_le_mul_of_nonneg_left (hs1.trans hpsi_P) hwc_nn)
            (mul_le_mul_of_nonneg_left (hs2.trans hpsi_P) hwc_nn)
      _ = 12 * h * wheelCoeff z B := by ring
      _ ≤ 12 * h * (((B : ℝ) / (B.totient : ℝ)) * (4 * (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hwc_le (by positivity)
      _ = 48 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) := by ring
      _ ≤ 48 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hz1 (by positivity)
  -- (3) WW bound via ww_shift_sum_err and Sq (VMod z B) (B * k) ≤ 2 * singular k
  have hWW_bd : ∑ p ∈ S, (trapWeight a1 b1 L p * wheelWeight z B p) *
        (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) ≤
      2 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k +
      6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 := by
    have hSq_le : Sq (VMod z B) d ≤ 2 * CentralSelberg.singular k := by
      have hV_eq : VMod z B = VAB z 1 B := by unfold VMod VAB; simp
      rw [hV_eq, Sq_VAB_euler (z := z) (A := 1) (B := B) hz odd_one hBodd (Even.mul_left hkeven B) (Nat.mul_pos hB hk)]
      have htwin_le1 : ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B), twin p ≤ 1 := by
        refine prod_le_one_elem (fun p hp => ?_) (fun p hp => ?_)
        · unfold twin
          have hpr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
          have hp2 := (Finset.mem_filter.mp hp).2.1
          rw [ite_eq_left ⟨hpr, hp2⟩]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith
        · unfold twin; split_ifs
          · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
            linarith
          · exact le_rfl
      have hdiv_le : ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B ∧ p ∣ d),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ CentralSelberg.singular k := by
        rw [singular_eq_prod_sub]
        have hsub : z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B ∧ p ∣ d) ⊆ k.primeFactors.filter (fun p => 2 < p) := by
          intro p hp
          obtain ⟨hp_le, hp2, hndvd, hpd⟩ := Finset.mem_filter.mp hp
          have hpr := Nat.prime_of_mem_primesLE hp_le
          rw [one_mul] at hndvd
          have hpk : p ∣ k := (hpr.dvd_mul.mp hpd).resolve_left hndvd
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk, by omega⟩, hp2⟩
        exact prod_le_prod_subset_one_le hsub fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          rw [one_le_div (by linarith)]; linarith
      have hdiv_nn : 0 ≤ ∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B ∧ p ∣ d),
          (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_nonneg fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
          exact div_nonneg (by linarith) (by linarith)
      calc 2 * (∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B), twin p) *
            (∏ p ∈ z.primesLE.filter (fun p => 2 < p ∧ ¬ p ∣ 1 * B ∧ p ∣ d), (((p : ℝ) - 1) / ((p : ℝ) - 2)))
          ≤ 2 * 1 * CentralSelberg.singular k :=
            mul_le_mul (mul_le_mul_of_nonneg_left htwin_le1 (by norm_num)) hdiv_le hdiv_nn (by norm_num)
        _ = 2 * CentralSelberg.singular k := by ring
    have hLphi_le : (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0) ≤ h := by
      calc (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0)
          ≤ ∑ _p ∈ Finset.Ioc a1 b1, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            split_ifs
            · exact (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _)
                (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)
            · exact zero_le_one
        _ = ((b1 - a1 : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        _ ≤ (P : ℝ) := by exact_mod_cast (Nat.sub_le b1 a1).trans hb1_le
        _ ≤ h := hP_le
    have hww_eq : ∑ p ∈ S, (trapWeight a1 b1 L p * wheelWeight z B p) *
          (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d)) =
        ∑ p ∈ (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p B),
          if p + d ≤ b1 then
            (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))
          else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [S, Finset.mem_filter]; tauto
    rw [hww_eq]
    have herr := ww_shift_sum_err (z := z) (B := B) (a1 := a1) (b1 := b1) (L := L) (d := d) hB hL ⟨k, rfl⟩
    have h1 := (abs_le.mp herr).2
    have hLphi_nn : 0 ≤ ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0 :=
      Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _)
        · exact le_rfl
    have hSq_nn : 0 ≤ Sq (VMod z B) d := by unfold Sq; positivity
    have hmain : (∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0) *
          ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) d ≤
        2 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by
      calc _ ≤ h * ((B : ℝ) / (B.totient : ℝ)) * (2 * CentralSelberg.singular k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hLphi_le (by positivity)) hSq_le hSq_nn (by positivity)
        _ = 2 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by ring
    linarith
  -- Combine (1) + (2) + (3)
  calc |∑ p ∈ S, f p * f (p + d)|
      ≤ ∑ p ∈ S, |f p * f (p + d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (wPrime p * wPrime (p + d) + (wheelCoeff z B * wPrime p + wheelCoeff z B * wPrime (p + d)) +
          (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))) :=
        Finset.sum_le_sum fun p _ => by linarith [hpt p]
    _ = (∑ p ∈ S, wPrime p * wPrime (p + d)) +
        (∑ p ∈ S, (wheelCoeff z B * wPrime p + wheelCoeff z B * wPrime (p + d))) +
        (∑ p ∈ S, (trapWeight a1 b1 L p * wheelWeight z B p) * (trapWeight a1 b1 L (p + d) * wheelWeight z B (p + d))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (4 * C_pair * Real.exp 2 + 16) * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k +
        48 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 +
        (2 * ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k +
         6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3) := by linarith
    _ ≤ (4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
          (CentralSelberg.singular k + (z : ℝ) ^ 2) +
        6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 := by
        have ha : 0 ≤ ((B : ℝ) / (B.totient : ℝ)) * h * CentralSelberg.singular k := by positivity
        have hb : 0 ≤ ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 := by positivity
        have hc : 0 ≤ 4 * C_pair * Real.exp 2 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 := by positivity
        nlinarith

/-- Diagonal sum bound for `f p = trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)`. -/
theorem diag_f_sum_le {z B P a1 b1 L : ℕ} {h : ℝ} (hz : 2 ≤ z) (hB : 0 < B)
    (hh : 9 ≤ h) (hP : P = Nat.floor h) (hB_le_h : (B : ℝ) ≤ h) :
    let f : ℕ → ℝ := fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)
    ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2 ≤
      64 * ((B : ℝ) / (B.totient : ℝ)) * h * (Real.log (3 * h) + (z : ℝ) ^ 2) := by
  intro f
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hBrat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) :=
    (one_le_div hBtot).mpr (by exact_mod_cast Nat.totient_le B)
  have hP_le : (P : ℝ) ≤ h := hP ▸ Nat.floor_le (by linarith)
  have hwc_le : wheelCoeff z B ≤ ((B : ℝ) / (B.totient : ℝ)) * (4 * (z : ℝ)) := by
    unfold wheelCoeff
    have h1 : (VMod z B : ℝ) / ((VMod z B).totient : ℝ) ≤ (z : ℝ) := VMod_div_totient_le (by omega)
    have h2 : (z : ℝ) ≤ 4 * (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) z]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hwc_nn : 0 ≤ wheelCoeff z B := by unfold wheelCoeff; positivity
  have hpt (p : ℕ) : (f p) ^ 2 ≤ 2 * (wPrime p) ^ 2 + 2 * (wheelCoeff z B) ^ 2 := by
    dsimp only [f]
    have h1 : (trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) ^ 2 ≤ (wOdd p - wheelWeight z B p) ^ 2 := by
      rw [mul_pow]
      have ht2 : (trapWeight a1 b1 L p) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (trapWeight_nonneg a1 b1 L p) (trapWeight_le_one a1 b1 L p) 2
        simpa using this
      exact (mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)).trans (by rw [one_mul])
    have h2 : (wOdd p - wheelWeight z B p) ^ 2 ≤ 2 * (wOdd p) ^ 2 + 2 * (wheelWeight z B p) ^ 2 := by
      nlinarith [sq_nonneg (wOdd p + wheelWeight z B p)]
    have h3 : (wOdd p) ^ 2 ≤ (wPrime p) ^ 2 :=
      pow_le_pow_left₀ (wOdd_nonneg p) (wOdd_le_wPrime p) 2
    have h4 : (wheelWeight z B p) ^ 2 ≤ (wheelCoeff z B) ^ 2 := by
      unfold wheelWeight; split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    linarith
  have hsum_wP : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (wPrime p) ^ 2 ≤
      6 * h * Real.log (3 * h) := by
    have hsub : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (wPrime p) ^ 2 ≤
        ∑ p ∈ Finset.Ioc 0 P, vonMangoldt p * Real.log (3 * h) := by
      have h1 : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (wPrime p) ^ 2 ≤
          ∑ p ∈ Finset.Ioc 0 P, (wPrime p) ^ 2 := by
        have hle_all : ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (wPrime p) ^ 2 ≤
            ∑ p ∈ Finset.Icc 0 P, (wPrime p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        have hIcc_eq : Finset.Icc 0 P = insert 0 (Finset.Ioc 0 P) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        conv_rhs at hle_all => rw [hIcc_eq, Finset.sum_insert (by simp)]
        have hw0 : wPrime 0 = 0 := by unfold wPrime; simp
        rwa [hw0, zero_pow two_ne_zero, zero_add] at hle_all
      refine h1.trans (Finset.sum_le_sum fun p hp => ?_)
      unfold wPrime; split_ifs with hpr
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, sq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
        exact Real.log_le_log (by exact_mod_cast hpr.pos) (by
          have : (p : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp).2
          linarith)
      · rw [zero_pow two_ne_zero]; exact mul_nonneg vonMangoldt_nonneg (Real.log_nonneg (by linarith))
    have hpsi : ∑ p ∈ Finset.Ioc 0 P, vonMangoldt p ≤ 6 * h := by
      have hcheb := Chebyshev.psi_le_const_mul_self (x := (P : ℝ)) (Nat.cast_nonneg P)
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 := Real.add_one_le_exp (1 : ℝ)
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have h := Real.log_le_log (by norm_num) h4; rw [Real.log_exp] at h; linarith
      have heq : ∑ p ∈ Finset.Ioc 0 P, vonMangoldt p = Chebyshev.psi (P : ℝ) := by
        unfold Chebyshev.psi; rw [Nat.floor_natCast]
      rw [heq]
      exact (hcheb.trans (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg P))).trans
        (mul_le_mul_of_nonneg_left hP_le (by norm_num))
    rw [← Finset.sum_mul] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_right hpsi (Real.log_nonneg (by linarith)))
  have hcard_cop : (((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).card : ℝ) ≤
      2 * h / ((B : ℝ) / (B.totient : ℝ)) := by
    have hsub : (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B) ⊆
        insert 0 ((Finset.Ioc 0 (0 + P)).filter (fun p => Nat.Coprime p B)) := fun p hp => by
      obtain ⟨hpI, hcB⟩ := Finset.mem_filter.mp hp
      by_cases hp0 : p = 0
      · subst hp0; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.pos_of_ne_zero hp0, by simpa using (Finset.mem_Icc.mp hpI).2⟩, hcB⟩)
    -- Wait: if B = 1, 0 is coprime to 1; if B ≥ 2, 0 is NOT coprime to B!
    -- Even better: count via blocks of length B in Ioc 0 (P + 1) using card_Ioc_coprime_le_blocks!
    have hblocks := card_Ioc_coprime_le_blocks (a := 0) (L := P) hB
    have h0_le : (if Nat.Coprime 0 B then (1 : ℝ) else 0) ≤ (B.totient : ℝ) := by
      split_ifs <;> [exact_mod_cast Nat.totient_pos.mpr hB; exact Nat.cast_nonneg _]
    have hcard_nat : ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).card ≤
        ((Finset.Ioc 0 (0 + P)).filter (fun p => Nat.Coprime p B)).card + (if Nat.Coprime 0 B then 1 else 0) := by
      by_cases h0 : Nat.Coprime 0 B
      · rw [ite_eq_left h0]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [ite_eq_right h0, add_zero]
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨hpI, hcB⟩ := Finset.mem_filter.mp hp
        have hp0 : p ≠ 0 := fun h => h0 (h ▸ hcB)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp0, by simpa using (Finset.mem_Icc.mp hpI).2⟩, hcB⟩
    have hcR : (((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).card : ℝ) ≤
        (((Finset.Ioc 0 (0 + P)).filter (fun p => Nat.Coprime p B)).card : ℝ) + (if Nat.Coprime 0 B then (1 : ℝ) else 0) := by
      split_ifs at hcard_nat ⊢ <;> exact_mod_cast hcard_nat
    -- Actually `card_Ioc_coprime_le_blocks` gives `((P / B + 1) * B.totient)`!
    -- For B = 1: P + 1 ≤ 2 h; for B ≥ 2: 0 is not coprime to B, so card ≤ (P / B + 1) * φ(B) ≤ (h/B + 1) * φ(B) ≤ 2 h / (B/φ(B))!
    by_cases hB1 : B = 1
    · subst hB1
      have hcard1 : ((Finset.Icc 0 P).filter (fun p => Nat.Coprime p 1)).card ≤ P + 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      have h1 : (((Finset.Icc 0 P).filter (fun p => Nat.Coprime p 1)).card : ℝ) ≤ (P : ℝ) + 1 := by exact_mod_cast hcard1
      simp only [Nat.cast_one, Nat.totient_one, div_one]
      linarith
    · have h0not : ¬ Nat.Coprime 0 B := by
        rw [Nat.coprime_zero_left]; exact hB1
      rw [ite_eq_right h0not, add_zero] at hcR
      have hbl : (((Finset.Ioc 0 (0 + P)).filter (fun p => Nat.Coprime p B)).card : ℝ) ≤
          ((P / B + 1 : ℕ) : ℝ) * (B.totient : ℝ) := by exact_mod_cast hblocks
      have hdiv_le : ((P / B : ℕ) : ℝ) ≤ h / (B : ℝ) :=
        (Nat.cast_div_le : ((P / B : ℕ) : ℝ) ≤ (P : ℝ) / (B : ℝ)).trans (div_le_div_of_nonneg_right hP_le hBR.le)
      have h1_le : (1 : ℝ) ≤ h / (B : ℝ) := (one_le_div hBR).mpr hB_le_h
      calc (((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).card : ℝ)
          ≤ ((P / B : ℕ) : ℝ) * (B.totient : ℝ) + (B.totient : ℝ) := by push_cast at hbl; linarith
        _ ≤ (h / (B : ℝ)) * (B.totient : ℝ) + (h / (B : ℝ)) * (B.totient : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hdiv_le hBtot.le
            have h2 := mul_le_mul_of_nonneg_right h1_le hBtot.le
            linarith
        _ = 2 * h / ((B : ℝ) / (B.totient : ℝ)) := by field_simp [hBR.ne', hBtot.ne']; ring
  have hwc_sq : (wheelCoeff z B) ^ 2 ≤ 16 * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (z : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ hwc_nn hwc_le 2
    rw [mul_pow, mul_pow] at hsq; norm_num at hsq; linarith
  calc ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2
      ≤ ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (2 * (wPrime p) ^ 2 + 2 * (wheelCoeff z B) ^ 2) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = 2 * (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (wPrime p) ^ 2) +
        2 * (((Finset.Icc 0 P).filter (fun p => Nat.Coprime p B)).card : ℝ) * (wheelCoeff z B) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (6 * h * Real.log (3 * h)) +
        2 * (2 * h / ((B : ℝ) / (B.totient : ℝ))) * (16 * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (z : ℝ) ^ 2) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hsum_wP (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_left hcard_cop (by norm_num)) hwc_sq (sq_nonneg _) (by positivity))
    _ = 12 * h * Real.log (3 * h) + 64 * ((B : ℝ) / (B.totient : ℝ)) * h * (z : ℝ) ^ 2 := by
        have hrat_ne : ((B : ℝ) / (B.totient : ℝ)) ≠ 0 := (div_pos hBR hBtot).ne'
        field_simp [hrat_ne]; ring
    _ ≤ 64 * ((B : ℝ) / (B.totient : ℝ)) * h * (Real.log (3 * h) + (z : ℝ) ^ 2) := by
        have h1 : 12 * h * Real.log (3 * h) ≤ 64 * ((B : ℝ) / (B.totient : ℝ)) * h * Real.log (3 * h) := by
          have hnn : 0 ≤ h * Real.log (3 * h) := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
          nlinarith
        linarith

end
end KcDeviationSpcV2



