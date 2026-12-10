import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Lemma84

/-!
Combinatorial, arithmetic-progression, and Step 5 helpers for Proposition 8.3
(Karalis-Cleveland, Section 8.3 & Section 10.3):
- Elementary Brun inclusion-exclusion bound via Pascal's rule;
- Symmetric elementary power bound `r! * sum_{|T|=r} prod f <= (sum f)^r`;
- Truncated Euler product approximation for `Va N a z`;
- Progression counting and weighted von Mangoldt discrepancy on intervals via `GrhProgressionError`;
- Step 5 uniform evaluation of `B(v) = Econst N z + O(L^(-A))` via `lem84_asymptotic`.
-/

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-! ### Elementary Brun inclusion-exclusion and symmetric power bounds -/

/-- Exact alternating binomial identity: for `1 <= m` and `R < m`,
    `sum_{j=0}^R (-1)^j * choose m j = (-1)^R * choose (m - 1) R`. -/
lemma alt_choose_sum (m : ℕ) (hm : 1 ≤ m) :
    ∀ R : ℕ, R < m →
      ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) =
        (-1 : ℝ) ^ R * (Nat.choose (m - 1) R : ℝ) := by
  intro R
  induction R with
  | zero =>
    intro _; simp
  | succ r ih =>
    intro hr
    rw [Finset.sum_range_succ, ih (by omega)]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpas : Nat.choose m (r + 1) = Nat.choose (m - 1) r + Nat.choose (m - 1) (r + 1) := by
      conv_lhs => rw [hm_eq]
      exact Nat.choose_succ_succ (m - 1) r
    rw [hpas, Nat.cast_add]
    ring

/-- Elementary Brun inclusion-exclusion bound for any finite set `S` and cutoff `R`:
    `|1_{S = empty} - sum_{T subset S, |T| <= R} (-1)^|T|| <= choose |S| (R + 1)`. -/
theorem brun_ie_bound (S : Finset ℕ) (R : ℕ) :
    |(if S = ∅ then (1 : ℝ) else 0) -
        ∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card| ≤
      ((S.powersetCard (R + 1)).card : ℝ) := by
  have hgroup : ∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card =
      ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
    have hbij : S.powerset.filter (fun T => T.card ≤ R) =
        (Finset.range (R + 1)).biUnion (fun j => S.powersetCard j) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, hle⟩; exact ⟨T.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (R + 1)) : Set ℕ) (fun j => S.powersetCard j) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro T hi hj
      exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
    rw [hbij, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card
        = ∑ _T ∈ S.powersetCard j, (-1 : ℝ) ^ j :=
          Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
      _ = ((S.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by simp [Finset.sum_const]
      _ = (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by rw [Finset.card_powersetCard]; ring
  rw [hgroup, Finset.card_powersetCard]
  by_cases hS : S = ∅
  · subst hS
    rw [if_pos rfl, Finset.card_empty]
    have hsum : ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have : Nat.choose 0 j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    rw [hsum, sub_self, abs_zero]
    positivity
  · rw [if_neg hS, zero_sub, abs_neg]
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    by_cases hlt : R < S.card
    · rw [alt_choose_sum S.card hcard R hlt, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hpas : Nat.choose S.card (R + 1) =
          Nat.choose (S.card - 1) R + Nat.choose (S.card - 1) (R + 1) := by
        have hm : S.card = (S.card - 1) + 1 := by omega
        conv_lhs => rw [hm]
        exact Nat.choose_succ_succ (S.card - 1) R
      exact_mod_cast (by omega : Nat.choose (S.card - 1) R ≤ Nat.choose S.card (R + 1))
    · have hge : S.card ≤ R := by omega
      have hsum : ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) = 0 := by
        have hcut : ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) =
            ∑ j ∈ Finset.range (S.card + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
          have hgt : S.card < j := by
            rw [Finset.mem_range] at hj; omega
          simp [Nat.choose_eq_zero_of_lt hgt]
        rw [hcut]
        have hbin := add_pow (-1 : ℝ) (1 : ℝ) S.card
        rw [show (-1 : ℝ) + 1 = 0 by ring, zero_pow (by omega : S.card ≠ 0)] at hbin
        simpa only [one_pow, mul_one] using hbin.symm

      rw [hsum, abs_zero]; positivity

/-- Elementary symmetric function bound: `r! * sum_{|T|=r} prod_{p in T} f p <= (sum_{p in P} f p)^r`. -/
theorem powersetCard_prod_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∀ r : ℕ, (r.factorial : ℝ) * ∑ T ∈ P.powersetCard r, ∏ p ∈ T, f p ≤ (∑ p ∈ P, f p) ^ r := by
  intro r
  induction r with
  | zero =>
    simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p ≤
        (∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard k, ∏ q ∈ T', f q := by
      have hcount : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p =
          ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        have h1 : ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q = ∑ _p ∈ T, ∏ q ∈ T, f q :=
          Finset.sum_congr rfl fun p hp => Finset.mul_prod_erase T f hp
        rw [h1, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [hcount]
      -- Swap sum over (T, p in T) to sum over (p in P, T' in (P.erase p).powersetCard k)
      have hswap : ∑ T ∈ P.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q =
          ∑ p ∈ P, f p * ∑ T' ∈ (P.erase p).powersetCard k, ∏ q ∈ T', f q := by
        rw [Finset.sum_sigma']
        have hrhs : ∑ p ∈ P, f p * ∑ T' ∈ (P.erase p).powersetCard k, ∏ q ∈ T', f q =
            ∑ x ∈ P.sigma (fun p => (P.erase p).powersetCard k), f x.1 * ∏ q ∈ x.2, f q := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
        rw [hrhs]
        refine Finset.sum_bij (fun x _ => (⟨x.2, x.1.erase x.2⟩ : Σ _ : ℕ, Finset ℕ)) ?_ ?_ ?_ ?_
        · intro ⟨T, p⟩ hx
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
          rw [Finset.mem_sigma, Finset.mem_powersetCard]
          dsimp only at hx ⊢
          refine ⟨hx.1.1 hx.2, ?_, ?_⟩
          · intro q hq
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1, hx.1.1 (Finset.mem_of_mem_erase hq)⟩
          · rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega
        · intro ⟨T1, p1⟩ hx1 ⟨T2, p2⟩ hx2 heq
          rw [Finset.mem_sigma] at hx1 hx2
          dsimp only at hx1 hx2 heq
          have hp : p1 = p2 := congrArg Sigma.fst heq
          have her : T1.erase p1 = T2.erase p2 := by simpa using congrArg Sigma.snd heq
          have hT : T1 = T2 := by
            rw [← Finset.insert_erase hx1.2, ← Finset.insert_erase hx2.2, her, hp]
          exact Sigma.ext hT (heq_of_eq hp)
        · intro ⟨p, T'⟩ hy
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hy
          dsimp only at hy
          have hp_not : p ∉ T' := fun h => (Finset.mem_erase.mp (hy.2.1 h)).1 rfl
          refine ⟨⟨insert p T', p⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset hy.1 (hy.2.1.trans (Finset.erase_subset p P)),
              by rw [Finset.card_insert_of_notMem hp_not, hy.2.2]⟩, Finset.mem_insert_self p T'⟩
          · exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hp_not))
        · intro ⟨T, p⟩ _; rfl
      rw [hswap, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf p hp)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun T _ _ =>
        Finset.prod_nonneg fun q hq => hf q ((Finset.mem_powersetCard.mp (by assumption)).1 hq))
      intro T' hT'
      rw [Finset.mem_powersetCard] at hT' ⊢
      exact ⟨hT'.1.trans (Finset.erase_subset p P), hT'.2⟩
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ p ∈ P, f p) * ∑ T' ∈ P.powersetCard k, ∏ q ∈ T', f q) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) * ((k.factorial : ℝ) * ∑ T' ∈ P.powersetCard k, ∏ q ∈ T', f q) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

/-- Lower bound `r! >= (r / e)^r` (from `e^r = sum x^k / k! >= r^r / r!`). -/
lemma factorial_ge_div_exp_pow (r : ℕ) :
    ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
  have h1 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
  have hexp : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos r)] at h1
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) r)]
  linarith

/-- Tail bound for truncated Euler product `Va`:
    `|prod_{p in P} (1 - g p) - sum_{T subset P, |T| <= R} (-1)^|T| prod_{p in T} g p|
      <= 2 * (e * S / (R + 1))^(R + 1)` whenever `e * S / (R + 1) <= 1 / 2`. -/
theorem euler_prod_trunc_error (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (R : ℕ)
    (hS : Real.exp 1 * (∑ p ∈ P, g p) / ((R + 1 : ℕ) : ℝ) ≤ 1 / 2) :
    |∏ p ∈ P, (1 - g p) -
        ∑ T ∈ P.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| ≤
      2 * (Real.exp 1 * (∑ p ∈ P, g p) / ((R + 1 : ℕ) : ℝ)) ^ (R + 1) := by
  have hexp : ∏ p ∈ P, (1 - g p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
    have hrew : ∏ p ∈ P, (1 - g p) = ∏ p ∈ P, (1 + (-g p)) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [hrew, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
  rw [hexp]
  have hsub : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p -
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p =
      ∑ T ∈ P.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
    have hsp := Finset.sum_filter_add_sum_filter_not P.powerset (fun T : Finset ℕ => T.card ≤ R)
      (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p)
    have hnot : P.powerset.filter (fun T => ¬ T.card ≤ R) =
        P.powerset.filter (fun T => R < T.card) := by
      ext T; simp [not_le]
    rw [hnot] at hsp
    linarith
  rw [hsub]
  -- Group by card r in (R, P.card]
  have hgroup : P.powerset.filter (fun T => R < T.card) =
      (Finset.Ioc R P.card).biUnion (fun r => P.powersetCard r) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
      Finset.mem_powersetCard]
    constructor
    · intro ⟨hsub, hgt⟩; exact ⟨T.card, ⟨hgt, Finset.card_le_card hsub⟩, hsub, rfl⟩
    · rintro ⟨r, ⟨hgt, _⟩, hsub, rfl⟩; exact ⟨hsub, hgt⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc R P.card) : Set ℕ) (fun r => P.powersetCard r) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]; intro T hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  set S := ∑ p ∈ P, g p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hg
  set q := Real.exp 1 * S / ((R + 1 : ℕ) : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hterm : ∀ r ∈ Finset.Ioc R P.card,
      ∑ T ∈ P.powersetCard r, |(-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| ≤ q ^ r := by
    intro r hr
    have hr_ge : R + 1 ≤ r := (Finset.mem_Ioc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h1 : ∑ T ∈ P.powersetCard r, |(-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| =
        ∑ T ∈ P.powersetCard r, ∏ p ∈ T, g p := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hT).1 hp))]
    rw [h1]
    have hpow := powersetCard_prod_le P g hg r
    have hfac := factorial_ge_div_exp_pow r
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hdiv : ∑ T ∈ P.powersetCard r, ∏ p ∈ T, g p ≤ S ^ r / (r.factorial : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr hpow
    have hbase : Real.exp 1 * S / (r : ℝ) ≤ q :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hr_ge)
    have h2 : S ^ r / (r.factorial : ℝ) ≤ (Real.exp 1 * S / (r : ℝ)) ^ r := by
      have hpos_div : 0 < ((r : ℝ) / Real.exp 1) ^ r := by positivity
      calc S ^ r / (r.factorial : ℝ)
          ≤ S ^ r / ((r : ℝ) / Real.exp 1) ^ r :=
            div_le_div_of_nonneg_left (pow_nonneg hS_nn r) hpos_div hfac
        _ = (Real.exp 1 * S / (r : ℝ)) ^ r := by
            rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow]; ring
    exact hdiv.trans (h2.trans (pow_le_pow_left₀ (by positivity) hbase r))
  calc |∑ T ∈ P.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p|
      ≤ ∑ T ∈ P.powerset.filter (fun T => R < T.card), |(-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.Ioc R P.card, ∑ T ∈ P.powersetCard r, |(-1 : ℝ) ^ T.card * ∏ p ∈ T, g p| := by
        rw [hgroup, Finset.sum_biUnion hdisj]
    _ ≤ ∑ r ∈ Finset.Ioc R P.card, q ^ r := Finset.sum_le_sum hterm
    _ ≤ 2 * q ^ (R + 1) := by
        by_cases hRP : R + 1 ≤ P.card
        · have hsh : Finset.Ioc R P.card = (Finset.range (P.card - R)).image (fun j => j + (R + 1)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨x - (R + 1), by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hsh, Finset.sum_image (fun _ _ _ _ h => by omega)]
          have hrew : ∑ j ∈ Finset.range (P.card - R), q ^ (j + (R + 1)) =
              q ^ (R + 1) * ∑ j ∈ Finset.range (P.card - R), q ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
          rw [hrew, geom_sum_eq (by linarith : q ≠ 1)]
          have hgs : (q ^ (P.card - R) - 1) / (q - 1) ≤ 2 := by
            rw [show (q ^ (P.card - R) - 1) / (q - 1) = (1 - q ^ (P.card - R)) / (1 - q) by
              field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring]
            rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
            have : 0 ≤ q ^ (P.card - R) := pow_nonneg hq_nn _
            linarith
          have := mul_le_mul_of_nonneg_left hgs (pow_nonneg hq_nn (R + 1))
          linarith
        · have hemp : Finset.Ioc R P.card = ∅ := by
            ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
          rw [hemp, Finset.sum_empty]; positivity

/-! ### Progression counting and weighted GRH discrepancy on intervals -/

/-- Number of integers in `[u, v]` congruent to `c (mod m)` is at most `v / m + 1`. -/
lemma card_prog_Icc_le (u v m c : ℕ) (hm : 0 < m) :
    (((Finset.Icc u v).filter (fun q => q % m = c % m)).card : ℝ) ≤ (v : ℝ) / (m : ℝ) + 1 := by
  have hsub : (Finset.Icc u v).filter (fun q => q % m = c % m) ⊆
      (Finset.range (v / m + 1)).image (fun k => k * m + c % m) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_image]
    refine ⟨q / m, Finset.mem_range.mpr ?_, ?_⟩
    · have : q / m ≤ v / m := Nat.div_le_div_right hq.1.2
      omega
    · rw [← hq.2, mul_comm, Nat.div_add_mod]
  have hcard : ((Finset.Icc u v).filter (fun q => q % m = c % m)).card ≤ v / m + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdiv : ((v / m : ℕ) : ℝ) ≤ (v : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; exact_mod_cast Nat.div_mul_le_self v m
  have hcard_r : (((Finset.Icc u v).filter (fun q => q % m = c % m)).card : ℝ) ≤
      ((v / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Difference between von Mangoldt sum and prime log sum on `[u, v]` with bounded weight `0 <= w <= B`. -/
lemma vonMangoldt_sub_primes_Icc_le (u v : ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ B) (hv : 2 ≤ v) :
    |∑ q ∈ Finset.Icc u v, Λ q * w q -
      ∑ q ∈ (Finset.Icc u v).filter Nat.Prime, Real.log (q : ℝ) * w q| ≤
      2 * B * Real.sqrt (v : ℝ) * (Real.log (v : ℝ)) ^ 2 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hlogv_nn : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ v))
  have hB_nn : 0 ≤ B := le_trans (hw 0).1 (hw 0).2
  have hdiff : ∑ q ∈ Finset.Icc u v, Λ q * w q -
      ∑ q ∈ (Finset.Icc u v).filter Nat.Prime, Real.log (q : ℝ) * w q =
      ∑ q ∈ (Finset.Icc u v).filter (fun q => ¬ q.Prime), Λ q * w q := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc u v) Nat.Prime (fun q => Λ q * w q)).symm
    have hpr : ∑ q ∈ (Finset.Icc u v).filter Nat.Prime, Λ q * w q =
        ∑ q ∈ (Finset.Icc u v).filter Nat.Prime, Real.log (q : ℝ) * w q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
    linarith
  rw [hdiff]
  -- Non-prime q with Lambda(q) != 0 is a prime power p^k with k >= 2, hence p <= sqrt(v) and k <= log_2(v)
  let Pset := ((Finset.Icc 2 ⌊Real.sqrt (v : ℝ)⌋₊).filter Nat.Prime) ×ˢ
    Finset.Icc 2 (Nat.log 2 v + 1)
  have hsub : ((Finset.Icc u v).filter (fun q => ¬ q.Prime)).filter (fun q => Λ q ≠ 0) ⊆
      Pset.image (fun x => x.1 ^ x.2) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hq
    have hpp : IsPrimePow q := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hq.2
    obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := (isPrimePow_nat_iff q).mp hpp
    have hp : p.Prime := hp_nat
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hpk; subst hpk; exact hq.1.2 hp
    have hp2_le : p * p ≤ v := by
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      rw [sq, hpk] at this
      exact this.trans hq.1.1.2
    have hp_sq : p ≤ ⌊Real.sqrt (v : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [Real.le_sqrt (Nat.cast_nonneg p) hv_pos.le]
      have : (p : ℝ) * (p : ℝ) ≤ (v : ℝ) := by exact_mod_cast hp2_le
      nlinarith
    have hk_le : k ≤ Nat.log 2 v + 1 := by
      have h2k : 2 ^ k ≤ v := by
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = q := hpk
          _ ≤ v := hq.1.1.2
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_sq⟩, hp⟩,
       Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hpk⟩
  have hsum_eq : ∑ q ∈ (Finset.Icc u v).filter (fun q => ¬ q.Prime), Λ q * w q =
      ∑ q ∈ ((Finset.Icc u v).filter (fun q => ¬ q.Prime)).filter (fun q => Λ q ≠ 0), Λ q * w q := by
    symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h0 : Λ q = 0 <;> simp [h0]

  rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun q _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw q).1)]
  have hcard_P : (Pset.card : ℝ) ≤ Real.sqrt (v : ℝ) * (2 * Real.log (v : ℝ)) := by
    rw [Finset.card_product]
    have hc1 : (((Finset.Icc 2 ⌊Real.sqrt (v : ℝ)⌋₊).filter Nat.Prime).card : ℝ) ≤ Real.sqrt (v : ℝ) := by
      have hle : ((Finset.Icc 2 ⌊Real.sqrt (v : ℝ)⌋₊).filter Nat.Prime).card ≤ ⌊Real.sqrt (v : ℝ)⌋₊ :=
        (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact le_trans (by exact_mod_cast hle) (Nat.floor_le (Real.sqrt_nonneg _))
    have hc2 : ((Finset.Icc 2 (Nat.log 2 v + 1)).card : ℝ) ≤ 2 * Real.log (v : ℝ) := by
      have hcard : (Finset.Icc 2 (Nat.log 2 v + 1)).card = Nat.log 2 v := by
        simp [Nat.card_Icc]
      rw [hcard]
      have h2pow : (2 : ℝ) ^ (Nat.log 2 v) ≤ (v : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog : ((Nat.log 2 v : ℕ) : ℝ) * Real.log 2 ≤ Real.log (v : ℝ) := by
        calc ((Nat.log 2 v : ℕ) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (Nat.log 2 v)) := (Real.log_pow 2 _).symm
          _ ≤ Real.log (v : ℝ) := Real.log_le_log (by positivity) h2pow
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at this; exact this
      linarith only [hlog, mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 v))]
    push_cast
    exact mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ q ∈ ((Finset.Icc u v).filter (fun q => ¬ q.Prime)).filter (fun q => Λ q ≠ 0), Λ q * w q
      ≤ ∑ _q ∈ ((Finset.Icc u v).filter (fun q => ¬ q.Prime)).filter (fun q => Λ q ≠ 0),
          Real.log (v : ℝ) * B := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqv : q ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
        have hq0 : q ≠ 0 := fun h => by
          have := (Finset.mem_filter.mp hq).2; subst h; simp at this
        have hLam : Λ q ≤ Real.log (v : ℝ) :=
          (ArithmeticFunction.vonMangoldt_le_log).trans
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq0) (by exact_mod_cast hqv))
        exact mul_le_mul hLam (hw q).2 (hw q).1 hlogv_nn
    _ = ((((Finset.Icc u v).filter (fun q => ¬ q.Prime)).filter (fun q => Λ q ≠ 0)).card : ℝ) *
          (Real.log (v : ℝ) * B) := by simp [Finset.sum_const]
    _ ≤ (Pset.card : ℝ) * (Real.log (v : ℝ) * B) := by
        gcongr
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ (Real.sqrt (v : ℝ) * (2 * Real.log (v : ℝ))) * (Real.log (v : ℝ) * B) :=
        mul_le_mul_of_nonneg_right hcard_P (mul_nonneg hlogv_nn hB_nn)
    _ = 2 * B * Real.sqrt (v : ℝ) * (Real.log (v : ℝ)) ^ 2 := by ring

/-- Weighted von Mangoldt discrepancy in a coprime progression on `[u, v]` under GRH,
    for any non-increasing weight `0 <= w <= B`. -/
theorem grh_prog_Icc_weighted (hGRH : KcThm16.GRHHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m c u v : ℕ) (w : ℕ → ℝ) (B : ℝ),
      0 < m → Nat.Coprime c m → 1 ≤ u → u ≤ v → 2 ≤ v →
      (∀ q ∈ Finset.Icc u v, 0 ≤ w q ∧ w q ≤ B) →
      (∀ q ∈ Finset.Icc u (v - 1), w (q + 1) ≤ w q) →
      |∑ q ∈ (Finset.Icc u v).filter (fun q => q % m = c % m), Λ q * w q -
        (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.Icc u v, Λ q * w q| ≤
        C * B * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by
  obtain ⟨C₀, hC₀, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨8 * C₀ + 16, by linarith, ?_⟩
  intro m c u v w B hm hcop hu huv hv hw hanti
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hB_nn : 0 ≤ B := le_trans (hw u (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩)).1
    (hw u (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩)).2
  let d : ℕ → ℝ := fun q =>
    (if q % m = c % m then Λ q else 0) - (1 / (Nat.totient m : ℝ)) * Λ q
  -- Prefix discrepancy |sum_{q in [u, t]} d q| <= (4 * C₀ + 8) * sqrt(v) * (log(2*m*v))^2 for all t in [u, v]
  have hprefix : ∀ t : ℕ, u ≤ t → t ≤ v →
      |∑ q ∈ Finset.Icc u t, d q| ≤
        (4 * C₀ + 8) * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by
    intro t hut htv
    have hlog_ge1 : 1 ≤ Real.log (2 * (m : ℝ) * (v : ℝ)) := by
      have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) * (v : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
        nlinarith
      have hlog4 : 1 ≤ Real.log 4 := by
        have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        linarith
      exact hlog4.trans (Real.log_le_log (by norm_num) h4)
    have hX_bd : ∀ X : ℕ, X ≤ v →
        |∑ q ∈ (Finset.range (X + 1)).filter (fun q => q % m = c % m), Λ q -
          (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.range (X + 1), Λ q| ≤
          (2 * C₀ + 4) * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by
      intro X hXv
      by_cases hX2 : 2 ≤ X
      · have h1 := hprog m c X hm hcop hX2
        have h2 := hprog 1 0 X one_pos (Nat.coprime_one_right 0) hX2
        have hfilt1 : (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (X + 1) := by
          ext k; simp [Nat.mod_one]
        rw [hfilt1, Nat.totient_one, Nat.cast_one, div_one] at h2
        have htri : |∑ q ∈ (Finset.range (X + 1)).filter (fun q => q % m = c % m), Λ q -
              (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.range (X + 1), Λ q| ≤
            |∑ q ∈ (Finset.range (X + 1)).filter (fun q => q % m = c % m), Λ q - (X : ℝ) / (Nat.totient m : ℝ)| +
            (1 / (Nat.totient m : ℝ)) * |∑ q ∈ Finset.range (X + 1), Λ q - (X : ℝ)| := by
          have hrew : ∑ q ∈ (Finset.range (X + 1)).filter (fun q => q % m = c % m), Λ q -
                (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.range (X + 1), Λ q =
              (∑ q ∈ (Finset.range (X + 1)).filter (fun q => q % m = c % m), Λ q - (X : ℝ) / (Nat.totient m : ℝ)) -
              (1 / (Nat.totient m : ℝ)) * (∑ q ∈ Finset.range (X + 1), Λ q - (X : ℝ)) := by ring
          rw [hrew]
          exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos (one_div_pos.mpr hphi_pos)])
        have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (v : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hXv)
        have hlog1 : Real.log (2 * (m : ℝ) * (X : ℝ)) ≤ Real.log (2 * (m : ℝ) * (v : ℝ)) :=
          Real.log_le_log (by positivity) (by gcongr)
        have hlog2 : Real.log (2 * ((1 : ℕ) : ℝ) * (X : ℝ)) ≤ Real.log (2 * (m : ℝ) * (v : ℝ)) :=
          Real.log_le_log (by positivity) (by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hXle : (X : ℝ) ≤ (v : ℝ) := by exact_mod_cast hXv
            simp only [Nat.cast_one, mul_one]; nlinarith only [hXle, mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (v : ℝ) by positivity)])
        have hlog1_nn : 0 ≤ Real.log (2 * (m : ℝ) * (X : ℝ)) := Real.log_nonneg (by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
          nlinarith only [hm1, hX2r, mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (X : ℝ) by positivity)])
        have hlog2_nn : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ) * (X : ℝ)) := Real.log_nonneg (by
          have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
          simp only [Nat.cast_one, mul_one]; linarith only [hX2r])
        have he1 : C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (m : ℝ) * (X : ℝ))) ^ 2 ≤
            C₀ * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by gcongr
        have he2 : (1 / (Nat.totient m : ℝ)) *
              (C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * ((1 : ℕ) : ℝ) * (X : ℝ))) ^ 2) ≤
            C₀ * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by
          have hinv : 1 / (Nat.totient m : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 hphi_pos.le
          calc _ ≤ 1 * (C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * ((1 : ℕ) : ℝ) * (X : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * ((1 : ℕ) : ℝ) * (X : ℝ))) ^ 2 := one_mul _
            _ ≤ C₀ * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by gcongr
        have hnn : 0 ≤ Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by positivity
        have h2' := mul_le_mul_of_nonneg_left h2 (one_div_pos.mpr hphi_pos).le
        simp only [Nat.cast_one] at he2
        linarith only [htri, h1, h2', he1, he2, hnn]
      · -- X <= 1: both sums are 0 since Lambda(0) = Lambda(1) = 0
        have hXle1 : X ≤ 1 := by omega
        have hzero : ∀ s : Finset ℕ, s ⊆ Finset.range (X + 1) → ∑ q ∈ s, Λ q = 0 := by
          intro s hs
          refine Finset.sum_eq_zero fun q hq => ?_
          have hq1 : q ≤ 1 := by have := Finset.mem_range.mp (hs hq); omega
          interval_cases q <;> simp
        rw [hzero _ (Finset.filter_subset _ _), hzero _ Subset.rfl, mul_zero, sub_self, abs_zero]
        positivity
    have hsplit : ∑ q ∈ Finset.Icc u t, d q =
        (∑ q ∈ (Finset.range (t + 1)).filter (fun q => q % m = c % m), Λ q -
          (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.range (t + 1), Λ q) -
        (∑ q ∈ (Finset.range u).filter (fun q => q % m = c % m), Λ q -
          (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.range u, Λ q) := by
      have hIcc_eq : Finset.Icc u t = Finset.range (t + 1) \ Finset.range u := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
      have hsub_rg : Finset.range u ⊆ Finset.range (t + 1) := Finset.range_mono (by omega)
      have h1 : ∑ q ∈ Finset.Icc u t, (if q % m = c % m then Λ q else 0) =
          ∑ q ∈ (Finset.range (t + 1)).filter (fun q => q % m = c % m), Λ q -
          ∑ q ∈ (Finset.range u).filter (fun q => q % m = c % m), Λ q := by
        rw [hIcc_eq, Finset.sum_sdiff_eq_sub hsub_rg, ← Finset.sum_filter, ← Finset.sum_filter]
      have h2 : ∑ q ∈ Finset.Icc u t, Λ q =
          ∑ q ∈ Finset.range (t + 1), Λ q - ∑ q ∈ Finset.range u, Λ q := by
        rw [hIcc_eq, Finset.sum_sdiff_eq_sub hsub_rg]
      simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
      ring
    rw [hsplit]
    have ht_bd := hX_bd t htv
    have hu_bd := hX_bd (u - 1) (by omega)
    have hu_eq : u - 1 + 1 = u := by omega
    rw [hu_eq] at hu_bd
    exact (abs_sub _ _).trans (by linarith)
  -- Discrete Abel summation on [u, v] for sum d(q) * w(q)
  have hsum_eq : ∑ q ∈ (Finset.Icc u v).filter (fun q => q % m = c % m), Λ q * w q -
      (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.Icc u v, Λ q * w q =
      ∑ q ∈ Finset.Icc u v, d q * w q := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [d]; split_ifs <;> ring
  rw [hsum_eq]
  have hpure : ∀ n : ℕ, u ≤ n →
      ∑ q ∈ Finset.Icc u n, d q * w q =
        (∑ q ∈ Finset.Icc u n, d q) * w n +
        ∑ t ∈ Finset.Icc u (n - 1), (∑ q ∈ Finset.Icc u t, d q) * (w t - w (t + 1)) := by
    intro n hun
    induction n, hun using Nat.le_induction with
    | base =>
      have hemp : Finset.Icc u (u - 1) = ∅ := by
        ext t; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, hemp, Finset.sum_empty, add_zero]
    | succ r hr ihr =>
      have hsp' : Finset.Icc u (r + 1) = insert (r + 1) (Finset.Icc u r) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmid' : Finset.Icc u (r + 1 - 1) = insert r (Finset.Icc u (r - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp', Finset.sum_insert (by simp), Finset.sum_insert (by simp), ihr,
        hmid', Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
  have habel := hpure v huv

  rw [habel]
  set E := (4 * C₀ + 8) * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2
  have h1 : |(∑ q ∈ Finset.Icc u v, d q) * w v| ≤ E * w v := by
    rw [abs_mul, abs_of_nonneg (hw v (Finset.mem_Icc.mpr ⟨huv, le_rfl⟩)).1]
    exact mul_le_mul_of_nonneg_right (hprefix v huv le_rfl) (hw v (Finset.mem_Icc.mpr ⟨huv, le_rfl⟩)).1
  have h2 : |∑ t ∈ Finset.Icc u (v - 1), (∑ q ∈ Finset.Icc u t, d q) * (w t - w (t + 1))| ≤
      E * (w u - w v) := by
    have htele : ∑ t ∈ Finset.Icc u (v - 1), (w t - w (t + 1)) = w u - w v := by
      have hIcc : Finset.Icc u (v - 1) = (Finset.range (v - u)).image (fun j => j + u) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨t - u, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have hts := Finset.sum_range_sub' (fun j : ℕ => w (j + u)) (v - u)
      have hvu : v - u + u = v := by omega
      rw [hvu, zero_add] at hts
      rw [← hts]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show j + u + 1 = j + 1 + u by omega]
    calc |∑ t ∈ Finset.Icc u (v - 1), (∑ q ∈ Finset.Icc u t, d q) * (w t - w (t + 1))|
        ≤ ∑ t ∈ Finset.Icc u (v - 1), |(∑ q ∈ Finset.Icc u t, d q) * (w t - w (t + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc u (v - 1), E * (w t - w (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hanti t ht))]
          exact mul_le_mul_of_nonneg_right
            (hprefix t (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega))
            (sub_nonneg.mpr (hanti t ht))
      _ = E * ∑ t ∈ Finset.Icc u (v - 1), (w t - w (t + 1)) := (Finset.mul_sum _ _ _).symm
      _ = E * (w u - w v) := by rw [htele]
  have hwu : w u ≤ B := (hw u (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩)).2
  have hE_nn : 0 ≤ E := by positivity
  calc |(∑ q ∈ Finset.Icc u v, d q) * w v +
        ∑ t ∈ Finset.Icc u (v - 1), (∑ q ∈ Finset.Icc u t, d q) * (w t - w (t + 1))|
      ≤ E * w v + E * (w u - w v) := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = E * w u := by ring
    _ ≤ E * B := mul_le_mul_of_nonneg_left hwu hE_nn
    _ ≤ (8 * C₀ + 16) * B * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by
        dsimp only [E]
        have hnn : 0 ≤ B * Real.sqrt (v : ℝ) * (Real.log (2 * (m : ℝ) * (v : ℝ))) ^ 2 := by positivity
        nlinarith

/-! ### Step 5 of Proposition 8.3: Uniform evaluation of `B(v)` via Lemma 8.4 -/

/-- The inner coefficient `B(v)` from Section 8.3 Step 4:
    `B(v) = sum_{d <= U0} fH N Z d * (log v - log d - sum_{l <= V0, (l, d*N)=1, l rough} Lambda(l)/phi(l))`. -/
def Bval (N Z U₀ V₀ v : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
    (Real.log (v : ℝ) - Real.log (d : ℝ) -
      ∑ ℓ ∈ (Finset.Icc 1 V₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
        Λ ℓ / (Nat.totient ℓ : ℝ))

set_option maxHeartbeats 1000000 in
/-- Step 5 of Proposition 8.3: `|Bval N Z U0 V0 v - Econst N z| <= L^(-A)` uniformly for `1 <= v <= N`,
    where `U0 = V0 = floor(N^(1/10))` and `z = exp(L^zeta)`. -/
theorem Bval_approx_Econst (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ζ A : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      let Z := ⌊z⌋₊
      let U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
      ∀ v : ℕ, 1 ≤ v → v ≤ N →
        |Bval N Z U₀ U₀ v - Econst N z| ≤ L ^ (-A) := by
  obtain ⟨N₁, hlem84⟩ := lem84_asymptotic hQ7f hζ0 hζ1 (show 0 < A + 4 by linarith)
  obtain ⟨Bm, hMert⟩ := KcThm16RM.cm_mertens
  set Cm : ℝ := 3 * Real.exp ((3 / 2 : ℝ) * Bm)
  have hCm_pos : 0 < Cm := by positivity
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      N₁ ≤ N ∧ 16 ≤ N ∧ 8 ≤ Real.exp (Real.log (N : ℝ) ^ ζ) ∧
      8 ≤ (N : ℝ) ^ ((1 : ℝ) / 20) ∧
      10 ≤ Real.log (N : ℝ) ∧
      40 * Cm * Real.log (N : ℝ) ^ 3 * (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤
        (1 / 4) * Real.log (N : ℝ) ^ (-A) := by
    have h1 := eventually_ge_atTop N₁
    have h2 := eventually_ge_atTop (16 : ℕ)
    have h3 := ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ0)).comp hL_tend).eventually
      (eventually_ge_atTop (8 : ℝ))
    have h4 : ∀ᶠ N : ℕ in atTop, 8 ≤ (N : ℝ) ^ ((1 : ℝ) / 20) :=
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (8 : ℝ))
    have h5 := hL_tend.eventually (eventually_ge_atTop (10 : ℝ))
    have h6 : ∀ᶠ N : ℕ in atTop,
        40 * Cm * Real.log (N : ℝ) ^ (A + 3) ≤ (1 / 4) * (N : ℝ) ^ ((1 : ℝ) / 20) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 3) (show (0 : ℝ) < 1 / 20 by norm_num)).bound
        (show (0 : ℝ) < 1 / (160 * Cm) by positivity)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (3 : ℝ)))]
        with N ⟨hN, hN3⟩
      have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
        abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hN
      have := mul_le_mul_of_nonneg_left hN (show 0 ≤ 40 * Cm by positivity)
      calc 40 * Cm * Real.log (N : ℝ) ^ (A + 3)
          ≤ 40 * Cm * (1 / (160 * Cm) * (N : ℝ) ^ ((1 : ℝ) / 20)) := this
        _ = (1 / 4) * (N : ℝ) ^ ((1 : ℝ) / 20) := by field_simp [hCm_pos.ne'] <;> ring
    filter_upwards [h1, h2, h3, h4, h5, h6] with N h1 h2 h3 h4 h5 h6
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    have hN20_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hNpos _
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    have hL3 : Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ A = Real.log (N : ℝ) ^ (A + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; ring
    rw [Real.rpow_neg hNpos.le, Real.rpow_neg hLpos.le]
    calc 40 * Cm * Real.log (N : ℝ) ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹
        = (40 * Cm * (Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ A)) *
            ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (Real.log (N : ℝ) ^ A)⁻¹ := by
          field_simp [hN20_pos.ne', hLA_pos.ne']
      _ = (40 * Cm * Real.log (N : ℝ) ^ (A + 3)) *
            ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (Real.log (N : ℝ) ^ A)⁻¹ := by rw [hL3]
      _ ≤ ((1 / 4) * (N : ℝ) ^ ((1 : ℝ) / 20)) *
            ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * (Real.log (N : ℝ) ^ A)⁻¹ := by gcongr
      _ = (1 / 4) * (Real.log (N : ℝ) ^ A)⁻¹ := by field_simp [hN20_pos.ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN₁, hN16, hz8, hN20_8, hL10, htail_p⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set Z := ⌊z⌋₊
  set U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  intro v hv1 hvN
  have hZ8 : 8 ≤ Z := Nat.le_floor hz8
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := by linarith
  have hN10_eq : (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hU₀_ge : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (U₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 10))
    nlinarith
  have hU₀_ge8 : 8 ≤ U₀ := Nat.le_floor (by nlinarith)
  have hU₀_le_N : U₀ ≤ N := by
    have h1 : (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1.trans h2
  -- Rewrite Bval as (log v - LamV) * sum fH - sum fH log + sum_{d} fH(d) * sum_{p | d} g(p)
  let LamV : ℝ := ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop N Z ℓ),
    Λ ℓ / (Nat.totient ℓ : ℝ)
  let gP : ℕ → ℝ := fun p => ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => p ∣ ℓ),
    Λ ℓ / (Nat.totient ℓ : ℝ)
  have hLam_diff : ∀ d ∈ Finset.Icc 1 U₀, isRoughCop N Z d →
      ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ), Λ ℓ / (Nat.totient ℓ : ℝ) =
      LamV - ∑ p ∈ d.primeFactors, gP p := by
    intro d hd hrc_d
    have hsub : (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ) ⊆
        (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop N Z ℓ) := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      exact ⟨hℓ.1, hℓ.2.1, hℓ.2.2.1, (Nat.coprime_mul_iff_right.mp hℓ.2.2.2).2⟩
    have hsdiff : LamV - ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
          Λ ℓ / (Nat.totient ℓ : ℝ) =
        ∑ ℓ ∈ ((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop N Z ℓ)) \
          ((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ)),
          Λ ℓ / (Nat.totient ℓ : ℝ) := by
      dsimp only [LamV]
      rw [Finset.sum_sdiff_eq_sub hsub]
    suffices hrem : ∑ ℓ ∈ ((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop N Z ℓ)) \
          ((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ)),
          Λ ℓ / (Nat.totient ℓ : ℝ) = ∑ p ∈ d.primeFactors, gP p by linarith
    -- A prime power ℓ with Λ(ℓ) != 0 failing coprime to d is divisible by a unique prime p | d,
    -- and every such p already has p > Z and ¬ p | N (since isRoughCop N Z d)!
    have hdisj : Set.PairwiseDisjoint (↑d.primeFactors : Set ℕ)
        (fun p => ((Finset.Icc 1 U₀).filter (fun ℓ => p ∣ ℓ)).filter (fun ℓ => Λ ℓ ≠ 0)) := by
      intro p hp q hq hpq
      rw [Function.onFun, Finset.disjoint_left]; intro ℓ h1 h2
      have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (Finset.mem_filter.mp h1).2
      obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp hpp
      have hp_dvd := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hq_dvd := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hqr := Nat.prime_of_mem_primeFactors hq
      have h1' : p = r := (Nat.prime_dvd_prime_iff_eq hpr hr).mp (hpr.prime.dvd_of_dvd_pow hp_dvd)
      have h2' : q = r := (Nat.prime_dvd_prime_iff_eq hqr hr).mp (hqr.prime.dvd_of_dvd_pow hq_dvd)
      exact hpq (h1'.trans h2'.symm)
    have hfilt_eq : (((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop N Z ℓ)) \
          ((Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ))).filter (fun ℓ => Λ ℓ ≠ 0) =
        d.primeFactors.biUnion (fun p => ((Finset.Icc 1 U₀).filter (fun ℓ => p ∣ ℓ)).filter (fun ℓ => Λ ℓ ≠ 0)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨⟨hℓI, hℓrc⟩, hnot⟩, hLne⟩
        have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLne
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp hpp
        have hncop : ¬ Nat.Coprime (r ^ k) d := fun hc =>
          hnot ⟨hℓI, hℓrc.1, hℓrc.2.1, Nat.coprime_mul_iff_right.mpr ⟨hc, hℓrc.2.2⟩⟩
        have hrd : r ∣ d := by
          by_contra hnd
          exact hncop ((hr.coprime_iff_not_dvd.mpr hnd).pow_left k)
        refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrd, by have := hrc_d.1; omega⟩,
          ⟨hℓI, dvd_pow_self r (by omega)⟩, hLne⟩
      · rintro ⟨p, hp, ⟨hℓI, hpℓ⟩, hLne⟩
        have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLne
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp hpp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hpr hr).mp (hpr.prime.dvd_of_dvd_pow hpℓ)
        subst hpeq
        have hZp : Z < p := hrc_d.2.1 p hp
        have hndN : ¬ p ∣ N := fun hdN => by
          have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdN
          rw [hrc_d.2.2.gcd_eq_one] at this; exact hpr.not_dvd_one this
        have hrc_rk : isRoughCop N Z (p ^ k) := (isRoughCop_prime_pow_iff hpr hk).mpr ⟨hZp, hndN⟩
        have hnot_dN : ¬ isRoughCop (d * N) Z (p ^ k) := fun h => by
          have h2 := ((isRoughCop_prime_pow_iff hpr hk).mp h).2
          exact h2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) N)
        exact ⟨⟨⟨hℓI, hrc_rk⟩, fun h => hnot_dN h.2⟩, hLne⟩
    have hdrop : ∀ s : Finset ℕ,
        ∑ ℓ ∈ s, Λ ℓ / (Nat.totient ℓ : ℝ) = ∑ ℓ ∈ s.filter (fun ℓ => Λ ℓ ≠ 0), Λ ℓ / (Nat.totient ℓ : ℝ) := by
      intro s; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : Λ ℓ ≠ 0
      · rw [if_pos h]
      · push Not at h; rw [if_neg (not_not.mpr h), h, zero_div]
    rw [hdrop, hfilt_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun p _ => (hdrop _).symm
  have hB_decomp : Bval N Z U₀ U₀ v =
      (Real.log (v : ℝ) - LamV) * (∑ d ∈ Finset.Icc 1 U₀, fH N Z d) -
      (∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ)) +
      ∑ d ∈ Finset.Icc 1 U₀, fH N Z d * ∑ p ∈ d.primeFactors, gP p := by
    unfold Bval
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hrc : isRoughCop N Z d
    · rw [hLam_diff d hd hrc]; ring
    · simp [fH, hrc]
  -- Bound |LamV| <= 2 * L and gP(p) <= 2 * log p / (p - 1)
  have hgP_le : ∀ p : ℕ, p.Prime → 3 ≤ p → gP p ≤ 2 * Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp hp3
    have hsub : ((Finset.Icc 1 U₀).filter (fun ℓ => p ∣ ℓ)).filter (fun ℓ => Λ ℓ ≠ 0) ⊆
        (Finset.Icc 1 (Nat.log 2 U₀ + 1)).image (fun j => p ^ j) := by
      intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hℓ
      obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hℓ.2)
      have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.prime.dvd_of_dvd_pow hℓ.1.2)
      subst hpeq
      have h2k : 2 ^ k ≤ U₀ := (Nat.pow_le_pow_left hp.two_le k).trans hℓ.1.1.2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, by
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k; omega⟩, rfl⟩
    have hdrop : gP p = ∑ ℓ ∈ ((Finset.Icc 1 U₀).filter (fun ℓ => p ∣ ℓ)).filter (fun ℓ => Λ ℓ ≠ 0),
        Λ ℓ / (Nat.totient ℓ : ℝ) := by
      dsimp only [gP]; symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : Λ ℓ = 0 <;> simp [h]

    rw [hdrop]
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    calc _ ≤ ∑ ℓ ∈ (Finset.Icc 1 (Nat.log 2 U₀ + 1)).image (fun j => p ^ j),
            Λ ℓ / (Nat.totient ℓ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ = ∑ j ∈ Finset.Icc 1 (Nat.log 2 U₀ + 1), Λ (p ^ j) / (Nat.totient (p ^ j) : ℝ) :=
          Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp.two_le h)
      _ = (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
            ∑ j ∈ Finset.Icc 1 (Nat.log 2 U₀ + 1), ((p : ℝ)⁻¹) ^ (j - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hp,
            Nat.totient_prime_pow hp (by omega)]
          push_cast [Nat.cast_sub hp.one_le]
          rw [inv_pow]
          field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
      _ ≤ (Real.log (p : ℝ) / ((p : ℝ) - 1)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
          have hsh : Finset.Icc 1 (Nat.log 2 U₀ + 1) =
              (Finset.range (Nat.log 2 U₀ + 1)).image (fun k => k + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hsh, Finset.sum_image (fun _ _ _ _ h => by omega)]
          simp only [Nat.add_sub_cancel]
          rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
          have hpinv : (p : ℝ)⁻¹ ≤ 1 / 3 := by
            rw [inv_le_iff_one_le_mul₀' hp_pos]; linarith
          rw [← neg_div_neg_eq, neg_sub, neg_sub]

          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ ((p : ℝ)⁻¹) ^ (Nat.log 2 U₀ + 1) := by positivity
          linarith
      _ = 2 * Real.log (p : ℝ) / ((p : ℝ) - 1) := by ring
  have hLamV_le : 0 ≤ LamV ∧ LamV ≤ 6 * L ^ 2 := by
    constructor
    · exact Finset.sum_nonneg fun ℓ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    · have hharm : ∑ ℓ ∈ Finset.Icc 1 U₀, (1 : ℝ) / (ℓ : ℝ) ≤ 1 + Real.log (U₀ : ℝ) := by
        simpa only [one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log U₀
      calc LamV ≤ ∑ ℓ ∈ Finset.Icc 1 U₀, (2 * L) * ((1 : ℝ) / (ℓ : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans ?_
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
            have hℓN : ℓ ≤ N := (Finset.mem_Icc.mp hℓ).2.trans hU₀_le_N
            have hLam : Λ ℓ ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hℓ1) (by exact_mod_cast hℓN))
            by_cases h0 : Λ ℓ = 0
            · rw [h0, zero_div]; positivity
            · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp
                (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0)
              have hphi : ((p ^ k : ℕ) : ℝ) / 2 ≤ (Nat.totient (p ^ k) : ℝ) := by
                rw [Nat.totient_prime_pow hp hk]
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
                have hpk : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
                  rw [← pow_succ, show k - 1 + 1 = k by omega]; push_cast; rfl
                rw [hpk, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
                have hnn : 0 ≤ (p : ℝ) ^ (k - 1) := by positivity
                nlinarith
              have hphi_pos : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
              have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
              rw [div_le_iff₀ hphi_pos]
              calc Λ (p ^ k) ≤ L := hLam
                _ = (2 * L * (1 / ((p ^ k : ℕ) : ℝ))) * (((p ^ k : ℕ) : ℝ) / 2) := by
                    field_simp [hpk_pos.ne']
                _ ≤ (2 * L * (1 / ((p ^ k : ℕ) : ℝ))) * (Nat.totient (p ^ k) : ℝ) :=
                    mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = 2 * L * ∑ ℓ ∈ Finset.Icc 1 U₀, (1 : ℝ) / (ℓ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * L * (1 + Real.log (U₀ : ℝ)) := mul_le_mul_of_nonneg_left hharm (by positivity)
        _ ≤ 2 * L * (1 + L) := by
            gcongr
            exact Real.log_le_log (by exact_mod_cast (by omega : 0 < U₀)) (by exact_mod_cast hU₀_le_N)
        _ ≤ 6 * L ^ 2 := by nlinarith only [hL10, sq_nonneg (L - 1)]
  -- Step 5: split third term at p <= N^(1/20) vs p > N^(1/20)
  have h84_N := hlem84 N hN₁ N U₀ (by omega) (by nlinarith) hU₀_ge hU₀_le_N
  have hsum_fH : |∑ d ∈ Finset.Icc 1 U₀, fH N Z d| ≤ L ^ (-(A + 4)) := h84_N.1
  have hsum_fH_log : |∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ) + Econst N z| ≤
      L ^ (-(A + 4)) := h84_N.2 rfl
  -- Swap sum_{d <= U0} fH(d) * sum_{p | d} gP(p) = -sum_{p in (Z, U0], p prime, ¬p|N} gP(p)/(p-1) * sum_{d' <= U0/p} fH(N*p, Z, d')
  let P_all := (Finset.Icc 1 U₀).filter (fun p => p.Prime ∧ Z < p ∧ ¬ p ∣ N)
  have hthird_eq : ∑ d ∈ Finset.Icc 1 U₀, fH N Z d * ∑ p ∈ d.primeFactors, gP p =
      -∑ p ∈ P_all, (gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d' := by
    have hlhs : ∑ d ∈ Finset.Icc 1 U₀, fH N Z d * ∑ p ∈ d.primeFactors, gP p =
        ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d ∧ Squarefree d),
          ∑ p ∈ d.primeFactors, fH N Z d * gP p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hc : isRoughCop N Z d ∧ Squarefree d
      · rw [if_pos hc, Finset.mul_sum]
      · rw [if_neg hc]
        have hf0 : fH N Z d = 0 := by
          unfold fH
          by_cases hrc : isRoughCop N Z d
          · have hnsq : ¬ Squarefree d := fun hs => hc ⟨hrc, hs⟩
            simp [hrc, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          · simp [hrc]
        rw [hf0, zero_mul]
    rw [hlhs, Finset.sum_sigma', ← Finset.sum_neg_distrib]
    have hrhs : ∑ p ∈ P_all, -((gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d') =
        ∑ x ∈ P_all.sigma (fun p => (Finset.Icc 1 (U₀ / p)).filter (fun d' => isRoughCop (N * p) Z d' ∧ Squarefree d')),
          -(gP x.1 / ((x.1 : ℝ) - 1)) * fH (N * x.1) Z x.2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← neg_mul, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d' _ => ?_
      by_cases hc : isRoughCop (N * p) Z d' ∧ Squarefree d'
      · rw [if_pos hc]
      · rw [if_neg hc]
        have hf0 : fH (N * p) Z d' = 0 := by
          unfold fH
          by_cases hrc : isRoughCop (N * p) Z d'
          · have hnsq : ¬ Squarefree d' := fun hs => hc ⟨hrc, hs⟩
            simp [hrc, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          · simp [hrc]
        rw [hf0, mul_zero]
    rw [hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro ⟨d, p⟩ hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
      dsimp only at hx ⊢
      have hpr := Nat.prime_of_mem_primeFactors hx.2
      have hpd := Nat.dvd_of_mem_primeFactors hx.2
      have hZp := hx.1.2.1.2.1 p hx.2
      have hndN : ¬ p ∣ N := fun hdN => by
        have := Nat.dvd_gcd hpd hdN
        rw [hx.1.2.1.2.2.gcd_eq_one] at this; exact hpr.not_dvd_one this
      have hp_le : p ≤ U₀ := (Nat.le_of_dvd (by omega) hpd).trans hx.1.1.2
      have hnp : ¬ p ∣ (d / p) := fun h => by
        have hp2 : p * p ∣ d := by
          obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← Nat.mul_div_cancel' hpd, hk, mul_assoc]⟩
        exact hpr.not_isUnit (hx.1.2.2 p hp2)
      have hrc_d' : isRoughCop (N * p) Z (d / p) := by
        have hq1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpr.pos
        refine ⟨hq1, fun q hq => ?_, Nat.coprime_mul_iff_right.mpr ⟨?_, hpr.coprime_iff_not_dvd.mpr hnp |>.symm⟩⟩
        · exact hx.1.2.1.2.1 q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hpd), by omega⟩)
        · exact hx.1.2.1.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hpd)
      have hsq_d' : Squarefree (d / p) := hx.1.2.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      exact ⟨⟨⟨hpr.one_le, hp_le⟩, hpr, hZp, hndN⟩,
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpr.pos, Nat.div_le_div_right hx.1.1.2⟩,
        hrc_d', hsq_d'⟩
    · intro ⟨d1, p1⟩ hx1 ⟨d2, p2⟩ hx2 heq
      rw [Finset.mem_sigma] at hx1 hx2
      dsimp only at hx1 hx2 heq
      have hp : p1 = p2 := congrArg Sigma.fst heq
      have hq : d1 / p1 = d2 / p2 := by simpa using congrArg Sigma.snd heq
      have hd : d1 = d2 := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx1.2),
          ← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx2.2), hq, hp]
      exact Sigma.ext hd (heq_of_eq hp)
    · intro ⟨p, d'⟩ hy
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc] at hy
      dsimp only at hy
      have ⟨hpr, hZp, hndN⟩ := hy.1.2
      have hpd'_le : p * d' ≤ U₀ := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpr.pos).mp hy.2.1.2
      have hcop_pd' : Nat.Coprime p d' := (Nat.coprime_mul_iff_right.mp hy.2.2.1.2.2).2.symm
      have hrc_pd' : isRoughCop N Z (p * d') :=
        isRoughCop_mul_iff.mpr ⟨by simpa using (isRoughCop_prime_pow_iff hpr le_rfl).mpr ⟨hZp, hndN⟩,
          ⟨hy.2.2.1.1, hy.2.2.1.2.1, (Nat.coprime_mul_iff_right.mp hy.2.2.1.2.2).1⟩⟩
      have hsq_pd' : Squarefree (p * d') :=
        (Nat.squarefree_mul hcop_pd').mpr ⟨hpr.squarefree, hy.2.2.2⟩
      refine ⟨⟨p * d', p⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨⟨Nat.mul_pos hpr.pos hy.2.1.1, hpd'_le⟩, hrc_pd', hsq_pd'⟩,
          Nat.mem_primeFactors.mpr ⟨hpr, dvd_mul_right p d',
            Nat.mul_ne_zero hpr.ne_zero (by have := hy.2.1.1; omega)⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left d' hpr.pos))
    · intro ⟨d, p⟩ hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
      dsimp only at hx ⊢
      have hpr := Nat.prime_of_mem_primeFactors hx.2
      have hpd := Nat.dvd_of_mem_primeFactors hx.2
      have hnp : ¬ p ∣ (d / p) := fun h => by
        have hp2 : p * p ∣ d := by
          obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [← Nat.mul_div_cancel' hpd, hk, mul_assoc]⟩
        exact hpr.not_isUnit (hx.1.2.2 p hp2)
      have hcop : Nat.Coprime p (d / p) := hpr.coprime_iff_not_dvd.mpr hnp
      have hd_eq : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      have hrc_p : isRoughCop N Z p := by
        have hZp := hx.1.2.1.2.1 p hx.2
        have hndN : ¬ p ∣ N := fun hdN => by
          have := Nat.dvd_gcd hpd hdN
          rw [hx.1.2.1.2.2.gcd_eq_one] at this; exact hpr.not_dvd_one this
        simpa using (isRoughCop_prime_pow_iff hpr le_rfl).mpr ⟨hZp, hndN⟩
      have hfp : fH N Z p = -(1 : ℝ) / ((p : ℝ) - 1) := by
        simp [fH, hrc_p, ArithmeticFunction.moebius_apply_prime hpr, Nat.totient_prime hpr,
          Nat.cast_sub hpr.one_le]
      have hfd'_eq : fH N Z (d / p) = fH (N * p) Z (d / p) := by
        have h1 : isRoughCop N Z (d / p) ↔ isRoughCop (N * p) Z (d / p) := by
          constructor
          · intro h; exact ⟨h.1, h.2.1, Nat.coprime_mul_iff_right.mpr ⟨h.2.2, hcop.symm⟩⟩
          · intro h; exact ⟨h.1, h.2.1, (Nat.coprime_mul_iff_right.mp h.2.2).1⟩
        simp [fH, h1]
      conv_lhs => rw [hd_eq, fH_mul_of_coprime hcop, hfp, hfd'_eq]
      ring
  -- Bound the third term by splitting P_all at Pcut := floor(N^(1/20) / 4)
  set Pcut := ⌊(N : ℝ) ^ ((1 : ℝ) / 20) / 4⌋₊
  have hPcut_ge2 : 2 ≤ Pcut := Nat.le_floor (by linarith)
  have hthird_le : |∑ d ∈ Finset.Icc 1 U₀, fH N Z d * ∑ p ∈ d.primeFactors, gP p| ≤
      (1 / 2) * L ^ (-A) := by
    rw [hthird_eq, abs_neg]
    have hsp : P_all = P_all.filter (fun p => p ≤ Pcut) ∪ P_all.filter (fun p => Pcut < p) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : p ≤ Pcut
      · simp only [h, true_and, and_true, not_lt_of_ge h, and_false, or_false]
      · simp only [h, and_false, false_or, lt_of_not_ge h, and_true]
    have hdj : Disjoint (P_all.filter (fun p => p ≤ Pcut)) (P_all.filter (fun p => Pcut < p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hsp, Finset.sum_union hdj]
    refine (abs_add_le _ _).trans ?_
    have hgP_ratio : ∀ p ∈ P_all, gP p / ((p : ℝ) - 1) ≤ 5 * L / ((p : ℝ) ^ 2) := by
      intro p hp
      have ⟨hpr, hZp, _⟩ := (Finset.mem_filter.mp hp).2
      have hp_le_U₀ : p ≤ U₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp3 : 3 ≤ p := by omega
      have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hg := hgP_le p hpr hp3
      have hlogp : Real.log (p : ℝ) ≤ L :=
        Real.log_le_log hp_pos (by exact_mod_cast (hp_le_U₀.trans hU₀_le_N))
      have hden : 2 / ((p : ℝ) - 1) ^ 2 ≤ 5 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hp3r])) (sq_pos_of_pos hp_pos)]
        nlinarith only [hp3r, mul_nonneg (sub_nonneg.mpr hp3r) (sub_nonneg.mpr hp3r)]
      calc gP p / ((p : ℝ) - 1)
          ≤ (2 * Real.log (p : ℝ) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right hg (by linarith)
        _ = (2 / ((p : ℝ) - 1) ^ 2) * Real.log (p : ℝ) := by
            rw [div_div, ← sq]
            ring
        _ ≤ (5 / (p : ℝ) ^ 2) * L :=
            mul_le_mul hden hlogp (Real.log_nonneg (by linarith)) (by positivity)
        _ = 5 * L / (p : ℝ) ^ 2 := by ring
    have hgP_nn : ∀ p : ℕ, 0 ≤ gP p := fun p =>
      Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    -- Small p <= Pcut: apply lem84_asymptotic to H = N * p and y = U0 / p >= N^(1/20)
    have hsmall : |∑ p ∈ P_all.filter (fun p => p ≤ Pcut),
          (gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'| ≤
        (1 / 4) * L ^ (-A) := by
      have hterm : ∀ p ∈ P_all.filter (fun p => p ≤ Pcut),
          |(gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'| ≤
            (5 * L / ((p : ℝ) ^ 2)) * L ^ (-(A + 4)) := by
        intro p hp
        have hpa := (Finset.mem_filter.mp hp).1
        have hp_le_cut : p ≤ Pcut := (Finset.mem_filter.mp hp).2
        have ⟨hpr, hZp, _⟩ := (Finset.mem_filter.mp hpa).2
        have hp_le_U₀ : p ≤ U₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpa).1).2
        have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hp_r : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) / 4 :=
          le_trans (by exact_mod_cast hp_le_cut) (Nat.floor_le (by positivity))
        have hUp_ge : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((U₀ / p : ℕ) : ℝ) := by
          have hlt1 : (N : ℝ) ^ ((1 : ℝ) / 10) < (U₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt2 : (U₀ : ℝ) / (p : ℝ) < ((U₀ / p : ℕ) : ℝ) + 1 := by
            have := Nat.lt_mul_div_succ U₀ hpr.pos
            have : (U₀ : ℝ) < (p : ℝ) * (((U₀ / p : ℕ) : ℝ) + 1) := by exact_mod_cast this
            rwa [div_lt_iff₀ hp_pos, mul_comm]
          have hdiv : 4 * (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos, ← hN10_eq]
            have := mul_le_mul_of_nonneg_left hp_r (show 0 ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 20) by positivity)
            linarith
          have h1p : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
          have hdiv2 : ((N : ℝ) ^ ((1 : ℝ) / 10) - 1) / (p : ℝ) ≤ (U₀ : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hp_pos.le
          have hsub : ((N : ℝ) ^ ((1 : ℝ) / 10) - 1) / (p : ℝ) =
              (N : ℝ) ^ ((1 : ℝ) / 10) / (p : ℝ) - 1 / (p : ℝ) := sub_div _ _ _
          linarith
        have h84_p := (hlem84 N hN₁ (N * p) (U₀ / p)
          (Nat.mul_pos (by omega) hpr.pos)
          (by
            have hleN : p ≤ N := hp_le_U₀.trans hU₀_le_N
            calc N * p ≤ N * N := Nat.mul_le_mul_left N hleN
              _ = N ^ 2 := (sq N).symm)
          hUp_ge ((Nat.div_le_self U₀ p).trans hU₀_le_N)).1
        rw [abs_mul, abs_of_nonneg (div_nonneg (hgP_nn p) (by linarith))]
        exact mul_le_mul (hgP_ratio p hpa) h84_p (abs_nonneg _) (by positivity)
      have hsum_sq : ∑ p ∈ P_all.filter (fun p => p ≤ Pcut), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
        have hle : ∑ p ∈ P_all.filter (fun p => p ≤ Pcut), (1 : ℝ) / (p : ℝ) ^ 2 ≤ zetaR 1 := by
          have hsumm := summable_zetaR one_pos
          refine le_trans ?_ (hsumm.sum_le_tsum (P_all.filter (fun p => p ≤ Pcut))
            (fun _ _ => by split_ifs <;> positivity))
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          rw [if_pos hp1, show -(1 + (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg p),
            Real.rpow_natCast, one_div]
        exact hle.trans (by linarith [(zetaR_bounds one_pos).2])
      calc |∑ p ∈ P_all.filter (fun p => p ≤ Pcut),
              (gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'|
          ≤ ∑ p ∈ P_all.filter (fun p => p ≤ Pcut),
              |(gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_all.filter (fun p => p ≤ Pcut), (5 * L / (p : ℝ) ^ 2) * L ^ (-(A + 4)) :=
            Finset.sum_le_sum hterm
        _ = (5 * L * L ^ (-(A + 4))) * ∑ p ∈ P_all.filter (fun p => p ≤ Pcut), (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (5 * L * L ^ (-(A + 4))) * 2 := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
        _ = (10 / L ^ 3) * L ^ (-A) := by
            have h1 : L * L ^ (-(A + 4)) = L ^ (-A) / L ^ 3 := by
              conv_lhs => arg 1; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hLpos, show (1 : ℝ) + -(A + 4) = -A + (-3) by ring,
                Real.rpow_add hLpos, Real.rpow_neg hLpos.le (3 : ℝ),
                Real.rpow_ofNat, div_eq_mul_inv]
            calc (5 * L * L ^ (-(A + 4))) * 2 = 10 * (L * L ^ (-(A + 4))) := by ring
                 _ = _ := by rw [h1]; ring
        _ ≤ (1 / 4) * L ^ (-A) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
            rw [div_le_iff₀ (pow_pos hLpos 3)]
            have : (10 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL10 3
            linarith
    -- Large p > Pcut: bound |sum fH| <= Cm * L^2 via sum_abs_fH_rpow_le at sigma = 1/L + cm_mertens
    have hlarge : |∑ p ∈ P_all.filter (fun p => Pcut < p),
          (gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'| ≤
        (1 / 4) * L ^ (-A) := by
      have hfH_triv : ∀ H M : ℕ, M ≤ U₀ →
          |∑ d' ∈ Finset.Icc 1 M, fH H Z d'| ≤ Cm * L ^ 2 := by
        intro H M hMU
        let P3 := (Finset.Icc 3 U₀).filter Nat.Prime
        have hP3 : ∀ q ∈ P3, q.Prime ∧ 3 ≤ q := fun q hq =>
          ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩
        have hinvL : 0 < 1 / L := by positivity
        have hd_pow : ∀ d' ∈ Finset.Icc 1 U₀, (1 : ℝ) ≤ 3 * (d' : ℝ) ^ (-(1 / L)) := by
          intro d' hd'
          have hd1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd').1
          have hdN : (d' : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd').2.trans hU₀_le_N)
          have h1 : (d' : ℝ) ^ (1 / L) ≤ 3 := by
            calc (d' : ℝ) ^ (1 / L) ≤ (N : ℝ) ^ (1 / L) := Real.rpow_le_rpow (by linarith) hdN hinvL.le
              _ = Real.exp (L * (1 / L)) := Real.rpow_def_of_pos hNpos _
              _ = Real.exp 1 := by rw [mul_one_div_cancel hLpos.ne']
              _ ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
          exact h1
        have hstep1 : |∑ d' ∈ Finset.Icc 1 M, fH H Z d'| ≤
            3 * ∑ d' ∈ (Finset.Icc 1 U₀).filter (fun d' => d'.primeFactors ⊆ P3),
              |fH H Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
          have hsub1 : Finset.Icc 1 M ⊆ Finset.Icc 1 U₀ := Finset.Icc_subset_Icc_right hMU
          calc |∑ d' ∈ Finset.Icc 1 M, fH H Z d'|
              ≤ ∑ d' ∈ Finset.Icc 1 M, |fH H Z d'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d' ∈ Finset.Icc 1 U₀, |fH H Z d'| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => abs_nonneg _)
            _ ≤ ∑ d' ∈ Finset.Icc 1 U₀, |fH H Z d'| * (3 * (d' : ℝ) ^ (-(1 / L))) :=
                Finset.sum_le_sum fun d' hd' => by
                  simpa using mul_le_mul_of_nonneg_left (hd_pow d' hd') (abs_nonneg (fH H Z d'))
            _ = 3 * ∑ d' ∈ Finset.Icc 1 U₀, |fH H Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ 3 * ∑ d' ∈ (Finset.Icc 1 U₀).filter (fun d' => d'.primeFactors ⊆ P3),
                  |fH H Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                rw [Finset.sum_filter]
                refine Finset.sum_le_sum fun d' hd' => ?_
                by_cases hpf : d'.primeFactors ⊆ P3
                · rw [if_pos hpf]
                · rw [if_neg hpf]
                  have hnot : ¬ isRoughCop H Z d' := by
                    intro hrc; apply hpf; intro q hq
                    have hqpr := Nat.prime_of_mem_primeFactors hq
                    have hqgt := hrc.2.1 q hq
                    have hqle := Nat.le_of_dvd (by have := hrc.1; omega) (Nat.dvd_of_mem_primeFactors hq)
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqle.trans (Finset.mem_Icc.mp hd').2⟩, hqpr⟩
                  simp [fH, hnot]
        have hstep2 : ∏ q ∈ P3, (1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)) ≤
            Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) := by
          have hfac : ∀ q ∈ P3, 1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1) ≤
              Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) := by
            intro q hq
            have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP3 q hq).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
            have hqpow : (q : ℝ) ^ (-(1 / L)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hq3]) (neg_nonpos.mpr hinvL.le)
            have h1 : (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1) ≤ (3 / 2 : ℝ) * (1 / (q : ℝ)) := by
              calc (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)
                  ≤ 1 / ((q : ℝ) - 1) := div_le_div_of_nonneg_right hqpow (by linarith)
                _ ≤ (3 / 2 : ℝ) * (1 / (q : ℝ)) := by
                    rw [mul_one_div, div_le_div_iff₀ (by linarith only [hq3]) hq_pos]
                    linarith only [hq3]
            calc 1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)
                ≤ 1 + (3 / 2 : ℝ) * (1 / (q : ℝ)) := by linarith
              _ ≤ Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) := by
                  linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * (1 / (q : ℝ)))]
          have hP3sub : P3 ⊆ (Finset.Icc 1 U₀).filter Nat.Prime := by
            intro q hq; rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
            exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
          have hmU := hMert U₀ hU₀_ge8
          have hlogU_le : Real.log (U₀ : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < U₀)) (by exact_mod_cast hU₀_le_N)
          have hlogU_pos : 0 < Real.log (U₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U₀))
          have hll : Real.log (Real.log (U₀ : ℝ)) ≤ Real.log L := Real.log_le_log hlogU_pos hlogU_le
          calc ∏ q ∈ P3, (1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1))
              ≤ ∏ q ∈ P3, Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) :=
                Finset.prod_le_prod₀ (fun q hq => by
                  have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP3 q hq).2
                  have : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [this]
                  positivity) hfac
            _ = Real.exp (∑ q ∈ P3, (3 / 2 : ℝ) * (1 / (q : ℝ))) := (Real.exp_sum P3 _).symm
            _ ≤ Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) := by
                apply Real.exp_le_exp.mpr
                rw [← Finset.mul_sum]
                have hsum_le : ∑ q ∈ P3, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log (U₀ : ℝ)) + Bm :=
                  (Finset.sum_le_sum_of_subset_of_nonneg hP3sub (fun _ _ _ => by positivity)).trans hmU
                linarith
        have hstep3 : 3 * Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) ≤ Cm * L ^ 2 := by
          have hexp : Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) =
              Real.exp ((3 / 2 : ℝ) * Bm) * L ^ ((3 / 2 : ℝ)) := by
            rw [mul_add, Real.exp_add, mul_comm ((3 / 2 : ℝ)) (Real.log L),
              ← Real.rpow_def_of_pos hLpos]; ring
          rw [hexp]
          have hL32 : L ^ ((3 / 2 : ℝ)) ≤ L ^ 2 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          dsimp only [Cm]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hL32 (by positivity)
        exact (hstep1.trans (mul_le_mul_of_nonneg_left
          ((sum_abs_fH_rpow_le H Z U₀ P3 hP3 hinvL).trans hstep2) (by norm_num))).trans hstep3
      -- Sum 5 * L / p^2 over p > Pcut: <= 5 * L / Pcut <= 40 * L * N^(-1/20)
      have hsum_tail : ∑ p ∈ P_all.filter (fun p => Pcut < p), (1 : ℝ) / (p : ℝ) ^ 2 ≤
          1 / (Pcut : ℝ) := by
        have hsub : P_all.filter (fun p => Pcut < p) ⊆ Finset.Ioc Pcut (max Pcut U₀) := by
          intro p hp
          obtain ⟨hpa, hpc⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Ioc.mpr ⟨hpc, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpa).1).2.trans
            (le_max_right _ _)⟩
        simp only [one_div]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
        exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : Pcut ≠ 0)
          (le_max_left Pcut U₀)).trans (sub_le_self _ (by positivity))
      have hPcut_lb : (N : ℝ) ^ ((1 : ℝ) / 20) / 8 ≤ (Pcut : ℝ) := by
        have hlt : (N : ℝ) ^ ((1 : ℝ) / 20) / 4 < (Pcut : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have hinv_Pcut : 1 / (Pcut : ℝ) ≤ 8 * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [Real.rpow_neg hNpos.le, div_le_iff₀ (by exact_mod_cast (by omega : 0 < Pcut))]
        have hN20_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hNpos _
        have := mul_le_mul_of_nonneg_left hPcut_lb (show 0 ≤ 8 * ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ by positivity)
        have hcalc : 8 * ((N : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / 20) / 8) = 1 := by
          field_simp [hN20_pos.ne'] <;> ring
        linarith
      calc |∑ p ∈ P_all.filter (fun p => Pcut < p),
              (gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'|
          ≤ ∑ p ∈ P_all.filter (fun p => Pcut < p),
              |(gP p / ((p : ℝ) - 1)) * ∑ d' ∈ Finset.Icc 1 (U₀ / p), fH (N * p) Z d'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_all.filter (fun p => Pcut < p), (5 * L / (p : ℝ) ^ 2) * (Cm * L ^ 2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpa := (Finset.mem_filter.mp hp).1
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              have := (Finset.mem_filter.mp hpa).2.2.1; exact_mod_cast (by omega : 3 ≤ p)
            rw [abs_mul, abs_of_nonneg (div_nonneg (hgP_nn p) (by linarith))]
            exact mul_le_mul (hgP_ratio p hpa) (hfH_triv (N * p) (U₀ / p) (Nat.div_le_self U₀ p))
              (abs_nonneg _) (by positivity)
        _ = (5 * Cm * L ^ 3) * ∑ p ∈ P_all.filter (fun p => Pcut < p), (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (5 * Cm * L ^ 3) * (8 * (N : ℝ) ^ (-(1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_tail.trans hinv_Pcut) (by positivity)
        _ = 40 * Cm * L ^ 3 * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by ring
        _ ≤ (1 / 4) * L ^ (-A) := htail_p
    linarith
  -- Final assembly
  have h1 : |(Real.log (v : ℝ) - LamV) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d| ≤ (1 / 4) * L ^ (-A) := by
    rw [abs_mul]
    have hlogv : 0 ≤ Real.log (v : ℝ) ∧ Real.log (v : ℝ) ≤ L :=
      ⟨Real.log_nonneg (by exact_mod_cast hv1), Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hvN)⟩
    have hcoef : |Real.log (v : ℝ) - LamV| ≤ 6 * L ^ 2 + L := by
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hlogv.1, abs_of_nonneg hLamV_le.1]
        linarith only [hlogv.2, hLamV_le.2])
    have hcoef2 : |Real.log (v : ℝ) - LamV| ≤ 7 * L ^ 2 := by nlinarith only [hcoef, hL10, sq_nonneg (L - 1)]
    calc |Real.log (v : ℝ) - LamV| * |∑ d ∈ Finset.Icc 1 U₀, fH N Z d|
        ≤ (7 * L ^ 2) * L ^ (-(A + 4)) := mul_le_mul hcoef2 hsum_fH (abs_nonneg _) (by positivity)
      _ = 7 * (L ^ (2 : ℝ) * L ^ (-(A + 4))) := by rw [Real.rpow_two]; ring
      _ = 7 * L ^ (-A - 2) := by rw [← Real.rpow_add hLpos]; congr 2; ring
      _ = (7 / L ^ 2) * L ^ (-A) := by
          rw [show -A - 2 = -A + (-2) by ring, Real.rpow_add hLpos, Real.rpow_neg hLpos.le (2 : ℝ),
            Real.rpow_two]; ring
      _ ≤ (1 / 4) * L ^ (-A) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
          rw [div_le_iff₀ (sq_pos_of_pos hLpos)]; nlinarith only [hL10, sq_nonneg (L - 10)]
  have h2 : |-(∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ)) - Econst N z| ≤ (1 / 4) * L ^ (-A) := by
    rw [show -(∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ)) - Econst N z =
        -(∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ) + Econst N z) by ring, abs_neg]
    calc _ ≤ L ^ (-(A + 4)) := hsum_fH_log
      _ = (1 / L ^ 4) * L ^ (-A) := by
          rw [show -(A + 4) = -A + (-4) by ring, Real.rpow_add hLpos, Real.rpow_neg hLpos.le (4 : ℝ),
            Real.rpow_ofNat]; ring
      _ ≤ (1 / 4) * L ^ (-A) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLpos.le _)
          rw [div_le_iff₀ (pow_pos hLpos 4)]
          have : (10 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL10 4
          linarith
  have hrew : Bval N Z U₀ U₀ v - Econst N z =
      (Real.log (v : ℝ) - LamV) * (∑ d ∈ Finset.Icc 1 U₀, fH N Z d) +
      (-(∑ d ∈ Finset.Icc 1 U₀, fH N Z d * Real.log (d : ℝ)) - Econst N z) +
      ∑ d ∈ Finset.Icc 1 U₀, fH N Z d * ∑ p ∈ d.primeFactors, gP p := by
    rw [hB_decomp]; ring
  rw [hrew]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1, h2, hthird_le])

end

end KcThm16.TypeI
