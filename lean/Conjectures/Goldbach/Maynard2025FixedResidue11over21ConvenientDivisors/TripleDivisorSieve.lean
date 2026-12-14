import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorSmooth


















namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor

open Finset Filter
open scoped BigOperators Classical

noncomputable section




lemma isRoughGe_iff_isRoughGt_pred {z : ℝ} (hz : 0 < z) (n : ℕ) :
    IsRoughGe z n ↔ IsRoughGt ((Nat.ceil z - 1 : ℕ) : ℝ) n := by
  have hceil_pos : 1 ≤ Nat.ceil z := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz).ne'
  constructor
  · intro h p hp hdvd
    have hpz : z ≤ (p : ℝ) := h p hp hdvd
    have hcp : Nat.ceil z ≤ p := Nat.ceil_le.mpr hpz
    have hlt : Nat.ceil z - 1 < p := by omega
    exact_mod_cast hlt
  · intro h p hp hdvd
    have hlt : ((Nat.ceil z - 1 : ℕ) : ℝ) < (p : ℝ) := h p hp hdvd
    have hlt_n : Nat.ceil z - 1 < p := by exact_mod_cast hlt
    have hcp : Nat.ceil z ≤ p := by omega
    exact (Nat.le_ceil z).trans (by exact_mod_cast hcp)



lemma factorial_mul_sum_powersetCard_prod_le (P : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (K : ℕ) :
    (K.factorial : ℝ) * (∑ E ∈ P.powersetCard K, ∏ p ∈ E, f p) ≤ (∑ p ∈ P, f p) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p) ≤
        (∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q) := by

      have hlhs :
          ((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p) =
          ∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q := by
        rw [mul_sum]
        refine sum_congr rfl fun F hF => ?_
        have hcard : F.card = k + 1 := (mem_powersetCard.mp hF).2
        have hterm : ∀ p ∈ F, f p * ∏ q ∈ F.erase p, f q = ∏ q ∈ F, f q :=
          fun p hp => mul_prod_erase F f hp
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, hcard]

      have hrhs_ge :
          ∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q ≤
          (∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q) := by
        rw [sum_mul]
        calc
          (∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q)
            ≤ ∑ E ∈ P.powersetCard k, ∑ p ∈ P, f p * ∏ q ∈ E, f q := by
              refine sum_le_sum fun E hE => ?_
              refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ => ?_
              have hEP : E ⊆ P := (mem_powersetCard.mp hE).1
              exact mul_nonneg (hf p hp) (prod_nonneg fun q hq => hf q (hEP hq))
          _ = ∑ p ∈ P, ∑ E ∈ P.powersetCard k, f p * ∏ q ∈ E, f q := sum_comm
          _ = ∑ p ∈ P, f p * ∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q := by
              refine sum_congr rfl fun p _ => (mul_sum _ _ _).symm
      have heq_bij :
          (∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q) =
          ∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q := by
        have h1 : (∑ F ∈ P.powersetCard (k + 1), ∑ p ∈ F, f p * ∏ q ∈ F.erase p, f q) =
            ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun F => F), f x.2 * ∏ q ∈ x.1.erase x.2, f q :=
          (Finset.sum_sigma (P.powersetCard (k + 1)) (fun F => F)
            (fun x => f x.2 * ∏ q ∈ x.1.erase x.2, f q)).symm
        have h2 : (∑ E ∈ P.powersetCard k, ∑ p ∈ P \ E, f p * ∏ q ∈ E, f q) =
            ∑ x ∈ (P.powersetCard k).sigma (fun E => P \ E), f x.2 * ∏ q ∈ x.1, f q :=
          (Finset.sum_sigma (P.powersetCard k) (fun E => P \ E)
            (fun x => f x.2 * ∏ q ∈ x.1, f q)).symm
        rw [h1, h2]
        refine Finset.sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨F, p⟩ hx
          obtain ⟨hF, hpF⟩ := mem_sigma.mp hx
          obtain ⟨hFP, hFcard⟩ := mem_powersetCard.mp hF
          refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p F).trans hFP, ?_⟩, ?_⟩
          · rw [card_erase_of_mem hpF, hFcard]; omega
          · exact mem_sdiff.mpr ⟨hFP hpF, notMem_erase p F⟩
        · rintro ⟨F₁, p₁⟩ h₁ ⟨F₂, p₂⟩ h₂ heq
          obtain ⟨_, hp₁⟩ := mem_sigma.mp h₁
          obtain ⟨_, hp₂⟩ := mem_sigma.mp h₂
          have hp : p₁ = p₂ := by simpa using congrArg Sigma.snd heq
          subst hp
          have hE : F₁.erase p₁ = F₂.erase p₁ := by simpa using congrArg Sigma.fst heq
          dsimp only at hp₁ hp₂
          have hF : F₁ = F₂ := by
            rw [← insert_erase hp₁, ← insert_erase hp₂, hE]
          subst hF; rfl
        · rintro ⟨E, p⟩ hy
          obtain ⟨hE, hpSE⟩ := mem_sigma.mp hy
          obtain ⟨hEP, hEcard⟩ := mem_powersetCard.mp hE
          obtain ⟨hpP, hpE⟩ := mem_sdiff.mp hpSE
          refine ⟨⟨insert p E, p⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset hpP hEP, by rw [card_insert_of_notMem hpE, hEcard]⟩,
            mem_insert_self p E⟩, ?_⟩
          simp [erase_insert hpE]
        · rintro ⟨F, p⟩ _; rfl
      rw [hlhs, heq_bij]
      exact hrhs_ge
    calc
      ((k + 1).factorial : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p)
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * (∑ F ∈ P.powersetCard (k + 1), ∏ p ∈ F, f p)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (k.factorial : ℝ) * ((∑ p ∈ P, f p) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) * ((k.factorial : ℝ) * (∑ E ∈ P.powersetCard k, ∏ q ∈ E, f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ k :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)
      _ = (∑ p ∈ P, f p) ^ (k + 1) := (pow_succ' _ k).symm


private lemma pow_self_div_factorial_le_exp (K : ℕ) :
    (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := by
  have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1)
  have hmem : K ∈ range (K + 1) := mem_range.mpr (Nat.lt_succ_self K)
  have h2 := Finset.single_le_sum (f := fun i => (K : ℝ) ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) hmem
  exact h2.trans h1






theorem brun_fundamental_lemma_ge (A : ℝ) (_hA : 0 < A) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ lamP lamM : ℕ → ℝ,
          (∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          (∀ d, lamM d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          (∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1) ∧
          (∀ d, 0 ≤ lamP d - lamM d) ∧
          (∀ n, 1 ≤ n → IsRoughGe (z0Param x) n →
            (∑ d ∈ n.divisors, lamP d) = 1 ∧ (∑ d ∈ n.divisors, lamM d) = 1) ∧
          (∀ n, 1 ≤ n → ¬ IsRoughGe (z0Param x) n →
            (∑ d ∈ n.divisors, lamM d) ≤ 0 ∧ 0 ≤ (∑ d ∈ n.divisors, lamP d)) ∧
          (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
            C / (Real.log x) ^ A := by
  obtain ⟨M_mert, _γ, C_mert, hCmert_pos, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hZ0Tend : Tendsto z0Param atTop atTop := by

    have hlog_z0 : Tendsto (fun x : ℝ => Real.log x / (Real.log (Real.log x)) ^ 3) atTop atTop := by
      have h1 : Tendsto (fun y : ℝ => y / (Real.log y) ^ 3) atTop atTop := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num)
        have hpos : Tendsto (fun y : ℝ => (Real.log y) ^ 3 / y) atTop (nhds 0) := by
          simpa using h
        have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (f := fun y : ℝ => (Real.log y) ^ 3 / y)
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpos
            (by filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
                exact div_pos (pow_pos (Real.log_pos hy) 3) (by linarith)))
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with y hy
        simp [inv_div]
      exact h1.comp Real.tendsto_log_atTop
    have hexp := Real.tendsto_exp_atTop.comp hlog_z0
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    dsimp only [Function.comp_def, z0Param]
    rw [Real.rpow_def_of_pos (by linarith : 0 < x), mul_one_div]
  let B_mert : ℝ := |M_mert| + C_mert + 2
  let thresh : ℝ := max (max 20 (4 * A + 10)) (100 * Real.exp 2 * (1 + B_mert))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (((hLLTend.eventually_ge_atTop thresh).and (hZ0Tend.eventually_ge_atTop (4 : ℝ))).and
      (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max 100 x₀, by linarith [le_max_left (100 : ℝ) x₀], 1, zero_lt_one, ?_⟩
  intro x hx
  obtain ⟨⟨hLLbig, hZ0_4⟩, hx100⟩ := hx₀ x ((le_max_right 100 x₀).trans hx)
  have hxPos : 0 < x := by linarith
  have hLL20 : 20 ≤ Real.log (Real.log x) :=
    ((le_max_left 20 _).trans (le_max_left _ _)).trans hLLbig
  have hLL_A : 4 * A + 10 ≤ Real.log (Real.log x) :=
    ((le_max_right 20 _).trans (le_max_left _ _)).trans hLLbig
  have hLL_mert : 100 * Real.exp 2 * (1 + B_mert) ≤ Real.log (Real.log x) :=
    (le_max_right _ _).trans hLLbig
  have hLLpos : 0 < Real.log (Real.log x) := by linarith
  have hLogX_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLogX_ge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log hLogX_pos] at this
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hZ0_pos : 0 < z0Param x := by linarith
  let z' : ℕ := Nat.ceil (z0Param x) - 1
  have hz'_ge3 : 3 ≤ z' := by
    have h4 : 4 ≤ Nat.ceil (z0Param x) := Nat.le_ceil _ |>.trans' hZ0_4 |> fun h => by
      exact_mod_cast h
    omega
  have hz'_le_z0 : (z' : ℝ) ≤ z0Param x := by
    have hceil_lt : (Nat.ceil (z0Param x) : ℝ) < z0Param x + 1 := Nat.ceil_lt_add_one hZ0_pos.le
    have h1 : 1 ≤ Nat.ceil (z0Param x) := by omega
    have hcast : (z' : ℝ) = (Nat.ceil (z0Param x) : ℝ) - 1 := by
      dsimp only [z']; rw [Nat.cast_sub h1, Nat.cast_one]
    linarith
  let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
  let K : ℕ := 2 * m + 1
  let lamP : ℕ → ℝ := brunWeight (z' : ℝ) (2 * m)
  let lamM : ℕ → ℝ := brunWeight (z' : ℝ) K
  have hK_le : (K : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
    have hmLe : (m : ℝ) ≤ (Real.log (Real.log x)) ^ 2 / 4 := Nat.floor_le (by positivity)
    dsimp only [K]; push_cast; nlinarith [hmLe, hLL20]
  have hK_ge : (Real.log (Real.log x)) ^ 2 / 3 ≤ (K : ℝ) := by
    have hmGt : (Real.log (Real.log x)) ^ 2 / 4 - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (Real.log x)) ^ 2 / 4)]
    dsimp only [K]; push_cast; nlinarith [hmGt, hLL20]
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega

  have hsupp_r : ∀ r : ℕ, (r : ℝ) ≤ (Real.log (Real.log x)) ^ 2 →
      ∀ d : ℕ, brunWeight (z' : ℝ) r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x := by
    intro r hr d hd
    dsimp only [brunWeight] at hd
    split_ifs at hd with hcond
    · rcases hcond with ⟨hsq, hsm, hcard⟩
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hz => by subst hz; simp at hd
      refine ⟨hd1, ?_⟩
      have hdLe_nat : d ≤ z' ^ r := by
        calc
          d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ ≤ ∏ _p ∈ d.primeFactors, z' :=
            Finset.prod_le_prod fun p hp => by exact_mod_cast hsm p hp
          _ = z' ^ d.primeFactors.card := by simp
          _ ≤ z' ^ r := Nat.pow_le_pow_right (by omega) hcard
      have hdLe : (d : ℝ) ≤ (z' : ℝ) ^ r := by exact_mod_cast hdLe_nat
      calc
        (d : ℝ) ≤ (z' : ℝ) ^ r := hdLe
        _ ≤ (z0Param x) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hz'_le_z0 r
        _ = x ^ ((r : ℝ) / (Real.log (Real.log x)) ^ 3) := by
            unfold z0Param
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
            congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / Real.log (Real.log x)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            rw [div_le_div_iff₀ (pow_pos hLLpos 3) hLLpos]
            nlinarith [hr, pow_two (Real.log (Real.log x)), pow_succ (Real.log (Real.log x)) 2]
    · exact absurd rfl hd

  have habs_r : ∀ r d : ℕ, |brunWeight (z' : ℝ) r d| ≤ 1 := by
    intro r d; dsimp only [brunWeight]
    split_ifs with hcond
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hcond.1]
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    · norm_num

  have hdiff_eq (d : ℕ) :
      lamP d - lamM d =
      if Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (z' : ℝ)) ∧ d.primeFactors.card = K then 1 else 0 := by
    dsimp only [lamP, lamM, brunWeight]
    have hite_t : ∀ (P : Prop) [Decidable P] (a b : ℝ), P → (if P then a else b) = a :=
      fun _ _ _ _ h => by split_ifs; rfl
    have hite_f : ∀ (P : Prop) [Decidable P] (a b : ℝ), ¬ P → (if P then a else b) = b :=
      fun _ _ _ _ h => by split_ifs; rfl
    by_cases h1 : Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (z' : ℝ)
    · by_cases h2 : d.primeFactors.card ≤ 2 * m
      · have h3 : d.primeFactors.card ≤ K := by dsimp only [K]; omega
        have h4 : d.primeFactors.card ≠ K := by dsimp only [K]; omega
        rw [hite_t _ _ _ ⟨h1.1, h1.2, h2⟩, hite_t _ _ _ ⟨h1.1, h1.2, h3⟩,
          hite_f _ _ _ (fun h => h4 h.2.2), sub_self]
      · by_cases h3 : d.primeFactors.card = K
        · have h3le : d.primeFactors.card ≤ K := h3.le
          rw [hite_f _ _ _ (fun h => h2 h.2.2), hite_t _ _ _ ⟨h1.1, h1.2, h3le⟩,
            hite_t _ _ _ ⟨h1.1, h1.2, h3⟩, zero_sub,
            ArithmeticFunction.moebius_apply_of_squarefree h1.1]
          have hcard_eq : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
            rw [ArithmeticFunction.cardFactors_apply]
            change d.primeFactorsList.length = d.primeFactorsList.toFinset.card
            exact (List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList h1.1.ne_zero).mp h1.1)).symm
          rw [hcard_eq, h3]; dsimp only [K]
          rw [Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ, pow_mul]; norm_num
        · have h3not : ¬ d.primeFactors.card ≤ K := by dsimp only [K] at *; omega
          rw [hite_f _ _ _ (fun h => h2 h.2.2), hite_f _ _ _ (fun h => h3not h.2.2),
            hite_f _ _ _ (fun h => h3 h.2.2), sub_zero]
    · rw [hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩), hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩),
        hite_f _ _ _ (fun h => h1 ⟨h.1, h.2.1⟩), sub_zero]
  refine ⟨lamP, lamM, hsupp_r (2 * m) (by dsimp only [K] at hK_le; push_cast at hK_le ⊢; linarith),
    hsupp_r K hK_le, fun d => ⟨habs_r (2 * m) d, habs_r K d⟩, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hdiff_eq]; split_ifs <;> norm_num
  · intro n hn hge
    exact (brunWeight_sieve_bounds (z' : ℝ) m hn).1 ((isRoughGe_iff_isRoughGt_pred hZ0_pos n).mp hge)
  · intro n hn hnge
    have hngt : ¬ IsRoughGt (z' : ℝ) n := fun h => hnge ((isRoughGe_iff_isRoughGt_pred hZ0_pos n).mpr h)
    exact (brunWeight_sieve_bounds (z' : ℝ) m hn).2 hngt
  ·
    let P : Finset ℕ := (Finset.Icc 2 z').filter Nat.Prime
    have hP_sum_le : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) ≤
        ∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) := by
      let Good := (Finset.Icc 1 ⌊y0Param x⌋₊).filter
        (fun d : ℕ => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ (z' : ℝ)) ∧ d.primeFactors.card = K)
      have hfilt : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ)) =
          ∑ d ∈ Good, (1 : ℝ) / (d : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun d _ => ?_
        rw [hdiff_eq]; split_ifs <;> simp
      rw [hfilt]
      have hmaps : ∀ d ∈ Good, d.primeFactors ∈ P.powersetCard K := by
        intro d hd
        obtain ⟨_, hsq, hsm, hcard⟩ := mem_filter.mp hd
        refine mem_powersetCard.mpr ⟨?_, hcard⟩
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle : p ≤ z' := by exact_mod_cast hsm p hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hle⟩, hpr⟩
      have hinj : Set.InjOn Nat.primeFactors (Good : Set ℕ) := by
        intro d₁ h₁ d₂ h₂ heq
        have hsq1 := (mem_filter.mp h₁).2.1
        have hsq2 := (mem_filter.mp h₂).2.1
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
      have hsub : Good.image Nat.primeFactors ⊆ P.powersetCard K := by
        intro E hE; obtain ⟨d, hd, rfl⟩ := mem_image.mp hE; exact hmaps d hd
      calc
        (∑ d ∈ Good, (1 : ℝ) / (d : ℝ))
          = ∑ d ∈ Good, ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) := by
              refine sum_congr rfl fun d hd => ?_
              have hsq := (mem_filter.mp hd).2.1
              have hprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
                rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
              rw [hprod, one_div, ← Finset.prod_inv_distrib]
              refine prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
        _ = ∑ E ∈ Good.image Nat.primeFactors, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) :=
              (Finset.sum_image (f := fun E : Finset ℕ => ∏ p ∈ E, (1 : ℝ) / (p : ℝ))
                (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => by positivity

    let S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => by positivity
    have hS_le : S ≤ Real.log (Real.log x) + B_mert := by
      have hM2 := (hMert z' hz'_ge3).2.1
      have hlog_z'_pos : 0 < Real.log (z' : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z' by omega))
      have hlog_z'_ge1 : 1 ≤ Real.log (z' : ℝ) := by
        have : Real.exp 1 ≤ (z' : ℝ) := by
          have h3 : (3 : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hz'_ge3
          linarith [Real.exp_one_lt_d9]
        rwa [← Real.exp_le_exp, Real.exp_log (by positivity : (0 : ℝ) < (z' : ℝ))]
      have hlog_z'_le : Real.log (z' : ℝ) ≤ Real.log x := by
        have hz0_le_x : z0Param x ≤ x := by
          unfold z0Param
          have h1 : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 := by
            rw [div_le_one (pow_pos hLLpos 3)]
            nlinarith [pow_two (Real.log (Real.log x)), pow_succ (Real.log (Real.log x)) 2]
          calc x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) h1
            _ = x := Real.rpow_one x
        exact Real.log_le_log (by exact_mod_cast (show 0 < z' by omega)) (hz'_le_z0.trans hz0_le_x)
      have hll_le : Real.log (Real.log (z' : ℝ)) ≤ Real.log (Real.log x) :=
        Real.log_le_log hlog_z'_pos hlog_z'_le
      have habs := abs_le.mp hM2
      have hS_mert : S - (Real.log (Real.log (z' : ℝ)) + M_mert) ≤ C_mert / Real.log (z' : ℝ) := by
        convert habs.2 using 3
        dsimp only [P]; ext p; simp
      have hCdiv : C_mert / Real.log (z' : ℝ) ≤ C_mert :=
        div_le_self hCmert_pos.le hlog_z'_ge1
      have hMle : M_mert ≤ |M_mert| := le_abs_self M_mert
      dsimp only [B_mert]
      linarith [hS_mert, hll_le, hCdiv, hMle]

    have hfac := factorial_mul_sum_powersetCard_prod_le P (fun p => (1 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) K
    have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
    have hcomb : (∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤
        (Real.exp 1 * S / (K : ℝ)) ^ K := by
      have h1 : (∑ E ∈ P.powersetCard K, ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤ S ^ K / (K.factorial : ℝ) :=
        (le_div_iff₀ hfact_pos).mpr (by linarith)
      have h2 : S ^ K / (K.factorial : ℝ) = (S / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hKposR.ne', hfact_pos.ne']
      calc
        _ ≤ S ^ K / (K.factorial : ℝ) := h1
        _ = (S / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := h2
        _ ≤ (S / (K : ℝ)) ^ K * Real.exp (K : ℝ) :=
            mul_le_mul_of_nonneg_left (pow_self_div_factorial_le_exp K) (by positivity)
        _ = (S / (K : ℝ)) ^ K * (Real.exp 1) ^ K := by
            rw [← Real.exp_nat_mul, mul_one]
        _ = (Real.exp 1 * S / (K : ℝ)) ^ K := by
            rw [← mul_pow]; congr 1; ring
    have hratio : Real.exp 1 * S / (K : ℝ) ≤ Real.exp (-1) := by
      have hS_small : S ≤ (1 + B_mert) * Real.log (Real.log x) := by
        have : B_mert ≤ B_mert * Real.log (Real.log x) := by
          have hB_nn : 0 ≤ B_mert := by dsimp only [B_mert]; positivity
          nlinarith
        linarith
      have hnum : Real.exp 1 * S ≤ Real.exp 1 * (1 + B_mert) * Real.log (Real.log x) := by
        have := mul_le_mul_of_nonneg_left hS_small (Real.exp_pos 1).le
        linarith
      rw [div_le_iff₀ hKposR]
      have h3 : Real.exp 1 * (1 + B_mert) * Real.log (Real.log x) ≤
          Real.exp (-1) * ((Real.log (Real.log x)) ^ 2 / 3) := by
        have hexp_eq : Real.exp 1 / Real.exp (-1) = Real.exp 2 := by
          rw [← Real.exp_sub]; norm_num
        have hstep : 3 * Real.exp 2 * (1 + B_mert) ≤ Real.log (Real.log x) := by
          have : 0 ≤ Real.exp 2 * (1 + B_mert) := by dsimp only [B_mert]; positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hstep hLLpos.le
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-1)).le
        have hsimpl : Real.exp (-1) * (3 * Real.exp 2 * (1 + B_mert) * Real.log (Real.log x)) =
            3 * (Real.exp 1 * (1 + B_mert) * Real.log (Real.log x)) := by
          have he : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          calc
            Real.exp (-1) * (3 * Real.exp 2 * (1 + B_mert) * Real.log (Real.log x))
              = 3 * ((Real.exp (-1) * Real.exp 2) * (1 + B_mert) * Real.log (Real.log x)) := by ring
            _ = 3 * (Real.exp 1 * (1 + B_mert) * Real.log (Real.log x)) := by rw [he]
        nlinarith [hmul2, hsimpl, sq (Real.log (Real.log x))]
      exact hnum.trans (h3.trans (mul_le_mul_of_nonneg_left hK_ge (Real.exp_pos (-1)).le))
    have hK_ge_A : A * Real.log (Real.log x) ≤ (K : ℝ) := by
      have hA_le : A ≤ Real.log (Real.log x) / 3 := by linarith [hLL_A]
      have h1 : A * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 / 3 := by
        calc
          A * Real.log (Real.log x)
            ≤ (Real.log (Real.log x) / 3) * Real.log (Real.log x) :=
              mul_le_mul_of_nonneg_right hA_le hLLpos.le
          _ = (Real.log (Real.log x)) ^ 2 / 3 := by ring
      exact h1.trans hK_ge
    calc
      (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, (lamP d - lamM d) / (d : ℝ))
        ≤ (Real.exp 1 * S / (K : ℝ)) ^ K := hP_sum_le.trans hcomb
      _ ≤ (Real.exp (-1)) ^ K := pow_le_pow_left₀ (by positivity) hratio K
      _ = Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(A * Real.log (Real.log x))) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (Real.log x) ^ A := by
          rw [Real.rpow_def_of_pos hLogX_pos, one_div, ← Real.exp_neg]
          congr 1; ring




def sqFullPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p


def sqFreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

lemma sqFullPart_mul_sqFreePart {n : ℕ} (hn : n ≠ 0) :
    sqFullPart n * sqFreePart n = n := by
  unfold sqFullPart sqFreePart
  have h1 : (∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p) =
      ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p ^ n.factorization p := by
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2, pow_one]
  rw [h1]
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [disjoint_left]
    intro p h₁ h₂
    have a1 := (mem_filter.mp h₁).2; have a2 := (mem_filter.mp h₂).2; omega
  have hunion : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ∪
      n.primeFactors.filter (fun p => n.factorization p = 1) = n.primeFactors := by
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hpos : 0 < n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      by_cases h1 : n.factorization p = 1
      · right; exact ⟨hp, h1⟩
      · left; exact ⟨hp, by omega⟩
  rw [← prod_union hdisj, hunion]
  have hprod_self : ∀ m : ℕ, m ≠ 0 → ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1; simp
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpdvd : p ∣ m := Nat.minFac_dvd m
        let e := m.factorization p
        have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd hm hpdvd
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        let k := m / p ^ e
        have hkm : p ^ e * k = m := Nat.mul_div_cancel' hpe_dvd
        have hk0 : k ≠ 0 := fun h => hm (by rw [← hkm, h, mul_zero])
        have hndvd : ¬ p ∣ k := Nat.not_dvd_ordCompl hp hm
        have hcop : Nat.Coprime (p ^ e) k := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have hklt : k < m := by
          have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          nlinarith [hkm]
        have hpf : m.primeFactors = insert p k.primeFactors := by
          rw [← hkm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hk0,
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
          ext q; simp
        have hp_not_k : p ∉ k.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
        rw [hpf, Finset.prod_insert hp_not_k]
        have hrest : ∏ q ∈ k.primeFactors, q ^ m.factorization q =
            ∏ q ∈ k.primeFactors, q ^ k.factorization q := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp_not_k (h ▸ hq)
          have hfac : m.factorization q = k.factorization q := by
            rw [← hkm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hk0, Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
          rw [hfac]
        rw [hrest, ih k hklt hk0, hkm]
  exact hprod_self n hn

lemma coprime_sqFullPart_sqFreePart (n : ℕ) :
    Nat.Coprime (sqFullPart n) (sqFreePart n) := by
  unfold sqFullPart sqFreePart
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨hpf, hp2⟩ := mem_filter.mp hp
  obtain ⟨hqf, hq1⟩ := mem_filter.mp hq
  have hne : p ≠ q := fun h => by subst h; omega
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpf)
    (Nat.prime_of_mem_primeFactors hqf)).mpr hne).pow_left _

lemma squarefree_sqFreePart (n : ℕ) : Squarefree (sqFreePart n) := by
  unfold sqFreePart
  have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hps ih =>
      intro hT
      rw [prod_insert hps]
      have hp := hT p (mem_insert_self _ _)
      have hs : ∀ r ∈ s, r.Prime := fun r hr => hT r (mem_insert_of_mem hr)
      have hcop : Nat.Coprime p (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hp (hs r hr)).mpr fun h => hps (h ▸ hr)
      exact (Nat.squarefree_mul hcop).mpr ⟨(Nat.prime_iff.mp hp).irreducible.squarefree, ih hs⟩
  exact haux _ fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1



lemma exists_sq_dvd_sqFullPart (n : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ s ^ 2 ∣ sqFullPart n ∧ sqFullPart n ≤ s ^ 3 := by
  let S := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  let s : ℕ := ∏ p ∈ S, p ^ (n.factorization p / 2)
  have hs_pos : 1 ≤ s := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  refine ⟨s, hs_pos, ?_, ?_⟩
  · dsimp only [s, sqFullPart]
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [← pow_mul]
    exact pow_dvd_pow p (by have := (mem_filter.mp hp).2; omega)
  · dsimp only [s, sqFullPart]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp => ?_
    rw [← pow_mul]
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    exact Nat.pow_le_pow_right hpr.pos (by have := (mem_filter.mp hp).2; omega)



lemma norm_apWeightC_le_elem (a : ℤ) (q n : ℕ) :
    ‖apWeightC a q n‖ ≤
      (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ) := by
  unfold apWeightC apWeightR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 0 ≤ (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) := by
    split_ifs <;> positivity
  have h3 : (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) ≤
      (1 : ℝ) / (Nat.totient q : ℝ) := by split_ifs; exact le_rfl; positivity
  constructor <;> linarith



lemma card_pairs_mul_dvd_le {Q₁ Q₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (((dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m)).card : ℝ) ≤
      (m.divisors.card : ℝ) ^ 2 := by
  have hsub : (dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m) ⊆
      m.divisors ×ˢ m.divisors := by
    rintro ⟨q₁, q₂⟩ h
    have hdvd := (mem_filter.mp h).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right q₁ q₂).trans hdvd, by omega⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left q₂ q₁).trans hdvd, by omega⟩⟩
  have hcard : ((dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m)).card ≤
      m.divisors.card * m.divisors.card :=
    (card_le_card hsub).trans_eq (card_product _ _)
  rw [sq]
  exact_mod_cast hcard


lemma sum_shifted_divisors_pow_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) ≤
      2 * ((X + a.natAbs : ℕ) : ℝ) * (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ k) := by
  let M : ℕ := X + a.natAbs
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let S := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
  let S_pos := S.filter (fun n : ℕ => a < (n : ℤ))
  let S_neg := S.filter (fun n : ℕ => (n : ℤ) < a)
  have hunion : S = S_pos ∪ S_neg := by
    ext n; simp only [S, S_pos, S_neg, mem_union, mem_filter]
    have hne_iff : (n : ℤ) ≠ a ↔ a < (n : ℤ) ∨ (n : ℤ) < a := ne_iff_lt_or_gt.trans or_comm
    tauto
  have hdisj : Disjoint S_pos S_neg := by
    rw [disjoint_left]; intro n h₁ h₂
    have a1 := (mem_filter.mp h₁).2; have a2 := (mem_filter.mp h₂).2; omega
  have hbound_half : ∀ T : Finset ℕ, T ⊆ S →
      Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (T : Set ℕ) →
      (∑ n ∈ T, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) ≤
        (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
    intro T hTS hinj
    have hsub : T.image (fun n : ℕ => ((n : ℤ) - a).natAbs) ⊆ Finset.Icc 1 M := by
      intro m hm
      obtain ⟨n, hnT, rfl⟩ := mem_image.mp hm
      obtain ⟨hI, hne⟩ := mem_filter.mp (hTS hnT)
      obtain ⟨_, hnX⟩ := mem_Icc.mp hI
      refine mem_Icc.mpr ⟨by omega, ?_⟩
      dsimp only [M]; omega
    calc
      (∑ n ∈ T, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k))
        = ∑ m ∈ T.image (fun n : ℕ => ((n : ℤ) - a).natAbs), ((m.divisors.card : ℝ) ^ k) :=
          (Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ k)
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ k) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) k
      _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := sum_divisors_pow_le_log k hM1
  have hinj_pos : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S_pos : Set ℕ) := by
    intro x hx y hy h
    dsimp only at h
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; omega
  have hinj_neg : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (S_neg : Set ℕ) := by
    intro x hx y hy h
    dsimp only at h
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; omega
  have hsum_split : (∑ n ∈ S, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) =
      (∑ n ∈ S_pos, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) +
      (∑ n ∈ S_neg, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ k)) := by
    rw [hunion, sum_union hdisj]
  have h1 := hbound_half S_pos (filter_subset _ _) hinj_pos
  have h2 := hbound_half S_neg (filter_subset _ _) hinj_neg
  linarith


lemma sum_dyadic_pair_inv_totient_le {Q₁ Q₂ : ℝ} (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂) :
    (∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
      (2 * (Real.log (2 * Q₁) + 1) ^ 2) * (2 * (Real.log (2 * Q₂) + 1) ^ 2) := by
  have h1d (Q : ℝ) (hQ : 1 / 2 ≤ Q) :
      (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * (Real.log (2 * Q) + 1) ^ 2 := by
    have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have hsub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
      intro q hq
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hq
      exact mem_Icc.mpr ⟨by omega, hhi⟩
    have hlog_le : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Q) :=
      Real.log_le_log (by exact_mod_cast h2Q1) (Nat.floor_le (by positivity))
    calc
      (∑ q ∈ dyadicIoc Q, (1 : ℝ) / (Nat.totient q : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, 2 * (1 + Real.log (q : ℝ)) / (q : ℝ) := by
          refine sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
          have h := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
          rw [div_le_div_iff₀ hphipos hqpos]
          rw [div_le_iff₀ hphipos] at h
          linarith
      _ ≤ (2 * (1 + Real.log (2 * Q))) * ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (q : ℝ) := by
          rw [mul_sum]
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqhi⟩ := mem_Icc.mp hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hql : Real.log (q : ℝ) ≤ Real.log (2 * Q) :=
            Real.log_le_log hqpos ((Nat.cast_le.mpr hqhi).trans (Nat.floor_le (by positivity)))
          have hnum : 2 * (1 + Real.log (q : ℝ)) ≤ 2 * (1 + Real.log (2 * Q)) := by linarith
          have := div_le_div_of_nonneg_right hnum hqpos.le
          simpa only [mul_one_div] using this
      _ ≤ (2 * (1 + Real.log (2 * Q))) * (Real.log (2 * Q) + 1) := by
          have hH : (∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (1 : ℝ) / (q : ℝ)) ≤ Real.log (2 * Q) + 1 :=
            (harmonic_le_log_add_one h2Q1).trans (by linarith)
          exact mul_le_mul_of_nonneg_left hH (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Q)])
      _ = 2 * (Real.log (2 * Q) + 1) ^ 2 := by ring
  calc
    (∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ))
      ≤ ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂,
          ((1 : ℝ) / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (Nat.totient q₂ : ℝ)) := by
        refine sum_le_sum fun q₁ hq1 => sum_le_sum fun q₂ hq2 => ?_
        have h1 : 1 ≤ q₁ := by have := (mem_Ioc.mp hq1).1; omega
        have h2 : 1 ≤ q₂ := by have := (mem_Ioc.mp hq2).1; omega
        have hp1 : 0 < Nat.totient q₁ := Nat.totient_pos.mpr h1
        have hp2 : 0 < Nat.totient q₂ := Nat.totient_pos.mpr h2
        have hge : (Nat.totient q₁ : ℝ) * (Nat.totient q₂ : ℝ) ≤ (Nat.totient (q₁ * q₂) : ℝ) := by
          exact_mod_cast ExceptionalModuli.totient_mul_ge q₁ q₂
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) hge
    _ = (∑ q₁ ∈ dyadicIoc Q₁, (1 : ℝ) / (Nat.totient q₁ : ℝ)) *
        (∑ q₂ ∈ dyadicIoc Q₂, (1 : ℝ) / (Nat.totient q₂ : ℝ)) := by
        simp_rw [← mul_sum, ← sum_mul]
    _ ≤ (2 * (Real.log (2 * Q₁) + 1) ^ 2) * (2 * (Real.log (2 * Q₂) + 1) ^ 2) :=
        mul_le_mul (h1d Q₁ hQ₁) (h1d Q₂ hQ₂) (sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma ring_mul_assoc2 (a b c : ℝ) : (a * b) * (2 * a * c) = 2 * a ^ 2 * (b * c) := by ring
private lemma ring_two_mul_sq (a b : ℝ) : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
private lemma ring_two_sqrt_sq {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : (2 * Real.sqrt a * b) ^ 2 = 4 * a * b ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt ha]; ring
private lemma ring_mul_comm_four (a b c d : ℝ) : a * (b * (2 * c * d)) = a * (2 * b * c * d) := by ring
private lemma ring_mul_four_sqrt (a b c d : ℝ) : a * (2 * b / c * (2 * b * d)) = a * (4 * (b * b) * d / c) := by ring
private lemma comb_bad_set_final (c a b d : ℝ) : c * (a + b) + c * d = c * (a + (b + d)) := by ring
private lemma comb_bad_set_rhs (c a s t u v : ℝ) : c * (a + s * t * u) + c * (s * t * v) = c * (a + s * t * (u + v)) := by ring
private lemma comb_sqfull_final {c1 c2 A B : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hA : 0 ≤ A) (_hB : 0 ≤ B) :
    c1 * (A + 4 * B) + c2 * c1 * B ≤ (4 + c2) * c1 * (A + B) := by
  have hdiff : (4 + c2) * c1 * (A + B) - (c1 * (A + 4 * B) + c2 * c1 * B) = (3 + c2) * (c1 * A) := by ring
  have hnn : 0 ≤ (3 + c2) * (c1 * A) := mul_nonneg (by linarith) (mul_nonneg h1 hA)
  linarith

private lemma bad_set_phi_term_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {Q₁ Q₂ : ℝ} (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 X)
    (f : ℕ → ℂ) {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k)) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
    let Q2F := (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)
    (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ S, ‖f n‖) ≤
      C_f * (2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) *
        (2 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 * L ^ (2 ^ (2 * k)))) := by
  intro M L Q1F Q2F
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L := by dsimp only [L]; linarith [Real.log_le_log (by exact_mod_cast hX) hXM]
  have hqsum : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
      (2 * (Real.log (2 * Q₁) + 1) ^ 2) * (2 * (Real.log (2 * Q₂) + 1) ^ 2) := by
    refine (sum_le_sum fun q₁ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => by positivity).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sum_nonneg fun _ _ => by positivity).trans ?_
    exact sum_dyadic_pair_inv_totient_le hQ₁ hQ₂
  have hfsum : (∑ n ∈ S, ‖f n‖) ≤ C_f * (Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k))) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => (n.divisors.card : ℝ) ^ k)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
    have hL2k_nn : 0 ≤ L ^ (2 ^ (2 * k)) := pow_nonneg (by linarith) _
    have hsq : (∑ n ∈ S, ((n.divisors.card : ℝ) ^ k) ^ 2) ≤ (M : ℝ) * (L ^ (2 ^ (2 * k))) ^ 2 := by
      have heq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ k) ^ 2 = (n.divisors.card : ℝ) ^ (2 * k) := fun n => by
        rw [← pow_mul]; congr 1; ring
      simp_rw [heq]
      have hLpow : L ^ (2 ^ (2 * k)) ≤ (L ^ (2 ^ (2 * k))) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right hL2k_nn (one_le_pow₀ hL1)
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
        linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]
      calc
        (∑ n ∈ S, (n.divisors.card : ℝ) ^ (2 * k))
          ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (2 * k) :=
            sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _
        _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ (2 * k)) := sum_divisors_pow_le_log (2 * k) hX
        _ ≤ (M : ℝ) * L ^ (2 ^ (2 * k)) :=
            mul_le_mul hXM (pow_le_pow_left₀ hlogX_nn hlogX_le _) (pow_nonneg hlogX_nn _) (Nat.cast_nonneg _)
        _ ≤ (M : ℝ) * (L ^ (2 ^ (2 * k))) ^ 2 := mul_le_mul_of_nonneg_left hLpow (Nat.cast_nonneg _)
    have hcs : (∑ n ∈ S, (n.divisors.card : ℝ) ^ k) ≤
        Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k)) := by
      have hle2 : (∑ n ∈ S, (n.divisors.card : ℝ) ^ k) ^ 2 ≤
          (Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k))) ^ 2 := by
        have hr : (Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k))) ^ 2 =
            (S.card : ℝ) * ((M : ℝ) * (L ^ (2 ^ (2 * k))) ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
        rw [hr]
        exact h1.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      exact (Real.le_sqrt_of_sq_le hle2).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hL2k_nn))
    calc
      (∑ n ∈ S, ‖f n‖) ≤ ∑ n ∈ S, C_f * ((n.divisors.card : ℝ) ^ k) := sum_le_sum hf
      _ = C_f * ∑ n ∈ S, ((n.divisors.card : ℝ) ^ k) := (mul_sum _ _ _).symm
      _ ≤ C_f * (Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k))) :=
          mul_le_mul_of_nonneg_left hcs hCf
  have hmul_nn : (0 : ℝ) ≤ (2 * (Real.log (2 * Q₁) + 1) ^ 2) * (2 * (Real.log (2 * Q₂) + 1) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
  calc
    (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ S, ‖f n‖)
      ≤ ((2 * (Real.log (2 * Q₁) + 1) ^ 2) * (2 * (Real.log (2 * Q₂) + 1) ^ 2)) *
          (C_f * (Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (2 * k)))) :=
        mul_le_mul hqsum hfsum (sum_nonneg fun _ _ => norm_nonneg _) hmul_nn
    _ = C_f * (2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) *
          (2 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 * L ^ (2 ^ (2 * k)))) := by
        have h : ∀ (x y z w u v : ℝ), (2 * x * (2 * y)) * (z * (w * u * v)) = z * (2 * w * u * (2 * x * y * v)) :=
          fun _ _ _ _ _ _ => by ring
        exact h _ _ _ _ _ _


private lemma sqrt_sum_divisors_sq_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {S : Finset ℕ} (hS : S ⊆ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
    {L : ℝ} (hL1 : 1 ≤ L) (hlogM : Real.log ((X + a.natAbs : ℕ) : ℝ) + 1 ≤ L) :
    Real.sqrt (∑ n ∈ S, (((n.divisors.card : ℝ) ^ k) *
        ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) ^ 2) ≤
      2 * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) := by
  let M : ℕ := X + a.natAbs
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L :=
    (by linarith [Real.log_le_log (by exact_mod_cast hX) hXM] :
      Real.log (X : ℝ) + 1 ≤ Real.log (M : ℝ) + 1).trans hlogM
  let I_ne := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a)
  let g (n : ℕ) : ℝ := ((n.divisors.card : ℝ) ^ k) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq I_ne
    (fun n => (n.divisors.card : ℝ) ^ (2 * k))
    (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)
  have hA : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2) ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) := by
    have heq : ∀ n : ℕ, ((n.divisors.card : ℝ) ^ (2 * k)) ^ 2 = (n.divisors.card : ℝ) ^ (4 * k) := fun n => by
      rw [← pow_mul]; congr 1; ring
    simp_rw [heq]
    calc
      (∑ n ∈ I_ne, (n.divisors.card : ℝ) ^ (4 * k))
        ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ (4 * k) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _
      _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ (4 * k)) := sum_divisors_pow_le_log (4 * k) hX
      _ ≤ (M : ℝ) * L ^ (2 ^ (4 * k)) :=
          mul_le_mul hXM (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))])
            hlogX_le _) (pow_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]) _)
            (Nat.cast_nonneg _)
  have hB : (∑ n ∈ I_ne, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2) ≤
      2 * (M : ℝ) * L ^ (2 ^ 8) := by
    have heq : ∀ n : ℕ, ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) ^ 2 =
        (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 8 := fun n => by rw [← pow_mul]
    simp_rw [heq]
    refine (sum_shifted_divisors_pow_le 8 a hX).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]) hlogM _)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg M))
  have hsq_g : (∑ n ∈ S, g n ^ 2) ≤ ∑ n ∈ I_ne,
      ((n.divisors.card : ℝ) ^ (2 * k)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4) := by
    refine (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans_eq ?_
    refine sum_congr rfl fun n _ => by
      dsimp only [g]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  let Le : ℝ := L ^ (2 ^ (4 * k) + 2 ^ 8)
  have hLe_nn : 0 ≤ Le := pow_nonneg (by linarith) _
  have hLe_ge1 : 1 ≤ Le := one_le_pow₀ hL1
  have hLpow : Le ≤ Le ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hLe_nn hLe_ge1
  have hprod_le : (∑ n ∈ I_ne, ((n.divisors.card : ℝ) ^ (2 * k)) *
      ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 4)) ^ 2 ≤ (2 * (M : ℝ) * Le) ^ 2 := by
    have h_eq1 : ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) =
        2 * (M : ℝ) ^ 2 * Le := by
      rw [ring_mul_assoc2, ← pow_add]
    have h_eq2 : (2 * (M : ℝ) * Le) ^ 2 = 4 * (M : ℝ) ^ 2 * Le ^ 2 := ring_two_mul_sq _ _
    have h4M2_nn : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    calc
      _ ≤ ((M : ℝ) * L ^ (2 ^ (4 * k))) * (2 * (M : ℝ) * L ^ (2 ^ 8)) :=
          h2.trans (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by linarith) _)))
      _ = 2 * (M : ℝ) ^ 2 * Le := h_eq1
      _ ≤ 4 * (M : ℝ) ^ 2 * Le := by
          have hnn : 0 ≤ (M : ℝ) ^ 2 * Le := mul_nonneg (sq_nonneg _) hLe_nn
          linarith
      _ ≤ 4 * (M : ℝ) ^ 2 * Le ^ 2 := mul_le_mul_of_nonneg_left hLpow h4M2_nn
      _ = (2 * (M : ℝ) * Le) ^ 2 := h_eq2.symm
  have h2M_nn : (0 : ℝ) ≤ 2 * (M : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg M)
  have h4M_nn : (0 : ℝ) ≤ 4 * (M : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg M)
  have hcs2 : (∑ n ∈ S, g n ^ 2) ≤ 2 * (M : ℝ) * Le :=
    hsq_g.trans ((Real.le_sqrt_of_sq_le hprod_le).trans_eq (Real.sqrt_sq (mul_nonneg h2M_nn hLe_nn)))
  have hle1 : ∑ n ∈ S, g n ^ 2 ≤ (2 * Real.sqrt (M : ℝ) * Le) ^ 2 := by
    rw [ring_two_sqrt_sq (Nat.cast_nonneg M) Le]
    have h24 : 2 * (M : ℝ) * Le ≤ 4 * (M : ℝ) * Le := by
      have hnn : 0 ≤ (M : ℝ) * Le := mul_nonneg (Nat.cast_nonneg M) hLe_nn
      linarith
    exact hcs2.trans (h24.trans (mul_le_mul_of_nonneg_left hLpow h4M_nn))
  have h2sM_nn : (0 : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq (mul_nonneg h2sM_nn hLe_nn))




theorem sum_apWeightC_bad_set_le (k : ℕ) (a : ℤ) {X : ℕ} (hX : 1 ≤ X)
    {Q₁ Q₂ : ℝ} (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 X)
    (f : ℕ → ℂ) {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k)) :
    let M : ℕ := X + a.natAbs
    let L : ℝ := Real.log (M : ℝ) + 1
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ S, f n * apWeightC a (q₁ * q₂) n‖) ≤
      C_f * ((((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) +
        2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) *
          (L ^ (2 ^ (4 * k) + 2 ^ 8) +
           2 * (Real.log (2 * Q₁) + 1) ^ 2 * (Real.log (2 * Q₂) + 1) ^ 2 * L ^ (2 ^ (2 * k)))) := by
  intro M L
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have hL1 : 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ L := by
    dsimp only [L]
    linarith [Real.log_le_log (by exact_mod_cast hX) hXM]
  let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
  let Q2F := (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)

  have hsplit :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ‖∑ n ∈ S, f n * apWeightC a (q₁ * q₂) n‖) ≤
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ S, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ S, ‖f n‖) := by
    have heach (q₁ q₂ : ℕ) :
        ‖∑ n ∈ S, f n * apWeightC a (q₁ * q₂) n‖ ≤
        (∑ n ∈ S, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ S, ‖f n‖) := by
      calc
        ‖∑ n ∈ S, f n * apWeightC a (q₁ * q₂) n‖
          ≤ ∑ n ∈ S, ‖f n * apWeightC a (q₁ * q₂) n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ S, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * ‖f n‖) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul]
            have hle := mul_le_mul_of_nonneg_left (norm_apWeightC_le_elem a (q₁ * q₂) n) (norm_nonneg (f n))
            split_ifs at hle ⊢ <;> linarith
        _ = _ := by rw [sum_add_distrib, mul_sum]
    calc
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ‖∑ n ∈ S, f n * apWeightC a (q₁ * q₂) n‖)
        ≤ ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F,
            ((∑ n ∈ S, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ S, ‖f n‖)) :=
          sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => heach q₁ q₂
      _ = _ := by simp only [sum_add_distrib, ← sum_mul]

  have hcong :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ S, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
      C_f * (((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) +
        2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) := by
    have hswap :
        (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, ∑ n ∈ S, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
        ∑ n ∈ S, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 := by
      calc
        _ = ∑ q₁ ∈ Q1F, ∑ n ∈ S, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 :=
            sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hswap, ← sum_filter_add_sum_filter_not S (fun n : ℕ => (n : ℤ) = a)]

    have hna :
        (∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) = a),
          ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
        C_f * (((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) := by
      have hcard_q (Q : ℝ) (hQ : 1 / 2 ≤ Q) : ((dyadicIoc Q).card : ℝ) ≤ 2 * Q := by
        have hle : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by
          unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
        exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
      have hsub_sing : S.filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := by
        intro n hn; rw [mem_singleton]; have := (mem_filter.mp hn).2; omega
      by_cases hmem : a.natAbs ∈ S.filter (fun n : ℕ => (n : ℤ) = a)
      · have heq_s : S.filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} :=
          Subset.antisymm hsub_sing (singleton_subset_iff.mpr hmem)
        rw [heq_s, sum_singleton]
        have hfn := hf a.natAbs (mem_filter.mp hmem).1
        calc
          (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((a.natAbs : ℤ) - a) then ‖f a.natAbs‖ else 0)
            ≤ ∑ _q₁ ∈ Q1F, ∑ _q₂ ∈ Q2F, ‖f a.natAbs‖ :=
              sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]
          _ = (Q1F.card : ℝ) * (Q2F.card : ℝ) * ‖f a.natAbs‖ := by
              simp only [sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * Q₁) * (2 * Q₂) * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k)) := by
              have hq1_le : (Q1F.card : ℝ) ≤ 2 * Q₁ :=
                (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₁ hQ₁)
              have hq2_le : (Q2F.card : ℝ) ≤ 2 * Q₂ :=
                (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₂ hQ₂)
              exact mul_le_mul (mul_le_mul hq1_le hq2_le (Nat.cast_nonneg _) (by positivity))
                hfn (norm_nonneg _) (by positivity)
          _ = C_f * (((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) := by ring
      · have hemp : S.filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro n hn; exact hmem (mem_singleton.mp (hsub_sing hn) ▸ hn)
        rw [hemp, sum_empty]; positivity

    let S_ne := S.filter (fun n : ℕ => (n : ℤ) ≠ a)
    have hne :
        (∑ n ∈ S_ne, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F,
            if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
        C_f * (2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) := by
      have hterm_le : ∀ n ∈ S_ne,
          (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
          C_f * (((n.divisors.card : ℝ) ^ k) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)) := by
        intro n hn
        obtain ⟨hnS, hne_a⟩ := mem_filter.mp hn
        let m : ℕ := ((n : ℤ) - a).natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hdvd_iff (q₁ q₂ : ℕ) : (((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ↔ q₁ * q₂ ∣ m := Int.natCast_dvd
        calc
          (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0)
            ≤ ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, if q₁ * q₂ ∣ m then ‖f n‖ else 0 := by
              have h1 : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
                  ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if q₁ * q₂ ∣ m then ‖f n‖ else 0 :=
                sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [hdvd_iff]
              rw [h1]
              refine (sum_le_sum fun q₁ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun _ _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]).trans ?_
              exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
                sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
          _ = (((dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m)).card : ℝ) * ‖f n‖ := by
              rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
          _ ≤ ((m.divisors.card : ℝ) ^ 2) * (C_f * ((n.divisors.card : ℝ) ^ k)) :=
              mul_le_mul (card_pairs_mul_dvd_le hm1) (hf n hnS) (norm_nonneg _) (by positivity)
          _ = C_f * (((n.divisors.card : ℝ) ^ k) * ((m.divisors.card : ℝ) ^ 2)) := by ring

      let g (n : ℕ) : ℝ := ((n.divisors.card : ℝ) ^ k) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)
      have hcs1 : (∑ n ∈ S_ne, g n) ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ n ∈ S_ne, g n ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_ne (fun _ => (1 : ℝ)) g
        simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
        have hcard_le : (S_ne.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_filter_le S _
        have hsq_le : (∑ n ∈ S_ne, g n) ^ 2 ≤ (S.card : ℝ) * (∑ n ∈ S_ne, g n ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_right hcard_le (sum_nonneg fun _ _ => sq_nonneg _))
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact Real.le_sqrt_of_sq_le hsq_le
      have hsqrt_cs2 : Real.sqrt (∑ n ∈ S_ne, g n ^ 2) ≤ 2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8) :=
        sqrt_sum_divisors_sq_le k a hX (fun n hn => by
          obtain ⟨hnS, hnea⟩ := mem_filter.mp hn; exact mem_filter.mpr ⟨hS hnS, hnea⟩) hL1 le_rfl
      calc
        (∑ n ∈ S_ne, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0)
          ≤ ∑ n ∈ S_ne, C_f * g n := sum_le_sum hterm_le
        _ = C_f * ∑ n ∈ S_ne, g n := (mul_sum _ _ _).symm
        _ ≤ C_f * (Real.sqrt (S.card : ℝ) * Real.sqrt (∑ n ∈ S_ne, g n ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs1 hCf
        _ ≤ C_f * (Real.sqrt (S.card : ℝ) * (2 * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_cs2 (Real.sqrt_nonneg _)) hCf
        _ = C_f * (2 * Real.sqrt (S.card : ℝ) * Real.sqrt (M : ℝ) * L ^ (2 ^ (4 * k) + 2 ^ 8)) :=
            ring_mul_comm_four _ _ _ _
    exact (add_le_add hna hne).trans_eq (mul_add _ _ _).symm

  have hphi_term := bad_set_phi_term_le k a hX hQ₁ hQ₂ S hS f hCf hf
  exact hsplit.trans ((add_le_add hcong hphi_term).trans_eq (comb_bad_set_rhs _ _ _ _ _ _))



lemma card_shifted_has_large_sq_dvd_le (a : ℤ) {X L : ℕ} (hX : 1 ≤ X) (hL : 1 ≤ L) :
    (((Finset.Icc 1 X).filter (fun n : ℕ =>
        (n : ℤ) ≠ a ∧ ∃ s ∈ Finset.Icc L (X + a.natAbs), s ^ 2 ∣ ((n : ℤ) - a).natAbs)).card : ℝ) ≤
      4 * ((X + a.natAbs : ℕ) : ℝ) / (L : ℝ) := by
  let M : ℕ := X + a.natAbs
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let T := (Finset.Icc 1 X).filter (fun n : ℕ =>
    (n : ℤ) ≠ a ∧ ∃ s ∈ Finset.Icc L M, s ^ 2 ∣ ((n : ℤ) - a).natAbs)
  have hcover : T ⊆ (Finset.Icc L M).biUnion (fun s =>
      (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ s ^ 2 ∣ ((n : ℤ) - a).natAbs)) := by
    intro n hn
    obtain ⟨hI, hne, s, hs, hdvd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hI, hne, hdvd⟩⟩
  have hcard_s (s : ℕ) (hs : 1 ≤ s) :
      (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ s ^ 2 ∣ ((n : ℤ) - a).natAbs)).card : ℝ) ≤
      2 * (M : ℝ) / (s : ℝ) ^ 2 := by
    let Fs := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ s ^ 2 ∣ ((n : ℤ) - a).natAbs)
    let Fpos := Fs.filter (fun n : ℕ => a < (n : ℤ))
    let Fneg := Fs.filter (fun n : ℕ => (n : ℤ) < a)
    have hunion : Fs = Fpos ∪ Fneg := by
      ext n; simp only [Fs, Fpos, Fneg, mem_union, mem_filter]
      have hne_iff : (n : ℤ) ≠ a ↔ a < (n : ℤ) ∨ (n : ℤ) < a := ne_iff_lt_or_gt.trans or_comm
      tauto
    have hhalf (U : Finset ℕ) (hU : U ⊆ Fs)
        (hinj : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs) (U : Set ℕ)) :
        U.card ≤ M / s ^ 2 := by
      have hmaps : U.image (fun n : ℕ => ((n : ℤ) - a).natAbs / s ^ 2) ⊆ Finset.Icc 1 (M / s ^ 2) := by
        intro k hk
        obtain ⟨n, hnU, rfl⟩ := mem_image.mp hk
        obtain ⟨hI, hne, hdvd⟩ := mem_filter.mp (hU hnU)
        have hm1 : 1 ≤ ((n : ℤ) - a).natAbs := by omega
        have hmM : ((n : ℤ) - a).natAbs ≤ M := by
          have := (mem_Icc.mp hI).2; dsimp only [M]; omega
        refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmM⟩
        have hpos_div : 0 < ((n : ℤ) - a).natAbs / s ^ 2 :=
          Nat.div_pos (Nat.le_of_dvd hm1 hdvd) (pow_pos hs 2)
        omega
      have hinj2 : Set.InjOn (fun n : ℕ => ((n : ℤ) - a).natAbs / s ^ 2) (U : Set ℕ) := by
        intro x hx y hy h
        apply hinj hx hy
        dsimp only at h ⊢
        have hx_d := (mem_filter.mp (hU hx)).2.2
        have hy_d := (mem_filter.mp (hU hy)).2.2
        rw [← Nat.mul_div_cancel' hx_d, ← Nat.mul_div_cancel' hy_d, h]
      rw [← card_image_of_injOn hinj2]
      exact (card_le_card hmaps).trans_eq (by simp)
    have hcard_nat : Fs.card ≤ 2 * (M / s ^ 2) := by
      have h1 := hhalf Fpos (filter_subset _ _) (fun x hx y hy h => by
        dsimp only at h; have a1 := (mem_filter.mp hx).2; have a2 := (mem_filter.mp hy).2; omega)
      have h2 := hhalf Fneg (filter_subset _ _) (fun x hx y hy h => by
        dsimp only at h; have a1 := (mem_filter.mp hx).2; have a2 := (mem_filter.mp hy).2; omega)
      calc Fs.card = (Fpos ∪ Fneg).card := by rw [hunion]
        _ ≤ Fpos.card + Fneg.card := card_union_le _ _
        _ ≤ 2 * (M / s ^ 2) := by omega
    have hdiv_le : ((M / s ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (s : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self M (s ^ 2)
    calc (Fs.card : ℝ) ≤ (2 * (M / s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ 2 * ((M : ℝ) / (s : ℝ) ^ 2) := by linarith
      _ = 2 * (M : ℝ) / (s : ℝ) ^ 2 := by ring
  by_cases hLM : L ≤ M
  · calc
      (T.card : ℝ)
        ≤ (((Finset.Icc L M).biUnion (fun s =>
            (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ s ^ 2 ∣ ((n : ℤ) - a).natAbs))).card : ℝ) := by
          exact_mod_cast card_le_card hcover
      _ ≤ ∑ s ∈ Finset.Icc L M,
            (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a ∧ s ^ 2 ∣ ((n : ℤ) - a).natAbs)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ s ∈ Finset.Icc L M, (2 * (M : ℝ) / (s : ℝ) ^ 2) :=
          sum_le_sum fun s hs => hcard_s s (by have := (mem_Icc.mp hs).1; omega)
      _ = 2 * (M : ℝ) * ∑ s ∈ Finset.Icc L M, (1 : ℝ) / (s : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
      _ ≤ 2 * (M : ℝ) * (2 / (L : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hL hLM) (by positivity)
      _ = 4 * (M : ℝ) / (L : ℝ) := by ring
  · have hemp : Finset.Icc L M = ∅ := by ext s; simp only [mem_Icc, notMem_empty, iff_false]; omega
    have hT0 : T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn; obtain ⟨_, _, s, hs, _⟩ := mem_filter.mp hn; rw [hemp] at hs; exact notMem_empty s hs
    change (T.card : ℝ) ≤ _
    rw [hT0, card_empty, Nat.cast_zero]; positivity



lemma sum_dyadic_pair_inv_totient_sqFull_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q₁ Q₂ : ℝ} {L : ℕ}, 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 ≤ L →
      (∑ q₁ ∈ dyadicIoc Q₁,
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
          (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
        C * (Real.log (4 * Q₁ * Q₂) + 1) ^ 4 / Real.sqrt (L : ℝ) := by
  obtain ⟨C_d, hC_d, hdiv_rpow⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 2 (ε := (1 : ℝ) / 4) (by norm_num)
  refine ⟨64 * C_d, by positivity, ?_⟩
  intro Q₁ Q₂ L hQ₁ hQ₂ hL
  let Qmax : ℕ := ⌊4 * Q₁ * Q₂⌋₊
  have hQmax1 : 1 ≤ Qmax := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
  have hlogQ_le : Real.log (Qmax : ℝ) ≤ Real.log (4 * Q₁ * Q₂) :=
    Real.log_le_log (by exact_mod_cast hQmax1) (Nat.floor_le (by positivity))
  have hLog1 : 1 ≤ Real.log (4 * Q₁ * Q₂) + 1 := by
    linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 4 * Q₁ * Q₂)]

  let Pairs := (dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => L ^ 3 ≤ sqFullPart (qr.1 * qr.2))
  let GoodQ := (Finset.Icc 1 Qmax).filter (fun q => L ^ 3 ≤ sqFullPart q)
  have hmaps : ∀ qr ∈ Pairs, qr.1 * qr.2 ∈ GoodQ := by
    rintro ⟨q₁, q₂⟩ h
    obtain ⟨hprod, hsq⟩ := mem_filter.mp h
    obtain ⟨hq1, hq2⟩ := mem_product.mp hprod
    obtain ⟨hq1lo, hq1hi⟩ := mem_Ioc.mp hq1
    obtain ⟨hq2lo, hq2hi⟩ := mem_Ioc.mp hq2
    have h1 : (q₁ : ℝ) ≤ 2 * Q₁ := (Nat.cast_le.mpr hq1hi).trans (Nat.floor_le (by positivity))
    have h2 : (q₂ : ℝ) ≤ 2 * Q₂ := (Nat.cast_le.mpr hq2hi).trans (Nat.floor_le (by positivity))
    have hle_max : q₁ * q₂ ≤ Qmax := Nat.le_floor (by rw [Nat.cast_mul]; nlinarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hle_max⟩, hsq⟩
  have hfib_card : ∀ q ∈ GoodQ,
      ((Pairs.filter (fun qr => qr.1 * qr.2 = q)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    intro q hq
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hq).1).1; omega
    have hinj : Set.InjOn Prod.fst ((Pairs.filter (fun qr => qr.1 * qr.2 = q)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
      dsimp only at ha; subst ha
      have e1 := (mem_filter.mp h₁).2; have e2 := (mem_filter.mp h₂).2
      have ha0 : a₁ ≠ 0 := fun hz => by rw [hz, zero_mul] at e1; exact hq0 e1.symm
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (e1.trans e2.symm))
    have hsub : (Pairs.filter (fun qr => qr.1 * qr.2 = q)).image Prod.fst ⊆ q.divisors := by
      intro d hd; obtain ⟨⟨a₁, b₁⟩, hmem, rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨⟨b₁, (mem_filter.mp hmem).2.symm⟩, hq0⟩
    rw [← card_image_of_injOn hinj]
    exact_mod_cast card_le_card hsub
  have hstep1 :
      (∑ q₁ ∈ dyadicIoc Q₁,
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
          (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
      ∑ q ∈ GoodQ, (q.divisors.card : ℝ) / (Nat.totient q : ℝ) := by
    have hpair_eq :
        (∑ q₁ ∈ dyadicIoc Q₁,
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
            (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) =
        ∑ qr ∈ Pairs, (1 : ℝ) / (Nat.totient (qr.1 * qr.2) : ℝ) := by
      dsimp only [Pairs]
      rw [Finset.sum_filter, Finset.sum_product]
      refine sum_congr rfl fun q₁ _ => Finset.sum_filter _ _
    rw [hpair_eq, ← sum_fiberwise_of_maps_to hmaps (f := fun qr : ℕ × ℕ => (1 : ℝ) / (Nat.totient (qr.1 * qr.2) : ℝ))]
    refine sum_le_sum fun q hq => ?_
    have hconst : ∀ qr ∈ Pairs.filter (fun qr => qr.1 * qr.2 = q),
        (1 : ℝ) / (Nat.totient (qr.1 * qr.2) : ℝ) = (1 : ℝ) / (Nat.totient q : ℝ) := by
      intro qr hqr; rw [(mem_filter.mp hqr).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    calc
      ((Pairs.filter (fun qr => qr.1 * qr.2 = q)).card : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ))
        ≤ (q.divisors.card : ℝ) * ((1 : ℝ) / (Nat.totient q : ℝ)) :=
          mul_le_mul_of_nonneg_right (hfib_card q hq) (by positivity)
      _ = (q.divisors.card : ℝ) / (Nat.totient q : ℝ) := by ring

  have hcover : GoodQ ⊆ ((Finset.Icc L Qmax) ×ˢ (Finset.Icc 1 Qmax)).image (fun sm => sm.1 ^ 2 * sm.2) := by
    intro q hq
    obtain ⟨hqI, hsq⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqmax⟩ := mem_Icc.mp hqI
    obtain ⟨s, hs1, hs2dvd, hsqle⟩ := exists_sq_dvd_sqFullPart q
    have hLs : L ≤ s := by
      by_contra hlt; push Not at hlt
      have : s ^ 3 < L ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    have hs2_dvd_q : s ^ 2 ∣ q := hs2dvd.trans ⟨sqFreePart q, (sqFullPart_mul_sqFreePart (by omega)).symm⟩
    have hs_le_max : s ≤ Qmax := (Nat.le_self_pow (by norm_num : 2 ≠ 0) s).trans
      ((Nat.le_of_dvd hq1 hs2_dvd_q).trans hqmax)
    let m := q / s ^ 2
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hq1 hs2_dvd_q) (pow_pos hs1 2)
    have hmmax : m ≤ Qmax := (Nat.div_le_self q (s ^ 2)).trans hqmax
    exact mem_image.mpr ⟨(s, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hLs, hs_le_max⟩, mem_Icc.mpr ⟨hm1, hmmax⟩⟩,
      Nat.mul_div_cancel' hs2_dvd_q⟩
  have hstep2 :
      (∑ q ∈ GoodQ, (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤
      (∑ s ∈ Finset.Icc L Qmax, ((s.divisors.card : ℝ) ^ 2) * (2 * (1 + Real.log ((s ^ 2 : ℕ) : ℝ)) / (s : ℝ) ^ 2)) *
      (∑ m ∈ Finset.Icc 1 Qmax, (m.divisors.card : ℝ) * (2 * (1 + Real.log (m : ℝ)) / (m : ℝ))) := by
    calc
      (∑ q ∈ GoodQ, (q.divisors.card : ℝ) / (Nat.totient q : ℝ))
        ≤ ∑ q ∈ ((Finset.Icc L Qmax) ×ˢ (Finset.Icc 1 Qmax)).image (fun sm => sm.1 ^ 2 * sm.2),
            (q.divisors.card : ℝ) / (Nat.totient q : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ sm ∈ (Finset.Icc L Qmax) ×ˢ (Finset.Icc 1 Qmax),
            (((sm.1 ^ 2 * sm.2).divisors.card : ℝ) / (Nat.totient (sm.1 ^ 2 * sm.2) : ℝ)) :=
          sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ sm ∈ (Finset.Icc L Qmax) ×ˢ (Finset.Icc 1 Qmax),
            (((sm.1.divisors.card : ℝ) ^ 2) * (2 * (1 + Real.log ((sm.1 ^ 2 : ℕ) : ℝ)) / (sm.1 : ℝ) ^ 2)) *
            ((sm.2.divisors.card : ℝ) * (2 * (1 + Real.log (sm.2 : ℝ)) / (sm.2 : ℝ))) := by
          refine sum_le_sum fun ⟨s, m⟩ hsm => ?_
          obtain ⟨hs, hm⟩ := mem_product.mp hsm
          have hs1 : 1 ≤ s := by have := (mem_Icc.mp hs).1; omega
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hs2_1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
          have htau : ((s ^ 2 * m).divisors.card : ℝ) ≤ ((s.divisors.card : ℝ) ^ 2) * (m.divisors.card : ℝ) := by
            have h1 := card_divisors_mul_le hs2_1 hm1
            have h2 : (s ^ 2).divisors.card ≤ s.divisors.card * s.divisors.card := by
              rw [sq]; exact card_divisors_mul_le hs1 hs1
            have h3 : (s ^ 2 * m).divisors.card ≤ (s.divisors.card ^ 2) * m.divisors.card := by
              rw [sq (s.divisors.card)]; exact h1.trans (Nat.mul_le_mul_right _ h2)
            exact_mod_cast h3
          have hphi : (Nat.totient (s ^ 2) : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (s ^ 2 * m) : ℝ) := by
            exact_mod_cast ExceptionalModuli.totient_mul_ge (s ^ 2) m
          have hps : 0 < (Nat.totient (s ^ 2) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hs2_1)
          have hpm : 0 < (Nat.totient m : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm1)
          have hbs : (1 : ℝ) / (Nat.totient (s ^ 2) : ℝ) ≤ 2 * (1 + Real.log ((s ^ 2 : ℕ) : ℝ)) / (s : ℝ) ^ 2 := by
            have h := ExceptionalModuli.div_totient_le_two_mul_one_add_log (s ^ 2) hs2_1
            have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
            rw [Nat.cast_pow] at h ⊢
            rw [div_le_div_iff₀ hps hs2_pos]
            rw [div_le_iff₀ hps] at h
            linarith
          have hbm : (1 : ℝ) / (Nat.totient m : ℝ) ≤ 2 * (1 + Real.log (m : ℝ)) / (m : ℝ) := by
            have h := ExceptionalModuli.div_totient_le_two_mul_one_add_log m hm1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            rw [div_le_div_iff₀ hpm hm_pos]
            rw [div_le_iff₀ hpm] at h
            linarith
          calc
            ((s ^ 2 * m).divisors.card : ℝ) / (Nat.totient (s ^ 2 * m) : ℝ)
              ≤ (((s.divisors.card : ℝ) ^ 2) * (m.divisors.card : ℝ)) /
                  ((Nat.totient (s ^ 2) : ℝ) * (Nat.totient m : ℝ)) :=
                div_le_div₀ (by positivity) htau (mul_pos hps hpm) hphi
            _ = (((s.divisors.card : ℝ) ^ 2) * (1 / (Nat.totient (s ^ 2) : ℝ))) *
                ((m.divisors.card : ℝ) * (1 / (Nat.totient m : ℝ))) := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hbs (by positivity))
                (mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = _ := by
          rw [Finset.sum_product]; dsimp only; symm; rw [sum_mul]
          refine sum_congr rfl fun _ _ => mul_sum _ _ _

  have hs_sum :
      (∑ s ∈ Finset.Icc L Qmax, ((s.divisors.card : ℝ) ^ 2) * (2 * (1 + Real.log ((s ^ 2 : ℕ) : ℝ)) / (s : ℝ) ^ 2)) ≤
      32 * C_d * (Real.log (4 * Q₁ * Q₂) + 1) / Real.sqrt (L : ℝ) := by
    have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL)
    calc
      (∑ s ∈ Finset.Icc L Qmax, ((s.divisors.card : ℝ) ^ 2) * (2 * (1 + Real.log ((s ^ 2 : ℕ) : ℝ)) / (s : ℝ) ^ 2))
        ≤ ∑ s ∈ Finset.Icc L Qmax, (32 * C_d / Real.sqrt (L : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
          refine sum_le_sum fun s hs => ?_
          have hsL : L ≤ s := (mem_Icc.mp hs).1
          have hs1 : 1 ≤ s := by omega
          have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
          have hdiv := hdiv_rpow s hs1
          have hlog_le : 1 + Real.log ((s ^ 2 : ℕ) : ℝ) ≤ 16 * (s : ℝ) ^ ((1 : ℝ) / 4) := by
            have h1 : Real.log ((s : ℝ) ^ ((1 : ℝ) / 4)) ≤ (s : ℝ) ^ ((1 : ℝ) / 4) := by
              linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hspos ((1 : ℝ) / 4))]
            rw [Real.log_rpow hspos] at h1
            have h2 : Real.log ((s ^ 2 : ℕ) : ℝ) = 2 * Real.log (s : ℝ) := by
              rw [Nat.cast_pow, Real.log_pow]; ring
            have h3 : 1 ≤ (s : ℝ) ^ ((1 : ℝ) / 4) :=
              Real.one_le_rpow (by exact_mod_cast hs1) (by norm_num)
            linarith
          have hprod_rpow : (s : ℝ) ^ ((1 : ℝ) / 4) * (s : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (s : ℝ) := by
            rw [← Real.rpow_add hspos, Real.sqrt_eq_rpow]; congr 1; norm_num
          have hsqrt_le : Real.sqrt (L : ℝ) ≤ Real.sqrt (s : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hsL)
          have hs_sq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt hspos.le
          calc
            ((s.divisors.card : ℝ) ^ 2) * (2 * (1 + Real.log ((s ^ 2 : ℕ) : ℝ)) / (s : ℝ) ^ 2)
              ≤ (C_d * (s : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (16 * (s : ℝ) ^ ((1 : ℝ) / 4)) / (s : ℝ) ^ 2) :=
                mul_le_mul hdiv (div_le_div_of_nonneg_right (by linarith) (by positivity))
                  (by positivity) (by positivity)
            _ = 32 * C_d * Real.sqrt (s : ℝ) / (s : ℝ) ^ 2 := by
                rw [← hprod_rpow]; ring
            _ = 32 * C_d / (Real.sqrt (s : ℝ) * (s : ℝ)) := by
                have hne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
                field_simp [hspos.ne', hne]
                linarith [congrArg (fun t => 32 * C_d * t) hs_sq]
            _ ≤ 32 * C_d / (Real.sqrt (L : ℝ) * (s : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_right hsqrt_le hspos.le)
            _ = (32 * C_d / Real.sqrt (L : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by ring
      _ = (32 * C_d / Real.sqrt (L : ℝ)) * ∑ s ∈ Finset.Icc L Qmax, (1 : ℝ) / (s : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (32 * C_d / Real.sqrt (L : ℝ)) * ∑ s ∈ Finset.Icc 1 Qmax, (1 : ℝ) / (s : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hL)
            fun _ _ _ => by positivity) (by positivity)
      _ ≤ (32 * C_d / Real.sqrt (L : ℝ)) * (Real.log (4 * Q₁ * Q₂) + 1) :=
          mul_le_mul_of_nonneg_left ((harmonic_le_log_add_one hQmax1).trans (by linarith)) (by positivity)
      _ = 32 * C_d * (Real.log (4 * Q₁ * Q₂) + 1) / Real.sqrt (L : ℝ) := by ring
  have hm_sum :
      (∑ m ∈ Finset.Icc 1 Qmax, (m.divisors.card : ℝ) * (2 * (1 + Real.log (m : ℝ)) / (m : ℝ))) ≤
      2 * (Real.log (4 * Q₁ * Q₂) + 1) ^ 3 := by
    have hdiv1 := sum_divisors_pow_div_le 1 Qmax hQmax1
    have hH : (∑ m ∈ Finset.Icc 1 Qmax, (1 : ℝ) / (m : ℝ)) ≤ Real.log (4 * Q₁ * Q₂) + 1 :=
      (harmonic_le_log_add_one hQmax1).trans (by linarith)
    calc
      (∑ m ∈ Finset.Icc 1 Qmax, (m.divisors.card : ℝ) * (2 * (1 + Real.log (m : ℝ)) / (m : ℝ)))
        ≤ (2 * (Real.log (4 * Q₁ * Q₂) + 1)) * ∑ m ∈ Finset.Icc 1 Qmax, ((m.divisors.card : ℝ) ^ 1) / (m : ℝ) := by
          rw [mul_sum]
          refine sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmmax⟩ := mem_Icc.mp hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hml : Real.log (m : ℝ) ≤ Real.log (4 * Q₁ * Q₂) :=
            (Real.log_le_log hmpos (by exact_mod_cast hmmax)).trans hlogQ_le
          rw [pow_one]
          have h1 : 2 * (1 + Real.log (m : ℝ)) ≤ 2 * (Real.log (4 * Q₁ * Q₂) + 1) := by linarith
          calc
            (m.divisors.card : ℝ) * (2 * (1 + Real.log (m : ℝ)) / (m : ℝ))
              = (2 * (1 + Real.log (m : ℝ))) * ((m.divisors.card : ℝ) / (m : ℝ)) := by ring
            _ ≤ (2 * (Real.log (4 * Q₁ * Q₂) + 1)) * ((m.divisors.card : ℝ) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (2 * (Real.log (4 * Q₁ * Q₂) + 1)) * (Real.log (4 * Q₁ * Q₂) + 1) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (hdiv1.trans ?_) (by positivity)
          exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hH 2
      _ = 2 * (Real.log (4 * Q₁ * Q₂) + 1) ^ 3 := by ring
  calc
    (∑ q₁ ∈ dyadicIoc Q₁,
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
        (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ))
      ≤ (32 * C_d * (Real.log (4 * Q₁ * Q₂) + 1) / Real.sqrt (L : ℝ)) *
          (2 * (Real.log (4 * Q₁ * Q₂) + 1) ^ 3) :=
        (hstep1.trans hstep2).trans (mul_le_mul hs_sum hm_sum (sum_nonneg fun _ _ => by positivity) (by positivity))
    _ = 64 * C_d * (Real.log (4 * Q₁ * Q₂) + 1) ^ 4 / Real.sqrt (L : ℝ) := by ring

private lemma sqFull_phi_term_le (k : ℕ) {C_phi : ℝ} (hC_phi : 0 < C_phi)
    (hphi_sq : ∀ {Q₁ Q₂ : ℝ} {L : ℕ}, 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 ≤ L →
      (∑ q₁ ∈ dyadicIoc Q₁,
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
          (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
        C_phi * (Real.log (4 * Q₁ * Q₂) + 1) ^ 4 / Real.sqrt (L : ℝ))
    (a : ℤ) {X L : ℕ} {Q₁ Q₂ : ℝ} (hX : 1 ≤ X) (hL : 1 ≤ L)
    (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂) (hQX : Q₁ * Q₂ ≤ (X : ℝ))
    (f : ℕ → ℂ) {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k)) :
    let M : ℕ := X + a.natAbs
    let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
    let Q2F (q₁ : ℕ) := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs ∧ L ^ 3 ≤ sqFullPart (q₁ * q₂))
    (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) *
      (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
    C_phi * C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k + 4) / Real.sqrt (L : ℝ)) := by
  intro M Q1F Q2F
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hXM : (X : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show X ≤ M by dsimp only [M]; omega)
  have h4M_ge : (4 * Q₁ * Q₂ : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by push_cast; linarith
  have hL4 : 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * M by omega) : (1 : ℝ) ≤ ((4 * M : ℕ) : ℝ))]
  have hlogM_le : Real.log (M : ℝ) + 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM4 : (M : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast (show M ≤ 4 * M by omega)
    linarith [Real.log_le_log hMpos hM4]
  have hlogQ_le : Real.log (4 * Q₁ * Q₂) + 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    have := Real.log_le_log (by positivity : (0 : ℝ) < 4 * Q₁ * Q₂) h4M_ge
    linarith
  have hq_le :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
      C_phi * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 / Real.sqrt (L : ℝ) := by
    have hsub1 : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) ≤
        ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => L ^ 3 ≤ sqFullPart (q₁ * q₂)),
          (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ) := by
      refine (sum_le_sum fun q₁ _ => sum_le_sum_of_subset_of_nonneg (fun q₂ hq2 => by
        obtain ⟨hI, _, hsq⟩ := mem_filter.mp hq2; exact mem_filter.mpr ⟨hI, hsq⟩)
        fun _ _ _ => by positivity).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => sum_nonneg fun _ _ => by positivity
    refine (hsub1.trans (hphi_sq hQ₁ hQ₂ hL)).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC_phi.le) (Real.sqrt_nonneg _)
    have h4Q : (1 : ℝ) ≤ 4 * Q₁ * Q₂ := by
      have hprod : (1 / 2 : ℝ) * (1 / 2) ≤ Q₁ * Q₂ := mul_le_mul hQ₁ hQ₂ (by norm_num) (by linarith)
      linarith
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg h4Q]) hlogQ_le 4
  have hf_le : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k)) := by
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ))]
    have hlogX4 : Real.log (X : ℝ) + 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 :=
      (by linarith [Real.log_le_log (by exact_mod_cast hX) hXM] : Real.log (X : ℝ) + 1 ≤ Real.log (M : ℝ) + 1).trans hlogM_le
    calc
      (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ ∑ n ∈ Finset.Icc 1 X, C_f * ((n.divisors.card : ℝ) ^ k) := sum_le_sum hf
      _ = C_f * ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ^ k := (mul_sum _ _ _).symm
      _ ≤ C_f * ((X : ℝ) * (Real.log (X : ℝ) + 1) ^ (2 ^ k)) := mul_le_mul_of_nonneg_left (sum_divisors_pow_le_log k hX) hCf
      _ ≤ C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hXM
            (pow_le_pow_left₀ hlogX_nn hlogX4 _) (pow_nonneg hlogX_nn _) (Nat.cast_nonneg _)) hCf
  have hq_rhs_nn : 0 ≤ C_phi * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 / Real.sqrt (L : ℝ) :=
    div_nonneg (mul_nonneg hC_phi.le (pow_nonneg (by linarith) 4)) (Real.sqrt_nonneg _)
  calc
    _ ≤ (C_phi * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ 4 / Real.sqrt (L : ℝ)) *
          (C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k))) :=
        mul_le_mul hq_le hf_le (sum_nonneg fun _ _ => norm_nonneg _) hq_rhs_nn
    _ = C_phi * C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k + 4) / Real.sqrt (L : ℝ)) := by
        rw [pow_add]
        have h : ∀ (x y z u v w : ℝ), (x * u / w) * (y * (z * v)) = x * y * (z * (v * u) / w) :=
          fun _ _ _ _ _ _ => by ring
        exact h _ _ _ _ _ _

private lemma sqFull_cong_term_le (k : ℕ) (a : ℤ) {X L : ℕ} {Q₁ Q₂ : ℝ}
    (hX : 1 ≤ X) (hL : 1 ≤ L) (hQ₁ : 1 / 2 ≤ Q₁) (hQ₂ : 1 / 2 ≤ Q₂)
    (f : ℕ → ℂ) {C_f : ℝ} (hCf : 0 ≤ C_f)
    (hf : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k)) :
    let M : ℕ := X + a.natAbs
    let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
    let Q2F (q₁ : ℕ) := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs ∧ L ^ 3 ≤ sqFullPart (q₁ * q₂))
    (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, ∑ n ∈ Finset.Icc 1 X,
      if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
    C_f * ((((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) +
      4 * (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) / Real.sqrt (L : ℝ)) := by
  intro M Q1F Q2F
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hL4 : 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * M by omega) : (1 : ℝ) ≤ ((4 * M : ℕ) : ℝ))]
  have hlogM_le : Real.log (M : ℝ) + 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM4 : (M : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast (show M ≤ 4 * M by omega)
    linarith [Real.log_le_log hMpos hM4]
  let S_sq := (Finset.Icc 1 X).filter (fun n : ℕ =>
    (n : ℤ) ≠ a ∧ ∃ s ∈ Finset.Icc L M, s ^ 2 ∣ ((n : ℤ) - a).natAbs)
  have hrestrict :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, ∑ n ∈ Finset.Icc 1 X,
        if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
      ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq),
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 := by
    refine sum_le_sum fun q₁ hq1 => ?_
    have hsub_q2 : Q2F q₁ ⊆ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs) := fun q₂ hq2 => by
      obtain ⟨hI, hc, _⟩ := mem_filter.mp hq2; exact mem_filter.mpr ⟨hI, hc⟩
    refine (sum_le_sum fun q₂ hq2 => ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub_q2 fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
    rw [sum_filter]
    refine sum_le_sum fun n hn => ?_
    by_cases hdvd : ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a)
    · simp only [hdvd, ↓reduceIte]
      by_cases hna : (n : ℤ) = a
      · simp [hna]
      · have hmem_sq : n ∈ S_sq := by
          have hsq := (mem_filter.mp hq2).2.2
          have hq1_pos : 0 < q₁ := by have := (mem_Ioc.mp (mem_filter.mp hq1).1).1; omega
          have hq2_pos : 0 < q₂ := by have := (mem_Ioc.mp (mem_filter.mp hq2).1).1; omega
          obtain ⟨s, hs1, hs2dvd, hsqle⟩ := exists_sq_dvd_sqFullPart (q₁ * q₂)
          have hLs : L ≤ s := by
            by_contra hlt; push Not at hlt
            have : s ^ 3 < L ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num); omega
          have hs2_q : s ^ 2 ∣ q₁ * q₂ := hs2dvd.trans
            ⟨sqFreePart (q₁ * q₂), (sqFullPart_mul_sqFreePart (Nat.mul_ne_zero hq1_pos.ne' hq2_pos.ne')).symm⟩
          have hdvd_nat : q₁ * q₂ ∣ ((n : ℤ) - a).natAbs := Int.natCast_dvd.mp hdvd
          have hs2_n : s ^ 2 ∣ ((n : ℤ) - a).natAbs := hs2_q.trans hdvd_nat
          have hm1 : 1 ≤ ((n : ℤ) - a).natAbs := by omega
          have hmM : ((n : ℤ) - a).natAbs ≤ M := by
            have := (mem_Icc.mp hn).2; dsimp only [M]; omega
          have hsM : s ≤ M := (Nat.le_self_pow (by norm_num : 2 ≠ 0) s).trans
            ((Nat.le_of_dvd hm1 hs2_n).trans hmM)
          exact mem_filter.mpr ⟨hn, hna, s, mem_Icc.mpr ⟨hLs, hsM⟩, hs2_n⟩
        simp [hmem_sq]
    · simp only [hdvd, ↓reduceIte]; split_ifs <;> rfl
  have hswap :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq),
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs), ‖f n‖) +
      (∑ n ∈ S_sq,
        ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) := by
    have hcomm :
        (∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq),
            if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq),
          ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
            if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 := by
      calc
        _ = ∑ q₁ ∈ Q1F, ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
                if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0 :=
            sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hcomm]
    have hunion : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a ∨ n ∈ S_sq) =
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) ∪ S_sq := by
      ext n; simp only [mem_union, mem_filter, S_sq]; tauto
    have hdisj : Disjoint ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)) S_sq := by
      rw [disjoint_left]; intro n h₁ h₂; exact (mem_filter.mp h₂).2.1 (mem_filter.mp h₁).2
    rw [hunion, sum_union hdisj]
    refine add_le_add ?_ le_rfl
    refine sum_le_sum fun n _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
    split_ifs <;> [exact le_rfl; exact norm_nonneg _]
  have hna :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a),
        ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs), ‖f n‖) ≤
      C_f * (((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) := by
    have hcard_q (Q : ℝ) (hQ : 1 / 2 ≤ Q) : ((dyadicIoc Q).card : ℝ) ≤ 2 * Q := by
      have hle : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hsub_sing : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) ⊆ {a.natAbs} := by
      intro n hn; rw [mem_singleton]; have := (mem_filter.mp hn).2; omega
    by_cases hmem : a.natAbs ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a)
    · have heq_s : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} :=
        Subset.antisymm hsub_sing (singleton_subset_iff.mpr hmem)
      rw [heq_s, sum_singleton]
      simp only [sum_const, nsmul_eq_mul]
      have hq1_le : (Q1F.card : ℝ) ≤ 2 * Q₁ := (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₁ hQ₁)
      have hq2_le : (((dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q₂ :=
        (Nat.cast_le.mpr (card_filter_le _ _)).trans (hcard_q Q₂ hQ₂)
      have hfn := hf a.natAbs (mem_filter.mp hmem).1
      calc
        (Q1F.card : ℝ) * ((((dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) * ‖f a.natAbs‖)
          = ((Q1F.card : ℝ) * (((dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ)) * ‖f a.natAbs‖ := by ring
        _ ≤ ((2 * Q₁) * (2 * Q₂)) * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k)) :=
            mul_le_mul (mul_le_mul hq1_le hq2_le (Nat.cast_nonneg _) (by positivity)) hfn (norm_nonneg _) (by positivity)
        _ = C_f * (((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) := by ring
    · have hemp : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro n hn; exact hmem (mem_singleton.mp (hsub_sing hn) ▸ hn)
      rw [hemp, sum_empty]; positivity
  have hsq_piece :
      (∑ n ∈ S_sq, ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
        if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤
      C_f * (4 * (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) / Real.sqrt (L : ℝ)) := by
    let g (n : ℕ) : ℝ := ((n.divisors.card : ℝ) ^ k) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2)
    have hterm_le : ∀ n ∈ S_sq,
        (∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
          if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) ≤ C_f * g n := by
      intro n hn
      obtain ⟨hnI, hne_a, _⟩ := mem_filter.mp hn
      let m : ℕ := ((n : ℤ) - a).natAbs
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hdvd_iff (q₁ q₂ : ℕ) : (((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a)) ↔ q₁ * q₂ ∣ m := Int.natCast_dvd
      calc
        _ ≤ ∑ q₁ ∈ dyadicIoc Q₁, ∑ q₂ ∈ dyadicIoc Q₂, if q₁ * q₂ ∣ m then ‖f n‖ else 0 := by
            have h1 : (∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
                if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) =
                ∑ q₁ ∈ Q1F, ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs),
                  if q₁ * q₂ ∣ m then ‖f n‖ else 0 :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [hdvd_iff]
            rw [h1]
            refine (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]).trans ?_
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
        _ = (((dyadicIoc Q₁ ×ˢ dyadicIoc Q₂).filter (fun qr => qr.1 * qr.2 ∣ m)).card : ℝ) * ‖f n‖ := by
            rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ ((m.divisors.card : ℝ) ^ 2) * (C_f * ((n.divisors.card : ℝ) ^ k)) :=
            mul_le_mul (card_pairs_mul_dvd_le hm1) (hf n hnI) (norm_nonneg _) (by positivity)
        _ = C_f * g n := by dsimp only [g, m]; ring
    have hcard_sq := card_shifted_has_large_sq_dvd_le a hX hL
    have hcs1 : (∑ n ∈ S_sq, g n) ≤ Real.sqrt (S_sq.card : ℝ) * Real.sqrt (∑ n ∈ S_sq, g n ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_sq (fun _ => (1 : ℝ)) g
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le h1
    have hsqrt_card : Real.sqrt (S_sq.card : ℝ) ≤ 2 * Real.sqrt (M : ℝ) / Real.sqrt (L : ℝ) := by
      have hle : (S_sq.card : ℝ) ≤ (2 * Real.sqrt (M : ℝ) / Real.sqrt (L : ℝ)) ^ 2 := by
        have hr : (2 * Real.sqrt (M : ℝ) / Real.sqrt (L : ℝ)) ^ 2 = 4 * (M : ℝ) / (L : ℝ) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        rw [hr]; exact hcard_sq
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hcs2 : Real.sqrt (∑ n ∈ S_sq, g n ^ 2) ≤
        2 * Real.sqrt (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) :=
      sqrt_sum_divisors_sq_le k a hX (fun n hn => by
        obtain ⟨hI, hne, _⟩ := mem_filter.mp hn; exact mem_filter.mpr ⟨hI, hne⟩) hL4 hlogM_le
    calc
      _ ≤ ∑ n ∈ S_sq, C_f * g n := sum_le_sum hterm_le
      _ = C_f * ∑ n ∈ S_sq, g n := (mul_sum _ _ _).symm
      _ ≤ C_f * ((2 * Real.sqrt (M : ℝ) / Real.sqrt (L : ℝ)) *
            (2 * Real.sqrt (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8))) :=
          mul_le_mul_of_nonneg_left (hcs1.trans (mul_le_mul hsqrt_card hcs2 (Real.sqrt_nonneg _) (by positivity))) hCf
      _ = C_f * (4 * (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) / Real.sqrt (L : ℝ)) := by
          have hsM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg M)
          rw [ring_mul_four_sqrt, hsM]
  exact (hrestrict.trans hswap).trans ((add_le_add hna hsq_piece).trans_eq (mul_add _ _ _).symm)




theorem sum_apWeightC_sqFull_ge_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) {X L : ℕ} {Q₁ Q₂ : ℝ},
      1 ≤ X → 1 ≤ L → 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → Q₁ * Q₂ ≤ (X : ℝ) →
      ∀ (f : ℕ → ℂ) {C_f : ℝ}, 0 ≤ C_f →
        (∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k)) →
        let M : ℕ := X + a.natAbs
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q => Nat.Coprime q a.natAbs ∧ L ^ 3 ≤ sqFullPart (q₁ * q)),
            ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
          C * C_f * ((((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) +
            (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) / Real.sqrt (L : ℝ)) := by
  obtain ⟨C_phi, hC_phi, hphi_sq⟩ := sum_dyadic_pair_inv_totient_sqFull_ge
  refine ⟨4 + C_phi, by positivity, ?_⟩
  intro a X L Q₁ Q₂ hX hL hQ₁ hQ₂ hQX f C_f hCf hf M
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hL4 : 1 ≤ Real.log ((4 * M : ℕ) : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * M by omega) : (1 : ℝ) ≤ ((4 * M : ℕ) : ℝ))]
  let Q1F := (dyadicIoc Q₁).filter (fun q => Nat.Coprime q a.natAbs)
  let Q2F (q₁ : ℕ) := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs ∧ L ^ 3 ≤ sqFullPart (q₁ * q₂))
  have hsplit :
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, ∑ n ∈ Finset.Icc 1 X,
        if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
      (∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁, (1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) *
        (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    have heach (q₁ q₂ : ℕ) :
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a (q₁ * q₂) n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * ‖f n‖) := by
            refine sum_le_sum fun n _ => ?_
            rw [norm_mul]
            have hle := mul_le_mul_of_nonneg_left (norm_apWeightC_le_elem a (q₁ * q₂) n) (norm_nonneg (f n))
            split_ifs at hle ⊢ <;> linarith
        _ = _ := by rw [sum_add_distrib, mul_sum]
    calc
      _ ≤ ∑ q₁ ∈ Q1F, ∑ q₂ ∈ Q2F q₁,
            ((∑ n ∈ Finset.Icc 1 X, if ((q₁ * q₂ : ℕ) : ℤ) ∣ ((n : ℤ) - a) then ‖f n‖ else 0) +
              ((1 : ℝ) / (Nat.totient (q₁ * q₂) : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) :=
          sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => heach q₁ q₂
      _ = _ := by simp only [sum_add_distrib, ← sum_mul]
  have hcong := sqFull_cong_term_le k a hX hL hQ₁ hQ₂ f hCf hf
  have hphi_term := sqFull_phi_term_le k hC_phi hphi_sq a hX hL hQ₁ hQ₂ hQX f hCf hf

  have hpow1 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) ≤
      (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) :=
    pow_le_pow_right₀ hL4 (by omega)
  have hpow2 : (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k + 4) ≤
      (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) := by
    refine pow_le_pow_right₀ hL4 ?_
    have hk4 : 2 ^ k ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have htermA_nn : 0 ≤ ((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
  have htermB_nn : 0 ≤ (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) / Real.sqrt (L : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)
  have hcong2 :
      C_f * ((((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) +
        4 * (M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8) / Real.sqrt (L : ℝ)) ≤
      C_f * ((((a.natAbs.divisors.card : ℝ) ^ k) * (4 * Q₁ * Q₂)) +
        4 * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) / Real.sqrt (L : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCf
    have h4M_nn : (0 : ℝ) ≤ 4 * (M : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg M)
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 h4M_nn) (Real.sqrt_nonneg (L : ℝ))
    exact h1.trans_eq (by rw [mul_assoc, mul_div_assoc])
  have hphi2 :
      C_phi * C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ k + 4) / Real.sqrt (L : ℝ)) ≤
      C_phi * C_f * ((M : ℝ) * (Real.log ((4 * M : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k) + 2 ^ 8 + 4) / Real.sqrt (L : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg M)) (Real.sqrt_nonneg _))
      (mul_nonneg hC_phi.le hCf)
  have hfinal := comb_sqfull_final hCf hC_phi.le htermA_nn htermB_nn
  exact hsplit.trans ((add_le_add (hcong.trans hcong2) (hphi_term.trans hphi2)).trans hfinal)

end

end Conjectures.Goldbach.Maynard11over21.TripleDivisor
