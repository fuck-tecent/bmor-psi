import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GrhProgressionError

/-!
# Character Bounds and Orthogonality Infrastructure (`CharacterBounds`)

Provides:
1. Lifting `PrimitiveZeroLine` to all Dirichlet characters (`allCharZeroLine_of_primitive`,
   `halfPlaneNonvanishing_of_primitive`).
2. Non-coprime prime-power tail bound (`sum_noncoprime_vonMangoldt_le`).
3. Piecewise-quadratic smooth cutoff `smoothPhi`, bump `smoothBump`, and non-principal bound
   (`nonprincipal_smooth_sum_bound`) via `GmSmoothedExplicitFormula` + `finite_reference_zero_sum`.
4. Character orthogonality (`sum_char_detect_neg`) and short-side Parseval (`short_parseval_bound`).
5. Chebyshev/von Mangoldt progression bounds (`psi_bound_of_primitiveZeroLine`,
   `coprime_vonMangoldt_interval_lb`) via `GrhProgressionError`.
-/

noncomputable section

namespace FixedEvenBesselMargin

open Filter Topology Real Complex ArithmeticFunction
open scoped BigOperators

/-! ### Part 1: Lifting primitive-character GRH to all characters -/

def PrimitiveZeroLine : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
    χ.IsPrimitive → 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2

lemma norm_dirichletChar_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have hnorm : ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    by_contra hlt
    have hgt : 1 < ‖χ (u : ZMod q)‖ := lt_of_not_ge hlt
    have : 1 < ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) := one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

lemma allCharZeroLine_of_primitive (hGRH : PrimitiveZeroLine) :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  intro Q _ χ s hs0 hs1 hLs
  have hs_ne1 : s ≠ 1 := by
    intro h; rw [h, Complex.one_re] at hs1; linarith
  have hdvd : χ.conductor ∣ Q := χ.conductor_dvd_level
  have hcond_ne0 : χ.conductor ≠ 0 := by
    intro h0; rw [h0] at hdvd; exact NeZero.ne Q (zero_dvd_iff.mp hdvd)
  have : NeZero χ.conductor := ⟨hcond_ne0⟩
  let χ₀ : DirichletCharacter ℂ χ.conductor := χ.primitiveCharacter
  have hch : DirichletCharacter.changeLevel hdvd χ₀ = χ := χ.changeLevel_primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hfac := DirichletCharacter.LFunction_changeLevel hdvd χ₀ (Or.inr hs_ne1)
  rw [hch, hLs] at hfac
  have hprod_ne : (∏ p ∈ Q.primeFactors,
      (1 - χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_lt : ‖χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
      have hrpow_lt : (p : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      have hchar : ‖χ₀ (p : ZMod χ.conductor)‖ ≤ 1 := norm_dirichletChar_le_one χ₀ _
      calc ‖χ₀ (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-s.re)
          ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right hchar (Real.rpow_nonneg hp_pos.le _)
        _ < 1 := by linarith
    intro h0
    have heq : χ₀ (p : ZMod χ.conductor) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  have hL0 : χ₀.LFunction s = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h0 | h0
    · exact h0
    · exact False.elim (hprod_ne h0)
  exact hGRH χ.conductor χ₀ s hprim hs0 hs1 hL0

lemma halfPlaneNonvanishing_of_primitive (hGRH : PrimitiveZeroLine) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0 := by
  intro N _ χ s hs hreg h0
  rcases lt_or_ge s.re 1 with hlt | hge
  · have hhalf := allCharZeroLine_of_primitive hGRH N χ s (by linarith) hlt h0
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hreg hge h0

/-! ### Part 2: Non-coprime prime power tail bound -/

lemma primeFactors_card_le_two_log {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hprod_le : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hreal : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast hprod_le
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N.primeFactors.card) hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma sum_noncoprime_vonMangoldt_le {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Coprime N), vonMangoldt n) ≤
      2 * Real.log (N : ℝ) * Real.log (M : ℝ) := by
  classical
  let S := (Finset.Icc 1 M).filter (fun n => ¬ n.Coprime N ∧ IsPrimePow n)
  let T := N.primeFactors.biUnion fun p => (Finset.Icc 1 (Nat.log p M)).image fun k => p ^ k
  have hS_eq : (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Coprime N), vonMangoldt n) =
      ∑ n ∈ S, vonMangoldt n := by
    symm
    apply Finset.sum_subset (by
      intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩)
    intro n hn hnS
    simp only [Finset.mem_filter] at hn
    simp only [S, Finset.mem_filter, not_and] at hnS
    have hnot : ¬ IsPrimePow n := hnS hn.1 hn.2
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot
  have hST : S ⊆ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnM⟩, hncop, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk0, rfl⟩ := hpp
    have hp_dvd : p ∣ N := by
      by_contra hndvd
      have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop.pow_left k)
    have hp_mem : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
    have hk_le : k ≤ Nat.log p M := Nat.le_log_of_pow_le hp.one_lt hnM
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    exact ⟨p, hp_mem, k, ⟨hk0, hk_le⟩, rfl⟩
  have h1 : (∑ n ∈ S, vonMangoldt n) ≤ ∑ n ∈ T, vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have h2 : (∑ n ∈ T, vonMangoldt n) ≤
      ∑ p ∈ N.primeFactors, ∑ n ∈ (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k), vonMangoldt n :=
    sum_biUnion_le_of_nonneg N.primeFactors _ vonMangoldt fun _ => ArithmeticFunction.vonMangoldt_nonneg
  have h3 : ∀ p ∈ N.primeFactors,
      (∑ n ∈ (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k), vonMangoldt n) ≤
        Real.log (M : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective hp_prime.two_le h)]
    have hpow_sum : (∑ k ∈ Finset.Icc 1 (Nat.log p M), vonMangoldt (p ^ k)) =
        (Nat.log p M : ℝ) * Real.log (p : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p M), vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
        intro k hk
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show Nat.log p M + 1 - 1 = Nat.log p M by omega, nsmul_eq_mul]
    have hpow_le : (p : ℝ) ^ (Nat.log p M) ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : M ≠ 0)
    have hlog_le : (Nat.log p M : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have := Real.log_le_log (pow_pos hp_pos (Nat.log p M)) hpow_le
      rwa [Real.log_pow] at this
    exact hpow_sum.le.trans hlog_le
  calc (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n.Coprime N), vonMangoldt n)
      = ∑ n ∈ S, vonMangoldt n := hS_eq
    _ ≤ ∑ n ∈ T, vonMangoldt n := h1
    _ ≤ ∑ p ∈ N.primeFactors,
          ∑ n ∈ (Finset.Icc 1 (Nat.log p M)).image (fun k => p ^ k), vonMangoldt n := h2
    _ ≤ ∑ _p ∈ N.primeFactors, Real.log (M : ℝ) := Finset.sum_le_sum h3
    _ = (N.primeFactors.card : ℝ) * Real.log (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (N : ℝ) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log hN)
          (Real.log_nonneg (by exact_mod_cast hM))

/-! ### Part 3: Smooth cutoff `smoothPhi`, `smoothBump`, and non-principal bound -/

def smoothPhi (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1
  else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2)
  else 0

lemma smoothPhi_eq_one_of_le {δ w : ℝ} (hw : w ≤ -δ) : smoothPhi δ w = 1 := by
  unfold smoothPhi; simp [hw]

lemma smoothPhi_eq_zero_of_ge {δ w : ℝ} (hδ : 0 < δ) (hw : δ ≤ w) : smoothPhi δ w = 0 := by
  unfold smoothPhi
  have h1 : ¬ w ≤ -δ := by linarith
  have h2 : ¬ w ≤ 0 := by linarith
  have h3 : ¬ w < δ := not_lt.mpr hw
  simp [h1, h2, h3]

lemma smoothPhi_mem_Icc {δ : ℝ} (hδ : 0 < δ) (w : ℝ) : smoothPhi δ w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold smoothPhi
  split_ifs with h1 h2 h3
  · exact ⟨by norm_num, le_rfl⟩
  · have hsq : 0 ≤ (w + δ) ^ 2 := sq_nonneg _
    have hsq_le : (w + δ) ^ 2 ≤ δ ^ 2 := by nlinarith
    have hd : 0 < 2 * δ ^ 2 := by positivity
    constructor
    · rw [sub_nonneg, div_le_one hd]; linarith
    · linarith [div_nonneg hsq hd.le]
  · have hsq : 0 ≤ (δ - w) ^ 2 := sq_nonneg _
    have hsq_le : (δ - w) ^ 2 ≤ δ ^ 2 := by nlinarith
    have hd : 0 < 2 * δ ^ 2 := by positivity
    constructor
    · exact div_nonneg hsq hd.le
    · rw [div_le_one hd]; linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma smoothPhi_antitone {δ : ℝ} (hδ : 0 < δ) : Antitone (smoothPhi δ) := by
  intro a b hab
  have hd : 0 < 2 * δ ^ 2 := by positivity
  by_cases hb1 : b ≤ -δ
  · have ha1 : a ≤ -δ := by linarith
    rw [smoothPhi_eq_one_of_le hb1, smoothPhi_eq_one_of_le ha1]
  · by_cases hb2 : b ≤ 0
    · have hfb : smoothPhi δ b = 1 - (b + δ) ^ 2 / (2 * δ ^ 2) := by
        unfold smoothPhi; simp [hb1, hb2]
      by_cases ha1 : a ≤ -δ
      · rw [hfb, smoothPhi_eq_one_of_le ha1]
        linarith [div_nonneg (sq_nonneg (b + δ)) hd.le]
      · have ha2 : a ≤ 0 := by linarith
        have hfa : smoothPhi δ a = 1 - (a + δ) ^ 2 / (2 * δ ^ 2) := by
          unfold smoothPhi; simp [ha1, ha2]
        rw [hfb, hfa]
        have hsq : (a + δ) ^ 2 ≤ (b + δ) ^ 2 := by nlinarith
        have := div_le_div_of_nonneg_right hsq hd.le
        linarith
    · by_cases hb3 : b < δ
      · have hfb : smoothPhi δ b = (δ - b) ^ 2 / (2 * δ ^ 2) := by
          unfold smoothPhi; simp [hb1, hb2, hb3]
        have hfb_half : (δ - b) ^ 2 / (2 * δ ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hd (by norm_num)]; nlinarith
        by_cases ha1 : a ≤ -δ
        · rw [hfb, smoothPhi_eq_one_of_le ha1]; linarith
        · by_cases ha2 : a ≤ 0
          · have hfa : smoothPhi δ a = 1 - (a + δ) ^ 2 / (2 * δ ^ 2) := by
              unfold smoothPhi; simp [ha1, ha2]
            have hfa_half : 1 / 2 ≤ 1 - (a + δ) ^ 2 / (2 * δ ^ 2) := by
              have : (a + δ) ^ 2 / (2 * δ ^ 2) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ hd (by norm_num)]; nlinarith
              linarith
            rw [hfb, hfa]; linarith
          · have ha3 : a < δ := by linarith
            have hfa : smoothPhi δ a = (δ - a) ^ 2 / (2 * δ ^ 2) := by
              unfold smoothPhi; simp [ha1, ha2, ha3]
            rw [hfb, hfa]
            have hsq : (δ - b) ^ 2 ≤ (δ - a) ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_right hsq hd.le
      · rw [smoothPhi_eq_zero_of_ge hδ (le_of_not_gt hb3)]
        exact (smoothPhi_mem_Icc hδ a).1

def smoothBump (x₁ x₂ δ : ℝ) (n : ℕ) : ℝ :=
  smoothPhi δ (Real.log ((n : ℝ) / x₂)) - smoothPhi δ (Real.log ((n : ℝ) / x₁))

lemma smoothBump_mem_Icc {x₁ x₂ δ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) : smoothBump x₁ x₂ δ n ∈ Set.Icc (0 : ℝ) 1 := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx₁₂
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : Real.log ((n : ℝ) / x₂) ≤ Real.log ((n : ℝ) / x₁) :=
    Real.log_le_log (div_pos hn_pos hx₂) (div_le_div_of_nonneg_left hn_pos.le hx₁ hx₁₂)
  have hanti := smoothPhi_antitone hδ hlog
  have hm1 := smoothPhi_mem_Icc hδ (Real.log ((n : ℝ) / x₁))
  have hm2 := smoothPhi_mem_Icc hδ (Real.log ((n : ℝ) / x₂))
  unfold smoothBump
  exact ⟨by linarith, by linarith [hm1.1, hm2.2]⟩

lemma smoothBump_eq_zero_of_lt {x₁ x₂ δ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂)
    {n : ℕ} (hn : 1 ≤ n) (hlt : (n : ℝ) ≤ Real.exp (-δ) * x₁) :
    smoothBump x₁ x₂ δ n = 0 := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx₁₂
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : Real.log ((n : ℝ) / x₁) ≤ -δ := by
    have := Real.log_le_log (div_pos hn_pos hx₁) ((div_le_iff₀ hx₁).mpr hlt)
    rwa [Real.log_exp] at this
  have h2 : Real.log ((n : ℝ) / x₂) ≤ -δ :=
    (Real.log_le_log (div_pos hn_pos hx₂) (div_le_div_of_nonneg_left hn_pos.le hx₁ hx₁₂)).trans h1
  unfold smoothBump
  rw [smoothPhi_eq_one_of_le h2, smoothPhi_eq_one_of_le h1, sub_self]

lemma smoothBump_eq_one_of_mem {x₁ x₂ δ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) (hlo : Real.exp δ * x₁ ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ Real.exp (-δ) * x₂) :
    smoothBump x₁ x₂ δ n = 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 : δ ≤ Real.log ((n : ℝ) / x₁) := by
    have := Real.log_le_log (Real.exp_pos δ) ((le_div_iff₀ hx₁).mpr hlo)
    rwa [Real.log_exp] at this
  have h2 : Real.log ((n : ℝ) / x₂) ≤ -δ := by
    have := Real.log_le_log (div_pos hn_pos hx₂) ((div_le_iff₀ hx₂).mpr hhi)
    rwa [Real.log_exp] at this
  unfold smoothBump
  rw [smoothPhi_eq_one_of_le h2, smoothPhi_eq_zero_of_ge hδ h1, sub_zero]

/-! ### Part 3b: Non-principal smoothed character sum bound via `GmSmoothedExplicitFormula` -/

lemma primitive_smooth_sum_bound (hGRH : PrimitiveZeroLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      80 * Real.sqrt x * (Real.log (q : ℝ) + 8) / δ ^ 2 +
        16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 := by
  have hnv := halfPlaneNonvanishing_of_primitive hGRH
  have hnonprinc : χ ≠ 1 := by
    intro h1
    have : q = 1 := by simpa only [h1, DirichletCharacter.conductor_one] using hχ.symm
    omega
  obtain ⟨Z, hZ, hEF⟩ := Conjectures.Goldbach.GmSmoothedExplicitFormula hnv q χ hq hχ
    x δ (2 : ℝ) hx hδ hd le_rfl
  dsimp only at hEF
  let H : ℂ → ℂ := fun z => GoldbachR581.Triangular.mellin δ z / z
  have hexp_d : Real.exp (δ / 2) ≤ 3 / 2 := by
    have h1 : Real.exp (δ / 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have h3 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (1 / 4 : ℝ)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
      linarith
    linarith
  have hZ_re : ∀ z ∈ Z, z.re = 1 / 2 := fun z hz => by
    have h := (hZ z).mp hz
    exact allCharZeroLine_of_primitive hGRH q χ z h.1 h.2.1 h.2.2.2
  have hH_le : ∀ z ∈ Z, ‖H z‖ ≤ (3 / 2) / ‖z‖ := by
    intro z hz
    have hre := hZ_re z hz
    have hne : z ≠ 0 := fun h => by norm_num [h] at hre
    have hm : ‖GoldbachR581.Triangular.mellin δ z‖ ≤ Real.exp (δ * |z.re|) := by
      rw [GoldbachR581.Triangular.mellin,
        ← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id _ _ hδ hne]
      exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int _ _ hδ
    have hm' : ‖GoldbachR581.Triangular.mellin δ z‖ ≤ 3 / 2 := by
      calc _ ≤ Real.exp (δ * |z.re|) := hm
        _ = Real.exp (δ / 2) := by rw [hre, abs_of_pos (by norm_num)]; ring_nf
        _ ≤ 3 / 2 := hexp_d
    dsimp only [H]
    rw [norm_div]
    exact div_le_div_of_nonneg_right hm' (norm_nonneg _)
  have hzero_ref : (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * ‖H z‖) ≤
      64 * Real.log (q : ℝ) + 465 := by
    apply GoldbachZeroCount.finite_reference_zero_sum χ hnonprinc H Z hZ_re
    · intro z hz
      have hre := hZ_re z hz
      have hnorm : (1 / 2 : ℝ) ≤ ‖z‖ := by rw [← hre]; exact Complex.re_le_norm z
      exact (hH_le z hz).trans
        ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnorm).trans (by norm_num))
    · intro z hz him
      exact (hH_le z hz).trans
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (Complex.abs_im_le_norm z))
    · intro z hz him
      have hle2 : |z.im| ≤ 2 := ((hZ z).mp hz).2.2.1
      linarith
  have hZ_sum_bound : ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
      ((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) /
        ((δ : ℂ) * ρ)) ^ 2 / ρ‖ ≤
      Real.sqrt x * (64 * Real.log (q : ℝ) + 465) := by
    calc _ ≤ ∑ ρ ∈ Z, ‖((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
            GoldbachR581.Triangular.mellin δ ρ / ρ‖ := norm_sum_le _ _
      _ = ∑ ρ ∈ Z, Real.sqrt x * ((analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖H ρ‖) := by
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hre := hZ_re ρ hρ
          have hxpow : ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : (0 : ℝ) < x), hre,
              Real.sqrt_eq_rpow]
          dsimp only [H]
          rw [mul_div_assoc, norm_mul, norm_mul, Complex.norm_natCast, hxpow, norm_div]
          ring
      _ = Real.sqrt x * ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖H ρ‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt x * (64 * Real.log (q : ℝ) + 465) :=
          mul_le_mul_of_nonneg_left hzero_ref (Real.sqrt_nonneg _)
  have hS_tri : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) +
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
          ((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) /
            ((δ : ℂ) * ρ)) ^ 2 / ρ‖ +
      ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
        ((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) /
          ((δ : ℂ) * ρ)) ^ 2 / ρ‖ := by
    have := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod q)) +
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
          ((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) /
            ((δ : ℂ) * ρ)) ^ 2 / ρ)
      (∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ *
        ((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) /
          ((δ : ℂ) * ρ)) ^ 2 / ρ)
    simpa only [add_sub_cancel_right] using this
  have hlog2q : Real.log ((q : ℝ) * 2) ≤ Real.log (q : ℝ) + 1 := by
    rw [Real.log_mul (by positivity) two_ne_zero]
    linarith [Real.log_two_lt_d9]
  have hq_log_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have htail : 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * 2) + 6) / (δ ^ 2 * 2 ^ 2) ≤
      12 * Real.sqrt x * (Real.log (q : ℝ) + 7) / δ ^ 2 := by
    have hnum : 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * 2) + 6) ≤
        48 * Real.sqrt x * (Real.log (q : ℝ) + 7) := by
      have h1 : Real.exp (δ / 2) * (Real.log ((q : ℝ) * 2) + 6) ≤
          (3 / 2) * (Real.log (q : ℝ) + 7) :=
        mul_le_mul hexp_d (by linarith)
          (by linarith [Real.log_nonneg (by norm_cast; omega : (1 : ℝ) ≤ (q : ℝ) * 2)]) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * Real.sqrt x)
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ δ ^ 2 * 2 ^ 2)
    refine hdiv.trans_eq ?_
    ring
  have hdelta_sq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hmain_comb : Real.sqrt x * (64 * Real.log (q : ℝ) + 465) +
      12 * Real.sqrt x * (Real.log (q : ℝ) + 7) / δ ^ 2 ≤
      80 * Real.sqrt x * (Real.log (q : ℝ) + 8) / δ ^ 2 := by
    have h1 : Real.sqrt x * (64 * Real.log (q : ℝ) + 465) ≤
        Real.sqrt x * (16 * Real.log (q : ℝ) + 120) / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)]
      have h0 : (64 * Real.log (q : ℝ) + 465) * δ ^ 2 ≤ 16 * Real.log (q : ℝ) + 120 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg x)
      linarith
    have h2 : Real.sqrt x * (16 * Real.log (q : ℝ) + 120) / δ ^ 2 +
        12 * Real.sqrt x * (Real.log (q : ℝ) + 7) / δ ^ 2 ≤
        80 * Real.sqrt x * (Real.log (q : ℝ) + 8) / δ ^ 2 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Real.sqrt_nonneg x]
    linarith
  calc _ ≤ _ := hS_tri
    _ ≤ (32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * 2) + 6) / (δ ^ 2 * 2 ^ 2) +
          16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2) +
        Real.sqrt x * (64 * Real.log (q : ℝ) + 465) := add_le_add hEF hZ_sum_bound
    _ ≤ 80 * Real.sqrt x * (Real.log (q : ℝ) + 8) / δ ^ 2 +
          16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 := by linarith

lemma nonprincipal_smooth_sum_bound (hGRH : PrimitiveZeroLine)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)‖ ≤
      80 * Real.sqrt x * (Real.log (N : ℝ) + 8) / δ ^ 2 +
        16 * (Real.log ((N : ℝ) * x / δ) + 4) ^ 2 +
        2 * Real.log (N : ℝ) * Real.log (Real.exp δ * x) := by
  have hdvd : χ.conductor ∣ N := χ.conductor_dvd_level
  have hcond_ne0 : χ.conductor ≠ 0 := by
    intro h0; rw [h0] at hdvd; exact NeZero.ne N (zero_dvd_iff.mp hdvd)
  have : NeZero χ.conductor := ⟨hcond_ne0⟩
  let q := χ.conductor
  let χ₀ : DirichletCharacter ℂ q := χ.primitiveCharacter
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    have h1 : χ₀ = 1 := by
      have : Unique (ZMod q) := by rw [hq1]; infer_instance
      ext a
      have ha : (a : ZMod q) = 1 := Subsingleton.elim _ 1
      rw [ha, map_one, map_one]
    have : χ = 1 := by
      rw [← χ.changeLevel_primitiveCharacter, show χ.primitiveCharacter = χ₀ from rfl, h1,
        DirichletCharacter.changeLevel_one]
    exact hχ this
  have hq_leN : q ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hM_ge1 : 1 ≤ ⌊Real.exp δ * x⌋₊ := by
    have : (1 : ℝ) ≤ Real.exp δ * x := by
      have : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ.le
      nlinarith
    exact Nat.le_floor (by norm_cast)
  have hprim := primitive_smooth_sum_bound hGRH χ₀ hq_ge2 χ.primitiveCharacter_isPrimitive hx hδ hd
  have hdiff : ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)) -
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q))‖ ≤
      2 * Real.log (N : ℝ) * Real.log (Real.exp δ * x) := by
    rw [← Finset.sum_sub_distrib]
    have hterm_zero : ∀ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, n.Coprime N →
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N) -
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q) = 0 := by
      intro n _ hcop
      have hval : χ (n : ZMod N) = χ₀ (n : ZMod q) := by
        have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
          (Nat.isCoprime_iff_coprime.mpr hcop)
        simpa [χ₀, q] using h.symm
      rw [hval, sub_self]
    have hfilt : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        (((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N) -
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q))) =
        ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n => ¬ n.Coprime N),
          (((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N) -
            ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hn'
      simp only [Finset.mem_filter, not_and, not_not] at hn'
      exact hterm_zero n hn (hn' hn)
    rw [hfilt]
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n => ¬ n.Coprime N), _‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n => ¬ n.Coprime N),
            ‖((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N) -
              ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊).filter (fun n => ¬ n.Coprime N), vonMangoldt n := by
          apply Finset.sum_le_sum
          intro n hn
          have hncop : ¬ n.Coprime N := (Finset.mem_filter.mp hn).2
          have hnu : ¬ IsUnit (n : ZMod N) := fun hu => hncop ((ZMod.isUnit_iff_coprime n N).mp hu)
          rw [MulChar.map_nonunit χ hnu, mul_zero, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smoothPhi_mem_Icc hδ _).1)]
          calc vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) * ‖χ₀ (n : ZMod q)‖
              ≤ vonMangoldt n * 1 * 1 := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (smoothPhi_mem_Icc hδ _).2
                    ArithmeticFunction.vonMangoldt_nonneg
                · exact norm_dirichletChar_le_one χ₀ _
                · exact norm_nonneg _
                · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg zero_le_one
            _ = vonMangoldt n := by ring
      _ ≤ 2 * Real.log (N : ℝ) * Real.log (⌊Real.exp δ * x⌋₊ : ℝ) :=
          sum_noncoprime_vonMangoldt_le (by omega) hM_ge1
      _ ≤ 2 * Real.log (N : ℝ) * Real.log (Real.exp δ * x) := by
          apply mul_le_mul_of_nonneg_left _ (by
            exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
          exact Real.log_le_log (by exact_mod_cast (show 0 < ⌊Real.exp δ * x⌋₊ by omega))
            (Nat.floor_le (by positivity))
  have hlogq : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hq_leN)
  have hlogqx : Real.log ((q : ℝ) * x / δ) ≤ Real.log ((N : ℝ) * x / δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlogqx_nn : 0 ≤ Real.log ((q : ℝ) * x / δ) + 4 := by
    have : (1 : ℝ) ≤ (q : ℝ) * x / δ := by
      rw [one_le_div hδ]
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq_ge2
      nlinarith
    linarith [Real.log_nonneg this]
  have htri : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q))‖ +
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q)‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q)))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
        ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ₀ (n : ZMod q))
  have hsq : (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 ≤ (Real.log ((N : ℝ) * x / δ) + 4) ^ 2 :=
    pow_le_pow_left₀ hlogqx_nn (by linarith) 2
  have hterm1 : 80 * Real.sqrt x * (Real.log (q : ℝ) + 8) / δ ^ 2 ≤
      80 * Real.sqrt x * (Real.log (N : ℝ) + 8) / δ ^ 2 := by gcongr
  linarith

/-! ### Part 4: Character orthogonality and short-side Parseval -/

lemma star_char_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N}
    (ha : IsUnit a) : star (χ a) = χ a⁻¹ := by
  have hunit : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    have hpow : (χ (u : ZMod N)) ^ (Fintype.card (ZMod N)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod N)‖ ^ (Fintype.card (ZMod N)ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
    rcases lt_trichotomy ‖χ (u : ZMod N)‖ 1 with hlt | heq | hgt
    · have : ‖χ (u : ZMod N)‖ ^ (Fintype.card (ZMod N)ˣ) < 1 :=
        pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
      linarith
    · exact heq
    · have : 1 < ‖χ (u : ZMod N)‖ ^ (Fintype.card (ZMod N)ˣ) := one_lt_pow₀ hgt hpos.ne'
      linarith
  have hmul : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    simp
  have hinv : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, mul_comm a a⁻¹, ZMod.inv_mul_of_unit a ha, map_one]
  have hne : χ a ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hinv.symm)

lemma sum_char_mul_conj_eq {N : ℕ} [NeZero N] (a b : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, χ a * star (χ b)) =
      if IsUnit b ∧ a = b then (N.totient : ℂ) else 0 := by
  by_cases hb : IsUnit b
  · simp only [hb, true_and]
    have hterm : ∀ χ : DirichletCharacter ℂ N, χ a * star (χ b) = χ b⁻¹ * χ a := fun χ => by
      rw [star_char_eq_inv χ hb, mul_comm]
    simp_rw [hterm, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a, eq_comm]
  · simp [hb, MulChar.map_nonunit _ hb]

lemma sum_char_detect_neg {N : ℕ} [NeZero N] (m n : ℕ) :
    (∑ χ : DirichletCharacter ℂ N,
        χ (-1 : ZMod N) * star (χ (m : ZMod N)) * χ (n : ZMod N)) =
      if (m * n).Coprime N ∧ N ∣ m + n then (N.totient : ℂ) else 0 := by
  have hneg_unit : IsUnit (-1 : ZMod N) := isUnit_one.neg
  by_cases hm : m.Coprime N
  · have hmu : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hm
    have hrew : ∀ χ : DirichletCharacter ℂ N,
        χ (-1 : ZMod N) * star (χ (m : ZMod N)) * χ (n : ZMod N) =
          χ (n : ZMod N) * star (χ (-(m : ZMod N))) := by
      intro χ
      have hneg_m : -(m : ZMod N) = (-1 : ZMod N) * (m : ZMod N) := by ring
      rw [hneg_m, map_mul, star_mul', star_char_eq_inv χ hneg_unit]
      have hinv_neg1 : (-1 : ZMod N)⁻¹ = (-1 : ZMod N) := by
        have h : (-1 : ZMod N) * (-1 : ZMod N) = 1 := by ring
        have := ZMod.inv_mul_of_unit (-1 : ZMod N) hneg_unit
        have h1 : (-1 : ZMod N)⁻¹ = (-1 : ZMod N)⁻¹ * ((-1 : ZMod N) * (-1 : ZMod N)) := by
          rw [h, mul_one]
        rw [← mul_assoc, this, one_mul] at h1
        exact h1
      rw [hinv_neg1]; ring
    simp_rw [hrew, sum_char_mul_conj_eq]
    have hmu_neg : IsUnit (-(m : ZMod N)) := hmu.neg
    simp only [hmu_neg, true_and]
    have hiff : ((n : ZMod N) = -(m : ZMod N)) ↔ ((m * n).Coprime N ∧ N ∣ m + n) := by
      constructor
      · intro heq
        have hdvd : N ∣ m + n := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, heq, add_neg_cancel]
        have hnu : IsUnit (n : ZMod N) := by rw [heq]; exact hmu_neg
        have hn : n.Coprime N := (ZMod.isUnit_iff_coprime n N).mp hnu
        exact ⟨hm.mul_left hn, hdvd⟩
      · rintro ⟨_, hdvd⟩
        have hz : ((m + n : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [Nat.cast_add] at hz
        exact eq_neg_of_add_eq_zero_right hz
    by_cases hcond : (m * n).Coprime N ∧ N ∣ m + n
    · simp [hiff.mpr hcond, hcond]
    · simp [show (n : ZMod N) ≠ -(m : ZMod N) from fun h => hcond (hiff.mp h), hcond]
  · have hmn : ¬ (m * n).Coprime N := fun h => hm (Nat.Coprime.coprime_mul_right h)
    have hmu : ¬ IsUnit (m : ZMod N) := fun hu => hm ((ZMod.isUnit_iff_coprime m N).mp hu)
    simp [hmn, MulChar.map_nonunit _ hmu]

lemma short_parseval_bound {N M₁ M₂ : ℕ} [NeZero N] (hM₁ : 1 ≤ M₁) (hM₂ : M₂ < N) :
    (∑ χ : DirichletCharacter ℂ N,
        ‖∑ m ∈ Finset.Icc M₁ M₂, (vonMangoldt m : ℂ) * χ (m : ZMod N)‖ ^ 2) ≤
      (N.totient : ℝ) * Real.log (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, vonMangoldt m) := by
  let S (χ : DirichletCharacter ℂ N) : ℂ :=
    ∑ m ∈ Finset.Icc M₁ M₂, (vonMangoldt m : ℂ) * χ (m : ZMod N)
  have hparseval : (∑ χ : DirichletCharacter ℂ N, (‖S χ‖ ^ 2 : ℂ)) =
      (N.totient : ℂ) *
        ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), ((vonMangoldt m) ^ 2 : ℂ) := by
    have hnorm : ∀ χ : DirichletCharacter ℂ N, (‖S χ‖ ^ 2 : ℂ) = S χ * star (S χ) := fun χ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm]
    have hexp : ∀ χ : DirichletCharacter ℂ N, S χ * star (S χ) =
        ∑ m₁ ∈ Finset.Icc M₁ M₂, ∑ m₂ ∈ Finset.Icc M₁ M₂,
          ((vonMangoldt m₁ * vonMangoldt m₂ : ℝ) : ℂ) * (χ (m₁ : ZMod N) * star (χ (m₂ : ZMod N))) := by
      intro χ
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    trans ∑ m₁ ∈ Finset.Icc M₁ M₂, ∑ m₂ ∈ Finset.Icc M₁ M₂,
        ((vonMangoldt m₁ * vonMangoldt m₂ : ℝ) : ℂ) *
          (∑ χ : DirichletCharacter ℂ N, χ (m₁ : ZMod N) * star (χ (m₂ : ZMod N)))
    · refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [sum_char_mul_conj_eq]
    have hdiag : ∀ m₁ ∈ Finset.Icc M₁ M₂,
        (∑ m₂ ∈ Finset.Icc M₁ M₂,
          ((vonMangoldt m₁ * vonMangoldt m₂ : ℝ) : ℂ) *
            (if IsUnit (m₂ : ZMod N) ∧ (m₁ : ZMod N) = (m₂ : ZMod N) then (N.totient : ℂ) else 0)) =
        if m₁.Coprime N then (N.totient : ℂ) * ((vonMangoldt m₁) ^ 2 : ℂ) else 0 := by
      intro m₁ hm₁
      have hm₁_lt : m₁ < N := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 hM₂
      rw [Finset.sum_eq_single m₁]
      · by_cases hcop : m₁.Coprime N
        · have hu : IsUnit (m₁ : ZMod N) := (ZMod.isUnit_iff_coprime m₁ N).mpr hcop
          have h1 : (if IsUnit (m₁ : ZMod N) ∧ (m₁ : ZMod N) = (m₁ : ZMod N) then (N.totient : ℂ) else 0) =
              (N.totient : ℂ) := by simp [hu]
          have h2 : (if m₁.Coprime N then (N.totient : ℂ) * ((vonMangoldt m₁) ^ 2 : ℂ) else 0) =
              (N.totient : ℂ) * ((vonMangoldt m₁) ^ 2 : ℂ) := by simp [hcop]
          rw [h1, h2, Complex.ofReal_mul]; ring
        · have hnu : ¬ IsUnit (m₁ : ZMod N) := fun hu => hcop ((ZMod.isUnit_iff_coprime m₁ N).mp hu)
          simp [hcop, hnu]
      · intro m₂ hm₂ hne
        have hm₂_lt : m₂ < N := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hM₂
        have hnez : (m₁ : ZMod N) ≠ (m₂ : ZMod N) := by
          intro heq
          have hmod : m₁ % N = m₂ % N := (ZMod.natCast_eq_natCast_iff' m₁ m₂ N).mp heq
          rw [Nat.mod_eq_of_lt hm₁_lt, Nat.mod_eq_of_lt hm₂_lt] at hmod
          exact hne hmod.symm
        simp [hnez]
      · intro hnot; exact False.elim (hnot hm₁)
    rw [Finset.sum_congr rfl hdiag, ← Finset.sum_filter, Finset.mul_sum]
  have hreal : (∑ χ : DirichletCharacter ℂ N, ‖S χ‖ ^ 2) =
      (N.totient : ℝ) *
        ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), (vonMangoldt m) ^ 2 := by
    have hre := congrArg Complex.re hparseval
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] at hre
    have hcast1 : ∀ χ : DirichletCharacter ℂ N, ((‖S χ‖ ^ 2 : ℂ)).re = ‖S χ‖ ^ 2 := fun χ => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hcast2 : ∀ m : ℕ, (((vonMangoldt m) ^ 2 : ℂ)).re = (vonMangoldt m) ^ 2 := fun m => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hcast1, hcast2] at hre
    exact hre
  rw [hreal]
  have hN1 : 1 ≤ N := by omega
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hsq_le : (∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), (vonMangoldt m) ^ 2) ≤
      Real.log (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, vonMangoldt m := by
    calc _ ≤ ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N),
              Real.log (N : ℝ) * vonMangoldt m := by
            apply Finset.sum_le_sum
            intro m hm
            have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            have hm_le : m ≤ N := (lt_of_le_of_lt hm_icc.2 hM₂).le
            have hΛ_le : vonMangoldt m ≤ Real.log (N : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hm_le))
            rw [sq]
            exact mul_le_mul_of_nonneg_right hΛ_le ArithmeticFunction.vonMangoldt_nonneg
      _ = Real.log (N : ℝ) * ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), vonMangoldt m :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.log (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, vonMangoldt m := by
          apply mul_le_mul_of_nonneg_left _ hlogN_nn
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            exact Finset.mem_Icc.mpr ⟨le_trans hM₁ hm_icc.1, (lt_of_le_of_lt hm_icc.2 hM₂).le⟩
          · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  calc (N.totient : ℝ) * ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), (vonMangoldt m) ^ 2
      ≤ (N.totient : ℝ) * (Real.log (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, vonMangoldt m) :=
        mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
    _ = (N.totient : ℝ) * Real.log (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, vonMangoldt m := by ring

/-! ### Part 5: Principal-character Chebyshev/von Mangoldt bounds via `GrhProgressionError` -/

private lemma finset_Icc_eq_Ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

lemma psi_bound_of_primitiveZeroLine (hGRH : PrimitiveZeroLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, vonMangoldt n) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hprog⟩ := Conjectures.Goldbach.GrhProgressionError (allCharZeroLine_of_primitive hGRH)
  refine ⟨C, hC, fun X hX => ?_⟩
  have h1 := hprog 1 1 X one_pos (Nat.coprime_one_left 1) hX
  have hfilt : (Finset.range (X + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (X + 1) := by
    ext k; simp [Nat.mod_one]
  have hsum : (∑ k ∈ Finset.range (X + 1), vonMangoldt k) = ∑ k ∈ Finset.Icc 1 X, vonMangoldt k := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (f := vonMangoldt)
      (by omega : 0 ≤ 1) (by omega : 1 ≤ X + 1)]
    have h0 : (∑ k ∈ Finset.Ico 0 1, vonMangoldt k) = 0 := by simp
    rw [h0, zero_add, finset_Icc_eq_Ico_succ]
  rw [hfilt, hsum] at h1
  simpa [Nat.totient_one] using h1

lemma coprime_vonMangoldt_interval_lb {C : ℝ}
    (hψ : ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Finset.Icc 1 X, vonMangoldt n) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2)
    {N A B : ℕ} (hN : 1 ≤ N) (hA : 3 ≤ A) (hAB : A ≤ B) :
    ((B : ℝ) - (A : ℝ)) - 1 -
      C * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 -
      C * Real.sqrt ((A - 1 : ℕ) : ℝ) * (Real.log (2 * ((A - 1 : ℕ) : ℝ))) ^ 2 -
      2 * Real.log (N : ℝ) * Real.log (B : ℝ) ≤
    ∑ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N), vonMangoldt n := by
  have hA1 : 2 ≤ A - 1 := by omega
  have hB2 : 2 ≤ B := by omega
  have hsplit : (∑ n ∈ Finset.Icc 1 B, vonMangoldt n) =
      (∑ n ∈ Finset.Icc 1 (A - 1), vonMangoldt n) + (∑ n ∈ Finset.Icc A B, vonMangoldt n) := by
    rw [finset_Icc_eq_Ico_succ 1 B, finset_Icc_eq_Ico_succ 1 (A - 1),
      finset_Icc_eq_Ico_succ A B, Nat.sub_add_cancel (by omega : 1 ≤ A)]
    exact (Finset.sum_Ico_consecutive (f := vonMangoldt) (by omega) (by omega)).symm
  have hAB_full : ((B : ℝ) - ((A - 1 : ℕ) : ℝ)) -
      C * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 -
      C * Real.sqrt ((A - 1 : ℕ) : ℝ) * (Real.log (2 * ((A - 1 : ℕ) : ℝ))) ^ 2 ≤
      ∑ n ∈ Finset.Icc A B, vonMangoldt n := by
    have hB_err := abs_sub_le_iff.mp (hψ B hB2)
    have hA_err := abs_sub_le_iff.mp (hψ (A - 1) hA1)
    linarith [hsplit, hB_err.2, hA_err.1]
  have hAcast : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  have hnoncop : (∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ n.Coprime N), vonMangoldt n) ≤
      2 * Real.log (N : ℝ) * Real.log (B : ℝ) := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ n.Coprime N), vonMangoldt n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
          · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ 2 * Real.log (N : ℝ) * Real.log (B : ℝ) := sum_noncoprime_vonMangoldt_le hN (by omega)
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc A B) (fun n => n.Coprime N) vonMangoldt
  linarith [hAB_full, hAcast, hnoncop, hpart]

end FixedEvenBesselMargin
