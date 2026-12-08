import Mathlib
import Conjectures.Erdos.P731.Part00
import Conjectures.Erdos.P731.Part07
import Conjectures.Erdos.P731.Part08

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.Lcm ===
section
/-!
# The exact lcm reformulation

This file proves the classical reformulation `eq:lcm-equivalence` of the paper:
`A(n) > M ⟺ lcm(1,…,M) ∣ B_n ⟺ every m ≤ M divides B_n`.

Here `M` ranges over natural numbers (the paper's `⌊y⌋`).
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- `A n > M` iff every positive integer `m ≤ M` divides `B n`.
This is the definitional content of `A n` being the least positive nondivisor. -/
theorem A_gt_iff (n M : ℕ) :
    M < A n ↔ ∀ m, 1 ≤ m → m ≤ M → m ∣ B n := by
  constructor
  · intro hM m hm1 hmM
    by_contra hdvd
    have : m ∈ nonDivisors n := ⟨hm1, hdvd⟩
    have := A_min n this
    omega
  · intro h
    by_contra hle
    push_neg at hle
    -- `A n ≤ M`, but `A n` is a positive nondivisor, contradicting `h`.
    have hmem := A_mem n
    exact hmem.2 (h (A n) hmem.1 hle)

/-- `lcm(1,…,M) ∣ B n` iff every positive integer `m ≤ M` divides `B n`. -/
theorem lcm_dvd_iff_all (n M : ℕ) :
    (Finset.Icc 1 M).lcm id ∣ B n ↔ ∀ m, 1 ≤ m → m ≤ M → m ∣ B n := by
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h m hm1 hmM
    exact h m (by simp [Finset.mem_Icc]; omega)
  · intro h b hb
    simp only [Finset.mem_Icc] at hb
    exact h b hb.1 hb.2

/-- **The exact lcm reformulation** (`eq:lcm-equivalence`):
`A(n) > M ⟺ lcm(1,…,M) ∣ B_n`. -/
theorem A_gt_iff_lcm (n M : ℕ) :
    M < A n ↔ (Finset.Icc 1 M).lcm id ∣ B n := by
  rw [A_gt_iff, lcm_dvd_iff_all]

end Erdos731
end

-- === Erdos731.Downstream ===
section
/-!
# Downstream logical chain: from the mesoscopic tail bounds to the resolution under dyadic regularity

This file formalizes the 'downstream' part of the paper, i.e. everything that
follows from the mesoscopic tail bounds (Theorem `thm:main`).  The deep
analytic content of `thm:main` (uniform PNT + additive large sieve) is **not**
proved here; instead it is packaged as the hypothesis `MesoscopicTailBounds`,
and every consequence is derived rigorously from it:

* `Nonconcentration`                  (Theorem `thm:nonconcentration`)
* `no_scalar_center`                  (Lemma `lem:no-scalar-center`)
* `InheritedOscillation`              (Corollary `cor:inherited-oscillation`)
* `no_dyadically_regular_equivalent`  (Theorem `thm:no-equivalent`)

## Faithfulness note

The paper's `thm:main` asserts the bounds uniformly for `1 ≤ z ≤ Z(X)` with
`Z(X) = o(L^{1/4})`.  Since one may take, e.g., `Z(X) = L^{1/8} → ∞`, for every
*fixed* real `z ≥ 1` the bounds hold for all sufficiently large `X`.  This
per-`z`, eventually-in-`X` form is exactly what the downstream deductions use,
and it is what `MesoscopicTailBounds` below encodes.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- Event `{n : A n ≤ t}` (real threshold). -/
def eventAle (t : ℝ) : Set ℕ := {n | (A n : ℝ) ≤ t}

/-- Event `{n : t < A n}` (real threshold). -/
def eventAgt (t : ℝ) : Set ℕ := {n | t < (A n : ℝ)}

lemma eventAgt_compl (t : ℝ) : (eventAle t)ᶜ = eventAgt t := by
  ext n; simp [eventAle, eventAgt, not_le]

/-- **Mesoscopic tail bounds** (`thm:main`, per-`z` eventually-in-`X` form).
There are absolute constants `C₁,C₂,C₃ > 0` such that for every fixed real
`z ≥ 1`, for all sufficiently large `X`,
`C₁e^{-2z} ≤ ℙ_X(A ≤ 𝓕_X e^{-z}) ≤ C₂e^{-2z}` and `ℙ_X(A > 𝓕_X e^{z}) ≤ C₃e^{-2z}`. -/
def MesoscopicTailBounds : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      C₁ * Real.exp (-2 * z) ≤ PP X (eventAle (calF X * Real.exp (-z))) ∧
      PP X (eventAle (calF X * Real.exp (-z))) ≤ C₂ * Real.exp (-2 * z) ∧
      PP X (eventAgt (calF X * Real.exp z)) ≤ C₃ * Real.exp (-2 * z)

/-- **Dyadic nonconcentration** (`thm:nonconcentration`).
There are constants `0 < a < b < 1` and `δ > 0` such that for all large `X`,
`ℙ_X(A ≤ a𝓕_X) ≥ δ` and `ℙ_X(A > b𝓕_X) ≥ 3/4`. -/
def Nonconcentration : Prop :=
  ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < δ ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      δ ≤ PP X (eventAle (a * calF X)) ∧
      (3/4 : ℝ) ≤ PP X (eventAgt (b * calF X))

/-- `𝓕_X > 0`. -/
lemma calF_pos (X : ℝ) : 0 < calF X := Real.exp_pos _

/-
**Theorem (nonconcentration).**  The mesoscopic tail bounds imply
dyadic nonconcentration.
-/
theorem nonconcentration_of_main (h : MesoscopicTailBounds) : Nonconcentration := by
  obtain ⟨ C₁, C₂, C₃, hC₁, hC₂, hC₃, h ⟩ := h;
  -- Choose $z₂$ such that $C₂ * e^{-2z₂} < 1/4$.
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℝ, 1 ≤ z₂ ∧ C₂ * Real.exp (-2 * z₂) < 1 / 4 := by
    have h_exp : Filter.Tendsto (fun z : ℝ => C₂ * Real.exp (-2 * z)) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ( Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_id.const_mul_atTop zero_lt_two );
    exact Filter.eventually_atTop.mp ( h_exp.eventually ( gt_mem_nhds <| by norm_num ) ) |> fun ⟨ z₂, hz₂ ⟩ => ⟨ Max.max z₂ 1, le_max_right _ _, hz₂ _ <| le_max_left _ _ ⟩;
  -- Choose $b = \exp(-z₂)$ and $a = \exp(-(z₂ + 1))$.
  set b := Real.exp (-z₂)
  set a := Real.exp (-(z₂ + 1));
  -- Choose $δ = C₁ * \exp(-2(z₂ + 1))$.
  set δ := C₁ * Real.exp (-2 * (z₂ + 1));
  obtain ⟨ X₀₁, hX₀₁ ⟩ := h ( z₂ + 1 ) ( by linarith ) ; obtain ⟨ X₀₂, hX₀₂ ⟩ := h z₂ ( by linarith ) ; use a, b, δ, by positivity, by
    exact Real.exp_lt_exp.mpr ( by linarith ), by
    exact Real.exp_lt_one_iff.mpr ( neg_lt_zero.mpr ( by linarith ) ), by
    positivity, Nat.max X₀₁ X₀₂
  intro X hX hX₁
  have h1 := hX₀₁ X ((le_max_left X₀₁ X₀₂).trans hX)
  have h2 := hX₀₂ X ((le_max_right X₀₁ X₀₂).trans hX)
  refine ⟨?_, ?_⟩
  · simpa only [a, δ, mul_comm (calF X)] using h1.1
  · rw [mul_comm b (calF X)]
    have hc := PP_add_compl X hX₁ (eventAle (calF X * b))
    rw [eventAgt_compl] at hc
    dsimp only [b] at hc ⊢
    linarith [h2.2.1, hz₂.2]

/-
**Lemma (no scalar center on a dyadic block)** (`lem:no-scalar-center`).
Given nonconcentration with constants `a,b,δ`, pick `ε > 0` with `(1+ε)²a < b`.
Then for all large `X` and every scalar `λ > 0`, a `δ`-proportion of the block
has `A n / λ` outside `[1/(1+ε), 1+ε]`.
-/
theorem no_scalar_center (h : Nonconcentration) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ X₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      ∀ lam : ℝ, 0 < lam →
        δ ≤ PP X {n | ¬ ((1/(1+ε)) ≤ (A n : ℝ) / lam ∧ (A n : ℝ) / lam ≤ 1 + ε)} := by
  obtain ⟨ a, b, δ, ha, hb, hab, hδ, X₀, hX₀ ⟩ := h;
  -- Choose ε := min 1 ((b-a)/(6*a)).
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε)^2 * a < b := by
    -- Choose ε := min 1 ((b-a)/(6*a)) and show that it satisfies the required conditions.
    use min 1 ((b - a) / (6 * a)) / 2;
    cases min_cases ( 1 : ℝ ) ( ( b - a ) / ( 6 * a ) ) <;> constructor <;> nlinarith [ mul_div_cancel₀ ( b - a ) ( by linarith : ( 6 * a ) ≠ 0 ), mul_pos ha ( show 0 < min 1 ( ( b - a ) / ( 6 * a ) ) by exact lt_min zero_lt_one ( div_pos ( by linarith ) ( by linarith ) ) ) ];
  refine' ⟨ ε, hε_pos, X₀, Min.min δ ( 3 / 4 ), lt_min hδ ( by norm_num ), fun X hX₁ hX₂ lam hl ↦ _ ⟩;
  by_cases h_case : (1 + ε) * lam < b * calF X;
  · refine' le_trans _ ( hX₀ X hX₁ hX₂ |>.2.trans ( PP_mono X _ ) );
    · exact min_le_right _ _;
    · intro n hn; contrapose! hn; simp_all +decide [ eventAgt ];
      rw [ div_le_iff₀ ] at hn <;> nlinarith [ inv_mul_cancel₀ ( by linarith : ( 1 + ε ) ≠ 0 ) ];
  · -- Since $ (1 + ε) * lam ≥ b * calF X$, we have $a * calF X < lam / (1 + ε)$.
    have h_case2 : a * calF X < lam / (1 + ε) := by
      rw [ lt_div_iff₀ ] <;> nlinarith [ show 0 < calF X from calF_pos X ];
    -- Since $a * calF X < lam / (1 + ε)$, we have $eventAle (a * calF X) ⊆ {n | ¬(1 / (1 + ε) ≤ (A n : ℝ) / lam ∧ (A n : ℝ) / lam ≤ 1 + ε)}$.
    have h_subset : eventAle (a * calF X) ⊆ {n | ¬(1 / (1 + ε) ≤ (A n : ℝ) / lam ∧ (A n : ℝ) / lam ≤ 1 + ε)} := by
      intro n hn; simp_all +decide [ eventAle ] ;
      intro h; rw [ le_div_iff₀ hl ] at *; nlinarith [ mul_div_cancel₀ lam ( by linarith : ( 1 + ε ) ≠ 0 ), inv_mul_cancel₀ ( by linarith : ( 1 + ε ) ≠ 0 ) ] ;
    exact le_trans ( min_le_left _ _ ) ( le_trans ( hX₀ X hX₁ hX₂ |>.1 ) ( PP_mono X h_subset ) )

/-- **Corollary (inherited oscillation)** (`cor:inherited-oscillation`).
If a positive `f` satisfies `A n / f n → 1` in natural density, then there are
`0 < α < β` and `η > 0` such that for all large `X`,
`ℙ_X(f ≤ α𝓕_X) ≥ η` and `ℙ_X(f ≥ β𝓕_X) ≥ η`. -/
def InheritedOscillation (f : ℕ → ℝ) : Prop :=
  ∃ α β η : ℝ, 0 < α ∧ α < β ∧ 0 < η ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      η ≤ PP X {n | f n ≤ α * calF X} ∧
      η ≤ PP X {n | β * calF X ≤ f n}

/-
Bridge: if `g → 1` in natural density, then for each `ε > 0` the dyadic-block
probability of the exceptional set `{n : ε < |g n - 1|}` tends to `0`.
-/
lemma PP_density_tendsto_zero (g : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : tendstoOneInDensity g) :
    Filter.Tendsto (fun X : ℕ => PP X {n | ε < |g n - 1|}) Filter.atTop (nhds 0) := by
  convert squeeze_zero ( fun X => PP_nonneg X _ ) _ _;
  use fun X => 2 * (((Finset.range (2 * X)).filter (fun n => ε < |g n - 1|)).card : ℝ) / (2 * X);
  · intro X; by_cases hX : 1 ≤ X <;> simp_all +decide [ PP, mul_div_mul_left ] ;
    gcongr;
    rw [ ← Set.ncard_coe_finset ] ; exact Set.ncard_le_ncard fun x hx => by aesop;
  · convert Filter.Tendsto.const_mul 2 ( h ε hε |> Filter.Tendsto.comp <| Filter.tendsto_id.nsmul_atTop two_pos ) using 2 ; norm_num ; ring;
    norm_num

theorem inherited_oscillation
    (hmain : Nonconcentration)
    (f : ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (hconv : tendstoOneInDensity (fun n => (A n : ℝ) / f n)) :
    InheritedOscillation f := by
  -- Unpack hmain : Nonconcentration to a,b,δ with 0<a, a<b, b<1, 0<δ, X₀nc and hbounds : ∀ X ≥ X₀nc, 1 ≤ X → δ ≤ PP X (eventAle (a*calF X)) ∧ 3/4 ≤ PP X (eventAgt (b*calF X)).
  obtain ⟨a, b, δ, ha_pos, ha_lt_b, hb_lt_1, hδ_pos, X₀nc, hbounds⟩ := hmain;
  -- Choose ε := min (1/2) ((b-a)/(2*(a+b))).
  obtain ⟨ε, hε_pos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε * (a + b) ≤ (b - a) / 2 := by
    exact ⟨ Min.min ( 1 / 2 ) ( ( b - a ) / 2 / ( a + b ) ), lt_min ( by norm_num ) ( div_pos ( by linarith ) ( by linarith ) ), min_le_left _ _, by nlinarith [ min_le_right ( 1 / 2 ) ( ( b - a ) / 2 / ( a + b ) ), mul_div_cancel₀ ( ( b - a ) / 2 ) ( by linarith : ( a + b ) ≠ 0 ) ] ⟩;
  -- Set α := a/(1-ε), β := b/(1+ε), η := min (δ/2) (1/4).
  set α := a / (1 - ε)
  set β := b / (1 + ε)
  set η := min (δ / 2) (1 / 4);
  -- By `PP_density_tendsto_zero g ε hε_pos hconv`, PP X E → 0. Since η > 0, `Filter.Tendsto` gives ∃ X₁, ∀ X ≥ X₁, PP X E ≤ η.
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → PP X {n | ε < |((A n : ℝ) / f n) - 1|} ≤ η := by
    have := PP_density_tendsto_zero ( fun n => ( A n : ℝ ) / f n ) ε hε_pos hconv;
    exact Filter.eventually_atTop.mp ( this.eventually ( ge_mem_nhds <| show 0 < η by exact lt_min ( half_pos hδ_pos ) <| by norm_num ) );
  refine' ⟨ α, β, η, _, _, _, Max.max X₀nc X₁, fun X hX hX1 => ⟨ _, _ ⟩ ⟩ <;> norm_num at *;
  · exact div_pos ha_pos ( by linarith );
  · rw [ div_lt_div_iff₀ ] <;> nlinarith;
  · exact lt_min ( half_pos hδ_pos ) ( by norm_num );
  · -- By definition of $α$, we know that $eventAle (a * calF X) ⊆ {n | f n ≤ α * calF X} ∪ {n | ε < |((A n : ℝ) / f n) - 1|}$.
    have h_subset : eventAle (a * calF X) ⊆ {n | f n ≤ α * calF X} ∪ {n | ε < |((A n : ℝ) / f n) - 1|} := by
      intro n hn; by_cases h : ε < |(A n : ℝ) / f n - 1| <;> simp_all +decide [ eventAle ] ;
      rw [ div_mul_eq_mul_div, le_div_iff₀ ] <;> norm_num at *;
      · exact Or.inl ( by nlinarith [ abs_le.mp h, hf n, mul_div_cancel₀ ( A n : ℝ ) ( ne_of_gt ( hf n ) ) ] );
      · linarith;
    -- By definition of $PP$, we know that $PP X (eventAle (a * calF X)) ≤ PP X {n | f n ≤ α * calF X} + PP X {n | ε < |((A n : ℝ) / f n) - 1|}$.
    have h_PP_subset : PP X (eventAle (a * calF X)) ≤ PP X {n | f n ≤ α * calF X} + PP X {n | ε < |((A n : ℝ) / f n) - 1|} := by
      exact le_trans ( PP_mono _ h_subset ) ( PP_union_le _ _ _ );
    linarith [ hbounds X hX.1 hX1, hX₁ X hX.2, min_le_left ( δ / 2 ) ( 1 / 4 ), min_le_right ( δ / 2 ) ( 1 / 4 ) ];
  · -- By definition of $β$, we know that $eventAgt (b * calF X) ⊆ {n | β * calF X ≤ f n} ∪ {n | ε < |((A n : ℝ) / f n) - 1|}$.
    have h_subset : eventAgt (b * calF X) ⊆ {n | β * calF X ≤ f n} ∪ {n | ε < |((A n : ℝ) / f n) - 1|} := by
      intro n hn; contrapose! hn; simp_all +decide [ eventAgt ] ;
      rw [ div_mul_eq_mul_div, lt_div_iff₀ ] at hn <;> try linarith [ hf n ];
      nlinarith [ abs_le.mp hn.2, hf n, mul_div_cancel₀ ( A n : ℝ ) ( ne_of_gt ( hf n ) ) ];
    -- By definition of $PP$, we know that $PP X (eventAgt (b * calF X)) ≤ PP X ({n | β * calF X ≤ f n} ∪ {n | ε < |((A n : ℝ) / f n) - 1|})$.
    have h_PP_subset : PP X (eventAgt (b * calF X)) ≤ PP X {n | β * calF X ≤ f n} + PP X {n | ε < |((A n : ℝ) / f n) - 1|} := by
      exact le_trans ( PP_mono _ h_subset ) ( PP_union_le _ _ _ );
    linarith [ hbounds X hX.1 hX1, hX₁ X hX.2, min_le_left ( δ / 2 ) ( 1 / 4 ), min_le_right ( δ / 2 ) ( 1 / 4 ) ]

/-
**Theorem (no dyadically regular asymptotic equivalent)** (`thm:no-equivalent`).
Assuming the mesoscopic tail bounds, there is no dyadically regular `f` with
`A n / f n → 1` in natural density.
-/
theorem no_dyadically_regular_equivalent (h : MesoscopicTailBounds) :
    ¬ ∃ f : ℕ → ℝ, dyadicRegular f ∧ tendstoOneInDensity (fun n => (A n : ℝ) / f n) := by
  contrapose! h;
  have := @inherited_oscillation;
  intro hmain
  obtain ⟨f, hf⟩ := h
  have h_nonconcentration := nonconcentration_of_main hmain
  have h_inherited := this h_nonconcentration f hf.left.left hf.right
  obtain ⟨α, β, η, hα, hαβ, hη, X₀osc, hosc⟩ := h_inherited;
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ m n : ℕ, X ≤ m → m < 2 * X → X ≤ n → n < 2 * X → |Real.log (f m) - Real.log (f n)| ≤ (Real.log β - Real.log α) / 2 := by
    exact hf.1.2 _ ( half_pos ( sub_pos.mpr ( Real.log_lt_log hα hαβ ) ) );
  -- Choose X := max (max X₀osc X₁) 1, so X ≥ X₀osc, X ≥ X₁, X ≥ 1.
  set X := max (max X₀osc X₁) 1 with hX;
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m ∈ {n | f n ≤ α * calF X} ∧ X ≤ m ∧ m < 2 * X := by
    exact exists_of_PP_pos X ( lt_of_lt_of_le hη ( hosc X ( by aesop ) ( by aesop ) |>.1 ) )
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p ∈ {n | β * calF X ≤ f n} ∧ X ≤ p ∧ p < 2 * X := by
    have := hosc X ( by aesop ) ( by aesop );
    exact exists_of_PP_pos X ( lt_of_lt_of_le hη this.2 );
  have h_log_diff : Real.log (f p) - Real.log (f m) ≥ Real.log β - Real.log α := by
    have h_log_diff : Real.log (f p) ≥ Real.log (β * calF X) ∧ Real.log (f m) ≤ Real.log (α * calF X) := by
      exact ⟨ Real.log_le_log ( mul_pos ( by linarith ) ( calF_pos _ ) ) hp.1, Real.log_le_log ( hf.1.1 _ ) hm.1 ⟩;
    rw [ Real.log_mul, Real.log_mul ] at h_log_diff <;> linarith [ show 0 < calF X from calF_pos X ];
  linarith [ abs_le.mp ( hX₁ X ( by aesop ) m p hm.2.1 hm.2.2 hp.2.1 hp.2.2 ), Real.log_lt_log hα hαβ ]

end Erdos731
end

-- === Erdos731.StripLargeSieveMult ===
section
/-!
# The local-multiplicity additive large sieve (`lem:multiplicity-ls`)

This file completes front (C) toward `thm:strip-variance` by deriving, from the
log-free additive large sieve `largeSieve_gallagher`, the two forms the strip
variance proof consumes:

* `largeSieve_primal` / `largeSieve_primal'` — the log-free **primal** additive
  large sieve: for `δ`-spaced frequencies `θ`,
  `∑_{M ≤ n < M+N} |∑_i c_i e(n θ_i)|² ≤ (δ⁻¹ + 2π N) ∑_i |c_i|²`.
* `largeSieve_mult` — the **local-multiplicity** large sieve
  (`lem:multiplicity-ls`): if the frequencies split into `Rn` classes, each
  `δ`-spaced, then
  `∑_{M ≤ n < M+N} |∑_i c_i e(n θ_i)|² ≤ Rn (δ⁻¹ + 2π N) ∑_i |c_i|²`.

`largeSieve_gallagher` proves the *dual* quadratic form (sum over frequencies of
squared exponential sums); the primal form is obtained by the `ℓ²`-operator-norm
duality `sq_sum_transpose_le`.
-/

namespace Erdos731.LargeSieve

open scoped BigOperators
open Real Complex

/-
**ℓ²→ℓ² operator-norm duality for a finite complex matrix.**
If the transpose quadratic form of `M` is bounded by `C`, so is the primal one.
(The nonzero singular values of `M` and `Mᵀ` coincide.)
-/
lemma sq_sum_transpose_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → κ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ b : ι → ℂ, ∑ k, ‖∑ i, M i k * b i‖ ^ 2 ≤ C * ∑ i, ‖b i‖ ^ 2) :
    ∀ c : κ → ℂ, ∑ i, ‖∑ k, M i k * c k‖ ^ 2 ≤ C * ∑ k, ‖c k‖ ^ 2 := by
  intro c
  set v : ι → ℂ := fun i => ∑ k, M i k * c k
  set S := ∑ i, ‖v i‖ ^ 2
  set w : κ → ℂ := fun k => ∑ i, (starRingEnd ℂ) (M i k) * v i
  have hS : S ≤ ‖∑ k, c k * (starRingEnd ℂ) (w k)‖ := by
    have hS : S = ‖∑ k, c k * (starRingEnd ℂ) (w k)‖ := by
      have hS_eq : ∑ i, v i * (starRingEnd ℂ) (v i) = ∑ k, c k * (starRingEnd ℂ) (w k) := by
        simp +zetaDelta at *;
        simp +decide only [Finset.sum_mul _ _ _, Finset.mul_sum _ _ _, mul_assoc];
        exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring )
      convert congr_arg Norm.norm hS_eq using 1;
      simp +decide [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
      norm_cast ; norm_num [ sq ];
      rw [ abs_of_nonneg ( Finset.sum_nonneg fun _ _ => mul_self_nonneg _ ) ] ; exact Finset.sum_congr rfl fun _ _ => by ring;
    exact hS.le;
  have h_cauchy_schwarz : S ≤ (∑ k, ‖c k‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ k, ‖w k‖ ^ 2) ^ (1 / 2 : ℝ) := by
    refine' le_trans hS _;
    rw [ ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow ];
    rw [ ← Real.sqrt_mul <| Finset.sum_nonneg fun _ _ => sq_nonneg _ ];
    refine' Real.le_sqrt_of_sq_le _;
    refine' le_trans ( pow_le_pow_left₀ ( norm_nonneg _ ) ( norm_sum_le _ _ ) 2 ) _;
    simp +zetaDelta at *;
    convert ( Finset.sum_mul_sq_le_sq_mul_sq _ _ _ ) using 3 ; simp +decide [ mul_comm, mul_assoc, Finset.mul_sum _ _ _, Finset.sum_mul ];
    · rw [ ← Complex.norm_conj ] ; simp +decide [ mul_comm, mul_left_comm] ;
    · infer_instance;
    · infer_instance;
  have h_w : ∑ k, ‖w k‖ ^ 2 ≤ C * S := by
    convert h ( fun i => starRingEnd ℂ ( v i ) ) using 1;
    · refine' Finset.sum_congr rfl fun k _ => _;
      rw [ ← Complex.norm_conj, map_sum ];
      simp +decide [ Complex.normSq, Complex.sq_norm ];
    · simp only [Complex.norm_conj, S];
  by_cases hS_zero : S = 0;
  · exact hS_zero.symm ▸ mul_nonneg hC ( Finset.sum_nonneg fun _ _ => sq_nonneg _ );
  · rw [ ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow ] at *;
    nlinarith [ show 0 < S from lt_of_le_of_ne ( Finset.sum_nonneg fun _ _ => sq_nonneg _ ) ( Ne.symm hS_zero ), Real.mul_self_sqrt ( show 0 ≤ ∑ k, ‖c k‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _ ), Real.mul_self_sqrt ( show 0 ≤ ∑ k, ‖w k‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _ ), Real.sqrt_nonneg ( ∑ k, ‖c k‖ ^ 2 ), Real.sqrt_nonneg ( ∑ k, ‖w k‖ ^ 2 ) ]

/-
**The log-free dual additive large sieve (general finite frequency index).**
Recast of `largeSieve_gallagher` with the frequency set indexed by an arbitrary
finite type and the block indexed over `ℕ`.
-/
theorem largeSieve_gallagher' (M N : ℕ) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsp : ∀ i j, i ≠ j → δ ≤ nid (θ i - θ j)) (b : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ Finset.Ico M (M + N), b n * e (n * θ i)‖ ^ 2)
      ≤ (δ⁻¹ + 2 * Real.pi * N) * ∑ n ∈ Finset.Ico M (M + N), ‖b n‖ ^ 2 := by
  convert largeSieve_gallagher ( M : ℤ ) N ( fun n => if n < 0 then 0 else b ( Int.toNat n ) ) ( Fintype.card ι ) ( fun i => θ ( Fintype.equivFin ι |>.symm i ) ) δ hδ hδ1 ( fun i j hij => ?_ ) using 1;
  · refine' Finset.sum_bij ( fun i _ => Fintype.equivFin ι i ) _ _ _ _ <;> simp +decide;
    · exact fun b => ⟨ _, Equiv.apply_symm_apply _ _ ⟩;
    · intro i;
      refine' congr_arg Norm.norm ( Finset.sum_bij ( fun n hn => n ) _ _ _ _ ) <;> simp +decide;
      · exact fun a ha₁ ha₂ => ⟨ ha₁, mod_cast ha₂ ⟩;
      · exact fun b hb₁ hb₂ => ⟨ Int.toNat b, ⟨ by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ], by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ] ⟩, by rw [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ] ⟩;
  · refine' congrArg _ ( Finset.sum_bij ( fun n hn => n ) _ _ _ _ ) <;> simp +decide;
    · exact fun a ha₁ ha₂ => ⟨ ha₁, mod_cast ha₂ ⟩;
    · exact fun b hb₁ hb₂ => ⟨ Int.toNat b, ⟨ by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ], by linarith [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ] ⟩, by rw [ Int.toNat_of_nonneg ( by linarith : 0 ≤ b ) ] ⟩;
    · grind;
  · exact hsp _ _ ( by simpa [ Fin.ext_iff ] using hij )

/-
**The log-free primal additive large sieve (finite index).**
For `δ`-spaced frequencies `θ : ι → ℝ` (`0 < δ ≤ 1`) and complex coefficients,
`∑_{M ≤ n < M+N} |∑_i c_i e(n θ_i)|² ≤ (δ⁻¹ + 2π N) ∑_i |c_i|²`.
-/
theorem largeSieve_primal' (M N : ℕ) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (cc : ι → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsp : ∀ i j, i ≠ j → δ ≤ nid (θ i - θ j)) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ i, cc i * e (n * θ i)‖ ^ 2)
      ≤ (δ⁻¹ + 2 * Real.pi * N) * ∑ i, ‖cc i‖ ^ 2 := by
  -- Convert the sums over `ρ` to sums over the finset via `Finset.sum_coe_sort`.
  set ρ := Finset.Ico M (M + N) with hρ_def
  set Mmat : ρ → ι → ℂ := fun p i => e ((p.val : ℝ) * θ i) with hMmat_def
  set C := δ⁻¹ + 2 * Real.pi * N with hC_def
  have hC_nonneg : 0 ≤ C := by
    positivity
  generalize_proofs at *;
  have h_transpose : ∀ (b : ρ → ℂ), ∑ i, ‖∑ p : ρ, Mmat p i * b p‖ ^ 2 ≤ C * ∑ p : ρ, ‖b p‖ ^ 2 := by
    intro b
    set b' : ℕ → ℂ := fun n => if h : n ∈ ρ then b ⟨n, h⟩ else 0 with hb'_def
    have hb'_sum : ∀ i, ∑ p : ρ, Mmat p i * b p = ∑ n ∈ ρ, b' n * e (n * θ i) := by
      intro i
      simp [Mmat, b'];
      refine' Finset.sum_bij ( fun x _ => x.val ) _ _ _ _ <;> simp +decide [ mul_comm ]
    have hb'_norm : ∑ p : ρ, ‖b p‖ ^ 2 = ∑ n ∈ ρ, ‖b' n‖ ^ 2 := by
      refine' Finset.sum_bij ( fun p hp => p ) _ _ _ _ <;> simp +decide [ hb'_def ]
    generalize_proofs at *;
    convert largeSieve_gallagher' M N θ δ hδ hδ1 hsp b' using 1 ; aesop ( simp_config := { singlePass := true } ) ;
    rw [ hb'_norm, hC_def ];
  convert sq_sum_transpose_le Mmat C hC_nonneg h_transpose cc using 1;
  rw [ ← Finset.sum_coe_sort ] ; simp +decide [ mul_comm, hMmat_def ] ;

/-
**The local-multiplicity additive large sieve (`lem:multiplicity-ls`).**
If the frequencies `θ : ι → ℝ` split, via a coloring `col : ι → Fin Rn`, into
`Rn` classes that are each `δ`-spaced, then
`∑_{M ≤ n < M+N} |∑_i c_i e(n θ_i)|² ≤ Rn (δ⁻¹ + 2π N) ∑_i |c_i|²`.
-/
theorem largeSieve_mult (M N : ℕ) {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (cc : ι → ℂ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (Rn : ℕ) (col : ι → Fin Rn)
    (hcol : ∀ (i j : ι), col i = col j → i ≠ j → δ ≤ nid (θ i - θ j)) :
    (∑ n ∈ Finset.Ico M (M + N), ‖∑ i, cc i * e (n * θ i)‖ ^ 2)
      ≤ (Rn : ℝ) * (δ⁻¹ + 2 * Real.pi * N) * ∑ i, ‖cc i‖ ^ 2 := by
  have h_step_C : ∑ n ∈ Finset.Ico M (M + N), ‖∑ i, cc i * e (n * θ i)‖ ^ 2 ≤ Rn * ∑ r : Fin Rn, ∑ n ∈ Finset.Ico M (M + N), ‖∑ i ∈ Finset.filter (fun i => col i = r) Finset.univ, cc i * e (n * θ i)‖ ^ 2 := by
    have h_stepB : ∀ n : ℕ, ‖∑ i, cc i * e (n * θ i)‖ ^ 2 ≤ Rn * ∑ r : Fin Rn, ‖∑ i ∈ Finset.filter (fun i => col i = r) Finset.univ, cc i * e (n * θ i)‖ ^ 2 := by
      intro n
      have h_sum : ∑ i, cc i * e (n * θ i) = ∑ r : Fin Rn, ∑ i ∈ Finset.filter (fun i => col i = r) Finset.univ, cc i * e (n * θ i) := by
        rw [ Finset.sum_fiberwise ];
      have h_cauchy_schwarz : ∀ (x : Fin Rn → ℂ), ‖∑ r, x r‖ ^ 2 ≤ Rn * ∑ r, ‖x r‖ ^ 2 := by
        intro x
        have h_cauchy_schwarz : ‖∑ r, x r‖ ^ 2 ≤ (∑ r : Fin Rn, ‖x r‖) ^ 2 := by
          exact pow_le_pow_left₀ ( norm_nonneg _ ) ( norm_sum_le _ _ ) _;
        refine h_cauchy_schwarz.trans ?_
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin Rn => (1 : ℝ)) (fun r => ‖x r‖)
      exact h_sum.symm ▸ h_cauchy_schwarz _;
    rw [ Finset.sum_comm ];
    simpa only [ Finset.mul_sum _ _ _ ] using Finset.sum_le_sum fun n hn => h_stepB n;
  -- Apply the primal large sieve to each color class.
  have h_step_D : ∀ r : Fin Rn, ∑ n ∈ Finset.Ico M (M + N), ‖∑ i ∈ Finset.filter (fun i => col i = r) Finset.univ, cc i * e (n * θ i)‖ ^ 2 ≤ (δ⁻¹ + 2 * Real.pi * N) * ∑ i ∈ Finset.filter (fun i => col i = r) Finset.univ, ‖cc i‖ ^ 2 := by
    intro r
    set S := Finset.filter (fun i => col i = r) Finset.univ with hS_def
    have hS_card : S.card ≤ Fintype.card ι := by
      exact Finset.card_le_univ _
    have hS_spaced : ∀ i j : S, i ≠ j → δ ≤ nid (θ i - θ j) := by
      grind
    have hS_primal : ∑ n ∈ Finset.Ico M (M + N), ‖∑ i : S, cc i * e (n * θ i)‖ ^ 2 ≤ (δ⁻¹ + 2 * Real.pi * N) * ∑ i : S, ‖cc i‖ ^ 2 := by
      convert largeSieve_primal' M N ( fun i : S => θ i ) ( fun i : S => cc i ) δ hδ hδ1 hS_spaced using 1
    exact (by
    convert hS_primal using 1;
    · exact Finset.sum_congr rfl fun _ _ => by rw [ ← Finset.sum_coe_sort ] ;
    · rw [ ← Finset.sum_coe_sort ]);
  refine le_trans h_step_C ?_;
  rw [ mul_assoc ];
  refine' mul_le_mul_of_nonneg_left ( le_trans ( Finset.sum_le_sum fun r _ => h_step_D r ) _ ) ( Nat.cast_nonneg _ );
  rw [ ← Finset.mul_sum _ _ _, Finset.sum_fiberwise ]

end Erdos731.LargeSieve
end

-- === Erdos731.StripFrequencySpacing ===
section
/-!
# Frequency spacing for the packet frequencies (`lem:frequency-injectivity`, spacing)

`Erdos731.theta_freq_injective` (in `StripVarianceComponents`) proves the
*injectivity* half of `lem:frequency-injectivity`: for `2K < p`, two digit
vectors giving the same truncated frequency modulo `1` are equal on levels
`1,…,d`.  This file proves the paper's stated *spacing* consequence:

> distinct frequencies for the same prime have circular distance at least `p^{-d}`.

The two ingredients are:

* `nid_intCast_div_ge` — for a positive denominator `q` and integer numerator `a`
  with `q ∤ a`, the nearest-integer distance of `a/q` is at least `1/q` (the
  fractional part is a nonzero multiple of `1/q`).
* `theta_freq_spacing` — combining `theta_freq_injective` (to see the frequency
  difference is nonintegral) with `nid_intCast_div_ge` at denominator `q = p^d`.
-/

namespace Erdos731

open scoped BigOperators
open Erdos731.LargeSieve

/-
**Nearest-integer distance of a rational with nonzero fractional part.**
If `0 < q` and `(q:ℤ) ∤ a`, then `1/q ≤ nid (a/q)`.
-/
theorem nid_intCast_div_ge (q : ℕ) (hq : 0 < q) (a : ℤ) (h : ¬ (q : ℤ) ∣ a) :
    (1 : ℝ) / q ≤ nid ((a : ℝ) / (q : ℝ)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, a = r * q + (a % q) := by
    exact ⟨ a / q, by rw [ Int.ediv_mul_add_emod ] ⟩;
  -- Since $a$ is not divisible by $q$, we have $|a/q - k| \geq 1/q$ for any integer $k$.
  have h_dist : ∀ k : ℤ, |(a : ℝ) / q - k| ≥ 1 / q := by
    intro k
    have h_dist : |(a : ℝ) - k * q| ≥ 1 := by
      exact mod_cast abs_pos.mpr ( show ( a - k * q : ℤ ) ≠ 0 from fun hk => h <| by use k; linarith );
    rw [ div_sub', abs_div ] <;> try positivity;
    simpa [ mul_comm, abs_of_pos ( by positivity : 0 < ( q : ℝ ) ) ] using div_le_div_of_nonneg_right h_dist ( by positivity : 0 ≤ ( q : ℝ ) );
  exact h_dist _

/-
**Packet frequency spacing** (`lem:frequency-injectivity`, spacing half).
For `0 < p` with `2K < p`, digit vectors `m, m'` with `|m j|, |m' j| ≤ K` that
differ at some level `1 ≤ j ≤ d` have truncated frequencies at nearest-integer
distance at least `p^{-d}`.
-/
theorem theta_freq_spacing (p : ℤ) (hp : 0 < p) (K : ℤ) (hK : 2 * K < p) (d : ℕ)
    (m m' : ℕ → ℤ) (hm : ∀ j, |m j| ≤ K) (hm' : ∀ j, |m' j| ≤ K)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ d ∧ m j ≠ m' j) :
    ((p : ℝ) ^ d)⁻¹
      ≤ nid (∑ j ∈ Finset.Icc 1 d, ((m j - m' j : ℤ) : ℝ) / (p : ℝ) ^ j) := by
  -- Let `S := ∑ j ∈ Finset.Icc 1 d, ((m j - m' j:ℤ):ℝ)/(p:ℝ)^j`.
  set S : ℝ := ∑ j ∈ Finset.Icc 1 d, ((m j - m' j:ℤ):ℝ)/(p:ℝ)^j;
  -- Let `N := ∑ j ∈ Finset.Icc 1 d, (m j - m' j) * p^(d - j)`.
  set N : ℤ := ∑ j ∈ Finset.Icc 1 d, (m j - m' j) * p^(d - j);
  -- By definition of $S$ and $N$, we have $S = N / p^d$.
  have hS : S = N / p ^ d := by
    simp +zetaDelta at *;
    rw [ Finset.sum_div _ _ _ ] ; refine' Finset.sum_congr rfl fun x hx => _ ; rw [ div_eq_div_iff ] <;> norm_cast <;> simp_all +decide [ ne_of_gt] ; ring_nf;
    simp +decide [ mul_assoc, ← pow_add, Nat.sub_add_cancel hx.2 ];
  -- Since $N$ is not divisible by $p^d$, we have $1 / p^d \leq nid(N / p^d)$.
  have hN_not_div : ¬(p ^ d : ℤ) ∣ N := by
    intro hN_div
    obtain ⟨k, hk⟩ := hN_div
    have h_cong : ∃ k : ℤ, S = k := by
      use k; rw [hS]; rw [hk]; field_simp; ring_nf;
      norm_cast;
    exact hne.elim fun j hj => hj.2.2 <| theta_freq_injective p hp K hK d m m' hm hm' h_cong j hj.1 hj.2.1;
  convert nid_intCast_div_ge ( p.toNat ^ d ) ( pow_pos ( by linarith [ Int.toNat_of_nonneg hp.le ] ) _ ) N _ using 1 <;> norm_num [ hS ];
  · norm_cast;
    grind;
  · rw [ ← Int.toNat_of_nonneg hp.le ] ; norm_cast;
  · rwa [ max_eq_left hp.le ]

end Erdos731
end
