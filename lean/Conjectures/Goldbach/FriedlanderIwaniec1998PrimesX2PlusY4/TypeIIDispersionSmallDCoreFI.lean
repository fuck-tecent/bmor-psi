import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSmallDBaseFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open GaussianChen

/-! ### Section 4: `gBoxAll` Grössencharacter Cancellation and Smooth Divisor Extraction -/

/-- Unfiltered `gBoxAll` prime-factored Grössencharacter cancellation (valid for ALL `(χ, m)`
with `χ ≠ 1 ∨ m ≠ 0`, with NO `IsCompatibleGrossenChar` hypothesis needed because incompatible
pairs collapse identically to `0`). -/
theorem norm_sum_gBoxAll_primeFactored_grossenM_le
    (A₀ B₀ : ℝ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ : ℕ) (α : ℕ → ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → (D₁ : ℝ) ≤ x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        ∀ (q : GaussianInt), q ≠ 0 → (gnorm q : ℝ) ≤ (Real.log x) ^ A₀ →
          ∀ (χ : GaussianChar q) (m : ℤ), (χ ≠ 1 ∨ m ≠ 0) →
            |(m : ℝ)| ≤ (Real.log x) ^ A₀ →
            ‖∑ z ∈ gBoxAll D₀ D₁,
                (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  gGrossenCharM χ m z‖ ≤
              C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
  obtain ⟨C, hC, hmain⟩ := sum_primeFactored_gBoxPrimary_grossenM_le A₀ B₀ hA₀ hB₀
  refine ⟨4 * C, by positivity, fun x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα q hq hq_le χ m hnt hm_le => ?_⟩
  have h1_norm : (1 : GaussianInt).norm = 1 := by rw [gnorm_eq]; norm_num
  have hcol := sum_gBoxAll_primitive_grossenM_collapse (D₁ := D₁) hD₀ α (w := (1 : GaussianInt)) (by rw [h1_norm]) χ m
  have hfiltA : (gBoxAll D₀ D₁).filter (fun z => IsPrimitive ((1 : GaussianInt) * z)) = gBoxAll D₀ D₁ := by
    rw [Finset.filter_eq_self]; intro z hz; rw [one_mul]; exact (mem_gBoxAll_iff.mp hz).1
  have hfiltP : (gBoxPrimary D₀ D₁).filter (fun z => IsPrimitive ((1 : GaussianInt) * z)) = gBoxPrimary D₀ D₁ := by
    rw [Finset.filter_eq_self]; intro z hz; rw [one_mul]; exact (mem_gBoxPrimary_iff.mp hz).2.1
  rw [hfiltA, hfiltP] at hcol
  simp only [one_mul, h1_norm, Int.cast_one, Real.one_rpow, Complex.ofReal_one, gGrossenCharM_one, mul_one] at hcol
  rw [hcol]
  split_ifs with hcompat
  · rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hbd := hmain x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα q hq hq_le χ m hcompat hnt hm_le (-(1 : ℝ) / 4)
      (by norm_num) (by norm_num)
    have hexp : (1 : ℝ) + -(1 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
    rw [hexp] at hbd
    calc 4 * ‖∑ z₀ ∈ gBoxPrimary D₀ D₁, _‖
        ≤ 4 * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀) := mul_le_mul_of_nonneg_left hbd (by norm_num)
      _ = 4 * C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by ring
  · rw [norm_zero]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity

/-- Exact residue-class cancellation on units `IsCoprime z q`:
if `f : GMod q → ℂ` has zero average over units `r ∈ (GMod q)ˣ` (or `m ≠ 0`), then the
`gBoxAll`-sum weighted by `α(N(z)) * N(z)^(-1/4) * f(z mod q) * gAngCharM m z` cancels
by `1 / (log x)^B₀`! -/
theorem norm_sum_gBoxAll_mod_mul_grossenM_le
    (A₀ B₀ : ℝ) (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
      ∀ (D₀ D₁ : ℕ) (α : ℕ → ℝ),
        2 ≤ D₀ → D₀ ≤ D₁ → (D₁ : ℝ) ≤ x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D₀ D₁ α →
        ∀ (q : GaussianInt) (hq : q ≠ 0) [Fintype (GaussianChen.GMod q)],
          (gnorm q : ℝ) ≤ (Real.log x) ^ A₀ →
          ∀ (f : GaussianChen.GMod q → ℂ) (M_f : ℝ), 0 ≤ M_f → (∀ r, ‖f r‖ ≤ M_f) →
            ∀ (m : ℤ), |(m : ℝ)| ≤ (Real.log x) ^ A₀ →
              ((∑ r ∈ (Finset.univ : Finset (GaussianChen.GMod q)).filter IsUnit, f r) = 0 ∨ m ≠ 0) →
              ‖∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCoprime z q),
                  (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                    f (GaussianChen.gModMk q z) * gAngCharM m z‖ ≤
                C * M_f * (gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
  obtain ⟨C, hC, hbox⟩ := norm_sum_gBoxAll_primeFactored_grossenM_le A₀ B₀ hA₀ hB₀
  refine ⟨C, hC, fun x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα q hq _ hq_le f M_f hMf hf_bd m hm_le hzero_or_m => ?_⟩
  letI : Fintype (GaussianChen.GaussianChar q) := Fintype.ofFinite _
  -- Expand `if IsCoprime z q then f (gModMk q z) else 0` via character orthogonality on `(GMod q)ˣ`!
  set Uq := (Finset.univ : Finset (GaussianChen.GMod q)).filter IsUnit
  have hphi_pos : 0 < GaussianChen.gPhi q := by
    letI : Fintype (GaussianChen.GMod q)ˣ := Fintype.ofFinite _
    rw [← GaussianChen.card_gMod_units hq]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hphi_ne : (GaussianChen.gPhi q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hchar_expand : ∀ z : GaussianInt,
      (if IsCoprime z q then f (GaussianChen.gModMk q z) else 0) =
      (1 / (GaussianChen.gPhi q : ℂ)) *
        ∑ χ : GaussianChen.GaussianChar q,
          (∑ r ∈ Uq, f r * χ⁻¹ r) * GaussianChen.gCharEval χ z := by
    intro z
    have hrew : (1 / (GaussianChen.gPhi q : ℂ)) *
        ∑ χ : GaussianChen.GaussianChar q, (∑ r ∈ Uq, f r * χ⁻¹ r) * GaussianChen.gCharEval χ z =
        ∑ r ∈ Uq, f r * ((1 / (GaussianChen.gPhi q : ℂ)) *
          ∑ χ : GaussianChen.GaussianChar q, χ⁻¹ r * GaussianChen.gCharEval χ z) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hrew]
    have hinner : ∀ r ∈ Uq,
        (1 / (GaussianChen.gPhi q : ℂ)) * ∑ χ : GaussianChen.GaussianChar q, χ⁻¹ r * GaussianChen.gCharEval χ z =
        if r = GaussianChen.gModMk q z then 1 else 0 := by
      intro r hr
      have hu : IsUnit r := (Finset.mem_filter.mp hr).2
      have hsum := GaussianChen.sum_gaussianChar_inv_mul hq hu (GaussianChen.gModMk q z)
      change (1 / (GaussianChen.gPhi q : ℂ)) * ∑ χ : GaussianChen.GaussianChar q, χ⁻¹ r * χ (GaussianChen.gModMk q z) = _
      rw [hsum]; split_ifs <;> simp [hphi_ne]
    have hsum_r : ∑ r ∈ Uq, f r * (if r = GaussianChen.gModMk q z then (1 : ℂ) else 0) =
        if GaussianChen.gModMk q z ∈ Uq then f (GaussianChen.gModMk q z) else 0 := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl (fun r hr => by rw [hinner r hr]), hsum_r]
    have hmem_iff : GaussianChen.gModMk q z ∈ Uq ↔ IsCoprime z q := by
      simp only [Uq, Finset.mem_filter, Finset.mem_univ, true_and, GaussianChen.isUnit_gModMk_iff]
    by_cases h : IsCoprime z q
    · rw [if_pos h, if_pos (hmem_iff.mpr h)]
    · rw [if_neg h, if_neg (mt hmem_iff.mp h)]
  have hswap :
      (∑ z ∈ (gBoxAll D₀ D₁).filter (fun z => IsCoprime z q),
          (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            f (GaussianChen.gModMk q z) * gAngCharM m z) =
      (1 / (GaussianChen.gPhi q : ℂ)) *
        ∑ χ : GaussianChen.GaussianChar q,
          (∑ r ∈ Uq, f r * χ⁻¹ r) *
            ∑ z ∈ gBoxAll D₀ D₁,
              (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM χ m z := by
    rw [Finset.sum_filter]
    have hterm : ∀ z ∈ gBoxAll D₀ D₁,
        (if IsCoprime z q then
          (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            f (GaussianChen.gModMk q z) * gAngCharM m z
        else 0) =
        (1 / (GaussianChen.gPhi q : ℂ)) *
          ∑ χ : GaussianChen.GaussianChar q,
            (∑ r ∈ Uq, f r * χ⁻¹ r) *
              ((α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM χ m z) := by
      intro z _
      have hc := hchar_expand z
      have hite : (if IsCoprime z q then
          (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            f (GaussianChen.gModMk q z) * gAngCharM m z else 0) =
          (if IsCoprime z q then f (GaussianChen.gModMk q z) else 0) *
            ((α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM m z) := by
        split_ifs <;> ring
      rw [hite, hc, mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
      unfold gGrossenCharM; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hUq_mem : ∀ r : GaussianChen.GMod q, r ∈ Uq ↔ IsUnit r := fun r => by
    simp only [Uq, Finset.mem_filter, Finset.mem_univ, true_and]
  have hUq_card : Uq.card = GaussianChen.gPhi q := by
    letI : Fintype (GaussianChen.GMod q)ˣ := Fintype.ofFinite _
    rw [← GaussianChen.card_gMod_units hq, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ((hUq_mem x.1).mp x.2).unit,
      fun u => ⟨(u : GaussianChen.GMod q), (hUq_mem _).mpr u.isUnit⟩,
      fun x => by ext; simp, fun u => by ext; simp⟩
  have hchar_card : (Finset.univ : Finset (GaussianChen.GaussianChar q)).card ≤ gnorm q := by
    letI : Fintype (GaussianChen.GMod q)ˣ := Fintype.ofFinite _
    have h1 : (Finset.univ : Finset (GaussianChen.GaussianChar q)).card = GaussianChen.gPhi q := by
      rw [Finset.card_univ, GaussianChen.card_gaussianChar hq]
    rw [h1, ← GaussianChen.card_gMod_units hq]
    have h2 : Fintype.card (GaussianChen.GMod q)ˣ ≤ Fintype.card (GaussianChen.GMod q) :=
      Fintype.card_le_of_injective (fun u => (u : GaussianChen.GMod q)) Units.val_injective
    rwa [GaussianChen.card_gMod hq] at h2
  have hper_χ : ∀ χ : GaussianChen.GaussianChar q,
      ‖(∑ r ∈ Uq, f r * χ⁻¹ r) *
        ∑ z ∈ gBoxAll D₀ D₁,
          (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            gGrossenCharM χ m z‖ ≤
      ((GaussianChen.gPhi q : ℝ) * M_f) * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀) := by
    intro χ
    by_cases hnt : χ ≠ 1 ∨ m ≠ 0
    · rw [norm_mul]
      have hc1 : ‖∑ r ∈ Uq, f r * χ⁻¹ r‖ ≤ (GaussianChen.gPhi q : ℝ) * M_f := by
        calc ‖∑ r ∈ Uq, f r * χ⁻¹ r‖
            ≤ ∑ r ∈ Uq, ‖f r * χ⁻¹ r‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ Uq, M_f := Finset.sum_le_sum fun r hr => by
              rw [norm_mul]
              have hunit : IsUnit r := (hUq_mem r).mp hr
              have hχ1 : ‖χ⁻¹ r‖ = 1 := by
                letI : Fintype (GaussianChen.GMod q)ˣ := Fintype.ofFinite _
                rcases hunit with ⟨u, rfl⟩
                have hpow : (χ⁻¹ (u : GaussianChen.GMod q)) ^ (Fintype.card (GaussianChen.GMod q)ˣ) = 1 := by
                  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
                have hnpow : ‖χ⁻¹ (u : GaussianChen.GMod q)‖ ^ (Fintype.card (GaussianChen.GMod q)ˣ) = 1 := by
                  rw [← norm_pow, hpow, norm_one]
                have hpos_card : 0 < Fintype.card (GaussianChen.GMod q)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
                exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos_card.ne').mp hnpow
              rw [hχ1, mul_one]; exact hf_bd r
          _ = (GaussianChen.gPhi q : ℝ) * M_f := by rw [Finset.sum_const, nsmul_eq_mul, hUq_card]
      have hc2 : ‖∑ z ∈ gBoxAll D₀ D₁, _‖ ≤
          C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ :=
        hbox x hx D₀ D₁ α hD₀ hD₀₁ hD₁x hα q hq hq_le χ m hnt hm_le
      exact mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
    · push Not at hnt
      rcases hnt with ⟨rfl, rfl⟩
      have hzero : ∑ r ∈ Uq, f r * (1 : GaussianChen.GaussianChar q)⁻¹ r = 0 := by
        have hf0 : ∑ r ∈ Uq, f r = 0 := hzero_or_m.resolve_right (by simp)
        rw [← hf0]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [inv_one, MulChar.one_apply ((hUq_mem r).mp hr), mul_one]
      rw [hzero, zero_mul, norm_zero]
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
  have hsum_bd : ‖∑ χ : GaussianChen.GaussianChar q,
        (∑ r ∈ Uq, f r * χ⁻¹ r) *
          ∑ z ∈ gBoxAll D₀ D₁,
            (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
              gGrossenCharM χ m z‖ ≤
      (gnorm q : ℝ) * ((GaussianChen.gPhi q : ℝ) * M_f * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀)) := by
    calc ‖∑ χ : GaussianChen.GaussianChar q,
          (∑ r ∈ Uq, f r * χ⁻¹ r) *
            ∑ z ∈ gBoxAll D₀ D₁,
              (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                gGrossenCharM χ m z‖
        ≤ ∑ χ : GaussianChen.GaussianChar q,
            ‖(∑ r ∈ Uq, f r * χ⁻¹ r) *
              ∑ z ∈ gBoxAll D₀ D₁,
                (α z.norm.toNat : ℂ) * (((z.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
                  gGrossenCharM χ m z‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : GaussianChen.GaussianChar q,
            ((GaussianChen.gPhi q : ℝ) * M_f) * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀) :=
          Finset.sum_le_sum fun χ _ => hper_χ χ
      _ = ((Finset.univ : Finset (GaussianChen.GaussianChar q)).card : ℝ) *
            ((GaussianChen.gPhi q : ℝ) * M_f * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (gnorm q : ℝ) * ((GaussianChen.gPhi q : ℝ) * M_f * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hchar_card) ?_
          have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
          positivity
  have hphiR_pos : (0 : ℝ) < (GaussianChen.gPhi q : ℝ) := by exact_mod_cast hphi_pos
  calc 1 / (GaussianChen.gPhi q : ℝ) * ‖∑ χ : GaussianChen.GaussianChar q, _‖
      ≤ 1 / (GaussianChen.gPhi q : ℝ) *
          ((gnorm q : ℝ) * ((GaussianChen.gPhi q : ℝ) * M_f * (C * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C * M_f * (gnorm q : ℝ) * (D₁ : ℝ) ^ ((3 : ℝ) / 4) / (Real.log x) ^ B₀ := by
        field_simp [hphiR_pos.ne']

/-! ### Section 5: Orbit-Invariant Zero Mean, `localF2 = localS2Mod / p^(2e)` Bridge, and Universal Bound -/

/-- **Orbit-Invariant Exact Zero-Mean Theorem**:
for ANY odd prime `p`, `e ≥ 1`, primitive `u₁ mod p^e`, and ANY subset `P ⊆ Prim(ZMod(p^e)^2)`
that is invariant under `(ZMod (p^e))ˣ`-scaling and depends only on `u₂ mod p`,
`∑_{u₂ ∈ P} localS2Mod p e u₁ u₂ = ∑_{u₂ ∈ P} localS0Mod p e u₁ u₂`. -/
theorem sum_localS2Mod_eq_sum_localS0Mod_orbit {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (u₁ : ZMod (p ^ e) × ZMod (p ^ e)) (hu₁ : isPrimModP p e u₁)
    (P : Finset (ZMod (p ^ e) × ZMod (p ^ e)))
    (hP_prim : ∀ u₂ ∈ P, isPrimModP p e u₂)
    (hP_unit : ∀ (t : (ZMod (p ^ e))ˣ) (u₂ : ZMod (p ^ e) × ZMod (p ^ e)),
      u₂ ∈ P → ((t : ZMod (p ^ e)) * u₂.1, (t : ZMod (p ^ e)) * u₂.2) ∈ P)
    (hP_modp : ∀ u u' : ZMod (p ^ e) × ZMod (p ^ e),
      u.1.val % p = u'.1.val % p → u.2.val % p = u'.2.val % p → (u ∈ P ↔ u' ∈ P)) :
    (∑ u₂ ∈ P, localS2Mod p e u₁ u₂) = ∑ u₂ ∈ P, localS0Mod p e u₁ u₂ := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  set W₁ := Finset.univ.filter (fun w : ZMod (p ^ e) × ZMod (p ^ e) =>
    isPrimModP p e w ∧ isPrimModP p e (gMulModPair p e w u₁))
  let U : (ZMod (p ^ e) × ZMod (p ^ e)) → Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
    fun w => P.filter (fun u₂ => isPrimModP p e (gMulModPair p e w u₂))
  have hswap2 : (∑ u₂ ∈ P, localS2Mod p e u₁ u₂) =
      ∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
        (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) := by
    unfold localS2Mod
    simp_rw [Finset.mul_sum]
    have hlhs : (∑ u₂ ∈ P, ∑ w ∈ validWModPair p e u₁ u₂,
        (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
          (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) =
        ∑ u₂ ∈ P, ∑ w ∈ W₁,
          if isPrimModP p e (gMulModPair p e w u₂) then
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)
          else 0 := by
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp [validWModPair, W₁, and_assoc]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  have hswap0 : (∑ u₂ ∈ P, localS0Mod p e u₁ u₂) = ∑ w ∈ W₁, ((U w).card : ℤ) := by
    unfold localS0Mod
    have hlhs : (∑ u₂ ∈ P, ((validWModPair p e u₁ u₂).card : ℤ)) =
        ∑ u₂ ∈ P, ∑ w ∈ W₁, if isPrimModP p e (gMulModPair p e w u₂) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [validWModPair, W₁, and_assoc]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hprim_modp : ∀ (a a' b b' : ZMod (p ^ e) × ZMod (p ^ e)),
      a.1.val % p = a'.1.val % p → a.2.val % p = a'.2.val % p →
      b.1.val % p = b'.1.val % p → b.2.val % p = b'.2.val % p →
      (isPrimModP p e (gMulModPair p e a b) ↔ isPrimModP p e (gMulModPair p e a' b')) := by
    intro a a' b b' ha1 ha2 hb1 hb2
    have hf : ∀ x y : ZMod (p ^ e), x.val % p = y.val % p →
        ZMod.castHom hdvd (ZMod p) x = ZMod.castHom hdvd (ZMod p) y := by
      intro x y hxy
      have hx : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast (ZMod.castHom hdvd (ZMod p)) x.val
      have hy : ZMod.castHom hdvd (ZMod p) y = (y.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        exact map_natCast (ZMod.castHom hdvd (ZMod p)) y.val
      rw [hx, hy, ZMod.natCast_eq_natCast_iff']; exact hxy
    simp only [isPrimModP, p_dvd_zmod_val_iff he, gMulModPair, map_sub, map_add, map_mul,
      hf a.1 a'.1 ha1, hf a.2 a'.2 ha2, hf b.1 b'.1 hb1, hf b.2 b'.2 hb2]
  have hprim_unit_mul : ∀ (t : (ZMod (p ^ e))ˣ) (a b : ZMod (p ^ e) × ZMod (p ^ e)),
      isPrimModP p e (gMulModPair p e ((t : ZMod (p ^ e)) * a.1, (t : ZMod (p ^ e)) * a.2) b) ↔
      isPrimModP p e (gMulModPair p e a b) := by
    intro t a b
    have heq : gMulModPair p e ((t : ZMod (p ^ e)) * a.1, (t : ZMod (p ^ e)) * a.2) b =
        ((t : ZMod (p ^ e)) * (gMulModPair p e a b).1, (t : ZMod (p ^ e)) * (gMulModPair p e a b).2) := by
      unfold gMulModPair; ext <;> ring
    rw [heq]; exact isPrimModP_unit_mul hp he t (gMulModPair p e a b)
  have hlift : ∀ u : ZMod (p ^ e) × ZMod (p ^ e), isPrimModP p e u →
      ∃ z : GaussianInt, zToModPair p e z = u ∧ ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
    intro u hu
    refine ⟨⟨(u.1.val : ℤ), (u.2.val : ℤ)⟩, by unfold zToModPair; ext <;> simp, ?_⟩
    rintro ⟨h1, h2⟩; exact hu ⟨Int.natCast_dvd_natCast.mp h1, Int.natCast_dvd_natCast.mp h2⟩
  have hinner : ∀ w ∈ W₁,
      (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) = ((U w).card : ℤ) := by
    intro w hw
    obtain ⟨zw, hzw_eq, hzw_prim⟩ := hlift w (Finset.mem_filter.mp hw).2.1
    have hrew : (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ)) =
        ∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModP p e u₂ zw).2 : ℤ) :=
      Finset.sum_congr rfl fun u₂ _ => by rw [gMulModPair_comm, ← hzw_eq, gMulModPair_zToModPair]
    rw [hrew]
    refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hzw_prim (U w) ?_ ?_
    · intro t u₂ hu₂
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂P, hwu₂⟩
      refine Finset.mem_filter.mpr ⟨hP_unit t u₂ hu₂P, ?_⟩
      rw [gMulModPair_comm] at hwu₂ ⊢; exact (hprim_unit_mul t u₂ w).mpr hwu₂
    · intro u u' h1 h2
      simp only [U, Finset.mem_filter, hP_modp u u' h1 h2, hprim_modp w w u u' rfl rfl h1 h2]
  rw [hswap2, hswap0]
  have hstep2 : (∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) *
      (∑ u₂ ∈ U w, (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℤ))) =
      ∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) * ((U w).card : ℤ) :=
    Finset.sum_congr rfl fun w hw => by rw [hinner w hw]
  rw [hstep2]
  obtain ⟨z₁, hz₁_eq, hz₁_prim⟩ := hlift u₁ hu₁
  set N := (p ^ e) ^ 2 + 1
  have hcard_lt : ∀ w ∈ W₁, (U w).card ∈ Finset.range N := fun w _ => by
    rw [Finset.mem_range]
    have hle : (U w).card ≤ Fintype.card (ZMod (p ^ e) × ZMod (p ^ e)) := Finset.card_le_univ _
    rw [Fintype.card_prod, ZMod.card] at hle
    have : p ^ e * p ^ e = (p ^ e) ^ 2 := by ring
    omega
  have hfiber_lhs : (∑ w ∈ W₁, (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℤ) * ((U w).card : ℤ)) =
      ∑ n ∈ Finset.range N, (n : ℤ) *
        (∑ w ∈ W₁.filter (fun w => (U w).card = n), (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_lt]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => by
      rw [(Finset.mem_filter.mp hw).2, ← hz₁_eq, gMulModPair_zToModPair, mul_comm]
  have hfiber_rhs : (∑ w ∈ W₁, ((U w).card : ℤ)) =
      ∑ n ∈ Finset.range N, (n : ℤ) * ((W₁.filter (fun w => (U w).card = n)).card : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcard_lt]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcongr : (∑ w ∈ W₁.filter (fun w => (U w).card = n), ((U w).card : ℤ)) =
        ∑ _w ∈ W₁.filter (fun w => (U w).card = n), (n : ℤ) :=
      Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfiber_lhs, hfiber_rhs]
  refine Finset.sum_congr rfl fun n _ => congrArg ((n : ℤ) * ·) ?_
  refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hz₁_prim
    (W₁.filter (fun w => (U w).card = n)) ?_ ?_
  · intro t w hw
    rcases Finset.mem_filter.mp hw with ⟨hw1, hcard⟩
    rcases Finset.mem_filter.mp hw1 with ⟨_, hw_prim, hwu1⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isPrimModP_unit_mul hp he t w).mpr hw_prim, (hprim_unit_mul t w u₁).mpr hwu1⟩, ?_⟩
    have hUeq : U ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2) = U w := by
      ext u₂; simp only [U, Finset.mem_filter]; exact and_congr_right fun _ => hprim_unit_mul t w u₂
    rw [hUeq, hcard]
  · intro w w' h1 h2
    have hUeq : U w = U w' := by
      ext u₂; simp only [U, Finset.mem_filter]; exact and_congr_right fun _ => hprim_modp w w' u₂ u₂ h1 h2 rfl rfl
    have hp1 : isPrimModP p e w ↔ isPrimModP p e w' := by simp only [isPrimModP, Nat.dvd_iff_mod_eq_zero, h1, h2]
    simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and, hp1, hprim_modp w w' u₁ u₁ h1 h2 rfl rfl, hUeq]

/-- Exact identity `localF0 P₀ z₁ z₂ p = (localS0Mod p e (z₁ mod p^e) (z₂ mod p^e)) / (p^e)^2`
for EVERY odd prime `p ≤ P₀`, `e ≥ 1`, and primitive `z₁, z₂`. -/
theorem localF0_eq_localS0Mod_div {P₀ p e : ℕ} (hp : p.Prime) (hle : p ≤ P₀) (he : 1 ≤ e)
    [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) :
    localF0 P₀ z₁ z₂ p =
      (localS0Mod p e (zToModPair p e z₁) (zToModPair p e z₂) : ℝ) / ((p ^ e : ℝ) ^ 2) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let : NeZero (p ^ 1) := ⟨by positivity⟩
  have hdvd1 : p ^ 1 ∣ p ^ e := Nat.pow_dvd_pow p he
  set π := ZMod.castHom hdvd1 (ZMod (p ^ 1))
  -- Lift count from `ZMod (p^1) × ZMod (p^1)` to `ZMod (p^e) × ZMod (p^e)` by factor `(p^(e-1))^2`
  have hlift : ∀ S₁ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1)),
      ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w => (π w.1, π w.2) ∈ S₁)).card =
      (p ^ (e - 1)) ^ 2 * S₁.card := by
    intro S₁
    have hpe : p ^ e = p * p ^ (e - 1) := by
      have : e = 1 + (e - 1) := by omega
      conv_lhs => rw [this, pow_add, pow_one]
    have hbij : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w => (π w.1, π w.2) ∈ S₁)).card =
        ((Finset.range (p ^ (e - 1)) ×ˢ Finset.range (p ^ (e - 1))) ×ˢ S₁).card := by
      refine Finset.card_bij (fun w _ => ((w.1.val / p, w.2.val / p), (π w.1, π w.2))) ?_ ?_ ?_
      · intro w hw
        have h1 : w.1.val < p * p ^ (e - 1) := by rw [← hpe]; exact ZMod.val_lt w.1
        have h2 : w.2.val < p * p ^ (e - 1) := by rw [← hpe]; exact ZMod.val_lt w.2
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul h1),
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul h2)⟩,
          (Finset.mem_filter.mp hw).2⟩
      · intro w₁ _ w₂ _ heq
        have hq1 : w₁.1.val / p = w₂.1.val / p := congrArg (fun x => x.1.1) heq
        have hq2 : w₁.2.val / p = w₂.2.val / p := congrArg (fun x => x.1.2) heq
        have hr : ∀ a b : ZMod (p ^ e), π a = π b → a.val % p = b.val % p := by
          intro a b hab
          have h1 : (a.val : ZMod (p ^ 1)) = (b.val : ZMod (p ^ 1)) := by
            simpa [π, ZMod.natCast_zmod_val] using hab
          simpa [pow_one] using (ZMod.natCast_eq_natCast_iff' a.val b.val (p ^ 1)).mp h1
        have hr1 := hr w₁.1 w₂.1 (congrArg (fun x => x.2.1) heq)
        have hr2 := hr w₁.2 w₂.2 (congrArg (fun x => x.2.2) heq)
        exact Prod.ext
          (ZMod.val_injective _ (by rw [← Nat.div_add_mod w₁.1.val p, ← Nat.div_add_mod w₂.1.val p, hq1, hr1]))
          (ZMod.val_injective _ (by rw [← Nat.div_add_mod w₁.2.val p, ← Nat.div_add_mod w₂.2.val p, hq2, hr2]))
      · rintro ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hq, hr⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hq1_lt := Finset.mem_range.mp hq1
        have hq2_lt := Finset.mem_range.mp hq2
        have hr1_lt : r1.val < p := by simpa [pow_one] using ZMod.val_lt r1
        have hr2_lt : r2.val < p := by simpa [pow_one] using ZMod.val_lt r2
        set w1 : ZMod (p ^ e) := ((p * q1 + r1.val : ℕ) : ZMod (p ^ e))
        set w2 : ZMod (p ^ e) := ((p * q2 + r2.val : ℕ) : ZMod (p ^ e))
        have hw1_lt : p * q1 + r1.val < p ^ e := by rw [hpe]; nlinarith
        have hw2_lt : p * q2 + r2.val < p ^ e := by rw [hpe]; nlinarith
        have hval1 : w1.val = p * q1 + r1.val := ZMod.val_natCast_of_lt hw1_lt
        have hval2 : w2.val = p * q2 + r2.val := ZMod.val_natCast_of_lt hw2_lt
        have hπ1 : π w1 = r1 := by
          dsimp only [w1]; rw [map_natCast]; simp only [Nat.cast_add, Nat.cast_mul]
          have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff]; simp
          rw [hp0, zero_mul, zero_add, ZMod.natCast_zmod_val]
        have hπ2 : π w2 = r2 := by
          dsimp only [w2]; rw [map_natCast]; simp only [Nat.cast_add, Nat.cast_mul]
          have hp0 : (p : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff]; simp
          rw [hp0, zero_mul, zero_add, ZMod.natCast_zmod_val]
        refine ⟨(w1, w2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hπ1, hπ2]; exact hr⟩, ?_⟩
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext hπ1 hπ2)
        · rw [hval1, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
        · rw [hval2, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
  -- Equivalence between `validWModPair p e` and the lifted `S₁` set
  set S₁ := (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter (fun w =>
    isPrimModP p 1 w ∧
    (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
    (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))
  have hvalid_eq : validWModPair p e (zToModPair p e z₁) (zToModPair p e z₂) =
      Finset.univ.filter (fun w : ZMod (p ^ e) × ZMod (p ^ e) => (π w.1, π w.2) ∈ S₁) := by
    have hdvd_p : ∀ (x : ZMod (p ^ e)), p ∣ x.val ↔ p ∣ (π x).val := by
      intro x
      have h1 : (π x).val = x.val % p := by
        have h2 : π x = (x.val : ZMod (p ^ 1)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast π x.val
        rw [h2, ZMod.val_natCast, pow_one]
      rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
    have hmul_π : ∀ (w : ZMod (p ^ e) × ZMod (p ^ e)) (z : GaussianInt),
        π (gMulModP p e w z).2 = (gMulModP p 1 (π w.1, π w.2) z).2 := by
      intro w z; unfold gMulModP; simp only [map_add, map_mul, map_intCast]
    ext w
    unfold validWModPair
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, gMulModPair_zToModPair]
    dsimp only [S₁]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hp_w : isPrimModP p e w ↔ isPrimModP p 1 (π w.1, π w.2) := by
      simp only [isPrimModP, hdvd_p]
    have hp_z1 : isPrimModP p e (gMulModP p e w z₁) ↔
        (if (p : ℤ) ∣ z₁.norm then ¬ p ∣ (gMulModP p 1 (π w.1, π w.2) z₁).2.val else isPrimModP p 1 (π w.1, π w.2)) := by
      by_cases hn : (p : ℤ) ∣ z₁.norm
      · rw [if_pos hn, isPrimModP_gMulModP_iff_of_dvd_norm hp he hn, hdvd_p, hmul_π]
      · rw [if_neg hn, isPrimModP_gMulModP_iff_of_not_dvd_norm hp he hn, hp_w]
    have hp_z2 : isPrimModP p e (gMulModP p e w z₂) ↔
        (if (p : ℤ) ∣ z₂.norm then ¬ p ∣ (gMulModP p 1 (π w.1, π w.2) z₂).2.val else isPrimModP p 1 (π w.1, π w.2)) := by
      by_cases hn : (p : ℤ) ∣ z₂.norm
      · rw [if_pos hn, isPrimModP_gMulModP_iff_of_dvd_norm hp he hn, hdvd_p, hmul_π]
      · rw [if_neg hn, isPrimModP_gMulModP_iff_of_not_dvd_norm hp he hn, hp_w]
    rw [hp_w, hp_z1, hp_z2]
    by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm <;> simp [h1, h2] <;> tauto
  -- Compare `S₁.card` with `localF0`!
  have hS1_eq : (S₁.card : ℝ) / (p : ℝ) ^ 2 = localF0 P₀ z₁ z₂ p := by
    set S_all := (Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).filter (fun w =>
      (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
      (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))
    have h0_not_prim : ¬ isPrimModP p 1 ((0 : ZMod (p ^ 1)), (0 : ZMod (p ^ 1))) := by
      unfold isPrimModP; simp
    have hprim_iff : ∀ w : ZMod (p ^ 1) × ZMod (p ^ 1), isPrimModP p 1 w ↔ w ≠ (0, 0) := by
      intro w
      have h0 : ∀ x : ZMod (p ^ 1), p ∣ x.val ↔ x = 0 := fun x => by
        have hlt : x.val < p := by simpa [pow_one] using ZMod.val_lt x
        exact ⟨fun hd => ZMod.val_injective _ (by simpa using Nat.eq_zero_of_dvd_of_lt hd hlt),
               fun h => by rw [h, ZMod.val_zero]; exact dvd_zero p⟩
      simp only [isPrimModP, h0, ne_eq, Prod.ext_iff]
    have hS1_erase : S₁ = S_all.erase (0, 0) := by
      ext w; simp only [S₁, S_all, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hprim_iff]
    have h0_mem : ((0 : ZMod (p ^ 1)), (0 : ZMod (p ^ 1))) ∈ S_all ↔
        ¬ ((p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm) := by
      dsimp only [S_all]; rw [Finset.mem_filter]; simp [gMulModP, not_or]
    unfold localF0 localS0Factor
    simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte]
    by_cases hnorm : (p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm
    · rw [if_pos hnorm, sub_zero, hS1_erase, Finset.erase_eq_of_notMem (fun hm => (h0_mem.mp hm) hnorm)]
    · rw [if_neg hnorm, hS1_erase, Finset.card_erase_of_mem (h0_mem.mpr hnorm)]
      have hpos_card : 1 ≤ S_all.card := Finset.card_pos.mpr ⟨(0, 0), h0_mem.mpr hnorm⟩
      rw [Nat.cast_sub hpos_card, Nat.cast_one, sub_div]
  have hpe_R : ((p ^ e : ℕ) : ℝ) = (p : ℝ) * ((p ^ (e - 1) : ℕ) : ℝ) := by
    have : p ^ e = p * p ^ (e - 1) := by
      have h1 : e = 1 + (e - 1) := by omega
      conv_lhs => rw [h1, pow_add, pow_one]
    exact_mod_cast this
  rw [← hS1_eq]
  unfold localS0Mod
  rw [hvalid_eq, hlift S₁, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) by simpa [Nat.cast_pow] using hpe_R]
  have hp_pow_ne : (p : ℝ) ^ (e - 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp [hp_ne, hp_pow_ne]

set_option maxHeartbeats 600000 in
/-- Exact identity `localF2 P₀ z₁ z₂ p = (localS2Mod p e (z₁ mod p^e) (z₂ mod p^e)) / (p^e)^2`
whenever `p ≤ P₀` is an odd prime, `1 ≤ e`, `z₁, z₂` are primitive, and `¬ (p^e ∣ gCross z₁ z₂)`. -/
theorem localF2_eq_localS2Mod_div {P₀ p e : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ P₀) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂)
    (hnd : ¬ ((p ^ e : ℕ) : ℤ) ∣ gCross z₁ z₂) :
    localF2 P₀ z₁ z₂ p =
      (localS2Mod p e (zToModPair p e z₁) (zToModPair p e z₂) : ℝ) / ((p ^ e : ℝ) ^ 2) := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcross_ne : gCross z₁ z₂ ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
  set e₀ := padicValNat p (gCross z₁ z₂).natAbs
  have he₀_lt : e₀ < e := by
    by_contra hge; push_neg at hge
    apply hnd
    refine Int.natCast_dvd.mpr (dvd_trans (Nat.pow_dvd_pow p hge) ?_)
    rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hcross_ne),
        Nat.factorization_def _ hp, ← Nat.padicValNat_def]
  have he₀1_le : e₀ + 1 ≤ e := by omega
  have hpe0_dvd : ((p ^ e₀ : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
    refine Int.natCast_dvd.mpr ?_
    rw [hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hcross_ne),
        Nat.factorization_def _ hp, ← Nat.padicValNat_def]
  have hpe01_ndvd : ¬ ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ gCross z₁ z₂ := by
    intro hd
    have hle' := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hcross_ne)).mp (Int.natCast_dvd.mp hd)
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def] at hle'
    omega
  -- Express `localS2Mod p e` as the cardinality of triples `(w, b₁, b₂)` with `w ∈ validWModPair`, `b₁, b₂ < p^e`,
  -- `(gMulModP p e w z₁).2 = (b₁ : ZMod (p^e))^2`, `(gMulModP p e w z₂).2 = (b₂ : ZMod (p^e))^2`!
  set Wset := validWModPair p e (zToModPair p e z₁) (zToModPair p e z₂)
  set Triples := (Wset ×ˢ (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e))).filter (fun t =>
    ((t.2.1 : ZMod (p ^ e)) ^ 2 = (gMulModP p e t.1 z₁).2) ∧
    ((t.2.2 : ZMod (p ^ e)) ^ 2 = (gMulModP p e t.1 z₂).2))
  have hS2_card : localS2Mod p e (zToModPair p e z₁) (zToModPair p e z₂) = (Triples.card : ℤ) := by
    unfold localS2Mod
    have hsq_eq : ∀ y : ZMod (p ^ e),
        sqCountMod (p ^ e) y = ((Finset.range (p ^ e)).filter (fun b : ℕ => (b : ZMod (p ^ e)) ^ 2 = y)).card := by
      intro y; unfold sqCountMod
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), by
          rw [sq, ZMod.natCast_zmod_val]; exact (Finset.mem_filter.mp hx).2⟩
      · intro a _ b _ h; exact ZMod.val_injective _ h
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hsq⟩
        exact ⟨(b : ZMod (p ^ e)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← sq]; exact hsq⟩,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hb_lt)⟩
    have hcard_fib : Triples.card = ∑ w ∈ Wset,
        sqCountMod (p ^ e) (gMulModP p e w z₁).2 * sqCountMod (p ^ e) (gMulModP p e w z₂).2 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Wset)
        (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hsq_eq, hsq_eq, ← Finset.card_product]
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htT, hfst⟩
        rcases Finset.mem_filter.mp htT with ⟨hpr, h1, h2⟩
        rcases Finset.mem_product.mp (Finset.mem_product.mp hpr).2 with ⟨hb1, hb2⟩
        rw [hfst] at h1 h2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb1, h1⟩, Finset.mem_filter.mpr ⟨hb2, h2⟩⟩
      · intro t₁ ht₁ t₂ ht₂ h2
        exact Prod.ext ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) h2
      · intro bb hbb
        rcases Finset.mem_product.mp hbb with ⟨hb1, hb2⟩
        rcases Finset.mem_filter.mp hb1 with ⟨hr1, hsq1⟩
        rcases Finset.mem_filter.mp hb2 with ⟨hr2, hsq2⟩
        exact ⟨(w, bb), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hw, Finset.mem_product.mpr ⟨hr1, hr2⟩⟩, hsq1, hsq2⟩, rfl⟩, rfl⟩
    rw [hcard_fib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => by rw [Nat.cast_mul, gMulModPair_zToModPair, gMulModPair_zToModPair]
  -- Now project `Triples` onto `bb ∈ (range (p^e))^2`!
  -- Define `B_good` = pairs `bb ∈ (range (p^e))^2` satisfying the exact `localF2` conditions (diff of `S=∅` and `S={p}`).
  set B_good := (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun bb =>
    (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ bb.1) ∧
    (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ bb.2) ∧
    (((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
     ((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)) ∧
    ¬ (((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
       ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)))
  -- Key claim 1: For EVERY `bb ∈ B_good`, there are EXACTLY `p ^ e₀` solutions `w ∈ Wset` with `(w, bb) ∈ Triples`,
  -- and for `bb ∉ B_good`, there are `0` solutions!
  have hprim1 : ¬ (p : ℤ) ∣ z₁.re ∨ ¬ (p : ℤ) ∣ z₁.im := by
    by_contra h; push_neg at h
    have hg : p ∣ Int.gcd z₁.re z₁.im := Nat.dvd_gcd (Int.natCast_dvd.mp h.1) (Int.natCast_dvd.mp h.2)
    rw [hz₁] at hg; exact hp.not_dvd_one hg
  have hsol_card : ∀ bb ∈ Finset.range (p ^ e) ×ˢ Finset.range (p ^ e),
      (Triples.filter (fun t => t.2 = bb)).card = if bb ∈ B_good then p ^ e₀ else 0 := by
    intro bb hbb
    -- Factor `gCross z₁ z₂ = p ^ e₀ * uΔ` with `p ∤ uΔ`
    have ⟨uΔ, huΔ⟩ := hpe0_dvd
    have huΔ_nd : ¬ (p : ℤ) ∣ uΔ := by
      intro hd; rcases hd with ⟨v, hv⟩
      apply hpe01_ndvd; refine ⟨v, ?_⟩; rw [huΔ, hv, pow_succ]; push_cast; ring
    have huΔ_unit : IsUnit (uΔ : ZMod (p ^ e)) := by
      have hcop : IsCoprime uΔ ((p ^ e : ℕ) : ℤ) := by
        have h1 : IsCoprime uΔ (p : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
          rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right uΔ.natAbs p) with h1 | hself
          · simpa [Int.natAbs_natCast] using h1
          · exfalso; exact huΔ_nd (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left uΔ.natAbs p))
        simpa [Nat.cast_pow] using h1.pow_right (n := e)
      rcases hcop with ⟨a, b, hab⟩
      refine ⟨⟨(uΔ : ZMod (p ^ e)), (a : ZMod (p ^ e)), ?_, ?_⟩, rfl⟩
      · have h := congrArg (fun x : ℤ => (x : ZMod (p ^ e))) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Int.cast_one] at h
        linear_combination h
      · have h := congrArg (fun x : ℤ => (x : ZMod (p ^ e))) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Int.cast_one] at h
        linear_combination h
    -- Linear system `S_w = {w ∈ (ZMod (p^e))^2 : Im(w z₁) = b₁^2 ∧ Im(w z₂) = b₂^2}`
    set R1 : ℤ := (bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re
    set R2 : ℤ := (bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im
    have hcramer : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (gMulModP p e w z₁).2 = (bb.1 : ZMod (p ^ e)) ^ 2 →
        (gMulModP p e w z₂).2 = (bb.2 : ZMod (p ^ e)) ^ 2 →
        ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w.1 = -(R1 : ZMod (p ^ e)) ∧
        ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w.2 = (R2 : ZMod (p ^ e)) := by
      intro w h1 h2
      unfold gMulModP at h1 h2; dsimp only at h1 h2
      constructor
      · unfold gCross R1; push_cast; linear_combination -(z₂.re : ZMod (p ^ e)) * h1 + (z₁.re : ZMod (p ^ e)) * h2
      · unfold gCross R2; push_cast; linear_combination (z₂.im : ZMod (p ^ e)) * h1 - (z₁.im : ZMod (p ^ e)) * h2
    -- Helper: for any `w` solving the system, `isPrimModP p e w ↔ ¬ (p^(e₀+1) ∣ R1 ∧ p^(e₀+1) ∣ R2)`!
    have hprim_w_iff : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (gMulModP p e w z₁).2 = (bb.1 : ZMod (p ^ e)) ^ 2 →
        (gMulModP p e w z₂).2 = (bb.2 : ZMod (p ^ e)) ^ 2 →
        (isPrimModP p e w ↔ ¬ (((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ R1 ∧ ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ R2)) := by
      intro w h1 h2
      obtain ⟨hc1, hc2⟩ := hcramer w h1 h2
      have hdvd_coord : ∀ (x : ZMod (p ^ e)) (R : ℤ),
          ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * x = (R : ZMod (p ^ e)) →
          (p ∣ x.val ↔ ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ R) := by
        intro x R hcx
        have hcong : ((p ^ e : ℕ) : ℤ) ∣ ((gCross z₁ z₂) * (x.val : ℤ) - R) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hcx, sub_self]
        have hpe1_dvd_pe : ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p he₀1_le
        have hcong1 : ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((gCross z₁ z₂) * (x.val : ℤ) - R) :=
          dvd_trans hpe1_dvd_pe hcong
        have hiff_prod : ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ R ↔ ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((gCross z₁ z₂) * (x.val : ℤ)) := by
          constructor
          · intro hR; have := dvd_add hcong1 hR; simpa [sub_add_cancel] using this
          · intro hP; have := dvd_sub hP hcong1; simpa [sub_sub_cancel] using this
        rw [hiff_prod, huΔ, mul_assoc, pow_succ, Nat.cast_mul,
            mul_dvd_mul_iff_left (by exact_mod_cast (pow_ne_zero e₀ hp.ne_zero) : ((p ^ e₀ : ℕ) : ℤ) ≠ 0)]
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        constructor
        · intro hpx; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpx) _
        · intro hpu; exact Int.natCast_dvd_natCast.mp ((hpZ.dvd_or_dvd hpu).resolve_left huΔ_nd)
      have hc1' : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w.1 = ((-R1 : ℤ) : ZMod (p ^ e)) := by simpa using hc1
      have h1_iff := hdvd_coord w.1 (-R1) hc1'
      rw [dvd_neg] at h1_iff
      have h2_iff := hdvd_coord w.2 R2 hc2
      unfold isPrimModP; rw [h1_iff, h2_iff]
    -- Helper: for any `w` solving the system, `w ∈ Wset ↔ isPrimModP p e w ∧ (¬ p ∣ N(z₁) ∨ ¬ p ∣ b₁) ∧ (¬ p ∣ N(z₂) ∨ ¬ p ∣ b₂)`!
    have hW_iff : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (gMulModP p e w z₁).2 = (bb.1 : ZMod (p ^ e)) ^ 2 →
        (gMulModP p e w z₂).2 = (bb.2 : ZMod (p ^ e)) ^ 2 →
        (w ∈ Wset ↔ isPrimModP p e w ∧ (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ bb.1) ∧ (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ bb.2)) := by
      intro w h1 h2
      have hsq_dvd : ∀ b : ℕ, p ∣ ((b : ZMod (p ^ e)) ^ 2).val ↔ p ∣ b := fun b => by
        rw [p_dvd_zmod_val_iff he, map_pow, map_natCast]
        have : Fact p.Prime := ⟨hp⟩
        rw [sq_eq_zero_iff, ZMod.natCast_eq_zero_iff]
      dsimp only [Wset, validWModPair]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, gMulModPair_zToModPair]
      constructor
      · rintro ⟨hw, hz1w, hz2w⟩
        refine ⟨hw, ?_, ?_⟩
        · by_cases hn : (p : ℤ) ∣ z₁.norm
          · right; rw [← hsq_dvd bb.1, ← h1]; exact (isPrimModP_gMulModP_iff_of_dvd_norm hp he hn w).mp hz1w
          · left; exact hn
        · by_cases hn : (p : ℤ) ∣ z₂.norm
          · right; rw [← hsq_dvd bb.2, ← h2]; exact (isPrimModP_gMulModP_iff_of_dvd_norm hp he hn w).mp hz2w
          · left; exact hn
      · rintro ⟨hw, hc1, hc2⟩
        refine ⟨hw, ?_, ?_⟩
        · by_cases hn : (p : ℤ) ∣ z₁.norm
          · rw [isPrimModP_gMulModP_iff_of_dvd_norm hp he hn w, h1, hsq_dvd]; exact hc1.resolve_left (not_not.mpr hn)
          · rw [isPrimModP_gMulModP_iff_of_not_dvd_norm hp he hn w]; exact hw
        · by_cases hn : (p : ℤ) ∣ z₂.norm
          · rw [isPrimModP_gMulModP_iff_of_dvd_norm hp he hn w, h2, hsq_dvd]; exact hc2.resolve_left (not_not.mpr hn)
          · rw [isPrimModP_gMulModP_iff_of_not_dvd_norm hp he hn w]; exact hw
    -- Now check both branches of `bb ∈ B_good`!
    by_cases hgood : bb ∈ B_good
    · rw [if_pos hgood]
      rcases Finset.mem_filter.mp hgood with ⟨_, hnorm1, hnorm2, ⟨hR1_d, hR2_d⟩, hnot_p1⟩
      -- Every solution `w` of the linear system AUTOMATICALLY lies in `Wset`!
      set SolW := (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
        (bb.1 : ZMod (p ^ e)) ^ 2 = (gMulModP p e w z₁).2 ∧
        (bb.2 : ZMod (p ^ e)) ^ 2 = (gMulModP p e w z₂).2)
      have hfib_eq : (Triples.filter (fun t => t.2 = bb)).card = SolW.card := by
        refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htT, ht2⟩
          rcases Finset.mem_filter.mp htT with ⟨_, h1, h2⟩
          rw [ht2] at h1 h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
        · intro t₁ ht₁ t₂ ht₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
          have hwW : w ∈ Wset := (hW_iff w h1.symm h2.symm).mpr
            ⟨(hprim_w_iff w h1.symm h2.symm).mpr hnot_p1, hnorm1, hnorm2⟩
          exact ⟨(w, bb), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hwW, hbb⟩, h1, h2⟩, rfl⟩, rfl⟩
      rw [hfib_eq]
      -- Count `SolW` explicitly using whichever coordinate of `z₁` is a unit mod `p^e`!
      have hcount_lin : ∀ (a₁ b₁_c a₂ b₂_c c₁ c₂ : ZMod (p ^ e)) (R : ℤ),
          IsUnit b₁_c →
          b₁_c * a₂ - b₂_c * a₁ = ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) →
          b₁_c * c₂ - b₂_c * c₁ = (R : ZMod (p ^ e)) →
          ((p ^ e₀ : ℕ) : ℤ) ∣ R →
          ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * a₁ + w.2 * b₁_c = c₁ ∧ w.1 * a₂ + w.2 * b₂_c = c₂)).card = p ^ e₀ := by
        intro a₁ b₁_c a₂ b₂_c c₁ c₂ R hb1_u hdet hR_eq hR_dvd
        rcases hb1_u with ⟨ub1, hub1⟩
        rcases hR_dvd with ⟨qR, hqR⟩
        -- `w.2 = ub1⁻¹ * (c₁ - w.1 * a₁)`, leaving `((gCross z₁ z₂) : ZMod (p^e)) * w.1 = (R : ZMod (p^e))`!
        have hproj : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * a₁ + w.2 * b₁_c = c₁ ∧ w.1 * a₂ + w.2 * b₂_c = c₂)).card =
            ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun w1 =>
              ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w1 = (R : ZMod (p ^ e)))).card := by
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hdet, ← hR_eq]; linear_combination b₁_c * h2 - b₂_c * h1
          · intro w₁ hw₁ w₂ hw₂ h1
            have ha := (Finset.mem_filter.mp hw₁).2.1
            have hb := (Finset.mem_filter.mp hw₂).2.1
            rw [h1, ← hub1] at ha; rw [← hub1] at hb
            have hsub : (w₁.2 - w₂.2) * (ub1 : ZMod (p ^ e)) = 0 := by linear_combination ha - hb
            exact Prod.ext h1 (sub_eq_zero.mp (ub1.isUnit.mul_left_eq_zero.mp hsub))
          · intro w1 hw1
            have h1 := (Finset.mem_filter.mp hw1).2
            set w2 : ZMod (p ^ e) := (c₁ - w1 * a₁) * ((ub1⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))
            refine ⟨(w1, w2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · dsimp only [w2]; rw [← hub1, mul_assoc, Units.inv_mul, mul_one]; ring
            · have hm : (ub1 : ZMod (p ^ e)) * (w1 * a₂ + w2 * b₂_c - c₂) = 0 := by
                have h2 : (ub1 : ZMod (p ^ e)) * w2 = c₁ - w1 * a₁ := by
                  dsimp only [w2]; rw [mul_comm (ub1 : ZMod (p ^ e)), mul_assoc, Units.inv_mul, mul_one]
                have h3 : (ub1 : ZMod (p ^ e)) * (w1 * a₂ + w2 * b₂_c - c₂) =
                    ((ub1 : ZMod (p ^ e)) * a₂ - b₂_c * a₁) * w1 - ((ub1 : ZMod (p ^ e)) * c₂ - b₂_c * c₁) := by
                  linear_combination b₂_c * h2
                rw [h3, hub1, hdet, hR_eq, h1, sub_self]
              exact sub_eq_zero.mp (ub1.isUnit.mul_right_eq_zero.mp hm)
        rw [hproj]
        -- Count `{w1 : ZMod (p^e) | (p^e₀ * uΔ) * w1 = p^e₀ * qR}` = `p^e₀`!
        rcases huΔ_unit with ⟨uu, huu⟩
        set w0 : ZMod (p ^ e) := ((uu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * (qR : ZMod (p ^ e))
        have hpe_split : p ^ e = p ^ e₀ * p ^ (e - e₀) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hsol_iff : ∀ w1 : ZMod (p ^ e),
            ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w1 = (R : ZMod (p ^ e)) ↔
            ((p ^ e₀ : ℕ) : ZMod (p ^ e)) * (w1 - w0) = 0 := by
          intro w1
          have h1 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w1 - (R : ZMod (p ^ e)) =
              (uu : ZMod (p ^ e)) * (((p ^ e₀ : ℕ) : ZMod (p ^ e)) * (w1 - w0)) := by
            rw [huΔ, hqR, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← huu]
            dsimp only [w0]; rw [mul_sub, mul_sub]
            have hinv : (uu : ZMod (p ^ e)) * (((p ^ e₀ : ℕ) : ZMod (p ^ e)) *
                (((uu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * (qR : ZMod (p ^ e)))) =
                ((p ^ e₀ : ℕ) : ZMod (p ^ e)) * (qR : ZMod (p ^ e)) := by
              calc _ = ((uu : ZMod (p ^ e)) * ((uu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
                    (((p ^ e₀ : ℕ) : ZMod (p ^ e)) * (qR : ZMod (p ^ e))) := by ring
                _ = ((p ^ e₀ : ℕ) : ZMod (p ^ e)) * (qR : ZMod (p ^ e)) := by rw [Units.mul_inv, one_mul]
            rw [hinv]; ring
          rw [← sub_eq_zero, h1, uu.isUnit.mul_right_eq_zero]
        have hbij_e0 : ((Finset.univ : Finset (ZMod (p ^ e))).filter (fun w1 =>
            ((gCross z₁ z₂ : ℤ) : ZMod (p ^ e)) * w1 = (R : ZMod (p ^ e)))).card =
            (Finset.range (p ^ e₀)).card := by
          symm
          refine Finset.card_bij (fun k _ => w0 + ((k * p ^ (e - e₀) : ℕ) : ZMod (p ^ e))) ?_ ?_ ?_
          · intro k _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsol_iff _).mpr ?_⟩
            rw [add_sub_cancel_left, ← Nat.cast_mul, show p ^ e₀ * (k * p ^ (e - e₀)) = k * (p ^ e₀ * p ^ (e - e₀)) by ring,
                ← hpe_split, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 : ((k₁ * p ^ (e - e₀) : ℕ) : ZMod (p ^ e)) = ((k₂ * p ^ (e - e₀) : ℕ) : ZMod (p ^ e)) :=
              (add_left_cancel) heq
            have hlt1 : k₁ * p ^ (e - e₀) < p ^ e := by
              rw [hpe_split]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk₁) (by positivity)
            have hlt2 : k₂ * p ^ (e - e₀) < p ^ e := by
              rw [hpe_split]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk₂) (by positivity)
            have hval := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
            exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < p ^ (e - e₀)) hval
          · intro w1 hw1
            have h0 := (hsol_iff w1).mp (Finset.mem_filter.mp hw1).2
            set d := (w1 - w0).val
            have hd_lt : d < p ^ e := ZMod.val_lt (w1 - w0)
            have hpe_dvd : p ^ e ∣ p ^ e₀ * d := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]; exact h0
            rw [hpe_split] at hpe_dvd
            have hdiv : p ^ (e - e₀) ∣ d := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < p ^ e₀)).mp hpe_dvd
            refine ⟨d / p ^ (e - e₀), Finset.mem_range.mpr ?_, ?_⟩
            · exact Nat.div_lt_of_lt_mul (by rwa [hpe_split, mul_comm] at hd_lt)
            · rw [Nat.div_mul_cancel hdiv, ZMod.natCast_zmod_val, add_sub_cancel]
        rw [hbij_e0, Finset.card_range]
      -- Dispatch on `¬ p ∣ z₁.re` vs `¬ p ∣ z₁.im`!
      have hunit_of_ndvd : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → IsUnit (a : ZMod (p ^ e)) := by
        intro a ha
        have hcop : IsCoprime a ((p ^ e : ℕ) : ℤ) := by
          have h1 : IsCoprime a (p : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
            rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a.natAbs p) with h1 | hself
            · simpa [Int.natAbs_natCast] using h1
            · exfalso; exact ha (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left a.natAbs p))
          simpa [Nat.cast_pow] using h1.pow_right (n := e)
        rcases hcop with ⟨u, v, huv⟩
        refine ⟨⟨(a : ZMod (p ^ e)), (u : ZMod (p ^ e)), ?_, ?_⟩, rfl⟩
        · have h := congrArg (fun x : ℤ => (x : ZMod (p ^ e))) huv
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Int.cast_one] at h
          linear_combination h
        · have h := congrArg (fun x : ℤ => (x : ZMod (p ^ e))) huv
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, Int.cast_one] at h
          linear_combination h
      rcases hprim1 with hnd_re | hnd_im
      · have hSol_eq : SolW = (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * (z₁.im : ZMod (p ^ e)) + w.2 * (z₁.re : ZMod (p ^ e)) = (bb.1 : ZMod (p ^ e)) ^ 2 ∧
            w.1 * (z₂.im : ZMod (p ^ e)) + w.2 * (z₂.re : ZMod (p ^ e)) = (bb.2 : ZMod (p ^ e)) ^ 2) := by
          ext w; simp only [SolW, Finset.mem_filter, Finset.mem_univ, true_and, gMulModP, eq_comm]
        rw [hSol_eq]
        exact hcount_lin (z₁.im : ZMod (p ^ e)) (z₁.re : ZMod (p ^ e)) (z₂.im : ZMod (p ^ e)) (z₂.re : ZMod (p ^ e))
          ((bb.1 : ZMod (p ^ e)) ^ 2) ((bb.2 : ZMod (p ^ e)) ^ 2) (-R1) (hunit_of_ndvd z₁.re hnd_re)
          (by unfold gCross; push_cast; ring) (by dsimp only [R1]; push_cast; ring) (dvd_neg.mpr hR1_d)
      · -- Swap coordinates `w = (w.1, w.2) ↔ (w.2, w.1)` so `z₁.im` is the second coefficient!
        have hswap_card : SolW.card = ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * (z₁.re : ZMod (p ^ e)) + w.2 * (z₁.im : ZMod (p ^ e)) = (bb.1 : ZMod (p ^ e)) ^ 2 ∧
            w.1 * (z₂.re : ZMod (p ^ e)) + w.2 * (z₂.im : ZMod (p ^ e)) = (bb.2 : ZMod (p ^ e)) ^ 2)).card := by
          refine Finset.card_bij (fun w _ => (w.2, w.1)) ?_ ?_ ?_
          · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
            unfold gMulModP at h1 h2; dsimp only at h1 h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination -h1, by linear_combination -h2⟩
          · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
            refine ⟨(w.2, w.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · unfold gMulModP; dsimp only; linear_combination -h1
            · unfold gMulModP; dsimp only; linear_combination -h2
        rw [hswap_card]
        -- Here `b₁_c * a₂ - b₂_c * a₁ = z₁.im * z₂.re - z₂.im * z₁.re = -gCross z₁ z₂`; negate `a₁, a₂` via `(-w.1, w.2)`!
        have hneg_card : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * (z₁.re : ZMod (p ^ e)) + w.2 * (z₁.im : ZMod (p ^ e)) = (bb.1 : ZMod (p ^ e)) ^ 2 ∧
            w.1 * (z₂.re : ZMod (p ^ e)) + w.2 * (z₂.im : ZMod (p ^ e)) = (bb.2 : ZMod (p ^ e)) ^ 2)).card =
            ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w =>
            w.1 * (-(z₁.re : ZMod (p ^ e))) + w.2 * (z₁.im : ZMod (p ^ e)) = (bb.1 : ZMod (p ^ e)) ^ 2 ∧
            w.1 * (-(z₂.re : ZMod (p ^ e))) + w.2 * (z₂.im : ZMod (p ^ e)) = (bb.2 : ZMod (p ^ e)) ^ 2)).card := by
          refine Finset.card_bij (fun w _ => (-w.1, w.2)) ?_ ?_ ?_
          · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h1, by linear_combination h2⟩
          · intro a _ b _ h; exact Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2
          · intro w hw; rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
            exact ⟨(-w.1, w.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h1, by linear_combination h2⟩,
              by simp⟩
        rw [hneg_card]
        exact hcount_lin (-(z₁.re : ZMod (p ^ e))) (z₁.im : ZMod (p ^ e)) (-(z₂.re : ZMod (p ^ e))) (z₂.im : ZMod (p ^ e))
          ((bb.1 : ZMod (p ^ e)) ^ 2) ((bb.2 : ZMod (p ^ e)) ^ 2) (-R2) (hunit_of_ndvd z₁.im hnd_im)
          (by unfold gCross; push_cast; ring) (by dsimp only [R2]; push_cast; ring) (dvd_neg.mpr hR2_d)
    · rw [if_neg hgood, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t htT ht2
      rcases Finset.mem_filter.mp htT with ⟨hpr, h1, h2⟩
      have hwW : t.1 ∈ Wset := (Finset.mem_product.mp hpr).1
      rw [ht2] at h1 h2
      obtain ⟨hw_prim, hnorm1, hnorm2⟩ := (hW_iff t.1 h1.symm h2.symm).mp hwW
      obtain ⟨hc1, hc2⟩ := hcramer t.1 h1.symm h2.symm
      have hpe0_dvd_pe : ((p ^ e₀ : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p (by omega)
      have hR1_d : ((p ^ e₀ : ℕ) : ℤ) ∣ R1 := by
        have hcong : ((p ^ e : ℕ) : ℤ) ∣ (gCross z₁ z₂ * (t.1.1.val : ℤ) + R1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hc1]; ring
        have h1' := dvd_sub (dvd_trans hpe0_dvd_pe hcong) (dvd_mul_of_dvd_left hpe0_dvd (t.1.1.val : ℤ))
        simpa [add_sub_cancel_left] using h1'
      have hR2_d : ((p ^ e₀ : ℕ) : ℤ) ∣ R2 := by
        have hcong : ((p ^ e : ℕ) : ℤ) ∣ (gCross z₁ z₂ * (t.1.2.val : ℤ) - R2) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, hc2, sub_self]
        have h1' := dvd_sub (dvd_mul_of_dvd_left hpe0_dvd (t.1.2.val : ℤ)) (dvd_trans hpe0_dvd_pe hcong)
        simpa [sub_sub_cancel] using h1'
      have hnot_p1 := (hprim_w_iff t.1 h1.symm h2.symm).mp hw_prim
      exact hgood (Finset.mem_filter.mpr ⟨hbb, hnorm1, hnorm2, ⟨hR1_d, hR2_d⟩, hnot_p1⟩)
  -- Sum over `bb` to get `Triples.card = p ^ e₀ * B_good.card`!
  have hTriples_eq : Triples.card = p ^ e₀ * B_good.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range (p ^ e) ×ˢ Finset.range (p ^ e))
      (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2)]
    rw [Finset.sum_congr rfl hsol_card, ← Finset.sum_filter,
        show (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun bb => bb ∈ B_good) = B_good by
          ext bb; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
  -- Lift `B_good` from `(range (p^(e₀+1)))^2` to `(range (p^e))^2` (factor `(p^(e - (e₀+1)))^2`)!
  set B_small0 := (Finset.range (p ^ (e₀ + 1)) ×ˢ Finset.range (p ^ (e₀ + 1))).filter (fun bb =>
    (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ bb.1) ∧
    (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ bb.2) ∧
    ((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
    ((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
  set B_small1 := (Finset.range (p ^ (e₀ + 1)) ×ˢ Finset.range (p ^ (e₀ + 1))).filter (fun bb =>
    (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ bb.1) ∧
    (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ bb.2) ∧
    ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
    ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))
  set B_small := B_small0 \ B_small1
  have hB1_sub : B_small1 ⊆ B_small0 := by
    intro bb hbb
    rcases Finset.mem_filter.mp hbb with ⟨hpr, h1, h2, hr, hi⟩
    have hd : ((p ^ e₀ : ℕ) : ℤ) ∣ ((p ^ (e₀ + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ e₀)
    exact Finset.mem_filter.mpr ⟨hpr, h1, h2, dvd_trans hd hr, dvd_trans hd hi⟩
  have hB_lift : B_good.card = (p ^ (e - (e₀ + 1))) ^ 2 * B_small.card := by
    set M := p ^ (e₀ + 1)
    set Q := p ^ (e - (e₀ + 1))
    have hpe_MQ : p ^ e = M * Q := by dsimp only [M, Q]; rw [← pow_add, Nat.add_sub_of_le he₀1_le]
    have hM_pos : 0 < M := by positivity
    have hmod_pres : ∀ bb : ℕ × ℕ,
        ((¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ bb.1) ∧ (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ bb.2) ∧
         (((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
          ((p ^ e₀ : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im)) ∧
         ¬ (((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.re - (bb.2 : ℤ) ^ 2 * z₁.re) ∧
            ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * z₂.im - (bb.2 : ℤ) ^ 2 * z₁.im))) ↔
        (bb.1 % M, bb.2 % M) ∈ B_small := by
      intro bb
      have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : e₀ + 1 ≠ 0)
      have hpe0_M : ((p ^ e₀ : ℕ) : ℤ) ∣ (M : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ e₀)
      have hcong : ∀ x : ℕ, (x : ℤ) ≡ ((x % M : ℕ) : ℤ) [ZMOD (M : ℤ)] := fun x => by
        rw [Int.modEq_iff_dvd]
        refine ⟨-((x / M : ℕ) : ℤ), ?_⟩
        have h := Nat.div_add_mod x M
        have hZ : (M : ℤ) * ((x / M : ℕ) : ℤ) + ((x % M : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast h
        linarith
      have hdv_p : ∀ x : ℕ, p ∣ x ↔ p ∣ x % M := fun x => by
        have h1 : (x % M) % p = x % p := Nat.mod_mod_of_dvd x hp_dvd_M
        rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h1]
      have hdv_k : ∀ (k : ℕ) (a₁ a₂ : ℤ), ((p ^ k : ℕ) : ℤ) ∣ (M : ℤ) →
          (((p ^ k : ℕ) : ℤ) ∣ ((bb.1 : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁) ↔
           ((p ^ k : ℕ) : ℤ) ∣ (((bb.1 % M : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 % M : ℕ) : ℤ) ^ 2 * a₁)) := by
        intro k a₁ a₂ hk
        have hdiff : ((p ^ k : ℕ) : ℤ) ∣
            ((((bb.1 % M : ℕ) : ℤ) ^ 2 * a₂ - ((bb.2 % M : ℕ) : ℤ) ^ 2 * a₁) -
             ((bb.1 : ℤ) ^ 2 * a₂ - (bb.2 : ℤ) ^ 2 * a₁)) :=
          dvd_trans hk (Int.modEq_iff_dvd.mp ((((hcong bb.1).pow 2).mul_right a₂).sub (((hcong bb.2).pow 2).mul_right a₁)))
        constructor
        · intro h; have := dvd_add hdiff h; simpa [sub_add_cancel] using this
        · intro h; have := dvd_sub h hdiff; simpa [sub_sub_cancel] using this
      have hM_dvd_self : ((p ^ (e₀ + 1) : ℕ) : ℤ) ∣ (M : ℤ) := by dsimp only [M]; exact dvd_rfl
      have hlt1 : bb.1 % M < p ^ (e₀ + 1) := Nat.mod_lt bb.1 hM_pos
      have hlt2 : bb.2 % M < p ^ (e₀ + 1) := Nat.mod_lt bb.2 hM_pos
      dsimp only [B_small, B_small0, B_small1]
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rw [← hdv_p bb.1, ← hdv_p bb.2,
          ← hdv_k e₀ z₁.re z₂.re hpe0_M, ← hdv_k e₀ z₁.im z₂.im hpe0_M,
          ← hdv_k (e₀ + 1) z₁.re z₂.re hM_dvd_self, ← hdv_k (e₀ + 1) z₁.im z₂.im hM_dvd_self]
      constructor
      · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
        exact ⟨⟨⟨hlt1, hlt2⟩, h1, h2, h3, h4⟩, fun ⟨_, _, _, h6, h7⟩ => h5 ⟨h6, h7⟩⟩
      · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5⟩
        exact ⟨h1, h2, ⟨h3, h4⟩, fun ⟨h6, h7⟩ => h5 ⟨⟨hlt1, hlt2⟩, h1, h2, h6, h7⟩⟩
    have hbij : B_good.card = ((Finset.range Q ×ˢ Finset.range Q) ×ˢ B_small).card := by
      refine Finset.card_bij (fun bb _ => ((bb.1 / M, bb.2 / M), (bb.1 % M, bb.2 % M))) ?_ ?_ ?_
      · intro bb hbb
        rcases Finset.mem_filter.mp hbb with ⟨hpr, hcond⟩
        rcases Finset.mem_product.mp hpr with ⟨hb1, hb2⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [← hpe_MQ]; exact Finset.mem_range.mp hb1)),
           Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [← hpe_MQ]; exact Finset.mem_range.mp hb2))⟩,
          (hmod_pres bb).mp hcond⟩
      · intro a _ b _ heq
        have hq1 : a.1 / M = b.1 / M := congrArg (fun x => x.1.1) heq
        have hq2 : a.2 / M = b.2 / M := congrArg (fun x => x.1.2) heq
        have hr1 : a.1 % M = b.1 % M := congrArg (fun x => x.2.1) heq
        have hr2 : a.2 % M = b.2 % M := congrArg (fun x => x.2.2) heq
        have h1 : a.1 = b.1 := by rw [← Nat.div_add_mod a.1 M, ← Nat.div_add_mod b.1 M, hq1, hr1]
        have h2 : a.2 = b.2 := by rw [← Nat.div_add_mod a.2 M, ← Nat.div_add_mod b.2 M, hq2, hr2]
        exact Prod.ext h1 h2
      · rintro ⟨⟨q1, q2⟩, ⟨r1, r2⟩⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hq, hr⟩
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hq1_lt := Finset.mem_range.mp hq1
        have hq2_lt := Finset.mem_range.mp hq2
        have hr_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
        have hr1_lt : r1 < M := Finset.mem_range.mp (Finset.mem_product.mp hr_pr).1
        have hr2_lt : r2 < M := Finset.mem_range.mp (Finset.mem_product.mp hr_pr).2
        refine ⟨(M * q1 + r1, M * q2 + r2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by rw [hpe_MQ]; nlinarith), Finset.mem_range.mpr (by rw [hpe_MQ]; nlinarith)⟩, ?_⟩
          refine (hmod_pres _).mpr ?_
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
          exact hr
        · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
          · dsimp only; rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
          · dsimp only; rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
          · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
          · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range, ← sq]
  -- Finish!
  rw [hS2_card, hTriples_eq, hB_lift, Finset.card_sdiff_of_subset hB1_sub]
  have hcard_le : B_small1.card ≤ B_small0.card := Finset.card_le_card hB1_sub
  unfold localF2 localS2Factor
  simp only [hp_pos, ↓reduceDIte, Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte,
    hle, true_and, add_zero]
  change (B_small0.card : ℝ) / (p : ℝ) ^ (e₀ + 2) - (B_small1.card : ℝ) / (p : ℝ) ^ (e₀ + 2) = _
  rw [← sub_div, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_sub hcard_le]
  have hpow_id : (p : ℝ) ^ e₀ * ((p : ℝ) ^ (e - (e₀ + 1))) ^ 2 * (p : ℝ) ^ (e₀ + 2) = ((p : ℝ) ^ e) ^ 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1; omega
  have hp_e2_ne : (p : ℝ) ^ (e₀ + 2) ≠ 0 := pow_ne_zero _ hp_ne
  have hp_2e_ne : ((p : ℝ) ^ e) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero e hp_ne)
  rw [div_eq_div_iff hp_e2_ne hp_2e_ne]
  linear_combination -((B_small0.card : ℝ) - (B_small1.card : ℝ)) * hpow_id

/-- Universal upper bound `(localS2Mod p e u₁ u₂ : ℝ) / (p^e)^2 ≤ 2 * e + 1` valid for ALL
odd primes `p`, `e ≥ 1`, and primitive `u₁, u₂` (INCLUDING `gCross = 0`!). -/
theorem localS2Mod_div_le {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e) [NeZero (p ^ e)]
    (u₁ u₂ : ZMod (p ^ e) × ZMod (p ^ e)) (hu₁ : isPrimModP p e u₁) (hu₂ : isPrimModP p e u₂) :
    0 ≤ (localS2Mod p e u₁ u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ∧
    (localS2Mod p e u₁ u₂ : ℝ) / ((p ^ e : ℝ) ^ 2) ≤ 2 * (e : ℝ) + 1 := by
  have hnn : 0 ≤ (localS2Mod p e u₁ u₂ : ℝ) := by
    unfold localS2Mod; push_cast
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨div_nonneg hnn (sq_nonneg _), ?_⟩
  -- By Cauchy-Schwarz (`a * b ≤ (a^2 + b^2)/2`), it suffices to bound `∑_{w ∈ (ZMod (p^e))^2} sqCount(Im(w * u))^2 ≤ (2e+1) * (p^e)^2`!
  have hper_u : ∀ u : ZMod (p ^ e) × ZMod (p ^ e), isPrimModP p e u →
      (∑ w : ZMod (p ^ e) × ZMod (p ^ e), ((sqCountMod (p ^ e) (gMulModPair p e w u).2 : ℝ) ^ 2)) ≤
      (2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2) := by
    intro u hu
    -- Since `u` is primitive mod `p`, either `u.1` or `u.2` is a unit mod `p^e`, so `w ↦ (gMulModPair p e w u).2`
    -- takes every value `y ∈ ZMod (p^e)` exactly `p^e` times!
    have hu_unit : IsUnit u.1 ∨ IsUnit u.2 := by
      have hiff : ∀ x : ZMod (p ^ e), IsUnit x ↔ ¬ p ∣ x.val := fun x => by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
        constructor
        · intro hcop hd; exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega : e ≠ 0)))
        · intro hnd; exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
      rw [hiff, hiff]
      by_contra h; push Not at h; exact hu h
    have hfib_pe : ∀ y : ZMod (p ^ e),
        ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w => (gMulModPair p e w u).2 = y)).card = p ^ e := by
      intro y
      rcases hu_unit with ⟨uu, huu⟩ | ⟨uu, huu⟩
      · have hbij : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w => (gMulModPair p e w u).2 = y)).card =
            (Finset.univ : Finset (ZMod (p ^ e))).card := by
          refine Finset.card_bij (fun w _ => w.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro w₁ hw₁ w₂ hw₂ h1
            have ha := (Finset.mem_filter.mp hw₁).2
            have hb := (Finset.mem_filter.mp hw₂).2
            unfold gMulModPair at ha hb; dsimp only at ha hb
            rw [h1, ← huu] at ha; rw [← huu] at hb
            have hsub : (w₁.2 - w₂.2) * (uu : ZMod (p ^ e)) = 0 := by linear_combination ha - hb
            exact Prod.ext h1 (sub_eq_zero.mp (uu.isUnit.mul_left_eq_zero.mp hsub))
          · intro w1 _
            refine ⟨(w1, (y - w1 * u.2) * ((uu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            unfold gMulModPair; dsimp only; rw [← huu, mul_assoc, Units.inv_mul, mul_one]; ring
        rw [hbij, Finset.card_univ, ZMod.card]
      · have hbij : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun w => (gMulModPair p e w u).2 = y)).card =
            (Finset.univ : Finset (ZMod (p ^ e))).card := by
          refine Finset.card_bij (fun w _ => w.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro w₁ hw₁ w₂ hw₂ h2
            have ha := (Finset.mem_filter.mp hw₁).2
            have hb := (Finset.mem_filter.mp hw₂).2
            unfold gMulModPair at ha hb; dsimp only at ha hb
            rw [h2, ← huu] at ha; rw [← huu] at hb
            have hsub : (w₁.1 - w₂.1) * (uu : ZMod (p ^ e)) = 0 := by linear_combination ha - hb
            exact Prod.ext (sub_eq_zero.mp (uu.isUnit.mul_left_eq_zero.mp hsub)) h2
          · intro w2 _
            refine ⟨((y - w2 * u.1) * ((uu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)), w2),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            unfold gMulModPair; dsimp only; rw [← huu, mul_assoc, Units.inv_mul, mul_one]; ring
        rw [hbij, Finset.card_univ, ZMod.card]
    have hsum_w : (∑ w : ZMod (p ^ e) × ZMod (p ^ e), ((sqCountMod (p ^ e) (gMulModPair p e w u).2 : ℝ) ^ 2)) =
        (p ^ e : ℝ) * ∑ y : ZMod (p ^ e), ((sqCountMod (p ^ e) y : ℝ) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => (gMulModPair p e w u).2) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hcongr : ∑ w ∈ Finset.univ.filter (fun w => (gMulModPair p e w u).2 = y),
          ((sqCountMod (p ^ e) (gMulModPair p e w u).2 : ℝ) ^ 2) =
          ∑ _w ∈ Finset.univ.filter (fun w => (gMulModPair p e w u).2 = y), ((sqCountMod (p ^ e) y : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_pe y]; push_cast; rfl
    -- Bound `∑_{y ∈ ZMod(p^e)} sqCountMod(p^e, y)^2 = |{(x₁, x₂) : x₁^2 = x₂^2 in ZMod(p^e)}| ≤ (2 * e + 1) * p^e`!
    -- Notice `∑_y sqCount(y)^2 = |{(x₁, x₂) ∈ (ZMod(p^e))^2 : x₁^2 = x₂^2}|`!
    have hsum_sq_eq : ∑ y : ZMod (p ^ e), (sqCountMod (p ^ e) y) ^ 2 =
        ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun xx => xx.1 ^ 2 = xx.2 ^ 2)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun xx : ZMod (p ^ e) × ZMod (p ^ e) => xx.1 ^ 2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold sqCountMod; rw [sq, ← Finset.card_product]
      refine Finset.card_bij (fun xx _ => xx) ?_ (fun _ _ _ _ h => h) ?_
      · intro xx hxx
        rcases Finset.mem_product.mp hxx with ⟨h1, h2⟩
        have hx1 : xx.1 ^ 2 = y := by rw [sq]; exact (Finset.mem_filter.mp h1).2
        have hx2 : xx.2 ^ 2 = y := by rw [sq]; exact (Finset.mem_filter.mp h2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1.trans hx2.symm⟩, hx1⟩
      · intro xx hxx
        rcases Finset.mem_filter.mp hxx with ⟨hxx1, h1⟩
        exact ⟨xx, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← sq]; exact h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← sq]; exact (Finset.mem_filter.mp hxx1).2.symm.trans h1⟩⟩, rfl⟩
    have hcard_sq_le : ((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun xx => xx.1 ^ 2 = xx.2 ^ 2)).card ≤
        (e + 1) * p ^ e := by
      have h2_unit : IsUnit (2 : ZMod (p ^ e)) := by
        rw [show (2 : ZMod (p ^ e)) = ((2 : ℕ) : ZMod (p ^ e)) by norm_num, ZMod.isUnit_iff_coprime]
        have h2_nd : ¬ p ∣ 2 := by
          rcases hodd with ⟨m, hm⟩; have := hp.two_le
          intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
        exact (hp.coprime_iff_not_dvd.mpr h2_nd).symm.pow_right e
      set EqSet := (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun xx => xx.1 ^ 2 = xx.2 ^ 2)
      let Piece (k : ℕ) : Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
        Finset.univ.filter (fun xx => p ^ k ∣ (xx.1 - xx.2).val ∧ p ^ (e - k) ∣ (xx.1 + xx.2).val)
      have hcover : EqSet ⊆ (Finset.range (e + 1)).biUnion Piece := by
        intro xx hxx
        have hsq : xx.1 ^ 2 = xx.2 ^ 2 := (Finset.mem_filter.mp hxx).2
        have hmul0 : (xx.1 - xx.2) * (xx.1 + xx.2) = 0 := by linear_combination hsq
        have hpe_dvd : p ^ e ∣ (xx.1 - xx.2).val * (xx.1 + xx.2).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hmul0
        by_cases ha0 : (xx.1 - xx.2).val = 0
        · refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr (by omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha0]; exact dvd_zero _, by simp⟩⟩
        · by_cases hb0 : (xx.1 + xx.2).val = 0
          · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by rw [hb0]; exact dvd_zero _⟩⟩
          · set k := min ((xx.1 - xx.2).val.factorization p) e
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
            · exact (hp.pow_dvd_iff_le_factorization ha0).mpr (min_le_left _ _)
            · have hle_sum : e ≤ ((xx.1 - xx.2).val * (xx.1 + xx.2).val).factorization p :=
                (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha0 hb0)).mp hpe_dvd
              rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hle_sum
              exact (hp.pow_dvd_iff_le_factorization hb0).mpr (by omega)
      have hpiece_card : ∀ k ∈ Finset.range (e + 1), (Piece k).card ≤ p ^ e := by
        intro k hk
        have hk_le : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpe_split : p ^ e = p ^ k * p ^ (e - k) := by rw [← pow_add, Nat.add_sub_of_le hk_le]
        have hinj : (Piece k).card ≤ (Finset.range (p ^ (e - k)) ×ˢ Finset.range (p ^ k)).card := by
          refine Finset.card_le_card_of_injOn (fun xx => ((xx.1 - xx.2).val / p ^ k, (xx.1 + xx.2).val / p ^ (e - k))) ?_ ?_
          · intro xx hxx
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hxx) with ⟨_, h1, h2⟩
            refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩)
            · exact Nat.div_lt_of_lt_mul (by rw [← hpe_split]; exact ZMod.val_lt _)
            · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpe_split]; exact ZMod.val_lt _)
          · intro xx hxx yy hyy heq
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hxx) with ⟨_, hx1, hx2⟩
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hyy) with ⟨_, hy1, hy2⟩
            have hfst : (xx.1 - xx.2).val / p ^ k = (yy.1 - yy.2).val / p ^ k := congrArg Prod.fst heq
            have hsnd : (xx.1 + xx.2).val / p ^ (e - k) = (yy.1 + yy.2).val / p ^ (e - k) := congrArg Prod.snd heq
            have hsub_val : (xx.1 - xx.2).val = (yy.1 - yy.2).val := by
              rw [← Nat.mul_div_cancel' hx1, ← Nat.mul_div_cancel' hy1, hfst]
            have hadd_val : (xx.1 + xx.2).val = (yy.1 + yy.2).val := by
              rw [← Nat.mul_div_cancel' hx2, ← Nat.mul_div_cancel' hy2, hsnd]
            have hsub : xx.1 - xx.2 = yy.1 - yy.2 := ZMod.val_injective _ hsub_val
            have hadd : xx.1 + xx.2 = yy.1 + yy.2 := ZMod.val_injective _ hadd_val
            have h2x1 : (2 : ZMod (p ^ e)) * (xx.1 - yy.1) = 0 := by linear_combination hsub + hadd
            have h2x2 : (2 : ZMod (p ^ e)) * (xx.2 - yy.2) = 0 := by linear_combination hadd - hsub
            exact Prod.ext (sub_eq_zero.mp (h2_unit.mul_right_eq_zero.mp h2x1))
              (sub_eq_zero.mp (h2_unit.mul_right_eq_zero.mp h2x2))
        calc (Piece k).card ≤ (Finset.range (p ^ (e - k)) ×ˢ Finset.range (p ^ k)).card := hinj
          _ = p ^ (e - k) * p ^ k := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
          _ = p ^ e := by rw [mul_comm, hpe_split]
      calc EqSet.card ≤ ((Finset.range (e + 1)).biUnion Piece).card := Finset.card_le_card hcover
        _ ≤ ∑ k ∈ Finset.range (e + 1), (Piece k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.range (e + 1), p ^ e := Finset.sum_le_sum hpiece_card
        _ = (e + 1) * p ^ e := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsum_y_R : ∑ y : ZMod (p ^ e), ((sqCountMod (p ^ e) y : ℝ) ^ 2) ≤ (2 * (e : ℝ) + 1) * (p ^ e : ℝ) := by
      have h1 : (∑ y : ZMod (p ^ e), ((sqCountMod (p ^ e) y : ℝ) ^ 2)) =
          ((∑ y : ZMod (p ^ e), (sqCountMod (p ^ e) y) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      rw [h1, hsum_sq_eq]
      have hle : (((Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun xx => xx.1 ^ 2 = xx.2 ^ 2)).card : ℝ) ≤
          (((e + 1) * p ^ e : ℕ) : ℝ) := by exact_mod_cast hcard_sq_le
      refine hle.trans ?_; push_cast; nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ e by positivity]
    rw [hsum_w]
    calc (p ^ e : ℝ) * ∑ y : ZMod (p ^ e), ((sqCountMod (p ^ e) y : ℝ) ^ 2)
        ≤ (p ^ e : ℝ) * ((2 * (e : ℝ) + 1) * (p ^ e : ℝ)) := mul_le_mul_of_nonneg_left hsum_y_R (by positivity)
      _ = (2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2) := by ring
  -- Apply `a * b ≤ (a^2 + b^2) / 2` over `validWModPair ⊆ univ`!
  have hS2_le : (localS2Mod p e u₁ u₂ : ℝ) ≤ (2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2) := by
    unfold localS2Mod; push_cast
    calc ∑ w ∈ validWModPair p e u₁ u₂,
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℝ) *
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℝ)
        ≤ ∑ w ∈ Finset.univ,
            (sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℝ) *
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ w ∈ Finset.univ,
            ((1 / 2 : ℝ) * ((sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℝ) ^ 2 +
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun w _ => by
            nlinarith [sq_nonneg ((sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℝ) -
              (sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℝ))]
      _ = (1 / 2 : ℝ) * ((∑ w : ZMod (p ^ e) × ZMod (p ^ e), ((sqCountMod (p ^ e) (gMulModPair p e w u₁).2 : ℝ) ^ 2)) +
          (∑ w : ZMod (p ^ e) × ZMod (p ^ e), ((sqCountMod (p ^ e) (gMulModPair p e w u₂).2 : ℝ) ^ 2))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / 2 : ℝ) * ((2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2) + (2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2)) := by
          linarith [hper_u u₁ hu₁, hper_u u₂ hu₂]
      _ = (2 * (e : ℝ) + 1) * ((p ^ e : ℝ) ^ 2) := by ring
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact (div_le_iff₀ (pow_pos (pow_pos hp_pos_R e) 2)).mpr hS2_le

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
