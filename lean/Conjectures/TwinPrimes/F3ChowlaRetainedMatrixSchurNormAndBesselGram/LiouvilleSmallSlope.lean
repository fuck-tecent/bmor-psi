import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.PolyLiouville

namespace F3ChowlaRetainedMatrix

open Polynomial Finset BigOperators
open scoped Classical

noncomputable section

/-- Single `(d₁, d₂)` progression bound inside the truncated square-sieve main term. -/
private lemma inner_sum_progression_bound
    {ε₀ δ₀ C₀ δ₀' α : ℝ} (hε₀ : 0 < ε₀) (hδ₀'_pos : 0 < δ₀') (hδ₀'_le_δ₀ : δ₀' ≤ δ₀) (hC₀ : 0 < C₀)
    (hα_eps : α / 2 + 4 * α ≤ ε₀ * (1 - 4 * α))
    (hMu :
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (MN : Finset (Polynomial (ZMod 3))),
          (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (a b c d : Polynomial (ZMod 3)),
          a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
          (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
          (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
          (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
          (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
            C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ))))
    {N u : ℕ} (_hN_pos : (0 : ℝ) < (N : ℝ)) (hu_le : (u : ℝ) ≤ α * (N : ℝ)) (h4u_lt_N : 4 * u < N)
    {a b c d : Polynomial (ZMod 3)} (ha : a ≠ 0) (hc : c ≠ 0) (hdet : a * d - c * b ≠ 0)
    (ha_deg : (a.natDegree : ℝ) ≤ α / 2 * (N : ℝ))
    (hc_deg : (c.natDegree : ℝ) ≤ α / 2 * (N : ℝ))
    (hab_mon : ∀ X ∈ monicFinset N, (a * X + b).Monic ∧ (a * X + b).natDegree = N + a.natDegree)
    (hcd_mon : ∀ X ∈ monicFinset N, (c * X + d).Monic ∧ (c * X + d).natDegree = N + c.natDegree)
    {ψ : Polynomial (ZMod 3) → ℂ} (hψ0 : ψ 0 = 1)
    (hψadd : ∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v)
    (hψnorm : ∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1)
    {d₁ d₂ : Polynomial (ZMod 3)} (hd₁ : d₁ ∈ monicFinsetLe u) (hd₂ : d₂ ∈ monicFinsetLe u) :
    ‖((3 : ℂ) ^ N)⁻¹ *
      ((monicFinset N).filter (fun X => d₁ ^ 2 ∣ a * X + b ∧ d₂ ^ 2 ∣ c * X + d)).sum
        (fun X =>
          ψ (X - Polynomial.X ^ N) *
            (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
            (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ))‖ ≤
      C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ)))) := by
  rw [mem_monicFinsetLe] at hd₁ hd₂
  set S := (monicFinset N).filter (fun X => d₁ ^ 2 ∣ a * X + b ∧ d₂ ^ 2 ∣ c * X + d)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨X₀, hX₀⟩
    rw [Finset.mem_filter] at hX₀
    set g₁ := monicGcd (d₁ ^ 2) a
    set g₂ := monicGcd (d₂ ^ 2) c
    have hg₁_mon : g₁.Monic := monicGcd_monic (Or.inr ha)
    have hg₂_mon : g₂.Monic := monicGcd_monic (Or.inr hc)
    have hd₁2_mon : (d₁ ^ 2).Monic := hd₁.1.pow 2
    have hd₂2_mon : (d₂ ^ 2).Monic := hd₂.1.pow 2
    set D₁ := (d₁ ^ 2) /ₘ g₁
    set a₁ := a /ₘ g₁
    set D₂ := (d₂ ^ 2) /ₘ g₂
    set c₂ := c /ₘ g₂
    have hD₁_spec : D₁.Monic ∧ D₁.natDegree = (d₁ ^ 2).natDegree - g₁.natDegree :=
      monic_divByMonic_of_dvd hd₁2_mon hg₁_mon (monicGcd_dvd_left (d₁ ^ 2) a)
    have hD₂_spec : D₂.Monic ∧ D₂.natDegree = (d₂ ^ 2).natDegree - g₂.natDegree :=
      monic_divByMonic_of_dvd hd₂2_mon hg₂_mon (monicGcd_dvd_left (d₂ ^ 2) c)
    have hD₁_eq : g₁ * D₁ = d₁ ^ 2 := mul_divByMonic_eq_of_dvd hg₁_mon (monicGcd_dvd_left (d₁ ^ 2) a)
    have ha₁_eq : g₁ * a₁ = a := mul_divByMonic_eq_of_dvd hg₁_mon (monicGcd_dvd_right (d₁ ^ 2) a)
    have hD₂_eq : g₂ * D₂ = d₂ ^ 2 := mul_divByMonic_eq_of_dvd hg₂_mon (monicGcd_dvd_left (d₂ ^ 2) c)
    have hc₂_eq : g₂ * c₂ = c := mul_divByMonic_eq_of_dvd hg₂_mon (monicGcd_dvd_right (d₂ ^ 2) c)
    have hcop₁ : IsCoprime D₁ a₁ := isCoprime_div_monicGcd (Or.inr ha)
    have hcop₂ : IsCoprime D₂ c₂ := isCoprime_div_monicGcd (Or.inr hc)
    set L := monicLcm D₁ D₂
    have hL_spec : L.Monic ∧ D₁ ∣ L ∧ D₂ ∣ L ∧
        (∀ x, D₁ ∣ x → D₂ ∣ x → L ∣ x) ∧ L.natDegree ≤ D₁.natDegree + D₂.natDegree :=
      monicLcm_spec hD₁_spec.1 hD₂_spec.1
    have hL_deg_le : L.natDegree ≤ 4 * u := by
      have h1 : D₁.natDegree ≤ 2 * d₁.natDegree := by
        rw [hD₁_spec.2, Polynomial.natDegree_pow]; omega
      have h2 : D₂.natDegree ≤ 2 * d₂.natDegree := by
        rw [hD₂_spec.2, Polynomial.natDegree_pow]; omega
      have h3 := hL_spec.2.2.2.2
      have hu1 := hd₁.2
      have hu2 := hd₂.2
      omega
    have hL_lt_N : L.natDegree < N := lt_of_le_of_lt hL_deg_le h4u_lt_N
    set M : ℕ := N - L.natDegree
    have hM_ge1 : 1 ≤ M := by omega
    have hS_eq : S = (monicFinset N).filter (fun X => L ∣ (X - X₀)) := by
      ext X
      simp only [S, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨hd1X, hd2X⟩
        have hD1_dvd : D₁ ∣ (X - X₀) := by
          have hdiff : d₁ ^ 2 ∣ a * (X - X₀) := by
            have hs := dvd_sub hd1X hX₀.2.1
            have heq : (a * X + b) - (a * X₀ + b) = a * (X - X₀) := by ring
            rwa [heq] at hs
          rcases hdiff with ⟨q, hq⟩
          refine hcop₁.dvd_of_dvd_mul_left ⟨q, mul_left_cancel₀ hg₁_mon.ne_zero ?_⟩
          calc g₁ * (a₁ * (X - X₀)) = (g₁ * a₁) * (X - X₀) := by ring
            _ = a * (X - X₀) := by rw [ha₁_eq]
            _ = d₁ ^ 2 * q := hq
            _ = (g₁ * D₁) * q := by rw [← hD₁_eq]
            _ = g₁ * (D₁ * q) := by ring
        have hD2_dvd : D₂ ∣ (X - X₀) := by
          have hdiff : d₂ ^ 2 ∣ c * (X - X₀) := by
            have hs := dvd_sub hd2X hX₀.2.2
            have heq : (c * X + d) - (c * X₀ + d) = c * (X - X₀) := by ring
            rwa [heq] at hs
          rcases hdiff with ⟨q, hq⟩
          refine hcop₂.dvd_of_dvd_mul_left ⟨q, mul_left_cancel₀ hg₂_mon.ne_zero ?_⟩
          calc g₂ * (c₂ * (X - X₀)) = (g₂ * c₂) * (X - X₀) := by ring
            _ = c * (X - X₀) := by rw [hc₂_eq]
            _ = d₂ ^ 2 * q := hq
            _ = (g₂ * D₂) * q := by rw [← hD₂_eq]
            _ = g₂ * (D₂ * q) := by ring
        exact hL_spec.2.2.2.1 (X - X₀) hD1_dvd hD2_dvd
      · intro hL_dvd
        have hD1_dvd : D₁ ∣ (X - X₀) := dvd_trans hL_spec.2.1 hL_dvd
        have hD2_dvd : D₂ ∣ (X - X₀) := dvd_trans hL_spec.2.2.1 hL_dvd
        constructor
        · rcases hD1_dvd with ⟨q, hq⟩
          have hd1_diff : d₁ ^ 2 ∣ a * (X - X₀) := ⟨a₁ * q, by
            calc a * (X - X₀) = (g₁ * a₁) * (D₁ * q) := by rw [ha₁_eq, hq]
              _ = (g₁ * D₁) * (a₁ * q) := by ring
              _ = d₁ ^ 2 * (a₁ * q) := by rw [hD₁_eq]⟩
          have hadd := dvd_add hX₀.2.1 hd1_diff
          have heq : (a * X₀ + b) + a * (X - X₀) = a * X + b := by ring
          rwa [heq] at hadd
        · rcases hD2_dvd with ⟨q, hq⟩
          have hd2_diff : d₂ ^ 2 ∣ c * (X - X₀) := ⟨c₂ * q, by
            calc c * (X - X₀) = (g₂ * c₂) * (D₂ * q) := by rw [hc₂_eq, hq]
              _ = (g₂ * D₂) * (c₂ * q) := by ring
              _ = d₂ ^ 2 * (c₂ * q) := by rw [hD₂_eq]⟩
          have hadd := dvd_add hX₀.2.2 hd2_diff
          have heq : (c * X₀ + d) + c * (X - X₀) = c * X + d := by ring
          rwa [heq] at hadd
    set R₀ := X₀ %ₘ L
    have hQ₀ : R₀ + L * (X₀ /ₘ L) = X₀ := Polynomial.modByMonic_add_div X₀ L
    have hbij := monicFinset_progression_bijection (N := N) (X₀ := X₀) hL_spec.1 (le_of_lt hL_lt_N)
    have haL_dvd : d₁ ^ 2 ∣ a * L := by
      rcases hL_spec.2.1 with ⟨E₁, hE₁⟩
      exact ⟨a₁ * E₁, by
        calc a * L = (g₁ * a₁) * (D₁ * E₁) := by rw [ha₁_eq, hE₁]
          _ = (g₁ * D₁) * (a₁ * E₁) := by ring
          _ = d₁ ^ 2 * (a₁ * E₁) := by rw [hD₁_eq]⟩
    have hcL_dvd : d₂ ^ 2 ∣ c * L := by
      rcases hL_spec.2.2.1 with ⟨E₂, hE₂⟩
      exact ⟨c₂ * E₂, by
        calc c * L = (g₂ * c₂) * (D₂ * E₂) := by rw [hc₂_eq, hE₂]
          _ = (g₂ * D₂) * (c₂ * E₂) := by ring
          _ = d₂ ^ 2 * (c₂ * E₂) := by rw [hD₂_eq]⟩
    have haR_dvd : d₁ ^ 2 ∣ a * R₀ + b := by
      have hdiff_eq : a * R₀ + b = (a * X₀ + b) - (a * L) * (X₀ /ₘ L) := by
        have : R₀ = X₀ - L * (X₀ /ₘ L) := eq_sub_of_add_eq hQ₀
        rw [this]; ring
      rw [hdiff_eq]
      exact dvd_sub hX₀.2.1 (dvd_mul_of_dvd_left haL_dvd _)
    have hcR_dvd : d₂ ^ 2 ∣ c * R₀ + d := by
      have hdiff_eq : c * R₀ + d = (c * X₀ + d) - (c * L) * (X₀ /ₘ L) := by
        have : R₀ = X₀ - L * (X₀ /ₘ L) := eq_sub_of_add_eq hQ₀
        rw [this]; ring
      rw [hdiff_eq]
      exact dvd_sub hX₀.2.2 (dvd_mul_of_dvd_left hcL_dvd _)
    set A := (a * L) /ₘ (d₁ ^ 2)
    set B := (a * R₀ + b) /ₘ (d₁ ^ 2)
    set C_p := (c * L) /ₘ (d₂ ^ 2)
    set D_p := (c * R₀ + d) /ₘ (d₂ ^ 2)
    have hA_eq : d₁ ^ 2 * A = a * L := mul_divByMonic_eq_of_dvd hd₁2_mon haL_dvd
    have hB_eq : d₁ ^ 2 * B = a * R₀ + b := mul_divByMonic_eq_of_dvd hd₁2_mon haR_dvd
    have hC_eq : d₂ ^ 2 * C_p = c * L := mul_divByMonic_eq_of_dvd hd₂2_mon hcL_dvd
    have hD_eq : d₂ ^ 2 * D_p = c * R₀ + d := mul_divByMonic_eq_of_dvd hd₂2_mon hcR_dvd
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hA_eq
      exact mul_ne_zero ha hL_spec.1.ne_zero hA_eq.symm
    have hC_ne : C_p ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hC_eq
      exact mul_ne_zero hc hL_spec.1.ne_zero hC_eq.symm
    have hdet_new : A * D_p - C_p * B ≠ 0 := by
      intro h0
      have hmul : d₁ ^ 2 * d₂ ^ 2 * (A * D_p - C_p * B) = L * (a * d - c * b) := by
        calc d₁ ^ 2 * d₂ ^ 2 * (A * D_p - C_p * B)
            = (d₁ ^ 2 * A) * (d₂ ^ 2 * D_p) - (d₂ ^ 2 * C_p) * (d₁ ^ 2 * B) := by ring
          _ = (a * L) * (c * R₀ + d) - (c * L) * (a * R₀ + b) := by rw [hA_eq, hB_eq, hC_eq, hD_eq]
          _ = L * (a * d - c * b) := by ring
      rw [h0, mul_zero] at hmul
      exact mul_ne_zero hL_spec.1.ne_zero hdet hmul.symm
    have hA_deg_eq : (d₁ ^ 2).natDegree + A.natDegree = a.natDegree + L.natDegree := by
      rw [← Polynomial.natDegree_mul hd₁2_mon.ne_zero hA_ne, hA_eq,
          Polynomial.natDegree_mul ha hL_spec.1.ne_zero]
    have hC_deg_eq : (d₂ ^ 2).natDegree + C_p.natDegree = c.natDegree + L.natDegree := by
      rw [← Polynomial.natDegree_mul hd₂2_mon.ne_zero hC_ne, hC_eq,
          Polynomial.natDegree_mul hc hL_spec.1.ne_zero]
    have hM_ge : (N : ℝ) - 4 * (u : ℝ) ≤ (M : ℝ) := by
      have h1 : (M : ℝ) = (N : ℝ) - (L.natDegree : ℝ) := Nat.cast_sub (le_of_lt hL_lt_N)
      have h2 : (L.natDegree : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast hL_deg_le
      linarith
    have hM_real : (1 - 4 * α) * (N : ℝ) ≤ (M : ℝ) := by linarith
    have hA_deg_le : (A.natDegree : ℝ) ≤ ε₀ * (M : ℝ) := by
      have h1 : (A.natDegree : ℝ) ≤ (a.natDegree : ℝ) + (L.natDegree : ℝ) := by
        have : A.natDegree ≤ a.natDegree + L.natDegree := by omega
        exact_mod_cast this
      have h2 : (L.natDegree : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast hL_deg_le
      nlinarith
    have hC_deg_le : (C_p.natDegree : ℝ) ≤ ε₀ * (M : ℝ) := by
      have h1 : (C_p.natDegree : ℝ) ≤ (c.natDegree : ℝ) + (L.natDegree : ℝ) := by
        have : C_p.natDegree ≤ c.natDegree + L.natDegree := by omega
        exact_mod_cast this
      have h2 : (L.natDegree : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast hL_deg_le
      nlinarith
    have hdiv1 : ∀ Y : Polynomial (ZMod 3),
        (a * (L * Y + R₀) + b) /ₘ (d₁ ^ 2) = A * Y + B := by
      intro Y
      have heq : a * (L * Y + R₀) + b = d₁ ^ 2 * (A * Y + B) := by
        calc a * (L * Y + R₀) + b = (a * L) * Y + (a * R₀ + b) := by ring
          _ = (d₁ ^ 2 * A) * Y + d₁ ^ 2 * B := by rw [hA_eq, hB_eq]
          _ = d₁ ^ 2 * (A * Y + B) := by ring
      rw [heq, divByMonic_mul_left_eq hd₁2_mon]
    have hdiv2 : ∀ Y : Polynomial (ZMod 3),
        (c * (L * Y + R₀) + d) /ₘ (d₂ ^ 2) = C_p * Y + D_p := by
      intro Y
      have heq : c * (L * Y + R₀) + d = d₂ ^ 2 * (C_p * Y + D_p) := by
        calc c * (L * Y + R₀) + d = (c * L) * Y + (c * R₀ + d) := by ring
          _ = (d₂ ^ 2 * C_p) * Y + d₂ ^ 2 * D_p := by rw [hC_eq, hD_eq]
          _ = d₂ ^ 2 * (C_p * Y + D_p) := by ring
      rw [heq, divByMonic_mul_left_eq hd₂2_mon]
    have hAB_mon : ∀ Y ∈ monicFinset M,
        (A * Y + B).Monic ∧ (A * Y + B).natDegree = M + A.natDegree := by
      intro Y hY
      have hX_mem : L * Y + R₀ ∈ monicFinset N := (Finset.mem_filter.mp (hbij.1 Y hY)).1
      have hX_mon := hab_mon (L * Y + R₀) hX_mem
      have heq : d₁ ^ 2 * (A * Y + B) = a * (L * Y + R₀) + b := by
        calc d₁ ^ 2 * (A * Y + B) = (d₁ ^ 2 * A) * Y + d₁ ^ 2 * B := by ring
          _ = (a * L) * Y + (a * R₀ + b) := by rw [hA_eq, hB_eq]
          _ = a * (L * Y + R₀) + b := by ring
      have hmon : (A * Y + B).Monic := monic_of_mul_monic hd₁2_mon (heq.symm ▸ hX_mon.1)
      refine ⟨hmon, ?_⟩
      have hdeg : (d₁ ^ 2).natDegree + (A * Y + B).natDegree = N + a.natDegree := by
        rw [← Polynomial.natDegree_mul hd₁2_mon.ne_zero hmon.ne_zero, heq, hX_mon.2]
      omega
    have hCD_mon : ∀ Y ∈ monicFinset M,
        (C_p * Y + D_p).Monic ∧ (C_p * Y + D_p).natDegree = M + C_p.natDegree := by
      intro Y hY
      have hX_mem : L * Y + R₀ ∈ monicFinset N := (Finset.mem_filter.mp (hbij.1 Y hY)).1
      have hX_mon := hcd_mon (L * Y + R₀) hX_mem
      have heq : d₂ ^ 2 * (C_p * Y + D_p) = c * (L * Y + R₀) + d := by
        calc d₂ ^ 2 * (C_p * Y + D_p) = (d₂ ^ 2 * C_p) * Y + d₂ ^ 2 * D_p := by ring
          _ = (c * L) * Y + (c * R₀ + d) := by rw [hC_eq, hD_eq]
          _ = c * (L * Y + R₀) + d := by ring
      have hmon : (C_p * Y + D_p).Monic := monic_of_mul_monic hd₂2_mon (heq.symm ▸ hX_mon.1)
      refine ⟨hmon, ?_⟩
      have hdeg : (d₂ ^ 2).natDegree + (C_p * Y + D_p).natDegree = N + c.natDegree := by
        rw [← Polynomial.natDegree_mul hd₂2_mon.ne_zero hmon.ne_zero, heq, hX_mon.2]
      omega
    let ψ' : Polynomial (ZMod 3) → ℂ := fun v => ψ (L * v)
    have hψ'0 : ψ' 0 = 1 := by simp [ψ', hψ0]
    have hψ'add : ∀ u v, ψ' (u + v) = ψ' u * ψ' v := fun u v => by
      simp [ψ', mul_add, hψadd]
    have hψ'norm : ∀ u, ‖ψ' u‖ = 1 := fun u => hψnorm _
    have hMu_app := hMu M hM_ge1 (monicFinset M) (fun _ => mem_monicFinset) polyMu polyMu_spec
      A B C_p D_p hA_ne hC_ne hdet_new hA_deg_le hC_deg_le hAB_mon hCD_mon
      ψ' hψ'0 hψ'add hψ'norm
    have hS_img : S = (monicFinset M).image (fun Y => L * Y + R₀) := by
      rw [hS_eq]
      ext X
      simp only [Finset.mem_image]
      exact ⟨fun hX => hbij.2 X hX, fun ⟨Y, hY, hXY⟩ => hXY ▸ hbij.1 Y hY⟩
    have hinj : Set.InjOn (fun Y => L * Y + R₀) (monicFinset M) := by
      intro Y₁ _ Y₂ _ h
      exact mul_left_cancel₀ hL_spec.1.ne_zero (add_right_cancel h)
    set phase : ℂ := ψ (L * Polynomial.X ^ M + R₀ - Polynomial.X ^ N)
    have hinner_eq :
        ((3 : ℂ) ^ N)⁻¹ *
          S.sum (fun X =>
            ψ (X - Polynomial.X ^ N) *
              (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
              (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ)) =
        phase * ((3 : ℂ) ^ L.natDegree)⁻¹ *
          (((3 : ℂ) ^ M)⁻¹ *
            (monicFinset M).sum (fun Y =>
              ψ' (Y - Polynomial.X ^ M) *
                (polyMu (A * Y + B) : ℂ) *
                (polyMu (C_p * Y + D_p) : ℂ))) := by
      have hsum_eq :
          S.sum (fun X =>
            ψ (X - Polynomial.X ^ N) *
              (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
              (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ)) =
          phase * (monicFinset M).sum (fun Y =>
            ψ' (Y - Polynomial.X ^ M) *
              (polyMu (A * Y + B) : ℂ) *
              (polyMu (C_p * Y + D_p) : ℂ)) := by
        rw [hS_img, Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [hdiv1 Y, hdiv2 Y]
        have hpoly : L * Y + R₀ - Polynomial.X ^ N =
            (L * Polynomial.X ^ M + R₀ - Polynomial.X ^ N) + L * (Y - Polynomial.X ^ M) := by ring
        rw [hpoly, hψadd]
        simp only [phase, ψ']
        ring
      have hpowN : (3 : ℂ) ^ N = (3 : ℂ) ^ L.natDegree * (3 : ℂ) ^ M := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsum_eq, hpowN, mul_inv]
      ring
    change ‖((3 : ℂ) ^ N)⁻¹ * S.sum _‖ ≤ _
    rw [hinner_eq, norm_mul, norm_mul, hψnorm, one_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hinv_le1 : ((3 : ℝ) ^ L.natDegree)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hexp_le : -(δ₀ * (M : ℝ)) ≤ -(δ₀' * ((N : ℝ) - 4 * (u : ℝ))) := by
      have h1 : δ₀' * ((N : ℝ) - 4 * (u : ℝ)) ≤ δ₀' * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_ge hδ₀'_pos.le
      have h2 : δ₀' * (M : ℝ) ≤ δ₀ * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hδ₀'_le_δ₀ hM_nonneg
      linarith
    calc ((3 : ℝ) ^ L.natDegree)⁻¹ *
          ‖((3 : ℂ) ^ M)⁻¹ *
            ∑ Y ∈ monicFinset M,
              ψ' (Y - Polynomial.X ^ M) * (polyMu (A * Y + B) : ℂ) * (polyMu (C_p * Y + D_p) : ℂ)‖
        ≤ 1 * (C₀ * (3 : ℝ) ^ (-(δ₀ * (M : ℝ)))) :=
          mul_le_mul hinv_le1 hMu_app (norm_nonneg _) zero_le_one
      _ = C₀ * (3 : ℝ) ^ (-(δ₀ * (M : ℝ))) := one_mul _
      _ ≤ C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) hC₀.le
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change ‖((3 : ℂ) ^ N)⁻¹ * S.sum _‖ ≤ _
    rw [hS_empty, Finset.sum_empty, mul_zero, norm_zero]
    exact mul_nonneg hC₀.le (Real.rpow_nonneg (by norm_num) _)

/-- Deduction of small-slope exponential two-point Liouville (`lam * lam`) cancellation
from small-slope exponential two-point Möbius (`mu * mu`) cancellation via the
polynomial square-sieve over `F_3[T]`. -/
theorem lam_lam_small_slope_bound
    (ε₀ δ₀ C₀ : ℝ) (hε₀ : 0 < ε₀) (hδ₀ : 0 < δ₀) (hC₀ : 0 < C₀)
    (hMu :
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (MN : Finset (Polynomial (ZMod 3))),
          (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (a b c d : Polynomial (ZMod 3)),
          a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
          (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
          (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
          (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
          (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ N)⁻¹ *
            MN.sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
            C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ)))) :
    ∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ δ₁ < 1 ∧ 0 < C₁ ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (lam : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → lam f = 0) ∧
            (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
        ∀ (a b c d : Polynomial (ZMod 3)),
          a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
          (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
          (∀ X ∈ monicFinset N, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
          (∀ X ∈ monicFinset N, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ N)⁻¹ *
            (monicFinset N).sum (fun X =>
              ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
            C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) := by
  set δ₀' : ℝ := min δ₀ (1 / 2)
  have hδ₀'_pos : 0 < δ₀' := lt_min hδ₀ (by norm_num)
  have hδ₀'_le_δ₀ : δ₀' ≤ δ₀ := min_le_left _ _
  set α : ℝ := min (min (δ₀' / (4 + 8 * δ₀')) (ε₀ / 16)) (1 / 16)
  have hα_pos : 0 < α := by
    refine lt_min (lt_min ?_ (by linarith)) (by norm_num)
    exact div_pos hδ₀'_pos (by linarith)
  have hα_le_16 : α ≤ 1 / 16 := min_le_right _ _
  have hα_le_ε₀ : α ≤ ε₀ / 16 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hα_le_δ₀ : α ≤ δ₀' / (4 + 8 * δ₀') := le_trans (min_le_left _ _) (min_le_left _ _)
  have hα_eps : α / 2 + 4 * α ≤ ε₀ * (1 - 4 * α) := by nlinarith
  refine ⟨α / 2, α / 2, 9 * C₀ + 6, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro N hN lam hlam a b c d ha hc hdet ha_deg hc_deg hab_mon hcd_mon ψ hψ0 hψadd hψnorm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  set u : ℕ := Nat.floor (α * (N : ℝ))
  have hu_le : (u : ℝ) ≤ α * (N : ℝ) := Nat.floor_le (mul_nonneg hα_pos.le hN_pos.le)
  have hu_gt : α * (N : ℝ) - 1 < (u : ℝ) := by
    have := Nat.lt_floor_add_one (α * (N : ℝ))
    linarith
  have h4u_lt_N : 4 * u < N := by
    have h4uR : (4 * u : ℝ) < (N : ℝ) := by
      have : (4 * u : ℝ) ≤ 4 * (α * (N : ℝ)) := by linarith
      nlinarith
    exact_mod_cast h4uR
  let L₁ : Polynomial (ZMod 3) → ℤ := fun X =>
    ((monicFinsetLe u).filter (fun d₁ => d₁ ^ 2 ∣ a * X + b)).sum
      (fun d₁ => polyMu ((a * X + b) /ₘ (d₁ ^ 2)))
  let L₂ : Polynomial (ZMod 3) → ℤ := fun X =>
    ((monicFinsetLe u).filter (fun d₂ => d₂ ^ 2 ∣ c * X + d)).sum
      (fun d₂ => polyMu ((c * X + d) /ₘ (d₂ ^ 2)))
  let S_main : ℂ := ((3 : ℂ) ^ N)⁻¹ *
    (monicFinset N).sum (fun X => ψ (X - Polynomial.X ^ N) * (L₁ X : ℂ) * (L₂ X : ℂ))
  let S_tail1 : ℂ := ((3 : ℂ) ^ N)⁻¹ *
    (monicFinset N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - L₁ X : ℤ) : ℂ) * (lam (c * X + d) : ℂ))
  let S_tail2 : ℂ := ((3 : ℂ) ^ N)⁻¹ *
    (monicFinset N).sum (fun X =>
      ψ (X - Polynomial.X ^ N) * (L₁ X : ℂ) * ((lam (c * X + d) - L₂ X : ℤ) : ℂ))
  have hdecomp :
      ((3 : ℂ) ^ N)⁻¹ *
        (monicFinset N).sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ)) =
      S_main + S_tail1 + S_tail2 := by
    simp only [S_main, S_tail1, S_tail2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun X _ => ?_
    push_cast
    ring
  have hlam_norm : ∀ f : Polynomial (ZMod 3), ‖(lam f : ℂ)‖ ≤ 1 := by
    intro f
    by_cases hf : f = 0
    · rw [(hlam f).1 hf]; simp
    · rw [(hlam f).2 hf]; simp
  have hnorm3N : ‖((3 : ℂ) ^ N)⁻¹‖ = ((3 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  -- Bound S_tail1
  have htail1 : ‖S_tail1‖ ≤ 3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by
    have h1 : ‖S_tail1‖ ≤ ((3 : ℝ) ^ N)⁻¹ *
        ∑ X ∈ monicFinset N,
          (((monicFinsetLe ((N + a.natDegree) / 2)).filter
            (fun d₁ => u < d₁.natDegree ∧ d₁ ^ 2 ∣ a * X + b)).card : ℝ) := by
      simp only [S_tail1, norm_mul, hnorm3N]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ X ∈ monicFinset N,
              ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - L₁ X : ℤ) : ℂ) * (lam (c * X + d) : ℂ)‖
          ≤ ∑ X ∈ monicFinset N,
              ‖ψ (X - Polynomial.X ^ N) * ((lam (a * X + b) - L₁ X : ℤ) : ℂ) * (lam (c * X + d) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ X ∈ monicFinset N,
              (((monicFinsetLe ((N + a.natDegree) / 2)).filter
                (fun d₁ => u < d₁.natDegree ∧ d₁ ^ 2 ∣ a * X + b)).card : ℝ) := by
            refine Finset.sum_le_sum fun X hX => ?_
            rw [norm_mul, norm_mul, hψnorm, one_mul]
            have hbound := (norm_trunc_main_and_tail hlam (hab_mon X hX).1 u).2
            rw [(hab_mon X hX).2] at hbound
            calc ‖((lam (a * X + b) - L₁ X : ℤ) : ℂ)‖ * ‖(lam (c * X + d) : ℂ)‖
                ≤ ‖((lam (a * X + b) - L₁ X : ℤ) : ℂ)‖ * 1 :=
                  mul_le_mul_of_nonneg_left (hlam_norm _) (norm_nonneg _)
              _ = ‖((lam (a * X + b) - L₁ X : ℤ) : ℂ)‖ := mul_one _
              _ ≤ _ := hbound
    have h2 := le_trans h1
      (mul_le_mul_of_nonneg_left (tail_sum_linear_bound (N := N) (u := u) (b := b) ha) (by positivity))
    have h3 : ((3 : ℝ) ^ N)⁻¹ * (3 : ℝ) ^ ((N : ℝ) + (a.natDegree : ℝ) - (u : ℝ)) =
        (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    rw [h3] at h2
    refine le_trans h2 ?_
    have hexp : (a.natDegree : ℝ) - (u : ℝ) ≤ 1 + (-(α / 2 * (N : ℝ))) := by linarith
    calc (3 : ℝ) ^ ((a.natDegree : ℝ) - (u : ℝ))
        ≤ (3 : ℝ) ^ (1 + (-(α / 2 * (N : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  -- Bound S_tail2
  have htail2 : ‖S_tail2‖ ≤ 3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by
    have h1 : ‖S_tail2‖ ≤ ((3 : ℝ) ^ N)⁻¹ *
        ∑ X ∈ monicFinset N,
          (((monicFinsetLe ((N + c.natDegree) / 2)).filter
            (fun d₂ => u < d₂.natDegree ∧ d₂ ^ 2 ∣ c * X + d)).card : ℝ) := by
      simp only [S_tail2, norm_mul, hnorm3N]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ X ∈ monicFinset N,
              ψ (X - Polynomial.X ^ N) * (L₁ X : ℂ) * ((lam (c * X + d) - L₂ X : ℤ) : ℂ)‖
          ≤ ∑ X ∈ monicFinset N,
              ‖ψ (X - Polynomial.X ^ N) * (L₁ X : ℂ) * ((lam (c * X + d) - L₂ X : ℤ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ X ∈ monicFinset N,
              (((monicFinsetLe ((N + c.natDegree) / 2)).filter
                (fun d₂ => u < d₂.natDegree ∧ d₂ ^ 2 ∣ c * X + d)).card : ℝ) := by
            refine Finset.sum_le_sum fun X hX => ?_
            rw [norm_mul, norm_mul, hψnorm, one_mul]
            have hL1 := (norm_trunc_main_and_tail hlam (hab_mon X hX).1 u).1
            have hbound := (norm_trunc_main_and_tail hlam (hcd_mon X hX).1 u).2
            rw [(hcd_mon X hX).2] at hbound
            calc ‖(L₁ X : ℂ)‖ * ‖((lam (c * X + d) - L₂ X : ℤ) : ℂ)‖
                ≤ 1 * ‖((lam (c * X + d) - L₂ X : ℤ) : ℂ)‖ :=
                  mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)
              _ = ‖((lam (c * X + d) - L₂ X : ℤ) : ℂ)‖ := one_mul _
              _ ≤ _ := hbound
    have h2 := le_trans h1
      (mul_le_mul_of_nonneg_left (tail_sum_linear_bound (N := N) (u := u) (b := d) hc) (by positivity))
    have h3 : ((3 : ℝ) ^ N)⁻¹ * (3 : ℝ) ^ ((N : ℝ) + (c.natDegree : ℝ) - (u : ℝ)) =
        (3 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ)) := by
      rw [← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; ring
    rw [h3] at h2
    refine le_trans h2 ?_
    have hexp : (c.natDegree : ℝ) - (u : ℝ) ≤ 1 + (-(α / 2 * (N : ℝ))) := by linarith
    calc (3 : ℝ) ^ ((c.natDegree : ℝ) - (u : ℝ))
        ≤ (3 : ℝ) ^ (1 + (-(α / 2 * (N : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  -- Swap sums in S_main
  let innerSum : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ := fun d₁ d₂ =>
    ((3 : ℂ) ^ N)⁻¹ *
      ((monicFinset N).filter (fun X => d₁ ^ 2 ∣ a * X + b ∧ d₂ ^ 2 ∣ c * X + d)).sum
        (fun X =>
          ψ (X - Polynomial.X ^ N) *
            (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
            (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ))
  have hS_main_eq : S_main =
      ∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂ := by
    simp only [S_main, innerSum]
    have hinner : ∀ X ∈ monicFinset N,
        ψ (X - Polynomial.X ^ N) * (L₁ X : ℂ) * (L₂ X : ℂ) =
        ∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u,
          if d₁ ^ 2 ∣ a * X + b ∧ d₂ ^ 2 ∣ c * X + d then
            ψ (X - Polynomial.X ^ N) *
              (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
              (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ)
          else 0 := by
      intro X _
      simp only [L₁, L₂, Int.cast_sum]
      calc ψ (X - Polynomial.X ^ N) *
            (∑ d₁ ∈ (monicFinsetLe u).filter (fun d₁ => d₁ ^ 2 ∣ a * X + b),
              (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ)) *
            (∑ d₂ ∈ (monicFinsetLe u).filter (fun d₂ => d₂ ^ 2 ∣ c * X + d),
              (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ))
          = (∑ d₁ ∈ monicFinsetLe u,
              if d₁ ^ 2 ∣ a * X + b then
                ψ (X - Polynomial.X ^ N) * (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ)
              else 0) *
            (∑ d₂ ∈ monicFinsetLe u,
              if d₂ ^ 2 ∣ c * X + d then (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ) else 0) := by
            congr 1
            · rw [Finset.mul_sum, Finset.sum_filter]
            · rw [Finset.sum_filter]
        _ = ∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u,
              if d₁ ^ 2 ∣ a * X + b ∧ d₂ ^ 2 ∣ c * X + d then
                ψ (X - Polynomial.X ^ N) *
                  (polyMu ((a * X + b) /ₘ (d₁ ^ 2)) : ℂ) *
                  (polyMu ((c * X + d) /ₘ (d₂ ^ 2)) : ℂ)
              else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases h1 : d₁ ^ 2 ∣ a * X + b <;> by_cases h2 : d₂ ^ 2 ∣ c * X + d <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    congr 1
    rw [← Finset.sum_filter]
  -- Bound S_main using inner_sum_progression_bound
  have hmain : ‖S_main‖ ≤ 9 * C₀ * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by
    rw [hS_main_eq]
    have hcard_u : ((monicFinsetLe u).card : ℝ) ≤ 3 * (3 : ℝ) ^ (u : ℝ) := by
      have hnat : ((monicFinsetLe u).card : ℝ) ≤ ((3 ^ (u + 1) : ℕ) : ℝ) := by
        exact_mod_cast card_monicFinsetLe_le u
      refine le_trans hnat ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm, Real.rpow_natCast]
    have h1 : ‖∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂‖ ≤
        ((monicFinsetLe u).card : ℝ) * (((monicFinsetLe u).card : ℝ) *
          (C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ)))))) := by
      calc ‖∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂‖
          ≤ ∑ d₁ ∈ monicFinsetLe u, ‖∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂‖ := norm_sum_le _ _
        _ ≤ ∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, ‖innerSum d₁ d₂‖ :=
            Finset.sum_le_sum fun d₁ _ => norm_sum_le _ _
        _ ≤ ∑ _d₁ ∈ monicFinsetLe u, ∑ _d₂ ∈ monicFinsetLe u,
              C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ)))) :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ =>
              inner_sum_progression_bound hε₀ hδ₀'_pos hδ₀'_le_δ₀ hC₀ hα_eps hMu
                hN_pos hu_le h4u_lt_N ha hc hdet ha_deg hc_deg hab_mon hcd_mon
                hψ0 hψadd hψnorm hd₁ hd₂
        _ = ((monicFinsetLe u).card : ℝ) * (((monicFinsetLe u).card : ℝ) *
              (C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ)))))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
    have h2 : ((monicFinsetLe u).card : ℝ) * ((monicFinsetLe u).card : ℝ) ≤
        9 * (3 : ℝ) ^ (2 * (u : ℝ)) := by
      have hsq : ((monicFinsetLe u).card : ℝ) * ((monicFinsetLe u).card : ℝ) ≤
          (3 * (3 : ℝ) ^ (u : ℝ)) * (3 * (3 : ℝ) ^ (u : ℝ)) :=
        mul_le_mul hcard_u hcard_u (Nat.cast_nonneg _) (by positivity)
      refine le_trans hsq ?_
      have hpow : (3 : ℝ) ^ (u : ℝ) * (3 : ℝ) ^ (u : ℝ) = (3 : ℝ) ^ (2 * (u : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), two_mul]
      linarith [hpow]
    have h3 : ‖∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂‖ ≤
        9 * C₀ * (3 : ℝ) ^ (2 * (u : ℝ) - δ₀' * ((N : ℝ) - 4 * (u : ℝ))) := by
      calc ‖∑ d₁ ∈ monicFinsetLe u, ∑ d₂ ∈ monicFinsetLe u, innerSum d₁ d₂‖
          ≤ (((monicFinsetLe u).card : ℝ) * ((monicFinsetLe u).card : ℝ)) *
              (C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ))))) := by linarith
        _ ≤ (9 * (3 : ℝ) ^ (2 * (u : ℝ))) *
              (C₀ * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ))))) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hC₀.le (Real.rpow_nonneg (by norm_num) _))
        _ = 9 * C₀ * ((3 : ℝ) ^ (2 * (u : ℝ)) * (3 : ℝ) ^ (-(δ₀' * ((N : ℝ) - 4 * (u : ℝ))))) := by
            ring
        _ = 9 * C₀ * (3 : ℝ) ^ (2 * (u : ℝ) - δ₀' * ((N : ℝ) - 4 * (u : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← sub_eq_add_neg]
    refine le_trans h3 ?_
    have hα_mul : (2 + 4 * δ₀') * α ≤ δ₀' / 2 := by
      have hpos : (0 : ℝ) < 4 + 8 * δ₀' := by linarith
      have hmul := mul_le_mul_of_nonneg_left hα_le_δ₀ hpos.le
      rw [mul_div_cancel₀ _ hpos.ne'] at hmul
      linarith
    have hα_half : α / 2 ≤ δ₀' / 2 := by
      have : α ≤ δ₀' / 4 := by
        refine le_trans hα_le_δ₀ ?_
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith
      linarith
    have hexp : 2 * (u : ℝ) - δ₀' * ((N : ℝ) - 4 * (u : ℝ)) ≤ -(α / 2 * (N : ℝ)) := by
      have h1 : 2 * (u : ℝ) - δ₀' * ((N : ℝ) - 4 * (u : ℝ)) =
          -δ₀' * (N : ℝ) + (2 + 4 * δ₀') * (u : ℝ) := by ring
      rw [h1]
      have h2 : (2 + 4 * δ₀') * (u : ℝ) ≤ (2 + 4 * δ₀') * (α * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hu_le (by linarith)
      have h3 : (2 + 4 * δ₀') * (α * (N : ℝ)) ≤ (δ₀' / 2) * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right hα_mul hN_pos.le
        linarith
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by linarith)
  rw [hdecomp]
  calc ‖S_main + S_tail1 + S_tail2‖
      ≤ ‖S_main + S_tail1‖ + ‖S_tail2‖ := norm_add_le _ _
    _ ≤ ‖S_main‖ + ‖S_tail1‖ + ‖S_tail2‖ := by linarith [norm_add_le S_main S_tail1]
    _ ≤ 9 * C₀ * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) +
        3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) +
        3 * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by linarith
    _ = (9 * C₀ + 6) * (3 : ℝ) ^ (-(α / 2 * (N : ℝ))) := by ring

end

end F3ChowlaRetainedMatrix
