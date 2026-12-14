import Mathlib

/-!
# Rectangle Shift-Averaging Lemma for Type II Bilinear Sums

Pure Mathlib module proving `shift_average_box`: any large 1-bounded sum on
`[M, 2M] × [K, 2K]` admits an arithmetic subgrid `(ℓ₀ + u a, m₀ + v b)` of size
`U_s × V_s` with correlation at least `δ / 8`, provided the boundary loss is `≤ δ / 4`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-- Rectangle shift-averaging: extracts a subgrid `(ℓ₀ + u a, m₀ + v b)` (`u < U_s`, `v < V_s`)
carrying correlation `≥ (δ / 8) * U_s * V_s`. -/
theorem shift_average_box {M K a b U_s V_s : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hUs : 1 ≤ U_s) (hVs : 1 ≤ V_s) {δ : ℝ} (hδ : 0 < δ)
    (g : ℕ → ℕ → ℂ) (hg_supp : ∀ ℓ m, (ℓ ∉ Icc M (2 * M) ∨ m ∉ Icc K (2 * K)) → g ℓ m = 0)
    (hg_le1 : ∀ ℓ m, ‖g ℓ m‖ ≤ 1)
    (hS₀_lb : δ * (M : ℝ) * (K : ℝ) ≤ ‖∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g ℓ m‖)
    (hshift_bd : 4 * ((U_s * a : ℕ) : ℝ) * (K : ℝ) + 4 * ((V_s * b : ℕ) : ℝ) * (M : ℝ) ≤
      (δ / 4) * (M : ℝ) * (K : ℝ)) :
    ∃ ℓ₀ ∈ Icc M (2 * M), ∃ m₀ ∈ Icc K (2 * K),
      (δ / 8) * (U_s : ℝ) * (V_s : ℝ) ≤
        ‖∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, g (ℓ₀ + u * a) (m₀ + v * b)‖ := by
  classical
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hUsR : (0 : ℝ) < (U_s : ℝ) := Nat.cast_pos.mpr hUs
  have hVsR : (0 : ℝ) < (V_s : ℝ) := Nat.cast_pos.mpr hVs
  set S₀ : ℂ := ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g ℓ m
  have hshift_each : ∀ u ∈ Finset.range U_s, ∀ v ∈ Finset.range V_s,
      ‖S₀ - ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b)‖ ≤
        (δ / 4) * (M : ℝ) * (K : ℝ) := by
    intro u hu v hv
    have hu' := Finset.mem_range.mp hu; have hv' := Finset.mem_range.mp hv
    set R := Icc M (2 * M) ×ˢ Icc K (2 * K)
    set Rsub := R.filter (fun p => M + u * a ≤ p.1 ∧ K + v * b ≤ p.2)
    have hshift_eq : ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b) =
        ∑ p ∈ Rsub, g p.1 p.2 := by
      rw [← Finset.sum_product']
      have hfilt : ∑ p ∈ R, g (p.1 + u * a) (p.2 + v * b) =
          ∑ p ∈ R.filter (fun p => p.1 + u * a ≤ 2 * M ∧ p.2 + v * b ≤ 2 * K),
            g (p.1 + u * a) (p.2 + v * b) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpR hnot => ?_
        rcases Finset.mem_product.mp hpR with ⟨h1, h2⟩
        have := mem_Icc.mp h1; have := mem_Icc.mp h2
        apply hg_supp
        by_contra hboth; push Not at hboth
        exact hnot (Finset.mem_filter.mpr ⟨hpR, (mem_Icc.mp hboth.1).2, (mem_Icc.mp hboth.2).2⟩)
      rw [hfilt]
      refine Finset.sum_nbij (fun p => (p.1 + u * a, p.2 + v * b))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpR, hle⟩
          rcases Finset.mem_product.mp hpR with ⟨h1, h2⟩
          have := mem_Icc.mp h1; have := mem_Icc.mp h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hle.1⟩,
            mem_Icc.mpr ⟨by omega, hle.2⟩⟩, by omega, by omega⟩)
        (fun p₁ _ p₂ _ hEq => by simp only [Prod.mk.injEq] at hEq; exact Prod.ext (by omega) (by omega))
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqR, hge⟩
          rcases Finset.mem_product.mp hqR with ⟨h1, h2⟩
          have := mem_Icc.mp h1; have := mem_Icc.mp h2
          exact ⟨(q.1 - u * a, q.2 - v * b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega, by omega⟩,
            Prod.ext (by change q.1 - u * a + u * a = q.1; omega)
              (by change q.2 - v * b + v * b = q.2; omega)⟩)
        (fun _ _ => rfl)
    have hdiff_eq : S₀ - ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b) =
        ∑ p ∈ R \ Rsub, g p.1 p.2 := by
      rw [hshift_eq]; dsimp only [S₀]; rw [← Finset.sum_product']
      exact (Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)).symm
    have hcard_sdiff : ((R \ Rsub).card : ℝ) ≤ 4 * ((U_s * a : ℕ) : ℝ) * (K : ℝ) +
        4 * ((V_s * b : ℕ) : ℝ) * (M : ℝ) := by
      have hsub_u : R \ Rsub ⊆ (Ico M (M + u * a) ×ˢ Icc K (2 * K)) ∪
          (Icc M (2 * M) ×ˢ Ico K (K + v * b)) := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpR, hnot⟩
        rcases Finset.mem_product.mp hpR with ⟨h1, h2⟩
        have h1' := mem_Icc.mp h1; have h2' := mem_Icc.mp h2
        by_cases hA : p.1 < M + u * a
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1'.1, hA⟩, h2⟩)
        · have hB : p.2 < K + v * b := by
            by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hpR, by omega, by omega⟩)
          exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, Finset.mem_Ico.mpr ⟨h2'.1, hB⟩⟩)
      have hc : (R \ Rsub).card ≤ u * a * (K + 1) + (M + 1) * (v * b) := by
        calc (R \ Rsub).card ≤ ((Ico M (M + u * a) ×ˢ Icc K (2 * K)) ∪
                (Icc M (2 * M) ×ˢ Ico K (K + v * b))).card := Finset.card_le_card hsub_u
          _ ≤ (Ico M (M + u * a) ×ˢ Icc K (2 * K)).card + (Icc M (2 * M) ×ˢ Ico K (K + v * b)).card :=
              Finset.card_union_le _ _
          _ = u * a * (K + 1) + (M + 1) * (v * b) := by
              simp only [Finset.card_product, Nat.card_Ico, Nat.card_Icc]
              have h1 : M + u * a - M = u * a := Nat.add_sub_cancel_left M (u * a)
              have h2 : K + v * b - K = v * b := Nat.add_sub_cancel_left K (v * b)
              have h3 : 2 * K + 1 - K = K + 1 := by omega
              have h4 : 2 * M + 1 - M = M + 1 := by omega
              rw [h1, h2, h3, h4]
      have h1 : (u * a * (K + 1) : ℕ) ≤ 4 * (U_s * a) * K := by
        calc u * a * (K + 1) ≤ (U_s * a) * (2 * K) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right a hu'.le) (by omega)
          _ = 2 * ((U_s * a) * K) := by ring
          _ ≤ 4 * ((U_s * a) * K) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 4 * (U_s * a) * K := by ring
      have h2 : ((M + 1) * (v * b) : ℕ) ≤ 4 * (V_s * b) * M := by
        calc (M + 1) * (v * b) ≤ (2 * M) * (V_s * b) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right b hv'.le)
          _ = 2 * ((V_s * b) * M) := by ring
          _ ≤ 4 * ((V_s * b) * M) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 4 * (V_s * b) * M := by ring
      exact_mod_cast (hc.trans (Nat.add_le_add h1 h2))
    rw [hdiff_eq]
    calc ‖∑ p ∈ R \ Rsub, g p.1 p.2‖ ≤ ∑ _p ∈ R \ Rsub, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hg_le1 p.1 p.2)
      _ = ((R \ Rsub).card : ℝ) := by simp
      _ ≤ (δ / 4) * (M : ℝ) * (K : ℝ) := hcard_sdiff.trans hshift_bd
  have havg : (3 * δ / 4) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) ≤
      ‖∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
        ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b)‖ := by
    have hswap : ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
          ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b) =
        ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
          ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b) := by
      calc _ = ∑ ℓ ∈ Icc M (2 * M), ∑ u ∈ Finset.range U_s, ∑ m ∈ Icc K (2 * K),
              ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
              ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b) := Finset.sum_comm
        _ = ∑ u ∈ Finset.range U_s, ∑ ℓ ∈ Icc M (2 * M), ∑ v ∈ Finset.range V_s,
              ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have htot_diff : ‖((U_s : ℂ) * (V_s : ℂ)) * S₀ -
          ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
            ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b)‖ ≤
        (δ / 4) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) := by
      have hconst : ((U_s : ℂ) * (V_s : ℂ)) * S₀ = ∑ _u ∈ Finset.range U_s, ∑ _v ∈ Finset.range V_s, S₀ := by
        simp; ring
      rw [hconst, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
              ‖S₀ - ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
              rw [← Finset.sum_sub_distrib]; exact norm_sum_le _ _)
        _ ≤ ∑ _u ∈ Finset.range U_s, ∑ _v ∈ Finset.range V_s, ((δ / 4) * (M : ℝ) * (K : ℝ)) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hshift_each u hu v hv
        _ = (δ / 4) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) := by simp; ring
    have htri := norm_sub_norm_le (((U_s : ℂ) * (V_s : ℂ)) * S₀)
      (∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s,
        ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K), g (ℓ + u * a) (m + v * b))
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at htri
    have hS_uv : δ * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) ≤ (U_s : ℝ) * (V_s : ℝ) * ‖S₀‖ := by
      nlinarith [mul_pos hUsR hVsR]
    linarith
  by_contra hno; push Not at hno
  have hMcard : ((Icc M (2 * M)).card : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * M + 1 - M ≤ 2 * M)
  have hKcard : ((Icc K (2 * K)).card : ℝ) ≤ 2 * (K : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K + 1 - K ≤ 2 * K)
  have hlt : ‖∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
        ∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b)‖ <
      (3 * δ / 4) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) := by
    calc _ ≤ ∑ ℓ ∈ Icc M (2 * M), ∑ m ∈ Icc K (2 * K),
            ‖∑ u ∈ Finset.range U_s, ∑ v ∈ Finset.range V_s, g (ℓ + u * a) (m + v * b)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ < ∑ _ℓ ∈ Icc M (2 * M), ∑ _m ∈ Icc K (2 * K), ((δ / 8) * (U_s : ℝ) * (V_s : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨M, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun ℓ hℓ =>
            Finset.sum_lt_sum_of_nonempty ⟨K, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun m hm => hno ℓ hℓ m hm
      _ = ((Icc M (2 * M)).card : ℝ) * ((Icc K (2 * K)).card : ℝ) * ((δ / 8) * (U_s : ℝ) * (V_s : ℝ)) := by
          simp; ring
      _ ≤ (2 * (M : ℝ)) * (2 * (K : ℝ)) * ((δ / 8) * (U_s : ℝ) * (V_s : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hMcard hKcard (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (δ / 2) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) := by ring
      _ ≤ (3 * δ / 4) * (M : ℝ) * (K : ℝ) * (U_s : ℝ) * (V_s : ℝ) := by
          nlinarith [mul_pos (mul_pos hMR hKR) (mul_pos hUsR hVsR)]
  linarith

end

end MrtTt2018
