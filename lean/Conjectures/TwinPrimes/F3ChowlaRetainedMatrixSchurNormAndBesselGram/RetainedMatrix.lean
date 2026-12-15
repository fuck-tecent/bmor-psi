import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.LinearAlgebra
import Conjectures.TwinPrimes.F3ChowlaRetainedMatrixSchurNormAndBesselGram.PolyLiouville

namespace F3ChowlaRetainedMatrix

open Polynomial Finset BigOperators
open scoped Classical

noncomputable section

/-- Conjunct 3: Retained-matrix support vanishing, pointwise cell saving, and
2→2 operator norm saving, deduced from small-slope Liouville cancellation. -/
theorem retained_matrix_from_liouville
    (ε₁ δ₁ C₁ : ℝ) (hε₁ : 0 < ε₁) (hδ₁ : 0 < δ₁) (hδ₁_lt1 : δ₁ < 1) (hC₁ : 0 < C₁)
    (hLam :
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
            C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :
    ∃ (η₀ δ' δ'' C₂ : ℝ), 0 < η₀ ∧ 0 < δ' ∧ 0 < δ'' ∧ 0 < C₂ ∧
      ∀ (n k : ℕ), k < n →
        let l : ℕ := n - k
        ∀ (Mn Mk : Finset (Polynomial (ZMod 3))),
          (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
          (∀ r : Polynomial (ZMod 3), r ∈ Mk ↔ Polynomial.Monic r ∧ r.natDegree = k) →
        ∀ (lam : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → lam f = 0) ∧
            (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
        ∀ (gcdDeg : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℕ),
          (∀ r ∈ Mk, ∀ s ∈ Mk,
            ∃ g : Polynomial (ZMod 3), Polynomial.Monic g ∧ g ∣ r ∧ g ∣ s ∧
              (∀ d : Polynomial (ZMod 3), d ∣ r → d ∣ s → d ∣ g) ∧
              gcdDeg r s = g.natDegree) →
        ∀ (σ : ZMod 3) (h : Polynomial (ZMod 3)),
          (σ = 1 ∨ σ = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C σ * f + h ∈ Mn) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          let cell : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ :=
            fun r s =>
              (Mn.filter (fun f =>
                Polynomial.modByMonic f r = 0 ∧
                Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0)).sum
                (fun f =>
                  ψ (f - Polynomial.X ^ n) *
                    (lam (Polynomial.divByMonic f r) : ℂ) *
                    (lam (Polynomial.divByMonic (Polynomial.C σ * f + h) s) : ℂ))
          ∀ (A_ret : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ),
            (∀ r ∈ Mk, ∀ s ∈ Mk,
              (((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = cell r s) ∧
              (¬ ((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = 0)) →
            (∀ r ∈ Mk, ∀ s ∈ Mk,
              let i_deg : ℝ := (k : ℝ) - (gcdDeg r s : ℝ)
              i_deg ≤ η₀ * (l : ℝ) →
              ((∃ g : Polynomial (ZMod 3), g ∣ r ∧ g ∣ s ∧ ¬ (g ∣ h)) → cell r s = 0) ∧
              ‖cell r s‖ ≤ C₂ * (3 : ℝ) ^ (((l : ℝ) - i_deg) * (1 - δ'))) ∧
            (∀ v : Polynomial (ZMod 3) → ℂ,
              Mk.sum (fun r => ‖Mk.sum (fun s => A_ret r s * v s)‖ ^ 2) ≤
                (C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ))) ^ 2 *
                  Mk.sum (fun s => ‖v s‖ ^ 2)) := by
  set δ' : ℝ := δ₁
  set δ'' : ℝ := δ' / 4
  set η₀ : ℝ := min (ε₁ / (1 + ε₁)) (δ' / (2 * (1 + δ')))
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C₂ : ℝ := max C₁ (2 * C₁ * (4 / (δ' * Real.log 3)))
  have hη₀_pos : 0 < η₀ := lt_min (div_pos hε₁ (by linarith)) (div_pos hδ₁ (by linarith))
  have hη₀_le_ε : η₀ ≤ ε₁ / (1 + ε₁) := min_le_left _ _
  have hη₀_le_δ : η₀ ≤ δ' / (2 * (1 + δ')) := min_le_right _ _
  have hη₀_lt1 : η₀ < 1 := by
    refine lt_of_le_of_lt hη₀_le_ε ?_
    rw [div_lt_one (by linarith)]
    linarith
  have hη₀_budget : (1 + δ') * η₀ ≤ δ' / 2 := by
    have hpos : 0 < 2 * (1 + δ') := by linarith
    have hmul := mul_le_mul_of_nonneg_left hη₀_le_δ hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    linarith
  have hC₁_le_C₂ : C₁ ≤ C₂ := le_max_left _ _
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hC₁ hC₁_le_C₂
  refine ⟨η₀, δ', δ'', C₂, hη₀_pos, hδ₁, by dsimp only [δ'']; linarith, hC₂_pos, ?_⟩
  intro n k hk l Mn Mk hMn hMk lam hlam gcdDeg hgcdDeg σ h hσ hh_ne hshift ψ hψ0 hψadd hψnorm cell A_ret hA_ret
  have hl_ge1 : 1 ≤ l := by dsimp only [l]; omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hl_ge1)
  have hMn_eq : Mn = monicFinset n := eq_monicFinset hMn
  have hMk_eq : Mk = monicFinset k := eq_monicFinset hMk
  -- Link gcdDeg with monicGcd
  have hgcdDeg_eq : ∀ r ∈ Mk, ∀ s ∈ Mk, gcdDeg r s = (monicGcd r s).natDegree := by
    intro r hr s hs
    rcases hgcdDeg r hr s hs with ⟨g, hg_mon, hgr, hgs, hgmax, hdeg⟩
    have hr_mon : r.Monic := (hMk r).mp hr |>.1
    have hgeq : g = monicGcd r s := eq_monicGcd_of_spec (Or.inl hr_mon.ne_zero) hg_mon hgr hgs hgmax
    rw [hdeg, hgeq]
  have hgcdDeg_le : ∀ r ∈ Mk, ∀ s ∈ Mk, gcdDeg r s ≤ k := by
    intro r hr s hs
    rw [hgcdDeg_eq r hr s hs]
    have hr_spec := (hMk r).mp hr
    rw [← hr_spec.2]
    exact natDegree_le_of_dvd_ne_zero (monicGcd_dvd_left r s) hr_spec.1.ne_zero
  have hgcdDeg_comm : ∀ r ∈ Mk, ∀ s ∈ Mk, gcdDeg r s = gcdDeg s r := by
    intro r hr s hs
    rw [hgcdDeg_eq r hr s hs, hgcdDeg_eq s hs r hr]
    have hr_mon : r.Monic := (hMk r).mp hr |>.1
    rw [monicGcd_comm r s (Or.inl hr_mon.ne_zero)]
  -- Basic facts about σ ∈ {1, -1} in ZMod 3
  have hσ_ne : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> decide
  have hσ_sq : σ * σ = 1 := by
    rcases hσ with rfl | rfl <;> decide
  -- Support vanishing lemma
  have hvanish : ∀ r ∈ Mk, ∀ s ∈ Mk,
      (∃ g : Polynomial (ZMod 3), g ∣ r ∧ g ∣ s ∧ ¬ (g ∣ h)) → cell r s = 0 := by
    intro r hr s hs ⟨g', hg'r, hg's, hg'nh⟩
    have hr_mon : r.Monic := (hMk r).mp hr |>.1
    have hs_mon : s.Monic := (hMk s).mp hs |>.1
    have hempty : Mn.filter (fun f =>
        Polynomial.modByMonic f r = 0 ∧
        Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hmodr, hmods⟩
      have hrf : r ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hr_mon).mp hmodr
      have hsf : s ∣ C σ * f + h := (Polynomial.modByMonic_eq_zero_iff_dvd hs_mon).mp hmods
      have hg'f : g' ∣ f := dvd_trans hg'r hrf
      have hg'sf : g' ∣ C σ * f + h := dvd_trans hg's hsf
      have hg'h : g' ∣ h := by
        have hsub := dvd_sub hg'sf (dvd_mul_of_dvd_right hg'f (C σ))
        have heq : C σ * f + h - C σ * f = h := by ring
        rwa [heq] at hsub
      exact hg'nh hg'h
    simp only [cell, hempty, Finset.sum_empty]
  -- Pointwise cell saving bound with constant C₁
  have hcell_bound : ∀ r ∈ Mk, ∀ s ∈ Mk,
      let i_deg : ℝ := (k : ℝ) - (gcdDeg r s : ℝ)
      i_deg ≤ η₀ * (l : ℝ) →
      ‖cell r s‖ ≤ C₁ * (3 : ℝ) ^ (((l : ℝ) - i_deg) * (1 - δ')) := by
    intro r hr s hs i_deg hi_le
    have hr_spec := (hMk r).mp hr
    have hs_spec := (hMk s).mp hs
    set g := monicGcd r s
    have hg_mon : g.Monic := monicGcd_monic (Or.inl hr_spec.1.ne_zero)
    by_cases hgh : g ∣ h
    · have hg_deg_le : g.natDegree ≤ k := by
        rw [← hgcdDeg_eq r hr s hs]
        exact hgcdDeg_le r hr s hs
      set i : ℕ := k - g.natDegree
      have hi_real : (i : ℝ) = i_deg := by
        dsimp only [i_deg]
        rw [hgcdDeg_eq r hr s hs, Nat.cast_sub hg_deg_le]
      have hi_lt_l : i < l := by
        have hi_ltR : (i : ℝ) < (l : ℝ) := by nlinarith
        exact_mod_cast hi_ltR
      set N : ℕ := l - i
      have hN_ge1 : 1 ≤ N := by omega
      have hN_real : (N : ℝ) = (l : ℝ) - i_deg := by
        rw [← hi_real, Nat.cast_sub (le_of_lt hi_lt_l)]
      -- Strip g from r, s, h
      set r' := r /ₘ g
      set s' := s /ₘ g
      set h' := h /ₘ g
      have hr'_spec := monic_divByMonic_of_dvd hr_spec.1 hg_mon (monicGcd_dvd_left r s)
      have hs'_spec := monic_divByMonic_of_dvd hs_spec.1 hg_mon (monicGcd_dvd_right r s)
      have hr'_eq : g * r' = r := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_left r s)
      have hs'_eq : g * s' = s := mul_divByMonic_eq_of_dvd hg_mon (monicGcd_dvd_right r s)
      have hh'_eq : g * h' = h := mul_divByMonic_eq_of_dvd hg_mon hgh
      have hr'_deg : r'.natDegree = i := by rw [hr'_spec.2, hr_spec.2]
      have hs'_deg : s'.natDegree = i := by rw [hs'_spec.2, hs_spec.2]
      have hh'_ne : h' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hh'_eq
        exact hh_ne hh'_eq.symm
      have hcop_rs : IsCoprime r' s' := isCoprime_div_monicGcd (Or.inl hr_spec.1.ne_zero)
      -- Bezout relation for C σ * r' and s'
      rcases hcop_rs with ⟨u₀, v₀, huv₀⟩
      have hCσ_sq : C σ * C σ = 1 := by rw [← map_mul, hσ_sq, map_one]
      have hcop_σr : IsCoprime (C σ * r') s' := by
        refine ⟨C σ * u₀, v₀, ?_⟩
        calc C σ * u₀ * (C σ * r') + v₀ * s'
            = (C σ * C σ) * (u₀ * r') + v₀ * s' := by ring
          _ = u₀ * r' + v₀ * s' := by rw [hCσ_sq, one_mul]
          _ = 1 := huv₀
      -- Particular solution q₀ mod s'
      set t : Polynomial (ZMod 3) := -(C σ * u₀) * h'
      set q₀ : Polynomial (ZMod 3) := t %ₘ s'
      have hq₀_deg_lt : q₀.degree < s'.degree := Polynomial.degree_modByMonic_lt t hs'_spec.1
      have hq₀_t : s' ∣ (t - q₀) := by
        have h := Polynomial.modByMonic_add_div t s'
        refine ⟨t /ₘ s', ?_⟩
        have heq : t - q₀ = s' * (t /ₘ s') := by
          have : q₀ + s' * (t /ₘ s') = t := h
          exact eq_sub_of_add_eq' this |>.symm
        exact heq
      have hq₀_sol : s' ∣ C σ * r' * q₀ + h' := by
        have ht_sol : s' ∣ C σ * r' * t + h' := by
          refine ⟨v₀ * h', ?_⟩
          have h1 : C σ * u₀ * (C σ * r') = 1 - v₀ * s' := by
            have hbez : C σ * u₀ * (C σ * r') + v₀ * s' = 1 := by
              calc C σ * u₀ * (C σ * r') + v₀ * s'
                  = (C σ * C σ) * (u₀ * r') + v₀ * s' := by ring
                _ = u₀ * r' + v₀ * s' := by rw [hCσ_sq, one_mul]
                _ = 1 := huv₀
            exact eq_sub_of_add_eq hbez
          calc C σ * r' * t + h' = -(C σ * u₀ * (C σ * r')) * h' + h' := by simp only [t]; ring
            _ = -(1 - v₀ * s') * h' + h' := by rw [h1]
            _ = s' * (v₀ * h') := by ring
        have hdiff := dvd_sub ht_sol (dvd_mul_of_dvd_right hq₀_t (C σ * r'))
        have heq : C σ * r' * t + h' - C σ * r' * (t - q₀) = C σ * r' * q₀ + h' := by ring
        rwa [heq] at hdiff
      set d₀ : Polynomial (ZMod 3) := (C σ * r' * q₀ + h') /ₘ s'
      have hd₀_eq : s' * d₀ = C σ * r' * q₀ + h' := mul_divByMonic_eq_of_dvd hs'_spec.1 hq₀_sol
      -- Parametrization of the filtered set by Y ∈ monicFinset N
      let a : Polynomial (ZMod 3) := s'
      let b : Polynomial (ZMod 3) := q₀
      let c : Polynomial (ZMod 3) := C σ * r'
      let d : Polynomial (ZMod 3) := d₀
      have hab_mon : ∀ Y ∈ monicFinset N,
          (a * Y + b).Monic ∧ (a * Y + b).natDegree = N + a.natDegree := by
        intro Y hY
        rw [mem_monicFinset] at hY
        have haY_mon : (a * Y).Monic := hs'_spec.1.mul hY.1
        have haY_deg : (a * Y).natDegree = N + a.natDegree := by
          rw [Polynomial.natDegree_mul hs'_spec.1.ne_zero hY.1.ne_zero, hY.2, add_comm]
        have hb_lt : b.degree < (a * Y).degree := by
          rw [Polynomial.degree_eq_natDegree haY_mon.ne_zero, haY_deg]
          have hs'_deg_eq : s'.degree = (s'.natDegree : WithBot ℕ) :=
            Polynomial.degree_eq_natDegree hs'_spec.1.ne_zero
          refine lt_of_lt_of_le hq₀_deg_lt ?_
          rw [hs'_deg_eq]
          exact_mod_cast Nat.le_add_left s'.natDegree N
        have hsum := monic_add_of_degree_lt haY_mon hb_lt
        exact ⟨hsum.1, hsum.2.trans haY_deg⟩
      have hf_mem : ∀ Y ∈ monicFinset N,
          r * (a * Y + b) ∈ Mn.filter (fun f =>
            Polynomial.modByMonic f r = 0 ∧
            Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0) := by
        intro Y hY
        have hq_spec := hab_mon Y hY
        have hq_deg : (a * Y + b).natDegree = l := by rw [hq_spec.2, hs'_deg]; omega
        have hf_mon : (r * (a * Y + b)).Monic := hr_spec.1.mul hq_spec.1
        have hf_deg : (r * (a * Y + b)).natDegree = n := by
          rw [Polynomial.natDegree_mul hr_spec.1.ne_zero hq_spec.1.ne_zero, hr_spec.2, hq_deg]
          omega
        rw [Finset.mem_filter, hMn]
        refine ⟨⟨hf_mon, hf_deg⟩, ?_, ?_⟩
        · exact (Polynomial.modByMonic_eq_zero_iff_dvd hr_spec.1).mpr ⟨a * Y + b, rfl⟩
        · refine (Polynomial.modByMonic_eq_zero_iff_dvd hs_spec.1).mpr ⟨c * Y + d, ?_⟩
          calc C σ * (r * (a * Y + b)) + h
              = C σ * (g * r' * (s' * Y + q₀)) + g * h' := by rw [hr'_eq, hh'_eq]
            _ = g * (C σ * r' * s' * Y + (C σ * r' * q₀ + h')) := by ring
            _ = g * (C σ * r' * s' * Y + s' * d₀) := by rw [← hd₀_eq]
            _ = (g * s') * (C σ * r' * Y + d₀) := by ring
            _ = s * (c * Y + d) := by rw [hs'_eq]
      have hshift_eq : ∀ Y : Polynomial (ZMod 3),
          C σ * (r * (a * Y + b)) + h = s * (c * Y + d) := by
        intro Y
        calc C σ * (r * (a * Y + b)) + h
            = C σ * (g * r' * (s' * Y + q₀)) + g * h' := by rw [hr'_eq, hh'_eq]
          _ = g * (C σ * r' * s' * Y + (C σ * r' * q₀ + h')) := by ring
          _ = g * (C σ * r' * s' * Y + s' * d₀) := by rw [← hd₀_eq]
          _ = (g * s') * (C σ * r' * Y + d₀) := by ring
          _ = s * (c * Y + d) := by rw [hs'_eq]
      have hfilter_eq : Mn.filter (fun f =>
            Polynomial.modByMonic f r = 0 ∧
            Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0) =
          (monicFinset N).image (fun Y => r * (a * Y + b)) := by
        ext f
        simp only [Finset.mem_image]
        constructor
        · intro hf
          rw [Finset.mem_filter] at hf
          rcases hf with ⟨hf_Mn, hmodr, hmods⟩
          have hf_spec := (hMn f).mp hf_Mn
          have hrf : r ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hr_spec.1).mp hmodr
          have hsf : s ∣ C σ * f + h := (Polynomial.modByMonic_eq_zero_iff_dvd hs_spec.1).mp hmods
          set q := f /ₘ r
          have hq_eq : r * q = f := mul_divByMonic_eq_of_dvd hr_spec.1 hrf
          have hq_spec := monic_divByMonic_of_dvd hf_spec.1 hr_spec.1 hrf
          have hq_deg : q.natDegree = l := by rw [hq_spec.2, hf_spec.2, hr_spec.2]
          have hs'_dvd_lin : s' ∣ C σ * r' * q + h' := by
            rcases hsf with ⟨w, hw⟩
            refine ⟨w, mul_left_cancel₀ hg_mon.ne_zero ?_⟩
            calc g * (C σ * r' * q + h') = C σ * ((g * r') * q) + g * h' := by ring
              _ = C σ * (r * q) + h := by rw [hr'_eq, hh'_eq]
              _ = C σ * f + h := by rw [hq_eq]
              _ = s * w := hw
              _ = (g * s') * w := by rw [← hs'_eq]
              _ = g * (s' * w) := by ring
          have hs'_dvd_diff : s' ∣ (q - q₀) := by
            have hsub := dvd_sub hs'_dvd_lin hq₀_sol
            have heq : (C σ * r' * q + h') - (C σ * r' * q₀ + h') = C σ * r' * (q - q₀) := by ring
            rw [heq] at hsub
            exact hcop_σr.symm.dvd_of_dvd_mul_left hsub
          have hq₀_lt_q : q₀.degree < q.degree := by
            rw [Polynomial.degree_eq_natDegree hq_spec.1.ne_zero, hq_deg]
            have hs'_deg_eq : s'.degree = (s'.natDegree : WithBot ℕ) :=
              Polynomial.degree_eq_natDegree hs'_spec.1.ne_zero
            refine lt_of_lt_of_le hq₀_deg_lt ?_
            rw [hs'_deg_eq, hs'_deg]
            exact_mod_cast (le_of_lt hi_lt_l)
          have hsub_spec := monic_sub_of_degree_lt hq_spec.1 hq₀_lt_q
          have hY_spec := monic_divByMonic_of_dvd hsub_spec.1 hs'_spec.1 hs'_dvd_diff
          refine ⟨(q - q₀) /ₘ s', ?_, ?_⟩
          · rw [mem_monicFinset]
            exact ⟨hY_spec.1, by rw [hY_spec.2, hsub_spec.2, hq_deg, hs'_deg]⟩
          · have h1 : s' * ((q - q₀) /ₘ s') = q - q₀ :=
              mul_divByMonic_eq_of_dvd hs'_spec.1 hs'_dvd_diff
            have h2 : a * ((q - q₀) /ₘ s') + b = q := by
              change s' * ((q - q₀) /ₘ s') + q₀ = q
              rw [h1]; ring
            rw [h2, hq_eq]
        · rintro ⟨Y, hY, rfl⟩
          exact hf_mem Y hY
      have hinj : Set.InjOn (fun Y => r * (a * Y + b)) (monicFinset N) := by
        intro Y₁ _ Y₂ _ h
        have h1 := mul_left_cancel₀ hr_spec.1.ne_zero h
        exact mul_left_cancel₀ hs'_spec.1.ne_zero (add_right_cancel h1)
      -- Verify remaining hypotheses of hLam
      have ha_ne : a ≠ 0 := hs'_spec.1.ne_zero
      have hCσ_ne : C σ ≠ 0 := by simp [hσ_ne]
      have hc_ne : c ≠ 0 := mul_ne_zero hCσ_ne hr'_spec.1.ne_zero
      have hc_deg : c.natDegree = i := by
        dsimp only [c]
        rw [Polynomial.natDegree_C_mul hσ_ne, hr'_deg]
      have hdet : a * d - c * b ≠ 0 := by
        have heq : a * d - c * b = h' := by
          dsimp only [a, b, c, d]
          rw [hd₀_eq]
          ring
        rw [heq]
        exact hh'_ne
      have hi_le_εN : (i : ℝ) ≤ ε₁ * (N : ℝ) := by
        have hpos : (0 : ℝ) < 1 + ε₁ := by linarith
        have h1 : (1 + ε₁) * η₀ ≤ ε₁ := by
          have hmul := mul_le_mul_of_nonneg_left hη₀_le_ε hpos.le
          rwa [mul_div_cancel₀ _ hpos.ne'] at hmul
        have h2 : (1 + ε₁) * (i : ℝ) ≤ ε₁ * (l : ℝ) := by
          have h3 : (i : ℝ) ≤ η₀ * (l : ℝ) := by rw [hi_real]; exact hi_le
          nlinarith
        have hN_eq : (N : ℝ) = (l : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi_lt_l)
        rw [hN_eq]
        linarith
      have ha_deg_le : (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) := by
        rw [hs'_deg]; exact hi_le_εN
      have hc_deg_le : (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) := by
        rw [hc_deg]; exact hi_le_εN
      have hcd_mon : ∀ Y ∈ monicFinset N,
          (c * Y + d).Monic ∧ (c * Y + d).natDegree = N + c.natDegree := by
        intro Y hY
        have hf_Mn : r * (a * Y + b) ∈ Mn := (Finset.mem_filter.mp (hf_mem Y hY)).1
        have hsf_Mn : C σ * (r * (a * Y + b)) + h ∈ Mn := hshift _ hf_Mn
        have hsf_spec := (hMn _).mp hsf_Mn
        rw [hshift_eq Y] at hsf_spec
        have hmon : (c * Y + d).Monic := monic_of_mul_monic hs_spec.1 hsf_spec.1
        refine ⟨hmon, ?_⟩
        have hdeg : s.natDegree + (c * Y + d).natDegree = n := by
          rw [← Polynomial.natDegree_mul hs_spec.1.ne_zero hmon.ne_zero, hsf_spec.2]
        rw [hs_spec.2] at hdeg
        rw [hc_deg]
        omega
      -- Shifted additive character ψ_rs(u) = ψ(r * s' * u)
      let ψ_rs : Polynomial (ZMod 3) → ℂ := fun u => ψ (r * s' * u)
      have hψ_rs0 : ψ_rs 0 = 1 := by simp [ψ_rs, hψ0]
      have hψ_rs_add : ∀ u v, ψ_rs (u + v) = ψ_rs u * ψ_rs v := fun u v => by
        simp [ψ_rs, mul_add, hψadd]
      have hψ_rs_norm : ∀ u, ‖ψ_rs u‖ = 1 := fun u => hψnorm _
      have hLam_app := hLam N hN_ge1 lam hlam a b c d ha_ne hc_ne hdet
        ha_deg_le hc_deg_le hab_mon hcd_mon ψ_rs hψ_rs0 hψ_rs_add hψ_rs_norm
      -- Relate cell r s to the hLam sum
      set phase : ℂ := ψ (r * s' * Polynomial.X ^ N + r * q₀ - Polynomial.X ^ n)
      have hcell_eq : cell r s =
          phase * (3 : ℂ) ^ N *
            (((3 : ℂ) ^ N)⁻¹ *
              (monicFinset N).sum (fun Y =>
                ψ_rs (Y - Polynomial.X ^ N) * (lam (a * Y + b) : ℂ) * (lam (c * Y + d) : ℂ))) := by
        simp only [cell]
        rw [hfilter_eq, Finset.sum_image hinj]
        have h3ne : ((3 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
        rw [mul_assoc phase, mul_inv_cancel_left₀ h3ne, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [divByMonic_mul_left_eq hr_spec.1, hshift_eq Y, divByMonic_mul_left_eq hs_spec.1]
        have hpoly : r * (a * Y + b) - Polynomial.X ^ n =
            (r * s' * Polynomial.X ^ N + r * q₀ - Polynomial.X ^ n) +
            r * s' * (Y - Polynomial.X ^ N) := by
          dsimp only [a, b]; ring
        rw [hpoly, hψadd]
        simp only [phase, ψ_rs]
        ring
      rw [hcell_eq, norm_mul, norm_mul, hψnorm, one_mul, norm_pow, Complex.norm_ofNat]
      calc (3 : ℝ) ^ N *
            ‖((3 : ℂ) ^ N)⁻¹ *
              ∑ Y ∈ monicFinset N,
                ψ_rs (Y - Polynomial.X ^ N) * (lam (a * Y + b) : ℂ) * (lam (c * Y + d) : ℂ)‖
          ≤ (3 : ℝ) ^ N * (C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hLam_app (by positivity)
        _ = C₁ * ((3 : ℝ) ^ (N : ℝ) * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))) := by
            rw [Real.rpow_natCast]; ring
        _ = C₁ * (3 : ℝ) ^ (((l : ℝ) - i_deg) * (1 - δ')) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), hN_real]
            congr 2; dsimp only [δ']; ring
    · have hzero : cell r s = 0 :=
        hvanish r hr s hs ⟨g, monicGcd_dvd_left r s, monicGcd_dvd_right r s, hgh⟩
      rw [hzero, norm_zero]
      exact mul_nonneg hC₁.le (Real.rpow_nonneg (by norm_num) _)
  -- Unified row/column L¹ sum bound for any nonneg weight bounded by the retained cell bound
  have hL1_bound : ∀ (w : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℝ),
      (∀ r ∈ Mk, ∀ s ∈ Mk,
        ((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ) →
          w r s ≤ C₁ * (3 : ℝ) ^ (((l : ℝ) - ((k : ℝ) - (gcdDeg r s : ℝ))) * (1 - δ'))) ∧
        (¬ ((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → w r s = 0)) →
      ∀ r ∈ Mk, Mk.sum (fun s => w r s) ≤ C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ)) := by
    intro w hw r hr
    set I_max : ℕ := Nat.floor (η₀ * (l : ℝ))
    have hI_le : (I_max : ℝ) ≤ η₀ * (l : ℝ) := Nat.floor_le (mul_nonneg hη₀_pos.le hl_pos.le)
    -- Filter Mk to retained s
    let S_ret := Mk.filter (fun s => (k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ))
    have hsum_ret : Mk.sum (fun s => w r s) = S_ret.sum (fun s => w r s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs => ?_
      split_ifs with hcond
      · rfl
      · exact (hw r hr s hs).2 hcond
    rw [hsum_ret]
    -- Partition S_ret by i = k - gcdDeg r s ∈ Finset.range (I_max + 1)
    have hmaps : ∀ s ∈ S_ret, k - gcdDeg r s ∈ Finset.range (I_max + 1) := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hle := hgcdDeg_le r hr s hs.1
      have hreal : ((k - gcdDeg r s : ℕ) : ℝ) ≤ η₀ * (l : ℝ) := by
        rw [Nat.cast_sub hle]; exact hs.2
      exact Nat.le_floor hreal
    have hpart : S_ret.sum (fun s => w r s) =
        ∑ i ∈ Finset.range (I_max + 1),
          (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [hpart]
    have hstratum : ∀ i ∈ Finset.range (I_max + 1),
        (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s) ≤
          C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ)) := by
      intro i hi
      have hsub : S_ret.filter (fun s => k - gcdDeg r s = i) ⊆
          (monicFinset k).filter (fun s => k - (monicGcd r s).natDegree = i) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        rw [Finset.mem_filter] at hs
        refine ⟨hMk_eq ▸ hs.1.1, ?_⟩
        rw [← hgcdDeg_eq r hr s hs.1.1]
        exact hs.2
      have hcard_le : ((S_ret.filter (fun s => k - gcdDeg r s = i)).card : ℝ) ≤
          (3 : ℝ) ^ (2 * (i : ℝ)) := by
        have hr' : r ∈ monicFinset k := hMk_eq ▸ hr
        have hnat := le_trans (Finset.card_le_card hsub) (card_gcd_stratum_le (k := k) (i := i) hr')
        have hR : ((S_ret.filter (fun s => k - gcdDeg r s = i)).card : ℝ) ≤
            ((3 ^ (2 * i) : ℕ) : ℝ) := by exact_mod_cast hnat
        refine le_trans hR ?_
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have hterm : ∀ s ∈ S_ret.filter (fun s => k - gcdDeg r s = i),
          w r s ≤ C₁ * (3 : ℝ) ^ (((l : ℝ) - (i : ℝ)) * (1 - δ')) := by
        intro s hs
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_filter] at hs
        have hle := hgcdDeg_le r hr s hs.1.1
        have hi_eq : (k : ℝ) - (gcdDeg r s : ℝ) = (i : ℝ) := by
          rw [← Nat.cast_sub hle, hs.2]
        have hb := (hw r hr s hs.1.1).1 hs.1.2
        rwa [hi_eq] at hb
      have hbudget := exponent_budget l I_max δ' η₀ hδ₁ hδ₁_lt1 hη₀_pos.le hη₀_budget hI_le i hi
      calc (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s)
          ≤ (S_ret.filter (fun s => k - gcdDeg r s = i)).sum
              (fun _ => C₁ * (3 : ℝ) ^ (((l : ℝ) - (i : ℝ)) * (1 - δ'))) :=
            Finset.sum_le_sum hterm
        _ = ((S_ret.filter (fun s => k - gcdDeg r s = i)).card : ℝ) *
              (C₁ * (3 : ℝ) ^ (((l : ℝ) - (i : ℝ)) * (1 - δ'))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 : ℝ) ^ (2 * (i : ℝ)) * (C₁ * (3 : ℝ) ^ (((l : ℝ) - (i : ℝ)) * (1 - δ'))) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hC₁.le (Real.rpow_nonneg (by norm_num) _))
        _ = C₁ * ((3 : ℝ) ^ (2 * (i : ℝ)) * (3 : ℝ) ^ ((1 - δ') * ((l : ℝ) - (i : ℝ)))) := by
            rw [mul_comm ((l : ℝ) - (i : ℝ)) (1 - δ')]; ring
        _ = C₁ * (3 : ℝ) ^ (2 * (i : ℝ) + (1 - δ') * ((l : ℝ) - (i : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        _ ≤ C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget) hC₁.le
    have hsum_I : ∑ i ∈ Finset.range (I_max + 1),
        (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s) ≤
        ((I_max + 1 : ℕ) : ℝ) * (C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ))) := by
      calc ∑ i ∈ Finset.range (I_max + 1),
            (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s)
          ≤ ∑ _i ∈ Finset.range (I_max + 1), C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ)) :=
            Finset.sum_le_sum hstratum
        _ = ((I_max + 1 : ℕ) : ℝ) * (C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Absorb (I_max + 1) ≤ 2 * l into 3^{(δ'/4) * l} via exp(x) ≥ 1 + x
    have hI1_le : ((I_max + 1 : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
      have h1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge1
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith
    have hexp_l : (δ' * Real.log 3 / 4) * (l : ℝ) ≤ (3 : ℝ) ^ ((δ' / 4) * (l : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := Real.add_one_le_exp (Real.log 3 * ((δ' / 4) * (l : ℝ)))
      linarith
    have hcoeff_le : 2 * (l : ℝ) * C₁ ≤ C₂ * (3 : ℝ) ^ ((δ' / 4) * (l : ℝ)) := by
      have hdenom_pos : 0 < δ' * Real.log 3 := mul_pos hδ₁ hlog3_pos
      have hC₂_ge : 2 * C₁ * (4 / (δ' * Real.log 3)) ≤ C₂ := le_max_right _ _
      have h1 : 2 * (l : ℝ) * C₁ =
          (2 * C₁ * (4 / (δ' * Real.log 3))) * ((δ' * Real.log 3 / 4) * (l : ℝ)) := by
        field_simp [hdenom_pos.ne']
      calc 2 * (l : ℝ) * C₁
          = (2 * C₁ * (4 / (δ' * Real.log 3))) * ((δ' * Real.log 3 / 4) * (l : ℝ)) := h1
        _ ≤ (2 * C₁ * (4 / (δ' * Real.log 3))) * (3 : ℝ) ^ ((δ' / 4) * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_l (by positivity)
        _ ≤ C₂ * (3 : ℝ) ^ ((δ' / 4) * (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hC₂_ge (Real.rpow_nonneg (by norm_num) _)
    calc ∑ i ∈ Finset.range (I_max + 1),
          (S_ret.filter (fun s => k - gcdDeg r s = i)).sum (fun s => w r s)
        ≤ ((I_max + 1 : ℕ) : ℝ) * (C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ))) := hsum_I
      _ ≤ (2 * (l : ℝ)) * (C₁ * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ))) :=
          mul_le_mul_of_nonneg_right hI1_le (mul_nonneg hC₁.le (Real.rpow_nonneg (by norm_num) _))
      _ = (2 * (l : ℝ) * C₁) * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ)) := by ring
      _ ≤ (C₂ * (3 : ℝ) ^ ((δ' / 4) * (l : ℝ))) * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (by norm_num) _)
      _ = C₂ * ((3 : ℝ) ^ ((δ' / 4) * (l : ℝ)) * (3 : ℝ) ^ ((1 - δ' / 2) * (l : ℝ))) := by ring
      _ = C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 2; dsimp only [δ'']; ring
  -- Assemble the two conclusions of Conjunct 3
  refine ⟨?_, ?_⟩
  · intro r hr s hs i_deg hi_le
    refine ⟨hvanish r hr s hs, ?_⟩
    exact le_trans (hcell_bound r hr s hs hi_le)
      (mul_le_mul_of_nonneg_right hC₁_le_C₂ (Real.rpow_nonneg (by norm_num) _))
  · intro v
    set R : ℝ := C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ))
    have hR_nonneg : 0 ≤ R := mul_nonneg hC₂_pos.le (Real.rpow_nonneg (by norm_num) _)
    have hrow : ∀ r ∈ Mk, Mk.sum (fun s => ‖A_ret r s‖) ≤ R := by
      refine hL1_bound (fun r s => ‖A_ret r s‖) ?_
      intro r hr s hs
      constructor
      · intro hcond
        rw [(hA_ret r hr s hs).1 hcond]
        exact hcell_bound r hr s hs hcond
      · intro hcond
        rw [(hA_ret r hr s hs).2 hcond, norm_zero]
    have hcol : ∀ s ∈ Mk, Mk.sum (fun r => ‖A_ret r s‖) ≤ R := by
      refine hL1_bound (fun s r => ‖A_ret r s‖) ?_
      intro s hs r hr
      rw [hgcdDeg_comm s hs r hr]
      constructor
      · intro hcond
        rw [(hA_ret r hr s hs).1 hcond]
        exact hcell_bound r hr s hs hcond
      · intro hcond
        rw [(hA_ret r hr s hs).2 hcond, norm_zero]
    have hschur := schur_test_finset Mk A_ret R R hR_nonneg hR_nonneg hrow hcol v
    simpa only [sq] using hschur

end

end F3ChowlaRetainedMatrix
