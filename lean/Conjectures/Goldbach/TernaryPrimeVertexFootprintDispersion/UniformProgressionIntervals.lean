import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceShiftedMoment
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceGrid

/- Source-local finite-grid transport adapted from KcDeviationFirstPrimePlaceV2,
source SHA256 recorded in A-port/manifest.json. The fixed-box estimate below
uses the original prime-weight moment theorem, including its prime-power correction. -/

namespace TernaryFootprintUniform

open Real Finset Filter KcDeviation KcFirstPrimePlace
open scoped BigOperators Classical

noncomputable section

/-- All sharp interval boxes outside one explicit finite union of smooth-box bad sets. -/
theorem uniform_progression_intervals :
    ∃ N0 C : ℝ, 3000 ≤ N0 ∧ 0 < C ∧
      ∀ (N ϑ : ℝ) (a d : ℤ) (m : ℕ), N0 ≤ N →
        N ^ (-(1 : ℝ) / 10) ≤ ϑ → ϑ ≤ 1 → d ≠ 0 → 2 ≤ m →
        (∀ k ∈ Finset.range m,
          N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧
          ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
        ∃ bad : Finset ℕ,
          (bad.card : ℝ) ≤ C * Real.sqrt (m : ℝ) * (1 / ϑ) ^ 8 *
            (Real.log (2 / ϑ)) ^ 6 * (Real.log (3 * N)) ^ 3 ∧
          ∀ k ∈ Finset.range m, k ∉ bad →
            let n := a + d * (k : ℤ)
            Even n → ∀ (lo hi : ℝ) (lc rc : Bool),
              0 ≤ lo → lo ≤ hi → hi ≤ (n : ℝ) →
              |(∑ t ∈ Finset.range (n.toNat + 1),
                if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
                then primeWeight t * primeWeight (n.toNat - t) else 0) -
                  (hi - lo) * singularSeriesS n.toNat| ≤
                    24 * (n : ℝ) * singularSeriesS n.toNat * ϑ := by
  classical
  obtain ⟨N0, C_mom, hN0, hCmom, hmom⟩ := shifted_box_moment_bound
  let Cstar : ℝ := max (10 ^ 8 : ℝ) C_mom
  have hCstar : 0 < Cstar := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨N0, 4224 * Cstar, hN0, by positivity, ?_⟩
  intro N ϑ a d m hNge hϑlower hϑ1 hd hm2 hwin
  have hN3 : 3 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hϑ0 : 0 < ϑ := (Real.rpow_pos_of_pos hNpos _).trans_le hϑlower
  let R : ℝ := Real.sqrt (2 * Real.log (64 / ϑ))
  let σ : ℝ := ϑ * N / (64 * R)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    have : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
    linarith [Real.log_pos (by linarith : (1 : ℝ) < 64 / ϑ)])
  have hRσ_eq : R * σ = ϑ * N / 64 := by dsimp only [σ]; field_simp [hR_pos.ne']
  let M : ℕ := Nat.ceil (2 / ϑ)
  let Δ : ℝ := 2 * N / (M : ℝ)
  have hM_ge : 2 / ϑ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hM_le : (M : ℝ) ≤ 3 / ϑ := by
    dsimp only [M]
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 / ϑ)
    have h1 : (1 : ℝ) ≤ 1 / ϑ := by rw [one_le_div hϑ0]; exact hϑ1
    have hadd : 2 / ϑ + 1 / ϑ = 3 / ϑ := by ring
    linarith only [hlt, h1, hadd]
  have hMΔ : (M : ℝ) * Δ = 2 * N := by dsimp only [Δ]; field_simp [hM_pos.ne']
  let Bad : ℝ → ℝ → Finset ℕ := fun a₀ b₀ =>
    (Finset.range m).filter (fun k : ℕ =>
      let n := a + d * (k : ℤ)
      Even n ∧
      |(∑ t ∈ Finset.range (n.toNat + 1), smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n.toNat - t))) -
        (∫ v in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n.toNat| >
        (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat)

  let Base : ℝ := Cstar * Real.sqrt (m : ℝ) *
    (Real.log (3 * N) * (4 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2)) ^ 3
  have hBase : 0 ≤ Base := by
    have hlog : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
    dsimp [Base]
    positivity
  have hSigned (a₀ b₀ sgn : ℝ) (hab : a₀ ≤ b₀) (hba : b₀ - a₀ ≤ 3 * N)
      (hsgn : |sgn| = 1) :
      (((Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ)
        Even n ∧ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
          sgn * ((∑ t ∈ Finset.range (n.toNat + 1),
            smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n.toNat - t))) -
              (∫ v in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v) *
                singularSeriesS n.toNat))).card : ℝ) ≤ Base := by
    let BI := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ)
      Even n ∧ (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
        sgn * ((∑ t ∈ Finset.range (n.toNat + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n.toNat - t))) -
            (∫ v in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v) *
              singularSeriesS n.toNat))
    let BZ : Finset ℤ := BI.image (fun k : ℕ => a + d * (k : ℤ))
    have hBZ : ∀ n ∈ BZ, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
        (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
          sgn * ((∑ t ∈ Finset.range (n.toNat + 1),
            smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ (t : ℝ) *
              (primeWeight t * primeWeight (n.toNat - t))) -
                (∫ v in (0 : ℝ)..(n.toNat : ℝ),
                  smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
                    singularSeriesS n.toNat) := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hkr, hev, hgt⟩ := Finset.mem_filter.mp hk
      exact ⟨(hwin k hkr).1, (hwin k hkr).2, hev, hgt⟩
    have hline := shifted_box_line_bound (B := BZ) hN0 hCmom hNge
      hϑlower hϑ1 hsgn hab hba hBZ
      (by
        intro x h t B₁ hh ht hcard hprop
        exact hmom N ϑ sgn a₀ b₀ x h t B₁ hNge hϑlower hϑ1 hsgn hab hba
          hh ht hcard hprop 1 (by omega)) a d m hd hm2
    have hsub : BZ ⊆ (Finset.range m).image (fun k : ℕ => a + (k : ℤ) * d) := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, by ring⟩
    rw [Finset.inter_eq_left.mpr hsub] at hline
    have hcard : BZ.card = BI.card := by
      apply Finset.card_image_of_injOn
      intro k hk l hl heq
      have hkl : (k : ℤ) = (l : ℤ) := mul_left_cancel₀ hd (add_left_cancel heq)
      exact_mod_cast hkl
    rw [hcard] at hline
    exact hline
  have hBad_card : ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ → b₀ - a₀ ≤ 3 * N →
      ((Bad a₀ b₀).card : ℝ) ≤ 2 * Base := by
    intro a₀ b₀ hab hba
    let Bp := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); Even n ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
        (1 : ℝ) * ((∑ t ∈ Finset.range (n.toNat + 1), smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n.toNat - t))) -
          (∫ v in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n.toNat))
    let Bn := (Finset.range m).filter (fun k : ℕ => let n := a + d * (k : ℤ); Even n ∧
      (1 / 8 : ℝ) * ϑ * (n : ℝ) * singularSeriesS n.toNat <
        (-1 : ℝ) * ((∑ t ∈ Finset.range (n.toNat + 1), smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight (n.toNat - t))) -
          (∫ v in (0 : ℝ)..(n.toNat : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS n.toNat))
    have hsub : Bad a₀ b₀ ⊆ Bp ∪ Bn := fun k hk => by
      obtain ⟨hkr, hev, hgt⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_union]
      rcases lt_or_ge ((∑ t ∈ Finset.range ((a + d * (k : ℤ)).toNat + 1),
          smoothBox σ a₀ b₀ (t : ℝ) * (primeWeight t * primeWeight ((a + d * (k : ℤ)).toNat - t))) -
          (∫ v in (0 : ℝ)..((a + d * (k : ℤ)).toNat : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS (a + d * (k : ℤ)).toNat) 0 with hlt | hge
      · right; refine Finset.mem_filter.mpr ⟨hkr, hev, ?_⟩; rw [abs_of_neg hlt] at hgt; linarith
      · left; refine Finset.mem_filter.mpr ⟨hkr, hev, ?_⟩; rw [abs_of_nonneg hge] at hgt; linarith
    have hle : ((Bad a₀ b₀).card : ℝ) ≤ (Bp.card : ℝ) + (Bn.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hp := hSigned a₀ b₀ 1 hab hba (by norm_num)
    have hn := hSigned a₀ b₀ (-1) hab hba (by norm_num)
    linarith

  let Pairs := ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter (fun p => p.1 ≤ p.2)
  let BadAll := Bad (-(R * σ)) (2 * N + R * σ) ∪
    (Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)) ∪
     Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)))
  let Target := (Finset.range m).filter (fun k : ℕ =>
    let n := a + d * (k : ℤ)
    Even n ∧ ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (n : ℝ) ∧
      |(∑ t ∈ Finset.range (n.toNat + 1),
          if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
              (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
          then primeWeight t * primeWeight (n.toNat - t) else 0) -
        (hi - lo) * singularSeriesS n.toNat| >
        24 * (n : ℝ) * singularSeriesS n.toNat * ϑ)
  have hTarget_sub : Target ⊆ BadAll := by
    intro k hk
    by_contra hnot
    obtain ⟨hkr, hev, lo, hi, lc, rc, hlo, hlohi, hhi, hgt⟩ := Finset.mem_filter.mp hk
    have hnn : 0 ≤ a + d * (k : ℤ) := by
      exact_mod_cast (show (0 : ℝ) ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) by linarith [(hwin k hkr).1])
    have hcast : ((a + d * (k : ℤ)).toNat : ℝ) = ((a + d * (k : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hnot0 : k ∉ Bad (-(R * σ)) (2 * N + R * σ) := fun h => hnot (Finset.mem_union_left _ h)
    have hrhs_eq : (1 / 8 : ℝ) * ϑ * ((a + d * (k : ℤ)).toNat : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat =
        (1 / 8 : ℝ) * ϑ * ((a + d * (k : ℤ) : ℤ) : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by rw [hcast]
    have hR0 : |(∑ t ∈ Finset.range ((a + d * (k : ℤ)).toNat + 1),
          smoothBox σ (-(R * σ)) (2 * N + R * σ) (t : ℝ) *
            (primeWeight t * primeWeight ((a + d * (k : ℤ)).toNat - t))) -
        (∫ v in (0 : ℝ)..((a + d * (k : ℤ)).toNat : ℝ), smoothBox σ (-(R * σ)) (2 * N + R * σ) v) *
          singularSeriesS (a + d * (k : ℤ)).toNat| ≤
        (1 / 8 : ℝ) * ϑ * ((a + d * (k : ℤ)).toNat : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by
      rw [hrhs_eq]; by_contra hbad; push Not at hbad
      exact hnot0 (Finset.mem_filter.mpr ⟨hkr, hev, hbad⟩)
    have hUp : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
        |(∑ t ∈ Finset.range ((a + d * (k : ℤ)).toNat + 1),
            smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) (t : ℝ) *
              (primeWeight t * primeWeight ((a + d * (k : ℤ)).toNat - t))) -
          (∫ v in (0 : ℝ)..((a + d * (k : ℤ)).toNat : ℝ), smoothBox σ ((k₁ : ℝ) * Δ - R * σ) ((k₂ : ℝ) * Δ + R * σ) v) *
            singularSeriesS (a + d * (k : ℤ)).toNat| ≤
          (1 / 8 : ℝ) * ϑ * ((a + d * (k : ℤ)).toNat : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by
      intro k₁ k₂ h12 h2M
      rw [hrhs_eq]; by_contra hbad; push Not at hbad
      have hp : (k₁, k₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h12⟩
      exact hnot (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨(k₁, k₂), hp, Finset.mem_filter.mpr ⟨hkr, hev, hbad⟩⟩)))
    have hLo : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ M →
        |(∑ t ∈ Finset.range ((a + d * (k : ℤ)).toNat + 1),
            smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) (t : ℝ) *
              (primeWeight t * primeWeight ((a + d * (k : ℤ)).toNat - t))) -
          (∫ v in (0 : ℝ)..((a + d * (k : ℤ)).toNat : ℝ), smoothBox σ ((k₁ : ℝ) * Δ) ((k₂ : ℝ) * Δ) v) *
            singularSeriesS (a + d * (k : ℤ)).toNat| ≤
          (1 / 8 : ℝ) * ϑ * ((a + d * (k : ℤ)).toNat : ℝ) * singularSeriesS (a + d * (k : ℤ)).toNat := by
      intro k₁ k₂ h12 h2M
      rw [hrhs_eq]; by_contra hbad; push Not at hbad
      have hp : (k₁, k₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h12⟩
      exact hnot (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(k₁, k₂), hp, Finset.mem_filter.mpr ⟨hkr, hev, hbad⟩⟩)))
    have hgood := TernaryFootprintGrid.footprint_grid_controls_all_intervals (lc := lc) (rc := rc) hN3 hϑ0 hϑ1
      (by rw [hcast]; exact (hwin k hkr).1) (by rw [hcast]; exact (hwin k hkr).2)
      M rfl hR0 hUp hLo hlo hlohi (by rw [hcast]; exact hhi)
    rw [hcast] at hgood
    linarith
  have hPairs_card : (Pairs.card : ℝ) ≤ (M + 1 : ℝ) ^ 2 := by
    have h1 : Pairs.card ≤ ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).card := Finset.card_filter_le _ _
    rw [Finset.card_product, Finset.card_range] at h1
    exact_mod_cast (by simpa [sq] using h1 : Pairs.card ≤ (M + 1) ^ 2)
  have hM1_le : (M : ℝ) + 1 ≤ 4 / ϑ := by
    have h1 : (1 : ℝ) ≤ 1 / ϑ := by rw [one_le_div hϑ0]; exact hϑ1
    have hadd : 3 / ϑ + 1 / ϑ = 4 / ϑ := by ring
    linarith only [hM_le, h1, hadd]

  have hBadAll_le : (BadAll.card : ℝ) ≤ (1 + 2 * (Pairs.card : ℝ)) * (2 * Base) := by
    have hcard_u : (BadAll.card : ℝ) ≤
        ((Bad (-(R * σ)) (2 * N + R * σ)).card : ℝ) +
        (∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)).card : ℝ)) +
        (∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)).card : ℝ)) := by
      have h1 := Finset.card_union_le (Bad (-(R * σ)) (2 * N + R * σ))
        (Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)) ∪
         Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)))
      have h2 := Finset.card_union_le
        (Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)))
        (Pairs.biUnion (fun p => Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)))
      have h3 := Finset.card_biUnion_le (s := Pairs) (t := fun p => Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ))
      have h4 := Finset.card_biUnion_le (s := Pairs) (t := fun p => Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ))
      have htot : BadAll.card ≤ (Bad (-(R * σ)) (2 * N + R * σ)).card +
          (∑ p ∈ Pairs, (Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)).card) +
          (∑ p ∈ Pairs, (Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)).card) := by
        dsimp only [BadAll]; omega
      exact_mod_cast htot
    set U := 2 * Base
    have hb0 : ((Bad (-(R * σ)) (2 * N + R * σ)).card : ℝ) ≤ U :=
      hBad_card (-(R * σ)) (2 * N + R * σ) (by rw [hRσ_eq]; linarith [show 0 ≤ ϑ * N by positivity])
        (by rw [hRσ_eq]; nlinarith [hϑ1, show (0 : ℝ) < N by linarith])
    have hb1 : ∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)).card : ℝ) ≤ (Pairs.card : ℝ) * U := by
      calc ∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ - R * σ) ((p.2 : ℝ) * Δ + R * σ)).card : ℝ)
          ≤ ∑ _p ∈ Pairs, U := Finset.sum_le_sum fun p hp => by
            obtain ⟨hpr, h12⟩ := Finset.mem_filter.mp hp
            have h2M : p.2 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).2)
            have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
            have hab : (p.1 : ℝ) * Δ - R * σ ≤ (p.2 : ℝ) * Δ + R * σ := by
              have : (p.1 : ℝ) * Δ ≤ (p.2 : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast h12) hΔ_nn
              linarith [show 0 ≤ R * σ by rw [hRσ_eq]; positivity]
            have hba : ((p.2 : ℝ) * Δ + R * σ) - ((p.1 : ℝ) * Δ - R * σ) ≤ 3 * N := by
              have h1 : (p.2 : ℝ) * Δ ≤ 2 * N := by
                calc (p.2 : ℝ) * Δ ≤ (M : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast h2M) hΔ_nn
                  _ = 2 * N := hMΔ
              have h2 : 0 ≤ (p.1 : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ_nn
              rw [hRσ_eq]; nlinarith [hϑ1, show (0 : ℝ) < N by linarith]
            exact (hBad_card _ _ hab hba)
        _ = (Pairs.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
    have hb2 : ∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)).card : ℝ) ≤ (Pairs.card : ℝ) * U := by
      calc ∑ p ∈ Pairs, ((Bad ((p.1 : ℝ) * Δ) ((p.2 : ℝ) * Δ)).card : ℝ)
          ≤ ∑ _p ∈ Pairs, U := Finset.sum_le_sum fun p hp => by
            obtain ⟨hpr, h12⟩ := Finset.mem_filter.mp hp
            have h2M : p.2 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hpr).2)
            have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
            have hab : (p.1 : ℝ) * Δ ≤ (p.2 : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast h12) hΔ_nn
            have hba : (p.2 : ℝ) * Δ - (p.1 : ℝ) * Δ ≤ 3 * N := by
              have h1 : (p.2 : ℝ) * Δ ≤ 2 * N := by
                calc (p.2 : ℝ) * Δ ≤ (M : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast h2M) hΔ_nn
                  _ = 2 * N := hMΔ
              have h2 : 0 ≤ (p.1 : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ_nn
              linarith
            exact (hBad_card _ _ hab hba)
        _ = (Pairs.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hPairSimple : (Pairs.card : ℝ) ≤ 16 / ϑ ^ 2 := by
    calc (Pairs.card : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := hPairs_card
      _ ≤ (4 / ϑ) ^ 2 := pow_le_pow_left₀ (by positivity) hM1_le 2
      _ = 16 / ϑ ^ 2 := by ring
  have htheta2 : ϑ ^ 2 ≤ 1 := by nlinarith
  have hcount : (1 + 2 * (Pairs.card : ℝ)) * 2 ≤ 66 / ϑ ^ 2 := by
    have h1 : 1 ≤ 1 / ϑ ^ 2 := (one_le_div (by positivity)).mpr htheta2
    calc (1 + 2 * (Pairs.card : ℝ)) * 2
        = 2 + 4 * (Pairs.card : ℝ) := by ring
      _ ≤ 2 * (1 / ϑ ^ 2) + 4 * (16 / ϑ ^ 2) := by
        exact add_le_add (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hPairSimple (by norm_num : (0 : ℝ) ≤ 4))
      _ = 66 / ϑ ^ 2 := by ring
  refine ⟨BadAll, ?_, ?_⟩
  · calc (BadAll.card : ℝ)
        ≤ ((1 + 2 * (Pairs.card : ℝ)) * 2) * Base := by nlinarith [hBadAll_le]
      _ ≤ (66 / ϑ ^ 2) * Base := mul_le_mul_of_nonneg_right hcount hBase
      _ = (4224 * Cstar) * Real.sqrt (m : ℝ) * (1 / ϑ) ^ 8 *
          (Real.log (2 / ϑ)) ^ 6 * (Real.log (3 * N)) ^ 3 := by
        dsimp [Base]
        field_simp
        ring
  · intro k hk hnot n hev lo hi lc rc hlo hlohi hhi
    by_contra hfail
    have hgt : 24 * (((a + d * (k : ℤ)) : ℤ) : ℝ) *
        singularSeriesS (a + d * (k : ℤ)).toNat * ϑ <
          |(∑ t ∈ Finset.range ((a + d * (k : ℤ)).toNat + 1),
            if ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
            then primeWeight t * primeWeight ((a + d * (k : ℤ)).toNat - t) else 0) -
              (hi - lo) * singularSeriesS (a + d * (k : ℤ)).toNat| := lt_of_not_ge hfail
    exact hnot (hTarget_sub (Finset.mem_filter.mpr
      ⟨hk, hev, lo, hi, lc, rc, hlo, hlohi, hhi, hgt⟩))

end
end TernaryFootprintUniform

