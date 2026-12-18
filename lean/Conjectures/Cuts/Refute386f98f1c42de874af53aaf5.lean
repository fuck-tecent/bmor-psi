import Mathlib
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M6PatternBound

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

theorem Conjectures.Cuts.Refute386f98f1c42de874af53aaf5 : ¬ (by
  classical
  exact
    ∀ (K : Type*) [Field K] (G : Type*) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) → ∀ a : MonoidAlgebra K G, IsIdempotentElem a → a = 0 ∨ a = 1) := by
  classical
  let D := M2Design.fanoPG64Design
  let c : ℝ := cStar D / 2
  have hc0 : 0 < c := by
    dsimp only [c]
    linarith [cStar_pos D]
  have hc1 : c < cStar D := by
    dsimp only [c]
    linarith [cStar_pos D]
  obtain ⟨R1, hNonempty⟩ := M5RandGraph.girth_configs_nonempty D c hc0 hc1
  obtain ⟨d0, hd0, R2, hDiam⟩ := M5RandGraph.diameter_wop D c hc0 hc1
  obtain ⟨ε, hε0, hε1, hPatAll⟩ := M6PatternBound.bounded_pattern_wop D c hc0 hc1
  let lam : ℝ := 1 + 2 / (c * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam : 1 ≤ lam := by
    have hpos : 0 < 2 / (c * Real.log 2) := div_pos (by norm_num) (mul_pos hc0 hlog2)
    dsimp only [lam]
    linarith
  let K0 : ℕ := patK0 ε d0 lam
  let C : ℝ := patC ε d0 lam
  let I : ℕ := patI ε d0 lam
  have hK0 : 1 ≤ K0 := one_le_patK0 ε d0 lam
  have hC : 1 ≤ C := one_le_patC ε d0 lam
  obtain ⟨R3, hPat⟩ := hPatAll K0 C I hK0 hC
  let N0 : ℕ := Nat.ceil (Real.exp (3 / c)) + 1
  obtain ⟨R4, hN⟩ := D.hn_tendsto N0
  let r : ℕ := max (max R1 R2) (max R3 R4)
  have hr1 : R1 ≤ r := le_trans (le_max_left R1 R2) (le_max_left _ _)
  have hr2 : R2 ≤ r := le_trans (le_max_right R1 R2) (le_max_left _ _)
  have hr3 : R3 ≤ r := le_trans (le_max_left R3 R4) (le_max_right _ _)
  have hr4 : R4 ≤ r := le_trans (le_max_right R3 R4) (le_max_right _ _)
  let L : ℕ := girthScale D r c
  have hnr_ge : Real.exp (3 / c) ≤ (D.n r : ℝ) := by
    have h1 : N0 ≤ D.n r := hN r hr4
    have h2 : Real.exp (3 / c) ≤ (Nat.ceil (Real.exp (3 / c)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (3 / c)) : ℝ) ≤ (N0 : ℝ) := by
      dsimp only [N0]
      push_cast
      linarith
    have h4 : (N0 : ℝ) ≤ (D.n r : ℝ) := by exact_mod_cast h1
    linarith
  have hnr_pos : 0 < (D.n r : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hnr_ge
  have hlog_ge : 3 / c ≤ Real.log (D.n r : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hnr_ge
    rwa [Real.log_exp] at h
  have hclog_ge3 : (3 : ℝ) ≤ c * Real.log (D.n r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hc0)
    have hmul : c * (3 / c) = 3 := by field_simp
    linarith
  have hL3 : 3 ≤ L := by
    exact Nat.le_floor hclog_ge3
  have hL_half : c * Real.log (D.n r : ℝ) / 2 ≤ (L : ℝ) := by
    have hsub : c * Real.log (D.n r : ℝ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hcard_log : Real.log (Fintype.card (D.VA r ⊕ D.VB r) : ℝ) ≤ lam * (L : ℝ) * Real.log 2 := by
    rw [configGraph_card_V]
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have h1 : Real.log (D.n r : ℝ) ≤ (2 / c) * (L : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_half (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) hc0))
      have heq : (2 / c) * (c * Real.log (D.n r : ℝ) / 2) = Real.log (D.n r : ℝ) := by
        field_simp
      linarith
    have h2 : (2 / c) * (L : ℝ) = (2 / (c * Real.log 2)) * (L : ℝ) * Real.log 2 := by
      field_simp [ne_of_gt hlog2]
    have h3 : (2 / (c * Real.log 2)) * (L : ℝ) * Real.log 2 ≤ lam * (L : ℝ) * Real.log 2 := by
      dsimp only [lam]
      nlinarith [mul_nonneg hL_nonneg (le_of_lt hlog2)]
    linarith
  have hΩne : (GirthConfigs D r L).Nonempty := hNonempty r hr1
  have hΩpos : (0 : ℝ) < ((GirthConfigs D r L).card : ℝ) := by
    exact_mod_cast hΩne.card_pos
  have hB1 :
      (((GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card : ℝ) <
        (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) := by
    convert hDiam r hr2 using 2
    congr 1
    ext Φ
    simp only [Finset.mem_filter]
    rfl
  have hB2 :
      (((GirthConfigs D r L).filter (fun Φ =>
        Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L))).card : ℝ) <
        (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) := by
    convert hPat r hr3 using 2
  let B1 := (GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))
  let B2 := (GirthConfigs D r L).filter (fun Φ =>
    Nonempty (PairedPathSystem (configGraph D r Φ) (Sum.inr (D.xB r)) K0 C I ε L))
  have hUnionLt : ((B1 ∪ B2).card : ℝ) < ((GirthConfigs D r L).card : ℝ) := by
    have hle : ((B1 ∪ B2).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le B1 B2
    linarith
  have hSdiffNe : ((GirthConfigs D r L) \ (B1 ∪ B2)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : GirthConfigs D r L ⊆ B1 ∪ B2 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : ((GirthConfigs D r L).card : ℝ) ≤ ((B1 ∪ B2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  obtain ⟨Φ, hΦmem⟩ := hSdiffNe
  rw [Finset.mem_sdiff, Finset.mem_union] at hΦmem
  have hΦΩ : Φ ∈ GirthConfigs D r L := hΦmem.1
  have hΦnotB1 : Φ ∉ B1 := fun h => hΦmem.2 (Or.inl h)
  have hΦnotB2 : Φ ∉ B2 := fun h => hΦmem.2 (Or.inr h)
  let Γ := configGraph D r Φ
  have hGirthL : GirthGe Γ L := by
    dsimp only [GirthConfigs] at hΦΩ
    rw [Finset.mem_filter] at hΦΩ
    exact hΦΩ.2
  have hDiamΦ : DiameterLe Γ (d0 * L) := by
    by_contra hnd
    exact hΦnotB1 (Finset.mem_filter.mpr ⟨hΦΩ, hnd⟩)
  have hNoPatΦ : ¬ Nonempty (PairedPathSystem Γ (Sum.inr (D.xB r)) K0 C I ε L) := by
    intro hne
    exact hΦnotB2 (Finset.mem_filter.mpr ⟨hΦΩ, hne⟩)
  have hMinDeg : ∀ v : D.VA r ⊕ D.VB r, 5 ≤ (Γ.outLabels v).card := by
    intro v
    cases v with
    | inl x =>
      rw [configGraph_outLabels_inl]
      exact le_trans D.hdMin (D.degA r x).1
    | inr y =>
      rw [configGraph_outLabels_inr]
      exact le_trans D.hdMin (D.degB r y).1
  have hPF : PatternFree ε d0 lam L Γ (Sum.inr (D.xB r)) :=
    ⟨hMinDeg, hGirthL, hDiamΦ, hcard_log, hNoPatΦ⟩
  obtain ⟨hNoSph, hNoRoot⟩ :=
    M4KeyEst.no_reduced_pictures_of_patternFree hε0 hε1 hd0 hlam hL3 hPF
  have hGirth3 : GirthGe Γ 3 := girthGe_mono hL3 hGirthL
  have hGirth2 : GirthGe Γ 2 := girthGe_mono (by omega : 2 ≤ 3) hGirth3
  have hKer : ∀ z : Chain2 Γ, d2 Γ z = 0 → z = 0 :=
    M3DartMaps.ker_d2_eq_zero_of_no_reduced_spherical Γ hGirth3 hNoSph
  have hRootB : RootProtected Γ (Sum.inr (D.xB r)) :=
    M3DartMaps.root_protected_of_no_reduced_rooted Γ (Sum.inr (D.xB r)) hGirth3 hNoRoot
  have hTF : ∀ g : ConeGroup Γ, IsOfFinOrder g → g = 1 :=
    M1Algebra.torsion_free_of_ker_d2_eq_zero Γ hKer
  have hNoLoop : ∀ v l, Γ.step v l ≠ some v := girthGe_two_no_loops hGirth2
  have hDiffComp : ¬ SameComponent Γ (Sum.inl (D.xA r)) (Sum.inr (D.xB r)) :=
    configGraph_no_cross_comp D r Φ (D.xA r) (D.xB r)
  have hEvenA : Even (Γ.outLabels (Sum.inl (D.xA r))).card := by
    rw [configGraph_outLabels_inl]
    exact D.even_xA r
  have hOddAA : ∀ u v : D.VA r ⊕ D.VB r,
      SameComponent Γ (Sum.inl (D.xA r)) u → SameComponent Γ (Sum.inl (D.xA r)) v →
      (u, v) ≠ (Sum.inl (D.xA r), Sum.inl (D.xA r)) →
      Odd ((Γ.outLabels u ∩ Γ.outLabels v).card) := by
    intro u v hu hv hne
    obtain ⟨x, rfl⟩ := configGraph_sameComp_inl D r Φ (D.xA r) u hu
    obtain ⟨x', rfl⟩ := configGraph_sameComp_inl D r Φ (D.xA r) v hv
    rw [configGraph_outLabels_inl, configGraph_outLabels_inl]
    apply D.odd_AA r x x'
    intro heq
    apply hne
    have h1 : x = D.xA r := congrArg Prod.fst heq
    have h2 : x' = D.xA r := congrArg Prod.snd heq
    subst h1
    subst h2
    rfl
  have hOddAB : ∀ u v : D.VA r ⊕ D.VB r,
      SameComponent Γ (Sum.inl (D.xA r)) u → SameComponent Γ (Sum.inr (D.xB r)) v →
      Odd ((Γ.outLabels u ∩ Γ.outLabels v).card) := by
    intro u v hu hv
    obtain ⟨x, rfl⟩ := configGraph_sameComp_inl D r Φ (D.xA r) u hu
    obtain ⟨y, rfl⟩ := configGraph_sameComp_inr D r Φ (D.xB r) v hv
    rw [configGraph_outLabels_inl, configGraph_outLabels_inr]
    exact D.odd_AB r x y
  have hIdemp : ∃ e : MonoidAlgebra (ZMod 2) (ConeGroup Γ), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 :=
    M1Algebra.parity_certificate_idempotent Γ hNoLoop
      (Sum.inl (D.xA r)) (Sum.inr (D.xB r)) hDiffComp hEvenA hOddAA hOddAB hRootB
  exact M1Algebra.ulift_refute_kaplansky_idempotents hTF hIdemp
