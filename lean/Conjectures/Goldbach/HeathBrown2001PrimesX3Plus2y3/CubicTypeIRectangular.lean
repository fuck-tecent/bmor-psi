import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeI

/-!
# Rectangular and Tile-Based Large-Moduli Type I Equidistribution

Extends `TypeILargeModuliAsymptotic`, `TypeILargeModuliCoprime`, and the `primorial Y`-sifted
Type I asymptotic of `CubicIdealComparisonBridgeTypeI` from squares `[1, N]^2` to arbitrary
rectangles `[1, A] × [1, B]` and axis-aligned tiles `(a₁, a₂] × (b₁, b₂] ⊆ [1, N]^2`:

1. `abs_latticeRectSet_card_sub_le_minkowski`: two-sided Minkowski lattice count in `[1, A] × [1, B]`
   with error `≤ 6 * N / shortestVecNorm d r + 1` whenever `A ≤ N` and `B ≤ N`.
2. `sum_abs_coprimeCubicRectDivSet_sub_main_power_saving`: averaged coprime Type I asymptotic
   over squarefree `d ≤ D ≤ N^(2 - δ)` uniformly over `A, B ≤ N`.
3. `sum_abs_typeI_aTileWeight_power_saving`: `primorial Y`-sifted Type I asymptotic on any tile
   `(a₁, a₂] × (b₁, b₂] ⊆ [1, N]^2` with main term proportional to `(a₂ - a₁) * (b₂ - b₁)`.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction MeasureTheory
open scoped Classical

noncomputable section

/-! ## Section 1: Rectangular Lattice Count via Minkowski Basis -/

/-- Lattice points `(a, b) ∈ [1, A] × [1, B]` satisfying `d ∣ a - r * b`. -/
def latticeRectSet (A B d : ℕ) (r : ℤ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter (fun p => (d : ℤ) ∣ (p.1 : ℤ) - r * (p.2 : ℤ))

/-- Coprime pairs `(a, b) ∈ [1, A] × [1, B]`. -/
def coprimeRectBox (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter (fun p => Nat.Coprime p.1 p.2)

/-- Coprime pairs `(a, b) ∈ [1, A] × [1, B]` with `d ∣ a^3 + 2 * b^3`. -/
def coprimeCubicRectDivSet (A B d : ℕ) : Finset (ℕ × ℕ) :=
  (coprimeRectBox A B).filter (fun p => d ∣ p.1 ^ 3 + 2 * p.2 ^ 3)

/-- Coprime lattice points in `[1, A] × [1, B]` with `d ∣ a - r * b`. -/
def coprimeLatticeRectSet (A B d : ℕ) (r : ℤ) : Finset (ℕ × ℕ) :=
  (latticeRectSet A B d r).filter (fun p => Nat.Coprime p.1 p.2)

lemma latticeRectSet_subset_box {A B N d : ℕ} (hA : A ≤ N) (hB : B ≤ N) (r : ℤ) :
    latticeRectSet A B d r ⊆ latticeBoxSet N d r := by
  intro p hp
  simp only [latticeRectSet, latticeBoxSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, le_trans hp.1.1.2 hA⟩, ⟨hp.1.2.1, le_trans hp.1.2.2 hB⟩⟩, hp.2⟩

private lemma real_linear_interval_bounds_rect (u c M : ℝ) (hu : u ≠ 0) (hM : 0 ≤ M) :
    ∃ x y : ℝ, x ≤ y ∧ y - x = M / |u| ∧
      (∀ t : ℝ, x < t → t < y → 0 < t * u + c ∧ t * u + c ≤ M) ∧
      (∀ t : ℝ, 0 < t * u + c → t * u + c ≤ M → x ≤ t ∧ t ≤ y) ∧
      (volume {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ M}).toReal = y - x := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · refine ⟨(M - c) / u, (-c) / u, ?_, ?_, ?_, ?_, ?_⟩
    · exact (div_le_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith)
    · rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
    · intro t h1 h2
      rw [div_lt_iff_of_neg hneg] at h1
      rw [lt_div_iff_of_neg hneg] at h2
      constructor <;> linarith
    · intro t h1 h2
      constructor
      · rw [div_le_iff_of_neg hneg]; linarith
      · rw [le_div_iff_of_neg hneg]; linarith
    · have hset : {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ M} = Set.Ico ((M - c) / u) ((-c) / u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        rw [div_le_iff_of_neg hneg, lt_div_iff_of_neg hneg]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (by
        have : (M - c) / u ≤ (-c) / u :=
          (div_le_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith)
        linarith)]
  · refine ⟨(-c) / u, (M - c) / u, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right hpos]; linarith
    · rw [abs_of_pos hpos]; field_simp [hpos.ne]; ring
    · intro t h1 h2
      rw [div_lt_iff₀ hpos] at h1
      rw [lt_div_iff₀ hpos] at h2
      constructor <;> linarith
    · intro t h1 h2
      constructor
      · rw [div_le_iff₀ hpos]; linarith
      · rw [le_div_iff₀ hpos]; linarith
    · have hset : {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ M} = Set.Ioc ((-c) / u) ((M - c) / u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        rw [div_lt_iff₀ hpos, le_div_iff₀ hpos]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by
        have : (-c) / u ≤ (M - c) / u := by rw [div_le_div_iff_of_pos_right hpos]; linarith
        linarith)]

set_option maxHeartbeats 800000 in
/-- Two-sided Minkowski lattice count on an arbitrary rectangle `[1, A] × [1, B] ⊆ [1, N]^2`:
    `|#(latticeRectSet A B d r) - A * B / d| ≤ 6 * N / shortestVecNorm d r + 1`. -/
theorem abs_latticeRectSet_card_sub_le_minkowski
    (A B N d : ℕ) (hA : A ≤ N) (hB : B ≤ N) (hd : 0 < d) (r : ℤ) :
    |((latticeRectSet A B d r).card : ℝ) - (A : ℝ) * (B : ℝ) / (d : ℝ)| ≤
      6 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 1 := by
  by_cases hAB0 : A = 0 ∨ B = 0
  · rcases hAB0 with rfl | rfl
    · have hempty : latticeRectSet 0 B d r = ∅ := by ext p; simp [latticeRectSet]
      rw [hempty]; simp; positivity
    · have hempty : latticeRectSet A 0 d r = ∅ := by ext p; simp [latticeRectSet]
      rw [hempty]; simp; positivity
  push Not at hAB0
  have hA_pos : 0 < A := Nat.pos_of_ne_zero hAB0.1
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hAB0.2
  have hAR_le : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hA
  have hBR_le : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hB
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨u, v, u₂, v₂, huv_norm, huv_dvd, huv₂_dvd, hdet⟩ := exists_minkowski_lattice_basis hd r
  set L : ℕ := shortestVecNorm d r
  have hL_pos : 0 < L := shortestVecNorm_pos d r
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le_sqrt : L ≤ Nat.sqrt d := shortestVecNorm_le_sqrt hd r
  have hLsq_le_d : (L : ℝ) ^ 2 ≤ (d : ℝ) := by
    have : L * L ≤ d := le_trans (Nat.mul_le_mul hL_le_sqrt hL_le_sqrt) (Nat.sqrt_le d)
    have hR : (L : ℝ) * (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    linarith [sq (L : ℝ)]
  have hu_le : |(u : ℝ)| ≤ (L : ℝ) := by
    have : u.natAbs ≤ L := huv_norm ▸ le_max_left _ _
    have hZ : |u| ≤ (L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast hZ
  have hv_le : |(v : ℝ)| ≤ (L : ℝ) := by
    have : v.natAbs ≤ L := huv_norm ▸ le_max_right _ _
    have hZ : |v| ≤ (L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast hZ
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun p => (p.1 * (u : ℝ) + p.2 * (u₂ : ℝ), p.1 * (v : ℝ) + p.2 * (v₂ : ℝ))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring }
  let Tinv : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q =>
        ((q.1 * (v₂ : ℝ) - q.2 * (u₂ : ℝ)) / (d : ℝ),
         (q.2 * (u : ℝ) - q.1 * (v : ℝ)) / (d : ℝ))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring }
  have hdetR : (u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ) = (d : ℝ) := by exact_mod_cast hdet
  have hT_inv : ∀ p : ℝ × ℝ, Tinv (T p) = p := by
    intro ⟨t, s⟩
    ext <;> dsimp [T, Tinv]
    · have : (t * (u : ℝ) + s * (u₂ : ℝ)) * (v₂ : ℝ) - (t * (v : ℝ) + s * (v₂ : ℝ)) * (u₂ : ℝ) =
          t * ((u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ)) := by ring
      rw [this, hdetR, mul_div_cancel_right₀ _ hd_posR.ne']
    · have : (t * (v : ℝ) + s * (v₂ : ℝ)) * (u : ℝ) - (t * (u : ℝ) + s * (u₂ : ℝ)) * (v : ℝ) =
          s * ((u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ)) := by ring
      rw [this, hdetR, mul_div_cancel_right₀ _ hd_posR.ne']
  have hinv_T : ∀ q : ℝ × ℝ, T (Tinv q) = q := by
    intro ⟨a, b⟩
    ext <;> dsimp [T, Tinv]
    · field_simp [hd_posR.ne']; linear_combination a * hdetR
    · field_simp [hd_posR.ne']; linear_combination b * hdetR
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) (A : ℝ) ×ˢ Set.Ioc (0 : ℝ) (B : ℝ)
  let P : Set (ℝ × ℝ) := T ⁻¹' S
  let fiber : ℝ → Set ℝ := fun s => {t : ℝ | (t, s) ∈ P}
  let f : ℝ → ℝ := fun s => (volume (fiber s)).toReal
  -- Step A: For every s, f(s) <= N / L.
  have hf_le : ∀ s : ℝ, f s ≤ (N : ℝ) / (L : ℝ) := by
    intro s
    by_cases hne : (fiber s).Nonempty
    · have huv_max : |(u : ℝ)| = (L : ℝ) ∨ |(v : ℝ)| = (L : ℝ) := by
        have h1 : u.natAbs = L ∨ v.natAbs = L := by
          rcases max_choice u.natAbs v.natAbs with h | h <;> [left; right] <;> linarith
        rcases h1 with h | h
        · left; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
        · right; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
      rcases huv_max with huL | hvL
      · have hu_ne : (u : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at huL; linarith
        obtain ⟨x, y, _, hyx, _, _, hvol⟩ :=
          real_linear_interval_bounds_rect (u : ℝ) (s * (u₂ : ℝ)) (A : ℝ) hu_ne (Nat.cast_nonneg A)
        have hsub : fiber s ⊆ {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (A : ℝ)} :=
          fun t ht => ht.1
        have hfin : volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (A : ℝ)} ≠ ⊤ := by
          intro htop
          have h1 : (volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (A : ℝ)}).toReal = 0 := by
            simp [htop]
          rw [hvol, hyx, huL] at h1
          have : (0 : ℝ) < (A : ℝ) / (L : ℝ) := by positivity
          linarith
        calc f s = (volume (fiber s)).toReal := rfl
          _ ≤ (volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (A : ℝ)}).toReal :=
              ENNReal.toReal_mono hfin (measure_mono hsub)
          _ = (A : ℝ) / (L : ℝ) := by rw [hvol, hyx, huL]
          _ ≤ (N : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hAR_le hL_posR.le
      · have hv_ne : (v : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hvL; linarith
        obtain ⟨x, y, _, hyx, _, _, hvol⟩ :=
          real_linear_interval_bounds_rect (v : ℝ) (s * (v₂ : ℝ)) (B : ℝ) hv_ne (Nat.cast_nonneg B)
        have hsub : fiber s ⊆ {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (B : ℝ)} :=
          fun t ht => ht.2
        have hfin : volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (B : ℝ)} ≠ ⊤ := by
          intro htop
          have h1 : (volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (B : ℝ)}).toReal = 0 := by
            simp [htop]
          rw [hvol, hyx, hvL] at h1
          have : (0 : ℝ) < (B : ℝ) / (L : ℝ) := by positivity
          linarith
        calc f s = (volume (fiber s)).toReal := rfl
          _ ≤ (volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (B : ℝ)}).toReal :=
              ENNReal.toReal_mono hfin (measure_mono hsub)
          _ = (B : ℝ) / (L : ℝ) := by rw [hvol, hyx, hvL]
          _ ≤ (N : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hBR_le hL_posR.le
    · dsimp only [f]; rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  -- Step B: Support bound: if fiber s is nonempty, then |s| <= (2 * N * L) / d.
  set K : ℕ := (2 * N * L) / d
  have hsupp_nonempty : ∀ s : ℝ, (fiber s).Nonempty → |s| ≤ (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) := by
    rintro s ⟨t, ht⟩
    have hq : T (t, s) ∈ S := ht
    have h1 : 0 < (T (t, s)).1 ∧ (T (t, s)).1 ≤ (A : ℝ) := hq.1
    have h2 : 0 < (T (t, s)).2 ∧ (T (t, s)).2 ≤ (B : ℝ) := hq.2
    have hs_eq : s = ((T (t, s)).2 * (u : ℝ) - (T (t, s)).1 * (v : ℝ)) / (d : ℝ) :=
      (congrArg Prod.snd (hT_inv (t, s))).symm
    rw [hs_eq, abs_div, abs_of_pos hd_posR]
    refine div_le_div_of_nonneg_right ?_ hd_posR.le
    have ha1 : |(T (t, s)).2 * (u : ℝ)| ≤ (N : ℝ) * (L : ℝ) := by
      rw [abs_mul, abs_of_pos h2.1]
      exact mul_le_mul (le_trans h2.2 hBR_le) hu_le (abs_nonneg _) (Nat.cast_nonneg N)
    have ha2 : |(T (t, s)).1 * (v : ℝ)| ≤ (N : ℝ) * (L : ℝ) := by
      rw [abs_mul, abs_of_pos h1.1]
      exact mul_le_mul (le_trans h1.2 hAR_le) hv_le (abs_nonneg _) (Nat.cast_nonneg N)
    linarith [abs_sub ((T (t, s)).2 * (u : ℝ)) ((T (t, s)).1 * (v : ℝ))]
  have hf_supp : ∀ s : ℝ, s < -((K + 1 : ℕ) : ℝ) ∨ ((K + 1 : ℕ) : ℝ) < s → f s = 0 := by
    intro s hs
    have hlt : (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hd_posR]
      have : 2 * N * L < (K + 1) * d := by
        dsimp [K]
        have h1 := Nat.div_add_mod (2 * N * L) d
        have h2 := Nat.mod_lt (2 * N * L) hd
        nlinarith
      exact_mod_cast this
    have hempty : fiber s = ∅ := by
      by_contra hne
      have habs := hsupp_nonempty s (Set.nonempty_iff_ne_empty.mpr hne)
      rw [abs_le] at habs
      rcases hs with h | h <;> linarith
    simp [f, hempty]
  -- Step C: Quasiconcavity of f from convexity of P = T⁻¹(S).
  have hP_conv : Convex ℝ P :=
    ((convex_Ioc (0 : ℝ) (A : ℝ)).prod (convex_Ioc (0 : ℝ) (B : ℝ))).linear_preimage T
  have hfib_bdd : ∀ s : ℝ, Bornology.IsBounded (fiber s) := by
    intro s
    have huv_max : (u : ℝ) ≠ 0 ∨ (v : ℝ) ≠ 0 := by
      by_contra hboth; push Not at hboth
      have : (d : ℝ) = 0 := by rw [← hdetR, hboth.1, hboth.2]; ring
      linarith
    rcases huv_max with hu_ne | hv_ne
    · obtain ⟨x, y, _, _, _, hsup, _⟩ :=
        real_linear_interval_bounds_rect (u : ℝ) (s * (u₂ : ℝ)) (A : ℝ) hu_ne (Nat.cast_nonneg A)
      exact (Metric.isBounded_Icc x y).subset (fun t ht => hsup t ht.1.1 ht.1.2)
    · obtain ⟨x, y, _, _, _, hsup, _⟩ :=
        real_linear_interval_bounds_rect (v : ℝ) (s * (v₂ : ℝ)) (B : ℝ) hv_ne (Nat.cast_nonneg B)
      exact (Metric.isBounded_Icc x y).subset (fun t ht => hsup t ht.2.1 ht.2.2)
  have hf_qc : ∀ s₁ s₂ s₃ : ℝ, s₁ ≤ s₂ → s₂ ≤ s₃ → min (f s₁) (f s₃) ≤ f s₂ := by
    intro s₁ s₂ s₃ h12 h23
    by_cases h13 : s₁ = s₃
    · have : s₂ = s₁ := by linarith
      rw [this, h13, min_self]
    have h13_lt : s₁ < s₃ := lt_of_le_of_ne (le_trans h12 h23) h13
    by_cases hne1 : (fiber s₁).Nonempty
    · by_cases hne3 : (fiber s₃).Nonempty
      · set θ : ℝ := (s₂ - s₁) / (s₃ - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hs₂_eq : (1 - θ) * s₁ + θ * s₃ = s₂ := by
          dsimp [θ]; field_simp [(by linarith : s₃ - s₁ ≠ 0)]; ring
        have hfib_conv : ∀ s : ℝ, Convex ℝ (fiber s) := by
          intro s x hx y hy a b ha hb hab
          have := hP_conv hx hy ha hb hab
          simpa [fiber, smul_eq_mul, add_mul, ← add_mul, hab] using this
        have hvol_eq_diam : ∀ s : ℝ, (fiber s).Nonempty →
            f s = sSup (fiber s) - sInf (fiber s) := by
          intro s hne
          have hord := (hfib_conv s).ordConnected
          have hba := (hfib_bdd s).bddAbove
          have hbb := (hfib_bdd s).bddBelow
          have hsub1 : Set.Ioo (sInf (fiber s)) (sSup (fiber s)) ⊆ fiber s := by
            intro t ⟨ht1, ht2⟩
            obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht1
            obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht2
            exact hord.out hx hy ⟨hxt.le, hty.le⟩
          have hsub2 : fiber s ⊆ Set.Icc (sInf (fiber s)) (sSup (fiber s)) :=
            fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩
          have hvol1 := measure_mono (μ := volume) hsub1
          have hvol2 := measure_mono (μ := volume) hsub2
          rw [Real.volume_Ioo] at hvol1
          rw [Real.volume_Icc] at hvol2
          have heq := le_antisymm hvol2 hvol1
          have hnn : 0 ≤ sSup (fiber s) - sInf (fiber s) := by
            rcases hne with ⟨x, hx⟩
            linarith [csInf_le hbb hx, le_csSup hba hx]
          simp [f, heq, ENNReal.toReal_ofReal hnn]
        have hne2 : (fiber s₂).Nonempty := by
          rcases hne1 with ⟨t₁, ht₁⟩
          rcases hne3 with ⟨t₃, ht₃⟩
          refine ⟨(1 - θ) * t₁ + θ * t₃, ?_⟩
          have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
          simpa [fiber, hs₂_eq] using this
        rw [hvol_eq_diam s₁ hne1, hvol_eq_diam s₃ hne3, hvol_eq_diam s₂ hne2]
        have hba2 := (hfib_bdd s₂).bddAbove
        have hbb2 := (hfib_bdd s₂).bddBelow
        have hsup_ge : (1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) ≤ sSup (fiber s₂) := by
          by_contra hlt; push Not at hlt
          set δ : ℝ := ((1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) - sSup (fiber s₂)) / 2
          obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_lt_csSup hne1
            (show sSup (fiber s₁) - δ < sSup (fiber s₁) by dsimp [δ]; linarith)
          obtain ⟨t₃, ht₃, h3⟩ := exists_lt_of_lt_csSup hne3
            (show sSup (fiber s₃) - δ < sSup (fiber s₃) by dsimp [δ]; linarith)
          have hmem : (1 - θ) * t₁ + θ * t₃ ∈ fiber s₂ := by
            have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
            simpa [fiber, hs₂_eq] using this
          have hle := le_csSup hba2 hmem
          have hm1 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - θ by linarith)
          have hm3 := mul_le_mul_of_nonneg_left h3.le hθ0
          have hsum_eq : (1 - θ) * (sSup (fiber s₁) - δ) + θ * (sSup (fiber s₃) - δ) =
              (1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) - δ := by ring
          dsimp [δ] at hm1 hm3 hsum_eq ⊢; linarith
        have hinf_le : sInf (fiber s₂) ≤ (1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃) := by
          by_contra hgt; push Not at hgt
          set δ : ℝ := (sInf (fiber s₂) - ((1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃))) / 2
          obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_csInf_lt hne1
            (show sInf (fiber s₁) < sInf (fiber s₁) + δ by dsimp [δ]; linarith)
          obtain ⟨t₃, ht₃, h3⟩ := exists_lt_of_csInf_lt hne3
            (show sInf (fiber s₃) < sInf (fiber s₃) + δ by dsimp [δ]; linarith)
          have hmem : (1 - θ) * t₁ + θ * t₃ ∈ fiber s₂ := by
            have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
            simpa [fiber, hs₂_eq] using this
          have hge := csInf_le hbb2 hmem
          have hm1 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - θ by linarith)
          have hm3 := mul_le_mul_of_nonneg_left h3.le hθ0
          have hsum_eq : (1 - θ) * (sInf (fiber s₁) + δ) + θ * (sInf (fiber s₃) + δ) =
              (1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃) + δ := by ring
          dsimp [δ] at hm1 hm3 hsum_eq ⊢; linarith
        have hmin1 := min_le_left (sSup (fiber s₁) - sInf (fiber s₁)) (sSup (fiber s₃) - sInf (fiber s₃))
        have hmin3 := min_le_right (sSup (fiber s₁) - sInf (fiber s₁)) (sSup (fiber s₃) - sInf (fiber s₃))
        nlinarith
      · dsimp only [f]; rw [Set.not_nonempty_iff_eq_empty.mp hne3]
        simp only [measure_empty, ENNReal.toReal_zero]
        exact le_trans (min_le_right _ _) ENNReal.toReal_nonneg
    · dsimp only [f]; rw [Set.not_nonempty_iff_eq_empty.mp hne1]
      simp only [measure_empty, ENNReal.toReal_zero]
      exact le_trans (min_le_left _ _) ENNReal.toReal_nonneg
  -- Step D: Integral of f equals A * B / d.
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hP_meas : MeasurableSet P := T.continuous_of_finiteDimensional.measurable hS_meas
  have hvol_P : volume P = ENNReal.ofReal ((A : ℝ) * (B : ℝ) / (d : ℝ)) := by
    let eT : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.ofLinearMap T Tinv
      (LinearMap.ext hinv_T) (LinearMap.ext hT_inv)
    have hP_eq : P = (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' S := by
      ext p; simp only [P, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hp; exact ⟨T p, hp, hT_inv p⟩
      · rintro ⟨q, hq, rfl⟩; simpa [eT, hinv_T q] using hq
    rw [hP_eq]
    have hdet_T : LinearMap.det T = (d : ℝ) := by
      let equiv2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
      rw [← LinearMap.det_conj T equiv2, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),
        Matrix.det_fin_two]
      simp [equiv2, T]; linarith
    have hdet_symm : LinearMap.det (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = (d : ℝ)⁻¹ := by
      have hmul := LinearMap.det_comp (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (eT : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      have hcomp : (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp (eT : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id :=
        LinearMap.ext hT_inv
      rw [hcomp, LinearMap.det_id] at hmul
      change 1 = LinearMap.det (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * LinearMap.det T at hmul
      rw [hdet_T] at hmul
      exact eq_inv_of_mul_eq_one_left hmul.symm
    rw [Measure.addHaar_image_linearMap volume (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) S, hdet_symm,
      abs_of_pos (inv_pos.mpr hd_posR)]
    have hvol_S : volume S = ENNReal.ofReal ((A : ℝ) * (B : ℝ)) := by
      dsimp [S]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        sub_zero, sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg A)]
    rw [hvol_S, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd_posR.le), inv_mul_eq_div]
  have hf_int : Integrable f volume := by
    have hmeas : Measurable (fun s : ℝ => volume (fiber s)) :=
      measurable_measure_prodMk_right hP_meas
    refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    have hle : ∀ s : ℝ, ‖f s‖ₑ ≤ Set.indicator (Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ))
        (fun _ => ENNReal.ofReal ((N : ℝ) / (L : ℝ))) s := by
      intro s
      by_cases hs : s ∈ Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ)
      · rw [Set.indicator_of_mem hs, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (hf_le s)
      · rw [Set.indicator_of_notMem hs]
        have h0 : f s = 0 := hf_supp s (by simp only [Set.mem_Icc, not_and_or, not_le] at hs; exact hs)
        simp [h0]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hf_integral_eq : (∫ s : ℝ, f s) = (A : ℝ) * (B : ℝ) / (d : ℝ) := by
    have hlint : ∫⁻ s : ℝ, volume (fiber s) = volume P := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hP_meas]; rfl
    have hfin_ae : ∀ s : ℝ, volume (fiber s) ≠ ⊤ := by
      intro s htop
      obtain ⟨x, y, hsub⟩ : ∃ x y : ℝ, fiber s ⊆ Set.Icc x y := by
        obtain ⟨R, hR⟩ := (hfib_bdd s).subset_closedBall 0
        refine ⟨-R, R, fun t ht => ?_⟩
        have := hR ht
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
        exact this
      have hle := measure_mono (μ := volume) hsub
      rw [htop, Real.volume_Icc] at hle
      exact not_lt_of_ge hle ENNReal.ofReal_lt_top
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      hf_int.aestronglyMeasurable]
    have heq_lint : (∫⁻ s : ℝ, ENNReal.ofReal (f s)) = ∫⁻ s : ℝ, volume (fiber s) :=
      lintegral_congr (fun s => ENNReal.ofReal_toReal (hfin_ae s))
    rw [heq_lint, hlint, hvol_P, ENNReal.toReal_ofReal (by positivity)]
  -- Step E: Express #(latticeRectSet A B d r) as sum over k in [-K, K].
  let fiberInt : ℤ → Finset ℤ := fun k =>
    (latticeRectSet A B d r).filter (fun p => ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) = k)
      |>.image (fun p => ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ))
  have hlat_bijection : ∀ p ∈ latticeRectSet A B d r,
      ∃ j k : ℤ,
        (p.1 : ℤ) = j * u + k * u₂ ∧ (p.2 : ℤ) = j * v + k * v₂ ∧
        j = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ) ∧
        k = ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) := by
    intro p hp
    simp only [latticeRectSet, Finset.mem_filter] at hp
    have hdvd1 : (d : ℤ) ∣ (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ := by
      have hid : (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ =
          ((p.1 : ℤ) - r * (p.2 : ℤ)) * v₂ - (p.2 : ℤ) * (u₂ - r * v₂) := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hp.2 v₂) (dvd_mul_of_dvd_right huv₂_dvd _)
    have hdvd2 : (d : ℤ) ∣ (p.2 : ℤ) * u - (p.1 : ℤ) * v := by
      have hid : (p.2 : ℤ) * u - (p.1 : ℤ) * v =
          (p.2 : ℤ) * (u - r * v) - ((p.1 : ℤ) - r * (p.2 : ℤ)) * v := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right huv_dvd _) (dvd_mul_of_dvd_left hp.2 v)
    obtain ⟨j, hj⟩ := hdvd1
    obtain ⟨k, hk⟩ := hdvd2
    have hjeq : j = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ) := by
      rw [hj, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
    have hkeq : k = ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) := by
      rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
    refine ⟨j, k, ?_, ?_, hjeq, hkeq⟩
    · have hmul : (d : ℤ) * (j * u + k * u₂) = (d : ℤ) * (p.1 : ℤ) := by
        calc (d : ℤ) * (j * u + k * u₂)
            = ((d : ℤ) * j) * u + ((d : ℤ) * k) * u₂ := by ring
          _ = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) * u + ((p.2 : ℤ) * u - (p.1 : ℤ) * v) * u₂ := by
              rw [← hj, ← hk]
          _ = (u * v₂ - v * u₂) * (p.1 : ℤ) := by ring
          _ = (d : ℤ) * (p.1 : ℤ) := by rw [hdet]
      exact (mul_left_cancel₀ (by exact_mod_cast hd.ne') hmul).symm
    · have hmul : (d : ℤ) * (j * v + k * v₂) = (d : ℤ) * (p.2 : ℤ) := by
        calc (d : ℤ) * (j * v + k * v₂)
            = ((d : ℤ) * j) * v + ((d : ℤ) * k) * v₂ := by ring
          _ = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) * v + ((p.2 : ℤ) * u - (p.1 : ℤ) * v) * v₂ := by
              rw [← hj, ← hk]
          _ = (u * v₂ - v * u₂) * (p.2 : ℤ) := by ring
          _ = (d : ℤ) * (p.2 : ℤ) := by rw [hdet]
      exact (mul_left_cancel₀ (by exact_mod_cast hd.ne') hmul).symm
  have hmem_fiberInt : ∀ (k j : ℤ), j ∈ fiberInt k ↔ (j : ℝ) ∈ fiber (k : ℝ) := by
    intro k j
    simp only [fiberInt, Finset.mem_image, Finset.mem_filter, fiber, P, Set.mem_preimage, S,
      Set.mem_prod, Set.mem_Ioc, T, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨p, ⟨hp, hpk⟩, rfl⟩
      obtain ⟨j', k', hp1, hp2, hj', hk'⟩ := hlat_bijection p hp
      have hkk : k' = k := by rw [hk', hpk]
      rw [← hj', ← hkk]
      have hp1R : (j' : ℝ) * (u : ℝ) + (k' : ℝ) * (u₂ : ℝ) = (p.1 : ℝ) := by exact_mod_cast hp1.symm
      have hp2R : (j' : ℝ) * (v : ℝ) + (k' : ℝ) * (v₂ : ℝ) = (p.2 : ℝ) := by exact_mod_cast hp2.symm
      simp only [Set.mem_ofPred_eq]
      rw [hp1R, hp2R]
      simp only [latticeRectSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨⟨by exact_mod_cast hp.1.1.1, by exact_mod_cast hp.1.1.2⟩,
             ⟨by exact_mod_cast hp.1.2.1, by exact_mod_cast hp.1.2.2⟩⟩
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      have ha_pos : 0 < j * u + k * u₂ := by exact_mod_cast h1a
      have ha_le : j * u + k * u₂ ≤ (A : ℤ) := by exact_mod_cast h1b
      have hb_pos : 0 < j * v + k * v₂ := by exact_mod_cast h2a
      have hb_le : j * v + k * v₂ ≤ (B : ℤ) := by exact_mod_cast h2b
      set a : ℕ := (j * u + k * u₂).toNat
      set b : ℕ := (j * v + k * v₂).toNat
      have haZ : (a : ℤ) = j * u + k * u₂ := Int.toNat_of_nonneg ha_pos.le
      have hbZ : (b : ℤ) = j * v + k * v₂ := Int.toNat_of_nonneg hb_pos.le
      refine ⟨(a, b), ⟨?_, ?_⟩, ?_⟩
      · simp only [latticeRectSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [haZ, hbZ]
        have hid : j * u + k * u₂ - r * (j * v + k * v₂) =
            j * (u - r * v) + k * (u₂ - r * v₂) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right huv_dvd j) (dvd_mul_of_dvd_right huv₂_dvd k)
      · rw [haZ, hbZ]
        have hid : (j * v + k * v₂) * u - (j * u + k * u₂) * v = (d : ℤ) * k := by
          calc (j * v + k * v₂) * u - (j * u + k * u₂) * v
              = (u * v₂ - v * u₂) * k := by ring
            _ = (d : ℤ) * k := by rw [hdet]
        rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      · rw [haZ, hbZ]
        have hid : (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂ = (d : ℤ) * j := by
          calc (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂
              = (u * v₂ - v * u₂) * j := by ring
            _ = (d : ℤ) * j := by rw [hdet]
        rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
  have hcard_eq : ((latticeRectSet A B d r).card : ℝ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ) := by
    have hnat : (latticeRectSet A B d r).card =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (fiberInt k).card := by
      have hk_in : ∀ p ∈ latticeRectSet A B d r,
          ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        intro p hp
        obtain ⟨j, k, hp1, hp2, _, hk⟩ := hlat_bijection p hp
        rw [← hk]
        have hmem : (j : ℝ) ∈ fiber (k : ℝ) := (hmem_fiberInt k j).mp (by
          rw [Finset.mem_image]
          refine ⟨p, Finset.mem_filter.mpr ⟨hp, hk.symm⟩, ?_⟩
          have hid : (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ = (d : ℤ) * j := by
            rw [hp1, hp2]
            calc (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂
                = (u * v₂ - v * u₂) * j := by ring
              _ = (d : ℤ) * j := by rw [hdet]
          rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')])
        have habs := hsupp_nonempty (k : ℝ) ⟨(j : ℝ), hmem⟩
        have hleK : k.natAbs ≤ K := by
          dsimp [K]
          rw [Nat.le_div_iff_mul_le hd]
          have h1 : |(k : ℝ)| * (d : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) :=
            (le_div_iff₀ hd_posR).mp habs
          have h2 : ((k.natAbs * d : ℕ) : ℝ) ≤ ((2 * N * L : ℕ) : ℝ) := by
            push_cast
            rwa [← Int.cast_abs, ← Int.natCast_natAbs] at h1
          exact_mod_cast h2
        rw [Finset.mem_Icc]; constructor <;> omega
      rw [Finset.card_eq_sum_card_fiberwise hk_in]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      symm
      refine Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨j₁, k₁, h1a, h1b, hj₁, hk₁⟩ := hlat_bijection p₁ hp₁.1
      obtain ⟨j₂, k₂, h2a, h2b, hj₂, hk₂⟩ := hlat_bijection p₂ hp₂.1
      have hjeq : j₁ = j₂ := by rw [hj₁, hj₂]; exact heq
      have hkeq : k₁ = k₂ := by rw [hk₁, hk₂, hp₁.2, hp₂.2]
      ext
      · exact_mod_cast (by rw [h1a, h2a, hjeq, hkeq] : (p₁.1 : ℤ) = (p₂.1 : ℤ))
      · exact_mod_cast (by rw [h1b, h2b, hjeq, hkeq] : (p₁.2 : ℤ) = (p₂.2 : ℤ))
    exact_mod_cast hnat
  -- Step F: Per-fiber error |#(fiberInt k) - f(k)| <= 1.
  have hfiber_err : ∀ k : ℤ, |((fiberInt k).card : ℝ) - f (k : ℝ)| ≤ 1 := by
    intro k
    by_cases hne : (fiber (k : ℝ)).Nonempty
    · have hfib_conv : Convex ℝ (fiber (k : ℝ)) := by
        intro x hx y hy a b ha hb hab
        have := hP_conv hx hy ha hb hab
        simpa [fiber, smul_eq_mul, add_mul, ← add_mul, hab] using this
      set x₀ : ℝ := sInf (fiber (k : ℝ))
      set y₀ : ℝ := sSup (fiber (k : ℝ))
      have hba := (hfib_bdd (k : ℝ)).bddAbove
      have hbb := (hfib_bdd (k : ℝ)).bddBelow
      have hxy : x₀ ≤ y₀ := by
        rcases hne with ⟨x, hx⟩
        exact le_trans (csInf_le hbb hx) (le_csSup hba hx)
      have hsub1 : Set.Ioo x₀ y₀ ⊆ fiber (k : ℝ) := by
        intro t ⟨ht1, ht2⟩
        obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht1
        obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht2
        exact hfib_conv.ordConnected.out hx hy ⟨hxt.le, hty.le⟩
      have hsub2 : fiber (k : ℝ) ⊆ Set.Icc x₀ y₀ :=
        fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩
      have hf_eq : f (k : ℝ) = y₀ - x₀ := by
        have hvol1 : ENNReal.ofReal (y₀ - x₀) ≤ volume (fiber (k : ℝ)) := by
          rw [← Real.volume_Ioo]; exact measure_mono hsub1
        have hvol2 : volume (fiber (k : ℝ)) ≤ ENNReal.ofReal (y₀ - x₀) := by
          rw [← Real.volume_Icc]; exact measure_mono hsub2
        have heq := le_antisymm hvol2 hvol1
        simp [f, heq, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
      rw [hf_eq]
      exact abs_card_int_between_sub_le hxy
        (fun j h1 h2 => (hmem_fiberInt k j).mpr (hsub1 ⟨h1, h2⟩))
        (fun j hj => hsub2 ((hmem_fiberInt k j).mp hj))
    · have hempty : fiber (k : ℝ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hIempty : fiberInt k = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj; have := (hmem_fiberInt k j).mp hj; rw [hempty] at this; exact this
      rw [hIempty]; simp [f, hempty]
  -- Step G: Combine fiber discretization error + quasiconcave Riemann sum error.
  have hfk_zero_outside : f (-((K + 1 : ℕ) : ℝ)) = 0 ∧ f (((K + 1 : ℕ) : ℝ)) = 0 := by
    have hlt : (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hd_posR]
      have : 2 * N * L < (K + 1) * d := by
        dsimp [K]
        have h1 := Nat.div_add_mod (2 * N * L) d
        have h2 := Nat.mod_lt (2 * N * L) hd
        nlinarith
      exact_mod_cast this
    constructor
    · have hempty : fiber (-((K + 1 : ℕ) : ℝ)) = ∅ := by
        by_contra hne
        have := hsupp_nonempty _ (Set.nonempty_iff_ne_empty.mpr hne)
        rw [abs_le] at this; linarith
      dsimp only [f]; rw [hempty]; simp
    · have hempty : fiber (((K + 1 : ℕ) : ℝ)) = ∅ := by
        by_contra hne
        have := hsupp_nonempty _ (Set.nonempty_iff_ne_empty.mpr hne)
        rw [abs_le] at this; linarith
      dsimp only [f]; rw [hempty]; simp
  have hsum_f_ext : (∑ k ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), f (k : ℝ)) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ) := by
    have hKnn : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    have h1 : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 : (-((K + 1 : ℕ) : ℤ)) ∉ insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have h1z : f (((-((K + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = 0 := by
      rw [Int.cast_neg, Int.cast_natCast]; exact hfk_zero_outside.1
    have h2z : f ((((K + 1 : ℕ) : ℤ) : ℝ)) = 0 := by
      rw [Int.cast_natCast]; exact hfk_zero_outside.2
    rw [h1z, h2z, zero_add, zero_add]
  have hriemann := abs_sum_sub_integral_le_of_quasiconcave (K := K + 1)
    hf_int (fun _ => ENNReal.toReal_nonneg) hf_le hf_supp hf_qc
  rw [hsum_f_ext, hf_integral_eq] at hriemann
  have hdisc : |(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)| ≤ 4 * (N : ℝ) / (L : ℝ) + 1 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (((fiberInt k).card : ℝ) - f (k : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |((fiberInt k).card : ℝ) - f (k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => hfiber_err k)
      _ = 2 * (K : ℝ) + 1 := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
          rw [this]; push_cast; ring
      _ ≤ 4 * (N : ℝ) / (L : ℝ) + 1 := by
          have hK_le : (K : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_posR]
            exact_mod_cast Nat.div_mul_le_self (2 * N * L) d
          have hLd : (L : ℝ) / (d : ℝ) ≤ 1 / (L : ℝ) := by
            rw [div_le_div_iff₀ hd_posR hL_posR]; nlinarith
          have h2K : 2 * (K : ℝ) ≤ 4 * (N : ℝ) / (L : ℝ) := by
            calc 2 * (K : ℝ) ≤ 2 * (2 * (N : ℝ) * (L : ℝ) / (d : ℝ)) := by linarith
              _ = 4 * (N : ℝ) * ((L : ℝ) / (d : ℝ)) := by ring
              _ ≤ 4 * (N : ℝ) * (1 / (L : ℝ)) :=
                  mul_le_mul_of_nonneg_left hLd (by positivity)
              _ = 4 * (N : ℝ) / (L : ℝ) := by ring
          linarith
  rw [hcard_eq]
  have htri := abs_add_le
    ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ))
    ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - (A : ℝ) * (B : ℝ) / (d : ℝ))
  have hsub_eq : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
        (A : ℝ) * (B : ℝ) / (d : ℝ) =
      ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) +
      ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - (A : ℝ) * (B : ℝ) / (d : ℝ)) := by ring
  rw [hsub_eq]
  linarith [show 4 * (N : ℝ) / (L : ℝ) + 2 * ((N : ℝ) / (L : ℝ)) = 6 * (N : ℝ) / (L : ℝ) by ring]

/-! ## Section 2: Rectangular Coprime Decomposition & Mobius Inversion -/

/-- Disjoint congruence-lattice partition of `coprimeCubicRectDivSet A B d`. -/
theorem coprimeCubicRectDivSet_card_eq_sum (A B d : ℕ) [NeZero d] :
    (coprimeCubicRectDivSet A B d).card =
      ∑ r ∈ cubicCongRoots d, (coprimeLatticeRectSet A B d (r.val : ℤ)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [coprimeCubicRectDivSet, coprimeRectBox, coprimeLatticeRectSet, latticeRectSet,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hbox, hcop⟩, hdvd⟩
      obtain ⟨r, ⟨hr_mem, hr_eq⟩, _⟩ := exists_unique_root_of_coprime_dvd hcop hdvd
      refine ⟨r, hr_mem, ⟨hbox, ?_⟩, hcop⟩
      have hzero : (((p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, hr_eq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzero
    · rintro ⟨r, hr_mem, ⟨hbox, hlatt⟩, hcop⟩
      refine ⟨⟨hbox, hcop⟩, ?_⟩
      have hr_zero : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr_mem).2
      have hr_dvd : (d : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
        push_cast; rw [ZMod.natCast_zmod_val]; exact hr_zero
      exact_mod_cast dvd_cubic_of_cong hr_dvd hlatt
  · intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [coprimeLatticeRectSet, latticeRectSet, Finset.mem_filter] at hp₁ hp₂
    have hr₁_eq : (p.1 : ZMod d) = r₁ * (p.2 : ZMod d) := by
      have h0 : (((p.1 : ℤ) - (r₁.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hp₁.1.2
      push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
    have hr₂_eq : (p.1 : ZMod d) = r₂ * (p.2 : ZMod d) := by
      have h0 : (((p.1 : ℤ) - (r₂.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hp₂.1.2
      push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact sub_eq_zero.mp h0
    have hr₁_zero : r₁ ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr₁).2
    have hr₁_dvd : (d : ℤ) ∣ (r₁.val : ℤ) ^ 3 + 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      push_cast; rw [ZMod.natCast_zmod_val]; exact hr₁_zero
    have hdvd : d ∣ p.1 ^ 3 + 2 * p.2 ^ 3 := by exact_mod_cast dvd_cubic_of_cong hr₁_dvd hp₁.1.2
    obtain ⟨r₀, _, huniq⟩ := exists_unique_root_of_coprime_dvd hp₁.2 hdvd
    exact hne ((huniq r₁ ⟨hr₁, hr₁_eq⟩).trans (huniq r₂ ⟨hr₂, hr₂_eq⟩).symm)

lemma card_latticeRectSet_filter_dvd (A B d k : ℕ) (_hd : 0 < d) (hk : 0 < k) (r : ℤ) :
    ((latticeRectSet A B d r).filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card =
      (latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) r).card := by
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right k d
  have hcop : Nat.Coprime (k / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_equiv : ∀ x : ℤ, (d : ℤ) ∣ (k : ℤ) * x ↔ ((d / g : ℕ) : ℤ) ∣ x := by
    intro x
    have hk_eq : (k : ℤ) = (g : ℤ) * ((k / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_k).symm
    have hd_eq : (d : ℤ) = (g : ℤ) * ((d / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
    have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rw [hk_eq, hd_eq, mul_assoc, mul_dvd_mul_iff_left hgZ]
    have hcopZ : IsCoprime ((k / g : ℕ) : ℤ) ((d / g : ℕ) : ℤ) := by exact_mod_cast hcop.isCoprime
    exact ⟨fun h => hcopZ.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  refine Finset.card_bij (fun p _ => (p.1 / k, p.2 / k)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, latticeRectSet, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨ha1, haA⟩, ⟨hb1, hbB⟩⟩, hlatt⟩, hka, hkb⟩ := hp
    have ha_pos : 1 ≤ p.1 / k := Nat.div_pos (Nat.le_of_dvd (by omega) hka) hk
    have hb_pos : 1 ≤ p.2 / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkb) hk
    refine ⟨⟨⟨ha_pos, Nat.div_le_div_right haA⟩, ⟨hb_pos, Nat.div_le_div_right hbB⟩⟩, ?_⟩
    have ha_eq : (p.1 : ℤ) = (k : ℤ) * ((p.1 / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hka).symm
    have hb_eq : (p.2 : ℤ) = (k : ℤ) * ((p.2 / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hkb).symm
    have hfac : (p.1 : ℤ) - r * (p.2 : ℤ) =
        (k : ℤ) * (((p.1 / k : ℕ) : ℤ) - r * ((p.2 / k : ℕ) : ℤ)) := by rw [ha_eq, hb_eq]; ring
    rw [hfac] at hlatt
    exact (hdvd_equiv _).mp hlatt
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, h1])
      (by rw [← Nat.mul_div_cancel' hp₁.2.2, ← Nat.mul_div_cancel' hp₂.2.2, h2])
  · intro q hq
    simp only [latticeRectSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hq1a, hqAa⟩, ⟨hq1b, hqBb⟩⟩, hqlatt⟩ := hq
    refine ⟨(k * q.1, k * q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, latticeRectSet, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩, ?_⟩, ⟨dvd_mul_right k q.1, dvd_mul_right k q.2⟩⟩
      · exact le_trans (Nat.mul_le_mul_left k hqAa) (Nat.mul_div_le A k)
      · exact le_trans (Nat.mul_le_mul_left k hqBb) (Nat.mul_div_le B k)
      · have hfac : ((k * q.1 : ℕ) : ℤ) - r * ((k * q.2 : ℕ) : ℤ) =
            (k : ℤ) * ((q.1 : ℤ) - r * (q.2 : ℤ)) := by push_cast; ring
        rw [hfac]
        exact (hdvd_equiv _).mpr hqlatt
    · exact Prod.ext (Nat.mul_div_cancel_left q.1 hk) (Nat.mul_div_cancel_left q.2 hk)

/-- Exact Mobius inversion for `coprimeLatticeRectSet A B d r` (with `A, B ≤ N`). -/
theorem coprimeLatticeRectSet_card_eq_moebius_sum
    (A B N d : ℕ) (hA : A ≤ N) (_hB : B ≤ N) (hd : 0 < d) (r : ℤ) :
    ((coprimeLatticeRectSet A B d r).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 N,
        ((moebius k : ℤ) : ℝ) * ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) r).card : ℝ) := by
  have hstep1 : ((coprimeLatticeRectSet A B d r).card : ℝ) =
      ∑ p ∈ latticeRectSet A B d r,
        ∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ) := by
    unfold coprimeLatticeRectSet
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmob : (∑ k ∈ (Nat.gcd p.1 p.2).divisors, (moebius k : ℤ)) =
        if Nat.gcd p.1 p.2 = 1 then 1 else 0 := by
      have hmz := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd p.1 p.2)
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
      rw [← hmz]
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y => moebius x * ((zeta : ArithmeticFunction ℤ) y))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv_ne : Nat.gcd p.1 p.2 / k ≠ 0 := by
        have hkd := Nat.dvd_of_mem_divisors hk
        have hg_ne := (Nat.mem_divisors.mp hk).2
        exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hkd)
          (Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hg_ne))).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    have hmobR : (∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ)) =
        if Nat.gcd p.1 p.2 = 1 then (1 : ℝ) else 0 := by
      have := congrArg (Int.cast (R := ℝ)) hmob
      push_cast at this; simpa using this
    rw [hmobR]; unfold Nat.Coprime; split_ifs <;> simp
  rw [hstep1]
  have hsub : ∀ p ∈ latticeRectSet A B d r, (Nat.gcd p.1 p.2).divisors ⊆ Finset.Icc 1 N := by
    intro p hp k hk
    simp only [latticeRectSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hkd := Nat.dvd_of_mem_divisors hk
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd hg_pos
    have hk_le : k ≤ p.1 := le_trans (Nat.le_of_dvd hg_pos hkd) (Nat.gcd_le_left p.2 (by omega))
    exact Finset.mem_Icc.mpr ⟨hk_pos, le_trans hk_le (le_trans hp.1.1.2 hA)⟩
  have hrew : (∑ p ∈ latticeRectSet A B d r, ∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ)) =
      ∑ p ∈ latticeRectSet A B d r, ∑ k ∈ Finset.Icc 1 N,
        if k ∣ p.1 ∧ k ∣ p.2 then ((moebius k : ℤ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    simp only [latticeRectSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    constructor
    · rintro ⟨hkd, _⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd hg_pos
      have hkp := Nat.dvd_gcd_iff.mp hkd
      exact ⟨⟨hk_pos, le_trans (Nat.le_of_dvd (by omega) hkp.1) (le_trans hp.1.1.2 hA)⟩, hkp⟩
    · rintro ⟨_, hkp⟩
      exact ⟨Nat.dvd_gcd hkp.1 hkp.2, hg_pos.ne'⟩
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_latticeRectSet_filter_dvd A B d k hd hk_pos r]

/-- Per-`k` Minkowski + floor-rounding error bound for rectangles `[1, A] × [1, B] ⊆ [1, N]^2`. -/
lemma abs_latticeRectSet_div_sub_real_le
    (A B N d k : ℕ) (hA : A ≤ N) (hB : B ≤ N) (hd : 0 < d) (hk : 0 < k) (r : ℤ) :
    |((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) r).card : ℝ) -
        ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / Nat.gcd k d : ℕ) : ℝ)| ≤
      8 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 1 := by
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right k d
  have hg_le_k : g ≤ k := Nat.gcd_le_left d hk
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdg_posR : (0 : ℝ) < ((d / g : ℕ) : ℝ) := by exact_mod_cast hdg_pos
  have hL_posR : (0 : ℝ) < (shortestVecNorm d r : ℝ) := by exact_mod_cast shortestVecNorm_pos d r
  have hL'_posR : (0 : ℝ) < (shortestVecNorm (d / g) r : ℝ) := by
    exact_mod_cast shortestVecNorm_pos (d / g) r
  have hmink := abs_latticeRectSet_card_sub_le_minkowski (A / k) (B / k) (N / k) (d / g)
    (Nat.div_le_div_right hA) (Nat.div_le_div_right hB) hdg_pos r
  have hqN_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_posR]; exact_mod_cast Nat.div_mul_le_self N k
  have hL_scale : (shortestVecNorm d r : ℝ) ≤ (k : ℝ) * (shortestVecNorm (d / g) r : ℝ) := by
    exact_mod_cast le_trans (shortestVecNorm_le_mul_div_gcd d k hd hk r)
      (Nat.mul_le_mul_right _ hg_le_k)
  have hmink_term : 6 * ((N / k : ℕ) : ℝ) / (shortestVecNorm (d / g) r : ℝ) ≤
      6 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by
    calc 6 * ((N / k : ℕ) : ℝ) / (shortestVecNorm (d / g) r : ℝ)
        ≤ 6 * ((N : ℝ) / (k : ℝ)) / (shortestVecNorm (d / g) r : ℝ) := by gcongr
      _ = 6 * (N : ℝ) / ((k : ℝ) * (shortestVecNorm (d / g) r : ℝ)) := by
          field_simp [hk_posR.ne', hL'_posR.ne']
      _ ≤ 6 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by gcongr
  have hqA_le : ((A / k : ℕ) : ℝ) ≤ (A : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_posR]; exact_mod_cast Nat.div_mul_le_self A k
  have hqB_le : ((B / k : ℕ) : ℝ) ≤ (B : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_posR]; exact_mod_cast Nat.div_mul_le_self B k
  have hqA_ge : (A : ℝ) / (k : ℝ) - 1 ≤ ((A / k : ℕ) : ℝ) := by
    have hlt : A < (A / k + 1) * k := by
      have := Nat.div_add_mod A k; have := Nat.mod_lt A hk; nlinarith
    have hltR : (A : ℝ) < ((A / k : ℕ) + 1) * (k : ℝ) := by exact_mod_cast hlt
    have : (A : ℝ) / (k : ℝ) < ((A / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hk_posR).mpr hltR
    linarith
  have hqB_ge : (B : ℝ) / (k : ℝ) - 1 ≤ ((B / k : ℕ) : ℝ) := by
    have hlt : B < (B / k + 1) * k := by
      have := Nat.div_add_mod B k; have := Nat.mod_lt B hk; nlinarith
    have hltR : (B : ℝ) < ((B / k : ℕ) + 1) * (k : ℝ) := by exact_mod_cast hlt
    have : (B : ℝ) / (k : ℝ) < ((B / k : ℕ) : ℝ) + 1 := (div_lt_iff₀ hk_posR).mpr hltR
    linarith
  have hprod_diff : |((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) - ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ))| ≤
      2 * (N : ℝ) / (k : ℝ) := by
    have hle : ((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) ≤ ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) :=
      mul_le_mul hqA_le hqB_le (Nat.cast_nonneg _) (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hA_leN : (A : ℝ) / (k : ℝ) ≤ (N : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hA) hk_posR.le
    have hB_leN : (B : ℝ) / (k : ℝ) ≤ (N : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hB) hk_posR.le
    have hdiff_id : ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) - ((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) =
        ((A : ℝ) / (k : ℝ) - ((A / k : ℕ) : ℝ)) * ((B : ℝ) / (k : ℝ)) +
        ((A / k : ℕ) : ℝ) * ((B : ℝ) / (k : ℝ) - ((B / k : ℕ) : ℝ)) := by ring
    have h1 : ((A : ℝ) / (k : ℝ) - ((A / k : ℕ) : ℝ)) * ((B : ℝ) / (k : ℝ)) ≤ 1 * ((N : ℝ) / (k : ℝ)) :=
      mul_le_mul (by linarith) hB_leN (by positivity) (by norm_num)
    have h2 : ((A / k : ℕ) : ℝ) * ((B : ℝ) / (k : ℝ) - ((B / k : ℕ) : ℝ)) ≤ ((N : ℝ) / (k : ℝ)) * 1 :=
      mul_le_mul (le_trans hqA_le hA_leN) (by linarith) (by linarith) (by positivity)
    linarith [show 1 * ((N : ℝ) / (k : ℝ)) + ((N : ℝ) / (k : ℝ)) * 1 = 2 * (N : ℝ) / (k : ℝ) by ring]
  have hkd_ge : (d : ℝ) ≤ (k : ℝ) * ((d / g : ℕ) : ℝ) := by
    have hmul : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
    have : d ≤ k * (d / g) := by
      calc d = g * (d / g) := hmul.symm
        _ ≤ k * (d / g) := Nat.mul_le_mul_right _ hg_le_k
    exact_mod_cast this
  have hL_le_d : (shortestVecNorm d r : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast shortestVecNorm_le_self hd r
  have hround_err : |((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) / ((d / g : ℕ) : ℝ) -
      ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ)| ≤
      2 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hdg_posR]
    calc |((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) - ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ))| /
            ((d / g : ℕ) : ℝ)
        ≤ (2 * (N : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hprod_diff hdg_posR.le
      _ = 2 * (N : ℝ) / ((k : ℝ) * ((d / g : ℕ) : ℝ)) := by field_simp [hk_posR.ne', hdg_posR.ne']
      _ ≤ 2 * (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hd_posR hkd_ge
      _ ≤ 2 * (N : ℝ) / (shortestVecNorm d r : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hL_posR hL_le_d
  have hsplit : ((latticeRectSet (A / k) (B / k) (d / g) r).card : ℝ) -
        ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ) =
      (((latticeRectSet (A / k) (B / k) (d / g) r).card : ℝ) -
        ((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) / ((d / g : ℕ) : ℝ)) +
      (((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) / ((d / g : ℕ) : ℝ) -
        ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ)) := by ring
  rw [hsplit]
  have htri := abs_add_le
    (((latticeRectSet (A / k) (B / k) (d / g) r).card : ℝ) -
      ((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) / ((d / g : ℕ) : ℝ))
    (((A / k : ℕ) : ℝ) * ((B / k : ℕ) : ℝ) / ((d / g : ℕ) : ℝ) -
      ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ))
  have hadd : 6 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 2 * (N : ℝ) / (shortestVecNorm d r : ℝ) =
      8 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by ring
  linarith

/-! ## Section 3: Averaged Rectangular Large-Moduli Coprime Type I Asymptotic -/

set_option maxHeartbeats 800000 in
/-- Parameterized averaged two-sided rectangular Type I asymptotic over squarefree `d ≤ D`,
    uniformly for all rectangles `[1, A] × [1, B] ⊆ [1, N]^2`. -/
theorem sum_abs_coprimeCubicRectDivSet_sub_main_le_split {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B N D K₀ : ℕ), A ≤ N → B ≤ N → 1 ≤ N → 1 ≤ D → 1 ≤ K₀ → K₀ ≤ N →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicRectDivSet A B d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d * ((A : ℝ) * (B : ℝ))|) ≤
        C * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) +
             (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
             (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) +
             (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_invShortestVecSum_le hε
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := four_pow_primeFactors_card_le_rpow hη
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_large_k_latticeBoxSet_tail_le hη
  let C : ℝ := max (max (8 * C₁) 1) (max (4 * C₂ ^ 2) C₃)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun A B N D K₀ hA hB hN hD hK₀ hK₀N => ?_⟩
  have hK₀_posR : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  have hAB_le : (A : ℝ) * (B : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul (by exact_mod_cast hA) (by exact_mod_cast hB) (Nat.cast_nonneg B) (Nat.cast_nonneg N)
  have hper_d : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      |((coprimeCubicRectDivSet A B d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * ((A : ℝ) * (B : ℝ))| ≤
      (8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ)) +
      (4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
        ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))) +
      (∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) := by
    intro d hd
    have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd0 : d ≠ 0 := hd_sqf.ne_zero
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have : NeZero d := ⟨hd0⟩
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [coprimeCubicRectDivSet_card_eq_sum A B d, Nat.cast_sum]
    have hmain : coprimeLatticeDensity 1 * typeIDensity d * ((A : ℝ) * (B : ℝ)) =
        ∑ _r ∈ cubicCongRoots d, coprimeLatticeDensity d * ((A : ℝ) * (B : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← rhoCubic_eq_card, coprimeLatticeDensity_eq_of_squarefree hd_sqf]
      unfold typeIDensity; ring
    rw [hmain, ← Finset.sum_sub_distrib]
    let f : ℕ → ℝ := fun k =>
      if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
    have hf_sum : Summable f := summable_coprimeLatticeDensity d
    have hf_split : coprimeLatticeDensity d =
        (∑ k ∈ Finset.Icc 1 K₀, f k) + ∑' k : ℕ, f (k + (K₀ + 1)) := by
      unfold coprimeLatticeDensity
      have h1 := (hf_sum.sum_add_tsum_nat_add (K₀ + 1)).symm
      have hrange : (∑ k ∈ Finset.range (K₀ + 1), f k) = ∑ k ∈ Finset.Icc 1 K₀, f k := by
        have hr : Finset.range (K₀ + 1) = insert 0 (Finset.Icc 1 K₀) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        have hf0 : f 0 = 0 := by simp [f]
        rw [hf0, zero_add]
      rw [← hrange]; exact h1
    have hIcc_split : Finset.Icc 1 N = Finset.Icc 1 K₀ ∪ Finset.Icc (K₀ + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 K₀) (Finset.Icc (K₀ + 1) N) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
    have hper_r : ∀ r ∈ cubicCongRoots d,
        |((coprimeLatticeRectSet A B d (r.val : ℤ)).card : ℝ) -
          coprimeLatticeDensity d * ((A : ℝ) * (B : ℝ))| ≤
        (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) +
        4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) +
        ∑ k ∈ Finset.Icc (K₀ + 1) N,
          ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
      intro r _
      rw [coprimeLatticeRectSet_card_eq_moebius_sum A B N d hA hB hd_pos (r.val : ℤ),
          hIcc_split, Finset.sum_union hIcc_disj, hf_split, add_mul, Finset.sum_mul]
      set S_small := ∑ k ∈ Finset.Icc 1 K₀,
        ((moebius k : ℤ) : ℝ) * ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
      set S_large := ∑ k ∈ Finset.Icc (K₀ + 1) N,
        ((moebius k : ℤ) : ℝ) * ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
      set M_small := ∑ k ∈ Finset.Icc 1 K₀, f k * ((A : ℝ) * (B : ℝ))
      set M_tail := (∑' k : ℕ, f (k + (K₀ + 1))) * ((A : ℝ) * (B : ℝ))
      have hrearr : (S_small + S_large) - (M_small + M_tail) =
          (S_small - M_small) + (-M_tail) + S_large := by ring
      rw [hrearr]
      have htri1 := abs_add_le ((S_small - M_small) + (-M_tail)) S_large
      have htri2 := abs_add_le (S_small - M_small) (-M_tail)
      rw [abs_neg] at htri2
      have hsmall_le : |S_small - M_small| ≤
          (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
        dsimp [S_small, M_small]
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.Icc 1 K₀,
                (((moebius k : ℤ) : ℝ) *
                    ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                  f k * ((A : ℝ) * (B : ℝ)))|
            ≤ ∑ k ∈ Finset.Icc 1 K₀,
                |((moebius k : ℤ) : ℝ) *
                    ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                  f k * ((A : ℝ) * (B : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 K₀,
                (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hk0 : k ≠ 0 := by omega
              have hk_pos : 0 < k := by omega
              have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
              have hg_pos : 0 < Nat.gcd k d := Nat.gcd_pos_of_pos_left d hk_pos
              have hg_dvd_d : Nat.gcd k d ∣ d := Nat.gcd_dvd_right k d
              have hdg_R : ((d / Nat.gcd k d : ℕ) : ℝ) = (d : ℝ) / (Nat.gcd k d : ℝ) := by
                have hmulR : ((d / Nat.gcd k d : ℕ) : ℝ) * (Nat.gcd k d : ℝ) = (d : ℝ) := by
                  exact_mod_cast Nat.div_mul_cancel hg_dvd_d
                rw [eq_div_iff (by exact_mod_cast hg_pos.ne')]; exact hmulR
              have hfk_eq : f k * ((A : ℝ) * (B : ℝ)) =
                  ((moebius k : ℤ) : ℝ) *
                    (((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / Nat.gcd k d : ℕ) : ℝ)) := by
                dsimp [f]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hk0), hdg_R]
                have hgR_ne : (Nat.gcd k d : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
                field_simp [hk_posR.ne', hdR.ne', hgR_ne]
              rw [hfk_eq, ← mul_sub, abs_mul]
              have h1 := abs_latticeRectSet_div_sub_real_le A B N d k hA hB hd_pos hk_pos (r.val : ℤ)
              calc |((moebius k : ℤ) : ℝ)| *
                      |((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                        ((A : ℝ) / (k : ℝ)) * ((B : ℝ) / (k : ℝ)) / ((d / Nat.gcd k d : ℕ) : ℝ)|
                  ≤ 1 * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) :=
                    mul_le_mul (abs_moebius_le_one k) h1 (abs_nonneg _) (by norm_num)
                _ = 8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1 := one_mul _
          _ = (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have : K₀ + 1 - 1 = K₀ := by omega
              rw [this]
      have htail_le : |M_tail| ≤ 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) := by
        dsimp [M_tail]
        rw [abs_mul, show |(A : ℝ) * (B : ℝ)| = (A : ℝ) * (B : ℝ) from
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg A) (Nat.cast_nonneg B))]
        have ht := abs_coprimeLatticeDensity_tail_le d K₀ hd_pos hK₀
        have hmul := mul_le_mul ht hAB_le (mul_nonneg (Nat.cast_nonneg A) (Nat.cast_nonneg B)) (by positivity)
        linarith [show 4 * (d.divisors.card : ℝ) / ((K₀ : ℝ) * (d : ℝ)) * (N : ℝ) ^ 2 =
            4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) by ring]
      have hlarge_le : |S_large| ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
          ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
        dsimp [S_large]
        calc |∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((moebius k : ℤ) : ℝ) *
                  ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)|
            ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
                |((moebius k : ℤ) : ℝ) *
                  ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hcard_abs :
                  |((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)| =
                  ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_mul, hcard_abs]
              have hcard_le : ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) ≤
                  ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card
                  (latticeRectSet_subset_box (Nat.div_le_div_right hA) (Nat.div_le_div_right hB) _)
              calc |((moebius k : ℤ) : ℝ)| *
                      ((latticeRectSet (A / k) (B / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
                  ≤ 1 * ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) :=
                    mul_le_mul (abs_moebius_le_one k) hcard_le (Nat.cast_nonneg _) (by norm_num)
                _ = ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := one_mul _
      linarith
    calc |∑ r ∈ cubicCongRoots d,
            (((coprimeLatticeRectSet A B d (r.val : ℤ)).card : ℝ) -
              coprimeLatticeDensity d * ((A : ℝ) * (B : ℝ)))|
        ≤ ∑ r ∈ cubicCongRoots d,
            |((coprimeLatticeRectSet A B d (r.val : ℤ)).card : ℝ) -
              coprimeLatticeDensity d * ((A : ℝ) * (B : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ cubicCongRoots d,
            ((K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) +
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) +
              ∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)) :=
          Finset.sum_le_sum hper_r
      _ = (8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ)) +
          (4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
            ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))) +
          (∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
          have hinv_eq : invShortestVecSum d =
              ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
            unfold invShortestVecSum; simp [hd0]
          have h1 : (∑ r ∈ cubicCongRoots d,
              (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1)) =
              8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ) := by
            have hmid : (∑ r ∈ cubicCongRoots d,
                8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)) =
                (8 * (N : ℝ)) * ∑ r ∈ cubicCongRoots d,
                  (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                mul_one, ← rhoCubic_eq_card, hinv_eq, hmid]; ring
          have h2 : (∑ _r ∈ cubicCongRoots d,
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ))) =
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
                ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← rhoCubic_eq_card]; ring
          have h3 : (∑ k ∈ Finset.Icc (K₀ + 1) N, ∑ r ∈ cubicCongRoots d,
              ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)) =
              ∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k := by
            refine Finset.sum_congr rfl fun k _ => by unfold largeKLatticeSum; simp [hd0]
          rw [h1, h2, h3]
  have hsum_all := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hT1 : 8 * (N : ℝ) * (K₀ : ℝ) *
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, invShortestVecSum d) ≤
      (8 * C₁) * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
    have := mul_le_mul_of_nonneg_left (hC₁ D hD) (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) * (K₀ : ℝ))
    linarith [show 8 * (N : ℝ) * (K₀ : ℝ) * (C₁ * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) =
        (8 * C₁) * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) by ring]
  have hT2 : (K₀ : ℝ) * (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
      1 * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) := by
    have hrho : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
        (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
      have h1 : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
          ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (tau3 d : ℝ) :=
        Finset.sum_le_sum fun d hd => by exact_mod_cast rhoCubic_le_tau3_of_squarefree (Finset.mem_filter.mp hd).2
      have h2 : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (tau3 d : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      exact le_trans (le_trans h1 h2) (sum_tau3_Icc_le D hD)
    have := mul_le_mul_of_nonneg_left hrho (Nat.cast_nonneg K₀)
    linarith [show (K₀ : ℝ) * ((D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) =
        1 * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) by ring]
  have hT3 : 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) ≤
      (4 * C₂ ^ 2) * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) := by
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hsum_d : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) ≤
        C₂ ^ 2 * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) := by
      calc (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))
          ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (1 / (d : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_mem := Finset.mem_filter.mp hd
            have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd_mem.1).1; omega
            have hd_leD : d ≤ D := (Finset.mem_Icc.mp hd_mem.1).2
            have hd_sqf : Squarefree d := hd_mem.2
            have hrho4 : (rhoCubic d : ℝ) ≤ (4 ^ d.primeFactors.card : ℝ) := by
              exact_mod_cast le_trans (rhoCubic_le_three_pow_of_squarefree hd_sqf)
                (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) _)
            have htau4 : (d.divisors.card : ℝ) ≤ (4 ^ d.primeFactors.card : ℝ) := by
              exact_mod_cast divisors_card_le_four_pow_of_squarefree hd_sqf
            have h4D : (4 ^ d.primeFactors.card : ℝ) ≤ C₂ * (D : ℝ) ^ η :=
              le_trans (hC₂ d hd_pos) (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_leD) hη.le) hC₂_pos.le)
            have hprod : (rhoCubic d : ℝ) * (d.divisors.card : ℝ) ≤ C₂ ^ 2 * (D : ℝ) ^ (2 * η) := by
              have hmul := mul_le_mul (le_trans hrho4 h4D) (le_trans htau4 h4D)
                (Nat.cast_nonneg _) (by positivity)
              have hrpow : (D : ℝ) ^ η * (D : ℝ) ^ η = (D : ℝ) ^ (2 * η) := by
                rw [← Real.rpow_add hD_posR]; congr 1; ring
              have hmul' : (C₂ * (D : ℝ) ^ η) * (C₂ * (D : ℝ) ^ η) = C₂ ^ 2 * (D : ℝ) ^ (2 * η) := by
                rw [← hrpow]; ring
              linarith
            have hdiv := div_le_div_of_nonneg_right hprod (Nat.cast_nonneg d)
            linarith [show C₂ ^ 2 * (D : ℝ) ^ (2 * η) / (d : ℝ) =
                (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (1 / (d : ℝ)) by ring]
        _ = (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) *
              ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (1 : ℝ) / (d : ℝ) := by rw [Finset.mul_sum]
        _ ≤ (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity) (by positivity)
        _ ≤ (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (Real.log (D : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one D hD) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_d (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (K₀ : ℝ))
    linarith [show 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * (C₂ ^ 2 * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) =
        (4 * C₂ ^ 2) * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) by ring]
  have hT4 := hC₃ N D K₀ hN hD hK₀
  have h8C1_le : 8 * C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1_le : (1 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h4C2_le : 4 * C₂ ^ 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3_le : C₃ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hA1 := mul_le_mul_of_nonneg_right h8C1_le (show 0 ≤ (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) by positivity)
  have hA2 := mul_le_mul_of_nonneg_right h1_le (show 0 ≤ (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 by positivity)
  have hA3 := mul_le_mul_of_nonneg_right h4C2_le
    (show 0 ≤ (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) by positivity)
  have hA4 : C₃ * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤ C * ((N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hC3_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ))
    linarith [show C₃ * ((N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) = C₃ * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) by ring]
  have hswap : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, ∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) =
      ∑ k ∈ Finset.Icc (K₀ + 1) N, ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, largeKLatticeSum N d k :=
    Finset.sum_comm
  rw [hswap] at hsum_all
  linarith

/-- Power-saving rectangular Type I level of distribution up to `D ≤ N^(2 - δ)`. -/
theorem sum_abs_coprimeCubicRectDivSet_sub_main_power_saving {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (A B N D : ℕ), A ≤ N → B ≤ N → 2 ≤ N → 1 ≤ D →
      (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicRectDivSet A B d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d * ((A : ℝ) * (B : ℝ))|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  let ε : ℝ := δ / 8
  let η : ℝ := δ / 64
  let θ : ℝ := δ / 32
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_abs_coprimeCubicRectDivSet_sub_main_le_split (ε := ε) (η := η)
    (by positivity) (by positivity)
  let L₁ : ℝ := 2 / (δ / 32) + 1
  refine ⟨C₀ * (1 + L₁ ^ 2 + 2 * L₁ + 2), θ, by positivity, by positivity, fun A B N D hA hB hN hD hD_le => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let K₀ : ℕ := Nat.floor ((N : ℝ) ^ (δ / 8))
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 8) := Real.one_le_rpow hN_ge1 (by positivity)
  have hNpow_leN : (N : ℝ) ^ (δ / 8) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (δ / 8) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hK₀_ge1 : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hNpow_ge1)
  have hK₀_leR : (K₀ : ℝ) ≤ (N : ℝ) ^ (δ / 8) := Nat.floor_le (by positivity)
  have hK₀_leN : K₀ ≤ N := by exact_mod_cast le_trans hK₀_leR hNpow_leN
  have hK₀_ge_half : (N : ℝ) ^ (δ / 8) / 2 ≤ (K₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (δ / 8))
    have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_ge1
    change (N : ℝ) ^ (δ / 8) < (K₀ : ℝ) + 1 at hlt; linarith
  have hK₀_posR : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_ge1
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ L₁ * (N : ℝ) ^ (δ / 32) := by
    have h1 := Real.log_le_log hD_pos hD_le
    rw [Real.log_rpow hN_pos] at h1
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have h2 : (2 - δ) * Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
    have h3 := log_le_rpow_div (α := δ / 32) (by positivity) hN_ge1
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 32) := Real.one_le_rpow hN_ge1 (by positivity)
    dsimp [L₁]
    linarith [show 2 * ((N : ℝ) ^ (δ / 32) / (δ / 32)) = (2 / (δ / 32)) * (N : ℝ) ^ (δ / 32) by ring]
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hB1 : (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ 1 * (N : ℝ) ^ (2 - θ) := by
    have hDpow : (D : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow hD_pos.le hD_le (by positivity)
    calc (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)
        ≤ (N : ℝ) * (N : ℝ) ^ (δ / 8) * ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + ε) := by gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ ((2 - δ) * ((1 : ℝ) / 2 + ε)) := by
          rw [Real.rpow_one, ← Real.rpow_mul hN_pos.le]
      _ = (N : ℝ) ^ (1 + δ / 8 + (2 - δ) * ((1 : ℝ) / 2 + ε)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ ≤ (N : ℝ) ^ (2 - θ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [ε, θ]; nlinarith)
      _ = 1 * (N : ℝ) ^ (2 - θ) := (one_mul _).symm
  have hB2 : (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 ≤ L₁ ^ 2 * (N : ℝ) ^ (2 - θ) := by
    have hsq : (Real.log (D : ℝ) + 1) ^ 2 ≤ (L₁ * (N : ℝ) ^ (δ / 32)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogD_le 2
    calc (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2
        ≤ (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (2 - δ) * (L₁ * (N : ℝ) ^ (δ / 32)) ^ 2 := by gcongr
      _ = L₁ ^ 2 * ((N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (2 - δ) * ((N : ℝ) ^ (δ / 32)) ^ 2) := by ring
      _ = L₁ ^ 2 * (N : ℝ) ^ (δ / 8 + (2 - δ) + 2 * (δ / 32)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / 32)) 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; push_cast; ring
      _ ≤ L₁ ^ 2 * (N : ℝ) ^ (2 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [θ]; linarith)) (by positivity)
  have hB3 : (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) ≤
      2 * L₁ * (N : ℝ) ^ (2 - θ) := by
    have hinvK : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / (N : ℝ) ^ (δ / 8) := by
      rw [div_le_div_iff₀ hK₀_posR (by positivity)]; linarith
    have hDpow : (D : ℝ) ^ (2 * η) ≤ ((N : ℝ) ^ (2 - δ)) ^ (2 * η) :=
      Real.rpow_le_rpow hD_pos.le hD_le (by positivity)
    have hN2K : (N : ℝ) ^ 2 / (K₀ : ℝ) ≤ 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8)) := by
      have := mul_le_mul_of_nonneg_left hinvK (sq_nonneg (N : ℝ))
      linarith [show (N : ℝ) ^ 2 * (1 / (K₀ : ℝ)) = (N : ℝ) ^ 2 / (K₀ : ℝ) by ring,
                show (N : ℝ) ^ 2 * (2 / (N : ℝ) ^ (δ / 8)) = 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8)) by ring]
    calc (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)
        ≤ (2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8))) * ((N : ℝ) ^ (2 - δ)) ^ (2 * η) *
            (L₁ * (N : ℝ) ^ (δ / 32)) := by gcongr
      _ = 2 * L₁ * (((N : ℝ) ^ (2 : ℝ) / (N : ℝ) ^ (δ / 8)) *
            ((N : ℝ) ^ (2 - δ)) ^ (2 * η) * (N : ℝ) ^ (δ / 32)) := by rw [Real.rpow_two]; ring
      _ = 2 * L₁ * (N : ℝ) ^ (2 - δ / 8 + (2 - δ) * (2 * η) + δ / 32) := by
          rw [← Real.rpow_sub hN_pos, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ ≤ 2 * L₁ * (N : ℝ) ^ (2 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [η, θ]; nlinarith)) (by positivity)
  have hB4 : (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤ 2 * (N : ℝ) ^ (2 - θ) := by
    have hinvK : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / (N : ℝ) ^ (δ / 8) := by
      rw [div_le_div_iff₀ hK₀_posR (by positivity)]; linarith
    calc (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)
        = (N : ℝ) ^ (2 + 3 * η) * (1 / (K₀ : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (2 + 3 * η) * (2 / (N : ℝ) ^ (δ / 8)) := mul_le_mul_of_nonneg_left hinvK (by positivity)
      _ = 2 * ((N : ℝ) ^ (2 + 3 * η) / (N : ℝ) ^ (δ / 8)) := by ring
      _ = 2 * (N : ℝ) ^ (2 + 3 * η - δ / 8) := by rw [← Real.rpow_sub hN_pos]
      _ ≤ 2 * (N : ℝ) ^ (2 - θ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [η, θ]; linarith)) (by positivity)
  have hmain := hC₀ A B N D K₀ hA hB hN1 hD hK₀_ge1 hK₀_leN
  have hsum_B :
      (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) +
      (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
      (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) +
      (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤
      (1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_B hC₀_pos.le
  linarith [show C₀ * ((1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ)) =
      C₀ * (1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ) by ring]

/-! ## Section 4: Axis-Aligned Tiles and `primorial Y`-Sifted Tile Type I Asymptotic -/

/-- Coprime pairs `(a, b) ∈ (a₁, a₂] × (b₁, b₂]` with `d ∣ a^3 + 2 * b^3`. -/
def coprimeCubicTileDivSet (a₁ a₂ b₁ b₂ d : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter
    (fun p => Nat.Coprime p.1 p.2)).filter (fun p => d ∣ p.1 ^ 3 + 2 * p.2 ^ 3)

/-- `primorial Y`-sifted coprime pairs in `(a₁, a₂] × (b₁, b₂]`. -/
def siftedCubicTile (a₁ a₂ b₁ b₂ Y : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter
    (fun p => Nat.Coprime p.1 p.2)).filter (fun p => Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y))

/-- Integer-indexed weight of `siftedCubicTile a₁ a₂ b₁ b₂ Y` at `n`. -/
def aTileWeight (a₁ a₂ b₁ b₂ Y n : ℕ) : ℝ :=
  (((siftedCubicTile a₁ a₂ b₁ b₂ Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n)).card : ℝ)

lemma aTileWeight_nonneg (a₁ a₂ b₁ b₂ Y n : ℕ) : 0 ≤ aTileWeight a₁ a₂ b₁ b₂ Y n :=
  Nat.cast_nonneg _

/-- 4-term inclusion-exclusion expressing a tile count via four origin-anchored rectangles. -/
lemma card_coprimeCubicTileDivSet_eq (a₁ a₂ b₁ b₂ d : ℕ) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    ((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d).card : ℝ) =
      ((coprimeCubicRectDivSet a₂ b₂ d).card : ℝ) -
      ((coprimeCubicRectDivSet a₁ b₂ d).card : ℝ) -
      ((coprimeCubicRectDivSet a₂ b₁ d).card : ℝ) +
      ((coprimeCubicRectDivSet a₁ b₁ d).card : ℝ) := by
  have h1 : ∀ (x y : ℕ), coprimeCubicRectDivSet x y d =
      ((Finset.Icc 1 x) ×ˢ (Finset.Icc 1 y)).filter
        (fun p => Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
    intro x y; ext p
    simp [coprimeCubicRectDivSet, coprimeRectBox, and_assoc]
  have htile : coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d =
      ((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter
        (fun p => Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
    ext p; simp [coprimeCubicTileDivSet, and_assoc]
  set P : ℕ × ℕ → Prop := fun p => Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 3 + 2 * p.2 ^ 3
  have hIcc_split : ∀ u v : ℕ, u ≤ v →
      Finset.Icc 1 v = Finset.Icc 1 u ∪ Finset.Icc (u + 1) v ∧
      Disjoint (Finset.Icc 1 u) (Finset.Icc (u + 1) v) := by
    intro u v huv
    refine ⟨?_, ?_⟩
    · ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hrow : ∀ y : ℕ,
      (((Finset.Icc 1 a₂) ×ˢ (Finset.Icc 1 y)).filter P).card =
      (((Finset.Icc 1 a₁) ×ˢ (Finset.Icc 1 y)).filter P).card +
      (((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc 1 y)).filter P).card := by
    intro y
    have ⟨hu, hd⟩ := hIcc_split a₁ a₂ ha
    rw [hu, Finset.union_product, Finset.filter_union]
    refine Finset.card_union_of_disjoint ?_
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hd hp1.1.1 hp2.1.1
  have hcol : ∀ S : Finset ℕ,
      ((S ×ˢ (Finset.Icc 1 b₂)).filter P).card =
      ((S ×ˢ (Finset.Icc 1 b₁)).filter P).card +
      ((S ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter P).card := by
    intro S
    have ⟨hu, hd⟩ := hIcc_split b₁ b₂ hb
    rw [hu, Finset.product_union, Finset.filter_union]
    refine Finset.card_union_of_disjoint ?_
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hd hp1.1.2 hp2.1.2
  have h22 := hrow b₂
  have h21 := hrow b₁
  have hsplit := hcol (Finset.Icc (a₁ + 1) a₂)
  rw [htile, h1 a₂ b₂, h1 a₁ b₂, h1 a₂ b₁, h1 a₁ b₁]
  have hnat_eq :
      ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter P).card : ℝ) +
      ((((Finset.Icc 1 a₁) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) +
      ((((Finset.Icc 1 a₂) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) =
      ((((Finset.Icc 1 a₂) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) +
      ((((Finset.Icc 1 a₁) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) := by
    have h22R : ((((Finset.Icc 1 a₂) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) =
        ((((Finset.Icc 1 a₁) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) +
        ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) := by exact_mod_cast h22
    have h21R : ((((Finset.Icc 1 a₂) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) =
        ((((Finset.Icc 1 a₁) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) +
        ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) := by exact_mod_cast h21
    have hspR : ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc 1 b₂)).filter P).card : ℝ) =
        ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc 1 b₁)).filter P).card : ℝ) +
        ((((Finset.Icc (a₁ + 1) a₂) ×ˢ (Finset.Icc (b₁ + 1) b₂)).filter P).card : ℝ) := by exact_mod_cast hsplit
    linarith
  linarith

/-- Averaged Type I asymptotic on any axis-aligned tile `(a₁, a₂] × (b₁, b₂] ⊆ [1, N]^2`. -/
theorem sum_abs_coprimeCubicTileDivSet_sub_main_power_saving {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (a₁ a₂ b₁ b₂ N D : ℕ),
      a₁ ≤ a₂ → a₂ ≤ N → b₁ ≤ b₂ → b₂ ≤ N → 2 ≤ N → 1 ≤ D →
      (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d *
            (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ))|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C₀, θ, hC₀_pos, hθ_pos, hrect⟩ := sum_abs_coprimeCubicRectDivSet_sub_main_power_saving hδ0 hδ1
  refine ⟨4 * C₀, θ, by positivity, hθ_pos, fun a₁ a₂ b₁ b₂ N D ha haN hb hbN hN hD hD_le => ?_⟩
  have harea : ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) =
      (a₂ : ℝ) * (b₂ : ℝ) - (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) + (a₁ : ℝ) * (b₁ : ℝ) := by
    rw [Nat.cast_sub ha, Nat.cast_sub hb]; ring
  have hpt : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ))| ≤
      |((coprimeCubicRectDivSet a₂ b₂ d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * ((a₂ : ℝ) * (b₂ : ℝ))| +
      |((coprimeCubicRectDivSet a₁ b₂ d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * ((a₁ : ℝ) * (b₂ : ℝ))| +
      |((coprimeCubicRectDivSet a₂ b₁ d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * ((a₂ : ℝ) * (b₁ : ℝ))| +
      |((coprimeCubicRectDivSet a₁ b₁ d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * ((a₁ : ℝ) * (b₁ : ℝ))| := by
    intro d _
    rw [card_coprimeCubicTileDivSet_eq a₁ a₂ b₁ b₂ d ha hb, harea]
    set c := coprimeLatticeDensity 1 * typeIDensity d
    set x22 := ((coprimeCubicRectDivSet a₂ b₂ d).card : ℝ) - c * ((a₂ : ℝ) * (b₂ : ℝ))
    set x12 := ((coprimeCubicRectDivSet a₁ b₂ d).card : ℝ) - c * ((a₁ : ℝ) * (b₂ : ℝ))
    set x21 := ((coprimeCubicRectDivSet a₂ b₁ d).card : ℝ) - c * ((a₂ : ℝ) * (b₁ : ℝ))
    set x11 := ((coprimeCubicRectDivSet a₁ b₁ d).card : ℝ) - c * ((a₁ : ℝ) * (b₁ : ℝ))
    have heq : ((coprimeCubicRectDivSet a₂ b₂ d).card : ℝ) -
        ((coprimeCubicRectDivSet a₁ b₂ d).card : ℝ) -
        ((coprimeCubicRectDivSet a₂ b₁ d).card : ℝ) +
        ((coprimeCubicRectDivSet a₁ b₁ d).card : ℝ) -
        c * ((a₂ : ℝ) * (b₂ : ℝ) - (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) + (a₁ : ℝ) * (b₁ : ℝ)) =
        (x22 - x12) + (-x21 + x11) := by dsimp [x22, x12, x21, x11]; ring
    rw [heq]
    have h1 := abs_add_le (x22 - x12) (-x21 + x11)
    have h2 := abs_sub x22 x12
    have h3 := abs_add_le (-x21) x11
    rw [abs_neg] at h3
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have h22 := hrect a₂ b₂ N D haN hbN hN hD hD_le
  have h12 := hrect a₁ b₂ N D (le_trans ha haN) hbN hN hD hD_le
  have h21 := hrect a₂ b₁ N D haN (le_trans hb hbN) hN hD hD_le
  have h11 := hrect a₁ b₁ N D (le_trans ha haN) (le_trans hb hbN) hN hD hD_le
  linarith

/-- Inclusion-exclusion for `aTileWeight` over `primeSet Y`. -/
lemma sum_typeI_aTileWeight_eq_powerset
    {a₁ a₂ b₁ b₂ N Y d : ℕ} (haN : a₂ ≤ N) (hbN : b₂ ≤ N) (hcop : Nat.Coprime d (primorial Y)) :
    (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aTileWeight a₁ a₂ b₁ b₂ Y n) =
      ∑ S ∈ (primeSet Y).powerset,
        (-1 : ℝ) ^ S.card * ((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) := by
  have hfiber : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aTileWeight a₁ a₂ b₁ b₂ Y n) =
      (((siftedCubicTile a₁ a₂ b₁ b₂ Y).filter
        (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n))).card : ℝ) := by
    unfold aTileWeight
    rw [← Nat.cast_sum]
    congr 1
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (siftedCubicTile a₁ a₂ b₁ b₂ Y).filter
        (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)))
      (t := (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n))
      (f := fun p : ℕ × ℕ => p.1 ^ 3 + 2 * p.2 ^ 3)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [h1]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1; ext p; simp only [Finset.mem_filter]
    have hnf := Finset.mem_filter.mp hn
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hnf⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  rw [hfiber]
  have hfilt : (siftedCubicTile a₁ a₂ b₁ b₂ Y).filter
        (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)) =
      (coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d).filter
        (fun p => ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)) := by
    ext p
    simp only [siftedCubicTile, coprimeCubicTileDivSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hpcop⟩, hycop⟩, ⟨_, hdvd⟩⟩
      refine ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hpcop⟩, hdvd⟩, fun q hq hqdvd => ?_⟩
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hq_prim : q ∣ primorial Y := Finset.dvd_prod_of_mem id hq
      have h1 : q ∣ Nat.gcd (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y) := Nat.dvd_gcd hqdvd hq_prim
      rw [hycop.gcd_eq_one] at h1
      exact hq_pr.ne_one (Nat.eq_one_of_dvd_one h1)
    · rintro ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hpcop⟩, hdvd⟩, hno⟩
      have hycop : Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact ((Finset.mem_filter.mp hq).2.coprime_iff_not_dvd.mpr (hno q hq)).symm
      have hval1 : 1 ≤ p.1 ^ 3 + 2 * p.2 ^ 3 := by
        have : 1 ≤ p.1 ^ 3 := one_le_pow₀ (by omega); omega
      have hval2 : p.1 ^ 3 + 2 * p.2 ^ 3 ≤ 3 * N ^ 3 := by
        have h1 : p.1 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (le_trans ha2 haN) 3
        have h2 : p.2 ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (le_trans hb2 hbN) 3
        omega
      exact ⟨⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hpcop⟩, hycop⟩, ⟨⟨hval1, hval2⟩, hdvd⟩⟩
  rw [hfilt]
  set A := coprimeCubicTileDivSet a₁ a₂ b₁ b₂ d
  have hind : ∀ p ∈ A,
      (if ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) then (1 : ℝ) else 0) =
        ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) := by
    intro p _
    set D := (primeSet Y).filter (fun q => q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)
    have hsum_eq : ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) =
        ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card := by
      have hsub : D.powerset ⊆ (primeSet Y).powerset :=
        Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hSD : S ⊆ D := Finset.mem_powerset.mp hS
        have hSP : S ⊆ primeSet Y := fun q hq => (Finset.mem_filter.mp (hSD hq)).1
        have hdvd : (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 :=
          (prod_primes_dvd_iff (fun q hq => (Finset.mem_filter.mp (hSP hq)).2) _).mpr
            (fun q hq => (Finset.mem_filter.mp (hSD hq)).2)
        simp [hdvd]
      · intro S hSP hnotD
        have hSsub : S ⊆ primeSet Y := Finset.mem_powerset.mp hSP
        have hndvd : ¬ ((∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
          intro hdvd; apply hnotD; rw [Finset.mem_powerset]; intro q hq
          exact Finset.mem_filter.mpr ⟨hSsub hq,
            (prod_primes_dvd_iff (fun r hr => (Finset.mem_filter.mp (hSsub hr)).2) _).mp hdvd q hq⟩
        simp [hndvd]
    rw [hsum_eq]
    have hbinom : ∑ S ∈ D.powerset, (-1 : ℝ) ^ S.card = ((-1 : ℝ) + 1) ^ D.card := by
      have := Finset.prod_add (fun _ : ℕ => (-1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) D
      simp only [Finset.prod_const, one_pow, mul_one] at this; exact this.symm
    rw [hbinom, neg_add_cancel]
    by_cases hD : D = ∅
    · have hall : ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) := by
        intro q hq hdvd; have : q ∈ D := Finset.mem_filter.mpr ⟨hq, hdvd⟩
        rw [hD] at this; exact Finset.notMem_empty q this
      rw [hD, Finset.card_empty, pow_zero]; split_ifs; rfl
    · have hnot : ¬ (∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3)) := by
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hD
        intro hall; exact hall q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
      have hpos : D.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      simp only [hnot, ↓reduceIte, zero_pow hpos]
  calc ((A.filter (fun p => ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3))).card : ℝ)
      = ∑ p ∈ A, (if ∀ q ∈ primeSet Y, ¬ (q ∣ p.1 ^ 3 + 2 * p.2 ^ 3) then (1 : ℝ) else 0) := by
          rw [Finset.sum_boole, Finset.filter_congr_decidable]
    _ = ∑ p ∈ A, ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl hind
    _ = ∑ S ∈ (primeSet Y).powerset, ∑ p ∈ A,
          (-1 : ℝ) ^ S.card * (if (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3 then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * ((A.filter (fun p => (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_congr_decidable]
    _ = ∑ S ∈ (primeSet Y).powerset,
          (-1 : ℝ) ^ S.card * ((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ q ∈ S, q)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hset : A.filter (fun p => (∏ q ∈ S, q) ∣ p.1 ^ 3 + 2 * p.2 ^ 3) =
              coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ q ∈ S, q) := by
            ext p
            simp only [A, coprimeCubicTileDivSet, Finset.mem_filter]
            have hSP : S ⊆ primeSet Y := Finset.mem_powerset.mp hS
            have hS_dvd : (∏ q ∈ S, q) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S (primeSet Y) id hSP
            have hcopS : Nat.Coprime d (∏ q ∈ S, q) := hcop.coprime_dvd_right hS_dvd
            constructor
            · rintro ⟨⟨hcb, hd⟩, hS'⟩; exact ⟨hcb, hcopS.mul_dvd_of_dvd_of_dvd hd hS'⟩
            · rintro ⟨hcb, hmul⟩
              exact ⟨⟨hcb, dvd_trans (dvd_mul_right d _) hmul⟩, dvd_trans (dvd_mul_left _ d) hmul⟩
          rw [hset]

/-- **`primorial Y`-Sifted Tile Type I Asymptotic**:
    Uniformly over all tiles `(a₁, a₂] × (b₁, b₂] ⊆ [1, N]^2` and `D * primorial Y ≤ N^(2 - δ)`. -/
theorem sum_abs_typeI_aTileWeight_power_saving (Y : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (a₁ a₂ b₁ b₂ N D : ℕ),
      a₁ ≤ a₂ → a₂ ≤ N → b₁ ≤ b₂ → b₂ ≤ N → 2 ≤ N → 1 ≤ D →
      ((D * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aTileWeight a₁ a₂ b₁ b₂ Y n) -
          coprimeLatticeDensity 1 * (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ)) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * typeIDensity d|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C₀, θ, hC₀_pos, hθ_pos, hmain⟩ :=
    sum_abs_coprimeCubicTileDivSet_sub_main_power_saving hδ0 hδ1
  refine ⟨(2 : ℝ) ^ (primeSet Y).card * C₀, θ, by positivity, hθ_pos,
    fun a₁ a₂ b₁ b₂ N D ha haN hb hbN hN hD hD_le => ?_⟩
  set P := primeSet Y
  set D_big := D * primorial Y
  set area : ℝ := ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ)
  have hprim_pos : 1 ≤ primorial Y :=
    prod_primes_pos (fun p hp => (Finset.mem_filter.mp hp).2)
  have hD_big_pos : 1 ≤ D_big := Nat.mul_pos hD hprim_pos
  have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aTileWeight a₁ a₂ b₁ b₂ Y n) -
        coprimeLatticeDensity 1 * area * (∏ p ∈ P, (1 - typeIDensity p)) * typeIDensity d| ≤
      ∑ S ∈ P.powerset,
        |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * area| := by
    intro d hd
    have ⟨hd_Icc, _, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
    rw [sum_typeI_aTileWeight_eq_powerset haN hbN hd_cop]
    rw [← sum_powerset_neg_one_pow_mul_prod P typeIDensity, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2
    have hS_pos : 1 ≤ ∏ p ∈ S, p := prod_primes_pos hS_pr
    have hS_dvd : (∏ p ∈ S, p) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S P id hSP
    have hcopS : Nat.Coprime d (∏ p ∈ S, p) := hd_cop.coprime_dvd_right hS_dvd
    have hdens_mul : typeIDensity (d * ∏ p ∈ S, p) = typeIDensity d * ∏ p ∈ S, typeIDensity p := by
      rw [typeIDensity_mul_of_coprime (by omega) (by omega) hcopS, typeIDensity_prod_of_primes hS_pr]
    have hfac : (-1 : ℝ) ^ S.card * ((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
        coprimeLatticeDensity 1 * area * ((-1 : ℝ) ^ S.card * ∏ p ∈ S, typeIDensity p) *
          typeIDensity d =
        (-1 : ℝ) ^ S.card * (((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * area) := by
      rw [hdens_mul]; ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), aTileWeight a₁ a₂ b₁ b₂ Y n) -
            coprimeLatticeDensity 1 * area * (∏ p ∈ P, (1 - typeIDensity p)) * typeIDensity d|)
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
          ∑ S ∈ P.powerset,
            |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * area| :=
        Finset.sum_le_sum hterm
    _ = ∑ S ∈ P.powerset,
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
            |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
              coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * area| := Finset.sum_comm
    _ ≤ ∑ _S ∈ P.powerset, C₀ * (N : ℝ) ^ (2 - θ) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSP : S ⊆ P := Finset.mem_powerset.mp hS
        have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2
        have hS_sqf : Squarefree (∏ p ∈ S, p) := squarefree_prod_of_primes hS_pr
        have hS_pos : 1 ≤ ∏ p ∈ S, p := prod_primes_pos hS_pr
        have hS_dvd : (∏ p ∈ S, p) ∣ primorial Y := Finset.prod_dvd_prod_of_subset S P id hSP
        have hS_le : ∏ p ∈ S, p ≤ primorial Y := Nat.le_of_dvd hprim_pos hS_dvd
        set img := ((Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y))).image
          (fun d => d * ∏ p ∈ S, p)
        have hinj : ∀ d₁ ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
            ∀ d₂ ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
            d₁ * ∏ p ∈ S, p = d₂ * ∏ p ∈ S, p → d₁ = d₂ :=
          fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right hS_pos heq
        have hsub : img ⊆ (Finset.Icc 1 D_big).filter Squarefree := by
          intro m hm
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
          have ⟨hd_Icc, hd_sqf, hd_cop⟩ := Finset.mem_filter.mp hd
          have ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd_Icc
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hS_pos,
            Nat.mul_le_mul hdD hS_le⟩,
            (Nat.squarefree_mul (hd_cop.coprime_dvd_right hS_dvd)).mpr ⟨hd_sqf, hS_sqf⟩⟩
        calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
                |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ (d * ∏ p ∈ S, p)).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity (d * ∏ p ∈ S, p) * area|)
            = ∑ m ∈ img,
                |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * area| :=
              (Finset.sum_image (f := fun m =>
                |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * area|) hinj).symm
          _ ≤ ∑ m ∈ (Finset.Icc 1 D_big).filter Squarefree,
                |((coprimeCubicTileDivSet a₁ a₂ b₁ b₂ m).card : ℝ) -
                  coprimeLatticeDensity 1 * typeIDensity m * area| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
          _ ≤ C₀ * (N : ℝ) ^ (2 - θ) := hmain a₁ a₂ b₁ b₂ N D_big ha haN hb hbN hN hD_big_pos hD_le
    _ = (2 : ℝ) ^ P.card * C₀ * (N : ℝ) ^ (2 - θ) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

end

end HeathBrown2001
