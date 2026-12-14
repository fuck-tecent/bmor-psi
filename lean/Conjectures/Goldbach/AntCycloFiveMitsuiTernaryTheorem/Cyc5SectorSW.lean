import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5BoxTiling
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SectorSW1

/-!
# Sector Siegel-Walfisz from Hecke Grossencharakter Siegel-Walfisz (`Cyc5SectorSW`)

Completes the reduction `sector_sw_of_grossen_sw : GrossenSiegelWalfiszProp → SectorSiegelWalfiszProp`
using the smooth annulus evaluation from `Cyc5SectorSW1`, thin-sector / boundary-slab bounds
from `hecke_sector_lattice_count`, and an inner/outer smooth sandwich on the clipped interior
subsector.
-/

namespace Cyc5Mitsui

/-! ## Section 5: Thin-Sector and Boundary-Slab Bounds -/

/-- Elementary 3-factor Lipschitz inequality on `[0, 1]^3`. -/
lemma ssw_prod3_diff_le {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1) (hx3 : 0 ≤ x3) (hx3' : x3 ≤ 1)
    (hy1 : 0 ≤ y1) (hy1' : y1 ≤ 1) (hy2 : 0 ≤ y2) (hy2' : y2 ≤ 1) :
    |x1 * x2 * x3 - y1 * y2 * y3| ≤ |x1 - y1| + |x2 - y2| + |x3 - y3| := by
  have htele : x1 * x2 * x3 - y1 * y2 * y3 =
      (x1 - y1) * (x2 * x3) + y1 * (x2 - y2) * x3 + (y1 * y2) * (x3 - y3) := by ring
  rw [htele]
  have hx23 : 0 ≤ x2 * x3 ∧ x2 * x3 ≤ 1 := ⟨mul_nonneg hx2 hx3, by nlinarith⟩
  have hy1x3 : 0 ≤ y1 * x3 ∧ y1 * x3 ≤ 1 := ⟨mul_nonneg hy1 hx3, by nlinarith⟩
  have hy12 : 0 ≤ y1 * y2 ∧ y1 * y2 ≤ 1 := ⟨mul_nonneg hy1 hy2, by nlinarith⟩
  calc |(x1 - y1) * (x2 * x3) + y1 * (x2 - y2) * x3 + (y1 * y2) * (x3 - y3)|
      ≤ |(x1 - y1) * (x2 * x3) + y1 * (x2 - y2) * x3| + |(y1 * y2) * (x3 - y3)| := abs_add_le _ _
    _ ≤ |(x1 - y1) * (x2 * x3)| + |y1 * (x2 - y2) * x3| + |(y1 * y2) * (x3 - y3)| := by
        gcongr; exact abs_add_le _ _
    _ = |x1 - y1| * (x2 * x3) + |x2 - y2| * (y1 * x3) + |x3 - y3| * (y1 * y2) := by
        rw [abs_mul, abs_of_nonneg hx23.1,
          show y1 * (x2 - y2) * x3 = (x2 - y2) * (y1 * x3) by ring,
          abs_mul, abs_of_nonneg hy1x3.1,
          show (y1 * y2) * (x3 - y3) = (x3 - y3) * (y1 * y2) by ring,
          abs_mul, abs_of_nonneg hy12.1]
    _ ≤ |x1 - y1| * 1 + |x2 - y2| * 1 + |x3 - y3| * 1 := by
        gcongr <;> [exact hx23.2; exact hy1x3.2; exact hy12.2]
    _ = |x1 - y1| + |x2 - y2| + |x3 - y3| := by ring

/-- Upper bound on the `cLambda`-sum over any sector whose normalized width in at least one
coordinate is `≤ W`. -/
lemma ssw_slab_cLambda_sum_le {C_sec : ℝ}
    (hsec : ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
      0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
      0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
      0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
      0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
      |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| ≤ C_sec * N2 ^ (3 / 4 : ℝ))
    (hCsec : 0 ≤ C_sec)
    {X N1 N2 v1 v2 th1a th1b th2a th2b W : ℝ}
    (hX : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1ab : th1a ≤ th1b) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2ab : th2a ≤ th2b) (h2b : th2b ≤ 2 * Real.pi)
    (hW : (v2 - v1) / (2 * Real.log phi) ≤ W ∨
          (th1b - th1a) / (2 * Real.pi / 10) ≤ W ∨
          (th2b - th2a) / (2 * Real.pi) ≤ W)
    (P : Cyc5 → Prop) [DecidablePred P] :
    ∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P, cLambda x ≤
      (cyc5Rho * W * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X := by
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hMle : ((⌊max N2 0⌋₊ : ℕ) : ℝ) ≤ X := by
    rw [max_eq_left (by linarith)]
    exact le_trans (Nat.floor_le (by linarith)) hN2
  have hsum_le : ∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P, cLambda x ≤
      ((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) * Real.log X := by
    calc ∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P, cLambda x
        ≤ ∑ x ∈ cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b, cLambda x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => cLambda_nonneg x)
      _ ≤ ∑ _x ∈ cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b, Real.log X := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx_ball : x ∈ cPrimaryBall ⌊max N2 0⌋₊ := by
            unfold cPrimarySector at hx
            exact (Finset.mem_filter.mp hx).1
          exact ssw_cLambda_le_log hMle hx_ball
      _ = ((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) * Real.log X := by
          simp [nsmul_eq_mul]
  have hcnt := hsec N1 N2 v1 v2 th1a th1b th2a th2b (by linarith) hN12 (by linarith)
    hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b
  have hcard_le : ((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) ≤
      heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b + C_sec * N2 ^ (3 / 4 : ℝ) := by
    linarith [(abs_le.mp hcnt).2]
  have hvol_le : heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b ≤ cyc5Rho * W * X := by
    unfold heckeSectorVol
    set wv := (v2 - v1) / (2 * Real.log phi)
    set w1 := (th1b - th1a) / (2 * Real.pi / 10)
    set w2 := (th2b - th2a) / (2 * Real.pi)
    have hwv0 : 0 ≤ wv := div_nonneg (sub_nonneg.mpr hv12) ssw_two_log_phi_pos.le
    have hwv1 : wv ≤ 1 := (div_le_one ssw_two_log_phi_pos).mpr (by linarith)
    have hw10 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr h1ab) ssw_two_pi_div_ten_pos.le
    have hw11 : w1 ≤ 1 := (div_le_one ssw_two_pi_div_ten_pos).mpr (by linarith)
    have hw20 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr h2ab) ssw_two_pi_pos.le
    have hw21 : w2 ≤ 1 := (div_le_one ssw_two_pi_pos).mpr (by linarith)
    have hprod : wv * w1 * w2 ≤ W := by
      rcases hW with hvW | h1W | h2W
      · calc wv * w1 * w2 ≤ W * 1 * 1 :=
            mul_le_mul (mul_le_mul hvW hw11 hw10 (le_trans hwv0 hvW)) hw21 hw20 (by linarith)
          _ = W := by ring
      · calc wv * w1 * w2 ≤ 1 * W * 1 :=
            mul_le_mul (mul_le_mul hwv1 h1W hw10 zero_le_one) hw21 hw20 (by linarith)
          _ = W := by ring
      · calc wv * w1 * w2 ≤ 1 * 1 * W :=
            mul_le_mul (mul_le_mul hwv1 hw11 hw10 zero_le_one) h2W hw20 (by norm_num)
          _ = W := by ring
    have hNdiff : N2 - N1 ≤ X := by linarith
    have hrho := cyc5Rho_pos.le
    calc cyc5Rho * (N2 - N1) * wv * w1 * w2
        = cyc5Rho * (wv * w1 * w2) * (N2 - N1) := by ring
      _ ≤ cyc5Rho * W * X := by
          have hWnn : 0 ≤ W := le_trans (mul_nonneg (mul_nonneg hwv0 hw10) hw20) hprod
          exact mul_le_mul (mul_le_mul_of_nonneg_left hprod hrho) hNdiff
            (sub_nonneg.mpr hN12) (mul_nonneg hrho hWnn)
  have hN2pow : N2 ^ (3 / 4 : ℝ) ≤ X ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hN2 (by norm_num)
  calc ∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P, cLambda x
      ≤ ((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) * Real.log X := hsum_le
    _ ≤ (cyc5Rho * W * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X := by
        apply mul_le_mul_of_nonneg_right _ hlogX
        nlinarith

/-- Decompose the difference between a sector and its clipped interior subsector into 6 boundary
slabs of normalized width `≤ 2 * delta`. -/
lemma ssw_clip_diff_cLambda_le {C_sec : ℝ}
    (hsec : ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
      0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
      0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
      0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
      0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
      |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| ≤ C_sec * N2 ^ (3 / 4 : ℝ))
    (hCsec : 0 ≤ C_sec)
    {X N1 N2 v1 v2 th1a th1b th2a th2b v1' v2' th1a' th1b' th2a' th2b' δ : ℝ}
    (hX : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hv1 : 0 ≤ v1) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2b : th2b ≤ 2 * Real.pi)
    (hv_in : v1 ≤ v1' ∧ v1' ≤ v2' ∧ v2' ≤ v2)
    (h1_in : th1a ≤ th1a' ∧ th1a' ≤ th1b' ∧ th1b' ≤ th1b)
    (h2_in : th2a ≤ th2a' ∧ th2a' ≤ th2b' ∧ th2b' ≤ th2b)
    (hvw : (v1' - v1) / (2 * Real.log phi) ≤ 2 * δ ∧ (v2 - v2') / (2 * Real.log phi) ≤ 2 * δ)
    (h1w : (th1a' - th1a) / (2 * Real.pi / 10) ≤ 2 * δ ∧ (th1b - th1b') / (2 * Real.pi / 10) ≤ 2 * δ)
    (h2w : (th2a' - th2a) / (2 * Real.pi) ≤ 2 * δ ∧ (th2b - th2b') / (2 * Real.pi) ≤ 2 * δ)
    (P : Cyc5 → Prop) [DecidablePred P] :
    (∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P, cLambda x) -
    (∑ x ∈ (cPrimarySector N1 N2 v1' v2' th1a' th1b' th2a' th2b').filter P, cLambda x) ≤
      6 * (cyc5Rho * (2 * δ) * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X := by
  classical
  set S_big := (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter P
  set S_in := (cPrimarySector N1 N2 v1' v2' th1a' th1b' th2a' th2b').filter P
  have hsub : S_in ⊆ S_big := by
    intro x hx
    simp only [S_in, S_big, cPrimarySector, Finset.mem_filter] at hx ⊢
    refine ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hx.2⟩ <;> linarith
  have hdiff_eq : (∑ x ∈ S_big, cLambda x) - (∑ x ∈ S_in, cLambda x) =
      ∑ x ∈ S_big \ S_in, cLambda x := by
    rw [← Finset.sum_sdiff hsub]; ring
  rw [hdiff_eq]
  set B1 := (cPrimarySector N1 N2 v1 v1' th1a th1b th2a th2b).filter P
  set B2 := (cPrimarySector N1 N2 v2' v2 th1a th1b th2a th2b).filter P
  set B3 := (cPrimarySector N1 N2 v1 v2 th1a th1a' th2a th2b).filter P
  set B4 := (cPrimarySector N1 N2 v1 v2 th1b' th1b th2a th2b).filter P
  set B5 := (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2a').filter P
  set B6 := (cPrimarySector N1 N2 v1 v2 th1a th1b th2b' th2b).filter P
  have hcov : S_big \ S_in ⊆ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6 := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨hxb, hxni⟩ := hx
    simp only [S_big, cPrimarySector, Finset.mem_filter] at hxb
    obtain ⟨⟨hball, hN1x, hN2x, hv1x, hv2x, h1ax, h1bx, h2ax, h2bx⟩, hPx⟩ := hxb
    simp only [Finset.mem_union, B1, B2, B3, B4, B5, B6, cPrimarySector, Finset.mem_filter]
    by_cases c1 : heckeV x < v1'
    · left; left; left; left; left
      exact ⟨⟨hball, hN1x, hN2x, hv1x, c1, h1ax, h1bx, h2ax, h2bx⟩, hPx⟩
    by_cases c2 : v2' ≤ heckeV x
    · left; left; left; left; right
      exact ⟨⟨hball, hN1x, hN2x, c2, hv2x, h1ax, h1bx, h2ax, h2bx⟩, hPx⟩
    by_cases c3 : heckeTh1 x < th1a'
    · left; left; left; right
      exact ⟨⟨hball, hN1x, hN2x, hv1x, hv2x, h1ax, c3, h2ax, h2bx⟩, hPx⟩
    by_cases c4 : th1b' ≤ heckeTh1 x
    · left; left; right
      exact ⟨⟨hball, hN1x, hN2x, hv1x, hv2x, c4, h1bx, h2ax, h2bx⟩, hPx⟩
    by_cases c5 : heckeTh2 x < th2a'
    · left; right
      exact ⟨⟨hball, hN1x, hN2x, hv1x, hv2x, h1ax, h1bx, h2ax, c5⟩, hPx⟩
    by_cases c6 : th2b' ≤ heckeTh2 x
    · right
      exact ⟨⟨hball, hN1x, hN2x, hv1x, hv2x, h1ax, h1bx, c6, h2bx⟩, hPx⟩
    exfalso
    apply hxni
    simp only [S_in, cPrimarySector, Finset.mem_filter]
    exact ⟨⟨hball, hN1x, hN2x, not_lt.mp c1, not_le.mp c2, not_lt.mp c3,
      not_le.mp c4, not_lt.mp c5, not_le.mp c6⟩, hPx⟩
  have hsum_union : ∀ (U V : Finset Cyc5),
      ∑ x ∈ U ∪ V, cLambda x ≤ (∑ x ∈ U, cLambda x) + (∑ x ∈ V, cLambda x) := by
    intro U V
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg (s := U ∩ V) fun x _ => cLambda_nonneg x]
  have h1le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 hv1 hv_in.1 (by linarith)
    h1a (by linarith) h1b h2a (by linarith) h2b (Or.inl hvw.1) P
  have h2le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 (by linarith) hv_in.2.2 hv2
    h1a (by linarith) h1b h2a (by linarith) h2b (Or.inl hvw.2) P
  have h3le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 hv1 (by linarith) hv2
    h1a h1_in.1 (by linarith) h2a (by linarith) h2b (Or.inr (Or.inl h1w.1)) P
  have h4le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 hv1 (by linarith) hv2
    (by linarith) h1_in.2.2 h1b h2a (by linarith) h2b (Or.inr (Or.inl h1w.2)) P
  have h5le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 hv1 (by linarith) hv2
    h1a (by linarith) h1b h2a h2_in.1 (by linarith) (Or.inr (Or.inr h2w.1)) P
  have h6le := ssw_slab_cLambda_sum_le hsec hCsec hX hN1 hN12 hN2 hv1 (by linarith) hv2
    h1a (by linarith) h1b (by linarith) h2_in.2.2 h2b (Or.inr (Or.inr h2w.2)) P
  have hsub_sum : ∑ x ∈ S_big \ S_in, cLambda x ≤
      ∑ x ∈ ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6, cLambda x :=
    Finset.sum_le_sum_of_subset_of_nonneg hcov (fun x _ _ => cLambda_nonneg x)
  have hu1 := hsum_union ((((B1 ∪ B2) ∪ B3) ∪ B4) ∪ B5) B6
  have hu2 := hsum_union (((B1 ∪ B2) ∪ B3) ∪ B4) B5
  have hu3 := hsum_union ((B1 ∪ B2) ∪ B3) B4
  have hu4 := hsum_union (B1 ∪ B2) B3
  have hu5 := hsum_union B1 B2
  linarith

/-! ## Section 6: Modular Helpers and Main Theorem `sector_sw_of_grossen_sw` -/

open scoped Classical in
/-- Subtracting two ball Grossencharakter bounds yields an annulus Grossencharakter bound,
polymorphic over the `Decidable` instance on the principal-character condition. -/
lemma ssw_annulus_of_ball_gsw {q : ℕ} {χ : hecke_Char q} {m k1 k2 : ℤ} {N1 N2 E : ℝ}
    {d1 d2 d3 : Decidable (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)}
    (hN12 : N1 ≤ N2)
    (h2 : ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
      (@ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d1 (N2 : ℂ) 0)‖ ≤ E)
    (h1 : ‖(∑ x ∈ cPrimaryBall ⌊N1⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
      (@ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d2 (N1 : ℂ) 0)‖ ≤ E) :
    ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
        (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
      (@ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d3 ((N2 - N1 : ℝ) : ℂ) 0)‖ ≤ 2 * E := by
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  obtain rfl : d1 = d3 := Subsingleton.elim _ _
  set S2 : ℂ := ∑ x ∈ cPrimaryBall ⌊N2⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x
  set S1 : ℂ := ∑ x ∈ cPrimaryBall ⌊N1⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x
  set M2 : ℂ := @ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d1 (N2 : ℂ) 0
  set M1 : ℂ := @ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d1 (N1 : ℂ) 0
  have hsdiff : ∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
        (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x = S2 - S1 :=
    eq_sub_of_add_eq (Finset.sum_sdiff (ssw_ball_subset_ball hN12))
  have hite : @ite ℂ (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) d1 ((N2 - N1 : ℝ) : ℂ) 0 = M2 - M1 := by
    dsimp [M2, M1]
    cases d1 with
    | isFalse h => simp [h]
    | isTrue h => simp [h]
  rw [hsdiff, hite, show (S2 - S1) - (M2 - M1) = (S2 - M2) - (S1 - M1) by ring]
  calc ‖(S2 - M2) - (S1 - M1)‖ ≤ ‖S2 - M2‖ + ‖S1 - M1‖ := norm_sub_le _ _
    _ ≤ E + E := add_le_add h2 h1
    _ = 2 * E := by ring

/-- Inner/outer smooth weight sandwich for a clipped interior subsector. -/
lemma ssw_nonthin_sandwich {N1 N2 av' bv' a1' b1' a2' b2' δ : ℝ}
    (hN1 : 0 ≤ N1) (hN12 : N1 ≤ N2) (hδ : 0 < δ)
    (hav'_ge : 2 * δ ≤ av') (hbv'_le : bv' ≤ 1 - 2 * δ) (hav'_gap : av' + 2 * δ ≤ bv')
    (ha1'_ge : 2 * δ ≤ a1') (hb1'_le : b1' ≤ 1 - 2 * δ) (ha1'_gap : a1' + 2 * δ ≤ b1')
    (ha2'_ge : 2 * δ ≤ a2') (hb2'_le : b2' ≤ 1 - 2 * δ) (ha2'_gap : a2' + 2 * δ ≤ b2')
    (P : Cyc5 → Prop) [DecidablePred P] :
    (∑ x ∈ (cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊).filter P,
        cLambda x * ssw_weight (av' + δ) (bv' - δ) (a1' + δ) (b1' - δ) (a2' + δ) (b2' - δ) δ x) ≤
      (∑ x ∈ (cPrimarySector N1 N2 (av' * (2 * Real.log phi)) (bv' * (2 * Real.log phi))
        (a1' * (2 * Real.pi / 10)) (b1' * (2 * Real.pi / 10))
        (a2' * (2 * Real.pi)) (b2' * (2 * Real.pi))).filter P, cLambda x) ∧
    (∑ x ∈ (cPrimarySector N1 N2 (av' * (2 * Real.log phi)) (bv' * (2 * Real.log phi))
        (a1' * (2 * Real.pi / 10)) (b1' * (2 * Real.pi / 10))
        (a2' * (2 * Real.pi)) (b2' * (2 * Real.pi))).filter P, cLambda x) ≤
      (∑ x ∈ (cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊).filter P,
        cLambda x * ssw_weight av' bv' a1' b1' a2' b2' δ x) := by
  set v1' := av' * (2 * Real.log phi)
  set v2' := bv' * (2 * Real.log phi)
  set th1a' := a1' * (2 * Real.pi / 10)
  set th1b' := b1' * (2 * Real.pi / 10)
  set th2a' := a2' * (2 * Real.pi)
  set th2b' := b2' * (2 * Real.pi)
  set AnnF := (cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊).filter P
  set SecInF := (cPrimarySector N1 N2 v1' v2' th1a' th1b' th2a' th2b').filter P
  have hSecIn_sub_AnnF : SecInF ⊆ AnnF := by
    intro x hx
    simp only [SecInF, AnnF, cPrimarySector, Finset.mem_filter] at hx ⊢
    refine ⟨(ssw_mem_annulus hN1 hN12).mpr
      ⟨(mem_cPrimaryBall.mp hx.1.1).1, hx.1.2.1, hx.1.2.2.1⟩, hx.2⟩
  constructor
  · -- Inner sandwich: ∑_{AnnF} cLambda * W_in ≤ ∑_{SecInF} cLambda
    rw [← Finset.sum_sdiff hSecIn_sub_AnnF]
    have hzero_out : ∑ x ∈ AnnF \ SecInF, cLambda x *
          ssw_weight (av' + δ) (bv' - δ) (a1' + δ) (b1' - δ) (a2' + δ) (b2' - δ) δ x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_sdiff] at hx
      obtain ⟨hxAnn, hxNot⟩ := hx
      have hxAnn' := Finset.mem_filter.mp hxAnn
      have hxMem := (ssw_mem_annulus hN1 hN12).mp hxAnn'.1
      have huv := ssw_uV_bounds hxMem.1
      have hu1 := ssw_u1_bounds hxMem.1
      have hu2 := ssw_u2_bounds (x := x)
      have hw0 : ssw_weight (av' + δ) (bv' - δ) (a1' + δ) (b1' - δ) (a2' + δ) (b2' - δ) δ x = 0 := by
        unfold ssw_weight
        rw [sm_bump_eq_bump0_unit (by linarith) hδ (by linarith) (by linarith) huv.1 huv.2.le,
            sm_bump_eq_bump0_unit (by linarith) hδ (by linarith) (by linarith) hu1.1 hu1.2.le,
            sm_bump_eq_bump0_unit (by linarith) hδ (by linarith) (by linarith) hu2.1 hu2.2.le]
        by_cases hv_ok : v1' ≤ heckeV x ∧ heckeV x < v2'
        · by_cases h1_ok : th1a' ≤ heckeTh1 x ∧ heckeTh1 x < th1b'
          · by_cases h2_ok : th2a' ≤ heckeTh2 x ∧ heckeTh2 x < th2b'
            · exfalso
              apply hxNot
              simp only [SecInF, cPrimarySector, Finset.mem_filter]
              refine ⟨⟨?_, hxMem.2.1, hxMem.2.2, hv_ok.1, hv_ok.2,
                h1_ok.1, h1_ok.2, h2_ok.1, h2_ok.2⟩, hxAnn'.2⟩
              rw [max_eq_left (by linarith)]
              exact (Finset.mem_sdiff.mp hxAnn'.1).1
            · rcases not_and_or.mp h2_ok with hlo | hhi
              · have hlt : ssw_u2 x ≤ a2' := ((div_lt_iff₀ ssw_two_pi_pos).mpr (not_le.mp hlo)).le
                rw [sm_bump0_eq_zero_left (a := a2' + δ) (b := b2' - δ) (by linarith) hδ (by linarith),
                  mul_zero]
              · have hge : b2' ≤ ssw_u2 x := (le_div_iff₀ ssw_two_pi_pos).mpr (not_lt.mp hhi)
                rw [sm_bump0_eq_zero_right (a := a2' + δ) (b := b2' - δ) (by linarith) hδ (by linarith),
                  mul_zero]
          · rcases not_and_or.mp h1_ok with hlo | hhi
            · have hlt : ssw_u1 x ≤ a1' :=
                ((div_lt_iff₀ ssw_two_pi_div_ten_pos).mpr (not_le.mp hlo)).le
              rw [sm_bump0_eq_zero_left (a := a1' + δ) (b := b1' - δ) (by linarith) hδ (by linarith),
                mul_zero, zero_mul]
            · have hge : b1' ≤ ssw_u1 x :=
                (le_div_iff₀ ssw_two_pi_div_ten_pos).mpr (not_lt.mp hhi)
              rw [sm_bump0_eq_zero_right (a := a1' + δ) (b := b1' - δ) (by linarith) hδ (by linarith),
                mul_zero, zero_mul]
        · rcases not_and_or.mp hv_ok with hlo | hhi
          · have hlt : ssw_uV x ≤ av' :=
              ((div_lt_iff₀ ssw_two_log_phi_pos).mpr (not_le.mp hlo)).le
            rw [sm_bump0_eq_zero_left (by linarith) hδ (by linarith), zero_mul, zero_mul]
          · have hge : bv' ≤ ssw_uV x :=
              (le_div_iff₀ ssw_two_log_phi_pos).mpr (not_lt.mp hhi)
            rw [sm_bump0_eq_zero_right (by linarith) hδ (by linarith), zero_mul, zero_mul]
      rw [hw0, mul_zero]
    rw [hzero_out, zero_add]
    refine Finset.sum_le_sum fun x _ => ?_
    calc cLambda x * ssw_weight (av' + δ) (bv' - δ) (a1' + δ) (b1' - δ) (a2' + δ) (b2' - δ) δ x
        ≤ cLambda x * 1 := mul_le_mul_of_nonneg_left
          (ssw_weight_le_one hδ (by linarith) (by linarith) x) (cLambda_nonneg x)
      _ = cLambda x := mul_one _
  · -- Outer sandwich: ∑_{SecInF} cLambda ≤ ∑_{AnnF} cLambda * W_out
    have h1 : ∑ x ∈ SecInF, cLambda x =
        ∑ x ∈ SecInF, cLambda x * ssw_weight av' bv' a1' b1' a2' b2' δ x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [SecInF, cPrimarySector, Finset.mem_filter] at hx
      obtain ⟨⟨_, _, _, hv1x, hv2x, h1ax, h1bx, h2ax, h2bx⟩, _⟩ := hx
      have h_uv1 : av' ≤ ssw_uV x := (le_div_iff₀ ssw_two_log_phi_pos).mpr hv1x
      have h_uv2 : ssw_uV x ≤ bv' := ((div_lt_iff₀ ssw_two_log_phi_pos).mpr hv2x).le
      have h_u11 : a1' ≤ ssw_u1 x := (le_div_iff₀ ssw_two_pi_div_ten_pos).mpr h1ax
      have h_u12 : ssw_u1 x ≤ b1' := ((div_lt_iff₀ ssw_two_pi_div_ten_pos).mpr h1bx).le
      have h_u21 : a2' ≤ ssw_u2 x := (le_div_iff₀ ssw_two_pi_pos).mpr h2ax
      have h_u22 : ssw_u2 x ≤ b2' := ((div_lt_iff₀ ssw_two_pi_pos).mpr h2bx).le
      have hw1 : ssw_weight av' bv' a1' b1' a2' b2' δ x = 1 := by
        unfold ssw_weight
        rw [sm_bump_eq_one (by linarith) hδ (by linarith) 0 (by simpa using h_uv1)
              (by simpa using h_uv2),
            sm_bump_eq_one (by linarith) hδ (by linarith) 0 (by simpa using h_u11)
              (by simpa using h_u12),
            sm_bump_eq_one (by linarith) hδ (by linarith) 0 (by simpa using h_u21)
              (by simpa using h_u22)]
        ring
      rw [hw1, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSecIn_sub_AnnF fun x _ _ =>
      mul_nonneg (cLambda_nonneg x)
        (ssw_weight_nonneg hδ (by linarith) (by linarith) (by linarith) x)

/-- Volume comparison between outer/inner smoothed clipped boxes and the original box. -/
lemma ssw_nonthin_main_diff {X N1 N2 av bv a1 b1 a2 b2 δ φq : ℝ} {A : ℕ}
    (hX : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hδ : 0 < δ) (hδ_le_logA : δ ≤ 1 / (Real.log X) ^ A)
    (hφq_ge1 : 1 ≤ φq)
    (hav0 : 0 ≤ av) (havb : av ≤ bv) (hbv1 : bv ≤ 1)
    (ha10 : 0 ≤ a1) (ha1b : a1 ≤ b1) (hb11 : b1 ≤ 1)
    (ha20 : 0 ≤ a2) (_ha2b : a2 ≤ b2) (hb21 : b2 ≤ 1)
    (hav'_ge : 2 * δ ≤ max av (2 * δ)) (hbv'_le : min bv (1 - 2 * δ) ≤ 1 - 2 * δ)
    (hav'_gap : max av (2 * δ) + 2 * δ ≤ min bv (1 - 2 * δ))
    (ha1'_ge : 2 * δ ≤ max a1 (2 * δ)) (hb1'_le : min b1 (1 - 2 * δ) ≤ 1 - 2 * δ)
    (ha1'_gap : max a1 (2 * δ) + 2 * δ ≤ min b1 (1 - 2 * δ))
    (ha2'_ge : 2 * δ ≤ max a2 (2 * δ)) (hb2'_le : min b2 (1 - 2 * δ) ≤ 1 - 2 * δ)
    (ha2'_gap : max a2 (2 * δ) + 2 * δ ≤ min b2 (1 - 2 * δ)) :
    |(min bv (1 - 2 * δ) - max av (2 * δ) + δ) *
      (min b1 (1 - 2 * δ) - max a1 (2 * δ) + δ) *
      (min b2 (1 - 2 * δ) - max a2 (2 * δ) + δ) * (N2 - N1) / φq -
      (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / φq| ≤
      15 * X / (Real.log X) ^ A ∧
    |((min bv (1 - 2 * δ) - δ) - (max av (2 * δ) + δ) + δ) *
      ((min b1 (1 - 2 * δ) - δ) - (max a1 (2 * δ) + δ) + δ) *
      ((min b2 (1 - 2 * δ) - δ) - (max a2 (2 * δ) + δ) + δ) * (N2 - N1) / φq -
      (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / φq| ≤
      15 * X / (Real.log X) ^ A := by
  set av' := max av (2 * δ)
  set bv' := min bv (1 - 2 * δ)
  set a1' := max a1 (2 * δ)
  set b1' := min b1 (1 - 2 * δ)
  set a2' := max a2 (2 * δ)
  set b2' := min b2 (1 - 2 * δ)
  have hdiff_coord : ∀ (a b : ℝ), 0 ≤ a → b ≤ 1 →
      |(min b (1 - 2 * δ) - max a (2 * δ) + δ) - (b - a)| ≤ 5 * δ ∧
      |(min b (1 - 2 * δ) - max a (2 * δ) - δ) - (b - a)| ≤ 5 * δ := by
    intro a b ha hb
    have h1 : 0 ≤ max a (2 * δ) - a ∧ max a (2 * δ) - a ≤ 2 * δ :=
      ⟨sub_nonneg.mpr (le_max_left _ _), sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩
    have h2 : 0 ≤ b - min b (1 - 2 * δ) ∧ b - min b (1 - 2 * δ) ≤ 2 * δ :=
      ⟨sub_nonneg.mpr (min_le_left _ _),
        by rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; exact le_min (by linarith) (by linarith)⟩
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hdv := hdiff_coord av bv hav0 hbv1
  have hd1 := hdiff_coord a1 b1 ha10 hb11
  have hd2 := hdiff_coord a2 b2 ha20 hb21
  have hout_vol : |(bv' - av' + δ) * (b1' - a1' + δ) * (b2' - a2' + δ) -
      (bv - av) * (b1 - a1) * (b2 - a2)| ≤ 15 * δ := by
    have h := ssw_prod3_diff_le (x1 := bv' - av' + δ) (x2 := b1' - a1' + δ) (x3 := b2' - a2' + δ)
      (y1 := bv - av) (y2 := b1 - a1) (y3 := b2 - a2)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [hdv.1, hd1.1, hd2.1]
  have hin_vol : |(bv' - av' - δ) * (b1' - a1' - δ) * (b2' - a2' - δ) -
      (bv - av) * (b1 - a1) * (b2 - a2)| ≤ 15 * δ := by
    have h := ssw_prod3_diff_le (x1 := bv' - av' - δ) (x2 := b1' - a1' - δ) (x3 := b2' - a2' - δ)
      (y1 := bv - av) (y2 := b1 - a1) (y3 := b2 - a2)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [hdv.2, hd1.2, hd2.2]
  have hφq_pos : 0 < φq := by linarith
  have hfac_le : (N2 - N1) / φq ≤ X := by
    calc (N2 - N1) / φq
        ≤ (N2 - N1) / 1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hN12) zero_lt_one hφq_ge1
      _ = N2 - N1 := div_one _
      _ ≤ X := by linarith
  constructor
  · rw [show (bv' - av' + δ) * (b1' - a1' + δ) * (b2' - a2' + δ) * (N2 - N1) / φq -
        (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / φq =
        ((bv' - av' + δ) * (b1' - a1' + δ) * (b2' - a2' + δ) -
          (bv - av) * (b1 - a1) * (b2 - a2)) * ((N2 - N1) / φq) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN12) hφq_pos.le)]
    calc _ ≤ (15 * δ) * X := mul_le_mul hout_vol hfac_le
          (div_nonneg (sub_nonneg.mpr hN12) hφq_pos.le) (by positivity)
      _ = 15 * X * δ := by ring
      _ ≤ 15 * X * (1 / (Real.log X) ^ A) := mul_le_mul_of_nonneg_left hδ_le_logA (by positivity)
      _ = 15 * X / (Real.log X) ^ A := by ring
  · have hsimp : ((bv' - δ) - (av' + δ) + δ) * ((b1' - δ) - (a1' + δ) + δ) *
          ((b2' - δ) - (a2' + δ) + δ) =
        (bv' - av' - δ) * (b1' - a1' - δ) * (b2' - a2' - δ) := by ring
    rw [hsimp, show (bv' - av' - δ) * (b1' - a1' - δ) * (b2' - a2' - δ) * (N2 - N1) / φq -
        (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / φq =
        ((bv' - av' - δ) * (b1' - a1' - δ) * (b2' - a2' - δ) -
          (bv - av) * (b1 - a1) * (b2 - a2)) * ((N2 - N1) / φq) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN12) hφq_pos.le)]
    calc _ ≤ (15 * δ) * X := mul_le_mul hin_vol hfac_le
          (div_nonneg (sub_nonneg.mpr hN12) hφq_pos.le) (by positivity)
      _ = 15 * X * δ := by ring
      _ ≤ 15 * X * (1 / (Real.log X) ^ A) := mul_le_mul_of_nonneg_left hδ_le_logA (by positivity)
      _ = 15 * X / (Real.log X) ^ A := by ring

open scoped Classical in
/-- Thin-sector case of `sector_sw_of_grossen_sw`. -/
lemma ssw_thin_sector_bound {C_sec C_qtr : ℝ}
    (hCsec : 0 < C_sec)
    (hsec : ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
      0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
      0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
      0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
      0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
      |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| ≤ C_sec * N2 ^ (3 / 4 : ℝ))
    {A q : ℕ} {r : Cyc5} {X N1 N2 v1 v2 th1a th1b th2a th2b δ : ℝ}
    (hq : 1 ≤ q) (hX1 : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1ab : th1a ≤ th1b) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2ab : th2a ≤ th2b) (h2b : th2b ≤ 2 * Real.pi)
    (hδ_pos : 0 < δ)
    (hδ_log : δ * Real.log X ≤ 1 / (Real.log X) ^ A)
    (hδ_le_logA : δ ≤ 1 / (Real.log X) ^ A)
    (hX34_log : X ^ (3 / 4 : ℝ) * Real.log X ≤ C_qtr * X / (Real.log X) ^ A)
    (hthin : v2 / (2 * Real.log phi) - v1 / (2 * Real.log phi) ≤ 6 * δ ∨
      th1b / (2 * Real.pi / 10) - th1a / (2 * Real.pi / 10) ≤ 6 * δ ∨
      th2b / (2 * Real.pi) - th2a / (2 * Real.pi) ≤ 6 * δ) :
    |(∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
          (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
          (cyc5Rho * (cTotientNat q : ℝ))| ≤
      (6 * cyc5Rho + C_sec * C_qtr + 6) * X / (Real.log X) ^ A := by
  have hrho_pos : 0 < cyc5Rho := cyc5Rho_pos
  have hφq_ge1 : (1 : ℝ) ≤ (cTotientNat q : ℝ) := by exact_mod_cast sw_cTotientNat_pos hq
  have hφq_pos : (0 : ℝ) < (cTotientNat q : ℝ) := by linarith
  set av := v1 / (2 * Real.log phi)
  set bv := v2 / (2 * Real.log phi)
  set a1 := th1a / (2 * Real.pi / 10)
  set b1 := th1b / (2 * Real.pi / 10)
  set a2 := th2a / (2 * Real.pi)
  set b2 := th2b / (2 * Real.pi)
  have hav0 : 0 ≤ av := div_nonneg hv1 ssw_two_log_phi_pos.le
  have havb : av ≤ bv := div_le_div_of_nonneg_right hv12 ssw_two_log_phi_pos.le
  have hbv1 : bv ≤ 1 := (div_le_one ssw_two_log_phi_pos).mpr hv2
  have ha10 : 0 ≤ a1 := div_nonneg h1a ssw_two_pi_div_ten_pos.le
  have ha1b : a1 ≤ b1 := div_le_div_of_nonneg_right h1ab ssw_two_pi_div_ten_pos.le
  have hb11 : b1 ≤ 1 := (div_le_one ssw_two_pi_div_ten_pos).mpr h1b
  have ha20 : 0 ≤ a2 := div_nonneg h2a ssw_two_pi_pos.le
  have ha2b : a2 ≤ b2 := div_le_div_of_nonneg_right h2ab ssw_two_pi_pos.le
  have hb21 : b2 ≤ 1 := (div_le_one ssw_two_pi_pos).mpr h2b
  have hmain_eq : heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
        (cyc5Rho * (cTotientNat q : ℝ)) =
      (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / (cTotientNat q : ℝ) := by
    unfold heckeSectorVol
    have h1 : (v2 - v1) / (2 * Real.log phi) = bv - av := sub_div _ _ _
    have h2 : (th1b - th1a) / (2 * Real.pi / 10) = b1 - a1 := sub_div _ _ _
    have h3 : (th2b - th2a) / (2 * Real.pi) = b2 - a2 := sub_div _ _ _
    rw [h1, h2, h3]
    field_simp [hrho_pos.ne', hφq_pos.ne']
  have hW : (v2 - v1) / (2 * Real.log phi) ≤ 6 * δ ∨
      (th1b - th1a) / (2 * Real.pi / 10) ≤ 6 * δ ∨
      (th2b - th2a) / (2 * Real.pi) ≤ 6 * δ := by
    simpa only [sub_div] using hthin
  have hsum_nn : 0 ≤ ∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
      (fun x => (q : Cyc5) ∣ (x - r)), cLambda x :=
    Finset.sum_nonneg fun x _ => cLambda_nonneg x
  have hsum_ub := ssw_slab_cLambda_sum_le hsec hCsec.le hX1 hN1 hN12 hN2
    hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b hW (fun x => (q : Cyc5) ∣ (x - r))
  have hmain_nn : 0 ≤ heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
      (cyc5Rho * (cTotientNat q : ℝ)) :=
    div_nonneg (heckeSectorVol_nonneg hN12 hv12 h1ab h2ab) (mul_nonneg hrho_pos.le hφq_pos.le)
  have hmain_ub : heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
      (cyc5Rho * (cTotientNat q : ℝ)) ≤ 6 * δ * X := by
    rw [hmain_eq]
    have hprod : (bv - av) * (b1 - a1) * (b2 - a2) ≤ 6 * δ := by
      rcases hthin with h | h | h
      · calc (bv - av) * (b1 - a1) * (b2 - a2) ≤ (6 * δ) * 1 * 1 := by gcongr <;> linarith
          _ = 6 * δ := by ring
      · calc (bv - av) * (b1 - a1) * (b2 - a2) ≤ 1 * (6 * δ) * 1 := by gcongr <;> linarith
          _ = 6 * δ := by ring
      · calc (bv - av) * (b1 - a1) * (b2 - a2) ≤ 1 * 1 * (6 * δ) := by gcongr <;> linarith
          _ = 6 * δ := by ring
    have hNdiff : N2 - N1 ≤ X := by linarith
    calc (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / (cTotientNat q : ℝ)
        ≤ (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / 1 :=
          div_le_div_of_nonneg_left (by
            exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr havb) (sub_nonneg.mpr ha1b))
              (sub_nonneg.mpr ha2b)) (sub_nonneg.mpr hN12)) zero_lt_one hφq_ge1
      _ = (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) := div_one _
      _ ≤ (6 * δ) * X := mul_le_mul hprod hNdiff (sub_nonneg.mpr hN12) (by positivity)
      _ = 6 * δ * X := by ring
  have habs : |(∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
        (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
      heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
        (cyc5Rho * (cTotientNat q : ℝ))| ≤
      (cyc5Rho * (6 * δ) * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X + 6 * δ * X := by
    rw [abs_le]
    constructor <;> linarith
  have h1 : cyc5Rho * (6 * δ) * X * Real.log X ≤ 6 * cyc5Rho * X / (Real.log X) ^ A := by
    calc cyc5Rho * (6 * δ) * X * Real.log X
        = 6 * cyc5Rho * X * (δ * Real.log X) := by ring
      _ ≤ 6 * cyc5Rho * X * (1 / (Real.log X) ^ A) :=
          mul_le_mul_of_nonneg_left hδ_log (by positivity)
      _ = 6 * cyc5Rho * X / (Real.log X) ^ A := by ring
  have h2 : C_sec * X ^ (3 / 4 : ℝ) * Real.log X ≤ C_sec * C_qtr * X / (Real.log X) ^ A := by
    calc C_sec * X ^ (3 / 4 : ℝ) * Real.log X
        = C_sec * (X ^ (3 / 4 : ℝ) * Real.log X) := by ring
      _ ≤ C_sec * (C_qtr * X / (Real.log X) ^ A) :=
          mul_le_mul_of_nonneg_left hX34_log hCsec.le
      _ = C_sec * C_qtr * X / (Real.log X) ^ A := by ring
  have h3 : 6 * δ * X ≤ 6 * X / (Real.log X) ^ A := by
    calc 6 * δ * X = 6 * X * δ := by ring
      _ ≤ 6 * X * (1 / (Real.log X) ^ A) := mul_le_mul_of_nonneg_left hδ_le_logA (by positivity)
      _ = 6 * X / (Real.log X) ^ A := by ring
  calc _ ≤ (cyc5Rho * (6 * δ) * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X + 6 * δ * X := habs
    _ = cyc5Rho * (6 * δ) * X * Real.log X + C_sec * X ^ (3 / 4 : ℝ) * Real.log X + 6 * δ * X := by
        ring
    _ ≤ 6 * cyc5Rho * X / (Real.log X) ^ A + C_sec * C_qtr * X / (Real.log X) ^ A +
          6 * X / (Real.log X) ^ A := by linarith
    _ = (6 * cyc5Rho + C_sec * C_qtr + 6) * X / (Real.log X) ^ A := by ring

open scoped Classical in
/-- Non-thin sector case of `sector_sw_of_grossen_sw`, combining inner/outer smooth annulus
evaluations, the smooth sandwich, boundary-slab clipping, and volume comparison. -/
lemma ssw_nonthin_sector_bound {C_gsw C_sec C_ball C_qtr : ℝ}
    (_hCgsw : 0 < C_gsw) (hCsec : 0 < C_sec) (hCball : 0 < C_ball) (hCqtr : 0 < C_qtr)
    (hsec : ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
      0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
      0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
      0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
      0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
      |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| ≤ C_sec * N2 ^ (3 / 4 : ℝ))
    {A q K : ℕ} [NeZero q] {r : Cyc5} {X N1 N2 v1 v2 th1a th1b th2a th2b δ E_gsw : ℝ}
    (hq : 1 ≤ q) (hr : IsCoprime r (q : Cyc5))
    (hX1 : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hv1 : 0 ≤ v1) (hv12 : v1 ≤ v2) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1ab : th1a ≤ th1b) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2ab : th2a ≤ th2b) (h2b : th2b ≤ 2 * Real.pi)
    (hδ_pos : 0 < δ) (hδ_le_small : δ ≤ 1 / 100)
    (hδ_log : δ * Real.log X ≤ 1 / (Real.log X) ^ A)
    (hδ_le_logA : δ ≤ 1 / (Real.log X) ^ A)
    (hK32 : 32 ≤ δ ^ 2 * ((K : ℝ) + 1))
    (hX34_log : X ^ (3 / 4 : ℝ) * Real.log X ≤ C_qtr * X / (Real.log X) ^ A)
    (hEgsw_nn : 0 ≤ E_gsw)
    (hsm_err : 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) +
        21296 * E_gsw / δ ^ 3 ≤ (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A)
    (hball_N2 : ((cPrimaryBall ⌊N2⌋₊).card : ℝ) ≤ C_ball * X)
    (hgsw_ann : ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
      m ∈ Finset.Icc (-(K : ℤ)) K → k1 ∈ Finset.Icc (-(K : ℤ)) K → k2 ∈ Finset.Icc (-(K : ℤ)) K →
      ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
          (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
        (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)‖ ≤ E_gsw)
    (hnot : 6 * δ < v2 / (2 * Real.log phi) - v1 / (2 * Real.log phi) ∧
      6 * δ < th1b / (2 * Real.pi / 10) - th1a / (2 * Real.pi / 10) ∧
      6 * δ < th2b / (2 * Real.pi) - th2a / (2 * Real.pi)) :
    |(∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
          (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
          (cyc5Rho * (cTotientNat q : ℝ))| ≤
      (1064 * C_ball + 42592 * C_gsw + 12 * cyc5Rho + 6 * C_sec * C_qtr + 15) * X /
        (Real.log X) ^ A := by
  have hrho_pos : 0 < cyc5Rho := cyc5Rho_pos
  have hφq_ge1 : (1 : ℝ) ≤ (cTotientNat q : ℝ) := by exact_mod_cast sw_cTotientNat_pos hq
  have hφq_pos : (0 : ℝ) < (cTotientNat q : ℝ) := by linarith
  set av := v1 / (2 * Real.log phi)
  set bv := v2 / (2 * Real.log phi)
  set a1 := th1a / (2 * Real.pi / 10)
  set b1 := th1b / (2 * Real.pi / 10)
  set a2 := th2a / (2 * Real.pi)
  set b2 := th2b / (2 * Real.pi)
  have hav0 : 0 ≤ av := div_nonneg hv1 ssw_two_log_phi_pos.le
  have havb : av ≤ bv := div_le_div_of_nonneg_right hv12 ssw_two_log_phi_pos.le
  have hbv1 : bv ≤ 1 := (div_le_one ssw_two_log_phi_pos).mpr hv2
  have ha10 : 0 ≤ a1 := div_nonneg h1a ssw_two_pi_div_ten_pos.le
  have ha1b : a1 ≤ b1 := div_le_div_of_nonneg_right h1ab ssw_two_pi_div_ten_pos.le
  have hb11 : b1 ≤ 1 := (div_le_one ssw_two_pi_div_ten_pos).mpr h1b
  have ha20 : 0 ≤ a2 := div_nonneg h2a ssw_two_pi_pos.le
  have ha2b : a2 ≤ b2 := div_le_div_of_nonneg_right h2ab ssw_two_pi_pos.le
  have hb21 : b2 ≤ 1 := (div_le_one ssw_two_pi_pos).mpr h2b
  set av' := max av (2 * δ)
  set bv' := min bv (1 - 2 * δ)
  set a1' := max a1 (2 * δ)
  set b1' := min b1 (1 - 2 * δ)
  set a2' := max a2 (2 * δ)
  set b2' := min b2 (1 - 2 * δ)
  have hav'_ge : 2 * δ ≤ av' := le_max_right _ _
  have hbv'_le : bv' ≤ 1 - 2 * δ := min_le_right _ _
  have hav'_gap : av' + 2 * δ ≤ bv' := by
    dsimp [av', bv']
    rw [← max_add_add_right]
    exact max_le (le_min (by linarith only [hnot.1, hδ_pos]) (by linarith only [hbv1, hnot.1, hδ_pos]))
      (le_min (by linarith only [hav0, hnot.1, hδ_pos]) (by linarith only [hδ_le_small]))
  have ha1'_ge : 2 * δ ≤ a1' := le_max_right _ _
  have hb1'_le : b1' ≤ 1 - 2 * δ := min_le_right _ _
  have ha1'_gap : a1' + 2 * δ ≤ b1' := by
    dsimp [a1', b1']
    rw [← max_add_add_right]
    exact max_le (le_min (by linarith only [hnot.2.1, hδ_pos]) (by linarith only [hb11, hnot.2.1, hδ_pos]))
      (le_min (by linarith only [ha10, hnot.2.1, hδ_pos]) (by linarith only [hδ_le_small]))
  have ha2'_ge : 2 * δ ≤ a2' := le_max_right _ _
  have hb2'_le : b2' ≤ 1 - 2 * δ := min_le_right _ _
  have ha2'_gap : a2' + 2 * δ ≤ b2' := by
    dsimp [a2', b2']
    rw [← max_add_add_right]
    exact max_le (le_min (by linarith only [hnot.2.2, hδ_pos]) (by linarith only [hb21, hnot.2.2, hδ_pos]))
      (le_min (by linarith only [ha20, hnot.2.2, hδ_pos]) (by linarith only [hδ_le_small]))
  -- Smooth annulus evaluations for outer and inner weights
  have hout_ann := ssw_smooth_annulus_bound hq hr hX1 hN1 hN12 hN2 hδ_pos
    (cv := av') (dv := bv') (c1 := a1') (d1 := b1') (c2 := a2') (d2 := b2') (E_gsw := E_gsw)
    (by linarith only [hav'_gap, hδ_pos]) (by linarith only [hav'_ge, hδ_pos])
    (by linarith only [hbv'_le, hδ_pos])
    (by linarith only [ha1'_gap, hδ_pos]) (by linarith only [ha1'_ge, hδ_pos])
    (by linarith only [hb1'_le, hδ_pos])
    (by linarith only [ha2'_gap, hδ_pos]) (by linarith only [ha2'_ge, hδ_pos])
    (by linarith only [hb2'_le, hδ_pos])
    K hK32 hEgsw_nn hball_N2 hCball.le hgsw_ann
  have hin_ann := ssw_smooth_annulus_bound hq hr hX1 hN1 hN12 hN2 hδ_pos
    (cv := av' + δ) (dv := bv' - δ) (c1 := a1' + δ) (d1 := b1' - δ) (c2 := a2' + δ) (d2 := b2' - δ)
    (E_gsw := E_gsw)
    (by linarith only [hav'_gap]) (by linarith only [hav'_ge, hδ_pos])
    (by linarith only [hbv'_le, hδ_pos])
    (by linarith only [ha1'_gap]) (by linarith only [ha1'_ge, hδ_pos])
    (by linarith only [hb1'_le, hδ_pos])
    (by linarith only [ha2'_gap]) (by linarith only [ha2'_ge, hδ_pos])
    (by linarith only [hb2'_le, hδ_pos])
    K hK32 hEgsw_nn hball_N2 hCball.le hgsw_ann
  -- Sandwich on clipped interior sector
  have hsand := ssw_nonthin_sandwich (by linarith only [hN1]) hN12 hδ_pos
    hav'_ge hbv'_le hav'_gap ha1'_ge hb1'_le ha1'_gap ha2'_ge hb2'_le ha2'_gap
    (fun x => (q : Cyc5) ∣ (x - r))
  -- Clipped unnormalized coordinates & boundary-slab difference
  set v1' := av' * (2 * Real.log phi)
  set v2' := bv' * (2 * Real.log phi)
  set th1a' := a1' * (2 * Real.pi / 10)
  set th1b' := b1' * (2 * Real.pi / 10)
  set th2a' := a2' * (2 * Real.pi)
  set th2b' := b2' * (2 * Real.pi)
  have hv_in : v1 ≤ v1' ∧ v1' ≤ v2' ∧ v2' ≤ v2 := by
    dsimp [v1', v2', av', bv']
    refine ⟨?_, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right (le_max_left av (2 * δ)) ssw_two_log_phi_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_log_phi_pos.ne'] at h
    · exact mul_le_mul_of_nonneg_right (by linarith only [hav'_gap, hδ_pos]) ssw_two_log_phi_pos.le
    · have h := mul_le_mul_of_nonneg_right (min_le_left bv (1 - 2 * δ)) ssw_two_log_phi_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_log_phi_pos.ne'] at h
  have h1_in : th1a ≤ th1a' ∧ th1a' ≤ th1b' ∧ th1b' ≤ th1b := by
    dsimp [th1a', th1b', a1', b1']
    refine ⟨?_, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right (le_max_left a1 (2 * δ)) ssw_two_pi_div_ten_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_pi_div_ten_pos.ne'] at h
    · exact mul_le_mul_of_nonneg_right (by linarith only [ha1'_gap, hδ_pos]) ssw_two_pi_div_ten_pos.le
    · have h := mul_le_mul_of_nonneg_right (min_le_left b1 (1 - 2 * δ)) ssw_two_pi_div_ten_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_pi_div_ten_pos.ne'] at h
  have h2_in : th2a ≤ th2a' ∧ th2a' ≤ th2b' ∧ th2b' ≤ th2b := by
    dsimp [th2a', th2b', a2', b2']
    refine ⟨?_, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right (le_max_left a2 (2 * δ)) ssw_two_pi_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_pi_pos.ne'] at h
    · exact mul_le_mul_of_nonneg_right (by linarith only [ha2'_gap, hδ_pos]) ssw_two_pi_pos.le
    · have h := mul_le_mul_of_nonneg_right (min_le_left b2 (1 - 2 * δ)) ssw_two_pi_pos.le
      rwa [div_mul_cancel₀ _ ssw_two_pi_pos.ne'] at h
  set SecF := (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter (fun x => (q : Cyc5) ∣ (x - r))
  set SecInF := (cPrimarySector N1 N2 v1' v2' th1a' th1b' th2a' th2b').filter
    (fun x => (q : Cyc5) ∣ (x - r))
  have hSecIn_le_SecF : ∑ x ∈ SecInF, cLambda x ≤ ∑ x ∈ SecF, cLambda x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => cLambda_nonneg x
    intro x hx
    simp only [SecInF, SecF, cPrimarySector, Finset.mem_filter] at hx ⊢
    refine ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hx.2⟩ <;>
      linarith only [hx.1.2.2.2.1, hx.1.2.2.2.2.1, hx.1.2.2.2.2.2.1, hx.1.2.2.2.2.2.2.1,
        hx.1.2.2.2.2.2.2.2.1, hx.1.2.2.2.2.2.2.2.2, hv_in, h1_in, h2_in]
  have hclip_diff : (∑ x ∈ SecF, cLambda x) - (∑ x ∈ SecInF, cLambda x) ≤
      (12 * cyc5Rho + 6 * C_sec * C_qtr) * X / (Real.log X) ^ A := by
    have hvw : (v1' - v1) / (2 * Real.log phi) ≤ 2 * δ ∧ (v2 - v2') / (2 * Real.log phi) ≤ 2 * δ := by
      constructor
      · rw [sub_div, show v1' / (2 * Real.log phi) = av' from mul_div_cancel_right₀ _ ssw_two_log_phi_pos.ne']
        change av' - av ≤ 2 * δ
        dsimp [av']; exact sub_le_iff_le_add.mpr (max_le (by linarith only [hδ_pos]) (by linarith only [hav0]))
      · rw [sub_div, show v2' / (2 * Real.log phi) = bv' from mul_div_cancel_right₀ _ ssw_two_log_phi_pos.ne']
        change bv - bv' ≤ 2 * δ
        dsimp [bv']; rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; exact le_min (by linarith only [hδ_pos]) (by linarith only [hbv1])
    have h1w : (th1a' - th1a) / (2 * Real.pi / 10) ≤ 2 * δ ∧ (th1b - th1b') / (2 * Real.pi / 10) ≤ 2 * δ := by
      constructor
      · rw [sub_div, show th1a' / (2 * Real.pi / 10) = a1' from mul_div_cancel_right₀ _ ssw_two_pi_div_ten_pos.ne']
        change a1' - a1 ≤ 2 * δ
        dsimp [a1']; exact sub_le_iff_le_add.mpr (max_le (by linarith only [hδ_pos]) (by linarith only [ha10]))
      · rw [sub_div, show th1b' / (2 * Real.pi / 10) = b1' from mul_div_cancel_right₀ _ ssw_two_pi_div_ten_pos.ne']
        change b1 - b1' ≤ 2 * δ
        dsimp [b1']; rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; exact le_min (by linarith only [hδ_pos]) (by linarith only [hb11])
    have h2w : (th2a' - th2a) / (2 * Real.pi) ≤ 2 * δ ∧ (th2b - th2b') / (2 * Real.pi) ≤ 2 * δ := by
      constructor
      · rw [sub_div, show th2a' / (2 * Real.pi) = a2' from mul_div_cancel_right₀ _ ssw_two_pi_pos.ne']
        change a2' - a2 ≤ 2 * δ
        dsimp [a2']; exact sub_le_iff_le_add.mpr (max_le (by linarith only [hδ_pos]) (by linarith only [ha20]))
      · rw [sub_div, show th2b' / (2 * Real.pi) = b2' from mul_div_cancel_right₀ _ ssw_two_pi_pos.ne']
        change b2 - b2' ≤ 2 * δ
        dsimp [b2']; rw [sub_le_iff_le_add, ← sub_le_iff_le_add']; exact le_min (by linarith only [hδ_pos]) (by linarith only [hb21])
    have hclip := ssw_clip_diff_cLambda_le hsec hCsec.le hX1 hN1 hN12 hN2
      hv1 hv2 h1a h1b h2a h2b hv_in h1_in h2_in hvw h1w h2w (fun x => (q : Cyc5) ∣ (x - r))
    have ht1 : 6 * (cyc5Rho * (2 * δ) * X) * Real.log X ≤ 12 * cyc5Rho * X / (Real.log X) ^ A := by
      calc 6 * (cyc5Rho * (2 * δ) * X) * Real.log X
          = 12 * cyc5Rho * X * (δ * Real.log X) := by ring
        _ ≤ 12 * cyc5Rho * X * (1 / (Real.log X) ^ A) :=
            mul_le_mul_of_nonneg_left hδ_log (by positivity)
        _ = 12 * cyc5Rho * X / (Real.log X) ^ A := by ring
    have ht2 : 6 * (C_sec * X ^ (3 / 4 : ℝ)) * Real.log X ≤
        6 * C_sec * C_qtr * X / (Real.log X) ^ A := by
      calc 6 * (C_sec * X ^ (3 / 4 : ℝ)) * Real.log X
          = 6 * C_sec * (X ^ (3 / 4 : ℝ) * Real.log X) := by ring
        _ ≤ 6 * C_sec * (C_qtr * X / (Real.log X) ^ A) :=
            mul_le_mul_of_nonneg_left hX34_log (by positivity)
        _ = 6 * C_sec * C_qtr * X / (Real.log X) ^ A := by ring
    calc (∑ x ∈ SecF, cLambda x) - (∑ x ∈ SecInF, cLambda x)
        ≤ 6 * (cyc5Rho * (2 * δ) * X + C_sec * X ^ (3 / 4 : ℝ)) * Real.log X := hclip
      _ = 6 * (cyc5Rho * (2 * δ) * X) * Real.log X +
            6 * (C_sec * X ^ (3 / 4 : ℝ)) * Real.log X := by ring
      _ ≤ 12 * cyc5Rho * X / (Real.log X) ^ A + 6 * C_sec * C_qtr * X / (Real.log X) ^ A := by
          linarith only [ht1, ht2]
      _ = (12 * cyc5Rho + 6 * C_sec * C_qtr) * X / (Real.log X) ^ A := by ring
  -- Main term volume comparison
  have hmain_diff := ssw_nonthin_main_diff hX1 hN1 hN12 hN2 hδ_pos hδ_le_logA hφq_ge1
    hav0 havb hbv1 ha10 ha1b hb11 ha20 ha2b hb21
    hav'_ge hbv'_le hav'_gap ha1'_ge hb1'_le ha1'_gap ha2'_ge hb2'_le ha2'_gap
  have hmain_eq : heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
        (cyc5Rho * (cTotientNat q : ℝ)) =
      (bv - av) * (b1 - a1) * (b2 - a2) * (N2 - N1) / (cTotientNat q : ℝ) := by
    unfold heckeSectorVol
    have h1 : (v2 - v1) / (2 * Real.log phi) = bv - av := sub_div _ _ _
    have h2 : (th1b - th1a) / (2 * Real.pi / 10) = b1 - a1 := sub_div _ _ _
    have h3 : (th2b - th2a) / (2 * Real.pi) = b2 - a2 := sub_div _ _ _
    rw [h1, h2, h3]
    field_simp [hrho_pos.ne', hφq_pos.ne']
  rw [hmain_eq, abs_le]
  have hout_ub := (abs_le.mp hout_ann).2
  have hin_lb := (abs_le.mp hin_ann).1
  have hout_m_ub := (abs_le.mp hmain_diff.1).2
  have hin_m_lb := (abs_le.mp hmain_diff.2).1
  have hsum_combine1 :
      (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A +
      (12 * cyc5Rho + 6 * C_sec * C_qtr) * X / (Real.log X) ^ A +
      15 * X / (Real.log X) ^ A =
      (1064 * C_ball + 42592 * C_gsw + 12 * cyc5Rho + 6 * C_sec * C_qtr + 15) * X /
        (Real.log X) ^ A := by ring
  have hsum_combine2 :
      (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A + 15 * X / (Real.log X) ^ A ≤
      (1064 * C_ball + 42592 * C_gsw + 12 * cyc5Rho + 6 * C_sec * C_qtr + 15) * X /
        (Real.log X) ^ A := by
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX1
    rw [show (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A + 15 * X / (Real.log X) ^ A =
        (1064 * C_ball + 42592 * C_gsw + 15) * X / (Real.log X) ^ A by ring]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hlogX_nn A)
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hX1])
    linarith only [hrho_pos, mul_nonneg hCsec.le hCqtr.le]
  constructor
  · linarith only [hSecIn_le_SecF, hsand.1, hin_lb, hin_m_lb, hsm_err, hsum_combine2]
  · linarith only [hclip_diff, hsand.2, hout_ub, hout_m_ub, hsm_err, hsum_combine1]

open scoped Classical in
/-- Reduction of 4D polar-hyperbolic sector Siegel-Walfisz to 3-parameter Hecke
Grossencharakter Siegel-Walfisz. -/
theorem sector_sw_of_grossen_sw (hGSW : GrossenSiegelWalfiszProp) :
    SectorSiegelWalfiszProp := by
  intro A B
  set D : ℕ := A + 2
  set E : ℕ := 3 * D + A + 2
  set A' : ℕ := 3 * D + A
  set B' : ℕ := max B E
  obtain ⟨C_gsw, hCgsw, X0_gsw, _, hGSW'⟩ := hGSW A' B'
  obtain ⟨C_sec, hCsec, hsec⟩ := hecke_sector_lattice_count
  obtain ⟨C_ball, hCball, hball⟩ := card_cPrimaryBall_le
  obtain ⟨C_qtr, hCqtr, hqtr⟩ := sw_log_pow_le_rpow_quarter (A + 1)
  have hrho_pos : 0 < cyc5Rho := cyc5Rho_pos
  set C_tot : ℝ := 1064 * C_ball + 42592 * C_gsw + 12 * cyc5Rho + 6 * C_sec * C_qtr + 21
  refine ⟨C_tot, by positivity, max (max (10 ^ 6) (Real.exp 100)) X0_gsw,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro X hX q hq hqB r hr N1 N2 v1 v2 th1a th1b th2a th2b
    hN1 hN12 hN2 hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b
  have : NeZero q := ⟨by omega⟩
  have hXexp : Real.exp 100 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXgsw : X0_gsw ≤ X := le_trans (le_max_right _ _) hX
  have hX106 : (10 ^ 6 : ℝ) ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := by linarith only [hX106]
  have hlog100 : (100 : ℝ) ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 100) hXexp
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log X := by linarith only [hlog100]
  have hlog1 : 1 ≤ Real.log X := by linarith only [hlog100]
  set δ : ℝ := 1 / (Real.log X) ^ D
  set K : ℕ := ⌊(Real.log X) ^ E⌋₊
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_small : δ ≤ 1 / 100 := by
    dsimp [δ]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    calc (100 : ℝ) ≤ (Real.log X) ^ 1 := by simpa using hlog100
      _ ≤ (Real.log X) ^ D := pow_le_pow_right₀ hlog1 (by omega)
  have hδ_log : δ * Real.log X ≤ 1 / (Real.log X) ^ A := by
    calc δ * Real.log X
        = Real.log X / ((Real.log X) ^ (A + 1) * Real.log X) := by
          dsimp [δ]; rw [show D = (A + 1) + 1 by omega, pow_succ]; ring
      _ = 1 / (Real.log X) ^ (A + 1) := by field_simp [hlog_pos.ne']
      _ ≤ 1 / (Real.log X) ^ A :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hlog1 (Nat.le_succ A))
  have hδ_le_logA : δ ≤ 1 / (Real.log X) ^ A := by
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * Real.log X := mul_le_mul_of_nonneg_left hlog1 hδ_pos.le
      _ ≤ 1 / (Real.log X) ^ A := hδ_log
  have hK_gt : (Real.log X) ^ E < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_le : (K : ℝ) ≤ (Real.log X) ^ E := Nat.floor_le (by positivity)
  have hδ3K : (Real.log X) ^ (A + 2) ≤ δ ^ 3 * ((K : ℝ) + 1) := by
    calc (Real.log X) ^ (A + 2)
        = (1 / (Real.log X) ^ D) ^ 3 * (Real.log X) ^ E := by
          field_simp [hlog_pos.ne']
          rw [← pow_mul, ← pow_add]
          congr 1; omega
      _ ≤ δ ^ 3 * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_left hK_gt.le (by positivity)
  have hK32 : 32 ≤ δ ^ 2 * ((K : ℝ) + 1) := by
    have h1 : (Real.log X) ^ (A + 2) ≤ δ ^ 2 * ((K : ℝ) + 1) := by
      have hδ1 : δ ≤ 1 := by linarith only [hδ_le_small]
      have hle : δ ^ 3 ≤ δ ^ 2 := by nlinarith only [hδ_pos, hδ1, sq_nonneg δ]
      exact hδ3K.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    have h2 : (32 : ℝ) ≤ (Real.log X) ^ (A + 2) := by
      calc (32 : ℝ) ≤ (Real.log X) ^ 1 := by simpa using (by linarith only [hlog100] : (32 : ℝ) ≤ Real.log X)
        _ ≤ (Real.log X) ^ (A + 2) := pow_le_pow_right₀ hlog1 (by omega)
    exact h2.trans h1
  have hX34_log : X ^ (3 / 4 : ℝ) * Real.log X ≤ C_qtr * X / (Real.log X) ^ A := by
    have hqtrX := hqtr X hX1
    have hXpow : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add (by linarith only [hX1] : 0 < X)]
      norm_num
    rw [le_div_iff₀ (by positivity)]
    calc X ^ (3 / 4 : ℝ) * Real.log X * (Real.log X) ^ A
        = X ^ (3 / 4 : ℝ) * (Real.log X) ^ (A + 1) := by rw [pow_succ]; ring
      _ ≤ X ^ (3 / 4 : ℝ) * (C_qtr * X ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hqtrX (by positivity)
      _ = C_qtr * (X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by ring
      _ = C_qtr * X := by rw [hXpow]
  by_cases hthin : v2 / (2 * Real.log phi) - v1 / (2 * Real.log phi) ≤ 6 * δ ∨
      th1b / (2 * Real.pi / 10) - th1a / (2 * Real.pi / 10) ≤ 6 * δ ∨
      th2b / (2 * Real.pi) - th2a / (2 * Real.pi) ≤ 6 * δ
  · have hthin_bd := ssw_thin_sector_bound (r := r) hCsec hsec hq hX1 hN1 hN12 hN2
      hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b hδ_pos hδ_log hδ_le_logA hX34_log hthin
    refine hthin_bd.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hX1])
    dsimp [C_tot]
    linarith only [hCball, hCgsw, hrho_pos, mul_nonneg hCsec.le hCqtr.le]
  · have hnot : 6 * δ < v2 / (2 * Real.log phi) - v1 / (2 * Real.log phi) ∧
        6 * δ < th1b / (2 * Real.pi / 10) - th1a / (2 * Real.pi / 10) ∧
        6 * δ < th2b / (2 * Real.pi) - th2a / (2 * Real.pi) :=
      ⟨not_le.mp fun h => hthin (Or.inl h),
       not_le.mp fun h => hthin (Or.inr (Or.inl h)),
       not_le.mp fun h => hthin (Or.inr (Or.inr h))⟩
    set E_gsw : ℝ := 2 * C_gsw * X / (Real.log X) ^ A'
    have hEgsw_nn : 0 ≤ E_gsw := by positivity
    have hball_N2 : ((cPrimaryBall ⌊N2⌋₊).card : ℝ) ≤ C_ball * X := by
      calc ((cPrimaryBall ⌊N2⌋₊).card : ℝ)
          ≤ C_ball * (⌊N2⌋₊ : ℝ) := hball ⌊N2⌋₊
        _ ≤ C_ball * N2 := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith only [hN1, hN12])) hCball.le
        _ ≤ C_ball * X := mul_le_mul_of_nonneg_left hN2 hCball.le
    have hsm_err : 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) +
        21296 * E_gsw / δ ^ 3 ≤ (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A := by
      have ht1 : 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) ≤
          1064 * C_ball * X / (Real.log X) ^ A := by
        calc 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1))
            ≤ 1064 * C_ball * X * Real.log X / (Real.log X) ^ (A + 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hδ3K
          _ = 1064 * C_ball * X / (Real.log X) ^ (A + 1) := by
              rw [show A + 2 = (A + 1) + 1 by omega, pow_succ]
              field_simp [hlog_pos.ne']
          _ ≤ 1064 * C_ball * X / (Real.log X) ^ A :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ hlog1 (Nat.le_succ A))
      have ht2 : 21296 * E_gsw / δ ^ 3 = 42592 * C_gsw * X / (Real.log X) ^ A := by
        dsimp [E_gsw, δ]
        field_simp [hlog_pos.ne']
        rw [← pow_mul, mul_assoc, ← pow_add, show D * 3 + A = A' by omega]
        ring
      rw [ht2]
      calc 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) +
            42592 * C_gsw * X / (Real.log X) ^ A
          ≤ 1064 * C_ball * X / (Real.log X) ^ A + 42592 * C_gsw * X / (Real.log X) ^ A := by
            linarith only [ht1]
        _ = (1064 * C_ball + 42592 * C_gsw) * X / (Real.log X) ^ A := by ring
    have hgsw_ann : ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
        m ∈ Finset.Icc (-(K : ℤ)) K → k1 ∈ Finset.Icc (-(K : ℤ)) K → k2 ∈ Finset.Icc (-(K : ℤ)) K →
        ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
            (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
          (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)‖ ≤ E_gsw := by
      intro χ m k1 k2 hm hk1 hk2
      have hqB' : (q : ℝ) ≤ (Real.log X) ^ B' :=
        hqB.trans (pow_le_pow_right₀ hlog1 (le_max_left B E))
      have hmB' : |(m : ℝ)| ≤ (Real.log X) ^ B' := by
        have h1 : |(m : ℝ)| ≤ (K : ℝ) := by
          rw [abs_le]
          have := Finset.mem_Icc.mp hm
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        exact h1.trans (hK_le.trans (pow_le_pow_right₀ hlog1 (le_max_right B E)))
      have hk1B' : |(k1 : ℝ)| ≤ (Real.log X) ^ B' := by
        have h1 : |(k1 : ℝ)| ≤ (K : ℝ) := by
          rw [abs_le]
          have := Finset.mem_Icc.mp hk1
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        exact h1.trans (hK_le.trans (pow_le_pow_right₀ hlog1 (le_max_right B E)))
      have hk2B' : |(k2 : ℝ)| ≤ (Real.log X) ^ B' := by
        have h1 : |(k2 : ℝ)| ≤ (K : ℝ) := by
          rw [abs_le]
          have := Finset.mem_Icc.mp hk2
          exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        exact h1.trans (hK_le.trans (pow_le_pow_right₀ hlog1 (le_max_right B E)))
      have h2 := hGSW' X hXgsw q hq hqB' χ m k1 k2 hmB' hk1B' hk2B' N2 (by linarith only [hN1, hN12]) hN2
      have h1 := hGSW' X hXgsw q hq hqB' χ m k1 k2 hmB' hk1B' hk2B' N1 hN1 (by linarith only [hN12, hN2])
      exact (ssw_annulus_of_ball_gsw hN12 h2 h1).trans_eq (by dsimp [E_gsw]; ring)
    have hnonthin_bd := ssw_nonthin_sector_bound hCgsw hCsec hCball hCqtr hsec hq hr
      hX1 hN1 hN12 hN2 hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b
      hδ_pos hδ_le_small hδ_log hδ_le_logA hK32 hX34_log hEgsw_nn hsm_err hball_N2 hgsw_ann hnot
    refine hnonthin_bd.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by linarith only [hX1])
    dsimp [C_tot]; linarith only

end Cyc5Mitsui
