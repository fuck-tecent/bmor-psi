import Conjectures.Goldbach.Ogp02GowersShort.Anchor
import Conjectures.Goldbach.Ogp02GowersShort.Compare
import Conjectures.Goldbach.Ogp02GowersShort.Raise
import Conjectures.Goldbach.Ogp02GowersShort.Threshold

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

/- Each step replaces the lower bound by a fixed power. -/
theorem drop_degree (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} [NeZero (5 * X)] {f : ℕ → ℂ} {D : ℝ},
      1 ≤ X → B f → d ≤ D → D ^ 50 ≤ Real.log X →
      1 / D ≤ ‖cube (s + 1) (zeroMod (R := 5 * X) X f)‖ →
      1 / D ^ L ≤ U s X f := by
  obtain ⟨K, hk, hK⟩ := bilinear_lower s hs
  obtain ⟨d, hd, ht⟩ := threshold hk
  refine ⟨d, 70 * (2 * K), hd, ?_⟩
  intro X _ f D hx hf hD hl hc
  have hd' := hd.trans hD
  have hp : 0 < D := by linarith
  have hR : 4 * X < 5 * X := by omega
  let g := zeroMod (R := 5 * X) X f
  have hg : ∀ x, ‖g x‖ ≤ 1 := zeroMod_bound hf
  have hext : B (extZero f) := ⟨fun n _ => hf.ext_bound n, fun a b _ _ => hf.ext_mul a b⟩
  obtain ⟨hkD, hm, he14, he⟩ := ht D hD
  have hv := cube_sum (by omega : X < 5 * X) hp hc
  obtain ⟨A, M, γ, hM, hAM, ha, hu, hγ, hbi⟩ :=
    anchored hd' hx hl he14 hm (s + 1) hg hext hf.ext_bound hv
  obtain ⟨hn, hr, hl'⟩ := shape hd' hx hl hkD he hAM ha hu
  have h70 : 16 ≤ D ^ 70 := by
    have h1 : 1 ≤ D := by linarith
    exact (by linarith : 16 ≤ D).trans (le_self_pow₀ h1 (by decide : (70 : ℕ) ≠ 0))
  have hlow := hK h70 hM hn hr hl' g γ hg hγ hbi
  rw [pow_mul]
  exact hlow.trans (cube_small hs hx hR hf)

theorem eta_step (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} {f : ℕ → ℂ} {η : ℝ},
      1 ≤ X → B f → 0 < η → η ≤ U (s + 1) X f →
      let D := d / η ^ (2 ^ (s + 1) : ℕ)
      128 ≤ D ∧ (Real.log X ≤ D ^ 50 ∨ 1 / D ^ L ≤ U s X f) := by
  obtain ⟨d, L, hd, h⟩ := drop_degree s hs
  let a : ℝ := (5 * (((s + 1 : ℕ) : ℝ) + 1)) ^ (s + 1 + 1)
  refine ⟨max d a, L, hd.trans (le_max_left _ _), ?_⟩
  intro X f η hx hf hp hh D
  have : NeZero (5 * X) := ⟨by omega⟩
  have hη := hh.trans (U_le_one hx hf)
  have hD : d ≤ D := by
    apply (le_div_iff₀ (by positivity : 0 < η ^ (2 ^ (s + 1) : ℕ))).mpr
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ d)
      (pow_le_one₀ hp.le hη)).trans (le_max_left _ _)
  refine ⟨hd.trans hD, ?_⟩
  rcases le_total (Real.log X) (D ^ 50) with hL | hL
  · exact Or.inl hL
  · exact Or.inr (h hx hf hD hL (cube_large (by omega) hx hp hh (le_max_right d a)))

end OGPWindow.High
