import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseTaperDual
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit

/-!
# Peluse Autocorrelation Energy & Box-Average Bridges (`PeluseAutocorr`)

Finite autocorrelation energy and box-average reduction primitives for Wave 1 weight elimination
(Astra `0956Z` + `0957Z`):
1. Exact autocorrelation energy identity + single finite Parseval (`R = 2 Z + 1`):
   `∑_{|h|<Z} ‖boxAvg q H₀ F_h‖₂² = H₀⁻² ∑_{s,t ∈ [1,H₀]} |autocorr Z u (q (t - s))|² ≤ H₀⁻¹ η² Z³`.
2. Formal Shao-Wang Thm 1.3 slow-Lipschitz to box-average `L²` bridge
   (`boxAvg_l2_of_stepLipschitz_corr`, Astra `0957Z`).
3. Exact `L²` reblocking lemma (`boxAvg_reblock_l2_le`, Astra `0956Z`) passing from variable
   window `H ≥ H₀` to a shared window `H₀`.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Autocorrelation Energy Identity and Single-Parseval Bound -/

/-- Finite autocorrelation `R_u(d) = ∑_{n ∈ [1, Z]} u(n) conj(u(n + d))`. -/
def autocorr (Z : ℕ) (u : ℤ → ℂ) (d : ℤ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), u n * star (u (n + d))

lemma autocorr_eq_zero_of_not_mem {Z : ℕ} {u : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0)
    {d : ℤ} (hd : d ∉ Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1)) :
    autocorr Z u d = 0 := by
  unfold autocorr
  refine Finset.sum_eq_zero fun n hn => ?_
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
  have hNot : n + d ∉ Finset.Icc (1 : ℤ) (Z : ℤ) := by
    intro hMem
    rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
    exact hd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hSupp _ hNot, star_zero, mul_zero]

/-- Exact autocorrelation energy identity (Astra `0956Z` Step 4):
`∑_{|h|<Z} ‖boxAvg q H₀ F_h‖₂² = H₀⁻² ∑_{s,t ∈ [1,H₀]} |autocorr Z u (q (t - s))|²`. -/
lemma sum_boxAvg_diff_l2_eq_autocorr {Z q H₀ : ℕ} {u : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0) :
    let H_Z := Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1)
    let S_A := Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ)
    ∑ h ∈ H_Z, ∑ x ∈ S_A,
        ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 =
      ((H₀ : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
          ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2 := by
  intro H_Z S_A
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  have hInner (s : ℕ) (hs : s ∈ Finset.Icc 1 H₀) (t : ℕ) :
      ∑ h ∈ H_Z, ∑ x ∈ S_A,
          (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
            star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) =
        autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ))) *
          star (autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))) := by
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsH⟩
    let d : ℤ := (q : ℤ) * ((t : ℤ) - (s : ℤ))
    have hShiftX (h : ℤ) :
        ∑ x ∈ S_A,
            (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
              star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) =
          ∑ n ∈ I_Z,
            (u n * star (u (n + d))) * (star (u (n + h)) * u (n + h + d)) := by
      have hSub : I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)) ⊆ S_A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
        have hqs : (q : ℤ) * (s : ℤ) ≤ (q : ℤ) * (H₀ : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsH) (Nat.cast_nonneg q)
        have hqs0 : (0 : ℤ) ≤ (q : ℤ) * (s : ℤ) := by positivity
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hImg :
          ∑ n ∈ I_Z, (u n * star (u (n + d))) * (star (u (n + h)) * u (n + h + d)) =
          ∑ x ∈ I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)),
            (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
              star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
        rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
        refine Finset.sum_congr rfl fun n _ => ?_
        have h1 : n - (q : ℤ) * (s : ℤ) + (q : ℤ) * (s : ℤ) = n := sub_add_cancel _ _
        have h2 : n - (q : ℤ) * (s : ℤ) + (q : ℤ) * (t : ℤ) = n + d := by dsimp [d]; ring
        have h3 : n + d + h = n + h + d := by ring
        rw [h1, h2, h3, Complex.star_def, map_mul, ← Complex.star_def, star_star]
        ring
      rw [hImg]
      refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
      have hNotIZ : x + (q : ℤ) * (s : ℤ) ∉ I_Z := fun hMem =>
        hxNot (Finset.mem_image.mpr ⟨x + (q : ℤ) * (s : ℤ), hMem, add_sub_cancel_right _ _⟩)
      rw [hSupp _ hNotIZ, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun h _ => hShiftX h), Finset.sum_comm]
    have hShiftH (n : ℤ) (hn : n ∈ I_Z) :
        ∑ h ∈ H_Z, (u n * star (u (n + d))) * (star (u (n + h)) * u (n + h + d)) =
          (u n * star (u (n + d))) * star (autocorr Z u d) := by
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
      rw [← Finset.mul_sum]
      congr 1
      have hSubH : I_Z.image (fun m => m - n) ⊆ H_Z := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨m, hm, rfl⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmZ⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hImgH :
          star (autocorr Z u d) =
            ∑ h ∈ I_Z.image (fun m => m - n), star (u (n + h)) * u (n + h + d) := by
        unfold autocorr
        rw [Complex.star_def, map_sum, Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, ← Complex.star_def, star_star, add_sub_cancel]
      rw [hImgH]
      refine (Finset.sum_subset hSubH fun h _ hhNot => ?_).symm
      have hNotIZ : n + h ∉ I_Z := fun hMem =>
        hhNot (Finset.mem_image.mpr ⟨n + h, hMem, add_sub_cancel_left n h⟩)
      rw [hSupp _ hNotIZ, star_zero, zero_mul]
    rw [Finset.sum_congr rfl hShiftH, ← Finset.sum_mul]
    rfl
  have hComplex :
      ((∑ h ∈ H_Z, ∑ x ∈ S_A,
          ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 : ℝ) : ℂ) =
      ((((H₀ : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
          ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    have hLHS :
        ∑ h ∈ H_Z, ((∑ x ∈ S_A,
            ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 : ℝ) : ℂ) =
        ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
            ∑ h ∈ H_Z, ∑ x ∈ S_A,
              (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
      have hTerm (h : ℤ) (x : ℤ) :
          ((‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 : ℝ) : ℂ) =
            ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                  star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
        unfold boxAvg
        rw [Complex.star_def, map_mul, map_sum, Complex.conj_ofReal, ← Complex.star_def]
        have hSqInv : ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ)) * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ)) =
            ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, inv_pow]
        calc
          ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ s ∈ Finset.Icc 1 H₀,
                u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
            ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ t ∈ Finset.Icc 1 H₀,
                star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))))
              = ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * (((H₀ : ℝ)⁻¹ : ℝ) : ℂ)) *
                  ((∑ s ∈ Finset.Icc 1 H₀,
                      u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                    (∑ t ∈ Finset.Icc 1 H₀,
                      star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))))) := by
                ring
          _ = ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
                ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                  (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                    star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
                rw [hSqInv]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
      calc
        ∑ h ∈ H_Z, ((∑ x ∈ S_A,
            ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 : ℝ) : ℂ)
            = ∑ h ∈ H_Z, ∑ x ∈ S_A,
                ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
                  ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                    (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                      star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun x _ => hTerm h x
        _ = ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ h ∈ H_Z, ∑ x ∈ S_A, ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                  star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
        _ = ((((H₀ : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                ∑ h ∈ H_Z, ∑ x ∈ S_A,
                  (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                    star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
              congr 1
              calc
                ∑ h ∈ H_Z, ∑ x ∈ S_A, ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
                    (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                      star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h)))
                    = ∑ h ∈ H_Z, ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀, ∑ x ∈ S_A,
                        (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                          star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) := by
                      refine Finset.sum_congr rfl fun h _ => ?_
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
                _ = ∑ s ∈ Finset.Icc 1 H₀, ∑ h ∈ H_Z, ∑ t ∈ Finset.Icc 1 H₀, ∑ x ∈ S_A,
                        (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                          star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) :=
                      Finset.sum_comm
                _ = ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀, ∑ h ∈ H_Z, ∑ x ∈ S_A,
                        (u (x + (q : ℤ) * (s : ℤ)) * star (u (x + (q : ℤ) * (s : ℤ) + h))) *
                          star (u (x + (q : ℤ) * (t : ℤ)) * star (u (x + (q : ℤ) * (t : ℤ) + h))) :=
                      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [hLHS]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hInner s hs t, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective hComplex

/-- Drop step structure via injectivity of `t ↦ q (t - s)` (`q ≥ 1`). -/
lemma sum_autocorr_step_le {Z q H₀ : ℕ} (hq : 1 ≤ q) (hH₀ : 1 ≤ H₀) {u : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0) :
    ((H₀ : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
          ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2 ≤
      (H₀ : ℝ)⁻¹ *
        ∑ d ∈ Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1), ‖autocorr Z u d‖ ^ 2 := by
  let H_Z := Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1)
  have hH₀Pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  have hForS (s : ℕ) :
      ∑ t ∈ Finset.Icc 1 H₀, ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2 ≤
        ∑ d ∈ H_Z, ‖autocorr Z u d‖ ^ 2 := by
    let φ : ℕ → ℤ := fun t => (q : ℤ) * ((t : ℤ) - (s : ℤ))
    have hInj : Function.Injective φ := by
      intro a b hab
      dsimp [φ] at hab
      have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have h1 : (a : ℤ) - (s : ℤ) = (b : ℤ) - (s : ℤ) := mul_left_cancel₀ hqZ hab
      exact_mod_cast (show (a : ℤ) = (b : ℤ) by linarith)
    have hImg :
        ∑ d ∈ (Finset.Icc 1 H₀).image φ, ‖autocorr Z u d‖ ^ 2 =
          ∑ t ∈ Finset.Icc 1 H₀, ‖autocorr Z u (φ t)‖ ^ 2 :=
      Finset.sum_image (fun a _ b _ hab => hInj hab)
    rw [← hImg]
    let T := ((Finset.Icc 1 H₀).image φ).filter (fun d => d ∈ H_Z)
    have hDrop :
        ∑ d ∈ (Finset.Icc 1 H₀).image φ, ‖autocorr Z u d‖ ^ 2 =
          ∑ d ∈ T, ‖autocorr Z u d‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun d hd hdNot => ?_).symm
      have hdNotHZ : d ∉ H_Z := fun hMem => hdNot (Finset.mem_filter.mpr ⟨hd, hMem⟩)
      rw [autocorr_eq_zero_of_not_mem hSupp hdNotHZ, norm_zero, zero_pow two_ne_zero]
    rw [hDrop]
    have hSub : T ⊆ H_Z := fun d hd => (Finset.mem_filter.mp hd).2
    exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
  calc
    ((H₀ : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
          ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2
        ≤ ((H₀ : ℝ) ^ 2)⁻¹ *
            ∑ _s ∈ Finset.Icc 1 H₀, ∑ d ∈ H_Z, ‖autocorr Z u d‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hForS s) (by positivity)
    _ = (H₀ : ℝ)⁻¹ * ∑ d ∈ H_Z, ‖autocorr Z u d‖ ^ 2 := by
          have hCard : (Finset.Icc 1 H₀).card = H₀ := by rw [Nat.card_Icc]; omega
          simp only [Finset.sum_const, hCard, nsmul_eq_mul]
          field_simp [hH₀Pos.ne']

/-- DFT of `autocorr Z u` on `H_Z = [1 - Z, Z - 1]` with `R = 2 Z + 1`: exact power spectrum. -/
lemma dftR_autocorr_eq {Z : ℕ} {u : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0) (ξ : ℕ) :
    let R := 2 * Z + 1
    let H_Z := Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1)
    let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
    dftR R H_Z (autocorr Z u) ξ =
      ((‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
  intro R H_Z I_Z
  unfold dftR autocorr
  have hSwap :
      ∑ d ∈ H_Z, (∑ n ∈ I_Z, u n * star (u (n + d))) * eC (-(((ξ : ℝ) * (d : ℝ)) / (R : ℝ))) =
        ∑ n ∈ I_Z, (u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) *
          ∑ d ∈ H_Z, star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ))) := by
    calc
      ∑ d ∈ H_Z, (∑ n ∈ I_Z, u n * star (u (n + d))) * eC (-(((ξ : ℝ) * (d : ℝ)) / (R : ℝ)))
          = ∑ d ∈ H_Z, ∑ n ∈ I_Z,
              (u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) *
                (star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ)))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hArg : (((ξ : ℝ) / (R : ℝ)) * (n : ℝ)) +
                (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ))) =
                -(((ξ : ℝ) * (d : ℝ)) / (R : ℝ)) := by push_cast; ring
            calc
              u n * star (u (n + d)) * eC (-(((ξ : ℝ) * (d : ℝ)) / (R : ℝ)))
                  = u n * star (u (n + d)) *
                      (eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ)) *
                        eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ)))) := by
                    rw [← eC_add, hArg]
              _ = (u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) *
                    (star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ)))) := by
                    ring
      _ = ∑ n ∈ I_Z, ∑ d ∈ H_Z,
            (u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) *
              (star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ)))) :=
            Finset.sum_comm
      _ = ∑ n ∈ I_Z, (u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) *
            ∑ d ∈ H_Z, star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum]
  rw [hSwap]
  have hInner (n : ℤ) (hn : n ∈ I_Z) :
      ∑ d ∈ H_Z, star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ))) =
        star (∑ m ∈ I_Z, u m * eC (((ξ : ℝ) / (R : ℝ)) * (m : ℝ))) := by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
    have hSub : I_Z.image (fun m => m - n) ⊆ H_Z := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmZ⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hImg :
        star (∑ m ∈ I_Z, u m * eC (((ξ : ℝ) / (R : ℝ)) * (m : ℝ))) =
          ∑ d ∈ I_Z.image (fun m => m - n),
            star (u (n + d)) * eC (-(((ξ : ℝ) / (R : ℝ)) * ((n + d : ℤ) : ℝ))) := by
      rw [Complex.star_def, map_sum, Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← Complex.star_def, ← eC_neg, add_sub_cancel]
    rw [hImg]
    refine (Finset.sum_subset hSub fun d _ hdNot => ?_).symm
    have hNotIZ : n + d ∉ I_Z := fun hMem =>
      hdNot (Finset.mem_image.mpr ⟨n + d, hMem, add_sub_cancel_left n d⟩)
    rw [hSupp _ hNotIZ, star_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun n hn => congrArg _ (hInner n hn)), ← Finset.sum_mul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Single finite Parseval bound (`R = 2 Z + 1`): `∑_{|d|<Z} |R_u(d)|² ≤ η² Z³`. -/
theorem sum_sq_norm_autocorr_le_of_fourier_bound {Z : ℕ} {η : ℝ} (hZ : 1 ≤ Z)
    {u : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0)
    (hU1 : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖u n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), u n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    ∑ d ∈ Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1), ‖autocorr Z u d‖ ^ 2 ≤
      η ^ 2 * (Z : ℝ) ^ 3 := by
  let R := 2 * Z + 1
  let H_Z := Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1)
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hSubH : H_Z ⊆ Finset.Icc (1 - (Z : ℤ)) (1 - (Z : ℤ) + (R : ℤ) - 1) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
    dsimp [R]; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hSubI : I_Z ⊆ Finset.Icc (1 : ℤ) (1 + (R : ℤ) - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    dsimp [R]; exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hP1 := dftR_parseval hR1 hSubH (autocorr Z u)
  have hP2 := dftR_parseval hR1 hSubI (fun n => star (u n))
  have hNormEq (ξ : ℕ) :
      ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ =
        ‖dftR R I_Z (fun n => star (u n)) ξ‖ := by
    have hStar : star (∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))) =
        dftR R I_Z (fun n => star (u n)) ξ := by
      unfold dftR
      rw [Complex.star_def, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, ← Complex.star_def, ← eC_neg]
      congr 2; ring
    rw [← norm_star, hStar]
  have hL2Sum :
      ∑ ξ ∈ Finset.range R, ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 ≤
        (R : ℝ) * (Z : ℝ) := by
    simp_rw [hNormEq]
    rw [hP2]
    refine mul_le_mul_of_nonneg_left ?_ hRPos.le
    calc
      ∑ n ∈ I_Z, ‖star (u n)‖ ^ 2 ≤ ∑ _n ∈ I_Z, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_star]
            have h1 := pow_le_pow_left₀ (norm_nonneg (u n)) (hU1 n hn) 2
            simpa using h1
      _ = (Z : ℝ) := by
            have hCard : I_Z.card = Z := by dsimp [I_Z]; rw [Int.card_Icc]; omega
            simp [hCard]
  have h4Sum :
      ∑ ξ ∈ Finset.range R, ‖dftR R H_Z (autocorr Z u) ξ‖ ^ 2 ≤
        (η * (Z : ℝ)) ^ 2 * ((R : ℝ) * (Z : ℝ)) := by
    calc
      ∑ ξ ∈ Finset.range R, ‖dftR R H_Z (autocorr Z u) ξ‖ ^ 2
          = ∑ ξ ∈ Finset.range R,
              ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 *
                ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [dftR_autocorr_eq hSupp ξ, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg _), sq]
      _ ≤ ∑ ξ ∈ Finset.range R,
            (η * (Z : ℝ)) ^ 2 *
              ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (norm_nonneg _) (hF ((ξ : ℝ) / (R : ℝ))) 2
      _ = (η * (Z : ℝ)) ^ 2 *
            ∑ ξ ∈ Finset.range R, ‖∑ n ∈ I_Z, u n * eC (((ξ : ℝ) / (R : ℝ)) * (n : ℝ))‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ (η * (Z : ℝ)) ^ 2 * ((R : ℝ) * (Z : ℝ)) :=
            mul_le_mul_of_nonneg_left hL2Sum (sq_nonneg _)
  rw [hP1] at h4Sum
  calc
    ∑ d ∈ H_Z, ‖autocorr Z u d‖ ^ 2
        = (R : ℝ)⁻¹ * ((R : ℝ) * ∑ d ∈ H_Z, ‖autocorr Z u d‖ ^ 2) := by field_simp [hRPos.ne']
    _ ≤ (R : ℝ)⁻¹ * ((η * (Z : ℝ)) ^ 2 * ((R : ℝ) * (Z : ℝ))) :=
          mul_le_mul_of_nonneg_left h4Sum (inv_nonneg.mpr hRPos.le)
    _ = η ^ 2 * (Z : ℝ) ^ 3 := by field_simp [hRPos.ne']

/-- Combined Step 4 energy bound: `∑_{|h|<Z} ‖boxAvg q H₀ F_h‖₂² ≤ η² Z³ / H₀`. -/
theorem sum_boxAvg_diff_l2_le_of_fourier_bound {Z q H₀ : ℕ} {η : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH₀ : 1 ≤ H₀)
    {u : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → u n = 0)
    (hU1 : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖u n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), u n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    ∑ h ∈ Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1),
        ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ),
          ‖boxAvg q H₀ (fun n => u n * star (u (n + h))) x‖ ^ 2 ≤
      η ^ 2 * (Z : ℝ) ^ 3 / (H₀ : ℝ) := by
  rw [sum_boxAvg_diff_l2_eq_autocorr hSupp]
  calc
    ((H₀ : ℝ) ^ 2)⁻¹ *
        ∑ s ∈ Finset.Icc 1 H₀, ∑ t ∈ Finset.Icc 1 H₀,
          ‖autocorr Z u ((q : ℤ) * ((t : ℤ) - (s : ℤ)))‖ ^ 2
        ≤ (H₀ : ℝ)⁻¹ * ∑ d ∈ Finset.Icc (1 - (Z : ℤ)) ((Z : ℤ) - 1), ‖autocorr Z u d‖ ^ 2 :=
          sum_autocorr_step_le hq hH₀ hSupp
    _ ≤ (H₀ : ℝ)⁻¹ * (η ^ 2 * (Z : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (sum_sq_norm_autocorr_le_of_fourier_bound hZ hSupp hU1 hF)
            (inv_nonneg.mpr (Nat.cast_nonneg H₀))
    _ = η ^ 2 * (Z : ℝ) ^ 3 / (H₀ : ℝ) := by ring

/-! ### 2. Slow-Lipschitz to Box-Average Bridge and `L²` Reblocking -/

/-- Astra `0957Z` bridge: any `1`-bounded `(q, L)`-step-Lipschitz correlator `ψ` of `F`
immediately yields a box-average `L²` lower bound on any window `H₀` with `H₀ L ≤ γ / 2`. -/
lemma boxAvg_l2_of_stepLipschitz_corr {Z q H₀ : ℕ} {L γ : ℝ}
    (hZ : 1 ≤ Z) (hH₀ : 1 ≤ H₀) (hγ : 0 ≤ γ)
    {F ψ : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F n = 0)
    (hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖F n‖ ≤ 1)
    (hψ1 : ∀ n : ℤ, ‖ψ n‖ ≤ 1)
    (hLip : IsStepLipschitz q L ψ)
    (hCorr : γ * (Z : ℝ) ≤ ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), F n * ψ n‖)
    (hStep : (H₀ : ℝ) * L ≤ γ / 2) :
    γ ^ 2 * (Z : ℝ) ^ 2 / (4 * ((Z : ℝ) + (q : ℝ) * (H₀ : ℝ))) ≤
      ∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ), ‖boxAvg q H₀ F x‖ ^ 2 := by
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  let S_A := Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ)
  have hH₀Pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  have hCardSA : (S_A.card : ℝ) = (Z : ℝ) + (q : ℝ) * (H₀ : ℝ) := by
    have hC : S_A.card = Z + q * H₀ := by
      dsimp [S_A]; rw [Int.card_Icc]; omega
    exact_mod_cast hC
  have hCardPos : (0 : ℝ) < (S_A.card : ℝ) := by
    rw [hCardSA]
    have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    positivity
  have hAvgRewrite :
      ∑ x ∈ S_A, boxAvg q H₀ F x * ψ x =
        ∑ n ∈ I_Z, F n * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H₀, ψ (n - (q : ℤ) * (s : ℤ))) := by
    unfold boxAvg
    calc
      ∑ x ∈ S_A, ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H₀, F (x + (q : ℤ) * (s : ℤ))) * ψ x
          = (((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ s ∈ Finset.Icc 1 H₀, ∑ x ∈ S_A, F (x + (q : ℤ) * (s : ℤ)) * ψ x := by
            have h1 :
                ∑ x ∈ S_A,
                    ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H₀, F (x + (q : ℤ) * (s : ℤ))) * ψ x =
                  (((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
                    ∑ x ∈ S_A, ∑ s ∈ Finset.Icc 1 H₀, F (x + (q : ℤ) * (s : ℤ)) * ψ x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [mul_assoc, Finset.sum_mul]
            rw [h1, Finset.sum_comm]
      _ = (((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ s ∈ Finset.Icc 1 H₀, ∑ n ∈ I_Z, F n * ψ (n - (q : ℤ) * (s : ℤ)) := by
            congr 1
            refine Finset.sum_congr rfl fun s hs => ?_
            rcases Finset.mem_Icc.mp hs with ⟨hs1, hsH⟩
            have hSub : I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)) ⊆ S_A := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
              rcases Finset.mem_Icc.mp hn with ⟨hn1, hnZ⟩
              have hqs : (q : ℤ) * (s : ℤ) ≤ (q : ℤ) * (H₀ : ℤ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hsH) (Nat.cast_nonneg q)
              have hqs0 : (0 : ℤ) ≤ (q : ℤ) * (s : ℤ) := by positivity
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hImg :
                ∑ n ∈ I_Z, F n * ψ (n - (q : ℤ) * (s : ℤ)) =
                  ∑ x ∈ I_Z.image (fun n => n - (q : ℤ) * (s : ℤ)),
                    F (x + (q : ℤ) * (s : ℤ)) * ψ x := by
              rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [sub_add_cancel]
            rw [hImg]
            refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
            have hNotIZ : x + (q : ℤ) * (s : ℤ) ∉ I_Z := fun hMem =>
              hxNot (Finset.mem_image.mpr ⟨x + (q : ℤ) * (s : ℤ), hMem, add_sub_cancel_right _ _⟩)
            rw [hSupp _ hNotIZ, zero_mul]
      _ = ∑ n ∈ I_Z, F n * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ s ∈ Finset.Icc 1 H₀, ψ (n - (q : ℤ) * (s : ℤ))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum]; ring
  have hDiff :
      ‖(∑ x ∈ S_A, boxAvg q H₀ F x * ψ x) - (∑ n ∈ I_Z, F n * ψ n)‖ ≤
        (Z : ℝ) * ((H₀ : ℝ) * L) := by
    rw [hAvgRewrite, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hLip 0)
    calc
      ∑ n ∈ I_Z,
          ‖F n * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H₀, ψ (n - (q : ℤ) * (s : ℤ))) -
            F n * ψ n‖
          ≤ ∑ _n ∈ I_Z, ((H₀ : ℝ) * L) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hOne : ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ _s ∈ Finset.Icc 1 H₀, ψ n) = ψ n := by
              have hCard : (Finset.Icc 1 H₀).card = H₀ := by rw [Nat.card_Icc]; omega
              simp only [Finset.sum_const, hCard, nsmul_eq_mul]
              have hH₀NeC : (H₀ : ℂ) ≠ 0 := by exact_mod_cast hH₀Pos.ne'
              rw [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hH₀NeC,
                one_mul]
            have hFac :
                F n * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ s ∈ Finset.Icc 1 H₀, ψ (n - (q : ℤ) * (s : ℤ))) -
                  F n * ψ n =
                F n * ((((H₀ : ℝ)⁻¹ : ℝ) : ℂ) *
                  ∑ s ∈ Finset.Icc 1 H₀, (ψ (n - (q : ℤ) * (s : ℤ)) - ψ n)) := by
              rw [Finset.sum_sub_distrib, mul_sub, hOne, mul_sub]
            rw [hFac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr hH₀Pos.le)]
            have hInnerBound :
                (H₀ : ℝ)⁻¹ * ‖∑ s ∈ Finset.Icc 1 H₀, (ψ (n - (q : ℤ) * (s : ℤ)) - ψ n)‖ ≤
                  (H₀ : ℝ) * L := by
              calc
                (H₀ : ℝ)⁻¹ * ‖∑ s ∈ Finset.Icc 1 H₀, (ψ (n - (q : ℤ) * (s : ℤ)) - ψ n)‖
                    ≤ (H₀ : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 H₀, ‖ψ (n - (q : ℤ) * (s : ℤ)) - ψ n‖ :=
                      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hH₀Pos.le)
                _ ≤ (H₀ : ℝ)⁻¹ * ∑ _s ∈ Finset.Icc 1 H₀, ((H₀ : ℝ) * L) := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_)
                        (inv_nonneg.mpr hH₀Pos.le)
                      rcases Finset.mem_Icc.mp hs with ⟨_, hsH⟩
                      have hLipS := isStepLipschitz_mul_nat (m := s) hLip (n - (q : ℤ) * (s : ℤ))
                      have hArg : n - (q : ℤ) * (s : ℤ) + ((s * q : ℕ) : ℤ) = n := by
                        push_cast; ring
                      rw [hArg, norm_sub_rev] at hLipS
                      exact hLipS.trans
                        (mul_le_mul_of_nonneg_right (by exact_mod_cast hsH) hL0)
                _ = (H₀ : ℝ) * L := by
                      have hCard : (Finset.Icc 1 H₀).card = H₀ := by rw [Nat.card_Icc]; omega
                      simp only [Finset.sum_const, hCard, nsmul_eq_mul]
                      field_simp [hH₀Pos.ne']
            exact (mul_le_mul_of_nonneg_left hInnerBound (norm_nonneg (F n))).trans
              (mul_le_of_le_one_left (mul_nonneg hH₀Pos.le hL0) (hF1 n hn))
      _ = (Z : ℝ) * ((H₀ : ℝ) * L) := by
            have hCard : I_Z.card = Z := by dsimp [I_Z]; rw [Int.card_Icc]; omega
            simp [hCard]
  have hBoxCorr : (γ / 2) * (Z : ℝ) ≤ ‖∑ x ∈ S_A, boxAvg q H₀ F x * ψ x‖ := by
    have hTri :
        ‖∑ n ∈ I_Z, F n * ψ n‖ - ‖∑ x ∈ S_A, boxAvg q H₀ F x * ψ x‖ ≤
          ‖(∑ x ∈ S_A, boxAvg q H₀ F x * ψ x) - (∑ n ∈ I_Z, F n * ψ n)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hErr : (Z : ℝ) * ((H₀ : ℝ) * L) ≤ (γ / 2) * (Z : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg Z)
      linarith
    linarith
  have hCS :
      ‖∑ x ∈ S_A, boxAvg q H₀ F x * ψ x‖ ^ 2 ≤
        (S_A.card : ℝ) * ∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ ^ 2 := by
    have h1 : ‖∑ x ∈ S_A, boxAvg q H₀ F x * ψ x‖ ≤ ∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ * 1 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (hψ1 x)
    calc
      ‖∑ x ∈ S_A, boxAvg q H₀ F x * ψ x‖ ^ 2
          ≤ (∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ * 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ ^ 2) * (∑ _x ∈ S_A, (1 : ℝ) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (S_A.card : ℝ) * ∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ ^ 2 := by simp [mul_comm]
  have hSq : γ ^ 2 * (Z : ℝ) ^ 2 / 4 ≤ (S_A.card : ℝ) * ∑ x ∈ S_A, ‖boxAvg q H₀ F x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hBoxCorr 2
    have h2 : ((γ / 2) * (Z : ℝ)) ^ 2 = γ ^ 2 * (Z : ℝ) ^ 2 / 4 := by ring
    linarith [h1.trans hCS]
  rw [hCardSA] at hSq hCardPos
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma sqrt_sum_sq_norm_add_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    Real.sqrt (∑ x ∈ S, ‖a x + b x‖ ^ 2) ≤
      Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) + Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2) := by
  have hA0 : 0 ≤ ∑ x ∈ S, ‖a x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ x ∈ S, ‖b x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : ∑ x ∈ S, ‖a x‖ * ‖b x‖ ≤
      Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) * Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖a x‖) (fun x => ‖b x‖)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul hA0] at h2
    exact h2
  have hSq :
      ∑ x ∈ S, ‖a x + b x‖ ^ 2 ≤
        (Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) + Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2)) ^ 2 := by
    calc
      ∑ x ∈ S, ‖a x + b x‖ ^ 2 ≤ ∑ x ∈ S, (‖a x‖ + ‖b x‖) ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (∑ x ∈ S, ‖a x‖ ^ 2) + 2 * (∑ x ∈ S, ‖a x‖ * ‖b x‖) + (∑ x ∈ S, ‖b x‖ ^ 2) := by
        have hExp : ∀ x ∈ S, (‖a x‖ + ‖b x‖) ^ 2 = ‖a x‖ ^ 2 + 2 * (‖a x‖ * ‖b x‖) + ‖b x‖ ^ 2 :=
          fun x _ => by ring
        rw [Finset.sum_congr rfl hExp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ x ∈ S, ‖a x‖ ^ 2) +
            2 * (Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) * Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2)) +
            (∑ x ∈ S, ‖b x‖ ^ 2) := by linarith
      _ = (Real.sqrt (∑ x ∈ S, ‖a x‖ ^ 2) + Real.sqrt (∑ x ∈ S, ‖b x‖ ^ 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
  have hRoot := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hRoot

private lemma sqrt_sum_sq_norm_sum_le {ι κ : Type*} (S : Finset ι) (T : Finset κ) (g : κ → ι → ℂ) :
    Real.sqrt (∑ x ∈ S, ‖∑ i ∈ T, g i x‖ ^ 2) ≤
      ∑ i ∈ T, Real.sqrt (∑ x ∈ S, ‖g i x‖ ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (sqrt_sum_sq_norm_add_le S (g a) (fun x => ∑ i ∈ T, g i x)).trans
      (add_le_add le_rfl ih)

/-- Exact `L²` reblocking lemma (Astra `0956Z` Step 3):
`‖boxAvg q H F‖₂ ≤ ‖boxAvg q H₀ F‖₂ + (H₀ / H) √Z` for any `1 ≤ H₀ ≤ H`. -/
lemma boxAvg_reblock_l2_le {Z q H₀ H : ℕ} (hH₀ : 1 ≤ H₀) (hHle : H₀ ≤ H)
    {F : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → F n = 0)
    (hF1 : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖F n‖ ≤ 1) :
    Real.sqrt (∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H F x‖ ^ 2) ≤
      Real.sqrt (∑ x ∈ Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ), ‖boxAvg q H₀ F x‖ ^ 2) +
      ((H₀ : ℝ) / (H : ℝ)) * Real.sqrt (Z : ℝ) := by
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  let S_H := Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)
  let S_0 := Finset.Icc (1 - (q : ℤ) * (H₀ : ℤ)) (Z : ℤ)
  let m : ℕ := H / H₀
  let r : ℕ := H % H₀
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hH₀pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (show 0 < H₀ by omega)
  have hmH : m * H₀ + r = H := by
    have h1 := Nat.div_add_mod H H₀
    dsimp [m, r]; rw [Nat.mul_comm]; exact h1
  have hrLt : r < H₀ := Nat.mod_lt H (by omega)
  have hDecomp (x : ℤ) :
      boxAvg q H F x =
        ((((H : ℝ)⁻¹ : ℝ) : ℂ) * (H₀ : ℂ)) *
          (∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))) +
        (((H : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))) := by
    unfold boxAvg
    have hBlocks : ∀ k : ℕ,
        ∑ s ∈ Finset.Icc 1 (k * H₀), F (x + (q : ℤ) * (s : ℤ)) =
          ∑ b ∈ Finset.range k,
            ∑ t ∈ Finset.Icc 1 H₀, F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ) + (q : ℤ) * (t : ℤ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hSucc : (k + 1) * H₀ = k * H₀ + H₀ := by ring
        have hSplitIcc :
            Finset.Icc 1 ((k + 1) * H₀) =
              Finset.Icc 1 (k * H₀) ∪ Finset.Icc (k * H₀ + 1) ((k + 1) * H₀) := by
          ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hDisj : Disjoint (Finset.Icc 1 (k * H₀)) (Finset.Icc (k * H₀ + 1) ((k + 1) * H₀)) := by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          rw [Finset.mem_Icc] at hs1 hs2; omega
        rw [hSplitIcc, Finset.sum_union hDisj, ih, Finset.sum_range_succ]
        congr 1
        have hShift :
            Finset.Icc (k * H₀ + 1) ((k + 1) * H₀) =
              (Finset.Icc 1 H₀).image (fun t => k * H₀ + t) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨s - k * H₀, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
            omega
        rw [hShift, Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1; push_cast; ring
    have hSplitAll :
        Finset.Icc 1 H = Finset.Icc 1 (m * H₀) ∪ Finset.Icc (m * H₀ + 1) H := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hDisjAll : Disjoint (Finset.Icc 1 (m * H₀)) (Finset.Icc (m * H₀ + 1) H) := by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      rw [Finset.mem_Icc] at hs1 hs2; omega
    rw [hSplitAll, Finset.sum_union hDisjAll, hBlocks m, mul_add]
    congr 1
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hH₀NeC : (H₀ : ℂ) ≠ 0 := by exact_mod_cast hH₀pos.ne'
    rw [← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hH₀NeC, one_mul]
  have hShiftBox (b : ℕ) (hb : b ∈ Finset.range m) :
      ∑ x ∈ S_H, ‖boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2 =
        ∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2 := by
    have hbm : b < m := Finset.mem_range.mp hb
    have hBound : b * H₀ + H₀ ≤ H := by
      have h1 : (b + 1) * H₀ ≤ m * H₀ := Nat.mul_le_mul_right H₀ (Nat.succ_le_of_lt hbm)
      have h2 : (b + 1) * H₀ = b * H₀ + H₀ := by ring
      omega
    let d : ℤ := (q : ℤ) * ((b * H₀ : ℕ) : ℤ)
    have hSub : S_0.image (fun y => y - d) ⊆ S_H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_Icc.mp hy with ⟨hy1, hyZ⟩
      have hd0 : (0 : ℤ) ≤ d := by dsimp [d]; positivity
      have hdSum : (q : ℤ) * (H₀ : ℤ) + d ≤ (q : ℤ) * (H : ℤ) := by
        have hEq : (q : ℤ) * (H₀ : ℤ) + d = (q : ℤ) * (((b * H₀ + H₀ : ℕ) : ℤ)) := by
          dsimp [d]; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hBound) (Nat.cast_nonneg q)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hImg :
        ∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2 =
          ∑ x ∈ S_0.image (fun y => y - d), ‖boxAvg q H₀ F (x + d)‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sub_add_cancel]
    rw [hImg]
    refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
    have hNotS0 : x + d ∉ S_0 := fun hMem =>
      hxNot (Finset.mem_image.mpr ⟨x + d, hMem, add_sub_cancel_right _ _⟩)
    have hZero : boxAvg q H₀ F (x + d) = 0 := by
      unfold boxAvg
      rw [Finset.sum_eq_zero, mul_zero]
      intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htH⟩
      have hNotIZ : x + d + (q : ℤ) * (t : ℤ) ∉ I_Z := by
        intro hMem
        rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
        have hqt : (q : ℤ) * (t : ℤ) ≤ (q : ℤ) * (H₀ : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast htH) (Nat.cast_nonneg q)
        have hqt0 : (0 : ℤ) ≤ (q : ℤ) * (t : ℤ) := by positivity
        exact hNotS0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact hSupp _ hNotIZ
    rw [hZero, norm_zero, zero_pow two_ne_zero]
  have hShiftF (s : ℕ) (hs : s ∈ Finset.Icc (m * H₀ + 1) H) :
      ∑ x ∈ S_H, ‖F (x + (q : ℤ) * (s : ℤ))‖ ^ 2 ≤ (Z : ℝ) := by
    rcases Finset.mem_Icc.mp hs with ⟨_, hsH⟩
    let d : ℤ := (q : ℤ) * (s : ℤ)
    have hSub : I_Z.image (fun y => y - d) ⊆ S_H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_Icc.mp hy with ⟨hy1, hyZ⟩
      have hd0 : (0 : ℤ) ≤ d := by dsimp [d]; positivity
      have hdH : d ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsH) (Nat.cast_nonneg q)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hEq :
        ∑ x ∈ S_H, ‖F (x + d)‖ ^ 2 = ∑ y ∈ I_Z, ‖F y‖ ^ 2 := by
      have hImg : ∑ y ∈ I_Z, ‖F y‖ ^ 2 = ∑ x ∈ I_Z.image (fun y => y - d), ‖F (x + d)‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sub_add_cancel]
      rw [hImg]
      refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
      have hNotIZ : x + d ∉ I_Z := fun hMem =>
        hxNot (Finset.mem_image.mpr ⟨x + d, hMem, add_sub_cancel_right _ _⟩)
      rw [hSupp _ hNotIZ, norm_zero, zero_pow two_ne_zero]
    rw [hEq]
    calc
      ∑ y ∈ I_Z, ‖F y‖ ^ 2 ≤ ∑ _y ∈ I_Z, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have h1 := pow_le_pow_left₀ (norm_nonneg (F y)) (hF1 y hy) 2
        simpa using h1
      _ = (Z : ℝ) := by
        have hCard : I_Z.card = Z := by dsimp [I_Z]; rw [Int.card_Icc]; omega
        simp [hCard]
  have hMain1 :
      Real.sqrt (∑ x ∈ S_H,
          ‖((((H : ℝ)⁻¹ : ℝ) : ℂ) * (H₀ : ℂ)) *
            ∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2) ≤
        Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2) := by
    have hFactor :
        ∑ x ∈ S_H,
            ‖((((H : ℝ)⁻¹ : ℝ) : ℂ) * (H₀ : ℂ)) *
              ∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2 =
          ((H₀ : ℝ) / (H : ℝ)) ^ 2 *
            ∑ x ∈ S_H, ‖∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, mul_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hHpos.le), Complex.norm_natCast]
      congr 1; ring
    rw [hFactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hH₀pos.le hHpos.le)]
    have hSumLe := sqrt_sum_sq_norm_sum_le S_H (Finset.range m)
      (fun b x => boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ)))
    have hEval :
        ∑ b ∈ Finset.range m,
            Real.sqrt (∑ x ∈ S_H, ‖boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2) =
          (m : ℝ) * Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2) := by
      have hCong := Finset.sum_congr rfl fun b hb => congrArg Real.sqrt (hShiftBox b hb)
      rw [hCong, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hEval] at hSumLe
    have hmH₀Le : (m : ℝ) * (H₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show m * H₀ ≤ H by omega)
    calc
      ((H₀ : ℝ) / (H : ℝ)) *
          Real.sqrt (∑ x ∈ S_H,
            ‖∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2)
          ≤ ((H₀ : ℝ) / (H : ℝ)) * ((m : ℝ) * Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hSumLe (div_nonneg hH₀pos.le hHpos.le)
      _ = (((m : ℝ) * (H₀ : ℝ)) / (H : ℝ)) * Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2) := by ring
      _ ≤ 1 * Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2) :=
            mul_le_mul_of_nonneg_right ((div_le_one hHpos).mpr hmH₀Le) (Real.sqrt_nonneg _)
      _ = Real.sqrt (∑ y ∈ S_0, ‖boxAvg q H₀ F y‖ ^ 2) := one_mul _
  have hMain2 :
      Real.sqrt (∑ x ∈ S_H,
          ‖(((H : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))‖ ^ 2) ≤
        ((H₀ : ℝ) / (H : ℝ)) * Real.sqrt (Z : ℝ) := by
    have hFactor :
        ∑ x ∈ S_H,
            ‖(((H : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))‖ ^ 2 =
          ((H : ℝ)⁻¹) ^ 2 *
            ∑ x ∈ S_H, ‖∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hHpos.le)]
    rw [hFactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hHpos.le)]
    have hSumLe := sqrt_sum_sq_norm_sum_le S_H (Finset.Icc (m * H₀ + 1) H)
      (fun s x => F (x + (q : ℤ) * (s : ℤ)))
    have hTail :
        ∑ s ∈ Finset.Icc (m * H₀ + 1) H, Real.sqrt (∑ x ∈ S_H, ‖F (x + (q : ℤ) * (s : ℤ))‖ ^ 2) ≤
          (H₀ : ℝ) * Real.sqrt (Z : ℝ) := by
      calc
        ∑ s ∈ Finset.Icc (m * H₀ + 1) H, Real.sqrt (∑ x ∈ S_H, ‖F (x + (q : ℤ) * (s : ℤ))‖ ^ 2)
            ≤ ∑ _s ∈ Finset.Icc (m * H₀ + 1) H, Real.sqrt (Z : ℝ) :=
              Finset.sum_le_sum fun s hs => Real.sqrt_le_sqrt (hShiftF s hs)
        _ = ((Finset.Icc (m * H₀ + 1) H).card : ℝ) * Real.sqrt (Z : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (H₀ : ℝ) * Real.sqrt (Z : ℝ) := by
              have hCard : (Finset.Icc (m * H₀ + 1) H).card ≤ H₀ := by rw [Nat.card_Icc]; omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (Real.sqrt_nonneg _)
    calc
      (H : ℝ)⁻¹ * Real.sqrt (∑ x ∈ S_H, ‖∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))‖ ^ 2)
          ≤ (H : ℝ)⁻¹ * ((H₀ : ℝ) * Real.sqrt (Z : ℝ)) :=
            mul_le_mul_of_nonneg_left (hSumLe.trans hTail) (inv_nonneg.mpr hHpos.le)
      _ = ((H₀ : ℝ) / (H : ℝ)) * Real.sqrt (Z : ℝ) := by ring
  have hTri :
      Real.sqrt (∑ x ∈ S_H, ‖boxAvg q H F x‖ ^ 2) ≤
        Real.sqrt (∑ x ∈ S_H,
          ‖((((H : ℝ)⁻¹ : ℝ) : ℂ) * (H₀ : ℂ)) *
            ∑ b ∈ Finset.range m, boxAvg q H₀ F (x + (q : ℤ) * ((b * H₀ : ℕ) : ℤ))‖ ^ 2) +
        Real.sqrt (∑ x ∈ S_H,
          ‖(((H : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ s ∈ Finset.Icc (m * H₀ + 1) H, F (x + (q : ℤ) * (s : ℤ))‖ ^ 2) := by
    have hEq := Finset.sum_congr rfl fun x (_ : x ∈ S_H) => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hDecomp x)
    rw [hEq]
    exact sqrt_sum_sq_norm_add_le S_H _ _
  exact hTri.trans (add_le_add hMain1 hMain2)

end

end Conjectures.Goldbach.Ogp07.PeluseExt
