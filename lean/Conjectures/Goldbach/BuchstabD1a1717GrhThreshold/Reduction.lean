import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Order

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Reduction.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Reduction -/
section

/-! Reduction of a rectangular prime sum by the six Vaughan components.
The sparse comparison follows BB.Count.proper_remove in
PortWangSieveSbbSameBandPairLowerPremise.HBTheta (Goldbach-Proofs, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter BB.Blocks
open Wang2.Pack (Weight save clean)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Wedge717

private lemma tame_mang (H : ℕ) : Tame H 1 0 vonMangoldt :=
  Wang2.Count.tame_mangoldt H

private lemma tame_theta (H : ℕ) : Tame H 1 0 BB.Count.thetaWeight :=
  (tame_mang H).kept Nat.Prime

private lemma tame_smooth {H : ℕ} (L a b : ℕ) {F : Weight}
    (h : Tame H 1 0 F) : Tame H 1 0 (smooth L a b F) :=
  (h.kept _).kept _

theorem theta_single {H L a b : ℕ} (hl : 16 ≤ Real.log H) :
    Single H a b (smooth L a b BB.Count.thetaWeight) :=
  ⟨(tame_smooth L a b (tame_theta H)).increase (by linarith) (by decide) (by decide),
    fun _ hn => (cut_mem hn).1⟩

theorem piece_single {H L a b : ℕ} {F : Weight}
    (hl : 16 ≤ Real.log H) (hp : Piece H L F) : Single H a b (cut a b F) := by
  have h : 1 ≤ Real.log H := by linarith
  have tμ := tame_smooth L 0 (low H) (basic_tame h .mob)
  have tΛ := tame_smooth L 0 (low H) (tame_mang H)
  have tU : Tame H 1 0 (clean L (basic .plain)) := (basic_tame h .plain).kept _
  have tb (i : Kind) : Tame H 1 0 (big H L (basic i)) :=
    tame_smooth L (high H) H (basic_tame h i)
  refine ⟨?_,fun _ hn => (cut_mem hn).1⟩
  suffices hm : Tame H 3 2 F from hm.kept _
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((central_tame h L .loga).mul tμ).increase h (by decide) (by decide)
  · exact (central_tame h L .plain).mul (tΛ.mul tμ)
  · exact (central_tame h L .mob).mul (tU.mul (tame_smooth L (low H) H (tame_theta H)))
  · exact (tame_smooth L (low H) (high H) (tame_theta H)).mul (tU.mul (tb .mob))
  · exact ((tb .loga).mul tμ).increase h (by decide) (by decide)
  · exact (tb .plain).mul (tΛ.mul tμ)

private lemma six {u v x y r s T : ℝ} (hu : |u| ≤ T) (hv : |v| ≤ T)
    (hx : |x| ≤ T) (hy : |y| ≤ T) (hr : |r| ≤ T) (hs : |s| ≤ T) :
    |(u + v) - (x + y) + (r + s)| ≤ 6*T := by
  have hs₁ := (abs_add_le _ _).trans (add_le_add hu hv)
  have hs₂ := (abs_add_le _ _).trans (add_le_add hx hy)
  have hs₃ := (abs_add_le _ _).trans (add_le_add hr hs)
  have hs₄ := (abs_sub _ _).trans (add_le_add hs₁ hs₂)
  exact (abs_add_le _ _).trans ((add_le_add hs₄ hs₃).trans_eq (by ring))

private lemma six_pieces {H L : ℕ} {f : Weight → ℝ} {T : ℝ}
    (hp : ∀ F, Piece H L F → |f F| ≤ T) :
    |(f (m1 H L)+f (w1 H L)) - (f (m2 H L)+f (w2 H L)) +
      (f (m3 H L)+f (m4 H L))| ≤ 6*T := by
  apply six <;> apply hp <;> simp [Piece]

private lemma tame_model {H : ℕ} (hl : 16 ≤ Real.log H) (L a b : ℕ) :
    Tame H 4 2 (model H L a b) := by
  intro n hn
  simp only [model,add_apply,sub_apply]
  refine (six_pieces (H:=H) (L:=L) (f:=fun F => cut a b F n)
    (fun _ hf => (piece_single hl hf).1 n hn)).trans ?_
  have hp : 0 ≤ Real.log H := by linarith
  exact (mul_le_mul_of_nonneg_right (show 6 ≤ Real.log H by linarith)
    (show 0 ≤ (Real.log H)^3*(n.divisors.card:ℝ)^2 by positivity)).trans_eq (by ring)

private lemma good_divisor {H n m : ℕ} (hn : n ∈ Ioc 0 H)
    (hg : n ∉ exceptional H) (hm : m ∈ n.divisors) : m ∉ exceptional H := by
  intro h
  obtain ⟨_,r,hr,hr'⟩ := mem_filter.mp h
  exact hg (mem_filter.mpr ⟨hn,r,hr.trans (Nat.dvd_of_mem_divisors hm),hr'⟩)

private lemma save_six {H : ℕ} (hl : 16 ≤ Real.log H) (p : ℕ) :
    6 * save H (p+4) ≤ save H (p+1) := by
  have h1 : 1 ≤ Real.log H := by linarith
  refine (mul_le_mul_of_nonneg_left (save_mono h1 (by omega : p+2 ≤ p+4))
    (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 6 ≤ Real.log H by linarith)
    (save_nonneg H (p+2))).trans_eq ?_
  simpa using save_scale (show 0 < Real.log H by linarith) (p+1) 1

theorem reduce (J p : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, BB.Pack.Ready k L J w →
      ∀ a b c d, Rect (2^k) L a b c d → ∀ W, Single (2^k) c d W →
        (∀ F, Piece (2^k) L F → |action (2^k) L w (cut a b F * W)| ≤ save (2^k) (p+4)) →
        |action (2^k) L w (smooth L a b BB.Count.thetaWeight * W)| ≤ save (2^k) p := by
  filter_upwards [exceptional_small (thinPower (p+1)), logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large] with k hcard hl hh L site w hw a b c d rect W hW hpiece
  have : R6Large (2^k) := hh
  have h1 : 1 ≤ Real.log ((2^k:ℕ):ℝ) := by linarith
  have hF := (tame_smooth L a b (tame_theta (2^k))).mul hW.1
  have hG := (tame_model hl L a b).mul hW.1
  have herr : |action (2^k) L w (smooth L a b BB.Count.thetaWeight * W) -
      action (2^k) L w (model (2^k) L a b * W)| ≤ save (2^k) (p+1) := by
    refine sparse site hw hl (hF.increase h1 (by decide) (by decide))
      (hG.increase h1 (by decide) (by decide)) _ hcard ?_
    intro n hn hg
    have hn' : n ∈ Ioc 0 (2^k) :=
      mem_Ioc.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans site.high⟩
    exact BB.Blocks.mul_congr fun m hm => model_eq rect.bl rect.tl
      (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hm,
        (Nat.le_of_dvd (mem_Ioc.mp hn').1 (Nat.dvd_of_mem_divisors hm)).trans
          (mem_Ioc.mp hn').2⟩) (good_divisor hn' hg hm)
  have hmain : |action (2^k) L w (model (2^k) L a b * W)| ≤ save (2^k) (p+1) := by
    simp only [model, add_mul, sub_mul, action_add, action_sub]
    exact (six_pieces (f:=fun F => action (2^k) L w (cut a b F * W)) hpiece).trans
      (save_six hl p)
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add herr hmain).trans (save_join (by linarith) p))

end Wedge717
end

end
