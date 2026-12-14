import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseIterate
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseTable
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.MertensGrid

/-! The upper estimate for the loss of an omitted initial segment of even length. -/
noncomputable section
namespace Wang2.Reverse

open Finset Filter WangSieve Dyadic2k.RI

theorem reverse_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ {η a s : ℝ} {P : Finset ℕ} {d : ℕ},
      η ≤ δ/8 → 0 < a → a ≤ 1/2 → 2 ≤ s → s ≤ 3 →
      (∀ p ∈ P, Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d) →
      (∀ p ∈ band η a N, (p:ℝ) < (N:ℝ)^a → p ∈ P) →
      0 < d → (d:ℝ) ≤ (N:ℝ)^(s*a-δ) →
      oddTotientMass (d+1) (rosserArithmeticWeight P (d+1) false)
        ≤ rosserDensityProduct P * ((3.563 * Real.log (s-1) + 0.007) / s) := by
  obtain ⟨K,X,Y,ht,hb⟩ := certificate
  obtain ⟨ε,hε,he⟩ := ht.margin
  filter_upwards [strip_bound K ht.hk hδ hε, eventually_gt_atTop 1] with
    N hs hN η a s P d hη ha _ha' h2 h3 hP hfull hd hlevel
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨i,hi,hik,hval⟩ := hb s h2 h3
  have hi0 : 0 < i := lt_of_lt_of_le (Nat.mul_pos (by decide) ht.hk) (mem_Icc.mp hi).1
  have hcut : s*a*K/i ≤ a := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < i)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hik ha.le]
  have hw : Window N K i d δ (s*a) P := by
    refine ⟨hd,hlevel,?_⟩
    intro p hp hp'
    obtain ⟨hpr,ho,hnd,hl,_⟩ := band_mem.mp hp
    have hlow := (Real.rpow_le_rpow_of_exponent_le hN'.le hη).trans_lt hl
    have hhigh := hp'.trans_le (Real.rpow_le_rpow_of_exponent_le hN'.le hcut)
    exact hfull p (band_mem.mpr ⟨hpr,ho,hnd,hlow,hhigh.le⟩) hhigh
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := ⟨(hP p h).1,(hP p h).2.1⟩
  have hv := (iterate hN' hδ ht he hs hp).1 i hi hw (fun p h => (hP p h).2.2)
  refine le_trans (b := rosserDensityProduct P * (1 - X i)) ?_
    (mul_le_mul_of_nonneg_left ?_ (V_nonneg hp))
  · change mass false d P ≤ _
    linarith only [hv]
  · rw [le_div_iff₀ (by linarith : 0 < s),mul_comm]
    exact hval

end Wang2.Reverse
