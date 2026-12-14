import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Cells
noncomputable section
open Finset Classical
namespace KcShift95.Major
open KcShiftTII
set_option maxHeartbeats 2000000 in
lemma norm_Gt_pair (x : ℝ) (N : ℤ) (η ψ : ℝ → ℝ)
    (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (A₀ : ℝ) (α β : ℕ → ℂ) (Y : ℕ) (U : Finset ℕ)
    (i : Six) : ‖Gt x N η ψ A₀ α β Y U i‖ ≤
    ‖α i.2.2.1‖*‖α i.2.2.2.1‖*‖β i.2.2.2.2.1‖*‖β i.2.2.2.2.2‖*
    ‖Hmaj x N ψ A₀ Y ((i.2.1 : ℤ)*i.2.2.1*i.2.2.2.2.1-(i.1 : ℤ)*i.2.2.2.1*i.2.2.2.2.2) i.1 i.2.1‖ := by
  unfold Gt
  have hs : ∀ a, 0 ≤ KcSec10.W.setInd U a ∧ KcSec10.W.setInd U a ≤ 1 := fun a =>
    KcSec10.W.zero_one_mem_Icc (KcSec10.W.setInd_mem U a)
  have hr : ‖(((KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 * η ((i.1 : ℝ) / (Y : ℝ)) *
      η ((i.2.1 : ℝ) / (Y : ℝ)) : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have a1 := hs i.1; have a2 := hs i.2.1
    have a3 := hη ((i.1 : ℝ) / (Y : ℝ)); have a4 := hη ((i.2.1 : ℝ) / (Y : ℝ))
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1.1 a2.1) a3.1) a4.1)]
    have : KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 ≤ 1 :=
      KcSec10.W.mul_le_one_aux a1.2 a2.1 a2.2
    have : KcSec10.W.setInd U i.1 * KcSec10.W.setInd U i.2.1 * η ((i.1 : ℝ) / (Y : ℝ)) ≤ 1 :=
      KcSec10.W.mul_le_one_aux this a3.1 a3.2
    exact KcSec10.W.mul_le_one_aux this a4.1 a4.2
  simp only [norm_mul, norm_star]
  calc _ ≤ 1*‖α i.2.2.1‖*‖α i.2.2.2.1‖*‖β i.2.2.2.2.1‖*‖β i.2.2.2.2.2‖*
      ‖Hmaj x N ψ A₀ Y ((i.2.1 : ℤ)*i.2.2.1*i.2.2.2.2.1-(i.1 : ℤ)*i.2.2.2.1*i.2.2.2.2.2) i.1 i.2.1‖ := by gcongr
    _ = _ := by ring
set_option maxHeartbeats 2000000 in
lemma sum_abs_of_pairs (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (A₀ R : ℝ) (I J : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) (U : Finset ℕ) (hR : 0 ≤ R) (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k → 7*lam i ≤ lam (i+1))
    (hp : ∀ a ∈ AY x N k lam Y, ∀ b ∈ AY x N k lam Y,
      (∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
        ‖α m‖*‖α r‖*‖β n‖*‖β s‖*‖Hmaj x N ψ A₀ Y ((b : ℤ)*m*n-(a : ℤ)*r*s) a b‖) ≤ R) :
    (∑ z ∈ sIdx x N k lam I J Y, ‖Gt x N η ψ A₀ α β Y U z‖) ≤
      (4*(Y : ℝ)*Vmass x N k lam)^2*R := by
  let A := AY x N k lam Y
  have hc := HB.card_AY_le (x := x) (N := N) hpos hsep Y
  calc _ ≤ ∑ a ∈ A, ∑ b ∈ A, R := by
        simp only [sIdx,Finset.sum_product]
        apply Finset.sum_le_sum; intro a ha
        apply Finset.sum_le_sum; intro b hb
        apply le_trans _ (hp a ha b hb)
        apply Finset.sum_le_sum; intro m hm
        apply Finset.sum_le_sum; intro r hr
        apply Finset.sum_le_sum; intro n hn
        apply Finset.sum_le_sum; intro s hs
        exact norm_Gt_pair x N η ψ hη A₀ α β Y U (a,b,m,r,n,s)
    _ = (A.card : ℝ)^2*R := by simp; ring
    _ ≤ (4*(Y : ℝ)*Vmass x N k lam)^2*R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) hR

set_option maxHeartbeats 2000000 in
/-- Absolute major mass at the true fixed shift, from the proved fixed-pair Lemma 3.5. -/
lemma abs_major (θ ζ δ C ζβ B A₀ : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hθ2 : θ < 1/2) (hθζ : θ < ζ) (hζ1 : ζ < 1)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hC : 0 < C) (hB : 2 ≤ B) (hA : 0 < A₀) (hk : 1 ≤ k)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (N : ℤ) (hN : N ≠ 0) :
    ∃ Cabs : ℝ, 0 < Cabs ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c d : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam B θ δ C ζ ζβ M₁ M₂ a b c d α β →
    ∀ Y : ℕ, 1 ≤ Y → ∀ U : Finset ℕ,
      (∑ z ∈ sIdx x N k lam (Ioc a b) (Ioc c d) Y, ‖Gt x N η ψ A₀ α β Y U z‖) ≤
      Cabs * Vmass x N k lam ^ 2 * ((M₁ : ℝ)*(M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4*C+3+3*A₀) := by
  obtain ⟨C35,hC35,x35,hx35,h35⟩ := HA.lem35 θ ζ δ C ζβ B k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB hk N hN
  refine ⟨3584*C35,by positivity,max x35 (Real.exp 2),hx35.trans (le_max_left _ _),?_⟩
  intro x hx lam M₁ M₂ a b c d α β hD Y hY U
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) ((le_max_right _ _).trans hx)
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)
  have hpos : 0 < lam 1 := lt_of_lt_of_le (mul_pos (by linarith : 0 < B)
    (Real.log_pos (by linarith : 1 < Real.log x))) hD.1.1
  let R := 224*C35*((M₁ : ℝ)*(M₂ : ℝ))/(Y : ℝ)*Real.log x^(4*C+3+3*A₀)
  have hp : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
      (∑ m ∈ Ioc a b, ∑ r ∈ Ioc a b, ∑ n ∈ Ioc c d, ∑ s ∈ Ioc c d,
        ‖α m‖*‖α r‖*‖β n‖*‖β s‖*‖Hmaj x N ψ A₀ Y ((b' : ℤ)*m*n-(a' : ℤ)*r*s) a' b'‖) ≤ R := by
    intro a' ha b' hb
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    exact KcShift95.Reduction.major_pair_abs_le hψ hN hY (by linarith) hA hC35
      (by omega) haI.2 (h35 x ((le_max_left _ _).trans hx) lam M₁ M₂ a b c d α β hD Y hY a' ha b' hb)
  have hb := sum_abs_of_pairs x N k lam η ψ hη.2.2 A₀ R (Ioc a b) (Ioc c d) α β Y U
    (by dsimp [R]; positivity) hpos hD.1.2.2 hp
  refine hb.trans (le_of_eq ?_)
  have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  dsimp [R]
  field_simp
  <;> ring
end KcShift95.Major
