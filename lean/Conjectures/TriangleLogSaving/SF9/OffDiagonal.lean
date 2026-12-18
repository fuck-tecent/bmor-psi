import Conjectures.TriangleLogSaving.SF9.Diagonal
import Conjectures.TriangleLogSaving.SF9.Spacing

noncomputable section
open Finset
namespace SquareWindow

def switchIndex (x : (ℕ × ℕ) × ℕ × ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  ((x.1.2,x.2.2), (x.1.1,x.2.1))

def gapWeight (x : (ℕ × ℕ) × ℕ × ℕ) :=
  (1/(x.1.1:ℝ) * (1/(x.1.2:ℝ))) * (1 / (disc x.1.1 x.1.2 x.2:ℝ))

lemma reciprocal_all {D : ℕ} (hD : 1 ≤ D) :
    ∑ x ∈ box (D^2) (D^2) ×ˢ box D D, gapWeight x ≤
      36 * (1 + 8 * Real.log D)^4 := by
  let N := D^2
  have hN : 1 ≤ N := Nat.succ_le_of_lt (by unfold N; positivity)
  let L := 1 + 8 * Real.log D
  have hd := Real.log_natCast_nonneg D
  have hL : 0 ≤ L := by unfold L; positivity
  have h₁ : 1 + 2 * Real.log D ≤ L := by unfold L; linarith
  have h₂ : 1 + 2 * Real.log ((N:ℝ)*D^2) ≤ L := by
    have : (N:ℝ)*D^2 = (D:ℝ)^4 := by unfold N; push_cast; ring
    rw [this,Real.log_pow]
    unfold L
    norm_num; linarith
  have h₃ : 1 + Real.log N ≤ L := by
    unfold N L
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    linarith
  have h₄ : 0 ≤ 1 + 2 * Real.log ((N:ℝ)*D^2) := by
    rw [← Nat.cast_pow,← Nat.cast_mul]
    have := Real.log_natCast_nonneg (N*D^2)
    positivity
  let W (p : ℕ × ℕ) := 1/(p.1:ℝ) * (1/(p.2:ℝ))
  have hw : ∑ p ∈ box N N, W p ≤ L*L := by
    have ht := (recip_sum N).trans h₃
    apply le_trans _ (mul_le_mul ht ht (sum_nonneg (fun _ _ => by positivity)) hL)
    unfold box
    rw [sum_product, sum_mul]
    simp only [mul_sum, W, le_refl]
  rw [sum_product]
  calc
    _ ≤ ∑ p ∈ box N N, W p * (L * (L * 36)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨⟨h₅,h₆⟩,h₇,h₈⟩ := box_iff.mp hp
      unfold gapWeight
      dsimp only
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (reciprocal_gaps h₅ h₇ hD hN h₆ h₈).trans
      gcongr
    _ ≤ (L * L) * (L * (L * 36)) := by
      rw [← sum_mul]
      gcongr
    _ = _ := by unfold L; ring

lemma offdiag_sum {D : ℕ} (hD : 1 ≤ D) (S : Finset ((ℕ × ℕ) × ℕ × ℕ))
    (hS : S ⊆ box D (D^2) ×ˢ box D (D^2)) :
    ∑ x ∈ S, gapWeight (switchIndex x) ≤ 36 * (1 + 8 * Real.log D)^4 := by
  apply le_trans _ (reciprocal_all hD)
  apply sum_cover _ _ _ _ (fun p : (ℕ × ℕ) × ℕ × ℕ => ((p.2.1,p.1.1), (p.2.2,p.1.2))) (fun x _ => by unfold gapWeight; positivity)
  intro x hx
  refine ⟨switchIndex x,?_,rfl,le_rfl⟩
  obtain ⟨ha,hb⟩ := mem_product.mp (hS hx)
  obtain ⟨ha,hc⟩ := box_iff.mp ha
  obtain ⟨hb,hd⟩ := box_iff.mp hb
  exact mem_product.mpr ⟨box_iff.mpr ⟨hc,hd⟩,box_iff.mpr ⟨ha,hb⟩⟩

lemma power_absorb {D : ℕ} {X H : ℝ} (hX : 2 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hD : 1 ≤ D) (hDX : (D:ℝ) ≤ Real.sqrt H * X^(4/100:ℝ)) :
    (D:ℝ)^4 * (36 * (1 + 8 * Real.log D)^4) ≤
      (36 * 801^4) * (H^2 * X^(22/100:ℝ)) := by
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hh : 0 ≤ H := by linarith
  have hdx : (D:ℝ) ≤ X := by
    apply hDX.trans
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ X^(1/2:ℝ) * X^(4/100:ℝ) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hx]
        exact (Real.rpow_le_rpow_of_exponent_le hx' (show (1/2+4/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one X)
  have hl : 1 + 8 * Real.log D ≤ 801 * X^(1/100:ℝ) := by
    have hlog := Real.log_le_log (by positivity) hdx
    have hr := Real.log_le_rpow_div hx.le (show (0:ℝ) < 1/100 by norm_num)
    linarith [Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/100 by norm_num)]
  have hd := Real.log_natCast_nonneg D
  calc
    _ ≤ (Real.sqrt H * X^(4/100:ℝ))^4 * (36 * (801 * X^(1/100:ℝ))^4) := by gcongr
    _ = (36 * 801^4) * (H^2 * X^(20/100:ℝ)) := by
      rw [mul_pow, mul_pow, show (Real.sqrt H)^4 = H^2 by
        rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hh]]
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
        show (20/100:ℝ) = 4/100*(4:ℕ) + 1/100*(4:ℕ) by norm_num, Real.rpow_add hx]
      ring
    _ ≤ _ := by gcongr; norm_num

end SquareWindow
end
