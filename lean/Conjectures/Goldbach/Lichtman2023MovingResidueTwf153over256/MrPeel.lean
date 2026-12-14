import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrRate
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeelLoss

/-! Recover the needed size inequalities from one contributing representation. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset
open Wang2.Pack (Weight)
open scoped Classical
namespace MR.Peel

private theorem sup_le {q : ℝ} {f : ℕ → ℝ} (hs : Supported q f) {n : ℕ} (hn : f n ≠ 0) :
    (n:ℝ) ≤ q :=
  le_of_not_gt fun h => hn ((hs n).2 (Or.inr h))

private theorem fourfold {a b A B : ℕ} (ha : a < 2*A) (hb : b < 2*B) :
    a*b ≤ 4*A*B := by
  exact (Nat.mul_le_mul ha.le hb.le).trans_eq (by ring)

theorem live_params {ε q w t : ℝ} {H M N : ℕ} {x : Shell} {B α : Weight}
    {f g j P : ℕ → ℝ} {T : Tag}
    (hx : Site ε H x) (hr : Rect H M N x B α) (cap : Capacity ε H N x q w t)
    (hf : Supported q f) (hg : Supported w g) (hj : Supported t j)
    (hh : RateReady H) (h : Within x f g j)
    (hn : block H T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j P ≠ 0) :
    Params ε H M N T.1 T.2.1 T.2.2.1 T.2.2.2 := by
  rw [block_eq_active (T := T) h] at hn
  obtain ⟨l,hl,hv⟩ := exists_ne_zero_of_sum_ne_zero hn
  rcases l with ⟨b,d,s,r,n⟩
  rcases T with ⟨Q,R,A,K⟩
  simp only [active, slots, mem_sigma, mem_filter, live, bs, ds, r4Rs, r4Band, mods,
    mem_Ico, mem_Ioc] at hl
  obtain ⟨⟨⟨⟨hQb,hbQ⟩,_⟩, ⟨hd,hy,_⟩, hs, ⟨⟨⟨hRr,hrR⟩,_⟩,_⟩, hw⟩,
    ⟨⟨hlo,hhi⟩,_⟩, ⟨hAn,hnA⟩, ⟨hKm,hmK⟩,_⟩ := hl
  have he : b*r / (b/d) / (s*n) = d/s * (r/n) := by
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_eq_mul_right
      (Nat.mul_pos (div_pos hd)
        (Nat.mul_pos (Nat.pos_of_mem_divisors hs) (Nat.pos_of_mem_divisors hw)))
      (prod_eq hd hs hw).symm
  simp only [term,down,he] at hv
  have h₃ := left_ne_zero_of_mul hv
  have h₂ := left_ne_zero_of_mul h₃
  have hu := sup_le hf (left_ne_zero_of_mul h₂)
  have hv' := sup_le hg (right_ne_zero_of_mul h₂)
  have hz := sup_le hj (right_ne_zero_of_mul h₃)
  have hqp : 0 < Q := by omega
  have hrp : 0 < R := by omega
  have hap : 0 < A := by omega
  have hkp : 0 < K := by omega
  have hnr := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hw)
  refine params hh hx hr cap hqp hrp hap hkp ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h₁ : (Q:ℝ) ≤ ((b/d:ℕ):ℝ)*d := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      exact Nat.cast_le.mpr hQb
    exact h₁.trans (mul_le_mul hu hy (Nat.cast_nonneg _) (zero_le_one.trans cap.qp))
  · exact (Nat.cast_le.mpr (hAn.trans (Nat.le_mul_of_pos_left n
      (Nat.pos_of_mem_divisors hs)))).trans hv'
  · exact (Nat.cast_le.mpr (hKm.trans (Nat.le_mul_of_pos_left (r/n)
      (div_pos hs)))).trans hz
  · exact hRr.trans (hnr.symm.le.trans (fourfold hnA hmK))
  · exact (Nat.mul_le_mul hAn hKm).trans (hnr.le.trans hrR.le)
  · exact hlo.trans_le (fourfold hbQ hrR)
  · exact (Nat.cast_le.mpr ((Nat.mul_le_mul hQb hRr).trans hhi)).trans
      (Nat.floor_le (zero_le_one.trans hx.level))

end MR.Peel
end
