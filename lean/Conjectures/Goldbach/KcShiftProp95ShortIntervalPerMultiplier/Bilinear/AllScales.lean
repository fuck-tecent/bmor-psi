import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Cofactor
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Assembly
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical KcSec10 KcSec10.Bil KcShift95.Reduction
noncomputable section

def cellBilinear (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) : ℂ :=
  ∑ a ∈ KcThm114.Aset H k lam, ∑ m ∈ I₁, ∑ n ∈ I₂,
    cellWeight h T a (m*n)*α m*β n*cofactor N c (m*n) a

lemma dyadic_cellBilinear (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (hadm : Adm k lam) (hk : 1 ≤ k)
    (hcap : ∀ a, KcThm26.InA H k lam a → a ≤ H)
    (hAY : ∀ Y, KcShiftTII.AY (H:ℝ) N k lam Y = KcThm26.AY H k lam Y)
    (hprod : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n ≤ 4*H) (hN : N.natAbs ≤ H) :
    cellBilinear H N k lam I₁ I₂ α β h c T =
    ∑ j ∈ range (Nat.log 2 H+2), ∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊,
      c q*SYc (H:ℝ) N k lam KcThm26.bump0 (cellWeight h T) I₁ I₂ α β (2^j) q := by
  let A := KcThm114.Aset H k lam
  let G := fun a => ∑ m ∈ I₁, ∑ n ∈ I₂,
    cellWeight h T a (m*n)*α m*β n*cofactor N c (m*n) a
  let J := range (Nat.log 2 H+2)
  have hscale : ∀ j : ℕ, (∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊,
      c q*SYc (H:ℝ) N k lam KcThm26.bump0 (cellWeight h T) I₁ I₂ α β (2^j) q) =
      ∑ a ∈ A, ((KcThm26.bump0 ((a:ℝ)/((2^j:ℕ):ℝ)):ℝ):ℂ)*G a := by
    intro j
    rw [bilinear_scale_identity H N k lam I₁ I₂ α β h c T (2^j) Nat.one_le_two_pow hprod hN,hAY]
    have he : KcThm26.AY H k lam (2^j) = A.filter (fun a => 2^j ≤ a ∧ a ≤ 4*2^j) := by
      ext a
      simp only [KcThm26.AY,A,KcThm114.Aset,Finset.mem_filter,Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ha1,ha2⟩,haA⟩
        exact ⟨⟨⟨Nat.one_le_two_pow.trans ha1,hcap a haA⟩,haA⟩,ha1,ha2⟩
      · rintro ⟨⟨_,haA⟩,ha1,ha2⟩
        exact ⟨⟨ha1,ha2⟩,haA⟩
    rw [he,Finset.sum_filter]
    refine sum_congr rfl fun a ha => ?_
    by_cases hI : 2^j ≤ a ∧ a ≤ 4*2^j
    · rw [if_pos hI]
      unfold G
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      ring
    · rw [if_neg hI]
      have hY : (0:ℝ) < ((2^j:ℕ):ℝ) := by positivity
      have hh : (a:ℝ)/((2^j:ℕ):ℝ) ≤ 1 ∨ 4 ≤ (a:ℝ)/((2^j:ℕ):ℝ) := by
        by_cases ha1 : 2^j ≤ a
        · have ha2 : 4*2^j ≤ a := (not_le.mp (fun h => hI ⟨ha1,h⟩)).le
          right; apply (le_div_iff₀ hY).mpr; exact_mod_cast ha2
        · left; apply (div_le_iff₀ hY).mpr; rw [one_mul]; exact_mod_cast (not_le.mp ha1).le
      rw [KcThm26.isBump_bump0.2.1 _ hh,Complex.ofReal_zero,zero_mul]
  change ∑ a ∈ A,G a = ∑ j ∈ J,_
  simp only [hscale]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have haI := (mem_filter.mp (show a ∈ (Icc 1 H).filter (KcThm26.InA H k lam) from ha))
  rw [← Finset.sum_mul,← Complex.ofReal_sum,KcSec10.Bil.sum_bump0_dyadic H a (two_le hk haI.2) (mem_Icc.mp haI.1).2,
    Complex.ofReal_one,one_mul]

theorem all_scales_cell_bound (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ)
    (hadm : Adm k lam) (hk : 1 ≤ k) (hcap : ∀ a, KcThm26.InA H k lam a → a ≤ H)
    (hAY : ∀ Y, KcShiftTII.AY (H:ℝ) N k lam Y = KcThm26.AY H k lam Y)
    (hprod : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n ≤ 4*H) (hN : N.natAbs ≤ H)
    (W : ℝ) (hW : 0 ≤ W)
    (hscale : ∀ Y, 1 ≤ Y → (KcThm26.AY H k lam Y).Nonempty →
      ‖∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, c q*SYc (H:ℝ) N k lam KcThm26.bump0
        (cellWeight h T) I₁ I₂ α β Y q‖ ≤ W) :
    ‖cellBilinear H N k lam I₁ I₂ α β h c T‖ ≤ (nScales H k lam : ℝ)*W := by
  rw [dyadic_cellBilinear H N k lam I₁ I₂ α β h c T hadm hk hcap hAY hprod hN]
  refine (norm_sum_le _ _).trans ?_
  let J := range (Nat.log 2 H+2)
  let F := fun j : ℕ => ‖∑ q ∈ Icc 1 ⌊5*(H:ℝ)⌋₊, c q*SYc (H:ℝ) N k lam KcThm26.bump0
      (cellWeight h T) I₁ I₂ α β (2^j) q‖
  have hb : ∀ j ∈ J, F j ≤ if (KcThm26.AY H k lam (2^j)).Nonempty then W else 0 := by
    intro j _
    by_cases hj : (KcThm26.AY H k lam (2^j)).Nonempty
    · rw [if_pos hj]; exact hscale _ Nat.one_le_two_pow hj
    · rw [if_neg hj]
      unfold F SYc
      rw [hAY,Finset.not_nonempty_iff_eq_empty.mp hj]
      simp
  change ∑ j ∈ J, F j ≤ _
  refine (sum_le_sum hb).trans_eq ?_
  rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul]
  rfl

end
end KcShift95.Bilinear
