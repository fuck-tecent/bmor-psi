import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIGapErrors
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIWeightedCutoff

/-! Section 7 with every discarded band and the diagonal evaluated. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

def rsTentWidth (X κ : ℝ) (H N : ℕ) := X^(4*κ)*logWidth H N*(H:ℝ)/(N:ℝ)

theorem rs_logWidth_one {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) : 1 ≤ logWidth H N := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  dsimp only [logWidth]
  linarith only [Real.log_nonneg (show 1 ≤ 2*(H:ℝ) by linarith),Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)]

def rsRemainderBound (g X κ Z : ℝ) (J : ℕ) :=
  8*(4096/g+32)*X^2*X^(-(4*κ))+
  16*(J:ℝ)*(Z+(rsSevenSmall g+rsSevenLarge g*(1+Real.log (2+2*X^2)))*X^2*X^(-12*κ))

/-- The original common-twist Type I′ rectangle. All that remains to bound
is the stationary-mode sum on occupied large bands, multiplied by M/δ. -/
theorem rs_twisted_reduction {g κ X Z ξ : ℝ} {M N H lo hi J : ℕ}
    (hg : 2426/2817 < g) (hg1 : g < 1) (hκ : 0 < κ) (hk : κ ≤ (g-2426/2817)/10000)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H) (hX : X=(M:ℝ)*N)
    (hn : (N:ℝ) ≤ X^(1/3+κ:ℝ)) (hh : (H:ℝ) ≤ X^(1-g+κ))
    (hlo : M ≤ lo) (hhi : hi ≤ 2*M) (hlh : lo < hi)
    (e : ℕ → ℂ) (he : ∀ h ∈ Ico H (2*H), ‖e h‖ ≤ 1) (hZ : 0 ≤ Z)
    (hδ : rsTentWidth X κ H N ≤ 1/8)
    (hcover : rsTentWidth X κ H N*((H:ℝ)*(N:ℝ)^g) ≤ diagonalWidth g H N*2^J)
    (hmain : let δ := rsTentWidth X κ H N
      let D := diagonalWidth g H N
      let W := δ*((H:ℝ)*(N:ℝ)^g)
      ∀ j ∈ range J, let U := D*2^j
        U < W → (H:ℝ)*(N:ℝ)^g < U*(H:ℝ)^2 →
          (M:ℝ)/δ*rsDualBandSum g ξ D W U lo hi H N ≤ Z) :
    (∑ m ∈ Ioc lo hi,‖∑ h ∈ Ico H (2*H),∑ n ∈ Ioc N (2*N),
      e h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖)^2 ≤ rsRemainderBound g X κ Z J := by
  let δ := rsTentWidth X κ H N
  let D := diagonalWidth g H N
  let C := (H:ℝ)*(N:ℝ)^g
  let W := δ*C
  let K := Ioc lo hi
  let U := fun j : ℕ => D*2^j
  let P := fun j : ℕ => rsMixedBandCost g ξ D W (U j) M lo hi H N
  let V := 1+Real.log (2+2*X^2)
  let E := (rsSevenSmall g+rsSevenLarge g*V)*X^2*X^(-12*κ)
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm := zero_lt_one.trans_le hMr
  have hn0 := zero_lt_one.trans_le hNr
  have hh0 := zero_lt_one.trans_le hHr
  have hx : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hMr hNr
  have hx0 := zero_lt_one.trans_le hx
  have hL := rs_logWidth_one hH hN
  have hLp := zero_lt_one.trans_le hL
  have hxp := Real.one_le_rpow hx (show 0 ≤ 4*κ by positivity)
  have hd : 0 < δ := by dsimp only [δ,rsTentWidth]; positivity
  have hg0 : 0 < g := by linarith only [hg]
  have hgsub := sub_pos.mpr hg1
  have hD : 0 < D := by dsimp only [D,diagonalWidth]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hδN : (H:ℝ) ≤ δ*N := by
    have hu := one_le_mul_of_one_le_of_one_le hxp hL
    have hh := mul_le_mul_of_nonneg_right hu hh0.le
    dsimp only [δ,rsTentWidth]
    rw [div_mul_cancel₀ _ hn0.ne']
    simpa only [one_mul] using hh
  have hV : 0 ≤ V := by
    dsimp only [V]
    have hlog := Real.log_nonneg (show 1 ≤ 2+2*X^2 by nlinarith only [sq_nonneg X])
    positivity
  have hS : 0 ≤ rsSevenSmall g := by dsimp [rsSevenSmall]; positivity
  have hT : 0 ≤ rsSevenLarge g := by dsimp [rsSevenLarge]; have := rs_gap_transform_constant_nonneg; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hU (j : ℕ) : D ≤ U j := le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num))
  have hcost (j : ℕ) (hj : j ∈ range J) : (M:ℝ)/δ*P j ≤ Z+E := by
    let Δ := U j/C
    have hU0 := hD.trans_le (hU j)
    have hΔ : 0 < Δ := div_pos hU0 hC
    have hrel : U j=Δ*(H:ℝ)*(N:ℝ)^g := by dsimp [Δ,C]; field_simp
    dsimp only [P,rsMixedBandCost]
    split_ifs with hskip hsmall
    · rw [mul_zero]; positivity
    · have hlt := lt_of_not_ge hskip
      have hless : Δ ≤ δ := (div_le_iff₀ hC).mpr hlt.le
      have hsize : Δ*(H:ℝ)^2 ≤ 1 := by
        dsimp only [Δ]
        rw [div_mul_eq_mul_div,div_le_one hC]
        exact hsmall
      have h := rs_actual_small_gap_power hg hg1 hk hM hN hH hX hn hh hd hΔ hless hδN hrel (hU j) hsize
      apply h.trans
      dsimp only [E]
      have hpos : 0 ≤ rsSevenLarge g*V*X^2*X^(-12*κ) := by positivity
      linarith only [hpos,hZ]
    · have hlt := lt_of_not_ge hskip
      have hless : Δ ≤ δ := (div_le_iff₀ hC).mpr hlt.le
      have hsize : 1 ≤ Δ*(H:ℝ)^2 := by
        dsimp only [Δ]
        rw [div_mul_eq_mul_div,one_le_div hC]
        exact (lt_of_not_ge hsmall).le
      have h := rs_actual_large_gap_power hg hg1 hk hM hN hH hX hn hh hd (hδ.trans (by norm_num)) hΔ
        hless hrel (hU j) hsize
      rw [mul_add]
      apply add_le_add (hmain j hj hlt (lt_of_not_ge hsmall))
      apply h.trans
      dsimp only [E,V]
      linarith only [show 0 ≤ rsSevenSmall g*X^2*X^(-12*κ) by positivity]
  have hsum : (M:ℝ)/δ*(∑ j ∈ range J,P j) ≤ (J:ℝ)*(Z+E) := by
    rw [mul_sum]
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hcost
  have hcard : (K.card:ℝ) ≤ M := by
    have hle : K.card ≤ M := by dsimp [K]; rw [Nat.card_Ioc]; omega
    exact_mod_cast hle
  have hp (j : ℕ) : 0 ≤ P j := by
    have hU0 := hD.trans_le (hU j)
    have hcount : 0 ≤ rsGapCountCost g (U j) H N := by dsimp [rsGapCountCost]; positivity
    dsimp only [P,rsMixedBandCost]
    split_ifs
    · exact le_rfl
    · dsimp [rsSmallGapCost]; positivity
    · have he := rsBandTransformError_nonneg hg0 hg1 hm hU0
      have hdu : 0 ≤ rsDualBandSum g ξ D W (U j) lo hi H N := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
      positivity
  have h := rs_typeI_mixed_square (ξ := ξ) hg0 hg1 hd hδ hH hN hM hlo hhi hlh e he J hcover
  have hsumpos := sum_nonneg (fun j (_ : j ∈ range J) => hp j)
  have hdiag : (M:ℝ)/δ*((4096/g+32)*(H:ℝ)*N*logWidth H N*M)=(4096/g+32)*X^2*X^(-(4*κ)) := by
    dsimp [δ,rsTentWidth]
    rw [hX,Real.rpow_neg (mul_pos hm hn0).le]
    field_simp
  apply h.trans
  change 8*(K.card:ℝ)/δ*((4096/g+32)*(H:ℝ)*N*logWidth H N*K.card+2*∑ j ∈ range J,P j) ≤ _
  calc
    _ ≤ 8*(M:ℝ)/δ*((4096/g+32)*(H:ℝ)*N*logWidth H N*M+2*∑ j ∈ range J,P j) := by gcongr
    _ = 8*((M:ℝ)/δ*((4096/g+32)*(H:ℝ)*N*logWidth H N*M))+16*((M:ℝ)/δ*∑ j ∈ range J,P j) := by ring
    _ ≤ 8*((4096/g+32)*X^2*X^(-(4*κ)))+16*((J:ℝ)*(Z+E)) := by rw [hdiag]; gcongr
    _ = _ := by dsimp only [rsRemainderBound,E,V]; ring

end
end RivatSargos2001
