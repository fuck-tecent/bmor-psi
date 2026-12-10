import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DenominatorWeights
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DenominatorMoment
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FareyOptimization

namespace RivatSargos2001
open Finset
noncomputable section

/-- Translate the grid denominator scales into the actual bandwidth Δ. -/
theorem rs_grid_sqrt_scales {K : ℕ} {ε Δ : ℝ} (hk : 0 < K) (he : 0 < ε) (hd : 0 < Δ)
    (hmax : (K:ℝ) ≤ 65/(ε*Δ)) (hL : 4/(K:ℝ) ≤ Δ) :
    let L := 4/(K:ℝ)
    let B := 1/Real.sqrt Δ
    let G := Real.sqrt (65/ε)
    Real.sqrt K ≤ G*B ∧ B ≤ 1/Real.sqrt L ∧ 1/Real.sqrt L ≤ G*B := by
  intro L B G
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hk
  have hs : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hd
  have hkg : Real.sqrt K ≤ G*B := calc
    Real.sqrt K ≤ Real.sqrt (65/(ε*Δ)) := Real.sqrt_le_sqrt hmax
    _ = Real.sqrt ((65/ε)/Δ) := by rw [div_div]
    _ = G*B := by rw [Real.sqrt_div (by positivity)]; dsimp only [G,B]; ring
  refine ⟨hkg,one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by dsimp only [L]; positivity)) (Real.sqrt_le_sqrt hL),?_⟩
  apply le_trans _ hkg
  change 1/Real.sqrt (4/(K:ℝ)) ≤ Real.sqrt K
  rw [Real.sqrt_div (by norm_num)]
  norm_num

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
open scoped Classical
noncomputable section

/-- The large positive gap band, summed over both Fourier heights.
    The typical denominator is Δ^(-1/2). The exceptional rational slopes
    have already been counted inside the bound. -/
theorem rs_stationary_height_average {γ η : ℝ} (hg : 1/2 ≤ γ) (hg1 : γ < 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {H N : ℕ} {lo hi Δ ξ M W : ℝ} {V : Set ℝ},
    let U := Δ*H*(N:ℝ)^γ
    let P := C*(2*(N:ℝ))^η
    let A := Δ*H*(M*N)^γ
    let E := rsLambdaConstant γ (γ/2) 528
    let F := rsLambdaConstant γ 2 (1/20)
    let G := Real.sqrt (65/ε)
    let B := 1/Real.sqrt Δ
    let T := (2*2^dualExponent γ*rsModeSumConstant γ)*(U*M^γ)^((1:ℝ)/2)*(198*Δ*(N:ℝ)^2)
    0 < N → 0 < H → 0 < M → 0 < W → M ≤ lo → hi ≤ 2*M → lo ≤ hi →
    Set.OrdConnected V → 0 < Δ → 264*Δ < ε → 65 ≤ ε*(Δ*N) →
    (∀ v ∈ V, U ≤ v ∧ v ≤ W ∧ v ≤ 2*U) →
    (∑ h ∈ Ico H (2*H), ∑ k ∈ Ico H (2*H),
      ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W h k (fun v => v ∈ V)‖) ≤
      T*(9*H*(G*B) + (64*4202*G*(H:ℝ)^2)*rsDenWeight P A E F N B) := by
  obtain ⟨ε,hε,hhalf,C,hC,hsharp⟩ := rs_sharp_gap_block hg hg1 hη
  refine ⟨ε,hε,hhalf,C,hC,?_⟩
  intro H N lo hi Δ ξ M W V U P A E F G B T hN hH hM hW hlo hhi hlh hV hΔ hthin hwide hband
  have hΔ1 : Δ ≤ 1 := by linarith only [hthin,hhalf]
  let K := ⌈64/(ε*Δ)⌉₊
  let L := (4:ℝ)/K
  obtain ⟨hK,hKN,hKmax,_,hLthin,hLΔ⟩ := rs_physical_grid_size hε hhalf hΔ hΔ1 hwide
  change 4 ≤ K at hK
  have hk : 0 < K := by omega
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hk
  have hL : 0 < L := div_pos (by norm_num) hKr
  have hL1 : L ≤ 1 := hLΔ.trans hΔ1
  let center (i : Fin K) := L/2+(i.val:ℝ)*L
  obtain ⟨q,idx,hnear,hden,htail⟩ := rs_slope_grid hK
  let b (i : Fin K) := (q i).den
  let d (p : ℕ × ℕ) := idx (fareySlope (1/γ) p)
  let S := Ico H (2*H) ×ˢ Ico H (2*H)
  have hγ : 0 < γ := by linarith
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hA : 0 < A := by dsimp only [A]; positivity
  have hE : 0 < E := rs_lambda_constant_pos hγ hg1 (half_pos hγ) (by norm_num)
  have hF : 0 < F := rs_lambda_constant_pos hγ hg1 (by norm_num) (by norm_num)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hT : 0 ≤ T := by dsimp only [T,U,rsModeSumConstant]; positivity
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hB : 0 < B := by dsimp only [B]; positivity
  have hrange (p : ℕ × ℕ) (hp : p ∈ S) : fareySlope (1/γ) p ∈ Set.Icc (1/4) 4 := by
    obtain ⟨h,k⟩ := mem_product.mp hp
    exact rs_exact_slope_range hg hHr (by exact_mod_cast (mem_Ico.mp h).1) (by exact_mod_cast (mem_Ico.mp h).2.le)
      (by exact_mod_cast (mem_Ico.mp k).1) (by exact_mod_cast (mem_Ico.mp k).2.le)
  have hinside (p : ℕ × ℕ) (hp : p ∈ S) : fareySlope (1/γ) p ∈ Set.Icc 0 4 :=
    ⟨(by norm_num : (0:ℝ)≤1/4).trans (hrange p hp).1,(hrange p hp).2⟩
  let β (i : Fin K) := min 1 (rsDenWeight P A E F N (b i))
  have hβ (i : Fin K) : β i ∈ Set.Icc 0 1 := by
    refine ⟨le_min zero_le_one ?_,min_le_left ..⟩
    unfold rsDenWeight
    positivity
  have hpoint (p : ℕ × ℕ) (hp : p ∈ S) :
      ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W p.1 p.2 (fun v => v ∈ V)‖ ≤ T*β (d p) := by
    let i := d p
    let a := (q i).num.natAbs
    obtain ⟨_,hap⟩ := hnear _ (hinside p hp)
    change |(q i:ℝ)-fareySlope (1/γ) p| ≤ L at hap
    have hrat : 1/8 ≤ (q i:ℝ) := by
      have hδ' := mul_le_mul_of_nonneg_right hhalf hΔ.le
      linarith only [(abs_le.mp hap).1,(hrange p hp).1,hLthin,hδ',hΔ1]
    obtain ⟨ha,hab,hdiv⟩ := rs_natural_slope (lt_of_lt_of_le (by norm_num : 0 < (1:ℝ)/8) hrat)
    have hbn : b i ≤ N := by
      have he : 4/L=(K:ℝ) := by dsimp only [L]; field_simp
      exact_mod_cast (hden i).2.trans (le_trans he.le hKN)
    have hthin' : 33*Δ < ε*((a:ℝ)/b i) := by
      rw [show (a:ℝ)/b i=(q i:ℝ) from hdiv]
      nlinarith only [hthin,mul_le_mul_of_nonneg_left hrat hε.le]
    have happ : |(a:ℝ)/b i-((p.1:ℝ)/p.2)^(1/γ)| < ε*Δ/4 := by
      rw [show (a:ℝ)/b i=(q i:ℝ) from hdiv]
      exact hap.trans_lt hLthin
    exact hsharp hN hH hab ha (q i).pos hbn hM hW hlo hhi hlh hV hΔ hΔ1
      (mem_product.mp hp).1 (mem_product.mp hp).2 hthin' happ hband
  obtain ⟨hsK,hBlo,hBhi⟩ := rs_grid_sqrt_scales hk hε hΔ hKmax hLΔ
  have hmean := rs_denominator_first_moment hL hL1 b (fun i => (hden i).2) htail
  have hmean' : (∑ i, (b i:ℝ)) ≤ (4202*(K:ℝ)*G)*B := by
    calc
      _ ≤ 4202*(K:ℝ)/Real.sqrt L := hmean
      _ = (4202*(K:ℝ))*(1/Real.sqrt L) := by ring
      _ ≤ (4202*(K:ℝ))*(G*B) := mul_le_mul_of_nonneg_left hBhi (by positivity)
      _ = _ := by ring
  have hsum := rs_grid_weight_sum b hP hA hE hF hNr hB (fun i => hBlo.trans (hden i).1) hmean'
  have hcount := rs_farey_optimized hH hk ((one_le_div hγ).mpr hg1.le)
    ((div_le_iff₀ hγ).mpr (by linarith)) center β d hβ (fun p hp => (hnear _ (hinside p hp)).1)
  calc
    _ = ∑ p ∈ S, ‖dualGapBlock (Ioc N (2*N)) lo hi γ ξ W p.1 p.2 (fun v => v ∈ V)‖ := by rw [sum_product]
    _ ≤ ∑ p ∈ S, T*β (d p) := sum_le_sum hpoint
    _ = T*(∑ p ∈ S, β (d p)) := (mul_sum ..).symm
    _ ≤ T*(9*(H:ℝ)*Real.sqrt K + (64*(H:ℝ)^2/K)*∑ i, β i) := mul_le_mul_of_nonneg_left hcount hT
    _ ≤ T*(9*(H:ℝ)*(G*B)+(64*(H:ℝ)^2/K)*((4202*(K:ℝ)*G)*rsDenWeight P A E F N B)) := by
      apply mul_le_mul_of_nonneg_left _ hT
      exact add_le_add (mul_le_mul_of_nonneg_left hsK (by positivity)) (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by field_simp

end
end RivatSargos2001
