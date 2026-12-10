import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Exponents
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DenominatorWeights
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.StationaryHeightAverage
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIGapReduction

namespace RivatSargos2001
noncomputable section

/-- Express all three terms of the full height average as powers of X,
    retaining the true heights H and Δ throughout. -/
theorem rs_stationary_powers {X M N H δ Δ B γ n h d t : ℝ} (hX : 0 < X)
    (hM : M=X^(1-n)) (hN : N=X^n) (hH : H=X^h) (hδ : δ=X^d) (hΔ : Δ=X^t)
    (hB : B=X^(-t/2)) :
    let A := Δ*H*X^γ
    let R := (M/δ)*Real.sqrt A*Δ*N^2
    let K := (B/N)^5*A
    R*H*B=X^(1+n+(t-d)+3*h/2+γ/2) ∧
    R*H^2*K^(7/192:ℝ)=X^(weightedFifthMain γ n h d t (-t/2)) ∧
    R*H^2*(B/N)*K^(-(77/192:ℝ))=X^(weightedFifthError γ n h d t (-t/2)) := by
  intro A R K
  have hA : A=X^(t+h+γ) := by dsimp only [A]; rw [hΔ,hH,← Real.rpow_add hX,← Real.rpow_add hX]
  have hR : R=X^((1-n)-d+(t+h+γ)/2+t+2*n) := by
    dsimp only [R]
    rw [hM,hδ,hA,hΔ,hN,Real.sqrt_eq_rpow,← Real.rpow_mul hX.le,← Real.rpow_sub hX,
      ← Real.rpow_mul_natCast hX.le,← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_add hX]
    congr 1
    push_cast
    ring
  have hK : K=X^(rowLambdaExponent γ n h t (-t/2)) := by
    dsimp only [K]
    rw [hB,hN,hA,← Real.rpow_sub hX,← Real.rpow_mul_natCast hX.le,← Real.rpow_add hX]
    congr 1
    dsimp only [rowLambdaExponent]
    push_cast
    ring
  rw [hR,hH,hB,hN,hK]
  simp only [← Real.rpow_mul_natCast hX.le,← Real.rpow_sub hX,← Real.rpow_mul hX.le,← Real.rpow_add hX]
  dsimp only [weightedFifthMain,weightedFifthError,rowWeightExponent]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- Fixed exponent margins, including the constant-factor enlargement of
    the one-third boundary in the dyadic grouping. -/
theorem rs_stationary_exponents {γ κ n h d t : ℝ} (hg : 2426/2817 < γ)
    (hk : κ ≤ (γ-2426/2817)/10000) (hn : n ≤ 1/3+κ)
    (hh : h ≤ 1-γ+κ) (ht : t ≤ d) (hd : d ≤ h-n+5*κ) :
    1+n+(t-d)+3*h/2+γ/2 ≤ 2-20*κ ∧
    weightedFifthMain γ n h d t (-t/2) ≤ 2-20*κ ∧
    weightedFifthError γ n h d t (-t/2) ≤ 2-20*κ := by
  obtain ⟨hm,he⟩ := weightedFifth_block_bounds ht hd hh
  refine ⟨?_,?_,?_⟩ <;> linarith only [hg,hk,hn,hh,ht,hm,he]

/-- In the actual dyadic variables all three unweighted analytic terms
    have a uniform power saving, including an interval with Δ=δ. -/
theorem rs_stationary_power_savings {X M N H δ Δ γ κ : ℝ} (hx : 1 < X)
    (hn : 0 < N) (hh : 0 < H) (hd : 0 < δ) (ht : 0 < Δ)
    (hX : X=M*N) (hg : 2426/2817 < γ) (hk : κ ≤ (γ-2426/2817)/10000)
    (hn' : N ≤ X^(1/3+κ)) (hh' : H ≤ X^(1-γ+κ)) (ht' : Δ ≤ δ)
    (hd' : δ ≤ H/N*X^(5*κ)) :
    let A := Δ*H*X^γ
    let B := 1/Real.sqrt Δ
    let R := (M/δ)*Real.sqrt A*Δ*N^2
    let K := (B/N)^5*A
    R*H*B ≤ X^(2-20*κ) ∧ R*H^2*K^(7/192:ℝ) ≤ X^(2-20*κ) ∧
    R*H^2*(B/N)*K^(-(77/192:ℝ)) ≤ X^(2-20*κ) := by
  have hx0 := zero_lt_one.trans hx
  let n := Real.logb X N
  let h := Real.logb X H
  let d := Real.logb X δ
  let t := Real.logb X Δ
  have hn₀ : X^n=N := Real.rpow_logb hx0 hx.ne' hn
  have hh₀ : X^h=H := Real.rpow_logb hx0 hx.ne' hh
  have hd₀ : X^d=δ := Real.rpow_logb hx0 hx.ne' hd
  have ht₀ : X^t=Δ := Real.rpow_logb hx0 hx.ne' ht
  have hm₀ : M=X^(1-n) := by rw [Real.rpow_sub hx0,Real.rpow_one,hn₀,hX]; field_simp
  have hb₀ : 1/Real.sqrt Δ=X^(-t/2) := by
    rw [← ht₀,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le,one_div,← Real.rpow_neg hx0.le]
    congr 1
    ring
  have h1 : n ≤ 1/3+κ := (Real.logb_le_iff_le_rpow hx hn).mpr hn'
  have h2 : h ≤ 1-γ+κ := (Real.logb_le_iff_le_rpow hx hh).mpr hh'
  have h3 : t ≤ d := (Real.logb_le_iff_le_rpow hx ht).mpr (hd₀.symm ▸ ht')
  have heq : X^(h-n+5*κ) = H/N*X^(5*κ) := by rw [Real.rpow_add hx0,Real.rpow_sub hx0,hh₀,hn₀]
  have h4 : d ≤ h-n+5*κ := (Real.logb_le_iff_le_rpow hx hd).mpr (heq.symm ▸ hd')
  obtain ⟨h₁,h₂,h₃⟩ := rs_stationary_exponents hg hk h1 h2 h3 h4
  obtain ⟨e₁,e₂,e₃⟩ := rs_stationary_powers (γ := γ) hx0 hm₀ hn₀.symm hh₀.symm hd₀.symm ht₀.symm hb₀
  dsimp only at e₁ e₂ e₃ ⊢
  rw [e₁,e₂,e₃]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hx.le h₁,Real.rpow_le_rpow_of_exponent_le hx.le h₂,
    Real.rpow_le_rpow_of_exponent_le hx.le h₃⟩

end
end RivatSargos2001

namespace RivatSargos2001
open Finset
open scoped Classical
noncomputable section

/-- Power saving for the original B-transformed positive gap band,
    after multiplying by the localization and Cauchy factor M/δ. -/
theorem rs_dual_band_saving {γ κ : ℝ} (hg : 2426/2817 < γ) (hg1 : γ < 1)
    (hκ : 0 < κ) (hk : κ ≤ (γ-2426/2817)/10000) :
    ∃ ε C₀ : ℝ, 0 < ε ∧ 0 < C₀ ∧ ∀ {H N lo hi : ℕ} {X M δ Δ ξ D W U : ℝ},
    0 < N → 0 < H → 1 ≤ M → 1 < X → X=M*N → M ≤ lo → (hi:ℝ) ≤ 2*M → lo ≤ hi →
    0 < W → 0 < δ → 0 < Δ → Δ ≤ δ → 264*Δ < ε → 65 ≤ ε*(Δ*N) →
    U=Δ*H*(N:ℝ)^γ → (N:ℝ) ≤ X^(1/3+κ) → (H:ℝ) ≤ X^(1-γ+κ) → δ ≤ (H:ℝ)/N*X^(5*κ) →
    M/δ * rsDualBandSum γ ξ D W U lo hi H N ≤ C₀*X^(2-19*κ) := by
  have hγ : 0 < γ := by linarith
  obtain ⟨ε,hε,_,C,hC,havg⟩ := rs_stationary_height_average (by linarith : 1/2 ≤ γ) hg1 hκ
  let G := Real.sqrt (65/ε)
  let E := rsLambdaConstant γ (γ/2) 528
  let F := rsLambdaConstant γ 2 (1/20)
  let e := E^(7/192:ℝ)
  let f := F^(-(77/192:ℝ))
  let Q := 198*(2*2^dualExponent γ*rsModeSumConstant γ)
  let C₀ := Q*(9*G + 64*4202*G*(C*2^κ)*(e+f))
  have hE : 0 < E := rs_lambda_constant_pos hγ hg1 (half_pos hγ) (by norm_num)
  have hF : 0 < F := rs_lambda_constant_pos hγ hg1 (by norm_num) (by norm_num)
  have he : 0 < e := Real.rpow_pos_of_pos hE _
  have hf : 0 < f := Real.rpow_pos_of_pos hF _
  have hG : 0 < G := Real.sqrt_pos.mpr (by positivity)
  have hQ : 0 < Q := by dsimp only [Q,rsModeSumConstant]; positivity
  refine ⟨ε,C₀,hε,by dsimp only [C₀]; positivity,?_⟩
  intro H N lo hi X M δ Δ ξ D W U hN hH hM hx hX hlo hhi hlh hW hδ hΔ ht hthin hwide hU hn hh hd
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hm := zero_lt_one.trans_le hM
  have hx0 := zero_lt_one.trans hx
  let A := Δ*H*X^γ
  let B := 1/Real.sqrt Δ
  let K := (B/N)^5*A
  let R := M/δ*Real.sqrt A*Δ*(N:ℝ)^2
  let P := C*(2*(N:ℝ))^κ
  let V := {v : ℝ | rsGapBand D W U v}
  have hV : Set.OrdConnected V := by
    constructor
    intro x hx' y hy z hz
    exact ⟨hx'.1.trans_le hz.1,hz.2.trans_lt hy.2.1,hx'.2.2.1.trans hz.1,hz.2.trans_lt hy.2.2.2⟩
  have hband (v : ℝ) (hv : v ∈ V) : Δ*H*(N:ℝ)^γ ≤ v ∧ v ≤ W ∧ v ≤ 2*(Δ*H*(N:ℝ)^γ) := by
    rw [← hU]
    exact ⟨hv.2.2.1,hv.2.1.le,hv.2.2.2.le⟩
  have ha := havg (ξ := ξ) hN hH hm hW hlo hhi (by exact_mod_cast hlh) hV hΔ hthin hwide hband
  let Y := X^(2-20*κ)
  let Z := X^κ
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hY : 0 < Y := Real.rpow_pos_of_pos hx0 _
  have hZ : 1 ≤ Z := Real.one_le_rpow hx.le hκ.le
  have hroot : ((Δ*H*(N:ℝ)^γ)*M^γ)^((1:ℝ)/2)=Real.sqrt A := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    dsimp only [A]
    rw [hX,Real.mul_rpow hm.le hNr.le]
    ring
  have hNX : (N:ℝ) ≤ X := by rw [hX]; nlinarith only [mul_le_mul_of_nonneg_right hM hNr.le]
  have hP : 0 < P := by dsimp only [P]; positivity
  have hp' : P ≤ (C*2^κ)*Z := by
    dsimp only [P,Z]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hNr.le]
    rw [← mul_assoc]
    gcongr
  obtain ⟨ha₁,ha₂,ha₃⟩ := rs_stationary_power_savings hx hNr hHr hδ hΔ hX hg hk hn hh ht hd
  change R*(H:ℝ)*B ≤ Y at ha₁
  change R*(H:ℝ)^2*K^(7/192:ℝ) ≤ Y at ha₂
  change R*(H:ℝ)^2*(B/N)*K^(-(77/192:ℝ)) ≤ Y at ha₃
  have hbase : rsDualBandSum γ ξ D W U lo hi H N ≤
      (2*2^dualExponent γ*rsModeSumConstant γ)*Real.sqrt A*(198*Δ*(N:ℝ)^2)*
      (9*(H:ℝ)*(G*B) + (64*4202*G*(H:ℝ)^2)*rsDenWeight P A E F N B) := by
    rw [hroot,← hX] at ha
    convert ha using 1
    unfold rsDualBandSum
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro k _
    congr 1
    unfold dualGapBlock
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro r _
    by_cases hv : rsGapBand D W U (frequencyGap γ ((h,k),(n,r))) <;> simp only [V,Set.mem_ofPred_eq,hv,ite_true,ite_false]
  have hw : rsDenWeight P A E F N B=P*(e*K^(7/192:ℝ)+(B/N)*(f*K^(-(77/192:ℝ)))) := by
    unfold rsDenWeight
    rw [Real.mul_rpow hE.le hK.le,Real.mul_rpow hF.le hK.le]
  have hY' := le_mul_of_one_le_left hY.le hZ
  have hZY : Z*Y=X^(2-19*κ) := by dsimp only [Z,Y]; rw [← Real.rpow_add hx0]; congr 1; ring
  apply (mul_le_mul_of_nonneg_left hbase (div_nonneg hm.le hδ.le)).trans
  rw [hw]
  calc
    _ = Q*(9*G*(R*(H:ℝ)*B)+64*4202*G*P*
      (e*(R*(H:ℝ)^2*K^(7/192:ℝ))+ f*(R*(H:ℝ)^2*(B/N)*K^(-(77/192:ℝ))))) := by dsimp only [R,Q]; ring
    _ ≤ Q*(9*G*(Z*Y)+64*4202*G*((C*2^κ)*Z)*(e*Y+f*Y)) := by
      have h₁ := ha₁.trans hY'
      gcongr
    _ = C₀*(Z*Y) := by dsimp only [C₀]; ring
    _ = _ := by rw [hZY]

end
end RivatSargos2001
