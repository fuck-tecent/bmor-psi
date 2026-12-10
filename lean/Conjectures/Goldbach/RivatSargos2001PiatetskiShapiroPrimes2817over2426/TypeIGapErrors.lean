import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SmallGap
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeIGapReduction

/-! Physical normalization of the lower-order terms in section 7. -/
namespace RivatSargos2001
noncomputable section

/-- The two terms of the positive small-gap estimate, divided by X² after
introducing the spacing count and the squared-sum prefactor. -/
theorem rs_small_scale_terms {X M N H δ Δ g : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hH : 0 < H) (hδ : 0 < δ) (hΔ : 0 < Δ) (hX : X=M*N)
    (hΔδ : Δ ≤ δ) (hsmall : Δ*H^2 ≤ 1) (hlower : H ≤ δ*N) :
    let Y := Δ*H*X^g
    (Δ/δ)*H^2/M*Real.sqrt Y ≤ H^(3/2:ℝ)*N*X^(g/2-1) ∧
    (Δ/δ)*H^2/M*(M/Y) ≤ N*X^(-g) := by
  have hx : 0 < X := hX ▸ mul_pos hM hN
  have hsp : Real.sqrt (Δ*H^2) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsmall
  have hs := (div_le_one hδ).mpr hΔδ
  have hY : 0 < Δ*H*X^g := by positivity
  have hxe : X^(g/2-1)=X^(g/2)/X := by rw [Real.rpow_sub hx,Real.rpow_one]
  have hsqrt (x : ℝ) (hu : 0 < x) : Real.sqrt (x^g) = x^(g/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hu.le]; congr 1; ring
  have hroot : Real.sqrt (Δ*H*X^g)=Real.sqrt Δ*Real.sqrt H*X^(g/2) := by
    rw [Real.sqrt_mul (mul_pos hΔ hH).le,Real.sqrt_mul hΔ.le,hsqrt X hx]
  have hHroot : H^(3/2:ℝ)=H*Real.sqrt H := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hH,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul hΔ.le,Real.sqrt_sq hH.le] at hsp
  dsimp only
  constructor
  · rw [hroot,hxe,hHroot]
    have hb : 0 ≤ H^2/M*(Real.sqrt Δ*Real.sqrt H*X^(g/2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hs hb
    have hbase : (Δ/δ)*H^2/M*(Real.sqrt Δ*Real.sqrt H*X^(g/2)) ≤
        H^2/M*(Real.sqrt Δ*Real.sqrt H*X^(g/2)) := by convert hmul using 1 <;> ring
    apply hbase.trans
    have hc := mul_le_mul_of_nonneg_right hsp (show 0 ≤ H*Real.sqrt H*X^(g/2)/M by positivity)
    have hrewrite : H*Real.sqrt H*N*(X^(g/2)/X)=H*Real.sqrt H*X^(g/2)/M := by rw [hX]; field_simp
    rw [hrewrite]
    convert hc using 1 <;> ring
  · rw [Real.rpow_neg hx.le]
    have hfrac : (Δ/δ)*H^2/M*(M/(Δ*H*X^g)) = (H/δ)*(X^g)⁻¹ := by
      field_simp
    rw [hfrac]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mpr (by linarith only [hlower])) (by positivity)

/-- In a B-transformed band ΔH² ≥ 1, the square-root error already saves
a power for γ > 5/6. The second error retains only the logarithmic factor. -/
theorem rs_large_scale_terms {X M N H δ Δ g : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hH : 0 < H) (hδ : 0 < δ) (hΔ : 0 < Δ) (hX : X=M*N)
    (hΔδ : Δ ≤ δ) (hlarge : 1 ≤ Δ*H^2) :
    let Y := Δ*H*X^g
    (Δ/δ)*H^2/M*(M/Real.sqrt Y) ≤ H^(5/2:ℝ)*X^(-g/2) ∧
    (Δ/δ)*H^2/M ≤ H^2*N/X := by
  have hx : 0 < X := hX ▸ mul_pos hM hN
  have hs := (div_le_one hδ).mpr hΔδ
  have hy : 0 < Δ*H*X^g := by positivity
  have hr : 1 ≤ Real.sqrt Δ*H := by
    simpa only [Real.sqrt_one,Real.sqrt_mul hΔ.le,Real.sqrt_sq hH.le] using Real.sqrt_le_sqrt hlarge
  have hroot : Real.sqrt (Δ*H*X^g)=Real.sqrt Δ*Real.sqrt H*X^(g/2) := by
    rw [Real.sqrt_mul (mul_pos hΔ hH).le,Real.sqrt_mul hΔ.le,Real.sqrt_eq_rpow (x := X^g),
      ←Real.rpow_mul hx.le]
    congr 2
    ring
  have hHsq := Real.sq_sqrt hH.le
  have hHe : H^(5/2:ℝ)=H^2*Real.sqrt H := by
    rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add hH,Real.rpow_two,Real.sqrt_eq_rpow]
  dsimp only
  constructor
  · have hsub : (Δ/δ)*H^2/M*(M/Real.sqrt (Δ*H*X^g)) ≤ H^2/Real.sqrt (Δ*H*X^g) := by
      have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ H^2/Real.sqrt (Δ*H*X^g) by positivity)
      apply le_trans _ (hh.trans_eq (one_mul _))
      exact le_of_eq (by field_simp)
    apply hsub.trans
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hy)).mpr
    rw [hroot,hHe,show -g/2=-(g/2) by ring,Real.rpow_neg hx.le]
    have hred : H^2*Real.sqrt H*(X^(g/2))⁻¹*(Real.sqrt Δ*Real.sqrt H*X^(g/2)) =
        H^2*(Real.sqrt Δ*H) := by
      field_simp
      exact hHsq
    rw [hred]
    exact le_mul_of_one_le_right (sq_nonneg H) hr
  · have hrew : H^2*N/X=H^2/M := by rw [hX]; field_simp
    rw [hrew]
    simpa only [mul_div_assoc,one_mul] using mul_le_mul_of_nonneg_right hs (show 0 ≤ H^2/M by positivity)

/-- Exponent savings for all four physical error factors, keeping the original
frequency H unaltered and allowing N to reach X^(1/3). -/
theorem rs_remainder_exponents {g n h κ : ℝ} (hg : 2426/2817 < g)
    (hn : n ≤ 1/3+κ) (hh : h ≤ 1-g+κ) (hκ : κ ≤ (g-2426/2817)/10000) :
    3/2*h+n+g/2-1 ≤ -12*κ ∧ n-g ≤ -12*κ ∧
      5/2*h-g/2 ≤ -12*κ ∧ 2*h+n-1 ≤ -12*κ := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hg,hn,hh,hκ]

/-- In the large positive bands of Type I′ the full geometric denominator
condition follows from the Heath–Brown split with margin η greater than κ. -/
theorem rs_large_band_denominators {X N H g κ η Δ : ℝ} (hx : 1 ≤ X)
    (hH : 0 < H) (hΔ : 0 < Δ) (hlarge : 1 ≤ Δ*H^2)
    (hN : X^(2*(1-g+η)) ≤ N) (hh : H ≤ X^(1-g+κ)) :
    X^(2*(η-κ)) ≤ Δ*N := by
  have hxp := zero_lt_one.trans_le hx
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hh 2) hΔ.le
  have he : (X^(1-g+κ))^2=X^(2*(1-g+κ)) := by rw [←Real.rpow_mul_natCast hxp.le]; congr 1; push_cast; ring
  rw [he] at hp
  have hlow := mul_le_mul_of_nonneg_right (hlarge.trans hp) (Real.rpow_nonneg hxp.le (2*(η-κ)))
  rw [one_mul,mul_assoc,←Real.rpow_add hxp,show 2*(1-g+κ)+2*(η-κ)=2*(1-g+η) by ring] at hlow
  exact hlow.trans (mul_le_mul_of_nonneg_left hN hΔ.le)

theorem rs_physical_gap_savings {X N H g κ : ℝ} (hx : 1 ≤ X) (hH : 0 < H)
    (hN : 0 ≤ N) (hg : 2426/2817 < g) (hn : N ≤ X^(1/3+κ:ℝ))
    (hh : H ≤ X^(1-g+κ)) (hk : κ ≤ (g-2426/2817)/10000) :
    H^(3/2:ℝ)*N*X^(g/2-1) ≤ X^(-12*κ) ∧ N*X^(-g) ≤ X^(-12*κ) ∧
      H^(5/2:ℝ)*X^(-g/2) ≤ X^(-12*κ) ∧ H^2*N/X ≤ X^(-12*κ) := by
  have hx0 := zero_lt_one.trans_le hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := rs_remainder_exponents hg (le_refl (1/3+κ:ℝ)) (le_refl (1-g+κ)) hk
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ (X^(1-g+κ))^(3/2:ℝ)*X^(1/3+κ:ℝ)*X^(g/2-1) := by gcongr
      _ = X^(3/2*(1-g+κ)+(1/3+κ)+g/2-1) := by rw [←Real.rpow_mul hx0.le,←Real.rpow_add hx0,←Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h₁])
  · calc
      _ ≤ X^(1/3+κ:ℝ)*X^(-g) := by gcongr
      _ = X^((1/3+κ)-g) := by rw [←Real.rpow_add hx0,sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx h₂
  · calc
      _ ≤ (X^(1-g+κ))^(5/2:ℝ)*X^(-g/2) := by gcongr
      _ = X^(5/2*(1-g+κ)-g/2) := by rw [←Real.rpow_mul hx0.le,←Real.rpow_add hx0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx h₃
  · calc
      _ ≤ (X^(1-g+κ))^2*X^(1/3+κ:ℝ)/X := by gcongr
      _ = X^(2*(1-g+κ)+(1/3+κ)-1) := by
        rw [←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,Real.rpow_sub hx0,Real.rpow_one]
        congr 2
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx h₄

end
end RivatSargos2001

/-! Spacing and B-process errors in the actual positive frequency bands of section 7. -/
namespace RivatSargos2001
noncomputable section
open Finset
open scoped Classical

def rsSevenSmall (g : ℝ) : ℝ :=
  (8192/g+32)*((128+256/(1-g))*Real.sqrt 2+3/g)

def rsSevenLarge (g : ℝ) : ℝ :=
  (8192/g+32)*transformConstant*(2/Real.sqrt (g*(1-g))+1)

theorem rs_gap_transform_constant_nonneg : 0 ≤ transformConstant := by
  unfold transformConstant
  have hh := PSScratch.BProcess.C_sp_nonneg (A2 := 4) (A3 := 8) (A4 := 24) (A5 := 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hh]

private theorem count_scaled {g U Δ δ X : ℝ} (hg : 0 < g) (hδ : 0 < δ)
    {H N M : ℕ} (hn : 0 < (N:ℝ)) (hm : 0 < (M:ℝ))
    (hX : X=(M:ℝ)*N) (hU : U=Δ*(H:ℝ)*(N:ℝ)^g) (hD : diagonalWidth g H N ≤ U) :
    (M:ℝ)/δ*rsGapCountCost g U H N ≤ (8192/g+32)*X^2*((Δ/δ)*(H:ℝ)^2/(M:ℝ)) := by
  have hpow : (N:ℝ)^(g-1)*(N:ℝ)^(2-g)=N := by
    rw [←Real.rpow_add hn,show g-1+(2-g)=1 by ring,Real.rpow_one]
  have hpo2 : (N:ℝ)^g*(N:ℝ)^(2-g)=(N:ℝ)^2 := by
    rw [←Real.rpow_add hn,show g+(2-g)=2 by ring,Real.rpow_two]
  have hl := mul_le_mul_of_nonneg_right hD (show 0 ≤ (H:ℝ)*(N:ℝ)^(2-g) by positivity)
  have hdiag : (H:ℝ)*N*logWidth H N ≤ U*H*(N:ℝ)^(2-g) := by
    calc
      _ = diagonalWidth g H N*((H:ℝ)*(N:ℝ)^(2-g)) := by
        dsimp [diagonalWidth]
        linear_combination -(H:ℝ)*logWidth H N*hpow
      _ ≤ _ := hl.trans_eq (by ring)
  have hnorm : rsGapCountCost g U H N ≤ (8192/g+32)*(U*H*(N:ℝ)^(2-g)) := by
    dsimp [rsGapCountCost]
    calc
      _ = (8192/g)*(U*H*(N:ℝ)^(2-g))+32*((H:ℝ)*N*logWidth H N) := by ring
      _ ≤ _ := by rw [add_mul]; gcongr
  apply (mul_le_mul_of_nonneg_left hnorm (div_nonneg hm.le hδ.le)).trans_eq
  rw [hU,hX]
  field_simp
  linear_combination Δ*(H:ℝ)^2*hpo2

private theorem coefficient_scaled {g X M N H Δ U : ℝ} (hm : 0 < M) (hn : 0 < N)
    (hh : 0 < H) (hΔ : 0 < Δ) (hX : X=M*N) (hU : U=Δ*H*N^g) :
    let Y := Δ*H*X^g
    Real.sqrt (2*U)*M^(g/2)=Real.sqrt 2*Real.sqrt Y ∧
    (U*M^(g-1))=Y/M ∧ M^(1-g/2)/Real.sqrt U=M/Real.sqrt Y := by
  have hu : 0 < U := hU ▸ by positivity
  have hx : 0 < X := hX ▸ mul_pos hm hn
  have he : Δ*H*X^g=U*M^g := by rw [hU,hX,Real.mul_rpow hm.le hn.le]; ring
  have hs : Real.sqrt (M^g)=M^(g/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hm.le]; congr 1; ring
  dsimp only
  rw [he,Real.sqrt_mul hu.le,hs]
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  · rw [Real.rpow_sub hm,Real.rpow_one]; ring
  · rw [Real.rpow_sub hm,Real.rpow_one]; ring

/-- The actual small-band contribution, including the spacing count and the M/δ
factor, before applying fixed numerical factors from the tent estimate. -/
theorem rs_actual_small_gap_power {g κ U Δ δ X : ℝ} {M N H : ℕ}
    (hg : 2426/2817 < g) (hg1 : g < 1) (hk : κ ≤ (g-2426/2817)/10000)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H) (hX : X=(M:ℝ)*N)
    (hn : (N:ℝ) ≤ X^(1/3+κ:ℝ)) (hh : (H:ℝ) ≤ X^(1-g+κ))
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hxδ : Δ ≤ δ) (hδN : (H:ℝ) ≤ δ*N)
    (hU : U=Δ*(H:ℝ)*(N:ℝ)^g) (hD : diagonalWidth g H N ≤ U)
    (hsmall : Δ*(H:ℝ)^2 ≤ 1) :
    (M:ℝ)/δ*(rsGapCountCost g U H N*rsSmallGapCost g M U) ≤ rsSevenSmall g*X^2*X^(-12*κ) := by
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm := zero_lt_one.trans_le hm1
  have hn0 := zero_lt_one.trans_le hn1
  have hh0 := zero_lt_one.trans_le hh1
  have hx : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hm1 hn1
  have hx0 := zero_lt_one.trans_le hx
  have hg0 : 0 < g := by linarith
  have hs := sub_pos.mpr hg1
  have hu : 0 < U := hU ▸ by positivity
  let Y := Δ*(H:ℝ)*X^g
  let F := (Δ/δ)*(H:ℝ)^2/(M:ℝ)
  have hc := count_scaled hg0 hδ hn0 hm hX hU hD
  obtain ⟨hs₁,hs₂⟩ := rs_small_scale_terms hm hn0 hh0 hδ hΔ hX hxδ hsmall hδN
  obtain ⟨hp₁,hp₂,_,_⟩ := rs_physical_gap_savings hx hh0 hn0.le hg hn hh hk
  obtain ⟨h₁,h₂,_⟩ := coefficient_scaled hm hn0 hh0 hΔ hX hU
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hcost : rsSmallGapCost g M U=(128+256/(1-g))*Real.sqrt 2*Real.sqrt Y + (3/g)*((M:ℝ)/Y) := by
    dsimp [rsSmallGapCost]
    rw [h₁,show U*g*(M:ℝ)^(g-1)=g*(U*(M:ℝ)^(g-1)) by ring,h₂]
    dsimp only [Y]
    field_simp
  have hcost0 : 0 ≤ rsSmallGapCost g M U := by dsimp [rsSmallGapCost]; positivity
  have hsqrt := mul_le_mul_of_nonneg_left (hs₁.trans hp₁)
    (show 0 ≤ (128+256/(1-g))*Real.sqrt 2 by positivity)
  have hrec := mul_le_mul_of_nonneg_left (hs₂.trans hp₂) (show 0 ≤ 3/g by positivity)
  change _*(F*Real.sqrt Y) ≤ _ at hsqrt
  change _*(F*((M:ℝ)/Y)) ≤ _ at hrec
  have hsum : F*rsSmallGapCost g M U ≤ ((128+256/(1-g))*Real.sqrt 2+3/g)*X^(-12*κ) := by
    rw [hcost]
    linarith only [hsqrt,hrec]
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc hcost0).trans
  change (8192/g+32)*X^2*F*rsSmallGapCost g M U ≤ _
  rw [mul_assoc ((8192/g+32)*X^2)]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤(8192/g+32)*X^2)).trans_eq
  dsimp [rsSevenSmall]
  ring

/-- The total B-transform error in a real occupied large band, with its
quadruple count and the M/δ squared-sum prefactor included. -/
theorem rs_actual_large_gap_power {g κ U Δ δ X : ℝ} {M N H : ℕ}
    (hg : 2426/2817 < g) (hg1 : g < 1) (hk : κ ≤ (g-2426/2817)/10000)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H) (hX : X=(M:ℝ)*N)
    (hn : (N:ℝ) ≤ X^(1/3+κ:ℝ)) (hh : (H:ℝ) ≤ X^(1-g+κ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΔ : 0 < Δ) (hxδ : Δ ≤ δ)
    (hU : U=Δ*(H:ℝ)*(N:ℝ)^g) (hD : diagonalWidth g H N ≤ U)
    (hlarge : 1 ≤ Δ*(H:ℝ)^2) :
    (M:ℝ)/δ*(rsGapCountCost g U H N*bandTransformError g M U) ≤
      rsSevenLarge g*X^2*X^(-12*κ)*(1+Real.log (2+2*X^2)) := by
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm := zero_lt_one.trans_le hm1
  have hn0 := zero_lt_one.trans_le hn1
  have hh0 := zero_lt_one.trans_le hh1
  have hx : 1 ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le hm1 hn1
  have hx0 := zero_lt_one.trans_le hx
  have hg0 : 0 < g := by linarith
  have hs := sub_pos.mpr hg1
  have hu : 0 < U := hU ▸ by positivity
  let Y := Δ*(H:ℝ)*X^g
  let F := (Δ/δ)*(H:ℝ)^2/(M:ℝ)
  let V := 1+Real.log (2+2*X^2)
  let Z := 2/Real.sqrt (g*(1-g))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hV : 1 ≤ V := by
    dsimp [V]
    linarith only [Real.log_nonneg (show 1 ≤ 2+2*X^2 by nlinarith only [sq_nonneg X])]
  have hV0 := zero_le_one.trans hV
  have hc := count_scaled hg0 hδ hn0 hm hX hU hD
  obtain ⟨hs₁,hs₂⟩ := rs_large_scale_terms hm hn0 hh0 hδ hΔ hX hxδ hlarge
  obtain ⟨_,_,hp₁,hp₂⟩ := rs_physical_gap_savings hx hh0 hn0.le hg hn hh hk
  obtain ⟨_,h₂,h₃⟩ := coefficient_scaled hm hn0 hh0 hΔ hX hU
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hhX : (H:ℝ) ≤ X := by
    apply hh.trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show 1-g+κ ≤ 1 by linarith only [hk,hg])
  have hYX : Y ≤ X^2 := by
    dsimp [Y]
    calc
      _ ≤ 1*X*X^(1:ℝ) := by gcongr; exact hxδ.trans hδ1
      _ = _ := by rw [Real.rpow_one]; ring
  have hq : Y/(M:ℝ) ≤ X^2 := (div_le_self hY.le hm1).trans hYX
  have he : 2+2*U*(M:ℝ)^(g-1)=2+2*(Y/(M:ℝ)) := by
    change U*(M:ℝ)^(g-1)=Y/(M:ℝ) at h₂
    linarith only [h₂]
  have hlog : Real.log (2+2*U*(M:ℝ)^(g-1))+1 ≤ V := by
    rw [he]
    dsimp only [V]
    linarith only [Real.log_le_log (by positivity : 0 < 2+2*(Y/(M:ℝ))) (by linarith only [hq] : 2+2*(Y/(M:ℝ)) ≤ 2+2*X^2)]
  have hC := rs_gap_transform_constant_nonneg
  have hcost : bandTransformError g M U ≤ transformConstant*(Z*((M:ℝ)/Real.sqrt Y)+V) := by
    unfold bandTransformError
    apply mul_le_mul_of_nonneg_left _ hC
    have h := congrArg (fun v : ℝ => Z*v) h₃

    change (2/Real.sqrt (g*(1-g)))*(M:ℝ)^(1-g/2)/Real.sqrt U + _ + 1 ≤ _
    change Z*((M:ℝ)^(1-g/2)/Real.sqrt U)=Z*((M:ℝ)/Real.sqrt Y) at h
    change Z*(M:ℝ)^(1-g/2)/Real.sqrt U + _ + 1 ≤ _
    rw [mul_div_assoc,h]
    linarith only [hlog]
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hra := hs₁.trans hp₁
  have hrb := hs₂.trans hp₂
  change F*((M:ℝ)/Real.sqrt Y) ≤ _ at hra
  change F ≤ _ at hrb
  have ha := mul_le_mul_of_nonneg_left hra hZ
  have hb := mul_le_mul_of_nonneg_right hrb hV0
  have hv := le_mul_of_one_le_right (show 0 ≤ Z*X^(-12*κ) by positivity) hV
  have hsum : F*(Z*((M:ℝ)/Real.sqrt Y)+V) ≤ (Z+1)*X^(-12*κ)*V := by linarith only [ha,hb,hv]
  rw [←mul_assoc]
  apply (mul_le_mul hc hcost (rsBandTransformError_nonneg hg0 hg1 hm hu)
    (show 0 ≤ (8192/g+32)*X^2*((Δ/δ)*(H:ℝ)^2/(M:ℝ)) by positivity)).trans
  calc
    _ = (8192/g+32)*X^2*transformConstant*(F*(Z*((M:ℝ)/Real.sqrt Y)+V)) := by dsimp only [F]; ring
    _ ≤ (8192/g+32)*X^2*transformConstant*((Z+1)*X^(-12*κ)*V) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp only [rsSevenLarge,Z,V]; ring


end
end RivatSargos2001
