import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part060

section
namespace DiAdditiveResearch.Arithmetic
open Real Set Complex
noncomputable section

theorem spectral_band_sizes {M A x Y H K g d : ℝ} (hm : 0 < M) (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hH : 1/2 ≤ H) (hK : 1/2 ≤ K) (hx : M/2 ≤ x) (ha : A^2 ≤ 200*M)
    (eq : Y^2*g*A^2 = (16*Real.pi)^2*x*H*K) :
    Y^2+d*H ≤ (1+800*(g*d))*Y^2 ∧ Y^2+K ≤ (1+800*(g*d))*Y^2 := by
  have hH0 : 0 ≤ H := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hc : 1 ≤ (16*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (16*Real.pi-1)]
  have b : M*(H*K) ≤ (400*g*Y^2)*M := by
    have p := mul_le_mul_of_nonneg_right hx (mul_nonneg hH0 hK0)
    have hx0 : 0 ≤ x := by linarith
    have q := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hx0 hH0) hK0)
    have r := mul_le_mul_of_nonneg_left ha (mul_nonneg (sq_nonneg Y) hg0)
    nlinarith only [p,q,r,eq]
  have hk := (mul_le_mul_iff_left₀ hm).mp (show (H*K)*M ≤ (400*g*Y^2)*M by linarith only [b,mul_comm M (H*K)])
  have bH : H ≤ 800*g*Y^2 := by nlinarith only [hk,mul_le_mul_of_nonneg_left hK hH0]
  have bK : K ≤ 800*g*Y^2 := by nlinarith only [hk,mul_le_mul_of_nonneg_right hH hK0]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left bH hd0]
  · nlinarith only [bK,mul_le_mul_of_nonneg_right hd (show 0 ≤ 800*g*Y^2 by positivity)]

theorem band_energy_product {H K : ℝ} (hH : 0 < H) (hK : 0 < K) (U B : Finset ℕ) (flip : Bool)
    (hu : ∀ u∈U,0<u) (hb : ∀ b∈B,0<b) (hu' : ∀ u∈U,(u:ℝ)/H ∈ Icc (1:ℝ) (3/2))
    (hb' : ∀ b∈B,(b:ℝ)/K ∈ Icc (1:ℝ) (3/2)) :
    Real.sqrt (∑ u∈U,‖frequencyCoeff flip u‖^2)*Real.sqrt (B.card:ℝ) ≤ 2*Real.sqrt (K/H) := by
  have eu := frequency_energy hH U flip (fun u h => by simpa only [one_mul] using (le_div_iff₀ hH).mp (hu' u h).1)
  have cu := positive_band_card hH U hu hu'
  have cb := positive_band_card hK B hb hb'
  have eb : (∑ u∈U,‖frequencyCoeff flip u‖^2) ≤ 2/H := by
    apply eu.trans
    apply (div_le_div_iff₀ (by positivity) hH).mpr
    have p : H ≤ 2*Real.pi*H := by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hH.le,hH]
    have sq := pow_le_pow_left₀ hH.le p 2
    nlinarith only [mul_le_mul_of_nonneg_right cu hH.le,sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),Real.sq_sqrt (Nat.cast_nonneg _),
    mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul eb cb (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section

set_option maxHeartbeats 650000 in
theorem masked_cost_assembly {C D R w z τ Q K ε H E S F J : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hw : 0 ≤ w) (hz : 0 < z)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hH : 0 < H) (hlog : 0 ≤ 2+Real.log (2/τ))
    (e : E*S ≤ 2*√(K/H)) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (q : (8*z)^2+Q ≤ F*(8*z)^2) (k : (8*z)^2+K ≤ F*(8*z)^2)
    (qj : ((Q+1)*(8*z))^ε ≤ J) (kj : ((K+1)*(8*z))^ε ≤ J) :
    rectangleCost C D R w z τ Q K ε * E*S ≤
      8*C*D*F*J*(2+Real.log (2/τ))*w*(R*√((8*z)*K/H)) := by
  let Y := 8*z
  have hY : 0 < Y := by dsimp only [Y];positivity
  have hJ : 0 ≤ J := (Real.rpow_nonneg (by positivity) _).trans qj
  have hF : 0 ≤ F*Y^2 := (add_nonneg (sq_nonneg Y) hQ).trans q
  have big : 0 ≤ C*(F*Y^2)*J := by positivity
  have fac (a : ℝ) (ha : 0 ≤ a) (ha' : Y^2+a ≤ F*Y^2) (hj : ((a+1)*Y)^ε ≤ J) :
      √(C*(Y^2+a)*((a+1)*Y)^ε) ≤ √(C*(F*Y^2)*J) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha' hC) hj (Real.rpow_nonneg (by positivity) _) (mul_nonneg hC hF)
  have sf := mul_le_mul (fac Q hQ q qj) (fac K hK k kj) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [←sq,Real.sq_sqrt big] at sf
  have pre : 0 ≤ D*(R*w/√(z/2))*((2+Real.log (2/τ))/Y) := by positivity
  have e' := mul_le_mul sf e (mul_nonneg hE hS) big
  have b := mul_le_mul_of_nonneg_left e' pre
  have sy : √Y = 4*√(z/2) := by
    have id : Y = 16*(z/2) := by dsimp only [Y];ring
    rw [id,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)];norm_num
  have sk : √(Y*K/H) = √Y*√(K/H) := by rw [mul_div_assoc,Real.sqrt_mul hY.le]
  change _ ≤ 8*C*D*F*J*(2+Real.log (2/τ))*w*(R*√(Y*K/H))
  calc
    _ = (D*(R*w/√(z/2))*((2+Real.log (2/τ))/Y))*
          ((√(C*(Y^2+Q)*((Q+1)*Y)^ε)*√(C*(Y^2+K)*((K+1)*Y)^ε))*(E*S)) := by
            unfold rectangleCost;dsimp only [Y];ring
    _ ≤ _ := b
    _ = _ := by
      rw [sk];field_simp [hY.ne',(Real.sqrt_pos.mpr (by positivity : 0 < z/2)).ne']
      have id : Y = 4*√(z/2)*√Y := by rw [←sy,←sq,Real.sq_sqrt hY.le]
      linear_combination (2*C*D*R*w*F*J*(2+Real.log (2/τ))*√(K/H))*id
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real
noncomputable section

set_option maxHeartbeats 500000 in
theorem retained_polynomial_ranges {M g d A R H K Y T Δ x : ℝ}
    (hm : 1600 ≤ M) (hmπ : 4*(16*Real.pi)^2 ≤ M) (hg : 1 ≤ g) (hgM : g ≤ M)
    (hd : 0 ≤ d) (hdM : d ≤ M) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y) (hT : 0 ≤ T) (hTM : T ≤ M)
    (hΔ : 1 ≤ Δ) (hx : x ≤ 4*M) (harea : A*R ≤ 200*M)
    (yid : Y^2*g*A^2=(16*Real.pi)^2*x*H*K)
    (bal : K*g*R^2 ≤ 128*H*M) (cut : Δ*H ≤ 8*g*A*R*T) :
    H ≤ M^4 ∧ K ≤ M^6 ∧ (d*H+1)*Y ≤ M^14 ∧ (K+1)*Y ≤ M^14 := by
  have hm1 : 1 ≤ M := by linarith
  have m0 : 0 ≤ M := by linarith
  have g0 : 0 ≤ g := by linarith
  have A0 : 0 ≤ A := by linarith
  have R0 : 0 ≤ R := by linarith
  have hH' : H ≤ M^4 := by
    calc H ≤ Δ*H := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hΔ hH
         _ ≤ 8*g*A*R*T := cut
         _ = 8*g*(A*R)*T := by ring
         _ ≤ 8*M*(200*M)*M := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgM (by norm_num)) harea (by positivity) (by positivity)) hTM hT (by positivity)
         _ ≤ M^4 := by nlinarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg m0 3)]
  have rh : 1 ≤ R^2 := one_le_pow₀ hR
  have ah : 1 ≤ A^2 := one_le_pow₀ hA
  have k0 : K ≤ K*g*R^2 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg rh) hK]
  have k' : K ≤ M^6 := by
    calc K ≤ 128*H*M := k0.trans bal
         _ ≤ 128*M^4*M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH' (by norm_num)) m0
         _ ≤ M^6 := by nlinarith only [mul_le_mul_of_nonneg_right (show 128 ≤ M by linarith) (pow_nonneg m0 5)]
  have q' : d*H ≤ M^5 := (mul_le_mul hdM hH' hH m0).trans_eq (by ring)
  have y : Y^2 ≤ M^12 := by
    calc Y^2 ≤ Y^2*g*A^2 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hg ah) (sq_nonneg Y)]
         _ = (16*Real.pi)^2*x*H*K := yid
         _ ≤ ((16*Real.pi)^2*(4*M))*M^4*M^6 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hH' hH (by positivity)) k' hK (by positivity)
         _ ≤ M^12 := by nlinarith only [mul_le_mul_of_nonneg_right hmπ (pow_nonneg m0 11)]
  have y' : Y ≤ M^6 := le_of_sq_le_sq (y.trans_eq (by ring)) (by positivity)
  have m5 : 1 ≤ M^5 := one_le_pow₀ hm1
  have m6 : 1 ≤ M^6 := one_le_pow₀ hm1
  have le6 : M^5 ≤ M^6 := pow_le_pow_right₀ hm1 (by decide)
  have bnd (a : ℝ) (ha : a ≤ M^6) : (a+1)*Y ≤ M^14 := by
    calc (a+1)*Y ≤ (2*M^6)*M^6 := mul_le_mul (by linarith) y' hY (by positivity)
         _ ≤ M^14 := by nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ M^2 by nlinarith [sq_nonneg (M-1)]) (pow_nonneg m0 12)]
  exact ⟨hH',k',bnd _ (q'.trans le6),bnd _ k'⟩
end
end DiAdditiveResearch.Arithmetic
end
