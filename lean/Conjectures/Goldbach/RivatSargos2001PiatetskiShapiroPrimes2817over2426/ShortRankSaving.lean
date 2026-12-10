import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.UniformDualBands
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShortRankCutoff
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankScaleConversion
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankFreeRanges

/-! Uniform twisted rectangles after inserting the sharp stationary-mode bounds. -/
namespace RivatSargos2001
open Filter Finset
noncomputable section

private theorem band_budget_power {g X κ C : ℝ} {J : ℕ} (hg : 0<g) (hg1 : g<1) (hx : 1≤X)
    (hk : 0<κ) (hC : 0≤C) (hj : (J:ℝ)≤X^(κ/8))
    (hv : 1+Real.log (2+2*X^2)≤X^(κ/8)) :
    rsRemainderBound g X κ (C*X^(2-19*κ)) J ≤
      (8*(4096/g+32)+16*(C+rsSevenSmall g+rsSevenLarge g))*X^(2-4*κ) := by
  have xp := zero_lt_one.trans_le hx
  have hs : 0≤rsSevenSmall g := by have := sub_pos.mpr (show g<1 by linarith); dsimp [rsSevenSmall]; positivity
  have hl : 0≤rsSevenLarge g := by dsimp [rsSevenLarge]; have := rs_gap_transform_constant_nonneg; positivity
  have hv0 : 0≤1+Real.log (2+2*X^2) := by
    have := Real.log_nonneg (show 1≤2+2*X^2 by nlinarith only [sq_nonneg X])
    positivity
  let V := 1+Real.log (2+2*X^2)
  have hx2 : X^2=X^(2:ℝ) := by norm_num
  have hd : X^2*X^(-4*κ)=X^(2-4*κ) := by rw [hx2,←Real.rpow_add xp]; congr 1; ring
  have he : X^2*X^(-12*κ)=X^(2-12*κ) := by rw [hx2,←Real.rpow_add xp]; congr 1; ring
  have hp (a b : ℝ) (h : a+b≤2-4*κ) : X^a*X^b≤X^(2-4*κ) := by
    rw [←Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le hx h
  have hc := (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg xp.le (2-19*κ))).trans
    (hp (κ/8) (2-19*κ) (by linarith only [hk]))
  have hsm := (mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg xp.le (2-12*κ))).trans
    (hp (κ/8) (2-12*κ) (by linarith only [hk]))
  have hJV : (J:ℝ)*V≤X^(κ/4) := by
    calc
      _ ≤ X^(κ/8)*X^(κ/8) := mul_le_mul hj hv hv0 (Real.rpow_nonneg xp.le _)
      _ = _ := by rw [←Real.rpow_add xp]; congr 1; ring
  have hlg := (mul_le_mul_of_nonneg_right hJV (Real.rpow_nonneg xp.le (2-12*κ))).trans
    (hp (κ/4) (2-12*κ) (by linarith only [hk]))
  calc
    _ = 8*(4096/g+32)*(X^2*X^(-4*κ))+
        16*(C*((J:ℝ)*X^(2-19*κ))+rsSevenSmall g*((J:ℝ)*(X^2*X^(-12*κ)))+
        rsSevenLarge g*((J:ℝ)*V*(X^2*X^(-12*κ)))) := by dsimp [rsRemainderBound,V]; ring
    _ ≤ _ := by
      rw [hd,he]
      linarith only [mul_le_mul_of_nonneg_left hc hC,mul_le_mul_of_nonneg_left hsm hs,
        mul_le_mul_of_nonneg_left hlg hl]

theorem rs_short_rectangle_saving {g κ η : ℝ} (hg : 2426/2817<g) (hg1 : g≤9/10)
    (hκ : 0<κ) (hk : κ≤(g-2426/2817)/10000) (hη : 3*κ<η) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ X : ℝ in atTop, ∀ {M N H : ℕ},
      1≤M → 1≤N → 1≤H → X=(M:ℝ)*N → X^(2*(1-g+η))≤N →
      (N:ℝ)≤X^(1/3+κ:ℝ) → (H:ℝ)≤X^(1-g+κ) →
      2+Real.log ((2*N+1:ℕ):ℝ) ≤ X^(κ/8) ∧
      ∀ w : ℕ → ℂ, (∀ h ∈ Ico H (2*H), ‖w h‖≤1) → ∀ ξ : ℝ,
        ∑ m ∈ Ioc M (2*M), ‖∑ h ∈ Ico H (2*H),∑ n ∈ Ioc N (2*N),
          w h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖ ≤ B*X^(1-2*κ) := by
  obtain ⟨C,hC,hmain⟩ := rs_uniform_dual_bands hg hg1 hκ hk hη
  let A := 8*(4096/g+32)+16*(C+rsSevenSmall g+rsSevenLarge g)
  have hg0 : 0<g := by linarith
  have hs : 0≤rsSevenSmall g := by have := sub_pos.mpr (show g<1 by linarith); dsimp [rsSevenSmall]; positivity
  have hl : 0≤rsSevenLarge g := by dsimp [rsSevenLarge]; have := rs_gap_transform_constant_nonneg; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hmain,
    rs_short_parameter_choice hg hg1 hκ hη hk (show 0<(1:ℝ) by norm_num)] with X hx hmainX hpar
  intro M N H hM hN hH hxmn hnl hnu hhu
  obtain ⟨hd,_,_,_,_,hv,hq,J,hcover,hj⟩ := hpar hM hN hH hxmn hnl hhu
  refine ⟨hq,?_⟩
  intro w hw ξ
  obtain ⟨_,hbands⟩ := hmainX hM hN hH hxmn hnl hnu hhu (Nat.le_refl M) (Nat.le_refl (2*M)) (show M≤2*M by omega)
  have hp := rs_twisted_reduction (ξ := ξ) hg (by linarith : g<1) hκ hk hM hN hH
    hxmn hnu hhu (Nat.le_refl M) (Nat.le_refl (2*M)) (by omega) w hw
    (show 0≤C*X^(2-19*κ) by positivity) hd hcover
    (fun j _ hu hlarge => hbands _ _ ξ hu hlarge)
  have hsq := hp.trans (band_budget_power hg0 (by linarith) hx hκ hC.le hj hv)
  have hpow : (X^(1-2*κ))^2=X^(2-4*κ) := by
    rw [←Real.rpow_mul_natCast (zero_le_one.trans hx)]
    congr 1
    push_cast
    ring
  have he : (Real.sqrt A*X^(1-2*κ))^2=A*X^(2-4*κ) := by
    rw [mul_pow,Real.sq_sqrt hA,hpow]
  have hright : 0≤Real.sqrt A*X^(1-2*κ) := by positivity
  rw [←he] at hsq
  by_contra! h
  nlinarith only [mul_self_lt_mul_self hright h,hsq]

end
end RivatSargos2001

/-! The Heath--Brown free variable in the short Rivat--Sargos range. -/
namespace RivatSargos2001
open Filter Finset
noncomputable section

theorem hb_short_typeI_cells_saving {g η : ℝ} (hg : 2426/2817<g) (hg1 : g≤9/10)
    (hη : 0<η) : hbRangeSaving g (1-g+η) false := by
  let κ := min ((g-2426/2817)/10000) (η/10)
  have hκ : 0<κ := lt_min (by linarith only [hg]) (by positivity)
  have hk : κ≤(g-2426/2817)/10000 := min_le_left _ _
  have hκe : κ≤η/10 := min_le_right _ _
  have he : 6*κ<η := by linarith only [hη,hκe]
  obtain ⟨B,hB,hrec⟩ := rs_short_rectangle_saving hg hg1 hκ hk (show 3*κ<η/2 by linarith only [he])
  have hsc := rs_short_rank_scales hg hg1 hκ hk he
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and (hrec.and hsc))
  refine ⟨κ/2,κ/2,1+B,by positivity,by positivity,by positivity,⌈8*R⌉₊,?_⟩
  intro X hX r _ H hH hHu e hsplit M _ hLo hHi a ha w
  let N := (2^e:ℕ)
  let x := ((max 1 M:ℕ):ℝ)*N
  have hxn : (X:ℝ)<8*x := by
    dsimp only [x,N]
    push_cast
    exact_mod_cast (show X<8*(max 1 M*2^e) by simpa only [Nat.mul_assoc] using hLo)
  have hxX : x≤(X:ℝ) := by dsimp only [x,N]; exact_mod_cast hHi
  have hR' : R≤x := by
    have h1 := Nat.le_ceil (8*R)
    have h2 : (⌈8*R⌉₊:ℝ)≤X := by exact_mod_cast hX
    linarith only [h1,h2,hxn]
  obtain ⟨hx,hrect,hscale⟩ := hR x hR'
  have xp := zero_lt_one.trans_le hx
  have ht : (X:ℝ)^(2*(1-g+η)) ≤ 65536*(N:ℝ) ∧ (N:ℝ)≤32*(X:ℝ)^(1/3:ℝ) := by
    dsimp only [N]
    push_cast
    exact hsplit
  obtain ⟨hM,hMX,hNX,hxmn,hnl,hnu,hhu,hedge⟩ :=
    hscale (X := X) (M := M) (H := H) (e := e) rfl hLo hHi ht.1 ht.2 hHu
  have hn : 1≤N := Nat.one_le_two_pow
  obtain ⟨hQ,hmodes⟩ := hrect hM hn hH hxmn hnl hnu hhu
  let L := 2+Real.log ((2*N+1:ℕ):ℝ)
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have hLN : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog : 1+Real.log (N:ℝ)≤L := by
    have h := Real.log_le_log hN (show (N:ℝ)≤((2*N+1:ℕ):ℝ) by exact_mod_cast (show N≤2*N+1 by omega))
    dsimp only [L]
    linarith only [h]
  have hL : 0≤L := by linarith only [hlog,hLN]
  have hcap : L≤x^(κ/8) := hQ
  have hsum := hb_short_cell_from_rectangle (e := e) (r := r) hM hMX hNX a ha w
    (show 0≤B*x^(1-2*κ) by positivity) hmodes
  have h1 : x^(1-2*κ)*x^(κ/8)≤x^(1-κ/2) := by
    rw [←Real.rpow_add xp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith only [hκ]
  have h2 : (x^(κ/8))^2*x^(1-2*κ)≤x^(1-κ/2) := by
    rw [←Real.rpow_mul_natCast xp.le,←Real.rpow_add xp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [hκ]
  have hE := (mul_le_mul hedge (hlog.trans hcap) (by linarith only [hLN]) (Real.rpow_nonneg xp.le _)).trans h1
  have hT := ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hcap 2) (Real.rpow_nonneg xp.le (1-2*κ))).trans h2)
  apply hsum.trans
  calc
    _ ≤ (1+B)*x^(1-κ/2) := by
      change (H:ℝ)*M*(1+Real.log (N:ℝ))+L^2*(B*x^(1-2*κ))≤_
      linarith only [hE,mul_le_mul_of_nonneg_left hT hB]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow xp.le (by linarith only [hxX]) (by linarith only [hk,hg1])

end
end RivatSargos2001
