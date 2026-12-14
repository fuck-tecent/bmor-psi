import Conjectures.Goldbach.Ogp00ElliottAll.Part07
import Conjectures.Goldbach.Ogp00ElliottAll.Part01
import Conjectures.Goldbach.Ogp00ElliottAll.Part04
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.RoughMRTScale
namespace AllScalesEPSElliott
open Real Filter MeasureTheory
noncomputable section

private theorem short_length_saving :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, exp (L^(199/200:ℝ))/2 ≤ D →
      10 ≤ D ∧ log (log D)/log D ≤ 10*L^(-(81/100:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<19/200)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<199/200)).eventually_ge_atTop 20]
    with L hL hsplit hlarge D hD
  have hp : 0 < L := by linarith
  change 2 ≤ L^(19/200:ℝ) at hsplit
  change 20 ≤ L^(199/200:ℝ) at hlarge
  have hD₁ : 10 ≤ D := by linarith only [hD,hlarge,add_one_le_exp (L^(199/200:ℝ))]
  have hD₀ : 0 < D := by linarith
  have hlog := log_le_log (by positivity) hD
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hlog
  have hv := mul_le_mul_of_nonneg_left hsplit (rpow_nonneg hp.le (9/10:ℝ))
  rw [← rpow_add hp,show (9/10+19/200:ℝ)=199/200 by norm_num] at hv
  have hx : L^(9/10:ℝ) ≤ log D := by linarith only [hlog,hv,hlarge,log_two_lt_d9]
  have hlpos := (rpow_pos_of_pos hp _).trans_le hx
  have hpow : L^(81/100:ℝ) ≤ (log D)^(9/10:ℝ) := by
    rw [show (81/100:ℝ) = (9/10)*(9/10) by norm_num,rpow_mul hp.le]
    exact rpow_le_rpow (rpow_nonneg hp.le _) hx (by norm_num)
  refine ⟨hD₁,?_⟩
  calc
    _ ≤ ((log D)^(1/10:ℝ)/(1/10:ℝ))/log D :=
      div_le_div_of_nonneg_right (log_le_rpow_div hlpos.le (by norm_num)) hlpos.le
    _ = 10/((log D)^(9/10:ℝ)) := by
      rw [div_eq_div_iff (by positivity) (rpow_pos_of_pos hlpos _).ne']
      have he : (log D)^(1/10:ℝ)*(log D)^(9/10:ℝ) = log D := by rw [← rpow_add hlpos]; norm_num
      linarith only [he]
    _ ≤ _ := by
      rw [rpow_neg hp.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hp _) hpow) (by norm_num)

theorem elliott_rough_short_mean (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X Y D : ℝ) (f : ℕ → ℂ),
      IsOneBoundedMultiplicative f → 0 < X → X/2 ≤ Y → Y ≤ X^2 → L^(1000:ℝ) ≤ log X →
      L ≤ exp (elliottMStar f X/40) → exp (L^(199/200:ℝ))/2 ≤ D → D ≤ Y →
      ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ C*Y*D*L^(-(81/100:ℝ)) := by
  obtain ⟨C,hC,hest⟩ := hmrt.estimate
  refine ⟨12*C,by positivity,?_⟩
  filter_upwards [short_length_saving,eventually_ge_atTop (2:ℝ)] with L hlen hL
  intro X Y D f hf hX hXY hYX hLX hM hD hDY θ
  obtain ⟨h10,hs⟩ := hlen D hD
  have hY : 0 < Y := by linarith
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hlogX := log_le_log hX (by linarith : X ≤ Y*2)
  rw [log_mul hY.ne' (by norm_num)] at hlogX
  have hLpow : L^(900:ℝ)*L^(100:ℝ) = L^(1000:ℝ) := by rw [← rpow_add hLp]; norm_num
  have h100 : 2 ≤ L^(100:ℝ) := hL.trans (self_le_rpow_of_one_le hLm (by norm_num))
  have hbig := mul_le_mul_of_nonneg_left h100 (rpow_nonneg hLp.le (900:ℝ))
  rw [hLpow] at hbig
  have hYlog : L^(900:ℝ) ≤ log Y := by
    have := one_le_rpow hLm (by norm_num : 0 ≤ (900:ℝ))
    linarith only [hLX,hlogX,hbig,this,log_two_lt_d9]
  have hlogPos : 0 < log Y := lt_of_lt_of_le (rpow_pos_of_pos hLp (900:ℝ)) hYlog
  have hlogD : 1 ≤ log D :=
    (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans (by linarith))
  have hq : 1 ≤ mrtQ Y D := le_min
    (one_le_rpow ((one_le_rpow hLm (by norm_num)).trans hYlog) (by norm_num)) (one_le_pow₀ hlogD)
  have hcap : mrtQ Y D ≤ (log (2*X^2))^(1/125:ℝ) := by
    apply (min_le_left ..).trans
    apply rpow_le_rpow hlogPos.le _ (by norm_num)
    exact log_le_log hY (hYX.trans (by nlinarith only [sq_nonneg X]))
  have hdist := elliott_mrt_distance (fun p hp => hf.2.1 _ hp.pos) hY.le hXY hYX hq hcap
  have hm' := (log_le_iff_le_exp hLp).mpr hM
  have hpret : exp (-mrtDistance f Y (mrtQ Y D)/20) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_def_of_pos hLp,exp_le_exp]
    linarith only [hm',hdist,log_nonneg hLm]
  have hlogSave : 1/(log Y)^(1/700:ℝ) ≤ L^(-(81/100:ℝ)) := by
    rw [rpow_neg hLp.le,one_div]
    apply inv_anti₀ (rpow_pos_of_pos hLp _)
    calc
      _ ≤ L^((900:ℝ)*(1/700:ℝ)) := rpow_le_rpow_of_exponent_le hLm (by norm_num)
      _ = (L^(900:ℝ))^(1/700:ℝ) := rpow_mul hLp.le _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hLp.le _) hYlog (by norm_num)
  apply (hest Y D h10 hDY f hf.1 hf.2.1 hf.2.2 θ).trans
  have herr := add_le_add (add_le_add hpret hs) hlogSave
  have hz := mul_le_mul_of_nonneg_left herr (show 0 ≤ C*D*Y by positivity)
  linarith only [hz]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.RoughMovingCorrelation
namespace AllScalesEPSElliott.HighFrequency
open Real Finset Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section

private def zeroAtOrigin (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else f n

private theorem zeroAtOrigin_norm (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖zeroAtOrigin f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [zeroAtOrigin,hn,Nat.pos_of_ne_zero,hf]

private theorem shortSum_zeroAtOrigin (f : ℕ → ℂ) (θ D x : ℝ) :
    shortSum (zeroAtOrigin f) θ D x = shortSum f θ D x := by
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (le_max_left 1 _).trans (mem_Icc.mp hn).1
  simp [zeroAtOrigin,hn'.ne']

private theorem reciprocal_sum_le (D : ℕ) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Ico D (2*D)) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
      apply sum_le_sum
      intro z hz
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
        (inv_anti₀ hDp (by exact_mod_cast (mem_Ico.mp (hs hz)).1))
    _ = s.card/D := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast
      (show s.card ≤ D from by simpa [two_mul] using card_le_card hs))

theorem moving_rough_fixed_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ))) := by
  obtain ⟨C,hC,hshort⟩ := elliott_rough_short_mean hmrt
  obtain ⟨K,hK,hfour⟩ := weighted_rough_fourier hM
  refine ⟨4+3*C*K,by positivity,?_⟩
  filter_upwards [hshort,hfour,eventually_ge_atTop (10:ℝ)] with L hm hs hL
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hDr : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD₀
  have hDp : 0 < D := by exact_mod_cast hDr
  have hYp : 0 < Y := by exact_mod_cast (show 0 < (Y:ℝ) by linarith)
  have hr : 0 < (h:ℝ) := by exact_mod_cast hh
  have hpow : 8*L ≤ L^(1000:ℝ) := by
    have hz : 8 ≤ L^(999:ℝ) := by
      apply (show (8:ℝ) ≤ L by linarith).trans (self_le_rpow_of_one_le hLm (by norm_num))
    calc
      _ ≤ L^((1:ℝ))*L^(999:ℝ) := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hz hLp.le
      _ = _ := by rw [← rpow_add hLp]; norm_num
  have hybig : exp (6*L) ≤ (Y:ℝ) := by
    rw [← le_log_iff_exp_le (by exact_mod_cast hYp)]
    have hhlog := log_le_log hX (by linarith only [hXY] : X ≤ (Y:ℝ)*2)
    rw [log_mul (by exact_mod_cast hYp.ne') (by norm_num)] at hhlog
    linarith only [hhlog,hpow,hLX,log_two_lt_d9,hL]
  have heh : (h:ℝ) ≤ exp L := hhL.trans (by linarith only [add_one_le_exp L])
  have hdmax : (↑(h*D):ℝ) ≤ exp (3*L) := by
    rw [Nat.cast_mul,show 3*L=L+2*L by ring,exp_add]
    gcongr
  have hdmin : exp (L^(199/200:ℝ))/2 ≤ (↑(h*D):ℝ) := hD₀.trans
    (by exact_mod_cast Nat.le_mul_of_pos_left D hh)
  let t := s.image (h*·)
  let w (k : ℕ) := a (k/h)/(k/h:ℕ)
  have inj : Set.InjOn (h*·) s := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  have hw (z : ℕ) : w (h*z) = a z/z := by simp [w,Nat.mul_div_cancel_left _ hh]
  have ht : t ⊆ Ico (h*D) (2*(h*D)) := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (hset hz)
    exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ hlo,by
      simpa only [mul_left_comm] using Nat.mul_lt_mul_of_pos_left hhi hh⟩
  have hmom := (hs D s h a (by exact_mod_cast hh.ne') hD₀ hset hrough ha).2
  have hpoly : trigSum t (fun k => (k:ℤ)) w =
      trigSum s (fun z => (h:ℤ)*z) (fun z => a z/z) := by
    simp only [t,trigSum,sum_image inj,hw,Nat.cast_mul]
  have hfour' : (∫ θ, ‖trigSum t (fun k => (k:ℤ)) w θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      (K*h)/((h*D:ℕ):ℝ)*L^(-(396:ℝ)/100) := by
    rw [hpoly,Nat.cast_mul,mul_comm K (h:ℝ),mul_div_mul_left _ _ hr.ne']
    simpa only [neg_div] using hmom
  have he (θ : ℝ) := hm X Y (h*D:ℕ) f hf hX hXY hYX hLX hMstar hdmin
    (hdmax.trans ((exp_le_exp.mpr (by linarith only [hL])).trans hybig)) θ
  have hshort' (θ : ℝ) : (∫ x in (0:ℝ)..Y, ‖shortSum (zeroAtOrigin f) θ (h*D:ℕ) x‖) ≤
      (C*L^(-(1/2:ℝ)))*Y*(h*D:ℕ)*L^(-(31:ℝ)/100) := by
    simp_rw [shortSum_zeroAtOrigin]
    apply (he θ).trans_eq
    rw [show -(81/100:ℝ)= -(1/2:ℝ)+ (-(31:ℝ)/100) by norm_num,rpow_add hLp]
    ring
  have hb := rough_progression_correlation b Y (h*D) hYp (Nat.mul_pos hh hDp)
    t w (zeroAtOrigin f) (fun n => conj (zeroAtOrigin g n)) ht (zeroAtOrigin_norm f hf.2.1)
    (fun n => by simpa using zeroAtOrigin_norm g hg n) hLm (by positivity : 0 ≤ K*(h:ℝ))
    (by positivity : 0 ≤ C*L^(-(1/2:ℝ))) hfour' hshort'
  have hcorr : (∑ v ∈ Icc 1 Y, ∑ k ∈ t, w k*(if (v:ZMod l)=b then zeroAtOrigin f v else 0) *
        conj (conj (zeroAtOrigin g (v+k)))) =
      ∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z)*(if (v:ZMod l)=b then f v else 0)*g (v+h*z) := by
    apply sum_congr rfl
    intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    rw [sum_image inj]
    apply sum_congr rfl
    intro z _
    simp [hw,zeroAtOrigin,hv'.ne']
  rw [hcorr] at hb
  have hmass : (∑ k ∈ t, ‖w k‖) ≤ 1 := by
    simpa only [t,sum_image inj,hw] using reciprocal_sum_le D hDp s a hset ha
  have hend : 2*((h*D:ℕ):ℝ)*(∑ k ∈ t, ‖w k‖)/Y ≤ 2*L^(-(21/20:ℝ)) := by
    calc
      _ ≤ 2*exp (3*L)*1/exp (6*L) := by gcongr
      _ = 2*exp (-(3*L)) := by rw [show -(3*L)=3*L-6*L by ring,exp_sub]; ring
      _ ≤ _ := by
        rw [rpow_def_of_pos hLp]
        gcongr
        linarith only [log_le_sub_one_of_pos hLp,hL]
  have heq : L^(-(1/2:ℝ))*L^(-(105:ℝ)/100) = L^(-(31/20:ℝ)) := by
    rw [← rpow_add hLp]; norm_num
  have h105 : -(105:ℝ)/100 = -(21/20:ℝ) := by norm_num
  apply hb.trans
  calc
    _ ≤ (2+3*(C*L^(-(1/2:ℝ)))*(K*h))*L^(-(105:ℝ)/100) + 2*L^(-(21/20:ℝ)) := add_le_add le_rfl hend
    _ = 4*L^(-(21/20:ℝ)) + (3*C*K)*(h*L^(-(31/20:ℝ))) := by
      rw [← heq,h105]
      ring
    _ ≤ _ := by
      have h₁ := mul_nonneg (show 0 ≤ 3*C*K by positivity) (rpow_nonneg hLp.le (-(21/20:ℝ)))
      have h₂ := mul_nonneg (show 0 ≤ (h:ℝ) by positivity) (rpow_nonneg hLp.le (-(31/20:ℝ)))
      linarith only [h₁,h₂]

theorem moving_rough_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b*z then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          l*(C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ)))) := by
  obtain ⟨C,hC,hest⟩ := moving_rough_fixed_residue hM hmrt
  refine ⟨C,hC,?_⟩
  filter_upwards [hest] with L hest
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  let term (z : ℕ) (c : ZMod l) := ∑ v ∈ Icc 1 Y,
    (a z/z)*(if (v:ZMod l)=c then f v else 0)*g (v+h*z)
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply split_shift_residues s (fun z => term z (b*z)*(Y:ℂ)⁻¹)
  intro k
  let t := s.filter (fun z : ℕ => (z:ZMod l)=k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b*z) = term z (b*k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b*z))*(Y:ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht : t ⊆ s := filter_subset ..
  have hres := hest X Y D h l (b*k) t a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL
    (ht.trans hset) (fun z hz => hrough z (ht hz)) (fun z hz => ha z (ht hz))
  rwa [sum_comm,div_eq_mul_inv] at hres

end
end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassDivisors
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset
open scoped Pointwise Classical
noncomputable section

theorem divisor_union_mass (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 1 ≤ G.W) :
    (∑ d ∈ G.D.biUnion Nat.divisors, (d : ℝ)⁻¹) ≤
        ∏ i, (1 + ∑ p ∈ G.bands i, (p : ℝ)⁻¹) ∧
      (∏ i, (1 + ∑ p ∈ G.bands i, (p : ℝ)⁻¹)) ≤ 2^G.J * G.V := by
  let B (i : Fin G.J) := insert 1 (G.bands i)
  let labels := Fintype.piFinset B
  let prod (x : Fin G.J → ℕ) := ∏ i, x i
  have hsub : G.D.biUnion Nat.divisors ⊆ labels.image prod := by
    intro d hd
    obtain ⟨n,hn,hd⟩ := mem_biUnion.mp hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    change d ∈ ((∏ i, (x i : ℕ)).divisors : Set ℕ) at hd
    rw [nat_divisors_prod,coe_prod, Set.mem_fintype_prod] at hd
    obtain ⟨y,hy,he⟩ := hd
    apply mem_image.mpr ⟨y,?_,he⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := Nat.mem_divisors.mp (hy i)
    rcases (G.tuple_entry_prime ha x i).eq_one_or_self_of_dvd _ hh.1 with h | h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (h ▸ (x i).2))
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  have hB (i : Fin G.J) : ∑ p ∈ B i, (p:ℝ)⁻¹ = 1 + ∑ p ∈ G.bands i, (p:ℝ)⁻¹ := by
    have hn : 1 ∉ G.bands i := fun h => Nat.not_prime_one (hY i _ h).1
    simp [B,hn]
  constructor
  · calc
      _ ≤ ∑ d ∈ labels.image prod, (d:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ labels, ((prod x : ℕ):ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∏ i, ∑ p ∈ B i, (p:ℝ)⁻¹ := by
        simp [labels,prod,Finset.prod_univ_sum]
      _ = _ := prod_congr rfl (fun i _ => hB i)
  · have hh := ha.2.2.2.2.2.2.2.2.2.2.2.1
    change _ ≤ _ * ∏ i, ∑ p ∈ G.bands i, (p:ℝ)⁻¹
    rw [← show (∏ _i : Fin G.J, (2:ℝ)) = 2^G.J by simp,← prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => by positivity)
    intro i _
    have h := (hh i).1
    linarith only [h,hW]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringPartial
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter DirectedSpectral
open scoped Classical
noncomputable section

private theorem fiber_dyadic (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hL : 1 < G.L) {j q t : ℕ} (hs : (G.missingShifts j q t).Nonempty) :
    ∃ D ∈ G.missingShifts j q t, exp (G.L^(199/200:ℝ))/2 ≤ (D:ℝ) ∧ (D:ℝ) ≤ exp (2*G.L) ∧
      G.missingShifts j q t ⊆ Ico D (2*D) ∧
      ∀ z ∈ G.missingShifts j q t, ∀ p ∈ primesTo (exp (G.L^(99/100:ℝ))), ¬p ∣ z := by
  let s := G.missingShifts j q t
  let D := s.min' hs
  have hd : D ∈ s := min'_mem _ _
  have geom (z : ℕ) (hz : z ∈ s) := G.partial_divisor_geometry ha hL
    (mem_product.mp (mem_filter.mp (mem_filter.mp hz).2.2).1).1 (dvd_mul_left z t) (mem_filter.mp hz).2.1
  obtain ⟨hm,hM,_⟩ := geom D hd
  refine ⟨D,hd,by linarith only [hm,exp_pos (G.L^(199/200:ℝ))],hM,?_,fun z hz => (geom z hz).2.2⟩
  intro z hz
  have hz' := (mem_filter.mp hz).2
  have hd' := (mem_filter.mp hd).2
  have hx := (exp_pos _).trans_le ha.2.1
  have hy := G.splitPrefix_scale ha hz'.2 rfl (by omega : 0 < z)
  have hy' := G.splitPrefix_scale ha hd'.2 rfl (by omega : 0 < D)
  have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
  have heta : G.η ≤ 1/2 := by
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hh : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  have hbound : (G.X*(1/2))*(z:ℝ) < G.X*D :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hx.le) (Nat.cast_nonneg _)).trans_lt
      (hy.1.trans_le hy'.2)
  rw [mul_assoc,mul_lt_mul_iff_right₀ hx] at hbound
  exact mem_Ico.mpr ⟨min'_le _ _ hz,by exact_mod_cast (show (z:ℝ) < 2*D by linarith only [hbound])⟩

private theorem pad_weight_total (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) :
    (∑ q ∈ G.padLabels, u q/q) = G.S := by
  unfold padLabels
  rw [sum_image (G.q_paddingProduct_injOn ha)]
  have hs : G.S = effectivePaddingMass G.Q (fun _ => 1) := by simp [S,effectivePaddingMass]
  rw [hs,effectivePaddingMass_eq_sum]
  apply sum_congr rfl
  intro t ht
  rw [u,G.q_paddingFactors ha (mem_powerset.mp ht)]
  simp [effectivePaddingWeight,paddingProduct,prod_div_distrib]

private theorem fiber_factor (G : Stage2Graph.Data) (j q t : ℕ) (f g : ℕ → ℂ) :
    let Y := ⌊G.T j⌋₊/(q*t)
    ∑ z ∈ G.missingShifts j q t, G.mainTerm f g j q t z =
      ((G.T j:ℂ)⁻¹*(u q:ℂ)*(‖f (q*t)*g (q*t)‖:ℂ)) *
        ∑ v ∈ Icc 1 Y, ∑ z ∈ G.missingShifts j q t,
          (signedPhase f g z/z)*(if (v:ZMod G.l) = (G.b:ZMod G.l)*z then f v else 0)*g (v+G.h*z) := by
  dsimp only
  rw [sum_comm (s:=Icc 1 _) (t:=G.missingShifts j q t),mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [mainTerm,scalarPrefix,mul_assoc]
  congr 1
  rw [mul_sum]
  congr 2
  apply sum_congr rfl
  intro v _
  split <;> simp

theorem partial_centering_transfer (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ},
      G.L=L → G.Admissible A → 1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      L ≤ exp (elliottMStar f G.X/40) →
      ‖∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors.filter (fun t => t≠e.1),
        G.mainTerm f g j e.2 t (e.1/t)‖ ≤ G.S*G.V*
          (C*G.l/G.η*2^G.J*(L^(-(1/20:ℝ)) + G.h*L^(-(11/20:ℝ)))) := by
  obtain ⟨C,hC,hest⟩ := HighFrequency.moving_rough_residue hM hmrt
  refine ⟨101*C,by positivity,?_⟩
  filter_upwards [hest,eventually_ge_atTop (10:ℝ)] with L hest hL G A hGL ha hA hW f g hf hg hMstar
  subst L
  let : NeZero G.l := ⟨Nat.ne_of_gt ha.2.2.2.2.1⟩
  have hx := (exp_pos _).trans_le ha.2.1
  have hLp : 0 < G.L := by linarith
  have hLX : G.L^(1000:ℝ) ≤ log G.X :=
    (rpow_le_rpow_of_exponent_le ha.1 hA).trans ((le_log_iff_exp_le hx).mpr ha.2.1)
  let E := (G.l:ℝ)*(C*(G.L^(-(21/20:ℝ))+G.h*G.L^(-(31/20:ℝ))))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hη : 0 < G.η := exp_pos _
  have hu (q : ℕ) : 0 ≤ u q := by unfold u; positivity
  have hbin (j q t : ℕ) :
      ‖∑ z ∈ G.missingShifts j q t,G.mainTerm f g j q t z‖ ≤ (u q/q)*(t:ℝ)⁻¹*E := by
    by_cases! hn : (G.missingShifts j q t).Nonempty
    · obtain ⟨D,hd,hlo,hhi,hset,hrough⟩ := fiber_dyadic G ha (by linarith) hn
      obtain ⟨hz,he⟩ := (mem_filter.mp hd).2
      obtain ⟨hsq,hq,_,_⟩ := G.binPair_factors ha he
      have ht : t ≠ 0 := fun h => hsq.ne_zero (by simp [h])
      have hr := Nat.mul_pos hq (Nat.pos_of_ne_zero ht)
      let Y := ⌊G.T j⌋₊/(q*t)
      have hY := G.binPair_quotient_range ha hA hL he rfl hz
      have hYp : 0 < (Y:ℝ) := (half_pos hx).trans_le hY.1
      have hh := ha.2.2.2.1.trans (rpow_le_self_of_one_le ha.1 (by norm_num))
      have hcoeff (z : ℕ) : ‖signedPhase f g z‖ ≤ 1 := by
        simpa [signedPhase,extractionPhase] using norm_sgn0_le_one (f z*g z)
      have hc := hest G.X Y D G.h G.l G.b (G.missingShifts j q t) (signedPhase f g) f g
        hf hg.2.1 hx hY.1 hY.2 hLX hMstar hlo hhi ha.2.2.1 hh hset hrough (fun z _ => hcoeff z)
      change ‖_/(Y:ℂ)‖ ≤ E at hc
      rw [norm_div,Complex.norm_natCast,div_le_iff₀ hYp] at hc
      rw [fiber_factor]
      simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu q),
        abs_norm,abs_of_pos (show 0 < G.T j from mul_pos hx (exp_pos _))]
      have hval : ‖f (q*t)*g (q*t)‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ hr)).trans (hf.2.1 _ hr)
      rw [norm_mul] at hval
      have hT := mul_pos hx (exp_pos ((j:ℝ)*G.η))
      change 0 < G.T j at hT
      have hfloor : (Y:ℝ) ≤ G.T j/(q*t:ℕ) := Nat.cast_div_le.trans
        (div_le_div_of_nonneg_right (Nat.floor_le hT.le) (Nat.cast_nonneg _))
      calc
        _ ≤ ((G.T j)⁻¹*u q*1)*(E*(G.T j/(q*t:ℕ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hval (mul_nonneg (inv_nonneg.mpr hT.le) (hu q)))
            (hc.trans (mul_le_mul_of_nonneg_left hfloor hE)) (norm_nonneg _) (by simpa using mul_nonneg (inv_nonneg.mpr hT.le) (hu q))
        _ = u q/q*(t:ℝ)⁻¹*E := by push_cast; field_simp [ht,hq.ne',hT.ne']
    · rw [hn,sum_empty,norm_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg (hu q) (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))) hE
  have regroup (j : ℕ) := partial_divisor_fibers G j (fun q t z => G.mainTerm f g j q t z)
  simp_rw [regroup]
  have hpoint (j : ℕ) : ‖∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels,
      ∑ z ∈ G.missingShifts j q t,G.mainTerm f g j q t z‖ ≤ G.S*(2^G.J*G.V)*E := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels, (u q/q)*(t:ℝ)⁻¹*E :=
        sum_le_sum fun q _ => (norm_sum_le ..).trans (sum_le_sum fun t _ => hbin j q t)
      _ = G.S*(∑ t ∈ G.subLabels,(t:ℝ)⁻¹)*E := by
        simp_rw [← sum_mul,← mul_sum]
        rw [← sum_mul,pad_weight_total G ha]
      _ ≤ _ := by
        have hm := G.divisor_union_mass ha hW
        have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.1.trans hm.2) hS) hE
  have hb : (G.bins.card:ℝ) ≤ 101*G.L/G.η := by
    have hh : G.η ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    simp only [bins,Nat.card_Icc,Nat.sub_zero,Nat.cast_add_one]
    have hl := Nat.floor_le (by positivity : 0 ≤ 100*G.L/G.η)
    rw [le_div_iff₀ hη] at hl ⊢
    linarith only [hl,hL,hh]
  have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hV : 0 ≤ G.V := prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j ∈ G.bins, G.S*(2^G.J*G.V)*E := sum_le_sum fun j _ => hpoint j
    _ ≤ (101*G.L/G.η)*(G.S*(2^G.J*G.V)*E) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      have hpow (a b : ℝ) (hab : 1+a=b) : G.L*G.L^a=G.L^b := by
        calc
          _ = G.L^(1:ℝ)*G.L^a := by rw [rpow_one]
          _ = _ := by rw [← rpow_add hLp,hab]
      rw [← hpow (-(21/20:ℝ)) (-(1/20:ℝ)) (by norm_num),
        ← hpow (-(31/20:ℝ)) (-(11/20:ℝ)) (by norm_num)]
      dsimp only [E]
      ring

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringFull
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real
open scoped Classical
noncomputable section

private theorem bounded_prefix_move (F : ℕ → ℂ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    {X y η : ℝ} (hy : 0 < y) (hle : y ≤ X) (hlo : X*exp (-η) ≤ y) :
    ‖(∑ n ∈ Icc 1 ⌊y⌋₊, F n)/(y:ℂ) - (∑ n ∈ Icc 1 ⌊X⌋₊, F n)/(X:ℂ)‖ ≤ 2*η+1/X := by
  let P := ∑ n ∈ Icc 1 ⌊y⌋₊, F n
  let S := Ioc ⌊y⌋₊ ⌊X⌋₊
  let D := ∑ n ∈ S, F n
  have hX := hy.trans_le hle
  have hN := Nat.floor_mono hle
  have hsplit : (∑ n ∈ Icc 1 ⌊X⌋₊, F n) = P + D := by
    have hun : Icc 1 ⌊X⌋₊ = Icc 1 ⌊y⌋₊ ∪ S := by ext n; simp [S]; omega
    rw [hun,sum_union (disjoint_left.mpr (fun n hn hs => (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hs).1))]
  have hp : ‖P‖ ≤ y := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun n (hn : n ∈ Icc 1 ⌊y⌋₊) => hF n (mem_Icc.mp hn).1).trans
    simpa using Nat.floor_le hy.le
  have hd : ‖D‖ ≤ X-y+1 := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun n (hn : n ∈ S) => hF n (by have := (mem_Ioc.mp hn).1; omega)).trans
    simp only [S,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.cast_sub hN]
    linarith only [Nat.floor_le hX.le,Nat.lt_floor_add_one y]
  have hcoef : 0 ≤ y⁻¹-X⁻¹ := sub_nonneg.mpr (inv_anti₀ hy hle)
  have he : P/(y:ℂ) - (P+D)/(X:ℂ) = P*((y⁻¹-X⁻¹:ℝ):ℂ) - D/(X:ℂ) := by push_cast; ring
  rw [hsplit,he]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_div,Complex.norm_of_nonneg hcoef,Complex.norm_of_nonneg hX.le]
  have hdelta : (X-y)/X ≤ η := by
    rw [div_le_iff₀ hX]
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-η)) hX.le
    linarith only [hh,hlo]
  calc
    _ ≤ y*(y⁻¹-X⁻¹)+(X-y+1)/X := add_le_add (mul_le_mul_of_nonneg_right hp hcoef) (div_le_div_of_nonneg_right hd hX.le)
    _ = 2*((X-y)/X)+1/X := by field_simp; ring
    _ ≤ _ := by linarith only [hdelta]

def normalizedPrefix (G : Stage2Graph.Data) (f g : ℕ → ℂ) :=
  elliottProgressionSum f g G.X G.h G.l G.b/(G.X:ℂ)

private theorem full_term_error (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) :
    ‖G.mainTerm f g j q d 1 -
      ((u q*‖f (d*q)*g (d*q)‖/((d*q:ℕ):ℝ):ℝ):ℂ)*G.normalizedPrefix f g‖ ≤
      u q/((d*q:ℕ):ℝ)*(2*G.η + 1/G.X) := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have hr : 0 < d*q := Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero) hq
  have hx := (exp_pos _).trans_le ha.2.1
  have hT : 0 < G.T j := mul_pos hx (exp_pos _)
  let F (n : ℕ) := if (n:ℤ) ≡ G.b [ZMOD (G.l:ℤ)] then f n*g (n+G.h) else 0
  let y := G.T j/(d*q:ℕ)
  have hy : 0 < y := div_pos hT (by exact_mod_cast hr)
  have hm (n : ℕ) (hn : 0 < n) : ‖F n‖ ≤ 1 := by
    dsimp only [F]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ (by omega))).trans (hf.2.1 _ hn)
    · simp
  have hpref := bounded_prefix_move F hm hy (G.binPair_scale ha he).2 (G.binPair_scale ha he).1.le
  have hsum : G.scalarPrefix f g (⌊G.T j⌋₊/(q*d)) 1 = ∑ n ∈ Icc 1 ⌊y⌋₊, F n := by
    rw [mul_comm q d,quotient_prefix_floor _ hr hT.le]
    unfold scalarPrefix
    apply sum_congr rfl
    intro n _
    simp [F,← ZMod.intCast_eq_intCast_iff]
  let w := u q*‖f (d*q)*g (d*q)‖/((d*q:ℕ):ℝ)
  have hu : 0 ≤ u q := by unfold u; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwle : w ≤ u q/((d*q:ℕ):ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [norm_mul]
    exact mul_le_of_le_one_right hu ((mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 _ hr)).trans (hf.2.1 _ hr))
  have hs : signedPhase f g 1 = 1 := by simp [signedPhase,extractionPhase,hf.1,hg.1,sgn0]
  have hmain : G.mainTerm f g j q d 1 =
      (w:ℂ)*((∑ n ∈ Icc 1 ⌊y⌋₊, F n)/(y:ℂ)) := by
    rw [mainTerm,hs,hsum]
    dsimp only [w,y]
    push_cast
    rw [Nat.mul_comm q d]
    field_simp [hd.ne_zero,hq.ne',hT.ne']
  rw [hmain]
  change ‖(w:ℂ)*_ - (w:ℂ)*_‖ ≤ _
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg hw]
  exact mul_le_mul hwle hpref (norm_nonneg _) (div_nonneg hu (Nat.cast_nonneg _))

theorem full_divisibility_transfer (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) :
    ‖(∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, G.mainTerm f g j e.2 e.1 1) -
      (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤
        G.S*G.V*(2*G.η+1/G.X) := by
  unfold fullDivisibilityMass
  simp only [Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  let E (j : ℕ) (e : ℕ × ℕ) := G.mainTerm f g j e.2 e.1 1 -
    ((u e.2*‖f (e.1*e.2)*g (e.1*e.2)‖/((e.1*e.2:ℕ):ℝ):ℝ):ℂ)*G.normalizedPrefix f g
  change ‖∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,E j e‖ ≤ _
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, u e.2/((e.1*e.2:ℕ):ℝ)*(2*G.η+1/G.X) := by
      apply sum_le_sum
      intro j _
      apply (norm_sum_le ..).trans
      exact sum_le_sum (fun e he => full_term_error G ha f g hf hg he)
    _ ≤ _ := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (G.untilted_bin_mass_upper ha)
        (by have hx := (exp_pos _).trans_le ha.2.1; have hη : 0 < G.η := exp_pos _; positivity)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringError
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter
open scoped Classical
noncomputable section

private theorem split_length_lower (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hA : 1000 ≤ A) (hL : 10 ≤ G.L) {j d q t z : ℕ} (he : (d,q) ∈ G.binPairs j) (htz : t*z=d) :
    G.L^100 ≤ (↑(⌊G.T j⌋₊/(q*t)):ℝ) := by
  obtain ⟨hd,hq,_,_⟩ := G.binPair_factors ha he
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => hd.ne_zero (by simpa [h] using htz.symm))
  have hz : 0 < z := Nat.pos_of_ne_zero (fun h => hd.ne_zero (by simpa [h] using htz.symm))
  have hx := (exp_pos _).trans_le ha.2.1
  have hL₀ := zero_lt_one.trans_le ha.1
  have hmul : 4*G.L^(100:ℕ) ≤ G.L^A := by
    have hh : 4 ≤ G.L^(900:ℝ) := (show 4 ≤ G.L by linarith).trans (self_le_rpow_of_one_le ha.1 (by norm_num))
    calc
      _ ≤ G.L^(900:ℝ)*G.L^(100:ℝ) := by rw [show G.L^(100:ℝ)=G.L^(100:ℕ) by norm_cast]; gcongr
      _ = G.L^(1000:ℝ) := by rw [← rpow_add hL₀]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le ha.1 hA
  have heta : G.η ≤ 1/2 := by
    have hj : 1 ≤ (G.J:ℝ) := by exact_mod_cast ha.2.2.2.2.2.2.2.2.2.1
    rw [η,exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hj,add_one_le_exp (G.J:ℝ)])
  have hh : 1/2 ≤ exp (-G.η) := by linarith only [heta,add_one_le_exp (-G.η)]
  have hy := (G.splitPrefix_scale ha he htz hz).1
  have hy' : G.X*(1/2) ≤ (G.X*exp (-G.η))*z := (mul_le_mul_of_nonneg_left hh hx.le).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hz))
  have hT : 0 ≤ G.T j := mul_nonneg hx.le (exp_nonneg (j*G.η))
  rw [quotient_prefix_floor _ (Nat.mul_pos hq ht) hT]
  linarith only [Nat.lt_floor_add_one (G.T j/(q*t:ℕ)),hy,hy',hmul,ha.2.1,
    (add_one_le_exp) (G.L^A),one_le_pow₀ ha.1 (n:=100)]

private theorem divisor_card (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q : ℕ} (he : (d,q) ∈ G.binPairs j) : d.divisors.card = 2^G.J := by
  have hd := (G.binPair_factors ha he).1
  have hdd := (mem_product.mp (mem_filter.mp he).1).1
  obtain ⟨x,_,hx⟩ := mem_image.mp hdd
  change G.tupleProduct x=d at hx
  have hn : d.primeFactors.card = G.J := by
    rw [← hx,G.tuple_primeFactors ha x,card_image_of_injective _ (G.tuple_entry_injective ha x)]
    simp
  rw [Nat.card_divisors hd.ne_zero,← hn,← prod_const (s:=d.primeFactors)]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]

set_option maxRecDepth 2048 in

theorem centering_noncoprime_transfer :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L=L → G.Admissible A →
      1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f →
      IsOneBoundedMultiplicative g →
      ‖(∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false) -
        (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors, G.mainTerm f g j e.2 t (e.1/t))‖ ≤
          G.S*G.V*(808/L^98) := by
  filter_upwards [partial_divisor_support,eventually_ge_atTop (10:ℝ)] with L hsupport hL G A hGL ha hA hW f g hf hg
  subst L
  let E := 808*log G.L/G.L^100
  let U := G.L^100
  have hLp := zero_lt_one.trans_le ha.1
  have hE : 0 ≤ E := div_nonneg (mul_nonneg (by norm_num) (log_nonneg ha.1)) (pow_nonneg hLp.le _)
  have hterm (j : ℕ) (e : ℕ × ℕ) (he : e ∈ G.binPairs j) (t : ℕ) (ht : t ∈ e.1.divisors) :
      ‖G.rawTerm f g j e.2 t (e.1/t) - G.mainTerm f g j e.2 t (e.1/t)‖ ≤ u e.2/((e.1*e.2:ℕ):ℝ)*E := by
    obtain ⟨d,q⟩ := e
    have hd := Nat.dvd_of_mem_divisors ht
    have htpos := Nat.pos_of_mem_divisors ht
    have htz := Nat.mul_div_cancel' hd
    have hs := hsupport G rfl ha hW j (d,q) he (d/t) (Nat.div_dvd_of_dvd hd)
    have hh : d/(d/t)=t := Nat.div_eq_of_eq_mul_left
      (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ht))) htz.symm
    simp only [hh] at hs
    exact extraction_error_term G ha he htz f g hf hg (pow_pos hLp 100)
      (split_length_lower G ha hA hL he htz) (fun p hp => (hs.1 p hp).le)
      (div_le_div_of_nonneg_right (by linarith only [hs.2]) (pow_nonneg hLp.le _))
  have hJ : (G.J:ℝ) ≤ log G.L := (ha.2.2.2.2.2.2.2.2.2.2.1).trans
    (div_le_self (log_nonneg ha.1) (by linarith only [hW]))
  have hpow : (2:ℝ)^G.J ≤ G.L := by
    calc
      _ ≤ exp 1^G.J := pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _
      _ = exp (G.J:ℝ) := by rw [← exp_nat_mul]; simp
      _ ≤ _ := (le_log_iff_exp_le hLp).mp hJ
  have hbudget : (2:ℝ)^G.J*E ≤ 808/G.L^98 := by
    unfold E
    calc
      _ ≤ G.L*(808*G.L/G.L^100) := by gcongr; exact log_le_self hLp.le
      _ = _ := by field_simp
  simp_rw [binCorrelation_raw_terms G ha f g]
  simp only [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ _t ∈ e.1.divisors, u e.2/((e.1*e.2:ℕ):ℝ)*E := by
      apply sum_le_sum
      intro j _
      apply (norm_sum_le ..).trans
      exact sum_le_sum fun e he => (norm_sum_le ..).trans (sum_le_sum (hterm j e he))
    _ = (∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,u e.2/((e.1*e.2:ℕ):ℝ))*((2:ℝ)^G.J*E) := by
      simp_rw [sum_mul]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro e he
      rw [sum_const,nsmul_eq_mul,G.divisor_card ha he]
      push_cast
      ring
    _ ≤ _ := mul_le_mul (G.untilted_bin_mass_upper ha) hbudget (by positivity)
      (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringAndDivision
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real Filter
open scoped Classical
noncomputable section

private theorem separated_terms (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) :
    (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors, G.mainTerm f g j e.2 t (e.1/t)) =
      (∑ j ∈ G.bins,∑ e ∈ G.binPairs j,G.mainTerm f g j e.2 e.1 1) +
      ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors.filter (fun t => t≠e.1), G.mainTerm f g j e.2 t (e.1/t) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hd := (G.binPair_factors ha he).1.ne_zero
  have hsplit := sum_filter_add_sum_filter_not e.1.divisors (· = e.1)
    (fun t => G.mainTerm f g j e.2 t (e.1/t))
  rw [Finset.filter_eq',ite_eq_left (Nat.mem_divisors_self e.1 hd),sum_singleton,Nat.div_self (Nat.pos_of_ne_zero hd)] at hsplit
  exact hsplit.symm

theorem moving_centering_transfer (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L=L →
      G.Admissible A → 1000 ≤ A → 1 ≤ G.W → ∀ f g : ℕ → ℂ,
      IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      L ≤ exp (elliottMStar f G.X/40) →
      ‖(∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false) -
        (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g‖ ≤
        C*G.S*G.V*(G.η+G.X⁻¹+L^(-(98:ℝ))+
          G.l/G.η*2^G.J*(L^(-(1/20:ℝ))+G.h*L^(-(11/20:ℝ)))) := by
  obtain ⟨C,hC,hpartial⟩ := partial_centering_transfer hM hmrt
  refine ⟨C+808,by positivity,?_⟩
  filter_upwards [hpartial,centering_noncoprime_transfer] with L hpa her G A hGL ha hA hW f g hf hg hMstar
  subst L
  let B := ∑ j ∈ G.bins,G.binCorrelation j (graphPhase f g) f g false
  let F := ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,G.mainTerm f g j e.2 e.1 1
  let P := ∑ j ∈ G.bins,∑ e ∈ G.binPairs j,∑ t ∈ e.1.divisors.filter (fun t => t≠e.1),
    G.mainTerm f g j e.2 t (e.1/t)
  let main := (G.fullDivisibilityMass f g:ℂ)*G.normalizedPrefix f g
  let R := G.l/G.η*2^G.J*(G.L^(-(1/20:ℝ))+G.h*G.L^(-(11/20:ℝ)))
  have hS : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hV : 0 ≤ G.V := prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hη : 0 < G.η := exp_pos _
  have hx := (exp_pos _).trans_le ha.2.1
  have hLp := zero_lt_one.trans_le ha.1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he := her G rfl ha hA hW f g hf hg
  rw [separated_terms G ha f g] at he
  change ‖B-(F+P)‖ ≤ _ at he
  have hfull := full_divisibility_transfer G ha f g hf hg
  change ‖F-main‖ ≤ _ at hfull
  have hp := hpa G rfl ha hA hW f g hf hg hMstar
  have hpart : ‖P‖ ≤ G.S*G.V*(C*R) := by
    convert hp using 1
    dsimp [R]
    ring
  change ‖B-main‖ ≤ (C+808)*G.S*G.V*(G.η+G.X⁻¹+G.L^(-(98:ℝ))+R)
  have hb : ‖B-main‖ ≤ ‖B-(F+P)‖+‖P‖+‖F-main‖ := by
    rw [show B-main=(B-(F+P)+P)+(F-main) by ring]
    exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
  apply (hb.trans (add_le_add (add_le_add he hpart) hfull)).trans
  rw [rpow_neg hLp.le,show G.L^(98:ℝ)=G.L^(98:ℕ) by norm_cast]
  have hz : (0:ℝ) ≤ (G.L^98)⁻¹ := by positivity
  have hb' : 808/G.L^98+C*R+(2*G.η+1/G.X) ≤
      (C+808)*(G.η+G.X⁻¹+(G.L^98)⁻¹+R) := by
    rw [div_eq_mul_inv,one_div]
    nlinarith only [mul_nonneg hC.le hz,mul_nonneg hC.le hη.le,mul_nonneg hC.le (inv_nonneg.mpr hx.le),
      hη.le,inv_nonneg.mpr hx.le,hR]
  linarith only [mul_le_mul_of_nonneg_left hb' (mul_nonneg hS hV)]

end
end AllScalesEPSElliott.Stage2Graph.Data
