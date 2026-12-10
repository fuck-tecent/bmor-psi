import Conjectures.TwinPrimes.GouRatiosFixedShifts.WindowTransform

open scoped Topology ContDiff
open Complex Real Set Filter MeasureTheory
namespace GouFixed.Window
noncomputable section

theorem moving_decay (k:ℕ) :
    ∃ C:ℝ, 0<C ∧ ∀ {κ ρ:ℝ}, 1≤κ → κ≤2 → 0≤ρ → ρ≤1 → ∀ {s:ℂ},
      0<s.re → s.re≤2 →
      ‖mellin (fun u => (radial κ ρ u:ℂ)) s‖ ≤
        C/(1+|s.im|)*(1+ρ*|s.im|)⁻¹^k := by
  obtain ⟨K,hK,hd⟩ := CompactMellin.compact_mellin_finite_decay k density
    (density_smooth.of_le (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤))) 1 2 density_supp 1 4 one_pos (by norm_num)
  refine ⟨27*K,by positivity,?_⟩
  intro κ ρ hk hk2 hr hr1 s hs hs2
  let z := s+(1/2:ℂ)
  have hzr : z.re=s.re+1/2 := by simp [z]
  have hzi : z.im=s.im := by simp [z]
  have hre : (1+(ρ:ℂ)*z).re=1+ρ*(s.re+1/2) := by simp [Complex.mul_re,hzr]
  have him : (1+(ρ:ℂ)*z).im=ρ*s.im := by simp [Complex.mul_im,hzi]
  have hI : (1+(ρ:ℂ)*z).re ∈ Icc 1 4 := by
    rw [hre]
    constructor
    · nlinarith [mul_nonneg hr (show (0:ℝ)≤ s.re+1/2 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show (0:ℝ)≤ s.re+1/2 by linarith)]
  have hMd := hd (1+(ρ:ℂ)*z) hI
  rw [him,abs_mul,abs_of_nonneg hr] at hMd
  have hκ : ‖(κ:ℂ)^z‖ ≤ 8 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hk),hzr]
    calc _ ≤ κ^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
         _ ≤ (2:ℝ)^(3:ℝ) := Real.rpow_le_rpow (zero_le_one.trans hk) hk2 (by norm_num)
         _ = _ := by norm_num
  have hZ1 := (norm_sub_le ((κ:ℂ)^z) 1).trans (add_le_add hκ (norm_one (α:=ℂ)).le)
  have hnorm : 1+|s.im| ≤ 3*‖z‖ := by
    have h := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have hi := Complex.abs_im_le_norm z
    rw [hzr] at h
    rw [hzi] at hi
    linarith
  have hn : 0<‖z‖ := by linarith [abs_nonneg s.im]
  have hfrac : ‖((κ:ℂ)^z-1)/z‖ ≤ 27/(1+|s.im|) := by
    rw [norm_div,div_le_div_iff₀ hn (by positivity)]
    nlinarith only [mul_le_mul hZ1 hnorm (by positivity) (by norm_num)]
  rw [radial_mellin hs hk hr,norm_mul]
  refine (mul_le_mul hfrac hMd (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem damped_bound {p δ ρ y : ℝ} (hp : 0≤p) (hr : 0<ρ) (hr1 : ρ≤1) (hδ : 0<δ) {k : ℕ} (hk : p+δ≤k) :
    (1+|y|)⁻¹*(1+ρ*|y|)⁻¹^k * (1+|y|)^p ≤ ρ^(-(p+δ))*(1+|y|)^(-1-δ) := by
  let a := 1+|y|
  let b := 1+ρ*|y|
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 1≤b := by dsimp [b]; linarith [mul_nonneg hr.le (abs_nonneg y)]
  have hb0 := zero_lt_one.trans_le hb
  have hle : ρ*a ≤ b := by dsimp [a,b]; nlinarith
  have hbnd : b⁻¹^k ≤ ρ^(-(p+δ))*a^(-(p+δ)) := by
    rw [inv_pow, ← Real.rpow_natCast,← Real.rpow_neg hb0.le]
    calc _ ≤ b^(-(p+δ)) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
         _ ≤ (ρ*a)^(-(p+δ)) := Real.rpow_le_rpow_of_nonpos (mul_pos hr ha) hle (by linarith)
         _ = _ := Real.mul_rpow hr.le ha.le
  change a⁻¹*b⁻¹^k*a^p ≤ _
  calc _ ≤ a⁻¹*(ρ^(-(p+δ))*a^(-(p+δ)))*a^p := by gcongr
       _ = ρ^(-(p+δ))*a^(-1-δ) := by
         rw [show -1-δ = (-1:ℝ)+(-(p+δ))+p by ring,
           Real.rpow_add ha, Real.rpow_add ha, Real.rpow_neg_one]
         ring

theorem moving_moment {p δ : ℝ} (hp : 0≤p) (hδ : 0<δ) :
    ∃ C:ℝ, 0<C ∧ ∀ {κ ρ:ℝ}, 1≤κ → κ≤2 → 0<ρ → ρ≤1 → ∀ {σ : ℝ},
      0<σ → σ≤2 →
      let T (t:ℝ) := ‖mellin (fun u => (radial κ ρ u:ℂ)) ((σ:ℂ)+(t:ℂ)*I)‖*(1+|t|)^p
      Integrable T ∧ (∫ t, T t) ≤ C*ρ^(-(p+δ)) := by
  let k := ⌈p+δ⌉₊
  obtain ⟨K,hK,hdec⟩ := moving_decay k
  let B (t:ℝ) := (1+|t|)^(-1-δ)
  have hi : Integrable B := by
    have h := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=1+δ) (by simp; linarith)
    convert h using 1
    ext t
    dsimp [B]
    rw [show -1-δ= -(1+δ) by ring]
  let C := K*(∫ t, B t)+1
  have hc : 0<C := by dsimp [C]; have hnn : 0≤ ∫ t, B t := integral_nonneg (fun t=>Real.rpow_nonneg (by positivity) _); positivity
  refine ⟨C,hc,?_⟩
  intro κ ρ hk hk2 hr hr1 σ hs hs2 T
  have ht (t:ℝ) : T t ≤ (K*ρ^(-(p+δ)))*B t := by
    have h := hdec hk hk2 hr.le hr1 (s:= (σ:ℂ)+(t:ℂ)*I) (by simpa using hs) (by simpa using hs2)
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add] at h
    have h' := damped_bound (y:=t) hp hr hr1 hδ (Nat.le_ceil (p+δ))
    dsimp [T,B]
    calc _ ≤ (K/(1+|t|)*(1+ρ*|t|)⁻¹^k)*(1+|t|)^p :=
              mul_le_mul_of_nonneg_right h (by positivity)
         _ = K*((1+|t|)⁻¹*(1+ρ*|t|)⁻¹^k*(1+|t|)^p) := by ring
         _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h' hK.le
  have hrad := radial_smooth hk hr
  have hsupp := radial_support hk hr.le
  have hcm : Continuous (fun t:ℝ => mellin (fun u => (radial κ ρ u:ℂ)) ((σ:ℂ)+(t:ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (CompactMellin.compact_mellin_regular _ hrad.continuous _ _ hsupp
      ((σ:ℂ)+(t:ℂ)*I) (by simpa using hs)).2.continuousAt.comp (f:=fun y:ℝ => (σ:ℂ)+(y:ℂ)*I) (by fun_prop)
  have hcont : Continuous T := hcm.norm.mul (show Continuous (fun t:ℝ => (1+|t|)^p) by fun_prop (disch:=positivity))
  have ht0 (t:ℝ) : 0≤T t := by dsimp [T]; positivity
  have hbig := hi.const_mul (K*ρ^(-(p+δ)))
  have hint : Integrable T := hbig.mono' hcont.aestronglyMeasurable (.of_forall fun t => by simpa [Real.norm_of_nonneg (ht0 t)] using ht t)
  refine ⟨hint,(integral_mono hint hbig ht).trans ?_⟩
  rw [integral_const_mul]
  dsimp [C]
  nlinarith [Real.rpow_pos_of_pos hr (-(p+δ))]

end
end GouFixed.Window
