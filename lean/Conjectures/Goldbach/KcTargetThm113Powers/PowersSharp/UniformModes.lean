import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BoxModes

open Finset Filter KcThm26
noncomputable section
namespace GoldbachPowers113

theorem uniform_modes (hmo : sevenMoment) {G : ℝ} (hG : 0<G) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam N) A → 2≤A ∧ A≤2^markScales N) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g c : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    (∀ q, ‖c q‖ ≤ ArithmeticFunction.vonMangoldt q) →
    ∀ t : ℝ, |t|≤(Real.log N)^G →
      ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTerm N a b u v g c m n*(phase t m*phase t n)‖ ≤
        K*N*(Real.log (N:ℝ))^(-(11/10):ℝ) := by
  obtain ⟨K,hK,he⟩ := seven_blocks hmo (δ:=3/100) (ηc:=1/32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let κ := Real.sqrt ((Real.log 4+4)*K)
  have hk : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ,hk,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hA1 : 0<sevenTwist := by norm_num [sevenTwist,majorTwist]
  have hs := small_twists (δ:=3/100) (A₀:=869/200) (A₁:=sevenTwist) (G₀:=G) (ζ:=99/100)
      (by norm_num) (by norm_num) (by norm_num) hA1 hG (by norm_num) (by norm_num)
  filter_upwards [he,hs,marked_prime_twists,family_seven,mark_scales_upper (by norm_num : (0:ℝ)<1/100),
      hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hb hS hP hFam hJ hL hN
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  intro hA a b u v hr g c hg hc t ht
  obtain ⟨had,hud,hmin,hmax,haa,hb',huu,hv',hprod⟩ := hr
  have hu1 : (1:ℝ) ≤ u := (Real.one_le_rpow (by exact_mod_cast (by omega : 1≤N)) (by norm_num : (0:ℝ) ≤ 3/100)).trans hud
  have haN : a≤N := by exact_mod_cast ((by nlinarith only [mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg a)] : (a:ℝ)≤a*u).trans hmax)
  let α := roughMobiusCoeff N a a b (sharpCut N) 0 t
  let β := normalizedBeta N u v t g
  have hco := mode_coeffs (M:=a) (a:=a) (b:=b) hL g hg t
  have hcm := hS a a b had haN haa hb' t 0 ht le_rfl zero_le_one
  have hP' : HypP N (869/200) sevenTwist (markLam N 1) := by simpa [markLam] using hP
  have hq := hb _ hFam a u a b u v ⟨had,hud,hmin,hmax,haa,hb',huu,hv',hprod⟩
      α β hco.1 hco.2 hcm hP'
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m*n<N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans_lt (by nlinarith only [hN'] : (1-(1/32:ℝ))*N<N))
  have hh := scale_sum (N:=N) (k:=7) (J:=markScales N) (lam:=markLam N)
      (α:=α) (β:=β) (E:=26/5) hN hK.le hc hmn hA (by
    intro j hj hAY
    have hh := hq (2^j) (Nat.one_le_pow _ _ (by decide)) hAY
    exact hh.trans (by gcongr))
  rw [mode_identity (M:=a) hp, norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hp.le _)).trans
  change L^(99/100:ℝ)*((markScales N:ℝ)*(κ*N*L^((1-26/5)/2:ℝ))) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (by positivity)) (Real.rpow_nonneg hp.le _)).trans
  change L^(99/100:ℝ)*(L^(1/100:ℝ)*(κ*N*L^((1-26/5)/2:ℝ))) ≤ κ*N*L^(-(11/10):ℝ)
  have he : L^(99/100:ℝ)*L^(1/100:ℝ)*L^((1-26/5)/2:ℝ)=L^(-(11/10):ℝ) := by
    rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  exact le_of_eq (by linear_combination κ*N*he)

end GoldbachPowers113
