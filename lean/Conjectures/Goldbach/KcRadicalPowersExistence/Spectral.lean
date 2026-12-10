import Conjectures.Goldbach.KcTargetThm113Powers.TypeIISpectralSum
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

import Conjectures.Goldbach.KcRadicalPowersExistence.DilatedWeight
/- Adapted from KcTargetThm113Powers, Apache-2.0, commit 9d7c8165. -/
noncomputable section
open Finset ArithmeticFunction
namespace KcThm26

/-- Weighted form of (3.2). Adapted from cauchy_scale in the upstream assembly,
using the genuine second moment of the von Mangoldt weight on q ≤ N/Y. -/
theorem cauchy_scale_dilated (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ GoldbachEight.dilatedWeight q) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Icc 1 N, c q * SY N k lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      ((Real.log 4+4)*Real.log (N:ℝ)*((N:ℝ)/Y))*QY N k lam η I₁ I₂ α β Y := by
  classical
  set S := fun q => SY N k lam η I₁ I₂ α β Y q with hSdef
  set T := (Finset.Icc 1 N).filter (fun q => q * Y ≤ N) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ N) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1.1
    have h1 : a * q ≤ N := by rw [← hn.2]; exact Nat.sub_le _ _
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 h1)
  have hsplit : ∑ q ∈ Finset.Icc 1 N, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY N k lam η I₁ I₂ α β Y = ∑ q ∈ Finset.Icc 1 N, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcut : T ⊆ Icc 1 (N/Y) := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(Nat.le_div_iff_mul_le hY).mpr h'⟩
  have hLM : ∑ q ∈ T, GoldbachEight.dilatedWeight q ≤ (Real.log 4+4)*(N/Y:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hcut (fun q _ _ => GoldbachEight.dilated_nonneg q)).trans
      (GoldbachEight.dilated_sum (N/Y))
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg _
  have hcm : ∑ q ∈ T, ‖c q‖^2 ≤ (Real.log 4+4)*Real.log (N:ℝ)*((N:ℝ)/Y) := by
    calc _ ≤ ∑ q ∈ T, Real.log (N:ℝ)*GoldbachEight.dilatedWeight q := by
           apply sum_le_sum
           intro q hq
           obtain ⟨hq1,hqN⟩ := mem_Icc.mp (hTsub hq)
           have hMang := GoldbachEight.dilated_le_log hqN
           rw [sq]; exact mul_le_mul ((hc q).trans hMang) (hc q) (norm_nonneg _) hlog
         _ = Real.log (N:ℝ) * ∑ q ∈ T, GoldbachEight.dilatedWeight q := (mul_sum ..).symm
         _ ≤ Real.log (N:ℝ)*((Real.log 4+4)*((N:ℝ)/Y)) :=
           mul_le_mul_of_nonneg_left (hLM.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity))) hlog
         _ = _ := by ring
  have hn : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖*‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => c q*S q)
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun q => ‖S q‖^2) hTsub (fun _ _ _ => sq_nonneg _)
  rw [hsplit,hQ]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)).trans
  exact mul_le_mul hcm hsub (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hcm)

end KcThm26

open Finset Filter KcThm26
namespace GoldbachPowers113
def primeLog3 (q : ℕ) : ℂ := if 3 ∣ q then primeLog (q/3) else 0

theorem primeLog3_bound (q : ℕ) : ‖primeLog3 q‖ ≤ GoldbachEight.dilatedWeight q := by
  by_cases h : 3 ∣ q
  · simpa [primeLog3,GoldbachEight.dilatedWeight,h] using primeLog_bound (q/3)
  · simp [primeLog3,GoldbachEight.dilatedWeight,h]

theorem scale_sum_dilated {N k J : ℕ} {lam : ℕ → ℝ} {I₁ I₂ : Finset ℕ} {α β c : ℕ → ℂ} {K E : ℝ}
    (hN : 2 ≤ N) (hK : 0 ≤ K) (hc : ∀ q, ‖c q‖ ≤ GoldbachEight.dilatedWeight q)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, m*n < N)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2^J)
    (hQ : ∀ j ∈ range J, (AY N k lam (2^j)).Nonempty →
      QY N k lam bump0 I₁ I₂ α β (2^j) ≤ K*N*(2^j:ℕ)*(Real.log (N:ℝ))^(-E)) :
    ‖bilinearSum N k lam I₁ I₂ α β c‖ ≤
      (J:ℝ)*(Real.sqrt ((Real.log 4+4)*K)*N*(Real.log (N:ℝ))^((1-E)/2)) := by
  classical
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  let K' := (Real.log 4+4)*K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hde := decomp N k lam J I₁ I₂ α β c (divisorMarks N k lam) (by
    intro u a; simp only [divisorMarks,mem_filter]) hmn hA
  change ‖∑ m ∈ I₁, ∑ n ∈ I₂, _‖ ≤ _
  rw [hde]
  apply (norm_sum_le ..).trans
  have hs : ∀ j ∈ range J, ‖∑ q ∈ Icc 1 N, c q * SY N k lam bump0 I₁ I₂ α β (2^j) q‖ ≤
      Real.sqrt K'*N*L^((1-E)/2) := by
    intro j hj
    have hr : 0 ≤ Real.sqrt K'*N*L^((1-E)/2) := by positivity
    by_cases hne : (AY N k lam (2^j)).Nonempty
    swap
    · simpa only [fun q => SY_empty N k lam bump0 I₁ I₂ α β _ q hne,mul_zero,sum_const_zero,norm_zero] using hr
    have hy : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
    have hy' : 0 < ((2^j:ℕ):ℝ) := by positivity
    have hcs := cauchy_scale_dilated N k lam bump0 I₁ I₂ α β c hc (2^j) hy
    have hform := hQ j hj hne
    have hp : (L^((1-E)/2))^2 = L*L^(-E) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL.le,show ((1-E)/2)*(2:ℕ) = 1 + (-E) by push_cast; ring,
        Real.rpow_add hL,Real.rpow_one]
    have hbd : _ ≤ (Real.sqrt K'*N*L^((1-E)/2))^2 := calc
      _ ≤ ((Real.log 4+4)*L*((N:ℝ)/(2^j:ℕ)))*(K*N*(2^j:ℕ)*L^(-E)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hform (by positivity))
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hK',hp]; dsimp [K']; field_simp
    exact le_of_sq_le_sq hbd hr
  calc _ ≤ ∑ _j ∈ range J, Real.sqrt K'*N*L^((1-E)/2) := sum_le_sum hs
       _ = _ := by simp [K',L]

theorem uniform_modes_dilated (hmo : sevenMoment) {G : ℝ} (hG : 0<G) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam N) A → 2≤A ∧ A≤2^markScales N) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g c : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) →
    (∀ q, ‖c q‖ ≤ GoldbachEight.dilatedWeight q) →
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
  have hh := scale_sum_dilated (N:=N) (k:=7) (J:=markScales N) (lam:=markLam N)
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

theorem term_sup_dilated {N a b u v : ℕ} (hL : 0<Real.log (N:ℝ))
    (hA : ∀ A, 1≤A → A≤N → InA N 7 (markLam N) A → (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) {m n : ℕ} (hn : n∈Ioc u v) :
    ‖boxTerm N a b u v g primeLog3 m n‖ ≤ (Real.log (N:ℝ))^(6300000002:ℝ) := by
  classical
  let L := Real.log (N:ℝ)
  have hm' : ‖clipped N a b muC m‖ ≤ 1 := by
    by_cases hh : supported N a b m
    · simpa only [clipped,if_pos hh] using muC_norm m
    · simp [clipped,hh]
  have hn' : ‖clipped N u v g n‖ ≤ L := by
    by_cases hh : supported N u v n
    · simpa only [clipped,if_pos hh] using hg n hn
    · simp [clipped,hh,L,Real.log_natCast_nonneg]
  let S := divisorMarks N 7 (markLam N) (N-m*n)
  have hq (A : ℕ) : ‖primeLog3 ((N-m*n)/A)‖ ≤ L := by
    let q := (N-m*n)/A
    have hqN : q ≤ N := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    exact (primeLog3_bound q).trans (GoldbachEight.dilated_le_log hqN)
  have hs := (norm_sum_le S (fun A => primeLog3 ((N-m*n)/A))).trans (sum_le_sum (fun A (_ : A∈S) => hq A))
  simp only [sum_const,nsmul_eq_mul] at hs
  have hcount := divisor_count_bound (j:=N-m*n) hL hA
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hcount hL.le)
  rw [boxTerm,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul hm' hn' (norm_nonneg _) zero_le_one) hs' (norm_nonneg _) (by dsimp [L]; positivity)).trans
  change 1*L*(L^(6300000000:ℝ)*L) ≤ L^(6300000002:ℝ)
  have he : L^(1:ℝ)*(L^(6300000000:ℝ)*L^(1:ℝ))=L^(6300000002:ℝ) := by
    have hp : 0 < L := hL
    rw [←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  simpa using he.le

theorem central_boxes_dilated (hmo : sevenMoment) : ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ A, 1≤A → A≤N → InA N 7 (markLam N) A →
      2≤A ∧ (A:ℝ) ≤ (Real.log N)^(6300000000:ℝ)) →
    ∀ a b u v : ℕ, Ranges N (3/100) (1/32) a u a b u v →
    ∀ g : ℕ → ℂ, (∀ n ∈ Ioc u v, ‖g n‖≤Real.log N) →
    ‖∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, (if N≤4*(m*n) ∧ 4*(m*n)≤3*N then
      boxTerm N a b u v g primeLog3 m n else 0)‖ ≤ K*N*(Real.log (N:ℝ))^(-(109/100):ℝ) := by
  let d : ℝ := 6300000002
  obtain ⟨K,hK,hm⟩ := uniform_modes_dilated hmo (G:=3*d+28) (by norm_num [d])
  refine ⟨K+32,by linarith,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hm,PerronBoundary.box_with_height (d:=d) (by norm_num [d]),hl.eventually_ge_atTop 1] with N hmode hbox hL
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL
  have hp : 0 < L := by linarith
  intro hA a b u v hr g hg
  have hms := hmode (fun A h1 h2 hh => ⟨(hA A h1 h2 hh).1,mark_scales_cover N hp (hA A h1 h2 hh).2⟩)
    a b u v hr g primeLog3 hg primeLog3_bound
  obtain ⟨_,_,_,hmax,_,hb,_,hv,hprod⟩ := hr
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc u v, m*n≤N := by
    intro m hm n hn
    exact_mod_cast ((hprod m hm n hn).trans (by nlinarith only [Nat.cast_nonneg N (α:=ℝ)] : (1-(1/32:ℝ))*N ≤ N))
  have hc : (((Ioc a b).card:ℕ):ℝ)*((Ioc u v).card:ℕ) ≤ 4*N := by
    simp only [Nat.card_Ioc]
    have h₁ : ((b-a:ℕ):ℝ) ≤ 2*a := by exact_mod_cast (Nat.sub_le b a).trans hb
    have h₂ : ((v-u:ℕ):ℝ) ≤ 2*u := by exact_mod_cast (Nat.sub_le v u).trans hv
    exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (by nlinarith only [hmax])
  have h := hbox (Ioc a b) (Ioc u v) _ (K*N*L^(-(11/10):ℝ)) (by positivity)
    (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1) (fun _ x => Nat.zero_lt_of_lt (mem_Ioc.mp x).1)
    hmn hc (fun m _ n hn => term_sup_dilated hp (fun A h1 h2 h3 => (hA A h1 h2 h3).2) g hg hn) hms
  apply h.trans
  have he : L^(1/100:ℝ)*L^(-(11/10):ℝ)=L^(-(109/100):ℝ) := by rw [←Real.rpow_add hp]; norm_num
  have he' := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-7:ℝ)≤ -(109/100))
  change L^(1/100:ℝ)*(K*N*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) ≤ (K+32)*N*L^(-(109/100):ℝ)
  calc _ = K*N*(L^(1/100:ℝ)*L^(-(11/10):ℝ))+32*N*L^(-7:ℝ) := by ring
       _ ≤ _ := by rw [he]; nlinarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ 32*(N:ℝ) by positivity)]

end GoldbachPowers113
namespace GoldbachPreparation.TypeIIBoxes
open Classical Finset Filter TypeICombined GoldbachPowers113
theorem center_sum_dilated (hmo : GoldbachPowers113.sevenMoment) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ g : ℕ → ℂ, (∀ n≤N, ‖g n‖ ≤ Real.log N) →
      ‖∑ d∈Ioc (Ucut N) N,∑ r∈Ioc (Vcut N) N,centerBoxTerm N (Ucut N) N (Vcut N) N g primeLog3 d r‖ ≤
        C*N*(Real.log (N:ℝ))^(-(9/100):ℝ) := by
  obtain ⟨K,hK,hboxes⟩ := central_boxes_dilated hmo
  refine ⟨256*(1/Real.log 2+1)*K,by positivity,?_⟩
  filter_upwards [hboxes,seven_mark_cap,center_spectral_sum] with N hb hc hs
  intro g hg
  exact hs K hK.le g primeLog3 (fun a b u v _ hv hr => hb hc a b u v hr g (fun n hn => hg n ((mem_Ioc.mp hn).2.trans hv)))

end GoldbachPreparation.TypeIIBoxes
