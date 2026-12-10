import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationWindowPowerManyPairs
import Conjectures.Goldbach.BakerHarmanPintz2001ShortIntervalPrimes21over40

open Filter Finset MeasureTheory
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open scoped BigOperators Topology

namespace AlmostEqualThree
noncomputable section

private def coeff (f : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, f t * phase (-((m:ℝ)*t))

-- 按题库 ThreeQuartersModelSqrtExceptions 中的有限 Bessel 不等式取自然数频率。
private theorem bessel (s : Finset ℕ) (f : ℝ → ℂ) (hf : Measurable f)
    (U : ℝ) (hu : ∀ t, ‖f t‖ ≤ U) :
    ∑ m ∈ s, ‖coeff f m‖^2 ≤ U * (∫ t in (0:ℝ)..1, ‖f t‖) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hLp : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable U (.of_forall hu)
  have heq (m : ℕ) : fourierCoeffOn (zero_lt_one : (0:ℝ)<1) f (m:ℤ) = coeff f m := by
    rw [fourierCoeffOn_eq_integral,sub_zero,one_div_one,one_smul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [smul_eq_mul,fourier_coe_apply,phase]
    rw [mul_comm]
    congr 1
    push_cast
    congr 1
    ring
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hh := sum_le_hasSum (s.map e) (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖)
    (hasSum_sq_fourierCoeffOn (zero_lt_one : (0:ℝ)<1) hLp)
  rw [Finset.sum_map] at hh
  change (∑ m ∈ s, ‖fourierCoeffOn zero_lt_one f (m:ℤ)‖^2) ≤ _ at hh
  have hs : (∑ m ∈ s, ‖coeff f m‖^2) ≤ ∫ t in (0:ℝ)..1, ‖f t‖^2 := by
    simpa only [heq,sub_zero,inv_one,one_smul] using hh
  have hi : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  have hi' : IntervalIntegrable f volume (0:ℝ) 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    exact hLp.integrable (by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  exact hs.trans (intervalIntegral.integral_mono_on zero_le_one hi (hi'.norm.const_mul U)
    (fun t _ => by simpa [sq] using mul_le_mul_of_nonneg_right (hu t) (norm_nonneg _)))

private theorem no_pair_coeff {M n : ℕ} {β : ℝ} (he : Even M) (hn : Even n)
    (hW : 100 ≤ (M:ℝ)^β) (hWM : (M:ℝ)^β+2 ≤ (M:ℝ)/2) (hM : 2 ≤ M)
    (hnM : n ≤ 2*M) (hclose : |(n:ℝ)-M| ≤ (M:ℝ)^β/16)
    (hsmall : (M:ℝ)^(-(1/1000:ℝ)) ≤ 1/8)
    (hsup : ∀ t, ‖KcWPM.DΦ M ((M:ℝ)^β) t‖ ≤ ((M:ℝ)^β)^2 * (M:ℝ)^(-(1/600:ℝ)))
    (hmain : ‖coeff (fun t => KcWPM.QmodΦ M ((M:ℝ)^β) (KcNPS.Q0 M)
        (KcNPS.τ0 M ((M:ℝ)^β)) t ^ 2) n -
        ((KcNPS.S n * KcWPM.convΦ M ((M:ℝ)^β) n : ℝ):ℂ)‖ ≤
        (M:ℝ)^β * (M:ℝ)^(-(1/1000:ℝ)))
    (hempty : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧
      |(p:ℝ)-(M:ℝ)/2| ≤ (M:ℝ)^β ∧ |(q:ℝ)-(M:ℝ)/2| ≤ (M:ℝ)^β) :
    (M:ℝ)^β ≤ ‖coeff (KcWPM.DΦ M ((M:ℝ)^β)) n‖ := by
  classical
  let W := (M:ℝ)^β
  let D := KcWPM.DΦ M W
  let Q := fun t => KcWPM.QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) t ^ 2
  have hw : 100 ≤ W := hW
  have hc := KcWPM.RΦ_le_pair_card he (by linarith) hWM hnM hM
  have hz : ((range (n+1)).filter (fun p : ℕ => p.Prime ∧ |(p:ℝ)-(M:ℝ)/2| ≤ W ∧
      (n-p).Prime ∧ |((n-p:ℕ):ℝ)-(M:ℝ)/2| ≤ W)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpn,hp,hpnear,hq,hqnear⟩ := mem_filter.mp hp
    have := mem_range.mp hpn
    exact hempty ⟨p,n-p,hp,hq,by omega,hpnear,hqnear⟩
  change KcWPM.RΦ M W n ≤ _ at hc
  rw [hz] at hc
  simp only [card_empty,Nat.cast_zero,mul_zero] at hc
  have hconv := KcWPM.convΦ_ge he (by linarith : 16 ≤ W) hWM hclose
  have hsg := KcWPM.two_mul_C2_ge.trans (KcNPS.S_ge n)
  have hprod := mul_le_mul hsg hconv (by linarith) (by positivity)
  have hmain' := (Complex.abs_re_le_norm _).trans hmain
  change |(coeff Q n - ((KcNPS.S n * KcWPM.convΦ M W n : ℝ):ℂ)).re| ≤ _ at hmain'
  rw [Complex.sub_re,Complex.ofReal_re] at hmain'
  have hmainlo := (abs_le.mp hmain').1
  have herr : W * (M:ℝ)^(-(1/1000:ℝ)) ≤ W/8 := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ W)
  have hphase := KcNPS.assembly_phi_cont n
  have hWi : IntervalIntegrable (fun t => KcWPM.WΦ M W t ^ 2 * phase (-((n:ℝ)*t))) volume 0 1 :=
    (((KcWPM.WΦ_continuous M W).pow 2).mul hphase).intervalIntegrable 0 1
  have hDi : IntervalIntegrable (fun t => D t * phase (-((n:ℝ)*t))) volume 0 1 :=
    (KcNPS.assembly_ii_bdd _ (KcWPM.DΦ_measurable M W) _ hsup 0 1).mul_continuousOn hphase.continuousOn
  have hidentity : coeff Q n = (KcWPM.RΦ M W n : ℂ) - coeff D n := by
    unfold coeff
    rw [← KcWPM.coef_WΦ_sq, ← intervalIntegral.integral_sub hWi hDi]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [Q,D,KcWPM.DΦ]
    ring
  have hre := congrArg Complex.re hidentity
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hnorm := (neg_le_abs (coeff D n).re).trans (Complex.abs_re_le_norm _)
  change W ≤ _
  change -(W * _) ≤ _ at hmainlo
  linarith

-- 第三个素数的窗口取在 x 的左侧，从而各个频率 N-p 两两不同。
private def candidates (x : ℕ) (W : ℝ) : Finset ℕ :=
  (Icc 1 x).filter (fun p => p.Prime ∧ (x:ℝ)-W/16 ≤ p)

private theorem candidate_count {M x : ℕ} {W : ℝ}
    (hlo : (M:ℝ)/2 ≤ x) (hhi : x ≤ M)
    (hM : (2:ℝ)^28 ≤ M) (hW : 0 < W) (hWm : W ≤ M)
    (herror : 64 * (Real.sqrt M * (Real.log M)^2) ≤ W) :
    W ≤ 32 * Real.log M * ((candidates x W).card : ℝ) := by
  let y : ℝ := x-W/16
  have hM0 : 0 < (M:ℝ) := by linarith
  have hxM : (x:ℝ) ≤ M := by exact_mod_cast hhi
  have hy : (2:ℝ)^24 ≤ y := by dsimp [y]; linarith
  have hyx : y ≤ x := by dsimp [y]; linarith
  have hlarge (z : ℝ) (hz : (2:ℝ)^24 ≤ z) (hzM : z ≤ M) :
      |Chebyshev.theta z-z| ≤ Real.sqrt M * (Real.log M)^2 := by
    have he := Conjectures.Goldbach.FourFifths.shortWindowThetaTail riemannHypothesis hz
    have hz1 : 1 ≤ z := by linarith
    have hmono : Real.sqrt z * Real.log z ^ 2 ≤ Real.sqrt M * Real.log M ^ 2 := by
      gcongr
      exact Real.log_nonneg hz1
    exact he.trans ((div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans hmono)
  let E := Real.sqrt M * (Real.log M)^2
  have hx := BakerHarmanPintzShortWindow.ShortPrimeInterval.interval_count_of_theta_errors
    x y E E (by linarith) (by linarith) hyx (hlarge x (hy.trans hyx) hxM)
    (hlarge y hy (hyx.trans hxM)) (by dsimp [E,y]; linarith)
  rw [Nat.floor_natCast] at hx
  change ((x:ℝ)-y)/(2*Real.log x) ≤ ((candidates x W).card:ℝ) at hx
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod := (div_le_iff₀ (by positivity : 0 < 2*Real.log x)).mp hx
  have hlog := Real.log_le_log (by linarith : 0 < (x:ℝ)) hxM
  have hmul := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (candidates x W).card)
  dsimp [y] at hprod
  linarith

private theorem exists_good {M N x : ℕ} {β : ℝ} (hM : 2 ≤ M) (he : Even M)
    (hN : N % 2 = 1) (hx : x + M = N) (hxM : x ≤ M)
    (hw : 100 ≤ (M:ℝ)^β) (hWM : (M:ℝ)^β+2 ≤ (M:ℝ)/2)
    (hxlo : (M:ℝ)/2 ≤ x)
    (hlog : 0 < Real.log M)
    (hcount : (M:ℝ)^β ≤ 32 * Real.log M * ((candidates x ((M:ℝ)^β)).card:ℝ))
    (hsmall : (M:ℝ)^(-(1/1000:ℝ)) ≤ 1/8)
    (habsorb : 2000*(Real.log M)^3 < (M:ℝ)^(1/600:ℝ))
    (hsup : ∀ t, ‖KcWPM.DΦ M ((M:ℝ)^β) t‖ ≤ ((M:ℝ)^β)^2 * (M:ℝ)^(-(1/600:ℝ)))
    (hL1 : (∫ t in (0:ℝ)..1, ‖KcWPM.DΦ M ((M:ℝ)^β) t‖) ≤ 60*(M:ℝ)^β*(Real.log M)^2)
    (hm : ∀ n : ℕ, Even n → |(n:ℝ)-M| ≤ (M:ℝ)^β/16 →
      ‖coeff (fun t => KcWPM.QmodΦ M ((M:ℝ)^β) (KcNPS.Q0 M)
        (KcNPS.τ0 M ((M:ℝ)^β)) t ^ 2) n -
        ((KcNPS.S n * KcWPM.convΦ M ((M:ℝ)^β) n : ℝ):ℂ)‖ ≤
        (M:ℝ)^β * (M:ℝ)^(-(1/1000:ℝ))) :
    ∃ r ∈ candidates x ((M:ℝ)^β), ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N-r ∧
      |(p:ℝ)-(M:ℝ)/2| ≤ (M:ℝ)^β ∧ |(q:ℝ)-(M:ℝ)/2| ≤ (M:ℝ)^β := by
  classical
  let W := (M:ℝ)^β
  let P := candidates x W
  let T := P.image (fun r => N-r)
  have hrx (r) (hr : r ∈ P) : r ≤ x := (mem_Icc.mp (mem_filter.mp hr).1).2
  have hT : T.card = P.card := by
    apply card_image_iff.mpr
    intro a ha b hb hab
    have := hrx a ha
    have := hrx b hb
    change N-a = N-b at hab
    omega
  by_contra h
  have bound (n) (hn : n ∈ T) : W ≤ ‖coeff (KcWPM.DΦ M W) n‖ := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
    obtain ⟨_,hpr,hrlo⟩ := mem_filter.mp hr
    have hrhi := hrx r hr
    have hrN : r ≤ N := by omega
    have hxr : (r:ℝ) ≤ x := by exact_mod_cast hrhi
    have hx' : (x:ℝ) + M = N := by exact_mod_cast hx
    have hfar : 2 < (r:ℝ) := by change (x:ℝ)-W/16 ≤ r at hrlo; change 100 ≤ W at hw; change W+2 ≤ _ at hWM; linarith
    have hro := hpr.odd_of_ne_two (by exact_mod_cast (ne_of_gt hfar))
    have hne : Even (N-r) := by
      obtain ⟨k,hk⟩ := hro
      exact ⟨(N-r)/2,by omega⟩
    have hnear : |((N-r:ℕ):ℝ)-M| ≤ W/16 := by
      rw [Nat.cast_sub hrN,abs_le]
      change (x:ℝ)-W/16 ≤ r at hrlo
      constructor <;> linarith
    exact no_pair_coeff he hne hw hWM hM (by omega) hnear hsmall hsup (hm _ hne hnear)
      (fun hpq => h ⟨r,hr,hpq⟩)
  have hsum := Finset.sum_le_sum (fun n hn => pow_le_pow_left₀ (by positivity : 0 ≤ W) (bound n hn) 2)
  have hbes := bessel T (KcWPM.DΦ M W) (KcWPM.DΦ_measurable M W) _ hsup
  have hcap := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ W^2*(M:ℝ)^(-(1/600:ℝ)))
  have hsum' : (P.card:ℝ)*W^2 ≤ W^2 * (M:ℝ)^(-(1/600:ℝ)) * (60*W*(Real.log M)^2) := by
    simpa only [sum_const,nsmul_eq_mul,hT] using hsum.trans (hbes.trans hcap)
  have hpos : 0 < W := by dsimp [W]; positivity
  have hp := (le_of_mul_le_mul_right (a := W^2) (by
    calc (P.card:ℝ)*W^2 ≤ _ := hsum'
         _ = ((M:ℝ)^(-(1/600:ℝ))*(60*W*(Real.log M)^2))*W^2 := by ring)
    (sq_pos_of_pos hpos))
  have hc := hcount.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 32*Real.log M))
  change W ≤ _ at hc
  rw [Real.rpow_neg (by positivity : 0 ≤ (M:ℝ))] at hc
  have hmp : 0 < (M:ℝ)^(1/600:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) _
  field_simp [hmp.ne'] at hc
  nlinarith [mul_lt_mul_of_pos_right habsorb hpos, mul_pos hpos (pow_pos hlog 3)]

private theorem scales {θ β : ℝ} (hb : 11/20 < β) (hb1 : β < 1) (hθ : β < θ) :
    ∀ᶠ m : ℝ in atTop, (2:ℝ)^28 ≤ m ∧ 100 ≤ m^β ∧ m^β+2 ≤ m/2 ∧
      64*(Real.sqrt m*(Real.log m)^2) ≤ m^β ∧
      m^(-(1/1000:ℝ)) ≤ 1/8 ∧ 2000*(Real.log m)^3 < m^(1/600:ℝ) ∧ m^β+2 ≤ m^θ := by
  filter_upwards [eventually_ge_atTop ((2:ℝ)^28),
    KcWPM.eventually_const_le_rpow 100 (by linarith : 0 < β),
    KcWPM.eventually_const_le_rpow 4 (sub_pos.mpr hb1),
    KcWPM.eventually_log_pow_le_rpow 64 2 (by linarith : 0 < β-1/2),
    KcWPM.eventually_const_le_rpow 8 (by norm_num : (0:ℝ)<1/1000),
    KcWPM.eventually_log_pow_le_rpow 2001 3 (by norm_num : (0:ℝ)<1/600),
    KcWPM.eventually_const_le_rpow 2 (sub_pos.mpr hθ)] with m hm hW h4 h64 h8 h2k h2
  have hm0 : 0 < m := by linarith
  have hl : 0 < Real.log m := Real.log_pos (by linarith)
  have hW0 := Real.rpow_pos_of_pos hm0 β
  have hid : m^β * m^(1-β) = m := by rw [← Real.rpow_add hm0]; simp
  have hθid : m^β*m^(θ-β)=m^θ := by rw [← Real.rpow_add hm0]; ring_nf
  have heid : Real.sqrt m * m^(β-1/2) = m^β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm0]; ring_nf
  have hWle := mul_le_mul_of_nonneg_left h4 hW0.le
  have hbig := mul_le_mul_of_nonneg_left h2 hW0.le
  rw [hid] at hWle
  rw [hθid] at hbig
  refine ⟨hm,hW,by linarith,?_,?_,?_,by linarith⟩
  · rw [← heid]
    have hlog2 : (Real.log m)^2 ≤ (Real.log m+1)^2 := by gcongr <;> linarith
    calc
      64*(Real.sqrt m*(Real.log m)^2) = Real.sqrt m*(64*(Real.log m)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by linarith [hlog2]) h64) (Real.sqrt_nonneg _)
  · rw [Real.rpow_neg hm0.le]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 8) h8
  · have h3 : (Real.log m)^3 ≤ (Real.log m+1)^3 := by gcongr <;> linarith
    nlinarith [pow_pos hl 3]

theorem result (θ : ℝ) (hθ : (11:ℝ)/20 < θ) :
    ∃ N₀ : ℕ, 9 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
      ∃ p₁ ∈ Icc 2 N, ∃ p₂ ∈ Icc 2 N, ∃ p₃ ∈ Icc 2 N,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁+p₂+p₃=N ∧
        |(p₁:ℝ)-(N:ℝ)/3| ≤ (N:ℝ)^θ ∧ |(p₂:ℝ)-(N:ℝ)/3| ≤ (N:ℝ)^θ ∧
        |(p₃:ℝ)-(N:ℝ)/3| ≤ (N:ℝ)^θ := by
  let β := ((11:ℝ)/20 + min θ 1)/2
  have hm : (11:ℝ)/20 < min θ 1 := lt_min hθ (by norm_num)
  have hb : (11:ℝ)/20 < β := by dsimp [β]; linarith
  have hb1 : β < 1 := by dsimp [β]; linarith [min_le_right θ (1:ℝ)]
  have hbt : β < θ := by dsimp [β]; linarith [min_le_left θ (1:ℝ)]
  obtain ⟨D,_,hd⟩ := KcWPM.supDΦ β hb hb1
  obtain ⟨L,_,hl⟩ := KcWPM.L1DΦ β hb hb1
  obtain ⟨A,_,ha⟩ := KcWPM.maintermΦ_close β hb hb1
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((scales hb hb1 hbt).and
    ((eventually_ge_atTop D).and ((eventually_ge_atTop L).and (eventually_ge_atTop A))))
  obtain ⟨K,hK⟩ := exists_nat_ge T
  refine ⟨3*(K+10),by omega,?_⟩
  intro N hN hodd
  let M := 2*(N/3)
  let x := N-M
  have hMle : M ≤ N := by dsimp [M]; omega
  have hx : x+M=N := by dsimp [x]; omega
  have hK' : K ≤ M := by dsimp [M]; omega
  obtain ⟨⟨hlarge,hW,hWM,herror,hneg,habs,hmargin⟩,hD,hL,hA⟩ :=
    hT (M:ℝ) (hK.trans (by exact_mod_cast hK'))
  have hM : 2 ≤ M := by dsimp [M]; omega
  have he : Even M := even_two_mul _
  have hxM : x ≤ M := by dsimp [x,M]; omega
  have hlow : M ≤ 2*x := by dsimp [x,M]; omega
  have hhigh : 2*x ≤ M+4 := by dsimp [x,M]; omega
  have hxlo : (M:ℝ)/2 ≤ x := by
    have hz : (M:ℝ) ≤ 2*x := by exact_mod_cast hlow
    linarith
  have hxs : (x:ℝ) + M = N := by exact_mod_cast hx
  have hxh : 2*(x:ℝ) ≤ M+4 := by exact_mod_cast hhigh
  have hlog : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hcount := candidate_count hxlo hxM hlarge (by linarith : 0 < (M:ℝ)^β)
    (by linarith : (M:ℝ)^β ≤ M) herror
  obtain ⟨r,hr,p,q,hp,hq,hs,hpn,hqn⟩ :=
    exists_good hM he hodd hx hxM hW hWM hxlo hlog hcount hneg habs
      (fun t => hd M t he hD) (hl M he hL) (fun n hn hnc => ha M n he hn hA hnc)
  obtain ⟨hi,hrp,hrlo⟩ := mem_filter.mp hr
  have hrx := (mem_Icc.mp hi).2
  have hrx' : (r:ℝ) ≤ x := by exact_mod_cast hrx
  have hsum : p+q+r=N := by omega
  have hpow : (M:ℝ)^θ ≤ (N:ℝ)^θ :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMle) (by linarith)
  have hmargin' := hmargin.trans hpow
  refine ⟨p,mem_Icc.mpr ⟨hp.two_le,by omega⟩,q,mem_Icc.mpr ⟨hq.two_le,by omega⟩,
    r,mem_Icc.mpr ⟨hrp.two_le,by omega⟩,hp,hq,hrp,hsum,?_,?_,?_⟩
  · rw [abs_le] at hpn ⊢
    constructor <;> linarith [hpn.1,hpn.2]
  · rw [abs_le] at hqn ⊢
    constructor <;> linarith [hqn.1,hqn.2]
  · rw [abs_le]
    constructor <;> linarith

end
end AlmostEqualThree

theorem Conjectures.Goldbach.MatomakiMaynardShao2017AlmostEqualVinogradov11over20 : (letI := Classical.propDecidable;
∀ θ : ℝ, (11 : ℝ) / 20 < θ →
  ∃ N₀ : ℕ, 9 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
      ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ + p₂ + p₃ = N ∧
        |(p₁ : ℝ) - (N : ℝ) / 3| ≤ ((N : ℝ) ^ θ) ∧
        |(p₂ : ℝ) - (N : ℝ) / 3| ≤ ((N : ℝ) ^ θ) ∧
        |(p₃ : ℝ) - (N : ℝ) / 3| ≤ ((N : ℝ) ^ θ)) := by
  exact AlmostEqualThree.result
