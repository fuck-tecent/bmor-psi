import Main
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Base

open MeasureTheory Finset intervalIntegral
open scoped Interval

noncomputable section

namespace YuAlmostEqual

private theorem lin_partial_summation {L R : ℕ} (hLR : L ≤ R)
    (c : ℕ → ℂ) (g f f' : ℝ → ℂ) {B V : ℝ}
    (hg : ContinuousOn g (Set.Icc (L : ℝ) R))
    (hf : ∀ y ∈ Set.Icc (L : ℝ) R, HasDerivAt f (f' y) y)
    (hf' : ContinuousOn f' (Set.Icc (L : ℝ) R))
    (hfR : ‖f R‖ = 1) (hV : ∀ y ∈ Set.Icc (L : ℝ) R, ‖f' y‖ ≤ V)
    (hB : ∀ y ∈ Set.Icc (L : ℝ) R,
      ‖(∑ n ∈ Ioc L ⌊y⌋₊, c n) - ∫ t in (L : ℝ)..y, g t‖ ≤ B) :
    ‖(∑ n ∈ Ioc L R, f n * c n) - ∫ y in (L : ℝ)..R, f y * g y‖ ≤
      B * (1 + V * ((R : ℝ) - L)) := by
  have hLRr : (L : ℝ) ≤ R := by exact_mod_cast hLR
  have hfC : ContinuousOn f (Set.Icc (L : ℝ) R) :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hgI : IntervalIntegrable g volume (L : ℝ) R := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hLRr]
  have hf'I : IntervalIntegrable f' volume (L : ℝ) R := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hLRr]
  let G : ℝ → ℂ := fun y => ∫ t in (L : ℝ)..y, g t
  let F : ℝ → ℂ := fun y => ∑ n ∈ Ioc L ⌊y⌋₊, c n
  have hGC : ContinuousOn G (Set.uIcc (L : ℝ) R) :=
    continuousOn_primitive_interval' hgI Set.left_mem_uIcc
  have hGd (y : ℝ) (hy : y ∈ Set.Ioo (L : ℝ) R) : HasDerivAt G (g y) y := by
    have hyg : ContinuousAt g y :=
      (hg y ⟨hy.1.le,hy.2.le⟩).continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hgm : StronglyMeasurableAtFilter g (nhds y) volume :=
      ⟨Set.Icc (L:ℝ) R, Icc_mem_nhds hy.1 hy.2, hg.aestronglyMeasurable measurableSet_Icc⟩
    exact integral_hasDerivAt_right (hgI.mono_set (by
      rw [Set.uIcc_of_le hy.1.le, Set.uIcc_of_le hLRr]
      exact Set.Icc_subset_Icc_right hy.2.le)) hgm hyg
  have hcontParts : (∫ y in (L : ℝ)..R, f y * g y) =
      f R * G R - ∫ y in (L : ℝ)..R, f' y * G y := by
    have hinside (y : ℝ) (hy : y ∈ Set.Ioo (min (L:ℝ) R) (max (L:ℝ) R)) :
        y ∈ Set.Ioo (L:ℝ) R := by
      simpa only [min_eq_left hLRr,max_eq_right hLRr] using hy
    have H := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := f) (v := G) (u' := f') (v' := g)
      (by rwa [Set.uIcc_of_le hLRr]) hGC
      (fun y hy => hf y ⟨(hinside y hy).1.le,(hinside y hy).2.le⟩)
      (fun y hy => hGd y (hinside y hy))
      hf'I hgI
    simpa [G] using H
  let A : ℂ := ∑ n ∈ Icc 0 L, c n
  have hsplit (y : ℝ) (hy : (L : ℝ) ≤ y) :
      (∑ n ∈ Icc 0 ⌊y⌋₊, c n) = A + F y := by
    have hLy : L ≤ ⌊y⌋₊ := Nat.le_floor hy
    have hd : Disjoint (Icc 0 L) (Ioc L ⌊y⌋₊) := Finset.disjoint_left.mpr (by
      intro n h1 h2
      exact (not_lt_of_ge (Finset.mem_Icc.mp h1).2) (Finset.mem_Ioc.mp h2).1)
    have huni : Icc 0 L ∪ Ioc L ⌊y⌋₊ = Icc 0 ⌊y⌋₊ := by
      ext n
      simp only [mem_union,Finset.mem_Icc,Finset.mem_Ioc]
      omega
    rw [← huni, Finset.sum_union hd]
  have hderiv : Set.EqOn (deriv f) f' (Set.Icc (L : ℝ) R) :=
    fun y hy => (hf y hy).deriv
  have hderivI : IntegrableOn (deriv f) (Set.Icc (L : ℝ) R) :=
    (hf'.integrableOn_Icc.congr_fun (fun y hy => (hderiv hy).symm) measurableSet_Icc)
  have hstepI : IntervalIntegrable (fun y => f' y * ∑ n ∈ Icc 0 ⌊y⌋₊, c n)
      volume (L : ℝ) R := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hLRr]
    exact integrableOn_mul_sum_Icc c (Nat.cast_nonneg L) hf'.integrableOn_Icc
  have hconstI : IntervalIntegrable (fun y => f' y * A) volume (L : ℝ) R :=
    hf'I.mul_const A
  have hFI : IntervalIntegrable (fun y => f' y * F y) volume (L : ℝ) R := by
    apply (intervalIntegrable_congr (f := fun y => (f' y * ∑ n ∈ Icc 0 ⌊y⌋₊, c n) - f' y * A)
      (g := fun y => f' y * F y) ?_).mp (hstepI.sub hconstI)
    intro y hy
    rw [Set.uIoc_of_le hLRr] at hy
    change f' y * (∑ n ∈ Icc 0 ⌊y⌋₊, c n) - f' y * A = f' y * F y
    rw [hsplit y hy.1.le, mul_add, add_sub_cancel_left]
  have hGi : IntervalIntegrable (fun y => f' y * G y) volume (L : ℝ) R :=
    hf'I.mul_continuousOn hGC
  have heq : (∑ n ∈ Ioc L R, f n * c n) =
      f R * F R - ∫ y in (L : ℝ)..R, f' y * F y := by
    have H := sum_mul_eq_sub_sub_integral_mul' c hLR (fun y hy => (hf y hy).differentiableAt) hderivI
    have hsplitR : (∑ n ∈ Icc 0 R, c n) = A + F R := by
      simpa only [Nat.floor_natCast] using hsplit R hLRr
    rw [← integral_of_le hLRr, hsplitR] at H
    rw [H]
    have hint : (∫ y in (L : ℝ)..R, deriv f y * ∑ n ∈ Icc 0 ⌊y⌋₊, c n) =
        ∫ y in (L : ℝ)..R, f' y * A + f' y * F y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hLRr] at hy
      change deriv f y * (∑ n ∈ Icc 0 ⌊y⌋₊, c n) = f' y * A + f' y * F y
      rw [(hf y hy).deriv, hsplit y hy.1, mul_add]
    rw [hint, intervalIntegral.integral_add hconstI hFI, intervalIntegral.integral_mul_const]
    have Hf : (∫ y in (L : ℝ)..R, f' y) = f R - f L := by
      apply integral_eq_sub_of_hasDerivAt
      · intro y hy
        rw [Set.uIcc_of_le hLRr] at hy
        exact hf y hy
      · exact hf'I
    rw [Hf]
    change f (R : ℝ) * (A + F R) - f L * A - ((f R - f L) * A + _) = _
    ring
  rw [heq,hcontParts]
  have hsub : (∫ y in (L : ℝ)..R, f' y * F y) -
      (∫ y in (L : ℝ)..R, f' y * G y) =
      ∫ y in (L : ℝ)..R, f' y * (F y - G y) := by
    rw [← intervalIntegral.integral_sub hFI hGi]
    exact intervalIntegral.integral_congr fun y _ => (mul_sub _ _ _).symm
  rw [show f R * F R - (∫ y in (L : ℝ)..R, f' y * F y) -
      (f R * G R - (∫ y in (L : ℝ)..R, f' y * G y)) =
      f R * (F R - G R) -
        ((∫ y in (L : ℝ)..R, f' y * F y) - ∫ y in (L : ℝ)..R, f' y * G y) by ring,
    hsub]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB R ⟨hLRr,le_rfl⟩)
  calc
    _ ≤ ‖f R * (F R - G R)‖ + ‖∫ y in (L : ℝ)..R, f' y * (F y - G y)‖ :=
      norm_sub_le _ _
    _ ≤ B + (V * B) * |(R : ℝ) - L| := by
      apply add_le_add
      · rw [norm_mul,hfR,one_mul]
        exact hB R ⟨hLRr,le_rfl⟩
      · refine norm_integral_le_of_norm_le_const ?_
        intro y hy
        rw [Set.uIoc_of_le hLRr] at hy
        rw [norm_mul]
        exact mul_le_mul (hV y ⟨hy.1.le,hy.2⟩) (hB y ⟨hy.1.le,hy.2⟩)
          (norm_nonneg _) ((norm_nonneg _).trans (hV y ⟨hy.1.le,hy.2⟩))
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr hLRr)]; ring

private theorem lin_log_model {N U : ℕ} (hN : 4 ≤ N) (hU : 4 * U ≤ N) (β : ℝ) :
    ‖(∫ y in ((N - U : ℕ) : ℝ)..((N + U : ℕ) : ℝ), wave (y * β) / (Real.log y : ℂ)) -
      (∫ y in ((N - U : ℕ) : ℝ)..((N + U : ℕ) : ℝ), wave (y * β)) / (Real.log (N : ℝ) : ℂ)‖ ≤
      16 * (U : ℝ)^2 / N := by
  let L : ℝ := (N - U : ℕ)
  let R : ℝ := (N + U : ℕ)
  have hL : L = (N : ℝ) - U := Nat.cast_sub (by omega)
  have hR : R = (N : ℝ) + U := Nat.cast_add _ _
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hUr : 4 * (U : ℝ) ≤ N := by exact_mod_cast hU
  have hU0 : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  have hLR : L ≤ R := by rw [hL,hR]; linarith
  have hn : 0 < (N : ℝ) := by linarith
  have hlN : 1 / 2 ≤ Real.log (N : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ N)]
  have hg : ContinuousOn (fun y : ℝ => wave (y * β) / (Real.log y : ℂ)) (Set.uIcc L R) := by
    rw [Set.uIcc_of_le hLR]
    refine (continuous_wave.comp (continuous_id.mul continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)) ?_
    · intro y hy
      rw [hL] at hy
      show y ≠ 0
      linarith [hy.1]
    · intro y hy
      have hy' : 1 < y := by rw [hL] at hy; linarith [hy.1]
      exact_mod_cast (Real.log_pos hy').ne'
  have hw : IntervalIntegrable (fun y : ℝ => wave (y * β) / (Real.log (N : ℝ) : ℂ)) volume L R :=
    ((continuous_wave.comp (continuous_id.mul continuous_const)).div_const _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hg.intervalIntegrable hw]
  have HB : ‖∫ y in L..R, wave (y * β) / (Real.log y : ℂ) -
      wave (y * β) / (Real.log (N : ℝ) : ℂ)‖ ≤ (8 * (U : ℝ)/N) * |R - L| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le hLR] at hy
    have hybounds : (N : ℝ) - U ≤ y ∧ y ≤ (N : ℝ) + U := by
      rw [← hL, ← hR]
      exact ⟨hy.1.le,hy.2⟩
    have hy₂ : 2 ≤ y := by linarith [hybounds.1]
    have hyN : (N : ℝ)/2 ≤ y := by linarith [hybounds.1]
    have hyp : 0 < y := by linarith
    have hly : 1 / 2 ≤ Real.log y := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy₂]
    have hlog : |Real.log y - Real.log (N : ℝ)| ≤ 2 * (U : ℝ) / N := by
      apply abs_le.mpr
      constructor
      · have H := Real.log_le_sub_one_of_pos (div_pos hn hyp)
        rw [Real.log_div hn.ne' hyp.ne'] at H
        have H' : (N : ℝ)/y - 1 ≤ 2 * U / N := by
          rw [div_sub_one hyp.ne']
          have h0 : (N : ℝ) - y ≤ U := by linarith [hybounds.1]
          apply (div_le_div_of_nonneg_right h0 hyp.le).trans
          rw [show 2 * (U : ℝ)/N = (U : ℝ)/(N/2) by ring]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hyN
        linarith
      · have H := Real.log_le_sub_one_of_pos (div_pos hyp hn)
        rw [Real.log_div hyp.ne' hn.ne', div_sub_one hn.ne'] at H
        have H' : (y - (N : ℝ)) / N ≤ 2 * U / N :=
          div_le_div_of_nonneg_right (by linarith [hybounds.2]) hn.le
        exact H.trans H'
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul,norm_wave,one_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hln : 0 < Real.log (N : ℝ) := by linarith
    have hlyp : 0 < Real.log y := by linarith
    rw [inv_sub_inv hlyp.ne' hln.ne', abs_div, abs_of_pos (mul_pos hlyp hln), abs_sub_comm]
    have hmul : 1/4 ≤ Real.log y * Real.log (N : ℝ) := by
      nlinarith [mul_nonneg (show 0 ≤ Real.log y - 1/2 by linarith)
        (show 0 ≤ Real.log (N : ℝ) - 1/2 by linarith)]
    refine (div_le_div_of_nonneg_right hlog (mul_nonneg hlyp.le hln.le)).trans ?_
    calc
      _ ≤ (2 * (U : ℝ) / N) / (1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hmul
      _ = _ := by ring
  refine HB.trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hLR),hL,hR]
  ring

private theorem lin_factor_norm (q : ℕ) (hq : 1 ≤ q) : ‖ramanujanFactor q‖ ≤ 1 := by
  have hn : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have ht : 1 ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  unfold ramanujanFactor
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_iff₀ (show 0 < (q.totient : ℝ) by linarith)).2 (by simpa using hn.trans ht)

private def linW (N : ℕ) (β y : ℝ) : ℂ := wave (β * N * Real.log y)

private def linC (N q a : ℕ) [NeZero q] (β : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then GoldbachDensity.rationalAdditivePhase q a n * linW N β n else 0

private def linV (N q : ℕ) (β y : ℝ) : ℂ :=
  ramanujanFactor q * (linW N β y / (Real.log y : ℂ))

private def linB (K : ℝ) (N q : ℕ) : ℝ :=
  K * Real.sqrt ((q:ℝ)*N) * (1 + Real.log (2*(N:ℝ)))^3

private theorem lin_t_bound (N : ℕ) (hN : 4 ≤ N) (β : ℝ) (hβ : |β| ≤ 1) :
    |-(2 * Real.pi * β * (N:ℝ))| ≤ 8 * (N:ℝ)^3 := by
  have hNabs : |(N:ℝ)| = (N:ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  have h2abs : |(2:ℝ)| = 2 := by norm_num
  rw [abs_neg,abs_mul,abs_mul,abs_mul,hNabs,abs_of_nonneg Real.pi_pos.le,h2abs]
  have hπ : 2 * Real.pi * |β| ≤ 8 := calc
    _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hβ (by positivity)
    _ ≤ _ := by linarith [Real.pi_lt_four]
  refine (mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg N)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  nth_rw 1 [← pow_one (N:ℝ)]
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  exact pow_le_pow_right₀ (by linarith) (by norm_num)

private theorem lin_prefix :
    ∃ K : ℝ, 0 < K ∧ ∀ (N L q a : ℕ) [NeZero q] (β y : ℝ), 4 ≤ N → 2 ≤ L →
      L ≤ N → q ≤ L → a.Coprime q → |β| ≤ 1 → (L:ℝ) ≤ y → y ≤ 2*(L:ℝ) →
      ‖(∑ n ∈ Ioc L ⌊y⌋₊, linC N q a β n) - ∫ z in (L:ℝ)..y, linV N q β z‖ ≤ linB K N q := by
  classical
  obtain ⟨K,hK,H⟩ := Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm LFunction_eq_zero_re
  refine ⟨K,hK,?_⟩
  intro N L q a iq β y hN hL hLN hqL ha hβ hLy hy
  have hNr : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hLNr : (L:ℝ) ≤ N := by exact_mod_cast hLN
  have hqN : (q:ℝ) ≤ N := by exact_mod_cast hqL.trans hLN
  let t : ℝ := -(2 * Real.pi * β * N)
  have hw (z : ℝ) : linW N β z = Complex.exp (((-t * Real.log z : ℝ) : ℂ)*Complex.I) := by
    unfold linW wave t
    congr 2
    ring
  let P := (Ioc L ⌊y⌋₊).filter Nat.Prime
  let A : DirichletCharacter ℂ q → ℂ := fun χ => ∑ p ∈ P, χ (p:ZMod q) * linW N β p
  let M : ℂ := ∫ z in (L:ℝ)..y, linW N β z / (Real.log z : ℂ)
  let g : (ZMod q)ˣ → ℂ := fun u => GoldbachDensity.rationalAdditivePhase q a u
  have hl : 0 ≤ 1 + Real.log (2*(N:ℝ)) := by linarith [Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)]
  have Ha (χ : DirichletCharacter ℂ q) :
      ‖A χ - (if χ = 1 then M else 0)‖ ≤ K * Real.sqrt (L:ℝ) * (1+Real.log (2*(N:ℝ)))^3 := by
    have h := H N L L y t q χ (by linarith) hLr (by linarith) le_rfl hLy hy hqN
      (lin_t_bound N hN β hβ)
    simpa only [A,P,M,hw,Nat.floor_natCast,← intervalIntegral.integral_of_le hLy] using h
  have hsum : (∑ χ : DirichletCharacter ℂ q, GoldbachDensity.charCoefficient g χ * A χ) =
      ∑ n ∈ Ioc L ⌊y⌋₊, linC N q a β n := by
    unfold A
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hcop : n.Coprime q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (NeZero.pos q) (hqL.trans_lt (Finset.mem_Ioc.mp hn).1))
      obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime n q).mpr hcop
      rw [if_pos hp, linC, if_pos hp, ← Finset.sum_mul, ← hu,
        GoldbachDensity.charCoefficient_inversion]
    · simp [hp,linC]
  have hmodel : GoldbachDensity.charCoefficient g 1 * M =
      ∫ z in (L:ℝ)..y, linV N q β z := by
    rw [show GoldbachDensity.charCoefficient g 1 = ramanujanFactor q from
      GoldbachDensity.rationalAdditive_principal q a ha]
    exact (intervalIntegral.integral_const_mul _ _).symm
  have Hm := GoldbachDensity.additive_twist_error (g := g)
    (fun u => GoldbachDensity.norm_rationalAdditivePhase q a (u:ZMod q)) A M (by positivity) Ha
  rw [hsum,hmodel] at Hm
  refine Hm.trans ?_
  rw [linB, Real.sqrt_mul (Nat.cast_nonneg q)]
  have hqphi : Real.sqrt (q.totient:ℝ) ≤ Real.sqrt (q:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hLs : Real.sqrt (L:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_le_sqrt hLNr
  calc
    _ ≤ Real.sqrt (q:ℝ) * (K * Real.sqrt (N:ℝ) * (1+Real.log (2*(N:ℝ)))^3) := by gcongr
    _ = _ := by ring

private theorem lin_estimate_nat :
    ∃ C : ℝ, 0 < C ∧ ∀ (N U q a : ℕ) (β : ℝ), 4 ≤ N → 4 * U ≤ N →
      1 ≤ q → 2 * q ≤ N → a.Coprime q → |β| ≤ 1 →
      ‖primeSum (N-U) (N+U) ((a:ℝ)/q+β) -
        ramanujanFactor q *
          (∫ y in ((N-U:ℕ):ℝ)..((N+U:ℕ):ℝ), wave (y*β)) / (Real.log (N:ℝ):ℂ)‖ ≤
        C * (1+Real.log (2*(N:ℝ)))^3 *
          (Real.sqrt ((q:ℝ)*N) * (1 + |β| * (U:ℝ)^2/N) + (U:ℝ)^2/N) := by
  classical
  obtain ⟨K,hK,H⟩ := lin_prefix
  refine ⟨32 * K + 16, by positivity, ?_⟩
  intro N U q a β hN hU hq hqN ha hβ
  letI : NeZero q := ⟨by omega⟩
  let L := N-U
  let R := N+U
  have hL : (L : ℝ) = (N : ℝ)-U := Nat.cast_sub (by omega)
  have hR : (R : ℝ) = (N : ℝ)+U := Nat.cast_add _ _
  have hLR : L ≤ R := by dsimp [L,R]; omega
  have hLRr : (L : ℝ) ≤ R := by exact_mod_cast hLR
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hUr : 4 * (U : ℝ) ≤ N := by exact_mod_cast hU
  have hNp : 0 < (N : ℝ) := by linarith
  have hL2 : (2 : ℝ) ≤ L := by rw [hL]; linarith
  have hR2 : (R : ℝ) ≤ 2*L := by rw [hL,hR]; linarith
  have hqL : q ≤ L := by dsimp [L]; omega
  have hLN : L ≤ N := Nat.sub_le N U
  have hL2n : 2 ≤ L := by exact_mod_cast hL2
  have hcoef := lin_factor_norm q hq
  let w : ℝ → ℂ := linW N β
  let c : ℕ → ℂ := linC N q a β
  let W : ℝ := linB K N q
  let f : ℝ → ℂ := fun y => wave (β * (y - N * Real.log y))
  let f' : ℝ → ℂ := fun y => f y * (((2 * Real.pi * β * (1 - (N : ℝ)/y) : ℝ) : ℂ) * Complex.I)
  have hf (y : ℝ) (hy : y ∈ Set.Icc (L:ℝ) R) : HasDerivAt f (f' y) y := by
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have HD := ((hasDerivAt_id y).sub ((Real.hasDerivAt_log hy0).const_mul (N:ℝ))).const_mul
      (2 * Real.pi * β)
    have HE := ((HD.ofReal_comp.mul_const Complex.I).cexp)
    convert HE using 1
    · funext z
      apply congrArg Complex.exp
      simp only [f, wave, id_eq, Pi.sub_apply]
      push_cast
      ring
    · simp [f, f', wave, div_eq_mul_inv] <;> push_cast <;> ring_nf <;> simp
  have hcLog : ContinuousOn Real.log (Set.Icc (L:ℝ) R) := by
    apply Real.continuousOn_log.mono
    intro y hy
    show y ≠ 0
    linarith [hy.1]
  have hwC : ContinuousOn w (Set.Icc (L:ℝ) R) :=
    continuous_wave.comp_continuousOn (continuousOn_const.mul hcLog)
  have hfC : ContinuousOn f (Set.Icc (L:ℝ) R) :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hf'C : ContinuousOn f' (Set.Icc (L:ℝ) R) := by
    have haux : ContinuousOn (fun y : ℝ => 1 - (N:ℝ)/y) (Set.Icc (L:ℝ) R) :=
      continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun y hy => by linarith [hy.1]))
    exact hfC.mul ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul haux)).mul continuousOn_const)
  have hf'B (y : ℝ) (hy : y ∈ Set.Icc (L:ℝ) R) : ‖f' y‖ ≤ 16 * |β| * (U:ℝ) / N := by
    have hyN : (N : ℝ)/2 ≤ y := by linarith [hy.1,hL]
    have hy0 : 0 < y := by linarith
    have hyDist : |y - (N:ℝ)| ≤ U := abs_le.2 ⟨by linarith [hy.1,hL], by linarith [hy.2,hR]⟩
    have hden : |1 - (N:ℝ)/y| ≤ 2 * (U:ℝ)/N := by
      rw [show 1 - (N:ℝ)/y = (y-(N:ℝ))/y by field_simp,abs_div,abs_of_pos hy0]
      refine (div_le_div_of_nonneg_right hyDist hy0.le).trans ?_
      rw [show 2 * (U:ℝ)/N = (U:ℝ)/(N/2) by ring]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hyN
    dsimp [f']
    rw [norm_mul, show ‖f y‖ = 1 from norm_wave _, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (2 * Real.pi * |β|) * (2 * (U:ℝ)/N) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ ≤ (2 * 4 * |β|) * (2 * (U:ℝ)/N) := by gcongr; exact Real.pi_lt_four.le
      _ = _ := by ring
  let v : ℝ → ℂ := fun y => ramanujanFactor q * (w y / (Real.log y : ℂ))
  have hlogC (y : ℝ) (hy : y ∈ Set.Icc (L:ℝ) R) : (Real.log y : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (show 1 < y by linarith [hy.1])).ne'
  have hvC : ContinuousOn v (Set.Icc (L:ℝ) R) :=
    continuousOn_const.mul (hwC.div (Complex.continuous_ofReal.comp_continuousOn hcLog) hlogC)
  have hM (y : ℝ) (hy : y ∈ Set.Icc (L:ℝ) R) :
      ‖(∑ n ∈ Ioc L ⌊y⌋₊, c n) - ∫ z in (L:ℝ)..y, v z‖ ≤ W :=
    H N L q a β y hN hL2n hLN hqL ha hβ hy.1 (hy.2.trans hR2)
  have hS : (∑ n ∈ Ioc L R, f n * c n) = primeSum L R ((a:ℝ)/q+β) := by
    rw [primeSum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · simp only [c,linC,hp,if_true]
      have hr : GoldbachDensity.rationalAdditivePhase q a (n:ZMod q) = wave ((n:ℝ)*((a:ℝ)/q)) := by
        rw [GoldbachDensity.rationalAdditivePhase_nat,wave]
        congr 1
        push_cast
        ring
      rw [hr,show f n * (wave ((n:ℝ)*((a:ℝ)/q)) * w n) =
          wave ((n:ℝ)*((a:ℝ)/q)) * (w n * f n) by ring]
      dsimp [w,linW,f]
      rw [← wave_add, ← wave_add]
      congr 1
      ring
    · simp [c,linC,hp]
  have hV : (∫ y in (L:ℝ)..R, f y * v y) =
      ramanujanFactor q * ∫ y in (L:ℝ)..R, wave (y*β) / (Real.log y:ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [v]
    rw [div_eq_mul_inv, div_eq_mul_inv,
      show f y * (ramanujanFactor q * (w y * (Real.log y:ℂ)⁻¹)) =
        ramanujanFactor q * ((w y * f y) * (Real.log y:ℂ)⁻¹) by ring]
    dsimp [w,linW,f]
    rw [← wave_add]
    rw [show β * (N:ℝ) * Real.log y + β * (y - (N:ℝ) * Real.log y) = y * β by ring]
  have hpart := lin_partial_summation hLR c v f f' hvC hf hf'C (norm_wave _) hf'B hM
  rw [hS,hV] at hpart
  have hcorr := lin_log_model hN hU β
  have hlogge : 1 ≤ 1+Real.log (2*(N:ℝ)) := by
    linarith [Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)]
  let X1 := Real.sqrt ((q:ℝ)*N) * (1 + |β| * (U:ℝ)^2/N)
  let X2 := (U:ℝ)^2/N
  have h1 : 0 ≤ X1 := by unfold X1; positivity
  have h2 : 0 ≤ X2 := by unfold X2; positivity
  have hlogpow : 1 ≤ (1+Real.log (2*(N:ℝ)))^3 := one_le_pow₀ hlogge
  have hW : W * (1 + 16 * |β| * (U:ℝ) / N * ((R:ℝ)-L)) ≤
      (32*K) * (1+Real.log (2*(N:ℝ)))^3 * X1 := by
    have hlognonneg : 0 ≤ 1 + Real.log (2*(N:ℝ)) := by linarith
    unfold W linB X1
    rw [hL,hR]
    have hx : (1 + 16 * |β| * (U:ℝ) / N * ((N+U)-((N:ℝ)-U))) ≤
        32 * (1 + |β| * (U:ℝ)^2 / N) := by
      calc
        _ = 1 + 32 * (|β| * (U:ℝ)^2 / N) := by ring
        _ ≤ _ := by linarith
    calc
      _ ≤ (K * Real.sqrt ((q:ℝ)*N) * (1+Real.log (2*(N:ℝ)))^3) *
          (32 * (1 + |β| * (U:ℝ)^2 / N)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ‖primeSum L R ((a:ℝ)/q+β) -
          ramanujanFactor q * (∫ y in (L:ℝ)..R, wave (y*β) / (Real.log y:ℂ))‖ +
        ‖ramanujanFactor q * ((∫ y in (L:ℝ)..R, wave (y*β) / (Real.log y:ℂ)) -
          (∫ y in (L:ℝ)..R, wave (y*β)) / (Real.log (N:ℝ):ℂ))‖ := by
      let A := primeSum L R ((a:ℝ)/q+β)
      let B := ramanujanFactor q
      let M := ∫ y in (L:ℝ)..R, wave (y*β) / (Real.log y:ℂ)
      let M' := (∫ y in (L:ℝ)..R, wave (y*β)) / (Real.log (N:ℝ):ℂ)
      rw [mul_div_assoc]
      change ‖A - B*M'‖ ≤ ‖A - B*M‖ + ‖B*(M-M')‖
      rw [show A - B*M' = (A-B*M) + B*(M-M') by ring]
      exact norm_add_le _ _
    _ ≤ (32*K) * (1+Real.log (2*(N:ℝ)))^3 * X1 + 16 * X2 := by
      apply add_le_add (hpart.trans hW)
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left hcorr (norm_nonneg _)).trans ?_
      have hpos : 0 ≤ 16 * (U:ℝ)^2 / N := by positivity
      simpa only [X2, mul_div_assoc] using mul_le_of_le_one_left hpos hcoef
    _ ≤ (32*K+16) * (1+Real.log (2*(N:ℝ)))^3 * (X1+X2) := by
      have H1 : 16*X2 ≤ 16*(1+Real.log (2*(N:ℝ)))^3*X2 := calc
        _ = (16 * 1) * X2 := by rw [mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogpow (by norm_num)) h2
      calc
        _ ≤ (32*K) * (1+Real.log (2*(N:ℝ)))^3 * X1 +
            16 * (1+Real.log (2*(N:ℝ)))^3 * X2 := add_le_add (le_refl _) H1
        _ ≤ _ := by
          nlinarith only [mul_nonneg (show 0 ≤ 32*K*(1+Real.log (2*(N:ℝ)))^3 by positivity) h2,
            mul_nonneg (show 0 ≤ 16*(1+Real.log (2*(N:ℝ)))^3 by positivity) h1]

theorem linear_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (N U q : ℕ) (a : ℤ) (β : ℝ), 4 ≤ N → 1 ≤ U →
      4 * U ≤ N → 1 ≤ q → 2 * q ≤ N → Nat.Coprime a.natAbs q → |β| ≤ 1 →
      ‖primeSum (N-U) (N+U) ((a:ℝ)/q+β) -
        ramanujanFactor q *
          (∫ y in ((N-U:ℕ):ℝ)..((N+U:ℕ):ℝ), wave (y*β)) / (Real.log (N:ℝ):ℂ)‖ ≤
        C * (1+Real.log (2*(N:ℝ)))^3 *
          (Real.sqrt ((q:ℝ)*N) * (1 + |β| * (U:ℝ)^2/N) + (U:ℝ)^2/N) := by
  obtain ⟨C,hC,H⟩ := lin_estimate_nat
  refine ⟨C,hC,?_⟩
  intro N U q a β hN _ hU hq hqN ha hβ
  letI : NeZero q := ⟨by omega⟩
  let b := (a : ZMod q).val
  have hcop : b.Coprime q := by
    change b.gcd q = 1
    have hh : Int.gcd (b:ℤ) (q:ℤ) = 1 := by
      rw [show (b:ℤ) = Int.emod a q from ZMod.val_intCast a]
      exact (Int.gcd_emod a q).trans (by simpa only [Int.gcd_def,Int.natAbs_natCast] using ha)
    simpa only [Int.gcd_def,Int.natAbs_natCast] using hh
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hshift : (a:ℝ)/q + β = (b:ℝ)/q + β + ((a / (q:ℤ) : ℤ):ℝ) := by
    have hi : (b:ℤ) + (q:ℤ) * (a/(q:ℤ)) = a := by
      rw [show (b:ℤ) = Int.emod a q from ZMod.val_intCast a]
      exact Int.emod_add_mul_ediv a q
    have hr : (b:ℝ) + (q:ℝ) * ((a/(q:ℤ):ℤ):ℝ) = (a:ℝ) := by exact_mod_cast hi
    field_simp [hq0]
    nlinarith only [hr]
  have heq : primeSum (N-U) (N+U) ((a:ℝ)/q+β) =
      primeSum (N-U) (N+U) ((b:ℝ)/q+β) := by
    rw [hshift]
    unfold primeSum
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_add,wave_add, show (n:ℝ) * ((a/(q:ℤ):ℤ):ℝ) = (((n:ℤ)*(a/(q:ℤ)) : ℤ):ℝ) by push_cast <;> rfl,
      wave_int,mul_one]
  rw [heq]
  exact H N U q b β hN hU hq hqN hcop hβ

end YuAlmostEqual
