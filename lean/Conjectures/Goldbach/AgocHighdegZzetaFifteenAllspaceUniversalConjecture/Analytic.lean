import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part009
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ClassPrimeTheorem

/- Adapted from Part009 by @zhengjieji, commit 108bb05fa, Apache-2.0.
   Licensed under the Apache License, Version 2.0
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for general totally complex principal ideal domains
   replace the prime-conductor factorization by Dedekind continuation
   and the prime ideal theorem of the Maynard development. -/

open NumberField CMGold Filter Seven
open scoped Classical Topology

noncomputable section
namespace Fifteen

variable {K : Type} [Field K] [NumberField K]

private lemma ray_vm_eventually (K : Type) [Field K] [NumberField K] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |(∑ I ∈ idealBall K X, vm I) - (X:ℝ)| ≤ ε * X ∧
      powerMass K X ≤ ε * X := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmean := (MaynardIdealAnalytic.prime_ideal_theorem K).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,powerMass_eventually K,
    (Metric.tendsto_nhds.mp hmean ε he), ht.eventually (eventually_ge_atTop (1/ε))]
    with X hX hpow hL hq
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  constructor
  · simp only [Function.comp_apply, Nat.floor_natCast, Real.dist_eq] at hL
    rw [div_sub_one hx0.ne', abs_div, abs_of_pos hx0] at hL
    exact ((div_lt_iff₀ hx0).mp hL).le
  · change 1 / ε ≤ (X:ℝ) ^ (1/4:ℝ) at hq
    have hu : 1 ≤ ε * (X:ℝ) ^ (1/4:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ he).mp hq
    refine hpow.trans ((le_mul_of_one_le_left (by positivity) hu).trans_eq ?_)
    rw [mul_assoc,← Real.rpow_add hx0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]

theorem rayPrincipal_eventually (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)]
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {Y X : ℕ}, N ≤ Y → 2 * Y ≤ X → ∀ {d : 𝓞 K}, d ≠ 0 → nrm d ≤ Y →
      (1 - ε) * ((X:ℝ) - Y) ≤
        (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)).re := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ray_vm_eventually K (show 0 < ε/6 by positivity))
  refine ⟨N, ?_⟩
  intro Y X hY hX d hd hy
  have hle : Y ≤ X := by omega
  have hx := hN X (hY.trans hle)
  have ha := hN Y hY
  have hr := rayPrimes_power_error hle (fun _ : Ideal (𝓞 K) => 1) (fun _ => norm_one.le)
  simp only [mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hr
  have hs : (∑ I ∈ rayPrimes K Y X, (vm I:ℂ) * qCharEval (1 : QChar d) (gen I)) =
      ((∑ I ∈ rayPrimes K Y X, vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun I hi => by
      rw [qCharEval_one_apply, ite_eq_left (rayPrimes_coprime hd hy hi),mul_one])
  rw [hs,Complex.ofReal_re]
  have hxy : 2 * (Y:ℝ) ≤ X := by exact_mod_cast hX
  have hxy' := mul_le_mul_of_nonneg_left hxy he.le
  linarith only [(abs_le.mp hx.1).1,(abs_le.mp ha.1).2,(abs_le.mp hr).2,hx.2,
    hxy',mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) Y)]

variable [IsPrincipalIdealRing (𝓞 K)] {C δ ε r : ℝ} {k : ℕ} {d e : 𝓞 K}
variable {X Y : ℕ}

/-- Nonvanishing for arbitrary conductor in a totally complex principal ideal domain. -/
theorem ray_quadratic_nonzero [IsTotallyComplex K] (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (heval : ∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x)
    (hc : ContinuousAt (qLFunction ξ) 1) : qLFunction ξ 1 ≠ 0 := by
  obtain ⟨Z,hZ,heZ⟩ := MaynardClassChar.dedekind_continuation K
  obtain ⟨F,hF,heF⟩ := analytic_ideal_character hd hχ heval
  refine MaynardHeckeBoundary.quadratic_qLFunction_nonzero ?_ hZ hF heZ heF hc
  intro I hn
  exact sq_eq_one_iff.mpr ((realIdeal_of_quadratic hχ₂ heval I).resolve_left hn)

theorem fixed_rays_eventually [IsTotallyComplex K] (hd : d ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) :
    ∀ᶠ B : ℝ in atTop, ∀ χ : QChar d, ¬Exceptional B χ := by
  let _ := fintypeQChar hd
  refine eventually_all.mpr (fun χ => ?_)
  by_cases hh : ∃ V : ℝ, Exceptional V χ
  · obtain ⟨_,hχ,hχ₂,ξ,heval,_⟩ := hh
    have hξ := (realIdeal_of_quadratic hχ₂ heval).norm_le
    have hg : GoodMode (fun _ : Arch K => (1 : ℂ)) 1 := {
      one_le := le_rfl
      norm := fun _ _ => norm_one
      mul := fun _ _ => (one_mul _).symm
      scale := fun _ _ _ _ => rfl
      lip := by intro x y r hr _ _; rw [sub_self,norm_zero]; positivity }
    have hb := hl.2 hd hg (Or.inl hχ) ξ hξ (fun x hx => by rw [heval x hx,mul_one])
    rw [mul_one] at hb
    have hm : (1 : ℝ) ≤ nrm d := by
      exact_mod_cast Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
    have hD := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := k) hm)
    have hc : ContinuousAt (qLFunction ξ) 1 :=
      (qLFunction_differentiableAt hδ hδ' hD hb
        (by rw [Complex.one_re]; linarith only [hδ])).continuousAt
    have hn := norm_pos_iff.mpr (ray_quadratic_nonzero hd hχ hχ₂ heval hc)
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_gt_atTop (1 / ‖qLFunction ξ 1‖)] with B hB hu
    rintro ⟨_,_,ψ,he,hψ⟩
    have heq : ψ = ξ := by
      ext I
      by_cases hi : I = 0
      · rw [hi,map_zero,map_zero]
      rw [← spanI_gen I,he _ (gen_ne_zero hi),heval _ (gen_ne_zero hi)]
    rw [heq] at hψ
    have hu' : 1 / ‖qLFunction ξ 1‖ < B^8 := hu.trans_le (le_self_pow₀ hB (by decide))
    rw [div_lt_iff₀ hn] at hu'
    have hB0 := zero_lt_one.trans_le hB
    rw [le_div_iff₀ (by positivity),mul_comm] at hψ
    exact hu'.not_ge hψ
  · exact Eventually.of_forall fun B h => hh ⟨B,h⟩

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma ray_modulus_small (hδ : 0 < δ) (hC : 1 ≤ C) (hr : 1 ≤ r)
    (hbig : 2 * (5 * (C + dedekindZeta_residue K) + k) / δ ≤ r)
    (hd : (nrm d:ℝ) ≤ Real.exp r) :
    (C + dedekindZeta_residue K) * (nrm d : ℝ)^k * 5 ≤ Real.exp (r^2/2 * δ) := by
  let A := 5 * (C + dedekindZeta_residue K)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hC,dedekindZeta_residue_pos K]
  have hh : A ≤ Real.exp (A*r) :=
    (le_mul_of_one_le_right hA hr).trans
      (by linarith only [Real.add_one_le_exp (A*r)])
  calc
    _ = A * (nrm d:ℝ)^k := by dsimp [A]; ring
    _ ≤ Real.exp (A*r) * (Real.exp r)^k := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      have hs : 2 * (A + k) ≤ r * δ := (div_le_iff₀ hδ).mp hbig
      linarith only [mul_le_mul_of_nonneg_right hs (zero_le_one.trans hr)]

omit [IsPrincipalIdealRing (𝓞 K)] in
private lemma ray_unscaled_cost (hr : 62 ≤ r)
    (hdeg : 2 * (11 + 16 * (deg K:ℝ)) ≤ ε * r^2)
    (hd : (nrm d:ℝ) ≤ Real.exp r) (hd0 : d ≠ 0)
    (hl : Real.log (X:ℝ) ≤ 2 * (r^2)^60) (hxy : 2 * Y ≤ X) :
    (qTotient d:ℝ) * ((11 + 8 * (deg K:ℝ) * Real.log (X:ℝ)) * X /
      (r^2)^(⌈r⌉₊ + 61)) ≤ ε * ((X:ℝ) - Y) := by
  let B := r^2
  have h1 : 1 ≤ B := by dsimp [B]; nlinarith only [hr]
  have hB := zero_lt_one.trans_le h1
  have hh : (qTotient d:ℝ) ≤ B^⌈r⌉₊ := by
    refine (Nat.cast_le.mpr (qTotient_le_nrm hd0)).trans (hd.trans ?_)
    calc
      _ ≤ Real.exp (⌈r⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈r⌉₊ := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
        (by dsimp [B]; nlinarith only [hr,Real.exp_one_lt_three]) _
  have hX : (X:ℝ) ≤ 2 * ((X:ℝ) - Y) := by
    have : 2 * (Y:ℝ) ≤ X := by exact_mod_cast hxy
    linarith only [this]
  have hcost : 11 + 8 * (deg K:ℝ) * Real.log (X:ℝ) ≤
      (11 + 16 * (deg K:ℝ)) * B^60 := by
    change Real.log (X:ℝ) ≤ 2 * B^60 at hl
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (deg K)),
      one_le_pow₀ (n:=60) h1]
  have hL := Real.log_natCast_nonneg X
  have hy : 0 ≤ (X:ℝ) - Y := by linarith only [hX,Nat.cast_nonneg (α:=ℝ) X]
  have hdeg' : 2 * (11 + 16 * (deg K:ℝ)) ≤ ε * B := hdeg
  change (qTotient d:ℝ) * ((11 + 8 * (deg K:ℝ) * Real.log (X:ℝ)) * X /
      B^(⌈r⌉₊ + 61)) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ B^⌈r⌉₊ * ((11 + 16 * (deg K:ℝ)) * B^60 * (2 * ((X:ℝ) - Y))) := by gcongr
    _ = (2 * (11 + 16 * (deg K:ℝ))) * (B^⌈r⌉₊ * B^60 * ((X:ℝ) - Y)) := by ring
    _ ≤ (ε * B) * (B^⌈r⌉₊ * B^60 * ((X:ℝ) - Y)) :=
      mul_le_mul_of_nonneg_right hdeg' (by positivity)
    _ = _ := by rw [pow_add,pow_succ B 60]; ring

theorem rayWindow_eventually [IsTotallyComplex K] (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hC : 1 ≤ C) (hl : LatticeBound K δ C k) (he : 0 < ε) (he0 : e ≠ 0) :
    ∀ᶠ Y : ℕ in atTop, ∀ X : ℕ, 2 * Y ≤ X → X ≤ 3 * Y → ∀ d : 𝓞 K, d ≠ 0 →
      (nrm d:ℝ) ≤ Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) → RayWindow d e ε Y X := by
  let R : ℕ → ℝ := fun Y => (Real.log (Y:ℝ)) ^ (1/120:ℝ)
  have hR : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/120:ℝ))).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun Y => R Y ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hR
  obtain ⟨N,hN⟩ := Fifteen.rayPrincipal_eventually K he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (powerMass_eventually K)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop N, eventually_ge_atTop M,
    hR.eventually (eventually_ge_atTop 62), hR.eventually (eventually_ge_atTop (400/δ)),
    hR.eventually (eventually_ge_atTop (2*(5*(C + dedekindZeta_residue K) + k)/δ)),
    hs.eventually (primeScale_eventually K hδ hδ'),
    hs.eventually (eventually_ge_atTop (C + dedekindZeta_residue K)),
    hs.eventually (eventually_ge_atTop (2 * (11 + 16 * (deg K:ℝ))/ε)),
    hs.eventually (Fifteen.fixed_rays_eventually he0 hδ hδ' hC hl)]
    with Y hY hNy hMy hr h400 hbig hscale hbase hdeg hfix
  intro X hX hX' d hd hn
  let r := R Y
  let n := ⌈r⌉₊ + 61
  have hr0 : 0 < r := by linarith only [show 62 ≤ r from hr]
  have h1 : 1 ≤ r := by linarith only [show 62 ≤ r from hr]
  have h1' := one_le_pow₀ (n:=2) h1
  have hxy : Y ≤ X := by omega
  have hy : (3:ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : 0 < (Y:ℝ) := by linarith only [hy]
  have hlg : (r^2)^60 = Real.log (Y:ℝ) := by
    dsimp [r,R]
    rw [← pow_mul,← Real.rpow_mul_natCast (Real.log_natCast_nonneg Y),
      show (1/120:ℝ) * ((2*60:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hdy : nrm d ≤ Y := by
    have hh : r ≤ Real.log (Y:ℝ) := by
      rw [← hlg,← pow_mul]; exact le_self_pow₀ h1 (by decide)
    have ht : (nrm d:ℝ) ≤ Y := hn.trans
      ((Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log hy0))
    exact_mod_cast ht
  have hlog : Real.log (X:ℝ) ≤ 2 * (r^2)^60 := by
    rw [hlg]
    have h3 : (X:ℝ) ≤ 3 * Y := by exact_mod_cast hX'
    have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
    have ht := Real.log_le_log hx (by nlinarith only [h3,hy] : (X:ℝ) ≤ (Y:ℝ)^2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using ht
  have hbn : 200 * (n:ℝ) ≤ r^2 * δ := by
    have hr' : 400 ≤ r * δ := (div_le_iff₀ hδ).mp h400
    have hn' : (n:ℝ) ≤ 2*r := by
      dsimp [n]; push_cast
      linarith only [Nat.ceil_lt_add_one hr0.le,show 62 ≤ r from hr]
    linarith only [hn',mul_le_mul_of_nonneg_left hr' hr0.le]
  have hm := ray_modulus_small hδ hC h1 hbig hn
  refine ⟨hN hNy hX hd hdy, r^2, hscale.exceptions hC hl hd hm, ?_⟩
  intro χ hχ hu hbad
  have hx := hscale.ray_primes_lift hC hl hbase hd hdy hm hχ hu hfix hbad
    (by dsimp [n]; omega : 48 ≤ n) hbn (by omega : 2 ≤ Y) hxy
    ((pow_le_pow_right₀ h1' (by decide : 55 ≤ 60)).trans_eq hlg) (hM X (hMy.trans hxy))
  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    (ray_unscaled_cost hr ?_ hn hd hlog hX)
  rw [mul_comm ε]; exact (div_le_iff₀ he).mp hdeg

end Fifteen
end
