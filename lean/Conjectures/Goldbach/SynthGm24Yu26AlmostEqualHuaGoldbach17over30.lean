import Mathlib
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.ParameterBounds
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.ErrorBudget
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.MinorBudget
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Scales
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Replacement
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.LinearEstimate
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.MajorModel
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Minor
import Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30.Arcs

open Filter Finset MeasureTheory
open scoped Classical

namespace YuAlmostEqual

private theorem eventually_minor_linear_margin {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(14/25:ℝ) ≤ (halfWindow k N:ℝ)/(N:ℝ)^(1/2000:ℝ) := by
  let c : ℝ := (1/4:ℝ)^k
  have hc : 0 < c := by positivity
  filter_upwards [eventually_cutoffs hk,
    eventually_const_le_pow_gap (a := (14/25:ℝ)+1/2000) (b := windowExponent)
      (by norm_num [windowExponent]) c⁻¹,
    eventually_ge_atTop (1:ℕ)] with N hU hgap hn
  have hn0 : (0:ℝ) < N := by positivity
  apply (le_div_iff₀ (by positivity : 0 < (N:ℝ)^(1/2000:ℝ))).2
  rw [← Real.rpow_add hn0]
  exact ((inv_mul_le_iff₀ hc).mp hgap).trans hU.2.1

private theorem eventually_series_budget (C : ℝ) (hC : 0 < C) {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, C*(2*(N:ℝ))^(1/2000:ℝ)/(denominators N:ℝ) ≤ 1/2 := by
  have h := eventually_const_le_pow_gap (a := (1/2000:ℝ)) (b := arcExponent)
    (by norm_num [arcExponent]) (4*C*(2:ℝ)^(1/2000:ℝ))
  filter_upwards [h, eventually_arc_parameters hk] with N hgap hp
  rcases hp with ⟨_, _, _, hQ, _, _, _, _, _, _, _, hhalf⟩
  have hQ0 : (0:ℝ) < denominators N := by positivity
  apply (div_le_iff₀ hQ0).2
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
  have hgap' : 4*(C*((2:ℝ)^(1/2000:ℝ)*(N:ℝ)^(1/2000:ℝ))) ≤ arcScale N := by
    dsimp only [arcScale]
    linarith only [hgap]
  linarith only [hgap', hhalf]

private theorem eventually_major_budget {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ P : ℕ,
      8*(halfWindow k N:ℝ)*P*radius k N*(denominators N:ℝ)^2*
        ((1+4*Real.pi)*(N:ℝ)^(14/25:ℝ)) ≤
        (halfWindow k N:ℝ)*P/(32*Real.log (N:ℝ)^3) := by
  let c : ℝ := (1/4:ℝ)^k
  let a : ℝ := (14/25:ℝ)+3*arcExponent
  have hc : 0 < c := by positivity
  have ha : 0 < windowExponent-a := by norm_num [a, windowExponent, arcExponent]
  have hg := eventually_log_pow_le ha 3 (256*(1+4*Real.pi)/c)
  filter_upwards [hg, eventually_arc_parameters hk, eventually_cutoffs hk,
    eventually_ge_atTop (4:ℕ)] with N hg hp hu hN
  intro P
  rcases hp with ⟨_, hU, _, _, _, _, _, _, _, _, hQ, _⟩
  let U := (halfWindow k N:ℝ)
  let T := arcScale N
  let Q := (denominators N:ℝ)
  let E := (1+4*Real.pi)*(N:ℝ)^(14/25:ℝ)
  let L := Real.log (N:ℝ)
  have hU0 : 0 < U := by dsimp [U]; positivity
  have hn0 : (0:ℝ) < N := by positivity
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (log_ge_one hN)
  have hT0 : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hQsq : Q^2 ≤ T^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hT : T*T^2*(N:ℝ)^(14/25:ℝ) = (N:ℝ)^a := by
    dsimp [T, arcScale, a]
    have hsq := Real.rpow_mul_natCast hn0.le arcExponent 2
    rw [← hsq, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hlogs : 256*(1+4*Real.pi)*L^3 ≤ c*(N:ℝ)^(windowExponent-a) := by
    have h := mul_le_mul_of_nonneg_right hg hc.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hc.ne'] at h
    simpa only [mul_comm ((N:ℝ)^(windowExponent-a)) c] using h
  have hsave : (256*(1+4*Real.pi)*L^3)*(N:ℝ)^a ≤ U := by
    refine (mul_le_mul_of_nonneg_right hlogs (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hn0, sub_add_cancel]
    exact hu.2.1
  change 8*U*(P:ℝ)*(T/U)*Q^2*E ≤ U*(P:ℝ)/(32*L^3)
  calc
    _ ≤ 8*U*(P:ℝ)*(T/U)*T^2*E := by gcongr <;> positivity
    _ = 8*(P:ℝ)*(1+4*Real.pi)*(N:ℝ)^a := by
      rw [← hT]
      dsimp only [E]
      field_simp
      <;> ring
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg P)
      linarith only [show (8*(P:ℝ)*(1+4*Real.pi)*(N:ℝ)^a)*(32*L^3) =
        (256*(1+4*Real.pi)*L^3*(N:ℝ)^a)*(P:ℝ) by ring, h]

private theorem major_discretize {N U q : ℕ} {a β : ℝ}
    (hN : 4 ≤ N) (hUN : U ≤ N) (hq : 1 ≤ q) (hβ : |β| * (U:ℝ) ≤ arcScale N)
    (happrox : ‖primeSum (N-U) (N+U) (a+β) -
      ramanujanFactor q * integralModel (N-U) (N+U) β / (Real.log (N:ℝ):ℂ)‖ ≤
        (N:ℝ)^(14/25:ℝ)) :
    ‖primeSum (N-U) (N+U) (a+β) -
      ramanujanFactor q * modelSum (N-U) (N+U) β / (Real.log (N:ℝ):ℂ)‖ ≤
        (1+4*Real.pi)*(N:ℝ)^(14/25:ℝ) := by
  let l : ℂ := (Real.log (N:ℝ):ℂ)
  let r := ramanujanFactor q
  let v := integralModel (N-U) (N+U) β
  let m := modelSum (N-U) (N+U) β
  let s := primeSum (N-U) (N+U) (a+β)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl := log_ge_one hN
  have hl' : ‖l‖ = Real.log (N:ℝ) := by
    change ‖(Real.log (N:ℝ):ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ht : ((N+U-(N-U):ℕ):ℝ) = 2*(U:ℝ) := by
    exact_mod_cast (show N+U-(N-U)=2*U by omega)
  have hd : ‖v-m‖ ≤ 4*Real.pi*(N:ℝ)^(14/25:ℝ) := by
    rw [norm_sub_rev]
    refine (norm_model_sub_integral (L := N-U) (R := N+U) (by omega) β).trans ?_
    rw [ht]
    have hT : arcScale N ≤ (N:ℝ)^(14/25:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num [arcExponent])
    calc
      _ = (4*Real.pi)*(|β| * (U:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hβ.trans hT) (by positivity)
  have hcorr : ‖r*(v-m)/l‖ ≤ 4*Real.pi*(N:ℝ)^(14/25:ℝ) := by
    rw [norm_div, norm_mul, hl']
    apply (div_le_iff₀ (by linarith)).2
    calc
      _ ≤ 1*(4*Real.pi*(N:ℝ)^(14/25:ℝ)) :=
        mul_le_mul (norm_ramanujanFactor_le_one hq) hd (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hl
  change ‖s-r*m/l‖ ≤ _
  rw [show s-r*m/l = (s-r*v/l)+r*(v-m)/l by ring]
  exact (norm_add_le _ _).trans ((add_le_add happrox hcorr).trans_eq (by ring))

private theorem representation_count_pos {k P N U Q : ℕ} {Δ : ℝ}
    (hN : 4 ≤ N) (hP : 1 ≤ P) (hU : 1 ≤ U) (hΔ : 0 < Δ)
    (hsize : 2*Δ*(Q:ℝ)^2 < 1)
    (hmajor : (1/4:ℝ)*(U:ℝ)*((Icc 1 P).filter Nat.Prime).card ≤
        (∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, majorModelTerm k P N U qa.1 qa.2 β).re)
    (hmass : (P:ℝ)/(2*Real.log (N:ℝ)) ≤ ((Icc 1 P).filter Nat.Prime).card)
    (hrepl : ‖(∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ,
        integrand k P N U (ratCenter qa.1 qa.2+β)) -
        (∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, majorModelTerm k P N U qa.1 qa.2 β) /
          (Real.log (N:ℝ):ℂ)^2‖ ≤ (U:ℝ)*P/(32*Real.log (N:ℝ)^3))
    (hminor : ‖∫ α in minorSet Q Δ, integrand k P N U α‖ ≤
        (U:ℝ)*P/(32*Real.log (N:ℝ)^3)) :
    0 < (∫ α in (0:ℝ)..1, integrand k P N U α).re := by
  let x : ℂ := ∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ,
    integrand k P N U (ratCenter qa.1 qa.2+β)
  let y : ℂ := ∫ α in minorSet Q Δ, integrand k P N U α
  let z : ℂ := ∑ qa ∈ arcReps Q, ∫ β in (-Δ)..Δ, majorModelTerm k P N U qa.1 qa.2 β
  let l := Real.log (N:ℝ)
  let e := (U:ℝ)*P/(32*l^3)
  have hl : 0 < l := lt_of_lt_of_le zero_lt_one (log_ge_one hN)
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hre : (z/(l:ℂ)^2).re = z.re/l^2 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
  have hzm : 4*e ≤ z.re/l^2 := by
    apply (le_div_iff₀ (pow_pos hl 2)).2
    calc
      _ = (1/4:ℝ)*(U:ℝ)*((P:ℝ)/(2*l)) := by
        dsimp only [e]
        field_simp
        <;> ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmass (by positivity)).trans hmajor
  have hx : z.re/l^2-e ≤ x.re := by
    have hh := (Complex.abs_re_le_norm (x-z/(l:ℂ)^2)).trans hrepl
    rw [Complex.sub_re, hre] at hh
    linarith only [(abs_le.mp hh).1]
  have hy : -e ≤ y.re := (abs_le.mp ((Complex.abs_re_le_norm y).trans hminor)).1
  rw [integral_major_minor hΔ hsize (continuous_integrand k P N U)
    (periodic_integrand k P N U)]
  change 0 < (x+y).re
  rw [Complex.add_re]
  linarith only [he, hzm, hx, hy]

private theorem eventually_mass_at_cutoff {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop, (primeCutoff k N:ℝ)/(2*Real.log (N:ℝ)) ≤
      ((Icc 1 (primeCutoff k N)).filter Nat.Prime).card := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp eventually_prime_mass
  have hk0 : 0 < (k:ℝ) := by positivity
  have ha : 0 < windowExponent/(k:ℝ) := div_pos (by norm_num [windowExponent]) hk0
  filter_upwards [eventually_nat_rpow_ge ha (4*(M:ℝ)), eventually_cutoffs hk] with N hpow hP
  let P := primeCutoff k N
  have hMP : M ≤ P := Nat.le_floor ((le_div_iff₀ (by norm_num)).mpr (by linarith only [hpow]))
  have hPpos : (1:ℝ) < P := lt_of_lt_of_le (by norm_num : (1:ℝ)<4)
    (by exact_mod_cast hP.1)
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<P)
    (show (P:ℝ) ≤ N by exact_mod_cast hP.2.2.2)
  have hratio : (P:ℝ)/(2*Real.log (N:ℝ)) ≤ (P:ℝ)/(2*Real.log (P:ℝ)) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg P)
    · exact mul_pos (by norm_num) (Real.log_pos hPpos)
    · linarith
  exact hratio.trans (hM P hMP)

private theorem eventually_count_pos {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ N : ℕ in atTop,
      0 < (∫ α in (0:ℝ)..1, integrand k (primeCutoff k N) N (halfWindow k N) α).re := by
  have hε : (0:ℝ) < 1/2000 := by norm_num
  obtain ⟨C, hC, hmajor⟩ := major_model_lower hε
  obtain ⟨W, hW, hminor⟩ := minor_integral k hk hε
  filter_upwards [eventually_ge_atTop (4:ℕ), eventually_cutoffs hk,
    eventually_arc_parameters hk, eventually_linear_budget, eventually_minor_linear_margin hk,
    eventually_series_budget C hC hk, eventually_major_budget hk,
    eventually_minor_budget k W hW.le, eventually_mass_at_cutoff hk]
    with N hN hCut hPar hLin hMargin hSer hMajB hMinB hMass
  let P := primeCutoff k N
  let U := halfWindow k N
  let Δ := radius k N
  let Q := denominators N
  let D := dirichletLimit N
  rcases hPar with ⟨hUN, hU, hDN, hQ, hQD, hΔU, hΔ, hΔh, hsize, hΔD, _, _⟩
  have hU1 : 1 ≤ U := by omega
  have hP1 : 1 ≤ P := by have hh : 4 ≤ P := hCut.1; omega
  have hUle : U ≤ N := by omega
  have hlen : ((N+U-(N-U):ℕ):ℝ) = 2*(U:ℝ) := by
    exact_mod_cast (show N+U-(N-U)=2*U by omega)
  have hwhole := hmajor k P N U Q Δ hk (le_refl U) hUle hU hN hQ hΔ hΔh hΔU hSer
  have hrep := major_error (N := N) (U := U) (Q := Q) (Δ := Δ) (P := P) (k := k)
    hUle hΔ (log_ge_one hN) (E := (1+4*Real.pi)*(N:ℝ)^(14/25:ℝ)) (by positivity) (by
      intro qa hqa β hβ
      obtain ⟨hq, hqQ, _, _, hcop⟩ := mem_arcReps.mp hqa
      have hqD : qa.1 ≤ D := hqQ.trans hQD
      have habs : |β| ≤ 1/((qa.1:ℝ)*((D:ℝ)+1)) := by
        apply (le_div_iff₀ (by positivity)).2
        exact (show |β| * ((qa.1:ℝ)*((D:ℝ)+1)) ≤ Δ*(Q:ℝ)*((D:ℝ)+1) by
          rw [mul_assoc]
          gcongr <;> exact_mod_cast hqQ).trans hΔD
      have hrad : |β| * (U:ℝ) ≤ arcScale N := by
        calc
          _ ≤ Δ*(U:ℝ) := mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg U)
          _ = _ := div_mul_cancel₀ _ (by positivity)
      have hA := hLin U qa.1 (qa.2:ℤ) β hU1 hUN hCut.2.2.1 hq hqD (by omega)
        (by simpa using hcop) habs
      exact major_discretize hN hUle hq hrad (by simpa only [ratCenter, Int.cast_natCast] using hA))
  have hm := hminor (N-U) (N+U) P Δ (6*(U:ℝ)/(N:ℝ)^(1/2000:ℝ))
    (minorSet Q Δ) (-(2*(N:ℤ))) (measurable_minorSet Q Δ)
    Set.sdiff_subset (by positivity) (fun α hα =>
      minor_pointwise hN hU1 hUN hCut.2.2.1 (hQ.trans hQD) hDN hMargin hLin hsize hα)
  dsimp only at hm
  rw [hlen] at hm
  have hm' : ‖∫ α in minorSet Q Δ, integrand k P N U α‖ ≤
      (U:ℝ)*P/(32*Real.log (N:ℝ)^3) := by
    simpa only [integrand, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
      hm.trans (hMinB P U hCut.2.2.2 hP1 rfl)
  exact representation_count_pos hN hP1 hU1 hΔ hsize hwhole hMass (hrep.trans (hMajB P)) hm'

end YuAlmostEqual

theorem Conjectures.Goldbach.SynthGm24Yu26AlmostEqualHuaGoldbach17over30 : (letI := Classical.propDecidable;
∀ (k : ℕ) (θ : ℝ), 2 ≤ k → ((17 : ℝ) / 30) < θ → θ ≤ 1 →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N →
      ∃ (p₁ p₂ p₃ : ℕ),
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
        p₁ + p₂ + ((2 * p₃) ^ k) = 2 * N ∧
        |(p₁ : ℝ) - (N : ℝ)| ≤ ((N : ℝ) ^ θ) ∧
        |(p₂ : ℝ) - (N : ℝ)| ≤ ((N : ℝ) ^ θ) ∧
        ((((2 * p₃) ^ k : ℕ) : ℝ) ≤ ((N : ℝ) ^ θ))) := by
  classical
  intro k θ hk hθ _
  have hev := (YuAlmostEqual.eventually_count_pos hk).and
    ((YuAlmostEqual.eventually_cutoffs hk).and (YuAlmostEqual.eventually_arc_parameters hk))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨max 16 n₀, le_max_left _ _, fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from (by norm_num : 1 ≤ 16).trans ((le_max_left _ _).trans hN))
  obtain ⟨hcount, hcut, hparam⟩ := hn₀ N ((le_max_right _ _).trans hN)
  let U := YuAlmostEqual.halfWindow k N
  let P := YuAlmostEqual.primeCutoff k N
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hsum⟩ :=
    YuAlmostEqual.exists_representation_of_integral_pos hcount
  have hUN : U ≤ N := by
    have h := hparam.1
    change 4*U ≤ N at h
    omega
  have hUθ : (U:ℝ) ≤ (N:ℝ)^θ :=
    hcut.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN1 hθ.le)
  have hwin (p : ℕ) (hp : p ∈ Ioc (N-U) (N+U)) : |(p:ℝ)-(N:ℝ)| ≤ (N:ℝ)^θ := by
    obtain ⟨hl, hh⟩ := mem_Ioc.mp hp
    have hlow : ((N-U:ℕ):ℝ) < p := by exact_mod_cast hl
    have hhigh : (p:ℝ) ≤ ((N+U:ℕ):ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub hUN] at hlow
    rw [Nat.cast_add] at hhigh
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hUθ
  have hp₃P : p₃ ≤ P := (mem_Icc.mp (mem_filter.mp hp₃).1).2
  have hpow : ((2*p₃)^k : ℕ) ≤ U :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp₃P) _
  exact ⟨p₁, p₂, p₃, (mem_filter.mp hp₁).2, (mem_filter.mp hp₂).2, (mem_filter.mp hp₃).2,
    hsum, hwin p₁ (mem_filter.mp hp₁).1, hwin p₂ (mem_filter.mp hp₂).1,
    (show ((((2*p₃)^k:ℕ):ℝ)) ≤ U by exact_mod_cast hpow).trans hUθ⟩
