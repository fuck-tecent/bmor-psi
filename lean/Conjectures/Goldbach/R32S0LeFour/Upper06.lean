import Conjectures.Goldbach.R32S0LeFour.Batch13
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper01
import Conjectures.Goldbach.R32S0LeFour.Upper02
import Conjectures.Goldbach.R32S0LeFour.Upper03
import Conjectures.Goldbach.R32S0LeFour.Upper04
import Conjectures.Goldbach.R32S0LeFour.Upper05

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- PatchedModel
noncomputable section
open Real MeasureTheory Finset TernaryGoldbach

namespace GoldbachEnergy

def localModel (N q b : ℕ) (x : ℝ) : ℂ :=
  if q=1 ∧ radius N 1 < x then principalWave N 1 (x-1)
  else principalWave N q (x-(b:ℝ)/q)

def patchedModel (N : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ∑ b ∈ arcNumerators q,
    (arcAtom N q b).indicator (localModel N q b) x

theorem patched_on_atom {N : ℕ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q)
    {x : ℝ} (hx : x ∈ arcAtom N q b) : patchedModel N x = localModel N q b x := by
  classical
  have hr : (2:ℝ)*10^19 ≤ N := by exact_mod_cast hn
  have vanish {r a : ℕ} (hr' : r ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (ha : a ∈ arcNumerators r)
      (hd : (q,b) ≠ (r,a)) : (arcAtom N r a).indicator (localModel N r a) x=0 := by
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (indexed_atoms_disjoint hr hq hb hr' ha hd) hx h) _
  unfold patchedModel
  rw [sum_eq_single_of_mem q hq (fun r hr' hne => sum_eq_zero (fun a ha => vanish hr' ha
    (fun he => hne (congrArg Prod.fst he).symm)))]
  rw [sum_eq_single_of_mem b hb (fun a ha hne => vanish hq ha (fun he => hne (congrArg Prod.snd he).symm)),
    Set.indicator_of_mem hx]

private theorem measure_atom (N : ℝ) (q b : ℕ) : MeasurableSet (arcAtom N q b) := by
  unfold arcAtom; split
  · exact measurableSet_Icc.union measurableSet_Icc
  · exact measurableSet_Icc

theorem integral_major_atoms {N : ℕ} (hn : 2*10^19 ≤ N) {F : ℝ → ℂ}
    (hi : ∀ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ∀ b ∈ arcNumerators q,
      IntegrableOn F (Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b) volume) :
    (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, F x) =
      ∑ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ∑ b ∈ arcNumerators q,
        ∫ x in Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b, F x := by
  classical
  have hr : (2:ℝ)*10^19 ≤ N := by exact_mod_cast hn
  let A := fun q b => Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b
  have hm (q b : ℕ) : MeasurableSet (A q b) := measurableSet_Ioc.inter (measure_atom _ _ _)
  have hd {q r b a : ℕ} (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q)
      (hr' : r ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (ha : a ∈ arcNumerators r) (hne : (q,b) ≠ (r,a)) :
      Disjoint (A q b) (A r a) :=
    (indexed_atoms_disjoint hr hq hb hr' ha hne).mono Set.inter_subset_right Set.inter_subset_right
  rw [major_eq_atoms hr]
  change (∫ x in ⋃ q ∈ _, ⋃ b ∈ arcNumerators q, A q b, F x) = _
  rw [integral_biUnion_finset]
  · apply sum_congr rfl; intro q hq
    apply integral_biUnion_finset
    · exact fun b _ => hm q b
    · intro b hb a ha hne
      exact hd hq hb hq ha (fun e => hne (congrArg Prod.snd e))
    · exact hi q hq
  · exact fun q _ => (arcNumerators q).measurableSet_biUnion (fun b _ => hm q b)
  · intro q hq r hr' hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hb,hx⟩ := Set.mem_iUnion.mp hb
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ha,hy⟩ := Set.mem_iUnion.mp ha
    exact Set.disjoint_left.mp (hd hq hb hr' ha (fun e => hne (congrArg Prod.fst e))) hx hy
  · exact fun q hq => integrableOn_finset_iUnion.mpr (hi q hq)

end GoldbachEnergy
end

-- MajorIdentity
noncomputable section
open Real MeasureTheory Finset TernaryGoldbach

namespace GoldbachEnergy

private def modelCube (N q b : ℕ) (x : ℝ) := localModel N q b x ^ 3 * e (-(N*x))
private def patchedCube (N : ℕ) (x : ℝ) := patchedModel N x ^ 3 * e (-(N*x))

private theorem measurable_atom' (N : ℝ) (q b : ℕ) : MeasurableSet (arcAtom N q b) := by
  unfold arcAtom; split
  · exact measurableSet_Icc.union measurableSet_Icc
  · exact measurableSet_Icc

private theorem integrable_modelCube {N : ℕ} (hn : 0<N) (q b : ℕ) {u v : ℝ} :
    IntegrableOn (modelCube N q b) (Set.Ioc u v) volume := by
  classical
  let s := {x : ℝ | q=1 ∧ radius N 1 < x}
  have hs : MeasurableSet s := by
    by_cases h : q=1
    · rw [show s = Set.Ioi (radius N 1) by ext x; simp only [s,Set.mem_ofPred_eq,h,true_and,Set.mem_Ioi]]
      exact measurableSet_Ioi
    · simp [s,h]
  have h : modelCube N q b = s.piecewise (translatedCube N 1 1) (translatedCube N q ((b:ℝ)/q)) := by
    funext x; by_cases hx : x∈s <;> simp [modelCube,localModel,translatedCube,s,Set.piecewise] at hx ⊢
  rw [h]
  exact Integrable.piecewise hs.nullMeasurableSet ((continuous_translatedCube hn 1 1).integrableOn_Ioc.integrableOn)
    ((continuous_translatedCube hn q _).integrableOn_Ioc.integrableOn)

set_option maxHeartbeats 12000000 in
private theorem model_atom_integral {N : ℕ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q) :
    (∫ x in Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b, modelCube N q b x) =
    e (-(N*((b:ℝ)/q)))* ∫ x in Set.Ioc (-radius N q) (radius N q), localCube N q x := by
  have hr : (2:ℝ)*10^19 ≤ N := by exact_mod_cast hn
  have hn0 : 0<N := by omega
  have hR := radius_nonneg (le_trans (by norm_num) hr : (1:ℝ)≤N) q
  by_cases h : q=1
  · subst q
    have hb0 : b < 1 := mem_range.mp (mem_filter.mp hb).1
    have : b=0 := by omega
    subst b
    simp only [Nat.cast_zero,zero_div,mul_zero,neg_zero,e_zero,one_mul,endpoint_atom_period hr]
    let R := radius N 1
    have hsmall : R < 1/2 := radius_one_small hr
    have hdis : Disjoint (Set.Ioc 0 R) (Set.Icc (1-R) 1) := by
      exact Set.disjoint_left.mpr fun x hx hy => by linarith [hx.2,hy.1]
    rw [setIntegral_union hdis measurableSet_Icc (integrable_modelCube hn0 1 0)
      ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (integrable_modelCube hn0 1 0)),integral_Icc_eq_integral_Ioc]
    convert endpoint_halves hR hn0 using 1
    apply congrArg₂ (fun z w : ℂ => z+w)
    · apply setIntegral_congr_fun measurableSet_Ioc; intro x hx
      have he : ¬radius N 1 < x := not_lt.mpr hx.2
      simp [modelCube,localModel,translatedCube,he]
    · apply setIntegral_congr_fun measurableSet_Ioc; intro x hx
      have hh : radius N 1 < x := by dsimp [R] at hsmall; linarith [hx.1]
      simp [modelCube,localModel,translatedCube,hh]
  · rw [interior_atom_period hr hq hb h,arcAtom,if_neg h,integral_Icc_eq_integral_Ioc]
    simp only [modelCube,localModel,h,false_and,if_false]
    simpa only [← sub_eq_add_neg,translatedCube] using
      (translated_integral (lo := -radius N q) (hi := radius N q) (by linarith) N q ((b:ℝ)/q))

private theorem patched_atom {N : ℕ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q) :
    Set.EqOn (patchedCube N) (modelCube N q b) (Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b) := by
  intro x hx; simp only [patchedCube,modelCube,patched_on_atom hn hq hb hx.2]

private theorem patched_atom_integrable {N : ℕ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q) :
    IntegrableOn (patchedCube N) (Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b) volume :=
  ((integrable_modelCube (by omega : 0<N) q b).mono_set Set.inter_subset_left).congr_fun
    (patched_atom hn hq hb).symm (measurableSet_Ioc.inter (measurable_atom' _ _ _))

theorem patched_model_identity {N : ℕ} (hn : 2*10^19 ≤ N) :
    (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, (patchedModel N x)^3*e (-(N*x))) = restrictedModel N := by
  classical
  change (∫ x in _, patchedCube N x) = _
  rw [integral_major_atoms hn (fun _ hq _ hb => patched_atom_integrable hn hq hb)]
  unfold restrictedModel
  apply sum_congr rfl; intro q hq
  unfold centrePhase; rw [sum_mul]
  have he : arcNumerators q = (range q).filter (fun b => Nat.Coprime b q) := by
    unfold arcNumerators; ext b; simp [Nat.coprime_comm]
  rw [← he]
  apply sum_congr rfl; intro b hb
  rw [setIntegral_congr_fun (measurableSet_Ioc.inter (measurable_atom' _ _ _)) (patched_atom hn hq hb)]
  exact model_atom_integral hn hq hb

theorem major_of_local_errors {N : ℕ} (hn : 2*10^19 ≤ N)
    (he : ∀ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ∀ b ∈ arcNumerators q,
      ∀ x ∈ Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b, ‖wave N x-localModel N q b x‖ ≤ 0.001*N/Real.log N) :
    (restrictedModel N).re - 0.0032*(N:ℝ)^2 ≤
      (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N x).re := by
  have hr : (2:ℝ)*10^19 ≤ N := by exact_mod_cast hn
  apply major_from_pointwise hn _ _ _ (patched_model_identity hn)
  · intro x hx
    rw [major_eq_atoms hr] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨q,hq,b,hb,hx⟩ := hx
    rw [patched_on_atom hn hq hb hx.2]
    exact he q hq b hb x hx
  · rw [major_eq_atoms hr]
    apply integrableOn_finset_iUnion.mpr; intro q hq
    exact integrableOn_finset_iUnion.mpr fun b hb => patched_atom_integrable hn hq hb

end GoldbachEnergy
end

-- TernaryGoldbach.Explicit.GammaBounds
noncomputable section
open Complex hiding integral_rpow_mul_exp_neg_mul_rpow
open MeasureTheory Set
open scoped Real

namespace TernaryGoldbach.Explicit

theorem Gr_zero_zero_eq (s : ℂ) (hs : -2 < s.re) :
    Gr s 0 0 = (1 / 2 : ℂ) * (2 : ℂ) ^ ((s + 2) / 2) * Complex.Gamma ((s + 2) / 2) := by
  rw [← mellin_fδ]

  have e1 : fδ 0 = fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • ((Real.exp (-(t ^ (2 : ℝ)) / 2) : ℝ) : ℂ) := by
    ext t
    simp only [fδ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul,
      Real.rpow_two]
    push_cast
    rw [Complex.cpow_two]
  rw [e1, mellin_cpow_smul, mellin_comp_rpow (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) _ 2, abs_two]
  have e3 : (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) =
      fun v => ((Real.exp (-((1 / 2 : ℝ) * v)) : ℝ) : ℂ) := by
    ext v; congr 2; ring
  rw [e3, mellin_comp_mul_left (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) _ (by norm_num),
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by simp; linarith)]
  have h2 : ((1 / 2 : ℝ) : ℂ) ^ (-((s + 2) / ((2:ℝ) : ℂ))) = (2 : ℂ) ^ ((s + 2) / 2) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      Complex.inv_cpow _ _ (by
        have : (2:ℂ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
        rw [this]; exact Real.pi_ne_zero.symm), Complex.cpow_neg, inv_inv]
    norm_num
  simp only [smul_eq_mul, Complex.real_smul]
  rw [h2]
  push_cast
  ring

theorem norm_Gamma_le_rot {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) :
    ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re) := by
  set s := 2 * a - 2 with hs
  have hsre : s.re = 2 * a.re - 2 := by simp [hs]
  have hsim : s.im = 2 * a.im := by simp [hs]
  have hs2 : -2 < s.re := by rw [hsre]; linarith
  have hsa : (s + 2) / 2 = a := by rw [hs]; ring
  have hG := Gr_zero_zero_eq s hs2
  rw [hsa] at hG
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  set θ : ℝ := if 0 ≤ s.im then φ / 2 else -(φ / 2) with hθ
  have habs : |θ| = φ / 2 := by rw [hθ]; split_ifs <;> simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ φ / 2)]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by linarith) h
    · push Not at h; nlinarith
  have hcos2 : Real.cos (2 * θ) = Real.cos φ := by
    rw [hθ]; split_ifs
    · congr 1; ring
    · rw [show 2 * -(φ / 2) = -φ by ring, Real.cos_neg]
  have hrot := norm_Gr_le s 0 (θ := θ) (by rw [habs]; linarith) hs2 hsg
  rw [habs, hcos2] at hrot
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hrot

  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s.re + 1) (b := Real.cos φ / 2)
    (by norm_num) (by linarith) (by positivity)
  have e : ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ 2) =
      ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ (2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Real.rpow_two]
  rw [e, hint] at hrot
  have hq : (s.re + 1 + 1) / 2 = a.re := by rw [hsre]; ring
  rw [hq, hsim, abs_mul, abs_two] at hrot

  have h2a : ‖(2:ℂ) ^ a‖ = (2:ℝ) ^ a.re := by
    have := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) a
    simpa using this
  rw [hG, norm_mul, norm_mul, h2a] at hrot
  have h2x : 0 < (2:ℝ) ^ a.re := by positivity
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm] at hrot
  have hrpow : (Real.cos φ / 2) ^ (-(s.re + 1 + 1) / 2) = (Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re := by
    rw [show -(s.re + 1 + 1) / 2 = -a.re by rw [hsre]; ring, Real.div_rpow hcos.le (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  rw [hrpow] at hrot
  have hφe : φ / 2 * (2 * |a.im|) = φ * |a.im| := by ring
  rw [hφe] at hrot

  have : (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖ ≤
      (1 / 2) * (2:ℝ) ^ a.re * (Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) := by
    calc (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖
        ≤ Real.exp (-(φ * |a.im|)) * ((Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re * (1 / 2) * Real.Gamma a.re) :=
          hrot
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (by positivity)

end TernaryGoldbach.Explicit
end

-- ComplexRate
noncomputable section
open MeasureTheory Complex Set TernaryGoldbach.Explicit
open scoped Real

namespace GoldbachEnergy

def lapWeight (z : ℂ) (u : ℝ) : ℂ := Complex.exp (-z*u)

theorem scaled_lapWeight (s z : ℂ) {c : ℝ} (hc : 0<c) :
    mellin (lapWeight ((c:ℂ)*z)) s = (c:ℂ)^(-s) * mellin (lapWeight z) s := by
  have he : lapWeight ((c:ℂ)*z) = fun t => lapWeight z (c*t) := by
    ext t; unfold lapWeight; push_cast; congr 1; ring
  rw [he, mellin_comp_mul_left _ _ hc,smul_eq_mul]

private theorem rotated_lapWeight (s : ℂ) (θ : ℝ) :
    Gr (2*s-2) 0 (θ/2) =
      Complex.exp ((θ:ℂ)*I*s) *
      (((2:ℂ)⁻¹*((1/2:ℝ):ℂ)^(-s))*mellin (lapWeight (Complex.exp ((θ:ℂ)*I))) s) := by
  let f := lapWeight (((1/2:ℝ):ℂ)*Complex.exp ((θ:ℂ)*I))
  have h := mellin_comp_rpow f (2*s) 2
  rw [abs_two,Complex.real_smul, show (2*s)/((2:ℝ):ℂ) = s by push_cast; ring] at h
  calc _ = Complex.exp ((θ:ℂ)*I*s) * mellin (fun r => f (r^(2:ℝ))) (2*s) := by
         rw [Gr,mellin, ←integral_const_mul]
         apply setIntegral_congr_fun measurableSet_Ioi
         intro r _
         simp only [Jr,Complex.ofReal_zero, mul_zero,zero_mul,add_zero,smul_eq_mul,
           f,lapWeight,Real.rpow_two]
         push_cast
         rw [show 2*s-2+1=2*s-1 by ring, show 2*s-2+2=2*s by ring,
           show (θ:ℂ)/2*I*(2*s)=(θ:ℂ)*I*s by ring,
           show 2*((θ:ℂ)/2)*I=(θ:ℂ)*I by ring]
         rw [show -(r:ℂ)^2 * Complex.exp ((θ:ℂ)*I)/2 =
           -((1/2:ℂ)*Complex.exp ((θ:ℂ)*I))*r^2 by ring]
         ring
       _ = _ := by
         rw [h, show mellin f s = _ from scaled_lapWeight s _ (by norm_num : (0:ℝ)<1/2)]
         push_cast; ring

private theorem mellin_lap_one {s : ℂ} (hs : 0<s.re) :
    mellin (lapWeight 1) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral_eq_mellin]
  congr 1
  funext t
  simp [lapWeight]

set_option maxHeartbeats 12000000 in
theorem mellin_lap_polar {s : ℂ} (hs : 0<s.re) (θ : ℝ) (hθ : |θ|<Real.pi/2)
    {c : ℝ} (hc : 0<c) :
    mellin (lapWeight ((c:ℂ)*Complex.exp ((θ:ℂ)*I))) s =
    (c:ℂ)^(-s)*Complex.exp (-((θ:ℂ)*I*s))*Complex.Gamma s := by
  have h := Gr_eq (2*s-2) 0 (θ := θ/2) (by rw [abs_div,abs_two]; linarith)
    (by simp; linarith)
  have h0 := rotated_lapWeight s 0
  simp only [zero_div] at h0
  rw [rotated_lapWeight, h0] at h
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at h
  rw [mellin_lap_one hs] at h
  let A := (2:ℂ)⁻¹*((1/2:ℝ):ℂ)^(-s)
  have hA : A ≠ 0 := by
    dsimp [A]; exact mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
  have he := Complex.exp_ne_zero ((θ:ℂ)*I*s)
  rw [scaled_lapWeight s _ hc,Complex.exp_neg,mul_assoc]
  apply congrArg (fun z : ℂ => (c:ℂ)^(-s)*z)
  field_simp [he]
  apply mul_left_cancel₀ hA
  change Complex.exp ((θ:ℂ)*I*s)*(A*mellin (lapWeight (Complex.exp ((θ:ℂ)*I))) s) = A*Complex.Gamma s at h
  linear_combination h

end GoldbachEnergy
end

-- CriticalGamma
noncomputable section
open Real Complex
open scoped ComplexConjugate

namespace GoldbachEnergy

def critical (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I

theorem critical_gamma_sq (t : ℝ) :
    ‖Complex.Gamma (critical t)‖^2 = π / Real.cosh (π*t) := by
  let s := critical t
  have hs : 1-s = conj s := by apply Complex.ext <;> simp [s,critical] <;> ring
  have hr := Complex.Gamma_mul_Gamma_one_sub s
  rw [hs,Complex.Gamma_conj,Complex.mul_conj, ← Complex.sq_norm] at hr
  have hp : (π:ℂ)*s = (π:ℂ)/2 + ((π*t:ℝ):ℂ)*I := by dsimp [s,critical]; push_cast; ring
  rw [hp,Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I] at hr
  simp only [one_mul,zero_mul,add_zero, ← Complex.ofReal_cosh] at hr
  exact_mod_cast hr

theorem critical_gamma_norm (t : ℝ) :
    ‖Complex.Gamma (critical t)‖ ≤ Real.sqrt (2*π) * Real.exp (-(π*|t|/2)) := by
  have hx : 0 < Real.cosh (π*t) := Real.cosh_pos _
  have hc : Real.exp (π*|t|) ≤ 2*Real.cosh (π*t) := by
    rw [← Real.cosh_abs (π*t),abs_mul,abs_of_pos Real.pi_pos,Real.cosh_eq]
    linarith [Real.exp_pos (-(π*|t|))]
  have hh : π / Real.cosh (π*t) ≤ 2*π / Real.exp (π*|t|) := by
    rw [div_le_div_iff₀ hx (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hc Real.pi_pos.le]
  have he : Real.exp (-(π*|t|/2))^2 = 1/Real.exp (π*|t|) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (2:ℝ)*(-(π*|t|/2)) = -(π*|t|) by ring, Real.exp_neg, one_div]
  have hsq : (Real.sqrt (2*π)*Real.exp (-(π*|t|/2)))^2 = 2*π/Real.exp (π*|t|) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),he]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by rw [critical_gamma_sq,hsq]; exact hh)

theorem critical_gamma_rate (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.Gamma (critical t) * z ^ (-critical t)‖ ≤
      (Real.sqrt (2*π)/Real.sqrt ‖z‖) * Real.exp (-((π/2-|z.arg|)*|t|)) := by
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hz]
  have hre : (-critical t).re = -(1/2:ℝ) := by simp [critical]
  have him : (-critical t).im = -t := by simp [critical]
  rw [hre,him,Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, mul_neg, Real.exp_neg,div_inv_eq_mul]
  have he := Real.exp_le_exp.mpr ((le_abs_self (z.arg*t)).trans (by rw [abs_mul]))
  calc _ ≤ (Real.sqrt (2*π)*Real.exp (-(π*|t|/2))) * ((Real.sqrt ‖z‖)⁻¹*Real.exp (|z.arg| *|t|)) :=
          mul_le_mul (critical_gamma_norm t) (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
       _ = _ := by
         rw [show -((π/2-|z.arg|)*|t|) = -(π*|t|/2)+|z.arg| *|t| by ring,Real.exp_add]
         ring

end GoldbachEnergy
end

-- RegularizedWave
noncomputable section
open Real ArithmeticFunction MeasureTheory Filter Asymptotics TernaryGoldbach Set
open scoped Topology ArithmeticFunction

namespace GoldbachEnergy

def cancelledWeight (N δ : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (((-1:ℂ) + ((2*π*δ:ℝ):ℂ)*Complex.I)*t) - Complex.exp ((-(N:ℂ))*t)

private theorem cont_weight (N δ : ℝ) : Continuous (cancelledWeight N δ) := by
  unfold cancelledWeight; fun_prop

private theorem weight_at_zero (N δ : ℝ) : cancelledWeight N δ 0 = 0 := by simp [cancelledWeight]

private theorem weight_bot (N δ : ℝ) :
    cancelledWeight N δ =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-1:ℝ)) := by
  have h : DifferentiableAt ℝ (cancelledWeight N δ) 0 := by unfold cancelledWeight; fun_prop
  have hh := h.hasDerivAt.isBigO_sub.mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa [weight_at_zero] using hh

private theorem weight_top {N : ℝ} (hN : 1 ≤ N) (δ : ℝ) :
    cancelledWeight N δ =O[atTop] fun t : ℝ => Real.exp (-1*t) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have he := Real.exp_le_exp.mpr (show -N*t ≤ -1*t by nlinarith only [mul_le_mul_of_nonneg_right hN ht])
  apply (norm_sub_le _ _).trans
  simp [Complex.norm_exp,Complex.mul_re,abs_of_pos (Real.exp_pos _)] at ⊢
  simp only [neg_mul,one_mul] at he
  linarith

theorem cancelled_mellin {N : ℝ} (hn : 1 ≤ N) (δ : ℝ) {s : ℂ} (hs : -1 < s.re) :
    MellinConvergent (cancelledWeight N δ) s ∧ DifferentiableAt ℂ (mellin (cancelledWeight N δ)) s := by
  have hc : LocallyIntegrableOn (cancelledWeight N δ) (Ioi 0) volume := (cont_weight N δ).continuousOn.locallyIntegrableOn (K := Ioi 0) measurableSet_Ioi
  exact ⟨mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := -1) one_pos hc (weight_top hn δ) (weight_bot N δ) hs,
    mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := -1) one_pos hc (weight_top hn δ) (weight_bot N δ) hs⟩

def cancelledSum (N α r : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n:ℂ) * cancelledWeight N (N*(α-r)) (n/N) * e (n*r)

private theorem wave_summand_summable {N : ℝ} (hN : 0<N) (α : ℝ) :
    Summable (fun n : ℕ => (amp N n:ℂ)*e (n*α)) := by
  apply Summable.of_norm
  have ha (n : ℕ) : |amp N n| = amp N n := abs_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le)
  simpa [norm_mul,norm_e,Real.norm_eq_abs,ha] using amp_summable N hN

set_option maxHeartbeats 12000000 in
private theorem cancelled_summand {N : ℝ} (hn : 0<N) (α r : ℝ) (n : ℕ) :
    (Λ n:ℂ)*cancelledWeight N (N*(α-r)) (n/N)*e (n*r) =
    (amp N n:ℂ)*e (n*α) - (amp 1 n:ℂ)*e (n*r) := by
  have hz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cancelledWeight amp e
  push_cast
  rw [mul_sub,sub_mul]
  simp only [div_one, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg]
  simp_rw [mul_assoc]
  apply congrArg₂ (fun z w : ℂ => z-w)
  · apply congrArg (fun z : ℂ => (Λ n:ℂ)*z)
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hz]; ring
  · congr 2
    field_simp [hz]

theorem wave_sub_unit {N : ℝ} (hn : 0<N) (α r : ℝ) :
    cancelledSum N α r = wave N α - wave 1 r := by
  unfold cancelledSum wave
  simp_rw [cancelled_summand hn]
  exact (wave_summand_summable hn α).tsum_sub (wave_summand_summable zero_lt_one r)

theorem norm_wave_one (r : ℝ) : ‖wave 1 r‖ ≤ 6 := by
  let b := Real.exp (-(1/2:ℝ))
  have hb : 0 ≤ b := (exp_pos _).le
  have hb' : b ≤ 2/3 := by
    dsimp [b]; rw [Real.exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp (1/2)]
  have hlt : b < 1 := by linarith
  have hg := (summable_geometric_of_lt_one hb hlt).mul_left 2
  unfold wave
  apply (norm_tsum_le_tsum_norm (wave_summand_summable zero_lt_one r).norm).trans
  calc _ ≤ ∑' n : ℕ, 2*b^n := by
         apply (wave_summand_summable zero_lt_one r).norm.tsum_le_tsum _ hg
         intro n
         simp only [norm_mul,norm_e,mul_one,Complex.norm_real,Real.norm_eq_abs,
           abs_of_nonneg (show 0≤amp 1 n from mul_nonneg vonMangoldt_nonneg (exp_pos _).le)]
         have hl : Λ n ≤ (n:ℝ) := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
         have he := Real.add_one_le_exp ((n:ℝ)/2)
         have hu : Λ n ≤ 2*Real.exp ((n:ℝ)/2) := by linarith
         unfold amp; rw [div_one]
         apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq
         dsimp [b]; rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
         congr 2; ring
       _ ≤ 6 := by
         rw [tsum_mul_left,tsum_geometric_of_lt_one hb hlt]
         rw [mul_inv_le_iff₀ (by linarith)]
         linarith

end GoldbachEnergy
end

-- RegularizedMellin
noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace GoldbachEnergy

theorem mellin_lap_rate {z s : ℂ} (hz : 0<z.re) (hs : 0<s.re) :
    mellin (lapWeight z) s = z^(-s)*Complex.Gamma s := by
  have hz0 : z ≠ 0 := by rintro rfl; simpa using hz
  have hn := norm_pos_iff.mpr hz0
  have h := mellin_lap_polar hs z.arg (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)) hn
  rw [Complex.norm_mul_exp_arg_mul_I] at h
  rw [h,Complex.cpow_def_of_ne_zero (show (‖z‖:ℂ) ≠ 0 by exact_mod_cast hn.ne'),
    Complex.cpow_def_of_ne_zero hz0, ← Complex.ofReal_log hn.le, ← Complex.exp_add]
  congr 2
  rw [Complex.log]
  ring

private theorem convergent_lap {z s : ℂ} (hz : 0<z.re) (hs : 0<s.re) :
    MellinConvergent (lapWeight z) s := by
  have hc : Continuous (lapWeight z) := by unfold lapWeight; fun_prop
  apply mellinConvergent_of_isBigO_rpow_exp (a := z.re) (b := 0) hz
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi) _ _ hs
  · apply IsBigO.of_bound 1
    filter_upwards with t
    simp [lapWeight,Complex.norm_exp,Complex.mul_re,abs_of_pos (Real.exp_pos _),neg_mul]
  · apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Ioi (0:ℝ))
    simp [lapWeight,Complex.norm_exp,Complex.mul_re]
    exact mul_nonneg hz.le (le_of_lt ht)

def twistRate (δ : ℝ) : ℂ := 1-((2*π*δ:ℝ):ℂ)*I

theorem cancelled_mellin_right {N : ℝ} (hn : 1≤N) (δ : ℝ) {s : ℂ} (hs : 0<s.re) :
    mellin (cancelledWeight N δ) s =
    (twistRate δ^(-s)-(N:ℂ)^(-s))*Complex.Gamma s := by
  have hN : 0<N := by linarith
  have hz : 0<(twistRate δ).re := by simp [twistRate]
  have he : cancelledWeight N δ = fun t => lapWeight (twistRate δ) t-lapWeight (N:ℂ) t := by
    funext t; simp only [cancelledWeight,lapWeight,twistRate,neg_sub]; congr 3 <;> ring
  rw [he, show mellin (fun t => lapWeight (twistRate δ) t-lapWeight (N:ℂ) t) s =
      mellin (lapWeight (twistRate δ)) s - mellin (lapWeight (N:ℂ)) s by
        simp only [mellin,smul_sub]
        exact integral_sub (convergent_lap hz hs) (convergent_lap (by simpa using hN) hs),
    mellin_lap_rate hz hs, mellin_lap_rate (by simpa using hN) hs]
  ring

theorem cancelled_mellin_strip {N : ℝ} (hn : 1≤N) (δ : ℝ) {s : ℂ} (hs : -1<s.re) :
    s*mellin (cancelledWeight N δ) s =
    (twistRate δ^(-s)-(N:ℂ)^(-s))*Complex.Gamma (s+1) := by
  let U := {u : ℂ | -1 < u.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconnected : IsPreconnected U :=
    (convex_halfSpace_re_gt (-1:ℝ)).isPreconnected
  let f := fun u : ℂ => u*mellin (cancelledWeight N δ) u
  let g := fun u : ℂ => (twistRate δ^(-u)-(N:ℂ)^(-u))*Complex.Gamma (u+1)
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by linarith)
  have hz : twistRate δ ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [twistRate] at hh
  have hf : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro u hu
    exact (differentiableAt_id.mul (cancelled_mellin hn δ hu).2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro u hu
    have hg' := Complex.differentiableAt_Gamma (s := u+1) (fun n he => by
      have hh := congrArg Complex.re he
      simp at hh
      change -1<u.re at hu
      linarith [Nat.cast_nonneg (α := ℝ) n])
    apply DifferentiableAt.differentiableWithinAt
    dsimp only [g]
    apply DifferentiableAt.mul _ (hg'.comp u (differentiableAt_id.add_const 1))
    exact ((differentiableAt_id.neg).const_cpow (Or.inl hz)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hN))
  have hfg : f =ᶠ[𝓝 (1:ℂ)] g := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))] with u (hu : 0<u.re)
    have hnz : u ≠ 0 := by rintro rfl; simpa using hu
    dsimp [f,g]
    rw [cancelled_mellin_right hn δ hu, Complex.Gamma_add_one _ hnz]
    ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconnected (show (1:ℂ) ∈ U by norm_num [U]) hfg hs

end GoldbachEnergy
end

-- AdmissibleWave
noncomputable section
open Complex Real Set TernaryGoldbach.Explicit

namespace GoldbachEnergy

private theorem strip_rate {z s : ℂ} (hz : 1 ≤ ‖z‖) (hs : -1/2 ≤ s.re) :
    ‖z ^ (-s)‖ ≤ Real.sqrt ‖z‖ * Real.exp (|z.arg| * |s.im|) := by
  have hz' : z ≠ 0 := by rintro rfl; norm_num at hz
  rw [Complex.norm_cpow_of_ne_zero hz', Complex.neg_re,Complex.neg_im,mul_neg,
    Real.exp_neg,div_inv_eq_mul,Real.sqrt_eq_rpow]
  apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hz (by linarith))
    (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  simpa only [abs_mul] using le_abs_self (z.arg*s.im)

private theorem gamma_strip {φ : ℝ} (hφ : 0 ≤ φ) (hπ : φ < π/2) :
    ∃ B ≥ (0:ℝ), ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 3/2 →
      ‖Complex.Gamma (s+1)‖ ≤ B*Real.exp (-(φ*|s.im|)) := by
  let f := fun x : ℝ => Real.Gamma x*(Real.cos φ)^(-x)
  have hp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hπ⟩
  have hf : ContinuousOn f (Icc (1/2:ℝ) (5/2)) := by
    apply ContinuousOn.mul
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx => by
        have := hx.1; exact (show 0<x by linarith))
    · exact ((Real.continuous_const_rpow hp.ne').comp continuous_neg).continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max 0 B,le_max_left _ _,fun s h1 h2 => ?_⟩
  have hmem : (s+1).re ∈ Icc (1/2:ℝ) (5/2) := by
    simp only [Complex.add_re,Complex.one_re]; constructor <;> linarith
  have hb : f (s+1).re ≤ max 0 B :=
    (le_abs_self _).trans ((hB _ hmem).trans (le_max_right _ _))
  have h := norm_Gamma_le_rot (a := s+1) (by linarith [hmem.1]) hφ hπ
  simp only [Complex.add_im,Complex.one_im,add_zero] at h
  calc _ ≤ _ := h
       _ = f (s+1).re * Real.exp (-(φ*|s.im|)) := by dsimp [f]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

private theorem bounded_middle {N : ℝ} (hN : 1≤N) (δ c : ℝ) :
    ∃ B : ℝ, ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 3/2 → |s.im| ≤ 1 →
    ‖mellin (cancelledWeight N δ) s‖*Real.exp (c*|s.im|) ≤ B := by
  let V := (Icc (-1/2:ℝ) (3/2)) ×ˢ (Icc (-1:ℝ) 1)
  let Z := fun p : ℝ × ℝ => (p.1:ℂ) + (p.2:ℂ)*I
  have hZ : Continuous Z := by dsimp [Z]; fun_prop
  let F := fun p : ℝ × ℝ => ‖mellin (cancelledWeight N δ) (Z p)‖*Real.exp (c*|p.2|)
  have hF : ContinuousOn F V := by
    apply ContinuousOn.mul
    · intro p hp
      have hre : -1 < (Z p).re := by
        have hh : -1/2 ≤ p.1 := hp.1.1
        simp [Z]; linarith
      exact (((cancelled_mellin hN δ hre).2.continuousAt.comp hZ.continuousAt).norm).continuousWithinAt
    · fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine ⟨B,fun s h1 h2 ht => ?_⟩
  have h := (le_abs_self _).trans (hB (s.re,s.im) ⟨⟨h1,h2⟩,abs_le.mp ht⟩)
  simpa [F,Z] using h

theorem good_cancelled_weight {N : ℝ} (hN : 1 ≤ N) (δ : ℝ) :
    ∃ K c : ℝ, GoodSmoothing (cancelledWeight N δ) K c := by
  let z := twistRate δ
  let a := |z.arg|
  have hz : 1 ≤ ‖z‖ := by simpa [z,twistRate] using Complex.abs_re_le_norm z
  have hangle : a < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < z.re by simp [z,twistRate]))
  let c := (π/2-a)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have ha : 0 ≤ a := abs_nonneg _
  obtain ⟨B,hB,hgamma⟩ := gamma_strip (φ := a+c) (by linarith) (by dsimp [c]; linarith)
  obtain ⟨D,hD⟩ := bounded_middle hN δ c
  let A := Real.sqrt ‖z‖ + Real.sqrt N
  refine ⟨max D (A*B),c,?_,(cancelled_mellin hN δ (by norm_num)).1,
    fun s hs => (cancelled_mellin hN δ hs).2,hc,?_⟩
  · intro y _; unfold cancelledWeight; fun_prop
  intro s h1 h2
  by_cases ht : |s.im| ≤ 1
  · rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (hD s h1 h2 ht).trans (le_max_left _ _)
  have hsn : 1 ≤ ‖s‖ := (le_of_not_ge ht).trans (Complex.abs_im_le_norm _)
  have hN' : 1 ≤ ‖(N:ℂ)‖ := by simpa [abs_of_nonneg (show 0≤N by linarith)] using hN
  have he : 1 ≤ Real.exp (a*|s.im|) := Real.one_le_exp (mul_nonneg ha (abs_nonneg _))
  have hrate := strip_rate (s := s) hN' h1
  simp [Complex.arg_ofReal_of_nonneg (show 0≤N by linarith),
    abs_of_nonneg (show 0≤N by linarith)] at hrate
  have hsub : ‖z^(-s)-(N:ℂ)^(-s)‖ ≤ A*Real.exp (a*|s.im|) := by
    apply (norm_sub_le _ _).trans
    dsimp only [A]; rw [add_mul]
    exact add_le_add (strip_rate hz h1) (hrate.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) he))
  have h := congrArg norm (cancelled_mellin_strip hN δ (s := s) (by linarith))
  simp only [norm_mul] at h
  calc ‖mellin (cancelledWeight N δ) s‖ ≤ ‖s‖*‖mellin (cancelledWeight N δ) s‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hsn
       _ = _ := h
       _ ≤ (A*Real.exp (a*|s.im|))*(B*Real.exp (-((a+c)*|s.im|))) :=
          mul_le_mul hsub (hgamma s h1 h2) (norm_nonneg _) (by dsimp [A]; positivity)
       _ = (A*B)*Real.exp (-(c*|s.im|)) := by
          rw [show -(c*|s.im|) = a*|s.im| + -((a+c)*|s.im|) by ring,Real.exp_add]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end GoldbachEnergy
end

-- CharacterFormula
noncomputable section
open Real Complex MeasureTheory Filter Set TernaryGoldbach.Explicit
open scoped Topology

namespace GoldbachEnergy

theorem cancelled_character_formula {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {N : ℝ} (hN : 1 ≤ N) (δ : ℝ) :
    ∃ T : ℕ → ℝ, (∀ k : ℕ, T k ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2)) ∧
      Tendsto (fun k => ∑ u ∈ zerosRect χ (T k),
        (multRect χ (T k) u : ℂ)*(mellin (cancelledWeight N δ) u*(N:ℂ)^u))
        atTop (𝓝 (-SsumG χ (cancelledWeight N δ) N -
          (1/(2*π):ℂ)*∫ y : ℝ, hIntG χ (cancelledWeight N δ) N
            (((-1/2:ℝ):ℂ)+y*I))) := by
  obtain ⟨K,c,h⟩ := good_cancelled_weight hN δ
  exact explicit_formula_gen hp hχ h (by linarith)

theorem critical_gamma_signed (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖Complex.Gamma (critical t)*z^(-critical t)‖ ≤
      Real.sqrt (2*π)/Real.sqrt ‖z‖ * Real.exp (-(π*|t|/2)+z.arg*t) := by
  rw [norm_mul,Complex.norm_cpow_of_ne_zero hz]
  have hre : (-critical t).re = -(1/2:ℝ) := by simp [critical]
  have him : (-critical t).im = -t := by simp [critical]
  rw [hre,him,Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow,mul_neg,
    Real.exp_neg,div_inv_eq_mul,Real.exp_add]
  calc _ ≤ (Real.sqrt (2*π)*Real.exp (-(π*|t|/2)))*((Real.sqrt ‖z‖)⁻¹*Real.exp (z.arg*t)) :=
          mul_le_mul_of_nonneg_right (critical_gamma_norm t) (by positivity)
       _ = _ := by ring

end GoldbachEnergy
end

-- TernaryGoldbach.Explicit.LGrowthPoly
noncomputable section
open Complex hiding integral_rpow_mul_exp_neg_mul_rpow
open MeasureTheory Set
open scoped Real

namespace TernaryGoldbach.Explicit

theorem sin_ge_four_fifths {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 4 / 5 * ε ≤ Real.sin ε := by
  have h := Real.sin_bound (x := ε) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  have h2 : ε ^ 2 ≤ 1 := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h5 : ε ^ 5 ≤ ε := by nlinarith [pow_nonneg h0 4]
  nlinarith

theorem angle_facts (t : ℝ) :
    0 ≤ π / 2 - 1 / (|t| + 1) ∧ π / 2 - 1 / (|t| + 1) < π / 2 ∧
      4 / (5 * (|t| + 1)) ≤ Real.cos (π / 2 - 1 / (|t| + 1)) ∧
      (π / 2 - (π / 2 - 1 / (|t| + 1))) * |t| ≤ 1 := by
  have ht : 0 < |t| + 1 := by positivity
  have hε0 : 0 < 1 / (|t| + 1) := by positivity
  have hε1 : 1 / (|t| + 1) ≤ 1 := by rw [div_le_one ht]; linarith [abs_nonneg t]
  refine ⟨by linarith [Real.pi_gt_three], by linarith, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub]
    have := sin_ge_four_fifths hε0.le hε1
    calc 4 / (5 * (|t| + 1)) = 4 / 5 * (1 / (|t| + 1)) := by field_simp
      _ ≤ _ := this
  · rw [show π / 2 - (π / 2 - 1 / (|t| + 1)) = 1 / (|t| + 1) by ring]
    rw [div_mul_eq_mul_div, one_mul, div_le_one ht]; linarith

theorem cos_rpow_neg_le (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a := by
  obtain ⟨-, -, hcos, -⟩ := angle_facts t
  have ht : 0 < |t| + 1 := by positivity
  have hc0 : 0 < 4 / (5 * (|t| + 1)) := by positivity
  rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (inv_nonneg.2 (by linarith)) ?_ ha
  rw [inv_le_comm₀ (by linarith) (by positivity)]
  calc (1.25 * (|t| + 1))⁻¹ = 4 / (5 * (|t| + 1)) := by field_simp; norm_num
    _ ≤ _ := hcos

theorem norm_inv_Gamma_le_refl {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ / π
      ≤ ‖Complex.Gamma (1 - w)‖ * Real.exp (π * |w.im|) / π := by gcongr
    _ = 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by ring

theorem norm_Gammaℝ_le_poly {s' : ℂ} (h1 : 3 / 4 ≤ s'.re) (h2 : s'.re ≤ 10) :
    ‖Gammaℝ s'‖ ≤ 24 * Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) *
      (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts s'.im
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s' / 2).re = s'.re / 2 := by simp
  have him : (s' / 2).im = s'.im / 2 := by simp
  have hG := norm_Gamma_le_rot (a := s' / 2) (by rw [hre]; linarith) hφ0 hφ
  rw [hre, him, abs_div, abs_two] at hG
  have hpi : π ^ (-s' / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hΓ : Real.Gamma (s'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le s'.im (a := s'.re / 2) (by linarith)
  have hc' : (1.25 * (|s'.im| + 1)) ^ (s'.re / 2) ≤ (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg s'.im]) (by linarith)
  have hexp : Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * (|s'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) := by ring_nf
  rw [hexp] at hG
  have hΓ0 : 0 ≤ Real.Gamma (s'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  calc π ^ (-s' / 2).re * ‖Complex.Gamma (s' / 2)‖
      ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * Real.Gamma (s'.re / 2) *
          (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * 24 *
          (1.25 * (|s'.im| + 1)) ^ (5 : ℝ)) := by
        have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2)) :=
          Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts s'.im).2.2.1)) _
        have he := Real.exp_pos (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2))
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
    _ = _ := by ring

theorem pi_rpow_le_208 {x : ℝ} (hx : x ≤ 5 / 8) : π ^ x ≤ 0.48⁻¹ := by
  have : π ^ x ≤ π ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hx
  refine this.trans ?_
  have hx0 : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
  have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
    have := Real.pi_lt_d2
    calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
      _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
  rw [← h8] at h5
  exact (pow_le_pow_iff_left₀ hx0 (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5

theorem norm_inv_Gammaℝ_le_poly {w' : ℂ} (h1 : -8 ≤ w'.re) (h2 : w'.re ≤ 5 / 4) :
    ‖(Gammaℝ w')⁻¹‖ ≤ 24 / (0.48 * π) * Real.exp (π * |w'.im| / 2) *
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts w'.im
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w' / 2).re = w'.re / 2 := by simp
  have him : (w' / 2).im = w'.im / 2 := by simp
  have hpi : π ^ (-(-w' / 2)).re ≤ 0.48⁻¹ := pi_rpow_le_208 (by simp; linarith)
  have hR := norm_inv_Gamma_le_refl (w := w' / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him, abs_div, abs_two] at hR
  have hre1 : (1 - w' / 2).re = 1 - w'.re / 2 := by simp
  have him1 : (1 - w' / 2).im = -(w'.im / 2) := by simp
  have hG := norm_Gamma_le_rot (a := 1 - w' / 2) (by rw [hre1]; linarith) hφ0 hφ
  rw [hre1, him1, abs_neg, abs_div, abs_two] at hG
  have hΓ : Real.Gamma (1 - w'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le w'.im (a := 1 - w'.re / 2) (by linarith)
  have hc' : (1.25 * (|w'.im| + 1)) ^ (1 - w'.re / 2) ≤ (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w'.im]) (by linarith)
  have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|w'.im| + 1))) ^ (-(1 - w'.re / 2)) :=
    Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w'.im).2.2.1)) _
  have hΓ0 : 0 ≤ Real.Gamma (1 - w'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hexp1 : Real.exp (π * (|w'.im| / 2)) = Real.exp (π * |w'.im| / 2) := by ring_nf
  have hexp2 : Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * (|w'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) := by ring_nf
  rw [hexp1] at hR; rw [hexp2] at hG
  have hGb : ‖Complex.Gamma (1 - w' / 2)‖ ≤ Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
      (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
    refine hG.trans ?_
    have he := Real.exp_pos (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
  have hpos : 0 ≤ 1 / π * Real.exp (π * |w'.im| / 2) := by positivity
  calc π ^ (-(-w' / 2)).re * ‖(Complex.Gamma (w' / 2))⁻¹‖
      ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) * ‖Complex.Gamma (1 - w' / 2)‖) :=
        mul_le_mul hpi hR (norm_nonneg _) (by norm_num)
    _ ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) *
          (Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
            (1.25 * (|w'.im| + 1)) ^ (5 : ℝ))) := by
        gcongr
    _ = _ := by field_simp

theorem norm_LFunction_left_poly {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      (1.25 * (|z.im| + 1)) ^ (10 : ℝ) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  set t := |z.im| with ht
  set φ := π / 2 - 1 / (t + 1) with hφ
  obtain ⟨-, -, -, hφt⟩ := angle_facts z.im
  set P := (1.25 * (t + 1)) ^ (5 : ℝ) with hP
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 * Real.exp (-(φ * t / 2)) * P := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s) hσ1 (by linarith)
      rwa [hsim, abs_neg] at this
    · rw [ho.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s + 1) (by simp; linarith) (by simp; linarith)
      have e : (s + 1).im = -z.im := by simp [hsim]
      rwa [e, abs_neg] at this
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤
      24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le_poly h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le_poly (w' := z + 1) (by simp; linarith) (by simp; linarith)
      have e : (z + 1).im = z.im := by simp
      rwa [e] at this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; push_cast; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (t + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ t + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  have hexp : Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2))) ≤ Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hφt' : (π / 2 - φ) * t ≤ 1 := hφt
    exact Real.exp_le_exp.2 (by linarith)
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hP0 : 0 ≤ P := by positivity
  have hPP : P * P = (1.25 * (t + 1)) ^ (10 : ℝ) := by
    rw [hP, ← Real.rpow_add (by positivity)]; norm_num
  have hpi := Real.pi_gt_d2
  have hc : 24 * (24 / (0.48 * π)) * Real.exp 1 ≤ 1040 := by
    rw [div_eq_mul_inv]
    have : (0.48 * π)⁻¹ ≤ (0.48 * 3.14)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [Real.exp_pos 1]
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * ((24 * Real.exp (-(φ * t / 2)) * P) * (((N : ℝ) + 1) * (t + 9) / (3 / 4))) *
          (24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P) := by
        gcongr
    _ = (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          (Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)))) * (P * P) := by
        ring
    _ ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          Real.exp 1 * (P * P) := by gcongr
    _ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by
        rw [hPP]
        have hA : 0 ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by positivity
        nlinarith

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZeroSums
noncomputable section
open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

noncomputable def BP (N : ℕ) (T : ℝ) : ℝ :=
  1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ)

theorem one_le_BP {N : ℕ} [NeZero N] (T : ℝ) : 1400 ≤ BP N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  have hp : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  unfold BP
  have h1 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by nlinarith
  have h2 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) := by nlinarith [abs_nonneg T]
  have h3 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ) := by
    nlinarith
  nlinarith

theorem norm_L_le_BP {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {w : ℂ} (hw : w ∈ Metric.closedBall (2 + T * I) 10) :
    ‖χ.LFunction w‖ ≤ BP N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_LFunction_left_poly hχ hχ1 hre1 h).trans ?_
    unfold BP
    have h1 : |w.im| + 9 ≤ |T| + 22 := by linarith
    have h2 : (1.25 * (|w.im| + 1)) ^ (10 : ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hA : 0 ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (by positivity) (by positivity)
  · refine (norm_LFunction_le hχ1 (by linarith)).trans ?_
    have hwn : ‖w‖ ≤ |T| + 22 := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos (by linarith : (0:ℝ) < w.re)]; linarith
    have h4 : ((N : ℝ) + 1) * ‖w‖ / w.re ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by
      rw [div_le_iff₀ (by linarith)]
      have hp : 0 ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwn (by positivity : (0:ℝ) ≤ (N : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left h hp
      nlinarith
    refine h4.trans ?_
    have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
    have hp : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
      Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
    unfold BP
    have hq : 0 ≤ ((N : ℝ) + 1) * (|T| + 22) := by positivity
    calc 4 * ((N : ℝ) + 1) * (|T| + 22) = 4 * (((N : ℝ) + 1) * (|T| + 22)) := by ring
      _ ≤ 1400 * (N : ℝ) ^ 9 * (1.25 * (|T| + 11)) ^ (10 : ℝ) * (((N : ℝ) + 1) * (|T| + 22)) := by
        have : (4:ℝ) ≤ 1400 * (N : ℝ) ^ 9 * (1.25 * (|T| + 11)) ^ (10 : ℝ) := by nlinarith
        nlinarith
      _ = _ := by ring

theorem zero_count_poly {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (T : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (Metric.closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (BP N T / 0.355) / Real.log (10 / r) := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BP (N := N) T
  have hf : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  have h := hf.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 10)]; exact hr10) (by linarith) hc0
    (fun w hw => norm_L_le_BP hχ hχ1 (Metric.sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < BP N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BP N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BP N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))

theorem eq_zero_of_mem_zerosIn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
    (hu : u ∈ zerosIn f c R r) : f u = 0 := by
  by_contra hfu
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ Metric.closedBall c R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR

theorem LFunction_ne_zero_re_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {z : ℂ} (h0 : z.re = 0) (hz0 : z ≠ 0) :
    χ.LFunction z ≠ 0 := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 := by simp [hs, h0]
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
    · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) /
        DirichletCharacter.gammaFactor χ (1 - s) := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ]
  rw [hL]
  have hNp : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; left; exact_mod_cast NeZero.ne N
  have hε : DirichletCharacter.rootNumber χ ≠ 0 := by
    intro h; have := norm_rootNumber hχ; rw [h, norm_zero] at this; exact zero_ne_one this
  have hLs : χ⁻¹.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi) hsre.ge
  have hG1 : DirichletCharacter.gammaFactor χ (1 - s) ≠ 0 := by
    rw [← hz]
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hz0 (by simpa using hn)
      · have := congrArg Complex.re hn
        simp [h0] at this
        have : (1:ℝ) ≤ n := by exact_mod_cast hpos
        linarith
    · rw [ho.gammaFactor_def, Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp [h0] at this
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hNp hε) (mul_ne_zero hGs0 hLs)) hG1

theorem zerosRect_cases {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {u : ℂ} (hu : u ∈ zerosRect χ T) :
    χ.LFunction u = 0 ∧ |u.im| < T ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)) := by
  rw [zerosRect, Finset.mem_filter] at hu
  obtain ⟨hu, h1, h2, h3, h4⟩ := hu
  simp only [zT_re, zT_im, wT_re, wT_im] at h1 h2 h3 h4
  have hL := eq_zero_of_mem_zerosIn (DirichletCharacter.differentiable_LFunction hχ1) hu
  refine ⟨hL, abs_lt.2 ⟨h3, h4⟩, ?_⟩
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  right
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with h' | h'
    · exact LFunction_ne_zero_strip hχ hχ1 (by linarith) h' hL
    · exact LFunction_ne_zero_re_zero hχ hχ1 h' hu0 hL
  · by_contra h
    push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) h hL

theorem sum_divB_le_finsum {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' : ℂ} {R r' : ℝ}
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ Metric.closedBall c R ∧ u ∈ Metric.closedBall c' |r'|) :
    ((∑ u ∈ S, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c' |r'|) u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor f (Metric.closedBall c' |r'|)
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c' |r'|) := fun z _ => hf.analyticAt z
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c' |r'|)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  push_cast
  have e : ∀ u ∈ S, ((divB f c R u).toNat : ℝ) = (D u : ℝ) := by
    intro u hu
    rw [divB_eq_of_mem hf (hS u hu).1 (hS u hu).2]
    exact_mod_cast Int.toNat_of_nonneg (hDnn u)
  rw [Finset.sum_congr rfl e]
  have h1 : ∑ u ∈ S, (D u : ℝ) = ∑ u ∈ S.filter (fun u => D u ≠ 0), (D u : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp_all
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => by exact_mod_cast hDnn u
  rw [Finset.mem_filter] at hu
  rw [Set.Finite.mem_toFinset, Function.mem_support]; exact hu.2

theorem sum_multRect_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRect χ T u : ℝ) ≤ Real.log (BP N c / 0.355) / Real.log (10 / r) := by
  have hf := DirichletCharacter.differentiable_LFunction hχ1
  have h1 := sum_divB_le_finsum hf (c := 2) (R := RT T) (c' := 2 + c * I) (r' := r) S fun u hu => by
    have hu' := hS hu
    rw [zerosRect, Finset.mem_filter] at hu'
    obtain ⟨hu1, -⟩ := mem_zerosIn hu'.1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have : 0 ≤ RT T / 2 := le_trans (norm_nonneg _) hu1.le
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; exact hball u hu
  have h2 := zero_count_poly hχ hχ1 c hr hr10
  unfold multRect
  push_cast at h1 ⊢
  linarith

end TernaryGoldbach.Explicit
end

-- TrivialZero
noncomputable section
open Real Complex Filter MeasureTheory Set TernaryGoldbach.Explicit
open scoped Topology

namespace GoldbachEnergy

theorem cancelled_mellin_zero {N : ℝ} (hn : 1 ≤ N) (δ : ℝ) :
    mellin (cancelledWeight N δ) 0 = Complex.log (N:ℂ)-Complex.log (twistRate δ) := by
  have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by linarith)
  have hz : twistRate δ ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [twistRate] at hh
  have hd := (hasDerivAt_id (0:ℂ)).mul ((cancelled_mellin hn δ (s := 0) (by norm_num)).2.hasDerivAt)
  have hg1 : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1) (id (0:ℂ)+1) := by
    simpa using Complex.differentiableAt_Gamma_one.hasDerivAt
  have hg := hg1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).add_const 1)
  have hr := ((((hasDerivAt_id (0:ℂ)).neg.const_cpow (Or.inl hz)).sub
    ((hasDerivAt_id (0:ℂ)).neg.const_cpow (Or.inl hn'))).mul hg)
  have he : (fun s : ℂ => s*mellin (cancelledWeight N δ) s) =ᶠ[𝓝 (0:ℂ)]
      fun s => (twistRate δ^(-s)-(N:ℂ)^(-s))*Complex.Gamma (s+1) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (show (-1:ℝ)<(0:ℂ).re by norm_num))] with s hs
    exact cancelled_mellin_strip hn δ hs
  have e := (hd.congr_of_eventuallyEq he.symm).unique hr
  simpa [Complex.Gamma_one,sub_eq_add_neg,add_comm] using e

theorem critical_or_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {T : ℝ} {s : ℂ} (hs : s ∈ zerosRect χ T) : s=0 ∨ s.re=1/2 := by
  obtain ⟨hz,_,ha|⟨ha,hb⟩⟩ := zerosRect_cases hp hχ hs
  · exact Or.inl ha
  · exact Or.inr (grh s ha hb hz)

end GoldbachEnergy
end

-- LeftWeight
noncomputable section
open Real Complex

namespace GoldbachEnergy

def leftPoint (y : ℝ) : ℂ := ((-1/2:ℝ):ℂ) + y*I
def gapAngle (z : ℂ) := π/2-|z.arg|

private theorem left_rate (y : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖z^(-leftPoint y)*Complex.Gamma (leftPoint y+1)‖ ≤
    Real.sqrt (2*π)*Real.sqrt ‖z‖*Real.exp (-(gapAngle z*|y|)) := by
  have h₁ : leftPoint y+1=critical y := by apply Complex.ext <;> simp [leftPoint,critical] <;> ring
  have h₂ : -leftPoint y=1+(-critical y) := by rw [← h₁]; ring
  rw [h₁,h₂,Complex.cpow_add _ _ hz,Complex.cpow_one,mul_assoc,mul_comm (z^_) (Complex.Gamma _),norm_mul]
  apply (mul_le_mul_of_nonneg_left (critical_gamma_rate y hz) (norm_nonneg z)).trans_eq
  have hh := Real.sq_sqrt (norm_nonneg z)
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
  rw [← hh]; simp only [Real.sqrt_sq hs.le]; unfold gapAngle; field_simp <;> ring

theorem left_mellin_weight {N : ℝ} (hn : 1≤N) (δ y : ℝ) :
    ‖leftPoint y‖ * ‖mellin (cancelledWeight N δ) (leftPoint y)‖ ≤
      Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*
      Real.exp (-(gapAngle (twistRate δ)*|y|)) := by
  have hn0 : 0<N := by linarith
  have hz : twistRate δ ≠ 0 := by intro h; have h' := congrArg Complex.re h; simp [twistRate] at h'
  have h := congrArg norm (cancelled_mellin_strip hn δ (s := leftPoint y) (by norm_num [leftPoint]))
  rw [norm_mul,sub_mul] at h
  have hreal := left_rate y (z := (N:ℂ)) (by exact_mod_cast hn0.ne')
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn0] at hreal
  have hgap : gapAngle (twistRate δ) ≤ gapAngle (N:ℂ) := by
    unfold gapAngle; simp [Complex.arg_ofReal_of_nonneg hn0.le]
  have hreal' := hreal.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hgap (abs_nonneg _)))) (by positivity))
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add (left_rate _ hz) hreal').trans_eq (by ring))

end GoldbachEnergy
end

-- TernaryGoldbach.Prelim.PlancherelReal
noncomputable section
open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap

namespace TernaryGoldbach

theorem innerₗ_real_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext; simp

theorem fourierL2_ae_eq {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp f with hF
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F with hG
  have hFf : (F : ℝ → ℂ) =ᵐ[volume] f := h2.coeFn_toLp
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) h1
  have hloc : LocallyIntegrable (fun x => (G : ℝ → ℂ) x - 𝓕 f x) volume :=
    ((Lp.memLp G).locallyIntegrable (by norm_num)).sub hcont.locallyIntegrable
  have key : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • ((G : ℝ → ℂ) x - 𝓕 f x) = 0 := by
    intro g hg hgc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    set g' := hg₁.toSchwartzMap hg₂ with hg'
    have hg'g : ∀ x, g' x = (g x : ℂ) := fun x => rfl

    have e1 : ∫ x, g' x • (G : ℝ → ℂ) x = ∫ x, (𝓕 g') x • f x := by
      have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T g') (Lp.fourier_toTemperedDistribution_eq F)
      simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
      rw [← h]
      exact integral_congr_ae (hFf.mono fun x hx => by simp only; rw [hx])

    have e2 : ∫ x, (𝓕 g') x • f x = ∫ x, g' x • 𝓕 f x := by
      have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
        (L := innerₗ ℝ) (e := 𝐞) (f := (g' : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
        (by fun_prop) (g'.integrable) h1
      rw [innerₗ_real_flip] at this
      exact this
    have hIG : Integrable (fun x => g' x • (G : ℝ → ℂ) x) := by
      simp only [smul_eq_mul]
      exact (g'.memLp 2 volume).integrable_mul (Lp.memLp G)
    have hIF : Integrable (fun x => g' x • 𝓕 f x) := by
      refine Integrable.mono' (g'.integrable.norm.mul_const (∫ x, ‖f x‖))
        ((g'.continuous.smul hcont).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ) f x) (norm_nonneg _)
    have e3 : ∫ x, g x • ((G : ℝ → ℂ) x - 𝓕 f x) =
        (∫ x, g' x • (G : ℝ → ℂ) x) - ∫ x, g' x • 𝓕 f x := by
      have hfun : (fun x => g x • ((G : ℝ → ℂ) x - 𝓕 f x)) =
          fun x => g' x • (G : ℝ → ℂ) x - g' x • 𝓕 f x := by
        funext x; rw [hg'g, smul_sub, Complex.real_smul, Complex.real_smul]; rfl
      rw [hfun]; exact integral_sub hIG hIF
    rw [e3]
    exact sub_eq_zero.2 (e1.trans e2)
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key
  exact this.mono fun x hx => sub_eq_zero.1 hx

theorem L2_norm_sq_eq (H : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖H‖ ^ 2 = ∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) H H
  rw [inner_self_eq_norm_sq_to_K] at h
  simp_rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h
  have h' : ((∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖(H : ℝ → ℂ) x‖ : ℂ)) ^ 2 := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have h'' : ((‖H‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(H : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; exact h.trans h'.symm
  exact_mod_cast h''

theorem integral_norm_sq_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp f with hF
  have hG := fourierL2_ae_eq h1 h2
  have hFf : (F : ℝ → ℂ) =ᵐ[volume] f := h2.coeFn_toLp
  calc ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ ξ, ‖((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2 :=
        integral_congr_ae (hG.mono fun ξ h => by simp only; rw [h])
    _ = ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 := (L2_norm_sq_eq _).symm
    _ = ‖F‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ x, ‖(F : ℝ → ℂ) x‖ ^ 2 := L2_norm_sq_eq _
    _ = ∫ x, ‖f x‖ ^ 2 := integral_congr_ae (hFf.mono fun x h => by simp only; rw [h])

theorem memLp_fourier {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (fourierL2_ae_eq h1 h2)

end TernaryGoldbach
end

-- TernaryGoldbach.Explicit.MellinPlancherel
noncomputable section
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real

namespace TernaryGoldbach.Explicit

noncomputable def Fhalf (δ u : ℝ) : ℂ := Real.exp (-(1 / 2) * u) • fδ δ (Real.exp (-u))

theorem norm_Fhalf (δ u : ℝ) :
    ‖Fhalf δ u‖ = Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) := by
  rw [Fhalf, norm_smul, norm_fδ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have e2 : Real.exp (-u) ^ 2 = Real.exp (-(2 * u)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e2, ← mul_assoc]
  congr 1
  rw [← Real.exp_add]; congr 1; ring

theorem exp_three_halves_le : Real.exp (3 / 2) ≤ 6 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos (1 / 2)]

theorem norm_Fhalf_le (δ u : ℝ) : ‖Fhalf δ u‖ ≤ 6 * Real.exp (-|u|) := by
  rw [norm_Fhalf]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp (-(5 / 2) * u) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg (Real.exp (-u)); linarith
    calc Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ Real.exp (-u) * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ 6 * Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]
    set a := -u with ha
    have ha0 : 0 ≤ a := by linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * a by linarith)
    have hsq : Real.exp (-u) ^ 2 = Real.exp (2 * a) := by
      rw [← Real.exp_nat_mul]; congr 1
    rw [hsq, ← Real.exp_add]
    have hle' : (5 / 2) * a - Real.exp (2 * a) / 2 ≤ 3 / 2 - a := by nlinarith [sq_nonneg (a - 5 / 4)]
    have hle : -(5 / 2) * u + -(Real.exp (2 * a)) / 2 ≤ 3 / 2 + -a := by
      have hu' : u = -a := by rw [ha]; ring
      rw [hu']; linarith
    calc Real.exp (-(5 / 2) * u + -(Real.exp (2 * a)) / 2) ≤ Real.exp (3 / 2 + -a) :=
          Real.exp_le_exp.2 hle
      _ = Real.exp (3 / 2) * Real.exp (-a) := Real.exp_add _ _
      _ ≤ 6 * Real.exp (-a) := by gcongr; exact exp_three_halves_le

theorem continuous_Fhalf (δ : ℝ) : Continuous (Fhalf δ) := by
  unfold Fhalf; exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-(1 / 2) * u)).smul
    ((continuous_fδ δ).comp (by fun_prop))

theorem integrable_Fhalf (δ : ℝ) : Integrable (Fhalf δ) :=
  ((integrable_exp_neg_abs (c := 1) one_pos).const_mul 6).mono'
    (continuous_Fhalf δ).aestronglyMeasurable
    (Eventually.of_forall fun u => by simpa using norm_Fhalf_le δ u)

theorem memLp_Fhalf (δ : ℝ) : MemLp (Fhalf δ) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_Fhalf δ).aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs (c := 2) two_pos).const_mul 36).mono'
    ((continuous_Fhalf δ).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_Fhalf_le δ u
  have h0 := norm_nonneg (Fhalf δ u)
  have : (6 * Real.exp (-|u|)) ^ 2 = 36 * Real.exp (-(2 * |u|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ h0 h 2]

theorem G_half_eq_fourier (δ t : ℝ) :
    Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0 = 𝓕 (Fhalf δ) (t / (2 * π)) := by
  rw [← mellin_fδ, mellin_eq_fourier]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  congr 1

theorem integral_norm_sq_G_half (δ : ℝ) :
    ∫ t : ℝ, ‖Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0‖ ^ 2 =
      2 * π * ∫ u in Ioi (0:ℝ), (u ^ 2 * Real.exp (-u ^ 2 / 2)) ^ 2 := by
  simp_rw [G_half_eq_fourier]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (Fhalf δ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos (by positivity), smul_eq_mul,
    TernaryGoldbach.integral_norm_sq_fourier (integrable_Fhalf δ) (memLp_Fhalf δ)]
  congr 1

  set g : ℝ → ℂ := fun v => (((v ^ 2 * Real.exp (-v ^ 2 / 2)) ^ 2 : ℝ) : ℂ) with hg
  have hm := mellin_eq_fourier g (s := (1 : ℂ))
  simp only [Complex.one_re, Complex.one_im, zero_div] at hm
  rw [Real.fourier_eq] at hm
  simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, Circle.smul_def] at hm
  simp only [one_smul] at hm
  rw [mellin] at hm
  have hL : ∫ t in Ioi (0:ℝ), (t : ℂ) ^ ((1:ℂ) - 1) • g t =
      ((∫ u in Ioi (0:ℝ), (u ^ 2 * Real.exp (-u ^ 2 / 2)) ^ 2 : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero, one_smul, hg]; exact integral_ofReal
  have hpt : ∀ v : ℝ, Real.exp (-1 * v) • g (Real.exp (-v)) = ((‖Fhalf δ v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Complex.real_smul, hg, ← Complex.ofReal_mul]
    congr 1
    rw [norm_Fhalf]
    have h5 : Real.exp (-(5 / 2) * v) ^ 2 = Real.exp (-v) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Real.exp (-1 * v) = Real.exp (-v) := by ring_nf
    rw [h1, mul_pow (Real.exp (-(5 / 2) * v)), h5]
    ring
  have hR : ∫ v, Real.exp (-1 * v) • g (Real.exp (-v)) = ((∫ x, ‖Fhalf δ x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]; exact integral_ofReal
  rw [hL, hR] at hm
  exact_mod_cast hm.symm

theorem integral_exp_neg_comp (g : ℝ → ℝ) :
    ∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) = ∫ v in Ioi (0:ℝ), g v := by
  have hm := mellin_eq_fourier (fun v => (g v : ℂ)) (s := (1 : ℂ))
  simp only [Complex.one_re, Complex.one_im, zero_div] at hm
  rw [Real.fourier_eq] at hm
  simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, Circle.smul_def] at hm
  simp only [one_smul] at hm
  rw [mellin] at hm
  have hL : ∫ t in Ioi (0:ℝ), (t : ℂ) ^ ((1:ℂ) - 1) • ((g t : ℝ) : ℂ) = ((∫ v in Ioi (0:ℝ), g v : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero, one_smul]; exact integral_ofReal
  have hR : ∫ v : ℝ, Real.exp (-1 * v) • ((g (Real.exp (-v)) : ℝ) : ℂ) =
      ((∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) : ℝ) : ℂ) := by
    have e : ∀ v : ℝ, Real.exp (-1 * v) • ((g (Real.exp (-v)) : ℝ) : ℂ) =
        ((Real.exp (-v) * g (Real.exp (-v)) : ℝ) : ℂ) := by
      intro v; rw [Complex.real_smul, ← Complex.ofReal_mul, neg_one_mul]
    simp_rw [e]; exact integral_ofReal
  rw [hL, hR] at hm
  exact_mod_cast hm.symm

noncomputable def etaSq (v : ℝ) : ℝ := (v ^ 2 * Real.exp (-v ^ 2 / 2)) ^ 2

theorem norm_Fhalf_sq (δ u : ℝ) : ‖Fhalf δ u‖ ^ 2 = Real.exp (-u) * etaSq (Real.exp (-u)) := by
  rw [norm_Fhalf, etaSq]
  have h5 : Real.exp (-(5 / 2) * u) ^ 2 = Real.exp (-u) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow (Real.exp (-(5 / 2) * u)), h5]
  ring

theorem integral_norm_sq_Fhalf (δ : ℝ) : ∫ u, ‖Fhalf δ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), etaSq v := by
  simp_rw [norm_Fhalf_sq]; exact integral_exp_neg_comp etaSq

theorem integral_sq_mul_norm_sq_Fhalf (δ : ℝ) :
    ∫ u, u ^ 2 * ‖Fhalf δ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v := by
  rw [← integral_exp_neg_comp (fun v => Real.log v ^ 2 * etaSq v)]
  congr 1; ext u
  rw [norm_Fhalf_sq, Real.log_exp]; ring

theorem integrable_memLp_of_exp {g : ℝ → ℂ} (hg : Continuous g) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖g x‖ ≤ C * Real.exp (-(c * |x|))) : Integrable g ∧ MemLp g 2 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg (g 0)).trans (hb 0); simp at this; exact this
  refine ⟨((integrable_exp_neg_abs hc).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs (c := 2 * c) (by linarith)).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := hb x
  have h0 := norm_nonneg (g x)
  have : (C * Real.exp (-(c * |x|))) ^ 2 = C ^ 2 * Real.exp (-(2 * c * |x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  nlinarith [pow_le_pow_left₀ h0 h 2]

theorem norm_smul_Fhalf_le (δ x : ℝ) : ‖x • Fhalf δ x‖ ≤ 12 * Real.exp (-((1 / 2) * |x|)) := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := norm_Fhalf_le δ x
  have h2 : |x| ≤ 2 * Real.exp ((1 / 2) * |x|) := by
    have := Real.add_one_le_exp ((1 / 2) * |x|); linarith
  have h3 : Real.exp ((1 / 2) * |x|) * Real.exp (-|x|) = Real.exp (-((1 / 2) * |x|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ‖Fhalf δ x‖ ≤ (2 * Real.exp ((1 / 2) * |x|)) * (6 * Real.exp (-|x|)) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = 12 * (Real.exp ((1 / 2) * |x|) * Real.exp (-|x|)) := by ring
    _ = _ := by rw [h3]

theorem integrable_smul_Fhalf (δ : ℝ) : Integrable fun x : ℝ => x • Fhalf δ x :=
  (integrable_memLp_of_exp (continuous_id.smul (continuous_Fhalf δ)) (by norm_num)
    (norm_smul_Fhalf_le δ)).1

noncomputable def fline (δ t : ℝ) : ℂ := Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0

noncomputable def FhalfD (δ x : ℝ) : ℂ := (-2 * π * I * x) • Fhalf δ x

noncomputable def flineD (δ t : ℝ) : ℂ := (1 / (2 * π) : ℝ) • 𝓕 (FhalfD δ) (t / (2 * π))

theorem norm_FhalfD_le (δ x : ℝ) : ‖FhalfD δ x‖ ≤ 2 * π * 12 * Real.exp (-((1 / 2) * |x|)) := by
  have e : FhalfD δ x = (-2 * π * I) * (x • Fhalf δ x) := by
    rw [FhalfD, smul_eq_mul, Complex.real_smul]; ring
  rw [e, norm_mul]
  have : ‖-2 * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left (norm_smul_Fhalf_le δ x) (by positivity)

theorem continuous_FhalfD (δ : ℝ) : Continuous (FhalfD δ) := by
  have := continuous_Fhalf δ
  unfold FhalfD
  fun_prop

theorem integrable_memLp_FhalfD (δ : ℝ) : Integrable (FhalfD δ) ∧ MemLp (FhalfD δ) 2 :=
  integrable_memLp_of_exp (continuous_FhalfD δ) (by norm_num) (norm_FhalfD_le δ)

theorem fline_eq (δ t : ℝ) : fline δ t = 𝓕 (Fhalf δ) (t / (2 * π)) := G_half_eq_fourier δ t

theorem hasDerivAt_fline (δ t : ℝ) : HasDerivAt (fline δ) (flineD δ t) t := by
  have h := Real.hasDerivAt_fourier (integrable_Fhalf δ) (integrable_smul_Fhalf δ) (t / (2 * π))
  have h2 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  have h3 := h.scomp t h2
  have e : fline δ = 𝓕 (Fhalf δ) ∘ fun t : ℝ => t / (2 * π) := funext fun t => fline_eq δ t
  rw [e]
  exact h3

theorem continuous_fline (δ : ℝ) : Continuous (fline δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fline δ t).continuousAt

theorem continuous_flineD (δ : ℝ) : Continuous (flineD δ) := by
  have hc : Continuous (𝓕 (FhalfD δ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_memLp_FhalfD δ).1
  have h2 : Continuous fun t : ℝ => t / (2 * π) := by fun_prop
  unfold flineD
  exact (hc.comp h2).const_smul (1 / (2 * π) : ℝ)

theorem integral_norm_sq_fline (δ : ℝ) :
    ∫ t, ‖fline δ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), etaSq v := by
  have := integral_norm_sq_G_half δ
  simp only [fline]
  rw [this]; rfl

theorem integral_norm_sq_flineD (δ : ℝ) :
    ∫ t, ‖flineD δ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v := by
  have hpi : 0 < 2 * π := by positivity
  have e1 : ∀ t, ‖flineD δ t‖ ^ 2 = (1 / (2 * π)) ^ 2 * ‖𝓕 (FhalfD δ) (t / (2 * π))‖ ^ 2 := by
    intro t
    rw [flineD, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [e1]
  rw [integral_const_mul]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (FhalfD δ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos hpi, smul_eq_mul, TernaryGoldbach.integral_norm_sq_fourier
    (integrable_memLp_FhalfD δ).1 (integrable_memLp_FhalfD δ).2]
  have e2 : ∀ x, ‖FhalfD δ x‖ ^ 2 = (2 * π) ^ 2 * (x ^ 2 * ‖Fhalf δ x‖ ^ 2) := by
    intro x
    have e : FhalfD δ x = (-2 * π * I) * (x • Fhalf δ x) := by
      rw [FhalfD, smul_eq_mul, Complex.real_smul]; ring
    rw [e, norm_mul, norm_smul, Real.norm_eq_abs]
    have : ‖-2 * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this, mul_pow, mul_pow (|x|), sq_abs]
  simp_rw [e2]
  rw [integral_const_mul, integral_sq_mul_norm_sq_Fhalf]
  field_simp

theorem integral_rpow_exp_sq {q : ℝ} (hq : -1 < q) :
    ∫ v in Ioi (0:ℝ), v ^ q * Real.exp (-v ^ (2:ℝ)) = (1 / 2) * Real.Gamma ((q + 1) / 2) :=
  integral_rpow_mul_exp_neg_rpow (by norm_num) hq

theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]; ring

theorem etaSq_eq {v : ℝ} (_hv : 0 < v) : etaSq v = v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
  have h1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have h2 : Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [etaSq, mul_pow, h1, h2, Real.rpow_two, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem integral_etaSq : ∫ v in Ioi (0:ℝ), etaSq v = 3 * √π / 8 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => etaSq_eq hv,
    integral_rpow_exp_sq (by norm_num)]
  norm_num [Gamma_five_halves]; ring

theorem log_sq_le (v : ℝ) (hv : 0 < v) : Real.log v ^ 2 ≤ v + v⁻¹ - 2 := by
  set t := Real.log v with ht
  have hv' : v = Real.exp t := (Real.exp_log hv).symm
  have hvi : v⁻¹ = Real.exp (-t) := by rw [hv', Real.exp_neg]
  have hs : Real.exp t + Real.exp (-t) - 2 = 4 * Real.sinh (t / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, h2]; nlinarith [h3]
  have hsq : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rcases le_total 0 t with h | h
    · have := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ t / 2)
      exact pow_le_pow_left₀ (by linarith) this 2
    · have := Real.sinh_le_self_iff.2 (by linarith : t / 2 ≤ 0)
      nlinarith
  rw [hvi]; nth_rewrite 1 [hv']
  nlinarith

theorem integral_log_sq_etaSq_le :
    ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ 3 / 2 - 3 * √π / 4 := by
  have i5 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 5) (by norm_num) (by norm_num)
  have i3 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 3) (by norm_num) (by norm_num)
  have i4 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 4) (by norm_num) (by norm_num)
  set R : ℝ → ℝ := fun v => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) + v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ)) -
    2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) with hR
  have iR : IntegrableOn R (Ioi 0) := (i5.add i3).sub (i4.const_mul 2)
  have hpt : ∀ v ∈ Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ R v := by
    intro v (hv : 0 < v)
    rw [etaSq_eq hv]
    have h := log_sq_le v hv
    have e : R v = (v + v⁻¹ - 2) * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) := by
      simp only [hR]
      have h5 : v ^ (5:ℝ) = v * v ^ (4:ℝ) := by
        rw [show (5:ℝ) = 1 + 4 by norm_num, Real.rpow_add hv, Real.rpow_one]
      have h3 : v ^ (3:ℝ) = v⁻¹ * v ^ (4:ℝ) := by
        rw [show (4:ℝ) = 1 + 3 by norm_num, Real.rpow_add hv, Real.rpow_one, ← mul_assoc,
          inv_mul_cancel₀ hv.ne', one_mul]
      rw [h5, h3]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have iL : IntegrableOn (fun v => Real.log v ^ 2 * etaSq v) (Ioi 0) := by
    refine iR.mono' (by unfold etaSq; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold etaSq; positivity)]
    exact hpt v hv
  refine (setIntegral_mono_on iL iR measurableSet_Ioi hpt).trans (le_of_eq ?_)
  have hs : ∫ v in Ioi (0:ℝ), R v = (∫ v in Ioi (0:ℝ), v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ))) +
      (∫ v in Ioi (0:ℝ), v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) -
        2 * ∫ v in Ioi (0:ℝ), v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
    have j1 : IntegrableOn (fun v : ℝ => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) +
        v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) (Ioi 0) := i5.add i3
    have j2 : IntegrableOn (fun v : ℝ => 2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)))) (Ioi 0) :=
      i4.const_mul 2
    rw [← integral_add i5 i3, ← integral_const_mul, ← integral_sub j1 j2]
  rw [hs, integral_rpow_exp_sq (by norm_num), integral_rpow_exp_sq (by norm_num),
    integral_rpow_exp_sq (by norm_num)]
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  rw [show ((5:ℝ) + 1) / 2 = 3 by norm_num, show ((3:ℝ) + 1) / 2 = 2 by norm_num,
    show ((4:ℝ) + 1) / 2 = 5 / 2 by norm_num, g3, Real.Gamma_two, Gamma_five_halves]
  ring

theorem sqrt_pi_bounds : 1.77245 ≤ √π ∧ √π ≤ 1.77246 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; have := Real.pi_gt_d6; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d6; nlinarith

end TernaryGoldbach.Explicit
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x13 : RangeOK 284535291910 285575479302 :=
  checked dataBatch13x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x14 : RangeOK 285575479302 286615666694 :=
  checked dataBatch13x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x15 : RangeOK 286615666694 287655854086 :=
  checked dataBatch13x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x16 : RangeOK 287655854086 288696041478 :=
  checked dataBatch13x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x17 : RangeOK 288696041478 289736228870 :=
  checked dataBatch13x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch13x18 : RangeOK 289736228870 290678898694 :=
  checked dataBatch13x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
