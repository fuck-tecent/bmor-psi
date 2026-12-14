import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSingleTargetGluing.Jacobian_TargetDigitsSupplement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Jacobian_AugmentedDiscrepancy
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingInputs.Obstruction_JetAgreement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittBasePowers.Jacobian_BasePowers
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTargetSplitting.Jacobian_TargetSplitting
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaGluingScales.GluingScales

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]


 

variable (p) in
private def input (i : Option a.ι) : MvPolynomial a.Axis (W p a.s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (a.code i)

private def pull : (WP (Option a.ι) a.s (ZMod p)) →ₐ[ZMod p] (WP a.Axis a.s (ZMod p)) :=
  waeval (fun i => expandW (a.input p i))

private lemma eval_input (x : a.Axis → ℤ) (i) :
    eval (center p a.s x) (a.input p i) = center p a.s (a.decode x) i := by
  unfold center input decode
  simpa only [Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p a.s (ZMod p))) x (a.code i)).symm

set_option maxHeartbeats 1500000 in
private lemma eval_pull (x : a.Axis → ℤ) (f : (WP (Option a.ι) a.s (ZMod p))) :
    waeval (center p a.s x) (a.pull f) = waeval (center p a.s (a.decode x)) f := by
  simp only [pull, algHom_waeval, map_waeval_expandW_self, eval_input]

set_option maxHeartbeats 1500000 in
private lemma jet_pull (x : a.Axis → ℤ) {f g : (WP (Option a.ι) a.s (ZMod p))} {d : ℝ}
    (h : Jet (center p a.s (a.decode x)) d f g) :
    Jet (center p a.s x) d (a.pull f) (a.pull g) := by
  apply Jet.expandW
  simpa only [eval_input] using h

set_option maxHeartbeats 1500000 in
private lemma pull_base (i) :
    a.pull (basePower p a.s i) = (aeval (fun j => X (j, 0)) (a.code i)) ^ (lastWeight p a.s) := by
  rw [basePower, map_pow, pull, waeval_X, ← W.base_apply, base_expandW, input, MvPolynomial.map_map,
    rename_eq_aeval, Subsingleton.elim (W.base.comp _) (algebraMap ℤ (ZMod p)),
    aeval_map_algebraMap]
  rfl

set_option maxHeartbeats 1500000 in
private lemma pull_large :
    a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) = (basePower p a.s (ι := a.Axis) none) ^ a.L * a.pull (basePower p a.s (some a.d)) := by
  rw [map_mul, map_pow, pull_base, code, Option.elim_none, aeval_X]
  rfl

set_option maxHeartbeats 1500000 in
private lemma pull_mult :
    (aeval (fun j => X (j, 0)) a.mult) ^ (lastWeight p a.s) = a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) := by
  rw [pull_large, pull_base, mult, map_mul, map_pow, aeval_X, mul_pow, pow_right_comm]
  rfl

 

variable (g : Scale B K H)
include g


section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf


private lemma cost {r : ℝ} (h : Deg (scaledWt p a.size) (r * (lastWeight p a.s)) f) :
    DegreeEnergyBounds (K * r + B) (B ^ 3 / 2) (a.pull f) := by
  constructor
  · let w := fun i => K * a.size i + 1
    have eq : scaledWt p (s := a.s) w = K • scaledWt p a.size + wt p := by
      funext
      simp [w, scaledWt, add_mul, mul_assoc]
    have hs : Deg (scaledWt p w) ((K * r + B) * (lastWeight p a.s)) f := by
      rw [eq, add_mul, mul_assoc]
      exact (h.scaled g.Kpos.le).add_weight hf
    exact hs.waeval_scaled fun i =>
      (((Deg.total _).mono (a.degree_code g i)).map _).expandW
  · refine (hf.to_energy.mono ?_).waeval_energy fun _ => WEnergy.expandW _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact EffectiveVojtaGluingScales.sub_one_mul_natCast_le_half_cube a.hs' g.hB

private lemma rough : DegreeEnergyBounds ((B ^ 3 * K) / 2) (B ^ 3 / 2) (a.pull f) := by
  have h : Deg (scaledWt p a.size) (B ^ 2 * (lastWeight p a.s)) f := by
    rw [sq, mul_assoc]
    exact (hf.scaled g.Bpos.le).mono_weight fun i =>
      mul_le_mul_of_nonneg_right (a.size_le g _) (wt_nonneg p i)
  exact (a.cost g hf h).mono (EffectiveVojtaGluingScales.mul_sq_add_le_half_cube_mul_of_ten_pow_ten_le g.hB g.oneK) le_rfl


private lemma cost_away : Deg (scaledWt p away) (B ^ 3 / 2 * (lastWeight p a.s)) (a.pull f) := by
  refine (hf.mono ?_).waeval_wt fun i => ((a.away_code i).map _).expandW_scaled
  exact mul_le_mul_of_nonneg_right (EffectiveVojtaGluingScales.le_half_cube_of_ten_pow_ten_le g.hB) (Nat.cast_nonneg _)

end

private lemma room :
    B ^ 3 + (K * (a.T - 1 / B) + B) ≤ ((a.T - 1 / B ^ 3) * K) := by
  have gap : B ^ 3 + B + K / B ^ 3 ≤ K / B :=
    EffectiveVojtaGluingScales.cube_add_self_add_div_cube_le_div_of_exp_le g.hB g.expB
  linear_combination gap

 

 


private lemma term {x₀ : a.Axis → ℤ} (hx₀ : (x₀ none : ZMod p) ≠ 0)
    {M Y Z : (WP (Option a.ι) a.s (ZMod p))} (hM : Deg (wt p) (B * (lastWeight p a.s)) M) (hY : Deg (wt p) (B * (lastWeight p a.s)) Y)
    (hZ : Deg (wt p) (B * (lastWeight p a.s)) Z)
    (hy : Deg (scaledWt p a.size) ((a.size (some a.d) - 1 / B) * (lastWeight p a.s)) Y) :
    ∃ c d : (WP a.Axis a.s (ZMod p)), DegreeEnergyBounds ((a.T - 1 / B ^ 3) * K) (B ^ 3) c ∧ DegreeEnergyBounds (B ^ 3 * K) (B ^ 3) d ∧
      waeval (center p a.s x₀) c = 0 ∧
      ∀ x : a.Axis → ℤ,
        Jet (center p a.s (a.decode x)) ((lastWeight p a.s) / 2) Y ((basePower p a.s (some a.d)) * Z) →
        Jet (center p a.s x) ((lastWeight p a.s) / 2) (a.pull (M * Y) - c) (a.pull (basePower p a.s none ^ a.L * (basePower p a.s (some a.d))) * d) := by
  have hb := g.Bpos
  have hk := g.Kpos
  obtain ⟨r, q, hr, hq, zero, mq⟩ := (a.rough g hM).split
    (a.cost_away g hM) (by positivity) (by positivity) a.L hx₀
  refine ⟨r * a.pull Y, q * a.pull Z, ?_, ?_, by rw [map_mul, zero, zero_mul], ?_⟩
  · refine (hr.mul (a.cost g hY hy)).mono ?_ (add_halves _).le
    rw [add_halves]
    
    linear_combination a.size_L g + a.room g
  · exact (hq.mul (a.rough g hZ)).mono (add_halves _).le (add_halves _).le
  · intro x h
    rw [map_mul, mq, add_mul, add_sub_cancel_left, pull_large,
      mul_mul_mul_comm _ (a.pull (basePower p a.s (some a.d))), ← map_mul (a.pull) (basePower p a.s (some a.d))]
    exact (a.jet_pull x h).mul_left _

 

private lemma correct {x₀ : a.Axis → ℤ} (hx : a.decode x₀ = a.z₀)
    (ne : (x₀ none : ZMod p) ≠ 0) (F : Finset (a.Axis → ℤ))
    (discrepancy : HasDiscrepancy p a.s B a.T H a.d a.L a.z₀ (F.image a.decode)) :
    ∃ f u : (WP a.Axis a.s (ZMod p)), Obstruction.HasAgreement (B ^ 3) a.T K a.mult x₀ F f u := by
  obtain ⟨I, fin, V, W', M, Y, Z, hV, hW, hM, hY, hZ, v, y, nv, jet⟩ := discrepancy
  choose c d hc hd zero terms using fun i =>
    a.term g ne (hM i) (hY i) (hZ i) (y i)
  let f := a.pull V - ∑ i, c i
  let u := a.pull W' + ∑ i, d i
  
  have hb := g.Bpos
  have hk := g.Kpos
  have he : B ^ 3 / 2 ≤ B ^ 3 := half_le_self (by positivity)
  have hf : DegreeEnergyBounds ((a.T - 1 / B ^ 3) * K) (B ^ 3) f := by
    refine ((a.cost g hV v).mono ?_ he).sub (DegreeEnergyBounds.sum hc)
    exact (le_add_of_nonneg_left (by positivity)).trans (a.room g)
  have hu : DegreeEnergyBounds (B ^ 3 * K) (B ^ 3) u :=
    ((a.rough g hW).mono (half_le_self (by positivity)) he).add (DegreeEnergyBounds.sum hd)
  refine ⟨f, u, hf.deg, hf.en, hu.deg, hu.en, ?_, ?_⟩
  · 
    change waeval (center p a.s x₀) f ≠ 0
    simpa only [f, map_sub, map_sum, zero, Finset.sum_const_zero, sub_zero,
      eval_pull, hx] using nv
  · 
    intro x hxF
    obtain ⟨hv, hy⟩ := jet _ (Finset.mem_image_of_mem _ hxF)
    refine ((a.jet_pull x hv).sub (Jet.refl _)).trans ?_
    unfold u
    rw [show p ^ (a.s - 1) = (lastWeight p a.s) from rfl, pull_mult, map_add, map_mul, map_sum,
      (add_sub_assoc), ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    exact (Jet.refl _).add (Jet.sum fun i _ => terms i x (hy i))

end Augmented

 
theorem nonempty_jetAgreement (g : Scale B K H) (a : Augmented B K H) : Nonempty Obstruction.JetAgreement := by
  obtain ⟨x, hx, small⟩ := a.target g
  have val := a.value_mult hx
  have one := g.oneB.trans g.cube
  refine ⟨{
    C := B ^ 3
    d := a.T
    K := K
    H := H
    hC := g.hB.trans g.cube
    hd := (div_le_one_of_le₀ one (zero_le_one.trans one)).trans a.hT
    hd' := a.hT'.trans g.cube
    hK := g.hK
    hH := g.hH
    s := a.s
    hs := a.hs
    hs' := a.hs'.trans g.cube
    σ := a.Axis
    card := a.card_axis g
    label := a.label ∘ a.decode
    z₀ := x
    good := show a.label (a.decode x) from hx.symm ▸ a.good
    small := small
    e := a.e
    e_ne := a.e_ne
    e_le := a.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right g.cube g.Hpos.le))
    lift := a.lift_digits g hx
    m₀ := a.mult
    degree := a.degree_mult g
    norm := a.norm_mult g
    value := by rw [val, Real.log_exp]
    nonvanishing := ?_
    agree := ?_
  }⟩
  · exact_mod_cast (abs_pos.mp (val.symm ▸ Real.exp_pos _))
  · intro F hF
    have good : ∀ z ∈ F.image a.decode, a.label z := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact hF w hw
    have ne : x none ≠ 0 := by
      rw [← a.decode_none x, hx]
      exact_mod_cast a.base_pos.ne'
    refine ((a.jets _ good).and_eventually (eventually_cast_ne ne)).mono ?_
    rintro p ⟨⟨inst, discrepancy⟩, hp⟩
    exact ⟨inst, a.correct g hx hp F discrepancy⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
