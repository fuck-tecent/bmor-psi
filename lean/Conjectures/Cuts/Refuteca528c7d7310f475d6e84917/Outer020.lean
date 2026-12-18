import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer015
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer019
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part030Tensor
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Discriminant
import Mathlib.Tactic.Linarith

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src186

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

open NumberField

variable {s U a G M : ℕ} {B : ℝ}

theorem raw_bound {c e e' : ℤ} {p : ℤ[X]} (hB : 2 ≤ B) (hc : |(c:ℝ)| ≤ B)
    (he : |(e:ℝ)| ≤ 1) (he' : |(e':ℝ)| ≤ 1) (hp : UL B 4 p) :
    UL B 6 (raw c e e' p) := by
  have h1 : 1 ≤ B := by linarith
  have hx : UL B 0 (C e * X) := by
    apply (ul1_mul_le _ _).trans
    rwa [ul1_C,ul1_X,pow_zero,mul_one]
  have h₁ : UL B 1 (C c) := UL.given (by rw [ul1_C]; exact hc)
  have h₂ : UL B 0 (C e') := by rwa [UL,ul1_C,pow_zero]
  exact h₁.mul ((hx.raise h1 (by decide : 0 ≤ 4)).add (h₂.mul hp) hB)

namespace Star
variable (S : Star a U) (h : G.Coprime M)
theorem sim_bound [NeZero M] (hG : 0 < G) (hb : Newton.Scale s U B)
    (hgm : (G:ℝ)*M ≤ B) (hg : (1+((3*U:ℕ):ℝ))^(3*U) ≤ B) :
    UL B 3 (S.sim h) := by
  have hE : UL B 2 (S.E h) := by
    have hd := (S.degree_E h).trans_lt (Nat.lt_succ_self _)
    apply (ul1_le_of_coeff hd (fun j _ => (S.small_E h hG j).trans hgm)).trans
    rw [Nat.cast_succ,sq]
    exact mul_le_mul_of_nonneg_right (hb.hdeg (by omega)) (zero_le_one.trans hb.one)
  have h0 : UL B 1 (grid 0 (3*U)) := UL.given ((grid_bound _ _).trans (by simpa using hg))
  exact (h0.raise hb.one (by decide : 1 ≤ 2)).add hE hb.two

theorem denom_bound [NeZero M] (hU : 0 < U) (hb : Newton.Scale s U B)
    (hm : (M:ℝ) ≤ B) : UL B 2 (S.denom M) := by
  apply UL.ofSmallLift hm
  exact hb.hdeg ((S.denom_degree hU).trans (by omega))

theorem num_bound [NeZero M] [Nontrivial (ZMod M)] (hU : 0 < U) (hb : Newton.Scale s U B)
    (hm : (M:ℝ) ≤ B) {H H' : ℤ[X]}
    (hd : H.natDegree ≤ 3*U-1) (hd' : H'.natDegree ≤ 3*U-1)
    (hH : UL B 6 H') (hs : UL B 3 (S.sim h)) : UL B 9 (S.num h H H') := by
  have hc : UL B 2 (adjust a U M H H') := by
    apply UL.ofSmallLift hm
    exact hb.hdeg ((adjust_degree (H:=H) (H':=H')).trans (by omega))
  exact ((S.denom_bound hU hb hm).mul hH).sub ((hc.mul hs).raise hb.one (by decide)) hb.two
end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def auxRadius : ℝ := (2+((D.l i + D.U i:ℕ):ℝ)+6*D.U i) * (2*D.radius j i)

theorem auxRadius_ge :
    2 + ((D.l i + D.U i:ℕ):ℝ) + 6*D.U i ≤ D.auxRadius j i :=
  le_mul_of_one_le_right (by positivity) (by linarith [D.one_le_radius j i])

theorem auxRadius_le : 2 * D.radius j i ≤ D.auxRadius j i :=
  le_mul_of_one_le_left (by linarith [D.one_le_radius j i])
    (by linarith [Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),Nat.cast_nonneg (α:=ℝ) (D.U i)])

structure AuxSize (j : ι) (i : Fin 2) (s : ℕ) (B : ℝ) : Prop where
  scale : Newton.Scale s (D.U i) B
  radius : D.auxRadius j i ^ (D.l i + D.U i) ≤ B
  denom : |(D.c:ℝ)| ≤ B

theorem auxRadius_power (h : D.AuxSize j i s B) {R : ℝ} {n : ℕ}
    (hn : n ≤ D.l i + D.U i) (hr : 0 ≤ R) (hR : R ≤ D.auxRadius j i) : R^n ≤ B :=
  ((pow_le_pow_left₀ hr hR n).trans (pow_le_pow_right₀
    (by linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),
      Nat.cast_nonneg (α:=ℝ) (D.U i)]) hn)).trans h.radius

theorem gm_bound (h : D.AuxSize j i s B) : (D.G j:ℝ)*D.M j ≤ B :=
  (D.GM_le j i).trans (D.auxRadius_power j i h (by omega)
    (by linarith [D.one_le_radius j i]) (by linarith [D.auxRadius_le j i,D.one_le_radius j i]))

theorem m_bound (h : D.AuxSize j i s B) : (D.M j:ℝ) ≤ B :=
  (le_mul_of_one_le_left (by positivity) (by exact_mod_cast D.G_pos j)).trans
    (D.gm_bound j i h)

theorem ul1_P (h : D.AuxSize j i s B) : UL B 4 (D.P j i) := by
  let m := D.l i + D.U i
  have h1 : 1+(m:ℝ) ≤ D.auxRadius j i := by
    unfold m; linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have h2 : 3 ≤ D.auxRadius j i := by
    linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i),
      (by exact_mod_cast D.hU i : 1 ≤ (D.U i:ℝ))]
  have h3 : 0 < m := by unfold m; have := D.hU i;omega
  have ha := D.auxRadius_power j i h le_rfl (by positivity) h1
  have hb := D.auxRadius_power j i h le_rfl (by linarith [D.one_le_radius j i]) (D.auxRadius_le j i)
  have hc : (m:ℝ)+1 ≤ B :=
    (show (m:ℝ)+1 ≤ (1+(m:ℝ))^m by
      rw [add_comm];exact le_self_pow₀ (by simp) h3.ne').trans ha
  have hd := D.auxRadius_power j i h le_rfl (by norm_num) h2
  have h0 := zero_le_one.trans h.scale.one
  have hr := zero_le_one.trans (D.one_le_radius j i)
  apply (D.P_bound j i).trans
  change (1+(m:ℝ))^m * (2*D.radius j i)^m * ((m:ℝ)+1) * 3^m ≤ B^4
  rw [show B^4 = B * B * B * B by ring]
  gcongr

theorem aux_body (A : Probes.Vars k → ℤ) (hA : Signs A) (h : D.AuxSize j i s B) :
    Body (D.U i) B (D.auxChart j A i) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  let : Fact (1 < D.M j) := ⟨D.M_gt j⟩
  have h₁ : (D.trueH A i).natDegree ≤ 3*D.U i-1 :=
    (degree_interpolate _ _ _ _).trans (by omega)
  have h₂ : (D.auxH j A i).natDegree ≤ 3*D.U i-1 :=
    (D.S i).degree_raw (D.coprime j) (D.hU i) (D.G_pos j) (D.hm i) _ _ _
  have h₃ := (D.S i).degree_num (D.coprime j) (D.hU i) h₁ h₂
  have hg : (1+((3*D.U i:ℕ):ℝ))^(3*D.U i) ≤ B := by
    apply D.auxRadius_power j i h (D.hm i) (by positivity)
    have hm : ((3*D.U i:ℕ):ℝ) ≤ ((D.l i + D.U i:ℕ):ℝ) := by exact_mod_cast D.hm i
    linarith [D.auxRadius_ge j i,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have hf := (D.S i).sim_bound (D.coprime j) (D.G_pos j) h.scale (D.gm_bound j i h) hg
  have hu := D.hU i
  have hm := D.m_bound j i h
  have hj := (D.S i).num_bound (D.coprime j) hu h.scale hm h₁ h₂
    (raw_bound h.scale.two h.denom (hA _) (hA _) (D.ul1_P j i h)) hf
  exact ⟨((D.S i).degree_sim (D.coprime j) hu).le, (D.S i).denom_degree hu, h₃.trans (by omega),
    hf.raise h.scale.one (by decide),
    ((D.S i).denom_bound hu h.scale hm).raise h.scale.one (by decide),hj.raise h.scale.one (by decide)⟩

theorem aux_bounds (A : Probes.Vars k → ℤ) (hA : Signs A) (h : D.AuxSize j i s B) :
    MvPolynomial.degreeOf 0 ((D.auxChannel j A s).R i) ≤ Newton.cost s * D.U i ∧
    MvPolynomial.degreeOf 1 ((D.auxChannel j A s).R i) ≤ Newton.cost s ∧
    ‖(D.auxChannel j A s).R i‖ ≤ B^(20 * Newton.cost s) :=
  (D.aux_body j i A hA h).flat_bounds h.scale

variable {K : Type*} [Field K] [NumberField K]

theorem xi_power (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B) :
    (1+‖σ (D.xi w i)‖)^(3*D.U i) ≤ B := by
  apply D.auxRadius_power w.1 i h (D.hm i) (by positivity)
  rw [auxRadius]
  have hh := D.xi_bound i w σ
  have hr := D.one_le_radius w.1 i
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D.l i+D.U i)) (zero_le_one.trans hr),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D.U i)) (zero_le_one.trans hr)]

theorem den_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B) :
    ‖σ (D.den w i)‖ ≤ B^17 := by
  have h0 : Signs (fun _ : Probes.Vars k => 0) := fun _ => by simp
  have he := (D.aux_body w.1 i _ h0 h).den_eval h.scale _ (D.xi_power i w σ h)
  rw [auxChart,Star.aux_d_independent] at he
  rw [den,←eval_map_apply,Polynomial.map_map,
    RingHom.ext_int (σ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom ℂ)]
  exact he

theorem coeff_bound (w : D.Label K) (σ : 𝓞 K →+* ℂ) (h : D.AuxSize w.1 i s B)
    (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) :
    ‖σ (D.weight w i b e inv l)‖ ≤ B^2 * (D.ℓ w.1:ℝ)^b := by
  apply (D.weight_bound i b e w inv l σ).trans
  rw [sq,mul_right_comm]
  have h0 := zero_le_one.trans h.scale.one
  have hU : 3 * (D.U i:ℝ) ≤ B := by
    linarith [h.scale.len,Nat.cast_nonneg (α:=ℝ) (D.U i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hU (D.xi_power i w σ h) (by positivity) h0)
    (by positivity)

end Plan

end Singmaster.Roots
end

end Src186

section Src187

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s U : ℕ} {B R : ℝ}

theorem Newton.Scale.enlarge (h : Newton.Scale s U B) (hr : B ≤ R) : Newton.Scale s U R :=
  ⟨h.two.trans hr, h.len.trans hr, h.cut.trans hr⟩

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2) (s : ℕ)

def commonCap : ℝ := (2 + 8*(D.U i:ℝ) + s) * (D.c:ℝ)
def trueCap : ℝ := D.commonCap i s * (1+(D.l i:ℝ))^(D.l i) *
  nodeSize (D.a i) (D.U i)^(3*D.U i)
def auxCap : ℝ := D.commonCap i s * D.auxRadius j i ^ (D.l i + D.U i)

theorem c_one : 1 ≤ (D.c:ℝ) := by
  exact_mod_cast (show (1:ℤ) ≤ D.c by have := D.c_pos;omega)

theorem c_bound : (D.c:ℝ) ≤ ((1:ℝ)+D.U 0)^(D.U 0) * ((1:ℝ)+D.U 1)^(D.U 1) := by
  have h (n : ℕ) : (((n-1).factorial:ℕ):ℝ) ≤ ((1:ℝ)+n)^n := by
    have h1 := Nat.factorial_le_pow (n-1)
    have h2 := Nat.pow_le_pow_left (by omega : n-1 ≤ 1+n) (n-1)
    have h3 := Nat.pow_le_pow_right (by omega : 0 < 1+n) (by omega : n-1 ≤ n)
    exact_mod_cast h1.trans (h2.trans h3)
  rw [c,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_le_mul (h _) (h _) (by positivity) (by positivity)

theorem commonScale : Newton.Scale s (D.U i) (D.commonCap i s) := by
  have h₀ : Newton.Scale s (D.U i) (2 + 8*(D.U i:ℝ) + s) := by
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (D.U i), Nat.cast_nonneg (α:=ℝ) s]
  exact h₀.enlarge (le_mul_of_one_le_right (by positivity) D.c_one)

theorem c_cap : |(D.c:ℝ)| ≤ D.commonCap i s := by
  rw [abs_of_nonneg (zero_le_one.trans D.c_one)]
  exact le_mul_of_one_le_left (zero_le_one.trans D.c_one)
    (by linarith [Nat.cast_nonneg (α:=ℝ) (D.U i),Nat.cast_nonneg (α:=ℝ) s])

theorem true_size : D.TrueSize i s (D.trueCap i s) := by
  let a := D.a i
  let U := D.U i
  let l := D.l i
  have hc := (D.commonScale i s).one
  have hn : 1 ≤ nodeSize a U := by linarith [nodeSize_big a U]
  have hl : 1 ≤ (1+(l:ℝ))^l := one_le_pow₀ (by simp)
  have hN := one_le_pow₀ (n:=3*U) hn
  have hh : D.commonCap i s ≤ D.trueCap i s :=
    (le_mul_of_one_le_right (zero_le_one.trans hc) hl).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hl)) hN)
  refine ⟨(D.commonScale i s).enlarge hh,
    le_mul_of_one_le_left (zero_le_one.trans hN) (one_le_mul_of_one_le_of_one_le hc hl),
    (D.c_cap i s).trans hh, ?_⟩
  intro u hu
  have hy : (trueY a l U u:ℝ) ≤ (l:ℝ)^l * ((a:ℝ)+U)^U :=
    by exact_mod_cast trueY_le hu.le
  apply hy.trans
  apply mul_le_mul _ _ (by positivity)
    (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hl))
  · exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
      (le_mul_of_one_le_left (zero_le_one.trans hl) hc)
  · apply (pow_le_pow_left₀ (by positivity)
      (show (a:ℝ)+U ≤ nodeSize a U by unfold nodeSize;linarith [Nat.cast_nonneg (α:=ℝ) U]) _).trans
    exact pow_le_pow_right₀ hn (by omega)

theorem aux_size : D.AuxSize j i s (D.auxCap j i s) := by
  have hc := (D.commonScale i s).one
  have hr : 1 ≤ D.auxRadius j i := by
    linarith [D.auxRadius_le j i,D.one_le_radius j i]
  have hp := one_le_pow₀ (n:=D.l i+D.U i) hr
  have hh : D.commonCap i s ≤ D.auxCap j i s :=
    le_mul_of_one_le_right (zero_le_one.trans hc) hp
  exact ⟨(D.commonScale i s).enlarge hh,le_mul_of_one_le_left
    (zero_le_one.trans hp) hc,(D.c_cap i s).trans hh⟩

theorem log_commonCap : Real.log (D.commonCap i s) =
    Real.log (2+8*(D.U i:ℝ)+s) + Real.log D.c := by
  exact Real.log_mul (by positivity) (zero_lt_one.trans_le D.c_one).ne'

theorem log_trueCap : Real.log (D.trueCap i s) =
    Real.log (D.commonCap i s) + D.l i * Real.log (1+(D.l i:ℝ)) +
       (3 * (D.U i:ℝ)) * Real.log (nodeSize (D.a i) (D.U i)) := by
  have hc := zero_lt_one.trans_le (D.commonScale i s).one
  have hn : 0 < nodeSize (D.a i) (D.U i) := by linarith [nodeSize_big (D.a i) (D.U i)]
  rw [trueCap,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_mul,Nat.cast_ofNat]

theorem log_auxCap : Real.log (D.auxCap j i s) =
    Real.log (D.commonCap i s) + ((D.l i+D.U i:ℕ):ℝ) *
      (Real.log (2+((D.l i + D.U i:ℕ):ℝ)+6*D.U i) +
      (Real.log 2 + (2 * Real.log (1+3*(D.U i:ℝ)) + Real.log (1+(k:ℝ)) +
      ((k:ℝ)+1)*D.r*Real.log (D.ℓ j)/D.U i))) := by
  have hc := zero_lt_one.trans_le (D.commonScale i s).one
  have hr := zero_lt_one.trans_le (D.one_le_radius j i)
  rw [auxCap,auxRadius,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),D.radius_log,logLoss]

end Plan

end Singmaster.Roots
end

end Src187

section Src188

noncomputable section
namespace Singmaster.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ABC.Witt
open Singmaster.Graph Singmaster.Transport
open Singmaster.Roots (Plan)
open Singmaster.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}
open Real (exp)
variable {Z : ℝ}

def width : Fin 4 → ℕ := pick D.U (fun _ => 1)
def time (Z : ℝ) (r : Fin 4) : ℝ := 17*Z / width D r

theorem width_pos (r : Fin 4) : 0 < width D r := by
  refine at_all (P:=fun r => 0 < width D r) ?_ ?_ r
  · intro i; simpa only [width,pick_first] using D.hU i
  · intro i; simp [width]

theorem time_nonneg (hz : 0 ≤ Z) (r : Fin 4) : 0 ≤ time D Z r :=
  div_nonneg (by positivity) (Nat.cast_nonneg _)

theorem enough_x {E : Type*} [SeminormedAddCommGroup E] {x : E} (i : Fin 2) (h : (1+‖x‖)^(3*D.U i) ≤ exp Z) :
    ‖x‖ ≤ exp (time D Z (axis i 0)) := by
  have hu : (0:ℝ) < D.U i := by exact_mod_cast D.hU i
  have hZ := Real.one_le_exp_iff.mp
    ((one_le_pow₀ (by simp : 1 ≤ 1+‖x‖) (n:=3*D.U i)).trans h)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
    (show 3*D.U i ≠ 0 by have := D.hU i; omega)).mp
  refine (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
    (h.trans ?_)
  rw [← Real.exp_nat_mul,Real.exp_le_exp,time,width,pick_first]
  push_cast
  field_simp
  linarith

theorem enough_d {B : ℝ} (i : Fin 2) (hB : 0 ≤ B) (h : B ≤ exp Z) :
    B^17 ≤ exp (time D Z (axis i 1)) := by
  refine (pow_le_pow_left₀ hB h _).trans_eq ?_
  rw [←Real.exp_nat_mul,time,width,pick_second]
  norm_num

structure Ceiling (m : Fin 4 → ℕ) (ν : ℕ) (Z : ℝ) : Prop where
  pos : 0 < ν
  nonneg : 0 ≤ Z
  nodes : ∀ i, (m i:ℝ) ≤ exp (time D Z i)

variable {s : ℕ} {e : ℤ} (hc : Ceiling D m ν Z) (he : |e| = 1)

omit [NumberField K] in
theorem signed (f : 𝓞 K →+* ℂ) (he : |e| = 1) : ‖f (e:𝓞 K)‖ = 1 := by
  rw [map_intCast,Complex.norm_intCast,← Int.cast_abs,he,Int.cast_one]

include hc he in
theorem base_small (u : Labels D.U) (hB : ∀ i, D.trueCap i s ≤ exp Z) :
    ∀ r, (baseOp D K u e r).Small (m r) ν (time D Z r) 0 := by
  apply at_all
  · intro i
    rw [baseOp,pick_first]
    refine ⟨one_ne_zero,Nat.one_pos,rfl,hc.pos,time_nonneg D hc.nonneg _,hc.nodes _,?_,?_,?_⟩
    · intro f
      simp only [Axis.Op.plain,map_mul,norm_mul,signed f he,one_mul]
      rw [map_intCast,Complex.norm_intCast,trueX]
      have h := (D.true_size i s).nodes.trans (hB i)
      have hu := Roots.true_node_bound (a:=D.a i) (u i).isLt
      rw [← Real.norm_eq_abs] at hu ⊢
      exact enough_x D i ((pow_le_pow_left₀ (by positivity) hu _).trans h)
    · intro f
      simpa [Axis.Op.plain] using Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg (axis i 0))
    · intros; simp [Axis.Op.plain]
  · intro i
    rw [baseOp,pick_second]
    refine ⟨Int.cast_ne_zero.mpr (D.trueDen_ne u i),Nat.one_pos,rfl,hc.pos,
      time_nonneg D hc.nonneg _,hc.nodes _,?_,?_,?_⟩
    · intro f
      rw [show (Axis.Op.plain (e:𝓞 K) (D.trueDen u i)).num = (e:𝓞 K) from rfl,signed f he]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
    · intro f
      simp only [Axis.Op.plain,map_intCast,Complex.norm_intCast]
      exact (D.trueDen_bound i (D.true_size i s) u).trans
        (enough_d D i (zero_le_one.trans (D.true_size i s).scale.one) (hB i))
    · intros; simp [Axis.Op.plain]

include hc he in
theorem aux_small (w : D.Label K) (hB : ∀ i, D.auxCap w.1 i s ≤ exp Z)
    (hb : 0 < b) (hb' : b ≤ ν) :
    ∀ r, (auxOp D w b e r).Small (m r) ν (time D Z r) (2*Z+b*Real.log (D.ℓ w.1)) := by
  have hw (i : Fin 2) (a : Bool) (f : 𝓞 K →+* ℂ) (l : ℕ) :
      ‖f (D.weight w i b e a l)‖ ≤ exp (2*Z+b*Real.log (D.ℓ w.1)) := by
    have hp : (0:ℝ) < D.ℓ w.1 := by exact_mod_cast (D.hp w.1).pos
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
    refine (D.coeff_bound i w f (D.aux_size w.1 i s) b e a l).trans ?_
    have h := pow_le_pow_left₀ (zero_le_one.trans (D.aux_size w.1 i s).scale.one) (hB i) 2
    rw [←Real.exp_nat_mul] at h
    push_cast at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  apply at_all
  · intro i
    rw [auxOp,pick_first]
    refine ⟨one_ne_zero,hb,D.weight_zero w i b e false,hb',time_nonneg D hc.nonneg _,hc.nodes _,
      ?_,?_,fun f l _ => hw i false f l⟩
    · intro f
      simp only [map_mul,norm_mul,signed f he,one_mul]
      exact enough_x D i ((D.xi_power i w f (D.aux_size w.1 i s)).trans (hB i))
    · intro f
      rw [map_one,norm_one]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
  · intro i
    rw [auxOp,pick_second]
    refine ⟨D.den_ne w i,hb,D.weight_zero w i b e true,hb',time_nonneg D hc.nonneg _,hc.nodes _,
      ?_,?_,fun f l _ => hw i true f l⟩
    · intro f
      simp only [signed f he]
      exact Real.one_le_exp_iff.mpr (time_nonneg D hc.nonneg _)
    · intro f
      exact (D.den_bound i w f (D.aux_size w.1 i s)).trans
        (enough_d D i (zero_le_one.trans (D.aux_size w.1 i s).scale.one) (hB i))

def expense (m : Fin 4 → ℕ) (ν : ℕ) (Z W : ℝ) : ℝ :=
  2*∑ i, (W + 6*m i*ν*(time D Z i+1))

include hc in
theorem base_design (u : Labels D.U) (hB : ∀ i, D.trueCap i s ≤ exp Z) :
    Design (base D K m ν M u) (expense D m ν Z 0) :=
  Relay.design (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
    (T:=time D Z) (W:=fun _ => 0)
    (base_small D hc (by simp : |(1:ℤ)|=1) u hB)
    (base_small D hc (by simp : |(-1:ℤ)|=1) u hB)

include hc in
theorem aux_design (w : D.Label K) (hB : ∀ i, D.auxCap w.1 i s ≤ exp Z)
    (hb : 0 < b) (hb' : b ≤ ν) :
    Design (aux D m ν M b w) (expense D m ν Z (2*Z+b*Real.log (D.ℓ w.1))) :=
  Relay.design (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
    (T:=time D Z) (W:=fun _ => 2*Z+b*Real.log (D.ℓ w.1))
    (aux_small D hc (by simp : |(1:ℤ)|=1) w hB hb hb')
    (aux_small D hc (by simp : |(-1:ℤ)|=1) w hB hb hb')

theorem expense_le {C W : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ Z)
    (h : ∀ i, ((m i:ℝ)*ν) ≤ C * width D i) (hv : ∀ i, (width D i:ℝ) ≤ Z) :
    expense D m ν Z W ≤ 8*(W+108*C*Z) := by
  unfold expense
  have ht (i : Fin 4) : 6*m i*ν*(time D Z i+1) ≤ 108*C*Z := by
    have hp : (0:ℝ) < width D i := by exact_mod_cast width_pos D i
    calc
      _ = 6*((m i:ℝ)*ν)*(time D Z i+1) := by ring
      _ ≤ 6*(C * width D i)*(time D Z i+1) := by
        have := time_nonneg D hz i
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (by norm_num))
          (by positivity)
      _ = 6*C*(17*Z+width D i) := by unfold time; field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (hv i) hC]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_card_nsmul Finset.univ _ (W+108*C*Z) (fun i _ => add_le_add le_rfl (ht i)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  push_cast;ring

theorem ceiling_of_max (hν : 0 < ν) (hZ : 0 ≤ Z) {L : ℝ}
    (h : ∀ i, (m i:ℝ) ≤ exp L) (hf : ∀ i, L*width D i ≤ 17*Z) :
    Ceiling D m ν Z := by
  refine ⟨hν,hZ,fun i => (h i).trans (Real.exp_le_exp.mpr ?_)⟩
  exact (le_div_iff₀ (by exact_mod_cast width_pos D i : (0:ℝ) < width D i)).mpr (hf i)

end Singmaster.Journey
end

end Src188

section Src189

namespace Singmaster.Price
open Polynomial NumberField Filter

private theorem exists_prime_dvd_eval_avoiding
    (f : ℤ[X]) (hf : f.natDegree ≠ 0) (m : ℤ) (hm : m ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      ∃ z : ℤ, f.eval z ≠ 0 ∧ (p : ℤ) ∣ f.eval z := by
  classical
  have := f.tendstoCofinite_of_natDegree_ne_zero hf
  obtain ⟨a, ha⟩ :=
    (Filter.TendstoCofinite.finite_preimage f.eval (Set.finite_singleton 0)).exists_notMem
  change f.eval a ≠ 0 at ha
  let u : ℤ → ℤ := fun x ↦ a + f.eval a * m * x
  have hu : Function.Injective u := by
    intro x y h
    exact mul_left_cancel₀ (mul_ne_zero ha hm) (add_left_cancel h)
  have := Filter.tendstoCofinite_of_injective hu
  have := Filter.TendstoCofinite.comp u f.eval
  have hfinite : ({0, f.eval a, -f.eval a} : Set ℤ).Finite := by simp
  obtain ⟨x, hx⟩ :=
    (Filter.TendstoCofinite.finite_preimage (f.eval ∘ u) hfinite).exists_notMem
  have hvals : f.eval (u x) ≠ 0 ∧ f.eval (u x) ≠ f.eval a ∧
      f.eval (u x) ≠ -f.eval a := by simpa using hx
  obtain ⟨t, ht⟩ := sub_dvd_eval_sub (u x) a f
  have heq : f.eval (u x) = f.eval a * (1 + m * x * t) := by
    dsimp [u] at ht
    nlinarith [ht]
  have hk : (1 + m * x * t).natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · exact hvals.2.1 (by simpa [h] using heq)
    · exact hvals.2.2 (by simpa [h] using heq)
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk
  have hpk' : (p : ℤ) ∣ 1 + m * x * t := Int.natCast_dvd.mpr hpk
  refine ⟨p, hp, ?_, u x, hvals.1, ?_⟩
  · intro hpm
    have hone : (p : ℤ) ∣ 1 := by
      simpa using dvd_sub hpk' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm x) t)
    have : p ∣ 1 := by exact_mod_cast hone
    exact hp.not_dvd_one this
  · rw [heq]
    exact dvd_mul_of_dvd_right hpk' _

private theorem exists_integral_powerBasis (L : Type*) [Field L] [NumberField L] :
    ∃ B : PowerBasis ℚ L, IsIntegral ℤ B.gen := by
  let B := Field.powerBasisOfFiniteOfSeparable ℚ L
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) (Rₘ := ℚ) B.gen B.isIntegral_gen
  let x : L := (m : ℤ) • B.gen
  have hx : IsIntegral ℤ x := hm
  have hm0 : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
  have htop : Algebra.adjoin ℚ {x} = ⊤ := by
    apply B.adjoin_eq_top_of_gen_mem_adjoin
    have h := (Algebra.adjoin ℚ {x}).smul_mem
      (Algebra.subset_adjoin (Set.mem_singleton x)) (((m : ℤ) : ℚ)⁻¹)
    convert h using 1
    dsimp [x]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  let B' := PowerBasis.ofAdjoinEqTop' (hx.tower_top : IsIntegral ℚ x) htop
  exact ⟨B', by simpa [B'] using hx⟩

private theorem exists_integer_mem_conductor
    (L : Type*) [Field L] [NumberField L]
    (B : PowerBasis ℚ L) (hint : IsIntegral ℤ B.gen) :
    ∃ d : ℤ, d ≠ 0 ∧
      (d : 𝓞 L) ∈ conductor ℤ (⟨B.gen, hint⟩ : 𝓞 L) := by
  let θ : 𝓞 L := ⟨B.gen, hint⟩
  have hdint : IsIntegral ℤ (Algebra.discr ℚ B.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [B.basis_eq_pow]
    exact hint.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  have hd0 : d ≠ 0 := by
    intro h
    have hn := (Algebra.discr_isUnit_of_basis ℚ B.basis).ne_zero
    apply hn
    rw [← hd, h, map_zero]
  refine ⟨d, hd0, ?_⟩
  change ∀ z : 𝓞 L, (d : 𝓞 L) * z ∈ Algebra.adjoin ℤ {θ}
  intro z
  have hz := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint
    (NumberField.RingOfIntegers.isIntegral_coe z)
  have hmap : (Algebra.adjoin ℤ {θ}).map (IsScalarTower.toAlgHom ℤ (𝓞 L) L) =
      Algebra.adjoin ℤ {B.gen} := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  have hz' : algebraMap (𝓞 L) L ((d : 𝓞 L) * z) ∈
      (Algebra.adjoin ℤ {θ}).map (IsScalarTower.toAlgHom ℤ (𝓞 L) L) := by
    rw [hmap]
    convert hz using 1
    simp only [map_mul, map_intCast, ← hd, Algebra.smul_def]
    simp
  obtain ⟨y, hy, heq⟩ := hz'
  have heq' : y = (d : 𝓞 L) * z :=
    (FaithfulSMul.algebraMap_injective (𝓞 L) L) heq
  exact heq' ▸ hy

private theorem integral_generator_exponent_ne_zero
    (L : Type*) [Field L] [NumberField L]
    (B : PowerBasis ℚ L) (hint : IsIntegral ℤ B.gen) :
    RingOfIntegers.exponent (⟨B.gen, hint⟩ : 𝓞 L) ≠ 0 := by
  obtain ⟨d, hd0, hd⟩ := exists_integer_mem_conductor L B hint
  change Ideal.absNorm (Ideal.under ℤ (conductor ℤ (⟨B.gen, hint⟩ : 𝓞 L))) ≠ 0
  rw [ne_eq, Ideal.absNorm_eq_zero_iff]
  intro h
  have hm : d ∈ Ideal.under ℤ (conductor ℤ (⟨B.gen, hint⟩ : 𝓞 L)) := hd
  rw [h, Ideal.mem_bot] at hm
  exact hd0 hm

theorem frequently_red (K : Type*) [Field K] [NumberField K] :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime), Nonempty (𝓞 K →+* ZMod p) := by
  obtain ⟨B, hint⟩ := exists_integral_powerBasis K
  let θ : 𝓞 K := ⟨B.gen, hint⟩
  let f := minpoly ℤ θ
  have hf : f.natDegree ≠ 0 := (minpoly.natDegree_pos θ.isIntegral).ne'
  have he : RingOfIntegers.exponent θ ≠ 0 := integral_generator_exponent_ne_zero K B hint
  apply frequently_atTop.mpr
  intro M
  let m : ℤ := (RingOfIntegers.exponent θ : ℤ) * (M.factorial : ℤ)
  have hm : m ≠ 0 := mul_ne_zero (by exact_mod_cast he) (by exact_mod_cast M.factorial_ne_zero)
  obtain ⟨p, hp, hpm, n, _, hn⟩ := exists_prime_dvd_eval_avoiding f hf m hm
  have hpM : M < p := by
    by_contra! h
    have hpFac : p ∣ M.factorial := Nat.dvd_factorial hp.pos h
    exact hpm (dvd_mul_of_dvd_right (by exact_mod_cast hpFac) _)
  have hpe : ¬ p ∣ RingOfIntegers.exponent θ := by
    intro h
    exact hpm (dvd_mul_of_dvd_left (by exact_mod_cast h) _)
  have : Fact p.Prime := ⟨hp⟩
  let g := f.map (Int.castRingHom (ZMod p))
  have hroot : g.eval₂ (RingHom.id _) (n : ZMod p) = 0 := by
    have hzero : ((f.eval n : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    simpa [g, eval₂_id, eval_map, eval₂_at_intCast] using hzero
  let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan hpe
  exact ⟨p, hpM.le, ‹Fact p.Prime›, ⟨(AdjoinRoot.lift (RingHom.id (ZMod p)) (n : ZMod p) hroot).comp
      (e.symm.toRingHom.comp (Ideal.Quotient.mk _))⟩⟩

theorem exists_order (K : Type*) [Field K] [NumberField K] :
    ∃ (A : Subalgebra ℤ (𝓞 K)) (_ : PowerBasis ℤ A) (d : ℤ),
      d ≠ 0 ∧ ∀ x : 𝓞 K, (d : 𝓞 K) * x ∈ A := by
  obtain ⟨B, hi⟩ := exists_integral_powerBasis K
  obtain ⟨d, hd, hcon⟩ := exists_integer_mem_conductor K B hi
  let θ : 𝓞 K := ⟨B.gen, hi⟩
  exact ⟨Algebra.adjoin ℤ {θ}, Algebra.adjoin.powerBasis' θ.isIntegral, d, hd, hcon⟩

end Singmaster.Price

end Src189

section Src190

noncomputable section
namespace Singmaster.Price

open Polynomial NumberField Filter OAI.NumberTheory.ABC.Witt

theorem eventually_red_ne_zero {K : Type*} [Field K] {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {A : Type*} [CommRing A]

private lemma aeval_int_hom {B : Type*} [CommRing B] (g : A →+* B) (x : A) (P : ℤ[X]) :
    g (aeval x P) = aeval (g x) P :=
  (aeval_algHom_apply g.toIntAlgHom x P).symm

private lemma powerLift (B : PowerBasis ℤ A) (red : A →+* ZMod p)
    (hd : red (aeval B.gen (derivative (minpoly ℤ B.gen))) ≠ 0) :
    ∃ φ : A →+* W p s (ZMod p), W.base.comp φ = red := by
  let x : W p s (ZMod p) := W.teich (red B.gen)
  have hx : W.base x = red B.gen := W.base_teich _
  have h₀ : IsNilpotent (aeval x (minpoly ℤ B.gen)) := by
    refine ⟨s, W.pow_s_eq_zero ?_⟩
    rw [aeval_int_hom, hx, ← aeval_int_hom, minpoly.aeval, map_zero]
  have h₁ : IsUnit (aeval x (derivative (minpoly ℤ B.gen))) := by
    rw [W.isUnit_iff, aeval_int_hom, hx, ← aeval_int_hom]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨r, hr, he⟩ := (existsUnique_nilpotent_sub_and_aeval_eq_zero h₀ h₁).exists
  have hbr : W.base r = red B.gen := by
    have hh := (hr.map W.base).eq_zero
    rwa [map_sub, hx, sub_eq_zero, eq_comm] at hh
  let φ := B.lift r he
  have hagree : W.base.toIntAlgHom.comp φ = red.toIntAlgHom := by
    apply B.algHom_ext
    simp [φ, B.lift_gen, hbr]
  exact ⟨φ.toRingHom, RingHom.ext fun a => DFunLike.congr_fun hagree a⟩

private lemma descale (S : Subalgebra ℤ A) (d : ℤ)
    (h : ∀ x : A, (d : A) * x ∈ S) (red : A →+* ZMod p) (hu : (d : ZMod p) ≠ 0)
    (φ : S →+* W p s (ZMod p)) (hag : W.base.comp φ = red.comp S.val.toRingHom) :
    ∃ ψ : A →+* W p s (ZMod p), W.base.comp ψ = red := by
  let f : A → S := fun x => ⟨d * x, h x⟩
  let c := (d : W p s (ZMod p))
  have hc : IsUnit c := by
    rw [W.isUnit_iff, show c = _ from rfl, map_intCast]
    exact isUnit_iff_ne_zero.mpr hu
  let g : A → W p s (ZMod p) := fun x => Ring.inverse c * φ (f x)
  have hg (x) : c * g x = φ (f x) := by
    rw [show g x = _ from rfl, ← mul_assoc, Ring.mul_inverse_cancel _ hc, one_mul]
  let ψ : A →+* W p s (ZMod p) := {
    toFun := g
    map_zero' := hc.mul_left_cancel (by
      rw [hg, show f 0 = 0 by ext; simp [f], map_zero, mul_zero])
    map_one' := hc.mul_left_cancel (by
      rw [hg, show f 1 = (d : S) by ext; simp [f], map_intCast, mul_one])
    map_add' := fun x y => hc.mul_left_cancel (by
      rw [hg, show f (x + y) = f x + f y by ext; simp [f, mul_add], map_add, mul_add, hg, hg])
    map_mul' := fun x y => hc.mul_left_cancel (hc.mul_left_cancel (by
      rw [hg, show c * (c * (g x * g y)) = c * g x * (c * g y) by ac_rfl, hg, hg,
        ← map_mul, show f x * f y = (d : S) * f (x * y) by ext; simp [f]; ac_rfl,
        map_mul, map_intCast])) }
  refine ⟨ψ, RingHom.ext fun x => ?_⟩
  change W.base (g x) = red x
  apply mul_left_cancel₀ hu
  have e : W.base (φ (f x)) = red ((d : A) * x) := DFunLike.congr_fun hag (f x)
  rw [← hg, map_mul W.base, map_mul red, map_intCast red, show W.base c = d by simp [c]] at e
  exact e

theorem eventually_redW (K : Type*) [Field K] [NumberField K] (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ redW : 𝓞 K →+* W p s (ZMod p), W.base.comp redW = red := by
  obtain ⟨S, B, d, hd, h⟩ := exists_order K
  have hdeg : (minpoly ℤ B.gen).natDegree ≠ 0 :=
    (minpoly.natDegree_pos B.isIntegral_gen).ne'
  let δ := aeval B.gen (derivative (minpoly ℤ B.gen))
  have hδ : δ ≠ 0 := by
    intro hzero
    have hdiv := minpoly.isIntegrallyClosed_dvd B.isIntegral_gen hzero
    exact (natDegree_derivative_lt hdeg).not_ge
      (natDegree_le_of_dvd hdiv (derivative_ne_zero.mpr hdeg))
  have hδ' : (δ : 𝓞 K) ≠ 0 := fun h0 => hδ (Subtype.ext h0)
  have hd' : (d : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hd
  filter_upwards [eventually_red_ne_zero hδ', eventually_red_ne_zero hd'] with p hp hp' _ red
  obtain ⟨φ, hφ⟩ := powerLift (s := s) B (red.comp S.val.toRingHom) (hp red)
  exact descale S d h red (by simpa using hp' red) φ hφ

theorem frequently_redW (K : Type*) [Field K] [NumberField K] (s : ℕ) [NeZero s] :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p)
      (redW : 𝓞 K →+* W p s (ZMod p)), W.base.comp redW = red := by
  refine ((frequently_red K).and_eventually (eventually_redW K s)).mono ?_
  rintro p ⟨⟨hp, ⟨red⟩⟩, h⟩
  exact ⟨hp, red, h red⟩

end Singmaster.Price
end

end Src190

section Src191

noncomputable section
namespace Singmaster.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ABC.Witt
open Singmaster.Graph Singmaster.Transport
open Singmaster.Roots (Plan)
open Singmaster.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}
open OAI.NumberTheory.ABC Probes Filter
variable {s p c₀ : ℕ} [NeZero s] [Fact p.Prime]

omit [NumberField K] in
theorem eventually_unit {x : 𝓞 K} (s : ℕ) [NeZero s] (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s), IsUnit (F x) := by
  filter_upwards [Price.eventually_red_ne_zero hx] with p hp _ F
  rw [W.isUnit_iff]
  exact isUnit_iff_ne_zero.mpr (hp (W.base.comp F))

structure Regular (c₀ : ℕ) (m : Fin 4 → ℕ) (F : 𝓞 K →+* Relay.Wp p s) : Prop where
  central : IsUnit ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))
  nodes : ∀ i, m i ≤ p
  true : ∀ u i, IsUnit (F (baseDen D K u i))
  aux : ∀ w i, IsUnit (F (D.den w i))

theorem eventually_regular [Fintype ι] (K : Type) [Field K] [NumberField K]
    (s : ℕ) [NeZero s] (m : Fin 4 → ℕ) (hc : 0 < c₀) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s), Regular D c₀ m F := by
  have hx : (c₀:𝓞 K) * D.c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne') (Int.cast_ne_zero.mpr D.c_pos.ne')
  have hu (u : Labels D.U) (i : Fin 2) : baseDen D K u i ≠ 0 :=
    Int.cast_ne_zero.mpr (D.trueDen_ne u i)
  filter_upwards [eventually_unit s hx,
    eventually_all.mpr (fun i => eventually_ge_atTop (m i)),
    eventually_all.mpr (fun u => eventually_all.mpr (fun i => eventually_unit s (hu u i))),
    eventually_all.mpr (fun w : D.Label K => eventually_all.mpr
      (fun i => eventually_unit s (D.den_ne w i)))] with p h₁ h₂ h₃ h₄ _ F
  exact ⟨by simpa only [map_mul,map_natCast,map_intCast] using h₁ F,h₂,
    fun u i => h₃ u i F, fun w i => h₄ w i F⟩

omit [NeZero s] in
theorem center_aux (F : 𝓞 K →+* Relay.Wp p s) (w : D.Label K) :
    F ∘ D.point w ∈ wThrough (substitute (ZMod p) p s k) ⁻¹'
      wCenters p s (ZMod p) sx sg sy (lengths D.l D.U) := by
  rw [Set.mem_preimage,Plan.point,point_map]
  exact wThrough_point_mem_wCenters_of_map F _ _ _ _ _ _ (D.digit_eq w) (D.equation w)

omit [NumberField K] in
theorem shift_eq {I : Type} (F : 𝓞 K →+* Relay.Wp p s)
    (A : I → Vars k → ℤ) (z : Vars k → 𝓞 K) (g : I → Relay.GG p s) :
    (fun i => g i * tau (shift D c₀ (A i) F z)) =
      shifted ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s)) g (polarCenter A (F ∘ z)) := by
  funext i
  simp only [shift,shifted,polarCenter,mul_assoc,Function.comp_apply]
  exact (tau_commute _ _).eq.symm

omit [NumberField K] in
theorem shift_true_eq {I : Type} (F : 𝓞 K →+* Relay.Wp p s)
    (A : I → Vars k → ℤ) (u : Labels D.U) (g : I → Relay.GG p s) :
    (fun i => g i * tau (shift D c₀ (A i) F (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u))) =
      shifted ((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s)) g
        (polarCenter A (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d u)) := by
  rw [shift_eq,truePoint_map]

end Singmaster.Journey
end

end Src191

section Src192

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {K σ X Y J : Type} [Field K]

abbrev Poly (σ K : Type) [Field K] := MvPolynomial σ K
abbrev Ord (σ : Type) := σ →₀ ℕ

def jet (z : σ → K) (h : Ord σ) (P : Poly σ K) : K := (translate z P).coeff h

theorem jet_mul (z : σ → K) (h : Ord σ) (P Q : Poly σ K) :
    jet z h (P*Q) =
      ∑ ab ∈ Finset.antidiagonal h, jet z ab.1 P * jet z ab.2 Q := by
  simp only [jet,map_mul,coeff_mul]

omit [Field K] in
theorem antidiag_le {h : Ord σ} {ab : Ord σ × Ord σ} (e : ab ∈ Finset.antidiagonal h) :
    ab.1 ≤ h ∧ ab.2 ≤ h := by
  rw [← Finset.mem_antidiagonal.mp e]
  exact ⟨le_add_of_nonneg_right zero_le,le_add_of_nonneg_left zero_le⟩

theorem jet_linear {S : Finset (Ord σ)} (z : σ → K) (h : Ord σ) {P : Poly σ K}
    (hP : P.support ⊆ S) :
    jet z h P = ∑ a ∈ S, (P.coeff a) * jet z h (monomial a 1) := by
  have he : P = ∑ a ∈ S, C (P.coeff a) * monomial a 1 := by
    simp only [C_mul_monomial,mul_one]
    refine (as_sum P).trans (Finset.sum_subset hP ?_)
    intro a _ ha
    have h₀ := notMem_support_iff.mp ha
    simp only [h₀,map_zero]
  conv => lhs; rw [he]
  simp only [jet,map_sum,map_mul,translate_C,coeff_sum_apply,coeff_C_mul_apply]

def rows (A : Matrix X Y K) : Submodule K (Y → K) := Submodule.span K (Set.range A.row)

theorem row_mem (A : Matrix X Y K) (x : X) : A.row x ∈ rows A :=
  Submodule.subset_span (Set.mem_range_self x)

theorem rank_of_rows [Fintype Y] [Finite X] [Finite J] {A : Matrix X Y K} {D : Matrix J Y K}
    (h : ∀ x, A.row x ∈ rows D) : A.rank ≤ D.rank := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h x

theorem rows_sum {ι : Type} (A : Matrix X Y K) (s : Finset ι) (f : ι → Y → K)
    (h : ∀ i ∈ s, f i ∈ rows A) : (fun y => ∑ i ∈ s, f i y) ∈ rows A := by
  simpa only [← Finset.sum_apply] using Submodule.sum_mem (rows A) h

theorem rows_mul (A : Matrix X Y K) {f : Y → K} (c : K) (h : f ∈ rows A) :
    (fun y => c*f y) ∈ rows A := (rows A).smul_mem c h

theorem rows_kron {X' Y' : Type} (A : Matrix X Y K) (B : Matrix X' Y' K)
    (x : X) {f : Y' → K} (hf : f ∈ rows B) :
    (fun y : Y × Y' => A x y.1 * f y.2) ∈ rows (A ⊗ₖ B) := by
  induction hf using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact row_mem (A ⊗ₖ B) (x,i)
  | zero => simp only [Pi.zero_apply,mul_zero];exact (rows (A ⊗ₖ B)).zero_mem
  | add u v _ _ ih₁ ih₂ =>
      simp only [Pi.add_apply,mul_add]
      exact (rows (A ⊗ₖ B)).add_mem ih₁ ih₂
  | smul c u _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (A _ _)]
      exact rows_mul _ c ih

def stock (P : J → Poly σ K) (S : Finset (Ord σ)) : Matrix (↥S) J K :=
  .of fun m j => (P j).coeff m.val

theorem stock_mem {P : J → Poly σ K} {S : Finset (Ord σ)} (hp : ∀ j, (P j).support ⊆ S)
    (z : σ → K) (h : Ord σ) : (fun j => jet z h (P j)) ∈ rows (stock P S) := by
  simp_rw [fun j => jet_linear z h (hp j)]
  apply rows_sum
  intro i hi
  simp_rw [mul_comm _ (jet _ _ _)]
  exact rows_mul _ _ (row_mem (stock P S) ⟨i,hi⟩)

end Singmaster.Cuts
end

end Src192

section Src193

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

def box {σ : Type} [Fintype σ] (w : σ → ℕ) : Finset (σ →₀ ℕ) :=
  univ.image fun f : (i : σ) → Fin (w i) =>
    Finsupp.equivFunOnFinite.symm fun i => (f i).val

theorem mem_box {σ : Type} [Fintype σ] {w : σ → ℕ} {a : σ →₀ ℕ} :
    a ∈ box w ↔ ∀ i, a i < w i := by
  rw [box, mem_image]
  constructor
  · rintro ⟨f,-,rfl⟩ i
    simp
  · intro h
    refine ⟨fun i => ⟨a i,h i⟩,mem_univ _,?_⟩
    ext i
    simp

theorem card_box {σ : Type} [Fintype σ] (w : σ → ℕ) :
    (box w).card = ∏ i, w i := by
  unfold box
  rw [card_image_of_injective,card_univ,Fintype.card_pi]
  · simp
  · intro f g h
    funext i; apply Fin.ext
    simpa using congrArg (fun a : σ →₀ ℕ => a i) h

def rectWidth (U : Fin 2 → ℕ) (k r : ℕ) : Vars k → ℕ
  | .inl (.inl i) => U i * (r+1)
  | _ => r+1

def rect (U : Fin 2 → ℕ) (k r : ℕ) := box (rectWidth U k r)
abbrev Rect (U : Fin 2 → ℕ) (k r : ℕ) := ↥(rect U k r)

theorem mem_rect {a : Vars k →₀ ℕ} :
    a ∈ rect U k r ↔ (∀ i, a (x i) < U i * (r+1)) ∧
      (∀ i, a (y i) ≤ r) ∧ a theta ≤ r ∧ (∀ i, a (digit i) ≤ r) := by
  rw [rect,mem_box]
  constructor
  · intro h
    exact ⟨fun i => h (x i), fun i => Nat.le_of_lt_succ (h (y i)),
      Nat.le_of_lt_succ (h theta), fun i => Nat.le_of_lt_succ (h (digit i))⟩
  · rintro ⟨hx,hy,hθ,hd⟩ ((i|i)|(_|i))
    · exact hx i
    · exact Nat.lt_succ_of_le (hy i)
    · exact Nat.lt_succ_of_le hθ
    · exact Nat.lt_succ_of_le (hd i)

theorem card_rect (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Rect U k r) = Fintype.card (Dir U k r) := by
  rw [card_dir,Fintype.card_coe,rect,card_box]
  simp [Fintype.prod_sum_type,rectWidth,Fin.prod_univ_two,
    pow_add]
  ring

def rectPoly (a : Rect U k r) : MvPolynomial (Vars k) R := monomial a.val 1

theorem map_rectPoly (f : R →+* S) (a : Rect U k r) :
    MvPolynomial.map f (rectPoly a) = rectPoly a := by
  simp [rectPoly]

abbrev Probe (l : Fin 2 → ℕ) (η : ℝ) (k B C₀ T : ℕ) :=
  ↥(support₁ l η k B C₀ T) ⊕ ↥(support₂ l η k B C₀ T)

def probe₁ (u : Probe l η k B C₀ T) : MvPolynomial (Vars k) R :=
  Sum.elim (fun i => monomial i.val 1) (fun _ => 0) u

def probe₂ (J : ℕ) (u : Probe l η k B C₀ T) : MvPolynomial (Vars k) R :=
  Sum.elim (fun _ => 0) (fun i =>
    digitPoly R theta digit ^ (B*(T-2*J)) * monomial i.val 1) u

theorem map_probe₁ (f : R →+* S) (u : Probe l η k B C₀ T) :
    MvPolynomial.map f (probe₁ u) = probe₁ u := by
  cases u <;> simp [probe₁]

theorem map_probe₂ (f : R →+* S) (u : Probe l η k B C₀ T) :
    MvPolynomial.map f (probe₂ J u) = probe₂ J u := by
  cases u <;> simp [probe₂,digitPoly]

theorem translate_probe₁ (z : Vars k → R) (h : Vars k →₀ ℕ)
    (u : Probe l η k B C₀ T) :
    (translate z (probe₁ u)).coeff h =
    firstProbe (support₁ l η k B C₀ T) (support₂ l η k B C₀ T) z h u := by
  cases u <;> simp [probe₁,firstProbe]

theorem translate_probe₂ (z : Vars k → R) (h : Vars k →₀ ℕ)
    (u : Probe l η k B C₀ T) :
    (translate z (probe₂ J u)).coeff h =
    secondProbe (support₁ l η k B C₀ T) (support₂ l η k B C₀ T)
      (digitPoly R theta digit ^ (B*(T-2*J))) z h u := by
  cases u <;> simp [probe₂,secondProbe]

end Singmaster.Roots
end

end Src193
