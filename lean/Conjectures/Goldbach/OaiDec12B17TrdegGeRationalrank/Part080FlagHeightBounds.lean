import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part054MomentFlags
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part068MomentContinuation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskTransport
section

/-!
# Transport of polylogarithmic flags along a disk

Continue the uncentered moments using the sheet logarithms in a half-level
ball. The resulting flags are horizontal. At an endpoint in the convergence
region, the difference between the transported flag and the standard flag is
an integral jump.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open OAI.Analysis.Harmonic
open Metric Filter Topology Matrix OAI.NumberTheory.Transcendence.Schanuel

variable (s : Shape) {N : ℕ}

/-- Sheet logs, supplied also at inactive letters.
Only evaluations on the support are relevant. -/
abbrev SheetLogFamily (N : ℕ) := (s.Q →₀ ℕ) → ZMod N → ℂ

def standardSheetLogs (N : ℕ) (x : s.Q → ℂ) : s.SheetLogFamily N :=
  fun a => principalSheetLog (dot a x)

variable [NeZero N]

def continuedMoments (x : s.Q → ℂ) (W : s.SheetLogFamily N) : s.MomentSequence :=
  fun a => continueMoment (dot a x) (W a)

variable (c : s.Code)

/-- Log-sheet disk conditions (all letters of the code).
By design the spin identity holds on a neighborhood. -/
structure AnalyticSheetTransport (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  logAna : AnalyticOnNhd ℂ ℓ (closedBall 0 1)
  sheetAna : ∀ a ∈ s.support c, ∀ b, AnalyticOnNhd ℂ (fun t => W t a b) (closedBall 0 1)
  spinEq : ∀ a ∈ s.support c, ∀ b, ∀ z ∈ closedBall 0 1,
    ∀ᶠ t in 𝓝 z, spin (W t a b) = sheetFactor (dot a (ℓ t)) b
  slack : ∀ a ∈ s.support c, ∀ z ∈ closedBall 0 1, ‖dot a (ℓ z)‖ < N/2

namespace AnalyticSheetTransport

variable {s c} {ℓ : ℂ → s.Q → ℂ} {W : ℂ → s.SheetLogFamily N}

omit [NeZero N] in
lemma spin_eq (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    (b) {z} (hz : z ∈ (closedBall (0 : ℂ) 1)) :
    spin (W z a b) = sheetFactor (dot a (ℓ z)) b :=
  (h.spinEq a ha b z hz).self_of_nhds

lemma continuedMoments_ana (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c) (k) :
    AnalyticOnNhd ℂ (fun t => s.continuedMoments (ℓ t) (W t) a k) (closedBall (0 : ℂ) 1) :=
  fun z hz => continueMoment_ana (dot_ana _ (h.logAna z hz)) (fun b => h.sheetAna a ha b z hz)
    (h.slack a ha z hz) k

lemma continuedMoments_deriv (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    {z} (hz : z ∈ (closedBall (0 : ℂ) 1)) (k) :
    HasDerivAt (fun t => s.continuedMoments (ℓ t) (W t) a k)
      (-(deriv (fun t => ∑ b, W t a b) z) * (-dot a (ℓ z))^k) z :=
  continueMoment_deriv (dot_ana _ (h.logAna z hz)) (fun b => h.sheetAna a ha b z hz)
    (h.slack a ha z hz) (fun b => h.spinEq a ha b z hz) k

lemma horizontal (h : s.AnalyticSheetTransport c ℓ W) :
    Interpolation.Horizontal (fun j => (s.grade j : ℤ))
      (fun t => (s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t))).val) where
  hol z hz := s.flagOfMoments_analytic c (x := ℓ) (f := fun t => s.continuedMoments (ℓ t) (W t))
    (h.logAna z hz)
    (fun _ ha k _ => h.continuedMoments_ana ha k z hz)
  step z hz := s.steps_flagOfMoments c (x := ℓ) (f := fun t => s.continuedMoments (ℓ t) (W t))
    (h.logAna z hz).differentiableAt.hasDerivAt
    (fun a => -(deriv (fun t => ∑ b, W t a b) z)) (fun _ ha k _ => h.continuedMoments_deriv ha hz k)

omit [NeZero N] in
lemma comp (h : s.AnalyticSheetTransport c ℓ W) {g} (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1)) (hm : Set.MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    s.AnalyticSheetTransport c (ℓ ∘ g) (W ∘ g) where
  logAna := h.logAna.comp hg hm
  sheetAna a ha b := (h.sheetAna a ha b).comp hg hm
  spinEq a ha b z hz := (hg z hz).continuousAt.eventually (h.spinEq a ha b _ (hm hz))
  slack a ha _ hz := h.slack a ha _ (hm hz)

omit [NeZero N] in
lemma sheet_stationary (h : s.AnalyticSheetTransport c ℓ W) {a} (ha : a ∈ s.support c)
    (hst : ∀ t ∈ (closedBall (0 : ℂ) 1), dot a (ℓ t) = dot a (ℓ 0)) (b) {z} (hz : z ∈ (closedBall (0 : ℂ) 1)) :
    W z a b = W 0 a b := by
  have h0 : (0:ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
  let f t := W t a b - W 0 a b
  have hc : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    (h.sheetAna a ha b).continuousOn.sub continuousOn_const
  have hm : Set.MapsTo f (closedBall (0 : ℂ) 1) (Set.range (Int.cast : ℤ → ℂ)) := by
    intro t ht
    have e : spin (f t) = 1 :=
      (spin_sub ..).trans ((div_eq_one_iff_eq (spin_ne _)).mpr
        (by rw [h.spin_eq ha b ht, h.spin_eq ha b h0, hst t ht]))
    obtain ⟨n,hn⟩ := spin_eq_one.mp e
    exact ⟨n, hn.symm⟩
  exact sub_left_inj.mp ((convex_closedBall ..).isPreconnected.constant_of_mapsTo
    Complex.isometry_intCast.isEmbedding.isInducing.isDiscrete_range hc hm hz h0)

end AnalyticSheetTransport

lemma flagOfMoments_continuedMoments_standardSheetLogs {x} (W : s.SheetLogFamily N)
    (hw : ∀ a ∈ s.support c, ∀ b, W a b = principalSheetLog (dot a x) b)
    (hs : ∀ a ∈ s.support c, ‖dot a x‖ < N/2)
    (hu : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1) :
    s.flagOfMoments c x (s.continuedMoments x W) = s.flag c x := by
  rw [flag_flagOfMoments]
  refine s.flagOfMoments_congr c (fun a ha k _ => ?_)
  rw [continuedMoments, standardMoments, funext (hw a ha), continueMoment_principalSheetLog N (hu a ha) (hs a ha)]

variable (i : s.Q)

/-- Lift of `headwind` using centered representatives. -/
def airstream (δ : s.Sheet c i (ZMod N) → ℤ) : s.Lifts ℤ :=
  ∑ p, δ p • s.res c p.1 p.2.valMinAbs

lemma map_airstream (A : Type*) [CommRing A] (δ : s.Sheet c i (ZMod N) → ℤ) :
    s.mapLifts (Int.castRingHom A) (s.airstream c i δ) =
      ∑ p, (δ p : A) • s.res c p.1 (p.2.valMinAbs : A) := by
  rw [airstream, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [mapLifts_smul, map_res]; rfl

lemma mix_continuedMoments_sub (x) (V W : s.SheetLogFamily N)
    (δ : s.Sheet c i (ZMod N) → ℤ)
    (h : ∀ p : s.Sheet c i (ZMod N), W p.1 p.2 = V p.1 p.2 + (δ p : ℂ))
    (hst : ∀ a ∈ s.support c, a i = 0 → W a = V a) :
    s.mix c (s.continuedMoments x V) - s.mix c (s.continuedMoments x W) =
      s.mapLifts (Int.castRingHom ℂ) (s.airstream c i δ) := by
  rw [mix_sum, mix_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (show s.active c i ⊆ s.support c from Finset.filter_subset ..)
    (fun a ha hn => by
      have : a i = 0 := by_contra fun hne => hn (s.mem_active.mpr ⟨ha,hne⟩)
      rw [continuedMoments, continuedMoments, hst a ha this, sub_self])]
  rw [← Finset.sum_attach, Finset.attach_eq_univ, map_airstream, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [res_momentLift, ← map_smul, ← map_sum, ← map_sub]
  refine congrArg (s.momentLift c a) ?_
  funext k
  rw [Pi.sub_apply, continuedMoments, continuedMoments, show W a = V a + fun b => (δ (a,b) : ℂ) from
    funext fun b => h (a,b), continueMoment_add]
  simp [mul_comm]

namespace Label

variable {s c i}

/-- Lift of the jump to an integer matrix. -/
def integralTransport (L : s.Label c i N) (z : Circle) : GL s.Wire ℤ :=
  s.shear (s.airstream c i (L.wind z)) * s.trans (Pi.single i (L.d z))

lemma integralTransport_map (L : s.Label c i N) (z : Circle) (A : Type*) [CommRing A] :
    GeneralLinearGroup.map (Int.castRingHom A) (L.integralTransport z) =
      s.shear (s.mapLifts (Int.castRingHom A) (s.airstream c i (L.wind z))) *
        s.trans (Pi.single i (L.d z : A)) := by
  rw [integralTransport, map_mul, map_shear, map_trans]
  rw [show Int.castRingHom A ∘ Pi.single i (L.d z) =
    Pi.single i (L.d z : A) by funext; simp [Pi.single_apply]]

lemma integralTransport_jump (L : s.Label c i N) (z : Circle) :
    GeneralLinearGroup.map (Int.castRingHom _) (L.integralTransport z) = L.jump z := by
  simp [integralTransport_map, map_airstream, ZMod.coe_valMinAbs, jump, G, headwind]

lemma integralTransport_step (L : s.Label c i N) (z : Circle)
    {x y} (W : s.SheetLogFamily N)
    (hxy : y = x + Pi.single i (L.d z : ℂ))
    (hw : ∀ p : s.Sheet c i (ZMod N),
      W p.1 p.2 = principalSheetLog (dot p.1 y) p.2 + (L.wind z p : ℂ))
    (hst : ∀ a ∈ s.support c, a i = 0 → W a = principalSheetLog (dot a y))
    (hs : ∀ a ∈ s.support c, ‖dot a y‖ < N/2)
    (hu : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1) :
    s.flagOfMoments c y (s.continuedMoments y W) =
      GeneralLinearGroup.map (Int.castRingHom ℂ) (L.integralTransport z) * s.flag c x := by
  have hu' (a) (ha : a ∈ s.support c) : ‖spin (dot a y)‖ < 1 := by
    rw [hxy, dot_add, dot_single, spin_add, spin_nat, spin_intCast, one_pow, mul_one]
    exact hu a ha
  have hfaq : s.flag c y = s.trans (Pi.single i (L.d z : ℂ)) * s.flag c x := by
    let d : s.Q → ℤ := Pi.single i (L.d z)
    rw [hxy, show Pi.single i (L.d z : ℂ) = (fun j => (d j : ℂ)) by
      funext j; simp [d, Pi.single_apply]]
    exact s.flag_add_int c x d
  rw [integralTransport_map, ← s.mix_continuedMoments_sub c i y (s.standardSheetLogs N y) W _ hw hst,
    mul_assoc, ← hfaq,
    ← s.flagOfMoments_continuedMoments_standardSheetLogs c (s.standardSheetLogs N y) (fun _ _ _ => rfl) hs hu',
    flagOfMoments, flagOfMoments, ← mul_assoc, ← shear_add]
  simp [sub_eq_add_neg]

end Label

structure EndpointTube (H : ℝ) (E : ℕ) (x : s.Q → ℂ) : Prop where
  away : Real.exp (-H) < ‖spin (x i)‖
  upper : ∀ z, dist z (spin (x i)) ≤ Real.exp (-H) →
    ∀ a ∈ s.support c, ‖spin (dot a (coordinateLog i x z))‖ < 1
  land : ∀ z, dist z (spin (x i)) ≤ Real.exp (-2*H) →
    s.GradedGLBounds H E (s.flag c (coordinateLog i x z)) ∧
    s.Close H (s.flag c (coordinateLog i x z)) (s.flag c x)

/-- Sufficient disk conditions at a nominal query. -/
structure DiskWitness (ε H : ℝ) (E : ℕ) (x y : s.Q → ℂ) (z : ℂ)
    (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  reg : s.AnalyticSheetTransport c ℓ W
  trims : ∀ t ∈ (closedBall (0 : ℂ) 1), s.GradedGLBounds H E (s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t)))
  along : ∀ t ∈ (closedBall (0 : ℂ) 1), EqOutside i (ℓ t) y
  start : ℓ 0 = coordinateLog i y z
  init : ∀ a ∈ s.support c, W 0 a = principalSheetLog (dot a (ℓ 0))
  away : ∀ t ∈ (closedBall (0 : ℂ) 1), Real.exp (-5*H) < dist (spin (ℓ t i)) (spin (x i))
  hit : circleMeasure.real {t : Circle |
    Real.exp (-4.25*H) ≤ dist (spin (ℓ t i)) (spin (x i))} ≤ ε

/-- Compatibility between a label and a nominal disk. -/
structure LabelCompatible {s : Shape} {c : s.Code} {i : s.Q}
    (L : s.Label c i N) (ε H : ℝ) (x : s.Q → ℂ)
    (ℓ : ℂ → s.Q → ℂ) (W : ℂ → s.SheetLogFamily N) : Prop where
  bad : circleMeasure.real L.goodᶜ ≤ ε
  near : ∀ t ∈ L.good, dist (spin (ℓ t i)) (spin (x i)) < Real.exp (-4*H)
  log : ∀ t ∈ L.good, ℓ t = coordinateLog i x (spin (ℓ t i)) + Pi.single i (L.d t : ℂ)
  principalSheetLog : ∀ t ∈ L.good, ∀ p : s.Sheet c i (ZMod N),
    W t p.1 p.2 = principalSheetLog (dot p.1 (ℓ t)) p.2 + (L.wind t p : ℂ)

variable {s c i} {ε H : ℝ} {E : ℕ} {x y : s.Q → ℂ} {z : ℂ}
  {ℓ : ℂ → s.Q → ℂ} {W : ℂ → s.SheetLogFamily N}

lemma DiskWitness.stationary (h : s.DiskWitness c i ε H E x y z ℓ W)
    {a} (ha : a ∈ s.support c) (hs : a i = 0) {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) :
    W t a = principalSheetLog (dot a (ℓ t)) := by
  have hs' (t) (ht : t ∈ (closedBall (0 : ℂ) 1)) : dot a (ℓ t) = dot a (ℓ 0) := by
    rw [dot_sum, dot_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj, hs]
    rw [h.along t ht j hj, h.along 0 (by simp) j hj]
  rw [hs' t ht, ← h.init a ha]
  exact funext fun b => h.reg.sheet_stationary ha hs' b ht

lemma DiskWitness.test (h : s.DiskWitness c i ε H E x y z ℓ W)
    {L : s.Label c i N} (hL : LabelCompatible L ε H x ℓ W)
    (hH : 0 < H) (hx : s.EndpointTube c i H E x) (hy : s.EndpointTube c i H E y)
    (hz : dist z (spin (y i)) ≤ Real.exp (-2*H)) :
    HasHorizontalDisk ε H E x y L := by
  refine ⟨hL.bad, (fun t => s.flagOfMoments c (ℓ t) (s.continuedMoments (ℓ t) (W t))),
    h.reg.horizontal, h.trims, ?_, ?_⟩
  · have hu : ∀ a ∈ s.support c, ‖spin (dot a (ℓ 0))‖ < 1 := by
      rw [h.start]
      exact hy.upper z (hz.trans (Real.exp_le_exp.mpr (by linarith)))
    rw [flagOfMoments_continuedMoments_standardSheetLogs _ _ _ (fun a ha => congrFun (h.init a ha))
      (fun a ha => h.reg.slack a ha _ (by simp)) hu, h.start]
    exact (hy.land z hz).2
  · intro t ht
    have hn := (hL.near t ht).le
    obtain ⟨htr,hcl⟩ := hx.land _ (hn.trans (Real.exp_le_exp.mpr (by linarith)))
    have hm : (t : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
    exact ⟨_, htr, hcl, L.integralTransport t, L.integralTransport_jump t,
      L.integralTransport_step t _ (hL.log t ht) (hL.principalSheetLog t ht)
        (fun _ ha hs => h.stationary ha hs hm)
        (fun a ha => h.reg.slack a ha _ hm)
        (hx.upper _ (hn.trans (Real.exp_le_exp.mpr (by linarith))))⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagHeightBounds
section

/-!
# Height bounds for polylogarithmic flags

For fixed input exponent, choose an output exponent that bounds the
polynomial operations in the flags. The estimates apply to continued moments
with a polynomial bound, including those in small tubes about the endpoint
markings. They also bound the variation of the flags in those tubes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Filter Metric Matrix
open Real (exp)
open scoped Matrix.Norms.Operator

variable (s : Shape)

structure Budget (c : s.Code) (H J K : ℝ) (E : ℕ) : Prop where
  high : 128 ≤ H
  k_one : 1 ≤ K
  hj : H ≤ J
  enough : J ≤ H ^ E
  fast : H^E * exp (-H/4) ≤ 1/128
  r : (s.R : ℝ) ≤ J
  two : (2:ℝ)^s.R ≤ J
  fact : 3 * (s.R.factorial : ℝ) ≤ J
  cap : s.CodeBounds c J
  fee : ∀ a ∈ s.support c, a.degree * (K*H) ≤ J/128
  crossMatrix_cost : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
    (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) → ‖s.crossMatrix h‖ ≤ J * δ
  total : ∀ {x : s.Q → ℂ}, ‖x‖ ≤ K*H → J^(2*s.R+12) * ‖s.transMat x‖ ≤ H^E
  same : ∀ {x : s.Q → ℂ}, ‖x‖ ≤ K*H → ∀ i j,
    ‖s.transMat x i j‖ ≤ √√(Real.log H) * H ^ (s.grade i - s.grade j)

lemma fast_decay (E : ℕ) : ∀ᶠ H : ℝ in atTop, H^E * exp (-H/4) ≤ 1/128 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero E (1/4) (by norm_num)
  filter_upwards [h.eventually (ge_mem_nhds (show (0 : ℝ) < 1/128 by norm_num))] with H h
  rwa [neg_div, ← one_div_mul_eq_div, ← neg_mul, ← Real.rpow_natCast]

lemma budgets (C : ℕ) :
    ∃ E : ℕ, ∀ K : ℝ, 1 ≤ K →
      ∀ᶠ H : ℝ in atTop, ∀ c : s.Code, s.CodeBounds c (H^C) → s.Budget c H (H^(C+2)) K E := by
  obtain ⟨A,_,ha⟩ := s.bound_crossMatrix
  obtain ⟨G,hG,hg⟩ := s.grade_bound_transMat
  obtain ⟨F,hf⟩ := s.bound_transMat
  let E := (C+2)*(2*s.R+12+F)
  refine ⟨E, ?_⟩
  intro K hk
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hsq := (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).eventually
      (eventually_ge_atTop (G * K^s.R))
  filter_upwards [eventually_ge_atTop (128 : ℝ), eventually_ge_atTop K,
    fast_decay E, eventually_ge_atTop (s.R : ℝ), eventually_ge_atTop ((2:ℝ)^s.R),
    eventually_ge_atTop (3 * (s.R.factorial : ℝ)),
    eventually_ge_atTop (Fintype.card s.Q * K * 128), eventually_ge_atTop A, hsq] with
      H high hkH fast r two fact fee hA hg' c hc
  have h₂ : 2 ≤ H := by linarith only [high]
  have h₁ : 1 ≤ H := by linarith only [high]
  have hp : 0 < H := zero_lt_one.trans_le h₁
  have hj : H ≤ H^(C+2) := le_self_pow₀ h₁ (by omega)
  refine ⟨high, hk, hj, pow_le_pow_right₀ h₁ (Nat.le_mul_of_pos_right _ (by omega)),
    fast, r.trans hj, two.trans hj, fact.trans hj, hc.mono (pow_le_pow_right₀ h₁ (by omega)),
    ?_, ?_, ?_, ?_⟩
  · intro a h
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ Fintype.card s.Q * H^C * (K*H) * 128 := by
        gcongr
        exact degree_le_card_mul (hc.letters a h)
      _ = H^C * (Fintype.card s.Q * K * 128) * H := by ring
      _ ≤ H^C * H * H := by gcongr
      _ = H^(C+2) := by ring
  · exact fun {_} hδ {_} hh =>
      (ha hδ hh).trans (mul_le_mul_of_nonneg_right (hA.trans hj) hδ)
  · intro x hx
    unfold E
    rw [pow_mul, pow_add _ (2*s.R+12) F]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hf _ (h₂.trans hj)
    calc
      _ ≤ _ := hx
      _ ≤ H^2 := by rw [sq]; gcongr
      _ ≤ H^(C+2) := pow_le_pow_right₀ h₁ (by omega)
  · intro x hx i j
    refine (hg (mul_pos hk' hp) hx i j).trans ?_
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk
      ((Nat.sub_le ..).trans (s.grade_le _))) hG) hg'

namespace Budget

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {a : s.Q →₀ ℕ} {x : s.Q → ℂ}
  (b : s.Budget c H J K E)

include b

lemma one_H : 1 ≤ H := by linarith only [b.high]
lemma pos_H : 0 < H := zero_lt_one.trans_le b.one_H
lemma h_room : H ≤ K*H := le_mul_of_one_le_left b.pos_H.le b.k_one
lemma big : 128 ≤ J := b.high.trans b.hj
lemma one_J : 1 ≤ J := b.one_H.trans b.hj
lemma pos_J : 0 < J := b.pos_H.trans_le b.hj

lemma degree_le (ha : a ∈ s.support c) : (a.degree : ℝ) ≤ J :=
  calc
    _ ≤ a.degree * (K*H) :=
      le_mul_of_one_le_right (by positivity) (b.one_H.trans b.h_room)
    _ ≤ J/128 := b.fee a ha
    _ ≤ J := by linarith only [b.pos_J]

lemma dot_cost (hx : ‖x‖ ≤ K*H) (ha : a ∈ s.support c) :
    ‖dot a x‖ ≤ J/128 :=
  (norm_dot_le a (fun _ => (norm_le_pi_norm x _).trans hx)).trans (b.fee a ha)

/-! ## Overall costs -/

section

open scoped MvPolynomialNorm

lemma residueCoefficient_cost (ha : a ∈ s.support c) (k o i) :
    ‖s.residueCoefficient (A := ℂ) c a k o i‖ ≤ J^(2+s.R) := by
  have h₁ := b.one_J
  have hl : s.level i - 1 ≤ s.R := (Nat.sub_le ..).trans (s.level_le i)
  have hd : ‖dot a (MvPolynomial.X (R := ℂ))‖ ≤ J := by
    apply le_trans (norm_dot_le a (fun i => (MvPolynomial.norm_X i).le))
    rw [mul_one]
    exact b.degree_le ha
  rw [residueCoefficient, norm_smul, norm_mul, pow_add, sq]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · gcongr
    · simpa using b.cap.weights o i a
    · rw [Complex.norm_natCast]
      refine le_trans ?_ b.two
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) hl)
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ h₁ ((Nat.sub_le ..).trans hl)))

lemma crossMatrix_mix {f : s.MomentSequence} (hf : ∀ a ∈ s.support c, ∀ k < s.R, ‖f a k‖ ≤ J^(s.R+6)) :
    ‖s.crossMatrix (s.mix c f)‖ ≤ J^(2*s.R+11) := by
  have hj := b.pos_J
  rw [show 2*s.R+11 = 2*s.R+10+1 from rfl, pow_succ']
  apply b.crossMatrix_cost (by positivity)
  intro o i m
  apply le_trans (MvPolynomial.norm_coeff_le ..)
  simp only [mix_sum, momentLift_sum, Finset.sum_apply, Pi.smul_apply]
  calc
    _ ≤ ∑ _a ∈ s.support c, ∑ _k ∈ Finset.range s.R, J^(s.R+6)*J^(2+s.R) :=
      norm_sum_le_of_le _ fun a ha => norm_sum_le_of_le _ fun k hk =>
        (norm_smul_le ..).trans (mul_le_mul (hf a ha k (Finset.mem_range.mp hk))
          (b.residueCoefficient_cost ha k o i) (norm_nonneg _) (by positivity))
    _ ≤ J * (J * (J^(s.R+6)*J^(2+s.R))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      · exact b.cap.size
      · exact b.r
    _ = _ := by ring

end

lemma shear_cost {h : s.Lifts ℂ} (hh : ‖s.crossMatrix h‖ ≤ J^(2*s.R+11)) :
    ‖s.shearMat h‖ ≤ J^(2*s.R+12) := by
  rw [shearMat_eq]
  calc
    _ ≤ 1 + J^(2*s.R+11) :=
      (norm_add_le ..).trans (add_le_add opNorm_one_le hh)
    _ ≤ 2 * J^(2*s.R+11) := by
      rw [two_mul (J^_)]
      exact add_le_add (one_le_pow₀ b.one_J) le_rfl
    _ ≤ J * J^(2*s.R+11) :=
      mul_le_mul_of_nonneg_right (by linarith only [b.big]) (pow_nonneg b.pos_J.le _)
    _ = _ := (pow_succ' J (2*s.R+11)).symm

lemma trim_model {h : s.Lifts ℂ} (hx : ‖x‖ ≤ K*H) (hl : s.Low h)
    (hb : ‖(s.model x h).val‖ ≤ H^E) :
    s.GradedBounds H E (s.model x h).val where
  diag := s.model_self x h
  raises := hl.model_raises x
  bot := s.model_bot x h
  bound i j := (entry_le_opNorm ..).trans hb
  same i j he := by rw [s.model_same x h he]; exact b.same hx i j

/-- Budget criterion for the graded and cross-block estimates. -/
lemma trims {f : s.MomentSequence} (hx : ‖x‖ ≤ K*H)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, ‖f a k‖ ≤ J^(s.R+6)) :
    s.GradedGLBounds H E (s.flagOfMoments c x f) := by
  have hk := b.crossMatrix_mix hf
  have hl := s.low_mix c f
  constructor
  · rw [flagOfMoments_model]
    apply b.trim_model hx (hl.shift x)
    rw [← flagOfMoments_model, flagOfMoments, Units.val_mul, val_shear, val_trans]
    refine (norm_mul_le ..).trans (le_trans ?_ (b.total hx))
    exact mul_le_mul_of_nonneg_right (b.shear_cost (by simpa using hk)) (norm_nonneg _)
  · rw [inv_flagOfMoments]
    have hx' : ‖-x‖ ≤ K*H := by simpa
    apply b.trim_model hx' hl.neg
    rw [model, neg_neg, Units.val_mul, val_trans, val_shear]
    refine (norm_mul_le ..).trans (le_trans ?_ (b.total hx'))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (b.shear_cost hk) (norm_nonneg _)

end Budget

/-! ## Tubes in the standard zone -/

structure Anchorage (c : s.Code) (H : ℝ) (x : s.Q → ℂ) : Prop where
  size : ‖x‖ ≤ H/50
  letters : ∀ a ∈ s.support c, ‖spin (dot a x)‖ ≤ 3/4

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {x : s.Q → ℂ}

lemma AdmissibleEndpoint.anchorage (h : s.AdmissibleEndpoint c H x) (hp : 0 ≤ H) : s.Anchorage c H x :=
  ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (h.size j).trans (by linarith),
    fun a ha => (h.letters a ha).trans (by norm_num)⟩

lemma norm_tau_mul (z : ℂ) : ‖(tatePeriod) * z‖ ≤ 8 * ‖z‖ := by
  rw [norm_mul, norm_tau]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (norm_nonneg _)

lemma norm_div_tau (z : ℂ) : ‖z / (tatePeriod)‖ ≤ ‖z‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) one_le_norm_tau

namespace Anchorage

lemma upper (h : s.Anchorage c H x) : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1 :=
  fun a ha => (h.letters a ha).trans_lt (by norm_num)

lemma lin (h : s.Anchorage c H x) (i) : ‖(tatePeriod) * x i‖ ≤ H/4 := by
  linarith only [norm_tau_mul (x i), norm_le_pi_norm x i, h.size, norm_nonneg x]

lemma spin_lower (h : s.Anchorage c H x) (i) : exp (-H/4) ≤ ‖spin (x i)‖ := by
  rw [spin, Complex.norm_exp, Real.exp_le_exp, neg_div]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.lin i))).1

lemma spin_upper (h : s.Anchorage c H x) (i) : ‖spin (x i)‖ ≤ exp (H/4) := by
  rw [spin, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (h.lin i)

lemma fits (h : s.Anchorage c H x) (b : s.Budget c H J K E) : ‖x‖ ≤ K*H :=
  h.size.trans ((div_le_self b.pos_H.le (by norm_num)).trans b.h_room)

end Anchorage

namespace Budget

variable (b : s.Budget c H J K E)

include b

lemma standardMoments_cost (hx : s.Anchorage c H x) :
    ∀ a ∈ s.support c, ∀ k < s.R, ‖s.standardMoments x a k‖ ≤ J^(s.R+1) := by
  intro a ha k hk
  have hd := b.dot_cost (hx.fits b) ha
  have hi : 1 + ‖dot a x‖ ≤ J := by linarith only [hd, b.big]
  have hj := b.one_J
  apply (norm_uncenteredMoment_outer (hx.letters a ha) k).trans
  rw [pow_succ, mul_comm _ (3:ℝ)]
  gcongr
  · exact (pow_le_pow_left₀ (by positivity) hi k).trans (pow_le_pow_right₀ hj hk.le)
  · apply le_trans _ b.fact
    gcongr

lemma trims_flag (hx : s.Anchorage c H x) :
    s.GradedGLBounds H E (s.flag c x) := by
  rw [flag_flagOfMoments]
  exact b.trims (hx.fits b) (fun a ha k hk => (b.standardMoments_cost hx a ha k hk).trans
    (pow_le_pow_right₀ b.one_J (by omega)))

lemma fast' : J * exp (-H/4) ≤ 1/128 :=
  (mul_le_mul_of_nonneg_right b.enough (by positivity)).trans b.fast

lemma tiny : exp (-H/4) ≤ 1/128 :=
  (le_mul_of_one_le_left (by positivity) b.one_J).trans b.fast'

variable {i : s.Q} {z : ℂ}

lemma radius (hx : s.AdmissibleEndpoint c H x) (i) : exp (-H/2) < ‖spin (x i)‖ :=
  lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [b.pos_H]))
    ((hx.anchorage b.pos_H.le).spin_lower i)

lemma log_est (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    ‖Complex.log (z / spin (x i))‖ ≤ 2 * exp (-H/4) := by
  let q := (z - spin (x i)) / spin (x i)
  have hq : ‖q‖ ≤ exp (-H/4) := by
    unfold q
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (spin_ne _)), ← dist_eq_norm]
    apply hz.trans
    rw [show -H/2 = -H/4 + -H/4 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((hx.anchorage b.pos_H.le).spin_lower i) (by positivity)
  rw [show z / spin (x i) = 1 + q by simp [q, sub_div]]
  apply (Complex.norm_log_one_add_half_le_self
    (hq.trans (b.tiny.trans (by norm_num)))).trans
  exact mul_le_mul (by norm_num) hq (norm_nonneg _) (by norm_num)

lemma tube (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    s.Anchorage c H (coordinateLog i x z) := by
  have hl := b.log_est hx hz
  have hp := b.pos_H
  constructor
  · have hx' : ‖x‖ ≤ H/100 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hx.size
    rw [coordinateLog]
    apply (norm_add_le ..).trans
    rw [Pi.norm_single]
    apply (add_le_add hx' ((norm_div_tau _).trans hl)).trans
    linarith only [b.high, b.tiny]
  intro a ha
  have h : ‖a i * Complex.log (z / spin (x i))‖ ≤ 1/64 := by
    rw [norm_mul, Complex.norm_natCast]
    apply (mul_le_mul (b.cap.letters _ ha i) hl (norm_nonneg _) b.pos_J.le).trans
    linarith only [b.fast']
  rw [coordinateLog, dot_add, dot_single, spin_add, norm_mul]
  apply le_trans (b := 1/2 * (3/2)) _ (by norm_num)
  apply mul_le_mul (hx.letters a ha) _ (norm_nonneg _) (by norm_num)
  rw [spin, mul_left_comm, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.norm_exp]
  apply (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h)).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num)

lemma tube_ana (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    AnalyticAt ℂ (fun w => (s.flag c (coordinateLog i x w)).val) z := by
  have hn := coordinateLog_ana (hz.trans_lt (b.radius hx i))
  simp only [flag_flagOfMoments]
  apply s.flagOfMoments_analytic c hn
  intro a ha k _
  exact (uncenteredMoment_ana ((b.tube hx hz).upper a ha) k).comp_of_eq (dot_ana _ hn) rfl

lemma short (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    dist z (spin (x i)) < exp (-H/2) :=
  hz.trans_lt (Real.exp_lt_exp.mpr (by linarith only [b.pos_H]))

lemma center (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    s.Anchorage c H (coordinateLog i x z) ∧ spin (coordinateLog i x z i) = z :=
  ⟨b.tube hx (b.short hz).le, spin_coordinateLog i x (by
    rintro rfl
    exact ((b.short hz).trans (b.radius hx i)).ne (dist_zero_left _))⟩

lemma close (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    s.Close H (s.flag c (coordinateLog i x z)) (s.flag c x) := by
  intro j k
  let f (w : ℂ) := (s.flag c (coordinateLog i x w)).val j k
  let S := ball (spin (x i)) (exp (-H/2))
  have hd : DifferentiableOn ℂ f S := fun _ hw =>
    (analyticAt_op_iff.mp (b.tube_ana hx (mem_ball.mp hw).le)
      j k).differentiableAt.differentiableWithinAt
  have hb (w) (hw : w ∈ S) : ‖f w‖ ≤ H^E :=
    (b.trims_flag (b.tube hx (mem_ball.mp hw).le)).val.bound j k
  have hm : Set.MapsTo f S (closedBall (f (spin (x i))) (2*H^E)) := by
    rw [two_mul]
    exact fun w hw => (dist_le_norm_add_norm ..).trans
      (add_le_add (hb w hw) (hb _ (mem_ball_self (Real.exp_pos _))))
  have hp := b.pos_H
  calc
    _ = dist (f z) (f (spin (x i))) := by simp [f]
    _ ≤ 2*H^E / exp (-H/2) * exp (-2*H) :=
      (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (b.short hz)).trans
        (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (2*H^E * exp (-H/4)) * exp (-H-H/4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub, mul_assoc (2*H^E),
        ← Real.exp_add]
      ring_nf
    _ ≤ exp (-H-H/4) :=
      mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [b.fast])
    _ ≤ exp (-H) := Real.exp_le_exp.mpr (by linarith)

lemma pier (hx : s.AdmissibleEndpoint c H x) (i : s.Q) :
    s.EndpointTube c i H E x := by
  have hs : exp (-H) ≤ exp (-H/2) := Real.exp_le_exp.mpr (by linarith only [b.pos_H])
  exact ⟨hs.trans_lt (b.radius hx i),
    fun _ hz => (b.tube hx (hz.trans hs)).upper,
    fun _ hz => ⟨b.trims_flag (b.center hx hz).1, b.close hx hz⟩⟩

end Budget

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

end
end
