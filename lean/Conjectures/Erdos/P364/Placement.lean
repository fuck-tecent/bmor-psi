import Conjectures.Erdos.P364.Costs
import Conjectures.Erdos.P364.Fields
import Conjectures.Erdos.P364.Height
import Conjectures.Erdos.P364.JetFlags
import Conjectures.Erdos.P364.SpectralData
import Conjectures.Erdos.P364.Weights
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- RelativeSpectral.lean -/
section
namespace BealWork.Quadratic
open NumberField Real Filter BealWork.Cover BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical
noncomputable section

structure Flag (F : Type) [Field F] where
  basis : BasisRow (𝓞 F)
  det : basis.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def extend (E : Type) [Field E] [Algebra F E] (b : BasisRow (𝓞 F)) : BasisRow E :=
  b.map ((algebraMap F E).comp (algebraMap (𝓞 F) F))

def Flag.null (f : Flag F) := f.w = 0 ∧ f.c = 0 ∧ f.d = 0
def Flag.gain (f : Flag F) := envelope f.c f.d f.w

def Flag.score (f : Flag F) (x y : E) :=
  f.w/2 - if cross (extend E f.basis) x y = 0 then f.w else 0

def Flag.fits (f : Flag F) (v : FinPlace E) (x y : E) : Prop :=
  let b := extend E f.basis
  ∃ r t : E, r ≠ 0 ∧ x = r*(b.x+t*b.u) ∧ y = r*(b.y+t*b.v) ∧
    ∀ σ : E →+* PadicAlgCl v.resPrime.val, (∀ u, ‖σ u‖ = v.abv u) →
      ∀ J : Jet v.resPrime.val,
      (∀ u : 𝓞 F, VBound v.resPrime.val (J.D (σ (algebraMap F E (u:F)))) 0) →
      Guard J (σ t) (f.c / log v.resPrime.val) (f.d / log v.resPrime.val)

structure Input (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] where
  root : F
  root_sq : root^2 = 3
  base_degree : Module.finrank ℚ F = 2
  degree_ge : 2 ≤ Module.finrank F E
  x : 𝓞 E
  y : 𝓞 E
  rank : ∃ τ υ : Gal(E/F), τ (x:E)*υ (y:E) - τ (y:E)*υ (x:E) ≠ 0
  flag : FinPlace E → Flag F
  fits : ∀ v, (flag v).fits v (x:E) (y:E)
  finite : ∀ᶠ v in cofinite, (flag v).null
  stable : ∃ ρ > R/2, ∀ a b : E, a ≠ 0 ∨ b ≠ 0 →
    ρ ≤ wsum (fun v => (flag v).score a b)

namespace Input
variable (I : Input F E)

def axis (σ : E →+* ℂ) := σ (algebraMap F E I.root)

def Xi (σ : E →+* ℂ) : BealWork.Cover.Metric :=
  letI := Fintype.ofFinite Gal(E/F)
  Metric.graph (Metric.idSplit (I.axis σ)) (fun τ : Gal(E/F) =>
    Metric.splitOuter (I.axis σ) (σ (τ (I.x:E))) (σ (τ (I.y:E))))
    (Metric.coeff (Module.finrank F E))

def j := 𝔼 σ : E →+* ℂ, (I.Xi σ).volume

def S (v : FinPlace E) :=
  let b := extend E (I.flag v).basis
  𝔼 σ : E →+* ℂ, (I.Xi σ).fee
    (fstSplit (I.axis σ) Complex.I (σ b.x) (σ b.y))
    (sndSplit (I.axis σ) Complex.I (σ b.x) (σ b.y))

def δ (v : FinPlace E) := -log (max (v.abv (I.x:E)) (v.abv (I.y:E)))

def Bound : Prop :=
  wsum (fun v : FinPlace E =>
    (I.flag v).gain + 2*R*I.δ v - 2*(I.flag v).w*I.S v) ≤
      R * (I.j + log 8 + 2*log 8 / Module.finrank F E + 2*logDiscr F + 4*thetaMin 8)
end Input

def Spectral : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsScalarTower ℚ F E] [IsTotallyReal F] [IsGalois ℚ E] [IsTotallyComplex E]
    [IsGalois F E] (I : Input F E), I.Bound

end
end BealWork.Quadratic
end

/- ApplyRelative.lean -/
section
namespace BealWork.Cover

open Real Filter NumberField BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators
noncomputable section

variable {s i z : Ω} {n : ℕ}

def dataFlag (a : Axis s i) (z : Ω) (n p j : ℕ) : BealWork.Quadratic.Flag (subBase s i z) where
  basis := target a z j
  det := target_det a z j
  w := charge n p
  c := near n p
  d := jet n p
  w_nonneg := charge_nonneg n p
  c_nonneg := (charge_bounds n p).1
  d_le := jet_le n p

lemma flag_extension (a : Axis s i) (z : Ω) (n p j : ℕ) :
    BealWork.Quadratic.extend (pointField s i z) (dataFlag a z n p j).basis =
      flag (realEntry s i z) j := target_map a z j

lemma data_fits (a : Axis s i) (h : Point i n z) (m : ℕ)
    (v : FinPlace (pointField s i z)) {j : ℕ} (ha : AtPrime s i z n v j)
    (hg : LocalJet s i z n v j) :
    (dataFlag a z n v.resPrime.val j).fits v (reprX s i z m) (reprY s i z m) := by
  unfold BealWork.Quadratic.Flag.fits
  rw [flag_extension]
  have hr : rowLead s i z m j ≠ 0 := by
    rw [rowLead_eq]
    exact mul_ne_zero (reprX_ne h _ _) ha.1
  obtain ⟨hx,hy⟩ := row_decomposition a ha.1 m
  refine ⟨_,_,hr,hx,hy,?_⟩
  intro σ he J hJ
  have hp : 0 < log v.resPrime.val := log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  have hh := hg σ he J (hJ (intSqrt a z))
  simp only [dataFlag,near,jet,mul_div_cancel_right₀ _ hp.ne']
  exact hh

variable (a : Axis s i) (h : Point i n z)
variable (l : FinPlace (pointField s i z) → ℕ)

lemma data_finite (n : ℕ) :
    ∀ᶠ v in cofinite, (dataFlag a z n v.resPrime.val (l v)).null := by
  have ht := lift_prime (E := pointField s i z) (n := n) (jet n) (fun _ h => (outside h).2.2.1)
  filter_upwards [(charge_total (E := pointField s i z) n).eventually,
    (near_total (E := pointField s i z) n).eventually,ht.eventually] with p hc hn hj
  exact ⟨hc,hn,hj⟩

lemma data_stable (hs : Stable s i z n l) :
    ∃ ρ > R/2, ∀ x y : pointField s i z, x ≠ 0 ∨ y ≠ 0 →
      ρ ≤ wsum (fun v => (dataFlag a z n v.resPrime.val (l v)).score x y) := by
  obtain ⟨ρ,hr,hg⟩ := hs
  refine ⟨ρ,hr,fun x y hn => ?_⟩
  simp only [BealWork.Quadratic.Flag.score,flag_extension]
  exact hg x y hn

structure Placement (s i z : Ω) (n : ℕ) (l : FinPlace (pointField s i z) → ℕ) : Prop where
  ordinary : ∀ v, AtPrime s i z n v (l v)
  relative : ∀ v, LocalJet s i z n v (l v)
  stable : Stable s i z n l

include a h in
theorem placement_exists (hd : 4 ∣ n) (hm : R/2 < margin n) :
    ∃ l, Placement s i z n l := by
  obtain ⟨l,hl,hv,hj⟩ := fixed_flags a h hd
  exact ⟨l,hv,hj,stability a h hm hl (improved_all a h hv 0)⟩

variable (hl : Placement s i z n l) (m : ℕ)

def testInput (a : Axis s i) (h : Point i n z) (l : FinPlace (pointField s i z) → ℕ)
    (hl : Placement s i z n l) (m : ℕ) :
    BealWork.Quadratic.Input (subBase s i z) (pointField s i z) where
  root := sqrtBase s i z
  root_sq := sqrtBase_sq a z
  base_degree := subBase_degree a z
  degree_ge := degree_ge_two a h
  x := (integralPair a h m).1
  y := (integralPair a h m).2
  rank := conjugate_rank a h m
  flag v := dataFlag a z n v.resPrime.val (l v)
  fits v := data_fits a h m v (hl.ordinary v) (hl.relative v)
  finite := data_finite a l n
  stable := data_stable a l hl.stable

lemma test_j : (testInput a h l hl m).j = Metric.j s i z m := rfl

lemma test_S (v : FinPlace (pointField s i z)) : (testInput a h l hl m).S v = Metric.S s i z m (l v) := by
  apply Finset.expect_congr rfl
  intro σ _
  let b := BealWork.Quadratic.extend (pointField s i z) (dataFlag a z n v.resPrime.val (l v)).basis
  have he : b.map σ = flag (σ (realEntry s i z)) (l v) := by
    rw [show b = _ from flag_extension a z n v.resPrime.val (l v),map_flag]
  have hx : σ b.x = _ := congrArg BasisRow.x he
  have hy : σ b.y = _ := congrArg BasisRow.y he
  change (Metric.actual s i z σ (Metric.coeff (degree s i z)) m).fee
    (fstSplit _ Complex.I (σ b.x) (σ b.y)) (sndSplit _ Complex.I (σ b.x) (σ b.y)) = _
  rw [hx,hy]
  rfl

include a h hl in
theorem test_inequality (hs : BealWork.Quadratic.Spectral) (ht : thetaMin 8 ≤ -0.962) :
    RowBound s i z n l m := by
  have := point_galois a h
  have := point_totally_complex s h
  have := subBase_real a z
  have := relative_galois a h
  have hb := hs (testInput a h l hl m)
  unfold BealWork.Quadratic.Input.Bound at hb
  simp only [test_j,test_S] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ R_pos.le
  exact add_le_add (add_le_add le_rfl (base_discr a z)) (by linarith only [ht])

theorem sequence_of_relative (hs : BealWork.Quadratic.Spectral) : SpectralSequence := by
  intro s i z n a h hd _ hm ht
  obtain ⟨l,hl⟩ := placement_exists a h hd hm
  exact ⟨l,fun m => test_inequality a h l hl m hs ht⟩

theorem estimate_of_relative (hs : BealWork.Quadratic.Spectral) : StepOneEstimate :=
  estimate_of_frame (from_inequality (frame_of_sequence (sequence_of_relative hs)))

end
end BealWork.Cover
end

/- QField.lean -/
section
namespace BealWork.Cover
open NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix
noncomputable section

variable {s i z : Ω} {n : ℕ}

lemma entry_flip (a : Axis s i) (h : Point i n z) :
    ∃ τ : Gal(pointField s i z/ℚ), τ (realEntry s i z) = -realEntry s i z := by
  have := point_galois a h
  have he : IsConjRoot ℚ (-realEntry s i z) (realEntry s i z) :=
    (sqrt_minpoly _ (by rw [neg_sq,entry_sq a z])).trans (sqrt_minpoly _ (entry_sq a z)).symm
  exact he.exists_algEquiv

def qBase (a : Axis s i) (h : Point i n z) : QuadraticBase (pointField s i z) where
  root := ⟨realEntry s i z,int_sqrt (entry_sq a z)⟩
  square := entry_sq a z
  flip := (entry_flip a h).choose
  neg := (entry_flip a h).choose_spec

def asRelative (a : Axis s i) (h : Point i n z) (g : (qBase a h).H) :
    GroupE s i z := by
  let F := subBase s i z
  have he : g.val.toAlgHom.comp F.val = F.val := by
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    obtain rfl : x = realEntry s i z := hx
    exact (qBase a h).fixed g
  exact F.fixingSubgroupEquiv ⟨g.val,by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact DFunLike.congr_fun he ⟨x,hx⟩⟩

def qPair (a : Axis s i) (h : Point i n z) (m : ℕ) : Fin 2 → 𝓞 (pointField s i z) :=
  ![(integralPair a h m).1,(integralPair a h m).2]

lemma qPair_ne (a : Axis s i) (h : Point i n z) (m : ℕ) :
    qPair a h m ≠ 0 := by
  intro e
  apply reprX_ne h m s
  exact congrArg (fun x : 𝓞 (pointField s i z) => (x : pointField s i z)) (congrFun e 0)

def nSlots (s i z : Ω) := Nat.card (GroupE s i z)

def qIndex (s i z : Ω) : GroupE s i z ≃ Fin (nSlots s i z) :=
  Finite.equivFin _

def qRows (a : Axis s i) (h : Point i n z) (m : ℕ) :
    Matrix (Fin (nSlots s i z) ⊕ Fin 2) (Fin 2) (𝓞 (pointField s i z)) :=
  Matrix.of (Sum.elim (fun t j =>
      let τ := (qIndex s i z).symm t
      let x := qPair a h m j
      ⟨τ (x:pointField s i z),IsIntegral.map (τ.restrictScalars ℚ) x.property⟩) (fun _ _ => 0))

lemma qRows_apply (a : Axis s i) (h : Point i n z) (m : ℕ) (τ : GroupE s i z) (j : Fin 2) :
    (qRows a h m (.inl (qIndex s i z τ)) j : pointField s i z) =
      τ (qPair a h m j : pointField s i z) := by
  change (qIndex s i z).symm (qIndex s i z τ) (qPair a h m j : pointField s i z) = _
  rw [Equiv.symm_apply_apply]

lemma qRows_slot (a : Axis s i) (h : Point i n z) (m : ℕ) (g : (qBase a h).H) (j : Fin 2) :
    (qRows a h m (.inl (qIndex s i z (asRelative a h g))) j : pointField s i z) =
      g.val (qPair a h m j : pointField s i z) := by
  rw [qRows_apply]
  rfl

end
end BealWork.Cover
end

/- QBinding.lean -/
section
namespace BealWork.Cover
open NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix
noncomputable section

variable {s i z : Ω} {n : ℕ}

def qFlag (a : Axis s i) (z : Ω) (n p j : ℕ) : QFlag (pointField s i z) where
  mat :=
    let r := flag (realEntry s i z) j
    let H := integral_flag (int_sqrt (entry_sq a z)) j
    !![⟨r.x,H.1⟩,⟨r.y,H.2.1⟩; ⟨r.u,H.2.2.1⟩,⟨r.v,H.2.2.2⟩]
  det := by
    rw [Matrix.det_fin_two]
    exact Subtype.ext (flag_det (entry_sq a z) j)
  w := charge n p
  c := near n p
  d := jet n p
  w_nonneg := charge_nonneg _ _
  c_nonneg := (charge_bounds _ _).1
  d_le := jet_le _ _

theorem qFlag_fixed (a : Axis s i) (h : Point i n z) (p j : ℕ)
    (g : (qBase a h).H) (u v : Fin 2) :
    g.val ((qFlag a z n p j).mat u v : pointField s i z) = (qFlag a z n p j).mat u v := by
  have he : (flag (realEntry s i z) j).map g.val.toAlgHom.toRingHom =
      flag (realEntry s i z) j := by
    rw [map_flag,show g.val.toAlgHom.toRingHom (realEntry s i z) = realEntry s i z from
      (qBase a h).fixed g]
  fin_cases u <;> fin_cases v
  · exact congrArg BasisRow.x he
  · exact congrArg BasisRow.y he
  · exact congrArg BasisRow.u he
  · exact congrArg BasisRow.v he

lemma slope_scaled (n : ℕ) (v : FinPlace (pointField s i z)) :
    (v.resPrime.val:ℝ)^(-proxAt v.resPrime.val n) = exp (-near n v.resPrime.val) ∧
    (v.resPrime.val:ℝ)^(-slopeAt v.resPrime.val n) = exp (-jet n v.resPrime.val) := by
  have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [rpow_def_of_pos hp,rpow_def_of_pos hp]
  unfold near jet proxAt slopeAt rVal
  constructor <;> congr 1 <;> ring

lemma lead_eq (a : Axis s i) (m : ℕ) (v : FinPlace (pointField s i z)) {j : ℕ}
    (hv : AtPrime s i z n v j) :
    v.abv (rowLead s i z m j) = max (v.abv (reprX s i z m)) (v.abv (reprY s i z m)) := by
  have ht := hv.2.trans_eq (slope_scaled n v).1
  have ht' := ht.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (charge_bounds _ _).1))
  have hle {x y : pointField s i z} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
      v.abv (rowLead s i z m j * (x + baseSlope s i z j * y)) ≤ v.abv (rowLead s i z m j) := by
    rw [map_mul]
    apply mul_le_of_le_one_right (v.abv.nonneg _)
    apply (v.isNonarchimedean _ _).trans
    rw [map_mul]
    exact max_le (v.abv_le_one ⟨_,hx⟩)
      (mul_le_one₀ ht' (v.abv.nonneg _) (v.abv_le_one ⟨_,hy⟩))
  obtain ⟨hx,hy,hu,hw⟩ := integral_flag (int_sqrt (entry_sq a z)) j
  obtain ⟨fx,fy⟩ := row_decomposition a hv.1 m
  apply le_antisymm (lead_le a _ _ _)
  rw [fx,fy]
  exact max_le (hle hx hu) (hle hy hw)

theorem qFlag_fits (a : Axis s i) (h : Point i n z) (m : ℕ)
    (v : FinPlace (pointField s i z)) {j : ℕ} (hv : AtPrime s i z n v j)
    (hd : LocalJet s i z n v j) :
    (qFlag a z n v.resPrime.val j).Fits (qBase a h) v (qPair a h m) := by
  have hp : rowLead s i z m j ≠ 0 := by
    rw [rowLead_eq]
    exact mul_ne_zero (reprX_ne h _ _) hv.1
  refine ⟨fun e => hp (congrArg (fun x : 𝓞 (pointField s i z) => (x:pointField s i z)) e),
    lead_eq a m v hv,v.embedding (baseSlope s i z j),?_,?_,?_⟩
  · change v.embedding (wedge s i z m j) =
      v.embedding (rowLead s i z m j) * v.embedding (baseSlope s i z j)
    rw [wedge_factored hv.1,map_mul]
  · rw [FinPlace.norm_embedding]
    exact hv.2.trans_eq (slope_scaled n v).1
  intro J hJ
  have hg := hd v.embedding v.norm_embedding J (by
    rw [VBound,neg_zero,rpow_zero]
    exact hJ)
  exact hg.der.trans_eq (slope_scaled n v).2

end
end BealWork.Cover
end

/- QInterval.lean -/
section
namespace BealWork.Cover
open Real MeasureTheory BealWork.Triples OAI.NumberTheory.Beal
noncomputable section

def qBand : Band := ⟨√3 / 8, √3, by positivity, by
  linarith [show (0:ℝ) < √3 by positivity]⟩

lemma qBand_ratio : qBand.hi / qBand.lo = 8 := by
  change √3 / (√3 / 8) = (8:ℝ)
  field_simp

lemma qBand_len : qBand.len = log 8 := by rw [Band.len,qBand_ratio]

lemma qBand_width : qBand.width = R := by
  rw [Band.width,R_star]
  unfold qBand sStar
  dsimp
  field_simp
  ring

lemma qBand_theta : Spectral.theta qBand ≤ thetaMin 8 := by
  unfold Spectral.theta thetaMin archPsi
  rw [qBand_ratio,log_div (by norm_num) (by norm_num)]
  norm_num
  linarith [eulerMascheroniConstant_lt_two_thirds]

lemma qBand_gain (F : Spectral.Flag) :
    F.psi qBand = envelope F.c F.d F.w := by
  have hs : (0:ℝ) < √3 := by positivity
  have hpre : exp ⁻¹' (qBand : Set ℝ) = Set.Ico (-log 8 + log (√3)) (0 + log (√3)) := by
    ext t
    change (√3/8 ≤ exp t ∧ exp t < √3) ↔ -log 8 + log (√3) ≤ t ∧ t < 0 + log (√3)
    rw [← exp_le_exp (x := -log 8 + log (√3)), ← exp_lt_exp (x := t),
      exp_add, exp_neg, exp_log (by norm_num : (0:ℝ)<8),zero_add,exp_log hs,div_eq_inv_mul]
  rw [Spectral.Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop),hpre,integral_Ico_eq_integral_Ioc,envelope,
    ← intervalIntegral.integral_of_le (by linarith [log_pos (by norm_num : (1:ℝ)<8)]),
    ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [exp_add,exp_log hs,exp_neg]
  apply congrArg (min F.w)
  apply congrArg₂ min <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

end
end BealWork.Cover
end

/- QPlacement.lean -/
section
namespace BealWork.Cover
open NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix
noncomputable section

variable {s i z : Ω} {n : ℕ}

variable (a : Axis s i) (h : Point i n z)
variable (l : FinPlace (pointField s i z) → ℕ)

theorem q_stable (hs : Stable s i z n l) :
    QStable qBand (fun v => qFlag a z n v.resPrime.val (l v)) := by
  obtain ⟨ρ,hρ,hh⟩ := hs
  refine ⟨ρ,by rwa [qBand_width],fun w hw => ?_⟩
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hn
    apply hw
    funext j
    fin_cases j
    · exact hn.1
    · exact hn.2
  refine (hh (w 0) (w 1) hw').trans_eq ?_
  apply congrArg finsum
  funext p
  apply congrArg (p.place.weight * ·)
  by_cases hc : cross (flag (realEntry s i z) (l p)) (w 0) (w 1) = 0
  · have he : (qFlag a z n p.resPrime.val (l p)).wedge w = 0 := hc
    rw [if_pos he]
    change charge n p.resPrime.val / 2 - onLine n l (w 0) (w 1) p = -charge n p.resPrime.val / 2
    rw [onLine,if_pos hc]
    ring
  have he : (qFlag a z n p.resPrime.val (l p)).wedge w ≠ 0 := hc
  rw [if_neg he]
  change charge n p.resPrime.val / 2 - onLine n l (w 0) (w 1) p = charge n p.resPrime.val / 2
  rw [onLine,if_neg hc,sub_zero]

lemma q_finite (n : ℕ) :
    {v : FinPlace (pointField s i z) | ¬(qFlag a z n v.resPrime.val (l v)).Null}.Finite := by
  exact data_finite a l n

def qData (a : Axis s i) (h : Point i n z) (l : FinPlace (pointField s i z) → ℕ)
    (hl : Placement s i z n l) (m : ℕ) : QInput (pointField s i z) where
  B := qBase a h
  band := qBand
  x := qPair a h m
  x_ne_zero := qPair_ne a h m
  flag v := qFlag a z n v.resPrime.val (l v)
  fixed v := qFlag_fixed a h v.resPrime.val (l v)
  fits v := qFlag_fits a h m v (hl.ordinary v) (hl.relative v)
  stable := q_stable a l hl.stable
  finite := q_finite a l n
  m := nSlots s i z
  L := qRows a h m
  slot g := .inl (qIndex s i z (asRelative a h g))
  slot_eq := qRows_slot a h m
  Ldummy _ _ := rfl

variable (hl : Placement s i z n l) (m : ℕ) (v : FinPlace (pointField s i z))

lemma qData_psi :
    ((qData a h l hl m).flag v).psi (qData a h l hl m).band = psi n v.resPrime.val :=
  qBand_gain ((qData a h l hl m).flag v).numbers

lemma qData_delta : (qData a h l hl m).δ v = delta s i z m v := rfl

end
end BealWork.Cover
end
