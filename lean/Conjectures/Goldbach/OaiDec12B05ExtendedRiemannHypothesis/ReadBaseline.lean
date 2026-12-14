import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalPhaseBOutput
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalSeparatorMeso
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostSimulate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceTangent
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.LabelMaskConvexity

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean -/
section

/- # A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

open scoped Classical in
/- Log-profile extended trivially on empty shapes. -/
private def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥

private lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)

variable [Finite X]

private lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, ite_eq_left h, v.zero, logBot_zero]

private lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]

private lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, ite_eq_left this, logBot_of_ne_zero hpos.ne']

private def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)

private lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

private lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · -- Restrict to a single summand.
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

private def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      -- Homogeneity from Conic (also immediate by scaling back).
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

variable (ht : v.Tight) (hv : Score.Conic v) {K : Subfield ℂ}

private lemma tpUpper : ((cold v ht hv).restrict K.subtype).tpUpper := by
  intro X _ L T p hp
  rw [ColdPrice.restrict_val]
  change fee v _ _ ≤ _
  rcases isEmpty_or_nonempty X with h | h
  · simp [fee_empty]
  rw [← expBot_le_expBot, exp_fee, expBot_coe, mul_comm,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ht.good.tp hp

private lemma archOnly [NumberField K] (hf : ThermalPrice.Height K v) :
    ArchOnly ((cold v ht hv).restrict K.subtype) := by
  intro X _ L T hT hi hall
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let H := (cold v ht hv).restrict K.subtype
  have hice : ThermalPrice.ice v L (K.subtype ∘ T) = H.real L T := by
    have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L hT]
    exact (fee_eq_log _ _ h).symm
  have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
    Finset.sum_neg (by simp) Finset.univ_nonempty
  apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨E, Z, heq, he, hz⟩ := hall n
  dsimp only
  constructor
  · -- cheap perturbation at infinity
    intro σ
    refine ⟨E, ?_, ?_⟩
    · rw [heq, add_sub_cancel_left, hice, ← exp_fee]
      exact expBot_strictMono.monotone hz
    · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he (.mk σ)
  · -- trivial dyadic bound using integrality
    refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
    · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v.zero]
      positivity
    · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
      exact IsIntegral.prod _ (fun i _ => hi (x i))

/- Supply cold prices with the purely archimedean obstruction,
from the tensor height obstruction. -/
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean -/
section

/- # A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/- A tight conic profile with a height obstruction on each number field containing `i`. -/
theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Close.lean -/
section

/- # Height input (unconditional)

Apply the height obstruction to obtain a cold price satisfying the height inequality. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence.Schanuel

theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean -/
section

/- # From wire tightness to shared-label tightness

Use the planar geometry relay construction of
`OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade` (also the source of some of the code).
These relays have controlled TP cost for their kernels. As the
kernel entries are integers, they are both defined over our subfield
and locally integral; hence for a price below cost we have
`p(kernel) ≤ H(kernel) ≤ TP bound`.

The relays imply (for wire-tight prices) that the slack of a shared
label cannot decrease along a cap chain. By the planar geometry, it
can then be bounded above by the slack of a wire plus arbitrarily
little, as in the cited file. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap

variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}

private lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

/- A complex tensor is defined over K with given price (in bits). -/
private def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)

variable {A B : Reso} {x y : ℝ}

private lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]

private lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]

private lemma relay_le (htp : H.tpUpper) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)
    refine (upper hp _ hi).trans (htp ?_)
    rw [show K.subtype ∘ k = R.k from funext hk]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]

variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}

private def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2

private lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]

private lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩

omit [Nonempty I] in
private lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ log_two.ne']

private lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]

private def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s

variable (htp : H.tpUpper) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw

-- Along a step, the cap relay cost (up to ε per copy) is
-- the nominal increase in label price plus the wire price.
-- Since the output wire price is attained, the actual
-- increase in label price can then be bounded by the nominal one.
private lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain

/- Wire tightness and cost domination give the shared-label lower bound. -/
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  -- Grow s to u including two sufficiently far opposite points.
  -- Dropping to a wire between those points shows slack at u is small.
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Close.lean -/
section

/- # Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price). -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

/- Wire-tight admissible prices have the full direct sum law. -/
private def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)

variable [NumberField K]

private def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h

/- Product formula from height and TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

/- Existence of a cold price with the product formula inequality,
for each number field in ℂ containing `i`, from the height input. -/
theorem localProductFormula_of_height (h : Price.HeightInput) : Price.LocalProductFormula := by
  intro K _ hI
  obtain ⟨H, height, htp⟩ := h K hI
  exact ⟨H, thermalize H height htp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean -/
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Arithmetic tensor price input over a single number field
in ℂ containing i. -/
theorem Price.localProductFormula : Price.LocalProductFormula :=
  Envelope.localProductFormula_of_height Price.Height.exists_price

/- Arithmetic price comparison (`r:input`, finite form).
Build **one** price on the algebraic closure (even, any given
algebraic extension) of ℚ, providing the product formula estimate for
all number fields in it and all nonzero placed integral tensors. -/
theorem ColdPrice.exists_pf (A : Type)
    [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula :=
  Price.localProductFormula.global

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Profile.lean -/
section

/- # Finite-read profiles

A profile is a nonnegative homogeneous PL function on the plane of momenta;
it specifies the directional depth requested in a read. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/- Profile for a finite read: nonnegative, positively homogeneous, piecewise linear. -/
structure Profile extends PL where
  homog : toPL.Homog
  nonneg : 0 ≤ toPL

namespace Profile

lemma toPL_injective : Function.Injective toPL := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

instance : FunLike Profile Plane ℝ where
  coe f := f.toPL
  coe_injective := DFunLike.coe_injective.comp toPL_injective

variable (f g : Profile) (p : Plane)

lemma ext {f g : Profile} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h

lemma continuous : Continuous f := f.toPL.continuous

instance : ContinuousMapClass Profile Plane ℝ where
  map_continuous := continuous

@[simp] lemma toPL_apply : f.toPL p = f p := rfl
lemma apply_nonneg : 0 ≤ f p := f.nonneg p

@[simp]
lemma apply_zero : f 0 = 0 := f.homog.apply_zero

lemma apply_smul {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f (a • p) = a * f p := f.homog _ ha _

instance : Zero Profile where
  zero := ⟨0, PL.homog_zero, le_rfl⟩

@[simp] lemma toPL_zero : (0 : Profile).toPL = 0 := rfl
@[simp] lemma zero_apply : (0 : Profile) p = 0 := rfl

instance : Max Profile where
  max f g := ⟨f.toPL ⊔ g.toPL, f.homog.sup g.homog, le_sup_of_le_left f.nonneg⟩

instance : Min Profile where
  min f g := ⟨f.toPL ⊓ g.toPL, f.homog.inf g.homog, le_inf f.nonneg g.nonneg⟩

instance : LE Profile := ⟨fun f g => ∀ p, f p ≤ g p⟩
instance : LT Profile := ⟨fun f g => f.toPL < g.toPL⟩

instance : DistribLattice Profile :=
  Function.Injective.distribLattice toPL toPL_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_def {f g : Profile} : f ≤ g ↔ ∀ p, f p ≤ g p := .rfl

lemma zero_le : 0 ≤ f := f.nonneg

instance : OrderBot Profile where
  bot := 0
  bot_le := zero_le

@[simp] lemma bot_eq_zero : (⊥ : Profile) = 0 := rfl
@[simp] lemma toPL_sup : (f ⊔ g).toPL = f.toPL ⊔ g.toPL := rfl
@[simp] lemma toPL_inf : (f ⊓ g).toPL = f.toPL ⊓ g.toPL := rfl
@[simp] lemma sup_apply : (f ⊔ g) p = max (f p) (g p) := rfl
@[simp] lemma inf_apply : (f ⊓ g) p = min (f p) (g p) := rfl

@[simp]
lemma finset_inf'_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (F : ι → Profile) (p : Plane) :
    (s.inf' hs F) p = s.inf' hs (fun i => F i p) :=
  map_finset_inf' (⟨fun f => f p, fun _ _ => rfl⟩ : InfHom Profile ℝ) hs F

instance : Add Profile where
  add f g := ⟨f.toPL + g.toPL, f.homog.add g.homog, fun p => add_nonneg (f.apply_nonneg p) (g.apply_nonneg p)⟩

@[simp] lemma toPL_add : (f + g).toPL = f.toPL + g.toPL := rfl
@[simp] lemma add_apply : (f + g) p = f p + g p := rfl

/- Scale a profile; negative scales are treated as zero. -/
def scale (a : ℝ) (f : Profile) : Profile :=
  ⟨max a 0 • f.toPL, f.homog.smul _, fun p =>
    mul_nonneg (le_max_right a 0) (f.apply_nonneg p)⟩

lemma toPL_scale (a : ℝ) : (f.scale a).toPL = max a 0 • f.toPL := rfl

lemma scale_apply {a : ℝ} (ha : 0 ≤ a) (p : Plane) :
    f.scale a p = a * f p := by
  change max a 0 * f p = _
  rw [max_eq_left ha]

@[simp] lemma scale_one : f.scale 1 = f := by
  refine Profile.ext fun _ => ?_; rw [scale_apply _ zero_le_one, one_mul]

@[simp] lemma scale_zero : f.scale 0 = 0 := by
  refine Profile.ext fun _ => ?_; rw [scale_apply _ le_rfl, zero_mul, zero_apply]

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Mask.lean -/
section

/- # The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

/- Profile of copies held on a cell. -/
def profile (K : Cell) : Profile :=
  ⟨K.support, K.homog_support, K.support_nonneg⟩

variable (K L : Cell)

@[simp] lemma profile_toPL : K.profile.toPL = K.support := rfl
lemma profile_apply (p : Plane) : K.profile p = K.support p := rfl

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

@[simp] lemma profile_zero : profile 0 = 0 :=
  Profile.toPL_injective support_zero

@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)

@[simp] lemma profile_add : (K + L).profile = K.profile + L.profile :=
  Profile.toPL_injective (support_add ..)

lemma profile_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).profile = K.profile.scale a := by
  apply Profile.toPL_injective
  rw [Profile.toPL_scale, max_eq_left ha]
  exact K.support_smul ha

end Cell

namespace Profile

/- Integrated depth of a profile (with respect to half arc length). -/
def mass (f : Profile) : ℝ := ∫ p, f p ∂angular

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

/- Profile of a value held at a finite set of sites, and also at zero. -/
def span (s : Finset Plane) : Profile := (Cell.hull s).profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

theorem span_le_span {s t : Finset Plane} :
    span s ≤ span t ↔ Cell.hull s ≤ Cell.hull t := Cell.profile_le_profile ..

theorem span_mono : Monotone span :=
  fun _ _ h => span_le_span.mpr <| Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

/- Profile of the mask `s`. -/
def mask : Profile :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty (fun i => span (s i))

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem mask_le (i : ι) : mask s ≤ span (s i) := (le_mask s).mp le_rfl i

theorem le_mask_apply {p : Plane} {a : ℝ} :
    a ≤ mask s p ↔ ∀ i, a ≤ span (s i) p := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem exists_mask_eq (p : Plane) : ∃ i, mask s p = span (s i) p := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => span (s i) p)
  exact ⟨i, le_antisymm (mask_le s i p) ((le_mask_apply s).mpr hi)⟩

@[simp]
theorem mask_const (s : Finset Plane) : mask (fun _ : ι => s) = span s :=
  le_antisymm (mask_le _ (Classical.arbitrary _)) ((le_mask _).mpr (fun _ => le_rfl))

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Cost.lean -/
section

/- # Price of a profile read

We define the normalized cost by arbitrary representing list; well-definedness
and finiteness follow from the finite-read theorem.

All contexts are implicitly centered by the `Price.center` evaluation. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G : Type} [Field K] [AddCommGroup G] [Finite G]
variable (p : ColdPrice K)

/- Normalized cost of reading `x` on `f` in the centered context `V`,
meaning: the price increment for one read, minus that list's baseline.
When the label type `E` is nonempty the infimum is over a singleton
set of costs (`readCost_mask`, `Profile.exists_mask`). -/
def readCost [Finite E] (V : View Plane E) (x : E → G) (f : Profile) : ℝ :=
  sInf {r | ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane),
    Profile.mask s = f ∧ p.maskCost V x s = r}

/- Semantic invariant for knowledge: cost vanishes, even upon further
extension. An extension retains all information from `V`, acting on labels by
composition with any map `j`. -/
def Valid (V : View Plane E) (x : E → G) (f : Profile) : Prop :=
  ∀ ⦃E' : Type⦄ [Finite E'] [Nonempty E'] (W : View Plane E') (j : E' → E),
    V.comap j ≤ W.center →
      p.readCost W (x ∘ j) f = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Certificates.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

variable {E D : Type}

/- The knowledge rules. See the file header for their meaning. -/
inductive Knows (V : View Plane E) (q : ℕ) :
    {G : Type} → [AddCommGroup G] → (E → G) → (Plane → ℝ) → Prop where
  | zero {G : Type} [AddCommGroup G] {f : Plane → ℝ} :
      Knows V q (0 : E → G) f
  | of_holds {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (s : Finset Plane) (hx : ∀ a ∈ s, V.center.Holds a x)
      (hf : ∀ P, f P ≤ 0 ∨ ∃ a ∈ s, f P ≤ ⟪a, P⟫) :
      Knows V q x f
  | weaken_homogeneous {G : Type} [AddCommGroup G] {x : E → G} {f g : Plane → ℝ}
      (hx : Knows V q x f) (hg : ∀ P, g P ≤ 0 ∨ ∃ t : ℝ, 0 < t ∧ t * g P ≤ f (t • P)) :
      Knows V q x g
  | add {G : Type} [AddCommGroup G] {x y : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y f) : Knows V q (x + y) f
  | neg {G : Type} [AddCommGroup G] {x : E → G} {f : Plane → ℝ}
      (hx : Knows V q x f) : Knows V q (-x) f
  | map {G H : Type} [AddCommGroup G] [AddCommGroup H] [Finite G]
      {x : E → G} {f : Plane → ℝ} (hx : Knows V q x f)
      (u : G →+ H) : Knows V q (fun e => u (x e)) f
  | bilinear {G H I : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup I]
      [Finite G] [Finite H] {x : E → G} {y : E → H} {f g h : Plane → ℝ}
      (hx : Knows V q x f) (hy : Knows V q y g)
      (u : G →+ H →+ I)
      (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
      Knows V q (fun e => u (x e) (y e)) h
  | sup {n : ℕ} {x : E → ZMod (q ^ n)} {f g : Plane → ℝ}
      (hf : Knows V q x f) (hg : Knows V q x g) : Knows V q x (f ⊔ g)

namespace Knows
variable {V : View Plane E} {q : ℕ}
  {G : Type} [AddCommGroup G] {x y : E → G} {f g h : Plane → ℝ}

lemma congr (hx : V.Knows q x f) (heq : ∀ e, x e = y e) : V.Knows q y f :=
  (funext heq : x = y) ▸ hx

lemma weaken_pos (hx : V.Knows q x f) (hg : ∀ P, g P ≤ max (f P) 0) : V.Knows q x g := by
  refine hx.weaken_homogeneous fun P => ?_
  rcases le_sup_iff.mp (hg P) with h | h
  · exact Or.inr ⟨1, zero_lt_one, by simpa using h⟩
  · exact Or.inl h

lemma weaken (hx : V.Knows q x f) (hfg : ∀ P, g P ≤ f P) : V.Knows q x g :=
  hx.weaken_pos (fun P => le_sup_of_le_left (hfg P))

lemma sub (hx : V.Knows q x f) (hy : V.Knows q y f) : V.Knows q (x - y) f := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma at_zero : V.Knows q x 0 :=
  .of_holds ∅ (by simp) (fun _ => Or.inl le_rfl)

lemma of_holds_single {a : Plane} (hx : V.center.Holds a x) :
    V.Knows q x (fun P => max ⟪a, P⟫ 0) :=
  .of_holds {a} (by simpa using hx) (by
    intro P
    rcases le_total ⟪a, P⟫ 0 with h | h
    · exact Or.inl (max_le h le_rfl)
    · exact Or.inr ⟨a, by simp, max_le le_rfl h⟩)

lemma add_inf (hx : V.Knows q x f) (hy : V.Knows q y g) : V.Knows q (x + y) (f ⊓ g) :=
  (hx.weaken (fun _ => inf_le_left)).add (hy.weaken (fun _ => inf_le_right))

lemma sum {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (∑ i ∈ s, x i) f :=
  s.sum_induction x (fun y => V.Knows q y f) (fun _ _ => Knows.add) zero hx

lemma sum_apply {ι : Type*} {x : ι → E → G} {s : Finset ι}
    (hx : ∀ i ∈ s, V.Knows q (x i) f) :
    V.Knows q (fun e => ∑ i ∈ s, x i e) f :=
  (sum hx).congr (fun _ => Finset.sum_apply ..)

lemma pi {ι : Type} [Finite ι] {G : ι → Type} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] {x : E → ∀ i, G i}
    (hx : ∀ i, V.Knows q (fun e => x e i) f) : V.Knows q x f := by
  classical
  let := Fintype.ofFinite ι
  refine (sum_apply (s := Finset.univ)
    (fun i _ => (hx i).map (AddMonoidHom.single G i))).congr ?_
  intro e
  exact Finset.univ_sum_single _

lemma sup_base {x : E → ZMod q} (hf : V.Knows q x f) (hg : V.Knows q x g) :
    V.Knows q x (f ⊔ g) := by
  have hs := fun {x : E → ZMod (q ^ 1)} => Knows.sup (V := V) (x := x) (f := f) (g := g)
  rw [pow_one] at hs
  exact hs hf hg

lemma mul {R : Type} [Ring R] [Finite R] {x y : E → R}
    (hx : V.Knows q x f) (hy : V.Knows q y g)
    (hh : ∀ P Q, h (P + Q) ≤ f P + g Q) :
    V.Knows q (x * y) h :=
  hx.bilinear hy AddMonoidHom.mul hh

lemma const_mul {R : Type} [Ring R] [Finite R] {x : E → R}
    (hx : V.Knows q x f) (a : R) : V.Knows q (fun e => a * x e) f :=
  hx.map (AddMonoidHom.mul a)

lemma zsmul [Finite G] (hx : V.Knows q x f) (n : ℤ) :
    V.Knows q (n • x) f :=
  hx.map (n • AddMonoidHom.id G)

/- Survives extension of context. -/
lemma comap_of_le (hx : V.Knows q x f)
    (t : D → E) {W : View Plane D} (h : V.comap t ≤ W.center) :
    W.Knows q (x ∘ t) f := by
  induction hx with
  | zero => exact .zero
  | of_holds s hx hf => exact .of_holds s (fun _ ha => (hx _ ha).pull_center h) hf
  | weaken_homogeneous _ hg ih => exact ih.weaken_homogeneous hg
  | add _ _ ih ig => exact ih.add ig
  | neg _ ih => exact ih.neg
  | map _ u ih => exact ih.map u
  | bilinear _ _ u hh ih ig => exact ih.bilinear ig u hh
  | sup _ _ ih ig => exact ih.sup ig

/- Recovering a summand where the other summands are known.

Specifically we know `x i` on `h` if at each momentum it is already
known there to the required extent, or else the sum and every other
summand are. -/
lemma recover {ι : Type*} [Fintype ι] {n : ℕ}
    {x : ι → E → ZMod (q ^ n)} {f : ι → Plane → ℝ}
    (hs : V.Knows q (∑ i, x i) g) (hx : ∀ i, V.Knows q (x i) (f i))
    (i : ι)
    (hh : ∀ P, h P ≤ f i P ∨ (h P ≤ g P ∧ ∀ j, j ≠ i → h P ≤ f j P)) :
    V.Knows q (x i) h := by
  classical
  let a P := if h P ≤ f i P then 0 else h P
  have hs' : V.Knows q (∑ i, x i) a := hs.weaken_pos <| by
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left ((hh P).resolve_left hP).1
  have hr : V.Knows q (∑ j ∈ Finset.univ.erase i, x j) a := by
    refine sum fun j hj => (hx j).weaken_pos ?_
    intro P
    unfold a
    split_ifs with hP
    · exact le_sup_right
    · exact le_sup_of_le_left (((hh P).resolve_left hP).2 j (Finset.mem_erase.mp hj).1)
  have hi : V.Knows q (x i) a := by
    simpa using hs'.sub hr
  refine ((hx i).sup hi).weaken ?_
  intro P
  change h P ≤ max (f i P) (a P)
  unfold a
  split_ifs with hP
  · exact le_sup_of_le_left hP
  · exact le_sup_right

lemma mono_center {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W.center) :
    W.Knows q x f :=
  hx.comap_of_le id h

lemma mono {W : View Plane E} (hx : V.Knows q x f) (h : V ≤ W) :
    W.Knows q x f :=
  hx.mono_center (h.trans le_sup_left)

lemma comap (hx : V.Knows q x f) (t : D → E) :
    (V.comap t).Knows q (x ∘ t) f :=
  hx.comap_of_le t le_sup_left

end Knows
end OAI.NumberTheory.ExtendedRiemannHypothesis.View

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/FiniteRead.lean -/
section

/- # Finite-read API

We isolate the core finite-read conclusions for centered tensors. All prices are
cold, and the context label type is finite nonempty at each evaluation.

Only one read has to be evaluated at a time here. In particular we only state
convexity in the single scale. A simultaneous read of many signals on a common
profile is a single read in a product alphabet. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/- Price rules for a finite read. -/
class FiniteRead : Prop where
  /- Closed-form baseline. -/
  baseline_eq {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G]
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.baseline G s =
        Real.log (Nat.card G) *
          ((∑ᶠ i, (Profile.span (s i)).mass) - (Profile.mask s).mass)

  /- Any representing family computes the same normalized cost. -/
  readCost_mask {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.readCost V x (Profile.mask s) = p.maskCost V x s

  readCost_nonneg {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      0 ≤ p.readCost V x f

  readCost_zero {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) :
      p.readCost V x 0 = 0

  /- One-sided Lipschitz estimate, including monotonicity. -/
  readCost_sub_le {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f g : Profile) :
      p.readCost V x f - p.readCost V x g ≤
        Real.log (Nat.card G) * ((f ⊔ g).mass - g.mass)

  convexOn_readCost {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G) (f : Profile) :
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun a => p.readCost V x (f.scale a))

  /- Reading a fresh value already held on a cell, with no other copies. -/
  readCost_diag {K : Type} [Field K] (p : ColdPrice K)
      (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) (f : Profile) :
      p.readCost (View.copies s (id : G → G)) id f =
        Real.log (Nat.card G) * ((f ⊔ Profile.span s).mass - (Profile.span s).mass)

  /- Independent factors do not affect the read cost. -/
  readCost_prod_fst {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : E → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.fst) f = p.readCost V x f

  readCost_prod_snd {K : Type} [Field K] (p : ColdPrice K)
      {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
      [AddCommGroup G] [Finite G]
      (V : View Plane E) (W : View Plane F) (x : F → G) (f : Profile) :
      p.readCost (V.prod W) (x ∘ Prod.snd) f = p.readCost W x f

  /- Swapping two reads preserves the total cost. -/
  readCost_swap {K : Type} [Field K] (p : ColdPrice K)
      {E G H : Type} [Finite E] [Nonempty E]
      [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
      (y : E → H) (t : κ → Finset Plane) :
      p.readCost V x (Profile.mask s) +
          p.readCost (V.read x s) (y ∘ Shares.base) (Profile.mask t) =
        p.readCost V y (Profile.mask t) +
          p.readCost (V.read y t) (x ∘ Shares.base) (Profile.mask s)

  /- Nonnegativity bound for general contexts, not necessarily centered. -/
  le_cost_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [Finite E] [AddCommGroup G] [Finite G]
      (V : View Plane E) (T : E → K) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.cost V T + ↑(p.baseline G s) ≤ p.cost (V.read x s) (T ∘ Shares.base)

namespace ColdPrice

export FiniteRead (baseline_eq readCost_mask readCost_nonneg readCost_zero readCost_sub_le
  convexOn_readCost readCost_diag readCost_prod_fst readCost_prod_snd readCost_swap le_cost_read)

variable [FiniteRead]
variable {K E G : Type} [Field K] (p : ColdPrice K)
variable [Finite E] [Nonempty E] [AddCommGroup G] [Finite G]
variable (V : View Plane E) (x : E → G)

theorem readCost_mono : Monotone (p.readCost V x) := by
  intro f g h
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self, mul_zero] using p.readCost_sub_le V x f g

theorem readCost_le (f : Profile) :
    p.readCost V x f ≤ Real.log (Nat.card G) * f.mass := by
  simpa [sup_eq_left.mpr f.zero_le, p.readCost_zero] using p.readCost_sub_le V x f 0

end ColdPrice

/- Rules for the `Valid` semantic invariant. Only the maximum rule requires a
prime-power cyclic alphabet and matching characteristic. -/
class ReadKnowledge : Prop extends FiniteRead where
  /- Copies-and-constants rule. -/
  holds {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x : E → G} (C : Cell)
      (h : ∀ a ∈ C, V.center.Holds a x) :
      p.Valid V x C.profile

  const {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (c : G) (f : Profile) :
      p.Valid V (fun _ => c) f

  /- A read supplies knowledge on its profile in the new context. -/
  of_read {K : Type} [Field K] (p : ColdPrice K)
      {E G : Type} [AddCommGroup G] [Finite G]
      (V : View Plane E) (x : E → G)
      {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane) :
      p.Valid (V.read x s) (x ∘ Shares.base) (Profile.mask s)

  map {K : Type} [Field K] {p : ColdPrice K}
      {E G H : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
      {V : View Plane E} {x : E → G} {f : Profile}
      (hx : p.Valid V x f) (m : G →+ H) :
      p.Valid V (m ∘ x) f

  add {K : Type} [Field K] {p : ColdPrice K}
      {E G : Type} [AddCommGroup G] [Finite G]
      {V : View Plane E} {x y : E → G} {f : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y f) :
      p.Valid V (x + y) f

  /- Biadditive rule, with a resulting profile dominating infimal
  convolution by an explicit witness. -/
  biadd {K : Type} [Field K] {p : ColdPrice K}
      {E G H I : Type} [AddCommGroup G] [Finite G]
      [AddCommGroup H] [Finite H] [AddCommGroup I] [Finite I]
      {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
      (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ I) :
      ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
        ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P

  sup {K : Type} [Field K] {p : ColdPrice K}
      {q n : ℕ} [Fact q.Prime] [CharP K q] {E : Type}
      {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
      (hf : p.Valid V x f) (hg : p.Valid V x g) :
      p.Valid V x (f ⊔ g)

namespace ColdPrice.Valid

export ReadKnowledge (holds const of_read map add biadd sup)

variable {K E G : Type} [Field K] {p : ColdPrice K}
variable [AddCommGroup G] [Finite G]
variable {V : View Plane E} {x y : E → G} {f g : Profile}

theorem eq_zero [Finite E] [Nonempty E] (hx : p.Valid V x f) : p.readCost V x f = 0 :=
  hx V id le_sup_left

/- Knowledge passes to any extension. -/
theorem pull {D : Type} {W : View Plane D} {j : D → E}
    (hx : p.Valid V x f) (hj : V.comap j ≤ W.center) :
    p.Valid W (x ∘ j) f := by
  intro _ _ _ U i hi
  exact hx U (j ∘ i) fun _ _ _ h => hj ⟨hi h, fun hs => congrArg i (h.2 hs)⟩

theorem read {ι H : Type} [Finite ι] [AddCommGroup H] (hx : p.Valid V x f)
    (y : E → H) (t : ι → Finset Plane) :
    p.Valid (V.read y t) (x ∘ Shares.base) f :=
  hx.pull ((V.comap_le_read y t).trans le_sup_left)

theorem mono [FiniteRead] (hx : p.Valid V x g) (h : f ≤ g) :
    p.Valid V x f := by
  intro _ _ _ W j hj
  exact le_antisymm ((p.readCost_mono W _ h).trans (hx W j hj).le) (p.readCost_nonneg ..)

variable [ReadKnowledge]

theorem neg (hx : p.Valid V x f) : p.Valid V (-x) f :=
  hx.map (-AddMonoidHom.id G)

theorem sub (hx : p.Valid V x f) (hy : p.Valid V y f) : p.Valid V (x - y) f :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

end ColdPrice.Valid

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Representation.lean -/
section

/- # Representing profiles by masks

Every profile (nonnegative homogeneous PL function) has a finite mask
representation as in the definition of a finite read. Rather than the
cone-wise Lipschitz argument we use the convex decomposition theory in
`Pressure.PL`, as our definition of PL directly generates by lattice
operations from affine functions.

We also give calculus with the profile mass and mask constructions. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise

section mass
variable (f g : Profile)

lemma integrable : Integrable f angular := Continuous.integrable_angular f.continuous

theorem mass_mono : Monotone mass :=
  fun f g => integral_mono f.integrable g.integrable

theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero ▸ mass_mono f.zero_le

theorem mass_add : (f + g).mass = f.mass + g.mass :=
  integral_add f.integrable g.integrable

theorem mass_sup_add_mass_inf :
    (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, ← mass_add]
  congr 1
  refine Profile.ext fun _ => ?_
  exact max_add_min ..

theorem mass_scale {a : ℝ} (ha : 0 ≤ a) : (f.scale a).mass = a * f.mass := by
  simp_rw [mass, scale_apply _ ha]
  exact integral_const_mul ..

end mass

section span

theorem span_union (s t : Finset Plane) : span (s ∪ t) = span s ⊔ span t := by
  rw [span, Cell.hull_union, Cell.profile_sup]
  rfl

@[simp]
theorem span_insert_zero (s : Finset Plane) : span (insert 0 s) = span s := by
  rw [span, Cell.hull_insert, Cell.seg_zero, sup_eq_right.mpr (Cell.zero_le _)]
  rfl

theorem span_add {s t : Finset Plane} (hs : 0 ∈ s) (ht : 0 ∈ t) :
    span (s + t) = span s + span t := by
  rw [span, Cell.hull_add s t hs ht, Cell.profile_add]
  rfl

theorem span_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    span (s.image (a • ·)) = (span s).scale a := by
  rw [span, Cell.hull_image_smul, Cell.profile_smul _ ha]
  rfl

end span

section masks
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
variable (s : ι → Finset Plane) (t : κ → Finset Plane)

theorem mask_sumElim :
    mask (Sum.elim s t) = mask s ⊓ mask t := by
  apply eq_of_forall_le_iff
  intro
  simp [le_mask]

theorem mask_comp (i : κ → ι) (hi : Function.Surjective i) :
    mask (s ∘ i) = mask s := by
  apply eq_of_forall_le_iff
  intro
  rw [le_mask, le_mask]
  symm
  exact hi.forall

theorem mask_transform_apply (u : ι → Finset Plane) (p : Plane)
    (F : ℝ → ℝ) (hF : Monotone F) (hu : ∀ i, span (u i) p = F (span (s i) p)) :
    mask u p = F (mask s p) := by
  obtain ⟨j, hj⟩ := exists_mask_eq s p
  refine le_antisymm ((mask_le _ j p).trans ?_) ((le_mask_apply _).mpr fun i => ?_)
  · simp [hu, hj]
  · rw [hu]
    exact hF (mask_le s i p)

theorem mask_union_span (x : Finset Plane) :
    mask (fun i => s i ∪ x) = mask s ⊔ span x := by
  refine Profile.ext fun p => ?_
  exact mask_transform_apply s _ p (max · (span x p))
    (fun _ _ h => max_le_max h le_rfl) (by simp [span_union])

theorem mask_union :
    mask (fun i : ι × κ => s i.1 ∪ t i.2) = mask s ⊔ mask t := by
  refine Profile.ext fun p => ?_
  obtain ⟨i, hi⟩ := exists_mask_eq s p
  obtain ⟨j, hj⟩ := exists_mask_eq t p
  refine le_antisymm ((mask_le _ (i, j) p).trans ?_) ((le_mask_apply _).mpr fun k => ?_)
  · simp [span_union, hi, hj]
  · rw [span_union]
    exact max_le_max (mask_le s k.1 p) (mask_le t k.2 p)

theorem mask_image_smul {a : ℝ} (ha : 0 ≤ a) :
    mask (fun i => (s i).image (a • ·)) = (mask s).scale a := by
  refine Profile.ext fun p => ?_
  rw [scale_apply _ ha]
  exact mask_transform_apply s _ p (a * ·) (fun _ _ h => mul_le_mul_of_nonneg_left h ha)
    (by simp [span_image_smul _ ha, scale_apply _ ha])

end masks

/- Every profile can be implemented by a finite, nonempty mask family. -/
theorem exists_mask (f : Profile) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → Finset Plane), mask s = f := by
  obtain ⟨t, ht, eq⟩ := f.homog.exists_cell_inf' f.nonneg
  have : Nonempty t := ht.coe_sort
  refine ⟨t, inferInstance, inferInstance, fun K => K.1.vertices, eq_of_forall_le_iff ?_⟩
  intro g
  rw [le_mask]
  simp_rw [span_vertices]
  change (∀ K : t, g.toPL ≤ K.1.support) ↔ g.toPL ≤ f.toPL
  rw [eq]
  simp

/- Common-addition convexification used in the lower baseline bound:
by adding a support, the profile becomes a support too. -/
theorem exists_add_span (f : Profile) :
    ∃ s t : Finset Plane, f + span s = span t := by
  obtain ⟨K, hf⟩ := f.homog.exists_cvx_add_cell
  change (f + K.profile).toPL.Cvx at hf
  obtain ⟨L, eq⟩ := hf.exists_cell (homog _) (nonneg _)
  refine ⟨K.vertices, L.vertices, ?_⟩
  rw [span_vertices, span_vertices]
  exact toPL_injective eq.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Profile

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Geometry/Width.lean -/
section

/- # Width of cells

Express the Gaussian width as the angular integral of support.
It is thus intrinsic, independent of the finite generating set,
and inherits support's positivity, additivity, and homogeneity. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Real Classical RealInnerProductSpace

variable (K L : Cell)

/- Angular formula with angular measure normalized as half arc length. -/
lemma width_eq_angular : K.width = ∫ P, K.support P ∂angular := by
  rw [width, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular K.vertices_nonempty]
  simp_rw [support_eq]

/- Gaussian width is independent of finite generating set. -/
lemma width_of_convexHull (s : Finset Plane) (h : convexHull ℝ (s : Set Plane) = K) :
    K.width = Flat.width s := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ), h]
    exact K.nonempty
  rw [width_eq_angular, OAI.NumberTheory.ExtendedRiemannHypothesis.width_eq_angular hs]
  simp_rw [support_of_convexHull _ s hs h]

lemma width_hull (s : Finset Plane) : (hull s).width = Flat.width (insert 0 s) :=
  width_of_convexHull _ _ (by rw [coe_hull, Finset.coe_insert])

lemma width_hull_of_zero_mem {s : Finset Plane} (hs : 0 ∈ s) :
    (hull s).width = Flat.width s := by
  rw [width_hull, Finset.insert_eq_of_mem hs]

lemma integrable_support : Integrable K.support angular :=
  Continuous.integrable_angular K.support.continuous

@[simp] lemma width_zero : width 0 = 0 := by simp [width_eq_angular]

lemma width_mono : Monotone width := by
  intro K L h
  simp only [width_eq_angular]
  exact integral_mono K.integrable_support L.integrable_support (support_mono h)

lemma width_nonneg : 0 ≤ K.width := width_zero ▸ width_mono K.zero_le

@[simp] lemma width_add : (K + L).width = K.width + L.width := by
  simp only [width_eq_angular, support_add, PL.add_apply]
  exact integral_add K.integrable_support L.integrable_support

lemma width_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).width = a * K.width := by
  simp only [width_eq_angular, support_smul _ ha, PL.smul_apply, integral_const_mul]

lemma width_sup_le : (K ⊔ L).width ≤ K.width + L.width := by
  rw [← width_add]
  exact width_mono (sup_le (le_add_of_nonneg_right L.zero_le) (le_add_of_nonneg_left K.zero_le))

@[simp] lemma width_seg (x : Plane) : (seg x).width = ‖x‖ := by
  simp only [width_eq_angular, support_seg]
  exact integral_posPart_inner_angular x

lemma radius_le_width : K.radius ≤ K.width :=
  K.radius_le.mpr fun x hx => by
    rw [← width_seg]
    exact width_mono (seg_le.mpr hx)

lemma width_le : K.width ≤ π * K.radius := by
  rw [width_eq_angular]
  calc
    _ ≤ ∫ _P : Plane, K.radius ∂angular := by
      refine integral_mono_ae K.integrable_support (integrable_const _) ?_
      filter_upwards [ae_norm_angular] with P hP
      simpa [hP] using K.support_le_radius P
    _ = _ := by simp [angular_real_univ]

lemma width_sup_sub :
    (K ⊔ L).width - K.width = ∫ P, max (L.support P - K.support P) 0 ∂angular := by
  rw [width_eq_angular, width_eq_angular,
    ← integral_sub (integrable_support _) K.integrable_support]
  congr 1
  funext P
  rw [support_sup, PL.sup_apply, ← max_sub_sub_right, sub_self, max_comm]

/- Width increment on adjoining a point; this integral appears in the low cost
`B_low` of equation (r:normalized). -/
lemma width_sup_seg_sub (x : Plane) :
    (K ⊔ seg x).width - K.width = ∫ P, max (⟪x, P⟫ - K.support P) 0 ∂angular := by
  rw [width_sup_sub]
  congr 1
  funext P
  rw [support_seg, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr (K.support_nonneg_apply _))]

end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/CostComparison.lean -/
section

/- # Comparing read costs

A read of a known value is free even after the other reads. By swapping,
performing such a read doesn't change later read costs.

Also a read's cost is unchanged if the value is translated by a known
value (in the same alphabet). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence.Tensor

variable {K E G H : Type} [Field K] [Finite E] [Nonempty E]
variable [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]

section
variable [FiniteRead] {ι : Type} [Finite ι] [Nonempty ι]

/- Compared to doing the second read alone, total cost can't decrease. -/
lemma readCost_le_add_after (p : ColdPrice K) (V : View Plane E)
    (x : E → G) (s : ι → Finset Plane) (y : E → H) (g : Profile) :
    p.readCost V y g ≤
      p.readCost V x (Profile.mask s) + p.readCost (V.read x s) (y ∘ Shares.base) g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_swap]
  exact le_add_of_nonneg_right (p.readCost_nonneg ..)

/- Performing a valid read does not affect any subsequent read cost. -/
lemma Valid.readCost_after {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {s : ι → Finset Plane} (hx : p.Valid V x (Profile.mask s))
    (y : E → H) (g : Profile) :
    p.readCost (V.read x s) (y ∘ Shares.base) g = p.readCost V y g := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  simpa only [hx.eq_zero, (hx.read y t).eq_zero, add_zero, zero_add] using
    p.readCost_swap V x s y t

end

variable [ReadKnowledge] (p : ColdPrice K)
variable {V : View Plane E} {x y : E → G} {f : Profile}

private lemma readCost_le_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f ≤ p.readCost V y f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  refine (p.readCost_le_add_after V y s x _).trans (add_le_of_nonpos_right ?_)
  have hy := Valid.of_read p V y s
  have hxy : p.Valid (V.read y s)
      (x ∘ Shares.base - y ∘ Shares.base) (Profile.mask s) := h.read y s
  have hx := hxy.add hy
  rw [sub_add_cancel] at hx
  exact hx.eq_zero.le

/- A known translation preserves read cost. -/
theorem readCost_eq_of_sub_valid (h : p.Valid V (x - y) f) :
    p.readCost V x f = p.readCost V y f :=
  le_antisymm (p.readCost_le_of_sub_valid h)
    (p.readCost_le_of_sub_valid (neg_sub x y ▸ h.neg))

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Soundness.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable [ReadKnowledge] {E : Type} {V : View Plane E}
  {q : ℕ} [Fact (Nat.Prime q)] {K : Type} [Field K] [CharP K q]
  {G : Type} [AddCommGroup G] [fG : Finite G]
  {x : E → G} {f : Plane → ℝ}

/- If `x` is nonzero, we are really justified up to
a genuine profile dominating the claimed one. -/
theorem valid_majorant (hx : V.Knows q x f) (J : ColdPrice K) :
    x = 0 ∨ ∃ g : Profile, J.Valid V x g ∧ ∀ P, f P ≤ g P := by
  induction hx generalizing fG with
  | zero => exact .inl rfl
  | of_holds s hx hf =>
    have h := HoldsOn.convexHull (HoldsOn.insert_zero (S := ↑s) hx)
    refine .inr ⟨Profile.span s, ReadKnowledge.holds J (Cell.hull s) h, fun P => ?_⟩
    rcases hf P with h | ⟨a, ha, h⟩
    · exact h.trans ((Profile.span s).apply_nonneg P)
    · exact h.trans ((Cell.hull s).inner_le_support (Cell.mem_hull ha) P)
  | weaken_homogeneous _ hg ih =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    refine .inr ⟨f, hf, fun P => ?_⟩
    rcases hg P with h | ⟨t, ht, h⟩
    · exact h.trans (f.apply_nonneg P)
    · rw [← mul_le_mul_iff_right₀ ht, ← f.apply_smul ht.le]
      exact h.trans (d _)
  | add _ _ ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · rw [zero_add]
      exact ig
    rcases ig with rfl | ⟨g, hg, e⟩
    · rw [add_zero]
      exact .inr ⟨f, hf, d⟩
    exact .inr ⟨f ⊓ g, ReadKnowledge.add (hf.mono inf_le_left) (hg.mono inf_le_right),
      fun P => le_min (d P) (e P)⟩
  | neg _ ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl neg_zero
    exact .inr ⟨f, hf.neg, d⟩
  | map _ u ih =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (funext fun _ => map_zero u)
    exact .inr ⟨f, hf.map u, d⟩
  | bilinear _ _ u hh ih ig =>
    rcases ih with rfl | ⟨f, hf, d⟩
    · exact .inl (by ext; simp)
    rcases ig with rfl | ⟨g, hg, e⟩
    · exact .inl (by ext; simp)
    obtain ⟨k, hk, hk'⟩ := hf.biadd hg u
    refine .inr ⟨k, hk, fun P => ?_⟩
    obtain ⟨Q, R, rfl, h⟩ := hk' P
    exact (hh Q R).trans ((add_le_add (d Q) (e R)).trans h)
  | sup _ _ ih ig =>
    rcases ih with h | ⟨f, hf, d⟩
    · exact .inl h
    rcases ig with h | ⟨g, hg, e⟩
    · exact .inl h
    exact .inr ⟨f ⊔ g, hf.sup hg, fun P => max_le_max (d P) (e P)⟩

/- Soundness of free knowledge on a genuine profile.

If you only know on a larger profile, use `(hx.weaken ...).valid J`. -/
theorem valid {g : Profile} (hx : V.Knows q x g) (J : ColdPrice K) :
    J.Valid V x g := by
  rcases hx.valid_majorant J with rfl | ⟨f, hf, d⟩
  · exact ReadKnowledge.const J V 0 _
  exact hf.mono d

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/FreshCost.lean -/
section

/- # Exact identities for fresh reads

A read received by a fresh label gives independent diagonals. So:

* Baseline plus normalized fresh cost equals an explicit sum (total diagonal value).
* Reading `t` in the context `fresh + read s` (same value) costs exactly
  the fresh cost of `t` minus that of `s ++ t`.

For the second identity, the raw final tensor is precisely the baseline tensor
of the concatenated mask, after negating the second tuple of shares. This will
serve both in proving the baseline formula itself and in the knowledge maximum rule. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/- ## Single share = copies -/

lemma Shares.part_unit {E G : Type} [AddCommGroup G]
    {x : E → G} (a : Shares Unit x) (i : Unit) :
    a.part i = x a.base := by
  cases i
  simpa [finsum_eq_sum_of_fintype] using a.sum_part

lemma View.center_read_single {E G : Type} [AddCommGroup G]
    (V : View Plane E) (x : E → G) (s : Finset Plane) :
    (V.read x (fun _ : Unit => s)).center =
      ((V ⊔ View.copies s x).comap Shares.base).center := by
  apply View.center_ext
  intro t ht a b
  simp [ht, Shares.part_unit]

namespace Price

variable {K E G : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
variable [Finite E] [AddCommGroup G] [Finite G]

lemma center_read_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.center (V.read x (fun _ : Unit => s)) = p.center (V ⊔ View.copies s x) :=
  p.center_congr _ Shares.base_surjective (V.center_read_single x s).symm

lemma baseline_single (G : Type) [AddCommGroup G] [Finite G] (s : Finset Plane) :
    p.baseline G (fun _ : Unit => s) = 0 := by
  rw [baseline, center_read_single]
  rw [bot_sup_eq, show View.copies s (fun _ : Unit => (0 : G)) = ⊥ from
      View.ext fun _ _ _ => by simp, p.center_bot]

lemma maskCost_single (V : View Plane E) (x : E → G) (s : Finset Plane) :
    p.maskCost V x (fun _ : Unit => s) = p.center (V ⊔ View.copies s x) - p.center V := by
  rw [maskCost, center_read_single, baseline_single, sub_zero]

end Price

/- ## Values -/

namespace Read

open Profile

/- Monetary value of a profile with alphabet `G`. -/
def value (G : Type) (f : Profile) : ℝ := Real.log (Nat.card G) * f.mass

lemma value_add (G : Type) (f g : Profile) :
    value G (f + g) = value G f + value G g := by
  simp [value, mass_add, mul_add]

lemma value_modular (G : Type) (f g : Profile) :
    value G (f ⊔ g) + value G (f ⊓ g) = value G f + value G g := by
  simp [value, ← mul_add, mass_sup_add_mass_inf]

lemma value_span (G : Type) (s : Finset Plane) :
    value G (span s) = (Cell.hull s).width * Real.log (Nat.card G) := by
  rw [mul_comm, Cell.width_eq_angular]
  rfl

variable {ι κ : Type}

/- Sum of the diagonal values in the mask. -/
def total (G : Type) (s : ι → Finset Plane) : ℝ := ∑ᶠ i, value G (span (s i))

lemma total_sumElim [Finite ι] [Finite κ]
    (G : Type) (s : ι → Finset Plane) (t : κ → Finset Plane) :
    total G (Sum.elim s t) = total G s + total G t := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [total, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

end Read

/- ## Concatenation trick -/

section

variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]

/- Two tuples with common sum → zero-sum tuple. -/
private def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]

private lemma concat_surjective :
    Function.Surjective (concat (ι := ι) (κ := κ) (G := G)) := by
  intro b
  let u (i : ι) := b.part (.inl i)
  let v (j : κ) := b.part (.inr j)
  have eq : (∑ᶠ i, u i) + (∑ᶠ j, v j) = 0 := by
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using b.sum_part
  refine ⟨⟨⟨_, u, rfl⟩, fun j => -v j, ?_⟩, Shares.ext (Subsingleton.elim ..) ?_⟩
  · exact (finsum_neg_distrib v).trans (eq_neg_of_add_eq_zero_left eq).symm
  · funext i
    cases i <;> simp [concat, u, v]

end

namespace ColdPrice

open Read Profile

variable {K : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {ι κ : Type} [Finite ι] [Finite κ]

private lemma center_read_read_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.center ((View.read ⊥ (id : G → G) s).read Shares.base t) =
      p.baseline G (Sum.elim s t) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  unfold Price.baseline
  apply p.center_congr concat concat_surjective
  apply View.center_ext
  intro r hr a b
  simp [hr, concat]

/- ## Fresh reads -/

/- Normalized cost of reading a fresh label: `G` held only at the origin. -/
def freshCost (s : ι → Finset Plane) : ℝ := p.maskCost ⊥ (id : G → G) s

omit [AddCommGroup G] in
lemma center_copies_value (s : Finset Plane) :
    p.center (View.copies s (id : G → G)) = value G (span s) := by
  rw [p.center_copies, value_span, Cell.width_hull]

private lemma center_read_fresh (s : ι → Finset Plane) :
    p.center (View.read ⊥ (id : G → G) s) = total G s := by
  cases nonempty_fintype ι
  calc
    _ = p.center (View.pi fun i => View.copies (s i) (id : G → G)) := by
      refine p.center_congr Shares.part (fun x => ⟨⟨_, x, rfl⟩, rfl⟩) ?_
      exact View.center_ext fun r hr a b => by simp [hr]
    _ = _ := by simp only [p.center_pi, center_copies_value, total, finsum_eq_sum_of_fintype]

lemma freshCost_eq (s : ι → Finset Plane) :
    p.freshCost G s = total G s - p.baseline G s := by
  rw [freshCost, Price.maskCost, center_read_fresh, p.center_bot, sub_zero]

lemma freshCost_single (s : Finset Plane) :
    p.freshCost G (fun _ : Unit => s) = value G (span s) := by
  rw [freshCost, p.maskCost_single, bot_sup_eq, center_copies_value, p.center_bot, sub_zero]

lemma maskCost_fresh (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.read ⊥ (id : G → G) s) Shares.base t =
      p.freshCost G t - p.freshCost G (Sum.elim s t) := by
  rw [Price.maskCost, center_read_read_fresh, center_read_fresh,
      freshCost_eq, freshCost_eq, total_sumElim]
  abel

/- A diagonal is the same as a fresh single-share read. -/
lemma maskCost_copies (x : Finset Plane) (t : κ → Finset Plane) :
    p.maskCost (View.copies x (id : G → G)) id t =
      p.freshCost G t - p.freshCost G (Sum.elim (fun _ : Unit => x) t) := by
  rw [← maskCost_fresh,
      ← p.maskCost_center (View.read ..), View.center_read_single, bot_sup_eq,
      p.maskCost_center]
  exact (p.maskCost_comap _ _ t _ Shares.base_surjective).symm

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Baseline.lean -/
section

/- # Fresh cost equals profile value

This is the baseline formula (`t:baseline`), in terms of the complementary
quantity `F(s)` = fresh cost of a mask `s`. The value `v` is profile mass times
log alphabet size.

We use both inequalities in a single length induction. Take a list `x :: t`
and write `X` and `T` for the profiles of its head and tail. Translating by
the concatenation identity, the target is
`C(x,t) = v(X ∨ T) − v(X)`
for the normalized cost `C` of reading on the diagonal at `x` via mask `t`.

* To bound `C` above, adjoin `x` to every share location of `t`.
* For the other direction, if `T` itself is the support of some cell, one can
  compare to just reading the single share on that cell! This avoids
  the chain of replacements in the manuscript.
* To reduce to that convex case we retain the manuscript's common-addition
  argument. This is where subadditivity in site placement matters.

The upper bound on `C` corresponds to the lower bound on `F`, upper bound
on baseline. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile Read
open scoped Pointwise

variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]

/- ## Grouping monotonicity -/

lemma View.Shared.group {G : Type} [AddCommGroup G]
    {V : View Plane E} {x : E → G} {s : ι → Finset Plane} {t : κ → Finset Plane}
    (ht : V.Shared x t) (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    V.Shared x s := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨u, hsum, hu⟩ := ht
  choose k hk using h
  replace hk : ∀ j, V.center.HoldsOn (s (k j)) (u j) := fun j =>
    (View.holdsOn_hull_iff.mpr (hu j)).subset fun _ ha =>
      span_le_span.mp (hk j) (Cell.mem_hull ha)
  refine ⟨fun i e => ∑ j : {j // k j = i}, u j e, ?_, fun i => ?_⟩
  · intro e
    simpa only [finsum_eq_sum_of_fintype] using
      (Fintype.sum_fiberwise k (fun j => u j e)).trans
        (by simpa [finsum_eq_sum_of_fintype] using hsum e)
  · have holds (j : {j // k j = i}) : V.center.HoldsOn (s i) (u j) := by
      simpa only [j.property] using hk j
    exact (View.HoldsOn.pi holds).map (fun f => ∑ j, f j)

namespace ColdPrice

variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]

section
variable {G : Type} [AddCommGroup G] [Finite G] [Finite E] [Nonempty E]
variable (V : View Plane E) (x : E → G)

/- Grouping shares and decreasing cells cannot increase normalized cost. -/
lemma maskCost_group {s : ι → Finset Plane} {t : κ → Finset Plane}
    (h : ∀ j, ∃ i, span (s i) ≤ span (t j)) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  have e := p.maskCost_swap V x s x t
  rw [p.maskCost_eq_zero ((V.shared_read x t).group h), add_zero] at e
  rw [← e]
  exact le_add_of_nonneg_right (p.maskCost_nonneg ..)

lemma maskCost_comp (s : ι → Finset Plane) (f : κ → ι) (hf : Function.Surjective f) :
    p.maskCost V x (s ∘ f) = p.maskCost V x s := by
  refine le_antisymm (p.maskCost_group _ _ ?_) (p.maskCost_group _ _ fun j => ⟨f j, le_rfl⟩)
  intro i
  obtain ⟨j, rfl⟩ := hf i
  exact ⟨j, le_rfl⟩

end

variable (G : Type) [AddCommGroup G] [Finite G]

private lemma freshCost_eq_of_min (s : ι → Finset Plane) (i : ι)
    (h : ∀ j, span (s i) ≤ span (s j)) :
    p.freshCost G s = value G (span (s i)) := by
  rw [← p.freshCost_single]
  exact le_antisymm (p.maskCost_group _ _ fun _ => ⟨i, le_rfl⟩)
    (p.maskCost_group _ _ fun j => ⟨(), h j⟩)

/- ## Minkowski addition -/

private def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z

private lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]

private lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  refine Profile.ext fun a => ?_
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])

omit [Nonempty ι] in
private lemma baseline_shift_le (s : ι → Finset Plane) (z : Finset Plane) :
    p.baseline G (shift z ∘ s) ≤
      p.baseline G s + p.baseline G (fun _ : ι => z) := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  -- Place shares at pairs, then move by addition (or first/second projection).
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : G))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      p.baseline G t = p.center (V.map f) := by
    apply p.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  rw [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move (fun x => x.1 + x.2) _ (by simp [pairs, Finset.image_add_product, shift])]
  exact p.center_map_add_le V Prod.fst Prod.snd

private lemma freshCost_shift_ge (s : ι → Finset Plane) (z : Finset Plane) :
    p.freshCost G s + value G (span z) ≤ p.freshCost G (shift z ∘ s) := by
  cases nonempty_fintype ι
  let t : ι → Finset Plane := fun _ => z
  have totals : total G (shift z ∘ s) = total G s + total G t := by
    simp [total, t, span_shift, value_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have ez : p.freshCost G t = value G (span z) :=
    p.freshCost_eq_of_min G t (Classical.arbitrary ι) (fun _ => le_rfl)
  rw [← ez, freshCost_eq, freshCost_eq, freshCost_eq, totals, sub_add_sub_comm]
  exact sub_le_sub_left (p.baseline_shift_le G s z) _

/- ## Inductive step -/

private def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t

private lemma mask_cons (x : Finset Plane) (t : ι → Finset Plane) :
    mask (cons x t) = span x ⊓ mask t := by
  rw [cons, mask_sumElim, mask_const]

section
variable (ih : ∀ t : ι → Finset Plane, p.freshCost G t = value G (mask t))
include ih

private lemma le_freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    value G (mask (cons x t)) ≤ p.freshCost G (cons x t) := by
  let u (i : ι) := t i ∪ x
  -- The concatenation with the enlarged tail simplifies to its first cell.
  have he : p.freshCost G (cons x u) = value G (span x) := by
    refine p.freshCost_eq_of_min G (cons x u) (.inl ()) ?_
    rintro (_ | i)
    · exact le_rfl
    exact span_mono Finset.subset_union_right
  -- This inequality is just C(x,t) ≤ C(x,u).
  have h : value G (mask t) - p.freshCost G (cons x t) ≤
      value G (span x ⊔ mask t) - value G (span x) := by
    rw [sup_comm, ← mask_union_span, ← ih t, ← ih u, ← he,
      cons, cons, ← maskCost_copies, ← maskCost_copies]
    exact p.maskCost_group _ _ (fun i => ⟨i, span_mono Finset.subset_union_left⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons_le_convex (x : Finset Plane) (t : ι → Finset Plane)
    (y : Finset Plane) (hy : mask t = span y) :
    p.freshCost G (cons x t) ≤ value G (mask (cons x t)) := by
  -- When the tail profile is convex, C(x,y) ≤ C(x,t).
  have h : value G (span x ⊔ mask t) - value G (span x) ≤
      value G (mask t) - p.freshCost G (cons x t) := by
    rw [← ih, cons, ← maskCost_copies, hy, ← span_union,
      ← p.center_copies_value, ← p.center_copies_value, View.copies_union,
      ← p.maskCost_single]
    exact p.maskCost_group _ _ (fun i => ⟨(), hy ▸ mask_le t i⟩)
  rw [mask_cons]
  linarith only [h, value_modular G (span x) (mask t)]

private lemma freshCost_cons (x : Finset Plane) (t : ι → Finset Plane) :
    p.freshCost G (cons x t) = value G (mask (cons x t)) := by
  refine le_antisymm ?_ (p.le_freshCost_cons G ih x t)
  obtain ⟨z, y, eq⟩ := (mask t).exists_add_span
  -- Shift all cells to reach that convex case.
  apply (add_le_add_iff_right (value G (span z))).mp
  refine (p.freshCost_shift_ge G (cons x t) z).trans ?_
  have ec : shift z ∘ cons x t = cons (shift z x) (shift z ∘ t) := by
    funext i
    cases i <;> rfl
  rw [← value_add, ← mask_shift, ec]
  exact p.freshCost_cons_le_convex G ih _ _ y ((mask_shift t z).trans eq)

end

theorem freshCost_eq_value (s : ι → Finset Plane) :
    p.freshCost G s = value G (mask s) := by
  cases nonempty_fintype ι
  refine Fintype.induction_subsingleton_or_nontrivial
    (P := fun α _ => ∀ [Nonempty α] (s : α → Finset Plane),
      p.freshCost G s = value G (mask s))
    ι ?_ ?_ s
  · intro α _ _ _ t
    let i := Classical.arbitrary α
    rw [show t = fun _ => t i from funext fun _ => congrArg t (Subsingleton.elim ..),
      mask_const]
    exact p.freshCost_eq_of_min G _ i (fun _ => le_rfl)
  · intro α _ _ ih _ t
    classical
    -- Separate off one mask cell.
    let i := Classical.arbitrary α
    have : Nonempty {j // j ≠ i} :=
      (exists_ne i).elim fun j hj => ⟨⟨j, hj⟩⟩
    specialize ih {j // j ≠ i} (Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
    let f : Unit ⊕ {j // j ≠ i} → α := Sum.elim (fun _ => i) Subtype.val
    have hf : Function.Surjective f := by
      intro j
      by_cases hj : j = i
      · exact ⟨.inl (), hj.symm⟩
      · exact ⟨.inr ⟨j, hj⟩, rfl⟩
    have et : t ∘ f = cons (t i) (t ∘ Subtype.val) := by funext j; cases j <;> rfl
    rw [← mask_comp t f hf, freshCost, ← p.maskCost_comp _ _ t f hf, et]
    exact p.freshCost_cons G ih _ _

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Label/Reveal.lean -/
section

/- # Reveal from a region

Specialize `cost_reveal` to the plane with holdings, then
to centered contexts. We state bounds using the width of
the affected cell (rather than a particular finite site set). -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

open scoped Classical

variable {E K : Type} [Finite E] [Field K]

lemma center_copies_width {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (E : Type) [Finite E] (s : Finset Plane) :
    p.center (View.copies s (id : E → E)) = (Cell.hull s).width * Real.log (Nat.card E) := by
  rw [center_copies, Cell.width_hull]

variable (p : PlanePrice (trivAV K))

lemma cost_reveal_width {X : Type} [Finite X] [Nonempty X]
    (V : View Plane E) (T : E → K) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.HoldsOn U x) :
    p.cost (V ⊔ View.copies s x) T ≤
      p.cost V T + ↑(((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X)) := by
  have ha : V.HoldsOn (insert 0 U.vertices : Finset Plane) x := by
    refine hx.subset ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset U.zero_mem U.vertices_subset
  have h := p.cost_reveal (V ⊔ View.copies (insert 0 U.vertices) x) T x
    (insert 0 U.vertices) s (Finset.insert_nonempty ..)
    (fun _ hz => (View.has_copies hz x).mono le_sup_right)
  have hu : Cell.hull (U.vertices ∪ s) = U ⊔ Cell.hull s := by
    rw [Cell.hull_eq_sup, Finset.sup_union, ← Cell.hull_eq_sup, Cell.hull_vertices,
      ← Cell.hull_eq_sup]
  rw [p.cost_sup_copies T ha, Finset.insert_union,
    ← Cell.width_hull, hu, ← Cell.width_hull, Cell.hull_vertices] at h
  exact le_trans (p.cost_mono (sup_le_sup_right le_sup_left _) T) h

variable [Nonempty E]

lemma center_reveal_width {X : Type} [Finite X]
    (V : View Plane E) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.center.HoldsOn U x) :
    p.center (V ⊔ View.copies s x) ≤
      p.center V + ((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X) := by
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  rw [← WithBot.coe_le_coe, WithBot.coe_add, coe_center, coe_center, View.center_sup_left]
  exact p.cost_reveal_width V.center 1 x U s hx

lemma center_reveal_many {ι : Type*} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (V : View Plane E) (x : ∀ i, E → X i)
    (U : ι → Cell) (s : ι → Finset Plane) (hx : ∀ i, V.center.HoldsOn (U i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) ≤
      p.center V +
        ∑ i, ((U i ⊔ Cell.hull (s i)).width - (U i).width) * Real.log (Nat.card (X i)) := by
  rw [View.join_eq_sup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert, sup_comm (View.copies _ _), ← sup_assoc,
      Finset.sum_insert hi, add_comm _ (∑ _ ∈ _, _), ← add_assoc]
    exact (p.center_reveal_width _ (x i) (U i) (s i)
      ((hx i).mono (View.center_mono le_sup_left))).trans (add_le_add_left ih _)

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/CostBounds.lean -/
section

/- # Finite read theorem

This concludes the form of `t:read` used here. The main remaining step
is comparison: we use reveal bounds to control cost increments when
enlarging all the cells in a mask (with the width bill largely canceled
by the baseline). Together with grouping monotonicity—also allowing
arbitrary repetition of mask entries—this gives a sharp comparison
for any two masks. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Read Profile

namespace ColdPrice

variable {K E : Type} [Field K] (p : ColdPrice K)
variable (G : Type) [AddCommGroup G] [Finite G]
variable [Finite E] [Nonempty E]
variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

lemma baseline_formula (s : ι → Finset Plane) :
    p.baseline G s = total G s - value G (mask s) := by
  rw [← p.freshCost_eq_value, freshCost_eq, sub_sub_cancel]

variable {G}
variable (V : View Plane E) (x : E → G)

lemma enlarge {s t : ι → Finset Plane} (h : ∀ i, s i ⊆ t i) :
    p.maskCost V x t - p.maskCost V x s ≤ value G (mask t) - value G (mask s) := by
  have raw : p.center (V.read x t) - p.center (V.read x s) ≤ total G t - total G s := by
    cases nonempty_fintype ι
    let u (i : ι) (a : Shares ι x) := a.part i
    have hold (i : ι) : (V.read x s).center.HoldsOn (s i) (u i) :=
      fun _ hr => ((V.has_read_part x s i _ hr).center).holds
    have vw : V.read x t = V.read x s ⊔ View.join (fun i => View.copies (t i) (u i)) := by
      refine View.ext fun r a b => ?_
      constructor
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨ha, hb, fun i hr => hc i (h i hr)⟩, hc⟩
      · rintro ⟨⟨ha, hb, -⟩, hc⟩
        exact ⟨ha, hb, hc⟩
    rw [vw, sub_le_iff_le_add']
    have hu (i : ι) : Cell.hull (s i) ⊔ Cell.hull (t i) = Cell.hull (t i) :=
      sup_eq_right.mpr (span_le_span.mp (span_mono (h i)))
    simpa only [hu, sub_mul, total, finsum_eq_sum_of_fintype, value_span,
      Finset.sum_sub_distrib] using p.center_reveal_many _ u (fun i => Cell.hull (s i)) t
        (fun i => View.holdsOn_hull_iff.mpr (hold i))
  rw [Price.maskCost, Price.maskCost, baseline_formula, baseline_formula]
  linarith only [raw]

lemma compare_masks (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.maskCost V x s - p.maskCost V x t ≤ value G (mask s ⊔ mask t) - value G (mask t) := by
  let u (i : ι × κ) := s i.1 ∪ t i.2
  have hs : p.maskCost V x s ≤ p.maskCost V x u :=
    p.maskCost_group _ _ fun i => ⟨i.1, span_mono Finset.subset_union_left⟩
  have h := p.enlarge V x (s := t ∘ Prod.snd) (t := u)
    (fun _ => Finset.subset_union_right)
  rw [maskCost_comp _ _ _ _ _ Prod.snd_surjective, mask_comp _ _ Prod.snd_surjective,
    mask_union] at h
  exact (sub_le_sub_right hs _).trans h

lemma maskCost_le (s : ι → Finset Plane) (t : κ → Finset Plane)
    (h : mask s ≤ mask t) :
    p.maskCost V x s ≤ p.maskCost V x t := by
  apply sub_nonpos.mp
  simpa only [sup_eq_right.mpr h, sub_self] using p.compare_masks V x s t

lemma eval_mask (s : ι → Finset Plane) :
    p.readCost V x (mask s) = p.maskCost V x s := by
  have least : IsLeast {r | ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (t : κ → Finset Plane),
      mask t = mask s ∧ p.maskCost V x t = r} (p.maskCost V x s) := by
    refine ⟨⟨_, inferInstance, inferInstance, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, _, _, t, h, rfl⟩
    exact p.maskCost_le _ _ _ _ h.ge
  exact least.csInf_eq

end ColdPrice

open ColdPrice

theorem finiteRead : FiniteRead where
  baseline_eq p G _ _ ι _ _ s := by
    cases nonempty_fintype ι
    rw [baseline_formula, mul_sub]
    simp [total, value, finsum_eq_sum_of_fintype, Finset.mul_sum]
  readCost_mask p := fun V x => fun s => p.eval_mask V x s
  readCost_nonneg p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask]
    exact p.maskCost_nonneg ..
  readCost_zero p := fun V x => by
    have h := p.eval_mask V x (fun _ : Unit => ∅)
    rw [p.maskCost_single, View.copies_empty, sup_bot_eq, sub_self, mask_const, span_empty] at h
    exact h
  readCost_sub_le p := fun V x f g => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
    rw [eval_mask, eval_mask, mul_sub]
    exact p.compare_masks V x s t
  convexOn_readCost p := fun V x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    refine (p.convexOn_maskCost V x s).congr fun a ha => ?_
    rw [← mask_image_smul _ ha, eval_mask]
    rfl
  readCost_diag p G := fun s f => by
    obtain ⟨_, _, _, t, rfl⟩ := f.exists_mask
    rw [eval_mask, maskCost_copies, freshCost_eq_value, freshCost_eq_value,
      mask_sumElim, mask_const, inf_comm, mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (value_modular G (mask t) (span s)).symm
  readCost_prod_fst p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_fst V W x s
  readCost_prod_snd p := fun V W x f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    rw [eval_mask, eval_mask]
    exact p.maskCost_prod_snd V W x s
  readCost_swap p := fun V x s y t => by
    simp only [eval_mask]
    exact p.maskCost_swap V x s y t
  le_cost_read p := fun V T x => fun s => p.le_cost_read_aux V T x s

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/FreeCost.lean -/
section

/- # Knowledge theorem

Verification of the semantic invariant. Except for raising to a maximum,
the rules use that actual sharings suffice to verify knowledge. For a
maximum we compare against a free variable via the marginal cost bound in
positive characteristic. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile

variable {K E ι κ G H J : Type} [Field K] [Finite ι] [Finite κ]
variable [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]

local instance instFiniteRead :
    FiniteRead :=
  @finiteRead

/- ## Operations on sharings -/

def interMask (s : ι → Finset Plane) (t : κ → Finset Plane) (ij : ι × κ) :
    Finset Plane :=
  (Cell.hull (s ij.1) ⊓ Cell.hull (t ij.2)).vertices

lemma interMask_attained [Nonempty ι] [Nonempty κ]
    (s : ι → Finset Plane) (t : κ → Finset Plane) (P : Plane) :
    ∃ Q R, P = Q + R ∧ mask s Q + mask t R ≤ mask (interMask s t) P := by
  obtain ⟨⟨i, j⟩, eq⟩ := exists_mask_eq (interMask s t) P
  rw [eq, interMask, span_vertices, Cell.profile_apply, Cell.support_inf]
  obtain ⟨Q, R, eq, h⟩ :=
    (Cell.finiteConv_support (Cell.hull (s i)) (Cell.hull (t j))).attain P
  exact ⟨Q, R, eq.symm, (add_le_add (mask_le s i Q) (mask_le t j R)).trans h.ge⟩

namespace View.Shared

variable {V : View Plane E} {x : E → G}
variable {s : ι → Finset Plane} {t : κ → Finset Plane}

lemma map (hx : V.Shared x s) (m : G →+ H) : V.Shared (m ∘ x) s := by
  obtain ⟨u, hu, hold⟩ := hx
  refine ⟨fun i e => m (u i e), fun e => ?_, fun i => (hold i).map m⟩
  cases nonempty_fintype ι
  simp [← hu, finsum_eq_sum_of_fintype, map_sum]

lemma add {y : E → G} (hx : V.Shared x s) (hy : V.Shared y s) :
    V.Shared (x + y) s := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun i e => u i e + v i e, fun e => ?_, fun i => (hu' i).map₂ (hv' i) (· + ·)⟩
  cases nonempty_fintype ι
  simp [← hu, ← hv, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

lemma biadd {y : E → H} (hx : V.Shared x s) (hy : V.Shared y t) (m : G →+ H →+ J) :
    V.Shared (fun e => m (x e) (y e)) (interMask s t) := by
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  refine ⟨fun ij e => m (u ij.1 e) (v ij.2 e), fun e => ?_, ?_⟩
  · cases nonempty_fintype ι
    cases nonempty_fintype κ
    dsimp only
    rw [← hu, ← hv, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, Fintype.sum_prod_type, map_sum m,
      AddMonoidHom.finsetSum_apply]
    simp only [map_sum]
  · rintro ⟨i, j⟩ a ha
    have ha' := (Cell.hull (s i) ⊓ Cell.hull (t j)).vertices_subset ha
    obtain ⟨hi, hj⟩ := (Cell.mem_inf _ _).mp ha'
    exact (View.holdsOn_hull_iff.mpr (hu' i) a hi).map₂
      (View.holdsOn_hull_iff.mpr (hv' j) a hj)
      (fun x' y' => m x' y')

end View.Shared

/- ## Validity from actual sharings -/

namespace ColdPrice

variable [Finite G] [Finite H] [Finite J] [Nonempty ι] [Nonempty κ]

lemma valid_of_shared (p : ColdPrice K) {V : View Plane E} {x : E → G}
    {s : ι → Finset Plane} (hx : V.Shared x s) :
    p.Valid V x (mask s) := by
  intro _ _ _ W j hj
  rw [readCost_mask]
  exact p.maskCost_eq_zero (hx.pull hj)

/- To transfer a rule from actual sharings to knowledge, first read both inputs. -/
lemma valid_transfer {p : ColdPrice K} {V : View Plane E}
    {x : E → G} {y : E → H} {z : E → J}
    {s : ι → Finset Plane} {t : κ → Finset Plane} {f : Profile}
    (hx : p.Valid V x (mask s)) (hy : p.Valid V y (mask t))
    (h : ∀ {D : Type} (W : View Plane D) (j : D → E),
      W.Shared (x ∘ j) s → W.Shared (y ∘ j) t → p.Valid W (z ∘ j) f) :
    p.Valid V z f := by
  intro _ _ _ W j hj
  -- Prior knowledge lets us first do both reads without affecting the bill.
  rw [← (hx.pull hj).readCost_after, ← ((hy.pull hj).read _ _).readCost_after]
  refine (h _ (j ∘ Shares.base ∘ Shares.base) ?_ ?_).eq_zero
  · exact (W.shared_read (x ∘ j) s).pull ((View.comap_le_read ..).trans le_sup_left)
  · exact View.shared_read ..

lemma valid_map {p : ColdPrice K} {V : View Plane E} {x : E → G} {f : Profile}
    (hx : p.Valid V x f) (m : G →+ H) :
    p.Valid V (m ∘ x) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hx fun _ _ sx _ => p.valid_of_shared (sx.map m)

lemma valid_add {p : ColdPrice K} {V : View Plane E} {x y : E → G} {f : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y f) :
    p.Valid V (x + y) f := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.add sy)

lemma valid_biadd {p : ColdPrice K} {V : View Plane E} {x : E → G} {y : E → H} {f g : Profile}
    (hx : p.Valid V x f) (hy : p.Valid V y g) (m : G →+ H →+ J) :
    ∃ h : Profile, p.Valid V (fun e => m (x e) (y e)) h ∧
      ∀ P : Plane, ∃ Q R, P = Q + R ∧ f Q + g R ≤ h P := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  refine ⟨_, ?_, interMask_attained s t⟩
  exact valid_transfer hx hy fun _ _ sx sy => p.valid_of_shared (sx.biadd sy m)

/- ## Raising to the maximum -/

open Read

lemma readCost_fresh (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (g : Profile) :
    p.readCost (View.read ⊥ (id : G → G) s) Shares.base g =
      value G (mask s ⊔ g) - value G (mask s) := by
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  rw [p.readCost_mask, maskCost_fresh, freshCost_eq_value, freshCost_eq_value, mask_sumElim]
  linarith only [value_modular G (mask s) (mask t)]

lemma fresh_third (p : ColdPrice K)
    (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) (t : κ → Finset Plane) :
    p.readCost ((View.read ⊥ (id : G → G) s).read Shares.base t)
      (Shares.base ∘ Shares.base) (mask s ⊔ mask t) = 0 := by
  -- In the fresh + s context, compare t then sup with sup then t.
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  let W := View.read ⊥ (id : G → G) s
  have ht : p.Valid (W.read Shares.base u) (Shares.base ∘ Shares.base) (mask t) :=
    (p.valid_of_shared (W.shared_read Shares.base u)).mono (hu.symm ▸ le_sup_right)
  have eq := p.readCost_swap W Shares.base t Shares.base u
  rw [ht.eq_zero, hu, p.readCost_fresh, p.readCost_fresh, sup_left_idem] at eq
  exact add_left_cancel eq

lemma valid_sup {p : ColdPrice K} {q n : ℕ} [Fact q.Prime] [CharP K q]
    {V : View Plane E} {x : E → ZMod (q ^ n)} {f g : Profile}
    (hf : p.Valid V x f) (hg : p.Valid V x g) :
    p.Valid V x (f ⊔ g) := by
  obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
  obtain ⟨_, _, _, t, rfl⟩ := g.exists_mask
  intro _ _ _ W j hj
  -- Again first do both reads; now the third read's cost can be controlled
  -- from above by the same increment starting fresh.
  rw [← (hf.pull hj).readCost_after, ← ((hg.pull hj).read _ _).readCost_after]
  refine le_antisymm ?_ (p.readCost_nonneg ..)
  obtain ⟨_, _, _, u, hu⟩ := (mask s ⊔ mask t).exists_mask
  rw [← p.fresh_third (ZMod (q ^ n)) s t, ← hu, p.readCost_mask, p.readCost_mask]
  exact Marginal.maskCost_marginal p.toPrice W (x ∘ j) s t u

end ColdPrice

open ColdPrice

theorem readKnowledge : ReadKnowledge where
  toFiniteRead := finiteRead
  holds p := fun C h => by
    rw [← span_vertices, ← mask_const (ι := Unit)]
    exact p.valid_of_shared (.single () (fun _ ha => h _ (C.vertices_subset ha)))
  const p := fun V c f => by
    obtain ⟨_, _, _, s, rfl⟩ := f.exists_mask
    exact p.valid_of_shared (.single (Classical.arbitrary _) (fun _ _ => View.holds_const ..))
  of_read p := fun V x => fun s => p.valid_of_shared (V.shared_read x s)
  map hx m := valid_map hx m
  add hx hy := valid_add hx hy
  biadd hx hy m := valid_biadd hx hy m
  sup hf hg := valid_sup hf hg

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Read/Polytope.lean -/
section

/- # Copies on a polytope give free knowledge -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {E : Type} {V : View Plane E} {q : ℕ} {G : Type} [AddCommGroup G] {x : E → G}

/- The polytope of available copies gives a profile for free reading. -/
theorem HoldsOn.knows {U : Cell} (hx : V.center.HoldsOn U x) :
    V.Knows q x U.support := by
  refine .of_holds U.vertices (fun _ ha => hx _ (U.vertices_subset ha)) fun P => .inr ?_
  rw [U.support_eq]
  exact (Finset.le_sup'_iff _).mp le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

end

end
