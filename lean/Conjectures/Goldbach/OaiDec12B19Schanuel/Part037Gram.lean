import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

/-- Gaussian call with volatility |σ| at strike s. -/
def gaussianCall (σ s : ℝ) : ℝ :=
  ∫ x : ℝ, max 0 (σ*x-s) ∂gaussianReal 0 1

/-- Switch between two quantum wires sharing a hub.
Slot order hub, first cloud, second cloud: a basis tells also
which branch is used (at each cloud). -/
def switchTensor (X : Type) : X × Option X × Option X → ℂ := fun z =>
  if z.2 = (some z.1, none) ∨ z.2 = (none, some z.1) then 1 else 0

/-- Place a wire switch: hub on the horizontal axis; physical
cloud coordinates t,u. -/
def switchLayout (X : Type) (side : Side) (h t u : ℝ) :
    Layout Plane (X × Option X × Option X) :=
  (Layout.atom (side.hub h) X).prod
    ((Layout.atom (wall t) _).prod (Layout.atom (wall u) _))

def switchScore {X : Type} (s : ℝ) : X × Option X × Option X → ℝ :=
  fun z => if z.2.2.isSome then -s else 0

def switchCost (v : Profile) (X : Type) (side : Side) (h t u s : ℝ) : ℝ :=
  fee v (switchLayout X side h t u) (switchTensor X) (switchScore s)

/-- MidpointBound tap for one-way shear:
a choice of inserting the identity or inserting one matrix unit
(from i to j). Slot order wire end ('hub'), wire start, tap. -/
def tap {X : Type} (i j : X) : X × X × Bool → ℂ :=
  fun z =>
    if z.2.2 then
      if z.2.1 = i ∧ z.1 = j then 1 else 0
    else
      if z.1 = z.2.1 then 1 else 0

/-- Placement along a horizontal segment, with tap off the midpoint.
Physical y-coordinates t (wire), u (tap). -/
def tapLayout (X : Type) (side : Side) (h t u : ℝ) :
    Layout Plane (X × X × Bool) :=
  (Layout.atom (loc (side.sign*h) t) X).prod
    ((Layout.atom (wall t) _).prod (Layout.atom (loc (side.sign*h/2) u) _))

def tapScore {X : Type} (penalty : ℝ) : X × X × Bool → ℝ :=
  fun z => if z.2.2 then -penalty else 0

/-- B7: Gaussian wire calls in cold prices. -/
def SwitchLimit : Prop :=
  ∀ {ι : Type} {l : Filter ι} {v : ι → Profile},
  (∀ i, (v i).Tight) → (∀ i, Conic (v i)) →
  ∀ (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (side : Side) {r t u : ι → ℝ} {c T U : ℝ} (s : ℝ),
    (∀ᶠ i in l, 0 < r i) →
    Tendsto r l (𝓝 0) →
    Tendsto (fun i => (r i)^2 * Real.log (Fintype.card (X i))) l (𝓝 c) →
    Tendsto t l (𝓝 T) →
    Tendsto u l (𝓝 U) →
    Tendsto (fun p : ι × ℝ =>
      switchCost (v p.1) (X p.1) side p.2 (r p.1 * t p.1) (r p.1 * u p.1) s -
      p.2 * Real.log (Fintype.card (X p.1)))
      (l.curry atTop)
      (𝓝 (gaussianCall ((U-T)*Real.sqrt c) s))

/-- F2: exemption for midpoint insertion on a ququart wire. -/
def MidpointBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {v : Profile}, v.Tight → Conic v →
  ∀ {X : Type} [Fintype X], Fintype.card X = 4 →
  ∀ {i j : X}, i ≠ j →
  ∀ (side : Side) (h t u a : ℝ), 0 < h → 0 ≤ a →
    fee v (tapLayout X side h t u) (tap i j) (tapScore (a * |t-u|)) ≤
      h * Real.log 4 + C * (t-u)^2 / h * Real.exp (-a/C)

lemma switchTensor_ne_zero (X : Type) [Nonempty X] : switchTensor X ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [switchTensor] using congrFun h (x, some x, none)

lemma tap_ne_zero {X : Type} (i j : X) : tap i j ≠ 0 := by
  intro h
  simpa [tap] using congrFun h (i,i,false)

lemma isScore_switchTensor (X : Type) (side : Side) (h t u s : ℝ) :
    IsScore (switchLayout X side h t u) (switchScore s) :=
  IsScore.of_at (a := wall u) (fun _ _ hh => congrArg (fun x : Option X => if x.isSome then -s else 0) (hh.2.2 rfl))

lemma isScore_tap (X : Type) (side : Side) (h t u p : ℝ) :
    IsScore (tapLayout X side h t u) (tapScore p) :=
  IsScore.of_at (a := loc (side.sign * h / 2) u)
    (fun _ _ hh => congrArg (fun x : Bool => if x then -p else 0) (hh.2.2 rfl))

section Gaussian

lemma gint_id : Integrable (fun x => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gint_call (σ s : ℝ) :
    Integrable (fun x => max 0 (σ*x-s)) (gaussianReal 0 1) :=
  (integrable_const _).sup ((gint_id.const_mul _).sub (integrable_const _))

lemma gaussianCall_nonneg (σ s : ℝ) : 0 ≤ gaussianCall σ s :=
  integral_nonneg (fun _ => le_max_left ..)

@[simp] lemma gaussianCall_neg (σ s : ℝ) :
    gaussianCall (-σ) s = gaussianCall σ s := by
  have h : ((gaussianReal 0 1)).map Neg.neg = (gaussianReal 0 1) := by rw [gaussianReal_map_neg, neg_zero]
  unfold gaussianCall
  conv_rhs => rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_neg, neg_mul]

@[simp] lemma gaussianCall_abs (σ s : ℝ) :
    gaussianCall |σ| s = gaussianCall σ s := by
  cases le_total σ 0 with
  | inl h => simp [abs_of_nonpos h]
  | inr h => simp [abs_of_nonneg h]

lemma gaussianCall_sym (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gaussianCall σ s = ∫ x : ℝ, (max 0 (|σ*x|-s))/2 ∂(gaussianReal 0 1) := by
  have e : gaussianCall σ s = (gaussianCall σ s + gaussianCall (-σ) s) / 2 := by rw [gaussianCall_neg]; ring
  rw [e]
  unfold gaussianCall
  rw [← integral_add (gint_call ..) (gint_call ..), ← integral_div]
  congr 1
  ext x
  rw [neg_mul]
  grind [abs_eq_max_neg]

private lemma int_call_right {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s => max 0 (a-s)) (Ioi 0) ∧
    ∫ s in Ioi 0, max 0 (a-s) = a^2 / 2 := by
  have hd : ∀ s ∈ Ioi (0 : ℝ) \ Ioc 0 a, max 0 (a-s) = 0 := by
    intro s hs
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc] at hs
    exact max_eq_left (by grind)
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.of_forall_sdiff_eq_zero
      ((show Continuous (fun s => max 0 (a-s)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) measurableSet_Ioi hd
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self hd]
    rw [setIntegral_congr_fun measurableSet_Ioc
      (show EqOn (fun s => max 0 (a-s)) (fun s => a-s) (Ioc 0 a)
        from fun _ hs => max_eq_right (sub_nonneg.mpr hs.2))]
    rw [← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const]
    · simp; ring
    · exact intervalIntegrable_const
    · exact continuous_id.intervalIntegrable ..

private lemma gaussianCall_both (σ : ℝ) :
    IntegrableOn (gaussianCall σ) (Ioi 0) ∧ ∫ s in Ioi 0, gaussianCall σ s = σ^2 / 4 := by
  let f := fun x s => max 0 (|σ*x|-s) / 2
  have ff (x) : ∫ s in Ioi 0, f x s = (σ^2 * x^2) / 4 := by
    unfold f
    rw [integral_div, (int_call_right (abs_nonneg _)).2, sq_abs]
    ring
  have fe : gaussianCall σ =ᵐ[volume.restrict (Ioi 0)] (fun s => ∫ x, f x s ∂(gaussianReal 0 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using gaussianCall_sym _ (le_of_lt hs)
  have hi : Integrable (Function.uncurry f) (((gaussianReal 0 1)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by unfold Function.uncurry f; fun_prop)).mpr
    refine ⟨ae_of_all _ (fun x => (int_call_right (abs_nonneg (σ*x))).1.integrable.div_const 2), ?_⟩
    have h (x s) : ‖f x s‖ = f x s := Real.norm_of_nonneg (div_nonneg (le_max_left ..) (by norm_num))
    simp_rw [Function.uncurry_apply_pair, h, ff]
    exact (((memLp_id_gaussianReal' 2 (by simp)).integrable_sq).const_mul _).div_const _
  refine ⟨hi.integral_prod_right.congr fe.symm, ?_⟩
  rw [integral_congr_ae fe, ← integral_integral_swap hi]
  simp_rw [ff]
  rw [integral_div, integral_const_mul]
  have gs : ∫ x : ℝ, x^2 ∂(gaussianReal 0 1) = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
      using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  rw [gs, mul_one]

lemma integrableOn_gaussianCall (σ : ℝ) : IntegrableOn (gaussianCall σ) (Ioi 0) :=
  (gaussianCall_both σ).1

lemma integral_gaussianCall (σ : ℝ) : ∫ s in Ioi 0, gaussianCall σ s = σ^2 / 4 :=
  (gaussianCall_both σ).2

lemma gaussianCall_le_exp (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    gaussianCall σ s ≤ |σ| * Real.exp (-s / |σ|) := by
  rw [← gaussianCall_abs]
  generalize hb : |σ| = b
  obtain rfl | hb' : b = 0 ∨ 0 < b := (hb ▸ abs_nonneg σ : 0 ≤ b).eq_or_lt.imp Eq.symm id
  · simp [gaussianCall,hs]
  let c := -s / b - 1
  have hm : ∫ x, Real.exp (1*x) ∂(gaussianReal 0 1) = Real.exp (1/2) := by
    change mgf id (gaussianReal 0 1) 1 = _
    rw [mgf_id_gaussianReal]
    simp
  calc
    _ ≤ ∫ x, b * Real.exp c * Real.exp (1*x) ∂(gaussianReal 0 1) := by
      apply integral_mono (gint_call ..) ((integrable_exp_mul_gaussianReal _).const_mul _)
      intro x
      dsimp only
      rw [one_mul, mul_assoc, ← Real.exp_add]
      refine max_le (by positivity) ?_
      convert mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c + x)) hb'.le using 1
      unfold c
      field_simp
      ring
    _ = b * Real.exp (c + 1/2) := by rw [integral_const_mul, hm, mul_assoc, Real.exp_add]
    _ ≤ _ := by gcongr; unfold c; linarith

end Gaussian

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.TensorProduct
section

/-!
# Tensor products and (direct) sums of scored tensors

* Multiplicativity on tensor products: `rate_pi`, `rate_mul`.
* QuasiAdditive-norm bound for sums: `rate_sum_sharp`.
* Sharp equality in case of direct sums: `rate_direct`.

All require additive scores (`IsScore`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Products -/

section Product
variable (v : Profile)
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {u : ∀ i, A i → ℝ}

lemma rate_pi (T : ∀ i, A i → ℂ) (h : ∀ i, IsScore (D i) (u i)) :
    rate v (Layout.pi D) (tpi T) (fun x => ∑ i, u i (x i)) =
      ∏ i, rate v (D i) (T i) (u i) := by
  refine le_antisymm ?_ (le_rate_pi ..)
  refine rate_le_of_tickets (Finset.prod_nonneg (fun i _ => rate_nonneg ..))
    (Σ i, Keys (D i)) fun n _ => ?_
  let e := Equiv.piComm (fun (_ : Fin n) (i : I) => A i)
  let w (q : ∀ i, Sector (D i) n) := tpi fun i => piece (q i) (T i)
  refine ⟨_, inferInstance, fun q x => w q (e x), ?_, ?_, ?_⟩
  · exact (bits_congr (Equiv.piCurry (fun _ _ => Fin (n+1))).symm).le
  · funext x
    rw [Finset.sum_apply]
    refine (Fintype.prod_sum (fun i (q : Sector (D i) n) => piece q (T i) (e x i))).symm.trans ?_
    apply Eq.trans (b := ∏ i, tpow (T i) n (e x i)) _ Finset.prod_comm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_apply]
    exact congrFun (sum_piece (D i) (T i) n) (e x i)
  · intro q
    refine ⟨∑ i, total (u i) n (sample (q i)), fun x hx => ?_, ?_⟩
    · unfold total
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl (fun i hi =>
        total_piece (h i) (Finset.prod_ne_zero_iff.mp hx i hi))).le
    · have he : ((Layout.pi D).pow n).Local (Layout.pi fun i => (D i).pow n) e :=
        fun _ _ _ hx i j => hx j i
      beta_reduce
      rw [v.equiv (T := w q) e he (fun _ => rfl)]
      unfold w
      rw [v.prod, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
        (fun i _ => piece_le v (h i) (q i) (T i))

end Product

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {L : Layout Plane X} {s : X → ℝ}

lemma rate_mul (v : Profile) {M : Layout Plane Y} {t : Y → ℝ} (T : X → ℂ) (U : Y → ℂ)
    (hs : IsScore L s) (ht : IsScore M t) :
    rate v (L.prod M) (tmul T U) (fun z => s z.1 + t z.2) =
      rate v L T s * rate v M U t := by
  -- As Flat.Profile.mul
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let w (i : Bool) : A i → ℂ := Bool.rec U T i
  let u (i : Bool) : A i → ℝ := Bool.rec t s i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have hu : ∀ i, IsScore (l i) (u i) := Bool.rec ht hs
  rw [← rate_equiv v e (M := Layout.pi l) (U := tpi w) (t := fun x => ∑ i, u i (x i)),
    rate_pi v w hu, Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
  · intro; rw [Fintype.sum_bool]; rfl

/-! ### Sums -/

variable {I : Type} [Fintype I] {v : Profile} {B : Finset Plane}

lemma rate_sum (hs : IsScore L s) (hL : L.supp ⊆ B) (T : I → X → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, rate v L (T i) s ≤ b) :
    rate v L (∑ i, T i) s ≤ b * 2 ^ (v.overhead B * bits I) := by
  apply sum_words hL T hb
  intro n f
  refine (rate_pi v (fun i => T (f i)) (fun _ => hs)).trans_le ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => rate_nonneg ..) (fun i _ => h (f i))

lemma rate_sum_exists [Nonempty I] (v : Profile) (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) :
    ∃ i, rate v L (∑ i, T i) s ≤ rate v L (T i) s * 2 ^ (v.overhead B * bits I) := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => rate v L (T j) s)
  exact ⟨i, rate_sum hs hL T (rate_nonneg ..) hi⟩

private lemma word_identity (v : Profile) (hs : IsScore L s)
    (T : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, rate v L (T i) s ^ p)^n =
      ∑ f : Fin n → I, rate v (L.pow n) (Profile.word T f) (total s n) ^ p := by
  calc
    _ = ∏ _j : Fin n, ∑ i, rate v L (T i) s ^ p := by simp
    _ = _ := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Real.finsetProd_rpow _ _ (fun _ _ => rate_nonneg ..),
        ← rate_pi v (fun j => T (f j)) (fun _ => hs)]

open Filter Topology

/-- QuasiAdditive-norm sum bound. -/
theorem rate_sum_sharp (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B) :
    rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ ≤
      ∑ i, rate v L (T i) s ^ (v.overhead B)⁻¹ := by
  obtain ⟨a, ha, hb⟩ := rate_limit v L (∑ i, T i) s
  apply le_of_tendsto (ha.rpow_const (.inr (inv_nonneg.mpr hd.le)))
  refine Eventually.of_forall fun k => ?_
  obtain ⟨hk,n,hn,M,c,hM,hc,he⟩ := hb k
  refine le_of_pow_le_pow_left₀ hn.ne'
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (rate_nonneg ..) _)) ?_
  rw [Real.rpow_pow_comm hk, he, Profile.pow_words, Finset.sum_mul,
    Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le, word_identity v hs]
  apply le_trans (mul_le_mul_of_nonneg_right
    (v.sum_le ((L.supp_pow n).trans hL) _ hd) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
    (mask_le_rate _ _ _ _ hM hc) (inv_nonneg.mpr hd.le)

/-- Bound per sector in a direct sum: the power-sum of rates of the
summands masked to a single score can be paid by the rate of the sum. -/
private lemma block_sector_bound (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T)
    (m : X → ℂ) (hm : L.Pure m) (c : ℝ) (hc : ∀ x, m x ≠ 0 → s x = c) :
    ∑ i, rate v L (T i * m) s ^ (v.overhead B)⁻¹ ≤
      rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ := by
  have hne : B.Nonempty := by
    by_contra hn
    exact hd.ne' (v.overhead_subsingleton (by simp [Finset.not_nonempty_iff_eq_empty.mp hn]))
  have hT' : Profile.Block B L (fun i => T i * m) := fun a ha i j x y e hx hy =>
    hT a ha i j x y e (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
    (mask_le_rate _ _ _ _ hm (fun x hx => (hc x hx).ge)) (inv_nonneg.mpr hd.le))
  rw [Finset.sum_mul, Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le,
    v.direct hT' hne hL hd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le]
  exact Real.rpow_le_rpow (rate_nonneg ..)
    (rate_le_of_bound v _ _ _ (fun x hx => (hc x (right_ne_zero_of_mul hx)).le))
    (inv_nonneg.mpr hd.le)

/-- Exact direct-sum formula for scored tensors.

As in Profile.Block, summands must have disjoint supports on each leg.
-/
theorem rate_direct (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T) :
    rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ =
      ∑ i, rate v L (T i) s ^ (v.overhead B)⁻¹ := by
  refine le_antisymm (rate_sum_sharp hs hL T hd) ?_
  apply Profile.le_of_slow (Keys L) (Real.rpow_nonneg (rate_nonneg ..) _) zero_le_one
  intro n
  rw [word_identity v hs, Real.rpow_pow_comm (rate_nonneg ..), ← rate_pow, Profile.pow_words]
  let W := Profile.word (n := n) T
  have hW : Profile.Block B (L.pow n) W := by
    intro a ha f g x y e hx hy
    exact funext fun j => hT a ha _ _ _ _ (e j)
      (Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ _))
  have hLn := (L.supp_pow n).trans hL
  calc
    _ ≤ ∑ f, ∑ q : Sector L n,
        rate v (L.pow n) (W f * mask ℂ q) (total s n) ^ (v.overhead B)⁻¹ := by
          refine Finset.sum_le_sum fun f _ => ?_
          simpa only [sum_mask] using!
            rate_sum_sharp (hs.pow n) hLn (fun q : Sector L n => W f * mask ℂ q) hd
    _ ≤ ∑ _ : Sector L n, rate v (L.pow n) (∑ f, W f) (total s n) ^ (v.overhead B)⁻¹ := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun q _ =>
            block_sector_bound hLn W hd hW _ (mask_pure ℂ q) _
              (fun _ hx => total_mask hs hx)
    _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (card_le_rpow_bits _) (Real.rpow_nonneg (rate_nonneg ..) _)

/-! ### Logarithmic versions -/

lemma fee_pi (v : Profile)
    {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {u : ∀ i, A i → ℝ}
    (h : ∀ i, IsScore (D i) (u i)) {T : ∀ i, A i → ℂ} (hne : ∀ i, T i ≠ 0) :
    fee v (Layout.pi D) (tpi T) (fun x => ∑ i, u i (x i)) =
      ∑ i, fee v (D i) (T i) (u i) := by
  rw [fee, rate_pi _ _ h]
  exact Real.log_prod (fun i _ => (rate_pos _ _ _ (hne i)).ne')

lemma fee_mul (v : Profile) {M : Layout Plane Y} {t : Y → ℝ}
    (hs : IsScore L s) (ht : IsScore M t)
    {T : X → ℂ} {U : Y → ℂ} (hT : T ≠ 0) (hU : U ≠ 0) :
    fee v (L.prod M) (tmul T U) (fun z => s z.1 + t z.2) =
      fee v L T s + fee v M U t := by
  rw [fee, rate_mul _ _ _ hs ht]
  exact Real.log_mul (rate_pos _ _ _ hT).ne' (rate_pos _ _ _ hU).ne'

lemma fee_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    fee v (L.pow n) (tpow T n) (total s n) = n * fee v L T s := by
  rw [fee, rate_pow, Real.log_pow, fee]

lemma fee_sum (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hne : (∑ i, T i) ≠ 0)
    {b : ℝ} (h : ∀ i, T i ≠ 0 → fee v L (T i) s ≤ b) :
    fee v L (∑ i, T i) s ≤ b + v.overhead B * Real.log (Fintype.card I) := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hne, Real.exp_add]
  have he : Real.exp (v.overhead B * Real.log (Fintype.card I)) =
      2 ^ (v.overhead B * bits I) := by
    rw [Real.rpow_def_of_pos (by norm_num), bits]
    congr 1
    rw [Nat.card_eq_fintype_card, Real.logb]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [he]
  refine rate_sum hs hL T (Real.exp_pos _).le (fun i => ?_)
  by_cases hi : T i = 0
  · rw [hi, rate_zero]; positivity
  rw [← exp_fee _ _ _ hi, Real.exp_le_exp]
  exact h i hi

lemma fee_add (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T U : X → ℂ} (hne : T + U ≠ 0) {b : ℝ}
    (hT : T ≠ 0 → fee v L T s ≤ b) (hU : U ≠ 0 → fee v L U s ≤ b) :
    fee v L (T + U) s ≤ b + v.overhead B * Real.log 2 := by
  simpa using fee_sum hs hL (fun i : Bool => cond i T U)
    (by simpa using hne) (v := v) (b := b) (Bool.rec hU hT)

lemma rate_div_fee (v : Profile) (L : Layout Plane X) {T : X → ℂ} (hT : T ≠ 0)
    (s) (d : ℝ) :
    rate v L T s ^ d⁻¹ = Real.exp (fee v L T s / d) := by
  rw [Real.rpow_def_of_pos (rate_pos _ _ _ hT), fee, div_eq_mul_inv]

lemma fee_sum_sharp (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T : I → X → ℂ} (hd : 0 < v.overhead B) (hne : (∑ i, T i) ≠ 0)
    {b : I → ℝ} (h : ∀ i, T i ≠ 0 → fee v L (T i) s ≤ b i) :
    fee v L (∑ i, T i) s ≤
      v.overhead B * Real.log (∑ i, Real.exp (b i / v.overhead B)) := by
  cases isEmpty_or_nonempty I
  · simp at hne
  rw [mul_comm, ← div_le_iff₀ hd, ← Real.exp_le_exp,
    Real.exp_log (by positivity), ← rate_div_fee _ _ hne]
  refine (rate_sum_sharp hs hL T hd).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : T i = 0
  · rw [hi, rate_zero, Real.zero_rpow (inv_pos.mpr hd).ne']; positivity
  rw [rate_div_fee _ _ hi, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (h i hi) hd.le

lemma fee_direct (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T : I → X → ℂ} (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T) (hne : ∀ i, T i ≠ 0) :
    fee v L (∑ i, T i) s =
      v.overhead B * Real.log (∑ i, Real.exp (fee v L (T i) s / v.overhead B)) := by
  simp_rw [← rate_div_fee _ _ (hne _)]
  rw [← rate_direct hs hL T hd hT]
  by_cases h : (∑ i, T i) = 0
  · rw [h, fee_zero, rate_zero, Real.zero_rpow (inv_pos.mpr hd).ne', Real.log_zero, mul_zero]
  rw [rate_div_fee _ _ h, Real.log_exp, mul_div_cancel₀ _ hd.ne']

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Maximum
section

/-!
## Global constants and scales for the two-temperature estimate

`ThermalSystem.peak` is a constant ultimately used uniformly in k > 1.
It is made canonical to keep track of dependencies; its numerical
value isn't important.

Use raw (cell) units throughout the calculations up to the final
rescaling. Notation:

* k > 1 and temperature parameter a ≥ 0 are fixed.
* L = √(log k), the factor to convert raw distances to stage units.
* M = `midFee` is the constant from the scalar ququart estimate.
* `span` is a (short!) horizontal distance.
* For one sample, thermal price exponent t > 0, replication count n;
  n (tkL)² approaches 2. Vertical gap between cloud sites at most 4kt.
* The square root e^(−ak/2) of the gate coefficient is subjected
  to a further score penalty akt/2 on off-diagonal transitions.
  Thus the midpoint gain before hub transport is bounded by
  n M (4kt)² exp(−a/(8M)) / span.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation
open Filter Topology
open scoped Classical

namespace Shear

def midFee : ℝ := if h : MidpointBound then Exists.choose h else 1

theorem midFee_pos : 0 < midFee := by
  unfold midFee
  split
  · rename_i h; exact (Exists.choose_spec h).1
  · exact zero_lt_one

theorem tap_estimate (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    {X : Type} [Fintype X] (hX : Fintype.card X = 4)
    {i j : X} (hij : i ≠ j) (side : Side)
    (h y z a : ℝ) (hh : 0 < h) (ha : 0 ≤ a) :
    fee v (tapLayout X side h y z) (tap i j) (tapScore (a * |y-z|)) ≤
      h * Real.log 4 + midFee * (y-z)^2 / h * Real.exp (-a / midFee) := by
  rw [midFee, dite_eq_left mp]
  exact (Exists.choose_spec mp).2 ht hc hX hij side h y z a hh ha

def slack : ℝ := 1 + midFee

theorem slack_one : 1 ≤ slack := le_add_of_nonneg_right midFee_pos.le
theorem slack_pos : 0 < slack := zero_lt_one.trans_le slack_one

end Shear

/-- Uniform constant in the joint gate estimate, in stage units. -/
def ThermalSystem.peak : ℝ := 1024 * Shear.slack

theorem ThermalSystem.one_le_peak : 1 ≤ peak := one_le_mul_of_one_le_of_one_le
  (by norm_num) Shear.slack_one

namespace Shear

def arc (k : ℝ) : ℝ := Real.sqrt (Real.log k)

def span (k a : ℝ) : ℝ :=
  8 * slack * Real.exp (-a / (16*slack)) / arc k

theorem arc_pos {k : ℝ} (hk : 1 < k) : 0 < arc k :=
  Real.sqrt_pos.mpr (Real.log_pos hk)

theorem span_pos {k : ℝ} (hk : 1 < k) (a : ℝ) : 0 < span k a := by
  unfold span
  have := arc_pos hk
  have := slack_pos
  positivity

theorem span_pay {k a : ℝ} (hk : 1 < k) (ha : 0 ≤ a) :
    (128 * span k a) * arc k ≤ ThermalSystem.peak * Real.exp (-a / ThermalSystem.peak) := by
  rw [span, mul_assoc, div_mul_cancel₀ _ (arc_pos hk).ne', ← mul_assoc, ThermalSystem.peak]
  rw [← mul_assoc]
  norm_num
  have := slack_pos
  rw [neg_div, neg_div]
  gcongr
  norm_num

/-- Eventually in the replication limit. -/
structure Good (k a t n : ℝ) : Prop where
  k_gt : 1 < k
  a_nn : 0 ≤ a
  t_pos : 0 < t
  n_nn : 0 ≤ n
  short : 100 * k * t ≤ span k a
  scale : n * t^2 ≤ 4 / (k * arc k)^2

theorem eventually_good {k a : ℝ} (hk : 1 < k) (ha : 0 ≤ a)
    {ι : Type} {t n : ι → ℝ} {l : Filter ι} (ht : ∀ i, 0 < t i) (hn : ∀ i, 0 ≤ n i)
    (ht0 : Tendsto t l (𝓝 0))
    (hw : Tendsto (fun i => (t i)^2 * n i) l (𝓝 (2/(k^2 * Real.log k)))) :
    ∀ᶠ i in l, Good k a (t i) (n i) := by
  have hv : 2/(k^2 * Real.log k) < 4/(k * arc k)^2 := by
    have := zero_lt_one.trans hk
    have := Real.log_pos hk
    rw [mul_pow, arc, Real.sq_sqrt (Real.log_pos hk).le]
    gcongr; norm_num
  have hu : Tendsto (fun i => 100 * k * t i) l (𝓝 0) := by
    simpa using ht0.const_mul (100 * k)
  filter_upwards [hu.eventually (ge_mem_nhds (span_pos hk a)),
    hw.eventually (ge_mem_nhds hv)] with i h1 h2
  exact ⟨hk, ha, ht i, hn i, h1, by rw [mul_comm]; exact h2⟩

namespace Good

variable {k a t n : ℝ} (g : Good k a t n)
include g

lemma k_pos : 0 < k := zero_lt_one.trans g.k_gt

lemma span_pos : 0 < span k a := Shear.span_pos g.k_gt _

lemma t_le_span : t ≤ span k a := by
  calc
    t ≤ 100 * k * t := le_mul_of_one_le_left g.t_pos.le (by linarith [g.k_gt])
    _ ≤ _ := g.short

/-- MidpointBound cost. -/
lemma gain {d : ℝ} (hd : |d| ≤ 4 * k * t) :
    n * (midFee * d^2 / span k a * Real.exp (-(a/8) / midFee)) ≤ span k a := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ g.span_pos]
  have ha := g.a_nn
  have ht := g.t_pos
  have hk := g.k_pos
  have hn := g.n_nn
  have hm := midFee_pos
  have hs := slack_pos
  have hw := arc_pos g.k_gt
  have hm' : midFee ≤ slack := by unfold slack; linarith
  have hm2 : midFee ≤ slack ^ 2 := hm'.trans (le_self_pow₀ slack_one (by decide))
  have hd2 : d^2 ≤ (4*k*t)^2 := by rw [← sq_abs d]; gcongr
  calc
    _ ≤ n * (slack^2 * (4*k*t)^2 * Real.exp (-(a/8)/slack)) := by
      apply mul_le_mul_of_nonneg_left _ hn
      apply mul_le_mul (mul_le_mul hm2 hd2 (by positivity) (by positivity)) _
        (by positivity) (by positivity)
      rw [neg_div, neg_div]
      gcongr
    _ = n * t^2 * (slack^2 * (4*k)^2 * Real.exp (-(a/8)/slack)) := by ring
    _ ≤ 4 / (k * arc k)^2 * (slack^2 * (4*k)^2 * Real.exp (-(a/8)/slack)) :=
      mul_le_mul_of_nonneg_right g.scale (by positivity)
    _ = _ := by
      rw [show -(a/8)/slack = -a/(16*slack) + -a/(16*slack) by ring, Real.exp_add, span]
      field_simp
      ring

/-- Small moment parameter at half the penalty exponent. -/
lemma variance :
    n * (t * Real.exp (-(a*k)/2))^2 ≤ (span k a)^2 := by
  have h := g.scale
  have ha := g.a_nn
  have hk := g.k_pos
  have hs := slack_pos
  have hw := arc_pos g.k_gt
  rw [mul_pow, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  rw [show (4:ℝ) = 2^2 by norm_num, ← div_pow, ← mul_pow]
  gcongr ?_^2
  rw [span, ← div_div, div_mul_eq_mul_div]
  have hc : 2/k ≤ 8 * slack := by
    calc
      (2:ℝ)/k ≤ 2 := div_le_self (by norm_num) g.k_gt.le
      _ ≤ _ := by linarith [slack_one]
  rw [neg_div, neg_div]
  gcongr (?_ * Real.exp (-(?_ / ?_))) / arc k
  · exact le_mul_of_one_le_right ha g.k_gt.le
  · linarith [slack_one]

end Good
end Shear
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bounds
section

/-!
# Scored tensor prices

Toward Schanuel, following MH §B7 “Scored tensors and the cold wire”.

This file concludes the cold score API; see names starting
`rate_` (exp units), `fee_` (natural log; for nonzero tensors).
Use genuine scores (`IsScore`: see Basic for constructors).

* Basic: definitions, powers, masks, entries.
* Sectors: exact formula via per-leg types in powers.
  Joint convexity, homogeneity, translation for conic plain H (`Conic`).
* Sum: products, sums, sharp sum inequalities and direct/block sum equality.
* Here: restrictions, contraction, position change paid in communication,
  score shift/mono, face degeneration. For restriction, criterion is kernel
  respects *total* score on tensor support; output score additivity not needed.

## Idea

We give the theory directly on top of plain cold prices (any
`Flat.Profile`), not assuming thermal prices or cold convergence.
Scores can be thought of as a zero-temperature valuation.

A convenient lower-bound witness is a pure mask (multiplier), taking
a lower bound on the score over its support plus plain log-price of
the masked tensor, and normalized for a power. This is convenient for
combining across tensor products. The supremum defines the price.
An upper-bound witness is a decomposition, with each summand priced
using a score *upper* bound on its support, also paying for summing.
Proving compatibility (Basic's ticket bound): take the mask at its
power, decompose the power, multiply by the mask (not raising plain prices),
use sum bound noting score bounds must line up where terms are nonzero.

Decompose into sectors at large powers. These are locally maskable, have
word-constant scores within each sector, and there are only polynomially
many. Thus exact formula. This also permits upper bounds for products
(multiply decompositions), restrictions (apply map to decomposition).

Now get sharp sum upper bound directly by a similar mask argument
in powers (product prices of words are available). Direct lower bound:
in powers with direct-sum inputs, apply direct formula in each sector
to get a power-sum over (sector,word) pairs. Reorder to see that this
dominates the power-sum of priced words; this gives the result after
discarding subexponential overhead.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T : X → ℂ} {U : Y → ℂ} {s : X → ℝ} {t : Y → ℝ}

/-- Restriction monotonicity (power-bounded operator version). The map
must be bounded for the *plain* price in powers and must respect total
scores. It suffices to check the score inequality on the actual support.
No score additivity needed on the output side. -/
lemma rate_op [Fintype X] [Nonempty X] [Finite Y] [Nonempty Y]
    (hs : IsScore L s) (K : X × Y → ℂ) (he : ∀ y, U y = ∑ x, T x * K (x,y))
    (hst : ∀ x y, T x ≠ 0 → K (x,y) ≠ 0 → t y ≤ s x)
    {v v' : Profile} {c : ℝ} (hc : 0 ≤ c)
    (hK : ∀ n (A : (Fin n → X) → ℂ),
      v'.ρ (M.pow n) (fun y => ∑ x, A x * ∏ i, K (x i, y i)) ≤ v.ρ (L.pow n) A * c ^ n) :
    rate v' M U t ≤ rate v L T s * c := by
  apply rate_le_of_tickets (mul_nonneg (rate_nonneg ..) hc) (Keys L)
  intro n _
  refine ⟨Sector L n, inferInstance,
    fun q y => ∑ x, piece q T x * ∏ i, K (x i,y i), le_rfl, ?_, ?_⟩
  · funext y
    rw [Finset.sum_apply]
    rw [Finset.sum_comm, tpow_apply]
    simp only [he]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_apply, Finset.prod_mul_distrib]
    exact congrArg (· * _) (congrFun (sum_piece L T n) x)
  · intro q
    refine ⟨total s n (sample q), fun y hy => ?_, ?_⟩
    · obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      obtain ⟨hx,hxy⟩ := mul_ne_zero_iff.mp hx
      rw [← total_piece hs hx]
      exact Finset.sum_le_sum fun i hi => hst _ _ (piece_ne hx i)
        (Finset.prod_ne_zero_iff.mp hxy i hi)
    · apply le_trans (mul_le_mul_of_nonneg_right (hK n _) (Real.exp_pos _).le)
      rw [mul_right_comm, mul_pow]
      exact mul_le_mul_of_nonneg_right (piece_le v hs q T) (pow_nonneg hc _)

/-- Local restrictions. -/
lemma rate_kernel (v : Profile) [Fintype X] [Nonempty X] [Finite Y] [Nonempty Y]
    (hs : IsScore L s) {K : X × Y → ℂ} (hp : (L.prod M).Pure K)
    (he : ∀ y, U y = ∑ x, T x * K (x,y))
    (hst : ∀ x y, T x ≠ 0 → K (x,y) ≠ 0 → t y ≤ s x) :
    rate v M U t ≤ rate v L T s := by
  rw [← mul_one (rate v L T s)]
  refine rate_op hs K he hst zero_le_one fun n A => ?_
  rw [one_pow, mul_one]
  refine v.mono (Layout.res_kernel A
    (f := fun z : (Fin n → X) × (Fin n → Y) => ∏ i, K (z.1 i,z.2 i)) (Layout.pure_prod (fun i _ => ?_)))
  exact hp.pull (f := fun z : (Fin n → X) × (Fin n → Y) => (z.1 i,z.2 i)) (fun _ _ _ h => ⟨h.1 i,h.2 i⟩)

variable (v : Profile) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma rate_pull_mul (hs : IsScore L s)
    {f : Y → X} (hf : M.Local L f) {m : Y → ℂ} (hm : M.Pure m)
    (he : ∀ y, U y = T (f y) * m y)
    (hst : ∀ y, U y ≠ 0 → t y ≤ s (f y)) :
    rate v M U t ≤ rate v L T s := by
  let := Fintype.ofFinite X
  refine rate_kernel v hs (K := fun z => (if z.1 = f z.2 then 1 else 0) * m z.2)
    ((Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M))).mul
      (hm.pull (L.local_snd M))) (fun y => by simp [he]) ?_
  intro x y hx h
  simp only [ite_mul, one_mul, zero_mul, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  obtain ⟨rfl,h⟩ := h
  exact hst y (by rw [he]; exact mul_ne_zero hx h)

lemma rate_pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f)
    (he : ∀ y, U y = T (f y)) (hst : ∀ y, U y ≠ 0 → t y ≤ s (f y)) :
    rate v M U t ≤ rate v L T s :=
  rate_pull_mul v hs hf (M.pure_const 1) (by simpa using he) hst

lemma rate_mask (L : Layout Plane X) (T s)
    {m : X → ℂ} (hm : L.Pure m) :
    rate v L (T * m) s ≤ rate v L T s := by
  -- Mask preservation doesn't require admissibility
  refine rate_le fun _ ⟨hr,n,hn,N,c,hN,hc,h⟩ =>
    Bid.le ⟨hr,n,hn, tpow m n * N, c, ?_, fun x hx => hc x (right_ne_zero_of_mul hx), ?_⟩
  · exact (Layout.pure_tpi (fun _ : Fin n => hm)).mul hN
  · rw [h]
    congr 2
    funext x
    simp [Finset.prod_mul_distrib, mul_assoc]

omit [Finite X] in
lemma rate_push [Fintype X] {f : X → Y} (hf : L.Local M f) (hs : IsScore L s)
    [DecidableEq Y] (he : ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0))
    (hst : ∀ x, T x ≠ 0 → t (f x) ≤ s x) :
    rate v M U t ≤ rate v L T s := by
  refine rate_kernel v hs
    (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M)) he ?_
  intro x y hx h
  have hxy : f x = y := by_contra fun hn => h (ite_eq_right hn)
  exact hxy ▸ hst x hx

lemma rate_contract {Z : Type} [Fintype Z] [Nonempty Z]
    {D : Layout Plane Z} {W : Y × Z → ℂ} {u : Y × Z → ℝ}
    (hu : IsScore (M.prod D) u)
    (he : ∀ y, U y = ∑ z, W (y,z))
    (hst : ∀ y z, W (y,z) ≠ 0 → t y ≤ u (y,z)) :
    rate v M U t ≤ rate v (M.prod D) W u := by
  let := Fintype.ofFinite Y
  refine rate_push v (M.local_fst D) hu (fun y => ?_) (fun x => hst x.1 x.2)
  rw [he, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp

lemma rate_pull_contract {Z : Type} [Fintype Z] [Nonempty Z] {D : Layout Plane Z}
    (hs : IsScore L s) {f : Y × Z → X} (hf : (M.prod D).Local L f)
    {m : Y × Z → ℂ} (hm : (M.prod D).Pure m)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * m (y,z))
    (hst : ∀ y z, T (f (y,z)) ≠ 0 → m (y,z) ≠ 0 → t y ≤ s (f (y,z))) :
    rate v M U t ≤ rate v L T s :=
  (rate_contract v (W := fun p => T (f p) * m p) (hs.pull hf) he (fun y z h =>
    hst y z (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))).trans
    (rate_pull_mul v hs hf hm (fun _ => rfl) (fun _ _ => le_rfl))

lemma rate_mono (hs : IsScore L s) {s'}
    (h : ∀ x, T x ≠ 0 → s' x ≤ s x) :
    rate v L T s' ≤ rate v L T s :=
  rate_pull v hs L.local_id (fun _ => rfl) h

lemma rate_congr (hs : IsScore L s) {s'} (hs' : IsScore L s')
    (h : ∀ x, T x ≠ 0 → s x = s' x) :
    rate v L T s = rate v L T s' :=
  le_antisymm (rate_mono v hs' (fun x hx => (h x hx).le))
    (rate_mono v hs (fun x hx => (h x hx).ge))

omit [Finite X] [Nonempty X] in
lemma Bid.shift {v : Profile} {r} (h : Bid v L T s r) (c : ℝ) :
    Bid v L T (fun x => s x + c) (r * Real.exp c) := by
  obtain ⟨hr,n,hn,m,d,hm,hc,he⟩ := h
  refine ⟨mul_nonneg hr (Real.exp_pos _).le,n,hn,m,d + n*c,hm,fun x hx => ?_, ?_⟩
  · simpa [total,Finset.sum_add_distrib] using hc x hx
  · rw [mul_pow, he, mul_assoc, Real.exp_add, Real.exp_nat_mul]

lemma rate_shift (L : Layout Plane X) (T s) (c : ℝ) :
    rate v L T (fun x => s x + c) = rate v L T s * Real.exp c := by
  refine le_antisymm (rate_le (fun r h => ?_)) ((le_div_iff₀ (Real.exp_pos _)).mp
    (rate_le fun r h => (le_div_iff₀ (Real.exp_pos _)).mpr (h.shift c).le))
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [Real.exp_neg, div_eq_mul_inv]
    using (h.shift (-c)).le)

lemma fee_shift (L : Layout Plane X) (hT : T ≠ 0) (s) (c : ℝ) :
    fee v L T (fun x => s x + c) = fee v L T s + c := by
  rw [fee, rate_shift, Real.log_mul (rate_pos _ _ _ hT).ne' (Real.exp_pos _).ne',
    Real.log_exp, fee]

omit [Finite X] [Nonempty X] in
lemma fee_of_rate_le {v v' : Profile}
    (hne : U ≠ 0) (h : rate v' M U t ≤ rate v L T s) :
    fee v' M U t ≤ fee v L T s :=
  Real.log_le_log (rate_pos _ _ _ hne) h

lemma fee_mono (hs : IsScore L s) {s'}
    (h : ∀ x, T x ≠ 0 → s' x ≤ s x) :
    fee v L T s' ≤ fee v L T s := by
  by_cases hz : T = 0
  · simp [hz]
  exact fee_of_rate_le hz (rate_mono v hs h)

lemma fee_congr (hs : IsScore L s) {s'} (hs' : IsScore L s')
    (h : ∀ x, T x ≠ 0 → s x = s' x) :
    fee v L T s = fee v L T s' :=
  congrArg Real.log (rate_congr v hs hs' h)

lemma fee_const (L : Layout Plane X) (hT : T ≠ 0) (c : ℝ) :
    fee v L T (fun _ => c) = Real.log (v.ρ L T) + c := by
  rw [← fee_plain]
  simpa using fee_shift v L hT 0 c

lemma fee_equiv (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    fee v M U t = fee v L T s :=
  congrArg Real.log (rate_equiv v e he hU ht)

/-- Keep a face of the tensor support (defined by another score).
This degeneration does not increase price. -/
lemma rate_face (hs : IsScore L s) {d} (hd : IsScore L d)
    (h : ∀ x, T x ≠ 0 → d x ≤ 0)
    {F : X → ℂ} (hF : ∀ x, F x = if d x = 0 then T x else 0) :
    rate v L F s ≤ rate v L T s := by
  rw [rate_le_iff_sector hs (rate_nonneg ..)]
  intro n _ q
  have step (x : Fin n → X) (hx : piece q F x ≠ 0) (i) : d (x i) = 0 :=
    by_contra fun hn => piece_ne hx i (by rw [hF, ite_eq_right hn])
  by_cases hz : piece q F = 0
  · rw [hz, v.zero, zero_mul]; exact pow_nonneg (rate_nonneg ..) _
  obtain ⟨y,hy⟩ : ∃ y, piece q F y ≠ 0 := not_forall.mp (fun e => hz (funext e))
  have hdq : total d n (sample q) = 0 := by
    rw [← total_piece hd hy]
    exact Finset.sum_eq_zero (fun i _ => step y hy i)
  suffices he : piece q F = piece q T by rw [he]; exact piece_le v hs q T
  ext x
  by_cases hall : ∀ i, d (x i) = 0
  · simp [piece, hF, hall]
  have h0 : piece q F x = 0 := by_contra fun hx => hall (step x hx)
  rw [h0]; symm
  by_contra hx
  exact hall fun i => (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => h _ (piece_ne hx i))).mp ((total_piece hd hx).trans hdq) i (Finset.mem_univ i)

/-- Read a coefficient by sending a label computed at `a` to `b`.
Score need only be additive in the source layout.
Compare Tensor.TP.send. -/
lemma rate_send {I : Type} [Finite I] [Nonempty I] {a b : Plane}
    (hs : IsScore L s) {g : Y → I} (hg : M.At a g)
    {f : Y × I → X} (hf : (M.prod (Layout.atom b I)).Local L f)
    (he : ∀ y, U y = T (f (y,g y)))
    (hst : ∀ y, U y ≠ 0 → t y ≤ s (f (y,g y))) :
    rate v M U t ≤ rate v L T s * 2 ^ (v.overhead {a,b} * bits I) := by
  let := Fintype.ofFinite I
  let A := Layout.atom b I
  have h0 := IsScore.zero (Layout.wire a b I)
  rw [← v.wire_eq, ← rate_plain, ← rate_mul v _ _ hs h0]
  have hw : (M.prod A).Local (Layout.wire a b I) (fun p => (g p.1,p.2)) :=
    (hg.local_atom.comp (M.local_fst _)).prod (M.local_snd _)
  refine rate_pull_contract v (hs.prod h0) (hf.prod hw) ((M.prod A).pure_const 1) ?_ ?_
  · simp [wire, he]
  · intro y i h _
    obtain ⟨hT,hg⟩ := mul_ne_zero_iff.mp h
    have hi : g y = i := by_contra fun hn => hg (ite_eq_right hn)
    subst i
    simpa using hst y (by rw [he]; exact hT)

lemma rate_move {b : Plane} {s : X × Y → ℝ}
    (hs : IsScore (L.prod (Layout.atom b Y)) s)
    (T : X × Y → ℂ) (a : Plane) :
    rate v (L.prod (Layout.atom a Y)) T s ≤
      rate v (L.prod (Layout.atom b Y)) T s * 2 ^ (v.overhead {a,b} * bits Y) :=
  rate_send v hs (g := Prod.snd) (fun _ _ h => h.2 rfl)
    (f := fun p => (p.1.1,p.2)) (fun _ _ _ h => ⟨h.1.1,h.2⟩)
    (fun _ => rfl) (fun _ _ => le_rfl)

lemma fee_move {v : Profile} (hv : v.Good)
    {b : Plane} {s : X × Y → ℝ}
    (hs : IsScore (L.prod (Layout.atom b Y)) s)
    (T : X × Y → ℂ) (a : Plane) :
    fee v (L.prod (Layout.atom a Y)) T s ≤
      fee v (L.prod (Layout.atom b Y)) T s + dist a b * Real.log (Nat.card Y) := by
  have hn : 0 ≤ Real.log (Nat.card Y) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ Nat.card Y from Nat.card_pos))
  by_cases h : T = 0
  · rw [h, fee_zero, fee_zero, zero_add]; positivity
  have he := Real.log_le_log (rate_pos _ _ _ h) (rate_move v hs T a)
  rw [Real.log_mul (rate_pos _ _ _ h).ne' (by positivity), Real.log_rpow (by norm_num),
    bits, mul_assoc, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'] at he
  exact he.trans (by unfold fee; gcongr; exact hv a b)

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume
section

/-!
# Cold scored generator volume

Sending the hub height to infinity as for thermal volumes; this time
the coefficients still live over the trivially valued field.

* `Gen.coldVolume`, `Gen.coldTotal` volume (per row), total volume
* `tendsto_coldVolume` limit
* `tendsto_coldVolume_hub` same limit allowing a hub score

Here one needs the price to be tight (it values wires at cost)
but not e.g. its full suite of convexity properties.
-/

/-!
## Matrix rules and hub inequality for scores

The tensor cost of a matrix product is at most the sum of the costs
of the factors, provided scores are compatible. Invertible changes at
a single site are accordingly free. Also a precise scored-wire estimate,
useful for moving a site whilst shifting scores.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

open Schanuel.ThermalPrice
open Matrix hiding vec

variable {Z : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
variable {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}

lemma rate_mat (v : Profile)
    {s : X × Y → ℝ} {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (hs : IsScore (L.prod M) s) (ht : IsScore (M.prod N) t)
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ s (x,y) + t (y,z)) :
    rate v (L.prod N) (vec (A * B)) u ≤
      rate v (L.prod M) (vec A) s * rate v (M.prod N) (vec B) t := by
  rw [← rate_mul v _ _ hs ht]
  have hf : ((L.prod N).prod M).Local ((L.prod M).prod (M.prod N))
      (fun z => ((z.1.1,z.2), (z.2,z.1.2))) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,⟨e.2,e.1.2⟩⟩
  refine rate_pull_contract v (hs.prod ht) hf (Layout.pure_const _ 1) ?_ ?_
  · simp [vec, Matrix.mul_apply]
  · exact fun _ _ he _ => h _ _ _ (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma vec_ne {A : Matrix X Y ℂ} (h : A ≠ 0) : vec A ≠ 0 :=
  fun he => h (Matrix.ext fun x y => congrFun he (x,y))

lemma fee_mat (v : Profile)
    {s : X × Y → ℝ} {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (hs : IsScore (L.prod M) s) (ht : IsScore (M.prod N) t)
    {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} (hne : A * B ≠ 0)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ s (x,y) + t (y,z)) :
    fee v (L.prod N) (vec (A * B)) u ≤
      fee v (L.prod M) (vec A) s + fee v (M.prod N) (vec B) t := by
  have hA : A ≠ 0 := by rintro rfl; simp at hne
  have hB : B ≠ 0 := by rintro rfl; simp at hne
  rw [← Real.exp_le_exp, Real.exp_add,
    exp_fee _ _ _ (vec_ne hne), exp_fee _ _ _ (vec_ne hA), exp_fee _ _ _ (vec_ne hB)]
  exact rate_mat v hs ht _ _ h

/-- Row operation at a site. -/
lemma rate_rows (v : Profile) (a : Plane)
    {t : Y × Z → ℝ} {u : X × Z → ℝ}
    (ht : IsScore ((Layout.atom a Y).prod N) t)
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ)
    (h : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (x,z) ≤ t (y,z)) :
    rate v ((Layout.atom a X).prod N) (vec (A * B)) u ≤
      rate v ((Layout.atom a Y).prod N) (vec B) t := by
  have ha : ((Layout.atom a X).prod (Layout.atom a Y)).At a (vec A) :=
    fun _ _ e => congrArg _ (Prod.ext (e.1 rfl) (e.2 rfl))
  refine (rate_mat v (IsScore.zero _) ht A B (by simpa using h)).trans ?_
  rw [rate_plain]
  refine mul_le_of_le_one_left (rate_nonneg ..) (v.le_one ha.pure)

lemma rate_rows_unit (v : Profile) (a : Plane) [DecidableEq X]
    {s : Z → ℝ} (hs : IsScore N s)
    {A : Matrix X X ℂ} (ha : IsUnit A) (B : Matrix X Z ℂ) :
    rate v ((Layout.atom a X).prod N) (vec (A * B)) (fun z => s z.2) =
      rate v ((Layout.atom a X).prod N) (vec B) (fun z => s z.2) := by
  have ht := hs.pull ((Layout.atom a X).local_snd N)
  apply le_antisymm (rate_rows (u := fun z => s z.2) v a ht A B (fun _ _ _ _ _ => le_rfl))
  obtain ⟨A,rfl⟩ := ha
  apply le_trans _ (rate_rows (u := fun z => s z.2) v a ht (A⁻¹).val (A.val * B) (fun _ _ _ _ _ => le_rfl))
  rw [← Matrix.mul_assoc, A.inv_mul, Matrix.one_mul]

/-! ### Wires -/

lemma fee_one (v : Profile) (a b : Plane) [DecidableEq X] :
    fee v (Layout.wire a b X) (vec (1 : Matrix X X ℂ)) 0 =
      v.overhead {a,b} * Real.log (Fintype.card X) := by
  have he : vec (1 : Matrix X X ℂ) = wire X ℂ := by
    funext p
    simp [vec, wire, Matrix.one_apply]
  rw [he, fee_plain, v.wire_eq, Real.log_rpow (by norm_num),
    bits, mul_assoc, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    Nat.card_eq_fintype_card]

lemma fee_delta (v : Profile) {s : X → ℝ} (hs : IsScore L s) [DecidableEq X] (z : X) :
    fee v L (fun x => if x = z then 1 else 0) s = s z := by
  let T : X → ℂ := fun x => if x = z then 1 else 0
  have hz : T ≠ 0 := fun e => by simpa [T] using congrFun e z
  have hp : L.Pure T := Layout.pure_eq L.local_id (L.local_const L z)
  rw [fee_congr v hs (IsScore.const L (s z)) (by simp), fee_const v L hz,
    le_antisymm (v.le_one hp) (v.one_le _ hz), Real.log_one, zero_add]

lemma fee_one_score (v : Profile) {a b : Plane} {s : X × X → ℝ}
    (hs : IsScore (Layout.wire a b X) s)
    {d : ℝ} (hd : v.overhead {a,b} = d) (hd0 : 0 < d)
    [DecidableEq X] :
    fee v (Layout.wire a b X) (vec (1 : Matrix X X ℂ)) s =
      d * Real.log (∑ x, Real.exp (s (x,x) / d)) := by
  subst d
  let T (x : X) (p : X × X) : ℂ := if p = (x,x) then 1 else 0
  have hL : (Layout.wire a b X).supp ⊆ (↑({a,b} : Finset Plane) : Set Plane) := by
    intro i hi
    rcases Layout.supp_prod _ _ hi with h | h
    · have : i = a := Layout.supp_atom _ _ h
      simp [this]
    · have : i = b := Layout.supp_atom _ _ h
      simp [this]
  have hb : Profile.Block {a,b} (Layout.wire a b X) T := by
    intro i hi x y p q e hp hq
    simp [T] at hp hq
    subst p; subst q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · exact e.1 h
    · exact e.2 h
  have he : vec (1 : Matrix X X ℂ) = ∑ x, T x := by
    ext ⟨p,q⟩
    simp [vec, Matrix.one_apply, T, ite_and, eq_comm]
  have hz : ∀ x, T x ≠ 0 := fun x e => by simpa [T] using congrFun e (x,x)
  rw [he, fee_direct hs hL hd0 hb hz]
  simp only [T, fee_delta v hs]

open Filter Topology

lemma log_sum_exp_centered (s : X → ℝ) :
    Tendsto
      (fun d : ℝ => d * Real.log (∑ x, Real.exp (s x / d)) -
        d * Real.log (Fintype.card X))
      atTop (𝓝 ((∑ x, s x) / (Fintype.card X : ℝ))) := by
  have hd : HasDerivAt (fun t => ∑ x, Real.exp (s x * t)) (∑ x, s x) 0 := by
    exact HasDerivAt.fun_sum (fun x _ =>
      by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (s x)).exp)
  have hi : Tendsto (fun d : ℝ => d⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _)
  simpa [Function.comp_def, div_eq_mul_inv, mul_sub] using
    (hd.log (by positivity)).tendsto_slope_zero.comp hi

/-! ### Hub rays

Carry the row index out on a ray. Even simultaneously scoring the columns,
an extra row score in this limit simply adds its **average**. Reason:
to append it, pay for transporting the row index the extra distance,
using the identity matrix as a scored wire. This gives a softmax; it
costs the average in the limit (after subtracting baseline). With
the same argument for undoing the shift we get equality.
-/

/-- Centered ray cost. -/
def ray (v : Profile) (p : ℝ → Plane) (M : Layout Plane Y)
    (A : Matrix X Y ℂ) (s : X × Y → ℝ) (h : ℝ) : ℝ :=
  fee v ((Layout.atom (p h) X).prod M) (vec A) s -
    h * Real.log (Fintype.card X)

/-- Cold volume along a ray. -/
def rayVol (v : Profile) (p : ℝ → Plane) (M : Layout Plane Y)
    (A : Matrix X Y ℂ) (s : X × Y → ℝ) : ℝ :=
  ⨅ h, ray v p M A s h

variable {v : Profile} {p : ℝ → Plane} {A : Matrix X Y ℂ}
variable {s : X × Y → ℝ}

lemma ray_move (hv : v.Tight) (hp : Isometry p) (hA : A ≠ 0)
    {h : ℝ} (hs : IsScore ((Layout.atom (p h) X).prod M) s)
    (w : X → ℝ) {d : ℝ} (hd : 0 < d) :
    ray v p M A (fun z => s z + w z.1) (h+d) ≤ ray v p M A s h +
      (d * Real.log (∑ x, Real.exp (w x / d)) - d * Real.log (Fintype.card X)) := by
  have hw := (IsScore.atom (p (h+d)) w).pull
    ((Layout.atom (p (h+d)) X).local_fst (Layout.atom (p h) X))
  have hd' : v.overhead {p (h+d), p h} = d := by
    rw [hv, hp.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
  have H := fee_mat (u := fun z => s z + w z.1) v hw hs
    (show (1 : Matrix X X ℂ) * A ≠ 0 by simpa)
    (fun x y z e _ => by simp [add_comm, show x = y by simpa [Matrix.one_apply] using e])
  rw [Matrix.one_mul, fee_one_score v hw hd' hd] at H
  unfold ray
  linear_combination H

lemma ray_anti (hv : v.Tight) (hp : Isometry p) (hA : A ≠ 0)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    Antitone (ray v p M A s) := by
  intro h k hk
  rcases hk.eq_or_lt with rfl|hk
  · exact le_rfl
  simpa using ray_move hv hp hA (hs h) 0 (sub_pos.mpr hk)

variable [DecidableEq X]

lemma ray_bdd (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    BddBelow (Set.range (ray v p M A s)) := by
  obtain ⟨B,hB⟩ := hA
  obtain ⟨z,hz⟩ := Finite.exists_min s
  -- Build a wire from A and a fixed matrix, at cost bounded independently of h
  let t : Y × X → ℝ := fun _ => -s z
  have ht : IsScore (M.prod (Layout.atom (p 0) X)) t := IsScore.const _ _
  refine ⟨-fee v (M.prod (Layout.atom (p 0) X)) (vec B) t, ?_⟩
  rintro _ ⟨h,rfl⟩
  have H := fee_mat (u := 0) v (hs h) ht
    (show A * B ≠ 0 from hB.symm ▸ one_ne_zero)
    (fun _ _ _ _ _ => sub_nonneg.mpr (hz _))
  rw [hB, fee_one, hv, hp.dist_eq, Real.dist_eq, sub_zero] at H
  unfold ray
  have hh := mul_le_mul_of_nonneg_right (le_abs_self h)
    (Real.log_nonneg (show (1:ℝ) ≤ Fintype.card X by exact_mod_cast Fintype.card_pos))
  linarith

omit [Nonempty Y] in
private lemma nz (hA : ∃ B : Matrix Y X ℂ, A * B = 1) : A ≠ 0 := by
  intro h
  simp [h] at hA

lemma ray_limit (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) :
    Tendsto (ray v p M A s) atTop (𝓝 (rayVol v p M A s)) :=
  tendsto_atTop_ciInf (ray_anti hv hp (nz hA) hs) (ray_bdd hv hp hA hs)

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq X] in
private lemma hub_score (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s)
    (w : X → ℝ) (h) :
    IsScore ((Layout.atom (p h) X).prod M) (fun z => s z + w z.1) :=
  (hs h).add ((IsScore.atom (p h) w).pull (Layout.local_fst _ _))

private lemma ray_add_hub_le (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) (w : X → ℝ) :
    rayVol v p M A (fun z => s z + w z.1) ≤
      rayVol v p M A s + (∑ x, w x) / (Fintype.card X : ℝ) := by
  apply ge_of_tendsto ((ray_limit hv hp hA hs).add (log_sum_exp_centered w))
  filter_upwards [eventually_gt_atTop 0] with h hh
  exact (ciInf_le (ray_bdd hv hp hA (hub_score hs w)) (h+h)).trans
    (ray_move hv hp (nz hA) (hs h) w hh)

lemma ray_add_hub (hv : v.Tight) (hp : Isometry p)
    (hA : ∃ B : Matrix Y X ℂ, A * B = 1)
    (hs : ∀ h, IsScore ((Layout.atom (p h) X).prod M) s) (w : X → ℝ) :
    rayVol v p M A (fun z => s z + w z.1) =
      rayVol v p M A s + (∑ x, w x) / (Fintype.card X : ℝ) := by
  refine le_antisymm (ray_add_hub_le hv hp hA hs w) ?_
  rw [← le_sub_iff_add_le]
  simpa [neg_div, sub_eq_add_neg] using
    ray_add_hub_le hv hp hA (hub_score hs w) (-w)

end OAI.NumberTheory.Transcendence.PeriodRelations.Score

/-! ## Generator API -/

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Flat ThermalPrice Score Filter Topology
open scoped Classical

lemma PortLayout.score_bank (m : PortLayout) {s : m.port → ℝ} (hs : IsScore m.net s) :
    IsScore m.bank s :=
  hs.map wall

lemma PortLayout.score_scene (m : PortLayout) {s : m.port → ℝ} (hs : IsScore m.net s)
    (p : Plane) (X : Type) :
    IsScore (m.scene p X) (fun z => s z.2) :=
  (m.score_bank hs).pull (Layout.local_snd _ _)

private lemma hub (side : Side) : Isometry side.hub :=
  isometry_iff_dist_eq.mpr fun _ _ => side.dist_hub ..

namespace Gen

variable {X : Type} [Fintype X]

/-- Cold (intensive) volume of a generator with port scores. -/
def coldVolume (g : Gen X) (v : Profile) (side : Side) (s : g.portLayout.port → ℝ) : ℝ :=
  if Nonempty X then
    rayVol v side.hub g.portLayout.bank g.mat (fun z => s z.2)
  else 0

/-- Total cold volume. -/
def coldTotal (g : Gen X) (v : Profile) (side : Side) (s : g.portLayout.port → ℝ) : ℝ :=
  Fintype.card X * g.coldVolume v side s

lemma coldVolume_empty [IsEmpty X] (g : Gen X) (v : Profile) (side : Side) (s) :
    g.coldVolume v side s = 0 := ite_eq_right (not_nonempty_iff.mpr ‹_›)

lemma coldTotal_empty [IsEmpty X] (g : Gen X) (v : Profile) (side : Side) (s) :
    g.coldTotal v side s = 0 := by simp [coldTotal]

private lemma surj' (g : Gen X) : ∃ B : Matrix g.portLayout.port X ℂ, g.mat * B = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mp g.surj

variable (g : Gen X) {v : Profile} {s : g.portLayout.port → ℝ}

lemma coldVolume_le [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) (h : ℝ) :
    g.coldVolume v side s ≤
      Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2) -
        h * Real.log (Fintype.card X) := by
  rw [coldVolume, ite_eq_left ‹_›]
  exact ciInf_le (ray_bdd hv (hub side) (surj' g)
    (fun _ => g.portLayout.score_scene hs _ X)) h

lemma tendsto_coldVolume [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) :
    Tendsto
      (fun h => Score.fee v (g.portLayout.scene (side.hub h) X)
        (vec g.mat) (fun z => s z.2) - h * Real.log (Fintype.card X))
      atTop (𝓝 (g.coldVolume v side s)) := by
  rw [coldVolume, ite_eq_left ‹_›]
  exact ray_limit hv (hub side) (surj' g) (fun _ => g.portLayout.score_scene hs _ X)

lemma tendsto_coldVolume_hub [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) (w : X → ℝ) :
    Tendsto
      (fun h => Score.fee v (g.portLayout.scene (side.hub h) X)
        (vec g.mat) (fun z => s z.2 + w z.1) - h * Real.log (Fintype.card X))
      atTop (𝓝 (g.coldVolume v side s + (∑ x, w x) / Fintype.card X)) := by
  rw [coldVolume, ite_eq_left ‹_›, ← ray_add_hub hv (hub side) (surj' g)
    (fun _ => g.portLayout.score_scene hs _ X) w]
  exact ray_limit hv (hub side) (surj' g) (fun _ =>
    (g.portLayout.score_scene hs _ X).add ((IsScore.atom _ w).pull (Layout.local_fst _ _)))

lemma coldVolume_push (v : Profile) (hs : IsScore g.portLayout.net s)
    (side : Side) (A : Matrix X X ℂ) (h : Surj A) :
    (g.push A h).coldVolume v side s = g.coldVolume v side s := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [coldVolume_empty, coldVolume_empty]
  rw [coldVolume, coldVolume, ite_eq_left hX, ite_eq_left hX]
  unfold rayVol ray
  refine iInf_congr fun _ => congrArg (· - _) (congrArg Real.log ?_)
  exact rate_rows_unit v _ (g.portLayout.score_bank hs)
    (Matrix.mulVec_surjective_iff_isUnit.mp h) g.mat

lemma coldVolume_shift [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (side : Side) (c : ℝ) :
    g.coldVolume v side (fun j => s j + c) = g.coldVolume v side s + c := by
  simpa [mul_div_cancel_left₀ _ (by positivity : (Fintype.card X : ℝ) ≠ 0)] using
    tendsto_nhds_unique (g.tendsto_coldVolume hv (hs.add (IsScore.const _ c)) side)
      (g.tendsto_coldVolume_hub hv hs side (fun _ => c))

lemma coldVolume_mono (hv : v.Tight) (hs : IsScore g.portLayout.net s) {s'}
    (hs' : IsScore g.portLayout.net s') (h : ∀ x j, g.mat x j ≠ 0 → s j ≤ s' j) (side : Side) :
    g.coldVolume v side s ≤ g.coldVolume v side s' := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [coldVolume_empty, coldVolume_empty]
  exact le_of_tendsto_of_tendsto' (g.tendsto_coldVolume hv hs side)
    (g.tendsto_coldVolume hv hs' side) (fun _ => sub_le_sub
      (fee_mono v (g.portLayout.score_scene hs' _ _) (fun _ => h _ _)) le_rfl)

lemma coldVolume_wire_zero (hv : v.Tight) (side : Side) (y : ℝ) (X : Type)
    [Fintype X] [Nonempty X] :
    (wire y X).coldVolume v side 0 = 0 := by
  apply tendsto_nhds_unique ((wire y X).tendsto_coldVolume hv (IsScore.zero _) side)
  have h0 := (side.tends_hub_wall y).mul_const (Real.log (Fintype.card X))
  rw [zero_mul] at h0
  apply h0.congr
  intro h
  rw [sub_mul, wire_mat, PortLayout.scene,
    show (wire y X).portLayout.bank = Layout.atom (wall y) X from PortLayout.atom_bank ..]
  congr 1
  rw [← hv]
  exact (fee_one v _ _).symm

lemma coldVolume_wire (hv : v.Tight) (side : Side) (y : ℝ) (X : Type)
    [Fintype X] [Nonempty X] (s : X → ℝ) :
    (wire y X).coldVolume v side s = (∑ x, s x) / Fintype.card X := by
  let w := wire y X
  have hs : IsScore w.portLayout.net s := IsScore.atom y s
  apply tendsto_nhds_unique (w.tendsto_coldVolume hv hs side)
  have h0 := w.tendsto_coldVolume_hub hv (IsScore.zero _) side s
  rw [coldVolume_wire_zero hv, zero_add] at h0
  simp only [Pi.zero_apply, zero_add] at h0
  apply h0.congr
  intro h
  congr 1
  refine fee_congr v ((IsScore.atom _ s).pull (Layout.local_fst _ _))
    (w.portLayout.score_scene hs _ _) ?_
  rintro ⟨a,b⟩ h
  change (1 : Matrix X X ℂ) a b ≠ 0 at h
  exact congrArg s (by simpa [Matrix.one_apply] using h)

lemma fee_mix (v : Profile) {Y : Type} [Finite Y] [Nonempty Y]
    {L : Layout Plane Y} {s t : Y → ℝ} (hs : IsScore L s) (ht : IsScore L t) (T : Y → ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Score.fee v L T (fun y => a * s y + b * t y) ≤
      a * Score.fee v L T s + b * Score.fee v L T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector ((hs.mul a).add (ht.mul b)) hz]
  intro n hn q hq
  simp only [Score.total, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := (fee_le_iff_sector (v := v) hs hz).mp le_rfl n hn q hq
  have h2 := (fee_le_iff_sector (v := v) ht hz).mp le_rfl n hn q hq
  linear_combination a * h1 + b * h2 -
    (Real.log (v.ρ (L.pow n) (piece q T))) * hab

lemma coldVolume_mix (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    {t} (ht : IsScore g.portLayout.net t) (side : Side)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    g.coldVolume v side (fun j => a * s j + b * t j) ≤
      a * g.coldVolume v side s + b * g.coldVolume v side t := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [coldVolume_empty]
  apply le_of_tendsto_of_tendsto' (g.tendsto_coldVolume hv ((hs.mul a).add (ht.mul b)) side)
    (((g.tendsto_coldVolume hv hs side).const_mul a).add ((g.tendsto_coldVolume hv ht side).const_mul b))
  intro h
  have H := fee_mix v (g.portLayout.score_scene hs (side.hub h) X)
    (g.portLayout.score_scene ht _ _) (vec g.mat) ha hb hab
  linear_combination H + (h * Real.log (Fintype.card X)) * hab

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.MatrixUnit
section

/-!
# Inserting the shear, one site

`OffDiagonal` specifies the transition, `Tune` holds the fixed parameters
throughout a single-replication estimate together with the corresponding
layout and price scales. `quick` is our main cold-price bound for inserting
a two-temperature shear gate at one site, by contracting the cold wire
at its midpoint with a hot-score tap.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

abbrev Bit := Fin 2
abbrev Quart := Bit × Bit
abbrev PairIndex := Quart × Bit

/-- Matrix unit at row (p,i), column (q,j). -/
structure OffDiagonal where
  p : Quart
  q : Quart
  i : Bit
  j : Bit
  apart : p ≠ q

theorem OffDiagonal.ne (r : OffDiagonal) : ((r.p, r.i) : PairIndex) ≠ (r.q, r.j) :=
  fun h => r.apart (congrArg Prod.fst h)

/-- Shear, parameter c. -/
def OffDiagonal.shear (r : OffDiagonal) (c : ℂ) : Matrix PairIndex PairIndex ℂ :=
  Matrix.transvection (r.p, r.i) (r.q, r.j) c

lemma OffDiagonal.shear_apply (r : OffDiagonal) (c : ℂ) (x y : PairIndex) :
    r.shear c x y = (if x = y then 1 else 0) +
      if x = (r.p,r.i) ∧ y = (r.q,r.j) then c else 0 := by
  simp only [shear, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply]
  simp only [eq_comm (a := (r.p,r.i)), eq_comm (a := (r.q,r.j))]

lemma OffDiagonal.shear_diag (r : OffDiagonal) (c : ℂ) (x : PairIndex) :
    r.shear c x x = 1 := by
  rw [shear_apply, ite_eq_left rfl, ite_eq_right (fun h => r.ne (h.1.symm.trans h.2)), add_zero]

lemma OffDiagonal.shear_ne (r : OffDiagonal) (c : ℂ) : r.shear c ≠ 0 := by
  intro e
  have h := r.shear_diag c default
  rw [e, Matrix.zero_apply] at h
  exact zero_ne_one h

lemma OffDiagonal.shear_zero (r : OffDiagonal) : r.shear 0 = 1 := by
  simp [shear, Matrix.transvection]

def pair (u v : Plane) (X Y : Type) : Layout Plane (X × Y) :=
  (Layout.atom u X).prod (.atom v Y)

lemma fee_pair {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    {v : Profile} (ht : v.Tight) (a b c d : Plane) :
    fee v ((pair a b X Y).prod (pair c d X Y)) (vec (1 : Matrix (X × Y) (X × Y) ℂ)) 0 =
      dist a c * Real.log (Fintype.card X) + dist b d * Real.log (Fintype.card Y) := by
  rw [← ht, ← ht, ← fee_one, ← fee_one,
    ← fee_mul _ (IsScore.zero _) (IsScore.zero _) (vec_ne one_ne_zero) (vec_ne one_ne_zero)]
  apply fee_equiv v (Equiv.prodProdProdComm X Y X Y)
  · exact fun _ _ _ e => ⟨⟨e.1.1,e.2.1⟩,⟨e.1.2,e.2.2⟩⟩
  · rintro ⟨⟨x,y⟩,z,w⟩
    simp [vec, Matrix.one_apply, tmul, ite_and]
    split_ifs <;> rfl
  · simp

structure Tune extends OffDiagonal where
  n : ℕ
  k : ℝ
  a : ℝ
  t : ℝ
  s : ℝ
  y : ℝ
  z : ℝ
  side : Side
  good : Good k a t n
  strike : 0 ≤ s
  gap : |y - z| ≤ 4*k*t

namespace Tune
variable (r : Tune)

def h := span r.k r.a
lemma h_pos : 0 < r.h := r.good.span_pos

def hot := loc (r.side.sign * r.h) r.y
def cold := loc (r.side.sign * r.h) r.z
def mid := loc (r.side.sign * r.h / 2) r.z

private lemma along_dist (z : ℝ) :
    dist (loc (r.side.sign * r.h) z) (wall z) = r.h := by
  simp [wall, dist_loc, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos r.h_pos]

lemma hot_dist : dist r.hot (wall r.y) = r.h := r.along_dist _
lemma cold_dist : dist r.cold (wall r.z) = r.h := r.along_dist _

lemma mid_right : dist r.mid (wall r.z) = r.h / 2 := by
  simp [mid, wall, dist_loc, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos r.h_pos]

lemma mid_left : dist r.cold r.mid = r.h / 2 := by
  simp [mid, cold, dist_loc, sub_half, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos r.h_pos]

def spot : Layout Plane (PairIndex × PairIndex) :=
  (pair r.hot r.cold _ _).prod (pair (wall r.y) (wall r.z) _ _)

def hit (x : Quart) : ℝ := if x = r.p then r.a*r.k*r.t/2 else 0

def feeze (z : PairIndex × PairIndex) : ℝ := -r.hit z.1.1 + r.hit z.2.1

lemma score : IsScore r.spot r.feeze := by
  unfold spot feeze
  refine IsScore.prod (s := fun x : PairIndex => -r.hit x.1) (t := fun x : PairIndex => r.hit x.1) ?_ ?_
  · exact IsScore.of_at (a := r.hot) fun _ _ e =>
      congrArg (fun x => -r.hit x) (e.1 rfl)
  · exact IsScore.of_at (a := wall r.y) fun _ _ e =>
      congrArg r.hit (e.1 rfl)

def base := r.h * Real.log 4 + r.h * Real.log 2
def bonus := midFee * (r.y - r.z)^2 / r.h * Real.exp (-(r.a/8)/midFee)

lemma gets : r.n * r.bonus ≤ r.h := r.good.gain r.gap

lemma card_quart : Fintype.card Quart = 4 := by simp [Quart,Bit]
lemma card_bit : Fintype.card Bit = 2 := by simp [Bit]

lemma dormant {v : Profile} (ht : v.Tight) :
    fee v r.spot (vec (r.shear 0)) r.feeze = r.base := by
  rw [r.shear_zero, fee_congr v r.score (IsScore.zero _)]
  · rw [spot, fee_pair ht, hot_dist, cold_dist, card_quart, card_bit]
    norm_num [base]
  · rintro ⟨x,y⟩ h
    simp [vec, Matrix.one_apply] at h
    subst y
    simp [feeze]

private def pen := (r.a/8)*|r.y-r.z|

private lemma tap_feeze (x y : PairIndex) (b : Bool) (h : tap r.q r.p (x.1,y.1,b) ≠ 0) :
    r.feeze (x,y) ≤ tapScore r.pen (x.1,y.1,b) := by
  cases b
  · simp [tap] at h
    simp [feeze, tapScore, h]
  · simp [tap] at h
    simp [feeze, tapScore, h.1, h.2, hit, r.apart.symm]
    unfold pen
    calc
      _ ≤ r.a/8 * (4 * r.k * r.t) :=
        mul_le_mul_of_nonneg_left r.gap (by have := r.good.a_nn; positivity)
      _ = _ := by ring

private def knob (c : ℂ) (b : Bool × Bit × Bit) : ℂ :=
  if b.1 then
    if b.2 = (r.i,r.j) then c else 0
  else
    if b.2.1 = b.2.2 then 1 else 0

private lemma mix (c : ℂ) (x y : PairIndex) :
    r.shear c x y = ∑ z : Bool × Bit × Bit,
      tap r.q r.p (x.1,y.1,z.1) * (if (x.2,y.2) = z.2 then 1 else 0) * r.knob c z := by
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Fintype.sum_bool, add_comm, r.shear_apply]
  congr 1
  · simp [Prod.ext_iff, tap, knob, ite_and]
    split_ifs <;> rfl
  · simp only [Prod.ext_iff, tap, knob, ↓reduceIte, ite_mul, one_mul, zero_mul,
      ← ite_and]
    simp [and_assoc, and_left_comm, and_comm]

/-- Inserting a shear at arbitrary coupling. -/
lemma quick (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v) (c : ℂ) :
    fee v r.spot (vec (r.shear c)) r.feeze ≤ r.base + r.bonus := by
  let hot := tapLayout Quart r.side r.h r.y r.z
  let cold := (pair r.cold (wall r.z) Bit Bit).prod (pair r.mid r.mid Bit Bit)
  have hpen := isScore_tap Quart r.side r.h r.y r.z r.pen
  have hzip : (r.spot.prod (Layout.atom r.mid (Bool × Bit × Bit))).Local
      (hot.prod cold) (fun z => ((z.1.1.1, z.1.2.1, z.2.1),
        (z.1.1.2, z.1.2.2), z.2.2)) :=
    fun _ _ _ e =>
      ⟨⟨e.1.1.1, e.1.2.1, fun h => congrArg Prod.fst (e.2 h)⟩,
        ⟨e.1.1.2,e.1.2.2⟩,
        fun h => congrArg (fun x => x.2.1) (e.2 h),
        fun h => congrArg (fun x => x.2.2) (e.2 h)⟩
  calc
    _ ≤ fee v hot (tap r.q r.p) (tapScore r.pen) +
        fee v cold (vec (1 : Matrix (Bit × Bit) (Bit × Bit) ℂ)) 0 := by
      rw [← fee_mul v hpen (IsScore.zero cold) (tap_ne_zero _ _) (vec_ne one_ne_zero)]
      refine fee_of_rate_le (vec_ne (r.shear_ne c))
        (rate_pull_contract v (hpen.prod (IsScore.zero cold)) hzip
          (m := fun z => r.knob c z.2) ?_ ?_ ?_)
      · exact Layout.At.pure (s := r.mid) fun _ _ e => congrArg _ (e.2 rfl)
      · rintro ⟨x,y⟩
        simpa only [tmul, vec, Matrix.one_apply] using r.mix c x y
      · rintro ⟨x,y⟩ ⟨b,k⟩ h _
        simp only [Pi.zero_apply, add_zero]
        exact r.tap_feeze x y b (left_ne_zero_of_mul h)
    _ ≤ (r.h * Real.log 4 + r.bonus) +
        (dist r.cold r.mid * Real.log (Fintype.card Bit) +
        dist (wall r.z) r.mid * Real.log (Fintype.card Bit)) := add_le_add

        (tap_estimate mp ht hc card_quart r.apart.symm r.side r.h r.y r.z (r.a/8)
          r.h_pos (div_nonneg r.good.a_nn (by norm_num)))
        (fee_pair ht ..).le
    _ = _ := by
      rw [mid_left, dist_comm, mid_right, card_bit, Nat.cast_ofNat, base]
      ring

end Tune

/-! ## Replication -/

abbrev QuartWord (n : ℕ) := Fin n → Quart
abbrev BinaryWord (n : ℕ) := Fin n → Bit
abbrev PairWord (n : ℕ) := QuartWord n × BinaryWord n

def wordEquiv (n : ℕ) : PairWord n ≃ (Fin n → PairIndex) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

lemma card_sun (n : ℕ) : Fintype.card (QuartWord n) = 4^n := by
  simp [QuartWord]

lemma card_moon (n : ℕ) : Fintype.card (BinaryWord n) = 2^n := by
  simp [BinaryWord]

lemma card_sea (n : ℕ) : Fintype.card (PairWord n) = 8^n := by
  rw [Fintype.card_prod, card_sun, card_moon, ← mul_pow]
  rfl

lemma sum_sea {R : Type} [CommSemiring R] {n : ℕ} (f : Fin n → PairIndex → R) :
    ∑ x, ∏ i, f i (wordEquiv n x i) = ∏ i, ∑ y, f i y := by
  rw [Fintype.prod_sum, ← Equiv.sum_comp (wordEquiv n)]

def tensorMatrix (n : ℕ) (A : Matrix PairIndex PairIndex ℂ) : Matrix (PairWord n) (PairWord n) ℂ :=
  Matrix.of fun x y => ∏ i, A (wordEquiv n x i) (wordEquiv n y i)

lemma tensorMatrix_mul (n : ℕ) (A B : Matrix PairIndex PairIndex ℂ) :
    tensorMatrix n (A * B) = tensorMatrix n A * tensorMatrix n B := by
  ext x y
  simp only [tensorMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [← sum_sea]
  simp only [Finset.prod_mul_distrib]

lemma tensorMatrix_diag (n : ℕ) (d : PairIndex → ℂ) :
    tensorMatrix n (Matrix.diagonal d) = Matrix.diagonal fun x => ∏ i, d (wordEquiv n x i) := by
  ext x y
  simp only [tensorMatrix, Matrix.of_apply, Matrix.diagonal_apply, Finset.prod_ite_zero,
    Finset.mem_univ, forall_true_left]
  simp only [← funext_iff, Equiv.apply_eq_iff_eq]

lemma tensorMatrix_one (n : ℕ) : tensorMatrix n 1 = 1 := by
  simpa using tensorMatrix_diag n (fun _ => 1)

lemma tensorMatrix_conjTranspose (n : ℕ) (A : Matrix PairIndex PairIndex ℂ) :
    tensorMatrix n A.conjTranspose = (tensorMatrix n A).conjTranspose := by
  ext
  simp [tensorMatrix]

def OffDiagonal.wave (r : OffDiagonal) (n : ℕ) (c : ℂ) := tensorMatrix n (r.shear c)

lemma OffDiagonal.wave_zero (r : OffDiagonal) (n : ℕ) : r.wave n 0 = 1 := by
  rw [wave, shear_zero, tensorMatrix_one]

lemma OffDiagonal.wave_mul (r : OffDiagonal) (n : ℕ) (c d : ℂ) :
    r.wave n c * r.wave n d = r.wave n (c+d) := by
  rw [wave, wave, wave, ← tensorMatrix_mul, shear, shear, shear,
    Matrix.transvection_mul_transvection_same _ _ r.ne]

lemma OffDiagonal.wave_ne (r : OffDiagonal) (n : ℕ) (c : ℂ) : r.wave n c ≠ 0 := by
  intro e
  have h := r.wave_mul n c (-c)
  rw [e, zero_mul, add_neg_cancel, wave_zero] at h
  exact zero_ne_one h

namespace Tune

variable (r : Tune)

def mark (x : PairWord r.n) := ∑ i, r.hit (x.1 i)

def spray (z : PairWord r.n × PairWord r.n) := -r.mark z.1 + r.mark z.2

lemma spray_sum (x y : PairWord r.n) :
    r.spray (x,y) = ∑ i, r.feeze (wordEquiv r.n x i, wordEquiv r.n y i) := by
  unfold spray mark feeze
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rfl

def coast : Layout Plane (PairWord r.n) := pair (wall r.y) (wall r.z) _ _

def ocean : Layout Plane (PairWord r.n) := pair r.hot r.cold _ _

lemma mark_is {L : Layout Plane (PairWord r.n)} {p : Plane} (h : L.At p Prod.fst) :
    IsScore L r.mark :=
  IsScore.of_at (a := p) fun x y e =>
    congrArg (fun f : QuartWord r.n => ∑ i, r.hit (f i)) (h x y e)

lemma spray_score : IsScore (r.ocean.prod r.coast) r.spray := by
  exact (r.mark_is (L := r.ocean) (p := r.hot) (fun _ _ e => e.1 rfl)).neg.prod
    (r.mark_is (p := wall r.y) (fun _ _ e => e.1 rfl))

private def weave : PairWord r.n × PairWord r.n ≃ (Fin r.n → PairIndex × PairIndex) :=
  (Equiv.prodCongr (wordEquiv r.n) (wordEquiv r.n)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm

private lemma weave_local : (r.ocean.prod r.coast).Local (r.spot.pow r.n) r.weave := by
  intro _ _ _ e i
  exact ⟨⟨fun h => congrFun (e.1.1 h) i, fun h => congrFun (e.1.2 h) i⟩,
    fun h => congrFun (e.2.1 h) i, fun h => congrFun (e.2.2 h) i⟩

lemma fee_wave (v : Profile) (c : ℂ) :
    fee v (r.ocean.prod r.coast) (vec (r.wave r.n c)) r.spray =
      r.n * fee v r.spot (vec (r.shear c)) r.feeze := by
  rw [← fee_pow]
  exact fee_equiv v r.weave r.weave_local (fun _ => rfl) fun z => r.spray_sum z.1 z.2

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Switch
section

/-!
# Cold bound for the whole switch

Use one tag, at the hot input site. After the sharp sum estimate,
transport the hubs out horizontally. Their baseline prices subtract.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

open Filter Topology

section Packet
variable {X : Type}

def switch [DecidableEq X] (B : Matrix X X ℂ) : Matrix X (X × Bool) ℂ :=
  Matrix.of fun x z => if z.2 then B x z.1 else if x = z.1 then 1 else 0

lemma gram_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    switch B * (switch B).conjTranspose = 1 + B * B.conjTranspose := by
  ext x y
  simp only [switch, Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [Matrix.one_apply]

lemma surj_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    Surj (switch B) := by
  intro v
  refine ⟨fun z => if z.2 then 0 else v z.1, ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, switch]

abbrev packet [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) : Gen X where
  portLayout := {port := X × Bool, net := net.prod (.atom y Bool)}
  mat := switch B
  surj := surj_switch B

end Packet

/-- Width of a Minkowski sum of two pairs. -/
lemma width_quad (a b c d : Plane) :
    Tensor.Flat.width {a+c,a+d,b+c,b+d} = dist a b + dist c d := by
  have H : Cap.support {a+c,a+d,b+c,b+d} =
      fun g => Cap.support {a,b} g + Cap.support {c,d} g := by
    funext g
    rw [Cap.ins (by simp), Cap.ins (by simp), Cap.ins (by simp),
      Cap.ins (by simp), Cap.ins (by simp)]
    simp only [Cap.support_one, inner_add_left]
    rw [max_add, add_max, add_max, max_assoc]
  rw [← Cap.width_pair, ← Cap.width_pair]
  rw [Cap.width_eq, Cap.width_eq, Cap.width_eq, H,
    MeasureTheory.integral_add (Cap.integrable _) (Cap.integrable _), mul_add]

namespace Tune

variable (r : Tune)

def net : Layout ℝ (PairWord r.n) := (Layout.atom r.y _).prod (.atom r.z _)
def shore := r.coast.prod (.atom (wall r.y) Bool)
def stage := r.ocean.prod r.shore

def corners : Finset Plane := {r.hot, r.cold, wall r.y, wall r.z}

lemma corners_width : Tensor.Flat.width r.corners = r.h + |r.y-r.z| := by
  let p := r.side.hub r.h
  have e (y) : p + wall y = loc (r.side.sign * r.h) y := by
    ext i
    fin_cases i <;> simp [p]
  have hw := width_quad p 0 (wall r.y) (wall r.z)
  rw [e, e, zero_add, zero_add, dist_wall] at hw
  have hd : dist p 0 = r.h := by
    dsimp [p]
    rw [← r.side.hub_zero, r.side.dist_hub, sub_zero, abs_of_pos r.h_pos]
  rw [hd] at hw
  exact hw

lemma depth_corner {v : Profile} (ht : v.Tight) :
    v.overhead r.corners ∈ Set.Icc r.h (4*r.h) := by
  rw [ht.overhead, corners_width]
  constructor
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · have : 4 * r.k * r.t ≤ r.h :=
      calc
        _ ≤ 100 * r.k * r.t := by
          have := r.good.k_pos
          have := r.good.t_pos
          gcongr; norm_num
        _ ≤ _ := r.good.short
    linarith [r.gap, r.h_pos]

lemma stage_supp : r.stage.supp ⊆ r.corners := by
  unfold stage ocean shore coast pair
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)))
      ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]

def tag (z : Bool) : ℝ := if z then -r.s/2 else 0
def col (z : PairWord r.n × Bool) := r.mark z.1 + r.tag z.2
def row (x : PairWord r.n) := -r.mark x
def weightSum (z : PairWord r.n × PairWord r.n × Bool) := r.col z.2 + r.row z.1

lemma weightSum_apply (x y : PairWord r.n) (b : Bool) :
    r.weightSum (x,y,b) = r.spray (x,y) + r.tag b := by
  unfold weightSum row col spray
  abel

lemma weightSum_score : IsScore r.stage r.weightSum := by
  have hc : IsScore r.shore r.col :=
    (r.mark_is (L := r.coast) (p := wall r.y) fun _ _ e => e.1 rfl).prod
      (IsScore.atom _ _)
  exact ((r.mark_is (L := r.ocean) (p := r.hot) fun _ _ e => e.1 rfl).neg.prod hc).congr
    (fun _ => add_comm _ _)

/-- Cold packet, with shear coefficient c and arbitrary branch multiplier z. -/
abbrev shearPacket (c z : ℂ) := packet r.net r.y (z • r.wave r.n c)

lemma col_score (c z : ℂ) : IsScore (r.shearPacket c z).portLayout.net r.col := by
  have hm : IsScore r.net r.mark :=
    IsScore.of_at (a := r.y) fun _ _ e =>
      congrArg (fun f : QuartWord r.n => ∑ i, r.hit (f i)) (e.1 rfl)
  exact hm.prod (IsScore.atom _ _)

lemma shearPacket_bank (c z : ℂ) : (r.shearPacket c z).portLayout.bank = r.shore := by
  change (r.net.prod (Layout.atom r.y Bool)).map wall = r.shore
  rw [Layout.map_prod, net, Layout.map_prod, Layout.map_atom, Layout.map_atom,
    Layout.map_atom]
  rfl

lemma shearPacket_ne (c z : ℂ) : (r.shearPacket c z).mat ≠ 0 := by
  intro e
  let x : PairWord r.n := default
  have h : (r.shearPacket c z).mat x (x,false) = 0 := by rw [e]; rfl
  simp [shearPacket, packet, switch] at h

private def branch (b : Bool) (c z : ℂ) (x : PairWord r.n × PairWord r.n × Bool) : ℂ :=
  r.wave r.n c x.1 x.2.1 * if x.2.2 = b then z else 0

private lemma fee_branch (v : Profile) (b : Bool) (c z : ℂ)
    (hne : r.branch b c z ≠ 0) :
    fee v r.stage (r.branch b c z) r.weightSum ≤
      r.n * fee v r.spot (vec (r.shear c)) r.feeze + r.tag b := by
  rw [← fee_wave, ← fee_shift v _ (vec_ne (r.wave_ne _ _))]
  refine fee_of_rate_le hne
    (rate_pull_mul v (r.spray_score.add (IsScore.const _ _))
      (f := fun x => (x.1,x.2.1)) (fun _ _ _ e => ⟨e.1,e.2.1⟩)
      (m := fun x => if x.2.2 = b then z else 0) ?_ (fun _ => rfl) ?_)
  · exact Layout.At.pure (s := wall r.y) fun _ _ e =>
      congrArg (fun t => if t = b then z else 0) (e.2.2 rfl)
  · rintro ⟨x,y,t⟩ h
    have ht : t = b := by
      by_contra hn
      exact h (by simp [branch, hn])
    subst t
    exact (r.weightSum_apply ..).le

private def fork (c z : ℂ) (b : Bool) :=
  if b then r.branch true c z else r.branch false 0 1

private lemma sum_fork (c z : ℂ) : ∑ b, r.fork c z b = vec (r.shearPacket c z).mat := by
  funext ⟨x,y,b⟩
  cases b <;> simp [shearPacket, packet, switch, fork, branch, vec, OffDiagonal.wave_zero,
    Matrix.one_apply, mul_comm]

def tail := r.h * Real.exp (-r.s / (8*r.h))

lemma tail_pos : 0 < r.tail := mul_pos r.h_pos (Real.exp_pos _)

private lemma tail_bound (a : ℝ) {d : ℝ} (hd : d ∈ Set.Icc r.h (4*r.h)) :
    d * Real.log (Real.exp ((a + (r.h + -r.s/2))/d) + Real.exp (a/d)) ≤ a + 12*r.tail := by
  have hh := r.h_pos
  have dpos := hh.trans_le hd.1
  have hp : r.h / d ≤ 1 := (div_le_one dpos).mpr hd.1
  have hs : -r.s/2/d ≤ -r.s/(8*r.h) := by
    have := r.strike
    rw [div_div, neg_div, neg_div]
    gcongr -(r.s / ?_)
    linarith [hd.2]
  rw [add_div, Real.exp_add]
  rw [← mul_add_one, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    mul_add, mul_div_cancel₀ _ dpos.ne']
  apply add_le_add_right
  have hm : Real.log (Real.exp ((r.h + -r.s/2)/d) + 1) ≤ 3 * Real.exp (-r.s/(8*r.h)) := by
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_right, add_div, Real.exp_add]
    gcongr
    exact (Real.exp_le_exp.mpr hp).trans Real.exp_one_lt_three.le
  apply (mul_le_mul_of_nonneg_left hm dpos.le).trans
  apply (mul_le_mul_of_nonneg_right hd.2 (by positivity)).trans
  unfold tail; exact le_of_eq (by ring)

lemma stage_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum ≤ r.n*r.base + 12*r.tail := by
  rw [← sum_fork]
  let cap (b : Bool) := if b then r.n*r.base + (r.h + -r.s/2) else r.n*r.base
  have hd := r.depth_corner ht
  apply le_trans (fee_sum_sharp (b := cap) r.weightSum_score r.stage_supp
    (r.h_pos.trans_le hd.1) (by rw [sum_fork]; exact vec_ne (r.shearPacket_ne c z)) ?_)
  · rw [Fintype.sum_bool]
    exact r.tail_bound _ hd
  · intro b hb
    cases b
    · apply (r.fee_branch v false 0 1 hb).trans
      rw [r.dormant ht]
      simp [tag,cap]
    · apply (r.fee_branch v true c z hb).trans
      change _ ≤ r.n*r.base + (r.h + r.tag true)
      rw [← add_assoc]
      apply add_le_add_left
      apply (mul_le_mul_of_nonneg_left (r.quick mp ht hc c) (Nat.cast_nonneg _)).trans
      rw [mul_add]
      exact add_le_add_right r.gets _

private lemma atom_pair (p : Plane) :
    Layout.atom p (PairWord r.n) = pair p p (QuartWord r.n) (BinaryWord r.n) := by
  refine Layout.ext fun a x y => ?_
  exact ⟨fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩,
    fun h e => Prod.ext (h.1 e) (h.2 e)⟩

private def transfer (R : ℝ) : ℝ :=
  dist (r.side.hub R) r.hot * Real.log (Fintype.card (QuartWord r.n)) +
  dist (r.side.hub R) r.cold * Real.log (Fintype.card (BinaryWord r.n))

private lemma feeding {v : Profile} (ht : v.Tight) (c z : ℂ) (R : ℝ) :
    fee v ((r.shearPacket c z).portLayout.scene (r.side.hub R) (PairWord r.n))
      (vec (r.shearPacket c z).mat) r.weightSum ≤
    r.transfer R + fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum := by
  rw [PortLayout.scene, shearPacket_bank, atom_pair, transfer, ← fee_pair ht]
  conv_lhs => rw [← Matrix.one_mul (r.shearPacket c z).mat]
  apply fee_mat v (IsScore.zero _) r.weightSum_score
  · rw [Matrix.one_mul]
    exact r.shearPacket_ne c z
  · intro x y w h _
    simp [Matrix.one_apply] at h
    rw [h, Pi.zero_apply, zero_add]

private lemma transfer_lim :
    Tendsto (fun R => r.transfer R + r.n*r.base - R * Real.log (Fintype.card (PairWord r.n)))
      atTop (𝓝 0) := by
  have h := ((r.side.tends_hub_loc r.h r.y).mul_const (r.n * Real.log 4)).add
    ((r.side.tends_hub_loc r.h r.z).mul_const (r.n * Real.log 2))
  rw [zero_mul, zero_mul, add_zero] at h
  refine h.congr fun R => ?_
  rw [transfer, card_sun, card_moon, card_sea]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, base, hot, cold]
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Cold price bound. -/
lemma switch_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    (r.shearPacket c z).coldVolume v r.side r.col + (∑ x, r.row x) / Fintype.card (PairWord r.n) ≤
      12*r.tail := by
  have h := r.transfer_lim.add_const (12*r.tail)
  rw [zero_add] at h
  refine le_of_tendsto_of_tendsto'
    ((r.shearPacket c z).tendsto_coldVolume_hub ht (r.col_score c z) r.side r.row) h fun R => ?_
  apply (sub_le_sub_right (r.feeding ht c z R) _).trans
  linarith [r.stage_bound mp ht hc c z]

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Gram
section

/-!
# Gram volume of a tensor power

We estimate the contribution of the log singular values to the sampled volume
using exponential moments of the log singular values of the individual shear.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

open Spectrum Real
open scoped Matrix.Norms.L2Operator

namespace OffDiagonal

variable (r : OffDiagonal)

lemma norm_shear (c : ℂ) : ‖r.shear c‖ ≤ exp ‖c‖ := by
  unfold shear Matrix.transvection
  apply (norm_add_le ..).trans
  rw [norm_one, Matrix.l2_opNorm_single, add_comm]
  exact add_one_le_exp _

lemma det_shear (c : ℂ) : (r.shear c).det = 1 := by
  rw [shear, Matrix.det_transvection_of_ne _ _ r.ne]

lemma inverse_shear (c : ℂ) : r.shear c * r.shear (-c) = 1 := by
  rw [shear, shear, Matrix.transvection_mul_transvection_same _ _ r.ne, add_neg_cancel, Matrix.transvection_zero]

def singleSVD (c : ℂ) : LogSVD (r.shear c) :=
  LogSVD.choose _ (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_, r.inverse_shear c⟩)

lemma pitch_le (c : ℂ) (x : PairIndex) : |(r.singleSVD c).pitch x| ≤ ‖c‖ :=
  (r.singleSVD c).abs_pitch_le (r.norm_shear c) (r.inverse_shear c)
    (by simpa only [norm_neg] using r.norm_shear (-c)) x

lemma sum_pitch (c : ℂ) : ∑ x, (r.singleSVD c).pitch x = 0 := by
  rw [← (r.singleSVD c).log_det, det_shear, norm_one, log_one]

lemma mgf_singleSVD {c : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : u * ‖c‖ ≤ 1) :
    ∑ x, exp (u * (r.singleSVD c).pitch x) ≤ 8 * exp ((u * ‖c‖)^2) := by
  calc
    _ ≤ ∑ x, (exp ((u * ‖c‖)^2) + u * (r.singleSVD c).pitch x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hx : |u * (r.singleSVD c).pitch x| ≤ u * ‖c‖ := by
        rw [abs_mul, abs_of_nonneg hu]
        exact mul_le_mul_of_nonneg_left (r.pitch_le c x) hu
      have hs : (u * (r.singleSVD c).pitch x)^2 ≤ (u * ‖c‖)^2 := by
        rw [← sq_abs]; gcongr
      linarith [le_of_abs_le (abs_exp_sub_one_sub_id_le (hx.trans h)), add_one_le_exp ((u * ‖c‖)^2)]

    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_pitch]
      norm_num

lemma tensorMatrix_keys (n : ℕ) (f : PairIndex → ℝ) :
    tensorMatrix n (keys f) = keys (fun x => ∑ i, f (wordEquiv n x i)) := by
  simp only [keys, tensorMatrix_diag, exp_sum, Complex.ofReal_prod]

def tensorSVD (n : ℕ) (c : ℂ) : LogSVD (r.wave n c) where
  pitch x := ∑ i, (r.singleSVD c).pitch (wordEquiv n x i)
  left := tensorMatrix n (r.singleSVD c).left
  right := tensorMatrix n (r.singleSVD c).right
  left_mul := by
    rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, (r.singleSVD c).left_mul, tensorMatrix_one]
  right_mul := by
    rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, (r.singleSVD c).right_mul, tensorMatrix_one]
  eq_mul := by
    rw [← tensorMatrix_keys, ← tensorMatrix_mul, ← tensorMatrix_mul, ← (r.singleSVD c).eq_mul]; rfl

lemma mgf_tensorSVD (n : ℕ) {c : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : u * ‖c‖ ≤ 1) :
    ∑ x, exp (u * (r.tensorSVD n c).pitch x) ≤
      Fintype.card (PairWord n) * exp (n * (u * ‖c‖)^2) := by
  simp only [tensorSVD, Finset.mul_sum, exp_sum]
  rw [sum_sea (fun (_ : Fin n) x => exp (u * (r.singleSVD c).pitch x)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_sea, Nat.cast_pow,
    Nat.cast_ofNat, exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)) (r.mgf_singleSVD hu h) _

end OffDiagonal

private lemma soft_le (x : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * log (1 + exp x) ≤ exp (x*q) := by
  have h := add_one_le_exp (log (1 + exp x) * q)
  rw [← rpow_def_of_pos (by positivity)] at h
  have h' := h.trans (Real.rpow_add_le_add_rpow zero_le_one (exp_pos x).le hq hq')
  rw [Real.one_rpow, Real.rpow_def_of_pos (exp_pos x), log_exp] at h'
  linarith

namespace Tune

variable (r : Tune)

/-- Square-root coupling. -/
def echo := exp (-(r.a*r.k)/2)

/-- Half strike exponent. -/
def decayExponent := -r.s/(2*r.t)

lemma tensorSVD_tail (p : ℝ) :
    r.t * (log (1 + exp (2 * (p+r.decayExponent))) / 2) ≤
      r.tail * exp (r.t/r.h * p) := by
  have ht := r.good.t_pos
  have hh := r.h_pos
  have hs := r.strike
  have hq : r.t/(2*r.h) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact r.good.t_le_span.trans (by change r.h ≤ _; linarith)
  calc
    _ = r.h * (r.t/(2*r.h) * log (1 + exp (2 * (p+r.decayExponent)))) := by field_simp
    _ ≤ r.h * exp (2 * (p+r.decayExponent) * (r.t/(2*r.h))) :=
      mul_le_mul_of_nonneg_left (soft_le _ (by positivity) hq) hh.le
    _ = r.h * exp (-r.s / (2*r.h) + r.t/r.h * p) := by
      congr 2
      unfold decayExponent
      field_simp
      ring
    _ ≤ _ := by
      rw [tail, mul_assoc, ← exp_add, neg_div, neg_div]
      gcongr
      norm_num

lemma tensorSVD_moment (c : ℂ) (hc : ‖c‖ ≤ r.echo) :
    ∑ x, exp (r.t/r.h * (r.tensorSVD r.n c).pitch x) ≤ Fintype.card (PairWord r.n) * 3 := by
  have ht := r.good.t_pos
  have hh := r.h_pos
  have he : r.echo ≤ 1 := exp_le_one_iff.mpr <| by
    have := mul_nonneg r.good.a_nn r.good.k_pos.le
    linarith
  have hu : r.t/r.h ≤ 1 := (div_le_one hh).mpr r.good.t_le_span
  apply (r.mgf_tensorSVD r.n (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hc.trans he))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ Real.exp_one_lt_three.le
  apply exp_le_exp.mpr
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, div_le_one (by positivity)]
  apply le_trans _ r.good.variance
  change _ ≤ r.n * (r.t * r.echo)^2
  gcongr

lemma surcharge (c : ℂ) (hc : ‖c‖ ≤ r.echo) :
    r.t * Spectrum.depth (r.shearPacket c (exp r.decayExponent)).mat / Fintype.card (PairWord r.n) ≤ 3*r.tail := by
  rw [div_le_iff₀ (by positivity),
    depth_switch (N := (r.shearPacket c (exp r.decayExponent)).mat) ((r.tensorSVD r.n c).tune r.decayExponent) (gram_switch _), Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun x _ => r.tensorSVD_tail ((r.tensorSVD r.n c).pitch x))
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (r.tensorSVD_moment c hc) r.tail_pos.le).trans
  exact le_of_eq (by ring)

lemma echo_pos : 0 < r.echo := exp_pos _

lemma echo_sq : r.echo * r.echo = exp (-r.a*r.k) := by
  rw [echo, ← exp_add, add_halves, neg_mul]

lemma spray_shear (c : ℂ) (x y : PairIndex) :
    r.shear (r.echo * c) x y = r.shear c x y * ↑(exp (r.feeze (x,y)/r.t)) := by
  rw [r.shear_apply, r.shear_apply, add_mul]
  congr 1
  · split
    · next h => subst y; simp [feeze]
    · simp
  · split
    · next h =>
        rcases h with ⟨rfl,rfl⟩
        have e : r.feeze ((r.p,r.i),r.q,r.j)/r.t = -(r.a*r.k)/2 := by
          simp only [feeze, hit, ↓reduceIte, ite_eq_right r.apart.symm, add_zero]
          have := r.good.t_pos
          field_simp
        rw [e, echo, mul_comm]
    · simp

lemma spray_wave (c : ℂ) (x y : PairWord r.n) :
    r.wave r.n (r.echo * c) x y = r.wave r.n c x y * ↑(exp (r.spray (x,y)/r.t)) := by
  simp only [OffDiagonal.wave, tensorMatrix, Matrix.of_apply, spray_shear, Finset.prod_mul_distrib,
    spray_sum, Finset.sum_div, exp_sum, Complex.ofReal_prod]

lemma weightSum_shearPacket (c : ℂ) (x y : PairWord r.n) (b : Bool) :
    (r.shearPacket (r.echo * c) (exp (-r.s/r.t))).mat x (y,b) =
      (r.shearPacket c (exp r.decayExponent)).mat x (y,b) * ↑(exp (r.weightSum (x,y,b)/r.t)) := by
  rw [weightSum_apply]
  simp only [shearPacket, packet, switch, Matrix.of_apply]
  split
  · next hb =>
    subst b
    simp only [Matrix.smul_apply, smul_eq_mul, spray_wave, tag, ↓reduceIte]
    have h : exp (-r.s/r.t) = exp r.decayExponent * exp r.decayExponent := by
      rw [← exp_add, decayExponent]
      congr 1; ring
    rw [add_div, exp_add, h, div_div, ← decayExponent]
    push_cast
    ring
  · next hb =>
    split
    · next h =>
      subst y
      simp [spray,tag,hb]
    · simp

lemma half_coupling (c : ℂ) (hc : ‖c‖ ≤ exp (-r.a*r.k)) :
    ∃ d : ℂ, ‖d‖ ≤ r.echo ∧ c = r.echo * d := by
  refine ⟨c / r.echo, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r.echo_pos.le,
      div_le_iff₀ r.echo_pos, echo_sq]
    exact hc
  · have h : (r.echo : ℂ) ≠ 0 := by exact_mod_cast r.echo_pos.ne'
    field_simp

lemma map_shearPacket {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ]
    (σ : F) (c z : ℂ) (x y : PairWord r.n) (b : Bool) :
    σ ((r.shearPacket c z).mat x (y,b)) = (r.shearPacket (σ c) (σ z)).mat x (y,b) := by
  simp [shearPacket, packet, switch, OffDiagonal.wave, tensorMatrix, OffDiagonal.shear_apply, apply_ite σ]

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear

end
end
