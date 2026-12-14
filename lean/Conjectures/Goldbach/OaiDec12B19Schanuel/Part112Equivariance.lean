import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part050Truncation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part061Interpolation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part106Invariance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/
section
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

open BundleLabels in
private theorem label_pack_product {T : Type → Type*} [Wires T] {Ω A B : Type}
    (f : Ω → A × B) (x : T A) (y : T B) :
    label f (show T (A × B) from Wiring.pack x y) =
    label (fun ω => (f ω).1) x * label (fun ω => (f ω).2) y := rfl
-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Calibration
section

/-!
# Elliptic calibration

For each action of the deck group on labels, the test function Δ controls
displacement by a fixed monodromy. It is small for families compatible
with elliptic transport. The same parameters are used at every scale k.
The bound on Δ scales by √(log k), whereas its Lipschitz constant is 10.
-/

section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open CAT Circuit Return
open scoped unitInterval MatrixGroups

/-- Universal parameters. -/
structure Rules where
  /-- Tile adjustments allowed -/
  S : Set SL(2, ℤ)
  finite : S.Finite
  one_mem : 1 ∈ S
  /-- Admissibility for H Y δ -/
  geom : ℝ → ℝ → ℝ → Prop
  geom_freq : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, geom H Y δ
  returns {H Y δ : ℝ} : geom H Y δ → ∀ a b : CompactRegion, ∃ p, Nonempty (TileReturn S H Y δ a b p)
  /-- Loss constant -/
  C : ℝ
  C_pos : 0 < C
  /-- Rate relation on η t T B y ζ ε. -/
  rate : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  rate_exists : ∀ η > 0, ∃ y > 0, ∀ t > 0, ∃ ζ > 0,
    ∀ T > 0, ∀ B > 0, ∃ ε > 0, rate η t T B y ζ ε

variable {A : StateSpace} {X : Type}

/-- A class of tests with useful stability properties. -/
structure Probe {G : Type} [Group G] (ρ : G →* Equiv.Perm X) (Δ : A X → ℝ) : Prop where
  nonneg (x : A X) : 0 ≤ Δ x
  lip (x y : A X) : |Δ x - Δ y| ≤ 10 * dist x y
  chord_le (x y : A X) (t : I) : Δ (chord x y t) ≤ max (Δ x) (Δ y)
  w_le (f : C(Circle, A X)) (b : ℝ) : (∀ z, Δ (f z) ≤ b) → Δ (wCenter f) ≤ b
  invariant (e : Equiv.Perm X) (h : ∀ γ, Commute e (ρ γ)) (x : A X) : Δ (run e x) = Δ x

variable [A.Buffered] [Alphabet X]

/-- A probe for detecting movement by `M`. -/
structure Spinning (ρ : Deck →* Equiv.Perm X) (Δ : A X → ℝ) : Prop
    extends Probe ρ Δ where
  spin (x : A X) (hx : VanishingTail x (A.anchor X 1)) :
    LengthTransfer.TangentBound (A.anchor X 1) x (ρ M) (3 * Δ x)

/-- Conditions on a family for calibration. -/
structure Prepared (R : Rules) (k H Y δ η t T B y ζ ε : ℝ)
    (ρ : Deck →* Equiv.Perm X) (f : CompactRegion → A X) : Prop where
  rate : R.rate η t T B y ζ ε
  small : δ < ε
  end_eq : f regionTranslate = run (ρ M) (f regionI)
  bounded (a : CompactRegion) : dist (f a) (A.anchor X 1) < B * √(Real.log k)
  fee (a : CompactRegion) : tailNorm (f a) (A.anchor X 1) (t * √(Real.log k)) < y * √(Real.log k)
  fee' (a : CompactRegion) : tailNorm (f a) (A.anchor X 1) (T * √(Real.log k)) < ζ * √(Real.log k)
  move (a b : CompactRegion) (p : BoundaryRotation Deck) : TileReturn R.S H Y δ a b p →
    dist (p.run (fun γ => run (ρ γ)) (f a)) (f b) < ε * √(Real.log k)

/-- A probe with calibration property. -/
structure CalibratedProbe (R : Rules) (k H Y δ η : ℝ)
    (ρ : Deck →* Equiv.Perm X) (Δ : A X → ℝ) : Prop extends Spinning ρ Δ where
  calibrate {t T B y ζ ε : ℝ} (f : CompactRegion → A X) :
    Prepared R k H Y δ η t T B y ζ ε ρ f → Δ (f regionI) ≤ R.C * η * √(Real.log k)

/-- Existence of a calibrated probe for every action on the labels. -/
def HasCalibration (R : Rules) (A : StateSpace) (k : ℝ) [A.Buffered] : Prop :=
  ∀ H Y δ : ℝ, R.geom H Y δ → ∀ η > 0,
  ∀ (X : Type) [Alphabet X] (ρ : Deck →* Equiv.Perm X),
  ∃ Δ : A X → ℝ, CalibratedProbe R k H Y δ η ρ Δ

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Submean
section

/-!
# Submean estimates for tangent displacement

Nonnegative convex costs vanishing at the basepoint give displacement bounds. The
submean estimate is preserved under rescaling and taking maxima.
-/

section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer

open Circuit CAT
open scoped unitInterval

variable {Y : Type*} [MetricSpace Y] [Space Y] [WSpace Y]

structure SubmeanCost (b : Y) (Φ : Y → ℝ) : Prop where
  nonneg (x : Y) : 0 ≤ Φ x
  base : Φ b = 0
  lip (x y : Y) : Φ x ≤ Φ y + 2 * dist x y
  chord_le (x y : Y) (t : I) : Φ (chord x y t) ≤ (1 - (t : ℝ)) * Φ x + t * Φ y
  w_le (f : C(Circle, Y)) (a : ℝ) : (∀ z, Φ (f z) ≤ a) → Φ (wCenter f) ≤ a

namespace SubmeanCost

variable {b : Y} {Φ Ψ : Y → ℝ}

lemma sup (h : SubmeanCost b Φ) (g : SubmeanCost b Ψ) : SubmeanCost b (fun x => max (Φ x) (Ψ x)) where
  nonneg x := (h.nonneg x).trans (le_max_left ..)
  base := by rw [h.base, g.base, max_self]
  lip x y := by
    exact max_le ((h.lip x y).trans (add_le_add (le_max_left ..) le_rfl))
      ((g.lip x y).trans (add_le_add (le_max_right ..) le_rfl))
  chord_le x y t := by
    have ht := sub_nonneg.mpr t.2.2
    exact max_le
      ((h.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_left ..) t.2.1)))
      ((g.chord_le x y t).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
        (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)))
  w_le f a hf := max_le (h.w_le f a fun z => (le_max_left ..).trans (hf z))
    (g.w_le f a fun z => (le_max_right ..).trans (hf z))

lemma pull (h : SubmeanCost b Φ)
    {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    {g : X → Y} {a : X} {c : ℝ}
    (hc : 0 < c) (h0 : g a = b)
    (hd : ∀ x y, dist (g x) (g y) * c = dist x y) (hg : WMap g) :
    SubmeanCost a (fun x => c * Φ (g x)) where
  nonneg x := mul_nonneg hc.le (h.nonneg _)
  base := by rw [h0, h.base, mul_zero]
  lip x y := by
    rw [← hd, mul_comm (dist _ _), mul_left_comm 2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.lip ..) hc.le
  chord_le x y t := by
    -- Transport along the chord.
    have hh : g (chord x y t) = chord (g x) (g y) t := by
      apply eq_chord <;> apply le_of_mul_le_mul_right _ hc <;> rw [hd, mul_assoc, hd]
      · exact (dist_chord_left ..).le
      · exact (dist_chord_right ..).le
    rw [hh]
    exact (mul_le_mul_of_nonneg_left (h.chord_le _ _ t) hc.le).trans_eq (by ring)
  w_le f r hr := by
    let v : C(Circle, Y) := ⟨_, hg.continuous.comp f.continuous⟩
    rw [hg.map f v (fun _ => rfl)]
    exact (le_div_iff₀' hc).mp (h.w_le v _ fun z => (le_div_iff₀' hc).mpr (hr z))

end SubmeanCost

open Leakage Presentation MeasureTheory

-- convert integral bound to max bound. Separate to keep defeq checks cheap.
private lemma w_max {Z : Type*} [MetricSpace Z] [WSpace Z] (Φ : Z → Z → ℝ)
    (hc : Continuous (Function.uncurry Φ))
    (f : C(Circle, Z)) (hw : Φ (wCenter f) (wCenter f)
      ≤ ∫ z, Φ (f z) (f z) ∂circleMeasure)
    (a : ℝ) (h : ∀ z, Φ (f z) (f z) ≤ a) :
    Φ (wCenter f) (wCenter f) ≤ a := by
  have hi : Integrable (fun z => Φ (f z) (f z)) circleMeasure :=
    loop_integrable (hc.comp (f.continuous.prodMk f.continuous))
  exact hw.trans (by simpa using integral_mono hi (integrable_const a) h)

lemma submeanCost_of_eventuallyZeroLeakage [ShearLaws] {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
    {M V : ThermalReg w} {P : RowMaps E.cold} {f : PostMat ((GateSystem.pair M V))}
    {α : Type*} {U : Ultrafilter α} [UL.Free U] {o : α → E V}
    (hf : P.EventuallyZeroLeakage M f U o) :
    SubmeanCost (UL.base U o) (fun x => P.limitModeLeak M f x x) where
  nonneg x := hf.nonneg x x
  base := hf.base
  lip x y := by simpa only [max_self] using hf.lip x x y y
  chord_le x y := hf.chord x x y y
  w_le u := w_max _ hf.lipschitz.continuous u (hf.wCenter u u)

open EllipticReturn

variable {A : StateSpace} {X : Type} {ρ : Deck →* Equiv.Perm X} {Δ : A X → ℝ}

lemma SubmeanCost.probe {o : A X} (h : SubmeanCost o Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x) :
    Probe ρ Δ where
  invariant := hi
  w_le := h.w_le
  nonneg := h.nonneg
  lip x y := by
    have h' := h.lip y x
    rw [dist_comm] at h'
    rw [abs_le]
    constructor <;> linarith only [h', h.lip x y, dist_nonneg (x := x) (y := y)]
  chord_le x y t := by
    let r := max (Δ x) (Δ y)
    calc
      _ ≤ _ := h.chord_le x y t
      _ ≤ (1 - (t : ℝ)) * r + t * r := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr t.2.2))

          (mul_le_mul_of_nonneg_left (le_max_right ..) t.2.1)
      _ = r := by ring

variable [A.Buffered] [Alphabet X]

/-- A displacement estimate with a tail error gives the tangent bound at the maximal state. -/
lemma SubmeanCost.tangentBound (h : SubmeanCost (A.anchor X 1) Δ)
    (hi : ∀ (e : Equiv.Perm X), (∀ γ, Commute e (ρ γ)) → ∀ x, Δ (run e x) = Δ x)
    {s : ℝ} (hs : 0 < s)
    (hd : ∀ x, dist (run (ρ M) x) x ≤ 3 * Δ x + 36 * tailNorm (A.anchor X 1) x s) :
    Spinning ρ Δ where
  toProbe := h.probe hi
  spin x hx := by
    let o := A.anchor X 1
    intro ε hε
    obtain ⟨r, hr, hxr⟩ := hx.symm.exists_lt (show 0 < ε / 36 by positivity)
    let t : I := ⟨s / (r + s), by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by linarith only [hr])⟩
    have ht : (t:ℝ) * r ≤ s := by
      change s / (r + s) * r ≤ s
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hs.le
    refine ⟨t, div_pos hs (by positivity), ?_⟩
    have hc := h.chord_le o x t
    rw [h.base, mul_zero, zero_add] at hc
    calc
      _ ≤ _ := hd (chord o x t)
      _ ≤ 3 * (t * Δ x) + 36 * (t * (ε / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
          (mul_le_mul_of_nonneg_left ((tailNorm_antitone _ _ ht).trans ?_) (by norm_num))
        rw [tailNorm_chord]
        exact mul_le_mul_of_nonneg_left hxr.le t.2.1
      _ = _ := by ring

end OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Paths
section

/-!
# Paths for uniform elliptic calibration

Construct marked pairs in the compact region and paths that turn the
estimates for pairs into a bound on displacement around a loop.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation Circuit CAT Leakage Equiv Filter Return
open UpperHalfPlane
open scoped MatrixGroups Topology
open Real (exp)

lemma endpoints_ne : regionI ≠ regionTranslate := by
  intro h
  have g := congrArg (fun x : CompactRegion => (x.val : ℂ)) h
  simp [regionI, regionTranslate, coe_M_smul] at g

/-- Finite chains of short Euclidean steps in the compact region. -/
structure Steps (r : ℝ) (a b : CompactRegion) where
  n : ℕ
  v : ℕ → CompactRegion
  start : v 0 = a
  stop : v n = b
  short (i : ℕ) (hi : i < n) : dist ((v (i + 1)).val : ℂ) (v i).val < r

lemma steps {r : ℝ} (hr : 0 < r) (a b : CompactRegion) : Nonempty (Steps r a b) := by
  let K := Metric.closedBall (0 : ℂ) 4 ∩ {z : ℂ | 3 / 4 ≤ z.im}
  have inner (x : CompactRegion) : (x.val : ℂ) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr x.2.1, x.2.2⟩
  have cv : Convex ℝ K :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)
  obtain ⟨γ, inside⟩ := (cv.isPathConnected ⟨_, inner a⟩).joinedIn _ (inner a) _ (inner b)
  obtain ⟨t, h0, ht, ⟨n, hn⟩, short⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun (z : ℂ) => (Metric.isOpen_ball (x := z) (ε := r / 2)).preimage γ.continuous)
      (fun s _ => Set.mem_iUnion.mpr ⟨γ s, Set.mem_preimage.mpr (Metric.mem_ball_self (half_pos hr))⟩)
  let v (i : ℕ) : CompactRegion :=
    ⟨⟨γ (t i), lt_of_lt_of_le (by norm_num) (inside _).2⟩,
      mem_closedBall_zero_iff.mp (inside _).1, (inside _).2⟩
  refine ⟨n, v, Subtype.ext (UpperHalfPlane.ext ?_), Subtype.ext (UpperHalfPlane.ext ?_),
    fun i _ => ?_⟩
  · change γ (t 0) = _
    rw [h0, γ.source]
  · change γ (t n) = _
    rw [hn n le_rfl, γ.target]
  obtain ⟨z, hz⟩ := short i
  exact (dist_triangle_right _ _ z).trans_lt <| (add_lt_add
    (hz (Set.right_mem_Icc.mpr (ht i.le_succ)))
    (hz (Set.left_mem_Icc.mpr (ht i.le_succ)))).trans_eq (add_halves r)

lemma Lambda.mem {l : ℍ → ℂ} (h : Lambda l) (a : ℍ) : l a ∈ Meromorphic.Base rail :=
  (mem_base_rail _).mpr ⟨h.ne_zero a, h.ne_one a⟩

lemma Lambda.cover {l : ℍ → ℂ} (h : Lambda l) :
    IsQuotientCoveringMap (fun a : ℍ => (⟨l a, h.mem a⟩ : Meromorphic.Base rail)) Deck :=
  h.qcov _ mem_base_rail

/-- Geometry, fixed before temperature, site counts, mode counts, etc. -/
structure Shape where
  l : ℍ → ℂ
  lam : Lambda l
  S : Set SL(2, ℤ)
  finite : S.Finite
  one_mem : 1 ∈ S
  trip : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, HasReturnDisks l S H Y δ
  h : ℝ
  high : 4 ≤ h
  core (a : CompactRegion) : Meromorphic.Core rail h (l a)
  r : ℝ
  r_pos : 0 < r
  near (a : CompactRegion) (b : ℍ) (g : dist (b : ℂ) a.val < r) :
    Near lam.cover a b ∧ dist (l b) (l a) < exp (-1000 * h)
  there : Steps r regionI regionTranslate
  back  : Steps r regionTranslate regionI

lemma shape (ex : ExistsLambda) (tr : ReturnDisksAtScale) : Nonempty Shape := by
  obtain ⟨l, lam⟩ := ex
  obtain ⟨S, fin, one, trip⟩ := tr l lam
  obtain ⟨h, high, core⟩ :=
    ((eventually_ge_atTop 4).and (into_core (isCompact_region.image lam.continuous)
      (Set.image_subset_iff.mpr (fun x _ => lam.mem x)))).exists
  obtain ⟨r, hr, near⟩ := near_uniform lam.cover isEmbedding_coe.isInducing
    isCompact_region (Real.exp_pos (-1000 * h))
  exact ⟨l, lam, S, fin, one, trip, h, high, fun a => core _ ⟨a, a.2, rfl⟩,
    r, hr, fun a => near a a.2, (steps hr _ _).some, (steps hr _ _).some⟩

namespace Shape

/-- With η fixed, one can choose the short-call tolerance. With its strike t fixed,
choose second tolerance. With second strike and state radius fixed get return tolerance. -/
structure Rate (η t T B y ζ ε : ℝ) : Prop where
  short : y = η / 2
  eps_pos : 0 < ε
  quotas : ErrorBudget η t T (4 * B) (2 * ζ) (2 * ε) (2 * ε)

variable (s : Shape)

structure Geom (H Y δ : ℝ) : Prop where
  height : s.h ≤ H
  radius : exp (-H) < s.r
  trips : HasReturnDisks s.l s.S H Y δ

lemma geom_freq : ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L * H, s.Geom H Y δ := by
  intro δ hd
  obtain ⟨L, hL, tr⟩ := s.trip δ hd
  obtain ⟨M, g⟩ := eventually_atTop.mp
    (((eventually_ge_atTop L).and (eventually_ge_atTop s.h)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds s.r_pos)))
  obtain ⟨⟨hM, -⟩, -⟩ := g M le_rfl
  refine ⟨M, hL.trans hM, fun H hH Y hY => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := g H hH
  exact ⟨h₂, h₃, tr H h₁ Y ((mul_le_mul_of_nonneg_right hM (by linarith)).trans hY)⟩

def rules : Rules where
  S := s.S
  finite := s.finite
  one_mem := s.one_mem
  geom := s.Geom
  geom_freq := s.geom_freq
  returns g := g.trips.nonempty
  C := max (4 ^ s.there.n) (4 ^ s.back.n) * 10 ^ 6
  C_pos := by positivity
  rate := Rate
  rate_exists := by
    intro η hη
    refine ⟨η / 2, half_pos hη, fun t ht => ?_⟩
    obtain ⟨ζ, hζ, g⟩ := exists_errorBudget hη ht
    refine ⟨ζ / 2, half_pos hζ, fun T hT B hB => ?_⟩
    obtain ⟨τ, hτ, q⟩ := g T hT (4 * B) (by positivity)
    exact ⟨τ / 2, half_pos hτ, rfl, half_pos hτ, by simpa only [two_mul, add_halves]⟩

end Shape

variable {ι : Type} {w : ThermalScale ι}
variable {X : Type} [Alphabet X] {A : StateSpace} [A.Buffered]

/-- A marking for replicated registers, over the modular parameter. -/
structure CalibrationData (s : Shape) (P : Pattern w) (ρ : Deck →* Perm X) where
  cover : Curves.Cover rail
  deg_pos : 0 < cover.deg
  pt : ℍ → EndpointFamily cover (P.block X)
  z (a : ℍ) (i : ι) : (pt a i).z = s.l a
  mark (a : ℍ) (i : ι) : Set.range (pt a i).mark ⊆ Set.range (P.rep X ρ i)
  move {a b : ℍ} (g : Near s.lam.cover a b) (i : ι) : pt b i = (pt a i).move (s.l b)
  equivariant (g : Deck) (a : ℍ) (i : ι) :
    pt (g • a) i = (pt a i).shift (P.embedEquiv (ρ g) i)

open scoped Alphabet in
lemma rigging [Curves.Cover.RET] (s : Shape) (P : Pattern w) (ρ : Deck →* Perm X) :
    Nonempty (CalibrationData s P ρ) := by
  obtain ⟨b⟩ := exists_markedCover s.lam.cover ρ.rangeRestrict
  refine ⟨b.cover, b.deg_pos, fun a i => b.pt (P.rep X ρ.range.subtype i) a,
    fun _ _ => rfl, ?_, fun g i => b.move _ g, fun g a i => b.equivariant _ g a⟩
  intro a i
  rw [b.mark]
  rintro _ ⟨⟨_, d, rfl⟩, rfl⟩
  exact ⟨d, rfl⟩

variable {s : Shape} {P : Pattern w} {ρ : Deck →* Perm X}
variable {H Y δ η t T B y ζ ε : ℝ} {f : CompactRegion → A X}

namespace TileReturn

variable {S : Set SL(2, ℤ)} {a b : CompactRegion} {p : BoundaryRotation Deck} (r : TileReturn S H Y δ a b p)

def mask (P : Pattern w) (ρ : Deck →* Perm X) : Mask (P.block X) where
  good := {z | r.q z < 1 / 2}
  perm z := P.embedEquiv (ρ (p.g z))
  locally_eq z hz := by
    have ha := (r.good z hz).1
    filter_upwards [r.q.continuous.continuousAt.eventually (gt_mem_nhds hz),
      p.locally z (ha ▸ one_ne_zero)] with z' g g'
    exact ⟨g, by rw [g']⟩
  finite :=
    (p.finite.image (fun g => P.embedEquiv (ρ g))).subset
      (Set.image_subset_iff.mpr (fun z _ => ⟨_, ⟨z, rfl⟩, rfl⟩))

open MeasureTheory

lemma mask_failure : circleMeasure.real (r.mask P ρ).goodᶜ ≤ 2 * δ := by
  rw [show (r.mask P ρ).goodᶜ = {z | 1 / 2 ≤ r.q z} from Set.ext fun z =>
    (not_lt : ¬ r.q z < 1 / 2 ↔ _)]
  have h := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall r.nonneg)
    (r.q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (1 / 2)).trans r.mean
  linarith

end TileReturn

lemma Prepared.rules_rate
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f) :
    Shape.Rate η t T B y ζ ε :=
  pf.rate

lemma TileReturn.test {a b : CompactRegion} {p : BoundaryRotation Deck} (r : TileReturn s.S H Y δ a b p)
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f)
    {c : CompactRegion} {d : Bool} (g : (if d then f c else f a) = f b) :
    MarkedPair.test P (f a) (f c) (2 * B) ε (2 * ε) d (r.mask P ρ) := by
  refine ⟨fun z => ρ (p.g z), fun _ _ => rfl, r.mask_failure.trans ?_,
    p.boundary (fun u => run (ρ u)) (f a), ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left pf.small.le (by norm_num)
  · rw [g]
    exact (pf.move _ _ _ r).le
  · intro z
    rw [BoundaryRotation.boundary_apply, dist_chord_left, mul_assoc, two_mul]
    refine (mul_le_of_le_one_left dist_nonneg (p.a z).property.2).trans
      ((dist_triangle_right _ _ (A.anchor X 1)).trans
        (add_le_add (pf.bounded a).le ?_))
    rw [← A.run_anchor (ρ (p.g z)), dist_run]
    exact (pf.bounded a).le
  · intro z hz
    dsimp only
    rw [BoundaryRotation.boundary_apply, (r.good z hz).1, chord_one, dist_self]
    exact mul_nonneg pf.rules_rate.eps_pos.le (Real.sqrt_nonneg _)

namespace CalibrationData

variable (R : CalibrationData s P ρ)

/-- The marking is locally flat throughout the return disk. At its center the marking
lies over b and at good boundary points it lies over a up to rotation. -/
lemma voyage {a b : CompactRegion} {p : BoundaryRotation Deck} (g : s.Geom H Y δ)
    (r : ReturnDisk s.l s.S H Y δ a b p) {z : ℂ} (hz : s.l (r.τ 0) = z) :
    MarkedDisk H (s.l a) (R.pt a) (R.pt b) z (r.toTileReturn.mask P ρ) (s.l ∘ r.τ) where
  analytic := r.analytic
  start := hz
  base _ _ := s.lam.mem _
  away w hw := by rw [dist_eq_norm]; exact r.avoids w hw
  close w hw := by rw [dist_eq_norm]; exact r.near w hw
  lifted := by
    refine .of_forall fun i => ⟨fun w => R.pt (r.τ w) i, fun _ _ => R.z _ _,
      ?_, R.move ((s.near b (r.τ 0) (by
        rw [dist_eq_norm]; exact r.center.trans_lt g.radius)).1) _, ?_⟩
    · intro w hw
      have ct : ContinuousAt r.τ w :=
        isEmbedding_coe.isInducing.continuousAt_iff.mpr (r.hol w hw).continuousAt
      filter_upwards [ct.eventually (near_eventually s.lam.cover _)] with w' h
      exact R.move h _
    · intro w hw
      let a' : ℍ := (p.g w)⁻¹ • r.τ w
      have ha : Near s.lam.cover a a' :=
        (s.near a a' (by rw [dist_eq_norm]; exact (r.good w hw).2.trans_lt g.radius)).1
      have ha' : p.g w • a' = r.τ w := smul_inv_smul _ _
      dsimp only [Function.comp_apply]
      rw [← ha', R.equivariant, R.move ha, s.lam.invar (p.g w) a']
      rfl

lemma nearMarking (H : ℝ) (a : ℍ) : NearMarking H (s.l a) (R.pt a) :=
  .of_forall fun i => by rw [R.z, dist_self]; positivity

lemma mark_liftPerm (a : ℍ) (i : ι) :
    Set.range (R.pt a i).mark ⊆ Set.range (P.liftPerm X i) :=
  (R.mark a i).trans (by rintro _ ⟨g, rfl⟩; exact ⟨ρ g, rfl⟩)

/-- MarkedPair per pair; no small-step requirement here. -/
lemma markedPair (g : s.Geom H Y δ)
    (pf : Prepared s.rules P.k H Y δ η t T B y ζ ε ρ f)
    (a b : CompactRegion) :
    MarkedPair P H (s.l a) (s.l b) (R.pt a) (R.pt b) (f a) (f b) (2 * B) ε (2 * ε) where
  height := s.high.trans g.height
  coreX := (s.core a).mono g.height
  coreY := (s.core b).mono g.height
  nearX := R.nearMarking _ _
  nearY := R.nearMarking _ _
  start := .of_forall (R.mark_liftPerm _)
  stop  := .of_forall (R.mark_liftPerm _)
  fromX z hz hd := by
    rw [dist_eq_norm] at hz hd
    obtain ⟨p, r, hr⟩ := g.trips.trip a a z hz hd
    exact ⟨_, _, r.toTileReturn.test pf rfl, R.voyage g r hr⟩
  fromY z hz hd := by
    rw [dist_eq_norm] at hz hd
    obtain ⟨p, r, hr⟩ := g.trips.trip a b z hz hd
    exact ⟨_, _, r.toTileReturn.test pf rfl, R.voyage g r hr⟩

end CalibrationData

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Swap
section

/-!
# Displacement under a signed swap

A product of three rectangular shears exchanges the blocks. This identity
bounds the distance under the linear action by upper shear displacements.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open CAT Circuit Matrix Filter
open scoped Topology

theorem shear_product {R α β : Type*} [Ring R]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {g : Matrix β α R} {h : Matrix α β R} (he : InversePair g h) :
    Matrix.fromBlocks 1 g 0 1 * Matrix.fromBlocks 1 0 (-h) 1 * Matrix.fromBlocks 1 g 0 1 =
      Matrix.fromBlocks g 0 0 (-h) * (Equiv.sumComm β α).pmat R := by
  simp [fromBlocks_multiply, he.left, he.right, Equiv.mul_pmat]

namespace Microstates

variable [StateSpace.Facts] [Ready] [GLAction] {α β : Type}
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable (d : Microstates)

/-- Displacement at y ⊗ x of the upper gate of g. -/
def shearDist (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) : ℝ :=
  dist (d.gl (Matrix.fromBlocks 1 g 0 1) (d.tensor y x)) (d.tensor y x)

omit [GLAction] in
theorem shearDist_nonneg (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    0 ≤ d.shearDist g x y :=
  dist_nonneg

theorem shearDist_neg (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    d.shearDist (-g) x y = d.shearDist g x y := by
  unfold shearDist
  rw [← dist_gl d (.upper g), gl_gl d (.upper g), dist_comm]

theorem shearDist_lower (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β) :
    dist (d.gl (fromBlocks 1 0 g 1) (d.tensor x y)) (d.tensor x y) =
      d.shearDist g x y := by
  have E : fromBlocks 1 0 g 1 = (fromBlocks 1 g 0 1).submatrix
      (Equiv.sumComm α β) (Equiv.sumComm α β) := by
    simp
  rw [E, gl_submatrix d (.upper g), tensor_comm]
  nth_rewrite 1 [← tensor_comm d y x]
  change dist (d.reindex _ _) (d.reindex (Equiv.sumComm α β).symm _) = _
  rw [dist_reindex]
  rfl

theorem dist_gl_mul_self {A A' B B' : Matrix α α ℂ}
    (ha : InversePair A A') (hb : InversePair B B') (x : d.Pad α) :
    dist (d.gl (A * B) x) x ≤ dist (d.gl A x) x + dist (d.gl B x) x := by
  rw [gl_mul d ha hb, add_comm, ← dist_gl d ha (d.gl B x)]
  exact dist_triangle ..

theorem dist_gl_le_shearDist {g : Matrix β α ℂ} {h : Matrix α β ℂ}
    (he : InversePair g h) (x : d.Pad α) (y : d.Pad β) :
    dist (d.gl g x) y ≤ 2 * d.shearDist g x y + d.shearDist h y x := by
  have U := InversePair.upper g
  have L := InversePair.lower (-h)
  have H := (d.dist_gl_mul_self (U.mul L) U (d.tensor y x)).trans
    (add_le_add_left (d.dist_gl_mul_self U L (d.tensor y x)) _)
  rw [shear_product he, gl_mul d (he.fromBlocks he.symm.neg) (.pmat _), gl_pmat, tensor_comm,
      gl_tensor d he he.symm.neg, shearDist_lower, shearDist_neg] at H
  rw [two_mul, add_right_comm]
  refine le_trans ?_ H
  simpa only [splitGrade_tensor] using d.dist_leftGrade (d.tensor (d.gl g x) (d.gl (-h) y)) (d.tensor y x)

open StateSpace

theorem Realizes.shearDist {d : Microstates} (g : Matrix β α ℂ) {x : d.Pad α} {y : d.Pad β}
    {a b} (hx : Realizes a x) (hy : Realizes b y) :
    Tendsto (fun n => displacement (ComplexDigits.round gᵀ) (b n) (a n)) filt
      (𝓝 (d.shearDist g x y)) := by
  have ht := hy.tensor hx
  refine ((ht.gl_upper g).dist ht).congr (fun n => ?_)
  let e : (GateSystem.Gate (ComplexDigits (n+n) β × ComplexDigits (n+n) α) (ComplexDigits (n+n) (β ⊕ α))) := (ComplexDigits.binary (n+n) β α).toEquiv.symm
  let s := shear (ComplexDigits.round (n := n+n) gᵀ)
  have he : ((GateSystem.seq e (upGate n g))) = ((GateSystem.seq s e)) := by
    apply Equiv.ext
    intro i
    let e := (ComplexDigits.binary (n+n) β α).toEquiv.symm
    exact show e (s (e.symm (e i))) = e (s i) from by rw [e.symm_apply_apply]
  unfold busTensor displacement
  rw [← run_seq, he, run_seq, dist_run]

omit [StateSpace.Facts] [Ready] [GLAction] in
private theorem disp_le {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (b y : A X) (a x : A Y) :
    displacement f y x ≤ displacement f b a + 2 * (dist x a + dist y b) := by
  have ht := dist_triangle4 (run (shear f) ((Wiring.pack y x))) (run (shear f) ((Wiring.pack b a))) ((Wiring.pack b a)) ((Wiring.pack y x))
  rw [dist_run, dist_comm ((Wiring.pack b a))] at ht
  unfold displacement
  linarith only [ht, dist_pack_le y b x a]

/-- A finite shear estimate through larger radii controls the pad shear,
paying for any errors in approximating the pad states by embedded ones. -/
theorem shearDist_le {r : ℕ} (g : Matrix β α ℂ) (x : d.Pad α) (y : d.Pad β)
    {a : d.A (Board r α)} {b : d.A (Board r β)} {C : ℝ}
    (hc : ∀ᶠ n in filt, displacement (ComplexDigits.round gᵀ) (d.grow b n) (d.grow a n) ≤ C) :
    d.shearDist g x y ≤ C + 2 * (dist x.val (d.embed a) + dist y.val (d.embed b)) := by
  have hx := UL.Lim.dist x.realizes (d.lim_embed a)
  have hy := UL.Lim.dist y.realizes (d.lim_embed b)
  apply le_of_tendsto_of_tendsto (x.realizes.shearDist g y.realizes)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hx.add hy)))
  filter_upwards [hc] with n hn
  exact (disp_le ..).trans (add_le_add_left hn _)

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Uniformity
section

/-!
# Uniform calibration on replicated registers

A single choice of parameters works for every admissible thermal system.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation CAT Circuit Leakage

/-- Uniform calibration for every compatible choice of parameters. -/
def UniformCalibration : Prop :=
  ∃ R : Rules, ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
    [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
    pal.Tailed tailNorm → HasCalibration R A P.k

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearTest
section

/-!
# Maxwell test on the lower half of a register

The test controls unitary shear displacements on arbitrary numbers of
copies, relative to the square root of the number of copies. The upper
anchor extends a state from the lower half to the full register.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Circuit StateSpace Growth Filter
open scoped Matrix

namespace Microstates

variable (d : Microstates) {n : ℕ}

/-- Low-band state extends by hot digits. -/
def addTop (a : d.A (Line n)) : d.A (Board n Unit) :=
  d.splice rfl (run (ComplexDigits.unit _).toEquiv.symm a) (d.hot _)

/-- Shear test at finite level. -/
def Tests (a : d.A (Line n)) (B : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (g : Matrix J J ℂ), InversePair g gᴴ →
    let x : d.A (ComplexDigits n J) := packPi fun _ => a
    displacement (ComplexDigits.round g) x x ≤ B * √(Nat.card J)

end Microstates

namespace DigitScale

variable {ι : Type} (M : DigitScale ι)

def addHot (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) :
    StateFamily M.toScaledFamily (fun i => ComplexDigits (M.width i) Unit) :=
  fun i => (M.microstates i).addTop (a i)

/-- Test on every copy-count/unitary sequence. -/
def Tested (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) : Prop :=
  ∀ (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (g : ∀ i, Matrix (J i) (J i) ℂ), (∀ i, InversePair (g i) (g i)ᴴ) →
    M.eval (fun i =>
      let x : M.arena i (ComplexDigits (M.N i) (J i)) := packPi fun _ => a i
      displacement (ComplexDigits.round (g i)) x x ^ 2 / Fintype.card (J i)) = 0

private structure StirTest where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  g : Matrix J J ℂ
  unitary : InversePair g gᴴ

local instance fieldsch19831p0 : OAI.schProjectionType (@StirTest.finite) := @StirTest.finite
local instance fieldsch19831p1 : OAI.schProjectionType (@StirTest.dec) := @StirTest.dec

theorem Tested.uniform {M : DigitScale ι} {a} (h : M.Tested a) :
    ∃ b, M.toScale.Negligible b ∧ ∀ᶠ i in M.U, (M.microstates i).Tests (a i) (b i) := by
  have : Nonempty StirTest :=
    ⟨⟨Unit, 1, by rw [Matrix.conjTranspose_one]; exact .one⟩⟩
  let F (i : ι) (t : StirTest) : ℝ :=
    let x : M.arena i (ComplexDigits (M.N i) t.J) := packPi fun _ => a i
    displacement (ComplexDigits.round t.g) x x / √(Nat.card t.J)
  have hm (t : ι → StirTest) : M.toScale.Negligible fun i => F i (t i) := by
    unfold Scale.Negligible
    simp only [F, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card]
    exact h (fun i => (t i).J) (fun i => (t i).g) (fun i => (t i).unitary)
  obtain ⟨b, hb, he⟩ := Scale.negligible_uniform (.of_forall M.weight_pos) F hm
  refine ⟨b, hb, ?_⟩
  filter_upwards [he] with i hi
  intro J _ _ g hg x
  cases isEmpty_or_nonempty J
  · rw [Nat.card_of_isEmpty, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    letI : Subsingleton (GateSystem.pair (ComplexDigits (M.N i) J) (ComplexDigits (M.N i) J)) := inferInstanceAs (Subsingleton (ComplexDigits (M.N i) J × ComplexDigits (M.N i) J))
    exact (dist_eq_zero.mpr (Subsingleton.elim ..)).le
  · rw [← div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))]
    exact (le_abs_self _).trans (hi ⟨J, g, hg⟩)

end DigitScale

namespace Microstates

variable (d : Microstates) {n : ℕ}

theorem Tests.nonneg {d : Microstates} {a : d.A (Line n)} {B : ℝ} (h : d.Tests a B) : 0 ≤ B := by
  have he := h Unit 1 (by rw [Matrix.conjTranspose_one]; exact .one)
  dsimp only at he
  rw [Nat.card_unique, Nat.cast_one, Real.sqrt_one, mul_one] at he
  exact dist_nonneg.trans he

private theorem cold_disp {J : Type} [Fintype J] (g : Matrix J J ℂ) :
    let x : d.A (ComplexDigits n J) := packPi fun _ => d.cold (Line n)
    displacement (ComplexDigits.round g) x x = 0 := by
  simp only [cold, displacement, ← anchor_pi, ← anchor_prod, run_anchor, dist_self]
  erw [run_anchor, dist_self]

theorem tests_cold : d.Tests (d.cold (Line n)) 0 := by
  intro J _ _ g _ x
  rw [zero_mul]
  exact (d.cold_disp _).le

end Microstates

theorem DigitScale.tested_cold {ι : Type} (M : DigitScale ι) :
    M.Tested fun i => (M.microstates i).cold _ := by
  intro J _ _ g _
  refine Eq.trans ?_ M.eval_zero
  apply congrArg
  funext i
  dsimp
  have h := (M.microstates i).cold_disp (n := M.N i) (g i)
  dsimp only at h
  erw [h]
  simp

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.FiniteShear
section

/-!
# Finite shear lemma

Lengthening a band of digits, padded out with cold below and hot above,
maintains shear displacement bounds for rounded matrix shears. In m wires
for a contraction, the loss is $O(T\sqrt{m})$ independent of band widths.
This uniformity in m is important to us for Maxwell lifting.

Peel gives the estimate against a spliced destination. Here we also peel
the source, splitting the control vector expression across bands.
The rounding errors are handled with entropy bounds in L².
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit
open scoped Matrix Matrix.Norms.L2Operator

namespace Microstates.FiniteShear

private theorem snd {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (x : A X) (y : A Y) (z : A Z) (f : Y → Z) :
    displacement (fun i => f i.2) ((Wiring.pack x y)) z = displacement f y z := by
  have h : ((GateSystem.seq (shear (fun i => f i.2)) assocG) : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair X Y))) Z) (GateSystem.pair X (GateSystem.pair Y Z)))) =
      (GateSystem.seq assocG (GateSystem.par idG (shear f))) :=
    Equiv.ext fun _ => rfl
  unfold displacement
  rw [← dist_run assocG, ← run_seq, h, run_seq, run_assoc, run_par, run_id, dist_pack_left]

private theorem fst {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (x : A X) (y : A Y) (z : A Z) (f : X → Z) :
    displacement (fun i => f i.1) ((Wiring.pack x y)) z = displacement f x z := by
  rw [← run_swap y x, displacement_run_source]
  exact snd ..

variable {α : Type} {p q r n : ℕ}

private theorem rd_step (x y : ℝ) :
    Bits.rd n (x + y) =
      Bits.rd n x + Bits.rd n y + Bits.rd n (Int.fract x + Int.fract y) := by
  conv_lhs => rw [← Int.floor_add_fract x, ← Int.floor_add_fract y, add_add_add_comm]
  simp [Bits.rd, ← Int.cast_add]

private def grain (x : α → ℂ) : α → ℂ := fun i =>
  ⟨Int.fract (x i).re, Int.fract (x i).im⟩

private theorem rd_grain (x y : α → ℂ) :
    ComplexDigits.rd n (x + y) =
      ComplexDigits.rd n x + ComplexDigits.rd n y + ComplexDigits.rd n (grain x + grain y) :=
  funext fun _ => Prod.ext (rd_step ..) (rd_step ..)

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

private theorem h_rd {X : Type} [Alphabet X] (n : ℕ) (f : X → ℂ) :
    shannon (fun i => Line.rd n (f i)) ≤ 8 + (unif X).avg (fun i => ‖f i‖ ^ 2) := by
  have h := PhaseTest.H_cell (unif X) f 2 (R := 1) le_rfl
  norm_num [PhaseTest.cell] at h
  exact le_trans (shannon_mono (.of_comp
    (g := fun i : ℤ × ℤ => ((↑i.1, ↑i.2) : Line n)))) h

variable [Fintype α]

private theorem h_read {X : Type} [Alphabet X] (n : ℕ) (f : X → α → ℂ)
    (hf : ∀ i, ∑ a, ‖f i a‖ ^ 2 ≤ 16 * Nat.card α) :
    shannon (fun i => ComplexDigits.rd n (f i)) ≤ 2 * (16 * Nat.card α) := by
  refine ((unif X).H_pi_le _).trans
    ((Finset.sum_le_sum (fun a _ => h_rd n (fun i => f i a))).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Law.avg_sum _ _ (fun i a => ‖f i a‖ ^ 2), ← Nat.card_eq_fintype_card]
  refine (add_le_add (le_refl _) ((unif X).avg_le fun i _ => hf i)).trans ?_
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.card α)]

private theorem sq_small (v : α → ℂ) (hv : ∀ a, ‖v a‖ ≤ 4) :
    ∑ a, ‖v a‖ ^ 2 ≤ 16 * Nat.card α := by
  refine (Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hv a) 2)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

private theorem norm_rect (z : ℂ) (hr : z.re ∈ Set.Ico 0 1) (hi : z.im ∈ Set.Ico 0 1) :
    ‖z‖ ≤ 2 :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by
    rw [abs_of_nonneg hr.1, abs_of_nonneg hi.1]
    linarith [hr.2, hi.2])

omit [Fintype α] in
private theorem grain_small (x : α → ℂ) (a : α) : ‖grain x a‖ ≤ 2 :=
  norm_rect _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

variable (d : Microstates) [StateSpace.Facts]

private theorem price {X : Type} [Alphabet X] {x : d.A X} {y : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Upper d.hi y)
    (f : X → α → ℂ) (hf : ∀ i, ∑ a, ‖f i a‖ ^ 2 ≤ 16 * Nat.card α) :
    displacement (fun i => ComplexDigits.rd n (f i)) x y ≤
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  refine (d.disp_bound hx hy _ _ (h_read n f hf)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]
  rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

private theorem price_sum {X Y : Type} [Alphabet X] [Alphabet Y]
    {x : d.A X} {y : d.A Y} {z : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z)
    (f : X → α → ℂ) (g : Y → α → ℂ) :
    displacement (fun i => ComplexDigits.rd n (f i.1 + g i.2)) ((Wiring.pack x y)) z ≤
      displacement (fun i => ComplexDigits.rd n (f i)) x z +
      displacement (fun i => ComplexDigits.rd n (g i)) y z +
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  erw [funext (fun i : X × Y => rd_grain (n := n) (f i.1) (g i.2))]
  refine (displacement_add ..).trans (add_le_add ((displacement_add ..).trans ?_)
    (price d (hx.pack hy) hz _ ?_))
  · rw [← fst x y z, ← snd x y z] <;> exact le_rfl
  · intro i
    exact sq_small _ fun a => (norm_add_le ..).trans
      ((add_le_add (grain_small ..) (grain_small ..)).trans (by norm_num))

omit [StateSpace.Facts] [Fintype α] in
private theorem value_pair (h : n = p + q) (x : ComplexDigits p α) (y : ComplexDigits q α) :
    ComplexDigits.value ((ComplexDigits.chart p q h α).symm (x,y)) =
      ComplexDigits.value x + (2 ^ p : ℝ) • ComplexDigits.value y := by
  funext a
  apply Complex.ext
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul,
      ComplexDigits.value, Line.value_re]
    exact_mod_cast Bits.chart_symm_val p q h ((x a).1, (y a).1)
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul,
      ComplexDigits.value, Line.value_im]
    exact_mod_cast Bits.chart_symm_val p q h ((x a).2, (y a).2)

variable (g : Matrix α α ℂ)

/-- Rounded shear cost with distinct source/target widths and a scalar. -/
private def fare (c : ℝ) (x : d.A (ComplexDigits p α)) (y : d.A (ComplexDigits q α)) : ℝ :=
  displacement (fun i => ComplexDigits.rd q (g *ᵥ (c • ComplexDigits.value i))) x y

private theorem fare_source (h : r = p + q) (c : ℝ) {x : d.A (ComplexDigits p α)}
    {y : d.A (ComplexDigits q α)} {z : d.A (ComplexDigits n α)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z) :
    fare d g c (d.splice h x y) z ≤
      fare d g c x z + fare d g (c * 2 ^ p) y z +
      24 * (d.hi - d.lo) * √(Nat.card α) := by
  unfold fare splice
  rw [displacement_run_source]
  have hv (i : ComplexDigits p α × ComplexDigits q α) := value_pair h i.1 i.2
  simp only [Prod.mk.eta] at hv
  simp_rw [hv, smul_add, smul_smul, Matrix.mulVec_add]
  exact price_sum d hx hy hz (fun i => g *ᵥ (c • ComplexDigits.value i))
    (fun i => g *ᵥ ((c * 2 ^ p) • ComplexDigits.value i))

private theorem fare_hot (c : ℝ) {y : d.A (ComplexDigits q α)} (hy : Upper d.hi y) :
    fare d g c (d.hot (ComplexDigits p α)) y = 0 :=
  d.free (lower_anchor d.A _) hy _

omit [StateSpace.Facts] in
private theorem fare_cut (h : p + q ≤ n)
    (x : d.A (ComplexDigits n α)) (y : d.A (ComplexDigits q α)) :
    displacement (fun i => ComplexDigits.cut p q (ComplexDigits.round g i)) x y =
      fare d g (2 ^ p)⁻¹ x y := by
  unfold fare ComplexDigits.round
  congr 1
  funext i a
  simp only [ComplexDigits.cut, ComplexDigits.rd, Line.cut_rd h, Matrix.mulVec_smul, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
    div_eq_inv_mul]

omit [StateSpace.Facts] in
private theorem fare_one (x y : d.A (ComplexDigits p α)) :
    fare d g 1 x y = displacement (ComplexDigits.round g) x y := by
  simp only [fare, one_smul]
  rfl

variable [DecidableEq α]

private theorem fare_small (hg : ‖g‖ ≤ 1)
    {x : d.A (ComplexDigits p α)} {y : d.A (ComplexDigits q α)}
    (hx : Lower d.lo x) (hy : Upper d.hi y) :
    fare d g (2 ^ p)⁻¹ x y ≤ 24 * (d.hi - d.lo) * √(Nat.card α) := by
  apply price d hx hy
  intro i
  refine ((Matrix.l2_opNorm_le_iff_sq zero_le_one).mp hg _).trans ?_
  rw [one_pow, one_mul]
  refine sq_small _ fun a => ?_
  change ‖((2 ^ p : ℝ)⁻¹) • (i a).value‖ ≤ _
  rw [← Line.frac_eq]
  exact (norm_rect _ (Bits.frac_mem _) (Bits.frac_mem _)).trans (by norm_num)

theorem bound (hg : ‖g‖ ≤ 1)
    (h : n = p + r + q) {x y : d.A (ComplexDigits r α)}
    (hx : Lower d.lo x) (hy : d.Capped y) :
    displacement (ComplexDigits.round g) (d.extendDigits p q h x) (d.extendDigits p q h y) ≤
      displacement (ComplexDigits.round g) x y + 132 * (d.hi - d.lo) * √(Nat.card α) := by
  refine (d.displacement_extendDigits (d.lower_extendDigits h hx) hy h _).trans ?_
  have l := d.caps_cold (ComplexDigits p α)
  have u := d.caps_hot (ComplexDigits q α)
  have l' : Lower _ _ := d.lower_splice rfl l.lower hx
  rw [fare_cut d g (show p+r ≤ n by omega), fare_cut d g (show p+r+q ≤ n by omega)]
  refine le_trans (add_le_add (add_le_add
    (fare_source d g h _ l' u.lower hy.upper)
    (fare_source d g h _ l' u.lower u.upper)) le_rfl) ?_
  rw [fare_hot d g _ hy.upper, fare_hot d g _ u.upper, add_zero, add_zero]
  refine le_trans (add_le_add (add_le_add
    (add_le_add (fare_source d g rfl _ l.lower hx hy.upper) le_rfl)
    (add_le_add (fare_small d g hg l' u.upper) le_rfl)) le_rfl) ?_
  rw [inv_mul_cancel₀ (by positivity), fare_one]
  linear_combination fare_small d g hg l.lower hy.upper

end Microstates.FiniteShear

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Displacement
section

/-!
# Tangent displacement from leakage

Approximate a return and its inverse by matrices. A tail bound controls displacement
along a radius, giving a tangent estimate from the larger of the two leakage bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Presentation CAT Filter PathCalibration
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}

namespace Leakage.RowMaps

variable [ShearLaws]
variable {M V : ThermalReg w} {P : RowMaps E.cold}
  {α : Type*} {U : Ultrafilter α} {o : α → E V}
  {f g : PostMat ((GateSystem.pair M V))}

lemma EventuallyZeroLeakage.invariant (hf : P.EventuallyZeroLeakage M f U o) (bf : Moderate w f)
    (d : (GateSystem.Gate V V))
    (h : ∀ᶠ i in w.U, Commute (((GateSystem.par (idG (A := M)) d)).mat i) (f i))
    {x x' : UL U o}
    (hx : UL.Lim (fun n => run d (x.rep n)) x') :
    P.limitModeLeak M f x' x' = P.limitModeLeak M f x x := by
  apply tendsto_nhds_unique (hf.tendsto hx hx)
  refine (hf.rep x x).congr fun n => ?_
  have a := (P.law.equiv ((GateSystem.par idG d)) ((GateSystem.par idG d))
    ((Wiring.pack (E.cold M) (x.rep n))) ((Wiring.pack (E.cold M) (x.rep n))) bf bf h).symm
  rw [run_par, run_id] at a
  exact a

variable {band : ∀ i, Band (V i)}

omit [ShearLaws] in
lemma eventuallyZeroLeakage_of_safe (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (band i) (f i)) :
    P.EventuallyZeroLeakage M f U o :=
  safe.mono fun _ h => h M f hf bf

variable [E.Buffered]

lemma BandInvariant.perturb {base : E V} (safe : P.BandInvariant band base)
    (tail : P.Tailed tailNorm)
    {s : ℝ} (hs : 0 ≤ s) (h : ExpApprox w f g (-(2 * s)))
    (hf : ∀ᶠ i in w.U, InBand (band i) (f i))
    (hg : ∀ᶠ i in w.U, InBand (band i) (g i))
    (x y : E V) : P.modeLeak M g x y ≤ P.modeLeak M f x y +
      12 * max (tailNorm base x s) (tailNorm base y s) := by
  refine leak_perturb P tail _ _ ((Wiring.pack (E.cold M) base)) hs ?_ ?_
    h.left.moderate h.right.moderate ?_
  · rw [tailNorm_pack_left, tailNorm_comm]; exact le_max_left ..
  · rw [tailNorm_pack_left]; exact le_max_right ..
  · refine safe M _ ((h.symm.error.scale _).mono (by rw [add_neg_cancel])) ?_
    filter_upwards [hf, hg] with i hfi hgi
    exact (hgi.sub hfi).smul _

section

variable [TightFix E]
  (tail : P.Tailed tailNorm) (d : (GateSystem.Gate V V))
variable
  (mf : ∀ᶠ i in w.U, InBand (band i) (((GateSystem.par (idG (A := M)) d)).mat i))
  (mg : ∀ᶠ i in w.U, InBand (band i) (((GateSystem.par (idG (A := M)) d)).back i))
  (bf : ∀ᶠ i in w.U, InBand (band i) (f i))
  (bg : ∀ᶠ i in w.U, InBand (band i) (g i))
include tail mf mg bf bg

lemma BandInvariant.displacement {base : E V} (safe : P.BandInvariant band base)
    {s : ℝ} (hs : 0 ≤ s) (hf : ExpApprox w f ((GateSystem.par (idG (A := M)) d)).mat (-(2 * s)))
    (hg : ExpApprox w g ((GateSystem.par (idG (A := M)) d)).back (-(2 * s))) (x : E V) :
    dist (run d x) x ≤
      3 * max (P.modeLeak M f x x) (P.modeLeak M g x x) + 36 * tailNorm base x s := by
  let z := (Wiring.pack (E.cold M) x)
  let r := max (P.modeLeak M f x x) (P.modeLeak M g x x)
  have h₁ : P.leak z z ((GateSystem.par (idG (A := M)) d)).mat ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hf bf mf x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_left ..) le_rfl)
  have h₂ : P.leak z z ((GateSystem.par (idG (A := M)) d)).back ≤ r + 12 * tailNorm base x s := by
    have h := safe.perturb tail hs hg bg mg x x
    rw [max_self] at h
    exact h.trans (add_le_add (le_max_right ..) le_rfl)
  change _ ≤ 3 * r + _
  calc
    _ = dist (run ((GateSystem.par (idG (A := M)) d)) z) z := by unfold z; rw [run_par, run_id, dist_pack_left]
    _ ≤ _ := dist_run_le_leak P z ((GateSystem.par (idG (A := M)) d)) hf.right.moderate hg.right.moderate
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂).trans_eq (by ring)

lemma ul_displacement
    (safe : ∀ᶠ n in (U : Filter α), P.BandInvariant band (o n))
    (hf : ExpClose w f ((GateSystem.par (idG (A := M)) d)).mat) (hg : ExpClose w g ((GateSystem.par (idG (A := M)) d)).back) :
    ∃ s > (0 : ℝ), ∀ (x x' : UL U o), UL.Lim (fun n => run d (x.rep n)) x' →
      dist x' x ≤ 3 * max (P.limitModeLeak M f x x) (P.limitModeLeak M g x x)
        + 36 * tailNorm (UL.base U o) x s := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  let s := -(max r t) / 2
  have hs : 0 < s := half_pos (neg_pos.mpr (max_lt hr ht))
  refine ⟨s, hs, fun x _ hx => ?_⟩
  have hc : max r t ≤ -(2 * s) := le_of_eq (by dsimp only [s]; ring)
  have h₁ := (eventuallyZeroLeakage_of_safe safe hf.left bf).rep x x
  have h₂ := (eventuallyZeroLeakage_of_safe safe hg.left bg).rep x x
  refine le_of_tendsto_of_tendsto (hx.dist x.lim_rep)
    (((h₁.max h₂).const_mul 3).add ((UL.lim_base.tailNorm x.lim_rep s).const_mul 36)) ?_
  filter_upwards [safe] with n hn
  exact hn.displacement tail d mf mg bf bg hs.le (hf.mono ((le_max_left ..).trans hc))
    (hg.mono ((le_max_right ..).trans hc)) _

end

end Leakage.RowMaps

namespace LengthTransfer

open Leakage EllipticReturn

variable {P : Pattern w} {B : Broadcast} {A : StateSpace}
    {X : Type} [Alphabet X]

/-- Scaled maximum of the leakage for the return and its inverse. -/
def delta (T : Transmission E P B A) (pal : RowMaps E.cold)
    (L : ThermalReg w) (f g : PostMat ((GateSystem.pair L (P.block X)))) (x : A X) : ℝ :=
  √(Real.log P.k) * max (pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x))
    (pal.limitModeLeak L g (T.stone 1 x) (T.stone 1 x))

variable [CauchyBound] [TightFix E]

lemma eventually_bandInvariant (P : Pattern w) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), pal.BandInvariant (fun i => imageBand (P.rep X ρ i))
      (P.crust E X 1 n) :=
  (Broadcast.eventually_bottom 1).mono fun _ => P.ghz_safe pal X ρ

lemma eventuallyZeroLeakage_delta (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat ((GateSystem.pair L (P.block X))))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i)) :
    pal.EventuallyZeroLeakage L f (hyperfilter ℕ) (P.crust E X 1) :=
  RowMaps.eventuallyZeroLeakage_of_safe (eventually_bandInvariant P pal ρ) hf bf

variable [ShearLaws]

private lemma invariant (T : Transmission E P B A) (pal : RowMaps E.cold)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f : PostMat ((GateSystem.pair L (P.block X))))
    (hf : Bound w f 0) (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (e : Equiv.Perm X) (he : ∀ γ, Commute e (ρ γ)) (x : A X) :
    pal.limitModeLeak L f (T.stone 1 (run e x)) (T.stone 1 (run e x)) =
      pal.limitModeLeak L f (T.stone 1 x) (T.stone 1 x) :=
  (eventuallyZeroLeakage_delta pal ρ L f hf bf).invariant hf.moderate (P.embed e)
    (bf.mono fun i => P.modeEmbed_commute L ρ e he i)
    (T.lim_stone_run (T.stone 1 x).lim_rep e)

lemma tangentBound_delta [E.Buffered] [B.Buffered] [A.Buffered]
    (T : Transmission E P B A) [T.Buffered]
    (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
    (ρ : Deck →* Equiv.Perm X) (L : ThermalReg w) (f g : PostMat ((GateSystem.pair L (P.block X))))
    (hf : ExpClose w f (P.modeEmbed L (ρ M)).mat)
    (hg : ExpClose w g (P.modeEmbed L (ρ M⁻¹)).mat)
    (bf : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (f i))
    (bg : ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (g i)) :
    Spinning ρ (delta T pal L f g) := by
  have pos := Real.sqrt_pos.mpr P.log_pos
  have toll : SubmeanCost (A.anchor X 1) (delta T pal L f g) :=
    ((submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L f hf.left bf)).sup
      (submeanCost_of_eventuallyZeroLeakage (eventuallyZeroLeakage_delta pal ρ L g hg.left bg))).pull pos
      (T.stone_anchor X 1) (T.dist_stone 1) (T.wMap_stone 1)
  have mg := P.modeEmbed_image L ρ M⁻¹
  rw [map_inv] at hg mg
  obtain ⟨s, hs, hd⟩ := RowMaps.ul_displacement tail (P.embed (ρ M))
    (.of_forall (P.modeEmbed_image L ρ M)) (.of_forall mg) bf bg (eventually_bandInvariant P pal ρ) hf hg
  apply toll.tangentBound _ (mul_pos hs pos)
  · intro x
    rw [← T.dist_stone 1, delta, ← T.tailNorm_stone 1, T.stone_anchor]
    have h := hd _ _ (T.lim_stone_run (T.stone 1 x).lim_rep (ρ M))
    exact (mul_le_mul_of_nonneg_right h pos.le).trans_eq (by ring)
  · intro e he x
    rw [delta, delta, invariant T pal ρ L f hf.left bf e he,
      invariant T pal ρ L g hg.left bg e he]

end LengthTransfer
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Unitary
section

/-!
# Unitary displacement from the lower shear test

The shear bound and the approximation error control displacement on
arbitrary numbers of copies, with a factor of the square root of that number.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

namespace Microstates
open Circuit StateSpace Matrix
open scoped Matrix.Norms.L2Operator

variable (d : Microstates) {n : ℕ} {J : Type} [Fintype J]

open Circuit.BundleLabels in
theorem tensorFamily_addTop (a : J → d.A (Line n)) :
    digitTensorScalars (fun j => d.addTop (a j)) = d.splice rfl (packPi a) (d.hot _) := by
  apply label_injective
  simp only [digitTensorScalars, addTop, splice, hot, label_run, label_packPi, label_pack_product, label_pack,
    Finset.prod_mul_distrib]
  have e : d.A.anchor (ComplexDigits n J) d.hi = digitTensorScalars (fun _ => d.hot (ComplexDigits n Unit)) := by
    rw [digitTensorScalars]
    unfold hot
    rw [← anchor_pi, run_anchor]
  erw [e, digitTensorScalars, label_run, label_packPi]
  rfl

variable [DecidableEq J]

private theorem short {g : Matrix J J ℂ} (hg : InversePair g gᴴ) : ‖g‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hg.left, one_pow]
  exact l2_opNorm_one_le

variable [Facts] [Ready] [GLAction] {d} {a : d.A (Line n)} {B : ℝ}

private theorem shearDist_tensorFamily_le (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit)
    {g : Matrix J J ℂ} (hg : InversePair g gᴴ) :
    let y := d.tensorScalars fun _ : J => x
    d.shearDist g y y ≤
      (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a))) * √(Nat.card J) := by
  intro y
  let b := digitTensorScalars fun _ : J => d.addTop a
  have e : dist y.val (d.embed b) =
      dist x.val (d.embed (d.addTop a)) * √(Nat.card J) := by
    rw [dist_comm, dist_comm x.val,
      ← sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))]
    simp only [y, b, sq_embed_tensorScalars, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card]
    exact mul_comm ..
  have hg' : InversePair gᵀ gᵀᴴ := hg.transpose
  let z := packPi fun _ : J => a
  have hz : d.Capped z := (caps_packPi ..).mpr ⟨d.ok, fun _ => hc⟩
  refine (d.shearDist_le g y y (a := b) (b := b)
    (C := B * √(Nat.card J) + 132 * (d.hi - d.lo) * √(Nat.card J)) ?_).trans_eq (by rw [e]; ring)
  filter_upwards [eventually_large n] with m hm
  dsimp only [b]
  rw [tensorFamily_addTop, grow_half d hm]
  exact (FiniteShear.bound d _ (short hg') _ hz.lower hz).trans
    (add_le_add (ht J _ hg') le_rfl)

theorem Tests.dist_tensorFamily (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit)
    {g : Matrix J J ℂ} (hg : InversePair g gᴴ) :
    let y := d.tensorScalars fun _ : J => x
    dist (d.gl g y) y ≤
      3 * (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a))) *
        √(Nat.card J) := by
  intro y
  have h : InversePair gᴴ gᴴᴴ := by rw [conjTranspose_conjTranspose]; exact hg.symm
  refine (d.dist_gl_le_shearDist hg y y).trans ?_
  linear_combination 2 * shearDist_tensorFamily_le ht hc x hg + shearDist_tensorFamily_le ht hc x h

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.UniformBounds
section

/-!
# Uniform elliptic calibration

Compose the approximations along a pair of paths in the compact region
and apply a permutation at one endpoint. The marked pairs give bounds
on each edge, and the total error controls displacement around the loop.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation Circuit CAT Leakage Equiv Filter PathCalibration
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w}
variable {s : Shape} {X : Type} [Alphabet X] {ρ : Deck →* Perm X}

namespace CalibrationData

variable (R : CalibrationData s P ρ)
variable (D : ι → ℕ) [∀ i, NeZero (D i)]

def edge (a b : CompactRegion) : PostMat ((GateSystem.pair (mode w D) (P.block X))) :=
  fun i => Meromorphic.exactTransport (R.pt a i) (R.pt b i) (D i)

variable {a b : CompactRegion}

def path (S : Steps s.r a b) : PostMat ((GateSystem.pair (mode w D) (P.block X))) :=
  fun i => ((List.range S.n).reverse.map fun j => R.edge D (S.v j) (S.v (j+1)) i).prod

def plus : PostMat ((GateSystem.pair (mode w D) (P.block X))) :=
  fun i => R.path D s.back i * (P.modeEmbed _ (ρ M)).mat i

def minus : PostMat ((GateSystem.pair (mode w D) (P.block X))) :=
  fun i => (P.modeEmbed _ (ρ M⁻¹)).mat i * R.path D s.there i

section band

variable (sheetTransport : Meromorphic.TransportEstimates.{0})
include sheetTransport

lemma path_band (S : Steps s.r a b) (i : ι) :
    InBand (imageBand (P.rep X ρ i)) (R.path D S i) := by
  refine List.prod_induction (InBand _) (fun _ _ => InBand.image_mul)
    (InBand.image_one _) ?_
  intro v hv
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv
  exact imageBand.exactTransport sheetTransport R.deg_pos (R.mark _ _) (R.mark _ _) (D i)

lemma plus_band :
    ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (R.plus D i) :=
  .of_forall fun i => (R.path_band D sheetTransport _ i).image_mul (P.modeEmbed_image _ ρ _ i)

lemma minus_band :
    ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (R.minus D i) :=
  .of_forall fun i => (P.modeEmbed_image _ ρ _ i).image_mul (R.path_band D sheetTransport _ i)

end band

variable {D} {η H : ℝ}

section tracing

variable (sheetTransport : Meromorphic.TransportEstimates.{0}) (tune : Tuned w D η H)
include sheetTransport tune

lemma edge_traces (d : dist (b.val : ℂ) a.val < s.r) :
    ExpClose w (R.edge D a b) (fun _ => 1) := by
  obtain ⟨near, short⟩ := s.near a b d
  have hh : 1 ≤ s.h := (by norm_num : (1 : ℝ) ≤ 4).trans s.high
  have neg : -s.h * η / H < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) tune.1) tune.2.1
  refine ExpClose.of_error neg (bound_one w)
    (tune.short_bound sheetTransport R.deg_pos hh (.of_forall fun i => ?_)
      (.of_forall fun i => ?_) (.of_forall fun i => ?_))
  · rw [R.z]
    exact s.core a
  · rw [R.z, R.z]
    exact short.le
  · rw [R.z]
    exact (R.move near _).symm

lemma path_traces (S : Steps s.r a b) :
    ExpClose w (R.path D S) (fun _ => 1) := by
  have traces := expClose_prod (List.range S.n).reverse (fun j hj =>
    R.edge_traces sheetTransport tune (S.short j (List.mem_range.mp (List.mem_reverse.mp hj))))
  refine traces.congr (.of_forall fun _ => rfl) (.of_forall fun i => ?_)
  apply List.prod_eq_one
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  rfl

lemma plus_traces :
    ExpClose w (R.plus D) (P.modeEmbed _ (ρ M)).mat := by
  simpa only [one_mul] using! (R.path_traces sheetTransport tune s.back).mul
    (ExpClose.refl (P.modeEmbed_bound _ (ρ M)))

lemma minus_traces :
    ExpClose w (R.minus D) (P.modeEmbed _ (ρ M⁻¹)).mat := by
  simpa only [mul_one] using! (ExpClose.refl (P.modeEmbed_bound _ (ρ M⁻¹))).mul
    (R.path_traces sheetTransport tune s.there)

end tracing

variable {E : ThermalSystem w} {B : Broadcast} {A : StateSpace}
variable [CauchyBound] [TightFix E] [HasHol E] [E.Buffered] [B.Buffered] [A.Buffered]
variable (diskCalibration : DiskCalibration)
variable {T : Transmission E P B A} [T.Buffered]
variable (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
variable {Y δ t T' B₀ y ζ ε : ℝ} (tune : Tuned w D η H) (geo : s.Geom H Y δ)
variable {f : CompactRegion → A X} (pf : Prepared s.rules P.k H Y δ η t T' B₀ y ζ ε ρ f)

section leaks
include diskCalibration tail tune geo pf

lemma edge_leak {xx yy : ℕ → E (P.block X)}
    (hx : UL.Lim xx (T.stone 1 (f a))) (hy : UL.Lim yy (T.stone 1 (f b))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (R.edge D a b) (xx n) (yy n) ≤ 10^6 * η := by
  have wf : MarkedPair P H (s.l a) (s.l b) (R.pt a) (R.pt b) (f a) (f b)
      (4 * B₀ / 2) (2 * ε / 2) (2 * ε) := by
    rw [show 4 * B₀ / 2 = 2 * B₀ by ring, show 2 * ε / 2 = ε by ring]
    exact R.markedPair geo pf a b
  refine (wf.bound diskCalibration R.deg_pos T pal tail pf.rules_rate.quotas ?_ ?_ hx hy).mono
    fun n h => h tune wf.nearX.drift wf.nearY.drift
  · rw [← pf.rules_rate.short]
    exact (pf.fee a).le
  · rw [show 2 * ζ / 2 = ζ by ring]
    exact (pf.fee' a).le

variable [ShearLaws]

lemma path_leak (sheetTransport : Meromorphic.TransportEstimates.{0}) (S : Steps s.r a b)
    {x : CompactRegion → ℕ → E (P.block X)} (hx : ∀ c, UL.Lim (x c) (T.stone 1 (f c))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (R.path D S) (x a n) (x b n) ≤ 4 ^ S.n * (10^6 * η) := by
  have edges : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ Set.Iio S.n,
      pal.modeLeak (mode w D) (R.edge D (S.v j) (S.v (j+1)))
        (x (S.v j) n) (x (S.v (j+1)) n) ≤ 10^6 * η :=
    (eventually_all_finite (Set.finite_Iio _)).mpr fun _ _ =>
      R.edge_leak diskCalibration pal tail tune geo pf (hx _) (hx _)
  filter_upwards [edges] with n hn
  have h := leak_range pal (fun j => (Wiring.pack (E.cold (mode w D)) (x (S.v j) n))) S.n
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^6) tune.1.le)
    (fun j => R.edge D (S.v j) (S.v (j+1)))
    (fun j hj => (R.edge_traces sheetTransport tune (S.short j hj)).left.moderate) hn
  rw [S.start, S.stop] at h
  exact h

lemma loop_leak (sheetTransport : Meromorphic.TransportEstimates.{0})
    {x : CompactRegion → ℕ → E (P.block X)} (hx : ∀ c, UL.Lim (x c) (T.stone 1 (f c)))
    (he : ∀ n, x regionTranslate n = run (P.embed (ρ M)) (x regionI n)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      max (pal.modeLeak (mode w D) (R.plus D) (x regionI n) (x regionI n))
          (pal.modeLeak (mode w D) (R.minus D) (x regionI n) (x regionI n))
      ≤ s.rules.C * η := by
  filter_upwards [R.path_leak diskCalibration pal tail tune geo pf sheetTransport s.there hx,
    R.path_leak diskCalibration pal tail tune geo pf sheetTransport s.back hx] with n there back
  change _ ≤ max (4 ^ s.there.n) (4 ^ s.back.n) * 10 ^ 6 * η
  rw [mul_assoc]
  have pos : 0 ≤ 10 ^ 6 * η := mul_nonneg (by norm_num) tune.1.le
  have end_eq : (Wiring.pack (E.cold (mode w D)) (x regionTranslate n)) = run (P.modeEmbed _ (ρ M))
      ((Wiring.pack (E.cold (mode w D)) (x regionI n))) := by rw [he n, P.run_modeEmbed]
  apply max_le
  · unfold RowMaps.modeLeak plus
    rw [pal.law.pre _ _ _ (P.modeEmbed_bound _ _).moderate
      (R.path_traces sheetTransport tune s.back).left.moderate, ← end_eq]
    exact back.trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
  · rw [RowMaps.modeLeak,
      ← pal.law.post _ _ _ (P.modeEmbed_bound _ (ρ M⁻¹)).moderate
        (R.path_traces sheetTransport tune s.there).left.moderate] at there
    have rev : run (P.modeEmbed _ (ρ M⁻¹)) ((Wiring.pack (E.cold (mode w D)) (x regionTranslate n))) =
        (Wiring.pack (E.cold (mode w D)) (x regionI n)) := by
      rw [end_eq, map_inv, P.modeEmbed_inv, run_inv]
    rw [rev] at there
    exact there.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos)

end leaks

variable [ShearLaws]
include diskCalibration tail tune geo

lemma lamp (sheetTransport : Meromorphic.TransportEstimates.{0}) :
    CalibratedProbe s.rules P.k H Y δ η ρ
      (LengthTransfer.delta T pal (mode w D) (R.plus D) (R.minus D)) := by
  have p := R.plus_traces sheetTransport tune
  have m := R.minus_traces sheetTransport tune
  have bp := R.plus_band D sheetTransport
  have bm := R.minus_band D sheetTransport
  refine ⟨LengthTransfer.tangentBound_delta T pal tail ρ _ _ _ p m bp bm, ?_⟩
  intro _ _ _ _ _ _ f pf
  rw [LengthTransfer.delta, mul_comm _ (max _ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  classical
  let x (c : CompactRegion) : ℕ → E (P.block X) := if c = regionTranslate then
      fun n => run (P.embed (ρ M)) ((T.stone 1 (f regionI)).rep n)
    else (T.stone 1 (f c)).rep
  have hx (c : CompactRegion) : UL.Lim (x c) (T.stone 1 (f c)) := by
    unfold x
    split
    · subst c
      rw [pf.end_eq]
      exact T.lim_stone_run (UL.lim_rep _) _
    · exact UL.lim_rep _
  apply le_of_tendsto
    (((LengthTransfer.eventuallyZeroLeakage_delta pal ρ _ _ p.left bp).tendsto (hx _) (hx _)).max
      ((LengthTransfer.eventuallyZeroLeakage_delta pal ρ _ _ m.left bm).tendsto (hx _) (hx _)))
  apply R.loop_leak diskCalibration pal tail tune geo pf sheetTransport hx
  intro n
  simp [x, endpoints_ne]

end CalibrationData

theorem UniformCalibration.of_estimates :
    ExistsLambda → ReturnDisksAtScale → Curves.Cover.RET → DiskCalibration → Meromorphic.TransportEstimates.{0} →
    CauchyBound → ShearLaws → UniformCalibration := by
  intro ex tr ret diskCalibration sheetTransport crown leak
  obtain ⟨s⟩ := shape ex tr
  refine ⟨s.rules, ?_⟩
  intro ι w E P B A _ _ _ _ _ T _ pal tail H Y δ geo η hη X _ ρ
  change s.Geom _ _ _ at geo
  obtain ⟨n, tune⟩ := exists_tuned_dyadic w hη (lt_of_lt_of_le (by norm_num)
    (s.high.trans geo.height))
  obtain ⟨R⟩ := rigging s P ρ
  exact ⟨_, R.lamp diskCalibration (T := T) pal tail tune geo sheetTransport⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Shear
section

/-!
# Pairing under a linear action

Finite shear bounds in both directions control the distance between
representatives after a change of coordinates.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Matrix Filter

theorem Microstates.RepDistance.of_estimates : RepDistance where
  close ha := ((LimitState.represents _).sq_eq ha).trans (LimitState.sq_self _)

namespace FullRegister

variable [StateSpace.Facts] {ι α β : Type} [Fintype α] [Fintype β] {M : DigitScale ι}

def SmallShear (g : ι → Matrix β α ℂ) (x : FullRegister M α) (y : FullRegister M β) : Prop :=
  ∀ n : ι → ℕ, M.N ≤ n →
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i))

variable [Microstates.Ready] [Microstates.GLAction] [DecidableEq α] [DecidableEq β]
variable {g : ι → Matrix β α ℂ} {h : ι → Matrix α β ℂ}
variable {x : FullRegister M α} {y : FullRegister M β} {z : M.Micro α} {w : M.Micro β}

theorem SmallShear.negligible_shearDist (hh : SmallShear g x y) (hx : Pairs x z) (hy : Pairs y w) :
    M.toScale.Negligible fun i => (M.microstates i).shearDist (g i) (z i) (w i) := by
  obtain ⟨b, hb, h⟩ := Scale.negligible_uniform (.of_forall M.weight_pos)
    (fun i (n : Set.Ici (M.N i)) => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) n) ((M.microstates i).grow (x.rep i) n))
    (fun n => hh (fun i => (n i).val) (fun i => (n i).2))
  apply (hb.add ((hx.negligible.add hy.negligible).const_mul 2)).mono (fun i => Microstates.shearDist_nonneg ..)
  filter_upwards [h] with i hi
  apply (M.microstates i).shearDist_le (a := x.rep i) (b := y.rep i)
  filter_upwards [Microstates.eventually_large (M.N i)] with n hn
  exact (le_abs_self _).trans (hi ⟨n, hn⟩)

/-- Send a partner through GL, using two-way finite shear estimates. -/
theorem Pairs.of_smallShear [Microstates.RepDistance] (hx : Pairs x z)
    (hy : LimitState.Band 0 1 y)
    (he : InversePair (matrixGerm M.U g) (matrixGerm M.U h))
    (hf : SmallShear g x y) (hb : SmallShear h y x) :
    Pairs y (fun i => (M.microstates i).gl (g i) (z i)) := by
  obtain ⟨w, hw⟩ := exists_pairs hy
  apply hw.of_negligible
  apply Scale.Negligible.symm
  apply (((hf.negligible_shearDist hx hw).const_mul 2).add (hb.negligible_shearDist hw hx)).bound_dist
  have r := he.right
  have l := he.left
  rw [← matrixGerm_mul, ← matrixGerm_one, matrixGerm_eq] at r l
  filter_upwards [r, l] with i ri li
  exact Microstates.dist_gl_le_shearDist _ ⟨ri, li⟩ _ _

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Lifting
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth

namespace Microstates
/-- Sources of liftability. -/
class Seed : Prop where
  any_maxwell [StateSpace.Facts] [Ready] (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x
  tested [StateSpace.Facts] [Ready] {ι : Type} {M : DigitScale ι} {x : FullRegister M Unit}
      (hb : LimitState.Band 0 1 x) (a : StateFamily M.toScaledFamily fun i => Line (M.N i))
      (ha : StateFamily.Caps 0 1 a) (hs : StateFamily.sq x.rep (M.addHot a) = 0)
      (hu : M.Tested a) : FullRegister.Liftable x
  mark [StateSpace.Facts] [Ready] {ι : Type} (M : DigitScale ι) (α : Type) [Finite α] :
    FullRegister.Liftable (FullRegister.marker M α)

/-- Aggregate. -/
class Port : Prop extends Ready, GLAction, RepDistance, Paired, Seed

theorem Port.of_estimates [Ready] [GLAction] [RepDistance] [Paired] [Seed] : Port := {}

theorem exists_maxwell_any [StateSpace.Facts] [Ready] [Seed] (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x :=
  Seed.any_maxwell d α

end Microstates

namespace FullRegister

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.Seed] {ι : Type}

/-- For scalar plates: a finite shear test at half width suffices.
See `DigitScale.Tested`; no length control on the extension is required. -/
theorem liftable_of_low {M : DigitScale ι} {x : FullRegister M Unit} (hb : LimitState.Band 0 1 x)
    (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) (ha : StateFamily.Caps 0 1 a)
    (hs : StateFamily.sq x.rep (M.addHot a) = 0)
    (hu : M.Tested a) : Liftable x :=
  Microstates.Seed.tested hb a ha hs hu

theorem liftable_marker (M : DigitScale ι) (α : Type) [Finite α] :
    Liftable (marker M α) :=
  Microstates.Seed.mark M α

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Existence
section

/-!
# Sources of liftability

For the low test criterion, use the finite test to obtain a displacement
radius for the scalar minimax principle; the resulting Maxwell states
are then still paired to the plate. Special case of a cold test gives
marker.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter
open scoped Alphabet

namespace Microstates

open FullRegister

section
variable [StateSpace.Facts] [Ready] [GLAction]

theorem Tests.maxwell {d : Microstates} {n : ℕ} {a : d.A (Line n)} {B : ℝ}
    (ht : d.Tests a B) (hc : d.Capped a) (x : d.Pad Unit) :
    ∃ y, Maxwell y ∧ dist x y ^ 2 ≤
      (3 * (B + 132 * (d.hi - d.lo) + 4 * dist x.val (d.embed (d.addTop a)))) ^ 2 := by
  apply d.exists_maxwell
  intro J _ _ g hg
  refine (pow_le_pow_left₀ dist_nonneg (ht.dist_tensorFamily hc x hg) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_eq_fintype_card, mul_comm]

private theorem any_maxwell (d : Microstates) (α : Type) [Finite α] :
    ∃ x : d.Pad α, Maxwell x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (d.Pad Unit))
  obtain ⟨y,hy,_⟩ := (d.tests_cold (n := 0)).maxwell (d.caps_cold _) x
  exact ⟨d.tensorScalars (fun _ => y), (maxwell_tensorScalars_iff _).mpr fun _ => hy⟩

variable [RepDistance] {ι : Type}

private theorem liftable {M : DigitScale ι} {x : FullRegister M Unit} (hb : LimitState.Band 0 1 x)
    (a : StateFamily M.toScaledFamily fun i => Line (M.N i))
    (ha : StateFamily.Caps 0 1 a) (hs : StateFamily.sq x.rep (M.addHot a) = 0)
    (hu : M.Tested a) : Liftable x := by
  obtain ⟨z, hz⟩ := exists_pairs hb
  obtain ⟨b, hf, ht⟩ := hu.uniform
  let r := fun i => 3 * (b i + 132 * (1 - 0) + 4 * dist (z i).val (M.inset i (M.addHot a i)))
  have hr : M.toScale.Negligible r := ((hf.add (Scale.negligible_const M.weight_tendsto _)).add
    (((pairs_iff_of_sq hs).mp hz).const_mul _)).const_mul _
  have this (i) : ∃ y, Maxwell y ∧
      ((M.microstates i).Tests (a i) (b i) ∧ (M.microstates i).Capped (a i) →
        dist (z i) y ^ 2 ≤ r i ^ 2) := by
    classical
    by_cases h : (M.microstates i).Tests (a i) (b i) ∧ (M.microstates i).Capped (a i)
    · obtain ⟨y, hy, he⟩ := h.1.maxwell h.2 (z i)
      exact ⟨y, hy, fun _ => he⟩
    · obtain ⟨y, hy⟩ := any_maxwell (M.microstates i) Unit
      exact ⟨y, hy, fun t => (h t).elim⟩
  choose y hy h using this
  refine ⟨y, hz.of_negligible (hr.mono_sq ?_), hy⟩
  exact (ht.and ha).mono h

variable [DigitScale.Facts] (M : DigitScale ι)

private theorem scalar_marker :
    Liftable (marker M Unit) := by
  refine liftable (band_marker M Unit) _ (.of_forall fun i => (M.microstates i).caps_cold _) ?_
    M.tested_cold
  let e (i : ι) := ComplexDigits.chart (n := M.width i) (M.N i) (M.N i) rfl Unit
  have he : M.toScaledFamily.QuasiAdditiveEquiv e := M.qiso_chart M.width M.N M.N (fun _ => rfl) Unit
  rw [← StateFamily.sq_run e]
  apply (marker ..).represents.close_run he
  let anchor := StateFamily.anchor M.toScaledFamily (fun i => ComplexDigits (M.N i) Unit)
  have h : StateFamily.run e (M.addHot fun i => (M.microstates i).cold _) =
      StateFamily.pack (anchor 0) (anchor 1) := by
    funext i
    simp only [StateFamily.run, e, DigitScale.addHot, addTop, splice, cold, StateSpace.run_anchor]
    exact Circuit.run_inv (X := (M.arena i).S) (e i).symm _
  erw [h, marker_split M Unit]
  exact (StateFamily.represents_anchor ..).pack (StateFamily.represents_anchor ..)

private theorem all_marker (α : Type) [Finite α] : Liftable (marker M α) := by
  obtain ⟨z, hz, hm⟩ := scalar_marker M
  rw [← lineup_marker]
  exact ⟨_, Pairs.lineup (fun _ => hz), fun _ => (maxwell_tensorScalars_iff _).mpr fun _ => hm _⟩

end

theorem Seed.of_estimates [DigitScale.Facts] [GLAction] [RepDistance] : Seed where
  any_maxwell := Microstates.any_maxwell
  tested := liftable
  mark := all_marker

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Padding
section

/-!
# Padding lemmas for arrows

Extend at the high end by hot bits, at the low end by cold bits.
If the bit radius needed for the matrix is available there,
padding preserves and reflects arrows. (The correspondence uses
mostly elementary properties of steps and of splicing two registers.)
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts]

namespace Register

variable {n a b : ι → ℕ} [Finite α]

/-- Splice low and high digit bands. -/
def splice {B : ScaledFamily ι} (e : n = a+b) (x : Register B a α) (u : Register B b α) : Register B n α :=
  relabel (fun i => (bitsChart α e i).symm) (pack x u)

variable [DigitScale.Facts] {M : DigitScale ι}

section
variable (e : n = a+b)
variable {x x' : Register M.toScaledFamily a α} {u u' : Register M.toScaledFamily b α}

lemma band_splice {l r} (hx : Band l r x) (hu : Band l r u) :
    Band l r (splice e x u) :=
  (hx.pack hu).relabel (qIso_bitsChart M α e).symm

lemma relabel_splice (x : Register M.toScaledFamily a α) (u : Register M.toScaledFamily b α) :
    relabel (bitsChart α e) (splice e x u) = pack x u :=
  relabel_symm_cancel (qIso_bitsChart M α e).symm _

lemma splice_mono (hx : x ≤ x') (hu : u ≤ u') :
    splice e x u ≤ splice e x' u' :=
  relabel_mono (qIso_bitsChart M α e).symm (pack_mono hx hu)

lemma eq_splice_high {z : Register M.toScaledFamily n α} (hz : Band 0 1 z)
    (h : z ≤ step M.toScaledFamily n α a) :
    z = splice e (anchor _ _ 0) (highBits b z) := by
  rw [splice, ← split_below e hz h, relabel_symm_cancel (qIso_bitsChart M α e)]

lemma eq_splice_low {z : Register M.toScaledFamily n α} (hz : Band 0 1 z)
    (h : step M.toScaledFamily n α a ≤ z) :
    z = splice e (lowBits a z) (anchor _ _ 1) := by
  rw [splice, ← split_above e hz h, relabel_symm_cancel (qIso_bitsChart M α e)]

lemma splice_high_step (s : ι → ℕ) :
    splice e (anchor _ _ 0) (step M.toScaledFamily b α s) =
      step M.toScaledFamily n α (a+s) := by
  have h : step M.toScaledFamily n α (a+s) ≤ step M.toScaledFamily n α a :=
    step_anti _ _ _ (.of_forall fun _ => Nat.le_add_right ..)
  nth_rw 1 [eq_splice_high e (band_step ..) h]
  rw [highBits_step (by rw [e]; exact le_add_self)]
  rw [show a + s - (n - b) = s by rw [e]; ext; simp]

lemma splice_low_step {s} (h : ∀ᶠ i in M.U, s i ≤ a i) :
    splice e (step M.toScaledFamily a α s) (anchor _ _ 1) = step M.toScaledFamily n α s := by
  conv_rhs => rw [eq_splice_low e (band_step ..) (step_anti _ _ _ h)]
  rw [lowBits_step (by rw [e]; exact le_self_add)]

variable {Z : ι → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
variable {z : LimitState M.toScaledFamily Z}

lemma map_from_splice {f : ∀ i, ComplexDigits (n i) α → Z i} (qf : M.QuasiAdditive f) :
    Map f (splice e x u) z ↔
      Map (fun i w => f i (ComplexDigits.place 0 (n i) w)) x z ∧
      Map (fun i w => f i (ComplexDigits.place (a i) (n i) w)) u z := by
  have ch := (qIso_bitsChart M α e).symm
  rw [splice, map_from_relabel ch, map_from_pack (qf.comp ch.quasi)]
  simp only [bitsChart, ComplexDigits.chart_symm_low_place, ComplexDigits.chart_incl,
    ComplexDigits.place_eq_high (congrFun e _)]

lemma map_to_splice {f : ∀ i, Z i → ComplexDigits (n i) α} :
    Map f z (splice e x u) ↔
      Map (fun i w => ComplexDigits.cut 0 (a i) (f i w)) z x ∧
      Map (fun i w => ComplexDigits.cut (a i) (b i) (f i w)) z u := by
  have ha : a ≤ n := by rw [e]; exact le_self_add
  rw [splice, map_to_relabel (qIso_bitsChart M α e).symm, map_to_pack]
  simp only [ComplexDigits.cut_zero_eq_low (ha _)]
  rfl

end

variable [Finite β] (e : n = a+b)
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma arrow_splice_high {x : Register M.toScaledFamily b α} {y : Register M.toScaledFamily b β}
    (hy : anchor _ _ 0 ≤ y) {s}
    (hs : x ≤ step M.toScaledFamily b α s) (hg : M.Reach s g) :
    Arrow g (splice e (anchor _ _ 0) x) (splice e (anchor _ _ 0) y) ↔ Arrow g x y := by
  have hstep : Arrow g (step M.toScaledFamily n α (a+s)) (step M.toScaledFamily n β a) :=
    hg.arrow_step n (.of_forall fun _ => le_rfl)
  rw [Arrow, map_from_splice e (M.quasi_q ..), and_iff_right _]
  · rw [map_to_splice, and_iff_right _]
    · simp_rw [q_cut_place _ _ (congrFun e _).ge]
      rfl
    · exact map_of_bounds ((M.quasi_cut n 0 a α).comp
        ((M.quasi_q n g).comp (M.quasi_place b a n β))) hy le_rfl
  · rw [← splice_high_step e] at hstep
    exact ((hstep.weaken (splice_mono e le_rfl hs) le_rfl).map.comp (map_step_place ..))

lemma arrow_splice_low {x : Register M.toScaledFamily a α} {y : Register M.toScaledFamily a β}
    (hx : x ≤ anchor _ _ 1) {s} (hs : step M.toScaledFamily a β s ≤ y)
    (h : ∀ᶠ i in M.U, s i ≤ a i) (hg : M.Reach (a-s) g) :
    Arrow g (splice e x (anchor _ _ 1)) (splice e y (anchor _ _ 1)) ↔ Arrow g x y := by
  have hstep : Arrow g (step M.toScaledFamily n α a) (step M.toScaledFamily n β s) :=
    hg.arrow_step n (h.mono fun _ hi => (Nat.add_sub_of_le hi).le)
  rw [Arrow, map_to_splice, and_iff_left _]
  · rw [map_from_splice e ((M.quasi_cut n (fun _ => 0) a α).comp (M.quasi_q ..)), and_iff_left _]
    · have hl (i) : 0 + a i ≤ n i := by simp [e]
      simp_rw [q_cut_place _ _ (hl _)]
      rfl
    · exact map_of_bounds (((M.quasi_cut n 0 a α).comp (M.quasi_q ..)).comp
        (M.quasi_place b a n β)) le_rfl hx
  · rw [← splice_low_step e h] at hstep
    have hm : Map (fun i => ComplexDigits.cut (a i) (b i)) (step M.toScaledFamily n α a) (anchor _ _ 1) := by
      rw [show b = n-a by rw [e]; ext; simp]
      exact map_step_cut ..
    exact hm.comp (hstep.weaken le_rfl (splice_mono e hs le_rfl)).map

end Register

namespace Register

variable [Finite α] {n a m b : ι → ℕ}

/-- Add a cold bits (low), b hot bits (high). -/
def padBoth {B : ScaledFamily ι} (e : n = a+m+b) (x : Register B m α) : Register B n α :=
  splice e (splice (a := a) rfl (anchor _ _ 0) x) (anchor _ _ 1)

variable [DigitScale.Facts] {M : DigitScale ι} [Finite β]
variable (e : n = a+m+b)
variable {x : Register M.toScaledFamily m α} {y : Register M.toScaledFamily m β}
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma arrow_padBoth (hx : Band 0 1 x) (hy : Band 0 1 y)
    {r : ι → ℕ} (hr : ∀ᶠ i in M.U, r i ≤ m i)
    (xh : x ≤ step M.toScaledFamily m α r) (yl : step M.toScaledFamily m β (m-r) ≤ y)
    (hg : M.Reach r g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y := by
  have ys := splice_mono (M := M) (a := a) rfl (le_refl (anchor _ _ 0)) yl
  rw [splice_high_step] at ys
  rw [padBoth, padBoth, arrow_splice_low e
    (band_splice rfl (band_anchor _ _ le_rfl zero_le_one) hx).upper ys,
    arrow_splice_high rfl hy.lower xh hg]
  · exact .of_forall fun _ => Nat.add_le_add_left (Nat.sub_le ..) _
  · exact hg.mono (hr.mono fun i hi => by simp only [Pi.sub_apply, Pi.add_apply]; omega)

lemma arrow_padBoth_small (hx : Band 0 1 x) (hy : Band 0 1 y) (hg : M.Small g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y :=
  arrow_padBoth (r := 0) e hx hy (.of_forall fun _ => Nat.zero_le _)
    (by rw [step_zero]; exact hx.upper)
    (by rw [show m - 0 = m from rfl, step_full]; exact hy.lower)
    (DigitScale.reach_zero.mpr hg)

lemma arrow_padBoth_wide {x : FullRegister M α} {y : FullRegister M β} (e : n = a+M.width+b)
    (hx : x.Padded) (hy : y.Padded) (hg : M.Wide g) :
    Arrow g (padBoth e x) (padBoth e y) ↔ Arrow g x y := by
  refine arrow_padBoth e hx.band hy.band (.of_forall fun i =>
      (M.half_le i).trans (Nat.le_add_right ..))
    (hx.half.2.trans (step_anti _ _ _ (.of_forall fun i => ?_)))
    ((step_anti _ _ _ (.of_forall fun i => ?_)).trans hy.half.1)
    hg.reach_half
  · rw [Pi.sub_apply, DigitScale.half]; omega
  · rw [Pi.add_apply, Pi.sub_apply, DigitScale.width, DigitScale.half]; omega

end Register

namespace Register

variable [DigitScale.Facts] {M : DigitScale ι} [Finite α] [Finite β]
variable {n a : ι → ℕ}
variable {x : Register M.toScaledFamily n α} {y : Register M.toScaledFamily n β}
variable {g : Matrix β α (UltraGerm M.U ℂ)}

lemma lowBits_arrow (ha : a ≤ n) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (xl : step M.toScaledFamily n α a ≤ x) (yl : step M.toScaledFamily n β a ≤ y) (hg : M.Small g) :
    Arrow g (lowBits a x) (lowBits a y) ↔ Arrow g x y := by
  let e := eq_add_sub_bits ha
  conv_rhs => rw [eq_splice_low e hx xl, eq_splice_low e hy yl]
  rw [arrow_splice_low e (hx.lowBits ha).upper (s := a)
    (by rw [step_full]; exact (hy.lowBits ha).lower) (.of_forall fun _ => le_rfl)]
  rwa [show a - a = 0 by ext; simp, DigitScale.reach_zero]

lemma highBits_arrow (ha : a ≤ n) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (xh : x ≤ step M.toScaledFamily n α (n-a)) (yh : y ≤ step M.toScaledFamily n β (n-a)) (hg : M.Small g) :
    Arrow g (highBits a x) (highBits a y) ↔ Arrow g x y := by
  let e := eq_sub_add_bits ha
  conv_rhs => rw [eq_splice_high e hx xh, eq_splice_high e hy yh]
  rw [arrow_splice_high e (hy.highBits ha).lower
    (by rw [step_zero]; exact (hx.highBits ha).upper) (DigitScale.reach_zero.mpr hg)]

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Pairing
section

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

namespace Growth.StateFamily

open Circuit

variable {B : ScaledFamily ι}
variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
variable [StateSpace.Facts]

/-- Metric proximity of a raw sequence to an object. Insensitive to representatives;
no order or length conclusions by this alone. -/
def Shines (x : StateFamily B X) (a : LimitState B X) : Prop :=
  B.Negligible fun i => dist (x i) (a.rep i)

variable {x x' : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X} {b : LimitState B Y}

lemma Shines.negligible (hx : x.Shines a) : B.Negligible fun i => dist (x i) (a.rep i) := hx

lemma Shines.replace (hx : x.Shines a) (h : B.Negligible fun i => dist (x' i) (x i)) :
    x'.Shines a := h.trans hx.negligible

lemma Shines.close (hx : x.Shines a) (hx' : x'.Shines a) :
    B.Negligible fun i => dist (x i) (x' i) :=
  hx.negligible.trans hx'.negligible.symm

lemma Represents.shines (hx : x.Represents a) : x.Shines a :=
  (hx.sq_eq a.represents).trans (LimitState.sq_self _)

lemma Shines.pack (hx : x.Shines a) (hy : y.Shines b) :
    (x.pack y).Shines (a.pack b) :=
  (a.represents.pack b.represents).shines.replace
    ((hx.negligible.add hy.negligible).bound_dist (.of_forall fun _ => dist_pack_le ..))

lemma Shines.run (hx : x.Shines a) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    (x.run e).Shines (relabel e a) :=
  have r : (a.rep.run e).Shines (relabel e a) :=
    a.represents.close_run he (relabel e a).represents
  r.replace (hx.negligible.congr (.of_forall fun _ => (dist_run ..).symm))

lemma Shines.displacement {f : ∀ i, X i → Y i}
    (hx : x.Shines a) (hy : y.Shines b) (h : Map f a b) :
    B.Negligible fun i => StateSpace.displacement (f i) (x i) (y i) := by
  have hrun := (hx.pack hy).run h.quasi.shear
  rw [h.shear] at hrun
  exact hrun.close (hx.pack hy)

end Growth.StateFamily

namespace FullRegister

open Register

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι}

private lemma shines_splice [Finite α] {n a b : ι → ℕ} (e : n = a+b)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (a i) α)} {x' : Register M.toScaledFamily a α}
    {y : StateFamily M.toScaledFamily (fun i => ComplexDigits (b i) α)} {y' : Register M.toScaledFamily b α}
    (hx : x.Shines x') (hy : y.Shines y') :
    StateFamily.Shines (fun i => (M.microstates i).splice (congrFun e i) (x i) (y i))
      (Register.splice e x' y') :=
  (hx.pack hy).run (qIso_bitsChart M α e).symm

private lemma shines_padBoth [Finite α] {n a b c : ι → ℕ} (e : n = a+b+c)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (b i) α)} {x' : Register M.toScaledFamily b α}
    (hx : x.Shines x') :
    StateFamily.Shines (fun i => (M.microstates i).extendDigits (a i) (c i) (congrFun e i) (x i))
      (Register.padBoth e x') :=
  shines_splice e (shines_splice rfl (StateFamily.represents_anchor .. |>.shines) hx)
    (StateFamily.represents_anchor .. |>.shines)

omit [StateSpace.Facts] [DigitScale.Facts] in
private lemma grow_size {n : ι → ℕ} (h : M.N ≤ n) :
    n+n = n-M.N + M.width + (n-M.N) := by
  ext i
  have hi : M.N i ≤ n i := h i
  simp only [Pi.add_apply, Pi.sub_apply, DigitScale.width]
  omega

private lemma shines_grow [Finite α] {n : ι → ℕ} (h : M.N ≤ n) (x : FullRegister M α) :
    StateFamily.Shines (fun i => (M.microstates i).grow (x.rep i) (n i)) (padBoth (grow_size h) x) := by
  rw [funext fun i => (M.microstates i).grow_eq (h i) (x.rep i)]
  exact shines_padBoth (grow_size h) x.represents.shines

variable [Finite α] [Fintype β]
variable {x : FullRegister M α} {y : FullRegister M β}

lemma stretch_small (hx : Band 0 1 x) (hy : Band 0 1 y)
    (g : ι → Matrix β α ℂ) (hg : M.Small (matrixGerm M.U g))
    (ha : Arrow (matrixGerm M.U g) x y)
    (n : ι → ℕ) (hn : M.N ≤ n) :
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i)) :=
  (shines_grow hn y).displacement (shines_grow hn x) ((arrow_flicker g _ _).mp
    ((arrow_padBoth_small (grow_size hn) hx hy hg).mpr ha))

lemma stretch_wide (hx : Padded x) (hy : Padded y)
    (g : ι → Matrix β α ℂ) (hg : M.Wide (matrixGerm M.U g))
    (ha : Arrow (matrixGerm M.U g) x y)
    (n : ι → ℕ) (hn : M.N ≤ n) :
    M.toScale.Negligible fun i => StateSpace.displacement (ComplexDigits.round (g i)ᵀ)
      ((M.microstates i).grow (y.rep i) (n i)) ((M.microstates i).grow (x.rep i) (n i)) :=
  (shines_grow hn y).displacement (shines_grow hn x) ((arrow_flicker g _ _).mp
    ((arrow_padBoth_wide (grow_size hn) hx hy hg).mpr ha))

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Equivariance
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Microstates

open MovingFlags FullRegister

theorem Paired.of_estimates [DigitScale.Facts] [RepDistance] [GLAction] : Paired := by
  constructor
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := Register.band_push (matrixGerm M.U g) hb
    exact hx.of_smallShear hy he.toInversePair
      (stretch_small hb hy g he.fwd (Register.arrow_push ..))
      (stretch_small hy hb f he.bwd (Register.arrow_push_inv he hb.lower))
  · intro _ _ ι α β _ _ _ _ M x z g h hx hb he
    obtain ⟨f, rfl⟩ := matrixGerm_surjective M.U h
    have hy := hb.turn he
    exact hx.of_smallShear hy.band he.toInversePair
      (stretch_wide hb hy g he.fwd (arrow_turn ..))
      (stretch_wide hy hb f he.bwd (arrow_turn_inv he hb))

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

end
