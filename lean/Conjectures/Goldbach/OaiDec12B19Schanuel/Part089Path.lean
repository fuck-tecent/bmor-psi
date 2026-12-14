import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part090JetHeight
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part094ArithmeticBridge
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Group.Units
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part066Transport
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part077Rigidity
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

private lemma invProdEq89 {G : Type*} [Group G] (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev _ _

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Modes
section

/-!
# Choice of mode count

For H = K √(log K), choose D so that λ D H tends to the prescribed tolerance η.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Calibration Presentation Filter Topology

variable (p : Plan)

def H (n : ℕ) : ℝ := p.K n * √(Real.log (p.K n))

def Modes (n : ℕ) (η : ℝ) (D : ℕ → ℕ+) : Prop :=
  Tendsto (fun b => p.t n b * (D b : ℝ) * H p n) cloud (𝓝 η)

abbrev modeReg (D : ℕ → ℕ+) : Reg ℕ := Reg.mkOf fun b => Fin (D b)

abbrev modeRack (D : ℕ → ℕ → ℕ+) : Rack := fun n => modeReg (D n)

abbrev mode2Rack (D : ℕ → ℕ → ℕ+) : Rack :=
  Rack.prod (fun _ => Reg.mkOf fun _ => Fin 2) (modeRack D)

theorem H_pos (n : ℕ) : 0 < H p n :=
  mul_pos (p.K_pos n) (Real.sqrt_pos.2 (p.log_K_pos n))

theorem H_grows : Tendsto (H p) p.U atTop :=
  p.K_grows.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows))

theorem H_ratio_grows : Tendsto (fun n => H p n / p.K n) p.U atTop :=
  (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows)).congr fun n =>
    (mul_div_cancel_left₀ _ (p.K_pos n).ne').symm

/-- Any positive scaled limit can be realized. -/
theorem exists_count (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃ D : ℕ → ℕ+, Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 y) := by
  refine ⟨fun b => ⟨⌈y / p.t n b⌉₊, Nat.ceil_pos.2 (div_pos hy (p.t_pos n b))⟩, ?_⟩
  have hg : Tendsto (fun b => y / p.t n b) cloud atTop := by
    simp only [div_eq_mul_inv]
    apply Tendsto.const_mul_atTop hy
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨p.t_small n, .of_forall (p.t_pos n)⟩)
  have h := (tendsto_nat_ceil_div_atTop.comp hg).mul_const y
  rw [one_mul] at h
  refine h.congr fun b => ?_
  change (⌈y / p.t n b⌉₊ : ℝ) / (y / p.t n b) * y = _
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hy.ne', mul_comm]
  rfl

theorem exists_modes (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D, Modes p n η D := by
  obtain ⟨D,hD⟩ := exists_count p n (div_pos hη (H_pos p n))
  exact ⟨D, by simpa only [Modes, div_mul_cancel₀ _ (H_pos p n).ne'] using hD.mul_const (H p n)⟩

variable {p} {η : ℝ}

theorem Modes.lim {n D} (h : Modes p n η D) :
    Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 (η / H p n)) := by
  unfold Modes at h
  simpa only [mul_div_cancel_right₀ _ (H_pos p n).ne'] using h.div_const (H p n)

/-- Sparsity cost direct (even the dimension in place of log dimension
would already be controlled for the size test). -/
theorem sized_modeRack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (modeRack D) := by
  refine ⟨1, ?_⟩
  filter_upwards [h] with n hn
  have h' := (p.t_small n).mul hn.lim |>.mul_const (p.K n ^ 2)
  rw [zero_mul, zero_mul] at h'
  filter_upwards [h'.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have eq : (modeRack D).dim n b = (D n b : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self ((modeRack D).dim_pos n b).le)
    (by positivity))
  rw [eq, sq (p.t ..), mul_right_comm, mul_assoc (p.t ..) (p.t ..)]
  exact hb

theorem sized_mode2Rack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (mode2Rack D) := by
  refine Plan.Sized.prod ?_ (sized_modeRack h)
  exact Plan.Fits.const (p := p) (Fintype.card (Fin 2))

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Permutations
section

/-!
# Permutations on a pair of registers

One outer copy, one main. For each we take the full label
space repeated over L. All operations here are exact permutations,
so descend even over changing label sizes.

The strategy will be to obtain an blockDilation approximating the
ideal permutation
```
  outer ← −outer + main                 (feedback)
```
by realizing
```
  outer ← outer − u (vᵀ main)             (cable)
```
for a basis of integral v (and dual values u), finally reflecting.
Between cables we need to take short vacuous moves, for access to
new basis elements. Each step type interacts with Galois acting on
the main copy only. That action is pointwise on each L slice.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Equiv

abbrev RegisterFamily (b : ℕ) (L W : Type) := L → ComplexDigits b W
abbrev RegisterPair (b : ℕ) (L W : Type) := RegisterFamily b L W × RegisterFamily b L W

variable {p : Pole} (n b : ℕ) (L : Type) {J ι : Type}

section
variable {X : Type}

/-- Repeat a permutation. -/
def replicated : Perm X →* Perm (L → X) :=
  MonoidHom.mk' (Equiv.arrowCongr (Equiv.refl L)) fun _ _ => rfl

theorem replicated_apply (e : Perm X) (x : L → X) (l) :
    replicated L e x l = e (x l) := rfl

/-- Permutation acting in the second component (of two like registers). -/
def innerPerm : Perm X →* Perm (X × X) :=
  MonoidHom.mk' (Equiv.prodCongr (Equiv.refl X)) fun _ _ => rfl

theorem innerPerm_apply (e : Perm X) (x : X × X) :
    innerPerm e x = (x.1, e x.2) := rfl

variable [AddGroup X]

def debit (f : X → X) : Perm (X × X) where
  toFun x := (x.1 - f x.2, x.2)
  invFun x := (x.1 + f x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem debit_apply (f : X → X) (x : X × X) :
    debit f x = (x.1 - f x.2, x.2) := rfl

theorem debit_zero : debit (0 : X → X) = 1 := by ext <;> simp [debit]

theorem debit_add (f g : X → X) : debit (f+g) = debit f * debit g := by
  ext <;> simp [debit, sub_eq_add_neg, add_assoc]

end

section
variable [Fintype J]

/-- Subtract M * main from outer. -/
def pinch (M : Matrix J J ℤ) : Perm (RegisterPair b L J) :=
  debit (fun y l => ComplexDigits.iAct b M (y l))

theorem pinch_zero : pinch b L (0 : Matrix J J ℤ) = 1 := by
  simp only [pinch, ComplexDigits.iAct_zero]
  exact debit_zero

theorem pinch_add (M N : Matrix J J ℤ) :
    pinch b L (M + N) = pinch b L M * pinch b L N := by
  simp only [pinch, ComplexDigits.iAct_add, ← debit_add]
  rfl

theorem pinch_one [DecidableEq J] : pinch b L (1 : Matrix J J ℤ) = debit id := by
  simp only [pinch, ComplexDigits.iAct_one]
  rfl

/-- Rank-one cable on a single pair. -/
def cableBase (u v : J → ℤ) : Perm (ComplexDigits b J × ComplexDigits b J) :=
  debit (ComplexDigits.iAct b (vecMulVec u v))

/-- Cable: outer ← outer − u (vᵀ main). -/
def cable (u v : J → ℤ) : Perm (RegisterPair b L J) :=
  pinch b L (vecMulVec u v)

theorem cableBase_apply (u v : J → ℤ) (x : ComplexDigits b J × ComplexDigits b J) :
    cableBase b u v x = (x.1 - ComplexDigits.iAct b (vecMulVec u v) x.2, x.2) := rfl

theorem cable_slice (u v : J → ℤ) (x : RegisterPair b L J) (l) :
    ((cable b L u v x).1 l, (cable b L u v x).2 l) =
      cableBase b u v (x.1 l, x.2 l) := rfl

end

section
variable (J)

/-- External reflection. -/
def mirror : Perm (RegisterPair b L J) :=
  (Equiv.neg _).prodCongr (.refl _)

/-- Ideal feedback (involution, negates outer and adds main). -/
def feedback : Perm (RegisterPair b L J) := mirror b L J * debit id

variable {b L J}

theorem mirror_apply (x : RegisterPair b L J) : mirror b L J x = (-x.1,x.2) := rfl

theorem feedback_apply (x : RegisterPair b L J) :
    feedback b L J x = (-x.1+x.2,x.2) := by
  simp [feedback, debit_apply, mirror_apply, sub_eq_add_neg, add_comm]

variable (b L J)

theorem feedback_sq : feedback b L J * feedback b L J = 1 :=
  Equiv.ext fun x => by simp [feedback_apply, add_comm, add_left_comm]

theorem mirror_innerPerm (e : Perm (RegisterFamily b L J)) :
    mirror b L J * innerPerm e = innerPerm e * mirror b L J := rfl

end

section
variable [Fintype ι] [DecidableEq ι]

/-- Permutation on one bus, associated to a Galois matrix. -/
def galBase (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (ComplexDigits b (Ix n ι)) :=
  ComplexDigits.pDual b (gal n σ s s')

/-- Galois permutation (repeated). -/
def galPerm (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (RegisterFamily b L (Ix n ι)) :=
  replicated L (galBase n b σ s s')

/-- Galois action, outer trivial. -/
def galPair (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) : Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm (galPerm n b L σ s s')

end

section

variable [Fintype J] [DecidableEq J]

theorem cable_dual
    (M : GL J ℤ_[2]) (u v : J → ℤ)
    (h : M.val *ᵥ (Int.castRingHom _ ∘ v) = Int.castRingHom _ ∘ v) :
    Commute (innerPerm (replicated L (ComplexDigits.pDual b M))) (cable b L u v) := by
  rw [Commute, SemiconjBy]
  apply Equiv.ext; intro x
  refine Prod.ext ?_ rfl
  change x.1 - _ = x.1 - _
  congr 1
  funext l
  change ComplexDigits.iAct b (vecMulVec u v) (x.2 l) =
    ComplexDigits.iAct b (vecMulVec u v) (ComplexDigits.pDual b M (x.2 l))
  have e : (vecMulVec u v).map (Int.castRingHom ℤ_[2]) =
      vecMulVec (Int.castRingHom _ ∘ u) (Int.castRingHom _ ∘ v) := by
    apply Matrix.ext; intro i j
    exact map_mul (Int.castRingHom ℤ_[2]) (u i) (v j)
  rw [ComplexDigits.pDual_apply, ← ComplexDigits.pAct_cast, ← ComplexDigits.pAct_mul, e, vecMulVec_mul,
    vecMul_transpose, show (M⁻¹).val *ᵥ (Int.castRingHom _ ∘ v) = _ from
      (by rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec])]

end

section
variable [Fintype ι] [DecidableEq ι]

theorem cable_galPair [Curves.ProGalois]
    {σ : Gal(ℂ/ℚ)} {s s' : Holonomy.Site p ι} {g}
    (h : Holonomy.Site.Rel σ s s') (v : s.Folds g) (v' : s'.Folds g)
    (u : Ix n ι → ℤ) :
    Commute (galPair n b L σ s s') (cable b L u (bettiTensor ℤ n g)) := by
  apply cable_dual
  rw [map_bettiTensor]
  exact v.gal_unit n v' h

/-- LoopFamily acting on target i only. -/
def hit (i : ι) (g : Loop p) : LoopFamily p ι :=
  Function.update 1 (i,true) g

omit [Fintype ι] in
theorem hit_apply (i : ι) (g : Loop p) (j) :
    hit i g j = if j = (i,true) then g else 1 := by
  by_cases h : j = (i,true) <;> simp [hit, h]

/-- Single-slice permutation when the dot at target i twists by g.
Labels forward (transpose rho on columns). -/
def hitBase (i : ι) (g : Loop p) : Perm (ComplexDigits b (Ix n ι)) :=
  (ComplexDigits.iDual b (rho n (hit i g)))⁻¹

theorem hitBase_apply (i : ι) (g : Loop p) (x) :
    hitBase n b i g x = ComplexDigits.iAct b (rho n (hit i g)).valᵀ x := rfl

/-- Full pair permutation on twisting target i by g. -/
def pairPerm (i : ι) (g : Loop p) : Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm (replicated L (hitBase n b i g))

theorem feedback_galPair (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) (x) :
    ((galPair n b L σ s s')⁻¹ * feedback b L (Ix n ι) * galPair n b L σ s s') x =
      (-x.1 + galPerm n b L σ s s' x.2, x.2) := by
  rw [galPair, ← map_inv, Perm.mul_apply, Perm.mul_apply, feedback_apply]
  rw [innerPerm_apply, innerPerm_apply]
  simp

end

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Energy
section

/-!
# A frame-energy cut

On a base disk, suppose analytic frame coefficients F start at 0,
and while the frame entries are ≤ 1, all their derivatives are bounded
by small multiples of the sum of the absolute derivatives of two given
analytic functions L and R with bounded real parts. By cutting, we
can impose ≤ 1 on the whole disk at small loss of target probability.

We use the potential
`‖F‖² + c * (5 - 2 * L.re² - 2 * R.re² - ‖z‖²)`
per entry, nonnegative when |L.re| and |R.re| are bounded by 1.
The derivative hypothesis (with small enough coefficient) implies
superharmonicity: locally we have harmonic support from above. The
`‖z‖²` term supplies strictness to make this argument easy.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Filter Set Metric Real InnerProductSpace
open scoped Topology ComplexConjugate

private def bill (c : ℝ) (v l r z : ℂ) :=
  ‖v‖^2 + c * (5 - 2 * l.re^2 - 2 * r.re^2 - ‖z‖^2)

private lemma bill_below {c : ℝ} (hc : 0 ≤ c) {l r z : ℂ}
    (hl : |l.re| ≤ 1) (hr : |r.re| ≤ 1) (hz : z ∈ (closedBall (0 : ℂ) 1)) (v : ℂ) :
    ‖v‖ ^ 2 ≤ bill c v l r z := by
  refine le_add_of_nonneg_right (mul_nonneg hc ?_)
  have s {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ (1:ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hz' : |‖z‖| ≤ 1 := by simpa using hz
  linarith only [s hl, s hr, s hz']

private lemma bill_above {c : ℝ} (hc : 0 ≤ c) (l r z : ℂ) :
    bill c 0 l r z ≤ c * 5 := by
  unfold bill
  rw [norm_zero, zero_pow (by decide), zero_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg l.re, sq_nonneg r.re, sq_nonneg ‖z‖]) hc

private def lin (a z : ℂ) := 2 * conj a * z - (‖a‖ : ℂ) ^ 2

private lemma lin_id (a z : ℂ) : (lin a z).re = ‖z‖^2 - ‖z - a‖^2 := by
  rw [lin, ← Complex.ofReal_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
  ring

private lemma twice (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
  rw [sq z, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring

private def support (c : ℝ) (v₀ l₀ r₀ z₀ v l r z : ℂ) :=
  lin v₀ v + c * (5 - (lin l₀ l + l^2) - (lin r₀ r + r^2) - lin z₀ z)

private lemma support_id (c : ℝ) (a b d x v l r z : ℂ) :
    (support c a b d x v l r z).re = bill c v l r z +
      (c * (‖l - b‖^2 + ‖r - d‖^2 + ‖z - x‖^2) - ‖v - a‖^2) := by
  simp only [support, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.re_ofNat, twice, lin_id, bill]
  ring

private lemma increment {F L R : ℂ → ℂ} {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableAt ℂ F x) (hl : DifferentiableAt ℂ L x) (hr : DifferentiableAt ℂ R x)
    (hb : ‖deriv F x‖^2 ≤ c * (‖deriv L x‖^2 + ‖deriv R x‖^2)) :
    ∀ᶠ z in 𝓝 x, ‖F z - F x‖^2 ≤ c * (‖L z - L x‖^2 + ‖R z - R x‖^2 + ‖z - x‖^2) := by
  have t {f : ℂ → ℂ} (h : DifferentiableAt ℂ f x) :=
    h.hasDerivAt.tendsto_slope.norm.pow 2
  have h : ∀ᶠ z in 𝓝[≠] x, ‖slope F x z‖^2 < c * (‖slope L x z‖^2 + ‖slope R x z‖^2 + 1) :=
    (t hf).eventually_lt ((((t hl).add (t hr)).add_const 1).const_mul c) (by linarith)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  by_cases hzx : z = x
  · simp [hzx]
  specialize hz hzx
  simp only [slope_def_field, norm_div, div_pow] at hz
  have hp : 0 < ‖z - x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))
  rw [← add_div, div_add_one hp.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right hp] at hz
  exact hz.le

private lemma bill_continuous {s : Set ℂ} (c : ℝ) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s) :
    ContinuousOn (fun z => bill c (F z) (L z) (R z) z) s := by
  unfold bill
  exact (hf.continuousOn.norm.pow 2).add (continuousOn_const.mul
    (((continuousOn_const.sub (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hl.continuousOn).pow 2))).sub
      (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hr.continuousOn).pow 2))).sub (continuousOn_id.norm.pow 2)))

private lemma bill_psh {s : Set ℂ} {c : ℝ} (hc : 0 < c) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s)
    (hb : ∀ z ∈ s, ‖deriv F z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2)) :
    Subharmonic (fun z => -bill c (F z) (L z) (R z) z) s := by
  refine Subharmonic.of_support (bill_continuous _ hf hl hr).neg ?_
  intro x hx
  let g z := support c (F x) (L x) (R x) x (F z) (L z) (R z) z
  have hg : Subharmonic (fun z => -(g z).re) s := by
    refine Subharmonic.harmonicOnNhd (fun z hz => HarmonicAt.neg (AnalyticAt.harmonicAt_re ?_))
    have hfz := hf z hz
    have hlz := hl z hz
    have hrz := hr z hz
    dsimp [g, support, lin]
    fun_prop
  have hx' := interior_subset hx
  have hint : ∀ᶠ z in 𝓝 x, -(g z).re ≤ -bill c (F z) (L z) (R z) z := by
    filter_upwards [increment hc (hf _ hx').differentiableAt (hl _ hx').differentiableAt
      (hr _ hx').differentiableAt (hb x hx')] with z hz
    unfold g
    rw [support_id]
    exact neg_le_neg (le_add_of_nonneg_right (sub_nonneg.mpr hz))
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hx) (eventually_iff.mp hint),
    _, hg.mono inter_subset_left, ?_, fun _ hz => hz.2⟩
  simp [g, support_id]

variable {α : Type} [Fintype α]

private lemma barrier (G : α → ℂ → ℂ) (L R : ℂ → ℂ) {c : ℝ} (hc : 0 < c)
    (hg : ∀ i, AnalyticOnNhd ℂ (G i) (closedBall (0 : ℂ) 1)) (h0 : ∀ i, G i 0 = 0)
    (hl : AnalyticOnNhd ℂ L (closedBall (0 : ℂ) 1)) (hr : AnalyticOnNhd ℂ R (closedBall (0 : ℂ) 1))
    (hlb : ∀ z ∈ (closedBall (0 : ℂ) 1), |(L z).re| ≤ 1) (hrb : ∀ z ∈ (closedBall (0 : ℂ) 1), |(R z).re| ≤ 1)
    (hb : ∀ z ∈ (closedBall (0 : ℂ) 1), (∀ i, ‖G i z‖ ≤ 1) → ∀ i,
      ‖deriv (G i) z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2)) :
    ∃ V : ℂ → ℝ, ContinuousOn V (closedBall (0 : ℂ) 1) ∧ (∀ z ∈ (closedBall (0 : ℂ) 1), 0 ≤ V z) ∧
      Subharmonic (-V) {z ∈ (closedBall (0 : ℂ) 1) | V z ≤ 1} ∧ V 0 ≤ (Fintype.card α : ℝ) * (c * 5) ∧
      ∀ z ∈ (closedBall (0 : ℂ) 1), V z ≤ 1 → ∀ i, ‖G i z‖ ≤ 1 := by
  let b i z := bill c (G i z) (L z) (R z) z
  let V z := ∑ i, b i z
  have low z (hz : z ∈ (closedBall (0 : ℂ) 1)) (i) : ‖G i z‖^2 ≤ b i z :=
    bill_below hc.le (hlb _ hz) (hrb _ hz) hz _
  have nn z hz i := (sq_nonneg _).trans (low z hz i)
  have good z (hz : z ∈ (closedBall (0 : ℂ) 1)) (hv : V z ≤ 1) i : ‖G i z‖ ≤ 1 := by
    refine le_of_sq_le_sq ((low z hz i).trans ?_) zero_le_one
    rw [one_pow]
    exact (Finset.single_le_sum (f := fun i => b i z)
      (fun i _ => nn z hz i) (Finset.mem_univ i)).trans hv
  refine ⟨V, continuousOn_finsetSum _ (fun i _ => bill_continuous _ (hg i) hl hr),
    fun z hz => Finset.sum_nonneg (fun i _ => nn z hz i), ?_, ?_, good⟩
  · have hs : {z ∈ (closedBall (0 : ℂ) 1) | V z ≤ 1} ⊆ (closedBall (0 : ℂ) 1) := fun _ h => h.1
    rw [show -V = (fun z => ∑ i, -b i z) by ext; simp [V]]
    exact Subharmonic.sum (fun i _ => bill_psh hc ((hg i).mono hs) (hl.mono hs) (hr.mono hs)
      (fun z hz => hb z hz.1 (good z hz.1 hz.2) i))
  · have hi (i) : b i 0 ≤ c * 5 := by unfold b; rw [h0]; exact bill_above hc.le ..
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))

private lemma normalizedLog {p : ℂ} {f : ℂ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hb : ∀ z ∈ (closedBall (0 : ℂ) 1), exp (-T) ≤ dist (f z) p ∧ dist (f z) p ≤ exp T) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (closedBall (0 : ℂ) 1) ∧ (∀ z ∈ (closedBall (0 : ℂ) 1), |(L z).re| ≤ 1) ∧
      ∀ z ∈ (closedBall (0 : ℂ) 1), ‖deriv f z‖ / dist (f z) p / T = ‖deriv L z‖ := by
  have hp z hz := (exp_pos _).trans_le (hb z hz).1
  have hn z hz : f z - p ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hp z hz))
  obtain ⟨u, hu, -, he⟩ := liftLog (hf.sub analyticOnNhd_const) hn
    (Complex.exp_log (hn 0 (by simp)))
  have e z hz : Complex.exp (u z) = f z - p := (he z hz).self_of_nhds
  refine ⟨fun z => u z / T, fun z hz => (hu z hz).div_const, ?_, ?_⟩
  · intro z hz
    have h := hb z hz
    rw [dist_eq_norm, ← e z hz, Complex.norm_exp, exp_le_exp, exp_le_exp] at h
    rw [Complex.div_ofReal_re, abs_div, abs_of_pos hT, div_le_one hT]
    exact abs_le.mpr h
  · intro z hz
    have hd := (hu z hz).differentiableAt.hasDerivAt
    have heq := ((hf z hz).differentiableAt.hasDerivAt.sub_const p).unique
      (hd.cexp.congr_of_eventuallyEq (he z hz).symm)
    rw [(hd.div_const (T : ℂ)).deriv, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT, heq, e z hz, norm_mul, ← dist_eq_norm,
      mul_div_cancel_left₀ _ (hp z hz).ne']

private lemma l2 {δ c a b d : ℝ} (hd : 2 * δ^2 = c) (ha : 0 ≤ a)
    (h : a ≤ δ * (b + d)) : a^2 ≤ c * (b^2 + d^2) := by
  apply (pow_le_pow_left₀ ha h 2).trans
  rw [← hd]
  linarith only [sq_nonneg (δ * (b-d))]

private lemma allowance (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > 0, ∃ δ > 0, 2 * δ^2 = c ∧ (N : ℝ) * (c * 5) < min ε 1 := by
  let c := min ε 1 / ((N : ℝ) * 5 + 1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, √(c / 2), by positivity, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    ring
  · have h : c * ((N : ℝ) * 5 + 1) = min ε 1 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hc, h]

variable (α)

/-- Choose the allowable derivative budget δ with only the number of
coefficients and the target accuracy given. -/
theorem energy (w : StoppingDisks) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {p : Bool → ℂ} {H B : ℝ} {x t : ℂ} {f : ℂ → ℂ},
      0 < B * H → Returns p H B (ε / 2) x t f →
      ∀ G : α → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (G i) (closedBall (0 : ℂ) 1)) → (∀ i, G i 0 = 0) →
      (∀ z ∈ (closedBall (0 : ℂ) 1), (∀ i, ‖G i z‖ ≤ 1) → ∀ i,
        ‖deriv (G i) z‖ ≤ δ / (B * H) * ∑ b, ‖deriv f z‖ / dist (f z) (p b)) →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ MapsTo g (closedBall (0 : ℂ) 1) (ball 0 1) ∧
        (∀ z ∈ (closedBall (0 : ℂ) 1), ∀ i, ‖G i (g z)‖ ≤ 1) ∧ Returns p H B ε x t (f ∘ g) := by
  obtain ⟨c, hc, δ, hd, hdc, hb⟩ := allowance (Fintype.card α) (half_pos he)
  refine ⟨δ, hd, ?_⟩
  intro p H B x t f hbh hf G hg h0 hder
  have logs (b : Bool) := normalizedLog hbh hf.analytic (fun z hz => hf.core z hz b)
  obtain ⟨L, hl, hlb, hle⟩ := logs true
  obtain ⟨R, hr, hrb, hre⟩ := logs false
  have deriv_sq z (hz : z ∈ (closedBall (0 : ℂ) 1)) (hm : ∀ i, ‖G i z‖ ≤ 1) i :
      ‖deriv (G i) z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2) := by
    refine l2 hdc (norm_nonneg _) ((hder z hz hm i).trans_eq ?_)
    rw [Fintype.sum_bool, ← hle _ hz, ← hre _ hz]
    ring
  obtain ⟨V, cv, hvn, hps, hv0, good⟩ := barrier G L R hc hg h0 hl hr hlb hrb deriv_sq
  obtain ⟨hv, hv1⟩ := lt_min_iff.mp (hv0.trans_lt hb)
  obtain ⟨g, hga, hg0, hgm, hgv, hfin⟩ := w.cut hf V cv hvn hv1 hps
  exact ⟨g, hga, hg0, hgm,
    fun z hz => good _ (ball_subset_closedBall (hgm hz)) (hgv z hz).le,
    hfin.mono le_rfl (by linarith)⟩

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Sheets
section

/-!
# Finite-sheet marker interface

On a short travel (one moving target i), use a cover of the punctured
line. For each dot label its sheets by permutations on the pair-register.
Marker transport has exact compatibility with moving the dot locally.
Consequently the Cauchy gate is genuinely near identity. Also the
permutations are Galois-related, making these gates equivariant
between the arithmetic template and the packets.

When we trivialize by labeling sheets, regard a mark as a bijection
*to* the duo at the current site, *from* the duo with that dot removed
(replaced by the unit dot).

`HasMarkedCover` asserts existence of a cover with a polynomial splitting bound.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Curves Holonomy

variable {p : Pole} {n b : ℕ} {ι : Type}

theorem mem_base (d : Dot p) : d.z ∈ Meromorphic.Base p.line :=
  (p.line.solEquiv (algebraMap ℚ ℂ) d.pt).property

theorem base_iff (z : ℂ) : z ∈ Meromorphic.Base p.line ↔ Safe p z := by
  rw [p.safe_iff]
  rw [Meromorphic.Base, Meromorphic.poles, Holonomy.Pole.line, U_poleLine]

structure Marker (p : Pole) (n b : ℕ) where
  cover : Cover p.line
  labels {ι : Type} [Fintype ι] [DecidableEq ι] (L : Type) (i : ι) (d : Dot p) :
    cover.Fiber (algebraMap ℚ ℂ) d.z → Equiv.Perm (RegisterPair b L (Ix n ι))

def resets [DecidableEq ι] (i : ι) (s : Holonomy.Site p ι) : Holonomy.Site p ι :=
  Function.update s (i,true) 1

def Marker.mark (M : Marker p n b) [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) (d : Dot p) :
    Meromorphic.Point M.cover (RegisterPair b L (Ix n ι)) :=
  ⟨⟨_,mem_base d⟩, M.labels L i d⟩

structure Marker.Sound (M : Marker p n b) : Prop where
  pos : 0 < M.cover.deg
  budget : ∃ g : ℕ, M.cover.SplittingBudget g ∧
    g ≤ (2^b) ^ (Nat.card (W n) ^ 2)
  move {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) {d : Dot p} {w} (hw : d.Sees w) :
    M.mark L i (d.go w) = (M.mark L i d).move w
  twist {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) (d : Dot p) (g) :
    M.mark L i (d.twist g) = (M.mark L i d).shift (pairPerm n b L i g)
  gal {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) {σ : Gal(ℂ/ℚ)} {s s' : Holonomy.Site p ι}
    (h : Holonomy.Site.Rel σ s s') {x x'}
    (hx : Sol.Conj σ x.val x'.val) :
    galPair n b L σ s s' * M.labels L i (s (i,true)) x =
      M.labels L i (s' (i,true)) x' * galPair n b L σ (resets i s) (resets i s')

class HasMarkedCover : Prop where
  exists_sound (p : Pole) (n b : ℕ) : ∃ M : Marker p n b, M.Sound

open Classical in
def marker (p : Pole) (n b : ℕ) : Marker p n b :=
  if h : ∃ M : Marker p n b, M.Sound then h.choose
  else ⟨Cover.unit _, fun _ _ _ _ => 1⟩

theorem sound_marker [HasMarkedCover] (p : Pole) (n b : ℕ) : (marker p n b).Sound := by
  rw [marker, dite_eq_left (HasMarkedCover.exists_sound p n b)]
  exact (HasMarkedCover.exists_sound p n b).choose_spec

variable (n b)

/-- Cover used with the Air gate. -/
def cover (p : Pole) (n b : ℕ) := (marker p n b).cover

theorem cover_deg_pos [HasMarkedCover] (p : Pole) (n b : ℕ) : 0 < (cover p n b).deg :=
  (sound_marker p n b).pos

variable (L : Type) [Fintype ι] [DecidableEq ι]

def mark (i : ι) (d : Dot p) : Meromorphic.Point (cover p n b) (RegisterPair b L (Ix n ι)) :=
  (marker p n b).mark L i d

theorem mark_z (i : ι) (d : Dot p) : (mark n b L i d).z = d.z := rfl

theorem mark_go [HasMarkedCover] (i : ι) {d : Dot p} {w} (hw : d.Sees w) :
    mark n b L i (d.go w) = (mark n b L i d).move w :=
  (sound_marker p n b).move L i hw

theorem mark_twist [HasMarkedCover] (i : ι) (d : Dot p) (g) :
    mark n b L i (d.twist g) = (mark n b L i d).shift (pairPerm n b L i g) :=
  (sound_marker p n b).twist L i d g

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basis
section

/-!
# Moving path basis

Conjugate lower-triangular frames by weight scalings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix Filter Function Topology

namespace Holonomy.Site

variable {p : Pole} {ι : Type} [DecidableEq ι]
variable (t : Holonomy.Site p ι) (i : Coord ι) (d : Dot p) (g : Loop p)

/-- Replace one endpoint. -/
def slot : Holonomy.Site p ι := Function.update t i d

@[simp] lemma slot_self : t.slot i (t i) = t := update_eq_self ..
@[simp] lemma slot_eq : t.slot i d i = d := update_self ..
lemma slot_ne {j} (ne : j ≠ i) : t.slot i d j = t j := update_of_ne ne ..

lemma continuous_slot : Continuous (fun x : Holonomy.Site p ι × Dot p =>
    x.1.slot i x.2) := by unfold slot; fun_prop

lemma slot_twist :
    t.slot i (d.twist g) = (t.slot i d).twist (Pi.mulSingle i g) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [twist]
  · simp only [twist, slot_ne _ _ _ hj, Pi.mulSingle_eq_of_ne hj, Dot.twist_one]

lemma slot_z : (t.slot i d).z = update t.z i d.z := by
  funext j
  by_cases hj : j = i <;> simp [z, slot, hj]

end Holonomy.Site

namespace PathProfiles

open Holonomy

variable {α : Type} [Fintype α] [DecidableEq α]
variable (d : α → ℕ)

/-- Dilation by T^degree. -/
def dil (T : ℂ) : GL α ℂ :=
  if h : T ≠ 0 then gradeUnit (fun i => d i) (Units.mk0 T h) else 1

lemma dil_val {T : ℂ} (ne : T ≠ 0) :
    (dil d T).val = diagonal (fun i => T ^ d i) := by
  simp [dil, ne, gradeUnit_val]

lemma dil_inv_val {T : ℂ} (ne : T ≠ 0) :
    (dil d T)⁻¹.val = diagonal (fun i => (T ^ d i)⁻¹) := by
  simp [dil, ne, ← map_inv, gradeUnit_val]

lemma dil_mul {T U : ℂ} (ne : T ≠ 0) (ne' : U ≠ 0) :
    dil d (T*U) = dil d T * dil d U := by
  apply Units.ext
  rw [dil_val d (mul_ne_zero ne ne'), Units.val_mul, dil_val d ne, dil_val d ne',
    diagonal_mul_diagonal]
  simp [mul_pow]

/-- Move basis, scaling higher degrees more. -/
def move (T : ℂ) (M : GL α ℂ) : GL α ℂ :=
  (dil d T)⁻¹ * M * dil d T

lemma move_mul (T : ℂ) (M N : GL α ℂ) : move d T (M*N) = move d T M * move d T N := by
  unfold move; group

lemma move_inv (T : ℂ) (M : GL α ℂ) : move d T M⁻¹ = (move d T M)⁻¹ := by
  unfold move; group

lemma move_again {S T : ℂ} (ns : S ≠ 0) (nt : T ≠ 0) (M) :
    move d T (move d S M) = move d (S*T) M := by
  unfold move; rw [dil_mul d ns nt]; group

lemma move_apply {T : ℂ} (ne : T ≠ 0) (M : GL α ℂ) (i j) :
    (move d T M).val i j = (T ^ d i)⁻¹ * M.val i j * T ^ d j := by
  simp only [move, Units.val_mul, dil_inv_val d ne, dil_val d ne, mul_diagonal, diagonal_mul]

lemma takes_move {T x : ℂ} (ne : T ≠ 0) {M : GL α ℂ} (h : GradedScaling d x M.val) :
    GradedScaling d x (move d T M).val := by
  intro i j le
  rw [move_apply d ne, h i j le]
  split_ifs with hij
  · subst j; field_simp
  · simp

/-! ## Differential -/

lemma homog_one {T : ℂ} (ne : T ≠ 0) (A : Matrix α α ℂ)
    (h : ShiftHomog (fun i => d i) (fun i => d i) 1 A) :
    (dil d T)⁻¹.val * A = (T⁻¹ • A) * (dil d T)⁻¹.val := by
  ext i j
  rw [dil_inv_val d ne, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases e : d i = d j + 1
  · rw [e, pow_succ]
    field_simp
  · rw [h (by dsimp; omega)]
    simp

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]

def moving (n : ℕ) (T : ℝ) (t : Holonomy.Site p ι) : GL (Ix n ι) ℂ :=
  move deg T (cmp n t)

lemma takes_moving (n) {T : ℝ} (ne : T ≠ 0) (t : Holonomy.Site p ι) :
    GradedScaling deg tatePeriod (moving n T t).val :=
  takes_move _ (by exact_mod_cast ne) (gradedScaling_cmp _ _)

open scoped Matrix.Norms.L2Operator

lemma moving_deriv {n} {t : ℂ → Holonomy.Site p ι} {w : ℂ}
    {z dz : Coord ι → ℂ}
    (deriv : HasDerivAt (fun s => (cmp n (t s)).val)
      (omega p n z dz * (cmp n (t w)).val) w)
    {T : ℝ} (ne : T ≠ 0) :
    HasDerivAt (fun s => (moving n T (t s)).val)
      (((T:ℂ)⁻¹ • omega p n z dz) * (moving n T (t w)).val) w := by
  simp only [moving, move, Units.val_mul]
  rw [← mul_assoc, ← mul_assoc, ← homog_one _ (by exact_mod_cast ne) _ (homog_omega p n z dz),
     mul_assoc _ (omega _ _ _ _) _]
  exact (deriv.const_mul _).mul_const _

end PathProfiles
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Labeling
section

/-!
# Equivariant labeling of a finite cover

Expand a path ending at `e` modulo `2^b`, relative to the marking at `e`.
The left multiplication matrix on the truncated word module compares paths
from `d` to `1` and from `d` to `e`. Conjugation and monodromy on the cover
give compatibility with Galois action and transport along short segments.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Curves Series Holonomy Matrix

namespace CoverLabeling

variable {p : Pole} {n b : ℕ} {ι : Type} {σ : Gal(ℂ/ℚ)}

abbrev Sheet (p : Pole) (n b : ℕ) := p.line.PathSheet p.oneQ Bool n (2^b)

variable (S : Sheet p n b) {d d' e e' : Dot p}

abbrev F (e : Dot p) := S.E.Fiber (algebraMap ℚ ℂ) e.z

def tag (e : Dot p) (x : F S e) : magnusImage (Bits b) Bool n :=
  S.label p.basis e.pt ((S.E.fiberOfSol e.pt).symm x)

/-- Label matrix adjusted for the endpoint marking. -/
def mat (e : Dot p) (x : F S e) : GL (W n) (Bits b) :=
  (gauge n _ 1 e)⁻¹ * labelGL (tag S e x)

theorem mat_gauge (d e : Dot p) (x : F S e) :
    gauge n _ d e * mat S e x = labelGL (tag S e x) * gauge n _ d 1 := by
  rw [mat, ← mul_assoc]
  have h : gauge n (Bits b) d e * (gauge n _ 1 e)⁻¹ = gauge n _ d 1 := by
    simp [Holonomy.gauge, ← map_inv, ← map_mul, Prod.mk_mul_mk, Dot.marking_one]
  rw [h, Holonomy.gauge]
  apply Units.ext
  simp only [Units.val_mul, switch_val, Dot.marking_one, labelGL_val]
  simpa using (leftMatrix_comm _ _).symm.eq

theorem mat_twist (e : Dot p) (g) (x : F S e) :
    mat S (e.twist g) x =
      (GeneralLinearGroup.map (Int.castRingHom _) (rho1 n 1 g))⁻¹ * mat S e x := by
  have h := gauge_twist n (Bits b) 1 e 1 g
  rw [Dot.twist_one] at h
  erw [mat, h, invProdEq89, mul_assoc]
  rfl

/-! ## Arithmetic transport -/

abbrev barGal (n b : ℕ) (σ : Gal(ℂ/ℚ)) (d e d' e' : Dot p) :
    GL (W n) (Bits b) :=
  GeneralLinearGroup.map (ZHat.mod (2^b))
    (p.basis.galMatrix n p.basis d.pt e.pt d'.pt e'.pt σ)

abbrev red (b : ℕ) {α : Type} [Fintype α] [DecidableEq α] :
    GL α ℤ_[2] →* GL α (Bits b) :=
  GeneralLinearGroup.map (PadicInt.toZModPow b)

theorem red_toTwo (g : GL (W n) ZHat) :
    red b (GeneralLinearGroup.map toTwo g) =
      GeneralLinearGroup.map (ZHat.mod (2^b)) g := by
  apply Units.ext
  ext i j
  exact (ZHat.mod_prime_pow Kummer.two b _).symm

theorem red_gal1 :
    red b (gal1 n σ d e d' e') =
      (gauge n _ d' e')⁻¹ * barGal n b σ d e d' e' * gauge n _ d e := by
  rw [gal1, map_mul, map_mul, map_inv, red_toTwo, red, map_gauge, map_gauge]

section
variable [ProGalois]

theorem tag_gal (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e')
    {x : F S e} {x' : F S e'} (hx : Sol.Conj σ x.val x'.val) :
    barGal n b σ d e d' e' * labelGL (tag S e x) =
      labelGL (tag S e' x') * barGal n b σ d 1 d' 1 := by
  obtain ⟨q,hq⟩ := p.basis.proLabel_surjective
    (x := (1 : Dot p).pt) (y := e.pt) (tag S e x)
  obtain ⟨q', h⟩ : ∃ q' : ProPath (1 : Dot p).pt e'.pt, ProPath.GalRel σ q q' :=
    ⟨_,ProPath.galRel σ (Dot.Rel.one σ).conj he.conj q⟩
  have htag : (tag S e' x').val.coeff =
      (barGal n b σ 1 e 1 e').val *ᵥ (tag S e x).val.coeff :=
    S.label_conj _ _ hx
  have hq' : p.basis.proLabel _ _ q' = tag S e' x' := by
    apply Subtype.ext
    apply coeff_injective
    rw [htag, ← hq]
    exact (p.basis.mod_galMatrix_proBetti _ p.basis (2^b) h).symm
  rw [← hq, ← hq']
  exact p.basis.mod_galMatrix_transport _ p.basis _ hd.conj h

theorem mat_gal (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e')
    {x : F S e} {x' : F S e'} (hx : Sol.Conj σ x.val x'.val) :
    red b (gal1 n σ d e d' e') * mat S e x =
      mat S e' x' * red b (gal1 n σ d 1 d' 1) := by
  rw [red_gal1, red_gal1]
  apply mul_left_cancel (a := gauge n _ d' e')
  rw [mul_assoc _ _ (mat S e x), mat_gauge, mul_assoc, mul_inv_cancel_left,
    ← mul_assoc _ _ (gauge n _ d 1), tag_gal S hd he hx,
    ← mul_assoc _ (mat S e' x'), mat_gauge]
  simp [mul_assoc]

end

/-! ## Short segment transport -/

abbrev point (e : Dot p) : Meromorphic.Base p.line := ⟨e.z, mem_base e⟩

abbrev route (d e : Dot p) : πpath (point d) (point e) :=
  (d.link e).map (p.line.solEquiv (algebraMap ℚ ℂ) : C(p.C, Meromorphic.Base p.line))

theorem direct_eq_route {w} (h : d.Sees w) :
    direct (point d) (point (d.go w)) = route d (d.go w) := by
  have ht : segment ℝ (point d).val (point (d.go w)).val ⊆ Meromorphic.Base p.line := by
    change segment ℝ d.z (d.go w).z ⊆ _
    rw [Dot.z_go h]
    exact fun v hv => (base_iff v).mpr (h hv)
  rw [direct_eq ht, segPath, route, ← Dot.proj_path (.mk (Dot.flight h))]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t : 2
  apply Subtype.ext
  change Path.segment d.z (d.go w).z t = (d.fly w t).z
  rw [Dot.z_go h, Dot.z_fly h]

theorem tag_route (d e : Dot p) (x : F S d) :
    tag S e (S.E.monodromy (route d e) x) =
      p.basis.bettiLabel _ _ (d.link e) * tag S d x := by
  rw [tag, tag, ← PathBasis.proLabel_of, ← S.label_tr]
  apply congrArg (S.label _ _)
  apply (S.E.fiberOfSol e.pt).injective
  erw [Equiv.apply_symm_apply, S.E.fiberOfSol_tr, Equiv.apply_symm_apply, ProPath.map_of,
    Cover.proMonodromy_of]
  rfl

theorem gauge_origin (d : Dot p) :
    gauge n (Bits b) 1 d = labelGL (p.basis.bettiLabel _ _ d.path) := by
  apply Units.ext
  simp [Holonomy.gauge, Dot.marking_one, switch_val, labelGL_val]
  rfl

theorem mat_route (d e : Dot p) (x : F S d) :
    mat S e (S.E.monodromy (route d e) x) = mat S d x := by
  rw [mat, tag_route, map_mul, gauge_origin, mat, gauge_origin]
  rw [show e.path = d.path.trans (d.link e) by simp [Dot.link],
    PathBasis.bettiLabel_trans, map_mul, invProdEq89,
    mul_assoc, inv_mul_cancel_left]

theorem mat_move {w} (h : d.Sees w) (x : F S (d.go w)) :
    mat S (d.go w) x =
      mat S d ((S.E.monodromy (direct (point d) (point (d.go w)))).symm x) := by
  rw [direct_eq_route h, ← mat_route S d (d.go w), Equiv.apply_symm_apply]

/-! ## Incorporation in the label pair -/

section
variable [Fintype ι] [DecidableEq ι] (L : Type)

/-- Repeated dual action in the main register of the pair. -/
def act : (ι → GL (W n) (Bits b)) →* Equiv.Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm.comp ((replicated L).comp (ComplexDigits.dual.comp tensorFamily))

theorem galPair_eq (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) :
    galPair n b L σ s s' =
      act L (fun j => red b (gal1 n σ (s (j,false)) (s (j,true))
        (s' (j,false)) (s' (j,true)))) := by
  simp only [galPair, galPerm, galBase, ComplexDigits.pDual, gal_eq_tensorFamily, MonoidHom.comp_apply, map_tensorFamily]
  rfl

theorem pairPerm_eq (i : ι) (g : Loop p) :
    pairPerm n b L i g = act L (fun j => if j = i then
      (GeneralLinearGroup.map (Int.castRingHom _) (rho1 n 1 g))⁻¹ else 1) := by
  simp only [pairPerm, hitBase, ComplexDigits.iDual, rho_apply, MonoidHom.comp_apply, map_tensorFamily,
    act, ← map_inv]
  congr 4
  funext j
  by_cases h : j = i
  · subst j
    simp [hit_apply]
  · rw [Pi.inv_apply, hit_apply, hit_apply, ite_eq_right, ite_eq_right, rho1_one, map_one,
      inv_one, ite_eq_right h] <;> simp [h]

end

def packet : Marker p n b where
  cover := S.E
  labels L i d x := act L (fun j => if j = i then mat S d x else 1)

theorem sound [ProGalois] : (packet S).Sound where
  pos := by
    change 0 < S.E.deg
    rw [S.deg_eq p.basis]
    exact Nat.card_pos
  budget := by
    obtain ⟨T,ht,hT,hdeg⟩ := S.split
    exact ⟨T.deg, Or.inl ⟨T,hT,ht,rfl⟩, hdeg⟩
  move L i d w hw := by
    have hz : (point (d.go w)).val = w := Dot.z_go hw
    conv_rhs => rw [← hz, Meromorphic.Point.move_coe]
    apply congrArg (Meromorphic.Point.mk _)
    funext x
    exact congrArg (fun m => act L (fun j => if j = i then m else 1)) (mat_move S hw x)
  twist L i d g := by
    apply congrArg (Meromorphic.Point.mk _)
    funext x
    simp only [packet, Marker.mark, pairPerm_eq, ← map_mul]
    apply congrArg (act L)
    funext j
    rw [Pi.mul_apply]
    split
    · exact mat_twist S d g x
    · rw [one_mul]
  gal L i σ s s' h x x' hx := by
    simp only [galPair_eq, packet, ← map_mul]
    apply congrArg (act L)
    funext j
    by_cases hji : j = i
    · subst j
      simpa [resets] using mat_gal S (h (i,false)) (h (i,true)) hx
    · simp [hji, resets]

end CoverLabeling

theorem HasMarkedCover.of_estimates [ProGalois] [Curves.Line.PathSheets] : HasMarkedCover where
  exists_sound p n b := by
    obtain ⟨S⟩ := Curves.Line.PathSheets.nonempty p.basis p.oneQ n (2^b)
    exact ⟨CoverLabeling.packet S, CoverLabeling.sound S⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Vertices
section

/-!
# Vertices

Sites together with slopes for a straight arc. Basic behaviors on
varying in a neighborhood of a given vertex, also evaluating a
nearby scalar.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Filter Topology

/-- Arc data. -/
abbrev Vertex (p : Pole) (ι : Type) := Holonomy.Site p ι × (Coord ι → ℂ)

namespace Vertex

variable {p : Pole} {ι : Type} (x : Vertex p ι) (z0 : ℂ)

noncomputable abbrev site : Holonomy.Site p ι := x.1
noncomputable abbrev slope : Coord ι → ℂ := x.2
noncomputable abbrev z : Coord ι → ℂ := x.site.z

/-- Coordinate pair (z, slope). -/
def state := (x.z, x.slope)

/-- Correspondence through σ. -/
def Rel (σ : Gal(ℂ/ℚ)) (x y : Vertex p ι) : Prop :=
  Holonomy.Site.Rel σ x.site y.site ∧ ∀ i, σ (x.slope i) = y.slope i

/-- Arc evaluation (for small z0). -/
def eval : Holonomy.Site p ι := x.site.ray x.slope z0

/-- Safe-to-evaluate. -/
def Sees : Prop := x.site.Sees (x.z + z0 • x.slope)

@[simp] theorem eval_zero : x.eval 0 = x.site := Holonomy.Site.ray_zero ..

@[simp] theorem sees_zero : x.Sees 0 := by simp [Sees,z]

theorem continuous_z : Continuous (z (p := p) (ι := ι)) :=
  Holonomy.Site.continuous_z.comp continuous_fst

theorem continuous_state : Continuous (state (p := p) (ι := ι)) :=
  continuous_z.prodMk continuous_snd

variable {x z0}

theorem Sees.atDot (h : x.Sees z0) (i) :
    (x.site i).Sees (x.z i + z0 * x.slope i) := h i

theorem eval_apply (x : Vertex p ι) (s) (i) :
    x.eval s i = (x.site i).go (x.z i + s * x.slope i) := rfl

theorem Sees.z_eval (h : x.Sees z0) :
    (x.eval z0).z = x.z + z0 • x.slope := Holonomy.Site.z_go h

theorem arc_data :
    Continuous (fun a : Vertex p ι × ℂ =>
      (a.1.site, a.1.z + a.2 • a.1.slope)) :=
  continuous_fst.fst.prodMk
    ((continuous_z.comp continuous_fst).add (continuous_snd.smul continuous_fst.snd))

theorem Sees.cont (h : x.Sees z0) :
    ContinuousAt (fun a : Vertex p ι × ℂ => a.1.eval a.2) (x,z0) :=
  (Holonomy.Site.continuousAt_go h).comp (x := (x,z0))
    (f := fun a : Vertex p ι × ℂ => (a.1.site,a.1.z + a.2 • a.1.slope))
    arc_data.continuousAt

theorem tendsto_eval {A : Type*} {f : Filter A} {X : A → Vertex p ι} {s : A → ℂ}
    (hx : Tendsto X f (𝓝 x)) (hs : Tendsto s f (𝓝 0)) :
    Tendsto (fun i => (X i).eval (s i)) f (𝓝 x.site) := by
  rw [← x.eval_zero]
  exact x.sees_zero.cont.tendsto.comp (hx.prodMk_nhds hs)

variable [Fintype ι]

theorem Sees.nhds (h : x.Sees z0) :
    ∀ᶠ a : Vertex p ι × ℂ in 𝓝 (x,z0), a.1.Sees a.2 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun a : Vertex p ι × ℂ =>
      (a.1.site i, (a.1.z + a.2 • a.1.slope) i)) :=
    ((continuous_apply i).comp arc_data.fst).prodMk ((continuous_apply i).comp arc_data.snd)
  exact (hc.continuousAt (x := (x,z0))).eventually (Dot.sees_open.eventually_mem (h i))

theorem Sees.dist_eval {y : Vertex p ι} (hx : x.Sees z0) (hy : y.Sees z0)
    (hs : ‖z0‖ ≤ 1) :
    dist (x.eval z0).z (y.eval z0).z ≤ 2 * dist x.state y.state := by
  rw [hx.z_eval, hy.z_eval, two_mul]
  apply (dist_add_add_le ..).trans
  refine add_le_add (le_max_left ..) ?_
  apply le_trans _ (show dist x.slope y.slope ≤ dist x.state y.state from le_max_right ..)
  rw [dist_smul₀]
  exact mul_le_of_le_one_left dist_nonneg hs

end Vertex

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Density
section

/-!
# Density on the boundary of analytic disks

Construct disks in a site chart whose boundary values approximate every point of
a smaller closed ball to prescribed accuracy.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Matrix Holonomy Filter Set Metric Topology

open Window in
private theorem interpolate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ}
    (nonneg : 0 ≤ R) {n} (v : Fin n → E) (b : ∀ j, ‖v j‖ ≤ R) :
    ∃ f : ℂ → E, AnalyticOnNhd ℂ f (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ R) ∧ ∀ j, ∃ c : Circle, f c = v j := by
  let p (z : ℂ) (j : Fin n) := z ^ j.val / (Real.sqrt n : ℂ)
  let q (z : ℂ) := p z ᵥ* dft n
  refine ⟨fun z => ∑ j, (q z j)^2 • v j, ?_, ?_, ?_⟩
  · unfold q vecMul dotProduct p
    intro z _; fun_prop
  · intro z hz
    have eq : q z ⬝ᵥ star (q z) = p z ⬝ᵥ star (p z) := by
      unfold q
      rw [star_vecMul, ← dotProduct_mulVec, mulVec_mulVec,
        dft_mul_conjTranspose, one_mulVec]
    have eq' : ∑ j, ‖q z j‖^2 = ∑ j, ‖p z j‖^2 := by
      apply Complex.ofReal_injective
      simpa [dotProduct,Complex.mul_conj,Complex.normSq_eq_norm_sq] using eq
    have h : ∑ j, ‖q z j‖^2 ≤ 1 := by
      rw [eq']
      calc
        _ ≤ ∑ _j : Fin n, 1/(n:ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          simp only [p, norm_div, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
          gcongr; exact pow_le_one₀ (by positivity)
            (pow_le_one₀ (by positivity) (mem_closedBall_zero_iff.mp hz))
        _ ≤ 1 := by
          simp; exact mul_inv_le_one
    calc
      _ ≤ ∑ j, ‖(q z j)^2 • v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖q z j‖^2 * R := Finset.sum_le_sum fun j _ => by
        rw [norm_smul,norm_pow]; gcongr; exact b j
      _ ≤ R := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left nonneg h
  · intro j
    have e k : q (sample j) k = if j = k then 1 else 0 := by
      simpa only [q, p, Matrix.mul_apply, dft_conjTranspose_apply, Matrix.one_apply, vecMul, dotProduct]
        using congrArg (fun M => M j k) (dft_conjTranspose_mul n)
    exact ⟨sample j, by simp [e, apply_ite (· ^ 2)]⟩

private theorem dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (x : E) {R ε : ℝ} (nonneg : 0 ≤ R) (pos : 0 < ε) :
    ∃ (f : ℂ → E) (c : E → Circle),
      AnalyticOnNhd ℂ f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) (closedBall x R) ∧
      ∀ y ∈ closedBall x R, dist (f (c y)) y ≤ ε := by
  obtain ⟨t,incl,fin,cover⟩ := (isCompact_closedBall x R).finite_cover_balls pos
  have := fin.fintype
  let e := Fintype.equivFin t
  obtain ⟨f,a,b,hit⟩ := interpolate nonneg (fun i => (e.symm i).val - x)
    (fun i => by rw [← dist_eq_norm]; exact incl (e.symm i).property)
  have close y : ∃ c : Circle, y ∈ closedBall x R → dist (f c + x) y ≤ ε := by
    by_cases hy : y ∈ closedBall x R
    · obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (cover hy)
      obtain ⟨c,r⟩ := hit (e ⟨z,hz⟩)
      exact ⟨c,fun _ => by
        rw [r,Equiv.symm_apply_apply,sub_add_cancel,dist_comm]; exact le_of_lt hz'⟩
    · exact ⟨1,fun h => False.elim (hy h)⟩
  choose c hc using close
  exact ⟨_,c,a.add analyticOnNhd_const,
    fun z hz => by simpa [mem_closedBall] using b z hz,hc⟩

variable {p : Pole} {ι : Type} [Fintype ι]

def SiteDisk (g : ℂ → Holonomy.Site p ι) : Prop :=
  AnalyticOnNhd ℂ (fun z => (g z).z) (closedBall 0 1) ∧
    ∀ z ∈ closedBall 0 1, ContinuousAt g z

lemma wander {I : Type} {l : Filter I} (ε : I → ℝ)
    (pos : ∀ i, 0 < ε i) (zero : Tendsto ε l (𝓝 0)) (t : Holonomy.Site p ι) :
    ∃ (g : I → ℂ → Holonomy.Site p ι) (w : I → Holonomy.Site p ι → Circle),
      (∃ K, IsCompact K ∧ ∀ i, MapsTo (g i) (closedBall 0 1) K) ∧
      (∀ i, SiteDisk (g i)) ∧
      ∀ a : I → Holonomy.Site p ι, Tendsto a l (𝓝 t) →
        Tendsto (fun i => g i (w i (a i))) l (𝓝 t) ∧
        ∀ᶠ i in l, dist (g i (w i (a i))).z (a i).z ≤ ε i := by
  obtain ⟨r,posr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp t.eventually_sees
  choose f w ana maps close using fun i => dense t.z (half_pos posr).le (pos i)
  have cont z (hz : z ∈ closedBall t.z (r/2)) : ContinuousAt t.go z :=
    (Holonomy.Site.continuousAt_go (h (closedBall_subset_closedBall
      (half_le_self posr.le) hz))).comp (x := z) (continuousAt_const.prodMk continuousAt_id)
  refine ⟨fun i => t.go ∘ f i, fun i u => w i u.z, ?_, ?_, ?_⟩
  · exact ⟨_, (isCompact_closedBall _ _).image_of_continuousOn
      (fun z hz => (cont z hz).continuousWithinAt), fun i _ hz => ⟨_, maps i hz,rfl⟩⟩
  · intro i
    refine ⟨fun z hz => (ana i z hz).congr ?_, fun z hz =>
      (cont _ (maps i hz)).comp (ana i z hz).continuousAt⟩
    have b : f i z ∈ ball t.z r := lt_of_le_of_lt (maps i hz) (half_lt_self posr)
    filter_upwards [(ana i z hz).continuousAt.eventually (isOpen_ball.eventually_mem b)]
      with u hu
    exact (Holonomy.Site.z_go (h (ball_subset_closedBall hu))).symm
  · intro a ha
    have z : Tendsto (fun i => (a i).z) l (𝓝 t.z) :=
      (Holonomy.Site.continuous_z.tendsto t).comp ha
    let v i := f i (w i (a i).z)
    have d : ∀ᶠ i in l, dist (v i) (a i).z ≤ ε i :=
      (z.eventually (closedBall_mem_nhds _ (half_pos posr))).mono fun i => close i _
    have zv : Tendsto v l (𝓝 t.z) := z.congr_dist <|
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (d.mono fun _ h => by rw [dist_comm]; exact h) zero
    refine ⟨?_, ?_⟩
    · change Tendsto (t.go ∘ v) _ _
      simpa only [Holonomy.Site.go_self] using (cont _ (mem_closedBall_self (half_pos posr).le)).tendsto.comp zv
    · filter_upwards [d,zv.eventually t.eventually_sees] with i hi sees
      change dist (t.go (v i)).z _ ≤ _
      rwa [Holonomy.Site.z_go sees]

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Puncture
section

/-!
# Returning disks for a moving path basis
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real PathProfiles Holonomy
open scoped Topology Matrix.Norms.L2Operator

/-- The two punctures, as complex numbers. -/
def puncture (p : Pole) (i : Bool) : ℂ := p.emb i

/-- Base-disk conclusion with one varying endpoint and comparison matrix
controlled in the moving basis (scale H to the degree). -/
def PathReturns : Prop :=
  ∀ (p : Pole) (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ H : ℝ, 1 ≤ H → ∀ (x : Holonomy.Site p ι) (i : Coord ι) (t : ℂ),
          Clear (puncture p) (A * H) (x i).z → dist (x i).z t ≤ exp (A * H) →
          ‖(moving n H x).val‖ ≤ A →
            ∃ d : ℂ → Dot p,
              (∀ z ∈ closedBall 0 1, ∀ᶠ w in 𝓝 z, ContinuousAt d w) ∧
              d 0 = x i ∧
              (∀ z ∈ closedBall 0 1, ‖(moving n H (x.slot i (d z))).val‖ ≤ B) ∧
              Returns (puncture p) H B ε (x i).z t (Dot.z ∘ d)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Twists
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Calibration Filter Topology

variable {p : Plan}

/-- The path-wire rack with the natural word label type. -/
abbrev pathRack (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ → ℕ) : Rack :=
  fun n => Presentation.Reg.mkOf fun b => Calibration.Site b → ComplexDigits (B n) (Ix d ι)

/-- Bandwidth cutoff. -/
def BandFits (p : Plan) (B : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, (B n : ℝ) ≤ C * Real.log (p.K n)

/-- Twist permutations at bus level (not word level).
They are meant to be Galois actions on path coordinates. -/
abbrev Twists (f : SelectedScales p) (d : ℕ) (ι : Type) (B : ℕ → ℕ) :=
  ∀ i : f.I, p.P → Equiv.Perm (ComplexDigits (B (f.n i)) (Ix d ι))

variable {P : Pole} {ι : Type}

def Vertex.HasHeight (X : Vertex P ι) (μ : Places.Law) (h : ℝ) : Prop :=
  ∀ j, μ.h (X.z j) ≤ h ∧ μ.h (X.slope j) ≤ h

section

variable [Fintype ι] [DecidableEq ι]

structure Propagates (f : SelectedScales p) (d : ℕ) (B : ℕ → ℕ)
    (X : Vertex P ι) (tw : Twists f d ι B)
    (Y : ℕ → Vertex P ι) (Z : f.I → p.P → ℕ → Vertex P ι) : Prop where
  height : ∀ᶠ n in p.U, (Y n).HasHeight (p.μ n) (p.h n)
  tendsto (s) : Tendsto (fun a => Z a.1 s a.2) (Filter.curry f.V cloud) (𝓝 X)
  fast (s) (c : ℝ) (hc : 0 < c) : ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    dist (Z i s b).state X.state ≤ Real.exp (-c * p.K (f.n i))
  matched (s) : ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    f.σ i s b Complex.I = Complex.I ∧
    Vertex.Rel (f.σ i s b) (Y (f.n i)) (Z i s b) ∧
    galBase d (B (f.n i)) (f.σ i s b) (Y (f.n i)).site (Z i s b).site = tw i s

def Seed (f : SelectedScales p) (d : ℕ) (B : ℕ → ℕ)
    (X : Vertex P ι) (tw : Twists f d ι B) : Prop :=
  ∃ Y Z, Propagates f d B X tw Y Z

/-- Repeat bus action on the word. -/
abbrev wordTwist {d : ℕ} {B : ℕ → ℕ} {f : SelectedScales p}
    (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ) :
    Equiv.Perm (pathRack d ι B (f.n i) b) :=
  replicated (Calibration.Site b) (tw i s)

end

/-! ## Phase in a vertex -/

theorem tendsto_outer : Tendsto outer atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
    (tendsto_id.const_mul_atTop (show (0:ℝ) < 4 by norm_num)).atTop_div_const (by norm_num : (0:ℝ) < 5)

theorem tendsto_phase {A : Type*} {l : Filter A} {n} (hn : Tendsto n l p.U)
    (w : Waist p) (q : A → Phase) :
    Tendsto (fun a => Phase.z (w.S (n a)) (q a)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Phase.norm_z_le (w.S_pos _).le _)
      (tendsto_outer.comp (w.S_grows.comp hn))

noncomputable abbrev Vertex.nominal (X : Vertex P ι) (w : Waist p) (n : ℕ) (q : Phase) :
    Holonomy.Site P ι :=
  X.eval (Phase.z (w.S n) q)

theorem Vertex.tendsto_nominal (X : Vertex P ι) (f : SelectedScales p) (w : Waist p) (q : f.I → Phase) :
    Tendsto (fun i => X.nominal w (f.n i) (q i)) f.V (𝓝 X.site) :=
  Vertex.tendsto_eval tendsto_const_nhds (tendsto_phase f.tendsto w q)

theorem BandFits.width_bound {B} (h : BandFits p B) (J : Type) [Finite J] :
    ∃ C : ℝ, ∀ᶠ n in p.U, width (ComplexDigits (B n) J) ≤ C * Real.log (p.K n) := by
  obtain ⟨C,h⟩ := h
  refine ⟨Nat.card J * (2*C*Real.log 2), h.mono fun n hn => ?_⟩
  rw [ComplexDigits.width_eq, mul_assoc _ _ (Real.log (p.K n)), mul_right_comm _ (Real.log 2), mul_assoc 2 C]
  gcongr

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Steps
section

/-!
# Steps between waypoints

A step gives an exact matrix at each inner index. Its endpoints correspond to
sites in the iterated limit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Matrix Holonomy
open scoped Kronecker

/-! Scoped instances for the finite path index sets. -/

namespace Speed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a : ℕ}

scoped instance : Fintype (ComplexDigits a (Ix d ι)) := inferInstance
scoped instance : DecidableEq (ComplexDigits a (Ix d ι)) := inferInstance

end Speed

open Speed

/-- A leg between waypoints. -/
inductive Leg (N : Type) (d : ℕ) (ι : Type) where
| travel (x y : N) (j : ι)
| pull (x : N) (u v : Ix d ι → ℤ)
| reflect (x : N)

variable {N : Type} {d : ℕ} {P : Pole} {ι : Type}

def Leg.src : Leg N d ι → N
| travel x .. | pull x .. | reflect x => x

def Leg.dst : Leg N d ι → N
| travel _ y .. | pull y .. | reflect y => y

section
variable [Fintype ι] [DecidableEq ι]

/-- The ideal permutation. -/
def Leg.ideal (a : ℕ) (L : Type) : Leg N d ι → Equiv.Perm (RegisterPair a L (Ix d ι))
| travel .. => 1
| pull _ u v => cable a L u v
| reflect .. => mirror a L (Ix d ι)

/-- Exact analytic matrix, given endpoints. -/
noncomputable def Leg.trueMat (s : N → Holonomy.Site P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D : ℕ) : Leg N d ι →
    Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι)) ℂ
| travel x y j => Meromorphic.exactTransport (mark d a L j (s x (j,true))) (mark d a L j (s y (j,true))) D
| pull _ u v => 1 ⊗ₖ (cable a L u v).pmat ℂ
| reflect .. => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat ℂ

end

/-- Differ at most on target slot j. -/
def Replace (j : ι) (x y : Holonomy.Site P ι) : Prop :=
  ∀ k, k ≠ (j,true) → x k = y k

/-- Column compares to the unit. -/
def Green [Fintype ι] [DecidableEq ι] (v : Ix d ι → ℤ) (x : Holonomy.Site P ι) : Prop :=
  (cmp d x).val *ᵥ (fun j => (v j : ℂ)) = Pi.single emptyIx 1

open Calibration Filter Topology

variable {p : Plan}

/-- Waypoint interpretation. -/
structure Node (f : SelectedScales p) (P : Pole) (ι : Type) where
  ref : Holonomy.Site P ι
  site : f.I → Holonomy.Site P ι
  actual : f.I → ℕ → Holonomy.Site P ι
  tendsto : Tendsto site f.V (𝓝 ref)
  inner : ∀ᶠ i in f.V, Tendsto (actual i) cloud (𝓝 (site i))

variable [Fintype ι] [DecidableEq ι] {f : SelectedScales p}

/-- Leg suitable for the three geometry estimates, given node interpretation. -/
def Leg.Allowed (r : N → Node f P ι) : Leg N d ι → Prop
| travel x y j => ∀ᶠ i in f.V, Replace j ((r x).site i) ((r y).site i)
| pull x _ v => ∀ᶠ i in f.V, Green v ((r x).site i)
| reflect .. => True

variable (d ι)

/-- Label pair rack. -/
abbrev duoRack (B) := (pathRack d ι B).prod (pathRack d ι B)

/-- Pair with mode. -/
abbrev wireRack (B D) := (modeRack D).prod (duoRack d ι B)

/-- Pair with doubled mode. -/
abbrev doubleRack (B D) := (mode2Rack D).prod (duoRack d ι B)

variable {d ι}

/-- Exact analytic matrix at one leg and sample. -/
noncomputable def Leg.matrix (B D) (r : N → Node f P ι) (i : f.I) (e : Leg N d ι) :
    Presentation.Mats (wireRack d ι B D (f.n i)).toFrame (wireRack d ι B D (f.n i)).toFrame :=
  fun b => e.trueMat (fun x => (r x).actual i b) (B (f.n i)) (Calibration.Site b) (D (f.n i) b)

omit [Fintype ι] [DecidableEq ι] in
theorem Node.inner_dot (x : Node f P ι) (j : Coord ι) :
    ∀ᶠ i in f.V, Tendsto (fun b => x.actual i b j) cloud (𝓝 (x.site i j)) :=
  x.inner.mono fun _ hi => tendsto_pi_nhds.mp hi j

/-! ## Mode interface to Leakage -/

theorem Modes.tuned {n : ℕ} {η : ℝ} {D : ℕ → ℕ+}
    (h : Modes p n η D) (hη : 0 < η) :
    Leakage.Tuned (p.sky n) (fun b => D b) (η/2) (H p n) := by
  unfold Modes at h
  exact ⟨half_pos hη, H_pos p n,
    h.eventually (Icc_mem_nhds (half_lt_self hη) (show η < 4*(η/2) by linarith))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basic
section

/-!
# Rescaling the comparison matrix

The degree of a tuple of words is the sum of its lengths. It determines the
diagonal change of basis for the inverse comparison matrix.

Bounds on disks use the scale `H = K √(log K)`. The interpolation scale
`T = K log K` grows faster than `H`, although their logarithms are asymptotic.
Rescaling by `T` makes the horizontal variation tend to zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
open Filter Topology Metric Matrix Holonomy MovingFlags
variable {I : Type} {u : Ultrafilter I} {K S : LogScale u} {α : Type}
variable {p : Pole} {ι : Type} [DecidableEq ι] [Fintype ι] {n N : ℕ}

def basis (u : Ultrafilter I) (n : ℕ) (t : I → Holonomy.Site p ι) :
    GL (Ix n ι) (UltraGerm u ℂ) :=
  linearGerm u (fun i => (cmp n (t i))⁻¹)

/-- Site profile. -/
def day (u : Ultrafilter I) (n : ℕ) (t : I → Holonomy.Site p ι) :
    Profile u (Ix n ι) :=
  paired deg (basis u n t)

section limit
open scoped Matrix.Norms.L2Operator
variable [Fintype α] [DecidableEq α] {d : α → ℕ}

lemma tendsto_move {M : I → GL α ℂ} {x : ℂ} (ne : x ≠ 0)
    {B : Matrix α α ℂ} (lim : Tendsto (fun i => (M i).val) u (𝓝 B))
    (takes : ∀ᶠ i in u, GradedScaling d x (M i).val)
    {r : I → ℝ} (grows : Tendsto r u atTop) :
    Tendsto (fun i => move d (r i) (M i)) u (𝓝 (dil d x)) := by
  apply (Units.isOpenEmbedding_val (R := Matrix α α ℂ)).isEmbedding.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  simp only [Function.comp_apply,dil_val _ ne]
  by_cases h : d a ≤ d b
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [takes, grows.eventually (eventually_gt_atTop 0)] with i t hi
    exact (takes_move _ (Complex.ofReal_ne_zero.mpr hi.ne') t a b h).symm
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge h)
  rw [diagonal_apply_ne _ (by rintro rfl; exact h le_rfl)]
  have tz : Tendsto (fun i => (r i : ℂ)⁻¹) u (𝓝 0) := by
    simpa using grows.inv_tendsto_atTop.ofReal
  have t := (tz.pow (m+1)).mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim a) b)
  rw [zero_pow (by omega),zero_mul] at t
  refine t.congr' ?_
  filter_upwards [grows.eventually (eventually_gt_atTop 0)] with i hi
  have hne := Complex.ofReal_ne_zero.mpr hi.ne'
  rw [move_apply _ hne, hm, add_assoc, inv_pow, pow_add _ (d b)]
  field_simp

def mist (K : LogScale u) (i : I) : ℝ := K.height i * √(K.log.height i)
def high (K : LogScale u) (i : I) : ℝ := K.height i * K.log.height i

lemma mist_grows (K : LogScale u) : Tendsto (mist K) u atTop :=
  K.grows.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp K.log.grows)

lemma high_grows (K : LogScale u) : Tendsto (high K) u atTop :=
  K.grows.atTop_mul_atTop₀ K.log.grows

def ControlledProfile (K : LogScale u) (n : ℕ) (t : I → Holonomy.Site p ι) : Prop :=
  Tendsto (fun i => moving n (high K i) (t i)) u (𝓝 (dil deg tatePeriod))

variable {t : I → Holonomy.Site p ι} {s : Holonomy.Site p ι}

lemma calm (ht : Tendsto t u (𝓝 s)) : ControlledProfile K n t :=
  tendsto_move tatePeriod_ne_zero
    (((continuous_cmp n).tendsto s).comp ht)
    (.of_forall fun _ => gradedScaling_cmp _ _) (high_grows K)

lemma moving_mist (ht : Tendsto t u (𝓝 s)) :
    Tendsto (fun i => moving n (mist K i) (t i)) u (𝓝 (dil deg tatePeriod)) :=
  tendsto_move tatePeriod_ne_zero
    (((continuous_cmp n).tendsto s).comp ht)
    (.of_forall fun _ => gradedScaling_cmp _ _) (mist_grows K)

lemma calm_of_mist {B : ℝ} (b : ∀ᶠ i in u, ‖(moving n (mist K i) (t i)).val‖ ≤ B) :
    ControlledProfile K n t := by
  obtain ⟨M,_,lim⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds'
    (u.map fun i => (moving n (mist K i) (t i)).val)
    (b.mono fun i => mem_closedBall_zero_iff.mpr)
  have pos := (mist_grows K).eventually (eventually_gt_atTop 0)
  have h := tendsto_move tatePeriod_ne_zero (B := M)
    (M := fun i => moving n (mist K i) (t i)) lim
    (pos.mono fun _ hi => takes_moving _ hi.ne' _)
    (r := fun i => √(K.log.height i)) (Real.tendsto_sqrt_atTop.comp K.log.grows)
  refine h.congr' ?_
  filter_upwards [pos, K.log.grows.eventually (eventually_gt_atTop 0)] with i hi pi
  unfold moving
  rw [move_again _ (Complex.ofReal_ne_zero.mpr hi.ne')
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pi).ne'),
    ← Complex.ofReal_mul]
  simp only [mist, high, mul_assoc, Real.mul_self_sqrt pi.le]

end limit

section horizontal
open scoped Matrix.Norms.Operator

private def spin (t : ℂ → Holonomy.Site p ι) (n) (T : ℝ) (z : ℂ) : GL (Ix n ι) ℂ :=
  dil deg tatePeriod * (moving n T (t z))⁻¹

private lemma horizontal {t : ℂ → Holonomy.Site p ι} (disk : SiteDisk t) {T : ℝ} (ne : T ≠ 0) :
    Interpolation.Horizontal (fun w => deg w) (fun z => (spin t n T z).val) := by
  have analytic z (hz : z ∈ closedBall (0:ℂ) 1) :
      AnalyticAt ℂ (fun w => (spin t n T w).val) z := by
    simp only [spin,Units.val_mul,GeneralLinearGroup.coe_inv]
    apply analyticAt_const.mul
    refine AnalyticAt.op_inv ?_ (moving n T (t z)).isUnit
    unfold moving move
    simp only [Units.val_mul]
    exact (analyticAt_const.mul (analytic_cmp n (disk.2 z hz) (disk.1 z hz))).mul analyticAt_const
  refine ⟨analytic, fun z hz => ?_⟩
  let ω := ((T:ℂ)⁻¹ • omega p n (t z).z (deriv (Holonomy.Site.z ∘ t) z))
  let g w := (spin t n T w).val
  have gd : HasDerivAt g (deriv g z) z := (analytic z hz).differentiableAt.hasDerivAt
  have md : HasDerivAt (fun w => (moving n T (t w)).val) (ω * (moving n T (t z)).val) z :=
    moving_deriv (deriv_cmp n (disk.2 z hz) (disk.1 z hz).differentiableAt.hasDerivAt) ne
  have h := gd.mul md
  have e : (g * (fun w => (moving n T (t w)).val)) = fun _ => (dil deg tatePeriod).val :=
    funext fun _ => by simp [g,spin,mul_assoc]
  rw [e] at h
  have a := h.unique (hasDerivAt_const z _)
  rw [← mul_assoc, ← add_mul, ← zero_mul (moving n T (t z)).val,
      (moving n T (t z)).isUnit.mul_left_inj,
      ← eq_neg_iff_add_eq_zero, ← mul_neg] at a
  change ShiftHomog _ _ _ (_ * deriv g z)
  rw [a, ← GeneralLinearGroup.coe_inv, ← Matrix.mul_assoc]
  unfold g
  rw [Units.inv_mul, Matrix.one_mul]
  unfold ω
  rw [← neg_smul]
  exact (homog_omega ..).smul _

lemma uniform {J : I → Sort*} [∀ i, Nonempty (J i)] {P : ∀ i, J i → Prop}
    (h : ∀ f : ∀ i, J i, ∀ᶠ i in u, P i (f i)) :
    ∀ᶠ i in u, ∀ j, P i j := by
  classical
  exact (h (fun i => Classical.epsilon fun j => ¬ P i j)).mono fun i p j => by
    by_contra bad; exact Classical.epsilon_spec (p := fun j => ¬ P i j) ⟨j,bad⟩ p

private lemma tiny {t : I → ℂ → Holonomy.Site p ι}
    (disk : ∀ᶠ i in u, SiteDisk (t i))
    (calm : ∀ z : DiscPoints I, ControlledProfile K n (fun i => t i (z i))) :
    Interpolation.ShrinkingDisk u (fun w => deg w)
      (fun i z => (spin (t i) n (high K i) z).val) where
  horiz := by
    filter_upwards [disk,(high_grows K).eventually (eventually_gt_atTop 0)] with i hi pi
    exact horizontal hi pi.ne'
  small ε pos := by
    have : Nonempty (closedBall (0:ℂ) 1) := ⟨0,mem_closedBall_self zero_le_one⟩
    apply Eventually.mono (p := fun i => ∀ z : closedBall (0:ℂ) 1,
      dist (spin (t i) n (high K i) z).val 1 ≤ ε)
      _ (fun i h z hz => by rw [← dist_eq_norm]; exact h ⟨z,hz⟩)
    apply uniform
    intro z
    have s : Tendsto (fun i => spin (t i) n (high K i) (z i)) u (𝓝 1) := by
      simpa only [spin,mul_inv_cancel] using (calm z).inv.const_mul (dil deg tatePeriod)
    exact ((Units.continuous_val.tendsto _).comp s).eventually (closedBall_mem_nhds _ pos)

end horizontal

section dial
variable [Fintype α] [DecidableEq α]

lemma dil_eq_beam (d : α → ℕ) (a : ℂˣ) :
    dil d a.val = beam d a :=
  Units.ext (by rw [dil_val _ a.ne_zero, beam_val])

lemma tall_D (d : α → ℕ) :
    K.tall.D d = linearGerm u (fun i => dil d (high K i)) := by
  let x i : ℂˣ := if h : (high K i : ℂ) ≠ 0 then Units.mk0 _ h else 1
  have hx : ∀ᶠ i in u, (x i).val = (high K i : ℂ) := by
    filter_upwards [(high_grows K).eventually (eventually_gt_atTop 0)] with i hi
    unfold x
    rw [dite_eq_left (Complex.ofReal_ne_zero.mpr hi.ne')]
    rfl
  rw [WeightScale.D,K.tall_eq x (hx.mono fun _ e => by rw [e, high, Complex.ofReal_mul]),
      ← linearGerm_beam]
  exact linearGerm_congr (hx.mono fun _ e => by dsimp only; rw [← dil_eq_beam,e])

lemma dress_basis (t : I → Holonomy.Site p ι) :
    K.tall.dress deg (basis u n t) =
      linearGerm u (fun i => (moving n (high K i) (t i))⁻¹) := by
  rw [WeightScale.dress, tall_D, ← linearGerm_inv, basis, ← linearGerm_mul, ← linearGerm_mul]
  exact congrArg _ (funext fun i => move_inv ..)

lemma val_sub {g : I → GL α ℂ} {g₀} (hg : Tendsto g u (𝓝 g₀)) :
    K.All .sub (linearGerm u g).val := by
  intro a b
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    ((Units.continuous_val.tendsto g₀).comp hg) a) b
  exact K.sub_of_bounded _ (h.norm.eventually (ge_mem_nhds (lt_add_one _)))

lemma guard_sub {g : I → GL α ℂ} {g₀} (hg : Tendsto g u (𝓝 g₀)) :
    K.Guard .sub (linearGerm u g) :=
  ⟨val_sub hg, by rw [← linearGerm_inv]; exact val_sub hg.inv⟩

variable {t : I → Holonomy.Site p ι}

lemma ControlledProfile.guard (h : ControlledProfile K n t) : K.log.Guard .sub (K.tall.dress deg (basis u n t)) := by
  rw [dress_basis]
  exact guard_sub h.inv

lemma ControlledProfile.tame (h : ControlledProfile K n t) (mid : IntermediateScale K S) (b : ∀ w : Ix n ι, deg w ≤ N) :
    (day u n t).ScaledTame K.tall S N :=
  paired_tame mid b h.guard

lemma lit {T : I → ℂ → Holonomy.Site p ι}
    (mid : IntermediateScale K S) (b : ∀ w : Ix n ι, deg w ≤ N)
    (disk : ∀ᶠ i in u, SiteDisk (T i))
    (calm : ∀ z : DiscPoints I, ControlledProfile K n (fun i => T i (z i))) :
    Interpolable K.tall S N (fun z => day u n (fun i => T i (z i))) := by
  apply Interpolable.paired mid _ b _ ⟨deg,_,tiny disk calm⟩ rfl
    (linearGerm u (fun _ => (dil deg tatePeriod)⁻¹)) (guard_sub tendsto_const_nhds)
  intro z
  rw [dress_basis, HorizontalDisc.see, ← linearGerm_mul]
  exact congrArg _ (funext fun i => (inv_mul_cancel_left _ _).symm)

end dial

lemma day_eq_sampleFrame (t : I → Holonomy.Site p ι) :
    day u n t = {
      wt := deg
      act := sampleFrame u deg (fun i => (cmp n (t i))⁻¹)
      dorm := sampleFrame u deg (fun i => (cmp n (t i))⁻¹)
    } := rfl

open scoped Matrix.Norms.Operator in
lemma tame {t : I → Holonomy.Site p ι} {s} (ht : Tendsto t u (𝓝 s)) (b : ∀ w : Ix n ι, deg w ≤ N) :
    (day u n t).Tame K S N := by
  have h₀ : Tendsto (fun i => cmp n (t i)) u (𝓝 (cmp n s)) :=
    (Units.isOpenEmbedding_val (R := Matrix (Ix n ι) (Ix n ι) ℂ)).isEmbedding.tendsto_nhds_iff.mpr
      (((continuous_cmp n).tendsto s).comp ht)
  have h (r : LogScale u) : r.Guard .sub (basis u n t) := guard_sub h₀.inv
  refine ⟨b,b,b,(h S).toMild.val,(h S).toMild.rev,(h K.log).val,(h K.log).rev, ?_⟩
  intro a b lt
  change seqGerm u (fun i => (cmp n (t i))⁻¹.val a b) = 0
  exact Germ.coe_eq.mpr (.of_forall fun i =>
    ((gradedScaling_cmp n (t i)).inv (mul_inv_cancel₀ tatePeriod_ne_zero)).ge lt)

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Path
section

/-!
# The path case

We cut the lifted return disk by controlling relative frame coefficients
in a moving basis. To make the derivative coefficients very small,
use a large constant times the desired scale, then undo this change
(a fixed cost).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real PathProfiles Holonomy
open scoped Topology Matrix.Norms.L2Operator

section

/-! Companion estimate: cost of the connection form. -/
variable (p : Pole) (n : ℕ)

theorem norm_form (x v : ℂ) (b : Bool) :
    ‖form p x v b‖ = ‖v‖ / dist x (puncture p b) := by
  simp [form, puncture, Ring.inverse_eq_inv, dist_eq_norm, div_eq_mul_inv]

theorem norm_omega1_entry (x y dx dy : ℂ) (w v : W n) :
    ‖omega1 p n x y dx dy w v‖ ≤
      (∑ b, ‖dy‖ / dist y (puncture p b)) + ∑ b, ‖dx‖ / dist x (puncture p b) := by
  rw [omega1, Matrix.sub_apply, left_letters, right_letters]
  simp_rw [← norm_form]
  apply (norm_sub_le ..).trans
  apply add_le_add
  all_goals
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ => ?_)
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_omega_entry (z dz : Coord ι → ℂ) (w v : Ix n ι) :
    ‖omega p n z dz w v‖ ≤
      ∑ i, ∑ b, ‖dz i‖ / dist (z i) (puncture p b) := by
  rw [omega, Matrix.sum_apply, Fintype.sum_prod_type]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [slot_eq, Fintype.sum_bool]
  split
  · exact norm_omega1_entry ..
  · rw [norm_zero]; positivity

theorem norm_omega (z dz : Coord ι → ℂ) :
    ‖omega p n z dz‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 *
      ∑ i, ∑ b, ‖dz i‖ / dist (z i) (puncture p b) := by
  rw [sq]
  exact Matrix.l2_opNorm_le_of_entry _ (norm_omega_entry p n z dz)

theorem norm_omega_single (z : Coord ι → ℂ) (i : Coord ι) (v : ℂ) :
    ‖omega p n z (Pi.single i v)‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 *
      ∑ b, ‖v‖ / dist (z i) (puncture p b) := by
  apply (norm_omega ..).trans
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

end

open Filter

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Clear.safe {D : ℝ} {z : ℂ} (h : Clear (puncture p) D z) : Safe p z :=
  ⟨by simpa [puncture] using h.ne false, by simpa [puncture] using h.ne true⟩

-- As in Curves.Taylor.SpectralProof, lift on a ball.
private lemma dots {H B ε : ℝ} {t : ℂ} {x : Dot p} {f : ℂ → ℂ}
    (hf : Returns (puncture p) H B ε x.z t f) :
    ∃ d : ℂ → Dot p, (∀ z ∈ (closedBall (0 : ℂ) 1), ∀ᶠ w in 𝓝 z, ContinuousAt d w) ∧ d 0 = x ∧
      Returns (puncture p) H B ε x.z t (Dot.z ∘ d) := by
  classical
  obtain ⟨R, hr, ha, hm⟩ := thicken hf.analytic p.safe_open (fun z hz => (hf.core z hz).safe)
  have hs : (closedBall (0 : ℂ) 1) ⊆ ball 0 R := closedBall_subset_ball hr
  have h0 := hs (show (0:ℂ) ∈ (closedBall (0 : ℂ) 1) by simp)
  let F : C(ball (0:ℂ) R, p.C) := ⟨_, (ContinuousOn.domRestrict
    (show ContinuousOn (p.point ∘ f) _ from fun z hz =>
      (p.point_cont (hm hz)).comp_continuousWithinAt (ha.continuousOn z hz)))⟩
  let := (convex_ball (0:ℂ) R).contractibleSpace ⟨_, h0⟩
  let := (convex_ball (0:ℂ) R).locallyPathConnectedSpace
  have hpt : x.pt = F ⟨0,h0⟩ := by
    change x.pt = p.point (f 0)
    rw [hf.center, Dot.z, Pole.point_z]
  obtain ⟨g, g0, he⟩ := (Dot.covering.existsUnique_continuousMap_lifts F _ _ hpt).exists
  let d z := if hz : z ∈ ball 0 R then g ⟨z,hz⟩ else x
  have cd : ContinuousOn d (ball 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (ball 0 R).domRestrict d = ⇑g from funext (fun z => dite_eq_left z.property)]
    exact g.continuous
  refine ⟨d, fun z hz => ?_, by simpa only [d, dite_eq_left h0] using g0, hf.congr (fun z hz => ?_)⟩
  · filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
    exact cd.continuousAt (isOpen_ball.mem_nhds hw)
  · filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
    rw [Function.comp_apply, show d w = g ⟨w,hw⟩ from dite_eq_left hw]
    exact (congrArg p.z (congrFun he ⟨w, hw⟩)).trans (p.z_point (hm hw))

variable (n : ℕ) (T : ℝ) (x : Holonomy.Site p ι) (i : Coord ι)

private def rel (e : Dot p) :=
  moving n T (x.slot i e) * (moving n T x)⁻¹

private def coeff (e : Dot p) (j : Ix n ι × Ix n ι) :=
  ((rel n T x i e).val - 1) j.1 j.2

private lemma coeff_zero (j) : coeff n T x i (x i) j = 0 := by
  simp [coeff, rel]

private lemma coeff_der {d : ℂ → Dot p} (hT : T ≠ 0) {z v : ℂ} (hc : ContinuousAt d z)
    (hd : HasDerivAt (Dot.z ∘ d) v z) (j) :
    HasDerivAt (fun t => coeff n T x i (d t) j)
      ((((T:ℂ)⁻¹ • omega p n (x.slot i (d z)).z (Pi.single i v)) *
        (rel n T x i (d z)).val) j.1 j.2) z := by
  let s t := x.slot i (d t)
  have hsc : ContinuousAt s z := (Holonomy.Site.continuous_slot i).continuousAt.comp
    (continuousAt_const.prodMk hc)
  have hsz : HasDerivAt (Holonomy.Site.z ∘ s) (Pi.single i v) z := by
    apply hasDerivAt_pi.mpr
    intro k
    simp only [Function.comp_apply, s, Holonomy.Site.slot_z]
    by_cases h : k = i
    · subst k
      simp only [Function.update_self, Pi.single_eq_same]
      exact hd
    · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
      exact hasDerivAt_const ..
  have hm := moving_deriv (deriv_cmp n hsc hsz) hT
  have h := (hm.mul_const (moving n T x)⁻¹.val).sub_const 1
  rw [mul_assoc] at h
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h j.1) j.2

private lemma coeff_an {d : ℂ → Dot p} (hT : T ≠ 0)
    (hc : ∀ z ∈ (closedBall (0 : ℂ) 1), ∀ᶠ w in 𝓝 z, ContinuousAt d w)
    (ha : AnalyticOnNhd ℂ (Dot.z ∘ d) (closedBall (0 : ℂ) 1)) (j) :
    AnalyticOnNhd ℂ (fun t => coeff n T x i (d t) j) (closedBall (0 : ℂ) 1) := by
  intro z hz
  have h : {t | ContinuousAt d t ∧ AnalyticAt ℂ (Dot.z ∘ d) t} ∈ 𝓝 z :=
    (hc z hz).and (ha z hz).eventually_analyticAt
  refine DifferentiableOn.analyticAt (fun t ht => ?_) h
  exact (coeff_der n T x i hT ht.1 ht.2.differentiableAt.hasDerivAt j).differentiableAt.differentiableWithinAt

private lemma rel_norm {e : Dot p} (h : ∀ j, ‖coeff n T x i e j‖ ≤ 1) :
    ‖(rel n T x i e).val‖ ≤ (Fintype.card (Ix n ι) : ℝ)^2 * 2 := by
  rw [sq]
  refine Matrix.l2_opNorm_le_of_entry _ (fun j k => ?_)
  let M := (rel n T x i e).val
  change ‖M j k‖ ≤ 2
  rw [← sub_add_cancel M 1, Matrix.add_apply, show (2:ℝ) = 1 + 1 by norm_num]
  refine (norm_add_le ..).trans (add_le_add (h (j,k)) ?_)
  rw [Matrix.one_apply]
  split <;> simp

private lemma coeff_bound {d : ℂ → Dot p} (hT : 0 < T) {z : ℂ}
    (hc : ContinuousAt d z) (hd : DifferentiableAt ℂ (Dot.z ∘ d) z)
    (h : ∀ j, ‖coeff n T x i (d z) j‖ ≤ 1) (j) :
    ‖deriv (fun t => coeff n T x i (d t) j) z‖ ≤
      ((Fintype.card (Ix n ι) : ℝ)^4 * 2 / T) *
        ∑ b, ‖deriv (Dot.z ∘ d) z‖ / dist ((Dot.z ∘ d) z) (puncture p b) := by
  rw [(coeff_der n T x i hT.ne' hc hd.hasDerivAt j).deriv]
  apply (Matrix.norm_entry_le_l2_opNorm ..).trans
  apply (norm_mul_le ..).trans
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (norm_omega_single ..) (by positivity))
    (rel_norm n T x i h) (norm_nonneg _) (by positivity)).trans_eq
  rw [Holonomy.Site.slot_z, Function.update_self, Function.comp_apply]
  ring

private def fee (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S A : ℝ) :=
  let D : Matrix.GeneralLinearGroup (Ix n ι) ℂ := dil deg S
  ‖D.val‖ * ((Fintype.card (Ix n ι) : ℝ)^2 * 2) * ‖D⁻¹.val‖ * A

private lemma restore {H S A : ℝ} (hh : H ≠ 0) (hs : S ≠ 0) (e : Dot p)
    (hx : ‖(moving n H x).val‖ ≤ A)
    (h : ∀ j, ‖coeff n (H*S) x i e j‖ ≤ 1) :
    ‖(moving n H (x.slot i e)).val‖ ≤ fee n ι S A := by
  let D : Matrix.GeneralLinearGroup (Ix n ι) ℂ := dil deg S
  have hm (y : Holonomy.Site p ι) :
      moving n (H*S) y = D⁻¹ * moving n H y * D := by
    unfold moving
    rw [Complex.ofReal_mul,
      ← move_again _ (by exact_mod_cast hh) (by exact_mod_cast hs)]
    rfl
  have hr : moving n H (x.slot i e) =
      D * rel n (H*S) x i e * D⁻¹ * moving n H x := by
    rw [rel, hm, hm]
    group
  rw [hr, Units.val_mul, Units.val_mul, Units.val_mul]
  unfold fee
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (rel_norm n _ x i h) (norm_nonneg _))) (norm_nonneg _))) hx (norm_nonneg _) (by positivity))

private lemma choose_scale {δ B : ℝ} (hd : 0 < δ) (hb : 1 ≤ B) (r : ℝ) :
    ∃ S > 0, ∀ H : ℝ, 0 < H → r / (H*S) ≤ δ / (B*H) := by
  obtain ⟨S, hs⟩ := exists_gt (max 0 (r*B/δ))
  obtain ⟨hs, hr⟩ := max_lt_iff.mp hs
  refine ⟨S, hs, fun H hh => ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hr) hh]

theorem PathReturns.of_estimates (w : StoppingDisks) : PathReturns := by
  intro p n ι _ _ A ha ε he
  obtain ⟨B, hb, base⟩ := w.base A ha (ε/2) (half_pos he)
  obtain ⟨δ, hd, cut⟩ := energy (Ix n ι × Ix n ι) w he
  obtain ⟨S, hs, hscale⟩ := choose_scale hd hb ((Fintype.card (Ix n ι) : ℝ)^4 * 2)
  refine ⟨max B (fee n ι S A), hb.trans (le_max_left ..), ?_⟩
  intro H hh x i t hc ht hm
  obtain ⟨f, hf⟩ := base _ H hh _ t hc ht
  obtain ⟨d, cd, d0, hr⟩ := dots hf
  have hp := zero_lt_one.trans_le hh
  let G j z := coeff n (H*S) x i (d z) j
  have h0 j : G j 0 = 0 := by unfold G; rw [d0, coeff_zero]
  obtain ⟨g, hg, g0, gm, hG, hret⟩ :=
    cut (mul_pos (zero_lt_one.trans_le hb) hp) hr G
      (coeff_an n (H*S) x i (mul_pos hp hs).ne' cd hr.analytic) h0
      (fun z hz h j => (coeff_bound n (H*S) x i (mul_pos hp hs) (cd z hz).self_of_nhds
        (hr.analytic z hz).differentiableAt h j).trans
          (mul_le_mul_of_nonneg_right (hscale H hp) (by positivity)))
  refine ⟨d ∘ g, fun z hz => ?_, by simp [g0, d0], ?_,
    hret.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le) le_rfl⟩
  · filter_upwards [(hg z hz).eventually_analyticAt, (hg z hz).continuousAt.eventually
      (cd _ (ball_subset_closedBall (gm hz)))] with y hy hy'
    exact hy'.comp hy.continuousAt
  · exact fun z hz => (restore n x i hp.ne' hs.ne' _ hm (hG z hz)).trans (le_max_right ..)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

end
end
