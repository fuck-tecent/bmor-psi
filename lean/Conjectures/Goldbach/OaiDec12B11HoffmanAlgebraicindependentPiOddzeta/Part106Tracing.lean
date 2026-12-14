import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Subpath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part032Uniformization
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part043Trace
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Model
section

/-!
# Transport model lemmas

In particular for changing endpoint frames.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open Real (log)
open scoped Kronecker

variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}

theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩

theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx

theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _

theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)

theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩

theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩

variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}

def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D

theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

variable {a b}

theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])

variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']

theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.TransportSystem
section

/-!
# Transport estimates and analyticity

Basic lemmas on systems in the continuation theorem:
transport depends analytically on the endpoints,
and its norm is bounded in terms of path length.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TransportSystem

open Path.Homotopic.Quotient

variable (s : TransportSystem A ι) {x y z : U A} {R : ℝ}

theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]

theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]

theorem symm (p : πpath x y) : s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm

def iso (p : πpath x y) : (Matrix ι ι ℂ)ˣ :=
  ⟨s.T p, s.T p.symm, s.mul_symm p, s.symm_mul p⟩

/-- Local frame `x` to variable point. -/
def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))

/-- Local frame variable point to `x`. -/
def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)

theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))

theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))

@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]

@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]

theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)

theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)

theorem analytic_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht : Tendsto (fun p : ℂ × ℂ => (toU A p.1, toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x := ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x := ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward, ← s.trans, hp, s.trans, Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1, Matrix.mul_one]

theorem continuous_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ContinuousAt (fun p : U A × U A => s.T (direct p.1 p.2)) (x,y) := by
  have ht : ContinuousAt (fun p : U A × U A => ((p.1 : ℂ), (p.2 : ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe, toU_coe]

theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]

theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]

theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm

theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm

/-- A log operator-norm bound on all edges at radius `R`. -/
def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b

theorem exists_control (hR : 0 < R) : ∃ b : ℝ, 1 ≤ b ∧ s.Control R b := by
  have hc : ContinuousOn (fun p : U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2} := by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1, le_max_right .., fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

variable {s} {b : ℝ}

theorem Control.short (h : s.Control R b) {p : πpath x y} {n : ℕ}
    (hp : Short R n p) : ‖s.T p‖ ≤ exp (n * b) := by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans, Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_comm, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))

theorem Control.weaken (h : s.Control R b) {b' : ℝ} (hb : b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)

theorem Control.restrict (h : s.Control R b) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)

end TransportSystem

/-! ## Chains -/

variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}

open Path.Homotopic.Quotient

theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl

theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)

theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)

namespace TransportSystem

variable (s : TransportSystem A ι)

/-- Backward-localization ingredient:
the forward frame along the chain, analytically extending `forward (z 0)`. -/
def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)

theorem along_zero : s.along z 0 = s.forward (z 0) := by
  ext w
  simp [along, path, s.refl]

theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]

theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const

end TransportSystem

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Parameters
section

/-!
# Localization parameters for the continuation theorem

`X` is the target accuracy multiplier in the continuation theorem.
We localize with multiplier `Y` at scale `h`, with
`h` of order `m / X²` and `Y` of order `X⁴`.
Here `m` will be the output jet length and `t` the number of
links of the chain.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

def pathLen (D Y : ℝ) (t : ℕ) : ℕ :=
  t + 1 + ⌈D * Y^2⌉₊

/-- Parameters for localization.
`D` is the fixed overhead constant at the localization radius. -/
structure Room (D X Y : ℝ) (t m h : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_X : 1 ≤ X
  Ylarge : 100 * D ≤ Y
  hlarge : 4 ≤ h
  cost : 4 * D * h ≤ m
  prec : 4 * X * m ≤ Y * h / 4
  degree : (t : ℝ) * ⌈D * h⌉₊ ≤ m / X
  testing : D * Y ≤ X^20
  charge : pathLen D Y t * (2 * (m / X^20)) ≤ h / 100
  length : pathLen D Y t + ⌈Y⌉₊ * pathLen D Y t ≤ ⌈X^20⌉₊

namespace Room
variable {D X Y : ℝ} {t m h : ℕ} (r : Room D X Y t m h)

section
include r

lemma one_le_Y : 1 ≤ Y := by linarith [r.one_le_D, r.Ylarge]
lemma Ypos : 0 < Y := one_pos.trans_le r.one_le_Y
lemma Dpos : 0 < D := one_pos.trans_le r.one_le_D
lemma Xpos : 0 < X := one_pos.trans_le r.one_le_X

lemma h_le_m : (h : ℝ) ≤ m :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ 4 * D by linarith [r.one_le_D])).trans r.cost

lemma slope : 2 * (m / X^20) ≤ h / (D * Y) := by
  rw [le_div_iff₀' (mul_pos r.Dpos r.Ypos)]
  have hX := r.Xpos
  have hl : D * Y ≤ pathLen D Y t := calc
    _ ≤ D * Y^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ r.one_le_Y (by decide)) r.Dpos.le
    _ ≤ ⌈D * Y^2⌉₊ := Nat.le_ceil _
    _ ≤ _ := by unfold pathLen; exact_mod_cast Nat.le_add_left ..
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (r.charge.trans (div_le_self (by positivity) (by norm_num)))

end

private lemma ceil2 {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le.trans (by linarith)

lemma exists_room (hd : 1 ≤ D)
    (hx : 1000 * D * (t + 1) ≤ X) (hm : X^20 ≤ m) :
    ∃ Y h, Room D X Y t m h := by
  have hd' := zero_le_one.trans hd
  have hdx : 1000 * D ≤ X :=
    (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))).trans hx
  have ht : (t : ℝ) + 1 ≤ X :=
    (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1000 * D by linarith only [hd])).trans hx
  have hx' : 1000 ≤ X := by linarith only [hdx, hd]
  have hx1 : 1 ≤ X := by linarith only [hx']
  have hx0 : 0 < X := one_pos.trans_le hx1
  have hxs : X ≤ m / X^2 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ hx1 (by decide : 3 ≤ 20)).trans hm
  let h := ⌈m / X^2⌉₊
  have hl : m / X^2 ≤ h := Nat.le_ceil _
  have hh : 1000 ≤ (h : ℝ) := hx'.trans (hxs.trans hl)
  have maxcost : (t+1) * (4 * D * h) ≤ m / X := calc
    _ = (8 * D * (t+1)) * (h / 2) := by ring
    _ ≤ X * (m / X^2) := by
      have hh' : (h : ℝ) / 2 ≤ m / X^2 :=
        (div_le_iff₀' (by norm_num)).mpr (ceil2 (hx1.trans hxs))
      gcongr
      refine le_trans ?_ hx
      gcongr; norm_num
    _ = _ := by field_simp
  have hpow (k : ℕ) (hk : k ≠ 0) : 1000 ≤ X^k :=
    hx'.trans (le_self_pow₀ hx1 hk)
  have hdX : D ≤ X := by linarith only [hdx, hd]
  have hlen : (pathLen D (X^4) t : ℝ) ≤ X^10 := by
    rw [pathLen, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ X + (D * (X^4)^2 + 1) := add_le_add ht (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ X^9 + (X * (X^4)^2 + X^9) := by
        exact add_le_add (le_self_pow₀ hx1 (by decide))
          (add_le_add (mul_le_mul_of_nonneg_right hdX (by positivity)) (one_le_pow₀ hx1))
      _ = 3 * X^9 := by ring
      _ ≤ X * X^9 := by gcongr; linarith only [hx']
      _ = X^10 := (pow_succ' ..).symm
  refine ⟨X^4, h, hd, hx1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show 100 * D ≤ X by linarith only [hdx, hd]).trans
      (le_self_pow₀ hx1 (by decide))
  · exact_mod_cast (by linarith only [hh] : 4 ≤ (h : ℝ))
  · exact (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
        (maxcost.trans (div_le_self (by positivity) hx1))
  · calc
      _ ≤ (X / 4) * X * m := by gcongr; linarith only [hx']
      _ = X^4 * (m / X^2) / 4 := by field_simp
      _ ≤ _ := by gcongr
  · have : (⌈D * h⌉₊ : ℝ) ≤ 4 * D * h :=
      (ceil2 (one_le_mul_of_one_le_of_one_le hd (by linarith only [hh]))).trans
        (by rw [mul_assoc]; gcongr; norm_num)
    refine le_trans ?_ maxcost
    gcongr; exact le_add_of_nonneg_right zero_le_one
  · calc
      _ ≤ X * X^4 := by gcongr
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by decide)
  · calc
      _ ≤ X^10 * ((X^8 / 100) * (m / X^20)) := by
        gcongr
        linarith only [hpow 8 (by decide)]
      _ = (m / X^2) / 100 := by field_simp
      _ ≤ _ := by gcongr
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_mul, ← one_add_mul]
    calc
      _ ≤ (1 + 2 * X^4) * X^10 := by
        gcongr
        exact ceil2 (one_le_pow₀ hx1)
      _ ≤ (X^6 * X^4) * X^10 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 3 * X^4 ≤ X^6 * X^4 := by
          gcongr; linarith only [hpow 6 (by decide)]
        linarith only [this, hpow 4 (by decide)]
      _ = X^20 := by ring
      _ ≤ _ := Nat.le_ceil _

end Room
end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.HullInverse
section

/-!
# Approximating inverses near the identity

Truncate the Neumann series to control both support and cost.
-/

section
namespace OAI.NumberTheory.Transcendence

open Real (exp)
open scoped Pointwise

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : Set A} {x : A} {δ p : ℝ}

theorem HullApprox.inverse_one_sub [CompleteSpace A] (hx : HullApprox S (-δ) p x)
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit (1 - x) ∧ HullApprox (S ^ N) 4 p (Ring.inverse (1 - x)) := by
  have he : exp (-δ) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num)
      ((show (2 : ℝ) ≤ δ + 1 by linarith).trans (Real.add_one_le_exp _))
  obtain ⟨hx, y, hy, hn, hxy⟩ := hx
  have hu : IsUnit (1 - x) :=
    isUnit_one_sub_of_norm_lt_one ((hx.trans he).trans_lt (by norm_num))
  let a := Ring.inverse (1 - x)
  have ha : a = 1 + x * a := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul]
    exact Ring.mul_inverse_cancel _ hu
  have hna : ‖a‖ ≤ 2 := by
    have hh : ‖a‖ ≤ 1 + 1/2 * ‖a‖ :=
      (congrArg norm ha).le.trans ((norm_add_le ..).trans (add_le_add hone
        ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hx.trans he) (norm_nonneg _)))))
    linarith
  have aux (n : ℕ) :
      ∃ z, InHull (S ^ n) 2 z ∧ ‖z‖ ≤ 2 ∧
        ‖a - z‖ ≤ 2 * exp (-p) + 2 * exp (n * -δ) := by
    induction n with
    | zero =>
      refine ⟨0, .mono .zero (by norm_num), by simp, ?_⟩
      simpa using hna.trans (le_add_of_nonneg_left (show 0 ≤ 2 * exp (-p) by positivity))
    | succ n ih =>
      obtain ⟨z, hz, hb, herr⟩ := ih
      have hyz : InHull (S ^ (n + 1)) (exp (-δ) * 2) (y * z) := by
        rw [pow_succ']
        exact hy.map₂ hz (LinearMap.mul ℂ A) (fun _ h _ k => Set.mul_mem_mul h k)
      have m1 : 1 + exp (-δ) * 2 ≤ 2 := by linarith only [he]
      refine ⟨1 + y * z,
        ((InHull.of_mem (Set.one_mem_pow hS)).add hyz).mono m1,
        (norm_add_le ..).trans ((add_le_add hone ((norm_mul_le ..).trans
          (mul_le_mul hn hb (norm_nonneg _) (Real.exp_pos _).le))).trans m1), ?_⟩
      rw [ha, add_sub_add_left_eq_sub, ← sub_add_sub_cancel (x * a) (y * a),
        ← sub_mul, ← mul_sub]
      have herr1 : ‖(x - y) * a‖ ≤ exp (-δ - p) * 2 :=
        (norm_mul_le ..).trans (mul_le_mul hxy hna (norm_nonneg _) (Real.exp_pos _).le)
      refine (norm_add_le ..).trans ((add_le_add herr1 ((norm_mul_le ..).trans
        (mul_le_mul hn herr (norm_nonneg _) (Real.exp_pos _).le))).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-p)).le]
  obtain ⟨z, hz, hb, hez⟩ := aux N
  have big : 2 ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  refine ⟨hu, hna.trans big, z, hz.mono big, hb.trans big, hez.trans ?_⟩
  rw [sub_eq_add_neg, Real.exp_add, mul_neg]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (Real.exp_pos (-p)).le,
    Real.exp_le_exp.mpr (neg_le_neg hN), Real.exp_pos (-p)]

theorem HullApprox.inverse_of_scaled [CompleteSpace A] {c : ℂ} (hc : c ≠ 0)
    {g : ℝ} (hb : ‖c‖ ≤ exp g) (hx : HullApprox S (-δ) p (1 - c • x))
    (hδ : 1 ≤ δ) (hone : ‖(1 : A)‖ ≤ 1) (hS : 1 ∈ S)
    {N : ℕ} (hN : p ≤ N * δ) :
    IsUnit x ∧ HullApprox (S ^ N) (g + 4) p (Ring.inverse x) := by
  have hh := hx.inverse_one_sub hδ hone hS hN
  rw [sub_sub_cancel] at hh
  have hu : IsUnit x := by
    have hc' := isUnit_iff_ne_zero.mpr hc
    rw [← inv_smul_smul₀ hc x, Algebra.smul_def]
    exact (hc'.inv.map _).mul hh.1
  have he : Ring.inverse x = c • Ring.inverse (c • x) := by
    apply hu.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hu, mul_smul_comm, ← smul_mul_assoc,
      Ring.mul_inverse_cancel _ hh.1]
  exact ⟨hu, he.symm ▸ hh.2.smul hb⟩

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Dominance
section

section

namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Packet
open Real (exp)
open scoped Pointwise

variable {A : Finset ℂ} {R X : ℝ} {h : ℕ} (P : Packet A R X h)
  {x y : U A}

/-- `z` matches the packet's weighted sum for the path labels `F`. Typically `z` will be
the value of the output of `P.localize` in suitable coordinates. The discrepancy bound
has slack to allow coordinate changes after localizing. -/
structure Matches {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : πpath x y → E) (z : E) : Prop where
  bound : ∀ p ∈ (P.w x y).support, ‖F p‖ ≤ exp (h / 100)
  error : ‖z - ∑ p ∈ (P.w x y).support, P.w x y p • F p‖ ≤ exp (-X * h / 2)

private theorem approx_of_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
    {ι : Type*} {s : Finset ι} {f : ι → E} {c : ι → ℂ} {z : E} {a b d p : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ exp a)
    (hS : ∀ i ∈ s, f i ∈ S)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (hz : ‖z - ∑ i ∈ s, c i • f i‖ ≤ exp (d - p))
    (hp : 1 ≤ p) (hb : b ≤ d) (hd : b + a ≤ d - 1) :
    HullApprox S d p z := by
  have hnorm : ‖∑ i ∈ s, c i • f i‖ ≤ exp (d - 1) := by
    refine (norm_sum_le_of_le s (fun i hi =>
      (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg _)))).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  refine ⟨?_, _, (InHull.sum fun i hi => InHull.atom (hS i hi) (c i)).mono
    (hc.trans (Real.exp_le_exp.mpr hb)), hnorm.trans (Real.exp_le_exp.mpr (by linarith)), hz⟩
  have diff := hz.trans (Real.exp_le_exp.mpr (sub_le_sub_left hp d))
  rw [← sub_add_cancel z (∑ i ∈ s, c i • f i)]
  refine (norm_add_le ..).trans ((add_le_add diff hnorm).trans ?_)
  calc
    _ ≤ exp (d - 1) * exp 1 := by
      simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp 1) (Real.exp_pos (d - 1)).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

variable {P}

theorem Matches.approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S) :
    HullApprox S (4 * overhead R * h) (X * h / 4) z := by
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  apply approx_of_sum hz.bound hS (P.mass x y)
  · exact hz.error.trans (Real.exp_le_exp.mpr (by linarith))
  all_goals linarith

theorem Matches.approx_off
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    HullApprox S (-(h / 2 : ℝ)) (X * h / 4)
      (F (direct x y) - (P.w x y (direct x y))⁻¹ • z) := by
  classical
  let d := direct x y
  let w := P.w x y
  let c := (w d)⁻¹
  let s := w.support.erase d
  have hwd : exp (-overhead R * h) ≤ ‖w d‖ := P.direct_lower hx hy hxy
  have hp := (Real.exp_pos _).trans_le hwd
  have hne : w d ≠ 0 := norm_pos_iff.mp hp
  have hc : ‖c‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  have hprec := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg' (α := ℝ) h)
  refine approx_of_sum (s := s) (c := fun p => -(c * w p)) (b := -(h : ℝ))
    (fun p hp => hz.bound p (Finset.mem_of_mem_erase hp))
    (fun p hp => hS p (Finset.mem_of_mem_erase hp)) ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [norm_neg, norm_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
      (P.off_direct hx hy hxy s (Finset.notMem_erase _ _)) (norm_nonneg _)).trans ?_
    apply le_of_eq
    rw [mul_comm, mul_assoc, ← norm_mul]
    change _ * ‖w d * (w d)⁻¹‖ = _
    rw [mul_inv_cancel₀ hne, norm_one, mul_one]
  · have hd : d ∈ w.support := Finsupp.mem_support_iff.mpr hne
    have e :
        c • (∑ p ∈ w.support, w p • F p) =
          F d + c • (∑ p ∈ s, w p • F p) := by
      rw [← Finset.add_sum_erase _ _ hd, smul_add, smul_smul]
      dsimp only [c]
      rw [inv_mul_cancel₀ hne, one_smul]
    change ‖F d - c • z - _‖ ≤ _
    simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_neg_eq_add, sub_add_eq_add_sub, ← e, ← smul_sub]
    refine (norm_smul_le ..).trans ?_
    rw [norm_sub_rev]
    exact (mul_le_mul hc hz.error (norm_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))

theorem Matches.approx_inv
    {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
    {F : πpath x y → E} {z : E} (hz : P.Matches F z)
    (hR : 1 ≤ overhead R) (hX : 100 * overhead R ≤ X) (hh : 4 ≤ h)
    {S : Set E} (hS : ∀ p ∈ (P.w x y).support, F p ∈ S)
    (hx : InCore R x) (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R)
    (hone : ‖(1 : E)‖ ≤ 1) (hd : F (direct x y) = 1) :
    IsUnit z ∧ HullApprox (S ^ ⌈X⌉₊) (4 * overhead R * h) (X * h / 4)
      (Ring.inverse z) := by
  have hwd := P.direct_lower hx hy hxy
  have hne := norm_pos_iff.mp ((Real.exp_pos _).trans_le hwd)
  have h1 : 1 ∈ S := hd ▸ hS _ (Finsupp.mem_support_iff.mpr hne)
  have hc : ‖(P.w x y (direct x y))⁻¹‖ ≤ exp (overhead R * h) := by
    have := inv_anti₀ (Real.exp_pos _) hwd
    rwa [← norm_inv, neg_mul, Real.exp_neg, inv_inv] at this
  have h4 : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : X * h / 4 ≤ ⌈X⌉₊ * (h / 2 : ℝ) := by
    have hx : 0 ≤ X := by linarith
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil X) (Nat.cast_nonneg' (α := ℝ) h)
    linarith [mul_nonneg hx (Nat.cast_nonneg' (α := ℝ) h)]
  have off := hz.approx_off hR hX hh hS hx hy hxy
  rw [hd] at off
  obtain ⟨hu, hm⟩ := off.inverse_of_scaled (inv_ne_zero hne) hc (by linarith) hone h1 hn
  have hcost := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg' (α := ℝ) h)
  exact ⟨hu, hm.weaken (by linarith)⟩

end OAI.NumberTheory.Transcendence.Curves.Kernel.Packet

end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Localization
section

/-!
# A backward-localizing polynomial

Apply the kernel theorem to transports **into** a fixed point `x`.

This yields a low-degree polynomial `P` that converts short transports
ending at variable points `w` into approximate combinations of transports
ending at `x`. We can also invert such a converted matrix, for the
direct transport `x ⟶ w` when `w` is sufficiently close.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open scoped Pointwise

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {x y z w : U A} {R X Y : ℝ} {t m h : ℕ}

namespace TransportSystem
variable (s : TransportSystem A ι)

def atoms (R : ℝ) (n : ℕ) (x y : U A) : Set (Matrix ι ι ℂ) :=
  {g | ∃ p : πpath x y, Short R n p ∧ g = s.T p}

lemma mul_atoms {i j k : ℕ} (hk : i + j ≤ k) :
    ∀ a ∈ s.atoms R j y z, ∀ b ∈ s.atoms R i x y, a * b ∈ s.atoms R k x z := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
  exact ⟨_, (hp.trans hq).mono_length hk, (s.trans ..).symm⟩

lemma atoms_pow (hx : InCore R x) (i k : ℕ) :
    s.atoms R i x x ^ k ⊆ s.atoms R (k*i) x x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact fun a ha => ⟨_, .refl hx, (show a = 1 from ha).trans (s.refl _).symm⟩
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul]
    exact Set.mul_subset_iff.mpr fun a ha b hb => s.mul_atoms le_rfl a ha b (ih hb)

lemma backward_test (x : U A) (hY : 0 ≤ Y)
    (hs : s.Control (testRadius R Y) (h / (overhead R * Y))) :
    Test R Y h (fun _ => normSeminorm ℂ _) (fun y (p : πpath x y) => s.T p.symm) where
  extn := .norm (Real.one_le_exp (by positivity))
  analytic {y} p := by
    simp only [πpath.symm_of_trans, direct_symm, s.trans]
    exact analyticAt_const.op_mul (s.backward_center y)
  growth hp := (hs.short hp.symm).trans <| Real.exp_le_exp.mpr (by
    rw [← mul_div_assoc]; exact le_add_of_nonneg_left (by positivity))

structure BackwardGauge (R X : ℝ) (t m : ℕ) (x : U A) where
  /-- The backward-localization polynomial -/
  P : ℂ → Matrix ι ι ℂ
  d : ℕ
  poly : Poly d P
  degree : (t : ℝ) * d ≤ m / X
  /-- Path length budgets -/
  L : ℕ
  J : ℕ
  length : L + J ≤ ⌈X^20⌉₊
  raw {y w : U A} {p : πpath y w} :
    Short R (t+1) p → ‖s.T p‖ ≤ exp m
  localize {y w : U A} {p : πpath y w} :
    Short R (t+1) p →
      HullApprox (s.atoms R L y x) m (4 * X * m) (P w * s.T p)
  invert {w : U A} :
    Edge R x w → dist x w ≤ 1 / overhead R →
      IsUnit (P w * s.forward x w) ∧
      HullApprox (s.atoms R J x x) m (4 * X * m) (P w * s.forward x w)⁻¹

lemma exists_backwardGauge [KernelClaim]
    (hg : Geometry A R)
    (hx : InCore R x)
    (hl : 1000 * overhead R * (t + 1) ≤ X)
    (hm : X^20 ≤ m)
    (hs : s.Control (exp (X^20)) (2 * (m / X^20))) :
    Nonempty (s.BackwardGauge R X t m x) := by
  obtain ⟨Y,h,r⟩ := Room.exists_room (hg.one_le.trans (overhead_ge hg.one_le)) hl hm
  obtain ⟨K⟩ := KernelClaim.packet hg r.one_le_Y r.hlarge
  have ht := hs.restrict (testRadius_pos R Y) (Real.exp_le_exp.mpr r.testing)
  obtain ⟨P,hp,_,herr⟩ :=
    K.localize hx (s.backward_test x r.Ypos.le (ht.weaken r.slope))
  let L := pathLen (overhead R) Y t
  have bound {y w : U A} {p : πpath y w} (hshort : Short R L p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    ((ht.restrict hg.pos (testRadius_ge hg.one_le r.one_le_Y)).short hshort).trans
      (Real.exp_le_exp.mpr r.charge)
  have lite {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      ‖s.T p‖ ≤ exp (h / 100) :=
    bound (hshort.mono_length (Nat.le_add_right ..))
  have short {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      Short R L (p.trans q.symm) :=
    hshort.trans (K.short hq).symm
  have atom {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p)
      (q : πpath x w) (hq : q ∈ (K.w x w).support) :
      s.T (p.trans q.symm) ∈ s.atoms R L y x :=
    ⟨_, short hshort q hq, rfl⟩
  have packet {y w : U A} {p : πpath y w} (hshort : Short R (t+1) p) :
      K.Matches (fun q : πpath x w => s.T (p.trans q.symm)) (P w * s.T p) := by
    refine ⟨fun q hq => bound (short hshort q hq), ?_⟩
    simp only [s.trans, ← Matrix.smul_mul, ← Matrix.sum_mul, ← Matrix.sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul (herr w hshort.target)
      (lite hshort) (norm_nonneg _) (Real.exp_nonneg _)).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
    linarith only [hh, mul_le_mul_of_nonneg_right r.one_le_Y hh]
  refine ⟨P, _, hp, r.degree, L, _, r.length, ?_, ?_, ?_⟩
  · exact fun hshort => (lite hshort).trans (Real.exp_le_exp.mpr
      ((div_le_self (by positivity) (by norm_num)).trans r.h_le_m))
  · exact fun hshort => ((packet hshort).approx r.one_le_D r.Ylarge r.hlarge
      (atom hshort)).mono r.cost r.prec
  · intro w hw hd
    have hshort := hw.short.mono_length (Nat.le_add_left _ t)
    obtain ⟨hu, ha⟩ := (packet hshort).approx_inv r.one_le_D r.Ylarge r.hlarge
      (atom hshort) hx hw.target hd opNorm_one_le
      (by rw [Path.Homotopic.Quotient.trans_symm, s.refl])
    rw [s.forward_coe, nonsing_inv_eq_ringInverse]
    exact ⟨hu, (ha.widen (s.atoms_pow hx L _)).mono r.cost r.prec⟩

end TransportSystem
end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy
section

/-!
# Accuracy of scalar continuation

Our fixed schedule loses a factor two in Taylor length per step. There is an
error exponent gain at each step which makes propagation straightforward.
The estimate is uniform even in the number of steps.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}

/-- Control for analytic data around a center. -/
structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h

theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this

private theorem shift_error (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • tcoeff f x j‖ ≤
      exp (h - 500*k*n) * 2 := by
  have hy : y ∈ ball x (exp (-k)) := by
    rw [mem_ball, dist_eq_norm]
    exact hd.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hs := (hasSum_nat_add_iff' (2*n)).mpr
    (hasSum_tcoeff_shift hf.diff.differentiableOn hy i)
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simp only [translateMat_apply]
  have hneg : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (hneg.trans_lt (by norm_num))
  have hg' : (1 - exp (-1))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine le_trans (hs.norm_le_of_bounded (hg.mul_left (exp (h - 500*k*n))) ?_)
    (mul_le_mul_of_nonneg_left hg' (Real.exp_pos _).le)
  intro j
  have hi := i.isLt
  have hw : ‖y - x‖ ^ (j + 2*n - i) ≤ exp (-1000*k) ^ (j+n) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_of_le_one (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith)) (by omega))
  rw [norm_smul, norm_mul, norm_pow]
  refine le_trans (mul_le_mul
    (mul_le_mul (norm_natCast_choose_le ..) hw (by positivity) (Real.exp_pos _).le)
    (hf.tcoeff _) (norm_nonneg _) (by positivity)) ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  have hj := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) j)
  have hn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  linarith

private theorem shift_step (hk : 1 ≤ k) {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f)
    (hd : ‖y-x‖ ≤ exp (-1000*k)) {v : Fin (2*n) → E}
    (hv : ∀ j, ‖tcoeff f x j.val - v j‖ ≤ exp (h - 100*k*(2*n : ℕ)))
    (i : Fin n) :
    ‖tcoeff f y i - ∑ j, translateMat n (2*n) (y-x) i j • v j‖ ≤
      exp (h - 100*k*n) := by
  have hmat := translateMat_small n (2*n) le_rfl
    (hd.trans (Real.exp_le_exp.mpr (show -1000*k ≤ 0 by linarith)))
  rw [add_zero, one_mul] at hmat
  let f₀ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • tcoeff f x j
  let f₁ := fun j : Fin (2*n) => translateMat n (2*n) (y-x) i j • v j
  have hh :
      ‖∑ j, f₀ j - ∑ j, f₁ j‖ ≤
        (2*n : ℕ) * (exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ))) := by
    have hj (j) : ‖f₀ j - f₁ j‖ ≤ exp (2*n : ℕ) * exp (h - 100*k*(2*n : ℕ)) := by
      dsimp only [f₀, f₁]
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hmat i j) (hv j) (norm_nonneg _) (Real.exp_pos _).le
    rw [← Finset.sum_sub_distrib]
    simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [← sub_add_sub_cancel (tcoeff f y i) (∑ j, f₀ j)]
  refine (norm_add_le ..).trans ((add_le_add (shift_error hk hf hd i) hh).trans ?_)
  push_cast
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hkn := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) n)
  have ht : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (h - 100*k*n - 1) + exp (h - 100*k*n - 1) := by
      apply add_le_add
      · refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
      · have hn' : (2 * n : ℝ) ≤ exp (2 * n) := by
          linarith only [Real.add_one_le_exp (2 * n)]
        refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [hn, hkn]
    _ ≤ _ := by
      rw [← mul_two]
      refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sub_add_cancel]

/-- Holomorphic continuation along a sufficiently fine chain,
with growth bound `exp h`. -/
structure Trail (k h : ℝ) (t : ℕ) (z : ℕ → ℂ) (f : ℕ → ℂ → E) : Prop where
  disk : ∀ i ≤ t, OnDisk k h (z i) (f i)
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)

variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}

theorem Trail.acc_of_input (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) {v : Fin (len m t) → E}
    (hv : ∀ j, ‖tcoeff (f 0) (z 0) j.val - v j‖ ≤ exp (h - 100*k*len m t))
    (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • v j‖ ≤
      exp (h - 100*k*m) := by
  induction t generalizing z f with
  | zero =>
    change ‖tcoeff (f 0) (z 0) i -
      ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℂ) i j • v j‖ ≤ _
    rw [Finset.sum_eq_single i]
    · simpa [Matrix.one_apply, len] using hv i
    · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
    · simp
  | succ t ih =>
    have hF : Trail k h t (fun j => z (j+1)) (fun j => f (j+1)) :=
      ⟨fun j hj => hf.disk _ (by omega), fun j hj => hf.step _ (by omega),
        fun j hj => hf.germ _ (by omega)⟩
    let w := fun j => ∑ l, translateMat (len m t) (len m (t+1)) (z 1-z 0) j l • v l
    have hw (j) : ‖tcoeff (f 1) (z 1) j.val - w j‖ ≤ exp (h - 100*k*len m t) := by
      rw [← tcoeff_congr (hf.germ 0 (by omega))]
      exact shift_step hk (hf.disk 0 (by omega)) (hf.step 0 (by omega)) hv j
    simp only [tau_succ, Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    exact ih hF hw

theorem Trail.acc (hf : Trail k h t z f) (hk : 1 ≤ k)
    (m : ℕ) (i : Fin m) :
    ‖tcoeff (f t) (z t) i - ∑ j, tau m t z i j • tcoeff (f 0) (z 0) j‖ ≤
      exp (h - 100*k*m) :=
  hf.acc_of_input hk m (fun _ => by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le) _

omit [CompleteSpace E] in
theorem Trail.monomial (hf : Trail k h t z f) (hk : 1 ≤ k)
    (a : ℂ) (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (j : ℕ) :
    Trail k (j * (k+1) + h) t z (fun i w => (w-a)^j • f i w) := by
  refine ⟨fun i hi => ⟨?_, ?_⟩, hf.step,
    fun i hi => (hf.germ i hi).mono fun _ he => congrArg (_ • ·) he⟩
  · exact ((differentiable_id.sub_const a).pow j).diffContOnCl.smul (hf.disk i hi).diff
  intro w hw
  have hwa : ‖w - a‖ ≤ exp (k+1) := by
    rw [← sub_add_sub_cancel w (z i) a]
    rw [mem_sphere, dist_eq_norm] at hw
    refine (norm_add_le ..).trans ((add_le_add
      (hw.le.trans (Real.exp_le_exp.mpr (show -k ≤ k by linarith))) (ha i hi)).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  rw [norm_smul, norm_pow, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwa _) ((hf.disk i hi).bound w hw)
    (norm_nonneg _) (by positivity)

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Matrix
section

/-!
# Continuing matrix jets

Estimates in operator norm:
`blockHull_conv`, `Trail.matrix`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}

variable [Fintype X] [Fintype Y]

theorem translateMat_taylor (a z : ℂ) (i : Fin n) (j : Fin m) :
    translateMat n m (z-a) i j =
      PowerSeries.coeff i.val (taylorSeries z (fun w => (w-a)^j.val)) := by
  have hid : AnalyticAt ℂ (fun w => w) z := analyticAt_id
  have hc : AnalyticAt ℂ (fun _ => a) z := analyticAt_const
  rw [taylorSeries_fun_pow (hid.fun_sub hc), taylorSeries_fun_sub hid hc,
    taylorSeries_const, translateMat, of_apply, Polynomial.taylor_pow,
    Polynomial.taylor_X, ← Polynomial.coeff_coe]
  simp [add_sub_assoc]

variable {f : ℂ → Matrix Y X ℂ} {S : Set (Matrix Y X ℂ)}

/-- Cauchy control of expansions for matrix series. -/
theorem blockHull_conv {r : ℝ}
    (hk : 0 ≤ k) (hr : exp (-k) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) (m n : ℕ) :
    BlockHull S (m * k + h + 1) p (conv m n (matSeries z f)) := by
  have ha := hf z (mem_closedBall_self ((Real.exp_nonneg _).trans hr))
  intro i j
  by_cases hl : j.val ≤ i.val
  · have eqn : (conv m n (matSeries z f)).prodBlock i j =
        (matSeries z f).map (PowerSeries.coeff (i.val - j.val)) := by
      ext; simp [conv, hl]
    rw [eqn, matSeries_coeff ha, tcoeff]
    exact (hullApprox_iteratedDeriv _ hr
      (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb).weaken
        (by gcongr; omega)
  · have eqn : (conv m n (matSeries z f)).prodBlock i j = 0 := by
      ext; simp [conv, hl]
    rw [eqn]
    exact .zero

variable [DecidableEq X]

theorem germJet_translate_block (hf : AnalyticAt ℂ f z) (a : ℂ)
    (i : Fin n) (j : Fin m) :
    (germJet n z f *
        (translateMat n m (z-a) ⊗ₖ (1 : Matrix X X ℂ))).prodBlock i j =
      tcoeff (fun w => (w-a)^j.val • f w) z i := by
  have hu : AnalyticAt ℂ (fun w => (w-a)^j.val) z :=
    (analyticAt_id.fun_sub analyticAt_const).fun_pow _
  rw [← matSeries_coeff (hu.fun_smul hf), prodBlock_mul]
  simp only [prodBlock_kronecker, Matrix.mul_smul, Matrix.mul_one]
  ext l x
  simp only [Matrix.sum_apply, Matrix.smul_apply, prodBlock_apply, germJet, conv,
    of_apply, translateMat_taylor, smul_eq_mul, map_apply, matSeries_apply]
  rw [taylorSeries_fun_mul hu (hf.op_apply l x), mul_comm,
    ← coeff_mul_range i n _ _ (by intros; omega)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem OnDisk.analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : OnDisk k h z f) : AnalyticAt ℂ f z :=
  hf.diff.differentiableOn.analyticAt (ball_mem_nhds _ (Real.exp_pos _))

variable [DecidableEq Y] {t : ℕ}

/-- Translate input jets centered at `a` to the initial point of a chain,
apply the initial multiplication there, and then continue on the chain.
Comparison with multiplying by the final matrix function on the translated
jets at the final point. The input jet length is the desired output length;
intermediate jets for continuation are longer. -/
theorem Trail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : Trail k h t z f) (hk : 1 ≤ k) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 90*k*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 := zero_le_one.trans hk
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 91*k*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    nlinarith
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]

theorem paid_tau {K : Type} [NormedField K] (m t : ℕ) (z : ℕ → K)
    (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    Paid ((5 + 2*h) * len m t) (tau m t z) := by
  refine (Paid.entries (tau_small m t z hh hz)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]

theorem paid_translate {K : Type} [NormedField K] (m n : ℕ)
    {a : K} (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    Paid ((2 + h) * n) (translateMat m n a) := by
  refine (Paid.entries (translateMat_small m n hh ha)).mono ?_
  rw [Fintype.card_fin]
  nlinarith [fee_le (K := K)]

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.TapeRank
section

/-!
# Commuting polynomial multiplication up to rank

Translation with truncation commutes with multiplication by a polynomial
matrix up to rank controlled by its degree and width. Applications to tapes
and to `Continuation.tau`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix
open scoped Kronecker Polynomial PowerSeries

namespace MatrixApprox.LowRank

variable {K S T U X Y Z : Type*} [Field K] {a b : ℝ}
/-! A few more helpers for rank distance -/

section
variable [Fintype T] {A B C : Matrix S T K}

theorem sub_symm (h : LowRank a (A - B)) : LowRank a (B - A) := by
  simpa using h.neg

theorem sub_trans (h : LowRank a (A - B)) (k : LowRank b (B - C)) :
    LowRank (a + b) (A - C) := by simpa only [sub_add_sub_cancel] using h.add k

theorem sub_right [Fintype U] (h : LowRank a (A - B)) (C : Matrix T U K) :
    LowRank a (A * C - B * C) := by rw [← Matrix.sub_mul]; exact h.mul_right C

theorem sub_left [Fintype S] (h : LowRank a (A - B)) (C : Matrix X S K) :
    LowRank a (C * A - C * B) := by rw [← Matrix.mul_sub]; exact h.mul_left C
end

theorem squares [Fintype T] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    {A : Matrix S T K} {B : Matrix T U K}
    {A' : Matrix X Y K} {B' : Matrix Y Z K}
    {P : Matrix S X K} {Q : Matrix T Y K} {R : Matrix U Z K}
    (h : LowRank a (A * Q - P * A')) (k : LowRank b (B * R - Q * B')) :
    LowRank (a + b) ((A * B) * R - P * (A' * B')) := by
  rw [add_comm a, Matrix.mul_assoc]
  refine (k.sub_left A).sub_trans ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact h.sub_right B'

variable [Fintype T] {n d : ℕ}

theorem high_cols {A : Matrix S (Fin n × T) K}
    (h : ∀ i j, j.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A := by
  let P := fun j : Fin n × T => ¬(j.1.val + d < n)
  refine (of_cols P (fun i j hj => h i j (not_not.mp hj))).mono ?_
  let f : {j // P j} → Fin d × T := fun j => (⟨j.val.1.rev.val, by
    have := j.property
    dsimp only [P] at this
    rw [Fin.val_rev]
    omega⟩, j.val.2)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Prod.ext
    (Fin.rev_injective (Fin.ext (congrArg (fun x => x.1.val) e))) (by have := congrArg Prod.snd e; exact this))
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fin] at this
  exact_mod_cast this

theorem high_rows [Fintype S] {A : Matrix (Fin n × T) S K}
    (h : ∀ i j, i.1.val + d < n → A i j = 0) :
    LowRank (d * Fintype.card T) A :=
  (high_cols (A := Aᵀ) (fun i j => h j i)).transpose

end MatrixApprox.LowRank
namespace MumfordTate.L
open MatrixApprox

theorem translateMat_eq_shiftMatrix {K : Type} [CommSemiring K] (m n : ℕ) (x : K) :
    translateMat m n x = shiftMatrix m n x :=
  Matrix.ext fun _ _ => translateMat_apply ..

variable {K I J S T : Type} [Field K] [Fintype J] {d : ℕ}

open Polynomial in
/-- Rank estimate by agreement on jets represented by polynomials that
still fit after multiplication by `A`. -/
theorem lowRank_testPoly {n : ℕ} (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) {M N : Matrix S (Fin n × J) K}
    (h : ∀ U : Matrix J Unit K[X], (∀ i j, (U i j).degree < n) →
      (∀ i j, ((A * U) i j).degree < n) →
      M * packPoly n U = N * packPoly n U) :
    LowRank (d * Fintype.card J) (M - N) := by
  classical
  refine LowRank.high_cols fun i j hj => ?_
  let U : Matrix J Unit K[X] := of fun k _ => if k = j.2 then X^j.1.val else 0
  have col (L : Matrix S (Fin n × J) K) : (L * packPoly n U) i () = L i j := by
    have hw (k : Fin n × J) : packPoly n U k () = if k = j then 1 else 0 := by
      by_cases e : k.2 = j.2 <;>
        simp [packPoly_apply, U, e, Prod.ext_iff, coeff_X_pow, Fin.ext_iff]
    simp [Matrix.mul_apply, hw]
  rw [Matrix.sub_apply, ← col M, ← col N, sub_eq_zero, h U]
  · intro k t
    simp only [U, of_apply]
    split
    · rw [degree_X_pow]; exact Nat.cast_lt.mpr j.1.isLt
    · simp
  intro k t
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_X_pow, add_comm]
  exact (Nat.add_le_add_left (ha k _) _).trans_lt hj

variable [Fintype I]

/-- Column spill when multiplying on the right in a rectangular convolution. -/
theorem lowRank_conv_poly (m n : ℕ) (B : Matrix S I K⟦X⟧) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      (conv m n B * conv n n (asSeries A) - conv m n (B * asSeries A)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, conv_mul_packPoly _ _ hu, conv_mul_packPoly _ _ hu,
    Matrix.mul_assoc, ← asSeries_mul]
  exact conv_mul_packPoly B _ hau

variable [DecidableEq I] [DecidableEq J]

theorem lowRank_shift_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n x ⊗ₖ 1) * conv n n (asSeries A) -
        conv m m (asSeries (move x A)) * (shiftMatrix m n x ⊗ₖ 1)) := by
  refine lowRank_testPoly A ha fun U hu hau => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_packPoly _ _ hu, ← asSeries_mul,
    ← packPoly, shiftMatrix_mul_packPoly _ _ _ hau, shiftMatrix_mul_packPoly _ _ _ hu,
    move_mul, packPoly, packPoly, asSeries_mul, conv_mul_pack le_rfl]

theorem lowRank_shift_poly' (m n : ℕ) (x y : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * Fintype.card J)
      ((shiftMatrix m n (y - x) ⊗ₖ 1) * conv n n (asSeries (move x A)) -
        conv m m (asSeries (move y A)) * (shiftMatrix m n (y - x) ⊗ₖ 1)) := by
  simpa only [move_move, sub_add_cancel] using lowRank_shift_poly (d := d) m n (y - x)
    (move x A) (fun i j => by rw [move_apply, Polynomial.natDegree_taylor]; exact ha i j)

open Curves.Continuation

private theorem lowRank_zeroSteps (m : ℕ) (C : Matrix (Fin m × I) (Fin m × J) K) :
    LowRank 0 (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix I I K)) * C -
      C * ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ (1 : Matrix J J K))) := by
  simp [LowRank.zero]

theorem kronMulOne {R α β γ δ : Type*} [CommSemiring R] [Fintype β]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix α β R) (B : Matrix β γ R) :
    (A * B) ⊗ₖ (1 : Matrix δ δ R) =
      (A ⊗ₖ (1 : Matrix δ δ R)) * (B ⊗ₖ (1 : Matrix δ δ R)) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem lowRank_tau_poly (m t : ℕ) (z : ℕ → K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (t * d * (Fintype.card J : ℝ))
      ((tau m t z ⊗ₖ 1) * conv (len m t) (len m t) (asSeries (move (z 0) A)) -
        conv m m (asSeries (move (z t) A)) * (tau m t z ⊗ₖ 1)) := by
  induction t generalizing z with
  | zero =>
    rw [tau, Nat.cast_zero, zero_mul, zero_mul]
    exact lowRank_zeroSteps m _
  | succ t ih =>
    rw [tau, translateMat_eq_shiftMatrix, kronMulOne, kronMulOne, Nat.cast_succ, add_mul,
      one_mul, add_mul]
    exact (ih (fun i => z (i+1))).squares (lowRank_shift_poly' _ _ _ _ _ ha)

theorem lowRank_trim_poly (m n : ℕ) (x : K) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      ((trim m n x ⊗ₖ 1) * conv n n (asSeries A) -
        conv m m (asSeries A) * (trim m n x ⊗ₖ 1)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  rw [trim, kronMulOne, kronMulOne, two_mul]
  exact h.squares (lowRank_shift_poly m n x A ha)

namespace Tape

variable (t : Tape K) (m i : ℕ)

theorem lowRank_shifts_poly (j : ℕ) (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (j * (2 * (d * (Fintype.card J : ℝ))))
      ((t.shifts m i j ⊗ₖ 1) * conv (t.len m j) (t.len m j) (asSeries A) -
        conv m m (asSeries A) * (t.shifts m i j ⊗ₖ 1)) := by
  induction j with
  | zero =>
    rw [shifts, Nat.cast_zero, zero_mul]
    exact lowRank_zeroSteps m _
  | succ j ih =>
    rw [shifts, kronMulOne, kronMulOne, Nat.cast_succ, add_mul, one_mul]
    exact ih.squares (lowRank_trim_poly _ _ _ _ ha)

variable [Fintype S]

theorem lowRank_sandwich_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank (t.depth * (2 * (d * (Fintype.card J : ℝ))))
      (conv m m (asSeries A) * t.sandwich m i F - t.sandwich m i (asSeries A * F)) := by
  unfold sandwich
  rw [← conv_mul_conv le_rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (t.lowRank_shifts_poly m i _ A ha).sub_symm.sub_right _

omit [DecidableEq I] [DecidableEq J] in
theorem lowRank_sandwich_right [DecidableEq S] (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (d * (Fintype.card J : ℝ))
      (t.sandwich m i F * conv m m (asSeries A) - t.sandwich m i (F * asSeries A)) := by
  unfold sandwich
  rw [Matrix.mul_assoc]
  exact (lowRank_conv_poly _ _ F A ha).sub_left _

/-- Sandwich acting on jets at `x`. -/
def sandwichAt (x : K) (F : Matrix I J K⟦X⟧) : Matrix (Fin m × I) (Fin m × J) K :=
  (shiftMatrix m m x ⊗ₖ 1) * t.sandwich m i F * (shiftMatrix m m (-x) ⊗ₖ 1)

variable [DecidableEq S] (x : K)

theorem lowRank_sandwichAt_left (A : Matrix I J K[X])
    (ha : ∀ i j, (A i j).natDegree ≤ d) (F : Matrix J S K⟦X⟧) :
    LowRank ((1 + t.depth * 2) * (d * (Fintype.card J : ℝ)))
      (conv m m (asSeries (move x A)) * t.sandwichAt m i x F -
        t.sandwichAt m i x (asSeries A * F)) := by
  unfold sandwichAt
  rw [add_mul, one_mul, mul_assoc (t.depth : ℝ), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply LowRank.sub_right
  refine ((lowRank_shift_poly m m x A ha).sub_symm.sub_right _).sub_trans ?_
  rw [Matrix.mul_assoc]
  exact (t.lowRank_sandwich_left m i A ha F).sub_left _

theorem lowRank_sandwichAt_right (F : Matrix S I K⟦X⟧)
    (A : Matrix I J K[X]) (ha : ∀ i j, (A i j).natDegree ≤ d) :
    LowRank (2 * (d * (Fintype.card J : ℝ)))
      (t.sandwichAt m i x F * conv m m (asSeries (move x A)) -
        t.sandwichAt m i x (F * asSeries A)) := by
  have h := lowRank_shift_poly' m m x 0 A ha
  rw [zero_sub, move_zero] at h
  simp only [sandwichAt, Matrix.mul_assoc]
  rw [two_mul]
  apply LowRank.sub_left
  refine (h.sub_left _).sub_trans ?_
  rw [← Matrix.mul_assoc]
  exact (t.lowRank_sandwich_right m i F A ha).sub_right _

/-! ## Correspondence of scalar trims with tau -/

theorem shifts_eq_tau (j : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ j, t.len m k = Curves.Continuation.len m k)
    (hz : ∀ k < j, t.center i k = z (j - k)) :
    shiftMatrix m m (z j) * t.shifts m i j =
      tau m j z * shiftMatrix _ (t.len m j) (z 0) := by
  induction j generalizing z with
  | zero =>
    rw [shifts, tau]
    change shiftMatrix m m (z 0) * (1 : Matrix (Fin m) (Fin m) K) =
      (1 : Matrix (Fin m) (Fin m) K) * shiftMatrix m m (z 0)
    rw [Matrix.mul_one, Matrix.one_mul]
  | succ j ih =>
    have e := ih (fun k => z (k+1)) (fun k hk => hlen k (by omega))
      (fun k hk => by rw [hz k (by omega), show j+1-k = j-k+1 by omega])
    rw [shifts, ← Matrix.mul_assoc, e, tau, translateMat_eq_shiftMatrix, hz j (by omega),
      Nat.add_sub_cancel_left, Matrix.mul_assoc, Matrix.mul_assoc,
      shiftMatrix_mul_shiftMatrix _ (hlen (j+1) le_rfl).le, sub_add_cancel,
      hlen j (by omega), shiftMatrix_mul_trim]

end Tape

theorem conv_const_shift_zero {R I J : Type} [CommSemiring R] (m n : ℕ)
    (A : Matrix I J R) :
    conv m n (A.map PowerSeries.C) = shiftMatrix m n (0 : R) ⊗ₖ A := by
  ext i j
  simp only [conv, of_apply, map_apply, kroneckerMap_apply, PowerSeries.coeff_C,
    shiftMatrix_zero_apply]
  split_ifs <;> first | omega | simp

theorem conv_one_shift_zero {R I : Type} [CommSemiring R] [DecidableEq I] (m n : ℕ) :
    conv m n (1 : Matrix I I R⟦X⟧) = shiftMatrix m n (0 : R) ⊗ₖ 1 := by
  simpa using conv_const_shift_zero m n (1 : Matrix I I R)

omit [Fintype I] [DecidableEq I] in
theorem conv_mul_shiftMatrix (m n : ℕ) (x : K) (F : Matrix I J K⟦X⟧) :
    conv m m F * (shiftMatrix m n x ⊗ₖ 1) =
      conv m n F * (shiftMatrix n n x ⊗ₖ (1 : Matrix J J K)) := by
  have hs : shiftMatrix m n x = shiftMatrix m n (0 : K) * shiftMatrix n n x := by
    rw [shiftMatrix_mul_shiftMatrix _ le_rfl, zero_add]
  rw [hs, kronMulOne, ← conv_one_shift_zero, ← Matrix.mul_assoc, conv_mul_conv le_rfl,
    Matrix.mul_one]

open Curves in
theorem Tape.sandwichAt_eq_tau (t : Tape K) (m i : ℕ) (z : ℕ → K)
    (hlen : ∀ k ≤ t.depth, t.len m k = Continuation.len m k)
    (hz : ∀ k < t.depth, t.center i k = z (t.depth - k))
    (h0 : z 0 = 0) (F : Matrix I J K⟦X⟧) :
    t.sandwichAt m i (z t.depth) F =
      (tau m t.depth z ⊗ₖ 1) * conv (Continuation.len m t.depth) (Continuation.len m t.depth) F *
        (shiftMatrix (Continuation.len m t.depth) m (-z t.depth) ⊗ₖ 1) := by
  rw [sandwichAt, sandwich, ← Matrix.mul_assoc, ← kronMulOne,
    t.shifts_eq_tau m i _ z hlen hz, h0, hlen _ le_rfl, shiftMatrix_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, conv_mul_shiftMatrix (Continuation.len m t.depth) m]

end MumfordTate.L
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Passage
section

/-!
# The jet argument

In `Passage.eval`, a matrix function `f` is applied on long jets at a point,
then the result is approximately continued along a chain to shorter jets,
and `g` is applied at the endpoint. We prove:

* Accuracy (`low`) on the low input modes (the jets of low-degree input
  polynomials). The expression approximates the intended matrix, namely
  `g` times the continuation of `f` (assumed constant as a germ).
* A hull bound (`hull`) based only on hull bounds at the two endpoints.
  It behaves well through the long-jet continuation operation. Necessary
  slack in log precision costs only order jet length.
* Polynomial change of gauge affects only low rank (`lowRank`).

This allows two passages to be compared: one suited to arithmetic application,
another with the hull property for the right atom sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L MatrixApprox
open Real (log)

variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}

def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))

lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)

lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)

def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)

structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k

structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g

variable {S S' : Set (Matrix ι ι ℂ)}

namespace DiskHull

variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf

lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1

lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1

lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le

lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound

lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n

end DiskHull

variable {z : ℕ → ℂ}

lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large

lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))

namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)

lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ

lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]

variable [DecidableEq ι]

def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)

lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])

lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]

/-- Comparing two passages related by polynomial change of gauge. -/
lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))

end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Course
section

/-!
# Two passages along a chain

Here are our two versions of the analytic continuation algorithm as
`Passage`s:

* The raw passage, using the given analytic frames.
* The localized passage, using the backward-localizing polynomial.

They may be compared by the rank lemma from `Passage`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}

/-- A chain with the quantitative closeness and geometry for continuation. -/
structure Course (R k : ℝ) (t : ℕ) (z : ℕ → U A) : Prop where
  radius : 1 ≤ R
  large : overhead (4 * R) ≤ k
  chain : Chain R (exp (-1000*k)) t z

namespace Course
variable (c : Course R k t z) {i : ℕ}
include c

lemma pos : 0 < R := one_pos.trans_le c.radius

lemma four : 4 * R ≤ overhead (4 * R) := overhead_ge (by linarith [c.radius])

lemma large' : 1 ≤ k := by linarith [c.radius, c.four, c.large]

set_option maxRecDepth 6000 in
lemma small : exp (-k) ≤ 1 / overhead (4 * R) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith [c.four, c.pos]) (by linarith [Real.add_one_le_exp k, c.large])

lemma close : exp (-k) ≤ 1 / R / 4 :=
  c.small.trans (by
    rw [div_div, mul_comm R]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) c.pos) c.four)

lemma spacing : exp (-1000*k) ≤ 1 / R / 2 :=
  (Real.exp_le_exp.mpr (show -1000*k ≤ -k by linarith [c.large'])).trans
    (c.close.trans (by linarith [Real.exp_pos (-k), c.close]))

lemma journey : Journey k t (fun i => (z i : ℂ)) where
  large := c.large'
  step i hi := by
    rw [← dist_eq_norm, dist_comm]
    exact c.chain.dist_le hi
  size i hi :=
    (norm_sub_le ..).trans ((add_le_add (c.chain.inCore hi).norm_le
      (c.chain.inCore le_rfl).norm_le).trans
        (by linarith [Real.add_one_le_exp k, c.large, c.four, c.pos]))

lemma disk_edge (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4 * R) (z i) y ∧ dist (z i) y ≤ 1 / overhead (4 * R) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by
    linarith [Real.exp_pos (-k), c.close]))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz c.radius (h.trans c.close)).mono
    (by linarith [c.pos]) (by linarith [c.pos]), h.trans c.small⟩

variable {s : TransportSystem A ι}

lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * R) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * R) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short c.spacing hi).mono c.pos (by linarith [c.pos]) hi).step hw,
    by rw [TransportSystem.along, s.forward_coe, s.trans]⟩

def raw (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain c.spacing hi
  last := .of_forall fun w => by
    rw [TransportSystem.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))

lemma gauge_end (g : s.BackwardGauge (4 * R) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := k) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he hd).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]

def localized (g : s.BackwardGauge (4 * R) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * R) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain c.spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, TransportSystem.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * R) g.L (z 0) (z t)
  Sg := s.atoms (4 * R) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he hd
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩

lemma rank (g : s.BackwardGauge (4 * R) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw g).eval - (c.localized g).eval) := by
  refine ((c.raw g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)

end Course
end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
section

/-!
# Analytic continuation theorem

Proof using the kernel theorem.

* `TransportSystem`, `Localization`, `Parameters`: backward localization
* `Accuracy`, `Matrix`: continuing matrix functions by the jet register
* `Passage`, `Course`: polynomial-gauge comparison
* Here: harvest the transport model
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox MumfordTate.L
open Real (log)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m t n : ℕ}

theorem cut_small {d : ℂ} {F : Matrix (Fin m × ι) (Fin n × ι) ℂ}
    {T : Matrix ι ι ℂ} {j : ℝ}
    (h : Paid j (F * (translateMat n m d ⊗ₖ (1 : Matrix ι ι ℂ)) -
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T)) :
    MatSmall j (cut d F.prodSwap - T ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  rw [← MatSmall.prodSwap_iff, cut, prodSwap_sub, prodSwap_mul,
    prodSwap_prodSwap, prodSwap_kron, prodSwap_kron]
  exact h.small

variable {R k X : ℝ}

/-- From two passages with low-rank discrepancy to a transport model. -/
theorem Passage.model {z : ℕ → ℂ} {S S' : Set (Matrix ι ι ℂ)}
    {T : Matrix ι ι ℂ} {r : ℝ}
    (a : Passage k t m (4*X*m) z S' T)
    (b : Passage k t m (4*X*m) z S T)
    (j : Journey k t z) (hm : 1 ≤ (m : ℝ))
    (hx : 1000*k*len m t ≤ X*m)
    (hr : LowRank r (a.eval - b.eval)) :
    HasModel (20*k*len m t) (-2*X*m) r (-40*k*m) S (z 0 - z t) T a.eval.prodSwap := by
  have h1 : (m : ℝ) ≤ k*m := le_mul_of_one_le_left (by positivity) j.large
  have h2 : k*m ≤ k*len m t := by
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_len ..)) j.nonneg
  have bound :
      16*k*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*k*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [j.large, Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M, hb, hn, he⟩ := (b.hull j hm).approx
  have err : Paid (-2*X*m) (M - b.eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound, hx, h2, h1, hm])
  have hr' : LowRank r (b.eval - a.eval) := neg_sub a.eval b.eval ▸ hr.neg
  refine ⟨((MatSmall.of_op (a.hull j hm).norm_le).mono bound).prodSwap,
    (cut_small (a.low j)).mono (by linarith only [h1, hm]),
    M.prodSwap, mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),
    ((MatSmall.of_op hn).mono bound).prodSwap, ?_,
    (Near.of_corrected err.small hr').symm.prodSwap⟩
  have test := paid_translate (len m t) m j.nonneg (j.size _ (Nat.zero_le _))
  have htest : -2*X*m + (2+k)*m ≤ -80*k*m := by linarith only [hx, h2, h1, hm]
  have acc := ((err.mul (test.kron_one ι)).mono htest).add (b.low j)
  rw [Matrix.sub_mul, sub_add_sub_cancel] at acc
  exact (cut_small acc).mono (by linarith only [h1, hm, fee_le (K := ℂ)])

theorem prodSwap_conv {K I J : Type} [Semiring K] (m : ℕ) (F : Matrix I J (PowerSeries K)) :
    (conv m m F).prodSwap = jetMat m F :=
  Matrix.ext fun i j => (jetMat_apply m F i j).symm

variable {A : Finset ℂ} {s : TransportSystem A ι} {z : ℕ → U A}

theorem Course.raw_eval (c : Course R k t z)
    (g : s.BackwardGauge (4 * R) X t m (z t)) :
    (c.raw g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl

end

theorem ContinuationClaim.assemblyStep [KernelClaim] : ContinuationClaim := by
  intro R k0 hR hk0
  let k := max k0 (overhead (4 * R))
  have hk : 1 ≤ k := hk0.trans (le_max_left ..)
  refine ⟨exp (-1000*k), Real.exp_pos _, fun t => ?_⟩
  have ht : 1 ≤ (2 : ℝ)^t := one_le_pow₀ (by norm_num)
  refine ⟨20*k*2^t + 4, by nlinarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * overhead (4 * R) * (t + 1)),
    eventually_ge_atTop (1000*k*2^t), eventually_ge_atTop (4 : ℝ)]
      with X hlarge hprec hx
  intro m hm A hg ι ι' ι'' _ _ _ _ s z hz a b hd hs ha hb
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  have hle : R ≤ 4 * R := by linarith only [hR]
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono hle)
    ((hz.inCore le_rfl).mono hg.pos hle) hlarge hm control
  have c : Course R k t z := ⟨hg.one_le, le_max_right .., hz⟩
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have modeled := (c.raw g).model (c.localized g) c.journey (huge.trans hm)
    (by rw [hl, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hprec (by positivity))
    (c.rank g)
  rw [c.raw_eval] at modeled
  have overhead_le :
      m / X^20 + m / X^20 + log (Fintype.card ι) + log (Fintype.card ι) ≤ 4 * m := by
    have hf : m / X^20 ≤ m := div_le_self (by positivity) huge
    have hlog : log (Fintype.card ι) ≤ m := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with h|h
      · rw [← h, Real.log_zero]; exact Nat.cast_nonneg _
      exact ((Real.log_le_iff_le_exp h).mpr hd).trans hf
    linarith only [hf, hlog]
  refine (modeled.transform ha hb overhead_le ?_).mono ?_ ?_ le_rfl ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rw [hl, add_mul, ← mul_assoc]
  · linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg m)]
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hk, show k0 ≤ k from le_max_left ..]

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Continuation.Tracing
section

/-!
# Tracing

A fixed path class admits fine chains in any dense subset containing
the endpoints (and in a fixed core). Also simultaneous version for
finitely many path classes and a jointly dense parametrization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval

variable {A : Finset ℂ} {x y : U A} {t : ℕ}

/-- The direct-step path along a chain matches a specified path class. -/
def Traces (p : πpath x y) (t : ℕ) (z : ℕ → U A) : Prop :=
  ∃ (hx : z 0 = x) (hy : z t = y), path t z = p.cast hx hy

variable {p : πpath x y} {z : ℕ → U A}

lemma Traces.source (h : Traces p t z) : z 0 = x :=
  h.choose

lemma Traces.target (h : Traces p t z) : z t = y :=
  h.choose_spec.choose

lemma Traces.path_eq (h : Traces p t z) : path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec

/-! ## Sampling a path -/

private lemma uniform_partition (ht : 0 < t) :
    ∃ s : ℕ → I, s 0 = 0 ∧ s t = 1 ∧ ∀ i, dist (s i) (s (i+1)) ≤ 1 / (t : ℝ) := by
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t), ?_, ?_, fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, ← sub_div]
  simp [abs_of_pos ht']

private lemma sample {R : ℝ} (γ : Path x y) (s : ℕ → I)
    (hs : s 0 = 0) (ht : s t = 1)
    (h : ∀ i r, r ∈ uIcc (s i) (s (i+1)) → Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)) := by
  have key (i : ℕ) : path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)) := by
    induction i with
    | zero => rw [path, γ.subpath_self, mk_refl]
    | succ i ih =>
      have E : mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))) := by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩ := (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step, ih, ← E, ← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx : γ (s 0) = x) (hy : γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs, ht]
  exact ⟨γ.source, γ.target, by rw [γ.subpath_zero_one, mk_cast]⟩

lemma eventually_sample (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ z, (∀ i, InCore R (z i)) ∧ (∀ i, dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z := by
  induction p using πpath.ind with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε, hε, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het : 1 / (t : ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩ := uniform_partition ht
  have core r := hc (mem_range_self r)
  refine ⟨_, fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R := R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd : dist (s i) r ≤ dist (s i) (s (i+1)) := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))

/-! ## Perturbation -/

lemma path_square {z' : ℕ → U A} {R S : ℝ}
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z') := by
  induction t with
  | zero => rw [path, path, refl_trans, trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step, path_step, ← trans_assoc _ (path i z'), ← ih, trans_assoc, trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]

lemma Traces.congr {z' : ℕ → U A} {R S : ℝ} (hz : Traces p t z)
    (hx : z' 0 = x) (hy : z' t = y)
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) : Traces p t z' := by
  have aux {a b c d : U A} (h₁ : a = x) (h₂ : b = y) (h₃ : c = x) (h₄ : d = y)
      {q : πpath c d} (e : (p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄ := by
    subst a b c d
    simpa using e.symm
  have e := path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx, hy, aux _ _ hx hy e⟩

private lemma perturb {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 3 * ε ≤ δ) (hε : 3 * ε ≤ 1 / (2 * R) / 2)
    (hc : ∀ i, InCore R (z i)) (hd : ∀ i, dist (z i) (z (i+1)) ≤ ε)
    (hz : Traces p t z)
    {w : ℕ → ℂ} (hx : w 0 = x) (hy : w t = y) (hw : ∀ i, dist (z i : ℂ) (w i) ≤ ε) :
    ∃ z', (∀ i, w i = (z' i : ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z' := by
  have hε0 := dist_nonneg.trans (hd 0)
  have hr := one_pos.trans_le hR
  have hε' : ε ≤ 1 / R / 2 := by rw [mul_comm 2, ← div_div] at hε; linarith
  let z' (i) : U A :=
    ⟨w i, (hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw : ∀ i, dist (z i) (z' i) ≤ ε := hw
  have hc' i := (hc i).of_close hR ((hw i).trans hε')
  have hd' i : dist (z' i) (z' (i+1)) ≤ 3 * ε := by
    linarith [hd i, hw i, hw (i+1), dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z', fun _ => rfl, ⟨fun _ => hc' _, fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩

/-! ## Simultaneous tracing -/

variable {K : Type*}

lemma eventually_tracing_pi {ι : Type*} [Finite ι] {A : ι → Finset ℂ}
    {x y : ∀ v, U (A v)} {f : K → ι → ℂ} (hf : DenseRange f)
    {a b : K} (ha : ∀ v, f a v = x v) (hb : ∀ v, f b v = y v)
    (p : ∀ v, πpath (x v) (y v)) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∀ v, ∃ z : ℕ → U (A v), (∀ i, f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z := by
  cases nonempty_fintype ι
  have h : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε := min δ (1 / (2*S) / 2) / 3
  have hs' := one_pos.trans_le hR
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i : ℂ)) ε hε
  let w i := if i = 0 then a else if i = t then b else u i
  have hw : w 0 = a := ite_eq_left rfl
  have hw' : w t = b := by simp [w, ht.ne']
  refine ⟨w, hw, hw', fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw, ha]
  · rw [hw', hb]
  · intro i
    by_cases hi : i = 0
    · rw [hi, hw, ha, (hz v).source, dist_self]
      exact hε.le
    by_cases hi' : i = t
    · rw [hi', hw', hb, (hz v).target, dist_self]
      exact hε.le
    rw [show w i = u i by simp [w, hi, hi']]
    exact (dist_le_pi_dist (fun v => (z v i : ℂ)) _ v).trans (hu i).le

lemma eventually_tracing {f : K → ℂ} (hf : DenseRange f)
    {a b : K} (ha : f a = x) (hb : f b = y) (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∃ z : ℕ → U A, (∀ i, f (w i) = z i) ∧ Chain R δ t z ∧ Traces p t z := by
  have hd : DenseRange (fun k (_ : Unit) => f k) :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp hf
      (Homeomorph.funUnique Unit ℂ).symm.continuous
  simpa only [forall_const] using
    eventually_tracing_pi hd (fun _ => ha) (fun _ => hb) (fun _ => p)

end OAI.NumberTheory.Transcendence.Curves.Continuation

end
end
end
