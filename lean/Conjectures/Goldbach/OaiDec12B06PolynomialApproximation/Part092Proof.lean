import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part085Endpoint

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Rectify
section

/-!
# Correcting the loop gate

Patch both endpoints of the sandwich. Also tune factors of the low
rank correction furnished by the arc property. This gives an
arithmetic matrix approximating the desired model at high with no
rank cost. At other embeddings it costs twice the rank, and we
ensure global house and denominator bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Topology MatrixApprox

section Tune

variable {U V : Type*} {b e r : ℝ}

lemma lim_mul {W : Type*} [Fintype V] {A : Matrix U V ℂ} {B : Matrix V W ℂ}
    {X : ℕ → Matrix U V ℂ} {Y : ℕ → Matrix V W ℂ}
    (hX : Tendsto X atTop (𝓝 A)) (hY : Tendsto Y atTop (𝓝 B)) :
    Tendsto (fun s => X s * Y s) atTop (𝓝 (A * B)) :=
  by
    apply tendsto_matrix_iff.mpr
    intro i j
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ (fun k _ =>
      (tendsto_matrix_iff.mp hX i k).mul (tendsto_matrix_iff.mp hY k j))

private lemma tuneMat {X : Matrix U V ℂ} (hb : 0 ≤ b) (hX : MatSmall b X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      (∀ s, Paid 0 (A s)) ∧
      ∀ s (σ : qbar →+* ℂ), MatSmall (b + 2) ((A s).map σ) :=
  ⟨fun s => X.map (tuned s),
    tendsto_matrix_iff.mpr (fun u v => tuned_limit (X u v)),
    fun _ => Paid.integral (fun _ _ => tuned_integral ..),
    fun s σ u v => tuned_small s hb (hX u v) σ⟩

variable [Fintype U] [Fintype V]

private lemma tuneRank {X : Matrix U V ℂ} (hb : 1 ≤ b)
    (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : MatSmall (3*b) X) (hr : LowRank r X) :
    ∃ A : ℕ → Matrix U V qbar, Tendsto (fun s => (A s).map inc) atTop (𝓝 X) ∧
      ∀ s, Paid 0 (A s) ∧ LowRank r (A s) ∧
        ∀ σ : qbar →+* ℂ, MatSmall (10*b) ((A s).map σ) := by
  obtain ⟨Y,Z,h,hY,hZ⟩ := factor_small (p := Fin X.rank) hX (by simp)
  obtain ⟨D,hD,dD,hD'⟩ := tuneMat (by positivity) hY
  obtain ⟨E,hE,dE,hE'⟩ := tuneMat le_rfl hZ
  have hlog : Real.log (Fintype.card (Fin X.rank)) ≤ b := by
    apply log_card_le (by positivity)
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr X.rank_le_card_height).trans hU
  refine ⟨fun s => D s * E s, ?_, fun s =>
    ⟨((dD s).mul (dE s)).mono (by simp), (LowRank.mul ..).mono (by rwa [Fintype.card_fin]),
    fun σ => ?_⟩⟩
  · simpa only [Matrix.map_mul, h] using lim_mul hD hE
  · rw [Matrix.map_mul]
    exact ((hD' s σ).mul (hE' s σ)).mono (by linarith only [hlog, hb])

/-- Remove the rank error at one embedding. -/
lemma correctRank {X : ℕ → Matrix U V qbar} {C N : Matrix U V ℂ}
    (hb : 1 ≤ b) (he : e ≤ b) (hU : (Fintype.card U : ℝ) ≤ exp b)
    (hX : Tendsto (fun s => (X s).map inc) atTop (𝓝 C))
    (hC : MatSmall b C) (hN : MatSmall b N) (h : Near r e C N) :
    ∃ s, ∃ A : Matrix U V qbar,
      MatSmall (e+1) ((X s + A).map inc - N) ∧ Paid 0 A ∧ LowRank r A ∧
      ∀ σ : qbar →+* ℂ, MatSmall (10*b) (A.map σ) := by
  obtain ⟨R,hr,hE⟩ := h.symm
  have hR : MatSmall (3*b) R := by
    rw [← sub_sub_cancel (N-C) R]
    exact ((hN.sub hC).sub hE).mono
      (by rw [max_self, max_eq_left (by linarith only [he])]; linarith only [hb])
  obtain ⟨A,lim,hA⟩ := tuneRank hb hU hR hr
  obtain ⟨s, hs⟩ := ((hX.add lim).eventually (Metric.ball_mem_nhds _ (Real.exp_pos e))).exists
  rw [dist_eq_norm] at hs
  refine ⟨s, A s, ?_, hA s⟩
  rw [Matrix.map_add _ (map_add inc)]
  have := (MatSmall.of_op hs.le).sub hE
  rwa [max_self, show ∀ Z, Z - (C + R) - (N - C - R) = Z - N by intro Z; abel] at this

end Tune

section Helpers

variable {U V W : Type*} (S : Type*) [DecidableEq S]

lemma paidLast {b : ℝ} {X : Matrix (U × V) (U × V) qbar} (hX : Paid b X) :
    Paid b (onLast S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onLast_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma paidSides {b : ℝ} {X : Matrix (U × V) (U × W) qbar} (hX : Paid b X) :
    Paid b (onSides S X) := by
  refine hX.transport _ (fun u v => ?_)
  rw [onSides_apply]; split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

lemma smallLast {b : ℝ} {X : Matrix (U × V) (U × V) ℂ} (hX : MatSmall b X) :
    MatSmall b (onLast S X) := by
  intro u v
  rw [onLast_apply]; split
  · exact hX ..
  · rw [norm_zero]; positivity

lemma limLast {X : ℕ → Matrix (U × V) (U × V) ℂ} {Y}
    (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun s => onLast S (X s)) atTop (𝓝 (onLast S Y)) := by
  rw [tendsto_matrix_iff] at h ⊢
  intro u v
  simp only [onLast_apply]
  split
  · exact h ..
  · exact tendsto_const_nhds

lemma op_pay [Fintype U] [Fintype V] {a b c : ℝ} {X : Matrix U V ℂ}
    (hX : MatSmall a X) (hV : (Fintype.card V : ℝ) ≤ exp b) (h : b+a ≤ c) :
    ‖X‖ ≤ exp c :=
  hX.op.trans ((mul_le_mul_of_nonneg_right hV (Real.exp_pos a).le).trans
    (by rwa [←Real.exp_add, Real.exp_le_exp]))

lemma factorsLow {U V : Type} [Fintype U] [Fintype V]
    {X : Matrix U V ℂ} {r : ℝ} (h : LowRank r X) : Factors r X :=
  ⟨Fin X.rank, inferInstance, by rwa [Fintype.card_fin], factor_rank X⟩

end Helpers

/-! ## Rectangular gate on primitive sheets -/

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y]
variable {L : ℕ} {p : Pace L}

abbrev Nodes (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] (V n : ℕ) :=
  (Sheet ι V × Clk p Y) × Fin n

abbrev Panel (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] (V n : ℕ) :=
  Matrix (Nodes p ι Y V (M p)) (Nodes p ι Y V n)

open Curves in
def Menu (t : Transition ι) (w : Poly ι (Clk p Y))
    (V c n : ℕ) [NeZero V] (σ : GQ) : Submodule ℂ (Panel p ι Y V n ℂ) :=
  Continuation.allowed (M p) n (simultaneous t σ V w ''
    {z | z ∈ t.moves σ ∧ IsSmall (cap L c) z})

def dress {V n : ℕ} [NeZero V]
    (D : Matrix (Local p Y (M p)) (Local p Y (M p)) ℂ)
    (X : Panel p ι Y V n ℂ) (E : Matrix (Local p Y n) (Local p Y n) ℂ) :
    Panel p ι Y V n ℂ :=
  onLast (Sheet ι V) D * X * onLast (Sheet ι V) E

open Curves in
structure Rect (t : Transition ι) (w : Poly ι (Clk p Y))
    (V c n : ℕ) [NeZero V] where
  ge : M p ≤ n
  mat : Panel p ι Y V n qbar
  paid : Paid (cost p) mat
  house (σ : GQ) : t.valid σ → ‖mat.map (emb σ)‖ ≤ exp (cost p)
  model : Panel p ι Y V n ℂ
  high : model ∈ Menu t w V c n 1
  fault :
    ‖Continuation.cut 0 model -
      simultaneous t 1 V w t.target ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)
  precise : ‖mat.map inc - model‖ ≤ noise p
  low (σ : GQ) : t.valid σ →
    ∃ X ∈ Menu t w V c n σ, ∃ D E Z, Okay D ∧ Okay E ∧
      Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖mat.map (emb σ) - (dress D X E + Z)‖ ≤ noise p

variable {t : Transition ι} {h h' : Hol ι} {w : Poly ι (Clk p Y)}
variable {V c n : ℕ} [NeZero V] {q : ℝ}

structure Patches (C : Panel p ι Y V n qbar) where
  val : ℕ → Panel p ι Y V n qbar
  paid (s) : Paid (3 * fee p) (val s)
  limit : Tendsto (fun s => (val s).map inc) atTop (𝓝 (C.map inc))
  dressed (s) (σ : GQ) : ∃ D E, Okay D ∧ Okay E ∧
    (val s).map (emb σ) = dress D (C.map (emb σ)) E

lemma patch_sandwich {F : Matrix (Sheet ι V × Fin (M p)) (Sheet ι V × Fin n) qbar}
    (hF : Paid (fee p) F) (a : Patch (jetMat (M p) (run w h'))) (b : Patch (jetMat n (run w h))) :
    Nonempty (Patches (sandwich w h h' F)) := by
  refine ⟨fun s => onLast _ (a.val s) * onSides _ F * onLast _ (b.val s),
    fun s => ?_, ?_, fun s σ => ?_⟩
  · refine (((paidLast _ (a.paid s)).mul (paidSides _ hF)).mul (paidLast _ (b.paid s))).mono ?_
    exact le_of_eq (by ring)
  · simp only [sandwich, Matrix.map_mul, map_onLast]
    exact lim_mul (lim_mul (limLast _ a.limit) tendsto_const_nhds) (limLast _ b.limit)
  · obtain ⟨D,hD,eD⟩ := a.left s (emb σ)
    obtain ⟨E,hE,eE⟩ := b.right s (emb σ)
    exact ⟨D,E,hD,hE, by simp only [dress,sandwich,Matrix.map_mul,map_onLast,eD,eE,
      onLast_mul,Matrix.mul_assoc]⟩

omit [DecidableEq Y] in
lemma Schedule.card (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (M p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (Nat.cast_nonneg _)).trans hp.volume

omit [DecidableEq Y] in
lemma Schedule.card' (hp : Schedule p ι Y V c q) (hn : n ≤ c * M p) :
    (Fintype.card (Nodes p ι Y V n) : ℝ) ≤ exp (fee p) :=
  (hp.card hn).trans (Real.exp_le_exp.mpr hp.m_ok)

/-- Scalar model data we need at one embedding, recast with the scheduled margins. -/
private def quota (p : Pace L) (ι Y : Type) [Fintype ι] [DecidableEq ι] [Fintype Y]
    (V : ℕ) [NeZero V] : ℝ :=
  Fintype.card (Nodes p ι Y V (M p)) / (rate L : ℝ)

open Curves in
private structure View (t : Transition ι) (w : Poly ι (Clk p Y)) (c : ℕ) (σ : GQ)
    (C : Panel p ι Y V n ℂ) where
  model : Panel p ι Y V n ℂ
  mem : model ∈ Menu t w V c n σ
  small : MatSmall (fee p) C
  bound : MatSmall (fee p) model
  near : Near (quota p ι Y V) (-((rate L : ℝ) * M p)) C model
  fault : σ = 1 → ‖Continuation.cut 0 model -
      simultaneous t σ V w t.target ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)‖ ≤
      exp (-5 * M p)

private lemma view_sandwich (hp : Schedule p ι Y V c q)
    (hw : Test t.grade (probe p) w) (ht : t.delta = 0)
    (x : Realization t h h' 10 c V (rate L) (M p)) (σ : GQ) (hσ : t.valid σ) :
    Nonempty (View t w c σ ((sandwich w h h' x.F).map (emb σ))) := by
  obtain ⟨g,hg,hs,_,X,hX,hb,hf,hn⟩ :=
    x.model σ (probe_pos p) hp.probe_ok hw hσ hp.fast_enough le_rfl
  refine ⟨X, hX, hs.mono hp.cm_ok, hb.mono hp.cm_ok, ?_, fun h1 => ?_⟩
  · rwa [quota, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  · rw [ht, map_zero, hg h1] at hf
    refine op_pay hf (hp.card (x.ge.trans x.le)) ?_
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (M p)]

private lemma dressed_low (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ c * M p)
    {C A : Panel p ι Y V n ℂ} {σ : GQ} (x : View t w c σ C)
    {D E} (hD : Okay D) (hE : Okay E)
    (hA : MatSmall (10 * fee p) A) (hr : LowRank (quota p ι Y V) A) :
    ‖dress D C E + A‖ ≤ exp (cost p) ∧
    ∃ Z, Factors (exp (-200 * R L) * Fintype.card (Nodes p ι Y V (M p))) Z ∧
      ‖dress D C E + A - (dress D x.model E + Z)‖ ≤ noise p := by
  have hf := hp.fee_ge_one
  have hl := smallLast (Sheet ι V) hD.small
  have hk := smallLast (Sheet ι V) hE.small
  have hlog := log_card_le (by positivity) (hp.card' hn)
  have hlog' := log_card_le (by positivity) (hp.card' hm)
  constructor
  · have hs : MatSmall (10 * fee p) (dress D C E) :=
      ((hl.mul x.small).mul hk).mono (by linarith only [hf,hlog,hlog'])
    exact op_pay (hs.add hA) (hp.card' hn)
      (by rw [max_self]; linarith only [hf,hp.covers])
  · obtain ⟨Z,hZ,herr⟩ := (x.near.mul_left hl).mul_right hk
    refine ⟨Z+A, (factorsLow (hZ.add hr)).mono ?_, ?_⟩
    · apply le_trans _ (mul_le_mul_of_nonneg_right hp.rank (Nat.cast_nonneg _))
      exact le_of_eq (by unfold quota; ring)
    · rw [← add_assoc, add_sub_add_right_eq_sub, ← sub_sub]
      apply le_trans _ hp.error
      exact op_pay herr (hp.card' hn) (by linarith only [hf,hlog,hlog'])

private lemma rectify' (hp : Schedule p ι Y V c q)
    (hn : n ≤ c * M p) (hm : M p ≤ n)
    {C : Panel p ι Y V n qbar} (y : Patches C) (h1 : t.valid 1)
    (view : ∀ σ, t.valid σ → Nonempty (View t w c σ (C.map (emb σ)))) :
    Nonempty (Rect t w V c n) := by
  obtain ⟨x⟩ := view 1 h1
  have hf := hp.fee_ge_one
  obtain ⟨s,A,hprec,hpay,hr,hA⟩ := correctRank hf
    (by exact (neg_nonpos.mpr (by positivity)).trans (by positivity))
    (hp.card' (hm.trans hn)) y.limit x.small x.bound x.near
  refine ⟨hm, y.val s + A, ?_, ?_, x.model, x.mem, x.fault rfl, ?_, ?_⟩
  · exact ((y.paid s).add hpay).mono (by linarith only [hf,hp.covers])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    rw [Matrix.map_add _ (map_add _), he]
    exact (dressed_low hp hn (hm.trans hn) x hD hE (hA _) (hr.map _)).1
  · apply le_trans _ hp.error
    exact op_pay hprec (hp.card' hn) (by linarith only [hf])
  · intro σ hσ
    obtain ⟨x⟩ := view σ hσ
    obtain ⟨D,E,hD,hE,he⟩ := y.dressed s σ
    obtain ⟨Z,hZ,herr⟩ := (dressed_low hp hn (hm.trans hn) x hD hE (hA (emb σ)) (hr.map _)).2
    rw [Matrix.map_add _ (map_add _), he]
    exact ⟨x.model,x.mem,D,E,Z,hD,hE,hZ,herr⟩

theorem rectify [Gauge.ScalarCover.{0}] [NumberField t.K] {b : Y → ℕ}
    (r : Repeat t.grade b)
    (hp : Schedule p ι Y V c (loss t c)) (ht : t.delta = 0) (h1 : t.valid 1)
    (hh : Light t c h) (hh' : Light t c h')
    (x : Realization t h h' 10 c V (rate L) (M p)) :
    Nonempty (Rect t (repTest (aMask p Y) r) V c x.l) := by
  obtain ⟨a⟩ := patchable r hh' hp.toJetPlan (x.ge.trans x.le)
  obtain ⟨b'⟩ := patchable r hh hp.toJetPlan x.le
  have hF : Paid (fee p) x.F := by
    obtain ⟨d,hd,hF⟩ := den_of_height _ ((add_le_add_left x.height 1).trans hp.arc_cost)
    exact ⟨d,hd,fun u v => hF (u,v)⟩
  obtain ⟨y⟩ := patch_sandwich hF a b'
  exact rectify' hp x.le x.ge y h1 (view_sandwich hp (test_repTest r hp.clock) ht x)

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Inflate
section

/-!
# Inflating a loop gate

Pass from the regular sheet register to any free sheet action of the
larger comparison. Also reorder registers, and restrict the buffer
on the input side to the buffer length already present on the output.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Curves

/-- Decompose a free action equivariantly as copies. -/
lemma copies {G S : Type} [Group G] [Finite S]
    (f : G →* Equiv.Perm S) (hf : ∀ s, Function.Injective (fun g => f g s)) :
    ∃ (D : Type) (_ : Fintype D) (e : S ≃ G × D), ∀ g s,
      e (f g s) = (g * (e s).1, (e s).2) := by
  let := MulAction.compHom S f
  let D := Quotient (MulAction.orbitRel G S)
  let a := Quotient.mk (MulAction.orbitRel G S)
  let F : G × D → S := fun p => p.1 • p.2.out
  have hF (g : G) (d : D) : a (F (g,d)) = d :=
    Eq.trans (Quotient.sound ⟨g,rfl⟩) d.out_eq
  have hi : Function.Injective F := by
    rintro ⟨g,d⟩ ⟨g',d'⟩ h
    have : d = d' := by rw [← hF g d,h,hF]
    subst d'
    exact Prod.ext (hf d.out h) rfl
  have hs : Function.Surjective F := by
    intro s
    obtain ⟨g,hg⟩ := Quotient.exact (a s).out_eq.symm
    exact ⟨(g,a s),hg⟩
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨D, Fintype.ofFinite D, e.symm, fun g s => ?_⟩
  obtain ⟨⟨u,d⟩,rfl⟩ := e.surjective s
  rw [e.symm_apply_apply, e.symm_apply_eq]
  exact (mul_smul g u d.out).symm

section Cells

variable {G J K L : Type}

/-- Board on two sheets. -/
def fiberBlock (X : Matrix ((G × J) × K) ((G × J) × L) ℂ) (u v : G) :
    Matrix (J × K) (J × L) ℂ :=
  Matrix.of fun i j => X ((u,i.1),i.2) ((v,j.1),j.2)

/-- Cell at given sheets and buffer slots. -/
def cell (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (u v : G) (k : K) (l : L) : Matrix J J ℂ :=
  cut (fiberBlock X u v) k l

lemma cell_tensor (X : Matrix (G × J) (G × J) ℂ) (B : Matrix K L ℂ) (u v : G) (k l) :
    cell (X ⊗ₖ B) u v k l = B k l • X.prodBlock u v :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Fintype G] [Fintype J] [DecidableEq G]

lemma fiberBlock_left [Fintype K] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (D : Matrix (J × K) (J × K) ℂ) (u v) :
    fiberBlock (onLast G D * X) u v = D * fiberBlock X u v := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

lemma fiberBlock_right [Fintype L] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (E : Matrix (J × L) (J × L) ℂ) (u v) :
    fiberBlock (X * onLast G E) u v = fiberBlock X u v * E := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

end Cells

variable {ι Y S D : Type} [Fintype ι] [DecidableEq ι]
variable {L V n : ℕ} {p : Pace L}

def rearrange (p : Pace L) (Y : Type) (e : S ≃ Sheet ι V × D) :
    State p Y S ≃ Nodes p ι Y V (M p) × D where
  toFun := fun (j,s,k) => ((((e s).1, j), k), (e s).2)
  invFun := fun (((u,j),k),d) => (j,e.symm (u,d),k)
  left_inv x := by simp
  right_inv x := by simp

variable (e : S ≃ Sheet ι V × D) [DecidableEq D]

section Inflate
variable {R : Type} [CommRing R]

def spread (X : Panel p ι Y V (M p) R) :
    Matrix (State p Y S) (State p Y S) R :=
  (X ⊗ₖ (1 : Matrix D D R)).submatrix (rearrange p Y e) (rearrange p Y e)

def inflate (hn : M p ≤ n) (X : Panel p ι Y V n R) :
    Matrix (State p Y S) (State p Y S) R :=
  spread e (X.submatrix id (Prod.map id (Fin.castLE hn)))

lemma spread_apply (X : Panel p ι Y V (M p) R) (x y : State p Y S) :
    spread e X x y =
      if (e x.2.1).2 = (e y.2.1).2 then
        X (((e x.2.1).1, x.1), x.2.2) (((e y.2.1).1, y.1), y.2.2)
      else 0 := by
  simp [spread, Matrix.one_apply, rearrange]

lemma spread_sub (X Y' : Panel p ι Y V (M p) R) :
    spread e (X - Y') = spread e X - spread e Y' := by
  ext; simp only [Matrix.sub_apply,spread_apply]; split <;> simp

variable (hn : M p ≤ n)

lemma inflate_sub (X Y' : Panel p ι Y V n R) :
    inflate e hn (X - Y') = inflate e hn X - inflate e hn Y' :=
  spread_sub ..

lemma inflate_add (X Y' : Panel p ι Y V n R) :
    inflate e hn (X + Y') = inflate e hn X + inflate e hn Y' := by
  rw [← sub_eq_iff_eq_add, ← inflate_sub, add_sub_cancel_right]

lemma map_inflate {T : Type} [CommRing T] (X : Panel p ι Y V n R) (σ : R →+* T) :
    (inflate e hn X).map σ = inflate e hn (X.map σ) := by
  ext; simp [inflate, spread_apply, apply_ite σ]

lemma cut_inflate (X : Panel p ι Y V n ℂ) (u v) :
    cut (inflate e hn X) u v =
      if (e u.1).2 = (e v.1).2 then
        cell X (e u.1).1 (e v.1).1 u.2 (Fin.castLE hn v.2)
      else 0 := by
  ext; simp only [cut_apply,inflate,spread_apply]
  split <;> rfl

lemma paid_inflate {X : Panel p ι Y V n qbar} {a} (h : Paid a X) :
    Paid a (inflate e hn X) := by
  refine h.transport _ (fun x y => ?_)
  rw [inflate, spread_apply]
  split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

variable [NeZero V] [Fintype Y]

lemma inflate_eq [DecidableEq Y] (X : Panel p ι Y V n ℂ) :
    inflate e hn X = spread e (Continuation.cut 0 X) := by
  unfold inflate
  congr 1
  ext x y
  rw [Continuation.cut, Matrix.mul_apply, Finset.sum_eq_single_of_mem
    (y.1, Fin.castLE hn y.2) (Finset.mem_univ _)]
  · simp [translateMat_zero_apply,Prod.map]
  · intro z _ hz
    rw [kroneckerMap_apply, translateMat_zero_apply, Matrix.one_apply]
    split
    · rw [ite_eq_right, mul_zero,mul_zero]
      exact fun h => hz (Prod.ext ‹_› (Fin.ext h))
    · rw [zero_mul, mul_zero]

variable [Fintype S] [Fintype D]

lemma norm_spread_le (X : Panel p ι Y V (M p) ℂ) : ‖spread e X‖ ≤ ‖X‖ := by
  rw [spread, opNorm_submatrix_equiv]
  exact (opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le)

lemma norm_inflate_le (X : Panel p ι Y V n ℂ) : ‖inflate e hn X‖ ≤ ‖X‖ :=
  (norm_spread_le ..).trans (opNorm_submatrix_le _ _
    (Function.injective_id.prodMap (Fin.castLE_injective hn)))

lemma rank_inflate {X : Panel p ι Y V n R} {r}
    (h : Factors (r * Fintype.card (Nodes p ι Y V (M p))) X) :
    Factors (r * Fintype.card (State p Y S)) (inflate e hn X) := by
  rw [Fintype.card_congr (rearrange p Y e), Fintype.card_prod, Nat.cast_mul, ←mul_assoc]
  exact ((h.submatrix ..).kronecker (Factors.rows _)).submatrix ..

end Inflate

variable [NeZero V] [Fintype Y] [DecidableEq Y]
variable {K : Type} [Field K] [NumberField K] {A : Arm K ι} {B : Arm K Y}
variable (i : RootI K) (v : InfinitePlace K) (g : GL ι ℤ) (r : ArmRepeat A B)
variable {f : GL Y (ZMod V) →* Equiv.Perm S}

private lemma run_lift (σ : GQ) (z : GL ι ℤ) :
    run (repTest (aMask p Y) r.toRepeat) (((A.transition i v g)).dR σ z) = action B (i.move v (emb σ)) p (r.liftGL z) := by
  rw [run_repTest, Arm.transition_dR, r.lift_cmp, r.lift_map]
  rfl

private lemma lift_step (σ : GQ) (z : GL ι ℤ) :
    r.liftGL (((A.transition i v g)).step σ V z) = step B v V (emb σ) (r.liftGL z) := by
  apply Units.ext
  rw [Repeat.coe_liftGL, Arm.transition_step, r.lift_orient, r.lift_map, step_val]
  rfl

private lemma lift_allowed {σ : GQ} {z : GL ι ℤ} {a : ℕ} (ha : 1 ≤ a)
    (hz : z ∈ ((A.transition i v g)).moves σ) (hb : IsSmall a z) : Allowed B a (r.liftGL z) := by
  refine ⟨r.lift_tri (A.loop_tri hz), fun x y => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with h|⟨u,s,h⟩
  · rw [h,Matrix.one_apply]
    split
    · exact ha
    · exact Nat.zero_le _
  · rw [h]
    exact hb (false,u,s)

variable (he : ∀ u s, e (f (r.liftGL u) s) = (u * (e s).1, (e s).2))
include he

omit [DecidableEq D] in
private lemma lift_move_iff (σ : GQ) (z : GL ι ℤ) (s t) :
    s = f (step B v V (emb σ) (r.liftGL z)) t ↔
      (e s).1 = ((A.transition i v g)).step σ V z * (e t).1 ∧ (e s).2 = (e t).2 := by
  rw [← e.injective.eq_iff, ← lift_step i v g r, he, Prod.ext_iff]

omit [DecidableEq D] in
private lemma mem_cell {σ : GQ} {c : ℕ}
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n σ)
    {s t} (h : (e s).2 = (e t).2) (k l) :
    cell X (e s).1 (e t).1 k l ∈
      Submodule.span ℂ {M | ∃ z, Allowed B (cap L c) z ∧ s = f (step B v V (emb σ) z) t ∧
        M = action B (i.move v (emb σ)) p z} := by
  induction hX using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
  | mem X hm =>
    rcases hm with ⟨_, ⟨z, ⟨hz,hb⟩, rfl⟩, Z, rfl⟩
    rw [cell_tensor]
    apply Submodule.smul_mem
    by_cases hs : (e s).1 = ((A.transition i v g)).step σ V z * (e t).1
    · refine Submodule.subset_span ⟨_, lift_allowed i v g r (cap_pos ..) hz hb,
        (lift_move_iff e i v g r he ..).mpr ⟨hs,h⟩, ?_⟩
      ext
      simp only [prodBlock_apply,simultaneous,of_apply,ite_eq_left hs,run_lift]
    · have : (simultaneous (A.transition i v g) σ V (repTest (aMask p Y) r.toRepeat) z).prodBlock (e s).1 (e t).1 = 0 := by
        ext
        simp [simultaneous,hs]
      rw [this]
      exact Submodule.zero_mem _

variable {c : ℕ}

private lemma mem_high (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n 1) (s t) :
    cut (inflate e hn X) s t ∈ highSpace B v p f (cap L c) s.1 t.1 := by
  rw [cut_inflate]
  split
  next h =>
    simpa only [highSpace,emb_one,step_high,RootI.move_algebraMap] using
      mem_cell e i v g r he hX h s.2 (Fin.castLE hn t.2)
  next => exact Submodule.zero_mem _

private lemma mem_low (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} {σ : GQ} (hX : X ∈ Menu (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n σ)
    {P Q} (hP : Okay P) (hQ : Okay Q) (s t) :
    cut (inflate e hn (dress P X Q)) s t ∈ lowSpace i B v p f (cap L c) (emb σ) s.1 t.1 := by
  rw [cut_inflate]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i h
  rw [cell,dress,fiberBlock_right,fiberBlock_left,cut_mul]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  rw [cut_mul,Matrix.sum_mul]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [←cell]
  have hc := mem_cell e i v g r he hX h k l
  generalize cell X (e s.1).1 (e t.1).1 k l = Z at hc ⊢
  induction hc using Submodule.span_induction with
  | zero => rw [mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add,add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem _ hm =>
    rcases hm with ⟨z,hz,hz',rfl⟩
    exact Submodule.subset_span ⟨z, hz, hz', _, _, hP.filtered .., hQ.filtered .., rfl⟩

variable [DecidableEq S]

private lemma spread_target :
    spread e (simultaneous (A.transition i v g) 1 V (repTest (aMask p Y) r.toRepeat) g ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)) =
      target B v p f (r.liftGL g) := by
  ext ⟨x,s,k⟩ ⟨y,t,l⟩
  have hm := lift_move_iff e i v g r he 1 g s t
  rw [emb_one,step_high] at hm
  simp only [spread_apply,target,kroneckerMap_apply,of_apply,hm,simultaneous,
    run_lift,emb_one,RootI.move_algebraMap]
  split_ifs <;> simp_all

omit he in
lemma all_house {U W : Type} [Fintype U] [Fintype W]
    {X : Matrix U W qbar} {b : ℝ}
    (h : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖X.map σ‖ ≤ b) (σ : qbar →+* ℂ) :
    ‖X.map σ‖ ≤ b := by
  by_cases hσ : RootI.Good σ
  · exact h σ hσ
  · apply le_trans _ (h _ (RootI.good_conj hσ))
    apply opNorm_mono
    simp

variable [Fintype S]

private lemma gate_of_copies [Fintype D] (x : Rect (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  refine ⟨inflate e x.ge x.mat, paid_inflate e x.ge x.paid, ?_,
    inflate e x.ge x.model, mem_high e i v g r he x.ge x.high, ?_, ?_, ?_⟩
  · refine all_house (fun σ hσ => ?_)
    rw [map_inflate]
    exact (norm_inflate_le ..).trans (x.house (galOfEmbedding σ) hσ)
  · rw [inflate_eq, ← spread_target e i v g r he, ←spread_sub]
    exact (norm_spread_le ..).trans x.fault
  · rw [map_inflate, ← inflate_sub]
    exact (norm_inflate_le ..).trans x.precise
  · intro σ hσ
    obtain ⟨X,hX,P,Q,Z,hP,hQ,hZ,herr⟩ := x.low (galOfEmbedding σ) hσ
    refine ⟨_, _, mem_low e i v g r he x.ge hX hP hQ, rank_inflate e x.ge hZ, ?_⟩
    rw [map_inflate, ← inflate_add, ← inflate_sub]
    exact (norm_inflate_le ..).trans herr

omit he in
theorem gate_of_rect (hf : ∀ s, Function.Injective (fun z => f z s))
    (x : Rect (A.transition i v g) (repTest (aMask p Y) r.toRepeat) V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  obtain ⟨D', _, e', he'⟩ := copies (f.comp r.liftGL)
    (fun s => (hf s).comp r.liftGL_injective)
  classical
  exact gate_of_copies e' i v g r he' x

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Proof
section

/-!
# Arc primitives yield loop gates

Collect the loop gate proof:

* `Parameters`: put the schedules in the later pace regime.
* `Representation`: the relevant polynomial clock representations.
* `Endpoint`: right and left patches for endpoint jets.
* `Rectify`: correct to obtain high precision and at every conjugate
  costs and low-rank structure.
* `Inflate`: repeated action also on auxiliary sheet labels, and
  restriction to equal input/output sizes.

Input `ScalarCover` supplies small algebraic denominators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

private lemma ev_uniform {α : Type*} {l : Filter α} {V₀ : ℕ}
    {P : α → (V : ℕ) → [NeZero V] → Prop}
    (h : ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → ∀ᶠ a in l, P a V) :
    ∀ᶠ a in l, ∀ (V : ℕ) [NeZero V], 2 ≤ V → V ≤ V₀ → P a V := by
  let s := Set.Icc 2 V₀
  let nz (v : s) : NeZero v.val := ⟨ne_of_gt (lt_of_lt_of_le (by decide) v.property.1)⟩
  filter_upwards [eventually_all.mpr (fun v : s => @h v (nz v) v.property.1 v.property.2)] with a ha
  exact fun V _ hV h₀ => ha ⟨V,hV,h₀⟩

theorem ArcLeGate.assemblyStep [Gauge.ScalarCover.{0}] : ArcLeGate := by
  intro K _ _ i ι _ _ A hA v g hg Y _ _ B r
  let t := A.transition i v g
  have harc : Arc.Available t False := hA hg
  obtain ⟨c,h,h',hc,hh,hh',arc⟩ := harc 10
  refine ⟨1000 * c, ?_⟩
  filter_upwards [scheduled ι Y hc (loss_nonneg t c)] with L hL
  apply ev_uniform
  intro V _ hV h₀
  obtain ⟨b,_,hb⟩ := arc hV hL.1
  filter_upwards [hL.2 V h₀, (tendsto_M L).eventually_ge_atTop b] with p hp hm
  intro S _ _ f hf
  obtain ⟨x⟩ := hb ((Nat.le_mul_of_pos_right _ (probe_pos p)).trans hp.probe_ok) hm
  obtain ⟨y⟩ := rectify r.toRepeat hp rfl RootI.good_algebraMap hh hh' x
  rw [← cap_eq]
  exact gate_of_rect i v g r hf y

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop

end
end
end
