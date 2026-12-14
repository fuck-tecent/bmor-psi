import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part063Samples
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part084Clock
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part100Height

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Ideal
section

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

section Play
variable {S U V W : Type} [Fintype U] [Fintype V]

/-- Play in forward convention. -/
def Sends (A : Matrix (S × V) (S × U) ℂ) (s : S) (x : U → ℂ) (t : S) (y : V → ℂ) : Prop :=
  Plays Aᵀ s x t y

namespace Sends

variable {A : Matrix (S × V) (S × U) ℂ} {s t : S} {x : U → ℂ} {y : V → ℂ}

lemma one [DecidableEq (S × U)] (s : S) (x : U → ℂ) : Sends 1 s x s x := by
  rw [Sends, transpose_one]
  exact Plays.one _ _

lemma then_mul [Fintype S] (h : Sends A s x t y)
    {B : Matrix (S × W) (S × V) ℂ} {u z} (h' : Sends B t y u z) :
    Sends (B * A) s x u z := by
  rw [Sends, transpose_mul]
  exact Plays.mul h h'

variable [DecidableEq S]

omit [Fintype V]

lemma iff_blk :
    Sends A s x t y ↔ ∀ i, blk A i s *ᵥ x = if i = t then y else 0 := by
  constructor
  · intro h i
    funext j
    have e := Plays.coeff h i j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e
  · intro h i j
    have e := congrFun (h i) j
    by_cases hi : t = i
    · subst t; simpa [mulVec, dotProduct, blk_apply, mul_comm] using e
    · simpa [mulVec, dotProduct, blk_apply, mul_comm, hi, Ne.symm hi] using e

lemma route (p : Equiv.Perm S) (B : S → Matrix V U ℂ) (h : B s *ᵥ x = y) :
    Sends (routed p B) s x (p s) y := by
  rw [iff_blk]
  intro i
  rw [blk_routed]
  split
  · exact h
  · simp

end Sends
end Play

variable {e : Layout}

lemma sends_gauge (g : e.Gauge ℂ) (s z μ) :
    Sends g.mat s (point z μ) (g.perm s) (point ((g.aff s).act z) μ) :=
  Sends.route g.perm (fun s => reg (g.aff s)) (reg_point ..)

/-- Ideal paths. -/
structure Paths (w : e.WorldData) where
  T : e.B → GL e.B ℤ
  p : e.B → Equiv.Perm e.J
  L : Matrix e.B e.B ℂ
  bound_T : ∀ a, GLBound e.s (T a)
  bound_L : MatSmall e.s L
  reads_ok : L * reads w.r T = 1
  transport (a j) : w.handle true (p a j) = glCast e.Z (T a) * w.handle false j
  valid : w.Valid

namespace Paths
variable {w : e.WorldData} (f : Paths w)

def move : Bool → e.B → e.MoveMat ℂ
  | false, a => w.ideal false (f.T a) (f.p a)
  | true, a => w.ideal true (f.T a)⁻¹ (f.p a).symm

def Simulated (u : w.Param → ℂ) : Prop :=
  ∀ v a, Near (e.moveRank e.B e.J) (-e.goodPrec) (w.atPlace refHom u v a) (f.move v a)

lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a

/-- de Rham transport. -/
def Tdr (a : e.B) := w.action false (f.T a)

/-- Corresponding sector permutation. -/
def perm (a : e.B) : Equiv.Perm e.Sector :=
  Equiv.prodCongr (Equiv.refl _) (f.p a)

lemma copied_ideal (v) (T : GL e.B ℤ) (p : Equiv.Perm e.J) :
    copied (w.ideal v T p) =
      routed (Equiv.prodCongr (Equiv.refl e.Slot) p)
        (fun _ => registerMat e (w.action v T).val) := by
  ext ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,x⟩
  by_cases h : s = t <;> simp [copied, World.ideal, routed, h]

variable (M : Matrix e.B e.B ℂ)

def memoryGain : Bool → Matrix e.Memory e.B ℂ
  | false => Matrix.fromRows M (-1)
  | true => Matrix.fromRows (-M) 0

/-- Specify the controls, using only M and the ideal paths. -/
def dial : e.Control ℂ where
  speed b a i := (memoryGain M b * f.L) i a / e.n
  pen := (w.P false).val

lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)

/-- Reading a transported vector, contribution of a scan. -/
def gain (b : Bool) (Z : e.B → ℂ) (a : e.B) : e.Memory → ℂ :=
  ((e.n : ℂ) * (glCast ℂ (f.T a) • Z) w.r) • (f.dial M).speed b a

lemma sum_gain (b Z) : ∑ a, f.gain M b Z a = memoryGain M b *ᵥ Z := by
  have h := show (memoryGain M b * f.L) *ᵥ (reads w.r f.T *ᵥ Z) = memoryGain M b *ᵥ Z by
    rw [mulVec_mulVec, Matrix.mul_assoc, f.reads_ok, Matrix.mul_one]
  rw [← h]
  funext i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((e.n : ℂ) * (reads w.r f.T *ᵥ Z) a) * ((memoryGain M b * f.L) i a / e.n) =
    (memoryGain M b * f.L) i a * (reads w.r f.T *ᵥ Z) a
  have hn : (e.n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne e.n
  rw [mul_comm (e.n : ℂ), mul_assoc, mul_div_cancel₀ _ hn, mul_comm]

structure Ideal (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  move : m.move = f.move
  ctl : m.ctl = f.dial M

/-- The sweep at sector `s` will use the indicated lift and correct guesses. -/
structure Correct (m : e.Machine ℂ) (s : e.Sector) (b : Bool) (x : e.B → ℤ) : Prop where
  lift : reduce e.n x = m.position false s
  guess (a) : (s.1.guess b a).val = excess e.n (f.T a • x) w.r

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
include hi

lemma sends_out (a s z μ) :
    Sends (m.op (.step false a)) s (point z μ)
      (f.perm a s) (point (f.Tdr a • z) μ) := by
  rw [Machine.op, hi.move, Paths.move, copied_ideal]
  exact Sends.route _ _ (registerPoint ..)

lemma sends_return (a s z μ) :
    Sends (m.op (.step true a)) (f.perm a s) (point (f.Tdr a • z) μ)
      s (point z μ) := by
  have h : w.action true (f.T a)⁻¹ = (f.Tdr a)⁻¹ := by
    simp [Tdr, World.action, mul_assoc]
  rw [Machine.op, hi.move, Paths.move, copied_ideal, h]
  generalize he : (f.perm a) s = t
  rw [← (f.perm a).symm_apply_apply s, he]
  apply Sends.route
  rw [registerPoint, ← gsmul, inv_smul_smul]

variable {s : e.Sector} {b : Bool} {x : e.B → ℤ}

lemma sends_scan (hc : f.Correct m s b x) (a z μ) :
    Sends (m.op (.scan b a)) (f.perm a s) (point (f.Tdr a • z) μ)
      (f.perm a s)
      (point (f.Tdr a • z) (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  rw [Machine.op]
  apply Sends.route
  have hx : reduce e.n (f.T a • x) = m.position true (f.perm a s) := by
    rw [reduce_gsmul, hc.lift, Machine.position, Machine.position, hi.handle]
    change glCast e.Z (f.T a) • (w.handle false s.2 • s.1.u) =
      w.handle true (f.p a s.2) • s.1.u
    rw [f.transport, mul_smul]
  have hp (y : e.B → ℂ) : (w.P (!false) • y) m.r = y m.r := by
    rw [hi.r]; exact f.valid.reader y
  rw [Machine.scan_point, scan_read m b a hp hx, hi.r,
    show (f.perm a s).1 = s.1 from rfl, hc.guess, sub_self, add_zero, Tdr,
    sumPoint_action, hi.ctl]
  rfl

lemma sends_scanList (hc : f.Correct m s b x) (a z μ) :
    Sends (m.run (scanList b a)) s (point z μ)
      s (point z (μ + f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  simp only [scanList, Machine.run_cons, Machine.run_nil, mul_one]
  exact ((hi.sends_out a s z μ).then_mul (hi.sends_scan hc a z μ)).then_mul
    (hi.sends_return a s z _)

lemma sends_many (hc : f.Correct m s b x) (z μ) (l : List e.B) (hl : l.Nodup) :
    Sends (m.run (l.flatMap (scanList b))) s (point z μ)
      s (point z (μ + ∑ a ∈ l.toFinset, f.gain M b (SumPoint (w.P false) e.n z x) a)) := by
  induction l with
  | nil =>
    simp only [List.flatMap_nil, Machine.run_nil, List.toFinset_nil, Finset.sum_empty, add_zero]
    exact Sends.one _ _
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Machine.run_append, List.toFinset_cons,
      Finset.sum_insert (by simpa), add_comm (f.gain M b _ a), ← add_assoc]
    exact (ih hl).then_mul (hi.sends_scanList hc a z _)

end Ideal

/-- Encoding of a sum point at an active sector with a chosen lift. -/
def place (w : e.WorldData) (x : e.B → ℤ) (Z : e.B → ℂ) : e.B → ℂ :=
  w.P false • (Z - frac e.n x)

lemma sumPoint_place (x Z) :
    SumPoint (w.P false) e.n (place w x Z) x = Z := by simp [sumPoint_def, place]

namespace Ideal
variable {f M} {m : e.Machine ℂ} (hi : f.Ideal M m)
  {s : e.Sector} {x : e.B → ℤ}
include hi

lemma sweep {b} (hc : f.Correct m s b x) (Z μ) :
    Sends (m.run (e.sweepList b)) s (point (place w x Z) μ)
      s (point (place w x Z) (μ + memoryGain M b *ᵥ Z)) := by
  simpa only [sweepList, Finset.toList_toFinset, sumPoint_place, sum_gain] using
    hi.sends_many hc (place w x Z) μ Finset.univ.toList (Finset.nodup_toList _)

lemma write (s x Z p q) :
    Sends (m.op .write) s (point (place w x Z) (Sum.elim p q))
      s (point (place w x (Z+q)) (Sum.elim p q)) := by
  rw [Machine.op, hi.ctl]
  apply Sends.route
  rw [write_point, Sum.elim_comp_inr]
  unfold place
  rw [add_sub_right_comm, smul_add]
  rfl

omit hi in
lemma pulse_pair (w : e.WorldData) (m : e.Machine ℂ) (s : e.Sector) (x y Z) :
    let t := m.pulsePerm false s
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    let z := place w x Z
    let z' := place w (x+y) (Z+W)
    (∀ μ, Sends (m.op (.pulse false)) s (point z μ) t (point z' μ)) ∧
    (∀ μ, Sends (m.op (.pulse true)) t (point z' μ) s (point z μ)) := by
  intro t W z z'
  have hz : z' = z + m.η s.1.tag := by
    unfold z z' W place
    simp only [sumPoint_def, frac_add, smul_sub, smul_add, smul_inv_smul]
    abel
  constructor
  · intro μ
    rw [Machine.op]
    apply Sends.route
    rw [shift_point, signed_false, hz]
  · intro μ
    have hst : m.pulsePerm true t = s := m.pulsePerm_cancel _
    rw [Machine.op]
    conv => arg 4; rw [← hst]
    apply Sends.route
    rw [shift_point, signed_true, show t.1.tag = s.1.tag from rfl, hz, add_neg_cancel_right]

lemma execution {y}
    (hc : f.Correct m s false x)
    (hc' : f.Correct m (m.pulsePerm false s) true (x+y))
    (v p q) :
    let W := SumPoint (w.P false) e.n (m.η s.1.tag) y
    Sends m.full s (point (place w x (-v)) (Sum.elim p q))
      s (point (place w x q) (Sum.elim (p - M *ᵥ W) v)) := by
  intro W
  let Z := -v + q
  have hw := hi.write s x (-v) p q
  have h1 := hi.sweep hc Z (Sum.elim p q)
  have e1 : Sum.elim p q + memoryGain M false *ᵥ Z = Sum.elim (p + M *ᵥ Z) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, one_mulVec, ← Sum.elim_add_add,
      show q + -Z = v by unfold Z; abel]
  rw [e1] at h1
  obtain ⟨hp, hp'⟩ := pulse_pair w m s x y Z
  have h2 := hi.sweep hc' (Z+W) (Sum.elim (p + M *ᵥ Z) v)
  have e2 : Sum.elim (p + M *ᵥ Z) v + memoryGain M true *ᵥ (Z+W) =
      Sum.elim (p - M *ᵥ W) v := by
    rw [memoryGain, fromRows_mulVec, neg_mulVec, zero_mulVec, mulVec_add M Z W,
      ← Sum.elim_add_add, add_zero]
    exact congrArg (fun u => Sum.elim u v) (by abel)
  rw [e2] at h2
  have hw' := hi.write s x Z (p - M *ᵥ W) v
  rw [show Z + v = q by unfold Z; abel] at hw'
  simp only [Machine.full, recipe, Machine.run_append, Machine.run_cons,
    Machine.run_nil, mul_one, mul_assoc]
  exact ((((hw.then_mul h1).then_mul (hp _)).then_mul h2).then_mul (hp' _)).then_mul hw'

end Ideal
end Paths

/-- Idle channels in the Compiler's interpolation witness. -/
abbrev Idle (e : Layout) := (e.B → e.Z) × e.Clock × e.J

abbrev Aux (e : Layout) := e.Idle × e.Guess

def form (tag : e.SampleIdx) (q : e.Aux) : e.Sector :=
  (⟨tag, q.1.1, q.1.2.1, q.2⟩, q.1.2.2)

def idle (s : e.Sector) : e.Idle := (s.1.u, s.1.S, s.2)

def aux (s : e.Sector) : e.Aux := (idle s, s.1.guess)

def sectorEquiv (e : Layout) : e.Sector ≃ e.SampleIdx × e.Aux where
  toFun s := (s.1.tag, aux s)
  invFun p := form p.1 p.2

@[simp] lemma form_tag (t : e.SampleIdx) (q) : (form t q).1.tag = t := rfl
@[simp] lemma aux_form (t : e.SampleIdx) (q) : aux (form t q) = q := rfl
@[simp] lemma form_aux (s : e.Sector) : form s.1.tag (aux s) = s := rfl

lemma sum_sector {X : Type} [AddCommMonoid X] (f : e.Sector → X) :
    ∑ s, f s = ∑ t : e.SampleIdx, ∑ q : e.Aux, f (form t q) := by
  rw [← Equiv.sum_comp e.sectorEquiv.symm f, Fintype.sum_prod_type]
  rfl

namespace Paths

/-- Lift for an endpoint position. -/
def posLift (w : e.WorldData) (i : e.Idle) : e.B → ℤ :=
  vals (w.handle false i.2.2 • i.1)

/-- The list of guesses that will work in both sweeps from the given sector. -/
def guesses {w : e.WorldData} (f : Paths w) (i : e.Idle) (y : e.B → ℤ)
    (hy : VecSmall e.s (frac e.n y)) :
    {g : e.Guess // ∀ b a, (g b a).val =
      excess e.n (f.T a • (if b then posLift w i + y else posLift w i)) w.r} := by
  let u (b : Bool) := if b then posLift w i + y else posLift w i
  suffices h : ∀ b a, ‖excess e.n (f.T a • u b) w.r‖ ≤ exp (5 * e.s) from
    ⟨fun b a => mkCarry e (h b a), fun _ _ => rfl⟩
  have hs := e.one_le_s
  intro b a
  have hp : VecSmall 0 (frac e.n (posLift w i)) := vals_bound _
  have hu : VecSmall ((e.s : ℝ) + 1) (frac e.n (u b)) := by
    cases b
    · exact hp.mono (by positivity)
    · unfold u; rw [ite_eq_left rfl, frac_add]
      exact (hp.add hy).mono (by rw [max_eq_right (by positivity : (0:ℝ) ≤ e.s)])
  have hv : VecSmall (4*e.s) (frac e.n (f.T a • u b)) := by
    rw [frac_gsmul]
    exact (hu.gsmul (f.bound_T a).complex).mono (by linarith [e.log_cardB])
  exact (excess_bound hv).mono (by rw [← max_add_add_right]; apply max_le <;> linarith) w.r

def output (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨(w.P false)⁻¹, frac e.n (posLift w (idle s))⟩

def encoder (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨-w.P false, -(w.P false • frac e.n (posLift w (idle s)))⟩

lemma act_output (w : e.WorldData) (s Z) :
    ((output w).aff s).act (place w (posLift w (idle s)) Z) = Z :=
  sumPoint_place (w := w) _ _

lemma act_encoder (w : e.WorldData) (s v) :
    ((encoder w).aff s).act v = place w (posLift w (idle s)) (-v) := by
  simp only [encoder, place, smul_sub, smul_neg, AGL.act, Units.val_neg, neg_mulVec]
  rfl

lemma output_tame {w : e.WorldData} (hw : w.Valid) : (output w).Tame (5 * e.s) := by
  have h := (hw.P_bound false).inv
  have hs := e.one_le_s
  constructor
  · exact fun _ => h.mono (by linarith)
  · exact fun _ => (vals_bound _).mono (by positivity)
  · intro s; rw [AGL.offset_inv]
    exact ((vals_bound _).gsmul h.inv).neg.mono (by linarith [e.log_cardB])

lemma encoder_tame {w : e.WorldData} (hw : w.Valid) : (encoder w).Tame (5 * e.s) := by
  have h := hw.P_bound false
  have hs := e.one_le_s
  have hn : GLBound e.s (-w.P false) := by
    constructor
    · exact h.mat.neg
    · rw [inv_neg]
      exact h.inv.mat.neg
  have hv (s : e.Sector) : VecSmall (2 * e.s) ((encoder w).aff s).offset :=
    ((vals_bound _).gsmul h).neg.mono (by linarith [e.log_cardB])
  constructor
  · exact fun _ => hn.mono (by linarith)
  · exact fun s => (hv s).mono (by linarith)
  · intro s; rw [AGL.offset_inv]
    exact ((hv s).gsmul hn.inv).neg.mono (by linarith [e.log_cardB])

variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)

def pick (l : Lifts m e.s) : (e.Idle × e.SampleIdx) ↪ e.Sector where
  toFun u := form u.2 (u.1, (f.guesses u.1 (l.x u.2) (l.bounded u.2)).val)
  inj' _ _ h := Prod.ext (congrArg idle h) (congrArg (fun s : e.Sector => s.1.tag) h)

lemma pick_tag (l : Lifts m e.s) (i t) : (f.pick l (i,t)).1.tag = t := rfl

variable {f} {M : Matrix e.B e.B ℂ}

lemma Ideal.sends (hi : f.Ideal M m) (l : Lifts m e.s) (i t v p q) :
    let s := f.pick l (i,t)
    Sends (twist (output w) (encoder w)⁻¹ m.full)
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  let x := posLift w i
  have hx : reduce e.n x = m.position false s := by
    rw [Machine.position, hi.handle]
    exact reduce_vals _
  have hg := (f.guesses i (l.x t) (l.bounded t)).property
  have hc : f.Correct m s false x := ⟨hx, hg false⟩
  have hc' : f.Correct m (m.pulsePerm false s) true (x + l.x t) := by
    refine ⟨?_, hg true⟩
    rw [Machine.position_pulsePerm, reduce_add, hx, l.lifts]
    rfl
  have he := sends_gauge (encoder w) s v (Sum.elim p q)
  rw [act_encoder] at he
  have ho := sends_gauge (output w) s (place w (posLift w (idle s)) q)
    (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)
  rw [act_output] at ho
  rw [twist, inv_inv, mul_assoc]
  exact (he.then_mul (hi.execution hc hc' v p q)).then_mul ho

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

def mask (T : Finset e.SampleIdx) : e.FullMat ℂ :=
  diagonal (fun i => if i.1.1.tag ∈ T then 1 else 0)

lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]

lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]

lemma mask_bound (T : Finset e.SampleIdx) : MatSmall 0 (mask T) := by
  apply MatSmall.diagonal; intro i
  split <;> simp

lemma blk_mask (T : Finset e.SampleIdx) (A : e.FullMat ℂ) (i j) :
    blk (A * mask T) i j = if j.1.tag ∈ T then blk A i j else 0 := by
  ext
  rw [blk_apply, mul_mask]
  split <;> rfl

lemma Paths.Ideal.sends_mask {w : e.WorldData} {f : Paths w} {M m}
    (hi : f.Ideal M m) (l : Lifts m e.s) {T : Finset e.SampleIdx} (i) {t} (ht : t ∈ T) (v p q) :
    let s := f.pick l (i,t)
    Sends (twist (Paths.output w) (Paths.encoder w)⁻¹ (m.full * mask T))
      s (point v (Sum.elim p q))
      s (point q (Sum.elim (p - M *ᵥ l.point (w.P false) t) v)) := by
  intro s
  rw [Sends.iff_blk]
  intro j
  have h := Sends.iff_blk.mp (hi.sends l i t v p q) j
  have hb (A) : blk (twist (Paths.output w) (Paths.encoder w)⁻¹ A) j s =
      reg ((Paths.output w).aff j) * blk A j s * reg ((Paths.encoder w)⁻¹.aff s)⁻¹ :=
    blk_twist (Paths.output w) (Paths.encoder w)⁻¹ A j s
  rw [hb, blk_mask, ite_eq_left (show s.1.tag ∈ T from ht), ← hb]
  exact h

section Mixer
open scoped Kronecker

def sampleMatrix (L : Matrix e.SampleIdx e.SampleIdx ℂ) :
    Matrix e.Sector e.Sector ℂ :=
  Matrix.of fun i j => if aux i = aux j then L i.1.tag j.1.tag else 0

def mixer (L : Matrix e.SampleIdx e.SampleIdx ℂ) : e.FullMat ℂ :=
  sampleMatrix L ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx ℂ)

lemma mixer_bound {r} {L : Matrix e.SampleIdx e.SampleIdx ℂ}
    (h : MatSmall r L) : MatSmall r (mixer L) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp only [mixer, sampleMatrix, kroneckerMap_apply, of_apply, Matrix.one_apply]
  split
  · split
    · rw [mul_one]; exact h ..
    · simpa using (Real.exp_pos r).le
  · simpa using (Real.exp_pos r).le

variable (L R : Matrix e.SampleIdx e.SampleIdx ℂ) (A : e.FullMat ℂ)

lemma mixer_left (i j u v) :
    blk (mixer L * A) (form i u) (form j v) =
      ∑ k, L i k • blk A (form k u) (form j v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single u]
  · simp
  · intro q h
    simp [Ne.symm h]

lemma mixer_right (i j u v) :
    blk (A * mixer R) (form i u) (form j v) =
      ∑ k, R k j • blk A (form i u) (form k v) := by
  rw [blk_mul, sum_sector]
  simp only [mixer, blk_kronecker, sampleMatrix]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_eq_single v]
  · simp
  · intro q h
    simp [h]

end Mixer

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Resample
section

/-!
# Cartesian resampling as a restriction

The diagonal family evaluating polynomials at grid points. Lagrange
interpolation gives a simultaneous two-sided restriction from one such
family to another, when the source grid has room for the target
interpolation degrees plus the input degree (per axis).

Used in amplifying the grid signal despite low-rank errors: left and right
multiplication does not inflate rank. The norm cost can be large, but
logarithmically it depends only linearly on bit-separation of nodes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix Grid MatrixApprox MvPolynomial

variable {B : Type} [Fintype B]
variable {D d : ℕ} {h : ℝ}
variable {x : B → Fin D → ℂ} {y : B → Fin d → ℂ}

/-- Reconstruct from `x` and sample on `y`. -/
private def kernel (x : B → Fin D → ℂ) (y : B → Fin d → ℂ) :
    Matrix (B → Fin d) (B → Fin D) ℂ :=
  .of fun i j => eval (fun b => y b (i b)) (mvL x j)

private lemma equation [DecidableEq B]
    (hx : ∀ b, Function.Injective (x b)) (hy : ∀ b, Function.Injective (y b))
    (f : MvPolynomial B ℂ) (hf : f.totalDegree + d ≤ D) (i j : B → Fin d) :
    ∑ t : B → Fin D, kernel x y i t * eval (fun b => x b (t b)) f * kernel y x t j
      = if i = j then eval (fun b => y b (i b)) f else 0 := by
  have deg (b : B) : degreeOf b (f * mvL y j) < Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    apply (degreeOf_mul_le ..).trans_lt
    refine lt_of_lt_of_le ?_ hf
    apply add_lt_add_of_le_of_lt (degreeOf_le_totalDegree ..)
    simpa only [Fintype.card_fin] using degreeOf_mvL y j b
  have H := eval_mvL_interp hx deg (fun b => y b (i b))
  simp only [map_mul, eval_mvL_grid _ hy, mul_ite, mul_one, mul_zero] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro t _
  simp only [kernel, of_apply]
  ac_rfl

private lemma kernel_small {A : ℕ} (ha : 2 ≤ A) (hb : Fintype.card B ≤ A)
    (hh : 1 ≤ h) (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) (hD : D ≤ A) :
    MatSmall ((A : ℝ)^6 * h) (kernel x y) := by
  have hn : 0 ≤ h := zero_le_one.trans hh
  intro i j
  refine (norm_eval_mvL hx hn (fun b => (hy b).norm_le (i b)) j).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin]
  calc
    _ ≤ A * ((A:ℝ) * (4*h) + (A:ℝ)*h) := by
      gcongr
      · linarith only [hh]
      · omega
    _ = (A:ℝ)^2 * 5 * h := by ring
    _ ≤ (A:ℝ)^2 * (A:ℝ)^4 * h := by
      have : (5:ℝ) ≤ (A:ℝ)^4 := (show (5:ℝ) ≤ 2^4 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast ha) _)
      gcongr
    _ = _ := by ring

/-- Simultaneous two-sided restriction transforming grid `x` evaluations
to grid `y` evaluations for all inputs up to half degree. -/
theorem resample [DecidableEq B]
    (hD : 2 ≤ D) (hb : Fintype.card B ≤ D) (hh : 1 ≤ h) (hd : d + d ≤ D)
    (hx : ∀ b, Tame h (x b)) (hy : ∀ b, Tame h (y b)) :
    ∃ (L : Matrix (B → Fin d) (B → Fin D) ℂ) (R : Matrix (B → Fin D) (B → Fin d) ℂ),
      MatSmall ((D : ℝ)^6 * h) L ∧ MatSmall ((D : ℝ)^6 * h) R ∧
      ∀ f : MvPolynomial B ℂ, f.totalDegree ≤ D / 2 → ∀ i j,
        ∑ t : B → Fin D, L i t * eval (fun b => x b (t b)) f * R t j
          = if i = j then eval (fun b => y b (i b)) f else 0 := by
  refine ⟨_, _, kernel_small hD hb hh hx hy le_rfl,
    kernel_small hD hb hh hy hx (by omega), fun f hf =>
    equation (fun b => (hx b).injective) (fun b => (hy b).injective) f (by omega)⟩

end OAI.NumberTheory.Transcendence.Mobile

end
end

-- OAI.NumberTheory.Transcendence.Mobile.Polynomial
section

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

abbrev Coeff (e : Layout) := MvPolynomial e.B ℂ
abbrev PBlock (e : Layout) := Matrix e.MonIdx e.MonIdx e.Coeff

/-- A block of degree factor ≤ `k`. -/
structure BlockDeg (k : ℕ) (A : e.PBlock) : Prop where
  triangular : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree
  row : ∀ m n, (A m n).totalDegree ≤ m.val.degree * k

namespace BlockDeg
variable {A B : e.PBlock} {k l : ℕ}

lemma zero : BlockDeg k (0 : e.PBlock) where
  triangular := by simp
  row := by simp

lemma add (ha : BlockDeg k A) (hb : BlockDeg k B) : BlockDeg k (A+B) where
  triangular m n h := by
    by_cases h' : A m n = 0
    · exact hb.triangular m n (by simpa [h'] using h)
    · exact ha.triangular m n h'
  row m n := (MvPolynomial.totalDegree_add ..).trans (max_le (ha.row m n) (hb.row m n))

lemma sum {I : Type} [Fintype I] {A : I → e.PBlock} (h : ∀ i, BlockDeg k (A i)) :
    BlockDeg k (∑ i, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mul (ha : BlockDeg k A) (hb : BlockDeg l B) : BlockDeg (k+l) (A*B) where
  triangular m n h := by
    rw [Matrix.mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hb.triangular _ _ (right_ne_zero_of_mul hi)).trans
      (ha.triangular _ _ (left_ne_zero_of_mul hi))
  row m n := by
    rw [Matrix.mul_apply, Nat.mul_add]
    apply (MvPolynomial.totalDegree_finsetSum ..).trans
    apply Finset.sup_le; intro i _
    by_cases h : A m i = 0
    · simp [h]
    · exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add (ha.row ..)
        ((hb.row ..).trans (Nat.mul_le_mul_right l (ha.triangular _ _ h))))

lemma base (A : Matrix e.MonIdx e.MonIdx ℂ)
    (h : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree) :
    BlockDeg k (A.map C) where
  triangular m n h' := h m n (by intro he; simp [he] at h')
  row := by simp

lemma shift {z : e.B → e.Coeff} (hz : ∀ i, (z i).totalDegree ≤ k) :
    BlockDeg k (shiftMat z) where
  triangular _ _ h := degree_le_of_affMat h
  row m n := by
    rw [shiftMat, affMat]
    apply totalDegree_subMat_le
    intro i
    apply coeff_affine_prop (fun f => totalDegree f ≤ k) (by simp)
    · intro j
      rw [Matrix.one_apply]
      split <;> simp
    · cases i <;> simp [hz]

end BlockDeg

/-- Polynomial model for a shift by a signed linear function plus constant. -/
def shiftPoly (A : Matrix e.B e.B ℂ) (b : Bool) (c : e.B → ℂ) : e.PBlock :=
  shiftMat (affine (signed b A) c)

lemma shiftPoly_deg (A : Matrix e.B e.B ℂ) (b c) :
    BlockDeg 1 (shiftPoly A b c) :=
  BlockDeg.shift (totalDegree_affine_le _ _)

lemma eval_shiftPoly (A : Matrix e.B e.B ℂ) (b c) (x : e.B → ℂ) :
    (shiftPoly A b c).map (eval x) = shiftMat (signed b (A *ᵥ x) + c) := by
  rw [shiftPoly, map_shiftMat]
  congr 1
  funext i
  rw [Function.comp_apply, eval_affine]
  cases b <;> simp [neg_mulVec]

/-! ## Flat block expansion -/

lemma eval_const {I J : Type} (A : Matrix I J ℂ) (x : e.B → ℂ) :
    (A.map C).map (eval x) = A := by ext; simp

lemma expands_of_colored {S B U V : Type} {W : S → B → ℂ}
    {K : Kernel B V U} {A : Matrix (S × V) (S × U) ℂ}
    (h : ∀ i j, blk A i j ≠ 0 → W i = W j ∧
      ∃ (t : K.Tag) (c : ℂ), blk A i j = c • (K.ker t).map (eval (W j))) :
    Expands W K A := by
  classical
  have he (i j : S) : ∃ f : K.Tag → ℂ, (∀ t, f t ≠ 0 → W i = W j) ∧
      ∀ v u, blk A i j v u = ∑ t, f t * eval (W i) (K.ker t v u) := by
    by_cases hz : blk A i j = 0
    · exact ⟨fun _ => 0, by simp, by simp [hz]⟩
    obtain ⟨hw, t, c, hb⟩ := h i j hz
    exact ⟨fun x => if t = x then c else 0, fun _ _ => hw, by simp [hb, ite_mul, hw]⟩
  choose f hf heq using he
  exact ⟨fun t => Matrix.of (fun i j => f i j t), fun t i j => hf i j t, heq⟩

lemma flat_poly (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (a) :
    ∃ Q : e.PBlock, (∀ i j, (Q i j).totalDegree ≤ e.deg) ∧
      ∀ W, Q.map (eval W) = flatBlock m P t W a := by
  cases a
  case pulse b =>
    refine ⟨shiftPoly (glCast ℂ t.frame)⁻¹.val b (fun i => t.carry i), ?_, ?_⟩
    · intro i j
      exact ((shiftPoly_deg ..).row i j).trans (by simpa using i.le)
    · intro W
      rw [eval_shiftPoly, flatBlock, Tile.addend, smul_signed, gsmul]
  all_goals
    simp only [flatBlock]
    refine ⟨Matrix.map _ C, ?_, fun W => eval_const _ W⟩
    simp

namespace Net
variable {w : e.WorldData} {R : ℝ} (f : Net w R) {m : e.Machine ℂ}

lemma opcode_expands (l : Lifts m R) (hm : f.Local m) (a) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg e.deg ∧
      K.size = Fintype.card (e.Tile (7 * R)) ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K (worn f.flat m.op a) := by
  choose Q hq he using fun t : e.Tile (7 * R) => flat_poly m (w.P false) t a
  refine ⟨⟨_, Q⟩, hq, rfl, expands_of_colored ?_⟩
  intro i j h
  obtain ⟨hw, t, c, hb⟩ := f.flat_colored l hm a i j h
  rw [← he] at hb
  exact ⟨congrArg _ hw, t, c, hb⟩

lemma flat_expands (l : Lifts m R) (hm : f.Local m) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg (e.recipe.length * e.deg) ∧
      K.size = (Fintype.card (e.Tile (7 * R))) ^ e.recipe.length ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K
        (twist (f.flat false) (f.flat false) m.full) := by
  rw [twist_full]
  generalize e.recipe = li
  induction li with
  | nil =>
    simp only [List.length_nil, zero_mul, pow_zero, List.map_nil, List.prod_nil]
    exact ⟨Kernel.constant _ 1, Kernel.constant_lowDeg _ _, Kernel.size_constant .., Expands.one⟩
  | cons a li ih =>
    obtain ⟨K, dk, sk, hk⟩ := f.opcode_expands l hm a
    obtain ⟨L, dl, sl, hl⟩ := ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ e.deg]
    exact ⟨_, dk.mul dl, by rw [Kernel.size_mul, sk, sl, pow_succ'], hk.mul hl⟩

end Net

/-! ## Zero-label family and slicing by sample -/

abbrev Points (e : Layout) := e.SampleIdx → e.B → ℂ

/-- Run a machine with zero labels, de Rham samples a linear image of point samples. -/
def Machine.playfield (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ) (W : e.Points) :
    e.Machine ℂ :=
  { m with tagLabel := 0
           η := fun i => N *ᵥ W i }

def Slices (k : ℕ) (A : e.Points → e.FullMat ℂ) : Prop :=
  ∀ u v : e.Aux, ∃ Q : e.PBlock,
    BlockDeg k Q ∧
    ∀ W i j, blk (A W) (form i u) (form j v) =
      if i = j then Q.map (eval (W j)) else 0

lemma Slices.mul {k l} {A B : e.Points → e.FullMat ℂ}
    (hA : Slices k A) (hB : Slices l B) : Slices (k+l) (fun W => A W * B W) := by
  intro u v
  choose P dp hp using fun w => hA u w
  choose Q dq hq using fun w => hB w v
  refine ⟨∑ w, P w * Q w, BlockDeg.sum (fun w => (dp w).mul (dq w)), ?_⟩
  intro W i j
  rw [blk_mul, sum_sector, Finset.sum_comm]
  simp only [hp, hq, hMul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split
  · simp only [← RingHom.mapMatrix_apply, map_sum, map_mul]
  · simp

/-- Criterion with support given by a predicate on auxiliaries. -/
lemma slices_of {k} {A : e.Points → e.FullMat ℂ}
    (h : ∀ u v : e.Aux, ∃ (p : Prop) (_ : Decidable p) (Q : e.PBlock),
      BlockDeg k Q ∧
      ∀ W i j, blk (A W) (form i u) (form j v) =
        if i = j ∧ p then Q.map (eval (W j)) else 0) :
    Slices k A := by
  intro u v
  obtain ⟨p, _, Q, dq, hq⟩ := h u v
  by_cases hp : p
  · exact ⟨Q, dq, by simp [hq, hp]⟩
  · exact ⟨0, BlockDeg.zero, by simp [hq, hp]⟩

lemma form_eq_iff (i j : e.SampleIdx) (u v) :
    form i u = form j v ↔ i = j ∧ u = v :=
  (e.sectorEquiv.symm.injective.eq_iff (a := (i,u)) (b := (j,v))).trans (by simp)

lemma slices_one : Slices 0 (fun _ : e.Points => 1) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, Matrix.map 1 C, BlockDeg.base 1 ?_, ?_⟩
  · intro i j h
    have : i = j := by by_contra he; simp [he] at h
    subst i; exact le_rfl
  · intro W i j
    simp only [blk_one, form_eq_iff, eval_const]

instance k_pos : NeZero e.k := by
  have : (0:ℝ) < e.k := (Real.exp_pos _).trans_le e.valid.k_ge
  exact ⟨by exact_mod_cast this.ne'⟩

instance deg_pos : NeZero (e.D e.B) := by
  constructor
  have hb := e.valid.b_pos
  have hk := NeZero.pos e.k
  unfold Config.D
  positivity

namespace Machine
variable (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ)

lemma slices_write : Slices 0 (fun W => (m.playfield N W).op .write) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (writeMat m.ctl.pen).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl

lemma slices_scan (b a) : Slices 0 (fun W => (m.playfield N W).op (.scan b a)) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (m.scanMat b a (form (fun _ => 0) v)).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl

lemma slices_pulse (b) : Slices 1 (fun W => (m.playfield N W).op (.pulse b)) := by
  apply slices_of
  intro u v
  let v' := aux ((m.playfield N 0).pulsePerm b (form (fun _ => 0) v))
  refine ⟨u = v', inferInstance, shiftPoly N b 0, shiftPoly_deg N b 0, ?_⟩
  intro W i j
  have e' : (m.playfield N W).pulsePerm b (form j v) = form j v' := rfl
  simp only [op, blk_routed, e', form_eq_iff, eval_shiftPoly, add_zero]
  rfl

variable {m} {w : e.WorldData} {R : ℝ} {f : Net w R}
    (h : m.move = f.move)
include h

lemma slices_step (s a) : Slices 0 (fun W => (m.playfield N W).op (.step s a)) := by
  apply slices_of
  intro u v
  let t : e.SampleIdx := fun _ => 0
  let P := blk (m.move s a) (form t u).2 (form t v).2
  refine ⟨(form t u).1 = (form t v).1, inferInstance, P.map C, BlockDeg.base _ ?_, ?_⟩
  · intro i j hp
    unfold P at hp
    rw [h, Net.blk_move, Matrix.smul_apply, smul_eq_mul] at hp
    exact degree_le_of_affMat (right_ne_zero_of_mul hp)
  · intro W i j
    have e' : (form i u).1 = (form j v).1 ↔ i = j ∧ (form t u).1 = (form t v).1 := by
      simp [form]
    simp only [op, blk_copied, e', eval_const]
    rfl

lemma slices_sweep (b) : Slices 0 (fun W => (m.playfield N W).run (e.sweepList b)) := by
  unfold sweepList
  generalize (Finset.univ : Finset e.B).toList = li
  induction li with
  | nil => exact slices_one
  | cons a li ih =>
    exact (slices_step N h true a).mul
      ((slices_scan m N b a).mul ((slices_step N h false a).mul ih))

lemma slices : Slices 2 (fun W => (m.playfield N W).full) := by
  simp only [full, recipe, run_append, run_cons, run_nil, mul_one]
  exact (((((slices_write m N).mul (slices_pulse m N true)).mul
    (slices_sweep N h true)).mul (slices_pulse m N false)).mul
    (slices_sweep N h false)).mul (slices_write m N)

end Machine

/-! ## Resampling the clean slices -/

open MatrixApprox

/-- Smaller degree, also the number of useful grid points per axis. -/
def edge (e : Layout) : ℕ := 20 * Fintype.card e.B * e.k

lemma deg_eq (e : Layout) : e.deg = 10 * e.edge := by unfold deg Config.D edge; ring

abbrev SubSamples (e : Layout) := e.B → Fin e.edge

def front1 (e : Layout) : Fin e.edge ↪ Fin e.deg :=
  Fin.castLEEmb (by rw [e.deg_eq]; omega)

def front (e : Layout) : e.SubSamples ↪ e.SampleIdx where
  toFun i := e.front1 ∘ i
  inj' _ _ h := funext (fun _ => e.front1.injective (congrFun h _))

def keep (e : Layout) : Finset e.SampleIdx := Finset.univ.map e.front

lemma front_kept (e : Layout) (i) : e.front i ∈ e.keep := by
  simp [keep]

/-- Grid points at log-scale `h`. -/
def Lattice (h : ℝ) (W : e.Points) : Prop :=
  ∃ z : e.B → Fin e.deg → ℂ, (∀ b, Grid.Tame h (z b)) ∧ W = fun i b => z b (i b)

namespace Lattice
variable {W : e.Points} {h : ℝ}

lemma mono (hw : Lattice h W) {r} (hr : h ≤ r) : Lattice r W := by
  obtain ⟨z, hz, he⟩ := hw
  exact ⟨z, fun b => (hz b).mono hr, he⟩

lemma bound (hw : Lattice h W) (i) : VecSmall h (W i) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact fun b => (hz b).norm_le _

lemma exists_standard (e : Layout) : ∃ W : e.Points, Lattice e.deg W :=
  ⟨_, (show Lattice _ (fun i b => ((i b).val : ℂ)) from
    ⟨_, fun _ => Grid.tame_natCast _, rfl⟩)⟩

lemma small_grid (hw : Lattice h W) :
    ∃ z : e.B → Fin e.edge → ℂ,
      (∀ b, Grid.Tame h (z b)) ∧ ∀ i, W (e.front i) = fun b => z b (i b) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨fun b => z b ∘ e.front1, fun b =>
    ⟨(hz b).nonneg, fun _ => (hz b).norm_le _,
      fun _ _ ne => (hz b).sep _ _ (e.front1.injective.ne ne)⟩, fun _ => rfl⟩

lemma solves (hw : Lattice h W) {d} (hd : d < e.edge) :
    Compiler.Samples.Resolves d (Fintype.card e.B * (((d:ℝ)+1) * (2*h+3))) (W ∘ e.front) := by
  obtain ⟨z, hz, he⟩ := hw.small_grid
  rw [Function.comp_def]
  simp_rw [he]
  exact Compiler.Samples.resolves_grid hz (by simpa)

lemma resampling {Y : e.Points} (hw : Lattice h W) (hy : Lattice h Y) (hh : 1 ≤ h) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      ∀ f : e.Coeff, f.totalDegree ≤ e.deg / 2 → ∀ i j,
        ∑ t, L i t * eval (W t) f * R t j =
          if j ∈ e.keep ∧ i = j then eval (Y i) f else 0 := by
  have hl : 20 * Fintype.card e.B ≤ e.edge :=
    Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hs := e.valid.b_pos
  have hd := e.deg_eq
  obtain ⟨z, hz, he⟩ := hw
  obtain ⟨y, hy, he'⟩ := hy.small_grid
  obtain ⟨A, B, ha, hb, hab⟩ := Mobile.resample (by omega) (by omega) hh (by omega) hz hy
  let L : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun i t => Function.extend e.front (fun j => A j t) (fun _ => 0) i
  let R : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun t i => Function.extend e.front (B t) (fun _ => 0) i
  have ba i t : L (e.front i) t = A i t :=
    e.front.injective.extend_apply (fun j => A j t) (fun _ => 0) i
  have bb i t : R t (e.front i) = B t i :=
    e.front.injective.extend_apply (B t) (fun _ => 0) i
  have za i (hi : ¬∃ j, e.front j = i) t : L i t = 0 :=
    Function.extend_apply' (fun j => A j t) (fun _ => 0) i hi
  have zb i (hi : ¬∃ j, e.front j = i) t : R t i = 0 :=
    Function.extend_apply' (B t) (fun _ => 0) i hi
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro i t
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [ba]; exact ha i t
    · rw [za i hi, norm_zero]; positivity
  · intro t i
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [bb]; exact hb t i
    · rw [zb i hi, norm_zero]; positivity
  · intro f hf i j
    by_cases hj : ∃ a, e.front a = j
    · obtain ⟨j, rfl⟩ := hj
      by_cases hi : ∃ a, e.front a = i
      · obtain ⟨i, rfl⟩ := hi
        simp [ba, bb, he, he', front_kept, hab f hf]
      · have : i ≠ e.front j := fun h => hi ⟨j,h.symm⟩
        simp [za i hi, this]
    · have : j ∉ e.keep := by simp [keep]; exact fun a ha => hj ⟨a,ha⟩
      simp [zb j hj, this]

end Lattice

/-- Equality in the output rows of interest. -/
def LowRows (A B : e.FullMat ℂ) : Prop :=
  ∀ i j m n, m.val.degree ≤ 2 * e.edge → blk A i j m n = blk B i j m n

lemma Slices.mix {A : e.Points → e.FullMat ℂ} (ha : Slices 2 A)
    {W Y : e.Points} {h : ℝ} (hh : 1 ≤ h)
    (hw : Lattice h W) (hy : Lattice h Y) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      LowRows (mixer L * A W * mixer R) (A Y * mask e.keep) := by
  obtain ⟨L, R, hl, hr, he⟩ := hw.resampling hy hh
  refine ⟨L, R, hl, hr, ?_⟩
  suffices ∀ i j u v (m n : e.MonIdx), m.val.degree ≤ 2 * e.edge →
      blk (mixer L * A W * mixer R) (form i u) (form j v) m n =
      blk (A Y * mask e.keep) (form i u) (form j v) m n from
    fun s t => this s.1.tag t.1.tag (aux s) (aux t)
  intro i j u v m n hm
  obtain ⟨Q, dq, hq⟩ := ha u v
  rw [mixer_right, blk_mask]
  simp only [form_tag, mixer_left, hq, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (R _ _)]
  rw [he (Q m n) ((dq.row m n).trans (by have := e.deg_eq; omega))]
  by_cases h : j ∈ e.keep
  · by_cases hij : i = j <;> simp [h, hij]
  · simp [h]

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Endpoint
section

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

abbrev Y (d) := Mon e.B d
abbrev M (d) := Mon e.Memory d
abbrev State (d) := e.Sector × e.Y d
abbrev Port (d) := e.Y d × e.M d
abbrev Band (d) := e.Sector × e.Port d

lemma edge2_le : e.edge + e.edge ≤ e.deg := by rw [e.deg_eq]; omega

variable (R : Type) [CommRing R]

def head : Matrix e.MonIdx (e.Port e.deg) R :=
  select R Rect.split

def tail : Matrix (e.Port e.edge) e.MonIdx R :=
  select R (fuse e.edge2_le)

def entry : Matrix e.Full (e.Band e.deg) R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.head R

def exit : Matrix (e.Band e.edge) e.Full R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.tail R

def beginIdx : e.Full ↪ e.Band e.deg :=
  (Function.Embedding.refl _).prodMap Rect.split

def endIdx : e.Band e.edge ↪ e.Full :=
  (Function.Embedding.refl _).prodMap (fuse e.edge2_le)

lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩

variable {e R}

def rectified (A : e.FullMat R) : Matrix (e.Band e.edge) (e.Band e.deg) R :=
  e.exit R * A * e.entry R

def formatted (A : e.FullMat R) : Gate e.ports R :=
  layout (rectified A)ᵀ

lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl

lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le

lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)

lemma LowRows.formatted {A B : e.FullMat ℂ} (h : LowRows A B) :
    formatted A = formatted B := by
  suffices e.exit ℂ * A = e.exit ℂ * B by simp [Layout.formatted, rectified, this]
  ext ⟨i,u,v⟩ ⟨j,n⟩
  rw [exit_select, select_mul_apply, select_mul_apply]
  exact h i j (fuse _ (u,v)) n (by rw [degree_fuse, two_mul]; exact add_le_add u.le v.le)

lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x

lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x

lemma reads_rectified {A : e.FullMat ℂ} {s w}
    (h : ∀ v x t, Sends A s (point v (Sum.elim x t)) s (point t (Sum.elim (x - w) v))) :
    Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val s w := by
  intro v x t
  have h₀ : Sends (e.entry ℂ) s (ev _ _ v (Sum.elim x t)) s (point v (Sum.elim x t)) := by
    rw [entry, kron_as_routed]
    exact Sends.route _ _ (head_ev _ _)
  have h₁ : Sends (e.exit ℂ) s (point t (Sum.elim (x - w) v)) s
      (ev _ _ t (Sum.elim (x - w) v)) := by
    rw [exit, kron_as_routed]
    exact Sends.route _ _ (tail_point _ _)
  exact h₀.then_mul ((h v x t).then_mul h₁)

lemma expands_rectified {W : e.Sector → e.B → ℂ} {A : e.FullMat ℂ} {κ d}
    (h : Expands W κ A) (hd : κ.LowDeg d) :
    ∃ κ', Expands W κ' (rectified A)ᵀ ∧ κ'.LowDeg d ∧ κ'.size = κ.size := by
  have hw (i j : e.Sector) (hn : (1 : Matrix _ _ ℂ) i j ≠ 0) : W i = W j := by
    simp [Matrix.one_apply] at hn
    exact congrArg W hn
  refine ⟨_, (((Expands.kron _ _ hw).mul h).mul (Expands.kron _ _ hw)).transpose,
    (((Kernel.constant_lowDeg _ _).mul hd).mul (Kernel.constant_lowDeg _ _)).transpose.mono
      (by simp), by simp⟩

/-! ## Endpoint transformations -/

/-- Acts as identity on rectangular memory coordinates. -/
def Vertical {d} (X : Matrix (e.Band d) (e.Band d) R) : Prop :=
  ∃ L, layout X = L ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

/-- Descends to both rectangular degrees by actions trivial on memory. -/
def Slides (X : e.FullMat R) : Prop :=
  (∃ H, Vertical H ∧ X * e.entry R = e.entry R * H) ∧
  (∃ T, Vertical T ∧ e.exit R * X = T * e.exit R)

lemma slides_sector (X : Matrix e.Sector e.Sector R) :
    Slides (X ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx R)) := by
  constructor <;>
    refine ⟨_, ⟨_, MumfordTate.L.layout_tensor_one X⟩, ?_⟩
  · simp [entry, ← mul_kronecker_mul]
  · simp [exit, ← mul_kronecker_mul]

def regPort (d) (f : AGL e.B R) : Matrix (e.Port d) (e.Port d) R :=
  (AGL.sym d f).val ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _

lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]

lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl

/-! ## Defeat predicate -/

def setup (e : Layout) : Setup where
  B := e.B
  H := e.B
  I := e.Idle
  k := e.k
  Λ := (e.s : ℝ) ^ 3
  L := (e.k : ℝ) ^ 10 * e.ℓ

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

def Down (G : Strategy e.setup) (t r : ℝ) (A : e.FullMat K) : Prop :=
  G.toGame.lost t r (formatted A)

lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr

lemma Down.rank_add_move (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.rank_add_move h (formatted_rank hx) hr

lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq]
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ

lemma Down.wear (h : Down G t r A) (g g') : Down G t r (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _)

lemma Down.unwear {g g'} (h : Down G t r (twist g g' A)) : Down G t r A := by
  simpa only [twist_cancel] using h.wear g⁻¹ g'⁻¹

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

def CloseDown (G : Strategy e.setup) (t r p : ℝ) (A : e.FullMat K) : Prop :=
  ∃ B, Down G t r B ∧ MatSmall (-p) (A - B)

lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.rank_add_move hca hr, hc⟩

lemma CloseDown.mono (h : CloseDown G t r p A) {t' r' p'}
    (ht : t' ≤ t) (hr : r' ≤ r) (hp : p' ≤ p) : CloseDown G t' r' p' A := by
  obtain ⟨C,hc,ha⟩ := h
  exact ⟨_, hc.mono ht hr, ha.mono (neg_le_neg hp)⟩

lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr

def volume (e : Layout) : ℝ := Fintype.card e.Full
def bits (e : Layout) : ℝ := Real.log e.volume

lemma CloseDown.sides (h : CloseDown G t r p A) {L R : e.FullMat K} {p'}
    (hl : Slides L) (hr : Slides R)
    (ml : MatSmall a L) (mr : MatSmall a R) (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' (L * A * R) := by
  obtain ⟨_,hc,ha⟩ := h
  refine ⟨_, hc.sides hl hr, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact ((ml.mul ha).mul mr).mono (by unfold bits volume at hp; linarith)

lemma CloseDown.transfer (h : CloseDown G t r p A) (he : formatted A = formatted B) :
    CloseDown G t r p B := by
  obtain ⟨C,hc,ha⟩ := h
  refine ⟨B - (A-C), ?_, by simpa using ha⟩
  rw [Down, formatted_sub, formatted_sub, he, sub_sub_cancel]
  exact hc

lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩

lemma CloseDown.obstruction {A : e.FullMat ℂ} {q}
    (h : CloseDown G 0 0 (e.setup.threshold q) A)
    (demo : e.setup.Demonstration (rectified A)ᵀ q) : False := by
  obtain ⟨_,hx,ha⟩ := h.surface
  exact G.good demo ha.near.symm hx

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Costs
section

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_elim {x : I → K} {y : J → K} (hx : VecSmall a x) (hy : VecSmall a y) :
    VecSmall a (Sum.elim x y) := by
  rintro (i | j)
  · exact hx _
  · exact hy _

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma small_cols {A : Matrix I U K} {B : Matrix I V K}
    (ha : MatSmall a A) (hb : MatSmall a B) : MatSmall a (Matrix.fromCols A B) := by
  rintro _ (_|_)
  · exact ha _ _
  · exact hb _ _

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma small_copied {A : Matrix (I × V) (I × U) K}
    (h : MatSmall a A) : MatSmall a (copied (S := S) A) := by
  intro i j
  rw [copied, of_apply]
  split
  · exact h _ _
  · exact small_z

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

/-! ## Size -/

/-- A factor for archimedean overhead: one, or optionally zero
in the ultrametric case. -/
def Fee (K : Type) [NormedField K] (δ : ℝ) : Prop :=
  δ = 1 ∨ δ = 0 ∧ IsUltrametricDist K

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

/-- Log scale covering the scan integer factors. -/
def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma Fee.int (hδ : Fee K δ) {x : ℤ} (hx : ‖(x : ℝ)‖ ≤ exp a) :
    ‖(x : K)‖ ≤ exp (a * δ) := by
  rcases hδ with rfl | ⟨rfl,h⟩
  · rw [mul_one]
    exact le_trans (by simpa [Int.norm_eq_abs] using norm_zsmul_le x (1 : K)) hx
  · simpa using IsUltrametricDist.norm_intCast_le_one K x

lemma Fee.level (e : Layout) (hδ : Fee K δ) : ‖(e.n : K)‖ ≤ exp (e.padding * δ) := by
  rw [← Int.cast_natCast]
  apply hδ.int
  simpa using e.valid.n_le.trans (Real.exp_le_exp.mpr e.padding_ge)

lemma Fee.carry (hδ : Fee K δ) (m : e.Machine K) (b i s) :
    ‖m.scanCarry b i s‖ ≤ exp (e.padding * δ) := by
  rw [Machine.scanCarry, ← Int.cast_natCast, ← Int.cast_natCast e.n,
    ← Int.cast_mul, ← Int.cast_sub]
  apply hδ.int
  push_cast
  rw [sub_eq_add_neg]
  refine le_trans (norm_add_le_exp (a := e.ℓ) (b := e.ℓ + (5*e.s + 1)) ?_ ?_) ?_
  · rw [Real.norm_natCast]
    exact (Nat.cast_le.mpr (ZMod.val_lt _).le).trans e.valid.n_le
  · rw [norm_neg]
    exact norm_mul_le_exp (by simpa using e.valid.n_le) (carry_bound _)
  · rw [max_eq_right (by linarith [e.one_le_s])]
    unfold padding; exact le_of_eq (by ring_nf)

/-- Log entry cost expression for instructions coming from affine actions. -/
def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma small_moveGauge (ha : 0 ≤ a) {D : GL e.B K} (h : GLBound a D) :
    MatSmall (e.toll a 1) (moveGauge D) := by
  rw [moveGauge, kron_as_routed]
  exact small_routed _ (fun _ => small_register ha h.mat)

lemma Gauge.Tame.small {g : e.Gauge K} (hg : g.Tame a) (ha : 0 ≤ a) :
    MatSmall (e.toll a 1) g.mat :=
  small_routed _ fun s => small_aff_plain ha
    (small_blocks (hg.linear s).mat .zero .zero (MatSmall.one.mono ha))
    (small_elim (hg.offset s) .zero)

structure Control.Small (ctl : e.Control K) (a : ℝ) : Prop where
  speed b i : VecSmall a (ctl.speed b i)
  pen : MatSmall a ctl.pen

lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩

namespace Machine

structure Small (m : e.Machine K) (a b : ℝ) : Prop where
  eta s : VecSmall a (m.η s)
  ctl : m.ctl.Small a
  move v i : MatSmall b (m.move v i)

lemma Small.mono (h : m.Small a b) {d} (ha : a ≤ c) (hb : b ≤ d) : m.Small c d :=
  ⟨fun _ => (h.eta _).mono ha, h.ctl.mono ha, fun _ _ => (h.move _ _).mono hb⟩

def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)

lemma Small.ops (h : m.Small a b) (hδ : Fee K δ) (ha : 0 ≤ a)
    (hcost : e.toll a δ ≤ c) (hb : b ≤ c) :
    m.OpBound c := by
  have ha' : a ≤ a + e.padding * δ :=
    le_add_of_nonneg_right (mul_nonneg e.padding_nonneg hδ.nonneg)
  have one {X : Type} [DecidableEq X] :
      MatSmall (a + e.padding * δ) (1 : Matrix X X K) :=
    MatSmall.one.mono (ha.trans ha')
  intro o
  cases o with
  | step => rw [op]; exact (small_copied (h.move _ _)).mono hb
  | write =>
    rw [op]; unfold writeMat
    exact small_routed _ (fun _ => (small_aff hδ ha
      (small_blocks one (small_cols .zero (h.ctl.pen.mono ha')) .zero one) .zero).mono hcost)
  | pulse =>
    rw [op]; unfold shiftMat
    exact small_routed _ (fun _ => (small_aff hδ ha one
      (small_elim (((h.eta _).signed _).mono ha') .zero)).mono hcost)
  | scan v i =>
    have hM : MatSmall (a + e.padding * δ) (m.scanM v i) := by
      intro x y
      rw [scanM, of_apply]
      split
      · exact norm_mul_le_exp (h.ctl.speed v i x) (hδ.level e)
      · exact small_z
    rw [op]; unfold scanMat readMat
    refine small_routed _ (fun s => (small_aff hδ ha
      (small_blocks one .zero hM one) (small_elim .zero ?_)).mono hcost)
    rw [add_comm]
    exact (h.ctl.speed v i).smul (hδ.carry _ _ _ _)

lemma OpBound.full (h : m.OpBound a) (hδ : Fee K δ) :
    MatSmall (e.recipe.length * (a + log (Fintype.card e.Full) * δ)) m.full := by
  rcases hδ with rfl | ⟨rfl,hu⟩
  · rw [mul_one]
    exact MatSmall.list_prod (fun _ _ => h _)
  · rw [mul_zero, add_zero]
    exact MatSmall.list_prod_ultra (fun _ _ => h _)

end Machine

/-! ## Perturbations -/

lemma shift_sub {x y : e.B → K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : VecSmall a x) (hxy : VecSmall (-b) (y - x)) :
    MatSmall (e.deg * (a+3) - b) (shiftMat x - shiftMat y) := by
  have hy : VecSmall (a+1) y := by
    simpa [max_eq_right (show -b ≤ a by linarith)] using hxy.add hx
  have hB := Real.one_le_exp (show 0 ≤ a+2 by linarith)
  have aux {z : e.B → K} (hz : VecSmall (a+1) z) (i : e.JointIdx) :
      (∑ j, ‖(1 : Matrix e.JointIdx e.JointIdx K) i j‖) +
        ‖Sum.elim z (0 : e.Memory → K) i‖ ≤ exp (a+2) := by
    apply le_trans (add_le_add le_rfl (small_elim hz .zero i))
    simp only [Matrix.one_apply, apply_ite norm, norm_one, norm_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_nonneg (a+1))
    rw [← Real.exp_add, add_assoc] at h
    norm_num at h
    linarith [Real.one_le_exp (show 0 ≤ a+1 by linarith)]

  intro i j
  rw [Matrix.sub_apply, norm_sub_rev, shiftMat, shiftMat]
  refine le_trans (norm_affMat_sub_le_of_sum hB (Real.exp_nonneg (-b)) (aux hy)
    (aux (hx.mono (by linarith))) ?_ i j) ?_
  · rintro (k|k)
    · simpa using hxy k
    · simpa using Real.exp_nonneg (-b)
  · rw [show (e.deg:ℝ) * (a+3) - b = (e.deg + e.deg * (a+2)) + -b by ring,
      Real.exp_add _ (-b), Real.exp_add (e.deg:ℝ), Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp (e.deg:ℝ)]
    · omega

namespace Machine

/-- Instructionwise approximation. -/
def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)

variable {r p r' p' : ℝ}

lemma Approx.symm (h : Approx r p m m') : Approx r p m' m :=
  fun i => (h i).symm

lemma Approx.mono (h : Approx r p m m') (hr : r ≤ r') (hp : p' ≤ p) :
    Approx r' p' m m' :=
  fun i => (h i).mono hr (neg_le_neg hp)

lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)

end Machine

/-- Base rank allowance in absolute units. -/
def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

lemma approx
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hx : ∀ s, VecSmall a (m.η s)) (he : ∀ s, VecSmall (-b) (m'.η s - m.η s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcst : p + e.deg * (a+3) ≤ b) :
    Approx e.dust p m m' := by
  refine approx_of_shift hl hh hr hc hm fun s v =>
    (shift_sub ha hb ((hx s).signed v) ?_).mono (by linarith)
  have h : signed v (-m.η s) = - signed v (m.η s) := by cases v <;> rfl
  simpa [sub_eq_add_neg, signed_add, h] using (he s).signed v

end Machine

/-- Move perturbation for a bridge, after crossing. -/
lemma near_pushMove
    {p : Bool → Equiv.Perm e.J} {D : Bool → GL e.B K} {v : Bool}
    {A B : e.MoveMat K}
    (h : MatSmall (-b) (moveGauge (D (!v)) * A - reindexed p v B * moveGauge (D v)))
    (hD : GLBound a (D v)) (ha : 0 ≤ a)
    (hc : c + e.toll a 1 + log (Fintype.card (e.J × e.MonIdx)) ≤ b) :
    Near (e.moveRank e.B e.J) (-c) (pushMove p D v A) B := by
  have hs : MatSmall (-c) (reindexed p v (pushMove p D v A) - reindexed p v B) := by
    rw [pushMove_comm p D] at h
    have := (h.mul (small_moveGauge ha hD.inv)).mono
      (show _ ≤ -c by linarith)
    rw [← Matrix.sub_mul, Matrix.mul_assoc, ← moveGauge_mul, mul_inv_cancel,
      moveGauge_one, Matrix.mul_one] at this
    exact this
  refine (MatSmall.near ?_).mono (by unfold Config.moveRank Config.rankRatio; positivity) le_rfl
  rintro ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := (p (!v)).surjective i
  obtain ⟨j,rfl⟩ := (p v).surjective j
  exact hs (i,k) (j,l)

end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Trail
section

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

/-- Precision cost for a gauge change. -/
def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits

/-- Precision cost for the product. -/
def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)

lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity

lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith

lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl

lemma near_undress {A B : e.FullMat K} {g h : e.Gauge K}
    (hn : Near r (-p) (twist g h A) B) (hg : g.Tame a) (hh : h.Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : Near r (-p') A (twist g⁻¹ h⁻¹ B) := by
  rw [← twist_cancel g h A]
  refine ((hn.mul_left (hg.inv.small ha)).mul_right (hh.inv.inv.small ha)).mono le_rfl ?_
  unfold dye bits volume at hp
  linarith

variable [CharZero K]

/-- Nearby instructions ending in a down gate. -/
def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod

lemma Down.trail_after (h : Down G t R m'.full) (hn : Machine.Approx r p m m') :
    Trail G t R r p m :=
  ⟨m'.op, hn, h⟩

namespace Trail

lemma mono (h : Trail G t R r p m) (hr : r ≤ r') (hp : p' ≤ p) :
    Trail G t R r' p' m :=
  let ⟨ops, hn, hd⟩ := h
  ⟨ops, fun i => (hn i).mono hr (neg_le_neg hp), hd⟩

lemma close (h : Trail G t R r p m) (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : r' + e.recipe.length*r ≤ R) (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    CloseDown G t r' p' m.full := by
  obtain ⟨ops,hn,hd⟩ := h
  exact hd.near (near_full hm ha hn hpr hp).symm hr

lemma approx (h : Trail G t R r p m') {d q} (hn : Machine.Approx d q m m')
    (hr : d + r ≤ r') (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    Trail G t R r' p' m := by
  obtain ⟨ops,h',hd⟩ := h
  refine ⟨ops, fun i => ((hn i).trans (h' i)).mono hr ?_, hd⟩
  rw [← max_add_add_right]; apply max_le <;> linarith

lemma wear (h : Trail G t R r p m') {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r + d ≤ r') (hp : p' + e.dye a ≤ p) :
    Trail G t R r' p' m := by
  obtain ⟨ops,hn,hd⟩ := h
  refine ⟨worn g⁻¹ ops, fun i => ?_, ?_⟩
  · have he' := (he i).neg
    rw [neg_sub] at he'
    exact near_undress (((hn i).symm.trans_lowRank he').symm.mono hr le_rfl) (hg _) (hg _) ha hp
  · rw [← walk_recipe.twist_prod]
    exact hd.wear _ _

lemma align (h : Trail G t R r p m') {g : e.Dress K}
    (he : worn g m.op = m'.op) (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) :
    Trail G t R r p' m :=
  h.wear hg ha (fun _ => by rw [he, sub_self]; exact LowRank.zero) (add_zero _).le hp

end Trail

/-! ## Whole gate operations -/

lemma CloseDown.wear {A : e.FullMat K} (h : CloseDown G t r p A) {g g'}
    (hg : Gauge.Tame g a) (hg' : Gauge.Tame g' a) (ha : 0 ≤ a)
    (hp : p' + e.dye a ≤ p) : CloseDown G t r p' (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _) (hg.small ha) (hg'.inv.small ha)
    (by rw [add_assoc]; exact hp)

lemma CloseDown.rank {A B : e.FullMat K} (h : CloseDown G t r p A)
    {d} (he : LowRank d (A - B)) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hs⟩ := h
  exact ⟨_, hc.rank_add_move he.neg hr, by rwa [show B - (C + -(A-B)) = A-C by abel]⟩

lemma CloseDown.push (h : CloseDown G t r p m.full) {g : e.Dress K} {d}
    (hg : ∀ v, (g v).Tame a) (ha : 0 ≤ a)
    (he : ∀ i, LowRank d (worn g m.op i - m'.op i))
    (hr : r' + e.recipe.length*d ≤ r) (hp : p' + e.dye a ≤ p) :
    CloseDown G t r' p' m'.full := by
  refine (h.wear (hg false) (hg false) ha hp).rank ?_ hr
  rw [twist_full]
  exact LowRank.list_prod_sub (fun i _ => he i)

lemma CloseDown.mix {A B : e.FullMat ℂ} (h : CloseDown G t r p A)
    {L R} (hl : MatSmall a L) (hr : MatSmall a R)
    (he : LowRows (mixer L * A * mixer R) B)
    (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' B := by
  refine (h.sides ?_ ?_ (mixer_bound hl) (mixer_bound hr) hp).transfer he.formatted
  · exact slides_sector _
  · exact slides_sector _

lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩

lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)

lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _

/-- Specialized samples, keeping world fixed and moves variable. -/
structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points

namespace Tray

variable (v : e.Tray)

def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩

def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)

def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move

def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move

lemma localized_local (f : Net w R) (ctl) :
    f.Local (v.localized f ctl) :=
  ⟨rfl,rfl,rfl⟩

lemma ideal_ideal (f : Paths w) (M) :
    f.Ideal M (v.ideal f M) :=
  ⟨rfl,rfl,rfl,rfl⟩

lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf

lemma find_net (hw : w.Valid) (hr : (e.s : ℝ) ≤ R) (h : w.LocalAt u R p) :
    ∃ f : Net w R, ∀ (v : e.Tray) ctl,
      Machine.Approx e.dust p (v.actual w ctl u) (v.localized f ctl) := by
  obtain ⟨f,hf⟩ := exists_net hw hr h
  exact ⟨f, fun _ _ => Machine.approx_move rfl rfl rfl rfl rfl hf⟩

def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩

lemma localized_nudge (f : Net w R) (ctl) {d}
    (hd : ∀ i, VecSmall (-100 * R) (frac e.n (d i)))
    (hr : (e.s : ℝ)^50 ≤ R) :
    ∃ g : e.Dress ℂ, (∀ i, (g i).Tame 0) ∧
      ∀ op, LowRank e.dust (worn g (v.localized f ctl).op op -
        ((v.nudge (w.P false) d).localized f ctl).op op) := by
  obtain ⟨g,hg,h⟩ := tiny_nudge (v.localized_local f ctl) hd
  refine ⟨g,hg,fun op => (h op).mono ?_⟩
  unfold dust Config.rankRatio
  gcongr

/-- Enter the zero-label regime; parameterize by coordinates X = M∙sum point. -/
def clean (P M : GL e.B ℂ) (X : e.Points) : e.Tray :=
  ⟨0, fun i => (P * M⁻¹) • X i⟩

lemma clean_slices (P M : GL e.B ℂ) (f : Net w R) (ctl) :
    Slices 2 (fun X => ((clean P M X).localized f ctl).full) :=
  Machine.slices (m := (clean P M 0).localized f ctl) (f := f) (P * M⁻¹).val ((clean P M 0).localized_local f ctl).step

/-- Lifts giving specified transformed sum points. -/
def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i

lemma Realizes.mono {v : e.Tray} {P M X} (h : v.Realizes P M X a) {b} (ha : a ≤ b) :
    v.Realizes P M X b :=
  let ⟨x,h1,h2,h3⟩ := h
  ⟨x,h1,fun i => (h2 i).mono ha,h3⟩

lemma clean_realizes (P M : GL e.B ℂ) (X : e.Points) (a) :
    (clean P M X).Realizes P M.val X a := by
  refine ⟨fun _ => 0, fun i => reduce_zero _, fun i => ?_, fun i => ?_⟩
  · rw [frac_zero]; exact VecSmall.zero
  · simp [clean, ← gsmul, sumPoint_def, frac_zero, mul_smul]

lemma Realizes.clean {v : e.Tray} {P M : GL e.B ℂ} {X} (h : v.Realizes P M.val X a) :
    ∃ d, (∀ i, VecSmall a (frac e.n (d i))) ∧ v.nudge P d = Tray.clean P M X := by
  obtain ⟨x,hx,hb,he⟩ := h
  refine ⟨fun i => -x i, fun i => by rw [frac_neg]; exact (hb i).neg, ?_⟩
  unfold nudge Tray.clean
  congr 1
  · funext i
    rw [reduce_neg, hx, add_neg_cancel]
    rfl
  · funext i
    rw [frac_neg, ← he]
    simp [← gsmul, sumPoint_def, mul_smul, smul_add]

lemma Realizes.sends {v : e.Tray} {f : Paths w} {M X}
    (h : v.Realizes (w.P false) M X e.s) {T} (ht : e.keep ⊆ T) :
    ∃ pick : (e.Idle × e.SubSamples) ↪ e.Sector, ∀ i j,
      Reads (rectified (twist (Paths.output w) (Paths.encoder w)⁻¹
        ((v.ideal f M).full * mask T)))ᵀ
        PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val PolyAction.Mon.val
        (pick (i,j)) (X (e.front j)) := by
  obtain ⟨x,hx,hb,he⟩ := h
  let l : Lifts (v.ideal f M) e.s := ⟨x,hx,hb⟩
  refine ⟨((Function.Embedding.refl _).prodMap e.front).trans (f.pick l), fun i j => ?_⟩
  rw [← he]
  exact reads_rectified ((v.ideal_ideal f M).sends_mask l i (ht (e.front_kept j)))

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout

end
end
end
