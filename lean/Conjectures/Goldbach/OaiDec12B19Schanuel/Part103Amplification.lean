import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part050Truncation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part065Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part075Cost
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Theta
section

/-!
# Finite elliptic theta transport

The two initial labels use opposite signs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open Circuit Return
open scoped MatrixGroups

abbrev LinePair (n : ℕ) := Line n × Line n

abbrev PairBus (n : ℕ) := ComplexDigits n (Unit ⊕ Unit)

/-- Repack two wires on a bus. -/
def pairEquiv (n : ℕ) : LinePair n ≃ PairBus n :=
  (Equiv.prodCongr (ComplexDigits.unit n).toEquiv.symm (ComplexDigits.unit n).toEquiv.symm).trans
    (ComplexDigits.binary n Unit Unit).toEquiv.symm

/--
Finite setup for elliptic theta estimates.
`k` is thermal scale, `n` total digits (`lo` low plus `hi` high).
`m` is a cost tolerance; for applications `m` will be
small compared with `√(log k)`.
-/
structure ThetaScale (C₀ : ℝ) where
  A : StateSpace
  k : ℝ
  T : MatrixAction A k C₀
  n : ℕ
  lo : ℕ
  hi : ℕ
  split : n = lo + hi
  H : ℝ
  Y : ℝ
  m : ℝ
  lk : k ≤ 2 ^ lo
  kH : 8 * k ≤ H
  kY : k ≤ Y
  m₁ : 1 ≤ m
  mR : m ≤ √(Real.log k)

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

def R : ℝ := √(Real.log F.k)

/-- Error scale after midpoint argument. -/
def loss : ℝ := √(F.m * F.R)

def Room (C : ℝ) : Prop := C * (F.Y + F.n) ≤ F.k * F.m

lemma k₁ : 1 ≤ F.k := F.T.one_le_k
lemma k₀ : 0 < F.k := by linarith [F.k₁]
lemma Y₀ : 0 < F.Y := F.k₀.trans_le F.kY
lemma m₀ : 0 < F.m := by linarith [F.m₁]
lemma m_le : F.m ≤ F.R := F.mR
lemma R₁ : 1 ≤ F.R := F.m₁.trans F.m_le
lemma R₀ : 0 < F.R := by linarith [F.R₁]
lemma R_sq : F.R ^ 2 = Real.log F.k := Real.sq_sqrt (Real.log_nonneg F.k₁)
lemma R_le_k : F.R ≤ F.k :=
  (le_self_pow₀ F.R₁ (by decide : 2 ≠ 0)).trans (by
    rw [F.R_sq]
    linarith [Real.log_le_sub_one_of_pos F.k₀])
lemma m_loss : F.m ≤ F.loss := Real.le_sqrt_of_sq_le (by
  rw [sq]; exact mul_le_mul_of_nonneg_left F.m_le F.m₀.le)
lemma loss₁ : 1 ≤ F.loss := F.m₁.trans F.m_loss
lemma loss₀ : 0 < F.loss := by linarith [F.loss₁]
lemma loss_sq : F.loss ^ 2 = F.m * F.R := Real.sq_sqrt (mul_nonneg F.m₀.le F.R₀.le)
lemma loss_le : F.loss ≤ F.R := Real.sqrt_le_iff.mpr
  ⟨F.R₀.le, by rw [sq]; exact mul_le_mul_of_nonneg_right F.m_le F.R₀.le⟩

lemma Room.mono {F : ThetaScale C₀} {C D} (h : F.Room D) (hd : C ≤ D) : F.Room C :=
  (mul_le_mul_of_nonneg_right hd (add_nonneg F.Y₀.le (Nat.cast_nonneg _))).trans h

lemma Room.m {F : ThetaScale C₀} {C} (h : F.Room C) : C ≤ F.m := by
  rcases le_total C 0 with hc|hc
  · exact hc.trans F.m₀.le
  apply le_of_mul_le_mul_right ?_ F.k₀
  rw [mul_comm F.m]
  exact (mul_le_mul_of_nonneg_left (F.kY.trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))) hc).trans h

def spark (s : Bool) : F.A (Line F.n) := F.T.spark s F.lo F.hi F.split

/-- The pair of activation sparks (minus, plus). -/
def seed : F.A (PairBus F.n) :=
  run (pairEquiv _) ((Wiring.pack (F.spark false) (F.spark true)))

end ThetaScale

/-- Finite transport of the activation pair. -/
def ThetaTransport : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∀ S : Set SL(2, ℤ), S.Finite →
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ F : ThetaScale C₀, F.Room C →
      ∃ f : CompactRegion → F.A (PairBus F.n),
        dist F.seed (f regionI) ≤ C * F.loss ∧
        ∀ {ε a b p}, TileReturn S F.H F.Y ε a b p →
          dist (p.run (fun g => run (spin F.n Unit (cayley g))) (f a)) (f b)
            ≤ C * (F.loss + ε * F.R)

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Stability
section

/-!
# Stability of near-optimal states

The midpoint inequality bounds the distance between near-optimal states
for a single label or a pair of labels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

/-- Single-wire query. -/
def ask : ℂ → Line F.n → ℂ := tone F.lo

/-- Step reading: low digits cold, high digits hot. -/
def step : F.A (Line F.n) := DigitPhase.step F.A F.lo F.hi F.split

/-- Near the condenser optimum on one wire. -/
structure NearOptimal (v : ℂ) (x : F.A (Line F.n)) : Prop where
  lower : Lower 0 x
  pay : F.T.pay x (F.ask v) ≤ F.m
  dist_le : dist x F.step ≤ F.R + F.m

def R₂ := √(2 * Real.log F.k)

def step₂ : F.A (LinePair F.n) := (Wiring.pack F.step F.step)

/-- Near the condenser optimum on two wires, with more leeway in the costs. -/
structure PairNearOptimal (v w : ℂ) (x : F.A (LinePair F.n)) : Prop where
  lower : Lower 0 x
  pay : F.T.pay x (fun y => F.ask v y.1) ≤ 4 * F.m
  pay' : F.T.pay x (fun y => F.ask w y.2) ≤ 4 * F.m
  dist_le : dist x F.step₂ ≤ F.R₂ + 4 * F.m

lemma R₂₀ : 0 ≤ F.R₂ := Real.sqrt_nonneg _
lemma R₂_sq : F.R₂ ^ 2 = 2 * F.R ^ 2 := by
  rw [R₂, ← F.R_sq, Real.sq_sqrt]; positivity
lemma R_le_R₂ : F.R ≤ F.R₂ :=
  le_of_sq_le_sq (by rw [F.R₂_sq]; nlinarith) F.R₂₀
lemma R₂_le : F.R₂ ≤ 2 * F.R :=
  le_of_sq_le_sq (by rw [F.R₂_sq]; nlinarith) (by linarith [F.R₀])

lemma pair_dist_le {x y : F.A (Line F.n)}
    (hx : dist x F.step ≤ F.R + F.m) (hy : dist y F.step ≤ F.R + F.m) :
    dist ((Wiring.pack x y)) F.step₂ ≤ F.R₂ + 2 * F.m := by
  apply le_of_sq_le_sq _ (by linarith [F.R₂₀, F.m₀])
  rw [step₂, sq_pack]
  apply (add_le_add (pow_le_pow_left₀ dist_nonneg hx 2)
    (pow_le_pow_left₀ dist_nonneg hy 2)).trans
  linarith only [sq_nonneg F.m, F.R₂_sq, mul_le_mul_of_nonneg_right F.R_le_R₂ F.m₀.le]

theorem NearOptimal.pair [ControlLaw] {F : ThetaScale C₀} {v w} {x y} (hx : F.NearOptimal v x)
    (hy : F.NearOptimal w y) : F.PairNearOptimal v w ((Wiring.pack x y)) where
  lower := Lower.pack hx.lower hy.lower
  pay := by erw [F.T.pay_left x y (F.ask v)]; linarith [hx.pay, F.m₀]
  pay' := by erw [F.T.pay_right x y (F.ask w)]; linarith [hy.pay, F.m₀]
  dist_le := (F.pair_dist_le hx.dist_le hy.dist_le).trans (by linarith [F.m₀])

lemma spark_nearOptimal [DigitPhase.Facts] (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : ThetaScale C₀), B ≤ F.m →
      ∀ s, F.NearOptimal (twist s Complex.I) (F.spark s) := by
  obtain ⟨B, hB, h⟩ := DigitPhase.Facts.spark_ok C₀
  refine ⟨B, hB, ?_⟩
  intro F hm s
  have g := h F.T s _ _ F.split
  refine ⟨g.lower, g.pay.trans hm, ?_⟩
  apply le_of_sq_le_sq _ (by linarith [F.R₀, F.m₀])
  apply g.dist_sq.trans
  rw [← F.R_sq]; nlinarith only [F.R₀, hB, hm]

private lemma pay_mid {x y : F.A (LinePair F.n)} {q : LinePair F.n → ℂ}
    (hx : F.T.pay x q ≤ 4 * F.m) (hy : F.T.pay y q ≤ 4 * F.m) :
    F.T.pay (chord x y halfTime) q ≤ 4 * F.m := by
  have h := F.T.pay_chord x y q halfTime
  rw [coe_halfTime] at h
  linarith

private lemma cn_cost {x y : F.A (LinePair F.n)}
    (hx : dist x F.step₂ ≤ F.R₂ + 4 * F.m)
    (hy : dist y F.step₂ ≤ F.R₂ + 4 * F.m)
    (h : F.R₂ ≤ dist (chord x y halfTime) F.step₂ + 1200 * F.m) :
    dist x y ≤ 200 * F.loss := by
  have hmid : F.R₂ ^ 2 ≤ dist (chord x y halfTime) F.step₂ ^ 2 +
      2400 * F.m * F.R₂ := by
    nlinarith only [mul_le_mul_of_nonneg_right h F.R₂₀,
      sq_nonneg (dist (chord x y halfTime) F.step₂ - F.R₂)]
  have hc := cn x y halfTime F.step₂
  rw [dist_comm _ x, dist_comm _ y, dist_comm F.step₂, coe_halfTime] at hc
  apply le_of_sq_le_sq _ (by linarith [F.loss₀])
  rw [mul_pow, F.loss_sq]
  linarith only [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2, hmid, hc,
    mul_nonneg F.m₀.le F.R₀.le, mul_le_mul_of_nonneg_left F.R₂_le F.m₀.le,
    mul_le_mul_of_nonneg_left F.m_le F.m₀.le]

variable [ControlLaw] [DigitPhase.Facts]

theorem PairNearOptimal.close {F : ThetaScale C₀} {v w} {x y} (hx : F.PairNearOptimal v w x)
    (hy : F.PairNearOptimal v w y) (hv : ‖v‖ ≤ 4) (hw : ‖w‖ ≤ 4) :
    dist x y ≤ 200 * F.loss := by
  apply F.cn_cost hx.dist_le hy.dist_le
  have hm : Lower 0 (chord x y halfTime) := Lower.chord hx.lower hy.lower halfTime
  refine (DigitPhase.Facts.pair_gain F.T _ _ F.split F.lk hv hw hm).trans
    (add_le_add le_rfl ?_)
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (F.pay_mid hx.pay hy.pay))
      (F.pay_mid hx.pay' hy.pay')) (by norm_num)).trans
  linarith [F.m₁]

theorem NearOptimal.close {F : ThetaScale C₀} {v} {x y} (hx : F.NearOptimal v x)
    (hy : F.NearOptimal v y) (hv : ‖v‖ ≤ 4) : dist x y ≤ 200 * F.loss := by
  refine le_trans ?_ ((hx.pair hx).close (hy.pair hy) hv hv)
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

end ThetaScale

/-! Integral action on one label. -/

open Matrix

/-- Axis order for elliptic coordinates (`y,x`). -/
def axis (n : ℕ) : Line n ≃+ Chip n (Fin 2) :=
  AddEquiv.prodComm.trans (LinearEquiv.finTwoArrow ℤ (Bits n)).symm.toAddEquiv

@[simp] theorem axis_zero (n : ℕ) (x : Line n) : axis n x 0 = x.2 := rfl
@[simp] theorem axis_one (n : ℕ) (x : Line n) : axis n x 1 = x.1 := rfl

/-- Contragredient action (on labels). -/
def motion (n : ℕ) : SL(2, ℤ) →* Equiv.Perm (Line n) :=
  (axis n).symm.toEquiv.permCongrHom.toMonoidHom.comp <|
  (MulAction.toPermHom (GL (Fin 2) (Bits n)) (Chip n (Fin 2))).comp <|
  (GeneralLinearGroup.map (Int.castRingHom _)).comp <|
  Groups.glDual.comp SpecialLinearGroup.toGL

theorem motion_apply {n} (γ : SL(2, ℤ)) (x : Line n) :
    motion n γ x = (axis n).symm ((γ⁻¹).valᵀ.map Int.cast *ᵥ axis n x) := rfl

theorem axis_motion {n} (γ : SL(2, ℤ)) (x : Line n) :
    axis n (motion n γ x) = (γ⁻¹).valᵀ.map Int.cast *ᵥ axis n x := by
  rw [motion_apply, AddEquiv.apply_symm_apply]

theorem motion_add {n} (γ : SL(2, ℤ)) (x y : Line n) :
    motion n γ (x + y) = motion n γ x + motion n γ y := by
  simp only [motion_apply, map_add, mulVec_add]

structure Service {C₀ : ℝ} (F : ThetaScale C₀) (S : Set SL(2, ℤ)) (C : ℝ)
    (x : CompactRegion → F.A (Line F.n)) : Prop where
  nearOptimal (a : CompactRegion) : F.NearOptimal a.1 (x a)
  transport {ε a b p} (r : TileReturn S F.H F.Y ε a b p) :
    dist (p.run (fun g => run (motion F.n g)) (x a)) (x b)
      ≤ C * (F.loss + ε * F.R)

/-- Transport for a single label. -/
def SingleReturn : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∀ S : Set SL(2, ℤ), S.Finite →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ F : ThetaScale C₀, F.Room C → ∃ x, Service F S C x

lemma eps_nonneg {S H Y ε a b p} (r : TileReturn S H Y ε a b p) : 0 ≤ ε :=
  (MeasureTheory.integral_nonneg r.nonneg).trans r.mean

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Entropy
section

/-!
# Entropy of errors in digit operations

Bounds on the Shannon entropy of differences control carries and the
error in approximating a Cayley basis change by a permutation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

variable {X Y Z : Type} [Alphabet X]

section groups
variable [AddCommGroup Y] [AddCommGroup Z]

def Drift (f g : X → Y) (b : ℝ) : Prop :=
  shannon (fun x => f x - g x) ≤ b

namespace Drift
variable {f g : X → Y} {a b : ℝ}

lemma mono (h : Drift f g a) (hab : a ≤ b) : Drift f g b :=
  le_trans h hab

lemma nonneg (h : Drift f g a) : 0 ≤ a := (shannon_nonneg _).trans h

lemma refl (f : X → Y) : Drift f f 0 := by simp [Drift]

lemma via {p q : X → Z} (h : Drift f g a)
    (he : Refines (fun x => f x - g x) (fun x => p x - q x)) :
    Drift p q a := (shannon_mono he).trans h

lemma via_eq {p q : X → Y} (h : Drift f g a)
    (he : ∀ x, p x - q x = f x - g x) : Drift p q a :=
  h.via (by simp only [he]; exact .refl _)

lemma symm (h : Drift f g a) : Drift g f a :=
  h.via (fun _ _ e => by simpa using congrArg Neg.neg e)

lemma prod {p q : X → Z} (h : Drift f g a) (j : Drift p q b) :
    Drift (fun x => (f x, p x)) (fun x => (g x, q x)) (a + b) :=
  (shannon_pair_le _ _).trans (add_le_add h j)

lemma map (h : Drift f g a) (m : Y →+ Z) :
    Drift (fun x => m (f x)) (fun x => m (g x)) a :=
  h.via (fun _ _ e => by simpa using congrArg m e)

lemma add {p q : X → Y} (h : Drift f g a) (j : Drift p q b) :
    Drift (fun x => f x + p x) (fun x => g x + q x) (a + b) := by
  have hh := (h.prod j).map (AddMonoidHom.fst Y Y + AddMonoidHom.snd Y Y)
  simpa using hh

lemma trans {p : X → Y} (h : Drift f g a) (j : Drift g p b) :
    Drift f p (a + b) := (h.add j).via_eq (fun x => by abel)

lemma fst {p q : X → Y × Z} (h : Drift p q a) :
    Drift (fun x => (p x).1) (fun x => (q x).1) a :=
  h.map (AddMonoidHom.fst _ _)

lemma snd {p q : X → Y × Z} (h : Drift p q a) :
    Drift (fun x => (p x).2) (fun x => (q x).2) a :=
  h.map (AddMonoidHom.snd _ _)

/-- If a homomorphism rounds to an injection with a small correction,
one can detect low entropy errors after applying it. -/
lemma reflect (m : Y →+ Z) (σ : Y → Z) (inj : Function.Injective σ)
    (h : Drift (fun x => m (f x)) (fun x => m (g x)) a)
    (err : Drift (fun x => σ (f x - g x)) (fun x => m (f x - g x)) b) :
    Drift f g (b + a) := by
  have d : Drift (fun x => m (f x - g x)) (fun _ => 0) a :=
    h.via_eq (by simp)
  exact (err.trans d).via (fun _ _ e => inj (by simpa using e))

end Drift

/-- One-bit error. -/
lemma drift_bit {f g : X → Y} (u v : Y)
    (h : ∀ x, f x - g x = u ∨ f x - g x = v) :
    Drift f g 1 := by
  classical
  let b (x : X) := decide (f x - g x = u)
  have r : Refines b (fun x => f x - g x) := by
    intro x y e
    simp only [b, decide_eq_decide] at e
    dsimp only
    by_cases hx : f x - g x = u
    · rw [hx, e.mp hx]
    · rw [(h x).resolve_left hx, (h y).resolve_left (mt e.mpr hx)]
  refine (shannon_mono r).trans ((shannon_le_target b).trans ?_)
  simpa [width] using (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (show 2 - 1 ≤ (1:ℝ) by norm_num)

/-- Approximately additive on statistics, at cost one. -/
structure Digital (d : Y → Z) : Prop where
  zero : d 0 = 0
  add {X : Type} [Alphabet X] (f g : X → Y) :
    Drift (fun x => d (f x + g x)) (fun x => d (f x) + d (g x)) 1

namespace Digital

variable {d : Y → Z} (hd : Digital d)
include hd

lemma sub (f g : X → Y) :
    Drift (fun x => d (f x - g x)) (fun x => d (f x) - d (g x)) 1 :=
  (hd.add (fun x => f x - g x) g).symm.via_eq fun x => by rw [sub_add_cancel]; abel

lemma carry {f g : X → Y} {a} (h : Drift f g a) :
    Drift (fun x => d (f x)) (fun x => d (g x)) (1 + a) := by
  have e : Drift (fun x => d (f x - g x)) (fun _ => 0) a := by
    exact h.via (fun _ _ r => by simpa using congrArg d r)
  exact ((hd.sub f g).symm.trans e).via_eq (by simp)

lemma zsmul (j : ℤ) (f : X → Y) :
    Drift (fun x => d (j • f x)) (fun x => j • d (f x)) |(j:ℝ)| := by
  induction j using Int.induction_on with
  | zero => simp [hd.zero]; exact .refl _
  | succ n ih =>
    have p := hd.add (fun x => (n:ℤ) • f x) f
    have q : Drift (fun x => d ((n:ℤ) • f x) + d (f x))
        (fun x => ((n:ℤ) + 1) • d (f x)) |(((n:ℤ)):ℝ)| :=
      ih.via_eq (fun x => by rw [add_smul, one_smul]; abel)
    simp only [add_smul, one_smul] at q ⊢
    exact (p.trans q).mono (by push_cast; rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; linarith)
  | pred n ih =>
    have p := hd.sub (fun x => -(n:ℤ) • f x) f
    have q : Drift (fun x => d (-(n:ℤ) • f x) - d (f x))
        (fun x => -(n:ℤ) • d (f x) - d (f x)) |((-(n:ℤ):ℤ) : ℝ)| :=
      ih.via_eq (fun _ => sub_sub_sub_cancel_right ..)
    simp only [sub_smul, one_smul]
    exact (p.trans q).mono (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonpos (by linarith)]; linarith)

end Digital
end groups

/-! ### Butterfly basis change -/

abbrev Four (X : Type) := (X × X) × (X × X)

def twofold (d : Y → Z) (v : Y × Y) : Z × Z := (d v.1, d v.2)

def fourfold (d : Y → Z) : Four Y → Four Z := twofold (twofold d)

section

variable [AddCommGroup Y] [AddCommGroup Z]

/-- Basis matrix, explicitly as a label map on a dimer after shuffling
the inputs. On complex coordinates made by treating the first input
line as real parts and the second as imaginary parts, this sends
(z,w) to (z−iw,z+iw). -/
def butterfly (Y : Type) [AddCommGroup Y] : Four Y →+ Four Y where
  toFun | ((a,b),(c,d)) => ((a + d, c - b), (a - d, c + b))
  map_zero' := Prod.ext (Prod.ext (add_zero _) (sub_zero _))
    (Prod.ext (sub_zero _) (add_zero _))
  map_add' u v := by
    rcases u with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rcases v with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    constructor <;> constructor <;> abel

lemma butterfly_apply (v : Four Y) :
    butterfly Y v = ((v.1.1 + v.2.2, v.2.1 - v.1.2),
      (v.1.1 - v.2.2, v.2.1 + v.1.2)) := rfl

namespace Digital

variable {d : Y → Z} (hd : Digital d)
include hd

lemma twofold {f g : X → Y × Y} {a} (h : Drift f g a) :
    Drift (fun x => twofold d (f x)) (fun x => twofold d (g x)) (2 * (1 + a)) := by
  rw [two_mul]
  exact (hd.carry h.fst).prod (hd.carry h.snd)

lemma fourfold {f g : X → Four Y} {a} (h : Drift f g a) :
    Drift (fun x => fourfold d (f x)) (fun x => fourfold d (g x)) (4 * (1 + a)) := by
  rw [show 4 * (1 + a) = 2 * (1 + a) + 2 * (1 + a) by ring]
  exact (hd.twofold h.fst).prod (hd.twofold h.snd)

lemma butterfly (f : X → Four Y) :
    Drift (fun x => Seed.fourfold d (butterfly _ (f x)))
      (fun x => butterfly _ (Seed.fourfold d (f x))) 4 := by
  let a (x) := (f x).1.1
  let b (x) := (f x).1.2
  let c (x) := (f x).2.1
  let e (x) := (f x).2.2
  rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num]
  exact ((hd.add a e).prod (hd.sub c b)).prod ((hd.sub a e).prod (hd.add c b))

end Digital

end

private def rotate : (n : ℕ) → Equiv.Perm (Bits n)
  | 0 => 1
  | m+1 =>
    (Bits.chart m 1 rfl).trans
      ((Equiv.prodComm ..).trans (Bits.chart 1 m (Nat.add_comm ..)).symm)

private lemma rotate_cost {n} (f : X → Bits n) :
    Drift (fun x => rotate n (f x)) (fun x => f x + f x) 1 := by
  cases n with
  | zero =>
    let : Subsingleton (Bits 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact drift_bit 0 0 (fun _ => .inl (Subsingleton.elim _ _))
  | succ m =>
    let e := Bits.chart m 1 (n := m+1) rfl
    have h₀ : (2 : Bits (m+1))^(m+1) = 0 := by exact_mod_cast ZMod.natCast_self (2^(m+1))
    have eq (x : Bits (m+1)) :
        rotate (m+1) x - (x + x) = ((e x).2.val : Bits (m+1)) := by
      obtain ⟨⟨a,b⟩, rfl⟩ := e.symm.surjective x
      rw [rotate, Equiv.trans_apply, Equiv.trans_apply,
        show Bits.chart m 1 (n := m+1) rfl = e from rfl, Equiv.apply_symm_apply]
      let r : Bits (m+1) := ↑(a.val + 2^m*b.val : ℕ)
      change (↑(b.val + 2^1 * a.val : ℕ) : Bits (m+1)) - (r + r) = (b.val : Bits (m+1))
      dsimp only [r]
      push_cast
      linear_combination -(b.val : Bits (m+1)) * h₀
    apply drift_bit 0 1
    intro x
    rw [eq]
    have h := ZMod.val_lt (e (f x)).2
    interval_cases ((e (f x)).2.val) <;> simp

private def tilt (n : ℕ) : LinePair n → LinePair n
  | ((a,b),(c,d)) => ((a + d, rotate n c - (c + b)), (rotate n a - (a + d), c + b))

private lemma injective_tilt (n : ℕ) : Function.Injective (tilt n) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩ e
  simp only [tilt, Prod.mk.injEq] at e
  rcases e with ⟨⟨hp,hq⟩,⟨hr,hs⟩⟩
  rw [hp, sub_left_inj] at hr
  rw [hs, sub_left_inj] at hq
  obtain rfl := (rotate n).injective hr
  obtain rfl := (rotate n).injective hq
  obtain rfl := add_left_cancel hp
  obtain rfl := add_left_cancel hs
  rfl

private lemma tilt_cost {n} (f : X → LinePair n) :
    Drift (fun x => tilt n (f x)) (fun x => butterfly _ (f x)) 2 := by
  have m (a b : X → Bits n) :
      Drift (fun x => rotate n (a x) - (a x + b x)) (fun x => a x - b x) 1 :=
    (rotate_cost a).via_eq (fun _ => by abel)
  let a (x) := (f x).1.1
  let b (x) := (f x).1.2
  let c (x) := (f x).2.1
  let d (x) := (f x).2.2
  rw [show (2 : ℝ) = (0 + 1) + (1 + 0) by norm_num]
  exact ((Drift.refl _).prod (m c b)).prod ((m a d).prod (Drift.refl _))

theorem exists_basis_perm (n : ℕ) :
    ∃ σ : Equiv.Perm (LinePair n), ∀ {Y} [Alphabet Y] (f : Y → LinePair n),
      Drift (fun x => σ (f x)) (fun x => butterfly _ (f x)) 2 := by
  let e := Equiv.ofBijective (tilt n) ((Finite.injective_iff_bijective).mp (injective_tilt n))
  exact ⟨e, fun f => tilt_cost f⟩

def basisPerm (n : ℕ) := (exists_basis_perm n).choose

theorem basis_perm_cost {n} (f : X → LinePair n) :
    Drift (fun x => basisPerm n (f x)) (fun x => butterfly _ (f x)) 2 :=
  (exists_basis_perm n).choose_spec _

theorem Digital.basis_perm {n} [AddCommGroup Y] {d : Bits n → Y}
    (hd : Digital d) (f : X → LinePair n) :
    Drift (fun x => Seed.fourfold d (basisPerm n (f x)))
      (fun x => Seed.butterfly _ (Seed.fourfold d (f x))) 16 :=
  ((hd.fourfold (basis_perm_cost f)).trans (hd.butterfly f)).mono (by norm_num)

/-! ### Comparing butterfly with the action on both sides -/

def couple (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  Equiv.prodCongr (motion n g) (motion n g)

/-- Label rotation on the dimer. -/
def wing (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  (pairEquiv n).trans ((spin n Unit (cayley g)).trans (pairEquiv n).symm)

lemma pairEquiv_wing {n} (g : Deck) (x : LinePair n) :
    pairEquiv n (wing n g x) = spin n Unit (cayley g) (pairEquiv n x) := by
  simp [wing]

private def nest {n} : ComplexDigits n (Fin 2) ≃+ LinePair n :=
  (LinearEquiv.finTwoArrow ℤ (Line n)).toAddEquiv

variable {n : ℕ}

private lemma wing_act (g : Deck) (v : ComplexDigits n (Fin 2)) :
    wing n g (nest v) = nest (ComplexDigits.actG (cayley g).val v) := by
  apply (pairEquiv n).injective
  rw [pairEquiv_wing]
  funext u
  cases u with
  | inl =>
    rw [spin_inl]
    change Line.actG _ (v 0) + Line.actG _ (v 1) = ComplexDigits.actG (cayley g).val v 0
    rw [ComplexDigits.actG_apply, Fin.sum_univ_two]
  | inr =>
    rw [spin_inr]
    change Line.actG _ (v 0) + Line.actG _ (v 1) = ComplexDigits.actG (cayley g).val v 1
    rw [ComplexDigits.actG_apply, Fin.sum_univ_two]

lemma wing_add (g : Deck) (x y : LinePair n) :
    wing n g (x + y) = wing n g x + wing n g y := by
  obtain ⟨u, rfl⟩ := nest.surjective x
  obtain ⟨v, rfl⟩ := nest.surjective y
  rw [← map_add, wing_act, wing_act, wing_act, map_add, map_add]

private def align (x : LinePair n) : ComplexDigits n (Fin 2) :=
  fun i => (axis n x.1 i, axis n x.2 i)

private lemma couple_align (g : Deck) (x : LinePair n) :
    align (couple n g x) = ComplexDigits.actG (contra g) (align x) := by
  funext i
  change (axis n (motion n g x.1) i, axis n (motion n g x.2) i) = _
  rw [axis_motion, axis_motion, ComplexDigits.actG_apply]
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Line.actG_apply, align]

private lemma butterfly_act (x : LinePair n) :
    butterfly _ x = nest (ComplexDigits.actG basis (align x)) := by
  rw [butterfly_apply]
  change _ = (ComplexDigits.actG basis (align x) 0, ComplexDigits.actG basis (align x) 1)
  ext <;> simp [ComplexDigits.actG_apply, basis, align, Fin.sum_univ_two, gI, Line.actG_apply] <;> abel

lemma butterfly_couple (g : Deck) (x : LinePair n) :
    butterfly _ (couple n g x) = wing n g (butterfly _ x) := by
  rw [butterfly_act, butterfly_act x, wing_act, couple_align,
    ← ComplexDigits.actG_mul, ← ComplexDigits.actG_mul, cayley_mul]

/-- Error permutation in the butterfly square when the basis
is rounded to a permutation. -/
def jitter (n : ℕ) (g : Deck) : Equiv.Perm (LinePair n) :=
  (((basisPerm n).trans (wing n g)).trans (basisPerm n).symm).trans (couple n g).symm

lemma jitter_eq (g : Deck) (x : LinePair n) :
    basisPerm n (couple n g (jitter n g x)) = wing n g (basisPerm n x) := by
  simp [jitter]

private def wingPlus (n : ℕ) (g : Deck) : LinePair n ≃+ LinePair n where
  toEquiv := wing n g
  map_add' := wing_add g

lemma jitter_drift (g : Deck) :
    Drift (fun x => jitter n g x) (fun x => x) 6 := by
  have h := basis_perm_cost (fun x => couple n g (jitter n g x))
  simp only [jitter_eq, butterfly_couple] at h
  change Drift (fun x => wingPlus n g (basisPerm n x))
    (fun x => wingPlus n g (butterfly _ (jitter n g x))) 2 at h
  have h' : Drift (fun x => basisPerm n x) (fun x => butterfly _ (jitter n g x)) 2 := by
    simpa using h.map (wingPlus n g).symm.toAddMonoidHom
  rw [show (6 : ℝ) = 2 + (2 + 2) by norm_num]
  exact Drift.reflect (butterfly _) _ (basisPerm n).injective
    (h'.symm.trans (basis_perm_cost (fun x => x))) (basis_perm_cost _)

/-! ### Reading errors -/

def motionCost (γ : SL(2, ℤ)) : ℝ :=
  let r i := 1 + (|(γ⁻¹ 0 i : ℝ)| + |(γ⁻¹ 1 i : ℝ)|)
  r 1 + r 0

lemma motion_coords (γ : SL(2, ℤ)) (x : Line n) :
    motion n γ x =
    (γ⁻¹ 0 1 • x.2 + γ⁻¹ 1 1 • x.1, γ⁻¹ 0 0 • x.2 + γ⁻¹ 1 0 • x.1) := by
  apply (axis n).injective
  rw [axis_motion]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma Digital.motion_drift {p} {d : Bits n → Bits p}
    (hd : Digital d) (γ : SL(2, ℤ)) :
    Drift (fun x => Seed.twofold d (motion n γ x)) (fun x => motion p γ (Seed.twofold d x))
      (motionCost γ) := by
  have h (a b : ℤ) : Drift (fun x : Line n => d (a • x.2 + b • x.1))
      (fun x => a • d x.2 + b • d x.1) (1 + (|(a:ℝ)| + |(b:ℝ)|)) :=
    (hd.add (fun x : Line n => a • x.2) (fun x : Line n => b • x.1)).trans
      ((hd.zsmul a (fun x : Line n => x.2)).add (hd.zsmul b (fun x : Line n => x.1)))
  simp only [motion_coords]
  exact (h (γ⁻¹ 0 1) (γ⁻¹ 1 1)).prod (h (γ⁻¹ 0 0) (γ⁻¹ 1 0))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.EntropyBounds
section

/-!
# Entropy bounds under a change of basis

Carry estimates bound the errors in the transformed phase and step.
The midpoint inequality then controls the discrepancy between the two
deck actions on near-optimal states.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

lemma cut_digital (n a b : ℕ) (h : n = a + b) :
    Digital (Bits.cut a b (n := n)) where
  zero := Bits.cut_zero a
  add f g := by
    apply drift_bit 0 1
    intro x
    obtain ⟨⟨p,r⟩, hp⟩ := (Bits.chart a b h).symm.surjective (f x)
    obtain ⟨⟨q,s⟩, hq⟩ := (Bits.chart a b h).symm.surjective (g x)
    have he (z) : Bits.cut a b z = (Bits.chart a b h z).2 := rfl
    rw [← hp, ← hq, Bits.chart_symm_add]
    cases p.carry q <;> simp [he]

/-- Cf `Readout.dist_run_read_sq_le` for the same idea in an earlier setting. -/
lemma drift_read (A : StateSpace) {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (σ : Equiv.Perm X) {B} (g : Y → Y)
    (h : Drift (f ∘ σ) (g ∘ f) B) :
    dist (run σ (A.read f 1)) (A.read f 1) ≤ 2 * √B := by
  have e := A.run_read σ (f ∘ σ) zero_le_one
  rw [show (f ∘ σ) ∘ σ.symm = f by ext; simp] at e
  conv_lhs => arg 2; rw [← e]
  rw [dist_run]
  let d (x : X) := f (σ x) - g (f x)
  rw [← zero_add (2 * _), ← Real.sqrt_zero]
  apply PhaseTest.dist_joint _ (t := fun x => (f x, d x)) .fst
  · intro x y r
    simpa [d] using congrArg (fun p : Y × Y => p.2 + g p.1) r
  · rw [add_zero]; exact (shannon_equiv σ f).ge
  · exact (shannon_pair_le f d).trans (add_le_add le_rfl h)

/-- Cf the analogous `Readout.read_snd`. -/
lemma read_snd (A : StateSpace) (X Y : Type) [Alphabet X] [Alphabet Y] :
    A.read (Prod.snd : X × Y → Y) 1 = (Wiring.pack (A.anchor X 0) (A.anchor Y 1)) := by
  let u (_ : X) := ()
  have eu : A.read u 1 = A.anchor X 0 := by
    rw [← A.read_zero u, ← dist_eq_zero]
    apply sq_eq_zero_iff.mp
    rw [A.dist_read_sq _ zero_le_one (le_refl 0)]
    simp [u]
  rw [← eu, ← A.read_id Y zero_le_one, ← A.read_pair _ _ zero_le_one, ← dist_eq_zero]
  have h : Refines Prod.snd (Prod.map u (@id Y)) := fun _ _ e => Prod.ext rfl e
  apply sq_eq_zero_iff.mp
  rw [A.dist_read_of_refines h zero_le_one,
    shannon_eq h (fun _ _ e => congrArg (Prod.snd (α := Unit)) e), sub_self, mul_zero]

namespace ThetaScale
variable {C₀ : ℝ} (F : ThetaScale C₀)

def highBit : Bits F.n → Bits F.hi := Bits.cut F.lo F.hi
def score : Line F.n → Line F.hi := Line.cut F.lo F.hi

lemma step_eq : F.step = F.A.read F.score 1 := by
  rw [step, DigitPhase.step, ← read_snd, F.A.run_read _ _ zero_le_one]
  rfl

lemma score_entropy : shannon F.score = width (Line F.hi) :=
  (shannon_equiv (Line.chart _ _ F.split) Prod.snd).trans (shannon_snd _ _)

lemma digital_high : Digital F.highBit := cut_digital _ _ _ F.split

theorem step_motion (γ : SL(2, ℤ)) :
    dist (run (motion F.n γ) F.step) F.step ≤ 2 * √(motionCost γ) := by
  rw [F.step_eq]
  exact drift_read _ _ _ (motion F.hi γ) (F.digital_high.motion_drift γ)

private lemma step₂_eq : F.step₂ = F.A.read (fourfold F.highBit) 1 := by
  rw [step₂, F.step_eq, ← F.A.read_pair _ _ zero_le_one]
  rfl

private lemma cost_28 : 2 * √28 ≤ 12 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt]; norm_num; norm_num

private lemma step_jitter (g : Deck) :
    dist (run (jitter F.n g) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ id ?_).trans cost_28
  exact (F.digital_high.fourfold (jitter_drift g)).mono (by norm_num)

private lemma step_basis :
    dist (run (basisPerm F.n) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ (butterfly _) ?_).trans cost_28
  exact (F.digital_high.basis_perm (fun x => x)).mono (by norm_num)

/-! ### Low digits and queries -/

def fractional (x : Bits F.n) : ℝ := (x.cut 0 F.lo).frac

lemma fractional_mem (x) : F.fractional x ∈ Set.Ico 0 1 := Bits.frac_mem _

lemma lo_le : F.lo ≤ F.n := by have := F.split; omega

lemma digital_fractional : Digital F.fractional where
  zero := by simp [fractional]
  add f g := by
    apply drift_bit 0 (-1)
    intro x
    simp only [fractional, Bits.cut_zero_eq_low F.lo_le, map_add]
    rcases Bits.frac_add (Bits.low F.lo_le (f x)) (Bits.low F.lo_le (g x)) with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma ask_eq (v y) :
    F.ask v y = F.fractional y.1 + v * F.fractional y.2 := rfl

lemma norm_fractional (x) : ‖(F.fractional x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (F.fractional_mem x).1]
  exact (F.fractional_mem x).2.le

lemma ask_norm (v y) : ‖F.ask v y‖ ≤ 1 + ‖v‖ := by
  rw [F.ask_eq]
  refine (norm_add_le ..).trans (add_le_add (F.norm_fractional _) ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_fractional _)

lemma ask_norm' {v} (hv : ‖v‖ ≤ 4) (y) : ‖F.ask v y‖ ≤ 5 :=
  (F.ask_norm v y).trans (by linarith)

lemma ask_dist (v w y) : dist (F.ask v y) (F.ask w y) ≤ dist v w := by
  rw [F.ask_eq, F.ask_eq, dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact mul_le_of_le_one_right dist_nonneg (F.norm_fractional _)

private def query (v : ℂ) : ℝ × ℝ →+ ℂ where
  toFun p := p.1 + v * p.2
  map_zero' := by simp
  map_add' := by intros; simp; ring

private lemma pay_transfer {X : Type} [Alphabet X] {x : F.A X} (hx : Lower 0 x)
    (σ : Equiv.Perm X) (f : X → ℂ) (hf : ∀ y, ‖f y‖ ≤ 5)
    (g : X → ℂ) (hg : ∀ y, ‖g y‖ ≤ 10)
    (h : Drift (f ∘ σ) g 28)
    (hm : 42 ≤ F.m)
    (hp : F.T.pay x g ≤ 2 * F.m) :
    F.T.pay (run σ x) f ≤ 4 * F.m := by
  rw [F.T.pay_run]
  let e : X → ℂ := (f ∘ σ) - g
  rw [show (fun y => f (σ y)) = e + g from (sub_add_cancel _ _).symm]
  refine (F.T.pay_add ..).trans ?_
  have he (y) : ‖e y‖ ≤ 15 := (norm_sub_le ..).trans
    ((add_le_add (hf _) (hg _)).trans (by norm_num))
  have h' : 2 * √(shannon e) ≤ 12 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans cost_28
  linarith [F.T.pay_lower_le hx he]

variable [ControlLaw]

omit [ControlLaw] in
private lemma dist_transfer (hm : 42 ≤ F.m) {v} {x : F.A (Line F.n)} (hx : F.NearOptimal v x)
    (σ : Equiv.Perm (LinePair F.n)) (hs : dist (run σ F.step₂) F.step₂ ≤ 12) :
    dist (run σ ((Wiring.pack x x))) F.step₂ ≤ F.R₂ + 4 * F.m := by
  refine (dist_triangle _ (run σ F.step₂) _).trans ?_
  rw [dist_run]
  linarith [F.pair_dist_le hx.dist_le hx.dist_le]

theorem nearOptimal_jitter (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4)
    {x : F.A (Line F.n)} (hx : F.NearOptimal v x) (g : Deck) :
    F.PairNearOptimal v v (run (jitter F.n g) ((Wiring.pack x x))) := by
  have l : Lower 0 (Wiring.pack x x : F.A (LinePair F.n)) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.fourfold (jitter_drift (n := F.n) g)).mono
    (show (4:ℝ) * (1 + 6) ≤ 28 by norm_num)
  have n (y) : ‖F.ask v y‖ ≤ 10 := (F.ask_norm' hv y).trans (by norm_num)
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ (F.step_jitter g)⟩
  · apply F.pay_transfer (X := LinePair F.n) l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.1)
      (fun _ => n _) (h.fst.map (query v)) hm
    erw [F.T.pay_left x x (F.ask v)]; linarith [hx.pay]
  · apply F.pay_transfer (X := LinePair F.n) l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.2)
      (fun _ => n _) (h.snd.map (query v)) hm
    erw [F.T.pay_right x x (F.ask v)]; linarith [hx.pay]

theorem nearOptimal_basis (hm : 42 ≤ F.m)
    {x : F.A (Line F.n)} (hx : F.NearOptimal Complex.I x) :
    F.PairNearOptimal (-Complex.I) Complex.I (run (basisPerm F.n) ((Wiring.pack x x))) := by
  have l : Lower 0 (Wiring.pack x x : F.A (LinePair F.n)) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.basis_perm (fun x => x)).mono
    (show (16 : ℝ) ≤ 28 by norm_num)
  let a (y : LinePair F.n) := F.ask Complex.I y.1
  let b (y : LinePair F.n) := F.ask Complex.I y.2
  have ni : ‖Complex.I‖ ≤ 4 := by norm_num
  have n (u : ℂ) (hu : ‖u‖ = 1) (y) : ‖(a + u • b) y‖ ≤ 10 := by
    change ‖a y + u * b y‖ ≤ _
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, hu, one_mul]
    exact (add_le_add (F.ask_norm' ni _) (F.ask_norm' ni _)).trans (by norm_num)
  have p (u : ℂ) (hu : ‖u‖ = 1) : F.T.pay (X := LinePair F.n) ((Wiring.pack x x)) (a + u • b) ≤ 2 * F.m := by
    rw [two_mul]
    refine (F.T.pay_add ..).trans (add_le_add ?_ ((F.T.pay_unit _ _ hu.le).trans ?_))
    · unfold a; erw [F.T.pay_left x x (F.ask Complex.I)]; exact hx.pay
    · unfold b; erw [F.T.pay_right x x (F.ask Complex.I)]; exact hx.pay
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ F.step_basis⟩
  · have nn : ‖-Complex.I‖ = 1 := by simp
    have nn' : ‖-Complex.I‖ ≤ 4 := by norm_num
    apply F.pay_transfer (X := LinePair F.n) l _ _ (fun _ => F.ask_norm' nn' _) _ (n _ nn) _ hm (p _ nn)
    refine (h.fst.map (query (-Complex.I))).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask (-Complex.I) (basisPerm F.n y).1 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination -(F.fractional y.2.2 : ℂ) * Complex.I_sq
  · apply F.pay_transfer (X := LinePair F.n) l _ _ (fun _ => F.ask_norm' ni _) _ (n _ Complex.norm_I)
      _ hm (p _ Complex.norm_I)
    refine (h.snd.map (query Complex.I)).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask Complex.I (basisPerm F.n y).2 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination (F.fractional y.2.2 : ℂ) * Complex.I_sq

end ThetaScale

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

def braid (x : F.A (Line F.n)) : F.A (PairBus F.n) :=
  run (pairEquiv _) (run (basisPerm _) ((Wiring.pack x x)))

lemma dist_braid (x y) : dist (F.braid x) (F.braid y) ≤ 2 * dist x y := by
  rw [braid, braid, dist_run, dist_run, two_mul]
  exact dist_pack_le ..

lemma braid_chord (x y t) :
    F.braid (chord x y t) = chord (F.braid x) (F.braid y) t := by
  unfold braid
  rw [← chord_pack, run_chord, run_chord]

lemma braid_wMap : WMap F.braid := by
  have h : WMap (fun x : F.A (Line F.n) => (Wiring.pack x x)) :=
    ⟨continuous_pack.comp (continuous_id.prodMk continuous_id),
      fun u v h => PreservesInterpolation.wMap_pack.map u u v h⟩
  exact (PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp h)

variable [ControlLaw] [DigitPhase.Facts]

theorem braid_spin (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (g : Deck) :
    dist (run (spin F.n Unit (cayley g)) (F.braid x))
      (F.braid (run (motion F.n g) x)) ≤ 200 * F.loss := by
  have e : ((GateSystem.seq (basisPerm F.n) (((GateSystem.seq (pairEquiv F.n) (spin F.n Unit (cayley g)))))) : (GateSystem.Gate (LinePair F.n) (PairBus F.n))) =
      (GateSystem.seq (jitter F.n g) (((GateSystem.seq (couple F.n g) (((GateSystem.seq (basisPerm F.n) (pairEquiv F.n)))))))) := by
    refine Equiv.ext fun y => ?_
    change spin _ Unit _ (pairEquiv _ (basisPerm F.n y)) =
      pairEquiv _ (basisPerm _ (couple _ g (jitter _ g y)))
    rw [jitter_eq, pairEquiv_wing]
  have p : (Wiring.pack (run (motion F.n g) x) (run (motion F.n g) x)) =
      run (couple F.n g) ((Wiring.pack x x)) := (run_par (motion F.n g) (motion F.n g) x x).symm
  rw [braid, braid, p, ← run_seq, ← run_seq, e, run_seq, run_seq, run_seq,
    dist_run, dist_run, dist_run]
  exact (F.nearOptimal_jitter hm hv hx g).close (hx.pair hx) hv hv

theorem braid_brush (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (p : BoundaryRotation Deck) :
    dist (p.run (fun g => run (spin F.n Unit (cayley g))) (F.braid x))
      (F.braid (p.run (fun g => run (motion F.n g)) x)) ≤ 200 * F.loss := by
  let u := p.boundary (fun g => run (motion F.n g)) x
  let b : C(Circle, F.A (PairBus F.n)) :=
    ⟨_, F.braid_wMap.continuous.comp u.continuous⟩
  rw [BoundaryRotation.run, BoundaryRotation.run, F.braid_wMap.map u b (fun _ => rfl)]
  refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le (by linarith [F.loss₀])).mpr fun z => ?_
  change dist _ (F.braid (u z)) ≤ _
  dsimp only [u]
  rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply, F.braid_chord]
  refine (dist_chord_le ..).trans ?_
  rw [dist_self, mul_zero, zero_add]
  exact (mul_le_of_le_one_left dist_nonneg (p.a z).2.2).trans (F.braid_spin hm hv hx _)

end ThetaScale

theorem ThetaTransport.of_estimates [StateSpace.Facts] [DigitPhase.Facts] (h : SingleReturn) : ThetaTransport := by
  intro C₀ hC₀ S hS
  obtain ⟨C, hC, e⟩ := h C₀ hC₀ S hS
  obtain ⟨B, hB, s⟩ := ThetaScale.spark_nearOptimal C₀
  refine ⟨200 + B + 2 * C, by linarith, ?_⟩
  intro F hr
  obtain ⟨x, hx⟩ := e F (hr.mono (by linarith))
  have hm : 42 ≤ F.m := by linarith [hr.m]
  refine ⟨fun a => F.braid (x a), ?_, ?_⟩
  · specialize s F (by linarith [hr.m])
    have n := (s false).pair (s true)
    rw [twist_true, twist_false, Complex.conj_I] at n
    dsimp only
    rw [ThetaScale.seed, ThetaScale.braid, dist_run]
    refine (n.close (F.nearOptimal_basis hm (hx.nearOptimal regionI)) (by norm_num) (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) F.loss₀.le
  · intro ε a b p r
    refine (dist_triangle ..).trans
      ((add_le_add (F.braid_brush hm a.2.1 (hx.nearOptimal a) p) ((F.dist_braid ..).trans
        (mul_le_mul_of_nonneg_left (hx.transport r) (by norm_num)))).trans ?_)
    have g := mul_nonneg (eps_nonneg r) F.R₀.le
    have hb : 0 ≤ B := by linarith
    linarith only [g, mul_nonneg hb (add_nonneg F.loss₀.le g)]

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Packing
section

/-!
# Packing in a modular chart

Low digits determine the elliptic coordinate at the selected scale.
The packing index records the exit displacement used to estimate the
phase and the step after the deck action.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit EllipticTwist DiskExit PhaseTest
open scoped MatrixGroups UpperHalfPlane

/-! ### Splitting the label at the focus -/

variable {C₀ : ℝ} (F : ThetaScale C₀)

theorem focus_exists :
    ∃ p : ℕ, ((2:ℝ)^p)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^p)^2 := by
  obtain ⟨p,x,y⟩ := exists_nat_pow_near F.k₁ (show (1:ℝ) < 2^2 by norm_num)
  rw [pow_succ, mul_comm, pow_right_comm] at y
  rw [pow_right_comm] at x
  exact ⟨p,x, by linarith⟩

def zoom : ℕ := F.focus_exists.choose
def alpha : ℂ := (2^F.zoom)⁻¹

theorem zoom_sq : ((2:ℝ)^F.zoom)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^F.zoom)^2 :=
  F.focus_exists.choose_spec

lemma alpha_one : ‖F.alpha‖ ≤ 1 := by
  simp [alpha]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma alpha_sq : ‖F.alpha‖^2 * F.k ≤ 4 := by
  simp [alpha]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr F.zoom_sq.2

lemma zoom_lo : F.zoom ≤ F.lo :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≠ 0)).trans
      (F.zoom_sq.1.trans F.lk))

lemma zoom_cost : 2 * F.zoom * Real.log 2 ≤ Real.log F.k := by
  simpa [Real.log_pow, mul_assoc] using Real.log_le_log (by positivity) F.zoom_sq.1

def focus := F.lo - F.zoom
def coarse := F.zoom + F.hi

lemma focus_add : F.focus + F.zoom = F.lo :=
  Nat.sub_add_cancel F.zoom_lo

lemma split_focus : F.n = F.focus + F.coarse := by
  rw [coarse, ← add_assoc, F.focus_add]; exact F.split

abbrev PackingIndex := Screen F.focus
abbrev Book := F.PackingIndex × Screen F.coarse

def bind : Line F.n ≃ F.Book :=
  (axis F.n).toEquiv.trans (Chip.chart _ _ F.split_focus _)

def view (γ : SL(2, ℤ)) : F.Book ≃ Line F.n :=
  F.bind.symm.trans (motion F.n γ)

/-! ### The midpoint offset
For the low glyph use physical coordinate in half-shifted units
to ensure off lattice. -/

def level := 2^(F.focus+1)

def spot (g : F.PackingIndex) : Row := fun i => ((g i).val + 1/2) / 2^F.focus

lemma level_pos : 0 < F.level := pow_pos (by decide) _

lemma spot_level (g) : Level F.level (F.spot g) := by
  refine ⟨fun i => 2 * ((g i).val : ℤ) + 1, ?_⟩
  ext i
  simp [inc, spot, level, pow_succ]
  field_simp

lemma spot_off (g) : Off (F.spot g) := by
  intro n h
  have h0 := congrFun h 0
  simp only [spot, inc] at h0
  have b : 2 * ((g 0).val : ℝ) + 1 = 2 * ((n 0 : ℝ) * 2^F.focus) := by
    field_simp at h0
    linarith
  have z : 2 * ((g 0).val : ℤ) + 1 = 2 * (n 0 * 2^F.focus) := by exact_mod_cast b
  omega

def location (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) : ℂ :=
  arg v (move γ (F.spot g))

def inspect (γ : SL(2, ℤ)) (v : ℂ) : F.Book → ℂ :=
  F.ask v ∘ F.view γ

def index (γ : SL(2, ℤ)) : F.Book → Line F.hi :=
  F.score ∘ F.view γ

/-! ### Lift calculus -/

private def reprInt {n} (x : Screen n) : IntRow := fun i => (x i).val

private lemma digit_repr {n} (x : Screen n) : digit n (reprInt x) = x := by
  ext; simp [digit, reprInt]

private lemma digit_sub (n) (x y : IntRow) :
    digit n (x - y) = digit n x - digit n y := by
  ext; simp [digit]

private lemma digit_zero_iff (n) (x : IntRow) :
    digit n x = 0 ↔ ∃ z, x = (2^n : ℕ) • z := by
  constructor
  · intro h
    have d (i) : ∃ z : ℤ, x i = ((2^n : ℕ) : ℤ) * z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose z hz using d
    exact ⟨z, by ext; rw [hz, Pi.smul_apply, nsmul_eq_mul]⟩
  · rintro ⟨z,rfl⟩
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ⟨z i, by rw [Pi.smul_apply, nsmul_eq_mul]⟩

private lemma digit_iff {n} (x : IntRow) (y : Screen n) :
    digit n x = y ↔ ∃ z, x = (2^n : ℕ) • z + reprInt y := by
  simp_rw [← sub_eq_iff_eq_add, ← digit_zero_iff, digit_sub, digit_repr, sub_eq_zero]

private lemma digit_joint {a b n} (h : n = a + b) (y : Screen a × Screen b)
    (w : IntRow) :
    digit n w = (Chip.chart _ _ h _).symm y ↔
      ∃ H, digit b H = y.2 ∧ w = reprInt y.1 + (2^a : ℕ) • H := by
  have s : reprInt ((Chip.chart _ _ h _).symm y) =
      reprInt y.1 + (2^a : ℕ) • reprInt y.2 := by
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [reprInt]
    exact_mod_cast Bits.chart_symm_val _ _ h (y.1 i, y.2 i)
  rw [digit_iff, s]
  simp_rw [digit_iff]
  rw [h, pow_add]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨z,rfl⟩, ?_⟩
    rw [mul_smul, smul_add]; abel
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨z,?_⟩
    rw [mul_smul, smul_add]; abel

/-- Express query on a line in an arbitrary lift; the discarded part
is itself a lift of the high score. -/
private lemma lift_score (v : ℍ) (x : Line F.n)
    (w : IntRow) (hw : digit F.n w = axis F.n x) :
    ∃ H, digit F.hi H = axis F.hi (F.score x) ∧
      lat v w = 2^F.lo * (F.ask v x + lat v H) := by
  let s := Chip.chart _ _ F.split (Fin 2)
  let y := s (axis F.n x)
  obtain ⟨H, h, m⟩ := (digit_joint F.split y w).mp
    (hw.trans (s.symm_apply_apply _).symm)
  have hs : y.2 = axis F.hi (F.score x) := by
    ext i; fin_cases i <;> rfl
  refine ⟨H, h.trans hs, ?_⟩
  have a : F.ask v x = (y.1 1).frac + v * (y.1 0).frac := by
    rw [ask_eq, fractional, fractional,
      Bits.cut_zero_eq_low F.lo_le, Bits.cut_zero_eq_low F.lo_le]
    rfl
  have l : lat v (reprInt y.1) = 2^F.lo * F.ask v x := by
    simp [lat, arg, inc, reprInt, a, Bits.frac]
    field_simp; ring
  rw [m, lat_add, lat_nsmul, l]
  push_cast
  rw [mul_add]

private lemma lift_motion {n} (γ : SL(2, ℤ)) (x : Line n)
    (w : IntRow) (hw : digit n w = axis n x) :
    digit n (shift γ w) = axis n (motion n γ x) := by
  rw [axis_motion, ← hw]
  ext
  simp [shift, digit, Matrix.mulVec, dotProduct]

private lemma move_nsmul (γ : SL(2, ℤ)) (p : Row) (n : ℕ) :
    move γ (n • p) = n • move γ p := by
  simp only [move, Matrix.mulVec_smul]

private def half : Row := fun _ => 1/2

private lemma repr_lat (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) :
    arg v (move γ (inc (reprInt g))) =
      2^F.focus * F.location γ v g - arg v (move γ half) := by
  have e : inc (reprInt g) + half = (2^F.focus : ℕ) • F.spot g := by
    ext
    rw [Pi.add_apply, Pi.smul_apply]
    simp [inc, reprInt, half, spot]
    field_simp
  rw [eq_sub_iff_add_eq, ← arg_add, ← move_add, e, move_nsmul, arg_nsmul]
  push_cast
  rfl

private lemma lift_from_reticle (γ : SL(2, ℤ)) (v : ℍ) (y : F.Book)
    (j : F.PackingIndex → IntRow) (r : IntRow)
    (hr : digit F.coarse r = reticle F.coarse γ j y) :
    ∃ w, digit F.n w = axis F.n (F.view γ y) ∧
      lat v w =
        2^F.focus * (F.location γ v y.1 + lat v (shift γ r) - lat v (j y.1)) -
          arg v (move γ half) := by
  let b := r - shift γ⁻¹ (j y.1)
  have hb : digit F.coarse b = y.2 := by
    unfold b
    rw [digit_sub, hr, reticle, add_sub_cancel_right]
  let m := reprInt y.1 + (2^F.focus : ℕ) • b
  have hm : digit F.n m = axis F.n (F.bind.symm y) := by
    exact ((digit_joint F.split_focus y m).mpr ⟨b,hb,rfl⟩).trans
      ((axis F.n).apply_symm_apply _).symm
  refine ⟨shift γ m, lift_motion γ _ m hm, ?_⟩
  rw [lat, ← move_inc]
  unfold m b
  rw [inc_add, inc_nsmul, move_add, move_nsmul, arg_add, arg_nsmul, repr_lat,
    sub_eq_add_neg r, inc_add, inc_neg, move_add, move_neg, move_inc _ r, arg_add,
    arg_neg, ← move_inc γ⁻¹, ← move_mul, mul_inv_cancel, move_one]
  unfold lat
  push_cast
  ring

/-! ### DiskExit coding -/

private def landing (γ : SL(2, ℤ)) (v : ℍ) :=
  latticeCorrection v (F.location γ v) F.alpha Prod.fst (F.inspect γ v)

private def centered (γ : SL(2, ℤ)) (v : ℍ) (s : Screen F.coarse) : ℂ :=
  (2^F.focus * lat v (shift γ (reprInt s)) - arg v (move γ half)) / 2^F.lo

/-- A knot statistic determines the continued query up to lattice; the
lattice ambiguity, in turn, gives the step reading after moving the label.
No smallness of the actual moved coordinates is required. -/
private lemma landing_class (γ : SL(2, ℤ)) (v : ℍ)
    (j : F.PackingIndex → IntRow) (y : F.Book) :
    ∃ H, digit F.hi H = axis F.hi (F.index γ y) ∧
      F.landing γ v j y = F.centered γ v (reticle F.coarse γ j y) - lat v H := by
  obtain ⟨w, hw, a⟩ := F.lift_from_reticle γ v y j _ (digit_repr _)
  obtain ⟨H,h,b⟩ := F.lift_score v _ w hw
  refine ⟨H,h,?_⟩
  have e : 2^F.lo * F.alpha = (2:ℂ)^F.focus := by
    rw [alpha, ← F.focus_add, pow_add]
    field_simp
  simp only [landing, latticeCorrection, inspect, Function.comp_apply, centered]
  rw [eq_sub_iff_add_eq, eq_div_iff (pow_ne_zero F.lo (by norm_num : (2:ℂ) ≠ 0))]
  linear_combination a - b + (lat v (j y.1) - F.location γ v y.1) * e

lemma index_entropy (γ : SL(2, ℤ)) :
    shannon (F.index γ) = width (Line F.hi) :=
  (shannon_equiv (F.view γ) F.score).trans F.score_entropy

theorem code (γ : SL(2, ℤ)) {v : ℍ} (hv : 1/2 ≤ v.im) :
    LatticeCode v (F.location γ v) F.alpha Prod.fst
      (reticle F.coarse γ) (F.index γ) (F.inspect γ v) (Real.log F.k) where
  packed j := by
    change FiberSeparated _ (F.landing γ v j) _
    intro x y h
    obtain ⟨H,-,a⟩ := F.landing_class γ v j x
    obtain ⟨K,-,b⟩ := F.landing_class γ v j y
    rw [a,b,h,dist_sub_left]
    exact fun hn => lat_sep hv (by rintro rfl; exact hn rfl)
  refines j := by
    intro x y h
    obtain ⟨H,m,a⟩ := F.landing_class γ v j x
    obtain ⟨K,n,b⟩ := F.landing_class γ v j y
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply (axis F.hi).injective
    rw [← m, ← n]
    by_cases e : H = K
    · rw [e]
    · change F.landing γ v j x = F.landing γ v j y at h₂
      rw [a,b,h₁,sub_right_inj] at h₂
      have s := lat_sep hv e
      rw [h₂, dist_self] at s
      norm_num at s
  entropy j := by
    rw [F.index_entropy, Line.width_eq]
    refine (shannon_le_target _).trans ?_
    rw [Chip.width_eq, Nat.card_fin, coarse]
    push_cast
    linarith [F.zoom_cost]

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Transport
section

/-!
# Theta transport in a modular chart

An approximate minimizer for the theta distance yields a near-optimal
state at the target. The logarithmic precision on successful exit arcs
is proportional to Y + n, where Y bounds the height and n counts digits.
A second moment estimate controls the cost of the exceptional arcs.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit CAT EllipticTwist DiskExit PhaseTest Real StateSpace Metric MeasureTheory
open scoped MatrixGroups UpperHalfPlane

variable {C₀ : ℝ} (F : ThetaScale C₀)

def swing (γ : SL(2, ℤ)) : F.A (Line F.n) → F.A (Line F.n) :=
  run (motion F.n γ)

def Near (v : ℍ) (a : CompactRegion) : Prop :=
  ‖(v : ℂ) - (a.1 : ℂ)‖ ≤ Real.exp (-F.H)

lemma radius_small {L : ℝ} (h : 8 * F.k ≤ L) :
    Real.exp (-L) ≤ 1/8 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [F.k₁, add_one_le_exp L])

lemma radius_exit {L : ℝ} (h : 8 * F.k ≤ L) :
    ‖F.alpha‖ * 2 * Real.exp (-L) ≤ Real.exp (-4 * F.k) := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← exp_add]
  linarith [F.alpha_one, F.k₁, add_one_le_exp (-4 * F.k + L)]

namespace Near

variable {F : ThetaScale C₀} {v : ℍ} {a : CompactRegion} (h : F.Near v a)
include h

lemma norm : ‖(v : ℂ)‖ ≤ 5 :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (le_trans h (F.radius_small F.kH)) a.2.1).trans (by norm_num))

lemma high : v.im ≤ 5 := (Complex.im_le_norm _).trans h.norm

lemma tile (hy : 5 ≤ F.Y) : InTile F.Y v := by
  refine ⟨?_, h.high.trans hy, (Complex.abs_re_le_norm _).trans h.norm⟩
  have d : |(v:ℂ).im - (a.1:ℂ).im| ≤ 1/8 :=
    (Complex.abs_im_le_norm ((v:ℂ) - (a.1:ℂ))).trans
      (le_trans h (F.radius_small F.kH))
  change |v.im - a.1.im| ≤ _ at d
  linarith [a.2.2, (abs_le.mp d).1]

lemma inspect (γ y) :
    ‖F.inspect γ a.1 y - F.inspect γ v y‖ ≤ Real.exp (-4 * F.k) := by
  rw [← dist_eq_norm, dist_comm]
  refine (F.ask_dist ..).trans ?_
  rw [dist_eq_norm]
  exact le_trans h (exp_le_exp.mpr (by linarith [F.k₀, F.kH]))

end Near

/-- Convenient piece of the proxy behaviour, including
low-distance witnesses in modular charts. -/
structure ThetaApproximation where
  D : ℍ → F.A (Line F.n) → ℝ
  upper (τ) (x y) : D τ x ≤ D τ y + dist y x
  lower (τ) (x y) : dist x y ≤ D τ x + D τ y
  disk (t : ℂ → ℍ) (hol : AnalyticOnNhd ℂ (fun z => (t z : ℂ)) (closedBall 0 1))
      (u : C(Circle, F.A (Line F.n))) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
    D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
  look (τ : ℍ) (γ : SL(2, ℤ)) (h : InTile F.Y (γ • τ)) :
    ∃ x, D τ x ≤ F.m ∧ dist (F.swing γ x) F.step ≤ 100 * F.R ∧
      ∀ a : CompactRegion, F.Near (γ • τ) a → F.NearOptimal a.1 (F.swing γ x)

/-! ### Cost estimates -/

lemma m_le_k : F.m ≤ F.k := F.m_le.trans F.R_le_k

lemma k_le_total : F.k ≤ F.Y + F.n :=
  F.kY.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma Room.poly {F : ThetaScale C₀} (h : F.Room 1) :
    F.Y + F.n ≤ F.k ^ 2 := by
  rw [sq]
  simpa only [one_mul] using le_trans h (mul_le_mul_of_nonneg_left F.m_le_k F.k₀.le)

private lemma tariff_bound {v : ℍ} (hv : v.im ≤ F.Y) :
    EllipticTwist.tariff v F.coarse F.level + F.k ≤ 8 * (F.Y + F.n) := by
  unfold EllipticTwist.tariff level
  push_cast
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  have s : (F.n : ℝ) = F.focus + F.coarse := by exact_mod_cast F.split_focus
  have h : Real.log 2 ≤ 1 :=
    (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith [F.kY, F.k₁, mul_le_of_le_one_right (by positivity : 0 ≤ (F.focus : ℝ) + 1) h]

/-- Choose log precision for proxy fee constant `J` and
exit moment constant `E`. -/
private lemma precision {J E p : ℝ} (hj : 0 ≤ J) (he : 0 ≤ E)
    (hJ : 8 * J ≤ p) (hE : 8 * E ≤ p) (hp : 8 ≤ p) (hr : F.Room (p^2))
    {v : ℍ} (hv : v.im ≤ F.Y) :
    ∃ L : ℝ,
      8 * F.k ≤ L ∧
      J * (EllipticTwist.tariff v F.coarse F.level + F.k) ≤ L ∧
      J * (L / F.k + 1) ≤ F.m ∧
      ‖F.alpha‖^2 * (E * v.im * (v.im + L)) ≤ v.im * F.m := by
  let L := p * (F.Y + F.n)
  have t := F.k_le_total
  have l : 8 * F.k ≤ L := mul_le_mul hp t F.k₀.le (by linarith)
  have l₀ : 0 ≤ L := by linarith [F.k₀]
  have pl : p * L ≤ F.k * F.m := by
    unfold L; rw [← mul_assoc, ← sq]; exact hr
  have tp := F.k₀.le.trans t
  refine ⟨L, l, ?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (F.tariff_bound hv) hj).trans ?_
    rw [← mul_assoc, mul_comm J]
    exact mul_le_mul_of_nonneg_right hJ tp
  · have tk : F.k ≤ L := by linarith [F.k₀]
    rw [div_add_one F.k₀.ne', ← mul_div_assoc, div_le_iff₀ F.k₀, mul_comm F.m]
    refine le_trans ?_ pl
    linarith only [mul_le_mul_of_nonneg_left tk hj,
      mul_le_mul_of_nonneg_right (show 2 * J ≤ p by linarith) l₀]
  · have vi := v.im_pos
    have vl : v.im ≤ L :=
      (hv.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
        (le_mul_of_one_le_left tp (by linarith))
    apply le_of_mul_le_mul_right _ F.k₀
    calc
      _ = v.im * (‖F.alpha‖^2 * F.k * E * (v.im + L)) := by ring
      _ ≤ v.im * (4 * E * (L + L)) := by
        have := F.alpha_sq
        gcongr
      _ = v.im * (8 * E * L) := by ring
      _ ≤ v.im * (F.k * F.m) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hE l₀).trans pl) vi.le
      _ = _ := by ring

private lemma pass_bound {p K B w : ℝ} (hk : 1 ≤ K)
    (hK : 4 * K ≤ p) (hr : F.Room (p^2))
    (hw : w ≤ 1) (hm : ‖F.alpha‖^2 * B ≤ 5 * F.m) :
    K * √(1 + ‖F.alpha‖^2 * B + w) ≤ F.m := by
  have k₀ : 0 ≤ K := by linarith
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (show _ ≤ 16 * F.m by linarith [F.m₁])) k₀).trans ?_
  apply le_of_sq_le_sq _ F.m₀.le
  rw [mul_pow, Real.sq_sqrt (by linarith [F.m₀])]
  have h := (pow_le_pow_left₀ (by positivity) hK 2).trans hr.m
  linarith only [mul_le_mul_of_nonneg_right h F.m₀.le]

private lemma rough_cost {w : ℝ} (hw : w ≤ 1) :
    F.R + 32 * √(1 + Real.log (F.k ^ 3) + w) ≤ 100 * F.R := by
  have b : √(1 + Real.log (F.k ^ 3) + w) ≤ 3 * F.R := by
    rw [Real.sqrt_le_iff, Real.log_pow, ← F.R_sq]
    push_cast
    constructor <;> nlinarith [F.R₁]
  linarith [F.R₀]

private lemma port_rough (hr : F.Room 8) (γ : SL(2, ℤ))
    {v : ℍ} (hv : InTile F.Y v)
    {r B ε : ℝ} (P : SimultaneousExit F.PackingIndex v r (F.location γ v) B ε)
    (small : ‖F.alpha‖ * 2 * r ≤ exp (-4 * F.k))
    (hm : ‖F.alpha‖^2 * B ≤ v.im * F.m) (hw : width F.Book * ε ≤ 1) :
    dist (portrait F.A F.coarse γ P) (F.A.read (F.index γ) 1) ≤ 100 * F.R := by
  have hk : 8 ≤ F.k := hr.m.trans F.m_le_k
  have vi : v.im ≤ F.k ^ 2 := hv.2.1.trans <|
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (hr.mono (by norm_num : (1 : ℝ) ≤ 8)).poly
  have k₃ := one_le_pow₀ (n := 3) F.k₁
  refine ((F.code γ hv.1).rough F.A P k₃ ?_ ?_ ?_).trans (F.rough_cost hw)
  · exact small.trans ((exp_le_one_iff.mpr (by linarith)).trans k₃)
  · intro y
    refine (F.ask_norm (v:ℂ) _).trans ?_
    have hn : ‖(v:ℂ)‖ ≤ 5 + v.im :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hv.2.2
        (abs_of_pos v.im_pos).le)
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg F.k)]
  · refine hm.trans ((mul_le_mul vi F.m_le_k F.m₀.le (sq_nonneg _)).trans ?_)
    rw [← pow_succ]
    exact le_self_pow₀ k₃ (by decide)

private lemma view_dist (γ : SL(2, ℤ)) (x : F.A F.Book) :
    dist (run (F.view γ) x) F.step = dist x (F.A.read (F.index γ) 1) := by
  have i : F.index γ ∘ (F.view γ).symm = F.score := by funext; simp [index]
  have e : run (F.view γ) (F.A.read (F.index γ) 1) = F.step := by
    rw [F.step_eq, F.A.run_read _ _ zero_le_one, i]
  rw [← e, dist_run]

private lemma choose_eps (a b : ℝ) : ∃ ε > 0, a * ε ≤ 1 ∧ b * ε ≤ 1 := by
  obtain ⟨ε, h, hh⟩ := exists_pos_mul_lt zero_lt_one (max a b)
  exact ⟨ε, h, (mul_le_mul_of_nonneg_right (le_max_left ..) h.le).trans hh.le,
    (mul_le_mul_of_nonneg_right (le_max_right ..) h.le).trans hh.le⟩

/-! ### Construction -/

theorem lens_available [ControlLaw]
    (he : Elliptic) (hp : HasComparison) (hk : CenterEstimate)
    (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, ∀ G : ThetaScale c, G.Room C → Nonempty G.ThetaApproximation := by
  obtain ⟨E, he, exit⟩ := he
  obtain ⟨J, hj, proxies⟩ := hp c hc
  obtain ⟨K, hk, pass⟩ := hk c hc
  let p := 8 * (1 + E + J + K)
  have hp : 8 ≤ p := by unfold p; linarith
  have hJ : 8 * J ≤ p := by unfold p; linarith
  have hE : 8 * E ≤ p := by unfold p; linarith
  have hK : 4 * K ≤ p := by unfold p; linarith
  refine ⟨p^2, ?_⟩
  intro G hr
  obtain ⟨z⟩ := proxies _ _ G.T G.coarse G.level G.PackingIndex G.spot
    G.level_pos G.spot_off G.spot_level
  refine ⟨⟨fun τ x => z.D τ (run G.bind x), ?_, ?_, ?_, ?_⟩⟩
  · intro τ x y
    simpa only [dist_run] using z.upper τ (run G.bind x) (run G.bind y)
  · intro τ x y
    simpa only [dist_run] using z.lower τ (run G.bind x) (run G.bind y)
  · intro t hol u
    let u' : C(Circle, G.A G.Book) :=
      ⟨_, (continuous_run G.bind).comp u.continuous⟩
    rw [(PreservesInterpolation.wMap_run G.bind).map u u' (fun _ => rfl)]
    exact z.disk t hol.continuousOn (hol.differentiableOn.mono ball_subset_closedBall) u'
  intro τ γ hv
  have j : 0 ≤ J := zero_le_one.trans hj
  obtain ⟨L,hl,hL,hp',hm⟩ := G.precision j he.le hJ hE hp hr hv.2.1
  have l : 0 ≤ L := (mul_nonneg (by norm_num) G.k₀.le).trans hl
  obtain ⟨ε,hε,hw,hw'⟩ := choose_eps (width G.Book) (√(width G.PackingIndex))
  have disks := exit (γ • τ) hv.1 _ (exp_pos (-L))
  rw [log_exp, abs_neg, abs_of_nonneg l] at disks
  obtain ⟨P⟩ := disks.cast hv.1 (exp_pos _) (G.radius_small hl) (G.location γ (γ • τ)) hε
  let y := portrait G.A G.coarse γ P
  refine ⟨run G.bind.symm y, ?_, ?_⟩
  · have e : run G.bind (run G.bind.symm y) = y := run_inv G.bind.symm y
    rw [e]
    exact (z.exacting τ γ hv.1 hL P).trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') j).trans hp')
  have eq : G.swing γ (run G.bind.symm y) = run (G.view γ) y :=
    (run_seq G.bind.symm (motion G.n γ) y).symm
  rw [eq, G.view_dist]
  have rs := G.radius_exit hl
  refine ⟨G.port_rough (hr.mono (by nlinarith only [hp])) γ hv P rs hm hw, ?_⟩
  intro a ha
  obtain ⟨lo, d, fee⟩ := pass G.T (G.code γ hv.1) P rs (G.inspect γ a.1)
    (fun _ => (G.ask_norm' a.2.1 _).trans (by norm_num))
    (ha.inspect γ)
  have b := G.pass_bound hk hK hr hw
    (hm.trans (mul_le_mul_of_nonneg_right ha.high G.m₀.le))
  refine ⟨lo.run _, ?_, ?_⟩
  · rw [G.T.pay_run]; exact fee.trans b
  · rw [G.view_dist]; exact d.trans (add_le_add le_rfl b)

/-! ### Return disks -/

lemma dist_swing (γ : SL(2, ℤ)) (x y) :
    dist (F.swing γ x) (F.swing γ y) = dist x y := dist_run ..

lemma swing_one (x) : F.swing 1 x = x := by
  rw [swing, map_one]
  exact run_id x

lemma swing_mul (γ δ) (x) : F.swing (γ * δ) x = F.swing γ (F.swing δ x) := by
  rw [swing, map_mul]
  exact run_seq (motion F.n δ) (motion F.n γ) x

lemma step_cold (hr : F.Room 1) :
    dist F.step (F.A.anchor _ 0) ≤ 2 * F.k := by
  have n : (F.n : ℝ) ≤ F.k ^ 2 :=
    (le_add_of_nonneg_left F.Y₀.le).trans hr.poly
  apply le_of_sq_le_sq _ (by linarith [F.k₀])
  rw [F.step_eq, ← F.A.read_zero F.score, F.A.dist_read_sq _ zero_le_one le_rfl,
    sub_zero, one_pow, one_mul]
  refine (shannon_le_width F.score).trans ?_
  rw [Line.width_eq]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg F.n)]

lemma NearOptimal.step_rough {F : ThetaScale C₀} {v x} (hx : F.NearOptimal v x) :
    dist x F.step ≤ 2 * F.R :=
  hx.dist_le.trans (by linarith [F.m_le])

lemma nearOptimal_swing (hr : F.Room 1) {v x} (hx : F.NearOptimal v x) (γ) :
    dist (F.swing γ x) x ≤ 8 * F.k := by
  let y := F.A.anchor (Line F.n) 0
  have e : F.swing γ y = y := F.A.run_anchor _ _
  have b : dist x y ≤ 4 * F.k :=
    (dist_triangle ..).trans ((add_le_add hx.step_rough (F.step_cold hr)).trans
      (by linarith [F.R_le_k]))
  refine (dist_triangle_right _ _ y).trans ?_
  have s := F.dist_swing γ x y
  rw [e] at s
  rw [s]
  linarith

namespace ThetaApproximation

variable {F : ThetaScale C₀} (l : F.ThetaApproximation)

include l

lemma exists_nearOptimal (hy : 5 ≤ F.Y) (a : CompactRegion) : ∃ x, F.NearOptimal a.1 x := by
  have h : F.Near ((1 : SL(2, ℤ)) • a.1) a := by
    rw [one_smul, Near, sub_self, norm_zero]; exact (exp_pos _).le
  obtain ⟨x,-,-,e⟩ := l.look _ _ (h.tile hy)
  exact ⟨_, e a h⟩

/-- Rough tile control for bad arcs. -/
lemma poor (τ : ℍ) (δ g : SL(2, ℤ))
    (cost : 2 * √(motionCost δ) ≤ F.R)
    (ht : InTile F.Y (δ • g⁻¹ • τ))
    {v x} (hx : F.NearOptimal v x) :
    l.D τ (F.swing g x) ≤ 104 * F.R := by
  rw [← mul_smul] at ht
  obtain ⟨y,hy,d,-⟩ := l.look _ _ ht
  have s : dist (F.swing δ F.step) F.step ≤ F.R :=
    (F.step_motion δ).trans cost
  have u : dist (F.swing δ x) F.step ≤ 3 * F.R := by
    refine (dist_triangle _ (F.swing δ F.step) _).trans ?_
    rw [F.dist_swing]; linarith [hx.step_rough]
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing (δ * g⁻¹), ← F.swing_mul, inv_mul_cancel_right]
  refine (add_le_add hy ((dist_triangle_right ..).trans (add_le_add d u))).trans ?_
  linarith [F.m_le]

variable [ControlLaw] [DigitPhase.Facts]

/-- On good arcs, use NearOptimal uniqueness. -/
lemma good (hy : 5 ≤ F.Y) (τ : ℍ) (g : SL(2, ℤ))
    {a : CompactRegion} (h : F.Near (g⁻¹ • τ) a) {x} (hx : F.NearOptimal a.1 x) :
    l.D τ (F.swing g x) ≤ 201 * F.loss := by
  obtain ⟨y,e,-,k⟩ := l.look _ _ (h.tile hy)
  refine (l.upper τ _ y).trans ?_
  rw [← F.dist_swing g⁻¹, ← F.swing_mul, inv_mul_cancel, F.swing_one]
  linarith [F.m_loss, (k a h).close hx a.2.1]

open Return

theorem transport (hr : F.Room 1) (hy : 5 ≤ F.Y)
    {S : Set SL(2, ℤ)} (cost : ∀ δ ∈ S, 2 * √(motionCost δ) ≤ F.R)
    {ε a b p} (r : TileReturn S F.H F.Y ε a b p)
    {x y} (hx : F.NearOptimal a.1 x) (hy' : F.NearOptimal b.1 y) :
    dist (p.run (fun g => F.swing g) x) y ≤ 500 * (F.loss + ε * F.R) := by
  let u := p.boundary (fun g => F.swing g) x
  have center : l.D (r.τ 0) y ≤ 201 * F.loss := by
    have h := l.good hy (r.τ 0) 1 (by rw [inv_one, one_smul]; exact r.center) hy'
    rwa [F.swing_one] at h
  have disk := l.disk r.τ r.hol u
  have q : CircleIntegralBound r.q ε := ⟨r.q.continuous, r.mean⟩
  have c : 0 ≤ 216 * F.R := by linarith [F.R₀]
  have bnd := (CircleIntegralBound.const (201 * F.loss)).add (q.mul c)
  suffices h : l.D (r.τ 0) (wCenter u) ≤ 201 * F.loss + 216 * F.R * ε by
    refine (l.lower (r.τ 0) (wCenter u) y).trans ((add_le_add h center).trans ?_)
    linarith only [F.loss₀, mul_nonneg F.R₀.le (eps_nonneg r)]
  refine disk.2.trans (bnd.smaller disk.1 ?_).le
  intro z
  rw [show u z = chord x (F.swing (p.g z) x) (p.a z) from rfl]
  rcases lt_or_ge (r.q z) (1/2) with h|h
  · obtain ⟨a1, near⟩ := r.good z h
    rw [a1, chord_one]
    exact (l.good hy _ _ near hx).trans
      (le_add_of_nonneg_right (mul_nonneg c (r.nonneg z)))
  refine (l.upper _ _ (F.swing (p.g z) x)).trans ?_
  obtain ⟨δ, hδ, tile⟩ := r.tile z
  have dist : dist (F.swing (p.g z) x) (chord x (F.swing (p.g z) x) (p.a z))
      ≤ 8 * r.q z := by
    by_cases one : p.a z = 1
    · rw [one, chord_one, dist_self]; linarith
    rw [dist_comm, dist_chord_right, dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ (p.a z).2.1)).trans
      ((F.nearOptimal_swing hr hx (p.g z)).trans (mul_le_mul_of_nonneg_left
        (F.kY.trans (r.smooth z one)) (by norm_num)))
  refine (add_le_add (l.poor _ δ (p.g z) (cost δ hδ) tile hx) dist).trans ?_
  linarith only [F.loss₀, mul_le_mul_of_nonneg_left h F.R₀.le,
    mul_le_mul_of_nonneg_right F.R₁ (r.nonneg z)]

end ThetaApproximation

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

theorem SingleReturn.of_estimates [StateSpace.Facts] [DigitPhase.Facts]
    (he : DiskExit.Elliptic) (hp : EllipticTwist.HasComparison) (hk : PhaseTest.CenterEstimate) : SingleReturn := by
  intro c hc S hs
  obtain ⟨B,hB⟩ := ThetaScale.lens_available he hp hk c hc
  obtain ⟨J,hJ⟩ := (hs.image (fun δ => 2 * √(motionCost δ))).bddAbove
  let C := max 500 (max B J)
  have t : 500 ≤ C := le_max_left ..
  refine ⟨C, by linarith, ?_⟩
  intro F hr
  have cb : B ≤ C := le_max_of_le_right (le_max_left ..)
  have cj : J ≤ C := le_max_of_le_right (le_max_right ..)
  have r := hr.mono (by linarith : 1 ≤ C)
  have y : 5 ≤ F.Y := (by linarith : 5 ≤ C).trans
    (hr.m.trans (F.m_le_k.trans F.kY))
  have cost (δ) (hδ : δ ∈ S) : 2 * √(motionCost δ) ≤ F.R :=
    (hJ ⟨δ,hδ,rfl⟩).trans (cj.trans (hr.m.trans F.m_le))
  obtain ⟨l⟩ := hB F (hr.mono cb)
  choose x hx using l.exists_nearOptimal y
  refine ⟨x, hx, ?_⟩
  intro ε a b p tile
  exact (l.transport r y cost tile (hx a) (hx b)).trans
    (mul_le_mul_of_nonneg_right t
      (add_nonneg F.loss₀.le (mul_nonneg (eps_nonneg tile) F.R₀.le)))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic
section

/-!
# The signed scalar witnesses
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι} [StateSpace.Facts]

structure ScalarTest (M : DigitScale ι) where
  C : ℝ
  actionFamily (i : ι) : MatrixAction (M.arena i) (M.k i) C

namespace ScalarTest

variable (W : ScalarTest M)

def rawTest (s : Bool) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => Line (L i)) :=
  fun i => (W.actionFamily i).extremalLow s (L i)

def ray (s : Bool) (L : ι → ℕ) : LimitState M.toScaledFamily (fun i => Line (L i)) :=
  (W.rawTest s L).obj

def bandTest (s : Bool) (L : ι → ℕ) : Register M.toScaledFamily L Unit :=
  LimitState.relabel (fun i => (ComplexDigits.unit (L i)).symm.toEquiv) (W.ray s L)

def day (s : Bool) (L : ι → ℕ) : Register M.toScaledFamily (L + M.N) Unit :=
  LimitState.relabel (fun i => (Register.bitsChart Unit (show L + M.N = _ from rfl) i).symm)
    (LimitState.pack (W.bandTest s L) (LimitState.anchor _ _ 1))

def fullTest (s : Bool) : FullRegister M Unit :=
  W.day s M.N

def spark (s : Bool) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => ComplexDigits ((L+M.N) i) Unit) :=
  fun i => Circuit.run (ComplexDigits.unit _).symm.toEquiv
    ((W.actionFamily i).spark s (L i) (M.N i) rfl)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter
open scoped Topology

/-- Compatibility with elliptic return quadrilaterals. -/
def SeedReturn : Prop :=
  ∀ {ι : Type} [StateSpace.Facts] (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    ∀ {L : ι → ℕ}, L ≤ M.N → (∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) →
    ∀ W : ScalarTest M,
      Fits M.U (Eligible M (L + M.N) (Register.pair (W.fullTest false) (W.fullTest true)))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Activation
section

/-!
# Signed scalar witnesses and their properties
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter MovingFlags
open scoped Alphabet

/-- Activation conclusions, assembly node. -/
class ScalarTest.Bounds : Prop where
  fullTest_maxwell {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.Maxwell M (W.fullTest s)
  fullTest_tight {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    FullRegister.Tight (W.fullTest s)
  marker_le_fullTest {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    FullRegister.marker _ _ ≤ W.fullTest s
  fullTest_conj {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.conj (W.fullTest s) = W.fullTest (!s)
  fullTest_length {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    (W.fullTest s).length = (FullRegister.marker M Unit).length + 1
  fullTest_sq {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    (W.fullTest s).sq (FullRegister.marker M Unit) = 1
  fullTest_inf {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    W.fullTest true ⊓ W.fullTest false = FullRegister.marker M Unit

  fullTest_pos {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    Signs.Pos (FullRegister.marker M Unit) (W.fullTest true)
  fullTest_band {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    LimitState.Band 0 1 (W.fullTest s)
  fullTest_edge {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
      (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤
      Signs.active (FullRegister.marker M Unit) (W.fullTest s) (seqGerm M.U t)
  fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    StateFamily.sq (W.fullTest s).rep (W.spark s M.N) = 0
  high_fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    StateFamily.sq (Register.highBits (L + M.N) (W.fullTest s)).rep (W.spark s L) = 0
  low_fullTest {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    Register.lowBits (M.N - L) (W.fullTest true ⊔ W.fullTest false) = LimitState.anchor _ _ 0

namespace ScalarTest

export ScalarTest.Bounds
  (fullTest_maxwell fullTest_tight marker_le_fullTest fullTest_conj fullTest_length fullTest_sq fullTest_inf
  fullTest_pos fullTest_band fullTest_edge fullTest_glint high_fullTest_glint low_fullTest)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Lifting
section

/-!
# Digital Maxwell lift of the activations
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

/-- Auxiliary endpoint for fullTest. -/
class ScalarTest.Lift : Prop where
  fullTest_liftable {ι : Type} {M : DigitScale ι} [StateSpace.Facts] [Microstates.Ready]
    (W : ScalarTest M) (s : Bool) : FullRegister.Liftable (W.fullTest s)

namespace ScalarTest

export ScalarTest.Lift (fullTest_liftable)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Estimates
section

/-!
# Macroscopic phase tests
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

theorem negligible_const (M : DigitScale ι) (c : ℝ) : M.Negligible fun _ => c :=
  M.eval_const (c ^ 2)

/-- Passing a query family. -/
def Wave (W : ScalarTest M) (x : StateFamily M.toScaledFamily X) (z : ∀ i, X i → ℂ) : Prop :=
  M.Negligible fun i => (W.actionFamily i).pay (x i) (z i)

variable {W : ScalarTest M}
variable {x : StateFamily M.toScaledFamily X} {z w : ∀ i, X i → ℂ}

theorem Wave.negligible (h : W.Wave x z) :
    M.Negligible fun i => (W.actionFamily i).pay (x i) (z i) := h

theorem wave {b : ι → ℝ} (hb : M.Negligible b)
    (h : ∀ᶠ i in M.U, (W.actionFamily i).pay (x i) (z i) ≤ b i) : W.Wave x z :=
  hb.mono (fun _ => MatrixAction.pay_nonneg ..) h

theorem Wave.add (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z + w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_add ..)

theorem Wave.sub (hz : W.Wave x z) (hw : W.Wave x w) : W.Wave x (z - w) :=
  wave (hz.negligible.add hw.negligible) (.of_forall fun _ => MatrixAction.pay_sub ..)

theorem wave_equiv (h : W.Wave x (z - w)) : W.Wave x z ↔ W.Wave x w :=
  ⟨fun hz => sub_sub_cancel z w ▸ hz.sub h,
   fun hw => sub_add_cancel z w ▸ h.add hw⟩

theorem Wave.smul (hz : W.Wave x z) {t : ι → ℂ} (B : ℝ)
    (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ B) : W.Wave x (fun i => t i • z i) :=
  wave (hz.negligible.const_mul ⌈B⌉₊) (ht.mono fun _ h =>
    MatrixAction.pay_smul _ _ _ _ (h.trans (Nat.le_ceil _)))

theorem Wave.neg (hz : W.Wave x z) : W.Wave x (-z) :=
  hz.negligible.congr (.of_forall fun _ => (MatrixAction.pay_neg ..).symm)

theorem Wave.congr (hz : W.Wave x z) (h : ∀ᶠ i in M.U, ∀ a, z i a = w i a) : W.Wave x w :=
  hz.negligible.congr (h.mono fun _ e => congrArg _ (funext e))

variable (W)
variable [∀ i, AddCommGroup (X i)]

theorem wave_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, z i a ∈ Arith.gaussian ∧ ‖z i a‖ ≤ B) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.carryPrice B))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_carry _ hi.lower (fun a => (hz a).1) (fun a => (hz a).2)

variable [MatrixAction.LocalBound]

theorem wave_tiny (hx : StateFamily.Caps 0 1 x)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  apply wave (negligible_const M (MatrixAction.diskBound W.C))
  filter_upwards [hx,hz] with i hi hz
  exact MatrixAction.pay_le _ fun hw => MatrixAction.LocalBound.tiny_fee _
    (by norm_num) (by norm_num) (StateSpace.Lower.switchable hi.lower) hw hz

theorem wave_tiny_carry (hx : StateFamily.Caps 0 1 x) (B : ℝ)
    (hz : ∀ᶠ i in M.U, ∀ a, ‖z i a‖ ≤ B ∧
      ∃ d ∈ Arith.gaussian, ‖z i a - d‖ ≤ Real.exp (-4*M.k i)) :
    W.Wave x z := by
  let d := fun i a => Classical.epsilon fun d =>
    d ∈ Arith.gaussian ∧ ‖z i a - d‖ ≤ Real.exp (-4*M.k i)
  apply (wave_equiv (W.wave_tiny (z := z-d) hx (hz.mono fun _ h a =>
    (Classical.epsilon_spec (h a).2).2))).mpr
  apply W.wave_carry hx (B + 1)
  filter_upwards [hz] with i hi a
  have h : d i a ∈ Arith.gaussian ∧ ‖z i a - d i a‖ ≤ Real.exp (-4*M.k i) :=
    Classical.epsilon_spec (hi a).2
  refine ⟨h.1, ?_⟩
  rw [← sub_sub_cancel (z i a) (d i a)]
  exact (norm_sub_le ..).trans (add_le_add (hi a).1 (h.2.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (M.k_pos i).le))))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Limit
section

/-!
# Limits of elliptic theta returns

Apply the finite theta transport estimates along each edge of a
quadrilateral. After passage to the limit, the composite fixes the
initial state both at full width and on the specified high band.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter
open scoped Topology
open Seed

namespace ThetaLimit

open Growth Circuit CAT MovingFlags
open scoped Alphabet MatrixGroups

variable {ι : Type}

/-- CAT triangle bookkeeping for a return quadrilateral. -/
private theorem quad_error {X : Type*} [MetricSpace X] [Space X] [WSpace X]
    {p q r t : ι → BoundaryRotation Deck} (i : ι) (act : GaussianGL → X → X) (h : ∀ g, Isometry (act g))
    {x y I a b : X} {d : ℝ} (hx : dist x I ≤ d) (hy : dist y I ≤ d)
    (hp : dist ((p i).run (act ∘ cayley) I) b ≤ d)
    (hq : dist ((q i).run (act ∘ cayley) I) a ≤ d)
    (hr : dist ((r i).run (act ∘ cayley) a) b ≤ d)
    (ht : dist ((t i).run (act ∘ cayley) b) I ≤ d) :
    dist ((quad p q r t).run i act x) y ≤ 5 * d := by
  have step (s : ι → BoundaryRotation Deck) {u v z : X} {e : ℝ} (he : dist u v ≤ e)
      (hs : dist ((s i).run (act ∘ cayley) v) z ≤ d) :
      dist ((s i).run (act ∘ cayley) u) z ≤ e + d := by
    refine (dist_triangle ..).trans (add_le_add ?_ hs)
    have k := (arcTree s).dist_run_le i h u v
    rw [arcTree_run, arcTree_run] at k
    exact k.trans he
  let u := (p i).run (act ∘ cayley) x
  let v := (r i).run (act ∘ cayley) ((q i).run (act ∘ cayley) x)
  have du : dist u b ≤ d + d := step p hx hp
  have dv : dist v b ≤ d + d + d := step r (step q hx hq) hr
  have mid : dist (chord u v halfTime) b ≤ d + d + d := by
    have hmid := dist_chord_le u v b b halfTime
    rw [chord_same] at hmid
    have d0 : 0 ≤ d := dist_nonneg.trans hx
    refine hmid.trans ?_
    simp only [halfTime]
    linarith only [du,dv,d0]
  rw [quad_run]
  refine (dist_triangle _ I _).trans ?_
  rw [dist_comm I]
  exact (add_le_add (step t mid ht) hy).trans (le_of_eq (by ring))

/-! ### Scale choices -/

section
variable (M : DigitScale ι)

private def H (i : ι) : ℝ := 8 * M.k i

private def ρ (i : ι) : ℝ := M.N i / M.k i

private def Y (i : ι) : ℝ := M.k i * √(ρ M i)

private def R (i : ι) : ℝ := √(M.r i)

private def thin : Prop :=
  Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0)

private lemma root_pos (i) : 0 < R M i := Real.sqrt_pos_of_pos (M.r_pos i)

private lemma deep_ratio : Tendsto (ρ M) M.U atTop :=
  tendsto_atTop.2 fun c => (M.deep c).mono fun i h => (le_div_iff₀ (M.k_pos i)).2 h

private lemma ratio_k (i) : ρ M i * M.k i = M.N i :=
  div_mul_cancel₀ _ (M.k_pos i).ne'

private lemma deep_root : Tendsto (fun i => √(ρ M i)) M.U atTop :=
  Real.tendsto_sqrt_atTop.comp (deep_ratio M)

private lemma deep_height : Tendsto (H M) M.U atTop :=
  M.K.grows.const_mul_atTop (by norm_num)

private lemma deep_span : Tendsto (fun i => Y M i / H M i) M.U atTop := by
  refine ((deep_root M).atTop_div_const (by norm_num : (0:ℝ) < 8)).congr fun i => ?_
  dsimp only [Y, H]
  field_simp [(M.k_pos i).ne']

private lemma ratio_one : ∀ᶠ i in M.U, 1 ≤ ρ M i :=
  (deep_ratio M).eventually (eventually_ge_atTop 1)

private lemma span_lower : ∀ᶠ i in M.U, M.k i ≤ Y M i := by
  filter_upwards [(deep_root M).eventually (eventually_ge_atTop 1)] with i hi
  exact le_mul_of_one_le_right (M.k_pos i).le hi

private lemma span_upper {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in M.U, Y M i ≤ c * M.N i := by
  filter_upwards [ratio_one M, (deep_root M).eventually (eventually_ge_atTop (1/c))]
      with i hr hi
  have hr0 := zero_le_one.trans hr
  have hs := (div_le_iff₀ hc).mp hi
  rw [← ratio_k, ← Real.sq_sqrt hr0]
  calc
    Y M i ≤ Y M i * (√(ρ M i) * c) :=
      le_mul_of_one_le_right (mul_nonneg (M.k_pos i).le (Real.sqrt_nonneg _)) hs
    _ = _ := by unfold Y; ring

private def margin (c : ℝ) (i : ι) : ℝ := 3 * c * ρ M i

private lemma tight_margin (hm : thin M) (c : ℝ) :
    Tendsto (fun i => margin M c i / R M i) M.U (𝓝 0) := by
  simpa only [margin, mul_div_assoc, ρ, div_div, R, mul_zero]
    using hm.const_mul (3*c)

private lemma healthy_margin (hm : thin M) {c} (hc : 1 ≤ c) :
    ∀ᶠ i in M.U, 1 ≤ margin M c i ∧ margin M c i ≤ R M i := by
  filter_upwards [ratio_one M, (tight_margin M hm c).eventually (ge_mem_nhds one_pos)]
      with i hr hi
  exact ⟨one_le_mul_of_one_le_of_one_le (by linarith) hr, (div_le_one (root_pos M i)).mp hi⟩

private lemma margin_room {L : ι → ℕ} (h : L ≤ M.N) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ i in M.U, c * (Y M i + ((L + M.N) i : ℝ)) ≤ M.k i * margin M c i := by
  filter_upwards [span_upper M one_pos] with i hi
  rw [one_mul] at hi
  calc
    _ ≤ c * (3 * M.N i) := by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)
      rw [Pi.add_apply, Nat.cast_add]
      linarith [Nat.cast_le (α := ℝ) |>.mpr (h i)]
    _ = _ := by rw [← ratio_k]; unfold margin; ring

private def err (c : ℝ) (δ : ι → ℝ) (i : ι) : ℝ :=
  5 * (c * (√(margin M c i * R M i) + δ i * R M i))

private lemma tight_err (hm : thin M) (c : ℝ) {δ : ι → ℝ} (hd : Tendsto δ M.U (𝓝 0)) :
    Tendsto (fun i => err M c δ i / R M i) M.U (𝓝 0) := by
  have l := (((tight_margin M hm c).sqrt.add hd).const_mul c).const_mul 5
  rw [Real.sqrt_zero, zero_add, mul_zero, mul_zero] at l
  refine l.congr fun i => ?_
  have hi := root_pos M i
  have e : margin M c i / R M i =
      (margin M c i * R M i) / ((R M i)^2) := by field_simp
  dsimp only [err]
  rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hi.le]
  field_simp

private lemma raw_sq_zero (hm : thin M) (c : ℝ) {δ : ι → ℝ} (hd : Tendsto δ M.U (𝓝 0))
    {X : ι → Type} (x y : StateFamily M.toScaledFamily X)
    (h : ∀ᶠ i in M.U, dist (x i) (y i) ≤ err M c δ i) :
    x.sq y = 0 := by
  have l : Tendsto (fun i => dist (x i) (y i) / R M i) M.U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tight_err M hm c hd)
      (.of_forall fun i => div_nonneg dist_nonneg (root_pos M i).le)
      (h.mono fun i hi => div_le_div_of_nonneg_right hi (root_pos M i).le)
  have k := l.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at k
  rw [StateFamily.sq, Scale.eval_eq_zero_iff]
  refine k.congr fun i => ?_
  dsimp only [R]
  rw [div_pow, Real.sq_sqrt (M.r_pos i).le, M.weight_eq, div_eq_inv_mul]

end

variable {M : DigitScale ι} {S : Set SL(2, ℤ)} {δ : ι → ℝ}
  {p q r t : ι → BoundaryRotation Deck} {a b : ι → CompactRegion}

/-! ### Monodromy growth -/

private lemma wide_cayley (g : ι → Deck) (h : ∀ᶠ i in M.U, TileSize (Y M i) (g i)) :
    M.Wide (matrixGerm M.U fun i => (cayley (g i)).val.map GaussianInt.toComplex) := by
  intro j k
  rw [matrixGerm_apply]
  refine (LogScale.sub_seqGerm ..).mpr fun c hc => ?_
  filter_upwards [h, span_lower M, span_upper M (half_pos hc)] with i hi hl hy
  calc
    _ ≤ 2 * Real.exp (Y M i) := norm_cayley_le hi j k
    _ ≤ Real.exp (Y M i) * Real.exp (Y M i) := by
      gcongr
      linarith [Real.add_one_le_exp (Y M i), M.two_le i]
    _ ≤ Real.exp (c * M.N i) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

private lemma limited_arc (h : Arc M.U S (H M) (Y M) δ a b p) :
    (arcTree p).Limited (BoundedGaussianGL M) := by
  refine (limited_arcTree ..).mpr fun z => ?_
  have hz : ∀ᶠ i in M.U, TileSize (Y M i) ((p i).g (z i)) := by
    filter_upwards [h] with i hi
    exact hi.some.size _
  refine ⟨wide_cayley _ hz, ?_⟩
  simpa only [map_inv] using wide_cayley (M := M) (fun i => ((p i).g (z i))⁻¹)
    (hz.mono fun _ hi => hi.inv)

/-! ### Macro and finite representatives -/

variable {L : ι → ℕ}

private def rawPair {n : ι → ℕ} (x y : StateFamily M.toScaledFamily (fun i => ComplexDigits (n i) Unit)) :
    StateFamily M.toScaledFamily (fun i => PairBus (n i)) :=
  StateFamily.run (fun _ => (ComplexDigits.binary ..).symm.toEquiv) (x.pack y)

private def wickSeed (W : ScalarTest M) (L : ι → ℕ) : StateFamily M.toScaledFamily (fun i => PairBus ((L+M.N) i)) :=
  rawPair (W.spark false L) (W.spark true L)

private lemma rawTest_apply (W : ScalarTest M) (i) :
    wickSeed W L i = run (pairEquiv ((L+M.N) i))
      ((Wiring.pack ((W.actionFamily i).spark false (L i) (M.N i) rfl)
       ((W.actionFamily i).spark true (L i) (M.N i) rfl))) := by
  unfold wickSeed rawPair ScalarTest.spark StateFamily.run StateFamily.pack
  rw [← run_par, ← run_seq]
  rfl

private lemma pair_fixed [StateSpace.Facts] (W : ScalarTest M) {s : RotationTree ι GaussianGL}
    (fix : (paintRaw s (wickSeed W L)).sq (wickSeed W L) = 0)
    (x y : Register M.toScaledFamily (L+M.N) Unit)
    (hx : x.rep.sq (W.spark false L) = 0) (hy : y.rep.sq (W.spark true L) = 0) :
    (paint s (Register.pair x y)).sq (Register.pair x y) = 0 := by
  let z := rawPair x.rep y.rep
  have hz : z.Represents (Register.pair x y) :=
    (x.represents.pack y.represents).run fun _ => (ComplexDigits.binary ..).symm
  have zd : z.sq (wickSeed W L) = 0 := by
    unfold z wickSeed rawPair
    rw [StateFamily.sq_run, StateFamily.sq_pack, hx, hy, add_zero]
  have zp : (paintRaw s z).sq (paintRaw s (wickSeed W L)) = 0 :=
    le_antisymm (by rw [← zd]; exact s.sq_applyRaw ..) (StateFamily.sq_ge_zero ..)
  rw [← (paint_represents s hz).sq_eq hz]
  exact StateFamily.sq_trans (StateFamily.sq_trans zp fix) ((StateFamily.sq_comm ..).trans zd)

/-! ### Hand-off -/

private lemma fixed_rawTest
    (rwv : ThetaTransport) (W : ScalarTest M) (hm : thin M) (hS : S.Finite)
    (hd : ∀ i, 0 < δ i) (hd0 : Tendsto δ M.U (𝓝 0))
    (hL : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i)
    (hp : Arc M.U S (H M) (Y M) δ (fun _ => regionI) b p)
    (hq : Arc M.U S (H M) (Y M) δ (fun _ => regionI) a q)
    (hr : Arc M.U S (H M) (Y M) δ a b r)
    (ht : Arc M.U S (H M) (Y M) δ b (fun _ => regionI) t) :
    (paintRaw (quad p q r t) (wickSeed W L)).sq (wickSeed W L) = 0 := by
  obtain ⟨i₀, -⟩ := hk.exists
  obtain ⟨c, hc, weave⟩ := rwv W.C (W.actionFamily i₀).one_le_C S hS
  refine raw_sq_zero M hm c hd0 _ _ ?_
  filter_upwards [hk, healthy_margin M hm hc, margin_room M hL hc, span_lower M, hp, hq, hr, ht]
    with i ik im room span ip iq ir it
  let F : ThetaScale W.C :=
    { A := M.arena i
      k := M.k i
      T := W.actionFamily i
      n := (L+M.N) i
      lo := L i
      hi := M.N i
      split := rfl
      H := H M i
      Y := Y M i
      m := margin M c i
      lk := ik
      kH := le_rfl
      kY := span
      m₁ := im.1
      mR := im.2 }
  obtain ⟨f, seed, play⟩ := weave F room
  have base : dist (wickSeed W L i) (f regionI) ≤ c * (F.loss + δ i * F.R) := by
    rw [rawTest_apply]
    exact seed.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (hd i).le F.R₀.le)) (zero_le_one.trans hc))
  rw [paintRaw_apply, rotorAct_eq]
  exact quad_error (p := p) (q := q) (r := r) (t := t)
    (I := f regionI) (a := f (a i)) (b := f (b i)) (d := c * (F.loss + δ i * F.R))
    i (fun g => run (spin ((L+M.N) i) Unit g)) (fun _ => isometry_run _)
    base base (play ip.some) (play iq.some) (play ir.some) (play it.some)

end ThetaLimit

open ThetaLimit

theorem SeedReturn.of_estimates [ScalarTest.Bounds] (rwv : ThetaTransport) : SeedReturn := by
  intro ι _ M hm L hL hk W S hS _
  refine ⟨H M, Y M, deep_height M, deep_span M, ?_⟩
  intro δ hd hd0 a b p q r t hp hq hr ht
  constructor
  · rw [quad, RotationTree.limited_comp, RotationTree.limited_mix, RotationTree.limited_comp]
    exact ⟨limited_arc ht, limited_arc hp, limited_arc hr, limited_arc hq⟩
  · have k : ∀ᶠ i in M.U, M.k i ≤ 2 ^ M.N i :=
      hk.mono fun i h => h.trans (pow_le_pow_right₀ (by norm_num) (hL i))
    exact pair_fixed W
      (fixed_rawTest rwv W hm hS hd hd0 le_rfl k hp hq hr ht)
      _ _ (W.fullTest_glint false) (W.fullTest_glint true)
  · have le : L + M.N ≤ M.width := fun i => Nat.add_le_add_right (hL i) _
    rw [Register.highBits_pair le]
    exact pair_fixed W
      (fixed_rawTest rwv W hm hS hd hd0 hL hk hp hq hr ht)
      _ _ (W.high_fullTest_glint false hL hk) (W.high_fullTest_glint true hL hk)

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Length
section

/-!
# Length lower bounds on a broad band
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

def Broad (M : DigitScale ι) (L : ι → ℕ) : Prop :=
  ∀ᶠ i in M.U, slots (M.r i) ≤ L i

variable {L : ι → ℕ}

theorem broad (h : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) : Broad M L :=
  h.mono fun _ hi => slots_le (M.k_pos _) hi

theorem broad_N (M : DigitScale ι) : Broad M M.N := by
  apply broad
  filter_upwards [M.deep 1] with i hi
  exact (show M.k i ≤ M.N i by simpa using hi).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)

theorem eval_sqrt_mul {f : ι → ℝ} (hf : M.Negligible f) :
    M.eval (fun i => √(M.r i) * f i) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  refine hf.tendsto.congr' (.of_forall fun i => ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  nth_rw 2 [← Real.sq_sqrt (M.nonneg i)]
  rw [sq, mul_assoc, ← Real.sqrt_mul (M.nonneg i), DigitScale.weight_mul_r,
    Real.sqrt_one, mul_one]

theorem eval_absorb {x y c : ι → ℝ} (b : ℝ) (hc : M.Negligible c)
    (h : ∀ᶠ i in M.U, x i ≤ y i + b + √(M.r i) * c i) :
    M.eval x ≤ M.eval y := by
  refine (M.eval_mono h).trans_eq ?_
  rw [Scale.eval_add, eval_sqrt_mul hc, Scale.eval_add, DigitScale.eval_const, add_zero, add_zero]

variable [StateSpace.Facts] {W : ScalarTest M} {s : Bool}
  {x : StateFamily M.toScaledFamily (fun i => Line (L i))}

theorem Wave.length (h : W.Wave x (fun _ => color s)) (hL : Broad M L)
    (hx : x.Caps 0 1) : 1 ≤ x.length := by
  rw [← M.eval_r]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 10))
  filter_upwards [hL,hx] with i hL hx
  exact ((W.actionFamily i).peel.color_gain hL s hx.lower).length

theorem Wave.sq (h : W.Wave x (fun _ => color s)) (hL : Broad M L)
    (hx : x.Caps 0 1) : 1 ≤ x.sq (StateFamily.anchor _ _ 0) := by
  rw [← M.eval_r]
  apply eval_absorb 0 (((h.negligible.add (negligible_const M 10)).add (negligible_const M 4)).const_mul 2)
  filter_upwards [hL,hx] with i hL hx
  rw [add_zero]
  exact ((W.actionFamily i).peel.color_gain hL s hx.lower).dist_sq

theorem double_length (hL : Broad M L) (hx : x.Caps 0 1)
    (h : W.Wave x (fun _ => color true)) (g : W.Wave x (fun _ => color false)) :
    2 ≤ x.length := by
  rw [← mul_one (2 : RealGerm M.U), ← M.eval_r, ← map_ofNat (algebraMap ℝ _) 2,
    ← Scale.eval_const_mul]
  apply eval_absorb 20 (((h.negligible.add g.negligible).add (negligible_const M 2)).const_mul 2)
  filter_upwards [hL,hx] with i hL hx
  exact (W.actionFamily i).double_length hL hx.lower

theorem edge_length [MatrixAction.LocalBound] (hL : Broad M L) (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i => t i • color s)) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← mul_one (algebraMap ℝ (RealGerm M.U) _), ← M.eval_r, ← Scale.eval_const_mul]
  apply eval_absorb 10 (h.negligible.add (negligible_const M 42))
  filter_upwards [hL, hx, ht] with i hL hx ht
  let T := W.actionFamily i
  have hm : T.ShearBound :=
    fun _ _ hy => MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable hy)
  have hz := (Real.exp_pos _).trans_le ht.1
  have hp : T.pay (x i) ((‖t i‖ : ℂ) • color s) ≤ T.pay (x i) (t i • color s) := by
    rw [← div_mul_cancel₀ (‖t i‖:ℂ) (norm_pos_iff.mp hz), mul_smul]
    apply T.pay_unit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le, div_self hz.ne']
  refine ((T.peel.gold hm hL hb ht.1 ht.2 s hx.lower).mono (add_le_add hp le_rfl)).length.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_of_le_one_left (M.r_pos i).le (by linarith [hb.1])))
    (add_nonneg (MatrixAction.pay_nonneg ..) (by norm_num)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.LowBits
section

/-!
# Low-band decoder
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

omit [StateSpace.Facts] in
private theorem rawTest_lit (L : ι → ℕ) :
    ∃ B, ∀ i, (W.actionFamily i).Lit s B (W.rawTest s L i) := by
  obtain ⟨B,_,h⟩ := DecodingBounds.lit W.C
  exact ⟨B,fun i => h (W.actionFamily i) s (L i)⟩

omit [StateSpace.Facts] in
theorem rawTest_caps (L : ι → ℕ) : (W.rawTest s L).Caps 0 1 :=
  let ⟨_,h⟩ := W.rawTest_lit s L
  .of_forall fun i => (h i).caps

omit [StateSpace.Facts] in
theorem rawTest_wave (L : ι → ℕ) : W.Wave (W.rawTest s L) (fun _ => color s) := by
  obtain ⟨B,h⟩ := W.rawTest_lit s L
  exact wave (negligible_const M B) (.of_forall fun i => (h i).pay)

variable (hL : Broad M L)
include hL
variable {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
  {x : StateFamily M.toScaledFamily X}

/-- The decoder, no quasi hypothesis. -/
theorem decode_raw (hx : x.Caps 0 1) (f : ∀ i, X i → Line (L i)) :
    StateFamily.defect f x (W.rawTest s L) = 0 ↔ W.Wave x (fun i => color s ∘ f i) := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  constructor
  · intro h
    have hd : M.Negligible (fun i => StateSpace.displacement (f i) (x i) (W.rawTest s L i)) := by
      unfold StateFamily.defect at h
      refine Scale.negligible_of_sq ((M.eval_const_mul _ (2*(1-0))).trans (by rw [h, mul_zero])) ?_
      filter_upwards [hx] with i hi
      exact StateSpace.displacement_sq_le _ hi.lower (hb i).caps.upper zero_le_one
    apply wave ((((W.rawTest_wave s L).negligible.const_mul 2).add (hd.const_mul 2)).add
      (negligible_const M (MatrixAction.carryPrice 6)))
    filter_upwards [hx] with i hi
    exact MatrixAction.pay_read _ s _ hi.lower (hb i).caps.lower
  · intro h
    refine le_antisymm ?_ (StateFamily.defect_nonneg ..)
    rw [← M.eval_zero]
    apply eval_absorb (B + 10) (h.negligible.add (negligible_const M (B + MatrixAction.carryPrice 6 + 10)))
    filter_upwards [hL,hx] with i hL hi
    rw [zero_add]
    exact (hb i).defect_le hL _ hi.lower

theorem rawTest_live : (W.rawTest s L).Admissible := by
  have hx := W.rawTest_caps s L
  have hw := W.rawTest_wave s L
  refine ⟨⟨0,1,hx⟩,(W.decode_raw s hL hx _).mpr hw,(W.decode_raw s hL hx _).mpr ?_⟩
  refine (wave_equiv (W.wave_carry hx (2+2) ?_)).mpr hw.neg
  refine .of_forall fun i a => ?_
  change color s (-a) - -color s a ∈ _ ∧ ‖color s (-a) - -color s a‖ ≤ _
  exact ⟨by simpa using color_sub_mem s 0 a, (norm_sub_le ..).trans
    (add_le_add (color_le ..) ((norm_neg _).trans_le (color_le ..)))⟩

theorem wick_represents : (W.rawTest s L).Represents (W.ray s L) :=
  (W.rawTest_live s hL).represents

theorem ray_band : (W.ray s L).Band 0 1 :=
  (W.wick_represents s hL).band (W.rawTest_caps s L)

theorem decode {a : LimitState M.toScaledFamily X} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → Line (L i)} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.ray s L) ↔ W.Wave x (fun i => color s ∘ f i) := by
  rw [LimitState.map_iff hf, ← hx.defect_eq (W.wick_represents s hL) hf]
  exact W.decode_raw s hL hc _

theorem ray_length : (W.ray s L).length = 1 := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  rw [← (W.wick_represents s hL).length_eq]
  refine le_antisymm ?_ ((W.rawTest_wave s L).length hL (W.rawTest_caps s L))
  refine (M.eval_mono (g := fun i => M.r i + B)
    (.of_forall fun i => (hb i).length)).trans_eq ?_
  rw [Scale.eval_add, DigitScale.eval_const, DigitScale.eval_r, add_zero]

theorem rawTest_sq : (W.rawTest s L).sq (StateFamily.anchor _ _ 0) = 1 := by
  obtain ⟨B,hb⟩ := W.rawTest_lit s L
  refine le_antisymm ?_ ((W.rawTest_wave s L).sq hL (W.rawTest_caps s L))
  refine (M.eval_mono (g := fun i => M.r i + B)
    (.of_forall fun i => (hb i).dist_sq)).trans_eq ?_
  rw [Scale.eval_add, DigitScale.eval_const, DigitScale.eval_r, add_zero]

theorem ray_le {x : StateFamily M.toScaledFamily (fun i => Line (L i))} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.ray s L ≤ a ↔ W.Wave x (fun _ => color s) :=
  LimitState.map_id_iff.symm.trans (W.decode s hL hc hx .id)

theorem ray_inf : W.ray true L ⊓ W.ray false L = LimitState.anchor _ _ 0 := by
  have hb := W.ray_band true hL
  have hc := W.ray_band false hL
  symm
  apply LimitState.eq_of_length_le (hb.inf hc).lower
  have h := LimitState.valuation (W.ray true L) (W.ray false L)
  rw [W.ray_length _ hL, W.ray_length _ hL] at h
  rw [LimitState.length_anchor, map_zero, zero_mul]
  obtain ⟨x,hx,hd⟩ := (hb.sup hc).exists_rep
  have hh := double_length hL hd ((W.ray_le true hL hd hx).mp le_sup_left)
    ((W.ray_le false hL hd hx).mp le_sup_right)
  rw [hx.length_eq] at hh
  linarith

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Register
section

/-!
# The decoder on a bus
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable [StateSpace.Facts] [DecodingBounds]
variable (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable (hL : Broad M L)
include hL

theorem bandTest_band : (W.bandTest s L).Band 0 1 :=
  (W.ray_band s hL).relabel (.addEquiv _)

theorem bandTest_length : (W.bandTest s L).length = 1 :=
  (LimitState.length_relabel (.addEquiv _) _).trans (W.ray_length s hL)

theorem bandTest_inf : W.bandTest true L ⊓ W.bandTest false L = LimitState.anchor _ _ 0 := by
  rw [bandTest, bandTest, ← LimitState.relabel_inf (.addEquiv _), W.ray_inf hL,
    LimitState.relabel_anchor (.addEquiv _)]

theorem map_bandTest {X : ι → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {x : StateFamily M.toScaledFamily X} {a} (hc : x.Caps 0 1) (hx : x.Represents a)
    {f : ∀ i, X i → ComplexDigits (L i) Unit} (hf : M.QuasiAdditive f) :
    LimitState.Map f a (W.bandTest s L) ↔ W.Wave x (fun i y => color s (f i y ())) := by
  rw [bandTest, LimitState.map_to_relabel (.addEquiv _)]
  exact W.decode s hL hc hx ((Scale.QuasiAdditiveEquiv.addEquiv (fun _ => ComplexDigits.unit _)).quasi.comp hf)

variable {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (L i) Unit)}

theorem bandTest_le {a} (hc : x.Caps 0 1) (hx : x.Represents a) :
    W.bandTest s L ≤ a ↔ W.Wave x (fun _ y => color s (y ())) :=
  LimitState.map_id_iff.symm.trans (W.map_bandTest s hL hc hx .id)

theorem bandTest_conj : Register.conj (W.bandTest s L) = W.bandTest (!s) L := by
  apply LimitState.eq_of_length_le
  swap
  · rw [Register.length_conj, W.bandTest_length _ hL, W.bandTest_length _ hL]
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band (!s) hL).exists_rep
  rw [Register.conj, LimitState.relabel_le (.addEquiv _), W.map_bandTest s hL hc hx
    ((Scale.QuasiAdditiveEquiv.addEquiv _).symm.quasi)]
  refine (wave_equiv (W.wave_carry hc (2+2) ?_)).mpr
    ((W.bandTest_le (!s) hL hc hx).mp le_rfl)
  exact .of_forall fun _ _ => ⟨color_bar_mem ..,
    (norm_sub_le ..).trans (add_le_add (color_le ..) (color_le ..))⟩

omit [DecodingBounds] in
theorem edge_length_bus [MatrixAction.LocalBound] (hx : x.Caps 0 1)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    {t : ι → ℂ} (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1)
    (h : W.Wave x (fun i y => t i * color s (y ()))) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ x.length := by
  rw [← StateFamily.length_run (fun _ => (ComplexDigits.unit _).toEquiv)]
  exact edge_length (W := W) (s := s) hL (hx.run _) hb ht
    (h.negligible.congr (.of_forall fun i =>
      ((W.actionFamily i).pay_run (x i) (ComplexDigits.unit _).toEquiv (t i • color s)).symm))

theorem map_high_bandTest {L' : ι → ℕ} (h : L' ≤ L) (h' : Broad M L')
    {a : Register M.toScaledFamily L' Unit} (ha : a.Band 0 1) :
    LimitState.Map (fun i => ComplexDigits.high (h i)) a (W.bandTest s L) ↔ W.bandTest s L' ≤ a := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  have hf : M.QuasiAdditive (fun i => ComplexDigits.high (α := Unit) (h i)) := .of_additive fun _ => map_add _
  rw [W.map_bandTest s hL hc hx hf, W.bandTest_le s h' hc hx]
  simp only [color_eq, ComplexDigits.high_apply, Line.high_apply, Bits.frac_high]

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Column
section

/-!
# Rounded column decoder
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

theorem dyadic_tiny {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 10 * k ≤ n) :
    2 / 2^n ≤ Real.exp (-4*k) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by simp) (by simp),
    Real.log_pow]
  have ht : (0:ℝ) < 2 := by norm_num
  linarith [Real.log_le_sub_one_of_pos ht,
    mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ht)
      (Nat.cast_nonneg (α := ℝ) n)]

theorem dyadic_tiny_N (M : DigitScale ι) :
    ∀ᶠ i in M.U, 2 / 2^(M.N i) ≤ Real.exp (-4*M.k i) :=
  (M.deep 10).mono fun _ => dyadic_tiny (M.two_le _)

variable [StateSpace.Facts] [MatrixAction.LocalBound] [DecodingBounds]

open MovingFlags Register
open scoped Matrix

variable {α : Type} [Fintype α]

theorem arrow_bandTest (W : ScalarTest M) (s : Bool)
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (M.N i) α)} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a)
    {g : ι → Matrix α Unit ℂ} {B : ℝ} (h : ∀ᶠ i in M.U, ∀ j, ‖g i j ()‖ ≤ B)
    (hq : M.QuasiAdditive (q M.N (matrixGerm M.U g))) :
    Arrow (matrixGerm M.U g) (W.bandTest s M.N) a ↔
      W.Wave x (fun i y => ∑ j, twist s (g i j ()) * color s (y j)) := by
  rw [Arrow, W.map_bandTest s (broad_N M) hc hx hq]
  refine wave_equiv (W.wave_tiny_carry hc (2 + ∑ _j : α, B * 2) ?_)
  filter_upwards [dyadic_tiny_N M, h, q_flicker M.U M.N g] with i ht hi he y
  rw [Pi.sub_apply, Pi.sub_apply, he]
  obtain ⟨d,hd,hg⟩ := color_round s (g i)ᵀ y ()
  refine ⟨(norm_sub_le ..).trans (add_le_add (color_le ..) ?_), d, hd, hg.trans ht⟩
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, norm_twist]
  exact mul_le_mul_of_nonneg (hi j) (color_le ..) (norm_nonneg _) (by norm_num)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Amplification
section

/-!
# Amplification on a deep bus
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

open scoped Matrix

private theorem row {α : Type} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℂ} (h : InversePair g gᴴ) (j : α) :
    ∑ i, ‖g j i‖ ^ 2 ≤ 1 := by
  have e := Matrix.ext_iff.mpr h.right j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at e
  apply le_of_eq
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, starRingEnd_apply] using e

theorem unitary_disp [StateSpace.Facts] (haw : PhaseTest.PhaseAttainment) (W : ScalarTest M) (s : Bool)
    (J : ι → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (g : ∀ i, Matrix (J i) (J i) ℂ) (hg : ∀ i, InversePair (g i) (g i)ᴴ) :
    M.eval (fun i =>
      let z : M.arena i (ComplexDigits (M.N i) (J i)) := Circuit.packPi fun _ => W.rawTest s M.N i
      StateSpace.displacement (ComplexDigits.round (g i)) z z ^ 2 / Fintype.card (J i)) = 0 := by
  obtain ⟨B,_,h⟩ := MatrixAction.halo haw W.C
  have he : M.eval (fun i => MatrixAction.ampError B (M.k i)) = 0 := by
    unfold MatrixAction.ampError
    change M.eval (fun i => _ + √(M.r i) * _) = 0
    rw [Scale.eval_add, DigitScale.eval_const, eval_sqrt_mul (negligible_const ..), zero_add]
  apply le_antisymm _ (M.eval_nonneg (.of_forall fun _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [← abs_zero, ← he, ← Scale.eval_abs]
  apply M.eval_mono
  filter_upwards [broad_N M, dyadic_tiny_N M] with i hn ht
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (J i))).eq_or_lt with he|hp
  · rw [← he, div_zero]; apply abs_nonneg
  · refine le_trans ?_ (le_abs_self _)
    exact (div_le_iff₀' hp).mpr
      ((h (W.actionFamily i) s _).amp hn ht _ (row (hg i)))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
