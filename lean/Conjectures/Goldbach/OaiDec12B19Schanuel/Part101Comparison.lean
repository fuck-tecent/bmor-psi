import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part089Path
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Ideal
section

/-!
# Reference states and the ideal approximation condition
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

/-- MatrixIso approximates a swap-like permutation exponentially well.
Only the recovery of the second coordinate from the first input
and first output is required: if the first input is the lamp, this
ensures it gets displaced. -/
def Ideal (M X : ThermalReg w) (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X)))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in w.U,
    ∃ p : Equiv.Perm (X i × X i),
      Function.Bijective (fun z => (z.1, (p z).1)) ∧
      ‖g.mat i - ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ p.pmat ℂ)‖ ≤ Real.exp (-c / w.temp i)

/-- Lamp at temperature `s`, used in global `Lamp` declarations. -/
def bulb (E : ThermalSystem w) (X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i) (s : ℝ) : E X :=
  run (MatrixIso.perm e) ((Wiring.pack (E.ghz H 0 s) (E.cold L)))

variable (E : ThermalSystem w) (X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

lemma bulb_zero : bulb E X H L e 0 = E.cold X := by
  rw [bulb, E.ghz_zero, E.pack_cold, E.run_cold]

lemma dist_bulb (h : H.Warm) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (bulb E X H L e s) (bulb E X H L e t) = Real.sqrt (H.rate / 2) * |s-t| := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [bulb, bulb, dist_run, dist_pack_right, E.dist_ghz_sq h hs ht,
    mul_pow, Real.sq_sqrt (by have := h.nonneg; positivity), sq_abs]
  simp

lemma dist_cold_bulb (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) :
    dist (E.cold X) (bulb E X H L e s) = Real.sqrt (H.rate / 2) * s := by
  rw [← bulb_zero E X H L e, dist_bulb E X H L e h le_rfl hs, zero_sub, abs_neg,
    abs_of_nonneg hs]

lemma chord_bulb (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) (t : I) :
    chord (E.cold X) (bulb E X H L e s) t = bulb E X H L e (t * s) := by
  have ht := mul_nonneg t.2.1 hs
  symm
  apply eq_chord
  · rw [dist_comm, dist_cold_bulb E X H L e h ht, dist_cold_bulb E X H L e h hs]
    exact le_of_eq (by ring)
  · rw [dist_comm, dist_bulb E X H L e h hs ht,
      abs_of_nonneg (sub_nonneg.mpr <| mul_le_of_le_one_left hs t.2.2),
      dist_cold_bulb E X H L e h hs]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Approximation
section

/-!
# Exponential approximation of matrix products

Approximation at a fixed exponent and exponential closeness both persist under finite
products when the factors have nonpositive growth.
-/

section
noncomputable section

open OAI.Analysis.BlockShear

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open Leakage Presentation Matrix Filter
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} {w : ThermalScale ι} {r s : ℝ}

section
variable {A : ι → Type*} [∀ i, SeminormedAddCommGroup (A i)]
variable {a b c d : ∀ i, A i}

structure ExpApprox (w : ThermalScale ι) (a b : ∀ i, A i) (r : ℝ) : Prop where
  left : Bound w a 0
  right : Bound w b 0
  error : Bound w (fun i => a i - b i) r

def ExpClose (w : ThermalScale ι) (a b : ∀ i, A i) : Prop :=
  ∃ r < (0 : ℝ), ExpApprox w a b r

namespace ExpApprox

lemma of_error (hr : r ≤ 0) (hb : Bound w b 0)
    (h : Bound w (fun i => a i - b i) r) : ExpApprox w a b r :=
  ⟨by simpa using (h.mono hr).add hb, hb, h⟩

lemma refl (h : Bound w a 0) : ExpApprox w a a r :=
  ⟨h, h, by simp only [sub_self]; exact bound_zero w⟩

lemma symm (h : ExpApprox w a b r) : ExpApprox w b a r :=
  ⟨h.right, h.left, by simpa using h.error.neg⟩

lemma mono (h : ExpApprox w a b r) (e : r ≤ s) : ExpApprox w a b s :=
  ⟨h.left, h.right, h.error.mono e⟩

lemma trans (h : ExpApprox w a b r) (g : ExpApprox w b c r) : ExpApprox w a c r :=
  ⟨h.left, g.right, by simpa using h.error.add g.error⟩

lemma congr (h : ExpApprox w a b r)
    (e : ∀ᶠ i in w.U, a i = c i) (f : ∀ᶠ i in w.U, b i = d i) :
    ExpApprox w c d r :=
  ⟨h.left.congr e, h.right.congr f, h.error.congr <|
    (e.and f).mono fun i he => by rw [he.1, he.2]⟩

lemma traces (h : ExpApprox w a b r) (hr : r < 0) : ExpClose w a b :=
  ⟨r, hr, h⟩

end ExpApprox
namespace ExpClose

lemma of_error (hr : r < 0) (hb : Bound w b 0)
    (h : Bound w (fun i => a i - b i) r) : ExpClose w a b :=
  (ExpApprox.of_error hr.le hb h).traces hr

lemma left (h : ExpClose w a b) : Bound w a 0 := h.choose_spec.2.left

lemma right (h : ExpClose w a b) : Bound w b 0 := h.choose_spec.2.right

lemma error (h : ExpClose w a b) : ∃ r < (0 : ℝ), Bound w (fun i => a i - b i) r :=
  ⟨_, h.choose_spec.1, h.choose_spec.2.error⟩

lemma exp (h : ExpClose w a b) :
    ∃ t > (0 : ℝ), ∀ᶠ i in w.U, ‖a i - b i‖ ≤ Real.exp (-t / w.temp i) := by
  obtain ⟨r, hr, e⟩ := h.error
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  exact ⟨-t, neg_pos.mpr ht', by simpa only [neg_neg] using e t ht⟩

lemma refl (h : Bound w a 0) : ExpClose w a a :=
  ⟨-1, neg_one_lt_zero, ExpApprox.refl h⟩

lemma symm (h : ExpClose w a b) : ExpClose w b a :=
  h.choose_spec.2.symm.traces h.choose_spec.1

lemma trans (h : ExpClose w a b) (g : ExpClose w b c) : ExpClose w a c := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, g⟩ := g
  exact ((h.mono (le_max_left r s)).trans (g.mono (le_max_right _ _))).traces (max_lt hr hs)

lemma congr (h : ExpClose w a b)
    (e : ∀ᶠ i in w.U, a i = c i) (f : ∀ᶠ i in w.U, b i = d i) :
    ExpClose w c d :=
  (h.choose_spec.2.congr e f).traces h.choose_spec.1

end ExpClose
end

variable {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
  {J : Type*}

section
variable {a b c d : ∀ i, Matrix (n i) (n i) ℂ}

lemma ExpApprox.mul (h : ExpApprox w a b r) (g : ExpApprox w c d r) :
    ExpApprox w (fun i => a i * c i) (fun i => b i * d i) r := by
  refine ⟨(h.left.mmul g.left).mono (by rw [add_zero]),
    (h.right.mmul g.right).mono (by rw [add_zero]), ?_⟩
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] using
    ((h.error.mmul g.left).mono (show r + 0 ≤ r by rw [add_zero])).add
      ((h.right.mmul g.error).mono (by rw [zero_add]))

lemma ExpClose.mul (h : ExpClose w a b) (g : ExpClose w c d) :
    ExpClose w (fun i => a i * c i) (fun i => b i * d i) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, g⟩ := g
  exact ((h.mono (le_max_left r s)).mul (g.mono (le_max_right _ _))).traces (max_lt hr hs)

end

section
variable {a b : J → ∀ i, Matrix (n i) (n i) ℂ}

lemma expApprox_prod (l : List J) (h : ∀ j ∈ l, ExpApprox w (a j) (b j) r) :
    ExpApprox w (fun i => (l.map fun j => a j i).prod)
      (fun i => (l.map fun j => b j i).prod) r := by
  induction l with
  | nil => exact ExpApprox.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

lemma expClose_prod (l : List J) (h : ∀ j ∈ l, ExpClose w (a j) (b j)) :
    ExpClose w (fun i => (l.map fun j => a j i).prod)
      (fun i => (l.map fun j => b j i).prod) := by
  induction l with
  | nil => exact ExpClose.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

lemma moderate_prod (l : List J) (h : ∀ j ∈ l, Moderate w (a j)) :
    Moderate w (fun i => (l.map fun j => a j i).prod) := by
  induction l with
  | nil => exact moderate_one w
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h j List.mem_cons_self).mmul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))

end

section Ideal

lemma bound_mode_pmat (w : ThermalScale ι) (m : ι → Type*) [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (e : ∀ i, Equiv.Perm (n i)) :
    Bound w (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ) 0 :=
  ((bound_one w).kronecker (bound_pmat w e)).mono (by rw [add_zero])

variable {a : J → ∀ i, Matrix (m i × n i) (m i × n i) ℂ}

lemma expClose_prod_pmat (l : List J) {e : J → ∀ i, Equiv.Perm (n i)}
    (h : ∀ j ∈ l, ExpClose w (a j)
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e j i).pmat ℂ)) :
    ExpClose w (fun i => (l.map fun j => a j i).prod)
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (l.map fun j => e j i).prod.pmat ℂ) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Equiv.pmat_one, one_kronecker_one]
    exact ExpClose.refl (bound_one w)
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.pmat_mul_perm]
    have t := (h j List.mem_cons_self).mul (ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))
    simpa only [← mul_kronecker_mul, Matrix.one_mul] using t

end Ideal

section Dilation

variable {a b : ∀ i, Matrix (m i × n i) (m i × n i) ℂ}

lemma ExpApprox.blockDilation_error (h : ExpApprox w a b r) :
    Bound w (fun i => (blockDilation (a i)).val - (blockDilation (b i)).val) r ∧
    Bound w (fun i => (blockDilation (a i))⁻¹.val - (blockDilation (b i))⁻¹.val) r := by
  have ha : Bound w (fun i => ‖a i‖) 0 :=
    h.left.of_norm_le (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  have hb : Bound w (fun i => ‖b i‖) 0 :=
    h.right.of_norm_le (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  let R i := ‖a i‖ + ‖b i‖
  have ht : Bound w (fun i => 2 + R i) 0 :=
    (bound_const w _).add (ha.add hb)
  have hK : Bound w (fun i => 3 * (2 + R i)^2) 0 := by
    simpa only [sq, add_zero] using (bound_const w 3).mul (ht.mul ht)
  have e i := blockDilation_sub (show ‖a i‖ ≤ R i from le_add_of_nonneg_right (norm_nonneg _))
    (show ‖b i‖ ≤ R i from le_add_of_nonneg_left (norm_nonneg _))
  constructor
  · refine (hK.of_norm_le_mul h.error (.of_forall fun i => ?_)).mono (by rw [zero_add])
    rw [Real.norm_of_nonneg (by positivity)]
    exact (e i).1
  · refine (hK.of_norm_le_mul h.error (.of_forall fun i => ?_)).mono (by rw [zero_add])
    rw [Real.norm_of_nonneg (by positivity)]
    exact (e i).2

lemma ExpClose.blockDilation_close {e : ∀ i, Equiv.Perm (n i)}
    (h : ExpClose w a (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ))
    (he : ∀ᶠ i in w.U, e i * e i = 1) :
    ExpClose w (fun i => (blockDilation (a i)).val)
      (fun i => (1 : Matrix (Fin 2 × m i) (Fin 2 × m i) ℂ) ⊗ₖ (e i).pmat ℂ) ∧
    ExpClose w (fun i => (blockDilation (a i))⁻¹.val)
      (fun i => (1 : Matrix (Fin 2 × m i) (Fin 2 × m i) ℂ) ⊗ₖ (e i).pmat ℂ) := by
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨a,b⟩ := t.blockDilation_error
  have hae : ∀ᶠ i in w.U, (e i).pmat ℂ * (e i).pmat ℂ = 1 :=
    he.mono fun i ha => by rw [← Equiv.pmat_mul_perm, ha, Equiv.pmat_one]
  constructor
  · refine ExpClose.of_error hr (bound_mode_pmat w _ e) (a.congr (hae.mono fun i h => ?_))
    rw [blockDilation_perfect _ h]
  · refine ExpClose.of_error hr (bound_mode_pmat w _ e) (b.congr (hae.mono fun i h => ?_))
    rw [blockDilation_perfect_inv _ h]

end Dilation

section Twist
variable {a a' : ∀ i, Matrix (m i × n i) (m i × n i) ℂ}
variable {e : ∀ i, Equiv.Perm (n i)}

/-- Pulling an exponential approximation back along a permutation approximates the conjugate
label permutation. -/
lemma ExpClose.pullback (t : ∀ i, Equiv.Perm (n i))
    (h : ExpClose w a (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ (e i).pmat ℂ))
    (ha : ∀ᶠ i in w.U, a' i =
        ((1 : Matrix (m i) (m i) ℂ) ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i *
        ((1 : Matrix (m i) (m i) ℂ) ⊗ₖ (t i).pmat ℂ)) :
    ExpClose w a'
      (fun i => (1 : Matrix (m i) (m i) ℂ) ⊗ₖ ((t i)⁻¹ * e i * t i).pmat ℂ) := by
  refine (((ExpClose.refl (bound_mode_pmat w m (fun i => (t i)⁻¹))).mul h).mul
    (ExpClose.refl (bound_mode_pmat w m t))).congr
      (ha.mono fun _ h' => h'.symm) (.of_forall fun i => ?_)
  rw [Equiv.pmat_mul_perm, Equiv.pmat_mul_perm,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end Twist

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Quadrilateral
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

section
variable {X : Type*} [MetricSpace X] [Space X]

/-- Recover `p` from the operator `g` and the lamp ray `b`. Here
`o` is the origin, `e` is the outer reading (one unit out on that
ray), `t` is small so `b` is far out, and `p` itself includes the
outer reading.

Pins the error to (1) any excess of the seed's squared distance over
the lamp's; (2) t² times lamp squared distance; (3) a *polarization*,
ideally tiny by weak calibration of p. -/
theorem recover_sq (p o e b : X) (t : I)
    (g : X → X) (hg : Isometry g) (hgo : g o = o)
    (he : e = chord o b t)
    (prod : dist p b ^ 2 = dist p e ^ 2 + dist e b ^ 2)
    (diag : 2 * dist e o ^ 2 ≤ dist e (g e) ^ 2) :
    dist p (chord (g e) b t) ^ 2 ≤
      (dist p e ^ 2 - dist e o ^ 2) + (t : ℝ)^2 * dist e o ^ 2 +
      2 * (1 - (t : ℝ)) * cross p (g p) o (g e) := by
  refine (cn _ _ _ _).trans ?_
  have aux (z : X) : dist (g z) o = dist z o :=
    (congrArg (dist (g z)) hgo.symm).trans (hg.dist_eq z o)
  have inequality := cn o b t (g e)
  rw [← he, dist_comm _ e, aux] at inequality
  rw [prod, cross, aux, hg.dist_eq]
  subst e
  simp only [dist_chord_left, dist_chord_right] at inequality diag ⊢
  have t' := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * (inequality + diag)

end

open Circuit Presentation Filter
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w)
    (M X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

/-- Dot: lamp plus ancillas, principal point to which we apply the
arithmetic operator. -/
def dot (s : ℝ) : E ((GateSystem.pair M (GateSystem.pair X X))) :=
  (Wiring.pack (E.cold M) (Wiring.pack (bulb E X H L e s) (E.cold X)))

lemma dot_zero : dot E M X H L e 0 = E.cold _ := by
  rw [dot, bulb_zero, E.pack_cold, E.pack_cold]

lemma chord_dot (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) (t : I) :
    chord (E.cold _) (dot E M X H L e s) t = dot E M X H L e (t*s) := by
  rw [dot, dot, ← chord_bulb E X H L e h hs]
  symm
  rw [(isometry_pack_right (E.cold X)).map_chord, (isometry_pack_left (E.cold M)).map_chord,
    E.pack_cold, E.pack_cold]

/-- Splitting into two copies of X, a lamp in the first permits
permutations of the second (cold) register controlled on all of
the first, not just the heated part. -/
private lemma bulb_ctrl (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (p : ∀ i, Equiv.Perm (X i × X i)) (hp : ∀ i z, (p i z).1 = z.1) :
    run (MatrixIso.perm p) ((Wiring.pack (bulb E X H L e s) (E.cold X))) = (Wiring.pack (bulb E X H L e s) (E.cold X)) := by
  let d (i) : (X i × X i) ≃ (H i × (L i × X i)) :=
    ((e i).symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let q (i) := ((d i).symm.trans (p i)).trans (d i)
  have hq (i) (z) : (q i z).1 = z.1 := by
    obtain ⟨y,rfl⟩ := (d i).surjective z
    change ((d i) (p i ((d i).symm (d i y)))).1 = (d i y).1
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun x => ((e i).symm x).1) (hp i y)
  let D : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair H (GateSystem.pair L X))) := (GateSystem.seq (GateSystem.par (invG (MatrixIso.perm e)) idG) assocG)
  have hsq : (GateSystem.seq (MatrixIso.perm p) D) = (GateSystem.seq D (MatrixIso.perm q)) := by
    dsimp only [D]
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar (MatrixIso.PermTrace.stepInv
        (MatrixIso.PermTrace.leaf _ _ _)) MatrixIso.perm_idG) MatrixIso.perm_assocG))
        (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepPar
        (MatrixIso.PermTrace.stepInv (MatrixIso.PermTrace.leaf _ _ _)) MatrixIso.perm_idG)
        MatrixIso.perm_assocG) (MatrixIso.PermTrace.leaf _ _ _)) ?_
    intro i z
    change d i (p i z) = d i (p i ((d i).symm (d i z)))
    rw [Equiv.symm_apply_apply]
  apply run_injective D
  rw [← run_seq, hsq, run_seq, bulb]
  dsimp only [D]
  rw [run_seq, run_par, run_inv, run_id, run_assoc, E.pack_cold]
  rw [← E.ghz_zero]
  have hX : X.Warm := (h.pair l).equiv e
  exact E.ghz_ctrl (X := H) (Y := (GateSystem.pair L X)) q hq h (l.pair hX) le_rfl le_rfl hs

private lemma diag (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (p : ∀ i, Equiv.Perm (X i × X i))
    (hp : ∀ i, Function.Bijective (fun z => (z.1, (p i z).1))) :
    dist (dot E M X H L e s)
       (run ((GateSystem.par idG (MatrixIso.perm p))) (dot E M X H L e s)) ^ 2 =
      2 * dist (dot E M X H L e s) (E.cold _) ^ 2 := by
  -- r fixes input and swaps output of p back to RHS lamp.
  let a (i) := Equiv.ofBijective _ (hp i)
  let r (i) := ((p i).symm.trans (a i)).trans (Equiv.prodComm _ _)
  have hr (i) (z) : (r i z).1 = z.1 := by
    change (p i ((p i).symm z)).1 = _
    exact congrArg Prod.fst ((p i).apply_symm_apply z)
  let R : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X)) := MatrixIso.perm r
  have he : (GateSystem.seq (MatrixIso.perm (X := (GateSystem.pair X X)) p) R) = (GateSystem.seq (MatrixIso.perm a) swapG) := by
    dsimp only [R]
    refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        (MatrixIso.PermTrace.leaf _ _ _)) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
        MatrixIso.perm_swapG) ?_
    intro i z
    change (a i ((p i).symm (p i z))).swap = (a i z).swap
    rw [Equiv.symm_apply_apply]
  rw [dot, run_par, run_id, ← E.pack_cold M, ← E.pack_cold X X, dist_pack_left, dist_pack_left]
  rw [← dist_run R, ← run_seq, he, run_seq,
    bulb_ctrl E X H L e h l hs a (fun _ _ => rfl),
    run_swap, show run R _ = _ from bulb_ctrl E X H L e h l hs r hr, sq_pack, dist_pack_right]
  rw [two_mul, dist_comm (E.cold X)]

variable [E.Buffered]

private lemma liquid_dot (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) :
    VanishingTail (E.cold _) (dot E M X H L e s) := by
  rw [dot, bulb, ← E.pack_cold M, ← E.pack_cold X X, liquid_pack_iff, liquid_pack_iff]
  refine ⟨.refl _, ?_, .refl _⟩
  rw [← E.run_cold (X := (GateSystem.pair H L)) e, ← E.pack_cold, liquid_run_iff, liquid_pack_iff]
  refine ⟨?_, .refl _⟩
  rw [← E.ghz_zero]
  apply liquid_of_exists
  intro ε hε
  let d := dist (E.ghz H 0 0) (E.ghz H 0 s)
  let r := (100 * d^2 + 1) / ε
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, le_of_mul_le_mul_left ?_ hr⟩
  refine (ThermalSystem.Buffered.tailNorm_ghz (E := E) h le_rfl hs r).trans ?_
  rw [show r * ε = 100*d^2+1 from div_mul_cancel₀ _ hε.ne']
  exact le_add_of_nonneg_right zero_le_one

private lemma run_near {A : ThermalReg w} (d u : (GateSystem.Gate A A)) {r : ℝ} (hr : 0 < r)
    (hu : ∀ i, ‖u.back i‖ ≤ 1)
    (h : ∀ᶠ i in w.U, ‖d.mat i - u.mat i‖ ≤ Real.exp (-3*r / w.temp i)) (x : E A) :
    dist (run d x) (run u x) ≤ 2 * tailNorm (E.cold _) x r := by
  rw [← dist_run (invG u), run_inv, ← run_seq]
  refine ThermalSystem.Buffered.dist_run_close _ hr ?_ x
  filter_upwards [h] with i hi
  rw [MatrixIso.mat_seq, MatrixIso.mat_invG, ← u.backward i, ← mul_sub]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans hi)

/-- Unpack the ideal permutation comparison on states. -/
private lemma unpack (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X)))) (hg : Ideal M X g) :
    ∃ r : ℝ, 0 < r ∧ ∃ p : ∀ i, Equiv.Perm (X i × X i),
      (∀ i, Function.Bijective (fun z => (z.1, (p i z).1))) ∧
      ∀ x : E ((GateSystem.pair M (GateSystem.pair X X))),
        dist (run g x) (run ((GateSystem.par idG (MatrixIso.perm p))) x) ≤ 2 * tailNorm (E.cold _) x r := by
  obtain ⟨c,hc,h⟩ := hg
  have choice (i : ι) (ok : Equiv.Perm (X i × X i) → Prop) :
      ∃ p : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (p z).1)) ∧
      ((∃ q : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (q z).1)) ∧ ok q)
        → ok p) := by
    by_cases h : ∃ q : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (q z).1)) ∧ ok q
    · obtain ⟨q,hq,eq⟩ := h
      exact ⟨q,hq,fun _ => eq⟩
    · exact ⟨Equiv.prodComm _ _, Function.bijective_id, fun h' => (h h').elim⟩
  choose p hp pe using fun i => choice i (fun p =>
    ‖g.mat i - ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ p.pmat ℂ)‖ ≤ Real.exp (-c / w.temp i))
  refine ⟨c/3, by positivity, p, hp, fun x => run_near E _ _ (by positivity) ?_ ?_ x⟩
  · intro i
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    exact Equiv.norm_pmat_le _
  · filter_upwards [h] with i hi
    rw [show -3 * (c/3) = -c by ring]
    exact pe i hi

lemma run_cold (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X)))) (hg : Ideal M X g) :
    run g (E.cold _) = E.cold _ := by
  obtain ⟨r,_,p,_,h⟩ := unpack E M X g hg
  specialize h (E.cold _)
  rw [tailNorm_self, mul_zero, MatrixIso.perm_idG, MatrixIso.perm_par, E.run_cold] at h
  exact dist_le_zero.mp h

private lemma displacement_aux {A : ThermalReg w} (g u : (GateSystem.Gate A A)) (x : E A) {r : ℝ} (hr : 0 < r)
    (hx : VanishingTail (E.cold A) x)
    (hg : run g (E.cold A) = E.cold A)
    (near : ∀ y : E A, dist (run g y) (run u y) ≤ 2 * tailNorm (E.cold _) y r)
    (dg : ∀ t : I, let y := chord (E.cold A) x t
      dist y (run u y) ^ 2 = 2 * dist y (E.cold A) ^ 2) :
    2 * dist x (E.cold A) ^ 2 ≤ dist x (run g x) ^ 2 := by
  -- Compare germs along the ray to x: the ratio at any radius bounds
  -- the initial ratio, where near and the diagonal give √2.
  rw [dist_comm x]
  unfold VanishingTail at hx
  have lim :
      Tendsto (fun s => (dist x (run g x) + 2 * tailNorm (E.cold _) x s)^2) atTop
        (𝓝 (dist x (run g x) ^ 2)) := by
    simpa using ((hx.const_mul 2).const_add (dist x (run g x))).pow 2
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  have sp : 0 < s := hr.trans_le hs
  let t : I := ⟨r/s, ⟨by positivity, div_le_one_of_le₀ hs sp.le⟩⟩
  have tp : 0 < (t : ℝ) := div_pos hr sp
  let y := chord (E.cold A) x t
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  rw [mul_left_comm _ 2, ← mul_pow, ← dist_chord_left, ← dg t, ← mul_pow]
  refine pow_le_pow_left₀ dist_nonneg ?_ _
  rw [mul_add, mul_left_comm (t : ℝ) 2]
  refine (dist_triangle _ (run g y) _).trans (add_le_add ?_ ?_)
  · dsimp only [y]
    rw [(isometry_run g).map_chord, hg]
    exact dist_chord_tip _ _ _ _
  · rw [← tailNorm_chord, show (t : ℝ) * s = r from div_mul_cancel₀ _ sp.ne']
    exact near y

lemma displacement_lower (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X)))) (hg : Ideal M X g)
    (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s) :
    2 * dist (dot E M X H L e s) (E.cold _) ^ 2 ≤
      dist (dot E M X H L e s) (run g (dot E M X H L e s)) ^ 2 := by
  obtain ⟨r,hr,p,hp,near⟩ := unpack E M X g hg
  refine displacement_aux E _ _ _ hr (liquid_dot E M X H L e h hs)
    (run_cold E M X g hg) near ?_
  intro t
  dsimp only
  rw [chord_dot E M X H L e h hs]
  exact diag E M X H L e h l (mul_nonneg t.2.1 hs) p hp

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement
section

/-!
# Displacement along a product

Leakage bounds for a matrix and its inverse control displacement. For block dilations a
forward estimate suffices. We propagate the bounds through a finite product and a final
perturbation.
-/

section
noncomputable section

open OAI.Analysis.BlockShear OAI.Combinatorics

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open OAI.Analysis.MatrixNorm

open Matrix Filter Circuit Presentation Leakage
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold)
variable {A : ThermalReg w}

private lemma exists_quarterTurn [TightFix E] :
    ∃ q : (GateSystem.Gate (double w) (double w)), (∀ i, q.mat i = !![0, -1; 1, 0]) ∧ run q (E.cold (double w)) = E.cold (double w) := by
  let Q := !![(0 : ℂ), -1; 1, 0]
  have h : Q * Q = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  let q : (GateSystem.Gate (double w) (double w)) :=
    ⟨fun _ => Q, fun _ => -Q,
      .tight (fun _ => show Q * -Q = 1 by rw [Matrix.mul_neg, h, neg_neg])
        (fun _ => show -Q * Q = 1 by rw [Matrix.neg_mul, h, neg_neg])
        (bound_const w Q) (bound_const w (-Q))⟩
  exact ⟨q, fun _ => rfl, TightFix.run_tight q (bound_const w Q) (bound_const w (-Q))⟩

private lemma run_quarterTurn (q : (GateSystem.Gate (double w) (double w)))
    (mat : ∀ i, q.mat i = !![0, -1; 1, 0])
    (fix : run q (E.cold (double w)) = E.cold (double w)) (x y : E A) :
    run ((GateSystem.par q idG)) (P.paste y x) = P.paste x y := by
  have bd : Bound w (fun i => (-1 : Matrix (A i) (A i) ℂ)) 0 := (bound_one w).neg
  let minus : (GateSystem.Gate A A) :=
    ⟨fun _ => -1, fun _ => -1, .tight (by simp) (by simp) bd bd⟩
  have aux (x y : E A) :
      run ((GateSystem.par q idG)) (P.paste y x) = P.paste (run minus x) (run idG y) := by
    rw [← P.run_rev_paste, ← run_seq]
    apply P.run_block_paste
    refine .of_forall fun i => ?_
    rw [MatrixIso.mat_seq, MatrixIso.mat_par, MatrixIso.mat_par, mat, MatrixIso.mat_perm, MatrixIso.mat_idG,
      ← mul_kronecker_mul, mul_one]
    have h : !![0, -1; 1, 0] *
        (Equiv.swap 0 1 : Equiv.Perm (Fin 2)).pmat ℂ = !![-1, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Equiv.pmat_apply]
    rw [h]
    ext ⟨j,a⟩ ⟨k,b⟩
    fin_cases j <;> fin_cases k <;> norm_num [rowBlockDiagonal_apply, minus]
  have scalar : run minus x = x := by
    have d := P.dist_paste_sq (run minus x) (run idG x) x x
    rw [← aux, P.paste_self, run_par, fix, run_id, dist_self, dist_self] at d
    exact dist_eq_zero.mp (by nlinarith)
  rw [aux, scalar, run_id]

lemma dist_seq_le (a b : (GateSystem.Gate A A)) (x y z : E A) :
    dist (run ((GateSystem.seq a b)) x) z ≤ dist (run a x) y + dist (run b y) z := by
  rw [run_seq]
  exact (dist_triangle _ (run b y) _).trans_eq (by rw [dist_run])

variable [ShearLaws] [TightFix E]

lemma exists_shearStep {a : PostMat A} (ha : Moderate w a) :
    ∃ g : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)),
      (∀ i, g.mat i = (shearStep (a i)).val) ∧
      ∀ x y : E A, dist (run g (P.paste y x)) (P.paste x y) = P.leak x y a := by
  obtain ⟨q,mat,fix⟩ := exists_quarterTurn (E := E)
  refine ⟨(GateSystem.seq (((GateSystem.par q idG))) (Leakage.shear A a)), fun i => ?_, fun x y => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_par, mat, MatrixIso.mat_idG, shearStep_factor,
      quarterTurn_kronecker, shear_mat _ ha]
  · rw [run_seq, run_quarterTurn P q mat fix, dist_comm]
    rfl

lemma exists_triple {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b) :
    ∃ g : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)),
      (∀ i, g.mat i = (triple (a i) (b i)).val) ∧
      ∀ x y : E A, dist (run g (P.paste y x)) (P.paste x y) ≤
        2 * P.leak x y a + P.leak y x b := by
  obtain ⟨u,ma,da⟩ := exists_shearStep P ha
  obtain ⟨v,mb,db⟩ := exists_shearStep P hb
  refine ⟨(GateSystem.seq u (((GateSystem.seq v u)))), fun i => ?_, fun x y => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_seq, ma, mb, triple_factor]
  · refine ((dist_seq_le _ _ _ (P.paste x y) _).trans
      (add_le_add le_rfl (dist_seq_le _ _ _ (P.paste y x) _))).trans ?_
    rw [da,db]; exact le_of_eq (by ring)

lemma dist_run_le_leak_cross (x y : E A) (g : (GateSystem.Gate A A))
    (h : Moderate w g.mat) (k : Moderate w g.back) :
    dist (run g x) y ≤ 2 * P.leak x y g.mat + P.leak y x g.back := by
  obtain ⟨v,m,d⟩ := exists_triple P h k
  have e : run v (P.paste y x) = P.paste (run (invG g) y) (run g x) := by
    apply P.run_block_paste
    refine .of_forall fun i => ?_
    rw [m, triple_exact _ _ (g.forward _) (g.backward _), MatrixIso.mat_invG]
    ext ⟨i',a⟩ ⟨j',b⟩
    rw [rowBlockDiagonal_apply]
    fin_cases i' <;> fin_cases j' <;> rfl
  have e' : dist (run (invG g) y) x = dist (run g x) y := by
    rw [← dist_run g, run_inv', dist_comm]
  refine le_trans ?_ (d x y)
  apply le_of_sq_le_sq _ dist_nonneg
  rw [e, P.dist_paste_sq, e']
  exact le_of_eq (by ring)

lemma dist_run_le_leak (x : E A) (g : (GateSystem.Gate A A))
    (h : Moderate w g.mat) (k : Moderate w g.back) :
    dist (run g x) x ≤ 2 * P.leak x x g.mat + P.leak x x g.back :=
  dist_run_le_leak_cross P x x g h k

lemma dist_le_leak (x y : E A) :
    dist x y ≤ 2 * P.leak x y (fun _ => 1) + P.leak y x (fun _ => 1) := by
  have h := dist_run_le_leak_cross P x y idG (moderate_one w) (moderate_one w)
  rw [run_id] at h
  exact h

variable {M : ThermalReg w}

lemma exists_blockDilation {a : PostMat ((GateSystem.pair M A))} (ha : Moderate w a) :
    ∃ g : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (double w) M))) A))) (((GateSystem.pair (((GateSystem.pair (double w) M))) A)))),
      (∀ i, g.mat i = (blockDilation (a i)).val) ∧
      ∀ x : E A, dist (run g ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x))) ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x)) ≤
        3 * P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) a := by
  obtain ⟨v,m,d⟩ := exists_triple P ha ha
  refine ⟨(GateSystem.seq assocG (((GateSystem.seq v (invG assocG))))), fun i => ?_, fun x => ?_⟩
  · rw [MatrixIso.mat_seq, MatrixIso.mat_seq, m, blockDilation_val, reshuffle, Equiv.reindex_pmat]
    rfl
  · have dx := d ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x))
    rw [P.paste_self] at dx
    rw [run_seq, run_seq, ← dist_run assocG, run_inv', ← E.pack_cold, run_assoc]
    exact dx.trans_eq (by ring)

lemma dist_run_blockDilation {a : PostMat ((GateSystem.pair M A))} (ha : Moderate w a)
    (g : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (double w) M))) A))) (((GateSystem.pair (((GateSystem.pair (double w) M))) A)))))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (a i)).val) (x : E A) :
    dist (run g ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x))) ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x)) ≤
      3 * P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)) a := by
  obtain ⟨_,m,d⟩ := exists_blockDilation P ha
  rw [E.run_congr (hg.mono fun i e => e.trans (m i).symm)]
  exact d x

/-- Composable word of steps of leakage at most `r`: crude exponential
estimate suitable for words of bounded length. -/
lemma leak_chain {J : Type*} {s t : J → E A} {x y : E A} {l : List J}
    (h : IsDirectedWalk s t l x y) {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat A) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, P.leak (s j) (t j) (a j) ≤ r) :
    P.leak x y (fun i => (l.map fun j => a j i).prod) ≤ 4 ^ l.length * r := by
  induction l generalizing y with
  | nil =>
    cases IsDirectedWalk.iff_nil.mp h
    simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul, P.law.one]
  | cons j l ih =>
    obtain ⟨rfl, wt⟩ := IsDirectedWalk.iff_cons.mp h
    have ha' k (hk : k ∈ l) := ha k (List.mem_cons_of_mem _ hk)
    have hl' k (hk : k ∈ l) := hl k (List.mem_cons_of_mem _ hk)
    have tl := ih wt ha' hl'
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine (P.law.mul _ (s j) _ (ha j List.mem_cons_self) (moderate_prod l ha')).trans ?_
    rw [pow_succ]
    have : r ≤ 4 ^ l.length * r := le_mul_of_one_le_left hr
      (one_le_pow₀ (by norm_num))
    linarith [hl j List.mem_cons_self]

lemma leak_range (x : ℕ → E A) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (a : ℕ → PostMat A) (ha : ∀ j < n, Moderate w (a j))
    (hl : ∀ j < n, P.leak (x j) (x (j+1)) (a j) ≤ r) :
    P.leak (x 0) (x n)
      (fun i => ((List.range n).reverse.map fun j => a j i).prod) ≤ 4 ^ n * r := by
  simpa only [List.length_reverse, List.length_range] using
    leak_chain P (IsDirectedWalk.range x n) hr a
      (fun j h => ha j (List.mem_range.mp (List.mem_reverse.mp h)))
      (fun j h => hl j (List.mem_range.mp (List.mem_reverse.mp h)))

section Perturb

variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

omit [TightFix E] in
lemma leak_perturb (tail : P.Tailed fee) (x y o : E A) {s : ℝ} (hs : 0 ≤ s)
    {d : ℝ} (hx : fee x o s ≤ d) (hy : fee o y s ≤ d)
    {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b)
    (h : P.leak o o (scale w (2*s) (fun i => b i - a i)) = 0) :
    P.leak x y b ≤ P.leak x y a + 12*d := by
  have sh : Moderate w (scale w (2*s) (fun i => b i - a i)) :=
    (hb.sub ha).scale _
  have sl := P.law.slide tail x y o o hs hx hy sh
  rw [h, mul_zero, zero_add, scale_scale, neg_add_cancel, scale_zero] at sl
  have add := P.law.add x y ha (hb.sub ha)
  simpa only [add_sub_cancel] using add.trans (add_le_add le_rfl sl)

lemma leak_perturb_cold (tail : P.Tailed fee) (x y : E A) {s : ℝ} (hs : 0 ≤ s)
    {d : ℝ} (hx : fee x (E.cold A) s ≤ d) (hy : fee (E.cold A) y s ≤ d)
    {a b : PostMat A} (ha : Moderate w a) (hb : Moderate w b)
    (h : Bound w (fun i => b i - a i) (-(2*s))) :
    P.leak x y b ≤ P.leak x y a + 12*d :=
  leak_perturb P tail x y _ hs hx hy ha hb
    (P.law.cold A ((h.scale _).mono (by rw [add_neg_cancel])))

/-- In a closed walk with bounded leakage, a tail estimate controls the effect of perturbing
the matrix product. This bounds the displacement of the block dilation, including for
representatives of ultralimit states. -/
lemma dist_run_chain (tail : P.Tailed fee)
    {J : Type*} {l : List J} {s t : J → E ((GateSystem.pair M A))} (x : E A)
    (h : IsDirectedWalk s t l ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x)))
    {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat ((GateSystem.pair M A))) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, P.leak (s j) (t j) (a j) ≤ r)
    {R d : ℝ} (hR : 0 ≤ R)
    (hx : fee ((Wiring.pack (E.cold M) x)) (E.cold ((GateSystem.pair M A))) R ≤ d)
    (hy : fee (E.cold ((GateSystem.pair M A))) ((Wiring.pack (E.cold M) x)) R ≤ d)
    (b : PostMat ((GateSystem.pair M A))) (hb : Moderate w b)
    (err : Bound w (fun i => b i - (l.map fun j => a j i).prod) (-(2*R)))
    (g : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (double w) M))) A))) (((GateSystem.pair (((GateSystem.pair (double w) M))) A)))))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (b i)).val) :
    dist (run g ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x))) ((Wiring.pack (E.cold ((GateSystem.pair (double w) M))) x)) ≤
      3 * (4 ^ l.length * r + 12*d) :=
  (dist_run_blockDilation P hb g hg x).trans
    (mul_le_mul_of_nonneg_left
      ((leak_perturb_cold P tail _ _ hR hx hy (moderate_prod l ha) hb err).trans
        (add_le_add (leak_chain P h hr a ha hl) le_rfl)) (by norm_num))

end Perturb

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Criterion
section

/-!
# A sufficient condition for recovery

At each tolerance, `CanSwap` requires a single arithmetic operator that
works simultaneously for every phase and sampled state. `RecoveryCriterion`
asserts that this condition gives an admissible pair.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration Pairing

structure Lamp (X : Rack) where
  hi : Rack
  lo : Rack
  perm : Pairing.Perm (hi.prod lo) X
  temp : ℕ → ℝ

namespace Lamp

variable {X : Rack} (L : Lamp X) (p : Plan) (n : ℕ) (E : ThermalSystem (p.sky n))

structure Valid : Prop where
  sized : p.Sized X
  dy_hi : ∀ᶠ n in p.U, (L.hi n).Dyadic
  dy_lo : ∀ᶠ n in p.U, (L.lo n).Dyadic
  small : ∃ C, ∀ᶠ n in p.U, 0 ≤ L.temp n ∧ L.temp n ≤ C * p.K n

def on : StateLimit E (X.post p n) :=
  StateLimit.pure E (bulb E _ (L.hi.post p n) (L.lo.post p n) (L.perm n) (L.temp n))

variable {p}

def family (f : SelectedScales p) (E : StateFamily f) : Family f E X :=
  fun i s _ => L.on p (f.n i) (E i s)

variable {L}

lemma Valid.sized_prod (h : L.Valid p) : p.Sized (L.hi.prod L.lo) :=
  h.sized.mono <| .of_forall fun n => .of_forall fun b =>
    (congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (L.perm n b))).le

lemma Valid.ready (h : L.Valid p) :
    ∀ᶠ n in p.U, (L.hi.post p n).Warm ∧ (L.lo.post p n).Warm ∧ 0 ≤ L.temp n := by
  obtain ⟨_, hs⟩ := h.small
  exact (h.sized_prod.fst.warm h.dy_hi).and
    ((h.sized_prod.snd.warm h.dy_lo).and (hs.mono fun _ a => a.1))

lemma Valid.bounded (h : L.Valid p) :
    ∃ C : ℝ, ∀ᶠ n in p.U, ∀ E, dist (L.on p n E) (StateLimit.cold E _) ≤ C := by
  obtain ⟨K, hs⟩ := h.small
  obtain ⟨M, hm⟩ := h.sized_prod.fst.rate_bound
  refine ⟨√(M * (K^2 / 2)), ?_⟩
  filter_upwards [h.ready, hs, hm] with n r t b E
  rw [dist_comm, on, StateLimit.cold, StateLimit.dist_pure,
    dist_cold_bulb _ _ _ _ _ r.1 t.1]
  have hrate := r.1.nonneg
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.1 t.2 _)
    (div_nonneg hrate (by norm_num : (0:ℝ) ≤ 2))).trans
  linear_combination K^2 / 2 * b.2

lemma Valid.fee (h : L.Valid p) :
    ∃ C : ℝ, ∀ᶠ n in p.U, ∀ (E : ThermalSystem (p.sky n)) [E.Buffered] s,
      s * tailNorm (StateLimit.cold E _) (L.on p n E) s ≤ C := by
  obtain ⟨M, hm⟩ := h.bounded
  refine ⟨100 * M^2, ?_⟩
  filter_upwards [h.ready, hm] with n r b E _ s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (b E) 2) (by norm_num))
  rw [dist_comm, on, StateLimit.cold, StateLimit.dist_pure, StateLimit.tailNorm_pure, bulb,
    ← E.run_cold (X := (GateSystem.pair (L.hi.post p n) (L.lo.post p n))) (L.perm n),
    dist_run, tailNorm_run, ← E.pack_cold, dist_pack_right, tailNorm_pack_right, ← E.ghz_zero]
  exact ThermalSystem.Buffered.tailNorm_ghz r.1 le_rfl r.2.2 s

lemma Valid.admissiblePair (h : L.Valid p) {f : SelectedScales p} {w : Waist p}
    {E : StateFamily f} (H : ClosedPairs f w E) :
    H.admissiblePair X (L.family f E) := by
  have e : L.family f E =
      Family.perm L.perm ((Family.ghz f E L.hi (fun _ => 0) L.temp).pack (.cold f E L.lo)) := by
    funext i s θ
    rw [family, on, bulb, StateLimit.pure_run, StateLimit.pure_pack]
    rfl
  rw [e]
  refine H.perm _ (H.pack (H.ghz_small h.sized_prod.fst h.dy_hi _ _ ?_) (H.cold h.sized_prod.snd))
  obtain ⟨C,b⟩ := h.small
  exact ⟨C,b.mono fun _ t => ⟨neg_nonpos.mpr (t.1.trans t.2), t⟩⟩

end Lamp

variable {p : Plan}

/-- The geometric criterion for hatching. -/
structure CanSwap (f : SelectedScales p) (w : Waist p) (E : StateFamily f) (X : Rack)
    (L : Lamp X) (x : Family f E X) : Prop where
  valid : L.Valid p
  length : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s θ,
    dist (x i s θ) (StateLimit.cold (E i s) _) ^ 2 ≤
      dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε
  swap : ∀ η : ℝ, 0 < η →
    ∃ (M : Rack) (d : Act f (M.prod (X.prod X)) (M.prod (X.prod X))),
      p.Sized M ∧ Drives f w (M.prod (X.prod X)) d ∧
      ∀ᶠ i in f.V, ∀ s θ,
        Ideal (M.post p (f.n i)) (X.post p (f.n i)) (d i s θ) ∧
        let z := (Wiring.pack (StateLimit.cold (E i s) (M.post p (f.n i)))
          (Wiring.pack (L.on p (f.n i) (E i s)) (x i s θ)))
        dist (run (d i s θ) z) z ≤ η

class RecoveryCriterion : Prop where
  recover {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    [∀ i s, (E i s).Buffered] {X : Rack} {L : Lamp X} {x : Family f E X}
    (h : CanSwap f w E X L x) (H : ClosedPairs f w E) : H.admissiblePair X x

lemma CanSwap.admissiblePair [RecoveryCriterion] {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    [∀ i s, (E i s).Buffered] {X : Rack} {L : Lamp X} {x : Family f E X}
    (h : CanSwap f w E X L x) (H : ClosedPairs f w E) : H.admissiblePair X x :=
  RecoveryCriterion.recover h H

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Band
section

/-!
# Reference states for a split band
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration

variable (p : Plan) (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, Alphabet (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)

def bandLamp : Lamp (bandRack X) where
  hi := p.block Hi
  lo := p.block Lo
  perm n b :=
    let P := p.pattern n
    (Equiv.prodComm _ _).trans <|
      (P.zipEquiv (Lo n) (Hi n) b).trans <|
      (P.embedEquiv (e n) b).trans (p.readLabel X n b)
  temp := p.K

lemma bandLamp_valid (h : p.Sized (bandRack X)) : (bandLamp p X Lo Hi e).Valid p where
  sized := h
  dy_hi := Eventually.of_forall fun n => (p.warm_block Hi n).dyadic
  dy_lo := Eventually.of_forall fun n => (p.warm_block Lo n).dyadic
  small := ⟨1, Eventually.of_forall fun n => ⟨(p.K_pos n).le, (one_mul _).symm.le⟩⟩

variable (n : ℕ) (E : ThermalSystem (p.sky n))

private lemma bandLamp_perm :
    MatrixIso.perm (((bandLamp p X Lo Hi e)).perm n) =
      (GateSystem.seq swapG (GateSystem.seq (((p.pattern n)).zip (Lo n) (Hi n)) (GateSystem.seq (((p.pattern n)).embed (e n)) (p.readout X n)))) := by
  unfold Pattern.zip Pattern.embed Plan.readout
  rw [MatrixIso.perm_swapG, MatrixIso.perm_seq, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

lemma bandLamp_on :
    ((bandLamp p X Lo Hi e)).on p n E =
      run (p.readout X n) (run (((p.pattern n)).embed (e n)) (run (((p.pattern n)).zip (Lo n) (Hi n))
        ((Wiring.pack (StateLimit.pure E (((p.pattern n)).ghz E (Lo n) 0 0)) (StateLimit.pure E (((p.pattern n)).ghz E (Hi n) 0 1)))))) := by
  symm
  rw [← run_seq, ← run_seq, ← run_swap, ← run_seq,
    Lamp.on, bulb, StateLimit.pure_run, StateLimit.pure_pack, bandLamp_perm]
  simp only [Pattern.ghz, mul_zero, mul_one, E.ghz_zero]
  rfl

lemma bandLamp_dist_sq :
    dist (((bandLamp p X Lo Hi e)).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) = width (Hi n) := by
  rw [Lamp.on, StateLimit.cold, StateLimit.dist_pure, bulb,
    ← E.run_cold (((bandLamp p X Lo Hi e)).perm n)]
  erw [← E.pack_cold (((bandLamp p X Lo Hi e)).hi.post p n) (((bandLamp p X Lo Hi e)).lo.post p n), dist_run, dist_pack_right]
  simpa [Pattern.ghz, E.ghz_zero] using! ((p.pattern n)).dist_ghz_sq E (Hi n) zero_le_one (le_refl 0)

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Recovery
section

/-!
# Recovery by a short chord

For a fixed tolerance, the same operator and chord parameter `t` apply
to every phase. We scale the temperature of the reference state by `1/t`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration Pairing
open scoped Topology

private lemma choose_tol {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ t : I, 0 < (t : ℝ) ∧
      t + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2 := by
  let f (t : ℝ) := t + t^2 * C^2 + 2 * (1 - t) * (t * C)
  have f0 : f 0 < ε^2 := by simpa [f] using pow_pos hε 2
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ ε^2 :=
    ((show Continuous f by unfold f; fun_prop).continuousWithinAt).eventually (ge_mem_nhds f0)
  obtain ⟨t,ht,h₁,h₂⟩ := (he.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact ⟨⟨t,h₁.le,h₂⟩, h₁, ht⟩

private lemma estimate {X : Type*} [MetricSpace X] [Space X]
    (p o e b : X) (t : I) (g : X → X) {C ε : ℝ} (hε : 0 < ε)
    (ht : (t : ℝ) + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2)
    (hg : Isometry g) (hgo : g o = o)
    (he : e = chord o b t)
    (prod : dist p b ^ 2 = dist p e ^ 2 + dist e b ^ 2)
    (diag : 2 * dist e o ^ 2 ≤ dist e (g e) ^ 2)
    (lenP : dist p e ^ 2 ≤ dist e o ^ 2 + (t : ℝ)) (lenE : dist e o ≤ C)
    (displ : dist (g p) p ≤ t) :
    dist p (chord (g e) b t) ≤ ε := by
  refine le_of_sq_le_sq ((recover_sq p o e b t g hg hgo he prod diag).trans ?_) hε.le
  refine le_trans ?_ ht
  refine add_le_add (add_le_add (sub_le_iff_le_add'.mpr lenP)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg lenE _) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left ((cross_le ..).trans ?_)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr t.2.2)))
  have ho : dist o (g e) ≤ C := by rw [← hgo, hg.dist_eq, dist_comm]; exact lenE
  rw [dist_comm p]
  exact mul_le_mul displ ho dist_nonneg t.2.1

section

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) [E.Buffered]
    (M X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

private abbrev read (s : ℝ) := StateLimit.pure E (bulb E X H L e s)

omit [E.Buffered] in
private lemma pure_dot (s : ℝ) :
    (Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) ((StateLimit.cold E) X))) = StateLimit.pure E (dot E M X H L e s) := by
  rw [dot, StateLimit.pure_pack, StateLimit.pure_pack]
  rfl

omit [E.Buffered] in
private lemma len (s : ℝ) :
    dist ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) ((StateLimit.cold E) X)))) ((StateLimit.cold E) _) = dist ((read E X H L e) s) ((StateLimit.cold E) X) := by
  rw [← StateLimit.pack_cold E M, ← StateLimit.pack_cold E X, dist_pack_left, dist_pack_right]

private lemma phase (x : StateLimit E X) (d : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X))))
    {t : I} {C ε : ℝ} (hε : 0 < ε) (ht : 0 < (t : ℝ))
    (tol : (t : ℝ) + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2)
    (hh : H.Warm) (hl : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (id : Ideal M X d)
    (lenP : dist x ((StateLimit.cold E) X) ^ 2 ≤ dist ((read E X H L e) s) ((StateLimit.cold E) X) ^ 2 + (t : ℝ))
    (lenE : dist ((read E X H L e) s) ((StateLimit.cold E) X) ≤ C)
    (displ : dist (run d ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) x)))) ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) x))) ≤ t) :
    dist ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) x)))
      (chord (run d ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) s) ((StateLimit.cold E) X))))) ((Wiring.pack ((StateLimit.cold E) M) (Wiring.pack ((read E X H L e) (s/t)) ((StateLimit.cold E) X)))) t) ≤ ε := by
  refine estimate _ ((StateLimit.cold E) _) _ _ _ _ hε tol (isometry_run d) ?_ ?_ ?_ ?_ ?_ ?_ displ
  · rw [StateLimit.cold, ← StateLimit.pure_run, run_cold E M X d id]
  · rw [pure_dot, pure_dot, StateLimit.cold, ← (StateLimit.isometry_pure E).map_chord,
      chord_dot E M X H L e hh (div_nonneg hs ht.le), mul_div_cancel₀ _ ht.ne']
  · rw [dist_pack_left, dist_pack_left, dist_pack_left, dist_pack_left, dist_pack_right,
      sq_pack, add_comm]
  · rw [pure_dot, StateLimit.cold, ← StateLimit.pure_run, StateLimit.dist_pure, StateLimit.dist_pure]
    exact displacement_lower E M X H L e d id hh hl hs
  · rw [len, dist_pack_left, dist_pack_left]
    exact lenP
  · rw [len]
    exact lenE

end

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {X : Rack}

private lemma peel (H : ClosedPairs f w E) (x : Family f E X)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (Y.prod X)),
        H.admissiblePair (Y.prod X) z ∧ Close ε (y.pack x) z) :
    H.admissiblePair X x := by
  apply H.excise
  intro ε hε
  obtain ⟨Y,y,z,hz,c⟩ := h ε hε
  let e : Pairing.Perm (Y.prod X) (X.prod Y) := fun _ _ => Equiv.prodComm _ _
  refine ⟨Y,y,_,H.perm e hz,?_⟩
  filter_upwards [c] with i h s θ
  change dist ((Wiring.pack (x i s θ) (y i s θ))) (run swapG (z i s θ)) ≤ ε
  rw [← run_swap, dist_run]
  exact h s θ

private def amplify (L : Lamp X) (t : I) : Lamp X :=
  { L with temp := fun n => L.temp n / t }

private lemma amplify_valid {L : Lamp X} (h : L.Valid p) {t : I} (ht : 0 < (t : ℝ)) :
    (amplify L t).Valid p := by
  obtain ⟨C,b⟩ := h.small
  refine ⟨h.sized, h.dy_hi, h.dy_lo, C/t, b.mono fun n a => ?_⟩
  rw [div_mul_eq_mul_div]
  exact ⟨div_nonneg a.1 ht.le, div_le_div_of_nonneg_right a.2 ht.le⟩

theorem RecoveryCriterion.of_estimates : RecoveryCriterion where
  recover {p f w E} _ {X L x} h H := by
    let y := L.family f E
    suffices hy : H.admissiblePair _ (y.pack x) from
      peel H x fun _ hε => ⟨X,y,_,hy,(Close.zero _).weaken hε.le⟩
    apply peel
    intro ε hε
    obtain ⟨C,b⟩ := h.valid.bounded
    obtain ⟨t,ht,tol⟩ := choose_tol hε C
    obtain ⟨M,d,m,r,action⟩ := h.swap t ht
    have hm := H.cold m
    have hc := H.cold h.valid.sized
    have h₁ := H.pack hm (H.pack (h.valid.admissiblePair H) hc)
    have h₂ := H.pack hm (H.pack ((amplify_valid h.valid ht).admissiblePair H) hc)
    refine ⟨M, .cold f E M, _, H.chord (H.run r h₁) h₂ t, ?_⟩
    filter_upwards [f.eventually h.valid.ready, f.eventually b, h.length t ht, action]
      with i ready b lenP act s θ
    exact phase (E i s) (M.post p (f.n i)) (X.post p (f.n i))
      (L.hi.post p (f.n i)) (L.lo.post p (f.n i)) (L.perm (f.n i)) (x i s θ) (d i s θ)
      hε ht tol ready.1 ready.2.1 ready.2.2 (act s θ).1 (lenP s θ) (b _) (act s θ).2

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Calibration
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Presentation Circuit CAT Calibration Pairing Swap Leakage Filter Topology Holonomy PathTransport
open scoped PathTransport.Speed

variable {p : Plan}

/-- States parameterized by site and reference site. -/
abbrev SiteReadout (f : SelectedScales p) (E : StateFamily f) (P : Pole) (d : ℕ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (B : ℕ → ℕ) :=
  ∀ i s, Holonomy.Site P ι → Holonomy.Site P ι → StateLimit (E i s) ((pathRack d ι B).post p (f.n i))

variable {f : SelectedScales p} {E : StateFamily f} {P : Pole} {d : ℕ} {ι : Type}
  [Fintype ι] [DecidableEq ι] {B : ℕ → ℕ}

noncomputable def SiteReadout.join (χ : SiteReadout f E P d ι B) (L : Lamp (pathRack d ι B))
    (x : Node f P ι) (i : f.I) (s : p.P) :
    StateLimit (E i s) ((duoRack d ι B).post p (f.n i)) :=
  (Wiring.pack (L.on p (f.n i) (E i s)) (χ i s (x.site i) x.ref))

abbrev cableIso (p : Plan) (B : ℕ → ℕ) (n : ℕ) (u v : Ix d ι → ℤ) :
    (GateSystem.Gate ((duoRack d ι B).post p n) ((duoRack d ι B).post p n)) :=
  MatrixIso.perm (fun b => cable (B n) (Calibration.Site b) u v)

variable (d ι) in
abbrev mirrorIso (p : Plan) (B : ℕ → ℕ) (n : ℕ) :
    (GateSystem.Gate ((duoRack d ι B).post p n) ((duoRack d ι B).post p n)) :=
  MatrixIso.perm (fun b => mirror (B n) (Calibration.Site b) (Ix d ι))

variable (d B) in
/-- ReturnDisk of a travel leg (cf. `Leg.matrix`). -/
noncomputable def voyage (D : ℕ → ℕ → ℕ+) (x y : Node f P ι) (j : ι) (i : f.I) :
    PostMat ((wireRack d ι B D).post p (f.n i)) :=
  fun b => Meromorphic.exactTransport
    (mark d (B (f.n i)) (Calibration.Site b) j (x.actual i b (j,true)))
    (mark d (B (f.n i)) (Calibration.Site b) j (y.actual i b (j,true)))
    (D (f.n i) b)

structure Contract [∀ i s, (E i s).Buffered]
    (pal : ∀ i s, RowMaps (E i s).cold) (L : Lamp (pathRack d ι B))
    (χ : SiteReadout f E P d ι B) : Prop where
  valid : L.Valid p
  length (s) {t : f.I → Holonomy.Site P ι} {r}
      (ht : Tendsto t f.V (𝓝 r)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (χ i s (t i) r) (StateLimit.cold _ _) ^ 2 ≤
      dist (L.on p (f.n i) (E i s)) (StateLimit.cold _ _) ^ 2 + ε
  stable (s) {t u : f.I → Holonomy.Site P ι} {r}
      (ht : Tendsto t f.V (𝓝 r)) (hu : Tendsto u f.V (𝓝 r))
      (fast : ∀ C : ℝ, 0 < C → ∀ᶠ i in f.V,
        dist (t i).z (u i).z ≤ Real.exp (-C * p.K (f.n i)))
      (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (χ i s (t i) r) (χ i s (u i) r) ≤ ε
  tail (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ s (x : Node f P ι), ∀ᶠ i in f.V,
      tailNorm (StateLimit.cold _ _) (χ.join L x i s) R ≤ ε
  cable (s) (x : Node f P ι) (u v : Ix d ι → ℤ)
      (h : ∀ᶠ i in f.V, Green v (x.site i)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (cableIso p B (f.n i) u v) (χ.join L x i s)) (χ.join L x i s) ≤ ε
  mirror (s) (x : Node f P ι) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, dist (run (mirrorIso d ι p B (f.n i)) (χ.join L x i s)) (χ.join L x i s) ≤ ε
  travel (s) {η : ℝ} (hη : 0 < η) {D : ℕ → ℕ → ℕ+}
      (hm : ∀ᶠ i in f.V, Modes p (f.n i) η (D (f.n i)))
      (x y : Node f P ι) (j : ι)
      (h : ∀ᶠ i in f.V, Replace j (x.site i) (y.site i)) :
    ∀ᶠ i in f.V, ∀ {u v},
      UL.Lim u (χ.join L x i s) → UL.Lim v (χ.join L y i s) →
      ∀ᶠ n in hyperfilter ℕ,
        let o := (E i s).cold ((modeRack D).post p (f.n i))
        (pal i s).leak ((Wiring.pack o (u n))) ((Wiring.pack o (v n))) (voyage d B D x y j i) ≤ 10^6 * η

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Approximation
section

/-!
# Approximation along a loop

The approximation must track the analytic matrix product and a prescribed permutation.
The loop is chosen before the error tolerances, and the approximating program before
the phases. The starting point must approach the prescribed endpoint faster than every
fixed exponential rate on the given scale.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Calibration Filter Matrix Speed
open scoped Kronecker Matrix.Norms.L2Operator

variable {p : Plan} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev wireMats (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B D n) :=
  Presentation.Mats (wireRack d ι B D n).toFrame (wireRack d ι B D n).toFrame

abbrev twistPair {f : SelectedScales p} {d : ℕ} {B}
    (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ) :
    Equiv.Perm (duoRack d ι B (f.n i) b) :=
  innerPerm (wordTwist tw i s b)

abbrev idealPair (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (B) (n b : ℕ) : Equiv.Perm (duoRack d ι B n b) :=
  feedback (B n) (Calibration.Site b) (Holonomy.Ix d ι)

variable {P : Holonomy.Pole} {N : Type}

structure LocalRun (f : SelectedScales p) (w : Waist p) (d : ℕ) (B D) (R : ℝ)
    (tw : Twists f d ι B)
    (g : Pairing.Program (doubleRack d ι B D))
    (l : List (Leg N d ι)) (r : N → Node f P ι)
    (s : p.P) (i : f.I) (θ : Pairing.Phases) (a : wireMats d ι B D (f.n i)) : Prop where
  moderate : ∀ j ∈ l, Leakage.Moderate (p.sky (f.n i)) (j.matrix B D r i)
  tracks : PathCalibration.ExpApprox (p.sky (f.n i)) a
    (fun b => (l.map fun j => j.matrix B D r i b).prod) (-R)
  traces : PathCalibration.ExpClose (p.sky (f.n i)) a
    (fun b => 1 ⊗ₖ (idealPair d ι B (f.n i) b).pmat ℂ)
  run : ∀ᶠ b in cloud,
    MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val =
      (1 ⊗ₖ (twistPair tw i s b)⁻¹.pmat ℂ) * (OAI.Analysis.BlockShear.blockDilation (a b)).val *
        (1 ⊗ₖ (twistPair tw i s b).pmat ℂ)

structure Runs (f : SelectedScales p) (w : Waist p) (d : ℕ) (B D) (R : ℝ)
    (X : Vertex P ι) (tw : Twists f d ι B)
    (g : Pairing.Program (doubleRack d ι B D))
    (o : N) (l : List (Leg N d ι))
    (s : p.P) (θ : f.I → Pairing.Phases) (r : N → Node f P ι) : Prop where
  root : (r o).ref = X.site
  fast (c : ℝ) (hc : 0 < c) : ∀ᶠ i in f.V,
    dist ((r o).site i).z (X.nominal w (f.n i) (θ i).tip).z ≤
      Real.exp (-c * p.K (f.n i))
  allowed : ∀ j ∈ l, j.Allowed r
  local_run : ∀ᶠ i in f.V, ∃ a, LocalRun f w d B D R tw g l r s i (θ i) a

class LoopApproximation : Prop where
  walk {p : Plan} {f : SelectedScales p} {P : Holonomy.Pole}
      {ι : Type} [Fintype ι] [DecidableEq ι]
      {d : ℕ} {B} {X : Vertex P ι} {tw : Twists f d ι B}
      (w : Waist p) (band : BandFits p B) (seed : Seed f d B X tw) :
    ∃ (N : Type) (o : N) (l : List (Leg N d ι)),
      OAI.Combinatorics.IsDirectedWalk Leg.src Leg.dst l o o ∧
      ∀ (η : ℝ) (_ : 0 < η) (R : ℝ),
      ∃ D g, (∀ n, Modes p n η (D n)) ∧ Pairing.Usable w (doubleRack d ι B D) g ∧
        ∀ s θ, ∃ r, Runs f w d B D R X tw g o l s θ r

section

variable {d : ℕ} {f : SelectedScales p} {B} (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ)

theorem idealPair_sq (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B n b) :
    idealPair d ι B n b * idealPair d ι B n b = 1 := feedback_sq ..

theorem twistedIdeal_bijective :
    Function.Bijective (fun x => (x.1, (( (twistPair tw i s b)⁻¹ *
      idealPair d ι B (f.n i) b * twistPair tw i s b) x).1)) := by
  let T := wordTwist tw i s b
  suffices Function.Bijective
      (fun x : duoRack d ι B (f.n i) b => (x.1, -x.1 + T x.2)) by
    simp only [Equiv.Perm.mul_apply, idealPair, feedback_apply]
    exact this
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun y => (y.1, T.symm (y.1 + y.2)), fun x => by simp, fun y => by simp⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Binary
section

/-!
# Splitting binary digits at a threshold
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Calibration

variable (p : Plan) (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]

def busLamp : Lamp (bandRack (fun n => ComplexDigits (b n) α)) :=
  bandLamp p _ (fun n => ComplexDigits (min (s n) (b n)) α) (fun n => ComplexDigits (b n - s n) α)
    (fun n => (ComplexDigits.chart _ _ (by omega) α).symm)

lemma busLamp_valid (h : p.Sized (bandRack (fun n => ComplexDigits (b n) α))) :
    (busLamp p b s α).Valid p :=
  bandLamp_valid _ _ _ _ _ h

lemma busLamp_dist_sq (n : ℕ) (E : ThermalSystem (p.sky n)) :
    dist ((busLamp p b s α).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) =
      width (ComplexDigits (b n - s n) α) :=
  bandLamp_dist_sq ..

end OAI.NumberTheory.Transcendence.Schanuel.Swap

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Sampling
section

/-!
# Sampling paths with Galois relabeling

Sample at the phase endpoints and undo the permutation from the Galois identification.
The calibration statement gives the swapping criterion for this family.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open CAT Circuit Presentation Leakage Calibration Pairing Swap PathTransport PathProfiles
open scoped PathTransport.Speed

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {P : Holonomy.Pole}
  {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {B : ℕ → ℕ}

abbrev twist (tw : Twists f d ι B) (i : f.I) (s : p.P) :
    (GateSystem.Gate ((pathRack d ι B).post p (f.n i)) ((pathRack d ι B).post p (f.n i))) :=
  MatrixIso.perm (wordTwist tw i s)

/-- Sample the arc at phase tips, and relabel following the
Galois identifications (back from geometric to arithmetic labels). -/
def sample (χ : SiteReadout f E P d ι B) (w : Waist p)
    (X : Vertex P ι) (tw : Twists f d ι B) : Family f E (pathRack d ι B) :=
  fun i s θ => run (invG (twist tw i s))
    (χ i s (X.nominal w (f.n i) θ.tip) X.site)

end

/-- Geometric bounds and a sufficiently accurate sample imply the swapping criterion for the
family with arithmetic labels. -/
class Calibration : Prop where
  calibrate {p : Plan} {f : SelectedScales p} {E : StateFamily f} {P : Holonomy.Pole}
      {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {B : ℕ → ℕ}
      [∀ i s, (E i s).Buffered] [∀ i s, TightFix (E i s)]
      {pal : ∀ i s, RowMaps (E i s).cold} {L : Lamp (pathRack d ι B)}
      {χ : SiteReadout f E P d ι B} {X : Vertex P ι} {tw : Twists f d ι B}
      (tail : ∀ i s, (pal i s).Tailed tailNorm)
      (tall : Contract pal L χ) (w : Waist p)
      (band : BandFits p B) (seed : Seed f d B X tw) :
    CanSwap f w E (pathRack d ι B) L (sample χ w X tw)

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Estimate
section

/-!
# Calibration of sampled paths

Combine arithmetic approximation of the transport matrices with metric control of
displacement over a closed walk.
-/

noncomputable section

open OAI.Analysis

open OAI.Analysis.BlockShear OAI.Combinatorics

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open Filter CAT Circuit Presentation Leakage
open scoped Topology Kronecker Matrix.Norms.L2Operator

/-! ## Closed walks in the ultralimit -/

section

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable (P : RowMaps E.cold)
variable {M A : ThermalReg w}

/-- Leakage at representatives with cold modes. -/
def EventualLeakageBound (M : ThermalReg w) (x y : StateLimit E A) (a : PostMat ((GateSystem.pair M A))) (r : ℝ) : Prop :=
  ∀ ⦃x' y'⦄, UL.Lim x' x → UL.Lim y' y → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
    P.leak ((Wiring.pack (E.cold M) (x' n))) ((Wiring.pack (E.cold M) (y' n))) a ≤ r

variable [ShearLaws] [TightFix E]

lemma eventualLeakageBound_of_dist_lt (M : ThermalReg w) (x y : StateLimit E A) (g : (GateSystem.Gate A A))
    (hm : Moderate w g.mat) (a : PostMat ((GateSystem.pair M A)))
    (ha : ∀ᶠ i in w.U, a i = (1 : Matrix (M i) (M i) ℂ) ⊗ₖ g.mat i) {r : ℝ}
    (hr : dist (run g x) y < r/2) :
    EventualLeakageBound P M x y a r := by
  intro x' y' hx hy
  filter_upwards [((hx.run g).dist hy).eventually (gt_mem_nhds hr)] with n hn
  rw [P.law.congr _ _ ha, P.law.par' _ _ _ hm]
  exact (P.law.door g _ _ hm).trans (by
    change dist (run g (x' n)) (y' n) < r / 2 at hn
    linarith only [hn])

variable [∀ A, Tail (E A)] [MassTail E.state]

lemma dist_le_of_eventualLeakageBound (tail : P.Tailed tailNorm)
    {J : Type*} {l : List J} {s t : J → StateLimit E A} (x : StateLimit E A)
    (h : IsDirectedWalk s t l x x) {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat ((GateSystem.pair M A))) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, EventualLeakageBound P M (s j) (t j) (a j) r)
    {R d : ℝ} (hR : 0 ≤ R) (hx : tailNorm (StateLimit.cold E A) x R < d)
    (b : PostMat ((GateSystem.pair M A)))
    (err : Bound w (fun i => b i - (l.map fun j => a j i).prod) (-(2*R)))
    (g : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (double w) M))) A))) (((GateSystem.pair (((GateSystem.pair (double w) M))) A)))))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (b i)).val) :
    dist (run g ((Wiring.pack (StateLimit.cold E ((GateSystem.pair (double w) M))) x)))
      ((Wiring.pack (StateLimit.cold E ((GateSystem.pair (double w) M))) x)) ≤ 3 * (4 ^ l.length * r + 12*d) := by
  have hb : Moderate w b := by
    simpa only [sub_add_cancel] using err.moderate.add (moderate_prod l ha)
  have hc (V : ThermalReg w) : UL.Lim (fun _ => E.cold V) (StateLimit.cold E V) :=
    StateLimit.lim_pure E _
  have bd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ l,
      P.leak ((Wiring.pack (E.cold M) ((s j).rep n))) ((Wiring.pack (E.cold M) ((t j).rep n))) (a j) ≤ r :=
    (eventually_all_finite l.finite_toSet).mpr fun j hj =>
      hl j hj (s j).lim_rep (t j).lim_rep
  have lim := (hc ((GateSystem.pair (double w) M))).pack x.lim_rep
  refine le_of_tendsto ((lim.run g).dist lim) ?_
  filter_upwards [bd, ((hc A).tailNorm x.lim_rep R).eventually (gt_mem_nhds hx)] with n bd ht
  have fee : tailNorm (E.cold ((GateSystem.pair M A))) ((Wiring.pack (E.cold M) (x.rep n))) R ≤ d := by
    rw [← E.pack_cold, tailNorm_pack_left]
    exact le_of_lt ht
  exact dist_run_chain P tail (x.rep n)
    (h.relabel fun y => (Wiring.pack (E.cold M) (y.rep n)))
    hr a ha bd hR ((tailNorm_comm ..).le.trans fee) fee b hb err g hg

end

open OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing Swap PathTransport PathProfiles

/-! ## Relabeling a block dilation -/

section

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable (M A : ThermalReg w)

/-- The isometry realizes the specified matrix, satisfies the ideal swap condition and has
displacement at most `ε` on the joint state with cold modes. -/
structure RealizesSwap (b : PostMat ((GateSystem.pair M (GateSystem.pair A A)))) (x : StateLimit E ((GateSystem.pair A A))) (ε : ℝ)
    (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair A A)) (GateSystem.pair M (GateSystem.pair A A)))) : Prop where
  binds : ∀ᶠ i in w.U, g.mat i = b i
  ideal : Swap.Ideal M A g
  disp : dist (run g ((Wiring.pack (StateLimit.cold E M) x))) ((Wiring.pack (StateLimit.cold E M) x)) ≤ ε

lemma pullback (t : ∀ i, Equiv.Perm (((GateSystem.pair A A)) i))
    (x y : StateLimit E ((GateSystem.pair A A))) (ε : ℝ)
    (b : PostMat ((GateSystem.pair M (GateSystem.pair A A)))) (a : PostMat ((GateSystem.pair M (GateSystem.pair A A))))
    (bind : ∀ᶠ i in w.U, b i =
      (1 ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i * (1 ⊗ₖ (t i).pmat ℂ))
    (g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair A A)) (GateSystem.pair M (GateSystem.pair A A)))) (mat : ∀ i, g.mat i = a i)
    (disp : dist (run g ((Wiring.pack (StateLimit.cold E M) x))) ((Wiring.pack (StateLimit.cold E M) x)) ≤ ε/3)
    (near : dist x (run (MatrixIso.perm t) y) ≤ ε/3)
    (e : ∀ i, Equiv.Perm (((GateSystem.pair A A)) i))
    (tr : ExpClose w a (fun i => 1 ⊗ₖ (e i).pmat ℂ))
    (bij : ∀ i, Function.Bijective
      (fun z => (z.1, (((t i)⁻¹ * e i * t i) z).1))) :
    ∃ d, RealizesSwap M A b y ε d := by
  let d := (GateSystem.seq (((GateSystem.par idG (MatrixIso.perm t)))) (GateSystem.seq g (invG ((GateSystem.par idG (MatrixIso.perm t))))))
  have pat : ∀ᶠ i in w.U,
      d.mat i = (1 ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i * (1 ⊗ₖ (t i).pmat ℂ) := by
    refine .of_forall fun i => ?_
    rw [← mat]
    rfl
  refine ⟨d, ?_, ?_, ?_⟩
  · filter_upwards [pat, bind] with i h k
    exact h.trans k.symm
  · obtain ⟨c,hc,h⟩ := (tr.pullback t pat).exp
    exact ⟨c,hc,h.mono fun i h => ⟨_,bij i,h⟩⟩
  · unfold d
    rw [run_seq, run_seq]
    rw [← dist_run ((GateSystem.par idG (MatrixIso.perm t))), run_inv', run_par, run_id]
    let X := (Wiring.pack (StateLimit.cold E M) x)
    refine (dist_triangle4 _ (run g X) X _).trans ?_
    rw [dist_run, dist_comm _ X, dist_pack_left]
    linarith only [disp, near]

lemma swap_run
    (t : ∀ i, Equiv.Perm (A i)) (x y : StateLimit E A) :
    run (MatrixIso.perm (fun i => innerPerm (t i))) ((Wiring.pack x (run (invG (MatrixIso.perm t)) y))) =
      (Wiring.pack x y) := by
  have p : ((GateSystem.par idG (MatrixIso.perm t)) : (GateSystem.Gate (GateSystem.pair A A) (GateSystem.pair A A))) =
      MatrixIso.perm (fun i => innerPerm (t i)) := by
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    rfl
  rw [← p, run_par, run_id, run_inv']

end

/-! ## Uniformity in the phases -/

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}

section

lemma eventually_forall_phase (f : SelectedScales p) {q : f.I → p.P → Phases → Prop}
    (h : ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V, q i s (θ i)) :
    ∀ᶠ i in f.V, ∀ s θ, q i s θ := by
  classical
  refine eventually_all.mpr fun s => ?_
  let θ i := Classical.epsilon (fun α => ¬ q i s α)
  filter_upwards [h s θ] with i hi α
  exact of_not_not fun hh => (Classical.epsilon_spec (p := fun α => ¬ q i s α) ⟨α, hh⟩) hi

variable (w : Waist p)

def programMatrix (f : SelectedScales p) (X : Rack) (g : Program X)
    (i : f.I) (s : p.P) (θ : Phases) : PostMat (X.post p (f.n i)) :=
  fun b => MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val

lemma canSwap (X : Rack) (L : Lamp X) (x : Family f E X) (valid : L.Valid p)
    (length : ∀ ε : ℝ, 0 < ε → ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V,
      dist (x i s (θ i)) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε)
    (play : ∀ ε : ℝ, 0 < ε →
      ∃ (M : Rack) (g : Program (M.prod (X.prod X))),
        p.Sized M ∧ Usable w (M.prod (X.prod X)) g ∧
        ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V,
          ∃ d, RealizesSwap (M.post p (f.n i)) (X.post p (f.n i))
            (programMatrix w f (M.prod (X.prod X)) g i s (θ i))
            ((Wiring.pack (L.on p (f.n i) (E i s)) (x i s (θ i)))) ε d) :
    CanSwap f w E X L x := by
  refine ⟨valid, fun ε he => eventually_forall_phase f (length ε he), fun ε he => ?_⟩
  obtain ⟨M,g,size,us,h⟩ := play ε he
  let Y := M.prod (X.prod X)
  let Q (i : f.I) s θ := RealizesSwap (M.post p (f.n i)) (X.post p (f.n i))
    (programMatrix w f Y g i s θ) ((Wiring.pack (L.on p (f.n i) (E i s)) (x i s θ))) ε
  let d : Act f Y Y := fun i s θ =>
    @Classical.epsilon _ ⟨idG⟩ (Q i s θ)
  have hq : ∀ᶠ i in f.V, ∀ s θ, Q i s θ (d i s θ) :=
    eventually_forall_phase f fun s θ => (h s θ).mono fun _ h => Classical.epsilon_spec h
  exact ⟨M,d,size, ⟨g,us,hq.mono fun _ h s θ => (h s θ).binds⟩,
    hq.mono fun _ h s θ => ⟨(h s θ).ideal, (h s θ).disp⟩⟩

end

/-! ## The path loop -/

open scoped PathTransport.Speed

section
variable {P : Holonomy.Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : ℕ} {B : ℕ → ℕ}
variable {L : Lamp (pathRack d ι B)} {χ : SiteReadout f E P d ι B}
variable [∀ i s, (E i s).Buffered] {pal : ∀ i s, RowMaps (E i s).cold}
variable {X : Vertex P ι} {tw : Twists f d ι B} {w : Waist p}

lemma sample_length_le (tall : Contract pal L χ) (ε : ℝ) (he : 0 < ε) (s) (θ : f.I → Phases) :
    ∀ᶠ i in f.V,
      dist (sample χ w X tw i s (θ i)) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε := by
  filter_upwards [tall.length s (X.tendsto_nominal f w (fun i => (θ i).tip)) ε he]
    with i h
  rw [sample, ← dist_run (twist tw i s), run_inv', twist, StateLimit.run_cold]
  exact h

variable {N : Type} {D : ℕ → ℕ → ℕ+}

-- Stability used to shift basepoint from actual walk root to X's arc
variable {r : N → Node f P ι} {o : N} {l : List (Leg N d ι)}
  {g : Program (doubleRack d ι B D)} {s : p.P} {θ : f.I → Phases} {R : ℝ}

lemma join_approaches_sample (tall : Contract pal L χ)
    (walk : Runs f w d B D R X tw g o l s θ r)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in f.V,
      dist (χ.join L (r o) i s)
        (run (MatrixIso.perm (twistPair tw i s))
          ((Wiring.pack (L.on p (f.n i) (E i s)) (sample χ w X tw i s (θ i))))) ≤ ε := by
  have h := (r o).tendsto
  rw [walk.root] at h
  filter_upwards [tall.stable s h (X.tendsto_nominal f w (fun i => (θ i).tip))
    walk.fast ε he] with i close
  rw [SiteReadout.join, walk.root, sample]
  unfold twistPair twist
  rw [swap_run, dist_pack_left]
  exact close

variable [ShearLaws] [∀ i s, TightFix (E i s)] {η : ℝ}

lemma leakage_bound_of_allowed (tall : Contract pal L χ) (s)
    (hη : 0 < η) (modes : ∀ n, Modes p n η (D n))
    (j : Leg N d ι) (h : j.Allowed r) :
    ∀ᶠ i in f.V,
      EventualLeakageBound (pal i s) ((modeRack D).post p (f.n i))
        (χ.join L (r j.src) i s) (χ.join L (r j.dst) i s)
        (j.matrix B D r i) (10^6 * η) := by
  have tiny : η < 10^6 * η / 2 := by linarith only [hη]
  cases j with
  | pull x u v =>
    filter_upwards [tall.cable s (r x) u v h η hη] with i hi
    exact eventualLeakageBound_of_dist_lt _ _ _ _ (cableIso p B (f.n i) u v)
      (bound_pmat _ _).moderate _ (.of_forall fun _ => rfl) (hi.trans_lt tiny)
  | reflect x =>
    filter_upwards [tall.mirror s (r x) η hη] with i hi
    exact eventualLeakageBound_of_dist_lt _ _ _ _ (mirrorIso d ι p B (f.n i))
      (bound_pmat _ _).moderate _ (.of_forall fun _ => rfl) (hi.trans_lt tiny)
  | travel x y k =>
    exact tall.travel s hη (.of_forall fun _ => modes _) (r x) (r y) k h

lemma exists_swap_of_walk
    (tail : ∀ i s, (pal i s).Tailed tailNorm) (tall : Contract pal L χ)
    (walkValid : IsDirectedWalk Leg.src Leg.dst l o o)
    (hη : 0 < η) (modes : ∀ n, Modes p n η (D n)) (hR : 0 < R)
    {δ ε : ℝ} (he : 0 < ε)
    (trim : ∀ᶠ i in f.V, tailNorm (StateLimit.cold _ _) (χ.join L (r o) i s) R < δ)
    (small : 3 * (4 ^ l.length * (10^6 * η) + 12 * δ) ≤ ε/3)
    (walk : Runs f w d B D (2*R) X tw g o l s θ r) :
    ∀ᶠ i in f.V,
      ∃ door, RealizesSwap ((mode2Rack D).post p (f.n i)) ((pathRack d ι B).post p (f.n i))
        (programMatrix w f (doubleRack d ι B D) g i s (θ i))
        ((Wiring.pack (L.on p (f.n i) (E i s)) (sample χ w X tw i s (θ i)))) ε door := by
  have steps := (eventually_all_finite l.finite_toSet).mpr fun j hj =>
    leakage_bound_of_allowed tall s hη modes j (walk.allowed j hj)
  filter_upwards [walk.local_run, steps, trim, join_approaches_sample tall walk (ε/3) (by positivity)]
    with i loc legs trimmed near
  obtain ⟨a, loc⟩ := loc
  -- Block dilation at this index
  obtain ⟨gate, mat, -⟩ := exists_blockDilation (pal i s) (M := (modeRack D).post p (f.n i))
    (A := (duoRack d ι B).post p (f.n i)) (a := a) loc.traces.left.moderate
  -- Small displacement on the joint state at the root
  have bound := dist_le_of_eventualLeakageBound (pal i s) (tail i s) (χ.join L (r o) i s)
    (walkValid.relabel fun v => χ.join L (r v) i s)
    (show 0 ≤ 10 ^ 6 * η by positivity) (fun j => j.matrix B D r i) loc.moderate legs
    hR.le trimmed a loc.tracks.error gate (.of_forall mat)
  -- Ideal swap condition for the dilation.
  have tr := (loc.traces.blockDilation_close (.of_forall fun _ => idealPair_sq ..)).1
  -- Twist back
  exact pullback _ _ (twistPair tw i s) (χ.join L (r o) i s) _ ε _
    (fun b => (blockDilation (a b)).val) loc.run gate mat (bound.trans small) near
    (idealPair d ι B (f.n i)) tr (twistedIdeal_bijective tw i s)

end

lemma exists_error_tolerance (n : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∃ η > (0 : ℝ), 3 * (4 ^ n * (10^6 * η) + 12 * η) ≤ ε/3 := by
  refine ⟨(ε/3) / (3 * (4 ^ n * 10^6 + 12)), by positivity, ?_⟩
  rw [show ∀ x : ℝ, 3 * (4 ^ n * (10^6 * x) + 12 * x) =
      3 * (4 ^ n * 10^6 + 12) * x by intro; ring]
  exact (mul_div_cancel₀ _ (by positivity)).le

theorem Calibration.of_estimates [LoopApproximation] [ShearLaws] : Calibration := by
  constructor
  intro p f E P ι _ _ d B _ _ pal L χ X tw tail tall w band seed
  refine canSwap w _ _ _ tall.valid (sample_length_le tall) ?_
  intro ε he
  obtain ⟨N,o,l,walkValid,arm⟩ := LoopApproximation.walk w band seed
  obtain ⟨η,hη,small⟩ := exists_error_tolerance l.length ε he
  obtain ⟨R,hR,trim⟩ := tall.tail _ (half_pos hη)
  obtain ⟨D,g,modes,us,follows⟩ := arm η hη (2*R)
  refine ⟨mode2Rack D, g, sized_mode2Rack (.of_forall modes), us, fun s θ => ?_⟩
  obtain ⟨r,walk⟩ := follows s θ
  exact exists_swap_of_walk tail tall walkValid hη modes hR he
    ((trim s (r o)).mono fun _ h => h.trans_lt (half_lt_self hη))
    small walk

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Swap.Comparison
section

/-!
# Comparing reference states before and after relabeling

The scaled cost of aligning the representatives and correcting the carry
errors tends to zero.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Filter
open scoped Alphabet Topology

section
open Circuit Calibration Presentation

/-- Naturality of reading blocks from bands. No additivity hypothesis. -/
lemma Calibration.Plan.readout_embed (p : Plan) (X Y : ℕ → Type)
    [∀ k, Alphabet (X k)] [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Alphabet (Y k)] [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] [∀ k, Nonempty (Y k)]
    (n : ℕ) (e : X n ≃ Y n) :
    (GateSystem.seq ((p.pattern n).embed e) (p.readout Y n)) =
      (GateSystem.seq (p.readout X n) (MatrixIso.perm (fun b => Equiv.arrowCongr (.refl (Site b)) e))) := by
  rw [Pattern.embed, Plan.readout, Plan.readout, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

end

namespace Growth.StateFamily

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily B X} {a : LimitState B X} {y : StateFamily B Y} {e : ∀ i, X i ≃ Y i}

lemma Represents.tendsto_carry_cost (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e)
    (hy : y.Represents (LimitState.relabel e a)) (C : ℝ) :
    Tendsto (fun i => √(B.weight i) * (dist (Circuit.run (e i) (x i)) (y i) +
      C * √(width ↥(Set.range fun p : X i × X i =>
        e i (p.1+p.2) - e i p.1 - e i p.2)))) B.U (𝓝 0) := by
  have hd := (B.eval_eq_zero_iff.mp (hx.close_run he hy)).sqrt
  have ht := (B.eval_eq_zero_iff.mp he.quasi.thin.eval).sqrt
  have h := hd.add (ht.const_mul C)
  rw [Real.sqrt_zero, mul_zero, add_zero] at h
  refine h.congr fun i => ?_
  rw [Real.sqrt_mul (B.nonneg i), Real.sqrt_sq dist_nonneg, Real.sqrt_mul (B.nonneg i),
    mul_add, mul_left_comm C]
  simp [sub_sub, width, StateFamily.run, Set.ncard]

end Growth.StateFamily

open Calibration

variable {p : Plan} (f : SelectedScales p) {E : ∀ i, ThermalSystem (p.sky (f.n i))}
    {A : f.I → StateSpace} {B : f.I → Broadcast}
    (T : ∀ i, Transmission (E i) (p.pattern (f.n i)) (B i) (A i))
    [StateSpace.Facts] [Recenter.Laws]

namespace Growth.StateFamily

lemma Represents.tendsto_record {X Y : f.I → Type}
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    {x : StateFamily ((Growth.ScaledFamily.mk f.scale A)) X} {a : LimitState ((Growth.ScaledFamily.mk f.scale A)) X} {y : StateFamily ((Growth.ScaledFamily.mk f.scale A)) Y} {e : ∀ i, X i ≃ Y i}
    (hx : x.Represents a) (he : (((Growth.ScaledFamily.mk f.scale A))).QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a))
    {u : ℝ} (cx : Caps 0 u x) (cy : Caps 0 u y) :
    Tendsto (fun i => dist
      (Circuit.run ((p.pattern (f.n i)).embed (e i)) ((T i).record (x i)))
      ((T i).record (y i))) f.V (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (hx.tendsto_carry_cost he hy (2*u))
  filter_upwards [cx,cy] with i xi yi
  have h := (T i).dist_run_record_le xi yi (e i)
  rw [Real.sqrt_inv, ← div_eq_inv_mul]
  exact (le_div_iff₀ (Real.sqrt_pos.2 (p.log_K_pos _))).mpr h

end Growth.StateFamily

namespace Swap
open Circuit Growth

lemma bandLamp_record (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, AddCommGroup (Lo n)]
    [∀ n, Alphabet (Hi n)] [∀ n, AddCommGroup (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)
    (he : ((Growth.ScaledFamily.mk f.scale A)).QuasiAdditiveEquiv (fun i => e (f.n i)))
    {x : StateFamily (Growth.ScaledFamily.mk f.scale A) (fun i => X (f.n i))}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (LimitState.relabel (fun i => e (f.n i))
      (LimitState.pack (LimitState.anchor _ _ 0) (LimitState.anchor _ _ 1)))) :
    Tendsto (fun i => dist ((bandLamp p X Lo Hi e).on p (f.n i) (E i))
      (run (p.readout X (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  have h := StateFamily.Represents.tendsto_record f T
    ((StateFamily.represents_anchor (Growth.ScaledFamily.mk f.scale A) _ 0).pack (StateFamily.represents_anchor (Growth.ScaledFamily.mk f.scale A) _ 1)) he hx
    ((StateFamily.caps_anchor (Growth.ScaledFamily.mk f.scale A) _ le_rfl zero_le_one).pack (StateFamily.caps_anchor (Growth.ScaledFamily.mk f.scale A) _ zero_le_one le_rfl))
    cx
  refine h.congr fun i => ?_
  rw [bandLamp_on, dist_run]
  dsimp only [StateFamily.pack, StateFamily.anchor]
  rw [(T i).record_pack (StateSpace.caps_anchor _ le_rfl zero_le_one)
    (StateSpace.caps_anchor _ zero_le_one le_rfl), (T i).record_anchor _ le_rfl,
    (T i).record_anchor _ zero_le_one]

lemma busLamp_record [DigitScale.Facts] (b s : ℕ → ℕ) (α : Type) [Fintype α] [DecidableEq α]
    {x : StateFamily (Growth.ScaledFamily.mk f.scale A) (fun i => ComplexDigits (b (f.n i)) α)}
    (cx : StateFamily.Caps 0 1 x)
    (hx : x.Represents (Register.step (Growth.ScaledFamily.mk f.scale A) _ α (fun i => s (f.n i)))) :
    Tendsto (fun i => dist ((busLamp p b s α).on p (f.n i) (E i))
      (run (p.readout (fun n => ComplexDigits (b n) α) (f.n i)) ((T i).record (x i)))) f.V (𝓝 0) := by
  -- Use a dummy depth for digit lemmas.
  let M : DigitScale f.I := {
    toScaledFamily := (Growth.ScaledFamily.mk f.scale A)
    K := ⟨_, f.K_grows⟩
    two_le i := p.two_le_K _
    weight_eq _ := rfl
    N i := ⌈(p.K (f.n i))^2⌉₊
    deep c := (f.K_grows.eventually (eventually_ge_atTop c)).mono fun i hi =>
      (mul_le_mul_of_nonneg_right hi (p.K_pos (f.n i)).le).trans
        ((sq _).ge.trans (Nat.le_ceil _))
  }
  have split (n) : b n = min (s n) (b n) + (b n - s n) := by omega
  have he := M.qiso_chart (fun i => b (f.n i)) (fun i => min (s (f.n i)) (b (f.n i)))
    (fun i => b (f.n i) - s (f.n i)) (fun i => split (f.n i)) α
  refine bandLamp_record f T _ _ _ (fun n => (ComplexDigits.chart _ _ (split n) α).symm) he.symm cx ?_
  rw [← Register.step_split M α (fun i => split (f.n i)), LimitState.relabel_symm_cancel he,
    Register.step_min]
  exact hx

end Swap
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
