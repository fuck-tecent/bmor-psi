import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part006Precise
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part061Price
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part085Endpoint
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part091Game

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Recovery
section

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

private theorem swapFive {A B C D E P : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [AddCommMonoid P] (f : A → B → C → D → E → P) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) =
      ∑ e, ∑ d, ∑ a, ∑ b, ∑ c, f a b c d e := by
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (show (A × B × C × D × E) ≃ (E × D × A × B × C) from
      ⟨fun ⟨a,b,c,d,e⟩ => (e,d,a,b,c), fun ⟨e,d,a,b,c⟩ => (a,b,c,d,e),
        fun _ => rfl, fun _ => rfl⟩) _ _ (fun _ => rfl)

private theorem contractMesh {I J K D P : Type} [Fintype I] [Fintype J]
    [Fintype K] [Fintype D] [CommSemiring P] (g : (mesh I J K D).Idx → P) :
    ∑ x, meshTensorOver I J K D P x * g x =
      ∑ w : I × J, ∑ k, ∑ d, g (w, (w.1, k), (k, w.2, d), d) := by
  classical
  simp only [meshTensorOver, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (f := fun (w : I × J) k =>
    ∑ d, g (w, (w.1, k), (k, w.2, d), d))]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun (x : (mesh I J K D).Idx) _ => ((x.1, x.2.1.2), x.2.2.2))
    (fun (y : ((I × J) × K) × D) _ => (y.1.1, (y.1.1.1, y.1.2), (y.1.2, y.1.1.2, y.2), y.2)) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intros; simp
  · rintro ⟨⟨i,j⟩, ⟨i',k⟩, ⟨k',j',d⟩, d'⟩ hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hx
    rfl
  · intros; rfl
  · rintro ⟨⟨i,j⟩, ⟨i',k⟩, ⟨k',j',d⟩, d'⟩ hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hx
    rfl

private theorem contractPair {I J K D P : Type} [Fintype I] [Fintype J]
    [Fintype K] [Fintype D] [CommSemiring P] {X : Shape} (f : X.Idx → P)
    (g : (X.prod (mesh I J K D)).Idx → P) :
    (∑ z, tmul f (meshTensorOver I J K D P) z * g z) =
      ∑ w : I × J, ∑ k, ∑ d, ∑ x, f x *
        g ((x.1,w), (x.2.1,w.1,k), (x.2.2.1,k,w.2,d), (x.2.2.2,d)) := by
  rw [← (split X (mesh I J K D)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [tmul, Equiv.apply_symm_apply, mul_assoc]
  simp_rw [← Finset.mul_sum, contractMesh, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

def broadcast (J : Type) [Fintype J] : (mesh Unit J J J).Idx → ℂ :=
  meshTensor Unit J J J

theorem res_broadcast {P : Type} [CommSemiring P] {X Z : Shape} {J : Type} [Fintype J]
    {f : X.Idx → P} {g : J → Z.Idx → P}
    (φ : ℂ →+* P) (h : ∀ j, Res f (g j)) :
    Res (tmul f (φ ∘ broadcast J)) (∑ j, g j) := by
  classical
  choose F hF using h
  let q : (X.prod (mesh Unit J J J)).Local Z P := .mk
    (fun i ↦ (F i.2.2).w i.1)
    (fun i ↦ (F i.2.2).a i.1)
    (fun i k ↦ if i.2.1 = i.2.2.1 ∧ i.2.1 = i.2.2.2 then (F i.2.1).b i.1 k else 0)
    (fun i ↦ (F i.2).c i.1)
  refine ⟨q, funext fun x ↦ ?_⟩
  simp only [hF, Finset.sum_apply, act, Local.kernel, q,
    Local.w_mk, Local.a_mk, Local.b_mk, Local.c_mk, broadcast, Function.comp_apply, meshTensor,
    map_meshTensorOver]
  rw [show ∀ (I J K D : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype D]
        {P : Type} [CommSemiring P] (φ : ℂ →+* P),
          (φ ∘ meshTensorOver I J K D ℂ) = meshTensorOver I J K D P from
        fun I J K D _ _ _ _ _ _ φ => funext (map_meshTensorOver I J K D φ), contractPair]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, ite_and, mul_ite, ite_mul, mul_zero, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## Resources -/

abbrev regAB (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Head p × t.D

abbrev regBC (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  Env p Y × t.Deck p

abbrev regWB (t : Tiles) (L : ℕ) := t.P × t.Rest L

section
variable (t p Y)

abbrev regMesh := meshTensor t.D (regWB t L) (regAB t p Y) (regBC t p Y)

abbrev regular := tmul (regMesh t p Y) (broadcast (Rep L))

-- K₁.Idx Fintype does not need DecidableEq Y.
abbrev thinMesh (D : Type) [Fintype D] :=
  meshTensor t.Track (t.Rest L) D (Aft t p Y)

abbrev thin (D : Type) [Fintype D] := tmul (thinMesh t p Y D) (broadcast (Rep L))

end

/-- Both passive resource estimates needed by the bridge. -/
structure Allowance (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y]
    [NeZero (M p)] (s : ℕ) : Prop where
  reg : Passive L (regular t p Y) p.light (regularCost p Y (t.bundle p))
  thin {D : Type} [Fintype D]
    (h : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    Passive L (thin t p Y D) p.light (thinCost p s Y (t.bundle p))

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out : Matrix (Rear t p Y) (Aft t p Y) (Poly L))

variable [NeZero (M p)]

def output : ((Format t p Y s)).Idx → (Poly L) :=
  exportTensor (fun b ↦ out * mid b * localAt p j load * S.feed)

def source (a : ((Format t p Y s)).A) (k : K₀ p Y) (d : t.D) : (Poly L) :=
  load (a.2.2.1, d) k (pack₀ a.1 a.2.1)

theorem expansion (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ v, ∑ k, ∑ y, S.send v w.2 * source load a k (v j).1 *
        mid b y (k, a.2.2, v) * out (rear c) y := by
  simp only [output, exportTensor, Matrix.mul_apply, localAt, Matrix.blockDiagonal_apply,
    feed, front, Matrix.kroneckerMap_apply, Matrix.one_apply, source, whereAt]
  simp only [Fintype.sum_prod_type, mul_ite, ite_mul, one_mul, zero_mul, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem expose_symm (σ : t.Track × t.Rest L) :
    (t.expose j).symm σ j = σ.1 := by
  exact congrArg Prod.fst ((t.expose j).apply_symm_apply σ)

/-- Expansion with the active track singled out. -/
theorem expansion' (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ σ : t.Track × t.Rest L, ∑ k, ∑ y,
        S.send ((t.expose j).symm σ) w.2 * source load a k σ.1.1 *
        mid b y (k, a.2.2, (t.expose j).symm σ) * out (rear c) y := by
  rw [expansion, ← (t.expose j).symm.sum_comp]
  simp only [expose_symm]

theorem realize_regular {lo : Matrix n n ℂ}
    (hmid : ∀ b z z', Covered e lo (s+1) (cut (mid b) z' z)) :
    Res (tmul (raw p (s + 1) e lo) (C ∘ regMesh t p Y))
      (S.output j load mid out) := by
  classical
  choose coeff hc using hmid
  simp only [cut_apply] at hc
  let wires := mesh t.D (regWB t L) (regAB t p Y) (regBC t p Y)
  let refill (d : t.D) (l : regWB t L) := (t.expose j).symm ((d, l.1), l.2)
  let q : ((scalarShape p (s+1)).prod wires).Local (Format t p Y s) (Poly L) := .mk
    (fun w w' ↦ S.send (refill w.2.1 w.2.2) w'.2)
    (fun a a' ↦ ∑ i,
      if a.1 = s₀ i ∧ a.2.2 = (y₀ i, a'.2.2, a.2.1) then source load a' i a.2.1 else 0)
    (fun b b' ↦
      let ab := b.2.1
      let wb := b.2.2.1
      let bc := b.2.2.2
      coeff b' (ab.2.1, refill ab.2.2 wb) bc.2 bc.1 ab.1 b.1)
    (fun c c' ↦ ∑ i, if c.1 = s₁ i ∧ c.2.1 = y₁ i then out (rear c') (i, c.2.2) else 0)
  refine ⟨q, ?_⟩
  funext x
  rcases x with ⟨w, a, b, c⟩
  rw [expansion']
  simp_rw [Fintype.sum_prod_type (α₁ := K₁ p Y), hc]
  simp only [Shape.act, Local.kernel, q, Local.w_mk, Local.a_mk,
    Local.b_mk, Local.c_mk, Function.comp_apply, regMesh, meshTensor, map_meshTensorOver]
  simp only [wires, refill]
  rw [show ∀ (I J K D : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype D]
        {P : Type} [CommSemiring P] (φ : ℂ →+* P),
          (φ ∘ meshTensorOver I J K D ℂ) = meshTensorOver I J K D P from
        fun I J K D _ _ _ _ _ _ φ => funext (map_meshTensorOver I J K D φ), contractPair]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← (Equiv.prodAssoc t.D t.P (t.Rest L)).symm.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  conv_rhs => rw [swapFive]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
  conv_rhs =>
    simp only [Fintype.sum_prod_type (α₁ := Unit),
      Fintype.sum_prod_type (α₁ := (scalarShape p (s+1)).A),
      Fintype.sum_prod_type (α₁ := (scalarShape p (s+1)).B),
      Fintype.sum_prod_type (α₁ := Env p Y) (α₂ := t.Deck p),
      Fintype.sum_unique, ite_and, mul_ite, ite_mul, mul_zero, zero_mul, ← Finset.ite_sum_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [Equiv.prodAssoc_symm_apply, show (default : Unit) = () from rfl]
  ac_rfl

variable {D : Type} [Fintype D]

theorem realize_thin (V : Matrix D (t.GateIdx p Y) (Poly L)) (U : (Call t p Y s) → (Aft t p Y) → t.Rest L → D → (Poly L))
    (hs : ∀ b y k h σ,
      mid b y (k, h, (t.expose j).symm σ) = ∑ d, U b y σ.2 d * V d (k, h, σ.1)) :
    Res (C ∘ thinMesh t p Y D) (S.output j load mid out) := by
  let q : (mesh t.Track (t.Rest L) D (Aft t p Y)).Local (Format t p Y s) (Poly L) := .mk
    (fun w w' ↦ S.send ((t.expose j).symm w) w'.2)
    (fun a a' ↦ ∑ i, source load a' i a.1.1 * V a.2 (i, a'.2.2, a.1))
    (fun b b' ↦ U b' b.2.2 b.2.1 b.1)
    (fun c c' ↦ out (rear c') c)
  refine ⟨q, ?_⟩
  funext x
  rcases x with ⟨w, a, b, c⟩
  rw [expansion']
  simp only [hs, Shape.act, Local.kernel, q, Local.w_mk, Local.a_mk, Local.b_mk,
    Local.c_mk, Function.comp_apply, thinMesh, meshTensor, map_meshTensorOver]
  rw [contractMesh]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

end

variable [NeZero (M p)]

theorem term_thin {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix (t.GateIdx p Y) D (Poly L)) (V : Matrix D (t.GateIdx p Y) (Poly L)) :
    Res (C ∘ thinMesh t p Y D) (exportTensor (S.playOne e (U * V) j)) := by
  refine S.realize_thin j S.pre (fun b ↦ S.step e j b * play j (U * V)) (S.finish j)
    V (fun b y r d ↦ ∑ i : (Fore t p Y), S.step e j b y i *
      if (activeSplit j i).2 = r then U (activeSplit j i).1 d else 0) ?_
  intro b y k h σ
  have hsplit : activeSplit j (k, h, (t.expose j).symm σ) = ((k, h, σ.1), σ.2) := by
    simp [activeSplit, layer]
  simp only [Matrix.mul_apply, play_apply, hsplit]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [Finset.mul_sum, mul_assoc]

theorem sum_terms (e : n ↪ Lane L) (A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    exportTensor (S.playAll e A) = ∑ j, exportTensor (S.playOne e A j) := by
  funext x
  simp only [exportTensor, playAll, Matrix.sum_apply, Finset.sum_apply]

theorem sum_thin {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix (t.GateIdx p Y) D (Poly L)) (V : Matrix D (t.GateIdx p Y) (Poly L)) :
    Res (C ∘ thin t p Y D) (exportTensor (S.playAll e (U * V))) := by
  rw [thin, map_tmul, sum_terms]
  exact res_broadcast _ (fun _ ↦ S.term_thin ..)

theorem sum_regular {lo : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (h : ∀ j b x y, Covered e lo (s+1) (cut (S.between G e j b * play j F) x y)) :
    Res (tmul (raw p (s+1) e lo) (C ∘ regular t p Y))
      (exportTensor (S.playAll e (gauged t p G F))) := by
  rw [regular, map_tmul, sum_terms]
  apply (res_assoc' ..).trans
  apply res_broadcast
  intro i
  rw [funext (S.gauged_one G F e i)]
  exact S.realize_regular i (S.loadAt G) (fun b ↦ S.between G e i b * play i F)
    (S.unload G i) (fun _ _ _ ↦ h ..)

variable {S}

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem Legal.low {E : Exchange t p Y e s hi} (hS : S.Legal E)
    (room : Room p s) (allow : Allowance t p Y s)
    {lo : Matrix n n ℂ} {A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)}
    (hA : LowExchange p e s lo E.move A) :
    ∃ B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L), ‖A - B‖ ≤ gateError p ∧
      LowModel p s Y (t.bundle p) e lo (exportTensor (S.playAll e B)) := by
  obtain ⟨G, F, X, hG, hF, hX, he⟩ := hA
  obtain ⟨D, i, hc, U, V, rfl⟩ := hX
  refine ⟨_, he, _, _, ?_, ⟨_, _, allow.reg, S.sum_regular (hS.covered room hG hF)⟩,
    ⟨_, _, allow.thin hc, S.sum_thin e U V⟩⟩
  funext x
  simp only [exportTensor, playAll, playOne_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Allowance
section

/-!
# Recovery price accounting

Following paper 6 §i18, we check the budgets. For the regular term
only the bare wire and slow/head-inventory costs are allowed, plus a
small overhead. For the rank-loss term we may also spend the gathers of
scalar resources; we still need a saving. Two points requiring close
estimates are the moment-code loss and the change between slow-clock
masks; we need both losses in *total* (over all tracks and samples)
to be small even in bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Tiles Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_prod bits_congr bits_nonneg bits_subsingleton)

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y : Type} [Fintype Y]

section
variable {U V : Type} [Fintype U] [Fintype V]

private theorem log2_lb : (1/2 : ℝ) ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log2_ub : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem bits_le {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card U : ℝ) ≤ Real.exp (Real.log 2 * b)) :
    bits U ≤ b := by
  rcases isEmpty_or_nonempty U with _|_
  · rwa [bits_subsingleton]
  rw [bits_eq, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), mul_comm]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

private theorem card_bits [Nonempty U] :
    Real.exp (Real.log 2 * bits U) = (Fintype.card U : ℝ) := by
  rw [bits_eq, Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log]
  positivity

private theorem bits_increase [Nonempty V] {d : ℝ} (hd : 0 ≤ d)
    (h : (Fintype.card U : ℝ) ≤ Fintype.card V * Real.exp d) :
    bits U ≤ bits V + 2 * d := by
  apply bits_le (add_nonneg (bits_nonneg V) (by positivity))
  rw [mul_add, Real.exp_add, card_bits]
  refine h.trans ?_
  gcongr
  linarith only [mul_le_mul_of_nonneg_right log2_lb hd]

private theorem bits_mono [Nonempty V] (h : Fintype.card U ≤ Fintype.card V) :
    bits U ≤ bits V := by
  apply bits_le (bits_nonneg _)
  simpa [card_bits] using h

private theorem bits_pow {n : ℕ} (h : Fintype.card U ≤ 2 ^ n) :
    bits U ≤ n := by
  apply bits_le (by positivity)
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

end

private theorem choose_scale {n k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : (n : ℝ) ≤ k * Real.exp δ) (d : ℕ) :
    ((n+d).choose d : ℝ) ≤ (k+d).choose d * Real.exp (d * δ) := by
  have hs (i : ℕ) :
      ((n+1).ascFactorial i : ℝ) ≤ (k+1).ascFactorial i * Real.exp (i * δ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ, add_mul _ _ δ, one_mul, Real.exp_add]

      refine (mul_le_mul (b := (k + 1 + i : ℝ) * Real.exp δ) ?_ ih
        (by positivity) (by positivity)).trans ?_
      · linarith only [hn, mul_le_mul_of_nonneg_left (Real.one_le_exp hδ)
          (by positivity : 0 ≤ (i : ℝ) + 1)]
      · exact le_of_eq (by ring)
  specialize hs d
  simp only [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

theorem eventually_env (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ p : Pace L, bits (Env p Y) ≤ bits (SlowMono p Y) + 1 := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop (6 * Fintype.card Y))]
    with L hL p
  let a : ℝ := m L
  have ha : 1 ≤ a := by unfold a; exact_mod_cast m_pos L
  have ha' : 0 < a := by positivity
  let δ := 3 / a ^ 99
  have hd : 0 ≤ δ := by unfold δ; positivity
  rw [Env, SlowMono, Tensor.bits_pi, Tensor.bits_pi]
  have hs (i : Samples L) : bits (Simplex Y ((cMask p Y).total i)) ≤
      bits (Simplex Y (slowLen p i)) + 2 * (Fintype.card Y * δ) := by
    apply bits_increase (by positivity)
    rw [Simplex.card, Simplex.card]
    apply choose_scale hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (by positivity))
    simp only [cMask, slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    change a^100 * _ + 3 * a * _ ≤ a^100 * _ * (3 / a^99 + 1)
    exact le_of_eq (by field_simp; ring)
  refine (Finset.sum_le_sum (fun i _ ↦ hs i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  have hn : 6 * (Fintype.card Y : ℝ) ≤ a := by unfold a; exact_mod_cast hL
  unfold δ
  field_simp
  change a * _ * _ * _ ≤ _
  refine le_trans ?_ (pow_le_pow_right₀ ha (by decide : 2 ≤ 99))
  linarith only [mul_le_mul_of_nonneg_left hn ha'.le]

theorem spare_mul (L : ℕ) : (spare L : ℝ) * lam L ^ 30 = 1 := by
  simp only [spare, lam, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (by positivity)

/-- Cost of going from the moment-code dimension to raw tracks. -/
theorem track_bits (h : t.Good L) :
    bits (t.Tracks L) ≤ bits (t.Code L) + 4 := by
  have hl := lam_pos L
  have hs : bits t.P ≤ bits t.Start + 2 * lam L ^ 50 := by
    refine bits_increase (by positivity) (h.full.trans ?_)
    rw [add_comm]
    gcongr
    exact Real.add_one_le_exp _
  rw [Code, wire, ← bits_congr (Fintype.equivFin _), Tracks, Origins,
    Tensor.bits_pi, Tensor.bits_pi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Track, bits_prod]
  have h30 := pow_le_pow_of_le_one hl.le (lam_le_one L) (by decide : 30 ≤ 50)
  have he : (copies L : ℝ) * lam L^50 ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h30 (by positivity)).trans ?_
    rw [copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    linarith only [pow_le_one₀ (n := 30) hl.le (lam_le_one L)]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (copies L)), he]

theorem bits_split (t : Tiles) (L : ℕ) :
    bits (t.Tracks L) = bits t.Track + bits (t.Rest L) := by
  rw [bits_congr (t.expose (L := L) ⟨0, Nat.succ_pos _⟩), bits_prod]

theorem eventually_bend :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L →
      bend L * bits t.D ≤ 1 ∧ bend L * bits t.Track ≤ 1 + R L := by
  filter_upwards [(bend_small 40).eventually (ge_mem_nhds zero_lt_one)] with L hL t h
  have hc := mul_le_mul_of_nonneg_left (bits_pow h.coarse) (bend_nonneg L)
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (m L : ℝ), ← mul_assoc] at hc
  refine ⟨hc.trans hL, ?_⟩
  rw [Track, bits_prod, mul_add, ← bend_mul_H]
  exact add_le_add (hc.trans hL)
    (mul_le_mul_of_nonneg_left (bits_pow h.payload) (bend_nonneg L))

theorem eventually_broadcast :
    ∀ᶠ L in atTop, 1000 + 41 * bits (Rep L) ≤ (L : ℝ) ^ 10 ∧
      (L : ℝ) ^ 10 ≤ R L := by
  filter_upwards [eventually_ge_atTop 10] with L hL
  have h : bits (Rep L) ≤ ((L^2 * 30 + 1 : ℕ) : ℝ) := by
    apply bits_pow
    rw [Fintype.card_fin, copies, spare, ← pow_mul, pow_succ _ (_*30)]
    rw [mul_two]; gcongr; exact Nat.one_le_pow _ _ (by decide)
  push_cast at h
  have hl : (10 : ℝ) ≤ L := by exact_mod_cast hL
  rw [R, Nat.cast_pow]
  refine ⟨?_, pow_le_pow_right₀ (by linarith) (by decide)⟩
  have he : (L : ℝ)^2 * 10^8 ≤ (L : ℝ)^2 * L^8 := by gcongr
  linarith only [h, he, one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ L by linarith)]

private theorem bits_receipt {U V : Type} [Fintype U] [Fintype V] [Nonempty V] {w : ℝ}
    (hw : 0 ≤ w) (hv : Real.exp w ≤ Fintype.card V)
    (hu : (Fintype.card U : ℝ) ≤ Real.exp (-w) * Fintype.card V) :
    bits U ≤ bits V - w := by
  rw [← card_bits, Real.exp_le_exp] at hv
  apply bits_le (sub_nonneg.mpr <| hv.trans
    (mul_le_of_le_one_left (bits_nonneg _) log2_ub))
  rw [mul_sub, sub_eq_add_neg, add_comm, Real.exp_add, card_bits]
  refine hu.trans ?_
  gcongr
  exact mul_le_of_le_one_left hw log2_ub

theorem rank_bits [NeZero (M p)] {D : Type} [Fintype D]
    (hM : Real.exp (100 * R L) ≤ M p)
    (hD : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    bits D ≤ bits (K₀ p Y) + (bits (t.Head p) + bits t.Track) - 100 * R L := by
  rw [neg_mul] at hD
  have hv : M p ≤ Fintype.card (t.GateIdx p Y) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  rw [← bits_prod, ← bits_prod]
  exact bits_receipt (by positivity) (hM.trans (by exact_mod_cast hv)) hD

private theorem K_bits' {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [Nonempty U]
    (h : Fintype.card U ≤ Fintype.card (V × W)) :
    bits U ≤ bits V + bits W := by
  obtain ⟨v,w⟩ := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le h) |>.some
  have : Nonempty V := ⟨v⟩
  have : Nonempty W := ⟨w⟩
  rw [← bits_prod]
  exact bits_mono h

theorem passive
    (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
    {cost size : ℝ}
    (hs : 2 * cost ≤ size)
    (h : (19 + 1.11 * bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC +
      41 * bits (Rep L) ≤ cost) :
    Passive L (tmul (meshTensor WA WB AB BC) (broadcast (Rep L))) size cost := by
  apply ((passive_mesh ..).prod (passive_mesh L Unit (Rep L) (Rep L) (Rep L))).mono
  · rw [bits_subsingleton Unit]
    linarith only [h, hs, bits_nonneg WA, bits_nonneg WB, bits_nonneg BC, bits_nonneg (Rep L),
      mul_nonneg (bend_nonneg L) (bits_nonneg WA)]
  · rw [bits_subsingleton Unit]
    linarith only [h]

def pot (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] :=
  40 * bits (t.Code L) + 21 * (bits (t.Head p) + bits (SlowMono p Y))

def packet (p : Pace L) := bits (S₀ p) + 20 * bits (S₁ p)

theorem pot_eq (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [NeZero (M p)] :
    ((t.bundle p).shape p Y).gather = pot t p Y := by
  change 20 * bits (t.Code L) + bits (SlowMono p Y × t.Head p) +
    20 * bits (SlowMono p Y × t.Head p × t.Code L) = _
  simp only [bits_prod, pot]
  ring

theorem packet_eq (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = packet p := by
  change 20 * bits Unit + bits (S₀ p) + 20 * bits (S₁ p) = _
  rw [bits_subsingleton Unit, mul_zero, zero_add, packet]

private theorem small_bits {U : Pace L → Type} [∀ p, Fintype (U p)]
    (h : Sublight (fun p ↦ (Fintype.card (U p) : ℝ))) :
    ∀ᶠ p in fast L, bits (U p) ≤ p.light / 1000 := by
  filter_upwards [h.bound (show (0 : ℝ) < 1/2000 by norm_num)] with p hp
  have := p.light_pos
  apply bits_le (by positivity)
  refine hp.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right log2_lb this.le]

theorem eventually_small_costs (t : Tiles) (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      2 * regularCost p Y (t.bundle p) ≤ p.light ∧
      ∀ s, 2 * thinCost p s Y (t.bundle p) ≤ p.light := by
  filter_upwards [small_bits (t.sublight_head L), small_bits (slowMono_sublight Y L),
    small_bits (scalar_A_sublight L 0), small_bits (scalar_C_sublight L 0),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * bits (t.Code L))),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * (L : ℝ)^10))]
    with p hd hs ha hc hw hl _
  change bits (S₀ p) ≤ _ at ha
  change bits (S₁ p) ≤ _ at hc
  simp only [regularCost, thinCost, pot_eq, packet_eq, packet, pot, forall_const]
  constructor <;> linarith [p.light_pos, Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_allowance (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L → ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      ∀ s, Allowance t p Y s := by
  filter_upwards [eventually_env Y, eventually_bend, eventually_broadcast]
    with L hE hB hc t ht
  obtain ⟨hc, hr⟩ := hc
  obtain ⟨hd, hp⟩ := hB t ht
  filter_upwards [eventually_small_costs t L Y,
    (tendsto_natCast_atTop_atTop.comp (tendsto_M L)).eventually
      (eventually_ge_atTop (Real.exp (100 * R L)))]
    with p hs hM _ s
  have hw := track_bits ht
  have hx := bits_split t L
  constructor
  · apply passive _ _ _ _ hs.1
    simp only [regWB, regAB, regBC, Deck, regularCost, pot_eq, pot, bits_prod]
    linarith only [hc, hE p, hd, hw, hx, (show bits t.Track = _ from bits_prod t.D t.P)]
  · intro D _ hD
    apply passive _ _ _ _ (hs.2 s)
    rw [thinCost, pot_eq, pot, packet_eq, packet, bits_prod (K₁ p Y), bits_prod (t.Head p)]
    linarith only [hc, hr, hE p, hp, hw, hx, rank_bits hM hD,
      K_bits' (card_K₀ p Y), K_bits' (card_K₁ p Y), Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_small (t : Tiles) (L : ℕ) :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)], (t.bundle p).Small p := by
  filter_upwards [((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Code L)))).bound
    (show (0 : ℝ) < 1/100 by norm_num)] with p hp _
  rwa [Bundle.Small, div_eq_inv_mul, ← one_div]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tracking
section

/-!
# Script arithmetic budgets and precision

Tracking ideal behavior at arbitrary places through arithmetic plays.
We combine height and precision budgets. If each knob is tracked,
then so is the whole play; we only need this once for each witness
view.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ} {p : Pace L} {σ : qbar →+* ℂ}

def digits (p : Pace L) : ℝ := (m L : ℝ) ^ 30 * p.N

section
variable {U V W X : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X]

/-- Tracking: arithmetic height and precision at one view. -/
structure TracksAt (p : Pace L) (σ : qbar →+* ℂ) (h : ℝ) (d : qbar)
    (A : Matrix U V (ArithPoly L)) (B : Matrix U V (Poly L)) : Prop where
  budget : Budget h d A
  precise : Matrix.Precise (digits p) h (A.map (map σ)) B

namespace TracksAt
variable {A : Matrix U V (ArithPoly L)} {B : Matrix U V (Poly L)}
  {h h' : ℝ} {d d' : qbar}

theorem exactView (ha : Budget h d A) :
    TracksAt p σ h d A (A.map (map σ)) :=
  ⟨ha, .refl (ha.house σ)⟩

theorem fromBudget (ha : Budget h d A) (hh : 0 ≤ h)
    (he : ‖A.map (map σ) - B‖ ≤ gateError p) :
    TracksAt p σ (h + 2) d A B := by
  refine ⟨ha.mono (by linarith), .of_error (by unfold digits; positivity) (ha.house σ)
    (he.trans (Real.exp_le_exp.mpr ?_))⟩
  unfold digits; linarith

theorem mono (ha : TracksAt p σ h d A B) (hh : h ≤ h') :
    TracksAt p σ h' d A B := ⟨ha.budget.mono hh, ha.precise.mono hh⟩

theorem one [DecidableEq U] :
    TracksAt p σ 0 1 (1 : Matrix U U (ArithPoly L)) 1 := by
  refine ⟨.one, ?_⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact .one

theorem mul {A' : Matrix V W (ArithPoly L)} {B' : Matrix V W (Poly L)}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A * A') (B * B') := by
  refine ⟨ha.budget.mul ha'.budget, ?_⟩
  rw [Matrix.map_mul]
  exact ha.precise.mul ha'.precise

theorem kr {A' : Matrix W X (ArithPoly L)} {B' : Matrix W X (Poly L)}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A ⊗ₖ A') (B ⊗ₖ B') := by
  refine ⟨ha.budget.kronecker ha'.budget, ?_⟩
  rw [mapMat_kronecker]
  exact ha.precise.kronecker ha'.precise

theorem sub (ha : TracksAt p σ h d A B) (u : W → U) {v : X → V} (hv : Function.Injective v) :
    TracksAt p σ h d (A.submatrix u v) (B.submatrix u v) :=
  ⟨ha.budget.submatrix u hv, ha.precise.submatrix u hv⟩

theorem diag [DecidableEq W] {A : W → Matrix U V (ArithPoly L)} {B : W → Matrix U V (Poly L)}
    (hh : 0 ≤ h) (ha : ∀ i, TracksAt p σ h 1 (A i) (B i)) :
    TracksAt p σ h 1 (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) := by
  refine ⟨.blockDiagonal (Den.one.mono hh) (fun i ↦ (ha i).budget), ?_⟩
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact .blockDiagonal fun i ↦ (ha i).precise

theorem sum {A : W → Matrix U V (ArithPoly L)} {B : W → Matrix U V (Poly L)}
    (ha : ∀ i, TracksAt p σ h d (A i) (B i)) (hd : Den h' d)
    (hw : (Fintype.card W : ℝ) * Real.exp h ≤ Real.exp h') :
    TracksAt p σ h' d (∑ i, A i) (∑ i, B i) := by
  refine ⟨.sum hd (fun i _ ↦ (ha i).budget) (by simpa), ?_⟩
  rw [mapMat_sum]
  refine .sum (f := fun _ ↦ h) (fun i _ ↦ (ha i).precise) ?_
  simpa

end TracksAt
end
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}

/-- Fixed tolls and overhead are affordable. -/
structure FeeOK (p : Pace L) (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) : Prop where
  toll (ω : Offsets L s) : ‖Bridge.toll ℂ p Y e ω‖ ≤ Real.exp p.light
  rep : (Fintype.card (Rep L) : ℝ) ≤ Real.exp p.light

theorem eventually_fee (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) :
    ∀ᶠ p in fast L, FeeOK p Y e s := by
  filter_upwards [eventually_all.mpr (fun ω : Offsets L s ↦
    ((light_aMask L Y).shift (slip (R := ℂ) e ω)).bound_one),
    (Sublight.const (Fintype.card (Rep L))).bound_one] with p ht hc
  exact ⟨ht, hc⟩

omit [DecidableEq Y] in
theorem FeeOK.tracks (h : FeeOK p Y e s) (ω : Offsets L s) :
    TracksAt p σ p.light 1 (Bridge.toll qbar p Y e ω) (Bridge.toll ℂ p Y e ω) := by
  rw [← toll_map _ _ _ _ σ]
  refine .exactView ⟨Den.one.mono p.light_pos.le, clears_one.mpr ?_, fun τ ↦ ?_⟩
  · rw [← toll_map _ _ _ _ (Int.castRingHom qbar)]
    intro i j
    apply mem_ints.mpr
    intro a
    rw [Matrix.map_apply, coeff_map_apply]
    exact isIntegral_algebraMap
  · rw [toll_map]
    exact h.toll ω

open TracksAt

theorem tracks_twist (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [DecidableEq Y] (j : Rep L) :
    TracksAt p σ 0 1 (twist t p Y j (ArithPoly L)) (twist t p Y j (Poly L)) := by
  have h : TracksAt p σ (0 + (0 + 0)) (1 * (1 * 1))
      (twist t p Y j (ArithPoly L)) (twist t p Y j (Poly L)) :=
    one.kr (((one.sub _ (t.swap p).injective).kr one).sub _ (t.layer p j).injective)
  simpa using h

omit [DecidableEq Y] in
theorem tracks_play {A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) :
    TracksAt p σ h d (play j A) (play j B) := by
  rw [← add_zero h, ← mul_one d]
  exact (ha.kr one).sub _ (activeSplit j).injective

def knob (p : Pace L) := 10 * p.light

theorem knob_nonneg (p : Pace L) : 0 ≤ knob p :=
  mul_nonneg (by norm_num) p.light_pos.le

structure Runs (σ : qbar →+* ℂ) (S : (Script t p Y s (ArithPoly L))) (T : (Script t p Y s (Poly L))) : Prop where
  send : TracksAt p σ (knob p) 1 S.send T.send
  read : TracksAt p σ (knob p) 1 S.read T.read
  pre x : TracksAt p σ (knob p) 1 (S.pre x) (T.pre x)
  exit x : TracksAt p σ (knob p) 1 (S.exit x) (T.exit x)
  follow j b : TracksAt p σ (knob p) 1 (S.follow j b) (T.follow j b)
  act b x : TracksAt p σ (knob p) 1 (S.act b x) (T.act b x)

def Script.atPlace (S : (Script t p Y s (ArithPoly L))) (σ : qbar →+* ℂ) : (Script t p Y s (Poly L)) where
  send := S.send.map (MvPolynomial.map σ)
  read := S.read.map (MvPolynomial.map σ)
  pre x := (S.pre x).map (MvPolynomial.map σ)
  exit x := (S.exit x).map (MvPolynomial.map σ)
  follow j b := (S.follow j b).map (MvPolynomial.map σ)
  act b x := (S.act b x).map (MvPolynomial.map σ)

namespace Runs

variable {S : Script t p Y s (ArithPoly L)} {T : Script t p Y s (Poly L)}

omit [DecidableEq Y] in
theorem place (H : Runs σ S T) (τ : qbar →+* ℂ) : Runs τ S (S.atPlace τ) where
  send := .exactView H.send.budget
  read := .exactView H.read.budget
  pre x := .exactView (H.pre x).budget
  exit x := .exactView (H.exit x).budget
  follow j b := .exactView (H.follow j b).budget
  act b x := .exactView (H.act b x).budget

theorem feed (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.feed T.feed := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.send)

theorem drain (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.drain T.drain := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.read)

theorem playOne (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) (b : (Call t p Y s)) :
    TracksAt p σ (h + 61 * p.light) d (S.playOne e A j b) (T.playOne e B j b) := by
  rw [show h + 61 * p.light =
      (knob p + 0 + knob p) + ((knob p + (p.light + knob p)) + h) + knob p + knob p by
      unfold knob; ring,
    show d = (1*1*1) * ((1*(1*1))*d) * 1 * 1 by simp]
  refine .mul (.mul (.mul ?_ (.mul ?_ (tracks_play ha j))) ?_) H.feed
  · exact .mul (H.drain.mul (tracks_twist ..)) (.diag (knob_nonneg p) (fun _ ↦ H.exit _))
  · exact .mul (.diag (knob_nonneg p) (fun _ ↦ H.act ..))
      ((hfee.tracks _).kr (H.follow ..))
  · exact .diag (knob_nonneg p) (fun _ ↦ H.pre _)

end Runs

def tally (p : Pace L) := gateBudget p + 100 * p.light

theorem Runs.playAll {S : (Script t p Y s (ArithPoly L))} {T : (Script t p Y s (Poly L))}
    (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)} {B : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)} {d}
    (ha : Budget (gateBudget p) d A) (he : ‖A.map (map σ) - B‖ ≤ gateError p)
    (b : (Call t p Y s)) :
    TracksAt p σ (tally p) d (S.playAll e A b) (T.playAll e B b) := by
  have h0 : 0 ≤ gateBudget p := by unfold gateBudget; positivity
  refine .sum (fun j ↦ H.playOne hfee (.fromBudget ha h0 he) j b)
    (ha.den.mono ?_) ?_
  · unfold tally; linarith only [p.light_ge_one]
  · refine (mul_le_mul_of_nonneg_right hfee.rep (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, tally]
    linarith only [p.light_ge_one]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tune
section

/-!
# Tuning scripts

We tune arithmetic knobs for scripted plays to match the blueprint
at high. Integrality and archimedean bounds come from the usual
tuning lemma; cost is low due to degree bounds on the knobs.
We tune so as to preserve legality after every embedding. For the
filtered operations this is by projecting (in Weyl coordinates).
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ} {p : Pace L}

open Clock
open Real (exp)

/-- Tune one polynomial coefficientwise by algebraic integers. -/
theorem tune_poly {V : Type} (x : MvPolynomial V ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : MvPolynomial V qbar, y ∈ ints V ∧
      ‖map (algebraMap qbar ℂ) y - x‖ ≤ x.support.card * ε ∧
      (∀ σ : qbar →+* ℂ, ‖map σ y‖ ≤ ‖x‖ + x.support.card * 2) ∧
      (x = 0 → y = 0) := by
  classical
  choose f he hi hb using fun d ↦ tuneRoot (coeff d x) hε
  refine ⟨∑ d ∈ x.support, monomial d (f d), sum_mem ?_, ?_, ?_, ?_⟩
  · intro d _
    apply mem_ints.mpr
    intro a
    rw [coeff_monomial_apply]
    split
    · exact hi d
    · exact isIntegral_zero
  · rw [map_sum]
    conv_lhs => arg 1; rhs; rw [x.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, ← map_sub, norm_monomial]
    exact he d
  · intro σ
    rw [map_sum]
    refine (norm_sum_le ..).trans ?_
    rw [norm_eq_sum x, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, norm_monomial]
    exact hb d σ
  · rintro rfl
    simp

def sparse (p : Pace L) : Prop :=
  ∀ x : (Poly L), x.totalDegree ≤ 2*p.N → (x.support.card : ℝ) ≤ exp p.light

theorem eventually_sparse (L : ℕ) :
    ∀ᶠ p in fast L, sparse p := by
  filter_upwards [((((Sublight.const 2).mul (N_sublight L)).add (Sublight.const 1)).pow
    (Fintype.card (Vars L))).bound_one] with p hp x hx
  refine le_trans ?_ hp
  exact_mod_cast (x.card_support_le.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _))

section
variable {U V : Type} [Fintype U] [Fintype V]

structure Tunable (p : Pace L) (B : Matrix U V (Poly L)) : Prop where
  small : ‖B‖ ≤ exp (3*p.light)
  deg : ∀ i j, (B i j).totalDegree ≤ 2*p.N
  width : (Fintype.card V : ℝ) ≤ exp p.light

namespace Tunable
variable {B : Matrix U V (Poly L)}

theorem approx (hb : Tunable p B) (hp : sparse p) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Matrix U V (ArithPoly L), Budget (5*p.light) 1 A ∧
      ‖A.map (map (algebraMap qbar ℂ)) - B‖ ≤ ε ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  let δ := ε / exp p.light / exp p.light
  have hd : 0 < δ := by unfold δ; positivity
  choose a hi he hs hz using fun i j ↦ tune_poly (B i j) hd
  have hl := p.light_ge_one
  refine ⟨Matrix.of a, ⟨Den.one.mono (by positivity), clears_one.mpr hi, ?_⟩, ?_, hz⟩
  · intro τ
    refine (Matrix.opNorm_le_iff (by positivity)).mpr (fun i ↦ ?_)
    have h (j) : ‖map τ (a i j)‖ ≤ ‖B i j‖ + exp p.light * 2 := by
      refine (hs i j τ).trans ?_
      gcongr
      exact hp _ (hb.deg i j)
    refine (Finset.sum_le_sum (fun j _ ↦ h j)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (add_le_add ((B.row_le_opNorm i).trans hb.small)
      (mul_le_mul_of_nonneg_right hb.width (by positivity))).trans ?_
    rw [← mul_assoc, ← Real.exp_add, show 5*p.light = 3*p.light + 2*p.light by ring,
      Real.exp_add (3*p.light)]
    have hu : 3 ≤ exp (2*p.light) := by linarith [Real.add_one_le_exp (2*p.light)]
    linarith only [Real.exp_le_exp.mpr (show p.light + p.light ≤ 3*p.light by linarith),
      mul_le_mul_of_nonneg_left hu (Real.exp_pos (3*p.light)).le]
  · refine (Matrix.opNorm_le_card (c := exp p.light * δ) (by positivity)
      (fun i j ↦ (he i j).trans (mul_le_mul_of_nonneg_right (hp _ (hb.deg i j)) hd.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right hb.width (by positivity)).trans ?_
    unfold δ
    exact le_of_eq (by field_simp)

theorem tune (hb : Tunable p B) (hp : sparse p) :
    ∃ A, TracksAt p (algebraMap qbar ℂ) (knob p) 1 A B ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  have hl := p.light_ge_one
  obtain ⟨A,h,e,z⟩ := hb.approx hp (ε := gateError p) (Real.exp_pos _)
  exact ⟨A, (.mono (.fromBudget h (by positivity) e) (by unfold knob; linarith)), z⟩

theorem light (h : ‖B‖ ≤ exp p.light) (hd : ∀ i j, (B i j).totalDegree ≤ p.N)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) : Tunable p B :=
  ⟨h.trans (Real.exp_le_exp.mpr (by linarith only [p.light_pos])),
    fun i j ↦ (hd i j).trans (by omega), hw⟩

theorem constant {B : Matrix U V ℂ} (h : ‖B‖ ≤ exp p.light)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) :
    Tunable p (B.map C) :=
  light ((B.opNorm_map_le _ (fun x ↦ (norm_C x).le)).trans h) (by simp) hw

end Tunable
end

section
variable {Y : Type} [Fintype Y] {a b : StageClock L Y} {q : Samples L → ℕ}

theorem clears_project {F : Matrix b.Idx a.Idx (ArithPoly L)} (h : Clears 1 F) (q : Samples L → ℕ) :
    Clears 1 (project q F) := by
  let S := ints (Vars L)
  let G : Matrix b.Idx a.Idx S := Matrix.of fun i j ↦ ⟨F i j, clears_one.mp h i j⟩
  change Clears 1 (project q (G.map S.subtype))
  rw [project_map]
  exact clears_one.mpr (fun i j ↦ (project q G i j).property)

theorem Tunable.filtered {B : Matrix b.Idx a.Idx (Poly L)}
    (hb : Tunable p B) (hp : sparse p) (hc : projectCost a b ≤ exp p.light)
    (hf : Filtered q B) :
    ∃ A, TracksAt p (algebraMap qbar ℂ) (knob p) 1 A B ∧
      ∀ σ : qbar →+* ℂ, Filtered q (A.map (map σ)) := by
  obtain ⟨F, hF, he, -⟩ := hb.approx hp (ε := gateError p / exp p.light)
    (by unfold gateError; positivity)
  have hl := p.light_ge_one
  have hfg : Budget (p.light + 5*p.light) 1 (project q F) := by
    refine ⟨Den.one.mono (by positivity), clears_project hF.clears q, fun σ ↦ ?_⟩
    rw [← project_map, Real.exp_add]
    exact (norm_project ..).trans (mul_le_mul hc (hF.house σ) (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨project q F, .mono (.fromBudget hfg (by positivity) ?_)
    (by unfold knob; linarith), fun σ ↦ ?_⟩
  · rw [← project_map, ← hf.project_eq, ← project_sub]
    refine (norm_project ..).trans
      ((mul_le_mul hc he (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  · rw [← project_map]
    exact filtered_project ..

end

theorem LightMask.overhead {Y : Type} [Fintype Y] {k : Pace L → StageClock L Y}
    (h : LightMask k) :
    Sublight (fun p ↦ (k p).overhead) :=
  h.card.mul (Sublight.const_pow h 2)

theorem LightMask.projectCost {Y : Type} [Fintype Y] {a b : Pace L → StageClock L Y}
    (ha : LightMask a) (hb : LightMask b) :
    Sublight (fun p ↦ Clock.projectCost (a p) (b p)) :=
  ha.card.mul (hb.card.mul ((hb.overhead.mul ha.overhead).mul ha.overhead))
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}

variable {hi : Matrix n n ℂ}

namespace Script

structure TunableScript (B : (Script t p Y s (Poly L))) : Prop where
  send : Tunable p B.send
  read : Tunable p B.read
  pre x : Tunable p (B.pre x)
  exit x : Tunable p (B.exit x)
  follow j b : Tunable p (B.follow j b)
  act b x : Tunable p (B.act b x)

theorem TunableScript.tune {B : (Script t p Y s (Poly L))} {E : Exchange t p Y e s hi} (hb : B.TunableScript)
    (hl : B.Legal E) (hp : sparse p) (hc : projectCost (aMask p Y) (cMask p Y) ≤ exp p.light) :
    ∃ A : (Script t p Y s (ArithPoly L)), Runs (algebraMap qbar ℂ) A B ∧ ∀ σ, (A.atPlace σ).Legal E := by
  obtain ⟨a, ha, -⟩ := hb.send.tune hp
  obtain ⟨b, hb', -⟩ := hb.read.tune hp
  choose c hc' _ using fun x ↦ (hb.pre x).tune hp
  choose d hd _ using fun x ↦ (hb.exit x).tune hp
  choose f hf hf' using fun j u ↦ (hb.follow j u).tune hp
  choose g hg hg' using fun u x ↦ (hb.act u x).filtered hp hc (hl.filtered ..)
  refine ⟨⟨a, b, c, d, f, g⟩, ⟨ha, hb', hc', hd, hf, hg⟩,
    fun σ ↦ ⟨fun u x ↦ hg' u x σ, fun j u i k h ↦ hl.routed j u ?_⟩⟩
  intro he
  apply h
  change map σ (f j u i k) = _
  rw [hf' _ _ _ _ he, map_zero]

end Script

section
variable {U V W : Type} [Fintype V]

theorem op_mul [Fintype U] [Fintype W] {A : Matrix U V (Poly L)} {B : Matrix V W (Poly L)}
    {a b : ℝ} (ha : ‖A‖ ≤ exp a) (hb : ‖B‖ ≤ exp b) :
    ‖A * B‖ ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le)

theorem degree_mul {A : Matrix U V (Poly L)} {B : Matrix V W (Poly L)} {a b : ℕ}
    (ha : ∀ i j, (A i j).totalDegree ≤ a) (hb : ∀ i j, (B i j).totalDegree ≤ b) (i j) :
    ((A * B) i j).totalDegree ≤ a + b :=
  (totalDegree_finsetSum ..).trans (Finset.sup_le (fun k _ ↦
    (totalDegree_mul ..).trans (add_le_add (ha i k) (hb k j))))

end

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

theorem tunable_coat {G : StageGauge L Y}
    (ha : GaugeBound p (aMask p Y) G) (hc : GaugeBound p (cMask p Y) G)
    (hk : (aMask p Y).overhead ≤ exp p.light)
    (hw : (Fintype.card (K₀ p Y) : ℝ) ≤ exp p.light) :
    Tunable p (h.coat o d G) := by
  refine ⟨?_, ?_, hw⟩
  · rw [show 3*p.light = p.light + p.light + p.light by ring]
    exact op_mul (op_mul hc.norm_g ((norm_weyl ..).trans hk)) ha.norm_back
  · rw [show 2*p.N = (p.N + 0) + p.N by omega]
    refine degree_mul (degree_mul hc.deg_g ?_) ha.deg_back
    intro i j
    rw [knee, ← weyl_map _ _ (C (R := ℂ)), Matrix.map_apply, totalDegree_C]

end Room

theorem eventually_swing (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) o (d : SlowOps p Y),
      ‖h.swing e hi o d‖ ≤ exp (2*p.light) := by
  filter_upwards [(light_aMask L Y).overhead.bound_one, eventually_all.mpr
    (fun ω : Offsets L s ↦ ((light_aMask L Y).shift (jog e hi ω)).bound_one)]
    with p hk hj h o d
  rw [Room.swing, two_mul]
  exact op_mul ((norm_weyl ..).trans hk) (hj _)

theorem Exchange.norm_order (E : Exchange t p Y e s hi) (b : (Call t p Y s)) :
    ‖E.order b‖ ≤ 1 :=
  t.norm_order _ (E.scored b)

theorem Tiles.sublight_deck (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Deck p) : ℝ)) := by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Tracks L)))).congr
    fun p ↦ by simp [Deck]

theorem eventually_tune (Y : Type) [Fintype Y] [DecidableEq Y] (t : Tiles)
    (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) (E : Exchange t p Y e s hi) (ξ : ℂ), ‖ξ‖ = 1 →
      ∃ S, Runs (algebraMap qbar ℂ) S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E := by
  have ha := light_aMask L Y
  have hc := light_cMask L Y
  filter_upwards [eventually_sparse L, (ha.projectCost hc).bound_one,
    ha.card.bound_one, hc.card.bound_one, ha.overhead.bound_one,
    (t.sublight_deck L).bound_one, (Sublight.const (Fintype.card (t.Code L))).bound_one,
    (Sublight.const (Fintype.card (t.Tracks L))).bound_one, t.code_light L]
    with p hp hc wa wc hk wd ws wr hl h E ξ hξ
  refine Script.TunableScript.tune ?_ (E.legal h ξ) hp hc
  obtain ⟨hs, hr⟩ := hl ξ hξ
  refine ⟨.constant hs ws, .constant hr wr,
    fun x ↦ .light (E.boundsA x).norm_g (E.boundsA x).deg_g wa,
    fun x ↦ .light (E.boundsC x).norm_back (E.boundsC x).deg_back wc,
    fun j b ↦ .constant ?_ wd,
    fun b x ↦ h.tunable_coat _ _ (E.boundsA x) (E.boundsC x) hk wa⟩
  refine (t.norm_post _ (E.fault.trans ?_) (E.norm_order b)).trans (Real.one_le_exp p.light_pos.le)
  simp

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Assembly
section

/-!
# From exchange to bridge

The analogue of paper 6 Bridge (§i12, i17–18). Our variant is directly
in a protocol/price language and uses the exchange and Weyl filtration
adapted to our choice of seeds. Here we combine:

* Amplification and the high path formula;
* Low-side recovery and its price analysis;
* Arithmetic tuning and precision tracking.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ} {p : Pace L}

open Real (exp)

/-- Log gain from amplification of fault suppression. -/
def saving (p : Pace L) : ℝ := copies L * (M p : ℝ)

def request (p : Pace L) : ℝ := (m L : ℝ) ^ 20 * p.N

structure Enough (p : Pace L) : Prop where
  height : tally p ≤ lam L ^ 4 * p.N
  error :
    exp (tally p - digits p) + exp (22*p.light - saving p) ≤ exp (-request p)

private theorem exp_sum_le {a b c : ℝ} (ha : a ≤ c-1) (hb : b ≤ c-1) :
    exp a + exp b ≤ exp c := by
  refine (add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb)).trans ?_
  rw [← mul_two]
  calc
    _ ≤ exp (c-1) * exp 1 := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

theorem eventually_enough :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Enough p := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop 2),
    tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    (lam_small 30).eventually (ge_mem_nhds zero_lt_one)]
    with L hm hl h30
  have hl0 := lam_pos L
  have hd : 0 < lam L ^ 4 - lam L ^ 6 := by
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hl0 hl (by decide))
  filter_upwards [M_eq L, ((light_little L).const_mul_left 100).bound hd] with p hM hp
  have hn : (1 : ℝ) ≤ p.N := by exact_mod_cast p.N_pos
  have ht : tally p ≤ lam L ^ 4 * p.N := by
    rw [tally, gateBudget, add_comm, ← le_sub_iff_add_le, ← sub_mul]
    simpa [Real.norm_eq_abs, abs_of_pos, p.light_pos] using hp
  have hx : tally p ≤ p.N :=
    ht.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hl0.le hl.le))
  have hs : digits p ≤ saving p := by
    rw [digits, saving, hM, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_mul_le_mul_right _ (pow_pos hl0 10)
    rw [mul_assoc, ← pow_add, copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    rw [mul_comm]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0.le hl.le (by decide)) (by positivity)).trans h30
  have hr : p.N ≤ request p :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast m_pos L))
  have he : 2 ^ 10 * request p ≤ digits p := by
    rw [digits, request, show 30 = 10+20 by rfl, pow_add, mul_assoc]
    gcongr
    exact_mod_cast hm
  refine ⟨ht, exp_sum_le ?_ ?_⟩ <;> linarith only [hx, hs, he, hr, hn, p.light_le]

variable {n Y τ : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
  {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ} {views : (qbar →+* ℂ) → τ → Prop}
  {s : ℕ} {t : Tiles} {e : n ↪ Lane L}

namespace Exchange

variable (E : Exchange t p Y e s hi) (h : Room p s)

theorem amplified {ξ : ℂ} {S}
    (hs : Runs (algebraMap qbar ℂ) S (E.blueprint h ξ)) (b : Call t p Y s)
    (hw : ‖h.swing e hi b.1 b.2.1‖ ≤ exp (2*p.light)) :
    ‖(E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b)‖ ≤
      exp (22*p.light - saving p) := by
  rw [E.perfect_all, norm_neg]
  rw [show 22*p.light - saving p =
    knob p + (2*p.light + -saving p) + knob p by unfold knob; ring,
    response, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine op_mul (op_mul hs.drain.precise.right ?_) hs.feed.precise.right
  rw [Real.exp_add]
  refine (Matrix.opNorm_kronecker_le ..).trans (mul_le_mul hw
    ((Matrix.opNorm_map_le _ _ (fun x ↦ (norm_C x).le)).trans ?_)
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [saving, ← mul_neg, Real.exp_nat_mul]
  exact t.norm_remnant E.fault (E.norm_order b) (Fin.last _)

variable [NeZero (M p)]

theorem bridgeStep (low : E.Low views lo) (henough : Enough p)
    (hfee : FeeOK p Y e s)
    (allow : Allowance t p Y s)
    (swing : ∀ o (d : SlowOps p Y), ‖h.swing e hi o d‖ ≤ exp (2*p.light))
    (tune : ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∃ S, Runs (algebraMap qbar ℂ) S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E) :
    BridgeStep p s Y (t.bundle p) e views hi lo := by
  refine ⟨E.path h, E.path_zero h, fun ξ hξ ↦ ?_⟩
  obtain ⟨d, hb⟩ := E.height
  obtain ⟨S, hs, hl⟩ := tune ξ hξ
  have high := hs.playAll hfee hb (show ‖_ - E.perfect‖ ≤ _ from E.high)
  have ht : gateBudget p ≤ tally p :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) p.light_pos.le)
  have hd := hb.den.mono (ht.trans henough.height)
  refine ⟨d, exportTensor (S.playAll e E.gate), hd.ne, hd.integral, hd.house, ?_, ?_, ?_, ?_⟩
  · intro i a
    rw [← coeff_C_mul, exportTensor]
    exact mem_ints.mp ((high _).budget.clears _ _) a
  · intro σ i
    rw [exportTensor, ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _)]
    exact (Matrix.entry_le_opNorm ..).trans (((high _).budget.mono henough.height).house σ)
  · intro i
    have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
    rw [E.path_order h hne, exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans
        ((add_le_add (high _).precise.error (E.amplified h hs _ (swing ..))).trans henough.error))
  · intro σ v hv
    obtain ⟨B, he, hm⟩ := (hl σ).low h allow (low σ v hv)
    refine ⟨_, hm, fun i ↦ ?_⟩
    rw [exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      (((hs.place σ).playAll hfee hb he _).precise.error.trans
        ((le_add_of_nonneg_right (Real.exp_pos _).le).trans henough.error))

end Exchange

theorem SwapToBridge.assemblyStep : SwapToBridge := by
  intro n τ Y _ _ _ views hi lo hswap
  filter_upwards [hswap, eventually_room, eventually_enough, eventually_allowance Y]
    with L hL hr he ha
  simp only [← Finset.mem_range]
  rw [eventually_all_finset]
  intro s hs
  rw [Finset.mem_range] at hs
  obtain ⟨t, ht, hx⟩ := hL s hs
  filter_upwards [hr, he, ha t ht, hx,
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_tune Y t e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_swing Y e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_fee Y e s),
    eventually_small t L, (tendsto_M L).eventually (eventually_gt_atTop 0)]
    with p room enough allow ex tune swing fee small hM
  have : NeZero (M p) := ⟨hM.ne'⟩
  refine ⟨t.bundle p, small, fun e ↦ ?_⟩
  obtain ⟨E, hE⟩ := ex e
  exact E.bridgeStep (room s hs) hE enough (fee e) (allow s)
    (swing e (room s hs)) (tune e (room s hs) E)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end
