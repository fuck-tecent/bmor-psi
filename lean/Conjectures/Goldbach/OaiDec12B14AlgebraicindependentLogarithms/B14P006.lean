import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P004
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P005
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Support
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Matrix
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P001
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Compiler.Core.Encode
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

def letter (h : Spans d a) (m : Mon σ d) : U := (h m.val m.le).choose

theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec

theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]

def encode (h : Spans d a) (p : MvPolynomial σ ℂ) : U → ℂ :=
  Function.extend h.letter (fun m => coeff m.val p) (fun _ => 0)

theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u

theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl

end Spans

theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩

def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)

theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))

def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)

theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _

def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩

def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)

theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _

def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))

def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))

theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega

theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]

variable [Fintype σ]

def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x

def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)

theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w

theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)

theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))

theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring

theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)

theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)

namespace Valid

variable {s} (v : s.Valid) {q : ℝ}
include v

theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))

theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)

theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- MatrixApprox.PiKronecker
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)

section
variable [CommMonoid R]

theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl

theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib

theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl

theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl

theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl

theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib

theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib

theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib

theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]

theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]

theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm

theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm

theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm

theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm

theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl

theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl

theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl

theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))

theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))

theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _

theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _

theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _

theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _

theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm

theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm

variable [DecidableEq ι]

theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]

theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]

end

section
variable [CommMonoidWithZero R]

theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))

theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)

theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]

@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

end

section
variable [CommSemiring R]

def piKVecMulti : MultilinearMap (RingHom.id R) (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [RingHom.id_apply, Pi.smul_apply, piKVec_update, smul_mul_assoc]

theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl

def piKroneckerMulti : MultilinearMap (RingHom.id R) (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _

theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl

variable [DecidableEq ι]

theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]

theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v

theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))

theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm

variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]

def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul

theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl

theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n

theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom

end

theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))

section Tensor

open Module PiTensorProduct

variable [CommSemiring R]

variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]

theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm

theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]

variable [∀ i, Finite (μ i)]

def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun

theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]

theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]

variable {E : Type*} [AddCommMonoid E] [Module R E]

def piKVecLift : MultilinearMap (RingHom.id R) (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))

theorem piKVecLift_piKVec (f : MultilinearMap (RingHom.id R) (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]

theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]

theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]

theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]

theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)


theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)

end Tensor

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- MatrixApprox.Chain
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}

export MumfordTate.L (msteps)

section

variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)

theorem msteps_zero : msteps A 0 = 1 := rfl

theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl

theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]

variable {A} {k : ℕ}

theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]

end

section

open Finset

variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}

theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))

variable [NormedField K]

theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]

theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]

theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs

theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs

end

end

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
