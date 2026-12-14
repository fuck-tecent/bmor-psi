import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

namespace OAI.NumberTheory.Transcendence

lemma taylorSeries_fun_sum {x : ℂ} {ι : Type*} {s : Finset ι}
    {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, taylorSeries x (f i) := by
  rw [← taylorSeries_sum h]
  congr 1
  funext z
  rw [Finset.sum_apply]

end OAI.NumberTheory.Transcendence

-- OAI.Combinatorics.DirectedWalk
section

/-!
# Directed walks in product order

The last edge of the list is traversed first, as when a product of linear maps acts on a
vector. Walks are stable under list concatenation and relabeling.
-/

section

namespace OAI.Combinatorics

variable {V J : Type*}

/-- The list, traversed tail-first, walks from x to y. -/
def IsDirectedWalk (src dst : J → V) : List J → V → V → Prop
  | [], x, y => x = y
  | j :: l, x, y => dst j = y ∧ IsDirectedWalk src dst l x (src j)

namespace IsDirectedWalk

variable {s t : J → V} {l l' : List J} {x y z : V} {j : J}

@[simp] theorem iff_nil : IsDirectedWalk s t [] x y ↔ x = y := .rfl

@[simp] theorem iff_cons : IsDirectedWalk s t (j :: l) x y ↔ t j = y ∧ IsDirectedWalk s t l x (s j) :=
  .rfl

theorem nil : IsDirectedWalk s t [] x x := iff_nil.mpr rfl

theorem cons (h : IsDirectedWalk s t l x (s j)) :
    IsDirectedWalk s t (j :: l) x (t j) :=
  iff_cons.mpr ⟨rfl,h⟩

theorem single : IsDirectedWalk s t [j] (s j) (t j) :=
  nil.cons

theorem append (h : IsDirectedWalk s t l y z) (h' : IsDirectedWalk s t l' x y) :
    IsDirectedWalk s t (l ++ l') x z := by
  induction l generalizing z with
  | nil =>
    cases iff_nil.mp h
    exact h'
  | cons j l ih =>
    obtain ⟨rfl, hl⟩ := iff_cons.mp h
    exact (ih hl).cons

variable {V' J' : Type*} {s' t' : J' → V'}

theorem mapOn (h : IsDirectedWalk s t l x y) (f : J → J') (g : V → V')
    (hs : ∀ j ∈ l, s' (f j) = g (s j))
    (ht : ∀ j ∈ l, t' (f j) = g (t j)) :
    IsDirectedWalk s' t' (l.map f) (g x) (g y) := by
  induction l generalizing y with
  | nil =>
    cases iff_nil.mp h
    exact nil
  | cons j l ih =>
    obtain ⟨rfl, hl⟩ := iff_cons.mp h
    refine iff_cons.mpr ⟨ht j List.mem_cons_self, ?_⟩
    rw [hs j List.mem_cons_self]
    exact ih hl (fun j' hj => hs j' (List.mem_cons_of_mem _ hj))
      (fun j' hj => ht j' (List.mem_cons_of_mem _ hj))

theorem relabel (h : IsDirectedWalk s t l x y) (g : V → V') :
    IsDirectedWalk (fun j => g (s j)) (fun j => g (t j)) l (g x) (g y) := by
  simpa only [List.map_id] using h.mapOn (s' := (fun j => g (s j)))
    (t' := (fun j => g (t j))) id g (fun _ _ => rfl) (fun _ _ => rfl)

theorem range (x : ℕ → V) (n : ℕ) :
    IsDirectedWalk x (fun i => x (i+1)) (List.range n).reverse (x 0) (x n) := by
  induction n with
  | zero => exact nil
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append]
    exact ih.cons

end IsDirectedWalk

end OAI.Combinatorics

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.ErrorBounds
section

/-!
# Numeric budget for the Leakage Cauchy bound
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter
open scoped Topology

/-- Cost for amplification on low rows in one shrink step. -/
def shrinkCost (η δ : ℝ) : ℝ :=
  4 * δ * Real.sqrt (δ / η)

/-- Cost for one application of return disks.

At failure rows use deeper attenuation (at threshold `T`, with tails ≤`ζ`),
and pay to reverse that extra attenuation just at those rows.
-/
def returnCost (B T ζ τ ω : ℝ) : ℝ :=
  1000 * ζ + 4 * τ + (2 * B + 8 * T) * Real.sqrt (2 * ω)

/--
A sufficient budget:
* `η>0` target relative error/mode size parameter;
* `t`, `T` two tail thresholds;
* `B` bound for receiver loops.

The terminal tail tolerance is `η` at threshold `t`.
The other tail tolerance `ζ`, at threshold `T`, can depend on both
`η` and `t`. The tolerance `τ` on disk states (and `ω` for failure probability) can depend also on `T` and `B`.
-/
structure ErrorBudget (η t T B ζ τ ω : ℝ) : Prop where
  eta_pos : 0 < η
  t_pos : 0 < t
  T_pos : 0 < T
  B_pos : 0 < B
  zeta_pos : 0 < ζ
  tau_pos : 0 < τ
  omega_pos : 0 < ω
  budget : ∃ (n : ℕ) (δ : ℝ), 0 < n ∧ 0 < δ ∧ δ < η ∧ n * δ = 2 * t ∧
    n * shrinkCost η δ ≤ η ∧
    (n : ℝ) * returnCost B T ζ τ ω ≤ η

theorem exists_errorBudget {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    ∃ ζ > 0, ∀ T > 0, ∀ B > 0, ∃ τ > 0, ErrorBudget η t T B ζ τ τ := by
  have d := tendsto_const_div_atTop_nhds_zero_nat (2*t)
  have conv : Tendsto (fun n : ℕ =>
      8*t * Real.sqrt ((2*t/n) / η)) atTop (𝓝 0) := by
    simpa using (d.div_const η).sqrt.const_mul (8*t)
  obtain ⟨n,hn,hδ,hcost⟩ :=
    ((eventually_gt_atTop 0).and <| (d.eventually (gt_mem_nhds hη)).and
      (conv.eventually (ge_mem_nhds hη))).exists
  let ζ := η / 2000 / n
  have hζ : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ, hζ, fun T hT B hB => ?_⟩
  let cost (τ : ℝ) := (n:ℝ) * returnCost B T ζ τ τ
  have hc : Continuous cost := by unfold cost returnCost; fun_prop
  have h0 : cost 0 < η := by
    simp [cost, returnCost, ζ]
    field_simp
    linarith
  obtain ⟨τ,hτ,hr⟩ :=
    ((show ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ from self_mem_nhdsWithin).and
     ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (ge_mem_nhds h0))).exists

  refine ⟨τ,hτ,hη,ht,hT,hB,hζ,hτ,hτ,n,2*t/n,hn,by positivity,hδ,by field_simp,?_,hr⟩
  unfold shrinkCost
  rw [← mul_assoc, show (n:ℝ)*(4*(2*t/n)) = 8*t by field_simp; ring]
  exact hcost

variable {η t T B ζ τ ω : ℝ}

/-- The shrink/return argument at fixed budget, isolated as an induction
pattern. `inner s L` is the leak bound ≤ L for arrays of evaluations of the
regular kernel in an inner disk with attenuation s, and `outer` similarly
for the outer circle. -/
theorem ErrorBudget.iterate (q : ErrorBudget η t T B ζ τ ω)
    (inner outer : ℝ → ℝ → Prop)
    (terminal : outer (2*t) (1000*η))
    (step : ∀ s L, 0 ≤ s → inner s L →
      outer s (L + returnCost B T ζ τ ω))
    (shrink : ∀ s δ L, 0 ≤ s → 0 < δ → δ < η → outer (s+δ) L →
      inner s (L + shrinkCost η δ)) :
    ∃ L, inner 0 L ∧ L + returnCost B T ζ τ ω ≤ 1002*η := by
  obtain ⟨n,δ,hn,hδ,hδη,e,hsh,hrt⟩ := q.budget
  have iter (k : ℕ) (hk : 0 < k) (L : ℝ)
      (ho : outer (k*δ) L) :
      ∃ L', inner 0 L' ∧ L' + returnCost B T ζ τ ω ≤
        L + k * (shrinkCost η δ + returnCost B T ζ τ ω) := by
    induction k, hk using Nat.le_induction generalizing L with
    | base =>
      refine ⟨_, shrink 0 δ L le_rfl hδ hδη (by simpa using ho), ?_⟩
      push_cast; exact le_of_eq (by ring)
    | succ k _ ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ho
      have h0 : 0 ≤ k * δ := by positivity
      obtain ⟨L',hi,h⟩ := ih _ (step _ _ h0 (shrink _ _ _ h0 hδ hδη ho))
      refine ⟨L',hi,h.trans ?_⟩
      push_cast; exact le_of_eq (by ring)
  obtain ⟨L,hL,h⟩ := iter n hn (1000*η) (by rwa [e])
  exact ⟨L,hL,h.trans (by rw [mul_add]; linarith only [hsh,hrt])⟩

theorem ErrorBudget.scale (q : ErrorBudget η t T B ζ τ ω) {s : ℝ} (hs : 0 < s) :
    ErrorBudget (s*η) (s*t) (s*T) (s*B) (s*ζ) (s*τ) ω := by
  obtain ⟨hp,h₁,h₂,h₃,h₄,h₅,h₆,n,δ,pn,pd,d,e,h,h'⟩ := q
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity,h₆,n,s*δ,pn,by positivity,by gcongr,?_,?_,?_⟩
  · rw [mul_left_comm (n:ℝ), e]; ring
  · apply le_trans _ (mul_le_mul_of_nonneg_left h hs.le)
    unfold shrinkCost
    rw [show (s*δ)/(s*η) = δ/η by field_simp]
    exact le_of_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_left h' hs.le)
    unfold returnCost
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.Analysis.BlockShear
section

/-!
# Block shear dilations

Combining a lower shear with a quarterTurn turn gives an invertible map on two copies of the
space. Its cube, reindexed over a product, is the block dilation. We prove intertwining
identities and operator norm bounds for the dilation and its inverse.
-/

section
noncomputable section

namespace OAI.Analysis.BlockShear
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {n m R S : Type*}

def blockIndexEquiv (n : Type*) : Fin 2 × n ≃ n ⊕ n where
  toFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (0,·) (1,·)
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro (x|x) <;> rfl

section

variable {p : Type*} (A B C D : Matrix m n R)

def blocks : Matrix (Fin 2 × m) (Fin 2 × n) R :=
  (fromBlocks A B C D).submatrix (blockIndexEquiv _) (blockIndexEquiv _)

lemma blocks_00 (i : m) (j : n) : blocks A B C D (0,i) (0,j) = A i j := rfl

lemma blocks_01 (i : m) (j : n) : blocks A B C D (0,i) (1,j) = B i j := rfl

lemma blocks_10 (i : m) (j : n) : blocks A B C D (1,i) (0,j) = C i j := rfl

lemma blocks_11 (i : m) (j : n) : blocks A B C D (1,i) (1,j) = D i j := rfl

lemma blocks_mul [Semiring R] [Fintype n] (E F G H : Matrix n p R) :
    blocks A B C D * blocks E F G H =
      blocks (A * E + B * G) (A * F + B * H)
             (C * E + D * G) (C * F + D * H) := by
  unfold blocks
  rw [submatrix_mul_equiv, fromBlocks_multiply]

lemma blocks_add [Add R] (E F G H : Matrix m n R) :
    blocks A B C D + blocks E F G H =
      blocks (A+E) (B+F) (C+G) (D+H) := by
  unfold blocks
  rw [← fromBlocks_add]
  rfl

lemma blocks_neg [Neg R] :
    -blocks A B C D = blocks (-A) (-B) (-C) (-D) := by
  unfold blocks
  rw [← fromBlocks_neg]
  rfl

lemma blocks_sub [AddGroup R] (E F G H : Matrix m n R) :
    blocks A B C D - blocks E F G H =
      blocks (A-E) (B-F) (C-G) (D-H) := by
  simp only [sub_eq_add_neg, blocks_add, blocks_neg]

lemma blocks_map (f : R → S) :
    (blocks A B C D).map f =
      blocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  unfold blocks
  rw [← fromBlocks_map]
  rfl

lemma blocks_diag [Semiring R] :
    blocks A 0 0 A = (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ A := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply]

lemma blocks_one [Semiring R] [DecidableEq n] :
    blocks (1 : Matrix n n R) 0 0 1 = 1 := by
  rw [blocks_diag, one_kronecker_one]

end

section

variable [Semiring R] [DecidableEq n]

def lower (A : Matrix n n R) :=
  blocks 1 0 A 1

lemma lower_zero :
    lower (0 : Matrix n n R) = 1 :=
  blocks_one

lemma lower_add [Fintype n] (A B : Matrix n n R) :
    lower (A + B) = lower A * lower B := by
  simp [lower, blocks_mul]

lemma lower_single (A : Matrix n n R) :
    lower A = 1 + single (1 : Fin 2) (0 : Fin 2) 1 ⊗ₖ A := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply,
      Matrix.single]

lemma lower_map [Semiring S] (A : Matrix n n R) (f : R →+* S) :
    (lower A).map f = lower (A.map f) := by
  simp [lower, blocks_map]

end

section

variable [Ring R] [DecidableEq n]

def quarterTurn (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :=
  blocks (0 : Matrix n n R) (-1) 1 0

lemma quarterTurn_kronecker :
    quarterTurn n R = !![(0:R), -1; 1, 0] ⊗ₖ (1 : Matrix n n R) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn, blocks_00, blocks_01, blocks_10, blocks_11]

variable [Fintype n]

lemma quarterTurn_mul :
    quarterTurn n R * quarterTurn n R = -1 := by
  calc
    _ = -blocks (1 : Matrix n n R) 0 0 1 := by simp [quarterTurn, blocks_mul, blocks_neg]
    _ = -1 := by rw [blocks_one]

def lowerUnit (A : Matrix n n R) :
    (Matrix (Fin 2 × n) (Fin 2 × n) R)ˣ where
  val := lower A
  inv := lower (-A)
  val_inv := by rw [← lower_add, add_neg_cancel, lower_zero]
  inv_val := by rw [← lower_add, neg_add_cancel, lower_zero]

def quarterTurnUnit (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [Ring R] :
    (Matrix (Fin 2 × n) (Fin 2 × n) R)ˣ where
  val := quarterTurn n R
  inv := -quarterTurn n R
  val_inv := by rw [mul_neg, quarterTurn_mul, neg_neg]
  inv_val := by rw [neg_mul, quarterTurn_mul, neg_neg]

def shearStep (A : Matrix n n R) :=
  lowerUnit A * quarterTurnUnit n R

def triple (A B : Matrix n n R) :=
  shearStep A * shearStep B * shearStep A

variable (A B : Matrix n n R)

lemma shearStep_factor : (shearStep A).val = lower A * quarterTurn n R := rfl

lemma shearStep_val : (shearStep A).val = blocks 0 (-1) 1 (-A) := by
  simp [shearStep_factor, lower, quarterTurn, blocks_mul]

lemma shearStep_inv : (shearStep A)⁻¹.val = blocks (-A) 1 (-1) 0 := by
  change -quarterTurn n R * lower (-A) = _
  simp [lower, quarterTurn, blocks_neg, blocks_mul]

lemma shearStep_map [Ring S] (f : R →+* S) :
    (shearStep A).val.map f = (shearStep (A.map f)).val := by
  simp [shearStep_val, blocks_map, Matrix.map_neg f f.map_neg]

lemma triple_factor :
    (triple A B).val = (shearStep A).val * (shearStep B).val * (shearStep A).val := rfl

lemma triple_factor_inv :
    (triple A B)⁻¹.val =
      (shearStep A)⁻¹.val * ((shearStep B)⁻¹.val * (shearStep A)⁻¹.val) := rfl

lemma triple_val :
    (triple A B).val = blocks B (1 - B * A) (A * B - 1)
      (A - (A * B - 1) * A) := by
  simp [triple_factor, shearStep_val, blocks_mul, sub_eq_add_neg, add_comm]

lemma triple_exact (h : A * B = 1) (h' : B * A = 1) :
    (triple A B).val = blocks B 0 0 A := by
  simp [triple_val, h, h']

lemma triple_exact_inv (h : A * B = 1) (h' : B * A = 1) :
    (triple A B)⁻¹.val = blocks A 0 0 B := by
  apply (triple A B).isUnit.mul_right_inj.mp
  rw [Units.mul_inv]
  simp [triple_exact A B h h', blocks_mul, h, h', blocks_one]

lemma triple_map [Ring S] (f : R →+* S) :
    (triple A B).val.map f = (triple (A.map f) (B.map f)).val := by
  simp only [triple_factor, Matrix.map_mul, shearStep_map]

lemma triple_inv_map [Ring S] (f : R →+* S) :
    (triple A B)⁻¹.val.map f = (triple (A.map f) (B.map f))⁻¹.val := by
  apply (triple (A.map f) (B.map f)).isUnit.mul_right_inj.mp
  rw [Units.mul_inv, ← triple_map, ← Matrix.map_mul, Units.mul_inv]
  simp

end

lemma lower_det [CommRing R] [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    (lower A).det = 1 := by
  rw [lower, blocks, det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
    det_one, mul_one]

lemma quarterTurn_det [CommRing R] [DecidableEq n] [Fintype n] :
    (quarterTurn n R).det = 1 := by
  rw [quarterTurn_kronecker, det_kronecker]
  simp [det_fin_two]

lemma shearStep_det [CommRing R] [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    (shearStep A).val.det = 1 := by
  rw [shearStep_factor, det_mul, lower_det, quarterTurn_det, mul_one]

lemma triple_det [CommRing R] [DecidableEq n] [Fintype n] (A B : Matrix n n R) :
    (triple A B).val.det = 1 := by
  simp only [triple_factor, det_mul, shearStep_det, mul_one]

section Intertwine

variable [Ring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {A' : Matrix n n R} {P : Matrix m n R}

lemma lower_intertwine (h : A * P = P * A') :
    lower A * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * lower A' := by
  simp [← blocks_diag, lower, blocks_mul, h]

lemma shearStep_intertwine (h : A * P = P * A') :
    (shearStep A).val * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * (shearStep A').val := by
  simp [← blocks_diag, shearStep_val, blocks_mul, h]

lemma triple_intertwine {B : Matrix m m R} {B' : Matrix n n R}
    (h : A * P = P * A') (g : B * P = P * B') :
    (triple A B).val * ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ P) * (triple A' B').val := by
  rw [triple_factor, triple_factor]
  rw [Matrix.mul_assoc, shearStep_intertwine h, ← Matrix.mul_assoc,
      Matrix.mul_assoc (shearStep A).val, shearStep_intertwine g,
      ← Matrix.mul_assoc, shearStep_intertwine h, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]

end Intertwine

/-- Reassociate the double register on input `m × n`, to bundle together
the auxiliary indices (doubled mode and mode) `Fin 2 × m`. -/
def reshuffle (P : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
    Matrix ((Fin 2 × m) × n) ((Fin 2 × m) × n) R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm P

lemma reshuffle_mul [Fintype m] [Fintype n] [Semiring R]
    (P Q : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
    reshuffle (P * Q) = reshuffle P * reshuffle Q := by
  simp [reshuffle, submatrix_mul_equiv]

lemma reshuffle_kronecker [DecidableEq m] [Semiring R]
    (P : Matrix n n R) :
    reshuffle ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ
      ((1 : Matrix m m R) ⊗ₖ P)) =
    (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  rw [← one_kronecker_one]
  ext ⟨⟨a,i⟩,x⟩ ⟨⟨b,j⟩,y⟩
  exact (mul_assoc _ _ _).symm

section

variable [Ring R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A : Matrix (m × n) (m × n) R)

def blockDilation :
    (Matrix ((Fin 2 × m) × n) ((Fin 2 × m) × n) R)ˣ :=
  Units.map (reindexRingEquiv R (Equiv.prodAssoc ..).symm).toMulEquiv.toMonoidHom
    (triple A A)

lemma blockDilation_val :
    (blockDilation A).val = reshuffle (triple A A).val := rfl

lemma blockDilation_inv :
    (blockDilation A)⁻¹.val = reshuffle (triple A A)⁻¹.val := rfl

lemma blockDilation_map [Ring S] (f : R →+* S) :
    (blockDilation A).val.map f = (blockDilation (A.map f)).val := by
  rw [blockDilation_val, blockDilation_val, ← triple_map]
  rfl

lemma blockDilation_inv_map [Ring S] (f : R →+* S) :
    (blockDilation A)⁻¹.val.map f = (blockDilation (A.map f))⁻¹.val := by
  rw [blockDilation_inv, blockDilation_inv, ← triple_inv_map]
  rfl

lemma blockDilation_intertwine (B : Matrix (m × n) (m × n) R) (P : Matrix n n R)
    (h : A * ((1 : Matrix m m R) ⊗ₖ P) = ((1 : Matrix m m R) ⊗ₖ P) * B) :
    (blockDilation A).val * ((1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P) =
    ((1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P) * (blockDilation B).val := by
  rw [blockDilation_val, blockDilation_val, ← reshuffle_kronecker,
      ← reshuffle_mul, ← reshuffle_mul,
      triple_intertwine h h]

end

section

variable [CommRing R] [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

lemma blockDilation_det (A : Matrix (m × n) (m × n) R) :
    (blockDilation A).val.det = 1 := by
  rw [blockDilation_val, reshuffle, det_reindex_self, triple_det]

lemma blockDilation_perfect (P : Matrix n n R) (h : P * P = 1) :
    (blockDilation ((1 : Matrix m m R) ⊗ₖ P)).val =
      (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  have h' : ((1 : Matrix m m R) ⊗ₖ P) * ((1 : Matrix m m R) ⊗ₖ P) = 1 := by
    rw [← mul_kronecker_mul, h, one_mul, one_kronecker_one]
  rw [blockDilation_val, triple_exact _ _ h' h', blocks_diag, reshuffle_kronecker]

lemma blockDilation_perfect_inv (P : Matrix n n R) (h : P * P = 1) :
    (blockDilation ((1 : Matrix m m R) ⊗ₖ P))⁻¹.val =
      (1 : Matrix (Fin 2 × m) (Fin 2 × m) R) ⊗ₖ P := by
  apply (blockDilation ((1 : Matrix m m R) ⊗ₖ P)).isUnit.mul_right_inj.mp
  rw [Units.mul_inv, blockDilation_perfect P h, ← mul_kronecker_mul, h, one_mul, one_kronecker_one]

end

section Norm

variable [RCLike R] [Fintype m] [Fintype n] [DecidableEq n]

lemma norm_blocks (A B C D : Matrix m n R) :
    ‖blocks A B C D‖ ≤ (‖A‖ + ‖B‖) + (‖C‖ + ‖D‖) := by
  rw [blocks, l2_opNorm_submatrix_equiv]
  exact l2_opNorm_fromBlocks ..

lemma norm_quarterTurn : ‖quarterTurn n R‖ ≤ 2 := by
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg, zero_add, add_zero]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma norm_lower (A : Matrix n n R) :
    ‖lower A‖ ≤ 1 + ‖A‖ := by
  rw [lower_single]
  apply (norm_add_le _ _).trans
  rw [l2_opNorm_kronecker, l2_opNorm_single, show ‖(1:R)‖ = 1 from norm_one, one_mul]
  gcongr
  exact l2_opNorm_one_le

lemma norm_shearStep (A : Matrix n n R) :
    ‖(shearStep A).val‖ ≤ 2 + ‖A‖ := by
  rw [shearStep_val]
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma norm_shearStep_inv (A : Matrix n n R) :
    ‖(shearStep A)⁻¹.val‖ ≤ 2 + ‖A‖ := by
  rw [shearStep_inv]
  apply (norm_blocks _ _ _ _).trans
  simp only [norm_zero, norm_neg]
  linarith [l2_opNorm_one_le (K := R) (n := n)]

lemma shearStep_sub (A B : Matrix n n R) :
    ‖(shearStep A).val - (shearStep B).val‖ ≤ ‖A - B‖ := by
  rw [shearStep_val, shearStep_val, blocks_sub]
  apply (norm_blocks _ _ _ _).trans
  rw [sub_self, sub_self, sub_self, neg_sub_neg, norm_sub_rev]
  simp

lemma shearStep_inv_sub (A B : Matrix n n R) :
    ‖(shearStep A)⁻¹.val - (shearStep B)⁻¹.val‖ ≤ ‖A - B‖ := by
  rw [shearStep_inv, shearStep_inv, blocks_sub]
  apply (norm_blocks _ _ _ _).trans
  rw [neg_sub_neg, norm_sub_rev]
  simp

private lemma cube_sub {A : Type*} [SeminormedRing A] {a b : A} {c d : ℝ}
    (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (h : ‖a-b‖ ≤ d) :
    ‖a*a*a - b*b*b‖ ≤ 3 * c^2 * d := by
  have hm {x y : A} {r s : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ s) : ‖x*y‖ ≤ r*s :=
    (norm_mul_le ..).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))
  calc
    _ = ‖a*a*(a-b) + a*(a-b)*b + (a-b)*b*b‖ := by
      rw [mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, mul_assoc a a b]
      congr 1
      abel
    _ ≤ (‖a*a*(a-b)‖ + ‖a*(a-b)*b‖) + ‖(a-b)*b*b‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ (c*c*d + c*d*c) + d*c*c := add_le_add (add_le_add (hm (hm ha ha) h) (hm (hm ha h) hb)) (hm (hm h hb) hb)

    _ = _ := by ring

lemma triple_same_sub {A B : Matrix n n R} {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖(triple A A).val - (triple B B).val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ ∧
    ‖(triple A A)⁻¹.val - (triple B B)⁻¹.val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ := by
  exact ⟨cube_sub ((norm_shearStep _).trans (by gcongr))
      ((norm_shearStep _).trans (by gcongr)) (shearStep_sub A B), by
    rw [triple_factor_inv, triple_factor_inv, ← mul_assoc, ← mul_assoc]
    exact cube_sub ((norm_shearStep_inv _).trans (by gcongr))
      ((norm_shearStep_inv _).trans (by gcongr)) (shearStep_inv_sub A B)⟩

lemma blockDilation_sub [DecidableEq m] {A B : Matrix (m × n) (m × n) R}
    {r : ℝ} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖(blockDilation A).val - (blockDilation B).val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ ∧
    ‖(blockDilation A)⁻¹.val - (blockDilation B)⁻¹.val‖ ≤ 3 * (2+r)^2 * ‖A-B‖ := by
  have t (X Y : Matrix (Fin 2 × (m × n)) (Fin 2 × (m × n)) R) :
      ‖reshuffle X - reshuffle Y‖ = ‖X-Y‖ :=
    (l2_opNorm_reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm (X-Y))
  simpa only [blockDilation_val, blockDilation_inv, t] using triple_same_sub ha hb

end Norm

end OAI.Analysis.BlockShear

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets
section

/-!
# Stack matrix sections

Elementary calculus for the stacked evaluations and jets used in
Cauchy calibration. The analytic lemma `analyticAt_l2` plays for
`Matrix.Norms.L2Operator` the role that
`OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic` plays for the entrywise norm.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology

variable {ι m n p : Type*}

/-- Stack rows of matrices vertically, putting mode index first. -/
def rows (f : ι → Matrix m n ℂ) : Matrix (ι × m) n ℂ :=
  Matrix.of fun a b => f a.1 a.2 b

lemma rows_apply (f : ι → Matrix m n ℂ) (a b) : rows f a b = f a.1 a.2 b := rfl

/-- Stacked Taylor coefficients at zero. -/
def jet (d : ℕ) (f : ℂ → Matrix m n ℂ) : Matrix (Fin d × m) n ℂ :=
  Matrix.of fun a b => PowerSeries.coeff a.1.val (taylorSeries 0 (fun z => f z a.2 b))

lemma jet_apply (d : ℕ) (f : ℂ → Matrix m n ℂ) (a b) :
    jet d f a b = PowerSeries.coeff a.1.val (taylorSeries 0 (fun z => f z a.2 b)) := rfl

lemma rows_add (f g : ι → Matrix m n ℂ) :
    rows (fun i => f i + g i) = rows f + rows g := rfl

lemma rows_sub (f g : ι → Matrix m n ℂ) :
    rows (fun i => f i - g i) = rows f - rows g := rfl

lemma rows_smul (f : ι → Matrix m n ℂ) (c : ℂ) :
    rows (fun i => c • f i) = c • rows f := rfl

lemma rows_mul [Fintype n] (f : ι → Matrix m n ℂ) (g : Matrix n p ℂ) :
    rows f * g = rows (fun i => f i * g) := rfl

variable [Fintype ι] [Fintype m]

lemma cross_rows [DecidableEq ι] (A : ι → Matrix p m ℂ) (f : ι → Matrix m n ℂ) :
    rowBlockDiagonal A * rows f = rows (fun i => A i * f i) := by
  ext ⟨i, a⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rowBlockDiagonal_apply, rows_apply, ite_mul,
    zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma kron_rows [DecidableEq m] (A : Matrix p ι ℂ) (f : ι → Matrix m n ℂ) :
    (A ⊗ₖ 1) * rows f = rows (fun i => ∑ j, A i j • f j) := by
  ext ⟨i, a⟩ b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, rows_apply, Matrix.one_apply, mul_ite, ite_mul,
    Matrix.sum_apply]

lemma diag_rows [DecidableEq ι] [DecidableEq m] (c : ι → ℂ) (f : ι → Matrix m n ℂ) :
    (diagonal c ⊗ₖ 1) * rows f = rows (fun i => c i • f i) := by
  simp [kron_rows, diagonal_apply, ite_smul]

variable [Fintype n] [DecidableEq n]

lemma norm_rows {f : ι → Matrix m n ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖f i‖ ≤ B) :
    ‖rows f‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  rw [l2_opNorm_le_iff_sq (by positivity)]
  intro x
  rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
  calc
    _ ≤ ∑ _ : ι, (B ^ 2 * ∑ j, ‖x j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => (l2_opNorm_le_iff_sq hB).mp (h i) x
    _ = _ := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma analyticAt_l2 {f : E → Matrix m n ℂ} {x : E} :
    AnalyticAt ℂ f x ↔ ∀ a b, AnalyticAt ℂ (fun z => f z a b) x := by
  let e : (m → n → ℂ) ≃L[ℂ] Matrix m n ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  refine Iff.trans (b := AnalyticAt ℂ (e.symm ∘ f) x) ?_ ?_
  · exact ⟨fun h => (e.symm.analyticAt _).comp h, fun h => (e.analyticAt _).comp h⟩

  · exact (analyticAt_pi_iff (f := fun a z b => f z a b)).trans
      (forall_congr' fun a => analyticAt_pi_iff (f := fun b z => f z a b))

lemma analyticOnNhd_l2 {f : E → Matrix m n ℂ} {s : Set E} :
    AnalyticOnNhd ℂ f s ↔ ∀ a b, AnalyticOnNhd ℂ (fun z => f z a b) s := by
  constructor
  · exact fun h a b _ hx => analyticAt_l2.mp (h _ hx) a b
  · exact fun h _ hx => analyticAt_l2.mpr fun a b => h a b _ hx

lemma analytic_rows {f : ι → E → Matrix m n ℂ} {s : Set E} (h : ∀ i, AnalyticOnNhd ℂ (f i) s) :
    AnalyticOnNhd ℂ (fun z => rows (fun i => f i z)) s :=
  analyticOnNhd_l2.mpr fun a b => analyticOnNhd_l2.mp (h a.1) a.2 b

open PowerSeries

section Strip

/-- Divide out a power of `z`, assuming enough vanishing. -/
def strip (d : ℕ) (f : ℂ → Matrix m n ℂ) (z : ℂ) : Matrix m n ℂ :=
  if z = 0 then Matrix.of fun a b => coeff d (taylorSeries 0 (fun t => f t a b))
  else (z ^ d)⁻¹ • f z

omit [Fintype m] [Fintype n] [DecidableEq n] in
lemma strip_ne {z : ℂ} (hz : z ≠ 0) (d : ℕ) (f : ℂ → Matrix m n ℂ) :
    strip d f z = (z ^ d)⁻¹ • f z := ite_eq_right hz

omit [Fintype m] [Fintype n] [DecidableEq n] in
lemma strip_zero (d : ℕ) (f : ℂ → Matrix m n ℂ) (a b) :
    strip d f 0 a b = coeff d (taylorSeries 0 (fun t => f t a b)) := by
  simp [strip]

lemma analytic_strip {s : Set ℂ} {f : ℂ → Matrix m n ℂ} (hf : AnalyticOnNhd ℂ f s) (d : ℕ)
    (h : ∀ a b (k : ℕ), k < d → coeff k (taylorSeries 0 (fun t => f t a b)) = 0) :
    AnalyticOnNhd ℂ (strip d f) s := by
  intro z hz
  rcases ne_or_eq z 0 with hz' | rfl
  · exact (((analyticAt_id.pow d).inv (pow_ne_zero _ hz')).smul (hf z hz)).congr
      ((eventually_ne_nhds hz').mono fun _ hw => (strip_ne hw _ _).symm)
  refine analyticAt_l2.mpr fun a b => ?_
  have ha := analyticAt_l2.mp (hf _ hz) a b
  obtain ⟨g, hag, he⟩ := (natCast_le_analyticOrderAt ha).mp
    ((natCast_le_analyticOrderAt_iff_coeff_taylorSeries ha d).mpr (h a b))
  simp only [sub_zero, smul_eq_mul] at he
  refine hag.congr ?_
  filter_upwards [he] with w hw
  rcases ne_or_eq w 0 with hw' | rfl
  · rw [strip_ne hw', Matrix.smul_apply, smul_eq_mul, hw, inv_mul_cancel_left₀ (pow_ne_zero _ hw')]
  · rw [strip_zero, taylorSeries_congr he,
      taylorSeries_fun_mul (show AnalyticAt ℂ (fun z : ℂ => z ^ d) 0 from analyticAt_id.pow d) hag,
      taylorSeries_fun_pow (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id),
      show taylorSeries 0 (fun z => z) = _ from taylorSeries_id 0, map_zero, add_zero]
    simpa [coeff_zero_eq_constantCoeff] using (coeff_X_pow_mul (taylorSeries 0 g) d 0).symm

end Strip

section Sift

/-!
## Sifting the evaluations

Mix samples at points `w zᵢ`, with an array of scalar weights.
Dividing out powers rowwise (and patching at zero), using moments.
-/

lemma coeff_taylor_scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (k : ℕ) :
    coeff k (taylorSeries 0 (fun w => f (w * c))) = c ^ k * coeff k (taylorSeries 0 f) := by
  refine coeff_taylorSeries_of_eventually_hasSum
    (a := fun k => c ^ k * coeff k (taylorSeries 0 f)) ?_ k
  have ht : Tendsto (fun w => w * c) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 0) (𝓝 (0 : ℂ)) from tendsto_id).mul_const c
  filter_upwards [ht.eventually (eventually_hasSum_taylorSeries hf)] with w h
  simpa only [sub_zero, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

/-- Mix radial samples. -/
def mix (f : ℂ → Matrix m n ℂ) (z c : ι → ℂ) (w : ℂ) : Matrix m n ℂ :=
  ∑ j, c j • f (w * z j)

lemma coeff_mix {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f 0)
    (z c : ι → ℂ) (a b) (k : ℕ) :
    coeff k (taylorSeries 0 (fun w => mix f z c w a b)) =
      (∑ j, c j * z j ^ k) * coeff k (taylorSeries 0 (fun w => f w a b)) := by
  have ha := analyticAt_l2.mp hf a b
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [taylorSeries_fun_sum, map_sum, Finset.sum_mul]
  · simp only [taylorSeries_const_mul, coeff_C_mul, coeff_taylor_scale ha, mul_assoc]
  · intro j _
    have haj : AnalyticAt ℂ (fun w => f w a b) (0 * z j) := by simpa
    exact analyticAt_const.mul (haj.comp (f := fun w => w * z j) (analyticAt_id.mul analyticAt_const))

lemma norm_rad {R : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ 1) : ‖w * z‖ ≤ R := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hz

/-- Holomorphic calibration disk, given suitable vanishing moments. -/
def sift (f : ℂ → Matrix m n ℂ) (z : ι → ℂ) (U : Matrix p ι ℂ)
    (ord : p → ℕ) (w : ℂ) : Matrix (p × m) n ℂ :=
  rows fun i => strip (ord i) (mix f z (U i)) w

variable {R : ℝ} {f : ℂ → Matrix m n ℂ}

/-- Value at zero in terms of the first non-discarded coefficient. -/
lemma sift_zero (hf : AnalyticAt ℂ f 0) (z : ι → ℂ) (U : Matrix p ι ℂ)
    (ord : p → ℕ) (i a b) :
    sift f z U ord 0 (i,a) b =
      (∑ j, U i j * z j ^ ord i) * coeff (ord i) (taylorSeries 0 (fun w => f w a b)) := by
  simp only [sift, rows_apply, strip_zero, coeff_mix hf]

variable [Fintype p]

lemma analytic_sift (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {z : ι → ℂ} (hz : ∀ j, ‖z j‖ ≤ R) {U : Matrix p ι ℂ} {ord : p → ℕ}
    (h : ∀ i (k : ℕ), k < ord i → (∑ j, U i j * z j ^ k) = 0) :
    AnalyticOnNhd ℂ (sift f z U ord) (closedBall 0 1) := by
  apply analytic_rows
  intro i
  apply analytic_strip
  · apply Finset.analyticOnNhd_fun_sum
    intro j _
    exact analyticOnNhd_const.smul
      (hf.comp (f := fun w => w * z j) (analyticOnNhd_id.mul analyticOnNhd_const)
        (fun w hw => mem_closedBall_zero_iff.mpr
         (norm_rad (hz j) (mem_closedBall_zero_iff.mp hw))))
  intro a b k hk
  rw [coeff_mix (hf 0 (mem_closedBall_self hR)), h _ _ hk, zero_mul]

variable [DecidableEq p] [DecidableEq m]

omit [Fintype n] [DecidableEq n] in
lemma sift_ne {w : ℂ} (hw : w ≠ 0) (z : ι → ℂ) (U : Matrix p ι ℂ) (ord : p → ℕ) :
    sift f z U ord w =
      (diagonal (fun i => (w ^ ord i)⁻¹) ⊗ₖ (1 : Matrix m m ℂ)) *
        ((U ⊗ₖ (1 : Matrix m m ℂ)) * rows (fun j => f (w * z j))) := by
  simp only [sift, strip_ne hw, mix]
  rw [kron_rows, diag_rows]

end Sift

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Composition
section

/-!
# Composition of polynomial matrices

Cost bounds imply that the doubled construction can be realized even when the input
polynomial matrices are singular.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Polynomial Matrix Calibration OAI.Analysis.BlockShear OAI.Combinatorics Filter
open scoped Kronecker

abbrev Raw (X : Rack) := ∀ n b, Matrix (X n b) (X n b) (Polynomial ℂ)

variable {p : Plan}

/-- Like `Pairing.Usable`, but without inverse. -/
def Affordable (w : Waist p) (X : Rack) (a : Raw X) : Prop :=
  ∃ d : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    p.Bounded (fun n b => p.t n b * w.S n * d n b) ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (a n b)

namespace Affordable

variable {w : Waist p} {X : Rack}

theorem free {a : Raw X} (h : ∀ n b, MatrixHeight.MeanPolyBound (p.μ n) 0 0 (a n b)) :
    Affordable w X a :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun n => .of_forall (h n)⟩

theorem one : Affordable w X (fun _ _ => 1) := free fun _ _ => .one

theorem mul {a a' : Raw X} (h : Affordable w X a) (h' : Affordable w X a') :
    Affordable w X (fun n b => a n b * a' n b) := by
  obtain ⟨d,c,hd,hc,he⟩ := h
  obtain ⟨d',c',hd',hc',he'⟩ := h'
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using hd.add hd',
    hc.add hc', ?_⟩
  filter_upwards [he, he'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb' using hb.mul hb'

theorem prod {J : Type*} {a : J → Raw X} (l : List J) (h : ∀ j ∈ l, Affordable w X (a j)) :
    Affordable w X (fun n b => (l.map fun j => a j n b).prod) := by
  induction l with
  | nil => exact one
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem x hj))

end Affordable

section
open MatrixHeight

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {μ : Places.Law}

theorem paid_single (i : α) (j : β) :
    MeanPolyBound μ 0 0 (single i j 1) := by
  have e : single i j (1 : Polynomial ℂ) =
      submatrix 1 (fun a => (a, j)) (fun b => (i, b)) := by
    ext a b : 2
    simp [single, Matrix.one_apply, @eq_comm _ i]
  rw [e]
  exact MeanPolyBound.one.submatrix (Prod.mk_left_injective _) (Prod.mk_right_injective _)

theorem paid_lower {d c} {A : Matrix α α (Polynomial ℂ)}
    (h : MeanPolyBound μ d c A) :
    MeanPolyBound μ d (1+c) (lower A) := by
  rw [lower_single]
  simpa using (MeanPolyBound.one.mono (Nat.zero_le _) le_rfl).add
    ((paid_single (1 : Fin 2) (0 : Fin 2)).kronecker h)

theorem paid_quarterTurn : MeanPolyBound μ 0 1 (quarterTurn α (Polynomial ℂ)) := by
  have e : !![(0 : Polynomial ℂ), -1; 1, 0] =
      single 1 0 1 - single 0 1 1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [single]
  rw [quarterTurn_kronecker, e]
  have h := (paid_single (μ := μ) (1 : Fin 2) (0 : Fin 2)).sub (paid_single 0 1)
  simpa using h.kronecker (MeanPolyBound.one (κ := α))

end

abbrev doubles (X : Rack) : Rack := Rack.prod (fun _ => Presentation.Reg.mkOf fun _ => Fin 2) X

variable {w : Waist p} {X Y : Rack}

theorem usable_quarterUnit :
    Pairing.Usable w (doubles X) (fun n b => quarterTurnUnit (X n b) (Polynomial ℂ)) :=
  ⟨fun _ _ => 0, fun _ _ => 1, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun _ => .of_forall fun _ => ⟨paid_quarterTurn, paid_quarterTurn.neg⟩⟩

namespace Affordable

theorem usable_lowerUnit {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => lowerUnit (a n b)) :=
  let ⟨d,_,hd,hc,he⟩ := h
  ⟨d, _, hd, (Plan.Cheap.const 1).add hc,
    he.mono fun _ hn => hn.mono fun _ hb => ⟨paid_lower hb, paid_lower hb.neg⟩⟩

theorem usable_shearStep {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => shearStep (a n b)) :=
  h.usable_lowerUnit.mul usable_quarterUnit

theorem usable_blockDilation {a : Raw (X.prod Y)} (h : Affordable w (X.prod Y) a) :
    Pairing.Usable w ((doubles X).prod Y) (fun n b => blockDilation (a n b)) := by
  have s := h.usable_shearStep
  exact ((s.mul s).mul s).reindex (Y := (doubles X).prod Y)
    (fun _ _ => (Equiv.prodAssoc _ _ _).symm)

end Affordable

/-! ## Conjugated execution -/

variable {N J : Type*}

/-- Intertwining along a walk. -/
theorem walk_prod {s t : J → N} {l : List J} {x y} (h : IsDirectedWalk s t l x y)
    {M} [Monoid M] (p : N → M) {a b : J → M}
    (he : ∀ j ∈ l, b j * p (s j) = p (t j) * a j) :
    (l.map b).prod * p x = p y * (l.map a).prod := by
  induction l generalizing y with
  | nil => rw [IsDirectedWalk.iff_nil.mp h]; simp
  | cons j l ih =>
    obtain ⟨rfl,g⟩ := IsDirectedWalk.iff_cons.mp h
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [ih g (fun _ hj => he _ (List.mem_cons_of_mem _ hj)), ← mul_assoc,
      he _ List.mem_cons_self, mul_assoc]

variable {m n : Type*}

/-- Covariance of an edge from a site with twist t to another with twist u. -/
def Covariant (σ : Places.Arch) (u t : Equiv.Perm n)
    (A B : Matrix (m × n) (m × n) (Polynomial ℂ)) : Prop :=
  reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t)
    (A.map (Polynomial.map σ.toAlgHom.toRingHom)) = B

variable [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

variable {σ : Places.Arch}

theorem Covariant.eval {u t : Equiv.Perm n}
    {A B : Matrix (m × n) (m × n) (Polynomial ℂ)} (h : Covariant σ u t A B) (z : ℂ) :
    B.map (Polynomial.eval z) * (1 ⊗ₖ t.pmat ℂ) =
      (1 ⊗ₖ u.pmat ℂ) * MatrixHeight.run σ z A := by
  have e : B.map (Polynomial.eval z) =
      reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t) (MatrixHeight.run σ z A) := by
    rw [← h]
    ext i j
    exact (eval₂_eq_eval_map σ.toAlgHom.toRingHom).symm
  rw [e, Equiv.reindex_pmat, ← Equiv.pmat_refl,
    ← Equiv.pmat_prodCongr, ← Equiv.pmat_prodCongr,
    Matrix.mul_assoc, Equiv.pmat_symm_mul, Matrix.mul_one]

theorem Covariant.perm (u e : Equiv.Perm n) (h : Commute u e) :
    let A : Matrix (m × n) (m × n) (Polynomial ℂ) := 1 ⊗ₖ e.pmat _
    Covariant σ u u A A := by
  dsimp only [Covariant]
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr,
    show Polynomial.map σ.toAlgHom.toRingHom =
      Polynomial.mapRingHom σ.toAlgHom.toRingHom by rfl,
    Equiv.pmat_map, Equiv.reindex_pmat]
  have c : Commute (Equiv.prodCongr (.refl m) u) (Equiv.prodCongr (.refl m) e) :=
    Equiv.ext fun x => Prod.ext rfl (DFunLike.congr_fun h x.2)
  rw [← Equiv.pmat_mul_perm, c.eq, Equiv.pmat_mul_perm, Matrix.mul_assoc,
    Equiv.pmat_mul_symm, Matrix.mul_one]

theorem run_blockDilation {s t : J → N} {l : List J} {o} (h : IsDirectedWalk s t l o o)
    (tw : N → Equiv.Perm n) (a b : J → Matrix (m × n) (m × n) (Polynomial ℂ))
    (he : ∀ j ∈ l, Covariant σ (tw (t j)) (tw (s j)) (a j) (b j)) (z : ℂ) :
    MatrixHeight.run σ z (blockDilation (l.map a).prod).val =
      (1 ⊗ₖ (tw o)⁻¹.pmat ℂ) *
       (blockDilation (l.map fun j => (b j).map (Polynomial.eval z)).prod).val *
       (1 ⊗ₖ (tw o).pmat ℂ) := by
  have eq : (l.map a).prod.map (eval₂RingHom σ.toAlgHom.toRingHom z) =
      (l.map fun j => MatrixHeight.run σ z (a j)).prod := by
    have e := map_list_prod (eval₂RingHom σ.toAlgHom.toRingHom z).mapMatrix (l.map a)
    rw [List.map_map] at e
    exact e
  have inv : (tw o)⁻¹.pmat ℂ * (tw o).pmat ℂ = 1 := Equiv.pmat_symm_mul _
  rw [MatrixHeight.run, blockDilation_map, eq, Matrix.mul_assoc,
    blockDilation_intertwine (B := (l.map fun j => MatrixHeight.run σ z (a j)).prod),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, inv, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]
  exact walk_prod h (fun x => 1 ⊗ₖ (tw x).pmat ℂ)
    (fun j hj => (he j hj).eval z)

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth
section

/-!
# Exponential growth bounds

Upper bounds on log norm in the temperature scale, for cloud-dependent
coefficient spaces (modes × registers). In contrast to uniform bounds these
are sharp as exponents but allow unspecified subexponential factors.
Compare Presentation.MatrixIso.Tight (exponent ≤ 0), MovingFlags.LogScale (germs, fixed
target) and the seed's Arith.Scale (dyadic sequences).
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
variable {E F G : ι → Type*}

def Bound (w : ThermalScale ι) [∀ i, Norm (E i)] (f : ∀ i, E i) (r : ℝ) : Prop :=
  ∀ δ : ℝ, r < δ → ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (δ / w.temp i)

def Moderate (w : ThermalScale ι) [∀ i, Norm (E i)] (f : ∀ i, E i) : Prop :=
  ∃ r : ℝ, Bound w f r

def scale (w : ThermalScale ι) (r : ℝ) [∀ i, SMul ℂ (E i)] (f : ∀ i, E i) (i : ι) : E i :=
  (Real.exp (r / w.temp i) : ℂ) • f i

variable {r s t : ℝ} {f : ∀ i, E i}

lemma tendsto_temp_zero (w : ThermalScale ι) : Tendsto w.temp w.U (𝓝 0) :=
  squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim

lemma tendsto_exp_div_temp (w : ThermalScale ι) (hr : 0 < r) :
    Tendsto (fun i => Real.exp (r / w.temp i)) w.U atTop := by
  have h : Tendsto w.temp w.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_temp_zero w, .of_forall w.temp_pos⟩
  simp only [div_eq_mul_inv]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp h |>.const_mul_atTop hr)

section
variable [∀ i, Norm (E i)]

lemma Bound.of_norm_le [∀ i, Norm (F i)] (hf : Bound w f r) {g : ∀ i, F i}
    (h : ∀ᶠ i in w.U, ‖g i‖ ≤ ‖f i‖) : Bound w g r := by
  intro δ hδ
  filter_upwards [hf δ hδ, h] with i a b using b.trans a

lemma Bound.congr (hf : Bound w f r) {g : ∀ i, E i}
    (h : ∀ᶠ i in w.U, f i = g i) : Bound w g r :=
  hf.of_norm_le (h.mono fun _ e => (congrArg _ e).ge)

lemma Bound.mono (hf : Bound w f r) (h : r ≤ s) : Bound w f s :=
  fun δ hδ => hf δ (h.trans_lt hδ)

lemma Bound.moderate (hf : Bound w f r) : Moderate w f := ⟨_, hf⟩

lemma Moderate.of_norm_le [∀ i, Norm (F i)] (hf : Moderate w f) {g : ∀ i, F i}
    (h : ∀ᶠ i in w.U, ‖g i‖ ≤ ‖f i‖) : Moderate w g :=
  (hf.choose_spec.of_norm_le h).moderate

lemma Moderate.congr (hf : Moderate w f) {g : ∀ i, E i}
    (h : ∀ᶠ i in w.U, f i = g i) : Moderate w g :=
  (hf.choose_spec.congr h).moderate

lemma bound_exp_of_tendsto {t : ι → ℝ} (ht : Tendsto t w.U (𝓝 r))
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (t i / w.temp i)) : Bound w f r := by
  intro δ hδ
  filter_upwards [h, ht.eventually (ge_mem_nhds hδ)] with i hi hi'
  exact hi.trans (Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (w.temp_pos i)).mpr hi'))

lemma bound_exp (h : ∀ᶠ i in w.U, ‖f i‖ ≤ Real.exp (r / w.temp i)) : Bound w f r :=
  bound_exp_of_tendsto tendsto_const_nhds h

lemma bound_of_const (r : ℝ) (h : ∀ᶠ i in w.U, ‖f i‖ ≤ r) : Bound w f 0 := by
  intro δ hδ
  filter_upwards [h, (tendsto_exp_div_temp w hδ).eventually (eventually_ge_atTop r)]
    with i a b using a.trans b

lemma bound_const (w : ThermalScale ι) {A : Type*} [Norm A] (c : A) :
    Bound w (fun _ ↦ c) 0 :=
  bound_of_const _ (.of_forall fun _ => le_rfl)

end

lemma Bound.of_norm_le_mul [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, Norm (F i)] [∀ i, Norm (G i)]
    {g : ∀ i, F i} {k : ∀ i, G i} (hf : Bound w f r) (hg : Bound w g s)
    (h : ∀ᶠ i in w.U, ‖k i‖ ≤ ‖f i‖ * ‖g i‖) :
    Bound w k (r + s) := by
  intro δ hδ
  obtain ⟨a, ar, ha⟩ := exists_between (show r < δ - s by linarith)
  filter_upwards [h, hf a ar, hg (δ - a) (by linarith)] with i hk hf hg
  calc
    _ ≤ _ := hk
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, add_sub_cancel]

section
variable [∀ i, SeminormedAddCommGroup (E i)] {g : ∀ i, E i}

lemma bound_zero (w : ThermalScale ι) : Bound w (fun i => (0 : E i)) r :=
  bound_exp (.of_forall fun _ => by simp [Real.exp_nonneg])

lemma moderate_zero (w : ThermalScale ι) : Moderate w (fun i => (0 : E i)) :=
  (bound_zero w (r := 0)).moderate

lemma Bound.neg (hf : Bound w f r) : Bound w (fun i => -f i) r :=
  hf.of_norm_le (.of_forall fun _ => (norm_neg _).le)

lemma Moderate.neg (hf : Moderate w f) : Moderate w (fun i => -f i) :=
  hf.choose_spec.neg.moderate

lemma Bound.add (hf : Bound w f r) (hg : Bound w g r) :
    Bound w (fun i => f i + g i) r := by
  intro δ hδ
  obtain ⟨a, ar, ha⟩ := exists_between hδ
  filter_upwards [hf a ar, hg a ar,
    (tendsto_exp_div_temp w (sub_pos.mpr ha)).eventually (eventually_ge_atTop 2)]
    with i hf hg h
  refine (norm_add_le _ _).trans ((add_le_add hf hg).trans ?_)
  rw [← two_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← add_div, sub_add_cancel]

lemma Bound.sub (hf : Bound w f r) (hg : Bound w g r) :
    Bound w (fun i => f i - g i) r := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Moderate.add (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i + g i) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ((ha.mono (le_max_left a b)).add (hb.mono (le_max_right _ _))).moderate

lemma Moderate.sub (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i - g i) := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma bound_sum {J : Type*} (S : Finset J) (g : J → ∀ i, E i)
    (h : ∀ j ∈ S, Bound w (g j) r) : Bound w (fun i => ∑ j ∈ S, g j i) r := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact bound_zero w
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end

section
variable [∀ i, NonUnitalSeminormedRing (E i)] {g : ∀ i, E i}

lemma Bound.mul (hf : Bound w f r) (hg : Bound w g s) :
    Bound w (fun i => f i * g i) (r + s) :=
  hf.of_norm_le_mul hg (.of_forall fun _ => norm_mul_le _ _)

lemma Moderate.mul (hf : Moderate w f) (hg : Moderate w g) :
    Moderate w (fun i => f i * g i) :=
  (hf.choose_spec.mul hg.choose_spec).moderate

end
section
variable {K : Type*} [NormedField K] [∀ i, SeminormedAddCommGroup (E i)]
  [∀ i, NormedSpace K (E i)] {c : ι → K}

lemma Bound.smul (hc : Bound w c r) (hf : Bound w f s) :
    Bound w (fun i => c i • f i) (r + s) :=
  hc.of_norm_le_mul hf (.of_forall fun _ => norm_smul_le _ _)

lemma Moderate.smul (hc : Moderate w c) (hf : Moderate w f) :
    Moderate w (fun i => c i • f i) :=
  (hc.choose_spec.smul hf.choose_spec).moderate

end

section

lemma bound_rate (w : ThermalScale ι) (r : ℝ) :
    Bound w (fun i => (Real.exp (r / w.temp i) : ℂ)) r :=
  bound_exp (.of_forall fun _ => by simp [-Complex.ofReal_exp])

variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

lemma Bound.scale (hf : Bound w f s) (r : ℝ) : Bound w (scale w r f) (r + s) :=
  (bound_rate w r).smul hf

lemma Moderate.scale (hf : Moderate w f) (r : ℝ) : Moderate w (scale w r f) :=
  (hf.choose_spec.scale r).moderate

variable (w f r s)

@[simp] lemma scale_zero : scale w 0 f = f := by ext; simp [scale]

lemma scale_scale : scale w r (scale w s f) = scale w (r+s) f := by
  ext; rw [scale, scale, scale, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div]
end

section
variable {M N P Q : ι → Type*} [∀ i, Fintype (M i)] [∀ i, Fintype (N i)]
    [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (N i)]
    {a : ∀ i, Matrix (M i) (N i) ℂ}

lemma bound_one (w : ThermalScale ι) :
    Bound w (fun i => (1 : Matrix (N i) (N i) ℂ)) 0 :=
  bound_of_const 1 (.of_forall fun _ => l2_opNorm_one_le)

lemma moderate_one (w : ThermalScale ι) :
    Moderate w (fun i => (1 : Matrix (N i) (N i) ℂ)) :=
  (bound_one w).moderate

lemma Bound.mmul [∀ i, DecidableEq (P i)] {b : ∀ i, Matrix (N i) (P i) ℂ}
    (ha : Bound w a r) (hb : Bound w b s) :
    Bound w (fun i => a i * b i) (r + s) :=
  ha.of_norm_le_mul hb (.of_forall fun _ => l2_opNorm_mul _ _)

lemma Moderate.mmul [∀ i, DecidableEq (P i)] {b : ∀ i, Matrix (N i) (P i) ℂ}
    (ha : Moderate w a) (hb : Moderate w b) :
    Moderate w (fun i => a i * b i) :=
  (ha.choose_spec.mmul hb.choose_spec).moderate

lemma Bound.kronecker [∀ i, DecidableEq (Q i)] {b : ∀ i, Matrix (P i) (Q i) ℂ}
    (ha : Bound w a r) (hb : Bound w b s) :
    Bound w (fun i => a i ⊗ₖ b i) (r + s) :=
  ha.of_norm_le_mul hb (.of_forall fun _ => l2_opNorm_kronecker_le _ _)

lemma Moderate.kronecker [∀ i, DecidableEq (Q i)] {b : ∀ i, Matrix (P i) (Q i) ℂ}
    (ha : Moderate w a) (hb : Moderate w b) :
    Moderate w (fun i => a i ⊗ₖ b i) :=
  (ha.choose_spec.kronecker hb.choose_spec).moderate

lemma bound_pmat (w : ThermalScale ι) (e : ∀ i, N i ≃ M i) [∀ i, DecidableEq (M i)] :
    Bound w (fun i => (e i).pmat ℂ) 0 :=
  bound_of_const 1 (.of_forall fun _ => Equiv.norm_pmat_le _)

end

lemma bound_zero_iff_tight {X Y : Frame ι} (m : Mats Y X) :
    Bound w m 0 ↔ MatrixIso.Tight w.U w.temp m := Iff.rfl

section
variable [∀ i, Norm (E i)] {S : ι → Type*} {f : ∀ i, S i → E i}

/-- Uniform eventual bound from testing all sequences of arguments. -/
lemma bound_uniform [∀ i, Nonempty (S i)]
    (h : ∀ z : ∀ i, S i, Bound w (fun i => f i (z i)) r) {δ : ℝ} (hδ : r < δ) :
    ∀ᶠ i in w.U, ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i) := by
  have : ∀ i, ∃ z : S i, ‖f i z‖ ≤ Real.exp (δ / w.temp i) →
      ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i) := by
    intro i
    by_cases h' : ∀ z, ‖f i z‖ ≤ Real.exp (δ / w.temp i)
    · exact ⟨Classical.ofNonempty, fun _ => h'⟩
    push Not at h'
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, fun e => (hz.not_ge e).elim⟩
  choose z hz using this
  filter_upwards [h z δ hδ] with i hi using hz i hi

end

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps
section

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w → Type u}

variable [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]

/-- Facilities for painting states. We name `cold` (a family of reference
states) to state the rule for painting one color everywhere. -/
structure RowMaps (cold : ∀ A, X A) where
  paint {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : J → X A) : X ((GateSystem.pair M A))
  dist_paint_sq {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x y : J → X A) :
    Tendsto (fun i => 𝔼 k, dist (x (p i k)) (y (p i k)) ^ 2)
      w.U (𝓝 (dist (paint p x) (paint p y) ^ 2))
  paint_const {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : X A) :
    paint p (fun _ => x) = (Wiring.pack (cold M) x)
  paint_comp {M A : ThermalReg w} {J K : Type} [Finite J] [Finite K]
    (p : ∀ i, M i → J) (f : J → K) (x : K → X A) :
    paint p (fun j => x (f j)) = paint (M := M) (fun i k => f (p i k)) x
  paint_pack {M A B : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : J → X A) (y : X B) :
    paint p (fun j => (Wiring.pack (x j) y)) = run assocG ((Wiring.pack (paint p x) y))
  paint_paint {M N A : ThermalReg w} {J K : Type} [Finite J] [Finite K]
    (p : ∀ i, M i → J) (q : ∀ i, N i → K) (x : J → K → X A) :
    paint p (fun j => paint q (x j)) =
      run assocG (paint (M := (GateSystem.pair M N)) (fun i k => (p i k.1, q i k.2)) (fun j => x j.1 j.2))
  run_perm_paint {M N A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (e : ∀ i, M i ≃ N i) (x : J → X A) :
    run ((GateSystem.par ((MatrixIso.perm e : (GateSystem.Gate M N))) idG)) (paint p x) =
      paint (M := N) (fun i k => p i ((e i).symm k)) x
  run_block_paint {M A B : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (f : J → ((GateSystem.Gate A B))) (g : (GateSystem.Gate (GateSystem.pair M A) (GateSystem.pair M B)))
    (hg : ∀ᶠ i in w.U, g.mat i = rowBlockDiagonal (fun k => (f (p i k)).mat i))
    (x : J → X A) :
    run g (paint p x) = paint p (fun j => run (f j) (x j))
  dist_dial_paint_sq {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (s : J → ℝ) (g : (GateSystem.Gate M M))
    (hg : ∀ᶠ i in w.U,
      g.mat i = MatrixIso.expDiag w.temp M (fun i k => s (p i k)) i)
    (x : J → X A) :
    Tendsto (fun i => 𝔼 k, s (p i k) ^ 2)
      w.U (𝓝 (dist (paint p x) (run ((GateSystem.par g idG)) (paint p x)) ^ 2))
  paint_wCenter {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (u : J → C(Circle, X A)) (v : C(Circle, X ((GateSystem.pair M A))))
    (hv : ∀ z, paint p (fun j => u j z) = v z) :
    paint p (fun j => wCenter (u j)) = wCenter v

namespace RowMaps

variable {cold : ∀ A, X A} (P : RowMaps cold)
variable {M N A B : ThermalReg w} {J K : Type} [Finite J] [Finite K]

theorem dist_paint_sq_cmp (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A) :
    Tendsto (fun i => 𝔼 k, dist (x (p i k)) (y (q i k)) ^ 2)
      w.U (𝓝 (dist (P.paint p x) (P.paint q y) ^ 2)) := by
  let pq (i) (k : M i) := (p i k, q i k)
  simpa only [P.paint_comp pq Prod.fst x, P.paint_comp pq Prod.snd y] using
    P.dist_paint_sq pq (fun j => x j.1) (fun j => y j.2)

theorem dist_paint_le_of_eventually (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A)
    {r : ℝ} (h : ∀ᶠ i in w.U, ∀ k, dist (x (p i k)) (y (q i k)) ≤ r) :
    dist (P.paint p x) (P.paint q y) ≤ r := by
  obtain ⟨i, hi⟩ := h.exists
  have hr : 0 ≤ r := dist_nonneg.trans (hi (Classical.arbitrary _))
  apply le_of_sq_le_sq _ hr
  refine le_of_tendsto (P.dist_paint_sq_cmp p x q y) ?_
  filter_upwards [h] with i hi
  exact Finset.expect_le Finset.univ_nonempty fun k _ =>
    pow_le_pow_left₀ dist_nonneg (hi k) _

theorem paint_congr (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A)
    (h : ∀ᶠ i in w.U, ∀ k, x (p i k) = y (q i k)) :
    P.paint p x = P.paint q y :=
  dist_le_zero.mp (P.dist_paint_le_of_eventually p x q y
    (h.mono fun _ hi k => dist_le_zero.mpr (hi k)))

theorem dist_paint_le (p : ∀ i, M i → J) (x y : J → X A)
    {r : ℝ} (h : ∀ j, dist (x j) (y j) ≤ r) :
    dist (P.paint p x) (P.paint p y) ≤ r :=
  P.dist_paint_le_of_eventually p x p y (.of_forall fun _ _ => h _)

theorem lipschitz_paint {J : Type} [Fintype J] (p : ∀ i, M i → J) :
    LipschitzWith 1 (P.paint (A := A) p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact P.dist_paint_le p x y (dist_le_pi_dist x y)

theorem continuous_paint (p : ∀ i, M i → J) :
    Continuous (P.paint (A := A) p) := by
  let := Fintype.ofFinite J
  exact (P.lipschitz_paint p).continuous

theorem run_paint (p : ∀ i, M i → J) (f : (GateSystem.Gate A B)) (x : J → X A) :
    run ((GateSystem.par idG f)) (P.paint p x) = P.paint p (fun j => run f (x j)) :=
  P.run_block_paint p (fun _ => f) _
    (.of_forall fun i => (rowBlockDiagonal_const (f.mat i)).symm) x

/-- Transpose rows and columns in iterated painting. -/
theorem run_swap_paint (p : ∀ i, M i → J) (q : ∀ i, N i → K)
    (x : J → K → X A) :
    run ((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))) (P.paint p (fun j => P.paint q (x j))) =
      P.paint q (fun k => P.paint p (fun j => x j k)) := by
  let pq (i) (j : ((GateSystem.pair M N)) i) := (p i j.1, q i j.2)
  let e (i) : ((GateSystem.pair M N)) i ≃ ((GateSystem.pair N M)) i := .prodComm ..
  rw [P.paint_paint, run_seq, run_inv, run_seq, P.paint_paint q p (fun k j => x j k)]
  apply congrArg (run assocG)
  refine (P.run_perm_paint pq e (fun j => x j.1 j.2)).trans ?_
  exact P.paint_congr _ _ _ _ (.of_forall fun _ _ => rfl)

/-- Apply the row map pointwise to a family of loops. -/
def loop (p : ∀ i, M i → J)
    (u : J → C(Circle, X A)) : C(Circle, X ((GateSystem.pair M A))) :=
  ⟨fun z => P.paint p (fun j => u j z),
   (P.continuous_paint p).comp (continuous_pi fun j => (u j).continuous)⟩

theorem wCenter_loop (p : ∀ i, M i → J)
    (u : J → C(Circle, X A)) :
    wCenter (P.loop p u) = P.paint p (fun j => wCenter (u j)) :=
  (P.paint_wCenter p u _ (fun _ => rfl)).symm

end RowMaps

/-- Two-row mode register. -/
abbrev double (w : ThermalScale ι) : ThermalReg w := .const _ (Fin 2)

namespace RowMaps

variable {cold : ∀ A, X A} (P : RowMaps cold)
variable {M A B : ThermalReg w} {J : Type} [Finite J]

/-- Place one state below the other on an equal pair of row slots. -/
def paste (x y : X A) : X ((GateSystem.pair (double w) A)) :=
  P.paint (M := double w) (J := Fin 2) (fun _ k => k) ![x, y]

theorem paste_self (x : X A) :
    P.paste x x = (Wiring.pack (cold (double w)) x) := by
  rw [paste, show ![x, x] = fun _ => x from funext fun i => by fin_cases i <;> rfl]
  exact P.paint_const ..

theorem dist_paste_sq (x y x' y' : X A) :
    dist (P.paste x y) (P.paste x' y') ^ 2 = (dist x x' ^ 2 + dist y y' ^ 2) / 2 := by
  unfold paste
  refine tendsto_nhds_unique (P.dist_paint_sq _ _ _) ?_
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  change _ = 𝔼 k : Fin 2, _
  simp [Finset.expect, Fin.sum_univ_two, NNRat.smul_def]
  ring

theorem paint_two (x : Fin 2 → X A) :
    P.paint (M := double w) (J := Fin 2) (fun _ k => k) x =
      P.paste (x 0) (x 1) := by
  rw [paste]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem dist_paste_le (x y x' y' : X A) :
    dist (P.paste x y) (P.paste x' y') ≤ max (dist x x') (dist y y') := by
  refine P.dist_paint_le _ _ _ (fun j => ?_)
  fin_cases j
  · exact le_max_left ..
  · exact le_max_right ..

theorem lipschitz_paste :
    LipschitzWith 1 (Function.uncurry (P.paste (A := A))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact P.dist_paste_le ..

theorem wMap_paste : WMap₂ (P.paste (A := A)) where
  continuous := P.lipschitz_paste.continuous
  map u v w' h := by
    let uv := ![u, v]
    refine (P.paint_two (fun i => wCenter (uv i))).symm.trans
      (P.paint_wCenter _ uv _ fun z => ?_)
    rw [P.paint_two]
    exact h z

theorem paste_pack (x y : X A) (z : X B) :
    P.paste ((Wiring.pack x z)) ((Wiring.pack y z)) = run assocG ((Wiring.pack (P.paste x y) z)) :=
  (P.paint_two (fun i => (Wiring.pack (![x, y] i) z))).symm.trans (P.paint_pack _ ![x, y] z)

theorem run_paste (x y : X A) (f : (GateSystem.Gate A B)) :
    run ((GateSystem.par idG f)) (P.paste x y) = P.paste (run f x) (run f y) :=
  (P.run_paint ..).trans (P.paint_two _)

theorem run_swap_paste_paint (p : ∀ i, M i → J) (x y : J → X A) :
    run ((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))) (P.paste (P.paint p x) (P.paint p y)) =
      P.paint p (fun j => P.paste (x j) (y j)) := by
  refine (congrArg (run _) (P.paint_two (fun k => P.paint p (![x, y] k))).symm).trans ?_
  rw [P.run_swap_paint]
  exact congrArg (P.paint p) (funext fun _ => P.paint_two _)

theorem run_swap_paste (x₀ x₁ y₀ y₁ : X A) :
    run ((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))) (P.paste (P.paste x₀ x₁) (P.paste y₀ y₁)) =
      P.paste (P.paste x₀ y₀) (P.paste x₁ y₁) :=
  (P.run_swap_paste_paint ..).trans (P.paint_two _)

theorem run_rev_paste (x y : X A) :
    run ((GateSystem.par (MatrixIso.perm (fun _ => (Equiv.swap 0 1 : Equiv.Perm (Fin 2)))) idG))
      (P.paste x y) = P.paste y x :=
  (P.run_perm_paint ..).trans
    (P.paint_congr _ _ _ _ (.of_forall fun _ (k : Fin 2) => by fin_cases k <;> simp))

theorem run_block_paste (x y : X A) (f g : (GateSystem.Gate A B))
    (d : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) B)))
    (hd : ∀ᶠ i in w.U, d.mat i = rowBlockDiagonal ![f.mat i, g.mat i]) :
    run d (P.paste x y) = P.paste (run f x) (run g y) := by
  refine (P.run_block_paint _ ![f, g] d ?_ _).trans (P.paint_two _)
  filter_upwards [hd] with i hi
  refine hi.trans (congrArg rowBlockDiagonal (funext fun (k : Fin 2) => ?_))
  fin_cases k <;> rfl

/-- Compatibility with a tail bound. Diagonal boosts price mode changes;
this estimate is instead for a mode shear connecting *distinct* states.
With scalar shear coefficient `exp (-t/λ)`, the symmetric tail fee at
strike `t ≥ 0` governs displacement. -/
structure Tailed (fee : ∀ {A}, X A → X A → ℝ → ℝ) : Prop where
  shear {A : ThermalReg w} (x y : X A) {t : ℝ} (ht : 0 ≤ t)
    (g : (GateSystem.Gate (double w) (double w)))
    (hg : ∀ᶠ i in w.U, g.mat i = !![1, 0; (Real.exp (-t / w.temp i) : ℂ), 1]) :
    dist (P.paste x y) (run ((GateSystem.par g idG)) (P.paste x y)) ≤ 2 * fee x y t

end RowMaps
end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
section

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

/-- Scalar disk automorphism (or constant), routing to the unit circle. -/
def sandwich (z : ℂ) : ℂ → ℂ :=
  if ‖z‖ < 1 then discSwap z else fun _ => z

lemma sandwich_zero (z : ℂ) : sandwich z 0 = z := by unfold sandwich; split <;> simp

lemma sandwich_analytic (z : ℂ) : AnalyticOnNhd ℂ (sandwich z) (closedBall 0 1) := by
  unfold sandwich
  split
  next h => exact discSwap.analytic (mem_ball_zero_iff.mpr h)
  · exact analyticOnNhd_const

lemma sandwich_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖sandwich z w‖ ≤ 1 := by
  unfold sandwich
  split
  next h =>
    rw [← mem_closedBall_zero_iff] at hw ⊢
    exact discSwap.maps_closedBall (mem_ball_zero_iff.mpr h) hw
  · exact hz

lemma sandwich_norm {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) : ‖sandwich z w‖ = 1 := by
  unfold sandwich
  split
  next h =>
    rw [← mem_sphere_zero_iff_norm] at hw ⊢
    exact discSwap.maps_sphere (mem_ball_zero_iff.mpr h) hw
  next h => exact hz.antisymm (not_lt.mp h)

abbrev ModeRow (Z : Type) (D : ℕ) := Matrix Z (Fin D × Z) ℂ
abbrev ModeMat (Z : Type) (D : ℕ) := Matrix (Fin D × Z) (Fin D × Z) ℂ

/-- Subspace of allowed individual blocks.
`band` (unrelated to digit bands) is used to control leakage at anchors.
Examples: `⊤` or a span of permutations. -/
abbrev Band (Z : Type) := Submodule ℂ (Matrix Z Z ℂ)

section Blocks
variable {Z m n : Type}

def InRow (B : Band Z) (A : Matrix Z (m × Z) ℂ) : Prop :=
  ∀ j : m, A.submatrix id (Prod.mk j) ∈ B

def InBand (B : Band Z) (A : Matrix (m × Z) (n × Z) ℂ) : Prop :=
  ∀ (i : m) (j : n), A.submatrix (Prod.mk i) (Prod.mk j) ∈ B

variable {B : Band Z} {A A' : Matrix Z (m × Z) ℂ}

lemma InRow.sub (h : InRow B A) (h' : InRow B A') : InRow B (A - A') :=
  fun j => B.sub_mem (h j) (h' j)

lemma InRow.smul (h : InRow B A) (c : ℂ) : InRow B (c • A) :=
  fun j => B.smul_mem _ (h j)

lemma inBand_rows {A : m → Matrix Z (n × Z) ℂ} (h : ∀ i, InRow B (A i)) :
    InBand B (rows A) := fun i j => h i j

lemma InBand.sub {A A' : Matrix (m × Z) (n × Z) ℂ}
    (h : InBand B A) (h' : InBand B A') : InBand B (A - A') :=
  fun i j => B.sub_mem (h i j) (h' i j)

lemma InBand.smul {A : Matrix (m × Z) (n × Z) ℂ}
    (h : InBand B A) (c : ℂ) : InBand B (c • A) :=
  fun i j => B.smul_mem _ (h i j)

variable [DecidableEq Z]

/-- Scalar mode row, tensored with identity. -/
def ribbon (Z : Type) [DecidableEq Z] (c : m → ℂ) : Matrix Z (m × Z) ℂ :=
  Matrix.of fun a b => c b.1 * (1 : Matrix Z Z ℂ) a b.2

lemma ribbon_submatrix (c : m → ℂ) (j : m) :
    (ribbon Z c).submatrix id (Prod.mk j) = c j • (1 : Matrix Z Z ℂ) := rfl

lemma inRow_ribbon (h : 1 ∈ B) (c : m → ℂ) : InRow B (ribbon Z c) :=
  fun j => B.smul_mem (c j) h

lemma rows_ribbon (c : n → m → ℂ) :
    rows (fun i => ribbon Z (c i)) = Matrix.of c ⊗ₖ 1 := rfl

lemma smul_ribbon (c : m → ℂ) (r : ℂ) :
    r • ribbon Z c = ribbon Z (fun j => r * c j) := by
  ext
  simp [ribbon, mul_assoc]

lemma norm_ribbon [Fintype Z] [Fintype m] [DecidableEq m]
    {C : ℝ} (hC : 0 ≤ C) {c : m → ℂ} (hc : ∀ j, ‖c j‖ ≤ C) :
    ‖ribbon Z c‖ ≤ Real.sqrt (Fintype.card m) * C := by
  rw [← l2_opNorm_conjTranspose]
  change ‖rows (fun j => (c j • (1 : Matrix Z Z ℂ))ᴴ)‖ ≤ _
  refine norm_rows hC fun j => ?_
  rw [l2_opNorm_conjTranspose, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) l2_opNorm_one_le).trans (hc j)

end Blocks

variable {ι : Type} {w : ThermalScale ι}

/-- Register indexing the simultaneous samples. -/
abbrev mode (w : ThermalScale ι) (D : ι → ℕ) [∀ i, NeZero (D i)] : ThermalReg w :=
  ThermalReg.mkOf w (fun i => Fin (D i))

/-- Boundary data specification for a return disk (not just harmonic measures). -/
structure Mask (V : ThermalReg w) where
  /-- Good open portion of the circle on which the boundary is controlled. -/
  good : Set Circle
  /-- Label transform at good boundary points. -/
  perm : Circle → ∀ i, Equiv.Perm (V i)
  /-- Locally constant on good. -/
  locally_eq : ∀ p ∈ good, ∀ᶠ q in 𝓝 p, q ∈ good ∧ perm q = perm p
  finite : (perm '' good).Finite

lemma Mask.isOpen_good {V : ThermalReg w} (m : Mask V) : IsOpen m.good :=
  isOpen_iff_mem_nhds.mpr fun p hp => (m.locally_eq p hp).mono fun _ h => h.1

section Disk
variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : ℕ}

/-- Analytic row with operator norm at most one on the unit disk. -/
structure Calm (g : ℂ → ModeRow Z d) : Prop where
  analytic : AnalyticOnNhd ℂ g (closedBall 0 1)
  norm_le : ∀ z, ‖z‖ ≤ 1 → ‖g z‖ ≤ 1
end Disk

/-- Return witness `h` through a sample on the outer ring
(`false` = X-source g, `true` = Y-target F), at one cloud index. -/
structure Return {V : ThermalReg w} {d : ℕ} (i : ι) (B : Band (V i)) (H : ℝ)
    (g F : ℂ → ModeRow (V i) d)
    (side : Bool) (z : ℂ) (m : Mask V) (h : ℂ → ModeRow (V i) d) : Prop where
  calm : Calm h
  /-- At X we are allowed a scalar-row correction. -/
  source : side = false → ∃ c : Fin d → ℂ, (∀ j, ‖c j‖ ≤ 1) ∧
    h 0 = g z + ribbon (V i) c
  /-- At Y we are allowed a contraction. -/
  target : side = true → ∃ a : ℂ, ‖a‖ ≤ 1 ∧ F z = a • h 0
  band : ∀ t : Circle, InRow B (h t)
  /-- On the good portion the row lands back in the inner X disk. -/
  good : ∀ t ∈ m.good, ∃ (u : ℂ) (c : Fin d → ℂ), ‖u‖ ≤ exp (-H) ∧
    (∀ j, ‖c j‖ ≤ 1) ∧ h t = (m.perm t i).pmat ℂ * (g u + ribbon (V i) c)

/-- One cloud index. -/
structure Sheet (V : ThermalReg w) (i : ι) (d : ℕ) (B : Band (V i)) (η H : ℝ)
    (menu : Bool → Finset (Mask V)) (target : ModeMat (V i) d)
    (g F : ℂ → ModeRow (V i) d) : Prop where
  source_calm : Calm g
  target_calm : Calm F
  band : ∀ z, ‖z‖ ≤ 1 → InRow B (g z)
  returns : ∀ side z, ‖z‖ = 1 → ∃ m ∈ menu side, ∃ h, Return i B H g F side z m h
  target_jet : ∃ c : Fin d → ℂ, (∀ j, ‖c j‖ ≤ exp (10000 * η / w.temp i)) ∧
    target = (diagonal c ⊗ₖ 1) * jet d F

/-- Analytic input. A *single finite menu* suffices for every point of
each outer ring at almost every index. State/metric tests are separate. -/
structure AnalyticData (V : ThermalReg w) (D : ι → ℕ) (band : ∀ i, Band (V i)) (η H : ℝ)
    (menu : Bool → Finset (Mask V)) (target : ∀ i, ModeMat (V i) (D i)) where
  /-- X-source. In the meromorphic model, essentially the regular part. -/
  g : ∀ i, ℂ → ModeRow (V i) (D i)
  /-- Y-target giving jet. -/
  F : ∀ i, ℂ → ModeRow (V i) (D i)
  spec : ∀ᶠ i in w.U, Sheet V i (D i) (band i) η H menu (target i) (g i) (F i)

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Modes
section

/-!
# Leakage mode count
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Circuit Presentation Filter Matrix
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

/-- Signal-scale nominal mode range. -/
def Tuned (w : ThermalScale ι) (D : ι → ℕ) (η H : ℝ) : Prop :=
  0 < η ∧ 0 < H ∧ ∀ᶠ i in w.U,
    η ≤ w.temp i * (D i : ℝ) * H ∧ w.temp i * (D i : ℝ) * H ≤ 4*η

namespace Tuned
variable {D : ι → ℕ} {η H : ℝ}

theorem tendsto (h : Tuned w D η H) :
    Tendsto (fun i => (D i : ℝ)) w.U atTop := by
  rw [tendsto_atTop]
  intro b
  have e : Tendsto (fun i => w.temp i * b * H) w.U (𝓝 0) := by
    simpa using ((tendsto_temp_zero w).mul_const b).mul_const H
  filter_upwards [h.2.2, e.eventually (ge_mem_nhds h.1)] with i hi hb
  exact (le_of_mul_le_mul_left · (w.temp_pos i))
    (le_of_mul_le_mul_right (hb.trans hi.1) h.2.1)

/-- Mode overhead is subexponential. -/
theorem bound (h : Tuned w D η H) :
    Bound w (fun i => (D i : ℝ)) 0 := by
  intro δ hδ
  have hp := h.2.1
  have e : Tendsto (fun i => 4*η*w.temp i) w.U (𝓝 0) := by
    simpa using (tendsto_temp_zero w).const_mul (4*η)
  filter_upwards [h.2.2, e.eventually (ge_mem_nhds
    (show 0 < H * δ^2 / 2 by positivity))] with i hi h'
  have t := w.temp_pos i
  rw [Real.norm_natCast]
  calc
    _ ≤ 4*η / (H*w.temp i) := by
      rw [le_div_iff₀ (by positivity)]
      simpa only [mul_comm, mul_assoc, mul_left_comm] using hi.2
    _ ≤ (δ/w.temp i)^2/2 := by field_simp; linarith only [h']
    _ ≤ _ := by simpa using Real.pow_div_factorial_le_exp (δ/w.temp i) (by positivity) 2

theorem bound_sqrt (h : Tuned w D η H) :
    Bound w (fun i => Real.sqrt (D i)) 0 := by
  refine h.bound.of_norm_le ?_
  filter_upwards [h.tendsto.eventually (eventually_ge_atTop 1)] with i hi
  rw [Real.norm_eq_abs, Real.norm_natCast, abs_of_nonneg (by positivity)]
  exact Real.sqrt_le_left (by positivity) |>.mpr (by nlinarith)

theorem tendsto_log (h : Tuned w D η H) :
    Tendsto (fun i => w.temp i * Real.log (D i)) w.U (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨b,hb,hb'⟩ := exists_between hδ
  filter_upwards [h.bound b hb,
    h.tendsto.eventually (eventually_ge_atTop 1)] with i hi hd
  rw [Real.norm_natCast] at hi
  rw [dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (w.temp_pos i).le (Real.log_nonneg hd)), mul_comm]
  exact lt_of_le_of_lt ((le_div_iff₀ (w.temp_pos i)).mp (by
    rw [Real.log_le_iff_le_exp (by linarith)]
    exact hi)) hb'

/-- Choose how many rows to protect in a shrink step.
The cost of amplifying these rows is suppressed by the square root
of their fraction; higher rows are covered by Schwarz amplification
at radius `exp (-H)`. -/
theorem exists_low [∀ i, NeZero (D i)] (h : Tuned w D η H)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ < η) :
    ∃ j : ∀ i, Fin (D i),
      Tendsto (fun i => ((j i).val : ℝ) / D i) w.U (𝓝 (δ / η)) ∧
      ∀ᶠ i in w.U, δ / w.temp i ≤ ((j i).val : ℝ) * H := by
  have hη := h.1
  have Dpos (i) : (0:ℝ) < D i := Nat.cast_pos.mpr (NeZero.pos _)
  let f i := ⌈(D i : ℝ) * (δ/η)⌉₊
  have hlo (i) : (D i : ℝ) * (δ/η) ≤ f i := Nat.le_ceil _
  have hhi (i) : (f i : ℝ) ≤ D i * (δ/η) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlim : Tendsto (fun i => (f i : ℝ) / D i) w.U (𝓝 (δ/η)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun i => δ/η + (D i : ℝ)⁻¹) tendsto_const_nhds ?_ ?_ ?_
    · simpa using h.tendsto.inv_tendsto_atTop |>.const_add (δ/η)
    · intro i
      rw [le_div_iff₀ (Dpos i), mul_comm]
      exact hlo i
    · intro i
      rw [div_le_iff₀ (Dpos i), add_mul, inv_mul_cancel₀ (Dpos i).ne', mul_comm]
      exact hhi i
  let j (i : ι) : Fin (D i) := if h : f i < D i then ⟨f i,h⟩ else 0
  have hj : ∀ᶠ i in w.U, (j i).val = f i := by
    filter_upwards [hlim.eventually (gt_mem_nhds ((div_lt_one hη).mpr hd))] with i hi
    have : f i < D i := by exact_mod_cast (div_lt_one (Dpos i)).mp hi
    simp [j,this]
  refine ⟨j,hlim.congr' (hj.mono fun i e => by simp only [e]), ?_⟩
  have hp := h.2.1
  filter_upwards [h.2.2,hj] with i hi e
  rw [e, div_le_iff₀ (w.temp_pos i)]
  calc
    δ = δ/η * η := by field_simp
    _ ≤ δ/η * (w.temp i * D i * H) := by gcongr; exact hi.1
    _ = D i * (δ/η) * H * w.temp i := by ring
    _ ≤ _ := by have := w.temp_pos i; gcongr; exact hlo i

end Tuned

theorem exists_tuned_dyadic (w : ThermalScale ι) {η H : ℝ}
    (hη : 0 < η) (hH : 0 < H) :
    ∃ n : ι → ℕ, Tuned w (fun i => 2 ^ n i) η H := by
  let f i := η / (w.temp i * H)
  choose n hn hn' using fun i =>
    exists_nat_pow_near (le_max_left 1 (f i)) (show (1:ℝ) < 2 by norm_num)
  have ev : ∀ᶠ i in w.U, w.temp i * H ≤ η := by
    exact ((tendsto_temp_zero w).mul_const H).eventually (ge_mem_nhds (show 0*H < η by simpa))
  refine ⟨fun i => n i + 1,hη,hH,?_⟩
  filter_upwards [ev] with i hi
  push_cast
  have t := w.temp_pos i
  have pos : 0 < w.temp i * H := by positivity
  have e : max 1 (f i) = f i := max_eq_right (by unfold f; rw [le_div_iff₀ pos, one_mul]; exact hi)
  have lo := (le_div_iff₀ pos).mp ((hn i).trans e.le)
  have hi := (div_le_iff₀ pos).mp (e.ge.trans (hn' i).le)
  constructor
  · exact hi.trans (le_of_eq (by ring))
  rw [pow_succ]
  linarith only [lo,hη]

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic
section

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
open CAT MeasureTheory Metric

/-- Submean in holomorphic gauges: boundary estimates are required
for internal sequences of boundary phases. -/
class HasHol (E : ThermalSystem w) : Prop where
  major {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) (closedBall 0 1) ∧
      AnalyticOnNhd ℂ (f i) (ball 0 1))
    (g : (ι → ℂ) → ((GateSystem.Gate A A)))
    (hg : ∀ z, (∀ i, ‖z i‖ ≤ 1) → ∀ᶠ i in w.U, (g z).mat i = f i (z i))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      dist (run (g (fun i => (z i : ℂ))) (x p)) (y p) ≤ c p) :
    dist (run (g 0) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂circleMeasure

/-- Families of square matrices for a specified register. -/
abbrev PostMat (A : ThermalReg w) := ∀ i, Matrix (A i) (A i) ℂ

/-- Matrix isomorphisms with tight operator and inverse norm bounds preserve cold states. -/
class TightFix (E : ThermalSystem w) : Prop where
  run_tight {A : ThermalReg w} (g : (GateSystem.Gate A A)) (hf : Bound w g.mat 0) (hb : Bound w g.back 0) :
    run g (E.cold A) = E.cold A

open Classical in
/-- Lower shear as a matrix isomorphism. Fallback in the nonmoderate case.
Moderate growth suffices: see `shear_mat`. -/
def shear (A : ThermalReg w) (f : PostMat A) : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)) :=
  if h : Moderate w f ∧ ∃ g : (GateSystem.Gate (GateSystem.pair (double w) A) (GateSystem.pair (double w) A)),
      ∀ i, g.mat i = OAI.Analysis.BlockShear.lower (f i) then
    Classical.choose h.2
  else
    idG

variable {E : ThermalSystem w}

namespace RowMaps

variable (P : RowMaps E.cold)

/-- Leakage from x to y (in that order!). Pass raw matrix families;
most estimates will require moderate growth hypotheses. -/
def leak {A : ThermalReg w} (x y : E A) (f : PostMat A) : ℝ :=
  dist (P.paste x y) (run (shear A f) (P.paste x y))

structure Laws : Prop where
  nonneg {A} (x y : E A) (f : PostMat A) :
    0 ≤ P.leak x y f

  lip {A} (x y x' y' : E A) (f : PostMat A) :
    P.leak x y f ≤ P.leak x' y' f + 2 * max (dist x x') (dist y y')

  chord {A} (x y x' y' : E A) (f : PostMat A) (t : unitInterval) :
    P.leak (CAT.chord x x' t) (CAT.chord y y' t) f ≤
      (1 - (t:ℝ)) * P.leak x y f + (t:ℝ) * P.leak x' y' f

  congr {A} (x y : E A) {f g : PostMat A} (h : ∀ᶠ i in w.U, f i = g i) :
    P.leak x y f = P.leak x y g

  zero {A} (x y : E A) :
    P.leak x y (fun _ => 0) = 0

  neg {A} (x y : E A) (f : PostMat A) :
    P.leak x y (fun i => -f i) = P.leak x y f

  add {A} (x y : E A) {f g : PostMat A} (hf : Moderate w f) (hg : Moderate w g) :
    P.leak x y (fun i => f i + g i) ≤ P.leak x y f + P.leak x y g

  mul {A} (x y z : E A) {g f : PostMat A} (hg : Moderate w g) (hf : Moderate w f) :
    P.leak x z (fun i => g i * f i) ≤ 2 * (P.leak x y f + P.leak y z g)

  scale {A} (x y : E A) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    P.leak x y (scale w r f) ≤ P.leak x y f + |r|

  equiv {A B} (s t : (GateSystem.Gate A B)) (x y : E A)
    {f : PostMat A} {g : PostMat B} (hf : Moderate w f) (hg : Moderate w g)
    (h : ∀ᶠ i in w.U, t.mat i * f i = g i * s.mat i) :
    P.leak (run s x) (run t y) g = P.leak x y f

  post {A} (t : (GateSystem.Gate A A)) (x y : E A)
    (ht : Moderate w t.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f

  pre {A} (s : (GateSystem.Gate A A)) (x y : E A)
    (hs : Moderate w s.mat) {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (fun i => f i * s.mat i) = P.leak (run s x) y f

  par {A B} (x y : E A) (z : E B) {f : PostMat A} (hf : Moderate w f) :
    P.leak ((Wiring.pack x z)) ((Wiring.pack y z)) (fun i => f i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) =
      P.leak x y f

  par' {A B} (z : E B) (x y : E A) {f : PostMat A} (hf : Moderate w f) :
    P.leak ((Wiring.pack z x)) ((Wiring.pack z y)) (fun i => (1 : Matrix (B i) (B i) ℂ) ⊗ₖ f i) =
      P.leak x y f

  cold [TightFix E] (A : ThermalReg w) {f : PostMat A} (hf : Bound w f 0) :
    P.leak (E.cold A) (E.cold A) f = 0

  mode [TightFix E] {A} (M : ThermalReg w) (x : E A) {f : PostMat M}
    (hf : Bound w f 0) :
    P.leak ((Wiring.pack (E.cold M) x)) ((Wiring.pack (E.cold M) x))
      (fun i => f i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) = 0

  one [TightFix E] {A} (x : E A) :
    P.leak x x (fun _ => 1) = 0

  door [TightFix E] {A} (t : (GateSystem.Gate A A)) (x y : E A)
    (ht : Moderate w t.mat) :
    P.leak x y t.mat ≤ 2 * dist (run t x) y

  unitary [TightFix E] {M A : ThermalReg w}
    (x : E ((GateSystem.pair M A))) (y : E A) (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (u i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
    P.leak x ((Wiring.pack (E.cold M) y)) f

  fee {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A} (x y : E A) {t : ℝ} (ht : 0 ≤ t) :
    P.leak x y (Leakage.scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t

  slide {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) {A} (x y x' y' : E A) {t : ℝ} (ht : 0 ≤ t)
    {d : ℝ} (hx : fee x x' t ≤ d) (hy : fee y' y t ≤ d)
    {f : PostMat A} (hf : Moderate w f) :
    P.leak x y (Leakage.scale w (-(2*t)) f) ≤ 4 * P.leak x' y' f + 12 * d

  /-- Submean. Test the majorant at limiting boundary phases;
  the matrices at boundary phases may use internal arguments. -/
  major [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      P.leak (x p) (y p) (fun i => f i (z i)) ≤ c p) :
    P.leak (wCenter x) (wCenter y) (fun i => f i 0) ≤ ∫ z, c z ∂circleMeasure

  /-- Maximum principle at any tuple of interior (or boundary) points. -/
  maximum [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : E A) {C : ℝ}
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      P.leak x y (fun i => f i (z i)) ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    P.leak x y (fun i => f i (z i)) ≤ C

  /-- Diagonal contraction on modes except for a fraction ρ of the rows,
  with gain at most exp(S/temp) there. -/
  diag [TightFix E] [HasHol E] {M A : ThermalReg w}
    (x : E ((GateSystem.pair M A))) (y : E A)
    {f : PostMat ((GateSystem.pair M A))} (hf : Moderate w f)
    (S : ℝ) (bad : ∀ i, Finset (M i)) (ρ : ℝ)
    (hs : 0 ≤ S) (hp : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ))
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp ((if j ∈ bad i then S else 0) / w.temp i)) :
    P.leak x ((Wiring.pack (E.cold M) y))
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x ((Wiring.pack (E.cold M) y)) f + 4 * S * Real.sqrt ρ

end RowMaps

class ShearLaws : Prop where
  law {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold) : P.Laws
  shearMat {ι : Type} {w : ThermalScale ι} (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f)
    (i : ι) : (shear A f).mat i = OAI.Analysis.BlockShear.lower (f i)

theorem RowMaps.law [ShearLaws] (P : RowMaps E.cold) : P.Laws := ShearLaws.law P

theorem shear_mat [ShearLaws] (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f)
    (i : ι) : (shear A f).mat i = OAI.Analysis.BlockShear.lower (f i) := ShearLaws.shearMat A hf i

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.JetBounds
section

/-!
# Norm bounds for meromorphic jets

Temperature-scale operator-norm bounds for meromorphic travel jets.
These follow from `Meromorphic.TransportEstimates`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation Filter
open scoped Matrix.Norms.L2Operator Topology
open Real (exp)

variable {ι : Type} {w : ThermalScale ι} {D : ι → ℕ} {η H : ℝ}

section
variable {E : ι → Type*} [∀ i, Norm (E i)] {f : ∀ i, E i}

/-- Absorb an arbitrary fixed overhead. -/
lemma bound_exp_with_cost (B : ℝ) (cost : ι → ℝ) {r : ℝ}
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B + cost i))
    (hc : ∀ᶠ i in w.U, w.temp i * cost i ≤ r) : Bound w f r := by
  have lim : Tendsto (fun i => w.temp i * B + r) w.U (𝓝 r) := by
    simpa using ((tendsto_temp_zero w).mul_const B).add_const r
  apply bound_exp_of_tendsto lim
  filter_upwards [h, hc] with i hi hci
  apply hi.trans (Real.exp_le_exp.mpr ?_)
  rw [le_div_iff₀ (w.temp_pos i)]
  linarith

lemma Tuned.bound_exp_pos (tune : Tuned w D η H) (B : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B + a * D i)) :
    Bound w f (a * 4 * η / H) := by
  refine bound_exp_with_cost B (fun i => a * D i) h ?_
  filter_upwards [tune.2.2] with i hi
  rw [le_div_iff₀ tune.2.1]
  linarith only [mul_le_mul_of_nonneg_left hi.2 ha]

lemma Tuned.bound_exp_neg (tune : Tuned w D η H) (B : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ i in w.U, ‖f i‖ ≤ exp (B - a * D i)) :
    Bound w f (-a * η / H) := by
  refine bound_exp_with_cost B (fun i => -(a * D i)) h ?_
  filter_upwards [tune.2.2] with i hi
  rw [le_div_iff₀ tune.2.1]
  linarith only [mul_le_mul_of_nonneg_left hi.1 ha]

end

open Curves Meromorphic

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k} {A : Cover L}
    {Z : ι → Type u} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    {J : ℝ} {p q : ∀ i, Point A (Z i)}

/-- Exponential norm bound for the exact travel matrix.
The compact-core depth J is fixed on the thermal scale, and
independent of tuning depth H. -/
lemma Tuned.trip_bound (tune : Tuned w D η H) (sheetTransport : TransportEstimates.{u}) (hA : 0 < A.deg)
    (hJ : 1 ≤ J) (hp : ∀ᶠ i in w.U, Core L J (p i).z) (hq : ∀ᶠ i in w.U, Core L J (q i).z) :
    Bound w (fun i => exactTransport (p i) (q i) (D i)) (4000 * J * η / H) := by
  obtain ⟨B, -, bd⟩ := sheetTransport.bounds hA J J hJ
  rw [show 4000*J = 1000*J*4 by ring]
  refine tune.bound_exp_pos B (by linarith) ?_
  filter_upwards [hp, hq] with i hp hq
  exact (bd _).norm_exactTransport _ _ _ hp hq

/-- Short travel: strictly negative exponent for the difference from identity. -/
lemma Tuned.short_bound (tune : Tuned w D η H) (sheetTransport : TransportEstimates.{u}) (hA : 0 < A.deg)
    (hJ : 1 ≤ J) (hp : ∀ᶠ i in w.U, Core L J (p i).z)
    (hq : ∀ᶠ i in w.U, dist (q i).z (p i).z ≤ exp (-1000*J))
    (hm : ∀ᶠ i in w.U, (p i).move (q i).z = q i) :
    Bound w (fun i => exactTransport (p i) (q i) (D i) - 1) (-J * η / H) := by
  obtain ⟨B, -, bd⟩ := sheetTransport.bounds hA J J hJ
  refine tune.bound_exp_neg B (by linarith) ?_
  filter_upwards [hp, hq, hm] with i hp hq hm
  exact (bd _).short _ _ _ hp hq hm

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound
section

/-!
# Cauchy bound on leakage

The structure `AnalyticData` contains analytic continuation data
(typically of regular and polar parts of interpolation rows) and finitely
many model returns (mask menu). Using geometric realizations of those
returns, a tail-fee bound on the *starting* state, and a common background
safe at all matrices in the band, this principle supplies small leakage
for the target matrix. No norm, spectrum or tail restriction on the
arriving state.

The estimate uses fees in both directions and measures leakage from x to y.
All quantitative hypotheses concern ONE level, no outer limit needed
for the estimate itself. For choosing parameters see `exists_errorBudget`.

-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

variable {E : ThermalSystem w} {V : ThermalReg w}

/-- Single mask geometric test: approximate a model visit on
the good set by a loop whose W-center is near the desired arrival.
Bounded radius around the starting state, and bounded exceptional measure. -/
def Mask.Success (m : Mask V) {Y : Type*} [MetricSpace Y] [WSpace Y]
    (x y : Y) (visit : Circle → Y) (B τ ω : ℝ) : Prop :=
  circleMeasure.real m.goodᶜ ≤ ω ∧
  ∃ f : C(Circle,Y), dist (wCenter f) y ≤ τ ∧
    (∀ z, dist (f z) x ≤ B) ∧
    ∀ z ∈ m.good, dist (f z) (visit z) ≤ τ

theorem Mask.Success.mono {m : Mask V} {Y : Type*} [MetricSpace Y] [WSpace Y]
    {x y : Y} {visit : Circle → Y} {B τ ω B' τ' ω' : ℝ}
    (h : m.Success x y visit B τ ω) (hb : B ≤ B') (ht : τ ≤ τ') (hw : ω ≤ ω') :
    m.Success x y visit B' τ' ω' := by
  obtain ⟨hω,f,hc,hB,hv⟩ := h
  exact ⟨hω.trans hw, f, hc.trans ht, fun z => (hB z).trans hb, fun z hz => (hv z hz).trans ht⟩

theorem Mask.Success.congr {m : Mask V} {Y : Type*} [MetricSpace Y] [WSpace Y]
    {x y : Y} {v v' : Circle → Y} {B τ ω : ℝ}
    (h : m.Success x y v B τ ω) (hv : EqOn v v' m.good) :
    m.Success x y v' B τ ω := by
  obtain ⟨hω,f,hc,hB,h⟩ := h
  exact ⟨hω, f, hc, hB, fun z hz => (hv hz) ▸ h z hz⟩

/-- Tight transfer on band operations with arbitrarily many cold modes.
Only endomorphism matrices needed. -/
def RowMaps.BandInvariant (P : RowMaps E.cold)
    (band : ∀ i, Band (V i)) (o : E V) : Prop :=
  ∀ (M : ThermalReg w) (A : PostMat ((GateSystem.pair M V))), Bound w A 0 →
    (∀ᶠ i in w.U, InBand (band i) (A i)) →
    P.leak ((Wiring.pack (E.cold M) o)) ((Wiring.pack (E.cold M) o)) A = 0

namespace RowMaps.BandInvariant

variable {band band' : ∀ i, Band (V i)} {o : E V}

theorem mono {P : RowMaps E.cold}
    (h : P.BandInvariant band o) (hb : ∀ᶠ i in w.U, band' i ≤ band i) :
    P.BandInvariant band' o := by
  intro M A ht ha
  apply h M A ht
  filter_upwards [hb, ha] with i h₁ h₂
  exact fun j k => h₁ (h₂ j k)

theorem cold [ShearLaws] [TightFix E] (P : RowMaps E.cold) (band : ∀ i, Band (V i)) :
    P.BandInvariant band (E.cold V) := by
  intro M A ht _
  rw [E.pack_cold]
  exact P.law.cold _ ht

end RowMaps.BandInvariant

/-- Assembly node for the Cauchy estimate on leaks. -/
class CauchyBound : Prop where
  /-- The span of an outerly finite list of fixing permutations is self-safe. -/
  of_span {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} [TightFix E]
    (P : RowMaps E.cold) {V : ThermalReg w} {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o
  /-- Magnitude bound on the target. -/
  bound {ι : Type} {w : ThermalScale ι} {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
    {band : ∀ i, Band (V i)} {η H : ℝ} {menu : Bool → Finset (Mask V)}
    {target : ∀ i, ModeMat (V i) (D i)}
    (blue : AnalyticData V D band η H menu target) (tune : Tuned w D η H) :
    Bound w target (10000*η)
  estimate {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} [TightFix E] [HasHol E]
    (P : RowMaps E.cold) {fee : ∀ {A}, E A → E A → ℝ → ℝ} (tail : P.Tailed fee)
    {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
    {band : ∀ i, Band (V i)} {η H : ℝ} {menu : Bool → Finset (Mask V)}
    {target : ∀ i, ModeMat (V i) (D i)}
    (blue : AnalyticData V D band η H menu target) (tune : Tuned w D η H)
    {t T B ζ τ ω : ℝ} (q : ErrorBudget η t T B ζ τ ω)
    (o x y : E V) (safe : P.BandInvariant band o)
    (short : max (fee x o t) (fee o x t) ≤ η)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (success : ∀ b, ∀ m ∈ menu b,
      m.Success x (if b then y else x) (fun z => run (MatrixIso.perm (m.perm z)) x) B τ ω) :
    P.leak ((Wiring.pack (E.cold (mode w D)) x)) ((Wiring.pack (E.cold (mode w D)) y)) target ≤ 10^6 * η

theorem RowMaps.BandInvariant.of_span [CauchyBound] [TightFix E]
    (P : RowMaps E.cold) {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o :=
  CauchyBound.of_span P p hb o fix

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end
end
