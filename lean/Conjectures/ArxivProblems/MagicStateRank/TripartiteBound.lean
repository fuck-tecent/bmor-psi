import Mathlib
import Conjectures.ArxivProblems.MagicStateRank.EuclideanPrice
import Conjectures.ArxivProblems.MagicStateRank.StabilizerCore
import Conjectures.ArxivProblems.MagicStateRank.SymplecticClifford

/-!
# Tripartite Stabilizer Spectral Price Bound

Proves that any tripartite stabilizer state `f` on `(a, b, c)` qubits placed at
the vertices `(A, B, C)` of a unit equilateral triangle in the Euclidean plane
satisfies `q(f) ≤ (a + b + c) / 2`, via strong induction on `a + b + c` using
the three local-Clifford symplectic normal forms from `SymplecticClifford`.
-/

noncomputable section

namespace MagicStateRank

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped BigOperators

/-! ## Tripartite index type, layout, and phase-space splitting -/

/-- Tripartite qubit index type for `(a, b, c)` qubits at `(A, B, C)`. -/
abbrev TriIdx (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)

/-- Site assignment for `TriIdx a b c`. -/
def triSite (A B C : Plane) {a b c : ℕ} : TriIdx a b c → Plane
  | Sum.inl _ => A
  | Sum.inr (Sum.inl _) => B
  | Sum.inr (Sum.inr _) => C

/-- Planar layout on `TriIdx a b c → ZMod 2`. -/
def triLayout (A B C : Plane) (a b c : ℕ) : Layout Plane (TriIdx a b c → ZMod 2) :=
  Layout.pi (fun i => Layout.atom (triSite A B C i) (ZMod 2))

def triA {a b c : ℕ} (x : TriIdx a b c → ZMod 2) : Fin a → ZMod 2 := fun i => x (Sum.inl i)
def triB {a b c : ℕ} (x : TriIdx a b c → ZMod 2) : Fin b → ZMod 2 := fun j => x (Sum.inr (Sum.inl j))
def triC {a b c : ℕ} (x : TriIdx a b c → ZMod 2) : Fin c → ZMod 2 := fun k => x (Sum.inr (Sum.inr k))

def mkTri {a b c : ℕ} (xA : Fin a → ZMod 2) (xB : Fin b → ZMod 2) (xC : Fin c → ZMod 2) :
    TriIdx a b c → ZMod 2
  | Sum.inl i => xA i
  | Sum.inr (Sum.inl j) => xB j
  | Sum.inr (Sum.inr k) => xC k

lemma triA_mkTri {a b c : ℕ} (xA : Fin a → ZMod 2) (xB : Fin b → ZMod 2) (xC : Fin c → ZMod 2) :
    triA (mkTri xA xB xC) = xA := rfl

lemma triB_mkTri {a b c : ℕ} (xA : Fin a → ZMod 2) (xB : Fin b → ZMod 2) (xC : Fin c → ZMod 2) :
    triB (mkTri xA xB xC) = xB := rfl

lemma triC_mkTri {a b c : ℕ} (xA : Fin a → ZMod 2) (xB : Fin b → ZMod 2) (xC : Fin c → ZMod 2) :
    triC (mkTri xA xB xC) = xC := rfl

def triVecEquiv (a b c : ℕ) :
    (TriIdx a b c → ZMod 2) ≃ (Fin a → ZMod 2) × (Fin b → ZMod 2) × (Fin c → ZMod 2) where
  toFun x := (triA x, triB x, triC x)
  invFun p := mkTri p.1 p.2.1 p.2.2
  left_inv x := by funext i; rcases i with i | (j | k) <;> rfl
  right_inv p := rfl

lemma mkTri_add {a b c : ℕ} (xA yA : Fin a → ZMod 2) (xB yB : Fin b → ZMod 2)
    (xC yC : Fin c → ZMod 2) :
    mkTri xA xB xC + mkTri yA yB yC = mkTri (xA + yA) (xB + yB) (xC + yC) := by
  funext i; rcases i with i | (j | k) <;> rfl

lemma triLayout_rel_iff (A B C : Plane) {a b c : ℕ} (s : Plane)
    (x y : TriIdx a b c → ZMod 2) :
    (triLayout A B C a b c).rel s x y ↔
      (s = A → triA x = triA y) ∧ (s = B → triB x = triB y) ∧ (s = C → triC x = triC y) := by
  simp only [triLayout, Layout.rel_pi, Layout.rel_atom]
  constructor
  · intro h
    refine ⟨fun hs => funext fun i => h (Sum.inl i) hs,
      fun hs => funext fun j => h (Sum.inr (Sum.inl j)) hs,
      fun hs => funext fun k => h (Sum.inr (Sum.inr k)) hs⟩
  · rintro ⟨hA, hB, hC⟩ i hs
    rcases i with i | (j | k)
    · exact congrFun (hA hs) i
    · exact congrFun (hB hs) j
    · exact congrFun (hC hs) k

lemma bitDot_tri {a b c : ℕ} (u v : TriIdx a b c → ZMod 2) :
    bitDot u v = bitDot (triA u) (triA v) + bitDot (triB u) (triB v) + bitDot (triC u) (triC v) := by
  simp only [bitDot, Fintype.sum_sum_type, triA, triB, triC]
  ring

def phaseA {a b c : ℕ} : PhaseSpace (TriIdx a b c) →ₗ[ZMod 2] PhaseSpace (Fin a) where
  toFun p := (triA p.1, triA p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phaseB {a b c : ℕ} : PhaseSpace (TriIdx a b c) →ₗ[ZMod 2] PhaseSpace (Fin b) where
  toFun p := (triB p.1, triB p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phaseC {a b c : ℕ} : PhaseSpace (TriIdx a b c) →ₗ[ZMod 2] PhaseSpace (Fin c) where
  toFun p := (triC p.1, triC p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mkPhase {a b c : ℕ} (pA : PhaseSpace (Fin a)) (pB : PhaseSpace (Fin b))
    (pC : PhaseSpace (Fin c)) : PhaseSpace (TriIdx a b c) :=
  (mkTri pA.1 pB.1 pC.1, mkTri pA.2 pB.2 pC.2)

lemma mkPhase_eta {a b c : ℕ} (p : PhaseSpace (TriIdx a b c)) :
    mkPhase (phaseA p) (phaseB p) (phaseC p) = p := by
  ext i <;> rcases i with i | (j | k) <;> rfl

lemma sympForm_tri {a b c : ℕ} (p q : PhaseSpace (TriIdx a b c)) :
    sympForm p q = sympForm (phaseA p) (phaseA q) + sympForm (phaseB p) (phaseB q) +
      sympForm (phaseC p) (phaseC q) := by
  change bitDot p.1 q.2 + bitDot p.2 q.1 =
    (bitDot (triA p.1) (triA q.2) + bitDot (triA p.2) (triA q.1)) +
    (bitDot (triB p.1) (triB q.2) + bitDot (triB p.2) (triB q.1)) +
    (bitDot (triC p.1) (triC q.2) + bitDot (triC p.2) (triC q.1))
  rw [bitDot_tri p.1 q.2, bitDot_tri p.2 q.1]
  ring

lemma card_triIdx (a b c : ℕ) : Fintype.card (TriIdx a b c) = a + b + c := by
  simp [TriIdx, add_assoc]

/-! ## Party-local Clifford lifting and price invariance -/

private lemma liftTri_inv_aux {a b c : ℕ}
    (KA₁ KA₂ : (Fin a → ZMod 2) → (Fin a → ZMod 2) → ℂ)
    (KB₁ KB₂ : (Fin b → ZMod 2) → (Fin b → ZMod 2) → ℂ)
    (KC₁ KC₂ : (Fin c → ZMod 2) → (Fin c → ZMod 2) → ℂ)
    (hAinv : ∀ u v, (∑ z, KA₁ u z * KA₂ z v) = if u = v then 1 else 0)
    (hBinv : ∀ u v, (∑ z, KB₁ u z * KB₂ z v) = if u = v then 1 else 0)
    (hCinv : ∀ u v, (∑ z, KC₁ u z * KC₂ z v) = if u = v then 1 else 0)
    (x y : TriIdx a b c → ZMod 2) :
    (∑ z : TriIdx a b c → ZMod 2,
      (KA₁ (triA x) (triA z) * KB₁ (triB x) (triB z) * KC₁ (triC x) (triC z)) *
      (KA₂ (triA z) (triA y) * KB₂ (triB z) (triB y) * KC₂ (triC z) (triC y))) =
      if x = y then 1 else 0 := by
  rw [← (triVecEquiv a b c).symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ zA, ∑ zB, ∑ zC,
        (KA₁ (triA x) zA * KB₁ (triB x) zB * KC₁ (triC x) zC) *
        (KA₂ zA (triA y) * KB₂ zB (triB y) * KC₂ zC (triC y))) =
      (∑ zA, KA₁ (triA x) zA * KA₂ zA (triA y)) *
      (∑ zB, KB₁ (triB x) zB * KB₂ zB (triB y)) *
      (∑ zC, KC₁ (triC x) zC * KC₂ zC (triC y)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun zA _ => ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zB _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zC _ => by ring
  change (∑ zA, ∑ zB, ∑ zC,
        (KA₁ (triA x) zA * KB₁ (triB x) zB * KC₁ (triC x) zC) *
        (KA₂ zA (triA y) * KB₂ zB (triB y) * KC₂ zC (triC y))) = _
  rw [hfactor, hAinv, hBinv, hCinv]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnot : ¬ (triA x = triA y ∧ triB x = triB y ∧ triC x = triC y) := by
      rintro ⟨hA, hB, hC⟩
      apply hxy; funext i; rcases i with i | (j | k)
      · exact congrFun hA i
      · exact congrFun hB j
      · exact congrFun hC k
    simp only [hxy, ↓reduceIte]
    by_cases hA : triA x = triA y
    · by_cases hB : triB x = triB y
      · have hC : triC x ≠ triC y := fun hC => hnot ⟨hA, hB, hC⟩
        simp [hC]
      · simp [hB]
    · simp [hA]

private lemma liftTri_pauli_conj {a b c : ℕ}
    (GA : LocalCliff (Fin a)) (GB : LocalCliff (Fin b)) (GC : LocalCliff (Fin c))
    (p : PhaseSpace (TriIdx a b c)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ (f : (TriIdx a b c → ZMod 2) → ℂ),
      pauliAct (mkPhase (GA.symp (phaseA p)) (GB.symp (phaseB p)) (GC.symp (phaseC p)))
          (fun y => ∑ x, f x * (GA.K (triA x) (triA y) * GB.K (triB x) (triB y) * GC.K (triC x) (triC y))) =
        fun y => μ * ∑ x, pauliAct p f x *
          (GA.K (triA x) (triA y) * GB.K (triB x) (triB y) * GC.K (triC x) (triC y)) := by
  obtain ⟨μA, hμA, hGA⟩ := GA.pauli_conj (phaseA p)
  obtain ⟨μB, hμB, hGB⟩ := GB.pauli_conj (phaseB p)
  obtain ⟨μC, hμC, hGC⟩ := GC.pauli_conj (phaseC p)
  refine ⟨μA * μB * μC, mul_ne_zero (mul_ne_zero hμA hμB) hμC, fun f => ?_⟩
  funext y
  simp only [pauliAct]
  set qA := GA.symp (phaseA p)
  set qB := GB.symp (phaseB p)
  set qC := GC.symp (phaseC p)
  have hdot_y : bitDot (mkPhase qA qB qC).2 y =
      bitDot qA.2 (triA y) + bitDot qB.2 (triB y) + bitDot qC.2 (triC y) := by
    rw [bitDot_tri]; rfl
  have hadd_A : triA (y + (mkPhase qA qB qC).1) = triA y + qA.1 := rfl
  have hadd_B : triB (y + (mkPhase qA qB qC).1) = triB y + qB.1 := rfl
  have hadd_C : triC (y + (mkPhase qA qB qC).1) = triC y + qC.1 := rfl
  rw [hdot_y, hadd_A, hadd_B, hadd_C, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]
  rw [← (triVecEquiv a b c).symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  let g1 : (Fin b → ZMod 2) → (Fin c → ZMod 2) → ℂ := fun xB xC =>
    ∑ xA, f (mkTri xA xB xC) * GA.K xA (triA y + qA.1)
  have hstepA : ∀ xB xC,
      (-1 : ℂ) ^ (bitDot qA.2 (triA y)).val * g1 xB xC =
      μA * ∑ xA, (-1 : ℂ) ^ (bitDot (phaseA p).2 xA).val *
        f (mkTri (xA + (phaseA p).1) xB xC) * GA.K xA (triA y) := fun xB xC => by
    simpa [g1, pauliAct, qA] using congrFun (hGA (fun xA => f (mkTri xA xB xC))) (triA y)
  let g2 : (Fin a → ZMod 2) → (Fin c → ZMod 2) → ℂ := fun xA xC =>
    ∑ xB, f (mkTri (xA + (phaseA p).1) xB xC) * GB.K xB (triB y + qB.1)
  have hstepB : ∀ xA xC,
      (-1 : ℂ) ^ (bitDot qB.2 (triB y)).val * g2 xA xC =
      μB * ∑ xB, (-1 : ℂ) ^ (bitDot (phaseB p).2 xB).val *
        f (mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) xC) * GB.K xB (triB y) := fun xA xC => by
    simpa [g2, pauliAct, qB] using
      congrFun (hGB (fun xB => f (mkTri (xA + (phaseA p).1) xB xC))) (triB y)
  let g3 : (Fin a → ZMod 2) → (Fin b → ZMod 2) → ℂ := fun xA xB =>
    ∑ xC, f (mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) xC) * GC.K xC (triC y + qC.1)
  have hstepC : ∀ xA xB,
      (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val * g3 xA xB =
      μC * ∑ xC, (-1 : ℂ) ^ (bitDot (phaseC p).2 xC).val *
        f (mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) (xC + (phaseC p).1)) *
        GC.K xC (triC y) := fun xA xB => by
    simpa [g3, pauliAct, qC] using
      congrFun (hGC (fun xC => f (mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) xC))) (triC y)
  have h1 :
      (-1 : ℂ) ^ (bitDot qA.2 (triA y)).val * (-1 : ℂ) ^ (bitDot qB.2 (triB y)).val *
        (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
        ∑ xA, ∑ xB, ∑ xC,
          f (mkTri xA xB xC) * (GA.K xA (triA y + qA.1) * GB.K xB (triB y + qB.1) * GC.K xC (triC y + qC.1)) =
      (-1 : ℂ) ^ (bitDot qB.2 (triB y)).val * (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
        ∑ xB, ∑ xC, ((-1 : ℂ) ^ (bitDot qA.2 (triA y)).val * g1 xB xC) *
          (GB.K xB (triB y + qB.1) * GC.K xC (triC y + qC.1)) := by
    simp_rw [g1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xB _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xC _ => Finset.sum_congr rfl fun xA _ => by ring
  have h2 :
      (-1 : ℂ) ^ (bitDot qB.2 (triB y)).val * (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
        ∑ xB, ∑ xC, (μA * ∑ xA, (-1 : ℂ) ^ (bitDot (phaseA p).2 xA).val *
            f (mkTri (xA + (phaseA p).1) xB xC) * GA.K xA (triA y)) *
          (GB.K xB (triB y + qB.1) * GC.K xC (triC y + qC.1)) =
      μA * (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
        ∑ xA, ∑ xC, (-1 : ℂ) ^ (bitDot (phaseA p).2 xA).val * GA.K xA (triA y) *
          ((-1 : ℂ) ^ (bitDot qB.2 (triB y)).val * g2 xA xC) * GC.K xC (triC y + qC.1) := by
    simp_rw [g2, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext xB
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xA _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xC _ => Finset.sum_congr rfl fun xB _ => by ring
  have h3 :
      μA * (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
        ∑ xA, ∑ xC, (-1 : ℂ) ^ (bitDot (phaseA p).2 xA).val * GA.K xA (triA y) *
          (μB * ∑ xB, (-1 : ℂ) ^ (bitDot (phaseB p).2 xB).val *
            f (mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) xC) * GB.K xB (triB y)) *
          GC.K xC (triC y + qC.1) =
      μA * μB * ∑ xA, ∑ xB,
        (-1 : ℂ) ^ (bitDot (phaseA p).2 xA).val * (-1 : ℂ) ^ (bitDot (phaseB p).2 xB).val *
        GA.K xA (triA y) * GB.K xB (triB y) *
        ((-1 : ℂ) ^ (bitDot qC.2 (triC y)).val * g3 xA xB) := by
    simp_rw [g3, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xA _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xB _ => Finset.sum_congr rfl fun xC _ => by ring
  have hrhs_split :
      (∑ x : TriIdx a b c → ZMod 2,
        (-1 : ℂ) ^ (bitDot p.2 x).val * f (x + p.1) *
          (GA.K (triA x) (triA y) * GB.K (triB x) (triB y) * GC.K (triC x) (triC y))) =
      ∑ xA, ∑ xB, ∑ xC,
        (-1 : ℂ) ^ (bitDot p.2 (mkTri xA xB xC)).val * f (mkTri xA xB xC + p.1) *
          (GA.K xA (triA y) * GB.K xB (triB y) * GC.K xC (triC y)) := by
    rw [← (triVecEquiv a b c).symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hrhs_split]
  change (-1 : ℂ) ^ (bitDot qA.2 (triA y)).val * (-1 : ℂ) ^ (bitDot qB.2 (triB y)).val *
      (-1 : ℂ) ^ (bitDot qC.2 (triC y)).val *
      ∑ xA, ∑ xB, ∑ xC,
        f (mkTri xA xB xC) * (GA.K xA (triA y + qA.1) * GB.K xB (triB y + qB.1) * GC.K xC (triC y + qC.1)) = _
  rw [h1]
  simp_rw [hstepA]
  rw [h2]
  simp_rw [hstepB]
  rw [h3]
  simp_rw [hstepC]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xA _ => Finset.sum_congr rfl fun xB _ =>
    Finset.sum_congr rfl fun xC _ => ?_
  have hdot_x : bitDot p.2 (mkTri xA xB xC) =
      bitDot (phaseA p).2 xA + bitDot (phaseB p).2 xB + bitDot (phaseC p).2 xC := by
    rw [bitDot_tri]; rfl
  have hadd_x : mkTri xA xB xC + p.1 =
      mkTri (xA + (phaseA p).1) (xB + (phaseB p).1) (xC + (phaseC p).1) := by
    funext i; rcases i with i | (j | k) <;> rfl
  rw [hdot_x, hadd_x, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]
  ring

/-- Lift three local Clifford transformations `(GA, GB, GC)` on `(Fin a, Fin b, Fin c)` to
a single `LocalCliff (TriIdx a b c)`. -/
def liftTri {a b c : ℕ} (GA : LocalCliff (Fin a)) (GB : LocalCliff (Fin b))
    (GC : LocalCliff (Fin c)) : LocalCliff (TriIdx a b c) where
  K x y := GA.K (triA x) (triA y) * GB.K (triB x) (triB y) * GC.K (triC x) (triC y)
  Kinv x y := GA.Kinv (triA x) (triA y) * GB.Kinv (triB x) (triB y) * GC.Kinv (triC x) (triC y)
  symp :=
    { toFun := fun p => mkPhase (GA.symp (phaseA p)) (GB.symp (phaseB p)) (GC.symp (phaseC p))
      invFun := fun p => mkPhase (GA.symp.symm (phaseA p)) (GB.symp.symm (phaseB p)) (GC.symp.symm (phaseC p))
      left_inv := fun p => by
        ext i
        · rcases i with i | (j | k)
          · exact congrFun (congrArg Prod.fst (GA.symp.symm_apply_apply (phaseA p))) i
          · exact congrFun (congrArg Prod.fst (GB.symp.symm_apply_apply (phaseB p))) j
          · exact congrFun (congrArg Prod.fst (GC.symp.symm_apply_apply (phaseC p))) k
        · rcases i with i | (j | k)
          · exact congrFun (congrArg Prod.snd (GA.symp.symm_apply_apply (phaseA p))) i
          · exact congrFun (congrArg Prod.snd (GB.symp.symm_apply_apply (phaseB p))) j
          · exact congrFun (congrArg Prod.snd (GC.symp.symm_apply_apply (phaseC p))) k
      right_inv := fun p => by
        ext i
        · rcases i with i | (j | k)
          · exact congrFun (congrArg Prod.fst (GA.symp.apply_symm_apply (phaseA p))) i
          · exact congrFun (congrArg Prod.fst (GB.symp.apply_symm_apply (phaseB p))) j
          · exact congrFun (congrArg Prod.fst (GC.symp.apply_symm_apply (phaseC p))) k
        · rcases i with i | (j | k)
          · exact congrFun (congrArg Prod.snd (GA.symp.apply_symm_apply (phaseA p))) i
          · exact congrFun (congrArg Prod.snd (GB.symp.apply_symm_apply (phaseB p))) j
          · exact congrFun (congrArg Prod.snd (GC.symp.apply_symm_apply (phaseC p))) k
      map_add' := fun p q => by
        ext i <;> rcases i with i | (j | k) <;>
          simp [mkPhase, mkTri, phaseA, phaseB, phaseC, map_add]
      map_smul' := fun r p => by
        ext i <;> rcases i with i | (j | k) <;>
          simp [mkPhase, mkTri, phaseA, phaseB, phaseC, map_smul] }
  left_inv := liftTri_inv_aux GA.K GA.Kinv GB.K GB.Kinv GC.K GC.Kinv GA.left_inv GB.left_inv GC.left_inv
  right_inv := liftTri_inv_aux GA.Kinv GA.K GB.Kinv GB.K GC.Kinv GC.K GA.right_inv GB.right_inv GC.right_inv
  pauli_conj := liftTri_pauli_conj GA GB GC

/-- Local Clifford transformations on `(A, B, C)` preserve the spectral log-price. -/
lemma price_liftTri (q : Price ℂ Plane) (A B C : Plane) {a b c : ℕ}
    (GA : LocalCliff (Fin a)) (GB : LocalCliff (Fin b)) (GC : LocalCliff (Fin c))
    (f : (TriIdx a b c → ZMod 2) → ℂ) :
    q (Raw.of (triLayout A B C a b c) ((liftTri GA GB GC).apply f)).obj =
      q (Raw.of (triLayout A B C a b c) f).obj := by
  have hle : ∀ (KA : (Fin a → ZMod 2) → (Fin a → ZMod 2) → ℂ)
      (KB : (Fin b → ZMod 2) → (Fin b → ZMod 2) → ℂ)
      (KC : (Fin c → ZMod 2) → (Fin c → ZMod 2) → ℂ)
      (h : (TriIdx a b c → ZMod 2) → ℂ),
      q (Raw.of (triLayout A B C a b c)
          (fun y => ∑ x, h x * (KA (triA x) (triA y) * KB (triB x) (triB y) * KC (triC x) (triC y)))).obj ≤
        q (Raw.of (triLayout A B C a b c) h).obj := by
    intro KA KB KC h
    apply price_res q
    rw [Layout.res_iff]
    let L := (triLayout A B C a b c).prod (triLayout A B C a b c)
    refine ⟨fun p => KA (triA p.1) (triA p.2) * KB (triB p.1) (triB p.2) * KC (triC p.1) (triC p.2), ?_, fun _ => rfl⟩
    have hA : L.At A (fun p => KA (triA p.1) (triA p.2)) := fun p₁ p₂ hrel => by
      have h1 := ((triLayout_rel_iff A B C A p₁.1 p₂.1).mp hrel.1).1 rfl
      have h2 := ((triLayout_rel_iff A B C A p₁.2 p₂.2).mp hrel.2).1 rfl
      dsimp only; rw [h1, h2]
    have hB : L.At B (fun p => KB (triB p.1) (triB p.2)) := fun p₁ p₂ hrel => by
      have h1 := ((triLayout_rel_iff A B C B p₁.1 p₂.1).mp hrel.1).2.1 rfl
      have h2 := ((triLayout_rel_iff A B C B p₁.2 p₂.2).mp hrel.2).2.1 rfl
      dsimp only; rw [h1, h2]
    have hC : L.At C (fun p => KC (triC p.1) (triC p.2)) := fun p₁ p₂ hrel => by
      have h1 := ((triLayout_rel_iff A B C C p₁.1 p₂.1).mp hrel.1).2.2 rfl
      have h2 := ((triLayout_rel_iff A B C C p₁.2 p₂.2).mp hrel.2).2.2 rfl
      dsimp only; rw [h1, h2]
    exact (hA.pure.mul hB.pure).mul hC.pure
  apply le_antisymm
  · exact hle GA.K GB.K GC.K f
  · have hback := hle GA.Kinv GB.Kinv GC.Kinv ((liftTri GA GB GC).apply f)
    have hinv : (fun y => ∑ x, (liftTri GA GB GC).apply f x *
        (GA.Kinv (triA x) (triA y) * GB.Kinv (triB x) (triB y) * GC.Kinv (triC x) (triC y))) = f :=
      (liftTri GA GB GC).applyInv_apply f
    rwa [hinv] at hback

/-! ## Party permutation invariance -/

lemma reindex_tri_props {A B C A' B' C' : Plane} {a b c a' b' c' : ℕ}
    (e : TriIdx a' b' c' ≃ TriIdx a b c)
    (hsite : ∀ i, triSite A' B' C' i = triSite A B C (e i))
    (f : (TriIdx a b c → ZMod 2) → ℂ) :
    let f' : (TriIdx a' b' c' → ZMod 2) → ℂ := fun x => f (x ∘ e.symm)
    (Raw.of (triLayout A' B' C' a' b' c') f').obj = (Raw.of (triLayout A B C a b c) f).obj ∧
    (f' ≠ 0 ↔ f ≠ 0) ∧
    (∀ p : PhaseSpace (TriIdx a b c),
      (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' ↔ p ∈ stabSubmodule f) ∧
    Module.finrank (ZMod 2) (stabSubmodule f') = Module.finrank (ZMod 2) (stabSubmodule f) := by
  intro f'
  have hobj : (Raw.of (triLayout A' B' C' a' b' c') f').obj =
      (Raw.of (triLayout A B C a b c) f).obj := by
    let eX : (TriIdx a' b' c' → ZMod 2) ≃ (TriIdx a b c → ZMod 2) :=
      { toFun := fun x => x ∘ e.symm
        invFun := fun y => y ∘ e
        left_inv := fun x => by funext i; simp
        right_inv := fun y => by funext i; simp }
    refine raw_obj_equiv eX ?_ (fun _ => rfl)
    intro s x y
    simp only [triLayout, Layout.rel_pi, Layout.rel_atom, eX, Equiv.coe_fn_mk]
    constructor
    · intro h j hs
      have := h (e.symm j) (by rw [hsite, Equiv.apply_symm_apply]; exact hs)
      exact this
    · intro h i hs
      have := h (e i) (by rw [← hsite]; exact hs)
      simpa using this
  have hne : f' ≠ 0 ↔ f ≠ 0 := by
    constructor <;> intro h h0 <;> apply h <;> funext x
    · simp [f', h0]
    · have := congrFun h0 (x ∘ e)
      simpa [f', Function.comp_assoc] using this
  have hmem : ∀ p : PhaseSpace (TriIdx a b c),
      (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' ↔ p ∈ stabSubmodule f := by
    intro p
    constructor <;> rintro ⟨c, hc, h⟩ <;> refine ⟨c, hc, ?_⟩ <;> funext x
    · have hx := congrFun h (x ∘ e)
      simp only [pauliAct, f'] at hx ⊢
      have hdot : bitDot (p.2 ∘ e) (x ∘ e) = bitDot p.2 x := by
        simp only [bitDot]; exact Equiv.sum_comp e (fun j => p.2 j * x j)
      have harg : (x ∘ e + p.1 ∘ e) ∘ e.symm = x + p.1 := by
        funext j; simp [Function.comp_apply, Pi.add_apply]
      have harg0 : (x ∘ e) ∘ e.symm = x := by funext j; simp
      rw [hdot, harg, harg0] at hx
      exact hx
    · have hx := congrFun h (x ∘ e.symm)
      simp only [pauliAct, f'] at hx ⊢
      have hdot : bitDot (p.2 ∘ e) x = bitDot p.2 (x ∘ e.symm) := by
        simp only [bitDot]
        rw [← Equiv.sum_comp e (fun j => p.2 j * (x ∘ e.symm) j)]
        refine Finset.sum_congr rfl fun i _ => by simp
      have harg : (x + p.1 ∘ e) ∘ e.symm = x ∘ e.symm + p.1 := by
        funext j; simp [Function.comp_apply, Pi.add_apply]
      rw [hdot, harg]
      exact hx
  let eP : PhaseSpace (TriIdx a b c) ≃ₗ[ZMod 2] PhaseSpace (TriIdx a' b' c') :=
    { toFun := fun p => (p.1 ∘ e, p.2 ∘ e)
      invFun := fun q => (q.1 ∘ e.symm, q.2 ∘ e.symm)
      left_inv := fun p => by ext i <;> simp
      right_inv := fun q => by ext i <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap : stabSubmodule f' = (stabSubmodule f).map eP.toLinearMap := by
    ext q
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hq
      refine ⟨eP.symm q, ?_, eP.apply_symm_apply q⟩
      rw [← hmem (eP.symm q)]
      have heq : ((eP.symm q).1 ∘ e, (eP.symm q).2 ∘ e) = q := eP.apply_symm_apply q
      rwa [heq]
    · rintro ⟨p, hp, rfl⟩
      exact (hmem p).mpr hp
  have hrk : Module.finrank (ZMod 2) (stabSubmodule f') =
      Module.finrank (ZMod 2) (stabSubmodule f) := by
    rw [hmap]
    exact LinearEquiv.finrank_map_eq eP (stabSubmodule f)
  exact ⟨hobj, hne, hmem, hrk⟩

def swapABEquiv (a b c : ℕ) : TriIdx b a c ≃ TriIdx a b c where
  toFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with j | (i | k) <;> rfl
  right_inv x := by rcases x with i | (j | k) <;> rfl

def swapACEquiv (a b c : ℕ) : TriIdx c b a ≃ TriIdx a b c where
  toFun
    | Sum.inl k => Sum.inr (Sum.inr k)
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr i) => Sum.inl i
  invFun
    | Sum.inl i => Sum.inr (Sum.inr i)
    | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inr k) => Sum.inl k
  left_inv x := by rcases x with k | (j | i) <;> rfl
  right_inv x := by rcases x with i | (j | k) <;> rfl

def cycleABCEquiv (a b c : ℕ) : TriIdx b c a ≃ TriIdx a b c where
  toFun
    | Sum.inl j => Sum.inr (Sum.inl j)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr k)
    | Sum.inr (Sum.inr i) => Sum.inl i
  invFun
    | Sum.inl i => Sum.inr (Sum.inr i)
    | Sum.inr (Sum.inl j) => Sum.inl j
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inl k)
  left_inv x := by rcases x with j | (k | i) <;> rfl
  right_inv x := by rcases x with i | (j | k) <;> rfl

/-! ## Reduction Case 1: Single-party stabilizer on A -/

lemma case1_singleA (q : Price ℂ Plane) (A B C : Plane) {a b c : ℕ}
    {f : (TriIdx (a + 1) b c → ZMod 2) → ℂ} (hf0 : f ≠ 0)
    (hrk : Module.finrank (ZMod 2) (stabSubmodule f) = a + 1 + b + c)
    {p : PhaseSpace (TriIdx (a + 1) b c)} (hp : p ∈ stabSubmodule f)
    (hpA : phaseA p ≠ 0) (hpB : phaseB p = 0) (hpC : phaseC p = 0) :
    ∃ g : (TriIdx a b c → ZMod 2) → ℂ,
      g ≠ 0 ∧
      Module.finrank (ZMod 2) (stabSubmodule g) = a + b + c ∧
      q (Raw.of (triLayout A B C (a + 1) b c) f).obj ≤
        q (Raw.of (triLayout A B C a b c) g).obj := by
  obtain ⟨GA, hGA⟩ := LocalCliff.exists_cliff_to_Z0 hpA
  let G := liftTri GA (LocalCliff.id (Fin b)) (LocalCliff.id (Fin c))
  let f₁ := G.apply f
  have hf₁0 : f₁ ≠ 0 := G.apply_ne_zero hf0
  have hrk₁ : Module.finrank (ZMod 2) (stabSubmodule f₁) = a + 1 + b + c := by
    rw [G.finrank_stabSubmodule_apply, hrk]
  have hprice₁ : q (Raw.of (triLayout A B C (a + 1) b c) f₁).obj =
      q (Raw.of (triLayout A B C (a + 1) b c) f).obj := price_liftTri q A B C GA _ _ f
  let z0A : PhaseSpace (TriIdx (a + 1) b c) := mkPhase (0, Pi.single 0 1) 0 0
  have hz0A_mem : z0A ∈ stabSubmodule f₁ := by
    have hGp : G.symp p ∈ stabSubmodule f₁ := (G.mem_stabSubmodule_apply f p).mpr hp
    have heq : G.symp p = z0A := by
      change mkPhase (GA.symp (phaseA p)) (phaseB p) (phaseC p) = z0A
      rw [hGA, hpB, hpC]
    rwa [heq] at hGp
  rcases id hz0A_mem with ⟨cZ, hcZ, hZ⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f₁ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf₁0 (funext h)
  let b₀ : ZMod 2 := triA x₀ 0
  have hcZ_val : cZ = (-1 : ℂ) ^ b₀.val := by
    have hx := congrFun hZ x₀
    simp only [pauliAct, z0A, mkPhase, Prod.fst_zero, Prod.snd_zero] at hx
    have hadd : x₀ + mkTri (0 : Fin (a + 1) → ZMod 2) (0 : Fin b → ZMod 2) (0 : Fin c → ZMod 2) = x₀ := by
      funext i; rcases i with i | (j | k) <;> simp [mkTri]
    have hdot : bitDot (mkTri (Pi.single 0 1) (0 : Fin b → ZMod 2) (0 : Fin c → ZMod 2)) x₀ = b₀ := by
      rw [bitDot_tri, triA_mkTri, triB_mkTri, triC_mkTri, bitDot_zero_left, bitDot_zero_left,
        bitDot_single_left, add_zero, add_zero]
    rw [hadd, hdot] at hx
    exact (mul_right_cancel₀ hx₀ hx).symm
  have hsupp : ∀ x, triA x 0 ≠ b₀ → f₁ x = 0 := by
    intro x hne
    have hx := congrFun hZ x
    simp only [pauliAct, z0A, mkPhase, Prod.fst_zero, Prod.snd_zero] at hx
    have hadd : x + mkTri (0 : Fin (a + 1) → ZMod 2) (0 : Fin b → ZMod 2) (0 : Fin c → ZMod 2) = x := by
      funext i; rcases i with i | (j | k) <;> simp [mkTri]
    have hdot : bitDot (mkTri (Pi.single 0 1) (0 : Fin b → ZMod 2) (0 : Fin c → ZMod 2)) x = triA x 0 := by
      rw [bitDot_tri, triA_mkTri, triB_mkTri, triC_mkTri, bitDot_zero_left, bitDot_zero_left,
        bitDot_single_left, add_zero, add_zero]
    rw [hadd, hdot, hcZ_val] at hx
    have hdiff : (-1 : ℂ) ^ (triA x 0).val - (-1 : ℂ) ^ b₀.val ≠ 0 := by
      rcases zmod2_eq_zero_or_one (triA x 0) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one b₀ with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1, h2, ZMod.val_zero, ZMod.val_one]; norm_num
      · rw [h1, h2, ZMod.val_zero, ZMod.val_one]; norm_num
      · exact (hne (h1.trans h2.symm)).elim
    have hmul : ((-1 : ℂ) ^ (triA x 0).val - (-1 : ℂ) ^ b₀.val) * f₁ x = 0 := by
      rw [sub_mul, hx, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hdiff
  let g : (TriIdx a b c → ZMod 2) → ℂ := fun y =>
    f₁ (mkTri (Fin.cons b₀ (triA y)) (triB y) (triC y))
  have hg0 : g ≠ 0 := by
    intro h0
    have := congrFun h0 (mkTri (Fin.tail (triA x₀)) (triB x₀) (triC x₀))
    have harg : mkTri (Fin.cons b₀ (triA (mkTri (Fin.tail (triA x₀)) (triB x₀) (triC x₀))))
        (triB (mkTri (Fin.tail (triA x₀)) (triB x₀) (triC x₀)))
        (triC (mkTri (Fin.tail (triA x₀)) (triB x₀) (triC x₀))) = x₀ := by
      funext i
      rcases i with i | (j | k)
      · refine Fin.cases (by simp [mkTri, b₀, triA]) (fun j => by simp [mkTri, triA, Fin.tail]) i
      · rfl
      · rfl
    simp only [g, harg, Pi.zero_apply] at this
    exact hx₀ this
  have hprice_le : q (Raw.of (triLayout A B C (a + 1) b c) f₁).obj ≤
      q (Raw.of (triLayout A B C a b c) g).obj := by
    apply price_res q
    rw [Layout.res_iff]
    let L := (triLayout A B C a b c).prod (triLayout A B C (a + 1) b c)
    let kA : (TriIdx a b c → ZMod 2) × (TriIdx (a + 1) b c → ZMod 2) → ℂ :=
      fun p => if triA p.2 0 = b₀ ∧ Fin.tail (triA p.2) = triA p.1 then 1 else 0
    let kB : (TriIdx a b c → ZMod 2) × (TriIdx (a + 1) b c → ZMod 2) → ℂ :=
      fun p => if triB p.2 = triB p.1 then 1 else 0
    let kC : (TriIdx a b c → ZMod 2) × (TriIdx (a + 1) b c → ZMod 2) → ℂ :=
      fun p => if triC p.2 = triC p.1 then 1 else 0
    refine ⟨fun p => kA p * kB p * kC p, ?_, ?_⟩
    · have hA : L.At A kA := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C A p₁.1 p₂.1).mp hrel.1).1 rfl
        have h2 := ((triLayout_rel_iff A B C A p₁.2 p₂.2).mp hrel.2).1 rfl
        simp only [kA, h1, h2]
      have hB : L.At B kB := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C B p₁.1 p₂.1).mp hrel.1).2.1 rfl
        have h2 := ((triLayout_rel_iff A B C B p₁.2 p₂.2).mp hrel.2).2.1 rfl
        simp only [kB, h1, h2]
      have hC : L.At C kC := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C C p₁.1 p₂.1).mp hrel.1).2.2 rfl
        have h2 := ((triLayout_rel_iff A B C C p₁.2 p₂.2).mp hrel.2).2.2 rfl
        simp only [kC, h1, h2]
      exact (hA.pure.mul hB.pure).mul hC.pure
    · intro x
      let yx : TriIdx a b c → ZMod 2 := mkTri (Fin.tail (triA x)) (triB x) (triC x)
      rw [Finset.sum_eq_single yx]
      · by_cases hx0 : triA x 0 = b₀
        · have hcondA : triA x 0 = b₀ ∧ Fin.tail (triA x) = triA yx := ⟨hx0, rfl⟩
          have hcondB : triB x = triB yx := rfl
          have hcondC : triC x = triC yx := rfl
          simp only [kA, kB, kC, hcondA, hcondB, hcondC, and_self, ↓reduceIte, mul_one]
          have hmk : mkTri (Fin.cons b₀ (triA yx)) (triB yx) (triC yx) = x := by
            funext i
            rcases i with i | (j | k)
            · refine Fin.cases ?_ (fun j => by simp [mkTri, yx, triA, Fin.tail]) i
              change b₀ = triA x 0; exact hx0.symm
            · rfl
            · rfl
          simp [g, hmk]
        · have hcondA : ¬ (triA x 0 = b₀ ∧ Fin.tail (triA x) = triA yx) := fun h => hx0 h.1
          simp only [kA, hcondA, ↓reduceIte, zero_mul, mul_zero]
          exact hsupp x hx0
      · intro y _ hy
        have hnot : ¬ (Fin.tail (triA x) = triA y ∧ triB x = triB y ∧ triC x = triC y) := by
          rintro ⟨h1, h2, h3⟩
          apply hy
          funext i; rcases i with i | (j | k)
          · exact (congrFun h1 i).symm
          · exact (congrFun h2 j).symm
          · exact (congrFun h3 k).symm
        by_cases h1 : triA x 0 = b₀ ∧ Fin.tail (triA x) = triA y
        · by_cases h2 : triB x = triB y
          · have h3 : triC x ≠ triC y := fun h3 => hnot ⟨h1.2, h2, h3⟩
            simp [kC, h3]
          · simp [kB, h2]
        · simp [kA, h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- Compute `finrank (stabSubmodule g) = a + b + c`.
  let dropA0 : PhaseSpace (TriIdx (a + 1) b c) →ₗ[ZMod 2] PhaseSpace (TriIdx a b c) :=
    { toFun := fun r => mkPhase (Fin.tail (phaseA r).1, Fin.tail (phaseA r).2) (phaseB r) (phaseC r)
      map_add' := fun _ _ => by ext i <;> rcases i with i | (j | k) <;> rfl
      map_smul' := fun _ _ => by ext i <;> rcases i with i | (j | k) <;> rfl }
  have hu0 : ∀ r ∈ stabSubmodule f₁, (phaseA r).1 0 = 0 := by
    intro r hr
    have hiso := stabSubmodule_isIsotropic hf₁0 z0A hz0A_mem r hr
    rw [sympForm_tri] at hiso
    have hA : phaseA z0A = (0, Pi.single 0 1) := rfl
    have hB : phaseB z0A = 0 := rfl
    have hC : phaseC z0A = 0 := rfl
    rw [hA, hB, hC] at hiso
    simpa [sympForm, bitDot_zero_left, bitDot_single_left] using hiso
  have hmap_sub : (stabSubmodule f₁).map dropA0 ≤ stabSubmodule g := by
    rintro _ ⟨r, hr, rfl⟩
    have hr0 := hu0 r hr
    obtain ⟨lam, hlam, hract⟩ := hr
    refine ⟨(-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val * lam,
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hlam, ?_⟩
    funext y
    let x : TriIdx (a + 1) b c → ZMod 2 := mkTri (Fin.cons b₀ (triA y)) (triB y) (triC y)
    have hx := congrFun hract x
    simp only [pauliAct] at hx ⊢
    have hdot : bitDot r.2 x = (phaseA r).2 0 * b₀ + bitDot (dropA0 r).2 y := by
      rw [bitDot_tri, bitDot_tri]
      have hA : bitDot (triA r.2) (triA x) =
          (phaseA r).2 0 * b₀ + bitDot (Fin.tail (phaseA r).2) (triA y) := by
        change (∑ i : Fin (a + 1), r.2 (Sum.inl i) * (Fin.cons b₀ (triA y) : Fin (a + 1) → ZMod 2) i) =
          r.2 (Sum.inl 0) * b₀ + ∑ j : Fin a, r.2 (Sum.inl j.succ) * y (Sum.inl j)
        rw [Fin.sum_univ_succ]
        simp [triA]
      rw [hA]
      have hB : triB (dropA0 r).2 = triB r.2 := rfl
      have hC : triC (dropA0 r).2 = triC r.2 := rfl
      have hA' : triA (dropA0 r).2 = Fin.tail (phaseA r).2 := rfl
      rw [hA', hB, hC]
      change _ + bitDot (triB r.2) (triB y) + bitDot (triC r.2) (triC y) = _
      ring
    have hshift : x + r.1 =
        mkTri (Fin.cons b₀ (triA (y + (dropA0 r).1))) (triB (y + (dropA0 r).1)) (triC (y + (dropA0 r).1)) := by
      funext i
      rcases i with i | (j | k)
      · refine Fin.cases ?_ ?_ i
        · simp only [x, mkTri, Pi.add_apply, Fin.cons_zero]
          have : r.1 (Sum.inl 0) = 0 := hr0
          rw [this, add_zero]
        · intro j
          change y (Sum.inl j) + r.1 (Sum.inl j.succ) = y (Sum.inl j) + r.1 (Sum.inl j.succ)
          rfl
      · rfl
      · rfl
    rw [hdot, hshift, neg_one_pow_zmod2_add] at hx
    have hsq : (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val * (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val = 1 := by
      rw [← neg_one_pow_zmod2_add, zmod2_add_self]; simp
    calc
      (-1 : ℂ) ^ (bitDot (dropA0 r).2 y).val * g (y + (dropA0 r).1)
          = (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val *
              ((-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val *
                ((-1 : ℂ) ^ (bitDot (dropA0 r).2 y).val * g (y + (dropA0 r).1))) := by
              rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val * (lam * g y) := by
            have hx' : (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val *
                ((-1 : ℂ) ^ (bitDot (dropA0 r).2 y).val * g (y + (dropA0 r).1)) = lam * g y := by
              simpa [g, x, mul_assoc] using hx
            rw [hx']
      _ = (-1 : ℂ) ^ ((phaseA r).2 0 * b₀).val * lam * g y := by ring
  let dRest := dropA0.domRestrict (stabSubmodule f₁)
  have hker_le : LinearMap.ker dRest ≤ Submodule.span (ZMod 2) {⟨z0A, hz0A_mem⟩} := by
    rintro ⟨r, hr⟩ hker
    simp only [LinearMap.mem_ker, dRest, LinearMap.domRestrict_apply] at hker
    rw [Submodule.mem_span_singleton]
    refine ⟨(phaseA r).2 0, Subtype.ext ?_⟩
    have hA1 : Fin.tail (triA r.1) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triA q.1) hker
    have hA2 : Fin.tail (triA r.2) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triA q.2) hker
    have hB1 : triB r.1 = 0 := congrArg (fun q => triB q.1) hker
    have hB2 : triB r.2 = 0 := congrArg (fun q => triB q.2) hker
    have hC1 : triC r.1 = 0 := congrArg (fun q => triC q.1) hker
    have hC2 : triC r.2 = 0 := congrArg (fun q => triC q.2) hker
    ext i
    · rcases i with i | (j | k)
      · refine Fin.cases ?_ ?_ i
        · change (phaseA r).2 0 * (0 : ZMod 2) = r.1 (Sum.inl 0)
          rw [mul_zero]
          exact (hu0 r hr).symm
        · intro j
          change (phaseA r).2 0 * (0 : ZMod 2) = r.1 (Sum.inl j.succ)
          rw [mul_zero]
          exact (congrFun hA1 j).symm
      · change (phaseA r).2 0 * (0 : ZMod 2) = r.1 (Sum.inr (Sum.inl j))
        rw [mul_zero]
        exact (congrFun hB1 j).symm
      · change (phaseA r).2 0 * (0 : ZMod 2) = r.1 (Sum.inr (Sum.inr k))
        rw [mul_zero]
        exact (congrFun hC1 k).symm
    · rcases i with i | (j | k)
      · refine Fin.cases ?_ ?_ i
        · change r.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) 0 = r.2 (Sum.inl 0)
          simp
        · intro j
          change r.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) j.succ = r.2 (Sum.inl j.succ)
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero]
          exact (congrFun hA2 j).symm
      · change r.2 (Sum.inl 0) * (0 : ZMod 2) = r.2 (Sum.inr (Sum.inl j))
        rw [mul_zero]
        exact (congrFun hB2 j).symm
      · change r.2 (Sum.inl 0) * (0 : ZMod 2) = r.2 (Sum.inr (Sum.inr k))
        rw [mul_zero]
        exact (congrFun hC2 k).symm
  have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker dRest) ≤ 1 := by
    let S1 : Finset (stabSubmodule f₁) := {⟨z0A, hz0A_mem⟩}
    have hset : ({⟨z0A, hz0A_mem⟩} : Set (stabSubmodule f₁)) = (S1 : Set (stabSubmodule f₁)) := by
      simp [S1]
    rw [hset] at hker_le
    calc
      Module.finrank (ZMod 2) (LinearMap.ker dRest)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S1 : Set (stabSubmodule f₁))) :=
            Submodule.finrank_mono hker_le
      _ ≤ Fintype.card (S1 : Set (stabSubmodule f₁)) := finrank_span_le_card (S1 : Set (stabSubmodule f₁))
      _ = 1 := by simp [S1]
  have hrange_le : LinearMap.range dRest ≤ stabSubmodule g := by
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    exact hmap_sub ⟨r, hr, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker dRest
  rw [hrk₁] at hrn
  have hge : a + b + c ≤ Module.finrank (ZMod 2) (stabSubmodule g) := by
    have hrm := Submodule.finrank_mono hrange_le
    omega
  have hle : Module.finrank (ZMod 2) (stabSubmodule g) ≤ a + b + c := by
    have := finrank_le_of_isIsotropic (stabSubmodule_isIsotropic hg0)
    rwa [card_triIdx] at this
  exact ⟨g, hg0, by omega, hprice₁ ▸ hprice_le⟩

/-! ## Reduction Case 2: Non-isotropic pair on (A, B) -/

lemma case2_pairAB (q : Price ℂ Plane) (A B C : Plane) {a b c : ℕ}
    {f : (TriIdx (a + 1) (b + 1) c → ZMod 2) → ℂ} (hf0 : f ≠ 0)
    (hrk : Module.finrank (ZMod 2) (stabSubmodule f) = a + 1 + (b + 1) + c)
    {p r : PhaseSpace (TriIdx (a + 1) (b + 1) c)}
    (hp : p ∈ stabSubmodule f) (hr : r ∈ stabSubmodule f)
    (hpC : phaseC p = 0) (hrC : phaseC r = 0)
    (hωA : sympForm (phaseA p) (phaseA r) = 1) :
    ∃ g : (TriIdx a b c → ZMod 2) → ℂ,
      g ≠ 0 ∧
      Module.finrank (ZMod 2) (stabSubmodule g) = a + b + c ∧
      q (Raw.of (triLayout A B C (a + 1) (b + 1) c) f).obj ≤
        q (Raw.of (triLayout A B C a b c) g).obj + q.d A B := by
  have hωB : sympForm (phaseB p) (phaseB r) = 1 := by
    have hiso := stabSubmodule_isIsotropic hf0 p hp r hr
    rw [sympForm_tri, hpC, hrC, hωA] at hiso
    have h0 : sympForm (0 : PhaseSpace (Fin c)) 0 = 0 := by simp [sympForm, bitDot]
    rw [h0, add_zero] at hiso
    rcases zmod2_eq_zero_or_one (sympForm (phaseB p) (phaseB r)) with hb | hb
    · rw [hb, add_zero] at hiso; exact (one_ne_zero hiso).elim
    · exact hb
  obtain ⟨GA, hGAp, hGAr⟩ := LocalCliff.exists_cliff_to_ZX0 hωA
  obtain ⟨GB, hGBp, hGBr⟩ := LocalCliff.exists_cliff_to_ZX0 hωB
  let G := liftTri GA GB (LocalCliff.id (Fin c))
  let f₁ := G.apply f
  have hf₁0 : f₁ ≠ 0 := G.apply_ne_zero hf0
  have hrk₁ : Module.finrank (ZMod 2) (stabSubmodule f₁) = a + 1 + (b + 1) + c := by
    rw [G.finrank_stabSubmodule_apply, hrk]
  have hprice₁ : q (Raw.of (triLayout A B C (a + 1) (b + 1) c) f₁).obj =
      q (Raw.of (triLayout A B C (a + 1) (b + 1) c) f).obj := price_liftTri q A B C GA GB _ f
  let z0AB : PhaseSpace (TriIdx (a + 1) (b + 1) c) :=
    mkPhase (0, Pi.single 0 1) (0, Pi.single 0 1) 0
  let x0AB : PhaseSpace (TriIdx (a + 1) (b + 1) c) :=
    mkPhase (Pi.single 0 1, 0) (Pi.single 0 1, 0) 0
  have hz0AB_mem : z0AB ∈ stabSubmodule f₁ := by
    have hGp : G.symp p ∈ stabSubmodule f₁ := (G.mem_stabSubmodule_apply f p).mpr hp
    have heq : G.symp p = z0AB := by
      change mkPhase (GA.symp (phaseA p)) (GB.symp (phaseB p)) (phaseC p) = z0AB
      rw [hGAp, hGBp, hpC]
    rwa [heq] at hGp
  have hx0AB_mem : x0AB ∈ stabSubmodule f₁ := by
    have hGr : G.symp r ∈ stabSubmodule f₁ := (G.mem_stabSubmodule_apply f r).mpr hr
    have heq : G.symp r = x0AB := by
      change mkPhase (GA.symp (phaseA r)) (GB.symp (phaseB r)) (phaseC r) = x0AB
      rw [hGAr, hGBr, hrC]
    rwa [heq] at hGr
  rcases id hz0AB_mem with ⟨cZ, hcZ, hZ⟩
  rcases id hx0AB_mem with ⟨cX, hcX, hX⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f₁ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf₁0 (funext h)
  let δ : ZMod 2 := triA x₀ 0 + triB x₀ 0
  have hcZ_val : cZ = (-1 : ℂ) ^ δ.val := by
    have hx := congrFun hZ x₀
    simp only [pauliAct, z0AB, mkPhase, Prod.fst_zero, Prod.snd_zero] at hx
    have hadd : x₀ + mkTri (0 : Fin (a + 1) → ZMod 2) (0 : Fin (b + 1) → ZMod 2) (0 : Fin c → ZMod 2) = x₀ := by
      funext i; rcases i with i | (j | k) <;> simp [mkTri]
    have hdot : bitDot (mkTri (Pi.single 0 1) (Pi.single 0 1) (0 : Fin c → ZMod 2)) x₀ = δ := by
      rw [bitDot_tri, triA_mkTri, triB_mkTri, triC_mkTri, bitDot_single_left, bitDot_single_left,
        bitDot_zero_left, add_zero]
    rw [hadd, hdot] at hx
    exact (mul_right_cancel₀ hx₀ hx).symm
  have hsupp : ∀ x, triA x 0 + triB x 0 ≠ δ → f₁ x = 0 := by
    intro x hne
    have hx := congrFun hZ x
    simp only [pauliAct, z0AB, mkPhase, Prod.fst_zero, Prod.snd_zero] at hx
    have hadd : x + mkTri (0 : Fin (a + 1) → ZMod 2) (0 : Fin (b + 1) → ZMod 2) (0 : Fin c → ZMod 2) = x := by
      funext i; rcases i with i | (j | k) <;> simp [mkTri]
    have hdot : bitDot (mkTri (Pi.single 0 1) (Pi.single 0 1) (0 : Fin c → ZMod 2)) x =
        triA x 0 + triB x 0 := by
      rw [bitDot_tri, triA_mkTri, triB_mkTri, triC_mkTri, bitDot_single_left, bitDot_single_left,
        bitDot_zero_left, add_zero]
    rw [hadd, hdot, hcZ_val] at hx
    have hdiff : (-1 : ℂ) ^ (triA x 0 + triB x 0).val - (-1 : ℂ) ^ δ.val ≠ 0 := by
      rcases zmod2_eq_zero_or_one (triA x 0 + triB x 0) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one δ with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1, h2, ZMod.val_zero, ZMod.val_one]; norm_num
      · rw [h1, h2, ZMod.val_zero, ZMod.val_one]; norm_num
      · exact (hne (h1.trans h2.symm)).elim
    have hmul : ((-1 : ℂ) ^ (triA x 0 + triB x 0).val - (-1 : ℂ) ^ δ.val) * f₁ x = 0 := by
      rw [sub_mul, hx, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hdiff
  have hflip : ∀ x, f₁ (x + x0AB.1) = cX * f₁ x := by
    intro x
    have hx := congrFun hX x
    simp only [pauliAct, x0AB, mkPhase, Prod.fst_zero, Prod.snd_zero] at hx
    have hdot : bitDot (mkTri (0 : Fin (a + 1) → ZMod 2) (0 : Fin (b + 1) → ZMod 2) (0 : Fin c → ZMod 2)) x = 0 := by
      rw [bitDot_tri, triA_mkTri, triB_mkTri, triC_mkTri, bitDot_zero_left, bitDot_zero_left,
        bitDot_zero_left, add_zero, add_zero]
    rw [hdot, ZMod.val_zero, pow_zero, one_mul] at hx
    exact hx
  let g : (TriIdx a b c → ZMod 2) → ℂ := fun y =>
    f₁ (mkTri (Fin.cons 0 (triA y)) (Fin.cons δ (triB y)) (triC y))
  -- Factorization identity: `f₁ x = if triA x 0 + triB x 0 = δ then cX ^ (triA x 0).val * g (tail x) else 0`.
  have hfactor : ∀ x : TriIdx (a + 1) (b + 1) c → ZMod 2,
      f₁ x = if triA x 0 + triB x 0 = δ then
        cX ^ (triA x 0).val * g (mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x))
      else 0 := by
    intro x
    by_cases hδ : triA x 0 + triB x 0 = δ
    · simp only [hδ, ↓reduceIte]
      rcases zmod2_eq_zero_or_one (triA x 0) with ha0 | ha0
      · have hb0 : triB x 0 = δ := by rw [ha0, zero_add] at hδ; exact hδ
        rw [ha0, ZMod.val_zero, pow_zero, one_mul]
        have harg : mkTri (Fin.cons 0 (triA (mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x))))
            (Fin.cons δ (triB (mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x))))
            (triC (mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x))) = x := by
          funext i
          rcases i with i | (j | k)
          · refine Fin.cases ?_ (fun j => by simp [mkTri, triA, Fin.tail]) i
            change (0 : ZMod 2) = triA x 0; exact ha0.symm
          · refine Fin.cases ?_ (fun j => by simp [mkTri, triB, Fin.tail]) j
            change δ = triB x 0; exact hb0.symm
          · rfl
        simp [g, harg]
      · have hb0 : triB x 0 = δ + 1 := by
          rw [ha0] at hδ
          calc triB x 0 = (1 + 1) + triB x 0 := by rw [zmod2_add_self, zero_add]
            _ = (1 + triB x 0) + 1 := by ring
            _ = δ + 1 := by rw [hδ]
        rw [ha0, ZMod.val_one, pow_one]
        let xbase : TriIdx (a + 1) (b + 1) c → ZMod 2 :=
          mkTri (Fin.cons 0 (Fin.tail (triA x))) (Fin.cons δ (Fin.tail (triB x))) (triC x)
        have hx_eq : x = xbase + x0AB.1 := by
          funext i
          rcases i with i | (j | k)
          · refine Fin.cases ?_ ?_ i
            · change triA x 0 = (0 : ZMod 2) + (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) 0
              simp [ha0]
            · intro j
              simp [xbase, x0AB, mkPhase, mkTri, triA, Fin.tail]
          · refine Fin.cases ?_ ?_ j
            · change triB x 0 = δ + (Pi.single 0 (1 : ZMod 2) : Fin (b + 1) → ZMod 2) 0
              simp [hb0]
            · intro j
              simp [xbase, x0AB, mkPhase, mkTri, triB, Fin.tail]
          · simp [xbase, x0AB, mkPhase, mkTri, triC]
        have hg_eq : g (mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x)) = f₁ xbase := rfl
        rw [hg_eq, hx_eq, hflip xbase]
    · simp only [hδ, ↓reduceIte]
      exact hsupp x hδ
  have hg0 : g ≠ 0 := by
    intro h0
    have hval := hfactor x₀
    have hδ0 : triA x₀ 0 + triB x₀ 0 = δ := rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hδ0), h0] at hval
    simp only [Pi.zero_apply, mul_zero] at hval
    exact hx₀ hval
  -- Price upper bound: restrict `g ⊗ Raw.edge ℂ A B (ZMod 2)` to `f₁`.
  have hprice_le : q (Raw.of (triLayout A B C (a + 1) (b + 1) c) f₁).obj ≤
      q (Raw.of (triLayout A B C a b c) g).obj + q.d A B := by
    have hbits : bits (ZMod 2) = 1 := by
      simp [bits, Nat.card_eq_fintype_card, ZMod.card]
    have hedge : q (Raw.of ((triLayout A B C a b c).prod (Layout.wire A B (ZMod 2)))
        (tmul g (wire (ZMod 2) ℂ))).obj ≤
        q (Raw.of (triLayout A B C a b c) g).obj + q.d A B := by
      have hmul : (Raw.of ((triLayout A B C a b c).prod (Layout.wire A B (ZMod 2)))
          (tmul g (wire (ZMod 2) ℂ))).obj =
          (Raw.of (triLayout A B C a b c) g).obj * (Raw.edge ℂ A B (ZMod 2)).obj := rfl
      rw [hmul]
      calc
        q ((Raw.of (triLayout A B C a b c) g).obj * (Raw.edge ℂ A B (ZMod 2)).obj)
            ≤ q (Raw.of (triLayout A B C a b c) g).obj + q (Raw.edge ℂ A B (ZMod 2)).obj :=
              q.mul_le _ _
        _ = q (Raw.of (triLayout A B C a b c) g).obj + q.d A B := by
              rw [q.edge, hbits, mul_one]
    refine (price_res q ?_).trans hedge
    rw [Layout.res_iff]
    let L := ((triLayout A B C a b c).prod (Layout.wire A B (ZMod 2))).prod
      (triLayout A B C (a + 1) (b + 1) c)
    let kA : ((TriIdx a b c → ZMod 2) × (ZMod 2 × ZMod 2)) × (TriIdx (a + 1) (b + 1) c → ZMod 2) → ℂ :=
      fun p => if triA p.2 0 = p.1.2.1 ∧ Fin.tail (triA p.2) = triA p.1.1 then cX ^ (p.1.2.1).val else 0
    let kB : ((TriIdx a b c → ZMod 2) × (ZMod 2 × ZMod 2)) × (TriIdx (a + 1) (b + 1) c → ZMod 2) → ℂ :=
      fun p => if triB p.2 0 = p.1.2.2 + δ ∧ Fin.tail (triB p.2) = triB p.1.1 then 1 else 0
    let kC : ((TriIdx a b c → ZMod 2) × (ZMod 2 × ZMod 2)) × (TriIdx (a + 1) (b + 1) c → ZMod 2) → ℂ :=
      fun p => if triC p.2 = triC p.1.1 then 1 else 0
    refine ⟨fun p => kA p * kB p * kC p, ?_, ?_⟩
    · have hA : L.At A kA := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C A p₁.1.1 p₂.1.1).mp hrel.1.1).1 rfl
        have h2 : p₁.1.2.1 = p₂.1.2.1 := hrel.1.2.1 rfl
        have h3 := ((triLayout_rel_iff A B C A p₁.2 p₂.2).mp hrel.2).1 rfl
        simp only [kA, h1, h2, h3]
      have hB : L.At B kB := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C B p₁.1.1 p₂.1.1).mp hrel.1.1).2.1 rfl
        have h2 : p₁.1.2.2 = p₂.1.2.2 := hrel.1.2.2 rfl
        have h3 := ((triLayout_rel_iff A B C B p₁.2 p₂.2).mp hrel.2).2.1 rfl
        simp only [kB, h1, h2, h3]
      have hC : L.At C kC := fun p₁ p₂ hrel => by
        have h1 := ((triLayout_rel_iff A B C C p₁.1.1 p₂.1.1).mp hrel.1.1).2.2 rfl
        have h3 := ((triLayout_rel_iff A B C C p₁.2 p₂.2).mp hrel.2).2.2 rfl
        simp only [kC, h1, h3]
      exact (hA.pure.mul hB.pure).mul hC.pure
    · intro x
      let yx : TriIdx a b c → ZMod 2 := mkTri (Fin.tail (triA x)) (Fin.tail (triB x)) (triC x)
      let target : (TriIdx a b c → ZMod 2) × (ZMod 2 × ZMod 2) := (yx, (triA x 0, triB x 0 + δ))
      rw [Finset.sum_eq_single target]
      · have hA : triA x 0 = target.2.1 ∧ Fin.tail (triA x) = triA target.1 := ⟨rfl, rfl⟩
        have hB : triB x 0 = target.2.2 + δ ∧ Fin.tail (triB x) = triB target.1 :=
          ⟨by simp [target, add_assoc, zmod2_add_self], rfl⟩
        have hC : triC x = triC target.1 := rfl
        have heq_iff : (target.2.1 = target.2.2) ↔ (triA x 0 + triB x 0 = δ) := by
          simp only [target]
          constructor
          · intro h
            calc triA x 0 + triB x 0 = (triB x 0 + δ) + triB x 0 := by rw [h]
              _ = (triB x 0 + triB x 0) + δ := by ring
              _ = δ := by rw [zmod2_add_self, zero_add]
          · intro h
            calc triA x 0 = triA x 0 + (triB x 0 + triB x 0) := by rw [zmod2_add_self, add_zero]
              _ = triB x 0 + (triA x 0 + triB x 0) := by ring
              _ = triB x 0 + δ := by rw [h]
        rw [hfactor x]
        simp only [tmul, wire, kA, kB, kC, hA, hB, hC, and_self, ↓reduceIte, mul_one, heq_iff]
        split_ifs <;> simp [target, yx, triA_mkTri, triB_mkTri, triC_mkTri] <;> ring
      · intro z _ hz
        have hnot : ¬ (triA x 0 = z.2.1 ∧ Fin.tail (triA x) = triA z.1 ∧
            triB x 0 = z.2.2 + δ ∧ Fin.tail (triB x) = triB z.1 ∧ triC x = triC z.1) := by
          rintro ⟨h1, h2, h3, h4, h5⟩
          apply hz
          apply Prod.ext
          · funext i; rcases i with i | (j | k)
            · exact (congrFun h2 i).symm
            · exact (congrFun h4 j).symm
            · exact (congrFun h5 k).symm
          · apply Prod.ext
            · exact h1.symm
            · change z.2.2 = triB x 0 + δ
              rw [h3, add_assoc, zmod2_add_self, add_zero]
        by_cases h1 : triA x 0 = z.2.1 ∧ Fin.tail (triA x) = triA z.1
        · by_cases h2 : triB x 0 = z.2.2 + δ ∧ Fin.tail (triB x) = triB z.1
          · have h3 : triC x ≠ triC z.1 := fun h3 => hnot ⟨h1.1, h1.2, h2.1, h2.2, h3⟩
            simp [kC, h3]
          · simp [kB, h2]
        · simp [kA, h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- Compute `finrank (stabSubmodule g) = a + b + c`.
  let dropA0B0 : PhaseSpace (TriIdx (a + 1) (b + 1) c) →ₗ[ZMod 2] PhaseSpace (TriIdx a b c) :=
    { toFun := fun s =>
        mkPhase (Fin.tail (phaseA s).1, Fin.tail (phaseA s).2)
          (Fin.tail (phaseB s).1, Fin.tail (phaseB s).2) (phaseC s)
      map_add' := fun _ _ => by ext i <;> rcases i with i | (j | k) <;> rfl
      map_smul' := fun _ _ => by ext i <;> rcases i with i | (j | k) <;> rfl }
  have hu0_eq : ∀ s ∈ stabSubmodule f₁, (phaseA s).1 0 = (phaseB s).1 0 := by
    intro s hs
    have hiso := stabSubmodule_isIsotropic hf₁0 z0AB hz0AB_mem s hs
    rw [sympForm_tri] at hiso
    have hA : phaseA z0AB = (0, Pi.single 0 1) := rfl
    have hB : phaseB z0AB = (0, Pi.single 0 1) := rfl
    have hC : phaseC z0AB = 0 := rfl
    rw [hA, hB, hC] at hiso
    have hsum : (phaseA s).1 0 + (phaseB s).1 0 = 0 := by
      simpa [sympForm, bitDot_zero_left, bitDot_single_left] using hiso
    calc (phaseA s).1 0 = (phaseA s).1 0 + ((phaseB s).1 0 + (phaseB s).1 0) := by
          rw [zmod2_add_self, add_zero]
      _ = ((phaseA s).1 0 + (phaseB s).1 0) + (phaseB s).1 0 := by ring
      _ = (phaseB s).1 0 := by rw [hsum, zero_add]
  have hv0_eq : ∀ s ∈ stabSubmodule f₁, (phaseA s).2 0 = (phaseB s).2 0 := by
    intro s hs
    have hiso := stabSubmodule_isIsotropic hf₁0 x0AB hx0AB_mem s hs
    rw [sympForm_tri] at hiso
    have hA : phaseA x0AB = (Pi.single 0 1, 0) := rfl
    have hB : phaseB x0AB = (Pi.single 0 1, 0) := rfl
    have hC : phaseC x0AB = 0 := rfl
    rw [hA, hB, hC] at hiso
    have hsum : (phaseA s).2 0 + (phaseB s).2 0 = 0 := by
      simpa [sympForm, bitDot_zero_left, bitDot_single_left] using hiso
    calc (phaseA s).2 0 = (phaseA s).2 0 + ((phaseB s).2 0 + (phaseB s).2 0) := by
          rw [zmod2_add_self, add_zero]
      _ = ((phaseA s).2 0 + (phaseB s).2 0) + (phaseB s).2 0 := by ring
      _ = (phaseB s).2 0 := by rw [hsum, zero_add]
  have hmap_sub : (stabSubmodule f₁).map dropA0B0 ≤ stabSubmodule g := by
    rintro _ ⟨s, hs, rfl⟩
    have hsu := hu0_eq s hs
    obtain ⟨lam, hlam, hsact⟩ := hs
    let mu : ℂ := (-1 : ℂ) ^ ((phaseB s).2 0 * δ).val * cX ^ ((phaseA s).1 0).val
    have hmu : mu ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hcX)
    refine ⟨mu⁻¹ * lam, mul_ne_zero (inv_ne_zero hmu) hlam, ?_⟩
    funext y
    let x : TriIdx (a + 1) (b + 1) c → ZMod 2 :=
      mkTri (Fin.cons 0 (triA y)) (Fin.cons δ (triB y)) (triC y)
    have hx := congrFun hsact x
    simp only [pauliAct] at hx ⊢
    have hdot : bitDot s.2 x = (phaseB s).2 0 * δ + bitDot (dropA0B0 s).2 y := by
      rw [bitDot_tri, bitDot_tri]
      have hA : bitDot (triA s.2) (triA x) = bitDot (Fin.tail (phaseA s).2) (triA y) := by
        change (∑ i : Fin (a + 1), s.2 (Sum.inl i) * (Fin.cons 0 (triA y) : Fin (a + 1) → ZMod 2) i) =
          ∑ j : Fin a, s.2 (Sum.inl j.succ) * y (Sum.inl j)
        rw [Fin.sum_univ_succ]
        simp [triA]
      have hB : bitDot (triB s.2) (triB x) =
          (phaseB s).2 0 * δ + bitDot (Fin.tail (phaseB s).2) (triB y) := by
        change (∑ i : Fin (b + 1), s.2 (Sum.inr (Sum.inl i)) * (Fin.cons δ (triB y) : Fin (b + 1) → ZMod 2) i) =
          s.2 (Sum.inr (Sum.inl 0)) * δ + ∑ j : Fin b, s.2 (Sum.inr (Sum.inl j.succ)) * y (Sum.inr (Sum.inl j))
        rw [Fin.sum_univ_succ]
        simp [triB]
      rw [hA, hB]
      have hA' : triA (dropA0B0 s).2 = Fin.tail (phaseA s).2 := rfl
      have hB' : triB (dropA0B0 s).2 = Fin.tail (phaseB s).2 := rfl
      have hC' : triC (dropA0B0 s).2 = triC s.2 := rfl
      rw [hA', hB', hC']
      change _ + _ + bitDot (triC s.2) (triC y) = _
      ring
    have hval_shift : f₁ (x + s.1) = cX ^ ((phaseA s).1 0).val * g (y + (dropA0B0 s).1) := by
      rw [hfactor (x + s.1)]
      have hA0 : triA (x + s.1) 0 = (phaseA s).1 0 := by
        change (0 : ZMod 2) + s.1 (Sum.inl 0) = s.1 (Sum.inl 0); rw [zero_add]
      have hB0 : triB (x + s.1) 0 = δ + (phaseB s).1 0 := rfl
      have hsum : triA (x + s.1) 0 + triB (x + s.1) 0 = δ := by
        rw [hA0, hB0, hsu]
        calc (phaseB s).1 0 + (δ + (phaseB s).1 0) = ((phaseB s).1 0 + (phaseB s).1 0) + δ := by ring
          _ = δ := by rw [zmod2_add_self, zero_add]
      have htail : mkTri (Fin.tail (triA (x + s.1))) (Fin.tail (triB (x + s.1))) (triC (x + s.1)) =
          y + (dropA0B0 s).1 := by
        funext i; rcases i with i | (j | k) <;> rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsum), hA0, htail]
    rw [hdot, hval_shift, neg_one_pow_zmod2_add] at hx
    have hmul : mu * ((-1 : ℂ) ^ (bitDot (dropA0B0 s).2 y).val * g (y + (dropA0B0 s).1)) = lam * g y := by
      calc
        mu * ((-1 : ℂ) ^ (bitDot (dropA0B0 s).2 y).val * g (y + (dropA0B0 s).1))
            = (-1 : ℂ) ^ ((phaseB s).2 0 * δ).val * (-1 : ℂ) ^ (bitDot (dropA0B0 s).2 y).val *
                (cX ^ ((phaseA s).1 0).val * g (y + (dropA0B0 s).1)) := by simp only [mu]; ring
        _ = lam * g y := hx
    calc
      (-1 : ℂ) ^ (bitDot (dropA0B0 s).2 y).val * g (y + (dropA0B0 s).1)
          = mu⁻¹ * (mu * ((-1 : ℂ) ^ (bitDot (dropA0B0 s).2 y).val * g (y + (dropA0B0 s).1))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hmu, one_mul]
      _ = mu⁻¹ * (lam * g y) := by rw [hmul]
      _ = mu⁻¹ * lam * g y := by ring
  let dRest := dropA0B0.domRestrict (stabSubmodule f₁)
  have hker_le : LinearMap.ker dRest ≤
      Submodule.span (ZMod 2) ({⟨z0AB, hz0AB_mem⟩, ⟨x0AB, hx0AB_mem⟩} : Set (stabSubmodule f₁)) := by
    rintro ⟨s, hs⟩ hker
    simp only [LinearMap.mem_ker, dRest, LinearMap.domRestrict_apply] at hker
    rw [Submodule.mem_span_pair]
    refine ⟨(phaseA s).2 0, (phaseA s).1 0, Subtype.ext ?_⟩
    have hA1 : Fin.tail (triA s.1) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triA q.1) hker
    have hA2 : Fin.tail (triA s.2) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triA q.2) hker
    have hB1 : Fin.tail (triB s.1) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triB q.1) hker
    have hB2 : Fin.tail (triB s.2) = 0 :=
      congrArg (fun q : PhaseSpace (TriIdx a b c) => triB q.2) hker
    have hC1 : triC s.1 = 0 := congrArg (fun q => triC q.1) hker
    have hC2 : triC s.2 = 0 := congrArg (fun q => triC q.2) hker
    have hsu := hu0_eq s hs
    have hsv := hv0_eq s hs
    ext i
    · rcases i with i | (j | k)
      · refine Fin.cases ?_ ?_ i
        · change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) 0 = s.1 (Sum.inl 0)
          simp
        · intro j
          change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) j.succ = s.1 (Sum.inl j.succ)
          rw [mul_zero, zero_add, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero]
          exact (congrFun hA1 j).symm
      · refine Fin.cases ?_ ?_ j
        · change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (b + 1) → ZMod 2) 0 = s.1 (Sum.inr (Sum.inl 0))
          simp; exact hsu
        · intro j
          change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (b + 1) → ZMod 2) j.succ = s.1 (Sum.inr (Sum.inl j.succ))
          rw [mul_zero, zero_add, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero]
          exact (congrFun hB1 j).symm
      · change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.1 (Sum.inr (Sum.inr k))
        rw [mul_zero, mul_zero, add_zero]
        exact (congrFun hC1 k).symm
    · rcases i with i | (j | k)
      · refine Fin.cases ?_ ?_ i
        · change s.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) 0 + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.2 (Sum.inl 0)
          simp
        · intro j
          change s.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (a + 1) → ZMod 2) j.succ + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.2 (Sum.inl j.succ)
          rw [mul_zero, add_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero]
          exact (congrFun hA2 j).symm
      · refine Fin.cases ?_ ?_ j
        · change s.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (b + 1) → ZMod 2) 0 + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.2 (Sum.inr (Sum.inl 0))
          simp; exact hsv
        · intro j
          change s.2 (Sum.inl 0) * (Pi.single 0 (1 : ZMod 2) : Fin (b + 1) → ZMod 2) j.succ + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.2 (Sum.inr (Sum.inl j.succ))
          rw [mul_zero, add_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero]
          exact (congrFun hB2 j).symm
      · change s.2 (Sum.inl 0) * (0 : ZMod 2) + s.1 (Sum.inl 0) * (0 : ZMod 2) = s.2 (Sum.inr (Sum.inr k))
        rw [mul_zero, mul_zero, add_zero]
        exact (congrFun hC2 k).symm
  have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker dRest) ≤ 2 := by
    let S2 : Finset (stabSubmodule f₁) := {⟨z0AB, hz0AB_mem⟩, ⟨x0AB, hx0AB_mem⟩}
    have hset : ({⟨z0AB, hz0AB_mem⟩, ⟨x0AB, hx0AB_mem⟩} : Set (stabSubmodule f₁)) = (S2 : Set (stabSubmodule f₁)) := by
      simp [S2]
    rw [hset] at hker_le
    calc
      Module.finrank (ZMod 2) (LinearMap.ker dRest)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S2 : Set (stabSubmodule f₁))) :=
            Submodule.finrank_mono hker_le
      _ ≤ ((S2 : Set (stabSubmodule f₁)).toFinset).card := finrank_span_le_card (S2 : Set (stabSubmodule f₁))
      _ = S2.card := by simp
      _ ≤ 2 := Finset.card_le_two
  have hrange_le : LinearMap.range dRest ≤ stabSubmodule g := by
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact hmap_sub ⟨s, hs, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker dRest
  rw [hrk₁] at hrn
  have hge : a + b + c ≤ Module.finrank (ZMod 2) (stabSubmodule g) := by
    have hrm := Submodule.finrank_mono hrange_le
    omega
  have hle : Module.finrank (ZMod 2) (stabSubmodule g) ≤ a + b + c := by
    have := finrank_le_of_isIsotropic (stabSubmodule_isIsotropic hg0)
    rwa [card_triIdx] at this
  exact ⟨g, hg0, by omega, hprice₁ ▸ hprice_le⟩

/-! ## Case 3: Purely tripartite GHZ-type states -/

lemma case3_pure_tripartite (q : Price ℂ Plane) (hq : q.d = dist)
    (A B C : Plane) (hAB : dist A B = 1) (hBC : dist B C = 1) (hCA : dist C A = 1)
    {a b c : ℕ} {f : (TriIdx a b c → ZMod 2) → ℂ} (hf0 : f ≠ 0)
    (hrk : Module.finrank (ZMod 2) (stabSubmodule f) = a + b + c)
    (hnoA : ∀ p ∈ stabSubmodule f, phaseB p = 0 → phaseC p = 0 → p = 0)
    (hnoB : ∀ p ∈ stabSubmodule f, phaseA p = 0 → phaseC p = 0 → p = 0)
    (hnoC : ∀ p ∈ stabSubmodule f, phaseA p = 0 → phaseB p = 0 → p = 0)
    (hisoAB : ∀ p ∈ stabSubmodule f, ∀ r ∈ stabSubmodule f,
      phaseC p = 0 → phaseC r = 0 → sympForm (phaseA p) (phaseA r) = 0)
    (hisoBC : ∀ p ∈ stabSubmodule f, ∀ r ∈ stabSubmodule f,
      phaseA p = 0 → phaseA r = 0 → sympForm (phaseB p) (phaseB r) = 0)
    (hisoCA : ∀ p ∈ stabSubmodule f, ∀ r ∈ stabSubmodule f,
      phaseB p = 0 → phaseB r = 0 → sympForm (phaseC p) (phaseC r) = 0) :
    q (Raw.of (triLayout A B C a b c) f).obj ≤ ((a + b + c : ℕ) : ℝ) / 2 := by
  let S := stabSubmodule f
  let S_AB : Submodule (ZMod 2) (PhaseSpace (TriIdx a b c)) := S ⊓ LinearMap.ker phaseC
  let S_BC : Submodule (ZMod 2) (PhaseSpace (TriIdx a b c)) := S ⊓ LinearMap.ker phaseA
  let S_CA : Submodule (ZMod 2) (PhaseSpace (TriIdx a b c)) := S ⊓ LinearMap.ker phaseB
  -- Dimension lower bounds from rank-nullity on `phaseC, phaseA, phaseB`:
  have hdim_AB : a + b + c ≤ Module.finrank (ZMod 2) S_AB + 2 * c := by
    let φ := phaseC.domRestrict S
    have hker : LinearMap.ker φ = S_AB.comap S.subtype := by
      ext ⟨p, hp⟩; simp [φ, S_AB]
    have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) S_AB := by
      rw [hker]
      have hle : S_AB ≤ S := inf_le_left
      let e : (S_AB.comap S.subtype) ≃ₗ[ZMod 2] S_AB :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 * c := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      have h2 : Module.finrank (ZMod 2) (PhaseSpace (Fin c)) = 2 * c := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_rk, hrk] at hrn
    omega
  have hdim_BC : a + b + c ≤ Module.finrank (ZMod 2) S_BC + 2 * a := by
    let φ := phaseA.domRestrict S
    have hker : LinearMap.ker φ = S_BC.comap S.subtype := by
      ext ⟨p, hp⟩; simp [φ, S_BC]
    have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) S_BC := by
      rw [hker]
      have hle : S_BC ≤ S := inf_le_left
      let e : (S_BC.comap S.subtype) ≃ₗ[ZMod 2] S_BC :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 * a := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      have h2 : Module.finrank (ZMod 2) (PhaseSpace (Fin a)) = 2 * a := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_rk, hrk] at hrn
    omega
  have hdim_CA : a + b + c ≤ Module.finrank (ZMod 2) S_CA + 2 * b := by
    let φ := phaseB.domRestrict S
    have hker : LinearMap.ker φ = S_CA.comap S.subtype := by
      ext ⟨p, hp⟩; simp [φ, S_CA]
    have hker_rk : Module.finrank (ZMod 2) (LinearMap.ker φ) = Module.finrank (ZMod 2) S_CA := by
      rw [hker]
      have hle : S_CA ≤ S := inf_le_left
      let e : (S_CA.comap S.subtype) ≃ₗ[ZMod 2] S_CA :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    have hrg : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 * b := by
      have h1 := Submodule.finrank_le (LinearMap.range φ)
      have h2 : Module.finrank (ZMod 2) (PhaseSpace (Fin b)) = 2 * b := by
        rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker_rk, hrk] at hrn
    omega
  -- Local projections `L_A, L_B, L_C` and their isotropy + finrank bounds:
  let L_A := S_AB.map phaseA
  let L_B := S_AB.map phaseB
  let L_C := S_BC.map phaseC
  have hLA_iso : IsIsotropic L_A := by
    rintro _ ⟨p, ⟨hpS, hpC⟩, rfl⟩ _ ⟨r, ⟨hrS, hrC⟩, rfl⟩
    exact hisoAB p hpS r hrS hpC hrC
  have hLB_iso : IsIsotropic L_B := by
    rintro _ ⟨p, ⟨hpS, hpC⟩, rfl⟩ _ ⟨r, ⟨hrS, hrC⟩, rfl⟩
    have htot := stabSubmodule_isIsotropic hf0 p hpS r hrS
    rw [sympForm_tri, hisoAB p hpS r hrS hpC hrC, zero_add] at htot
    have hC0 : sympForm (phaseC p) (phaseC r) = 0 := by
      simp [LinearMap.mem_ker.mp hpC, LinearMap.mem_ker.mp hrC, sympForm, bitDot]
    rwa [hC0, add_zero] at htot
  have hLC_iso : IsIsotropic L_C := by
    rintro _ ⟨p, ⟨hpS, hpA⟩, rfl⟩ _ ⟨r, ⟨hrS, hrA⟩, rfl⟩
    have htot := stabSubmodule_isIsotropic hf0 p hpS r hrS
    rw [sympForm_tri, hisoBC p hpS r hrS hpA hrA] at htot
    have hA0 : sympForm (phaseA p) (phaseA r) = 0 := by
      simp [LinearMap.mem_ker.mp hpA, LinearMap.mem_ker.mp hrA, sympForm, bitDot]
    rwa [hA0, zero_add, zero_add] at htot
  have hCA_A_iso : IsIsotropic (S_CA.map phaseA) := by
    rintro _ ⟨p, ⟨hpS, hpB⟩, rfl⟩ _ ⟨r, ⟨hrS, hrB⟩, rfl⟩
    have htot := stabSubmodule_isIsotropic hf0 p hpS r hrS
    rw [sympForm_tri, hisoCA p hpS r hrS hpB hrB, add_zero] at htot
    have hB0 : sympForm (phaseB p) (phaseB r) = 0 := by
      simp [LinearMap.mem_ker.mp hpB, LinearMap.mem_ker.mp hrB, sympForm, bitDot]
    rwa [hB0, add_zero] at htot
  -- Injectivity of projections on 2-party subgroups (since no 1-party stabilizers exist):
  have hfin_map_eq : ∀ {M : Submodule (ZMod 2) (PhaseSpace (TriIdx a b c))} {d : ℕ}
      (π : PhaseSpace (TriIdx a b c) →ₗ[ZMod 2] PhaseSpace (Fin d)),
      (∀ p ∈ M, π p = 0 → p = 0) →
      Module.finrank (ZMod 2) (M.map π) = Module.finrank (ZMod 2) M := by
    intro M d π hinj
    let φ := π.domRestrict M
    have hker : LinearMap.ker φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨p, hp⟩ h0
      exact Subtype.ext (hinj p hp h0)
    have hrg : LinearMap.range φ = M.map π := by
      ext y; simp [φ, Submodule.mem_map]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrg, hker, finrank_bot, add_zero] at hrn
    exact hrn
  have hrk_LA : Module.finrank (ZMod 2) L_A = Module.finrank (ZMod 2) S_AB :=
    hfin_map_eq phaseA (fun p ⟨hpS, hpC⟩ hpA => hnoB p hpS hpA hpC)
  have hrk_LB : Module.finrank (ZMod 2) L_B = Module.finrank (ZMod 2) S_AB :=
    hfin_map_eq phaseB (fun p ⟨hpS, hpC⟩ hpB => hnoA p hpS hpB hpC)
  have hrk_LC : Module.finrank (ZMod 2) L_C = Module.finrank (ZMod 2) S_BC :=
    hfin_map_eq phaseC (fun p ⟨hpS, hpA⟩ hpC => hnoB p hpS hpA hpC)
  have hrk_CA_A : Module.finrank (ZMod 2) (S_CA.map phaseA) = Module.finrank (ZMod 2) S_CA :=
    hfin_map_eq phaseA (fun p ⟨hpS, hpB⟩ hpA => hnoC p hpS hpA hpB)
  have hrk_BC_B : Module.finrank (ZMod 2) (S_BC.map phaseB) = Module.finrank (ZMod 2) S_BC :=
    hfin_map_eq phaseB (fun p ⟨hpS, hpA⟩ hpB => hnoC p hpS hpA hpB)
  have hBC_B_iso : IsIsotropic (S_BC.map phaseB) := by
    rintro _ ⟨p, ⟨hpS, hpA⟩, rfl⟩ _ ⟨r, ⟨hrS, hrA⟩, rfl⟩
    exact hisoBC p hpS r hrS hpA hrA
  have hCA_C_iso : IsIsotropic (S_CA.map phaseC) := by
    rintro _ ⟨p, ⟨hpS, hpB⟩, rfl⟩ _ ⟨r, ⟨hrS, hrB⟩, rfl⟩
    exact hisoCA p hpS r hrS hpB hrB
  have hrk_CA_C : Module.finrank (ZMod 2) (S_CA.map phaseC) = Module.finrank (ZMod 2) S_CA :=
    hfin_map_eq phaseC (fun p ⟨hpS, hpB⟩ hpC => hnoA p hpS hpB hpC)
  -- Isotropic upper bounds:
  have hLA_le : Module.finrank (ZMod 2) L_A ≤ a := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hLA_iso
  have hLB_le : Module.finrank (ZMod 2) L_B ≤ b := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hLB_iso
  have hLC_le : Module.finrank (ZMod 2) L_C ≤ c := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hLC_iso
  have hCA_A_le : Module.finrank (ZMod 2) (S_CA.map phaseA) ≤ a := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hCA_A_iso
  have hBC_B_le : Module.finrank (ZMod 2) (S_BC.map phaseB) ≤ b := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hBC_B_iso
  have hCA_C_le : Module.finrank (ZMod 2) (S_CA.map phaseC) ≤ c := by
    simpa [Fintype.card_fin] using finrank_le_of_isIsotropic hCA_C_iso
  -- Magic dimension squeeze: `a = b = c` and all three `L_A, L_B, L_C` are Lagrangian!
  have hab : a = b := by omega
  have hbc : b = c := by omega
  have hLA_rk : Module.finrank (ZMod 2) L_A = a := by omega
  have hLB_rk : Module.finrank (ZMod 2) L_B = b := by omega
  have hLC_rk : Module.finrank (ZMod 2) L_C = c := by omega
  have hSAB_rk : Module.finrank (ZMod 2) S_AB = b := by omega
  have hSBC_rk : Module.finrank (ZMod 2) S_BC = c := by omega
  -- Also `S_BC.map phaseB ≤ L_B` (since `L_B` is Lagrangian and `S_BC` commutes with `S_AB` on `B`)!
  have hBC_in_LB : S_BC.map phaseB ≤ L_B := by
    rw [← sympOrth_eq_of_lagrangian hLB_iso (by simpa [Fintype.card_fin] using hLB_rk)]
    rintro _ ⟨r, ⟨hrS, hrA⟩, rfl⟩ _ ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have htot := stabSubmodule_isIsotropic hf0 r hrS p hpS
    rw [sympForm_tri] at htot
    have hA0 : sympForm (phaseA r) (phaseA p) = 0 := by
      simp [LinearMap.mem_ker.mp hrA, sympForm, bitDot]
    have hC0 : sympForm (phaseC r) (phaseC p) = 0 := by
      simp [LinearMap.mem_ker.mp hpC, sympForm, bitDot]
    rwa [hA0, hC0, zero_add, add_zero] at htot
  -- Map `L_A, L_B, L_C` to pure-`Z` via local Cliffords!
  obtain ⟨GA, hGA⟩ := LocalCliff.exists_cliff_lagrangian_to_pureZ hLA_iso hLA_rk
  obtain ⟨GB, hGB⟩ := LocalCliff.exists_cliff_lagrangian_to_pureZ hLB_iso hLB_rk
  obtain ⟨GC, hGC⟩ := LocalCliff.exists_cliff_lagrangian_to_pureZ hLC_iso hLC_rk
  let G := liftTri GA GB GC
  let f₁ := G.apply f
  have hf₁0 : f₁ ≠ 0 := G.apply_ne_zero hf0
  have hprice₁ : q (Raw.of (triLayout A B C a b c) f₁).obj =
      q (Raw.of (triLayout A B C a b c) f).obj := price_liftTri q A B C GA GB GC f
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f₁ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf₁0 (funext h)
  -- Every `p ∈ S_AB` maps under `G.symp` to a pure-`Z` stabilizer on `(A, B)`.
  let S₁_AB := S_AB.map G.symp.toLinearMap
  let S₁_BC := S_BC.map G.symp.toLinearMap
  have hS₁AB_sub : S₁_AB ≤ stabSubmodule f₁ := by
    rintro _ ⟨p, ⟨hpS, _⟩, rfl⟩
    exact (G.mem_stabSubmodule_apply f p).mpr hpS
  have hS₁BC_sub : S₁_BC ≤ stabSubmodule f₁ := by
    rintro _ ⟨r, ⟨hrS, _⟩, rfl⟩
    exact (G.mem_stabSubmodule_apply f r).mpr hrS
  have hS₁AB_pure : ∀ p ∈ S₁_AB, (phaseA p).1 = 0 ∧ (phaseB p).1 = 0 ∧ phaseC p = 0 := by
    rintro _ ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have hpA_mem : phaseA p ∈ L_A := ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have hpB_mem : phaseB p ∈ L_B := ⟨p, ⟨hpS, hpC⟩, rfl⟩
    refine ⟨hGA _ hpA_mem, hGB _ hpB_mem, ?_⟩
    change GC.symp (phaseC p) = 0
    rw [LinearMap.mem_ker.mp hpC, map_zero]
  have hS₁BC_pure : ∀ r ∈ S₁_BC, phaseA r = 0 ∧ (phaseB r).1 = 0 ∧ (phaseC r).1 = 0 := by
    rintro _ ⟨r, ⟨hrS, hrA⟩, rfl⟩
    have hrB_mem : phaseB r ∈ L_B := hBC_in_LB ⟨r, ⟨hrS, hrA⟩, rfl⟩
    have hrC_mem : phaseC r ∈ L_C := ⟨r, ⟨hrS, hrA⟩, rfl⟩
    refine ⟨?_, hGB _ hrB_mem, hGC _ hrC_mem⟩
    change GA.symp (phaseA r) = 0
    rw [LinearMap.mem_ker.mp hrA, map_zero]
  -- Extract surjectivity of `(phaseB ·).2` on `S₁_AB` and `(phaseC ·).2` on `S₁_BC`:
  let extB : S₁_AB →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun p => (phaseB p.1).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hextB_inj : Function.Injective extB := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q₁, ⟨p, ⟨hpS, hpC⟩, rfl⟩⟩ h0
    have hB1 : (GB.symp (phaseB p)).1 = 0 := hGB _ ⟨p, ⟨hpS, hpC⟩, rfl⟩
    have hB2 : (GB.symp (phaseB p)).2 = 0 := h0
    have hGB0 : GB.symp (phaseB p) = 0 := Prod.ext hB1 hB2
    have hpB0 : phaseB p = 0 := GB.symp.injective (by rw [map_zero]; exact hGB0)
    have hp0 : p = 0 := hnoA p hpS hpB0 hpC
    exact Subtype.ext (by change G.symp p = 0; rw [hp0, map_zero])
  have hextB_surj : Function.Surjective extB := by
    have hdim : Module.finrank (ZMod 2) S₁_AB = Module.finrank (ZMod 2) (Fin b → ZMod 2) := by
      rw [LinearEquiv.finrank_map_eq G.symp S_AB, hSAB_rk, Module.finrank_pi, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hextB_inj
  let extC : S₁_BC →ₗ[ZMod 2] (Fin c → ZMod 2) :=
    { toFun := fun r => (phaseC r.1).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hextC_inj : Function.Injective extC := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨q₁, ⟨r, ⟨hrS, hrA⟩, rfl⟩⟩ h0
    have hC1 : (GC.symp (phaseC r)).1 = 0 := hGC _ ⟨r, ⟨hrS, hrA⟩, rfl⟩
    have hC2 : (GC.symp (phaseC r)).2 = 0 := h0
    have hGC0 : GC.symp (phaseC r) = 0 := Prod.ext hC1 hC2
    have hrC0 : phaseC r = 0 := GC.symp.injective (by rw [map_zero]; exact hGC0)
    have hr0 : r = 0 := hnoB r hrS hrA hrC0
    exact Subtype.ext (by change G.symp r = 0; rw [hr0, map_zero])
  have hextC_surj : Function.Surjective extC := by
    have hdim : Module.finrank (ZMod 2) S₁_BC = Module.finrank (ZMod 2) (Fin c → ZMod 2) := by
      rw [LinearEquiv.finrank_map_eq G.symp S_BC, hSBC_rk, Module.finrank_pi, Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hextC_inj
  -- Construct deterministic functions `α : (Fin a → ZMod 2) → (Fin b → ZMod 2)` and `β : (Fin b → ZMod 2) → (Fin c → ZMod 2)`
  -- such that on `supp f₁`, `triB x = α (triA x)` and `triC x = β (triB x)`!
  have hdetB : ∃ α : (Fin a → ZMod 2) → (Fin b → ZMod 2), ∀ x, f₁ x ≠ 0 → triB x = α (triA x) := by
    choose pB hpB using fun j : Fin b => hextB_surj (Pi.single j 1)
    refine ⟨fun xA j => bitDot (phaseA (pB j).1).2 xA + (bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j), ?_⟩
    intro x hx
    funext j
    have hp_mem : (pB j).1 ∈ stabSubmodule f₁ := hS₁AB_sub (pB j).2
    obtain ⟨hA1, hB1, hC0⟩ := hS₁AB_pure (pB j).1 (pB j).2
    obtain ⟨lam, _, hact⟩ := hp_mem
    have hshift : (pB j).1.1 = 0 := by
      funext i; rcases i with i | (j' | k)
      · exact congrFun hA1 i
      · exact congrFun hB1 j'
      · exact congrFun (congrArg Prod.fst hC0) k
    have hdot_eval : ∀ w : TriIdx a b c → ZMod 2,
        bitDot (pB j).1.2 w = bitDot (phaseA (pB j).1).2 (triA w) + triB w j := by
      intro w
      rw [bitDot_tri]
      have hB2 : triB (pB j).1.2 = Pi.single j 1 := hpB j
      have hC2 : triC (pB j).1.2 = 0 := congrArg Prod.snd hC0
      rw [hB2, hC2, bitDot_single_left, bitDot_zero_left, add_zero]
      rfl
    have h0 := congrFun hact x₀
    have h1 := congrFun hact x
    simp only [pauliAct, hshift, add_zero, hdot_eval] at h0 h1
    have hlam0 : lam = (-1 : ℂ) ^ (bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j).val :=
      (mul_right_cancel₀ hx₀ h0).symm
    have hlam1 : lam = (-1 : ℂ) ^ (bitDot (phaseA (pB j).1).2 (triA x) + triB x j).val :=
      (mul_right_cancel₀ hx h1).symm
    have hsign : (-1 : ℂ) ^ (bitDot (phaseA (pB j).1).2 (triA x) + triB x j).val =
        (-1 : ℂ) ^ (bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j).val := hlam1.symm.trans hlam0
    have heq_bit : bitDot (phaseA (pB j).1).2 (triA x) + triB x j =
        bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j := by
      rcases zmod2_eq_zero_or_one (bitDot (phaseA (pB j).1).2 (triA x) + triB x j) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j) with hb | hb
      · rw [ha, hb]
      · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
      · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
      · rw [ha, hb]
    calc triB x j = (bitDot (phaseA (pB j).1).2 (triA x) + bitDot (phaseA (pB j).1).2 (triA x)) + triB x j := by
          rw [zmod2_add_self, zero_add]
      _ = bitDot (phaseA (pB j).1).2 (triA x) + (bitDot (phaseA (pB j).1).2 (triA x) + triB x j) := by ring
      _ = bitDot (phaseA (pB j).1).2 (triA x) + (bitDot (phaseA (pB j).1).2 (triA x₀) + triB x₀ j) := by rw [heq_bit]
  have hdetC : ∃ β : (Fin b → ZMod 2) → (Fin c → ZMod 2), ∀ x, f₁ x ≠ 0 → triC x = β (triB x) := by
    choose pC hpC using fun k : Fin c => hextC_surj (Pi.single k 1)
    refine ⟨fun xB k => bitDot (phaseB (pC k).1).2 xB + (bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k), ?_⟩
    intro x hx
    funext k
    have hp_mem : (pC k).1 ∈ stabSubmodule f₁ := hS₁BC_sub (pC k).2
    obtain ⟨hA0, hB1, hC1⟩ := hS₁BC_pure (pC k).1 (pC k).2
    obtain ⟨lam, _, hact⟩ := hp_mem
    have hshift : (pC k).1.1 = 0 := by
      funext i; rcases i with i | (j | k')
      · exact congrFun (congrArg Prod.fst hA0) i
      · exact congrFun hB1 j
      · exact congrFun hC1 k'
    have hdot_eval : ∀ w : TriIdx a b c → ZMod 2,
        bitDot (pC k).1.2 w = bitDot (phaseB (pC k).1).2 (triB w) + triC w k := by
      intro w
      rw [bitDot_tri]
      have hA2 : triA (pC k).1.2 = 0 := congrArg Prod.snd hA0
      have hC2 : triC (pC k).1.2 = Pi.single k 1 := hpC k
      rw [hA2, hC2, bitDot_zero_left, zero_add, bitDot_single_left]
      rfl
    have h0 := congrFun hact x₀
    have h1 := congrFun hact x
    simp only [pauliAct, hshift, add_zero, hdot_eval] at h0 h1
    have hlam0 : lam = (-1 : ℂ) ^ (bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k).val :=
      (mul_right_cancel₀ hx₀ h0).symm
    have hlam1 : lam = (-1 : ℂ) ^ (bitDot (phaseB (pC k).1).2 (triB x) + triC x k).val :=
      (mul_right_cancel₀ hx h1).symm
    have hsign : (-1 : ℂ) ^ (bitDot (phaseB (pC k).1).2 (triB x) + triC x k).val =
        (-1 : ℂ) ^ (bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k).val := hlam1.symm.trans hlam0
    have heq_bit : bitDot (phaseB (pC k).1).2 (triB x) + triC x k =
        bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k := by
      rcases zmod2_eq_zero_or_one (bitDot (phaseB (pC k).1).2 (triB x) + triC x k) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k) with hb | hb
      · rw [ha, hb]
      · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
      · rw [ha, hb, ZMod.val_zero, ZMod.val_one] at hsign; norm_num at hsign
      · rw [ha, hb]
    calc triC x k = (bitDot (phaseB (pC k).1).2 (triB x) + bitDot (phaseB (pC k).1).2 (triB x)) + triC x k := by
          rw [zmod2_add_self, zero_add]
      _ = bitDot (phaseB (pC k).1).2 (triB x) + (bitDot (phaseB (pC k).1).2 (triB x) + triC x k) := by ring
      _ = bitDot (phaseB (pC k).1).2 (triB x) + (bitDot (phaseB (pC k).1).2 (triB x₀) + triC x₀ k) := by rw [heq_bit]
  obtain ⟨α, hα⟩ := hdetB
  obtain ⟨β, hβ⟩ := hdetC
  -- `f₁` is a direct restriction of `Raw.label ℂ ![A, B, C] (Fin a → ZMod 2)`!
  have hres_label : (Layout.shared ![A, B, C] (Fin a → ZMod 2)).Res
      (shared (Fin 3) (Fin a → ZMod 2) ℂ) (triLayout A B C a b c) f₁ := by
    rw [Layout.res_iff]
    let L := (Layout.shared ![A, B, C] (Fin a → ZMod 2)).prod (triLayout A B C a b c)
    let kA : (Fin 3 → (Fin a → ZMod 2)) × (TriIdx a b c → ZMod 2) → ℂ :=
      fun p => if triA p.2 = p.1 0 then f₁ (mkTri (triA p.2) (α (triA p.2)) (β (α (triA p.2)))) else 0
    let kB : (Fin 3 → (Fin a → ZMod 2)) × (TriIdx a b c → ZMod 2) → ℂ :=
      fun p => if triB p.2 = α (p.1 1) then 1 else 0
    let kC : (Fin 3 → (Fin a → ZMod 2)) × (TriIdx a b c → ZMod 2) → ℂ :=
      fun p => if triC p.2 = β (α (p.1 2)) then 1 else 0
    refine ⟨fun p => kA p * kB p * kC p, ?_, ?_⟩
    · have hA : L.At A kA := fun p₁ p₂ hrel => by
        have h1 : p₁.1 0 = p₂.1 0 := hrel.1 0 rfl
        have h2 := ((triLayout_rel_iff A B C A p₁.2 p₂.2).mp hrel.2).1 rfl
        simp only [kA, h1, h2]
      have hB : L.At B kB := fun p₁ p₂ hrel => by
        have h1 : p₁.1 1 = p₂.1 1 := hrel.1 1 rfl
        have h2 := ((triLayout_rel_iff A B C B p₁.2 p₂.2).mp hrel.2).2.1 rfl
        simp only [kB, h1, h2]
      have hC : L.At C kC := fun p₁ p₂ hrel => by
        have h1 : p₁.1 2 = p₂.1 2 := hrel.1 2 rfl
        have h2 := ((triLayout_rel_iff A B C C p₁.2 p₂.2).mp hrel.2).2.2 rfl
        simp only [kC, h1, h2]
      exact (hA.pure.mul hB.pure).mul hC.pure
    · intro x
      rw [Finset.sum_eq_single (fun _ : Fin 3 => triA x)]
      · have hsh : shared (Fin 3) (Fin a → ZMod 2) ℂ (fun _ => triA x) = 1 := by simp [shared]
        rw [hsh, one_mul]
        simp only [kA, kB, kC, ↓reduceIte]
        by_cases h1 : triB x = α (triA x)
        · by_cases h2 : triC x = β (α (triA x))
          · simp only [h1, h2, ↓reduceIte, mul_one]
            congr 1
            funext i; rcases i with i | (j | k)
            · rfl
            · exact congrFun h1 j
            · exact congrFun h2 k
          · simp only [h1, h2, ↓reduceIte, mul_zero]
            by_contra hne
            exact h2 ((hβ x hne).trans (congrArg β h1))
        · simp only [h1, ↓reduceIte, mul_zero, zero_mul]
          by_contra hne
          exact h1 (hα x hne)
      · intro y _ hy
        by_cases hall : ∀ i j : Fin 3, y i = y j
        · have hy0 : y 0 ≠ triA x := by
            intro h0; apply hy; funext i; rw [hall i 0, h0]
          simp [kA, Ne.symm hy0]
        · simp [shared, hall]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hbits : bits (Fin a → ZMod 2) = (a : ℝ) := by
    simp only [bits, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hw : q.width ![A, B, C] ≤ 3 / 2 := by
    have htw := triangle_width_le q hq A B C
    rw [hAB, hBC, hCA] at htw
    linarith
  have hle_label : q (Raw.of (triLayout A B C a b c) f₁).obj ≤
      q (Raw.label ℂ ![A, B, C] (Fin a → ZMod 2)).obj := price_res q hres_label
  rw [q.label, hbits] at hle_label
  rw [← hprice₁]
  have hcast : ((a + b + c : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) * (a : ℝ) := by
    have heq : a + b + c = 3 * a := by omega
    rw [heq, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcast]
  exact hle_label.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg a))

/-! ## Strong induction on `a + b + c` -/

lemma tripartite_lagrangian_price_le (q : Price ℂ Plane) (hq : q.d = dist) :
    ∀ (N : ℕ) (a b c : ℕ), a + b + c ≤ N →
      ∀ (A B C : Plane), dist A B = 1 → dist B C = 1 → dist C A = 1 →
      ∀ (f : (TriIdx a b c → ZMod 2) → ℂ), f ≠ 0 →
        Module.finrank (ZMod 2) (stabSubmodule f) = a + b + c →
        q (Raw.of (triLayout A B C a b c) f).obj ≤ ((a + b + c : ℕ) : ℝ) / 2 := by
  intro N
  induction N with
  | zero =>
    intro a b c hle A B C _ _ _ f _ _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc
    have hsub : Subsingleton (TriIdx 0 0 0 → ZMod 2) := by
      refine ⟨fun x y => funext fun i => ?_⟩
      rcases i with i | (j | k)
      · exact i.elim0
      · exact j.elim0
      · exact k.elim0
    have hpure : (triLayout A B C 0 0 0).Pure f :=
      ((triLayout A B C 0 0 0).pure_const (f 0)).congr (fun x => congrArg f (Subsingleton.elim 0 x))
    rw [price_pure q hpure]
    norm_num
  | succ N ih =>
    intro a b c hle A B C hAB hBC hCA f hf0 hrk
    -- Case 1a: single-party stabilizer on A
    by_cases h1A : ∃ p ∈ stabSubmodule f, phaseA p ≠ 0 ∧ phaseB p = 0 ∧ phaseC p = 0
    · obtain ⟨p, hp, hpA, hpB, hpC⟩ := h1A
      have ha_ne : a ≠ 0 := by
        intro ha0; subst ha0
        apply hpA; ext i <;> exact i.elim0
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
      obtain ⟨g, hg0, hgrk, hgprice⟩ := case1_singleA q A B C hf0 hrk hp hpA hpB hpC
      have hih := ih a' b c (by omega) A B C hAB hBC hCA g hg0 hgrk
      have hmono : ((a' + b + c : ℕ) : ℝ) / 2 ≤ ((a' + 1 + b + c : ℕ) : ℝ) / 2 := by
        have : (a' + b + c : ℕ) ≤ a' + 1 + b + c := by omega
        linarith [Nat.cast_le (α := ℝ).mpr this]
      exact hgprice.trans (hih.trans hmono)
    -- Case 1b: single-party stabilizer on B (swap A ↔ B)
    · by_cases h1B : ∃ p ∈ stabSubmodule f, phaseB p ≠ 0 ∧ phaseA p = 0 ∧ phaseC p = 0
      · obtain ⟨p, hp, hpB, hpA, hpC⟩ := h1B
        have hb_ne : b ≠ 0 := by
          intro hb0; subst hb0
          apply hpB; ext i <;> exact i.elim0
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
        let e := swapABEquiv a (b' + 1) c
        have hsite : ∀ i, triSite B A C i = triSite A B C (e i) := by
          intro i; rcases i with j | (i | k) <;> rfl
        obtain ⟨hobj, hne', hmem', hrk'⟩ := reindex_tri_props e hsite f
        let f' : (TriIdx (b' + 1) a c → ZMod 2) → ℂ := fun x => f (x ∘ e.symm)
        have hp' : (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' := (hmem' p).mpr hp
        have hp'A : phaseA (p.1 ∘ e, p.2 ∘ e) ≠ 0 := hpB
        have hp'B : phaseB (p.1 ∘ e, p.2 ∘ e) = 0 := hpA
        have hp'C : phaseC (p.1 ∘ e, p.2 ∘ e) = 0 := hpC
        obtain ⟨g, hg0, hgrk, hgprice⟩ := case1_singleA q B A C (hne'.mpr hf0)
          (by rw [hrk', hrk]; omega) hp' hp'A hp'B hp'C
        have hih := ih b' a c (by omega) B A C (dist_comm A B ▸ hAB) (dist_comm C A ▸ hCA)
          (dist_comm B C ▸ hBC) g hg0 hgrk
        rw [← hobj]
        have hmono : ((b' + a + c : ℕ) : ℝ) / 2 ≤ ((a + (b' + 1) + c : ℕ) : ℝ) / 2 := by
          have : (b' + a + c : ℕ) ≤ a + (b' + 1) + c := by omega
          linarith [Nat.cast_le (α := ℝ).mpr this]
        exact hgprice.trans (hih.trans hmono)
      -- Case 1c: single-party stabilizer on C (swap A ↔ C)
      · by_cases h1C : ∃ p ∈ stabSubmodule f, phaseC p ≠ 0 ∧ phaseA p = 0 ∧ phaseB p = 0
        · obtain ⟨p, hp, hpC, hpA, hpB⟩ := h1C
          have hc_ne : c ≠ 0 := by
            intro hc0; subst hc0
            apply hpC; ext i <;> exact i.elim0
          obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
          let e := swapACEquiv a b (c' + 1)
          have hsite : ∀ i, triSite C B A i = triSite A B C (e i) := by
            intro i; rcases i with k | (j | i) <;> rfl
          obtain ⟨hobj, hne', hmem', hrk'⟩ := reindex_tri_props e hsite f
          let f' : (TriIdx (c' + 1) b a → ZMod 2) → ℂ := fun x => f (x ∘ e.symm)
          have hp' : (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' := (hmem' p).mpr hp
          have hp'A : phaseA (p.1 ∘ e, p.2 ∘ e) ≠ 0 := hpC
          have hp'B : phaseB (p.1 ∘ e, p.2 ∘ e) = 0 := hpB
          have hp'C : phaseC (p.1 ∘ e, p.2 ∘ e) = 0 := hpA
          obtain ⟨g, hg0, hgrk, hgprice⟩ := case1_singleA q C B A (hne'.mpr hf0)
            (by rw [hrk', hrk]; omega) hp' hp'A hp'B hp'C
          have hih := ih c' b a (by omega) C B A (dist_comm B C ▸ hBC) (dist_comm A B ▸ hAB)
            (dist_comm C A ▸ hCA) g hg0 hgrk
          rw [← hobj]
          have hmono : ((c' + b + a : ℕ) : ℝ) / 2 ≤ ((a + b + (c' + 1) : ℕ) : ℝ) / 2 := by
            have : (c' + b + a : ℕ) ≤ a + b + (c' + 1) := by omega
            linarith [Nat.cast_le (α := ℝ).mpr this]
          exact hgprice.trans (hih.trans hmono)
        -- Case 2a: non-isotropic pair on (A, B)
        · by_cases h2AB : ∃ p ∈ stabSubmodule f, ∃ r ∈ stabSubmodule f,
              phaseC p = 0 ∧ phaseC r = 0 ∧ sympForm (phaseA p) (phaseA r) = 1
          · obtain ⟨p, hp, r, hr, hpC, hrC, hωA⟩ := h2AB
            have ha_ne : a ≠ 0 := by
              intro ha0; subst ha0
              simp [sympForm, bitDot] at hωA
            have hb_ne : b ≠ 0 := by
              intro hb0; subst hb0
              have hiso := stabSubmodule_isIsotropic hf0 p hp r hr
              rw [sympForm_tri, hωA] at hiso
              have hB0 : sympForm (phaseB p) (phaseB r) = 0 := by simp [sympForm, bitDot]
              have hC0 : sympForm (phaseC p) (phaseC r) = 0 := by simp [hpC, hrC, sympForm, bitDot]
              rw [hB0, hC0, add_zero, add_zero] at hiso
              exact one_ne_zero hiso
            obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
            obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
            obtain ⟨g, hg0, hgrk, hgprice⟩ := case2_pairAB q A B C hf0 hrk hp hr hpC hrC hωA
            have hih := ih a' b' c (by omega) A B C hAB hBC hCA g hg0 hgrk
            have hcost : ((a' + b' + c : ℕ) : ℝ) / 2 + q.d A B =
                ((a' + 1 + (b' + 1) + c : ℕ) : ℝ) / 2 := by
              rw [hq, hAB]
              have : ((a' + 1 + (b' + 1) + c : ℕ) : ℝ) = ((a' + b' + c : ℕ) : ℝ) + 2 := by
                push_cast; ring
              linarith
            linarith
          -- Case 2b: non-isotropic pair on (B, C) (cycle (A,B,C) ↦ (B,C,A))
          · by_cases h2BC : ∃ p ∈ stabSubmodule f, ∃ r ∈ stabSubmodule f,
                phaseA p = 0 ∧ phaseA r = 0 ∧ sympForm (phaseB p) (phaseB r) = 1
            · obtain ⟨p, hp, r, hr, hpA, hrA, hωB⟩ := h2BC
              have hb_ne : b ≠ 0 := by
                intro hb0; subst hb0
                simp [sympForm, bitDot] at hωB
              have hc_ne : c ≠ 0 := by
                intro hc0; subst hc0
                have hiso := stabSubmodule_isIsotropic hf0 p hp r hr
                rw [sympForm_tri, hωB] at hiso
                have hA0 : sympForm (phaseA p) (phaseA r) = 0 := by simp [hpA, hrA, sympForm, bitDot]
                have hC0 : sympForm (phaseC p) (phaseC r) = 0 := by simp [sympForm, bitDot]
                rw [hA0, hC0, zero_add, add_zero] at hiso
                exact one_ne_zero hiso
              obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_ne
              obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
              let e := cycleABCEquiv a (b' + 1) (c' + 1)
              have hsite : ∀ i, triSite B C A i = triSite A B C (e i) := by
                intro i; rcases i with j | (k | i) <;> rfl
              obtain ⟨hobj, hne', hmem', hrk'⟩ := reindex_tri_props e hsite f
              let f' : (TriIdx (b' + 1) (c' + 1) a → ZMod 2) → ℂ := fun x => f (x ∘ e.symm)
              have hp' : (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' := (hmem' p).mpr hp
              have hr' : (r.1 ∘ e, r.2 ∘ e) ∈ stabSubmodule f' := (hmem' r).mpr hr
              obtain ⟨g, hg0, hgrk, hgprice⟩ := case2_pairAB q B C A (hne'.mpr hf0)
                (by rw [hrk', hrk]; omega) hp' hr' hpA hrA hωB
              have hih := ih b' c' a (by omega) B C A hBC hCA hAB g hg0 hgrk
              rw [← hobj]
              have hcost : ((b' + c' + a : ℕ) : ℝ) / 2 + q.d B C =
                  ((a + (b' + 1) + (c' + 1) : ℕ) : ℝ) / 2 := by
                rw [hq, hBC]
                have : ((a + (b' + 1) + (c' + 1) : ℕ) : ℝ) = ((b' + c' + a : ℕ) : ℝ) + 2 := by
                  push_cast; ring
                linarith
              linarith
            -- Case 2c: non-isotropic pair on (C, A) (swap A ↔ C)
            · by_cases h2CA : ∃ p ∈ stabSubmodule f, ∃ r ∈ stabSubmodule f,
                  phaseB p = 0 ∧ phaseB r = 0 ∧ sympForm (phaseC p) (phaseC r) = 1
              · obtain ⟨p, hp, r, hr, hpB, hrB, hωC⟩ := h2CA
                have hc_ne : c ≠ 0 := by
                  intro hc0; subst hc0
                  simp [sympForm, bitDot] at hωC
                have ha_ne : a ≠ 0 := by
                  intro ha0; subst ha0
                  have hiso := stabSubmodule_isIsotropic hf0 p hp r hr
                  rw [sympForm_tri, hωC] at hiso
                  have hA0 : sympForm (phaseA p) (phaseA r) = 0 := by simp [sympForm, bitDot]
                  have hB0 : sympForm (phaseB p) (phaseB r) = 0 := by simp [hpB, hrB, sympForm, bitDot]
                  rw [hA0, hB0, add_zero, zero_add] at hiso
                  exact one_ne_zero hiso
                obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
                obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
                let e := (cycleABCEquiv (c' + 1) (a' + 1) b).symm
                have hsite : ∀ i, triSite C A B i = triSite A B C (e i) := by
                  intro i; rcases i with k | (i | j) <;> rfl
                obtain ⟨hobj, hne', hmem', hrk'⟩ := reindex_tri_props e hsite f
                let f' : (TriIdx (c' + 1) (a' + 1) b → ZMod 2) → ℂ := fun x => f (x ∘ e.symm)
                have hp' : (p.1 ∘ e, p.2 ∘ e) ∈ stabSubmodule f' := (hmem' p).mpr hp
                have hr' : (r.1 ∘ e, r.2 ∘ e) ∈ stabSubmodule f' := (hmem' r).mpr hr
                obtain ⟨g, hg0, hgrk, hgprice⟩ := case2_pairAB q C A B (hne'.mpr hf0)
                  (by rw [hrk', hrk]; omega) hp' hr' hpB hrB hωC
                have hih := ih c' a' b (by omega) C A B hCA hAB hBC g hg0 hgrk
                rw [← hobj]
                have hcost : ((c' + a' + b : ℕ) : ℝ) / 2 + q.d C A =
                    (((a' + 1) + b + (c' + 1) : ℕ) : ℝ) / 2 := by
                  rw [hq, hCA]
                  have : (((a' + 1) + b + (c' + 1) : ℕ) : ℝ) = ((c' + a' + b : ℕ) : ℝ) + 2 := by
                    push_cast; ring
                  linarith
                linarith
              -- Case 3: Purely tripartite!
              · apply case3_pure_tripartite q hq A B C hAB hBC hCA hf0 hrk
                · intro p hp hpB hpC
                  by_contra hp0
                  have hpA : phaseA p ≠ 0 := by
                    intro hA; apply hp0; rw [← mkPhase_eta p, hA, hpB, hpC]; ext i <;> rcases i with i | (j | k) <;> rfl
                  exact h1A ⟨p, hp, hpA, hpB, hpC⟩
                · intro p hp hpA hpC
                  by_contra hp0
                  have hpB : phaseB p ≠ 0 := by
                    intro hB; apply hp0; rw [← mkPhase_eta p, hpA, hB, hpC]; ext i <;> rcases i with i | (j | k) <;> rfl
                  exact h1B ⟨p, hp, hpB, hpA, hpC⟩
                · intro p hp hpA hpB
                  by_contra hp0
                  have hpC : phaseC p ≠ 0 := by
                    intro hC; apply hp0; rw [← mkPhase_eta p, hpA, hpB, hC]; ext i <;> rcases i with i | (j | k) <;> rfl
                  exact h1C ⟨p, hp, hpC, hpA, hpB⟩
                · intro p hp r hr hpC hrC
                  exact (zmod2_eq_zero_or_one _).resolve_right (fun h1 => h2AB ⟨p, hp, r, hr, hpC, hrC, h1⟩)
                · intro p hp r hr hpA hrA
                  exact (zmod2_eq_zero_or_one _).resolve_right (fun h1 => h2BC ⟨p, hp, r, hr, hpA, hrA, h1⟩)
                · intro p hp r hr hpB hrB
                  exact (zmod2_eq_zero_or_one _).resolve_right (fun h1 => h2CA ⟨p, hp, r, hr, hpB, hrB, h1⟩)

/-- Main tripartite stabilizer upper bound: every stabilizer state on `(a, b, c)` qubits
at the vertices of a unit equilateral triangle has spectral log-price at most `(a + b + c) / 2`. -/
theorem tripartite_stab_price_le (q : Price ℂ Plane) (hq : q.d = dist)
    (A B C : Plane) (hAB : dist A B = 1) (hBC : dist B C = 1) (hCA : dist C A = 1)
    {a b c : ℕ} {f : (TriIdx a b c → ZMod 2) → ℂ} (hf : IsStabOn f) :
    q (Raw.of (triLayout A B C a b c) f).obj ≤ ((a + b + c : ℕ) : ℝ) / 2 := by
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : (Raw.of (triLayout A B C a b c) (0 : (TriIdx a b c → ZMod 2) → ℂ)).obj = 0 :=
      (Raw.obj_zero (r := Raw.of (triLayout A B C a b c) 0)).mpr rfl
    rw [h0, q.zero]
    positivity
  · have hrk : Module.finrank (ZMod 2) (stabSubmodule f) = a + b + c := by
      have := stabSubmodule_finrank_of_isStabOn hf0 hf
      rwa [card_triIdx] at this
    exact tripartite_lagrangian_price_le q hq (a + b + c) a b c le_rfl A B C hAB hBC hCA f hf0 hrk

end MagicStateRank

end
