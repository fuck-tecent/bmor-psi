import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Compiler
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- MumfordTate.L.Tape
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker

variable {K L X Y : Type}

def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i

def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)

def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x

def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0

structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K

namespace Tape

variable (t : Tape K)

def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩

abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)

@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl

variable [Ring K]

def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)

def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F

def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages

end Tape

def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K

def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)

variable [Ring K] [Ring L] (f : K →+* L)

theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]

theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _

theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f

theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]

theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]

namespace Tape

variable (t : Tape K)

theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl

theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl

theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]

theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)

end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- Compiler.Actions
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker
open MumfordTate.L (msteps)

variable {S B U V T : Type}

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem one [DecidableEq (S × V)] (i : S) (x : V → R) :
    Plays 1 i x i x := by
  classical
  intro k u
  by_cases e : i = k <;>
    simp [Matrix.one_apply, e]

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, ite_false] using h k u

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) R} {k : S} {z : T → R}
    (h : Plays A i x j y) (g : Plays D j y k z) :
    Plays (A * D) i x k z := by
  classical
  intro l t
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using g l t

theorem of_block (M : Matrix V U R)
    (diag : ∀ v u, A (i,v) (j,u) = M v u)
    (zero : ∀ k, j ≠ k → ∀ v u, A (i,v) (k,u) = 0)
    (act : x ᵥ* M = y) :
    Plays A i x j y := by
  intro k u
  split_ifs with h
  · subst k
    simp only [diag]
    exact congrFun act u
  · simp only [zero k h, mul_zero, Finset.sum_const_zero]

theorem lift {S' : Type} (h : Plays A i x j y)
    (f : S → S') (hf : Function.Injective f)
    {C : Matrix (S' × V) (S' × U) R}
    (diag : ∀ k v u, C (f i,v) (f k,u) = A (i,v) (k,u))
    (zero : ∀ k ∉ Set.range f, ∀ v u, C (f i,v) (k,u) = 0) :
    Plays C (f i) x (f j) y := by
  intro k u
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    classical
    simp only [diag, h.coeff]
    split_ifs <;> grind
  · have : f j ≠ k := fun h => hk ⟨j, h⟩
    simp only [zero k hk, mul_zero, Finset.sum_const_zero, ite_eq_right this]

theorem kron [DecidableEq S] (i : S) (M : Matrix V U R) (act : x ᵥ* M = y) :
    Plays ((1 : Matrix S S R) ⊗ₖ M) i x i y :=
  of_block M (by simp [Matrix.kroneckerMap_apply])
    (by intro k h; simp [Matrix.kroneckerMap_apply, h]) act

end Plays

section Chain

variable [Fintype S]
  {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (S × X 0)]

theorem plays_msteps_cmd
    {K : Type} [Semiring K] {H M R W : Type}
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) K}
    {c : ℕ → Cmd M R W} {r : R → (H → K) → K} {w : W → H → K}
    {a : ℕ → K} {n : ℕ} {s : S}
    {e : ∀ i, (H → K) × (M → K) → X i → K}
    (h : ∀ i < n, ∀ y m, Plays (A i) s (e (i+1) (y,m)) s
      (e i ((c i).act r w (a i) y m))) (y m) :
    Plays (msteps (V := fun i => S × X i) A n)
      s (e n (y,m)) s (e 0 (Cmd.exec c r w a n y m)) := by
  induction n generalizing y m with
  | zero =>
    rw [msteps, Cmd.exec]
    exact Plays.one _ _
  | succ n ih =>
    rw [msteps, Cmd.exec]
    exact (h n (Nat.lt_succ_self n) y m).mul
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ _)

end Chain

section Reads

variable [Fintype S]
  {Y M : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Fintype (M i)]
  [DecidableEq (S × Y 0 × M 0)]

theorem reads_msteps_cmd
    {H R W : Type}
    {A : ∀ i, Matrix (S × Y (i+1) × M (i+1)) (S × Y i × M i) ℂ}
    {c : ℕ → Cmd (B ⊕ H) R W} {r : R → (H → ℂ) → ℂ} {w : W → H → ℂ}
    {a : ℕ → ℂ} {n : ℕ} {s : S} {z : B → ℂ}
    {b : ∀ i, Y i → H →₀ ℕ} {d : ∀ i, M i → B ⊕ H →₀ ℕ}
    (h : ∀ i < n, ∀ y m,
      let p := (c i).act r w (a i) y m
      Plays (A i) s (ev₂ (b (i+1)) (d (i+1)) y m) s (ev₂ (b i) (d i) p.1 p.2))
    (act : ∀ y x t, Cmd.exec c r w a n y (Sum.elim x t) =
      (t, Sum.elim (x - z) y)) :
    Reads (msteps (V := fun i => S × Y i × M i) A n)
      (b n) (d n) (b 0) (d 0) s z := by
  intro y x t
  have := plays_msteps_cmd (X := fun i => Y i × M i) (c := c) (r := r) (w := w)
    (a := a) (e := fun i p => ev₂ (b i) (d i) p.1 p.2) h y (Sum.elim x t)
  rw [act] at this
  exact this

end Reads

section Poly

variable {σ τ : Type} {n d : ℕ}
open PolyAction

theorem Spans.mono {a : U → σ →₀ ℕ} (h : Spans d a) (le : n ≤ d) :
    Spans n a := fun m hm => h m (hm.trans le)

theorem Spans.mon (le : n ≤ d) : Spans n (Mon.val (σ := σ) (d := d)) :=
  fun m hm => ⟨⟨m, hm.trans le⟩, rfl⟩

theorem BoundedDeg.mono {a : U → σ →₀ ℕ} (h : BoundedDeg d a) (le : d ≤ n) :
    BoundedDeg n a := fun i => (h i).trans le

theorem BoundedDeg.mon (le : d ≤ n) : BoundedDeg n (Mon.val (σ := σ) (d := d)) :=
  fun i => i.le.trans le

theorem ev₂_mon {K : Type} [CommMonoid K] (y : σ → K) (m : τ → K)
    (i : Mon σ n × Mon τ d) :
    ev₂ Mon.val Mon.val y m i = evalVec n y i.1 * evalVec d m i.2 := rfl

end Poly

structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

instance b14KernelfinTag {B V U : Type} (x : Kernel B V U) : Fintype x.Tag := x.finTag

def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)

variable {W : S → B → ℂ} {K : Kernel B V U}

def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩

theorem Expansion.expands (E : Expansion W V U) :
    Expands W E.kernel E.mat :=
  ⟨E.aux, E.respect, fun _ _ _ _ => rfl⟩

namespace Kernel

def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d

def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag

theorem LowDeg.mono {n m : ℕ} (h : K.LowDeg n) (le : n ≤ m) : K.LowDeg m :=
  fun t v u => (h t v u).trans le

def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2

@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _

theorem LowDeg.mul [Fintype U] {L : Kernel B U T} {m n : ℕ}
    (h : K.LowDeg m) (g : L.LowDeg n) :
    (K.mul L).LowDeg (m+n) := by
  rintro ⟨t, s⟩ v u
  change ((K.ker t * L.ker s) v u).totalDegree ≤ m+n
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  exact fun i _ => (MvPolynomial.totalDegree_mul ..).trans
    (Nat.add_le_add (h t v i) (g s i u))

def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p

@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit

def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)

@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _

theorem constant_lowDeg (B : Type) (M : Matrix V U ℂ) :
    (constant B M).LowDeg 0 := by
  intro _ i j
  exact le_of_eq (MvPolynomial.totalDegree_C _)

end Kernel

namespace Expands
variable {A : Matrix (S × V) (S × U) ℂ}

theorem expansion (h : Expands W K A) :
    ∃ E : Expansion W V U, E.mat = A ∧ E.kernel = K := by
  obtain ⟨aux, h, g⟩ := h
  refine ⟨⟨_,aux,h,K.ker⟩, ?_, rfl⟩
  ext ⟨i, v⟩ ⟨j, u⟩
  exact (g i j v u).symm

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) ℂ} {L : Kernel B U T}
    (h : Expands W K A) (g : Expands W L D) :
    Expands W (K.mul L) (A * D) := by
  obtain ⟨a, ra, ha⟩ := h
  obtain ⟨d, rd, hd⟩ := g
  refine ⟨fun t => a t.1 * d t.2, ?_, ?_⟩
  · rintro ⟨t, s⟩ i j h
    change (a t * d s) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ra t i l (left_ne_zero_of_mul h)).trans
      (rd s l j (right_ne_zero_of_mul h))
  intro i j v u
  change _ = ∑ t : K.Tag × L.Tag, (a t.1 * d t.2) i j *
    MvPolynomial.eval (W i) ((K.ker t.1 * L.ker t.2) v u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ha, hd, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul_sum]

  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases e : a t i l = 0
  · simp only [e, zero_mul]
  · rw [← ra t i l e]
    ring

theorem single (p : Matrix V U (MvPolynomial B ℂ)) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j)
    (eq : ∀ i j v u, A (i, v) (j, u) = a i j * MvPolynomial.eval (W i) (p v u)) :
    Expands W (Kernel.single p) A := by
  refine ⟨fun _ => a, fun _ => ha, fun i j v u => ?_⟩
  rw [eq]
  change _ = ∑ _ : Unit, a i j * MvPolynomial.eval (W i) (p v u)
  simp

theorem kron (M : Matrix V U ℂ) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j) :
    Expands W (Kernel.constant B M) (a ⊗ₖ M) :=
  single _ a ha (by simp [Matrix.kroneckerMap_apply])

theorem one [DecidableEq V] [DecidableEq (S × V)] :
    Expands W (Kernel.constant B (1 : Matrix V V ℂ)) 1 := by
  classical
  apply single _ (1 : Matrix S S ℂ)
  · simp +contextual [Matrix.one_apply]
  intro i j v u
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Expands

section Family

variable {X : Type} [Fintype X] {F : X → Kernel B V U}

def Kernel.union (F : X → Kernel B V U) : Kernel B V U where
  Tag := Σ x, (F x).Tag
  ker t := (F t.1).ker t.2

theorem Kernel.size_union (F : X → Kernel B V U) :
    (union F).size = ∑ x, (F x).size := Fintype.card_sigma

theorem Kernel.lowDeg_union {d : ℕ} (h : ∀ x, (F x).LowDeg d) :
    (Kernel.union F).LowDeg d := fun t => h t.1 t.2

theorem Expands.sum {A : X → Matrix (S × V) (S × U) ℂ}
    (h : ∀ x, Expands W (F x) (A x)) :
    Expands W (Kernel.union F) (∑ x, A x) := by
  choose a ha he using h
  refine ⟨fun t => a t.1 t.2, fun t => ha t.1 t.2, fun i j v u => ?_⟩
  change _ = ∑ t : Σ x, (F x).Tag, a t.1 t.2 i j *
    MvPolynomial.eval (W i) ((F t.1).ker t.2 v u)
  simp only [Fintype.sum_sigma, Matrix.sum_apply, he]

theorem Expands.zero : Expands W K 0 :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem Expands.union {x : X} {A : Matrix (S × V) (S × U) ℂ}
    (h : Expands W (F x) A) :
    Expands W (Kernel.union F) A := by
  classical
  have g (y : X) : Expands W (F y) (if x = y then A else 0) := by
    split
    · subst y; exact h
    · exact .zero
  simpa using Expands.sum g

end Family

section Chain

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]

def Kernel.chain (f : ∀ i, Kernel B (X (i+1)) (X i)) : ∀ n, Kernel B (X n) (X 0)
  | 0 => Kernel.constant B 1
  | n+1 => (f n).mul (chain f n)

variable {f : ∀ i, Kernel B (X (i+1)) (X i)}

theorem Kernel.chain_lowDeg {d n : ℕ} (h : ∀ i < n, (f i).LowDeg d) :
    (chain f n).LowDeg (n * d) := by
  induction n with
  | zero => rw [chain, zero_mul]; exact constant_lowDeg _ _
  | succ n ih =>
    rw [chain, Nat.succ_mul, Nat.add_comm (n * d)]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem Kernel.size_chain (f : ∀ i, Kernel B (X (i+1)) (X i)) (n : ℕ) :
    (chain f n).size = ∏ i ∈ Finset.range n, (f i).size := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, size_mul, ih, Finset.prod_range_succ, Nat.mul_comm]

theorem Kernel.size_chain_le {n : ℕ} {h : ℝ} (g : ∀ i < n, ((f i).size : ℝ) ≤ Real.exp h) :
    ((chain f n).size : ℝ) ≤ Real.exp (n * h) := by
  rw [size_chain, Nat.cast_prod, Real.exp_nat_mul]
  exact le_trans (Finset.prod_le_prod₀ (by intros; positivity)
    (fun i hi => g i (Finset.mem_range.mp hi))) (by simp)

theorem expands_msteps [Fintype S] [DecidableEq (S × X 0)]
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) ℂ} {n : ℕ}
    (h : ∀ i < n, Expands W (f i) (A i)) :
    Expands W (Kernel.chain f n) (msteps (V := fun i => S × X i) A n) := by
  induction n with
  | zero => rw [Kernel.chain, msteps]; exact .one
  | succ n ih =>
    rw [Kernel.chain, msteps]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

end Chain

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- Compiler.Packing
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open scoped Kronecker

variable {K X B W : Type}

section Warp
variable {A C A' C' : Type} [Fintype A] [Fintype C] [Semiring K]

def warp (L : Matrix C' C K) (R : Matrix A A' K)
    (T : Matrix (C × B) (A × W) K) :
    Matrix (C' × B) (A' × W) K :=
  Matrix.of fun cb aw =>
    ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1

variable (L : Matrix C' C K) (R : Matrix A A' K)
  (T : Matrix (C × B) (A × W) K)

theorem warp_apply (cb aw) :
    warp L R T cb aw =
      ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1 := rfl

theorem warp_eq_kron [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] :
    warp L R T =
      (L ⊗ₖ (1 : Matrix B B K)) * T * (R ⊗ₖ (1 : Matrix W W K)) := by
  ext ⟨c,b⟩ ⟨a,w⟩
  rw [Matrix.mul_assoc]
  simp [warp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Finset.mul_sum, mul_assoc]

theorem map_warp {K' : Type} [Semiring K'] (f : K →+* K') :
    (warp L R T).map f = warp (L.map f) (R.map f) (T.map f) := by
  ext
  simp [warp_apply]

def cut (b : B) (w : W) {U V : Type}
    (T : Matrix (U × B) (V × W) K) : Matrix U V K :=
  T.submatrix (fun i => (i,b)) (fun j => (j,w))

theorem cut_warp (b : B) (w : W) :
    cut b w (warp L R T) = L * cut b w T * R := by
  ext
  rw [Matrix.mul_assoc]
  simp only [cut, Matrix.submatrix_apply, warp_apply, Matrix.mul_apply, Finset.mul_sum,
    mul_assoc]

omit [Semiring K] [Fintype A] [Fintype C] in
theorem eq_of_cut_eq {T U : Matrix (C × B) (A × W) K}
    (h : ∀ b w, cut b w T = cut b w U) : T = U := by
  ext ⟨i,b⟩ ⟨j,w⟩
  exact congrFun (congrFun (h b w) i) j

theorem warp_one [DecidableEq A] [DecidableEq C] :
    warp 1 1 T = T :=
  eq_of_cut_eq (by simp [cut_warp])

theorem warp_warp {A'' C'' : Type} [Fintype A'] [Fintype C']
    (L' : Matrix C'' C' K) (R' : Matrix A' A'' K) :
    warp L' R' (warp L R T) = warp (L' * L) (R * R') T :=
  eq_of_cut_eq (by simp only [cut_warp, Matrix.mul_assoc, implies_true])

theorem warp_pick [DecidableEq A] [DecidableEq C]
    (f : C' → C) (g : A' → A) :
    warp (Matrix.of fun i j => if f i = j then 1 else 0)
      (Matrix.of fun i j => if i = g j then 1 else 0) T =
      T.submatrix (Prod.map f id) (Prod.map g id) := by
  ext cb aw
  simp [warp_apply, ite_mul, mul_ite, Prod.map]

end Warp

section Stack
variable {A C : Type}

def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)

variable [DecidableEq X]

def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)

theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _

theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf

def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _

theorem cut_stack [Zero K] (b : B) (w : W) (T : X → Matrix (C × B) (A × W) K) :
    cut b w (stack T) = stackWire (fun x => cut b w (T x)) := by
  ext xc ya
  simp only [cut, Matrix.submatrix_apply, stack_apply, stackWire_apply]

variable [Semiring K] [Fintype X] {A' C' : Type}

theorem stackWire_mul [Fintype C] (L : X → Matrix C' C K) (D : X → Matrix C A K) :
    stackWire (fun x => L x * D x) = stackWire L * stackWire D := by
  simp only [stackWire, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_warp [Fintype C] [Fintype A]
    (L : X → Matrix C' C K) (R : X → Matrix A A' K)
    (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => warp (L x) (R x) (T x)) =
      warp (stackWire L) (stackWire R) (stack T) :=
  eq_of_cut_eq (by simp only [cut_stack, cut_warp, stackWire_mul, implies_true])

end Stack

section Slots
variable {S : Type} [Fintype S] {A C M N : S → Type}

def parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((∀ i, C i) × (∀ i, N i)) ((∀ i, A i) × (∀ i, M i)) K :=
  (piKronecker T).submatrix (Equiv.arrowProdEquivProdArrow ..).symm
    (Equiv.arrowProdEquivProdArrow ..).symm

theorem parallel_apply [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (cb aw) :
    parallel T cb aw = ∏ i, T i (cb.1 i, cb.2 i) (aw.1 i, aw.2 i) := rfl

theorem cut_parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (b : ∀ i, N i) (w : ∀ i, M i) :
    cut b w (parallel T) = piKronecker (fun i => cut (b i) (w i) (T i)) := rfl

variable [DecidableEq X]

def mount [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((X × (∀ i, C i)) × (∀ i, N i))
      ((X × (∀ i, A i)) × (∀ i, M i)) K :=
  stack (fun x => parallel (T x))

theorem mount_apply [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) (cb aw) :
    mount T cb aw = if cb.1.1 = aw.1.1 then
      ∏ i, T cb.1.1 i (cb.1.2 i, cb.2 i) (aw.1.2 i, aw.2 i) else 0 :=
  stack_apply _ _ _

theorem map_mount {K' : Type} [CommSemiring K] [CommSemiring K'] (f : K →+* K')
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    (mount T).map f = mount (fun x i => (T x i).map f) := by
  ext cb aw
  simp [mount_apply, apply_ite f]

end Slots

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- Tensor.Sensor.Gate
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

instance b14PortsfinA (x : Ports) : Fintype x.A := x.finA
instance b14PortsfinW (x : Ports) : Fintype x.W := x.finW
instance b14PortsfinC (x : Ports) : Fintype x.C := x.finC
instance b14PortsfinB (x : Ports) : Fintype x.B := x.finB

abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K

def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

instance b14TargetfinI (x : Target) : Fintype x.I := x.finI
instance b14TargetfinX (x : Target) : Fintype x.X := x.finX
instance b14TargetfinY (x : Target) : Fintype x.Y := x.finY
instance b14TargetfinZ (x : Target) : Fintype x.Z := x.finZ

namespace Target

variable (t : Target)

abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)
def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)

def M : ℝ := t.bitX + t.bitY
def N : ℝ := t.bitI + t.M

def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

instance b14CellShapefinP (x : CellShape) : Fintype x.P := x.finP
instance b14CellShapefinU (x : CellShape) : Fintype x.U := x.finU
instance b14CellShapefinV (x : CellShape) : Fintype x.V := x.finV

def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

-- Shared.ZariskiCurve
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {K ι : Type*} [Field K]

def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)

theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

open MvPolynomial

theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl

theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)

theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl

theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]

theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)

theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)

theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]

theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]

theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx

variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn

lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)

end OAI.NumberTheory.Transcendence
end
end
end
