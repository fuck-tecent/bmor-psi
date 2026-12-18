import Conjectures.BenGreen.SumOfCubes.SquareZero

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the solution of Green problem 26 by @LearnChtholly.
Source https://github.com/lefttosolve2/open-math-agents
proofs/Green26.green_26.variants.open.lean
Git blob 2111a7ae2c978fd4cc24193134fd0effa2266b5b
Changes for this submission include modularization, toolchain compatibility edits,
and an explicit construction of the selected summands in the final theorem.
-/
noncomputable section
open scoped BigOperators Classical Matrix Pointwise
namespace z145
section Lemma4
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
structure z4 (R : Type*) [CommRing R] where
  bound : ℕ
  idx : ℕ → Type
  [fin : ∀ i, Fintype (idx i)]
  [dec : ∀ i, DecidableEq (idx i)]
  idx_empty : ∀ i > bound, IsEmpty (idx i)
  d : ∀ i, Matrix (idx (i + 1)) (idx i) R
  d_sq : ∀ i, d (i + 1) * d i = 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance {R : Type*} [CommRing R] (C : z4 R) (i : ℕ) : Fintype (C.idx i) := C.fin i
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance {R : Type*} [CommRing R] (C : z4 R) (i : ℕ) : DecidableEq (C.idx i) := C.dec i
namespace z4
section BasicComplex
variable {R S : Type*} [CommRing R] [CommRing S]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma matrix_map_mul {α β γ : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (B : Matrix β γ R) :
    A.map φ * B.map φ = (A * B).map φ := by
  ext r c
  simp [Matrix.mul_apply, map_sum, map_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z217 {α β : Type*} [Fintype β]
    (φ : R →+* S) (A : Matrix α β R) (v : β → R) :
    A.map φ *ᵥ (fun b => φ (v b)) = fun a => φ ((A *ᵥ v) a) := by
  ext a
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def map (φ : R →+* S) (C : z4 R) : z4 S where
  bound := C.bound
  idx := C.idx
  fin := C.fin
  dec := C.dec
  idx_empty := C.idx_empty
  d i := (C.d i).map φ
  d_sq i := by
    rw [matrix_map_mul, C.d_sq i]
    ext r c; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def IsBdry (C : z4 R) : (k : ℕ) → (C.idx k → R) → Prop
  | 0, x => x = 0
  | k + 1, x => ∃ y : C.idx k → R, C.d k *ᵥ y = x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z45 (C : z4 R) (k : ℕ) : Prop :=
  ∃ x : C.idx k → R, C.d k *ᵥ x = 0 ∧ ¬ C.IsBdry k x
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z279 (C : z4 R) (k : ℕ) : C.IsBdry k 0 := by
  cases k with
  | zero => rfl
  | succ k => exact ⟨0, Matrix.mulVec_zero _⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma isBdry_add (C : z4 R) {k : ℕ} {x y : C.idx k → R}
    (hx : C.IsBdry k x) (hy : C.IsBdry k y) : C.IsBdry k (x + y) := by
  cases k with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    simp [IsBdry, hx, hy]
  | succ k =>
    rcases hx with ⟨ux, rfl⟩
    rcases hy with ⟨uy, rfl⟩
    exact ⟨ux + uy, Matrix.mulVec_add _ ux uy⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def totalRank (C : z4 R) : ℕ :=
  ∑ i ∈ Finset.range (C.bound + 1), Fintype.card (C.idx i)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z280 {C₁ C₂ : z4 R}
    (hidx : C₁.idx = C₂.idx)
    (hd : ∀ i r c, C₁.d i (hidx ▸ r) (hidx ▸ c) = C₂.d i r c)
    {k : ℕ} :
    C₁.z45 k ↔ C₂.z45 k := by
  cases C₁ with
  | @mk b1 idx1 fin1 dec1 e1 d1 sq1 =>
  cases C₂ with
  | @mk b2 idx2 fin2 dec2 e2 d2 sq2 =>
  dsimp only at hidx hd
  subst hidx
  have hfin : fin1 = fin2 := funext fun i => Subsingleton.elim _ _
  subst hfin
  have hdec : dec1 = dec2 := funext fun i => Subsingleton.elim _ _
  subst hdec
  have hd' : ∀ i, d1 i = d2 i := fun i => by ext r c; exact hd i r c
  have hmul : ∀ i (v : idx1 i → R), d1 i *ᵥ v = d2 i *ᵥ v := fun i v => by rw [hd' i]
  have hbdry : ∀ (k : ℕ) (x : idx1 k → R),
      IsBdry ⟨b1, idx1, e1, d1, sq1⟩ k x ↔ IsBdry ⟨b2, idx1, e2, d2, sq2⟩ k x := by
    intro k x
    cases k with
    | zero => rfl
    | succ k => simp only [IsBdry, hmul]
  simp only [z45, hmul, hbdry]
end BasicComplex
section SchurElim
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def elimKeep (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (i : ℕ) (x : idx i) : Prop :=
  (∀ h : i = i₀, h ▸ x ≠ b₀) ∧ (∀ h : i = i₀ + 1, h ▸ x ≠ a₀)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
abbrev elimIdx (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (i : ℕ) : Type :=
  { x : C.idx i // elimKeep C.idx i₀ a₀ b₀ i x }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z157 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀) (x : idx i₀) :
    elimKeep idx i₀ a₀ b₀ i₀ x ↔ x ≠ b₀ := by
  constructor
  · intro h; exact h.1 rfl
  · intro hx
    refine ⟨fun h => ?_, fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_self i₀))⟩
    cases h; exact hx
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z99 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    (x : idx (i₀ + 1)) :
    elimKeep idx i₀ a₀ b₀ (i₀ + 1) x ↔ x ≠ a₀ := by
  constructor
  · intro h; exact h.2 rfl
  · intro hx
    refine ⟨fun h => absurd h (Nat.succ_ne_self i₀), fun h => ?_⟩
    cases h; exact hx
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z162 (idx : ℕ → Type) (i₀ : ℕ) (a₀ : idx (i₀ + 1)) (b₀ : idx i₀)
    {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1) (x : idx i) :
    elimKeep idx i₀ a₀ b₀ i x :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z50 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx i₀ → R) :
    ∑ x : C.idx i₀, f x = f b₀ + ∑ x : elimIdx C i₀ a₀ b₀ i₀, f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (z157 C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(z157 C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z57 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (f : C.idx (i₀ + 1) → R) :
    ∑ x : C.idx (i₀ + 1), f x = f a₀ + ∑ x : elimIdx C i₀ a₀ b₀ (i₀ + 1), f x.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  refine Finset.sum_bij
    (fun x hx => ⟨x, (z99 C.idx i₀ a₀ b₀ x).mpr (Finset.mem_erase.mp hx).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨(z99 C.idx i₀ a₀ b₀ x.1).mp x.2,
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z138 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) {i : ℕ} (h1 : i ≠ i₀) (h2 : i ≠ i₀ + 1)
    (f : C.idx i → R) :
    ∑ x : elimIdx C i₀ a₀ b₀ i, f x.1 = ∑ x : C.idx i, f x := by
  refine Finset.sum_nbij' (fun x => x.1)
    (fun x => ⟨x, z162 C.idx i₀ a₀ b₀ h1 h2 x⟩) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def elimDiff (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (i : ℕ) :
    Matrix (elimIdx C i₀ a₀ b₀ (i + 1)) (elimIdx C i₀ a₀ b₀ i) R :=
  fun r c =>
    if h : i = i₀ then
      let r' : C.idx (i₀ + 1) := (congrArg (· + 1) h) ▸ r.1
      let c' : C.idx i₀ := h ▸ c.1
      C.d i₀ r' c' - C.d i₀ r' b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c'
    else
      C.d i r.1 c.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z158 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) (c : elimIdx C i₀ a₀ b₀ i₀) :
    elimDiff C i₀ a₀ b₀ u i₀ r c =
      C.d i₀ r.1 c.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * C.d i₀ a₀ c.1 := by
  simp [elimDiff]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z70 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) {i : ℕ} (hi : i ≠ i₀)
    (r : elimIdx C i₀ a₀ b₀ (i + 1)) (c : elimIdx C i₀ a₀ b₀ i) :
    elimDiff C i₀ a₀ b₀ u i r c = C.d i r.1 c.1 := by
  simp [elimDiff, hi]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def elim (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) : z4 R where
  bound := C.bound
  idx i := elimIdx C i₀ a₀ b₀ i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun x => (C.idx_empty i hi).false x.1⟩
  d := elimDiff C i₀ a₀ b₀ u
  d_sq i := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases h1 : i = i₀
    · subst h1
      have hne : i + 1 ≠ i := Nat.succ_ne_self i
      have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
        rw [C.d_sq i]; rfl
      have hsq2 : (C.d (i + 1) * C.d i) r.1 b₀ = 0 := by
        rw [C.d_sq i]; rfl
      rw [Matrix.mul_apply, z57 C i a₀ b₀] at hsq1 hsq2
      rw [hu] at hsq2
      have hterm : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          elimDiff C i a₀ b₀ u (i + 1) r a * elimDiff C i a₀ b₀ u i a c =
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 c.1) -
          (∑ a : elimIdx C i a₀ b₀ (i + 1), C.d (i + 1) r.1 a.1 * C.d i a.1 b₀) *
            ((↑u⁻¹ : R) * C.d i a₀ c.1) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [z70 C i a₀ b₀ u hne, z158]
        ring
      rw [hterm]
      have hsum1 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 c.1 = -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) :=
        eq_neg_of_add_eq_zero_right hsq1
      have hsum2 : ∑ a : elimIdx C i a₀ b₀ (i + 1),
          C.d (i + 1) r.1 a.1 * C.d i a.1 b₀ = -(C.d (i + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq2
      rw [hsum1, hsum2]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc -(C.d (i + 1) r.1 a₀ * C.d i a₀ c.1) -
            -(C.d (i + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * C.d i a₀ c.1)
          = C.d (i + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * C.d i a₀ c.1 - C.d i a₀ c.1) := by ring
        _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
    · by_cases h2 : i + 1 = i₀
      · subst h2
        have hsq1 : (C.d (i + 1) * C.d i) r.1 c.1 = 0 := by
          rw [C.d_sq i]; rfl
        have hsq2 : (C.d (i + 1) * C.d i) a₀ c.1 = 0 := by
          rw [C.d_sq i]; rfl
        rw [Matrix.mul_apply, z50 C (i + 1) a₀ b₀] at hsq1 hsq2
        rw [hu] at hsq2
        have hterm : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            elimDiff C (i + 1) a₀ b₀ u (i + 1) r b * elimDiff C (i + 1) a₀ b₀ u i b c =
            (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1) -
            (C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R)) *
              (∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1), C.d (i + 1) a₀ b.1 * C.d i b.1 c.1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [z158, z70 C (i + 1) a₀ b₀ u h1]
          ring
        rw [hterm]
        have hsum1 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) r.1 b.1 * C.d i b.1 c.1 = -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq1
        have hsum2 : ∑ b : elimIdx C (i + 1) a₀ b₀ (i + 1),
            C.d (i + 1) a₀ b.1 * C.d i b.1 c.1 = -((u : R) * C.d i b₀ c.1) :=
          eq_neg_of_add_eq_zero_right hsq2
        rw [hsum1, hsum2]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc -(C.d (i + 1) r.1 b₀ * C.d i b₀ c.1) -
              C.d (i + 1) r.1 b₀ * (↑u⁻¹ : R) * -((u : R) * C.d i b₀ c.1)
            = C.d (i + 1) r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * C.d i b₀ c.1 - C.d i b₀ c.1) := by ring
          _ = 0 := by rw [huinv, one_mul, sub_self, mul_zero]
      · have h3 : i + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hsum : ∑ b : elimIdx C i₀ a₀ b₀ (i + 1),
            elimDiff C i₀ a₀ b₀ u (i + 1) r b * elimDiff C i₀ a₀ b₀ u i b c =
            ∑ b : C.idx (i + 1), C.d (i + 1) r.1 b * C.d i b c.1 := by
          trans (∑ b : elimIdx C i₀ a₀ b₀ (i + 1), C.d (i + 1) r.1 b.1 * C.d i b.1 c.1)
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [z70 C i₀ a₀ b₀ u h2, z70 C i₀ a₀ b₀ u h1]
          · exact z138 C i₀ a₀ b₀ h2 h3 (fun b => C.d (i + 1) r.1 b * C.d i b c.1)
        rw [hsum, ← Matrix.mul_apply, C.d_sq i]
        rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elim_totalRank_lt (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) :
    (C.elim i₀ a₀ b₀ u hu).totalRank < C.totalRank := by
  have hi0_le : i₀ + 1 ≤ C.bound := by
    by_contra hgt
    push_neg at hgt
    exact (C.idx_empty (i₀ + 1) hgt).false a₀
  have hmem : i₀ ∈ Finset.range (C.bound + 1) := Finset.mem_range.mpr (by omega)
  have hle : ∀ i ∈ Finset.range (C.bound + 1),
      Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i) ≤ Fintype.card (C.idx i) := fun i _ =>
    Fintype.card_subtype_le _
  have hlt : Fintype.card ((C.elim i₀ a₀ b₀ u hu).idx i₀) < Fintype.card (C.idx i₀) := by
    apply Fintype.card_subtype_lt
    intro hkeep
    exact (z157 C.idx i₀ a₀ b₀ b₀).mp hkeep rfl
  exact Finset.sum_lt_sum hle ⟨i₀, hmem, hlt⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def elimF (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (v : C.idx k → R) :
    elimIdx C i₀ a₀ b₀ k → R :=
  fun r =>
    if h : k = i₀ + 1 then
      v r.1 - C.d i₀ (h ▸ r.1) b₀ * (↑u⁻¹ : R) * v (h.symm ▸ a₀)
    else
      v r.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def elimG (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.idx k → R :=
  fun x =>
    if hk : elimKeep C.idx i₀ a₀ b₀ k x then
      w ⟨x, hk⟩
    else if h : k = i₀ then
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w (h.symm ▸ c)
    else
      0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z100 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (v : C.idx (i₀ + 1) → R) (r : elimIdx C i₀ a₀ b₀ (i₀ + 1)) :
    elimF C i₀ a₀ b₀ u (i₀ + 1) v r =
      v r.1 - C.d i₀ r.1 b₀ * (↑u⁻¹ : R) * v a₀ := by
  simp [elimF]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z94 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    {k : ℕ} (hk : k ≠ i₀ + 1) (v : C.idx k → R) (r : elimIdx C i₀ a₀ b₀ k) :
    elimF C i₀ a₀ b₀ u k v r = v r.1 := by
  simp [elimF, hk]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z77 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R)
    (x : C.idx k) (hx : elimKeep C.idx i₀ a₀ b₀ k x) :
    elimG C i₀ a₀ b₀ u k w x = w ⟨x, hx⟩ := by
  simp [elimG, hx]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimG_b0 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ i₀ → R) :
    elimG C i₀ a₀ b₀ u i₀ w b₀ =
      -(↑u⁻¹ : R) * ∑ c : elimIdx C i₀ a₀ b₀ i₀, C.d i₀ a₀ c.1 * w c := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ i₀ b₀ := fun h => (z157 C.idx i₀ a₀ b₀ b₀).mp h rfl
  simp [elimG, hnot]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimG_a0 (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (w : elimIdx C i₀ a₀ b₀ (i₀ + 1) → R) :
    elimG C i₀ a₀ b₀ u (i₀ + 1) w a₀ = 0 := by
  have hnot : ¬ elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a₀ :=
    fun h => (z99 C.idx i₀ a₀ b₀ a₀).mp h rfl
  simp [elimG, hnot]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimF_zero (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimF C i₀ a₀ b₀ u k 0 = 0 := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h; simp [z100]
  · simp [z94 C i₀ a₀ b₀ u h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimG_zero (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (k : ℕ) :
    elimG C i₀ a₀ b₀ u k 0 = 0 := by
  ext x
  simp only [elimG, Pi.zero_apply]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimF_elimG (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ)
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    elimF C i₀ a₀ b₀ u k (elimG C i₀ a₀ b₀ u k w) = w := by
  ext r
  by_cases h : k = i₀ + 1
  · subst h
    rw [z100, z77 _ _ _ _ _ _ _ r.1 r.2, elimG_a0, mul_zero, sub_zero]
  · rw [z94 _ _ _ _ _ h, z77 _ _ _ _ _ _ _ r.1 r.2]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimF_comm (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (v : C.idx k → R) :
    elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k v =
      elimF C i₀ a₀ b₀ u (k + 1) (C.d k *ᵥ v) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [z100, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      z50 C k a₀ b₀, z50 C k a₀ b₀, hu]
    have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
    have hsum : ∑ c : elimIdx C k a₀ b₀ k,
        elimDiff C k a₀ b₀ u k r c * elimF C k a₀ b₀ u k v c =
        (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
        C.d k r.1 b₀ * (↑u⁻¹ : R) *
          (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [z158, z94 _ _ _ _ _ hne]
      ring
    rw [hsum]
    have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
    calc (∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            (∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1)
        = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) +
          C.d k r.1 b₀ * (((↑u⁻¹ : R) * (u : R)) * v b₀ - v b₀) := by ring
      _ = (C.d k r.1 b₀ * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k r.1 c.1 * v c.1) -
          C.d k r.1 b₀ * (↑u⁻¹ : R) *
            ((u : R) * v b₀ + ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * v c.1) := by
          rw [huinv, one_mul, sub_self, mul_zero, add_zero]
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hne2 : i₀ + 1 + 1 ≠ i₀ + 1 := Nat.succ_ne_self (i₀ + 1)
      rw [z94 _ _ _ _ _ hne2, Matrix.mulVec, dotProduct,
        z57 C i₀ a₀ b₀]
      have hsq : (C.d (i₀ + 1) * C.d i₀) r.1 b₀ = 0 := by rw [C.d_sq i₀]; rfl
      rw [Matrix.mul_apply, z57 C i₀ a₀ b₀, hu] at hsq
      have hsum_sq : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀ = -(C.d (i₀ + 1) r.1 a₀ * (u : R)) :=
        eq_neg_of_add_eq_zero_right hsq
      have hterm : ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1),
          elimDiff C i₀ a₀ b₀ u (i₀ + 1) r a * elimF C i₀ a₀ b₀ u (i₀ + 1) v a =
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
          (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * C.d i₀ a.1 b₀) *
            ((↑u⁻¹ : R) * v a₀) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [z70 C i₀ a₀ b₀ u hne1, z100]
        ring
      rw [hterm, hsum_sq]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1) -
            -(C.d (i₀ + 1) r.1 a₀ * (u : R)) * ((↑u⁻¹ : R) * v a₀)
          = C.d (i₀ + 1) r.1 a₀ * (((u : R) * (↑u⁻¹ : R)) * v a₀) +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by ring
        _ = C.d (i₀ + 1) r.1 a₀ * v a₀ +
            ∑ a : elimIdx C i₀ a₀ b₀ (i₀ + 1), C.d (i₀ + 1) r.1 a.1 * v a.1 := by
            rw [huinv, one_mul]
    · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
      rw [z94 _ _ _ _ _ hne_succ, Matrix.mulVec, dotProduct]
      trans (∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r.1 c.1 * v c.1)
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [z70 C i₀ a₀ b₀ u h1, z94 _ _ _ _ _ h2]
      · exact z138 C i₀ a₀ b₀ h1 h2 (fun c => C.d k r.1 c * v c)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elimG_comm (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1))
    (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    (k : ℕ) (w : elimIdx C i₀ a₀ b₀ k → R) :
    C.d k *ᵥ elimG C i₀ a₀ b₀ u k w =
      elimG C i₀ a₀ b₀ u (k + 1) (elimDiff C i₀ a₀ b₀ u k *ᵥ w) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  by_cases h1 : k = i₀
  · subst h1
    rw [z50 C k a₀ b₀, elimG_b0]
    have hsum : ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * elimG C k a₀ b₀ u k w c.1 =
        ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c := by
      refine Finset.sum_congr rfl fun c _ => by rw [z77 _ _ _ _ _ _ _ c.1 c.2]
    rw [hsum]
    by_cases hra : r = a₀
    · rcases hra with rfl
      rw [elimG_a0, hu]
      have huinv : (u : R) * (↑u⁻¹ : R) = 1 := Units.mul_inv u
      calc (u : R) * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c) +
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c
          = (1 - (u : R) * (↑u⁻¹ : R)) *
            ∑ c : elimIdx C k r b₀ k, C.d k r c.1 * w c := by ring
        _ = 0 := by rw [huinv, sub_self, zero_mul]
    · have hkeep : elimKeep C.idx k a₀ b₀ (k + 1) r := (z99 C.idx k a₀ b₀ r).mpr hra
      rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      calc C.d k r b₀ * (-(↑u⁻¹ : R) * ∑ c : elimIdx C k a₀ b₀ k, C.d k a₀ c.1 * w c) +
            ∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c
          = (∑ c : elimIdx C k a₀ b₀ k, C.d k r c.1 * w c) -
            (∑ c : elimIdx C k a₀ b₀ k, C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c) := by
            have : ∀ c : elimIdx C k a₀ b₀ k,
                C.d k r b₀ * (↑u⁻¹ : R) * C.d k a₀ c.1 * w c =
                (C.d k r b₀ * (↑u⁻¹ : R)) * (C.d k a₀ c.1 * w c) := fun _ => by ring
            simp_rw [this, ← Finset.mul_sum]
            ring
        _ = ∑ c : elimIdx C k a₀ b₀ k,
            elimDiff C k a₀ b₀ u k ⟨r, hkeep⟩ c * w c := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [z158]
            ring
  · by_cases h2 : k = i₀ + 1
    · subst h2
      have hne1 : i₀ + 1 ≠ i₀ := Nat.succ_ne_self i₀
      have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1 + 1) r :=
        z162 C.idx i₀ a₀ b₀ (by omega) (by omega) r
      rw [z57 C i₀ a₀ b₀, elimG_a0, mul_zero, zero_add,
        z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [z77 _ _ _ _ _ _ _ a.1 a.2, z70 C i₀ a₀ b₀ u hne1]
    · have hsum_lhs : ∑ c : C.idx k, C.d k r c * elimG C i₀ a₀ b₀ u k w c =
          ∑ c : elimIdx C i₀ a₀ b₀ k, C.d k r c.1 * w c := by
        rw [← z138 C i₀ a₀ b₀ h1 h2]
        refine Finset.sum_congr rfl fun c _ => by rw [z77 _ _ _ _ _ _ _ c.1 c.2]
      rw [hsum_lhs]
      by_cases h3 : k + 1 = i₀
      · subst h3
        by_cases hrb : r = b₀
        · rcases hrb with rfl
          rw [elimG_b0]
          have hrhs : -(↑u⁻¹ : R) *
              ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                C.d (k + 1) a₀ c'.1 * (elimDiff C (k + 1) a₀ r u k *ᵥ w) c' =
              ∑ c : elimIdx C (k + 1) a₀ r k,
                (-(↑u⁻¹ : R) * ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
                  C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1) * w c := by
            simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [z70 C (k + 1) a₀ r u h1]
            ring
          rw [hrhs]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hsq : (C.d (k + 1) * C.d k) a₀ c.1 = 0 := by rw [C.d_sq k]; rfl
          rw [Matrix.mul_apply, z50 C (k + 1) a₀ r, hu] at hsq
          have hsum_sq : ∑ c' : elimIdx C (k + 1) a₀ r (k + 1),
              C.d (k + 1) a₀ c'.1 * C.d k c'.1 c.1 = -((u : R) * C.d k r c.1) :=
            eq_neg_of_add_eq_zero_right hsq
          rw [hsum_sq]
          have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
          calc C.d k r c.1 * w c
              = ((↑u⁻¹ : R) * (u : R)) * C.d k r c.1 * w c := by rw [huinv, one_mul]
            _ = (-(↑u⁻¹ : R) * -((u : R) * C.d k r c.1)) * w c := by ring
        · have hkeep : elimKeep C.idx (k + 1) a₀ b₀ (k + 1) r :=
            (z157 C.idx (k + 1) a₀ b₀ r).mpr hrb
          rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [z70 C (k + 1) a₀ b₀ u h1]
      · have hne_succ : k + 1 ≠ i₀ + 1 := fun h => h1 (Nat.succ.inj h)
        have hkeep : elimKeep C.idx i₀ a₀ b₀ (k + 1) r :=
          z162 C.idx i₀ a₀ b₀ h3 hne_succ r
        rw [z77 _ _ _ _ _ _ _ r hkeep, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [z70 C i₀ a₀ b₀ u h1]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z224 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R))
    {k : ℕ} {v : C.idx k → R} (hv : C.d k *ᵥ v = 0) :
    C.IsBdry k (v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v)) := by
  by_cases h1 : k = i₀
  · subst h1
    have heq : v - elimG C k a₀ b₀ u k (elimF C k a₀ b₀ u k v) = 0 := by
      ext x
      rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
      by_cases hxb : x = b₀
      · rcases hxb with rfl
        rw [elimG_b0]
        have h0 : (C.d k *ᵥ v) a₀ = 0 := by rw [hv]; rfl
        rw [Matrix.mulVec, dotProduct, z50 C k a₀ x, hu] at h0
        have hsum_v : ∑ c : elimIdx C k a₀ x k,
            C.d k a₀ c.1 * elimF C k a₀ x u k v c = -((u : R) * v x) := by
          trans (∑ c : elimIdx C k a₀ x k, C.d k a₀ c.1 * v c.1)
          · refine Finset.sum_congr rfl fun c _ => by rw [z94 _ _ _ _ _ hne]
          · exact eq_neg_of_add_eq_zero_right h0
        rw [hsum_v]
        have huinv : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
        calc v x = ((↑u⁻¹ : R) * (u : R)) * v x := by rw [huinv, one_mul]
          _ = -(↑u⁻¹ : R) * -((u : R) * v x) := by ring
      · have hkeep : elimKeep C.idx k a₀ b₀ k x := (z157 C.idx k a₀ b₀ x).mpr hxb
        rw [z77 _ _ _ _ _ _ _ x hkeep, z94 _ _ _ _ _ hne]
    rw [heq]
    exact C.z279 k
  · by_cases h2 : k = i₀ + 1
    · subst h2
      let y : C.idx i₀ → R := fun b => if b = b₀ then (↑u⁻¹ : R) * v a₀ else 0
      refine ⟨y, ?_⟩
      ext a
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b₀]
      · simp only [y, if_pos rfl, Pi.sub_apply]
        by_cases haa : a = a₀
        · rcases haa with rfl
          rw [elimG_a0, sub_zero, hu, ← mul_assoc, Units.mul_inv, one_mul]
        · have hkeep : elimKeep C.idx i₀ a₀ b₀ (i₀ + 1) a :=
            (z99 C.idx i₀ a₀ b₀ a).mpr haa
          rw [z77 _ _ _ _ _ _ _ a hkeep, z100]
          ring
      · intro b _ hb; simp [y, hb]
      · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
    · have heq : v - elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k v) = 0 := by
        ext x
        have hkeep : elimKeep C.idx i₀ a₀ b₀ k x := z162 C.idx i₀ a₀ b₀ h1 h2 x
        rw [Pi.sub_apply, Pi.zero_apply, z77 _ _ _ _ _ _ _ x hkeep,
          z94 _ _ _ _ _ h2, sub_self]
      rw [heq]
      exact C.z279 k
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z177 (C : z4 R) (i₀ : ℕ)
    (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀) (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    C.z45 k ↔ (C.elim i₀ a₀ b₀ u hu).z45 k := by
  constructor
  · rintro ⟨x, hx_cyc, hx_nb⟩
    refine ⟨elimF C i₀ a₀ b₀ u k x, ?_, ?_⟩
    · change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k x = 0
      rw [elimF_comm C i₀ a₀ b₀ u hu, hx_cyc, elimF_zero]
    · intro hbdry'
      apply hx_nb
      have hsub := z224 C i₀ a₀ b₀ u hu hx_cyc
      have hgf : C.IsBdry k (elimG C i₀ a₀ b₀ u k (elimF C i₀ a₀ b₀ u k x)) := by
        cases k with
        | zero =>
          change elimF C i₀ a₀ b₀ u 0 x = 0 at hbdry'
          change elimG C i₀ a₀ b₀ u 0 (elimF C i₀ a₀ b₀ u 0 x) = 0
          rw [hbdry', elimG_zero]
        | succ k =>
          rcases hbdry' with ⟨y', hy'⟩
          let y'' : elimIdx C i₀ a₀ b₀ k → R := y'
          have hy'' : elimDiff C i₀ a₀ b₀ u k *ᵥ y'' = elimF C i₀ a₀ b₀ u (k + 1) x := hy'
          refine ⟨elimG C i₀ a₀ b₀ u k y'', ?_⟩
          rw [elimG_comm C i₀ a₀ b₀ u hu k y'', hy'']
      have hadd := C.isBdry_add hsub hgf
      simpa [sub_add_cancel] using hadd
  · rintro ⟨x', hx'_cyc, hx'_nb⟩
    let x'' : elimIdx C i₀ a₀ b₀ k → R := x'
    have hx''_cyc : elimDiff C i₀ a₀ b₀ u k *ᵥ x'' = 0 := hx'_cyc
    refine ⟨elimG C i₀ a₀ b₀ u k x'', ?_, ?_⟩
    · rw [elimG_comm C i₀ a₀ b₀ u hu k x'', hx''_cyc, elimG_zero]
    · intro hbdry
      apply hx'_nb
      cases k with
      | zero =>
        change elimG C i₀ a₀ b₀ u 0 x'' = 0 at hbdry
        change x'' = 0
        rw [← elimF_elimG C i₀ a₀ b₀ u 0 x'', hbdry, elimF_zero]
      | succ k =>
        rcases hbdry with ⟨y, hy⟩
        refine ⟨elimF C i₀ a₀ b₀ u k y, ?_⟩
        change elimDiff C i₀ a₀ b₀ u k *ᵥ elimF C i₀ a₀ b₀ u k y = x''
        rw [elimF_comm C i₀ a₀ b₀ u hu k y, hy, elimF_elimG]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z223 {S : Type*} [CommRing S] (φ : R →+* S)
    (C : z4 R) (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀)
    (u : Rˣ) (hu : C.d i₀ a₀ b₀ = (u : R)) (k : ℕ) :
    ((C.elim i₀ a₀ b₀ u hu).map φ).z45 k ↔
      ((C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
        (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu])).z45 k := by
  refine z280 (R := S)
    (C₁ := (C.elim i₀ a₀ b₀ u hu).map φ)
    (C₂ := (C.map φ).elim i₀ a₀ b₀ (Units.map φ.toMonoidHom u)
      (by change φ (C.d i₀ a₀ b₀) = φ (u : R); rw [hu]))
    rfl ?_
  intro i r c
  let r' : elimIdx C i₀ a₀ b₀ (i + 1) := r
  let c' : elimIdx C i₀ a₀ b₀ i := c
  let r'' : elimIdx (C.map φ) i₀ a₀ b₀ (i + 1) := r
  let c'' : elimIdx (C.map φ) i₀ a₀ b₀ i := c
  change φ (elimDiff C i₀ a₀ b₀ u i r' c') =
    elimDiff (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) i r'' c''
  by_cases hi : i = i₀
  · subst hi
    rw [z158 C i a₀ b₀ u r' c',
        z158 (C.map φ) i a₀ b₀ (Units.map φ.toMonoidHom u) r'' c'',
        map_sub, map_mul, map_mul]
    rfl
  · rw [z70 C i₀ a₀ b₀ u hi r' c',
        z70 (C.map φ) i₀ a₀ b₀ (Units.map φ.toMonoidHom u) hi r'' c'']
    rfl
end SchurElim
end z4
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem lemma4_local {R : Type*} [CommRing R] [IsLocalRing R]
    (C : z4 R) (k : ℕ)
    (hC : C.z45 k) :
    (C.map (IsLocalRing.residue R)).z45 k := by
  suffices ∀ N : ℕ, ∀ C : z4 R, C.totalRank = N →
      C.z45 k → (C.map (IsLocalRing.residue R)).z45 k from
    this C.totalRank C rfl hC
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro C hN hH
    by_cases hunit : ∃ (i₀ : ℕ) (a₀ : C.idx (i₀ + 1)) (b₀ : C.idx i₀), IsUnit (C.d i₀ a₀ b₀)
    · rcases hunit with ⟨i₀, a₀, b₀, u, hu⟩
      let C' := C.elim i₀ a₀ b₀ u hu.symm
      have hlt : C'.totalRank < N := hN ▸ C.elim_totalRank_lt i₀ a₀ b₀ u hu.symm
      have hH' : C'.z45 k := (C.z177 i₀ a₀ b₀ u hu.symm k).mp hH
      have hres' : (C'.map (IsLocalRing.residue R)).z45 k :=
        ih C'.totalRank hlt C' rfl hH'
      have hu' : (C.map (IsLocalRing.residue R)).d i₀ a₀ b₀ =
          ((Units.map (IsLocalRing.residue R).toMonoidHom u :
            (IsLocalRing.ResidueField R)ˣ) : IsLocalRing.ResidueField R) := by
        change IsLocalRing.residue R (C.d i₀ a₀ b₀) = IsLocalRing.residue R (u : R)
        rw [hu.symm]
      have hres_elim : ((C.map (IsLocalRing.residue R)).elim i₀ a₀ b₀
          (Units.map (IsLocalRing.residue R).toMonoidHom u) hu').z45 k :=
        (C.z223 (IsLocalRing.residue R) i₀ a₀ b₀ u hu.symm k).mp hres'
      exact ((C.map (IsLocalRing.residue R)).z177 i₀ a₀ b₀
        (Units.map (IsLocalRing.residue R).toMonoidHom u) hu' k).mpr hres_elim
    · push_neg at hunit
      have hd0 : ∀ i, (C.map (IsLocalRing.residue R)).d i = 0 := by
        intro i
        ext a b
        change IsLocalRing.residue R (C.d i a b) = 0
        rw [IsLocalRing.residue_eq_zero_iff]
        by_contra hnot
        exact hunit i a b (IsLocalRing.notMem_maximalIdeal.mp hnot)
      rcases hH with ⟨x, _, hx_nb⟩
      have hxne : x ≠ 0 := fun h0 => hx_nb (h0 ▸ C.z279 k)
      have hex : ∃ c₀ : C.idx k, x c₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hxne (funext hall)
      rcases hex with ⟨c₀, _⟩
      let c₀' : (C.map (IsLocalRing.residue R)).idx k := c₀
      let e : (C.map (IsLocalRing.residue R)).idx k → IsLocalRing.ResidueField R :=
        fun c => if c = c₀' then 1 else 0
      refine ⟨e, ?_, ?_⟩
      · rw [hd0 k, Matrix.zero_mulVec]
      · intro hbdry
        have he1 : e c₀' = 1 := if_pos rfl
        cases k with
        | zero =>
          change e = 0 at hbdry
          have h0 : e c₀' = 0 := congrFun hbdry c₀'
          exact one_ne_zero (he1.symm.trans h0)
        | succ k =>
          rcases hbdry with ⟨y, hy⟩
          rw [hd0 k, Matrix.zero_mulVec] at hy
          have h0 : e c₀' = 0 := (congrFun hy c₀').symm
          exact one_ne_zero (he1.symm.trans h0)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z189 {R : Type*} [CommRing R] (J : Ideal R) (f : R)
    (hf : ∀ k : ℕ, f ^ k ∉ J) :
    ∃ P : Ideal R, P.IsPrime ∧ J ≤ P ∧ f ∉ P := by
  have hdisj : Disjoint (J : Set R) (Submonoid.powers f : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨k, rfl⟩
    exact hf k hxJ
  obtain ⟨P, hP, hJP, hPdisj⟩ := Ideal.exists_le_prime_disjoint J (Submonoid.powers f) hdisj
  refine ⟨P, hP, hJP, ?_⟩
  intro hfP
  exact Set.disjoint_left.mp hPdisj hfP ⟨1, pow_one f⟩
section KoszulBridge
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z72 {R : Type*} [CommRing R] {m n : ℕ}
    (q : Finset (Fin m) × Finset (Fin n)) : z0 R m n :=
  fun q' => if q' = q then 1 else 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z291 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n : ℕ} (q : Finset (Fin m) × Finset (Fin n)) :
    z0.z19 φ (z72 q) = z72 q := by
  ext q'
  simp only [z0.z56, z72]
  split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
abbrev strandIdx (m n p r i : ℕ) : Type :=
  { q : Finset (Fin m) × Finset (Fin n) //
      z0.z18 p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z29 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) : z0 R m n :=
  fun q =>
    if hq : z0.z18 p q.1 q.2 = (r : ℤ) + (i : ℤ) * (p : ℤ) then
      v ⟨q, hq⟩
    else 0
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z66 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (x : z0 R m n) : strandIdx m n p r i → R :=
  fun q => x q.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z116 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z0.z6 p ((r : ℤ) + (i : ℤ) * (p : ℤ)) (z29 p r i v) := by
  intro S I hne
  simp [z29, hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z58 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z66 p r i (z29 p r i v) = v := by
  ext ⟨q, hq⟩
  simp [z66, z29, hq]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z105 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    {x : z0 R m n} (hx : z0.z6 p ((r : ℤ) + (i : ℤ) * (p : ℤ)) x) :
    z29 p r i (z66 p r i x) = x := by
  ext ⟨S, I⟩
  simp only [z29, z66]
  split_ifs with hq
  · rfl
  · exact (hx S I hq).symm
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z300 {R : Type*} [CommRing R] {m n : ℕ} (p r i : ℕ)
    (v : strandIdx m n p r i → R) :
    z29 p r i v = ∑ q : strandIdx m n p r i, v q • z72 q.1 := by
  ext q'
  rw [Finset.sum_apply]
  simp only [z29, Pi.smul_apply, smul_eq_mul, z72]
  by_cases hq' : z0.z18 p q'.1 q'.2 = (r : ℤ) + (i : ℤ) * (p : ℤ)
  · rw [dif_pos hq']
    rw [Finset.sum_eq_single (⟨q', hq'⟩ : strandIdx m n p r i)]
    · simp
    · intro b _ hne
      have hval : q' ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hq']
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hval : q' ≠ b.1 := fun h => hq' (h ▸ b.2)
    simp [hval]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z15 {R : Type*} [CommRing R] {m n : ℕ}
    (p r : ℕ) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    Matrix (strandIdx m n p r (i + 1)) (strandIdx m n p r i) R :=
  fun q₁ q₂ => z0.z2 p u τ (z72 q₂.1) q₁.1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z37 {R : Type*} [CommRing R] {m n p r : ℕ}
    (hp : 1 ≤ p) (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ)
    (v : strandIdx m n p r i → R) :
    z29 p r (i + 1) (z15 p r u τ i *ᵥ v) =
      z0.z2 p u τ (z29 p r i v) := by
  have hwt : z0.z6 p ((r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ))
      (z0.z2 p u τ (z29 p r i v)) := by
    have h1 := z0.z49 hp u τ (z116 p r i v)
    have heq : (r : ℤ) + (i : ℤ) * (p : ℤ) + (p : ℤ) = (r : ℤ) + ((i + 1 : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; ring
    rwa [heq] at h1
  rw [← z105 p r (i + 1) hwt]
  congr 1
  ext q₁
  rw [Matrix.mulVec, dotProduct, z66, z300 p r i v, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z187 {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) : z4 R where
  bound := 2 * m + p * n
  idx i := strandIdx m n p r i
  fin i := inferInstance
  dec i := inferInstance
  idx_empty i hi := ⟨fun ⟨⟨S, I⟩, hwt⟩ => by
    dsimp only at hwt
    unfold z0.z18 at hwt
    have hS : S.card ≤ m := Finset.card_le_univ S |>.trans (by simp)
    have hI : I.card ≤ n := Finset.card_le_univ I |>.trans (by simp)
    have h1 : (p : ℤ) * (I.card : ℤ) ≤ (p : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hI) (Int.natCast_nonneg p)
    have h2 : ((p : ℤ) - 2) * (I.card : ℤ) ≤ (p : ℤ) * (I.card : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg I.card)
    have h3 : (i : ℤ) ≤ (i : ℤ) * (p : ℤ) := by nlinarith
    have h4 : (2 * m + p * n : ℕ) < i := hi
    have h5 : (2 : ℤ) * (m : ℤ) + (p : ℤ) * (n : ℤ) < (i : ℤ) := by
      exact_mod_cast h4
    omega⟩
  d i := z15 p r u τ i
  d_sq i := by
    ext q₀ q₂
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let v : strandIdx m n p r i → R := fun q => if q = q₂ then 1 else 0
    have hemb : z29 p r i v = z72 q₂.1 := by
      ext q'
      simp only [z29, z72, v]
      by_cases hq' : q' = q₂.1
      · subst hq'
        rw [dif_pos q₂.2, if_pos rfl, if_pos rfl]
      · rw [if_neg hq']
        split_ifs with hw hsub
        · exact absurd (congrArg Subtype.val hsub) hq'
        · rfl
        · rfl
    have h0 : z0.z2 p u τ (z0.z2 p u τ (z29 p r i v)) = 0 :=
      z0.z83 hp u τ _
    rw [← z37 hp.one_le u τ i v,
        ← z37 hp.one_le u τ (i + 1)] at h0
    have h0' := congrFun (congrArg (z66 p r (i + 2)) h0) q₀
    rw [z58, z66] at h0'
    change (z15 p r u τ (i + 1) *ᵥ (z15 p r u τ i *ᵥ v)) q₀ = 0 at h0'
    rw [Matrix.mulVec_mulVec] at h0'
    rw [← h0', Matrix.mulVec, dotProduct, Finset.sum_eq_single q₂]
    · simp [v, Matrix.mul_apply]
    · intro b _ hne; simp [v, hne]
    · intro hnot; exact absurd (Finset.mem_univ q₂) hnot
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z205 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m n p : ℕ} [CharP R p] (hp : p.Prime) (hp2 : 2 < p) (r : ℕ)
    (u : Fin n → Fin m → R) (τ : Fin n → R) (i : ℕ) :
    ((z187 hp hp2 r u τ).map φ).d i =
      z15 p r (fun j a => φ (u j a)) (fun j => φ (τ j)) i := by
  ext q₁ q₂
  change φ (z0.z2 p u τ (z72 q₂.1) q₁.1) =
    z0.z2 p (fun j a => φ (u j a)) (fun j => φ (τ j)) (z72 q₂.1) q₁.1
  have h1 := congrFun (z0.z31 φ p u τ (z72 q₂.1)) q₁.1
  simpa only [z0.z56, z291] using h1
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma elemWeight_nonneg {m n p : ℕ} (hp2 : 2 < p)
    (S : Finset (Fin m)) (I : Finset (Fin n)) :
    0 ≤ z0.z18 p S I := by
  unfold z0.z18
  have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
  nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z143 {R : Type*} [CommRing R] {m n p : ℕ} (hp2 : 2 < p)
    {h : ℤ} (hneg : h < 0) {x : z0 R m n} (hx : z0.z6 p h x) :
    x = 0 := by
  ext ⟨S, I⟩
  exact hx S I (ne_of_gt (lt_of_lt_of_le hneg (elemWeight_nonneg hp2 S I)))
end KoszulBridge
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem z292 {R : Type*} [CommRing R] {m n p : ℕ} [CharP R p]
    (hp : p.Prime) (hp2 : 2 < p)
    (u : Fin n → Fin m → R) (τ : Fin n → R)
    (h : ℤ) (z : z0 R m n)
    (hz : z28 p (z0.z2 p u τ) h z)
    (P : Ideal R) [P.IsPrime]
    (hAnn : z265 p (z0.z2 p u τ) h z ≤ P) :
    let ψ : R →+* IsLocalRing.ResidueField (Localization.AtPrime P) :=
      (IsLocalRing.residue (Localization.AtPrime P)).comp (algebraMap R (Localization.AtPrime P))
    z55 p
      (z0.z2 p (fun i a => ψ (u i a)) (fun i => ψ (τ i))) h := by
  intro ψ
  have hh_nonneg : 0 ≤ h := by
    by_contra hlt
    push_neg at hlt
    have hz0 : z = 0 := z143 hp2 hlt hz.1
    have h1mem : (1 : R) ∈ P := by
      apply hAnn
      rw [z195, one_smul, hz0]
      exact z5.zero
    exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P h1mem isUnit_one)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = h.toNat % p := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = h.toNat / p := ⟨_, rfl⟩
  have hr_lt : r < p := hr_def ▸ Nat.mod_lt _ hp.pos
  have hh_eq : h = (r : ℤ) + (k₀ : ℤ) * (p : ℤ) := by
    have hdiv : r + k₀ * p = h.toNat := by
      rw [hr_def, hk₀_def]
      have := Nat.div_add_mod h.toNat p
      linarith
    have hto : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh_nonneg
    have hdivZ : (r : ℤ) + (k₀ : ℤ) * (p : ℤ) = (h.toNat : ℤ) := by exact_mod_cast hdiv
    linarith
  let C : z4 R := z187 hp hp2 r u τ
  let ι : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
  let C_loc : z4 (Localization.AtPrime P) := C.map ι
  have hloc : C_loc.z45 k₀ := by
    let x₀ : strandIdx m n p r k₀ → R := z66 p r k₀ z
    have hz_wt : z0.z6 p ((r : ℤ) + (k₀ : ℤ) * (p : ℤ)) z := hh_eq ▸ hz.1
    have hx₀_emb : z29 p r k₀ x₀ = z := z105 p r k₀ hz_wt
    have hx₀_cyc : z15 p r u τ k₀ *ᵥ x₀ = 0 := by
      have h1 := z37 hp.one_le u τ k₀ x₀
      rw [hx₀_emb, hz.2] at h1
      have h2 := congrArg (z66 p r (k₀ + 1)) h1
      rw [z58] at h2
      exact h2
    let x_loc : strandIdx m n p r k₀ → Localization.AtPrime P := fun q => ι (x₀ q)
    refine ⟨x_loc, ?_, ?_⟩
    · change (z15 p r u τ k₀).map ι *ᵥ (fun q => ι (x₀ q)) = 0
      rw [z4.z217, hx₀_cyc]
      ext q; simp
    · intro hbdry
      cases k₀ with
      | zero =>
        change x_loc = 0 at hbdry
        have hzero : ∀ q : strandIdx m n p r 0, ∃ s : P.primeCompl, (s : R) * x₀ q = 0 := by
          intro q
          have hq : ι (x₀ q) = 0 := congrFun hbdry q
          exact (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp hq
        let sq : strandIdx m n p r 0 → P.primeCompl := fun q => Classical.choose (hzero q)
        have hsq : ∀ q, (sq q : R) * x₀ q = 0 := fun q => Classical.choose_spec (hzero q)
        let s : P.primeCompl := ∏ q : strandIdx m n p r 0, sq q
        have hsz : (s : R) • z = 0 := by
          rw [← hx₀_emb]
          ext q'
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, z29]
          split_ifs with hq'
          · let q : strandIdx m n p r 0 := ⟨q', hq'⟩
            have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r 0)) := Finset.mem_univ q
            have hprod : (s : R) =
                (sq q : R) * ∏ q'' ∈ Finset.univ.erase q, (sq q'' : R) := by
              change P.primeCompl.subtype (∏ q'' : strandIdx m n p r 0, sq q'') = _
              rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
              rfl
            rw [hprod, mul_right_comm, hsq q, zero_mul]
          · rw [mul_zero]
        have hsmem : (s : R) ∈ P := by
          apply hAnn
          rw [z195, hsz]
          exact z5.zero
        exact s.2 hsmem
      | succ k =>
        rcases hbdry with ⟨y_loc_raw, hy_loc_raw⟩
        let y_loc : strandIdx m n p r k → Localization.AtPrime P := y_loc_raw
        have hy_loc : (z15 p r u τ k).map ι *ᵥ y_loc = x_loc := hy_loc_raw
        have hsurj : ∀ q : strandIdx m n p r k,
            ∃ p_q : R × P.primeCompl, y_loc q * ι p_q.2 = ι p_q.1 :=
          fun q => IsLocalization.surj P.primeCompl (y_loc q)
        let num : strandIdx m n p r k → R := fun q => (Classical.choose (hsurj q)).1
        let den : strandIdx m n p r k → P.primeCompl := fun q => (Classical.choose (hsurj q)).2
        have hspec : ∀ q, y_loc q * ι (den q) = ι (num q) :=
          fun q => Classical.choose_spec (hsurj q)
        let t : P.primeCompl := ∏ q : strandIdx m n p r k, den q
        let y_R : strandIdx m n p r k → R := fun q =>
          num q * ∏ q' ∈ Finset.univ.erase q, (den q' : R)
        have hy_R_map : ∀ q, ι (y_R q) = ι (t : R) * y_loc q := by
          intro q
          have hmem : q ∈ (Finset.univ : Finset (strandIdx m n p r k)) := Finset.mem_univ q
          have ht : (t : R) = (den q : R) * ∏ q' ∈ Finset.univ.erase q, (den q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r k, den q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          simp only [y_R, map_mul, ht]
          calc ι (num q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R))
              = (y_loc q * ι (den q)) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) := by
                rw [hspec q]
            _ = ι (den q) * ι (∏ q' ∈ Finset.univ.erase q, (den q' : R)) * y_loc q := by ring
        have hdiff_zero : ∀ q₁ : strandIdx m n p r (k + 1),
            ∃ s_q : P.primeCompl,
              (s_q : R) * ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
          intro q₁
          apply (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp
          rw [map_sub, map_mul]
          have h1 : ι ((z15 p r u τ k *ᵥ y_R) q₁) =
              ((z15 p r u τ k).map ι *ᵥ (fun q => ι (y_R q))) q₁ := by
            rw [z4.z217]
          rw [h1]
          have h2 : (fun q => ι (y_R q)) = ι (t : R) • y_loc := by
            ext q; exact hy_R_map q
          rw [h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have h3 : ((z15 p r u τ k).map ι *ᵥ y_loc) q₁ = x_loc q₁ :=
            congrFun hy_loc q₁
          rw [h3]
          exact sub_self _
        let sq : strandIdx m n p r (k + 1) → P.primeCompl :=
          fun q₁ => Classical.choose (hdiff_zero q₁)
        have hsq : ∀ q₁, (sq q₁ : R) *
            ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 :=
          fun q₁ => Classical.choose_spec (hdiff_zero q₁)
        let s : P.primeCompl := ∏ q₁ : strandIdx m n p r (k + 1), sq q₁
        have hsy : z15 p r u τ k *ᵥ ((s : R) • y_R) =
            ((s * t : P.primeCompl) : R) • x₀ := by
          ext q₁
          rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              Submonoid.coe_mul]
          have hmem : q₁ ∈ (Finset.univ : Finset (strandIdx m n p r (k + 1))) := Finset.mem_univ q₁
          have hs : (s : R) = (sq q₁ : R) * ∏ q' ∈ Finset.univ.erase q₁, (sq q' : R) := by
            change P.primeCompl.subtype (∏ q' : strandIdx m n p r (k + 1), sq q') = _
            rw [map_prod, ← Finset.mul_prod_erase _ _ hmem]
            rfl
          have heq0 : (s : R) *
              ((z15 p r u τ k *ᵥ y_R) q₁ - (t : R) * x₀ q₁) = 0 := by
            rw [hs, mul_right_comm, hsq q₁, zero_mul]
          rw [mul_sub, sub_eq_zero] at heq0
          rw [heq0, mul_assoc]
        have hbdry_R : z5 p (z0.z2 p u τ) h
            (((s * t : P.primeCompl) : R) • z) := by
          refine ⟨z29 p r k ((s : R) • y_R), ?_, ?_⟩
          · have hw := z116 p r k ((s : R) • y_R)
            have heq : (r : ℤ) + (k : ℤ) * (p : ℤ) = h - (p : ℤ) := by
              rw [hh_eq]; push_cast; ring
            rwa [heq] at hw
          · rw [← z37 hp.one_le u τ k ((s : R) • y_R), hsy]
            ext q'
            simp only [z29, Pi.smul_apply, smul_eq_mul]
            rw [← hx₀_emb]
            simp only [z29]
            split_ifs <;> simp
        have hst_mem : ((s * t : P.primeCompl) : R) ∈ P := hAnn hbdry_R
        exact (s * t).2 hst_mem
  have hres : (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).z45 k₀ :=
    lemma4_local C_loc k₀ hloc
  have hmap_eq : ∀ i,
      (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d i =
        z15 p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) i := by
    intro i
    have h1 := z205 ψ hp hp2 r u τ i
    rw [← h1]
    ext q₁ q₂
    rfl
  rcases hres with ⟨v_raw, hv_cyc_raw, hv_nb⟩
  let v : strandIdx m n p r k₀ → IsLocalRing.ResidueField (Localization.AtPrime P) := v_raw
  have hv_cyc : z15 p r (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k₀ *ᵥ v = 0 := by
    rw [← hmap_eq k₀]
    exact hv_cyc_raw
  refine ⟨z29 p r k₀ v, ?_, ?_⟩
  · refine ⟨hh_eq.symm ▸ z116 p r k₀ v, ?_⟩
    rw [← z37 hp.one_le _ _ k₀ v, hv_cyc]
    ext q; simp [z29]
  · rintro ⟨y_res, hy_wt, hDy⟩
    apply hv_nb
    cases k₀ with
    | zero =>
      have hneg : h - (p : ℤ) < 0 := by rw [hh_eq]; simp; omega
      have hy0 : y_res = 0 := z143 hp2 hneg hy_wt
      rw [hy0, map_zero] at hDy
      change v = 0
      have h1 := congrArg (z66 p r 0) hDy.symm
      rw [z58] at h1
      exact h1
    | succ k =>
      have hy_wt' : z0.z6 p ((r : ℤ) + (k : ℤ) * (p : ℤ)) y_res := by
        have heq : h - (p : ℤ) = (r : ℤ) + (k : ℤ) * (p : ℤ) := by
          rw [hh_eq]; push_cast; ring
        rwa [← heq]
      refine ⟨z66 p r k y_res, ?_⟩
      change (C_loc.map (IsLocalRing.residue (Localization.AtPrime P))).d k *ᵥ
        z66 p r k y_res = v
      rw [hmap_eq k]
      have h1 := z37 hp.one_le
        (fun j a => ψ (u j a)) (fun j => ψ (τ j)) k (z66 p r k y_res)
      rw [z105 p r k hy_wt', hDy] at h1
      have h2 := congrArg (z66 p r (k + 1)) h1
      rw [z58, z58] at h2
      exact h2
end Lemma4

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z172 {R : Type*} [CommRing R] {m n m' n' : ℕ} {p : ℕ}
    {D₁ : z0 R m n →ₗ[R] z0 R m n}
    {D₂ : z0 R m' n' →ₗ[R] z0 R m' n'}
    (e : z0 R m n ≃ₗ[R] z0 R m' n')
    (he_wt : ∀ h x, z0.z6 p h x → z0.z6 p h (e x))
    (he_inv_wt : ∀ h y, z0.z6 p h y → z0.z6 p h (e.symm y))
    (hconj : ∀ x, e (D₁ x) = D₂ (e x))
    {h : ℤ} (hvan : z8 p D₂ h) :
    z8 p D₁ h := by
  intro x ⟨hx_wt, hx_cyc⟩
  have hex_cyc : z28 p D₂ h (e x) := by
    refine ⟨he_wt h x hx_wt, ?_⟩
    rw [← hconj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hvan (e x) hex_cyc
  refine ⟨e.symm y, he_inv_wt (h - (p : ℤ)) y hy_wt, ?_⟩
  apply e.injective
  rw [hconj (e.symm y), e.apply_symm_apply, hy_eq]
section Rescale
variable {K : Type*} [Field K] {s n : ℕ}
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def scaleAlg (w : Fin s → K) (a : z1 K s) : z1 K s :=
  ⟨fun T => (∏ i ∈ T, w i) * a.coeff T⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z161 (w : Fin s → K) (a : z1 K s) (T : Finset (Fin s)) :
    (scaleAlg w a).coeff T = (∏ i ∈ T, w i) * a.coeff T := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleAlg_one (w : Fin s → K) : scaleAlg w (1 : z1 K s) = 1 := by
  apply z1.ext; intro T
  simp only [z161, z1.one_coeff]
  split_ifs with hT
  · subst hT; simp
  · simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleAlg_mul (w : Fin s → K) (a b : z1 K s) :
    scaleAlg w (a * b) = scaleAlg w a * scaleAlg w b := by
  apply z1.ext; intro T
  simp only [z161, z1.mul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleAlg_pow (w : Fin s → K) (a : z1 K s) :
    ∀ k : ℕ, scaleAlg w (a ^ k) = (scaleAlg w a) ^ k
  | 0 => by simp [scaleAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, scaleAlg_mul, scaleAlg_pow w a k]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleAlg_linForm (w u : Fin s → K) :
    scaleAlg w (z1.z3 u) = z1.z3 (fun k => w k * u k) := by
  apply z1.ext; intro T
  by_cases hT : T.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hT
    simp
  · rw [z161, z1.z7 u hT,
        z1.z7 _ hT, mul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def scaleExt (w : Fin s → K) : z0 K s n →ₗ[K] z0 K s n where
  toFun x q := (∏ i ∈ q.1, w i) * x q
  map_add' x y := by ext ⟨T, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨T, I⟩; simp [mul_left_comm]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
@[simp] lemma z160 (w : Fin s → K) (x : z0 K s n)
    (T : Finset (Fin s)) (I : Finset (Fin n)) :
    scaleExt w x (T, I) = (∏ i ∈ T, w i) * x (T, I) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleExt_mulA (w : Fin s → K) (a : z1 K s) (x : z0 K s n) :
    scaleExt w (z0.mulA a x) = z0.mulA (scaleAlg w a) (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.z35, z161, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleExt_eps (w : Fin s → K) (i : Fin n) (x : z0 K s n) :
    scaleExt w (z0.eps i x) = z0.eps i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.eps_apply]
  split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleExt_iota (w : Fin s → K) (i : Fin n) (x : z0 K s n) :
    scaleExt w (z0.iota i x) = z0.iota i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [z160, z0.z52]
  split_ifs <;> ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z216 (w : Fin s → K) {p : ℕ} {h : ℤ} {x : z0 K s n}
    (hx : z0.z6 p h x) :
    z0.z6 p h (scaleExt w x) := fun T I hne => by
  simp [hx T I hne]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z287 (w₁ w₂ : Fin s → K) (x : z0 K s n) :
    scaleExt w₁ (scaleExt w₂ x) = scaleExt (fun a => w₁ a * w₂ a) x := by
  ext ⟨T, I⟩
  simp only [z160, Finset.prod_mul_distrib, mul_assoc]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma scaleExt_one (x : z0 K s n) :
    scaleExt (fun _ => (1 : K)) x = x := by
  ext ⟨T, I⟩; simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def scaleExtEquiv (v : Fin s → K) (hv : ∀ a, v a ≠ 0) :
    z0 K s n ≃ₗ[K] z0 K s n :=
  LinearEquiv.ofLinearMap (scaleExt (fun a => (v a)⁻¹)) (scaleExt v)
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, z287]
      have h1 : (fun a => (v a)⁻¹ * v a) = fun _ => (1 : K) := by
        ext a; exact inv_mul_cancel₀ (hv a)
      rw [h1, scaleExt_one])
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, z287]
      have h1 : (fun a => v a * (v a)⁻¹) = fun _ => (1 : K) := by
        ext a; exact mul_inv_cancel₀ (hv a)
      rw [h1, scaleExt_one])
end Rescale
section z65
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def sumVar (K : Type*) [CommRing K] (s : ℕ) : z1 K s :=
  z1.z3 (fun _ : Fin s => (1 : K))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
structure z65 (K : Type*) [Field K] (p s : ℕ) where
  α : Type
  fin : Fintype α
  dec : DecidableEq α
  len : α → ℕ
  deg : α → ℕ
  gen : α → z1 K s
  len_pos : ∀ q, 1 ≤ len q
  len_le : ∀ q, len q ≤ p
  deg_rel : ∀ q, len q < p → 2 * deg q + len q = s + 1
  gen_homog : ∀ q, (gen q).z14 (deg q)
  nilp : ∀ q, (sumVar K s) ^ (len q) * gen q = 0
  basis : Module.Basis (Σ q : α, Fin (len q)) K (z1 K s)
  basis_apply : ∀ (q : α) (i : Fin (len q)),
    basis ⟨q, i⟩ = (sumVar K s) ^ (i : ℕ) * gen q
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance {K : Type*} [Field K] {p s : ℕ} (D : z65 K p s) : Fintype D.α := D.fin
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance {K : Type*} [Field K] {p s : ℕ} (D : z65 K p s) : DecidableEq D.α := D.dec
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z46 {R : Type*} [CommRing R] {z y : R} (hy : y * y = 0) :
    ∀ k : ℕ, (z + y) ^ k = z ^ k + (k : R) * z ^ (k - 1) * y
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, z46 hy (k + 1)]
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hsub2 : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hsub, hsub2]
      calc (z ^ (k + 1) + ((k + 1 : ℕ) : R) * z ^ k * y) * (z + y)
          = z ^ (k + 1) * z + z ^ (k + 1) * y + ((k + 1 : ℕ) : R) * (z ^ k * z) * y +
              ((k + 1 : ℕ) : R) * z ^ k * (y * y) := by ring
        _ = z ^ (k + 2) + ((k + 2 : ℕ) : R) * z ^ (k + 1) * y := by
              rw [hy, mul_zero, add_zero, ← pow_succ, ← pow_succ]
              push_cast; ring
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z215 (K : Type*) [Field K] (s : ℕ) :
    z1 K s ≃ₗ[K] (Finset (Fin s) → K) where
  toFun := z1.coeff
  invFun := z1.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
instance instFiniteDimensionalSqZeroAlg (K : Type*) [Field K] (s : ℕ) :
    FiniteDimensional K (z1 K s) :=
  (z215 K s).symm.finiteDimensional
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z152 (K : Type*) [Field K] (s : ℕ) :
    Module.finrank K (z1 K s) = 2 ^ s := by
  rw [(z215 K s).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z137 {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V)
    (hspan : ∀ x : V, x ∈ Submodule.span K (Set.range v))
    (hcard : Fintype.card ι = Module.finrank K V) :
    ∃ b : Module.Basis ι K V, ∀ i, b i = v i := by
  let f : (ι → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i : ι, c i • v i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hspan x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then (1 : K) else 0, ?_⟩
      change ∑ j : ι, (if j = i then (1 : K) else 0) • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · exact ⟨0, map_zero f⟩
    · intro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩
    · intro r _ _ ⟨c, hc⟩; exact ⟨r • c, by rw [map_smul, hc]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hnull
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker f := hc
    rw [hker, Submodule.mem_bot] at hmem
    exact fun i => congrFun hmem i
  have htop : (⊤ : Submodule K V) ≤ Submodule.span K (Set.range v) := fun x _ => hspan x
  exact ⟨Module.Basis.mk hli htop, fun i => Module.Basis.mk_apply hli htop i⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def dropLast {s : ℕ} (T : Finset (Fin (s + 1))) : Finset (Fin s) :=
  Finset.univ.filter (fun k : Fin s => k.castSucc ∈ T)
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z91 {s : ℕ} (T : Finset (Fin (s + 1))) (k : Fin s) :
    k ∈ dropLast T ↔ k.castSucc ∈ T := by
  simp [dropLast]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z171 {s : ℕ} (S : Finset (Fin s)) :
    dropLast (S.map Fin.castSuccEmb) = S := by
  ext k; simp [z91]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z30 {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).map Fin.castSuccEmb = T := by
  ext a
  simp only [Finset.mem_map, z91, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro ha
    have hne : a ≠ Fin.last s := fun heq => h (heq ▸ ha)
    refine ⟨a.castPred hne, ?_, Fin.castSucc_castPred a hne⟩
    simpa [Fin.castSucc_castPred a hne] using ha
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z144 {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).card = T.card := by
  rw [← Finset.card_map Fin.castSuccEmb, z30 h]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def embAlg {K : Type*} [CommRing K] {s : ℕ} (a : z1 K s) : z1 K (s + 1) :=
  ⟨fun T => if Fin.last s ∈ T then 0 else a.coeff (dropLast T)⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z85 {K : Type*} [CommRing K] {s : ℕ}
    (a : z1 K s) (T : Finset (Fin (s + 1))) :
    (embAlg a).coeff T = if Fin.last s ∈ T then 0 else a.coeff (dropLast T) := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_zero {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (0 : z1 K s) = 0 := by
  apply z1.ext; intro T; simp [z85]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_one {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (1 : z1 K s) = 1 := by
  apply z1.ext; intro T
  simp only [z85, z1.one_coeff]
  by_cases hlast : Fin.last s ∈ T
  · have hne : T ≠ ∅ := fun h => by subst h; simp at hlast
    simp [hlast, hne]
  · rw [if_neg hlast]
    have hiff : dropLast T = ∅ ↔ T = ∅ := by
      constructor
      · intro h
        rw [← z30 hlast, h, Finset.map_empty]
      · intro h; subst h; simp [dropLast]
    by_cases hT : T = ∅
    · subst hT; simp [dropLast]
    · simp [hT, mt hiff.mp hT]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_add {K : Type*} [CommRing K] {s : ℕ} (a b : z1 K s) :
    embAlg (a + b) = embAlg a + embAlg b := by
  apply z1.ext; intro T; simp only [z85, z1.add_coeff]; split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_smul {K : Type*} [CommRing K] {s : ℕ} (r : K) (a : z1 K s) :
    embAlg (r • a) = r • embAlg a := by
  apply z1.ext; intro T; simp only [z85, z1.z76]; split_ifs <;> simp
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_mul {K : Type*} [CommRing K] {s : ℕ} (a b : z1 K s) :
    embAlg (a * b) = embAlg a * embAlg b := by
  apply z1.ext; intro T
  simp only [z85, z1.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast]
    symm
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases hJl : Fin.last s ∈ J
    · simp [hJl]
    · have hJs : Fin.last s ∈ T \ J := Finset.mem_sdiff.mpr ⟨hlast, hJl⟩
      simp [hJs]
  · rw [if_neg hlast]
    refine Finset.sum_nbij' (fun I => I.map Fin.castSuccEmb) (fun J => dropLast J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset] at hI ⊢
      rw [← z30 hlast]
      exact Finset.map_subset_map.mpr hI
    · intro J hJ
      rw [Finset.mem_powerset] at hJ ⊢
      intro k hk
      exact (z91 T k).mpr (hJ ((z91 J k).mp hk))
    · intro I _; exact z171 I
    · intro J hJ
      have hJl : Fin.last s ∉ J := fun h => hlast (Finset.mem_powerset.mp hJ h)
      exact z30 hJl
    · intro I hI
      have hIl : Fin.last s ∉ I.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hSl : Fin.last s ∉ T \ I.map Fin.castSuccEmb :=
        fun h => hlast (Finset.mem_sdiff.mp h).1
      rw [if_neg hIl, if_neg hSl, z171]
      have hsdiff : dropLast (T \ I.map Fin.castSuccEmb) = dropLast T \ I := by
        ext k; simp [z91]
      rw [hsdiff]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma embAlg_pow {K : Type*} [CommRing K] {s : ℕ} (a : z1 K s) :
    ∀ k : ℕ, embAlg (a ^ k) = (embAlg a) ^ k
  | 0 => by simp [embAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, embAlg_mul, embAlg_pow a k]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z124 {K : Type*} [CommRing K] {s e : ℕ} {a : z1 K s}
    (ha : a.z14 e) : (embAlg a).z14 e := by
  intro T hT
  rw [z85]
  split_ifs with hlast
  · rfl
  · apply ha
    rwa [z144 hlast]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z244 {K : Type*} [CommRing K] (s : ℕ) :
    embAlg (sumVar K s) + z1.var (Fin.last s) = sumVar K (s + 1) := by
  apply z1.ext; intro T
  simp only [z1.add_coeff, z85, z1.var_coeff, sumVar]
  by_cases hcard : T.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [z1.z24]
    by_cases ha : a = Fin.last s
    · subst ha; simp
    · have hnot : Fin.last s ∉ ({a} : Finset (Fin (s + 1))) := by simp [Ne.symm ha]
      have hdrop : dropLast ({a} : Finset (Fin (s + 1))) = {a.castPred ha} := by
        ext k
        simp only [z91, Finset.mem_singleton]
        constructor
        · intro hk
          exact Fin.castSucc_injective s (hk.trans (Fin.castSucc_castPred a ha).symm)
        · rintro rfl
          exact Fin.castSucc_castPred a ha
      rw [if_neg hnot, hdrop, z1.z24]
      have hne : ({a} : Finset (Fin (s + 1))) ≠ {Fin.last s} := by simp [ha]
      simp [hne]
  · rw [z1.z7 _ hcard]
    have hne : T ≠ {Fin.last s} := fun h => hcard (by rw [h, Finset.card_singleton])
    rw [if_neg hne, add_zero]
    split_ifs with hlast
    · rfl
    · apply z1.z7
      rwa [z144 hlast]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z210 {K : Type*} [CommRing K] {s : ℕ}
    (b : z1 K s) (T : Finset (Fin (s + 1))) :
    (embAlg b * z1.var (Fin.last s)).coeff T =
      if Fin.last s ∈ T then b.coeff (dropLast T) else 0 := by
  rw [z1.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast]
    have hsub : T.erase (Fin.last s) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.erase_subset _ _)
    rw [Finset.sum_eq_single (T.erase (Fin.last s))]
    · have hsdiff : T \ T.erase (Fin.last s) = {Fin.last s} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨haT, hnot⟩
          by_contra hne
          exact hnot ⟨hne, haT⟩
        · rintro rfl
          exact ⟨hlast, fun h => h.1 rfl⟩
      have hnot : Fin.last s ∉ T.erase (Fin.last s) := Finset.notMem_erase _ _
      have hdrop : dropLast (T.erase (Fin.last s)) = dropLast T := by
        ext k; simp [z91, Fin.castSucc_ne_last]
      rw [z85, if_neg hnot, hdrop, hsdiff, z1.var_coeff, if_pos rfl,
          mul_one]
    · intro J hJ hne
      have hne1 : T \ J ≠ {Fin.last s} := by
        intro heq
        apply hne
        ext a
        simp only [Finset.mem_erase]
        constructor
        · intro haJ
          refine ⟨fun h => ?_, Finset.mem_powerset.mp hJ haJ⟩
          subst h
          have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp this).2 haJ
        · rintro ⟨hane, haT⟩
          by_contra haJ
          have : a ∈ T \ J := Finset.mem_sdiff.mpr ⟨haT, haJ⟩
          rw [heq, Finset.mem_singleton] at this
          exact hane this
      rw [z1.var_coeff, if_neg hne1, mul_zero]
    · intro h; exact absurd hsub h
  · rw [if_neg hlast]
    refine Finset.sum_eq_zero fun J _ => ?_
    have hne : T \ J ≠ {Fin.last s} := by
      intro heq
      have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
      exact hlast (Finset.mem_sdiff.mp this).1
    rw [z1.var_coeff, if_neg hne, mul_zero]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
lemma z247 {K : Type*} [CommRing K] {s : ℕ} (x : z1 K (s + 1)) :
    x = embAlg ⟨fun S => x.coeff (S.map Fin.castSuccEmb)⟩ +
        embAlg ⟨fun S => x.coeff (insert (Fin.last s) (S.map Fin.castSuccEmb))⟩ *
          z1.var (Fin.last s) := by
  apply z1.ext; intro T
  rw [z1.add_coeff, z85, z210]
  by_cases hlast : Fin.last s ∈ T
  · rw [if_pos hlast, if_pos hlast, zero_add]
    have hT : insert (Fin.last s) ((dropLast T).map Fin.castSuccEmb) = T := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_map, z91, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact hlast
        · exact hk
      · intro ha
        by_cases h : a = Fin.last s
        · exact Or.inl h
        · exact Or.inr ⟨a.castPred h, by simpa [Fin.castSucc_castPred a h] using ha,
            Fin.castSucc_castPred a h⟩
    dsimp only
    rw [hT]
  · rw [if_neg hlast, if_neg hlast, add_zero]
    dsimp only
    rw [z30 hlast]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def stringDecompZero (K : Type*) [Field K] {p : ℕ} (hp : p.Prime) :
    z65 K p 0 := by
  have hspan : ∀ x : z1 K 0,
      x ∈ Submodule.span K (Set.range (fun _ : Σ _ : Unit, Fin 1 => (1 : z1 K 0))) := by
    intro x
    have hx : x = x.coeff ∅ • (1 : z1 K 0) := by
      apply z1.ext; intro S
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS; simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), ⟨0, Nat.one_pos⟩⟩, rfl⟩)
  have hcard : Fintype.card (Σ _ : Unit, Fin 1) = Module.finrank K (z1 K 0) := by
    rw [z152]; simp
  have hbas := z137 (fun _ : Σ _ : Unit, Fin 1 => (1 : z1 K 0)) hspan hcard
  refine
    { α := Unit
      fin := inferInstance
      dec := inferInstance
      len := fun _ => 1
      deg := fun _ => 0
      gen := fun _ => 1
      len_pos := fun _ => le_rfl
      len_le := fun _ => hp.one_le
      deg_rel := fun _ _ => rfl
      gen_homog := fun _ => z1.z14.one
      nilp := fun _ => by
        apply z1.ext; intro S
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS
        simp [sumVar, z1.z3]
      basis := Classical.choose hbas
      basis_apply := fun q i => by
        rw [Classical.choose_spec hbas ⟨q, i⟩]
        simp }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def stringDecompStep {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (D : z65 K p s) :
    z65 K p (s + 1) := by
  let α' : Type := { x : D.α × Bool // x.2 = false ∨ D.len x.1 ≠ 1 }
  let z : z1 K (s + 1) := embAlg (sumVar K s)
  let y : z1 K (s + 1) := z1.var (Fin.last s)
  let w : z1 K (s + 1) := sumVar K (s + 1)
  have hw : w = z + y := (z244 s).symm
  have hy2 : y * y = 0 := z1.var_mul_self (Fin.last s)
  let len' : α' → ℕ := fun x =>
    if x.1.2 = false then
      if D.len x.1.1 = p then p else D.len x.1.1 + 1
    else
      if D.len x.1.1 = p then p else D.len x.1.1 - 1
  let deg' : α' → ℕ := fun x =>
    if x.1.2 = false then D.deg x.1.1 else D.deg x.1.1 + 1
  let gen' : α' → z1 K (s + 1) := fun x =>
    if x.1.2 = false then
      embAlg (D.gen x.1.1)
    else if D.len x.1.1 = p then
      embAlg (D.gen x.1.1) * y
    else
      z * embAlg (D.gen x.1.1) - ((D.len x.1.1 - 1 : ℕ) : K) • (embAlg (D.gen x.1.1) * y)
  have hlen_pos : ∀ x : α', 1 ≤ len' x := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
  have hlen_le : ∀ x : α', len' x ≤ p := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
  have hdeg_rel : ∀ x : α', len' x < p → 2 * deg' x + len' x = (s + 1) + 1 := by
    intro ⟨⟨q, b⟩, hx⟩ hlt
    dsimp only [len', deg'] at hlt ⊢
    cases b with
    | false =>
        simp only [ite_true] at hlt ⊢
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have := D.deg_rel q hqlt
          omega
    | true =>
        simp only [Bool.true_eq_false, ite_false] at hlt ⊢
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have hrel := D.deg_rel q hqlt
          have hpos := D.len_pos q
          omega
  have hgen_homog : ∀ x : α', (gen' x).z14 (deg' x) := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [gen', deg']
    cases b with
    | false =>
        simp only [ite_true]
        exact z124 (D.gen_homog q)
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hy_hom : y.z14 1 := by
          intro T hT
          simp only [y, z1.var_coeff]
          have hne : T ≠ {Fin.last s} := fun h => hT (by rw [h, Finset.card_singleton])
          simp [hne]
        have hz_hom : z.z14 1 := z124 (z1.z14.z3 _)
        split_ifs with hq
        · exact (z124 (D.gen_homog q)).mul hy_hom
        · have h1 : (z * embAlg (D.gen q)).z14 (D.deg q + 1) := by
            have hmul := hz_hom.mul (z124 (D.gen_homog q))
            simpa [Nat.add_comm] using hmul
          have h2 : (((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)).z14 (D.deg q + 1) :=
            ((z124 (D.gen_homog q)).mul hy_hom).smul _
          rw [sub_eq_add_neg]
          exact h1.add h2.neg
  have hpow_gen2 : ∀ (q : D.α) (k : ℕ),
      w ^ k * (z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)) =
        z ^ (k + 1) * embAlg (D.gen q) +
          ((k : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ k * embAlg (D.gen q) * y) := by
    intro q k
    rw [hw, z46 hy2 k]
    cases k with
    | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, zero_add, pow_one,
          neg_smul, sub_eq_add_neg]
    | succ m =>
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub, Algebra.smul_def, Algebra.smul_def, map_sub]
        have h1 : (((m + 1 : ℕ) : z1 K (s + 1))) =
            algebraMap K (z1 K (s + 1)) ((m + 1 : ℕ) : K) :=
          (map_natCast (algebraMap K (z1 K (s + 1))) (m + 1)).symm
        calc (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) *
              (z * embAlg (D.gen q) - algebraMap K _ ((D.len q - 1 : ℕ) : K) * (embAlg (D.gen q) * y))
            = z ^ (m + 1) * z * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) -
              algebraMap K _ ((m + 1 : ℕ) : K) * algebraMap K _ ((D.len q - 1 : ℕ) : K) *
                z ^ m * embAlg (D.gen q) * (y * y) := by
                  rw [h1, pow_succ z m]; ring
          _ = z ^ (m + 1 + 1) * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) := by
                  rw [hy2, mul_zero, sub_zero, ← pow_succ z (m + 1)]
  have hnilp_z : ∀ q : D.α, z ^ (D.len q) * embAlg (D.gen q) = 0 := by
    intro q
    rw [← embAlg_pow, ← embAlg_mul, D.nilp q, embAlg_zero]
  have hwp : w ^ p = 0 := z1.z68 hp (fun _ : Fin (s + 1) => (1 : K))
  have hnilp : ∀ x : α', w ^ (len' x) * gen' x = 0 := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len', gen']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hw, z46 hy2 (D.len q + 1)]
          have hsub : D.len q + 1 - 1 = D.len q := Nat.add_sub_cancel _ 1
          rw [hsub, add_mul, pow_succ', mul_assoc, hnilp_z q, mul_zero, zero_add]
          calc ((D.len q + 1 : ℕ) : z1 K (s + 1)) * z ^ D.len q * y * embAlg (D.gen q)
              = ((D.len q + 1 : ℕ) : z1 K (s + 1)) * y * (z ^ D.len q * embAlg (D.gen q)) := by ring
            _ = 0 := by rw [hnilp_z q, mul_zero]
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hpow_gen2 q (D.len q - 1)]
          have hpos := D.len_pos q
          have hadd : D.len q - 1 + 1 = D.len q := by omega
          rw [hadd, hnilp_z q, sub_self, zero_smul, add_zero]
  let vec : (Σ x : α', Fin (len' x)) → z1 K (s + 1) :=
    fun p => w ^ (p.2 : ℕ) * gen' p.1
  let sp : Submodule K (z1 K (s + 1)) := Submodule.span K (Set.range vec)
  have hmem_vec : ∀ (x : α') (i : Fin (len' x)), w ^ (i : ℕ) * gen' x ∈ sp :=
    fun x i => Submodule.subset_span ⟨⟨x, i⟩, rfl⟩
  have hblock : ∀ (q : D.α) (k : Fin (D.len q)),
      z ^ (k : ℕ) * embAlg (D.gen q) ∈ sp ∧ z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
    intro q
    let x0 : α' := ⟨(q, false), Or.inl rfl⟩
    by_cases hqp : D.len q = p
    ·
      have hne1 : D.len q ≠ 1 := by omega
      let x1 : α' := ⟨(q, true), Or.inr hne1⟩
      have hlen0 : len' x0 = p := by simp [len', x0, hqp]
      have hlen1 : len' x1 = p := by simp [len', x1, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hgen1 : gen' x1 = embAlg (D.gen q) * y := by simp [gen', x1, hqp]
      have hwy : ∀ k : Fin (D.len q), z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
        intro k
        have hk : (k : ℕ) < len' x1 := by omega
        have hm := hmem_vec x1 ⟨k, hk⟩
        rw [hgen1, hw, z46 hy2 (k : ℕ)] at hm
        have heq : (z ^ (k : ℕ) + ((k : ℕ) : z1 K (s + 1)) * z ^ ((k : ℕ) - 1) * y) *
            (embAlg (D.gen q) * y) = z ^ (k : ℕ) * embAlg (D.gen q) * y := by
          calc _ = z ^ (k : ℕ) * embAlg (D.gen q) * y +
                ((k : ℕ) : z1 K (s + 1)) * z ^ ((k : ℕ) - 1) * embAlg (D.gen q) * (y * y) := by ring
            _ = z ^ (k : ℕ) * embAlg (D.gen q) * y := by rw [hy2, mul_zero, add_zero]
        rwa [heq] at hm
      intro k
      refine ⟨?_, hwy k⟩
      have hk0 : (k : ℕ) < len' x0 := by omega
      have hm := hmem_vec x0 ⟨k, hk0⟩
      rw [hgen0, hw, z46 hy2 (k : ℕ)] at hm
      cases hk : (k : ℕ) with
      | zero => simpa [hk] using hm
      | succ m =>
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hk, hsub] at hm
          have hmlt : m < D.len q := by omega
          have hmy := hwy ⟨m, hmlt⟩
          have hsmul : ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) ∈ sp :=
            sp.smul_mem _ hmy
          have hdiff := sp.sub_mem hm hsmul
          have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
              ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
              z ^ (m + 1) * embAlg (D.gen q) := by
            rw [Algebra.smul_def, map_natCast]; ring
          rwa [heq] at hdiff
    ·
      have hqlt : D.len q < p := by have := D.len_le q; omega
      have hlen0 : len' x0 = D.len q + 1 := by simp [len', x0, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hq_ne0 : ((D.len q : ℕ) : K) ≠ 0 := by
        intro hz
        have hdvd : p ∣ D.len q := (CharP.cast_eq_zero_iff K p (D.len q)).mp hz
        have hpos := D.len_pos q
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      by_cases hq1 : D.len q = 1
      ·
        intro k
        have hk0 : (k : ℕ) = 0 := by omega
        rw [hk0, pow_zero, one_mul]
        have hm0 := hmem_vec x0 ⟨0, by omega⟩
        have hm1 := hmem_vec x0 ⟨1, by omega⟩
        rw [hgen0, pow_zero, one_mul] at hm0
        rw [hgen0, pow_one, hw, add_mul] at hm1
        have hz0 : z * embAlg (D.gen q) = 0 := by
          have := hnilp_z q
          rw [hq1, pow_one] at this
          exact this
        rw [hz0, zero_add, mul_comm y] at hm1
        exact ⟨hm0, hm1⟩
      ·
        let x1 : α' := ⟨(q, true), Or.inr hq1⟩
        have hlen1 : len' x1 = D.len q - 1 := by simp [len', x1, hqp]
        have hgen1 : gen' x1 =
            z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y) := by
          simp [gen', x1, hqp]
        have hwy : ∀ m : ℕ, m < D.len q → z ^ m * embAlg (D.gen q) * y ∈ sp := by
          intro m hm_lt
          by_cases htop : m = D.len q - 1
          ·
            have hm0 := hmem_vec x0 ⟨D.len q, by omega⟩
            rw [hgen0, hw, z46 hy2 (D.len q)] at hm0
            have heq : (z ^ D.len q + ((D.len q : ℕ) : z1 K (s + 1)) * z ^ (D.len q - 1) * y) *
                embAlg (D.gen q) = ((D.len q : ℕ) : K) • (z ^ (D.len q - 1) * embAlg (D.gen q) * y) := by
              rw [add_mul, hnilp_z q, zero_add, Algebra.smul_def, map_natCast]; ring
            rw [heq] at hm0
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hm0
            rw [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
            rwa [htop]
          ·
            have hm1_lt : m + 1 < len' x0 := by omega
            have hm2_lt : m < len' x1 := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, hm1_lt⟩
            have hu2 := hmem_vec x1 ⟨m, hm2_lt⟩
            rw [hgen0, hw, z46 hy2 (m + 1), Nat.add_sub_cancel] at hu1
            rw [hgen1, hpow_gen2 q m] at hu2
            have hdiff := sp.sub_mem hu1 hu2
            have hcoeff : (((m + 1 : ℕ) : K) - ((m : K) - ((D.len q - 1 : ℕ) : K))) =
                ((D.len q : ℕ) : K) := by
              have hpos := D.len_pos q
              rw [Nat.cast_sub hpos]; push_cast; ring
            have heq :
                (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                (z ^ (m + 1) * embAlg (D.gen q) +
                  ((m : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ m * embAlg (D.gen q) * y)) =
                ((D.len q : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) := by
              rw [← hcoeff]
              simp only [Algebra.smul_def, map_sub, map_natCast]
              ring
            rw [heq] at hdiff
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hdiff
            rwa [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
        intro k
        refine ⟨?_, hwy k k.2⟩
        cases hk : (k : ℕ) with
        | zero =>
            have hm0 := hmem_vec x0 ⟨0, by omega⟩
            simpa [hgen0, hk] using hm0
        | succ m =>
            have hmlt : m < D.len q := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, by omega⟩
            rw [hgen0, hw, z46 hy2 (m + 1), Nat.add_sub_cancel] at hu1
            have hmy := sp.smul_mem ((m + 1 : ℕ) : K) (hwy m hmlt)
            have hdiff := sp.sub_mem hu1 hmy
            have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : z1 K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
                z ^ (m + 1) * embAlg (D.gen q) := by
              rw [Algebra.smul_def, map_natCast]; ring
            rwa [heq] at hdiff
  have hspan : ∀ a : z1 K (s + 1), a ∈ sp := by
    have hemb_mem : ∀ u : z1 K s, embAlg u ∈ sp ∧ embAlg u * y ∈ sp := by
      intro u
      have hu : u = ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx :=
        (D.basis.sum_repr u).symm
      rw [hu]
      have hsum1 : embAlg (∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx) =
          ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • (z ^ (idx.2 : ℕ) * embAlg (D.gen idx.1)) := by
        have hlin : ∀ (t : Finset (Σ q : D.α, Fin (D.len q)))
            (f : (Σ q : D.α, Fin (D.len q)) → z1 K s),
            embAlg (∑ i ∈ t, f i) = ∑ i ∈ t, embAlg (f i) := by
          intro t f
          induction t using Finset.induction_on with
          | empty => simp [embAlg_zero]
          | insert a t ha ih => rw [Finset.sum_insert ha, embAlg_add, ih, Finset.sum_insert ha]
        rw [hlin]
        refine Finset.sum_congr rfl fun ⟨q, k⟩ _ => ?_
        rw [embAlg_smul, D.basis_apply, embAlg_mul, embAlg_pow]
      rw [hsum1]
      refine ⟨Submodule.sum_mem sp fun ⟨q, k⟩ _ => Submodule.smul_mem sp _ (hblock q k).1, ?_⟩
      rw [Finset.sum_mul]
      refine Submodule.sum_mem sp fun ⟨q, k⟩ _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem sp _ (hblock q k).2
    intro a
    rw [z247 a]
    exact sp.add_mem (hemb_mem _).1 (hemb_mem _).2
  have hcard : Fintype.card (Σ x : α', Fin (len' x)) = Module.finrank K (z1 K (s + 1)) := by
    rw [Fintype.card_sigma, z152]
    simp only [Fintype.card_fin]
    have hDcard : ∑ q : D.α, D.len q = 2 ^ s := by
      have h1 := Module.finrank_eq_card_basis D.basis
      rw [z152, Fintype.card_sigma] at h1
      simpa using h1.symm
    have hsum : ∑ x : α', len' x = ∑ q : D.α, 2 * D.len q := by
      let g : D.α × Bool → ℕ := fun p =>
        if hp_mem : p.2 = false ∨ D.len p.1 ≠ 1 then len' ⟨p, hp_mem⟩ else 0
      have h0 : ∑ x : α', len' x = ∑ x : α', g x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g]
        rw [dif_pos x.2]
      have h1 : ∑ x : α', len' x = ∑ p : D.α × Bool, g p := by
        rw [h0, ← Finset.sum_subtype (Finset.univ.filter fun p : D.α × Bool => p.2 = false ∨ D.len p.1 ≠ 1)]
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [g]
          split_ifs <;> rfl
        · intro p; simp
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [g, len']
      by_cases hqp : D.len q = p
      · have hne1 : D.len q ≠ 1 := by omega
        have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hne1
        rw [dif_pos hcond, dif_pos (Or.inl rfl)]
        simp only [Bool.true_eq_false, ite_false, ite_true, hqp]
        omega
      · by_cases hq1 : D.len q = 1
        · have hnot : ¬((q, true).2 = false ∨ D.len (q, true).1 ≠ 1) := by
            simp [hq1]
          rw [dif_neg hnot, dif_pos (Or.inl rfl)]
          simp only [ite_true]
          rw [if_neg hqp, hq1]
        · have hpos := D.len_pos q
          have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hq1
          rw [dif_pos hcond, dif_pos (Or.inl rfl)]
          simp only [Bool.true_eq_false, ite_false, ite_true, if_neg hqp]
          omega
    rw [hsum, ← Finset.mul_sum, hDcard, pow_succ, mul_comm]
  have hbas := z137 vec hspan hcard
  refine
    { α := α'
      fin := inferInstance
      dec := inferInstance
      len := len'
      deg := deg'
      gen := gen'
      len_pos := hlen_pos
      len_le := hlen_le
      deg_rel := hdeg_rel
      gen_homog := hgen_homog
      nilp := hnilp
      basis := Classical.choose hbas
      basis_apply := fun x i => Classical.choose_spec hbas ⟨x, i⟩ }
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
def z198 (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) : ∀ s : ℕ, z65 K p s
  | 0 => stringDecompZero K hp
  | s + 1 => stringDecompStep hp hp2 (z198 K hp hp2 s)
end z65
end z145
end
