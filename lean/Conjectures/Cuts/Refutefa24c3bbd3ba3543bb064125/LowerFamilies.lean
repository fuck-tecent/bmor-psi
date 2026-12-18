import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerSecondVariation

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerFamilies
open Matrix Filter LowerTangent
open scoped Topology Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem block_entry (m : ℕ) (V : Big m) (hV : BlockDiagonal m V)
    (a b : Fin 3) (i j : Fin m) :
    V (i,a) (j,b) = if a = b then block m a a V i j else 0 := by
  by_cases h : a = b
  · subst b; simp [block_apply]
  · exact (hV _ _ h).trans (ite_eq_right h).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unitary_block (m : ℕ) (V : Big m) (hV : Vᴴ * V = 1)
    (hB : BlockDiagonal m V) (a : Fin 3) :
    (block m a a V)ᴴ * block m a a V = 1 := by
  ext i j
  calc ((block m a a V)ᴴ * block m a a V) i j = (Vᴴ * V) (i,a) (j,a) := by
         rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
         apply Finset.sum_congr rfl
         intro k _
         rw [Finset.sum_eq_single a]
         · rfl
         · intro b _ hba
           simp only [conjTranspose_apply, hB (k,b) (i,a) hba, star_zero, zero_mul]
         · simp
       _ = (1 : Big m) (i,a) (j,a) := congrArg (fun M : Big m => M (i,a) (j,a)) hV
       _ = (1 : Small m) i j := by simp [Matrix.one_apply]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def listMatrix (j : Fin 3) : Small 6 :=
  diagonal (fun i => (lists j i : ℂ))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def orbit (j : Fin 3) : Set (Small 6) :=
  {Y | ∃ U : Small 6, Uᴴ * U = 1 ∧ Y = U * listMatrix j * Uᴴ}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem listMatrix_star (j : Fin 3) : (listMatrix j)ᴴ = listMatrix j := by
  ext a b
  by_cases h : a = b
  · subst b; simp [listMatrix, conjTranspose_apply]
  · simp [listMatrix, conjTranspose_apply, h, Ne.symm h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbit_hermitian (j : Fin 3) (Y : Small 6) (hY : Y ∈ orbit j) : Yᴴ = Y := by
  obtain ⟨U, _, rfl⟩ := hY
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, listMatrix_star, Matrix.mul_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbit_compact (j : Fin 3) : IsCompact (orbit j) := by
  have he : orbit j = (fun U : Small 6 => U * listMatrix j * Uᴴ) '' {U | Uᴴ * U = 1} := by
    ext Y
    constructor
    · rintro ⟨U, hu, rfl⟩; exact ⟨U, hu, rfl⟩
    · rintro ⟨U, hu, rfl⟩; exact ⟨U, hu, rfl⟩
  rw [he]
  exact isCompact_unitaries.image (by fun_prop)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem representatives_subseq (Y : Fin 3 → ℕ → Small 6)
    (hY : ∀ j n, Y j n ∈ orbit j) :
    ∃ (φ : ℕ → ℕ) (Y₀ : Fin 3 → Small 6), StrictMono φ ∧
      (∀ j, Y₀ j ∈ orbit j) ∧
      ∀ j, Tendsto (fun n => Y j (φ n)) atTop (𝓝 (Y₀ j)) := by
  have hc : IsCompact {f : Fin 3 → Small 6 | ∀ j, f j ∈ orbit j} :=
    isCompact_pi_infinite (fun j => orbit_compact j)
  have hm (n : ℕ) : (fun j => Y j n) ∈ {f : Fin 3 → Small 6 | ∀ j, f j ∈ orbit j} :=
    fun j => hY j n
  obtain ⟨Y₀, h₀, φ, hφ, ht⟩ := hc.tendsto_subseq hm
  refine ⟨φ, Y₀, hφ, (fun j => h₀ j), ?_⟩
  intro j
  exact (continuous_apply j).continuousAt.tendsto.comp ht
end AimeOrbitProof.LowerFamilies
