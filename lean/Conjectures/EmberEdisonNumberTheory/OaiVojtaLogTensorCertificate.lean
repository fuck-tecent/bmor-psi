import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogTensorCertificate.Geometry_InvariantTheory_TensorCertificate

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLogTensorCertificate :
    ((∀ {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
      [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
      (n : ι → ℕ), (∀ i, Module.finrank K (E i) = n i) →
      ∀ (t : MultilinearMap (RingHom.id K) E K), t ≠ 0 →
      ∃ (e : ∀ i, Module.Basis (Fin (n i)) K (E i))
        (w : ∀ i, Fin (n i) → ℕ) (m : ℕ) (q : K),
        0 < m ∧ q ≠ 0 ∧ (∀ i, Monotone (w i)) ∧
        (∀ i, (∑ j, w i j) = m) ∧
        (∀ (O : ValuationSubring K) (b : ∀ i, Module.Basis (Fin (n i)) K (E i)),
          (∀ i j k, j < k → (e i).repr (b i j) k = 0) →
          ∀ c : K, (∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) →
          c ^ m * q * (∏ i, ∏ j, ((e i).repr (b i j) j) ^ w i j) ∈ O) ∧
        (∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v →
          ∀ (b : ∀ i, Module.Basis (Fin (n i)) K (E i)),
          (∀ i j k, j < k → (e i).repr (b i j) k = 0) →
          ∀ (d : ∀ i, Fin (n i) → ℝ) (c : ℝ),
          (∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) →
          v q * (∏ i, ∏ j, v ((e i).repr (b i j) j) ^ w i j) ≤
            c ^ m * (∏ i, ∏ j, d i j ^ w i j))) ∧
    (∀ {K : Type} [Field K] {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
      (O : ValuationSubring K) (e b : Module.Basis (Fin n) K E),
      ∃ c : Module.Basis (Fin n) K E, (∀ j k, j < k → e.repr (c j) k = 0) ∧
        (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O))) := by
  constructor
  · intro K ι _ _ _ E _ _ _ n hdim t ht
    obtain ⟨C⟩ := OAI.NumberTheory.Vojta.Geometry.InvariantTheory.tensorPrinciple.exists_cert n hdim ht
    exact ⟨C.basis, C.w, C.m, C.q, C.m_pos, C.q_ne, C.w_mono, C.w_sum, C.mem, C.le⟩
  · exact OAI.NumberTheory.Vojta.Geometry.InvariantTheory.tensorPrinciple.triangulate
