import Conjectures.Erdos.Ms19VojtaProductCount.Polynomials

-- Pairs

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open MvPolynomial

section

variable {K : Type*} [Field K] [CharZero K] {m d : ℕ} {x y : ℕ → K} {u v w z : K}

def pairTest (x : ℕ → K) (m d : ℕ) (y : ℕ → K) (u v : K) : Prop :=
  ∃ p ∈ tests m d, aeval (fun i : Fin m => x i) p = u ∧
    aeval (fun i : Fin m => y i) p = v

def good (x : ℕ → K) (m d : ℕ) : Prop :=
  ∀ (y : ℕ → K) (v : K), pairTest x m d y 0 v → v = 0

theorem pair_mono {e : ℕ} (h : d ≤ e) (ht : pairTest x m d y u v) :
    pairTest x m e y u v := by
  obtain ⟨p,hp,hu,hv⟩ := ht
  exact ⟨p,tests_mono m h hp,hu,hv⟩

theorem good_of_avoid (h : aeval (fun i : Fin m => x i) (avoid m d) ≠ 0) :
    good x m d := by
  intro y v ht
  obtain ⟨p,hp,hu,rfl⟩ := ht
  by_cases hp' : p = 0
  · rw [hp', map_zero]
  · rw [avoid, map_prod] at h
    exact (Finset.prod_ne_zero_iff.mp h p (Finset.mem_erase.mpr ⟨hp',hp⟩) hu).elim

theorem pair_start_zero (x y : ℕ → K) (m : ℕ) : pairTest x m 0 y 0 0 :=
  ⟨0, by simp [tests], map_zero _, map_zero _⟩

theorem pair_start_one (x y : ℕ → K) (m : ℕ) : pairTest x m 0 y 1 1 :=
  ⟨1, by simp [tests], map_one _, map_one _⟩

theorem pair_start_val (x y : ℕ → K) (i : ℕ) (hi : i < m) :
    pairTest x m 0 y (x i) (y i) :=
  ⟨X ⟨i,hi⟩, by simp [tests], aeval_X _ _, aeval_X _ _⟩

theorem pair_sub (ha : pairTest x m d y u v) (hb : pairTest x m d y w z) :
    pairTest x m (d+1) y (u-w) (v-z) := by
  obtain ⟨p,hp,rfl,rfl⟩ := ha
  obtain ⟨q,hq,rfl,rfl⟩ := hb
  exact ⟨p-q, tests_sub hp hq, map_sub _ _ _, map_sub _ _ _⟩

theorem pair_mul (ha : pairTest x m d y u v) (hb : pairTest x m d y w z) :
    pairTest x m (d+1) y (u*w) (v*z) := by
  obtain ⟨p,hp,rfl,rfl⟩ := ha
  obtain ⟨q,hq,rfl,rfl⟩ := hb
  exact ⟨p*q, tests_mul hp hq, map_mul _ _ _, map_mul _ _ _⟩

theorem independent_of_pairs (a : Fin m → K)
    (h : ∀ t : Fin m → K, ∃ S : Subring (K × K),
      (∀ i, (a i, t i) ∈ S) ∧ ∀ z : K, ((0 : K), z) ∈ S → z = 0) :
    AlgebraicIndependent ℚ a := by
  have : Algebra.IsAlgebraic ℤ ℚ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).mpr inferInstance
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro p hp
  apply MvPolynomial.map_injective (algebraMap ℤ K) (FaithfulSMul.algebraMap_injective ℤ K)
  rw [map_zero]
  apply MvPolynomial.funext
  intro t
  obtain ⟨S,hS,h0⟩ := h t
  have mem : (aeval a p, aeval t p) ∈ S := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C, algebraMap_int_eq, Int.coe_castRingHom]
      exact intCast_mem S c
    | add p q hp hq =>
      rw [map_add, map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      exact S.mul_mem hp (hS i)
  rw [hp] at mem
  rw [eval_map, map_zero]
  exact h0 _ mem

end

end OAI.NumberTheory.EffectiveVojta.Product

end
