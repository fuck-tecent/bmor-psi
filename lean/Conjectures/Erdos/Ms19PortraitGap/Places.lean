import Conjectures.Erdos.Ms19PortraitGap.Orbit
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Integral and polar orbits for a valuation trivial on the rationals. -/
namespace Portrait

open IsLocalRing Polynomial
variable {K : Type} [Field K]

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  {c z : K} {m n : ℕ}

def Bounded (c z : K) := ∃ m n : ℕ, 0 < n ∧ it c z (m+n) = it c z m

lemma bounded_it (h : Bounded c z) (j : ℕ) : Bounded c (it c z j) := by
  obtain ⟨m,n,hn,he⟩ := h
  refine ⟨m,n,hn,?_⟩
  rw [← it_add,← it_add,Nat.add_comm _ j,Nat.add_comm m j,it_add,it_add c z j m,he]

lemma radius (h : Bounded c z) : v z ≤ 1 ∨ (v z)^2 ≤ v c := by
  by_contra! hh
  obtain ⟨m,n,hn,he⟩ := h
  have e (i : ℕ) : 1 < v (it c z i) ∧ v c < v (it c z i) ^ 2 ∧
      v (it c z i) < v (it c z (i+1)) := by
    have aux (i : ℕ) (u : 1 < v (it c z i)) (w : v c < v (it c z i)^2) :
        v (it c z i) < v (it c z (i+1)) := by
      rw [it_succ, v.map_add_eq_of_lt_left (by rw [map_pow]; exact w),map_pow]
      exact lt_self_pow₀ u (by decide)
    induction i with
    | zero => exact ⟨hh.1,hh.2,aux 0 hh.1 hh.2⟩
    | succ i ih =>
      have u := ih.1.trans ih.2.2
      have w := ih.2.1.trans (pow_lt_pow_left₀ ih.2.2 zero_le (by decide : 2 ≠ 0))
      exact ⟨u,w,aux _ u w⟩
  have inc : StrictMono (fun i => v (it c z i)) :=
    strictMono_nat_of_lt_succ fun i => (e i).2.2
  exact (Nat.ne_of_lt (by omega : m < m+n)) (inc.injective (congrArg v he.symm))

lemma integral_orbit (h : Bounded c z) (hc : v c ≤ 1) : v z ≤ 1 := by
  rcases radius v h with e|e
  · exact e
  by_contra! g
  exact (e.trans hc).not_gt (one_lt_pow₀ g (by decide))

lemma polar_orbit (h : Bounded c z) (hc : 1 < v c) : (v z)^2 = v c := by
  have hh : (v z)^2 ≤ v c := by
    rcases radius v h with e|e
    · exact (pow_le_one₀ zero_le e).trans hc.le
    · exact e
  refine hh.antisymm (not_lt.mp fun he => ?_)
  have e : v (it c z 1) = v c := by
    rw [it_succ,it_zero,v.map_add_eq_of_lt_right (by rw [map_pow]; exact he)]
  have hx := radius v (bounded_it h 1)
  rw [e] at hx
  exact hx.elim hc.not_ge (lt_self_pow₀ hc (by decide : 1 < 2)).not_ge

end

section
variable [CharZero K] {c : K}

lemma residue_char_zero (O : ValuationSubring K) (h : ∀ r : ℚ, (r : K) ∈ O) :
    CharZero (ResidueField O) := by
  let f := (algebraMap ℚ K).codRestrict O.toSubring (fun r => h r)
  let g := (residue O).comp f
  exact charZero_of_injective_ringHom g.injective

lemma origin (ht : Transcendental ℚ c) :
    ∃ O : ValuationSubring K, CharZero (ResidueField O) ∧ O.valuation c < 1 := by
  let A := (aeval c : Polynomial ℚ →ₐ[ℚ] K).range
  let e : Polynomial ℚ ≃ₐ[ℚ] A := AlgEquiv.ofInjective _ (transcendental_iff_injective.mp ht)
  let f : A.toSubring →+* ℚ := (evalRingHom 0).comp e.symm.toRingHom
  obtain ⟨O,ho,hx⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := A.toSubring) (RingHom.ker f) (RingHom.ker_ne_top f)
  refine ⟨O,residue_char_zero O (fun r => ho (A.algebraMap_mem r)),O.mem_nonunits_iff.mp ?_⟩
  apply hx
  refine ⟨e X,?_,?_⟩
  · change eval 0 (e.symm (e X)) = 0
    rw [e.symm_apply_apply,eval_X]
  · exact aeval_X c

end
end Portrait
