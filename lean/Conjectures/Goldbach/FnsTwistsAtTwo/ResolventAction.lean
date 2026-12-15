import Conjectures.Goldbach.FnsTwistsAtTwo.QuarticSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.QuarticSeparation.Resolvent

variable {K : Type*} [Field K] {a b : K} (R : Resolvent a b) (g : K ≃+* K)

private def signed (bit : Bool) (x : K) : K := if bit then -x else x

private theorem sign_of_sq_eq {x y : K} (h : y ^ 2 = x ^ 2) :
    ∃ bit : Bool, y = signed bit x := by
  have he : (y - x) * (y + x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with hs | hs
  · exact ⟨false, sub_eq_zero.mp hs⟩
  · exact ⟨true, add_eq_zero_iff_eq_neg.mp hs⟩

private theorem signs_of_fixed_data (hb : g b = b) (he : g R.eta = R.eta)
    (hz : g R.zeta = R.zeta) :
    (∃ e : Bool, g R.r₀ = signed e R.r₀) ∧ (∃ e : Bool, g R.r₁ = signed e R.r₁) ∧
      (∃ e : Bool, g R.r₂ = signed e R.r₂) := by
  refine ⟨sign_of_sq_eq ?_, sign_of_sq_eq ?_, sign_of_sq_eq ?_⟩
  · rw [← map_pow, R.r₀_sq, map_add, map_neg, hb, he]
  · rw [← map_pow, R.r₁_sq, map_add, map_neg, map_mul, hb, hz, he]
  · rw [← map_pow, R.r₂_sq, map_add, map_neg, map_mul, map_pow, hb, hz, he]

/-- A fixed product permits an even choice of signs, including when one of the
radicals is zero and its sign can be chosen freely. -/
private theorem even_signs [CharZero K] (ha : g a = a) (hb : g b = b)
    (he : g R.eta = R.eta) (hz : g R.zeta = R.zeta) :
    ∃ e₀ e₁ : Bool, g R.r₀ = signed e₀ R.r₀ ∧ g R.r₁ = signed e₁ R.r₁ ∧
      g R.r₂ = signed (Bool.xor e₀ e₁) R.r₂ := by
  obtain ⟨⟨e₀, h₀⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ := R.signs_of_fixed_data g hb he hz
  by_cases ha₀ : a = 0
  · have hprod : R.r₀ * R.r₁ * R.r₂ = 0 := R.prod.trans ha₀
    rcases mul_eq_zero.mp hprod with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have hxor : Bool.xor (Bool.xor e₁ e₂) e₁ = e₂ := by cases e₁ <;> cases e₂ <;> rfl
        refine ⟨Bool.xor e₁ e₂, e₁, ?_, h₁, ?_⟩
        · simp [h, signed]
        · simpa only [hxor] using h₂
      · have hxor : Bool.xor e₀ (Bool.xor e₀ e₂) = e₂ := by cases e₀ <;> cases e₂ <;> rfl
        refine ⟨e₀, Bool.xor e₀ e₂, h₀, ?_, ?_⟩
        · simp [h, signed]
        · simpa only [hxor] using h₂
    · exact ⟨e₀, e₁, h₀, h₁, by simp [h, signed]⟩
  · have hneg : -a ≠ a := by
      intro h
      have hm : 2 * a = 0 := by linear_combination -h
      exact (mul_ne_zero (by norm_num) ha₀) hm
    have hp : signed e₀ R.r₀ * signed e₁ R.r₁ * signed e₂ R.r₂ = a := by
      simpa only [map_mul, h₀, h₁, h₂, ha] using congrArg g R.prod
    have heven : e₂ = Bool.xor e₀ e₁ := by
      cases e₀ <;> cases e₁ <;> cases e₂ <;> simp [signed, R.prod, hneg] at hp ⊢
    exact ⟨e₀, e₁, h₀, h₁, heven ▸ h₂⟩

private def rootIndex : Bool → Bool → Fin 4 → Fin 4
  | false, false => id
  | false, true => ![1, 0, 3, 2]
  | true, false => ![2, 3, 0, 1]
  | true, true => ![3, 2, 1, 0]

private theorem map_root_even_signs {e₀ e₁ : Bool} (h₀ : g R.r₀ = signed e₀ R.r₀)
    (h₁ : g R.r₁ = signed e₁ R.r₁) (h₂ : g R.r₂ = signed (Bool.xor e₀ e₁) R.r₂) (i : Fin 4) :
    g (R.root i) = R.root (rootIndex e₀ e₁ i) := by
  cases e₀ <;> cases e₁ <;> fin_cases i <;> simp [root, rootIndex, signed, h₀, h₁, h₂] <;> ring

private theorem rootIndex_eq_self_iff (e₀ e₁ : Bool) (i : Fin 4) :
    rootIndex e₀ e₁ i = i ↔ e₀ = false ∧ e₁ = false := by
  cases e₀ <;> cases e₁ <;> fin_cases i <;> decide

theorem fixes_roots_of_fixes_radicals (h₀ : g R.r₀ = R.r₀) (h₁ : g R.r₁ = R.r₁)
    (h₂ : g R.r₂ = R.r₂) (j : Fin 4) : g (R.root j) = R.root j :=
  R.map_root_even_signs g (e₀ := false) (e₁ := false) h₀ h₁ h₂ j

/-- Each radical is recovered by adding the first root to another root and dividing by `2`. -/
theorem fixes_radicals_of_fixes_roots [CharZero K] (h : ∀ j : Fin 4, g (R.root j) = R.root j) :
    g R.r₀ = R.r₀ ∧ g R.r₁ = R.r₁ ∧ g R.r₂ = R.r₂ := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  simp [root] at h₀ h₁ h₂ h₃
  have hc {x y : K} (h : 2 * (x - y) = 0) : x = y :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
  exact ⟨hc (by linear_combination h₀ + h₁), hc (by linear_combination h₀ + h₂),
    hc (by linear_combination h₀ + h₃)⟩

theorem fixes_all_of_fixes_one [CharZero K] (ha : g a = a) (hb : g b = b)
    (he : g R.eta = R.eta) (hz : g R.zeta = R.zeta) (hinj : Function.Injective R.root)
    {i : Fin 4} (hi : g (R.root i) = R.root i) : ∀ j : Fin 4, g (R.root j) = R.root j := by
  obtain ⟨e₀, e₁, h₀, h₁, h₂⟩ := R.even_signs g ha hb he hz
  have hindex := hinj ((R.map_root_even_signs g h₀ h₁ h₂ i).symm.trans hi)
  obtain ⟨rfl, rfl⟩ := (rootIndex_eq_self_iff e₀ e₁ i).mp hindex
  exact R.fixes_roots_of_fixes_radicals g h₀ h₁ h₂

theorem all_fixed_or_all_moved [CharZero K] (ha : g a = a) (hb : g b = b)
    (he : g R.eta = R.eta) (hz : g R.zeta = R.zeta) (hinj : Function.Injective R.root) :
    (∀ j : Fin 4, g (R.root j) = R.root j) ∨ (∀ j : Fin 4, g (R.root j) ≠ R.root j) := by
  classical
  by_cases h : ∃ j : Fin 4, g (R.root j) = R.root j
  · obtain ⟨j, hj⟩ := h
    exact Or.inl (R.fixes_all_of_fixes_one g ha hb he hz hinj hj)
  · exact Or.inr fun j hj => h ⟨j, hj⟩

/-- On the quartic roots, the square of an automorphism fixing the radicands acts trivially. -/
theorem map_twice_root (hb : g b = b) (he : g R.eta = R.eta) (hz : g R.zeta = R.zeta)
    (j : Fin 4) : g (g (R.root j)) = R.root j := by
  obtain ⟨⟨e₀, h₀⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ := R.signs_of_fixed_data g hb he hz
  have h (x : K) (e : Bool) (hx : g x = signed e x) : g (g x) = x := by
    cases e
    · have hx' : g x = x := hx
      rw [hx', hx']
    · have hx' : g x = -x := hx
      rw [hx', map_neg, hx', neg_neg]
  exact R.fixes_roots_of_fixes_radicals (g.trans g) (h _ _ h₀) (h _ _ h₁) (h _ _ h₂) j

end Conjectures.Goldbach.FnsTwistsAtTwoAux.QuarticSeparation.Resolvent
