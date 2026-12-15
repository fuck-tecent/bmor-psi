import Conjectures.Goldbach.Anon16Fermat7p11.Part2Curves

namespace F711.Descent
open Polynomial
open scoped Pointwise

section
variable {G : Type*} [AddCommGroup G]

/-- A single generator modulo doubling generates a subgroup of odd exponent
quotient when the group is finitely generated. -/
theorem odd_multiple [Module.Finite ℤ G] (R : G)
    (h : ∀ X : G, ∃ Y : G, X = 2 • Y ∨ X = R + 2 • Y) :
    ∃ r : ℤ, ¬ (2 : ℤ) ∣ r ∧ ∀ X : G, ∃ a : ℤ, a • R = r • X := by
  let I := Ideal.span {(2 : ℤ)}
  let N := Submodule.span ℤ {R}
  let M : Submodule ℤ G := ⊤
  have ht : M ≤ N ⊔ I • M := by
    intro X _
    obtain ⟨Y,hY⟩ := h X
    have hy : (2:ℕ) • Y ∈ I • M := by
      rw [← natCast_zsmul]
      exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) (Submodule.mem_top)
    rcases hY with e|e
    · rw [e]
      exact (show I • M ≤ N ⊔ I • M from le_sup_right) hy
    · rw [e]
      exact Submodule.mem_sup.mpr ⟨R,Submodule.subset_span (by simp),_,hy,rfl⟩
  obtain ⟨r,hr,he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top : M.FG) le_rfl ht
  have hd : (2 : ℤ) ∣ r-1 := Ideal.mem_span_singleton.mp hr
  exact ⟨r,by omega,fun X => Submodule.mem_span_singleton.mp
    (he (Submodule.smul_mem_pointwise_smul X r M Submodule.mem_top))⟩

theorem relation_of_double_cover [Module.Finite ℤ G] (R : G)
    (h : ∀ X : G, ∃ Y : G, X = 2 • Y ∨ X = R + 2 • Y) (P Q : G) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • P + b • Q = 0 := by
  obtain ⟨r,hr,H⟩ := odd_multiple R h
  have hn : r ≠ 0 := fun e => hr (e ▸ dvd_zero _)
  obtain ⟨m,hm⟩ := H P
  obtain ⟨n,hn'⟩ := H Q
  by_cases h0 : m = 0
  · exact ⟨r,0,Or.inl hn,by rw [← hm,h0,zero_smul,zero_smul,add_zero]⟩
  refine ⟨n*r,-(m*r),Or.inr (neg_ne_zero.mpr (mul_ne_zero h0 hn)),?_⟩
  rw [neg_smul,mul_smul,mul_smul,← hm,← hn',smul_comm n m,add_neg_cancel]

theorem torsion_of_doubling [Module.Finite ℤ G] (h : ∀ X : G, ∃ Y : G, X = 2 • Y)
    (P : G) : ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  obtain ⟨r,hr,H⟩ := odd_multiple (0:G) (fun X => by
    obtain ⟨Y,hy⟩ := h X
    exact ⟨Y,Or.inl hy⟩)
  obtain ⟨a,ha⟩ := H P
  rw [smul_zero] at ha
  refine ⟨r.natAbs,by omega,?_⟩
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h,← ha]
  · rw [abs_of_nonpos h,neg_smul,← ha,neg_zero]

theorem double_cover_of_map {A : Type*} [AddCommGroup A]
    (δ : G →+ A) (ker : ∀ X, δ X = 0 → ∃ Y, X = 2 • Y)
    (R : G) (image : ∀ X, δ X = 0 ∨ δ X = δ R) :
    ∀ X : G, ∃ Y : G, X = 2 • Y ∨ X = R + 2 • Y := by
  intro X
  rcases image X with h|h
  · obtain ⟨Y,e⟩ := ker X h
    exact ⟨Y,Or.inl e⟩
  · obtain ⟨Y,e⟩ := ker (X-R) (by rw [map_sub,h,sub_self])
    exact ⟨Y,Or.inr (sub_eq_iff_eq_add'.mp e)⟩

end

theorem dependent_of_descent {p : K[X]} [Module.Finite ℤ (Jac p)]
    {A : Type*} [AddCommGroup A] (δ : Jac p →+ A)
    (ker : ∀ X, δ X = 0 → ∃ Y, X = 2 • Y)
    (R : Jac p) (image : ∀ X, δ X = 0 ∨ δ X = δ R)
    (P Q : Jac p) : Dependent P Q :=
  relation_of_double_cover R (double_cover_of_map δ ker R image) P Q

end F711.Descent
