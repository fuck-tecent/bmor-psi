import Mathlib

namespace GU
open MvPolynomial Finset
variable {p n : ℕ} [Fact p.Prime]

private def quadDiff (ψ : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∃ B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p), ∀ h, ∃ c : ZMod p,
    ∀ x : Fin n → ZMod p, eval (x+h) ψ - eval x ψ = c + ∑ i, B h i * x i

private lemma quadConst (a : ZMod p) : quadDiff (C a : MvPolynomial (Fin n) _) := by
  refine ⟨0, fun h => ⟨0, fun x => ?_⟩⟩
  simp

private lemma quadOne (i : Fin n) (a : ZMod p) : quadDiff (C a * X i) := by
  refine ⟨0, fun h => ⟨a * h i, fun x => ?_⟩⟩
  simp
  <;> ring

private lemma quadTwo (i j : Fin n) (a : ZMod p) : quadDiff (C a * X i * X j) := by
  let B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun h k => (if i = k then a * h j else 0) + (if j = k then a * h i else 0)
      map_add' := by
        intro u v
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro r u
        funext k
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  refine ⟨B, fun h => ⟨a * h i * h j, fun x => ?_⟩⟩
  change eval (x+h) _ - eval x _ = _ +
    ∑ k, ((if i = k then a * h j else 0) + (if j = k then a * h i else 0)) * x k
  simp [add_mul, sum_add_distrib, ite_mul]
  <;> ring

private lemma quadMon (s : Fin n →₀ ℕ) (a : ZMod p) :
    (monomial s a).totalDegree ≤ 2 → quadDiff (monomial s a) := by
  let P : MvPolynomial (Fin n) (ZMod p) → Prop := fun f =>
    (f.totalDegree ≤ 1 → (∃ b, f = C b) ∨ (∃ b i, f = C b * X i)) ∧
    (f.totalDegree ≤ 2 → quadDiff f)
  suffices H : P (monomial s a) from H.2
  apply induction_on_monomial (motive := P)
  · intro b
    exact ⟨fun _ => Or.inl ⟨b,rfl⟩,fun _ => quadConst b⟩
  intro f i ih
  by_cases hf : f = 0
  · rw [hf,zero_mul]
    exact ⟨fun _ => Or.inl ⟨0,map_zero C |>.symm⟩,fun _ => by simpa using (quadConst (n := n) (0 : ZMod p))⟩
  have hd : (f * X i).totalDegree = f.totalDegree + 1 := by
    rw [totalDegree_mul_of_isDomain hf (X_ne_zero i),totalDegree_X]
  constructor
  · intro h
    exact Or.inr ⟨f.coeff 0,i,congrArg (fun g => g * X i)
      (totalDegree_eq_zero_iff_eq_C.mp (show f.totalDegree = 0 by omega))⟩
  intro h
  rcases ih.1 (by omega) with ⟨b,rfl⟩|⟨b,j,rfl⟩
  · exact quadOne i b
  · exact quadTwo j i b

private lemma quadPlus {f g : MvPolynomial (Fin n) (ZMod p)}
    (hf : quadDiff f) (hg : quadDiff g) : quadDiff (f+g) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨B+D,fun h => ?_⟩
  obtain ⟨c,hc⟩ := hB h
  obtain ⟨d,hd⟩ := hD h
  refine ⟨c+d,fun x => ?_⟩
  simp only [map_add,LinearMap.add_apply,Pi.add_apply,add_mul,sum_add_distrib]
  linear_combination hc x + hd x

theorem poly_diff (ψ : MvPolynomial (Fin n) (ZMod p)) (hd : ψ.totalDegree ≤ 2) :
    ∃ B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p), ∀ h, ∃ c : ZMod p,
      ∀ x : Fin n → ZMod p, MvPolynomial.eval (x+h) ψ - MvPolynomial.eval x ψ =
        c + ∑ i, B h i * x i := by
  classical
  change quadDiff ψ
  have aux (s : Finset (Fin n →₀ ℕ)) (hs : s ⊆ ψ.support) :
      quadDiff (∑ j ∈ s, monomial j (ψ.coeff j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (quadConst (n := n) (0 : ZMod p))
    | @insert j s hj ih =>
      rw [sum_insert hj]
      apply quadPlus _ (ih ((subset_insert _ _).trans hs))
      exact quadMon _ _ ((totalDegree_monomial_le _ _).trans
        ((le_totalDegree (hs (mem_insert_self _ _))).trans hd))
  simpa using aux ψ.support (by rfl)
end GU
