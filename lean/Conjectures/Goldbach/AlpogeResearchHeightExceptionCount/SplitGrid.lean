import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitSpacing

noncomputable section
namespace Goldbach.Splits
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 4) ℚ

def line (f : Fin 4 → Polynomial ℚ) := eval₂Hom Polynomial.C f

lemma line_eval (P : Poly) (f : Fin 4 → Polynomial ℚ) (r : ℚ) :
    Polynomial.eval r (line f P) = eval (fun i => Polynomial.eval r (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i h => rw [map_mul, Polynomial.eval_mul, h, map_mul, eval_X]; simp [line]

lemma line_bound (P : Poly) : ∃ k : ℕ, ∀ f : Fin 4 → Polynomial ℚ,
    (∀ i, (f i).natDegree ≤ 1) → (line f P).natDegree ≤ k := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun f _ => by simp [line]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun f hf => ?_⟩
    rw [map_add]
    exact Polynomial.natDegree_add_le _ _ |>.trans (max_le_max (ha f hf) (hb f hf))
  | mul_X p i h =>
    obtain ⟨a, ha⟩ := h
    refine ⟨a+1, fun f hf => ?_⟩
    rw [map_mul, show line f (X i) = f i by simp [line]]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha f hf) (hf i))

lemma line_interp (P : Poly) (f : Fin 4 → Polynomial ℚ) (s : Finset ℕ)
    (hk : (line f P).natDegree < s.card)
    (h : ∀ i ∈ s, eval (fun j => Polynomial.eval (i : ℚ) (f j)) P = 0) (t : ℚ) :
    eval (fun j => Polynomial.eval t (f j)) P = 0 := by
  have he : line f P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (line f P)
      (f := fun i : s => (i.val : ℚ))
    · intro i j hij
      exact Subtype.ext (Nat.cast_injective hij)
    · intro i
      rw [line_eval]
      exact h i i.property
    · simpa using hk
  rw [← line_eval, he, Polynomial.eval_zero]

lemma nonzero_slice (P : Poly) (hp : P ≠ 0) {d : ℕ} (hd : P.IsHomogeneous d) :
    ∃ x y : ℚ, ∀ᶠ N : ℕ in atTop, eval ![(N : ℚ), x, y, 1] P ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℚ, eval v (P * X 3) ≠ 0 := by
    by_contra! h
    apply (mul_ne_zero hp (X_ne_zero (3 : Fin 4)))
    exact MvPolynomial.funext fun v => by rw [h, map_zero]
  rw [map_mul, eval_X] at hv
  have h₃ := right_ne_zero_of_mul hv
  let w := (v 3)⁻¹ • v
  have hw : eval w P ≠ 0 := by
    unfold w
    rw [hd.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h₃)) (left_ne_zero_of_mul hv)
  have hw₃ : w 3 = 1 := inv_mul_cancel₀ h₃
  let f : Fin 4 → Polynomial ℚ := ![Polynomial.X, Polynomial.C (w 1), Polynomial.C (w 2), 1]
  have he (r : ℚ) : Polynomial.eval r (line f P) = eval ![r, w 1, w 2, 1] P := by
    rw [line_eval]
    congr 2
    funext i
    fin_cases i <;> simp [f]
  have hn : line f P ≠ 0 := by
    intro hn
    apply hw
    have hh := he (w 0)
    rw [hn, Polynomial.eval_zero, show ![w 0, w 1, w 2, (1 : ℚ)] = w by
      funext i; fin_cases i <;> simp [hw₃]] at hh
    exact hh.symm
  obtain ⟨b, hb⟩ := (line f P).roots.toFinset.finite_toSet.bddAbove
  refine ⟨w 1, w 2, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with N hN
  intro heq
  exact (not_le.mpr hN) (hb (show (N : ℚ) ∈ (line f P).roots.toFinset by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot, he]
    exact heq))

lemma grid_zero (P : Poly) (k : ℕ) (hk : ∀ f : Fin 4 → Polynomial ℚ,
    (∀ i, (f i).natDegree ≤ 1) → (line f P).natDegree ≤ k)
    (N x y : ℚ) {s : Finset ℕ} (hs : k < s.card)
    (h : ∀ i ∈ s, ∀ j ∈ s, eval ![N, (i : ℚ), (j : ℚ), 1] P = 0) :
    eval ![N, x, y, 1] P = 0 := by
  let f : Fin 4 → Polynomial ℚ := ![Polynomial.C N, Polynomial.X, Polynomial.C y, 1]
  have hf (r : ℚ) : (fun j => Polynomial.eval r (f j)) = ![N, r, y, 1] := by
    funext i; fin_cases i <;> simp [f]
  rw [← hf]
  refine line_interp P f s (lt_of_le_of_lt (hk f ?_) hs) ?_ x
  · intro i; fin_cases i <;> simp [f]
  intro i hi
  let g : Fin 4 → Polynomial ℚ := ![Polynomial.C N, Polynomial.C i, Polynomial.X, 1]
  have hg (r : ℚ) : (fun j => Polynomial.eval r (g j)) = ![N, (i : ℚ), r, 1] := by
    funext j; fin_cases j <;> simp [g]
  rw [hf, ← hg]
  refine line_interp P g s (lt_of_le_of_lt (hk g ?_) hs) ?_ y
  · intro j; fin_cases j <;> simp [g]
  intro j hj
  rw [hg]
  exact h i hi j hj

lemma grid_bound (P : Poly) (hp : P ≠ 0) {d : ℕ} (hd : IsHomogeneous P d) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ,
      (∀ i ∈ s, ∀ j ∈ s, i < j → eval ![(N : ℚ), (i : ℚ), (j : ℚ), 1] P = 0) →
      s.card ≤ k := by
  let e := Equiv.swap (1 : Fin 4) 2
  let Q := P * rename e P * (X 1 - X 2)
  have hq : Q ≠ 0 := by
    have hne : rename e P ≠ 0 := by
      rw [← map_zero (rename e : Poly →ₐ[ℚ] Poly)]
      exact (rename_injective _ e.injective).ne hp
    refine mul_ne_zero (mul_ne_zero hp hne) (sub_ne_zero.mpr ?_)
    exact X_injective.ne (by decide : (1 : Fin 4) ≠ 2)
  have hqd : Q.IsHomogeneous (d + d + 1) :=
    (hd.mul (hd.rename_isHomogeneous)).mul ((isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _))
  obtain ⟨x, y, hxy⟩ := nonzero_slice Q hq hqd
  obtain ⟨k, hk⟩ := line_bound Q
  refine ⟨k, ?_⟩
  filter_upwards [hxy] with N hN
  intro s hs
  by_contra! hc
  refine hN (grid_zero Q k hk N x y hc ?_)
  intro i hi j hj
  unfold Q
  rw [map_mul, map_mul, eval_rename, map_sub, eval_X, eval_X]
  have he : ![(N : ℚ), (i : ℚ), (j : ℚ), 1] ∘ e = ![(N : ℚ), (j : ℚ), (i : ℚ), 1] := by
    funext l; fin_cases l <;> rfl
  rw [he]
  rcases lt_trichotomy i j with h|h|h
  · rw [hs i hi j hj h, zero_mul, zero_mul]
  · subst j; simp
  · rw [hs j hj i hi h, mul_zero, zero_mul]

end Goldbach.Splits
