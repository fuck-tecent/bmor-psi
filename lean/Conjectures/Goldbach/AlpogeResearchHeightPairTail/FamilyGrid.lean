import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyBound

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

open MvPolynomial

variable {σ : Type}
def line (f : σ → Polynomial ℚ) := eval₂Hom Polynomial.C f

lemma line_eval (P : MvPolynomial σ ℚ) (f : σ → Polynomial ℚ) (r : ℚ) :
    Polynomial.eval r (line f P) = eval (fun i => Polynomial.eval r (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i h => rw [map_mul, Polynomial.eval_mul, h, map_mul, eval_X]; simp [line]

lemma line_bound (P : MvPolynomial σ ℚ) : ∃ k : ℕ, ∀ f : σ → Polynomial ℚ,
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

lemma line_interp (P : MvPolynomial σ ℚ) (f : σ → Polynomial ℚ) (s : Finset ℕ)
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


variable [DecidableEq σ]

def moving (v : σ → ℚ) (i : σ) (j : σ) : Polynomial ℚ :=
  if j = i then Polynomial.X else Polynomial.C (v j)

lemma moving_apply (v : σ → ℚ) (i : σ) (r : ℚ) :
    (fun j => Polynomial.eval r (moving v i j)) = Function.update v i r := by
  funext j
  by_cases h : j = i
  · subst j; simp [moving]
  · simp [moving, h]

lemma grid_points (P : MvPolynomial σ ℚ) (v : σ → ℚ) (hv : eval v P ≠ 0) :
    ∀ (d : ℕ), (∀ f : σ → Polynomial ℚ,
      (∀ i, (f i).natDegree ≤ 1) → (line f P).natDegree ≤ d) →
    ∀ (r : σ → Finset ℕ) (s : Finset σ), (∀ i ∈ s, d < (r i).card) →
    ∃ g : σ → ℕ, (∀ i ∈ s, g i ∈ r i) ∧
      eval (fun i => if i ∈ s then (g i : ℚ) else v i) P ≠ 0 := by
  intro d hd r s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => 0, by simp, by simpa using hv⟩
  | @insert i s hi ih =>
    intro hr
    obtain ⟨g, hg, he⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    let w := fun j => if j ∈ s then (g j : ℚ) else v j
    have hex : ∃ a ∈ r i, eval (Function.update w i (a : ℚ)) P ≠ 0 := by
      by_contra! h
      have hf (j : σ) : (moving w i j).natDegree ≤ 1 := by
        unfold moving; split <;> simp
      have hh := line_interp P (moving w i) (r i)
        ((hd _ hf).trans_lt (hr i (Finset.mem_insert_self ..)))
        (fun a ha => by rw [moving_apply]; exact h a ha) (w i)
      rw [moving_apply, Function.update_eq_self] at hh
      exact he hh
    obtain ⟨a, ha, hne⟩ := hex
    refine ⟨Function.update g i a, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; simpa using ha
      · simp only [Function.update_of_ne e]
        exact hg j ((Finset.mem_insert.mp hj).resolve_left e)
    · convert hne using 3
      funext j
      by_cases e : j = i
      · subst j; simp
      · simp [w, e]

variable {k : ℕ}

lemma nonzero_slice (P : MvPolynomial (A k) ℚ) (hp : P ≠ 0) {d : ℕ} (hd : P.IsHomogeneous d) :
    ∃ w : A k → ℚ, w (.inl 1) = 1 ∧
      ∀ᶠ N : ℕ in atTop, eval (Function.update w (.inl 0) (N : ℚ)) P ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : A k → ℚ, eval v (P * X (.inl 1)) ≠ 0 := by
    by_contra! h
    apply (mul_ne_zero hp (X_ne_zero (.inl 1 : A k)))
    exact MvPolynomial.funext fun v => by rw [h, map_zero]
  rw [map_mul, eval_X] at hv
  have h₁ := right_ne_zero_of_mul hv
  let w := (v (.inl 1))⁻¹ • v
  have hw : eval w P ≠ 0 := by
    unfold w
    rw [hd.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h₁)) (left_ne_zero_of_mul hv)
  let i : A k := .inl 0
  have hn : line (moving w i) P ≠ 0 := by
    intro hn
    have hh := line_eval P (moving w i) (w i)
    rw [hn, Polynomial.eval_zero, moving_apply, Function.update_eq_self] at hh
    exact hw hh.symm
  obtain ⟨b, hb⟩ := (line (moving w i) P).roots.toFinset.finite_toSet.bddAbove
  refine ⟨w, inv_mul_cancel₀ h₁, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with N hN
  intro heq
  exact (not_le.mpr hN) (hb (show (N : ℚ) ∈ (line (moving w i) P).roots.toFinset by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot, line_eval, moving_apply]
    exact heq))

lemma two_sets (s : Finset ℕ) (m : ℕ) (h : m + m ≤ s.card) :
    ∃ a b : Finset ℕ, a.card = m ∧ b.card = m ∧ a ⊆ s ∧ b ⊆ s ∧
      ∀ z ∈ a, ∀ x ∈ b, z < x := by
  let e := s.orderEmbOfCardLe h
  let f (i : Fin m) := e (i.castAdd m)
  let g (i : Fin m) := e (i.natAdd m)
  refine ⟨Finset.univ.image f, Finset.univ.image g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective f from
      e.injective.comp (Fin.castAdd_injective m m)), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (show Function.Injective g from
      e.injective.comp (Fin.natAdd_injective m m)), Finset.card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact s.orderEmbOfCardLe_mem h _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact s.orderEmbOfCardLe_mem h _
  intro z hz x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact e.strictMono (show i.castAdd m < j.natAdd m from
    (show i.val < m + j.val by omega))

lemma grid (P : MvPolynomial (A k) ℚ) (hp : P ≠ 0) {d : ℕ} (hd : P.IsHomogeneous d) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, m + m ≤ s.card →
      ∃ (z : ℕ) (x t : Fin k → ℕ), z ∈ s ∧ (∀ i, x i ∈ s) ∧ (∀ i, z < x i) ∧
        (∀ i, 0 < t i ∧ t i ≤ m) ∧
        eval (coord ![(N : ℚ), 1, (z : ℚ)] (fun i => (x i : ℚ)) (fun i => (t i : ℚ))) P ≠ 0 := by
  obtain ⟨D, hD⟩ := line_bound P
  obtain ⟨w, hw, hwN⟩ := nonzero_slice P hp hd
  let m := D+1
  refine ⟨m, Nat.succ_pos _, ?_⟩
  filter_upwards [hwN] with N hN
  intro s hs
  obtain ⟨a, b, ha, hb, va, vb, ord⟩ := two_sets s m hs
  let r : A k → Finset ℕ := coord (fun _ => a) (fun _ => b) (fun _ => Finset.Icc 1 m)
  let S : Finset (A k) := (Finset.univ.erase (.inl 0)).erase (.inl 1)
  have hr (i : A k) (_ : i ∈ S) : D < (r i).card := by
    rcases i with j|j|j <;> simp [r, coord, ha, hb, Nat.card_Icc, m]
  obtain ⟨g, hg, he⟩ := grid_points P _ hN D hD r S hr
  have hz : g (.inl 2) ∈ a := hg _ (by simp [S])
  have hx (i : Fin k) : g (.inr (.inl i)) ∈ b := hg _ (by simp [S])
  have ht (i : Fin k) : g (.inr (.inr i)) ∈ Finset.Icc 1 m := hg (.inr (.inr i)) (by simp [S])
  refine ⟨g (.inl 2), fun i => g (.inr (.inl i)), fun i => g (.inr (.inr i)), va hz,
    fun i => vb (hx i), fun i => ord _ hz _ (hx i), fun i => Finset.mem_Icc.mp (ht i), ?_⟩
  convert he using 3
  funext i
  rcases i with j|j|j
  · fin_cases j <;> simp [coord, S, hw]
  · simp [coord, S]
  · simp [coord, S]

end Goldbach.SplitFamily
