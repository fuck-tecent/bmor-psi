import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Degree

/-!
A convenient form of Janson's inequality: `Δ̄ ≤ μ (1 + s ρ₁)` where `ρ₁` bounds the
one-point conditional expectations, hence `P(cnt ≤ μ/2) ≤ exp(-μ / (8 (1 + s ρ₁)))`.
-/

namespace PliegoProb

open Finset Real

variable {p : ℕ → ℝ}

lemma prod_union_sdiff (T T' : Finset ℕ) :
    ∏ x ∈ T ∪ T', p x = (∏ x ∈ T, p x) * ∏ x ∈ T' \ T, p x := by
  classical
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]

lemma prod_le_prod_of_subset' (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {A B : Finset ℕ} (h : A ⊆ B) :
    ∏ x ∈ B, p x ≤ ∏ x ∈ A, p x := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : ∏ x ∈ B \ A, p x ≤ 1 := Finset.prod_le_one₀ (fun x _ => (hp x).1) (fun x _ => (hp x).2)
  have h2 : 0 ≤ ∏ x ∈ A, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  nlinarith

/-- `Δ̄ ≤ μ (1 + 2^s ρ)` for an antichain `F` whose nonempty conditional expectations are `≤ ρ`. -/
theorem dbar_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (F : Finset (Finset ℕ)) (s : ℕ)
    (hs : ∀ T ∈ F, T.card ≤ s) (hanti : ∀ T ∈ F, ∀ T' ∈ F, T' ⊆ T → T' = T) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ W : Finset ℕ, W.Nonempty → pexp p F W ≤ ρ) :
    dbar p F ≤ mu p F * (1 + 2 ^ s * ρ) := by
  classical
  have hpn : ∀ A : Finset ℕ, 0 ≤ ∏ x ∈ A, p x := fun A => Finset.prod_nonneg (fun x _ => (hp x).1)
  unfold dbar mu
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro T hT
  simp_rw [prod_union_sdiff (p := p) T]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hpn T)
  set A := F.filter (fun T' => T' ≠ T ∧ ¬ Disjoint T T')
  have hsplit : F.filter (rel T) ⊆ {T} ∪ A := by
    intro T' hT'
    rw [Finset.mem_filter] at hT'
    rcases hT'.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr h)
    · by_cases hTT : T' = T
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hTT)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT'.1, hTT, h⟩)
  have hTA : T ∉ A := by rw [Finset.mem_filter]; exact fun h => h.2.1 rfl
  calc ∑ T' ∈ F.filter (rel T), ∏ x ∈ T' \ T, p x
      ≤ ∑ T' ∈ {T} ∪ A, ∏ x ∈ T' \ T, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => hpn _)
    _ = 1 + ∑ T' ∈ A, ∏ x ∈ T' \ T, p x := by
        rw [Finset.sum_union (Finset.disjoint_singleton_left.mpr hTA), Finset.sum_singleton,
          Finset.sdiff_self, Finset.prod_empty]
    _ ≤ 1 + 2 ^ s * ρ := by
        apply add_le_add (le_refl 1)
        rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := T.powerset) (g := fun T' => T ∩ T')
          (fun T' _ => Finset.mem_powerset.mpr Finset.inter_subset_left)]
        calc ∑ W ∈ T.powerset, ∑ T' ∈ A with T ∩ T' = W, ∏ x ∈ T' \ T, p x
            ≤ ∑ W ∈ T.powerset, ρ := by
              apply Finset.sum_le_sum
              intro W _
              by_cases hW : W.Nonempty
              · refine le_trans ?_ (hρ W hW)
                unfold pexp
                apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
                  (s := (A.filter (fun T' => T ∩ T' = W)))
                  (t := F.filter (fun T' => W ⊂ T')) ?_ (fun _ _ _ => hpn _))
                · apply le_of_eq
                  apply Finset.sum_congr rfl
                  intro T' hT'
                  rw [Finset.mem_filter] at hT'
                  congr 1
                  rw [← hT'.2]
                  ext x
                  simp only [Finset.mem_sdiff, Finset.mem_inter]
                  tauto
                · intro T' hT'
                  rw [Finset.mem_filter] at hT'
                  have hA := Finset.mem_filter.mp hT'.1
                  rw [Finset.mem_filter]
                  refine ⟨hA.1, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
                  · rw [← hT'.2]; exact Finset.inter_subset_right
                  · intro he
                    have hsub : T' ⊆ T := by rw [← he, ← hT'.2]; exact Finset.inter_subset_left
                    exact hA.2.1 (hanti T hT T' hA.1 hsub)
              · rw [Finset.not_nonempty_iff_eq_empty] at hW
                rw [Finset.sum_eq_zero]
                · exact hρ0
                · intro T' hT'
                  rw [Finset.mem_filter] at hT'
                  exfalso
                  have hA := Finset.mem_filter.mp hT'.1
                  apply hA.2.2
                  rw [Finset.disjoint_iff_inter_eq_empty, hT'.2, hW]
          _ = 2 ^ T.card * ρ := by
              rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
          _ ≤ 2 ^ s * ρ := by
              apply mul_le_mul_of_nonneg_right _ hρ0
              exact pow_le_pow_right₀ (by norm_num) (hs T hT)

/-- Lower tail at half the mean. -/
theorem janson_half (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (U : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (s : ℕ) (hs : ∀ T ∈ F, T.card ≤ s)
    (hanti : ∀ T ∈ F, ∀ T' ∈ F, T' ⊆ T → T' = T) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ W : Finset ℕ, W.Nonempty → pexp p F W ≤ ρ) (hμ : 0 < mu p F) :
    prob U p (fun S => cnt F S ≤ mu p F / 2) ≤ exp (-(mu p F / (8 * (1 + 2 ^ s * ρ)))) := by
  classical
  have hD0 : mu p F ≤ dbar p F := by
    unfold mu dbar
    apply Finset.sum_le_sum
    intro T hT
    have hpn : ∀ A : Finset ℕ, 0 ≤ ∏ x ∈ A, p x :=
      fun A => Finset.prod_nonneg (fun x _ => (hp x).1)
    calc ∏ x ∈ T, p x = ∏ x ∈ T ∪ T, p x := by rw [Finset.union_self]
      _ ≤ _ := Finset.single_le_sum (f := fun T' => ∏ x ∈ T ∪ T', p x) (fun _ _ => hpn _)
          (Finset.mem_filter.mpr ⟨hT, Or.inl rfl⟩)
  have hD : 0 < dbar p F := lt_of_lt_of_le hμ hD0
  have hDle := dbar_le hp F s hs hanti ρ hρ0 hρ
  have hc : 0 < 1 + 2 ^ s * ρ := by positivity
  have h := janson hp U F hF hD (mu p F / 2) (by linarith)
  have heq : mu p F - mu p F / 2 = mu p F / 2 := by ring
  rw [heq] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_le_neg_iff]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hDle hμ.le]

end PliegoProb
