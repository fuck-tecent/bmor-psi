import Conjectures.Goldbach.Ogp13DominantTail.OgModel
import Conjectures.Goldbach.Ogp13DominantTail.OgUnique
import Conjectures.Goldbach.Ogp13DominantTail.OgFinite
import Conjectures.Goldbach.Ogp13DominantTail.OgCoeff

namespace OG
open Polynomial Filter
open scoped ComplexConjugate

-- The norm argument and normalization below follow Anon13Eventual.ApAlgebraic.
private theorem identified_norm {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ (‖z‖ : ℂ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.mul_conj']
  exact hz.mul (hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

/-- The initial values identify the full block. Its leading frequencies and
coefficients come from the canonical expansion. -/
theorem identify {u : ℕ → ℝ} {K r s m d : ℕ} {z : Fin s → ℂ} {Q : Fin s → Polynomial ℂ}
    {ρ : ℝ} {a w : Fin m → ℂ} {b : Fin d → Polynomial ℂ} {y : Fin d → ℂ}
    (hK : 0 < K) (h : Canon u K r z Q) (hm : m ≤ K) (hd : d ≤ K)
    (hb : Block K (seq u K r) ρ a w b y) (ha : ∀ n, IsAlgebraic ℚ (seq u K r n)) :
    AP.Sep w ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧ (∀ i, IsAlgebraic ℚ (a i)) ∧
      ∀ n, seq u K r n = (ρ : ℂ)^n * AP.powerSum a w n + expSum y b n := by
  obtain ⟨hs, hsep, hza, hQ, hseq⟩ := h
  obtain ⟨hρ, _, hw, hy, haw, hby, hinit⟩ := hb
  have hdeg : ∀ i, (sumP a b i).natDegree < K := by
    rintro (i | i)
    · simpa only [sumP, Sum.elim_inl, natDegree_C] using hK
    · exact (hby i).2.2.2
  have heq : ∀ n, expSum (sumZ ρ w y) (sumP a b) n = expSum z Q n := by
    refine exp_match hdeg (fun i => (hQ i).2) ?_
    intro n hn
    have hbound : n < bound K := by
      simp only [Fintype.card_sum, Fintype.card_fin] at hn
      exact hn.trans_le (Nat.mul_le_mul_right K (Nat.add_le_add (Nat.add_le_add hm hd) hs))
    rw [split_sum, ← hinit n hbound, hseq]
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hnorm (i : Fin m) : ‖(ρ : ℂ) * w i‖ = ρ := by
    rw [norm_mul, (haw i).2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hw0 (i : Fin m) : w i ≠ 0 := by
    intro hi
    simpa [hi] using (haw i).2
  have hz : Function.Injective z := by
    intro i j hij
    by_contra hn
    exact hsep.2 i j hn 1 Nat.one_pos (by simpa)
  have hinj : Function.Injective (sumZ ρ w y) := by
    unfold sumZ
    refine Sum.elim_injective.mpr ⟨fun i j e => hw (mul_left_cancel₀ hρ' e), hy, ?_⟩
    intro i j e
    have he := hnorm i
    rw [e] at he
    exact (hby j).2.1.ne he
  have hz0 : ∀ i, sumZ ρ w y i ≠ 0 := by
    rintro (i | i)
    · exact mul_ne_zero hρ' (hw0 i)
    · exact (hby i).1
  have hp0 : ∀ i, sumP a b i ≠ 0 := by
    rintro (i | i)
    · exact C_ne_zero.mpr (haw i).1
    · exact (hby i).2.2.1
  have hlink (i : Fin m) : ∃ j, (ρ : ℂ) * w i = z j ∧ C (a i) = Q j :=
    exp_unique hinj hz0 hp0 hz (Eventually.of_forall heq) (.inl i)
  refine ⟨⟨hw0, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij n hn he
    obtain ⟨k, hk, _⟩ := hlink i
    obtain ⟨l, hl, _⟩ := hlink j
    have hne : k ≠ l := by
      intro e
      subst l
      exact hij (hw (mul_left_cancel₀ hρ' (hk.trans hl.symm)))
    apply hsep.2 k l hne n hn
    rw [← hk, ← hl, mul_pow, mul_pow, he]
  · intro i
    obtain ⟨k, hk, _⟩ := hlink i
    have ht : IsAlgebraic ℚ ((ρ : ℂ) * w i) := by
      rw [hk]
      exact hza k
    have hp : IsAlgebraic ℚ (ρ : ℂ) := by simpa only [hnorm] using identified_norm ht
    simpa only [← mul_assoc, inv_mul_cancel₀ hρ', one_mul] using hp.inv.mul ht
  · intro i
    obtain ⟨k, _, hk⟩ := hlink i
    have halg : ∀ n, IsAlgebraic ℚ (expSum z Q n) := fun n => hseq n ▸ ha n
    have hc : (Q k).natDegree = 0 := by rw [← hk, natDegree_C]
    have ht := alg_coeff hz hsep.1 hza halg k hc
    rwa [← hk, eval_C] at ht
  · intro n
    rw [hseq, ← heq, split_sum]

end OG
