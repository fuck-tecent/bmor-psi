import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenRoughSmoothUnitDivisorCoefficients : (by
  classical
  exact ∀ (P D : Finset ℕ) (R E : ℝ) (c : ℕ → ℂ) (b : Finset ℕ → ℂ),
    1 ≤ R → 1 ≤ E → (∀ p ∈ P, p.Prime) →
    (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ R ∧ ‖c d‖ ≤ 1 ∧ (∀ p ∈ P, ¬ p ∣ d)) →
    let e := fun S : Finset ℕ => ∏ p ∈ S, p
    let B := P.powerset.filter (fun S => (e S : ℝ) ≤ E)
    (∀ S ∈ B, ‖b S‖ ≤ 1) →
    let W := fun v : ℕ => ∑ d ∈ D.filter (fun d => d ∣ v), c d
    (∀ d ∈ D, ∀ d' ∈ D, ∀ S ∈ B, ∀ T ∈ B, d*e S = d'*e T → d=d' ∧ S=T) ∧
    (∃ w : ℕ → ℂ,
      (∀ h : ℕ, ‖w h‖ ≤ 1 ∧
        (w h ≠ 0 → (h : ℝ) ≤ R*E ∧ ∃ d ∈ D, ∃ S ∈ B, h = d*e S)) ∧
      (∀ d ∈ D, ∀ S ∈ B, w (d*e S) = c d * b S) ∧
      (∀ v : ℕ, 0 < v →
        (∑ h ∈ v.divisors, w h) = W v * (∑ S ∈ B.filter (fun S => e S ∣ v), b S))) ∧
    (∀ v : ℕ, 0 < v → ∀ T ∈ P.powerset, W (e T*v) = W v)) := by
  classical
  intro P D R E c b hR hE hp hd e B hb W
  have co (d) (h : d ∈ D) (S) (hs : S ∈ P.powerset) : d.Coprime (e S) :=
    Nat.Coprime.prod_right fun p hps => ((hp p (mem_powerset.mp hs hps)).coprime_iff_not_dvd.mpr
      ((hd d h).2.2.2 p (mem_powerset.mp hs hps))).symm
  have mem (S) (hs : S ∈ B) (p) (h : p ∈ P) : p ∣ e S ↔ p ∈ S := by
    refine ⟨fun hv => ?_,fun hy => dvd_prod_of_mem id hy⟩
    by_contra hn
    apply (hp p h).coprime_iff_not_dvd.mp _ hv
    exact Nat.Coprime.prod_right fun q hq => (hp p h).coprime_iff_not_dvd.mpr
      fun hx => hn ((Nat.prime_dvd_prime_iff_eq (hp p h)
        (hp q (mem_powerset.mp (mem_filter.mp hs).1 hq))).mp hx ▸ hq)
  have inj : ∀ d ∈ D, ∀ d' ∈ D, ∀ S ∈ B, ∀ T ∈ B, d*e S = d'*e T → d=d' ∧ S=T := by
    intro d h d' h' S hs T ht he
    have ha : d = d' := Nat.dvd_antisymm
      ((co d h T (mem_filter.mp ht).1).dvd_mul_right.mp (he ▸ dvd_mul_right d (e S)))
      ((co d' h' S (mem_filter.mp hs).1).dvd_mul_right.mp (he.symm ▸ dvd_mul_right d' (e T)))
    subst d'
    have he' := Nat.eq_of_mul_eq_mul_left (hd d h).1 he
    refine ⟨rfl,?_⟩
    ext p
    by_cases hpp : p ∈ P
    · rw [← mem S hs p hpp,← mem T ht p hpp,he']
    exact iff_of_false (fun hx => hpp (mem_powerset.mp (mem_filter.mp hs).1 hx))
      (fun hx => hpp (mem_powerset.mp (mem_filter.mp ht).1 hx))
  refine ⟨inj,?_,?_⟩
  · let w (n : ℕ) := ∑ x ∈ D ×ˢ B, if n = x.1 * e x.2 then c x.1 * b x.2 else 0
    have he : ∀ d ∈ D, ∀ S ∈ B, w (d*e S) = c d * b S := by
      intro d h S hs
      unfold w
      rw [sum_eq_single_of_mem (d,S) (mem_product.mpr ⟨h,hs⟩)]
      · simp
      intro x hx hn
      obtain ⟨h₁,h₂⟩ := mem_product.mp hx
      apply ite_eq_right
      intro ht
      obtain ⟨h₃,h₄⟩ := inj d h x.1 h₁ S hs x.2 h₂ ht
      exact hn (Prod.ext h₃.symm h₄.symm)
    refine ⟨w,?_,he,?_⟩
    · intro n
      by_cases hn : w n = 0
      · simp [hn]
      obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨h,hs⟩ := mem_product.mp hx
      have hv : n = x.1 * e x.2 := by by_contra hc; exact hne (ite_eq_right hc)
      rw [hv,he _ h _ hs,norm_mul]
      refine ⟨(mul_le_mul (hd _ h).2.2.1 (hb _ hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _),fun _ => ⟨?_,x.1,h,x.2,hs,rfl⟩⟩
      rw [Nat.cast_mul]
      exact mul_le_mul (hd _ h).2.1 (mem_filter.mp hs).2 (by positivity) (by linarith)
    intro v hv
    unfold w W
    rw [sum_comm,sum_product,sum_filter,sum_filter,sum_mul]
    apply sum_congr rfl
    intro d h
    rw [mul_sum]
    apply sum_congr rfl
    intro S hs
    rw [sum_ite_eq']
    have hh : d * e S ∣ v ↔ d ∣ v ∧ e S ∣ v :=
      ⟨fun hz => ⟨(dvd_mul_right _ _).trans hz,(dvd_mul_left _ _).trans hz⟩,
      fun hz => (co d h S (mem_filter.mp hs).1).mul_dvd_of_dvd_of_dvd hz.1 hz.2⟩
    by_cases h₁ : d ∣ v <;> by_cases h₂ : e S ∣ v <;> simp [Nat.mem_divisors,hh,h₁,h₂,hv.ne']
  intro v _ T ht
  unfold W
  rw [sum_filter,sum_filter]
  exact sum_congr rfl fun d h => by simp only [(co d h T ht).dvd_mul_left]
