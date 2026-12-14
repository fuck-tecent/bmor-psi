import Mathlib
open Finset
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.FixedEvenMovingSquareRootGlobalCrossingCost : (by
  classical
  exact ∀ (A B W : ℕ) (X : Finset ℕ) (l : ℕ → ℕ) (w c : ℕ → ℂ),
    1 ≤ A → A ≤ B →
    (∀ v ∈ X, A^2 ≤ l v ∧ l v ≤ v ∧ v ≤ B^2 ∧ v-l v ≤ W) →
    (∀ d : ℕ, ‖c d‖ ≤ 1) →
    let C := (B-A)*(1+W/A)
    let H := fun v u : ℕ => ∑ d ∈ v.divisors.filter (fun d => d^2 ≤ u), c d
    let Z := ∑ v ∈ X, w v * (H v v - H v (l v))
    (∑ v ∈ X, (v.divisors.filter (fun d => l v < d^2 ∧ d^2 ≤ v)).card) ≤ C ∧
    (∀ M : ℝ, 0 ≤ M → (∀ v ∈ X, ‖w v‖ ≤ M) → ‖Z‖ ≤ M*C) ∧
    ‖Z‖^2 ≤ (C : ℝ) * (∑ v ∈ X, (v.divisors.card : ℝ) * ‖w v‖^2)) := by
  classical
  intro A B W X l w c hA hAB hx hc C H Z
  let D := fun v : ℕ => v.divisors.filter (fun d => l v < d^2 ∧ d^2 ≤ v)
  let Y := X.sigma D
  have facts (v d : ℕ) (h : (⟨v,d⟩ : Σ _ : ℕ, ℕ) ∈ Y) :
      A < d ∧ d ≤ B ∧ d ≤ v/d ∧ v/d-d ≤ W/A ∧ v/d*d = v := by
    obtain ⟨hv,hd⟩ := mem_sigma.mp h
    obtain ⟨hdv,hl,hu⟩ := mem_filter.mp hd
    obtain ⟨ha,hb,hh,hw⟩ := hx v hv
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hdv).1
    have ha' : A < d := by nlinarith
    have hq : d ≤ v/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    refine ⟨ha', by nlinarith, hq, (Nat.le_div_iff_mul_le hA).mpr ?_, he⟩
    calc
      _ ≤ (v/d-d)*d := Nat.mul_le_mul_left _ ha'.le
      _ ≤ W := by rw [Nat.sub_mul, he, ← pow_two]; exact (Nat.sub_le_sub_left hl.le _).trans hw
  have count : Y.card ≤ C := by
    have hh : Y.card ≤ ((Ioc A B) ×ˢ range (1+W/A)).card := by
      apply card_le_card_of_injOn (fun p => (p.2,p.1/p.2-p.2))
      · rintro ⟨v,d⟩ h
        obtain ⟨ha,hb,_,hw,_⟩ := facts v d h
        exact mem_product.mpr ⟨mem_Ioc.mpr ⟨ha,hb⟩, mem_range.mpr (by dsimp; omega)⟩
      · rintro ⟨v,d⟩ hv ⟨u,e⟩ hu heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl,h⟩ := heq
        obtain ⟨_,_,hq,_,hv'⟩ := facts v d hv
        obtain ⟨_,_,hr,_,hu'⟩ := facts u d hu
        have eq : v/d = u/d := by omega
        rw [eq,hu'] at hv'
        subst u
        rfl
    simpa [C,card_product] using hh
  have bound : ‖Z‖ ≤ ∑ p ∈ Y, ‖w p.1‖ := by
    unfold Z
    refine (norm_sum_le _ _).trans ?_
    unfold Y
    rw [sum_sigma]
    refine sum_le_sum fun v hv => ?_
    have he : H v v - H v (l v) = ∑ d ∈ D v, c d := by
      have h := sum_filter_add_sum_filter_not
        (v.divisors.filter fun d => d^2 ≤ v) (fun d => d^2 ≤ l v) c
      have hh : ((v.divisors.filter fun d => d^2 ≤ v).filter fun d => d^2 ≤ l v) =
          v.divisors.filter fun d => d^2 ≤ l v := by
        ext d
        simp only [mem_filter]
        have := (hx v hv).2.1
        grind
      rw [hh,filter_filter] at h
      simp only [not_le, show ∀ x : ℕ, (x^2 ≤ v ∧ l v < x^2) ↔ (l v < x^2 ∧ x^2 ≤ v) from fun _ => and_comm] at h
      exact sub_eq_iff_eq_add'.mpr h.symm
    rw [he,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc d)
  refine ⟨by simpa [Y,card_sigma,D] using count, ?_, ?_⟩
  · intro M hM hw
    apply bound.trans
    calc
      _ ≤ ∑ _p ∈ Y, M := sum_le_sum fun p hp => hw _ (mem_sigma.mp hp).1
      _ = M * Y.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast count) hM
  · have cs := sum_mul_sq_le_sq_mul_sq Y (fun _ => (1 : ℝ)) (fun p => ‖w p.1‖)
    simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at cs
    refine (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (cs.trans ?_)
    apply mul_le_mul (by exact_mod_cast count) _ (by positivity) (by positivity)
    unfold Y
    rw [sum_sigma]
    refine sum_le_sum fun v hv => ?_
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (sq_nonneg _)
