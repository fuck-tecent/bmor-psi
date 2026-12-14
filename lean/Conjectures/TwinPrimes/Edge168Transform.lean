import Mathlib

theorem Conjectures.TwinPrimes.Edge168Transform : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (ψ : ZMod p → ℂ),
    ψ 0 = 1 → (∀ a b, ψ (a+b) = ψ a * ψ b) → (∃ a, ψ a ≠ 1) →
    let U := (Finset.univ : Finset (ZMod p)).erase 0
    let K := fun z : ZMod p => (∑ a ∈ U, ∑ b ∈ U, ψ (a+b+z/(a*b))) / (p : ℂ)
    ∀ A c : ZMod p, A ≠ 0 → c ≠ 0 → (∑ h ∈ U, K (A*h) * ψ (c*h)) = (∑ a ∈ U, ψ (a+(-A/c)/a)) - 1 / (p : ℂ)) := by
  classical
  intro p hp ψ hψ0 hψadd ⟨a₀, ha₀⟩ U K A c hA hc
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum_all : ∑ x : ZMod p, ψ x = 0 := by
    have hshift : ψ a₀ * (∑ x : ZMod p, ψ x) = ∑ x : ZMod p, ψ x := by
      rw [Finset.mul_sum]
      simp_rw [← hψadd]
      exact Equiv.sum_comp (Equiv.addLeft a₀) ψ
    have hmul : (ψ a₀ - 1) * (∑ x : ZMod p, ψ x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha₀)
  have hsum_U : ∑ a ∈ U, ψ a = -1 := by
    have h1 := Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ (0 : ZMod p))
    rw [hψ0, hsum_all] at h1
    linear_combination h1
  have horth : ∀ α : ZMod p, ∑ h ∈ U, ψ (α * h) = (if α = 0 then (p : ℂ) else 0) - 1 := by
    intro α
    by_cases hα : α = 0
    · subst hα
      simp only [zero_mul, hψ0, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp.out.pos]
      simp
    · simp only [hα, ↓reduceIte, zero_sub]
      have hbij : ∑ h ∈ U, ψ (α * h) = ∑ x ∈ U, ψ x := by
        refine Finset.sum_bij (fun h _ => α * h) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro h hh
          rw [Finset.mem_erase] at hh ⊢
          exact ⟨mul_ne_zero hα hh.1, Finset.mem_univ _⟩
        · intro h₁ _ h₂ _ heq
          exact mul_left_cancel₀ hα heq
        · intro x hx
          rw [Finset.mem_erase] at hx
          refine ⟨α⁻¹ * x, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hα) hx.1, Finset.mem_univ _⟩, ?_⟩
          exact mul_inv_cancel_left₀ hα x
      rw [hbij, hsum_U]
  have hrew :
      ∑ h ∈ U, K (A * h) * ψ (c * h) =
        (∑ a ∈ U, ∑ b ∈ U, ψ (a + b) * ∑ h ∈ U, ψ ((A / (a * b) + c) * h)) / (p : ℂ) := by
    simp only [K, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← hψadd, ← hψadd]
    congr 1
    ring
  rw [hrew]
  simp_rw [horth, mul_sub, mul_one, Finset.sum_sub_distrib]
  have hpart2 : ∑ a ∈ U, ∑ b ∈ U, ψ (a + b) = 1 := by
    have hfac : ∑ a ∈ U, ∑ b ∈ U, ψ (a + b) = (∑ a ∈ U, ψ a) * (∑ b ∈ U, ψ b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => hψadd a b)
    rw [hfac, hsum_U]; ring
  have hpart1 :
      ∑ a ∈ U, ∑ b ∈ U, ψ (a + b) * (if A / (a * b) + c = 0 then (p : ℂ) else 0) =
        (p : ℂ) * ∑ a ∈ U, ψ (a + (-A / c) / a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let b₀ : ZMod p := (-A / c) / a
    have hb₀_mem : b₀ ∈ U := Finset.mem_erase.mpr
      ⟨div_ne_zero (div_ne_zero (neg_ne_zero.mpr hA) hc) ha_ne, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single b₀]
    · have hcond : A / (a * b₀) + c = 0 := by
        simp only [b₀]
        field_simp [ha_ne, hc, hA]
        ring
      rw [if_pos hcond]; ring
    · intro b hb hne
      have hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb).1
      have hcond : A / (a * b) + c ≠ 0 := by
        intro h0
        apply hne
        have h1 : A / (a * b) = -c := eq_neg_of_add_eq_zero_left h0
        have h2 : A = -c * (a * b) := (div_eq_iff (mul_ne_zero ha_ne hb_ne)).mp h1
        simp only [b₀]
        field_simp [ha_ne, hc]
        linear_combination h2
      rw [if_neg hcond, mul_zero]
    · intro hnot; exact absurd hb₀_mem hnot
  rw [hpart1, hpart2, sub_div, mul_div_cancel_left₀ _ hp_ne]
