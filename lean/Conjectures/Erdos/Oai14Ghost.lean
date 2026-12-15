import Mathlib

private theorem stepLift : ∀ (p s : ℕ) (u v : ℤ), p.Prime → 1 ≤ s → (↑p : ℤ)^s ∣ u-v → (↑p : ℤ)^(s+1) ∣ u^p-v^p := by
  intro p s u v hp hs h
  have h₁ : (p : ℤ) ∣ u - v := by simpa only [pow_one] using (pow_dvd_pow (p : ℤ) hs).trans h
  have aux (n : ℕ) : (p : ℤ)^(s+1) ∣
      (u^(n+1) - v^(n+1)) - ((n : ℤ)+1) * (u-v) * v^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₂ : (p : ℤ)^(s+1) ∣ (u-v) * (u^(n+1) - v^(n+1)) := by
        rw [pow_succ]
        exact mul_dvd_mul h (h₁.trans (sub_dvd_pow_sub_pow u v (n+1)))
      convert dvd_add (dvd_mul_of_dvd_left ih v) h₂ using 1
      push_cast
      simp only [pow_succ]
      ring
  have h₃ := aux (p-1)
  rw [Nat.sub_add_cancel hp.pos, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos] at h₃
  have h₄ : (p : ℤ)^(s+1) ∣ (p : ℤ) * (u-v) * v^(p-1) := by
    rw [pow_succ', mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left h _)
  exact (dvd_sub_left h₄).mp h₃

theorem Conjectures.Erdos.Oai14Ghost : (by
  classical
  exact
    ∀ (p d : ℕ) (z : ℕ → ℤ), p.Prime →
    ((∀ h : ℕ, h+1 < d → (p : ℤ)^(h+1) ∣ z (h+1)-z h) ↔
     (∃ x : ℕ → ℤ, ∀ h : ℕ, h < d → z h = ∑ i ∈ Finset.range (h+1), (p : ℤ)^i * x i ^ (p^(h-i))))) := by
  intro p d z hp
  have iter (a : ℤ) (n : ℕ) : (p : ℤ)^(n+1) ∣ a^(p^(n+1)) - a^(p^n) := by
    induction n with
    | zero =>
      simpa using (Int.ModEq.pow_prime_eq_self hp a).symm.dvd
    | succ n ih =>
      simpa only [← pow_mul, ← pow_succ] using
        stepLift p (n+1) _ _ hp (by omega) ih
  let F (x : ℕ → ℤ) (h : ℕ) :=
    ∑ i ∈ Finset.range (h+1), (p : ℤ)^i * x i ^ (p^(h-i))
  have step (x : ℕ → ℤ) (h : ℕ) : (p : ℤ)^(h+1) ∣ F x (h+1) - F x h := by
    unfold F
    rw [Finset.sum_range_succ, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine dvd_add (Finset.dvd_sum ?_) (dvd_mul_right _ _)
    intro i hi
    have hil : i ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← mul_sub, show h+1-i = h-i+1 by omega]
    have H := mul_dvd_mul (dvd_refl ((p : ℤ)^i)) (iter (x i) (h-i))
    rw [← pow_add, show i+(h-i+1) = h+1 by omega] at H
    exact H
  change _ ↔ ∃ x, ∀ h, h < d → z h = F x h
  constructor
  · intro hz
    induction d with
    | zero => exact ⟨fun _ => 0, fun h hh => by omega⟩
    | succ d ih =>
      obtain ⟨x,hx⟩ := ih (fun h hh => hz h (by omega))
      have hd : (p : ℤ)^d ∣ z d - F x d := by
        cases d with
        | zero => simp
        | succ n =>
          have H := dvd_sub (hz n (by omega)) (step x n)
          rw [hx n (by omega)] at H
          convert H using 1
          ring
      obtain ⟨y,hy⟩ := hd
      refine ⟨fun i => if i = d then x i + y else x i, ?_⟩
      intro h hh
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hh) with rfl | hlt
      · apply sub_eq_zero.mp
        unfold F at hy ⊢
        rw [Finset.sum_range_succ] at hy ⊢
        simp only [ite_true, Nat.sub_self, pow_zero, pow_one] at hy ⊢
        have same : (∑ i ∈ Finset.range h, (p : ℤ)^i *
            (if i = h then x i + y else x i) ^ (p^(h-i))) =
            ∑ i ∈ Finset.range h, (p : ℤ)^i * x i ^ (p^(h-i)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [ite_eq_right (Finset.mem_range.mp hi).ne]
        rw [same]
        linear_combination hy
      · rw [hx h hlt]
        unfold F
        refine Finset.sum_congr rfl ?_
        intro i hi
        have := Finset.mem_range.mp hi
        simp [show i ≠ d by omega]
  · rintro ⟨x,hx⟩ h hh
    rw [hx _ hh, hx h (by omega)]
    exact step x h
