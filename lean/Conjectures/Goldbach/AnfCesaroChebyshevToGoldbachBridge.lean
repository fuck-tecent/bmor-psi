import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Finset

private theorem cesaro_flip (X : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 n, g n a) =
      ∑ a ∈ Icc 1 X, ∑ n ∈ Icc a X, g n a := by
  classical
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 X, if a ≤ n then g n a else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter]
      congr 1
      ext a
      simp only [mem_filter, mem_Icc] at hn ⊢
      omega
    _ = ∑ a ∈ Icc 1 X, ∑ n ∈ Icc 1 X, if a ≤ n then g n a else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_Icc] at ha ⊢
      omega

private theorem cesaro_conv (X : ℕ) (f : ℕ → ℝ) (h₀ : f 0 = 0) :
    (∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 n, f a * f (n-a)) =
      ∑ a ∈ Icc 1 X, f a * (∑ b ∈ Icc 1 (X-a), f b) := by
  classical
  rw [cesaro_flip]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  calc
    _ = ∑ n ∈ Icc (a+1) X, f a * f (n-a) := by
      symm
      apply sum_subset
      · intro n hn
        simp only [mem_Icc] at hn ⊢
        omega
      · intro n hn hn'
        simp only [mem_Icc] at hn hn'
        have he : n = a := by omega
        simp [he, h₀]
    _ = _ := by
      refine sum_bij (fun n _ => n-a) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_Icc] at hn ⊢
        omega
      · intro n hn m hm he
        simp only [mem_Icc] at hn hm
        omega
      · intro b hb
        simp only [mem_Icc] at hb
        have ha' := mem_Icc.mp ha
        refine ⟨a+b, ?_, by omega⟩
        simp only [mem_Icc]
        omega
      · intro n hn
        rfl

private theorem cesaro_sym (X : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 (X-a), g a b) =
      ∑ b ∈ Icc 1 X, ∑ a ∈ Icc 1 (X-b), g a b := by
  classical
  have h (a : ℕ) (ha : a ∈ Icc 1 X) :
      (Icc 1 X).filter (fun b => a+b ≤ X) = Icc 1 (X-a) := by
    simp only [mem_Icc] at ha
    ext b
    simp only [mem_filter, mem_Icc]
    omega
  calc
    _ = ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, if a+b ≤ X then g a b else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [←sum_filter, h a ha]
    _ = ∑ b ∈ Icc 1 X, ∑ a ∈ Icc 1 X, if b+a ≤ X then g a b else 0 := by
      rw [sum_comm]
      simp only [Nat.add_comm]
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      rw [←sum_filter, h b hb]

private theorem cesaro_weight (X : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Icc 1 X, f a * ((X-a : ℕ) : ℝ)) =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 (X-a), f b := by
  calc
    _ = ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 (X-a), f a := by
      apply sum_congr rfl
      intro a ha
      simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
    _ = _ := cesaro_sym X (fun a _ => f a)

private theorem cesaro_main (X : ℕ) :
    (∑ a ∈ Icc 1 X, ((X-a : ℕ) : ℝ)) = (X : ℝ) * ((X : ℝ)-1)/2 := by
  have h : (∑ a ∈ Icc 1 X, ((X-a : ℕ) : ℝ)) = ∑ k ∈ range X, (k : ℝ) := by
    refine sum_bij (fun a _ => X-a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_Icc] at ha
      simp only [mem_range]
      omega
    · intro a ha b hb hab
      simp only [mem_Icc] at ha hb
      omega
    · intro k hk
      simp only [mem_range] at hk
      refine ⟨X-k, ?_, by omega⟩
      simp only [mem_Icc]
      omega
    · intro a ha
      rfl
  rw [h]
  clear h
  induction X with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring


set_option maxHeartbeats 600000 in
private theorem cesaro_transfer (f : ℕ → ℝ) (hf₀ : f 0 = 0) (hf : ∀ a, 0 ≤ f a) :
    let ψ : ℕ → ℝ := fun m => (Icc 1 m).sum f
    let R : ℕ → ℝ := fun n => (Icc 1 n).sum (fun a => f a * f (n-a))
    ∀ Θ : ℝ, (1 : ℝ)/2 ≤ Θ → Θ < 1 →
      ∀ C : ℝ, 0 < C → (∀ X : ℕ, 1 ≤ X → |ψ X - (X:ℝ)| ≤ C * (X:ℝ)^Θ) →
        ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ X : ℕ, 1 ≤ X →
          |(Icc 1 X).sum R - (X:ℝ)^2/2| ≤ C₁*(X:ℝ)^(1+Θ) := by
  classical
  intro ψ R Θ hΘ hΘ' C hC hψ
  have hΘ₀ : 0 ≤ Θ := by linarith
  refine ⟨C * (C+2)+1, by positivity, ?_⟩
  intro X hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by positivity
  let E : ℝ := C * (X:ℝ)^Θ
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hE (t : ℕ) (ht : t ≤ X) : |ψ t - (t:ℝ)| ≤ E := by
    by_cases ht₀ : t = 0
    · subst t
      simpa [ψ] using hE₀
    · apply (hψ t (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) hΘ₀
  have hψX : ψ X ≤ (1+C) * (X : ℝ) := by
    have h₁ := (abs_le.mp (hψ X hX)).2
    have h₂ : (X:ℝ)^Θ ≤ (X:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXr hΘ'.le
    have h₃ := mul_le_mul_of_nonneg_left h₂ hC.le
    linarith
  let S : ℝ := ∑ a ∈ Icc 1 X, f a * ψ (X-a)
  let W : ℝ := ∑ a ∈ Icc 1 X, f a * ((X-a : ℕ) : ℝ)
  let M : ℝ := ∑ a ∈ Icc 1 X, ((X-a : ℕ) : ℝ)
  have hS : (Icc 1 X).sum R = S := cesaro_conv X f hf₀
  have hW : W = ∑ a ∈ Icc 1 X, ψ (X-a) := cesaro_weight X f
  have hM : M = (X:ℝ)*((X:ℝ)-1)/2 := cesaro_main X
  have hSW : |S-W| ≤ ((1+C)*(X:ℝ))*E := by
    have hs : S-W = ∑ a ∈ Icc 1 X, f a * (ψ (X-a) - ((X-a : ℕ) : ℝ)) := by
      simp only [S, W, mul_sub, sum_sub_distrib]
    rw [hs]
    calc
      _ ≤ ∑ a ∈ Icc 1 X, |f a * (ψ (X-a) - ((X-a : ℕ) : ℝ))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Icc 1 X, f a * E := by
        apply sum_le_sum
        intro a ha
        rw [abs_mul, abs_of_nonneg (hf a)]
        exact mul_le_mul_of_nonneg_left (hE (X-a) (Nat.sub_le _ _)) (hf a)
      _ = ψ X * E := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hψX hE₀
  have hWM : |W-M| ≤ (X:ℝ)*E := by
    have hs : W-M = ∑ a ∈ Icc 1 X, (ψ (X-a) - ((X-a : ℕ) : ℝ)) := by
      rw [hW, sum_sub_distrib]
    rw [hs]
    calc
      _ ≤ ∑ a ∈ Icc 1 X, |ψ (X-a) - ((X-a : ℕ) : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Icc 1 X, E := sum_le_sum fun a _ => hE (X-a) (Nat.sub_le _ _)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]
  have hMX : |M - (X:ℝ)^2/2| ≤ (X:ℝ) := by
    rw [hM, show (X:ℝ)*((X:ℝ)-1)/2 - (X:ℝ)^2/2 = -(X:ℝ)/2 by ring,
      neg_div, abs_neg, abs_of_nonneg (show 0 ≤ (X:ℝ)/2 by positivity)]
    linarith
  have hXR : (X:ℝ) ≤ (X:ℝ)^(1+Θ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hXr (show (1:ℝ) ≤ 1+Θ by linarith)
  rw [hS]
  calc
    _ ≤ |S-W| + |W-M| + |M - (X:ℝ)^2/2| := by
      have hA : S - (X:ℝ)^2/2 = ((S-W)+(W-M)) + (M-(X:ℝ)^2/2) := by ring
      rw [hA]
      exact (abs_add_le ((S-W)+(W-M)) (M-(X:ℝ)^2/2)).trans
        (add_le_add (abs_add_le (S-W) (W-M)) le_rfl)
    _ ≤ ((1+C)*(X:ℝ))*E + (X:ℝ)*E + (X:ℝ) :=
      by exact add_le_add (add_le_add hSW hWM) hMX
    _ ≤ ((1+C)*(X:ℝ))*E + (X:ℝ)*E + (X:ℝ)^(1+Θ) := by exact add_le_add le_rfl hXR
    _ = _ := by dsimp [E]; rw [Real.rpow_add hXp, Real.rpow_one]; ring

theorem Conjectures.Goldbach.AnfCesaroChebyshevToGoldbachBridge : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      ∀ C₀ : ℝ, 0 < C₀ →
        (∀ X : ℕ, 1 ≤ X → |((Finset.Icc 1 X).sum Λ) - (X : ℝ)| ≤ C₀ * (X : ℝ) ^ Θ) →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ X : ℕ, 1 ≤ X →
            |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤ C₁ * (X : ℝ) ^ (1 + Θ)) := by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  have hΛ₀ : Λ 0 = 0 := by simp [Λ]
  have hΛ : ∀ a, 0 ≤ Λ a := by
    intro a
    dsimp [Λ]
    split
    next h =>
      obtain ⟨k, hk, he, hp⟩ := h
      apply Real.log_nonneg
      exact_mod_cast hp.one_lt.le
    next => exact le_rfl
  exact cesaro_transfer Λ hΛ₀ hΛ
