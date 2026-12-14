import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.GranvilleQuotientIntervalSeparation : (by
  classical
  exact ∀ (N c : ℝ) (H : ℕ), 2 ≤ N → 0 < c → c ≤ 1 → 5 ≤ H →
    let valid := fun m : ℕ => c * N / (3 * H) ≤ (m : ℝ) ∧ (m : ℝ) ≤ c * N / (2 * H)
    let a := fun m : ℕ => N ^ 2 / (m : ℝ)
    let b := fun m : ℕ => (N ^ 2 + c * N) / (m : ℝ)
    (∀ m m' : ℕ, valid m → valid m' → m < m' → b m' < a m) ∧
    (∀ m : ℕ, valid m →
      Set.Ioc (a m) (b m) ⊆ Set.Icc (1 : ℝ) (5 * H / c * N) ∧
      let J := Finset.Ico ⌈a m⌉₊ (⌈a m⌉₊ + H)
      J.card = H ∧ ∀ n ∈ J,
        2 * H * N / c ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * H * N / c ∧
        0 ≤ (m : ℝ) - N ^ 2 / (n : ℝ) ∧
        (m : ℝ) - N ^ 2 / (n : ℝ) ≤ c ^ 2 / (2 * H) ∧
        ∀ i ∈ Finset.Icc 1 H, ((n + i : ℕ) : ℝ) ∈ Set.Ioc (a m) (b m))) := by
  classical
  intro N c H hN hc hc1 hH
  dsimp only
  have hH' : (5 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHp : (0 : ℝ) < (H : ℝ) := by linarith
  have hNp : 0 < N := by linarith
  have h2H : (0 : ℝ) < 2 * H := by positivity
  have h3H : (0 : ℝ) < 3 * H := by positivity
  have mpos (m : ℕ) (h : c*N/(3*H) ≤ (m : ℝ)) : (0 : ℝ) < (m : ℝ) :=
    (div_pos (mul_pos hc hNp) h3H).trans_le h
  constructor
  · intro m m' hm hm' hmm
    have hmp := mpos m hm.1
    have hm'p := mpos m' hm'.1
    have hmU := (le_div_iff₀ h2H).mp hm.2
    have hcarry : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hmm
    have hmc : c * m < N := by
      have h₁ := mul_le_mul_of_nonneg_left hc1 hNp.le
      have h₂ := mul_le_mul_of_nonneg_right hc1 hmp.le
      have h₃ := mul_nonneg hmp.le (show 0 ≤ 2 * (H : ℝ) - 2 by linarith)
      nlinarith only [hmU,h₁,h₂,h₃,hNp]
    rw [div_lt_div_iff₀ hm'p hmp]
    have h₁ := mul_lt_mul_of_pos_right hmc hNp
    have h₂ := mul_le_mul_of_nonneg_right hcarry (sq_nonneg N)
    nlinarith only [h₁,h₂]
  · intro m hm
    have hmp := mpos m hm.1
    have hmL := (div_le_iff₀ h3H).mp hm.1
    have hmU := (le_div_iff₀ h2H).mp hm.2
    let a := N^2 / (m : ℝ)
    let b := (N^2 + c*N) / (m : ℝ)
    let Q := (H : ℝ) * N / c
    have ha : a * (m : ℝ) = N^2 := div_mul_cancel₀ _ hmp.ne'
    have hb : b * (m : ℝ) = N^2+c*N := div_mul_cancel₀ _ hmp.ne'
    have hQ : Q*c = (H : ℝ)*N := div_mul_cancel₀ _ hc.ne'
    have hQH : (H : ℝ) ≤ Q := by
      apply (le_div_iff₀ hc).2
      exact mul_le_mul_of_nonneg_left (hc1.trans (by linarith)) hHp.le
    have hQa : 2*Q ≤ a := by
      apply le_of_mul_le_mul_right ?_ hmp
      apply le_of_mul_le_mul_right ?_ hc
      rw [ha]
      have ht := mul_le_mul_of_nonneg_right hmU hNp.le
      linear_combination (norm := ring_nf) ht + (2 * (m : ℝ)) * hQ; norm_num
    have haQ : a ≤ 3*Q := by
      apply le_of_mul_le_mul_right ?_ hmp
      apply le_of_mul_le_mul_right ?_ hc
      rw [ha]
      have ht := mul_le_mul_of_nonneg_right hmL hNp.le
      linear_combination (norm := ring_nf) ht - (3 * (m : ℝ)) * hQ; norm_num
    have hbQ : b ≤ 5*Q := by
      apply le_of_mul_le_mul_right ?_ hmp
      apply le_of_mul_le_mul_right ?_ hc
      rw [hb]
      have ht := mul_le_mul_of_nonneg_right hmL hNp.le
      have hcn : c ≤ (2/3 : ℝ)*N := by linarith
      have ht₂ := mul_le_mul_of_nonneg_right hcn (mul_nonneg hc.le hNp.le)
      linear_combination (norm := ring_nf) (5/3) * ht + ht₂ - (5 * (m : ℝ)) * hQ; norm_num
    have hwidth : a + 2*H ≤ b := by
      apply le_of_mul_le_mul_right ?_ hmp
      rw [add_mul, ha, hb]
      nlinarith only [hmU]
    have ha0 : 0 ≤ a := by linarith
    constructor
    · intro v hv
      have hv₁ : a < v := hv.1
      have hv₂ : v ≤ b := hv.2
      constructor
      · linarith
      · have h5 : 5*Q = 5*(H : ℝ)/c*N := by unfold Q; ring
        exact hv₂.trans (hbQ.trans_eq h5)
    constructor
    · simp [Nat.card_Ico]
    intro n hn
    have hn' := Finset.mem_Ico.mp hn
    have hnlo : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hn'.1)
    have hnH : (n : ℝ) ≤ (⌈a⌉₊ : ℝ) + (H : ℝ) - 1 := by
      have hh : n+1 ≤ ⌈a⌉₊ + H := hn'.2
      have hhc : (n : ℝ)+1 ≤ (⌈a⌉₊ : ℝ) + (H : ℝ) := by exact_mod_cast hh
      linarith
    have hnhi : (n : ℝ) < a + (H : ℝ) := by
      linarith only [hnH, Nat.ceil_lt_add_one ha0]
    have hnr : (0 : ℝ) < (n : ℝ) := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h2 : 2*(H : ℝ)*N/c = 2*Q := by unfold Q; ring
      simpa only [h2] using hQa.trans hnlo
    · have h4 : 4*(H : ℝ)*N/c = 4*Q := by unfold Q; ring
      rw [h4]
      linarith
    · rw [sub_nonneg, div_le_iff₀ hnr]
      have ht := mul_le_mul_of_nonneg_right hnlo hmp.le
      nlinarith only [ha, ht]
    · have htop := mul_le_mul_of_nonneg_right hnhi.le hmp.le
      have hnum : (m : ℝ) * n - N^2 ≤ c*N/2 := by nlinarith only [htop, ha, hmU]
      have hden : c*N ≤ c^2 * n / (2*(H : ℝ)) * 2 := by
        have hnlow : 2 * Q ≤ (n : ℝ) := hQa.trans hnlo
        have htmp := mul_le_mul_of_nonneg_right hnlow hc.le
        have htmp₂ := mul_le_mul_of_nonneg_right htmp hc.le
        apply le_of_mul_le_mul_right ?_ h2H
        have hcancel : c^2 * (n : ℝ) / (2*(H : ℝ)) * 2 * (2*(H : ℝ)) =
            2 * c^2 * (n : ℝ) := by field_simp
        rw [hcancel]
        nlinarith only [htmp₂, congrArg (fun t : ℝ => t*c) hQ]
      have he : (m : ℝ) - N^2 / (n : ℝ) = ((m : ℝ) * n - N^2) / (n : ℝ) := by
        field_simp
      rw [he, div_le_iff₀ hnr]
      have hm' : c^2 / (2*(H : ℝ)) * (n : ℝ) = c^2 * n / (2*(H : ℝ)) := by ring
      rw [hm']
      linarith
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      have hilo : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'.1
      have hihi : (i : ℝ) ≤ (H : ℝ) := by exact_mod_cast hi'.2
      constructor <;> push_cast <;> linarith
