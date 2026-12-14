import Mathlib

lemma smoothSupportBound {W : ℝ → ℂ} (hw : HasCompactSupport W) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, L < x → W x = 0 := by
  obtain ⟨b, hb⟩ := hw.isCompact.bddAbove
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  by_contra h
  exact (not_lt_of_ge (hb (subset_tsupport W h))) (lt_of_le_of_lt (le_max_left _ _) hx)

lemma smoothDzero {W : ℝ → ℂ} {L y : ℝ} (hw : ∀ x, L < x → W x = 0) (hy : 2*L < y) :
    (∫ u in (0:ℝ)..y, W u * star (W (y-u))) = 0 := by
  have h : (fun u => W u * star (W (y-u))) = (fun _ => 0) := by
    funext u
    by_cases hu : L < u
    · simp [hw u hu]
    · simp [hw (y-u) (by linarith)]
  rw [h, intervalIntegral.integral_zero]

lemma smoothPowerBound (X n ε L C : ℝ) (hx : 1 ≤ X) (hn : 0 < n)
    (hx2 : X ≤ n^2) (he : 0 < ε) (hL : 0 < L) (hC : 0 < C) :
    2*L*X/n * (C*X^((1:ℝ)/2+ε/2)) ≤ (2*L*C)*X^((3:ℝ)/2)*n^(-1+ε) := by
  have hp : 0 < X := by linarith
  have h : X^(ε/2) ≤ n^ε := by
    refine (Real.rpow_le_rpow hp.le hx2 (by positivity : 0 ≤ ε/2)).trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_mul hn.le]
    congr 1
    ring
  rw [Real.rpow_add hp, show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add hp,
    Real.rpow_one, Real.rpow_add hn, Real.rpow_neg_one]
  calc
    _ ≤ 2*L*X/n * (C*(X^((1:ℝ)/2)*n^ε)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.LiuSmoothCaggregate : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    let Agg := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n → ∀ X : ℝ, 1≤X → X≤(n:ℝ)^2 →
      ‖B W X n-(X:ℂ)*U W X n‖ ≤ C*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε)
    Plus → Agg) := by
  classical
  intro twin S V R Good Small D J B U Plus Agg h W hw ε he
  obtain ⟨C, X₀, hC, hc⟩ := h W hw (ε/2) (by positivity)
  obtain ⟨L, hL, hwL⟩ := smoothSupportBound hw.2.1
  obtain ⟨M, hM⟩ := exists_nat_gt (2*L*X₀)
  refine ⟨2*L*C, by positivity, max 1 M, ?_⟩
  intro n hn X hx hx2
  have hp : 0 < X := by linarith
  have hn0 : 1 ≤ n := le_of_max_le_left hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  let N := ⌊2*L*X/n⌋₊
  let I := Finset.Icc 1 N
  have htail (k : ℕ) (hk : k ∉ I) (hk0 : k ≠ 0) : 2*L < (k:ℝ)*n/X := by
    rw [lt_div_iff₀ hp, ← div_lt_iff₀ hn']
    apply Nat.lt_of_floor_lt
    change N < k
    simp only [I, Finset.mem_Icc] at hk
    omega
  have hR (k : ℕ) (hk : k ∉ I) :
      (if k=0 then (0:ℂ) else R W X (k*n)) = 0 := by
    split
    · rfl
    next hk0 =>
      have ht := htail k hk hk0
      rw [lt_div_iff₀ hp] at ht
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmn : m ≤ k*n := (Finset.mem_Icc.mp hm).2.trans (Nat.sub_le _ _)
      by_cases hm' : L < (m:ℝ)/X
      · simp [hwL _ hm']
      · have hb : L < ((k*n-m:ℕ):ℝ)/X := by
          rw [lt_div_iff₀ hp, Nat.cast_sub hmn, Nat.cast_mul]
          have hu := (div_le_iff₀ hp).mp (not_lt.mp hm')
          linarith
        simp [hwL _ hb]
  have hU (k : ℕ) (hk : k ∉ I) :
      (if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)) = 0 := by
    split
    · rfl
    next hk0 =>
      have hd : D W (k*n/X) = 0 := smoothDzero hwL (htail k hk hk0)
      rw [hd, mul_zero]
  unfold B U
  rw [tsum_eq_sum hR, tsum_eq_sum hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let Z := C*X^((1:ℝ)/2+ε/2)
  refine (Finset.sum_le_sum (g := fun _ => Z) ?_).trans ?_
  · intro k hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := by omega
    have hx0 : X₀ ≤ X := by
      have hk' : (k:ℝ) ≤ 2*L*X/n :=
        (Nat.cast_le.mpr hk2).trans (Nat.floor_le (by positivity))
      have hk'' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
      have hnX := (le_div_iff₀ hn').mp (hk''.trans hk')
      have hMn : (M:ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn : M ≤ n)
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
      linarith
    simp only [if_neg hk0, ← mul_assoc]
    have hh := hc X hx0 (k*n) (Nat.mul_pos hk1 hn0)
    rw [Nat.cast_mul] at hh
    exact hh
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hi : I.card = N := by simp [I]
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
      (by unfold Z; positivity : 0 ≤ Z)).trans (smoothPowerBound X n ε L C hx hn' hx2 he hL hC)
