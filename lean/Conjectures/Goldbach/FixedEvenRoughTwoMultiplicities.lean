import Mathlib

theorem Conjectures.Goldbach.FixedEvenRoughTwoMultiplicities : (by
  classical
  exact ∀ (N : ℕ) (Q X : Finset ℕ) (a S M A : ℝ)
    (w : ℕ → ℕ → ℝ) (U V c b : ℕ → ℝ),
    2 ≤ N → 0 < a → a < 1 / 24 → 0 < S → 0 ≤ M → 0 ≤ A →
    (∀ q ∈ Q, Nat.Prime q ∧ Real.rpow (N : ℝ) a < (q : ℝ) ∧
      0 ≤ c q ∧ c q ≤ A ∧ 0 < b q) → Q.Nonempty →
    (∀ x ∈ X, 0 < x ∧ x < N ∧ 0 ≤ U x ∧ 0 ≤ V (N - x)) →
    (∀ q ∈ Q, ∀ x ∈ X, 0 ≤ w q x ∧ w q x ≤ M ∧
      (0 < w q x → q = (N - x).minFac ∧ V (N - x) = 1)) →
    let B := ∑ q ∈ Q, b q
    let L := Real.log (N : ℝ)
    let T := fun x => U x * Real.log (x : ℝ) / S
    let cost := fun q => (∑ x ∈ X, (w q x + if q ∣ N - x then c q else 0) * T x) / b q
    (∑ q ∈ Q, (b q / B) * cost q) ≤
      L * (M * (∑ x ∈ X, U x * V (N - x)) + A * (∑ x ∈ X, U x) / a) / (B * S)) := by
  intro N Q X a S M A w U V c b hN ha _ hS hM hA hQ hne hX hw B L T cost
  have hB : 0 < B := Finset.sum_pos (fun q hq => (hQ q hq).2.2.2.2) hne
  have hn : (1 : ℝ) < N := by exact_mod_cast show 1 < N by omega
  have hL : 0 < L := Real.log_pos hn
  have hN0 : (0 : ℝ) < N := by linarith
  have hd (x : ℕ) (hx : x ∈ X) :
      (∑ q ∈ Q, if q ∣ N - x then c q else 0) ≤ A / a := by
    let F := Q.filter fun q => q ∣ N - x
    have hp (q) (hq : q ∈ F) := hQ q (Finset.mem_filter.mp hq).1
    have hv : (∏ q ∈ F, q) ∣ N - x :=
      Finset.prod_primes_dvd _ (fun q hq => (hp q hq).1.prime)
        (fun q hq => (Finset.mem_filter.mp hq).2)
    have hpos (q) (hq : q ∈ F) : (0 : ℝ) < q := by exact_mod_cast (hp q hq).1.pos
    have hc : (F.card : ℝ) * a * L ≤ L := by
      calc
        _ = ∑ _q ∈ F, a * L := by simp [mul_assoc]
        _ ≤ ∑ q ∈ F, Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 a) (hp q hq).2.1.le
          rwa [Real.log_rpow hN0] at hh
        _ ≤ L := by
          rw [← Real.log_prod (f := fun q : ℕ => (q : ℝ)) (fun q hq => (hpos q hq).ne')]
          apply Real.log_le_log (Finset.prod_pos hpos)
          rw [← Nat.cast_prod]
          exact_mod_cast (Nat.le_of_dvd (Nat.sub_pos_of_lt (hX x hx).2.1) hv).trans
            (Nat.sub_le N x)
    have hc' : (F.card : ℝ) * a ≤ 1 :=
      (mul_le_mul_iff_left₀ hL).mp (by simpa using hc)
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _q ∈ F, A := Finset.sum_le_sum fun q hq => (hp q hq).2.2.2.1
      _ ≤ A / a := by
        rw [Finset.sum_const, nsmul_eq_mul, le_div_iff₀ ha]
        nlinarith [mul_le_mul_of_nonneg_left hc' hA]
  have hw' (x : ℕ) (hx : x ∈ X) : (∑ q ∈ Q, w q x) ≤ M * V (N - x) := by
    have hv := (hX x hx).2.2.2
    calc
      _ ≤ ∑ q ∈ Q, if q = (N - x).minFac then M * V (N - x) else 0 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨_, hm, hs⟩ := hw q hq x hx
        by_cases h : 0 < w q x
        · rw [if_pos (hs h).1, (hs h).2, mul_one]
          exact hm
        · exact (le_of_not_gt h).trans (by split <;> positivity)
      _ ≤ _ := by
        rw [Finset.sum_ite_eq']
        split <;> first | exact le_rfl | positivity
  let H := fun q x => w q x + if q ∣ N - x then c q else 0
  have hrow (x : ℕ) (hx : x ∈ X) :
      (∑ q ∈ Q, H q x * T x) ≤ L * (M * (U x * V (N - x)) + A * U x / a) / S := by
    obtain ⟨hx0,hxn,hu,hv⟩ := hX x hx
    have ht : 0 ≤ T x := div_nonneg (mul_nonneg hu
      (Real.log_nonneg (by exact_mod_cast hx0))) hS.le
    have ht' : T x ≤ U x * L / S := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hx0) (by exact_mod_cast hxn.le)) hu) hS.le
    rw [← Finset.sum_mul]
    have hh : (∑ q ∈ Q, H q x) ≤ M * V (N - x) + A / a := by
      simp only [H, Finset.sum_add_distrib]
      exact add_le_add (hw' x hx) (hd x hx)
    exact (mul_le_mul hh ht' ht (by positivity)).trans_eq (by ring)
  calc
    _ = (∑ q ∈ Q, ∑ x ∈ X, H q x * T x) / B := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hb := (hQ q hq).2.2.2.2
      dsimp only [cost, H]
      field_simp
    _ ≤ (∑ x ∈ X, L * (M * (U x * V (N - x)) + A * U x / a) / S) / B := by
      rw [Finset.sum_comm]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hrow) hB.le
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
      ring
