import Mathlib

open PowerSeries in
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Ff17ReciprocalDigits : (by
  classical
  exact
    ∀ (K : Type) [Field K] (m : ℕ) (a : K), a ≠ 0 →
    let X := Fin m → K
    let seq := fun (b : K) (u : X) (i : ℕ) =>
      if i = 0 then b else if h : i-1 < m then u ⟨i-1,h⟩ else 0
    ∃ e : X ≃ X, ∀ u : X, ∀ r : ℕ, r ≤ m →
      (∑ i ∈ Finset.range (r+1), seq a u i * seq a⁻¹ (e u) (r-i)) =
        if r = 0 then 1 else 0) := by
  intro K _ m a ha X seq
  let F := fun (b : K) (u : X) => mk (seq b u)
  let T := fun (b : K) (u : X) (i : Fin m) => coeff (i.val+1) (F b u)⁻¹
  have c (b : K) (u : X) : constantCoeff (F b u) = b := by
    simp [F, seq]
  have digit (b : K) (u : X) (i : Fin m) : coeff (i.val+1) (F b u) = u i := by
    simp [F, seq, i.isLt]
  have trunc (b : K) (u : X) (n : ℕ) (hn : n ≤ m) :
      coeff n (F b⁻¹ (T b u)) = coeff n (F b u)⁻¹ := by
    cases n with
    | zero => simp only [coeff_zero_eq_constantCoeff, constantCoeff_inv, c]
    | succ i => exact digit b⁻¹ (T b u) ⟨i, hn⟩
  have mul (p q : PowerSeries K) (n : ℕ) :
      coeff n (p*q) = ∑ i ∈ Finset.range (n+1), coeff i p * coeff (n-i) q := by
    rw [coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i p * coeff j q) n
  have cong (p q t : PowerSeries K)
      (h : ∀ n, n ≤ m → coeff n q = coeff n t) (n : ℕ) (hn : n ≤ m) :
      coeff n (p*q) = coeff n (p*t) := by
    rw [mul, mul]
    exact Finset.sum_congr rfl fun i _ => by rw [h _ (by omega)]
  have prod (b : K) (hb : b ≠ 0) (u : X) (n : ℕ) (hn : n ≤ m) :
      coeff n (F b u * F b⁻¹ (T b u)) = coeff n (1 : PowerSeries K) := by
    refine (cong _ _ _ (trunc b u) n hn).trans ?_
    rw [PowerSeries.mul_inv_cancel _ (by rw [c]; exact hb)]
  have back (b : K) (hb : b ≠ 0) (u : X) : T b⁻¹ (T b u) = u := by
    funext i
    let p := F b u
    let q := F b⁻¹ (T b u)
    have h := cong q⁻¹ _ _ (prod b hb u) (i.val+1) i.isLt
    change coeff _ (q⁻¹ * (p*q)) = coeff _ (q⁻¹ * 1) at h
    have hq : constantCoeff q ≠ 0 := by unfold q; rw [c]; exact inv_ne_zero hb
    rw [mul_comm p q, ← mul_assoc, PowerSeries.inv_mul_cancel q hq, one_mul, mul_one] at h
    exact h.symm.trans (digit b u i)
  refine ⟨⟨T a, T a⁻¹, back a ha, ?_⟩, ?_⟩
  · intro u
    simpa only [inv_inv] using back a⁻¹ (inv_ne_zero ha) u
  · intro u r hr
    have h := prod a ha u r hr
    rw [mul, coeff_one] at h
    simp only [F, coeff_mk] at h
    exact h

