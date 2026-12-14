import Mathlib

theorem Conjectures.TwinPrimes.AdaptiveIntervalSurplusFromFixedCellDeficits : (by
  classical
  exact
    ∀ (m n : ℕ) (a : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i) → (∀ i j, -b i ≤ a i j) →
    let S := fun (i : Fin m) (l r : ℕ) => ∑ j : Fin n, if l ≤ j.val ∧ j.val < r then a i j else 0
    ∀ (k : ℕ) (h : Fin (k+1) → ℕ) (w : ℕ), Monotone h → h 0 = 0 → h (Fin.last k) = n →
    (∀ j : Fin k, h j.succ ≤ h j.castSucc + w) →
    ∀ L R : Fin m → ℕ, (∀ i, L i ≤ R i ∧ R i ≤ n) →
    (∑ i, S i (L i) (R i)) ≤ (∑ i, S i 0 n) +
     (∑ j : Fin k, ∑ i, max 0 (-S i (h j.castSucc) (h j.succ))) + 2*(w:ℝ)*(∑ i, b i)) := by
  classical
  intro m n a b hb ha S k h w hm h0 hn hw L R hLR
  let F := fun (s : ℕ) (f : Fin s → ℝ) (t : ℕ) =>
    ∑ j : Fin s, if j.val < t then f j else 0
  have step (s : ℕ) (f : Fin s → ℝ) (u : Fin s) :
      F s f (u.val + 1) = F s f u.val + f u := by
    have one : (∑ j : Fin s, if j = u then f j else 0) = f u := by simp
    unfold F
    rw [← one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = u
    · subst j
      simp
    · have e : j.val < u.val + 1 ↔ j.val < u.val := by omega
      simp [e, hj]
  have cover (t : ℕ) (ht : t ≤ n) :
      ∃ x y : Fin (k+1), h x ≤ t ∧ t ≤ h y ∧ h y ≤ h x + w := by
    have aux (z : Fin (k+1)) : t ≤ h z →
        ∃ x y : Fin (k+1), h x ≤ t ∧ t ≤ h y ∧ h y ≤ h x + w := by
      induction z using Fin.induction with
      | zero =>
        intro hz
        exact ⟨0, 0, by omega, hz, by omega⟩
      | succ j ih =>
        intro hz
        by_cases hj : t ≤ h j.castSucc
        · exact ih hj
        · exact ⟨j.castSucc, j.succ, by omega, hz, hw j⟩
    exact aux (Fin.last k) (ht.trans_eq hn.symm)
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k)), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let P := F n (a i)
  have diff (l r : ℕ) (hlr : l ≤ r) : S i l r = P r - P l := by
    change (∑ j : Fin n, if l ≤ j.val ∧ j.val < r then a i j else 0) =
      F n (a i) r - F n (a i) l
    unfold F
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring
  have inc : Monotone (fun z : Fin (n+1) => P z.val + (z.val : ℝ) * b i) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    change F n (a i) (j.val) + (j.val : ℝ) * b i ≤
      F n (a i) (j.val + 1) + ((↑(j.val + 1) : ℝ)) * b i
    rw [step n (a i) j, Nat.cast_add, Nat.cast_one]
    linarith only [ha i j]
  have loss (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ n) (hd : y ≤ x + w) :
      P x ≤ P y + (w : ℝ) * b i := by
    have e : P x + (x : ℝ) * b i ≤ P y + (y : ℝ) * b i :=
      inc (show (⟨x, by omega⟩ : Fin (n+1)) ≤ ⟨y, by omega⟩ from hxy)
    have c : (y : ℝ) ≤ (x : ℝ) + w := by exact_mod_cast hd
    linarith only [e, mul_le_mul_of_nonneg_right c (hb i)]
  let d := fun j : Fin k => max 0 (-S i (h j.castSucc) (h j.succ))
  let D := fun z : Fin (k+1) => F k d z.val
  have ds (j : Fin k) : D j.succ = D j.castSucc + d j := step k d j
  have md : Monotone D := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    rw [ds]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have mp : Monotone (fun z => P (h z) + D z) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    change P (h j.castSucc) + D j.castSucc ≤ P (h j.succ) + D j.succ
    rw [ds]
    have e : -S i (h j.castSucc) (h j.succ) ≤ d j := le_max_right _ _
    rw [diff _ _ (hm (Fin.castSucc_le_succ j))] at e
    linarith only [e]
  have dz : D 0 = 0 := by simp [D, F]
  have dk : D (Fin.last k) = ∑ j, d j := by
    change (∑ j : Fin k, if j.val < k then d j else 0) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rfl
    · exact absurd j.isLt (by assumption)
  obtain ⟨hl, hr⟩ := hLR i
  obtain ⟨x, u, hx, hu, hxu⟩ := cover (L i) (hl.trans hr)
  obtain ⟨v, y, hv, hy, hvy⟩ := cover (R i) hr
  have yn : h y ≤ n := (hm (Fin.le_last y)).trans_eq hn
  have left := loss (h x) (L i) hx (hl.trans hr) (hu.trans hxu)
  have right := loss (R i) (h y) hy yn (by omega)
  rw [diff _ _ hl, diff _ _ (Nat.zero_le n)]
  change P (R i) - P (L i) ≤ P n - P 0 + (∑ j, d j) + 2 * (w : ℝ) * b i
  have bound : P (h y) - P (h x) ≤ P n - P 0 + (∑ j, d j) := by
    have e₁ : P (h 0) + D 0 ≤ P (h x) + D x := mp (Fin.zero_le x)
    have e₂ : P (h y) + D y ≤ P (h (Fin.last k)) + D (Fin.last k) :=
      mp (Fin.le_last y)
    rw [h0, dz] at e₁
    rw [hn, dk] at e₂
    rcases le_total x y with hxy | hyx
    · linarith only [e₁, e₂, md hxy]
    · have eq : h y = h x := le_antisymm (hm hyx) (hx.trans (hl.trans hy))
      rw [eq]
      have e : P (h 0) + D 0 ≤ P (h (Fin.last k)) + D (Fin.last k) :=
        mp (Fin.zero_le _)
      rw [h0, dz, hn, dk] at e
      linarith only [e]
  linarith only [bound, left, right]
