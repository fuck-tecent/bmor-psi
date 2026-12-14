import Conjectures.Goldbach.Anon13Eventual.ApElimDefs

namespace AP.Q

theorem readV_setV (e : Env) (i n : ℕ) (f : Fin n → ℂ) :
    readV (setV e i n f) i n = f := by
  funext j
  have hr : i ≤ 2 * (i+j.val) / 2 ∧ 2 * (i+j.val) / 2 < i+n := by omega
  have hi : i ≤ (2 * (i+j.val)+1) / 2 ∧ (2 * (i+j.val)+1) / 2 < i+n := by omega
  have hrj : (⟨2 * (i+j.val) / 2 - i, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  have hij : (⟨(2 * (i+j.val)+1) / 2 - i, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  apply Complex.ext
  · change setV e i n f (2 * (i+j.val)) = (f j).re
    rw [setV, dite_eq_left hr]
    dsimp only
    rw [hrj, ite_eq_left (show 2 * (i+j.val) % 2 = 0 by omega)]
  · change setV e i n f (2 * (i+j.val)+1) = (f j).im
    rw [setV, dite_eq_left hi]
    dsimp only
    rw [hij, ite_eq_right (show (2 * (i+j.val)+1) % 2 ≠ 0 by omega)]

theorem readAt_before (e : Env) (i n : ℕ) (f : Fin n → ℂ) (j : ℕ) (h : j < i) :
    readAt (setV e i n f) j = readAt e j := by
  unfold readAt
  rw [setV, dite_eq_right (by omega), setV, dite_eq_right (by omega)]

theorem readV_before (e : Env) (i n : ℕ) (f : Fin n → ℂ) (j k : ℕ) (h : j+k ≤ i) :
    readV (setV e i n f) j k = readV e j k := by
  funext l
  exact readAt_before e i n f _ (by omega)

theorem setV_eq_readV (e e' : Env) (i n : ℕ)
    (he : ∀ l, ¬(i ≤ l/2 ∧ l/2 < i+n) → e' l = e l) :
    setV e i n (readV e' i n) = e' := by
  funext l
  by_cases hl : i ≤ l/2 ∧ l/2 < i+n
  · rw [setV, dite_eq_left hl]
    dsimp only [readV, readAt]
    split <;> congr 1 <;> omega
  · rw [setV, dite_eq_right hl, he l hl]

end AP.Q
