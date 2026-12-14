import Mathlib

theorem Conjectures.Erdos.Ms19SquareQuotient : (by
  classical
  exact
    let M := MvPowerSeries (Fin 2) ℂ
    let S := PowerSeries ℂ
    let X : S := PowerSeries.X
    let pull := fun h : S => PowerSeries.subst (X^2) h
    let sign := PowerSeries.rescale (-1 : ℂ)
    Function.Injective pull ∧
    (∀ h : S, (sign h = h ↔ ∃ b : S, pull b = h)) ∧
    (∀ h : S, ∃! q : S × S, h = pull q.1 + X * pull q.2) ∧
    PowerSeries.order (pull X) = 2) := by
  classical
  intro M
  clear M
  let X : PowerSeries ℂ := PowerSeries.X
  let p := fun f : PowerSeries ℂ => PowerSeries.subst (X ^ 2) f
  let s := PowerSeries.rescale (-1 : ℂ)
  let c := fun n : ℕ => PowerSeries.coeff (R := ℂ) n
  have ext2 {f g : PowerSeries ℂ}
      (he : ∀ n, c (2 * n) f = c (2 * n) g)
      (ho : ∀ n, c (2 * n + 1) f = c (2 * n + 1) g) : f = g := by
    apply PowerSeries.ext
    intro n
    rcases (show ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 from ⟨n / 2, by omega⟩) with
      ⟨k, hk | hk⟩
    · subst n
      exact he k
    · subst n
      exact ho k
  have pe (n : ℕ) (f : PowerSeries ℂ) : c (2 * n) (p f) = c n f := by
    dsimp only [c, p, X]
    rw [PowerSeries.coeff_subst_X_pow] <;>
      simp [show 2 ∣ 2 * n by omega, show 2 * n / 2 = n by omega]
  have po (n : ℕ) (f : PowerSeries ℂ) : c (2 * n + 1) (p f) = 0 := by
    dsimp only [c, p, X]
    rw [PowerSeries.coeff_subst_X_pow] <;>
      simp [show ¬ 2 ∣ 2 * n + 1 by omega]
  have shift (n : ℕ) (f : PowerSeries ℂ) : c (n + 1) (X * f) = c n f := by
    simp [c, X]
  have xe (n : ℕ) (f : PowerSeries ℂ) : c (2 * n) (X * p f) = 0 := by
    cases n with
    | zero => simp [c, X, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, shift, po]
  let ev := fun h : PowerSeries ℂ => PowerSeries.mk (fun n => c (2 * n) h)
  let od := fun h : PowerSeries ℂ => PowerSeries.mk (fun n => c (2 * n + 1) h)
  have evc (n : ℕ) (h : PowerSeries ℂ) : c n (ev h) = c (2 * n) h := by
    simp [ev, c, PowerSeries.coeff_mk]
  have odc (n : ℕ) (h : PowerSeries ℂ) : c n (od h) = c (2 * n + 1) h := by
    simp [od, c, PowerSeries.coeff_mk]
  have se (n : ℕ) (h : PowerSeries ℂ) : c (2 * n) (s h) = c (2 * n) h := by
    dsimp only [c, s]
    rw [PowerSeries.coeff_rescale, pow_mul]
    simp
  have so (n : ℕ) (h : PowerSeries ℂ) : c (2 * n + 1) (s h) = -c (2 * n + 1) h := by
    dsimp only [c, s]
    rw [PowerSeries.coeff_rescale, pow_succ, pow_mul]
    simp
  change Function.Injective p ∧
    (∀ h, s h = h ↔ ∃ b, p b = h) ∧
    (∀ h, ∃! q : PowerSeries ℂ × PowerSeries ℂ, h = p q.1 + X * p q.2) ∧
    PowerSeries.order (p X) = 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply PowerSeries.ext
    intro n
    exact (pe n a).symm.trans ((congrArg (c (2 * n)) hab).trans (pe n b))
  · intro h
    constructor
    · intro hh
      refine ⟨ev h, ext2 (fun n => (pe n _).trans (evc n h)) ?_⟩
      intro n
      rw [po]
      have e := so n h
      rw [hh] at e
      linear_combination -e / 2
    · rintro ⟨b, rfl⟩
      apply ext2 (fun n => se n _)
      intro n
      rw [so, po, neg_zero]
  · intro h
    refine ⟨(ev h, od h), ?_, ?_⟩
    · apply ext2
      · intro n
        simp only [map_add, pe, xe, add_zero, evc]
      · intro n
        simp only [map_add, po, shift, pe, zero_add, odc]
    · intro q hq
      apply Prod.ext
      · apply PowerSeries.ext
        intro n
        change c n q.1 = c n (ev h)
        rw [evc, hq, map_add, pe, xe, add_zero]
      · apply PowerSeries.ext
        intro n
        change c n q.2 = c n (od h)
        rw [odc, hq, map_add, po, shift, pe, zero_add]
  · have hx : p X = X ^ 2 := by
      apply ext2
      · intro n
        rw [pe]
        simp only [c, X, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        split_ifs <;> first | rfl | omega
      · intro n
        rw [po]
        simp only [c, X, PowerSeries.coeff_X_pow]
        split_ifs <;> first | rfl | omega
    rw [hx]
    simp [X, PowerSeries.order_X_pow]
