import Mathlib

private abbrev R := Zsqrtd (-2)

private theorem norm_le_of_dvd {z w : R} (h : z ∣ w) (hw : 0 < w.norm) :
    z.norm ≤ w.norm := by
  apply Int.le_of_dvd hw
  obtain ⟨k, hk⟩ := h
  exact ⟨k.norm, by rw [hk, Zsqrtd.norm_mul]⟩

private theorem not_prime_product (f g : R) (hf : 1 < f.norm) (hg : 1 < g.norm) :
    ¬ Prime (f * g) := by
  intro hp
  rcases hp.dvd_or_dvd (dvd_refl (f * g)) with h | h
  · have hh := norm_le_of_dvd h (by omega : 0 < f.norm)
    rw [Zsqrtd.norm_mul] at hh
    exact (lt_mul_of_one_lt_right (by omega : 0 < f.norm) hg).not_ge hh
  · have hh := norm_le_of_dvd h (by omega : 0 < g.norm)
    rw [Zsqrtd.norm_mul] at hh
    exact (lt_mul_of_one_lt_left (by omega : 0 < g.norm) hf).not_ge hh

private def point (i : Fin 55) (j : Fin 5) : R := ⟨(i.val : ℤ) + 1, (j.val : ℤ) + 1⟩
private def other (i : Fin 55) (j : Fin 5) : R := ⟨55 - (i.val : ℤ), 5 - (j.val : ℤ)⟩

private theorem finish
    (cover : ∀ i j, ¬ Prime (point i j) ∨ ¬ Prime (other i j)) :
    ¬ ∃ p q : R, Prime p ∧ Prime q ∧
      0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧ p + q = ⟨56, 6⟩ := by
  rintro ⟨p, q, hp, hq, hpr, hpi, hqr, hqi, hsum⟩
  have hr : p.re + q.re = 56 := congrArg Zsqrtd.re hsum
  have hi : p.im + q.im = 6 := congrArg Zsqrtd.im hsum
  let i : Fin 55 := ⟨(p.re - 1).toNat, by omega⟩
  let j : Fin 5 := ⟨(p.im - 1).toNat, by omega⟩
  have ep : point i j = p := by
    ext <;> simp only [point, i, j] <;> omega
  have eq : other i j = q := by
    ext <;> simp only [other, i, j] <;> omega
  have hc := cover i j
  rw [ep, eq] at hc
  exact hc.elim (fun h => h hp) (fun h => h hq)

private def factors : List R :=
  [⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨3, -1⟩, ⟨3, 1⟩, ⟨3, -2⟩, ⟨1, -3⟩, ⟨3, -4⟩]

-- Multiplying by the conjugate gives the two numerators of the quotient.
private def quotient (z f : R) : R :=
  ⟨(z.re * f.re + 2 * z.im * f.im) / f.norm,
    (z.im * f.re - z.re * f.im) / f.norm⟩

private def checks (z f : R) : Bool :=
  let g := quotient z f
  decide (f * g = z ∧ 1 < f.norm ∧ 1 < g.norm)

private theorem nonprime_of_check {z : R} (h : factors.any (checks z) = true) :
    ¬ Prime z := by
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp h
  have hv : f * quotient z f = z ∧ 1 < f.norm ∧ 1 < (quotient z f).norm :=
    of_decide_eq_true hf
  exact hv.1 ▸ not_prime_product f (quotient z f) hv.2.1 hv.2.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem coverage : ∀ (i : Fin 55) (j : Fin 5),
    (factors.any (checks (point i j)) || factors.any (checks (other i j))) = true := by
  decide +kernel

theorem Conjectures.Goldbach.AntZneg2QuadrantBinaryCounterexample56Part6 : (by
  classical
  exact ¬ ∃ p q : Zsqrtd (-2),
    Prime p ∧ Prime q ∧
    0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
    p + q = ⟨56, 6⟩) := by
  apply finish
  intro i j
  exact (Bool.or_eq_true_iff.mp (coverage i j)).imp nonprime_of_check nonprime_of_check
