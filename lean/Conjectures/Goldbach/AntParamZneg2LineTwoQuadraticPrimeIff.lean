import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

-- Evaluating the generator at minus x identifies divisibility on the boundary line.
-- The boundary-line question for Gaussian integers was studied by Holben and Jordan.
private theorem line_prime (x : ℤ) :
    Prime (⟨x, 1⟩ : Zsqrtd (-2)) ↔ Prime (x ^ 2 + 2) := by
  let n : ℤ := x ^ 2 + 2
  let s : Zsqrtd (-2) := ⟨x, 1⟩
  let e (v : Zsqrtd (-2)) : ℤ := v.re - x * v.im
  have divs (v : Zsqrtd (-2)) : s ∣ v ↔ n ∣ e v := by
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨-w.im, ?_⟩
      change x * w.re + (-2) * 1 * w.im - x * (x * w.im + 1 * w.re) = (x ^ 2 + 2) * -w.im
      ring
    · rintro ⟨k, hk⟩
      change v.re - x * v.im = (x ^ 2 + 2) * k at hk
      refine ⟨⟨v.im + x * k, -k⟩, ?_⟩
      ext
      · change v.re = x * (v.im + x * k) + (-2) * 1 * -k
        linarith only [hk]
      · change v.im = x * -k + 1 * (v.im + x * k)
        ring
  have bound : 1 < n := by dsimp [n]; nlinarith [sq_nonneg x]
  have hn : ¬ n ∣ 1 := fun h => (not_lt_of_ge (Int.le_of_dvd (by decide : (0 : ℤ) < 1) h)) bound
  have castdiv (a : ℤ) : s ∣ (⟨a, 0⟩ : Zsqrtd (-2)) ↔ n ∣ a := by
    simpa [e] using divs (⟨a, 0⟩ : Zsqrtd (-2))
  constructor
  · intro hp
    refine ⟨by omega, fun h => hn (isUnit_iff_dvd_one.mp h), ?_⟩
    intro a b h
    have h' : s ∣ (⟨a,0⟩ : Zsqrtd (-2)) * ⟨b,0⟩ := by
      apply (divs _).mpr
      simpa [e, Zsqrtd.re_mul, Zsqrtd.im_mul] using h
    exact (hp.dvd_or_dvd h').imp (castdiv a).mp (castdiv b).mp
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg Zsqrtd.im h
      exact (by decide : (1 : ℤ) ≠ 0) h1
    · intro hu
      apply hn
      simpa [e] using (divs 1).mp (isUnit_iff_dvd_one.mp hu)
    · intro a b hd
      have h := (divs _).mp hd
      have hm : e a * e b = e (a*b) + n * (a.im*b.im) := by
        simp [e, n, Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      have hab : n ∣ e a * e b := hm ▸ dvd_add h (dvd_mul_right _ _)
      exact (hp.dvd_or_dvd hab).imp (divs a).mpr (divs b).mpr

theorem Conjectures.Goldbach.AntParamZneg2LineTwoQuadraticPrimeIff : (by
  classical
  exact ∀ m : ℤ, 2 ≤ m →
    ((∃ p q : Zsqrtd (-2),
        Prime p ∧ Prime q ∧
        0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
        p + q = ⟨2 * m, 2⟩) ↔
      (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * m.natAbs ∧
        Nat.Prime (x ^ 2 + 2) ∧ Nat.Prime (y ^ 2 + 2)))) := by
  have line (x : ℕ) (_hx : 0 < x) :
      Prime (⟨(x : ℤ), 1⟩ : Zsqrtd (-2)) ↔ Nat.Prime (x ^ 2 + 2) := by
    rw [line_prime, Nat.prime_iff_prime_int]
    push_cast
    rfl
  intro m hm
  have hm' : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  constructor
  · rintro ⟨p, q, hp, hq, hpx, hpy, hqx, hqy, e⟩
    have ex : p.re + q.re = 2 * m := congrArg Zsqrtd.re e
    have ey : p.im + q.im = 2 := congrArg Zsqrtd.im e
    have px : (p.re.natAbs : ℤ) = p.re := Int.natAbs_of_nonneg (by omega)
    have qx : (q.re.natAbs : ℤ) = q.re := Int.natAbs_of_nonneg (by omega)
    have pe : (⟨(p.re.natAbs : ℤ), 1⟩ : Zsqrtd (-2)) = p := by
      ext <;> simp only <;> omega
    have qe : (⟨(q.re.natAbs : ℤ), 1⟩ : Zsqrtd (-2)) = q := by
      ext <;> simp only <;> omega
    refine ⟨p.re.natAbs, q.re.natAbs, by omega, by omega, by omega, ?_, ?_⟩
    · exact (line _ (by omega)).mp (pe.symm ▸ hp)
    · exact (line _ (by omega)).mp (qe.symm ▸ hq)
  · rintro ⟨x, y, hx, hy, hxy, hp, hq⟩
    refine ⟨⟨(x : ℤ), 1⟩, ⟨(y : ℤ), 1⟩, (line x hx).mpr hp, (line y hy).mpr hq, ?_, (show (0 : ℤ) < 1 by decide), ?_, (show (0 : ℤ) < 1 by decide), ?_⟩
    · change (0 : ℤ) < x
      exact_mod_cast hx
    · change (0 : ℤ) < y
      exact_mod_cast hy
    · ext
      · change (x : ℤ) + y = 2 * m
        omega
      · rfl
