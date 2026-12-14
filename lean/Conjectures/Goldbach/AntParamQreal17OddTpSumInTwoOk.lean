import Mathlib

namespace Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux

theorem spar (k x y : ℤ) :
    (x * x + x * y - 2 * k * (y * y)) % 2 ≠ 0 ↔ (x % 2 ≠ 0 ∧ y % 2 = 0) := by
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;> obtain ⟨c, hc | hc⟩ := Int.even_or_odd' y <;>
    subst ha <;> subst hc
  · have e : (2 * a) * (2 * a) + (2 * a) * (2 * c) - 2 * k * ((2 * c) * (2 * c)) =
        2 * (2 * a * a + 2 * a * c - k * ((2 * c) * (2 * c))) := by ring
    rw [e]
    omega
  · have e : (2 * a) * (2 * a) + (2 * a) * (2 * c + 1) - 2 * k * ((2 * c + 1) * (2 * c + 1)) =
        2 * (2 * a * a + a * (2 * c + 1) - k * ((2 * c + 1) * (2 * c + 1))) := by ring
    rw [e]
    omega
  · have e : (2 * a + 1) * (2 * a + 1) + (2 * a + 1) * (2 * c) -
        2 * k * ((2 * c) * (2 * c)) =
        2 * (2 * a * a + 2 * a + (2 * a + 1) * c - k * ((2 * c) * (2 * c))) + 1 := by ring
    rw [e]
    omega
  · have e : (2 * a + 1) * (2 * a + 1) + (2 * a + 1) * (2 * c + 1) -
        2 * k * ((2 * c + 1) * (2 * c + 1)) =
        2 * (2 * a * a + 3 * a + 2 * a * c + c + 1 -
          k * ((2 * c + 1) * (2 * c + 1))) := by ring
    rw [e]
    omega

theorem add_pos17 (a b c d : ℤ) (ha : 0 < a) (hc : 0 < c) (h1 : 17 * (b * b) < a * a)
    (h2 : 17 * (d * d) < c * c) : 17 * ((b + d) * (b + d)) < (a + c) * (a + c) := by
  have key : 17 * (b * d) < a * c := by
    by_contra hle
    have hle' : a * c ≤ 17 * (b * d) := by omega
    have hac : 0 ≤ a * c := (mul_pos ha hc).le
    have hB : (a * c) * (a * c) ≤ (17 * (b * d)) * (17 * (b * d)) :=
      mul_le_mul hle' hle' hac (by omega)
    have hd0 := mul_self_nonneg d
    have hb0 := mul_self_nonneg b
    have hA : (17 * (b * b) + 1) * (17 * (d * d) + 1) ≤ (a * a) * (c * c) :=
      mul_le_mul (by omega) (by omega) (by omega) (mul_self_nonneg a)
    nlinarith [hA, hB, hb0, hd0]
  nlinarith [key, h1, h2]

theorem hnd17 (t : QuadraticAlgebra ℤ 4 1) :
    QuadraticAlgebra.norm t = t.re * t.re + t.re * t.im - 2 * 2 * (t.im * t.im) := by
  rw [QuadraticAlgebra.norm_def]
  ring

end Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux

theorem Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOk : (by
  classical
  exact ∀ p q : QuadraticAlgebra ℤ 4 1,
    QuadraticAlgebra.norm p % 2 ≠ 0 →
    QuadraticAlgebra.norm q % 2 ≠ 0 →
    (0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p) →
    (0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q) →
    ∃ z : QuadraticAlgebra ℤ 4 1,
      p + q = (⟨2, 0⟩ : QuadraticAlgebra ℤ 4 1) * z ∧
      0 < 2 * z.re + z.im ∧ 0 < QuadraticAlgebra.norm z) := by
  rintro p q hp hq ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
  rw [Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.hnd17 p] at hp hp2
  rw [Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.hnd17 q] at hq hq2
  obtain ⟨a1, a2⟩ := (Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.spar 2 p.re p.im).mp hp
  obtain ⟨b1, b2⟩ := (Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.spar 2 q.re q.im).mp hq
  obtain ⟨u, hu⟩ : ∃ u, p.re + q.re = 2 * u := ⟨(p.re + q.re) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, p.im + q.im = 2 * v := ⟨(p.im + q.im) / 2, by omega⟩
  refine ⟨⟨u, v⟩, QuadraticAlgebra.ext ?_ ?_, ?_, ?_⟩
  · show p.re + q.re = 2 * u + 4 * 0 * v
    omega
  · show p.im + q.im = 2 * v + 0 * u + 1 * 0 * v
    omega
  · show 0 < 2 * u + v
    omega
  · rw [Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.hnd17]
    show 0 < u * u + u * v - 2 * 2 * (v * v)
    have h1 : 17 * (p.im * p.im) < (2 * p.re + p.im) * (2 * p.re + p.im) := by nlinarith
    have h2 : 17 * (q.im * q.im) < (2 * q.re + q.im) * (2 * q.re + q.im) := by nlinarith
    have hs := Conjectures.Goldbach.AntParamQreal17OddTpSumInTwoOkAux.add_pos17 (2 * p.re + p.im) p.im (2 * q.re + q.im) q.im hp1 hq1 h1 h2
    have e1 : 2 * p.re + p.im + (2 * q.re + q.im) = 4 * u + 2 * v := by omega
    rw [e1, hv] at hs
    nlinarith
