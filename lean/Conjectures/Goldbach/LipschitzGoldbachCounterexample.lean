import Mathlib

theorem Conjectures.Goldbach.LipschitzGoldbachCounterexample : (by
    classical
    exact ¬ ∃ p q : Quaternion ℤ, (p.normSq).natAbs.Prime ∧ (q.normSq).natAbs.Prime ∧
      0 ≤ p.re ∧ 0 ≤ p.imI ∧ 0 ≤ p.imJ ∧ 0 ≤ p.imK ∧
      0 ≤ q.re ∧ 0 ≤ q.imI ∧ 0 ≤ q.imJ ∧ 0 ≤ q.imK ∧
      p + q = ⟨1, 1, 1, 8⟩) := by
  rintro ⟨p, q, hp, hq, h1, h2, h3, h4, h5, h6, h7, h8, hs⟩
  have e1 : p.re + q.re = 1 := by simpa using congrArg (fun x : Quaternion ℤ => x.re) hs
  have e2 : p.imI + q.imI = 1 := by simpa using congrArg (fun x : Quaternion ℤ => x.imI) hs
  have e3 : p.imJ + q.imJ = 1 := by simpa using congrArg (fun x : Quaternion ℤ => x.imJ) hs
  have e4 : p.imK + q.imK = 8 := by simpa using congrArg (fun x : Quaternion ℤ => x.imK) hs
  rw [Quaternion.normSq_def'] at hp hq
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 e1 e2 e3 e4 hp hq
  obtain rfl : a' = 1 - a := by omega
  obtain rfl : b' = 1 - b := by omega
  obtain rfl : c' = 1 - c := by omega
  obtain rfl : d' = 8 - d := by omega
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  have hd : d ≤ 8 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    (revert hp hq; norm_num)
