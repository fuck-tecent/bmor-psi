import Mathlib

theorem Conjectures.Goldbach.AlgfNoncommLipschitzTernaryCornerObstruction : (by
  classical
  exact ¬ ∃ (p q r : Quaternion ℤ) (m₁ m₂ m₃ : ℕ),
    0 < p.re ∧ 0 < p.imI ∧ 0 < p.imJ ∧ 0 < p.imK ∧
    0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
    0 < r.re ∧ 0 < r.imI ∧ 0 < r.imJ ∧ 0 < r.imK ∧
    p.normSq = (m₁ : ℤ) ∧ q.normSq = (m₂ : ℤ) ∧ r.normSq = (m₃ : ℤ) ∧
    m₁.Prime ∧ m₂.Prime ∧ m₃.Prime ∧
    p + q + r = (⟨3, 3, 3, 4⟩ : Quaternion ℤ)) := by
  suffices bound : ∀ (a : Quaternion ℤ) (m : ℕ),
      0 < a.re → 0 < a.imI → 0 < a.imJ → 0 < a.imK →
      a.normSq = (m : ℤ) → m.Prime → 5 ≤ a.re + a.imI + a.imJ + a.imK by
    rintro ⟨p, q, r, m₁, m₂, m₃, hp₀, hp₁, hp₂, hp₃, hq₀, hq₁, hq₂, hq₃,
      hr₀, hr₁, hr₂, hr₃, np, nq, nr, pp, pq, pr, h⟩
    have sp := bound p m₁ hp₀ hp₁ hp₂ hp₃ np pp
    have sq := bound q m₂ hq₀ hq₁ hq₂ hq₃ nq pq
    have sr := bound r m₃ hr₀ hr₁ hr₂ hr₃ nr pr
    have h₀ : p.re + q.re + r.re = 3 := congrArg (fun a : Quaternion ℤ => a.re) h
    have h₁ : p.imI + q.imI + r.imI = 3 := congrArg (fun a : Quaternion ℤ => a.imI) h
    have h₂ : p.imJ + q.imJ + r.imJ = 3 := congrArg (fun a : Quaternion ℤ => a.imJ) h
    have h₃ : p.imK + q.imK + r.imK = 4 := congrArg (fun a : Quaternion ℤ => a.imK) h
    omega
  intro a m ha hb hc hd hn hm
  by_contra hs
  have h₀ : a.re = 1 := by omega
  have h₁ : a.imI = 1 := by omega
  have h₂ : a.imJ = 1 := by omega
  have h₃ : a.imK = 1 := by omega
  rw [Quaternion.normSq_def', h₀, h₁, h₂, h₃] at hn
  norm_num at hn
  have heq : m = 4 := by omega
  exact (by decide : ¬ Nat.Prime 4) (heq ▸ hm)
