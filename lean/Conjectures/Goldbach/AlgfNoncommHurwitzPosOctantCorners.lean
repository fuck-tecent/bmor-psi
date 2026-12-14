import Mathlib

private lemma octant (p : Quaternion ℚ) (m : ℕ)
    (h : (∃ a b c d : ℤ, p = ⟨a,b,c,d⟩) ∨
      (∃ a b c d : ℤ, p = ⟨(a:ℚ)+1/2,(b:ℚ)+1/2,(c:ℚ)+1/2,(d:ℚ)+1/2⟩))
    (ha : 0 < p.re) (hb : 0 < p.imI) (hc : 0 < p.imJ) (hd : 0 < p.imK)
    (eb : p.imI < 1) (ec : p.imJ < 1) (ed : p.imK < 1)
    (hn : p.normSq = m) (hm : m.Prime) : 1 < p.re := by
  have half (k : ℤ) (hl : 0 < (k:ℚ)+1/2) (hu : (k:ℚ)+1/2 ≤ 1) : k = 0 := by
    have a : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℚ) < k by linarith)
    have b : k < (1:ℤ) := by exact_mod_cast (show (k:ℚ) < 1 by linarith)
    omega
  by_contra! hle
  rcases h with ⟨a,b,c,d,rfl⟩|⟨a,b,c,d,rfl⟩
  · change 0 < (b:ℚ) at hb
    change (b:ℚ) < 1 at eb
    norm_cast at hb eb
    omega
  · have h1 := half a ha hle
    have h2 := half b hb eb.le
    have h3 := half c hc ec.le
    have h4 := half d hd ed.le
    have hm2 : (2:ℚ) ≤ m := by exact_mod_cast hm.two_le
    norm_num [Quaternion.normSq_def',h1,h2,h3,h4] at hn
    linarith

theorem Conjectures.Goldbach.AlgfNoncommHurwitzPosOctantCorners : (by
  classical
  exact (¬ ∃ (p q : Quaternion ℚ) (m n : ℕ),
      0 < p.re ∧ 0 < p.imI ∧ 0 < p.imJ ∧ 0 < p.imK ∧
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
      p + q = (⟨1, 1, 1, 1⟩ : Quaternion ℚ)) ∧
    (¬ ∃ (p q : Quaternion ℚ) (m n : ℕ),
      0 < p.re ∧ 0 < p.imI ∧ 0 < p.imJ ∧ 0 < p.imK ∧
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
      p + q = (⟨2, 1, 1, 1⟩ : Quaternion ℚ))) := by
  constructor
  · rintro ⟨p,q,m,n,pa,pb,pc,pd,qa,qb,qc,qd,hp,hq,ep,eq,hm,hn,e⟩
    have x : p.re + q.re = 1 := congrArg (fun u : Quaternion ℚ => u.re) e
    have y : p.imI + q.imI = 1 := congrArg (fun u : Quaternion ℚ => u.imI) e
    have z : p.imJ + q.imJ = 1 := congrArg (fun u : Quaternion ℚ => u.imJ) e
    have w : p.imK + q.imK = 1 := congrArg (fun u : Quaternion ℚ => u.imK) e
    have u := octant p m hp pa pb pc pd (by linarith) (by linarith) (by linarith) ep hm
    have v := octant q n hq qa qb qc qd (by linarith) (by linarith) (by linarith) eq hn
    linarith
  · rintro ⟨p,q,m,n,pa,pb,pc,pd,qa,qb,qc,qd,hp,hq,ep,eq,hm,hn,e⟩
    have x : p.re + q.re = 2 := congrArg (fun u : Quaternion ℚ => u.re) e
    have y : p.imI + q.imI = 1 := congrArg (fun u : Quaternion ℚ => u.imI) e
    have z : p.imJ + q.imJ = 1 := congrArg (fun u : Quaternion ℚ => u.imJ) e
    have w : p.imK + q.imK = 1 := congrArg (fun u : Quaternion ℚ => u.imK) e
    have u := octant p m hp pa pb pc pd (by linarith) (by linarith) (by linarith) ep hm
    have v := octant q n hq qa qb qc qd (by linarith) (by linarith) (by linarith) eq hn
    linarith
