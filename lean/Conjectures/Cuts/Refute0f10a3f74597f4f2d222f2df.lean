import Mathlib


private theorem positive_half_index (a : ℤ) (ha : 0 < (a : ℚ) + 1 / 2) :
    ∃ m : ℕ, (a : ℚ) + 1 / 2 = (m : ℚ) + 1 / 2 := by
  have hq : (-1 : ℚ) < (a : ℚ) := by linarith
  have hz : (-1 : ℤ) < a := by exact_mod_cast hq
  refine ⟨a.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ a)]

private theorem shape_hurwitz (p : Quaternion ℚ) (m : ℕ)
    (hp : 0 < p.re) (h1 : p.re < 1) (hi : 0 < p.imI) (hj : 0 < p.imJ) (hk : 0 < p.imK)
    (hL : ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)))
    (hm : p.normSq = (m : ℚ)) :
    ∃ a b c d : ℕ, p.re = (a : ℚ) + 1/2 ∧ p.imI = (b : ℚ) + 1/2 ∧
      p.imJ = (c : ℚ) + 1/2 ∧ p.imK = (d : ℚ) + 1/2 ∧
      m = a*a + a + (b*b + b) + (c*c + c) + (d*d + d) + 1 := by
  rcases hL with ⟨a,b,c,d,rfl⟩ | ⟨a,b,c,d,rfl⟩
  · change 0 < (a : ℚ) at hp
    change (a : ℚ) < 1 at h1
    have h : 0 < a := by exact_mod_cast hp
    have h' : a < 1 := by exact_mod_cast h1
    omega
  · obtain ⟨x, hx⟩ := positive_half_index a hp
    obtain ⟨y, hy⟩ := positive_half_index b hi
    obtain ⟨z, hz⟩ := positive_half_index c hj
    obtain ⟨t, ht⟩ := positive_half_index d hk
    refine ⟨x,y,z,t,hx,hy,hz,ht,?_⟩
    simp only [Quaternion.normSq_def', hx, hy, hz, ht] at hm
    have hq : (m : ℚ) = (x:ℚ)*x + x + ((y:ℚ)*y + y) + ((z:ℚ)*z + z) +
        ((t:ℚ)*t + t) + 1 := by linarith
    exact_mod_cast hq

-- For the corner (1,1,2,30), the two last half-index values sum to 29.
-- The only candidates after sieving modulo 3 have composite norms 815 or 871.
private theorem test_hurwitz (r s : ℕ) (h : r + s = 29)
    (h₁ : (r*r + r + 1).Prime) (h₂ : (s*s + s + 3).Prime) : False := by
  have finite : ∀ i : Fin 30, ¬ ((i.val*i.val + i.val + 1).Prime ∧
      ((29-i.val)*(29-i.val) + (29-i.val) + 3).Prime) := by decide +kernel
  apply finite ⟨r,by omega⟩
  change (r*r + r + 1).Prime ∧ ((29-r)*(29-r) + (29-r) + 3).Prime
  rw [show 29-r=s by omega]
  exact ⟨h₁,h₂⟩

theorem Conjectures.Cuts.Refute0f10a3f74597f4f2d222f2df : ¬ (by
  classical
  exact ∀ w : Quaternion ℤ,
    0 < w.re → 0 < w.imI → 0 < w.imJ → 0 < w.imK → 8 ≤ w.normSq →
    ∃ (p q : Quaternion ℚ) (m n : ℕ),
      0 < p.re ∧ 0 < p.imI ∧ 0 < p.imJ ∧ 0 < p.imK ∧
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
        (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
      p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
      ((w.re : ℚ) = p.re + q.re) ∧ ((w.imI : ℚ) = p.imI + q.imI) ∧
      ((w.imJ : ℚ) = p.imJ + q.imJ) ∧ ((w.imK : ℚ) = p.imK + q.imK)) := by
  intro hall
  obtain ⟨p,q,m,n,hp,hpi,hpj,hpk,hq,hqi,hqj,hqk,hL,hR,hm,hn,hmp,hnp,ha,hb,hc,hd⟩ :=
    hall ⟨1,1,2,30⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Quaternion.normSq_def'])
  norm_num at ha hb hc hd
  obtain ⟨a,b,c,r,ap,bp,cp,rp,me⟩ := shape_hurwitz p m hp (by linarith) hpi hpj hpk hL hm
  obtain ⟨d,e,f,s,aq,bq,cq,rq,ne⟩ := shape_hurwitz q n hq (by linarith) hqi hqj hqk hR hn
  rw [ap, aq] at ha
  rw [bp, bq] at hb
  rw [cp, cq] at hc
  rw [rp, rq] at hd
  have za : a+d=0 := by exact_mod_cast (show (a:ℚ)+d=0 by linarith only [ha])
  have zb : b+e=0 := by exact_mod_cast (show (b:ℚ)+e=0 by linarith only [hb])
  have zc : c+f=1 := by exact_mod_cast (show (c:ℚ)+f=1 by linarith only [hc])
  have zd : r+s=29 := by exact_mod_cast (show (r:ℚ)+s=29 by linarith only [hd])
  rw [show a=0 by omega, show b=0 by omega] at me
  rw [show d=0 by omega, show e=0 by omega] at ne
  rcases (show c=0 ∧ f=1 ∨ c=1 ∧ f=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply test_hurwitz r s zd
    · rwa [← (show m = r*r + r + 1 by omega)]
    · rwa [← (show n = s*s + s + 3 by omega)]
  · apply test_hurwitz s r (by omega)
    · rwa [← (show n = s*s + s + 1 by omega)]
    · rwa [← (show m = r*r + r + 3 by omega)]
