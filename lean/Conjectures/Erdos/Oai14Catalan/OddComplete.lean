import Conjectures.Erdos.Oai14Catalan.Odd

namespace CatalanOdd

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem real_plus (global : Global Shape.Local) {w s t p : ℕ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (hwt : w.Coprime t) (hst : s.Coprime t) (hp : p.Prime) (h5 : 5 ≤ p)
    (eq : w^2=t^(2*p)+s^p ∨ t^(2*p)=w^2+s^p) : False := by
  obtain ⟨d⟩ := real_reduce hw hs ht hwt hst hp h5 eq
  have kp : 0 < d.k := by have := d.kk;omega
  have bn : (d.S:ℤ)-d.A ≠ 0 := by have := d.ne;omega
  have sm : ((d.S:ℤ)-d.A).natAbs < d.A := by
    have := d.pos
    have := d.sm
    omega
  obtain ⟨hi,al⟩ := CatalanFour.real_cut global hp h5 kp d.large bn d.cp sm d.co d.he
  exact CatalanFour.real_empty hp h5 hi (by have := d.large;omega : 0 < d.A) al d.sm d.kk
    d.rr d.up d.hs d.he

theorem gauss (global : Global Shape.Local) {w s t p : ℕ} (hw : 0 < w) (hs : 0 < s) (ht : 0 < t)
    (hwt : w.Coprime t) (hst : s.Coprime t) (hp : p.Prime) (h5 : 5 ≤ p)
    (eq : w^2+t^(2*p)=s^p) : False := by
  rw [mul_comm 2 p,pow_mul] at eq
  obtain ⟨d⟩ := gauss_reduce hw hs ht hwt hst hp h5 eq
  obtain ⟨hi,bound⟩ := CatalanFour.gauss_cut global hp h5 hw ht d.sc d.od hst.symm eq
  exact CatalanFour.gauss_empty hp h5 hi d.ap
    (bound d.a (by have := d.ns;omega)) (bound d.b (by have := d.ns;omega)) d.rr d.up d.hb d.he

end CatalanOdd
