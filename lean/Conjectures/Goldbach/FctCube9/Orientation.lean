import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Basic

namespace FctCube9

def Orient (a b c : ℕ) : Prop :=
  a^2+b^3=c^9 ∨ a^2+c^9=b^3 ∨ b^3+c^9=a^2


 
def SignedCore : Prop :=
  ∀ x y z : ℤ,
    1 < x.natAbs → 1 < y.natAbs → 1 < z.natAbs →
    x.natAbs.Coprime y.natAbs →
    x.natAbs.Coprime z.natAbs →
    y.natAbs.Coprime z.natAbs →
    x^3+y^9=z^2 →
    x.natAbs=7 ∧ y.natAbs=2 ∧ z.natAbs=13

theorem orient_to_signed (a b c : ℕ) (h : Orient a b c) :
    ∃ x y z : ℤ, x.natAbs=b ∧ y.natAbs=c ∧ z.natAbs=a ∧ x^3+y^9=z^2 := by
  rcases h with h|h|h
  · have H : (a:ℤ)^2+(b:ℤ)^3=(c:ℤ)^9 := by exact_mod_cast h
    refine ⟨-(b:ℤ),(c:ℤ),(a:ℤ),by simp,by simp,by simp,?_⟩
    have hn : (-(b:ℤ))^3= -(b:ℤ)^3 := by ring
    rw [hn]
    omega
  · have H : (a:ℤ)^2+(c:ℤ)^9=(b:ℤ)^3 := by exact_mod_cast h
    refine ⟨(b:ℤ),-(c:ℤ),(a:ℤ),by simp,by simp,by simp,?_⟩
    have hn : (-(c:ℤ))^9= -(c:ℤ)^9 := by ring
    rw [hn]
    omega
  · exact ⟨(b:ℤ),(c:ℤ),(a:ℤ),by simp,by simp,by simp,by exact_mod_cast h⟩

theorem natural_classification (hc : SignedCore) (a b c : ℕ)
    (ha : 1<a) (hb : 1<b) (hz : 1<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (h : Orient a b c) : a=13 ∧ b=7 ∧ c=2 := by
  obtain ⟨x,y,z,hx,hy,hs,he⟩ := orient_to_signed a b c h
  have hout := hc x y z (hx ▸ hb) (hy ▸ hz) (hs ▸ ha)
    (by simpa [hx,hy] using hbc)
    (by simpa [hx,hs] using hab.symm)
    (by simpa [hy,hs] using hac.symm) he
  exact ⟨hs.symm.trans hout.2.2,hx.symm.trans hout.1,hy.symm.trans hout.2.1⟩

theorem unique_candidate : Orient 13 7 2 ∧ Nat.Coprime 13 7 ∧ Nat.Coprime 13 2 ∧ Nat.Coprime 7 2 := by
  unfold Orient
  decide +kernel

theorem sharp_bound_conditional (hc : SignedCore) (a b c : ℕ)
    (ha : 1<a) (hb : 1<b) (hz : 1<c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (h : Orient a b c) : max (a^2) (max (b^3) (c^9)) = 512 := by
  obtain ⟨rfl,rfl,rfl⟩ := natural_classification hc a b c ha hb hz hab hac hbc h
  decide +kernel

end FctCube9




