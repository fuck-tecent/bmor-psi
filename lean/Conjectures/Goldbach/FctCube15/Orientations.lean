import Conjectures.Goldbach.FctCube9.MordellComplete

namespace FctCube15

open FctCube9.Mordell

def ABCandidate (s t σ h u : ℤ) : Prop :=
  IsCoprime s t ∧ ¬(3:ℤ) ∣ s ∧ (σ=1 ∨ σ= -1) ∧
    ((h=1 ∧ s % 2 ≠ t % 2) ∨ (h=2 ∧ σ=1 ∧ s % 2=1 ∧ t % 2=1)) ∧
    1 < u.natAbs ∧ s^4 + 6*σ*s^2*t^2 - 3*t^4 = h^2*u^5

def CDCandidate (s t u : ℤ) : Prop :=
  IsCoprime s t ∧ s % 2 = 1 ∧ ¬(3:ℤ) ∣ s-t ∧ 1 < u.natAbs ∧
    (C s t = u^5 ∨ D s t = u^5)

private theorem prime3_cd {s t : ℤ} (hc : IsCoprime (C s t) (D s t)) :
    ¬(3:ℤ) ∣ s-t := by
  rintro ⟨k,hk⟩
  rw [show s=t+3*k by omega] at hc
  apply no_common hc Int.prime_three
  · unfold C
    exact ⟨(t+3*k)*(3*t^3+3*t^2*k+9*t*k^2+9*k^3),by ring⟩
  · unfold D
    exact ⟨-4*t*(3*t^2*k+9*t*k^2+9*k^3),by ring⟩

private theorem even_B {s t u : ℤ} (hs : s % 2 = 1) (ht : t % 2 = 1)
    (he : 2^2*u^5 = B s t) : False := by
  have H : ∀ a b : ZMod 16, a.val % 2=1 → b.val % 2=1 →
      -a^4+6*a^2*b^2+3*b^4=8 := by decide +kernel
  have hcast (a : ℤ) (ha : a % 2 = 1) : (a:ZMod 16).val % 2 = 1 := by
    have h : ((a:ZMod 16).val:ℤ)=a % 16 := by rw [ZMod.val_intCast]; omega
    omega
  unfold B at he
  have e := congrArg (fun a : ℤ => (a : ZMod 16)) he
  push_cast at e
  rw [H _ _ (hcast s hs) (hcast t ht)] at e
  exact (show ∀ c : ZMod 16, 2^2*c^5 ≠ 8 by decide +kernel) u e

theorem classify {a u x : ℤ} (hc : IsCoprime a u) (hx : x ≠ 0)
    (hu : 1 < u.natAbs) (he : a^3+u^15=x^2) :
    (∃ s t σ h y : ℤ, ABCandidate s t σ h y) ∨ (∃ s t : ℤ, CDCandidate s t u) := by
  have hc' : IsCoprime a (u^5) := hc.pow_right
  have he' : a^3+(u^5)^3=x^2 := by rw [← pow_mul]; exact he
  rcases parametrize hc' hx he' with ⟨s,t,h,hc0,hh,hab⟩|⟨s,t,hc0,ho,hcd⟩
  · left
    rcases hab with ⟨ha,hb⟩|⟨ha,hb⟩
    · have h3 := three_not_s hc' hh ha hb
      rcases hh with hh|⟨rfl,hs,ht⟩
      · refine ⟨s,t,-1,h,-u,hc0,h3,.inr rfl,.inl hh,by simpa using hu,?_⟩
        unfold B at hb
        linear_combination hb
      · exact False.elim (even_B hs ht hb)
    · refine ⟨s,t,1,h,u,hc0,three_not_s hc'.symm hh ha hb,.inl rfl,?_,hu,?_⟩
      · omega
      · unfold A at ha
        linear_combination -ha
  · right
    refine ⟨s,t,hc0,ho,?_,hu,?_⟩
    · apply prime3_cd
      rcases hcd with ⟨ha,hb⟩|⟨ha,hb⟩
      · rwa [← ha, ← hb]
      · rw [← ha, ← hb]
        exact hc'.symm
    · rcases hcd with ⟨_,hb⟩|⟨ha,_⟩
      · exact .inr hb.symm
      · exact .inl ha.symm

theorem signed {x y z : ℕ} (hx : 1 < x) (hz : 1 < z) (hc : y.Coprime z)
    (he : x^2+y^3=z^15 ∨ x^2+z^15=y^3 ∨ y^3+z^15=x^2) :
    (∃ s t σ h u : ℤ, ABCandidate s t σ h u) ∨ (∃ s t u : ℤ, CDCandidate s t u) := by
  have hn : (x : ℤ) ≠ 0 := by omega
  have hc' : IsCoprime (y:ℤ) (z:ℤ) := Int.isCoprime_iff_nat_coprime.mpr hc
  suffices ∃ a u : ℤ, IsCoprime a u ∧ 1 < u.natAbs ∧ a^3+u^15=(x:ℤ)^2 by
    obtain ⟨a,u,hc0,hu,eq⟩ := this
    rcases classify hc0 hn hu eq with h|⟨s,t,h⟩
    · exact .inl h
    · exact .inr ⟨s,t,u,h⟩
  rcases he with e|e|e
  · have h : (x:ℤ)^2+(y:ℤ)^3=(z:ℤ)^15 := by exact_mod_cast e
    exact ⟨-y,z,hc'.neg_left,hz,by linear_combination -h⟩
  · have h : (x:ℤ)^2+(z:ℤ)^15=(y:ℤ)^3 := by exact_mod_cast e
    exact ⟨y,-z,hc'.neg_right,by simpa using hz,by linear_combination -h⟩
  · exact ⟨y,z,hc',hz,by exact_mod_cast e⟩

end FctCube15
