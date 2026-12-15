import Conjectures.Goldbach.Anon16Fermat7p5.Part11Map
import Conjectures.Goldbach.Anon16Fermat7p5.Part11Nonsquare
import Conjectures.Goldbach.Anon16Fermat7p5.Part11Square
import Conjectures.Goldbach.Anon16Fermat7p5.Part11Disc

namespace Fermat75

open Polynomial in
private theorem ramified_rep {u v : K} (h : OnD4 u v) : Represents d4 (X - C u) := by
  refine ⟨monic_X_sub_C _,by rw [natDegree_X_sub_C]; decide,?_,C v,?_⟩
  · apply IsCoprime.symm
    apply Descent.d4_irreducible.coprime_iff_not_dvd.mpr
    intro hd
    have he := natDegree_le_of_dvd hd (X_sub_C_ne_zero u)
    rw [Descent.quintic (Or.inr (Or.inr rfl)),natDegree_X_sub_C] at he
    omega
  · rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,eval_C,(eval_d4 ..).mp h,sub_self]

/-- Arithmetic reduction to the two curves C3 and D4. -/
theorem reduce (hp : PowerExtraction) (hu : UnitCoverage)
    (hC : ∀ X Y : K, OnC X Y → Disc Y → Y = 0 ∨ Y = 2*t+3 ∨ Y = -(2*t+3))
    (hD : TwoClasses d4)
    (h4 : ∀ X Y : K, OnD4 X Y → Jet Y → False)
    (x y z : ℤ) (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (he : x^7+y^7 = z^5) : False := by
  have hxy : x*y ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hs : x+y ≠ 0 := left_ne_zero_of_mul
    (show (x+y)*H x y ≠ 0 by rw [factor, he]; exact pow_ne_zero _ hz)
  obtain ⟨hc, hr⟩ := split hg he
  rcases hr with ⟨h7,a,b,ha,hb⟩ | ⟨h7,a,b,ha,hb⟩
  · have hs7 : ¬ (7 : ℤ) ∣ x+y := by
      intro hd
      apply h7
      apply prime_seven.dvd_of_dvd_pow (n := 5)
      rw [← he, ← factor]
      exact dvd_mul_of_dvd_left hd _
    have hb7 : ¬ (7 : ℤ) ∣ b := by
      intro hd
      apply sevenH hs7
      rw [hb]
      exact dvd_pow hd (by decide)
    obtain ⟨i,j,huv⟩ := expand (d := 1) (b := b) hp hu (Or.inl rfl) hc (by simpa) hb7
    obtain ⟨g,hg₁⟩ := huv.norm t cubic
    obtain ⟨h,hg₂⟩ := huv.norm t₂ cubic₂
    rcases huv.restrict (a := a) (Or.inl rfl) hc (by simpa) with ⟨hi,hj⟩ | ⟨_,hi,hj⟩
    · simp [hi,hj,U] at hg₁ hg₂
      obtain ⟨X,Y,on,hd,h0,hp',hm⟩ := toC hxy hs7 ha hg₁ hg₂
      exact (hC X Y on hd).elim h0 (fun hsign => hsign.elim hp' hm)
    · obtain ⟨k,hg₃⟩ := huv.norm t₃ cubic₃
      simp [hi,hj] at hg₁ hg₂ hg₃
      obtain ⟨X,Y,on,hj'⟩ := toD4 hs7 hg₁ hg₂ hg₃
      exact h4 X Y on hj'
  · have hb7 := seven_free hc (seven_dvd_sum he h7) hb
    obtain ⟨i,j,huv⟩ := expand (d := 7) hp hu (Or.inr rfl) hc hb hb7
    rcases huv.restrict (a := a) (Or.inr rfl) hc ha with ⟨hi,hj⟩ | ⟨hbad,_⟩
    · have hex : Expansion x y 7 0 0 := by
        rwa [show i = 0 from Fin.ext hi,show j = 0 from Fin.ext hj] at huv
      have hH : H x y ≠ 0 := right_ne_zero_of_mul
        (show (x+y)*H x y ≠ 0 by rw [factor, he]; exact pow_ne_zero _ hz)
      obtain ⟨u,v,on,eq,hd⟩ := ramifiedD4 hs hH hex
      have hrep : Represents d4 (Polynomial.X - Polynomial.C u) := ramified_rep on
      have hclass := ((hD _ _ hrep DescentD4.generator_represents).resolve_left
        (nontrivial71 hc (sum71 hex ha) on eq)).resolve_left DescentD4.generator_nontrivial
      exact disc13_exclude on (square13 hc on eq hclass) hd
        (relationOfTwo (Or.inr (Or.inr rfl)) hD _ _)
    · contradiction

end Fermat75
