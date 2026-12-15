import Conjectures.Goldbach.Anon16Fermat7p11.Part4Primes
import Conjectures.Goldbach.Anon16Fermat7p11.Part3Extraction
import Conjectures.Goldbach.Anon16Fermat7p11.Part4Coverage
import Conjectures.Goldbach.Anon16Fermat7p11.Part5ZCertificate
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QWitness
import Conjectures.Goldbach.Anon16Fermat7p11.Part8LocalD0
import Conjectures.Goldbach.Anon16Fermat7p11.Part9MReduction

namespace F711

/-- Each possible counterexample forces a specific failure of one of
the three group bounds, with both nodal congruences retained. -/
theorem obstruction (x y z : ℤ)
    (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (he : x^7+y^7 = z^11) :
    (¬ (7:ℤ) ∣ z ∧ (285671:ℤ) ∣ x*y ∧ ∃ X Y, OnC X Y ∧ Disc Y ∧
      ¬ Dependent (abel c3 X Y) (abel c3 1 (2*t+3))) ∨
    ((7:ℤ) ∣ z ∧ (285671:ℤ)^11 ∣ x+y ∧ ∃ X Y, OnD X Y ∧ ¬ Torsion (abel d0 X Y)) ∨
    (¬ (7:ℤ) ∣ z ∧ (285671:ℤ)^11 ∣ x+y ∧ ∃ X Y, OnD4 X Y ∧ Jet Y ∧
      ∀ a b : ℤ, a • abel d4 X Y + b • baseD4 = 0 → (7:ℤ) ∣ a ∧ (7:ℤ) ∣ b) := by
  have hxy : x*y ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hs : x+y ≠ 0 := left_ne_zero_of_mul
    (show (x+y)*H x y ≠ 0 by rw [factor, he]; exact pow_ne_zero _ hz)
  obtain ⟨hc, hr⟩ := split hg he
  rcases hr with ⟨h7,a,b,ha,hb⟩ | ⟨h7,a,b,ha,hb⟩
  · have hs7 : ¬ (7 : ℤ) ∣ x+y := by
      intro hd
      apply h7
      apply prime_seven.dvd_of_dvd_pow (n := 11)
      rw [← he, ← factor]
      exact dvd_mul_of_dvd_left hd _
    have hb7 : ¬ (7 : ℤ) ∣ b := by
      intro hd
      apply sevenH hs7
      rw [hb]
      exact dvd_pow hd (by decide)
    obtain ⟨i,j,huv⟩ := expand (d := 1) (b := b) extraction coverage (Or.inl rfl) hc (by simpa) hb7
    obtain ⟨g,hg₁⟩ := huv.norm t cubic
    obtain ⟨h,hg₂⟩ := huv.norm t₂ cubic₂
    rcases huv.restrict (a := a) (Or.inl rfl) hc (by simpa) with ⟨hi,hj⟩ | ⟨_,hi,hj⟩
    · simp [hi,hj,U] at hg₁ hg₂
      obtain ⟨X,Y,on,hd,h0,hp',hm⟩ := toC hxy hs7 ha hg₁ hg₂
      have hdv := Primes.both huv hc (Or.inl ⟨rfl,hi,hj⟩)
      rw [ite_eq_left ⟨rfl,hi⟩] at hdv
      refine Or.inl ⟨h7,hdv,X,Y,on,hd,?_⟩
      intro dep
      exact (strassmannC hd (colemanC on hd dep)).elim h0 (fun hsign => hsign.elim hp' hm)
    · obtain ⟨k,hg₃⟩ := huv.norm t₃ cubic₃
      simp [hi,hj] at hg₁ hg₂ hg₃
      obtain ⟨X,Y,on,hj'⟩ := toD4 hs7 hg₁ hg₂ hg₃
      have hdv := Primes.both huv hc (Or.inr (Or.inr ⟨rfl,hi,hj⟩))
      rw [ite_eq_right (by omega : ¬ ((1:ℕ)=1 ∧ i.val=0))] at hdv
      have hdvd := Primes.power (d := 1) (a := a) (Or.inl rfl) (by simpa using ha) hdv
      exact Or.inr (Or.inr ⟨h7,hdvd,X,Y,on,hj',fun _ _ => jetIndependent on hj'⟩)
  · have hb7 := seven_free hc (seven_dvd_sum he h7) hb
    obtain ⟨i,j,huv⟩ := expand (d := 7) extraction coverage (Or.inr rfl) hc hb hb7
    obtain ⟨g,hg₁⟩ := huv.norm t cubic
    rcases huv.restrict (a := a) (Or.inr rfl) hc ha with ⟨hi,hj⟩ | ⟨hbad,_⟩
    · simp [hi,hj,U] at hg₁
      have hdv := Primes.both huv hc (Or.inr (Or.inl ⟨rfl,hi,hj⟩))
      rw [ite_eq_right (by omega : ¬ ((7:ℕ)=1 ∧ i.val=0))] at hdv
      exact Or.inr (Or.inl ⟨h7,Primes.power (d := 7) (Or.inr rfl) ha hdv,_,_,
        toD_point hs ha hg₁, Infinity.ramified_infinite hc hs (seven_dvd_sum he h7) ha hg₁⟩)
    · contradiction

theorem from_ranks
    (hc : ∀ P Q : Jac c3, Dependent P Q)
    (hd : ∀ P : Jac d0, Torsion P)
    (hj : ∀ P Q : Jac d4, ∃ a b : ℤ, (¬ (7:ℤ) ∣ a ∨ ¬ (7:ℤ) ∣ b) ∧ a • P + b • Q = 0) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^11 := by
  intro x y z hg hn he
  rcases obstruction x y z hg hn he with
    ⟨_,_,X,Y,_,_,h⟩|⟨_,_,X,Y,_,h⟩|⟨_,_,X,Y,_,_,h⟩
  · exact h (hc _ _)
  · exact h (hd _)
  · obtain ⟨a,b,h',hab⟩ := hj (abel d4 X Y) baseD4
    obtain ⟨ha,hb⟩ := h a b hab
    exact h'.elim (fun e => e ha) (fun e => e hb)

theorem from_descent
    (fgC : Module.Finite ℤ (Jac c3)) (hc : Nat.card Descent.imageC ≤ 2)
    {B : Type} [CommGroup B] (cd : D0.Certificate B) (gd : D0.Growth d0)
    {T : Type} [CommGroup T] (cj : D4.Certificate T) (gj : D4.Growth)
    {A : Type} [AddCommGroup A] (r : D4.Reduction A) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^7 + y^7 ≠ z^11 :=
  from_ranks (Descent.rankC_of_small fgC hc) (D0.rankD0_of_certificate cd gd)
    (D4.rankD4_of_growth cj gj r)

end F711
