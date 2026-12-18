import Conjectures.Goldbach.FctQuartic.HexScore
import Conjectures.Goldbach.FctQuartic.Finite

/- The square roots of the two linear factors of Y - X furnish
   two opposite ratios. The two signs share the same content. -/
noncomputable section
namespace Quartic.Hex
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {p : Nat.Primes} {a b x y : PadicAlgCl p.val} {m r u : ℝ} {n A J C : ℕ}

def Pair (p : Nat.Primes) (a b : PadicAlgCl p.val) (G : ℝ) : Prop :=
  ∃ f g, hex.Local p (7/2) (a/b) f ∧ hex.Local p (7/2) (-(a/b)) g ∧
    hex.padMin a b ≤ w p / 3 ∧ 2*G ≤ f+g+2*hex.padMin a b

lemma zero_pair {α β D : ℝ} (ha : VExact p.val (a^2) α) (hb : VExact p.val (b^2) β)
    (hj : JExact ((a/b)^2) (α-β) (α-β-D))
    (hd : 0 ≤ D) (hu : 0 ≤ u) (hc : min α β ≤ w p) (hc' : 0 ≤ min α β)
    (hp : D ≤ (α+β)/6 + u*w p) :
    Pair p a b (-(1+u)*w p - w3 p/2) := by
  have hh := hj.of_pow (two p)
  rw [Nat.cast_ofNat, sub_sub] at hh
  have va := ha.of_pow (by decide)
  have vb := hb.of_pow (by decide)
  rw [Nat.cast_ofNat] at va vb
  have hw := w_bounds p
  have hmin : hex.padMin a b = min α β / 3 := by
    rw [padMin,va.padVal,vb.padVal, min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [n]
  have hg : -(1+u)*w p - w3 p/2 - min α β / 3 ≤ min (-hex.vd p.val)
      (hex.vd p.val - hex.wild p.val - (D+w p) + |(α-β)/2|/hex.n) := by
    rw [show hex.vd p.val = w3 p/2 from rfl, show hex.wild p.val = w3 p from rfl,
      show (hex.n:ℝ) = 3 by norm_num [Shape.n]]
    have ht : (α+β)/6 ≤ min α β / 3 + |(α-β)/2|/3 := by
      rcases le_total α β with h|h
      · rw [min_eq_left h]; linarith [neg_le_abs ((α-β)/2)]
      · rw [min_eq_right h]; linarith [le_abs_self ((α-β)/2)]
    refine le_min ?_ ?_ <;> linarith [mul_nonneg hu hw.1]
  exact ⟨_,_,.inactive hh (by linarith) hg, .inactive hh.neg (by linarith) hg,
    by linarith, by linarith⟩

lemma atC (hm : 5 ≤ m) (hm' : 1 ≤ m/6 + u*w p) (hc : JExact (y^2-x^2) m (m-1))
    (hx : JExact x 0 (0-1)) (ha : a^2=y+x) (hb : b^2=y-x) (hu : 0 ≤ u) :
    Pair p a b (-(1+u)*w p - w3 p/2) := by
  have hw := w_bounds p
  have hh := mul_nonneg hu hw.1
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
    (by linarith) with ⟨h1,h2⟩ | ⟨h2,h1⟩ <;>
    rw [← ha] at h2 <;> rw [← hb] at h1 <;>
    apply zero_pair h2.val h1.val (by rw [div_pow]; exact h2.div_loss h1)
      (by norm_num) hu _ (le_min (by linarith) (by linarith)) (by linarith)
  · exact min_le_left ..
  · exact min_le_right ..

structure Data (u : ℝ) (A J C : ℕ) : Prop where
  sum : PrimitiveSum A J C
  cost : 1/6 ≤ u
  orderA : ∀ p : Nat.Primes, p.val ∣ A →
    7 ≤ A.factorization p.val ∨ A.factorization p.val = 5 ∧ p.val = 2
  orderC : ∀ p : Nat.Primes, p.val ∣ C →
    7 ≤ C.factorization p.val ∨ C.factorization p.val = 5 ∧ p.val = 2
  orderJ : ∀ p : Nat.Primes, p.val ∣ J → 2 ≤ J.factorization p.val ∨ (p.val = 2 ∧ 1/2 ≤ u)

variable {X Y : ℤ}

lemma localPair (h : Data u A J C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Pair p a b (0.20865*(A.factorization p.val:ℝ) - (1+u)*w p - w3 p/2) := by
  have hw := w_bounds p
  have hu6 := h.cost
  have hu : 0 ≤ u := by linarith
  have hw' := mul_nonneg hu hw.1
  have ha' := weak (p:=p) hX h.sum.a_pos hx (u:=0) (by
    intro hd; have := h.orderA p hd;left;omega) (le_refl _)
  rw [zero_mul, sub_zero] at ha'
  have hj := weak (p:=p) hY h.sum.b_pos hy (h.orderJ p) hu
  have hc := int_exact p (X := Y-X) (by omega) h.sum.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have za : ¬p.val ∣ A := by
      intro d
      exact p.property.not_dvd_one (h.sum.ac.gcd_eq_one ▸ Nat.dvd_gcd d pc)
    have he := int_exact p hX h.sum.a_pos
    rw [← hx] at he
    rw [Nat.factorization_eq_zero_of_not_dvd za, Nat.cast_zero] at he ⊢
    rw [mul_zero, zero_sub, ← neg_mul]
    have hor := h.orderC p pc
    have h1 : (5:ℝ) ≤ C.factorization p.val := by exact_mod_cast (by omega : 5 ≤ C.factorization p.val)
    apply atC h1 _ hc _ ha hb hu
    · rcases hor with h7|⟨h5,hp⟩
      · linarith [show (7:ℝ) ≤ C.factorization p.val by exact_mod_cast h7]
      rw [h5,show w p = 1 by simp [w,hp]]
      push_cast;linarith
    exact (ha'.exact (by simpa using he.val.of_pow (by decide))).mono (by linarith)
  rw [Nat.factorization_eq_zero_of_not_dvd pc,Nat.cast_zero,sq_sub_sq] at hc
  obtain ⟨va,vb⟩ := unit_factors hc.val (hj.val.add ha'.val) (hj.val.sub ha'.val)
  by_cases pa : p.val ∣ A
  · have zj : ¬p.val ∣ J := by
      intro d
      exact p.property.not_dvd_one (h.sum.ab.gcd_eq_one ▸ Nat.dvd_gcd pa d)
    have hn := weak (p:=p) hY h.sum.b_pos hy (u:=0) (by
      exact fun hd => (zj hd).elim) (le_refl _)
    rw [zero_mul,sub_zero] at hn
    have hor := h.orderA p pa
    have hm : (5:ℝ) ≤ A.factorization p.val := by exact_mod_cast (by omega : 5 ≤ A.factorization p.val)
    have hin : DegreeSix.Input p x (A.factorization p.val) := by
      have ht := int_exact p hX h.sum.a_pos
      rw [← hx] at ht
      refine ⟨by positivity, ?_⟩
      rw [max_eq_right (by linarith)]
      simpa using ht.of_pow (two p)
    have near := hin.two_div ((hn.sub ha').exact vb)
    have eq : 2*x/(y-x)=(a/b)^2-1 := by
      rw [div_pow,ha,hb]
      field_simp [vb.ne]
      ring
    rw [eq] at near
    obtain ⟨f,g,hf,hg,hfg⟩ := both hm (by exact_mod_cast hor)
      (near.mono le_rfl (le_max_right ..))
    simp only [← ha,← hb] at va vb
    have hm0 : hex.padMin a b = 0 := by
      rw [padMin,(va.of_pow (by decide)).padVal,(vb.of_pow (by decide)).padVal]
      simp
    exact ⟨_,_,hf,hg,by linarith,by linarith [mul_le_mul_of_nonneg_right hu6 hw.1]⟩
  rw [Nat.factorization_eq_zero_of_not_dvd pa,Nat.cast_zero,mul_zero,zero_sub,← neg_mul]
  have jet := ratio ha' hj hu va vb
  simp only [← ha,← hb] at va vb jet
  exact zero_pair va vb (by rw [div_pow]; exact jet) (by linarith) hu
    (by simpa using hw.1) (by simp) (by linarith)

end Quartic.Hex
