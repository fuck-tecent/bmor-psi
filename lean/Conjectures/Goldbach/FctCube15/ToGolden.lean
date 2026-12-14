import Conjectures.Goldbach.FctCube15.GoldenRing
import Conjectures.Goldbach.FctCube15.Norm

namespace FctCube15.Golden

private theorem table4 (x : Rn 4) :
    (-1)*x^2 ≠ 1 ∧ red 4 phi*x^2 ≠ 1 ∧ -(red 4 phi)*x^2 ≠ 1 := by
  obtain ⟨a,b⟩ := x
  exact (by decide +kernel :
    ∀ a b : ZMod 4, let x := (⟨a,b⟩:Rn 4)
      (-1)*x^2 ≠ 1 ∧ red 4 phi*x^2 ≠ 1 ∧ -(red 4 phi)*x^2 ≠ 1) a b

private theorem sq_from_norm {x y z k : R} (hcop : IsCoprime (x*y) k)
    (hd : y-x ∣ k^2) (hn : x*y=z^2) (hr : red 4 x=1) : IsSquare x := by
  let _ := domain
  let _ := principal
  have hxy : IsCoprime x y := by
    have hh : IsCoprime x (y-x) := hcop.of_mul_left_left.pow_right.of_isCoprime_of_dvd_right hd
    exact IsCoprime.of_add_mul_left_right (z:= -1) (by simpa [sub_eq_add_neg] using hh)
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hxy hn
  obtain ⟨q,b,hq,hb⟩ := unit_class u.isUnit
  have hx : x=q*(d*b)^2 := by rw [← hu,hb]; ring
  rw [hx,map_mul,map_pow] at hr
  have ht := table4 (red 4 (d*b))
  rcases hq with rfl|rfl|rfl|rfl
  · rw [hx,one_mul]
    exact IsSquare.sq _
  · rw [map_neg,map_one] at hr
    exact False.elim (ht.1 hr)
  · exact False.elim (ht.2.1 hr)
  · rw [map_neg] at hr
    exact False.elim (ht.2.2 hr)

private theorem mod4 {c d : ℤ} (ho : c % 2 = 1) (he : d % 2 = 0) (k : R) :
    red 4 ((c:R)^2+k*(d:R)^2) = 1 := by
  have hc : c^2 % 4 = 1 := FctCube9.Quad.odd_sq_mod4 c ho
  have hd : (4:ℤ) ∣ d^2 := pow_dvd_pow_of_dvd (by omega : (2:ℤ) ∣ d) 2
  obtain ⟨m,hm⟩ := (show (4:ℤ) ∣ c^2-1 by omega)
  obtain ⟨n,hn⟩ := hd
  have hm' : (c:R)^2=4*(m:R)+1 := by exact_mod_cast (show c^2=4*m+1 by omega)
  have hn' : (d:R)^2=4*(n:R) := by exact_mod_cast hn
  rw [hm',hn',map_add,map_add,map_one,map_mul,map_mul,map_mul,map_ofNat,
    show (4:Rn 4)=0 by decide]
  ring

theorem to_Golden {a c d m : ℤ} (hc : IsCoprime c d) (ho : c % 2 = 1) (he : d % 2 = 0)
    (h3 : ¬(3:ℤ) ∣ c) (h5 : ¬(5:ℤ) ∣ c) (ha : a^2=G c d) (hm : m^2=c^4-45*d^4) :
    P ((c : R)^2) (d : R) := by
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have h30 : IsCoprime c 30 :=
    (Int.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬(2:ℤ) ∣ c)).symm.mul_right
      ((Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right (hp.coprime_iff_not_dvd.mpr h5).symm)
  have hcp : IsCoprime (c^4) (30*d) := (h30.mul_right hc).pow_left
  have hcm : IsCoprime (m^2) (30*d) := by
    obtain ⟨u,hu⟩ := (show (2:ℤ) ∣ d by omega)
    rw [hm,show c^4-45*d^4=c^4+30*d*(-3*u*d^2) by rw [hu]; ring]
    exact hcp.add_mul_left_left _
  have hca : IsCoprime (a^2) (30*d) := by
    obtain ⟨u,hu⟩ := (show (2:ℤ) ∣ d by omega)
    rw [ha,show G c d=c^4+30*d*(c^2*d+3*u*d^2) by unfold G; rw [hu]; ring]
    exact hcp.add_mul_left_left _
  have hd : delta^2=5 := by decide
  have hs : IsSquare ((c:R)^2 + A*(d:R)^2) := by
    have hn : ((c:R)^2 + A*(d:R)^2)*((c:R)^2-A*(d:R)^2)=(m:R)^2 := by
      have hm' : (m:R)^2=(c:R)^4-45*(d:R)^4 := by exact_mod_cast hm
      unfold A
      linear_combination -hm'-9*(d:R)^4*hd
    apply sq_from_norm (k:=30*(d:R)) _ _ hn (mod4 ho he A)
    · rw [hn]
      simpa using hcm.map (Int.castRingHom R)
    · refine ⟨-30*delta,?_⟩
      unfold A
      linear_combination -180*(d:R)^2*hd
  have ht : IsSquare ((c:R)^2 + B*(d:R)^2) := by
    have hn : ((c:R)^2+B*(d:R)^2)*((c:R)^2+(15+6*delta)*(d:R)^2)=(a:R)^2 := by
      unfold G at ha
      have ha' : (a:R)^2=(c:R)^4+30*(c:R)^2*(d:R)^2+45*(d:R)^4 := by exact_mod_cast ha
      unfold B
      linear_combination -ha'-36*(d:R)^4*hd
    apply sq_from_norm (k:=30*(d:R)) _ _ hn (mod4 ho he B)
    · rw [hn]
      simpa using hca.map (Int.castRingHom R)
    · refine ⟨15*delta,?_⟩
      unfold B
      linear_combination -180*(d:R)^2*hd
  exact ((IsSquare.sq (c:R)).mul hs).mul ht

end FctCube15.Golden
