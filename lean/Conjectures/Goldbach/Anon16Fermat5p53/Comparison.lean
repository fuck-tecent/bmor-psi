import Conjectures.Goldbach.Anon16Fermat5p53.Direction

namespace F553Half.COverlap
open Polynomial CLocalTwo F553Profile Fermat553.C53
open Fermat553.UnitCert (mask)
open LocalTwo (B down)
noncomputable section
local instance : CharZero B := baseZero
variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]
variable {ι : B →+* D} {b x y : D} {t : K}
variable {p q : B[X]} {k i j n : ℕ} {J : Ideal Integral} {H G u : Integral}

structure Place (ι : B →+* D) (b : D) (t : K) : Prop where
  dy : Dyadic ι down b
  inj : Function.Injective (algebraMap D K)
  root : (algebraMap D K b)^2*t = -5
  localUnit : ∀ d : D, ¬ b ∣ d → IsUnit d

def Points (ι : B →+* D) (b : D) (p : B[X]) (H : Integral) (k : ℕ) (x : D) :=
  Dir b k (ι H.norm.leadingCoeff * weighted ι b p.natDegree p)
    (weighted ι b p.natDegree H.norm) x

variable (a : Place ι b t)
include a

theorem Place.mul (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j) :
    weighted ι b (i+j) (p*q) = weighted ι b i p * weighted ι b j q := by
  apply a.inj
  rw [weighted_eval _ _ _ a.root (natDegree_mul_le.trans (Nat.add_le_add hp hq)),
    map_mul,weighted_eval _ _ _ a.root hp,weighted_eval _ _ _ a.root hq,
    eval₂_mul,Nat.mul_add,pow_add]
  ring

theorem Place.const (c : B) (hp : p.natDegree ≤ i) :
    weighted ι b i (C c*p) = ι c * weighted ι b i p := by
  apply a.inj
  have hd : (C c*p).natDegree ≤ i :=
    natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact hp)
  rw [weighted_eval _ _ _ a.root hd,map_mul,weighted_eval _ _ _ a.root hp,
    eval₂_mul,eval₂_C,RingHom.comp_apply]
  ring

theorem Place.power (hp : p.natDegree ≤ i) (m : ℕ) :
    weighted ι b (m*i) (p^m) = (weighted ι b i p)^m := by
  apply a.inj
  have hd : (p^m).natDegree ≤ m*i := by rw [natDegree_pow];exact Nat.mul_le_mul_left _ hp
  rw [weighted_eval _ _ _ a.root hd,map_pow,weighted_eval _ _ _ a.root hp,
    eval₂_pow,mul_pow,←pow_mul,show 2*(m*i)=2*i*m by ring]

theorem Place.line (c : B) : weighted ι b 1 (X-C c) = -5-b^2*ι c := by
  apply a.inj
  rw [weighted_eval _ _ _ a.root (natDegree_X_sub_C c).le,eval₂_sub,eval₂_X,eval₂_C,
    RingHom.comp_apply,map_sub,map_neg,map_ofNat,map_mul,map_pow,Nat.mul_one,←a.root]
  ring

theorem Place.start (hs : Shape p H k i) (hi : i ≠ 26) :
    Points ι b p H k (mask b false) := by
  obtain ⟨v,hv,rfl,rfl⟩ := hs.resolve_left hi
  have hnorm : (affine (X-C 5)).norm = (X-C 5)*(X-C 5) := by
    rw [QuadraticAlgebra.norm_def]
    change (X-C 5)*(X-C 5)+(-1490116119384765625)*(X-C 5)*0-(X^53+5^52)*0*0 = (_:B[X])
    ring
  have hh : down v=1 := (by decide : ∀ w : GoodTwo.K, w ≠ 0 → w=1) _ hv
  have hu := a.dy.zero (v-1) (by rw [map_sub,hh,map_one,sub_self])
  rw [map_sub,map_one] at hu
  unfold Points
  rw [hnorm,((monic_X_sub_C _).mul (monic_X_sub_C _)).leadingCoeff,map_one,one_mul,
    natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_sub_C,natDegree_X_sub_C,
    a.mul (natDegree_X_sub_C _).le (natDegree_X_sub_C _).le,
    a.mul (natDegree_X_sub_C _).le (natDegree_X_sub_C _).le,
    a.line,a.line,map_add,map_mul,map_pow,map_ofNat,map_ofNat,mul_comm]
  exact (dir_start a.dy.two hu).scale _

set_option maxHeartbeats 800000 in
theorem Place.scale (s : Signal J p H k i) (h : Points ι b p H k x)
    (hu : IsUnit u.norm.leadingCoeff) (he : u.norm*p=C u.norm.leadingCoeff*q) (hp : p.Monic) :
    Points ι b q (u*H) k x := by
  have hne := leadingCoeff_ne_zero.mp hu.ne_zero
  have hd : u.norm.natDegree+p.natDegree=q.natDegree := by
    rw [←natDegree_mul hne hp.ne_zero,he,natDegree_C_mul hu.ne_zero]
  have hq := a.mul (p:=u.norm) (q:=p) le_rfl le_rfl
  rw [hd,he,a.const _ le_rfl] at hq
  unfold Points at *
  have ha := h.scale (weighted ι b u.norm.natDegree u.norm)
  rw [map_mul QuadraticAlgebra.norm,leadingCoeff_mul,map_mul,
    show weighted ι b q.natDegree (u.norm*H.norm) =
      weighted ι b u.norm.natDegree u.norm * weighted ι b p.natDegree H.norm
      from by rw [←hd]; exact a.mul le_rfl s.degree.le]
  rw [mul_left_comm,←hq] at ha
  rw [mul_comm (ι u.norm.leadingCoeff),mul_assoc]
  exact ha

theorem Place.odd (s : Signal J p H k i) (h : Points ι b p H k x) :
    Points ι b (p^exponent) (H^exponent) k x := by
  unfold Points at *
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,
      a.power le_rfl,a.power s.degree.le,←mul_pow]
  exact h.odd a.dy.two s.depth exponent_odd

theorem Place.rise (s : Signal J p H 1 i)
    (h : ι H.norm.leadingCoeff * weighted ι b p.natDegree p =
         weighted ι b p.natDegree H.norm * (1+2*x)) (n : ℕ) :
    Points ι b (p^(2^n)) (H^(2^n)) (n+1) (if n=0 then x else x+x^2) := by
  unfold Points
  rw [map_pow QuadraticAlgebra.norm,leadingCoeff_pow,map_pow,natDegree_pow,
      a.power le_rfl,a.power s.degree.le,←mul_pow]
  exact dir_rise h a.dy.two n

end
end F553Half.COverlap
