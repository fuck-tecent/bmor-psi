import Conjectures.Goldbach.Anon16Fermat7p11.Part1Arithmetic

noncomputable section
namespace F711

private def integralForm (w : K) : Prop :=
  ∃ a b c : ℤ, w = (a : K) + (b : K)*t + (c : K)*t^2

private theorem integralForm_mul {w z : K} (hw : integralForm w) (hz : integralForm z) :
    integralForm (w*z) := by
  obtain ⟨a,b,c,rfl⟩ := hw
  obtain ⟨d,e,f,rfl⟩ := hz
  refine ⟨a*d + (b*f + c*e) - c*f, a*e+b*d+2*(b*f+c*e)-c*f,
    a*f+b*e+c*d-(b*f+c*e)+3*c*f, ?_⟩
  push_cast
  linear_combination ((b:K)*f+c*e+c*f*(t-1))*cubic

private theorem numerator_form (x y : ℤ) :
    Q t₂ x y + 2*(t+1)*((x:K)+y)^2 =
      (2-t)*((t^2+3*t+2)*((x:K)+y)^2 - (t+2)*x*y) := by
  unfold Q t₂
  linear_combination ((x:K)+y)^2*cubic

private theorem discC {x y : ℤ} {Y : K} (hs : ¬ (7 : ℤ) ∣ x+y)
    (hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2) : Disc Y := by
  have hn : integralForm ((t^2+3*t+2)*((x:K)+y)^2 - (t+2)*x*y) := by
    refine ⟨2*(x+y)^2-2*x*y, 3*(x+y)^2-x*y, (x+y)^2, ?_⟩
    push_cast
    ring
  have h1 : integralForm (Q t x y) := by
    refine ⟨x^2+y^2, x*y, 0, ?_⟩
    unfold Q
    push_cast
    ring
  have h3 : integralForm (Q t₃ x y) := by
    refine ⟨x^2+x*y+y^2, -(x*y), -(x*y), ?_⟩
    unfold Q t₃
    push_cast
    ring
  obtain ⟨u,v,r,he⟩ := integralForm_mul hn (integralForm_mul h1 h3)
  refine ⟨H x y, sevenH hs, u, v, r, ?_⟩
  rw [← prodQ, ← he, ← mul_assoc (2-t), ← numerator_form, ← hY]
  ring

private theorem not_signC {x y : ℤ} {Y : K} (hxy : x*y ≠ 0)
    (hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2) :
    Y ≠ 2*t+3 ∧ Y ≠ -(2*t+3) := by
  unfold Q t₂ at hY
  constructor
  · intro he
    rw [he] at hY
    have hz : ((-3*x*y : ℤ) : K) + ((-2*x*y : ℤ) : K)*t + ((0 : ℤ) : K)*t^2 = 0 := by
      push_cast
      linear_combination hY/2 - (x:K)*y*cubic
    have h := (linInd _ _ _ hz).1
    rw [mul_assoc] at h
    exact (mul_ne_zero (by decide : (-3 : ℤ) ≠ 0) hxy) h
  · intro he
    rw [he] at hY
    have hz : ((3*(x+y)^2-7*x*y : ℤ) : K) + ((2*(x+y)^2-2*x*y : ℤ) : K)*t +
        ((x*y : ℤ) : K)*t^2 = 0 := by
      push_cast
      linear_combination -hY/2 - (x:K)*y*cubic
    exact hxy (linInd _ _ _ hz).2.2

theorem toC {x y a : ℤ} {g h : K} (hxy : x*y ≠ 0) (hs : ¬ (7 : ℤ) ∣ x+y)
    (ha : x+y=a^11) (hg : Q t x y = g^11) (hh : Q t₂ x y = h^11) :
    ∃ X Y : K, OnC X Y ∧ Disc Y ∧ Y ≠ 0 ∧ Y ≠ 2*t+3 ∧ Y ≠ -(2*t+3) := by
  have hH : H x y ≠ 0 := fun h0 => sevenH hs (h0 ▸ dvd_zero _)
  have hq : Q t₂ x y ≠ 0 := by
    intro h0
    have he := prodQ x y
    rw [h0, mul_zero, zero_mul] at he
    exact hH (by exact_mod_cast he.symm)
  let X := (a:K)^2 * g / h^2
  let Y := 1 + 2*(t+1)*((x:K)+y)^2 / Q t₂ x y
  have hY : Y * Q t₂ x y = Q t₂ x y + 2*(t+1)*((x:K)+y)^2 := by
    dsimp only [Y]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hq]
  have hn : Y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hY
    have hz : ((3*(x^2+y^2)+2*x*y : ℤ) : K) + ((2*(x+y)^2 : ℤ) : K)*t +
        ((x*y : ℤ) : K)*t^2 = 0 := by
      push_cast
      unfold Q t₂ at hY
      linear_combination -hY
    exact hxy (linInd _ _ _ hz).2.2
  refine ⟨X, Y, ?_, discC hs hY, hn, not_signC hxy hY⟩
  have ha' : (x:K)+y = (a:K)^11 := by exact_mod_cast ha
  have hX : X^11 * (Q t₂ x y)^2 = ((x:K)+y)^2 * Q t x y := by
    dsimp only [X]
    rw [div_pow, mul_pow, pow_right_comm (h:K) 2 11, ← hh,
      div_mul_cancel₀ _ (pow_ne_zero _ hq), pow_right_comm (a:K) 2 11, ← ha', ← hg]
  unfold OnC
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  rw [← mul_pow Y, hY, add_mul, mul_assoc (4 * _), hX]
  unfold Q t₂
  ring

end F711
end

noncomputable section
namespace F711

/- The ramified specialization of Dahmen–Siksek (4.16). -/
set_option maxHeartbeats 800000 in
theorem toD_point {x y a : ℤ} {g : K} (hs : x+y ≠ 0) (ha : 7*(x+y)=a^11)
    (hg : Q t x y = (2-t)*g^11) :
    OnD (g/(a : K)^2) (((x : K)-y)/((x : K)+y)) := by
  have hsum : (x : K) + y ≠ 0 := by exact_mod_cast hs
  have ha' : (7 : K)*((x : K)+y) = (a : K)^11 := by exact_mod_cast ha
  have ht : t - 2 ≠ 0 := by
    intro h
    have h' := cubic
    rw [sub_eq_zero.mp h] at h'
    norm_num at h'
  have he : 7*((x : K)-y)^2 + (4*t^2+12*t+9)*((x : K)+y)^2 = 28*g^11 := by
    apply mul_left_cancel₀ ht
    unfold Q at hg
    linear_combination -28*hg + 4*((x : K)+y)^2*cubic
  unfold OnD
  rw [div_pow, div_pow, ← pow_mul, Nat.mul_comm 2 11, pow_mul, ← ha']
  field_simp
  linear_combination 7*he

theorem toD {x y a : ℤ} {g : K} (hs : x+y ≠ 0) (ha : 7*(x+y)=a^11)
    (hg : Q t x y = (2-t)*g^11) : ∃ X Y : K, OnD X Y :=
  ⟨_,_,toD_point hs ha hg⟩

theorem noDofOrders {G : Type} [AddCommGroup G] (P : G)
    (h5 : (30517463376 : ℕ) • P = 0) (h13 : (371294 : ℕ) • P = 0)
    (h2 : ∀ A : G, (2 : ℕ) • A = 0 → A = 0) : P = 0 := by
  apply h2
  have h : ((26945 : ℕ) * 30517463376) • P = 0 := by
    rw [mul_smul, h5, smul_zero]
  rw [show (26945 : ℕ)*30517463376 = 2 + 2214668297*371294 from by decide, add_smul,
    mul_smul, h13, smul_zero, add_zero] at h
  exact h

end F711
end

noncomputable section
namespace F711

def Jet (Y : K) : Prop :=
  ∃ a b u v w : ℤ, ¬ (7:ℤ) ∣ a+2*b ∧ ¬ (7:ℤ) ∣ v+4*w+10*b ∧
    (7:ℤ) ∣ u+2*v+4*w-2*(a+2*b) ∧ Y*((a:K)+t₃*b) = (u:K)+v*t+w*t^2

private theorem unitD4 :
    (4*t^2-3*t-2)^11 * (U t₃ 3 7)^2 =
      (2*t^2+3*t+1) * U t 3 7 * U t₂ 3 7 := by
  have hn : t*t₂*t₃ = 1 := by
    unfold t₂ t₃
    linear_combination (1-t^2)*cubic
  have ht : 2+t = t₃^2 := by
    unfold t₃
    linear_combination (-t-1)*cubic
  have hr : 2+t₂ = t^2 := by unfold t₂; ring
  have hw : 2+t₃ = t₂^2 := by
    unfold t₂ t₃
    linear_combination (1-t)*cubic
  have hd : 4*t^2-3*t-2 = (t^2*t₂)^2 := by
    unfold t₂
    linear_combination (-t^5+t^4+t^3-t+2)*cubic
  have hv : 2*t^2+3*t+1 = (t^2*t₃)^2 := by
    unfold t₃
    linear_combination (-t^5-t^4-t^2-t-1)*cubic
  unfold U
  rw [ht, hr, hw, hd, hv]
  calc
    _ = (t*t₂*t₃)^20 * ((t^2*t₃)^2 * ((t₃^2)^3*(t^2)^7) * ((t^2)^3*(t₂^2)^7)) := by ring
    _ = _ := by rw [hn, one_pow, one_mul]

private theorem jet_nonzero {x y : ℤ} (hs : ¬ (7:ℤ) ∣ x+y) :
    ¬ (7:ℤ) ∣ 10*(x^2+y^2)+5*(x*y) := by
  have h : ∀ a b : ZMod 7, a+b ≠ 0 → 10*(a^2+b^2)+5*(a*b) ≠ 0 := by decide
  have hx : ((x+y:ℤ) : ZMod 7) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs
  push_cast at hx
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  push_cast at hz
  exact h x y hx hz

private def numD4 (a b : K) : K := (2*t^2+2*t-3)*a+(-t^2-t+3)*b

private theorem jetD4 {x y : ℤ} {Y : K} (hs : ¬ (7:ℤ) ∣ x+y)
    (hY : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y)) : Jet Y := by
  let a := x^2+y^2
  let b := x*y
  refine ⟨a, b, -3*a+3*b, 2*a-b, 2*a-b, ?_, ?_, ?_, ?_⟩
  · rw [show a+2*b = (x+y)^2 by dsimp only [a,b]; ring]
    exact fun h => hs (prime_seven.dvd_of_dvd_pow h)
  · rw [show 2*a-b+4*(2*a-b)+10*b = 10*a+5*b by ring]
    exact jet_nonzero hs
  · exact ⟨a-b, by ring⟩
  · dsimp only [a,b]
    push_cast
    unfold Q numD4 at hY
    linear_combination hY

set_option maxHeartbeats 800000 in
private theorem identityD4 (a b : K) :
    (numD4 a b)^2 = (a+t₃*b)^2 -
      4*(20*t^2+11*t-45)*(2*t^2+3*t+1)*(a+t*b)*(a+t₂*b) := by
  unfold numD4 t₂ t₃
  linear_combination (172*a^2 - 340*a*b + 160*b^2*t^4 - 8*b^2 +
    t^3*(160*a*b+168*b^2) + t^2*(328*a*b-316*b^2) +
    t*(164*a^2-152*a*b-340*b^2))*cubic

theorem toD4 {x y : ℤ} {g h k : K} (hs : ¬ (7 : ℤ) ∣ x+y)
    (h1 : Q t x y = U t 3 7 * g^11) (h2 : Q t₂ x y = U t₂ 3 7 * h^11)
    (h3 : Q t₃ x y = U t₃ 3 7 * k^11) : ∃ X Y : K, OnD4 X Y ∧ Jet Y := by
  have hq : Q t₃ x y ≠ 0 := by
    intro he
    have hp := prodQ x y
    rw [he, mul_zero] at hp
    have h0 : H x y = 0 := by exact_mod_cast hp.symm
    exact sevenH hs (h0 ▸ dvd_zero _)
  have hk : k ≠ 0 := by
    intro h0
    apply hq
    rw [h3, h0, zero_pow (by decide : 11 ≠ 0), mul_zero]
  let X := (4*t^2-3*t-2)*g*h/k^2
  let Y := numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) / Q t₃ x y
  have hY : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) :=
    div_mul_cancel₀ _ hq
  have hX : X^11 * (Q t₃ x y)^2 = (2*t^2+3*t+1)*Q t x y*Q t₂ x y := by
    dsimp only [X]
    rw [h1, h2, h3, mul_pow (U t₃ 3 7), mul_comm ((U t₃ 3 7)^2), ← mul_assoc,
      div_pow, pow_right_comm k 2 11, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hk)),
      mul_pow, mul_pow]
    linear_combination g^11*h^11*unitD4
  refine ⟨X, Y, ?_, jetD4 hs hY⟩
  unfold OnD4
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  rw [← mul_pow Y, hY, sub_mul, one_mul, mul_assoc (4 * _), hX, identityD4]
  unfold Q
  ring

end F711
end

noncomputable section
namespace F711
open Polynomial

/-- Affine ideal presentation of the Jacobian with the single point at infinity removed.
Only nonzero ideals participate. -/
abbrev Coord (p : K[X]) := QuadraticAlgebra K[X] p 0
abbrev Divisors (p : K[X]) := FreeAbelianGroup (Ideal (Coord p))

def relations (p : K[X]) : AddSubgroup (Divisors p) :=
  AddSubgroup.closure {D |
    (∃ I J : Ideal (Coord p), I ≠ ⊥ ∧ J ≠ ⊥ ∧
      D = FreeAbelianGroup.of (I*J) - FreeAbelianGroup.of I - FreeAbelianGroup.of J) ∨
    (∃ a : Coord p, D = FreeAbelianGroup.of (Ideal.span {a}))}

abbrev Jac (p : K[X]) := Divisors p ⧸ relations p

def abel (p : K[X]) (u v : K) : Jac p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of
    (Ideal.span {⟨X-C u,0⟩,⟨-C v,1⟩} : Ideal (Coord p)))

def c3 : K[X] := 1 + C (4*(t^2+3*t+2))*X^11
def d0 : K[X] := C 196*X^11 - C ((4*t^2+12*t+9)/7)
def d4 : K[X] := 1 - C (4*(20*t^2+11*t-45))*X^11

def Dependent {p : K[X]} (A B : Jac p) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • A + b • B = 0

def Torsion {p : K[X]} (A : Jac p) : Prop := ∃ n : ℕ, 0 < n ∧ n • A = 0

theorem knownC : OnC 1 (2*t+3) := by unfold OnC; ring

theorem knownD4 : OnD4 1 (-(6*t^2+4*t-13)) := by
  unfold OnD4
  linear_combination (36*t+12)*cubic

end F711
end

namespace F711

/-- Arithmetic reduction to the three indicated sets of affine points. -/
theorem reduce_points (hp : PowerExtraction) (hu : UnitCoverage)
    (hC : ∀ X Y : K, OnC X Y → Disc Y → Y = 0 ∨ Y = 2*t+3 ∨ Y = -(2*t+3))
    (hD : ∀ (x y a : ℤ) (g : K), IsCoprime x y → x+y ≠ 0 → (7 : ℤ) ∣ x+y →
      7*(x+y)=a^11 → Q t x y = (2-t)*g^11 → False)
    (h4 : ∀ X Y : K, OnD4 X Y → Jet Y → False)
    (x y z : ℤ) (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (he : x^7+y^7 = z^11) : False := by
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
    obtain ⟨g,hg₁⟩ := huv.norm t cubic
    rcases huv.restrict (a := a) (Or.inr rfl) hc ha with ⟨hi,hj⟩ | ⟨hbad,_⟩
    · simp [hi,hj,U] at hg₁
      exact hD x y a g hc hs (seven_dvd_sum he h7) ha hg₁
    · contradiction

theorem reduce (hp : PowerExtraction) (hu : UnitCoverage)
    (hC : ∀ X Y : K, OnC X Y → Disc Y → Y = 0 ∨ Y = 2*t+3 ∨ Y = -(2*t+3))
    (hD : ∀ X Y : K, OnD X Y → False)
    (h4 : ∀ X Y : K, OnD4 X Y → Jet Y → False)
    (x y z : ℤ) (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (he : x^7+y^7 = z^11) : False := by
  refine reduce_points hp hu hC ?_ h4 x y z hg hn he
  intro u v a g _ hs _ ha hg'
  exact hD _ _ (toD_point hs ha hg')

end F711
