import Conjectures.Goldbach.FctCube9.CubicUnitMod4
import Conjectures.Goldbach.FctCube9.QuadProjection

namespace FctCube9.Rational

def Cases (d : ℤ) : Prop := d = 1 ∨ d = 3 ∨ d = -3
def F (d u v : ℤ) := u^3 + 9*d^2*u*v^2 - 18*d^3*v^3
def N (d u v : ℤ) := u^4 - 18*d^2*u^2*v^2 + 144*d^3*u*v^3 + 81*d^4*v^4
def D (d u v : ℤ) := 4*v*F d u v
def IP (d u w y : ℤ) : Prop := 0 < w ∧ IsCoprime u w ∧ y^2 = F d u (w^2)
def Fiber : Prop := ∀ {d U w Y : ℤ}, (d = 1 ∨ d = 3 ∨ d = -3) →
  0 < w → IsCoprime U w →
  Y^2 = U^3 + 9*d^2*U*w^4 - 18*d^3*w^6 →
  ∃ r s t : ℤ, sqC r s t = U-3*d*w^2 ∧ sqD r s t = 0 ∧ sqE r s t = d*w^2

def tr (r s t : ℤ) := 3*r - 3*s + 9*t
def sc (r s t : ℤ) := 3*r^2 - 6*r*s + 18*r*t - 18*s*t + 36*t^2
def nm (r s t : ℤ) := r^3 - 3*r^2*s + 9*r^2*t - 18*r*s*t + 36*r*t^2 +
  6*s^3 - 18*s^2*t + 36*t^3

private theorem invariants {d U r s t : ℤ} (hC : sqC r s t = U-3*d)
    (hD : sqD r s t = 0) (hE : sqE r s t = d) :
    (tr r s t)^2 = 3*U + 2*sc r s t ∧
    (sc r s t)^2 = 3*U^2 + 9*d^2 + 2*tr r s t*nm r s t ∧
    (nm r s t)^2 = U^3 + 9*d^2*U - 18*d^3 := by
  have h : (tr r s t)^2 - 2*sc r s t = tr (sqC r s t) (sqD r s t) (sqE r s t) ∧
      (sc r s t)^2 - 2*tr r s t*nm r s t = sc (sqC r s t) (sqD r s t) (sqE r s t) ∧
      (nm r s t)^2 = nm (sqC r s t) (sqD r s t) (sqE r s t) := by
    unfold tr sc nm sqC sqD sqE
    constructor
    · ring
    constructor <;> ring
  rw [hC,hD,hE] at h
  obtain ⟨h1,h2,h3⟩ := h
  unfold tr sc nm at *
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

private theorem half_aux (d U T Q R : ℤ)
    (hm : T^2 = 3*U + 2*Q)
    (hn : Q^2 = 3*U^2 + 9*d^2 + 2*T*R)
    (ho : R^2 = U^3 + 9*d^2*U - 18*d^3) :
    (T*Q-R)^2 = (U+Q)^3 + 9*d^2*(U+Q) - 18*d^3 ∧
    (U+Q)^4 - 18*d^2*(U+Q)^2 + 144*d^3*(U+Q) + 81*d^4 =
      4*U*((U+Q)^3+9*d^2*(U+Q)-18*d^3) := by
  have e : (T*Q-R)^2 = (U+Q)^3 + 9*d^2*(U+Q) - 18*d^3 := by
    linear_combination Q^2*hm + Q*hn + ho
  have tangent : 3*(U+Q)^2 + 9*d^2 = 2*T*(T*Q-R) := by
    linear_combination -2*Q*hm - hn
  refine ⟨e,?_⟩
  linear_combination (3*(U+Q)^2 + 9*d^2 + 2*T*(T*Q-R))*tangent +
    4*T^2*e + 4*((U+Q)^3+9*d^2*(U+Q)-18*d^3)*hm

private theorem rat_square_int {X : ℚ} {n : ℤ} (e : X^2 = (n:ℚ)) :
    ∃ a : ℤ, X = a := by
  have h := congrArg Rat.den e
  rw [Rat.den_pow,Rat.den_intCast] at h
  exact ⟨X.num, ((Rat.den_eq_one_iff X).mp (by nlinarith [X.den_pos])).symm⟩

theorem to_ip {d : ℤ} {X Y : ℚ} (e : E (d:ℚ) X Y) :
    ∃ u w y : ℤ, IP d u w y ∧ X=(u:ℚ)/(w:ℚ)^2 ∧ Y=(y:ℚ)/(w:ℚ)^3 := by
  let u := X.num
  let v : ℤ := X.den
  have hv : 0 < v := by unfold v; exact_mod_cast X.den_pos
  have hvq : 0 < (v:ℚ) := by exact_mod_cast hv
  have hx : X=(u:ℚ)/(v:ℚ) := by
    unfold u v
    push_cast
    exact X.num_div_den.symm
  have hc : IsCoprime u v := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [u,v] using X.reduced
  have hfc : IsCoprime (F d u v) v := by
    unfold F
    convert (hc.pow_left (m:=3)).add_mul_right_left (9*d^2*u*v-18*d^3*v^2) using 1; ring
  have he : Y^2 = ((F d u v : ℤ) : ℚ)/((v^3:ℤ):ℚ) := by
    unfold E at e
    rw [e,hx]
    unfold F
    push_cast
    field_simp
  have hvd : ((Y.den:ℤ)^2) = v^3 := by
    have ht := congrArg (fun z : ℚ => (z.den:ℤ)) he
    have ca := Int.isCoprime_iff_nat_coprime.mp (hfc.pow_right (n:=3))
    rw [Rat.den_pow, Rat.den_div_eq_of_coprime (by positivity) ca] at ht
    push_cast at ht
    exact ht
  let W : ℚ := (Y.den:ℚ) / v
  have hww : W^2 = (v:ℚ) := by
    have hyy : (Y.den:ℚ)^2 = (v:ℚ)^3 := by exact_mod_cast hvd
    unfold W
    rw [div_pow,hyy]
    field_simp
  obtain ⟨w,hw⟩ := rat_square_int hww
  have ew : w^2=v := by rw [hw] at hww; exact_mod_cast hww
  have hp : (0:ℚ) < W := by unfold W; positivity
  have hpw : 0<w := by rw [hw] at hp; exact_mod_cast hp
  have hx' : X=(u:ℚ)/(w:ℚ)^2 := by rw [hx,← ew]; push_cast; rfl
  have hy' : (Y*(w:ℚ)^3)^2 = (F d u (w^2) : ℚ) := by
    rw [mul_pow,he,← ew]
    push_cast
    field_simp
  obtain ⟨y,hy⟩ := rat_square_int hy'
  refine ⟨u,w,y,⟨hpw,?_,?_⟩,hx',?_⟩
  · rw [← ew] at hc
    exact (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp hc
  · rw [hy] at hy'
    exact_mod_cast hy'
  · exact (eq_div_iff (by positivity)).mpr hy

private theorem scaled (d U v x z : ℤ) :
    U * D d (z*x) (z*v) = z^4 * (U * D d x v) ∧
    N d (z*x) (z*v) = z^4 * N d x v := by
  unfold D N F
  constructor <;> ring

theorem halve_ip (fiber : Fiber) {d U w Y : ℤ} (hd : Cases d) (hi : IP d U w Y) :
    ∃ u z y : ℤ, IP d u z y ∧ U * D d u (z^2) = w^2 * N d u (z^2) := by
  obtain ⟨hw,hc,hh⟩ := hi
  obtain ⟨r,s,t,hC,hD,hE⟩ := fiber hd hw hc (Y:=Y) (by rw [hh]; unfold F; ring)
  have hC' : sqC r s t = U-3*(d*w^2) := by rw [hC]; ring
  obtain ⟨hm,hn,ho⟩ := invariants hC' hD hE
  obtain ⟨hl,hp⟩ := half_aux _ _ _ _ _ hm hn ho
  let P := U + sc r s t
  let L := tr r s t * sc r s t - nm r s t
  have he : L^2 = F d P (w^2) := by
    unfold L P F
    rw [hl]
    ring
  have hdbl : U * D d P (w^2) = w^2 * N d P (w^2) := by
    unfold P D N F
    linear_combination -w^2*hp
  have eq : E (d:ℚ) ((P:ℚ)/(w:ℚ)^2) ((L:ℚ)/(w:ℚ)^3) := by
    unfold F at he
    have heq := congrArg (fun a : ℤ => (a:ℚ)) he
    push_cast at heq
    unfold E
    field_simp
    linear_combination heq
  obtain ⟨u,z,y,hip,hx,_⟩ := to_ip eq
  have hz := hip.1
  have hux : w^2*u=z^2*P := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm (u:ℚ)] at hx
    exact_mod_cast hx.symm
  refine ⟨u,z,y,hip,?_⟩
  apply mul_left_cancel₀ (show (w^2)^4 ≠ 0 by positivity)
  have su := scaled d U (z^2) u (w^2)
  have sp := scaled d U (w^2) P (z^2)
  rw [← su.1, mul_left_comm _ (w^2), ← su.2, hux, mul_comm (w^2) (z^2), sp.1, sp.2, hdbl]
  ring




end FctCube9.Rational
