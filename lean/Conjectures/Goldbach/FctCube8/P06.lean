import Conjectures.Goldbach.FctCube8.P05

/- Bruin03Pair -/
section Bundled_Bruin03Pair

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

theorem cubic_cancel {a b c : Cubic} (ha : a ≠ 0) (h : a*b=a*c) : b=c := by
  have hn : norm (a*(b-c))=0 := by rw [mul_sub,h,sub_self,norm_zero]
  rw [norm_mul] at hn
  have hn' := (mul_eq_zero.mp hn).resolve_left ((norm_eq_zero_iff _).not.mpr ha)
  exact sub_eq_zero.mp ((norm_eq_zero_iff _).mp hn')

theorem cubic_nonzero {a b : Cubic} (ha : a ≠ 0) (hb : b ≠ 0) : a*b≠0 := by
  intro h
  exact hb (cubic_cancel ha (h.trans (mul_zero a).symm))

def Combination (x y g : Cubic) : Prop := ∃ a b : Cubic, g=a*x+b*y

private theorem min_witness {x y z : Cubic} (hz : z≠0) (hc : Combination x y z) :
    ∃ t : Cubic, 0 < norm t ∧ Combination x y t ∧ (norm t).natAbs=(norm z).natAbs := by
  have hn := (norm_eq_zero_iff _).not.mpr hz
  rcases lt_or_gt_of_ne hn with hn|hn
  · refine ⟨-z,by rw [norm_neg]; omega,?_,by simp [norm_neg]⟩
    obtain ⟨a,b,he⟩ := hc
    exact ⟨-a,-b,by rw [he];ring⟩
  · exact ⟨z,hn,hc,rfl⟩

theorem cubic_gcd {x y : Cubic} (hx : x≠0) :
    ∃ g r k : Cubic, g≠0 ∧ x=g*r ∧ y=g*k ∧ IsCoprime r k := by
  let P : ℕ → Prop := fun n => ∃ t : Cubic,
    0 < norm t ∧ Combination x y t ∧ (norm t).natAbs=n
  have hP : ∃ n, P n := ⟨(norm x).natAbs,min_witness hx ⟨1,0,by simp⟩⟩
  classical
  obtain ⟨g,hg,hcomb,hn⟩ := Nat.find_spec hP
  have hg0 := (norm_eq_zero_iff _).not.mp hg.ne'
  obtain ⟨a,b,hg'⟩ := hcomb
  have gen (u : Cubic) (hu : Combination x y u) : ∃ w : Cubic, u=g*w := by
    obtain ⟨w,hw⟩ := cube_euclidean u g hg
    refine ⟨w,sub_eq_zero.mp ?_⟩
    by_contra hne
    have hcomb : Combination x y (u-g*w) := by
      obtain ⟨c,d,hcd⟩ := hu
      exact ⟨c-a*w,d-b*w,by rw [hcd,hg'];ring⟩
    have hmin := Nat.find_min' hP (min_witness hne hcomb : P (norm (u-g*w)).natAbs)
    rw [←hn] at hmin
    have hlt : (norm (u-g*w)).natAbs < (norm g).natAbs := by
      rw [←Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hg]
      exact hw
    exact (not_lt.mpr hmin) hlt
  obtain ⟨r,hr⟩ := gen x ⟨1,0,by simp⟩
  obtain ⟨k,hk⟩ := gen y ⟨0,1,by simp⟩
  refine ⟨g,r,k,hg0,hr,hk,a,b,cubic_cancel hg0 ?_⟩
  calc
    g*(a*r+b*k) = a*(g*r)+b*(g*k) := by ring
    _ = g*1 := by rw [←hr,←hk,←hg',mul_one]

theorem pair_descent {U V d x y h : Cubic} (hu : U ≠ 0) (hxy : IsCoprime x y)
    (he : U*V=d*y^2) (hs : U+V=2*(x+h*y)) :
    ∃ r q : Cubic, d*U=r^2*q ∧ q ∣ 2*d := by
  obtain ⟨g,r,k,hg,hr,hk,hcop⟩ := cubic_gcd (y:=y) hu
  have hr0 : r≠0 := by intro h0; exact hu (by rw [hr,h0,mul_zero])
  have h1 : r*V=d*g*k^2 := by
    apply cubic_cancel hg
    calc
      g*(r*V) = U*V := by rw [hr,mul_assoc]
      _ = g*(d*g*k^2) := by rw [he,hk]; ring
  have hrg : r ∣ d*g :=
    (IsCoprime.pow_right (n:=2) hcop).dvd_of_dvd_mul_right ⟨V,h1.symm⟩
  obtain ⟨q,hq⟩ := hrg
  have hv : V=q*k^2 := by
    apply cubic_cancel hr0
    rw [h1,hq,mul_assoc]
  refine ⟨r,q,?_,?_⟩
  · rw [hr,←mul_assoc,hq]; ring
  · obtain ⟨a,b,hab⟩ := hxy
    refine ⟨a*(r*r+d*k^2-2*h*(r*k))+2*b*r*k,?_⟩
    calc
      2*d = 2*d*(a*x+b*y) := by rw [hab,mul_one]
      _ = a*(d*(U+V)-2*h*(d*y))+2*b*(d*y) := by rw [hs];ring
      _ = a*((d*g)*r+d*(q*k^2)-2*h*((d*g)*k))+2*b*((d*g)*k) := by rw [hr,hk,hv];ring
      _ = _ := by rw [hq];ring

def cubicInt : ℤ →+* Cubic where
  toFun := scalar
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply FctCube8.Cubic.ext <;> simp [scalar]
  map_mul' x y := by apply FctCube8.Cubic.ext <;> simp [scalar]

theorem pair_coprime {x y : ℤ} (h : IsCoprime x y) : IsCoprime (scalar x) (scalar y) :=
  h.map cubicInt

end FctCube8.Bruin03.Cross

end Bundled_Bruin03Pair

/- Bruin03Support -/
section Bundled_Bruin03Support

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

def rho : Cubic := ⟨0,1,0⟩
def pi3 : Cubic := ⟨1,1,0⟩

theorem rho_norm : norm rho = 2 := by norm_num [Cubic.norm,rho]
theorem pi3_norm : norm pi3 = 3 := by norm_num [Cubic.norm,pi3]

theorem divide_two {x : Cubic} (h : (2 : ℤ) ∣ norm x) : rho ∣ x := by
  obtain ⟨a,b,c⟩ := x
  change 2 ∣ a^3+2*b^3+4*c^3-6*a*b*c at h
  have ha : (2:ℤ) ∣ a^3 := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k-b^3-2*c^3+3*a*b*c,by linarith only [hk]⟩
  obtain ⟨m,rfl⟩ := Int.prime_two.dvd_of_dvd_pow ha
  exact ⟨⟨b,c,m⟩,by apply FctCube8.Cubic.ext <;> simp [rho]⟩

theorem divide_three {x : Cubic} (h : (3 : ℤ) ∣ norm x) : pi3 ∣ x := by
  obtain ⟨a,b,c⟩ := x
  change 3 ∣ a^3+2*b^3+4*c^3-6*a*b*c at h
  have ha : (3 : ℤ) ∣ (a-b+c)^3 := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k-a^2*b+a^2*c+a*b^2+a*c^2-b^3+b^2*c-b*c^2-c^3,by linarith only [hk]⟩
  have h3 : Prime (3:ℤ) := by decide
  obtain ⟨m,hm⟩ := h3.dvd_of_dvd_pow ha
  exact ⟨⟨a-2*m,c-m,m⟩,by apply FctCube8.Cubic.ext <;> simp [pi3] <;> omega⟩

theorem adj_product (x y : Cubic) : adj (x*y) = adj x * adj y := by
  apply FctCube8.Cubic.ext <;> simp only [adj,mul_a,mul_b,mul_c] <;> ring

theorem adj_negative (x : Cubic) : adj (-x)= adj x := by
  apply FctCube8.Cubic.ext <;> simp only [adj,neg_a,neg_b,neg_c] <;> ring

theorem supported_unit {n : ℤ} {k : ℕ} (hn : n ∣ 6^k) (h2 : ¬(2:ℤ) ∣ n)
    (h3 : ¬(3:ℤ) ∣ n) : n=1 ∨ n= -1 := by
  have p3 : Prime (3:ℤ) := by decide
  have h2c := (Int.prime_two.irreducible.isCoprime_or_dvd n).resolve_right h2
  have h3c := (p3.irreducible.isCoprime_or_dvd n).resolve_right h3
  have hc : IsCoprime n 6 := by
    rw [show (6:ℤ)=2*3 by decide]
    exact (h2c.mul_left h3c).symm
  exact Int.isUnit_iff.mp ((IsCoprime.pow_right hc).isUnit_of_dvd hn)

section tower
variable {R : Type} [CommRing R]

theorem atRoot_mul (b : R) (hb : b^3=2) (x y : Cubic) :
    atRoot b (x*y)=atRoot b x * atRoot b y := by
  simp only [atRoot,mul_a,mul_b,mul_c,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  linear_combination (-((x.b:R)*y.c+(x.c:R)*y.b+(x.c:R)*y.c*b))*hb

def PairSquare (b : R) (x : Cubic) : Prop := IsSquare (atRoot b (adj x))

theorem PairSquare.mul {b : R} (hb : b^3=2) {x y : Cubic}
    (hx : PairSquare b x) (hy : PairSquare b y) : PairSquare b (x*y) := by
  unfold PairSquare
  rw [adj_product,atRoot_mul b hb]
  exact IsSquare.mul hx hy

theorem PairSquare.pow2 (b : R) (hb : b^3=2) (x : Cubic) : PairSquare b (x^2) := by
  unfold PairSquare
  rw [sq,adj_product,atRoot_mul b hb]
  exact IsSquare.mul_self _

theorem rho_pair (b : R) : PairSquare b rho := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨b,?_⟩
  norm_num [atRoot,adj,rho]

theorem pi3_pair (b t : R) (hb : b^3=2) (ht : t^2=b-1) : PairSquare b pi3 := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨t*(1+b),?_⟩
  norm_num [atRoot,adj,pi3]
  rw [mul_pow,ht]
  linear_combination -hb

theorem eta_pair (b t : R) (hb : b^3=2) (ht : t^2=b-1) : PairSquare b eta := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨t*(1+b+b^2),?_⟩
  norm_num [atRoot,adj,eta]
  rw [mul_pow,ht]
  linear_combination (-(b^2+b+1))*hb

theorem unit_pair (b t : R) (hb : b^3=2) (ht : t^2=b-1)
    {x : Cubic} (hx : norm x=1) : PairSquare b x := by
  obtain ⟨y,-,h|h⟩ := unit_square hx
  · rw [h];exact PairSquare.pow2 b hb _
  · rw [h]
    exact PairSquare.mul hb (eta_pair b t hb ht) (PairSquare.pow2 b hb _)

theorem supported_pair (b t : R) (hb : b^3=2) (ht : t^2=b-1)
    {x : Cubic} {k : ℕ} (hx : norm x ∣ 6^k) : PairSquare b x := by
  have aux (n : ℕ) : ∀ y : Cubic, (norm y).natAbs ≤ n → norm y ∣ 6^k → PairSquare b y := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hyn hy
      have hy0 : norm y ≠ 0 := by
        intro h0
        rw [h0,zero_dvd_iff] at hy
        exact (pow_ne_zero k (by decide : (6:ℤ)≠0)) hy
      have hypos := Int.natAbs_pos.mpr hy0
      by_cases h2 : 2 ∣ norm y
      · obtain ⟨z,rfl⟩ := divide_two h2
        rw [norm_mul,rho_norm,Int.natAbs_mul] at hyn hypos
        rw [norm_mul,rho_norm] at hy
        have hz := dvd_trans (dvd_mul_left _ _) hy
        norm_num at hyn hypos
        exact PairSquare.mul hb (rho_pair b) (ih (norm z).natAbs (by omega) z le_rfl hz)
      by_cases h3 : 3 ∣ norm y
      · obtain ⟨z,rfl⟩ := divide_three h3
        rw [norm_mul,pi3_norm,Int.natAbs_mul] at hyn hypos
        rw [norm_mul,pi3_norm] at hy
        have hz := dvd_trans (dvd_mul_left _ _) hy
        norm_num at hyn hypos
        exact PairSquare.mul hb (pi3_pair b t hb ht) (ih (norm z).natAbs (by omega) z le_rfl hz)
      rcases supported_unit hy h2 h3 with h|h
      · exact unit_pair b t hb ht h
      · have hneg := unit_pair b t hb ht (x:=-y) (by rw [norm_neg,h];ring)
        unfold PairSquare at hneg
        rw [adj_negative] at hneg
        exact hneg
  exact aux (norm x).natAbs x le_rfl hx

end tower
end FctCube8.Bruin03.Cross

end Bundled_Bruin03Support

/- Bruin03GPair -/
section Bundled_Bruin03GPair

namespace FctCube8.Bruin03.Cross
open FctCube8.Cubic

def h7 : Cubic := ⟨1,1,1⟩
def h9 : Cubic := ⟨-1,1,-1⟩
def d7 : Cubic := ⟨6,6,3⟩
def d9 : Cubic := ⟨-6,6,3⟩
def c9 : Cubic := ⟨1,-1,1⟩

theorem m7_sq {p : Cubic} {x y : ℤ} (hp : T7 x y=p^2) :
    p^2=(scalar x+h7*scalar y)^2-d7*(scalar y)^2 := by
  rw [←hp]
  apply FctCube8.Cubic.ext <;> simp only [sq,mul_a,mul_b,mul_c,add_a,add_b,add_c,sub_a,sub_b,sub_c,
    scalar,h7,d7,T7] <;> ring

theorem m9_sq {p : Cubic} {x y : ℤ} (hp : T9 x y=p^2) :
    (c9*p)^2=(scalar (3*x)+h9*scalar y)^2-d9*(scalar y)^2 := by
  rw [mul_pow,←hp]
  apply FctCube8.Cubic.ext <;> simp only [sq,mul_a,mul_b,mul_c,add_a,add_b,add_c,sub_a,sub_b,sub_c,
    scalar,h9,d9,c9,T9] <;> ring

theorem norm_d7 : norm d7 = 108 := by decide +kernel
theorem norm_d9 : norm d9 = 972 := by decide +kernel
theorem support_d7 : norm (2*d7) ∣ 6^5 := by decide +kernel
theorem support_d9 : norm (2*d9) ∣ 6^5 := by decide +kernel

section
variable {R : Type} [Field R]

theorem scalar_at (b : R) (x : ℤ) : atRoot b (scalar x)=(x:R) := by simp [atRoot,scalar]

theorem adj_ne_zero {b : R} (hb : b^3=2) {p : Cubic} (hp : (norm p:R)≠0) :
    atRoot b (adj p)≠0 := by
  intro h
  apply hp
  rw [←scalar_at b,←mul_adj,atRoot_mul b hb,h,mul_zero]

theorem pair_lift (b t : R) (hb : b^3=2) (ht : t^2=b-1)
    {M h d : Cubic} {x y : ℤ}
    (hd : (norm d:R)≠0) (hd' : norm (2*d) ∣ 6^5)
    (hx : IsCoprime x y) (hy : (y:R)≠0)
    (hp : M^2=(scalar x+h*scalar y)^2-d*(scalar y)^2) :
    PairSquare b (scalar x+h*scalar y+M) ∧
    atRoot b (adj (scalar x+h*scalar y+M)) ≠ 0 := by
  let u := scalar x+h*scalar y+M
  let v := scalar x+h*scalar y-M
  have huv : u*v=d*(scalar y)^2 := by
    calc
      _ = (scalar x+h*scalar y)^2-M^2 := by unfold u v; ring
      _ = _ := by rw [hp];ring
  have hnuv : (norm (u*v):R)≠0 := by
    rw [huv,norm_mul,norm_sq,norm_scalar,Int.cast_mul,Int.cast_pow,Int.cast_pow]
    exact mul_ne_zero hd (pow_ne_zero _ (pow_ne_zero _ hy))
  rw [norm_mul,Int.cast_mul] at hnuv
  have hnu := left_ne_zero_of_mul hnuv
  have hu : u≠0 := by intro h; rw [h,norm_zero,Int.cast_zero] at hnu; exact hnu rfl
  obtain ⟨r,q,hr,hq⟩ := pair_descent (h:=h) hu (pair_coprime hx) huv (by unfold u v; ring)
  have hdn : norm d ∣ 6^5 := by
    rw [norm_mul] at hd'
    exact dvd_trans (dvd_mul_left _ _) hd'
  have hqn : norm q ∣ 6^5 := by
    obtain ⟨a,ha⟩ := hq
    rw [ha,norm_mul] at hd'
    exact dvd_trans (dvd_mul_right _ _) hd'
  have hs : PairSquare b (d*u) := by
    rw [hr]
    exact PairSquare.mul hb (PairSquare.pow2 b hb r) (supported_pair b t hb ht hqn)
  unfold PairSquare at hs
  rw [adj_product,atRoot_mul b hb] at hs
  have hd' : IsSquare (atRoot b (adj d)) := supported_pair b t hb ht hdn
  refine ⟨?_,adj_ne_zero hb hnu⟩
  have hg := hs.div hd'
  rw [mul_div_cancel_left₀ _ (adj_ne_zero hb hd)] at hg
  exact hg

end
end FctCube8.Bruin03.Cross

end Bundled_Bruin03GPair
