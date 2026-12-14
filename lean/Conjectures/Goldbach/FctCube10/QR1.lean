import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.FctCube10.Split
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.BigOperators.Finprod

section
-- C10CubicQRPlus
open FctCube10.PureCubic NumberField
namespace FctCube10.CubicQR.S2
noncomputable section
set_option maxHeartbeats 1200000 in
def t : K := -2-a-a^2
set_option maxHeartbeats 1200000 in
def b1 : K := 1
set_option maxHeartbeats 1200000 in
def b2 : K := -1-a
set_option maxHeartbeats 1200000 in
def D (b:K) := -3*(1-t*b^5)
set_option maxHeartbeats 1200000 in
def x (z:ℤ) (α:K) := (z:K)/α^3
set_option maxHeartbeats 1200000 in
def c (z:ℤ) (α:K) := t*x z α
set_option maxHeartbeats 1200000 in
def q (u v:ℤ) := (u:K)-v*a
set_option maxHeartbeats 1200000 in
def E₀ : K := 1+a+a^2
set_option maxHeartbeats 1200000 in
theorem one_sub : (1-a)*E₀= -1 := by
  unfold E₀
  linear_combination -a_relation
set_option maxHeartbeats 1200000 in
theorem t_e : t*(1-a)=a := by
  unfold t
  linear_combination a_relation
set_option maxHeartbeats 1200000 in
theorem eps_two : eps 2=(1-a)^2 := by rw [show (2:ℤ)=1+1 by decide, eps_add,eps_one,sq]
set_option maxHeartbeats 1200000 in
theorem fixed_one : D b1= -9-3*a-3*a^2 := by unfold D b1 t;ring
set_option maxHeartbeats 1200000 in
theorem fixed_two : D b2=285+225*a+180*a^2 := by
  unfold D b2 t
  linear_combination (3*a^4+18*a^3+51*a^2+96*a+141)*a_relation
set_option maxHeartbeats 1200000 in
theorem fixed_two_unit : D b2=15*E₀^3 := by
  unfold D b2 t E₀
  linear_combination (3*a^4+3*a^3+6*a^2+6*a+6)*a_relation
set_option maxHeartbeats 1200000 in
theorem fixed_one_unit : D b1= -3*(1-a)*(1-2*a)*E₀^2 := by
  unfold D b1 t E₀
  linear_combination (6*a^3+3*a^2+3*a+3)*a_relation
set_option maxHeartbeats 1200000 in
theorem fixed_two_modsq : D b2= -15*(1-a)*(E₀^2)^2 := by
  rw [fixed_two_unit]
  linear_combination 15*E₀^3*one_sub
set_option maxHeartbeats 1200000 in
theorem fixed_one_at_three : D b1=(1+a)^4*(a^2-a-1) := by
  rw [fixed_one]
  linear_combination -(a^3+3*a^2+a-4)*a_relation
set_option maxHeartbeats 1200000 in
theorem s_cube : (1+a)^3=3*E₀ := by unfold E₀;linear_combination a_relation
set_option maxHeartbeats 1200000 in
theorem norm_one : Algebra.norm ℚ (D b1)= -405 := by
  have hn := norm_q (-9) (-3) (-3)
  norm_num [N] at hn
  rw [fixed_one]
  convert hn using 2;ring
set_option maxHeartbeats 1200000 in
theorem norm_two : Algebra.norm ℚ (D b2)=3375 := by
  have hn := norm_q 285 225 180
  norm_num [N] at hn
  rw [fixed_two]
  exact hn
set_option maxHeartbeats 1200000 in
theorem nonsq_one : ¬IsSquare (D b1) := by
  rintro ⟨z,hz⟩
  have he := norm_one
  rw [hz,map_mul] at he
  nlinarith [sq_nonneg (Algebra.norm ℚ z)]
set_option maxHeartbeats 1200000 in
theorem nonsq_two : ¬IsSquare (D b2) := by
  rintro ⟨z,hz⟩
  have he := norm_two
  rw [hz,map_mul] at he
  have hs : IsSquare ((3375:ℕ):ℚ) := ⟨_,by norm_num;exact he.symm⟩
  have hh := Rat.isSquare_natCast_iff.mp hs
  obtain ⟨m,hm⟩ := hh
  rcases le_or_gt m 58 with hlo|hhi
  · nlinarith
  · have hge : 59≤m := hhi
    nlinarith
variable {u v z:ℤ} {α:K}
set_option maxHeartbeats 1200000 in
theorem x_relation (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    (x z α)^5*(q u v)^3=(1-a)^6*((u:K)^3-2*(v:K)^3) := by
  have e : (u:K)^3-2*(v:K)^3=(z:K)^5 := by exact_mod_cast eq
  rw [e,hee,eps_two,x]
  field_simp [hα]
set_option maxHeartbeats 1200000 in
theorem c_relation (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    t*(c z α)^5*(q u v)^3=4*((u:K)^3-2*(v:K)^3) := by
  rw [c,mul_pow,←mul_assoc,←pow_succ',mul_assoc,x_relation eq hα hee,←mul_assoc,←mul_pow,t_e,
      show (5:ℕ)+1=3*2 by decide,pow_mul,sub_eq_zero.mp a_relation]
  norm_num
set_option maxHeartbeats 1200000 in
theorem q_ne (hα:α≠0) (hee:q u v=eps 2*α^5) : q u v ≠ 0 :=
  hee.symm ▸ mul_ne_zero (eps_ne _) (pow_ne_zero 5 hα)
set_option maxHeartbeats 1200000 in
theorem point (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    t*(c z α)^5-1=3*(((u:K)+v*a)/q u v)^2 := by
  have hn := q_ne hα hee
  have h := c_relation eq hα hee
  field_simp [hn]
  apply mul_right_cancel₀ hn
  unfold q at *
  linear_combination h + 4*(v:K)^3*a_relation
set_option maxHeartbeats 1200000 in
theorem D_point (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    D (c z α)=(3*(((u:K)+v*a)/q u v))^2 := by
  unfold D
  linear_combination 3*point eq hα hee
set_option maxHeartbeats 1200000 in
theorem r_ne (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) (b:K)
    (hb:¬IsSquare (D b)) : c z α-b≠0 := by
  intro h
  rw [←sub_eq_zero.mp h,D_point eq hα hee] at hb
  exact hb (IsSquare.sq _)
set_option maxHeartbeats 1200000 in
theorem disk5 (hc:IsCoprime u v) (eq:u^3-2*v^3=z^5) (hee:q u v=eps 2*α^5) :
    5∣u ∧ ¬5∣v ∧ ¬5∣z := by
  have hd := Five.disks_of_extract (s:=2) (u:=u) (v:=v) (by decide) (by decide) hee
  have hu : (u:ZMod 25)=15*v := by
    rcases hd with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨_,h⟩ <;> first | exact h | omega
  have hm : (25:ℤ)∣u-15*v := by
    change ((25:ℕ):ℤ)∣u-15*v
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd];push_cast;rw [hu,sub_self]
  have hu' : 5∣u := by omega
  have hv : ¬5∣v := fun hv => (by decide : ¬IsUnit (5:ℤ)) (hc.isUnit_of_dvd' hu' hv)
  refine ⟨hu',hv,?_⟩
  intro hz
  have pp := (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (5:ℤ))
  have hh : 5∣2*v^3 := by
    rw [show 2*v^3=u^3-z^5 by linear_combination -eq]
    exact dvd_sub (dvd_pow hu' (by decide)) (dvd_pow hz (by decide))
  exact hv (pp.dvd_of_dvd_pow ((pp.dvd_or_dvd hh).resolve_left (by decide)))
end
end FctCube10.CubicQR.S2
end
section
-- C10SteinbergLinear
namespace FctCube10.CubicQR
variable {K : Type*} [Field K]
structure SteinbergSign (K : Type*) [Field K] where
  bit : K → K → ZMod 2
  left_mul : ∀ {x y z : K}, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    bit (x * y) z = bit x z + bit y z
  symmetric : ∀ {x y : K}, x ≠ 0 → y ≠ 0 → bit x y = bit y x
  steinberg : ∀ {x : K}, x ≠ 0 → x ≠ 1 → bit x (1-x) = 0
  neg_self : ∀ {x : K}, x ≠ 0 → bit x (-x) = 0
namespace SteinbergSign
variable (H : SteinbergSign K)
theorem sum_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul]
  rw [show (2:ZMod 2)=0 by decide,zero_mul]
theorem right_mul {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    H.bit x (y*z) = H.bit x y + H.bit x z := by
  rw [H.symmetric hx (mul_ne_zero hy hz), H.left_mul hy hz hx,
    H.symmetric hy hx, H.symmetric hz hx]
theorem right_one {x : K} (hx : x ≠ 0) : H.bit x 1 = 0 := by
  have h := H.right_mul hx (one_ne_zero : (1:K) ≠ 0) (one_ne_zero : (1:K) ≠ 0)
  simpa only [one_mul,sum_self] using h
theorem right_inv {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    H.bit x y⁻¹ = H.bit x y := by
  have h := H.right_mul hx hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy,H.right_one hx] at h
  calc
    _ = H.bit x y⁻¹ + (H.bit x y + H.bit x y) := by rw [sum_self,add_zero]
    _ = H.bit x y + (H.bit x y + H.bit x y⁻¹) := by abel
    _ = H.bit x y := by rw [← h,add_zero]
theorem left_inv {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    H.bit x⁻¹ y = H.bit x y := by
  rw [H.symmetric (inv_ne_zero hx) hy, H.right_inv hy hx, H.symmetric hy hx]
theorem right_div {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    H.bit x (y/z) = H.bit x y + H.bit x z := by
  rw [div_eq_mul_inv,H.right_mul hx hy (inv_ne_zero hz), H.right_inv hx hz]
theorem left_div {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    H.bit (x/y) z = H.bit x z + H.bit y z := by
  rw [div_eq_mul_inv,H.left_mul hx (inv_ne_zero hy) hz, H.left_inv hy hz]
theorem left_sq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    H.bit (x^2) y = 0 := by rw [pow_two,H.left_mul hx hx hy,sum_self]
theorem diagonal {x : K} (hx : x ≠ 0) : H.bit x x = H.bit x (-1) := by
  have h := H.right_mul hx (neg_ne_zero.mpr one_ne_zero) hx
  rw [neg_one_mul,H.neg_self hx] at h
  calc
    _ = H.bit x x + (H.bit x (-1) + H.bit x (-1)) := by rw [sum_self,add_zero]
    _ = H.bit x (-1) + (H.bit x (-1) + H.bit x x) := by abel
    _ = H.bit x (-1) := by rw [← h,add_zero]
theorem linear {a d k : K} (hd : d ≠ 0) (hk : k ≠ 0) (hkd : k ≠ d)
    (hA : 1-d*a ≠ 0) (hB : 1-k*a ≠ 0) :
    H.bit (1-d*a) (1-k*a) =
      H.bit (1-d*a) (1-k/d) + H.bit (1-d/k) (1-k*a) := by
  let A := 1-d*a
  let B := 1-k*a
  let S := 1-d/k
  let T := 1-k/d
  have hS : S ≠ 0 := by
    intro hh
    apply hkd
    dsimp [S] at hh
    have h : d/k=1 := by linear_combination -hh
    exact (one_mul k).symm.trans ((div_eq_iff hk).mp h).symm
  have hT : T ≠ 0 := by
    intro hh
    apply hkd
    dsimp [T] at hh
    have h : k/d=1 := by linear_combination -hh
    simpa using (div_eq_iff hd).mp h
  have hab : A/S + B/T = 1 := by
    dsimp [A,B,S,T]
    field_simp [hd,hk,sub_ne_zero.mpr hkd,sub_ne_zero.mpr (Ne.symm hkd)]
    <;> ring
  have hAT : A/S ≠ 0 := div_ne_zero hA hS
  have hBT : B/T ≠ 0 := div_ne_zero hB hT
  have hrel : 1 - A/S = B/T := by linear_combination -hab
  have hh := H.steinberg hAT (fun hh => hBT (by rw [←hrel,hh,sub_self]))
  rw [hrel,H.left_div hA hS hBT,H.right_div hA hB hT,
    H.right_div hS hB hT] at hh
  have hd0 : d/k ≠ 0 := div_ne_zero hd hk
  have hS1 : S ≠ 1 := by dsimp [S]; intro h; apply hd0; linear_combination -h
  have hST : H.bit S T = 0 := by
    have hV : T = (-S) / (1-S) := by
      have h : 1-S = d/k := by dsimp [S]; ring
      rw [h]
      dsimp [S,T]
      field_simp [hd,hk]
      <;> ring
    rw [hV, H.right_div hS (neg_ne_zero.mpr hS) (sub_ne_zero.mpr (Ne.symm hS1)),
      H.neg_self hS, H.steinberg hS hS1, add_zero]
  rw [hST,add_zero] at hh
  change H.bit A B = H.bit A T + H.bit S B
  calc
    _ = (H.bit A B + H.bit A T + H.bit S B) +
        (H.bit A T + H.bit S B) := by
      calc
        _ = H.bit A B + ((H.bit A T + H.bit S B) + (H.bit A T + H.bit S B)) := by rw [sum_self,add_zero]
        _ = _ := by abel
    _ = _ := by rw [hh,zero_add]
theorem integral_linear {a d x y : K} (hd : d ≠ 0) (hy : y ≠ 0)
    (hM : y+d*x ≠ 0) (hA : 1-d*a ≠ 0) (hB : x+y*a ≠ 0) :
    H.bit (1-d*a) (x+y*a) =
      H.bit (y/(y+d*x)) (d/(y+d*x)) +
      H.bit (y/(y+d*x)) (x+y*a) +
      H.bit (1-d*a) (d/(y+d*x)) := by
  let A := 1-d*a
  let B := x+y*a
  let c := y/(y+d*x)
  let D := d/(y+d*x)
  have hc : c ≠ 0 := div_ne_zero hy hM
  have hD : D ≠ 0 := div_ne_zero hd hM
  have hSum : c*A+D*B=1 := by
    dsimp [c,D,A,B]
    field_simp [hM]
    ring
  have hSum' : 1-c*A=D*B := by linear_combination -hSum
  have h1 : c*A ≠ 1 := fun h =>
    (mul_ne_zero hD hB) (by rw [← hSum', h, sub_self])
  have h := H.steinberg (mul_ne_zero hc hA) h1
  rw [hSum',H.left_mul hc hA (mul_ne_zero hD hB),
    H.right_mul hc hD hB,H.right_mul hA hD hB] at h
  change H.bit A B = H.bit c D + H.bit c B + H.bit A D
  let S := H.bit c D + H.bit c B + H.bit A D
  have he : S+H.bit A B=0 := by simpa only [S,add_assoc] using h
  calc
    _ = (S+S) + H.bit A B := by rw [sum_self,zero_add]
    _ = S + (S+H.bit A B) := add_assoc _ _ _
    _ = S := by rw [he,add_zero]
theorem quadratic {a x y w : K} (ha : a^3=2) (d : K)
    (hD : d ≠ 0) (hz : x+y*a+w*a^2 ≠ 0) (hq : y-w*a ≠ 0) :
    H.bit d (x+y*a+w*a^2) =
      H.bit d (x*y-2*w^2+(y^2-x*w)*a) + H.bit d (y-w*a) := by
  have hm : (x+y*a+w*a^2)*(y-w*a) = x*y-2*w^2+(y^2-x*w)*a := by
    linear_combination -w^2*ha
  rw [← hm,H.right_mul hD hz hq]
  simp only [add_assoc,sum_self,add_zero]
end SteinbergSign
end FctCube10.CubicQR
end
section
-- C10CubicRealEmbedding
namespace FctCube10.CubicQR
open FctCube10.PureCubic Polynomial
noncomputable section
def rootReal : ℝ := (2:ℝ) ^ ((1:ℝ)/3)
theorem rootReal_pow : rootReal^3=2 := by
  unfold rootReal
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num
theorem FQ_eval_real : FQ.eval₂ (algebraMap ℚ ℝ) rootReal = 0 := by
  unfold FQ F
  simp [rootReal_pow]
def realEmbedding : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) rootReal FQ_eval_real
theorem realEmbedding_a : realEmbedding a=rootReal := by
  unfold realEmbedding a
  exact AdjoinRoot.lift_root FQ_eval_real
end
end FctCube10.CubicQR
end
section
-- C10CubicS2Mod4
namespace FctCube10.CubicQR.S2Residue
abbrev Coeff := ZMod 4 × ZMod 4 × ZMod 4
def times (f g : Coeff) : Coeff :=
  (f.1*g.1+2*(f.2.1*g.2.2+f.2.2*g.2.1),
   f.1*g.2.1+f.2.1*g.1+2*f.2.2*g.2.2,
   f.1*g.2.2+f.2.1*g.2.1+f.2.2*g.1)
def minus (f g : Coeff) : Coeff :=
  (f.1-g.1,f.2.1-g.2.1,f.2.2-g.2.2)
def timesInt (u : ZMod 4) (f : Coeff) : Coeff :=
  (u*f.1,u*f.2.1,u*f.2.2)
def pow5 (f : Coeff) : Coeff := times (times (times f f) (times f f)) f
def pow8 (f : Coeff) : Coeff :=
  let f2 := times f f
  let f4 := times f2 f2
  times f4 f4
def proj (z : ZMod 4) (α : Coeff) : Coeff := timesInt z (times (2,3,3) (pow5 α))
def first (z : ZMod 4) (α : Coeff) : Coeff := minus (proj z α) (pow8 α)
def second (z : ZMod 4) (α : Coeff) : Coeff := minus (proj z α) (times (3,3,0) (pow8 α))
def row₁ (q : ZMod 4) : Coeff :=
  if q=0 then (3,1,1) else if q=1 then (1,3,0) else if q=2 then (3,1,3) else (1,3,2)
def row₂ (q : ZMod 4) : Coeff :=
  if q=0 then (1,2,1) else if q=1 then (3,0,0) else if q=2 then (1,2,3) else (3,0,2)
def test (u v z i j k : ZMod 4) : Prop :=
  u.val % 2 = 1 →
  u^3-2*v^3=z^5 →
  times (1,2,1) (pow5 (i,j,k))=(u,-v,0) →
  first z (i,j,k) = row₁ (u*v) ∧ second z (i,j,k) = row₂ (u*v) ∧
    pow8 (i,j,k)=(1,0,0)
instance testDecidable (u v z i j k : ZMod 4) : Decidable (test u v z i j k) := by
  unfold test
  infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem checked (u v z i j k : ZMod 4) : test u v z i j k := by
  revert u v z i j k
  decide +kernel
def eps (u : ZMod 4) : ZMod 2 := if u=3 then 1 else 0
def notZero (u : ZMod 4) : ZMod 2 := if u=0 then 0 else 1
def eBit (f : Coeff) : ZMod 2 :=
  let x := f.1
  let y := f.2.1
  let w := f.2.2
  eps (x*y-2*w^2) + notZero (y^2-x*w) + eps y + notZero w
theorem common_bits : ∀ q : ZMod 4,
    (row₁ q).1.val % 2 = 1 ∧
    (row₁ q).2.1.val % 2 = 1 ∧
    (times (row₁ q) (row₂ q)).1.val % 2 = 1 ∧
    (times (row₁ q) (row₂ q)).2.1.val % 2 = 1 ∧
    eBit (times (row₁ q) (row₂ q)) = 0 := by decide +kernel
end FctCube10.CubicQR.S2Residue
end
section
-- C10ProjectionFive
open FctCube10.PureCubic
namespace FctCube10.PureCubic.Five
def SpecializedCut (s:ℤ) : Prop :=
  ∀ {u v z:ℤ} {α:K}, u≠0 → v≠0 → IsCoprime u v → u % 2=1 →
    ¬(3:ℤ)∣z → u^3-2*v^3=z^5 → α≠0 → (u:K)-(v:K)*a=eps s*α^5 → z.natAbs≤1
theorem even_of_five_specialized
    (hm2 : SpecializedCut (-2)) (hm1 : SpecializedCut (-1)) (h0 : SpecializedCut 0)
    (h1 : SpecializedCut 1) (h2 : SpecializedCut 2) : TwistedEven := by
  intro u v z hu hv hc ho hz he
  obtain ⟨s,α,hl,hr,hα,ee⟩ := extract hc ho hz he
  interval_cases s
  · exact hm2 hu hv hc ho hz he hα ee
  · exact hm1 hu hv hc ho hz he hα ee
  · exact h0 hu hv hc ho hz he hα ee
  · exact h1 hu hv hc ho hz he hα ee
  · exact h2 hu hv hc ho hz he hα ee
end FctCube10.PureCubic.Five
end
section
-- C10RationalJacobi
namespace FctCube10.CubicQR.Rational
def sign (n : ℕ) (b : Bool) : ℤ := if b then -(n:ℤ) else n
def oddBit (n : ℕ) (b : Bool) : Prop := if b then n % 4 = 1 else n % 4 = 3
instance (n : ℕ) (b : Bool) : Decidable (oddBit n b) := by unfold oddBit; infer_instance
theorem neg_one_at {n : ℕ} (hn : n % 2=1) :
    jacobiSym (-1) n = if n % 4=3 then -1 else 1 := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hn)]
  rcases Nat.odd_mod_four_iff.mp hn with h|h
  · simp [h, ZMod.χ₄_nat_one_mod_four h]
  · simp [h, ZMod.χ₄_nat_three_mod_four h]
theorem two_at {n : ℕ} (hn : n % 2=1) :
    jacobiSym 2 n = if n % 8=3 ∨ n % 8=5 then -1 else 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hn), ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [if_neg (by omega : ¬ n % 2 = 0)]
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases h with h|h|h|h <;> norm_num [h]
theorem odd_positive {m n : ℕ} (hm : m % 2=1) (hn : n % 2=1) (hc : m.Coprime n) :
    jacobiSym (m:ℤ) n * jacobiSym (n:ℤ) m =
      if m % 4=3 ∧ n % 4=3 then -1 else 1 := by
  have hnm : (n:ℤ).gcd (m:ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hc.symm
  have hs : jacobiSym (n:ℤ) m * jacobiSym (n:ℤ) m = 1 := by
    rw [← pow_two]
    exact jacobiSym.sq_one hnm
  rw [← jacobiSym.quadratic_reciprocity_if hm hn]
  split
  · rw [neg_mul,hs]
  · exact hs
theorem odd_signed {m n : ℕ} (hm : m % 2=1) (hn : n % 2=1) (hc : m.Coprime n)
    (s t : Bool) :
    jacobiSym (sign m s) n * jacobiSym (sign n t) m * (if s && t then -1 else 1) =
      if oddBit m s ∧ oddBit n t then -1 else 1 := by
  have h := odd_positive hm hn hc
  have neg_mul_sign (a b : ℕ) :
      jacobiSym (-(a:ℤ)) b = jacobiSym (-1) b * jacobiSym (a:ℤ) b := by
    rw [← jacobiSym.mul_left,neg_one_mul]
  cases s <;> cases t <;>
    simp only [sign,oddBit,Bool.false_and,Bool.true_and,Bool.false_eq_true,
      ↓reduceIte,neg_mul_sign,neg_one_at hm,neg_one_at hn]
  · simpa using h
  all_goals
    rcases Nat.odd_mod_four_iff.mp hm with hma|hma <;>
      rcases Nat.odd_mod_four_iff.mp hn with hna|hna <;>
      norm_num [hma,hna] at h ⊢ <;>
      first | exact h | linear_combination h | linear_combination -h
def phase (b : Bool) : ℤ := if b then -1 else 1
theorem phase_mul (s t : Bool) : phase s * phase t = phase (s ^^ t) := by
  cases s <;> cases t <;> decide
def omegaBit (n : ℕ) : Bool := decide (n % 8=3 ∨ n % 8=5)
theorem two_at_phase {n : ℕ} (hn : n % 2=1) :
    jacobiSym 2 n = phase (omegaBit n) := by
  rw [two_at hn]
  by_cases h : n % 8=3 ∨ n % 8=5 <;> simp [phase,omegaBit,h]
theorem odd_signed_phase {m n : ℕ} (hm : m % 2=1) (hn : n % 2=1) (hc : m.Coprime n)
    (s t : Bool) :
    jacobiSym (sign m s) n * jacobiSym (sign n t) m * (if s && t then -1 else 1) =
      phase (decide (oddBit m s ∧ oddBit n t)) := by
  rw [odd_signed hm hn hc]
  by_cases h : oddBit m s ∧ oddBit n t <;> simp [h,phase]
theorem weighted_jacobi {m n : ℕ} (hm : m % 2=1) (hn : n % 2=1) (hc : m.Coprime n)
    (s t i j : Bool) :
    jacobiSym (sign m s) n * jacobiSym (sign n t) m * (if s && t then -1 else 1) *
      (if i then jacobiSym 2 n else 1) * (if j then jacobiSym 2 m else 1) =
    phase ((decide (oddBit m s ∧ oddBit n t) ^^ (i && omegaBit n)) ^^ (j && omegaBit m)) := by
  rw [odd_signed_phase hm hn hc, two_at_phase hn, two_at_phase hm]
  have hI : (if i then phase (omegaBit n) else 1) = phase (i && omegaBit n) := by
    cases i <;> rfl
  have hJ : (if j then phase (omegaBit m) else 1) = phase (j && omegaBit m) := by
    cases j <;> rfl
  rw [hI,hJ,phase_mul,phase_mul]
end FctCube10.CubicQR.Rational
end
section
-- C10CubicM1Base
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1000000 in
def t : K := 6+5*a+4*a^2
set_option maxHeartbeats 1000000 in
def c (z : ℤ) (α : K) : K := a*(1-a)*z/α^3
set_option maxHeartbeats 1000000 in
def b1 : K := a^2-1
set_option maxHeartbeats 1000000 in
def b2 : K := 1-a
set_option maxHeartbeats 1000000 in
def D (b : K) : K := -3*(1-t*b^5)
set_option maxHeartbeats 1000000 in
def w (u v : ℤ) : K := ((u:K)+v*a)/(u-v*a)
set_option maxHeartbeats 1000000 in
def r1 (z : ℤ) (α : K) : K := c z α-b1
set_option maxHeartbeats 1000000 in
def r2 (z : ℤ) (α : K) : K := c z α-b2
set_option maxHeartbeats 1000000 in
theorem t_spec : t*(1-a)^2=a := by
  unfold t
  linear_combination (4*a-3)*a_relation
set_option maxHeartbeats 1000000 in
theorem t_unit : t ≠ 0 := by
  intro h
  have ha := t_spec
  rw [h,zero_mul] at ha
  have h0 := a_relation
  rw [← ha] at h0
  norm_num at h0
set_option maxHeartbeats 1000000 in
theorem d1 : D b1=(1-a)*(1-2*a)^3 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (show 1-a≠0 by rw [← eps_one];exact eps_ne 1))
  unfold D b1
  have ts := t_spec
  rw [show -3*(1-t*(a^2-1)^5)*(1-a)^2 =
    -3*((1-a)^2-(t*(1-a)^2)*(a^2-1)^5) by ring,ts]
  linear_combination (3*a^8-15*a^6+6*a^5+30*a^4-38*a^3+18*a^2-6*a+2)*a_relation
set_option maxHeartbeats 1000000 in
theorem d2 : D b2=(1-a)*(1+a)^2*(1-2*a)^2 := by
  unfold D b2
  rw [show t*(1-a)^5=(t*(1-a)^2)*(1-a)^3 by ring,t_spec]
  linear_combination (4*a^2-3*a+2)*a_relation
set_option maxHeartbeats 1000000 in
theorem fifth_eq {u v : ℤ} {α : K} (ee : (u:K)-v*a=eps (-1)*α^5) :
    α^5=(1-a)*(u-v*a) := by
  rw [ee,← eps_one,← mul_assoc,← eps_add]
  norm_num [eps_zero]
set_option maxHeartbeats 1000000 in
theorem denom {u v : ℤ} {α : K} (hα : α≠0)
    (ee : (u:K)-v*a=eps (-1)*α^5) : (u:K)-v*a ≠ 0 := by
  rw [ee]
  exact mul_ne_zero (eps_ne _) (pow_ne_zero _ hα)
set_option maxHeartbeats 1000000 in
theorem c_spec {u v z : ℤ} {α : K} (he : u^3-2*v^3=z^5) (hα : α≠0)
    (ee : (u:K)-v*a=eps (-1)*α^5) :
    t*(c z α)^5=1+3*(w u v)^2 := by
  have h1 : (1-a:K) ≠ 0 := by rw [← eps_one]; exact eps_ne 1
  have h2 := denom hα ee
  have h3 : (u:K)^3-2*v^3=z^5 := by exact_mod_cast he
  have ht : t*(c z α)^5=4*z^5/((u:K)-v*a)^3 := by
    unfold c
    rw [div_pow,show (α^3)^5=(α^5)^3 by ring,fifth_eq ee,mul_pow (1-a),mul_pow,mul_pow]
    have h4 : t*a^5*(1-a)^5=4*(1-a)^3 := by
      rw [show t*a^5*(1-a)^5=(t*(1-a)^2)*a^5*(1-a)^3 by ring,t_spec]
      rw [show a*a^5=(a^3)^2 by ring,sub_eq_zero.mp a_relation]
      ring
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc,h4]
    field_simp
  rw [ht,← h3]
  unfold w
  field_simp
  linear_combination 4*(v:K)^3*a_relation
set_option maxHeartbeats 1000000 in
theorem square_eq {u v z : ℤ} {α : K} (he : u^3-2*v^3=z^5) (hα : α≠0)
    (ee : (u:K)-v*a=eps (-1)*α^5) :
    D (c z α)=(3*w u v)^2 := by
  unfold D
  rw [c_spec he hα ee]
  ring
set_option maxHeartbeats 1000000 in
theorem disks {u v : ℤ} {α : K} (hc:IsCoprime u v)
    (ee : (u:K)-v*a=eps (-1)*α^5) :
    ((u:ZMod 25)=2*v ∨ (u:ZMod 25)=5*v) ∧ (v:ZMod 5) ≠ 0 := by
  have h : (u:ZMod 25)=2*v ∨ (u:ZMod 25)=5*v := by
    simpa [disk] using disks_of_extract (s:=-1) (by decide) (by decide) ee
  refine ⟨h,?_⟩
  intro hv
  let ρ : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) _
  have hu : (u:ZMod 5)=0 := by
    rcases h with h|h <;> simpa [hv] using congrArg ρ h
  obtain ⟨i,j,hij⟩ := hc
  have hf := congrArg (Int.castRingHom (ZMod 5)) hij
  simp [hu,hv] at hf
  exact (by decide : (0:ZMod 5) ≠ 1) hf
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusReal
open FctCube10.PureCubic NumberField IsDedekindDomain
namespace FctCube10.CubicQR.S2
noncomputable section
set_option maxHeartbeats 1500000 in
theorem real_signs (σ:K →+* ℝ) {u v z:ℤ} {α:K}
    (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    σ (D b1)<0 ∧ σ (c z α-b1)<0 ∧ 0<σ (D b2) := by
  have ha : 0<σ a := by
    have h := congrArg σ (sub_eq_zero.mp a_relation)
    rw [map_pow,map_ofNat] at h
    by_contra! hneg
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (σ a)) hneg
    rw [←pow_succ,h] at hn
    norm_num at hn
  have ht : σ t<0 := by
    rw [t,map_sub,map_sub,map_neg,map_ofNat,map_pow]
    nlinarith [sq_nonneg (σ a)]
  have hc : σ (c z α)<0 := by
    have h := congrArg σ (point eq hα hee)
    rw [map_sub,map_one,map_mul,map_pow,map_mul,map_ofNat,map_pow] at h
    by_contra! hneg
    have hn := mul_nonpos_of_nonpos_of_nonneg ht.le (pow_nonneg hneg 5)
    nlinarith [sq_nonneg (σ (((u:K)+v*a)/q u v))]
  refine ⟨?_,?_,?_⟩
  · rw [fixed_one,map_sub,map_sub,map_neg,map_mul,map_mul,map_ofNat,map_ofNat,map_pow]
    nlinarith
  · rw [map_sub,b1,map_one];linarith
  · rw [fixed_two_unit,map_mul,map_pow,map_ofNat,E₀,map_add,map_add,map_one,map_pow]
    positivity
set_option maxHeartbeats 1500000 in
theorem scaled_c {u v z:ℤ} {α:K} (eq:u^3-2*v^3=z^5) (hα:α≠0)
    (hee:q u v=eps 2*α^5) :
    c z α ^ 5 * q u v ^ 3=a^5*(1-a)*(z:K)^5 := by
  rw [c,mul_pow,mul_assoc,x_relation eq hα hee,show (u:K)^3-2*(v:K)^3=z^5 by exact_mod_cast eq,
      ←mul_assoc,show (6:ℕ)=5+1 by decide,pow_succ (1-a),←mul_assoc,←mul_pow,t_e]
set_option maxHeartbeats 1500000 in
def p : 𝓞 K := A^2-A-1
set_option maxHeartbeats 1500000 in
def p' : 𝓞 K := -2*A^2-A-3
set_option maxHeartbeats 1500000 in
theorem p_prod : p*p'=5 := by
  unfold p p'
  linear_combination (1-2*A)*A_relation
set_option maxHeartbeats 1500000 in
theorem p_norm : Ideal.absNorm (Ideal.span {p})=5 := by
  have hn := norm_z (-1) (-1) 1
  rw [Ideal.absNorm_span_singleton,p, show A^2-A-1=
    ((-1:ℤ):𝓞 K)+((-1:ℤ):𝓞 K)*A+((1:ℤ):𝓞 K)*A^2 by push_cast; ring,hn]
  decide
set_option maxHeartbeats 1500000 in
theorem p'_norm : Ideal.absNorm (Ideal.span {p'})=25 := by
  have hn := norm_z (-3) (-1) (-2)
  rw [Ideal.absNorm_span_singleton,p', show -2*A^2-A-3=
    ((-3:ℤ):𝓞 K)+((-1:ℤ):𝓞 K)*A+((-2:ℤ):𝓞 K)*A^2 by push_cast; ring,hn]
  decide
set_option maxHeartbeats 1500000 in
theorem p_prime : Prime p :=
  Ideal.prime_of_irreducible_absNorm_span (by rw [p_norm];exact (Nat.prime_iff.mp (by decide)).irreducible)
end
end FctCube10.CubicQR.S2
end
section
-- C10CubicNormReduction
namespace FctCube10.CubicQR
open FctCube10.PureCubic
theorem SteinbergSign.right_cube {K : Type*} [Field K] (H : SteinbergSign K)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    H.bit x (y^3) = H.bit x y := by
  rw [show (3:ℕ)=2+1 by decide,pow_add,pow_one,
    H.right_mul hx (pow_ne_zero _ hy) hy,
    H.symmetric hx (pow_ne_zero _ hy),H.left_sq hy hx,zero_add]
theorem linear_qr_reduction (H : SteinbergSign K) (h : SteinbergSign ℚ)
    {x y d : ℚ} (hd:d≠0) (hy:y≠0) (hM:y+d*x≠0)
    (hA:1-(d:K)*a≠0) (hB:(x:K)+(y:K)*a≠0)
    (hN_A:Algebra.norm ℚ (1-(d:K)*a) ≠ 0)
    (hN_B:Algebra.norm ℚ ((x:K)+(y:K)*a) ≠ 0)
    (project_A : ∀ {q:ℚ}, q≠0 →
      H.bit (q:K) (1-(d:K)*a) = h.bit q (Algebra.norm ℚ (1-(d:K)*a)))
    (project_B : ∀ {q:ℚ}, q≠0 →
      H.bit (q:K) ((x:K)+(y:K)*a) = h.bit q (Algebra.norm ℚ ((x:K)+(y:K)*a)))
    (project_rat : ∀ {q r:ℚ}, q≠0 → r≠0 → H.bit (q:K) (r:K) = h.bit q r) :
    let m := y+d*x
    let n := Algebra.norm ℚ ((x:K)+(y:K)*a)
    let A := Algebra.norm ℚ (1-(d:K)*a)
    H.bit (1-(d:K)*a) ((x:K)+(y:K)*a) =
      h.bit y (d*n) + h.bit d A + h.bit m (-y*d*n*A) := by
  intro m n A
  have hcast (q:ℚ) (hq:q≠0) : (q:K)≠0 := by exact_mod_cast hq
  have hm : m≠0 := hM
  have hnc : n≠0 := hN_B
  have hac : A≠0 := hN_A
  have hc : y/m≠0 := div_ne_zero hy hm
  have hb : d/m≠0 := div_ne_zero hd hm
  have hh := H.integral_linear (hcast d hd) (hcast y hy)
    (show (y:K)+(d:K)*(x:K)≠0 by exact_mod_cast hm) hA hB
  push_cast at hh ⊢
  rw [show (y:K) / ((y:K)+(d:K)*(x:K)) = ((y/m:ℚ):K) by unfold m; push_cast; rfl,
      show (d:K) / ((y:K)+(d:K)*(x:K)) = ((d/m:ℚ):K) by unfold m; push_cast; rfl,
      project_rat hc hb,project_B hc,H.symmetric hA (hcast _ hb),project_A hb] at hh
  change H.bit (1-(d:K)*a) ((x:K)+(y:K)*a) =
    h.bit (y/m) (d/m) + h.bit (y/m) n + h.bit (d/m) A at hh
  rw [hh,h.left_div hy hm hb,h.right_div hy hd hm,h.right_div hm hd hm,
    h.left_div hy hm hnc,h.left_div hd hm hac,
    h.right_mul hy hd hnc,h.diagonal hm,
    show (-y*d*n*A) = ((-1)*y*d*n)*A by ring,
    h.right_mul hm (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (-1:ℚ)≠0) hy) hd) hnc) hac,
    h.right_mul hm (mul_ne_zero (mul_ne_zero (by decide : (-1:ℚ)≠0) hy) hd) hnc,
    h.right_mul hm (mul_ne_zero (by decide : (-1:ℚ)≠0) hy) hd,
    h.right_mul hm (by decide : (-1:ℚ)≠0) hy,h.symmetric hy hm]
  abel
end FctCube10.CubicQR
end
section
-- C10CubicSignJoin
namespace FctCube10.CubicQR
variable {K : Type*} [Field K] (H : SteinbergSign K)
theorem odd_sign_join {e L D₁ D₂ q₁ q₂ s₁ s₂ R₁ R₂ : K}
    (he : e ≠ 0) (hL : L ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0)
    (hD₁ : D₁=(q₁*s₁^2)*(e*L)) (hD₂ : D₂=(q₂*s₂^2)*e)
    (hQ₁ : H.bit q₁ R₁=0) (hQ₂ : H.bit q₂ R₂=0) :
    H.bit D₁ R₁ + H.bit D₂ R₂ = H.bit e (R₁*R₂) + H.bit L R₁ := by
  rw [hD₁,hD₂,H.left_mul (mul_ne_zero hq₁ (pow_ne_zero _ hs₁))
      (mul_ne_zero he hL) hR₁,H.left_mul (mul_ne_zero hq₂ (pow_ne_zero _ hs₂)) he hR₂,
    H.left_mul hq₁ (pow_ne_zero _ hs₁) hR₁,H.left_mul hq₂ (pow_ne_zero _ hs₂) hR₂,
    H.left_mul he hL hR₁,H.left_sq hs₁ hR₁,H.left_sq hs₂ hR₂,
    H.right_mul he hR₁ hR₂,hQ₁,hQ₂]
  abel
theorem odd_sign_contradiction {e L D₁ D₂ q₁ q₂ s₁ s₂ R₁ R₂ : K}
    (he : e ≠ 0) (hL : L ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0)
    (hD₁ : D₁=(q₁*s₁^2)*(e*L)) (hD₂ : D₂=(q₂*s₂^2)*e)
    (hQ₁ : H.bit q₁ R₁=0) (hQ₂ : H.bit q₂ R₂=0)
    (hforce : H.bit D₁ R₁ + H.bit D₂ R₂=0)
    (hc : H.bit e (R₁*R₂)=0) (hLbit : H.bit L R₁=1) : False := by
  have h := odd_sign_join H he hL hq₁ hq₂ hs₁ hs₂ hR₁ hR₂ hD₁ hD₂ hQ₁ hQ₂
  rw [hforce,hc,hLbit,zero_add] at h
  exact zero_ne_one h
theorem scale_arg_sq {d r s : K} (hd : d ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    H.bit d (s^2*r) = H.bit d r := by
  rw [H.right_mul hd (pow_ne_zero _ hs) hr,H.symmetric hd (pow_ne_zero _ hs),
    H.left_sq hs hd,zero_add]
end FctCube10.CubicQR
end
section
-- C10CubicTameBase
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame
variable {K : Type} [Field K] [NumberField K]
variable (P : HeightOneSpectrum (𝓞 K)) {x y z : K}
def ord (x:K) : ℤ := -WithZero.log (P.valuation K x)
theorem ord_mul (hx:x≠0) (hy:y≠0) : ord P (x*y)=ord P x+ord P y := by
  unfold ord
  rw [map_mul,log_mul ((map_ne_zero (P.valuation K)).mpr hx) ((map_ne_zero (P.valuation K)).mpr hy)]
  omega
theorem ord_pow (x:K) (n:ℕ) : ord P (x^n)=n*ord P x := by
  unfold ord
  rw [map_pow,log_pow,nsmul_eq_mul]
  ring
theorem ord_zpow (x:K) (n:ℤ) : ord P (x^n)=n*ord P x := by
  unfold ord
  rw [map_zpow₀,log_zpow,smul_eq_mul]
  ring
theorem ord_inv (x:K) : ord P x⁻¹ = - ord P x := by
  unfold ord
  rw [map_inv₀,log_inv]
theorem ord_div (hx:x≠0) (hy:y≠0) : ord P (x/y)=ord P x-ord P y := by
  rw [div_eq_mul_inv,ord_mul P hx (inv_ne_zero hy),ord_inv,sub_eq_add_neg]
theorem ord_neg (x:K) : ord P (-x)=ord P x := by
  unfold ord
  rw [Valuation.map_neg]
theorem ord_pos (hx:x≠0) : 0<ord P x ↔ P.valuation K x<1 := by
  rw [ord,neg_pos,← log_lt_log ((map_ne_zero (P.valuation K)).mpr hx) one_ne_zero,log_one]
theorem ord_nonneg (hx:x≠0) : 0≤ord P x ↔ P.valuation K x≤1 := by
  rw [ord,neg_nonneg,← log_le_log ((map_ne_zero (P.valuation K)).mpr hx) one_ne_zero,log_one]
theorem ord_zero (hx:x≠0) : ord P x=0 ↔ P.valuation K x=1 := by
  rw [le_antisymm_iff, ← not_lt,ord_pos P hx,ord_nonneg P hx,not_lt, and_comm,← le_antisymm_iff]
def rep (x:K) : 𝓞 K :=
  if hx:P.valuation K x ≤ 1 then (P.exists_valuation_sub_lt_of_integer hx 1).choose else 0
def red (x:K) : 𝓞 K ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal (rep P x)
theorem rep_approx (hx:P.valuation K x ≤ 1) : P.valuation K ((rep P x : K) - x) < 1 := by
  rw [rep,dite_eq_left hx]
  exact (P.exists_valuation_sub_lt_of_integer hx 1).choose_spec
theorem red_approx (hx:P.valuation K x ≤ 1) (a:𝓞 K) (ha:P.valuation K ((a:K)-x)<1) :
    red P x = Ideal.Quotient.mk P.asIdeal a := by
  rw [red,Ideal.Quotient.eq,←P.valuation_lt_one_iff_mem (K:=K)]
  change P.valuation K ((rep P x:K)-(a:K))<1
  rw [←sub_sub_sub_cancel_right _ _ x]
  exact (Valuation.map_sub ..).trans_lt (max_lt (rep_approx P hx) ha)
theorem red_int (a:𝓞 K) : red P (a:K)=Ideal.Quotient.mk P.asIdeal a :=
  red_approx P (P.valuation_le_one a) a (by simp)
@[simp] theorem red_one : red P 1=1 := by simpa using red_int P 1
@[simp] theorem red_zero : red P 0=0 := by simpa using red_int P 0
theorem red_eq_zero (hx:P.valuation K x≤1) : red P x=0 ↔ P.valuation K x<1 := by
  constructor
  · intro h
    have he := (P.valuation_lt_one_iff_mem (K:=K) (rep P x)).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have ht := (P.valuation K).map_sub (rep P x : K) (rep P x - x)
    rw [sub_sub_cancel] at ht
    exact ht.trans_lt (max_lt he (rep_approx P hx))
  · intro h
    rw [red_approx P hx 0 (by simpa using h),map_zero]
theorem red_ne_zero (hx:P.valuation K x=1) : red P x≠0 :=
  mt (red_eq_zero P hx.le).mp hx.not_lt
theorem red_add (hx:P.valuation K x≤1) (hy:P.valuation K y≤1) :
    red P (x+y)=red P x+red P y := by
  rw [red_approx P (((P.valuation K).map_add x y).trans (max_le hx hy)) (rep P x+rep P y) ?_,map_add]
  · rfl
  · change P.valuation K (((rep P x):K)+rep P y-(x+y))<1
    rw [add_sub_add_comm]
    exact (Valuation.map_add ..).trans_lt (max_lt (rep_approx P hx) (rep_approx P hy))
theorem red_sub (hx:P.valuation K x≤1) (hy:P.valuation K y≤1) :
    red P (x-y)=red P x-red P y := by
  rw [red_approx P (((P.valuation K).map_sub x y).trans (max_le hx hy)) (rep P x-rep P y) ?_,map_sub]
  · rfl
  · change P.valuation K (((rep P x):K)-rep P y-(x-y))<1
    rw [sub_sub_sub_comm]
    exact (Valuation.map_sub ..).trans_lt (max_lt (rep_approx P hx) (rep_approx P hy))
theorem red_mul (hx:P.valuation K x≤1) (hy:P.valuation K y≤1) :
    red P (x*y)=red P x*red P y := by
  have h : P.valuation K (x*y)≤1 := by rw [map_mul]; exact (mul_le_of_le_one_right zero_le hy).trans hx
  rw [red_approx P h (rep P x*rep P y) ?_,map_mul]
  · rfl
  · change P.valuation K (((rep P x):K)*rep P y-(x*y))<1
    rw [show (rep P x:K)*rep P y-x*y =
        (rep P x-x)*rep P y+x*(rep P y-y) by ring]
    apply lt_of_le_of_lt ((P.valuation K).map_add _ _) (max_lt _ _)
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (P.valuation_le_one (rep P y))).trans_lt (rep_approx P hx)
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hx).trans_lt (rep_approx P hy)
theorem red_pow (hx:P.valuation K x≤1) (n:ℕ) :
    red P (x^n)=(red P x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,red_mul P (by rw [map_pow];exact pow_le_one₀ zero_le hx) hx,ih,pow_succ]
end FctCube10.CubicQR.Tame
end
end
section
-- C10CubicS2ActualData
open NumberField FctCube10.PureCubic
namespace FctCube10.CubicQR.S2Residue
open FctCube10.PureCubic.Five
noncomputable section
def red4 (f : Tr ℤ) : Coeff := (f.1,f.2.1,f.2.2)
def pow8Z (f : Tr ℤ) : Tr ℤ :=
  let f2 := mul f f
  let f4 := mul f2 f2
  mul f4 f4
def timesZ (u : ℤ) (f : Tr ℤ) : Tr ℤ :=
  (u*f.1,u*f.2.1,u*f.2.2)
def minusZ (f g : Tr ℤ) : Tr ℤ :=
  (f.1-g.1,f.2.1-g.2.1,f.2.2-g.2.2)
def actualFirst (z : ℤ) (f : Tr ℤ) : Tr ℤ :=
  minusZ (timesZ z (mul (-2,-1,-1) (fifth f))) (pow8Z f)
def actualSecond (z : ℤ) (f : Tr ℤ) : Tr ℤ :=
  minusZ (timesZ z (mul (-2,-1,-1) (fifth f))) (mul (-1,-1,0) (pow8Z f))
theorem red4_mul (f g : Tr ℤ) : red4 (mul f g) = times (red4 f) (red4 g) := by
  simp [red4,mul,times]
theorem red4_fifth (f : Tr ℤ) : red4 (fifth f) = pow5 (red4 f) := by
  simp only [fifth,pow5,red4_mul]
theorem red4_pow8 (f : Tr ℤ) : red4 (pow8Z f) = pow8 (red4 f) := by
  simp only [pow8Z,pow8,red4_mul]
theorem red4_scale (u : ℤ) (f : Tr ℤ) :
    red4 (timesZ u f) = timesInt u (red4 f) := by simp [red4,timesZ,timesInt]
theorem red4_sub (f g : Tr ℤ) :
    red4 (minusZ f g) = minus (red4 f) (red4 g) := by simp [red4,minusZ,minus]
theorem eval_inj : Function.Injective ev := by
  intro f g h
  have hh := coordinates_unique A_relation (p:=f.1-g.1) (q:=f.2.1-g.2.1) (r:=f.2.2-g.2.2)
    (by unfold ev at h; push_cast; linear_combination h)
  exact Prod.ext (sub_eq_zero.mp hh.1) (Prod.ext (sub_eq_zero.mp hh.2.1) (sub_eq_zero.mp hh.2.2))
theorem eval_fifth (f : Tr ℤ) : ev (fifth f) = (ev f)^5 := by
  unfold fifth
  simp only [ev_mul]
  ring
theorem eval_pow8 (f : Tr ℤ) : ev (pow8Z f) = (ev f)^8 := by
  unfold pow8Z
  simp only [ev_mul]
  ring
theorem eval_scale (u : ℤ) (f : Tr ℤ) : ev (timesZ u f) = (u:𝓞 K)*ev f := by
  unfold ev timesZ
  push_cast
  ring
theorem eval_sub (f g : Tr ℤ) : ev (minusZ f g) = ev f - ev g := by
  unfold ev minusZ
  push_cast
  ring
theorem integral_alpha {u v : ℤ} {α : K} (ee : (u:K)-(v:K)*a=FctCube10.PureCubic.eps 2*α^5) :
    IsIntegral ℤ α := by
  let q : 𝓞 K := u-v*A
  have hq : algebraMap (𝓞 K) K q = (u:K)-(v:K)*a := by
    unfold q
    rw [map_sub,map_mul,map_intCast,map_intCast]
    rfl
  have hα : α^5 = algebraMap (𝓞 K) K (q*((E^(-2:ℤ) : (𝓞 K)ˣ):𝓞 K)) := by
    rw [map_mul,hq,ee]
    change α^5 = FctCube10.PureCubic.eps 2*α^5*FctCube10.PureCubic.eps (-2)
    rw [mul_right_comm,← eps_add,show (2:ℤ)+(-2)=0 by decide,eps_zero,one_mul]
  apply IsIntegral.of_pow (n:=5) (by decide)
  rw [hα]
  exact RingOfIntegers.isIntegral_coe _
def actualT : K := -2-a-a^2
def actualR1 (z : ℤ) (α : K) : K := actualT*z*α^5-α^8
def actualR2 (z : ℤ) (α : K) : K := actualT*z*α^5-(-1-a)*α^8
theorem actual_rows {u v z : ℤ} {α : K}
    (hu : u % 2=1) (he : u^3-2*v^3=z^5) (ee : (u:K)-(v:K)*a=FctCube10.PureCubic.eps 2*α^5) :
    ∃ f g : Tr ℤ,
      actualR1 z α = (f.1:K)+f.2.1*a+f.2.2*a^2 ∧
      actualR2 z α = (g.1:K)+g.2.1*a+g.2.2*a^2 ∧
      red4 f = row₁ ((u:ZMod 4)*v) ∧ red4 g = row₂ ((u:ZMod 4)*v) := by
  let β : 𝓞 K := ⟨α,integral_alpha ee⟩
  have hA : algebraMap (𝓞 K) K A = a := rfl
  have hβα : algebraMap (𝓞 K) K β = α := rfl
  obtain ⟨i,j,k,hβ⟩ := integralCoordinates β
  let b : Tr ℤ := (i,j,k)
  have hv : ev b=β := hβ.symm
  have hmatch : mul (1,-2,1) (fifth b)=(u,-v,0) := by
    apply eval_inj
    rw [ev_mul,eval_fifth,hv]
    apply RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (ev (1,-2,1)*(β^5)) =
      algebraMap (𝓞 K) K (ev (u,-v,0))
    simp only [ev,map_mul,map_pow,map_add,map_intCast,hA,hβα]
    push_cast
    change (1+(-2)*a+1*a^2)*α^5=(u:K)+(-v)*a+0*a^2
    rw [one_mul]
    rw [show (1+(-2)*a+a^2)=(1-a)^2 by ring,
      ← show FctCube10.PureCubic.eps 2=(1-a)^2 by rw [show (2:ℤ)=1+1 by rfl,eps_add,eps_one,sq],
      ← ee]
    ring
  have hz4 := congrArg (Int.cast : ℤ → ZMod 4) he
  push_cast at hz4
  have hh := congrArg red4 hmatch
  rw [red4_mul,red4_fifth] at hh
  have he4 : times (1,2,1) (pow5 (red4 b))=((u:ZMod 4),(-v:ZMod 4),0) := by
    have htwo : (-(2:ZMod 4))=2 := by decide
    simpa [red4,htwo] using hh
  have hu4 : (u:ZMod 4).val % 2=1 := by
    have hv4 := ZMod.val_intCast (n:=4) u
    omega
  have htest := checked (u:ZMod 4) v z (i:ZMod 4) j k
  unfold test at htest
  have hb4 : red4 b=((i:ZMod 4),(j:ZMod 4),(k:ZMod 4)) := rfl
  rw [hb4] at he4
  obtain ⟨h₁,h₂,_⟩ := htest hu4 hz4 he4
  refine ⟨actualFirst z b,actualSecond z b,?_,?_,?_,?_⟩
  · change actualR1 z α = algebraMap (𝓞 K) K (ev (actualFirst z b))
    rw [actualFirst,eval_sub,eval_scale,ev_mul,eval_fifth,eval_pow8,hv]
    unfold actualR1 actualT ev
    simp only [map_sub,map_mul,map_pow,map_add,map_intCast,hA,hβα]
    push_cast
    ring
  · change actualR2 z α = algebraMap (𝓞 K) K (ev (actualSecond z b))
    rw [actualSecond,eval_sub,eval_scale,ev_mul,eval_fifth,ev_mul,eval_pow8,hv]
    unfold actualR2 actualT ev
    simp only [map_sub,map_mul,map_pow,map_add,map_intCast,hA,hβα]
    push_cast
    ring
  · rw [actualFirst,red4_sub,red4_scale,red4_mul,red4_fifth,red4_pow8,hb4]
    exact h₁
  · rw [actualSecond,red4_sub,red4_scale,red4_mul,red4_mul,red4_fifth,red4_pow8,hb4]
    exact h₂
theorem actual_bits {u v z : ℤ} {α : K}
    (hu : u % 2=1) (he : u^3-2*v^3=z^5)
    (ee : (u:K)-(v:K)*a=FctCube10.PureCubic.eps 2*α^5) :
    ∃ f g : Tr ℤ,
      actualR1 z α = (f.1:K)+f.2.1*a+f.2.2*a^2 ∧
      actualR2 z α = (g.1:K)+g.2.1*a+g.2.2*a^2 ∧
      f.1 % 2=1 ∧ f.2.1 % 2=1 ∧ (mul f g).1 % 2=1 ∧ (mul f g).2.1 % 2=1 ∧
      eBit (red4 (mul f g))=0 := by
  obtain ⟨f,g,hf,hg,hfr,hgr⟩ := actual_rows hu he ee
  have hm4 := red4_mul f g
  rw [hfr,hgr] at hm4
  obtain ⟨hfx,hfy,hmx,hmy,hbit⟩ := common_bits ((u:ZMod 4)*v)
  rw [← hfr] at hfx hfy
  rw [← hm4] at hmx hmy hbit
  refine ⟨f,g,hf,hg,?_,?_,?_,?_,hbit⟩
  · have hv := ZMod.val_intCast (n:=4) f.1
    change (f.1:ZMod 4).val % 2=1 at hfx
    omega
  · have hv := ZMod.val_intCast (n:=4) f.2.1
    change (f.2.1:ZMod 4).val % 2=1 at hfy
    omega
  · have hv := ZMod.val_intCast (n:=4) (mul f g).1
    change ((mul f g).1:ZMod 4).val % 2=1 at hmx
    omega
  · have hv := ZMod.val_intCast (n:=4) (mul f g).2.1
    change ((mul f g).2.1:ZMod 4).val % 2=1 at hmy
    omega
end
end FctCube10.CubicQR.S2Residue
end
