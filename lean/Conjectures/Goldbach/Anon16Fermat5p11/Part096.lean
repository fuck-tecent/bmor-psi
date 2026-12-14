import Conjectures.Goldbach.Anon16Fermat5p11.Part085
import Conjectures.Goldbach.Anon16Fermat5p11.Part073
import Conjectures.Goldbach.Anon16Fermat5p11.Part035
import Conjectures.Goldbach.Anon16Fermat5p11.Part092

/-! Comparison of the 31st powers of unit classes, independent of rational scaling. -/
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open F511Delta (SignEq)
local instance hirForCompare : Fact (Irreducible F511Half.f) := F511Quintic.hir
theorem ratK (r:ℚ) : (algebraMap ℚ K) r = (r:K) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) r

theorem theta_mod4 : g (res4 theta) = 0 := by
  have h := congrArg res4 theta_eq
  simpa only [g,map_add,map_sub,map_mul,map_ofNat,map_pow,map_one,map_zero] using h

theorem beta_mod4 : res4 beta = F511Delta.beta (res4 theta) := by
  have hm : beta * (theta-2) = 605 := Subtype.ext Btheta
  have h := congrArg res4 hm
  simp only [map_mul,map_sub,map_ofNat] at h
  have hd := F511Delta.beta_spec (res4 theta) theta_mod4 four_eq
  have h5 : (5:O4) = 1 := by linear_combination four_eq
  rw [h5] at hd
  apply (IsUnit.of_mul_eq_one _ hd).mul_left_cancel
  rw [hd,mul_comm,h]
  linear_combination 151*four_eq

theorem candidate_unit {e:O} (he : candidates theta e) : IsUnit e := by
  obtain ⟨a,b,_,_⟩ := F511Delta.explicit_units theta theta_eq
  have h1 := IsUnit.of_mul_eq_one _ a
  have h2 := IsUnit.of_mul_eq_one _ b
  rcases he with rfl|rfl|rfl|rfl
  · exact isUnit_one
  · exact h1
  · exact h2
  · exact h1.mul h2

theorem int_sign {a:ℤ} (ha:Odd a) : SignEq (a:O4) 1 := by
  obtain ⟨b,rfl⟩ := ha
  rcases Int.even_or_odd b with ⟨c,rfl⟩|⟨c,rfl⟩
  · left; push_cast; linear_combination c*four_eq
  · right; push_cast; linear_combination ((c:O4)+1)*four_eq

theorem int_sign_of_unit {a:ℤ} (ha : IsUnit (a:O4)) : SignEq (a:O4) 1 := by
  apply int_sign
  rw [←Int.not_even_iff_odd]
  rintro ⟨c,rfl⟩
  apply two_ne
  apply ha.mul_right_cancel
  push_cast
  linear_combination c*four_eq

theorem compare_units {a b : ℤ} {x y : O4} (hab : IsCoprime a b)
    (hx : IsUnit x) (hy : IsUnit y) (he : (a:O4)*x = (b:O4)*y) :
    SignEq x y := by
  obtain ⟨u,v,huv⟩ := hab
  have h : (u:O4)*a+v*b = 1 := by exact_mod_cast congrArg (Int.castRingHom O4) huv
  have ha : IsUnit (a:O4) := by
    apply isUnit_of_mul_isUnit_left (y:=(u:O4)*y+v*x)
    convert hy using 1
    linear_combination v*he + y*h
  have hb : IsUnit (b:O4) := by
    apply isUnit_of_mul_isUnit_left (y:=y)
    rw [←he]
    exact ha.mul hx
  rcases int_sign_of_unit ha with h1|h1 <;> rcases int_sign_of_unit hb with h2|h2 <;>
    simp only [h1,h2,neg_mul,one_mul,neg_neg,neg_eq_iff_eq_neg] at he
  · exact Or.inl he
  · exact Or.inr he
  · exact Or.inr he
  · exact Or.inl he

theorem primitive_clear {z:K} (hz : z ≠ 0) :
    ∃ (k:ℚ) (u:O), (u:K) = (k:K)*z ∧ (res4 u)^62 = 1 := by
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g:=f) z
  have hp' : AdjoinRoot.mk f (p %ₘ f) = z :=
    (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)).trans hp
  obtain ⟨k,U,_,hu,he,hd⟩ := F511Half.clear (show p %ₘ f ≠ 0 by
    intro h; rw [h,map_zero] at hp'; exact hz hp'.symm)
  refine ⟨k,aeval beta U,?_,res4_eval_pow62 hu (by
    rw [hd,←f_deg]; exact natDegree_modByMonic_lt p f_monic f_ne_one)⟩
  change algebraMap O K (aeval beta U) = _
  rw [←aeval_algebraMap_apply]
  change aeval (AdjoinRoot.root f) U = _
  rw [←aeval_map_algebraMap ℚ]
  refine (AdjoinRoot.aeval_eq _).trans ?_
  change AdjoinRoot.mk f (U.map rat) = _
  rw [he,map_mul,hp',AdjoinRoot.mk_C,←AdjoinRoot.algebraMap_eq]
  exact congrArg (· * z) (ratK k)

theorem compare_sign {e d:O} {z:K} {r:ℚ} (he:IsUnit e) (hz:z≠0)
    (h : (e:K)*z^2=(r:K)*(d:K))
    (hd : (res4 d)^62=1) : SignEq ((res4 e)^31) ((res4 d)^31) := by
  obtain ⟨k,u,hk,hu⟩ := primitive_clear hz
  let q := k^2*r
  have hq : (e:K)*(u:K)^2 = (q:K)*(d:K) := by
    rw [hk]
    unfold q; push_cast
    linear_combination (k:K)^2 * h
  have hc : IsCoprime (q.den:ℤ) q.num := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact q.reduced.symm
  have hden : ((q.den:ℤ):O)*(e*u^2) = (q.num:O)*d := by
    apply IsFractionRing.injective O K
    simp only [map_mul,map_pow,map_intCast,Int.cast_natCast]
    change (q.den:K)*((e:K)*(u:K)^2)=(q.num:K)*(d:K)
    rw [hq,←mul_assoc]
    have hn := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num q)
    simp only [map_mul,map_natCast,map_intCast,ratK] at hn
    rw [hn]
  have h4 := congrArg res4 hden
  simp only [map_mul,map_intCast,map_pow] at h4
  have hu' : IsUnit (res4 u) := IsUnit.of_mul_eq_one ((res4 u)^61)
    (by rw [←pow_succ'];exact hu)
  have hd' : IsUnit (res4 d) := IsUnit.of_mul_eq_one ((res4 d)^61)
    (by rw [←pow_succ'];exact hd)
  have h31 : (res4 e * res4 u ^ 2)^31=(res4 e)^31 := by
    rw [mul_pow,←pow_mul,hu,mul_one]
  rcases compare_units hc ((he.map res4).mul (hu'.pow 2)) hd' h4 with h'|h'
  · left; rw [←h31,h']
  · right; rw [←h31,h',Odd.neg_pow (by decide : Odd (31:ℕ))]

end F511Quintic
