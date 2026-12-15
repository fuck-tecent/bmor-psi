import Mathlib
import Conjectures.PrimeCertificateComplexity.ReducedEcppNode.ManinTwist

open Finset
open scoped Classical

noncomputable section
namespace CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def kl (ψ : AddChar K ℂ) (b : K) : ℂ :=
  ∑ x : K, if x = 0 then 0 else ψ (x + b / x)

lemma ortho (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (b : K) (hb : b ≠ 0) :
    ∑ x : K, ψ (x * b) = 0 := by
  rw [AddChar.sum_mulShift b (AddChar.IsPrimitive.of_ne_one hp)]
  simp [hb]

lemma punct (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (f : K → K)
    (hf : Function.Bijective f) (hz : f 0 = 0) :
    (∑ x : K, if x = 0 then 0 else ψ (f x)) = -1 := by
  have h : ∑ x : K, ψ (f x) = 0 :=
    (Equiv.ofBijective f hf).sum_comp ψ |>.trans (AddChar.sum_eq_zero_of_ne_one hp)
  have hsub (x : K) :
      (if x = 0 then 0 else ψ (f x)) = ψ (f x) - (if x = 0 then (1:ℂ) else 0) := by
    by_cases hx : x = 0 <;> simp [hx, hz]
  simp_rw [hsub]
  rw [sum_sub_distrib, h]
  simp

omit [DecidableEq K] in
lemma cubeDual [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) :
    ∃ k : K, k ≠ 0 ∧ ∀ x : K, ψ (x^3) = ψ (k*x) := by
  let e := frobenius K 3
  have he : Function.Bijective e := (frobeniusEquiv K 3).bijective
  have hm : Function.Bijective ψ.mulShift := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hp),
      by simp⟩
  obtain ⟨k,hk⟩ := hm.2 (ψ.compAddMonoidHom e.toAddMonoidHom)
  have hh (x : K) : ψ (e x) = ψ (k*x) := DFunLike.congr_fun hk.symm x
  refine ⟨k, ?_, hh⟩
  intro h
  apply hp
  ext x
  obtain ⟨y,rfl⟩ := he.2 x
  simp [hh, h]

lemma diffSq (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (h2 : (2:K) ≠ 0)
    (b : K) (hb : b ≠ 0) :
    (∑ x : K, ∑ y : K, ψ (b * (y^2 - x^2))) = (Fintype.card K : ℂ) := by
  let E : K × K ≃ K × K :=
    { toFun := fun p => (p.2 - p.1, p.2 + p.1)
      invFun := fun p => ((p.2 - p.1) / 2, (p.2 + p.1) / 2)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  have hr := E.sum_comp (fun p => ψ (p.2 * (p.1 * b)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hr
  change (∑ x : K, ∑ y : K, ψ ((y+x)*((y-x)*b))) =
    ∑ x : K, ∑ y : K, ψ (y * (x*b)) at hr
  simp_rw [show ∀ x y : K, b * (y^2-x^2) = (y+x)*((y-x)*b) from fun x y => by ring]
  rw [hr]
  simp_rw [fun x : K => AddChar.sum_mulShift (x*b) (AddChar.IsPrimitive.of_ne_one hp)]
  simp [hb]

lemma affineFourier [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (h2 : (2:K) ≠ 0) (k : K) (_hk : k ≠ 0) (hkψ : ∀ x : K, ψ (x^3) = ψ (k*x))
    (c t : K) (ht : t ≠ 0) :
    (∑ p : K × K, ψ (t^3 * (p.2^2 - (p.1^3+p.1^2-c^3)))) =
      (Fintype.card K : ℂ) * ψ (k*c*t+k^2/(4*t)) := by
  let u := k / (2*t^2)
  have hh (x y : K) :
      ψ (t^3 * (y^2 - (x^3+x^2-c^3))) =
        ψ (t^3 * (y^2-(x+u)^2)) * ψ (k*c*t+k^2/(4*t)) := by
    have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 h2
    rw [show t^3 * (y^2 - (x^3+x^2-c^3)) =
      t^3*(y^2-x^2) + (t*c)^3 + (t*(-x))^3 by ring]
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hkψ, hkψ,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    unfold u
    field_simp
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hh, ← Finset.sum_mul]
  apply congrArg (fun z : ℂ => z * ψ (k*c*t+k^2/(4*t)))
  exact (Equiv.sum_comp (Equiv.addRight u) (fun x => ∑ y : K, ψ (t^3 * (y^2-x^2)))).trans
    (diffSq ψ hp h2 _ (pow_ne_zero 3 ht))

def points (c : K) : Finset (K × K) :=
  univ.filter fun p => p.2^2 = p.1^3+p.1^2-c^3

lemma countIdentity [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (h2 : (2:K) ≠ 0) (k : K) (hk : k ≠ 0) (hkψ : ∀ x : K, ψ (x^3) = ψ (k*x))
    (c : K) (hc : c ≠ 0) :
    ((points c).card : ℂ) = Fintype.card K + kl ψ (k^3*c/4) := by
  let q : ℂ := Fintype.card K
  have hq : q ≠ 0 := by exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let f := fun (t : K) (p : K × K) => ψ (t^3 * (p.2^2 - (p.1^3+p.1^2-c^3)))
  have byPt (p : K × K) : ∑ t : K, f t p = if p ∈ points c then q else 0 := by
    have he := (frobeniusEquiv K 3).toEquiv.sum_comp
      (fun t : K => ψ (t * (p.2^2 - (p.1^3+p.1^2-c^3))))
    refine he.trans ?_
    rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hp)]
    simp [q, points, sub_eq_zero]
  let g := fun x : K => if x = 0 then (0 : ℂ) else ψ (x + (k^3*c/4) / x)
  have byT (t : K) : ∑ p, f t p = (if t = 0 then q*q else 0) + q * g (k*c*t) := by
    by_cases ht : t = 0
    · simp [ht, f, q, g, Fintype.card_prod, sq]
    · have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 h2
      rw [affineFourier ψ hp h2 k hk hkψ c t ht]
      have eq : k^3*c/4 / (k*c*t) = k^2/(4*t) := by field_simp
      simp [g, hk, hc, ht, eq, q]
  have he : (∑ p : K × K, ∑ t : K, f t p) = ∑ t : K, ∑ p : K × K, f t p := sum_comm
  simp_rw [byPt, byT] at he
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    sum_add_distrib, ← mul_sum] at he
  have hg : (∑ t : K, g (k*c*t)) = kl ψ (k^3*c/4) :=
    Equiv.sum_comp (Equiv.mulLeft₀ (k*c) (mul_ne_zero hk hc)) g
  rw [hg] at he
  simp only [sum_ite_eq', mem_univ, ite_true] at he
  apply mul_right_cancel₀ hq
  change _ = (q + _) * q
  rw [he]
  ring

omit [Fintype K] [DecidableEq K] in
lemma two [CharP K 3] : (2 : K) ≠ 0 := by
  have h : (3 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
  intro h2
  apply one_ne_zero (α := K)
  linear_combination h - h2

lemma hasse [CharP K 3] (c : K) (hc : c ≠ 0) :
    (((points c).card : ℝ) - Fintype.card K)^2 ≤ 4 * (Fintype.card K : ℝ) := by
  let W : WeierstrassCurve K := ⟨0, 1, 0, 0, -(c^3)⟩
  let _ : W.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have h3 : (3 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
  have he : W.Δ = c^3 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
    change -64 * (1 : K)^3 * (-(c^3)) + 16*1^2*0^2 - 64*0^3 -
      432*(-(c^3))^2 + 288*1*0*(-(c^3)) = _
    linear_combination (21*c^3 - 144*c^6) * h3
  let _ : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (he ▸ pow_ne_zero 3 hc)⟩
  have e : ↥(points c) ≃ {p : K × K // W.toAffine.Equation p.1 p.2} :=
    Equiv.subtypeEquivRight fun p => by
      simp [points, W, WeierstrassCurve.Affine.equation_iff, sub_eq_add_neg]
  have hs := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := ↥(points c)), Fintype.card_coe] at hs
  have h := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF W
  rw [WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one,
    ← hs, Nat.card_eq_fintype_card (α := K)] at h
  have h' : ((Fintype.card K : ℝ) + 1 - ((points c).card + 1 : ℝ))^2 ≤
      4 * (Fintype.card K : ℝ) := by exact_mod_cast h
  linarith

lemma klBound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (b : K) (hb : b ≠ 0) :
    ‖kl ψ b‖ ^ 2 ≤ 4 * (Fintype.card K : ℝ) := by
  obtain ⟨k,hk,hh⟩ := cubeDual ψ hp
  have h2 : (2:K) ≠ 0 := two
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 h2
  let c := 4*b/k^3
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero h4 hb) (pow_ne_zero 3 hk)
  have ha := countIdentity ψ hp h2 k hk hh c hc
  rw [show k^3*c/4 = b by unfold c; field_simp] at ha
  have e : kl ψ b = ((↑(points c).card - ↑(Fintype.card K) : ℝ) : ℂ) := by
    push_cast
    linear_combination -ha
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hasse c hc

lemma countSq [CharP K 3] (a b c : K) (ha : a ≠ 0) (z : ℂ) :
    (∑ x : K, if (a * x + b)^2 = c then z else 0) =
      ((quadraticChar K c : ℂ) + 1) * z := by
  have h2 : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  let e := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  refine (Equiv.sum_comp e (fun x => if x^2 = c then z else 0)).trans ?_
  have hh : ((univ.filter fun x : K => x^2 = c).card : ℂ) =
      (quadraticChar K c : ℂ) + 1 := by
    have h := quadraticChar_card_sqrts h2 c
    have eq : (univ.filter fun x : K => x^2 = c) = {x : K | x^2 = c}.toFinset := by
      ext; simp
    rw [eq]
    exact_mod_cast h
  rw [← sum_filter, sum_const, nsmul_eq_mul, hh]

lemma fibers (A B : K → K) (F : K → ℂ) (h : ∀ t, A t = 0 → B t ≠ 0) :
    (∑ t, if A t = 0 then 0 else F (B t / A t)) =
      ∑ w, ∑ t, if B t = w * A t then F w else 0 := by
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset K)) (f :=
    fun w t => if B t = w * A t then F w else 0)]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : A t = 0
  · simp [ht, h t ht]
  · simp_rw [← div_eq_iff ht]
    simp [ht]

lemma fibersTorus [CharP K 3] (d : K) (hd : d ≠ 0) (F : K → ℂ) :
    (∑ y : K, if y = 0 then 0 else F ((y^2 - d)/y)) =
      ∑ w : K, ((quadraticChar K (w^2+4*d) : ℂ) + 1) * F w := by
  refine (fibers id (fun y => y^2-d) F (by intro t ht; change t = 0 at ht; simp [ht,hd])).trans ?_
  refine sum_congr rfl fun w _ => ?_
  rw [← countSq 2 (-w) _ two]
  refine sum_congr rfl fun t _ => ?_
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 two
  have heq : t^2-d = w*t ↔ (2*t + -w)^2 = w^2+4*d := by
    constructor
    · intro ht
      linear_combination 4 * ht
    · intro ht
      apply mul_left_cancel₀ h4
      linear_combination ht
  simp only [id, heq]

lemma fibersPlane [CharP K 3] (d : K) (hd : d ≠ 0) (F : K → ℂ) :
    (∑ t : K, if 1-d*t^2 = 0 then 0 else F ((-4*d*t)/(1-d*t^2))) =
      (∑ w : K, ((quadraticChar K d : ℂ) * quadraticChar K (w^2+4*d) + 1) * F w) - F 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 two
  have hh (t : K) (ht : 1-d*t^2 = 0) : -4*d*t ≠ 0 := by
    have hn : t ≠ 0 := by intro he; simp [he] at ht
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) hd) hn
  refine (fibers (fun t => 1-d*t^2) (fun t => -4*d*t) F hh).trans ?_
  conv_rhs => rhs; rw [← show (∑ w : K, if w = 0 then F w else 0) = F 0 by simp]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · subst w
    have hχ : quadraticChar K ((0:K)^2+4*d) = quadraticChar K d := by
      rw [zero_pow (by decide), zero_add, show (4:K) = 2^2 by norm_num,
        map_mul, quadraticChar_sq_one' two, one_mul]
    have hχ2 : (quadraticChar K d : ℂ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one hd
    rw [hχ, ← pow_two, hχ2]
    simp [hd, h4]
    ring
  · have heq (t : K) : -4*d*t = w*(1-d*t^2) ↔
        (w*d*t + -(2*d))^2 = d*(w^2+4*d) := by
      constructor
      · intro ht
        linear_combination w*d * ht
      · intro ht
        apply mul_left_cancel₀ (mul_ne_zero hw hd)
        linear_combination ht
    simp_rw [heq]
    rw [countSq _ _ _ (mul_ne_zero hw hd), map_mul, Int.cast_mul]
    simp [hw]

def tor (ψ : AddChar K ℂ) (d s : K) :=
  ∑ y : K, if y = 0 then 0 else ψ (s + (y^2-d)/y /s)

def total (ψ : AddChar K ℂ) (d : K) :=
  ∑ s : K, if s = 0 then 0 else tor ψ d s

def rowTerm (ψ : AddChar K ℂ) (d s t : K) : ℂ :=
  if s^2-d*t^2 = 0 then 0 else ψ (s + (-4*d*t)/(s^2-d*t^2))

def plane (ψ : AddChar K ℂ) (d : K) :=
  ∑ p : K × K, rowTerm ψ d p.1 p.2

omit [Fintype K] [DecidableEq K] in
lemma scalInv (a : K) (ha : a ≠ 0) : Function.Bijective (fun r : K => a / r) := by
  simp only [div_eq_mul_inv]
  exact (Equiv.mulLeft₀ a ha).bijective.comp (Equiv.inv K).bijective

lemma rowZero [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (d : K) (hd : d ≠ 0) :
    ∑ t : K, rowTerm ψ d 0 t = -1 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 two
  refine Eq.trans ?_ (punct ψ hp _ (scalInv 4 h4) (by simp))
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · simp [rowTerm, ht]
  · have hn : (0:K)^2-d*t^2 ≠ 0 := by simp [hd,ht]
    simp only [rowTerm, hn, ht, ite_false, zero_add]
    rw [zero_pow (by decide : 2 ≠ 0)]
    congr 1
    simp only [zero_sub]
    field_simp

lemma rowGen [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (d : K) (hd : d ≠ 0) (s : K) (hs : s ≠ 0) :
    ∑ t : K, rowTerm ψ d s t =
      (quadraticChar K d : ℂ) * tor ψ d s - ψ s := by
  let F := fun w => ψ (s + w / s)
  have hsum : ∑ w : K, F w = 0 := by
    simp only [F, div_eq_mul_inv, AddChar.map_add_eq_mul, ← mul_sum]
    rw [ortho ψ hp s⁻¹ (inv_ne_zero hs), mul_zero]
  have hf : F 0 = ψ s := by simp [F]
  have hsc (t : K) : rowTerm ψ d s (s*t) =
      if 1 - d*t^2 = 0 then 0 else F ((-4*d*t)/(1-d*t^2)) := by
    unfold rowTerm F
    rw [show s^2-d*(s*t)^2 = s^2*(1-d*t^2) by ring]
    by_cases hn : 1-d*t^2 = 0
    · simp [hn]
    · simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), hn, hs, or_self, ite_false]
      congr 2
      field_simp
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ s hs) (rowTerm ψ d s)]
  change (∑ t : K, rowTerm ψ d s (s*t)) = _
  simp_rw [hsc]
  have ht : tor ψ d s = _ := fibersTorus d hd F
  rw [ht, fibersPlane d hd F, hf]
  simp only [add_mul, one_mul, sum_add_distrib, hsum, add_zero, mul_sum, mul_assoc]

lemma planeEq [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (d : K) (hd : d ≠ 0) :
    plane ψ d = (quadraticChar K d : ℂ) * total ψ d := by
  have hh (s : K) : ∑ t : K, rowTerm ψ d s t =
      (quadraticChar K d : ℂ) * (if s = 0 then 0 else tor ψ d s) - ψ s := by
    by_cases hs : s = 0
    · subst s
      simp [rowZero ψ hp d hd]
    · simpa [hs] using rowGen ψ hp d hd s hs
  unfold plane total
  rw [Fintype.sum_prod_type]
  simp_rw [hh]
  rw [sum_sub_distrib, AddChar.sum_eq_zero_of_ne_one hp, sub_zero, mul_sum]

lemma split [CharP K 3] (ψ : AddChar K ℂ) (u : K) (hu : u ≠ 0) :
    plane ψ (u*u) = kl ψ u * kl ψ (-u) := by
  have h2 : (2:K) ≠ 0 := two
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 h2
  let E : K × K ≃ K × K :=
    { toFun := fun p => (p.1 + p.2, (p.1 - p.2)/u)
      invFun := fun p => ((p.1 + u*p.2) / 2, (p.1 - u*p.2) / 2)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  unfold plane kl
  rw [← Equiv.sum_comp E (fun p => rowTerm ψ (u*u) p.1 p.2), Fintype.sum_prod_type,
    sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (x+y)^2 - u*u*((x-y)/u)^2 = 4*x*y := by field_simp; ring
  change rowTerm ψ (u*u) (x+y) ((x-y)/u) = _
  unfold rowTerm
  rw [e]
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simp only [mul_eq_zero, h4, hx, hy, or_self, ite_false, ← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

open QuadraticAlgebra in
lemma nonsplit [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (d : K) (hd : ¬ IsSquare d) :
    ‖plane ψ d‖^2 ≤ 4 * ((Fintype.card K : ℝ)^2) := by
  have h2 : (2:K) ≠ 0 := two
  let _ : Fact (∀ r : K, r ^ 2 ≠ d + 0 * r) := ⟨by
    intro r hr
    apply hd
    exact ⟨r, by simpa [pow_two] using hr.symm⟩⟩
  let L := QuadraticAlgebra K d 0
  let E : L ≃ K × K := (equivProd d 0).trans
    (Equiv.prodCongr (Equiv.mulLeft₀ 2 h2) (Equiv.mulLeft₀ 2 h2))
  let _ : Fintype L := Fintype.ofEquiv (K × K) E.symm
  let _ : DecidableEq L := Classical.typeDecidableEq L
  let _ : CharP L 3 := charP_of_injective_algebraMap (algebraMap K L).injective 3
  let u : L := ⟨0,1⟩
  have hu : u ≠ 0 := by
    intro h
    have hi := congrArg (fun x : L => x.im) h
    exact one_ne_zero hi
  let ρ : AddChar L ℂ := ⟨fun z => ψ (2*z.re), by simp, fun x y => by
    change ψ (2*(x.re+y.re)) = _
    rw [mul_add, AddChar.map_add_eq_mul]⟩
  have hp' : ρ ≠ 1 := by
    intro h
    apply hp
    ext x
    have hx := DFunLike.congr_fun h (⟨x/2,0⟩ : L)
    change ψ (2*(x/2)) = 1 at hx
    rw [show (2:K)*(x/2) = x by field_simp] at hx
    exact hx
  have hq := klBound ρ hp' u hu
  rw [Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul, ← sq] at hq
  suffices plane ψ d = kl ρ u by rw [this]; exact hq
  unfold plane kl
  rw [← Equiv.sum_comp E (fun p => rowTerm ψ d p.1 p.2)]
  refine sum_congr rfl fun z _ => ?_
  change rowTerm ψ d (2*z.re) (2*z.im) = _
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by norm_num]; exact pow_ne_zero 2 h2
  have he : (2*z.re)^2-d*(2*z.im)^2 = 4*norm z := by rw [norm_def];ring
  unfold rowTerm
  rw [he]
  by_cases hz : z = 0
  · simp [hz]
  have hn : norm z ≠ 0 := mt norm_eq_zero_iff_eq_zero.mp hz
  simp only [mul_ne_zero h4 hn, hz, ite_false]
  change _ = ψ (2*(z+u/z).re)
  rw [div_eq_mul_inv u z, QuadraticAlgebra.inv_def]
  change _ = ψ (2*(z.re+(0*((norm z)⁻¹*(z.re+0*z.im))+d*1*((norm z)⁻¹ * -z.im))))
  congr 1
  field_simp
  ring

lemma totalBound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (d : K) (hd : d ≠ 0) :
    ‖total ψ d‖ ≤ 4 * (Fintype.card K : ℝ) := by
  have h : ‖(quadraticChar K d : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy hd with he | he <;> simp [he]
  rw [← one_mul ‖total ψ d‖, ← h, ← norm_mul, ← planeEq ψ hp d hd]
  by_cases hs : IsSquare d
  · obtain ⟨u, rfl⟩ := hs
    have hu : u ≠ 0 := left_ne_zero_of_mul hd
    rw [split ψ u hu, norm_mul]
    nlinarith only [klBound ψ hp u hu, klBound ψ hp (-u) (neg_ne_zero.mpr hu),
      sq_nonneg (‖kl ψ u‖ - ‖kl ψ (-u)‖)]
  · have hn := nonsplit ψ hp d hs
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hn, sq_nonneg (Fintype.card K : ℝ)]

def nz (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  (univ : Finset K).filter (fun s => s ≠ 0)

lemma fullBound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (κ a b : K) (hκ : κ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ/(s^2*t) + a*s + b*t)‖ ≤
      4 * (Fintype.card K : ℝ) := by
  let d := -(κ*a^2*b)
  have hd : d ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hκ (pow_ne_zero 2 ha)) hb)
  suffices (∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ/(s^2*t) + a*s + b*t)) =
      total ψ d by rw [this]; exact totalBound ψ hp d hd
  unfold nz total
  rw [sum_filter, ← Equiv.sum_comp (Equiv.mulLeft₀ a ha)
    (fun s => if s = 0 then (0:ℂ) else tor ψ d s)]
  refine sum_congr rfl fun s _ => ?_
  change _ = if a*s = 0 then 0 else tor ψ d (a*s)
  by_cases hs : s = 0
  · simp [hs]
  rw [ite_eq_left hs, ite_eq_right (mul_ne_zero ha hs)]
  have hcoeff := mul_ne_zero (mul_ne_zero ha hs) hb
  unfold tor
  rw [sum_filter, ← Equiv.sum_comp (Equiv.mulLeft₀ (a*s*b) hcoeff)
    (fun y => if y = 0 then (0:ℂ) else ψ (a*s + (y^2-d)/y/(a*s)))]
  refine sum_congr rfl fun t _ => ?_
  change _ = if a*s*b*t = 0 then 0 else ψ (a*s + ((a*s*b*t)^2-d)/(a*s*b*t)/(a*s))
  by_cases ht : t = 0
  · simp [ht]
  rw [ite_eq_left ht, ite_eq_right (mul_ne_zero hcoeff ht)]
  congr 1
  unfold d
  field_simp
  ring


omit [DecidableEq K] in
lemma ninth [CharP K 3] : Function.Bijective (fun u : K => u⁻¹ ^ 9) := by
  have he : Function.Bijective (fun x : K => x^3) := (frobeniusEquiv K 3).bijective
  simp only [show ∀ x : K, x⁻¹^9 = ((x⁻¹)^3)^3 from fun x => by rw [← pow_mul]]
  exact he.comp (he.comp (Equiv.inv K).bijective)

lemma unpunct (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (f : K → K)
    (hf : Function.Bijective f) (hz : f 0 = 0) :
    (∑ x ∈ nz K, ψ (f x)) = -1 := by
  unfold nz
  rw [sum_filter]
  simp only [ne_eq, ite_not]
  exact punct ψ hp f hf hz

lemma oneSide (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a : K) (hk : κ ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s ^ 2 * t) + a*s)‖ ≤
      (Fintype.card K : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ nz K, (1:ℝ) := by
      apply sum_le_sum
      intro s hs
      have hs0 : s ≠ 0 := (mem_filter.mp hs).2
      have hf := unpunct ψ hp (fun t => (κ/s^2)/t)
        (scalInv _ (div_ne_zero hk (pow_ne_zero 2 hs0))) (by simp)
      have hd (t : K) : κ/(s^2*t) = κ/s^2/t := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm]
      simp_rw [hd, AddChar.map_add_eq_mul, ← sum_mul]
      rw [hf]
      simp [ψ.norm_apply]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_univ (nz K)

end CubicJet

open CubicJet

theorem Conjectures.TwinPrimes.F3ChowlaLinWanLaurentTorusAndJetFourier : (
(∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
  ringChar K = 3 →
  Function.Bijective (fun u : {x : K // x ≠ 0} =>
    (⟨(u.1)⁻¹ ^ 9, pow_ne_zero 9 (inv_ne_zero u.2)⟩ : {x : K // x ≠ 0})) ∧
  ∀ (ψ : K → ℂ) (z : K),
    ψ 0 = 1 →
    (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
    (∃ x₀ : K, ψ x₀ ≠ 1) →
    z ≠ 0 →
    ((Finset.univ : Finset K).filter (fun u => u ≠ 0)).sum
      (fun u => ψ (z * (u⁻¹ ^ 9))) = (-1 : ℂ)) ∧
((let det2 : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun u v => u.1 * v.2 - u.2 * v.1
  let v₁ : ℤ × ℤ := (1, 0)
  let v₂ : ℤ × ℤ := (0, 1)
  let v₃ : ℤ × ℤ := (-2, -1)
  ((det2 v₁ v₂ : ZMod 3) ≠ 0 ∧ (det2 v₂ v₃ : ZMod 3) ≠ 0 ∧ (det2 v₃ v₁ : ZMod 3) ≠ 0) ∧
  det2 (v₂.1 - v₁.1, v₂.2 - v₁.2) (v₃.1 - v₁.1, v₃.2 - v₁.2) = 4 ∧
  2 * v₁.1 + 1 * v₂.1 + 1 * v₃.1 = 0 ∧
  2 * v₁.2 + 1 * v₂.2 + 1 * v₃.2 = 0) ∧
 (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : K → ℂ) (κ a₀ : K),
    ringChar K = 3 →
    ψ 0 = 1 →
    (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
    (∃ x₀ : K, ψ x₀ ≠ 1) →
    κ ≠ 0 →
    let unitsK : Finset K := (Finset.univ : Finset K).filter (fun x => x ≠ 0)
    ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s)))‖ ≤
      (Fintype.card K : ℝ))) ∧
(∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : K → ℂ) (κ a₀ b₀ : K),
  ringChar K = 3 →
  ψ 0 = 1 →
  (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
  (∃ x₀ : K, ψ x₀ ≠ 1) →
  κ ≠ 0 → a₀ ≠ 0 → b₀ ≠ 0 →
  let unitsK : Finset K := (Finset.univ : Finset K).filter (fun x => x ≠ 0)
  ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s + b₀ * t)))‖ ≤
    4 * (Fintype.card K : ℝ) ∧
  ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s * t ^ 2) + a₀ * s + b₀ * t)))‖ ≤
    4 * (Fintype.card K : ℝ))
) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro K _ _ _ hK
    let _ : CharP K 3 := by rw [← hK]; infer_instance
    constructor
    · rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro x y h
      exact Subtype.ext (ninth.1 (congrArg Subtype.val h))
    · intro ψ z h0 hadd hnt hz
      let χ : AddChar K ℂ := ⟨ψ,h0,hadd⟩
      have hp : χ ≠ 1 := by
        intro e
        obtain ⟨x,hx⟩ := hnt
        exact hx (DFunLike.congr_fun e x)
      exact unpunct χ hp (fun u => z * (u⁻¹ ^ 9))
        ((Equiv.mulLeft₀ z hz).bijective.comp ninth) (by simp)
  · decide
  · intro K _ _ _ ψ κ a₀ _ h0 hadd hnt hκ
    let χ : AddChar K ℂ := ⟨ψ,h0,hadd⟩
    have hp : χ ≠ 1 := by
      intro e
      obtain ⟨x,hx⟩ := hnt
      exact hx (DFunLike.congr_fun e x)
    exact oneSide χ hp κ a₀ hκ
  · intro K _ _ _ ψ κ a₀ b₀ hK h0 hadd hnt hκ ha hb unitsK
    let _ : CharP K 3 := by rw [← hK]; infer_instance
    let χ : AddChar K ℂ := ⟨ψ,h0,hadd⟩
    have hp : χ ≠ 1 := by
      intro e
      obtain ⟨x,hx⟩ := hnt
      exact hx (DFunLike.congr_fun e x)
    refine ⟨fullBound χ hp κ a₀ b₀ hκ ha hb, ?_⟩
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (fullBound χ hp κ b₀ a₀ hκ hb ha)
    apply congrArg (fun z : ℂ => ‖z‖)
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    change ψ (κ/(t*s^2)+a₀*t+b₀*s) = ψ (κ/(s^2*t)+b₀*s+a₀*t)
    rw [mul_comm t (s^2), add_right_comm]
