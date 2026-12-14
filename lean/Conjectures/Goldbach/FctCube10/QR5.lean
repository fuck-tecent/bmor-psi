import Conjectures.Goldbach.FctCube10.QR4
import Conjectures.Goldbach.FctCube10.QR2
import Conjectures.Goldbach.FctCube10.QR1
import Conjectures.Goldbach.FctCube10.QR3

section
-- C10TameFiber
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
set_option maxHeartbeats 1500000 in
theorem sqBit_prod {I F:Type} [Field F] [Finite F] (s:Finset I) (f:I→F)
    (hf:∀ i:I, f i≠0) : sqBit (∏ i∈s, f i) = ∑ i∈s, sqBit (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [sqBit,IsSquare.one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,sqBit_mul _ _ (hf i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hf j),ih]
set_option maxHeartbeats 1500000 in
theorem norm_zero {k:Type} [Field k] [Finite k] [Algebra (ZMod p) k] {x:k} :
    Algebra.norm (ZMod p) x = 0 ↔ x=0 := by
  let : Fintype k := Fintype.ofFinite _
  exact Algebra.norm_eq_zero_iff
set_option maxHeartbeats 1500000 in
theorem finrank_proper {F k:Type} [Field F] [Field k] [Finite F] [Finite k] [Algebra F k] :
    0 < Module.finrank F k := by
  let : Fintype k := Fintype.ofFinite _
  let : Fintype F := Fintype.ofFinite _
  exact Module.finrank_pos
set_option maxHeartbeats 1500000 in
theorem res_ne (h2:p≠2) (h3:p≠3) (z:𝓞 K)
    (hz:(Algebra.norm ℤ z:ZMod p)≠0) (P:Over p) : P.mk z≠0 := by
  rw [←norm_prod h2 h3,Finset.prod_ne_zero_iff] at hz
  intro h
  exact hz P (Finset.mem_univ _) ((norm_zero (p:=p)).mpr h)
set_option maxHeartbeats 1500000 in
theorem unit_val (P:Over p) (z:𝓞 K) (hn:P.mk z≠0) : P.point.valuation K (z:K)=1 :=
  by
    have h := HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (P.mk_zero z).mpr hn)
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=K)] at h
    exact h
set_option maxHeartbeats 1500000 in
theorem norm_bit (h2:p≠2) (h3:p≠3) (z:𝓞 K)
    (hz:(Algebra.norm ℤ z:ZMod p)≠0) :
    ∑ P:Over p, sqBit (P.mk z) = sqBit (Algebra.norm ℤ z:ZMod p) := by
  have hn := res_ne h2 h3 z hz
  have hm : ∀ P:Over p, Algebra.norm (ZMod p) (P.mk z) ≠ 0 := by
    intro P
    exact mt (norm_zero (p:=p)).mp (hn P)
  rw [←norm_prod h2 h3 z,sqBit_prod _ _ hm]
  apply Finset.sum_congr rfl
  intro P _
  simp only [sqBit,norm_square h2 _ (hn P)]
set_option maxHeartbeats 1500000 in
theorem at_unit (h2:p≠2) (h3:p≠3) (q:ℚ) (hq:q≠0)
    (hord:∀ P:Over p,ord P.point (q:K)=ord (Rational.place p) q)
    (z:𝓞 K) (hz:(Algebra.norm ℤ z:ZMod p)≠0) :
    ∑ P:Over p, localBit P.point (q:K) (z:K) =
      (ord (Rational.place p) q:ZMod 2) * sqBit (Algebra.norm ℤ z:ZMod p) := by
  rw [←norm_bit h2 h3 z hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [localBit_symm,localBit_unit_left _ (unit_val _ z (res_ne h2 h3 z hz P))
    (Rat.cast_ne_zero.mpr hq),hord P, red_int]
  rfl
set_option maxHeartbeats 1500000 in
def lin (x y:ℤ) : 𝓞 K := x+y*A
set_option maxHeartbeats 1500000 in
theorem lin_norm (x y:ℤ) : Algebra.norm ℤ (lin x y) = x^3+2*y^3 := by
  simpa [lin,N] using norm_z x y 0
set_option maxHeartbeats 1500000 in
theorem root_unique (x y:ℤ) (hy:(y:ZMod p)≠0) {i j:Emb p}
    (hi:ev i (lin x y)=0) (hj:ev j (lin x y)=0) : i=j := by
  have hy' : (y:Ω p) ≠ 0 := by simpa using (map_ne_zero (algebraMap (ZMod p) (Ω p))).mpr hy
  apply root_injective
  apply mul_left_cancel₀ hy'
  simp only [lin,map_add,map_mul,map_intCast] at hi hj
  linear_combination hi-hj
set_option maxHeartbeats 1500000 in
theorem exists_embedding (P:Over p) : Nonempty (P.res →ₐ[ZMod p] Ω p) := by
  have hc := embs_card (ZMod p) P.res (Ω p)
  apply Fintype.card_pos_iff.mp
  rw [show Fintype.card (P.res →ₐ[ZMod p] Ω p)=Module.finrank (ZMod p) P.res from hc]
  exact finrank_proper (F:=ZMod p) (k:=P.res)
set_option maxHeartbeats 1500000 in
theorem linear_unique (h2:p≠2) (h3:p≠3) (x y:ℤ) (hy:(y:ZMod p)≠0)
    (hn:(Algebra.norm ℤ (lin x y):ZMod p)=0) :
    ∃ P:Over p, P.mk (lin x y)=0 ∧ Module.finrank (ZMod p) P.res = 1 ∧
      ∀ Q:Over p, Q≠P → Q.mk (lin x y) ≠ 0 := by
  rw [←norm_prod h2 h3,Finset.prod_eq_zero_iff] at hn
  obtain ⟨P,_,hP⟩ := hn
  have hP0 : P.mk (lin x y)=0 := (norm_zero (p:=p)).mp hP
  obtain ⟨f⟩ := exists_embedding P
  have hf : ev ⟨P,f⟩ (lin x y)=0 := (ev_zero _ _).mpr ((P.mk_zero _).mp hP0)
  refine ⟨P,hP0,?_,?_⟩
  · rw [←embs_card (ZMod p) P.res (Ω p)]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨f,fun g => ?_⟩
    have hg : ev ⟨P,g⟩ (lin x y)=0 := (ev_zero _ _).mpr ((P.mk_zero _).mp hP0)
    exact eq_of_heq (Sigma.mk.inj (root_unique x y hy hg hf)).2
  · intro Q hQ hh
    obtain ⟨g⟩ := exists_embedding Q
    have hg : ev ⟨Q,g⟩ (lin x y)=0 := (ev_zero _ _).mpr ((Q.mk_zero _).mp hh)
    exact hQ (congrArg Sigma.fst (root_unique x y hy hg hf))
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10RationalLift
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
theorem ord_rat (h2:p≠2) (h3:p≠3) (P:Over p) (q:ℚ) (hq:q≠0) :
    ord P.point (q:K)=ord (Rational.place p) q := by
  refine rat_ind (p:=p) (C:=fun n => ord P.point (n:K)=ord (Rational.place p) n)
    ?_ ?_ ?_ ?_ q hq
  · rw [Rat.cast_natCast,ord_p h2 h3 P,Rational.place_ord]
  · intro m hm
    have hm0 : m≠0 := by rintro rfl; exact hm (dvd_zero _)
    have hmQ : (m:ℚ)≠0 := Int.cast_ne_zero.mpr hm0
    have hmK : (m:K)≠0 := Int.cast_ne_zero.mpr hm0
    rw [Rat.cast_intCast,(ord_zero _ hmK).mpr (rat_unit P m hm),
      (ord_zero _ hmQ).mpr (Rational.place_unit p m hm)]
  · intro x y hx hy hxx hyy
    rw [Rat.cast_mul,ord_mul _ (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy),
      ord_mul _ hx hy,hxx,hyy]
  · intro x y hx hy hxx hyy
    rw [Rat.cast_div,ord_div _ (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy),
      ord_div _ hx hy,hxx,hyy]
theorem local_div {L:Type} [Field L] [NumberField L] (P:HeightOneSpectrum (𝓞 L))
    {x y:L} (hx:x≠0) (hy:y≠0) (z:L) : localBit P (x/y) z=localBit P x z+localBit P y z := by
  have hh := localBit_mul P (div_ne_zero hx hy) hy z
  rw [div_mul_cancel₀ x hy] at hh
  rw [hh,add_assoc,SteinbergSign.sum_self,add_zero]
theorem local_diag {L:Type} [Field L] [NumberField L] (P:HeightOneSpectrum (𝓞 L))
    {x:L} (hx:x≠0) : localBit P x x = localBit P (-1) x := by
  have hh := localBit_mul P (neg_ne_zero.mpr one_ne_zero) hx x
  rw [neg_one_mul,localBit_symm P (-x) x,localBit_neg_self P hx] at hh
  have hhh := congrArg (fun t => localBit P (-1) x + t) hh
  simp only [add_zero,← add_assoc,SteinbergSign.sum_self,zero_add] at hhh
  exact hhh.symm
theorem rat_lift_unit (h2:p≠2) (h3:p≠3) (P:Over p) (m:ℤ)
    (hm:¬ (p:ℤ) ∣ m) (n:ℚ) (hn:n≠0) :
    localBit P.point (m:K) (n:K) =
      (Module.finrank (ZMod p) P.res : ZMod 2) * localBit (Rational.place p) (m:ℚ) n := by
  rw [localBit_unit_left _ (rat_unit P m hm) (Rat.cast_ne_zero.mpr hn),
    localBit_unit_left _ (Rational.place_unit p m hm) hn,ord_rat h2 h3 P n hn,sq_bit_Q h2 P m hm]
  ring
theorem rat_lift_row (h2:p≠2) (h3:p≠3) (P:Over p) (n:ℚ) (hn:n≠0)
    (hp: localBit P.point (p:K) (n:K) =
      (Module.finrank (ZMod p) P.res : ZMod 2) * localBit (Rational.place p) (p:ℚ) n)
    (q:ℚ) (hq:q≠0) : localBit P.point (q:K) (n:K) =
      (Module.finrank (ZMod p) P.res : ZMod 2) * localBit (Rational.place p) q n := by
  refine rat_ind (p:=p) (C:=fun z => localBit P.point (z:K) (n:K) =
      (Module.finrank (ZMod p) P.res : ZMod 2) * localBit (Rational.place p) z n)
    ?_ ?_ ?_ ?_ q hq
  · simpa using hp
  · intro m hm
    rw [Rat.cast_intCast]
    exact rat_lift_unit h2 h3 P m hm n hn
  · intro x y hx hy hxx hyy
    rw [Rat.cast_mul,localBit_mul _ (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy),
      localBit_mul _ hx hy,hxx,hyy,mul_add]
  · intro x y hx hy hxx hyy
    rw [Rat.cast_div,local_div _ (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy),
      local_div _ hx hy,hxx,hyy,mul_add]
theorem rat_lift (h2:p≠2) (h3:p≠3) (P:Over p) (q n:ℚ) (hq:q≠0) (hn:n≠0) :
    localBit P.point (q:K) (n:K) =
      (Module.finrank (ZMod p) P.res : ZMod 2) * localBit (Rational.place p) q n := by
  apply rat_lift_row h2 h3 P n hn _ q hq
  rw [localBit_symm,localBit_symm (Rational.place p),←Rat.cast_natCast]
  have hp : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  apply rat_lift_row h2 h3 P p hp _ n hn
  rw [Rat.cast_natCast,local_diag _ (Nat.cast_ne_zero.mpr fp.out.ne_zero),local_diag _ hp]
  have hnu : ¬ (p:ℤ) ∣ -1 := by simpa using (Nat.prime_iff_prime_int.mp fp.out).not_dvd_one
  simpa using rat_lift_unit h2 h3 P _ hnu p hp
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10RationalLinear
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
open FctCube10.PureCubic
set_option maxHeartbeats 750000 in
theorem matrix_column_rat (u v w : ℚ) (j : Fin 3) :
    basis3.equivFun (((u:K)+v*a+w*a^2)*basis3 j) = fun i => M u v w i j := by
  apply basis3.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply,Fin.sum_univ_three]
  fin_cases j <;> norm_num [M,basis3_apply,Algebra.smul_def]
  · linear_combination (w:K)*a_relation
  · linear_combination ((v:K)+w*a)*a_relation
set_option maxHeartbeats 750000 in
theorem norm_rat (u v w:ℚ) :
    Algebra.norm ℚ ((u:K)+v*a+w*a^2)=N u v w := by
  have hm : Algebra.leftMulMatrix basis3 ((u:K)+v*a+w*a^2) = M u v w := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact congrFun (matrix_column_rat u v w j) i
  rw [Algebra.norm_eq_matrix_det basis3,hm,Matrix.det_fin_three]
  simp [N,M]
  ring
set_option maxHeartbeats 750000 in
theorem norm_linear (X Y:ℚ) : Algebra.norm ℚ ((X:K)+(Y:K)*a)=X^3+2*Y^3 := by
  simpa [N] using norm_rat X Y 0
set_option maxHeartbeats 750000 in
theorem linear_project (σ:K →+* ℝ)
    (hloc:∀ (q:ℚ) (z:K), q≠0 → z≠0 → ∀ (p:ℕ) [_fp:Fact p.Prime], p≠2 →
      ∑ P:Tame.Over p, Tame.localBit P.point (q:K) z =
        Tame.localBit (place p) q (Algebra.norm ℚ z))
    {q X Y : ℚ} (hq:q≠0) (hz:((X:K)+(Y:K)*a)≠0) :
    (Tame.H σ).bit (q:K) ((X:K)+(Y:K)*a)=h.bit q (X^3+2*Y^3) := by
  rw [project σ q _ hq hz (hloc q _ hq hz),norm_linear]
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicLinearEArith
namespace FctCube10.CubicQR.LinearOne
open Rational
theorem eps_cast (x:ℤ) : S2Residue.eps (x:ZMod 4) = eps x := by
  have e : (x:ZMod 4)=3 ↔ x % 4=3 := by
    have hr := ZMod.val_intCast (n:=4) x
    constructor
    · intro h; rw [h] at hr; exact hr.symm
    · intro h; apply ZMod.val_injective; change (x:ZMod 4).val = 3; omega
  simp only [S2Residue.eps,eps,e]
theorem linear_cast (x y:ℤ) : linearE x y = eps x + (if y % 4=0 then 0 else 1) := by
  have h : (y:ZMod 4)=0 ↔ y % 4=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 4).trans Int.dvd_iff_emod_eq_zero
  simp only [linearE,eps_cast,S2Residue.notZero,h]
theorem residue_table (x y:ZMod 8) (hx : x.val % 2=1) :
    (y.val % 2=0 ∧ x*(x^3+2*y^3)=1) ∨
    (y.val % 2=1 ∧ (y+x).val % 4=0 ∧ x*(x^3+2*y^3)=7) ∨
    (y.val % 2=1 ∧ (y+x).val % 4=2 ∧ x*(x^3+2*y^3)=3) := by
  revert hx x y; decide +kernel
theorem residues (x y:ℤ) (hx : x % 2=1) :
    (y % 2=0 ∧ x*(x^3+2*y^3) % 8=1) ∨
    (y % 2=1 ∧ (y+x) % 4=0 ∧ x*(x^3+2*y^3) % 8=7) ∨
    (y % 2=1 ∧ (y+x) % 4=2 ∧ x*(x^3+2*y^3) % 8=3) := by
  have hx8 := ZMod.val_intCast (n:=8) x
  have hy8 := ZMod.val_intCast (n:=8) y
  have hm8 := ZMod.val_intCast (n:=8) (y+x)
  have hn8 := ZMod.val_intCast (n:=8) (x*(x^3+2*y^3))
  push_cast at hm8 hn8
  rcases residue_table x y (by omega) with ⟨h,e⟩|⟨h,m,e⟩|⟨h,m,e⟩
  · left; rw [e] at hn8; exact ⟨by omega, hn8.symm⟩
  · right; left; rw [e] at hn8; exact ⟨by omega,by omega,hn8.symm⟩
  · right; right; rw [e] at hn8; exact ⟨by omega,by omega,hn8.symm⟩
theorem two_five {m n:ℤ} (hm:m % 4=2) (hn:n % 8=5) :
    h.bit (m:ℚ) (n:ℚ)=1 := by
  have hm' : (m/2) % 2=1 := by omega
  have hn' : n % 2=1 := by omega
  have hm2 : (m:ℚ)=2*((m/2:ℤ):ℚ) := by exact_mod_cast (show m=2*(m/2) by omega)
  rw [hm2,h.left_mul (by norm_num) (odd_int_ne hm') (odd_int_ne hn'),
    h_two_odd hn',h_odd_odd hm' hn',show eps n = 0 by rw [eps,ite_eq_right (by omega)],
    mul_zero,add_zero]
  simp [omg,hn]
theorem calculation {x y:ℤ} (hx:x % 2=1) (hy:y≠0) (hm:y+x≠0) :
    let n : ℤ := x*(x^3+2*y^3)
    h.bit (y:ℚ) (n:ℚ)+h.bit ((y+x:ℤ):ℚ) ((-n:ℤ):ℚ) = linearE x y := by
  intro n
  rw [linear_cast]
  have hM : ((y+x:ℤ):ℚ)≠0 := Int.cast_ne_zero.mpr hm
  rcases residues x y hx with ⟨h0,h1⟩|⟨h0,h2,h1⟩|⟨h0,h2,h1⟩
  · change n % 8=1 at h1
    have hn : n % 2=1 := by omega
    have he := h_mod_one hM h1
    rw [h_mod_one (Int.cast_ne_zero.mpr hy) h1,Int.cast_neg,← neg_one_mul (n:ℚ),
      h.right_mul hM (by norm_num) (odd_int_ne hn),he,zero_add,add_zero,
      h.symmetric hM (by norm_num),h_neg_odd (show (y+x) % 2=1 by omega)]
    unfold eps
    split_ifs <;> first | omega | decide
  · change n % 8=7 at h1
    rw [h_odd_odd h0 (show n % 2=1 by omega),h_mod_one hM (show (-n) % 8=1 by omega),
      show eps n=1 by rw [eps,ite_eq_left (by omega)],mul_one,add_zero]
    unfold eps
    split_ifs <;> first | omega | decide
  · change n % 8=3 at h1
    rw [h_odd_odd h0 (show n % 2=1 by omega),two_five h2 (show (-n) % 8=5 by omega),
      show eps n=1 by rw [eps,ite_eq_left (by omega)],mul_one]
    unfold eps
    split_ifs <;> first | omega | decide
end FctCube10.CubicQR.LinearOne
end
section
-- C10RationalR2
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
variable {a b c d : ℤ} {x:ℚ}
theorem h_one_mod_eight (ha:a % 2=1) (hb:b % 2=1) (hab:(a*b) % 8=1) (hx:x≠0) :
    h.bit ((a:ℚ)/b) x = 0 := by
  have hh := h_mod_one hx hab
  rw [Int.cast_mul,h.right_mul hx (odd_int_ne ha) (odd_int_ne hb)] at hh
  rw [h.symmetric (div_ne_zero (odd_int_ne ha) (odd_int_ne hb)) hx,
    h.right_div hx (odd_int_ne ha) (odd_int_ne hb),hh]
theorem h_three_mod_four (ha:a % 2=1) (hb:b % 2=1) (hc:c % 2=1) (hd:d % 2=1)
    (hab:(a*b) % 4=3) (hcd:(c*d) % 4=3) :
    h.bit ((a:ℚ)/b) ((c:ℚ)/d)=1 := by
  rw [h_odd_div ha hb hc hd]
  simp [eps,hab,hcd]
theorem h_neg_three (ha:a % 2=1) (hb:b % 2=1) :
    h.bit (-3) ((a:ℚ)/b)=0 := by
  have hh := h_odd_div (show (-3:ℤ) % 2=1 by decide) (show (1:ℤ) % 2=1 by decide) ha hb
  simpa [show eps (-3)=0 by decide] using hh
theorem h_neg_fifteen (hx:x≠0) : h.bit (-15) x=0 := by
  rw [h.symmetric (by norm_num) hx]
  simpa using h_mod_one hx (show (-15:ℤ) % 8=1 by decide)
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicM1FiveUnit
open NumberField IsDedekindDomain FctCube10.CubicQR FctCube10.CubicQR.Tame
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1500000 in
theorem five_quot (P:Place) (φ : O →+* ZMod 125) (ha:φ A=53)
    (ψ:ZMod 5 →+* (O ⧸ P.asIdeal))
    (hc : ψ (rho5 (φ A))=Ideal.Quotient.mk P.asIdeal A)
    {y:K} {b d : O} (he : y*(d:K)=(b:K))
    (hd:rho5 (φ d)≠0) (k:ℕ) (hk:(k:ZMod 5)≠0)
    (h5:rho25 (φ b)=5*k*rho25 (φ d)) :
    P.valuation K (y/(-L))=1 ∧ Tame.red P (y/(-L))=ψ k := by
  have hA : rho25 (φ A)=3 := by rw [ha];decide
  have h0 : rho25 (φ (b-(2*A-1)*k*d))=0 := by
    simp only [map_sub,map_mul,map_natCast,map_one,map_ofNat,h5,hA]
    ring
  obtain ⟨r,hr⟩ := lift25 φ ha _ h0
  let q : O := A^2+3*A+9
  let Z : O := 3*q*d
  let Y : O := 3*q*k*d + 5*(1+2*A+4*A^2)*r
  have hh : (3*q)*b=(2*A-1)*Y := by
    unfold Y q
    linear_combination 3*hr - 40*r*A_relation
  have hY : y/(-L)*(Z:K)=(Y:K) := by
    have h := congrArg (algebraMap O K) hh
    rw [map_mul,map_mul _ (2*A-1) Y,map_sub,map_mul _ 2 A,map_one,map_ofNat] at h
    change y * algebraMap O K d = algebraMap O K b at he
    rw [div_mul_eq_mul_div,div_eq_iff (neg_ne_zero.mpr L_ne)]
    change y*algebraMap O K (3*q*d)=_
    rw [map_mul,mul_left_comm,he,h]
    change (2*a-1)*(Y:K)=(Y:K)*(-L)
    unfold L;ring
  let τ := rho5.comp φ
  have ht : τ A=3 := by change rho5 (φ A)=_;rw [ha];decide
  have hq : τ q ≠ 0 := by
    unfold q
    rw [map_add,map_add,map_pow,map_mul,map_ofNat,map_ofNat,ht]
    decide
  have hz : τ Z ≠ 0 := by
    unfold Z
    rw [map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero (by decide) hq) hd
  have hy : τ Y=(k:ZMod 5)*τ Z := by
    unfold Y Z
    simp only [map_add,map_mul,map_ofNat,map_natCast,show (5:ZMod 5)=0 by decide]
    ring
  exact frac_eval P τ ψ hc hY hz hk hy
set_option maxHeartbeats 1500000 in
theorem five_simple (P:Place) {y:K}
    (_hy:y≠0) (hY:P.valuation K y=1) (hs:IsSquare (Tame.red P y)) :
    localBit P L y=0 := by
  rw [localBit_symm,localBit_unit_left P hY L_ne,sqBit,ite_eq_left hs,mul_zero]
set_option maxHeartbeats 1500000 in
theorem five_common (P:Place) {x y:K} (hx:x≠0) (hy:y≠0)
    (v₁:P.valuation K (x/(-L))=1) (v₂:P.valuation K (y/(-L))=1)
    (hs:IsSquare (Tame.red P (x/(-L)))) :
    localBit P (D b1) x+localBit P (D b2) y=0 := by
  have hn := neg_ne_zero.mpr L_ne
  have hx' := (ord_zero P (div_ne_zero hx hn)).mpr v₁
  have hy' := (ord_zero P (div_ne_zero hy hn)).mpr v₂
  rw [ord_div P hx hn] at hx'
  rw [ord_div P hy hn] at hy'
  have ho : ord P x=ord P y := sub_eq_zero.mp hx' |>.trans (sub_eq_zero.mp hy').symm
  have ht : localBit P L x=0 := by
    have h := five_simple P (div_ne_zero hx hn) v₁ hs
    have hh := localBit_mul P (div_ne_zero hx hn) hn L
    rw [div_mul_cancel₀ x hn,localBit_symm P x,localBit_symm P (x/(-L)) L,h,localBit_symm P (-L),
      localBit_neg_self P L_ne,add_zero] at hh
    exact hh
  rw [join_bit P hx hy,localBit_unit_left P (e_val P) hx,localBit_unit_left P (e_val P) hy,
    ho,SteinbergSign.sum_self,ht,zero_add]
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10ClearXY
open NumberField IsDedekindDomain WithZero
open FctCube10.PureCubic
open scoped Classical nonZeroDivisors
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
private theorem mulrightXY {F:Type} [Field F] [NumberField F]
    (P:HeightOneSpectrum (𝓞 F)) (q:F) {x y:F} (hx:x≠0) (hy:y≠0) :
    localBit P q (x*y) = localBit P q x + localBit P q y := by
  rw [localBit_symm,localBit_mul _ hx hy,localBit_symm _ x,localBit_symm _ y]
theorem clear_xy {p:ℕ} [fp:Fact p.Prime] (q:ℚ) (_hq:q≠0)
    (prim:∀ (x y:ℤ), ((x:ZMod p)≠0 ∨ (y:ZMod p)≠0) → (x:K)+y*a≠0 →
      ∑ P:Over p, localBit P.point (q:K) ((x:K)+y*a) =
        localBit (Rational.place p) q (Algebra.norm ℚ ((x:K)+y*a)))
    (hscale: ∑ P:Over p, localBit P.point (q:K) (p:K) =
      localBit (Rational.place p) q (Algebra.norm ℚ (p:K)))
    (x y:ℤ) (hz:(x:K)+y*a ≠0) :
    ∑ P:Over p, localBit P.point (q:K) ((x:K)+y*a) =
      localBit (Rational.place p) q (Algebra.norm ℚ ((x:K)+y*a)) := by
  by_cases h : (x:ZMod p)≠0 ∨ (y:ZMod p)≠0
  · exact prim x y h hz
  push Not at h
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h.1
  obtain ⟨v,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h.2
  have he : (((p:ℤ)*u:ℤ):K) + (((p:ℤ)*v:ℤ):K)*a = (p:K)*((u:K)+v*a) := by
    push_cast;ring
  rw [he] at hz ⊢
  have hp := left_ne_zero_of_mul hz
  have huv := right_ne_zero_of_mul hz
  have hrec := clear_xy q _hq prim hscale u v huv
  simp_rw [mulrightXY _ (q:K) hp huv,Finset.sum_add_distrib,hscale,hrec,
    map_mul,mulrightXY _ q (Algebra.norm_ne_zero_iff.mpr hp) (Algebra.norm_ne_zero_iff.mpr huv)]
termination_by x.natAbs + y.natAbs
decreasing_by
  subst_vars
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,←Nat.mul_add]
  refine lt_mul_of_one_lt_left ?_ fp.out.one_lt
  by_contra! hn
  have u0 : u = 0 := by omega
  have v0 : v = 0 := by omega
  simp [u0,v0] at huv
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10TameCompanion
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
set_option maxHeartbeats 1500000 in
def companion (x y:ℤ) : 𝓞 K := (x:𝓞 K)^2-x*y*A+(y:𝓞 K)^2*A^2
set_option maxHeartbeats 1500000 in
theorem companion_eq (x y:ℤ) :
    lin x y * companion x y = (Algebra.norm ℤ (lin x y) : 𝓞 K) := by
  rw [lin_norm,lin,companion]
  push_cast
  linear_combination (y:𝓞 K)^3 * A_relation
set_option maxHeartbeats 1500000 in
theorem companion_norm (x y:ℤ) :
    Algebra.norm ℤ (lin x y+companion x y) =
      (3*x^2)^2 + (x^3+2*y^3)*(x^3+3*x^2-6*x+2*y^3+1) := by
  have hz : lin x y+companion x y=((x+x^2:ℤ):𝓞 K)+((y-x*y:ℤ):𝓞 K)*A+((y^2:ℤ):𝓞 K)*A^2 := by
    rw [lin,companion];push_cast;ring
  rw [hz,norm_z,N]
  ring
set_option maxHeartbeats 1500000 in
theorem companion_sq (h2:p≠2) (h3:p≠3) (x y:ℤ) (hy:(y:ZMod p)≠0)
    (hn:(Algebra.norm ℤ (lin x y):ZMod p)=0) :
    (Algebra.norm ℤ (lin x y+companion x y):ZMod p) ≠ 0 ∧
    IsSquare (Algebra.norm ℤ (lin x y+companion x y):ZMod p) := by
  rw [lin_norm] at hn
  push_cast at hn
  have h2' : (2:ZMod p)≠0 := by simpa using char_ne (k:=ZMod p) Nat.prime_two h2
  have h3' : (3:ZMod p)≠0 := by simpa using char_ne (k:=ZMod p) Nat.prime_three h3
  have hx : (x:ZMod p)≠0 := by
    intro h
    rw [h,zero_pow (by decide : (3:ℕ)≠0),zero_add] at hn
    exact mul_ne_zero h2' (pow_ne_zero 3 hy) hn
  rw [companion_norm];push_cast
  rw [hn,zero_mul,add_zero]
  exact ⟨pow_ne_zero 2 (mul_ne_zero h3' (pow_ne_zero 2 hx)),IsSquare.sq _⟩
set_option maxHeartbeats 1500000 in
theorem same_mk (P:Over p) {q:K} (hq:q≠0) (x y:𝓞 K) (hx:P.mk x≠0) (he:P.mk x=P.mk y) :
    localBit P.point q (x:K) = localBit P.point q (y:K) := by
  have hy := ne_of_eq_of_ne he.symm hx
  rw [localBit_symm,localBit_symm P.point q (y:K),
    localBit_unit_left _ (unit_val P x hx) hq,localBit_unit_left _ (unit_val P y hy) hq,
    red_int,red_int]
  change _ * sqBit (P.mk x) = _ * sqBit (P.mk y)
  rw [he]
set_option maxHeartbeats 1500000 in
theorem norm_at_zero (P:Over p) {q:K} (hq:q≠0) (x y:ℤ)
    (hl:(lin x y:K)≠0) (hp:P.mk (lin x y)=0)
    (hu:P.mk (lin x y+companion x y)≠0) :
    localBit P.point q (lin x y:K) + localBit P.point q ((lin x y+companion x y:𝓞 K):K) =
      localBit P.point q (Algebra.norm ℤ (lin x y):K) := by
  have he : P.mk (lin x y+companion x y)=P.mk (companion x y) := by
    rw [map_add,hp,zero_add]
  have hc : (companion x y:K)≠0 := by
    intro h
    have hh : companion x y = 0 := RingOfIntegers.coe_injective (by simpa using h)
    exact hu (he.trans (by rw [hh,map_zero]))
  have hmul : (lin x y:K)*(companion x y:K)=(Algebra.norm ℤ (lin x y):K) := by
    simpa only [map_mul,map_intCast] using congrArg (algebraMap (𝓞 K) K) (companion_eq x y)
  rw [same_mk P hq _ _ hu he,←hmul,localBit_symm _ q (_*_),
    localBit_mul _ hl hc,localBit_symm _ _ q,localBit_symm _ (companion x y:K) q]
set_option maxHeartbeats 1500000 in
theorem norm_at_others (P:Over p) {q:K} (hq:q≠0) (x y:ℤ)
    (hn:(Algebra.norm ℤ (lin x y):ZMod p)=0)
    (hp:P.mk (lin x y)≠0) :
    localBit P.point q (lin x y:K) + localBit P.point q ((lin x y+companion x y:𝓞 K):K) = 0 := by
  have hn' : (Algebra.norm ℤ (lin x y):P.res)=0 := by
    exact (map_intCast (algebraMap (ZMod p) P.res) (Algebra.norm ℤ (lin x y))).symm.trans
      ((congrArg (algebraMap (ZMod p) P.res) hn).trans (map_zero _))
  have ht := congrArg P.mk (companion_eq x y)
  rw [map_mul,map_intCast,hn'] at ht
  have he : P.mk (lin x y) = P.mk (lin x y+companion x y) := by
    rw [map_add,(mul_eq_zero.mp ht).resolve_left hp,add_zero]
  rw [←same_mk P hq _ _ hp he,SteinbergSign.sum_self]
set_option maxHeartbeats 1500000 in
theorem norm_nonunit (h2:p≠2) (h3:p≠3) (q:ℚ) (hq:q≠0)
    (hord:∀ P:Over p,ord P.point (q:K)=ord (Rational.place p) q)
    (hlift:∀ (P:Over p) (n:ℚ), n≠0 → localBit P.point (q:K) (n:K) =
      (Module.finrank (ZMod p) P.res:ZMod 2)*localBit (Rational.place p) q n)
    (x y:ℤ) (hl:(lin x y:K)≠0) (hy:(y:ZMod p)≠0)
    (hn:(Algebra.norm ℤ (lin x y):ZMod p)=0) :
    ∑ P:Over p, localBit P.point (q:K) (lin x y:K) =
      localBit (Rational.place p) q (Algebra.norm ℤ (lin x y):ℚ) := by
  obtain ⟨P,hP,hdeg,hrest⟩ := linear_unique h2 h3 x y hy hn
  obtain ⟨hu,hs⟩ := companion_sq h2 h3 x y hy hn
  have h0 : ∑ Q:Over p, localBit Q.point (q:K) ((lin x y+companion x y:𝓞 K):K) = 0 := by
    rw [at_unit h2 h3 q hq hord _ hu, sqBit,ite_eq_left hs,mul_zero]
  have hn' : (Algebra.norm ℤ (lin x y):ℚ)≠0 := by
    apply Int.cast_ne_zero.mpr
    apply Algebra.norm_ne_zero_iff.mpr
    intro h
    exact hl (by rw [h];simp)
  have hlq := hlift P _ hn'
  rw [Rat.cast_intCast,hdeg,Nat.cast_one,one_mul] at hlq
  rw [←add_zero (∑ Q:Over p,localBit Q.point (q:K) (lin x y:K)),←h0,
    ←Finset.sum_add_distrib,Finset.sum_eq_single P]
  · exact (norm_at_zero P (Rat.cast_ne_zero.mpr hq) x y hl hP (res_ne h2 h3 _ hu P)).trans hlq
  · exact fun Q _ hne => norm_at_others Q (Rat.cast_ne_zero.mpr hq) x y hn (hrest Q hne)
  · simp
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10CubicLinearE
namespace FctCube10.CubicQR
open FctCube10.PureCubic (K a)
open Rational
namespace LinearOne
theorem rational_identity {x y n : ℚ} (hx:x≠0) (hy:y≠0) (hm:y+x≠0) (hn:n≠0) :
    let m := y+x
    h.bit (y/m) (1/m) + h.bit (y/m) n + h.bit (1/m) (-1) =
      h.bit y (x*n) + h.bit m (-(x*n)) := by
  intro m
  have hM : m≠0 := hm
  have hc : y/m≠0 := div_ne_zero hy hM
  have h1 : 1-y/m = x/m := by unfold m;field_simp;ring
  have h2 : y/m≠1 := by intro he; rw [he,sub_self] at h1; exact div_ne_zero hx hM h1.symm
  have hs := h.steinberg hc h2
  rw [h1,h.right_div hc hx hM] at hs
  have hh : h.bit (y/m) m = h.bit (y/m) x := by
    apply add_left_cancel (a:=h.bit (y/m) x)
    rw [hs,SteinbergSign.sum_self]
  have hneg : (-1:ℚ)≠0 := by norm_num
  rw [one_div,h.right_inv hc hM,hh,← h.right_mul hc hx hn,
    h.left_div hy hM (mul_ne_zero hx hn), h.left_inv hM hneg,
    ← neg_one_mul (x*n),h.right_mul hM hneg (mul_ne_zero hx hn)]
  abel
theorem linear_expansion (H:SteinbergSign K)
    (project : ∀ {q X Y : ℚ}, q≠0 → ((X:K)+(Y:K)*a)≠0 →
      H.bit (q:K) ((X:K)+(Y:K)*a)=h.bit q (X^3+2*Y^3))
    {x y:ℚ} (hx:x≠0) (hy:y≠0) (hm:y+x≠0) (hn:x^3+2*y^3≠0)
    (ha:(1-a:K)≠0) (hb:(x:K)+y*a≠0) :
    let n := x*(x^3+2*y^3)
    H.bit (1-a) ((x:K)+y*a) = h.bit y n + h.bit (y+x) (-n) := by
  intro n
  let m := y+x
  have hM : m≠0 := hm
  have hc : y/m≠0 := div_ne_zero hy hM
  have hd : 1/m≠0 := div_ne_zero one_ne_zero hM
  have hD : ((1/m:ℚ):K)≠0 := by exact_mod_cast hd
  have hP : H.bit ((y/m:ℚ):K) ((1/m:ℚ):K) = h.bit (y/m) (1/m) := by
    have he := project (X:=1/m) (Y:=0) hc (by simpa using hD)
    simpa only [Rat.cast_zero,zero_mul,add_zero,zero_pow (by decide : (3:ℕ)≠0),mul_zero,h.right_cube hc hd] using he
  have hA : H.bit (1-a) ((1/m:ℚ):K) = h.bit (1/m) (-1) := by
    rw [H.symmetric ha hD]
    have he := project (X:=1) (Y:=-1) hd (by simpa [sub_eq_add_neg] using ha)
    norm_num at he
    simpa [sub_eq_add_neg] using he
  have hh := H.integral_linear (d:=1) (x:=(x:K)) (y:=(y:K)) (a:=a) one_ne_zero
    (by exact_mod_cast hy) (by rw [one_mul]; exact_mod_cast hm) (by simpa using ha) hb
  simp only [one_mul] at hh
  rw [show (y:K)/(y+x:K)=((y/m:ℚ):K) by unfold m; push_cast; rfl,
    show 1/(y+x:K)=((1/m:ℚ):K) by unfold m; push_cast; rfl,
    hP,project hc hb,hA] at hh
  exact hh.trans (rational_identity hx hy hm hn)
end LinearOne
theorem d1_linear_bit (H:SteinbergSign K)
    (project : ∀ {q X Y : ℚ}, q≠0 → ((X:K)+(Y:K)*a)≠0 →
      H.bit (q:K) ((X:K)+(Y:K)*a)=h.bit q (X^3+2*Y^3))
    {x y:ℤ} (hx:x % 2=1) :
    H.bit (1-a) ((x:K)+y*a) = linearE x y := by
  have hA : (1-a:K)≠0 := by
    simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-1) (by decide))
  have hxQ := odd_int_ne hx
  have hxK : (x:K)≠0 := by exact_mod_cast (show x≠0 by omega)
  have projectA {q:ℚ} (hq:q≠0) : H.bit (q:K) (1-a) = h.bit q (-1) := by
    have h0 := project (X:=1) (Y:=-1) hq (by simpa [sub_eq_add_neg] using hA)
    norm_num at h0
    simpa [sub_eq_add_neg] using h0
  have hxsign : H.bit (1-a) (x:K)=eps x := by
    have hh := projectA hxQ
    have hxcast : ((x:ℚ):K)=(x:K) := by norm_cast
    rw [hxcast] at hh
    rw [H.symmetric hA hxK,hh,h.symmetric hxQ (by norm_num),h_neg_odd hx]
  by_cases hy : y=0
  · subst y
    simpa [LinearOne.linear_cast] using hxsign
  by_cases hm : y+x=0
  · have he : (x:K)+y*a=(x:K)*(1-a) := by rw [show y= -x by omega]; push_cast; ring
    have hn := projectA (q:=-1) (by norm_num)
    norm_num at hn
    rw [he,H.right_mul hA hxK hA,hxsign,H.diagonal hA,H.symmetric hA (by norm_num),hn,
      h_neg_neg,LinearOne.linear_cast,ite_eq_right (show ¬y % 4=0 by omega)]
  have hn : (x^3+2*y^3) % 2=1 := by
    have he : (((x^3+2*y^3:ℤ):ZMod 2))=1 := by
      push_cast
      rw [odd_cast hx,show (2:ZMod 2)=0 by decide,zero_mul,add_zero,one_pow]
    have ht := ZMod.val_intCast (n:=2) (x^3+2*y^3)
    rw [he] at ht
    exact ht.symm
  have hh := LinearOne.linear_expansion H project hxQ (Int.cast_ne_zero.mpr hy)
    (by exact_mod_cast hm) (by exact_mod_cast (show x^3+2*y^3≠0 by omega))
    hA (by simpa using (linear_ne (y:=y) hx))
  have he := LinearOne.calculation hx hy hm
  dsimp only at hh he
  push_cast at hh he
  exact hh.trans he
end FctCube10.CubicQR
end
section
-- C10S2FromLinearTransport
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
open S2Residue
noncomputable section
def LinearTransport (H : SteinbergSign K) : Prop :=
  ∀ {q X Y : ℚ}, q≠0 → ((X:K)+(Y:K)*a)≠0 →
    H.bit (q:K) ((X:K)+(Y:K)*a)=Rational.h.bit q (X^3+2*Y^3)
def rationalBitInputs : RationalBitInputs Rational.h := by
  refine ⟨?_, @Rational.h_three_mod_four⟩
  intro p q hp hq hpq r hr
  exact @Rational.h_one_mod_eight p q r hp hq hpq hr
theorem odd_linear_norm {x y : ℤ} (hx:x % 2=1) : (x^3+2*y^3) % 2=1 := by
  have hc : (((x^3+2*y^3):ℤ):ZMod 2)=1 := by
    push_cast
    rw [odd_cast hx,show (2:ZMod 2)=0 by decide,zero_mul,add_zero,one_pow]
  have hv := ZMod.val_intCast (n:=2) (x^3+2*y^3)
  rw [hc] at hv
  exact hv.symm
theorem neg_three_linear (H : SteinbergSign K) (P : LinearTransport H)
    (x y : ℤ) (hx:x % 2=1) : H.bit (-3) ((x:K)+y*a)=0 := by
  have hp := P (q:=-3) (X:=x) (Y:=y) (by norm_num) (by
    simpa using linear_ne (y:=y) hx)
  push_cast at hp
  rw [hp]
  have hh := Rational.h_neg_three (b:=1) (odd_linear_norm (y:=y) hx) (by decide)
  push_cast at hh
  simpa using hh
theorem neg_fifteen_linear (H : SteinbergSign K) (P : LinearTransport H)
    (x y : ℤ) (hx:x % 2=1) : H.bit (-15) ((x:K)+y*a)=0 := by
  have hp := P (q:=-15) (X:=x) (Y:=y) (by norm_num) (by
    simpa using linear_ne (y:=y) hx)
  push_cast at hp
  rw [hp]
  have hn : (x^3+2*y^3:ℤ)≠0 := by have h := odd_linear_norm (y:=y) hx; omega
  apply Rational.h_neg_fifteen
  exact_mod_cast hn
theorem row2_const : ∀ q : ZMod 4, (row₂ q).1.val % 2=1 := by decide +kernel
theorem S2.from_linear_transport (σ : K →+* ℝ)
    (P : LinearTransport (Tame.H σ))
    (hE : ∀ x y : ℤ, x % 2=1 → (Tame.H σ).bit (1-a) ((x:K)+y*a) = linearE x y)
    {u v z : ℤ} {α : K} (hc : IsCoprime u v) (hu : u % 2=1) (hz : ¬(3:ℤ) ∣ z)
    (he : u^3-2*v^3=z^5) (ha : α≠0) (hee : q u v = PureCubic.eps 2*α^5) : False := by
  let H := Tame.H σ
  obtain ⟨f,g,hf,hg,hfr,hgr⟩ := actual_rows hu he hee
  have hf0 : f.1 % 2=1 := by
    obtain ⟨hh,_⟩ := common_bits ((u:ZMod 4)*v)
    rw [← hfr] at hh
    change (f.1:ZMod 4).val % 2=1 at hh
    have hv := ZMod.val_intCast (n:=4) f.1
    omega
  have hg0 : g.1 % 2=1 := by
    have hh := row2_const ((u:ZMod 4)*v)
    rw [← hgr] at hh
    change (g.1:ZMod 4).val % 2=1 at hh
    have hv := ZMod.val_intCast (n:=4) g.1
    omega
  have hQ₁ : H.bit (-3) (actualR1 z α)=0 := by
    rw [hf]
    exact cubic_zero_of_linear H (by norm_num) (neg_three_linear H P) hf0
  have hQ₂ : H.bit (-15) (actualR2 z α)=0 := by
    rw [hg]
    exact cubic_zero_of_linear H (by norm_num) (neg_fifteen_linear H P) hg0
  have hh (x y : ℤ) (hx:x % 2=1) : H.bit (1-2*a) ((x:K)+y*a) = linearL x y :=
    d2_linear_bit H Rational.h rationalBitInputs P hx
  obtain ⟨hP₁,hP₂⟩ := force σ hc hz he ha hee
  apply full_contradiction_from_bits H hE hh hu he ha hee hQ₁ hQ₂
  exact (by rwa [hP₁,hP₂,add_zero] :
    (Tame.H σ).bit (D b1) (c z α-b1) + (Tame.H σ).bit (D b2) (c z α-b2)=0)
end
end FctCube10.CubicQR
end
section
-- C10CubicM1Five
open NumberField IsDedekindDomain FctCube10.CubicQR FctCube10.CubicQR.Tame
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1400000 in
theorem at_five_linear (P:Place) (hp : (5:O ⧸ P.asIdeal)=0)
    (ha₀:Ideal.Quotient.mk P.asIdeal A=3)
    {u v z:ℤ} {α:K} (hc:IsCoprime u v) (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee:(u:K)-v*a=eps (-1)*α^5) :
    localBit P (D b1) (r1 z α)+localBit P (D b2) (r2 z α)=0 := by
  letI : CharP (O ⧸ P.asIdeal) 5 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr (by simpa using hp)
  let ψ : ZMod 5 →+* (O ⧸ P.asIdeal) := ZMod.castHom (dvd_refl 5) _
  obtain ⟨φ,ha⟩ := specialise (t:=(53:ZMod 125)) (by decide)
  have htop : ψ (rho5 (φ A))=Ideal.Quotient.mk P.asIdeal A := by
    rw [ha,show rho5 53=3 by decide,map_ofNat,ha₀]
  obtain ⟨γ,hg,h5⟩ := γexists ee
  obtain ⟨hv1,hv2⟩ := num_spec z hα hg
  obtain ⟨h1,h2⟩ := r_ne he hα ee
  obtain ⟨hγ,hcase⟩ := five_values φ ha hc he hα ee hg h5
  have hd : rho5 (φ (γ^3))≠0 := by rw [map_pow,map_pow];exact pow_ne_zero _ hγ
  have hs : IsSquare (ψ 4) := by
    rw [show (4:ZMod 5)=2*2 by decide,map_mul]
    exact ⟨_,rfl⟩
  rcases hcase with ⟨hr,hr'⟩|⟨hr,hr'⟩
  · have ht₁ := five_quot P φ ha ψ htop hv1 hd 4 (by decide) (by rw [show (5:ZMod 25)*(↑(4:ℕ))=20 by decide];exact hr)
    have ht₂ := five_quot P φ ha ψ htop hv2 hd 1 (by decide) (by rw [show (5:ZMod 25)*(↑(1:ℕ))=5 by decide];exact hr')
    apply five_common P h1 h2 ht₁.1 ht₂.1
    rw [ht₁.2];exact hs
  · have ht₁ := frac_eval P (rho5.comp φ) ψ htop hv1 hd (by decide : (4:ZMod 5)≠0) hr
    have ht₂ := frac_eval P (rho5.comp φ) ψ htop hv2 hd (by decide : (4:ZMod 5)≠0) hr'
    have hv : IsSquare (Tame.red P (r1 z α)) := by rw [ht₁.2];exact hs
    rw [join_bit P h1 h2,localBit_units P (e_val P) ht₁.1,localBit_units P (e_val P) ht₂.1,
      five_simple P h1 ht₁.1 hv,zero_add,zero_add]
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10TameLinear
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
set_option maxHeartbeats 1500000 in
theorem at_scale (h2:p≠2) (h3:p≠3) (q:ℚ) (hq:q≠0) :
    ∑ P:Over p, localBit P.point (q:K) (p:K) =
      localBit (Rational.place p) q (Algebra.norm ℚ (p:K)) := by
  have hp:(p:ℚ)≠0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  have h (P:Over p) : localBit P.point (q:K) (p:K) =
      (Module.finrank (ZMod p) P.res:ZMod 2)*localBit (Rational.place p) q (p:ℚ) := by
    simpa only [Rat.cast_natCast] using rat_lift h2 h3 P q p hq hp
  simp_rw [h]
  rw [←Finset.sum_mul,←Nat.cast_sum,degree_sum h2 h3,Algebra.norm_natCast,degree,
    localBit_symm (Rational.place p) q ((p:ℚ)^3),pow_succ,pow_two,
    localBit_mul _ (mul_ne_zero hp hp) hp,localBit_mul _ hp hp,
    SteinbergSign.sum_self,zero_add,localBit_symm (Rational.place p) (p:ℚ) q,
    show ((3:ℕ):ZMod 2)=1 by decide,one_mul]
set_option maxHeartbeats 1500000 in
theorem linear_primitive (h2:p≠2) (h3:p≠3) (q:ℚ) (hq:q≠0) (x y:ℤ)
    (hxy:(x:ZMod p)≠0 ∨ (y:ZMod p)≠0) (hz:(x:K)+y*a≠0) :
    ∑ P:Over p, localBit P.point (q:K) ((x:K)+y*a) =
      localBit (Rational.place p) q (Algebra.norm ℚ ((x:K)+y*a)) := by
  have hl : (lin x y:K)=(x:K)+y*a := by
    change algebraMap (𝓞 K) K (lin x y)=_
    rw [lin,map_add,map_mul,map_intCast,map_intCast]; rfl
  have hn : Algebra.norm ℚ ((x:K)+y*a) = (Algebra.norm ℤ (lin x y):ℚ) := by
    rw [lin_norm]
    simpa [N] using norm_q x y 0
  have hord := fun P:Over p => ord_rat h2 h3 P q hq
  rw [hn,←hl]
  by_cases hw : (Algebra.norm ℤ (lin x y) : ZMod p) = 0
  · have hy : (y:ZMod p)≠0 := by
      intro hy
      have hx := hxy.resolve_right (not_not.mpr hy)
      rw [lin_norm] at hw
      push_cast at hw
      simp [hy,hx] at hw
    exact norm_nonunit h2 h3 q hq hord (fun P n h => rat_lift h2 h3 P q n hq h)
      x y (ne_of_eq_of_ne hl hz) hy hw
  · have hd : ¬(p:ℤ)∣Algebra.norm ℤ (lin x y) :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw
    rw [at_unit h2 h3 q hq hord _ hw,localBit_symm,localBit_unit_left _
      (Rational.place_unit p _ hd) hq]
    by_cases hsq : IsSquare (Algebra.norm ℤ (lin x y) : ZMod p) <;>
      simp [sqBit,Rational.square_red,hsq]
set_option maxHeartbeats 1500000 in
theorem at_linear (h2:p≠2) (h3:p≠3) (q:ℚ) (x y:ℤ) (hq:q≠0) (hz:(x:K)+y*a≠0) :
    ∑ P:Over p, localBit P.point (q:K) ((x:K)+y*a) =
      localBit (Rational.place p) q (Algebra.norm ℚ ((x:K)+y*a)) :=
  clear_xy q hq (linear_primitive h2 h3 q hq) (at_scale h2 h3 q hq) x y hz
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10M1Conditional
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
open FctCube10.PureCubic.Five.CubicM1
noncomputable section
theorem m1_rows_bits : ∀ q : ZMod 4,
    (CubicM1.row₁ q).1.val % 2 = 1 ∧ (CubicM1.row₁ q).2.1.val % 2 = 1 ∧
    (mul (CubicM1.row₁ q) (CubicM1.row₂ q)).1.val % 2 = 1 ∧
    (mul (CubicM1.row₁ q) (CubicM1.row₂ q)).2.1.val % 2 = 1 ∧
    S2Residue.eBit (mul (CubicM1.row₁ q) (CubicM1.row₂ q)) = 0 := by decide +kernel
theorem m1_from_linear_and_local (H : SteinbergSign K)
    (hE : ∀ x y : ℤ, x % 2=1 → H.bit (1-a) ((x:K)+y*a)=linearE x y)
    (hL : ∀ x y : ℤ, x % 2=1 → H.bit (1-2*a) ((x:K)+y*a)=linearL x y)
    {u v z:ℤ} {α:K} (hu:u % 2=1) (he:u^3-2*v^3=z^5) (ha:α≠0)
    (hee:(u:K)-(v:K)*a=PureCubic.eps (-1)*α^5)
    (hPl:H.bit (D b1) (r1 z α)+H.bit (D b2) (r2 z α)=0) : False := by
  let R₁ := α^8*r1 z α
  let R₂ := α^8*r2 z α
  obtain ⟨f,g,hf,hg,hfr,hgr⟩ := actual_rows hu he ha hee
  have hf' : R₁=(f.1:K)+f.2.1*a+f.2.2*a^2 := hf
  have hg' : R₂=(g.1:K)+g.2.1*a+g.2.2*a^2 := hg
  have hrg : CubicM1.red4 (mul f g) = mul (CubicM1.row₁ ((u:ZMod 4)*v))
      (CubicM1.row₂ ((u:ZMod 4)*v)) := by
    have h := S2Residue.red4_mul f g
    change CubicM1.red4 (mul f g)=mul (CubicM1.red4 f) (CubicM1.red4 g) at h
    rw [h,hfr,hgr]
  obtain ⟨hfx,hfy,hMx,hMy,hbit⟩ := m1_rows_bits ((u:ZMod 4)*v)
  rw [←hfr] at hfx hfy
  rw [←hrg] at hMx hMy hbit
  have odd_of_val {x:ℤ} (h:(x:ZMod 4).val % 2=1) : x % 2=1 := by
    have h4 := ZMod.val_intCast (n:=4) x
    omega
  have h₁ : H.bit (1-2*a) R₁ = 1 := by
    rw [hf']
    exact cubicL H hL (odd_of_val hfx) (odd_of_val hfy)
  have h₀ : H.bit (1-a) (R₁*R₂)=0 := by
    rw [hf',hg',S2.combine_coords,cubicE H hE (odd_of_val hMx) (odd_of_val hMy)]
    exact hbit
  have he₀ : (1-a:K)≠0 := by simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-1) (by decide))
  have hL₀ : (1-2*a:K)≠0 := by simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-2) (by decide))
  have hs₀ : (1+a:K)≠0 := by simpa using (linear_ne (x:=1) (y:=1) (by decide))
  have hR := r_ne he ha hee
  have hR₁ : R₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hR.1
  have hR₂ : R₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hR.2
  have hD₁ : D b1 = ((1:K)*(1-2*a)^2)*((1-a)*(1-2*a)) := by rw [d1];ring
  have hD₂ : D b2 = ((1:K)*((1+a)*(1-2*a))^2)*(1-a) := by rw [d2];ring
  have hhPl : H.bit (D b1) R₁+H.bit (D b2) R₂=0 := by
    change H.bit (D b1) (α^8*r1 z α)+H.bit (D b2) (α^8*r2 z α)=0
    rw [show α^8=(α^4)^2 by ring,scale_arg_sq H d1_ne hR.1 (pow_ne_zero _ ha),
      scale_arg_sq H d2_ne hR.2 (pow_ne_zero _ ha)]
    exact hPl
  have hone₁ : H.bit 1 R₁=0 := by rw [H.symmetric one_ne_zero hR₁,H.right_one hR₁]
  have hone₂ : H.bit 1 R₂=0 := by rw [H.symmetric one_ne_zero hR₂,H.right_one hR₂]
  exact odd_sign_contradiction H he₀ hL₀ one_ne_zero one_ne_zero hL₀
    (mul_ne_zero hs₀ hL₀) hR₁ hR₂ hD₁ hD₂ hone₁ hone₂ hhPl h₀ h₁
end
end FctCube10.CubicQR
end
section
-- C10S2SingleBridge
namespace FctCube10.CubicQR
open FctCube10.PureCubic FctCube10.PureCubic.Five
theorem S2.cut_of_linear_transport (P : LinearTransport (Tame.H realEmbedding)) :
    SpecializedCut 2 := by
  intro u v z α _ _ hc hu hz he ha hee
  exact False.elim (S2.from_linear_transport realEmbedding P
    (fun _ _ hx => d1_linear_bit (Tame.H realEmbedding) P hx) hc hu hz he ha hee)
end FctCube10.CubicQR
end
