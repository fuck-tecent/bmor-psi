import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk003

-- FaltMumfordActualSharedSupportDraft
section
open scoped nonZeroDivisors
open Polynomial
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance sharedAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
abbrev sharedF : ℚ[X] := X^(2*g+1)+C c
theorem primitiveAffineIdeal_same_mul (p q v : ℚ[X])
    (h : p*q ∣ sharedF g c-v^2) (hcop : IsCoprime (p*q) (sharedF g c)) :
    primitiveAffineIdeal g c p v * primitiveAffineIdeal g c q v =
      primitiveAffineIdeal g c (p*q) v := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,b,hab⟩ := hcop
  let A := (a+b*r)*q
  let D := b*v*C (1/2:ℚ)
  have hhalf : C (1/2:ℚ) * (2:ℚ[X]) = 1 := by
    have he := congrArg (C : ℚ →+* ℚ[X]) (show (1/2:ℚ)*2=1 by norm_num)
    simpa only [map_mul,map_ofNat,map_one] using he
  have hBez : A*p+0*q+D*(2*v)=1 := by
    calc
      _ = a*(p*q)+b*((p*q)*r+v^2*(C (1/2:ℚ)*2)) := by dsimp [A,D]; ring
      _ = a*(p*q)+b*(sharedF g c) := by
        rw [hhalf,mul_one,show (p*q)*r+v^2=sharedF g c by linear_combination -hr]
      _ = _ := hab
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have hb : i A*i p+0*i q+i D*(2*i v)=1 := by
    simpa only [map_add,map_mul,map_zero,map_ofNat,map_one] using congrArg i hBez
  have hNv : y^2-(i v)^2=(i p*i q)*i r := by
    have hy : y^2=i (sharedF g c) := DotFaltAffineIntegral.yA_sq (2*g+1) c
    rw [hy]
    simpa only [map_sub,map_pow,map_mul] using congrArg i hr
  change Ideal.span ({i p,i v+y} : Set (CurveAffineIntegers g c)) *
    Ideal.span {i q,i v+y} = Ideal.span {i (p*q),i v+y}
  rw [map_mul,add_comm (i v) y]
  exact same_mumford_product_of_bezout (i p) (i q) (i v) y (i r) (i A) 0 (i D) hNv hb
theorem primitiveAffineIdeal_congr_ordinate (p v w : ℚ[X]) (h : p ∣ v-w) :
    primitiveAffineIdeal g c p v = primitiveAffineIdeal g c p w := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have hi : i p ∣ i v-i w := by simpa only [map_sub] using map_dvd i h
  change Ideal.span ({i p,i v+y} : Set (CurveAffineIntegers g c)) =
    Ideal.span {i p,i w+y}
  rw [add_comm (i v) y,add_comm (i w) y]
  exact mumford_span_congr_of_dvd (i p) y (i v) (i w) hi
theorem primitiveAffineIdeal_ne_zero (hc : c ≠ 0) (p v : ℚ[X]) (hp : p ≠ 0) :
    primitiveAffineIdeal g c p v ≠ 0 := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let e := quadraticAffineIntegralEquiv g c hc
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have he (a b : ℚ[X]) : e ⟨a,b⟩ = i a+i b*y := quadraticAffineIntegralEquiv_pair g c hc a b
  have hi : Function.Injective i := by
    intro a b h
    apply congrArg QuadraticAlgebra.re (e.injective (show e ⟨a,0⟩=e ⟨b,0⟩ from ?_))
    simpa only [he,map_zero,zero_mul,add_zero] using h
  have hmem : i p ∈ primitiveAffineIdeal g c p v :=
    Ideal.subset_span (by simp [primitiveAffineIdeal,i])
  intro hz
  rw [hz] at hmem
  exact hp (hi ((Ideal.mem_bot.mp hmem).trans (map_zero i).symm))
def primitiveAffineIdealNZ (hc : c ≠ 0) (p v : ℚ[X]) (hp : p ≠ 0) :
    (Ideal (CurveAffineIntegers g c))⁰ :=
  ⟨primitiveAffineIdeal g c p v,
    mem_nonZeroDivisors_iff_ne_zero.mpr (primitiveAffineIdeal_ne_zero g c hc p v hp)⟩
def primitiveAffineClass (hc : c ≠ 0) (p v : ℚ[X]) (hp : p ≠ 0) :
    ClassGroup (CurveAffineIntegers g c) :=
  ClassGroup.mk0 (primitiveAffineIdealNZ g c hc p v hp)
theorem primitiveAffineClass_same_mul (hc : c ≠ 0) (p q v : ℚ[X])
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p*q ∣ sharedF g c-v^2) (hcop : IsCoprime (p*q) (sharedF g c)) :
    primitiveAffineClass g c hc p v hp * primitiveAffineClass g c hc q v hq =
      primitiveAffineClass g c hc (p*q) v (mul_ne_zero hp hq) := by
  let j : (Ideal (CurveAffineIntegers g c))⁰ →* ClassGroup (CurveAffineIntegers g c) :=
    ClassGroup.mk0
  let R₁ := primitiveAffineIdealNZ g c hc p v hp
  let R₂ := primitiveAffineIdealNZ g c hc q v hq
  let R₃ := primitiveAffineIdealNZ g c hc (p*q) v (mul_ne_zero hp hq)
  change j R₁ * j R₂ = j R₃
  have he : R₁ * R₂ = R₃ := Subtype.ext (primitiveAffineIdeal_same_mul g c p q v h hcop)
  exact (j.map_mul' R₁ R₂).symm.trans (congrArg j he)
theorem primitiveAffineClass_congr_ordinate (hc : c ≠ 0) (p v w : ℚ[X])
    (hp : p ≠ 0) (h : p ∣ v-w) :
    primitiveAffineClass g c hc p v hp = primitiveAffineClass g c hc p w hp :=
  congrArg ClassGroup.mk0 (Subtype.ext (primitiveAffineIdeal_congr_ordinate g c p v w h))
set_option maxHeartbeats 600000 in
theorem primitiveAffineClass_opposite (hc : c ≠ 0) (p v : ℚ[X]) (hp : p ≠ 0)
    (h : p ∣ sharedF g c-v^2) :
    primitiveAffineClass g c hc p (-v) hp = (primitiveAffineClass g c hc p v hp)⁻¹ := by
  obtain ⟨q,hq⟩ := h
  have hSq : Squarefree (sharedF g c) := DotFaltPolynomial.affine_squarefree _ c (by omega) hc
  let j : (Ideal (CurveAffineIntegers g c))⁰ →* ClassGroup (CurveAffineIntegers g c) :=
    ClassGroup.mk0
  let I₁ := primitiveAffineIdealNZ g c hc p v hp
  let I₂ := primitiveAffineIdealNZ g c hc p (-v) hp
  change j I₂ = (j I₁)⁻¹
  apply eq_inv_iff_mul_eq_one.mpr
  have hP : ((I₁*I₂).val : Ideal (CurveAffineIntegers g c)).IsPrincipal := by
    change (primitiveAffineIdeal g c p v * primitiveAffineIdeal g c p (-v)).IsPrincipal
    rw [primitiveAffineIdeal_opposite_mul g c p v q hSq hq]
    exact ⟨_,rfl⟩
  have hOne : j (I₁*I₂) = 1 := (ClassGroup.mk0_eq_one_iff (I₁*I₂).property).mpr hP
  exact (mul_comm (j I₂) (j I₁)).trans ((j.map_mul' I₁ I₂).symm.trans hOne)
end
end DotFaltMumford
end

-- FaltMumfordBranchTorsionDraft
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
theorem branch_prime_sq_not_dvd_norm {R : Type*} [CommRing R] [IsDomain R]
    {f p v : R} (hs : Squarefree f) (hp : ¬ IsUnit p) (hv : p ∣ v) :
    ¬ p^2 ∣ f-v^2 := by
  intro h
  have hv' : p^2 ∣ v^2 := pow_dvd_pow_of_dvd hv 2
  have hf : p*p ∣ f := by
    rw [← pow_two,show f=(f-v^2)+v^2 by ring]
    exact dvd_add h hv'
  exact hp (hs p hf)
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance branchAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem primitiveAffineClass_branch_sq (hc : c ≠ 0) (p v : ℚ[X])
    (hp : p ≠ 0) (hF : p ∣ sharedF g c) (hv : p ∣ v) :
    (primitiveAffineClass g c hc p v hp)^2 = 1 := by
  have hN : p ∣ sharedF g c-v^2 := dvd_sub hF (dvd_pow hv (by decide))
  have hminus : p ∣ v-(-v) := dvd_sub hv (dvd_neg.mpr hv)
  have hs := primitiveAffineClass_congr_ordinate g c hc p v (-v) hp hminus
  have hi := primitiveAffineClass_opposite g c hc p v hp hN
  let a := primitiveAffineClass g c hc p v hp
  have ha : a=a⁻¹ := hs.trans hi
  calc
    a^2 = a*a := pow_two _
    _ = a*a⁻¹ := congrArg (a * ·) ha
    _ = 1 := mul_inv_cancel a
end
end DotFaltMumford
end

-- FaltMumfordPair
section
open Polynomial
namespace DotFaltMumford
variable {K : Type*} [Field K]
def Congruence (f a b : K[X]) : Prop :=
  a ∣ b ^ 2 - f
theorem coprime_compose (f a₁ a₂ b₁ b₂ : K[X]) (hc : IsCoprime a₁ a₂)
    (h₁ : Congruence f a₁ b₁) (h₂ : Congruence f a₂ b₂) :
    ∃ b : K[X], a₁ ∣ b - b₁ ∧ a₂ ∣ b - b₂ ∧ Congruence f (a₁ * a₂) b := by
  obtain ⟨r, s, hrs⟩ := hc
  let b := s * a₂ * b₁ + r * a₁ * b₂
  have e₁ : b - b₁ = a₁ * (r * (b₂ - b₁)) := by
    dsimp [b]
    rw [show s * a₂ = 1 - r * a₁ by rw [← hrs]; ring]
    ring
  have e₂ : b - b₂ = a₂ * (s * (b₁ - b₂)) := by
    dsimp [b]
    rw [show r * a₁ = 1 - s * a₂ by rw [← hrs]; ring]
    ring
  have hd (a b' : K[X]) (h : Congruence f a b') (h' : a ∣ b - b') :
      a ∣ b ^ 2 - f := by
    rw [show b ^ 2 - f = (b - b') * (b + b') + (b' ^ 2 - f) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h' _) h
  exact ⟨b, ⟨_, e₁⟩, ⟨_, e₂⟩, IsCoprime.mul_dvd (show IsCoprime a₁ a₂ from ⟨r, s, hrs⟩) (hd _ _ h₁ ⟨_, e₁⟩) (hd _ _ h₂ ⟨_, e₂⟩)⟩
theorem reduction_square_in_adjoinRoot (f a b : K[X]) (h : Congruence f a b) :
    ∃ a' : K[X], b ^ 2 - f = a * a' ∧ Congruence f a' (-b) ∧
      AdjoinRoot.mk f a * AdjoinRoot.mk f a' = (AdjoinRoot.mk f b) ^ 2 := by
  obtain ⟨a', ha'⟩ := h
  refine ⟨a', ha', ⟨a, ?_⟩, ?_⟩
  · rw [show (-b) ^ 2 = b ^ 2 by ring, ha', mul_comm]
  · have e := congrArg (AdjoinRoot.mk f) ha'
    simpa only [map_sub, map_mul, map_pow, AdjoinRoot.mk_self, sub_zero] using e.symm
theorem square_norm_over_support (f a b : K[X]) (ha : a ≠ 0) (h : Congruence f a b) :
    (a.roots.map (fun x => f.eval x)).prod = (a.roots.map (fun x => b.eval x)).prod ^ 2 := by
  have hval (x : K) (hx : x ∈ a.roots) : f.eval x = (b.eval x) ^ 2 := by
    obtain ⟨g, hg⟩ := h
    have h0 : a.eval x = 0 := (Polynomial.mem_roots ha).mp hx
    have e := congrArg (Polynomial.eval x) hg
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, h0, zero_mul] at e
    exact (sub_eq_zero.mp e).symm
  rw [Multiset.map_congr rfl (fun x hx => hval x hx), Multiset.prod_map_pow]
end DotFaltMumford
end

-- FaltCantorComplementClassDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
theorem same_sign_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y a b d : B) (hq : y^2-z^2=p*q)
    (hbez : a*p+b*q+d*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B)*Ideal.span {q,y+z} = Ideal.span {y+z} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*q,p*(y+z),(y+z)*q,(y+z)*(y+z)}
  change J = Ideal.span ({y+z} : Set B)
  have hfirst : p*q=(y+z)*(y-z) := by linear_combination -hq
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    apply Ideal.mem_span_singleton.mpr
    rcases ht with h|h|h|h
    · exact ⟨y-z,h.trans hfirst⟩
    · exact ⟨p,h.trans (mul_comm _ _)⟩
    · exact ⟨q,h⟩
    · exact ⟨y+z,h⟩
  · apply Ideal.span_le.mpr
    intro t ht
    have ht' := Set.mem_singleton_iff.mp ht
    subst t
    have hn : p*q ∈ J := Ideal.subset_span (by simp)
    have hp : p*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hq' : (y+z)*q ∈ J := Ideal.subset_span (by simp)
    have hyy : (y+z)*(y+z) ∈ J := Ideal.subset_span (by simp)
    rw [hfirst] at hn
    have hd : (y+z)*(2*z) ∈ J := by
      rw [show (y+z)*(2*z)=(y+z)*(y+z)-(y+z)*(y-z) by ring]
      exact J.sub_mem hyy hn
    have hcomb := J.add_mem (J.add_mem (J.mul_mem_left a hp) (J.mul_mem_left b hq'))
      (J.mul_mem_left d hd)
    have he : a*(p*(y+z))+b*((y+z)*q)+d*((y+z)*(2*z))=y+z := by
      calc
        _ = (y+z)*(a*p+b*q+d*(2*z)) := by ring
        _ = _ := by rw [hbez,mul_one]
    exact he ▸ hcomb
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance cantorAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem primitiveAffineIdeal_same_sign_mul
    (u v q : ℚ[X]) (hf : Squarefree ((X : ℚ[X])^(2*g+1)+C c))
    (h : (X^(2*g+1)+C c)-v^2=u*q) :
    primitiveAffineIdeal g c u v * primitiveAffineIdeal g c q v =
      Ideal.span {algebraMap ℚ[X] (CurveAffineIntegers g c) v+DotFaltAffineIntegral.yA (2*g+1) c} := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have htwo : IsUnit (2:ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr two_ne_zero : IsUnit (2:ℚ)).map
      (Polynomial.C : ℚ →+* ℚ[X])
  obtain ⟨a,b,d,hbez⟩ := squarefree_mumford_bezout _ u q v hf h htwo
  have hbez' : i a*i u+i b*i q+i d*(2*i v)=1 := by
    simpa only [map_add,map_mul,map_ofNat,map_one] using congrArg i hbez
  have hq : y^2-(i v)^2=i u*i q := by
    have hy : y^2=i (X^(2*g+1)+C c) := DotFaltAffineIntegral.yA_sq (2*g+1) c
    rw [hy]
    simpa only [map_sub,map_pow,map_mul] using congrArg i h
  change Ideal.span ({i u,i v+y} : Set (CurveAffineIntegers g c)) *
      Ideal.span {i q,i v+y} = Ideal.span {i v+y}
  simp only [add_comm (i v) y]
  exact same_sign_mumford_product_of_bezout (i u) (i q) (i v) y (i a) (i b) (i d) hq hbez'
theorem affine_ordinate_plus_nonzero (hc : c ≠ 0) (v : ℚ[X]) :
    algebraMap ℚ[X] (CurveAffineIntegers g c) v+DotFaltAffineIntegral.yA (2*g+1) c ≠ 0 := by
  let e := quadraticAffineIntegralEquiv g c hc
  have he := quadraticAffineIntegralEquiv_pair g c hc v 1
  simp only [map_one,one_mul] at he
  intro hz
  have hv : (⟨v,1⟩ : CurveReducedPairs g c) = 0 := e.injective (by
    change quadraticAffineIntegralEquiv g c hc ⟨v,1⟩ =
      quadraticAffineIntegralEquiv g c hc 0
    rw [he,hz,map_zero])
  have hv' := congrArg QuadraticAlgebra.im hv
  exact one_ne_zero hv'
def primitiveAffineIdealUnit (hc : c ≠ 0) (u v : ℚ[X]) :
    (Ideal (CurveAffineIntegers g c))⁰ :=
  ⟨primitiveAffineIdeal g c u v, mem_nonZeroDivisors_iff_ne_zero.mpr (by
    intro hz
    have hmem : (algebraMap ℚ[X] (CurveAffineIntegers g c) v+
        DotFaltAffineIntegral.yA (2*g+1) c) ∈ primitiveAffineIdeal g c u v := by
      apply Ideal.subset_span
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))
    rw [hz] at hmem
    exact affine_ordinate_plus_nonzero g c hc v (Ideal.mem_bot.mp hmem))⟩
theorem cantor_complement_class_eq (hc : c ≠ 0)
    (u v q : ℚ[X]) (hq0 : q ≠ 0) (hf : Squarefree ((X : ℚ[X])^(2*g+1)+C c))
    (h : (X^(2*g+1)+C c)-v^2=u*q) :
    ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q (-v)) := by
  have ha : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) =
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v))⁻¹ := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
    exact ⟨_,affine_ordinate_plus_nonzero g c hc v,primitiveAffineIdeal_same_sign_mul g c u v q hf h⟩
  have hb : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q (-v)) =
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v))⁻¹ := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
    let e := quadraticAffineIntegralEquiv g c hc
    have hq : algebraMap ℚ[X] (CurveAffineIntegers g c) q ≠ 0 := by
      intro hz
      have he := quadraticAffineIntegralEquiv_pair g c hc q 0
      simp only [map_zero,zero_mul,add_zero] at he
      have hq' : (⟨q,0⟩ : CurveReducedPairs g c) = 0 := e.injective (by
        change quadraticAffineIntegralEquiv g c hc ⟨q,0⟩ =
          quadraticAffineIntegralEquiv g c hc 0
        rw [he,hz,map_zero])
      exact hq0 (congrArg QuadraticAlgebra.re hq')
    refine ⟨_,hq,?_⟩
    change primitiveAffineIdeal g c q (-v)*primitiveAffineIdeal g c q v = _
    rw [Ideal.mul_comm]
    exact primitiveAffineIdeal_opposite_mul g c q v u hf (h.trans (mul_comm _ _))
  exact ha.trans hb.symm
end
end DotFaltMumford
end

-- FaltAffineClassCRTCompositionDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
private theorem span_pair_of_diff_dvd {B : Type*} [CommRing B]
    {p a b : B} (h : p ∣ a-b) :
    Ideal.span ({p,a} : Set B) = Ideal.span {p,b} := by
  obtain ⟨k,hk⟩ := h
  let J : Ideal B := Ideal.span {p,b}
  let I : Ideal B := Ideal.span {p,a}
  have hpJ : p ∈ J := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
  have hbJ : b ∈ J := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
  have hpI : p ∈ I := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
  have haI : a ∈ I := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
  have haJ : a ∈ J := by
    have he : b+p*k=a := by linear_combination -hk
    exact he ▸ J.add_mem hbJ (J.mul_mem_right _ hpJ)
  have hbI : b ∈ I := by
    have he : a-p*k=b := by linear_combination hk
    exact he ▸ I.sub_mem haI (I.mul_mem_right _ hpI)
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hpJ
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ haJ
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hpI
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hbI
theorem coprime_common_ordinate_product {B : Type*} [CommRing B]
    (p q z : B) (h : IsCoprime p q) :
    Ideal.span ({p,z} : Set B)*Ideal.span {q,z} = Ideal.span {p*q,z} := by
  rw [Ideal.span_pair_mul_span_pair]
  let I : Ideal B := Ideal.span {p*q,p*z,z*q,z*z}
  let J : Ideal B := Ideal.span {p*q,z}
  change I=J
  have hzJ : z ∈ J := Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _)))
  have hpqI : p*q ∈ I := Ideal.subset_span (by simp)
  have hpz : p*z ∈ I := Ideal.subset_span (by simp)
  have hzq : z*q ∈ I := Ideal.subset_span (by simp)
  obtain ⟨a,b,hab⟩ := h
  have hzI : z ∈ I := by
    have hmem := I.add_mem (I.mul_mem_left a hpz) (I.mul_mem_left b hzq)
    have he : a*(p*z)+b*(z*q)=z := by
      calc
        _ = z*(a*p+b*q) := by ring
        _ = z := by rw [hab,mul_one]
    exact he ▸ hmem
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
    · exact J.mul_mem_left _ hzJ
    · exact J.mul_mem_right _ hzJ
    · exact J.mul_mem_left _ hzJ
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hpqI
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hzI
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance CRTcompAffineDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem primitiveAffineIdeal_CRT_mul
    (p q v₁ v₂ v : ℚ[X]) (hcop : IsCoprime p q)
    (hp : p ∣ v-v₁) (hq : q ∣ v-v₂) :
    primitiveAffineIdeal g c p v₁ * primitiveAffineIdeal g c q v₂ =
      primitiveAffineIdeal g c (p*q) v := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have hp' : i p ∣ (i v+y)-(i v₁+y) := by
    rw [show (i v+y)-(i v₁+y)=i v-i v₁ by ring]
    simpa only [map_sub] using (map_dvd i hp)
  have hq' : i q ∣ (i v+y)-(i v₂+y) := by
    rw [show (i v+y)-(i v₂+y)=i v-i v₂ by ring]
    simpa only [map_sub] using (map_dvd i hq)
  change Ideal.span ({i p,i v₁+y} : Set (CurveAffineIntegers g c)) *
      Ideal.span {i q,i v₂+y} = Ideal.span {i (p*q),i v+y}
  rw [← span_pair_of_diff_dvd hp',← span_pair_of_diff_dvd hq',map_mul]
  exact coprime_common_ordinate_product (i p) (i q) (i v+y) (hcop.map i)
theorem primitiveAffineClass_coprime_compose (hc : c ≠ 0)
    (p q v₁ v₂ : ℚ[X]) (hcop : IsCoprime p q)
    (hp : Congruence (X^(2*g+1)+C c) p v₁)
    (hq : Congruence (X^(2*g+1)+C c) q v₂) :
    ∃ v : ℚ[X], Congruence (X^(2*g+1)+C c) (p*q) v ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc (p*q) v) =
        ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v₁)*
          ClassGroup.mk0 (primitiveAffineIdealUnit g c hc q v₂) := by
  obtain ⟨v,hpv,hqv,hcon⟩ := coprime_compose (X^(2*g+1)+C c) p q v₁ v₂ hcop hp hq
  refine ⟨v,hcon,?_⟩
  let j : (Ideal (CurveAffineIntegers g c))⁰ →* ClassGroup (CurveAffineIntegers g c) :=
    ClassGroup.mk0
  let R₁ := primitiveAffineIdealUnit g c hc p v₁
  let R₂ := primitiveAffineIdealUnit g c hc q v₂
  change j (primitiveAffineIdealUnit g c hc (p*q) v) = j R₁ * j R₂
  have hR : primitiveAffineIdealUnit g c hc (p*q) v = R₁ * R₂ :=
    Subtype.ext (primitiveAffineIdeal_CRT_mul g c p q v₁ v₂ v hcop hpv hqv).symm
  calc
    j (primitiveAffineIdealUnit g c hc (p*q) v) = j (R₁ * R₂) := congrArg j hR
    _ = j R₁ * j R₂ := j.map_mul' R₁ R₂
end
end DotFaltMumford
end

-- FaltMumfordNormEval
section
open Polynomial
noncomputable section
namespace DotFaltMumford
variable {K : Type*} [Field K]
theorem norm_sub_adjoinRoot_eq_eval (u : K[X]) (hu : u.Monic) (α : K) :
    Algebra.norm K (algebraMap K (AdjoinRoot u) α - AdjoinRoot.root u) = u.eval α := by
  classical
  let p := AdjoinRoot.powerBasis hu.ne_zero
  have hp : p.gen = AdjoinRoot.root u := rfl
  have hm : minpoly K p.gen = u := by
    rw [hp, AdjoinRoot.minpoly_root hu.ne_zero, hu.leadingCoeff, inv_one, C_1, mul_one]
  have hchar : (Algebra.leftMulMatrix p.basis p.gen).charpoly = u :=
    (charpoly_leftMulMatrix p).trans hm
  have hscalar :
      Algebra.leftMulMatrix p.basis (algebraMap K (AdjoinRoot u) α) =
        Matrix.scalar (Fin p.dim) α := by
    rw [(Algebra.leftMulMatrix p.basis).commutes]
    try rfl
  calc
    _ = (Algebra.leftMulMatrix p.basis (algebraMap K (AdjoinRoot u) α -
        AdjoinRoot.root u)).det := Algebra.norm_eq_matrix_det p.basis _
    _ = (Matrix.scalar (Fin p.dim) α - Algebra.leftMulMatrix p.basis p.gen).det := by
      rw [map_sub,hscalar,hp]
    _ = (Algebra.leftMulMatrix p.basis p.gen).charpoly.eval α :=
      (Matrix.eval_charpoly _ _).symm
    _ = _ := congrArg (fun f : K[X] => f.eval α) hchar
end DotFaltMumford
end
end

-- FaltHyperellipticRootReciprocity
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
noncomputable def rootEval (P Q : K[X]) : K :=
  (P.roots.map Q.eval).prod
private theorem rootEval_expand (P Q : K[X]) (hP : P.Splits) (hQ : Q.Splits) :
    rootEval P Q = Q.leadingCoeff ^ P.natDegree *
      ((P.roots ×ˢ Q.roots).map fun xy => xy.1-xy.2).prod := by
  unfold rootEval
  simp_rw [hQ.eval_eq_prod_roots]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ←hP.natDegree_eq_card_roots,Multiset.prod_map_product_eq_prod_prod]
theorem rootEval_swap (P Q : K[X]) (hP : P.Splits) (hQ : Q.Splits) :
    P.leadingCoeff^Q.natDegree * rootEval P Q =
      (-1 : K)^(P.natDegree*Q.natDegree) * Q.leadingCoeff^P.natDegree * rootEval Q P := by
  have hs : ((P.roots ×ˢ Q.roots).map fun xy => xy.1-xy.2).prod =
      (-1 : K)^(P.natDegree*Q.natDegree) *
        ((Q.roots ×ˢ P.roots).map fun xy => xy.1-xy.2).prod := by
    calc
      _ = ((Q.roots ×ˢ P.roots).map fun xy => (-1:K)*(xy.1-xy.2)).prod := by
        rw [←Multiset.map_swap_product, Multiset.map_map]
        congr 1
        apply congrArg (fun f : K × K → K => (Q.roots ×ˢ P.roots).map f)
        funext xy
        simp only [Function.comp_apply,Prod.swap]
        ring
      _ = _ := by
        rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,Multiset.card_product,
          ←hP.natDegree_eq_card_roots,←hQ.natDegree_eq_card_roots,Nat.mul_comm Q.natDegree]
  rw [rootEval_expand P Q hP hQ,rootEval_expand Q P hQ hP,hs]
  ring
theorem rootEval_congr (P Q R : K[X])
    (h : ∀ z ∈ P.roots, Q.eval z = R.eval z) :
    rootEval P Q = rootEval P R := by
  unfold rootEval
  rw [Multiset.map_congr rfl h]
theorem rootEval_mul (P Q R : K[X]) :
    rootEval P (Q*R) = rootEval P Q * rootEval P R := by
  simp only [rootEval,eval_mul,Multiset.prod_map_mul]
theorem hyp_rootEval_norm_on_line (a b q f : K[X]) :
    rootEval (a+b*q) (a^2-b^2*f) =
      rootEval (a+b*q) b ^ 2 * rootEval (a+b*q) (q^2-f) := by
  by_cases hw : a+b*q=0
  · simp [rootEval,hw]
  rw [pow_two (rootEval (a+b*q) b),←rootEval_mul,←rootEval_mul]
  apply rootEval_congr
  intro z hz
  have h : a.eval z + b.eval z*q.eval z=0 := by
    simpa only [IsRoot.def,eval_add,eval_mul] using (mem_roots hw).mp hz
  have ha : a.eval z=-(b.eval z*q.eval z) := eq_neg_of_add_eq_zero_left h
  simp only [eval_sub,eval_mul,eval_pow,ha]
  ring
theorem hyp_rootEval_norm_on_ordinate (a b q f : K[X]) :
    rootEval b (a^2-b^2*f) = rootEval b (a+b*q)^2 := by
  by_cases hb : b=0
  · simp [rootEval,hb]
  rw [pow_two (rootEval b (a+b*q)),←rootEval_mul]
  apply rootEval_congr
  intro z hz
  have he : b.eval z=0 := (mem_roots hb).mp hz
  simp [eval_sub,eval_mul,eval_pow,eval_add,he,pow_two]
end DotFaltReciprocity
end

-- FaltSplitDetNormRootEval
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem norm_mk_eq_rootEval (r s : K[X]) (hr : r.Monic)
    (hrs : r.Splits) (hss : s.Splits) :
    Algebra.norm K (AdjoinRoot.mk r s) = rootEval r s := by
  classical
  let pb := AdjoinRoot.powerBasis hr.ne_zero
  let N := (Algebra.norm K).comp (AdjoinRoot.mk r).toMonoidHom
  have hconst (a : K) : N (C a) = a ^ r.natDegree := by
    change Algebra.norm K (algebraMap K (AdjoinRoot r) a) = _
    rw [Algebra.norm_algebraMap_of_basis pb.basis, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  have hlin (a : K) : N (X - C a) = (-1 : K)^r.natDegree * r.eval a := by
    have he : X - C a = C (-1) * (C a - X) := by
      rw [map_neg, C_1]
      ring
    rw [he, map_mul, hconst]
    congr 1
    exact DotFaltMumford.norm_sub_adjoinRoot_eq_eval r hr a
  change N s = _
  conv_lhs => rw [hss.eq_prod_roots]
  rw [map_mul, hconst, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_apply, hlin, Multiset.prod_map_mul, Multiset.map_const',
    Multiset.prod_replicate, ← hss.natDegree_eq_card_roots, ← pow_mul]
  have hswap := rootEval_swap r s hrs hss
  rw [hr.leadingCoeff, one_pow, one_mul] at hswap
  rw [hswap, rootEval]
  ring
end DotFaltReciprocity
end

-- FaltAdjoinRootNormBaseChange
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L]
private theorem leftMul_mk_coeff (r s : K[X]) (hr : r.Monic)
    (i j : Fin r.natDegree) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hr).basis (AdjoinRoot.mk r s) i j =
      ((s * X^(j : ℕ)) %ₘ r).coeff (i : ℕ) := by
  have hb := Algebra.leftMulMatrix_eq_repr_mul
    (AdjoinRoot.powerBasis' hr).basis (AdjoinRoot.mk r s) i j
  have hj : (AdjoinRoot.powerBasis' hr).basis j = (AdjoinRoot.mk r X)^(j : ℕ) :=
    (AdjoinRoot.powerBasis' hr).basis_eq_pow j
  refine hb.trans ?_
  rw [hj, ← map_pow, ← map_mul]
  change (AdjoinRoot.powerBasisAux' hr).repr
    (AdjoinRoot.mk r (s * X^(j : ℕ))) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
theorem map_norm_mk (e : K →+* L) (r s : K[X]) (hr : r.Monic) :
    e (Algebra.norm K (AdjoinRoot.mk r s)) =
      Algebra.norm L (AdjoinRoot.mk (r.map e) (s.map e)) := by
  classical
  let b := (AdjoinRoot.powerBasis' hr).basis
  let b' := (AdjoinRoot.powerBasis' (hr.map e)).basis
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b', RingHom.map_det]
  change ((Algebra.leftMulMatrix b (AdjoinRoot.mk r s)).map e).det =
    (Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e))).det
  let I := finCongr (hr.natDegree_map e).symm
  let M := (Algebra.leftMulMatrix b (AdjoinRoot.mk r s)).map e
  let M' := Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e))
  change M.det = M'.det
  refine (Matrix.det_reindex_self I M).symm.trans (congrArg Matrix.det ?_)
  change Matrix.reindex I I M = M'
  ext i j
  change e ((Algebra.leftMulMatrix b (AdjoinRoot.mk r s)) (I.symm i) (I.symm j)) =
    Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e)) i j
  dsimp only [b, b']
  rw [leftMul_mk_coeff, leftMul_mk_coeff]
  have hi : (I.symm i : ℕ) = (i : ℕ) := rfl
  have hj : (I.symm j : ℕ) = (j : ℕ) := rfl
  rw [hi, hj, ← Polynomial.coeff_map, Polynomial.map_modByMonic e hr,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
end DotFaltReciprocity
end

-- FaltNormRootEvalOfSplit
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem norm_mk_eq_rootEval_of_split (r s : K[X]) (hr : r.Monic)
    (hrs : r.Splits) :
    Algebra.norm K (AdjoinRoot.mk r s) = rootEval r s := by
  let e := algebraMap K (AlgebraicClosure K)
  apply e.injective
  rw [map_norm_mk e r s hr, norm_mk_eq_rootEval _ _ (hr.map e)
    (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
  unfold rootEval
  rw [hrs.roots_map e, Multiset.map_map, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_apply, eval_map_apply]
end DotFaltReciprocity
end

-- FaltNormReflectedLinearFactor
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem norm_one_sub_C_mul_X_eq_monic_eval
    (F : K[X]) (hF : F.Monic) (hs : F.Splits) (z : K) (hz : z≠0) :
    Algebra.norm K (AdjoinRoot.mk F (1-C z*X)) =
      z^F.natDegree*F.eval z⁻¹ := by
  rw [norm_mk_eq_rootEval_of_split _ _ hF hs,hs.eval_eq_prod_roots_of_monic hF]
  unfold rootEval
  have hlin (a : K) : (1-C z*X : K[X]).eval a = z*(z⁻¹-a) := by
    simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X,mul_sub,mul_inv_cancel₀ hz]
  have he : (F.roots.map (fun a => (1-C z*X:K[X]).eval a)) =
      F.roots.map (fun a => z*(z⁻¹-a)) := Multiset.map_congr rfl fun a _ => hlin a
  rw [he,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots]
end DotFaltReciprocity
end

-- FaltScalarReciprocalLinearNorm
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem reflected_linear_factor_norm_exact
    (n : ℕ) (c : K) (hc : c≠0) (F : K[X]) (hF : F.natDegree≤n) (hF0 : F.eval 0=-c)
    (z : K) (G : K[X]) (hG : G=C (-c⁻¹)*F.reflect n)
    (hm : G.Monic) (hs : G.Splits) (hGn : G.natDegree=n) :
    (-c)*Algebra.norm K (AdjoinRoot.mk G (1-C z*X))=F.eval z := by
  by_cases hz : z=0
  · rw [hz,hF0,map_zero,zero_mul,sub_zero,map_one,map_one,mul_one]
  · rw [norm_one_sub_C_mul_X_eq_monic_eval G hm hs z hz,hGn,hG,eval_mul,eval_C]
    letI : Invertible z := invertibleOfNonzero hz
    have he := eval₂_reflect_mul_pow (RingHom.id K) z n F hF
    have hI : ⅟z=z⁻¹ := invOf_eq_inv z
    rw [hI,eval₂_id,eval₂_id] at he
    calc
      _ = (-c)*(-c⁻¹)*((F.reflect n).eval z⁻¹*z^n) := by ring
      _ = _ := by rw [he,neg_mul_neg,mul_inv_cancel₀ hc,one_mul]
end DotFaltReciprocity
end

-- FaltScalarReciprocalRootNorm
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem reflect_split_scalar_factors (D : K[X]) (hD : D.Splits) :
    D.reflect D.natDegree =
      C D.leadingCoeff*(D.roots.map (fun z => 1-C z*X)).prod := by
  let S := D.roots
  have hprod (T : Multiset K) :
      ((T.map (fun z => X-C z)).prod).reflect T.card =
        (T.map (fun z => 1-C z*X)).prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih =>
      rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,
        show T.card+1=1+T.card by omega]
      rw [reflect_mul _ _ (by rw [natDegree_X_sub_C]) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]),
        ih,Multiset.map_cons,Multiset.prod_cons,reflect_sub,reflect_one_X,reflect_C,pow_one]
  have he : D=C D.leadingCoeff*(S.map (fun z => X-C z)).prod := hD.eq_prod_roots
  have hdeg : D.natDegree=0+S.card := by rw [zero_add,hD.natDegree_eq_card_roots]
  conv_lhs => rw [hdeg,he]
  rw [reflect_mul _ _ (by simp) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]),
    hprod,reflect_C,pow_zero,mul_one]
theorem reciprocal_scalar_reflect_norm (n : ℕ) (c : K) (hc : c≠0)
    (F G D : K[X]) (hF : F.natDegree≤n) (hF0 : F.eval 0=-c)
    (hG : G=C (-c⁻¹)*F.reflect n) (hm : G.Monic) (hs : G.Splits) (hGn : G.natDegree=n)
    (hD : D.Splits) :
    (-c)^D.natDegree*Algebra.norm K (AdjoinRoot.mk G (D.reflect D.natDegree)) =
      D.leadingCoeff^n*rootEval D F := by
  let d := D.leadingCoeff
  let u : K → AdjoinRoot G := fun z => AdjoinRoot.mk G (1-C z*X)
  let v : K → K := fun z => Algebra.norm K (u z)
  have hnC : Algebra.norm K (AdjoinRoot.mk G (C d))=d^n := by
    rw [norm_mk_eq_rootEval_of_split _ _ hm hs]
    unfold rootEval
    simp only [eval_C,Multiset.map_const',Multiset.prod_replicate,←hs.natDegree_eq_card_roots,hGn]
  have hlocal (z : K) : (-c)*v z=F.eval z :=
    reflected_linear_factor_norm_exact n c hc F hF hF0 z G hG hm hs hGn
  have hsProd : (-c)^D.natDegree*(D.roots.map v).prod = rootEval D F := by
    unfold rootEval
    rw [hD.natDegree_eq_card_roots,←Multiset.prod_replicate,←Multiset.map_const',
      ←Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    exact hlocal z
  rw [reflect_split_scalar_factors D hD,map_mul,map_mul,hnC]
  simp only [map_multiset_prod,Multiset.map_map,Function.comp_apply]
  change (-c)^D.natDegree*(d^n*(D.roots.map v).prod)=d^n*rootEval D F
  rw [mul_left_comm,hsProd]
end DotFaltReciprocity
end

-- FaltAffineIncidenceLine
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
noncomputable def lineEval (f q : K[X]) :
    AdjoinRoot (X^2 - C f : (K[X])[X]) →+* AdjoinRoot (q^2-f) :=
  AdjoinRoot.lift (AdjoinRoot.mk (q^2-f)) (AdjoinRoot.mk (q^2-f) q) (by
    have h : AdjoinRoot.mk (q^2-f) (q^2-f) = 0 := AdjoinRoot.mk_self
    simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_sub, map_pow] using h)
theorem lineEval_coeff (f q a : K[X]) :
    lineEval f q (AdjoinRoot.of (X^2 - C f : (K[X])[X]) a) =
      AdjoinRoot.mk (q^2-f) a :=
  AdjoinRoot.lift_of _
theorem lineEval_y (f q : K[X]) :
    lineEval f q (AdjoinRoot.root (X^2 - C f : (K[X])[X])) =
      AdjoinRoot.mk (q^2-f) q :=
  AdjoinRoot.lift_root _
theorem lineEval_principal (f q a b : K[X]) :
    lineEval f q (AdjoinRoot.of (X^2 - C f : (K[X])[X]) a +
      AdjoinRoot.of (X^2 - C f : (K[X])[X]) b *
        AdjoinRoot.root (X^2 - C f : (K[X])[X])) =
      AdjoinRoot.mk (q^2-f) (a+b*q) := by
  rw [map_add, map_mul, lineEval_coeff, lineEval_coeff, lineEval_y, map_add, map_mul]
theorem line_intersection_has_test_factor (f q : K[X]) (x y : K)
    (hcurve : y^2=f.eval x) (hline : q.eval x=y) :
    X-C x ∣ q^2-f := by
  apply dvd_iff_isRoot.mpr
  rw [IsRoot.def, eval_sub, eval_pow, hline, hcurve, sub_self]
theorem projected_principal_value (q a b : K[X]) (x y : K)
    (hline : q.eval x=y) : (a+b*q).eval x=a.eval x+b.eval x*y := by
  rw [eval_add, eval_mul, hline]
theorem exists_simple_projected_test_factor (f : K[X]) (x y : K)
    (hc : y^2=f.eval x)
    (hs : (2:K)*y ≠ 0 ∨ f.derivative.eval x ≠ 0) :
    ∃ q : K[X], q.eval x=y ∧ X-C x ∣ q^2-f ∧
      ¬ (X-C x)^2 ∣ q^2-f := by
  classical
  let t : K := if f.derivative.eval x = 0 then 1 else 0
  let q : K[X] := C y + C t*(X-C x)
  have hq : q.eval x=y := by simp [q]
  have hqd : q.derivative.eval x=t := by simp [q, derivative_mul]
  have hder : (q^2-f).derivative.eval x ≠ 0 := by
    rw [derivative_sub, derivative_pow, eval_sub, eval_mul, eval_mul, eval_C]
    rw [show (2-1:ℕ)=1 by decide, pow_one, hq, hqd]
    change (2:K)*y*t-f.derivative.eval x ≠ 0
    by_cases h : f.derivative.eval x=0
    · have h' := hs.resolve_right (not_not_intro h)
      simpa [t,h] using h'
    · simpa [t,h] using neg_ne_zero.mpr h
  refine ⟨q,hq,line_intersection_has_test_factor f q x y hc hq,?_⟩
  rintro ⟨r,hr⟩
  apply hder
  rw [hr,pow_two (X-C x),derivative_mul,derivative_mul]
  simp
theorem exists_residual_line_polynomial (f : K[X]) (x y : K)
    (hc : y^2=f.eval x)
    (hs : (2:K)*y ≠ 0 ∨ f.derivative.eval x ≠ 0) :
    ∃ q r : K[X], q.eval x=y ∧ q^2-f=(X-C x)*r ∧ r.eval x ≠ 0 := by
  obtain ⟨q,hq,⟨r,hr⟩,hsq⟩ := exists_simple_projected_test_factor f x y hc hs
  refine ⟨q,r,hq,hr,?_⟩
  intro hz
  have hd : X-C x ∣ r := dvd_iff_isRoot.mpr hz
  obtain ⟨v,hv⟩ := hd
  apply hsq
  refine ⟨v,?_⟩
  rw [hr,hv,pow_two,mul_assoc]
theorem principal_value_root_product [DecidableEq K]
    (f q a b r : K[X]) (x : K)
    (hr : q^2-f=(X-C x)*r) (hne : r ≠ 0) :
    (((q^2-f).roots.map (fun z => (a+b*q).eval z)).prod) =
      (a+b*q).eval x * (r.roots.map (fun z => (a+b*q).eval z)).prod := by
  rw [hr, roots_mul (mul_ne_zero (X_sub_C_ne_zero x) hne), roots_X_sub_C,
    Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]
end DotFaltIncidence
end

-- FaltAffineIncidenceAvoid
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem pencil_eval_ne_of_slope_ne (x y u v t : K) (hu : u ≠ x)
    (ht : t ≠ (v-y)/(u-x)) :
    (C y + C t*(X-C x) : K[X]).eval u ≠ v := by
  intro h
  apply ht
  apply (eq_div_iff (sub_ne_zero.mpr hu)).mpr
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X] at h
  exact eq_sub_of_add_eq (by rwa [add_comm] at h)
theorem pencil_eval_ne_at_same_x (x y v t : K) (hv : y ≠ v) :
    (C y + C t*(X-C x) : K[X]).eval x ≠ v := by
  simpa using hv
theorem exists_pencil_avoiding [Infinite K] (f : K[X]) (x y : K)
    (S : Finset (K × K)) (hS : (x,y) ∉ S)
    (hs : (2:K)*y ≠ 0 ∨ f.derivative.eval x ≠ 0) :
    ∃ t : K,
      (∀ p ∈ S, (C y + C t*(X-C x) : K[X]).eval p.1 ≠ p.2) ∧
      (((C y + C t*(X-C x))^2-f).derivative.eval x ≠ 0) := by
  classical
  let bad := insert (f.derivative.eval x / (2*y))
    (S.image fun p => (p.2-y)/(p.1-x))
  obtain ⟨t,ht⟩ : ∃ t : K, t ∉ bad := by
    by_contra! h
    exact (Set.infinite_univ : Set.Infinite (Set.univ : Set K))
      (bad.finite_toSet.subset (fun t _ => h t))
  refine ⟨t, ?_, ?_⟩
  · intro p hp
    by_cases hx : p.1=x
    · rw [hx]
      apply pencil_eval_ne_at_same_x
      intro hy
      apply hS
      have he : p = (x,y) := Prod.ext hx hy.symm
      simpa only [he] using hp
    · apply pencil_eval_ne_of_slope_ne x y p.1 p.2 t hx
      intro he
      apply ht
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,he.symm⟩)
  · have hq : (C y+C t*(X-C x) : K[X]).eval x=y := by simp
    have hqd : (C y+C t*(X-C x) : K[X]).derivative.eval x=t := by
      simp [derivative_mul]
    rw [derivative_sub, derivative_pow, eval_sub, eval_mul, eval_mul, eval_C]
    rw [show (2-1:ℕ)=1 by decide, pow_one, hq, hqd]
    change (2:K)*y*t-f.derivative.eval x ≠ 0
    intro h
    have he := sub_eq_zero.mp h
    by_cases h2 : (2:K)*y = 0
    · exact (hs.resolve_left (not_not_intro h2)) (by simpa [h2] using he.symm)
    · apply ht
      apply Finset.mem_insert.mpr
      left
      apply (eq_div_iff h2).mpr
      simpa only [mul_comm t] using he
end DotFaltIncidence
end

-- FaltAffineIncidenceShift
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem exists_shifted_pencil_avoiding [Infinite K] (f q₀ : K[X]) (x y : K)
    (hq₀ : q₀.eval x = y) (S : Finset (K × K)) (hS : (x,y) ∉ S)
    (hs : (2:K)*y ≠ 0 ∨ f.derivative.eval x ≠ 0) :
    ∃ t : K,
      (∀ p ∈ S, (q₀ + C t*(X-C x)).eval p.1 ≠ p.2) ∧
      (((q₀ + C t*(X-C x))^2-f).derivative.eval x ≠ 0) := by
  classical
  let bad := insert (f.derivative.eval x / (2*y) - q₀.derivative.eval x)
    (S.image fun p => (p.2-q₀.eval p.1)/(p.1-x))
  obtain ⟨t,ht⟩ : ∃ t : K, t ∉ bad := by
    by_contra! h
    exact (Set.infinite_univ : Set.Infinite (Set.univ : Set K))
      (bad.finite_toSet.subset (fun t _ => h t))
  refine ⟨t, ?_, ?_⟩
  · intro p hp he
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X] at he
    by_cases hx : p.1=x
    · have hy : y = p.2 := by simpa [hx,hq₀] using he
      have ep : p = (x,y) := Prod.ext hx hy.symm
      exact hS (ep ▸ hp)
    · have hh : t = (p.2-q₀.eval p.1)/(p.1-x) :=
        (eq_div_iff (sub_ne_zero.mpr hx)).mpr (by
          exact eq_sub_of_add_eq (by rwa [add_comm] at he))
      exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hp,hh.symm⟩))
  · have hq : (q₀+C t*(X-C x)).eval x=y := by simp [hq₀]
    have hqd : (q₀+C t*(X-C x)).derivative.eval x=q₀.derivative.eval x + t := by
      simp [derivative_mul]
    rw [derivative_sub, derivative_pow, eval_sub, eval_mul, eval_mul, eval_C]
    rw [show (2-1:ℕ)=1 by decide, pow_one, hq, hqd]
    change (2:K)*y*(q₀.derivative.eval x+t)-f.derivative.eval x ≠ 0
    intro h
    have he := sub_eq_zero.mp h
    by_cases h2 : (2:K)*y = 0
    · exact (hs.resolve_left (not_not_intro h2)) (by simpa [h2] using he.symm)
    · have hd : q₀.derivative.eval x+t = f.derivative.eval x / (2*y) :=
        (eq_div_iff h2).mpr (by simpa only [mul_comm (q₀.derivative.eval x+t)] using he)
      apply ht
      apply Finset.mem_insert.mpr
      left
      exact eq_sub_of_add_eq (by rwa [add_comm] at hd)
end DotFaltIncidence
end

-- FaltHighPencilResidual
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem high_pencil_section (g : ℕ) (hg : 0 < g) (x y t : K) :
    let q : K[X] := C y + (X-C x)*(X^g+C t)
    q.Monic ∧ q.natDegree = g+1 ∧ q.eval x = y := by
  dsimp only
  let P : K[X] := (X-C x)*(X^g+C t)
  have hP : P.Monic := (monic_X_sub_C x).mul (monic_X_pow_add_C t (Nat.ne_of_gt hg))
  have hd : P.natDegree = g+1 := by
    rw [show P = (X-C x)*(X^g+C t) by rfl,
      (monic_X_sub_C x).natDegree_mul (monic_X_pow_add_C t (Nat.ne_of_gt hg)),
      natDegree_X_sub_C, natDegree_X_pow_add_C, Nat.add_comm]
  have hlt : (C y : K[X]).natDegree < P.natDegree := by simp [hd]
  change (C y+P).Monic ∧ (C y+P).natDegree = g+1 ∧ (C y+P).eval x = y
  refine ⟨?_, (natDegree_add_eq_right_of_natDegree_lt hlt).trans hd, ?_⟩
  · exact (leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)).trans hP
  · simp [P]
theorem high_pencil_monic_residual (g : ℕ) (hg : 0 < g) (x y t c : K)
    (hc : y^2=(X^(2*g+1)+C c : K[X]).eval x)
    (hs : let q : K[X] := C y+(X-C x)*(X^g+C t)
          (q^2-(X^(2*g+1)+C c)).derivative.eval x ≠ 0) :
    let q : K[X] := C y+(X-C x)*(X^g+C t)
    ∃ r : K[X], q^2-(X^(2*g+1)+C c)=(X-C x)*r ∧
      r.Monic ∧ r.natDegree=2*g+1 ∧ r.eval x ≠ 0 := by
  dsimp only at hs ⊢
  let q : K[X] := C y+(X-C x)*(X^g+C t)
  let f : K[X] := X^(2*g+1)+C c
  obtain ⟨hm,hd,hq⟩ := high_pencil_section g hg x y t
  have hlt : f.natDegree < (q^2).natDegree := by
    change (X^(2*g+1)+C c : K[X]).natDegree < _
    rw [natDegree_X_pow_add_C, hm.natDegree_pow, hd]
    omega
  have hmon : (q^2-f).Monic :=
    (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).trans (hm.pow 2)
  obtain ⟨r,hr⟩ := line_intersection_has_test_factor f q x y hc hq
  have hrm : r.Monic := (monic_X_sub_C x).of_mul_monic_left (hr ▸ hmon)
  have hrd : r.natDegree=2*g+1 := by
    have hh := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [hr,(monic_X_sub_C x).natDegree_mul hrm,natDegree_X_sub_C,
      hm.natDegree_pow,hd] at hh
    omega
  refine ⟨r,hr,hrm,hrd,?_⟩
  intro hz
  apply hs
  change (q^2-f).derivative.eval x = 0
  rw [hr,derivative_mul]
  simp [hz]
theorem exists_high_pencil_residual_avoiding [Infinite K] (g : ℕ) (hg : 0 < g)
    (x y c : K) (S : Finset (K × K)) (hS : (x,y) ∉ S)
    (hc : y^2=(X^(2*g+1)+C c : K[X]).eval x)
    (hs : (2:K)*y ≠ 0 ∨ (X^(2*g+1)+C c : K[X]).derivative.eval x ≠ 0) :
    ∃ t : K, ∃ r : K[X],
      let q : K[X] := C y+(X-C x)*(X^g+C t)
      (∀ p ∈ S, q.eval p.1 ≠ p.2) ∧
      q^2-(X^(2*g+1)+C c)=(X-C x)*r ∧
        r.Monic ∧ r.natDegree=2*g+1 ∧ r.eval x ≠ 0 := by
  let q₀ : K[X] := C y+(X-C x)*X^g
  have hbase : q₀.eval x = y := by simp [q₀]
  obtain ⟨t, ht, hder⟩ :=
    exists_shifted_pencil_avoiding (X^(2*g+1)+C c) q₀ x y hbase S hS hs
  have he : q₀+C t*(X-C x) = C y+(X-C x)*(X^g+C t) := by
    dsimp [q₀]
    ring
  rw [he] at ht hder
  obtain ⟨r,hr,hrm,hrd,hrx⟩ := high_pencil_monic_residual g hg x y t c hc hder
  exact ⟨t,r,ht,hr,hrm,hrd,hrx⟩
end DotFaltIncidence
end

-- FaltPencilResidualDet
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K]
theorem coprime_of_split_avoid (r s : K[X]) (hr : r ≠ 0)
    (hsp : r.Splits)
    (h : ∀ z : K, r.eval z = 0 → s.eval z ≠ 0) :
    IsCoprime r s := by
  classical
  let d := EuclideanDomain.gcd r s
  have hdr : d ∣ r := EuclideanDomain.gcd_dvd_left r s
  have hds : d ∣ s := EuclideanDomain.gcd_dvd_right r s
  have hd : IsUnit d := by
    by_contra hn
    have hdeg : d.degree ≠ 0 := fun he => hn (isUnit_iff_degree_eq_zero.mpr he)
    obtain ⟨z,hz⟩ := (hsp.of_dvd hr hdr).exists_eval_eq_zero hdeg
    obtain ⟨a,ha⟩ := hdr
    obtain ⟨b,hb⟩ := hds
    exact h z (by rw [ha,eval_mul,hz,zero_mul]) (by rw [hb,eval_mul,hz,zero_mul])
  obtain ⟨u,hu⟩ := hd
  have he := EuclideanDomain.gcd_eq_gcd_ab r s
  change d = _ at he
  refine ⟨(↑u⁻¹ : K[X])*EuclideanDomain.gcdA r s,
    (↑u⁻¹ : K[X])*EuclideanDomain.gcdB r s, ?_⟩
  calc
    _ = (↑u⁻¹ : K[X]) * d := by rw [he]; ring
    _ = 1 := by rw [←hu]; simp
theorem residual_det_ne_zero (r s : K[X]) (hr : r.Monic)
    (hsp : r.Splits)
    (h : ∀ z : K, r.eval z = 0 → s.eval z ≠ 0) :
    Algebra.norm K (AdjoinRoot.mk r s) ≠ 0 := by
  obtain ⟨a,b,hab⟩ := coprime_of_split_avoid r s hr.ne_zero hsp h
  have hzero : AdjoinRoot.mk r r = 0 := AdjoinRoot.mk_self
  have hm := congrArg (AdjoinRoot.mk r) hab
  simp only [map_add,map_mul,hzero,mul_zero,zero_add,map_one] at hm
  have hn := congrArg (Algebra.norm K) hm
  rw [map_mul,map_one] at hn
  intro hz
  rw [hz,mul_zero] at hn
  exact zero_ne_one hn
end DotFaltIncidence
end

-- FaltHighPencilResidualDet
section
open Polynomial
namespace DotFaltIncidence
variable {K : Type*} [Field K] [IsAlgClosed K]
theorem exists_high_pencil_nonzero_residual_det (g : ℕ) (hg : 0 < g)
    (x y c : K) (a b : K[X])
    (hc : y^2=(X^(2*g+1)+C c : K[X]).eval x)
    (hs : (2:K)*y ≠ 0 ∨ (X^(2*g+1)+C c : K[X]).derivative.eval x ≠ 0)
    (hnorm : a^2-b^2*(X^(2*g+1)+C c) ≠ 0) :
    ∃ t : K, ∃ r : K[X],
      let q : K[X] := C y+(X-C x)*(X^g+C t)
      q^2-(X^(2*g+1)+C c)=(X-C x)*r ∧
      r.Monic ∧ r.natDegree=2*g+1 ∧ r.eval x ≠ 0 ∧
      Algebra.norm K (AdjoinRoot.mk r (a+b*q)) ≠ 0 := by
  classical
  let f : K[X] := X^(2*g+1)+C c
  let S₀ : Finset (K × K) := (a^2-b^2*f).roots.toFinset.biUnion fun z =>
    ((X^2-C (f.eval z) : K[X]).roots.toFinset.image fun w => (z,w))
  let S := S₀.erase (x,y)
  have hS : (x,y) ∉ S := Finset.notMem_erase _ _
  obtain ⟨t,r,havoid,hr,hm,hd,hrx⟩ :=
    exists_high_pencil_residual_avoiding g hg x y c S hS hc hs
  let q : K[X] := C y+(X-C x)*(X^g+C t)
  refine ⟨t,r,hr,hm,hd,hrx,residual_det_ne_zero r (a+b*q) hm (IsAlgClosed.splits _) ?_⟩
  intro z hz hbad
  have hzx : z ≠ x := fun he => hrx (he ▸ hz)
  have hyz : (q.eval z)^2 = f.eval z := by
    have hv := congrArg (fun u : K[X] => u.eval z) hr
    change (q^2-f).eval z = ((X-C x)*r).eval z at hv
    simpa [hz,eval_sub,eval_pow,eval_mul,sub_eq_zero] using hv
  have hz0 : a.eval z + b.eval z*q.eval z = 0 := by
    simpa only [eval_add,eval_mul] using hbad
  have hza : a.eval z = -(b.eval z*q.eval z) := eq_neg_of_add_eq_zero_left hz0
  have hzr : (a^2-b^2*f).eval z = 0 := by
    rw [eval_sub,eval_mul,eval_pow,eval_pow,hza,←hyz]
    ring
  have hquad : (X^2-C (f.eval z) : K[X]) ≠ 0 := by
    intro he
    have hh := congrArg (fun p : K[X] => p.coeff 2) he
    simpa using hh
  have hp₀ : (z,q.eval z) ∈ S₀ := by
    refine Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr
      ((mem_roots hnorm).mpr hzr), Finset.mem_image.mpr ⟨q.eval z, ?_, rfl⟩⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hquad).mpr
    simp [eval_sub,eval_pow,hyz]
  have hp : (z,q.eval z) ∈ S :=
    Finset.mem_erase.mpr ⟨fun he => hzx (congrArg Prod.fst he), hp₀⟩
  exact (havoid _ hp) rfl
end DotFaltIncidence
end

-- FaltNormRingBaseChange
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [CommRing K] [Nontrivial K] [CommRing L] [Nontrivial L]
private theorem leftMul_mk_coeff_ring (r s : K[X]) (hr : r.Monic)
    (i j : Fin r.natDegree) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hr).basis (AdjoinRoot.mk r s) i j =
      ((s * X^(j : ℕ)) %ₘ r).coeff (i : ℕ) := by
  have hb := Algebra.leftMulMatrix_eq_repr_mul
    (AdjoinRoot.powerBasis' hr).basis (AdjoinRoot.mk r s) i j
  have hj : (AdjoinRoot.powerBasis' hr).basis j = (AdjoinRoot.mk r X)^(j : ℕ) :=
    (AdjoinRoot.powerBasis' hr).basis_eq_pow j
  refine hb.trans ?_
  rw [hj, ← map_pow, ← map_mul]
  change (AdjoinRoot.powerBasisAux' hr).repr
    (AdjoinRoot.mk r (s * X^(j : ℕ))) i = _
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]
theorem map_norm_mk_ring (e : K →+* L) (r s : K[X]) (hr : r.Monic) :
    e (Algebra.norm K (AdjoinRoot.mk r s)) =
      Algebra.norm L (AdjoinRoot.mk (r.map e) (s.map e)) := by
  classical
  let b := (AdjoinRoot.powerBasis' hr).basis
  let b' := (AdjoinRoot.powerBasis' (hr.map e)).basis
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b', RingHom.map_det]
  change ((Algebra.leftMulMatrix b (AdjoinRoot.mk r s)).map e).det =
    (Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e))).det
  let I := finCongr (hr.natDegree_map e).symm
  let M := (Algebra.leftMulMatrix b (AdjoinRoot.mk r s)).map e
  let M' := Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e))
  change M.det = M'.det
  refine (Matrix.det_reindex_self I M).symm.trans (congrArg Matrix.det ?_)
  change Matrix.reindex I I M = M'
  ext i j
  change e ((Algebra.leftMulMatrix b (AdjoinRoot.mk r s)) (I.symm i) (I.symm j)) =
    Algebra.leftMulMatrix b' (AdjoinRoot.mk (r.map e) (s.map e)) i j
  dsimp only [b, b']
  rw [leftMul_mk_coeff_ring, leftMul_mk_coeff_ring]
  have hi : (I.symm i : ℕ) = (i : ℕ) := rfl
  have hj : (I.symm j : ℕ) = (j : ℕ) := rfl
  rw [hi, hj, ← Polynomial.coeff_map, Polynomial.map_modByMonic e hr,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
end DotFaltReciprocity
namespace DotFaltReciprocity
variable {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
theorem isUnit_norm_of_residue_norm_ne_zero
    (e : R →+* k) (he : RingHom.ker e=IsLocalRing.maximalIdeal R)
    (r s : R[X]) (hr : r.Monic)
    (h : Algebra.norm k (AdjoinRoot.mk (r.map e) (s.map e)) ≠ 0) :
    IsUnit (Algebra.norm R (AdjoinRoot.mk r s)) := by
  rw [←map_norm_mk_ring e r s hr] at h
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hmem
  rw [←he] at hmem
  exact h (RingHom.mem_ker.mp hmem)
end DotFaltReciprocity
end

-- FaltPrimitiveResidualSpecialization
section
open Polynomial
namespace DotFaltReciprocity
variable {R k E : Type*} [CommRing R] [Nontrivial R] [Field k] [Field E]
theorem determinant_residue_polynomial_ne_zero_of_specialization
    (e : R →+* k) (f : k →+* E) (t : E)
    (r s : (R[X])[X]) (hr : r.Monic)
    (h : let ev := (eval₂RingHom f t).comp (mapRingHom e)
      Algebra.norm E (AdjoinRoot.mk (r.map ev) (s.map ev))≠0) :
    (Algebra.norm (R[X]) (AdjoinRoot.mk r s)).map e ≠ 0 := by
  let ev := (eval₂RingHom f t).comp (mapRingHom e)
  intro hz
  apply h
  rw [←map_norm_mk_ring ev r s hr]
  change eval₂RingHom f t ((Algebra.norm (R[X]) (AdjoinRoot.mk r s)).map e)=0
  rw [hz,map_zero]
end DotFaltReciprocity
end

-- FaltUniversalAffinePrimitive
section
open Polynomial
namespace DotFaltIncidence
open DotFaltReciprocity
variable {R : Type*} [CommRing R] [Nontrivial R]
theorem high_pencil_section_ring (g : ℕ) (hg : 0 < g) (x y t : R) :
    let q : R[X] := C y + (X-C x)*(X^g+C t)
    q.Monic ∧ q.natDegree = g+1 ∧ q.eval x = y := by
  dsimp only
  let P : R[X] := (X-C x)*(X^g+C t)
  have hP : P.Monic := (monic_X_sub_C x).mul (monic_X_pow_add_C t (Nat.ne_of_gt hg))
  have hd : P.natDegree = g+1 := by
    rw [show P = (X-C x)*(X^g+C t) by rfl,
      (monic_X_sub_C x).natDegree_mul (monic_X_pow_add_C t (Nat.ne_of_gt hg)),
      natDegree_X_sub_C, natDegree_X_pow_add_C, Nat.add_comm]
  have hlt : (C y : R[X]).natDegree < P.natDegree := by simp [hd]
  change (C y+P).Monic ∧ (C y+P).natDegree = g+1 ∧ (C y+P).eval x = y
  refine ⟨?_, (natDegree_add_eq_right_of_natDegree_lt hlt).trans hd, ?_⟩
  · exact (leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)).trans hP
  · simp [P]
theorem high_pencil_residual_ring (g : ℕ) (hg : 0<g) (x y t c : R)
    (hc : y^2=(X^(2*g+1)+C c : R[X]).eval x) :
    let q : R[X] := C y+(X-C x)*(X^g+C t)
    ∃ r : R[X], q^2-(X^(2*g+1)+C c)=(X-C x)*r ∧ r.Monic := by
  intro q
  let f : R[X] := X^(2*g+1)+C c
  obtain ⟨hm,hd,hq⟩ := high_pencil_section_ring g hg x y t
  have hlt : f.natDegree < (q^2).natDegree := by
    change (X^(2*g+1)+C c : R[X]).natDegree < _
    rw [natDegree_X_pow_add_C, hm.natDegree_pow, hd]
    omega
  have hmon : (q^2-f).Monic :=
    (leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)).trans (hm.pow 2)
  have hroot : IsRoot (q^2-f) x := by rw [IsRoot.def,eval_sub,eval_pow,hq]; exact sub_eq_zero.mpr hc
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hroot
  exact ⟨r,hr,(monic_X_sub_C x).of_mul_monic_left (hr ▸ hmon)⟩
theorem affine_universal_residue_determinant {k E : Type*} [Field k] [Field E] [IsAlgClosed E]
    (red : R →+* k) (emb : k →+* E)
    (g : ℕ) (hg : 0<g) (x y c : R) (a b : R[X])
    (hc : y^2=(X^(2*g+1)+C c : R[X]).eval x)
    (hs : let f : E[X] := X^(2*g+1)+C (emb (red c))
      (2:E)*emb (red y)≠0 ∨ f.derivative.eval (emb (red x))≠0)
    (hn : let f : E[X] := X^(2*g+1)+C (emb (red c))
      (a.map (emb.comp red))^2-(b.map (emb.comp red))^2*f≠0) :
    let q : (R[X])[X] := C (C y)+(X-C (C x))*(X^g+C (X:R[X]))
    ∃ r : (R[X])[X],
      q^2-(X^(2*g+1)+C (C c))=(X-C (C x))*r ∧ r.Monic ∧
        (Algebra.norm (R[X])
          (AdjoinRoot.mk r ((a.map C)+(b.map C)*q))).map red≠0 := by
  intro q
  have hcr : (C y : R[X])^2=(X^(2*g+1)+C (C c) : (R[X])[X]).eval (C x) := by
    simpa only [eval_add,eval_pow,eval_X,eval_C,map_add,map_pow] using congrArg (C : R →+* R[X]) hc
  obtain ⟨r,hr,hrm⟩ := high_pencil_residual_ring g hg (C x) (C y) (X:R[X]) (C c) hcr
  refine ⟨r,hr,hrm,?_⟩
  let e := emb.comp red
  have hce : (e y)^2=(X^(2*g+1)+C (e c) : E[X]).eval (e x) := by
    simpa only [eval_add,eval_pow,eval_X,eval_C,map_add,map_pow] using congrArg e hc
  obtain ⟨t,F,hF,hFm,hFd,hFx,hD⟩ :=
    exists_high_pencil_nonzero_residual_det g hg (e x) (e y) (e c) (a.map e) (b.map e) hce hs hn
  apply determinant_residue_polynomial_ne_zero_of_specialization red emb t r _ hrm
  let ev := (eval₂RingHom emb t).comp (mapRingHom red)
  have evC (s : R) : ev (C s)=e s := by simp [ev,e,eval₂_C]
  have evX : ev (X:R[X])=t := by simp [ev,eval₂_X]
  have hq : q.map ev=C (e y)+(X-C (e x))*(X^g+C t) := by
    simp only [q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow,evC,evX]
  have hrr : r.map ev=F := by
    have hh := congrArg (Polynomial.map ev) hr
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_pow,evC] at hh
    rw [evX,hF] at hh
    exact mul_left_cancel₀ (X_sub_C_ne_zero (e x)) hh.symm
  have hcompose : ev.comp C=e := RingHom.ext evC
  change Algebra.norm E (AdjoinRoot.mk (r.map ev) (((a.map C)+(b.map C)*q).map ev))≠0
  rw [hrr,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,hcompose,hq]
  exact hD
end DotFaltIncidence
end

-- FaltEvenPoleTrivialization
section
open Polynomial
namespace DotFaltIncidence
theorem reflect_map_ne_zero_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R →+* S) (k : ℕ) (P : R[X]) :
    (P.reflect k).map e≠0 ↔ P.map e≠0 := by
  have h : (P.reflect k).map e=(P.map e).reflect k := by
    ext i
    simp only [coeff_reflect,coeff_map]
  rw [h]
  exact not_congr reflect_eq_zero_iff
theorem even_pole_section_reciprocal_eval {K : Type*} [Field K]
    (g k : ℕ) (hk : g+1≤k) (A B : K[X]) (hA : A.natDegree≤k)
    (hB : B.natDegree≤k-(g+1)) (x y : K) (hx : x≠0) :
    ((A.reflect k).eval x⁻¹+(B.reflect (k-(g+1))).eval x⁻¹*(y*(x⁻¹)^(g+1)))*x^k =
      A.eval x+B.eval x*y := by
  letI : Invertible x := invertibleOfNonzero hx
  have hA₀ : (A.reflect k).eval x⁻¹*x^k=A.eval x := by
    simpa only [invOf_eq_inv,eval₂_id] using eval₂_reflect_mul_pow (RingHom.id K) x k A hA
  have hB₀ : (B.reflect (k-(g+1))).eval x⁻¹*x^(k-(g+1))=B.eval x := by
    simpa only [invOf_eq_inv,eval₂_id] using eval₂_reflect_mul_pow (RingHom.id K) x _ B hB
  have hX : (x⁻¹)^(g+1)*x^k=x^(k-(g+1)) := by
    have hK : k=(g+1)+(k-(g+1)) := by omega
    conv_lhs => rw [hK,pow_add x (g+1) (k-(g+1)),←mul_assoc,←mul_pow,inv_mul_cancel₀ hx,one_pow,one_mul]
  rw [add_mul,hA₀]
  calc
    _ = A.eval x+(B.reflect (k-(g+1))).eval x⁻¹*((x⁻¹)^(g+1)*x^k)*y := by ring
    _ = _ := by rw [hX,hB₀]
end DotFaltIncidence
end
