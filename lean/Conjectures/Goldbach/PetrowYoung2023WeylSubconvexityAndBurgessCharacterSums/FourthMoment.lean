import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.FourthMomentBase

section
namespace GoldbachBurgessPrimePower

open Finset
open scoped ComplexConjugate

noncomputable section

/-- Quadratic Gauss norm for any primitive additive character.
Adapted from the standard-character proof in FareyHyperbolaRectangles. -/
theorem quadratic_gauss_norm (p : ℕ) [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (hp2 : p ≠ 2) (A B : ZMod p) (hA : A ≠ 0) :
    ‖∑ x : ZMod p, ψ (A * x ^ 2 + B * x)‖ = Real.sqrt (p : ℝ) := by
  classical
  let S := ∑ x : ZMod p, ψ (A * x ^ 2 + B * x)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hs : S * starRingEnd ℂ S = (p : ℂ) := by
    calc
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
          ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)) := by
        simp only [S, map_sum, sum_mul, mul_sum, sub_eq_add_neg,
          AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        exact sum_comm
      _ = ∑ y : ZMod p, ∑ x : ZMod p,
          ψ (A * (x + y) ^ 2 + B * (x + y) - (A * y ^ 2 + B * y)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y)
          (fun x ↦ ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)))).symm
      _ = ∑ x : ZMod p, ψ (A * x ^ 2 + B * x) *
          ∑ y : ZMod p, ψ ((2 * A * x) * y) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = (p : ℂ) := by
        rw [sum_eq_single 0]
        · simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
            AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_one, one_mul]
        · intro x _ hx
          have hzero : ∑ y : ZMod p, ψ ((2 * A * x) * y) = 0 :=
            AddChar.sum_eq_zero_of_ne_one
              (hψ (mul_ne_zero (mul_ne_zero htwo hA) hx))
          rw [hzero, mul_zero]
        · simp
  have hsq : ‖S‖ ^ 2 = (p : ℝ) := by
    have he := (Complex.mul_conj S).symm.trans hs
    rw [Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  exact hsq

theorem linear_gauss_sum (p : ℕ) [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (hψ : ψ.IsPrimitive) (A : ZMod p) :
    (∑ x : ZMod p, ψ (A*x)) = if A=0 then (p:ℂ) else 0 := by
  classical
  by_cases h : A=0
  · simp [h, ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (hψ h)

theorem lastLayerScale_natCast {p s : ℕ} (hp : p.Prime) (n : ℕ) :
    let R := ZMod (p^(s+1))
    let t : R := ((p^s:ℕ):R)
    t * (((n:ZMod p).val:ℕ):R) = t * (n:R) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  rw [ZMod.val_natCast]
  have ht : (((p^s:ℕ):ZMod (p^(s+1))))*(p:ZMod (p^(s+1)))=0 := by
    rw [←Nat.cast_mul,←pow_succ,ZMod.natCast_self]
  have hn := congrArg (fun v : ℕ => (v:ZMod (p^(s+1)))) (Nat.mod_add_div n p)
  push_cast at hn
  calc
    _ = (((p^s:ℕ):ZMod (p^(s+1)))) * ((Nat.mod n p : ℕ) + (p:ZMod (p^(s+1)))*((n/p:ℕ):ZMod (p^(s+1)))) := by
      rw [mul_add,←mul_assoc,ht,zero_mul,add_zero]
      rfl
    _ = _ := by
      rw [←hn]
      rfl

/-- The top principal-unit layer viewed as an additive character. -/
def lastLayerChar {p s : ℕ} (hp : p.Prime) (hs : 0<s)
    (χ : DirichletCharacter ℂ (p^(s+1))) : AddChar (ZMod p) ℂ where
  toFun z := χ (1+((p^s:ℕ):ZMod (p^(s+1)))*((z.val:ℕ):ZMod (p^(s+1))))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let R := ZMod (p^(s+1))
    let t : R := ((p^s:ℕ):R)
    have ht : t^2=0 := by
      dsimp only [t,R]
      rw [←Nat.cast_pow,←pow_mul,ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    have hxy : (((x.val+y.val:ℕ):ZMod p))=x+y := by
      simp only [Nat.cast_add,ZMod.natCast_zmod_val]
    change χ (1+t*((((x+y).val:ℕ):R))) = χ (1+t*(x.val:R))*χ (1+t*(y.val:R))
    rw [←hxy,lastLayerScale_natCast hp,Nat.cast_add,←map_mul]
    congr 1
    linear_combination - (x.val:R)*(y.val:R)*ht

theorem lastLayerChar_isPrimitive {p s : ℕ} (hp : p.Prime) (hs : 0<s)
    (χ : DirichletCharacter ℂ (p^(s+1))) (hχ : χ.IsPrimitive) :
    let _ : Fact p.Prime := ⟨hp⟩
    (lastLayerChar hp hs χ).IsPrimitive := by
  let _ : Fact p.Prime := ⟨hp⟩
  dsimp only
  apply AddChar.IsPrimitive.of_ne_one
  intro he
  have h := congrArg (fun ψ : AddChar (ZMod p) ℂ => ψ 1) he
  change χ (1+((p^s:ℕ):ZMod (p^(s+1)))*(((1:ZMod p).val:ℕ):ZMod (p^(s+1))))=1 at h
  rw [ZMod.val_one'' hp.ne_one,Nat.cast_one,mul_one] at h
  exact primitive_last_layer_ne_one hp hs χ hχ h

/-- Reduction to the prime field naming the last principal-unit layer. -/
def lastLayerReduction (p s : ℕ) : ZMod (p^(s+1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)

theorem lastLayerChar_apply_reduction {p s : ℕ} (hp : p.Prime) (hs : 0<s)
    (χ : DirichletCharacter ℂ (p^(s+1))) (z : ZMod (p^(s+1))) :
    lastLayerChar hp hs χ (lastLayerReduction p s z) =
      χ (1+((p^s:ℕ):ZMod (p^(s+1)))*z) := by
  let _ : NeZero (p^(s+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  change χ (1+((p^s:ℕ):ZMod (p^(s+1)))*
      ((((lastLayerReduction p s z).val:ℕ):ZMod (p^(s+1)))))=_
  conv_lhs => rw [←ZMod.natCast_zmod_val z, map_natCast]
  rw [lastLayerScale_natCast hp,ZMod.natCast_zmod_val]

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

noncomputable section

private theorem finSum_eq_zmodSum {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    (∑ j : Fin p, F ((j.val:ℕ):ZMod p)) = ∑ j : ZMod p, F j := by
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  have he (j : Fin p) : e j=((j.val:ℕ):ZMod p) := by
    change ZMod.finEquiv p j=((j.val:ℕ):ZMod p)
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt j.isLt]
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p => rfl
  simpa only [he] using Equiv.sum_comp e F

theorem odd_phase_lift_exists {p k : ℕ} (hp : p.Prime) (z : ZMod (p^(k+k+1)))
    (hz : p^k∣z.val) : ∃ A : ZMod (p^(k+k+1)), z=((p^k:ℕ):ZMod (p^(k+k+1)))*A := by
  let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u,hu⟩ := hz
  exact ⟨(u:ZMod (p^(k+k+1))), by rw [←ZMod.natCast_zmod_val z,hu,Nat.cast_mul]⟩

/-- Exact Gaussian sum in a critical block of odd prime-power modulus. -/
theorem sum_rationalValue_odd_prime_power_block {p k : ℕ} (hp : p.Prime) (hk : 0<k)
    (χ : DirichletCharacter ℂ (p^(k+k+1))) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let R := ZMod (p^(k+k+1)); let t : R := ((p^k:ℕ):R)
    let E := lastLayerReduction p (k+k)
    let ψ := lastLayerChar hp (by omega : 0<k+k) χ
    ∀ a b c d x A : R,
      let f := splitQuadratic a b; let g := splitQuadratic c d
      IsUnit (f.eval x) → IsUnit (g.eval x) →
      logarithmicSlope f g x=t*A →
      (∑ v : Fin p, rationalValue χ f g (x+t*((v:ℕ):R))) =
        rationalValue χ f g x *
          ∑ v : ZMod p, ψ (E A*v + E (quadraticSlopeCoeff f g x)*v^2) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  intro a b c d x A hF hG hA
  let R := ZMod (p^(k+k+1))
  let t : R := ((p^k:ℕ):R)
  let f := splitQuadratic a b
  let g := splitQuadratic c d
  let E := lastLayerReduction p (k+k)
  let ψ := lastLayerChar hp (by omega : 0<k+k) χ
  let B := quadraticSlopeCoeff f g x
  change (∑ v : Fin p,rationalValue χ f g (x+t*((v:ℕ):R))) =
    rationalValue χ f g x * ∑ v : ZMod p, ψ (E A*v+E B*v^2)
  rw [←finSum_eq_zmodSum,mul_sum]
  apply sum_congr rfl
  intro v _
  let w : R := ((v:ℕ):R)
  have ht : t^3=0 := by
    dsimp only [t,R]
    rw [←Nat.cast_pow,←pow_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p (by omega)
  have hw : (t*w)^3=0 := by rw [mul_pow,ht,zero_mul]
  rw [rationalValue_cubic_shift χ a b c d hw hF hG,hA]
  have hq : t^2=((p^(k+k):ℕ):R) := by
    calc
      _ = (((p^k*p^k:ℕ):R)) := by simp only [t,pow_two,Nat.cast_mul]
      _ = _ := congrArg (fun n : ℕ => (n:R)) (pow_add p k k).symm
  have hD : (t*w)*(t*A)+(t*w)^2*B=t^2*(A*w+B*w^2) := by ring
  change χ (1+(t*w)*(t*A)+(t*w)^2*B)*rationalValue χ f g x =
    rationalValue χ f g x*ψ (E A*((v:ℕ):ZMod p)+E B*((v:ℕ):ZMod p)^2)
  rw [show 1+(t*w)*(t*A)+(t*w)^2*B=1+((t*w)*(t*A)+(t*w)^2*B) by ring,
    hD,hq]
  have he : E (A*w+B*w^2)=E A*((v:ℕ):ZMod p)+E B*((v:ℕ):ZMod p)^2 := by
    simp [w]
  rw [←he,lastLayerChar_apply_reduction hp _ χ,mul_comm]

theorem norm_odd_block_gauss_le (p : ℕ) [Fact p.Prime] (hp2 : p≠2)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (A B : ZMod p) :
    ‖∑ v : ZMod p, ψ (A*v+B*v^2)‖ ≤
      (if B=0 then (if A=0 then (p:ℝ) else 0) else Real.sqrt p) := by
  classical
  by_cases hB : B=0
  · simp only [hB,zero_mul,add_zero,ite_true]
    rw [linear_gauss_sum p ψ hψ A]
    split <;> simp
  · simp only [hB,ite_false,add_comm (A*_)]
    exact le_of_eq (quadratic_gauss_norm p ψ hψ hp2 B A hB)

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

noncomputable section

theorem castHom_odd_phase_eq_zero_of_small_reduction {p k : ℕ} (hp : p.Prime)
    (A : ZMod (p^(k+k+1))) (hA : lastLayerReduction p (k+k) A=0) :
    let E := ZMod.castHom (Nat.pow_dvd_pow p (by omega : k+1≤k+k+1)) (ZMod (p^(k+1)))
    E (((p^k:ℕ):ZMod (p^(k+k+1)))*A)=0 := by
  let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  let E := ZMod.castHom (Nat.pow_dvd_pow p (by omega : k+1≤k+k+1)) (ZMod (p^(k+1)))
  change E (((p^k:ℕ):ZMod (p^(k+k+1)))*A)=0
  obtain ⟨u,hu⟩ := (zmod_castHom_eq_zero_iff_dvd_val (dvd_pow_self p (Nat.succ_ne_zero (k+k))) A).mp hA
  conv_lhs => rw [←ZMod.natCast_zmod_val A,hu,←Nat.cast_mul,←mul_assoc,←pow_succ,Nat.cast_mul]
  rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem criticalDvd_of_singular_block {p k : ℕ} (hp : p.Prime) (c : Fin 4 → ℤ) (n : ℕ) :
    let R := ZMod (p^(k+k+1)); let x : R := (n:R)
    let f := splitQuadratic (c 0:R) (c 1:R)
    let g := splitQuadratic (c 2:R) (c 3:R)
    let E := lastLayerReduction p (k+k)
    ∀ A : R, IsUnit (f.eval x) → IsUnit (g.eval x) →
      logarithmicSlope f g x=((p^k:ℕ):R)*A →
      E A=0 → E (quadraticSlopeCoeff f g x)=0 →
      (p:ℤ)^(k+1)∣criticalIntEval c n ∧
        (p:ℤ)∣2*criticalLeading (c 0) (c 1) (c 2) (c 3)*(n:ℤ)+
          2*criticalMiddle (c 0) (c 1) (c 2) (c 3) := by
  let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  intro A hF hG hS hA hB
  let R := ZMod (p^(k+k+1))
  let f := splitQuadratic (c 0:R) (c 1:R)
  let g := splitQuadratic (c 2:R) (c 3:R)
  let x : R := (n:R)
  let E := lastLayerReduction p (k+k)
  let L := criticalLeading (c 0) (c 1) (c 2) (c 3)
  let M := criticalMiddle (c 0) (c 1) (c 2) (c 3)
  change logarithmicSlope f g x=((p^k:ℕ):R)*A at hS
  change E A=0 at hA
  change E (quadraticSlopeCoeff f g x)=0 at hB
  constructor
  · apply (criticalDvd_iff_phase_support (Nat.pow_dvd_pow p (by omega : k+1≤k+k+1)) c n hF hG).mpr
    rw [←zmod_castHom_eq_zero_iff_dvd_val (Nat.pow_dvd_pow p (by omega : k+1≤k+k+1)),hS]
    exact castHom_odd_phase_eq_zero_of_small_reduction hp A hA
  · have hs : E (logarithmicSlope f g x)=0 := by rw [hS,map_mul,hA,mul_zero]
    have hb := congrArg E (quadraticSlopeCoeff_mul_eval_eq f g hF hG)
    change E (quadraticSlopeCoeff f g x*f.eval x*g.eval x) =
      E (g.eval x-f.eval x-g.derivative.eval x*f.eval x*logarithmicSlope f g x) at hb
    rw [map_mul,map_mul,hB,zero_mul,zero_mul,map_sub,map_sub,map_mul,map_mul,hs,mul_zero,sub_zero] at hb
    have hij : E (g.eval x)-E (f.eval x)=((L*(n:ℤ)+M:ℤ):ZMod p) := by
      simp only [f,g,x,splitQuadratic,eval_mul,eval_sub,eval_X,eval_C]
      simp only [L,M,criticalLeading,criticalMiddle,map_mul,map_sub,map_natCast,map_intCast,
        Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast]
      ring
    rw [hij] at hb
    have hj : (p:ℤ)∣L*(n:ℤ)+M := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb.symm
    convert (dvd_mul_of_dvd_right hj (2:ℤ)) using 1
    ring

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial GoldbachBurgess
open scoped Classical

noncomputable section

private theorem odd_increment_cube {p k : ℕ} (hk : 0<k) (v : ℕ) :
    ((((p^k:ℕ):ZMod (p^(k+k+1))))*(v:ZMod (p^(k+k+1))))^3=0 := by
  rw [←Nat.cast_mul,←Nat.cast_pow,ZMod.natCast_eq_zero_iff,mul_pow,←pow_mul]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _

private theorem odd_unitSupport_lift (p k : ℕ) (hk : 0<k) (c : Fin 4 → ℤ) (u v : ℕ) :
    balancedUnitSupport (p^(k+k+1)) c (u+p^k*v) ↔ balancedUnitSupport (p^(k+k+1)) c u := by
  unfold balancedUnitSupport balancedF balancedG
  simp only [Nat.cast_add,Nat.cast_mul]
  exact and_congr
    (isUnit_splitQuadratic_eval_add_iff _ _ _ ⟨3,odd_increment_cube hk v⟩)
    (isUnit_splitQuadratic_eval_add_iff _ _ _ ⟨3,odd_increment_cube hk v⟩)

private theorem odd_supportedCritical_lift {p k : ℕ} (hk : 0<k) (c : Fin 4 → ℤ) (u v : ℕ) :
    supportedCritical p (p^(k+k+1)) k c (u+p^k*v) ↔ supportedCritical p (p^(k+k+1)) k c u := by
  unfold supportedCritical
  apply and_congr (odd_unitSupport_lift p k hk c u v)
  simpa only [criticalIntEval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
    quadratic_critical_lift_iff p k k u v le_rfl
      (criticalLeading (c 0) (c 1) (c 2) (c 3))
      (criticalMiddle (c 0) (c 1) (c 2) (c 3))
      (criticalConstant (c 0) (c 1) (c 2) (c 3))

private theorem odd_supportedCritical_singular_lift {p k : ℕ} (hk : 0<k)
    (c : Fin 4 → ℤ) (u v : ℕ)
    (hU : balancedUnitSupport (p^(k+k+1)) c u)
    (h₀ : (p:ℤ)^(k+1)∣criticalIntEval c u)
    (h₁ : (p:ℤ)∣2*criticalLeading (c 0) (c 1) (c 2) (c 3)*(u:ℤ)+
      2*criticalMiddle (c 0) (c 1) (c 2) (c 3)) :
    supportedCritical p (p^(k+k+1)) (k+1) c (u+p^k*v) := by
  refine ⟨(odd_unitSupport_lift p k hk c u v).mpr hU,?_⟩
  simpa only [criticalIntEval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
    quadratic_critical_singular_lift p k u v hk
      (criticalLeading (c 0) (c 1) (c 2) (c 3))
      (criticalMiddle (c 0) (c 1) (c 2) (c 3))
      (criticalConstant (c 0) (c 1) (c 2) (c 3)) h₀ h₁

/-- The second stationary-phase inequality, retaining both critical residue
counts from Burgess 1962, §2, Lemma 4. -/
theorem norm_balanced_odd_prime_power_le_supportedCounts {p k : ℕ} [Fact p.Prime]
    (hp2 : p≠2) (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k+1))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) :
    let q := p^(k+k+1)
    let _ : NeZero q := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖completeBalancedCorrelation χ c‖≤(p:ℝ)^k*
      (Real.sqrt p*supportedCriticalCount p q k k c+
        supportedCriticalCount p q (k+1) (k+1) c) := by
  classical
  let hp : p.Prime := Fact.out
  let q := p^(k+k+1)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod q
  let f := balancedF q c
  let g := balancedG q c
  let W := supportedRationalValue (p:=p) χ c k
  let I (j n : ℕ) : ℝ := if supportedCritical p q j c n then 1 else 0
  let ψ := lastLayerChar hp (by omega : 0<k+k) χ
  let E := lastLayerReduction p (k+k)
  have hψ : ψ.IsPrimitive := lastLayerChar_isPrimitive hp _ χ hχ
  have hI (j n : ℕ) : 0≤I j n := by unfold I; split <;> norm_num
  have he' := @sum_balanced_eq_supported_stationary p (k+1) k
  rw [show k+1+k=k+k+1 by omega] at he'
  have hCorr := he' hp hk (by omega : k≤k+1) χ hχ c
  change completeBalancedCorrelation χ c = ((p^k:ℕ):ℂ)*∑ u : Fin (p^(k+1)), W u.val at hCorr
  have hrad : p^(k+1) = p*p^k := by rw [pow_succ,mul_comm]
  rw [sum_fin_digits_of_eq hrad W] at hCorr
  change ‖completeBalancedCorrelation χ c‖ ≤ (p:ℝ)^k*_
  rw [hCorr,norm_mul,Complex.norm_natCast,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u : Fin (p^k),
        (Real.sqrt p * I k u.val + ∑ v : Fin p, I (k+1) (u.val+p^k*v.val)) := by
      apply sum_le_sum
      intro u _
      let x : R := (u.val:R)
      let Y (v : Fin p) : ℕ := u.val+p^k*v.val
      by_cases hC : supportedCritical p q k c u.val
      · have hS : p^k∣(logarithmicSlope f g x).val :=
          (criticalDvd_iff_phase_support (Nat.pow_dvd_pow p (by omega : k≤k+k+1)) c u.val hC.1.1 hC.1.2).mp hC.2
        obtain ⟨A,hA⟩ := odd_phase_lift_exists hp _ hS
        let B := quadraticSlopeCoeff f g x
        have hVal (v : Fin p) : W (Y v)=
            rationalValue χ f g (x+((p^k:ℕ):R)*(v.val:R)) := by
          have hv := (odd_supportedCritical_lift hk c u.val v.val).mpr hC
          simp [W,supportedRationalValue,Y,x,f,g,q,hv]
        have hSum : (∑ v : Fin p,W (Y v)) =
            rationalValue χ f g x * ∑ v : ZMod p, ψ (E A*v+E B*v^2) := by
          simp_rw [hVal]
          exact sum_rationalValue_odd_prime_power_block hp hk χ
            (c 0:R) (c 1:R) (c 2:R) (c 3:R) x A hC.1.1 hC.1.2 hA
        change ‖∑ v : Fin p,W (Y v)‖ ≤ _
        rw [hSum,norm_mul]
        refine (mul_le_mul_of_nonneg_right (norm_rationalValue_le_one _ _ _ _) (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_odd_block_gauss_le p hp2 ψ hψ (E A) (E B)).trans ?_
        have hs : I k u.val=1 := ite_eq_left hC
        rw [hs,mul_one]
        have hNon : 0≤∑ v : Fin p,I (k+1) (Y v) := sum_nonneg (fun v _=>hI _ _)
        change (if E B=0 then (if E A=0 then (p:ℝ) else 0) else Real.sqrt p) ≤
          Real.sqrt p+∑ v : Fin p, I (k+1) (Y v)
        split
        · rename_i hB
          split
          · rename_i h₁
            obtain ⟨hNext,hDeriv⟩ := criticalDvd_of_singular_block hp c u.val A hC.1.1 hC.1.2 hA h₁ hB
            have hAll (v : Fin p) : I (k+1) (Y v)=1 :=
              ite_eq_left (odd_supportedCritical_singular_lift hk c u.val v.val hC.1 hNext hDeriv)
            simp_rw [hAll,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
            exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
          · exact add_nonneg (Real.sqrt_nonneg _) hNon
        · exact le_add_of_nonneg_right hNon
      · have hVal (v : Fin p) : W (Y v)=0 := by
          have hv := mt (odd_supportedCritical_lift hk c u.val v.val).mp hC
          exact ite_eq_right hv
        change ‖∑ v : Fin p,W (Y v)‖ ≤ _
        simp_rw [hVal,sum_const_zero,norm_zero]
        apply add_nonneg
        · exact mul_nonneg (Real.sqrt_nonneg _) (hI _ _)
        · exact sum_nonneg (fun v _=>hI _ _)
    _ = _ := by
      rw [sum_add_distrib,←mul_sum]
      have hSum₁ := card_filter_range_eq_sum_fin (q:=p^k) (supportedCritical p q k c)
      have hSum₂ := card_filter_range_eq_sum_fin (q:=p^(k+1)) (supportedCritical p q (k+1) c)
      change _ = ∑ u : Fin (p^(k+1)), I (k+1) u.val at hSum₂
      rw [sum_fin_digits_of_eq hrad (I (k+1))] at hSum₂
      exact congrArg₂ (fun u v : ℝ=>Real.sqrt p*u+v) hSum₁.symm hSum₂.symm

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

/-- A prime-power root multiplicity costs no more than the square root
of the discriminant gcd, with an extra allowance of j layers. -/
theorem primePower_pow_le_sqrt_gcd_mul {p ν m j : ℕ} [Fact p.Prime] {D : ℤ}
    (hq : 2*m≤ν+j) (hD : 2*m≤padicValInt p D+j) :
    (p:ℝ)^m≤Real.sqrt ((p:ℝ)^j)*Real.sqrt (Nat.gcd (p^ν) D.natAbs) := by
  let e := 2*m-j
  have ep : e≤ν := by dsimp only [e]; omega
  have ed : e≤padicValInt p D := by dsimp only [e]; omega
  have hp := (Fact.out : p.Prime)
  have hg : p^e∣Nat.gcd (p^ν) D.natAbs := by
    apply Nat.dvd_gcd (Nat.pow_dvd_pow _ ep)
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr ed)
  have hG := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)) hg
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  rw [←Real.sqrt_mul (by positivity),←Real.sqrt_sq (by positivity : 0≤(p:ℝ)^m)]
  apply Real.sqrt_le_sqrt
  rw [←pow_mul]
  calc
    _ ≤ (p:ℝ)^(j+e) := pow_le_pow_right₀ hpR (by dsimp only [e]; omega)
    _ = (p:ℝ)^j*(p:ℝ)^e := by rw [pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by positivity)

theorem primePower_pow_min_loss_le {p ν k j : ℕ} [Fact p.Prime] {D : ℤ}
    (hν : 2*k≤ν+j) :
    (p:ℝ)^(min k (padicValInt p D/2+padicValInt p (2:ℤ)))≤
      2*Real.sqrt ((p:ℝ)^j)*Real.sqrt (Nat.gcd (p^ν) D.natAbs) := by
  let v := padicValInt p D/2
  let b := padicValInt p (2:ℤ)
  let m := min k v
  have hp := (Fact.out : p.Prime)
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  have hb : (p:ℝ)^b≤2 := by
    have hb : p^b∣2 := by
      have hh := padicValInt_dvd (p:=p) (2:ℤ)
      change (p:ℤ)^b∣(2:ℤ) at hh
      exact_mod_cast hh
    exact_mod_cast Nat.le_of_dvd (by decide : 0<2) hb
  have hm := primePower_pow_le_sqrt_gcd_mul (p:=p) (ν:=ν) (m:=m) (j:=j) (D:=D)
    (by dsimp only [m]; omega) (by dsimp only [m,v]; omega)
  change (p:ℝ)^(min k (v+b))≤_
  calc
    _ ≤ (p:ℝ)^(b+m) := pow_le_pow_right₀ hpR (by dsimp only [m]; omega)
    _ = (p:ℝ)^b*(p:ℝ)^m := by rw [pow_add]
    _ ≤ 2*(p:ℝ)^m := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open Finset Polynomial GoldbachBurgess
open scoped Classical

noncomputable section

private theorem card_filter_range_eq_sum_fin_dec {q : ℕ} (P : ℕ→Prop) [DecidablePred P] :
    (((range q).filter P).card:ℝ)=∑ u : Fin q, if P u.val then (1:ℝ) else 0 := by
  calc
    _ = ∑ u ∈ range q, if P u then (1:ℝ) else 0 := by rw [←sum_filter]; simp
    _ = _ := (Fin.sum_univ_eq_sum_range (fun u : ℕ => if P u then (1:ℝ) else 0) q).symm

theorem criticalCount_more_digits (p k : ℕ) (c : Fin 4 → ℤ) :
    (criticalCount p (k+1) k c:ℝ)=p*(criticalCount p k k c:ℝ) := by
  unfold criticalCount
  rw [card_filter_range_eq_sum_fin_dec (q:=p^(k+1)) (fun n : ℕ => (p:ℤ)^k∣criticalIntEval c n),
    card_filter_range_eq_sum_fin_dec (q:=p^k) (fun n : ℕ => (p:ℤ)^k∣criticalIntEval c n)]
  have hrad : p^(k+1)=p*p^k := by rw [pow_succ,mul_comm]
  rw [sum_fin_digits_of_eq hrad (fun n : ℕ => if (p:ℤ)^k∣criticalIntEval c n then (1:ℝ) else 0)]
  have hI (u v : ℕ) : (p:ℤ)^k∣criticalIntEval c (u+p^k*v) ↔
      (p:ℤ)^k∣criticalIntEval c u := by
    simpa only [criticalIntEval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
      quadratic_critical_lift_iff p k k u v le_rfl
        (criticalLeading (c 0) (c 1) (c 2) (c 3))
        (criticalMiddle (c 0) (c 1) (c 2) (c 3))
        (criticalConstant (c 0) (c 1) (c 2) (c 3))
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  calc
    _ = ∑ _ : Fin p, (if (p:ℤ)^k∣criticalIntEval c u.val then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro v _
      exact if_congr (hI u.val v.val) rfl rfl
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem norm_completeBalancedCorrelation_le_modulus {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : Fin 4 → ℤ) :
    ‖completeBalancedCorrelation χ c‖≤q := by
  classical
  rw [completeBalancedCorrelation_eq_sum_rationalValue]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ x : ZMod q, (1:ℝ) := sum_le_sum (fun x _ => norm_rationalValue_le_one χ _ _ x)
    _ = _ := by simp [ZMod.card]

theorem criticalCount_le_discriminant {p k : ℕ} [Fact p.Prime]
    (c : Fin 4 → ℤ)
    (hD : (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)≠0) :
    let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
    (criticalCount p k k c:ℝ) ≤ 2*(p:ℝ)^(min k (padicValInt p D/2+padicValInt p (2:ℤ))) := by
  dsimp only
  have hr := quadratic_critical_roots_card_le (p:=p) (k:=k)
    (criticalConstant_eq (c 0) (c 1) (c 2) (c 3)) (by rwa [critical_discriminant_eq])
  dsimp only at hr
  rw [critical_discriminant_eq] at hr
  exact_mod_cast hr

theorem criticalIntEval_shared {c : Fin 4 → ℤ} (h : c 2=c 1 ∨ c 3=c 1) (x : ℤ) :
    criticalIntEval c x = (c 0-(c 2+c 3-c 1))*(x-c 1)^2 := by
  rcases h with h|h
  · simp only [criticalIntEval,criticalLeading,criticalMiddle,criticalConstant,h]
    ring
  · simp only [criticalIntEval,criticalLeading,criticalMiddle,criticalConstant,h]
    ring

theorem criticalDvd_iff_of_shared {p q b : ℕ} (hdiv : p^b∣q) {c : Fin 4 → ℤ}
    (h : c 2=c 1 ∨ c 3=c 1) (n : ℕ) (hU : balancedUnitSupport q c n) :
    (p:ℤ)^b∣criticalIntEval c n ↔ (p:ℤ)^b∣c 0-(c 2+c 3-c 1) := by
  let E := ZMod.castHom hdiv (ZMod (p^b))
  have hF : IsUnit ((n:ZMod q)-(c 1:ZMod q)) := by
    have hF := hU.1
    simp only [balancedF,splitQuadratic,eval_mul,eval_sub,eval_X,eval_C] at hF
    exact (Commute.all _ _).isUnit_mul_iff.mp hF |>.2
  have hu : IsUnit (((n:ℤ)-c 1:ℤ):ZMod (p^b)) := by
    have hL := hF.map E
    simpa only [map_sub,map_natCast,map_intCast,Int.cast_sub,Int.cast_natCast] using hL
  rw [criticalIntEval_shared h,←Int.natCast_pow,
    ←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul,Int.cast_pow]
  constructor
  · intro hD
    apply (hu.pow 2).mul_left_inj.mp
    simpa only [zero_mul] using hD
  · intro hD
    rw [hD,zero_mul]

theorem supportedCriticalCount_le_of_shared {p q a b : ℕ} (hdiv : p^b∣q) {c : Fin 4 → ℤ}
    (h : c 2=c 1 ∨ c 3=c 1) :
    supportedCriticalCount p q a b c ≤ if (p:ℤ)^b∣c 0-(c 2+c 3-c 1) then p^a else 0 := by
  classical
  split
  · simpa only [supportedCriticalCount,card_range] using
      (card_filter_le (s:=range (p^a)) (supportedCritical p q b c))
  · rename_i hd
    have hEmpty : ((range (p^a)).filter (supportedCritical p q b c))=∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro n hn
      have hS := (mem_filter.mp hn).2
      exact hd ((criticalDvd_iff_of_shared hdiv h n hS.1).mp hS.2)
    simp [supportedCriticalCount,hEmpty]

theorem sqrt_primePower_even (p k : ℕ) :
    Real.sqrt ((p:ℝ)^(k+k)) = (p:ℝ)^k := by
  rw [pow_add,←pow_two,Real.sqrt_sq (by positivity)]

theorem sqrt_primePower_odd (p k : ℕ) :
    Real.sqrt ((p:ℝ)^(k+k+1)) = (p:ℝ)^k*Real.sqrt p := by
  rw [pow_succ,Real.sqrt_mul (by positivity),sqrt_primePower_even]

theorem primePower_le_gcd_of_int_dvd {p ν j : ℕ} (hp : p.Prime) {d : ℤ}
    (hj : j≤ν) (hD : (p:ℤ)^j∣d) :
    (p:ℝ)^j ≤ (Nat.gcd (p^ν) d.natAbs:ℝ) := by
  have hd : p^j∣d.natAbs := Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using hD)
  have h := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))
    (Nat.dvd_gcd (Nat.pow_dvd_pow p hj) hd)
  exact_mod_cast h

end
end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open GoldbachBurgess
open scoped Classical

theorem norm_balanced_even_prime_power_shared {p k : ℕ} [Fact p.Prime]
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) (h : c 2=c 1 ∨ c 3=c 1) :
    let _ : NeZero (p^(k+k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let d := c 0-(c 2+c 3-c 1)
    ‖completeBalancedCorrelation χ c‖≤Real.sqrt ((p:ℝ)^(k+k))*(Nat.gcd (p^(k+k)) d.natAbs:ℝ) := by
  let hp : p.Prime := Fact.out
  let q := p^(k+k)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let d := c 0-(c 2+c 3-c 1)
  have hdiv : p^k∣q := Nat.pow_dvd_pow p (by omega)
  have hB := norm_balanced_prime_power_le_supportedCriticalCount hp hk le_rfl χ hχ c
  have hC := supportedCriticalCount_le_of_shared (a:=k) hdiv h
  change supportedCriticalCount p q k k c≤ if (p:ℤ)^k∣d then p^k else 0 at hC
  rw [sqrt_primePower_even]
  refine hB.trans ?_
  rw [Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hd : (p:ℤ)^k∣d
  · rw [ite_eq_left hd] at hC
    exact (show (supportedCriticalCount p q k k c:ℝ)≤(p:ℝ)^k by exact_mod_cast hC).trans
      (primePower_le_gcd_of_int_dvd hp (by omega : k≤k+k) hd)
  · rw [ite_eq_right hd] at hC
    rw [Nat.le_zero.mp hC,Nat.cast_zero]
    positivity

theorem norm_balanced_odd_prime_power_shared {p k : ℕ} [Fact p.Prime]
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k+1))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) (h : c 2=c 1 ∨ c 3=c 1) :
    let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let d := c 0-(c 2+c 3-c 1)
    ‖completeBalancedCorrelation χ c‖≤2*Real.sqrt ((p:ℝ)^(k+k+1))*(Nat.gcd (p^(k+k+1)) d.natAbs:ℝ) := by
  let hp : p.Prime := Fact.out
  let q := p^(k+k+1)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let d := c 0-(c 2+c 3-c 1)
  let G : ℝ := Nat.gcd q d.natAbs
  have hdiv : p^k∣q := Nat.pow_dvd_pow p (by omega)
  have hdiv' : p^(k+1)∣q := Nat.pow_dvd_pow p (by omega)
  have hC := supportedCriticalCount_le_of_shared (a:=k) hdiv h
  have hC' := supportedCriticalCount_le_of_shared (a:=k+1) hdiv' h
  have hWide := supportedCriticalCount_le_of_shared (a:=k+1) hdiv h
  change supportedCriticalCount p q k k c≤ if (p:ℤ)^k∣d then p^k else 0 at hC
  change supportedCriticalCount p q (k+1) (k+1) c≤ if (p:ℤ)^(k+1)∣d then p^(k+1) else 0 at hC'
  change supportedCriticalCount p q (k+1) k c≤ if (p:ℤ)^k∣d then p^(k+1) else 0 at hWide
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  by_cases hBig : (p:ℤ)^(k+1)∣d
  · have hG : (p:ℝ)^(k+1)≤G := primePower_le_gcd_of_int_dvd hp (by omega : k+1≤k+k+1) hBig
    have hS : Real.sqrt ((p:ℝ)^(k+k+1))≤(p:ℝ)^(k+1) := by
      rw [sqrt_primePower_odd,pow_succ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        Real.sqrt (p:ℝ) ≤ Real.sqrt ((p:ℝ)^2) := by
          apply Real.sqrt_le_sqrt
          simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hpR (Nat.cast_nonneg (α:=ℝ) p)
        _ = _ := Real.sqrt_sq (by positivity)
    refine (norm_completeBalancedCorrelation_le_modulus χ c).trans ?_
    simp only [Nat.cast_pow]
    change (p:ℝ)^(k+k+1)≤2*Real.sqrt ((p:ℝ)^(k+k+1))*G
    have ht := mul_le_mul_of_nonneg_left (hS.trans hG) (Real.sqrt_nonneg ((p:ℝ)^(k+k+1)))
    rw [←pow_two,Real.sq_sqrt (by positivity)] at ht
    nlinarith only [ht,show 0≤Real.sqrt ((p:ℝ)^(k+k+1))*G by positivity]
  · have hz : supportedCriticalCount p q (k+1) (k+1) c=0 := by
      rw [ite_eq_right hBig] at hC'
      exact Nat.le_zero.mp hC'
    rw [sqrt_primePower_odd]
    change ‖completeBalancedCorrelation χ c‖≤2*((p:ℝ)^k*Real.sqrt p)*G
    by_cases hSmall : (p:ℤ)^k∣d
    · have hG : (p:ℝ)^k≤G := primePower_le_gcd_of_int_dvd hp (by omega : k≤k+k+1) hSmall
      by_cases hp2 : p=2
      · have hB := @norm_balanced_prime_power_le_supportedCriticalCount p (k+1) k hp hk (by omega)
        rw [show k+1+k=k+k+1 by omega] at hB
        specialize hB χ hχ c
        rw [ite_eq_left hSmall] at hWide
        refine hB.trans ?_
        rw [Nat.cast_pow]
        have hP : (p:ℝ)≤2*Real.sqrt p := by
          have hs := Real.sqrt_le_sqrt hpR
          simp only [Real.sqrt_one,hp2,Nat.cast_ofNat] at hs ⊢
          linarith only [hs]
        calc
          _ ≤ (p:ℝ)^k*(p:ℝ)^(k+1) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hWide) (by positivity)
          _ = ((p:ℝ)^k*(p:ℝ)^k)*p := by rw [pow_succ]; ring
          _ ≤ ((p:ℝ)^k*(p:ℝ)^k)*(2*Real.sqrt p) :=
            mul_le_mul_of_nonneg_left hP (by positivity)
          _ = (2*((p:ℝ)^k*Real.sqrt p))*(p:ℝ)^k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
      · rw [ite_eq_left hSmall] at hC
        refine (norm_balanced_odd_prime_power_le_supportedCounts hp2 hk χ hχ c).trans ?_
        rw [hz,Nat.cast_zero,add_zero]
        have hOne : (supportedCriticalCount p q k k c:ℝ)≤G :=
          (show (supportedCriticalCount p q k k c:ℝ)≤(p:ℝ)^k by exact_mod_cast hC).trans hG
        calc
          _ ≤ (p:ℝ)^k*(Real.sqrt p*G) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOne (Real.sqrt_nonneg _)) (by positivity)
          _ ≤ _ := by nlinarith only [show 0≤(p:ℝ)^k*(Real.sqrt p*G) by positivity]
    · rw [ite_eq_right hSmall] at hC hWide
      have hB := @norm_balanced_prime_power_le_supportedCriticalCount p (k+1) k hp hk (by omega)
      rw [show k+1+k=k+k+1 by omega] at hB
      specialize hB χ hχ c
      refine hB.trans ?_
      rw [Nat.le_zero.mp hWide,Nat.cast_zero,mul_zero]
      positivity

theorem norm_balanced_prime_power_shared {p ν : ℕ} [Fact p.Prime]
    (hν : 2≤ν) (χ : DirichletCharacter ℂ (p^ν)) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) (h : c 2=c 1 ∨ c 3=c 1) :
    let _ : NeZero (p^ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let d := c 0-(c 2+c 3-c 1)
    ‖completeBalancedCorrelation χ c‖≤2*Real.sqrt ((p:ℝ)^ν)*(Nat.gcd (p^ν) d.natAbs:ℝ) := by
  let _ : NeZero (p^ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  rcases Nat.even_or_odd ν with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : 0<k := by omega
    have he : ν=k+k := by omega
    clear hk
    subst ν
    refine (norm_balanced_even_prime_power_shared hk' χ hχ c h).trans ?_
    nlinarith only [show 0≤Real.sqrt ((p:ℝ)^(k+k))*(Nat.gcd (p^(k+k)) (c 0-(c 2+c 3-c 1)).natAbs:ℝ) by positivity]
  · have hk' : 0<k := by omega
    have he : ν=k+k+1 := by omega
    clear hk
    subst ν
    exact norm_balanced_odd_prime_power_shared hk' χ hχ c h

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgessPrimePower

open GoldbachBurgess

theorem norm_balanced_odd_prime_power_le_firstCount {p k : ℕ} (hp : p.Prime)
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k+1))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ) :
    let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ‖completeBalancedCorrelation χ c‖ ≤ (p:ℝ)^k*p*(criticalCount p k k c:ℝ) := by
  let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  have h := @norm_balanced_prime_power_le_criticalCount p (k+1) k hp hk (by omega)
  rw [show k+1+k=k+k+1 by omega] at h
  specialize h χ hχ c
  simpa only [criticalCount_more_digits,Nat.cast_pow,mul_assoc] using h

theorem norm_balanced_even_prime_power_sqrt_gcd {p k : ℕ} [Fact p.Prime]
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ)
    (hD : (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)≠0) :
    let _ : NeZero (p^(k+k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
    ‖completeBalancedCorrelation χ c‖ ≤ 4*Real.sqrt ((p:ℝ)^(k+k))*Real.sqrt (Nat.gcd (p^(k+k)) D.natAbs) := by
  let _ : NeZero (p^(k+k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
  let G := Real.sqrt (Nat.gcd (p^(k+k)) D.natAbs)
  have h := norm_balanced_even_prime_power_discriminant hk χ hχ c hD
  have hv := primePower_pow_min_loss_le (p:=p) (ν:=k+k) (k:=k) (j:=0) (D:=D) (by omega)
  have h' : (p:ℝ)^(min k (padicValInt p D/2+padicValInt p (2:ℤ)))≤2*G := by
    simpa only [G,pow_zero,Real.sqrt_one,mul_one] using hv
  rw [sqrt_primePower_even]
  change ‖completeBalancedCorrelation χ c‖≤4*(p:ℝ)^k*G
  refine h.trans ?_
  calc
    _ ≤ (2*(p:ℝ)^k)*(2*G) := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

theorem norm_balanced_odd_prime_power_sqrt_gcd {p k : ℕ} [Fact p.Prime]
    (hk : 0<k) (χ : DirichletCharacter ℂ (p^(k+k+1))) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ)
    (hD : (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)≠0) :
    let _ : NeZero (p^(k+k+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
    ‖completeBalancedCorrelation χ c‖≤8*Real.sqrt ((p:ℝ)^(k+k+1))*Real.sqrt (Nat.gcd (p^(k+k+1)) D.natAbs) := by
  let hp : p.Prime := Fact.out
  let q := p^(k+k+1)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
  let G := Real.sqrt (Nat.gcd q D.natAbs)
  have h₁ : (criticalCount p k k c:ℝ)≤4*G := by
    refine (criticalCount_le_discriminant c hD).trans ?_
    have hv := primePower_pow_min_loss_le (p:=p) (ν:=k+k+1) (k:=k) (j:=0) (D:=D) (by omega)
    have hv' : (p:ℝ)^(min k (padicValInt p D/2+padicValInt p (2:ℤ)))≤2*G := by
      simpa only [G,pow_zero,Real.sqrt_one,mul_one] using hv
    simpa only [←mul_assoc,show (2:ℝ)*2=4 by norm_num] using
      mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤2)
  have h₂ : (criticalCount p (k+1) (k+1) c:ℝ)≤4*Real.sqrt p*G := by
    refine (criticalCount_le_discriminant c hD).trans ?_
    have hv := primePower_pow_min_loss_le (p:=p) (ν:=k+k+1) (k:=k+1) (j:=1) (D:=D) (by omega)
    have hv' : (p:ℝ)^(min (k+1) (padicValInt p D/2+padicValInt p (2:ℤ)))≤2*Real.sqrt p*G := by
      simpa only [G,pow_one] using hv
    simpa only [←mul_assoc,show (2:ℝ)*2=4 by norm_num] using
      mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤2)
  rw [sqrt_primePower_odd]
  change ‖completeBalancedCorrelation χ c‖≤8*((p:ℝ)^k*Real.sqrt p)*G
  by_cases hp2 : p=2
  · refine (norm_balanced_odd_prime_power_le_firstCount hp hk χ hχ c).trans ?_
    have hs : (1:ℝ)≤Real.sqrt p := by
      rw [←Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_lt.le)
    have hpp : (p:ℝ)≤2*Real.sqrt p := by
      simp only [hp2,Nat.cast_ofNat] at hs ⊢
      linarith only [hs]
    calc
      _ ≤ ((p:ℝ)^k*p)*(4*G) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = ((p:ℝ)^k*(4*G))*p := by ring
      _ ≤ ((p:ℝ)^k*(4*G))*(2*Real.sqrt p) := mul_le_mul_of_nonneg_left hpp (by positivity)
      _ = _ := by ring
  · refine (norm_balanced_odd_prime_power_le_supportedCounts hp2 hk χ hχ c).trans ?_
    have h₁' := (show (supportedCriticalCount p q k k c:ℝ)≤criticalCount p k k c by
        exact_mod_cast supportedCriticalCount_le_criticalCount p q k k c).trans h₁
    have h₂' := (show (supportedCriticalCount p q (k+1) (k+1) c:ℝ)≤criticalCount p (k+1) (k+1) c by
        exact_mod_cast supportedCriticalCount_le_criticalCount p q (k+1) (k+1) c).trans h₂
    calc
      _ ≤ (p:ℝ)^k*(Real.sqrt p*(4*G)+(4*Real.sqrt p)*G) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h₁' (Real.sqrt_nonneg _)) h₂') (by positivity)
      _ = _ := by ring

theorem norm_balanced_prime_power_sqrt_gcd {p ν : ℕ} [Fact p.Prime]
    (hν : 2≤ν) (χ : DirichletCharacter ℂ (p^ν)) (hχ : χ.IsPrimitive)
    (c : Fin 4 → ℤ)
    (hD : (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)≠0) :
    let _ : NeZero (p^ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let D := (c 0-c 2)*(c 0-c 3)*(c 1-c 2)*(c 1-c 3)
    ‖completeBalancedCorrelation χ c‖≤8*Real.sqrt ((p:ℝ)^ν)*Real.sqrt (Nat.gcd (p^ν) D.natAbs) := by
  let _ : NeZero (p^ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  rcases Nat.even_or_odd ν with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hk' : 0<k := by omega
    have he : ν=k+k := by omega
    clear hk
    subst ν
    refine (norm_balanced_even_prime_power_sqrt_gcd hk' χ hχ c hD).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (4:ℝ)≤8) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · have hk' : 0<k := by omega
    have he : ν=k+k+1 := by omega
    clear hk
    subst ν
    exact norm_balanced_odd_prime_power_sqrt_gcd hk' χ hχ c hD

end GoldbachBurgessPrimePower
end

section
namespace GoldbachBurgess

open Finset GoldbachQuadraticCorrelation
open scoped Classical

/-- The integer differences in the local correlation bound are the natural
displacements in the averaging box, even for the negative offset convention. -/
theorem of_integer_solitary_gcd {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (M : ℝ)
    (hCorr : ∀ a : Fin 4→ℤ, (∃ i : Fin 4, ∀ j : Fin 4,j≠i → a j≠a i) →
      ∃ i : Fin 4, (∀ j : Fin 4,j≠i → a j≠a i) ∧ ‖completeBalancedCorrelation χ a‖ ≤
        M*(q.gcd ((∏ j∈(univ:Finset (Fin 4)).erase i,(a i-a j)).natAbs):ℝ)) :
    ∀ a : Fin 4→ℕ, (∃ i,solitary a i) →
      ∃ i, solitary a i ∧ ‖completeBalancedCorrelation χ (fun j=>-((a j+1:ℕ):ℤ))‖ ≤
        M*(q.gcd (∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j)):ℝ) := by
  intro a hA
  let R (i : Fin 4) : ℤ := -((a i+1:ℕ):ℤ)
  have hR (i : Fin 4) : (∀ j : Fin 4,j≠i → R j≠R i) ↔ solitary a i := by
    constructor
    · intro h j hji he
      apply h j hji
      simp only [R,he]
    · intro h j hji he
      apply h j hji
      dsimp only [R] at he
      omega
  obtain ⟨i,hi⟩ := hA
  obtain ⟨i,hi,hCorr⟩ := hCorr R ⟨i,(hR i).mpr hi⟩
  refine ⟨i,(hR i).mp hi,?_⟩
  have he : (∏ j∈(univ:Finset (Fin 4)).erase i, (R i-R j)).natAbs =
      ∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j) := by
    have hAbs (S : Finset (Fin 4)) :
        (∏ j∈S, (R i-R j)).natAbs = ∏ j∈S,(R i-R j).natAbs := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simp only [prod_insert hj,Int.natAbs_mul,ih]
    exact (hAbs _).trans (prod_congr rfl (fun j _=>natAbs_negative_offsets (a i) (a j)))
  rwa [he] at hCorr

end GoldbachBurgess
end

section
/-!
The divisor estimates are adapted from Eric Naslund, `GradedNear/BurgessReduction.lean`
from enaslund/linniks-constant-3.99 at revision ecdbe3e3e08ad499d2c749ff417cc461f57334c5.
-/

namespace GoldbachBurgessPrefix

noncomputable section

/-- The prime-power factor in the divisor bound. -/
private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr

end

end GoldbachBurgessPrefix
end

section
namespace GoldbachBurgess

open Finset GoldbachQuadraticCorrelation GoldbachBurgessPrefix
open scoped Classical

theorem pow_card_primeFactors_le_card_divisors {q : ℕ} (hq : q≠0) :
    2^q.primeFactors.card≤q.divisors.card := by
  rw [Nat.card_divisors hq,←Finset.prod_const]
  apply prod_le_prod
  intro p hp
  have hn := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hq (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Absorb the product of bounded local constants and the three divisor
charges into the usual arbitrary Burgess epsilon. -/
theorem fourthMoment_burgess_le_of_solitary_gcd (K : ℕ)
    (hCorr : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ a : Fin 4→ℕ, (∃ i,solitary a i) →
      ∃ i, solitary a i ∧ ‖completeBalancedCorrelation χ (fun j=>-((a j+1:ℕ):ℤ))‖ ≤
        (((2:ℝ)^K)^q.primeFactors.card*Real.sqrt q)*
          (q.gcd (∏ j∈(univ:Finset (Fin 4)).erase i,Nat.dist (a i) (a j)):ℝ))
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ B : ℕ,
      (∑ x : ZMod q,‖shortSum χ B x‖^4) ≤ C*(q:ℝ)^ε*
        ((q:ℝ)*(B:ℝ)^2+Real.sqrt q*(B:ℝ)^4) := by
  let m := K+3
  have hm : (0:ℝ) < m := by dsimp only [m]; positivity
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow (div_pos hε hm)
  let C := 3+32*D^m
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q hq χ hχ B
  let _ : NeZero q := hq
  let M := ((2:ℝ)^K)^q.primeFactors.card*Real.sqrt q
  let T : ℝ := q.divisors.card
  let e := (q:ℝ)^ε
  have hMain := fourthMoment_le_of_solitary_gcd χ B (M:=M) (by dsimp only [M]; positivity)
    (hCorr q χ hχ)
  have hR : (2:ℝ)^q.primeFactors.card≤T := by
    have h : ((2^q.primeFactors.card:ℕ):ℝ)≤(q.divisors.card:ℝ) :=
      Nat.cast_le.mpr (pow_card_primeFactors_le_card_divisors (NeZero.ne q))
    simpa only [T,Nat.cast_pow,Nat.cast_ofNat] using h
  have hK : ((2:ℝ)^K)^q.primeFactors.card≤T^K := by
    rw [←pow_mul,mul_comm K,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hR _
  have hKT : ((2:ℝ)^K)^q.primeFactors.card*T^3≤T^m := by
    dsimp only [m]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hK (by positivity)
  have hDτ : T^m≤D^m*e := by
    have h := pow_le_pow_left₀ (show 0≤T by exact Nat.cast_nonneg _) (hτ q (NeZero.ne q)) m
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0≤(q:ℝ))] at h
    rw [div_mul_cancel₀ _ hm.ne'] at h
    exact h
  have hBig : 1≤e := Real.one_le_rpow (by exact_mod_cast NeZero.pos q) hε.le
  have h₀ : 3≤C*e := by
    have hC : 3≤C := le_add_of_nonneg_right (by positivity)
    exact hC.trans (le_mul_of_one_le_right (by positivity) hBig)
  have h₁ : 32*(M*T^3)≤C*e*Real.sqrt q := by
    have hx := mul_le_mul_of_nonneg_right (hKT.trans hDτ) (Real.sqrt_nonneg q)
    have h := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤32)
    have hC : 32*D^m≤C := le_add_of_nonneg_left (by norm_num)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : 0≤e))
      (Real.sqrt_nonneg q)
    dsimp only [M]
    nlinarith only [h,he]
  refine hMain.trans ?_
  change 3*(q:ℝ)*(B:ℝ)^2+32*M*T^3*(B:ℝ)^4≤C*e*((q:ℝ)*(B:ℝ)^2+Real.sqrt q*(B:ℝ)^4)
  have ha := mul_le_mul_of_nonneg_right h₀ (show 0≤(q:ℝ)*(B:ℝ)^2 by positivity)
  have hb := mul_le_mul_of_nonneg_right h₁ (show 0≤(B:ℝ)^4 by positivity)
  nlinarith only [ha,hb]

end GoldbachBurgess
end

section
namespace GoldbachBurgess

open Finset GoldbachBurgessPrefix GoldbachBurgessPrimePower
open scoped Classical ArithmeticFunction.omega

private theorem rootDiffProduct_eq_natAbs (a : Fin 4 → ℤ) (i : Fin 4) :
    rootDiffProduct a i=((∏ j ∈ (univ : Finset (Fin 4)).erase i, (a i-a j))).natAbs := by
  have h (S : Finset (Fin 4)) : (∏ j ∈ S,(a i-a j).natAbs)=((∏ j ∈ S,(a i-a j))).natAbs := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simp only [prod_insert hj,Int.natAbs_mul,ih]
  exact h _

theorem norm_completeBalancedCorrelation_of_isolated {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (a : Fin 4 → ℤ)
    (ha : ∃ i, isolated a i) :
    ∃ i, isolated a i ∧ ‖completeBalancedCorrelation χ a‖≤
      (8:ℝ)^(ω q)*Real.sqrt q*(q.gcd (rootDiffProduct a i)) := by
  apply norm_completeBalancedCorrelation_of_isolated_of_local χ hχ a ha
  · intro p k hp hk _ ξ hξ c hD
    letI : Fact p.Prime := ⟨hp⟩
    simpa only [Nat.cast_pow,discriminantProduct] using
      norm_balanced_prime_power_sqrt_gcd hk ξ hξ c hD
  · intro p k hp hk _ ξ hξ c hc
    letI : Fact p.Prime := ⟨hp⟩
    simpa only [Nat.cast_pow,leftoverDifference] using
      norm_balanced_prime_power_shared hk ξ hξ c hc

/-- The fourth moment of arbitrary primitive Dirichlet character short sums
with Burgess's square-root off-diagonal dependence. -/
theorem primitive_fourth_moment_burgess {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ B : ℕ,
      (∑ x : ZMod q,‖shortSum χ B x‖^4) ≤ C*(q:ℝ)^ε*
        ((q:ℝ)*(B:ℝ)^2+Real.sqrt q*(B:ℝ)^4) := by
  refine fourthMoment_burgess_le_of_solitary_gcd 3 ?_ hε
  intro q _ χ hχ
  apply of_integer_solitary_gcd χ
  intro a ha
  obtain ⟨i,hi,hn⟩ := norm_completeBalancedCorrelation_of_isolated χ hχ a ha
  exact ⟨i,hi,by simpa only [rootDiffProduct_eq_natAbs,ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    show (2:ℝ)^3=8 by norm_num] using hn⟩

end GoldbachBurgess
end

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

theorem primitive_fourth_moment_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ B : ℕ,
        (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ 4) ≤
          K * (q : ℝ) ^ δ * ((q : ℝ) * (B : ℝ) ^ 2 + (B : ℝ) ^ 4 * Real.sqrt q) := by
  obtain ⟨K, hK, h⟩ := GoldbachBurgess.primitive_fourth_moment_burgess hδ
  refine ⟨K, hK, fun q _ χ hχ B => ?_⟩
  have heq (x : ZMod q) :
      GoldbachBurgessPrefix.shortSum χ B x = ∑ b ∈ Icc 1 B, χ (x + (b : ZMod q)) := by
    unfold GoldbachBurgessPrefix.shortSum
    refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [mem_range] at hb
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro b hb
      have hb' := mem_Icc.mp hb
      exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
    · intro b _
      rfl
  simpa only [heq, mul_comm (Real.sqrt (q : ℝ))] using h q χ hχ B

/-- Burgess with moment parameter two at every modulus. -/
theorem burgess_r_two {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H → χ 1 = 1 → (∀ n, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n, χ (m * n) = χ m * χ n) → (∀ n, χ (n + q) = χ n) →
      (∃ n, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Icc (N + 1) (N + H), χ n‖ ≤
        C * (H : ℝ) ^ (1 - 1 / (2 : ℝ)) * (q : ℝ) ^ (((2 : ℝ) + 1) / (4 * (2 : ℝ) ^ 2) + ε) := by
  obtain ⟨C, hC, hbound⟩ := burgess_of_full_moment (r := 2) (by decide) (fun _ => True)
    (fun _ _ => trivial)
    (fun _ hδ => by
      obtain ⟨K, hK, h⟩ := primitive_fourth_moment_Icc hδ
      exact ⟨K, hK, fun q _ χ _ hprim _ _ B _ => h q χ hprim B⟩) hε
  exact ⟨C, hC, fun q N H χ hq hH => hbound q N H χ hq hH trivial⟩

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset

private theorem cube_finEquiv_apply (p : ℕ) [NeZero p] (i : Fin p) :
    ZMod.finEquiv p i = (i.val : ZMod p) := by
  apply ZMod.val_injective p
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => rfl

theorem cube_fin_sum (p : ℕ) [NeZero p] {M : Type*} [AddCommMonoid M]
    (F : ZMod p → M) : (∑ i : Fin p, F (i.val : ZMod p)) = ∑ j : ZMod p, F j := by
  have h := Equiv.sum_comp (ZMod.finEquiv p).toEquiv F
  change (∑ i : Fin p, F (ZMod.finEquiv p i)) = _ at h
  simpa only [cube_finEquiv_apply] using h

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

private theorem petrow_eval_cubic_taylor {R : Type*} [CommRing R]
    (P : R[X]) (hP : P.natDegree ≤ 3) (x y : R) :
    P.eval (x + y) = P.eval x + (P.taylor x).coeff 1 * y +
      (P.taylor x).coeff 2 * y ^ 2 + (P.taylor x).coeff 3 * y ^ 3 := by
  rw [add_comm x y, ← taylor_eval]
  rw [(P.taylor x).eval_eq_sum_range' (n := 4) (by rw [natDegree_taylor]; omega) y]
  simp [sum_range_succ, taylor_coeff_zero, add_assoc]

private theorem petrow_cubic_taylor_top {R : Type*} [CommRing R]
    (P : R[X]) (hP : P.natDegree ≤ 3) (x : R) :
    (P.taylor x).coeff 3 = P.coeff 3 := by
  rcases hP.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), coeff_eq_zero_of_natDegree_lt h]
  · rw [← h, coeff_taylor_natDegree, leadingCoeff]

private theorem petrow_cubic_hasse_derivative {R : Type*} [CommRing R]
    (P : R[X]) (x : R) :
    2 * (P.taylor x).coeff 2 = P.derivative.derivative.eval x ∧
    6 * (P.taylor x).coeff 3 = P.derivative.derivative.derivative.eval x := by
  constructor
  · have h := congrArg (eval x) (congrFun (factorial_smul_hasseDeriv (R := R) (k := 2)) P)
    simpa [taylor_coeff, Function.iterate_succ_apply, Nat.factorial, two_nsmul, two_mul] using h
  · have h := congrArg (eval x) (congrFun (factorial_smul_hasseDeriv (R := R) (k := 3)) P)
    simpa [taylor_coeff, Function.iterate_succ_apply, Nat.factorial, nsmul_eq_mul] using h

private theorem petrow_rational_cubic_content_block {q : ℕ}
    (χ : DirichletCharacter ℂ q) (g h : (ZMod q)[X]) (c x : ZMod q)
    (hg : g.natDegree ≤ 3) (hh : h.natDegree ≤ 2) (hg₃ : g.coeff 3 = 1)
    (hu : IsUnit (g.eval x)) (hv : IsUnit ((g + C c * h).eval x)) :
    let W := criticalWronskian h g
    let f := g + C c * h
    ∃ A B D : ZMod q,
      A * (f.eval x * g.eval x) = W.eval x ∧
      B * (f.eval x * g.eval x) =
        (h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2 -
          g.derivative.eval x * f.eval x * A ∧
      D * g.eval x =
        -(h.eval x * (f.eval x)⁻¹) - (g.taylor x).coeff 2 * A - g.derivative.eval x * B ∧
      ∀ y : ZMod q, IsUnit (g.eval (x + y)) → c * y ^ 4 = 0 →
        rationalValue χ f g (x + y) =
          χ (1 + c * y * A + c * y ^ 2 * B + c * y ^ 3 * D) * rationalValue χ f g x := by
  intro W f
  let G := g.eval x
  let F := f.eval x
  let G₁ := g.derivative.eval x
  let G₂ := (g.taylor x).coeff 2
  let H := h.eval x
  let H₁ := h.derivative.eval x
  let H₂ := (h.taylor x).coeff 2
  let A := (H₁ * G - H * G₁) * F⁻¹ * G⁻¹
  let B := ((H₂ * G - H * G₂) * F⁻¹ - G₁ * A) * G⁻¹
  let D := (-H * F⁻¹ - G₂ * A - G₁ * B) * G⁻¹
  have hG : G * G⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have hF : F * F⁻¹ = 1 := ZMod.mul_inv_of_unit _ hv
  have hFG : F = G + c * H := by simp [F, f, G, H]
  have hA : A * (F * G) = H₁ * G - H * G₁ := by
    dsimp only [A]
    calc
      _ = (H₁ * G - H * G₁) * (F * F⁻¹) * (G * G⁻¹) := by ring
      _ = _ := by rw [hF, hG, mul_one, mul_one]
  have hB : B * (F * G) = H₂ * G - H * G₂ - G₁ * F * A := by
    dsimp only [B]
    calc
      _ = ((H₂ * G - H * G₂) * (F * F⁻¹) - G₁ * F * A) * (G * G⁻¹) := by ring
      _ = _ := by rw [hF, hG, mul_one, mul_one]
  have hD : D * G = -(H * F⁻¹) - G₂ * A - G₁ * B := by
    dsimp only [D]
    rw [mul_assoc, mul_comm G⁻¹ G, hG, mul_one]
    ring
  have hD' : D * (F * G) = -H - G₂ * F * A - G₁ * F * B := by
    calc
      _ = F * (D * G) := by ring
      _ = _ := by rw [hD]; linear_combination -H * hF
  refine ⟨A, B, D, ?_, hB, hD, ?_⟩
  · simpa [W, criticalWronskian, G, G₁, H, H₁, mul_comm] using hA
  · intro y hyUnit hy
    have Taylor₁ (P : (ZMod q)[X]) : (P.taylor x).coeff 1 = P.derivative.eval x := by
      rw [taylor_coeff, hasseDeriv_one]
    have eg : g.eval (x + y) = G + G₁ * y + G₂ * y ^ 2 + y ^ 3 := by
      rw [petrow_eval_cubic_taylor g hg, Taylor₁, petrow_cubic_taylor_top g hg, hg₃, one_mul]
    have eh : h.eval (x + y) = H + H₁ * y + H₂ * y ^ 2 := by
      rw [petrow_eval_cubic_taylor h (hh.trans (by decide)), Taylor₁,
        petrow_cubic_taylor_top h (hh.trans (by decide)),
        coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide)), zero_mul, add_zero]
    have ef : f.eval (x + y) = (g.eval (x + y)) + c * (h.eval (x + y)) := by simp [f]
    let phase := 1 + c * y * A + c * y ^ 2 * B + c * y ^ 3 * D
    have hPhase : f.eval (x + y) * G = phase * (F * g.eval (x + y)) := by
      rw [ef, eg, eh]
      dsimp only [phase]
      linear_combination
        (G + G₁ * y + G₂ * y ^ 2 + y ^ 3) * (-hFG) -
        c * y * hA - c * y ^ 2 * hB - c * y ^ 3 * hD' -
        F * (A + B * G₂ + D * G₁ + (B + D * G₂) * y + D * y ^ 2) * hy
    have hchar := congrArg χ hPhase
    simp only [map_mul] at hchar
    change χ (f.eval (x + y)) * (χ⁻¹) (g.eval (x + y)) =
      χ phase * (χ F * (χ⁻¹) G)
    simp only [MulChar.inv_apply_eq_inv']
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← mul_div_assoc]
    exact (div_eq_div_iff (MulChar.apply_ne_zero_iff.mpr hyUnit)
      (MulChar.apply_ne_zero_iff.mpr hu)).mpr (by simpa only [mul_assoc] using hchar)

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial

theorem petrow_normalized_cubic_content {p k : ℕ} (hp : p.Prime) (f g : ℤ[X])
    (hf : f.Monic) (hg : g.Monic) (hf3 : f.natDegree = 3) (hg3 : g.natDegree = 3) :
    ∃ μ ≤ k, ∃ h : ℤ[X], h.natDegree ≤ 2 ∧
      f - g = C ((p : ℤ) ^ μ) * h ∧
      criticalWronskian f g = C ((p : ℤ) ^ μ) * criticalWronskian h g ∧
      (criticalWronskian h g).natDegree ≤ 4 ∧
      (μ < k → h.map (Int.castRingHom (ZMod p)) ≠ 0) := by
  classical
  let P := f - g
  let E : ℕ → Prop := fun c => c = k ∨ ¬ C ((p : ℤ) ^ (c + 1)) ∣ P
  have he : ∃ c, E c := ⟨k, Or.inl rfl⟩
  let μ := Nat.find he
  have hμ : μ ≤ k := Nat.find_min' he (Or.inl rfl)
  have hgood : C ((p : ℤ) ^ μ) ∣ P := by
    by_cases hzero : μ = 0
    · simp [hzero]
    · have hlt : μ - 1 < μ := by omega
      have hb := not_or.mp (Nat.find_min he hlt)
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ μ)] using not_not.mp hb.2
  obtain ⟨h, hh⟩ := hgood
  have hPdeg : P.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases hi3 : i = 3
    · subst i
      change f.coeff 3 - g.coeff 3 = 0
      rw [show f.coeff 3 = 1 by rw [← hf3]; exact hf,
        show g.coeff 3 = 1 by rw [← hg3]; exact hg, sub_self]
    · rw [show P.coeff i = f.coeff i - g.coeff i by simp [P],
        coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i), sub_zero]
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hhDeg : h.natDegree ≤ 2 := by
    rw [hh, natDegree_C_mul (pow_ne_zero _ h0)] at hPdeg
    exact hPdeg
  refine ⟨μ, hμ, h, hhDeg, hh, ?_, ?_, ?_⟩
  · have hfg : f = g + C ((p : ℤ) ^ μ) * h := by
      exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
    conv_lhs => rw [hfg]
    simp only [criticalWronskian, derivative_add, derivative_C_mul]
    ring
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have hd := natDegree_derivative_le h
      omega
    · apply natDegree_mul_le.trans
      have hd := natDegree_derivative_le g
      omega
  · intro hlt hm
    have hd : C (p : ℤ) ∣ h := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using
        congrArg (fun q : (ZMod p)[X] => q.coeff i) hm
    obtain ⟨T, hT⟩ := hd
    apply (Nat.find_spec he).resolve_left hlt.ne
    refine ⟨T, ?_⟩
    change P = C ((p : ℤ) ^ (μ + 1)) * T
    calc
      P = C ((p : ℤ) ^ μ) * h := hh
      _ = _ := by rw [hT, ← mul_assoc, ← C_mul, ← pow_succ]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial

theorem petrow_wronskian_first_identity {R : Type*} [CommRing R]
    (h g : R[X]) (x : R) :
    (criticalWronskian h g).derivative.eval x =
      2 * ((h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2) := by
  have h₂ := (petrow_cubic_hasse_derivative h x).1
  have g₂ := (petrow_cubic_hasse_derivative g x).1
  simp only [criticalWronskian, derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul,
    ← h₂, ← g₂]
  ring

private theorem petrow_wronskian_second_identity {R : Type*} [CommRing R]
    (h g : R[X]) (x : R) (hh : h.natDegree ≤ 2) (hg : g.natDegree ≤ 3) (hg₃ : g.coeff 3 = 1) :
    g.eval x * (criticalWronskian h g).derivative.derivative.eval x =
      g.derivative.eval x * (criticalWronskian h g).derivative.eval x -
        2 * (g.taylor x).coeff 2 * (criticalWronskian h g).eval x -
        6 * g.eval x * h.eval x := by
  have h₂ := (petrow_cubic_hasse_derivative h x).1
  have g₂ := (petrow_cubic_hasse_derivative g x).1
  have h₃ := (petrow_cubic_hasse_derivative h x).2
  have g₃ := (petrow_cubic_hasse_derivative g x).2
  rw [petrow_cubic_taylor_top h (hh.trans (by decide)),
    coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide)), mul_zero] at h₃
  rw [petrow_cubic_taylor_top g hg, hg₃, mul_one] at g₃
  simp only [criticalWronskian, derivative_sub, derivative_add, derivative_mul, eval_sub, eval_add, eval_mul,
    ← h₂, ← g₂, ← h₃, ← g₃]
  ring

theorem petrow_intCast_primePower_unit {p : ℕ} (hp : p.Prime)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (j : ℕ) : IsUnit (a : ZMod (p ^ j)) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => ha (Int.natCast_dvd.mpr h))).pow_left j

private theorem petrow_unit_wronskian_jets {R : Type*} [CommRing R] [IsDomain R]
    (h g : R[X]) (x : R) (hh : h.natDegree ≤ 2) (hh₀ : h ≠ 0) (hg₀ : g.eval x ≠ 0)
    (hW : (criticalWronskian h g).eval x = 0)
    (hD : (h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2 = 0) :
    h.eval x ≠ 0 := by
  intro hx
  apply hh₀
  rw [← taylor_eq_zero x h]
  ext n
  simp only [coeff_zero]
  have h₁ : h.derivative.eval x = 0 := by
    rw [criticalWronskian, eval_sub, eval_mul, eval_mul, hx, mul_zero, sub_zero] at hW
    exact (mul_eq_zero.mp hW).resolve_right hg₀
  have h₂ : (h.taylor x).coeff 2 = 0 := by
    rw [hx, zero_mul, sub_zero] at hD
    exact (mul_eq_zero.mp hD).resolve_right hg₀
  rcases n with _ | n
  · simpa using hx
  rcases n with _ | n
  · simpa using h₁
  rcases n with _ | n
  · exact h₂
  · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)

theorem petrow_wronskian_second_precision {p e : ℕ} [Fact p.Prime]
    (h g : ℤ[X]) (x : ℤ) (hh : h.natDegree ≤ 2) (hg : g.natDegree ≤ 3) (hg₃ : g.coeff 3 = 1)
    (hh₀ : h.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hg₀ : ¬ (p : ℤ) ∣ g.eval x) (he : 0 < e) (hTwo : ¬ (p : ℤ) ^ e ∣ (2 : ℤ))
    (hW : (p : ℤ) ^ e ∣ (criticalWronskian h g).eval x)
    (hW' : (p : ℤ) ^ e ∣ (criticalWronskian h g).derivative.eval x) :
    ¬ (p : ℤ) ∣ h.eval x ∧
      ∀ j ≤ e, (p : ℤ) ^ j ∣ (criticalWronskian h g).derivative.derivative.eval x ↔
        (p : ℤ) ^ j ∣ (6 : ℤ) := by
  have hp : p.Prime := Fact.out
  let E := Int.castRingHom (ZMod p)
  let D := (h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2
  have hd : (p : ℤ) ∣ D := by
    by_contra hnd
    have hunit := petrow_intCast_primePower_unit hp hnd e
    rw [petrow_wronskian_first_identity h g x] at hW'
    have hh : ((2 : ℤ) : ZMod (p ^ e)) * (D : ZMod (p ^ e)) = 0 := by
      rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
      exact hW'
    apply hTwo
    have hz := hunit.mul_left_cancel (show (D : ZMod (p ^ e)) * ((2 : ℤ) : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) * 0 by rw [mul_comm, hh, mul_zero])
    rw [← Nat.cast_pow]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hwu : (criticalWronskian (h.map E) (g.map E)).eval (E x) = 0 := by
    rw [criticalWronskian, derivative_map, derivative_map, ← Polynomial.map_mul,
      ← Polynomial.map_mul, ← Polynomial.map_sub, eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_pow_self _ he.ne').trans hW)
  have hdu : ((h.map E).taylor (E x)).coeff 2 * (g.map E).eval (E x) -
      (h.map E).eval (E x) * ((g.map E).taylor (E x)).coeff 2 = 0 := by
    rw [← map_taylor, ← map_taylor, eval_map_apply, eval_map_apply, coeff_map, coeff_map,
      ← map_mul, ← map_mul, ← map_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have hgu : (g.map E).eval (E x) ≠ 0 := by
    rw [eval_map_apply]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg₀
  have hhu := petrow_unit_wronskian_jets (h.map E) (g.map E) (E x)
    (natDegree_map_le.trans hh) hh₀ hgu hwu hdu
  rw [eval_map_apply] at hhu
  have hH : ¬ (p : ℤ) ∣ h.eval x := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hhu
  refine ⟨hH, ?_⟩
  intro j hj
  let E' := Int.castRingHom (ZMod (p ^ j))
  have h₁ : E' ((criticalWronskian h g).eval x) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [Nat.cast_pow]; exact (pow_dvd_pow _ hj).trans hW)
  have h₂ : E' ((criticalWronskian h g).derivative.eval x) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [Nat.cast_pow]; exact (pow_dvd_pow _ hj).trans hW')
  have hid := congrArg E' (petrow_wronskian_second_identity h g x hh hg hg₃)
  simp only [map_mul, map_sub, h₁, h₂, mul_zero, sub_zero, zero_sub] at hid
  have hEg : IsUnit (E' (g.eval x)) := petrow_intCast_primePower_unit hp hg₀ j
  have hEh : IsUnit (E' (h.eval x)) := petrow_intCast_primePower_unit hp hH j
  have heq : E' ((criticalWronskian h g).derivative.derivative.eval x) = -(E' 6 * E' (h.eval x)) := by
    apply hEg.mul_left_cancel
    rw [hid]
    ring
  simp only [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change E' ((criticalWronskian h g).derivative.derivative.eval x) = 0 ↔ E' 6 = 0
  rw [heq, neg_eq_zero]
  constructor
  · intro hz
    exact hEh.mul_right_cancel (by rw [hz, zero_mul])
  · intro hz
    simp [hz]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

theorem petrow_pow_dvd_val_iff {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) (z : ZMod (p ^ k)) :
    p ^ d ∣ z.val ↔ ∃ u : ZMod (p ^ k), z = ((p ^ d : ℕ) : ZMod (p ^ k)) * u := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [← Nat.cast_mul, ← hu, ZMod.natCast_zmod_val]
  · rintro ⟨u, rfl⟩
    let D := Nat.pow_dvd_pow p hd
    let E := ZMod.castHom D (ZMod (p ^ d))
    apply (zmod_castHom_eq_zero_iff_dvd_val D _).mp
    change E _ = 0
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem petrow_pow_mul_eq_zero_iff {p k j : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hj : j ≤ k) (z : ZMod (p ^ k)) :
    ((p ^ j : ℕ) : ZMod (p ^ k)) * z = 0 ↔ p ^ (k - j) ∣ z.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have he : p ^ k = p ^ j * p ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  exact (Iff.of_eq (congrArg (fun m : ℕ => m ∣ p ^ j * z.val) he)).trans
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _))

private theorem petrow_eval_isUnit_shift {p k j : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k) (hj : 0 < j) (F : (ZMod (p ^ k))[X]) (x y : ZMod (p ^ k)) :
    IsUnit (F.eval (x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y)) ↔ IsUnit (F.eval x) := by
  let E := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hUnit (z : ZMod (p ^ k)) : IsUnit z ↔ E z ≠ 0 := by
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk,
      map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  have hE : E (x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y) = E x := by
    rw [map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p hj.ne'),
      zero_mul, add_zero]
  rw [hUnit, hUnit, ← eval_map_apply, hE, eval_map_apply]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

private theorem petrow_pow_mul_pow_dvd_val_iff {p k j d : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hj : j ≤ d) (hd : d ≤ k) (z : ZMod (p ^ k)) :
    p ^ d ∣ (((p ^ j : ℕ) : ZMod (p ^ k)) * z).val ↔ p ^ (d - j) ∣ z.val := by
  let D := Nat.pow_dvd_pow p hd
  let E := ZMod.castHom D (ZMod (p ^ d))
  let _ : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← zmod_castHom_eq_zero_iff_dvd_val D]
  change E (_ * z) = 0 ↔ _
  rw [map_mul, map_natCast, petrow_pow_mul_eq_zero_iff hp hj,
    ← zmod_castHom_eq_zero_iff_dvd_val (Nat.pow_dvd_pow p (Nat.sub_le d j)) (E z)]
  let F := ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le d j)) (ZMod (p ^ (d - j)))
  let D' := Nat.pow_dvd_pow p ((Nat.sub_le d j).trans hd)
  change F (E z) = 0 ↔ _
  rw [← RingHom.comp_apply, show F.comp E = ZMod.castHom D' (ZMod (p ^ (d - j))) from Subsingleton.elim _ _,
    zmod_castHom_eq_zero_iff_dvd_val D']

private theorem petrow_pow_dvd_val_mul_right {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) {z u : ZMod (p ^ k)} (hz : p ^ d ∣ z.val) : p ^ d ∣ (z * u).val := by
  obtain ⟨t, ht⟩ := (petrow_pow_dvd_val_iff hd z).mp hz
  exact (petrow_pow_dvd_val_iff hd _).mpr ⟨t * u, by rw [ht, mul_assoc]⟩

theorem petrow_pow_dvd_val_mul_unit {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) (z u : ZMod (p ^ k)) (hu : IsUnit u) : p ^ d ∣ (z * u).val ↔ p ^ d ∣ z.val := by
  refine ⟨fun h => ?_, petrow_pow_dvd_val_mul_right hd⟩
  simpa only [mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one] using
    petrow_pow_dvd_val_mul_right hd (u := u⁻¹) h

private theorem petrow_pow_dvd_val_sub {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) {x y : ZMod (p ^ k)} (hx : p ^ d ∣ x.val) (hy : p ^ d ∣ y.val) :
    p ^ d ∣ (x - y).val := by
  let D := Nat.pow_dvd_pow p hd
  let E := ZMod.castHom D (ZMod (p ^ d))
  rw [← zmod_castHom_eq_zero_iff_dvd_val D] at hx hy ⊢
  change E x = 0 at hx
  change E y = 0 at hy
  change E (x - y) = 0
  rw [map_sub, hx, hy, sub_zero]

private theorem petrow_pow_dvd_val_intCast {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) (z : ℤ) :
    p ^ d ∣ (z : ZMod (p ^ k)).val ↔ (p : ℤ) ^ d ∣ z := by
  let D := Nat.pow_dvd_pow p hd
  let E := ZMod.castHom D (ZMod (p ^ d))
  rw [← zmod_castHom_eq_zero_iff_dvd_val D]
  change E (z : ZMod (p ^ k)) = 0 ↔ _
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

private theorem petrow_two_unit_of_prime_ne_two {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod (p ^ k)) := by
  have h : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    exact ((Nat.dvd_prime Nat.prime_two).mp hd').elim hp.ne_one hp2
  simpa only [Int.cast_ofNat] using petrow_intCast_primePower_unit hp h k

theorem petrow_pow_dvd_val_two_mul_iff {p k d : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hd : d ≤ k) (z : ZMod (p ^ k)) :
    p ^ d ∣ (2 * z).val ↔ p ^ (d - if p = 2 then 1 else 0) ∣ z.val := by
  by_cases hp2 : p = 2
  · subst p
    rcases d with _ | d
    · simp
    · rw [ite_eq_left rfl]
      change (2 : ℕ) ^ (d + 1) ∣ ((((2 : ℕ) ^ 1 : ℕ) : ZMod (2 ^ k)) * z).val ↔
        (2 : ℕ) ^ (d + 1 - 1) ∣ z.val
      exact petrow_pow_mul_pow_dvd_val_iff hp (by omega) hd z
  · rw [ite_eq_right hp2, Nat.sub_zero, mul_comm 2 z]
    exact petrow_pow_dvd_val_mul_unit hd z 2 (petrow_two_unit_of_prime_ne_two hp hp2)

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial
open scoped Classical

theorem petrow_pow_scale_dvd_val_iff {p k j d : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hd : d ≤ k) (z : ZMod (p ^ k)) :
    p ^ d ∣ (((p ^ j : ℕ) : ZMod (p ^ k)) * z).val ↔ p ^ (d - j) ∣ z.val := by
  by_cases hj : j ≤ d
  · exact petrow_pow_mul_pow_dvd_val_iff hp hj hd z
  · have hj' : d ≤ j := by omega
    simp only [Nat.sub_eq_zero_of_le hj', pow_zero, one_dvd, iff_true]
    apply (petrow_pow_dvd_val_iff hd _).mpr
    refine ⟨((p ^ (j - d) : ℕ) : ZMod (p ^ k)) * z, ?_⟩
    rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hj']

theorem petrow_int_phase_value {p k d : ℕ} [NeZero (p ^ k)]
    (hd : d ≤ k) (P : ℤ[X]) (x : ℤ) :
    p ^ d ∣ ((P.map (Int.castRingHom (ZMod (p ^ k)))).eval (x : ZMod (p ^ k))).val ↔
      (p : ℤ) ^ d ∣ P.eval x := by
  rw [← show Int.castRingHom (ZMod (p ^ k)) x = (x : ZMod (p ^ k)) from rfl,
    eval_map_apply]
  exact petrow_pow_dvd_val_intCast hd _

theorem petrow_int_phase_eval {p k : ℕ} (P : ℤ[X]) (x : ℤ) :
    (P.map (Int.castRingHom (ZMod (p ^ k)))).eval (x : ZMod (p ^ k)) =
      ((P.eval x : ℤ) : ZMod (p ^ k)) :=
  eval_map_apply _ _

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial Finset

theorem petrow_content_block_zero_of_nonunit {p k j : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k) (hj : 0 < j) (χ : DirichletCharacter ℂ (p ^ k))
    (f g : (ZMod (p ^ k))[X]) (x : ZMod (p ^ k))
    (hx : ¬ (IsUnit (f.eval x) ∧ IsUnit (g.eval x))) :
    (∑ y : Fin (p ^ (k - j)), rationalValue χ f g
      (x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y.val)) = 0 := by
  have hz (y : Fin (p ^ (k - j))) :
      rationalValue χ f g (x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y.val) = 0 := by
    let z := x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y.val
    by_cases hf : IsUnit (f.eval z)
    · have hg : ¬ IsUnit (g.eval z) := fun hg =>
        hx ⟨(petrow_eval_isUnit_shift hp hk hj f x y.val).mp hf,
          (petrow_eval_isUnit_shift hp hk hj g x y.val).mp hg⟩
      change χ (f.eval z) * (χ⁻¹) (g.eval z) = 0
      rw [χ⁻¹.map_nonunit hg, mul_zero]
    · change χ (f.eval z) * (χ⁻¹) (g.eval z) = 0
      rw [χ.map_nonunit hf, zero_mul]
  simp_rw [hz, sum_const_zero]

theorem petrow_scaled_cubic_content_block {p k μ j : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k) (hj : 0 < j) (hkμ : k ≤ μ + 4 * j)
    (χ : DirichletCharacter ℂ (p ^ k)) (g h : (ZMod (p ^ k))[X]) (x : ZMod (p ^ k))
    (hg : g.natDegree ≤ 3) (hh : h.natDegree ≤ 2) (hg₃ : g.coeff 3 = 1)
    (hu : IsUnit (g.eval x)) (hv : IsUnit ((g + C ((p ^ μ : ℕ) : ZMod (p ^ k)) * h).eval x)) :
    let R := ZMod (p ^ k)
    let f : R[X] := g + C ((p ^ μ : ℕ) : R) * h
    let t : R := (p ^ j : ℕ)
    let FG := f.eval x * g.eval x
    let M := g.derivative.eval x * (g.eval x)⁻¹
    let W := criticalWronskian h g
    let U := (h.taylor x).coeff 2 * g.eval x - h.eval x * (g.taylor x).coeff 2
    ∃ A B D V : R,
      let L : R := ((p ^ (μ + j) : ℕ) : R) * A
      let Q : R := ((p ^ (μ + 2 * j) : ℕ) : R) * B
      let J : R := ((p ^ (μ + 3 * j) : ℕ) : R) * D
      A * FG = W.eval x ∧
      B * FG = U - g.derivative.eval x * f.eval x * A ∧
      L * FG = ((p ^ (μ + j) : ℕ) : R) * W.eval x ∧
      Q = V - t * L * M ∧
      V * FG = ((p ^ (μ + 2 * j) : ℕ) : R) * U ∧
      D * g.eval x =
        -(h.eval x * (f.eval x)⁻¹) - (g.taylor x).coeff 2 * A - g.derivative.eval x * B ∧
      (∑ y : Fin (p ^ (k - j)), rationalValue χ f g (x + t * y.val)) =
        (∑ y : Fin (p ^ (k - j)), χ (1 + L * y.val + Q * (y.val : R) ^ 2 +
          J * (y.val : R) ^ 3)) * rationalValue χ f g x := by
  intro R f t FG M W U
  let c : R := (p ^ μ : ℕ)
  have hFG : IsUnit FG := hv.mul hu
  obtain ⟨A, B, D, hA, hB, hD, hphase⟩ :=
    petrow_rational_cubic_content_block χ g h c x hg hh hg₃ hu hv
  change A * FG = W.eval x at hA
  change B * FG = U - g.derivative.eval x * f.eval x * A at hB
  let V := ((p ^ (μ + 2 * j) : ℕ) : R) * U * FG⁻¹
  have hV : V * FG = ((p ^ (μ + 2 * j) : ℕ) : R) * U := by
    dsimp only [V]
    rw [mul_assoc, ZMod.inv_mul_of_unit _ hFG, mul_one]
  have hscale (n : ℕ) : ((p ^ (μ + n * j) : ℕ) : R) = c * t ^ n := by
    dsimp only [c, t]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul, ← pow_add, Nat.mul_comm j n]
  refine ⟨A, B, D, V, hA, hB, ?_, ?_, hV, hD, ?_⟩
  · rw [mul_assoc, hA]
  · apply hFG.mul_right_cancel
    rw [sub_mul, hV, mul_assoc _ B FG, hB]
    have hM : M * FG = g.derivative.eval x * f.eval x := by
      have hG := ZMod.inv_mul_of_unit _ hu
      dsimp only [M, FG]
      linear_combination (g.derivative.eval x * f.eval x) * hG
    rw [mul_assoc _ M FG, hM]
    rw [hscale 2, show ((p ^ (μ + j) : ℕ) : R) = c * t by simpa only [one_mul, pow_one] using hscale 1]
    ring
  · rw [sum_mul]
    apply sum_congr rfl
    intro y _
    let z : R := (y.val : ℕ)
    have hy : IsUnit (g.eval (x + t * z)) := (petrow_eval_isUnit_shift hp hk hj _ x z).mpr hu
    have ht : c * (t * z) ^ 4 = 0 := by
      rw [mul_pow, ← mul_assoc, ← hscale 4]
      have he : ((p ^ (μ + 4 * j) : ℕ) : R) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hkμ)
      rw [he, zero_mul]
    rw [hphase (t * z) hy ht, hscale 2, hscale 3,
      show ((p ^ (μ + j) : ℕ) : R) = c * t by simpa only [one_mul, pow_one] using hscale 1]
    congr 2
    change 1 + c * (t * z) * A + c * (t * z) ^ 2 * B + c * (t * z) ^ 3 * D =
      1 + c * t * A * z + c * t ^ 2 * B * z ^ 2 + c * t ^ 3 * D * z ^ 3
    ring

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

theorem petrow_content_phase_top {p k n : ℕ} [Fact p.Prime] (hk : 0 < k)
    (χ : DirichletCharacter ℂ (p ^ (k + 1))) :
    let R := ZMod (p ^ (k + 1))
    let E := lastLayerReduction p k
    let ψ := lastLayerChar (Fact.out : p.Prime) hk χ
    let T : R := (p ^ k : ℕ)
    ∀ A B D : R,
      (∑ y : Fin (p ^ (n + 1)), χ (1 + T * (A * y.val + B * (y.val : R) ^ 2 + D * (y.val : R) ^ 3))) =
      ((p ^ n : ℕ) : ℂ) *
        ∑ z : ZMod p, ψ (E A * z + E B * z ^ 2 + E D * z ^ 3) := by
  intro R E ψ T A B D
  let hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let g (y : ℕ) := ψ (E A * y + E B * (y : ZMod p) ^ 2 + E D * (y : ZMod p) ^ 3)
  have hg (y : ℕ) : χ (1 + T * (A * y + B * (y : R) ^ 2 + D * (y : R) ^ 3)) = g y := by
    rw [← lastLayerChar_apply_reduction hp hk χ]
    simp only [g, E, ψ, map_add, map_mul, map_pow, map_natCast]
  simp_rw [hg]
  rw [sum_fin_digits_of_eq (pow_succ p n) g]
  have hconst (z : Fin p) (u : Fin (p ^ n)) : g (z.val + p * u.val) = g z.val := by
    have hz : ((z.val + p * u.val : ℕ) : ZMod p) = (z.val : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    simp only [g, hz]
  simp_rw [hconst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  exact congrArg (((p ^ n : ℕ) : ℂ) * ·)
    (cube_fin_sum p (fun z => ψ (E A * z + E B * z ^ 2 + E D * z ^ 3)))

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

private theorem petrow_cubic_phase_translate {R : Type*} [CommRing R] (A B C y t : R)
    (hB : B * t = 0) (hC : C * t = 0) (hA₂ : A * t * A = 0)
    (hAB : A * t * B = 0) (hAC : A * t * C = 0) :
    1 + A * (y + t) + B * (y + t) ^ 2 + C * (y + t) ^ 3 =
      (1 + A * t) * (1 + A * y + B * y ^ 2 + C * y ^ 3) := by
  linear_combination (2 * y + t) * hB + (3 * y ^ 2 + 3 * y * t + t ^ 2) * hC -
    y * hA₂ - y ^ 2 * hAB - y ^ 3 * hAC

private theorem petrow_dominant_linear_phase_eq_zero {p k j d : ℕ}
    (hp : p.Prime) (hj : 0 < j) (hjd : j ≤ d) (hdk : d < k) [NeZero (p ^ k)]
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (A B C : ZMod (p ^ k)) (hA : p ^ d ∣ A.val) (hA' : ¬ p ^ (d + 1) ∣ A.val)
    (hB : p ^ (d + 1) ∣ B.val) (hC : p ^ (d + 1) ∣ C.val) :
    (∑ y : Fin (p ^ (k - j)), χ (1 + A * y.val + B * (y.val : ZMod (p ^ k)) ^ 2 +
      C * (y.val : ZMod (p ^ k)) ^ 3)) = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a + 1 := ⟨k - 1, by omega⟩
  let R := ZMod (p ^ (a + 1))
  let M := p ^ (a + 1 - j)
  let _ : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
  let T : ℕ := p ^ (a - d)
  let P (z : R) : R := 1 + A * z + B * z ^ 2 + C * z ^ 3
  obtain ⟨U, hU⟩ := (petrow_pow_dvd_val_iff (show d ≤ a + 1 by omega) A).mp hA
  have hT : A * (T : R) = ((p ^ a : ℕ) : R) * U := by
    rw [hU, mul_right_comm, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (show d ≤ a by omega)]
  have hT' (u : R) (hu : p ^ (d + 1) ∣ u.val) : u * (T : R) = 0 := by
    rw [mul_comm]
    apply (petrow_pow_mul_eq_zero_iff hp (j := a - d) (by omega) u).mpr
    rwa [show a + 1 - (a - d) = d + 1 by omega]
  have hTmul (u : R) (hu : p ∣ u.val) : A * (T : R) * u = 0 := by
    rw [hT, mul_assoc]
    apply (petrow_pow_mul_eq_zero_iff hp (j := a) (by omega) (U * u)).mpr
    rw [show a + 1 - a = 1 by omega, pow_one]
    let E := ZMod.castHom (dvd_pow_self p (by omega : a + 1 ≠ 0)) (ZMod p)
    apply (zmod_castHom_eq_zero_iff_dvd_val _ _).mp
    change E (U * u) = 0
    rw [map_mul, (zmod_castHom_eq_zero_iff_dvd_val _ _).mpr hu, mul_zero]
  have hAu : p ∣ A.val := (dvd_pow_self p (by omega : d ≠ 0)).trans hA
  have hBu : p ∣ B.val := (dvd_pow_self p (Nat.succ_ne_zero d)).trans hB
  have hCu : p ∣ C.val := (dvd_pow_self p (Nat.succ_ne_zero d)).trans hC
  have hphase (z : R) : P (z + (T : R)) = (1 + A * (T : R)) * P z :=
    petrow_cubic_phase_translate _ _ _ _ _ (hT' _ hB) (hT' _ hC)
      (hTmul _ hAu) (hTmul _ hBu) (hTmul _ hCu)
  have hperiod (u : R) (hu : p ^ j ∣ u.val) : u * (M : R) = 0 := by
    rw [mul_comm]
    apply (petrow_pow_mul_eq_zero_iff hp (j := a + 1 - j) (by omega) u).mpr
    rwa [Nat.sub_sub_self (show j ≤ a + 1 by omega)]
  have hmod (n : ℕ) : P ((n % M : ℕ) : R) = P (n : R) := by
    have ha : A * (M : R) = 0 := hperiod A ((Nat.pow_dvd_pow p hjd).trans hA)
    have hb : B * (M : R) = 0 := hperiod B ((Nat.pow_dvd_pow p (by omega)).trans hB)
    have hc : C * (M : R) = 0 := hperiod C ((Nat.pow_dvd_pow p (by omega)).trans hC)
    conv_rhs => rw [← Nat.mod_add_div n M, Nat.cast_add, Nat.cast_mul]
    dsimp only [P]
    linear_combination -(n / M : ℕ) * ha -
      (n / M : ℕ) * (2 * (n % M : ℕ) + (M : ℕ) * (n / M : ℕ)) * hb -
      (n / M : ℕ) * (3 * (n % M : ℕ) ^ 2 + 3 * (n % M : ℕ) * (M : ℕ) * (n / M : ℕ) +
        (M : ℕ) ^ 2 * (n / M : ℕ) ^ 2) * hc
  let F (y : ZMod M) := χ (P (y.val : R))
  have hShift := Equiv.sum_comp (Equiv.addRight (T : ZMod M)) F
  change (∑ y : ZMod M, F (y + (T : ZMod M))) = ∑ y : ZMod M, F y at hShift
  have hF (y : ZMod M) : F (y + (T : ZMod M)) = χ (1 + A * (T : R)) * F y := by
    dsimp only [F]
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_add, ZMod.val_natCast, hmod, Nat.cast_add,
      hphase, map_mul]
    rw [ZMod.val_natCast_of_lt (ZMod.val_lt y)]
  simp_rw [hF, ← mul_sum] at hShift
  have hchar : χ (1 + A * (T : R)) ≠ 1 := by
    rw [hT]
    intro heq
    have hU' := (primitive_sqzero_phase_eq_one_iff (p := p) (a := a) (b := 1)
      hp (by decide) (by omega) χ hχ U).mp heq
    obtain ⟨V, hV⟩ := (petrow_pow_dvd_val_iff (p := p) (d := 1) (by omega) U).mp
      hU'
    apply hA'
    apply (petrow_pow_dvd_val_iff (show d + 1 ≤ a + 1 by omega) A).mpr
    refine ⟨V, ?_⟩
    rw [hU, hV, ← mul_assoc, ← Nat.cast_mul, ← pow_add]
  have hzero : (∑ y : ZMod M, F y) = 0 := by
    apply (mul_eq_zero.mp (show (χ (1 + A * (T : R)) - 1) * (∑ y : ZMod M, F y) = 0 by
      rw [sub_mul, one_mul, hShift, sub_self])).resolve_left (sub_ne_zero.mpr hchar)
  change (∑ y : Fin M, χ (P (y.val : R))) = 0
  have hcast (y : Fin M) : ((y.val : ℕ) : ZMod M).val = y.val := ZMod.val_natCast_of_lt y.isLt
  rw [← cube_fin_sum M F] at hzero
  simpa only [F, hcast] using hzero

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

theorem petrow_phase_eq_zero_of_lt_cutoff {p k j u : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hj : 0 < j) (hu : u ≤ k)
    (χ : DirichletCharacter ℂ (p ^ k)) (hχ : χ.IsPrimitive)
    (A B C V M : ZMod (p ^ k))
    (hA : p ^ j ∣ A.val) (hB : B = V - ((p ^ j : ℕ) : ZMod (p ^ k)) * A * M)
    (hV : p ^ u ∣ V.val) (hC : p ^ u ∣ C.val) (hL : ¬ p ^ u ∣ A.val) :
    (∑ y : Fin (p ^ (k - j)), χ (1 + A * y.val + B * (y.val : ZMod (p ^ k)) ^ 2 +
      C * (y.val : ZMod (p ^ k)) ^ 3)) = 0 := by
  have hju : j < u := lt_of_not_ge (fun h => hL ((Nat.pow_dvd_pow _ h).trans hA))
  let P (i : ℕ) := p ^ i ∣ A.val
  let e := Nat.findGreatest P u
  have he : j ≤ e := Nat.le_findGreatest hju.le hA
  have heu : e < u := by
    have hb := Nat.findGreatest_le (P := P) (n := u)
    by_contra! h
    have huv : e = u := le_antisymm hb h
    exact hL (Nat.findGreatest_of_ne_zero (P := P) huv (by omega : u ≠ 0))
  have hv : P e := Nat.findGreatest_of_ne_zero rfl (by omega)
  have hv' : ¬ P (e + 1) := Nat.findGreatest_is_greatest (by omega : e < e + 1) (by omega : e + 1 ≤ u)
  have hright : p ^ (e + 1) ∣ (((p ^ j : ℕ) : ZMod (p ^ k)) * A * M).val := by
    apply petrow_pow_dvd_val_mul_right (by omega)
    rw [petrow_pow_mul_pow_dvd_val_iff hp (by omega : j ≤ e + 1) (by omega : e + 1 ≤ k)]
    exact (Nat.pow_dvd_pow p (by omega : e + 1 - j ≤ e)).trans hv
  exact petrow_dominant_linear_phase_eq_zero hp hj he (by omega) χ hχ A B C hv hv'
    (hB ▸ petrow_pow_dvd_val_sub (by omega) ((Nat.pow_dvd_pow p (by omega : e + 1 ≤ u)).trans hV) hright)
    ((Nat.pow_dvd_pow p (by omega : e + 1 ≤ u)).trans hC)

end GoldbachBurgessPrimePower
