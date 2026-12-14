import Conjectures.Goldbach.Anon16Fermat5p11.Part020
import Mathlib.RingTheory.Valuation.ValuationSubring

section
namespace F511LocalVal
open Polynomial
variable {K : Type*} [Field K] (v : Valuation K Value)

def VInt (A : K[X]) : Prop := ∀ n, v (A.coeff n) ≤ 1

noncomputable def liftPoly (A : K[X]) (h : VInt v A) : (v.valuationSubring)[X] :=
  ∑ n ∈ A.support, monomial n ⟨A.coeff n, h n⟩

theorem map_liftPoly (A : K[X]) (h : VInt v A) :
    (liftPoly v A h).map (v.valuationSubring.toSubring.subtype) = A := by
  classical
  simp only [liftPoly, Polynomial.map_sum, map_monomial]
  exact sum_monomial_eq A

theorem vint_eval {A : K[X]} (hA : VInt v A) {x : K} (hx : v x ≤ 1) :
    v (A.eval x) ≤ 1 := by
  let z : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
  let q := (liftPoly v A hA).eval z
  have hvq := (v.mem_valuationSubring_iff (q : K)).mp q.property
  have hq : v.valuationSubring.toSubring.subtype q = A.eval x := by
    dsimp only [q]
    rw [← eval₂_at_apply, ← eval_map, map_liftPoly]
    rfl
  rw [← hq]
  exact hvq

theorem vint_quot {A C F : K[X]} (ha : A.Monic) (hA : VInt v A)
    (hF : VInt v F) (h : F = A*C) : VInt v C := by
  have hmon : (liftPoly v A hA).Monic := by
    have hne : liftPoly v A hA ≠ 0 := by
      intro h0
      have hm := map_liftPoly v A hA
      rw [h0, Polynomial.map_zero] at hm
      exact ha.ne_zero hm.symm
    let ι := v.valuationSubring.toSubring.subtype
    have hι : Function.Injective ι := Subtype.val_injective
    apply hι
    rw [map_one, ← leadingCoeff_map_of_leadingCoeff_ne_zero ι
      (fun h0 => (leadingCoeff_ne_zero.mpr hne) (hι (h0.trans (map_zero ι).symm)))]
    exact (congrArg Polynomial.leadingCoeff (map_liftPoly v A hA)).trans ha.leadingCoeff
  have hx : F /ₘ A = C := by rw [h, mul_divByMonic_cancel_left _ ha]
  have hy := map_divByMonic (v.valuationSubring.toSubring.subtype)
    (p := liftPoly v F hF) (q := liftPoly v A hA) hmon
  rw [map_liftPoly, map_liftPoly, hx] at hy
  intro n
  rw [← hy, coeff_map]
  apply (v.mem_valuationSubring_iff _).mp
  exact Subtype.prop ((liftPoly v F hF /ₘ liftPoly v A hA).coeff n)

end F511LocalVal

namespace F511LocalVal
open Polynomial
variable {K : Type*} [Field K] (v : Valuation K Value)


theorem vint_map (T : (v.valuationSubring)[X]) : VInt v (T.map (v.valuationSubring.toSubring.subtype)) := by
  intro n
  rw [coeff_map]
  exact (v.mem_valuationSubring_iff _).mp (T.coeff n).property

theorem vint_mul {A B : K[X]} (hA : VInt v A) (hB : VInt v B) : VInt v (A*B) := by
  simpa only [Polynomial.map_mul, map_liftPoly] using
    vint_map v (liftPoly v A hA * liftPoly v B hB)

theorem vint_sub {A B : K[X]} (hA : VInt v A) (hB : VInt v B) : VInt v (A-B) := by
  simpa only [Polynomial.map_sub, map_liftPoly] using
    vint_map v (liftPoly v A hA - liftPoly v B hB)

theorem vint_C {c : K} (hc : v c ≤ 1) : VInt v (Polynomial.C c) := by
  let z : (v.valuationSubring) := ⟨c, (v.mem_valuationSubring_iff c).mpr hc⟩
  have h := vint_map v (Polynomial.C z)
  rw [map_C] at h
  exact h

theorem vint_deriv {A : K[X]} (hA : VInt v A) : VInt v A.derivative := by
  simpa only [← Polynomial.derivative_map, map_liftPoly] using vint_map v ((liftPoly v A hA).derivative)

theorem vint_linear {b c : K} (hb : v b ≤ 1) (hc : v c ≤ 1) :
    VInt v (Polynomial.C b * X + Polynomial.C c) := by
  intro n
  rcases n with (_|_|n)
  · simpa using hc
  · simpa using hb
  · simp

/-- If a monic polynomial has two distinct integral reductions at which it vanishes,
the normalized linear square root in a Mumford pair is integral. -/
theorem integral_linear_two_roots {A F D : K[X]} {b c s t : K}
    (ha : A.Monic) (hA : VInt v A) (hF : VInt v F)
    (hs : v s ≤ 1) (ht : v t ≤ 1) (hst : v (s-t) = 1)
    (h₁ : v (A.eval s) < 1) (h₂ : v (A.eval t) < 1)
    (hfs : F.eval s = 0) (hft : F.eval t = 0)
    (heq : F = (Polynomial.C b * X + Polynomial.C c)^2 + A*D) :
    v b ≤ 1 ∧ v c ≤ 1 := by
  by_contra hn
  have hex : ∃ m : K, 1 < v m ∧ v b ≤ v m ∧ v c ≤ v m ∧ (m=b ∨ m=c) := by
    by_cases hbc : v b ≤ v c
    · refine ⟨c, ?_, hbc, le_rfl, Or.inr rfl⟩
      by_contra! hbad
      exact hn ⟨hbc.trans hbad,hbad⟩
    · have hcb := (lt_of_not_ge hbc).le
      refine ⟨b, ?_, le_rfl, hcb, Or.inl rfl⟩
      by_contra! hbad
      exact hn ⟨hbad,hcb.trans hbad⟩
  obtain ⟨m,hm,hb,hc,hmor⟩ := hex
  have hm0 : m ≠ 0 := by
    intro h
    rw [h,map_zero] at hm
    exact (not_lt_of_ge zero_le_one) hm
  have hvm : 0 < v m := zero_lt_one.trans hm
  have hm1 : v m⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hm.le
  have hb1 : v (b/m) ≤ 1 := by rw [map_div₀]; exact div_le_one₀ hvm |>.mpr hb
  have hc1 : v (c/m) ≤ 1 := by rw [map_div₀]; exact div_le_one₀ hvm |>.mpr hc
  let G := Polynomial.C (m⁻¹)^2*F
  let L := Polynomial.C (b/m)*X + Polynomial.C (c/m)
  let J := Polynomial.C (m⁻¹)^2*D
  have hGL : G-L^2 = A*J := by
    dsimp [G,L,J]
    conv_lhs => congr; congr; rfl; rw [heq]
    simp only [div_eq_mul_inv, map_mul]
    ring
  have hG : VInt v G := vint_mul v (by
    rw [pow_two]; exact vint_mul v (vint_C v hm1) (vint_C v hm1)) hF
  have hL := vint_linear v hb1 hc1
  have hJ : VInt v J := vint_quot v ha hA (vint_sub v hG (by rw [pow_two]; exact vint_mul v hL hL)) hGL
  have hint (x : K) (hx : v x ≤ 1) (ha' : v (A.eval x)<1) (hF' : F.eval x=0) :
      v (b/m*x+c/m)<1 := by
    have hv := congrArg (Polynomial.eval x) hGL
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, G, L, hF', mul_zero, zero_sub] at hv
    have hv' := congrArg v hv
    rw [v.map_neg, map_pow, map_mul] at hv'
    have hp := prod_lt_one ha' (vint_eval v hJ hx)
    rw [← hv'] at hp
    by_contra! he
    exact (not_le_of_gt hp) (by simpa using pow_le_pow_left₀ zero_le_one he 2)
  have hbs := hint s hs h₁ hfs
  have hbt := hint t ht h₂ hft
  have hlin := v.map_sub_lt hbs hbt
  rw [show b/m*s+c/m - (b/m*t+c/m) = b/m*(s-t) by ring, map_mul, hst, mul_one] at hlin
  have hcon : v (c/m) < 1 := by
    have hprod : v (b/m*s) < 1 := by rw [map_mul]; exact prod_lt_one hlin hs
    have hh := v.map_sub_lt hbs hprod
    convert hh using 2; ring
  rcases hmor with rfl | rfl
  · rw [div_self hm0, map_one] at hlin
    exact lt_irrefl _ hlin
  · rw [div_self hm0, map_one] at hcon
    exact lt_irrefl _ hcon

end F511LocalVal

end

section
namespace F511LocalVal
open Polynomial WithZero
variable {K : Type*} [Field K] (v : Valuation K Value)

theorem even_uniform (x : Fin 5 → ℤ) (c : ℤ)
    (he : ∀ i, x i = c) (hs : Even (∑ i, x i)) : ∀ i, Even (x i) := by
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  intro i
  rw [he]
  obtain ⟨k,hk⟩ := hs
  exact ⟨c/2, by omega⟩

theorem even_of_at_most_one (x : Fin 5 → ℤ) (c : ℤ) (hc : Even c)
    (he : ∀ i j, x i ≠ c → x j ≠ c → i = j)
    (hs : Even (∑ i, x i)) : ∀ i, Even (x i) := by
  by_cases h : ∃ i, x i ≠ c
  · obtain ⟨i,hi⟩ := h
    apply all_even_of_one_exception x i _ hs
    intro j hj
    by_cases hj' : x j = c
    · rwa [hj']
    · exact False.elim (hj (he j i hj' hi))
  · intro i
    have hi : x i = c := by by_contra hne; exact h ⟨i,hne⟩
    rwa [hi]

variable (β : Fin 5 → K) (hb : ∀ i, v (β i) ≤ 1)
variable (hs : ∀ i j, i ≠ j → v (β i - β j) = 1)

include hb hs

theorem linear_parity (a : K) (hn : Even (∑ i, (v (β i+a)).log)) :
    ∀ i, Even (v (β i+a)).log := by
  by_cases ha : v a ≤ 1
  · have hu i : v (β i + a) ≤ 1 := v.map_add_le (hb i) ha
    refine even_of_at_most_one _ 0 ⟨0, by simp⟩ (fun i j hi hj => ?_) hn
    by_contra hij
    have hi' : v (β i+a) < 1 := (hu i).lt_of_ne (by intro he; exact hi (by rw [he, ← exp_zero (M := ℤ), log_exp]))
    have hj' : v (β j+a) < 1 := (hu j).lt_of_ne (by intro he; exact hj (by rw [he, ← exp_zero (M := ℤ), log_exp]))
    have hsub := v.map_sub_lt hi' hj'
    rw [show β i+a - (β j+a) = β i-β j by ring, hs i j hij] at hsub
    exact (lt_irrefl _) hsub
  · exact even_uniform _ (v a).log
      (fun i => congrArg WithZero.log (v.map_add_eq_of_lt_right ((hb i).trans_lt (lt_of_not_ge ha)))) hn

theorem quadratic_parity
    {a b c d : K} {F D : K[X]}
    (hF : VInt v F) (hm : F.Monic) (hdeg : F.natDegree = 5)
    (hroot : ∀ i, F.eval (β i) = 0) (hder : ∀ i, v (F.derivative.eval (β i)) = 1)
    (hneq : ∀ i, (β i)^2 + a*β i+b ≠ 0)
    (hpoly : F = (Polynomial.C c * X+Polynomial.C d)^2 + (X^2+Polynomial.C a*X+Polynomial.C b)*D)
    (hn : Even (∑ i, (v ((β i)^2+a*β i+b)).log)) :
    ∀ i, Even (v ((β i)^2+a*β i+b)).log := by
  let A : K[X] := X^2+Polynomial.C a*X+Polynomial.C b
  let B : K[X] := Polynomial.C c * X+Polynomial.C d
  have hAev (x : K) : A.eval x = x^2+a*x+b := by simp [A]
  have hBev (x : K) : B.eval x = c*x+d := by simp [B]
  have hmon : A.Monic := by
    apply monic_of_degree_le 2
    · dsimp [A]
      refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by simp)))
      · exact (degree_add_le _ _).trans (max_le (by simp) ((degree_C_mul_X_le a).trans (by simp)))
    · simp [A, coeff_X_pow]
  have heval (x : K) : F.eval x = (B.eval x)^2 + (x^2+a*x+b)*D.eval x := by
    suffices F.eval x = (B.eval x)^2 + (A.eval x)*D.eval x by rwa [hAev] at this
    rw [show F = B^2 + A*D from hpoly]
    simp
  by_cases hsmall : v a ≤ 1 ∧ v b ≤ 1
  · have hA : VInt v A := by
      intro n
      rcases n with (_|_|_|n)
      · simpa [A] using hsmall.2
      · simpa [A] using hsmall.1
      · simp [A,coeff_X_pow]
      · simp [A,coeff_X_pow]
    by_cases htwo : ∃ i j, i ≠ j ∧ v (A.eval (β i)) < 1 ∧ v (A.eval (β j)) < 1
    · obtain ⟨i,j,hij,hi,hj⟩ := htwo
      have hBint : v c ≤ 1 ∧ v d ≤ 1 :=
        integral_linear_two_roots v hmon hA hF (hb i) (hb j) (hs i j hij) hi hj
          (hroot i) (hroot j) hpoly
      have hB := vint_linear v hBint.1 hBint.2
      have hFsub : VInt v (F-B^2) := vint_sub v hF (by rw [pow_two]; exact vint_mul v hB hB)
      have hD := vint_quot v hmon hA hFsub (show F-B^2=A*D by rw [show F = B^2+A*D from hpoly]; ring)
      intro k
      rw [← hAev]
      have hc0 : (B.eval (β k))^2 + (A.eval (β k))*D.eval (β k) = 0 := by
        rw [hAev, ← heval, hroot]
      have hd0 : F.derivative.eval (β k) = 2*B.eval (β k)*B.derivative.eval (β k) +
          A.derivative.eval (β k)*D.eval (β k)+ A.eval (β k)*D.derivative.eval (β k) := by
        rw [show F = B^2 + A*D from hpoly]
        simp [derivative_pow, derivative_mul]
        ring
      exact eval_even_good v (by rw [hAev]; exact hneq k) (vint_eval v hA (hb k)) (vint_eval v hD (hb k))
        (vint_eval v (vint_deriv v hA) (hb k)) (vint_eval v (vint_deriv v hB) (hb k))
        (vint_eval v (vint_deriv v hD) (hb k)) hc0 hd0 (hder k)
    · have hu i : v (A.eval (β i)) ≤ 1 := vint_eval v hA (hb i)
      refine even_of_at_most_one _ 0 ⟨0, by simp⟩ (fun i j hi hj => ?_) hn
      rw [← hAev] at hi hj
      by_contra hij
      exact htwo ⟨i,j,hij,(hu i).lt_of_ne (by intro he; exact hi (by rw [he,← exp_zero (M := ℤ),log_exp])),
        (hu j).lt_of_ne (by intro he; exact hj (by rw [he,← exp_zero (M := ℤ),log_exp]))⟩
  · by_cases hba : v b ≤ v a
    · have haa : 1 < v a := by by_contra! hh; exact hsmall ⟨hh,hba.trans hh⟩
      have heva : Even (v a).log := dominant_linear_even v haa hba F B D heval
        (fun x hx => by rw [monic_quintic_large v F hm hdeg (fun i _ => hF i) (by simpa [hx] using haa), hx])
      have hu i : v (A.eval (β i)) ≤ v a := by
        rw [hAev]
        apply v.map_add_le _ hba
        apply v.map_add_le
        · rw [map_pow]
          exact (by simpa using pow_le_pow_left₀ (zero_le) (hb i) 2 : v (β i)^2 ≤ 1) |>.trans haa.le
        · rw [map_mul]
          simpa using (show v a * v (β i) ≤ v a * 1 by gcongr; exact hb i)
      refine even_of_at_most_one _ (v a).log heva (fun i j hi hj => ?_) hn
      rw [← hAev] at hi hj
      by_contra hij
      have hHi : v (A.eval (β i)) < v a := (hu i).lt_of_ne (fun h => hi (congrArg WithZero.log h))
      have hHj : v (A.eval (β j)) < v a := (hu j).lt_of_ne (fun h => hj (congrArg WithZero.log h))
      have hh := v.map_sub_lt hHi hHj
      rw [hAev, hAev, show ((β i)^2+a*β i+b)-((β j)^2+a*β j+b) =
        (β i-β j)*(β i+β j+a) by ring, map_mul, hs i j hij,
        one_mul, v.map_add_eq_of_lt_right ((v.map_add_le (hb i) (hb j)).trans_lt haa)] at hh
      exact (lt_irrefl _) hh
    · have hab := lt_of_not_ge hba
      have hbb : 1 < v b := by by_contra! hh; exact hsmall ⟨hab.le.trans hh,hh⟩
      refine even_uniform _ (v b).log (fun i => congrArg WithZero.log (v.map_add_eq_of_lt_right ?_)) hn
      apply v.map_add_lt
      · rw [map_pow]
        exact (by simpa using pow_le_pow_left₀ (zero_le) (hb i) 2 : v (β i)^2 ≤ 1) |>.trans_lt hbb
      · rw [map_mul]
        exact (show v a * v (β i) ≤ v a from by
          simpa using (show v a * v (β i) ≤ v a * 1 by gcongr; exact hb i)).trans_lt hab

end F511LocalVal

end
