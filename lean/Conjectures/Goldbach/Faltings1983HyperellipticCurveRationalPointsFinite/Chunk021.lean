import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk020

-- FaltActualBadPrimeFormal
section
namespace DotFaltBadPrimeScale
open Polynomial DotFaltInfinityJet
variable {R : Type*} [CommRing R]
theorem scaled_implicit_formal (p u : R) (hu : IsUnit u)
    (G H : R[X]) (hG : G.coeff 0=0) :
    ∃ W : PowerSeries R, W.constantCoeff=0 ∧
      PowerSeries.C u*W + (G : PowerSeries R) +
        PowerSeries.C p*(W^2*Polynomial.aeval W H)=0 := by
  let P : R[X] := C u*X+C p*(X^2*H)
  let Q : PowerSeries R := (P : PowerSeries R)
  let B : PowerSeries R := -(G : PowerSeries R)
  have hp0 : P.coeff 0 = 0 := by
    simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_C_mul,Polynomial.coeff_X,
      Polynomial.coeff_X_pow_mul',if_neg (by decide : ¬ (0:ℕ)=1),
      if_neg (by decide : ¬ (2:ℕ)≤0),mul_zero,add_zero] <;> simp
  have hp1 : P.coeff 1 = u := by
    simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul_X,Polynomial.coeff_C_mul,Polynomial.coeff_X,
      Polynomial.coeff_X_pow_mul',if_pos rfl,if_neg (by decide : ¬ (2:ℕ)≤1),mul_zero,add_zero] <;> simp
  have hp : Q.constantCoeff=0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff]
    exact (Polynomial.coeff_coe P 0).trans hp0
  have hJ : IsUnit (Q.coeff 1) := by
    rw [show Q.coeff 1 = u from (Polynomial.coeff_coe P 1).trans hp1]
    exact hu
  have hb : B.constantCoeff=0 := by
    simp only [B,map_neg,←PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe,hG,neg_zero]
  obtain ⟨W,hW,hPQ⟩ := implicit_series hp hJ hb
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero hW
  have he := hPQ
  change PowerSeries.subst W (P : PowerSeries R)=-(G : PowerSeries R) at he
  rw [PowerSeries.subst_coe hS] at he
  have hconst (x : R) : (algebraMap R (PowerSeries R)) x=PowerSeries.C x := rfl
  simp only [P,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,hconst] at he
  refine ⟨W,hW,?_⟩
  linear_combination he
theorem scaled_implicit_scalar_unique [IsLocalRing R]
    (p u : R) (hp : p ∈ IsLocalRing.maximalIdeal R) (hu : IsUnit u)
    (H : R[X]) {b W₁ W₂ : R}
    (h₁ : u*W₁ + b + p*(W₁^2*H.eval W₁) = 0)
    (h₂ : u*W₂ + b + p*(W₂^2*H.eval W₂) = 0) :
    W₁=W₂ := by
  let H₀ := (X:R[X])^2*H
  obtain ⟨a,ha⟩ := Polynomial.sub_dvd_eval_sub W₁ W₂ H₀
  have hsec : W₁^2*H.eval W₁-W₂^2*H.eval W₂ = (W₁-W₂)*a := by
    simpa only [H₀,eval_mul,eval_pow,eval_X] using ha
  have hz : (u+p*a)*(W₁-W₂)=0 := by
    linear_combination h₁-h₂-p*hsec
  have hm : p*a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mul_mem_right a hp
  obtain ⟨e,he⟩ := hu
  have hp' : -(↑(e⁻¹):R)*(p*a) ∈ nonunits R :=
    (IsLocalRing.maximalIdeal R).mul_mem_left _ hm
  have hu' := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hp'
  have he' : (e:R)*(1 - (-(↑(e⁻¹):R)*(p*a))) = u+p*a := by
    calc
      _ = (e:R) + ((e:R)*(↑(e⁻¹):R))*(p*a) := by ring
      _ = _ := by rw [Units.mul_inv,one_mul,he]
  obtain ⟨v,hv⟩ := (he' ▸ e.isUnit.mul hu' : IsUnit (u+p*a))
  rw [←hv] at hz
  have hf := congrArg (fun z : R => (↑(v⁻¹):R)*z) hz
  rw [←mul_assoc,Units.inv_mul,one_mul,mul_zero] at hf
  exact sub_eq_zero.mp hf
end DotFaltBadPrimeScale
end

-- FaltBadPrimeFormalToRestricted
section
open Polynomial Filter
open scoped Padic Topology
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_formal_coeff_limit
    (Q : ℕ → ℤ_[p][X]) (B : PowerSeries ℤ_[p])
    (hB : ∀ n, (PowerSeries.C (p:ℤ_[p]))^n ∣ B-(Q n : PowerSeries ℤ_[p]))
    (k : ℕ) : Tendsto (fun n => (Q n).coeff k) atTop (𝓝 (B.coeff k)) := by
  have hn (n : ℕ) : ‖B.coeff k-(Q n).coeff k‖ ≤ ((p:ℝ)⁻¹)^n := by
    obtain ⟨V,hV⟩ := hB n
    have he := congrArg (fun S : PowerSeries ℤ_[p] => S.coeff k) hV
    simp only [map_sub,Polynomial.coeff_coe,←map_pow,PowerSeries.coeff_C_mul] at he
    rw [he,norm_mul,norm_pow,PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hρ : Tendsto (fun n : ℕ => ((p:ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp₁)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hρ
  intro n
  rw [dist_comm,dist_eq_norm]
  exact hn n
theorem padic_formal_substitution_order
    (P : ℕ → ℤ_[p][X])
    (hP : ∀ n N : ℕ, n ≤ N → (C (p:ℤ_[p]))^n ∣ P N-P n)
    (W : ℤ_[p] → ℤ_[p])
    (hW : ∀ t : ℤ_[p], Tendsto (fun n => (P n).eval t) atTop (𝓝 (W t)))
    (F : (ℤ_[p][X])[X]) (B : PowerSeries ℤ_[p])
    (hB : ∀ n, (PowerSeries.C (p:ℤ_[p]))^n ∣
      B-((F.eval (P n) : ℤ_[p][X]) : PowerSeries ℤ_[p]))
    (m : ℕ) (hm : ∀ k < m, B.coeff k = 0) (t : ℤ_[p]) :
    ‖(F.map (evalRingHom t)).eval (W t)‖ ≤ ‖t‖^m := by
  obtain ⟨a,ha,h0,hev⟩ := padic_restricted_poly_substitution P hP W hW F
  have hEq (k : ℕ) : a k = B.coeff k :=
    tendsto_nhds_unique (ha k) (padic_formal_coeff_limit (fun n => F.eval (P n)) B hB k)
  rw [←(hev t).2]
  exact padicRestricted_order_bound a h0 m (fun k hk => (hEq k).trans (hm k hk)) t
theorem padic_formal_comp_dvd
    (P : ℤ_[p][X]) (V : PowerSeries ℤ_[p]) (F : (ℤ_[p][X])[X]) (n : ℕ)
    (h : (PowerSeries.C (p:ℤ_[p]))^n ∣ V-(P : PowerSeries ℤ_[p])) :
    (PowerSeries.C (p:ℤ_[p]))^n ∣
      (F.map Polynomial.coeToPowerSeries.ringHom).eval V -
        ((F.eval P : ℤ_[p][X]) : PowerSeries ℤ_[p]) := by
  have he := Polynomial.eval_map_apply (f := Polynomial.coeToPowerSeries.ringHom)
    (p := F) P
  rw [Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply] at he
  rw [←he]
  exact h.trans (Polynomial.sub_dvd_eval_sub _ _ _)
end DotFaltBadPrimeScale
end

-- FaltBadPrimePicardExactFormal
section
open Polynomial Filter
open scoped Padic Topology
namespace DotFaltBadPrimeScale
theorem map_scaledPicard {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (p v G : R) (H : R[X]) (A : R) :
    e (scaledPicardMap p v G H A) =
    scaledPicardMap (e p) (e v) (e G) (H.map e) (e A) := by
  simp only [scaledPicardMap,map_mul,map_neg,map_add,map_pow,Polynomial.eval_map_apply]
theorem map_scaledPicard_iterate {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (p v G : R) (H : R[X]) (n : ℕ) :
    e ((scaledPicardMap p v G H)^[n] 0) =
      (scaledPicardMap (e p) (e v) (e G) (H.map e))^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',map_scaledPicard,ih]
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_picard_iterate_formal_compat
    (v : ℤ_[p]) (G H : ℤ_[p][X]) (n : ℕ) :
    let P := scaledPicardMap (C (p:ℤ_[p])) (C v) G (H.map C)
    let Pₛ := scaledPicardMap (PowerSeries.C (p:ℤ_[p])) (PowerSeries.C v)
        (G : PowerSeries ℤ_[p]) (H.map PowerSeries.C)
    ((P^[n] 0 : ℤ_[p][X]) : PowerSeries ℤ_[p]) = Pₛ^[n] 0 := by
  let e : ℤ_[p][X] →+* PowerSeries ℤ_[p] := Polynomial.coeToPowerSeries.ringHom
  have hmap : ((H.map C).map e) = H.map PowerSeries.C := by
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    exact Polynomial.coe_C a
  have he := map_scaledPicard_iterate e (C (p:ℤ_[p])) (C v) G (H.map C) n
  rw [hmap] at he
  simpa only [e,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C] using he
end DotFaltBadPrimeScale
end

-- FaltBadPrimeActualFormalOrder
section
open Polynomial Filter
open scoped Padic Topology
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_picard_formal_order_bound
    (u v : ℤ_[p]) (hu : u*v=1) (G H : ℤ_[p][X])
    (V : PowerSeries ℤ_[p])
    (hfix : scaledPicardMap (PowerSeries.C (p:ℤ_[p])) (PowerSeries.C v)
      (G : PowerSeries ℤ_[p]) (H.map PowerSeries.C) V = V)
    (F : (ℤ_[p][X])[X]) (m : ℕ)
    (hm : ∀ k < m, ((F.map Polynomial.coeToPowerSeries.ringHom).eval V).coeff k = 0)
    (t w : ℤ_[p]) (hw : u*w + G.eval t + (p:ℤ_[p])*(w^2*H.eval w)=0) :
    ‖(F.map (evalRingHom t)).eval w‖ ≤ ‖t‖^m := by
  classical
  let P := fun n : ℕ => (scaledPicardMap (C (p:ℤ_[p])) (C v) G (H.map C))^[n] 0
  have hP (n N : ℕ) (hn : n ≤ N) : (C (p:ℤ_[p]))^n ∣ P N-P n := by
    have he := scaledPicard_later_dvd (C (p:ℤ_[p])) (C v) G (H.map C) 0 n (N-n)
    simpa only [P,Nat.add_sub_of_le hn] using he
  have hev : ∀ t' : ℤ_[p], ∃ w' : ℤ_[p],
      (∀ z : ℤ_[p], u*z+G.eval t'+(p:ℤ_[p])*(z^2*H.eval z)=0 → z=w') ∧
      Tendsto (fun n => (P n).eval t') atTop (𝓝 w') := by
    intro t'
    obtain ⟨w',_,huniq,hwlim,_⟩ := padicPicard_exists_converges u v hu (G.eval t') H
    have he (n : ℕ) : (P n).eval t' =
      (scaledPicardMap (p:ℤ_[p]) v (G.eval t') H)^[n] 0 := by
      induction n with
      | zero => simp [P]
      | succ n ih =>
        have hstep : P (n+1) = scaledPicardMap (C (p:ℤ_[p])) (C v) G (H.map C) (P n) := by
          dsimp only [P]
          rw [Function.iterate_succ_apply']
        rw [hstep, scaledPicardMap_eval, ih, Function.iterate_succ_apply']
    exact ⟨w',huniq,by simpa only [he] using hwlim⟩
  choose W huniq hW using hev
  have hw' : w = W t := huniq t w hw
  rw [hw']
  refine padic_formal_substitution_order P hP W hW F _ ?_ m hm t
  intro n
  apply padic_formal_comp_dvd
  rw [show (P n : PowerSeries ℤ_[p]) = _ from padic_picard_iterate_formal_compat v G H n]
  exact scaledPicard_fixedPoint_dvd _ _ _ _ V hfix n
end DotFaltBadPrimeScale
end

-- FaltPadicCenteredNestedCoordinates
section
namespace DotFaltActualTensorJet
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def centeredNestedCoordinates
    (swap : Bool) (a b k l : R) (n : Fin 4) : (R[X])[X] :=
  let i := C (C k * X : R[X])
  let j := C (C l : R[X]) * X
  ![C (C a), C (C b),
    C (C a) + (if swap then j else i),
    C (C (-b)) + (if swap then i else j)] n
theorem eval_centeredNestedCoordinates
    (f : R →+* S) (t s : S) (swap : Bool) (a b k l : R) :
    (fun n => eval₂ (eval₂RingHom f t) s
        (centeredNestedCoordinates swap a b k l n)) =
      ![f a, f b,
        f a + (if swap then f l*s else f k*t),
        -f b + (if swap then f k*t else f l*s)] := by
  funext n
  fin_cases n <;> cases swap <;>
    simp [centeredNestedCoordinates, coe_eval₂RingHom, eval₂_add, eval₂_C,
      eval₂_X, eval₂_mul]
end DotFaltActualTensorJet
end

-- FaltPadicNestedEvaluation
section
namespace DotFaltActualTensorJet
open Polynomial
variable {R : Type*} [CommRing R]
noncomputable def formalNestedEval (V : PowerSeries R) :
    (R[X])[X] →+* PowerSeries R :=
  eval₂RingHom Polynomial.coeToPowerSeries.ringHom V
theorem formalNestedEval_apply (V : PowerSeries R) (F : (R[X])[X]) :
    formalNestedEval V F = (F.map Polynomial.coeToPowerSeries.ringHom).eval V := by
  exact eval₂_eq_eval_map _
set_option maxHeartbeats 700000 in
theorem formalNestedEval_centered (V : PowerSeries R)
    (swap : Bool) (a b k l : R) :
    (fun n => formalNestedEval V (centeredNestedCoordinates swap a b k l n)) =
      ![PowerSeries.C a, PowerSeries.C b,
        PowerSeries.C a + (if swap then PowerSeries.C l*V else PowerSeries.C k*PowerSeries.X),
        -PowerSeries.C b + (if swap then PowerSeries.C k*PowerSeries.X else PowerSeries.C l*V)] := by
  have h : Polynomial.coeToPowerSeries.ringHom (R := R) =
      eval₂RingHom PowerSeries.C PowerSeries.X := by
    exact RingHom.ext fun F => (eval₂_C_X_eq_coe (φ := F)).symm
  unfold formalNestedEval
  rw [h]
  simpa only [coe_eval₂RingHom] using eval_centeredNestedCoordinates PowerSeries.C PowerSeries.X V swap a b k l
theorem scalarNestedEval_centered (t s : R) (swap : Bool) (a b k l : R) :
    (fun n => ((centeredNestedCoordinates swap a b k l n).map (evalRingHom t)).eval s) =
      ![a, b, a + (if swap then l*s else k*t),
        -b + (if swap then k*t else l*s)] := by
  simpa only [evalRingHom, RingHom.id_apply, ← eval₂_eq_eval_map] using
    eval_centeredNestedCoordinates (RingHom.id R) t s swap a b k l
end DotFaltActualTensorJet
end

-- FaltPadicGraphRothCoordinateBound
section
namespace DotFaltActualTensorJet
open DotFaltBadPrimeScale DotFaltIntegralJet DotFaltActualAntidiagonal
open DotFaltAffineCatalan DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_graph_mixed_bound_of_coordinates
    (u v : ℤ_[p]) (hu : u*v=1) (G H : ℤ_[p][X])
    (V : PowerSeries ℤ_[p])
    (hfix : scaledPicardMap (PowerSeries.C (p:ℤ_[p])) (PowerSeries.C v)
      (G : PowerSeries ℤ_[p]) (H.map PowerSeries.C) V = V)
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (z : Fin 4 → (ℤ_[p][X])[X])
    (e : ℤ_[p] →+* ℚ_[p]) (he : Function.Injective e)
    (E : (ℤ_[p][X])[X] →+* PowerSeries ℤ_[p])
    (hE : ∀ F, E F = (F.map Polynomial.coeToPowerSeries.ringHom).eval V)
    (hL : (PowerSeries.map e (E (z 1)))^2 =
      (PowerSeries.map e (E (z 0)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) c)
    (hR : (PowerSeries.map e (E (z 3)))^2 =
      (PowerSeries.map e (E (z 2)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) c)
    (hx : (E (z 2)).constantCoeff=(E (z 0)).constantCoeff)
    (hy : (E (z 3)).constantCoeff+(E (z 1)).constantCoeff=0)
    (t s : ℤ_[p]) (hs : u*s + G.eval t + (p:ℤ_[p])*(s^2*H.eval s)=0) :
    ‖evalFour (fun n => ((z n).map (evalRingHom t)).eval s)
      (freeMixed (2*g+1) i j (freeColumnNumerator w))‖ ≤ ‖t‖^(m-(i+j)) := by
  let J := freeMixed (2*g+1) i j (freeColumnNumerator w)
  let F := evalFour z J
  have hF : E F = evalFour (fun n => E (z n)) J :=
    DFunLike.congr_fun (evalFour_comp E z) J
  have hvan : ∀ k < m-(i+j),
      ((F.map Polynomial.coeToPowerSeries.ringHom).eval V).coeff k = 0 := by
    intro k hk
    rw [← hE, hF]
    exact formal_graph_mixed_vanish e he c w m i j hN
      (fun n => E (z n)) hL hR hx hy k hk
  have hb := padic_picard_formal_order_bound u v hu G H V hfix F _ hvan t s hs
  let D : (ℤ_[p][X])[X] →+* ℤ_[p] :=
    (evalRingHom s).comp (Polynomial.mapRingHom (evalRingHom t))
  have hD : D F = evalFour (fun n => ((z n).map (evalRingHom t)).eval s) J :=
    DFunLike.congr_fun (evalFour_comp D z) J
  change ‖D F‖ ≤ ‖t‖^(m-(i+j)) at hb
  rw [hD] at hb
  exact hb
end DotFaltActualTensorJet
end

-- FaltPadicCenteredSeparatedEquation
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def centeredPower (a : R) (d : ℕ) : R[X] :=
  (X + C a)^d - C (a^d)
theorem centeredPower_zero (a : R) (d : ℕ) :
    (centeredPower a d).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp [centeredPower]
theorem centeredPower_one_succ (a : R) (n : ℕ) :
    (centeredPower a (n+1)).coeff 1 = ((n:R)+1)*a^n := by
  have h := coeff_derivative (centeredPower a (n+1)) 0
  simp only [zero_add, Nat.cast_zero, mul_one] at h
  rw [← h, coeff_zero_eq_eval_zero]
  simp [centeredPower, derivative_pow_succ]
theorem centeredPower_eval₂ (f : R →+* S) (a : R) (d : ℕ) (T : S) :
    (centeredPower a d).eval₂ f T = (f a + T)^d - (f a)^d := by
  simp [centeredPower, eval₂_sub, eval₂_add, eval₂_pow, add_comm]
theorem centeredCurve_eq_iff (f : R →+* S) (a b c : R) (d : ℕ)
    (h : b^2=a^d+c) (T W : S) :
    (f (-b)+W)^2=(f a+T)^d+f c ↔
      (-(centeredPower a d)).eval₂ f T +
        (centeredPower (-b) 2).eval₂ f W = 0 := by
  have h' : (f (-b))^2=(f a)^d+f c := by
    simpa [map_neg, neg_sq, map_pow] using congrArg f h
  rw [eval₂_neg, centeredPower_eval₂, centeredPower_eval₂]
  constructor
  · intro h₂
    linear_combination h₂ - h'
  · intro h₂
    linear_combination h₂ + h'
end DotFaltBadPrimeScale
end

-- FaltBadPrimeFunctorialScale
section
open Polynomial
namespace DotFaltBadPrimeScale
variable {R : Type*} [CommRing R]
theorem scaled_separated_equation_functorial
    (p u : R) (C₀ a : ℕ) (ha : a ≤ C₀)
    (G H : R[X]) (hG : G.coeff 0 = 0) (hH : H.coeff 0 = 0)
    (hJ : H.coeff 1 = p^a*u) :
    ∃ G₁ H₁ : R[X], G₁.coeff 0 = 0 ∧
      ∀ {S : Type*} [CommRing S] (φ : R →+* S) (T W : S),
        G.eval₂ φ ((φ p)^(2*C₀+1)*T) + H.eval₂ φ ((φ p)^(C₀+1)*W) =
          (φ p)^(a+C₀+1)*(φ u*W+G₁.eval₂ φ T+φ p*(W^2*H₁.eval₂ φ W)) := by
  have hGX : X ∣ G := Polynomial.X_dvd_iff.mpr hG
  obtain ⟨G₀,hG₀⟩ := hGX
  obtain ⟨H₀,hH₀⟩ := centered_polynomial_remainder H hH
  rw [hJ] at hH₀
  let G₁ : R[X] := C (p^(C₀-a))*X * G₀.comp (C (p^(2*C₀+1))*X)
  let H₁ : R[X] := C (p^(C₀-a))*H₀.comp (C (p^(C₀+1))*X)
  refine ⟨G₁,H₁,?_,?_⟩
  · rw [coeff_zero_eq_eval_zero]
    simp [G₁]
  · intro S _ φ T W
    have h1 : (φ p)^(2*C₀+1) = (φ p)^(a+C₀+1)*(φ p)^(C₀-a) := by
      rw [←pow_add]
      congr 1
      omega
    have h2 : (φ p)^a*(φ p)^(C₀+1) = (φ p)^(a+C₀+1) := by rw [←pow_add]; congr 1 <;> omega
    have h3 : (φ p)^(C₀+1)*(φ p)^(C₀+1) = (φ p)^(a+C₀+1)*(φ p*(φ p)^(C₀-a)) := by
      rw [←pow_succ',←pow_add,←pow_add]
      congr 1
      omega
    have hGl : G.eval₂ φ ((φ p)^(2*C₀+1)*T) =
        ((φ p)^(2*C₀+1)*T)*G₀.eval₂ φ ((φ p)^(2*C₀+1)*T) := by
      conv_lhs => rw [hG₀]
      rw [eval₂_mul,eval₂_X]
    have hHl : H.eval₂ φ ((φ p)^(C₀+1)*W) =
        ((φ p)^a*φ u)*((φ p)^(C₀+1)*W)+((φ p)^(C₀+1)*W)^2*
          H₀.eval₂ φ ((φ p)^(C₀+1)*W) := by
      conv_lhs => rw [hH₀]
      simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,eval₂_pow,map_mul,map_pow]
    have hGe : G₁.eval₂ φ T = (φ p)^(C₀-a)*T*G₀.eval₂ φ ((φ p)^(2*C₀+1)*T) := by
      simp only [G₁,eval₂_mul,eval₂_C,eval₂_X,eval₂_comp,eval₂_pow,map_pow]
    have hHe : H₁.eval₂ φ W = (φ p)^(C₀-a)*H₀.eval₂ φ ((φ p)^(C₀+1)*W) := by
      simp only [H₁,eval₂_mul,eval₂_C,eval₂_X,eval₂_comp,eval₂_pow,map_pow]
    rw [hGl,hHl,hGe,hHe]
    linear_combination
      T*G₀.eval₂ φ ((φ p)^(2*C₀+1)*T)*h1 +
      φ u*W*h2 + W^2*H₀.eval₂ φ ((φ p)^(C₀+1)*W)*h3
end DotFaltBadPrimeScale
end

-- FaltPadicNormalizedFormalBranch
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]
theorem scaled_separated_formal_picard
    (p u v : R) (hp : p ≠ 0) (huv : u*v=1)
    (C₀ a : ℕ) (ha : a ≤ C₀)
    (G H : R[X]) (hG : G.coeff 0 = 0) (hH : H.coeff 0 = 0)
    (hJ : H.coeff 1 = p^a*u) :
    ∃ (G₁ H₁ : R[X]) (V : PowerSeries R), V.constantCoeff = 0 ∧
      scaledPicardMap (PowerSeries.C p) (PowerSeries.C v)
        (G₁ : PowerSeries R) (H₁.map PowerSeries.C) V = V ∧
      G.eval₂ PowerSeries.C ((PowerSeries.C p)^(2*C₀+1)*PowerSeries.X) +
        H.eval₂ PowerSeries.C ((PowerSeries.C p)^(C₀+1)*V) = 0 ∧
      ∀ t s : R, G.eval (p^(2*C₀+1)*t) + H.eval (p^(C₀+1)*s) = 0 →
        u*s + G₁.eval t + p*(s^2*H₁.eval s)=0 := by
  obtain ⟨G₁,H₁,hG₁,hscale⟩ :=
    scaled_separated_equation_functorial p u C₀ a ha G H hG hH hJ
  have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v,huv⟩
  obtain ⟨V,hV,hVz⟩ := scaled_implicit_formal p u hu G₁ H₁ hG₁
  have hV' : PowerSeries.C u*V+(G₁ : PowerSeries R) +
      PowerSeries.C p*(V^2*(H₁.map PowerSeries.C).eval V)=0 := by
    simpa only [Polynomial.aeval_def, PowerSeries.algebraMap_eq, eval₂_eq_eval_map] using hVz
  refine ⟨G₁,H₁,V,hV,?_,?_,?_⟩
  · have hC : PowerSeries.C v * PowerSeries.C u = 1 := by
      rw [← map_mul, mul_comm, huv, map_one]
    unfold scaledPicardMap
    linear_combination -PowerSeries.C v*hV' + V*hC
  · rw [hscale PowerSeries.C PowerSeries.X V, eval₂_C_X_eq_coe,
      eval₂_eq_eval_map, hV', mul_zero]
  · intro t s hs
    have he := hscale (RingHom.id R) t s
    change G.eval (p^(2*C₀+1)*t) + H.eval (p^(C₀+1)*s) =
      p^(a+C₀+1)*(u*s+G₁.eval t+p*(s^2*H₁.eval s)) at he
    exact (mul_eq_zero.mp (he.symm.trans hs)).resolve_left (pow_ne_zero _ hp)
end DotFaltBadPrimeScale
end

-- FaltPadicActualScaledAffineBound
section
namespace DotFaltActualTensorJet
open DotFaltBadPrimeScale DotFaltIntegralJet DotFaltActualAntidiagonal
open DotFaltAffineCatalan DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_actual_scaled_affine_bound
    {g A B : ℕ} (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y : ℤ_[p]) (hxy : y^2=x^(2*g+1)+(c:ℤ_[p]))
    (swap : Bool) (C₀ a : ℕ) (ha : a ≤ C₀) (u v : ℤ_[p]) (huv : u*v=1)
    (hp : (p:ℤ_[p]) ≠ 0)
    (hJ : (if swap then -(centeredPower x (2*g+1)) else centeredPower (-y) 2).coeff 1 =
      (p:ℤ_[p])^a*u)
    (t s : ℤ_[p])
    (hts : (-y + (if swap then (p:ℤ_[p])^(2*C₀+1)*t else (p:ℤ_[p])^(C₀+1)*s))^2 =
      (x + (if swap then (p:ℤ_[p])^(C₀+1)*s else (p:ℤ_[p])^(2*C₀+1)*t))^(2*g+1)
        +(c:ℤ_[p]))
    (e : ℤ_[p] →+* ℚ_[p]) (he : Function.Injective e) :
    ‖evalFour (![x,y,
       x + (if swap then (p:ℤ_[p])^(C₀+1)*s else (p:ℤ_[p])^(2*C₀+1)*t),
       -y + (if swap then (p:ℤ_[p])^(2*C₀+1)*t else (p:ℤ_[p])^(C₀+1)*s)] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w))‖ ≤ ‖t‖^(m-(i+j)) := by
  let k : ℤ_[p] := (p:ℤ_[p])^(2*C₀+1)
  let l : ℤ_[p] := (p:ℤ_[p])^(C₀+1)
  let G := if swap then centeredPower (-y) 2 else -(centeredPower x (2*g+1))
  let H := if swap then -(centeredPower x (2*g+1)) else centeredPower (-y) 2
  have hG : G.coeff 0 = 0 := by cases swap <;> simp [G, centeredPower_zero]
  have hH : H.coeff 0 = 0 := by cases swap <;> simp [H, centeredPower_zero]
  obtain ⟨G₁,H₁,V,hV,hfix,hform,hsc⟩ :=
    scaled_separated_formal_picard (p:ℤ_[p]) u v hp huv C₀ a ha G H hG hH hJ
  have hscalar : u*s+G₁.eval t+(p:ℤ_[p])*(s^2*H₁.eval s)=0 := by
    apply hsc t s
    change G.eval (k*t)+H.eval (l*s)=0
    cases swap
    · simpa [G,H,k,l] using
        (centeredCurve_eq_iff (RingHom.id ℤ_[p]) x y _ (2*g+1) hxy (k*t) (l*s)).mp
          (by simpa [k,l] using hts)
    · rw [add_comm]
      simpa [G,H,k,l] using
        (centeredCurve_eq_iff (RingHom.id ℤ_[p]) x y _ (2*g+1) hxy (l*s) (k*t)).mp
          (by simpa [k,l] using hts)
  let z := centeredNestedCoordinates swap x y k l
  let E := formalNestedEval V
  have hEvec := formalNestedEval_centered V swap x y k l
  have h0 : E (z 0) = PowerSeries.C x := by simpa [z,E] using congr_fun hEvec 0
  have h1 : E (z 1) = PowerSeries.C y := by simpa [z,E] using congr_fun hEvec 1
  have h2 : E (z 2) = PowerSeries.C x +
      (if swap then PowerSeries.C l*V else PowerSeries.C k*PowerSeries.X) := by
    simpa [z,E] using congr_fun hEvec 2
  have h3 : E (z 3) = -(PowerSeries.C y) +
      (if swap then PowerSeries.C k*PowerSeries.X else PowerSeries.C l*V) := by
    simpa [z,E] using congr_fun hEvec 3
  have hL' : (E (z 1))^2=(E (z 0))^(2*g+1)+((c:ℤ):PowerSeries ℤ_[p]) := by
    rw [h0,h1]
    simpa using congrArg (PowerSeries.C (R := ℤ_[p])) hxy
  have hR' : (E (z 3))^2=(E (z 2))^(2*g+1)+((c:ℤ):PowerSeries ℤ_[p]) := by
    rw [h2,h3]
    cases swap
    · simpa [k,l] using
        (centeredCurve_eq_iff PowerSeries.C x y _ (2*g+1) hxy
          (PowerSeries.C k*PowerSeries.X) (PowerSeries.C l*V)).mpr
            (by simpa [G,H,k,l] using hform)
    · simpa [k,l] using
        (centeredCurve_eq_iff PowerSeries.C x y _ (2*g+1) hxy
          (PowerSeries.C l*V) (PowerSeries.C k*PowerSeries.X)).mpr
            (by simpa [G,H,k,l,add_comm] using hform)
  have hL : (PowerSeries.map e (E (z 1)))^2 =
      (PowerSeries.map e (E (z 0)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) (c:ℚ) := by
    simpa using congrArg (PowerSeries.map e) hL'
  have hR : (PowerSeries.map e (E (z 3)))^2 =
      (PowerSeries.map e (E (z 2)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) (c:ℚ) := by
    simpa using congrArg (PowerSeries.map e) hR'
  have hx : (E (z 2)).constantCoeff=(E (z 0)).constantCoeff := by
    rw [h0,h2]
    cases swap <;> simp [hV]
  have hy : (E (z 3)).constantCoeff+(E (z 1)).constantCoeff=0 := by
    rw [h1,h3]
    cases swap <;> simp [hV]
  have hb := padic_graph_mixed_bound_of_coordinates u v huv G₁ H₁ V hfix
    (c:ℚ) w m i j hN z e he E (formalNestedEval_apply V) hL hR hx hy t s hscalar
  rw [scalarNestedEval_centered t s swap x y k l] at hb
  exact hb
end DotFaltActualTensorJet
end

-- FaltGoodPrimeUnscaledFormal
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R]
theorem unscaled_implicit_formal (u : R) (hu : IsUnit u)
    (G H : R[X]) (hG : G.coeff 0 = 0) (hH : H.coeff 0 = 0)
    (h1 : H.coeff 1 = u) :
    ∃ H₂ : R[X], (∃ V : PowerSeries R, V.constantCoeff = 0 ∧
      (G : PowerSeries R) + Polynomial.aeval V H = 0) ∧
      ∀ {S : Type*} [CommRing S] (φ : R →+* S) (T W : S),
        G.eval₂ φ T + H.eval₂ φ W =
          φ u*W + G.eval₂ φ T + W^2*H₂.eval₂ φ W := by
  obtain ⟨H₂, he⟩ := centered_polynomial_remainder H hH
  rw [h1] at he
  obtain ⟨V, hV, hEq⟩ := scaled_implicit_formal (1 : R) u hu G H₂ hG
  refine ⟨H₂, ⟨V, hV, ?_⟩, ?_⟩
  · have hconst : (algebraMap R (PowerSeries R)) u = PowerSeries.C u := rfl
    rw [he]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hconst]
    simp only [map_one, one_mul] at hEq
    linear_combination hEq
  · intro S _ φ T W
    rw [he, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_mul, eval₂_pow, eval₂_X]
    ac_rfl
end DotFaltBadPrimeScale
end

-- FaltGoodPrimeUnitCongruence
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem normalized_eq_dvd_sub_of_dvd_eval_sub (u w v t : R) (H : R[X])
    (hu : IsUnit u)
    (hw : w ∈ IsLocalRing.maximalIdeal R) (hv : v ∈ IsLocalRing.maximalIdeal R)
    (ht : t ∣ (u*w + w^2*H.eval w) - (u*v + v^2*H.eval v)) :
    t ∣ w-v := by
  obtain ⟨D,hD⟩ := Polynomial.sub_dvd_eval_sub w v H
  let err := (w+v)*H.eval w+v^2*D
  have hm : err ∈ IsLocalRing.maximalIdeal R := by
    exact (IsLocalRing.maximalIdeal R).add_mem
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ ((IsLocalRing.maximalIdeal R).add_mem hw hv))
      ((IsLocalRing.maximalIdeal R).mul_mem_right _
        (by simpa only [pow_two] using (IsLocalRing.maximalIdeal R).mul_mem_left v hv))
  have hU : IsUnit (u+err) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hm'
    have bad := (IsLocalRing.maximalIdeal R).sub_mem hm' hm
    rw [add_sub_cancel_right] at bad
    exact (IsLocalRing.notMem_maximalIdeal.mpr hu) bad
  have factored : (u*w+w^2*H.eval w)-(u*v+v^2*H.eval v) = (w-v)*(u+err) := by
    calc
      _ = (w^2-v^2)*H.eval w+v^2*(H.eval w-H.eval v)+u*(w-v) := by ring
      _ = _ := by rw [hD]; dsimp [err]; ring
  rw [factored] at ht
  obtain ⟨K,hK⟩ := hU
  obtain ⟨q,hq⟩ := ht
  refine ⟨q * (↑(K⁻¹):R), ?_⟩
  calc
    w-v = ((w-v)*(u+err))*(↑(K⁻¹):R) := by
      rw [mul_assoc, ← hK, Units.mul_inv, mul_one]
    _ = _ := by rw [hq,mul_assoc]
end DotFaltBadPrimeScale
end

-- FaltPadicFormalTruncDvd
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R]
theorem trunc_nested_eval_dvd (F : (R[X])[X]) (V : PowerSeries R) (m : ℕ)
    (h : (PowerSeries.X : PowerSeries R)^m ∣
      (F.map Polynomial.coeToPowerSeries.ringHom).eval V) :
    (X : R[X])^m ∣ F.eval (V.trunc m) := by
  let e : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hv : (PowerSeries.X : PowerSeries R)^m ∣ e (V.trunc m) - V := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    change PowerSeries.coeff k (((V.trunc m : R[X]) : PowerSeries R) - V) = 0
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hk, sub_self]
  have hd : (PowerSeries.X : PowerSeries R)^m ∣
      (F.map e).eval (e (V.trunc m)) - (F.map e).eval V :=
    hv.trans (Polynomial.sub_dvd_eval_sub _ _ _)
  have hh := dvd_add hd h
  rw [sub_add_cancel] at hh
  have he : e (F.eval (V.trunc m)) = (F.map e).eval (e (V.trunc m)) := by
    rw [Polynomial.eval_map]
    simpa using Polynomial.hom_eval₂ (RingHom.id (R[X])) e F (V.trunc m)
  rw [← he] at hh
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  have hzero := PowerSeries.X_pow_dvd_iff.mp hh k hk
  change PowerSeries.coeff k ((F.eval (V.trunc m) : R[X]) : PowerSeries R) = 0 at hzero
  simpa only [Polynomial.coeff_coe] using hzero
end DotFaltBadPrimeScale
end

-- FaltGoodPrimeUnscaledScalar
section
namespace DotFaltBadPrimeScale
open Polynomial
variable {R : Type*} [CommRing R] [IsLocalRing R]
theorem unscaled_branch_scalar_dvd
    (u t w : R) (G H : R[X]) (F : (R[X])[X]) (V : PowerSeries R) (m : ℕ)
    (hu : IsUnit u)
    (ht : t ∈ IsLocalRing.maximalIdeal R) (hw : w ∈ IsLocalRing.maximalIdeal R)
    (hV₀ : V.constantCoeff = 0)
    (hV : PowerSeries.C u * V + (G : PowerSeries R) +
      V^2 * (H.map PowerSeries.C).eval V = 0)
    (hs : u*w+G.eval t+w^2*H.eval w = 0)
    (hF : (PowerSeries.X : PowerSeries R)^m ∣
      (F.map Polynomial.coeToPowerSeries.ringHom).eval V) :
    t^m ∣ (F.map (evalRingHom t)).eval w := by
  let P := V.trunc m
  let v := P.eval t
  have hv : v ∈ IsLocalRing.maximalIdeal R := by
    have hP : (X : R[X]) ∣ P := by
      apply Polynomial.X_dvd_iff.mpr
      rw [PowerSeries.coeff_trunc]
      split
      · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply V).trans hV₀
      · rfl
    obtain ⟨Q, hQ⟩ := hP
    change P.eval t ∈ IsLocalRing.maximalIdeal R
    rw [hQ, eval_mul, eval_X]
    exact (IsLocalRing.maximalIdeal R).mul_mem_right _ ht
  have evalDvd (S : R[X]) (hS : (X : R[X])^m ∣ S) : t^m ∣ S.eval t := by
    obtain ⟨Q,hQ⟩ := hS
    use Q.eval t
    rw [hQ, eval_mul, eval_pow, eval_X]
  let E : (R[X])[X] := C (C u) * X + C G + X^2*(H.map C)
  let e : R[X] →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have hc : e.comp C = PowerSeries.C := by
    apply RingHom.ext
    intro x
    exact Polynomial.coe_C x
  have hEf : (E.map e).eval V = 0 := by
    rw [← eval₂_eq_eval_map]
    rw [show E.eval₂ e V = PowerSeries.C u * V + (G : PowerSeries R) +
      V^2 * (H.map PowerSeries.C).eval V by
        simp only [E, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_map, hc]
        rw [eval₂_eq_eval_map]
        change ((C u : R[X]) : PowerSeries R) * V + (G : PowerSeries R) +
          V^2 * (H.map PowerSeries.C).eval V = _
        rw [Polynomial.coe_C]]
    exact hV
  have hEt := trunc_nested_eval_dvd E V m (by rw [hEf]; exact dvd_zero _)
  have he := evalDvd (E.eval P) hEt
  have hc' : (evalRingHom t).comp C = RingHom.id R := by
    apply RingHom.ext
    intro x
    exact eval_C
  have hh : ((H.map C).eval P).eval t = H.eval v := by
    have h := Polynomial.eval₂_hom (p := H.map (C : R →+* R[X])) (evalRingHom t) P
    rw [eval₂_map, hc', eval₂_id] at h
    exact h.symm
  have he' : t^m ∣ u*v+G.eval t+v^2*H.eval v := by
    change t^m ∣ u*(P.eval t)+G.eval t+(P.eval t)^2*H.eval v
    simpa only [E, eval_add, eval_mul, eval_pow, eval_C, eval_X, hh] using he
  have hdiff : t^m ∣ (u*w + w^2*H.eval w) - (u*v + v^2*H.eval v) := by
    have hx : (u*w + w^2*H.eval w) - (u*v + v^2*H.eval v) =
      (u*w+G.eval t+w^2*H.eval w) - (u*v+G.eval t+v^2*H.eval v) := by ring
    rw [hx,hs,zero_sub]
    exact dvd_neg.mpr he'
  have hvw := normalized_eq_dvd_sub_of_dvd_eval_sub u w v _ H hu hw hv hdiff
  have hFtrunc := evalDvd (F.eval P) (trunc_nested_eval_dvd F V m hF)
  have hmap : (F.eval P).eval t = (F.map (evalRingHom t)).eval v := by
    rw [← eval₂_eq_eval_map]
    exact (Polynomial.eval₂_hom (p := F) (evalRingHom t) P).symm
  rw [hmap] at hFtrunc
  have hJ := hvw.trans (Polynomial.sub_dvd_eval_sub w v (F.map (evalRingHom t)))
  have h := dvd_add hJ hFtrunc
  rw [sub_add_cancel] at h
  exact h
end DotFaltBadPrimeScale
end

-- FaltPadicAffineGoodNearFar
section
namespace DotFaltBadPrimeScale
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem affine_good_near_far (t w J : ℤ_[p]) (m : ℕ)
    (hnear : t ∈ IsLocalRing.maximalIdeal ℤ_[p] →
      w ∈ IsLocalRing.maximalIdeal ℤ_[p] → t^m ∣ J) :
    ‖J‖ ≤ (max ‖t‖ ‖w‖)^m := by
  by_cases hn : max ‖t‖ ‖w‖ < 1
  · have near (z : ℤ_[p]) (hz : ‖z‖ < 1) :
        z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact (PadicInt.norm_lt_one_iff_dvd z).mp hz
    obtain ⟨b,hb⟩ := hnear (near t ((le_max_left _ _).trans_lt hn))
      (near w ((le_max_right _ _).trans_lt hn))
    rw [hb, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg t) _) (PadicInt.norm_le_one b)).trans
      (pow_le_pow_left₀ (norm_nonneg t) (le_max_left _ _) _)
  · exact (PadicInt.norm_le_one J).trans (one_le_pow₀ (le_of_not_gt hn))
end DotFaltBadPrimeScale
end

-- FaltPadicActualUnscaledAffineDvd
section
namespace DotFaltActualTensorJet
open DotFaltBadPrimeScale DotFaltIntegralJet DotFaltActualAntidiagonal
open DotFaltAffineCatalan DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_actual_unscaled_affine_dvd
    {g A B : ℕ} (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y : ℤ_[p]) (hxy : y^2=x^(2*g+1)+(c:ℤ_[p]))
    (swap : Bool) (u : ℤ_[p]) (hu : IsUnit u)
    (hJ : (if swap then -(centeredPower x (2*g+1)) else centeredPower (-y) 2).coeff 1 = u)
    (t s : ℤ_[p])
    (ht : t ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (hs : s ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (hts : (-y+(if swap then t else s))^2 =
      (x+(if swap then s else t))^(2*g+1)+(c:ℤ_[p]))
    (e : ℤ_[p] →+* ℚ_[p]) (he : Function.Injective e) :
    t^(m-(i+j)) ∣ evalFour
      (![x,y,x+(if swap then s else t),-y+(if swap then t else s)] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w)) := by
  let G := if swap then centeredPower (-y) 2 else -(centeredPower x (2*g+1))
  let H := if swap then -(centeredPower x (2*g+1)) else centeredPower (-y) 2
  have hG : G.coeff 0 = 0 := by cases swap <;> simp [G,centeredPower_zero]
  have hH : H.coeff 0 = 0 := by cases swap <;> simp [H,centeredPower_zero]
  obtain ⟨H₂,⟨V,hV,hV₀⟩,hsep⟩ := unscaled_implicit_formal u hu G H hG hH hJ
  have hform : G.eval₂ PowerSeries.C PowerSeries.X + H.eval₂ PowerSeries.C V = 0 := by
    rw [eval₂_C_X_eq_coe]
    simpa only [Polynomial.aeval_def,PowerSeries.algebraMap_eq] using hV₀
  have hV₁ : PowerSeries.C u*V+(G : PowerSeries ℤ_[p]) +
      V^2*(H₂.map PowerSeries.C).eval V = 0 := by
    have hh := hsep PowerSeries.C PowerSeries.X V
    simp only [eval₂_C_X_eq_coe] at hh
    rw [eval₂_eq_eval_map (p := H₂)] at hh
    exact hh.symm.trans (by simpa only [eval₂_C_X_eq_coe] using hform)
  have hscalar : u*s+G.eval t+s^2*H₂.eval s=0 := by
    have hh : G.eval t+H.eval s=0 := by
      cases swap
      · simpa [G,H] using
          (centeredCurve_eq_iff (RingHom.id ℤ_[p]) x y _ (2*g+1) hxy t s).mp
            (by simpa using hts)
      · rw [add_comm]
        simpa [G,H] using
          (centeredCurve_eq_iff (RingHom.id ℤ_[p]) x y _ (2*g+1) hxy s t).mp
            (by simpa using hts)
    exact (hsep (RingHom.id ℤ_[p]) t s).symm.trans hh
  let z := centeredNestedCoordinates swap x y 1 1
  let E := formalNestedEval V
  have hEvec := formalNestedEval_centered V swap x y 1 1
  have h0 : E (z 0) = PowerSeries.C x := by simpa [z,E] using congr_fun hEvec 0
  have h1 : E (z 1) = PowerSeries.C y := by simpa [z,E] using congr_fun hEvec 1
  have h2 : E (z 2) = PowerSeries.C x + (if swap then V else PowerSeries.X) := by
    simpa [z,E] using congr_fun hEvec 2
  have h3 : E (z 3) = -(PowerSeries.C y) + (if swap then PowerSeries.X else V) := by
    simpa [z,E] using congr_fun hEvec 3
  have hL' : (E (z 1))^2=(E (z 0))^(2*g+1)+((c:ℤ):PowerSeries ℤ_[p]) := by
    rw [h0,h1]
    simpa using congrArg (PowerSeries.C (R := ℤ_[p])) hxy
  have hR' : (E (z 3))^2=(E (z 2))^(2*g+1)+((c:ℤ):PowerSeries ℤ_[p]) := by
    rw [h2,h3]
    cases swap
    · simpa using
        (centeredCurve_eq_iff PowerSeries.C x y _ (2*g+1) hxy PowerSeries.X V).mpr
            (by simpa [G,H] using hform)
    · simpa using
        (centeredCurve_eq_iff PowerSeries.C x y _ (2*g+1) hxy V PowerSeries.X).mpr
            (by simpa [G,H,add_comm] using hform)
  have hL : (PowerSeries.map e (E (z 1)))^2 =
      (PowerSeries.map e (E (z 0)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) (c:ℚ) := by
    simpa using congrArg (PowerSeries.map e) hL'
  have hR : (PowerSeries.map e (E (z 3)))^2 =
      (PowerSeries.map e (E (z 2)))^(2*g+1)+algebraMap ℚ (PowerSeries ℚ_[p]) (c:ℚ) := by
    simpa using congrArg (PowerSeries.map e) hR'
  have hx : (E (z 2)).constantCoeff=(E (z 0)).constantCoeff := by
    rw [h0,h2]
    cases swap <;> simp [hV]
  have hy : (E (z 3)).constantCoeff+(E (z 1)).constantCoeff=0 := by
    rw [h1,h3]
    cases swap <;> simp [hV]
  let J := freeMixed (2*g+1) i j (freeColumnNumerator w)
  let F := evalFour z J
  have hF : E F = evalFour (fun n => E (z n)) J :=
    DFunLike.congr_fun (evalFour_comp E z) J
  have hvan : (PowerSeries.X : PowerSeries ℤ_[p])^(m-(i+j)) ∣
      (F.map Polynomial.coeToPowerSeries.ringHom).eval V := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro k hk
    rw [← formalNestedEval_apply, hF]
    exact formal_graph_mixed_vanish e he (c:ℚ) w m i j hN
      (fun n => E (z n)) hL hR hx hy k hk
  have hd := unscaled_branch_scalar_dvd u t s G H₂ F V _ hu ht hs hV hV₁ hscalar hvan
  let D : (ℤ_[p][X])[X] →+* ℤ_[p] := (evalRingHom s).comp (Polynomial.mapRingHom (evalRingHom t))
  have hD : D F = evalFour (fun n => ((z n).map (evalRingHom t)).eval s) J :=
    DFunLike.congr_fun (evalFour_comp D z) J
  change _ ∣ D F at hd
  rw [hD] at hd
  simpa [z,scalarNestedEval_centered] using hd
end DotFaltActualTensorJet
end

-- FaltBadPrimeAffineDerivativeBound
section
open scoped Padic
namespace DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem affine_reflected_derivative_small (n : ℕ) (c x y : ℤ_[p])
    (h : y^2 = x^(n+1)+c) (hc : c ≠ 0) :
    let C := (2*((n : ℤ_[p])+1)*c).valuation
    (∃ a : ℕ, ∃ u : ℤ_[p]ˣ, a ≤ C ∧ 2*(-y) = (p : ℤ_[p])^a*(u : ℤ_[p])) ∨
    (∃ a : ℕ, ∃ u : ℤ_[p]ˣ, a ≤ C ∧ -(((n : ℤ_[p])+1)*x^n) =
      (p : ℤ_[p])^a*(u : ℤ_[p])) := by
  dsimp only
  let D := (2 : ℤ_[p])*((n : ℤ_[p])+1)*c
  have hD : D ≠ 0 := by
    change (2 : ℤ_[p])*((n : ℤ_[p])+1)*c ≠ 0
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide))
      (by exact_mod_cast (Nat.succ_ne_zero n))) hc
  let A := (2 : ℤ_[p])*(-y)
  let B := -(((n : ℤ_[p])+1)*x^n)
  change (∃ a : ℕ, ∃ u : ℤ_[p]ˣ, a ≤ D.valuation ∧ A = (p : ℤ_[p])^a*(u : ℤ_[p])) ∨
    (∃ a : ℕ, ∃ u : ℤ_[p]ˣ, a ≤ D.valuation ∧ B = (p : ℤ_[p])^a*(u : ℤ_[p]))
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])^(D.valuation+1)}
  have pick (z : ℤ_[p]) (hz : z ∉ I) :
      ∃ a : ℕ, ∃ u : ℤ_[p]ˣ, a ≤ D.valuation ∧ z = (p : ℤ_[p])^a*(u : ℤ_[p]) := by
    have hnz : z ≠ 0 := fun hz0 => hz (hz0.symm ▸ I.zero_mem)
    have hh : ¬ D.valuation+1 ≤ z.valuation := fun hv =>
      hz ((PadicInt.mem_span_pow_iff_le_valuation z hnz (D.valuation+1)).2 hv)
    refine ⟨z.valuation, PadicInt.unitCoeff hnz, by omega, ?_⟩
    simpa only [mul_comm] using PadicInt.unitCoeff_spec hnz
  by_cases hA : A ∈ I
  · right
    apply pick
    intro hB
    have hBez : D = (-(((n : ℤ_[p])+1)*y))*A+(2*x)*B := by
      dsimp only [D,A,B]
      rw [pow_succ x n] at h
      linear_combination (-2*((n : ℤ_[p])+1))*h
    have hDI : D ∈ I := hBez.symm ▸
      I.add_mem (I.mul_mem_left _ hA) (I.mul_mem_left _ hB)
    have hval := (PadicInt.mem_span_pow_iff_le_valuation D hD (D.valuation+1)).1 hDI
    omega
  · exact Or.inl (pick A hA)
end DotFaltBadPrimeScale
end

-- FaltPadicActualGoodAffineBound
section
namespace DotFaltActualTensorJet
open DotFaltBadPrimeScale DotFaltIntegralJet DotFaltActualAntidiagonal
open DotFaltAffineCatalan DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_actual_good_integral_affine_bound
    {g A B : ℕ} (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y x' y' : ℤ_[p]) (hc : (c:ℤ_[p]) ≠ 0)
    (hxy : y^2=x^(2*g+1)+(c:ℤ_[p]))
    (hxy' : y'^2=x'^(2*g+1)+(c:ℤ_[p]))
    (hgood : (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation = 0)
    (e : ℤ_[p] →+* ℚ_[p]) (he : Function.Injective e) :
    ‖evalFour (![x,y,x',y'] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w))‖ ≤
      (max ‖x'-x‖ ‖y'+y‖)^(m-(i+j)) := by
  let J : ℤ_[p] := evalFour (![x,y,x',y'] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w))
  change ‖J‖ ≤ (max ‖x'-x‖ ‖y'+y‖)^(m-(i+j))
  rcases affine_reflected_derivative_small (2*g) (c:ℤ_[p]) x y hxy hc with h | h
  · obtain ⟨a,u,ha,hu⟩ := h
    have ha' : a = 0 := Nat.eq_zero_of_le_zero (hgood ▸ ha)
    refine affine_good_near_far (x'-x) (y'+y) J _ ?_
    intro ht hs
    have hx' : x+(x'-x)=x' := by ring
    have hy' : -y+(y'+y)=y' := by ring
    have hJ : (if false then -(centeredPower x (2*g+1)) else
        centeredPower (-y) 2).coeff 1 = (u:ℤ_[p]) := by
      change (centeredPower (-y) (1+1)).coeff 1 = _
      rw [centeredPower_one_succ]
      simpa only [Nat.cast_one,pow_one,one_add_one_eq_two,ha',pow_zero,one_mul] using hu
    have hd := padic_actual_unscaled_affine_dvd c w m i j hN x y hxy false
      (u:ℤ_[p]) u.isUnit hJ (x'-x) (y'+y) ht hs
      (by simpa [hx',hy'] using hxy') e he
    simpa [J,hx',hy'] using hd
  · obtain ⟨a,u,ha,hu⟩ := h
    have ha' : a = 0 := Nat.eq_zero_of_le_zero (hgood ▸ ha)
    rw [max_comm]
    refine affine_good_near_far (y'+y) (x'-x) J _ ?_
    intro ht hs
    have hx' : x+(x'-x)=x' := by ring
    have hy' : -y+(y'+y)=y' := by ring
    have hJ : (if true then -(centeredPower x (2*g+1)) else
        centeredPower (-y) 2).coeff 1 = (u:ℤ_[p]) := by
      simpa only [if_true, coeff_neg, centeredPower_one_succ,ha',pow_zero,one_mul] using hu
    have hd := padic_actual_unscaled_affine_dvd c w m i j hN x y hxy true
      (u:ℤ_[p]) u.isUnit hJ (y'+y) (x'-x) ht hs
      (by simpa [hx',hy'] using hxy') e he
    simpa [J,hx',hy'] using hd
end DotFaltActualTensorJet
end

-- FaltPadicCurveChartSelect
section
namespace DotFaltActualTensorJet
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_affine_ordinate_integral (g : ℕ) (c : ℤ) (x y : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hx : ‖x‖ ≤ 1) :
    ‖y‖ ≤ 1 := by
  have h : ‖y‖^2 ≤ 1 := by
    rw [← norm_pow,hxy]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_pow]
    exact max_le (pow_le_one₀ (norm_nonneg _) hx) (Padic.norm_int_le_one c)
  nlinarith [norm_nonneg y]
theorem padic_reciprocal_density (g : ℕ) (c : ℤ) (x y : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hx : 1 < ‖x‖) :
    let u := x⁻¹
    let v := y*u^(g+1)
    ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ u ≠ 0 ∧ y ≠ 0 ∧
    v^2=u*(1+(c:ℚ_[p])*u^(2*g+1)) ∧
    ‖1+(c:ℚ_[p])*u^(2*g+1)‖=1 ∧ ‖v‖^2=‖u‖ := by
  intro u v
  have hx0 : x ≠ 0 := by rintro rfl; exact (not_lt_of_ge zero_le_one) (by simpa only [norm_zero] using hx)
  have hu : ‖u‖ < 1 := by
    change ‖x⁻¹‖ < 1
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have hu0 : u ≠ 0 := inv_ne_zero hx0
  have hv2 : v^2=u*(1+(c:ℚ_[p])*u^(2*g+1)) := by
    dsimp [v,u]
    rw [mul_pow,hxy]
    rw [← pow_mul,show (g+1)*2=(2*g+1)+1 by omega, pow_succ (x⁻¹),add_mul]
    have h : x^(2*g+1)*(x⁻¹)^(2*g+1)=1 := by
      rw [← mul_pow,mul_inv_cancel₀ hx0,one_pow]
    calc
      _ = (x^(2*g+1)*(x⁻¹)^(2*g+1))*x⁻¹ +
        x⁻¹*((c:ℚ_[p])*(x⁻¹)^(2*g+1)) := by ring
      _ = _ := by rw [h]; ring
  have hcu : ‖(c:ℚ_[p])*u^(2*g+1)‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg u) _) (Padic.norm_int_le_one c)).trans_lt
      (pow_lt_one₀ (norm_nonneg u) hu (by omega))
  have hW : ‖1+(c:ℚ_[p])*u^(2*g+1)‖=1 := by
    rw [Padic.add_eq_max_of_ne (by rw [norm_one]; exact ne_of_gt hcu), norm_one,
      max_eq_left hcu.le]
  have hvn : ‖v‖^2 = ‖u‖ := by rw [← norm_pow,hv2,norm_mul,hW,mul_one]
  have hv : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
  have hv0 : v ≠ 0 := by
    intro hv0
    have h : ‖u‖=0 := by simpa [hv0] using hvn.symm
    exact hu0 (norm_eq_zero.mp h)
  have hy0 : y ≠ 0 := by
    intro hy0
    exact hv0 (by simp [v,hy0])
  exact ⟨hu,hv,hu0,hy0,hv2,hW,hvn⟩
end DotFaltActualTensorJet
end

-- FaltPadicMixedFieldBound
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltActualInfinityJet
open DotFaltLocalInfinityRegular DotFaltAuxiliarySection
open scoped Padic BigOperators
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_mixed_field_bound {B g : ℕ} (m : ℕ) (c : ℤ)
    (P : FourPoly) (hB : SupportBound (rightWeight (2*g+1)) B P)
    (x y : ℤ_[p]) (x' y' : ℚ_[p]) (hlarge : 1 < ‖x'‖)
    (hcurve : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let v := y'*(x'⁻¹)^(g+1)
    ‖v^B * evalFour (![(x:ℚ_[p]),(y:ℚ_[p]),x',y'] : Fin 4 → ℚ_[p]) P‖ ≤ 1 := by
  intro v
  obtain ⟨hu,hv,hu0,_,heq,_,_⟩ := padic_reciprocal_density g c x' y' hcurve hlarge
  let ui : ℤ_[p] := ⟨x'⁻¹,hu.le⟩
  let vi : ℤ_[p] := ⟨v,hv.le⟩
  let W : ℤ_[p] := 1+(c:ℤ_[p])*ui^(2*g+1)
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hW : vi^2=ui*W := Subtype.ext (by exact heq)
  have hweight (a : Fin 4 →₀ ℕ) (ha : a ∈ P.support) : 2*a 2+(2*g+1)*a 3 ≤ B := by
    have h := hB a ha
    rw [exponentWeight, Fin.sum_univ_four] at h
    change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3 ≤ B at h
    simpa only [zero_mul,zero_add] using h
  let J : ℤ_[p] := mixedWeightedNumerator g B x y vi W P.support
    (fun a => (P.coeff a : ℤ_[p])) (fun a => a 0) (fun a => a 1)
    (fun a => a 2) (fun a => a 3)
  have h := mixedWeightedNumerator_map e g B x y ui vi W hu0 hW P.support
    (fun a => (P.coeff a : ℤ_[p])) (fun a => a 0) (fun a => a 1)
    (fun a => a 2) (fun a => a 3) hweight
  have hrecover : v / (x'⁻¹)^(g+1) = y' := by
    dsimp [v]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)
  have heval : e J = v^B * evalFour (![(x:ℚ_[p]),(y:ℚ_[p]),x',y'] : Fin 4 → ℚ_[p]) P := by
    rw [evalFour_support]
    change e J = v^B * (∑ a ∈ P.support, (P.coeff a : ℚ_[p]) *
      (x:ℚ_[p])^(a 0)*(y:ℚ_[p])^(a 1)*x'^(a 2)*y'^(a 3))
    have hui : ((ui : ℤ_[p]) : ℚ_[p]) = x'⁻¹ := rfl
    have hvi : ((vi : ℤ_[p]) : ℚ_[p]) = v := rfl
    simpa only [J,e,PadicInt.Coe.ringHom_apply,PadicInt.coe_intCast,
      hui,hvi,inv_inv,hrecover] using h
  rw [← heval]
  exact (PadicInt.norm_coe J).trans_le (PadicInt.norm_le_one J)
end DotFaltActualTensorJet
end

-- FaltPadicMixedFieldBoundLeft
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltActualInfinityJet
open DotFaltLocalInfinityRegular DotFaltAuxiliarySection
open scoped Padic BigOperators
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_mixed_field_bound_left {B g : ℕ} (c : ℤ)
    (P : FourPoly) (hB : SupportBound (leftWeight (2*g+1)) B P)
    (x y : ℤ_[p]) (x' y' : ℚ_[p]) (hlarge : 1 < ‖x'‖)
    (hcurve : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let v := y'*(x'⁻¹)^(g+1)
    ‖v^B * evalFour (![x',y',(x:ℚ_[p]),(y:ℚ_[p])] : Fin 4 → ℚ_[p]) P‖ ≤ 1 := by
  intro v
  obtain ⟨hu,hv,hu0,_,heq,_,_⟩ := padic_reciprocal_density g c x' y' hcurve hlarge
  let ui : ℤ_[p] := ⟨x'⁻¹,hu.le⟩
  let vi : ℤ_[p] := ⟨v,hv.le⟩
  let W : ℤ_[p] := 1+(c:ℤ_[p])*ui^(2*g+1)
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hW : vi^2=ui*W := Subtype.ext (by exact heq)
  have hweight (a : Fin 4 →₀ ℕ) (ha : a ∈ P.support) : 2*a 0+(2*g+1)*a 1 ≤ B := by
    have h := hB a ha
    rw [exponentWeight, Fin.sum_univ_four] at h
    change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3 ≤ B at h
    simpa only [zero_mul,add_zero] using h
  let J : ℤ_[p] := mixedWeightedNumerator g B x y vi W P.support
    (fun a => (P.coeff a : ℤ_[p])) (fun a => a 2) (fun a => a 3)
    (fun a => a 0) (fun a => a 1)
  have h := mixedWeightedNumerator_map e g B x y ui vi W hu0 hW P.support
    (fun a => (P.coeff a : ℤ_[p])) (fun a => a 2) (fun a => a 3)
    (fun a => a 0) (fun a => a 1) hweight
  have hrecover : v / (x'⁻¹)^(g+1) = y' := by
    dsimp [v]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)
  have heval : e J = v^B * evalFour (![x',y',(x:ℚ_[p]),(y:ℚ_[p])] : Fin 4 → ℚ_[p]) P := by
    rw [evalFour_support]
    change e J = v^B * (∑ a ∈ P.support, (P.coeff a : ℚ_[p]) *
      x'^(a 0)*y'^(a 1)*(x:ℚ_[p])^(a 2)*(y:ℚ_[p])^(a 3))
    have hui : ((ui : ℤ_[p]) : ℚ_[p]) = x'⁻¹ := rfl
    have hvi : ((vi : ℤ_[p]) : ℚ_[p]) = v := rfl
    simp only [J,e,PadicInt.Coe.ringHom_apply,PadicInt.coe_intCast,
      hui,hvi,inv_inv,hrecover] at h ⊢
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  rw [← heval]
  exact (PadicInt.norm_coe J).trans_le (PadicInt.norm_le_one J)
end DotFaltActualTensorJet
end

-- FaltPadicReciprocalFieldBound
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltActualInfinityJet DotFaltAuxiliarySection
open scoped Padic BigOperators
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_reciprocal_field_bound {g A B : ℕ} (m i j : ℕ) (c : ℤ)
    (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y x' y' : ℚ_[p]) (hx : 1 < ‖x‖) (hx' : 1 < ‖x'‖)
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let u := x⁻¹
    let v := y*u^(g+1)
    let u' := x'⁻¹
    let v' := y'*u'^(g+1)
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    ‖(v^(A+2*(2*g)*i)*v'^(B+2*(2*g)*j)) *
      evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) P‖ ≤
      (max ‖u'-u‖ ‖v'+v‖)^(m-(i+j)) := by
  intro u v u' v' P
  obtain ⟨hu,hv,hu0,hy0,heq,_,_⟩ := padic_reciprocal_density g c x y hxy hx
  obtain ⟨hu',hv',hu0',hy0',heq',_,_⟩ := padic_reciprocal_density g c x' y' hxy' hx'
  let U : ℤ_[p] := ⟨u,hu.le⟩
  let V : ℤ_[p] := ⟨v,hv.le⟩
  let U' : ℤ_[p] := ⟨u',hu'.le⟩
  let V' : ℤ_[p] := ⟨v',hv'.le⟩
  have h₁ : V^2=U*(1+(c:ℤ_[p])*U^(2*g+1)) := Subtype.ext heq
  have h₂ : V'^2=U'*(1+(c:ℤ_[p])*U'^(2*g+1)) := Subtype.ext heq'
  have hbound := padic_actual_mixed_both_infinity m i j c w hN U V U' V' y
    (PadicInt.coe_ne_zero.mp hu0) hy0 (by rw [← PadicInt.norm_coe U]; exact hu) rfl
    (by change y^2=u⁻¹^(2*g+1)+(c:ℚ_[p]); simpa only [u,inv_inv] using hxy) h₁ h₂
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support w
  obtain ⟨hA',hB'⟩ := freeMixed_support (d:=2*g+1) (by omega) i j _ hA hB
  have hL (a : Fin 4 →₀ ℕ) (ha : a ∈ P.support) : 2*a 0+(2*g+1)*a 1 ≤ A+2*(2*g)*i := by
    have h := hA' a ha
    rw [exponentWeight,Fin.sum_univ_four] at h
    change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3 ≤ A+2*(2*g+1-1)*i at h
    simpa only [zero_mul,add_zero,Nat.add_sub_cancel] using h
  have hR (a : Fin 4 →₀ ℕ) (ha : a ∈ P.support) : 2*a 2+(2*g+1)*a 3 ≤ B+2*(2*g)*j := by
    have h := hB' a ha
    rw [exponentWeight,Fin.sum_univ_four] at h
    change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3 ≤ B+2*(2*g+1-1)*j at h
    simpa only [zero_mul,zero_add,Nat.add_sub_cancel] using h
  let J := bothInfinityNumerator g (A+2*(2*g)*i) (B+2*(2*g)*j)
    U V U' V' (c:ℤ_[p]) P.support (fun a => (P.coeff a : ℤ_[p]))
    (fun a => a 0) (fun a => a 1) (fun a => a 2) (fun a => a 3)
  have huinv : u*x=1 := inv_mul_cancel₀ (fun h => hu0 (by simp [u,h]))
  have huinv' : u'*x'=1 := inv_mul_cancel₀ (fun h => hu0' (by simp [u',h]))
  have hyv : v*x^(g+1)=y := by
    change y*u^(g+1)*x^(g+1)=y
    rw [mul_assoc,← mul_pow,huinv,one_pow,mul_one]
  have hyv' : v'*x'^(g+1)=y' := by
    change y'*u'^(g+1)*x'^(g+1)=y'
    rw [mul_assoc,← mul_pow,huinv',one_pow,mul_one]
  have hfield := bothInfinityNumerator_eq_affine g (A+2*(2*g)*i) (B+2*(2*g)*j)
    (c:ℚ_[p]) u x v u' x' v' huinv huinv' heq heq' P.support
    (fun a => (P.coeff a : ℚ_[p])) (fun a => a 0) (fun a => a 1)
    (fun a => a 2) (fun a => a 3) hL hR
  have hcoe : (J:ℚ_[p]) = bothInfinityNumerator g (A+2*(2*g)*i) (B+2*(2*g)*j)
      u v u' v' (c:ℚ_[p]) P.support (fun a => (P.coeff a : ℚ_[p]))
      (fun a => a 0) (fun a => a 1) (fun a => a 2) (fun a => a 3) := by
    simp only [J,bothInfinityNumerator,PadicInt.coe_sum,PadicInt.coe_mul,PadicInt.coe_pow,
      PadicInt.coe_intCast,PadicInt.coe_one,PadicInt.coe_add]
    rfl
  have hn : ‖(J:ℚ_[p])‖ ≤ (max ‖u'-u‖ ‖v'+v‖)^(m-(i+j)) := by
    change ‖(J:ℚ_[p])‖ ≤ (max ‖((U'-U : ℤ_[p]):ℚ_[p])‖ ‖((V'+V : ℤ_[p]):ℚ_[p])‖)^(m-(i+j))
    simpa only [PadicInt.norm_coe] using hbound
  rw [hcoe,hfield,hyv,hyv'] at hn
  rw [evalFour_support]
  exact hn
end DotFaltActualTensorJet
end

-- FaltPadicAffineUnscale
section
namespace DotFaltBadPrimeScale
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem affine_scaled_parameter_bound (z t : ℤ_[p]) (L m : ℕ) (B : ℝ)
    (h : B ≤ ‖t‖ ^ m) (hz : z = (p : ℤ_[p])^L * t) :
    B ≤ ((p : ℝ)^L * ‖z‖)^m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hnorm : (p : ℝ)^L * ‖z‖ = ‖t‖ := by
    rw [hz, norm_mul, norm_pow, PadicInt.norm_p, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hp), one_mul]
  simpa only [hnorm] using h
end DotFaltBadPrimeScale
end

-- FaltPadicAffineNearFar
section
namespace DotFaltBadPrimeScale
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem affine_near_far_bound (dx dy J : ℤ_[p]) (L C m : ℕ) (hCL : C ≤ L)
    (hnear : ∀ tx ty : ℤ_[p], dx = (p : ℤ_[p])^L * tx →
      dy = (p : ℤ_[p])^C * ty → ‖J‖ ≤ ‖tx‖^m) :
    ‖J‖ ≤ ((p : ℝ)^L * max ‖dx‖ ‖dy‖)^m := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  by_cases hn : max ‖dx‖ ‖dy‖ ≤ (p : ℝ)⁻¹^L
  · have hn' : max ‖dx‖ ‖dy‖ ≤ (p : ℝ)^(-(L : ℤ)) := by simpa only [zpow_neg, zpow_natCast, inv_pow] using hn
    have hx := (PadicInt.norm_le_pow_iff_mem_span_pow dx L).mp ((le_max_left _ _).trans hn')
    have hy := (PadicInt.norm_le_pow_iff_mem_span_pow dy L).mp ((le_max_right _ _).trans hn')
    rw [Ideal.mem_span_singleton] at hx hy
    obtain ⟨tx, htx⟩ := hx
    obtain ⟨ty, hty⟩ := hy
    have hty' : dy = (p : ℤ_[p])^C * ((p : ℤ_[p])^(L-C)*ty) := by
      rw [hty, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hCL]
    exact (affine_scaled_parameter_bound dx tx L m ‖J‖
      (hnear tx _ htx hty') htx).trans
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg hp.le _)) _)
  · have hg := mul_le_mul_of_nonneg_left (le_of_not_ge hn) (pow_nonneg hp.le L)
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp.ne')] at hg
    exact (PadicInt.norm_le_one J).trans (one_le_pow₀ hg)
end DotFaltBadPrimeScale
end
