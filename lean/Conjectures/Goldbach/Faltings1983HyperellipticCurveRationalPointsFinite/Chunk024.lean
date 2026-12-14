import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk023

-- FaltArchCompactFirstPivot
section
namespace DotFaltArchRootMass
open Polynomial DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet
open DotFaltActualAntidiagonal DotFaltAuxiliarySection MvPowerSeries
set_option maxHeartbeats 2000000 in
theorem real_compact_first_pivot {g A B : ℕ}
    (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (r s R₀ W₀ T M : ℝ) (hr : 0<r) (hs : 0<s)
    (hR : 0≤R₀) (hW : 0<W₀) (hT : 0≤T) (hM : 1≤M)
    (hmR : R₀+W₀≤M) (hmT : T≤M) (hcap : (R₀+W₀)^(2*g+1)+|(c:ℝ)|≤T^2)
    (J : Fin 2 →₀ ℕ)
    (x y z t : PowerSeries (PowerSeries ℝ))
    (hy : y^2=x^(2*g+1)+(c:PowerSeries (PowerSeries ℝ)))
    (ht : t^2=z^(2*g+1)+(c:PowerSeries (PowerSeries ℝ)))
    (hx : realRectMass r s hr.le hs.le (J 0) (J 1) x≤R₀)
    (hw0 : realRectMass r s hr.le hs.le (J 0) (J 1) (z-x)≤W₀)
    (hY : realRectMass r s hr.le hs.le (J 0) (J 1) y≤T)
    (hZ : realRectMass r s hr.le hs.le (J 0) (J 1) t≤T)
    (hτ : constantCoeff (flattenTwo (z-x))≠0)
    (hU : constantCoeff (flattenTwo (t-y))≠0)
    (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=flattenTwo (evalFour (![x,y,z,t] : Fin 4 → _) (freeColumnNumerator w)))
    (hPne : coeff J P≠0) (hPmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    ‖constantCoeff (flattenTwo (t-y))‖^m*‖coeff J P‖*(r^(J 0)*s^(J 1)) ≤
      ‖constantCoeff (flattenTwo (z-x))‖^m*
        ((2*M)^m*(columnMass (freeColumnNumerator w)*M^(A+B))/W₀^m) := by
  let μ := graphMass R₀ W₀ hR hW.le
  let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
  have hμ : μ 1≤1 := (graphMass_one _ _ _ _).le
  have hν : ν 1≤1 := (realRectMass_one _ _ _ _ _ _).le
  let k := 2*g+1
  let a : FullGraphBase := graphX^k+(c:FullGraphBase)
  let b : FullGraphBase := (graphX+graphW)^k+(c:FullGraphBase)
  have hGX : μ graphX=R₀ := graphMass_X _ _ _ _
  have hGW : μ graphW=W₀ := graphMass_W _ _ _ _
  have hGXY : μ (graphX+graphW) ≤ R₀+W₀ := by
    rw [←hGX,←hGW]
    exact map_add_le_add μ _ _
  have hconst : μ (c:FullGraphBase)=|(c:ℝ)| := graphMass_int _ _ _ _ _
  have ha : μ a≤T^2 := by
    have hX : μ graphX≤R₀+W₀ := hGX.le.trans (le_add_of_nonneg_right hW.le)
    exact (map_add_le_add μ _ _).trans
      ((add_le_add ((map_pow_le_pow' hμ _ _).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hX k)) hconst.le).trans hcap)
  have hb : μ b≤T^2 :=
    (map_add_le_add μ _ _).trans
      ((add_le_add ((map_pow_le_pow' hμ _ _).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hGXY k)) hconst.le).trans hcap)
  let D := DoubleRoot FullGraphBase 2 a b
  let ρ := doubleRootSeminorm μ T hT hμ 2 (by decide) a b ha hb
  let f := doubleOf 2 a b
  let X : D := f graphX
  let W : D := f graphW
  let Y : D := doubleFirst 2 a b
  let Z : D := X+W
  let V : D := doubleSecond 2 a b
  have hY' : Y^2=X^(2*g+1)+(c:D) := by
    have h := doubleFirst_pow 2 a b
    change Y^2=f a at h
    simpa only [a,map_add,map_pow,map_intCast,X,k] using h
  have hV' : V^2=Z^(2*g+1)+(c:D) := by
    have h := doubleSecond_pow 2 a b
    change V^2=f b at h
    simpa only [b,map_add,map_pow,map_intCast,X,W,Z,k] using h
  let Q : D := evalFour (![X,Y,Z,V] : Fin 4 → D) (freeColumnNumerator w)
  let U : D := (V-Y)^m
  have hdiv : W^m ∣ U*Q := by
    have h := auxiliary_first_pivot_dvd c w m hN X Y Z V hY' hV'
    simpa only [Z,add_sub_cancel_left,U,Q] using h
  have hshift (q : D) : ρ (W^m*q) = W₀^m*ρ q := by
    change ρ ((f graphW)^m*q)=_
    rw [←map_pow]
    exact doubleRootSeminorm_shift μ T hT hμ 2 (by decide) a b ha hb _
      (graphW^m) (graphMass_shift R₀ W₀ hR hW.le m) q
  let e : ℝ →+* PowerSeries (PowerSeries ℝ) := PowerSeries.C.comp PowerSeries.C
  have hEconst (u : ℝ) : ν (e u)≤|u| := by
    have heq : ν (e u)=|(u:ℝ)| := by
      change realRectMass r s hr.le hs.le (J 0) (J 1) (PowerSeries.C (PowerSeries.C u))=_
      unfold realRectMass
      rw [finiteSeriesSeminorm_C]
      unfold realInnerMass
      rw [finiteSeriesSeminorm_C]
      exact Real.norm_eq_abs _
    exact heq.le
  let E₀ := graphEval e x (z-x)
  have hX₀ : E₀ graphX=x := graphEval_X _ _ _
  have hW₀ : E₀ graphW=z-x := graphEval_W _ _ _
  have hz₀ : E₀ (graphX+graphW)=z := by rw [map_add,hX₀,hW₀]; abel
  have ha₀ : y^2=E₀ a := by simpa only [a,map_add,map_pow,map_intCast,hX₀,k] using hy
  have hb₀ : t^2=E₀ b := by simpa only [b,map_add,map_pow,map_intCast,hz₀,k] using ht
  let E : D →+* PowerSeries (PowerSeries ℝ) := doubleLift 2 a b E₀ y t ha₀ hb₀
  have hE (q : D) : ν (E q)≤ρ q := doubleRootSeminorm_eval μ ν T hT hμ hν 2 (by decide)
    a b ha hb E₀ (graphMass_eval ν hν R₀ W₀ hR hW.le e hEconst x (z-x) hx hw0) y t ha₀ hb₀ hY hZ q
  have eX : E X=x := (doubleLift_of ..).trans hX₀
  have eW : E W=z-x := (doubleLift_of ..).trans hW₀
  have eY : E Y=y := doubleLift_first ..
  have eV : E V=t := doubleLift_second ..
  have eZ : E Z=z := by
    rw [show E Z=E X+E W from map_add E X W,eX,eW]
    abel
  have eU : E U=(t-y)^m := by simp only [U,map_pow,map_sub,eV,eY]
  have eQ : flattenTwo (E Q)=P := by
    rw [hP]
    have hh := DFunLike.congr_fun (evalFour_comp E (![X,Y,Z,V] : Fin 4 → D)) (freeColumnNumerator w)
    change E Q = evalFour (fun i => E ((![X,Y,Z,V] : Fin 4 → D) i)) _ at hh
    have he : (fun i => E ((![X,Y,Z,V] : Fin 4 → D) i)) = ![x,y,z,t] := by
      funext i
      fin_cases i
      · exact eX
      · exact eY
      · exact eZ
      · exact eV
    rw [hh,he]
  have hρ : ρ 1≤1 := (doubleRootSeminorm_one _ _ _ _ _ _ _ _ _ _).trans_le hμ
  have hρof (q : FullGraphBase) : ρ (f q)=μ q := doubleRootSeminorm_of _ _ _ _ _ _ _ _ _ _ q
  have hρX : ρ X≤M := (hρof graphX).le.trans (hGX.le.trans
    ((le_add_of_nonneg_right hW.le).trans hmR))
  have hρY : ρ Y≤M := by
    change doubleRootSeminorm μ T hT hμ 2 (by decide) a b ha hb (doubleFirst 2 a b)≤M
    rw [doubleRootSeminorm_first _ _ _ _ _ (by decide)]
    exact (mul_le_of_le_one_left hT hμ).trans hmT
  have hρV : ρ V≤M := by
    change doubleRootSeminorm μ T hT hμ 2 (by decide) a b ha hb (doubleSecond 2 a b)≤M
    rw [doubleRootSeminorm_second _ _ _ _ _ (by decide)]
    exact (mul_le_of_le_one_left hT hμ).trans hmT
  have hρZ : ρ Z≤M := by
    have he : Z=f (graphX+graphW) := (map_add f _ _).symm
    rw [he,hρof]
    exact hGXY.trans hmR
  have hρC (i : ℤ) : ρ (i:D)≤|(i:ℝ)| := by
    rw [←map_intCast f i,hρof,graphMass_int]
  have hρQ : ρ Q≤columnMass (freeColumnNumerator w)*M^(A+B) := by
    apply evalFour_mass_bound ρ M hM hρ hρC
    · intro i
      fin_cases i
      · exact hρX
      · exact hρY
      · exact hρZ
      · exact hρV
    · exact column_mass_degree w
  have hρsub : ρ (V-Y)≤2*M := by
    have hh := map_add_le_add ρ V (-Y)
    simp only [←sub_eq_add_neg,map_neg_eq_map] at hh
    exact hh.trans (by linarith only [hρV,hρY])
  have hρU : ρ U≤(2*M)^m :=
    (map_pow_le_pow' hρ _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hρsub _)
  have hρUQ : ρ (U*Q)≤(2*M)^m*(columnMass (freeColumnNumerator w)*M^(A+B)) :=
    (map_mul_le_mul ρ _ _).trans (mul_le_mul hρU hρQ (apply_nonneg _ _) (by positivity))
  have h := real_full_graph_via_quotient_mass ρ r s hr hs J m E hE W U Q hdiv
    (W₀^m) _ (pow_pos hW _) hshift hρUQ
    (by rwa [eW]) (by rw [eU,map_pow,map_pow]; exact pow_ne_zero _ hU) (by rwa [eQ])
    (by simpa only [eQ] using hPmin)
  simpa only [eW,eU,eQ,map_pow,norm_pow] using h
end DotFaltArchRootMass
end

-- FaltGraphSaturationAffineSecond
section
open Polynomial
namespace DotFaltGraphSaturation
noncomputable section
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1000000 in
theorem auxiliary_second_pivot_nilpotent {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : S) (hL : y^2 = x^(2*g+1)+(c:S))
    (hR : t^2 = z^(2*g+1)+(c:S)) (hw : (t+y)^m = 0) :
    (secantSum (2*g+1) x z)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) = 0 := by
  let X₀ := baseX ℤ m
  let W₀ := baseW ℤ m
  let a := X₀^2 - (c:GraphBase ℤ m)
  let b := (W₀-X₀)^2 - (c:GraphBase ℤ m)
  let D := GraphBoth ℤ m (2*g+1) a b
  let ψ : GraphBase ℤ m →+* GraphBase ℚ m := baseMap (Int.castRingHom ℚ) m
  let K := GraphBoth ℚ m (2*g+1) (ψ a) (ψ b)
  let F : D →+* K := bothMap m (2*g+1) a b ψ
  have hF : Function.Injective F := bothMap_inj m (2*g+1) (by omega) a b ψ
    (baseMap_inj _ Rat.intCast_injective m)
  let X : D := bothOf m (2*g+1) a b X₀
  let W : D := bothOf m (2*g+1) a b W₀
  let Y : D := bothFirst m (2*g+1) a b
  let T : D := bothSecond m (2*g+1) a b
  let N : D := evalFour (![Y,X,T,W-X] : Fin 4 → D) (freeColumnNumerator v)
  let C' : D := secantSum (2*g+1) Y T
  have hY : Y^(2*g+1) = X^2-(c:D) := by
    dsimp [Y]
    rw [bothFirst_pow]
    simp only [a,map_sub,map_pow,map_intCast,X]
  have hT : T^(2*g+1) = (W-X)^2-(c:D) := by
    dsimp [T]
    rw [bothSecond_pow]
    simp only [b,map_sub,map_pow,map_intCast,X,W]
  have hyD : X^2 = Y^(2*g+1)+(c:D) := by linear_combination -hY
  have htD : (W-X)^2 = T^(2*g+1)+(c:D) := by linear_combination -hT
  have hyK : (F X)^2 = (F Y)^(2*g+1)+algebraMap ℚ K (c:ℚ) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg F hyD
  have htK : (F (W-X))^2 = (F T)^(2*g+1)+algebraMap ℚ K (c:ℚ) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg F htD
  have hmem := raw_auxiliary_graph_membership (c:ℚ) v m hN
    (![F Y,F X,F T,F (W-X)] : Fin 4 → K) hyK htK
  have hcomp : F N = evalFour (![F Y,F X,F T,F (W-X)] : Fin 4 → K)
      (freeColumnNumerator v) := by
    have hmap := DFunLike.congr_fun (evalFour_comp F (![Y,X,T,W-X] : Fin 4 → D))
      (freeColumnNumerator v)
    change F N = evalFour (fun i => F ((![Y,X,T,W-X] : Fin 4 → D) i)) _ at hmap
    have hv : (fun i => F ((![Y,X,T,W-X] : Fin 4 → D) i)) = ![F Y,F X,F T,F (W-X)] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv] at hmap
  have hdiff : F (W-X) + F X = F W := calc
    _ = (F W - F X) + F X := congrArg (fun u : K => u+F X) (F.map_sub W X)
    _ = _ := by abel
  have hcK : F C' = secantSum (2*g+1) (F Y) (F T) := by
    simp [C',secantSum]
  have hb : F W ∣ F C' * F (T-Y) := by
    have hsec := secant_identity (2*g+1) (algebraMap ℚ K (c:ℚ))
      (F Y) (F X) (F T) (F (W-X)) hyK htK
    refine ⟨F (W-X)-F X, ?_⟩
    calc
      _ = secantSum (2*g+1) (F Y) (F T) * (F T-F Y) :=
        congrArg₂ (fun s t : K => s*t) hcK (F.map_sub T Y)
      _ = (F (W-X)-F X) * (F (W-X)+F X) := hsec.symm
      _ = _ := (congrArg (fun u : K => (F (W-X)-F X) * u) hdiff).trans (mul_comm _ _)
  have hn : F N ∈ (Ideal.span ({F W,F (T-Y)} : Set K))^m := by
    change evalFour (![F Y,F X,F T,F (W-X)] : Fin 4 → K) (freeColumnNumerator v) ∈
      (Ideal.span ({F T-F Y,F (W-X)+F X} : Set K))^m at hmem
    have h' : F N ∈ (Ideal.span ({F (T-Y),F W} : Set K))^m := by
      simpa only [← hcomp,hdiff, ← F.map_sub T Y] using hmem
    simpa only [Set.pair_comm (F (T-Y)) (F W)] using h'
  have hz := pivot_nilpotent_descent F hF W (T-Y) C' N m
    (bothW_pow m (2*g+1) a b) hb hn
  let E₀ : GraphBase ℤ m →+* S :=
    truncLift (Polynomial.eval₂RingHom (Int.castRingHom S) y) (t+y) m hw
  have hx : E₀ X₀ = y := by simp [E₀,X₀,baseX,truncLift]
  have hww : E₀ W₀ = t+y := by simp [E₀,W₀,baseW,truncLift]
  have ha : x^(2*g+1) = E₀ a := by
    simp only [a,map_sub,map_pow,map_intCast,hx]
    linear_combination -hL
  have hbb : z^(2*g+1) = E₀ b := by
    have he : t+y-y=t := by abel
    simp only [b,map_sub,map_pow,map_intCast,hx,hww,he]
    linear_combination -hR
  let E : D →+* S := bothLift m (2*g+1) a b E₀ x z ha hbb
  have hx' : E X = y := (bothLift_of m (2*g+1) a b E₀ x z ha hbb X₀).trans hx
  have hw' : E W = t+y := (bothLift_of m (2*g+1) a b E₀ x z ha hbb W₀).trans hww
  have hy' : E Y = x := bothLift_first ..
  have ht' : E T = z := bothLift_second ..
  have hcS : E C' = secantSum (2*g+1) x z := by simp [C',secantSum,hy',ht']
  have hcomp' : E N = evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) := by
    have hmap := DFunLike.congr_fun (evalFour_comp E (![Y,X,T,W-X] : Fin 4 → D))
      (freeColumnNumerator v)
    change E N = evalFour (fun i => E ((![Y,X,T,W-X] : Fin 4 → D) i)) _ at hmap
    have hv : (fun i => E ((![Y,X,T,W-X] : Fin 4 → D) i)) = ![x,y,z,t] := by
      funext i
      fin_cases i
      · exact hy'
      · exact hx'
      · exact ht'
      · change E (W-X) = t
        rw [map_sub,hw',hx']
        abel
    rwa [hv] at hmap
  simpa only [map_mul,map_pow,map_zero,hcS,hcomp'] using congrArg E hz
end
end DotFaltGraphSaturation
end

-- FaltGraphSaturationAffineSecondDvd
section
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S]
theorem auxiliary_second_pivot_dvd {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : S) (hL : y^2 = x^(2*g+1)+(c:S))
    (hR : t^2 = z^(2*g+1)+(c:S)) :
    (t+y)^m ∣ (secantSum (2*g+1) x z)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v) := by
  let I : Ideal S := Ideal.span ({(t+y)^m} : Set S)
  let f := Ideal.Quotient.mk I
  have hw : (f t+f y)^m = 0 := by
    rw [←map_add, ←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h := auxiliary_second_pivot_nilpotent c v m hN (f x) (f y) (f z) (f t)
    (by simpa only [map_pow,map_add,map_intCast] using congrArg f hL)
    (by simpa only [map_pow,map_add,map_intCast] using congrArg f hR) hw
  have he := DFunLike.congr_fun (evalFour_comp f (![x,y,z,t] : Fin 4 → S))
    (freeColumnNumerator v)
  change f (evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v)) =
    evalFour (fun i => f ((![x,y,z,t] : Fin 4 → S) i)) (freeColumnNumerator v) at he
  have ht : (fun i => f ((![x,y,z,t] : Fin 4 → S) i)) = ![f x,f y,f z,f t] := by
    funext i
    fin_cases i <;> rfl
  rw [ht] at he
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f ((secantSum (2*g+1) x z)^m * evalFour (![x,y,z,t] : Fin 4 → S) (freeColumnNumerator v)) = 0
  have hs : f (secantSum (2*g+1) x z) = secantSum (2*g+1) (f x) (f z) := by simp [secantSum]
  rw [map_mul, map_pow, hs, he]
  exact h
end DotFaltGraphSaturation
end

-- FaltArchCompactSecondPivot
section
namespace DotFaltArchRootMass
open scoped BigOperators
open Polynomial DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet
open DotFaltActualAntidiagonal DotFaltAuxiliarySection MvPowerSeries
set_option maxHeartbeats 2000000 in
private theorem seminorm_secant_bound {R : Type*} [CommRing R]
    (ν : RingSeminorm R) (M : ℝ) (hM : 1≤M) (hν : ν 1≤1)
    (d : ℕ) (x z : R) (hx : ν x≤M) (hz : ν z≤M) :
    ν (secantSum d x z)≤(d:ℝ)*M^(d-1) := by
  classical
  have hSum (s : Finset ℕ) (f : ℕ → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
  unfold secantSum
  refine (hSum _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range d, M^(d-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hE : i+(d-1-i)=d-1 := by have := Finset.mem_range.mp hi; omega
      have h₁ := (map_pow_le_pow' hν z i).trans (pow_le_pow_left₀ (apply_nonneg _ _) hz _)
      have h₂ := (map_pow_le_pow' hν x (d-1-i)).trans (pow_le_pow_left₀ (apply_nonneg _ _) hx _)
      have h := (map_mul_le_mul ν _ _).trans (mul_le_mul h₁ h₂ (apply_nonneg _ _)
        (pow_nonneg (zero_le_one.trans hM) _))
      rwa [←pow_add,hE] at h
    _ = _ := by simp [nsmul_eq_mul]
set_option maxHeartbeats 2000000 in
theorem real_compact_second_pivot {g A B : ℕ}
    (hg : 0<g) (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (r s R₀ W₀ T M : ℝ) (hr : 0<r) (hs : 0<s)
    (hR : 0≤R₀) (hW : 0<W₀) (hT : 0≤T) (hM : 1≤M)
    (hmR : R₀+W₀≤M) (hmT : T≤M) (hcap : (R₀+W₀)^2+|(c:ℝ)|≤T^(2*g+1))
    (J : Fin 2 →₀ ℕ)
    (x y z t : PowerSeries (PowerSeries ℝ))
    (hy : y^2=x^(2*g+1)+(c:PowerSeries (PowerSeries ℝ)))
    (ht : t^2=z^(2*g+1)+(c:PowerSeries (PowerSeries ℝ)))
    (hx : realRectMass r s hr.le hs.le (J 0) (J 1) y≤R₀)
    (hw0 : realRectMass r s hr.le hs.le (J 0) (J 1) (t+y)≤W₀)
    (hY : realRectMass r s hr.le hs.le (J 0) (J 1) x≤T)
    (hZ : realRectMass r s hr.le hs.le (J 0) (J 1) z≤T)
    (hτ : constantCoeff (flattenTwo (t+y))≠0)
    (hU : constantCoeff (flattenTwo (secantSum (2*g+1) x z))≠0)
    (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=flattenTwo (evalFour (![x,y,z,t] : Fin 4 → _) (freeColumnNumerator w)))
    (hPne : coeff J P≠0) (hPmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    ‖constantCoeff (flattenTwo (secantSum (2*g+1) x z))‖^m*‖coeff J P‖*(r^(J 0)*s^(J 1)) ≤
      ‖constantCoeff (flattenTwo (t+y))‖^m*
        ((((2*g+1:ℕ):ℝ)*M^(2*g))^m*(columnMass (freeColumnNumerator w)*M^(A+B))/W₀^m) := by
  let μ := graphMass R₀ W₀ hR hW.le
  let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
  have hμ : μ 1≤1 := (graphMass_one _ _ _ _).le
  have hν : ν 1≤1 := (realRectMass_one _ _ _ _ _ _).le
  let k := 2*g+1
  have hk : 1<k := by dsimp [k]; omega
  let a : FullGraphBase := graphX^2-(c:FullGraphBase)
  let b : FullGraphBase := (graphW-graphX)^2-(c:FullGraphBase)
  have hGX : μ graphX=R₀ := graphMass_X _ _ _ _
  have hGW : μ graphW=W₀ := graphMass_W _ _ _ _
  have hGXY : μ (graphW-graphX) ≤ R₀+W₀ := by
    have hh := map_add_le_add μ graphW (-graphX)
    simp only [←sub_eq_add_neg,map_neg_eq_map,hGX,hGW] at hh
    exact hh.trans (le_of_eq (add_comm _ _))
  have hconst : μ (c:FullGraphBase)=|(c:ℝ)| := graphMass_int _ _ _ _ _
  have ha : μ a≤T^k := by
    have hX : μ graphX≤R₀+W₀ := hGX.le.trans (le_add_of_nonneg_right hW.le)
    have hc' := map_add_le_add μ (graphX^2) (-(c:FullGraphBase))
    simp only [←sub_eq_add_neg,map_neg_eq_map,hconst] at hc'
    exact hc'.trans
      ((add_le_add ((map_pow_le_pow' hμ _ _).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hX 2)) (le_refl _)).trans hcap)
  have hb : μ b≤T^k := by
    have hc' := map_add_le_add μ ((graphW-graphX)^2) (-(c:FullGraphBase))
    simp only [←sub_eq_add_neg,map_neg_eq_map,hconst] at hc'
    exact hc'.trans
      ((add_le_add ((map_pow_le_pow' hμ _ _).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hGXY 2)) (le_refl _)).trans hcap)
  let D := DoubleRoot FullGraphBase k a b
  let ρ := doubleRootSeminorm μ T hT hμ k (by omega) a b ha hb
  let f := doubleOf k a b
  let Y : D := f graphX
  let W : D := f graphW
  let X : D := doubleFirst k a b
  let Z : D := doubleSecond k a b
  let V : D := W-Y
  have hY' : Y^2=X^(2*g+1)+(c:D) := by
    have h := doubleFirst_pow k a b
    change X^k=f a at h
    have hh : X^k=Y^2-(c:D) := by simpa only [a,map_sub,map_pow,map_intCast,Y] using h
    change Y^2=X^k+(c:D)
    linear_combination -hh
  have hV' : V^2=Z^(2*g+1)+(c:D) := by
    have h := doubleSecond_pow k a b
    change Z^k=f b at h
    have hh : Z^k=V^2-(c:D) := by simpa only [b,map_sub,map_pow,map_intCast,Y,W,V] using h
    change V^2=Z^k+(c:D)
    linear_combination -hh
  let Q : D := evalFour (![X,Y,Z,V] : Fin 4 → D) (freeColumnNumerator w)
  let U : D := (secantSum (2*g+1) X Z)^m
  have hdiv : W^m ∣ U*Q := by
    have h := auxiliary_second_pivot_dvd c w m hN X Y Z V hY' hV'
    simpa only [V,sub_add_cancel,U,Q] using h
  have hshift (q : D) : ρ (W^m*q) = W₀^m*ρ q := by
    change ρ ((f graphW)^m*q)=_
    rw [←map_pow]
    exact doubleRootSeminorm_shift μ T hT hμ k (by omega) a b ha hb _
      (graphW^m) (graphMass_shift R₀ W₀ hR hW.le m) q
  let e : ℝ →+* PowerSeries (PowerSeries ℝ) := PowerSeries.C.comp PowerSeries.C
  have hEconst (u : ℝ) : ν (e u)≤|u| := by
    have heq : ν (e u)=|(u:ℝ)| := by
      change realRectMass r s hr.le hs.le (J 0) (J 1) (PowerSeries.C (PowerSeries.C u))=_
      unfold realRectMass
      rw [finiteSeriesSeminorm_C]
      unfold realInnerMass
      rw [finiteSeriesSeminorm_C]
      exact Real.norm_eq_abs _
    exact heq.le
  let E₀ := graphEval e y (t+y)
  have hY₀ : E₀ graphX=y := graphEval_X _ _ _
  have hW₀ : E₀ graphW=t+y := graphEval_W _ _ _
  have ht₀ : E₀ (graphW-graphX)=t := by rw [map_sub,hY₀,hW₀]; abel
  have ha₀ : x^k=E₀ a := by
    rw [show E₀ a=y^2-(c:PowerSeries (PowerSeries ℝ)) by simp [a,hY₀]]
    change x^(2*g+1)=_
    linear_combination -hy
  have hb₀ : z^k=E₀ b := by
    have he : E₀ b=t^2-(c:PowerSeries (PowerSeries ℝ)) := by
      simp only [b,map_sub,map_pow,map_intCast,ht₀]
    rw [he]
    change z^(2*g+1)=_
    linear_combination -ht
  let E : D →+* PowerSeries (PowerSeries ℝ) := doubleLift k a b E₀ x z ha₀ hb₀
  have hE (q : D) : ν (E q)≤ρ q := doubleRootSeminorm_eval μ ν T hT hμ hν k (by omega)
    a b ha hb E₀ (graphMass_eval ν hν R₀ W₀ hR hW.le e hEconst y (t+y) hx hw0) x z ha₀ hb₀ hY hZ q
  have eY : E Y=y := (doubleLift_of ..).trans hY₀
  have eW : E W=t+y := (doubleLift_of ..).trans hW₀
  have eX : E X=x := doubleLift_first ..
  have eZ : E Z=z := doubleLift_second ..
  have eV : E V=t := by
    rw [show E V=E W-E Y from map_sub E W Y,eY,eW]
    abel
  have eU : E U=(secantSum (2*g+1) x z)^m := by simp [U,secantSum,eX,eZ]
  have eQ : flattenTwo (E Q)=P := by
    rw [hP]
    have hh := DFunLike.congr_fun (evalFour_comp E (![X,Y,Z,V] : Fin 4 → D)) (freeColumnNumerator w)
    change E Q = evalFour (fun i => E ((![X,Y,Z,V] : Fin 4 → D) i)) _ at hh
    have he : (fun i => E ((![X,Y,Z,V] : Fin 4 → D) i)) = ![x,y,z,t] := by
      funext i
      fin_cases i
      · exact eX
      · exact eY
      · exact eZ
      · exact eV
    rw [hh,he]
  have hρ : ρ 1≤1 := (doubleRootSeminorm_one _ _ _ _ _ _ _ _ _ _).trans_le hμ
  have hρof (q : FullGraphBase) : ρ (f q)=μ q := doubleRootSeminorm_of _ _ _ _ _ _ _ _ _ _ q
  have hρY : ρ Y≤M := (hρof graphX).le.trans (hGX.le.trans
    ((le_add_of_nonneg_right hW.le).trans hmR))
  have hρX : ρ X≤M := by
    change doubleRootSeminorm μ T hT hμ k (by omega) a b ha hb (doubleFirst k a b)≤M
    rw [doubleRootSeminorm_first _ _ _ _ _ hk]
    exact (mul_le_of_le_one_left hT hμ).trans hmT
  have hρZ : ρ Z≤M := by
    change doubleRootSeminorm μ T hT hμ k (by omega) a b ha hb (doubleSecond k a b)≤M
    rw [doubleRootSeminorm_second _ _ _ _ _ hk]
    exact (mul_le_of_le_one_left hT hμ).trans hmT
  have hρV : ρ V≤M := by
    have he : V=f (graphW-graphX) := (map_sub f _ _).symm
    rw [he,hρof]
    exact hGXY.trans hmR
  have hρC (i : ℤ) : ρ (i:D)≤|(i:ℝ)| := by
    rw [←map_intCast f i,hρof,graphMass_int]
  have hρQ : ρ Q≤columnMass (freeColumnNumerator w)*M^(A+B) := by
    apply evalFour_mass_bound ρ M hM hρ hρC
    · intro i
      fin_cases i
      · exact hρX
      · exact hρY
      · exact hρZ
      · exact hρV
    · exact column_mass_degree w
  have hρsec : ρ (secantSum (2*g+1) X Z)≤((2*g+1:ℕ):ℝ)*M^(2*g) :=
    by simpa only [Nat.add_sub_cancel] using seminorm_secant_bound ρ M hM hρ (2*g+1) X Z hρX hρZ
  have hρU : ρ U≤(((2*g+1:ℕ):ℝ)*M^(2*g))^m :=
    (map_pow_le_pow' hρ _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hρsec _)
  have hρUQ : ρ (U*Q)≤(((2*g+1:ℕ):ℝ)*M^(2*g))^m*(columnMass (freeColumnNumerator w)*M^(A+B)) :=
    (map_mul_le_mul ρ _ _).trans (mul_le_mul hρU hρQ (apply_nonneg _ _) (by positivity))
  have h := real_full_graph_via_quotient_mass ρ r s hr hs J m E hE W U Q hdiv
    (W₀^m) _ (pow_pos hW _) hshift hρUQ
    (by rwa [eW]) (by rw [eU,map_pow,map_pow]; exact pow_ne_zero _ hU) (by rwa [eQ])
    (by simpa only [eQ] using hPmin)
  simpa only [eW,eU,eQ,map_pow,norm_pow] using h
end DotFaltArchRootMass
end

-- FaltArchSecantLipschitzDraft
section
open scoped BigOperators
namespace DotFaltArchSecant
open DotFaltAuxiliarySection
theorem secant_abs_bound (n : ℕ) (R x z : ℝ) (hR : 0 ≤ R)
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    |secantSum n z x| ≤ (n:ℝ)*R^(n-1) := by
  unfold secantSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, R^(n-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [abs_mul, abs_pow, abs_pow]
      calc
        _ ≤ R^i * R^(n-1-i) := mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg x) hx _)
          (pow_le_pow_left₀ (abs_nonneg z) hz _)
          (pow_nonneg (abs_nonneg z) _) (pow_nonneg hR _)
        _ = R^(n-1) := by rw [← pow_add, show i+(n-1-i)=n-1 by omega]
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem secant_lipschitz_diagonal (d : ℕ) (R x z : ℝ) (hR : 1 ≤ R)
    (hx : |x| ≤ R) (hz : |z| ≤ R) :
    |secantSum d z x - (d:ℝ)*z^(d-1)| ≤
      (d:ℝ)^2*R^d*|x-z| := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hsum : secantSum d z x - (d:ℝ)*z^(d-1) =
      ∑ i ∈ Finset.range d, (x^i-z^i)*z^(d-1-i) := by
    have hc : (∑ _ ∈ Finset.range d, z^(d-1)) = (d:ℝ)*z^(d-1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold secantSum
    rw [← hc, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [sub_mul, ← pow_add, show i+(d-1-i)=d-1 by omega]
  rw [hsum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range d, (d:ℝ)*R^d*|x-z| := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hiR : (i:ℝ) ≤ d := by exact_mod_cast hi'.le
      rw [← power_difference i x z, abs_mul, abs_mul, abs_pow]
      calc
        _ ≤ (((i:ℝ)*R^(i-1))*|x-z|)*R^(d-1-i) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (secant_abs_bound i R z x hR₀ hz hx) (abs_nonneg _)
          · exact pow_le_pow_left₀ (abs_nonneg _) hz _
          · exact pow_nonneg (abs_nonneg _) _
          · positivity
        _ = (i:ℝ)*R^(i-1+(d-1-i))*|x-z| := by rw [pow_add]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul hiR (pow_le_pow_right₀ hR (by omega))
            (pow_nonneg hR₀ _) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
theorem compact_fourWay_lower (d : ℕ) (hd : 0 < d) (R M c x y a b : ℝ)
    (hR : 1 ≤ R) (hx : |x| ≤ R) (ha : |a| ≤ R) (hy : |y| ≤ M)
    (hcurve : y^2=x^d+c) :
    let S := secantSum d x a
    let D := (d:ℝ)^2*R^d
    let U := max |a-x| (max |b-y| (max |b+y| |S|))
    |2*(d:ℝ)*c| ≤ (2*(d:ℝ)*M + 2*R*(1+D))*U := by
  intro S D U
  have hT : |a-x| ≤ U := le_max_left _ _
  have hS : |S| ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hV : |b+y| ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hW : |b-y| ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hd₀ : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) (pow_nonneg hR₀ _)
  have hM : 0 ≤ M := (abs_nonneg y).trans hy
  have hL : |S-(d:ℝ)*x^(d-1)| ≤ D*U := by
    apply (show |S-(d:ℝ)*x^(d-1)| ≤ D*|a-x| from ?_).trans
      (mul_le_mul_of_nonneg_left hT hD)
    exact secant_lipschitz_diagonal d R a x hR ha hx
  have hF : |(d:ℝ)*x^(d-1)| ≤ (1+D)*U := by
    have ht := abs_add_le S (-(S-(d:ℝ)*x^(d-1)))
    rw [show S+(-(S-(d:ℝ)*x^(d-1)))=(d:ℝ)*x^(d-1) by ring, abs_neg] at ht
    nlinarith only [ht,hL,hS]
  have hY : |2*y| ≤ 2*U := by
    have ht := abs_add_le (b+y) (-(b-y))
    rw [show (b+y)+(-(b-y))=2*y by ring, abs_neg] at ht
    linarith only [ht,hV,hW]
  have hp : x^d = x*x^(d-1) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ, Nat.succ_sub_one, mul_comm]
  have hbez : 2*(d:ℝ)*c =
      ((d:ℝ)*y)*(2*y) - (2*x)*((d:ℝ)*x^(d-1)) := by
    calc
      _ = 2*(d:ℝ)*y^2 - 2*(d:ℝ)*x^d := by linear_combination (-2*(d:ℝ))*hcurve
      _ = _ := by rw [hp]; ring
  have hsum : |2*(d:ℝ)*c| ≤ |(d:ℝ)*y| * |2*y| + |2*x| * |(d:ℝ)*x^(d-1)| := by
    rw [hbez, sub_eq_add_neg]
    have h := abs_add_le (((d:ℝ)*y)*(2*y)) (-((2*x)*((d:ℝ)*x^(d-1))))
    simpa only [abs_neg, abs_mul] using h
  have hdY : |(d:ℝ)*y| ≤ (d:ℝ)*M := by
    rw [abs_mul, abs_of_nonneg hd₀]
    exact mul_le_mul_of_nonneg_left hy hd₀
  have h2X : |2*x| ≤ 2*R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hx (by norm_num)
  calc
    _ ≤ _ := hsum
    _ ≤ ((d:ℝ)*M)*(2*U) + (2*R)*((1+D)*U) := add_le_add (mul_le_mul hdY hY (abs_nonneg _) (mul_nonneg hd₀ hM))
        (mul_le_mul h2X hF (abs_nonneg _) (mul_nonneg (by norm_num) hR₀))
    _ = _ := by ring
end DotFaltArchSecant
end

-- FaltArchCompactChoosePivot
section
namespace DotFaltArchSecant
open DotFaltAuxiliarySection
theorem compact_choose_pivot (d : ℕ) (hd : 0<d) (R M c x y z t : ℝ)
    (hR : 1≤R) (hx : |x|≤R) (hz : |z|≤R) (hy : |y|≤M)
    (hc : c≠0) (hcurve : y^2=x^d+c) :
    let D := (d:ℝ)^2*R^d
    let K := 2*(d:ℝ)*M+2*R*(1+D)
    let ε := |2*(d:ℝ)*c|/K
    0<ε ∧
    (ε≤max |z-x| |t+y| ∨ ε≤|t-y| ∨ ε≤|secantSum d x z|) := by
  intro D K ε
  have hM : 0≤M := (abs_nonneg _).trans hy
  have hK : 0<K := by dsimp [K,D]; positivity
  have hdc : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hpos : 0<ε := div_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hdc) hc)) hK
  refine ⟨hpos,?_⟩
  have h := compact_fourWay_lower d hd R M c x y z t hR hx hz hy hcurve
  change |2*(d:ℝ)*c|≤K*max |z-x| (max |t-y| (max |t+y| |secantSum d x z|)) at h
  have h' : ε≤max |z-x| (max |t-y| (max |t+y| |secantSum d x z|)) := by
    dsimp [ε]
    rw [div_le_iff₀ hK]
    exact h.trans_eq (mul_comm _ _)
  simp only [le_max_iff] at h' ⊢
  tauto
end DotFaltArchSecant
end

-- FaltPowerSeriesMassSubstitution
section
namespace DotFaltPowerSeriesMass
open PowerSeries
variable {R : Type*} [NormedField R]
theorem subst_bound (r : ℝ) (hr : 0 < r) (F U : PowerSeries R)
    (hU₀ : constantCoeff U = 0) (hU : FiniteMass r U)
    (hF : Summable (fun n : ℕ => ‖coeff n F‖ * (mass r U)^n)) :
    FiniteMass r (F.subst U) ∧ mass r (F.subst U) ≤
      ∑' n : ℕ, ‖coeff n F‖ * (mass r U)^n := by
  let a (n : ℕ) : ℝ := ‖coeff n F‖
  let g (p : ℕ × ℕ) : ℝ := a p.1 * weightedTerm r (U^p.1) p.2
  have hg₀ : 0 ≤ g := fun p => mul_nonneg (norm_nonneg _) (weightedTerm_nonneg hr.le _ _)
  have hgrow (n : ℕ) : Summable (fun k => g (n,k)) := by
    have H : Summable (weightedTerm r (U^n)) := (pow_bound hr.le U hU n).1
    change Summable (fun k => a n * weightedTerm r (U^n) k)
    exact H.mul_left (a n)
  have hgrow_le (n : ℕ) : (∑' k, g (n,k)) ≤ a n * (mass r U)^n := by
    change (∑' k, a n * weightedTerm r (U^n) k) ≤ _
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (pow_bound hr.le U hU n).2 (norm_nonneg _)
  have hgs : Summable (fun n => ∑' k, g (n,k)) :=
    hF.of_nonneg_of_le (fun n => tsum_nonneg (fun k => hg₀ (n,k))) hgrow_le
  have hg : Summable g := (summable_prod_of_nonneg hg₀).mpr ⟨hgrow,hgs⟩
  have hgcol (k : ℕ) : Summable (fun n => g (n,k)) := hg.prod_symm.prod_factor k
  have hgcs : Summable (fun k => ∑' n, g (n,k)) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => g (p.2,p.1))
      (fun p => hg₀ (p.2,p.1))).mp hg.prod_symm |>.2
  have hcomm : (∑' k, ∑' n, g (n,k)) = ∑' n, ∑' k, g (n,k) := hg.tsum_comm
  have hsubst := PowerSeries.HasSubst.of_constantCoeff_zero hU₀
  have hle : ∀ k, weightedTerm r (F.subst U) k ≤ ∑' n, g (n,k) := by
    intro k
    let s (n : ℕ) : R := coeff n F • coeff k (U^n)
    have hnorm (n : ℕ) : ‖s n‖ * r^k = g (n,k) := by
      simp only [s,g,a,weightedTerm,smul_eq_mul,norm_mul]
      ring
    have hh : Summable (fun n => ‖s n‖ * r^k) := by
      simpa only [hnorm] using hgcol k
    have hs : Summable (fun n => ‖s n‖) :=
      (summable_mul_right_iff (pow_ne_zero _ hr.ne')).mp hh
    have H : coeff k (F.subst U) = ∑' n, s n := by
      rw [PowerSeries.coeff_subst' hsubst,tsum_eq_finsum (PowerSeries.coeff_subst_finite' hsubst F k)]
    unfold weightedTerm
    rw [H,← tsum_congr hnorm,tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (pow_nonneg hr.le _)
  have hS : Summable (weightedTerm r (F.subst U)) :=
    hgcs.of_nonneg_of_le (weightedTerm_nonneg hr.le _) hle
  refine ⟨hS,?_⟩
  unfold mass
  exact (hS.tsum_le_tsum hle hgcs).trans (hcomm.trans_le (hgs.tsum_le_tsum hgrow_le hF))
end DotFaltPowerSeriesMass
end

-- FaltRealCompactJetMass
section
namespace DotFaltPowerSeriesMass
open PowerSeries DotFaltIntegralJet DotFaltAuxiliarySection
open scoped BigOperators
variable {K : Type*} [NormedField K]
theorem secant_mass_bound {r M : ℝ} (hr : 0≤r) (hM : 0≤M) (d : ℕ)
    (F G : PowerSeries K) (hF : FiniteMass r F) (hG : FiniteMass r G)
    (hf : mass r F ≤ M) (hg : mass r G ≤ M) :
    FiniteMass r (secantSum d F G) ∧ mass r (secantSum d F G) ≤ d*M^(d-1) := by
  unfold secantSum
  have hterm (i : ℕ) := mul_bound hr _ _ (pow_bound hr G hG i).1 (pow_bound hr F hF (d-1-i)).1
  obtain ⟨hS,h⟩ := sum_bound hr (Finset.range d) (fun i => G^i*F^(d-1-i))
    (fun i _ => (hterm i).1)
  refine ⟨hS,h.trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ Finset.range d, M^(d-1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤d-1 := by have := Finset.mem_range.mp hi; omega
      have H1 := (pow_bound hr G hG i).2.trans
        (pow_le_pow_left₀ (mass_nonneg hr G) hg i)
      have H2 := (pow_bound hr F hF (d-1-i)).2.trans
        (pow_le_pow_left₀ (mass_nonneg hr F) hf (d-1-i))
      have hmul := mul_le_mul H1 H2 (mass_nonneg hr _) (pow_nonneg hM _)
      have h₁ := (hterm i).2.trans hmul
      rwa [←pow_add,Nat.add_sub_of_le hi'] at h₁
    _ = _ := by simp [nsmul_eq_mul]
theorem compact_jetX_mass (r x y M : ℝ) (hr : 0≤r)
    (h : |x|+4*y^2*r≤M) :
    FiniteMass r (jetX x y) ∧ mass r (jetX x y) ≤ M := by
  have hC := finiteMass_C r (4*y^2)
  have hX := finiteMass_X (R:=ℝ) r
  obtain ⟨hP,hp⟩ := mul_bound hr _ _ hC.1 hX.1
  obtain ⟨hA,ha⟩ := add_bound hr _ _ (finiteMass_C r x).1 hP
  refine ⟨hA,ha.trans ?_⟩
  rw [(finiteMass_C r x).2,Real.norm_eq_abs]
  have hp' : mass r (C (4*y^2)*X : PowerSeries ℝ) ≤ 4*y^2*r := by
    rw [hC.2,hX.2,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hp
    exact hp
  linarith
theorem compact_jetInput_mass (d : ℕ) (r x y M : ℝ) (hr : 0≤r) (hM : 0≤M)
    (hx : |x|+4*y^2*r≤M) :
    FiniteMass r (jetInput d x y) ∧ mass r (jetInput d x y) ≤ r*d*M^(d-1) := by
  have hex := compact_jetX_mass r x y M hr hx
  have hxC : mass r (C x) ≤ M := by
    rw [(finiteMass_C r x).2,Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (by positivity : 0≤4*y^2*r)).trans hx
  obtain ⟨hS,hs⟩ := secant_mass_bound hr hM d _ _ hex.1 (finiteMass_C r x).1 hex.2 hxC
  obtain ⟨hP,hp⟩ := mul_bound hr _ _ (finiteMass_X (R:=ℝ) r).1 hS
  refine ⟨hP,hp.trans ?_⟩
  rw [(finiteMass_X (R:=ℝ) r).2,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hr
theorem real_signed_root_mass (r : ℝ) (hr : 0≤r) (hr' : r≤1/8) :
    FiniteMass r (signedCatalanRoot : PowerSeries ℝ) ∧
      mass r (signedCatalanRoot : PowerSeries ℝ)≤2 := by
  have hcoef (n : ℕ) : ‖coeff n (signedCatalanRoot : PowerSeries ℝ)‖ ≤ (4:ℝ)^n := by
    cases n with
    | zero => simp [coeff_signedCatalanRoot_zero]
    | succ n =>
      rw [coeff_signedCatalanRoot_succ,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one]
      have h : (catalan n:ℝ) ≤ (4:ℝ)^n := by
        exact_mod_cast catalan_le_exponential n
      simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0≤(catalan n:ℝ)), abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      rw [pow_succ]
      linarith only [h, pow_nonneg (by norm_num : (0:ℝ)≤4) n]
  have hbound (n : ℕ) : weightedTerm r (signedCatalanRoot : PowerSeries ℝ) n ≤ (1/2:ℝ)^n := by
    unfold weightedTerm
    refine (mul_le_mul_of_nonneg_right (hcoef n) (pow_nonneg hr _)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  have hF : FiniteMass r (signedCatalanRoot : PowerSeries ℝ) :=
    hg.summable.of_nonneg_of_le (weightedTerm_nonneg hr _) hbound
  refine ⟨hF, (hF.tsum_le_tsum hbound hg.summable).trans ?_⟩
  rw [hg.tsum_eq]
  norm_num
theorem compact_jetY_mass (d : ℕ) (r x y M : ℝ) (hr : 0<r) (hM : 0≤M)
    (hx : |x|+4*y^2*r≤M) (hb : r*d*M^(d-1)≤1/8) :
    FiniteMass r (jetY d x y) ∧ mass r (jetY d x y) ≤ 2*|y| := by
  let U := jetInput d x y
  obtain ⟨hU,hUm⟩ := compact_jetInput_mass d r x y M hr.le hM hx
  have hU₀ : constantCoeff U=0 := by simp [U,jetInput]
  have hF := real_signed_root_mass (mass r U) (mass_nonneg hr.le _) (hUm.trans hb)
  have hs := subst_bound r hr (signedCatalanRoot : PowerSeries ℝ) U hU₀ hU hF.1
  obtain ⟨hP,hp⟩ := mul_bound hr.le _ _ (finiteMass_C r y).1 hs.1
  refine ⟨hP,hp.trans ?_⟩
  rw [(finiteMass_C r y).2,Real.norm_eq_abs,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hs.2.trans hF.2) (abs_nonneg _)
end DotFaltPowerSeriesMass
end

-- FaltArchActualNestedMass
section
namespace DotFaltArchRootMass
open DotFaltPowerSeriesMass DotFaltIntegralJet DotFaltAuxiliarySection MvPowerSeries
noncomputable def actualNestedArcs (d : ℕ) (z : Fin 4 → ℝ) :
    Fin 4 → PowerSeries (PowerSeries ℝ) :=
  leftVariables d (rightVariables d z)
theorem actualNestedArcs_curve (d : ℕ) (c : ℤ) (z : Fin 4 → ℝ)
    (hL : (z 1)^2=(z 0)^d+(c:ℝ)) (hR : (z 3)^2=(z 2)^d+(c:ℝ)) :
    let f := actualNestedArcs d z
    (f 1)^2=(f 0)^d+(c:PowerSeries (PowerSeries ℝ)) ∧
    (f 3)^2=(f 2)^d+(c:PowerSeries (PowerSeries ℝ)) := by
  intro f
  have h₁ : (PowerSeries.C (z 1))^2=(PowerSeries.C (z 0))^d+(c:PowerSeries ℝ) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg (PowerSeries.C (R:=ℝ)) hL
  have h₂ := jet_curve d (c:PowerSeries ℝ) (PowerSeries.C (z 0)) (PowerSeries.C (z 1)) h₁
  have h₃ := jet_curve d (c:ℝ) (z 2) (z 3) hR
  constructor
  · change _ = _ at h₂
    simpa [f,actualNestedArcs,leftVariables,rightVariables,map_pow,map_add,map_intCast] using h₂
  · have hh := congrArg (PowerSeries.C (R:=PowerSeries ℝ)) h₃
    simpa [f,actualNestedArcs,leftVariables,rightVariables,map_pow,map_add,map_intCast] using hh
theorem actualNestedArcs_const (d : ℕ) (z : Fin 4 → ℝ) (i : Fin 4) :
    constantCoeff (flattenTwo (actualNestedArcs d z i))=z i := by
  fin_cases i <;> simp [actualNestedArcs,leftVariables,rightVariables,
    flattenTwo_constant,jetX_constant,jetY_constant]
theorem actualNestedArcs_mass (d : ℕ) (r H x y z t : ℝ) (hr : 0<r) (hH : 0≤H)
    (hyx : |x|+4*y^2*r≤H) (htz : |z|+4*t^2*r≤H)
    (hy : 2*|y|≤H) (ht : 2*|t|≤H) (hh : r*d*H^(d-1)≤1/8)
    (J : Fin 2 →₀ ℕ) (i : Fin 4) :
    realRectMass r r hr.le hr.le (J 0) (J 1)
      (actualNestedArcs d (![x,y,z,t] : Fin 4 → ℝ) i) ≤ H := by
  have h₀ := compact_jetX_mass r x y H hr.le hyx
  have h₁ := compact_jetY_mass d r x y H hr hH hyx hh
  have h₂ := compact_jetX_mass r z t H hr.le htz
  have h₃ := compact_jetY_mass d r z t H hr hH htz hh
  fin_cases i
  · change realRectMass r r hr.le hr.le (J 0) (J 1)
      (jetX (PowerSeries.C x) (PowerSeries.C y))≤H
    rw [←map_jetX,realRectMass_left]
    exact (truncMass_le_mass hr.le _ _ h₀.1).trans h₀.2
  · change realRectMass r r hr.le hr.le (J 0) (J 1)
      (jetY d (PowerSeries.C x) (PowerSeries.C y))≤H
    rw [←map_jetY,realRectMass_left]
    exact ((truncMass_le_mass hr.le _ _ h₁.1).trans h₁.2).trans hy
  · change realRectMass r r hr.le hr.le (J 0) (J 1)
      (PowerSeries.C (jetX z t))≤H
    rw [realRectMass_right]
    exact (truncMass_le_mass hr.le _ _ h₂.1).trans h₂.2
  · change realRectMass r r hr.le hr.le (J 0) (J 1)
      (PowerSeries.C (jetY d z t))≤H
    rw [realRectMass_right]
    exact ((truncMass_le_mass hr.le _ _ h₃.1).trans h₃.2).trans ht
end DotFaltArchRootMass
end

-- FaltArchActualCompactFullBound
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltRothLeadingCoefficient MvPowerSeries
set_option maxHeartbeats 2000000 in
private theorem compact_near_mass {ε δ S C A K W : ℝ} {m : ℕ}
    (hε : 0<ε) (hδ : 0≤δ) (hS : ε≤S) (hC : 0≤C)
    (hA : 0≤A) (hK : 0≤K) (hW : 1≤W)
    (h : S^m*K≤δ^m*(C^m*A/W^m)) :
    K≤(C*δ/ε)^m*A := by
  have hpow : ε^m*K≤S^m*K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hS _) hK
  have hWm : 1≤W^m := one_le_pow₀ hW
  have hh : δ^m*(C^m*A/W^m)≤(C*δ)^m*A := by
    have h0 : (C^m*A)/W^m ≤ C^m*A := div_le_self (by positivity) hWm
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h0 (pow_nonneg hδ _)).trans_eq (by ring)
  calc
    K ≤ ((C*δ)^m*A)/ε^m := (le_div_iff₀ (pow_pos hε _)).mpr
      (by rw [mul_comm K]; exact hpow.trans (h.trans hh))
    _ = _ := by rw [div_pow]; ring
set_option maxHeartbeats 2000000 in
theorem actual_real_compact_full_bound {g A B : ℕ} (hg : 0<g)
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℝ) (hxz : x≠z)
    (hy : y^2=x^(2*g+1)+(c:ℝ)) (ht : t^2=z^(2*g+1)+(c:ℝ))
    (r H M : ℝ) (hr : 0<r) (hH : 1≤H) (hM : 3*H≤M)
    (hcap₁ : (3*H)^(2*g+1)+|(c:ℝ)|≤M^2)
    (hcap₂ : (3*H)^2+|(c:ℝ)|≤M^(2*g+1))
    (hyx : |x|+4*y^2*r≤H) (htz : |z|+4*t^2*r≤H)
    (hyb : 2*|y|≤H) (htb : 2*|t|≤H)
    (hsmall : r*((2*g+1:ℕ):ℝ)*H^(2*g)≤1/8)
    (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    let d : ℕ := 2*g+1;
    let ε := |2*(d:ℝ)*(c:ℝ)|/(2*(d:ℝ)*H+2*H*(1+(d:ℝ)^2*H^d));
    let C₀ := max (2*M) ((d:ℝ)*M^(2*g));
    let δ := max |z-x| |t+y|;
    ‖coeff J P‖*(r^(J 0)*r^(J 1)) ≤
      ((C₀*δ)/ε)^m*(columnMass (freeColumnNumerator w)*M^(A+B)) := by
  intro d ε C₀ δ
  let v : Fin 4 → ℝ := ![x,y,z,t]
  let q := actualNestedArcs d v
  let ν := realRectMass r r hr.le hr.le (J 0) (J 1)
  let F := freeColumnNumerator w
  let B₀ := columnMass F*M^(A+B)
  let K := ‖coeff J P‖*(r^(J 0)*r^(J 1))
  have hH₀ : 0≤H := zero_le_one.trans hH
  have hM₁ : 1≤M := by linarith
  have hM₀ : 0≤M := zero_le_one.trans hM₁
  have hC : 1≤C₀ := by
    exact (show 1≤2*M by linarith).trans (le_max_left _ _)
  have hB : 0≤B₀ := by
    apply mul_nonneg _ (pow_nonneg hM₀ _)
    apply Finset.sum_nonneg
    intro i _
    exact abs_nonneg _
  have hK : 0≤K := by positivity
  have hδ : 0≤δ := (abs_nonneg (z-x)).trans (le_max_left _ _)
  have hc' : (c:ℝ)≠0 := by exact_mod_cast hc
  have hx : |x|≤H := (le_add_of_nonneg_right (by positivity : 0≤4*y^2*r)).trans hyx
  have hz : |z|≤H := (le_add_of_nonneg_right (by positivity : 0≤4*t^2*r)).trans htz
  have hy' : |y|≤H := by linarith only [hyb,abs_nonneg y]
  have hselect := DotFaltArchSecant.compact_choose_pivot d (by dsimp [d]; omega) H H (c:ℝ) x y z t
    hH hx hz hy' hc' hy
  change 0<ε ∧ (ε≤δ ∨ ε≤|t-y| ∨ ε≤|secantSum d x z|) at hselect
  obtain ⟨hε,hcases⟩ := hselect
  have hcurve := actualNestedArcs_curve d c v hy ht
  change (q 1)^2=(q 0)^d+(c:PowerSeries (PowerSeries ℝ)) ∧
    (q 3)^2=(q 2)^d+(c:PowerSeries (PowerSeries ℝ)) at hcurve
  have hnorms (i : Fin 4) : ν (q i)≤H := by
    exact actualNestedArcs_mass d r H x y z t hr hH₀ hyx htz hyb htb
      (by simpa only [d,Nat.add_sub_cancel] using hsmall) J i
  have hconst (i : Fin 4) : constantCoeff (flattenTwo (q i))=v i :=
    actualNestedArcs_const d v i
  have hPx : P=flattenTwo (evalFour q F) := hP.trans (flatten_eval_nested d v F).symm
  have hvec : q=![q 0,q 1,q 2,q 3] := by
    funext i
    fin_cases i <;> rfl
  have hP' : P=flattenTwo (evalFour (![q 0,q 1,q 2,q 3] : Fin 4 → _) F) := by
    rw [←hvec,hPx]
  have hν : ν 1≤1 := (realRectMass_one _ _ _ _ _ _).le
  have hcν (n : ℤ) : ν (n:PowerSeries (PowerSeries ℝ))≤|(n:ℝ)| := by
    let e : ℝ →+* PowerSeries (PowerSeries ℝ) := PowerSeries.C.comp PowerSeries.C
    rw [←map_intCast e n]
    change ν (PowerSeries.C (PowerSeries.C (n:ℝ)))≤_
    unfold ν realRectMass
    rw [finiteSeriesSeminorm_C]
    unfold realInnerMass
    rw [finiteSeriesSeminorm_C]
    exact (Real.norm_eq_abs _).le
  have hB₀ : ν (evalFour q F)≤B₀ := by
    apply evalFour_mass_bound ν M hM₁ hν hcν
    · intro i
      exact (hnorms i).trans (by linarith only [hM,hH₀])
    · exact column_mass_degree w
  have hQr (F₀ : PowerSeries (PowerSeries ℝ)) :
      ‖coeff J (flattenTwo F₀)‖*(r^(J 0)*r^(J 1))≤ν F₀ := by
    rw [flattenTwo_coeff,←mul_assoc]
    exact realRectMass_coefficient r r hr.le hr.le F₀ (J 0) (J 1)
  have hK₀ : K≤B₀ := by
    change ‖coeff J P‖*(r^(J 0)*r^(J 1))≤B₀
    rw [hPx]
    exact (hQr _).trans hB₀
  have hD₁ : ν (q 2-q 0)≤2*H := by
    have h := map_add_le_add ν (q 2) (-(q 0))
    simp only [←sub_eq_add_neg,map_neg_eq_map] at h
    exact h.trans (by linarith only [hnorms 2,hnorms 0])
  have hD₂ : ν (q 3+q 1)≤2*H :=
    (map_add_le_add ν _ _).trans (by linarith only [hnorms 3,hnorms 1])
  have hs₁ : constantCoeff (flattenTwo (q 2-q 0))=z-x := by
    simp only [map_sub,hconst]
    rfl
  have hs₂ : constantCoeff (flattenTwo (q 3+q 1))=t+y := by
    simp only [map_add,hconst]
    rfl
  have ht₁ : constantCoeff (flattenTwo (q 3-q 1))=t-y := by
    simp only [map_sub,hconst]
    rfl
  have ht₂ : constantCoeff (flattenTwo (secantSum d (q 0) (q 2)))=secantSum d x z := by
    simp [secantSum,hconst,v]
  rcases hcases with hfar | hNear | hNear
  · have h1 : 1≤C₀*δ/ε := by
      rw [le_div_iff₀ hε,one_mul]
      exact hfar.trans (le_mul_of_one_le_left hδ hC)
    exact hK₀.trans (le_mul_of_one_le_left hB (one_le_pow₀ h1))
  · have hU : constantCoeff (flattenTwo (q 3-q 1))≠0 := by
      rw [ht₁]
      exact abs_pos.mp (hε.trans_le hNear)
    have hτ : constantCoeff (flattenTwo (q 2-q 0))≠0 := by
      rw [hs₁]
      exact sub_ne_zero.mpr hxz.symm
    have h := real_compact_first_pivot c w m hN r r H (2*H) M M hr hr
      hH₀ (by linarith) hM₀ hM₁ (by linarith) le_rfl
      (by convert hcap₁ using 2 <;> ring)
      J (q 0) (q 1) (q 2) (q 3) hcurve.1 hcurve.2 (hnorms 0) hD₁
      ((hnorms 1).trans (by linarith)) ((hnorms 3).trans (by linarith)) hτ hU P hP' hne hmin
    rw [hs₁,ht₁,Real.norm_eq_abs,Real.norm_eq_abs] at h
    have hC' : (2*M)^m≤C₀^m := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
    have hZ' : |z-x|^m≤δ^m := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hB)
      (inv_nonneg.mpr (pow_nonneg (show 0 ≤ 2*H by positivity) m))
    have h₂ : |z-x|^m*((2*M)^m*B₀/(2*H)^m)≤δ^m*(C₀^m*B₀/(2*H)^m) := by
      apply mul_le_mul hZ' _ (div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hB) (by positivity)) (pow_nonneg hδ _)
      simpa only [div_eq_mul_inv] using h₁
    have h₀ : |t-y|^m*K≤δ^m*(C₀^m*B₀/(2*H)^m) :=
      (by simpa only [K,mul_assoc,B₀,Real.norm_eq_abs] using h.trans h₂)
    exact compact_near_mass hε hδ hNear (zero_le_one.trans hC) hB hK (by linarith) h₀
  · have hU : constantCoeff (flattenTwo (secantSum (2*g+1) (q 0) (q 2)))≠0 := by
      change constantCoeff (flattenTwo (secantSum d (q 0) (q 2)))≠0
      rw [ht₂]
      exact abs_pos.mp (hε.trans_le hNear)
    have hτ : constantCoeff (flattenTwo (q 3+q 1))≠0 := by
      rw [hs₂]
      intro h0
      have h := secant_identity d (c:ℝ) x y z t hy ht
      rw [h0,mul_zero] at h
      refine (mul_ne_zero (abs_pos.mp (hε.trans_le hNear)) (sub_ne_zero.mpr hxz.symm)) h.symm
    have h := real_compact_second_pivot hg c w m hN r r H (2*H) M M hr hr
      hH₀ (by linarith) hM₀ hM₁ (by linarith) le_rfl
      (by convert hcap₂ using 2 <;> ring)
      J (q 0) (q 1) (q 2) (q 3) hcurve.1 hcurve.2 (hnorms 1) hD₂
      ((hnorms 0).trans (by linarith)) ((hnorms 2).trans (by linarith)) hτ hU P hP' hne hmin
    change ‖constantCoeff (flattenTwo (secantSum d (q 0) (q 2)))‖^m * _ * _ ≤ _ at h
    rw [hs₂,ht₂,Real.norm_eq_abs,Real.norm_eq_abs] at h
    have hC' : ((d:ℝ)*M^(2*g))^m≤C₀^m := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    have hZ' : |t+y|^m≤δ^m := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hB)
      (inv_nonneg.mpr (pow_nonneg (show 0 ≤ 2*H by positivity) m))
    have h₂ : |t+y|^m*(((d:ℝ)*M^(2*g))^m*B₀/(2*H)^m)≤δ^m*(C₀^m*B₀/(2*H)^m) := by
      apply mul_le_mul hZ' _ (div_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hB) (by positivity)) (pow_nonneg hδ _)
      simpa only [div_eq_mul_inv] using h₁
    have h₀ : |secantSum d x z|^m*K≤δ^m*(C₀^m*B₀/(2*H)^m) :=
      (by simpa only [K,mul_assoc,B₀,Real.norm_eq_abs] using h.trans h₂)
    exact compact_near_mass hε hδ hNear (zero_le_one.trans hC) hB hK (by linarith) h₀
end DotFaltArchRootMass
end

-- FaltArchCompactProjectiveDistance
section
namespace DotFaltActualTensorJet
noncomputable def realProjectiveScale (g : ℕ) (x : ℝ) : ℝ := (max 1 |x|)^(g+1)
theorem realProjectiveScale_pos (g : ℕ) (x : ℝ) :
    0 < realProjectiveScale g x :=
  pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
theorem affine_distance_le_real_projective (g : ℕ) (x y z t R D : ℝ)
    (hR : 1 ≤ R) (hx : |x| ≤ R) (hz : |z| ≤ R)
    (hW : ∀ i j : WedgeCoords g,
      |powOrdinate g x (-y) i * powOrdinate g z t j -
       powOrdinate g x (-y) j * powOrdinate g z t i| ≤
        (realProjectiveScale g x * realProjectiveScale g z)*D) :
    max |z-x| |t+y| ≤ R^(2*g+2)*D := by
  let k₀ : WedgeCoords g := Sum.inl ⟨0, by omega⟩
  let k₁ : WedgeCoords g := Sum.inl ⟨1, by omega⟩
  have h₁ : |z-x| ≤ (realProjectiveScale g x * realProjectiveScale g z)*D := by
    simpa [k₀,k₁,powOrdinate] using hW k₀ k₁
  have h₂ : |t+y| ≤ (realProjectiveScale g x * realProjectiveScale g z)*D := by
    simpa [k₀,powOrdinate,sub_neg_eq_add] using hW k₀ (Sum.inr ())
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans h₁) (mul_pos (realProjectiveScale_pos _ _) (realProjectiveScale_pos _ _))
  have hpow (a : ℝ) (ha : |a| ≤ R) : realProjectiveScale g a ≤ R^(g+1) :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le hR ha) _
  apply (max_le h₁ h₂).trans
  apply mul_le_mul_of_nonneg_right _ hD
  rw [show 2*g+2=(g+1)+(g+1) by omega,pow_add]
  exact mul_le_mul (hpow x hx) (hpow z hz) (realProjectiveScale_pos _ _).le (by positivity)
end DotFaltActualTensorJet
end

-- FaltArchMixedProjectiveDistance
section
namespace DotFaltActualTensorJet
theorem mixed_real_projective_distance_lower (g : ℕ) (x y z t M D : ℝ)
    (hM : 1 ≤ M) (hx : |x| ≤ M) (hz : 2*M ≤ |z|)
    (hW : ∀ i j : WedgeCoords g,
      |powOrdinate g x (-y) i * powOrdinate g z t j -
       powOrdinate g x (-y) j * powOrdinate g z t i| ≤
        (realProjectiveScale g x * realProjectiveScale g z)*D) :
    ((1/2:ℝ)/M^(g+1)) ≤ D := by
  let k₀ : WedgeCoords g := Sum.inl ⟨0, by omega⟩
  let kₙ : WedgeCoords g := Sum.inl (Fin.last (g+1))
  have hminor : |z^(g+1)-x^(g+1)| ≤
      (realProjectiveScale g x * realProjectiveScale g z)*D := by
    simpa [k₀,kₙ,powOrdinate] using hW k₀ kₙ
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans hminor)
    (mul_pos (realProjectiveScale_pos _ _) (realProjectiveScale_pos _ _))
  have hxz : |x| ≤ |z| := by linarith
  have hz1 : 1 ≤ |z| := by linarith
  have hz0 : 0 < |z| := by linarith
  have hhalf : |x|^(g+1) ≤ (1/2:ℝ) * |z|^(g+1) := by
    rw [pow_succ,pow_succ]
    calc
      |x|^g * |x| ≤ |z|^g * (|z|/2) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hxz _) (by linarith)
          (abs_nonneg x) (pow_nonneg (abs_nonneg z) _)
      _ = _ := by ring
  have htri := abs_add_le (z^(g+1)-x^(g+1)) (x^(g+1))
  rw [sub_add_cancel,abs_pow,abs_pow] at htri
  have hlow : (1/2:ℝ) * |z|^(g+1) ≤ |z^(g+1)-x^(g+1)| := by linarith
  have hBx : realProjectiveScale g x ≤ M^(g+1) :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hM hx) _
  have hBz : realProjectiveScale g z = |z|^(g+1) := by
    rw [realProjectiveScale,max_eq_right hz1]
  have hh := hlow.trans (hminor.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hBx (realProjectiveScale_pos _ _).le) hD))
  rw [hBz, mul_right_comm (M^(g+1))] at hh
  have hcancel : (1/2:ℝ) ≤ M^(g+1)*D :=
    le_of_mul_le_mul_right hh (pow_pos hz0 _)
  exact (div_le_iff₀ (pow_pos (by linarith : 0 < M) _)).2 (by simpa only [mul_comm] using hcancel)
end DotFaltActualTensorJet
end

-- FaltArchReciprocalProjectiveDistance
section
namespace DotFaltActualTensorJet
theorem reciprocal_ordinate_le_real_projective
    (g : ℕ) (x y z t u v a b D : ℝ)
    (hx : u*x=1) (hz : v*z=1)
    (ha : a=y*u^(g+1)) (hb : b=t*v^(g+1))
    (hX : 1≤|x|) (hZ : 1≤|z|)
    (hW : ∀ i j : WedgeCoords g,
      |powOrdinate g x (-y) i * powOrdinate g z t j -
       powOrdinate g x (-y) j * powOrdinate g z t i| ≤
        (realProjectiveScale g x * realProjectiveScale g z)*D) :
    |b+a|≤D := by
  let n := g+1
  let i : WedgeCoords g := Sum.inl (Fin.last (g+1))
  have h₁ : |x^n*t+y*z^n| ≤ (|x|^n*|z|^n)*D := by
    simpa [i,n,powOrdinate,realProjectiveScale,max_eq_right hX,max_eq_right hZ,sub_neg_eq_add,
      neg_mul] using hW i (Sum.inr ())
  have hx₁ : a*x^n=y := by rw [ha,show g+1=n from rfl,mul_assoc,←mul_pow,hx,one_pow,mul_one]
  have hz₁ : b*z^n=t := by rw [hb,show g+1=n from rfl,mul_assoc,←mul_pow,hz,one_pow,mul_one]
  have heq : x^n*t+y*z^n=(x^n*z^n)*(b+a) := by rw [←hx₁,←hz₁]; ring
  rw [heq,abs_mul,abs_mul,abs_pow,abs_pow] at h₁
  have hp : 0 < |x|^n * |z|^n := mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  exact le_of_mul_le_mul_left h₁ hp
end DotFaltActualTensorJet
end
