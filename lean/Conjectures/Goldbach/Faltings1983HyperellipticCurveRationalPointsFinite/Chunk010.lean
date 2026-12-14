import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk009

-- FaltDerivativeIdealCoeffDraft
section
open scoped BigOperators
namespace DotFaltJetIdeal
theorem coeff_mul_filtered {S : Type*} [CommRing S] (I : Ideal S)
    (a b : ℕ) (F G : PowerSeries S)
    (hF : ∀ n, PowerSeries.coeff n F ∈ I^(a-n))
    (hG : ∀ n, PowerSeries.coeff n G ∈ I^(b-n)) (n : ℕ) :
    PowerSeries.coeff n (F*G) ∈ I^(a+b-n) := by
  rw [PowerSeries.coeff_mul]
  apply Ideal.sum_mem
  intro p hp
  have hp' : p.1+p.2 = n := Finset.mem_antidiagonal.mp hp
  have hbound : a+b-n ≤ (a-p.1)+(b-p.2) := by omega
  apply Ideal.pow_le_pow_right hbound
  rw [pow_add]
  exact Ideal.mul_mem_mul (hF p.1) (hG p.2)
theorem coeff_map_ideal_pow {R S : Type*} [CommRing R] [CommRing S]
    (J : Ideal R) (I : Ideal S) (e : R →+* PowerSeries S)
    (he : ∀ r ∈ J, PowerSeries.constantCoeff (e r) ∈ I) (m : ℕ) :
    ∀ r ∈ J^m, ∀ n, PowerSeries.coeff n (e r) ∈ I^(m-n) := by
  induction m with
  | zero =>
      intro r hr n
      simp [Ideal.one_eq_top]
  | succ m hm =>
      intro r hr
      rw [pow_succ] at hr
      refine Submodule.mul_induction_on hr ?_ ?_
      · intro r hr s hs n
        have hs' : ∀ j, PowerSeries.coeff j (e s) ∈ I^(1-j) := by
          intro j
          cases j with
          | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using he s hs
          | succ j => simp [Ideal.one_eq_top]
        rw [map_mul]
        simpa only [Nat.succ_eq_add_one] using
          coeff_mul_filtered I m 1 (e r) (e s) (hm r hr) hs' n
      · intro r s hr hs n
        rw [map_add, map_add]
        exact Ideal.add_mem _ (hr n) (hs n)
theorem coeff_map_ideal_pow_twice
    {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    (J : Ideal R) (I : Ideal S) (K : Ideal U)
    (e : R →+* PowerSeries S) (f : S →+* PowerSeries U)
    (he : ∀ r ∈ J, PowerSeries.constantCoeff (e r) ∈ I)
    (hf : ∀ s ∈ I, PowerSeries.constantCoeff (f s) ∈ K)
    (m i j : ℕ) {r : R} (hr : r ∈ J^m) :
    PowerSeries.coeff j (f (PowerSeries.coeff i (e r))) ∈ K^(m-(i+j)) := by
  have hi := coeff_map_ideal_pow J I e he m r hr i
  simpa only [Nat.sub_sub] using
    coeff_map_ideal_pow I K f hf (m-i) _ hi j
end DotFaltJetIdeal
end

-- FaltAffineCatalanChartHomDraft
section
namespace DotFaltAffineCatalan
open DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def equation (d : ℕ) (c : K) : K[X] := X^d + C c
abbrev Coord (d : ℕ) (c : K) := A (equation d c)
noncomputable def xJet (d : ℕ) (c : K) : PowerSeries (Coord d c) :=
  PowerSeries.C (x (equation d c)) +
    PowerSeries.C (4 * (y (equation d c))^2) * PowerSeries.X
noncomputable def inputJet (d : ℕ) (c : K) : PowerSeries (Coord d c) :=
  PowerSeries.X * secantSum d (xJet d c) (PowerSeries.C (x (equation d c)))
theorem inputJet_constant (d : ℕ) (c : K) :
    (inputJet d c).constantCoeff = 0 := by simp [inputJet]
noncomputable def rootJet (d : ℕ) (c : K) : PowerSeries (Coord d c) :=
  (signedCatalanRoot : PowerSeries (Coord d c)).subst (inputJet d c)
theorem rootJet_sq (d : ℕ) (c : K) :
    (rootJet d c)^2 = 1 + 4 * inputJet d c := by
  have hu := PowerSeries.HasSubst.of_constantCoeff_zero (inputJet_constant d c)
  let φ : PowerSeries (Coord d c) →+* PowerSeries (Coord d c) :=
    (PowerSeries.substAlgHom (R := Coord d c) hu).toRingHom
  have h := congrArg φ (signedCatalanRoot_sq (R := Coord d c))
  have hroot : φ signedCatalanRoot = rootJet d c := by
    change (PowerSeries.substAlgHom (R := Coord d c) hu) signedCatalanRoot = _
    exact congrFun (PowerSeries.coe_substAlgHom (R := Coord d c) hu) _
  have hx : φ PowerSeries.X = inputJet d c := PowerSeries.substAlgHom_X hu
  simpa only [map_pow, map_add, map_one, map_mul, map_ofNat, hroot, hx] using h
theorem rootJet_constant (d : ℕ) (c : K) : (rootJet d c).constantCoeff = 1 := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (inputJet_constant d c) (signedCatalanRoot : PowerSeries (Coord d c))
  have he : (rootJet d c).constantCoeff =
      (signedCatalanRoot : PowerSeries (Coord d c)).constantCoeff := by
    rw [PowerSeries.constantCoeff_eq (rootJet d c)]
    simpa only [rootJet, Algebra.algebraMap_self, RingHom.id_apply] using h
  rw [he, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedCatalanRoot_zero]
noncomputable def yJet (d : ℕ) (c : K) : PowerSeries (Coord d c) :=
  PowerSeries.C (y (equation d c)) * rootJet d c
theorem jet_relation (d : ℕ) (c : K) :
    (yJet d c)^2 = (xJet d c)^d + PowerSeries.C (k (equation d c) c) := by
  have hk : (y (equation d c))^2 =
      (x (equation d c))^d + k (equation d c) c := by
    have h := relation (equation d c)
    change (y (equation d c))^2 =
      (X^d+C c).eval₂ (k (equation d c)) (x (equation d c)) at h
    simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] using h
  have hc := congrArg (PowerSeries.C : Coord d c →+* PowerSeries (Coord d c)) hk
  simp only [map_pow, map_add] at hc
  have hd : (xJet d c)^d - (PowerSeries.C (x (equation d c)))^d =
      PowerSeries.C (4*(y (equation d c))^2) * inputJet d c := by
    rw [← power_difference d (xJet d c) (PowerSeries.C (x (equation d c)))]
    unfold inputJet xJet
    ring
  unfold yJet
  rw [mul_pow, rootJet_sq]
  simp only [map_mul, map_ofNat, map_pow] at hd
  linear_combination hd.symm + hc
noncomputable def chartHom (d : ℕ) (c : K) :
    Coord d c →+* PowerSeries (Coord d c) :=
  mapChart (equation d c) (PowerSeries.C.comp (k (equation d c))) (xJet d c)
    (yJet d c) (by
      change (yJet d c)^2 = (X^d+C c).eval₂
        (PowerSeries.C.comp (k (equation d c))) (xJet d c)
      rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply]
      exact jet_relation d c)
theorem constant_comp_chartHom (d : ℕ) (c : K) :
    PowerSeries.constantCoeff.comp (chartHom d c) = RingHom.id (Coord d c) := by
  apply chart_ext (equation d c)
  · change (chartHom d c (x (equation d c))).constantCoeff = _
    rw [chartHom, mapChart_x]
    simp [xJet]
  · change (chartHom d c (y (equation d c))).constantCoeff = _
    rw [chartHom, mapChart_y]
    simp [yJet, rootJet_constant]
  · intro a
    change (chartHom d c (k (equation d c) a)).constantCoeff = _
    rw [chartHom, mapChart_k]
    simp
theorem derivative_coeff_ideal_pow (d : ℕ) (c : K) (I : Ideal (Coord d c))
    (m n : ℕ) {r : Coord d c} (hr : r ∈ I^m) :
    PowerSeries.coeff n (chartHom d c r) ∈ I^(m-n) := by
  apply DotFaltJetIdeal.coeff_map_ideal_pow I I (chartHom d c) _ m r hr n
  intro s hs
  change (PowerSeries.constantCoeff.comp (chartHom d c)) s ∈ I
  simpa only [constant_comp_chartHom, RingHom.id_apply] using hs
end DotFaltAffineCatalan
end

-- FaltIntegralJetNaturality
section
open DotFaltAffineCatalan DotFaltAuxiliarySection DotFaltOverlap
namespace DotFaltIntegralJet
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def jetX (x y : R) : PowerSeries R :=
  PowerSeries.C x + PowerSeries.C (4*y^2)*PowerSeries.X
noncomputable def jetInput (d : ℕ) (x y : R) : PowerSeries R :=
  PowerSeries.X * secantSum d (jetX x y) (PowerSeries.C x)
noncomputable def jetY (d : ℕ) (x y : R) : PowerSeries R :=
  PowerSeries.C y * (signedCatalanRoot : PowerSeries R).subst (jetInput d x y)
theorem map_signed_root (e : R →+* S) :
    (signedCatalanRoot : PowerSeries R).map e = (signedCatalanRoot : PowerSeries S) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  cases n with
  | zero => simp only [coeff_signedCatalanRoot_zero,map_one]
  | succ n => simp only [coeff_signedCatalanRoot_succ,map_mul,map_ofNat,map_pow,map_neg,map_one,map_natCast]
theorem map_jetX (e : R →+* S) (x y : R) :
    (jetX x y).map e = jetX (e x) (e y) := by
  simp only [jetX,map_add,map_mul,PowerSeries.map_C,PowerSeries.map_X,map_ofNat,map_pow]
theorem map_jetInput (e : R →+* S) (d : ℕ) (x y : R) :
    (jetInput d x y).map e = jetInput d (e x) (e y) := by
  simp [jetInput,secantSum,map_mul,PowerSeries.map_C,PowerSeries.map_X,map_jetX]
theorem map_jetY (e : R →+* S) (d : ℕ) (x y : R) :
    (jetY d x y).map e = jetY d (e x) (e y) := by
  have h0 : (jetInput d x y).constantCoeff = 0 := by simp [jetInput]
  have he : PowerSeries.map e ((signedCatalanRoot : PowerSeries R).subst (jetInput d x y)) =
      (PowerSeries.map e (signedCatalanRoot : PowerSeries R)).subst (PowerSeries.map e (jetInput d x y)) :=
    PowerSeries.map_subst (h := e) (PowerSeries.HasSubst.of_constantCoeff_zero h0) _
  have hr : PowerSeries.map e (signedCatalanRoot : PowerSeries R) = (signedCatalanRoot : PowerSeries S) :=
    map_signed_root e
  have hi : PowerSeries.map e (jetInput d x y) = jetInput d (e x) (e y) :=
    map_jetInput e d x y
  rw [jetY,map_mul,PowerSeries.map_C,he,hr,hi,jetY]
theorem chartHom_x_uniform (d : ℕ) (c : R) :
    chartHom d c (x (equation d c)) = jetX (x (equation d c)) (y (equation d c)) := by
  rw [chartHom,mapChart_x]
  rfl
theorem chartHom_y_uniform (d : ℕ) (c : R) :
    chartHom d c (y (equation d c)) = jetY d (x (equation d c)) (y (equation d c)) := by
  rw [chartHom,mapChart_y]
  rfl
end DotFaltIntegralJet
end

-- FaltIntegralFourVariableJet
section
namespace DotFaltIntegralJet
abbrev FourPoly := MvPolynomial (Fin 4) ℤ
noncomputable def evalFour {R : Type*} [CommRing R] (z : Fin 4 → R) : FourPoly →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) z
noncomputable def leftVariables {R : Type*} [CommRing R] (d : ℕ)
    (z : Fin 4 → R) : Fin 4 → PowerSeries R :=
  ![jetX (z 0) (z 1), jetY d (z 0) (z 1), PowerSeries.C (z 2), PowerSeries.C (z 3)]
noncomputable def rightVariables {R : Type*} [CommRing R] (d : ℕ)
    (z : Fin 4 → R) : Fin 4 → PowerSeries R :=
  ![PowerSeries.C (z 0), PowerSeries.C (z 1), jetX (z 2) (z 3), jetY d (z 2) (z 3)]
noncomputable def freeLeft (d : ℕ) : FourPoly →+* PowerSeries FourPoly :=
  evalFour (leftVariables d MvPolynomial.X)
noncomputable def freeRight (d : ℕ) : FourPoly →+* PowerSeries FourPoly :=
  evalFour (rightVariables d MvPolynomial.X)
noncomputable def freeMixed (d i j : ℕ) (P : FourPoly) : FourPoly :=
  PowerSeries.coeff j (freeRight d (PowerSeries.coeff i (freeLeft d P)))
variable {S : Type*} [CommRing S]
theorem map_freeLeft (d : ℕ) (z : Fin 4 → S)
    (J : S →+* PowerSeries S) (hJ : ∀ i, J (z i) = leftVariables d z i) :
    (PowerSeries.map (evalFour z)).comp (freeLeft d) = J.comp (evalFour z) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [RingHom.comp_apply,freeLeft,evalFour]
  · intro i
    simp only [RingHom.comp_apply,freeLeft,evalFour,MvPolynomial.eval₂Hom_X',hJ]
    change (leftVariables d MvPolynomial.X i).map (evalFour z) = leftVariables d z i
    fin_cases i <;>
      simp [leftVariables,map_jetX,map_jetY,PowerSeries.map_C,evalFour]
theorem map_freeRight (d : ℕ) (z : Fin 4 → S)
    (J : S →+* PowerSeries S) (hJ : ∀ i, J (z i) = rightVariables d z i) :
    (PowerSeries.map (evalFour z)).comp (freeRight d) = J.comp (evalFour z) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [RingHom.comp_apply,freeRight,evalFour]
  · intro i
    simp only [RingHom.comp_apply,freeRight,evalFour,MvPolynomial.eval₂Hom_X',hJ]
    change (rightVariables d MvPolynomial.X i).map (evalFour z) = rightVariables d z i
    fin_cases i <;>
      simp [rightVariables,map_jetX,map_jetY,PowerSeries.map_C,evalFour]
theorem map_freeMixed (d i j : ℕ) (P : FourPoly) (z : Fin 4 → S)
    (Jₗ Jᵣ : S →+* PowerSeries S)
    (hₗ : ∀ k, Jₗ (z k) = leftVariables d z k)
    (hᵣ : ∀ k, Jᵣ (z k) = rightVariables d z k) :
    evalFour z (freeMixed d i j P) =
      PowerSeries.coeff j (Jᵣ (PowerSeries.coeff i (Jₗ (evalFour z P)))) := by
  unfold freeMixed
  have h1 : PowerSeries.map (evalFour z) (freeLeft d P) = Jₗ (evalFour z P) :=
    DFunLike.congr_fun (map_freeLeft d z Jₗ hₗ) P
  have h2 : PowerSeries.map (evalFour z) (freeRight d (PowerSeries.coeff i (freeLeft d P))) =
      Jᵣ (evalFour z (PowerSeries.coeff i (freeLeft d P))) :=
    DFunLike.congr_fun (map_freeRight d z Jᵣ hᵣ) _
  rw [←PowerSeries.coeff_map, h2, ←PowerSeries.coeff_map, h1]
end DotFaltIntegralJet
end

-- FaltJetSupportFiltration
section
open scoped Pointwise BigOperators
namespace DotFaltIntegralJet
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
def exponentWeight (w : σ → ℕ) (a : σ →₀ ℕ) : ℕ :=
  ∑ i, w i * a i
def SupportBound (w : σ → ℕ) (n : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  ∀ a ∈ P.support, exponentWeight w a ≤ n
theorem exponentWeight_add (w : σ → ℕ) (a b : σ →₀ ℕ) :
    exponentWeight w (a+b) = exponentWeight w a + exponentWeight w b := by
  simp only [exponentWeight, Finsupp.add_apply, Nat.mul_add, Finset.sum_add_distrib]
theorem SupportBound.mono {w : σ → ℕ} {m n : ℕ} {P : MvPolynomial σ ℤ}
    (h : SupportBound w m P) (hmn : m ≤ n) : SupportBound w n P :=
  fun a ha => (h a ha).trans hmn
theorem supportBound_zero (w : σ → ℕ) (n : ℕ) : SupportBound w n 0 := by
  simp [SupportBound]
theorem SupportBound.add {w : σ → ℕ} {n : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : SupportBound w n P) (hQ : SupportBound w n Q) : SupportBound w n (P+Q) := by
  intro a ha
  rcases Finset.mem_union.mp (MvPolynomial.support_add ha) with hp | hq
  · exact hP a hp
  · exact hQ a hq
theorem SupportBound.mul {w : σ → ℕ} {n m : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : SupportBound w n P) (hQ : SupportBound w m Q) : SupportBound w (n+m) (P*Q) := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q ha)
  rw [exponentWeight_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
theorem SupportBound.sum {ι : Type*} {w : σ → ℕ} {n : ℕ}
    (T : Finset ι) (P : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ T, SupportBound w n (P i)) :
    SupportBound w n (∑ i ∈ T, P i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using supportBound_zero w n
  | insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a T)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
def SeriesSupportBound (w : σ → ℕ) (n s : ℕ) (F : PowerSeries (MvPolynomial σ ℤ)) : Prop :=
  ∀ k, SupportBound w (n+s*k) (F.coeff k)
theorem SeriesSupportBound.mul {w : σ → ℕ} {n m s : ℕ}
    {F G : PowerSeries (MvPolynomial σ ℤ)}
    (hF : SeriesSupportBound w n s F) (hG : SeriesSupportBound w m s G) :
    SeriesSupportBound w (n+m) s (F*G) := by
  intro k
  rw [PowerSeries.coeff_mul]
  apply SupportBound.sum
  intro j hj
  have e := Finset.mem_antidiagonal.mp hj
  have h := (hF j.1).mul (hG j.2)
  convert h using 1
  rw [← e, Nat.mul_add]
  omega
theorem SeriesSupportBound.add {w : σ → ℕ} {n s : ℕ}
    {F G : PowerSeries (MvPolynomial σ ℤ)}
    (hF : SeriesSupportBound w n s F) (hG : SeriesSupportBound w n s G) :
    SeriesSupportBound w n s (F+G) := by
  intro k
  rw [map_add]
  exact (hF k).add (hG k)
theorem supportBound_C (w : σ → ℕ) (a : ℤ) :
    SupportBound w 0 (MvPolynomial.C a) := by
  classical
  intro b hb
  by_cases ha : a = 0
  · simp [ha] at hb
  · rw [MvPolynomial.support_C, if_neg ha, Finset.mem_singleton] at hb
    simp [hb, exponentWeight]
theorem seriesSupportBound_const (w : σ → ℕ) (n s : ℕ) (P : MvPolynomial σ ℤ)
    (hP : SupportBound w n P) : SeriesSupportBound w n s (PowerSeries.C P) := by
  intro k
  cases k with
  | zero => simpa using hP
  | succ k => simpa using supportBound_zero w (n+s*(k+1))
theorem SeriesSupportBound.pow {w : σ → ℕ} {n s : ℕ}
    {F : PowerSeries (MvPolynomial σ ℤ)} (hF : SeriesSupportBound w n s F) (k : ℕ) :
    SeriesSupportBound w (n*k) s (F^k) := by
  induction k with
  | zero =>
    simpa using seriesSupportBound_const w 0 s 1 (by simpa using supportBound_C w 1)
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hF
end DotFaltIntegralJet
end

-- FaltJetSecantSupport
section
namespace DotFaltIntegralJet
open DotFaltAuxiliarySection
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem SeriesSupportBound.mono_base {w : σ → ℕ} {a b s : ℕ}
    {F : PowerSeries (MvPolynomial σ ℤ)}
    (h : SeriesSupportBound w a s F) (hab : a ≤ b) :
    SeriesSupportBound w b s F := fun k => (h k).mono (Nat.add_le_add_right hab _)
theorem SeriesSupportBound.sum {ι : Type*} {w : σ → ℕ} {n s : ℕ}
    (T : Finset ι) (F : ι → PowerSeries (MvPolynomial σ ℤ))
    (h : ∀ i ∈ T, SeriesSupportBound w n s (F i)) :
    SeriesSupportBound w n s (∑ i ∈ T, F i) := by
  intro k
  rw [map_sum]
  exact SupportBound.sum _ _ (fun i hi => h i hi k)
theorem SeriesSupportBound.shift {w : σ → ℕ} {s : ℕ}
    {F : PowerSeries (MvPolynomial σ ℤ)} (h : SeriesSupportBound w s s F) :
    SeriesSupportBound w 0 s (PowerSeries.X*F) := by
  intro k
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul]; exact supportBound_zero _ _
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simpa only [zero_add, Nat.mul_succ, Nat.add_comm] using h k
theorem jetX_supportBound (w : σ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 2 x) (hy : SupportBound w d y) :
    SeriesSupportBound w 2 (2*(d-1)) (jetX x y) := by
  let s := 2*(d-1)
  have h4 : SupportBound w 0 (4 : MvPolynomial σ ℤ) := by
    simpa using supportBound_C w 4
  have h4y : SupportBound w (2*d) (4*y^2) := by
    simpa only [pow_two, zero_add, two_mul] using h4.mul (hy.mul hy)
  apply (seriesSupportBound_const w 2 s x hx).add
  intro k
  cases k with
  | zero => rw [PowerSeries.coeff_zero_mul_X]; exact supportBound_zero _ _
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X]
    cases k with
    | zero => simpa [s] using h4y.mono (show 2*d ≤ 2+2*(d-1)*1 by omega)
    | succ k => simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false]; exact supportBound_zero _ _
set_option maxHeartbeats 1200000 in
theorem jetInput_supportBound (w : σ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 2 x) (hy : SupportBound w d y) :
    SeriesSupportBound w 0 (2*(d-1)) (jetInput d x y) := by
  unfold jetInput secantSum
  refine SeriesSupportBound.shift (w := w) (s := 2*(d-1))
    (SeriesSupportBound.sum (w := w) (n := 2*(d-1)) (s := 2*(d-1))
      (Finset.range d) (fun j => (PowerSeries.C x)^j * (jetX x y)^(d-1-j)) ?_)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := ((seriesSupportBound_const w 2 (2*(d-1)) x hx).pow j).mul
    ((jetX_supportBound w d hd x y hx hy).pow (d-1-j))
  exact h.mono_base (by omega)
end DotFaltIntegralJet
end

-- FaltJetScalarSubstitutionSupport
section
namespace DotFaltIntegralJet
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem SeriesSupportBound.scalar_subst {w : σ → ℕ} {s : ℕ}
    {U : PowerSeries (MvPolynomial σ ℤ)}
    (hU : SeriesSupportBound w 0 s U) (h0 : U.constantCoeff = 0)
    (F : PowerSeries ℤ) : SeriesSupportBound w 0 s (F.subst U) := by
  classical
  intro k
  let hb := PowerSeries.HasSubst.of_constantCoeff_zero h0
  let f := fun d : ℕ => F.coeff d • (U^d).coeff k
  have hf := PowerSeries.coeff_subst_finite' hb F k
  let T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set ℕ) := by simp [T, f]
  rw [PowerSeries.coeff_subst' hb, finsum_eq_sum_of_support_subset f hsub]
  apply SupportBound.sum
  intro j hj
  have hm := (supportBound_C w (F.coeff j)).mul ((hU.pow j) k)
  simpa [f, zsmul_eq_mul] using hm
end DotFaltIntegralJet
end

-- FaltJetCatalanSupport
section
namespace DotFaltIntegralJet
open DotFaltAuxiliarySection
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem jetY_supportBound (w : σ → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 2 x) (hy : SupportBound w d y) :
    SeriesSupportBound w d (2*(d-1)) (jetY d x y) := by
  classical
  let R := MvPolynomial σ ℤ
  let U := jetInput d x y
  let F : PowerSeries R := signedCatalanRoot
  have hU := jetInput_supportBound w d hd x y hx hy
  have hU0 : U.constantCoeff = 0 := by simp [U, jetInput]
  have hF : ∀ j, SupportBound w 0 (F.coeff j) := by
    intro j
    let e : ℤ →+* R := MvPolynomial.C
    have hmap : (signedCatalanRoot : PowerSeries ℤ).map e = F := map_signed_root e
    rw [← hmap, PowerSeries.coeff_map]
    exact supportBound_C w _
  have hcomp : SeriesSupportBound w 0 (2*(d-1)) (F.subst U) := by
    intro k
    let hb := PowerSeries.HasSubst.of_constantCoeff_zero hU0
    let f := fun j : ℕ => F.coeff j • (U^j).coeff k
    have hf := PowerSeries.coeff_subst_finite' hb F k
    let T := hf.toFinset
    have hsub : Function.support f ⊆ (T : Set ℕ) := by simp [T, f]
    rw [PowerSeries.coeff_subst' hb, finsum_eq_sum_of_support_subset f hsub]
    apply SupportBound.sum
    intro j hj
    have hm := (hF j).mul ((hU.pow j) k)
    simpa [f, smul_eq_mul] using hm
  simpa only [jetY, F, U, add_zero] using
    (seriesSupportBound_const w d (2*(d-1)) y hy).mul hcomp
end DotFaltIntegralJet
end

-- FaltJetInactiveSupport
section
namespace DotFaltIntegralJet
open DotFaltAuxiliarySection
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem supportBound_X (w : σ → ℕ) (i : σ) :
    SupportBound w (w i) (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst a
  simp [exponentWeight, Finsupp.single_apply, mul_ite]
theorem jetX_inactive (w : σ → ℕ)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 0 x) (hy : SupportBound w 0 y) :
    SeriesSupportBound w 0 0 (jetX x y) := by
  have h4 : SupportBound w 0 (4 : MvPolynomial σ ℤ) := by
    simpa using supportBound_C w 4
  have h4y : SupportBound w 0 (4*y^2) := by
    simpa only [pow_two, zero_add] using h4.mul (hy.mul hy)
  unfold jetX
  rw [mul_comm (PowerSeries.C (4*y^2)) PowerSeries.X]
  simpa only [zero_add] using (seriesSupportBound_const w 0 0 x hx).add
    (SeriesSupportBound.shift (seriesSupportBound_const w 0 0 (4*y^2) h4y))
set_option maxHeartbeats 1200000 in
theorem jetInput_inactive (w : σ → ℕ) (d : ℕ)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 0 x) (hy : SupportBound w 0 y) :
    SeriesSupportBound w 0 0 (jetInput d x y) := by
  unfold jetInput secantSum
  refine SeriesSupportBound.shift (w := w) (s := 0)
    (SeriesSupportBound.sum (w := w) (n := 0) (s := 0)
      (Finset.range d) (fun j => (PowerSeries.C x)^j * (jetX x y)^(d-1-j)) ?_)
  intro j hj
  simpa only [zero_mul, zero_add] using
    ((seriesSupportBound_const w 0 0 x hx).pow j).mul
      ((jetX_inactive w x y hx hy).pow (d-1-j))
theorem jetY_inactive (w : σ → ℕ) (d : ℕ)
    (x y : MvPolynomial σ ℤ) (hx : SupportBound w 0 x) (hy : SupportBound w 0 y) :
    SeriesSupportBound w 0 0 (jetY d x y) := by
  classical
  let R := MvPolynomial σ ℤ
  let U := jetInput d x y
  let F : PowerSeries R := signedCatalanRoot
  have hU := jetInput_inactive w d x y hx hy
  have hU0 : U.constantCoeff = 0 := by simp [U, jetInput]
  have hF : ∀ j, SupportBound w 0 (F.coeff j) := by
    intro j
    let e : ℤ →+* R := MvPolynomial.C
    have hmap : (signedCatalanRoot : PowerSeries ℤ).map e = F := map_signed_root e
    rw [← hmap, PowerSeries.coeff_map]
    exact supportBound_C w _
  have hcomp : SeriesSupportBound w 0 0 (F.subst U) := by
    intro k
    let hb := PowerSeries.HasSubst.of_constantCoeff_zero hU0
    let f := fun j : ℕ => F.coeff j • (U^j).coeff k
    have hf := PowerSeries.coeff_subst_finite' hb F k
    let T := hf.toFinset
    have hsub : Function.support f ⊆ (T : Set ℕ) := by simp [T, f]
    rw [PowerSeries.coeff_subst' hb, finsum_eq_sum_of_support_subset f hsub]
    apply SupportBound.sum
    intro j hj
    have hm := (hF j).mul ((hU.pow j) k)
    simpa [f, smul_eq_mul] using hm
  simpa only [jetY, F, U, add_zero] using
    (seriesSupportBound_const w 0 0 y hy).mul hcomp
end DotFaltIntegralJet
end

-- FaltIntegralJetSupportExpansion
section
namespace DotFaltIntegralJet
theorem evalFour_support {R : Type*} [CommRing R] (z : Fin 4 → R) (P : FourPoly) :
    evalFour z P =
      ∑ a ∈ P.support, (P.coeff a : R) * z 0^(a 0) * z 1^(a 1) * z 2^(a 2) * z 3^(a 3) := by
  change P.eval₂ (Int.castRingHom R) z = _
  rw [MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro a ha
  rw [Fin.prod_univ_four]
  simp only [mul_assoc] <;> rfl
end DotFaltIntegralJet
end

-- FaltJetEvalSupport
section
namespace DotFaltIntegralJet
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
theorem seriesSupportBound_evalFour
    (w : σ → ℕ) (v : Fin 4 → ℕ) (n s : ℕ)
    (z : Fin 4 → PowerSeries (MvPolynomial σ ℤ)) (P : FourPoly)
    (hz : ∀ i, SeriesSupportBound w (v i) s (z i))
    (hP : SupportBound v n P) :
    SeriesSupportBound w n s (evalFour z P) := by
  rw [evalFour_support]
  apply SeriesSupportBound.sum
  intro a ha
  have hc : SeriesSupportBound w 0 s (P.coeff a : PowerSeries (MvPolynomial σ ℤ)) := by
    let c : MvPolynomial σ ℤ := MvPolynomial.C (P.coeff a)
    have h := seriesSupportBound_const w 0 s c (supportBound_C w _)
    simpa [c] using h
  have h := ((((hc.mul ((hz 0).pow (a 0))).mul ((hz 1).pow (a 1))).mul
    ((hz 2).pow (a 2))).mul ((hz 3).pow (a 3)))
  apply h.mono_base
  have hb := hP a ha
  rw [exponentWeight, Fin.sum_univ_four] at hb
  simpa only [zero_add] using hb
end DotFaltIntegralJet
end

-- FaltSectionAlgebraicRegularity
section
namespace DotFaltAuxiliarySection
theorem numerator_divisible_on_branch {R : Type*} [CommRing R]
    (t y y₀ p q : R) (m : ℕ) (hunit : IsUnit (y+y₀))
    (hcurve : t^m ∣ y^2-y₀^2) (htrunc : t^m ∣ p+q*y₀) :
    t^m ∣ p+q*y := by
  obtain ⟨u,hu⟩ := hunit
  obtain ⟨a,ha⟩ := hcurve
  obtain ⟨b,hb⟩ := htrunc
  have hrel : (y-y₀)*(u:R) = t^m*a := by
    rw [hu,show (y-y₀)*(y+y₀) = y^2-y₀^2 by ring,ha]
  have hunit' : (u:R)*(↑(u⁻¹):R) = 1 := by simp
  have hy : y-y₀ = (t^m*a)*(↑(u⁻¹):R) := by
    rw [← hrel,mul_assoc,hunit',mul_one]
  refine ⟨b+q*a*(↑(u⁻¹):R),?_⟩
  calc
    _ = (p+q*y₀)+q*(y-y₀) := by ring
    _ = _ := by rw [hb,hy]; ring
theorem branch_divisibility_mul_unit {R : Type*} [CommRing R]
    (t a : R) (u : Rˣ) (m : ℕ) :
    t^m ∣ a*(u:R) ↔ t^m ∣ a := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k*(↑(u⁻¹):R),?_⟩
    have hunit' : (u:R)*(↑(u⁻¹):R) = 1 := by simp
    rw [← mul_assoc,← hk,mul_assoc,hunit',mul_one]
  · rintro ⟨k,hk⟩
    exact ⟨k*(u:R),by rw [hk,mul_assoc]⟩
end DotFaltAuxiliarySection
end

-- FaltNormalizedActualJetRow
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
abbrev PolynomialPair := ℚ[X] × ℚ[X]
noncomputable def pairMul (g : ℕ) (c : ℚ) (a : RationalJetRing (2*g+1) c) :
    PolynomialPair →ₗ[ℚ] PolynomialPair where
  toFun p := (a.re * p.1 + (X^(2*g+1)+C c)*a.im*p.2, a.re*p.2+a.im*p.1)
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r p := by
    apply Prod.ext <;> simp [Algebra.smul_def] <;> ring
theorem pairMul_eq_product (g : ℕ) (c : ℚ) (a : RationalJetRing (2*g+1) c)
    (p : PolynomialPair) :
    (⟨(pairMul g c a p).1,(pairMul g c a p).2⟩ : RationalJetRing (2*g+1) c) =
      a*⟨p.1,p.2⟩ := by
  apply QuadraticAlgebra.ext <;> simp [pairMul, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] <;> ring
noncomputable def scaleElement (g n : ℕ) (c : ℚ) :
    RationalJetRing (2*g+1) c := (-(2*rationalJetY (2*g+1) c))^n
theorem scalePairMul_injective (g n : ℕ) (c : ℚ) :
    Function.Injective (pairMul g c (scaleElement g n c)) := by
  let f := DotFaltInfinityField.affineToInfinityField g c
  have hy : rationalJetY (2*g+1) c ≠ 0 := by
    intro h
    have hz := congrArg QuadraticAlgebra.im h
    change (1 : ℚ[X]) = 0 at hz
    exact one_ne_zero hz
  have hy' : f (rationalJetY (2*g+1) c) ≠ 0 := by
    intro h
    exact hy (DotFaltInfinityField.affineToInfinityField_injective g c
      (h.trans (map_zero f).symm))
  have h2 : f (2 : RationalJetRing (2*g+1) c) =
      (2 : DotFaltInfinityField.InfinityField (DotFaltInfinityField.hyperW g c)) := by
    exact map_ofNat f 2
  have hmul2 : f (2*rationalJetY (2*g+1) c) = 2*f (rationalJetY (2*g+1) c) :=
    (map_mul f (2 : RationalJetRing (2*g+1) c) (rationalJetY (2*g+1) c)).trans
      (congrArg (fun a => a*f (rationalJetY (2*g+1) c)) h2)
  have hscale : f (scaleElement g n c) ≠ 0 := by
    rw [scaleElement,map_pow,map_neg,hmul2]
    exact pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy'))
  intro p q hp
  have hmul := congrArg (fun a : PolynomialPair =>
    (⟨a.1,a.2⟩ : RationalJetRing (2*g+1) c)) hp
  change (⟨(pairMul g c (scaleElement g n c) p).1,
      (pairMul g c (scaleElement g n c) p).2⟩ : RationalJetRing (2*g+1) c) =
    ⟨(pairMul g c (scaleElement g n c) q).1,
      (pairMul g c (scaleElement g n c) q).2⟩ at hmul
  rw [pairMul_eq_product,pairMul_eq_product] at hmul
  have hmap := congrArg f hmul
  simp only [map_mul] at hmap
  have he := DotFaltInfinityField.affineToInfinityField_injective g c
    (mul_left_cancel₀ hscale hmap)
  exact Prod.ext (congrArg QuadraticAlgebra.re he) (congrArg QuadraticAlgebra.im he)
variable {I : Type*}
theorem actualJetRow_mem_scaleRange {F : Type*} [Field F] [CharZero F]
    (g n : ℕ) (c : ℚ) (hc : c ≠ 0)
    (f : A (affine g c) →+* F) (hf : Function.Injective f)
    (hy : f (y (affine g c)) ≠ 0)
    (hJ : f ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    (i j r s : I → ℕ) (α : actualLowerKernels (2*g+1) n c i j r s n) :
    actualJetRow (2*g+1) n c i j r s n α.val ∈
      LinearMap.range (pairMul g c (scaleElement g n c)) := by
  let a := fun t => (⟨C (α.val t),0⟩ : RationalJetRing (2*g+1) c)
  let N := finiteAffineNumerator (2*g+1) n (rationalJetX (2*g+1) c)
    (rationalJetY (2*g+1) c) α.val.support a i j r s
  obtain ⟨z,hz⟩ := lowerKernel_branch_descends g n c hc f hf hy hJ α.val i j r s α.property
  have hrow := reducedToAffine_coeff g n n c α.val i j r s
  have he := congrArg (affineToReduced g c) (hrow.trans hz)
  change affineToReduced g c (reducedToAffine g c (N.coeff n)) =
    affineToReduced g c ((-(2*y (affine g c)))^n*z) at he
  rw [affineToReduced_left g c] at he
  simp only [map_mul,map_pow,map_neg,map_ofNat,affineToReduced_Y] at he
  let w := affineToReduced g c z
  refine ⟨(w.re,w.im),?_⟩
  rw [actualJetRow_eq_finite_coeff]
  have hp := pairMul_eq_product g c (scaleElement g n c) (w.re,w.im)
  have hN : N.coeff n = scaleElement g n c*w := he
  rw [← hN] at hp
  exact Prod.ext (congrArg QuadraticAlgebra.re hp) (congrArg QuadraticAlgebra.im hp)
noncomputable def normalizedActualRow (g n : ℕ) (c : ℚ) (i j r s : I → ℕ)
    (hRange : ∀ t : actualLowerKernels (2*g+1) n c i j r s n,
      actualJetRow (2*g+1) n c i j r s n t.val ∈
        LinearMap.range (pairMul g c (scaleElement g n c))) :
    actualLowerKernels (2*g+1) n c i j r s n →ₗ[ℚ] PolynomialPair :=
  ((LinearEquiv.ofInjective (pairMul g c (scaleElement g n c))
      (scalePairMul_injective g n c)).symm.toLinearMap).comp
    (((actualJetRow (2*g+1) n c i j r s n).comp
      (actualLowerKernels (2*g+1) n c i j r s n).subtype).codRestrict _ hRange)
theorem normalizedActualRow_renormalizes (g n : ℕ) (c : ℚ) (i j r s : I → ℕ)
    (hRange : ∀ t : actualLowerKernels (2*g+1) n c i j r s n,
      actualJetRow (2*g+1) n c i j r s n t.val ∈
        LinearMap.range (pairMul g c (scaleElement g n c)))
    (t : actualLowerKernels (2*g+1) n c i j r s n) :
    pairMul g c (scaleElement g n c) (normalizedActualRow g n c i j r s hRange t) =
      actualJetRow (2*g+1) n c i j r s n t.val := by
  let e := LinearEquiv.ofInjective (pairMul g c (scaleElement g n c))
      (scalePairMul_injective g n c)
  have he := congrArg Subtype.val (e.apply_symm_apply
    (⟨actualJetRow (2*g+1) n c i j r s n t.val,hRange t⟩ :
      LinearMap.range (pairMul g c (scaleElement g n c))))
  exact he
theorem normalizedActualRow_ker (g n : ℕ) (c : ℚ) (i j r s : I → ℕ)
    (hRange : ∀ t : actualLowerKernels (2*g+1) n c i j r s n,
      actualJetRow (2*g+1) n c i j r s n t.val ∈
        LinearMap.range (pairMul g c (scaleElement g n c))) :
    LinearMap.ker (normalizedActualRow g n c i j r s hRange) =
      LinearMap.ker ((actualJetRow (2*g+1) n c i j r s n).comp
        (actualLowerKernels (2*g+1) n c i j r s n).subtype) := by
  ext t
  simp only [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.coe_subtype]
  rw [← normalizedActualRow_renormalizes g n c i j r s hRange t]
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    exact scalePairMul_injective g n c (h.trans (map_zero _).symm)
end DotFaltActualInfinityJet
end

-- FaltAffineNumeratorDefinition
section
open Polynomial DotFaltActualInfinityJet
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
noncomputable def actualAffineNumeratorAtReciprocalField {I : Type*}
    (T : Finset I) (g : ℕ) (c : K) (α : I → K) (i j r s : I → ℕ) :
    PowerSeries (CurveField g c) :=
  let x := (curveU g c)⁻¹
  let y := curveY g c
  ∑ t ∈ T, PowerSeries.C (curveScalars g c (C (α t))) *
    (PowerSeries.C x)^(i t) * (PowerSeries.C y)^(j t) *
    (scaledAffineX x y)^(r t) * (scaledAffineY (2*g+1) x y)^(s t)
end DotFaltInfinityField
end

-- FaltActualRowFieldCoeff
section
open Polynomial DotFaltActualInfinityJet
namespace DotFaltInfinityField
private theorem inverse_eval_X_explicit {K : Type*} [Field K] :
    inverseAEval (X : K[X]) = (RatFunc.X : RatFunc K)⁻¹ :=
  Polynomial.aeval_X (RatFunc.X : RatFunc K)⁻¹
private theorem inverse_eval_C_explicit {K : Type*} [Field K] (a : K) :
    inverseAEval (C a) = algebraMap K[X] (RatFunc K) (C a) := by
  change Polynomial.aeval (RatFunc.X : RatFunc K)⁻¹ (C a) = _
  rw [Polynomial.aeval_C,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C]
theorem affineToInfinityField_X (g : ℕ) (c : ℚ) :
    affineToInfinityField g c (rationalJetX (2*g+1) c) = (curveU g c)⁻¹ := by
  rw [curveU, ← map_inv₀]
  apply QuadraticAlgebra.ext
  · change inverseAEval (X : ℚ[X]) = (RatFunc.X : RatFunc ℚ)⁻¹
    exact inverse_eval_X_explicit
  · change affineMultiplier g * inverseAEval (0 : ℚ[X]) = 0
    rw [map_zero,mul_zero]
theorem affineToInfinityField_Y (g : ℕ) (c : ℚ) :
    affineToInfinityField g c (rationalJetY (2*g+1) c) = curveY g c := by
  rw [curveY, curveU, ← map_inv₀, ← map_pow]
  apply QuadraticAlgebra.ext
  · change inverseAEval (0:ℚ[X]) = ((⟨0,1⟩ : CurveField g c) *
      (⟨(RatFunc.X : RatFunc ℚ)⁻¹^(g+1),0⟩ : CurveField g c)).re
    simp only [map_zero, QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero]
  · change affineMultiplier g * inverseAEval (1 : ℚ[X]) = ((⟨0,1⟩ : CurveField g c) *
      (⟨(RatFunc.X : RatFunc ℚ)⁻¹^(g+1),0⟩ : CurveField g c)).im
    simp only [map_one,mul_one,QuadraticAlgebra.im_mul, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    rfl
theorem affineToInfinityField_C (g : ℕ) (c a : ℚ) :
    affineToInfinityField g c (⟨C a,0⟩ : ReducedAffine g c) =
      curveScalars g c (C a) := by
  apply QuadraticAlgebra.ext
  · change inverseAEval (C a) = ((algebraMap ℚ[X] (RatFunc ℚ))) (C a)
    exact inverse_eval_C_explicit a
  · change affineMultiplier g * inverseAEval (0 : ℚ[X]) = 0
    rw [map_zero,mul_zero]
theorem exact_affine_row_field_coeff
    {I : Type*} (g m n : ℕ) (c : ℚ) (hn : n ≤ m)
    (α : I →₀ ℚ) (i j r s : I → ℕ) :
    let N := finiteAffineNumerator (2*g+1) m (rationalJetX (2*g+1) c)
      (rationalJetY (2*g+1) c) α.support (fun t => (⟨C (α t),0⟩ : ReducedAffine g c)) i j r s
    affineToInfinityField g c (N.coeff n) =
      (actualAffineNumeratorAtReciprocalField α.support g c α i j r s).coeff n := by
  intro N
  have he := finiteAffineNumerator_coeff_map (affineToInfinityField g c)
    (2*g+1) m n (rationalJetX (2*g+1) c) (rationalJetY (2*g+1) c)
    hn α.support (fun t => (⟨C (α t),0⟩ : ReducedAffine g c)) i j r s
  simpa only [N,actualAffineNumeratorAtReciprocalField,affineToInfinityField_X,
    affineToInfinityField_Y,affineToInfinityField_C] using he
end DotFaltInfinityField
end

-- FaltNormalizedActualFieldBridge
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltInfinityField
variable {I : Type*}
theorem normalizedActualRow_eq_finite_coeff (g n : ℕ) (c : ℚ)
    (i j r s : I → ℕ)
    (hRange : ∀ t : actualLowerKernels (2*g+1) n c i j r s n,
      actualJetRow (2*g+1) n c i j r s n t.val ∈
        LinearMap.range (pairMul g c (scaleElement g n c)))
    (α : actualLowerKernels (2*g+1) n c i j r s n) :
    let N := finiteAffineNumerator (2*g+1) n (rationalJetX (2*g+1) c)
      (rationalJetY (2*g+1) c) α.val.support
      (fun a => (⟨C (α.val a),0⟩ : ReducedAffine g c)) i j r s
    let pq := normalizedActualRow g n c i j r s hRange α
    N.coeff n = scaleElement g n c * (⟨pq.1,pq.2⟩ : ReducedAffine g c) := by
  intro N pq
  have he := normalizedActualRow_renormalizes g n c i j r s hRange α
  rw [actualJetRow_eq_finite_coeff] at he
  change pairMul g c (scaleElement g n c) pq =
    ((N.coeff n).re,(N.coeff n).im) at he
  have h := congrArg (fun p : PolynomialPair => (⟨p.1,p.2⟩ : ReducedAffine g c)) he
  change (⟨(pairMul g c (scaleElement g n c) pq).1,
    (pairMul g c (scaleElement g n c) pq).2⟩ : ReducedAffine g c) = N.coeff n at h
  rw [pairMul_eq_product] at h
  exact h.symm
theorem affineToInfinityField_scale (g n : ℕ) (c : ℚ) :
    affineToInfinityField g c (scaleElement g n c) = (-(2*curveY g c))^n := by
  let f := affineToInfinityField g c
  have h2 : f (2 : ReducedAffine g c) = (2 : CurveField g c) := map_ofNat f 2
  have hy : f (rationalJetY (2*g+1) c) = curveY g c := affineToInfinityField_Y g c
  have hm : f (2*rationalJetY (2*g+1) c) = 2*curveY g c :=
    (map_mul f _ _).trans (congrArg₂ (· * ·) h2 hy)
  unfold scaleElement
  change f ((-(2*rationalJetY (2*g+1) c))^n) = _
  rw [map_pow,map_neg,hm]
theorem actualLowerKernels_exact_vanishing (g n : ℕ) (c : ℚ)
    (i j r s : I → ℕ) (α : actualLowerKernels (2*g+1) n c i j r s n) :
    PowerSeries.X^n ∣ actualAffineNumeratorAtReciprocalField α.val.support
      g c α.val i j r s := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro t ht
  let N := finiteAffineNumerator (2*g+1) n (rationalJetX (2*g+1) c)
    (rationalJetY (2*g+1) c) α.val.support
    (fun a => (⟨C (α.val a),0⟩ : ReducedAffine g c)) i j r s
  have hfield := exact_affine_row_field_coeff g n t c ht.le α.val i j r s
  change affineToInfinityField g c (N.coeff t) = _ at hfield
  have hrow := (mem_actualLowerKernels_iff (2*g+1) n c i j r s n α.val).mp α.property t ht
  rw [actualJetRow_eq_finite_coeff] at hrow
  have hz : N.coeff t = 0 := by
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst hrow
    · exact congrArg Prod.snd hrow
  rw [← hfield,hz,map_zero]
theorem normalizedActualRow_exact_field (g n : ℕ) (c : ℚ)
    (i j r s : I → ℕ)
    (hRange : ∀ t : actualLowerKernels (2*g+1) n c i j r s n,
      actualJetRow (2*g+1) n c i j r s n t.val ∈
        LinearMap.range (pairMul g c (scaleElement g n c)))
    (α : actualLowerKernels (2*g+1) n c i j r s n) :
    let pq := normalizedActualRow g n c i j r s hRange α
    (actualAffineNumeratorAtReciprocalField α.val.support g c α.val i j r s).coeff n =
      (-(2*curveY g c))^n * affineToInfinityField g c (⟨pq.1,pq.2⟩ : ReducedAffine g c) := by
  intro pq
  let N := finiteAffineNumerator (2*g+1) n (rationalJetX (2*g+1) c)
    (rationalJetY (2*g+1) c) α.val.support
    (fun a => (⟨C (α.val a),0⟩ : ReducedAffine g c)) i j r s
  have hfield := exact_affine_row_field_coeff g n n c le_rfl α.val i j r s
  change affineToInfinityField g c (N.coeff n) = _ at hfield
  have hr := normalizedActualRow_eq_finite_coeff g n c i j r s hRange α
  change N.coeff n = _ at hr
  rw [← hfield,hr,map_mul,affineToInfinityField_scale]
end DotFaltActualInfinityJet
end

-- FaltActualAntidiagonalOrder
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltAuxiliarySection DotFaltInfinityField
variable {F : Type*} [Field F] [CharZero F]
theorem finiteAffineY_square_mod (d m : ℕ) (c x y : F) (hc : y^2 = x^d+c) :
    (X : F[X])^m ∣ (finiteAffineY d m x y)^2 -
      ((finiteAffineX x y)^d+C c) := by
  let A := (finiteAffineY d m x y)^2 - ((finiteAffineX x y)^d+C c)
  let H := Ideal.Quotient.mk (coefficientTail F (m+1))
  have h : H ((A : F[X]) : PowerSeries F) = H 0 := by
    simp only [A,Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_C,
      map_sub,map_add,map_pow,finiteAffineX_coe]
    change (H ((finiteAffineY d m x y : F[X]) : PowerSeries F))^2 -
      ((H (scaledAffineX x y))^d+H (PowerSeries.C c)) = H 0
    rw [finiteAffineY_tailQuot, ← map_pow, scaledAffineY_curve d c x y hc,
      map_add, map_pow, sub_self, map_zero]
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  have he := (tailQuot_eq_iff (m+1) _ _).mp h n (by omega)
  simpa only [A,Polynomial.coeff_coe,map_zero] using he
theorem finiteAffineY_eval_zero (d m : ℕ) (x y : F) :
    (finiteAffineY d m x y).eval 0 = -y := by
  have h := finiteAffineY_coeff_map (RingHom.id F) d m 0 x y (Nat.zero_le m)
  simpa only [RingHom.id_apply,coeff_zero_eq_eval_zero,
    PowerSeries.coeff_zero_eq_constantCoeff,scaledAffineY_constant] using h
theorem finiteAffineNumerator_dvd_of_series
    (d m : ℕ) (x y : F) {I : Type*} (T : Finset I)
    (α : I → F) (i j r s : I → ℕ)
    (h : PowerSeries.X^m ∣
      (∑ a ∈ T, PowerSeries.C (α a) * (PowerSeries.C x)^(i a) *
        (PowerSeries.C y)^(j a) * (scaledAffineX x y)^(r a) *
        (scaledAffineY d x y)^(s a) : PowerSeries F)) :
    (X : F[X])^m ∣ finiteAffineNumerator d m x y T α i j r s := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  have he := finiteAffineNumerator_coeff_map (RingHom.id F)
    d m n x y hn.le T α i j r s
  simpa only [RingHom.id_apply, (PowerSeries.X_pow_dvd_iff.mp h) n hn] using he
private theorem eval₂_preserves_parameter_power {R : Type*} [CommRing R]
    (f : F →+* R) (t : R) (m : ℕ) {P : F[X]} (hp : X^m ∣ P) :
    t^m ∣ P.eval₂ f t := by
  obtain ⟨Q,hQ⟩ := hp
  exact ⟨Q.eval₂ f t, by rw [hQ,eval₂_mul,eval₂_pow,eval₂_X]⟩
theorem numerator_order_on_generic_antidiagonal
    {R : Type*} [CommRing R] (f : F →+* R) (res : R →+* F)
    (hres : res.comp f = RingHom.id F)
    (hunit_res : ∀ a : R, res a ≠ 0 → IsUnit a)
    (d m : ℕ) (c x y : F) (hy : y ≠ 0) (hc : y^2 = x^d+c)
    (t x₂ y₂ : R) (ht : res t = 0) (hresy : res y₂ = -y)
    (hx₂ : x₂ = f x+f (4*y^2)*t) (hcurve : y₂^2 = x₂^d+f c)
    {I : Type*} (T : Finset I) (α : I → F) (i j r s : I → ℕ)
    (hrows : X^m ∣ finiteAffineNumerator d m x y T α i j r s) :
    t^m ∣ (∑ a ∈ T, f (α a) * (f x)^(i a) * (f y)^(j a) *
      x₂^(r a) * y₂^(s a)) := by
  let Y₀ := (finiteAffineY d m x y).eval₂ f t
  have hx : (finiteAffineX x y).eval₂ f t = x₂ := by
    rw [finiteAffineX,eval₂_add,eval₂_C,eval₂_mul,eval₂_C,eval₂_X,←hx₂]
  have hresY : res Y₀ = -y := by
    dsimp only [Y₀]
    rw [Polynomial.hom_eval₂,hres,ht]
    simpa only [Polynomial.eval₂_id] using finiteAffineY_eval_zero d m x y
  have hunit : IsUnit (y₂+Y₀) := by
    apply hunit_res
    rw [map_add,hresy,hresY]
    have hn : -(2*y) ≠ (0:F) := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
    convert hn using 1 <;> ring
  have hcurve' : t^m ∣ y₂^2-Y₀^2 := by
    have hq := eval₂_preserves_parameter_power f t m
      (finiteAffineY_square_mod d m c x y hc)
    rw [eval₂_sub,eval₂_pow,eval₂_add,eval₂_pow,hx,eval₂_C] at hq
    change t^m ∣ Y₀^2-(x₂^d+f c) at hq
    rw [←hcurve] at hq
    have hn := dvd_neg.mpr hq
    simpa only [neg_sub] using hn
  have hdiff : t^m ∣ y₂-Y₀ := by
    have hh := numerator_divisible_on_branch t y₂ Y₀ (-Y₀) 1 m hunit hcurve'
      (by simp)
    simpa [sub_eq_add_neg,add_comm] using hh
  let J := Ideal.span ({t^m} : Set R)
  let H := Ideal.Quotient.mk J
  have he : H y₂ = H Y₀ := (Ideal.Quotient.eq).mpr (Ideal.mem_span_singleton.mpr hdiff)
  have hEval := eval₂_preserves_parameter_power f t m hrows
  have h0 : H ((finiteAffineNumerator d m x y T α i j r s).eval₂ f t) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr hEval)
  refine Ideal.mem_span_singleton.mp ?_
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  change H _ = 0
  rw [← h0]
  unfold finiteAffineNumerator
  rw [eval₂_finsetSum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [eval₂_mul,eval₂_pow,eval₂_C,hx,map_mul,map_pow,he,Y₀]
theorem antidiagonal_generator_power_dvd
    {R : Type*} [CommRing R] (t x₁ y₁ x₂ y₂ c scale N : R)
    (d m : ℕ) (h₁ : y₁^2 = x₁^d+c) (h₂ : y₂^2 = x₂^d+c)
    (hx : x₂-x₁ = scale*t)
    (hs : IsUnit scale) (hsec : IsUnit (secantSum d x₁ x₂))
    (hN : t^m ∣ N) :
    (y₂+y₁)^m ∣ N := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hsec
  have h := secant_identity d c x₁ y₁ x₂ y₂ h₁ h₂
  rw [hx,←ha,←hb] at h
  have ht : t = (y₂+y₁) * ((y₂-y₁) * (↑((b*a)⁻¹):R)) := by
    calc
      _ = (↑(b*a):R) * t * (↑((b*a)⁻¹):R) := by
        have hu : (↑(b*a):R) * (↑((b*a)⁻¹):R) = 1 := by exact congrArg (fun w : Rˣ => (w:R)) (mul_inv_cancel (b*a))
        rw [mul_comm (↑(b*a):R) t,mul_assoc,hu,mul_one]
      _ = (↑b : R) * ((↑a : R)*t) * (↑((b*a)⁻¹):R) := by
        simp only [Units.val_mul]
        ac_rfl
      _ = (y₂-y₁)*(y₂+y₁)*(↑((b*a)⁻¹):R) := by rw [←h]
      _ = _ := by ring
  exact (pow_dvd_pow_of_dvd ⟨_,ht⟩ m).trans hN
theorem actual_lower_kernel_local_antidiagonal_order
    {R : Type*} [CommRing R] (g m : ℕ) (c : ℚ)
    (f : CurveField g c →+* R) (res : R →+* CurveField g c)
    (hres : res.comp f = RingHom.id (CurveField g c))
    (hunit_res : ∀ a : R, res a ≠ 0 → IsUnit a)
    (t x₂ y₂ : R) (ht : res t = 0) (hresy : res y₂ = -(curveY g c))
    (hx₂ : x₂ = f ((curveU g c)⁻¹)+f (4*(curveY g c)^2)*t)
    (hcurve : y₂^2 = x₂^(2*g+1)+f (curveScalars g c (C c)))
    {I : Type*} (i j r s : I → ℕ)
    (α : actualLowerKernels (2*g+1) m c i j r s m) :
    t^m ∣ (∑ a ∈ α.val.support, f (curveScalars g c (C (α.val a))) *
      (f ((curveU g c)⁻¹))^(i a) * (f (curveY g c))^(j a) *
      x₂^(r a) * y₂^(s a)) := by
  let y := curveY g c
  let x := (curveU g c)⁻¹
  let cF := curveScalars g c (C c)
  have hc : y^2 = x^(2*g+1)+cF := by
    unfold cF
    rw [curveScalars_C]
    exact curveY_sq g c
  have hvanish := actualLowerKernels_exact_vanishing g m c i j r s α
  have hrows := finiteAffineNumerator_dvd_of_series (2*g+1) m x y α.val.support
    (fun a => curveScalars g c (C (α.val a))) i j r s hvanish
  exact numerator_order_on_generic_antidiagonal f res hres hunit_res (2*g+1) m
    cF x y (curveY_ne_zero g c) hc t x₂ y₂ ht hresy hx₂ hcurve
    α.val.support (fun a => curveScalars g c (C (α.val a))) i j r s hrows
end DotFaltActualInfinityJet
end

-- FaltActualAntidiagonalGlobalMembership
section
namespace DotFaltActualAntidiagonal
open Polynomial DotFaltActualInfinityJet
variable {R : Type*} [CommRing R]
theorem ideal_mem_of_comaximal_away (J : Ideal R) (a b z : R) (hab : IsCoprime a b)
    (ha : algebraMap R (Localization.Away a) z ∈
      Ideal.map (algebraMap R (Localization.Away a)) J)
    (hb : algebraMap R (Localization.Away b) z ∈
      Ideal.map (algebraMap R (Localization.Away b)) J) :
    z ∈ J := by
  obtain ⟨a',ha',hza⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers a) (Localization.Away a) J z).mp ha
  obtain ⟨b',hb',hzb⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers b) (Localization.Away b) J z).mp hb
  obtain ⟨n,hn⟩ := ha'
  obtain ⟨m,hm⟩ := hb'
  rw [←hn] at hza
  rw [←hm] at hzb
  obtain ⟨u,v,hev⟩ := (hab.pow_left (m := n)).pow_right (n := m)
  have hu := J.mul_mem_left u hza
  have hv := J.mul_mem_left v hzb
  have he : u*(a^n*z)+v*(b^m*z) = z := by
    calc
      _ = (u*a^n+v*b^m)*z := by ring
      _ = _ := by rw [hev,one_mul]
  exact he ▸ J.add_mem hu hv
theorem unit_mod_ideal_power (I : Ideal R) (m : ℕ) (v u : R)
    (hu : IsUnit u) (hv : v-u ∈ I) : IsUnit (Ideal.Quotient.mk (I^m) v) := by
  let Q := Ideal.Quotient.mk (I^m)
  have hnil : IsNilpotent (Q (v-u)) :=
    ⟨m,by rw [←map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hv m)⟩
  have hunit := hnil.isUnit_add_left_of_commute (IsUnit.map Q hu) (Commute.all _ _)
  have he : u + (v-u) = v := by abel
  simpa only [←map_add,he] using hunit
variable {F : Type*} [CommRing F]
theorem finiteCatalan_square_mod_commRing (d m : ℕ) (c x y : F) (hc : y^2=x^d+c) :
    (X : F[X])^m ∣ (finiteAffineY d m x y)^2 - ((finiteAffineX x y)^d+C c) := by
  let B := finiteAffineX x y
  let U := finiteAffineArgument d x y
  let W := (PowerSeries.trunc (m+1)
    (DotFaltAuxiliarySection.signedCatalanRoot : PowerSeries F)).comp U
  have hU : (X:F[X]) ∣ U := dvd_mul_right _ _
  have hW := DotFaltAuxiliarySection.signedCatalanRoot_actual_substitution U (m+1) hU
  have hW' : (X : F[X])^m ∣ W^2-(1+4*U) :=
    (by rw [pow_succ]; exact dvd_mul_right _ _ : (X:F[X])^m ∣ X^(m+1)).trans hW
  have hh := DotFaltAuxiliarySection.power_difference d B (C x)
  have hx : B-C x = C (4*y^2)*X := by dsimp [B,finiteAffineX]; ring
  rw [hx,map_mul,map_ofNat,map_pow] at hh
  have hc' : (C y)^2 = (C x)^d+C c := by rw [←map_pow,hc,map_add,map_pow]
  have hB : B^d+C c = (C y)^2*(1+4*U) := by
    change B^d+C c = _
    dsimp only [U,finiteAffineArgument]
    linear_combination -hh-hc'
  change (X:F[X])^m ∣ (C (-y)*W)^2-(B^d+C c)
  rw [hB,show (C (-y)*W)^2-(C y)^2*(1+4*U) =
    (C y)^2*(W^2-(1+4*U)) by rw [map_neg]; ring]
  exact dvd_mul_of_dvd_right hW' _
theorem finiteCatalan_eval_zero_commRing (d m : ℕ) (x y : F) :
    (finiteAffineY d m x y).eval 0 = -y := by
  have hU : (finiteAffineArgument d x y).eval 0 = 0 := by simp [finiteAffineArgument]
  rw [finiteAffineY,eval_mul,eval_C,eval_comp,hU,←coeff_zero_eq_eval_zero,
    PowerSeries.coeff_trunc,if_pos (Nat.zero_lt_succ m),
    DotFaltAuxiliarySection.coeff_signedCatalanRoot_zero,mul_one]
theorem numerator_mem_power_off_branch (f : F →+* R) (I : Ideal R)
    (d m : ℕ) (c x₁ y₁ : F) (hy : IsUnit (f (-(2*y₁)))) (hc : y₁^2 = x₁^d+c)
    (t x₂ y₂ : R) (ht : t ∈ I) (hyI : y₂+f y₁ ∈ I)
    (hx₂ : x₂ = f x₁+f (4*y₁^2)*t) (hcurve : y₂^2 = x₂^d+f c)
    {ι : Type*} (T : Finset ι) (α : ι → F) (i j r s : ι → ℕ)
    (hrows : X^m ∣ finiteAffineNumerator d m x₁ y₁ T α i j r s) :
    (∑ a ∈ T, f (α a) * (f x₁)^(i a) * (f y₁)^(j a) *
      x₂^(r a) * y₂^(s a)) ∈ I^m := by
  let Y₀ := (finiteAffineY d m x₁ y₁).eval₂ f t
  let Q := Ideal.Quotient.mk (I^m)
  let Q₁ := Ideal.Quotient.mk I
  have hx : (finiteAffineX x₁ y₁).eval₂ f t = x₂ := by
    rw [finiteAffineX,eval₂_add,eval₂_C,eval₂_mul,eval₂_C,eval₂_X,←hx₂]
  have ht₁ : Q₁ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hY₀mod : Y₀ + f y₁ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q₁ (Y₀+f y₁)=0
    rw [map_add]
    dsimp only [Y₀]
    rw [Polynomial.hom_eval₂,ht₁,←map_zero (Q₁.comp f),Polynomial.eval₂_at_apply,
      finiteCatalan_eval_zero_commRing,map_neg,RingHom.comp_apply,neg_add_cancel] <;> simp
  have hu : IsUnit (Q (y₂+Y₀)) := by
    apply unit_mod_ideal_power I m _ (f (-(2*y₁)))
    · exact hy
    · rw [map_neg,map_mul,map_ofNat]
      have he : y₂+Y₀ - -(2*f y₁) = (y₂+f y₁)+(Y₀+f y₁) := by ring
      rw [he]
      exact I.add_mem hyI hY₀mod
  have hsq : Y₀^2-y₂^2 ∈ I^m := by
    obtain ⟨W,hW⟩ := finiteCatalan_square_mod_commRing d m c x₁ y₁ hc
    have h := congrArg (fun P : F[X] => P.eval₂ f t) hW
    simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_add,eval₂_X,eval₂_C,hx,←hcurve,Y₀] at h
    change Y₀^2-y₂^2 = t^m * W.eval₂ f t at h
    rw [h]
    exact (I^m).mul_mem_right _ (Ideal.pow_mem_pow ht m)
  have hdiff : Q y₂ = Q Y₀ := by
    obtain ⟨u,hu'⟩ := hu
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hsq
    change Q (Y₀^2-y₂^2) = 0 at h
    rw [map_sub,map_pow,map_pow] at h
    have hzero : (Q y₂-Q Y₀)*(u : R ⧸ I^m) = 0 := by
      rw [hu',map_add,show (Q y₂-Q Y₀)*(Q y₂+Q Y₀) = -(Q Y₀^2-Q y₂^2) by ring,
        h,neg_zero]
    have hh := congrArg (fun a : R ⧸ I^m => a*(↑(u⁻¹):R ⧸ I^m)) hzero
    have huinv : (u : R ⧸ I^m)*(↑(u⁻¹):R ⧸ I^m)=1 := by simp
    rw [mul_assoc,huinv,mul_one,zero_mul] at hh
    exact sub_eq_zero.mp hh
  have htrunc : (finiteAffineNumerator d m x₁ y₁ T α i j r s).eval₂ f t ∈ I^m := by
    obtain ⟨W,hW⟩ := hrows
    rw [hW,eval₂_mul,eval₂_pow,eval₂_X]
    exact (I^m).mul_mem_right _ (Ideal.pow_mem_pow ht m)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q _ = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem.mpr htrunc]
  unfold finiteAffineNumerator
  rw [eval₂_finsetSum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [eval₂_mul,eval₂_pow,eval₂_C,hx,map_mul,map_pow,hdiff,Y₀] <;> rfl
end DotFaltActualAntidiagonal
end
