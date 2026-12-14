import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk015

-- FaltTrimRationalRothBudget
section
namespace DotFaltRationalRoth
theorem height_lower {a h g E B : ℝ} (hg : 0 < g) (ha : 1 ≤ a) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hbig : 2*E+B ≤ a/(2*g))
    (hcompare : |h-a^2/g| ≤ E*(1+a)+B) :
    a^2/(2*g) ≤ h := by
  have hloss : E*(1+a)+B ≤ (2*E+B)*a := by
    have h₁ := mul_le_mul_of_nonneg_left ha hE
    have h₂ := mul_le_mul_of_nonneg_left ha hB
    linarith only [h₁, h₂]
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hscaled := mul_le_mul_of_nonneg_right hbig ha0
  have heq : a/(2*g)*a = a^2/(2*g) := by ring
  rw [heq] at hscaled
  have hhalf : a^2/g = 2*(a^2/(2*g)) := by field_simp
  have hlo := (abs_le.mp hcompare).1
  linarith only [hlo, hloss, hscaled, hhalf]
theorem rounded_weights {a b D lam N d1 d2 : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hD : 0 ≤ D) (hlam : 1 ≤ lam) (hN : 0 ≤ N) (hDlarge : 2*N*b^2 ≤ D)
    (h1lo : lam*D/a^2 ≤ d1) (h1hi : d1 ≤ lam*D/a^2+N)
    (h2lo : lam*D/b^2-N ≤ d2) (h2hi : d2 ≤ lam*D/b^2) :
    d1*a^2 ≤ 3*d2*b^2 ∧ d2*b^2 ≤ d1*a^2 := by
  have hb := ha.trans_le hab
  have hpa := sq_pos_of_pos ha
  have hpb := sq_pos_of_pos hb
  have hsq : a^2 ≤ b^2 := by gcongr
  have hlow1 := (div_le_iff₀ hpa).mp h1lo
  have hhi2 := (le_div_iff₀ hpb).mp h2hi
  have hW : N*b^2 ≤ lam*D/2 := by
    have hl := mul_le_mul_of_nonneg_right hlam hD
    nlinarith only [hDlarge, hl]
  have hWa := (mul_le_mul_of_nonneg_left hsq hN).trans hW
  have hup : d1*a^2 ≤ lam*D+N*a^2 := by
    have hmul := mul_le_mul_of_nonneg_right h1hi hpa.le
    have e : (lam*D/a^2+N)*a^2 = lam*D+N*a^2 := by field_simp
    exact e ▸ hmul
  have hlo : lam*D-N*b^2 ≤ d2*b^2 := by
    have hmul := mul_le_mul_of_nonneg_right h2lo hpb.le
    have e : (lam*D/b^2-N)*b^2 = lam*D-N*b^2 := by field_simp
    exact e ▸ hmul
  constructor
  · linarith only [hup, hlo, hW, hWa]
  · exact hhi2.trans hlow1
theorem roth_hypotheses {a b g haff hbff d1 d2 r1 r2 L U H hT eps : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hL : 0 < L) (hU : 0 ≤ U) (heps : 0 < eps)
    (hpts1 : a^2/(2*g) ≤ haff) (hpts2 : b^2/(2*g) ≤ hbff)
    (hD : d1*a^2 ≤ 3*d2*b^2) (hratioD : d2*b^2 ≤ d1*a^2)
    (hr1lo : L*d1 ≤ r1) (hr1hi : r1 ≤ U*d1)
    (hr2lo : L*d2 ≤ r2) (hr2hi : r2 ≤ U*d2)
    (hHt : hT ≤ H*d1) (hratio : U*a^2 ≤ L*eps^2*b^2)
    (hbig : 6*g*(H+4*U) ≤ eps^2*L*a^2) :
    r2/r1 ≤ eps^2 ∧
      (eps^2)⁻¹*(hT+4*r1) ≤ r1*haff ∧ (eps^2)⁻¹*(hT+4*r1) ≤ r2*hbff := by
  have hr1 : 0 < r1 := (mul_pos hL hd1).trans_le hr1lo
  have hr2 : 0 < r2 := (mul_pos hL hd2).trans_le hr2lo
  have hnum : hT+4*r1 ≤ (H+4*U)*d1 := by linarith only [hHt,hr1hi]
  have hscale : (H+4*U)*d1 ≤ eps^2*(L*(d1*a^2)/(6*g)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 6*g)]
    nlinarith only [mul_le_mul_of_nonneg_right hbig hd1.le]
  have hcore : (eps^2)⁻¹*(hT+4*r1) ≤ L*(d1*a^2)/(6*g) := by
    rw [inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos heps)]
    exact hnum.trans (by simpa [mul_comm] using hscale)
  have hx : L*(d1*a^2)/(6*g) ≤ r1*haff := by
    have hp : 0 ≤ a^2/(2*g) := by positivity
    calc
      _ ≤ (L*d1)*(a^2/(2*g)) := by
        rw [div_le_iff₀ (by positivity : 0 < 6*g)]
        have ee : L*d1*(a^2/(2*g))*(6*g) = 3*(L*(d1*a^2)) := by field_simp; norm_num
        rw [ee]
        nlinarith [mul_nonneg (mul_nonneg hL.le hd1.le) (sq_nonneg a)]
      _ ≤ r1*(a^2/(2*g)) := mul_le_mul_of_nonneg_right hr1lo hp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpts1 hr1.le
  have hy : L*(d1*a^2)/(6*g) ≤ r2*hbff := by
    have hp : 0 ≤ b^2/(2*g) := by positivity
    calc
      _ ≤ (L*d2)*(b^2/(2*g)) := by
        rw [div_le_iff₀ (by positivity : 0 < 6*g)]
        have ee : L*d2*(b^2/(2*g))*(6*g) = L*(3*d2*b^2) := by field_simp; norm_num
        rw [ee]
        exact mul_le_mul_of_nonneg_left hD hL.le
      _ ≤ r2*(b^2/(2*g)) := mul_le_mul_of_nonneg_right hr2lo hp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpts2 hr2.le
  refine ⟨?_, hcore.trans hx, hcore.trans hy⟩
  rw [div_le_iff₀ hr1]
  apply hr2hi.trans
  have hfirst := mul_le_mul_of_nonneg_left hratioD hU
  have hsecond := mul_le_mul_of_nonneg_right hratio hd1.le
  have hthird := mul_le_mul_of_nonneg_left hr1lo (sq_nonneg eps)
  have hthird' := mul_le_mul_of_nonneg_right hthird (sq_nonneg b)
  have hh : (U*d2)*b^2 ≤ (eps^2*r1)*b^2 := by
    nlinarith only [hfirst,hsecond,hthird']
  by_contra! hbad
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hbad (sq_pos_of_pos hb))
end DotFaltRationalRoth
end

-- FaltTrimRothNormInputs
section
namespace DotFaltRothNormInputs
open DotFaltNormDegree DotFaltNormHeight DotFaltRothProjectiveHeight
abbrev IntPoly := MvPolynomial (Fin 2) ℤ
abbrev RatPoly := MvPolynomial (Fin 2) ℚ
def InWeightedBox (f h A B C E : IntPoly) (m : Fin 2 → ℕ) : Prop :=
  ∀ i, 2*A.degreeOf i ≤ m i ∧
    2*B.degreeOf i + f.degreeOf i ≤ m i ∧
    2*C.degreeOf i + h.degreeOf i ≤ m i ∧
    2*E.degreeOf i + f.degreeOf i + h.degreeOf i ≤ m i
noncomputable def rationalNorm (f h A B C E : IntPoly) : RatPoly :=
  MvPolynomial.map (Int.castRingHom ℚ) (quartic f h A B C E)
theorem rationalNorm_degree {f h A B C E : IntPoly} {m : Fin 2 → ℕ}
    (hm : InWeightedBox f h A B C E m) :
    ∀ i, (rationalNorm f h A B C E).degreeOf i ≤ 2*m i := by
  intro i
  obtain ⟨hA,hB,hC,hE⟩ := hm i
  unfold rationalNorm MvPolynomial.degreeOf
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [MvPolynomial.degrees_map_of_injective _ hi]
  exact quartic_degreeOf i f h A B C E (m i) hA hB hC hE
noncomputable def radicandCost (f h : IntPoly) : ℝ :=
  Real.log 2 + 2*Real.log (1+len f) + 2*Real.log (1+len h)
theorem radicandCost_nonneg (f h : IntPoly) : 0 ≤ radicandCost f h := by
  unfold radicandCost
  have hf : 1 ≤ 1+len f := by linarith [len_nonneg f]
  have hh : 1 ≤ 1+len h := by linarith [len_nonneg h]
  linarith [Real.log_nonneg (by norm_num : 1 ≤ (2:ℝ)), Real.log_nonneg hf, Real.log_nonneg hh]
theorem rationalNorm_height {f h A B C E : IntPoly} {M L d : ℝ}
    (hnz : rationalNorm f h A B C E ≠ 0)
    (hM : 0 < M) (hA : len A ≤ M) (hB : len B ≤ M)
    (hC : len C ≤ M) (hE : len E ≤ M)
    (hd : 1 ≤ d) (hL : Real.log M ≤ L*d) :
    (AddMonoidAlgebra.coeff (rationalNorm f h A B C E)).logHeight ≤
      (radicandCost f h+4*L)*d := by
  have ht := cleared_norm_logHeight_le f h A B C E hM hA hB hC hE hnz
  have hcost := mul_le_mul_of_nonneg_left hd (radicandCost_nonneg f h)
  change (AddMonoidAlgebra.coeff (rationalNorm f h A B C E)).logHeight ≤
    radicandCost f h + 4*Real.log M at ht
  nlinarith only [ht, hL, hcost]
theorem actual_roth_preconditions
    {f h A B C E : IntPoly} {N d0 d1 : ℕ}
    {a b g hx hy eps M L : ℝ}
    (hN : 0 < N) (hd0 : 0 < d0) (hd1 : 0 < d1)
    (hbox : InWeightedBox f h A B C E ![N*d0,N*d1])
    (hnz : rationalNorm f h A B C E ≠ 0)
    (hM : 0 < M) (hA : len A ≤ M) (hB : len B ≤ M)
    (hC : len C ≤ M) (hE : len E ≤ M)
    (hL : Real.log M ≤ L*d0)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (heps : 0 < eps)
    (hx0 : a^2/(2*g) ≤ hx) (hy0 : b^2/(2*g) ≤ hy)
    (hweights : (d0:ℝ)*a^2 ≤ 3*d1*b^2) (hweights' : (d1:ℝ)*b^2 ≤ d0*a^2)
    (hsep : a^2 ≤ eps^2*b^2)
    (hthreshold : 6*g*(radicandCost f h+4*L+8*N) ≤ eps^2*(2*N)*a^2) :
    let T := rationalNorm f h A B C E
    let r0 : ℕ := 2*N*d0
    let r1 : ℕ := 2*N*d1
    let ht := (AddMonoidAlgebra.coeff T).logHeight
    T ≠ 0 ∧ T.degreeOf 0 ≤ r0 ∧ T.degreeOf 1 ≤ r1 ∧
      0 < r0 ∧ 0 < r1 ∧ (r1:ℝ)/r0 ≤ eps^2 ∧
      (eps^2)⁻¹*(ht+4*r0) ≤ r0*hx ∧ (eps^2)⁻¹*(ht+4*r0) ≤ r1*hy := by
  have h0 : (1:ℝ) ≤ d0 := by exact_mod_cast hd0
  have hb0 : (0:ℝ) < d0 := by exact_mod_cast hd0
  have hb1 : (0:ℝ) < d1 := by exact_mod_cast hd1
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hdegree := rationalNorm_degree hbox
  have hheight := rationalNorm_height hnz hM hA hB hC hE h0 hL
  have hrsep : 2*(N:ℝ)*a^2 ≤ 2*N*eps^2*b^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsep (by positivity : 0 ≤ 2*(N:ℝ))]
  have hrth : 6*g*(radicandCost f h+4*L+4*(2*N)) ≤ eps^2*(2*N)*a^2 := by
    nlinarith only [hthreshold]
  have eq0 : ((2*N*d0 : ℕ):ℝ) = 2*(N:ℝ)*d0 := by simp
  have eq1 : ((2*N*d1 : ℕ):ℝ) = 2*(N:ℝ)*d1 := by simp
  obtain ⟨hR,hR0,hR1⟩ := DotFaltRationalRoth.roth_hypotheses ha hb hg hb0 hb1
    (by positivity : 0 < 2*(N:ℝ)) (by positivity : 0 ≤ 2*(N:ℝ)) heps
    hx0 hy0 hweights hweights' le_rfl le_rfl le_rfl le_rfl hheight hrsep hrth
  refine ⟨hnz,?_,?_,by positivity,by positivity,?_,?_,?_⟩
  · simpa [Nat.mul_assoc] using hdegree 0
  · simpa [Nat.mul_assoc] using hdegree 1
  · simpa only [eq0,eq1] using hR
  · simpa only [eq0] using hR0
  · simpa only [eq0,eq1] using hR1
end DotFaltRothNormInputs
end

-- FaltActualNumeratorComponentBounds
section
namespace DotFaltAuxiliarySection
open MvPolynomial DotFaltNormHeight DotFaltRothNormInputs
open scoped BigOperators
noncomputable def intNumeratorComponent {g A B : ℕ}
    (t : NumeratorColumn g A B → ℤ) (a b : ℕ) : IntPoly :=
  ∑ j : NumeratorColumn g A B,
    if monoYPow j.1 = a ∧ monoYPow j.2 = b then monomial (columnXPowers j) (t j) else 0
theorem map_intNumeratorComponent {g A B : ℕ}
    (t : NumeratorColumn g A B → ℤ) (a b : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (intNumeratorComponent t a b) =
      numeratorComponent (Finsupp.equivFunOnFinite.symm (fun j => (t j : ℚ))) a b := by
  classical
  unfold intNumeratorComponent numeratorComponent
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : monoYPow j.1 = a ∧ monoYPow j.2 = b
  · simp [hj, MvPolynomial.map_monomial]
  · simp [hj]
private theorem len_int_monomial (s : Fin 2 →₀ ℕ) (n : ℤ) :
    len (monomial s n) ≤ ‖n‖ := by
  classical
  have H : (monomial s n).support ⊆ {s} := support_monomial_subset
  unfold len
  rw [Finset.sum_subset H (fun j _ hj => by simp [notMem_support_iff.1 hj])]
  simp
theorem intNumeratorComponent_length {g A B : ℕ}
    (t : NumeratorColumn g A B → ℤ) (a b : ℕ) :
    len (intNumeratorComponent t a b) ≤ Fintype.card (NumeratorColumn g A B) * ‖t‖ := by
  classical
  unfold intNumeratorComponent
  refine (Finset.le_sum_of_subadditive len (by simp [len]) len_add _ _).trans ?_
  have hnorm : (∑ j : NumeratorColumn g A B, ‖t j‖) ≤ Fintype.card (NumeratorColumn g A B) * ‖t‖ := by
    simpa only [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm t
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hnorm
  by_cases hj : monoYPow j.1 = a ∧ monoYPow j.2 = b
  · simpa only [if_pos hj] using len_int_monomial (columnXPowers j) (t j)
  · simp [hj,len]
private theorem deg_monomial_upper {i : Fin 2} (s : Fin 2 →₀ ℕ) (n : ℤ) :
    (monomial s n).degreeOf i ≤ s i := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [degreeOf_monomial_eq s i hn]
theorem intNumeratorComponent_weight {g A B : ℕ}
    (t : NumeratorColumn g A B → ℤ) (a b : ℕ)
    (ha : (2*g+1)*a ≤ A) (hb : (2*g+1)*b ≤ B) :
    2*(intNumeratorComponent t a b).degreeOf 1+(2*g+1)*a ≤ A ∧
    2*(intNumeratorComponent t a b).degreeOf 0+(2*g+1)*b ≤ B := by
  classical
  have col {i : Fin 2} (M : ℕ) (hM : ∀ j : NumeratorColumn g A B,
      monoYPow j.1 = a ∧ monoYPow j.2 = b → columnXPowers j i ≤ M) :
      (intNumeratorComponent t a b).degreeOf i ≤ M := by
    unfold intNumeratorComponent
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro j _
    by_cases h : monoYPow j.1 = a ∧ monoYPow j.2 = b
    · simpa only [if_pos h] using
        (deg_monomial_upper (i := i) (columnXPowers j) (t j)).trans (hM j h)
    · simp [h]
  have hleft := col (i := 1) ((A-(2*g+1)*a)/2) (fun j hj => by
    have h := mono_weight j.1
    rw [hj.1] at h
    simp [columnXPowers,Finsupp.single_apply]
    omega)
  have hright := col (i := 0) ((B-(2*g+1)*b)/2) (fun j hj => by
    have h := mono_weight j.2
    rw [hj.2] at h
    simp [columnXPowers,Finsupp.single_apply]
    omega)
  omega
theorem intNumeratorComponent_rothBox {g A B : ℕ} (c : ℤ)
    (t : NumeratorColumn g A B → ℤ) (hA : 2*g+1 ≤ A) (hB : 2*g+1 ≤ B) :
    InWeightedBox (X 1 ^ (2*g+1) + C c) (X 0 ^ (2*g+1) + C c)
      (intNumeratorComponent t 0 0) (intNumeratorComponent t 1 0)
      (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1) ![B,A] := by
  have d0 (i j : Fin 2) :
      (X j ^ (2*g+1) + C c : IntPoly).degreeOf i ≤ (2*g+1)*(if i=j then 1 else 0) := by
    classical
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X])
    · change (MvPolynomial.C c : IntPoly).degreeOf i ≤ _
      rw [degreeOf_C]
      exact Nat.zero_le _
  have h00 := intNumeratorComponent_weight t 0 0 (by simp) (by simp)
  have h10 := intNumeratorComponent_weight t 1 0 (by simpa using hA) (by simp)
  have h01 := intNumeratorComponent_weight t 0 1 (by simp) (by simpa using hB)
  have h11 := intNumeratorComponent_weight t 1 1 (by simpa using hA) (by simpa using hB)
  intro i
  fin_cases i
  · have hl := d0 0 1
    have hr := d0 0 0
    simp only [(show (0:Fin 2) ≠ 1 by decide), (show (1:Fin 2) ≠ 0 by decide),
      if_false, if_true, mul_zero, mul_one] at hl hr
    change 2*(intNumeratorComponent t 0 0).degreeOf 0 ≤ B ∧
      2*(intNumeratorComponent t 1 0).degreeOf 0+(X 1^(2*g+1)+C c : IntPoly).degreeOf 0 ≤ B ∧
      2*(intNumeratorComponent t 0 1).degreeOf 0+(X 0^(2*g+1)+C c : IntPoly).degreeOf 0 ≤ B ∧
      2*(intNumeratorComponent t 1 1).degreeOf 0+(X 1^(2*g+1)+C c : IntPoly).degreeOf 0+
        (X 0^(2*g+1)+C c : IntPoly).degreeOf 0 ≤ B
    exact ⟨by omega,by omega,by omega,by omega⟩
  · have hl := d0 1 1
    have hr := d0 1 0
    simp only [(show (0:Fin 2) ≠ 1 by decide), (show (1:Fin 2) ≠ 0 by decide),
      if_false, if_true, mul_zero, mul_one] at hl hr
    change 2*(intNumeratorComponent t 0 0).degreeOf 1 ≤ A ∧
      2*(intNumeratorComponent t 1 0).degreeOf 1+(X 1^(2*g+1)+C c : IntPoly).degreeOf 1 ≤ A ∧
      2*(intNumeratorComponent t 0 1).degreeOf 1+(X 0^(2*g+1)+C c : IntPoly).degreeOf 1 ≤ A ∧
      2*(intNumeratorComponent t 1 1).degreeOf 1+(X 1^(2*g+1)+C c : IntPoly).degreeOf 1+
        (X 0^(2*g+1)+C c : IntPoly).degreeOf 1 ≤ A
    exact ⟨by omega,by omega,by omega,by omega⟩
end DotFaltAuxiliarySection
end

-- FaltActualQuarticIntNumeratorFactor
section
namespace DotFaltAuxiliarySection
open DotFaltActualInfinityJet DotFaltNormDegree DotFaltRothNormInputs
theorem intNumeratorNorm_diag_dvd {g A B m : ℕ} (c : ℤ)
    (t : NumeratorColumn g A B → ℤ)
    (ht : Finsupp.equivFunOnFinite.symm (fun j => (t j : ℚ)) ∈
      actualLowerKernels (2*g+1) m (c : ℚ)
        (fun j : NumeratorColumn g A B => monoXPow j.1)
        (fun j => monoYPow j.1) (fun j => monoXPow j.2) (fun j => monoYPow j.2) m) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2))^(2*m) ∣
      quartic (MvPolynomial.X 1 ^ (2*g+1) + MvPolynomial.C c)
        (MvPolynomial.X 0 ^ (2*g+1) + MvPolynomial.C c)
        (intNumeratorComponent t 0 0) (intNumeratorComponent t 1 0)
        (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1) := by
  apply reflect_integral_bivariate_diagonal
  let E := nestedColumnPolynomial.comp (MvPolynomial.map (Int.castRingHom ℚ))
  change _ ∣ E (quartic _ _ _ _ _ _)
  have hQ := actual_quartic_has_doubled_diagonal_factor g A B m (c:ℚ) ⟨_,ht⟩
  let α := Finsupp.equivFunOnFinite.symm (fun j => (t j : ℚ))
  have hE (a b : ℕ) : E (intNumeratorComponent t a b) =
      nestedColumnPolynomial (numeratorComponent α a b) := by
    exact congrArg nestedColumnPolynomial (map_intNumeratorComponent t a b)
  have hc : E (MvPolynomial.C c) = Polynomial.C (Polynomial.C (c:ℚ)) := by
    simp [E,nestedColumnPolynomial_C]
  have h0 : E (MvPolynomial.X (0:Fin 2)) = Polynomial.X := by
    simp [E,nestedColumnPolynomial_X₂]
  have h1 : E (MvPolynomial.X (1:Fin 2)) = Polynomial.C Polynomial.X := by
    simp [E,nestedColumnPolynomial_X₁]
  rw [map_quartic,map_add,map_add,map_pow,map_pow,h0,h1,hc,hE,hE,hE,hE,
    ← Polynomial.C_pow,← Polynomial.C_add]
  exact hQ
end DotFaltAuxiliarySection
end

-- FaltActualQuarticNonzeroBridge
section
namespace DotFaltAuxiliarySection
open Polynomial DotFaltNormDegree
variable {K : Type*} [Field K]
theorem innerRational_X (i : Fin 1) :
    innerRational (MvPolynomial.X i : MvPolynomial (Fin 1) K) = RatFunc.X := by
  change algebraMap K[X] (RatFunc K)
    (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.X i)) = _
  rw [MvPolynomial.eval₂_X, RatFunc.algebraMap_X]
theorem productRational_X0 :
    productRational (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = RatFunc.X := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    (Polynomial.map innerRational ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X 0))) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, RatFunc.algebraMap_X]
theorem productRational_X1 :
    productRational (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = RatFunc.C (RatFunc.X : RatFunc K) := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    (Polynomial.map innerRational
      ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X (Fin.succ (0 : Fin 1))))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, innerRational_X, RatFunc.algebraMap_C]
theorem productRational_C (c : K) :
    productRational (MvPolynomial.C c : MvPolynomial (Fin 2) K) = RatFunc.C (RatFunc.C c) := by
  have h : (MvPolynomial.finSuccEquiv K 1) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := by
    apply (MvPolynomial.finSuccEquiv K 1).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (DFunLike.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := K) 1) c).symm
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    (Polynomial.map innerRational ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.C c))) = _
  rw [h, Polynomial.map_C, RatFunc.algebraMap_C]
  congr 1
  change algebraMap K[X] (RatFunc K)
    (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.C c)) = _
  rw [MvPolynomial.eval₂_C, RatFunc.algebraMap_C]
theorem quartic_is_actual_product_norm {g A B : ℕ} (c : K)
    (w : NumeratorColumn g A B →₀ K) :
    productRational (quartic
      (MvPolynomial.X 1 ^ (2*g+1) + MvPolynomial.C c)
      (MvPolynomial.X 0 ^ (2*g+1) + MvPolynomial.C c)
      (numeratorComponent w 0 0) (numeratorComponent w 1 0)
      (numeratorComponent w 0 1) (numeratorComponent w 1 1)) =
        Algebra.norm (RatFunc (RatFunc K)) (actualProductNumerator c w) := by
  simp only [map_quartic, map_add, map_pow,
    productRational_X0, productRational_X1, productRational_C]
  unfold actualProductNumerator
  rw [DotFaltProductNorm.algebra_norm_formula]
  simp only [DotFaltNormDegree.quartic, productCurveLeft, productCurveRight, map_add, map_pow]
end DotFaltAuxiliarySection
end

-- FaltActualVectorToNumerator
section
open Matrix DotFaltActualInfinityJet
open scoped BigOperators
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
variable {I : Type*} [Fintype I]
theorem actual_lower_of_integer_solution (d m : ℕ) (c : ℤ) (i j r s : I → ℕ)
    (t : I → ℤ) (ht : t ≠ 0) (hMt : actualIntegerJetMatrix d m c i j r s *ᵥ t = 0) :
    ∃ w : I →₀ ℚ, w ≠ 0 ∧ (∀ a, w a = (t a : ℚ)) ∧
      w ∈ actualLowerKernels d m (c:ℚ) i j r s m := by
  let M := actualIntegerJetMatrix d m c i j r s
  let tq : I → ℚ := fun a => (t a : ℚ)
  have h0 : ((M.map (fun z : ℤ => (z : ℚ))).mulVecLin tq) = 0 := by
    ext row
    have he := congrFun hMt row
    change (∑ a, M row a * t a) = 0 at he
    change (∑ a, (M row a : ℚ) * (t a : ℚ)) = 0
    exact_mod_cast he
  have hmem : tq ∈ (actualLowerKernels d m (c:ℚ) i j r s m).map
      (Finsupp.linearEquivFunOnFinite ℚ ℚ I).toLinearMap := by
    rw [actualIntMatrix_ker_map_eq,LinearMap.mem_ker]
    exact h0
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hmem
  have hv : ∀ a, w a = (t a : ℚ) := by
    intro a
    exact congrFun he a
  refine ⟨w,?_,hv,hw⟩
  intro hz
  apply ht
  funext a
  have hh := hv a
  rw [hz,Finsupp.zero_apply] at hh
  exact_mod_cast hh.symm
theorem weighted_solution_yields_nonzero_norm (g A B m : ℕ) (c : ℤ)
    (t : NumeratorColumn g A B → ℤ) (ht : t ≠ 0)
    (hMt : weightedNumeratorMatrix g A B m c *ᵥ t = 0) :
    ∃ w : NumeratorColumn g A B →₀ ℚ,
      (∀ a, w a = (t a : ℚ)) ∧
      w ∈ actualLowerKernels (2*g+1) m (c:ℚ) leftXPow leftYPow rightXPow rightYPow m ∧
      Algebra.norm (RatFunc (RatFunc ℚ)) (actualProductNumerator (c:ℚ) w) ≠ 0 := by
  obtain ⟨w,hw,hv,hmem⟩ := actual_lower_of_integer_solution (2*g+1) m c
    leftXPow leftYPow rightXPow rightYPow t ht hMt
  exact ⟨w,hv,hmem,actualProductNumerator_norm_nonzero (c:ℚ) w hw⟩
end DotFaltAuxiliarySection
end

-- FaltActualWeightedReducedQuartic
section
namespace DotFaltAuxiliarySection
open Matrix DotFaltActualInfinityJet DotFaltNormDegree
open scoped BigOperators
open scoped Matrix.Norms.Elementwise
noncomputable def matrixIntegerQuartic {g A B : ℕ} (c : ℤ)
    (t : NumeratorColumn g A B → ℤ) : MvPolynomial (Fin 2) ℤ :=
  quartic (MvPolynomial.X 1^(2*g+1)+MvPolynomial.C c)
    (MvPolynomial.X 0^(2*g+1)+MvPolynomial.C c)
    (intNumeratorComponent t 0 0) (intNumeratorComponent t 1 0)
    (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1)
theorem weighted_solution_reduced_quartic (g A B m : ℕ) (c : ℤ)
    (t : NumeratorColumn g A B → ℤ) (ht : t ≠ 0)
    (hMt : weightedNumeratorMatrix g A B m c *ᵥ t = 0) :
    ∃ Q : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0 ∧
      matrixIntegerQuartic c t = (MvPolynomial.X 0-MvPolynomial.X 1)^(2*m)*Q := by
  obtain ⟨w,hw,hmem,hnorm⟩ := weighted_solution_yields_nonzero_norm g A B m c t ht hMt
  let a : NumeratorColumn g A B →₀ ℚ := Finsupp.equivFunOnFinite.symm (fun j => (t j : ℚ))
  have hwa : w = a := Finsupp.ext (fun j => by simpa [a] using hw j)
  rw [hwa] at hmem hnorm
  have hmem' : a ∈ actualLowerKernels (2*g+1) m (c:ℚ)
      (fun j : NumeratorColumn g A B => monoXPow j.1)
      (fun j => monoYPow j.1) (fun j => monoXPow j.2) (fun j => monoYPow j.2) m := hmem
  obtain ⟨Q,hQ⟩ := intNumeratorNorm_diag_dvd c t hmem'
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) (matrixIntegerQuartic c t) =
      quartic (MvPolynomial.X 1^(2*g+1)+MvPolynomial.C (c:ℚ))
        (MvPolynomial.X 0^(2*g+1)+MvPolynomial.C (c:ℚ))
        (numeratorComponent a 0 0) (numeratorComponent a 1 0)
        (numeratorComponent a 0 1) (numeratorComponent a 1 1) := by
    simp only [matrixIntegerQuartic, map_quartic, map_add, map_pow,
      MvPolynomial.map_X, MvPolynomial.map_C, map_intNumeratorComponent, a]
    rfl
  have hn : MvPolynomial.map (Int.castRingHom ℚ) (matrixIntegerQuartic c t) ≠ 0 := by
    intro hz
    apply hnorm
    rw [← quartic_is_actual_product_norm, ← hmap, hz, map_zero]
  refine ⟨Q,?_,hQ⟩
  intro hz
  apply hn
  change matrixIntegerQuartic c t = _ at hQ
  simp only [hQ, map_mul, hz, mul_zero]
end DotFaltAuxiliarySection
end

-- FaltDiagonalQuotientHeight
section
namespace DotFaltDiagonalQuotientHeight
open MvPolynomial DotFaltNormHeight DotFaltRothProjectiveHeight
open scoped BigOperators
abbrev Bi := MvPolynomial (Fin 2) ℤ
noncomputable def shear (s : ℤ) : Bi →ₐ[ℤ] Bi :=
  MvPolynomial.aeval (fun i => if i = 0 then X 0 + C s * X 1 else X 1)
private theorem shear_X0 (s : ℤ) : shear s (X 0) = X 0+C s*X 1 := by simp [shear]
private theorem shear_X1 (s : ℤ) : shear s (X 1) = X 1 := by norm_num [shear]
private theorem shear_C (s a : ℤ) : shear s (C a) = C a := by simp [shear]
theorem shear_undo (s : ℤ) (P : Bi) : shear (-s) (shear s P) = P := by
  have h : (shear (-s)).comp (shear s) = AlgHom.id ℤ Bi := by
    ext i
    fin_cases i <;> simp [shear_X0, shear_X1, shear_C, map_add, map_mul, map_neg] <;> ring
  exact DFunLike.congr_fun h P
private theorem len_monomial_exact (e : Fin 2 →₀ ℕ) (a : ℤ) :
    len (monomial e a) = ‖a‖ := by
  classical
  by_cases ha : a=0
  · simp [ha,len]
  · simp [len,support_monomial,ha]
private theorem len_constant (a : ℤ) : len (C a : Bi) = ‖a‖ := by
  rw [C_apply,len_monomial_exact]
private theorem len_variable (i : Fin 2) : len (X i : Bi) = 1 := by
  rw [X,len_monomial_exact]
  norm_num
private theorem len_power_general (P : Bi) (n : ℕ) : len (P^n) ≤ len P^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero, ← C_1, len_constant]
    norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (len_mul _ _).trans (mul_le_mul_of_nonneg_right ih (len_nonneg _))
private theorem len_shear_variable (s : ℤ) (hs : ‖s‖ ≤ 1) :
    len (shear s (X 0)) ≤ 2 := by
  rw [shear_X0]
  refine (len_add _ _).trans ?_
  rw [len_variable]
  have hp := len_mul (C s : Bi) (X 1)
  rw [len_constant,len_variable,mul_one] at hp
  linarith
private theorem shear_monomial (s a : ℤ) (e : Fin 2 →₀ ℕ) :
    shear s (monomial e a) =
      C a * ((shear s (X 0))^(e 0)*(X 1)^(e 1)) := by
  change (monomial e a).eval₂ (C : ℤ →+* Bi)
    (fun i => if i = 0 then X 0+C s*X 1 else X 1) = _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [shear_X0]
private theorem len_shear_monomial (s a : ℤ) (hs : ‖s‖ ≤ 1) (e : Fin 2 →₀ ℕ) :
    len (shear s (monomial e a)) ≤ ‖a‖ * (2:ℝ)^(e 0) := by
  rw [shear_monomial]
  have h0 : len ((shear s (X 0))^(e 0)) ≤ (2:ℝ)^(e 0) :=
    (len_power_general _ _).trans (pow_le_pow_left₀ (len_nonneg _) (len_shear_variable s hs) _)
  have h1 : len ((X 1 : Bi)^(e 1)) ≤ 1 := by
    simpa [len_variable] using len_power_general (X 1 : Bi) (e 1)
  calc
    _ ≤ len (C a : Bi) * ((2:ℝ)^(e 0)*1) :=
      len_mul_le (le_refl (len (C a : Bi))) (len_mul_le h0 h1)
    _ = _ := by rw [len_constant,mul_one]
theorem len_shear_le (s : ℤ) (hs : ‖s‖ ≤ 1) (P : Bi) :
    len (shear s P) ≤ (2:ℝ)^(P.degreeOf 0)*len P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  have h₀ := Finset.le_sum_of_subadditive len (by simp [len]) len_add P.support
    (fun e => shear s (monomial e (P.coeff e)))
  refine h₀.trans ?_
  rw [len, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  refine (len_shear_monomial s _ hs e).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (monomial_le_degreeOf 0 he)) (norm_nonneg _)
private theorem shear_variable_degree (s : ℤ) :
    (shear s (X 0)).degreeOf 0 ≤ 1 := by
  rw [shear_X0]
  apply (degreeOf_add_le 0 _ _).trans
  simp only [degreeOf_X_self, max_le_iff]
  refine ⟨le_rfl,(degreeOf_C_mul_le _ _ _).trans ?_⟩
  simp [degreeOf_X]
private theorem shear_monomial_degree (s a : ℤ) (e : Fin 2 →₀ ℕ) :
    (shear s (monomial e a)).degreeOf 0 ≤ e 0 := by
  rw [shear_monomial]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le 0 _ _).trans ?_)
  have h₀ : ((shear s (X 0))^(e 0)).degreeOf 0 ≤ e 0 := by
    exact (degreeOf_pow_le 0 _ _).trans (by
      simpa using Nat.mul_le_mul_left (e 0) (shear_variable_degree s))
  have h₁ : ((X 1 : Bi)^(e 1)).degreeOf 0 = 0 :=
    degreeOf_X_pow_of_ne _ (by decide)
  omega
theorem shear_degree0_le (s : ℤ) (P : Bi) :
    (shear s P).degreeOf 0 ≤ P.degreeOf 0 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le 0 _ _).trans ?_
  apply Finset.sup_le
  intro e he
  exact (shear_monomial_degree s _ e).trans (monomial_le_degreeOf 0 he)
theorem len_mul_X_left (j : Fin 2) (P : Bi) : len (X j*P) = len P := by
  classical
  unfold len
  rw [support_X_mul, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  change ‖(X j*P).coeff (Finsupp.single j 1+e)‖ = _
  rw [coeff_X_mul]
theorem len_mul_X_pow_left (j : Fin 2) (P : Bi) (k : ℕ) :
    len (X j^k*P) = len P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, len_mul_X_left, ih]
theorem diagonal_quotient_len (P Q : Bi) (k : ℕ)
    (h : P = ((X 0 : Bi)-X 1)^k*Q) (hQ : Q ≠ 0) :
    len Q ≤ (2:ℝ)^(2*P.degreeOf 0)*len P := by
  have hShear : shear 1 P = X 0^k * shear 1 Q := by
    rw [h, map_mul, map_pow, map_sub, shear_X0, shear_X1]
    simp
  have hQ' : shear 1 Q ≠ 0 := by
    intro he
    apply hQ
    rw [← shear_undo 1 Q, he, map_zero]
  have hQdeg : (shear 1 Q).degreeOf 0 ≤ P.degreeOf 0 := by
    have ht := shear_degree0_le 1 P
    rw [hShear, mul_comm, degreeOf_mul_X_self_pow_eq_add_of_ne_zero _ _ hQ'] at ht
    omega
  have hlen : len (shear 1 Q) = len (shear 1 P) := by
    rw [hShear, len_mul_X_pow_left]
  have h₁ := len_shear_le (-1) (by norm_num) (shear 1 Q)
  rw [shear_undo, hlen] at h₁
  calc
    _ ≤ (2:ℝ)^(P.degreeOf 0)*len (shear 1 P) := h₁.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQdeg) (len_nonneg _))
    _ ≤ (2:ℝ)^(P.degreeOf 0)*((2:ℝ)^(P.degreeOf 0)*len P) :=
      mul_le_mul_of_nonneg_left (len_shear_le 1 (by norm_num) P) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, two_mul]
theorem diagonal_quotient_logHeight (P Q : Bi) (k : ℕ)
    (h : P = ((X 0 : Bi)-X 1)^k*Q)
    (hQ : MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0) :
    (AddMonoidAlgebra.coeff (MvPolynomial.map (Int.castRingHom ℚ) Q)).logHeight ≤
      Real.log (len P) + 2*(P.degreeOf 0)*Real.log 2 := by
  have hn : Q ≠ 0 := fun hz => hQ (by rw [hz,map_zero])
  have hP : P ≠ 0 := by
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (by decide)))) hn
  obtain ⟨i,hi⟩ := MvPolynomial.ne_zero_iff.mp hn
  obtain ⟨j,hj⟩ := MvPolynomial.ne_zero_iff.mp hP
  have hp := (norm_pos_iff.mpr hj).trans_le (norm_coeff_le_len P j)
  have hq := (norm_pos_iff.mpr hi).trans_le (norm_coeff_le_len Q i)
  have hlog := Real.log_le_log hq (diagonal_quotient_len P Q k h hn)
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at hlog
  exact (finsuppLogHeight_map_le Q hQ).trans (by simpa [Nat.cast_mul, add_comm] using hlog)
end DotFaltDiagonalQuotientHeight
end

-- FaltTrimRothOrientation
section
namespace DotFaltRothOrientation
open MvPolynomial DotFaltNormDegree DotFaltRothNormInputs
def swapVar : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
@[simp] theorem swapVar_zero : swapVar 0 = 1 := by simp [swapVar]
@[simp] theorem swapVar_one : swapVar 1 = 0 := by simp [swapVar]
theorem swapVar_twice (i : Fin 2) : swapVar (swapVar i) = i := by
  fin_cases i <;> simp
noncomputable def swapIndex (I : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.embDomain swapVar.toEmbedding I
theorem swapIndex_at_swap (I : Fin 2 →₀ ℕ) (i : Fin 2) :
    swapIndex I (swapVar i) = I i := Finsupp.embDomain_apply_self _ _ _
@[simp] theorem swapIndex_zero (I : Fin 2 →₀ ℕ) : swapIndex I 0 = I 1 := by
  simpa only [swapVar_one] using swapIndex_at_swap I 1
@[simp] theorem swapIndex_one (I : Fin 2 →₀ ℕ) : swapIndex I 1 = I 0 := by
  simpa only [swapVar_zero] using swapIndex_at_swap I 0
theorem swapIndex_le {I J : Fin 2 →₀ ℕ} (h : I ≤ J) : swapIndex I ≤ swapIndex J := by
  intro i
  fin_cases i
  · change swapIndex I 0 ≤ swapIndex J 0
    simp only [swapIndex_zero]
    exact h 1
  · change swapIndex I 1 ≤ swapIndex J 1
    simp only [swapIndex_one]
    exact h 0
theorem swapIndex_twice (I : Fin 2 →₀ ℕ) : swapIndex (swapIndex I) = I := by
  ext i
  fin_cases i <;> simp
noncomputable def swapPoly {K : Type*} [CommSemiring K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.rename swapVar
theorem degree_swap {K : Type*} [CommSemiring K] (P : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (swapPoly P).degreeOf (swapVar i) = P.degreeOf i :=
  MvPolynomial.degreeOf_rename_of_injective swapVar.injective i
theorem eval_swap {K : Type*} [CommSemiring K] (P : MvPolynomial (Fin 2) K) (x : Fin 2 → K) :
    MvPolynomial.eval (x ∘ swapVar) (swapPoly P) = MvPolynomial.eval x P := by
  have hx : (x ∘ swapVar) ∘ swapVar = x := funext fun i => congrArg x (swapVar_twice i)
  rw [swapPoly, MvPolynomial.eval_rename, hx]
theorem norm_swap {K : Type*} [CommRing K] (f h A B C E : MvPolynomial (Fin 2) K) :
    swapPoly (quartic f h A B C E) =
      quartic (swapPoly f) (swapPoly h) (swapPoly A) (swapPoly B) (swapPoly C) (swapPoly E) :=
  map_quartic (swapPoly (K := K)).toRingHom f h A B C E
noncomputable def translate {K : Type*} [CommSemiring K] (x : Fin 2 → K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (x i)+MvPolynomial.X i)
theorem translate_swap {K : Type*} [CommSemiring K]
    (x : Fin 2 → K) (P : MvPolynomial (Fin 2) K) :
    translate (x ∘ swapVar) (swapPoly P) = swapPoly (translate x P) := by
  have H : (translate (x ∘ swapVar)).comp (swapPoly (K := K)) =
      (swapPoly (K := K)).comp (translate x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate,swapPoly,Function.comp_def,swapVar_twice]
  exact DFunLike.congr_fun H P
theorem taylor_coeff_swap {K : Type*} [CommSemiring K]
    (x : Fin 2 → K) (P : MvPolynomial (Fin 2) K) (I : Fin 2 →₀ ℕ) :
    (translate (x ∘ swapVar) (swapPoly P)).coeff (swapIndex I) =
      (translate x P).coeff I := by
  rw [translate_swap]
  exact MvPolynomial.coeff_rename_embDomain swapVar.toEmbedding (translate x P) I
theorem budget_swap (I : Fin 2 →₀ ℕ) (r₀ r₁ : ℝ) :
    (swapIndex I 0 : ℝ)/r₁+(swapIndex I 1 : ℝ)/r₀ = (I 0 : ℝ)/r₀+(I 1 : ℝ)/r₁ := by
  rw [swapIndex_zero, swapIndex_one, add_comm]
theorem weightedBox_swap {f h A B C E : IntPoly} {m : Fin 2 → ℕ}
    (hm : InWeightedBox f h A B C E m) :
    InWeightedBox (swapPoly f) (swapPoly h) (swapPoly A) (swapPoly B)
      (swapPoly C) (swapPoly E) (m ∘ swapVar) := by
  intro i
  have H := hm (swapVar i)
  rw [← degree_swap A (swapVar i), ← degree_swap B (swapVar i),
    ← degree_swap C (swapVar i), ← degree_swap E (swapVar i),
    ← degree_swap f (swapVar i), ← degree_swap h (swapVar i), swapVar_twice] at H
  exact H
end DotFaltRothOrientation
end

-- FaltReducedNormScalar
section
namespace DotFaltReducedNormScalar
open DotFaltAuxiliarySection DotFaltNormDegree DotFaltNormHeight
  DotFaltRothNormInputs DotFaltRothOrientation DotFaltDiagonalQuotientHeight
  MvPolynomial Finset
theorem len_swap_integer (P : IntPoly) : len (swapPoly P) = len P := by
  classical
  unfold len swapPoly
  rw [support_rename_of_injective swapVar.injective, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e _
    rw [coeff_rename_mapDomain swapVar swapVar.injective]
  · intro e _ f _ h
    exact Finsupp.mapDomain_injective swapVar.injective h
private theorem swap_even_diagonal (m : ℕ) :
    swapPoly ((X 0 - X 1 : IntPoly)^(2*m)) = (X 0-X 1 : IntPoly)^(2*m) := by
  have h : swapPoly (X 0-X 1 : IntPoly) = -(X 0-X 1 : IntPoly) := by
    simp [swapPoly]
  rw [map_pow,h,pow_mul,pow_mul]
  congr 1
  ring
theorem swapped_quotient_height (P Q : IntPoly) (m : ℕ)
    (hP : P = (X 0-X 1 : IntPoly)^(2*m)*Q)
    (hq : MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0) :
    (AddMonoidAlgebra.coeff (swapPoly (MvPolynomial.map (Int.castRingHom ℚ) Q))).logHeight ≤
      Real.log (len P) + 2*(P.degreeOf 1)*Real.log 2 := by
  have hf : swapPoly P = (X 0-X 1 : IntPoly)^(2*m)*swapPoly Q := by
    conv_lhs => rw [hP,map_mul,swap_even_diagonal]
  have hm : MvPolynomial.map (Int.castRingHom ℚ) (swapPoly Q) =
      swapPoly (MvPolynomial.map (Int.castRingHom ℚ) Q) :=
    MvPolynomial.map_rename _ _ _
  have hn : MvPolynomial.map (Int.castRingHom ℚ) (swapPoly Q) ≠ 0 := by
    rw [hm]
    intro hz
    apply hq
    apply (MvPolynomial.rename_injective swapVar swapVar.injective)
    simpa only [swapPoly, map_zero] using hz
  have hd := degree_swap P 1
  rw [swapVar_one] at hd
  have hh := diagonal_quotient_logHeight (swapPoly P) (swapPoly Q) (2*m) hf hn
  rwa [hm,len_swap_integer,hd] at hh
private theorem columns_log_le (g A B : ℕ) (hA : 2*g ≤ A+1) (hB : 2*g ≤ B+1)
    (hN : 0 < Fintype.card (NumeratorColumn g A B)) :
    Real.log (Fintype.card (NumeratorColumn g A B):ℝ) ≤ (A:ℝ)+B := by
  have hc : (Fintype.card (NumeratorColumn g A B):ℝ) ≤ ((A:ℝ)+1)*((B:ℝ)+1) := by
    rw [numerator_column_count g A B hA hB]
    exact_mod_cast Nat.mul_le_mul (Nat.sub_le (A+1) g) (Nat.sub_le (B+1) g)
  have hn : (0:ℝ) < Fintype.card (NumeratorColumn g A B) := by exact_mod_cast hN
  have h := Real.log_le_log hn hc
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith [Real.log_le_sub_one_of_pos (show 0 < (A:ℝ)+1 by positivity),
    Real.log_le_sub_one_of_pos (show 0 < (B:ℝ)+1 by positivity)]
noncomputable def reducedRothHeightConstant (f h : IntPoly) (Cv : ℝ) : ℝ :=
  radicandCost f h + 4*(Cv+4) + 8*Real.log 2
theorem int_numerator_reduced_roth_height
    (g dL dS m : ℕ) (c : ℤ) (Cv : ℝ) (hd : 1 ≤ dL) (hS : dS ≤ dL) (hm : m ≤ dL)
    (hA : 2*g+1 ≤ dL+m) (hB : 2*g+1 ≤ dS+m)
    (t : NumeratorColumn g (dL+m) (dS+m) → ℤ) (ht : t ≠ 0)
    (htsize : Real.log ‖t‖ ≤ Cv*dL) (Q : IntPoly)
    (hQ : MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0)
    (hfactor :
      quartic (X 1^(2*g+1)+C c) (X 0^(2*g+1)+C c)
        (intNumeratorComponent t 0 0) (intNumeratorComponent t 1 0)
        (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1) =
      (X 0-X 1 : IntPoly)^(2*m)*Q) :
    (AddMonoidAlgebra.coeff (swapPoly (MvPolynomial.map (Int.castRingHom ℚ) Q))).logHeight ≤
      reducedRothHeightConstant (X 1^(2*g+1)+C c) (X 0^(2*g+1)+C c) Cv*dL := by
  let A := dL+m
  let B := dS+m
  let f : IntPoly := X 1^(2*g+1)+C c
  let h : IntPoly := X 0^(2*g+1)+C c
  let P := quartic f h (intNumeratorComponent t 0 0) (intNumeratorComponent t 1 0)
    (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1)
  let N : ℝ := Fintype.card (NumeratorColumn g A B)
  have hn : 0 < Fintype.card (NumeratorColumn g A B) := by
    obtain ⟨s,hs⟩ := Function.ne_iff.mp ht
    exact Fintype.card_pos_iff.mpr ⟨s⟩
  have hn' : 0 < N := by
    change (0:ℝ) < (Fintype.card (NumeratorColumn g A B):ℝ)
    exact_mod_cast hn
  have hd' : (1:ℝ) ≤ dL := by exact_mod_cast hd
  have hm' : (m:ℝ) ≤ dL := by exact_mod_cast hm
  have hS' : (dS:ℝ) ≤ dL := by exact_mod_cast hS
  have hv := norm_pos_iff.mpr ht
  have hM : Real.log (N*‖t‖) ≤ (Cv+4)*(dL:ℝ) := by
    rw [Real.log_mul hn'.ne' hv.ne']
    have hh := columns_log_le g A B (by dsimp [A]; omega) (by dsimp [B]; omega) hn
    change Real.log N ≤ (A:ℝ)+B at hh
    dsimp [A,B] at hh
    push_cast at hh
    nlinarith
  have hp : P ≠ 0 := by
    have hq : Q ≠ 0 := fun hq => hQ (by rw [hq,map_zero])
    change P = (X 0-X 1 : IntPoly)^(2*m)*Q at hfactor
    rw [hfactor]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (X_injective.ne (by decide)))) hq
  obtain ⟨j,hj⟩ := MvPolynomial.ne_zero_iff.mp hp
  have hlen := (norm_pos_iff.mpr hj).trans_le (norm_coeff_le_len P j)
  have hraw : Real.log (len P) ≤ radicandCost f h+4*((Cv+4)*(dL:ℝ)) := by
    have hl := quartic_log_length f h (intNumeratorComponent t 0 0)
      (intNumeratorComponent t 1 0) (intNumeratorComponent t 0 1) (intNumeratorComponent t 1 1)
      (mul_pos hn' hv) hlen
      (intNumeratorComponent_length t 0 0) (intNumeratorComponent_length t 1 0)
      (intNumeratorComponent_length t 0 1) (intNumeratorComponent_length t 1 1)
    unfold radicandCost
    linarith
  have hbox := intNumeratorComponent_rothBox c t hA hB
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hbox 1
  have hdeg : P.degreeOf 1 ≤ 2*A := quartic_degreeOf 1 f h _ _ _ _ A h₀ h₁ h₂ h₃
  have hdeg' : (P.degreeOf 1:ℝ) ≤ 2*((dL:ℝ)+m) := by
    exact_mod_cast hdeg
  have hcost := mul_le_mul_of_nonneg_left hd' (radicandCost_nonneg f h)
  have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hshear := mul_le_mul_of_nonneg_right (show 2*(P.degreeOf 1:ℝ) ≤ 8*(dL:ℝ) by linarith)
    hlog2
  change _ ≤ reducedRothHeightConstant f h Cv*dL
  refine (swapped_quotient_height P Q m hfactor hQ).trans ?_
  unfold reducedRothHeightConstant
  nlinarith only [hraw,hcost,hshear]
theorem reduced_roth_scalar_preconditions
    (a b g hx hy dL dS H hT ε : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hL : 0 < dL) (hS : 0 < dS)
    (he : 0 < ε) (hx0 : a^2/(2*g) ≤ hx) (hy0 : b^2/(2*g) ≤ hy)
    (hbal₁ : dL*a^2 ≤ 3*dS*b^2) (hbal₂ : dS*b^2 ≤ dL*a^2)
    (hheight : hT ≤ H*dL) (hsep : a^2 ≤ ε^2*b^2)
    (hthreshold : 6*g*(H+8) ≤ ε^2*2*a^2) :
    (2*dS)/(2*dL) ≤ ε^2 ∧
      (ε^2)⁻¹*(hT+4*(2*dL)) ≤ (2*dS)*hy ∧
      (ε^2)⁻¹*(hT+4*(2*dL)) ≤ (2*dL)*hx := by
  obtain ⟨h₀,h₁,h₂⟩ := DotFaltRationalRoth.roth_hypotheses
    ha hb hg hL hS (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 2)
    he hx0 hy0 hbal₁ hbal₂ le_rfl le_rfl le_rfl le_rfl hheight
    (by linarith only [hsep]) (by convert hthreshold using 1 <;> ring)
  exact ⟨h₀,h₂,h₁⟩
end DotFaltReducedNormScalar
end

-- RothWitness.Roth.Wronskian.Basic
section
open MvPolynomial
namespace Faltings
noncomputable def generalizedWronskian {K : Type*} [Field K] [CharZero K] {l s : ℕ}
    (I : Fin (s + 1) → Fin l → ℕ) (f : Fin (s + 1) → MvPolynomial (Fin l) K) :
    MvPolynomial (Fin l) K :=
  Matrix.det <| Matrix.of fun μ j =>
    (∏ k, ((I μ k).factorial : K))⁻¹ •
      (List.ofFn fun k : Fin l =>
        (pderiv k).toLinearMap ^ I μ k).prod (f j)
end Faltings
end

-- RothWitness.Roth.Wronskian.OneVariable
section
open Polynomial Matrix
namespace Faltings
section Poly
variable {R : Type*} [CommRing R]
private lemma coeff_prod_sum_of_natDegree_le {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (n : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact (natDegree_prod_le s f).trans
      (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))
private lemma coeff_det_of_natDegree_le {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n R[X]) (e : n → ℕ) (h : ∀ i j, (B i j).natDegree ≤ e j) :
    B.det.coeff (∑ j, e j) = (Matrix.of fun i j => (B i j).coeff (e j)).det := by
  rw [det_apply', det_apply', finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_intCast_mul, coeff_prod_sum_of_natDegree_le _ _ _ fun i _ => h _ _]
  rfl
private lemma coeff_X_pow_mul_hasseDeriv (ν m : ℕ) (f : R[X]) :
    (X ^ ν * hasseDeriv ν f).coeff m = m.choose ν * f.coeff m := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [hasseDeriv_coeff, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h), Nat.cast_zero, zero_mul]
end Poly
section Field
variable {K : Type*} [Field K] [CharZero K]
private lemma det_choose_ne_zero {n : ℕ} (e : Fin n → ℕ) (he : Function.Injective e) :
    (Matrix.of fun (ν j : Fin n) => ((e j).choose ν : K)).det ≠ 0 := by
  rw [← det_transpose]
  have h : (Matrix.of fun (ν j : Fin n) => ((e j).choose ν : K))ᵀ =
      Matrix.of fun (i ν : Fin n) => ((ν : ℕ).factorial : K)⁻¹ *
        (descPochhammer K ν).eval (e i : K) := by
    ext i ν
    rw [transpose_apply, of_apply, of_apply, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀]
    exact_mod_cast (Nat.factorial_ne_zero _)
  have hrow := det_mul_row (fun ν : Fin n => ((ν : ℕ).factorial : K)⁻¹)
    (Matrix.of fun (i ν : Fin n) => (descPochhammer K ν).eval (e i : K))
  simp only [of_apply] at hrow
  rw [h, hrow, ← det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
    (fun i => descPochhammer_natDegree K i) (fun i => monic_descPochhammer K i)]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) ?_
  · exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
  · exact det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp he)
private noncomputable abbrev wrMatrix {s : ℕ} (f : Fin (s + 1) → K[X]) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) K[X] :=
  Matrix.of fun ν j => hasseDeriv ν (f j)
private lemma det_wrMatrix_ne_zero_of_injective {s : ℕ} (φ : Fin (s + 1) → K[X])
    (hφ : ∀ j, φ j ≠ 0) (hinj : Function.Injective fun j => (φ j).natDegree) :
    (wrMatrix φ).det ≠ 0 := by
  intro h0
  set B : Matrix (Fin (s + 1)) (Fin (s + 1)) K[X] :=
    Matrix.of fun ν j => (X : K[X]) ^ (ν : ℕ) * wrMatrix φ ν j with hB
  have hdet : B.det = 0 := by rw [hB, det_mul_column, h0, mul_zero]
  have hcoeff := coeff_det_of_natDegree_le B (fun j => (φ j).natDegree) fun ν j => by
    refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
    simp only [hB, of_apply, coeff_X_pow_mul_hasseDeriv, coeff_eq_zero_of_natDegree_lt hm,
      mul_zero]
  rw [hdet, coeff_zero] at hcoeff
  have hM : (Matrix.of fun ν j => (B ν j).coeff (φ j).natDegree) =
      Matrix.of fun (ν j : Fin (s + 1)) =>
        (φ j).leadingCoeff * (((φ j).natDegree).choose (ν : ℕ) : K) := by
    ext ν j
    simp only [hB, of_apply, coeff_X_pow_mul_hasseDeriv, leadingCoeff, mul_comm]
  have hrow := det_mul_row (fun j => (φ j).leadingCoeff)
    (Matrix.of fun (ν j : Fin (s + 1)) => (((φ j).natDegree).choose (ν : ℕ) : K))
  simp only [of_apply] at hrow
  rw [hM, hrow] at hcoeff
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => leadingCoeff_ne_zero.2 (hφ j))
    (det_choose_ne_zero _ hinj) hcoeff.symm
omit [CharZero K] in
private lemma det_wrMatrix_dvd {s : ℕ} (ψ φ : Fin (s + 1) → K[X])
    (hφ : ∀ j, φ j ∈ Submodule.span K (Set.range ψ)) :
    (wrMatrix ψ).det ∣ (wrMatrix φ).det := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (hφ j)
  have : wrMatrix φ = wrMatrix ψ * Matrix.of fun i j => C (c j i) := by
    ext ν j
    simp only [of_apply, Matrix.mul_apply, ← hc j, map_sum, map_smul]
    simp only [smul_eq_C_mul, mul_comm]
  rw [this, det_mul]
  exact dvd_mul_right _ _
omit [CharZero K] in
private lemma exists_injective_natDegree {s : ℕ} (ψ : Fin (s + 1) → K[X])
    (hψ : LinearIndependent K ψ) :
    ∃ φ : Fin (s + 1) → K[X], (∀ j, φ j ∈ Submodule.span K (Set.range ψ)) ∧
      (∀ j, φ j ≠ 0) ∧ Function.Injective fun j => (φ j).natDegree := by
  classical
  set V := Submodule.span K (Set.range ψ)
  set N := Finset.univ.sup fun i => (ψ i).natDegree
  have hV : V ≤ degreeLE K N := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact mem_degreeLE.2 <| (degree_le_natDegree).trans
      (WithBot.coe_le_coe.2 (Finset.le_sup (f := fun i => (ψ i).natDegree) (Finset.mem_univ i)))
  set T := (Finset.range (N + 1)).filter fun d => ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = d
  let L : V →ₗ[K] (T → K) := LinearMap.pi fun d => (lcoeff K (d : ℕ)).comp V.subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    by_contra hne
    have hne' : (f : K[X]) ≠ 0 := by simpa using hne
    have hmem : (f : K[X]).natDegree ∈ T := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), f, f.2, hne', rfl⟩
      exact natDegree_le_iff_degree_le.2 (mem_degreeLE.1 (hV f.2))
    have := congr_fun (LinearMap.mem_ker.1 hf) ⟨_, hmem⟩
    simp only [L, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      lcoeff_apply, Pi.zero_apply] at this
    exact leadingCoeff_ne_zero.2 hne' this
  have hcard : s + 1 ≤ Fintype.card T := by
    have := LinearMap.finrank_le_finrank_of_injective hL
    rwa [finrank_span_eq_card hψ, Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at this
  let g : Fin (s + 1) → T := fun j => T.equivFin.symm (Fin.castLE (by simpa using hcard) j)
  have hg : Function.Injective g := fun a b hab =>
    Fin.castLE_injective _ (T.equivFin.symm.injective hab)
  have hT : ∀ j, ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = g j := fun j => (Finset.mem_filter.1 (g j).2).2
  choose φ hφV hφ0 hφd using hT
  refine ⟨φ, hφV, hφ0, fun a b hab => hg (Subtype.ext ?_)⟩
  simpa [hφd] using hab
private lemma det_wrMatrix_ne_zero_iff {s : ℕ} (ψ : Fin (s + 1) → K[X]) :
    (wrMatrix ψ).det ≠ 0 ↔ LinearIndependent K ψ := by
  refine ⟨fun h => ?_, fun hψ h0 => ?_⟩
  · by_contra hli
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hli
    refine h (exists_mulVec_eq_zero_iff.1 ⟨fun i => C (g i), fun h' => hi ?_, ?_⟩)
    · simpa using congr_fun h' i
    · ext1 ν
      have := congr_arg (hasseDeriv (ν : ℕ)) hg
      simp only [map_sum, map_smul, map_zero] at this
      simpa [mulVec, dotProduct, smul_eq_C_mul, mul_comm] using this
  · obtain ⟨φ, hφV, hφ0, hinj⟩ := exists_injective_natDegree ψ hψ
    exact det_wrMatrix_ne_zero_of_injective φ hφ0 hinj
      (zero_dvd_iff.1 (h0 ▸ det_wrMatrix_dvd ψ φ hφV))
omit [CharZero K] in
lemma uniqueAlgEquiv_pderiv (p : MvPolynomial (Fin 1) K) :
    MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.pderiv 0 p) =
      derivative (MvPolynomial.uniqueAlgEquiv K (Fin 1) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    obtain rfl := Subsingleton.elim n 0
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    simp [derivative_mul, mul_comm]
lemma uniqueAlgEquiv_divided_pderiv (ν : ℕ) (p : MvPolynomial (Fin 1) K) :
    MvPolynomial.uniqueAlgEquiv K (Fin 1) (((ν.factorial : K))⁻¹ •
      ((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ ν) p) =
      hasseDeriv ν (MvPolynomial.uniqueAlgEquiv K (Fin 1) p) := by
  have hiter : ∀ (n : ℕ) p, MvPolynomial.uniqueAlgEquiv K (Fin 1)
      (((MvPolynomial.pderiv (0 : Fin 1)).toLinearMap ^ n) p) =
      derivative^[n] (MvPolynomial.uniqueAlgEquiv K (Fin 1) p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]
      exact uniqueAlgEquiv_pderiv _
  rw [map_smul, hiter, ← factorial_smul_hasseDeriv, LinearMap.smul_apply,
    ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero ν), one_smul]
private lemma uniqueAlgEquiv_generalizedWronskian {s : ℕ}
    (ψ : Fin (s + 1) → MvPolynomial (Fin 1) K) :
    MvPolynomial.uniqueAlgEquiv K (Fin 1) (generalizedWronskian (fun ν _ => (ν : ℕ)) ψ) =
      (wrMatrix fun j => MvPolynomial.uniqueAlgEquiv K (Fin 1) (ψ j)).det := by
  refine (AlgEquiv.map_det _ _).trans (congrArg det (Matrix.ext fun ν j => ?_))
  simpa [List.ofFn_succ] using uniqueAlgEquiv_divided_pderiv ν (ψ j)
end Field
theorem generalizedWronskian_ne_zero_iff_linearIndependent {K : Type*} [Field K]
    [CharZero K] {s : ℕ} (ψ : Fin (s + 1) → MvPolynomial (Fin 1) K) :
    generalizedWronskian (fun ν _ => (ν : ℕ)) ψ ≠ 0 ↔ LinearIndependent K ψ := by
  set e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  rw [← map_ne_zero_iff e e.injective, uniqueAlgEquiv_generalizedWronskian,
    det_wrMatrix_ne_zero_iff]
  exact LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective)
end Faltings
end

-- RothWitness.Polynomial.IteratedPDeriv
section
open MvPolynomial
section
namespace Faltings.MvPolynomial
variable {K : Type*} [Field K] {m : ℕ}
lemma coeff_pderiv_pow (μ : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) K) (J : Fin m →₀ ℕ) :
    (((pderiv μ).toLinearMap ^ k : Module.End K _) P).coeff J =
      P.coeff (J + Finsupp.single μ k) * ((J μ + k).descFactorial k : K) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, Derivation.coeFn_coe, coeff_pderiv, add_assoc,
      ← Finsupp.single_add]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [show J μ + (k + 1) = (J μ + k) + 1 by omega, Nat.succ_descFactorial_succ]
    push_cast; ring
lemma coeff_ofFn_prod {n : ℕ} (g : Fin n → Fin m) (hg : Function.Injective g)
    (k : Fin n → ℕ) (P : MvPolynomial (Fin m) K) (J : Fin m →₀ ℕ) :
    ((List.ofFn fun i => (pderiv (g i)).toLinearMap ^ (k i) :
        List (Module.End K _)).prod P).coeff J =
      P.coeff (J + ∑ i, Finsupp.single (g i) (k i)) *
        ∏ i, ((J (g i) + k i).descFactorial (k i) : K) := by
  induction n generalizing J with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, coeff_pderiv_pow,
      ih (fun i => g i.succ) (hg.comp (Fin.succ_injective _)), Fin.sum_univ_succ,
      Fin.prod_univ_succ]
    have hJ (i : Fin n) : (J + Finsupp.single (g 0) (k 0)) (g i.succ) = J (g i.succ) := by
      simp [hg.ne (Fin.succ_ne_zero i).symm]
    simp only [hJ, add_assoc]
    ring
end Faltings.MvPolynomial
end
end

-- RothWitness.Polynomial.HasseDeriv
section
open MvPolynomial
namespace Faltings.MvPolynomial
variable {R σ : Type*} [CommSemiring R]
noncomputable def hasseDeriv (I : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  Finsupp.lsum R (fun J : σ →₀ ℕ =>
      ((∏ μ ∈ I.support, (J μ).choose (I μ) : ℕ) : R) • monomial (J - I))
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
theorem hasseDeriv_monomial (I J : σ →₀ ℕ) (r : R) :
    hasseDeriv I (monomial J r) =
      ((∏ μ ∈ I.support, (J μ).choose (I μ) : ℕ) : R) • monomial (J - I) r := by
  change Finsupp.lsum R _ (Finsupp.single J r) = _
  rw [Finsupp.lsum_single]
  rfl
theorem hasseDeriv_eq_inv_prod_factorial_smul {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (I : Fin m →₀ ℕ) :
    (hasseDeriv I : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K) =
      (∏ μ, ((I μ).factorial : K))⁻¹ •
        (List.ofFn fun μ => (pderiv μ).toLinearMap ^ I μ :
          List (Module.End K (MvPolynomial (Fin m) K))).prod := by
  refine LinearMap.ext fun P => ?_
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial b r =>
    rw [hasseDeriv_monomial, LinearMap.smul_apply]
    ext c
    have h := coeff_ofFn_prod (K := K) id Function.injective_id ⇑I (monomial b r) c
    simp only [id] at h
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, h, coeff_monomial,
      coeff_monomial, Finsupp.univ_sum_single]
    by_cases hb : b = c + I
    · subst hb
      have hfac : (∏ μ, ((I μ).factorial : K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun μ _ => by exact_mod_cast Nat.factorial_ne_zero _
      have hsupp : ∏ μ ∈ I.support, (((c μ + I μ).choose (I μ) : ℕ) : K) =
          ∏ μ, (((c μ + I μ).choose (I μ) : ℕ) : K) :=
        Finset.prod_subset (Finset.subset_univ _) fun μ _ hμ => by
          rw [Finsupp.notMem_support_iff.mp hμ, Nat.choose_zero_right, Nat.cast_one]
      rw [ite_eq_left (add_tsub_cancel_right c I), ite_eq_left rfl]
      simp only [Finsupp.add_apply, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        Nat.cast_prod, Finset.prod_mul_distrib, smul_eq_mul]
      rw [hsupp, mul_left_comm r, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul, mul_comm]
    · rw [ite_eq_right hb, zero_mul, smul_zero]
      split_ifs with h
      · have : ¬ ∀ μ, I μ ≤ b μ := by
          intro hle; apply hb; subst h; ext μ; simpa using (Nat.sub_add_cancel (hle μ)).symm
        push Not at this
        obtain ⟨μ, hμ⟩ := this
        have h0 : ∏ ν ∈ I.support, (b ν).choose (I ν) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega)) (Nat.choose_eq_zero_of_lt hμ)
        rw [h0, Nat.cast_zero, zero_smul]
      · rw [smul_zero]
end Faltings.MvPolynomial
end
