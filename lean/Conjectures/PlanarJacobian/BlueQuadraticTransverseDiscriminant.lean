import Mathlib
import Conjectures.PlanarJacobian.CoordinateComponent

-- The problem brief suggests the discriminant identity. We use it to
-- split the second coordinate in the basis 1, W over K[P], with
-- K = k(x), W = 2ay+b and t = c-b²/(4a). After normalization the odd
-- coefficients are polynomials in t of strictly decreasing degrees.
-- Evaluation at y = 0 gives an integral equation for t, forcing t
-- into k[x]. The constant coefficient equation then forces both a
-- and the derivative of t to be units.
-- The final coordinate criterion is due to @irosphis in
-- CoordinateComponent, 9b9e84bee87d0f99296c82364868515104a14535.

noncomputable section
namespace Quad
open Polynomial

abbrev K (k : Type*) [Field k] := FractionRing (Polynomial k)
abbrev j {k : Type*} [Field k] := algebraMap (Polynomial k) (K k)
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev atX {k : Type*} [Field k] (p : Polynomial k) : A k :=
  Polynomial.aeval (MvPolynomial.X 0) p
abbrev src {k : Type*} [Field k] (a b c : Polynomial k) : A k :=
  atX a * MvPolynomial.X 1 ^ 2 + atX b * MvPolynomial.X 1 + atX c
abbrev jac {k : Type*} [Field k] (P Q : A k) :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
  MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
abbrev pol {k : Type*} [Field k] (a b c : Polynomial k) : Polynomial (K k) :=
  C (j a) * X ^ 2 + C (j b) * X + C (j c)
abbrev w {k : Type*} [Field k] (a b : Polynomial k) : Polynomial (K k) :=
  C (2 * j a) * X + C (j b)
abbrev u {k : Type*} [Field k] (a b c : Polynomial k) : K k :=
  j c - j b ^ 2 / (4 * j a)

variable {k : Type*} [Field k] [CharZero k]

-- If t is constant and t*g=f, differentiating yields another presentation
-- t*g'=f'. This reduces the denominator degree until both polynomials are constant.
private theorem rat_const (δ : Derivation k (K k) (K k))
    (hδ : ∀ p : Polynomial k, δ (j p) = j p.derivative)
    (t : K k) (ht : δ t = 0) (f g : Polynomial k) (hg : g ≠ 0) (he : t * j g = j f) :
    ∃ z : k, t = algebraMap k (K k) z := by
  have he' : t * j g.derivative = j f.derivative := by
    simpa only [δ.leibniz, ht, mul_zero, add_zero, smul_eq_mul, hδ] using congrArg δ he
  by_cases hd : g.derivative = 0
  · have hf : f.derivative = 0 := by
      apply IsFractionRing.injective (Polynomial k) (K k)
      rw [← he', hd, map_zero, mul_zero]
    have hg' : j g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg
    have hc (x : k) : j (C x) = algebraMap k (K k) x :=
      (IsScalarTower.algebraMap_apply k (Polynomial k) (K k) x).symm
    refine ⟨f.coeff 0 / g.coeff 0, ?_⟩
    rw [map_div₀, ← hc, ← hc, ← eq_C_of_derivative_eq_zero hf,
      ← eq_C_of_derivative_eq_zero hd]
    exact (eq_div_iff hg').mpr he
  · exact rat_const δ hδ t ht f.derivative g.derivative hd he'
termination_by g.natDegree
decreasing_by exact natDegree_derivative_lt (derivative_ne_zero.mp hd)

-- Extend the polynomial derivation along localization using Kähler differentials.
theorem ratDeriv (k : Type*) [Field k] [CharZero k] :
    ∃ δ : Derivation k (K k) (K k),
      (∀ p : Polynomial k, δ (j p) = j p.derivative) ∧
      (∀ t : K k, δ t = 0 → ∃ z : k, t = algebraMap k (K k) z) ∧
      ∃ dx : Derivation k (Polynomial (K k)) (Polynomial (K k)),
        (∀ t : K k, dx (C t) = C (δ t)) ∧ dx X = 0 := by
  have : Algebra.FormallyEtale (Polynomial k) (K k) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := K k) (nonZeroDivisors (Polynomial k))
  let D : Derivation k (Polynomial k) (K k) :=
    (Algebra.linearMap (Polynomial k) (K k)).compDer derivative'
  let L := D.liftKaehlerDifferential.liftBaseChange (K k)
  let φ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) (K k)
  let δ := (L.comp φ.symm.toLinearMap).compDer (KaehlerDifferential.D k (K k))
  have hδ (f : Polynomial k) : δ (j f) = j f.derivative := by
    change L (φ.symm (KaehlerDifferential.D k (K k) (algebraMap (Polynomial k) (K k) f))) = _
    dsimp only [φ, L]
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  refine ⟨δ, hδ, ?_, PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs, ?_, ?_⟩
  · intro t ht
    obtain ⟨f, g, hg, he⟩ := IsFractionRing.div_surjective (Polynomial k) t
    have hg' : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
    exact rat_const δ hδ t ht f g hg' ((eq_div_iff
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg')).mp he.symm)
  · intro z
    simp
  · simp

-- Move the Hamiltonian derivation to the polynomial ring in y over k(x).
private def liftXY : A k →ₐ[k] Polynomial (K k) :=
  MvPolynomial.aeval ![C (j X), X]

omit [CharZero k] in
private theorem lift_X0 : liftXY (k := k) (MvPolynomial.X 0) = C (j X) :=
  MvPolynomial.aeval_X _ _
omit [CharZero k] in
private theorem lift_X1 : liftXY (k := k) (MvPolynomial.X 1) = X :=
  MvPolynomial.aeval_X _ _

omit [CharZero k] in
private theorem lift_ground (e : k) :
    liftXY (MvPolynomial.C e) = C (algebraMap k (K k) e) := by
  rw [liftXY,MvPolynomial.aeval_C]
  rfl

omit [CharZero k] in
private theorem lift_poly (p : Polynomial k) : liftXY (atX p) = C (j p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      unfold atX at *
      rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial]
      unfold atX
      rw [map_mul,aeval_C,map_pow,aeval_X,map_mul,map_pow,lift_X0]
      change liftXY (MvPolynomial.C r) * _ = _
      rw [lift_ground,map_mul,map_pow,map_mul,map_pow]
      rfl

omit [CharZero k] in
private theorem lift_eval_zero (Q : A k) : ∃ r : Polynomial k, (liftXY Q).eval 0 = j r := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, by rw [lift_ground,eval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s, by rw [map_add,eval_add,hr,hs,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    fin_cases i
    · exact ⟨r * X, by simp [hr,lift_X0]⟩
    · exact ⟨0, by simp [lift_X1]⟩

omit [CharZero k] in
private theorem lift_diff (d : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    (i : Fin 2) (hd : ∀ n, d (liftXY (MvPolynomial.X n)) =
      liftXY (MvPolynomial.pderiv i (MvPolynomial.X n))) (Q : A k) :
    d (liftXY Q) = liftXY (MvPolynomial.pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [liftXY,MvPolynomial.aeval_C,d.map_algebraMap,MvPolynomial.pderiv_C,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p n hp =>
    rw [map_mul, d.leibniz,hp,hd,Derivation.leibniz]
    simp only [smul_eq_mul,map_mul,map_add]

omit [CharZero k] in
theorem bridge (a b c : Polynomial k) (Q : A k) (h : IsUnit (jac (src a b c) Q))
    (δ : Derivation k (K k) (K k)) (hδ : ∀ p : Polynomial k, δ (j p) = j p.derivative)
    (dx : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    (hdx : ∀ t : K k, dx (C t) = C (δ t)) (hx : dx X = 0) :
    ∃ (D : Derivation k (Polynomial (K k)) (Polynomial (K k)))
      (S : Polynomial (K k)) (e : k) (r : Polynomial k),
      e ≠ 0 ∧ S.eval 0 = j r ∧
      D S = C (algebraMap k (K k) e) ∧ D (pol a b c) = 0 ∧
      (∀ t : K k, D (C t) = -(w a b) * C (δ t)) := by
  let dy : Derivation k (Polynomial (K k)) (Polynomial (K k)) :=
    Derivation.restrictScalars k derivative'
  have hx0 : ∀ n : Fin 2, dx (liftXY (MvPolynomial.X n)) =
      liftXY (MvPolynomial.pderiv 0 (MvPolynomial.X n)) := by
    intro n
    fin_cases n <;> simp [lift_X0,lift_X1,hdx,hδ,hx,MvPolynomial.pderiv_X]
  have hy1 : ∀ n : Fin 2, dy (liftXY (MvPolynomial.X n)) =
      liftXY (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
    intro n
    fin_cases n <;> simp [dy,lift_X0,lift_X1,MvPolynomial.pderiv_X,derivative'_apply]
  have hp : liftXY (src a b c) = pol a b c := by
    simp only [src,pol,map_add,map_mul,map_pow,lift_X1,lift_poly]
  have hw : dy (pol a b c) = w a b := by
    simp [dy,derivative'_apply,pol,w]
    rw [show C (2 : K k) = 2 from map_ofNat _ _]
    ring
  let D := dx (pol a b c) • dy - w a b • dx
  obtain ⟨e,he,hJ⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
  unfold jac at hJ
  obtain ⟨r,hr⟩ := lift_eval_zero Q
  refine ⟨D,liftXY Q,e,r,he.ne_zero,hr,?_,?_,?_⟩
  · change dx (pol a b c) * dy (liftXY Q) - w a b * dx (liftXY Q) = _
    rw [← hw,← hp,lift_diff dx 0 hx0,lift_diff dy 1 hy1,lift_diff dy 1 hy1,lift_diff dx 0 hx0,
        ← map_mul,← map_mul,← map_sub,hJ,lift_ground]
  · change dx (pol a b c) * dy (pol a b c) - w a b * dx (pol a b c) = _
    rw [hw,mul_comm,sub_self]
  · intro t
    change dx (pol a b c) * derivative (C t) - w a b * dx (C t) = _
    rw [hdx,derivative_C,mul_zero,zero_sub]
    exact (neg_mul (w a b) (C (δ t))).symm

-- Work over the rational function field in the first variable.
-- The even part and the odd part below are taken with respect to W.
private lemma decompose {F : Type*} [Field F] (P W : Polynomial F)
    (hw : W.natDegree = 1) (f : Polynomial F) (h : W ^ 2 = f.comp P)
    (S : Polynomial F) : ∃ A B : Polynomial F, S = A.comp P + W * B.comp P := by
  have hw' : ∃ x y : F, X = C x + W * C y := by
    have he := eq_X_add_C_of_natDegree_le_one hw.le
    have hc : W.coeff 1 ≠ 0 := by
      rw [← hw, coeff_natDegree, leadingCoeff_ne_zero]
      intro hz
      simp [hz] at hw
    refine ⟨-W.coeff 0 / W.coeff 1, (W.coeff 1)⁻¹, ?_⟩
    have hci : C (W.coeff 1) * C (W.coeff 1)⁻¹ = (1 : Polynomial F) := by
      rw [← map_mul, mul_inv_cancel₀ hc, C_1]
    conv_rhs => arg 2; arg 1; rw [he]
    rw [div_eq_mul_inv, map_mul, map_neg]
    linear_combination -X * hci
  obtain ⟨x, y, he⟩ := hw'
  induction S using Polynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨A, B, rfl⟩ := hp
    obtain ⟨L, M, rfl⟩ := hq
    exact ⟨A+L, B+M, by rw [add_comp, add_comp]; ring⟩
  | monomial n a ih =>
    obtain ⟨A, B, hu⟩ := ih
    refine ⟨A * C x + f * B * C y, B * C x + A * C y, ?_⟩
    rw [pow_succ, ← mul_assoc, hu, he]
    simp only [add_comp, mul_comp, C_comp, ← h]
    ring

private lemma separate {F : Type*} [Field F] {P W : Polynomial F}
    (hp : P.natDegree = 2) (hw : W.natDegree = 1)
    {A B : Polynomial F} (h : A.comp P + W * B.comp P = 0) : A = 0 ∧ B = 0 := by
  have hinj (R : Polynomial F) (hr : R.comp P = 0) : R = 0 := by
    refine (comp_eq_zero_iff.mp hr).resolve_right (fun hh => ?_)
    have h' := congrArg natDegree hh.2
    simp [hp] at h'
  have hb : B = 0 := by
    by_contra hn
    have hb' : B.comp P ≠ 0 := fun h => hn (hinj _ h)
    have hw' : W ≠ 0 := by intro hz; simp [hz] at hw
    have he := congrArg natDegree (eq_neg_of_add_eq_zero_left h)
    rw [natDegree_neg, natDegree_mul hw' hb', hw, natDegree_comp, natDegree_comp, hp] at he
    omega
  exact ⟨hinj _ (by simpa [hb] using h), hb⟩

private def diff (δ : Derivation k (K k) (K k)) (T : Polynomial (K k)) : Polynomial (K k) :=
  ∑ i ∈ Finset.range (T.natDegree + 1), C (δ (T.coeff i)) * X ^ i

omit [CharZero k] in
private lemma coeff_diff (δ : Derivation k (K k) (K k)) (T : Polynomial (K k)) (n : ℕ) :
    (diff δ T).coeff n = δ (T.coeff n) := by
  unfold diff
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < n), map_zero]

omit [CharZero k] in
private lemma diff_comp (δ : Derivation k (K k) (K k))
    (D : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    {P W : Polynomial (K k)} (hp : D P = 0)
    (hd : ∀ t : K k, D (C t) = -W * C (δ t)) (T : Polynomial (K k)) :
    D (T.comp P) = -W * (diff δ T).comp P := by
  change D (compRingHom P T) = -W * compRingHom P (diff δ T)
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow]
  unfold diff
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coe_compRingHom_apply, mul_comp, pow_comp, C_comp, X_comp,
    Derivation.leibniz, Derivation.leibniz_pow, hp, hd,
    smul_eq_mul]
  ring

private lemma complete_sq (a b c : Polynomial k) (ha : a ≠ 0) :
    (w a b) ^ 2 = 4 * C (j a) * (pol a b c - C (u a b c)) := by
  have hn : j a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
  have he : 4 * j a * (j b ^ 2 / (4 * j a)) = j b ^ 2 :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have hi := congrArg (C : K k →+* Polynomial (K k)) he
  rw [map_mul, map_mul, map_ofNat, map_pow] at hi
  unfold w pol u
  rw [map_sub, map_mul, map_ofNat]
  linear_combination -hi

private lemma derive_sq (δ : Derivation k (K k) (K k))
    (D : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    {P W : Polynomial (K k)} (hp : D P = 0)
    (hw : W.natDegree = 1) (hd : ∀ t : K k, D (C t) = -W * C (δ t))
    {a t : K k} (h : W ^ 2 = 4 * C a * (P - C t)) :
    D W = 2 * C a * C (δ t) - 2 * C (δ a) * (P - C t) := by
  have hn : W ≠ 0 := by intro hz; simp [hz] at hw
  have he := congrArg D h
  simp only [Derivation.leibniz_pow, Derivation.leibniz, map_sub, hp, hd, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  have h4 : D 4 = 0 := by exact D.map_natCast 4
  rw [h4] at he
  apply mul_left_cancel₀ (show 2 * W ≠ 0 by exact mul_ne_zero (by norm_num) hn)
  linear_combination he

private def lin (δ : Derivation k (K k) (K k)) (a : K k) (B : Polynomial (K k)) :=
  C (δ a) * B + C (2 * a) * diff δ B

private lemma split_eq (δ : Derivation k (K k) (K k))
    (D : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    {P W : Polynomial (K k)} (hP : P.natDegree = 2)
    (hp : D P = 0) (hw : W.natDegree = 1)
    (hd : ∀ t : K k, D (C t) = -W * C (δ t))
    {a t : K k} (h : W ^ 2 = 4 * C a * (P - C t)) (A B : Polynomial (K k))
    {g : K k} (hs : D (A.comp P + W * B.comp P) = C g) :
    diff δ A = 0 ∧
      C (2*a*δ t) * B - (C 2 * (X - C t)) * lin δ a B - C g = 0 := by
  rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, diff_comp δ D hp hd,
    diff_comp δ D hp hd, derive_sq δ D hp hw hd h] at hs
  have he : (C (2*a*δ t) * B - (C 2 * (X - C t)) * lin δ a B - C g).comp P +
      W * (-diff δ A).comp P = 0 := by
    simp only [lin, sub_comp, add_comp, mul_comp, C_comp, X_comp, neg_comp]
    simp only [map_mul, map_ofNat]
    linear_combination hs + (diff δ B).comp P * h
  obtain ⟨h₁, h₂⟩ := separate hP hw he
  exact ⟨neg_eq_zero.mp h₂, h₁⟩

omit [CharZero k] in
private lemma coeff_lin (δ : Derivation k (K k) (K k)) (a : K k) (B : Polynomial (K k))
    (i : ℕ) : (lin δ a B).coeff i = δ a * B.coeff i + 2*a*δ (B.coeff i) := by
  rw [lin, coeff_add, coeff_C_mul, coeff_C_mul, coeff_diff]

private lemma extract_eq (δ : Derivation k (K k) (K k)) (a t g : K k) (hg : g ≠ 0)
    (B : Polynomial (K k))
    (hs : C (2*a*δ t) * B - (C 2 * (X - C t)) * lin δ a B - C g = 0) :
    B ≠ 0 ∧ (lin δ a B).coeff B.natDegree = 0 ∧
    (∀ i : ℕ, (lin δ a B).coeff i =
      a * δ t * B.coeff (i+1) + t * (lin δ a B).coeff (i+1)) ∧
    g = 2*a*δ t * B.coeff 0 + 2*t*(lin δ a B).coeff 0 := by
  rw [mul_assoc (C 2), sub_mul] at hs
  have hi (i : ℕ) : (lin δ a B).coeff i =
      a * δ t * B.coeff (i+1) + t * (lin δ a B).coeff (i+1) := by
    have he := congrArg (fun p : Polynomial (K k) => p.coeff (i+1)) hs
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_C, Nat.succ_ne_zero, ite_false,
      coeff_zero] at he
    linear_combination -he / 2
  have hz := congrArg (fun p : Polynomial (K k) => p.coeff 0) hs
  simp only [coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_C_zero, coeff_zero] at hz
  refine ⟨?_, ?_, hi, ?_⟩
  · intro h
    rw [coeff_lin, h] at hz
    simp [hg] at hz
  · rw [hi B.natDegree, coeff_lin, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]
    simp
  · linear_combination -hz

-- Normalize by the top coefficient. Its differential equation says that
-- the weighted square 4*a*(B r)^2 belongs to the constant field.
theorem normalize (δ : Derivation k (K k) (K k))
    (ker : ∀ t : K k, δ t = 0 → ∃ z : k, t = algebraMap k (K k) z)
    (a t g : K k) (ha : a ≠ 0) (r : ℕ) (B : ℕ → K k) (hr : B r ≠ 0)
    (hL : δ a * B r + 2*a*δ (B r) = 0)
    (hs : ∀ i < r, δ a * B i + 2*a*δ (B i) =
      a*δ t * B (i+1) + t * (δ a * B (i+1) + 2*a*δ (B (i+1))))
    (hg : g = 2*a*δ t * B 0 + 2*t * (δ a * B 0 + 2*a*δ (B 0))) :
    ∃ (s : ℕ → K k) (e : k), s r = 1 ∧ (∀ i, B i = B r * s i) ∧ e ≠ 0 ∧
      4*a*(B r)^2 = algebraMap k (K k) e ∧
      (∀ i < r, 2 * δ (s i) = δ t * s (i+1) + 2 * t * δ (s (i+1))) ∧
      g^2 = algebraMap k (K k) e * a * (δ t * s 0 + 2*t*δ (s 0))^2 := by
  let s (i : ℕ) := B i / B r
  have hb (i : ℕ) : B i = B r * s i := (mul_div_cancel₀ _ hr).symm
  have hd (i : ℕ) : δ a * B i + 2*a*δ (B i) = 2*a*B r * δ (s i) := by
    rw [hb i, δ.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination s i * hL
  have hm : δ (a * (B r)^2) = 0 := by
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, δ.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    norm_num
    linear_combination B r * hL
  have hz : δ (4*a*(B r)^2) = 0 := by
    rw [mul_assoc, show (4 : K k) * (a * (B r)^2) = (4 : k) • (a * (B r)^2) by
      rw [Algebra.smul_def, map_ofNat], δ.map_smul, hm, smul_zero]
  obtain ⟨e,he⟩ := ker _ hz
  refine ⟨s, e, div_self hr, hb, ?_, he, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at he
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero _ hr) he
  · intro i hi
    have h := hs i hi
    rw [hd i, hd (i+1), hb (i+1)] at h
    apply mul_left_cancel₀ (mul_ne_zero ha hr)
    linear_combination h
  · rw [hg, hd 0, hb 0, ← he]
    ring

-- Integrate f/2 + X f' coefficientwise. Every nonzero term gains one
-- degree, since 1 + 2n and 2(n+1) are nonzero in characteristic zero.
private theorem rec_primitive (f : Polynomial k) (hf : f ≠ 0) :
    ∃ g : Polynomial k, C 2 * g.derivative = f + C 2 * (X * f.derivative) ∧
      ∀ z : k, (g + C z).natDegree = f.natDegree + 1 := by
  let b (n : ℕ) := f.coeff n * (1 + 2 * n) / (2 * (n + 1))
  let g : Polynomial k := f.sum (fun n _ => monomial (n+1) (b n))
  have hc (n : ℕ) : g.coeff (n+1) = b n := by
    unfold g
    rw [coeff_sum, sum]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [coeff_monomial, hi]
    · intro hn
      simp [b, notMem_support_iff.mp hn]
  have hn (n : ℕ) : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨g, ?_, ?_⟩
  · ext n
    have he : (X * f.derivative).coeff n = f.coeff n * n := by
      cases n with
      | zero => simp
      | succ m => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    rw [coeff_C_mul, coeff_derivative, hc, coeff_add, coeff_C_mul, he]
    unfold b
    have := hn n
    field_simp
  · intro z
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      rintro (_ | m) hm
      · omega
      rw [coeff_add, hc, coeff_C, ite_eq_right (by omega)]
      simp [b, coeff_eq_zero_of_natDegree_lt (show f.natDegree < m by omega)]
    · rw [coeff_add, hc, coeff_C, ite_eq_right (by omega), add_zero]
      have htop : (1 : k) + 2 * f.natDegree ≠ 0 := by
        exact_mod_cast (show 1 + 2 * f.natDegree ≠ 0 by omega)
      exact div_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) htop)
        (mul_ne_zero two_ne_zero (hn _))

theorem recurrence (δ : Derivation k (K k) (K k))
    (ker : ∀ t : K k, δ t = 0 → ∃ z : k, t = algebraMap k (K k) z)
    (t : K k) (r : ℕ) (s : ℕ → K k) (hr : s r = 1)
    (hs : ∀ i < r, 2 * δ (s i) = δ t * s (i+1) + 2 * t * δ (s (i+1))) :
    ∀ i ≤ r, ∃ f : Polynomial k, f ≠ 0 ∧ f.natDegree = r - i ∧ s i = aeval t f := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨1, one_ne_zero, by simp, by simp [hr]⟩
  | of_succ i hi ih =>
    obtain ⟨f,hf,hdeg,he⟩ := ih
    obtain ⟨g,hg,hgd⟩ := rec_primitive f hf
    have hh := congrArg (aeval t) hg
    simp only [map_mul, map_add, aeval_X, map_ofNat] at hh
    have hz : δ (s i - aeval t g) = 0 := by
      have ht := hs i hi
      rw [he, Derivation.comp_aeval_eq, smul_eq_mul] at ht
      rw [map_sub, Derivation.comp_aeval_eq, smul_eq_mul]
      apply mul_left_cancel₀ (show (2 : K k) ≠ 0 from two_ne_zero)
      linear_combination ht - δ t * hh
    obtain ⟨z,hz⟩ := ker _ hz
    refine ⟨g + C z, ?_, by rw [hgd, hdeg]; omega, ?_⟩
    · intro h
      have := hgd z
      rw [h, natDegree_zero] at this
      omega
    · rw [map_add, aeval_C, ← hz]
      ring

omit [CharZero k] in
theorem constant_eval (δ : Derivation k (K k) (K k))
    (ker : ∀ t : K k, δ t = 0 → ∃ z : k, t = algebraMap k (K k) z)
    (A : Polynomial (K k)) (hA : ∀ i, δ (A.coeff i) = 0) (c : Polynomial k) :
    ∃ q : Polynomial k, A.eval (j c) = j q := by
  choose z hz using fun i => ker _ (hA i)
  refine ⟨∑ i ∈ A.support, C (z i) * c^i, ?_⟩
  rw [eval_eq_sum, Polynomial.sum_def,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz,map_mul,map_pow]
  rfl

-- Substitute Y = 0 after separating the derivative equation. The even
-- part is constant in the rational-function variable and the remaining
-- identity forces the vertex value to be integral.
private lemma recover (a b c : Polynomial k) (ha : a ≠ 0)
    (δ : Derivation k (K k) (K k))
    (ker : ∀ t : K k, δ t = 0 → ∃ z : k, t = algebraMap k (K k) z)
    (D : Derivation k (Polynomial (K k)) (Polynomial (K k)))
    (S : Polynomial (K k)) (g : K k) (l : Polynomial k)
    (hg : g ≠ 0) (hl : S.eval 0 = j l) (hs : D S = C g) (hp : D (pol a b c) = 0)
    (hd : ∀ t : K k, D (C t) = -(w a b) * C (δ t)) :
    ∃ (r : ℕ) (F : ℕ → Polynomial k) (z : Polynomial k) (e : k),
      (∀ i ≤ r, F i ≠ 0 ∧ (F i).natDegree = r-i) ∧ e ≠ 0 ∧
      (j z) ^ 2 = algebraMap k (K k) e * (j c - u a b c) *
        (∑ i ∈ Finset.range (r+1), aeval (u a b c) (F i) * (j c)^i)^2 ∧
      g ^ 2 = algebraMap k (K k) e * j a *
        (δ (u a b c) * aeval (u a b c) (F 0) + 2 * u a b c * δ (aeval (u a b c) (F 0))) ^ 2 := by
  classical
  have hja : j a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
  have hP : (pol a b c).natDegree = 2 := natDegree_quadratic hja
  have hw : (w a b).natDegree = 1 := natDegree_linear (mul_ne_zero (by norm_num) hja)
  have hi := complete_sq a b c ha
  have hw' : (w a b)^2 = (C (4 * j a) * (X - C (u a b c))).comp (pol a b c) := by
    rw [mul_comp, C_comp, sub_comp, X_comp, C_comp, map_mul, map_ofNat]
    exact hi
  obtain ⟨A, B, hS⟩ := decompose _ _ hw _ hw' S
  rw [hS] at hs
  obtain ⟨hA,hB⟩ := split_eq δ D hP hp hw hd hi A B hs
  obtain ⟨hB0,hR,hL,hg0⟩ := extract_eq δ _ _ _ hg B hB
  simp only [coeff_lin] at hR hL hg0
  let r := B.natDegree
  have hbr : B.coeff r ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  obtain ⟨s,e,hr,hsi,he,heq,hsd,hg2⟩ := Quad.normalize δ ker _ _ _ hja r B.coeff hbr hR
    (fun i _ => hL i) hg0
  choose! F hF0 hFd hFe using recurrence δ ker _ _ s hr hsd
  have hAc (n : ℕ) : δ (A.coeff n) = 0 := by
    rw [← coeff_diff, hA, coeff_zero]
  obtain ⟨q,hq⟩ := constant_eval δ ker A hAc c
  refine ⟨r,F,l-q,e,(fun i h => ⟨hF0 i h, hFd i h⟩),he,?_,?_⟩
  · have hb : B.eval (j c) = B.coeff r *
        ∑ i ∈ Finset.range (r+1), aeval (u a b c) (F i) * (j c)^i := by
      conv_lhs => rw [B.as_sum_range_C_mul_X_pow]
      rw [eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i h
      have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp h)
      rw [eval_mul, eval_C, eval_pow, eval_X, hsi i, hFe i hir, mul_assoc]
    rw [hS, eval_add, eval_mul, eval_comp, eval_comp] at hl
    have hpc : (pol a b c).eval 0 = j c := by simp [pol]
    have hwb : (w a b).eval 0 = j b := by simp [w]
    rw [hpc, hwb, hq, hb] at hl
    have hsq := congrArg (Polynomial.eval (0 : K k)) hi
    simp only [eval_pow, eval_mul, eval_sub, eval_ofNat, hwb, eval_C, hpc] at hsq
    rw [map_sub, ← hl, add_sub_cancel_left, mul_pow, hsq, ← heq]
    ring
  · rwa [← hFe 0 (Nat.zero_le _)]

omit [CharZero k] in
theorem integral {t : K k} (r : ℕ) (F : ℕ → Polynomial k)
    (hF : ∀ i ≤ r, F i ≠ 0 ∧ (F i).natDegree = r - i)
    (c z : Polynomial k) (e : k) (he : e ≠ 0)
    (hz : (j z) ^ 2 = algebraMap k (K k) e * (j c - t) *
      (∑ i ∈ Finset.range (r+1), aeval t (F i) * (j c)^i)^2) :
    ∃ p : Polynomial k, j p = t := by
  let U (i : ℕ) := (F i).map (algebraMap k (Polynomial k)) * C (c^i)
  let S := ∑ i ∈ Finset.range (r+1), U i
  have hU (i : ℕ) (hi : i ∈ Finset.range (r+1)) : (U i).natDegree ≤ r - i :=
    (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans_eq (hF i (by simpa using hi)).2)
  have h0 : (F 0).natDegree = r := by simpa using (hF 0 (Nat.zero_le _)).2
  have hc : S.coeff r = C (F 0).leadingCoeff := by
    unfold S
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp only [U, coeff_mul_C, coeff_map, pow_zero, mul_one, leadingCoeff, h0]
      rfl
    · intro i hi hn
      have := hU i hi
      have := Finset.mem_range.mp hi
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hu : IsUnit (S.coeff r) := by
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (hF 0 (Nat.zero_le _)).1)).map C
  have hs : S.natDegree = r :=
    le_antisymm (natDegree_sum_le_of_forall_le _ _ (fun i hi => (hU i hi).trans (Nat.sub_le _ _)))
      (le_natDegree_of_ne_zero hu.ne_zero)
  have hlu : IsUnit S.leadingCoeff := by rwa [leadingCoeff, hs]
  let M := C (C e) * (X - C c) * S^2
  have hm : 0 < M.natDegree := by
    have hce : (C (C e) : Polynomial (Polynomial k)) ≠ 0 := by simp [he]
    have hS : S ≠ 0 := leadingCoeff_ne_zero.mp hlu.ne_zero
    unfold M
    rw [natDegree_mul (mul_ne_zero hce (X_sub_C_ne_zero c)) (pow_ne_zero _ hS),
      natDegree_mul hce (X_sub_C_ne_zero c), natDegree_X_sub_C]
    omega
  have hm' : IsUnit (M+C (z^2)).leadingCoeff := by
    rw [leadingCoeff, natDegree_add_C, coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h => (hm.ne' h).elim), add_zero, ← leadingCoeff]
    unfold M
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one,
      leadingCoeff_pow]
    exact ((isUnit_iff_ne_zero.mpr he).map C).mul (hlu.pow _)
  have hS : aeval t S = ∑ i ∈ Finset.range (r+1), aeval t (F i) * (j c)^i := by
    unfold S
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold U
    rw [map_mul, aeval_C, map_pow,
      ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq k (Polynomial k) (K k)).symm]
  have ev : aeval t (M + C (z^2)) = 0 := by
    have hce : j (C e) = algebraMap k (K k) e :=
      (IsScalarTower.algebraMap_apply k (Polynomial k) (K k) e).symm
    simp only [M, map_add, map_mul, aeval_C, map_sub, aeval_X, map_pow, hS]
    change j (C e) * (t-j c) * _ + (j z)^2 = 0
    rw [hce, hz]
    ring
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨_, monic_C_mul_of_mul_leadingCoeff_eq_one hm'.unit.inv_mul, ?_⟩
  rw [← aeval_def, map_mul, ev, mul_zero]

-- After t descends to a polynomial p, the normalized bottom equation
-- factors through p'. Its nonzero constant left side forces a unit.
omit [CharZero k] in
theorem unit_scale (δ : Derivation k (K k) (K k))
    (hδ : ∀ p : Polynomial k, δ (j p) = j p.derivative)
    (a p F : Polynomial k) (e g : k) (hg : g ≠ 0) (he : e ≠ 0)
    (t z : K k) (hp : j p = t) (hz : z = aeval t F)
    (hu : (algebraMap k (K k) g)^2 = algebraMap k (K k) e * j a * (δ t * z + 2*t*δ z)^2) :
    ∃ s : Polynomial k, IsUnit (a * (p.derivative * s)^2) := by
  let s := aeval p F + 2*p*aeval p F.derivative
  have ha (q : Polynomial k) : j (aeval p q) = aeval t q := by
    rw [← hp]
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom k (Polynomial k) (K k)) p q).symm
  have hds : j (p.derivative * s) = δ t * z + 2*t*δ z := by
    unfold s
    rw [map_mul, map_add, map_mul, map_mul, map_ofNat, ha, ha, hp, ← hδ, hp, hz,
      Derivation.comp_aeval_eq, smul_eq_mul]
    ring
  have hC (x : k) : j (C x) = algebraMap k (K k) x :=
    IsScalarTower.algebraMap_apply k (Polynomial k) (K k) x |>.symm
  have h : C (g ^ 2 / e) = a * (p.derivative * s)^2 := by
    apply IsFractionRing.injective (Polynomial k) (K k)
    change j _ = j _
    rw [hC, map_div₀, map_pow, map_mul, map_pow, hds, hu]
    have hne := (map_ne_zero (algebraMap k (K k))).mpr he
    field_simp
  refine ⟨s, ?_⟩
  rw [← h]
  exact (isUnit_iff_ne_zero.mpr (div_ne_zero (pow_ne_zero _ hg) he)).map C

theorem degrees (a b c p s : Polynomial k) (ha : a ≠ 0) (hp : j p = u a b c)
    (hu : IsUnit (a * (p.derivative * s)^2)) :
    a.natDegree = 0 ∧ (b^2 - 4*a*c).natDegree = 1 := by
  have ha0 := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_left hu)
  have hd : IsUnit p.derivative := isUnit_of_mul_isUnit_left
    ((isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (isUnit_of_mul_isUnit_right hu))
  have hd0 := natDegree_eq_zero_of_isUnit hd
  rw [natDegree_derivative] at hd0
  have hnp : p.natDegree ≠ 0 := mt derivative_eq_zero.mpr hd.ne_zero
  have hp1 : p.natDegree = 1 := by omega
  have hne : p ≠ 0 := fun he => hnp (by rw [he,natDegree_zero])
  have h4 : (4 : Polynomial k) ≠ 0 := by norm_num
  have he : b^2 - 4*a*c = -(4*a*p) := by
    have hi := IsFractionRing.injective (Polynomial k) (K k)
    have hja : j a ≠ 0 := fun hz => ha (hi (hz.trans (map_zero _).symm))
    apply hi
    change j _ = j _
    rw [map_sub, map_pow, map_mul, map_mul, map_ofNat, map_neg, map_mul, map_mul, map_ofNat, hp]
    unfold u
    field_simp
    ring
  rw [he,natDegree_neg,natDegree_mul (mul_ne_zero h4 ha) hne,natDegree_mul h4 ha,
    natDegree_ofNat,ha0,hp1]
  exact ⟨rfl,rfl⟩

-- Noetherian surjectivity argument from @zhupengshao-star, GaloisCase
-- (c3b1eb12a), Apache-2.0. Applied to the completed square (P,2ay+b).
section
open MvPolynomial Function

private theorem w2NoetherianInj {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hs : Surjective f) : Injective f := by
  let it : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  have his (n : ℕ) : Surjective (it n) := by
    induction n with
    | zero => exact surjective_id
    | succ n h => exact hs.comp h
  let chain : ℕ →o Ideal R := ⟨fun n => RingHom.ker (it n), monotone_nat_of_le_succ (by
    intro n x hx
    change f (it n x) = 0
    rw [show it n x = 0 from hx, map_zero])⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) chain
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := his n x
  have h1 : y ∈ chain (n+1) := by change f (it n y) = 0; rw [hy]; exact hx
  rw [← hn (n+1) (by omega)] at h1
  change x = 0
  rw [← hy]
  exact h1

private theorem w2GalSurj {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hc : ∀ i, MvPolynomial.X i ∈ Algebra.adjoin k (Set.range F)) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ F (G i)) = MvPolynomial.X ∧ (fun i => bind₁ G (F i)) = MvPolynomial.X := by
  classical
  have hr : (bind₁ F).range = ⊤ := by
    rw [← aeval_eq_bind₁, aeval_range, eq_top_iff, ← adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hc i
  have hs : Surjective (bind₁ F) := fun x => show x ∈ (bind₁ F).range from (by rw [hr]; trivial)
  have hi := w2NoetherianInj (bind₁ F).toRingHom hs
  choose G hG using fun i : Fin 2 => hs (MvPolynomial.X i)
  refine ⟨G, funext hG, ?_⟩
  funext i
  apply hi
  change bind₁ F (bind₁ G (F i)) = bind₁ F (MvPolynomial.X i)
  rw [bind₁_bind₁, funext hG, bind₁_X_left, AlgHom.id_apply, bind₁_X_right]
end

-- The coordinate-component criterion is due to @irosphis (9b9e84bee).
theorem inverse (a b c : Polynomial k) (Q : A k) (ha : a ≠ 0)
    (hj : IsUnit (jac (src a b c) Q)) (h0 : a.natDegree = 0)
    (h1 : (b^2 - 4*a*c).natDegree = 1) :
    ∃ G : Fin 2 → A k,
      (fun i => MvPolynomial.bind₁ ![src a b c,Q] (G i)) = MvPolynomial.X ∧
      (fun i => MvPolynomial.bind₁ G (![src a b c,Q] i)) = MvPolynomial.X := by
  classical
  let x : A k := MvPolynomial.X 0
  let y : A k := MvPolynomial.X 1
  let T := 2 * atX a * y + atX b
  let P := src a b c
  apply Conjectures.PlanarJacobian.CoordinateComponent k P Q T _ hj
  apply w2GalSurj
  let S := Algebra.adjoin k (Set.range (![P,T] : Fin 2 → A k))
  have hP : P ∈ S := Algebra.subset_adjoin ⟨0,rfl⟩
  have hT : T ∈ S := Algebra.subset_adjoin ⟨1,rfl⟩
  have Cmem (z : k) : MvPolynomial.C z ∈ S := S.algebraMap_mem z
  have haC : atX a = MvPolynomial.C (a.coeff 0) := by
    unfold atX
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0, aeval_C]
    rfl
  have hane : a.coeff 0 ≠ 0 := by
    intro hz
    exact ha (by rw [eq_C_of_natDegree_eq_zero h0,hz,map_zero])
  have unscale (z : k) (hz : z ≠ 0) (L : A k) (h : MvPolynomial.C z * L ∈ S) : L ∈ S := by
    have hm := S.mul_mem (Cmem z⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul] at hm
  let Δ := b^2 - 4*a*c
  have hd : Δ.natDegree = 1 := h1
  have hne : Δ.coeff 1 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (fun eq => by simp [eq] at hd)
  have he : atX Δ = T^2 - 4 * atX a * P := by
    have hdis : atX Δ = (atX b)^2 - 4 * atX a * atX c := by
      unfold atX Δ
      simp only [map_sub,map_pow,map_mul,map_ofNat]
    rw [hdis]
    unfold T P src y
    ring
  have hΔ : atX Δ ∈ S := by
    rw [he,haC]
    exact S.sub_mem (S.pow_mem hT 2) (S.mul_mem (S.mul_mem (show (4 : A k) ∈ S by simpa only [map_ofNat] using Cmem 4) (Cmem _)) hP)
  have hx : x ∈ S := by
    apply unscale _ hne
    have ht : atX Δ = MvPolynomial.C (Δ.coeff 1) * x + MvPolynomial.C (Δ.coeff 0) := by
      unfold atX x
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hd.le, map_add,map_mul,aeval_C,aeval_X,aeval_C]
      rfl
    rw [ht] at hΔ
    simpa only [add_sub_cancel_right] using S.sub_mem hΔ (Cmem (Δ.coeff 0))
  have allb (t : Polynomial k) : atX t ∈ S := by
    induction t using Polynomial.induction_on' with
    | add p q hp hq =>
      unfold atX at *
      rw [map_add]
      exact S.add_mem hp hq
    | monomial n z =>
      unfold atX
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      exact S.mul_mem (Cmem z) (S.pow_mem hx n)
  have hb := allb b
  have hy : y ∈ S := by
    apply unscale (2 * a.coeff 0) (mul_ne_zero (by norm_num) hane)
    rw [map_mul,map_ofNat,← haC]
    simpa only [T,add_sub_cancel_right] using S.sub_mem hT hb
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem solve (a b c : Polynomial k) (Q : A k) (ha : a ≠ 0)
    (h : IsUnit (jac (src a b c) Q)) :
    a.natDegree = 0 ∧ (b^2 - 4*a*c).natDegree = 1 := by
  obtain ⟨δ,hδ,ker,dx,hdx,hx⟩ := ratDeriv k
  obtain ⟨D,S,g,l,hg,hl,hs,hp,hd⟩ := bridge a b c Q h δ hδ dx hdx hx
  have hg' : algebraMap k (K k) g ≠ 0 := (map_ne_zero_iff _ (algebraMap k (K k)).injective).mpr hg
  obtain ⟨r,F,z,e,hF,he,hz,hg2⟩ := recover a b c ha δ ker D S _ l hg' hl hs hp hd
  obtain ⟨p,heq⟩ := Quad.integral r F hF c z e he hz
  obtain ⟨s,hu⟩ := unit_scale δ hδ a p (F 0) e g hg he _ _ heq rfl hg2
  exact degrees a b c p s ha heq hu

end Quad
end

theorem Conjectures.PlanarJacobian.BlueQuadraticTransverseDiscriminant : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ (a b c : Polynomial k) (Q : A), a ≠ 0 →
    let atX : Polynomial k → A := fun f => Polynomial.aeval (X 0) f
    let P := atX a * X 1 ^ 2 + atX b * X 1 + atX c
    IsUnit (J P Q) →
    a.natDegree = 0 ∧ (b ^ 2 - 4 * a * c).natDegree = 1 ∧ Inv ![P,Q]) := by
  classical
  intro k _ _ A X J Inv a b c Q ha atX P hj
  obtain ⟨h0,h1⟩ := Quad.solve a b c Q ha hj
  exact ⟨h0,h1,Quad.inverse a b c Q ha hj h0 h1⟩
