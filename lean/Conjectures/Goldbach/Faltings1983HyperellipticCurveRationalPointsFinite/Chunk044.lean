import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk043

-- FaltActualEtaleDescentImageDraft
section
open Polynomial DotFaltSquareClasses IsDedekindDomain DotFaltPointwiseDescent
open scoped NumberField nonZeroDivisors
namespace DotFaltEtale
noncomputable section
abbrev descentPolynomial (d : ℕ) (c : ℤ) : ℚ[X] := X^d + C (c : ℚ)
theorem descentRoot_pow (d : ℕ) (c : ℤ) (g : ℚ[X]) (hg : g ∣ descentPolynomial d c) :
    (AdjoinRoot.root g)^d = -(c : AdjoinRoot g) := by
  have h : AdjoinRoot.mk g (descentPolynomial d c) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
  change AdjoinRoot.mk g (X^d + C (c : ℚ)) = 0 at h
  rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_intCast, add_eq_zero_iff_eq_neg] at h
  exact h
theorem descentElement_isUnit {d : ℕ} {c : ℤ} {x y : ℚ}
    (h : y^2=x^d+(c:ℚ)) (hy : y ≠ 0) :
    IsUnit (AdjoinRoot.mk (descentPolynomial d c) (C x-X)) := by
  let f := descentPolynomial d c
  let j := AdjoinRoot.of f
  have hf := descentRoot_pow d c f (dvd_refl f)
  have hp : (j x)^d-(AdjoinRoot.root f)^d=(j y)^2 := by
    rw [hf, sub_neg_eq_add, ← j.map_pow x d, ← j.map_pow y 2, h, map_add, map_intCast]
  have hdiv := sub_dvd_pow_sub_pow (j x) (AdjoinRoot.root f) d
  rw [hp] at hdiv
  simpa only [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using
    isUnit_of_dvd_unit hdiv (((isUnit_iff_ne_zero.mpr hy).map j).pow 2)
def descentClass {d : ℕ} {c : ℤ} {x y : ℚ}
    (h : y^2=x^d+(c:ℚ)) (hy : y ≠ 0) :
    SqQuot (AdjoinRoot (descentPolynomial d c))ˣ :=
  ((descentElement_isUnit h hy).unit : (AdjoinRoot (descentPolynomial d c))ˣ)
theorem finite_bad_places (K : Type*) [Field K] [NumberField K]
    (d : ℕ) (c : ℤ) (hd : 0 < d) (hc : c ≠ 0) :
    Set.Finite {v : HeightOneSpectrum (𝓞 K) | (d:𝓞 K)*(c:𝓞 K) ∈ v.asIdeal} := by
  let z : 𝓞 K := (d:𝓞 K)*(c:𝓞 K)
  have hz : z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Int.cast_ne_zero.mpr hc)
  have hspan : (Ideal.span {z} : Ideal (𝓞 K)) ≠ 0 := by
    intro h
    exact hz (Ideal.span_singleton_eq_bot.mp h)
  exact (Ideal.finite_factors hspan).subset (fun v hv => Ideal.dvd_span_singleton.mpr hv)
theorem finite_descentClasses (d : ℕ) (c : ℤ) (ho : Odd d) (hd : 0 < d) (hc : c ≠ 0) :
    Set.Finite {q : SqQuot (AdjoinRoot (descentPolynomial d c))ˣ |
      ∃ x y : ℚ, ∃ (h : y^2=x^d+(c:ℚ)) (hy : y ≠ 0), q = descentClass h hy} := by
  let f := descentPolynomial d c
  have hm : f.Monic := DotFaltPolynomial.affine_monic d (c:ℚ) hd
  letI : Fact (f ≠ 0) := ⟨hm.ne_zero⟩
  have hs : Squarefree f := DotFaltPolynomial.affine_squarefree d (c:ℚ) hd (by exact_mod_cast hc)
  let S (i : Factor f) : Set (HeightOneSpectrum (FactorIntegers i)) :=
    {v | (d : FactorIntegers i)*(c : FactorIntegers i) ∈ v.asIdeal}
  refine (finite_etale_parity_classes hm hs S (fun i => finite_bad_places (FactorField i) d c hd hc)).subset ?_
  rintro q ⟨x,y,h,hy,rfl⟩ i v hv
  have hgd : ¬ ringChar (Residue v) ∣ d := by
    intro hdv
    apply hv
    change (d : FactorIntegers i)*(c : FactorIntegers i) ∈ v.asIdeal
    have hz := (CharP.cast_eq_zero_iff (Residue v) (ringChar (Residue v)) d).mpr hdv
    have hm' : (d : FactorIntegers i) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_natCast] using hz)
    exact v.asIdeal.mul_mem_right _ hm'
  have hgc : ¬ (ringChar (Residue v) : ℤ) ∣ c := by
    intro hcv
    apply hv
    change (d : FactorIntegers i)*(c : FactorIntegers i) ∈ v.asIdeal
    have hz := (CharP.intCast_eq_zero_iff (Residue v) (ringChar (Residue v)) c).mpr hcv
    have hm' : (c : FactorIntegers i) ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_intCast] using hz)
    exact v.asIdeal.mul_mem_left _ hm'
  let α := AdjoinRoot.root i.val
  have hα : α^d = -(c : FactorField i) := descentRoot_pow d c i.val (factor_spec hm.ne_zero i).2.2
  let u := (descentElement_isUnit h hy).unit
  let ui := unitsFactorEquiv hm hs u i
  have hval : (ui : FactorFraction i) = (x : FactorFraction i) -
      algebraMap (FactorIntegers i) (FactorFraction i) (integerRoot d c α hd hα) := by
    change factorFractionEquiv i (factorRingEquiv hm hs (u : AdjoinRoot f) i) = _
    rw [IsUnit.unit_spec, factorRingEquiv_mk, map_sub, AdjoinRoot.mk_X, map_sub]
    have hx : AdjoinRoot.mk i.val (C x) = (x : FactorField i) :=
      map_ratCast ((AdjoinRoot.mk i.val).comp C) x
    rw [hx, map_ratCast]
    congr 1
    exact (IsLocalization.algEquiv (FactorIntegers i)⁰ (FactorField i) (FactorFraction i)).commutes
      (integerRoot d c α hd hα)
  have he := rational_point_count_even v ho hd h hy α hα hgd hgc
  rw [← hval] at he
  change countParity (FactorIntegers i) v ui = 1
  change Multiplicative.ofAdd ((fieldOrder v (ui : FactorFraction i) : ℤ) : ZMod 2) = 1
  obtain ⟨n,hn⟩ := he
  have htwo : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
  have hn0 : ((n+n : ℤ) : ZMod 2) = 0 := by
    rw [← two_mul, Int.cast_mul]
    change (2 : ZMod 2) * (n : ZMod 2) = 0
    rw [htwo, zero_mul]
  rw [hn, hn0]
  rfl
end
end DotFaltEtale
end

-- FaltMumfordMonicDraft
section
open Polynomial
namespace DotFaltMumford
variable {K : Type*} [Field K]
noncomputable def signedEval (f a : K[X]) : AdjoinRoot f :=
  (-1) ^ a.natDegree * AdjoinRoot.mk f a
theorem signedEval_mul (f a b : K[X]) (ha : a.Monic) (hb : b.Monic) :
    signedEval f (a * b) = signedEval f a * signedEval f b := by
  simp only [signedEval, ha.natDegree_mul hb, pow_add, map_mul]
  ring
theorem signedEval_normalized_reduction (f a c b : K[X]) (scale : K) (hscale : scale ≠ 0)
    (hf : f.Monic) (ha : a.Monic) (hc : c.Monic) (hod : Odd f.natDegree)
    (h : C scale * (a * c) = f - b ^ 2) :
    ∃ y : AdjoinRoot f, signedEval f a * signedEval f c = y ^ 2 := by
  have hd : (f - b ^ 2).natDegree = a.natDegree + c.natDegree := by
    rw [← h, natDegree_C_mul hscale, ha.natDegree_mul hc]
  have hl : (f - b ^ 2).leadingCoeff = scale := by
    rw [← h, leadingCoeff_mul, leadingCoeff_C, (ha.mul hc).leadingCoeff, mul_one]
  have e := congrArg (AdjoinRoot.mk f) h
  simp only [map_mul, map_pow, map_sub, AdjoinRoot.mk_self, zero_sub] at e
  have hs : signedEval f a * signedEval f c =
      (-1) ^ (a.natDegree + c.natDegree) * (AdjoinRoot.mk f a * AdjoinRoot.mk f c) := by
    simp only [signedEval, pow_add]
    ring
  by_cases hsmall : 2 * b.natDegree < f.natDegree
  · have hdeg : (b ^ 2).natDegree < f.natDegree :=
      Polynomial.natDegree_pow_le.trans_lt hsmall
    have hpar : Odd (a.natDegree + c.natDegree) := by
      rw [← hd, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg]
      exact hod
    have hcoeff : scale = 1 := by
      rw [← hl, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hdeg), hf.leadingCoeff]
    rw [hcoeff, C_1, map_one, one_mul] at e
    refine ⟨AdjoinRoot.mk f b, ?_⟩
    rw [hs, hpar.neg_one_pow, e]
    ring
  · have hbig : f.natDegree < 2 * b.natDegree := by
      obtain ⟨k, hk⟩ := hod
      omega
    have hb : b ≠ 0 := by
      intro hb
      rw [hb, natDegree_zero, mul_zero] at hbig
      exact (Nat.not_lt_zero _) hbig
    have hpow : (b ^ 2).natDegree = 2 * b.natDegree :=
      Polynomial.natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb))
    have hdeg : f.natDegree < (b ^ 2).natDegree := by rw [hpow]; exact hbig
    have hpar : Even (a.natDegree + c.natDegree) := by
      rw [← hd, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hdeg, hpow]
      exact ⟨b.natDegree, by omega⟩
    have hcoeff : scale = -(b.leadingCoeff ^ 2) := by
      rw [← hl, Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree hdeg),
        Polynomial.leadingCoeff_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hb))]
    let l := AdjoinRoot.mk f (C (b.leadingCoeff))
    let r := AdjoinRoot.mk f (C (b.leadingCoeff⁻¹))
    have hInv : r * l = 1 := by
      change AdjoinRoot.mk f (C (b.leadingCoeff⁻¹)) * AdjoinRoot.mk f (C (b.leadingCoeff)) = 1
      rw [← map_mul, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hb), C_1, map_one]
    rw [hcoeff, C_neg, C_pow, map_neg, map_pow] at e
    have ez : l ^ 2 * (AdjoinRoot.mk f a * AdjoinRoot.mk f c) = (AdjoinRoot.mk f b) ^ 2 := by
      change l ^ 2 * (AdjoinRoot.mk f a * AdjoinRoot.mk f c) = _
      apply neg_injective
      simpa only [l, neg_mul, mul_assoc] using e
    refine ⟨r * AdjoinRoot.mk f b, ?_⟩
    rw [hs, hpar.neg_one_pow, one_mul]
    calc
      _ = (r * l) ^ 2 * (AdjoinRoot.mk f a * AdjoinRoot.mk f c) := by rw [hInv, one_pow, one_mul]
      _ = r ^ 2 * (l ^ 2 * (AdjoinRoot.mk f a * AdjoinRoot.mk f c)) := by ring
      _ = _ := by rw [ez, mul_pow]
end DotFaltMumford
end

-- FaltMumfordSquareQuotientDraft
section
open Polynomial
namespace DotFaltMumford
variable {K : Type*} [Field K]
theorem signedEval_isUnit_of_coprime (f a : K[X]) (h : IsCoprime a f) :
    IsUnit (signedEval f a) := by
  obtain ⟨r, s, hrs⟩ := h
  have he := congrArg (AdjoinRoot.mk f) hrs
  have hu : AdjoinRoot.mk f r * AdjoinRoot.mk f a = 1 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] using he
  have ha : IsUnit (AdjoinRoot.mk f a) := by
    apply isUnit_of_mul_isUnit_right (x := AdjoinRoot.mk f r)
    rw [hu]
    exact isUnit_one
  exact (isUnit_one.neg.pow a.natDegree).mul ha
abbrev UnitSquareClass (f : K[X]) :=
  (AdjoinRoot f)ˣ ⧸ (powMonoidHom (α := (AdjoinRoot f)ˣ) 2).range
noncomputable def signedClass (f a : K[X]) (h : IsCoprime a f) : UnitSquareClass f :=
  QuotientGroup.mk' _ (signedEval_isUnit_of_coprime f a h).unit
private theorem quotient_eq_of_mul_sq {A : Type*} [CommGroup A] (u v w : A)
    (h : u * v = w ^ 2) :
    (u : A ⧸ (powMonoidHom (α := A) 2).range) =
      (v : A ⧸ (powMonoidHom (α := A) 2).range) := by
  let q := QuotientGroup.mk' (powMonoidHom (α := A) 2).range
  have hs (x : A) : (q x) ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  have hh : q u * q v = 1 := by rw [← map_mul, h, map_pow, hs]
  change q u = q v
  calc
    q u = q u * (q v) ^ 2 := by rw [hs, mul_one]
    _ = (q u * q v) * q v := by rw [pow_two, mul_assoc]
    _ = q v := by rw [hh, one_mul]
theorem signedClass_reduction_eq (f a c : K[X]) (ha : IsCoprime a f) (hc : IsCoprime c f)
    (h : ∃ y : AdjoinRoot f, signedEval f a * signedEval f c = y ^ 2) :
    signedClass f a ha = signedClass f c hc := by
  obtain ⟨y, hy⟩ := h
  let u := (signedEval_isUnit_of_coprime f a ha).unit
  let v := (signedEval_isUnit_of_coprime f c hc).unit
  have hu : IsUnit (y ^ 2) := by
    rw [← hy]
    exact (signedEval_isUnit_of_coprime f a ha).mul (signedEval_isUnit_of_coprime f c hc)
  have hyu : IsUnit y := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hu
  have hUV : u * v = hyu.unit ^ 2 := by
    apply Units.ext
    change ((u : (AdjoinRoot f)ˣ) : AdjoinRoot f) * (v : AdjoinRoot f) =
      ((hyu.unit : (AdjoinRoot f)ˣ) : AdjoinRoot f) ^ 2
    simpa only [u, v, IsUnit.unit_spec] using hy
  exact quotient_eq_of_mul_sq u v hyu.unit hUV
theorem signedClass_compose (f a c : K[X]) (ha : a.Monic) (hc : c.Monic)
    (haf : IsCoprime a f) (hcf : IsCoprime c f) (hacf : IsCoprime (a * c) f) :
    signedClass f (a * c) hacf = signedClass f a haf * signedClass f c hcf := by
  let q := QuotientGroup.mk' (powMonoidHom (α := (AdjoinRoot f)ˣ) 2).range
  unfold signedClass
  rw [← map_mul q]
  apply congrArg q
  apply Units.ext
  simp only [Units.val_mul, IsUnit.unit_spec]
  exact signedEval_mul f a c ha hc
theorem signedClass_monic_reduce_eq (f a c b : K[X]) (scale : K) (hscale : scale ≠ 0)
    (hf : f.Monic) (ha : a.Monic) (hc : c.Monic) (hod : Odd f.natDegree)
    (haf : IsCoprime a f) (hcf : IsCoprime c f) (h : C scale * (a * c) = f - b ^ 2) :
    signedClass f a haf = signedClass f c hcf :=
  signedClass_reduction_eq f a c haf hcf
    (signedEval_normalized_reduction f a c b scale hscale hf ha hc hod h)
end DotFaltMumford
end

-- FaltFieldOrderValuationAdapter
section
namespace DotFaltPointwiseDescent
open FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
theorem valuation_eq_exp_neg_fieldOrder_of_int (v : HeightOneSpectrum R)
    (a : R) (ha : a ≠ 0) :
    v.valuation (FractionRing R) (algebraMap R (FractionRing R) a) =
      WithZero.exp (-fieldOrder v (algebraMap R (FractionRing R) a)) := by
  have hI : (Ideal.span {a} : Ideal R) ≠ 0 := by
    intro e
    exact ha (by simpa [e] using (Ideal.mem_span_singleton_self a : a ∈ Ideal.span {a}))
  rw [v.valuation_of_algebraMap, v.intValuation_if_neg ha]
  unfold fieldOrder
  rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal _ _ hI]
theorem valuation_eq_exp_neg_fieldOrder (v : HeightOneSpectrum R) (x : FractionRing R)
    (hx : x ≠ 0) :
    v.valuation (FractionRing R) x = WithZero.exp (-fieldOrder v x) := by
  obtain ⟨a,b,hb,hx'⟩ := IsFractionRing.div_surjective R x
  let i : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hi : Function.Injective i := IsFractionRing.injective R (FractionRing R)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : i b ≠ 0 := fun h => hb0 (hi (h.trans (map_zero i).symm))
  change i a / i b = x at hx'
  have ha : a ≠ 0 := by
    intro h
    exact hx (by rw [← hx',h,map_zero,zero_div])
  have hprod : x*i b = i a := by rw [← hx', div_mul_cancel₀ _ hb']
  have horder := congrArg (fieldOrder v) hprod
  rw [fieldOrder_mul v x (i b) hx hb'] at horder
  rw [← hx', Valuation.map_div, valuation_eq_exp_neg_fieldOrder_of_int v _ ha,
    valuation_eq_exp_neg_fieldOrder_of_int v _ hb0, ← WithZero.exp_sub, hx']
  congr 1
  dsimp only [i] at horder ⊢
  omega
theorem fieldOrder_mem_valuationSubring_iff (v : HeightOneSpectrum R) (x : FractionRing R)
    (hx : x ≠ 0) :
    x ∈ (v.valuation (FractionRing R)).valuationSubring ↔ 0 ≤ fieldOrder v x := by
  rw [Valuation.mem_valuationSubring_iff, valuation_eq_exp_neg_fieldOrder v x hx,
    WithZero.exp_le_one_iff, neg_nonpos]
theorem fieldOrder_pow (v : HeightOneSpectrum R) (x : FractionRing R) (hx : x ≠ 0)
    (n : ℕ) : fieldOrder v (x^n) = (n : ℤ)*fieldOrder v x := by
  induction n with
  | zero =>
    have H := fieldOrder_mul v (1 : FractionRing R) 1 one_ne_zero one_ne_zero
    simp only [one_mul] at H
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ,fieldOrder_mul v _ _ (pow_ne_zero _ hx) hx, ih,Nat.cast_succ]
    ring
theorem fieldOrder_add_of_lt (v : HeightOneSpectrum R) (x y : FractionRing R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : fieldOrder v x < fieldOrder v y) :
    x+y ≠ 0 ∧ fieldOrder v (x+y) = fieldOrder v x := by
  have hν : v.valuation (FractionRing R) y < v.valuation (FractionRing R) x := by
    rw [valuation_eq_exp_neg_fieldOrder v y hy,valuation_eq_exp_neg_fieldOrder v x hx,
      WithZero.exp_lt_exp]
    omega
  have H := (v.valuation (FractionRing R)).map_add_eq_of_lt_left hν
  have hn : x+y ≠ 0 := by
    intro ht
    rw [ht,map_zero,valuation_eq_exp_neg_fieldOrder v x hx] at H
    exact WithZero.exp_ne_zero H.symm
  rw [valuation_eq_exp_neg_fieldOrder v _ hn,valuation_eq_exp_neg_fieldOrder v x hx,
    WithZero.exp_inj] at H
  exact ⟨hn, by omega⟩
theorem fieldOrder_add_of_ne (v : HeightOneSpectrum R) (x y : FractionRing R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : fieldOrder v x ≠ fieldOrder v y) :
    x+y ≠ 0 ∧ fieldOrder v (x+y) = min (fieldOrder v x) (fieldOrder v y) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left h.le]
    exact fieldOrder_add_of_lt v x y hx hy h
  · rw [min_eq_right h.le,add_comm]
    exact fieldOrder_add_of_lt v y x hy hx h
@[simp] theorem fieldOrder_zero (v : HeightOneSpectrum R) :
    fieldOrder v (0 : FractionRing R) = 0 := by
  simp only [fieldOrder,FractionalIdeal.spanSingleton_zero,FractionalIdeal.count_zero]
theorem fieldOrder_neg (v : HeightOneSpectrum R) (x : FractionRing R) :
    fieldOrder v (-x) = fieldOrder v x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  · have H := (v.valuation (FractionRing R)).map_neg x
    rw [valuation_eq_exp_neg_fieldOrder v _ (neg_ne_zero.mpr hx),
      valuation_eq_exp_neg_fieldOrder v _ hx,WithZero.exp_inj] at H
    omega
theorem fieldOrder_pow_all (v : HeightOneSpectrum R) (x : FractionRing R) (n : ℕ) :
    fieldOrder v (x^n) = (n : ℤ)*fieldOrder v x := by
  by_cases hx : x = 0
  · by_cases hn : n = 0
    · simpa only [hn,pow_zero,Nat.cast_zero,zero_mul] using
        (fieldOrder_pow v (1 : FractionRing R) one_ne_zero 0)
    · simp only [hx,zero_pow hn,fieldOrder_zero,mul_zero]
  · exact fieldOrder_pow v x hx n
theorem fieldOrder_mem_valuationSubring (v : HeightOneSpectrum R) (x : FractionRing R) :
    x ∈ (v.valuation (FractionRing R)).valuationSubring ↔ 0 ≤ fieldOrder v x := by
  by_cases hx : x = 0
  · simp [hx,(v.valuation (FractionRing R)).valuationSubring.zero_mem]
  · exact fieldOrder_mem_valuationSubring_iff v x hx
end DotFaltPointwiseDescent
end

-- FaltSignedClassCoordinateParity
section
open Polynomial DotFaltSquareClasses DotFaltEtale DotFaltPointwiseDescent
open scoped NumberField nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable {f : ℚ[X]} [Fact (f ≠ 0)]
theorem signedClass_coord_parity_of_support_even
    (hm : f.Monic) (hf : Squarefree f) (u : ℚ[X]) (hu : IsCoprime u f)
    (i : Factor f) (p : IsDedekindDomain.HeightOneSpectrum (FactorIntegers i))
    (he : Even (fieldOrder p (factorFractionEquiv i (AdjoinRoot.mk i.val u)))) :
    parity (FactorIntegers i) p (arithmeticSquareclassCoord hm hf i (signedClass f u hu)) = 1 := by
  let U := (signedEval_isUnit_of_coprime f u hu).unit
  let Uᵢ := unitsFactorEquiv hm hf U i
  let x : FactorFraction i := factorFractionEquiv i (AdjoinRoot.mk i.val u)
  have hval : (Uᵢ : FactorFraction i) = (-1)^u.natDegree*x := by
    change factorFractionEquiv i (factorRingEquiv hm hf (U : AdjoinRoot f) i) = _
    rw [IsUnit.unit_spec]
    simp only [signedEval,map_mul,Pi.mul_apply,map_pow,Pi.pow_apply,map_neg,Pi.neg_apply,
      map_one,Pi.one_apply,factorRingEquiv_mk,x]
  have hsign : fieldOrder p (-1 : FactorFraction i) = 0 := by
    simpa only [map_neg,map_one] using fieldOrder_of_not_mem p (-1 : FactorIntegers i)
      (by simpa only [neg_mem_iff] using p.isPrime.one_notMem)
  have hx : x ≠ 0 := fun H => Units.ne_zero Uᵢ (by rw [hval,H,mul_zero])
  have he' : Even (fieldOrder p (Uᵢ : FactorFraction i)) := by
    rw [hval,fieldOrder_mul p _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hx,
      fieldOrder_pow p _ (neg_ne_zero.mpr one_ne_zero),hsign,mul_zero,zero_add]
    exact he
  change countParity (FactorIntegers i) p Uᵢ = 1
  change Multiplicative.ofAdd ((fieldOrder p (Uᵢ : FactorFraction i) : ℤ) : ZMod 2) = 1
  obtain ⟨n,hn⟩ := he'
  have hn0 : ((n+n : ℤ) : ZMod 2) = 0 := by
    rw [← two_mul,Int.cast_mul]
    change (2 : ZMod 2)*(n : ZMod 2)=0
    have htwo : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    rw [htwo,zero_mul]
  rw [hn,hn0]
  rfl
end
end DotFaltMumford
end

-- FaltMumfordPrincipalNormDraft
section
open Polynomial
namespace DotFaltMumford
variable {K : Type*} [Field K]
noncomputable def principalNorm (f A B : K[X]) : K[X] := A ^ 2 - f * B ^ 2
theorem principalNorm_mk (f A B : K[X]) :
    AdjoinRoot.mk f (principalNorm f A B) = (AdjoinRoot.mk f A) ^ 2 := by
  simp [principalNorm, map_sub, map_mul, map_pow, AdjoinRoot.mk_self]
private theorem principalNorm_signed_scale_both (f A B : K[X]) (hf : f.Monic)
    (ho : Odd f.natDegree) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ s : K, s ≠ 0 ∧
      (-1) ^ (principalNorm f A B).natDegree *
        (principalNorm f A B).leadingCoeff⁻¹ = s ^ 2 := by
  have hAl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hAd : (A ^ 2).natDegree = 2 * A.natDegree :=
    natDegree_pow' (pow_ne_zero _ hAl)
  have hBd : (B ^ 2).natDegree = 2 * B.natDegree :=
    natDegree_pow' (pow_ne_zero _ hBl)
  have hBl2 : (B ^ 2).leadingCoeff = B.leadingCoeff ^ 2 :=
    leadingCoeff_pow' (pow_ne_zero _ hBl)
  have hQd : (f * B ^ 2).natDegree = f.natDegree + 2 * B.natDegree := by
    rw [natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
      (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hB))), hBd]
  have hQl : (f * B ^ 2).leadingCoeff = B.leadingCoeff ^ 2 := by
    rw [leadingCoeff_mul, hf.leadingCoeff, one_mul, hBl2]
  by_cases hbig : (f * B ^ 2).natDegree < (A ^ 2).natDegree
  · have hp : Even (A ^ 2).natDegree := ⟨A.natDegree, by rw [hAd, two_mul]⟩
    refine ⟨A.leadingCoeff⁻¹, inv_ne_zero hAl, ?_⟩
    rw [principalNorm, natDegree_sub_eq_left_of_natDegree_lt hbig, hp.neg_one_pow, one_mul,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree hbig),
      leadingCoeff_pow' (pow_ne_zero _ hAl), inv_pow]
  · have hlt : (A ^ 2).natDegree < (f * B ^ 2).natDegree := by
      rw [hAd, hQd] at *
      obtain ⟨k, hk⟩ := ho
      omega
    have hp : Odd (f * B ^ 2).natDegree := by
      rw [hQd]
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + B.natDegree, by omega⟩
    refine ⟨B.leadingCoeff⁻¹, inv_ne_zero hBl, ?_⟩
    rw [principalNorm, natDegree_sub_eq_right_of_natDegree_lt hlt, hp.neg_one_pow,
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt), hQl, inv_neg,
      neg_mul_neg, one_mul, inv_pow]
theorem principalNorm_signed_scale (f A B : K[X]) (hf : f.Monic)
    (ho : Odd f.natDegree) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ s : K, s ≠ 0 ∧
      (-1) ^ (principalNorm f A B).natDegree *
        (principalNorm f A B).leadingCoeff⁻¹ = s ^ 2 := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB.resolve_left (not_not.mpr hA)
    have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
    have hn : (f * B ^ 2).natDegree = f.natDegree + 2 * B.natDegree := by
      rw [natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
        (leadingCoeff_ne_zero.mpr (pow_ne_zero _ hB))), natDegree_pow' (pow_ne_zero _ hBl)]
    have hpar : Odd (f * B ^ 2).natDegree := by
      rw [hn]
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + B.natDegree, by omega⟩
    refine ⟨B.leadingCoeff⁻¹, inv_ne_zero hBl, ?_⟩
    rw [hA, principalNorm, zero_pow (by decide : 2 ≠ 0), zero_sub, natDegree_neg,
      leadingCoeff_neg, hpar.neg_one_pow, leadingCoeff_mul, hf.leadingCoeff, one_mul,
      leadingCoeff_pow' (pow_ne_zero _ hBl), inv_neg, neg_mul_neg, one_mul, inv_pow]
  · by_cases hB : B = 0
    · have hAl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
      have hn : (A ^ 2).natDegree = 2 * A.natDegree := natDegree_pow' (pow_ne_zero _ hAl)
      have hpar : Even (A ^ 2).natDegree := ⟨A.natDegree, by rw [hn, two_mul]⟩
      refine ⟨A.leadingCoeff⁻¹, inv_ne_zero hAl, ?_⟩
      rw [hB, principalNorm, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
        hpar.neg_one_pow, one_mul, leadingCoeff_pow' (pow_ne_zero _ hAl), inv_pow]
    · exact principalNorm_signed_scale_both f A B hf ho hA hB
theorem signed_monic_principalNorm_square (f A B : K[X]) (hf : f.Monic)
    (ho : Odd f.natDegree) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ y : AdjoinRoot f,
      AdjoinRoot.mk f
        (C ((-1) ^ (principalNorm f A B).natDegree *
          (principalNorm f A B).leadingCoeff⁻¹) * principalNorm f A B) = y ^ 2 := by
  obtain ⟨s, _, hs⟩ := principalNorm_signed_scale f A B hf ho hAB
  refine ⟨AdjoinRoot.mk f (C s) * AdjoinRoot.mk f A, ?_⟩
  rw [hs, map_mul, C_pow, map_pow, principalNorm_mk, mul_pow]
end DotFaltMumford
end

-- FaltSignedClassAssociatedNorm
section
open Polynomial
namespace DotFaltMumford
noncomputable section
variable {K : Type*} [Field K]
theorem signedClass_of_associated_principal_norm
    (f A B u₁ u₂ w : K[X]) (hf : f.Monic) (ho : Odd f.natDegree)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h₁ : u₁.Monic) (h₂ : u₂.Monic) (hw : w.Monic)
    (c₁ : IsCoprime u₁ f) (c₂ : IsCoprime u₂ f) (cw : IsCoprime w f)
    (h : Associated (u₂ * principalNorm f A B) (w^2 * u₁)) :
    signedClass f u₁ c₁ = signedClass f u₂ c₂ := by
  let N := principalNorm f A B
  obtain ⟨e,he⟩ := h
  obtain ⟨k,hk,heC⟩ := Polynomial.isUnit_iff.mp e.isUnit
  change u₂ * N * (e : K[X]) = w^2 * u₁ at he
  rw [← heC] at he
  have hnorm : N.leadingCoeff*k = 1 := by
    have H := congrArg leadingCoeff he
    simpa only [leadingCoeff_mul,leadingCoeff_C,h₂.leadingCoeff,(hw.pow 2).leadingCoeff,
      h₁.leadingCoeff,one_mul] using H
  have hk' : k = N.leadingCoeff⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (show k*N.leadingCoeff = 1 by rwa [mul_comm])
  have hN : N ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  have hdeg : u₂.natDegree+N.natDegree = (w^2*u₁).natDegree := by
    have H := congrArg natDegree he
    rw [show u₂*N*C k = C k*(u₂*N) from mul_comm _ _, natDegree_C_mul (isUnit_iff_ne_zero.mp hk),
      natDegree_mul h₂.ne_zero hN] at H
    exact H
  obtain ⟨j,hj⟩ := signed_monic_principalNorm_square f A B hf ho hAB
  change AdjoinRoot.mk f (C ((-1)^N.natDegree * N.leadingCoeff⁻¹) * N) = j^2 at hj
  have hS : signedEval f u₂ * j^2 = (signedEval f w)^2 * signedEval f u₁ := by
    calc
      _ = signedEval f (w^2*u₁) := by
        rw [← hj, signedEval, show AdjoinRoot.mk f
          (C ((-1)^N.natDegree * N.leadingCoeff⁻¹) * N) =
            (-1)^N.natDegree * AdjoinRoot.mk f (C k) * AdjoinRoot.mk f N by
          rw [← hk', C_mul, C_pow, map_mul, map_mul, map_pow]
          simp]
        change _ = (-1)^(w^2*u₁).natDegree * AdjoinRoot.mk f (w^2*u₁)
        rw [← hdeg, pow_add, ← he, map_mul, map_mul]
        ring
      _ = _ := by
        have hs : signedEval f (w^2) = (signedEval f w)^2 := by
          simpa only [pow_two] using signedEval_mul f w w hw hw
        rw [signedEval_mul f _ _ (hw.pow 2) h₁, hs]
  let E := signedEval f u₂
  let T := signedEval f u₁
  let W := (signedEval_isUnit_of_coprime f w cw).unit
  have hW : (W : AdjoinRoot f) = signedEval f w :=
    (signedEval_isUnit_of_coprime f w cw).unit_spec
  have hS' : E*j^2 = (W : AdjoinRoot f)^2*T := by simpa only [E,T,hW] using hS
  apply signedClass_reduction_eq f u₁ u₂ c₁ c₂
  refine ⟨(↑W⁻¹ : AdjoinRoot f)*E*j,?_⟩
  change T*E = _
  have hWinv : (↑W⁻¹ : AdjoinRoot f)*(W : AdjoinRoot f) = 1 := Units.inv_mul W
  calc
    T*E = (((↑W⁻¹ : AdjoinRoot f)*(W : AdjoinRoot f))^2)*T*E := by rw [hWinv]; ring
    _ = (↑W⁻¹ : AdjoinRoot f)^2 * E * ((W : AdjoinRoot f)^2*T) := by ring
    _ = _ := by rw [← hS']; ring
end
end DotFaltMumford
end

-- FaltActualSignedClassInvariant
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem signedClass_of_actual_class_eq (hc : c ≠ 0) (u₁ u₂ v₁ v₂ : ℚ[X])
    (hu₁ : u₁.Monic) (hu₂ : u₂.Monic)
    (hd₁ : u₁ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₁^2) (hd₂ : u₂ ∣ (((X : ℚ[X])^(2*g+1)+C c))-v₂^2)
    (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic)
    (h₁ : IsCoprime u₁ (((X : ℚ[X])^(2*g+1)+C c))) (h₂ : IsCoprime u₂ (((X : ℚ[X])^(2*g+1)+C c)))
    (h : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₁ v₁) =
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ v₂)) :
    signedClass (((X : ℚ[X])^(2*g+1)+C c)) u₁ h₁ = signedClass (((X : ℚ[X])^(2*g+1)+C c)) u₂ h₂ := by
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let e := quadraticAffineIntegralEquiv g c hc
  let J₁ := primitiveAffineIdeal g c u₁ v₁
  let J₂ := primitiveAffineIdeal g c u₂ v₂
  let J' := primitiveAffineIdeal g c u₂ (-v₂)
  have hi : i u₂ ≠ 0 := by
    intro H
    have hh : e (⟨u₂,0⟩ : CurveReducedPairs g c) = i u₂ := by
      simpa only [map_zero,zero_mul,add_zero] using quadraticAffineIntegralEquiv_pair g c hc u₂ 0
    have hz : e (⟨u₂,0⟩ : CurveReducedPairs g c) = e 0 := hh.trans (H.trans (map_zero e).symm)
    exact hu₂.ne_zero (congrArg QuadraticAlgebra.re (e.injective hz))
  have hQ := hd₂
  obtain ⟨q,hq⟩ := hQ
  have ho : J₂*J'=Ideal.span {i u₂} := primitiveAffineIdeal_opposite_mul g c u₂ v₂ q hf hq
  have hInv : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ v₂) =
      (ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u₂ (-v₂)))⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨i u₂,hi,ho⟩
  obtain ⟨z,hz,hzI⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (h.trans hInv)
  have hmul : J₁*J'=Ideal.span {z} := hzI
  have hpair : Ideal.span {i u₂}*J₁=Ideal.span {z}*J₂ := by
    rw [← ho,← hmul]
    ac_rfl
  let p := e.symm z
  have hp : e p = z := e.apply_symm_apply z
  have hd := actual_scaled_primitive_norm_dvd_dvd g c hc u₁ u₂ v₁ v₂ u₂
    hd₁ hd₂ p (by rw [hp]; exact hpair)
  have hAB : p.re ≠ 0 ∨ p.im ≠ 0 := by
    by_contra! hh
    have hp0 : p = 0 := QuadraticAlgebra.ext_iff.mpr hh
    exact hz (hp.symm.trans ((congrArg e hp0).trans (map_zero e)))
  have hn : Algebra.norm ℚ[X] p = principalNorm (((X : ℚ[X])^(2*g+1)+C c)) p.re p.im :=
    DotFaltAffineNormGap.norm_eq_explicit (((X : ℚ[X])^(2*g+1)+C c)) p
  rw [hn,mul_comm (principalNorm (((X : ℚ[X])^(2*g+1)+C c)) p.re p.im) u₂] at hd
  apply signedClass_of_associated_principal_norm (((X : ℚ[X])^(2*g+1)+C c)) p.re p.im u₁ u₂ u₂
    hfm (by rw [natDegree_X_pow_add_C]; exact Fact.out) hAB hu₁ hu₂ hu₂ h₁ h₂ h₂
  exact associated_of_dvd_dvd hd.2 hd.1
end
end DotFaltMumford
end

-- FaltAffineMumfordMovingDraft
section
open Polynomial
open scoped nonZeroDivisors Classical
namespace DotFaltMumford
theorem coprime_of_primitive_frame_coordinates
    {R : Type*} [CommRing R] (w u v r s b x y : R)
    (hre : w*(r*u+s*v)+b*x=1) (him : w*s+b*y=0) :
    IsCoprime u b := by
  refine ⟨w*r,x-v*y,?_⟩
  linear_combination hre - v*him
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance affineMovingDedekind : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem classGroup_has_primitive_affine_coprime
    (hc : c ≠ 0) (γ : ClassGroup (CurveAffineIntegers g c))
    (b : ℚ[X]) (hb : b ≠ 0) :
    ∃ u v : ℚ[X], u ≠ 0 ∧ u ∣ ((X^(2*g+1)+C c)-v^2) ∧ IsCoprime u b ∧
      ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) = γ := by
  let e := quadraticAffineIntegralEquiv g c hc
  let i := algebraMap ℚ[X] (CurveAffineIntegers g c)
  let y := DotFaltAffineIntegral.yA (2*g+1) c
  have he (a q : ℚ[X]) : e ⟨a,q⟩ = i a+i q*y :=
    quadraticAffineIntegralEquiv_pair g c hc a q
  have he0 (a : ℚ[X]) : e ⟨a,0⟩ = i a := by
    simpa only [map_zero,zero_mul,add_zero] using he a 0
  have hi : Function.Injective i := by
    intro a q h
    have h' : (⟨a,0⟩ : CurveReducedPairs g c) = ⟨q,0⟩ := e.injective (by
      rw [he0,he0]
      exact h)
    exact congrArg QuadraticAlgebra.re h'
  have hb0 : i b ≠ 0 := fun h => hb (hi (h.trans (map_zero i).symm))
  let B : Ideal (CurveAffineIntegers g c) := Ideal.span {i b}
  have hB : B ≠ ⊥ := by
    intro hz
    have hmem : i b ∈ B := Ideal.mem_span_singleton_self _
    rw [hz] at hmem
    exact hb0 (Ideal.mem_bot.mp hmem)
  obtain ⟨I,hIclass,hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime γ hB
  have hI0 : (I : Ideal (CurveAffineIntegers g c)) ≠ ⊥ :=
    mem_nonZeroDivisors_iff_ne_zero.mp I.property
  obtain ⟨w,u,v,hw,hu,hdiv,hframe⟩ := affine_integral_ideal_primitive_frame g c hc I hI0
  have hcoord (z : CurveAffineIntegers g c) : ∃ a q : ℚ[X], z=i a+i q*y := by
    obtain ⟨t,ht⟩ := e.surjective z
    exact ⟨t.re,t.im,ht.symm.trans (he t.re t.im)⟩
  have hIeq : (I : Ideal (CurveAffineIntegers g c)) =
      Ideal.span {i w} * primitiveAffineIdeal g c u v :=
    frame_factor_ideal i y I hcoord w u v hframe
  have hw0 : i w ≠ 0 := fun h => hw (hi (h.trans (map_zero i).symm))
  have hclass : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) = ClassGroup.mk0 I := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨i w,1,hw0,one_ne_zero,?_⟩
    change Ideal.span {i w} * primitiveAffineIdeal g c u v = Ideal.span {1} * (I : Ideal (CurveAffineIntegers g c))
    simpa only [Ideal.span_singleton_one, ← Ideal.one_eq_top,one_mul] using hIeq.symm
  obtain ⟨a,ha,z,hz,haz⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp (show z ∈ Ideal.span {i b} from hz)
  let a' := e.symm a
  let k' := e.symm k
  have haa : a=i a'.re+i a'.im*y := (e.apply_symm_apply a).symm.trans (he a'.re a'.im)
  have hA : i a'.re+i a'.im*y ∈ (I : Ideal (CurveAffineIntegers g c)) := haa ▸ ha
  obtain ⟨r,s,har,hai⟩ := (hframe a'.re a'.im).mp hA
  have hp : a'+(⟨b,0⟩ : CurveReducedPairs g c)*k'=1 := by
    apply e.injective
    rw [map_add,map_mul,map_one,he0]
    change e (e.symm a)+i b*e (e.symm k)=1
    rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,← hk]
    exact haz
  have hre := congrArg QuadraticAlgebra.re hp
  have him := congrArg QuadraticAlgebra.im hp
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_one,
    zero_mul,mul_zero,add_zero,har] at hre
  simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.im_one,
    zero_mul,mul_zero,add_zero,zero_add,hai] at him
  exact ⟨u,v,hu,hdiv,coprime_of_primitive_frame_coordinates w u v r s b k'.re k'.im hre him,
    hclass.trans hIclass⟩
end
end DotFaltMumford
end

-- FaltActualSignedClassHom
section
open Polynomial
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
structure MonicMovingRepresentative (hc : c ≠ 0) (C₀ : ClassGroup (CurveAffineIntegers g c))
    (b : ℚ[X]) where
  u : ℚ[X]
  v : ℚ[X]
  monic : u.Monic
  div : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2
  cop : IsCoprime u b
  class_eq : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) = C₀
theorem nonempty_monicMovingRepresentative (hc : c ≠ 0) (C₀ : ClassGroup (CurveAffineIntegers g c))
    (b : ℚ[X]) (hb : b ≠ 0) : Nonempty (MonicMovingRepresentative g c hc C₀ b) := by
  obtain ⟨u,v,hu,hdiv,hcop,hcl⟩ := classGroup_has_primitive_affine_coprime g c hc C₀ b hb
  have hd : normalize u ∣ u := normalize_dvd_iff.mpr dvd_rfl
  exact ⟨⟨normalize u,v,Polynomial.monic_normalize hu,hd.trans hdiv,
    hcop.of_isCoprime_of_dvd_left hd,(primitiveAffineClass_normalize g c hc u v).trans hcl⟩⟩
def monicMovingRepresentative (hc : c ≠ 0) (C₀ : ClassGroup (CurveAffineIntegers g c))
    (b : ℚ[X]) (hb : b ≠ 0) : MonicMovingRepresentative g c hc C₀ b :=
  Classical.choice (nonempty_monicMovingRepresentative g c hc C₀ b hb)
def actualSignedClass (hc : c ≠ 0) (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) (C₀ : ClassGroup (CurveAffineIntegers g c)) :
    UnitSquareClass (((X : ℚ[X])^(2*g+1)+C c)) :=
  let R := monicMovingRepresentative g c hc C₀ (((X : ℚ[X])^(2*g+1)+C c)) hfm.ne_zero
  signedClass (((X : ℚ[X])^(2*g+1)+C c)) R.u R.cop
theorem actualSignedClass_eq_of_representative (hc : c ≠ 0) (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c)))
    (C₀ : ClassGroup (CurveAffineIntegers g c)) (u v : ℚ[X])
    (hu : u.Monic) (hd : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hcop : IsCoprime u (((X : ℚ[X])^(2*g+1)+C c)))
    (he : ClassGroup.mk0 (primitiveAffineIdealUnit g c hc u v) = C₀) :
    actualSignedClass g c hc hfm C₀ = signedClass (((X : ℚ[X])^(2*g+1)+C c)) u hcop := by
  let R := monicMovingRepresentative g c hc C₀ (((X : ℚ[X])^(2*g+1)+C c)) hfm.ne_zero
  exact signedClass_of_actual_class_eq g c hc R.u u R.v v R.monic hu R.div hd hf hfm R.cop hcop
    (R.class_eq.trans he.symm)
def actualSignedClassHom (hc : c ≠ 0) (hfm : ((((X : ℚ[X])^(2*g+1)+C c))).Monic) (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) :
    ClassGroup (CurveAffineIntegers g c) →* UnitSquareClass (((X : ℚ[X])^(2*g+1)+C c)) :=
  MonoidHom.mk' (actualSignedClass g c hc hfm) (by
    intro C₁ C₂
    let R₂ := monicMovingRepresentative g c hc C₂ (((X : ℚ[X])^(2*g+1)+C c)) hfm.ne_zero
    let R₁ := monicMovingRepresentative g c hc C₁ (R₂.u*(((X : ℚ[X])^(2*g+1)+C c))) (mul_ne_zero R₂.monic.ne_zero hfm.ne_zero)
    have ha : IsCoprime R₁.u R₂.u :=
      R₁.cop.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
    have hb : IsCoprime R₁.u (((X : ℚ[X])^(2*g+1)+C c)) :=
      R₁.cop.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
    have h₁ : Congruence (((X : ℚ[X])^(2*g+1)+C c)) R₁.u R₁.v := by
      change R₁.u ∣ R₁.v^2-(((X : ℚ[X])^(2*g+1)+C c))
      simpa only [neg_sub] using dvd_neg.mpr R₁.div
    have h₂ : Congruence (((X : ℚ[X])^(2*g+1)+C c)) R₂.u R₂.v := by
      change R₂.u ∣ R₂.v^2-(((X : ℚ[X])^(2*g+1)+C c))
      simpa only [neg_sub] using dvd_neg.mpr R₂.div
    obtain ⟨v,hv,hcl⟩ := primitiveAffineClass_coprime_compose g c hc R₁.u R₂.u R₁.v R₂.v ha h₁ h₂
    have hcv : (R₁.u*R₂.u) ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2 := by
      change (R₁.u*R₂.u) ∣ v^2-(((X : ℚ[X])^(2*g+1)+C c)) at hv
      simpa only [neg_sub] using dvd_neg.mpr hv
    have hcl' := hcl.trans (congrArg₂ (·*·) R₁.class_eq R₂.class_eq)
    have hp := hb.mul_left R₂.cop
    rw [actualSignedClass_eq_of_representative g c hc hfm hf _ _ v (R₁.monic.mul R₂.monic) hcv hp hcl',
      actualSignedClass_eq_of_representative g c hc hfm hf _ _ R₁.v R₁.monic R₁.div hb R₁.class_eq,
      actualSignedClass_eq_of_representative g c hc hfm hf _ _ R₂.v R₂.monic R₂.div R₂.cop R₂.class_eq]
    exact signedClass_compose (((X : ℚ[X])^(2*g+1)+C c)) R₁.u R₂.u R₁.monic R₂.monic hb R₂.cop hp)
end
end DotFaltMumford
end

-- FaltActualClassFactorExpansion
section
open Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
def actualSupportClass (hc : c ≠ 0) (v p : ℚ[X]) :
    ClassGroup (CurveAffineIntegers g c) :=
  ClassGroup.mk0 (primitiveAffineIdealUnit g c hc p v)
theorem actualSupportClass_one (hc : c ≠ 0) (v : ℚ[X]) :
    actualSupportClass g c hc v 1 = 1 := by
  have he : primitiveAffineIdeal g c 1 v = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hm : algebraMap ℚ[X] (CurveAffineIntegers g c) 1 ∈ primitiveAffineIdeal g c 1 v := by
      apply Ideal.subset_span
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    simpa only [map_one] using hm
  change ClassGroup.mk0 (primitiveAffineIdealUnit g c hc 1 v) = 1
  apply (ClassGroup.mk0_eq_one_iff (primitiveAffineIdealUnit g c hc 1 v).property).mpr
  change (primitiveAffineIdeal g c 1 v).IsPrincipal
  rw [he]
  infer_instance
theorem actualSupportClass_mul (hc : c ≠ 0) (v p q : ℚ[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (h : p*q ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hcop : IsCoprime (p*q) (((X : ℚ[X])^(2*g+1)+C c))) :
    actualSupportClass g c hc v (p*q) =
      actualSupportClass g c hc v p * actualSupportClass g c hc v q :=
  (primitiveAffineClass_same_mul g c hc p q v hp hq h hcop).symm
theorem actualSupportClass_multiset (hc : c ≠ 0) (v : ℚ[X]) (s : Multiset ℚ[X])
    (hs : s.prod ≠ 0) (h : s.prod ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hcop : IsCoprime s.prod (((X : ℚ[X])^(2*g+1)+C c))) :
    actualSupportClass g c hc v s.prod = (s.map (actualSupportClass g c hc v)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero]
    exact actualSupportClass_one g c hc v
  | cons p S ih =>
    rw [Multiset.prod_cons] at hs h hcop
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons]
    have hp : p ≠ 0 := fun hp => hs (by rw [hp,zero_mul])
    have hS : S.prod ≠ 0 := fun H => hs (by rw [H,mul_zero])
    rw [actualSupportClass_mul g c hc v p S.prod hp hS h hcop,
      ih hS (dvd_trans (dvd_mul_left _ _) h) hcop.of_mul_left_right]
theorem actualSupportClass_normalizedFactors (hc : c ≠ 0) (u v : ℚ[X])
    (hu : u.Monic) (hdiv : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hcU : IsCoprime u (((X : ℚ[X])^(2*g+1)+C c))) :
    actualSupportClass g c hc v u =
      ((normalizedFactors u).map (actualSupportClass g c hc v)).prod := by
  have hP : (normalizedFactors u).prod = u := by
    exact (prod_normalizedFactors_eq hu.ne_zero).trans hu.normalize_eq_self
  have hm := actualSupportClass_multiset g c hc v (normalizedFactors u)
    (by rw [hP]; exact hu.ne_zero) (by rw [hP]; exact hdiv) (by rw [hP]; exact hcU)
  rwa [hP] at hm
end
end DotFaltMumford
end

-- FaltMumfordFactorParity
section
namespace DotFaltMumfordFactorParity
open UniqueFactorizationMonoid
theorem count_mod_two_of_associated_square
    {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R]
    {w U v u t : R} (hw : w ≠ 0) (hU : U ≠ 0) (hv : IsUnit v)
    (hu : u ≠ 0) (ht : t ≠ 0)
    (h : Associated (w^2*U) (v*u*t^2)) (p : R) :
    (normalizedFactors U).count p % 2 = (normalizedFactors u).count p % 2 := by
  letI : Nontrivial R := nontrivial_of_ne w 0 hw
  have H := h.normalizedFactors_eq
  rw [normalizedFactors_mul (pow_ne_zero _ hw) hU,
    normalizedFactors_mul (mul_ne_zero hv.ne_zero hu) (pow_ne_zero _ ht),
    normalizedFactors_mul hv.ne_zero hu,normalizedFactors_of_isUnit hv,
    zero_add,normalizedFactors_pow,normalizedFactors_pow,two_nsmul,two_nsmul] at H
  have hc := congrArg (fun s : Multiset R => s.count p) H
  simp only [Multiset.count_add] at hc
  omega
noncomputable def parityFactors {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R] (u : R) : Multiset R := (normalizedFactors u).dedup.filter (fun p => (normalizedFactors u).count p % 2 = 1)
theorem mem_parityFactors {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R] (u p : R) :
    p ∈ parityFactors u ↔ (normalizedFactors u).count p % 2 = 1 := by
  unfold parityFactors
  rw [Multiset.mem_filter,Multiset.mem_dedup]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    apply Multiset.count_ne_zero.mp
    omega
theorem parityFactors_eq_of_associated_square
    {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R]
    {w U v u t : R} (hw : w ≠ 0) (hU : U ≠ 0) (hv : IsUnit v)
    (hu : u ≠ 0) (ht : t ≠ 0) (h : Associated (w^2*U) (v*u*t^2)) :
    parityFactors U = parityFactors u := by
  have hn (a : R) : (parityFactors a).Nodup := by
    unfold parityFactors
    exact (Multiset.nodup_dedup _).filter _
  apply (Multiset.Nodup.ext (hn U) (hn u)).mpr
  intro p
  rw [mem_parityFactors,mem_parityFactors,count_mod_two_of_associated_square hw hU hv hu ht h]
theorem polynomial_parityFactors_eq
    {K : Type*} [Field K] [DecidableEq K] {w U u t : Polynomial K} {e : K}
    (hw : w ≠ 0) (hU : U ≠ 0) (he : e ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0)
    (h : Associated (w^2*U) (Polynomial.C e*u*t^2)) :
    parityFactors U = parityFactors u :=
  parityFactors_eq_of_associated_square hw hU
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr he)) hu ht h
end DotFaltMumfordFactorParity
end

-- FaltMumfordParityProduct
section
namespace DotFaltMumfordFactorParity
theorem prod_map_eq_prod_map_odd
    {α M : Type*} [DecidableEq α] [CommMonoid M]
    (s : Multiset α) (f : α → M) (h₂ : ∀ a, f a ^ 2 = 1) :
    (s.map f).prod = ((s.dedup.filter (fun a => s.count a % 2 = 1)).map f).prod := by
  let d := s.dedup.filter (fun a => s.count a % 2 = 1)
  change (s.map f).prod = (d.map f).prod
  have hm (a : α) : a ∈ d ↔ a ∈ s ∧ s.count a % 2 = 1 := by
    simp only [d,Multiset.mem_filter,Multiset.mem_dedup]
  have hs : d.toFinset ⊆ s.toFinset := by
    intro a ha
    exact Multiset.mem_toFinset.mpr ((hm a).mp (Multiset.mem_toFinset.mp ha)).1
  have hp (a : α) : f a ^ s.count a = f a ^ (s.count a % 2) := pow_eq_pow_mod _ (h₂ a)
  have hcount (a : α) (ha : a ∈ d.toFinset) : d.count a = 1 := by
    have ht := (hm a).mp (Multiset.mem_toFinset.mp ha)
    dsimp only [d]
    rw [Multiset.count_filter_of_pos (p := fun x => s.count x % 2 = 1) (a := a) ht.2,Multiset.count_dedup,if_pos ht.1]
  rw [Finset.prod_multiset_map_count s f,Finset.prod_multiset_map_count d f]
  calc
    _ = ∏ a ∈ d.toFinset, f a ^ s.count a := by
      symm
      apply Finset.prod_subset hs
      intro a ha hn
      have H : s.count a % 2 ≠ 1 := by
        intro h
        exact hn (Multiset.mem_toFinset.mpr ((hm a).mpr ⟨Multiset.mem_toFinset.mp ha,h⟩))
      rw [hp a,show s.count a % 2 = 0 by omega,pow_zero]
    _ = ∏ a ∈ d.toFinset, f a ^ d.count a := by
      apply Finset.prod_congr rfl
      intro a ha
      rw [hp a,hcount a ha,((hm a).mp (Multiset.mem_toFinset.mp ha)).2]
theorem normalized_factor_product_eq_parity
    {R M : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R] [CommMonoid M]
    (u : R) (f : R → M) (h₂ : ∀ a, f a ^ 2 = 1) :
    ((UniqueFactorizationMonoid.normalizedFactors u).map f).prod = ((parityFactors u).map f).prod :=
  prod_map_eq_prod_map_odd _ f h₂
end DotFaltMumfordFactorParity
end

-- FaltMumfordClassCommonSupportDraft
section
open scoped BigOperators
open DotFaltSquareClasses
namespace DotFaltMumford
theorem class_eq_one_pow_two {G : Type*} [CommGroup G] (a : G) :
    ((a^2 : G) : SqQuot G) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
theorem squareclass_eq_inv {G : Type*} [CommGroup G] (a : G) :
    ((a⁻¹ : G) : SqQuot G) = (a : SqQuot G) := by
  rw [QuotientGroup.mk_inv]
  apply inv_eq_of_mul_eq_one_right
  have h := class_eq_one_pow_two a
  simpa only [pow_two, QuotientGroup.mk_mul] using h
theorem squareclass_prod_eq_of_inv_choice {ι G : Type*} [CommGroup G]
    (s : Finset ι) (A B : ι → G) (h : ∀ i ∈ s, A i = B i ∨ A i = (B i)⁻¹) :
    ((∏ i ∈ s, A i : G) : SqQuot G) = ((∏ i ∈ s, B i : G) : SqQuot G) := by
  let q := QuotientGroup.mk' (powMonoidHom (α := G) 2).range
  change q (∏ i ∈ s,A i) = q (∏ i ∈ s,B i)
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rcases h i hi with h₁|h₂
  · rw [h₁]
  · rw [h₂]
    exact squareclass_eq_inv _
end DotFaltMumford
end

-- FaltActualClassParityKernel
section
open Polynomial UniqueFactorizationMonoid DotFaltSquareClasses DotFaltMumfordFactorParity
open scoped nonZeroDivisors
namespace DotFaltMumford
noncomputable section
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ)
local instance : IsDedekindDomain (CurveAffineIntegers g c) :=
  DotFaltGenusSpanning.model_affine_dedekind (2*g+1) c
theorem actualSupportClass_eq_mod_squares_of_factorParity (hc : c ≠ 0)
    (u U v V : ℚ[X]) (hu : u.Monic) (hU : U.Monic)
    (hv : u ∣ (((X : ℚ[X])^(2*g+1)+C c))-v^2) (hV : U ∣ (((X : ℚ[X])^(2*g+1)+C c))-V^2)
    (huF : IsCoprime u (((X : ℚ[X])^(2*g+1)+C c))) (hUF : IsCoprime U (((X : ℚ[X])^(2*g+1)+C c)))
    (hf : Squarefree (((X : ℚ[X])^(2*g+1)+C c))) (hpar : parityFactors u = parityFactors U) :
    ((actualSupportClass g c hc v u) : SqQuot (ClassGroup (CurveAffineIntegers g c))) =
      ((actualSupportClass g c hc V U) : SqQuot (ClassGroup (CurveAffineIntegers g c))) := by
  let G := ClassGroup (CurveAffineIntegers g c)
  let q : G →* SqQuot G := QuotientGroup.mk' _
  let A : ℚ[X] → G := actualSupportClass g c hc v
  let B : ℚ[X] → G := actualSupportClass g c hc V
  have h₂ (z : G) : q z ^ 2 = 1 := by rw [← map_pow]; exact class_eq_one_pow_two z
  have hA : q (A u) = (((parityFactors u).map (q ∘ A)).prod) := by
    rw [show A u = ((normalizedFactors u).map A).prod from
      actualSupportClass_normalizedFactors g c hc u v hu hv huF, map_multiset_prod, Multiset.map_map]
    exact normalized_factor_product_eq_parity u (q ∘ A) (fun p => h₂ (A p))
  have hB : q (B U) = (((parityFactors U).map (q ∘ B)).prod) := by
    rw [show B U = ((normalizedFactors U).map B).prod from
      actualSupportClass_normalizedFactors g c hc U V hU hV hUF, map_multiset_prod, Multiset.map_map]
    exact normalized_factor_product_eq_parity U (q ∘ B) (fun p => h₂ (B p))
  change q (A u) = q (B U)
  rw [hA,hB]
  apply congrArg Multiset.prod
  apply Multiset.map_congr hpar
  intro p hp
  have hpu : p ∈ parityFactors u := hpar.symm ▸ hp
  have hp₁ : p ∈ normalizedFactors u := Multiset.mem_dedup.mp (Multiset.mem_filter.mp
    (show p ∈ (normalizedFactors u).dedup.filter (fun x => (normalizedFactors u).count x % 2 = 1) from hpu)).1
  have hp₂ : p ∈ normalizedFactors U := Multiset.mem_dedup.mp (Multiset.mem_filter.mp
    (show p ∈ (normalizedFactors U).dedup.filter (fun x => (normalizedFactors U).count x % 2 = 1) from hp)).1
  have hx := primitiveAffineClass_common_prime_sign g c hc p u U v V
    (prime_of_normalized_factor p hp₁) (dvd_of_mem_normalizedFactors hp₁)
    (dvd_of_mem_normalizedFactors hp₂) hv hV hf
  change A p = B p ∨ A p = (B p)⁻¹ at hx
  change q (A p) = q (B p)
  rcases hx with hh|hh
  · exact congrArg q hh
  · rw [hh]
    exact squareclass_eq_inv (B p)
end
end DotFaltMumford
end

-- FaltMumfordParityCoprime
section
namespace DotFaltMumfordFactorParity
open UniqueFactorizationMonoid Polynomial
theorem coprime_of_parity_and_square_mod
    {K : Type*} [Field K] [DecidableEq K] {f U V u : Polynomial K}
    (hf : Squarefree f) (hU : U ≠ 0) (hmod : U ∣ f-V^2)
    (huf : IsCoprime u f) (hparity : parityFactors U = parityFactors u) :
    IsCoprime U f := by
  apply isRelPrime_iff_isCoprime.mp
  intro d hdU hdf
  by_contra hdu
  obtain ⟨p,hpd⟩ := exists_mem_normalizedFactors (ne_zero_of_dvd_ne_zero hU hdU) hdu
  have hp := irreducible_of_normalized_factor p hpd
  have hnp := normalize_normalized_factor p hpd
  have hdp := dvd_of_mem_normalizedFactors hpd
  have hpU := hdp.trans hdU
  have hpf := hdp.trans hdf
  have hpV2 : p ∣ V^2 := by
    convert dvd_sub hpf (hpU.trans hmod) using 1 <;> ring
  have hpV : p ∣ V := (irreducible_iff_prime.mp hp).dvd_of_dvd_pow hpV2
  have hp2 : ¬p^2 ∣ U := by
    intro H
    have Hsum := dvd_add (H.trans hmod) (pow_dvd_pow_of_dvd hpV 2)
    have Hf : p^2 ∣ f := by convert Hsum using 1 <;> ring
    exact hp.not_isUnit (hf p (by simpa only [pow_two] using Hf))
  have hcount_ge : 0 < (normalizedFactors U).count p :=
    Multiset.count_pos.mpr ((mem_normalizedFactors_iff' hU).mpr ⟨hp,hnp,hpU⟩)
  have hcount_lt : (normalizedFactors U).count p < 2 := by
    by_contra! H
    apply hp2
    refine (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hp.ne_zero) hU).mpr ?_
    rw [hp.normalizedFactors_pow,hnp,Multiset.le_iff_count]
    intro q
    by_cases hq : p=q
    · subst q
      simpa only [Multiset.count_replicate_self] using H
    · rw [Multiset.count_replicate,if_neg hq]
      exact Nat.zero_le _
  have hpUp : p ∈ parityFactors U :=
    (mem_parityFactors U p).mpr (by omega)
  rw [hparity] at hpUp
  have hpu : p ∣ u := by
    by_cases hu : u = 0
    · rw [hu]
      exact dvd_zero _
    · have hc := (mem_parityFactors u p).mp hpUp
      have hm : p ∈ normalizedFactors u := Multiset.count_ne_zero.mp (by omega)
      exact dvd_of_mem_normalizedFactors hm
  exact hp.not_isUnit (huf.isUnit_of_dvd' hpu hpf)
theorem coprime_of_associated_square_and_mod
    {K : Type*} [Field K] [DecidableEq K] {f U V u w t : Polynomial K} {e : K}
    (hf : Squarefree f) (hU : U ≠ 0) (hmod : U ∣ f-V^2)
    (huf : IsCoprime u f) (hw : w ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (h : Associated (w^2*U) (C e*u*t^2)) :
    IsCoprime U f :=
  coprime_of_parity_and_square_mod hf hU hmod huf (polynomial_parityFactors_eq hw hU he hu ht h)
end DotFaltMumfordFactorParity
end

-- FaltPolynomialLegendreTuple
section
open Polynomial
noncomputable section
namespace DotFaltPolynomialLegendre
variable {K : Type*} [Field K]
abbrev Triple (R S T : ℕ) (K : Type*) [Field K] :=
  degreeLT K R × (degreeLT K S × degreeLT K T)
def congruenceMap (R S T : ℕ) (u f v w : K[X]) :
    Triple R S T K →ₗ[K] (AdjoinRoot u × AdjoinRoot f) :=
  let r := (degreeLT K R).subtype.comp
    (LinearMap.fst K (degreeLT K R) (degreeLT K S × degreeLT K T))
  let s := (degreeLT K S).subtype.comp
    ((LinearMap.fst K (degreeLT K S) (degreeLT K T)).comp
      (LinearMap.snd K (degreeLT K R) (degreeLT K S × degreeLT K T)))
  let t := (degreeLT K T).subtype.comp
    ((LinearMap.snd K (degreeLT K S) (degreeLT K T)).comp
      (LinearMap.snd K (degreeLT K R) (degreeLT K S × degreeLT K T)))
  ((AdjoinRoot.mkₐ u).toLinearMap.comp (r - (LinearMap.mulLeft K v).comp s)).prod
    ((AdjoinRoot.mkₐ f).toLinearMap.comp (r - (LinearMap.mulLeft K w).comp t))
theorem finrank_degreeLT (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [Module.finrank_eq_card_basis (degreeLT.basis K n), Fintype.card_fin]
theorem exists_tuple_of_size (R S T : ℕ) (u f v w : K[X])
    (hu : u.Monic) (hf : f.Monic)
    (hsize : u.natDegree+f.natDegree < R+(S+T)) :
    ∃ r s t : K[X], r.degree < (R : WithBot ℕ) ∧ s.degree < (S : WithBot ℕ) ∧
      t.degree < (T : WithBot ℕ) ∧ ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧
      u ∣ r-v*s ∧ f ∣ r-w*t := by
  letI : FiniteDimensional K (AdjoinRoot u) := (AdjoinRoot.powerBasis hu.ne_zero).finite
  letI : FiniteDimensional K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  let L := congruenceMap R S T u f v w
  have hr : Module.finrank K (Triple R S T K) = R+(S+T) := by
    unfold Triple
    rw [Module.finrank_prod, Module.finrank_prod, finrank_degreeLT, finrank_degreeLT,
      finrank_degreeLT]
  have hc : Module.finrank K (AdjoinRoot u × AdjoinRoot f) = u.natDegree+f.natDegree := by
    rw [Module.finrank_prod, (AdjoinRoot.powerBasis hu.ne_zero).finrank, (AdjoinRoot.powerBasis hf.ne_zero).finrank]
    rfl
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rwa [hc,hr])
  obtain ⟨z,hz,hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rcases z with ⟨r,s,t⟩
  have hzero := LinearMap.mem_ker.mp hz
  change (AdjoinRoot.mk u ((r : K[X])-v*(s : K[X])),
    AdjoinRoot.mk f ((r : K[X])-w*(t : K[X]))) = (0,0) at hzero
  refine ⟨r,s,t,Polynomial.mem_degreeLT.mp r.property,Polynomial.mem_degreeLT.mp s.property,
    Polynomial.mem_degreeLT.mp t.property, ?_, AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hzero),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hzero)⟩
  rintro ⟨hr₀,hs₀,ht₀⟩
  exact hz₀ (Prod.ext (Subtype.ext hr₀) (Prod.ext (Subtype.ext hs₀) (Subtype.ext ht₀)))
theorem exists_legendre_tuple (u f v w : K[X]) (hu : u.Monic) (hf : f.Monic)
    (ho : Odd f.natDegree) :
    let d := f.natDegree
    let m := u.natDegree
    ∃ r s t : K[X],
      r.degree < (((d+m+1)/2 : ℕ) : WithBot ℕ) ∧
      s.degree < (((m+1)/2 : ℕ) : WithBot ℕ) ∧
      t.degree < (((d+1)/2 : ℕ) : WithBot ℕ) ∧
      ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧ u ∣ r-v*s ∧ f ∣ r-w*t := by
  dsimp only
  apply exists_tuple_of_size _ _ _ u f v w hu hf
  obtain ⟨k,hk⟩ := ho
  omega
end DotFaltPolynomialLegendre
end
end
