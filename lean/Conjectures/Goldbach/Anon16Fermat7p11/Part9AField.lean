import Conjectures.Goldbach.Anon16Fermat7p11.Part5Upper

/- The same descent map as for C, with leading coefficient -4 times uD.
The relative unit count uses the common computation in Part7Arithmetic. -/
noncomputable section
namespace F711.D4
open Polynomial NumberField IsDedekindDomain
open Descent (uD invD d4_irreducible adjust delta sc)

theorem unit_ne : uD ≠ 0 :=
  left_ne_zero_of_mul (invD ▸ one_ne_zero : uD * (t^2-4*t-2) ≠ 0)

theorem coeff_ne : 4*uD ≠ 0 := mul_ne_zero (by norm_num) unit_ne

theorem monomial_degree : (C (4*uD)*X^11).natDegree = 11 := by
  rw [natDegree_C_mul coeff_ne, natDegree_X_pow]

theorem degree : d4.natDegree = 11 := by
  change (1-C (4*uD)*X^11).natDegree = _
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [monomial_degree]; simp),monomial_degree]

theorem leading : d4.leadingCoeff = -(4*uD) := by
  change (1-C (4*uD)*X^11).leadingCoeff = _
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by rw [monomial_degree]; simp)),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]

theorem odd : Odd d4.natDegree := by rw [degree]; decide

abbrev L := AdjoinRoot d4
instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
instance : NumberField L := NumberField.of_module_finite K L

theorem relative_degree : Module.finrank K L = 11 :=
  (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim d4_irreducible.ne_zero).trans degree)

theorem absolute_degree : Module.finrank ℚ L = 33 := by
  rw [← Module.finrank_mul_finrank ℚ K L, F711.degree, relative_degree]

theorem rank_difference : NumberField.Units.rank L = NumberField.Units.rank K + 15 := by
  have hr : InfinitePlace.nrRealPlaces L = InfinitePlace.nrRealPlaces K :=
    D0.real_places (a := -(4*uD)) (b := -1) (neg_ne_zero.mpr coeff_ne)
      (by simp [d4,uD,sub_eq_add_neg,add_comm])
  have hl := InfinitePlace.card_add_two_mul_card_eq_rank L
  have hk := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [absolute_degree] at hl
  rw [F711.degree] at hk
  simp only [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem relative_unit_classes : Nat.card (D0.unitNorm K L).ker = 32768 :=
  D0.relative_card K L relative_degree (by rw [F711.degree]; decide)
    (by rw [absolute_degree]; decide) rank_difference

theorem global_bound : Nat.card (D0.Global K L) ≤ Nat.card (D0.ClTwo L) * 32768 := by
  let : Finite (D0.unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := D0.global_embedding K L
  have h := Nat.card_le_card_of_injective e e.injective
  rwa [Nat.card_prod,relative_unit_classes] at h

theorem global_finite : Finite (D0.Global K L) := by
  let : Finite (D0.unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := D0.global_embedding K L
  exact Finite.of_injective e e.injective

abbrev δ : Jac d4 →+ Descent.SC L := delta odd

theorem kernel (P : Jac d4) : δ P = 0 ↔ ∃ Q, P = 2 • Q :=
  Descent.delta_kernel degree odd P

def candidate (A : K[X]) : L := AdjoinRoot.mk d4 (adjust d4 A)

theorem candidate_ne {A : K[X]} (ha : A.Monic) (hc : IsCoprime d4 A) :
    candidate A ≠ 0 := by
  have h := Descent.residue_ne (p := d4) ha.ne_zero
  rwa [Descent.strip_id (d4_irreducible.coprime_iff_not_dvd.mp hc)] at h

theorem candidate_norm {A V : K[X]} (ha : A.Monic) (hv : A ∣ d4 - V^2) :
    IsSquare (Algebra.norm K (candidate A)) := Descent.adjust_norm degree ha hv

theorem candidate_image (P : Jac d4) :
    ∃ A V : K[X], A.Monic ∧ IsCoprime d4 A ∧ A ∣ d4 - V^2 ∧ δ P = sc (candidate A) := by
  obtain ⟨A,V,ha,hc,hv,he⟩ := D0.represent_pair d4_irreducible degree P
  refine ⟨A,V,ha,hc,hv,?_⟩
  rcases he with e|e
  · rw [e]
    exact Descent.delta_pair odd ha hc hv
  · rw [e,map_neg,δ,Descent.delta_pair odd ha hc hv]
    have h := Descent.sc_even (sc (candidate A))
    rw [two_smul ℕ (sc (candidate A))] at h
    symm
    exact (eq_neg_iff_add_eq_zero (a := sc (candidate A)) (b := sc (candidate A))).mpr h

theorem root_ident : algebraMap K L (4*uD) * AdjoinRoot.root d4 ^ 11 = 1 := by
  have h : AdjoinRoot.mk d4 (1-C (4*uD)*X^11) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_one,map_mul,map_pow,AdjoinRoot.mk_X, AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h.symm

theorem parity_good {A V : K[X]} (ha : A.Monic) (hp : A ∣ d4 - V^2)
    (v : HeightOneSpectrum (𝓞 L)) (hv : (22:𝓞 L) ∉ v.asIdeal) :
    ∃ z : L, v.valuation L (candidate A) = v.valuation L z ^ 2 := by
  let w := v.valuation L
  let i := algebraMap K L
  let r := AdjoinRoot.root d4
  have hu (a : 𝓞 L) (h : a ∣ 22) : w (algebraMap (𝓞 L) L a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : w 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨11,by ring⟩
  have h11 : w 11 = 1 := by simpa only [map_ofNat] using hu 11 ⟨2,by ring⟩
  have hc : w (i (4*uD)) = 1 := by
    let a : 𝓞 L := ⟨i uD, ((((isIntegral_natCast 20).mul (t_int.pow 2)).add
      ((isIntegral_natCast 11).mul t_int)).sub (isIntegral_natCast 45)).map
        (IsScalarTower.toAlgHom ℤ K L)⟩
    let b : 𝓞 L := ⟨i (t^2-4*t-2), (((t_int.pow 2).sub
      ((isIntegral_natCast 4).mul t_int)).sub (isIntegral_natCast 2)).map
        (IsScalarTower.toAlgHom ℤ K L)⟩
    have he : a*b = 1 := by
      apply NumberField.RingOfIntegers.ext
      change i uD * i (t^2-4*t-2) = algebraMap (𝓞 L) L 1
      rw [← map_mul, invD, map_one,map_one]
    have huc : w (i uD) = 1 := hu a ⟨b*22,by rw [← mul_assoc, he, one_mul]⟩
    rw [map_mul, map_ofNat, map_mul, huc, show (4:L) = 2^2 by norm_num,
      map_pow,h2,one_pow,mul_one]
  have hr : w r = 1 := by
    have h := congrArg w root_ident
    change w (i (4*uD)*r^11) = w 1 at h
    rw [map_mul,hc,one_mul,map_pow,map_one] at h
    rcases lt_trichotomy (w r) 1 with h'|h'|h'
    · exact False.elim ((pow_lt_one₀ zero_le h' (by decide : 11 ≠ 0)).ne h)
    · exact h'
    · exact False.elim ((one_lt_pow₀ h' (by decide : 11 ≠ 0)).ne h.symm)
  have he : d4.map i = C (-(i (4*uD))) * (X^11 - C (r^11)) := by
    change (1 - C (4*uD)*X^11).map i = _
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      Polynomial.map_one, map_neg, neg_mul, mul_sub, ← map_mul,
      show i (4*uD)*r^11 = 1 from root_ident,map_one,neg_sub]
  have h := Polynomial.map_dvd i hp
  rw [Polynomial.map_sub,Polynomial.map_pow,he] at h
  obtain ⟨z,hz⟩ := D0.Good.parity v h11 hr ((w.map_neg _).trans hc) (ha.map i) h
  rw [natDegree_map_eq_of_injective i.injective, eval_map_algebraMap, map_mul,map_pow,
    Valuation.map_neg,map_one,one_pow,one_mul] at hz
  refine ⟨z,?_⟩
  rw [candidate, adjust, ha.leadingCoeff, one_mul, leading, neg_neg, map_mul,
    AdjoinRoot.mk_C, ← AdjoinRoot.aeval_eq]
  change w (aeval r A * i ((4*uD)^A.natDegree)) = w z ^ 2
  rw [map_mul,map_pow i,map_pow,hc,one_pow,mul_one]
  exact hz

end F711.D4
end
