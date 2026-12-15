import Conjectures.Goldbach.Anon16Fermat7p11.Part5Selmer
import Conjectures.Goldbach.Anon16Fermat7p11.Part7Parity

noncomputable section
namespace F711.Descent
open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

theorem c3_leading : c3.leadingCoeff = 4*uC := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have h : (C (4*uC)*X^11).natDegree = 11 := by
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) hu), natDegree_X_pow]
  change (1 + C (4*uC)*X^11).leadingCoeff = _
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [h]; simp)),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]

theorem rank_difference : NumberField.Units.rank L = NumberField.Units.rank K + 15 := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have hr : InfinitePlace.nrRealPlaces L = InfinitePlace.nrRealPlaces K :=
    D0.real_places (a := 4*uC) (b := -1) (mul_ne_zero (by norm_num) hu)
      (by simp [c3,uC,add_comm])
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

theorem adjust_norm {p A V : K[X]} [Fact (Irreducible p)] (hd : p.natDegree = 11)
    (ha : A.Monic) (hv : A ∣ p - V^2) :
    IsSquare (Algebra.norm K (AdjoinRoot.mk p (adjust p A))) := by
  have hp : Irreducible p := Fact.out
  have h := leadingCoeff_ne_zero.mpr hp.ne_zero
  let c := (-p.leadingCoeff)^A.natDegree
  have he : adjust p A = C c*A := by
    rw [adjust, ha.leadingCoeff, one_mul, mul_comm]
  rw [he, D0.norm_resultant hp.ne_zero _ (natDegree_C_mul_le _ _),
    resultant_C_mul_right, resultant_comm p A, D0.resultant_square ha hv, hd]
  have hcoef : p.leadingCoeff⁻¹ ^ A.natDegree * (c ^ 11 * ((-1)^(11*A.natDegree))) =
      ((p.leadingCoeff^5) ^ A.natDegree)^2 := by
    dsimp only [c]
    rw [pow_right_comm _ A.natDegree 11, pow_mul, ← mul_pow, ← mul_pow,
      pow_right_comm _ A.natDegree 2]
    apply congrArg (· ^ A.natDegree)
    field_simp
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(p.leadingCoeff^5)^A.natDegree * resultant A V,?_⟩
  rw [mul_pow,← hcoef]
  ring

def candidate (A : K[X]) : L := AdjoinRoot.mk c3 (adjust c3 A)

theorem candidate_ne {A : K[X]} (ha : A.Monic) (hc : IsCoprime c3 A) :
    candidate A ≠ 0 := by
  have h := residue_ne (p := c3) ha.ne_zero
  rwa [strip_id (c3_irreducible.coprime_iff_not_dvd.mp hc)] at h

theorem candidate_norm {A V : K[X]} (ha : A.Monic) (hv : A ∣ c3 - V^2) :
    IsSquare (Algebra.norm K (candidate A)) := adjust_norm c3_degree ha hv

theorem candidate_image (P : Jac c3) :
    ∃ A V : K[X], A.Monic ∧ IsCoprime c3 A ∧ A ∣ c3 - V^2 ∧ deltaC P = sc (candidate A) := by
  obtain ⟨A,V,ha,hc,hv,he⟩ := D0.represent_pair c3_irreducible c3_degree P
  refine ⟨A,V,ha,hc,hv,?_⟩
  rcases he with e|e
  · rw [e]
    exact delta_pair c3_odd ha hc hv
  · rw [e,map_neg,deltaC,delta_pair c3_odd ha hc hv]
    have h := sc_even (sc (candidate A))
    rw [two_smul ℕ (sc (candidate A))] at h
    symm
    exact (eq_neg_iff_add_eq_zero (a := sc (candidate A)) (b := sc (candidate A))).mpr h

theorem c3_root : algebraMap K L (4*uC) * AdjoinRoot.root c3 ^ 11 = -1 := by
  have h : AdjoinRoot.mk c3 (1+C (4*uC)*X^11) = 0 := AdjoinRoot.mk_self
  rw [map_add,map_one,map_mul,map_pow,AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The polynomial factor has even valuation at all primes away from 2 and 11. -/
theorem candidate_parity {A V : K[X]} (ha : A.Monic) (hp : A ∣ c3 - V^2)
    (v : HeightOneSpectrum (𝓞 L)) (hv : (22:𝓞 L) ∉ v.asIdeal) :
    ∃ z : L, v.valuation L (candidate A) = v.valuation L z ^ 2 := by
  let w := v.valuation L
  let i := algebraMap K L
  let r := AdjoinRoot.root c3
  have hu (a : 𝓞 L) (h : a ∣ 22) : w (algebraMap (𝓞 L) L a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : w 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨11,by ring⟩
  have h11 : w 11 = 1 := by simpa only [map_ofNat] using hu 11 ⟨2,by ring⟩
  have hc : w (i (4*uC)) = 1 := by
    let a : 𝓞 L := ⟨i uC, (((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add
      (isIntegral_natCast 2)).map (IsScalarTower.toAlgHom ℤ K L)⟩
    let b : 𝓞 L := ⟨i (-2*t^2+t+2), ((((isIntegral_natCast 2).neg.mul (t_int.pow 2)).add
      t_int).add (isIntegral_natCast 2)).map (IsScalarTower.toAlgHom ℤ K L)⟩
    have he : a*b = 1 := by
      apply NumberField.RingOfIntegers.ext
      change i uC * i (-2*t^2+t+2) = algebraMap (𝓞 L) L 1
      rw [← map_mul, invC, map_one,map_one]
    have huc : w (i uC) = 1 := hu a ⟨b*22,by rw [← mul_assoc, he, one_mul]⟩
    rw [map_mul, map_ofNat, map_mul, huc, show (4:L) = 2^2 by norm_num,
      map_pow,h2,one_pow,mul_one]
  have hr : w r = 1 := by
    have h := congrArg w c3_root
    change w (i (4*uC)*r^11) = w (-1) at h
    rw [map_mul,hc,one_mul,map_pow,w.map_neg,map_one] at h
    rcases lt_trichotomy (w r) 1 with h'|h'|h'
    · exact False.elim ((pow_lt_one₀ zero_le h' (by decide : 11 ≠ 0)).ne h)
    · exact h'
    · exact False.elim ((one_lt_pow₀ h' (by decide : 11 ≠ 0)).ne h.symm)
  have he : c3.map i = C (i (4*uC)) * (X^11 - C (r^11)) := by
    change (1 + C (4*uC)*X^11).map i = _
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      Polynomial.map_one, mul_sub, ← map_mul, show i (4*uC)*r^11 = -1 from c3_root,
      map_neg, map_one, sub_neg_eq_add, add_comm]
  have h := Polynomial.map_dvd i hp
  rw [Polynomial.map_sub,Polynomial.map_pow,he] at h
  obtain ⟨z,hz⟩ := D0.Good.parity v h11 hr hc (ha.map i) h
  rw [natDegree_map_eq_of_injective i.injective, eval_map_algebraMap, map_mul,map_pow,
    Valuation.map_neg,map_one,one_pow,one_mul] at hz
  refine ⟨z,?_⟩
  rw [candidate, adjust, ha.leadingCoeff, one_mul, c3_leading, map_mul,
    AdjoinRoot.mk_C, ← AdjoinRoot.aeval_eq]
  change w (aeval r A * i ((-(4*uC))^A.natDegree)) = w z ^ 2
  rw [map_mul,map_pow i,map_neg i,map_pow,w.map_neg,hc,one_pow,mul_one]
  exact hz

end F711.Descent
end
