import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PolynomialRank


namespace FullMoment.Forms
open Polynomial Finset Dwork FullMoment.Germ FullMoment.Connection
open TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι]

lemma liftUni_injective : Function.Injective liftUni := by
  intro A B h
  have e : intRepresentative A = intRepresentative B :=
    Polynomial.map_injective (Int.castRingHom K) Int.cast_injective h
  exact (intRepresentative_mod A).symm.trans
    ((congrArg (fun p => Polynomial.map (Int.castRingHom (ZMod 3)) p) e).trans
      (intRepresentative_mod B))

lemma liftUni_degree (A : Poly) : (liftUni A).natDegree = A.natDegree := by
  rw [liftUni, natDegree_map_eq_of_injective (f := Int.castRingHom K) Int.cast_injective,
    intRepresentative_degree]

lemma liftUni_norm (A : Poly) (n : ℕ) : ‖(liftUni A).coeff n‖ ≤ 1 := by
  rw [liftUni, coeff_map]
  exact norm_intCast_padicComplex_le_one (p := 3) ((intRepresentative A).coeff n)

lemma intRepresentative_diff_degree (A B : Poly) :
    (intRepresentative A - intRepresentative B).natDegree = (A-B).natDegree := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_) ?_
  · have h := coeff_eq_zero_of_natDegree_lt hn
    rw [coeff_sub, sub_eq_zero] at h
    rw [coeff_sub, intRepresentative_coeff, intRepresentative_coeff,h,sub_self]
  · have h := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod 3))
      (p := intRepresentative A - intRepresentative B)
    rwa [Polynomial.map_sub, intRepresentative_mod, intRepresentative_mod] at h

lemma intRepresentative_diff_unit {A B : Poly} (h : A ≠ B) :
    ((intRepresentative A - intRepresentative B).leadingCoeff : ZMod 3) ≠ 0 := by
  have hc : ((intRepresentative A - intRepresentative B).leadingCoeff : ZMod 3) =
      (A-B).leadingCoeff := by
    rw [← coeff_natDegree, ← coeff_natDegree, intRepresentative_diff_degree, coeff_sub,
      intRepresentative_coeff, intRepresentative_coeff, Int.cast_sub, coeff_sub]
    simp
  rw [hc]
  exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr h)

def intMask (b : ι → Poly) (P : Poly) : Polynomial ℤ :=
  intRepresentative P *
    ∏ i, ∏ l ∈ univ.erase i, (intRepresentative (b l) - intRepresentative (b i))

lemma intMask_unit {b : ι → Poly} {P : Poly} (hb : Function.Injective b) (hp : P.Monic) :
    ((intMask b P).leadingCoeff : ZMod 3) ≠ 0 := by
  rw [intMask, leadingCoeff_mul, (intRepresentative_monic P hp).leadingCoeff,
    one_mul, leadingCoeff_prod, Int.cast_prod]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [leadingCoeff_prod, Int.cast_prod]
  exact prod_ne_zero_iff.mpr fun l hl =>
    intRepresentative_diff_unit (hb.ne (mem_erase.mp hl).1)

def enlargeMask (b : ι → Poly) (P : Poly) : Polynomial ℤ :=
  C (intMask b P).leadingCoeff * intMask b P

lemma enlargeMask_one {b : ι → Poly} {P : Poly} (hb : Function.Injective b) (hp : P.Monic) :
    ((enlargeMask b P).leadingCoeff : ZMod 3) = 1 := by
  rw [enlargeMask, leadingCoeff_mul, leadingCoeff_C, Int.cast_mul]
  exact (show ∀ z : ZMod 3, z ≠ 0 → z * z = 1 by decide) _ (intMask_unit hb hp)

lemma liftUni_good (b : ι → Poly) {c : ℕ} (hc : ∀ i, (b i).natDegree ≤ c) :
    Affine.GoodPoly c (c*(biRoots (liftUni ∘ b)).natDegree) (biRoots (liftUni ∘ b)) := by
  rw [Connection.roots_degree, ← Finset.card_univ]
  exact Affine.GoodPoly.factors univ (liftUni ∘ b) (fun i _ => liftUni_norm (b i))
    (fun i _ => (liftUni_degree (b i)).le.trans (hc i))

lemma liftUni_mono {P : Poly} (hp : P.Monic) (hd : 0 < P.natDegree) :
    Affine.Mono (liftUni P) :=
  ⟨(liftUni_degree P).symm ▸ hd, (intRepresentative_monic P hp).map _, liftUni_norm P⟩

lemma enlargeMask_degree {b : ι → Poly} {P : Poly} {H : ℕ} (hb : Function.Injective b)
    (hp : P.Monic) (hdeg : ∀ i, (b i).natDegree ≤ H) :
    (enlargeMask b P).natDegree ≤ P.natDegree + (Fintype.card ι)^2 * H := by
  have h : (intMask b P).leadingCoeff ≠ 0 :=
    fun hh => intMask_unit hb hp (by rw [hh, Int.cast_zero])
  rw [enlargeMask, natDegree_C_mul h, intMask]
  refine natDegree_mul_le.trans (Nat.add_le_add (intRepresentative_degree P).le ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, Fintype.card ι * H := by
      refine sum_le_sum fun i _ => (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _l ∈ univ.erase i, H := by
          refine sum_le_sum fun l _ => ?_
          rw [intRepresentative_diff_degree]
          exact (natDegree_sub_le _ _).trans (max_le (hdeg l) (hdeg i))
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right H (card_le_univ _)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, sq, mul_assoc]

lemma enlargeMask_pos {b : ι → Poly} {P : Poly} (hb : Function.Injective b)
    (hp : P.Monic) (hdeg : 0 < P.natDegree) : 0 < (enlargeMask b P).natDegree := by
  have h : enlargeMask b P ≠ 0 := by
    intro he
    have hc := enlargeMask_one hb hp
    rw [he, leadingCoeff_zero, Int.cast_zero] at hc
    exact zero_ne_one hc
  have hd : intRepresentative P ∣ enlargeMask b P :=
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact lt_of_lt_of_le hdeg ((intRepresentative_degree P).symm.le.trans (natDegree_le_of_dvd hd h))

def normMask (A : Polynomial ℤ) : Polynomial K :=
  let Q := A.map (Int.castRingHom K)
  Q * C Q.leadingCoeff⁻¹

lemma normMask_degree (A : Polynomial ℤ) : (normMask A).natDegree = A.natDegree := by
  rw [normMask, natDegree_mul_leadingCoeff_self_inv,
    natDegree_map_eq_of_injective (f := Int.castRingHom K) Int.cast_injective]

lemma normMask_eq (A : Polynomial ℤ) :
    normMask A = (A.leadingCoeff : K)⁻¹ • A.map (Int.castRingHom K) := by
  rw [normMask, smul_eq_C_mul, mul_comm,
    leadingCoeff_map_of_injective (f := Int.castRingHom K) Int.cast_injective]
  rfl

lemma normMask_delta (b : ι → Poly) (P : Poly) (i : ι) :
    Connection.delta (liftUni ∘ b) i ∣ normMask (enlargeMask b P) := by
  apply dvd_mul_of_dvd_left
  rw [enlargeMask, Polynomial.map_mul]
  apply dvd_mul_of_dvd_right
  rw [intMask, Polynomial.map_mul, Polynomial.map_prod]
  apply dvd_mul_of_dvd_right
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (mem_univ i))
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub,Connection.delta, Function.comp_apply, liftUni, dvd_refl]

lemma unit_norm_one {x : K} (h : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · have ha := IsUltrametricDist.norm_add_le_max (x-1) 1
    rw [sub_add_cancel, norm_one] at ha
    exact ha.trans (max_le h.le le_rfl)
  · have ha := IsUltrametricDist.norm_add_le_max (1-x) x
    rw [sub_add_cancel,norm_one,norm_sub_rev] at ha
    exact (le_max_iff.mp ha).resolve_left (not_le_of_gt h)

lemma lc_close {A : Polynomial ℤ} (h : (A.leadingCoeff : ZMod 3) = 1) :
    ‖(A.leadingCoeff : K)-1‖ < 1 := by
  have ha := teichCoeff_norm 1 A.leadingCoeff
  rw [h,teichCoeff_one] at ha
  exact ha.trans_lt (by norm_num)

lemma lc_inv_close {A : Polynomial ℤ} (h : (A.leadingCoeff : ZMod 3) = 1) :
    ‖(A.leadingCoeff : K)⁻¹ - 1‖ < 1 := by
  have hu := unit_norm_one (lc_close h)
  have hn : (A.leadingCoeff : K) ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact zero_lt_one)
  rw [show (A.leadingCoeff : K)⁻¹ - 1 =
    (1 - (A.leadingCoeff : K)) / (A.leadingCoeff : K) by field_simp,
    norm_div, hu, div_one, norm_sub_rev]
  exact lc_close h

lemma normMask_mono {A : Polynomial ℤ} (h : (A.leadingCoeff : ZMod 3) = 1)
    (hd : 0 < A.natDegree) : Affine.Mono (normMask A) := by
  refine ⟨(normMask_degree A).symm ▸ hd,monic_mul_leadingCoeff_inv ?_,fun n => ?_⟩
  · apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_map_of_injective (f := Int.castRingHom K) Int.cast_injective]
    exact norm_pos_iff.mp ((unit_norm_one (lc_close h)).symm ▸ zero_lt_one)
  rw [normMask_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul, norm_inv, unit_norm_one (lc_close h),
    inv_one, one_mul, coeff_map]
  exact norm_intCast_padicComplex_le_one (p := 3) (A.coeff n)

lemma enlargeMask_aeval {b : ι → Poly} {P : Poly} (hb : Function.Injective b)
    (hp : P.Monic) (hd : ∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m)
    {F : Type} [Field F] [Algebra (ZMod 3) F] (t : F) :
    aeval t ((enlargeMask b P).map (Int.castRingHom (ZMod 3))) ≠ 0 ↔ aeval t P ≠ 0 := by
  rw [enlargeMask,Polynomial.map_mul,Polynomial.map_C,map_mul,aeval_C,intMask,
    Polynomial.map_mul,intRepresentative_mod,map_mul]
  have hl : algebraMap (ZMod 3) F (Int.castRingHom (ZMod 3) (intMask b P).leadingCoeff) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod 3) F).injective).mpr (intMask_unit hb hp)
  unfold intMask at hl
  rw [mul_ne_zero_iff, and_iff_right hl, mul_ne_zero_iff]
  refine ⟨And.left,fun ht => ⟨ht,?_⟩⟩
  simp only [Polynomial.map_prod, Polynomial.map_sub, intRepresentative_mod, map_prod]
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun l hl => ?_
  obtain ⟨m,hm⟩ := hd l i (mem_erase.mp hl).1
  intro he
  have hh := map_dvd (aeval t) hm
  rw [he,zero_dvd_iff,map_pow] at hh
  exact pow_ne_zero m ht hh

lemma enlargeMask_sixSeq {s : ℕ} {b : Fin (2*s) → Poly} {P : Poly}
    (hb : Function.Injective b) (hp : P.Monic)
    (hd : ∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) :
    sixSeq b ((enlargeMask b P).map (Int.castRingHom (ZMod 3))) = sixSeq b P := by
  funext n
  simp only [sixSeq, surfaceInt, enlargeMask_aeval hb hp hd]

def maskPart (A : Polynomial ℤ) : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.X 5 * (MvPolynomial.X 4 * aeval (MvPolynomial.X 0) A)

lemma maskPart_int (A : Polynomial ℤ) :
    intPoly (maskPart A) = MvPolynomial.X 5 * (MvPolynomial.X 4 *
      aeval (MvPolynomial.X 0) (A.map (Int.castRingHom K))) := by
  unfold intPoly maskPart
  rw [map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
    Polynomial.map_aeval_eq_aeval_map (φ := Int.castRingHom K)
      (ψ := MvPolynomial.map (Int.castRingHom K)) (Subsingleton.elim _ _), MvPolynomial.map_X]

lemma phase_mask_diff (b : ι → Poly) (A : Polynomial ℤ) :
    sixOver (liftUni ∘ b) (normMask A) -
      intPoly (sixOver (intRepresentative ∘ b) A) =
      ((A.leadingCoeff : K)⁻¹ - 1) • intPoly (maskPart A) := by
  rw [maskPart_int, intPoly, sixOver_map]
  change sixOver (liftUni ∘ b) (normMask A) -
    sixOver (liftUni ∘ b) (A.map (Int.castRingHom K)) = _
  rw [sixOver_expr, sixOver_expr, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, ← mul_sub, normMask_eq, map_smul, sub_smul, one_smul,
    mul_sub, mul_sub, mul_smul_comm, mul_smul_comm]

theorem normMask_close (b : ι → Poly) (A : Polynomial ℤ) (h : (A.leadingCoeff : ZMod 3) = 1)
    (a : K) (ha : ‖a-1‖ < 1) :
    closePoly (a • sixOver (liftUni ∘ b) (normMask A))
      (teichPoly 1 (sixPoly b (A.map (Int.castRingHom (ZMod 3))))) := by
  have hh := scaled_int_teich_close 1 (sixOver (intRepresentative ∘ b) A) a ha
  simp only [modPoly, sixOver_map, Function.comp_apply, intRepresentative_mod] at hh
  intro m
  let Q := intPoly (sixOver (intRepresentative ∘ b) A)
  rw [← sub_add_sub_cancel _ (a • Q), ← smul_sub, phase_mask_diff]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hh m))
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, norm_mul,
    unit_norm_one ha, one_mul, norm_mul, intPoly, MvPolynomial.coeff_map]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_padicComplex_le_one (p:=3) ((maskPart A).coeff m))).trans_lt
    (lc_inv_close h)

theorem lift_enlarge {s H : ℕ} {b : Fin (2*s) → Poly} {P : Poly}
    (hb : Function.Injective b) (hdeg : ∀ i, (b i).natDegree ≤ H)
    (hp : P.Monic) (hpos : 0 < P.natDegree) (hd : ∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) :
    ∃ (Δ : Poly) (D : Polynomial K),
      sixSeq b Δ = sixSeq b P ∧ Affine.Mono D ∧
      D.natDegree ≤ P.natDegree + (2*s)^2 * H ∧
      (∀ i, Connection.delta (liftUni ∘ b) i ∣ D) ∧
      (∀ a : K, ‖a-1‖ < 1 → closePoly (a • sixOver (liftUni ∘ b) D) (teichPoly 1 (sixPoly b Δ))) ∧
      D.natDegree = Δ.natDegree ∧ Δ.Monic := by
  have h := enlargeMask_one hb hp
  have hc : Int.castRingHom (ZMod 3) (enlargeMask b P).leadingCoeff ≠ 0 :=
    show ((enlargeMask b P).leadingCoeff : ZMod 3) ≠ 0 by rw [h]; exact one_ne_zero
  refine ⟨_, _, enlargeMask_sixSeq hb hp hd,
    normMask_mono h (enlargeMask_pos hb hp hpos), ?_, normMask_delta b P, normMask_close b _ h, ?_, ?_⟩
  · rw [normMask_degree]
    simpa only [Fintype.card_fin] using enlargeMask_degree hb hp hdeg
  · rw [normMask_degree]
    exact (natDegree_map_eq_iff.mpr (Or.inl hc)).symm
  · exact (leadingCoeff_map_of_leadingCoeff_ne_zero _ hc).trans h


end
end FullMoment.Forms
