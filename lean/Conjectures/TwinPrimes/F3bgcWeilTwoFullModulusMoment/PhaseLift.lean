import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Witness
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Localization
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Coordinates
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Boundary
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Cohomology

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} {k d : ℕ} {ι : Type} [Fintype ι]

namespace closePoly
variable {P Q A B : MvPolynomial I K}

lemma refl (P : MvPolynomial I K) : closePoly P P := by
  intro m
  simp

lemma add (h : closePoly P Q) (g : closePoly A B) : closePoly (P+A) (Q+B) := by
  intro m
  rw [show P + A - (Q + B) = (P - Q) + (A - B) by abel]
  change ‖(P-Q).coeff m + (A-B).coeff m‖ < 1
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h m) (g m))

lemma sum {P Q : J → MvPolynomial I K} (s : Finset J) (h : ∀ j ∈ s, closePoly (P j) (Q j)) :
    closePoly (∑ j ∈ s, P j) (∑ j ∈ s, Q j) := by
  induction s using Finset.induction_on with
  | empty => simp [closePoly]
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma rename (h : closePoly P Q) (f : I → J) (hf : Function.Injective f) :
    closePoly (MvPolynomial.rename f P) (MvPolynomial.rename f Q) := by
  intro m
  rw [← map_sub]
  by_cases hz : (MvPolynomial.rename f (P-Q)).coeff m = 0
  · rw [hz, norm_zero]; exact zero_lt_one
  obtain ⟨b,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero f (P-Q) m hz
  rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact h b

lemma Xmul (h : closePoly P Q) (i : I) :
    closePoly (MvPolynomial.X i * P) (MvPolynomial.X i * Q) := by
  intro m
  rw [← mul_sub, MvPolynomial.coeff_X_mul']
  split
  · exact h _
  simp

lemma constant {a b : K} (h : ‖a - b‖ < 1) :
    closePoly (I := I) (MvPolynomial.C a) (MvPolynomial.C b) := by
  intro m
  rw [← map_sub, MvPolynomial.coeff_C]
  split
  · exact h
  simp

end closePoly

def blockLoc (i : Fin k) (t : Fin 6) : Option (ChainBlock k) := some (i,t)

lemma blockLoc_inj (i : Fin k) : Function.Injective (blockLoc i) :=
  fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2

lemma embIdx_map (i : Fin k) (m : Fin 6 →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (chainEmbIdx i m) = m.mapDomain (blockLoc i) := by
  ext x
  rcases x with _ | ⟨j,t⟩
  · exact (Finsupp.mapDomain_of_notMem_range m none (f := blockLoc i) (by simp [blockLoc])).symm
  by_cases he : j = i
  · subst j
    change (if i = i then m t else 0) = _
    rw [ite_eq_left rfl]
    exact (Finsupp.mapDomain_apply' Set.univ m (Set.subset_univ _)
      (blockLoc_inj i).injOn (Set.mem_univ t)).symm
  change (if j = i then m t else 0) = _
  rw [ite_eq_right he]
  exact (Finsupp.mapDomain_of_notMem_range m _ (f := blockLoc i) (by simp [blockLoc, Ne.symm he])).symm

lemma edgeIdx_map (m : ChainBlock k →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (chainHEdge m) =
      Finsupp.single none 1 + m.mapDomain some := by
  ext x
  rcases x with _ | t
  · rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero,
      Finsupp.single_eq_same]
    rfl
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add]
  exact (Finsupp.mapDomain_apply' Set.univ m (Set.subset_univ _)
    (Option.some_injective _).injOn (Set.mem_univ t)).symm

def fullChainForm (k : ℕ) (P : MvPolynomial (Fin 6) K) (E : MvPolynomial (ChainBlock k) K)
    (z : K) : MvPolynomial (Option (ChainBlock k)) K :=
  (∑ i, MvPolynomial.rename (blockLoc i) P) + MvPolynomial.X none *
    (MvPolynomial.C z + MvPolynomial.rename some E)

theorem fullChainForm_close {P P' : MvPolynomial (Fin 6) K}
    {E E' : MvPolynomial (ChainBlock k) K} {z z' : K} (hP : closePoly P P')
    (hE : closePoly E E') (hz : ‖z-z'‖ < 1) :
    closePoly (fullChainForm k P E z) (fullChainForm k P' E' z') := by
  unfold fullChainForm
  exact (closePoly.sum univ (fun i _ => hP.rename _ (blockLoc_inj i))).add
    (((closePoly.constant hz).add (hE.rename _ (Option.some_injective _))).Xmul _)

theorem chain_phaseForm (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) :
    phaseForm (fun j => lift 3 d 1 (chainSplitCoeffs c k M b Δ j))
      (chainSplitIndices k M b Δ) =
    fullChainForm k (teichPoly 1 (sixPoly b Δ)) (teichPoly d (chainEdgePoly k M))
      (lift 3 d 1 c) := by
  rw [phaseForm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
    fullChainForm, teichPoly_eq, teichPoly_eq, mul_add]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [chainSplitIndices, chainSplitCoeffs, phaseCoeffs_lift, MvPolynomial.rename_monomial,
      phaseIndices, embIdx_map]
  rw [map_sum, mul_sum]
  congr 1
  · have he : Finsupp.equivFunOnFinite.symm (chainHEdge (k:=k) 0) =
        Finsupp.single none 1 := by
      simpa using edgeIdx_map (k := k) 0
    rw [chainSplitIndices, chainSplitCoeffs, he, mul_comm, MvPolynomial.C_mul_X_eq_monomial]
  refine sum_congr rfl fun j _ => ?_
  rw [chainSplitIndices, chainSplitCoeffs, phaseIndices, edgeIdx_map,
    MvPolynomial.rename_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

theorem chain_closeForm (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    {P : MvPolynomial (Fin 6) K} {E : MvPolynomial (ChainBlock k) K} {z : K}
    (hP : closePoly P (teichPoly 1 (sixPoly b Δ)))
    (hE : closePoly E (teichPoly d (chainEdgePoly k M))) (hz : ‖z - lift 3 d 1 c‖ < 1) :
    closeForm (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ)
      (fullChainForm k P E z) := by
  unfold closeForm
  rw [chain_phaseForm]
  exact fullChainForm_close hP hE hz

def sixOver {R : Type} [CommRing R] (B : ι → Polynomial R) (D : Polynomial R) :
    MvPolynomial (Fin 6) R :=
  let V := MvPolynomial.X (R := R) (σ := Fin 6)
  V 2 * (∏ i, (V 1 + Polynomial.aeval (V 0) (B i))) - V 3 +
    V 5 * (V 4 * Polynomial.aeval (V 0) D - 1)

def edgeOver (R : Type) [CommRing R] (k M : ℕ) : MvPolynomial (ChainBlock k) R :=
  let V := MvPolynomial.X (R := R) (σ := ChainBlock k)
  (∑ i, (V (i,0) ^ (M+2) + V (i,4) ^ M)) + chainAdjacent (fun i => V (i,0))

theorem sixOver_map {R : Type} [CommRing R] (f : ℤ →+* R) (B : ι → Polynomial ℤ)
    (D : Polynomial ℤ) :
    MvPolynomial.map f (sixOver B D) =
      sixOver (fun i => (B i).map f) (D.map f) := by
  have hs (A : Polynomial ℤ) :
      MvPolynomial.map f (Polynomial.aeval (MvPolynomial.X (0 : Fin 6)) A) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 6)) (A.map f) := by
    rw [Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := MvPolynomial.map f)
      (Subsingleton.elim _ _), MvPolynomial.map_X]
  simp only [sixOver, map_add, map_sub, map_mul, map_prod, hs, MvPolynomial.map_X, map_one]

theorem edgeOver_map {R : Type} [CommRing R] (f : ℤ →+* R) (k M : ℕ) :
    MvPolynomial.map f (edgeOver ℤ k M) = edgeOver R k M := by
  cases k <;> simp [edgeOver, chainAdjacent]

def intRepresentative (b : Poly) : Polynomial ℤ :=
  AddMonoidAlgebra.ofCoeff
    (b.coeff.mapRange (fun x : ZMod 3 => (x.val : ℤ)) (by simp))

theorem intRepresentative_coeff (b : Poly) (m : ℕ) :
    (intRepresentative b).coeff m = ((b.coeff m).val : ℤ) := rfl

theorem intRepresentative_mod (b : Poly) :
    (intRepresentative b).map (Int.castRingHom (ZMod 3)) = b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [Polynomial.coeff_map, intRepresentative_coeff]
  simp

theorem intRepresentative_degree (b : Poly) : (intRepresentative b).natDegree = b.natDegree := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_) ?_
  · rw [intRepresentative_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hn]
    simp
  conv_lhs => rw [← intRepresentative_mod b]
  exact Polynomial.natDegree_map_le

theorem intRepresentative_monic (b : Poly) (hb : b.Monic) : (intRepresentative b).Monic := by
  change (intRepresentative b).leadingCoeff = 1
  rw [← Polynomial.coeff_natDegree, intRepresentative_degree,
    intRepresentative_coeff, hb.coeff_natDegree, ZMod.val_one, Nat.cast_one]

def fullSixForm (b : ι → Poly) (Δ : Poly) : MvPolynomial (Fin 6) K :=
  intPoly (sixOver (fun i => intRepresentative (b i)) (intRepresentative Δ))

theorem sixOver_close (b : ι → Poly) (Δ : Poly) (a : K) (ha : ‖a - 1‖ < 1) :
    closePoly (a • fullSixForm b Δ) (teichPoly 1 (sixPoly b Δ)) := by
  have hh := scaled_int_teich_close 1
    (sixOver (fun i => intRepresentative (b i)) (intRepresentative Δ)) a ha
  simp only [modPoly, sixOver_map, intRepresentative_mod] at hh
  exact hh

theorem edgeOver_close (d k M : ℕ) (a : K) (ha : ‖a - 1‖ < 1) :
    closePoly (a • edgeOver K k M) (teichPoly d (chainEdgePoly k M)) := by
  have hh := scaled_int_teich_close d (edgeOver ℤ k M) a ha
  rw [intPoly, modPoly, edgeOver_map, edgeOver_map] at hh
  exact hh

theorem scaled_six_split (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    (hd : 0 < d) (a : K) (ha : ‖a - 1‖ < 1) (z : K) (hz : ‖z - lift 3 d 1 c‖ < 1)
    (P : MvPolynomial (Fin 6) K) (hP : closePoly P (teichPoly 1 (sixPoly b Δ))) :
    let Q := fullChainForm k P (a • edgeOver K k M) z
    ∃ r, (Nonempty (PaddedSixReal b Δ P r) ∧
          PaddedNear (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P r) ∧
      (Nonempty (PaddedSplitReal b Δ k M c Q hd r) ∧
          PaddedNear (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q r) :=
  padded_six_split b Δ k M c _ _ hd hP
    (chain_closeForm b Δ k M c hP (edgeOver_close d k M a ha) hz)

theorem full_six_split (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    (hd : 0 < d) (a : K) (ha : ‖a - 1‖ < 1) :
    let P := a • fullSixForm b Δ
    let Q := fullChainForm k P (a • edgeOver K k M) (a * lift 3 d 1 c)
    ∃ r, (Nonempty (PaddedSixReal b Δ P r) ∧
          PaddedNear (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P r) ∧
      (Nonempty (PaddedSplitReal b Δ k M c Q hd r) ∧
          PaddedNear (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q r) := by
  have hz : ‖a * lift 3 d 1 c - lift 3 d 1 c‖ < 1 := by
    rw [← sub_one_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (lift_bound c)).trans_lt ha
  exact scaled_six_split b Δ k M c hd a ha _ hz _ (sixOver_close b Δ a ha)

lemma gamma_scale_near : ‖(dworkGammaUnit 3)⁻¹ - 1‖ < 1 := by
  have hu : ‖dworkGammaUnit 3 - 1‖ ≤ (3:ℝ)⁻¹ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using dworkGammaUnit_mem (p := 3)
  have hn : dworkGammaUnit 3 ≠ 0 := norm_pos_iff.mp (by rw [norm_dworkGammaUnit]; norm_num)
  rw [show (dworkGammaUnit 3)⁻¹ - 1 = (1 - dworkGammaUnit 3) / dworkGammaUnit 3 by
    field_simp, norm_div, norm_dworkGammaUnit, div_one, norm_sub_rev]
  exact hu.trans_lt (by norm_num)

lemma gamma_scale_eq : dworkGamma 3 * (dworkGammaUnit 3)⁻¹ = dworkPi 3 := by
  have hn : dworkGammaUnit 3 ≠ 0 := norm_pos_iff.mp (by rw [norm_dworkGammaUnit]; norm_num)
  rw [dworkGamma_def, mul_assoc, mul_inv_cancel₀ hn, mul_one]


end
end FullMoment.Germ

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable (e : Grouping I L)

def VData (b : J → K) (W : J → Index I) (D : Polynomial K) : Prop :=
  ∀ F : Index I → K, (∑ j, b j * ((W j (major e) : K) * F (W j))) =
    (∑ t ∈ D.support, D.coeff t * F (srcExponent e 1 t 1)) - F (srcExponent e 1 0 0)

def WData (b : J → K) (W : J → Index I) (D : Polynomial K) : Prop :=
  ∀ F : Index I → K, (∑ j, b j * ((W j (minor e) : K) * F (W j))) =
    ∑ t ∈ D.support, D.coeff t * F (srcExponent e 1 t 1)

abbrev vwWeights (D : Polynomial K) : Option (↥D.support) → K :=
  fun j => Option.elim j (-1) (fun t => D.coeff t.val)

abbrev vwExponents (D : Polynomial K) : Option (↥D.support) → Index I :=
  fun j => Option.elim j (srcExponent e 1 0 0) (fun t => srcExponent e 1 t.val 1)

omit [Fintype I] [Fintype L] in
lemma vwData_sum (D : Polynomial K) (b : J → K) (W : J → Index I)
    (hv : ∀ j, W j (major e) = 0) (hw : ∀ j, W j (minor e) = 0) :
    VData e (Sum.elim (vwWeights D) b) (Sum.elim (vwExponents e D) W) D ∧
    WData e (Sum.elim (vwWeights D) b) (Sum.elim (vwExponents e D) W) D := by
  have hv' (t x : ℕ) : srcExponent e 1 t x (major e) = 1 := by
    simp [srcExponent,srcIndex,srcCoord,major]
  have hw' (t x : ℕ) : srcExponent e 1 t x (minor e) = x := by
    simp [srcExponent,srcIndex,srcCoord,minor]
  constructor
  · intro F
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    simp only [Sum.elim_inl,Sum.elim_inr,vwWeights,vwExponents,Option.elim_none,Option.elim_some,
      hv,hv',Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,mul_zero,sum_const_zero,add_zero,neg_one_mul]
    rw [add_comm,sub_eq_add_neg]
    congr 1
    exact sum_coe_sort D.support (fun t => D.coeff t * F (srcExponent e 1 t 1))
  · intro F
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    simp only [Sum.elim_inl,Sum.elim_inr,vwWeights,vwExponents,Option.elim_none,Option.elim_some,
      hw,hw',Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,mul_zero,sum_const_zero,add_zero,zero_add]
    exact sum_coe_sort D.support (fun t => D.coeff t * F (srcExponent e 1 t 1))

omit [Fintype I] [Fintype L] in
lemma plus_major (z : Affine.Src (Index L)) :
    srcIndex e z + coord (major e) = srcIndex e ((z.1.1,z.1.2+1),z.2) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some _)) =>
    simp [srcIndex,major,coord,srcCoord]

omit [Fintype I] [Fintype L] in
lemma plus_minor (z : Affine.Src (Index L)) :
    srcIndex e z + coord (minor e) = srcIndex e (z.1,z.2.1,z.2.2+1) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some _)) =>
    simp [srcIndex,minor,coord,srcCoord]

lemma plain_shifted (T R : Finset I) (b : J → K) (W : J → Index I) (i : I)
    (ht : i ∉ T) (hr : i ∉ R) (f : PowerSeriesCoeffs I) (u : Index I) :
    rawMixed T R b W i f u =
      ((u i + 1 : ℕ) : K) * f (u + coord i) +
      dworkGamma 3 * (∑ j, b j * ((W j i : K) *
        (if W j ≤ u + coord i then f (u + coord i - W j) else 0))) := by
  rw [rawMixed,ite_eq_right hr,ite_eq_right ht,LinearMap.comp_apply]
  change rawPlain T b W i f (u + coord i) = _
  rw [rawPlain_apply,half,ite_eq_right ht,add_zero,Pi.add_apply,
    show coord i i = 1 by simp [coord],mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

lemma mulD_support (D : Polynomial K) (f : ℕ → K) (n : ℕ) :
    (∑ t ∈ D.support, D.coeff t * (if t ≤ n then f (n-t) else 0)) = Affine.mulD D f n := by
  simp only [mul_ite,mul_zero]
  exact support_shift D n (fun a t => a * f t) (by simp)

omit [Fintype L] in
lemma mixed_v (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (ht : major e ∉ T) (hr : major e ∉ R) (hp : VData e b W D) (f : PowerSeriesCoeffs I) :
    asSrc e (rawMixed T R b W (major e) f) =
      Affine.sourceV (dworkGamma 3) D (asSrc e f) := by
  funext z
  rw [asSrc,plain_shifted T R b W _ ht hr,Affine.sourceV,plus_major]
  have h1 : srcIndex e z (major e) = z.1.2 := by simp [srcIndex,major,srcCoord]
  rw [h1,hp (fun m => if m ≤ srcIndex e ((z.1.1,z.1.2+1),z.2) then
      f (srcIndex e ((z.1.1,z.1.2+1),z.2)-m) else 0)]
  by_cases hz : z.2.2 = 0
  · simp [src_le,hz,src_sub,asSrc]
    exact Or.inl (by rw [← hz])
  rw [ite_eq_right hz,← mulD_support]
  simp only [src_le,src_sub,Nat.add_sub_cancel,Nat.one_le_iff_ne_zero.mpr hz,
    Nat.zero_le,Nat.le_add_left,true_and,and_true,ite_true,Nat.sub_zero,asSrc]

omit [Fintype L] in
lemma mixed_w (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (ht : minor e ∉ T) (hr : minor e ∉ R) (hp : WData e b W D) (f : PowerSeriesCoeffs I) :
    asSrc e (rawMixed T R b W (minor e) f) =
      Affine.sourceW (dworkGamma 3) D (asSrc e f) := by
  funext z
  rw [asSrc,plain_shifted T R b W _ ht hr,Affine.sourceW,plus_minor]
  have h1 : srcIndex e z (minor e) = z.2.2 := by simp [srcIndex,minor,srcCoord]
  rw [h1,hp (fun m => if m ≤ srcIndex e (z.1,z.2.1,z.2.2+1) then
      f (srcIndex e (z.1,z.2.1,z.2.2+1)-m) else 0)]
  by_cases hz : z.1.2 = 0
  · simp [src_le,hz,asSrc]
  rw [ite_eq_right hz,← mulD_support]
  simp only [src_le,src_sub,Nat.add_sub_cancel,Nat.one_le_iff_ne_zero.mpr hz,
    Nat.le_add_left,true_and,and_true,asSrc]

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {a : J → K} {W : J → Index I} {b : A → K} {V : A → Index I}
    (he : phaseForm a W = phaseForm b V)

include he

lemma rawPlain_eq (T : Finset I) (i : I) : rawPlain T a W i = rawPlain T b V i := by
  ext f u
  rw [rawPlain_apply, rawPlain_apply, phaseForm_rawPlain he f i u]

lemma rawMixed_eq (T R : Finset I) (i : I) : rawMixed T R a W i = rawMixed T R b V i := by
  rw [rawMixed,rawMixed,rawPlain_eq he]

lemma rawCoeff_eq (T R : Finset I) (e : Order I) (U S : Finset I) :
    rawCoeff T R a W e U S = rawCoeff T R b V e U S := by
  simp only [rawCoeff,rawMixed_eq he]

lemma rawDiff_eq (T R : Finset I) (e : Order I) (d : ℕ) :
    rawDiff T R a W e d = rawDiff T R b V e d := by
  rw [rawDiff,rawDiff,show rawCoeff T R a W e = rawCoeff T R b V e from
    funext fun U => funext fun S => rawCoeff_eq he T R e U S]

lemma daggerCycles_eq (T R : Finset I) (e : Order I) (d : ℕ) :
    daggerCycles T R a W e d = daggerCycles T R b V e d := by
  ext x
  rw [daggerCycles_iff,daggerCycles_iff,rawDiff_eq he]

lemma daggerBoundaries_eq (T R : Finset I) (e : Order I) (d : ℕ) :
    daggerBoundaries T R a W e d = daggerBoundaries T R b V e d := by
  cases d with
  | zero => rw [daggerBoundaries_zero,daggerBoundaries_zero]
  | succ d =>
    ext x
    simp only [daggerBoundaries_succ_iff,rawDiff_eq he]

lemma daggerH_equiv (T R : Finset I) (e : Order I) (d : ℕ) :
    Nonempty (daggerH T R a W e d ≃ₗ[K] daggerH T R b V e d) := by
  unfold daggerH
  generalize_proofs h₁ h₂
  revert h₁
  rw [daggerCycles_eq he, daggerBoundaries_eq he]
  intros
  exact ⟨LinearEquiv.refl _ _⟩

end
end FullMoment.Forms
