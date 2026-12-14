import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk011

-- FaltTrimRothTaylorBridge
section
namespace DotFaltRothTaylorBridge
open MvPolynomial Nat
variable {K : Type*} [Field K] {m : ℕ}
private lemma coeff_pderiv_pow (μ : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) K) (J : Fin m →₀ ℕ) :
    (((pderiv μ).toLinearMap ^ k : Module.End K _) P).coeff J =
      P.coeff (J + Finsupp.single μ k) * ((J μ + k).descFactorial k : K) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, Derivation.coeFn_coe, coeff_pderiv, add_assoc,
      ← Finsupp.single_add]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [show J μ + (k + 1) = (J μ + k) + 1 by omega, Nat.succ_descFactorial_succ]
    push_cast
    ring
private lemma coeff_ofFn_prod {n : ℕ} (g : Fin n → Fin m) (hg : Function.Injective g)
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
noncomputable def iterated (I : Fin m →₀ ℕ) : Module.End K (MvPolynomial (Fin m) K) :=
  (List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ)).prod
private lemma coeff_zero_iterated (I : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) K) :
    (iterated I P).coeff 0 = P.coeff I * ∏ μ, ((I μ)! : K) := by
  simpa [iterated, Nat.descFactorial_self, Finsupp.univ_sum_single] using
    coeff_ofFn_prod id Function.injective_id ⇑I P 0
private lemma pderiv_translate (x : Fin m → K) (μ : Fin m) (Q : MvPolynomial (Fin m) K) :
    pderiv μ (aeval (fun ν => C (x ν) + X ν) Q) = aeval (fun ν => C (x ν) + X ν) (pderiv μ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ν hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add]
    by_cases h : ν = μ
    · subst h; simp
    · simp [pderiv_X_of_ne h]
private lemma iterated_translate (x : Fin m → K) (I : Fin m →₀ ℕ)
    (Q : MvPolynomial (Fin m) K) :
    iterated I (aeval (fun ν => C (x ν) + X ν) Q) =
      aeval (fun ν => C (x ν) + X ν) (iterated I Q) := by
  have h : Commute (iterated (K := K) I) (aeval (fun ν => C (x ν) + X ν)).toLinearMap := by
    unfold iterated
    refine Commute.list_prod_left _ _ fun _ ha => ?_
    obtain ⟨μ, rfl⟩ := List.mem_ofFn.mp ha
    exact .pow_left (LinearMap.ext (pderiv_translate x μ)) _
  exact LinearMap.congr_fun h.eq Q
private lemma eval_zero_translate (x : Fin m → K) (Q : MvPolynomial (Fin m) K) :
    eval 0 (aeval (fun ν => C (x ν) + X ν) Q) = eval x Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ν hp =>
    simp only [map_mul, map_add, hp, aeval_X, eval_C, eval_X, Pi.zero_apply, add_zero]
theorem taylor_coeff [CharZero K] (Q : MvPolynomial (Fin m) K) (x : Fin m → K)
    (I : Fin m →₀ ℕ) :
    (aeval (fun μ => C (x μ) + X μ) Q).coeff I =
      (∏ μ, ((I μ)! : K))⁻¹ * eval x (iterated I Q) := by
  rw [← eval_zero_translate, ← iterated_translate, eval_zero, constantCoeff_eq,
    coeff_zero_iterated, mul_left_comm,
    inv_mul_cancel₀ (by simp [Finset.prod_ne_zero_iff, Nat.factorial_ne_zero]), mul_one]
theorem section_coeff_of_roth_witness {a : Fin 2 → ℚ}
    (A B C E f h : MvPolynomial (Fin 2) ℚ) (b₁ b₂ : ℚ)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hf : eval a f = b₁^2) (hh : eval a h = b₂^2)
    (I : Fin 2 →₀ ℕ) {r₁ r₂ ε : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hI : (I 0 : ℝ)/r₁+(I 1 : ℝ)/r₂ ≤ 4*ε)
    (hderiv : (∏ μ, ((I μ)! : ℚ))⁻¹ *
      eval a (iterated I (DotFaltNormDegree.quartic f h A B C E)) ≠ 0) :
    let trn : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.C (a i) + MvPolynomial.X i)).toRingHom
    let toSeries : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) ℚ :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp trn
    ∃ u v : MvPowerSeries (Fin 2) ℚ,
      u^2=toSeries f ∧ v^2=toSeries h ∧
      MvPowerSeries.constantCoeff u=b₁ ∧ MvPowerSeries.constantCoeff v=b₂ ∧
      ∃ J ≤ I, MvPowerSeries.coeff J (toSeries A+toSeries B*u+toSeries C*v+toSeries E*u*v) ≠ 0 ∧
        (J 0 : ℝ)/r₁+(J 1 : ℝ)/r₂ ≤ 4*ε := by
  intro trn toSeries
  have hc : (trn (DotFaltNormDegree.quartic f h A B C E)).coeff I ≠ 0 := by
    change (aeval (fun i => MvPolynomial.C (a i)+X i) _).coeff I ≠ 0
    rw [taylor_coeff]
    exact hderiv
  obtain ⟨u,v,hu,hv,huc,hvc,J,hJ,hcoeff⟩ :=
    DotFaltRothActualRoot.translated_norm_actual_branch a A B C E f h b₁ b₂ hb₁ hb₂ hf hh (n := I) hc
  exact ⟨u,v,hu,hv,huc,hvc,J,hJ,hcoeff,DotFaltRothBranchTransfer.normalized_index hJ hr₁ hr₂ hI⟩
end DotFaltRothTaylorBridge
end

-- FaltTrimRothReducedNorm
section
namespace DotFaltReducedNorm
open MvPolynomial MvPowerSeries DotFaltNormDegree
noncomputable def diag : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
theorem degree_diag (i : Fin 2) : diag.degreeOf i = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases i
  · change diag.degreeOf 0 = 1
    have hlt : (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).degreeOf 0 <
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).degreeOf 0 := by
      rw [degreeOf_neg, degreeOf_X_of_ne h01, degreeOf_X_self]
      decide
    rw [diag, sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt hlt, degreeOf_X_self]
  · change diag.degreeOf 1 = 1
    have hlt : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).degreeOf 1 <
      (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).degreeOf 1 := by
      rw [degreeOf_neg, degreeOf_X_of_ne h10, degreeOf_X_self]
      decide
    rw [diag, sub_eq_add_neg, add_comm, degreeOf_add_eq_of_degreeOf_lt hlt,
      degreeOf_neg, degreeOf_X_self]
theorem degree_budget (P T : MvPolynomial (Fin 2) ℚ) (m : ℕ) (d : Fin 2 → ℕ)
    (hp : P ≠ 0) (ht : P = diag^(2*m) * T)
    (hdeg : ∀ i, P.degreeOf i ≤ 2*(d i + m)) :
    T ≠ 0 ∧ ∀ i, T.degreeOf i ≤ 2*d i := by
  have hT : T ≠ 0 := by
    intro H
    exact hp (by simp [ht, H])
  have hD : diag ≠ 0 := by
    intro H
    have h := degree_diag 0
    simp [H] at h
  refine ⟨hT, fun i => ?_⟩
  have hi := hdeg i
  rw [ht, degreeOf_mul_eq (pow_ne_zero _ hD) hT, degreeOf_pow_eq i diag _ hD,
    degree_diag, mul_one] at hi
  omega
theorem branch_of_reduced_norm
    (a : Fin 2 → ℚ) (hsep : a 0 ≠ a 1) (m : ℕ)
    (A B C E f h T : MvPolynomial (Fin 2) ℚ)
    (ht : quartic f h A B C E = diag^(2*m)*T)
    (φ : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) ℚ)
    (hp : constantCoeff (φ diag) = eval a diag)
    (u v : MvPowerSeries (Fin 2) ℚ) (hu : u^2 = φ f) (hv : v^2 = φ h)
    (I : Fin 2 →₀ ℕ) (hI : coeff I (φ T) ≠ 0) :
    ∃ J ≤ I, coeff J (φ A + φ B*u + φ C*v + φ E*u*v) ≠ 0 := by
  have hδ : constantCoeff (φ diag) ≠ 0 := by
    rw [hp]
    simpa only [diag, map_sub, eval_X] using sub_ne_zero.mpr hsep
  have hunit : IsUnit (φ (diag^(2*m))) := by
    rw [map_pow]
    exact ((isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hδ)).pow _
  obtain ⟨η,hη⟩ := hunit
  have H : quartic (φ f) (φ h) (φ A) (φ B) (φ C) (φ E) *
      (↑(η⁻¹) : MvPowerSeries (Fin 2) ℚ) = φ T := by
    rw [← map_quartic φ, ht, map_mul, ← hη]
    calc
      (↑η * φ T) * (↑(η⁻¹) : MvPowerSeries (Fin 2) ℚ) =
          (↑η * (↑(η⁻¹) : MvPowerSeries (Fin 2) ℚ)) * φ T := by ring
      _ = φ T := by simp
  rw [← H] at hI
  exact DotFaltRothBranchTransfer.norm_branch_coeff_le (φ A) (φ B) (φ C) (φ E)
    u v (φ f) (φ h) (↑(η⁻¹)) hu hv hI
end DotFaltReducedNorm
end

-- FaltNormalizedRothJet
section
namespace DotFaltReducedNorm
open MvPowerSeries DotFaltNormDegree
theorem normalized_taylor_nonzero {s : MvPowerSeries (Fin 2) ℚ} {J : Fin 2 →₀ ℕ}
    {b₁ b₂ : ℚ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hJ : coeff J s ≠ 0) :
    coeff J (rescale ![4*b₂^2,4*b₁^2] s) ≠ 0 := by
  have h (i : Fin 2) : (![4*b₂^2,4*b₁^2] : Fin 2 → ℚ) i ≠ 0 := by
    fin_cases i <;> simp [hb₁,hb₂]
  rw [coeff_rescale]
  exact mul_ne_zero (Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)) hJ
theorem normalized_branch_preserves_squares
    (φ : MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) ℚ)
    (u v : MvPowerSeries (Fin 2) ℚ) (f h : MvPolynomial (Fin 2) ℚ)
    (hu : u^2 = φ f) (hv : v^2 = φ h) (b₁ b₂ : ℚ) :
    let ρ := rescale (![4*b₂^2,4*b₁^2] : Fin 2 → ℚ)
    (ρ u)^2 = (ρ.comp φ) f ∧ (ρ v)^2 = (ρ.comp φ) h := by
  intro ρ
  exact ⟨(map_pow ρ u 2).symm.trans (congrArg ρ hu),
    (map_pow ρ v 2).symm.trans (congrArg ρ hv)⟩
end DotFaltReducedNorm
end

-- FaltRothActualChartRoot
section
namespace DotFaltRothActualChart
open DotFaltAffineCatalan DotFaltOverlap
open MvPowerSeries
noncomputable def rationalPoint (d : ℕ) (c a b : ℚ) (hab : b^2 = a^d+c) :
    Coord d c →+* ℚ :=
  mapChart (equation d c) (RingHom.id ℚ) a b (by
    simpa [equation, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hab)
noncomputable def pointJetMap {d : ℕ} {c a b : ℚ} (hab : b^2 = a^d+c) (i : Fin 2) :
    PowerSeries (Coord d c) →+* MvPowerSeries (Fin 2) ℚ :=
  (MvPowerSeries.rename (fun _ : Unit => i)).toRingHom.comp
    (PowerSeries.map (rationalPoint d c a b hab))
theorem pointJetMap_C {d : ℕ} {c a b : ℚ} (hab : b^2 = a^d+c) (i : Fin 2)
    (s : Coord d c) :
    pointJetMap hab i (PowerSeries.C s) = C (rationalPoint d c a b hab s) := by
  change MvPowerSeries.rename (fun _ : Unit => i)
    (PowerSeries.map (rationalPoint d c a b hab) (PowerSeries.C s)) = _
  rw [PowerSeries.map_C]
  exact MvPowerSeries.rename_C _ _
theorem pointJetMap_X {d : ℕ} {c a b : ℚ} (hab : b^2 = a^d+c) (i : Fin 2) :
    pointJetMap hab i PowerSeries.X = X i := by
  change MvPowerSeries.rename (fun _ : Unit => i)
    (PowerSeries.map (rationalPoint d c a b hab) PowerSeries.X) = _
  rw [PowerSeries.map_X]
  exact MvPowerSeries.rename_X _ ()
theorem pointJetMap_constant {d : ℕ} {c a b : ℚ} (hab : b^2 = a^d+c) (i : Fin 2)
    (s : PowerSeries (Coord d c)) :
    constantCoeff (pointJetMap hab i s) = rationalPoint d c a b hab s.constantCoeff := by
  change constantCoeff (MvPowerSeries.rename (fun _ : Unit => i)
    (PowerSeries.map (rationalPoint d c a b hab) s)) = _
  rw [constantCoeff_rename]
  exact MvPowerSeries.constantCoeff_map _ _
private theorem same_root (S T : MvPowerSeries (Fin 2) ℚ) {b : ℚ} (hb : b ≠ 0)
    (hS : constantCoeff S = b) (hT : constantCoeff T = b) (hST : S^2 = T^2) :
    S = T := by
  have hsum : S+T ≠ 0 := by
    intro H
    have HH := congrArg (constantCoeff (σ := Fin 2) (R := ℚ)) H
    simp only [map_add,map_zero,hS,hT] at HH
    apply hb
    linarith
  have hmul : (S-T)*(S+T) = 0 := by
    calc
      (S-T)*(S+T) = S^2-T^2 := by ring
      _ = 0 := sub_eq_zero.mpr hST
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum)
theorem normalized_root_eq_point_chart {d : ℕ} {c a b : ℚ}
    (hab : b^2 = a^d+c) (hb : b ≠ 0) (i : Fin 2)
    (S : MvPowerSeries (Fin 2) ℚ)
    (hS : S^2 = (C a+C (4*b^2)*X i)^d+C c)
    (hSb : constantCoeff S = b) :
    S = pointJetMap hab i (yJet d c) := by
  let F := pointJetMap hab i
  have Hx : F (xJet d c) = C a+C (4*b^2)*X i := by
    have h4 : rationalPoint d c a b hab (4 : Coord d c) = (4 : ℚ) :=
      map_ofNat (rationalPoint d c a b hab) 4
    have hx0 : rationalPoint d c a b hab (x (equation d c)) = a := by
      exact mapChart_x _ _ _ _ _
    have hy0 : rationalPoint d c a b hab (y (equation d c)) = b := by
      exact mapChart_y _ _ _ _ _
    simp only [F, xJet, map_add, map_mul, pointJetMap_C, pointJetMap_X, map_pow, hx0, hy0, h4]
  have Hy : constantCoeff (F (yJet d c)) = b := by
    rw [pointJetMap_constant]
    simp [yJet, rootJet_constant, rationalPoint, mapChart_y]
  have Hsq : (F (yJet d c))^2 = (C a+C (4*b^2)*X i)^d+C c := by
    have H := congrArg F (jet_relation d c)
    simpa only [map_pow,map_add,Hx,F,pointJetMap_C,rationalPoint,mapChart_k,RingHom.id_apply] using H
  exact same_root S (F (yJet d c)) hb hSb Hy (hS.trans Hsq.symm)
theorem point_chart_y_eq_C_mul_root {d : ℕ} {c a b : ℚ}
    (hab : b^2 = a^d+c) (i : Fin 2) :
    pointJetMap hab i (yJet d c) = C b * pointJetMap hab i (rootJet d c) := by
  simp [yJet, pointJetMap_C, rationalPoint, mapChart_y]
end DotFaltRothActualChart
end

-- FaltRothDisjointVariables
section
namespace DotFaltRothDisjointVariables
open MvPowerSeries
noncomputable def embed (k : Fin 2) (S : PowerSeries ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.rename (fun _ : Unit => k) S
private theorem unit_index (N : Unit →₀ ℕ) : Finsupp.single () (N ()) = N := by
  apply Finsupp.ext
  intro x
  cases x
  simp
theorem coeff_embed_single (k : Fin 2) (S : PowerSeries ℚ) (n : ℕ) :
    coeff (Finsupp.single k n) (embed k S) = PowerSeries.coeff n S := by
  let e : Unit ↪ Fin 2 := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  have H := coeff_embDomain_rename e S (Finsupp.single () n)
  rw [Finsupp.embDomain_single] at H
  change coeff (Finsupp.single k n) (embed k S) =
    coeff (Finsupp.single () n) S at H
  exact H
private theorem coeff_embed_zero_off (k l : Fin 2) (hkl : k ≠ l)
    (S : PowerSeries ℚ) {I : Fin 2 →₀ ℕ} (hI : I l ≠ 0) :
    coeff I (embed k S) = 0 := by
  apply coeff_rename_eq_zero
  rintro ⟨N,rfl⟩
  rw [← unit_index N,Finsupp.mapDomain_single] at hI
  exact hI (Finsupp.single_eq_of_ne hkl.symm)
theorem coeff_embed_mul (L R : PowerSeries ℚ) (i j : ℕ) :
    coeff (Finsupp.single 1 i + Finsupp.single 0 j) (embed 1 L * embed 0 R) =
      PowerSeries.coeff i L * PowerSeries.coeff j R := by
  classical
  let A : Fin 2 →₀ ℕ := Finsupp.single 1 i
  let B : Fin 2 →₀ ℕ := Finsupp.single 0 j
  change coeff (A+B) (embed 1 L * embed 0 R) = _
  rw [coeff_mul]
  refine (Finset.sum_eq_single (A,B) ?_ ?_).trans ?_
  · rintro ⟨P,Q⟩ hPQ hn
    have hsum : P+Q = A+B := Finset.mem_antidiagonal.mp hPQ
    by_cases hp : P 0 = 0
    · by_cases hq : Q 1 = 0
      · exfalso
        have hp1 := congrArg (fun I : Fin 2 →₀ ℕ => I 1) hsum
        have hq0 := congrArg (fun I : Fin 2 →₀ ℕ => I 0) hsum
        have hP : P = A := by
          ext l
          fin_cases l
          · simpa [A] using hp
          · simpa [A,B,Finsupp.add_apply,hq] using hp1
        have hQ : Q = B := by
          ext l
          fin_cases l
          · simpa [A,B,Finsupp.add_apply,hp] using hq0
          · simpa [B] using hq
        exact hn (Prod.ext hP hQ)
      · rw [coeff_embed_zero_off 0 1 (by decide) R hq,mul_zero]
    · rw [coeff_embed_zero_off 1 0 (by decide) L hp,zero_mul]
  · intro H
    exact (H (Finset.mem_antidiagonal.mpr rfl)).elim
  · change coeff (Finsupp.single 1 i) (embed 1 L) *
      coeff (Finsupp.single 0 j) (embed 0 R) = _
    rw [coeff_embed_single,coeff_embed_single]
end DotFaltRothDisjointVariables
end

-- FaltActualTensorJetSpecialized
section
namespace DotFaltActualTensorJet
open DotFaltAffineCatalan DotFaltOverlap DotFaltActualAntidiagonal
open scoped TensorProduct
noncomputable def specializedFactor (g : ℕ) (c : ℚ) (ev : Chart g c →ₐ[ℚ] ℚ)
    (slot : Fin 2) : Chart g c →ₐ[ℚ] MvPowerSeries (Fin 2) ℚ :=
  (MvPowerSeries.rename (fun _ : Unit => slot)).comp
    { toRingHom := (PowerSeries.map ev.toRingHom).comp (chartHom (2*g+1) c)
      commutes' := fun r => by
        change PowerSeries.map ev.toRingHom (chartHom (2*g+1) c (k (equation (2*g+1) c) r)) =
          algebraMap ℚ (PowerSeries ℚ) r
        rw [chartHom,mapChart_k,RingHom.comp_apply,PowerSeries.map_C,PowerSeries.algebraMap_apply]
        exact congrArg PowerSeries.C (ev.commutes r) }
noncomputable def specializedPair (g : ℕ) (c : ℚ) (evL evR : Chart g c →ₐ[ℚ] ℚ) :
    AffineProduct g c →ₐ[ℚ] MvPowerSeries (Fin 2) ℚ :=
  liftQ (specializedFactor g c evL 1) (specializedFactor g c evR 0)
noncomputable def rationalPairEvaluation (g : ℕ) (c : ℚ)
    (evL evR : Chart g c →ₐ[ℚ] ℚ) : AffineProduct g c →ₐ[ℚ] ℚ :=
  liftQ evL evR
theorem eval_mixed_eq_specialized_coeff (g : ℕ) (c : ℚ) (evL evR : Chart g c →ₐ[ℚ] ℚ)
    (s : AffineProduct g c) (i j : ℕ) :
    rationalPairEvaluation g c evL evR (PowerSeries.coeff j (rightJet g c
      (PowerSeries.coeff i (leftJet g c s)))) =
      MvPowerSeries.coeff (Finsupp.single 1 i + Finsupp.single 0 j) (specializedPair g c evL evR s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      have H : specializedPair g c evL evR (a ⊗ₜ[ℚ] b) =
        specializedFactor g c evL 1 a * specializedFactor g c evR 0 b :=
        liftQ_tmul (A := Chart g c) (B := Chart g c) _ _ a b
      rw [H]
      change _ = MvPowerSeries.coeff _ (DotFaltRothDisjointVariables.embed 1
        (PowerSeries.map evL.toRingHom (chartHom (2*g+1) c a)) *
        DotFaltRothDisjointVariables.embed 0 (PowerSeries.map evR.toRingHom (chartHom (2*g+1) c b)))
      rw [DotFaltRothDisjointVariables.coeff_embed_mul]
      exact eval_mixed_tmul g c a b i j evL evR
  | add a b ha hb => simpa only [map_add,ha,hb]
end DotFaltActualTensorJet
end

-- FaltActualChartTransferBound
section
open Polynomial
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
theorem pair_bound_of_chart_transfer (g A B m : ℕ) (c : K) (p q : K[X])
    (Q : PowerSeries (Localization.Away (chartJ (hyperW g c))))
    (h :
      let W := hyperW g c
      let J := (X*W).derivative
      curveV g c^(A+B+2*(g-1)*m) *
          affineToInfinityField g c (⟨p,q⟩ : ReducedAffine g c) =
        (-(curveScalars g c J))^m * (curveScalars g c W)^((g-1)*m) *
          (((-1 : CurveField g c)^B) * localizedChartToField W (Q.coeff m))) :
    2*p.natDegree ≤ A+B+2*(g-1)*m ∧
      (q = 0 ∨ 2*g+1+2*q.natDegree ≤ A+B+2*(g-1)*m) := by
  let W := hyperW g c
  let J := (X*W).derivative
  let D := (-J)^m * W^((g-1)*m) * ((-1 : K[X])^B)
  apply pair_bound_from_mapped_jet g (A+B+2*(g-1)*m) m c p q D Q
  change curveV g c^(A+B+2*(g-1)*m) *
      affineToInfinityField g c (⟨p,q⟩ : ReducedAffine g c) =
    curveScalars g c D * localizedChartToField W (Q.coeff m)
  rw [h]
  unfold D
  simp only [map_mul,map_pow,map_neg,map_one]
  ring
end DotFaltInfinityField
end

-- FaltActualSurvivingDegree
section
open Polynomial DotFaltActualInfinityJet
namespace DotFaltInfinityField
variable {K : Type*} [Field K] [CharZero K]
private theorem mapped_normalized_of_congr
    {R F I : Type*} [CommRing R] [CommRing F] (f : R →+* F)
    (T : Finset I) (b g m : ℕ) (a : I → R) (α : I → F) (r s : I → ℕ)
    (V W : PowerSeries R) (V' W' : PowerSeries F)
    (ha : ∀ t ∈ T, f (a t) = α t)
    (hV : PowerSeries.map f V = V') (hW : PowerSeries.map f W = W') :
    f ((normalizedNumerator T b a r s g V W).coeff m) =
      (normalizedNumerator T b α r s g V' W').coeff m := by
  rw [mapped_local_coefficient, hV, hW]
  apply congrArg (PowerSeries.coeff m)
  unfold normalizedNumerator
  apply Finset.sum_congr rfl
  intro t ht
  simp only [ha t ht]
private theorem map_one_add_chart_power {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (a : R) (U : PowerSeries R) (d : ℕ) :
    PowerSeries.map f (1+PowerSeries.C a*U^d) =
      1+PowerSeries.C (f a)*(PowerSeries.map f U)^d := by
  simp only [map_add,map_one,map_mul,PowerSeries.map_C,map_pow]
noncomputable def actualNormalizedAtField {I : Type*}
    (T : Finset I) (g A B : ℕ) (c : K) (α : I → K) (i j r s : I → ℕ)
    (U : PowerSeries (CurveField g c)) : PowerSeries (CurveField g c) :=
  normalizedNumerator T B
    (fun t => (curveV g c)^A*curveScalars g c (C (α t))*(curveU g c)⁻¹^(i t)*(curveY g c)^(j t))
      r s g (PowerSeries.C (-(curveV g c))+PowerSeries.X)
      (1+PowerSeries.C (curveScalars g c (C c))*U^(2*g+1))
private theorem exists_local_normalized_matches
    {I : Type*} (T : Finset I) (g A B m : ℕ) (c : K) (α : I → K)
    (i j r s : I → ℕ) (hA : ∀ t ∈ T, 2*i t+(2*g+1)*j t ≤ A) :
    ∃ U : PowerSeries (CurveField g c),
      ∃ Q : PowerSeries (Localization.Away (chartJ (hyperW g c))),
        U.constantCoeff = curveU g c ∧
        (PowerSeries.C (-(curveV g c))+PowerSeries.X)^2 =
            U*(1+PowerSeries.C (curveScalars g c (C c))*U^(2*g+1)) ∧
        localizedChartToField (hyperW g c) (Q.coeff m) =
          (actualNormalizedAtField T g A B c α i j r s U).coeff m := by
  let W := hyperW g c
  let S := Localization.Away (chartJ W)
  let f := algebraMap (InfinityRing W) S
  let L := localizedChartToField W
  let u := curveU g c
  let v := curveV g c
  let y := curveY g c
  let cF := curveScalars g c (C c)
  obtain ⟨U,hU,hV⟩ := mapped_actual_local_implicit_series g c
  have hV' : (PowerSeries.C (-v)+PowerSeries.X)^2 =
      PowerSeries.map L U * (1+PowerSeries.C cF*(PowerSeries.map L U)^(2*g+1)) := by
    unfold cF
    rw [curveScalars_C]
    exact hV
  let a : I → S := fun t => f (fixedChartMonomial g A (i t) (j t) c (α t))
  let V : PowerSeries S := PowerSeries.C (-(f (chartRingV W)))+PowerSeries.X
  let WS : PowerSeries S := 1+PowerSeries.C (f (chartRingConst W c))*U^(2*g+1)
  let Q := normalizedNumerator T B a r s g V WS
  have hLv : L (f (chartRingV W)) = v := by
    change localizedChartToField W (algebraMap (InfinityRing W) S (chartRingV W)) = _
    rw [localizedChartToField_on_base]
    exact QuadraticAlgebra.ext (map_zero _) (map_one _)
  have hLc : L (f (chartRingConst W c)) = cF := by
    change localizedChartToField W (algebraMap (InfinityRing W) S (algebraMap K[X] _ (C c))) = _
    rw [localizedChartToField_on_base]
    exact chartToField_scalar g c (C c)
  have hVS : PowerSeries.map L V = PowerSeries.C (-v)+PowerSeries.X := by
    unfold V
    rw [map_add,PowerSeries.map_X,PowerSeries.map_C,map_neg,hLv]
  have hWS : PowerSeries.map L WS = 1+PowerSeries.C cF*(PowerSeries.map L U)^(2*g+1) := by
    change PowerSeries.map L (1+PowerSeries.C (f (chartRingConst W c))*U^(2*g+1)) = _
    exact (map_one_add_chart_power L (f (chartRingConst W c)) U (2*g+1)).trans
      (congrArg (fun a₀ => 1+PowerSeries.C a₀*(PowerSeries.map L U)^(2*g+1)) hLc)
  let αF : I → CurveField g c :=
    fun t => v^A*curveScalars g c (C (α t))*u⁻¹^(i t)*y^(j t)
  have hα (t : I) (ht : t ∈ T) : L (a t) = αF t := by
    change localizedChartToField W (algebraMap (InfinityRing W) S
      (fixedChartMonomial g A (i t) (j t) c (α t))) = _
    rw [localizedChartToField_on_base]
    exact fixedChartMonomial_eq g A (i t) (j t) c (α t) (hA t ht)
  have hQN := mapped_normalized_of_congr L T B g m a αF r s V WS
    (PowerSeries.C (-v)+PowerSeries.X) (1+PowerSeries.C cF*(PowerSeries.map L U)^(2*g+1))
    hα hVS hWS
  exact ⟨PowerSeries.map L U, Q, hU, hV', hQN⟩
theorem actual_surviving_affine_degree
    {I : Type*} (T : Finset I) (g A B m : ℕ) (hg : 1 ≤ g) (c : K)
    (α : I → K) (i j r s : I → ℕ) (p q : K[X])
    (hA : ∀ t ∈ T, 2*i t+(2*g+1)*j t ≤ A)
    (hB : ∀ t ∈ T, 2*r t+(2*g+1)*s t ≤ B)
    (hvanish : PowerSeries.X^m ∣ actualAffineNumeratorAtReciprocalField T g c α i j r s)
    (hrow : (actualAffineNumeratorAtReciprocalField T g c α i j r s).coeff m =
      (-(2*curveY g c))^m * affineToInfinityField g c (⟨p,q⟩ : ReducedAffine g c)) :
    2*p.natDegree ≤ A+B+2*(g-1)*m ∧
      (q = 0 ∨ 2*g+1+2*q.natDegree ≤ A+B+2*(g-1)*m) := by
  let u := curveU g c
  let v := curveV g c
  let y := curveY g c
  let cF := curveScalars g c (C c)
  obtain ⟨U,Q,hU,hV',hQN⟩ := exists_local_normalized_matches T g A B m c α i j r s hA
  let N := actualNormalizedAtField T g A B c α i j r s U
  have hyc : y^2 = (u⁻¹)^(2*g+1)+cF := by
    unfold cF
    rw [curveScalars_C]
    exact curveY_sq g c
  have hJ : (X*(1+C cF*X^(2*g+1)) : (CurveField g c)[X]).derivative.eval u ≠ 0 := by
    rw [← curveScalars_J g c]
    exact curveScalars_J_ne_zero g c
  have hs := reciprocal_numerator_surviving T g A B m hg cF u v y
    (curveU_ne_zero g c) (curveY_ne_zero g c) (curveV_from_Y g c) hyc
    U hU hV' (curveV_sq_as_curve g c) hJ
    (fun t => curveScalars g c (C (α t))) i j r s hB hvanish
  dsimp only at hs
  dsimp only [actualAffineNumeratorAtReciprocalField] at hrow
  dsimp only [actualNormalizedAtField] at hQN
  rw [hrow, ← hQN, ← curveScalars_W g c, ← curveScalars_J g c] at hs
  have h2y : -(2*y) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (curveY_ne_zero g c))
  rw [mul_comm ((-(2*y))^m), mul_div_cancel_right₀ _ (pow_ne_zero _ h2y)] at hs
  exact pair_bound_of_chart_transfer g A B m c p q Q hs
end DotFaltInfinityField
end

-- FaltActualJetCutoff
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
variable {I : Type*}
theorem actualJetRow_cutoff_eq (g m m' n : ℕ) (c : ℚ)
    (hn : n ≤ m) (hn' : n ≤ m') (i j r s : I → ℕ) (α : I →₀ ℚ) :
    actualJetRow (2*g+1) m c i j r s n α =
      actualJetRow (2*g+1) m' c i j r s n α := by
  let d := 2*g+1
  let f := DotFaltInfinityField.affineToInfinityField g c
  let x := rationalJetX d c
  let y := rationalJetY d c
  let a := fun t => (⟨C (α t),0⟩ : RationalJetRing d c)
  let N := finiteAffineNumerator d m x y α.support a i j r s
  let N' := finiteAffineNumerator d m' x y α.support a i j r s
  have hm := finiteAffineNumerator_coeff_map f d m n x y hn α.support a i j r s
  have hm' := finiteAffineNumerator_coeff_map f d m' n x y hn' α.support a i j r s
  have he : N.coeff n = N'.coeff n :=
    DotFaltInfinityField.affineToInfinityField_injective g c (hm.trans hm'.symm)
  rw [actualJetRow_eq_finite_coeff,actualJetRow_eq_finite_coeff]
  exact Prod.ext (congrArg QuadraticAlgebra.re he) (congrArg QuadraticAlgebra.im he)
theorem actualLowerKernels_cutoff_eq (g m m' n : ℕ) (c : ℚ)
    (hn : n ≤ m) (hn' : n ≤ m') (i j r s : I → ℕ) :
    actualLowerKernels (2*g+1) m c i j r s n =
      actualLowerKernels (2*g+1) m' c i j r s n := by
  ext α
  rw [mem_actualLowerKernels_iff,mem_actualLowerKernels_iff]
  constructor <;> intro h t ht
  · rw [← actualJetRow_cutoff_eq g m m' t c (ht.le.trans hn) (ht.le.trans hn')]
    exact h t ht
  · rw [actualJetRow_cutoff_eq g m m' t c (ht.le.trans hn) (ht.le.trans hn')]
    exact h t ht
theorem actualJetRow_mem_scaleRange_of_le {F : Type*} [Field F] [CharZero F]
    (g m n : ℕ) (c : ℚ) (hc : c ≠ 0) (hn : n ≤ m)
    (f : A (affine g c) →+* F) (hf : Function.Injective f)
    (hy : f (y (affine g c)) ≠ 0)
    (hJ : f ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    (i j r s : I → ℕ) (α : actualLowerKernels (2*g+1) m c i j r s n) :
    actualJetRow (2*g+1) m c i j r s n α.val ∈
      LinearMap.range (pairMul g c (scaleElement g n c)) := by
  have hα : α.val ∈ actualLowerKernels (2*g+1) n c i j r s n := by
    rw [actualLowerKernels_cutoff_eq g n m n c le_rfl hn i j r s]
    exact α.property
  have he := actualJetRow_mem_scaleRange g n c hc f hf hy hJ i j r s ⟨α.val,hα⟩
  change actualJetRow (2*g+1) n c i j r s n α.val ∈ _ at he
  rwa [actualJetRow_cutoff_eq g n m n c le_rfl hn i j r s α.val] at he
end DotFaltActualInfinityJet
end

-- FaltActualJetRankAdapter
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltAuxiliarySection
variable {I : Type*} [Module.Finite ℚ (I →₀ ℚ)]
theorem diagonalLowerKernels_succ (g n : ℕ) (c : ℚ)
    (i j r s : I → ℕ) :
    ((LinearMap.ker ((actualJetRow (2*g+1) n c i j r s n).comp
      (actualLowerKernels (2*g+1) n c i j r s n).subtype)).map
      (actualLowerKernels (2*g+1) n c i j r s n).subtype) =
      actualLowerKernels (2*g+1) (n+1) c i j r s (n+1) := by
  rw [actualLowerKernels_succ]
  ext α
  rw [mem_actualLowerKernels_iff,mem_actualLowerKernels_iff]
  constructor <;> intro h t ht
  · have hl : t ≤ n := by omega
    rw [← actualJetRow_cutoff_eq g n (n+1) t c hl (by omega) i j r s α]
    exact h t ht
  · have hl : t ≤ n := by omega
    rw [actualJetRow_cutoff_eq g n (n+1) t c hl (by omega) i j r s α]
    exact h t ht
theorem actual_jet_codimension_of_pair_bounds
    (g m : ℕ) (c : ℚ) (i j r s : I → ℕ)
    (b : ℕ → ℕ) (hb : ∀ k, 2*g ≤ b k+1)
    (hRange : ∀ k (t : actualLowerKernels (2*g+1) k c i j r s k),
      actualJetRow (2*g+1) k c i j r s k t.val ∈
        LinearMap.range (pairMul g c (scaleElement g k c)))
    (hBounds : ∀ k (t : actualLowerKernels (2*g+1) k c i j r s k),
      let pq := normalizedActualRow g k c i j r s (hRange k) t
      2*pq.1.natDegree ≤ b k ∧ (pq.2 = 0 ∨ 2*g+1+2*pq.2.natDegree ≤ b k)) :
    Module.finrank ℚ (I →₀ ℚ) ≤
      Module.finrank ℚ (actualLowerKernels (2*g+1) m c i j r s m) +
        ∑ k ∈ Finset.range m, (b k+1-g) := by
  let F : ℕ → Submodule ℚ (I →₀ ℚ) :=
    fun k => actualLowerKernels (2*g+1) k c i j r s k
  let N : (k : ℕ) → F k →ₗ[ℚ] PolynomialPair :=
    fun k => normalizedActualRow g k c i j r s (hRange k)
  let p : (k : ℕ) → F k →ₗ[ℚ] ℚ[X] :=
    fun k => (LinearMap.fst ℚ ℚ[X] ℚ[X]).comp (N k)
  let q : (k : ℕ) → F k →ₗ[ℚ] ℚ[X] :=
    fun k => (LinearMap.snd ℚ ℚ[X] ℚ[X]).comp (N k)
  apply jet_codimension_of_weighted_pairs g m b hb F (by rfl) p q
  · intro k t
    obtain ⟨hp,hq⟩ := hBounds k t
    change 2*(p k t).natDegree ≤ b k at hp
    change q k t = 0 ∨ 2*g+1+2*(q k t).natDegree ≤ b k at hq
    constructor
    · intro z hz
      have h := (even_slot (b k) (p k t).natDegree).2 hp
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h hz)
    · rcases hq with hq|hq
      · rw [hq]; exact (truncatedPolys _).zero_mem
      · intro z hz
        have h := (odd_slot g (b k) (q k t).natDegree).2 (by omega)
        exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h hz)
  · intro k
    have he : (p k).prod (q k) = N k := by
      apply LinearMap.ext
      intro t
      rfl
    rw [he]
    change ((LinearMap.ker (normalizedActualRow g k c i j r s (hRange k))).map
      (actualLowerKernels (2*g+1) k c i j r s k).subtype) = F (k+1)
    rw [normalizedActualRow_ker]
    exact diagonalLowerKernels_succ g k c i j r s
end DotFaltActualInfinityJet
end

-- FaltActualJetMargin
section
open scoped BigOperators
namespace DotFaltAuxiliarySection
theorem actual_jet_budget_lt_columns
    (g d₁ d₂ m : ℕ) (hg : 1 ≤ g)
    (hA : 2*g ≤ d₁+m+1) (hB : 2*g ≤ d₂+m+1)
    (hmargin : (0:ℤ) < ((d₁:ℤ)+1-(g:ℤ))*((d₂:ℤ)+1-(g:ℤ))-(g:ℤ)*(m:ℤ)^2) :
    (∑ k ∈ Finset.range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g)) <
      Fintype.card (NumeratorColumn g (d₁+m) (d₂+m)) := by
  rw [numerator_column_count g (d₁+m) (d₂+m) hA hB]
  have hh := numerator_minus_jet_budget (d₁:ℤ) (d₂:ℤ) (g:ℤ) m
  have hcast (k : ℕ) :
      ((d₁+m+(d₂+m)+2*(g-1)*k+1-g : ℕ) : ℤ) =
        (d₁:ℤ)+(d₂:ℤ)+2*(m:ℤ)+1-(g:ℤ)+(2*(g:ℤ)-2)*(k:ℤ) := by
    rw [Int.natCast_sub (show g ≤ d₁+m+(d₂+m)+2*(g-1)*k+1 by omega)]
    push_cast [Int.natCast_sub hg]
    ring
  have hA' : g ≤ d₁+m+1 := by omega
  have hB' : g ≤ d₂+m+1 := by omega
  have hsum (k : ℕ) :
      (((d₁+m+(d₂+m)+2*(g-1)*k+1-g : ℕ) : ℤ)) =
        (d₁:ℤ)+(d₂:ℤ)+2*(m:ℤ)+1-(g:ℤ)+(2*(g:ℤ)-2)*(k:ℤ) := hcast k
  have hc :
      ((∑ k ∈ Finset.range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g) : ℕ) : ℤ) =
        ∑ k ∈ Finset.range m, ((d₁:ℤ)+(d₂:ℤ)+2*(m:ℤ)+1-(g:ℤ)+(2*(g:ℤ)-2)*(k:ℤ)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun k _ => hsum k)
  have hprod :
      (((d₁+m+1-g)*(d₂+m+1-g) : ℕ) : ℤ) =
        ((d₁:ℤ)+m+1-g)*((d₂:ℤ)+m+1-g) := by
    push_cast [Int.natCast_sub hA', Int.natCast_sub hB']
    rfl
  exact_mod_cast (show
      ((∑ k ∈ Finset.range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g) : ℕ) : ℤ) <
        (((d₁+m+1-g)*(d₂+m+1-g) : ℕ) : ℤ) by
    rw [hc,hprod]
    linarith)
end DotFaltAuxiliarySection
end

-- FaltActualJetEndToEnd
section
open Polynomial Matrix DotFaltActualInfinityJet DotFaltInfinityField
open scoped BigOperators
namespace DotFaltAuxiliarySection
variable {I : Type*} [Fintype I]
theorem actual_int_jet_rank (g A B m : ℕ) (c : ℤ) (hc : c ≠ 0) (hg : 1 ≤ g)
    (hb : 2*g ≤ A+B+1) (i j r s : I → ℕ)
    (hA : ∀ t, 2*i t+(2*g+1)*j t ≤ A)
    (hB : ∀ t, 2*r t+(2*g+1)*s t ≤ B) :
    Fintype.card I ≤
      Module.finrank ℚ (actualLowerKernels (2*g+1) m (c:ℚ) i j r s m) +
        (∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)) := by
  let C : ℚ := c
  have hC : C ≠ 0 := by
    change (c:ℚ) ≠ 0
    exact_mod_cast hc
  let f := actualAffineChartToField g C
  let hRange := fun k (t : actualLowerKernels (2*g+1) k C i j r s k) =>
    actualJetRow_mem_scaleRange g k C hC f (actualAffineChartToField_injective g C)
      (actualAffineChartToField_y_nonzero g C) (actualAffineChartToField_J_nonzero g C) i j r s t
  have hd := actual_jet_codimension_of_pair_bounds g m C i j r s
    (fun k => A+B+2*(g-1)*k) (fun k => by omega) hRange
    (fun k t => by
      let pq := normalizedActualRow g k C i j r s (hRange k) t
      exact actual_surviving_affine_degree t.val.support g A B k hg C t.val i j r s pq.1 pq.2
        (fun a _ => hA a) (fun a _ => hB a)
        (actualLowerKernels_exact_vanishing g k C i j r s t)
        (normalizedActualRow_exact_field g k C i j r s (hRange k) t))
  simpa only [C, Module.finrank_finsupp_self] using hd
end DotFaltAuxiliarySection
end

-- FaltJetHeightBound
section
open Finset Polynomial
namespace DotFaltAuxiliarySection
theorem catalan_le_exponential (n : ℕ) : catalan n ≤ 4^n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self ..).trans (Nat.centralBinom_le_four_pow n)
private theorem half_geom_sum_le (m : ℕ) :
    (∑ n ∈ range m, (1/2 : ℚ)^n) ≤ 2 := by
  have h : (∑ n ∈ range m, (1/2 : ℚ)^n) + 2*(1/2 : ℚ)^m = 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; linarith
  have hpos : 0 ≤ (1/2 : ℚ)^m := by positivity
  linarith
theorem catalan_root_truncation_bound (m : ℕ) (u : ℚ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    1 + 2*(∑ n ∈ range m, (catalan n : ℚ)*u^(n+1)) ≤ 3/2 := by
  have hterm (n : ℕ) : (catalan n : ℚ)*u^(n+1) ≤ (1/8)*(1/2)^n := by
    have hcat : (catalan n : ℚ) ≤ (4:ℚ)^n := by exact_mod_cast catalan_le_exponential n
    have hpow : u^(n+1) ≤ (1/8:ℚ)^(n+1) := pow_le_pow_left₀ hu hu' _
    calc
      _ ≤ (4:ℚ)^n * (1/8:ℚ)^(n+1) :=
        mul_le_mul hcat hpow (by positivity) (by positivity)
      _ = _ := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num; ring
  have hs := sum_le_sum fun n (_ : n ∈ range m) => hterm n
  rw [← mul_sum] at hs
  have hgeom := half_geom_sum_le m
  linarith
theorem coefficient_le_fixed_radius_majorant (P : ℚ[X]) (hP : ∀ n, 0 ≤ P.coeff n)
    (ρ H : ℚ) (hρ : 0 < ρ) (hH : 0 ≤ H) (he : P.eval ρ ≤ H) (k : ℕ) :
    P.coeff k ≤ H * ρ⁻¹^k := by
  by_cases hk : k ∈ P.support
  · have ht : P.coeff k * ρ^k ≤ ∑ i ∈ P.support, P.coeff i * ρ^i := by
      exact single_le_sum (fun i _ => mul_nonneg (hP i) (pow_nonneg hρ.le _)) hk
    have hev : (∑ i ∈ P.support, P.coeff i * ρ^i) = P.eval ρ := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum]
    have hd : 0 < ρ^k := pow_pos hρ _
    have hdiv : P.coeff k ≤ H / ρ^k := (le_div_iff₀ hd).2
      (ht.trans (by rw [hev]; exact he))
    simpa [div_eq_mul_inv, inv_pow] using hdiv
  · have hz : P.coeff k = 0 := by simpa using hk
    rw [hz]
    positivity
section Majorant
variable {R : Type*} [Semiring R]
def JetMajorizes (size : R → ℚ) (P : R[X]) (Q : ℚ[X]) : Prop :=
  ∀ n, size (P.coeff n) ≤ Q.coeff n
theorem jetMajorizes_mul
    (size : R → ℚ) (h0 : size 0 = 0)
    (hn : ∀ x, 0 ≤ size x)
    (ha : ∀ x y, size (x+y) ≤ size x + size y)
    (hm : ∀ x y, size (x*y) ≤ size x * size y)
    {P₁ P₂ : R[X]} {Q₁ Q₂ : ℚ[X]}
    (h₁ : JetMajorizes size P₁ Q₁) (h₂ : JetMajorizes size P₂ Q₂) :
    JetMajorizes size (P₁*P₂) (Q₁*Q₂) := by
  have hsum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → R) :
      size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (ha _ _).trans (add_le_add_right ih _)
  intro k
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply (hsum _ _).trans
  apply sum_le_sum
  intro p _
  exact (hm _ _).trans (mul_le_mul (h₁ p.1) (h₂ p.2)
    (hn _) ((hn _).trans (h₁ p.1)))
theorem coefficient_height_from_majorant
    (size : R → ℚ) (hn : ∀ x, 0 ≤ size x) {P : R[X]} {Q : ℚ[X]}
    (h : JetMajorizes size P Q) (ρ H : ℚ) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (he : Q.eval ρ ≤ H) (k : ℕ) :
    size (P.coeff k) ≤ H * ρ⁻¹^k :=
  (h k).trans (coefficient_le_fixed_radius_majorant Q
    (fun n => (hn _).trans (h n)) ρ H hρ hH he k)
end Majorant
end DotFaltAuxiliarySection
end

-- FaltReducedJetSize
section
open Polynomial
namespace DotFaltAuxiliarySection
section Quadratic
variable {R : Type*} [CommRing R]
def quadraticJetSize (a : R) (size : R → ℚ) (w : ℚ)
    (z : QuadraticAlgebra R a 0) : ℚ :=
  size z.re + w * size z.im
variable (a : R) (size : R → ℚ) (w : ℚ)
theorem quadraticJetSize_zero (h0 : size 0 = 0) :
    quadraticJetSize a size w 0 = 0 := by
  simp [quadraticJetSize, h0]
theorem quadraticJetSize_nonneg (hn : ∀ x, 0 ≤ size x)
    (hw : 0 ≤ w) (z : QuadraticAlgebra R a 0) :
    0 ≤ quadraticJetSize a size w z := add_nonneg (hn _) (mul_nonneg hw (hn _))
theorem quadraticJetSize_add (ha : ∀ x y, size (x+y) ≤ size x+size y)
    (hw : 0 ≤ w) (z t : QuadraticAlgebra R a 0) :
    quadraticJetSize a size w (z+t) ≤
      quadraticJetSize a size w z + quadraticJetSize a size w t := by
  simp only [quadraticJetSize, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  calc
    _ ≤ (size z.re+size t.re)+w*(size z.im+size t.im) := add_le_add (ha _ _) (mul_le_mul_of_nonneg_left (ha _ _) hw)
    _ = _ := by ring
theorem quadraticJetSize_mul (hn : ∀ x, 0 ≤ size x)
    (ha : ∀ x y, size (x+y) ≤ size x+size y)
    (hm : ∀ x y, size (x*y) ≤ size x*size y)
    (hw : 0 ≤ w) (hA : size a ≤ w^2) (z t : QuadraticAlgebra R a 0) :
    quadraticJetSize a size w (z*t) ≤
      quadraticJetSize a size w z * quadraticJetSize a size w t := by
  have hreal : size (z.re*t.re + a*(z.im*t.im)) ≤
      size z.re*size t.re + w^2*(size z.im*size t.im) := by
    apply (ha _ _).trans
    apply add_le_add (hm _ _)
    apply (hm _ _).trans
    exact mul_le_mul hA (hm _ _) (hn _) (sq_nonneg _)
  have himag : size (z.re*t.im + z.im*t.re) ≤
      size z.re*size t.im + size z.im*size t.re :=
    (ha _ _).trans (add_le_add (hm _ _) (hm _ _))
  simp only [quadraticJetSize, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    zero_mul, add_zero]
  calc
    _ ≤ (size z.re*size t.re + w^2*(size z.im*size t.im)) +
      w*(size z.re*size t.im + size z.im*size t.re) := by
      apply add_le_add
      · simpa only [mul_assoc] using hreal
      · apply mul_le_mul_of_nonneg_left _ hw
        exact himag
    _ = _ := by ring
theorem reduced_jetMajorizes_mul
    (h0 : size 0 = 0) (hn : ∀ x, 0 ≤ size x)
    (ha : ∀ x y, size (x+y) ≤ size x+size y)
    (hm : ∀ x y, size (x*y) ≤ size x*size y)
    (hw : 0 ≤ w) (hA : size a ≤ w^2)
    {P₁ P₂ : (QuadraticAlgebra R a 0)[X]} {Q₁ Q₂ : ℚ[X]}
    (h₁ : JetMajorizes (quadraticJetSize a size w) P₁ Q₁)
    (h₂ : JetMajorizes (quadraticJetSize a size w) P₂ Q₂) :
    JetMajorizes (quadraticJetSize a size w) (P₁*P₂) (Q₁*Q₂) :=
  jetMajorizes_mul _ (quadraticJetSize_zero a size w h0)
    (quadraticJetSize_nonneg a size w hn hw) (quadraticJetSize_add a size w ha hw)
    (quadraticJetSize_mul a size w hn ha hm hw hA) h₁ h₂
end Quadratic
section IntegerPolynomials
noncomputable def absCoeffMajorant (p : ℤ[X]) : ℚ[X] :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun n : ℤ => |(n : ℚ)|) (by simp) p.coeff)
@[simp] theorem absCoeffMajorant_coeff (p : ℤ[X]) (n : ℕ) :
    (absCoeffMajorant p).coeff n = |(p.coeff n : ℚ)| := by
  rfl
noncomputable def polynomialJetSize (p : ℤ[X]) : ℚ :=
  (absCoeffMajorant p).eval 1
private theorem eval_one_le_of_coeff_le {p q : ℚ[X]}
    (h : ∀ n, p.coeff n ≤ q.coeff n) : p.eval 1 ≤ q.eval 1 := by
  let n := max p.natDegree q.natDegree + 1
  rw [Polynomial.eval_eq_sum_range' (n := n) (by dsimp [n]; omega) 1,
    Polynomial.eval_eq_sum_range' (n := n) (by dsimp [n]; omega) 1]
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)
theorem polynomialJetSize_zero : polynomialJetSize 0 = 0 := by
  have h : absCoeffMajorant 0 = 0 := by ext n; simp
  rw [polynomialJetSize, h]; simp
theorem polynomialJetSize_nonneg (p : ℤ[X]) : 0 ≤ polynomialJetSize p := by
  have h : (0 : ℚ[X]).eval 1 ≤ (absCoeffMajorant p).eval 1 := by
    apply eval_one_le_of_coeff_le
    intro n
    simp
  simpa [polynomialJetSize] using h
theorem polynomialJetSize_add (p q : ℤ[X]) :
    polynomialJetSize (p+q) ≤ polynomialJetSize p + polynomialJetSize q := by
  have h : (absCoeffMajorant (p+q)).eval 1 ≤
      (absCoeffMajorant p + absCoeffMajorant q).eval 1 := by
    apply eval_one_le_of_coeff_le
    intro n
    simpa only [absCoeffMajorant_coeff, coeff_add, Int.cast_add] using
      abs_add_le (p.coeff n : ℚ) (q.coeff n : ℚ)
  simpa [polynomialJetSize] using h
theorem polynomialJetSize_mul (p q : ℤ[X]) :
    polynomialJetSize (p*q) ≤ polynomialJetSize p * polynomialJetSize q := by
  have h : (absCoeffMajorant (p*q)).eval 1 ≤
      (absCoeffMajorant p * absCoeffMajorant q).eval 1 := by
    apply eval_one_le_of_coeff_le
    intro n
    have he : JetMajorizes (fun z : ℤ => |(z : ℚ)|) (p*q)
        (absCoeffMajorant p * absCoeffMajorant q) :=
      jetMajorizes_mul _ (by simp) (by intro; positivity)
        (by intro z t; simpa only [Int.cast_add] using abs_add_le (z : ℚ) (t : ℚ))
        (by intro z t; simp [abs_mul])
        (by intro; simp) (by intro; simp)
    simpa using he n
  simpa [polynomialJetSize] using h
theorem polynomialJetSize_C (z : ℤ) : polynomialJetSize (C z) = |(z : ℚ)| := by
  have h : absCoeffMajorant (C z) = C |(z : ℚ)| := by
    ext n
    by_cases hn : n = 0
    · subst n; simp
    · rw [absCoeffMajorant_coeff, coeff_C_of_ne_zero hn, coeff_C_of_ne_zero hn]; simp
  rw [polynomialJetSize, h]; simp
theorem polynomialJetSize_X_pow (d : ℕ) : polynomialJetSize (X^d) = 1 := by
  have h : absCoeffMajorant ((X : ℤ[X])^d) = (X : ℚ[X])^d := by
    ext n
    by_cases hn : n = d <;> simp [coeff_X_pow, hn]
  rw [polynomialJetSize, h]; simp
theorem reduced_curve_jetMajorizes_mul (d : ℕ) (c : ℤ)
    {P Q : (QuadraticAlgebra ℤ[X] (X^d+C c) 0)[X]} {U V : ℚ[X]}
    (hP : JetMajorizes (quadraticJetSize (X^d+C c) polynomialJetSize
      (1+|(c : ℚ)|)) P U)
    (hQ : JetMajorizes (quadraticJetSize (X^d+C c) polynomialJetSize
      (1+|(c : ℚ)|)) Q V) :
    JetMajorizes (quadraticJetSize (X^d+C c) polynomialJetSize
      (1+|(c : ℚ)|)) (P*Q) (U*V) := by
  apply reduced_jetMajorizes_mul _ _ _ polynomialJetSize_zero
    polynomialJetSize_nonneg polynomialJetSize_add polynomialJetSize_mul
    (by positivity) _ hP hQ
  calc
    _ ≤ polynomialJetSize ((X : ℤ[X])^d) + polynomialJetSize (C c) :=
      polynomialJetSize_add _ _
    _ = 1+|(c : ℚ)| := by rw [polynomialJetSize_X_pow, polynomialJetSize_C]
    _ ≤ (1+|(c : ℚ)|)^2 := by
      nlinarith [abs_nonneg (c : ℚ), sq_nonneg (|(c : ℚ)|)]
end IntegerPolynomials
end DotFaltAuxiliarySection
end
