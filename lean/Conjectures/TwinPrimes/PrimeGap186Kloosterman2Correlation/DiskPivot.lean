import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.RadiusDefs

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DiskPivot.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Simultaneous reduction at a Gauss radius

The integral pivot basis is adapted from the private pivot argument in the
community module `Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred`.
We use it to reduce several endomorphisms on the same lattice.
-/

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DifferentialIrred.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix Polynomial

private lemma exists_valSubring_pivot_basis {p n d : ℕ} [Fact p.Prime] {r_b : PosReal}
    (W : Submodule (FractionRing (TateDisk p r_b)) (Fin n → FractionRing (TateDisk p r_b)))
    (hdim : Module.finrank (FractionRing (TateDisk p r_b)) W = d) :
    ∃ (I : Fin d → Fin n) (Wmat : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p r_b))),
      (∀ c : Fin d, (fun i => Wmat i c) ∈ W) ∧
      Wmat.submatrix I id = 1 ∧
      (∀ v ∈ W, v = Wmat *ᵥ (v ∘ I)) ∧
      (∀ i c, Wmat i c ∈ tateFracValSubring p r_b) := by
  classical
  let Fb := FractionRing (TateDisk p r_b)
  let ιb := algebraMap (TateDisk p r_b) Fb
  obtain ⟨I₀, M₀, hM₀cols, hM₀sub, _⟩ := exists_pivot_basis_matrix W hdim
  have hclear : ∀ c : Fin d, ∃ (den : TateDisk p r_b) (num : Fin n → TateDisk p r_b),
      den ≠ 0 ∧ ∀ i : Fin n, M₀ i c = ιb (num i) / ιb den := by
    intro c
    have hent : ∀ i : Fin n, ∃ a b : TateDisk p r_b, b ≠ 0 ∧ M₀ i c = ιb a / ιb b := fun i => by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := TateDisk p r_b) (M₀ i c)
      exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hab.symm⟩
    let den : TateDisk p r_b := ∏ i : Fin n, (hent i).choose_spec.choose
    have hden0 : den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      (hent i).choose_spec.choose_spec.1
    let num : Fin n → TateDisk p r_b := fun i =>
      (hent i).choose * ∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose
    refine ⟨den, num, hden0, fun i => ?_⟩
    have hi := (hent i).choose_spec.choose_spec.2
    have hden_split : den = (hent i).choose_spec.choose *
        ∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose :=
      (Finset.mul_prod_erase Finset.univ (fun j => (hent j).choose_spec.choose)
        (Finset.mem_univ i)).symm
    have hprod0 : ιb (∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (Finset.prod_ne_zero_iff.mpr fun j _ => (hent j).choose_spec.choose_spec.1)
    rw [hi, hden_split, map_mul, map_mul, mul_div_mul_right _ _ hprod0]
  let V : Matrix (Fin n) (Fin d) (TateDisk p r_b) := fun i c => (hclear c).choose_spec.choose i
  let Vf : Matrix (Fin n) (Fin d) Fb := V.map ιb
  have hV_cols : ∀ c : Fin d, (fun i => Vf i c) ∈ W := fun c => by
    have hden := (hclear c).choose_spec.choose_spec.1
    have hdenF : ιb (hclear c).choose ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden
    have heq : (fun i => Vf i c) = ιb (hclear c).choose • (fun i => M₀ i c) := by
      ext i; simp only [Vf, Pi.smul_apply, smul_eq_mul,
        (hclear c).choose_spec.choose_spec.2 i, V]
      exact (mul_div_cancel₀ _ hdenF).symm
    rw [heq]; exact W.smul_mem _ (hM₀cols c)
  have hVI₀_ne : (V.submatrix I₀ id).det ≠ 0 := by
    have hrel : Vf.submatrix I₀ id = Matrix.diagonal (fun c => ιb (hclear c).choose) := by
      ext a c
      have hdenF : ιb (hclear c).choose ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hclear c).choose_spec.choose_spec.1
      have hsub := congr_fun (congr_fun hM₀sub a) c
      simp only [Matrix.submatrix_apply, id_eq, Vf, Matrix.map_apply, Matrix.diagonal_apply,
        Matrix.one_apply] at hsub ⊢
      have h1 : ιb (V (I₀ a) c) = ιb (hclear c).choose * M₀ (I₀ a) c := by
        rw [(hclear c).choose_spec.choose_spec.2 (I₀ a), mul_div_cancel₀ _ hdenF]
      rw [h1, hsub]; split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    have hdetF : ιb (V.submatrix I₀ id).det = ∏ c : Fin d, ιb (hclear c).choose := by
      rw [RingHom.map_det ιb (V.submatrix I₀ id)]
      change ((V.submatrix I₀ id).map ιb).det = _
      have hm : (V.submatrix I₀ id).map ιb = Vf.submatrix I₀ id := by ext a c; rfl
      rw [hm, hrel, Matrix.det_diagonal]
    intro h0; rw [h0, map_zero] at hdetF
    have hprod_ne : ∏ c : Fin d, ιb (hclear c).choose ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ =>
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hclear c).choose_spec.choose_spec.1
    exact hprod_ne hdetF.symm
  obtain ⟨I, _, hI_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d → Fin n))
    (fun J => ‖(V.submatrix J id).det‖) ⟨I₀, Finset.mem_univ _⟩
  let B : Matrix (Fin d) (Fin d) (TateDisk p r_b) := V.submatrix I id
  have hBdet_ne : B.det ≠ 0 := by
    have hpos : 0 < ‖(V.submatrix I₀ id).det‖ := norm_pos_iff.mpr hVI₀_ne
    exact norm_pos_iff.mp (hpos.trans_le (hI_max I₀ (Finset.mem_univ _)))
  let Bf : Matrix (Fin d) (Fin d) Fb := B.map ιb
  have hBf_unit : IsUnit Bf.det := by
    rw [isUnit_iff_ne_zero, show Bf.det = ιb B.det from (RingHom.map_det ιb B).symm]
    exact (map_ne_zero_iff ιb (IsFractionRing.injective _ _)).mpr hBdet_ne
  let Wmat : Matrix (Fin n) (Fin d) Fb := Vf * Bf⁻¹
  have hWmat_cols : ∀ c : Fin d, (fun i => Wmat i c) ∈ W := fun c => by
    have heq : (fun i => Wmat i c) = ∑ k : Fin d, Bf⁻¹ k c • (fun i => Vf i k) := by
      ext i
      change ∑ k : Fin d, Vf i k * Bf⁻¹ k c = (∑ k : Fin d, Bf⁻¹ k c • (fun i => Vf i k)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; exact W.sum_mem fun k _ => W.smul_mem _ (hV_cols k)
  have hWmat_sub : Wmat.submatrix I id = 1 := by
    have h1 : (Vf * Bf⁻¹).submatrix I id = Bf * Bf⁻¹ := by
      ext a c; simp [Bf, B, Vf, Matrix.mul_apply]
    rw [h1, Matrix.mul_nonsing_inv Bf hBf_unit]
  have hWmat_rep : ∀ v ∈ W, v = Wmat *ᵥ (v ∘ I) := by
    intro v hv
    have hWmat_li : LinearIndependent Fb (fun c : Fin d => fun i => Wmat i c) := by
      rw [Fintype.linearIndependent_iff]
      intro x hx c
      have h := congr_fun hx (I c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have hsub_c : ∀ k : Fin d, Wmat (I c) k = if c = k then 1 else 0 := fun k => by
        simpa [Matrix.one_apply] using congr_fun (congr_fun hWmat_sub c) k
      simp_rw [hsub_c, mul_ite, mul_one, mul_zero] at h
      simpa using h
    have hspan_eq : Submodule.span Fb (Set.range fun c : Fin d => fun i => Wmat i c) = W := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ ⟨c, rfl⟩; exact hWmat_cols c)) ?_
      rw [finrank_span_eq_card hWmat_li, Fintype.card_fin, hdim]
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨y, hy⟩ := hv
    have hv_eq : v = Wmat *ᵥ y := by
      ext i
      have hi := congr_fun hy.symm i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hy_eq : y = v ∘ I := by
      ext a
      have ha := congr_fun hv_eq (I a)
      have hsub_a : (Wmat *ᵥ y) (I a) = ((Wmat.submatrix I id) *ᵥ y) a := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsub_a, hWmat_sub, Matrix.one_mulVec] at ha
      exact ha.symm
    rw [← hy_eq]; exact hv_eq
  have hWmat_mem : ∀ i c, Wmat i c ∈ tateFracValSubring p r_b := by
    intro i c
    have hBf_inv : Bf⁻¹ = (ιb B.det)⁻¹ • (B.adjugate.map ιb) := by
      have h1 : Bf * ((ιb B.det)⁻¹ • (B.adjugate.map ιb)) = 1 := by
        rw [Matrix.mul_smul, ← Matrix.map_mul, Matrix.mul_adjugate]
        have hdetF : ιb B.det ≠ 0 :=
          (map_ne_zero_iff ιb (IsFractionRing.injective _ _)).mpr hBdet_ne
        ext a b
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs
        · rw [mul_one]; exact inv_mul_cancel₀ hdetF
        · rw [mul_zero, map_zero, mul_zero]
      calc Bf⁻¹ = Bf⁻¹ * (Bf * ((ιb B.det)⁻¹ • (B.adjugate.map ιb))) := by rw [h1, Matrix.mul_one]
        _ = (ιb B.det)⁻¹ • (B.adjugate.map ιb) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Bf hBf_unit, Matrix.one_mul]
    have hent : Wmat i c = ιb ((V * B.adjugate) i c) / ιb B.det := by
      change (Vf * Bf⁻¹) i c = _
      rw [hBf_inv, Matrix.mul_smul, show Vf * B.adjugate.map ιb = (V * B.adjugate).map ιb from
        Matrix.map_mul.symm]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]
    have hcramer : (V * B.adjugate) i c = (V.submatrix (Function.update I c i) id).det := by
      have h1 : (V * B.adjugate) i c = (Bᵀ.adjugate *ᵥ V i) c := by
        change ∑ k : Fin d, V i k * B.adjugate k c = ∑ k : Fin d, Bᵀ.adjugate c k * V i k
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Matrix.adjugate_transpose, Matrix.transpose_apply, mul_comm]
      rw [h1, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_transpose_apply]
      congr 1; ext a b
      by_cases hac : a = c
      · subst hac; simp [B]
      · simp [B, hac]
    rw [hent, mem_tateFracValSubring_div_iff hBdet_ne, hcramer]
    exact hI_max (Function.update I c i) (Finset.mem_univ _)
  exact ⟨I, Wmat, hWmat_cols, hWmat_sub, hWmat_rep, hWmat_mem⟩

section Simultaneous

variable {p n : ℕ} [Fact p.Prime] {r : PosReal} {α : ℂ_[p]}

/-- A vector in the valuation lattice, together with its residue. -/
def VecRed (hα : ‖α‖ * r.1 = 1) (v : Fin n → (FractionRing (TateDisk p r))) (z : Fin n → (FractionRing (Polynomial (PadicResField p)))) : Prop :=
  ∃ y : Fin n → (tateFracValSubring p r), (tateFracValSubring p r).subtype ∘ y = v ∧ redFrac α hα ∘ y = z

lemma VecRed.add {hα : ‖α‖ * r.1 = 1} {v w : Fin n → (FractionRing (TateDisk p r))} {z t : Fin n → (FractionRing (Polynomial (PadicResField p)))}
    (hv : VecRed hα v z) (hw : VecRed hα w t) :
    VecRed hα (v + w) (z + t) := by
  obtain ⟨y, rfl, rfl⟩ := hv
  obtain ⟨x, rfl, rfl⟩ := hw
  exact ⟨y + x, by ext; simp, by ext; simp⟩

lemma VecRed.smul_deriv {hα : ‖α‖ * r.1 = 1} {v : Fin n → (FractionRing (TateDisk p r))} {z : Fin n → (FractionRing (Polynomial (PadicResField p)))}
    (hv : VecRed hα v z) {u : ℂ_[p]} (hu : 1 < ‖u‖) :
    VecRed hα ((algebraMap ℂ_[p] (FractionRing (TateDisk p r)) u⁻¹) • (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i)))
      (0 : Fin n → (FractionRing (Polynomial (PadicResField p)))) := by
  obtain ⟨y, rfl, rfl⟩ := hv
  have h (i : Fin n) := redFrac_smul_deriv_eq_zero hα hu (y i)
  exact ⟨fun i => ⟨_, (h i).choose⟩, rfl, funext fun i => (h i).choose_spec⟩

lemma DiskRed.mulVec {hα : ‖α‖ * r.1 = 1}
    {H : Matrix (Fin n) (Fin n) (TateDisk p r)}
    {A : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p)))} (hH : DiskRed α hα H A)
    {v : Fin n → (FractionRing (TateDisk p r))} {z : Fin n → (FractionRing (Polynomial (PadicResField p)))} (hv : VecRed hα v z) :
    VecRed hα (H.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) *ᵥ v) (A *ᵥ z) := by
  obtain ⟨y, rfl, rfl⟩ := hv
  let M : Matrix (Fin n) (Fin n) (tateFracValSubring p r) :=
    fun i j => ⟨algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) (H i j),
      ⟨H i j, 1, one_ne_zero, by simp, by rw [norm_one]; exact (hH i j).choose⟩⟩
  have hm : M.map (redFrac α hα) = A := by
    ext i j
    exact (redFrac_of_tateUnitBall hα ⟨H i j, (hH i j).choose⟩).trans (hH i j).choose_spec
  refine ⟨M *ᵥ y, funext ((tateFracValSubring p r).subtype.map_mulVec M y), ?_⟩
  rw [← hm]
  exact funext ((redFrac α hα).map_mulVec M y)

/-- A residue operator admits lifts of each integral vector, still in W. -/
def LiftsIn (hα : ‖α‖ * r.1 = 1) (W : Submodule (FractionRing (TateDisk p r)) (Fin n → (FractionRing (TateDisk p r))))
    (A : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p)))) : Prop :=
  ∀ v ∈ W, ∀ z, VecRed hα v z → ∃ y ∈ W, VecRed hα y (A *ᵥ z)

/-- Descent of simultaneous invariance. We choose a single lattice basis
for both operators, so neither needs to preserve the basis columns. -/
theorem no_common_lifts (hα : ‖α‖ * r.1 = 1) (W : Submodule (FractionRing (TateDisk p r)) (Fin n → (FractionRing (TateDisk p r))))
    (hw : W ≠ ⊥) (hw' : W ≠ ⊤)
    (A B : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p))))
    (hA : LiftsIn hα W A) (hB : LiftsIn hα W B) (hno : NoCommonStable A B) :
    False := by
  classical
  let d := Module.finrank (FractionRing (TateDisk p r)) W
  have hd : d ≠ 0 := fun he => hw (Submodule.finrank_eq_zero.mp he)
  have hd' : d < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hw')
    simpa [Module.finrank_fin_fun] using hlt
  obtain ⟨I, M, hcols, hpiv, hrep, hint⟩ :=
    exists_valSubring_pivot_basis W (d := d) rfl
  let P : Matrix (Fin n) (Fin d) (tateFracValSubring p r) := fun i j => ⟨M i j, hint i j⟩
  let Q := P.map (redFrac α hα)
  let V : Submodule (FractionRing (Polynomial (PadicResField p))) (Fin n → (FractionRing (Polynomial (PadicResField p)))) :=
    Submodule.span (FractionRing (Polynomial (PadicResField p))) (Set.range fun j : Fin d => fun i => Q i j)
  have hcol (j : Fin d) : (fun i => Q i j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
  have hv : V ≠ ⊥ := by
    let j : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hone : P (I j) j = 1 := Subtype.ext (by
      change M (I j) j = 1
      simpa using congrFun (congrFun hpiv j) j)
    intro he
    have hh := hcol j
    rw [he, Submodule.mem_bot] at hh
    have hz := congrFun hh (I j)
    change redFrac α hα (P (I j) j) = 0 at hz
    rw [hone, map_one] at hz
    exact one_ne_zero hz
  have hv' : V ≠ ⊤ := by
    have hle : Module.finrank (FractionRing (Polynomial (PadicResField p))) V ≤ d :=
      (finrank_range_le_card (fun j : Fin d => fun i => Q i j)).trans (by simp)
    intro ht
    rw [ht] at hle
    exact hd'.not_ge (by simpa [Module.finrank_fin_fun] using hle)
  have hmem : ∀ y ∈ W, ∀ z, VecRed hα y z → z ∈ V := by
    rintro _ hy _ ⟨y, rfl, rfl⟩
    have hrep' : y = P *ᵥ (y ∘ I) := by
      ext i
      change (tateFracValSubring p r).subtype (y i) = (tateFracValSubring p r).subtype ((P *ᵥ (y ∘ I)) i)
      rw [RingHom.map_mulVec]
      exact congrFun (hrep _ hy) i
    have he : redFrac α hα ∘ y =
        ∑ j : Fin d, redFrac α hα (y (I j)) • (fun i => Q i j) := by
      ext i
      rw [Function.comp_apply, congrFun hrep' i, RingHom.map_mulVec]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Q]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [he]
    exact V.sum_mem fun i _ => V.smul_mem _ (hcol i)
  have hstab : ∀ C, LiftsIn hα W C → ∀ z ∈ V, C *ᵥ z ∈ V := by
    intro C hC z hz
    refine Submodule.span_induction (p := fun z _ => C *ᵥ z ∈ V) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, rfl⟩
      obtain ⟨y, hy, hy'⟩ := hC _ (hcols j) (fun i => Q i j) ⟨fun i => P i j, rfl, rfl⟩
      exact hmem y hy _ hy'
    · rw [Matrix.mulVec_zero]; exact V.zero_mem
    · intro x y _ _ hx hy
      rw [Matrix.mulVec_add]; exact V.add_mem hx hy
    · intro a x _ hx
      rw [Matrix.mulVec_smul]; exact V.smul_mem _ hx
  exact hno V hv hv' (hstab A hA) (hstab B hB)

end Simultaneous

end Dwork.Birch
