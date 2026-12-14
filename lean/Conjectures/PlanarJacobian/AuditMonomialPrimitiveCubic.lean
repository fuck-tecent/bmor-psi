import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace AuditMonomialPrimitiveCubicProof

abbrev A := MvPolynomial (Fin 2) ℂ
abbrev L := FractionRing A

noncomputable def emb : A →+* L := algebraMap A L
noncomputable def X0 : A := MvPolynomial.X 0
noncomputable def X1 : A := MvPolynomial.X 1
noncomputable def uPoly : A := X0 - X1
noncomputable def vPoly : A := (X0 + 1) ^ 3

noncomputable def ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega_cube : ω ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_re]
    ring_nf
    rw [hsq]
    norm_num
  · simp only [ω, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_im]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq]
    ring

lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [ω] at hre
  norm_num at hre

lemma omega_sq_ne_one : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω = 1 := by
    calc ω = ω * 1 := (mul_one ω).symm
      _ = ω * ω ^ 2 := by rw [h]
      _ = ω ^ 3 := by ring
      _ = 1 := omega_cube
  exact omega_ne_one h1

lemma omega_sq_ne_omega : ω ^ 2 ≠ ω := by
  intro h
  have h0 : ω ≠ 0 := by
    intro hz
    have := omega_cube
    rw [hz] at this
    norm_num at this
  have h1 : ω = 1 := by
    apply mul_left_cancel₀ h0
    simpa [pow_two] using h
  exact omega_ne_one h1

-- Part 1: Algebraic independence of ![uPoly, vPoly]
lemma algIndep_uv : AlgebraicIndependent ℂ (![uPoly, vPoly] : Fin 2 → A) := by
  rw [algebraicIndependent_iff]
  intro F hF
  let τ : A →ₐ[ℂ] A := MvPolynomial.aeval ![X0 - 1, X0 - 1 - X1]
  have hτF : τ (MvPolynomial.aeval ![uPoly, vPoly] F) = 0 := by
    rw [hF, map_zero]
  have hcomp : τ (MvPolynomial.aeval ![uPoly, vPoly] F) =
      MvPolynomial.aeval ![X1, X0 ^ 3] F := by
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [τ, uPoly, X0, X1]
    · simp [τ, vPoly, X0, X1]
  rw [hcomp] at hτF
  ext d
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 (3 * d 1) + Finsupp.single 1 (d 0)
  have hcoeff : (MvPolynomial.aeval ![X1, X0 ^ 3] F).coeff e = F.coeff d := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single d]
    · have hmon : (∏ i : Fin 2, (![X1, X0 ^ 3] : Fin 2 → A) i ^ d i) =
          MvPolynomial.monomial e 1 := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, X0, X1]
        rw [← pow_mul, mul_comm (3 : ℕ) (d 1)]
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, e]
        rw [add_comm, mul_comm (d 1) 3]
      rw [hmon, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro b _ hbd
      have hmon : (∏ i : Fin 2, (![X1, X0 ^ 3] : Fin 2 → A) i ^ b i) =
          MvPolynomial.monomial (Finsupp.single 0 (3 * b 1) + Finsupp.single 1 (b 0)) 1 := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, X0, X1]
        rw [← pow_mul, mul_comm (3 : ℕ) (b 1)]
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [add_comm, mul_comm (b 1) 3]
      rw [hmon, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply hbd
      ext i
      fin_cases i
      · have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp [e] at h1
        exact h1
      · have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp [e] at h0
        change b 1 = d 1
        omega
    · intro hd
      rw [MvPolynomial.notMem_support_iff.mp hd]
      simp
  rw [← hcoeff, hτF]
  simp

-- Part 2: ¬ IsUnit (J uPoly vPoly)
lemma not_isUnit_J_uv :
    ¬ IsUnit (MvPolynomial.pderiv 0 uPoly * MvPolynomial.pderiv 1 vPoly -
      MvPolynomial.pderiv 1 uPoly * MvPolynomial.pderiv 0 vPoly) := by
  intro hu
  have h1 : MvPolynomial.pderiv 0 uPoly = 1 := by
    simp [uPoly, X0, X1, MvPolynomial.pderiv_X]
  have h2 : MvPolynomial.pderiv 1 uPoly = -1 := by
    simp [uPoly, X0, X1, MvPolynomial.pderiv_X]
  have h3 : MvPolynomial.pderiv 1 vPoly = 0 := by
    simp [vPoly, X0, MvPolynomial.pderiv_X]
  have h4 : MvPolynomial.pderiv 0 vPoly = 3 * (X0 + 1) ^ 2 := by
    simp [vPoly, X0, MvPolynomial.pderiv_X]
  rw [h1, h2, h3, h4] at hu
  have heval := hu.map (MvPolynomial.eval (![-1, 0] : Fin 2 → ℂ))
  simp [X0] at heval

-- Automorphism σ : z ↦ ω z, u ↦ u
noncomputable def σA : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![ω • (X0 + 1) - 1, ω • (X0 + 1) - 1 - (X0 - X1)]

noncomputable def σA_inv : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![ω ^ 2 • (X0 + 1) - 1, ω ^ 2 • (X0 + 1) - 1 - (X0 - X1)]

lemma σA_comp_inv : σA.comp σA_inv = AlgHom.id ℂ A := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [σA, σA_inv, X0, X1, Algebra.smul_def]
    have hc : (MvPolynomial.C ω : A) ^ 2 * (MvPolynomial.C ω : A) = 1 := by
      rw [← pow_succ, ← map_pow, omega_cube, map_one]
    linear_combination (MvPolynomial.X 0 + 1) * hc
  · simp [σA, σA_inv, X0, X1, Algebra.smul_def]
    have hc : (MvPolynomial.C ω : A) ^ 2 * (MvPolynomial.C ω : A) = 1 := by
      rw [← pow_succ, ← map_pow, omega_cube, map_one]
    linear_combination (MvPolynomial.X 0 + 1) * hc

lemma σA_inv_comp : σA_inv.comp σA = AlgHom.id ℂ A := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [σA, σA_inv, X0, X1, Algebra.smul_def]
    have hc : (MvPolynomial.C ω : A) * (MvPolynomial.C ω : A) ^ 2 = 1 := by
      rw [← pow_succ', ← map_pow, omega_cube, map_one]
    linear_combination (MvPolynomial.X 0 + 1) * hc
  · simp [σA, σA_inv, X0, X1, Algebra.smul_def]
    have hc : (MvPolynomial.C ω : A) * (MvPolynomial.C ω : A) ^ 2 = 1 := by
      rw [← pow_succ', ← map_pow, omega_cube, map_one]
    linear_combination (MvPolynomial.X 0 + 1) * hc

noncomputable def σEquiv : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom σA σA_inv σA_comp_inv σA_inv_comp

lemma σEquiv_u : σEquiv uPoly = uPoly := by
  change σA (X0 - X1) = X0 - X1
  simp [σA, X0, X1]

lemma σEquiv_z : σEquiv (X0 + 1) = MvPolynomial.C ω * (X0 + 1) := by
  change σA (X0 + 1) = MvPolynomial.C ω * (X0 + 1)
  simp [σA, X0, Algebra.smul_def]

lemma σEquiv_v : σEquiv vPoly = vPoly := by
  unfold vPoly
  rw [map_pow, σEquiv_z, mul_pow, ← map_pow, omega_cube, map_one, one_mul]

noncomputable def σL : L ≃+* L :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A) (T := nonZeroDivisors A) L L
    σEquiv.toRingEquiv (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (map_ne_zero_iff σEquiv.toRingEquiv σEquiv.injective).mpr hy
      · intro hx
        refine ⟨σEquiv.symm x, ?_, σEquiv.apply_symm_apply x⟩
        exact (map_ne_zero_iff σEquiv.symm.toRingEquiv σEquiv.symm.injective).mpr hx)

lemma σL_emb (p : A) : σL (emb p) = emb (σEquiv p) :=
  IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors A) (T := nonZeroDivisors A) _ p

lemma σL_algebraMap_C (c : ℂ) : σL (algebraMap ℂ L c) = algebraMap ℂ L c := by
  have h : algebraMap ℂ L c = emb (MvPolynomial.C c) := rfl
  rw [h, σL_emb]
  congr 1
  exact σEquiv.commutes c

lemma σL_fixes_B :
    ∀ x ∈ IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly} : Set L), σL x = x := by
  let S : IntermediateField ℂ L :=
    { carrier := {x : L | σL x = x}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
      inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
      algebraMap_mem' := fun c => σL_algebraMap_C c, add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb] }
  have hle : IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly} : Set L) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · change σL (emb uPoly) = emb uPoly
      rw [σL_emb, σEquiv_u]
    · change σL (emb vPoly) = emb vPoly
      rw [σL_emb, σEquiv_v]
  intro x hx
  exact hle hx

lemma emb_X0_X1_gen_top {K : IntermediateField ℂ L}
    (h0 : emb X0 ∈ K) (h1 : emb X1 ∈ K) : K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  have hA : ∀ p : A, emb p ∈ K := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact K.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact K.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      fin_cases i
      · exact K.mul_mem hp h0
      · exact K.mul_mem hp h1
  have hb_ne : emb (b : A) ≠ 0 := by
    intro h0'
    have hbinj : (b : A) = 0 := by
      apply IsFractionRing.injective A L
      rw [map_zero]
      exact h0'
    exact nonZeroDivisors.ne_zero b.2 hbinj
  have hx_eq : x = emb a * (emb (b : A))⁻¹ := by
    have hmul : x * emb (b : A) = emb a := hab
    rw [← hmul, mul_inv_cancel_right₀ hb_ne]
  rw [hx_eq]
  exact K.mul_mem (hA a) (K.inv_mem (hA b))

lemma adjoin_uv_z_eq_top :
    let B := IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly} : Set L)
    IntermediateField.adjoin B ({emb (X0 + 1)} : Set L) = ⊤ := by
  intro B
  let K : IntermediateField ℂ L :=
    (IntermediateField.adjoin B ({emb (X0 + 1)} : Set L)).restrictScalars ℂ
  have hK_top : K = ⊤ := by
    apply emb_X0_X1_gen_top
    · have hz : emb (X0 + 1) ∈ K :=
        IntermediateField.subset_adjoin B _ (Set.mem_singleton _)
      have h1 : (1 : L) ∈ K := K.one_mem
      have hsub : emb (X0 + 1) - 1 = emb X0 := by
        rw [map_add, map_one]; ring
      rw [← hsub]
      exact K.sub_mem hz h1
    · have hz : emb (X0 + 1) ∈ K :=
        IntermediateField.subset_adjoin B _ (Set.mem_singleton _)
      have hu : emb uPoly ∈ K := by
        have huB : emb uPoly ∈ B :=
          IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
        exact IntermediateField.algebraMap_mem
          (IntermediateField.adjoin B ({emb (X0 + 1)} : Set L)) (⟨emb uPoly, huB⟩ : B)
      have hsub : emb (X0 + 1) - 1 - emb uPoly = emb X1 := by
        unfold uPoly
        rw [map_add, map_one, map_sub]; ring
      rw [← hsub]
      exact K.sub_mem (K.sub_mem hz K.one_mem) hu
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ K := by rw [hK_top]; trivial
  exact hx

-- Part 3: Module.finrank B L = 3
lemma finrank_B_L :
    let B := IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly} : Set L)
    Module.finrank B L = 3 := by
  intro B
  let z : L := emb (X0 + 1)
  have hvB : emb vPoly ∈ B :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let vB : B := ⟨emb vPoly, hvB⟩
  let P : Polynomial B := Polynomial.X ^ 3 - Polynomial.C vB
  have hP_monic : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    have hdeg : (Polynomial.C vB).degree ≤ 0 := Polynomial.degree_C_le
    exact lt_of_le_of_lt hdeg (by decide)
  have hP_root : Polynomial.aeval z P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change z ^ 3 - emb vPoly = 0
    unfold z vPoly
    rw [← map_pow, sub_self]
  have hz_int : IsIntegral B z := ⟨P, hP_monic, hP_root⟩
  have hle : (minpoly B z).natDegree ≤ 3 := by
    have hdvd : minpoly B z ∣ P := minpoly.dvd B z hP_root
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
    have hPdeg : P.natDegree = 3 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp
    omega
  let σB : L →ₐ[B] L :=
    { toRingHom := σL.toRingHom
      commutes' := fun b => σL_fixes_B b.1 b.2 }
  have hz_ne0 : z ≠ 0 := by
    intro h0
    have h1 : X0 + 1 = 0 := (IsFractionRing.injective A L) (by simpa [z, emb] using h0)
    have hev := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h1
    simp [X0] at hev
  have hσz : σB z = algebraMap ℂ L ω * z := by
    change σL (emb (X0 + 1)) = algebraMap ℂ L ω * emb (X0 + 1)
    rw [σL_emb, σEquiv_z, map_mul]
    rfl
  have hσ2z : σB (σB z) = algebraMap ℂ L (ω ^ 2) * z := by
    rw [hσz, map_mul]
    have hω : σB (algebraMap ℂ L ω) = algebraMap ℂ L ω := σL_algebraMap_C ω
    rw [hω, hσz, ← mul_assoc, ← map_mul, pow_two]
  have hroot0 : Polynomial.aeval z (minpoly B z) = 0 := minpoly.aeval B z
  have hroot1 : Polynomial.aeval (σB z) (minpoly B z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hroot0, map_zero]
  have hroot2 : Polynomial.aeval (σB (σB z)) (minpoly B z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hroot1, map_zero]
  have hne01 : z ≠ σB z := by
    rw [hσz]
    intro h
    have h1 : (1 : L) = algebraMap ℂ L ω := by
      apply mul_right_cancel₀ hz_ne0
      simpa using h
    have h2 : (1 : ℂ) = ω := (algebraMap ℂ L).injective (by simpa using h1)
    exact omega_ne_one h2.symm
  have hne02 : z ≠ σB (σB z) := by
    rw [hσ2z]
    intro h
    have h1 : (1 : L) = algebraMap ℂ L (ω ^ 2) := by
      apply mul_right_cancel₀ hz_ne0
      simpa using h
    have h2 : (1 : ℂ) = ω ^ 2 := (algebraMap ℂ L).injective (by simpa using h1)
    exact omega_sq_ne_one h2.symm
  have hne12 : σB z ≠ σB (σB z) := by
    rw [hσ2z, hσz]
    intro h
    have h1 : algebraMap ℂ L ω = algebraMap ℂ L (ω ^ 2) := mul_right_cancel₀ hz_ne0 h
    have h2 : ω = ω ^ 2 := (algebraMap ℂ L).injective h1
    exact omega_sq_ne_omega h2.symm
  let mpL : Polynomial L := (minpoly B z).map (algebraMap B L)
  have hmp_ne : mpL ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hz_int)
  have hr0 : z ∈ mpL.roots := by
    rw [Polynomial.mem_roots hmp_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hroot0
  have hr1 : σB z ∈ mpL.roots := by
    rw [Polynomial.mem_roots hmp_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hroot1
  have hr2 : σB (σB z) ∈ mpL.roots := by
    rw [Polynomial.mem_roots hmp_ne, Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hroot2
  have hcard : 3 ≤ mpL.roots.card := by
    let S3 : Finset L := {z, σB z, σB (σB z)}
    have hsub : S3.val ⊆ mpL.roots := by
      intro x hx
      simp only [S3, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hr0
      · exact hr1
      · exact hr2
    have hle_m : S3.val ≤ mpL.roots := (Multiset.le_iff_subset S3.nodup).mpr hsub
    have h3 : S3.card = 3 := by
      simp only [S3]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne12]
      · simp [hne01, hne02]
    have hmc : S3.val.card ≤ mpL.roots.card := Multiset.card_le_card hle_m
    change S3.card ≤ mpL.roots.card at hmc
    omega
  have hge : 3 ≤ (minpoly B z).natDegree := by
    have h1 := Polynomial.card_roots' mpL
    have h2 : mpL.natDegree = (minpoly B z).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap B L).injective _
    omega
  have hdeg3 : (minpoly B z).natDegree = 3 := by omega
  have htop : IntermediateField.adjoin B ({z} : Set L) = ⊤ := adjoin_uv_z_eq_top
  have hfr : Module.finrank B (IntermediateField.adjoin B ({z} : Set L)) =
      (minpoly B z).natDegree := IntermediateField.adjoin.finrank hz_int
  rw [htop] at hfr
  have htop_eq : Module.finrank B (⊤ : IntermediateField B L) = Module.finrank B L :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [← htop_eq, hfr, hdeg3]

-- Part 4: For 0 < i + j, adjoin ℂ {emb u, emb v, emb (X0^i * X1^j)} = ⊤
lemma adjoin_monomial_eq_top (i j : ℕ) (hij : 0 < i + j) :
    IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly, emb (X0 ^ i * X1 ^ j)} : Set L) = ⊤ := by
  let B := IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly} : Set L)
  let w : L := emb (X0 ^ i * X1 ^ j)
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly, w} : Set L)
  have hBK : B ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let KB : IntermediateField B L := IntermediateField.adjoin B ({w} : Set L)
  let K_as_B : IntermediateField B L :=
    { carrier := K
      mul_mem' := fun {a b} ha hb => K.mul_mem ha hb
      inv_mem' := fun {a} ha => K.inv_mem ha
      algebraMap_mem' := fun b => hBK b.2, add_mem' := fun {a b} ha hb => K.add_mem ha hb }
  have hKB_le_K : ∀ x ∈ KB, x ∈ K := by
    have hle : KB ≤ K_as_B := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact fun x hx => hle hx
  have hw_not_B : w ∉ B := by
    intro hwB
    have hfix : σL w = w := σL_fixes_B w hwB
    have hfix' : emb (σEquiv (X0 ^ i * X1 ^ j)) = emb (X0 ^ i * X1 ^ j) := by
      rw [← σL_emb]
      exact hfix
    have hAeq : σEquiv (X0 ^ i * X1 ^ j) = X0 ^ i * X1 ^ j :=
      IsFractionRing.injective A L hfix'
    have hev := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) hAeq
    have hLHS : MvPolynomial.eval (fun _ => (0 : ℂ)) (σEquiv (X0 ^ i * X1 ^ j)) =
        (ω - 1) ^ (i + j) := by
      change MvPolynomial.eval (fun _ => (0 : ℂ)) (σA (X0 ^ i * X1 ^ j)) = (ω - 1) ^ (i + j)
      simp [σA, X0, X1, Algebra.smul_def, pow_add]
    have hRHS : MvPolynomial.eval (fun _ => (0 : ℂ)) (X0 ^ i * X1 ^ j) = 0 := by
      simp only [map_mul, map_pow, X0, X1, MvPolynomial.eval_X]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hj : j ≠ 0 := by omega
        simp [zero_pow hj]
      · have hi' : i ≠ 0 := by omega
        simp [zero_pow hi']
    rw [hLHS, hRHS] at hev
    exact pow_ne_zero (i + j) (sub_ne_zero.mpr omega_ne_one) hev
  have hfr3 : Module.finrank B L = 3 := finrank_B_L
  have hfin : FiniteDimensional B L := Module.finite_of_finrank_pos (by omega)
  have hmul : Module.finrank B KB * Module.finrank KB L = 3 := by
    rw [Module.finrank_mul_finrank B KB L, hfr3]
  have hKB_gt1 : 1 < Module.finrank B KB := by
    by_contra hle1
    have hpos : 0 < Module.finrank B KB := Module.finrank_pos
    have heq1 : Module.finrank B KB = 1 := by omega
    have hKB_bot : KB = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp heq1
    have hw_in_KB : w ∈ KB := IntermediateField.subset_adjoin B _ (Set.mem_singleton _)
    rw [hKB_bot] at hw_in_KB
    rcases hw_in_KB with ⟨b, hb⟩
    rw [← hb] at hw_not_B
    exact hw_not_B b.2
  have hKB_eq3 : Module.finrank B KB = 3 := by
    have hdvd : Module.finrank B KB ∣ 3 := ⟨Module.finrank KB L, hmul.symm⟩
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd) with h1 | h3
    · omega
    · exact h3
  have hKB_sub_top : KB.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hfr3]; exact hKB_eq3)
  rw [eq_top_iff]
  intro x _
  have hxKB : x ∈ KB := by
    change x ∈ KB.toSubmodule
    rw [hKB_sub_top]
    trivial
  exact hKB_le_K x hxKB

-- Part 5: adjoin ℂ {emb u, emb v, emb (X0 + X1)} = ⊤
lemma adjoin_sum_eq_top :
    IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly, emb (X0 + X1)} : Set L) = ⊤ := by
  let K := IntermediateField.adjoin ℂ ({emb uPoly, emb vPoly, emb (X0 + X1)} : Set L)
  have hu : emb uPoly ∈ K := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
  have hs : emb (X0 + X1) ∈ K :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have h2 : (2 : L) ∈ K := by
    have : (1 : L) + 1 = 2 := by norm_num
    rw [← this]
    exact K.add_mem K.one_mem K.one_mem
  apply emb_X0_X1_gen_top
  · have h0 : emb X0 = (emb (X0 + X1) + emb uPoly) / 2 := by
      unfold uPoly
      rw [map_add, map_sub]
      ring
    rw [h0]
    exact K.div_mem (K.add_mem hs hu) h2
  · have h1 : emb X1 = (emb (X0 + X1) - emb uPoly) / 2 := by
      unfold uPoly
      rw [map_add, map_sub]
      ring
    rw [h1]
    exact K.div_mem (K.sub_mem hs hu) h2

end AuditMonomialPrimitiveCubicProof

theorem Conjectures.PlanarJacobian.AuditMonomialPrimitiveCubic : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let L := FractionRing A
    let emb := algebraMap A L
    let u := X 0 - X 1
    let v := (X 0 + 1)^3
    let B := IntermediateField.adjoin k ({emb u, emb v} : Set L)
    AlgebraicIndependent k (![u,v] : Fin 2 → A) ∧ ¬ IsUnit (J u v) ∧
      Module.finrank B L = 3 ∧
      (∀ i j : ℕ, 0 < i+j →
        IntermediateField.adjoin k ({emb u, emb v, emb (X 0^i * X 1^j)} : Set L) = ⊤) ∧
      IntermediateField.adjoin k ({emb u, emb v, emb (X 0 + X 1)} : Set L) = ⊤) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact AuditMonomialPrimitiveCubicProof.algIndep_uv
  · exact AuditMonomialPrimitiveCubicProof.not_isUnit_J_uv
  · exact AuditMonomialPrimitiveCubicProof.finrank_B_L
  · exact AuditMonomialPrimitiveCubicProof.adjoin_monomial_eq_top
  · exact AuditMonomialPrimitiveCubicProof.adjoin_sum_eq_top
