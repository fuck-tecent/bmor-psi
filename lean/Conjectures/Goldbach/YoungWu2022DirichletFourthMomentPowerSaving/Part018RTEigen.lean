import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part012RTEichler

-- RTEigen. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem matN_mul_an3 (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul M M'
theorem rowAct_mul_an3 (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N (rowAct N x M) M' = rowAct N x (M * M') := by
  unfold rowAct
  rw [matN_mul_an3, Matrix.vecMul_vecMul]
theorem mob_mul_an3 {M M' : Mat2} {z : ℂ} (hM' : jj M' z ≠ 0) (hM : jj M (mob M' z) ≠ 0) :
    mob (M * M') z = mob M (mob M' z) := by
  have hj := jj_mul M M' z hM'
  have e : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
  rw [← e] at hj
  have : ((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ) =
      ((M 0 0 : ℂ) * mob M' z + M 0 1) * jj M' z := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, e]
    unfold jj at hM' ⊢
    field_simp
    ring
  show (((M * M') 0 0 : ℂ) * z + ((M * M') 0 1 : ℂ)) / jj (M * M') z =
    ((M 0 0 : ℂ) * mob M' z + M 0 1) / jj M (mob M' z)
  rw [hj, this]
  exact mul_div_mul_right _ _ hM'
theorem actF_mul_an3 (N : ℕ) [NeZero N] (w : ℕ) {M M' : Mat2} (hM : 0 < M.det) (hM' : 0 < M'.det)
    (Ψ : PVec N → ℂ → ℂ) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w (M * M') Ψ y z = actF N w M' (actF N w M Ψ) y z := by
  classical
  have hA : jj M' z ≠ 0 := jj_ne_zero hM' hz
  have hz' : 0 < (mob M' z).im := mob_im hM' hz
  have hB : jj M (mob M' z) ≠ 0 := jj_ne_zero hM hz'
  have hs : (Finset.univ.filter fun x : PVec N => rowAct N x (M * M') = y) =
      Finset.univ.filter fun x : PVec N => rowAct N (rowAct N x M) M' = y := by
    ext x; simp [rowAct_mul_an3]
  unfold actF
  rw [hs]
  have hterm : ∀ x : PVec N, jj (M * M') z ^ w * Ψ x (mob (M * M') z) =
      jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))) := by
    intro x
    rw [jj_mul M M' z hA, mob_mul_an3 hA hB]
    have : mob M' z = ((M' 0 0 : ℂ) * z + M' 0 1) / jj M' z := rfl
    rw [← this, mul_pow]
    ring
  rw [Finset.sum_congr rfl fun x _ => hterm x]
  have key := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x : PVec N =>
      rowAct N (rowAct N x M) M' = y) (t := Finset.univ.filter fun u : PVec N => rowAct N u M' = y)
      (g := fun x => rowAct N x M)
      (f := fun x => jj M' z ^ w * (jj M (mob M' z) ^ w * Ψ x (mob M (mob M' z))))
      (fun x hx => by simpa using hx)
  rw [← key]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨by rw [h]; exact hu, h⟩
theorem rowAct_one_an3 (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  unfold rowAct matN
  simp
theorem rowAct_adjugate_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    rowAct N (rowAct N x M) M.adjugate = x := by
  rw [rowAct_mul_an3, Matrix.mul_adjugate, hM, one_smul]
  exact rowAct_one_an3 N x
theorem addOrderOf_rowAct_an3 (N : ℕ) (x : PVec N) {M : Mat2} (hM : M.det = 1) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let φ : PVec N →+ PVec N :=
    { toFun := fun x => rowAct N x M
      map_zero' := by simp [rowAct]
      map_add' := fun a b => by simp [rowAct, Matrix.add_vecMul] }
  have hinj : Function.Injective φ := fun a b h => by
    have e : ∀ v, rowAct N (φ v) M.adjugate = v := fun v => rowAct_adjugate_an3 N v hM
    calc a = rowAct N (φ a) M.adjugate := (e a).symm
      _ = rowAct N (φ b) M.adjugate := by rw [h]
      _ = b := e b
  exact addOrderOf_injective φ hinj x
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset UpperHalfPlane
open scoped MatrixGroups ModularForm
theorem jj_eq_denom_an3 (σ : SL(2,ℤ)) (τ : ℂ) :
    denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) σ))
      τ = jj (σ : Mat2) τ := by
  simp [denom, jj]
theorem coe_smul_SL_an3 (σ : SL(2,ℤ)) (τ : ℍ) : ((σ • τ : ℍ) : ℂ) = mob (σ : Mat2) τ := by
  unfold mob jj
  simp [UpperHalfPlane.specialLinearGroup_apply]
theorem slash_apply_SL_an3 (w : ℕ) (h : ℍ → ℂ) (σ : SL(2,ℤ)) (τ : ℍ) :
    (h ∣[-(w:ℤ)] σ) τ = h (σ • τ) * (jj (σ : Mat2) (τ : ℂ)) ^ w := by
  rw [ModularForm.SL_slash_apply, jj_eq_denom_an3]
  simp
theorem det_SL_an3 (σ : SL(2,ℤ)) : (σ : Mat2).det = 1 := σ.2
theorem mob_im_SL_an3 (σ : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) : 0 < (mob (σ : Mat2) z).im :=
  mob_im (by rw [det_SL_an3]; exact one_pos) hz
abbrev IsPrimAn3 (N : ℕ) (x : PVec N) : Prop := addOrderOf x = N
theorem isPrim_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N} (hx : IsPrimAn3 N x) :
    IsPrimAn3 N (rowAct N x (σ : Mat2)) := by
  unfold IsPrimAn3 at *
  rw [addOrderOf_rowAct_an3 N x (det_SL_an3 σ), hx]
theorem isPrim_of_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N}
    (hx : IsPrimAn3 N (rowAct N x (σ : Mat2))) : IsPrimAn3 N x := by
  unfold IsPrimAn3 at *
  rwa [addOrderOf_rowAct_an3 N x (det_SL_an3 σ)] at hx
theorem actF_fiber_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) (Φ : PVec N → ℂ → ℂ)
    (x : PVec N) (z : ℂ) :
    actF N w (σ : Mat2) Φ (rowAct N x (σ : Mat2)) z = jj (σ : Mat2) z ^ w * Φ x (mob (σ : Mat2) z) := by
  classical
  unfold actF
  have : (Finset.univ.filter fun x' : PVec N => rowAct N x' (σ : Mat2) = rowAct N x (σ : Mat2)) =
      {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := congrArg (fun v => rowAct N v (σ : Mat2).adjugate) h
      simpa [rowAct_adjugate_an3 N _ (det_SL_an3 σ)] using this
    · rintro rfl; rfl
  rw [this, Finset.sum_singleton]
theorem actF_congr_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) {Ψ Ψ' : PVec N → ℂ → ℂ}
    (h : ∀ u, IsPrimAn3 N u → ∀ z : ℂ, 0 < z.im → Ψ u z = Ψ' u z)
    {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    actF N w (σ : Mat2) Ψ y z = actF N w (σ : Mat2) Ψ' y z := by
  unfold actF
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : rowAct N u (σ : Mat2) = y := by simpa using hu
  have : IsPrimAn3 N u := isPrim_of_rowAct_an3 σ (by rw [hu']; exact hy)
  rw [h u this _ (mob_im_SL_an3 σ hz)]
theorem actF_one_an3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    actF N w (1 : SL(2,ℤ)) Φ y z = Φ y z := by
  have := actF_fiber_an3 N w (1 : SL(2,ℤ)) Φ y z
  simpa [rowAct_one_an3, jj, mob] using this
def FamInvAn3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (σ : SL(2,ℤ)) : Prop :=
  ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w (σ : Mat2) Φ y z = Φ y z
theorem FamInvAn3.mul_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ τ : SL(2,ℤ)}
    (h1 : FamInvAn3 N w Φ σ) (h2 : FamInvAn3 N w Φ τ) : FamInvAn3 N w Φ (σ * τ) := by
  intro y hy z hz
  rw [Matrix.SpecialLinearGroup.coe_mul,
    actF_mul_an3 N w (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz,
    actF_congr_an3 N w τ (Ψ' := Φ) (fun u hu z hz => h1 u hu z hz) hy hz]
  exact h2 y hy z hz
theorem FamInvAn3.inv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) : FamInvAn3 N w Φ σ⁻¹ := by
  intro y hy z hz
  have key := actF_mul_an3 N w (M := (σ : Mat2)) (M' := ((σ⁻¹ : SL(2,ℤ)) : Mat2))
    (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel] at key
  have := actF_one_an3 N w Φ y z
  rw [Matrix.SpecialLinearGroup.coe_one] at key
  have e : actF N w (1 : Mat2) Φ y z = Φ y z := by
    simpa using actF_one_an3 N w Φ y z
  rw [e] at key
  rw [key]
  exact (actF_congr_an3 N w σ⁻¹ (fun u hu z hz => h u hu z hz) hy hz).symm
theorem famInv_of_gen_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS Φ y z = Φ y z)
    (hT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT Φ y z = Φ y z)
    (σ : SL(2,ℤ)) : FamInvAn3 N w Φ σ := by
  have hσ : σ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have : ((ModularGroup.S : SL(2,ℤ)) : Mat2) = matS := by
        rw [ModularGroup.coe_S]; rfl
      intro y hy z hz; rw [this]; exact hS y hy z hz
    · have : ((ModularGroup.T : SL(2,ℤ)) : Mat2) = matT := by
        rw [ModularGroup.coe_T]; rfl
      intro y hy z hz; rw [this]; exact hT y hy z hz
  | one => intro y hy z hz; exact actF_one_an3 N w Φ y z
  | mul a b _ _ ha hb => exact ha.mul_an3 hb
  | inv a _ ha => exact ha.inv_an3
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem slash_hfun_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ) (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) (τ : ℍ) :
    ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) τ = Φ (rowAct N x (σ : Mat2)) τ := by
  rw [slash_apply_SL_an3, coe_smul_SL_an3, mul_comm, ← actF_fiber_an3 N w σ Φ x τ]
  exact hinv σ _ (isPrim_rowAct_an3 σ hx) τ τ.2
theorem rowAct_Gamma_an3 {N : ℕ} (σ : SL(2,ℤ)) (hσ : σ ∈ Gamma N) (x : PVec N) :
    rowAct N x (σ : Mat2) = x := by
  rw [Gamma_mem] at hσ
  obtain ⟨h00, h01, h10, h11⟩ := hσ
  funext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
theorem isBoundedAtImInfty_famInv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) :
    IsBoundedAtImInfty (((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ)) := by
  have : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) = fun τ : ℍ => Φ (rowAct N x (σ : Mat2)) τ :=
    funext (slash_hfun_an3 hinv x hx σ)
  rw [this, UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨A, B, h⟩ := hbdd _ (isPrim_rowAct_an3 σ hx)
  exact ⟨B, A, fun τ hτ => h τ τ.2 hτ⟩
theorem family_neg_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (Φ x) {z | 0 < z.im})
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) :
    (0 < w → ∀ z : ℂ, 0 < z.im → Φ x z = 0) ∧
      (w = 0 → ∃ c, ∀ z : ℂ, 0 < z.im → Φ x z = c) := by
  have mk : ∀ k : ℤ, k = -(w:ℤ) →
      ∃ F : ModularForm ((Gamma N : Subgroup SL(2,ℤ)) : Subgroup (GL (Fin 2) ℝ)) k,
        ∀ τ : ℍ, F τ = Φ x τ := by
    intro k hk
    subst hk
    refine ⟨
      { toFun := fun τ : ℍ => Φ x τ
        slash_action_eq' := by
          rintro γ ⟨σ, hσ, rfl⟩
          have e : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ σ) =
              ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) := (ModularForm.SL_slash _ _).symm
          rw [e]
          funext τ
          rw [slash_hfun_an3 hinv x hx σ τ, rowAct_Gamma_an3 σ hσ]
        holo' := by
          rw [UpperHalfPlane.mdifferentiable_iff]
          refine (hhol x hx).congr fun z hz => ?_
          simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        bdd_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
          obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
          exact ⟨g, hg.symm, isBoundedAtImInfty_famInv_an3 hinv hbdd x hx g⟩ }, fun _ => rfl⟩
  constructor
  · intro hw z hz
    obtain ⟨F, hF⟩ := mk (-(w:ℤ)) rfl
    have h0 := ModularForm.isZero_of_neg_weight (k := -(w:ℤ)) (by omega) F
    have := DFunLike.congr_fun h0 ⟨z, hz⟩
    rw [hF] at this
    simpa using this
  · intro hw
    subst hw
    obtain ⟨F, hF⟩ := mk 0 (by simp)
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
    refine ⟨c, fun z hz => ?_⟩
    have := congrFun hc ⟨z, hz⟩
    rw [hF] at this
    simpa using this
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem eval_polyActW_an3 (w : ℕ) (M : Mat2) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) {z : ℂ}
    (hj : jj M z ≠ 0) :
    (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have := (mem_degreeLT.mp hP); exact (natDegree_lt_iff_degree_lt h0).mpr this
  have e : (polyActW w M P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e, eval_finsetSum, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjj : jj M z = (M 1 0 : ℂ) * z + M 1 1 := rfl
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mob, div_pow]
  rw [← hjj]
  have : jj M z ^ w = jj M z ^ (w - i) * jj M z ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp
theorem actF_poly_an3 (N : ℕ) [NeZero N] (w : ℕ) {M : Mat2} (hM : 0 < M.det) (Q : FunN N)
    (hQ : ∀ x, Q x ∈ degreeLT ℂ (w + 1)) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w M (fun x z => (Q x).eval z) y z = (actN N w M Q y).eval z := by
  have hj : jj M z ≠ 0 := jj_ne_zero hM hz
  unfold actF
  show _ = (∑ x ∈ Finset.univ.filter fun x : PVec N => rowAct N x M = y, polyActW w M (Q x)).eval z
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_polyActW_an3 w M (hQ x) hj]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
open scoped MatrixGroups
theorem polyActW_one_an3 (w : ℕ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hP)
  have e : (polyActW w 1 P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C ((1 : Mat2) 0 0 : ℂ) * X + C ((1 : Mat2) 0 1 : ℂ)) ^ i *
      (C ((1 : Mat2) 1 0 : ℂ) * X + C ((1 : Mat2) 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e]
  conv_rhs => rw [Polynomial.as_sum_range' P (w + 1) hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Polynomial.C_mul_X_pow_eq_monomial]
theorem algActN_S_an3 (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : ∀ v, Q v ∈ degreeLT ℂ (w + 1)) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  have hne : matS ≠ (1 : Mat2) := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [matS] at this
  have hsupp : (hk matS - 1 : HeckeAlg).coeff.support ⊆ {matS, 1} := by
    intro M hM
    by_contra hM'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hM'
    apply Finsupp.mem_support_iff.mp hM
    simp [hk, MonoidAlgebra.of_apply, hM'.1, hM'.2, MonoidAlgebra.one_def]
  have e : algActN N w (hk matS - 1) =
      ∑ M ∈ ({matS, 1} : Finset Mat2), ((hk matS - 1 : HeckeAlg).coeff M : ℂ) • actN N w M := by
    unfold algActN
    refine Finset.sum_subset hsupp fun M _ hM => ?_
    rw [Finsupp.notMem_support_iff.mp hM]; simp
  rw [e, Finset.sum_pair hne]
  have c1 : ((hk matS - 1 : HeckeAlg).coeff matS : ℂ) = 1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne]
  have c2 : ((hk matS - 1 : HeckeAlg).coeff 1 : ℂ) = -1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne.symm]
  rw [c1, c2]
  funext y
  have h1 : actN N w 1 Q y = Q y := by
    have hf : (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y) = {y} := by
      ext x; simp [rowAct_one_an3]
    show ∑ x ∈ (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y), polyActW w 1 (Q x) = Q y
    rw [hf, Finset.sum_singleton, polyActW_one_an3 w (hQ y)]
  simp [h1, sub_eq_add_neg]
theorem actF_add_an3 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : actF N w M (fun x z => Φ x z + Ψ x z) y z = actF N w M Φ y z + actF N w M Ψ y z := by
  unfold actF
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring
theorem FamInvAn3.pow_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) (n : ℕ) : FamInvAn3 N w Φ (σ ^ n) := by
  induction n with
  | zero => intro y hy z hz; simpa using actF_one_an3 N w Φ y z
  | succ n ih => rw [pow_succ]; exact ih.mul_an3 h
theorem periodic_of_famInv_T_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (h : FamInvAn3 N w Φ ModularGroup.T) {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    Φ y (z + N) = Φ y z := by
  have h1 := (h.pow_an3 N) y hy z hz
  have hT : (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = !![1, (N : ℤ); 0, 1] := by
    have := ModularGroup.coe_T_zpow (N : ℤ)
    simpa using this
  have hrow : rowAct N y (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = y := by
    rw [hT]
    funext i
    fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h2 := actF_fiber_an3 N w (ModularGroup.T ^ N) Φ y z
  rw [hrow] at h2
  rw [h2] at h1
  rw [hT] at h1
  simpa [jj, mob] using h1
theorem const_of_periodic_an3 (P : ℂ[X]) (N : ℕ) (hN : 0 < N)
    (h : ∀ z : ℂ, 0 < z.im → P.eval (z + N) = P.eval z) : ∃ c, P = C c := by
  refine ⟨P.eval Complex.I, ?_⟩
  have key : ∀ n : ℕ, P.eval (Complex.I + (n * N : ℕ)) = P.eval Complex.I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have him : 0 < (Complex.I + ((n * N : ℕ) : ℂ)).im := by simp
      have := h _ him
      rw [← ih, ← this]
      congr 1
      push_cast
      ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Complex.I + ((n * N : ℕ) : ℂ))
  · intro a b hab
    have := add_left_cancel hab
    have h2 : a * N = b * N := by exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_right hN h2
  · intro n
    have := key n
    simpa using this
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem isPrim_e0_an3 (N : ℕ) [NeZero N] : IsPrimAn3 N (![0, 1] : PVec N) := by
  have hN0 : 0 < N := NeZero.pos N
  unfold IsPrimAn3
  rw [addOrderOf_eq_iff hN0]
  refine ⟨?_, fun m hm hm0 h => ?_⟩
  · funext i
    fin_cases i <;> simp
  · have := congrFun h 1
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, nsmul_eq_mul, mul_one,
      Pi.zero_apply] at this
    have hd := (ZMod.natCast_eq_zero_iff m N).mp (by simpa using this)
    exact absurd (Nat.le_of_dvd hm0 hd) (by omega)
theorem famInv_T_of_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT Φ y z = Φ y z) :
    FamInvAn3 N w Φ ModularGroup.T := by
  have : ((ModularGroup.T : SL(2,ℤ)) : Mat2) = matT := by rw [ModularGroup.coe_T]; rfl
  intro y hy z hz; rw [this]; exact hT y hy z hz
theorem eichFam_not_coboundary (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (hf : f ≠ 0) (Q : FunN N) (hQ : Q ∈ IndT N w) :
    ¬ ∀ x : PVec N, addOrderOf x = N → ∀ z : ℂ, 0 < z.im →
      eichFam N w f x z - actF N w matS (eichFam N w f) x z =
        (algActN N w (hk matS - 1) Q x).eval z := by
  intro H
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  have hQV : ∀ v, Q v ∈ degreeLT ℂ (w + 1) := fun v => (hQ.1 v).1
  have hQT : actN N w matT Q = Q := by
    have := LinearMap.mem_ker.mp hQ.2
    simpa [sub_eq_zero] using this
  set F := eichFam N w f with hF
  have hdata : ∀ x : PVec N, ExpDecayAn3 (famF N ((w:ℤ) + 2) f x) ∧
      DifferentiableOn ℂ (famF N ((w:ℤ) + 2) f x) UHPAn3 := fun x =>
    slash_cuspForm_an3 N hk f (liftSL N x)
  let G : PVec N → ℂ → ℂ := fun x z => F x z + (Q x).eval z
  have hFT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT F y z = F y z :=
    fun y hy z hz => actF_T_eichFam N w f y hy z hz
  have hdetS : 0 < matS.det := by simp [matS, Matrix.det_fin_two]
  have hdetT : 0 < matT.det := by simp [matT, Matrix.det_fin_two]
  have hGS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS G y z = G y z := by
    intro y hy z hz
    have h1 : actF N w matS G y z = actF N w matS F y z + (actN N w matS Q y).eval z := by
      rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
        actF_poly_an3 N w hdetS Q hQV y hz]
    have h2 := H y hy z hz
    rw [algActN_S_an3 N w hQV] at h2
    simp only [LinearMap.sub_apply, Pi.sub_apply, eval_sub] at h2
    rw [h1]
    show _ = F y z + (Q y).eval z
    linear_combination (-1 : ℂ) * h2
  have hGT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT G y z = G y z := by
    intro y hy z hz
    rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
      actF_poly_an3 N w hdetT Q hQV y hz, hQT, hFT y hy z hz]
  have hinv : ∀ σ, FamInvAn3 N w G σ := famInv_of_gen_an3 hGS hGT
  have hFinvT : FamInvAn3 N w F ModularGroup.T := famInv_T_of_an3 hFT
  have hQconst : ∀ x, IsPrimAn3 N x → ∃ c, Q x = C c := by
    intro x hx
    refine const_of_periodic_an3 (Q x) N (NeZero.pos N) fun z hz => ?_
    have h1 := periodic_of_famInv_T_an3 (hinv ModularGroup.T) hx hz
    have h2 := periodic_of_famInv_T_an3 hFinvT hx hz
    simp only [G] at h1
    linear_combination h1 - h2
  have hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (G x) UHPAn3 := by
    intro x hx
    exact (differentiableOn_eich_an3 (hdata x).2 (hdata x).1 w).add
      (Polynomial.differentiable _).differentiableOn
  have hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖G x z‖ ≤ B := by
    intro x hx
    obtain ⟨B1, hB1⟩ := norm_eich_le_an3 (hdata x).1 w
    obtain ⟨c, hc⟩ := hQconst x hx
    refine ⟨1, B1 + ‖c‖, fun z hz hz1 => ?_⟩
    calc ‖G x z‖ ≤ ‖F x z‖ + ‖(Q x).eval z‖ := norm_add_le _ _
      _ ≤ B1 + ‖c‖ := by
        rw [hc, eval_C]
        exact add_le_add (hB1 z hz1) le_rfl
  have hx0 := isPrim_e0_an3 N
  obtain ⟨c, hc⟩ : ∃ c, ∀ z : ℂ, 0 < z.im → G ![0, 1] z = c := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact (family_neg_an3 hinv hhol hbdd _ hx0).2 h0
    · exact ⟨0, (family_neg_an3 hinv hhol hbdd _ hx0).1 h0⟩
  set x0 : PVec N := ![0, 1] with hx0def
  have hP : (C c - Q x0).natDegree ≤ w := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : Q x0 = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (hQV x0))
      omega
  have hzero := eich_poly_zero_an3 (hdata x0).2 (hdata x0).1 w (C c - Q x0) hP (fun z hz => by
    have := hc z hz
    show F x0 z = _
    simp only [G] at this
    rw [eval_sub, eval_C]
    linear_combination this)
  have hσ : liftSL N x0 ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have := liftSL_spec_an3 N x0 hx0 0
    simpa [hx0def] using this
  apply hf
  refine DFunLike.ext _ _ fun τ => ?_
  have h1 := hzero τ τ.2
  have h2 : famF N ((w:ℤ) + 2) f x0 τ = f τ := by
    unfold famF
    rw [dite_eq_left τ.2, slash_eq_of_mem_Gamma0_an3 f _ hσ]
  rw [h2] at h1
  simpa using h1
end RamanujanPeterssonGeneral
end

end

section

noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
def linA (a : Mat2 → ℂ) (ξ : HeckeAlg) : ℂ := ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * a M
theorem linA_eq_sum_of_subset (a : Mat2 → ℂ) (ξ : HeckeAlg) (s : Finset Mat2)
    (hs : ξ.coeff.support ⊆ s) : linA a ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) * a M := by
  unfold linA
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp
theorem linA_add (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ + η) = linA a ξ + linA a η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [linA_eq_sum_of_subset _ _ _ hs,
    linA_eq_sum_of_subset a ξ (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_left,
    linA_eq_sum_of_subset a η (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]
theorem linA_smul (a : Mat2 → ℂ) (c : ℚ) (ξ : HeckeAlg) :
    linA a (c • ξ) = (c : ℂ) * linA a ξ := by
  have hs : (c • ξ).coeff.support ⊆ ξ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [linA_eq_sum_of_subset _ _ _ hs, linA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul]
  simp [mul_assoc]
theorem linA_zero (a : Mat2 → ℂ) : linA a 0 = 0 := by simp [linA]
theorem linA_neg (a : Mat2 → ℂ) (ξ : HeckeAlg) : linA a (-ξ) = - linA a ξ := by
  have := linA_smul a (-1) ξ
  simpa using this
theorem linA_sub (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ - η) = linA a ξ - linA a η := by
  rw [sub_eq_add_neg, linA_add, linA_neg, sub_eq_add_neg]
theorem linA_sum {ι : Type*} (a : Mat2 → ℂ) (s : Finset ι) (g : ι → HeckeAlg) :
    linA a (∑ i ∈ s, g i) = ∑ i ∈ s, linA a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linA_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, linA_add, ih]
theorem linA_single (a : Mat2 → ℂ) (M : Mat2) (c : ℚ) :
    linA a (MonoidAlgebra.single M c) = (c : ℂ) * a M := by
  unfold linA
  rw [MonoidAlgebra.coeff_single]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Finsupp.support_single_ne_zero _ hc]; simp
theorem linA_hk (a : Mat2 → ℂ) (M : Mat2) : linA a (hk M) = a M := by
  have := linA_single a M 1
  simpa [hk, MonoidAlgebra.of_apply] using this
theorem linA_one (a : Mat2 → ℂ) : linA a 1 = a 1 := by
  have : (1 : HeckeAlg) = hk 1 := rfl
  rw [this, linA_hk]
theorem linA_pmEq (a : Mat2 → ℂ) (ha : ∀ M, a (-M) = a M) {ξ η : HeckeAlg} (h : PMEq ξ η) :
    linA a ξ = linA a η := by
  have key : ∀ x ∈ pmSpan, linA a x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨M, rfl⟩
      rw [linA_sub, linA_hk, linA_hk, ha, sub_self]
    · exact linA_zero a
    · intro x y _ _ hx hy
      rw [linA_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [linA_smul, hx, mul_zero]
  have := key _ h
  rw [linA_sub] at this
  exact sub_eq_zero.mp this
theorem linA_mul (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ * η) = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      (ξ.coeff M : ℂ) * (η.coeff N : ℂ) * a (M * N) := by
  have hx : ξ * η = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      MonoidAlgebra.single (M * N) (ξ.coeff M * η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single ξ, ← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    exact Finset.sum_comm
  rw [hx, linA_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [linA_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [linA_single]
  push_cast
  ring
theorem linA_hk_mul (a : Mat2 → ℂ) (M : Mat2) (η : HeckeAlg) :
    linA a (hk M * η) = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * a (M * N) := by
  have hx : hk M * η = ∑ N ∈ η.coeff.support, MonoidAlgebra.single (M * N) (η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.mul_sum, hk, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  rw [hx, linA_sum]
  simp only [linA_single]
theorem matN_mul (L : ℕ) (M N : Mat2) : matN L (M * N) = matN L M * matN L N := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_mul M N
theorem matN_one (L : ℕ) : matN L 1 = 1 := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_one
theorem matN_neg (L : ℕ) (M : Mat2) : matN L (-M) = - matN L M := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_neg M
theorem rowAct_mul (L : ℕ) (x : PVec L) (M N : Mat2) :
    rowAct L x (M * N) = rowAct L (rowAct L x M) N := by
  unfold rowAct
  rw [matN_mul, Matrix.vecMul_vecMul]
theorem rowAct_one (L : ℕ) (x : PVec L) : rowAct L x 1 = x := by
  unfold rowAct
  rw [matN_one, Matrix.vecMul_one]
theorem rowAct_neg (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L x (-M) = - rowAct L x M := by
  unfold rowAct
  rw [matN_neg, Matrix.vecMul_neg]
theorem rowAct_neg_left (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L (-x) M = - rowAct L x M := by
  unfold rowAct
  rw [Matrix.neg_vecMul]
theorem actF_def (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w M Ψ y z = ∑ x with rowAct L x M = y, jj M z ^ w * Ψ x (mob M z) := rfl
theorem algActF_def (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w ξ Ψ y z = linA (fun M => actF L w M Ψ y z) ξ := rfl
theorem algActF_hk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w (hk M) Ψ y z = actF L w M Ψ y z := by
  rw [algActF_def, linA_hk]
theorem jj_one (z : ℂ) : jj 1 z = 1 := by simp [jj]
theorem mob_one (z : ℂ) : mob 1 z = z := by simp [mob, jj_one]
theorem actF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w 1 Ψ y z = Ψ y z := by
  rw [actF_def]
  simp [rowAct_one, jj_one, mob_one, Finset.filter_eq']
theorem algActF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w 1 Ψ y z = Ψ y z := by
  rw [algActF_def, linA_one]; exact actF_one L w Ψ y z
theorem algActF_sub (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (ξ - η) Ψ y z = algActF L w ξ Ψ y z - algActF L w η Ψ y z := by
  simp only [algActF_def, linA_sub]
theorem jj_neg (M : Mat2) (z : ℂ) : jj (-M) z = - jj M z := by
  simp only [jj, Matrix.neg_apply, Int.cast_neg]; ring
theorem mob_neg (M : Mat2) (z : ℂ) : mob (-M) z = mob M z := by
  simp only [mob, jj_neg, Matrix.neg_apply, Int.cast_neg]
  have h1 : (-(M 0 0 : ℂ)) * z + -(M 0 1 : ℂ) = -((M 0 0 : ℂ) * z + M 0 1) := by ring
  rw [h1, neg_div_neg_eq]
theorem actF_neg (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w (-M) Ψ y z = actF L w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg, hw.neg_pow]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x _
    rw [hΨ]
theorem algActF_pmEq (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) {ξ η : HeckeAlg} (h : PMEq ξ η)
    (Ψ : PVec L → ℂ → ℂ) (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ y z = algActF L w η Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg L w hw M Ψ hΨ y z) h
theorem actF_even (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w M Ψ (-y) z = actF L w M Ψ y z := by
  rw [actF_def, actF_def]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
theorem algActF_even (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ (-y) z = algActF L w ξ Ψ y z := by
  simp only [algActF_def, actF_even L w _ Ψ hΨ y z]
theorem mob_mul (M N : Mat2) (z : ℂ) (hN : jj N z ≠ 0) : mob (M * N) z = mob M (mob N z) := by
  set v := mob N z with hv
  have hj : jj (M * N) z = jj M v * jj N z := jj_mul M N z hN
  by_cases hM : jj M v = 0
  · have h0 : jj (M * N) z = 0 := by rw [hj, hM, zero_mul]
    simp [mob, h0, hM]
  · have : ((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ) = ((M 0 0 : ℂ) * v + M 0 1) * jj N z := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hv, mob]
      unfold jj at hN ⊢
      field_simp
      ring
    unfold mob
    rw [this, hj]
    exact mul_div_mul_right _ _ hN
theorem actF_mul (L : ℕ) [NeZero L] (w : ℕ) (M N : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) (hN : jj N z ≠ 0) :
    actF L w (M * N) Ψ y z = actF L w N (actF L w M Ψ) y z := by
  classical
  have hrhs : actF L w N (actF L w M Ψ) y z =
      ∑ u ∈ Finset.univ.filter (fun u => rowAct L u N = y),
        ∑ x ∈ Finset.univ.filter (fun x => rowAct L x M = u),
          jj N z ^ w * (jj M (mob N z) ^ w * Ψ x (mob M (mob N z))) := by
    rw [actF_def]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [actF_def, Finset.mul_sum]
  rw [hrhs, actF_def,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x => rowAct L x (M * N) = y)
      (t := Finset.univ.filter fun u => rowAct L u N = y) (g := fun x => rowAct L x M)
      (by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [rowAct_mul] at hx)]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine Finset.sum_congr ?_ fun x _ => ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [rowAct_mul, h, hu], h⟩
  · have hj : jj (M * N) z = jj M (mob N z) * jj N z := jj_mul M N z hN
    rw [hj, mob_mul M N z hN, mul_pow]
    ring
theorem actF_algActF (L : ℕ) [NeZero L] (w : ℕ) (N : Mat2) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    actF L w N (algActF L w ξ Ψ) y z =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF L w N (actF L w M Ψ) y z := by
  rw [actF_def]
  simp only [algActF_def, linA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [actF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
theorem algActF_mul (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ N ∈ η.coeff.support, jj N z ≠ 0) :
    algActF L w (ξ * η) Ψ y z = algActF L w η (algActF L w ξ Ψ) y z := by
  rw [algActF_def, linA_mul]
  simp only [algActF_def, linA, actF_algActF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun M _ => ?_
  rw [actF_mul L w M N Ψ y z (h N hN)]
  ring
theorem algActF_congr (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ Ψ' : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ M ∈ ξ.coeff.support, ∀ x, Ψ x (mob M z) = Ψ' x (mob M z)) :
    algActF L w ξ Ψ y z = algActF L w ξ Ψ' y z := by
  simp only [algActF_def, linA]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [actF_def]
  rw [Finset.sum_congr rfl fun x _ => by rw [h M hM x]]
theorem algActF_const_smul (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (c : ℂ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (fun x t => c * Ψ x t) y z = c * algActF L w ξ Ψ y z := by
  simp only [algActF_def, linA, Finset.mul_sum, actF_def]
  refine Finset.sum_congr rfl fun M _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring
theorem jj_T_mul (N : Mat2) (z : ℂ) : jj (matT * N) z = jj N z := by
  simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
theorem actF_T_mul (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (N : Mat2) (y : PVec L)
    (z : ℂ) : actF L w (matT * N) Ψ y z = actF L w N Ψ y z := by
  by_cases hN : jj N z = 0
  · have h1 : jj (matT * N) z = 0 := by rw [jj_T_mul, hN]
    simp only [actF_def, mob, h1, hN, div_zero, h0, mul_zero, Finset.sum_const_zero]
  · rw [actF_mul L w matT N Ψ y z hN]
    have : actF L w matT Ψ = Ψ := funext fun y => funext fun z => hT y z
    rw [this]
theorem algActF_one_sub_T_mul (L : ℕ) [NeZero L] (w : ℕ) (η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (y : PVec L) (z : ℂ) :
    algActF L w ((1 - hk matT) * η) Ψ y z = 0 := by
  rw [sub_mul, one_mul, algActF_sub, algActF_def, algActF_def, linA_hk_mul, sub_eq_zero]
  unfold linA
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [actF_T_mul L w Ψ hT h0 N y z]
end RamanujanPeterssonGeneral.An4
end

noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
def GoodMat (L : ℕ) (M : Mat2) : Prop := 0 < M.det ∧ IsUnit ((M.det : ℤ) : ZMod L)
def GoodAlg (L : ℕ) (ξ : HeckeAlg) : Prop := ∀ M ∈ ξ.coeff.support, GoodMat L M
theorem GoodAlg.add {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ + η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_add] at hN
  rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem GoodAlg.sub {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ - η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_sub] at hN
  rcases Finset.mem_union.mp (Finsupp.support_sub hN) with h | h
  · exact hξ N h
  · exact hη N h
theorem GoodAlg.hk {L : ℕ} {M : Mat2} (hM : GoodMat L M) : GoodAlg L (hk M) := by
  intro N hN
  have : N = M := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN
  rw [this]; exact hM
theorem GoodAlg.one {L : ℕ} : GoodAlg L 1 := by
  have : (1 : HeckeAlg) = RamanujanPetersson.hk 1 := rfl
  rw [this]
  exact GoodAlg.hk ⟨by simp, by simp⟩
theorem GoodAlg.sum {L : ℕ} {ι : Type*} (s : Finset ι) {g : ι → HeckeAlg}
    (h : ∀ i ∈ s, GoodAlg L (g i)) : GoodAlg L (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro N hN; simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem GoodAlg.of_supportedDet {L : ℕ} {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit ((n : ℤ) : ZMod L))
    {ξ : HeckeAlg} (h : SupportedDet n ξ) : GoodAlg L ξ := by
  intro N hN
  refine ⟨?_, ?_⟩
  · rw [h N hN]; exact_mod_cast hn
  · rw [h N hN]; exact hu
theorem SupportedDet_heckeInfty (n : ℕ) : SupportedDet n (heckeInfty n) := by
  intro N hN
  unfold heckeInfty at hN
  have key : ∀ (s : Finset ℕ) (g : ℕ → HeckeAlg), (∀ a ∈ s, SupportedDet n (g a)) →
      SupportedDet n (∑ a ∈ s, g a) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => intro N hN; simp at hN
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro N hN
      rw [MonoidAlgebra.coeff_add] at hN
      rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
      · exact hg a (Finset.mem_insert_self _ _) N h
      · exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) N h
  refine key _ _ (fun a ha => key _ _ (fun b _ N' hN' => ?_)) N hN
  have : N' = !![(a : ℤ), b; 0, (n / a : ℕ)] := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN'
  rw [this, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  have hd : a ∣ n := Nat.dvd_of_mem_divisors ha
  simp
  exact_mod_cast Nat.mul_div_cancel' hd
theorem det_pScal (s : ℕ) : (pScal s).det = (s : ℤ) ^ 2 := by
  simp [pScal, Matrix.det_fin_two, sq]
theorem unit_natCast_of_not_dvd (L p : ℕ) [Fact p.Prime] (h : ¬ p ∣ L) :
    IsUnit ((p : ℤ) : ZMod L) := by
  have : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).mpr
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr h)
  simpa using this
theorem mob_im_eq (M : Mat2) (z : ℂ) :
    (mob M z).im = (M.det : ℝ) * z.im / Complex.normSq (jj M z) := by
  by_cases hj : jj M z = 0
  · simp [mob, hj]
  · unfold mob
    rw [Complex.div_im]
    simp only [jj, Matrix.det_fin_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.normSq_apply]
    have hns0 : Complex.normSq (jj M z) ≠ 0 := (Complex.normSq_pos.mpr hj).ne'
    have hns : ((M 1 0 : ℝ) * z.re + M 1 1) * ((M 1 0 : ℝ) * z.re + M 1 1) +
        (M 1 0 : ℝ) * z.im * ((M 1 0 : ℝ) * z.im) ≠ 0 := by
      simpa [Complex.normSq_apply, jj] using hns0
    push_cast
    field_simp
    ring
theorem mob_im_pos_iff {M : Mat2} (hM : 0 < M.det) (z : ℂ) : 0 < (mob M z).im ↔ 0 < z.im := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    rw [mob_im_eq] at h
    have h1 : (M.det : ℝ) * z.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hM.le) hz
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h1 (Complex.normSq_nonneg _)))
  · exact fun hz => mob_im hM hz
theorem addOrderOf_rowAct (L : ℕ) [NeZero L] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod L))
    (x : PVec L) : addOrderOf (rowAct L x M) = addOrderOf x := by
  have hdet : (matN L M).det = ((M.det : ℤ) : ZMod L) := by
    unfold matN
    have := (Int.castRingHom (ZMod L)).map_det M
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hu : IsUnit (matN L M).det := hdet ▸ hM
  let f : PVec L →+ PVec L :=
    { toFun := fun x => Matrix.vecMul x (matN L M)
      map_zero' := Matrix.zero_vecMul _
      map_add' := fun a b => Matrix.add_vecMul _ _ _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : Matrix.vecMul (Matrix.vecMul a (matN L M)) (matN L M)⁻¹ =
        Matrix.vecMul (Matrix.vecMul b (matN L M)) (matN L M)⁻¹ := by
      show Matrix.vecMul (f a) _ = Matrix.vecMul (f b) _
      rw [hab]
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu,
      Matrix.vecMul_one, Matrix.vecMul_one] at h1
  exact addOrderOf_injective f hinj x
def msk (L : ℕ) (Ψ : PVec L → ℂ → ℂ) : PVec L → ℂ → ℂ :=
  fun x z => if addOrderOf x = L ∧ 0 < z.im then Ψ x z else 0
theorem actF_msk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (hM : GoodMat L M) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) : actF L w M (msk L Ψ) y z = msk L (actF L w M Ψ) y z := by
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · rw [msk, ite_eq_left h, actF_def, actF_def]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x = L := by rw [← addOrderOf_rowAct L M hM.2 x, hx]; exact h.1
    simp [msk, hx', (mob_im_pos_iff hM.1 z).mpr h.2]
  · rw [msk, ite_eq_right h, actF_def]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have : ¬ (addOrderOf x = L ∧ 0 < (mob M z).im) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [← hx, addOrderOf_rowAct L M hM.2 x]; exact h1,
        (mob_im_pos_iff hM.1 z).mp h2⟩
    simp [msk, this]
theorem algActF_msk (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (hξ : GoodAlg L ξ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (msk L Ψ) y z = msk L (algActF L w ξ Ψ) y z := by
  simp only [algActF_def, linA]
  rw [Finset.sum_congr rfl fun M hM => by rw [actF_msk L w M (hξ M hM)]]
  unfold msk
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · simp [h, algActF_def, linA]
  · simp [h]
end RamanujanPeterssonGeneral.An4
end

noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
theorem sum_form_w (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  have h : P.natDegree < w + 1 := by
    rw [Polynomial.mem_degreeLT] at hP
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
  conv_lhs => rw [Polynomial.as_sum_range' P (w + 1) h]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]
theorem polyActW_eval (w : ℕ) (M : Mat2) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) (z : ℂ)
    (hz : jj M z ≠ 0) : (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  conv_rhs => rw [sum_form_w w P hP]
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ w = jj M z ^ i * jj M z ^ (w - i) := by rw [← pow_add]; congr 1; omega
  unfold mob
  rw [this, div_pow]
  field_simp
  unfold jj
  ring
theorem actN_eval (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ) (hz : jj M z ≠ 0) :
    (actN L w M Φ y).eval z = actF L w M (fun x t => (Φ x).eval t) y z := by
  show (∑ x with rowAct L x M = y, polyActW w M (Φ x)).eval z = _
  rw [eval_finsetSum, actF_def]
  exact Finset.sum_congr rfl fun x _ => polyActW_eval w M _ (hΦ x) z hz
theorem algActN_eval (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ)
    (hz : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    (algActN L w ξ Φ y).eval z = algActF L w ξ (fun x t => (Φ x).eval t) y z := by
  rw [algActF_def, linA]
  unfold algActN
  rw [LinearMap.sum_apply, Finset.sum_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, Polynomial.eval_smul,
    actN_eval L w M Φ hΦ y z (hz M hM), smul_eq_mul]
theorem funN_ext_upper {L : ℕ} {Φ Φ' : FunN L}
    (h : ∀ y z, 0 < z.im → (Φ y).eval z = (Φ' y).eval z) : Φ = Φ' :=
  funext fun y => eq_of_eval_eq_on_upper (h y)
end RamanujanPeterssonGeneral.An4
end

section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm
theorem exists_lift_row (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set c : ℕ := if (x 0).val = 0 then N else (x 0).val with hc
  set d₀ : ℕ := (x 1).val with hd₀
  have hcpos : 0 < c := by
    rw [hc]; split_ifs with h
    · exact hN
    · omega
  have hcc : ((c : ℕ) : ZMod N) = x 0 := by
    rw [hc]; split_ifs with h
    · rw [ZMod.natCast_self]
      have : x 0 = 0 := by simpa [ZMod.val_eq_zero] using h
      exact this.symm
    · exact ZMod.natCast_zmod_val _
  have hdd : ((d₀ : ℕ) : ZMod N) = x 1 := ZMod.natCast_zmod_val _
  have key : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ d₀ → ¬ p ∣ N := by
    intro p hp hpc hpd hpN
    have h0 : (N / p) • x = 0 := by
      ext i
      fin_cases i
      · obtain ⟨k, hk⟩ := hpc
        have : ((N / p : ℕ) : ZMod N) * x 0 = 0 := by
          rw [← hcc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          refine ⟨k, ?_⟩
          rw [hk]
          obtain ⟨m, hm⟩ := hpN
          rw [hm, Nat.mul_div_cancel_left _ hp.pos]
          ring
        simpa [nsmul_eq_mul] using this
      · obtain ⟨k, hk⟩ := hpd
        have : ((N / p : ℕ) : ZMod N) * x 1 = 0 := by
          rw [← hdd, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          refine ⟨k, ?_⟩
          rw [hk]
          obtain ⟨m, hm⟩ := hpN
          rw [hm, Nat.mul_div_cancel_left _ hp.pos]
          ring
        simpa [nsmul_eq_mul] using this
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hx] at hdvd
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos) hdvd
    have : N / p < N := Nat.div_lt_self hN hp.one_lt
    omega
  classical
  set t : ℕ := ∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ d₀), p with ht
  set d : ℕ := d₀ + t * N with hd
  have hcop : Nat.Coprime c d := by
    refine Nat.coprime_of_dvd fun p hp hpc hpd => ?_
    by_cases hpd₀ : p ∣ d₀
    · have h1 : p ∣ t * N := (Nat.dvd_add_right hpd₀).mp hpd
      rcases hp.dvd_mul.mp h1 with h2 | h2
      · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h2
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp hq).1)).mp hpq
        exact (Finset.mem_filter.mp hq).2 (this ▸ hpd₀)
      · exact key p hp hpc hpd₀ h2
    · have hmem : p ∈ c.primeFactors.filter (fun p => ¬ p ∣ d₀) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpc, hcpos.ne'⟩, hpd₀⟩
      have h1 : p ∣ t := Finset.dvd_prod_of_mem _ hmem
      exact hpd₀ ((Nat.dvd_add_left (h1.mul_right N)).mp hpd)
  have hcopZ : IsCoprime (c : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨g, hg0, hg1⟩ := hcopZ.exists_SL2_row 1
  refine ⟨g, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hg0]; simpa using hcc
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hg1, hd]
    push_cast
    rw [hdd]
    simp
theorem liftSL_row (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    (fun i => ((liftSL N x 1 i : ℤ) : ZMod N)) = x :=
  Classical.epsilon_spec (p := fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x)
    (exists_lift_row N x hx)
theorem mul_inv_mem_Gamma0 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) : γ' * γ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem]
  have : (γ' * γ⁻¹) 1 0 = γ' 1 0 * γ 1 1 - γ' 1 1 * γ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  rw [this]
  push_cast
  rw [h0, h1]
  ring
theorem famF_neg (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (x : PVec N)
    (hx : addOrderOf x = N) (z : ℂ) : famF N k f (-x) z = famF N k f x z := by
  unfold famF
  split_ifs with h
  · have hx' : addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    have r1 := liftSL_row N x hx
    have r2 := liftSL_row N (-x) hx'
    have hmem : liftSL N (-x) * (liftSL N x)⁻¹ ∈ Gamma0 N := by
      refine mul_inv_mem_Gamma0 N _ _ (-1) ?_ ?_
      · have := congrFun r2 0
        have h' := congrFun r1 0
        rw [this, h']; simp
      · have := congrFun r2 1
        have h' := congrFun r1 1
        rw [this, h']; simp
    have hinv : (⇑f ∣[k] (liftSL N (-x) * (liftSL N x)⁻¹)) = ⇑f :=
      SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ _)
        (Subgroup.mem_map_of_mem _ hmem)
    have : liftSL N (-x) = (liftSL N (-x) * (liftSL N x)⁻¹) * liftSL N x := by group
    conv_lhs => rw [this, SlashAction.slash_mul, hinv]
  · rfl
theorem eichFam_neg (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) : eichFam N w f (-x) = eichFam N w f x := by
  unfold eichFam
  have : famF N ((w : ℤ) + 2) f (-x) = famF N ((w : ℤ) + 2) f x :=
    funext (famF_neg N _ f x hx)
  rw [this]
end RamanujanPeterssonGeneral.An4
end

noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset CongruenceSubgroup
variable (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
def Fm : PVec N → ℂ → ℂ := msk N (eichFam N w f)
theorem Fm_even (x : PVec N) (z : ℂ) : Fm N w f (-x) z = Fm N w f x z := by
  unfold Fm msk
  by_cases hx : addOrderOf x = N
  · have hx' : addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    simp [hx, hx', eichFam_neg N w f x hx]
  · have hx' : ¬ addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    simp [hx, hx']
theorem Fm_zero (x : PVec N) : Fm N w f x 0 = 0 := by simp [Fm, msk]
theorem goodMat_T : GoodMat N matT := ⟨by simp [matT, Matrix.det_fin_two], by simp [matT, Matrix.det_fin_two]⟩
theorem goodMat_S : GoodMat N matS := ⟨by simp [matS, Matrix.det_fin_two], by simp [matS, Matrix.det_fin_two]⟩
theorem Fm_T (y : PVec N) (z : ℂ) : actF N w matT (Fm N w f) y z = Fm N w f y z := by
  unfold Fm
  rw [actF_msk N w matT (goodMat_T N) _ y z]
  unfold msk
  split_ifs with h
  · exact actF_T_eichFam N w f y h.1 z h.2
  · rfl
theorem Fm_hecke (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (y : PVec N) (z : ℂ) :
    algActF N w (heckeInfty p) (Fm N w f) y z = c * Fm N w f y z := by
  have hg : GoodAlg N (heckeInfty p) :=
    GoodAlg.of_supportedDet (Fact.out : p.Prime).one_lt.le (unit_natCast_of_not_dvd N p hpN)
      (SupportedDet_heckeInfty p)
  unfold Fm
  rw [algActF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact algActF_heckeInfty_eichFam N w hw p hpN f c he y h.1 z h.2
  · simp
theorem Fm_diamond (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (y : PVec N) (z : ℂ) :
    algActF N w (hk (pScal p)) (Fm N w f) y z = (p : ℂ) ^ w * Fm N w f y z := by
  have hg : GoodMat N (pScal p) := by
    refine ⟨?_, ?_⟩
    · rw [det_pScal]; have := (Fact.out : p.Prime).pos; positivity
    · rw [det_pScal]
      have := (unit_natCast_of_not_dvd N p hpN).pow 2
      simpa using this
  unfold Fm
  rw [algActF_hk, actF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · exact actF_pScal_eichFam N w p hpN f y h.1 z h.2
  · simp
def Pfam (hw : Even w) : FunN N := fun x =>
  if h : addOrderOf x = N then Classical.choose (exists_poly_eichFam_S N w hw f x h) else 0
theorem Pfam_mem (hw : Even w) (x : PVec N) : Pfam N w f hw x ∈ degreeLT ℂ (w + 1) := by
  unfold Pfam
  split_ifs with h
  · exact (Classical.choose_spec (exists_poly_eichFam_S N w hw f x h)).1
  · exact zero_mem _
theorem Pfam_spec (hw : Even w) (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    eichFam N w f x z - actF N w matS (eichFam N w f) x z = (Pfam N w f hw x).eval z := by
  unfold Pfam
  rw [dite_eq_left hx]
  exact (Classical.choose_spec (exists_poly_eichFam_S N w hw f x hx)).2 z hz
theorem Pfam_eq_alg (hw : Even w) (x : PVec N) (z : ℂ) (hz : 0 < z.im) :
    (Pfam N w f hw x).eval z = algActF N w (1 - hk matS) (Fm N w f) x z := by
  rw [algActF_sub, algActF_one, algActF_hk]
  unfold Fm
  rw [actF_msk N w matS (goodMat_S N)]
  unfold msk
  by_cases h : addOrderOf x = N
  · rw [ite_eq_left ⟨h, hz⟩, ite_eq_left ⟨h, hz⟩, Pfam_spec N w f hw x h z hz]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    unfold Pfam
    rw [dite_eq_right h]; simp
theorem posDet_oneSubS : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
theorem Pfam_algActN (hw : Even w) (ξ : HeckeAlg) (hξ : PosDet ξ) (y : PVec N) (z : ℂ)
    (hz : 0 < z.im) :
    (algActN N w ξ (Pfam N w f hw) y).eval z =
      algActF N w ((1 - hk matS) * ξ) (Fm N w f) y z := by
  rw [algActN_eval N w ξ _ (Pfam_mem N w f hw) y z (hξ.jj hz),
    algActF_mul N w _ ξ _ y z (hξ.jj hz)]
  exact algActF_congr N w ξ _ _ y z (fun M hM x => Pfam_eq_alg N w f hw x _ (hξ.mob hz M hM))
theorem Pfam_mem_VN (hw : Even w) : Pfam N w f hw ∈ VN N w := by
  intro v
  refine ⟨Pfam_mem N w f hw v, fun h => ?_, ?_⟩
  · unfold Pfam; rw [dite_eq_right h]
  · have : Pfam N w f hw (-v) = Pfam N w f hw v := by
      refine funN_ext_upper (L := N) (Φ := fun _ => Pfam N w f hw (-v)) (Φ' := fun _ => Pfam N w f hw v)
        (fun y z hz => ?_) |> fun h => congrFun h v
      rw [Pfam_eq_alg N w f hw _ z hz, Pfam_eq_alg N w f hw _ z hz,
        algActF_even N w _ _ (Fm_even N w f)]
    exact this
theorem algActF_zero_alg (ψ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    algActF N w 0 ψ y z = 0 := by
  rw [algActF_def, linA_zero]
theorem Pfam_kill (hw : Even w) (ξ : HeckeAlg) (hξ : PosDet ξ)
    (hp : PMEq ((1 - hk matS) * ξ) 0 ∨ ∃ η, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    algActN N w ξ (Pfam N w f hw) = 0 := by
  have : algActN N w ξ (Pfam N w f hw) = (0 : FunN N) :=
    funN_ext_upper (fun y z hz => by
      rw [Pfam_algActN N w f hw ξ hξ y z hz]
      show _ = (0 : ℂ[X]).eval z
      rw [eval_zero]
      rcases hp with hp | ⟨η, hη⟩
      · rw [algActF_pmEq N w hw hp _ (Fm_even N w f), algActF_zero_alg]
      · rw [algActF_pmEq N w hw hη _ (Fm_even N w f),
          algActF_one_sub_T_mul N w η _ (Fm_T N w f) (Fm_zero N w f)])
  exact this
theorem Pfam_mem_WN (hw : Even w) : Pfam N w f hw ∈ WN N w := by
  refine ⟨⟨Pfam_mem_VN N w f hw, ?_⟩, ?_⟩
  · show algActN N w _ (Pfam N w f hw) = 0
    exact Pfam_kill N w f hw _
      (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num))) (Or.inl pmEq_S)
  · show algActN N w _ (Pfam N w f hw) = 0
    exact Pfam_kill N w f hw _
      ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
        (PosDet.hk (by rw [det_matUU]; norm_num))) (Or.inr ⟨_, pmEq_U⟩)
theorem Pfam_eigen (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ)
    (he : IsHeckeEigenformAt f p c) (ξ : HeckeAlg) (hS : SupportedDet p ξ) (hA : PropA p ξ) :
    algActN N w ξ (Pfam N w f hw) = c • Pfam N w f hw := by
  obtain ⟨η, hη⟩ := hA
  have hξ : PosDet ξ := PosDet.of_supportedDet (Fact.out : p.Prime).one_lt.le hS
  have hT : PosDet (heckeInfty p) := heckeInfty_posDet p (Fact.out : p.Prime).one_lt.le
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam_algActN N w f hw ξ hξ y z hz]
  have step : algActF N w ((1 - hk matS) * ξ) (Fm N w f) y z =
      algActF N w (heckeInfty p * (1 - hk matS)) (Fm N w f) y z := by
    have h1 := algActF_pmEq N w hw hη (Fm N w f) (Fm_even N w f) y z
    rw [algActF_sub, algActF_one_sub_T_mul N w η _ (Fm_T N w f) (Fm_zero N w f)] at h1
    linear_combination h1
  rw [step, algActF_mul N w _ _ _ y z (posDet_oneSubS.jj hz)]
  have : algActF N w (1 - hk matS) (algActF N w (heckeInfty p) (Fm N w f)) y z =
      algActF N w (1 - hk matS) (fun x t => c * Fm N w f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => Fm_hecke N w f hw p hpN c he x _)
  rw [this, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul, Pfam_eq_alg N w f hw y z hz]
theorem pScal_commute (p : ℕ) (M : Mat2) : hk (pScal p) * hk M = hk M * hk (pScal p) := by
  rw [hk_mul, hk_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
theorem Pfam_diamond (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    algActN N w (hk (pScal p)) (Pfam N w f hw) = (p : ℂ) ^ w • Pfam N w f hw := by
  have hξ : PosDet (hk (pScal p)) :=
    PosDet.hk (by rw [det_pScal]; have := (Fact.out : p.Prime).pos; positivity)
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam_algActN N w f hw _ hξ y z hz]
  have e : (1 - hk matS) * hk (pScal p) = hk (pScal p) * (1 - hk matS) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, pScal_commute]
  rw [e, algActF_mul N w _ _ _ y z (posDet_oneSubS.jj hz)]
  have : algActF N w (1 - hk matS) (algActF N w (hk (pScal p)) (Fm N w f)) y z =
      algActF N w (1 - hk matS) (fun x t => (p : ℂ) ^ w * Fm N w f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => Fm_diamond N w f p hpN x _)
  rw [this, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul, Pfam_eq_alg N w f hw y z hz]
end RamanujanPeterssonGeneral.An4
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
namespace An4
theorem opV_mk (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w)
    (hC : ∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w) (Φ : WN N w) :
    opV N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk (⟨algActN N w ξ Φ, hW Φ Φ.2⟩ : WN N w) := by
  have hres : restrictOp (WN N w) (algActN N w ξ) = (algActN N w ξ).restrict hW := by
    unfold restrictOp; rw [dite_eq_left hW]
  have h : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) := by
    intro Φ' hΦ'
    rw [Submodule.mem_comap, hres]
    exact hC _ hΦ'
  unfold opV
  rw [dite_eq_left h, Submodule.mapQ_apply, hres]
  rfl
end An4
theorem exists_eigen_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ) (hf : f ≠ 0)
    (he : IsHeckeEigenformAt f p c) :
    ∃ v : VMod N w, v ≠ 0 ∧ opV N w (pzT p) v = c • v ∧ opV N w (Dalg p w) v = v := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpN
  let Φ : WN N w := ⟨An4.Pfam N w f hw, An4.Pfam_mem_WN N w f hw⟩
  refine ⟨Submodule.Quotient.mk Φ, ?_, ?_, ?_⟩
  · intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨Q, hQ, hQe⟩ := h
    refine eichFam_not_coboundary N w hw f hf Q hQ fun x hx z hz => ?_
    rw [An4.Pfam_spec N w f hw x hx z hz]
    have : algActN N w (hk matS - 1) Q = An4.Pfam N w f hw := hQe
    rw [this]
  · have hpz : pzT p = pzElem p hp1 := dite_eq_left hp1
    have hS := pzElem_supported p hp1
    have hA := pzElem_propA p hp1
    have hB := pzElem_propB p hp1
    rw [hpz, An4.opV_mk N w _ (algActN_mem_WN N w hw p hcop _ hS hB)
      (algActN_mem_CN N w hw p hp1 hcop _ hS hA), ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (An4.Pfam_eigen N w f hw p hpN c he _ hS hA)
  · have hW : ∀ Ψ ∈ WN N w, algActN N w (Dalg p w) Ψ ∈ WN N w := by
      intro Ψ hΨ
      rw [Dalg, algActN_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (algActN_pScal_mem_WN N w hw p hcop Ψ hΨ)
    have hC : ∀ Ψ ∈ CN N w, algActN N w (Dalg p w) Ψ ∈ CN N w := by
      intro Ψ hΨ
      rw [Dalg, algActN_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (algActN_pScal_mem_CN N w hw p hcop Ψ hΨ)
    rw [An4.opV_mk N w _ hW hC]
    congr 1
    refine Subtype.ext ?_
    show algActN N w (Dalg p w) (An4.Pfam N w f hw) = An4.Pfam N w f hw
    rw [Dalg, algActN_smul, LinearMap.smul_apply, An4.Pfam_diamond N w f hw p hpN, smul_smul]
    have : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ this), one_smul]
end RamanujanPeterssonGeneral
end

end
end
