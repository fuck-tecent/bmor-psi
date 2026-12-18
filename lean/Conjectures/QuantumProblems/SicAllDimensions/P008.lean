import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P004
import Conjectures.QuantumProblems.SicAllDimensions.P007

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC.BinaryQF
def gl2zAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) (Q : BinaryQF) : BinaryQF :=
  let detM := M.det
  let α := M 0 0
  let β := M 0 1
  let γ := M 1 0
  let δ := M 1 1
  { a := detM * (Q.a * α ^ 2 + Q.b * α * γ + Q.c * γ ^ 2)
    b := detM * (2 * Q.a * α * β + Q.b * (α * δ + β * γ) + 2 * Q.c * γ * δ)
    c := detM * (Q.a * β ^ 2 + Q.b * β * δ + Q.c * δ ^ 2) }
@[simp]
lemma gl2zAction_one (Q : BinaryQF) :
    gl2zAction (1 : (Matrix (Fin 2) (Fin 2) ℤ)) Q = Q := by
  change BinaryQF.mk _ _ _ = BinaryQF.mk _ _ _
  congr 1 <;> simp
lemma gl2zAction_mul (M N : (Matrix (Fin 2) (Fin 2) ℤ)) (Q : BinaryQF) :
    gl2zAction (M * N) Q = gl2zAction N (gl2zAction M Q) := by
  apply toQuadraticForm_injective
  apply QuadraticMap.ext
  intro v
  simp only [toQuadraticForm_apply]
  simp [gl2zAction, eval, Matrix.mul_apply, Matrix.det_mul, Fin.sum_univ_two]
  ring
lemma mul_twiceSQ_gl2zAction
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) (Q : BinaryQF) :
    M * (gl2zAction M Q).twiceSQ = M.det ^ 2 • (Q.twiceSQ * M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twiceSQ, gl2zAction, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.det_fin_two, Matrix.vecMul, dotProduct] <;> ring
instance : MulAction (GL (Fin 2) ℤ)ᵐᵒᵖ BinaryQF where
  smul M Q := gl2zAction (M.unop : (Matrix (Fin 2) (Fin 2) ℤ)) Q
  one_smul Q := gl2zAction_one Q
  mul_smul M N Q := by
    change gl2zAction (((M * N).unop : GL (Fin 2) ℤ) : (Matrix (Fin 2) (Fin 2) ℤ)) Q =
      gl2zAction (M.unop : (Matrix (Fin 2) (Fin 2) ℤ))
        (gl2zAction (N.unop : (Matrix (Fin 2) (Fin 2) ℤ)) Q)
    rw [MulOpposite.unop_mul, Matrix.GeneralLinearGroup.coe_mul]
    exact gl2zAction_mul (N.unop : (Matrix (Fin 2) (Fin 2) ℤ))
      (M.unop : (Matrix (Fin 2) (Fin 2) ℤ)) Q
private lemma coe_mul_twiceSQ_gl2zAction (M : GL (Fin 2) ℤ) (Q : BinaryQF) :
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) * (gl2zAction M Q).twiceSQ =
      Q.twiceSQ * (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have h := mul_twiceSQ_gl2zAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q
  rcases gl_det_eq_one_or_neg_one M with hdet | hdet <;> simpa [hdet] using h
def stabilityGroup (Q : BinaryQF) : Subgroup (GL (Fin 2) ℤ) :=
  (MulAction.stabilizer (GL (Fin 2) ℤ)ᵐᵒᵖ Q).unop
@[simp]
lemma mem_stabilityGroup_iff {Q : BinaryQF} {M : GL (Fin 2) ℤ} :
    M ∈ stabilityGroup Q ↔ gl2zAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q = Q :=
  Iff.rfl
lemma mem_stabilityGroup_iff_commute_twiceSQ {Q : BinaryQF} {M : GL (Fin 2) ℤ} :
    M ∈ stabilityGroup Q ↔
      Commute Q.twiceSQ (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [mem_stabilityGroup_iff]
  constructor
  · intro hfix
    have h := coe_mul_twiceSQ_gl2zAction M Q
    rw [hfix] at h
    exact h.symm
  · intro hcomm
    apply twiceSQ_injective
    have h := (coe_mul_twiceSQ_gl2zAction M Q).trans hcomm.eq
    have h' := congrArg
      (fun A : (Matrix (Fin 2) (Fin 2) ℤ) => (M⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)) * A) h
    simpa [Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] using h'
def stabilityGroupSL (Q : BinaryQF) : Subgroup SL(2, ℤ) :=
  (stabilityGroup Q).comap Matrix.SpecialLinearGroup.toGL
def stabilityGroupLevel (Q : BinaryQF) (d : ℕ) : Subgroup SL(2, ℤ) :=
  stabilityGroupSL Q ⊓ CongruenceSubgroup.Gamma d
@[simp]
lemma mem_stabilityGroupLevel_iff {d : ℕ} {Q : BinaryQF} {M : SL(2, ℤ)} :
    M ∈ stabilityGroupLevel Q d ↔
      gl2zAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q = Q ∧
        M ∈ CongruenceSubgroup.Gamma d :=
  Iff.rfl
end SIC.BinaryQF
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC.BinaryQF
lemma IsPrimitive.exists_linear_combination {Q : BinaryQF} (hQ : Q.IsPrimitive) :
    ∃ x y z : ℤ, x * Q.a + y * Q.b + z * Q.c = 1 := by
  have hab := Int.gcd_eq_gcd_ab Q.a Q.b
  have habc := Int.gcd_eq_gcd_ab (Int.gcd Q.a Q.b) Q.c
  rw [show Int.gcd (Int.gcd Q.a Q.b) Q.c = 1 from hQ] at habc
  refine ⟨Int.gcdA (Int.gcd Q.a Q.b) Q.c * Int.gcdA Q.a Q.b,
    Int.gcdA (Int.gcd Q.a Q.b) Q.c * Int.gcdB Q.a Q.b,
    Int.gcdB (Int.gcd Q.a Q.b) Q.c, ?_⟩
  nth_rw 1 [hab] at habc
  norm_num only [Int.natCast_one] at habc
  linear_combination -habc
private lemma commute_twiceSQ_entries {Q : BinaryQF}
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : Commute Q.twiceSQ M) :
    Q.a * M 0 1 + Q.c * M 1 0 = 0 ∧
      Q.b * M 1 0 = Q.a * (M 1 1 - M 0 0) ∧
      Q.b * M 0 1 = Q.c * (M 0 0 - M 1 1) := by
  have h00 := congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) ↦ A 0 0) hM.eq
  have h10 := congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) ↦ A 1 0) hM.eq
  have h01 := congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) ↦ A 0 1) hM.eq
  simp [twiceSQ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h01
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma IsPrimitive.exists_stabilizer_coordinates {Q : BinaryQF}
    (hQ : Q.IsPrimitive) {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : Commute Q.twiceSQ M) :
    ∃ n : ℤ, M 1 0 = n * Q.a ∧ M 1 1 - M 0 0 = n * Q.b ∧ M 0 1 = -n * Q.c := by
  obtain ⟨x, y, z, hxyz⟩ := hQ.exists_linear_combination
  obtain ⟨h1, h2, h3⟩ := commute_twiceSQ_entries hM
  refine ⟨x * M 1 0 + y * (M 1 1 - M 0 0) - z * M 0 1, ?_, ?_, ?_⟩
  · linear_combination -M 1 0 * hxyz + z * h1 + y * h2
  · linear_combination -(M 1 1 - M 0 0) * hxyz - x * h2 + z * h3
  · linear_combination -M 0 1 * hxyz + x * h1 + y * h3
lemma IsPrimitive.commute_twiceSQ_iff {Q : BinaryQF} (hQ : Q.IsPrimitive)
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} :
    Commute Q.twiceSQ M ↔
      ∃ n : ℤ, (2 : ℤ) • M = Matrix.trace M • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) +
        n • Q.twiceSQ := by
  constructor
  · intro hM
    obtain ⟨n, ha, hb, hc⟩ := hQ.exists_stabilizer_coordinates hM
    refine ⟨n, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
      simp [twiceSQ, Matrix.trace_fin_two] <;> nlinarith
  · rintro ⟨n, hn⟩
    have hc : Q.twiceSQ * ((2 : ℤ) • M) = ((2 : ℤ) • M) * Q.twiceSQ := by
      rw [hn]
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    apply smul_right_injective _ (two_ne_zero : (2 : ℤ) ≠ 0)
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hc
lemma trace_eq_of_twice_eq {Q : BinaryQF} {M : (Matrix (Fin 2) (Fin 2) ℤ)} {t n : ℤ}
    (hM : (2 : ℤ) • M = t • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) + n • Q.twiceSQ) :
    Matrix.trace M = t := by
  have h00 := congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) ↦ A 0 0) hM
  have h11 := congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) ↦ A 1 1) hM
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00 h11
  simp [twiceSQ] at h00 h11
  rw [Matrix.trace_fin_two]
  omega
end SIC.BinaryQF
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
structure IsAssociatedStabilizerPair (t : AdmissibleTuple)
    (A_t Lz : SL(2, ℤ)) : Prop where
  twice_Lz_eq :
    (2 : ℤ) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) =
      ((t.triple.towerDimension : ℤ) - 1) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) +
        ((t.towerConductorRatio : ℤ)) • t.Q.twiceSQ
  A_eq_Lz_pow : A_t = Lz ^ (2 * (t.triple.m : ℕ) + 1)
  A_sign : BinaryQF.signMatrix (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) = t.Q.sign
  A_generates : t.Q.stabilityGroupLevel t.d = Subgroup.zpowers A_t
lemma IsAssociatedStabilizerPair.A_mem_stabilityGroupLevel {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) :
    A_t ∈ t.Q.stabilityGroupLevel t.d := by
  rw [h.A_generates]
  exact Subgroup.mem_zpowers A_t
theorem IsAssociatedStabilizerPair.unique {t : AdmissibleTuple}
    {A_t Lz A_t' Lz' : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz)
    (h' : t.IsAssociatedStabilizerPair A_t' Lz') :
    A_t = A_t' ∧ Lz = Lz' := by
  have hcoe : (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) = (Lz' : (Matrix (Fin 2) (Fin 2) ℤ)) :=
    smul_right_injective _ two_ne_zero (h.twice_Lz_eq.trans h'.twice_Lz_eq.symm)
  have hLz : Lz = Lz' := Subtype.ext hcoe
  exact ⟨by rw [h.A_eq_Lz_pow, h'.A_eq_Lz_pow, hLz], hLz⟩
lemma IsAssociatedStabilizerPair.trace_Lz {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) = (t.triple.towerDimension : ℤ) - 1 :=
  BinaryQF.trace_eq_of_twice_eq h.twice_Lz_eq
private lemma IsAssociatedStabilizerPair.rankGridInt_rec {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) (n : ℕ) :
    t.triple.tower.rankGridInt t.triple.j (n + 2) =
      Matrix.trace (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) *
        t.triple.tower.rankGridInt t.triple.j (n + 1) -
          t.triple.tower.rankGridInt t.triple.j n := by
  rw [h.trace_Lz]
  change t.triple.tower.rankGridInt t.triple.j (n + 2) =
    ((t.triple.tower.canonicalDimension t.triple.j : ℤ) - 1) *
      t.triple.tower.rankGridInt t.triple.j (n + 1) -
        t.triple.tower.rankGridInt t.triple.j n
  rw [t.triple.tower.canonicalDimension_coe_int t.triple.j]
  exact t.triple.tower.rankGridInt_add_two t.triple.j n
private lemma IsAssociatedStabilizerPair.pow_succ_eq {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) (n : ℕ) :
    (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (n + 1) =
      t.triple.tower.rankGridInt t.triple.j (n + 1) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
        t.triple.tower.rankGridInt t.triple.j n • 1 := by
  exact SL2Z.pow_succ_eq_smul_sub_smul Lz
    (t.triple.tower.rankGridInt_zero t.triple.j)
    (t.triple.tower.rankGridInt_one t.triple.j)
    h.rankGridInt_rec n
theorem IsAssociatedStabilizerPair.twice_A_sub_one_eq {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    (2 : ℤ) • ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) =
      ((t.d : ℤ) ^ 2 * ((t.triple.towerDimension : ℤ) - 3)) •
          (1 : (Matrix (Fin 2) (Fin 2) ℤ)) +
        ((t.d : ℤ) *
            (t.triple.tower.rankGridInt t.triple.j ((t.triple.m : ℕ) + 1) -
              t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ)) *
            (t.towerConductorRatio : ℤ)) • t.Q.twiceSQ := by
  have hcd : (t.triple.towerDimension : ℤ) =
      t.triple.tower.dimensionInt (t.triple.j : ℕ) :=
    t.triple.tower.canonicalDimension_coe_int t.triple.j
  have hd : (t.d : ℤ) = (t.triple.tower.dimensionGrid t.triple.j t.triple.m : ℤ) := by
    rw [t.d_eq_dimension]; rfl
  have hA : (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) =
      t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ) + 1) •
          (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
        t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ)) • 1 := by
    rw [h.A_eq_Lz_pow, Matrix.SpecialLinearGroup.coe_pow]
    exact h.pow_succ_eq (2 * (t.triple.m : ℕ))
  have hscalar : (t.d : ℤ) ^ 2 * ((t.triple.towerDimension : ℤ) - 3) =
      ((t.triple.towerDimension : ℤ) - 1) *
          t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ) + 1) -
        2 * t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ)) - 2 := by
    rw [hd, hcd]
    exact (t.triple.tower.rankGridInt_scalar_part t.triple.j t.triple.m).symm
  have hvec : (t.d : ℤ) *
      (t.triple.tower.rankGridInt t.triple.j ((t.triple.m : ℕ) + 1) -
        t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ)) =
      t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ) + 1) := by
    rw [hd, t.triple.tower.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid t.triple.j t.triple.m]
    ring
  rw [hscalar, hvec, hA]
  have hkey : (2 : ℤ) •
      (t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ) + 1) •
          (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
        t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ)) • 1 - 1) =
      t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ) + 1) •
          ((2 : ℤ) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ))) -
        (2 * t.triple.tower.rankGridInt t.triple.j (2 * (t.triple.m : ℕ)) + 2) •
          (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    module
  rw [hkey, h.twice_Lz_eq]
  module
lemma IsAssociatedStabilizerPair.trace_A {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (t.d : ℤ) ^ 2 * ((t.triple.towerDimension : ℤ) - 3) + 2 := by
  have h00 := congrFun (congrFun h.twice_A_sub_one_eq 0) 0
  have h11 := congrFun (congrFun h.twice_A_sub_one_eq 1) 1
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at h00 h11
  simp [BinaryQF.twiceSQ] at h00 h11
  simp only [Matrix.trace_fin_two]
  linarith
lemma IsAssociatedStabilizerPair.trace_A_add_two {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) + 2 =
      ((t.d : ℤ) - 2 * t.r) ^ 2 * ((t.triple.towerDimension : ℤ) + 1) := by
  have heq := t.pair.equation_int
  rw [t.pair_n_eq] at heq
  push_cast at heq
  rw [h.trace_A]
  linear_combination 4 * heq
theorem IsAssociatedStabilizerPair.Lz_inv_eq {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    ((Lz⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) =
      ((t.triple.towerDimension : ℤ) - 1) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) - (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [← h.trace_Lz]
  exact SL2Z.inv_eq_trace_smul_sub Lz
private lemma IsAssociatedStabilizerPair.pow_mul_sub_one {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) (k : ℕ) :
    (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (k + 1) * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) =
      (t.triple.tower.rankGridInt t.triple.j (k + 2) -
        t.triple.tower.rankGridInt t.triple.j (k + 1)) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
      (t.triple.tower.rankGridInt t.triple.j (k + 1) -
        t.triple.tower.rankGridInt t.triple.j k) • 1 := by
  let r : ℕ → ℤ := t.triple.tower.rankGridInt t.triple.j
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := Lz
  change M ^ (k + 1) * (M - 1) =
    (r (k + 2) - r (k + 1)) • M - (r (k + 1) - r k) • 1
  have hrec : r (k + 2) = Matrix.trace M * r (k + 1) - r k :=
    h.rankGridInt_rec k
  rw [show M ^ (k + 1) = r (k + 1) • M - r k • 1 from h.pow_succ_eq k]
  have hsq : M ^ 2 = Matrix.trace M • M - 1 := SL2Z.sq_eq_trace_smul_sub_one Lz
  calc
    (r (k + 1) • M - r k • 1) * (M - 1) =
        r (k + 1) • M ^ 2 - (r (k + 1) + r k) • M + r k • 1 := by
          rw [sub_mul, mul_sub, mul_sub]
          simp only [smul_mul_assoc, Matrix.one_mul, Matrix.mul_one, ← pow_two, one_pow]
          module
    _ = (r (k + 2) - r (k + 1)) • M - (r (k + 1) - r k) • 1 := by
      rw [hsq, hrec]
      module
theorem IsAssociatedStabilizerPair.A_sub_one_eq {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) - 1 =
      (t.d : ℤ) • ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (t.triple.m : ℕ) * ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) - 1)) := by
  let T := t.triple.tower
  let j := t.triple.j
  let m : ℕ := t.triple.m
  let r : ℕ → ℤ := T.rankGridInt j
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := Lz
  let d : ℤ := t.d
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 1 :=
    ⟨m - 1, by dsimp [m]; have := t.triple.m.pos; omega⟩
  have hcoef1 : r (2 * m + 1) = d * (r (m + 1) - r m) := by
    dsimp [r]
    rw [show d = (T.dimensionGrid j t.triple.m : ℤ) by
      dsimp [d, T, j]; rw [t.d_eq_dimension]; rfl,
      T.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid j t.triple.m]
    ring
  have hcoef2 : r (2 * m) + 1 = d * (r m - r (m - 1)) := by
    simpa only [r, d, m, T, j, t.d_eq_dimension, AdmissibleTriple.dimension] using
      T.rankGridInt_even_add_one_eq j t.triple.m
  have hA : (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) = r (2 * m + 1) • M - r (2 * m) • 1 := by
    rw [h.A_eq_Lz_pow, Matrix.SpecialLinearGroup.coe_pow]
    exact h.pow_succ_eq (2 * m)
  change (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) - 1 = d • (M ^ m * (M - 1))
  rw [hA, hk]
  rw [h.pow_mul_sub_one k]
  have hcoef2' : r (2 * (k + 1)) = d * (r (k + 1) - r k) - 1 := by
    rw [hk] at hcoef2
    simp only [Nat.add_sub_cancel] at hcoef2
    omega
  rw [hk] at hcoef1
  rw [hcoef1, hcoef2']
  module
theorem IsAssociatedStabilizerPair.Lz_pow_m_eq {t : AdmissibleTuple} {A_t Lz : SL(2, ℤ)}
    (h : t.IsAssociatedStabilizerPair A_t Lz) :
    (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (t.triple.m : ℕ) =
      t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
        t.triple.tower.rankGridInt t.triple.j ((t.triple.m : ℕ) - 1) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t.triple.m : ℕ) = k + 1 :=
    ⟨(t.triple.m : ℕ) - 1, by have := t.triple.m.pos; omega⟩
  rw [hk]
  simpa [hk] using h.pow_succ_eq k
theorem IsAssociatedStabilizerPair.Lz_pow_m_succ_eq {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) :
    (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ ((t.triple.m : ℕ) + 1) =
      ((t.d : ℤ) - (t.r : ℤ)) • (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) -
        (t.r : ℤ) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hsq := SL2Z.sq_eq_trace_smul_sub_one Lz
  rw [h.trace_Lz] at hsq
  calc
    _ = ((Lz : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (t.triple.m : ℕ)) * (Lz : (Matrix (Fin 2) (Fin 2) ℤ)) := by
      rw [pow_succ]
    _ = _ := by
      rw [h.Lz_pow_m_eq, sub_mul]
      simp only [smul_mul_assoc, Matrix.one_mul, ← pow_two]
      rw [hsq]
      have hprev := t.triple.tower.rankGridInt_prev_eq t.triple.j t.triple.m
      rw [← t.triple.tower.canonicalDimension_coe_int t.triple.j] at hprev
      have hprev' : t.triple.tower.rankGridInt t.triple.j ((t.triple.m : ℕ) - 1) =
          (t.triple.towerDimension : ℤ) *
            t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ) - (t.d : ℤ) := by
        rw [t.d_eq_dimension]
        exact hprev
      have hr : t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ) =
          (t.r : ℤ) := by
        rw [t.r_eq_rank]
        exact (t.triple.tower.rankGrid_coe_int t.triple.j t.triple.m).symm
      rw [hprev', hr]
      module
end AdmissibleTuple
end SIC
end
end

section
open scoped MatrixGroups
namespace SIC
private lemma sq_emod_eight_of_odd {b : ℤ} (h : b % 2 = 1) : b ^ 2 % 8 = 1 := by
  have hdiv := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr h)
  omega
private lemma odd_of_disc_of_even {a b c D : ℤ} (hD : D % 2 = 0)
    (hdisc : b ^ 2 - 4 * a * c = (D - 3) * (D + 1)) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, D = 2 * n := ⟨D / 2, by omega⟩
  subst hn
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self (n - 1)
  set X := b ^ 2 with hX
  set Y := a * c with hY
  have hlin : X - 4 * Y = 8 * s - 3 := by
    rw [hX, hY]; linear_combination hdisc + (4 : ℤ) * hs
  have hbodd : b % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one b with h2 | h2
    · have h4 : X % 4 = 0 := by rw [hX, Int.sq_emod_four, h2]
      omega
    · exact h2
  have hac : Y % 2 = 1 := by
    have h8 : X % 8 = 1 := by rw [hX]; exact sq_emod_eight_of_odd hbodd
    omega
  have hodd : Odd (a * c) := Int.odd_iff.mpr (by rw [← hY]; exact hac)
  rw [Int.odd_mul] at hodd
  exact ⟨Int.odd_iff.mp hodd.1, hbodd, Int.odd_iff.mp hodd.2⟩
private lemma exists_half_middle_of_disc_eq_four_mul {a b c z : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = 4 * z) :
    ∃ β : ℤ, b = 2 * β ∧ β ^ 2 - a * c = z := by
  have hbeven : b % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one b with h2 | h2
    · exact h2
    · exfalso
      set X := b ^ 2 with hX
      set Y := a * c with hY
      have hlin : X - 4 * Y = 4 * z := by
        rw [hX, hY]
        linear_combination hdisc
      have h4 : X % 4 = 1 := by rw [hX, Int.sq_emod_four, h2]
      omega
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, b = 2 * β := ⟨b / 2, by omega⟩
  refine ⟨β, hβ, ?_⟩
  rw [hβ] at hdisc
  nlinarith
private lemma parity_of_disc_of_emod_four_eq_one {a b c D : ℤ} (hD : D % 4 = 1)
    (hdisc : b ^ 2 - 4 * a * c = (D - 3) * (D + 1)) :
    (b % 4 = 0 ∧ a * c % 2 = 1) ∨ (b % 4 = 2 ∧ a * c % 2 = 0) := by
  obtain ⟨n, hn⟩ : ∃ n, D = 4 * n + 1 := ⟨D / 4, by omega⟩
  subst hn
  have hdisc' : b ^ 2 - 4 * a * c = 4 * (4 * (n * n) - 1) := by
    linear_combination hdisc
  obtain ⟨β, hβ, hred⟩ := exists_half_middle_of_disc_eq_four_mul hdisc'
  rw [hβ]
  set W := β ^ 2 with hW
  set Y := a * c with hY
  set N := n * n with hN
  have hlin : W - Y = 4 * N - 1 := by
    rw [hW, hY, hN]
    exact hred
  have hβsq : W % 4 = β % 2 := by rw [hW, Int.sq_emod_four]
  rcases Int.emod_two_eq_zero_or_one β with h2 | h2
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
private lemma parity_of_disc_of_emod_four_eq_three {a b c D : ℤ} (hD : D % 4 = 3)
    (hdisc : b ^ 2 - 4 * a * c = (D - 3) * (D + 1)) :
    (b % 4 = 0 ∧ a * c % 2 = 0) ∨ (b % 4 = 2 ∧ a * c % 2 = 1) := by
  obtain ⟨n, hn⟩ : ∃ n, D = 4 * n + 3 := ⟨D / 4, by omega⟩
  subst hn
  have hdisc' : b ^ 2 - 4 * a * c = 4 * (4 * (n * n) + 4 * n) := by
    linear_combination hdisc
  obtain ⟨β, hβ, hred⟩ := exists_half_middle_of_disc_eq_four_mul hdisc'
  rw [hβ]
  set W := β ^ 2 with hW
  set Y := a * c with hY
  set N := n * n with hN
  have hlin : W - Y = 4 * N + 4 * n := by
    rw [hW, hY, hN]
    exact hred
  have hβsq : W % 4 = β % 2 := by rw [hW, Int.sq_emod_four]
  rcases Int.emod_two_eq_zero_or_one β with h2 | h2
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
namespace AdmissibleTuple
theorem scaledForm_disc (t : AdmissibleTuple) :
    ((t.towerConductorRatio : ℤ) * t.Q.b) ^ 2 -
        4 * ((t.towerConductorRatio : ℤ) * t.Q.a) * ((t.towerConductorRatio : ℤ) * t.Q.c) =
      ((t.triple.towerDimension : ℤ) - 3) * ((t.triple.towerDimension : ℤ) + 1) := by
  have h := t.towerConductorRatio_sq_mul_disc
  simp only [BinaryQF.disc, discrim] at h
  linear_combination h
theorem odd_scaledForm_of_even_towerDimension (t : AdmissibleTuple)
    (h : (t.triple.towerDimension : ℤ) % 2 = 0) :
    (t.towerConductorRatio : ℤ) * t.Q.a % 2 = 1 ∧
      (t.towerConductorRatio : ℤ) * t.Q.b % 2 = 1 ∧
      (t.towerConductorRatio : ℤ) * t.Q.c % 2 = 1 :=
  odd_of_disc_of_even h t.scaledForm_disc
theorem scaledForm_of_towerDimension_emod_four_eq_one (t : AdmissibleTuple)
    (h : (t.triple.towerDimension : ℤ) % 4 = 1) :
    ((t.towerConductorRatio : ℤ) * t.Q.b % 4 = 0 ∧
        (t.towerConductorRatio : ℤ) * t.Q.a * ((t.towerConductorRatio : ℤ) * t.Q.c) % 2 = 1) ∨
      ((t.towerConductorRatio : ℤ) * t.Q.b % 4 = 2 ∧
        (t.towerConductorRatio : ℤ) * t.Q.a * ((t.towerConductorRatio : ℤ) * t.Q.c) % 2 = 0) :=
  parity_of_disc_of_emod_four_eq_one h t.scaledForm_disc
theorem scaledForm_of_towerDimension_emod_four_eq_three (t : AdmissibleTuple)
    (h : (t.triple.towerDimension : ℤ) % 4 = 3) :
    ((t.towerConductorRatio : ℤ) * t.Q.b % 4 = 0 ∧
        (t.towerConductorRatio : ℤ) * t.Q.a * ((t.towerConductorRatio : ℤ) * t.Q.c) % 2 = 0) ∨
      ((t.towerConductorRatio : ℤ) * t.Q.b % 4 = 2 ∧
        (t.towerConductorRatio : ℤ) * t.Q.a * ((t.towerConductorRatio : ℤ) * t.Q.c) % 2 = 1) :=
  parity_of_disc_of_emod_four_eq_three h t.scaledForm_disc
theorem odd_gridScaledForm_of_even_d (t : AdmissibleTuple) (h : Even t.d) :
    Odd ((t.conductorRatio : ℤ) * t.Q.a) ∧ Odd ((t.conductorRatio : ℤ) * t.Q.b) ∧
      Odd ((t.conductorRatio : ℤ) * t.Q.c) := by
  have hJeven := t.even_towerDimension_of_even_d h
  have hJ : ((t.triple.towerDimension : ℕ) : ℤ) % 2 = 0 := by
    exact_mod_cast Nat.even_iff.mp hJeven
  have hrank : Odd ((t.triple.rank : ℕ) : ℤ) := by
    rw [← t.r_eq_rank]
    exact_mod_cast t.pair.odd_r_of_even_d h
  obtain ⟨ha, hb, hc⟩ := t.odd_scaledForm_of_even_towerDimension hJ
  have hsplit : ((t.conductorRatio : ℕ) : ℤ) =
      ((t.triple.rank : ℕ) : ℤ) * ((t.towerConductorRatio : ℕ) : ℤ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) t.conductorRatio_eq_rank_mul
  refine ⟨?_, ?_, ?_⟩ <;> rw [hsplit, mul_assoc]
  · exact hrank.mul (Int.odd_iff.mpr ha)
  · exact hrank.mul (Int.odd_iff.mpr hb)
  · exact hrank.mul (Int.odd_iff.mpr hc)
private lemma scaledForm_b_add_towerDimension_odd (t : AdmissibleTuple) :
    ((t.towerConductorRatio : ℤ) * t.Q.b + (t.triple.towerDimension : ℤ)) % 2 = 1 := by
  have hcases : (t.triple.towerDimension : ℤ) % 4 = 0 ∨ (t.triple.towerDimension : ℤ) % 4 = 1 ∨
      (t.triple.towerDimension : ℤ) % 4 = 2 ∨ (t.triple.towerDimension : ℤ) % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have := (t.odd_scaledForm_of_even_towerDimension (by omega)).2.1
    omega
  · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · have := (t.odd_scaledForm_of_even_towerDimension (by omega)).2.1
    omega
  · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
theorem IsAssociatedStabilizerPair.two_dvd_scaledForm_eval_iff {t : AdmissibleTuple}
    {A_t Lz : SL(2, ℤ)} (h : t.IsAssociatedStabilizerPair A_t Lz) (p : Fin 2 → ℤ) :
    (2 : ℤ) ∣ (t.towerConductorRatio : ℤ) * t.Q.eval (p 0) (p 1) ↔
      ∀ i, (2 * (t.d : ℤ)) ∣
        (Matrix.mulVec (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) p i - p i) := by
  have hdpos : (0 : ℤ) < (t.d : ℤ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) t.three_lt_d
  have hmat := h.twice_A_sub_one_eq
  have e00 := congrFun (congrFun hmat 0) 0
  have e01 := congrFun (congrFun hmat 0) 1
  have e10 := congrFun (congrFun hmat 1) 0
  have e11 := congrFun (congrFun hmat 1) 1
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul] at e00 e01 e10 e11
  simp only [Fin.isValue, Matrix.one_apply_eq, mul_one, BinaryQF.twiceSQ, Int.reduceNeg, neg_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, mul_neg,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, sub_zero, mul_zero,
    Matrix.cons_val_one, zero_add, one_ne_zero] at e00 e01 e10 e11
  obtain ⟨R, hR⟩ : ∃ R, t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ) = R := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1,
      t.triple.tower.rankGridInt t.triple.j ((t.triple.m : ℕ) + 1) = R1 := ⟨_, rfl⟩
  obtain ⟨Ab, hAb⟩ : ∃ X, (t.towerConductorRatio : ℤ) * t.Q.a = X := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ X, (t.towerConductorRatio : ℤ) * t.Q.b = X := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ X, (t.towerConductorRatio : ℤ) * t.Q.c = X := ⟨_, rfl⟩
  rw [hR, hR1] at e00 e01 e10 e11
  have f00 : 2 * ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 - 1) =
      (t.d : ℤ) ^ 2 * ((t.triple.towerDimension : ℤ) - 3) - (t.d : ℤ) * (R1 - R) * Bb := by
    rw [← hBb]; linear_combination e00
  have f01 : 2 * ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 0 1) =
      -2 * (t.d : ℤ) * (R1 - R) * Cb := by rw [← hCb]; linear_combination e01
  have f10 : 2 * ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0) =
      2 * (t.d : ℤ) * (R1 - R) * Ab := by rw [← hAb]; linear_combination e10
  have f11 : 2 * ((A_t : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - 1) =
      (t.d : ℤ) ^ 2 * ((t.triple.towerDimension : ℤ) - 3) + (t.d : ℤ) * (R1 - R) * Bb := by
    rw [← hBb]; linear_combination e11
  have hd : (t.d : ℤ) = R1 + R := by
    rw [← hR, ← hR1, t.d_eq_dimension]
    exact t.triple.tower.dimensionGrid_coe_int t.triple.j t.triple.m
  have hoddb : (Bb + (t.triple.towerDimension : ℤ)) % 2 = 1 := by
    rw [← hBb]; exact t.scaledForm_b_add_towerDimension_odd
  obtain ⟨w, hw⟩ : ∃ w, (t.triple.towerDimension : ℤ) - 3 - Bb = 2 * w :=
    ⟨((t.triple.towerDimension : ℤ) - 3 - Bb) / 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (t.d : ℤ) * w + R * Bb := ⟨_, rfl⟩
  have hu2 : (t.d : ℤ) * ((t.triple.towerDimension : ℤ) - 3) - (R1 - R) * Bb = 2 * u := by
    rw [hu, hd]; linear_combination (R1 + R) * hw
  have hq0 : Matrix.mulVec (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) p 0 - p 0 =
      (t.d : ℤ) * (u * p 0 - (R1 - R) * Cb * p 1) := by
    refine mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num) ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (p 0) * f00 + (p 1) * f01 + (p 0 * (t.d : ℤ)) * hu2
  have hq1 : Matrix.mulVec (A_t : (Matrix (Fin 2) (Fin 2) ℤ)) p 1 - p 1 =
      (t.d : ℤ) * ((R1 - R) * Ab * p 0 + (u + (R1 - R) * Bb) * p 1) := by
    refine mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num) ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (p 0) * f10 + (p 1) * f11 + (p 1 * (t.d : ℤ)) * hu2
  have hev : (t.towerConductorRatio : ℤ) * t.Q.eval (p 0) (p 1) =
      Ab * p 0 ^ 2 + Bb * (p 0 * p 1) + Cb * p 1 ^ 2 := by
    rw [← hAb, ← hBb, ← hCb, BinaryQF.eval]; ring
  rw [Fin.forall_fin_two, hq0, hq1, hev,
    show (2 : ℤ) * (t.d : ℤ) = (t.d : ℤ) * 2 by ring,
    mul_dvd_mul_iff_left (ne_of_gt hdpos), mul_dvd_mul_iff_left (ne_of_gt hdpos)]
  simp only [← even_iff_two_dvd, ← ZMod.intCast_eq_zero_iff_even]
  push_cast
  have hEz : ((R1 : ℤ) : ZMod 2) - ((R : ℤ) : ZMod 2) = (((t.d : ℕ) : ℤ) : ZMod 2) := by
    have hpar : (R1 - R) % 2 = ((t.d : ℕ) : ℤ) % 2 := by omega
    have h2 := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr hpar
    push_cast at h2
    exact h2
  rw [hEz]
  have hdcast : ((t.d : ℕ) : ℤ) =
      ((t.triple.tower.dimensionGrid t.triple.j t.triple.m : ℕ) : ℤ) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) t.d_eq_dimension
  have hdimcast : ((t.triple.towerDimension : ℕ) : ℤ) =
      t.triple.tower.dimensionInt (t.triple.j : ℕ) :=
    t.triple.tower.canonicalDimension_coe_int t.triple.j
  rcases Int.emod_two_eq_zero_or_one ((t.triple.towerDimension : ℕ) : ℤ) with hJ | hJ
  ·
    obtain ⟨ha, hb, hc⟩ := t.odd_scaledForm_of_even_towerDimension hJ
    rw [hAb] at ha
    rw [hBb] at hb
    rw [hCb] at hc
    rw [(Int.odd_iff.mpr ha).intCast_zmod_two, (Int.odd_iff.mpr hb).intCast_zmod_two,
      (Int.odd_iff.mpr hc).intCast_zmod_two]
    rcases Int.emod_two_eq_zero_or_one ((t.d : ℕ) : ℤ) with hD | hD
    ·
      have hdEven : Even t.d := by
        rw [Nat.even_iff]
        exact_mod_cast hD
      have hRodd : R % 2 = 1 := by
        have hr : Odd ((t.triple.rank : ℕ) : ℤ) := by
          rw [← t.r_eq_rank]
          exact_mod_cast t.pair.odd_r_of_even_d hdEven
        have hcast : ((t.triple.rank : ℕ) : ℤ) =
            t.triple.tower.rankGridInt t.triple.j (t.triple.m : ℕ) :=
          t.triple.tower.rankGrid_coe_int t.triple.j t.triple.m
        rwa [Int.odd_iff, hcast, hR] at hr
      have hm1 : ((t.d : ℕ) : ℤ) * w % 2 = 0 := by rw [Int.mul_emod, hD]; simp
      have hm2 : R * Bb % 2 = 1 := by rw [Int.mul_emod, hRodd, hb]; norm_num
      have huodd : u % 2 = 1 := by rw [hu, Int.add_emod, hm1, hm2]; norm_num
      rw [(Int.even_iff.mpr hD).intCast_zmod_two, (Int.odd_iff.mpr huodd).intCast_zmod_two]
      generalize ((p 0 : ℤ) : ZMod 2) = x
      generalize ((p 1 : ℤ) : ZMod 2) = y
      revert x y
      decide
    ·
      rw [(Int.odd_iff.mpr hD).intCast_zmod_two]
      generalize ((u : ℤ) : ZMod 2) = U
      generalize ((p 0 : ℤ) : ZMod 2) = x
      generalize ((p 1 : ℤ) : ZMod 2) = y
      revert U x y
      decide
  ·
    have hj1 : (2 : ℤ) ∣ t.triple.tower.dimensionInt (t.triple.j : ℕ) - 1 := by omega
    have hDodd : ((t.d : ℕ) : ℤ) % 2 = 1 := by
      have hg :=
        t.triple.tower.dimensionGrid_emod_two_of_two_dvd_sub_one t.triple.j t.triple.m hj1
      rw [← hdcast] at hg
      exact hg
    obtain ⟨P, hP⟩ : ∃ P, Ab * Cb = P := ⟨_, rfl⟩
    have hb4 : Bb % 4 = 0 ∧ P % 2 = 1 ∨ Bb % 4 = 2 ∧ P % 2 = 0 ∨
        Bb % 4 = 0 ∧ P % 2 = 0 ∨ Bb % 4 = 2 ∧ P % 2 = 1 := by
      have h4 : ((t.triple.towerDimension : ℕ) : ℤ) % 4 = 1 ∨
          ((t.triple.towerDimension : ℕ) : ℤ) % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb, hCb, hP] at h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb, hCb, hP] at h2
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    have hBeven : Bb % 2 = 0 := by omega
    have hwP : w % 2 = P % 2 := by
      have h4 : ((t.triple.towerDimension : ℕ) : ℤ) % 4 = 1 ∨
          ((t.triple.towerDimension : ℕ) : ℤ) % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_one h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb, hCb, hP] at h2 <;> omega
      · rcases t.scaledForm_of_towerDimension_emod_four_eq_three h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [hBb] at h1 <;> rw [hAb, hCb, hP] at h2 <;> omega
    have hm1 : ((t.d : ℕ) : ℤ) * w % 2 = w % 2 := by rw [Int.mul_emod, hDodd]; omega
    have hm2 : R * Bb % 2 = 0 := by rw [Int.mul_emod, hBeven]; simp
    have huP : u % 2 = (Ab * Cb) % 2 := by rw [hu, Int.add_emod, hm1, hm2, hP]; omega
    have hUz := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr huP
    push_cast at hUz
    rw [(Int.odd_iff.mpr hDodd).intCast_zmod_two, (Int.even_iff.mpr hBeven).intCast_zmod_two, hUz]
    generalize ((Ab : ℤ) : ZMod 2) = A
    generalize ((Cb : ℤ) : ZMod 2) = C
    generalize ((p 0 : ℤ) : ZMod 2) = x
    generalize ((p 1 : ℤ) : ZMod 2) = y
    revert A C x y
    decide
end AdmissibleTuple
end SIC
end

section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K]
theorem mem_span_pair_iff_exists_fracSymplecticFormRat (α β x : K) :
    x ∈ Submodule.span ℤ {α * β, α} ↔
      ∃ v : Fin 2 → ℚ, IsIntegralIndex v ∧ x = α * fracSymplecticFormRat v β := by
  constructor
  · intro hx
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨![(-b : ℚ), (a : ℚ)], ?_, ?_⟩
    · exact isIntegralIndex_of_coords ⟨-b, by simp⟩ ⟨a, by simp⟩
    · rw [← hab]
      simp [fracSymplecticFormRat, zsmul_eq_mul]
      ring
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb⟩ := hv 0
    obtain ⟨a, ha⟩ := hv 1
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, -b, ?_⟩
    simp [fracSymplecticFormRat, ha, hb, zsmul_eq_mul]
    ring
theorem mul_mem_span_pair_iff {α : K} (hα : α ≠ 0) (β y : K) :
    α * y ∈ Submodule.span ℤ {α * β, α} ↔ y ∈ Submodule.span ℤ {β, 1} := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, b, mul_left_cancel₀ hα ?_⟩
    calc
      α * (a • β + b • (1 : K)) = a • (α * β) + b • α := by
        simp [zsmul_eq_mul]
        ring
      _ = α * y := hab
  · intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, b, ?_⟩
    rw [← hab]
    simp [zsmul_eq_mul]
    ring
theorem span_pair_matrix_eq (M : SL(2, ℤ)) (u v : K) :
    Submodule.span ℤ {(M 0 0 : K) * u + (M 0 1 : K) * v, (M 1 0 : K) * u + (M 1 1 : K) * v} =
      Submodule.span ℤ {u, v} := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (1 : ℤ) := by
    simpa only [Matrix.det_fin_two] using M.det_coe
  have hdetK : (M 0 0 : K) * M 1 1 - M 0 1 * M 1 0 = 1 := by
    calc
      _ = ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℤ) : K) := by push_cast; ring
      _ = 1 := by rw [hdet]; simp
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x (rfl | rfl)
    · exact Submodule.mem_span_pair.mpr ⟨M 0 0, M 0 1, by simp [zsmul_eq_mul]⟩
    · exact Submodule.mem_span_pair.mpr ⟨M 1 0, M 1 1, by simp [zsmul_eq_mul]⟩
  · apply Submodule.span_le.mpr
    rintro x (rfl | rfl)
    · apply Submodule.mem_span_pair.mpr
      refine ⟨M 1 1, -(M 0 1), ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      linear_combination hdetK * x
    · apply Submodule.mem_span_pair.mpr
      refine ⟨-(M 1 0), M 0 0, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      linear_combination hdetK * x
theorem span_pair_neg_left_eq (u v : K) :
    Submodule.span ℤ {-u, v} = Submodule.span ℤ {u, v} := by
  ext z
  constructor <;> intro hz
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    exact Submodule.mem_span_pair.mpr ⟨-a, b, by simp [zsmul_eq_mul]⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    exact Submodule.mem_span_pair.mpr ⟨-a, b, by simp [zsmul_eq_mul]⟩
theorem exists_fracSymplecticFormRat_eq [CharZero K] (hfin : Module.finrank ℚ K = 2)
    {f : K →+* ℝ} {β : K} (hβ : Irrational (f β)) (x : K) :
    ∃ r : Fin 2 → ℚ, x = fracSymplecticFormRat r β := by
  have hli : LinearIndependent ℚ ![(1 : K), β] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [Rat.smul_def] at hab
    have hab' := congrArg f hab
    simp only [map_add, map_mul, map_ratCast, map_zero, mul_one] at hab'
    have hrel : (b : ℝ) * f β = ((-a : ℚ) : ℝ) := by
      rw [Rat.cast_neg]
      linarith
    obtain ⟨hb, ha⟩ := ratCast_eq_zero_of_irrational_mul hβ hrel
    exact ⟨by simpa using ha, hb⟩
  have hspan : Submodule.span ℚ ({(1 : K), β} : Set K) = ⊤ := by
    rw [← show Set.range ![(1 : K), β] = ({(1 : K), β} : Set K) by
      ext y
      simp [Set.range, Fin.exists_fin_two, eq_comm]]
    exact hli.span_eq_top_of_card_eq_finrank (by simpa using hfin.symm)
  have hx : x ∈ Submodule.span ℚ ({(1 : K), β} : Set K) := by rw [hspan]; trivial
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨![-a, b], ?_⟩
  rw [← hab]
  simp [fracSymplecticFormRat, Rat.smul_def]
  ring
theorem mem_span_pair_flt_iff (M : SL(2, ℤ)) {β : K}
    (hj : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β ≠ 0) (x : K) :
    x ∈ Submodule.span ℤ {flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) β, 1} ↔
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β * x ∈ Submodule.span ℤ {β, 1} := by
  rw [← mul_mem_span_pair_iff hj]
  have hjflt : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β *
      flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) β =
        (M 0 0 : K) * β + (M 0 1 : K) := by
    unfold flt
    exact mul_div_cancel₀ _ hj
  rw [hjflt, fltDenominator]
  have hspan : Submodule.span ℤ
      {(M 0 0 : K) * β + (M 0 1 : K) * 1,
        (M 1 0 : K) * β + (M 1 1 : K) * 1} = Submodule.span ℤ {β, 1} :=
    span_pair_matrix_eq M β 1
  simpa only [fltDenominator, mul_one] using (SetLike.ext_iff.mp hspan)
    (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) β * x)
def IsPairMap (M : (Matrix (Fin 2) (Fin 2) ℤ)) (β η γ : K) : Prop :=
  (M 0 0 : K) * β + (M 0 1 : K) = η * γ ∧ fltDenominator M β = η
theorem IsPairMap.first_row {M : (Matrix (Fin 2) (Fin 2) ℤ)} {β η γ : K}
    (h : IsPairMap M β η γ) : (M 0 0 : K) * β + (M 0 1 : K) = η * γ := h.1
theorem IsPairMap.denominator_eq {M : (Matrix (Fin 2) (Fin 2) ℤ)} {β η γ : K}
    (h : IsPairMap M β η γ) : fltDenominator M β = η := h.2
theorem IsPairMap.intro {M : (Matrix (Fin 2) (Fin 2) ℤ)} {β η γ : K}
    (h0 : (M 0 0 : K) * β + (M 0 1 : K) = η * γ) (h1 : fltDenominator M β = η) :
    IsPairMap M β η γ := ⟨h0, h1⟩
private theorem intLinear_eq_of_eq_at_irrational {f : K →+* ℝ} {β : K}
    (hβ : Irrational (f β)) {a b a' b' : ℤ}
    (h : (a : K) * β + (b : K) = (a' : K) * β + (b' : K)) : a = a' ∧ b = b' := by
  have hf := congrArg f h
  simp only [map_add, map_mul, map_intCast] at hf
  have hrel : (((a - a' : ℤ) : ℚ) : ℝ) * f β = (((b' - b : ℤ) : ℚ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨ha, hb⟩ := ratCast_eq_zero_of_irrational_mul hβ hrel
  constructor
  · have : a - a' = 0 := by exact_mod_cast ha
    exact sub_eq_zero.mp this
  · have : b' - b = 0 := by exact_mod_cast hb
    exact (sub_eq_zero.mp this).symm
theorem IsPairMap.unique {f : K →+* ℝ} {β : K} (hβ : Irrational (f β))
    {M M' : (Matrix (Fin 2) (Fin 2) ℤ)} {η γ : K} (h : IsPairMap M β η γ)
    (h' : IsPairMap M' β η γ) : M = M' := by
  have htop := intLinear_eq_of_eq_at_irrational hβ (h.first_row.trans h'.first_row.symm)
  have hbottom :=
    intLinear_eq_of_eq_at_irrational hβ (h.denominator_eq.trans h'.denominator_eq.symm)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact htop.1
  · exact htop.2
  · exact hbottom.1
  · exact hbottom.2
theorem IsPairMap.mul {M M' : (Matrix (Fin 2) (Fin 2) ℤ)} {β η γ η' δ : K}
    (h : IsPairMap M β η γ) (h' : IsPairMap M' γ η' δ) :
    IsPairMap (M' * M) β (η' * η) δ := by
  have h0 := h.first_row
  have h1 := h.denominator_eq
  have h0' := h'.first_row
  have h1' := h'.denominator_eq
  unfold IsPairMap fltDenominator at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · push_cast
    linear_combination (M' 0 0 : K) * h0 + (M' 0 1 : K) * h1 + η * h0'
  · push_cast
    linear_combination (M' 1 0 : K) * h0 + (M' 1 1 : K) * h1 + η * h1'
theorem IsPairMap.one (β : K) : IsPairMap (1 : (Matrix (Fin 2) (Fin 2) ℤ)) β 1 β := by
  simp [IsPairMap, fltDenominator]
theorem IsPairMap.conj {f : K →+* ℝ} {β : K} (hβ : Irrational (f β))
    {R M M' : (Matrix (Fin 2) (Fin 2) ℤ)} {j η γ : K} (hR : IsPairMap R β j γ)
    (h : IsPairMap M β η β) (h' : IsPairMap M' γ η γ) : M' * R = R * M := by
  apply IsPairMap.unique hβ
  · exact hR.mul h'
  · simpa [mul_comm] using h.mul hR
theorem IsPairMap.flt_eq {M : (Matrix (Fin 2) (Fin 2) ℤ)} {β η γ : K} (h : IsPairMap M β η γ)
    (hη : η ≠ 0) : flt M β = γ := by
  have hden : (M 1 0 : K) * β + (M 1 1 : K) = η := h.denominator_eq
  rw [flt, h.first_row, hden]
  exact mul_div_cancel_left₀ γ hη
theorem IsPairMap.det_eq_one_or_neg_one {f : K →+* ℝ} {β : K} (hβ : Irrational (f β))
    {R R' : (Matrix (Fin 2) (Fin 2) ℤ)} {j γ : K} (hj : j ≠ 0) (hR : IsPairMap R β j γ)
    (hR' : IsPairMap R' γ j⁻¹ β) : R.det = 1 ∨ R.det = -1 := by
  have hcomp : IsPairMap (R' * R) β 1 β := by
    simpa [inv_mul_cancel₀ hj] using hR.mul hR'
  have hmat : R' * R = 1 := IsPairMap.unique hβ hcomp (IsPairMap.one β)
  have hdet : R'.det * R.det = 1 := by
    rw [← Matrix.det_mul, hmat, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2
theorem exists_matrix_of_mul_mem_span {x β : K} (hxβ : x * β ∈ Submodule.span ℤ {β, 1})
    (hx : x ∈ Submodule.span ℤ {β, 1}) :
    ∃ M : (Matrix (Fin 2) (Fin 2) ℤ),
      x = fltDenominator M β ∧ x * β = (M 0 0 : K) * β + (M 0 1 : K) := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hxβ
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨!![a, b; c, d], ?_, ?_⟩
  · rw [← hcd]
    simp [fltDenominator, zsmul_eq_mul]
  · rw [← hab]
    simp [zsmul_eq_mul]
theorem det_eq_mul_of_fltDenominator_eq {f g : K →+* ℝ} {M : (Matrix (Fin 2) (Fin 2) ℤ)}
    {x β : K} (hβ : f β ≠ g β) (hx : x = fltDenominator M β)
    (hxβ : x * β = (M 0 0 : K) * β + (M 0 1 : K)) : (M.det : ℝ) = f x * g x := by
  have hxf : f x = (M 1 0 : ℝ) * f β + M 1 1 := by
    simpa [fltDenominator] using congrArg f hx
  have hxg : g x = (M 1 0 : ℝ) * g β + M 1 1 := by
    simpa [fltDenominator] using congrArg g hx
  have hxfβ : f x * f β = (M 0 0 : ℝ) * f β + M 0 1 := by
    simpa using congrArg f hxβ
  have hxgβ : g x * g β = (M 0 0 : ℝ) * g β + M 0 1 := by
    simpa using congrArg g hxβ
  have hcross :
      ((M 0 0 : ℝ) * f β + M 0 1) * ((M 1 0 : ℝ) * g β + M 1 1) -
          ((M 0 0 : ℝ) * g β + M 0 1) * ((M 1 0 : ℝ) * f β + M 1 1) =
        f x * g x * (f β - g β) := by
    rw [← hxfβ, ← hxg, ← hxgβ, ← hxf]
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hβ)
  rw [mul_comm (f β - g β), mul_comm (f β - g β)]
  rw [Matrix.det_fin_two]
  push_cast
  calc
    ((M 0 0 : ℝ) * M 1 1 - (M 0 1 : ℝ) * M 1 0) * (f β - g β) =
        ((M 0 0 : ℝ) * f β + M 0 1) * ((M 1 0 : ℝ) * g β + M 1 1) -
          ((M 0 0 : ℝ) * g β + M 0 1) * ((M 1 0 : ℝ) * f β + M 1 1) := by ring
    _ = f x * g x * (f β - g β) := hcross
end SIC
end
