import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.DiskRows
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SectionCoords
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm

/-!
# Connection on the analytic normal form

For a fixed parameter the proposed horizontal equation gives a linear
functional on the ambient space. It kills the three Euler relations by
commutation. On a binomial relation, differentiating the moving coefficient
gives precisely the commutator term. Thus the functional descends to the
normal form and it suffices to test the columns of a chart.
-/

noncomputable section
namespace Dwork.FKM
open Birch TateDisk

variable {p n : ℕ} [Fact p.Prime] {large : Bool}

theorem disk_D_T_pow {ρ : PosReal} (k : ℕ) :
    D ((T : TateDisk p ρ) ^ k) = (k : ℂ_[p]) • ((T : TateDisk p ρ) ^ k) := by
  cases k with
  | zero => simp
  | succ k => rw [D_pow, D_T, ← pow_succ]

namespace Curve
variable {A : Curve p large} (Q : Tower A.par)
  (C : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (G : Matrix (Fin n) (Fin n) (TateDisk p (rb p)))

private def defect (t : ParamPt p) (i : Fin n) : W p →ₗ[ℂ_[p]] ℂ_[p] where
  toFun v := eval t.val t.property (D (Q.row (C i) v)) +
    ∑ j, eval t.val t.property (G i j) * C j (Q.P t v) - C i (Q.P t (H large v))
  map_add' v w := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' a v := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_sub, mul_add, Finset.mul_sum,
      mul_left_comm a]

private theorem defect_fixed (t : ParamPt p) (i : Fin n) (v : W p)
    (hv : ∀ s, Q.P s v = 0) (hu : Q.P t (H large v) = 0) :
    defect Q C G t i v = 0 := by
  have hrow : Q.row (C i) v = 0 := by
    apply rb_ext
    intro z hz
    rw [Q.eval_row _ ⟨z,hz⟩, hv, map_zero, map_zero]
  simp [defect, hrow, hv, hu]

private theorem defect_moving (t : ParamPt p) (i : Fin n) (v L M : W p) (a : ℂ_[p]) (k : ℕ)
    (hv : v = L - (a * t.val ^ k) • M)
    (hL : ∀ s : ParamPt p, Q.P s (L - (a * s.val ^ k) • M) = 0)
    (hu : Q.P t (H large v) = (k : ℂ_[p]) • Q.P t L) :
    defect Q C G t i v = 0 := by
  have hep (s : ParamPt p) : Q.P s L = (a * s.val ^ k) • Q.P s M := by
    simpa only [map_sub, map_smul, sub_eq_zero] using hL s
  have he : Q.row (C i) L = (a • T ^ k) * Q.row (C i) M := by
    apply rb_ext
    intro z hz
    rw [map_mul, map_smul, map_pow, eval_T, Q.eval_row _ ⟨z,hz⟩, Q.eval_row _ ⟨z,hz⟩,
      hep, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hd : eval t.val t.property (D (Q.row (C i) v)) = (k : ℂ_[p]) * C i (Q.P t L) := by
    rw [hv, map_sub, map_smul, he, map_sub, map_smul, D_mul, map_smul, disk_D_T_pow,
      map_sub, map_add, map_mul, map_mul, map_smul, map_smul, map_smul, map_smul, map_pow,
      eval_T, Q.eval_row _ t, hep, map_smul]
    simp only [smul_eq_mul]
    ring
  have hp : Q.P t v = 0 := hv ▸ hL t
  simp [defect, hd, hu, hp]


private theorem defect_desc (t : ParamPt p) (i : Fin n) (v : W p) :
    defect Q C G t i (Q.P t v) = defect Q C G t i v := by
  apply Q.descent
  · intro f
    exact defect_fixed Q C G t i _ (fun s => Q.kill_dx s f)
      (by rw [H_dxe, Q.kill_dx])
  · intro f
    exact defect_fixed Q C G t i _ (fun s => Q.kill_dy s f)
      (by rw [H_dye, Q.kill_dy])
  · intro f
    exact defect_fixed Q C G t i _ (fun s => Q.kill_dz s f)
      (by rw [H_dz, Q.kill_dz])
  · intro f
    have hR (s : ParamPt p) : R1 (A.par.a s) f = L1 * f - (A.a * s.val ^ r large) • f := by
      rw [R1, DworkSpace.mulLeftCLM_apply, sub_mul, M1, ← Algebra.smul_def]
      rfl
    exact defect_moving Q C G t i _ _ _ _ _ (hR t)
      (fun s => by rw [← hR s, Q.kill_R1])
      (by rw [H_R1, map_add, Q.kill_R1, zero_add, map_smul])
  · intro f
    have hR (u : ParamPt p) : R2 large (A.par.b u) f =
        L2 large * f - (A.b * u.val ^ (if large then s large else 0)) • f := by
      rw [R2, DworkSpace.mulLeftCLM_apply, sub_mul, M2, ← Algebra.smul_def]
      rfl
    exact defect_moving Q C G t i _ _ _ _ _ (hR t)
      (fun u => by rw [← hR u, Q.kill_R2])
      (by rw [H_R2, map_add, Q.kill_R2, zero_add, map_smul])
  · intro f
    have hR (u : ParamPt p) : R3 large (A.par.l u) f =
        L3 large * f - (A.l * u.val ^ (if large then 0 else s large)) •
          (M3 large (1 : ℂ_[p]) * f) := by
      rw [R3, DworkSpace.mulLeftCLM_apply, sub_mul]
      simp only [par, M3]
      split <;> rw [one_smul, smul_mul_assoc]
    exact defect_moving Q C G t i _ _ _ _ _ (hR t)
      (fun u => by rw [← hR u, Q.kill_R3])
      (by rw [H_R3, map_add, Q.kill_R3, zero_add, map_smul])

variable {B : Fin n → W p} {C G}

/-- Evaluated columns of the connection represent the projected Euler operator. -/
def Action (Q : Tower A.par) (B : Fin n → W p)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (rb p))) : Prop :=
  ∀ (t : ParamPt p) (j : Fin n), Q.P t (H large (B j)) =
    Q.P t (∑ i, eval t.val t.property (G i j) • B i)

private theorem defect_basis (hc : Chart large B C) (ha : Action Q B G)
    (t : ParamPt p) (i j : Fin n) : defect Q C G t i (B j) = 0 := by
  have hr : Q.row (C i) (B j) = algebraMap ℂ_[p] _ (C i (B j)) := by
    apply rb_ext
    intro z hz
    rw [Q.eval_row _ ⟨z,hz⟩, hc.fixed (Q.step6 _).toProj]
    exact ((eval z hz).commutes _).symm
  have hh := hc.fixed (Q.step6 t).toProj
  simp only [defect, LinearMap.coe_mk, AddHom.coe_mk, hr, D_algebraMap, map_zero, zero_add,
    ha t j, map_sum, map_smul, hh, hc.dual, smul_eq_mul]
  simp

theorem row_ode (hc : Chart large B C) (ha : Action Q B G) (i : Fin n) (v : W p) :
    D (Q.row (C i) v) + (∑ j, G i j * Q.row (C j) v) = Q.row (C i) (H large v) := by
  apply rb_ext
  intro z hz
  let t : ParamPt p := ⟨z,hz⟩
  have h : defect Q C G t i v = 0 := by
    rw [← defect_desc, hc.decomp (Q.step6 t).toProj, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, defect_basis Q hc ha, smul_zero]
  change eval t.val t.property _ = eval t.val t.property _
  simp only [map_add, map_sum, map_mul, Q.eval_row]
  exact sub_eq_zero.mp h

end Curve
end Dwork.FKM
