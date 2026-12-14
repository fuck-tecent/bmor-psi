import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OriginConst
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftOrigin
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SectionCoords
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SectionAction
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower

/-!
# The two residue matrices commute with Frobenius up to the factor p

The derivations X₀ and X₁ descend at the origin. On a section, compare
their two expansions after quotient projection and after composition with
Frobenius. The two matrix equations then follow by taking coordinates.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace Shift

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]} {large : Bool}

private theorem projected_X {A : Params large T} (D : Tower A) (t : τ)
    (l : ℂ_[p]) (ha : A.a t = 0) (hb : A.b t = if large then 0 else 1)
    (hl : A.l t = if large then l else 0) (i : Fin 6) (hi : i = 0 ∨ i = 1) (f : W p) :
    D.P t (X i (D.P t f)) = D.P t (X i f) := by
  let φ := (D.P t).toLinearMap.comp (X i).toLinearMap
  refine D.descent t φ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro x
    change D.P t (X i (dxe false x)) = 0
    rw [X_dxe, D.kill_dx]
  · intro x
    change D.P t (X i (dye large false x)) = 0
    rw [X_dye, D.kill_dy]
  · intro x
    change D.P t (X i (dz x)) = 0
    rw [X_dz, D.kill_dz]
  · intro x
    change D.P t (X i (R1 (A.a t) x)) = 0
    rw [X_R1, map_add, D.kill_R1, zero_add]
    have hx := D.kill_R1 t x
    rw [ha] at hx
    rcases hi with rfl | rfl
    · simpa [L1, eulerOp_mul, euler_var, R1, M1] using hx
    · simp [L1, eulerOp_mul, euler_var]
  · intro x
    change D.P t (X i (R2 large (A.b t) x)) = 0
    rw [X_R2, map_add, D.kill_R2, zero_add]
    have hx := D.kill_R2 t x
    rw [hb] at hx
    cases large
    · rcases hi with rfl | rfl <;> simp [L2, euler_var]
    · rcases hi with rfl | rfl
      · simp [L2, eulerOp_mul, euler_var]
      · simpa [L2, eulerOp_mul, euler_var, R2, M2] using hx
  · intro x
    change D.P t (X i (R3 large (A.l t) x)) = 0
    rw [X_R3, map_add, D.kill_R3, zero_add, hl]
    have hx := D.kill_R3 t x
    rw [hl] at hx
    cases large
    · rcases hi with rfl | rfl
      · simp [L3, M3, eulerOp_mul, euler_var]
      · simpa [L3, M3, eulerOp_mul, euler_var, R3] using hx
    · rcases hi with rfl | rfl <;> simp [L3, M3, eulerOp_mul, euler_var]

private theorem action_matrix {n : ℕ} {P : EndW p} {B : Fin n → W p}
    {C : Fin n → W p →L[ℂ_[p]] ℂ_[p]} (hc : Chart large B C) (hP : Proj (S6 large) P)
    (F Y : EndW p) (M N : Matrix (Fin n) (Fin n) ℂ_[p])
    (hM : ∀ i j, M i j = C i (P (F (B j))))
    (hproj : ∀ x, P (Y (P x)) = P (Y x))
    (hcomm : ∀ x, F (Y x) = (p:ℂ_[p]) • Y (F x))
    (h1 : ∀ j, P (Y (B j)) = P (∑ i, N i j • B i))
    (hprojF : ∀ x, P (F (P x)) = P (F x)) :
    M * N = (p:ℂ_[p]) • (N * M) := by
  have hy (i k : Fin n) : C i (P (Y (B k))) = N i k := by
    rw [h1, map_sum, map_sum]
    simp [hc.fixed hP, hc.dual]
  have hleft (i j : Fin n) : (M*N) i j = C i (P (F (Y (B j)))) := by
    rw [← hprojF (Y (B j)), h1, hprojF, map_sum, map_sum, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hM, map_smul, map_smul, map_smul,
      smul_eq_mul, mul_comm]
  ext i j
  rw [hleft, hcomm, map_smul, map_smul, Matrix.smul_apply, Matrix.mul_apply,
    ← hproj, hc.decomp hP (F (B j)), map_sum, map_sum, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [hM, map_smul, map_smul, map_smul,
    smul_eq_mul, hy, mul_comm]

private theorem raw_zero (f : W p) : rawCoord p 0 0 0 f = f.coeff 0 := by
  have h : slot 0 0 0 = 0 := by rw [slot_eq]; simp
  simp [rawCoord, h]

private theorem projected_T (hp : 101 < p) {A : Params large T} (D : Tower A) (t : τ)
    (ha : A.a t ^ p = A.a t) (hb : A.b t ^ p = A.b t) (hl : A.l t ^ p = A.l t) (f : W p) :
    let F := Shift.T p hp large false false false (A.a t) (A.b t) (A.l t)
    D.P t (F (D.P t f)) = D.P t (F f) := by
  let F := Shift.T p hp large false false false (A.a t) (A.b t) (A.l t)
  let φ := (D.P t).toLinearMap.comp F.toLinearMap
  refine D.descent t φ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro x
    change D.P t (F (dxe false x)) = 0
    dsimp only [F]
    rw [T_dxe, map_smul, D.kill_dx, smul_zero]
  · intro x
    change D.P t (F (dye large false x)) = 0
    dsimp only [F]
    rw [T_dye, map_smul, D.kill_dy, smul_zero]
  · intro x
    change D.P t (F (dz x)) = 0
    dsimp only [F]
    rw [T_dz, map_smul, D.kill_dz, smul_zero]
  · intro x
    change D.P t (F (R1 (A.a t) x)) = 0
    dsimp only [F]
    rw [T_R1, ha, D.kill_R1]
  · intro x
    change D.P t (F (R2 large (A.b t) x)) = 0
    dsimp only [F]
    rw [T_R2, hb, D.kill_R2]
  · intro x
    change D.P t (F (R3 large (A.l t) x)) = 0
    dsimp only [F]
    rw [T_R3, hl, D.kill_R3]

private theorem commutation {n : ℕ} (hp : 101 < p)
    {A : Params large T} (D : Tower A) (t : τ) (l : ℂ_[p])
    (ha : A.a t = 0) (hb : A.b t = if large then 0 else 1) (hl : A.l t = if large then l else 0)
    (hpow : A.l t ^ p = A.l t)
    {B : Fin n → W p} {C : Fin n → W p →L[ℂ_[p]] ℂ_[p]} (hc : Chart large B C)
    (M : Matrix (Fin n) (Fin n) ℂ_[p])
    (hM : ∀ i j, M i j = C i (D.P t (T0 p hp large l (B j))))
    (N₁ N₂ : Matrix (Fin n) (Fin n) ℂ_[p])
    (hN : ∀ j, D.P t (X 0 (B j)) = D.P t (∑ i, N₁ i j • B i) ∧
      D.P t (X 1 (B j)) = D.P t (∑ i, N₂ i j • B i)) :
    M * N₁ = (p:ℂ_[p]) • (N₁ * M) ∧ M * N₂ = (p:ℂ_[p]) • (N₂ * M) := by
  have ha' : A.a t ^ p = A.a t := by rw [ha, zero_pow (by omega)]
  have hb' : A.b t ^ p = A.b t := by
    rw [hb]
    split
    · rw [zero_pow (by omega)]
    · rw [one_pow]
  have hF (x : W p) : D.P t (T0 p hp large l (D.P t x)) = D.P t (T0 p hp large l x) := by
    simpa only [ha, hb, hl, T0] using projected_T hp D t ha' hb' hpow x
  have h0 : (0:Fin 6) = 0 ∨ (0:Fin 6) = 1 := Or.inl rfl
  have h1 : (1:Fin 6) = 0 ∨ (1:Fin 6) = 1 := Or.inr rfl
  exact ⟨action_matrix hc (D.step6 t).toProj _ (X 0) M N₁ hM (projected_X D t l ha hb hl 0 h0)
      (T0_X p hp large l 0 h0) (fun j => (hN j).1) hF,
    action_matrix hc (D.step6 t).toProj _ (X 1) M N₂ hM (projected_X D t l ha hb hl 1 h1)
      (T0_X p hp large l 1 h1) (fun j => (hN j).2) hF⟩

theorem origin_frob8 (hp : 101 < p) {τ : Type} {T : τ → ℂ_[p]} {A : Params true T}
    (D : Tower A) (t : τ) (l : ℂ_[p]) (ha : A.a t = 0) (hb : A.b t = 0)
    (hl : A.l t = l) (hne : l ≠ 1) (hpow : l ^ p = l)
    (M : Matrix (Fin 8) (Fin 8) ℂ_[p])
    (hM : ∀ i j, M i j = coord8 p l i (D.P t (T0 p hp true l (basis8 p l j)))) :
    M 0 0 = 1 ∧ M * X₁₈ l = (p:ℂ_[p]) • (X₁₈ l * M) ∧
      M * X₂₈ l = (p:ℂ_[p]) • (X₂₈ l * M) := by
  have hc := origin_const (l := l) hp D t ha hb hl
  refine ⟨?_, commutation hp D t l ha hb hl (by rw [hl, hpow]) (chart8 hne) M hM _ _ ?_⟩
  · rw [hM]
    change rawCoord p 0 0 0 (D.P t (T0 p hp true l 1)) = 1
    rw [raw_zero, hc]
  · exact actions8 (D.kill_dx t) (D.kill_dy t) (D.kill_dz t)
      (ha ▸ D.kill_R1 t) (hb ▸ D.kill_R2 t) (hl ▸ D.kill_R3 t)

theorem origin_frob6 (hp : 101 < p) {τ : Type} {T : τ → ℂ_[p]} {A : Params false T}
    (D : Tower A) (t : τ) (l : ℂ_[p]) (ha : A.a t = 0) (hb : A.b t = 1)
    (hl : A.l t = 0) (M : Matrix (Fin 6) (Fin 6) ℂ_[p])
    (hM : ∀ i j, M i j = coord6 p i (D.P t (T0 p hp false l (basis6 p j)))) :
    M 0 0 = 1 ∧ M * X₁₆ ℂ_[p] = (p:ℂ_[p]) • (X₁₆ ℂ_[p] * M) ∧
      M * X₂₆ ℂ_[p] = (p:ℂ_[p]) • (X₂₆ ℂ_[p] * M) := by
  have hc := origin_const (l := l) hp D t ha hb hl
  refine ⟨?_, commutation hp D t l ha hb hl (by rw [hl, zero_pow (by omega)])
    chart6 M hM _ _ ?_⟩
  · rw [hM]
    change rawCoord p 0 0 0 (D.P t (T0 p hp false l 1)) = 1
    rw [raw_zero, hc]
  · exact actions6 (D.kill_dx t) (D.kill_dy t) (D.kill_dz t)
      (ha ▸ D.kill_R1 t) (hl ▸ D.kill_R3 t)

end Dwork.FKM
