import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftCore

/-!
Separation of the six-variable splitting function. Its Euler derivatives
are obtained by inserting each power of the one-variable Tate algebra in
the selected coordinate.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace

variable (p : ℕ) [Fact p.Prime]
private theorem disk_hasSum (f : TateDisk p (Birch.rd p)) :
    HasSum (fun n => f.coeff n • (TateDisk.T ^ n)) f := by
  let U : WeightedC0 p ℕ (fun n => PosReal.pow (Birch.rd p) n) →+ TateDisk p (Birch.rd p) :=
    { toFun := fun z => ⟨z⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous U := TateDisk.toWeightedIsometry.symm.continuous
  have hs := (WeightedC0.hasSum_single f.toWeighted).map U hc
  refine hs.congr_fun (fun n => ?_)
  apply TateDisk.ext
  intro k
  symm
  change WeightedC0.single (w := fun n => PosReal.pow (Birch.rd p) n) n (f.coeff n) k = _
  rw [WeightedC0.single_apply,TateDisk.coeff_smul,TateDisk.coeff_T_pow]
  split <;> simp

private theorem place_sum (i : Fin 6) (f : TateDisk p (Birch.rd p)) :
    HasSum (fun n => f.coeff n • (var i ^ n)) (place p i f) := by
  have hs := (disk_hasSum p f).map (place p i).toLinearMap.toAddMonoidHom (place p i).continuous
  exact hs.congr_fun fun n => by
    symm
    change place p i (f.coeff n • TateDisk.T ^ n) = _
    rw [map_smul,place_T_pow]

theorem eval_place (i : Fin 6) (f : TateDisk p (Birch.rd p))
    (x : Fin 6 → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ rho p) :
    eval x hx (place p i f) = TateDisk.eval (x i) (hx i) f := by
  have hs := (place_sum p i f).map (evalCLM x hx).toLinearMap.toAddMonoidHom
    (evalCLM x hx).continuous
  exact hs.unique ((TateDisk.summable_eval (x i) (hx i) f).hasSum.congr_fun fun n => by
    symm
    change _ = evalCLM x hx (f.coeff n • var i ^ n)
    rw [evalCLM_apply,map_smul,map_pow,eval_var,smul_eq_mul])

theorem place_T_mul (i : Fin 6) (f : TateDisk p (Birch.rd p)) (k : ℕ) :
    place p i (TateDisk.T ^ k * f) = var i ^ k * place p i f := by
  have h := ((disk_hasSum p f).mul_left (TateDisk.T ^ k)).map
    (place p i).toLinearMap.toAddMonoidHom (place p i).continuous
  refine h.unique (((place_sum p i f).mul_left (var i ^ k)).congr_fun fun n => ?_)
  symm
  change _ = place p i (TateDisk.T ^ k * (f.coeff n • TateDisk.T ^ n))
  rw [mul_smul_comm,mul_smul_comm,← pow_add,← pow_add,map_smul,place_T_pow]

private theorem D_pow (n : ℕ) :
    TateDisk.D ((TateDisk.T : TateDisk p (Birch.rd p)) ^ n) =
      (n : ℂ_[p]) • (TateDisk.T ^ n) := by
  apply TateDisk.ext
  intro k
  simp only [TateDisk.coeff_D,TateDisk.coeff_smul,TateDisk.coeff_T_pow]
  split
  · subst k
    rfl
  · simp

theorem euler_place (i j : Fin 6) (f : TateDisk p (Birch.rd p)) :
    eulerOp j (place p i f) = if i = j then place p i (TateDisk.D f) else 0 := by
  let L : TateDisk p (Birch.rd p) →L[ℂ_[p]] DworkSpace p 6 (rho p) :=
    if i = j then (place p i).comp TateDisk.D else 0
  have hL : L f = if i = j then place p i (TateDisk.D f) else 0 := by
    simp only [L]; split <;> rfl
  rw [← hL]
  have hs := (place_sum p i f).map (eulerOp j).toLinearMap.toAddMonoidHom (eulerOp j).continuous
  refine hs.unique (((disk_hasSum p f).map L.toLinearMap.toAddMonoidHom L.continuous).congr_fun
    fun n => ?_)
  symm
  change L (f.coeff n • (TateDisk.T ^ n)) = eulerOp j (f.coeff n • (var i ^ n))
  rw [map_smul,map_smul,var_pow,eulerOp_monomial]
  by_cases hij : i = j
  · subst j
    simp only [L, ite_true, ContinuousLinearMap.comp_apply,D_pow,map_smul,place_T_pow,
      var_pow,Pi.single_eq_same]
  · simp [L,hij]

variable (hp : 101 < p) (large : Bool)

theorem theta6_eval (x : Fin 6 → ℂ_[p]) (hx : ∀ i, ‖x i‖ ≤ (p:ℝ) ^ rho p) :
    eval x hx (theta6 p hp large) =
      ∏ i : Fin 6, if i = 4 ∧ large = false then 1 else
        TateDisk.eval (x i) (show ‖x i‖ ≤ (Birch.rd p).1 from hx i) (Birch.AH.theta p hp) := by
  rw [theta6,map_prod]
  exact Finset.prod_congr rfl fun i _ => by
    unfold piece
    split
    · exact map_one _
    · exact eval_place _ _ _ _ _

theorem eval_zero {ρ : ℝ} (f : DworkSpace p 6 ρ)
    (h0 : ∀ _i : Fin 6, ‖(0 : ℂ_[p])‖ ≤ (p:ℝ) ^ ρ) :
    eval (fun _ => 0) h0 f = f.coeff 0 := by
  change (∑' v : Idx, f.coeff v * ∏ j : Fin 6, (0:ℂ_[p]) ^ v j) = _
  rw [tsum_eq_single 0]
  · simp
  · intro v hv
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (show v j ≠ 0 from hj)),mul_zero]

theorem theta6_zero : (theta6 p hp large).coeff 0 = 1 := by
  have h0 : ∀ _i : Fin 6, ‖(0 : ℂ_[p])‖ ≤ (p:ℝ) ^ rho p :=
    fun _ => by rw [norm_zero]; positivity
  rw [← eval_zero p _ h0,theta6_eval]
  refine Finset.prod_eq_one fun _ _ => ?_
  split
  · rfl
  · exact Birch.AH.theta_zero p hp

theorem euler_one {ρ : ℝ} (i : Fin 6) : eulerOp i (1 : DworkSpace p 6 ρ) = 0 := by
  apply DworkSpace.ext
  intro v
  rw [coeff_eulerOp,coeff_one,coeff_zero]
  split
  · next h => subst v; simp
  · exact mul_zero _

private theorem euler_other (i : Fin 6) (S : Finset (Fin 6)) (hS : i ∉ S) :
    eulerOp i (∏ j ∈ S, piece p hp large j) = 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty,euler_one]
  | @insert j S hj ih =>
    have hji : j ≠ i := fun h => hS (Finset.mem_insert.mpr (Or.inl h.symm))
    have hS' : i ∉ S := fun h => hS (Finset.mem_insert_of_mem h)
    have hd : eulerOp i (piece p hp large j) = 0 := by
      unfold piece
      split
      · exact euler_one _ _
      · rw [euler_place,ite_eq_right hji]
    rw [Finset.prod_insert hj,eulerOp_mul,hd,ih hS',zero_mul,mul_zero,zero_add]

theorem euler_theta6 (i : Fin 6) (hi : ¬ (i = 4 ∧ large = false)) :
    eulerOp i (theta6 p hp large) =
      (dworkGamma p • var i - ((p:ℂ_[p]) * dworkGamma p) • var i ^ p) * theta6 p hp large := by
  have hbase : eulerOp i (piece p hp large i) =
      (dworkGamma p • var i - ((p:ℂ_[p]) * dworkGamma p) • var i ^ p) *
        piece p hp large i := by
    rw [piece,ite_eq_right hi,euler_place,ite_eq_left rfl,Birch.AH.D_theta,
      sub_mul,smul_mul_assoc,smul_mul_assoc,map_sub,map_smul,map_smul,
      place_T_mul,← pow_one (TateDisk.T : TateDisk p (Birch.rd p)),place_T_mul,pow_one]
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc]
  rw [theta6,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),eulerOp_mul,hbase,
    euler_other p hp large i _ (Finset.notMem_erase _ _),mul_zero,add_zero,mul_assoc]

theorem euler_theta6_dummy : eulerOp 4 (theta6 p hp false) = 0 := by
  have hbase : piece p hp false 4 = 1 := by simp [piece]
  rw [theta6,← Finset.mul_prod_erase _ _ (Finset.mem_univ (4:Fin 6)),hbase,one_mul]
  exact euler_other _ _ _ _ _ (Finset.notMem_erase _ _)

end Dwork.FKM.Shift
