import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveDefs
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkTraceHomotopy
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.AHTheta

/-!
Shifted Frobenius on six positive variables.

The restriction and extraction operators are those of the public
Deligne 1977 development. We work with its nuclearity criterion for a
strict restriction, and use the exact splitting function from the
Friedlander–Iwaniec 1985 development.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace

def rho (p : ℕ) : ℝ := 1 / (4 * (p:ℝ))

lemma rho_nonneg (p : ℕ) : 0 ≤ rho p := by unfold rho; positivity

lemma rho_lt (p : ℕ) (hp : 101 < p) : rho p < 1/6 := by
  have hp' : (101:ℝ) < p := by exact_mod_cast hp
  rw [rho, div_lt_iff₀ (by positivity)]
  linarith

lemma le_mul_rho (p : ℕ) [Fact p.Prime] : 1/6 ≤ (p:ℝ)*rho p := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  unfold rho
  field_simp
  norm_num

def h {p : ℕ} [Fact p.Prime] {ρ : ℝ} (q : ℕ) (U V : DworkSpace p 6 ρ) :=
  ∑ i ∈ Finset.range q, U ^ i * V ^ (q-1-i)

def Hprod {p : ℕ} [Fact p.Prime] {ρ : ℝ} (q : ℕ) (large j1 j2 j3 : Bool) (a b l : ℂ_[p]) :
    DworkSpace p 6 ρ :=
  (if j1 then 1 else h q L1 (M1 a)) * (if j2 then 1 else h q (L2 large) (M2 b)) *
    (if j3 then 1 else h q (L3 large) (M3 large l))

variable (p : ℕ) [Fact p.Prime]

private def tateCLM :
    TateDisk p (Birch.rd p) →L[ℂ_[p]] WeightedC0 p ℕ (fun n => PosReal.pow (Birch.rd p) n) where
  toFun f := f.toWeighted
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := TateDisk.toWeightedIsometry.continuous

private theorem variation (i : Fin 6) (n : ℕ) :
    ‖((var i : DworkSpace p 6 (rho p))^n).toWeighted‖ ≤
      1 * (PosReal.pow (Birch.rd p) n).1 := by
  change ‖(var i : DworkSpace p 6 (rho p))^n‖ ≤ _
  rw [norm_var_pow,PosReal.pow_val,one_mul,Real.rpow_mul (by positivity),Real.rpow_natCast]
  exact le_rfl

def place (i : Fin 6) : TateDisk p (Birch.rd p) →L[ℂ_[p]] DworkSpace p 6 (rho p) :=
  toWeightedCLM.symm.toContinuousLinearMap.comp
    ((WeightedC0.mkCLM (w := fun n => PosReal.pow (Birch.rd p) n)
      (fun n => ((var i : DworkSpace p 6 (rho p))^n).toWeighted)
      1 zero_le_one (variation p i)).comp (tateCLM p))

theorem place_T_pow (i : Fin 6) (n : ℕ) :
    place p i (TateDisk.T ^ n) = var i ^ n := by
  have hf : tateCLM p (TateDisk.T ^ n) =
      WeightedC0.single (w := fun k => PosReal.pow (Birch.rd p) k) n (1 : ℂ_[p]) := by
    apply WeightedC0.ext
    intro k
    change ((TateDisk.T : TateDisk p (Birch.rd p))^n).coeff k = _
    rw [TateDisk.coeff_T_pow,WeightedC0.single_apply]
  unfold place
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hf,
    WeightedC0.mkCLM_single,one_smul]
  rfl

variable (hp : 101 < p) (large j1 j2 j3 : Bool) (a b l : ℂ_[p])

def piece (i : Fin 6) : DworkSpace p 6 (rho p) :=
  if i = 4 ∧ large = false then 1 else place p i (Birch.AH.theta p hp)

def theta6 : DworkSpace p 6 (rho p) := ∏ i : Fin 6, piece p hp large i

def up : DworkSpace p 6 (rho p) →L[ℂ_[p]] W p :=
  (restrictCLM (le_mul_rho p)).comp (dworkUpShift p (Fact.out : p.Prime).pos (p-1))

def transfer (g : DworkSpace p 6 (rho p)) : EndW p :=
  ((up p).comp (mulLeftCLM (theta6 p hp large * g))).comp (restrictCLM (rho_lt p hp).le)

def T : EndW p := transfer p hp large (Hprod p large j1 j2 j3 a b l)

theorem T_coeff (f : W p) (v : Idx) :
    (T p hp large j1 j2 j3 a b l f).coeff v =
    ((theta6 p hp large * Hprod p large j1 j2 j3 a b l) *
      restrict (rho_lt p hp).le f).coeff (fun i => p * v i + (p-1)) := rfl

theorem T_nuclear :
    IsNuclear (dworkToWeightedOp (T p hp large j1 j2 j3 a b l)) := by
  rw [T,transfer,dworkToWeightedOp_comp]
  exact (isNuclear_dworkRestrictCLM (rho_lt p hp)).comp_left _

end Dwork.FKM.Shift
