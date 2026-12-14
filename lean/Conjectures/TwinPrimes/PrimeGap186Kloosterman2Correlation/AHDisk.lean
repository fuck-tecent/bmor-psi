import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHSpace

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.AHDisk.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The one-variable Artin–Hasse gauge on the disk of radius p^(3/4). -/

noncomputable section
namespace Dwork.Birch.AH
open DworkSpace Filter Topology

section Disk

variable {p : ℕ} [Fact p.Prime] {ρ : ℝ}

/-- The inverse of the monomial substitution from the disk in one variable. -/
def oneDisk (f : DworkSpace p 1 ρ) : TateDisk p (dworkRadius p 1 ρ) :=
  TateDisk.ofFun (fun k => f.coeff (fun _ => k)) <| by
    have h : Function.Injective (fun k : ℕ => fun _ : Fin 1 => k) := fun _ _ he =>
      congrFun he 0
    simpa only [Function.comp_def, Nat.cofinite_eq_atTop, dworkWeight_const, PosReal.pow_val]
      using f.tendsto_coeff_zero.comp h.tendsto_cofinite

theorem of_oneDisk (f : DworkSpace p 1 ρ) : DworkSpace.ofTateDisk (oneDisk f) = f := by
  apply DworkSpace.ext
  intro v
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv, coeff_ofTateDisk_const]
  rfl

theorem one_tElem :
    (tElem : DworkSpace p 1 ρ) = var 0 := by
  rw [tElem_eq_prod_var, Fintype.prod_unique]
  rfl

theorem eval_oneDisk (f : DworkSpace p 1 ρ) (x : ℂ_[p]) (hx : ‖x‖ ≤ (p : ℝ) ^ ρ) :
    TateDisk.eval x (by simpa only [dworkRadius_val, Nat.cast_one, one_mul] using hx)
      (oneDisk f) =
      DworkSpace.eval (fun _ : Fin 1 => x) (fun _ => hx) f := by
  have h := eval_ofTateDisk (fun _ : Fin 1 => x) (fun _ => hx) (oneDisk f)
  rw [of_oneDisk] at h
  simpa only [Fintype.prod_unique] using h.symm

theorem eval_zero_potential (hp : 64 < p) (hρ : ρ ≤ 3/4) (i : Fin 1) :
    DworkSpace.eval (fun _ : Fin 1 => 0)
      (fun _ => by rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg p) ρ)
      (potential p ρ i) = 0 := by
  rw [eval_potential hp hρ]
  have h (m : ℕ) : p ^ (m+1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  simp only [zero_pow (h _), mul_zero, tsum_zero]

end Disk

section Gauge

variable (p : ℕ) [Fact p.Prime]

abbrev gaugeRadius : PosReal := dworkRadius p 1 (3/4)

theorem gaugeRadius_val : (gaugeRadius p).1 = (p : ℝ) ^ ((3:ℝ)/4) := by
  rw [gaugeRadius, dworkRadius_val, Nat.cast_one, one_mul]

private lemma gauge_lt : (3:ℝ)/4 < (p:ℝ) / ((p:ℝ)-1) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (lt_div_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)

def eta : TateDisk p (gaugeRadius p) := oneDisk (etaElem (gauge_lt p) 0)

def g : TateDisk p (gaugeRadius p) := oneDisk (expD (potential p (3/4) 0))

def gi : TateDisk p (gaugeRadius p) := oneDisk (expD (-potential p (3/4) 0))

theorem g_mul_gi (hp : 64 < p) : g p * gi p = 1 := by
  apply DworkSpace.ofTateDisk_injective (n := 1) (ρ := 3/4)
  rw [map_mul, g, gi, of_oneDisk, of_oneDisk, map_one]
  exact expD_mul_expD_neg (norm_potential_lt hp le_rfl _)

theorem norm_gi_sub_one (hp : 64 < p) : ‖gi p - 1‖ < 1 := by
  rw [← norm_ofTateDisk (n := 1) (ρ := 3/4), map_sub, gi, of_oneDisk, map_one]
  exact norm_expD_sub_one (by rw [norm_neg]; exact norm_potential_lt hp le_rfl _)

theorem g_zero (hp : 64 < p) : TateDisk.evalZero (g p) = 1 := by
  have hz : ‖(0 : ℂ_[p])‖ ≤ (p:ℝ) ^ ((3:ℝ)/4) := by rw [norm_zero]; positivity
  rw [TateDisk.evalZero, g, eval_oneDisk _ _ hz,
    eval_expD (norm_potential_lt hp le_rfl _), eval_zero_potential hp le_rfl, padicExp_zero]

theorem gi_zero (hp : 64 < p) : TateDisk.evalZero (gi p) = 1 := by
  have h := congrArg TateDisk.evalZero (g_mul_gi p hp)
  rwa [map_mul, map_one, g_zero p hp, one_mul] at h

theorem D_g (hp : 64 < p) :
    TateDisk.D (g p) = g p * (eta p - dworkGamma p • TateDisk.T) := by
  apply DworkSpace.ofTateDisk_injective (n := 1) (ρ := 3/4)
  rw [← eulerOp_ofTateDisk 0, map_mul, map_sub, map_smul, ofTateDisk_T, one_tElem, g, eta,
      of_oneDisk, of_oneDisk, euler_expD 0 (norm_potential_lt hp le_rfl _),
      euler_potential hp le_rfl (gauge_lt p), etaElem_eq_add_tail, add_sub_cancel_left, mul_comm]

theorem D_gi (hp : 64 < p) :
    TateDisk.D (gi p) = gi p * (dworkGamma p • TateDisk.T - eta p) := by
  apply DworkSpace.ofTateDisk_injective (n := 1) (ρ := 3/4)
  rw [← eulerOp_ofTateDisk 0, map_mul, map_sub, map_smul, ofTateDisk_T, one_tElem, gi, eta,
      of_oneDisk, of_oneDisk, euler_expD 0 (by rw [norm_neg]; exact norm_potential_lt hp le_rfl _),
      map_neg, euler_potential hp le_rfl (gauge_lt p), etaElem_eq_add_tail, sub_add_cancel_left,
      mul_comm]

end Gauge
end Dwork.Birch.AH
