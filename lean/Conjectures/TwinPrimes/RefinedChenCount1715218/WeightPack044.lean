import Conjectures.TwinPrimes.RefinedChenCount1715218.WeightPack031
import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack032
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack043

open Finset Filter Real
open Chen1715.Prime
open Goldbach.Dyadic2k.HighModulus

namespace Chen1715.Weight

private theorem eventually_highCut :
    ∀ᶠ X : ℕ in atTop,
      (((2^scaleIndex X:ℕ):ℝ))^(1/2-1/10^14:ℝ) ≤ (X:ℝ)^(1/2-1/10^15:ℝ) := by
  let a : ℝ := 1/2-1/10^14
  let b : ℝ := 1/2-1/10^15
  have hab : 0 < b-a := by norm_num [a,b]
  filter_upwards [eventually_ge_atTop (1:ℕ), ((tendsto_rpow_atTop hab).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((4:ℝ)^a)] with X hX hbig
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hH : (((2^scaleIndex X:ℕ):ℝ)) ≤ 4*(X:ℝ) := by exact_mod_cast (scaleIndex_bounds hX).2
  calc
    _ ≤ (4*(X:ℝ))^a := Real.rpow_le_rpow (by positivity) hH (by norm_num [a])
    _ = (4:ℝ)^a*(X:ℝ)^a := Real.mul_rpow (by norm_num) hx.le
    _ ≤ (X:ℝ)^(b-a)*(X:ℝ)^a := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem APInput.of_typeII {u : ℝ} (h : TypeII (highAdmissible u)) : APInput u := by
  let σ : ℝ := 1/2-1/10^15
  filter_upwards [logError_saving_of_split h 4 2 (σ := σ)
    (by norm_num [σ]) (show (0:ℝ) < 1 by norm_num),
    eventually_highCut,eventually_ge_atTop (1:ℕ)] with X hSave hcut hX
  obtain ⟨hlo,hhi⟩ := scaleIndex_bounds hX
  refine ⟨scaleIndex X,(show X ≤ X+2 by omega).trans hlo,hhi,?_⟩
  intro Q c helig hmod hcoeff
  have hb : ModulusBound (2^scaleIndex X) 2 Q c := ⟨hmod,by norm_num; exact hcoeff⟩
  let D := ⌊(X:ℝ)^σ⌋₊
  have hd₀ : D ≤ (2^scaleIndex X) := by
    have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
    have hd : (D:ℝ) ≤ (X:ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num [σ] : σ ≤ 1)).trans_eq (Real.rpow_one _))
    exact (Nat.cast_le.mp hd).trans ((show X ≤ X+2 by omega).trans hlo)
  have hd₁ : (((2^scaleIndex X:ℕ):ℝ))^(1/2-1/10^14:ℝ) ≤ (D:ℝ)+1 :=
    hcut.trans (Nat.lt_floor_add_one ((X:ℝ)^σ)).le
  have hd₂ : Q.filter (fun q : ℕ => (X:ℝ)^σ < q) = Q.filter (fun n => D < n) := by
    ext n
    simp only [mem_filter,D,Nat.floor_lt (by positivity : 0 ≤ (X:ℝ)^σ)]
  have hHigh : highAdmissible u (scaleIndex X) (Q.filter (fun q : ℕ => (X:ℝ)^σ < q)) c :=
    ⟨Q,D,helig,hd₂,hd₁,hd₀⟩
  simpa [weightedError] using hSave Q c hHigh hb

theorem eventually_AP_of_typeII {u : ℝ} (hu : 0 < u)
    (h : TypeII (highAdmissible u)) :
    ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, (U:ℝ) ≤ (X:ℝ)^(1/10^7:ℝ) →
      ∀ seed : ArithmeticFunction ℝ, Chen1715.Normal.Seed u X U seed →
        Chen1715.Normal.AP u X U seed :=
  AP_ready hu (Chen1715.Base.geometry hu) (.of_typeII h)

end Chen1715.Weight
