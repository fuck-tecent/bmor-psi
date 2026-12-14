import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenConductorMerge
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallConductorsCoprime
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingClosing
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenLiftBudget
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem occupied_mass_budget (a:ℝ) (ha:0<a) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ (L U j p:ℕ) (β:ℕ→ℝ),
      (∀ m, |β m| ≤ 1) →
      p ∈ Ico ⌈(X:ℝ)^(1/10:ℝ)⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ → 2^j≤p → p<2*2^j →
      p≤U → L≤U → U≤2*2^j → Ioc L U ⊆ Ioc (2^j-1) (2^j-1+2^j) →
      let Q:=finalLevel X (a+3)
      let K:=2^terminalLevel X (2^j)
      (∑t∈Icc 1 Q,(1/(t.totient:ℝ))*
        ∑ r∈Icc 1 Q,smallPairMass X t L U K r
          (fun θ m=>(if m.Coprime X ∧ m.Coprime t then (β m:ℂ) else 0)*θ m)) ≤
        C*(X:ℝ)*(Real.log (X:ℝ))^(-a) := by
  obtain ⟨C,hC,char⟩ := merged_character_block (a+1) (by linarith) small_conductors_power_saving
  refine ⟨2*Real.exp 1*C,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [char,hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with X h lb hx
  intro L U j p β hb hp lo hi pu lu u2 span Q K
  let ℓ:=Real.log (X:ℝ)
  change 1≤ℓ at lb
  have lp : 0<ℓ := zero_lt_one.trans_le lb
  have re : (a+1)+2=a+3 := by ring
  have hcast : (Q:ℝ) ≤ (X:ℝ)^(1/2:ℝ)/ℓ^(a+3) := Nat.floor_le (by positivity)
  have xn : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have QXr : (Q:ℝ) ≤ X := by
    apply hcast.trans
    apply (div_le_self (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Real.one_le_rpow lb (by linarith))).trans
    simpa using Real.rpow_le_rpow_of_exponent_le xn (by norm_num : (1/2:ℝ)≤1)
  have QX : Q≤X := by exact_mod_cast QXr
  have point (t:ℕ) (ht:t∈Icc 1 Q) :
      (∑ r∈Icc 1 Q,smallPairMass X t L U K r
        (fun θ m=>(if m.Coprime X ∧ m.Coprime t then (β m:ℂ) else 0)*θ m)) ≤
        C*(X:ℝ)*ℓ^(-(a+1)) := by
    let b (m:ℕ) : ℂ := if m.Coprime X ∧ m.Coprime t then (β m:ℂ) else 0
    have bound (m:ℕ) : ‖b m‖≤1 := by
      dsimp [b]
      split_ifs
      · simpa only [Complex.norm_real,Real.norm_eq_abs] using hb m
      · simp
    apply h t Q L U j p (mem_Icc.mp ht).1 ((mem_Icc.mp ht).2.trans QX) QX _ hp lo hi pu lu u2 span b bound
    simpa only [re,ℓ] using hcast
  have upper := lift_totient_budget lb QXr
  calc
    _ ≤ ∑t∈Icc 1 Q,(1/(t.totient:ℝ))*(C*(X:ℝ)*ℓ^(-(a+1))) :=
      sum_le_sum fun t ht=> mul_le_mul_of_nonneg_left (point t ht) (by positivity)
    _ = (∑t∈Icc 1 Q,1/(t.totient:ℝ))*(C*(X:ℝ)*ℓ^(-(a+1))) := (sum_mul ..).symm
    _ ≤ (2*Real.exp 1*ℓ)*(C*(X:ℝ)*ℓ^(-(a+1))) :=
      mul_le_mul_of_nonneg_right upper (by positivity)
    _ = _ := by
      have expid : ℓ*ℓ^(-(a+1))=ℓ^(-a) := by
        calc
          _ = ℓ^(1:ℝ)*ℓ^(-(a+1)) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add lp]; congr 1; ring
      change _ = 2*Real.exp 1*C*(X:ℝ)*ℓ^(-a)
      rw [←expid]; ring

end ChenMoving
