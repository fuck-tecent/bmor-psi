import Conjectures.TriangleLogSaving.Am112.AmEuler
namespace PairBudget
open Finset
noncomputable section

theorem scale_choice {N : ℕ} (hN : 1 ≤ N) :
    ∃ y : ℕ, 2 ≤ y ∧ 2*N ≤ y^160 ∧ y^160 ≤ 2^161*N := by
  have hex : ∃ y : ℕ, 2*N ≤ y^160 :=
    ⟨2*N,(Nat.le_pow (by decide : 0 < 160))⟩
  let y := Nat.find hex
  have hlow : 2*N ≤ y^160 := Nat.find_spec hex
  have hy : 2 ≤ y := by
    by_contra! h
    interval_cases y <;> norm_num at hlow <;> omega
  have hprev : (y-1)^160 < 2*N := by
    by_contra! h
    exact Nat.find_min hex (by dsimp [y];omega : y-1 < Nat.find hex) h
  refine ⟨y,hy,hlow,?_⟩
  calc
    y^160 ≤ (2*(y-1))^160 := Nat.pow_le_pow_left (by omega) _
    _ = 2^160*(y-1)^160 := mul_pow _ _ _
    _ ≤ 2^160*(2*N) := Nat.mul_le_mul_left _ hprev.le
    _ = _ := by rw [pow_succ];ring

set_option maxRecDepth 2048 in
theorem scale_good : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ y : ℕ,
    0 < retained y.primesLE (y^16) ∧
    (Real.log (2*(N:ℝ)))^2 / (retained y.primesLE (y^16))^2 *
       (((N:ℝ)+1)*corrMass y.primesLE + ((y^16:ℕ):ℝ)^6) +
       2*(y:ℝ)*(Real.log (2*(N:ℝ)))^2 ≤ C*N := by
  obtain ⟨c,hc,hcM⟩ := mass_ge
  obtain ⟨c₀,hc₀,hcQ⟩ := corr_le
  let k : ℝ := (2*160^2)/c
  let r₀ : ℝ := c*(Real.log 2)^2/2
  let D : ℝ := 2^161
  have hk : 0 < k := by dsimp [k];positivity
  have hlog₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hr₀ : 0 < r₀ := by dsimp [r₀];positivity
  have hD : 0 < D := by dsimp [D];positivity
  let C₁ := k*(2*c₀)*2
  let C₂ := k*r₀⁻¹*D
  let C₃ := 2*160^2*D
  refine ⟨C₁+C₂+C₃, by dsimp [C₁,C₂,C₃];positivity,?_⟩
  intro N hN
  obtain ⟨y,hy,hylow,hyhigh⟩ := scale_choice hN
  let P := y.primesLE
  let R := retained P (y^16)
  let M := mass P
  let Q := corrMass P
  let L := Real.log (2*(N:ℝ))
  let V := Real.log (y:ℝ)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hy2 : (2:ℝ) ≤ y := by exact_mod_cast hy
  have hy1 : (1:ℝ) ≤ y := by linarith
  have hy0 : 0 < (y:ℝ) := by linarith
  have hbV : Real.log 2 ≤ V := Real.log_le_log (by norm_num) hy2
  have hV : 0 < V := hlog₂.trans_le hbV
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hpowR : (2:ℝ)*N ≤ (y:ℝ)^160 := by exact_mod_cast hylow
  have hpowR' : (y:ℝ)^160 ≤ D*N := by dsimp [D];exact_mod_cast hyhigh
  have hLV : L ≤ 160*V := by
    have hlog := Real.log_le_log (x:=2*(N:ℝ)) (by positivity) hpowR
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    exact hlog
  have hLsq : L^2 ≤ 160^2*V^2 := by
    calc
      _ ≤ (160*V)^2 := pow_le_pow_left₀ hL0 hLV 2
      _ = _ := by ring
  have hMd : c*V^2 ≤ M := hcM y hy
  have hMR : M/2 ≤ R := retained_ge y hy
  have hQ : Q ≤ c₀*M := hcQ y
  have hQ0 : 0 ≤ Q := by dsimp [Q,corrMass,wt];positivity
  have hrmin : r₀ ≤ R := by
    have hs := pow_le_pow_left₀ hlog₂.le hbV 2
    dsimp [r₀]
    linarith only [hMd,hMR,mul_le_mul_of_nonneg_left hs hc.le]
  have hR := hr₀.trans_le hrmin
  have hLR : L^2/R ≤ k := by
    have h₁ : c*L^2 ≤ c*(160^2*V^2) := mul_le_mul_of_nonneg_left hLsq hc.le
    have h₂ : c*V^2 ≤ 2*R := by linarith
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 160^2 by positivity)
    apply (div_le_iff₀ hR).mpr
    dsimp [k]
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    nlinarith only [h₁,h₃]
  have hQR : Q/R ≤ 2*c₀ := by
    apply (div_le_iff₀ hR).mpr
    have hmul := mul_le_mul_of_nonneg_left (show M ≤ 2*R by linarith) hc₀.le
    nlinarith only [hQ,hmul]
  have hRinv : R⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hrmin
  have h96 : ((y^16:ℕ):ℝ)^6 ≤ D*N := by
    rw [Nat.cast_pow,←pow_mul]
    exact (pow_le_pow_right₀ hy1 (show 16*6 ≤ 160 by decide)).trans hpowR'
  have hVle : V ≤ (y:ℝ) := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
  have htail : 2*(y:ℝ)*L^2 ≤ C₃*N := by
    have hvSq := pow_le_pow_left₀ hV.le hVle 2
    have hv := mul_le_mul_of_nonneg_left hvSq (show (0:ℝ) ≤ 160^2 by positivity)
    have hP := (pow_le_pow_right₀ hy1 (show 3 ≤ 160 by decide)).trans hpowR'
    calc
      _ ≤ 2*(y:ℝ)*(160^2*(y:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (hLsq.trans hv) (by positivity)
      _ = (2*160^2)*(y:ℝ)^3 := by ring
      _ ≤ (2*160^2)*(D*N) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by dsimp [C₃];ring
  have hcorr : (L^2/R)*(Q/R)*((N:ℝ)+1) ≤ C₁*N := by
    have hmul := mul_le_mul hLR hQR (by positivity : 0 ≤ Q/R) hk.le
    calc
      _ ≤ (k*(2*c₀))*(2*N) := mul_le_mul hmul (by linarith) (by positivity) (by positivity)
      _ = _ := by dsimp [C₁];ring
  have hcost : (L^2/R)*R⁻¹*(((y^16:ℕ):ℝ)^6) ≤ C₂*N := by
    have hmul := mul_le_mul hLR hRinv (by positivity : 0 ≤ R⁻¹) hk.le
    calc
      _ ≤ (k*r₀⁻¹)*(D*N) := mul_le_mul hmul h96 (by positivity) (by positivity)
      _ = _ := by dsimp [C₂];ring
  refine ⟨y,hR,?_⟩
  change L^2/R^2*(((N:ℝ)+1)*Q+((y^16:ℕ):ℝ)^6) + 2*(y:ℝ)*L^2 ≤ _
  calc
    _ = (L^2/R)*(Q/R)*((N:ℝ)+1) + (L^2/R)*R⁻¹*(((y^16:ℕ):ℝ)^6) + 2*(y:ℝ)*L^2 := by
      field_simp
    _ ≤ C₁*N + C₂*N + C₃*N := add_le_add (add_le_add hcorr hcost) htail
    _ = _ := by ring

end
end PairBudget
