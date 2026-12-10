import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.CriticalScale
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ModelArcs

open KcWPM KcSqrtLogArcs Filter MeasureTheory
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (unitMean)

namespace KcSqrtLogScale

theorem model_approx (Q : ℕ) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ M : ℕ in atTop, Even M →
      let W := width C M
      let τ := K/W
      2*τ*(Q:ℝ)^2 < 1 →
      ∀ x ∈ modelArcs Q τ, ‖WΦ M W x - QmodΦ M W Q τ x‖ ≤ ε*W ∧
        ‖QmodΦ M W Q τ x‖ ≤ 3*W := by
  obtain ⟨C,hC,H⟩ := fixed_arc_approx Q hK hε
  refine ⟨C,hC, ?_⟩
  have hw := tendsto_natCast_atTop_atTop.eventually (eventually_width hC (B:=1) le_rfl)
  filter_upwards [H,hw,eventually_ge_atTop 1] with M happrox hw hM he
  dsimp only
  let W := width C M
  change Real.sqrt M ≤ W ∧ _ at hw
  have hW : 1 ≤ W := (Real.one_le_sqrt.mpr (by exact_mod_cast hM)).trans hw.1
  intro hsep x hx
  obtain ⟨q,hq,a,ha,hd⟩ := hx.2
  obtain ⟨hq1,hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨ha',hac⟩ := Finset.mem_filter.mp ha
  have haq := Finset.mem_range.mp ha'
  have hpin : QmodΦ M W Q (K/W) x = unitMean q a * VΦ M W (x-(a:ℝ)/q) :=
    KcNPS.majorP_arcSum_single (VΦ M W) hsep hq1 hqQ haq hac hd
  let z := round (x-(a:ℝ)/q)
  let η := x-(a:ℝ)/q-(z:ℝ)
  have hη : |η| ≤ K/W := hd
  have hval := happrox he q a hq1 hqQ haq η hη
  have hv : VΦ M W (x-(a:ℝ)/q) = VΦ M W η := by
    convert VΦ_add_int M W η z using 2 <;> dsimp only [η] <;> ring
  have hp : WΦ M W x = WΦ M W ((a:ℝ)/q+η) := by
    convert WΦ_add_int M W ((a:ℝ)/q+η) z using 2 <;> dsimp only [η] <;> ring
  change ‖WΦ M W x - QmodΦ M W Q (K/W) x‖ ≤ ε*W ∧ ‖QmodΦ M W Q (K/W) x‖ ≤ 3*W
  rw [hpin,hv,hp]
  refine ⟨hval,?_⟩
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul (KcNPS.supD_unitMean_norm q a hq1)
    (norm_VΦ_le M hW η) (norm_nonneg _) zero_le_one

noncomputable def arcCost (Q : ℕ) (K : ℝ) := 64*((Q+1:ℝ)*(K+1))^2

theorem major_budget (Q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : ℝ, 0 < W →
      volume.real (modelArcs Q (K/W)) * (ε*W) * (6*W+ε*W) ≤ W/32 := by
  let L := arcCost Q K
  have hL : 0 ≤ L := by dsimp only [L, arcCost]; positivity
  let ε : ℝ := 1/(256*(L+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith
  have hey : ε*(256*(L+1)) = 1 := by dsimp [ε]; field_simp
  refine ⟨ε,hε,?_⟩
  intro W hW
  have hvol : volume.real (modelArcs Q (K/W)) ≤ L/W := volume_modelArcs Q hW hK
  have hb : L*ε*7 ≤ 1/32 := by nlinarith
  calc
    _ ≤ (L/W)*(ε*W)*(7*W) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right he1 hW.le]
    _ = (L*ε*7)*W := by field_simp
    _ ≤ (1/32)*W := mul_le_mul_of_nonneg_right hb hW.le
    _ = W/32 := by ring

end KcSqrtLogScale
