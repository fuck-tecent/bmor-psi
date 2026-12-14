import Conjectures.Goldbach.Ogp12SieveShift.SsRough
import Conjectures.Goldbach.Ogp12SieveShift.SsPBound

/- Sieve-level estimates for real-coordinate sieving alone.
   Compare Ogp12SieveShift.SsPBound, with an adjustable power saving. -/
namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology GaussianChen Ogp12ErdosTotal_aux
noncomputable section
namespace ACost
open SComp (cut gate_sum)
variable {X q U : ℕ} {δ t : ℝ}

def width (δ t : ℝ) := (1/2 - t - 4*δ)/2

lemma limits (hx : (1:ℝ) < X) (hq : q.Prime)
    (hl : (X:ℝ)^(0.1:ℝ) ≤ q) (hu : (q:ℝ) < (X:ℝ)^(0.4:ℝ)) :
    ssT X q ∈ Set.Icc (0.1:ℝ) 0.4 := by
  have hx' : (0:ℝ) < X := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl' := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hl
  have hu' := Real.log_le_log hq' hu.le
  rw [Real.log_rpow hx'] at hl' hu'
  exact ⟨(le_div_iff₀ (Real.log_pos hx)).mpr hl',(div_le_iff₀ (Real.log_pos hx)).mpr hu'⟩

lemma bounds (hd : 0 < δ) (hd' : δ < 0.005) (ht : t ∈ Set.Icc (0.1:ℝ) 0.4) :
    0.04 ≤ width δ t ∧ width δ t ≤ 0.30 ∧ 0.1 ≤ 1/2-t := by
  obtain ⟨hl,hu⟩ := ht
  unfold width
  constructor
  · linarith
  constructor <;> linarith

lemma cut_width (hd : 0 < δ) (hd' : δ < 0.005) :
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0.1:ℝ) 0.4, ∀ U : ℕ,
      (X:ℝ)^(width δ t) < (U:ℝ)+1 → ∀ c : ℤ, 0 < cut c 0 U ∧
        (1-50*δ)*(1/2-t)*Real.log X ≤ 2*cut c 0 U := by
  filter_upwards [eventually_gt_atTop 1,ssLog.eventually
    (eventually_ge_atTop (2*ssDenomError/δ))] with X hx hl
  intro t ht U hu c
  have hx1 : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hx0 : (0:ℝ) < X := by positivity
  have hL := Real.log_pos hx1
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hu.le
  rw [Real.log_rpow hx0,width] at hlog
  rw [div_le_iff₀ hd] at hl
  have hg := (bounds hd hd' ht).2.2
  have h₁ : 0 < (1-50*δ)*(1/2-t)*Real.log X := by
    have h₂ : 0 < 1-50*δ := by linarith
    have h₃ : 0 < 1/2-t := by linarith
    positivity
  have h₂ := mul_le_mul_of_nonneg_right hg (show 0 ≤ δ*Real.log X by positivity)
  unfold cut
  rw [gate_sum c (by positivity : 0 ≤ (U:ℝ)+1),show ssPr 0 = ∅ by simp [ssPr],
    sum_empty,sub_zero]
  constructor <;> linarith only [h₁,h₂,hlog,hl]

lemma size_width (hx : (1:ℝ) < X) (hq : q.Prime)
    (hu : (U:ℝ) ≤ (X:ℝ)^(width δ (ssT X q))) :
    (q:ℝ)*U^2 ≤ (X:ℝ)^((1:ℝ)/2-4*δ) := by
  have hx' : (0:ℝ) < X := by linarith
  have ht : (q:ℝ) = (X:ℝ)^(ssT X q) := by
    rw [ssT,Real.rpow_def_of_pos hx',mul_comm,div_mul_cancel₀ _ (Real.log_pos hx).ne']
    exact (Real.exp_log (by exact_mod_cast hq.pos : (0:ℝ) < q)).symm
  calc
    _ ≤ (q:ℝ) * ((X:ℝ)^(width δ (ssT X q)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)
    _ = _ := by
      rw [ht,sq,← Real.rpow_add hx',← Real.rpow_add hx']
      congr 1
      unfold width
      ring

lemma error_width (hd : 0 < δ) (hd' : δ < 0.005)
    (hx : (1:ℝ) < X) (hq : q.Prime) (hl : 1 ≤ Real.log X)
    (hu : (q:ℝ)*U^2 ≤ (X:ℝ)^((1:ℝ)/2-4*δ)) :
    (X:ℝ)^((1:ℝ)/2+2*δ)*U^2 ≤
      (4*(1-δ)*Real.log X)*((X:ℝ)^(1-δ)/q) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  rw [← mul_div_assoc,le_div_iff₀ hq']
  calc
    _ = (X:ℝ)^((1:ℝ)/2+2*δ) * ((q:ℝ)*U^2) := by ring
    _ ≤ (X:ℝ)^((1:ℝ)/2+2*δ) * (X:ℝ)^(1/2-4*δ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ (X:ℝ)^(1-δ) := by
      rw [← Real.rpow_add (by linarith : (0:ℝ) < X)]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (by linarith) hl)

end ACost
end
end Conjectures.Goldbach.Anon12Factor_aux
