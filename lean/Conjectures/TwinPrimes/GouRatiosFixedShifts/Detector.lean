import Conjectures.TwinPrimes.GouRatiosFixedShifts.Isolation
import Conjectures.TwinPrimes.GouRatiosFixedShifts.CosineMellin

open scoped Topology ContDiff FourierTransform SchwartzMap
open Set Filter Complex MeasureTheory Real
namespace GouFixed.Detector
noncomputable section

def bump (h : ℕ) : ContDiffBump (h:ℝ) := ⟨1/4,1/3,by norm_num,by norm_num⟩
def seed (h m : ℕ) (x : ℝ) := x^m / m.factorial * bump h x
def lobe (h m : ℕ) := iteratedDeriv m (seed h m)

lemma smooth_seed (h m : ℕ) : ContDiff ℝ ∞ (seed h m) :=
  ((contDiff_id.pow m).div_const _).mul (bump h).contDiff

lemma smooth_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

lemma deriv_vanish {h m n : ℕ} {x : ℝ} (hx : 1/3 < |x-(h:ℝ)|) :
    iteratedDeriv n (seed h m) x = 0 := by
  have hv : seed h m =ᶠ[𝓝 x] fun _ => 0 := by
    have hcont : Continuous (fun y:ℝ => |y-(h:ℝ)|) := by fun_prop
    filter_upwards [(isOpen_lt (continuous_const (y:=(1/3:ℝ))) hcont).mem_nhds hx] with y hy
    unfold seed
    rw [(bump h).zero_of_le_dist (by simpa [bump, Real.dist_eq] using hy.le), mul_zero]
  exact (hv.iteratedDeriv_eq n).trans (by simp)

lemma plateau {h m : ℕ} {x : ℝ} (hx : |x-(h:ℝ)| ≤ 1/8) :
    lobe h m x = 1 := by
  have ht : x ∈ Metric.ball (h:ℝ) (bump h).rIn := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |x-(h:ℝ)| < 1/4
    linarith
  have he : seed h m =ᶠ[𝓝 x] fun y:ℝ => y^m/m.factorial := by
    filter_upwards [(bump h).eventuallyEq_one_of_mem_ball ht] with y hy
    simp only [seed,hy,Pi.one_apply,mul_one]
  rw [lobe, he.iteratedDeriv_eq m, iteratedDeriv_div_const,iteratedDeriv_pow]
  simp [Nat.descFactorial_self, Nat.factorial_ne_zero]

lemma supp_lobe (h m : ℕ) : Function.support (lobe h m) ⊆ Icc ((h:ℝ)-1/3) (h+1/3) := by
  intro x hx
  by_contra hn
  have hab : 1/3 < |x-(h:ℝ)| := by
    by_contra! hsmall
    obtain ⟨_,_⟩ := abs_le.mp hsmall
    exact hn ⟨by linarith, by linarith⟩
  exact hx (deriv_vanish hab)

lemma integral_lobe {h m : ℕ} (hh : 0 < h) (hm : 0 < m) :
    (∫ t in Ioi (0:ℝ), lobe h m t) = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f := iteratedDeriv n (seed h (n+1))
  have hs := smooth_iter (smooth_seed h (n+1)) n
  have hsupp : HasCompactSupport f := HasCompactSupport.intro
    (K:=Icc ((h:ℝ)-1/3) ((h:ℝ)+1/3)) isCompact_Icc (by
      intro t ht
      apply deriv_vanish
      by_contra! he
      obtain ⟨_,_⟩ := abs_le.mp he
      exact ht ⟨by linarith,by linarith⟩)
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hzero : f 0 = 0 := deriv_vanish (by rw [zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
  rw [lobe,iteratedDeriv_succ]
  change (∫ t in Ioi (0:ℝ), deriv f t) = 0
  rw [HasCompactSupport.integral_Ioi_deriv_eq (f:=f) (hs.of_le (by simp)) hsupp, hzero,neg_zero]

lemma lobe_on_pairs {X : ℝ} {h n j m : ℕ} (hX : 0<X) (hn : X≤n)
    (hm : ((n+j:ℕ):ℝ) ≤ X * (1+1/(8*((h:ℝ)+1)))) :
    lobe h m (X*Real.log (((n+j:ℕ):ℝ)/n)) = if j=h then 1 else 0 := by
  have H := positive_gap_band (h:=h) hX hn hm
  split_ifs with he
  · have hb := H.2.2 he
    apply plateau
    rw [abs_le]
    constructor <;> linarith [hb.1,hb.2]
  · apply deriv_vanish
    rcases lt_or_gt_of_ne he with hj | hj
    · have hh := H.1 hj
      exact (lt_abs.mpr (.inr (by linarith)))
    · have hh := H.2.1 hj
      exact (lt_abs.mpr (.inl (by linarith)))

end
end GouFixed.Detector
