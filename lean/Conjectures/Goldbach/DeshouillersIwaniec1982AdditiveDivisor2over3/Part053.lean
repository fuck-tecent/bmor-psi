import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part052
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part049

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
open scoped ContDiff
noncomputable section

/-- Half-octaves sufficing for smooth coordinate extensions. -/
def subBand (n : ℕ) : ℕ × Bool :=
  (Nat.log 2 n, decide (3*2^(Nat.log 2 n) ≤ 2*n))

def bandScale (s : ℕ × Bool) : ℝ := (2:ℝ)^s.1*(if s.2 then 3/2 else 1)

theorem subBand_ratio {n : ℕ} (hn : 0 < n) :
    0 < bandScale (subBand n) ∧ (n:ℝ)/bandScale (subBand n) ∈ Icc (1:ℝ) (3/2) := by
  let j := Nat.log 2 n
  have a : 2^j ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have b : n < 2^j*2 := by simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have ar : (2:ℝ)^j ≤ n := by exact_mod_cast a
  have br : (n:ℝ) < (2:ℝ)^j*2 := by exact_mod_cast b
  have hj : 0 < (2:ℝ)^j := by positivity
  by_cases h : 3*2^j ≤ 2*n
  · have hr : 3*(2:ℝ)^j ≤ 2*n := by exact_mod_cast h
    have id : bandScale (subBand n) = (2:ℝ)^j*(3/2) := by simp [bandScale,subBand,j] at *; simp_all
    rw [id];have hz : 0 < (2:ℝ)^j*(3/2) := by positivity
    exact ⟨hz,(le_div_iff₀ hz).mpr (by linarith),(div_le_iff₀ hz).mpr (by linarith)⟩
  · have hr : 2*(n:ℝ) < 3*(2:ℝ)^j := by exact_mod_cast lt_of_not_ge h
    have id : bandScale (subBand n) = (2:ℝ)^j := by simp [bandScale,subBand,j] at *;simp_all
    rw [id];exact ⟨hj,(le_div_iff₀ hj).mpr (by linarith),(div_le_iff₀ hj).mpr (by linarith)⟩

def coordinateGate (s : ℝ) := 1-lowWindow (4*s-5/2)
def boundedCoordinate (s : ℝ) := 1+coordinateGate s*lowWindow (s-1/2)*(s-1)

theorem coordinateGate_smooth : ContDiff ℝ ∞ coordinateGate := by
  unfold coordinateGate lowWindow
  exact contDiff_const.sub (w0_contDiff.comp ((contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const))
theorem boundedCoordinate_smooth : ContDiff ℝ ∞ boundedCoordinate := by
  unfold boundedCoordinate lowWindow
  exact contDiff_const.add ((coordinateGate_smooth.mul (w0_contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))).mul (contDiff_id.sub contDiff_const))

theorem boundedCoordinate_eq {s : ℝ} (hs : s ∈ Icc (1:ℝ) (3/2)) :
    coordinateGate s=1 ∧ boundedCoordinate s=s := by
  have g : coordinateGate s=1 := by rw [coordinateGate,lowWindow_zero (by linarith [hs.1])];ring
  rw [boundedCoordinate,g,lowWindow_one (by linarith [hs.2])];exact ⟨rfl,by ring⟩

theorem coordinateGate_zero : coordinateGate 0 = 0 := by rw [coordinateGate,lowWindow_one (by norm_num)];ring

end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Signed
open Set Complex
noncomputable section

theorem rectangle_difference {a b c d D : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (F X Y : ℝ → ℝ → ℂ)
    (hx : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => F t y) (X x y) x)
    (hy : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (X x) (Y x y) y)
    (hY : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖Y x y‖ ≤ D) :
    ‖(F b d-F b c) - (F a d-F a c)‖ ≤ D*(d-c)*(b-a) := by
  have h₁ := left_mem_Icc.mpr hcd
  have h₂ := right_mem_Icc.mpr hcd
  have hh (x : ℝ) (h : x ∈ Icc a b) : ‖X x d-X x c‖ ≤ D*(d-c) := by
    have he := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y (h' : y ∈ Icc c d) => (hy x h y h').differentiableAt)
      (fun y h' => by rw [(hy x h y h').deriv]; exact hY x h y h')
      (convex_Icc c d) h₁ h₂
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hcd)] using he
  have hDiff x (h : x ∈ Icc a b) := (hx x h d h₂).sub (hx x h c h₁)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (h : x ∈ Icc a b) => (hDiff x h).differentiableAt)
    (fun x h => by rw [(hDiff x h).deriv]; exact hh x h)
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using he

/-- On normalized frequency rectangles, summing absolute mixed differences
loses just the area, independent of the number of lattice cells. -/
theorem rectangular_abel_budget {H K D : ℝ} (hH : 0 < H) (hK : 0 < K)
    (A B : ℕ) (hA : (A:ℝ) ≤ 2*H) (hB : (B:ℝ) ≤ 2*K) (hD : 0 ≤ D)
    (F X Y : ℝ → ℝ → ℂ)
    (hx : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, HasDerivAt (fun t => F t y) (X x y) x)
    (hy : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, HasDerivAt (X x) (Y x y) y)
    (hY : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, ‖Y x y‖ ≤ D) :
    ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B,
      ‖(F (((i:ℝ)+1)/H) (((j:ℝ)+1)/K)-F (((i:ℝ)+1)/H) ((j:ℝ)/K)) -
       (F ((i:ℝ)/H) (((j:ℝ)+1)/K)-F ((i:ℝ)/H) ((j:ℝ)/K))‖ ≤ 4*D := by
  have cell {N n : ℕ} {T : ℝ} (hT : 0 < T) (hn : n ∈ Finset.range N) (hh : (N:ℝ) ≤ 2*T) :
      (Icc ((n:ℝ)/T) (((n:ℝ)+1)/T)) ⊆ Icc (0:ℝ) 2 := by
    apply Icc_subset_Icc (by positivity)
    apply (div_le_iff₀ hT).mpr
    exact le_trans (by exact_mod_cast Finset.mem_range.mp hn : (n:ℝ)+1 ≤ N) hh
  have width (x t : ℝ) : (x+1)/t-x/t=1/t := by ring
  calc _ ≤ ∑ _i ∈ Finset.range A, ∑ _j ∈ Finset.range B, D*(1/K)*(1/H) := by
         refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
         have ha := cell hH hi hA
         have hb := cell hK hj hB
         exact (rectangle_difference (show (i:ℝ)/H ≤ ((i:ℝ)+1)/H by gcongr <;> linarith)
           (show (j:ℝ)/K ≤ ((j:ℝ)+1)/K by gcongr <;> linarith) F X Y
           (fun x h y h' => hx x (ha h) y (hb h')) (fun x h y h' => hy x (ha h) y (hb h'))
           (fun x h y h' => hY x (ha h) y (hb h'))).trans_eq (by rw [width,width])
       _ = ((A:ℝ)/H)*((B:ℝ)/K)*D := by simp; ring
       _ ≤ 4*D := by
         have ha := (div_le_iff₀ hH).mpr hA
         have hb := (div_le_iff₀ hK).mpr hB
         nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul ha hb (by positivity) (by norm_num)) hD]
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK Filter
open scoped ContDiff Topology
noncomputable section

/-- Build the logarithmic test from a smooth physical profile on [1,8].
Outside the dilated positive interval its physical value is exactly zero. -/
def windowOfNormalized {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ t ∉ Icc (1:ℝ) 8, f t = 0) : WinTest τ (8*τ) where
  profile u := f (Real.exp (u-Real.log τ))
  smooth := hf.comp (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const))
  compact := by
    apply (isCompact_Icc (a:=Real.log τ) (b:=Real.log (8*τ))).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro u hu
    have h : Real.exp (u-Real.log τ) ∈ Icc (1:ℝ) 8 := by
      by_contra hn; exact hu (hs _ hn)
    rw [Real.exp_sub,Real.exp_log hτ] at h
    refine ⟨(Real.log_le_iff_le_exp hτ).mpr ?_,(Real.le_log_iff_exp_le (by positivity)).mpr ?_⟩
    · linarith [(le_div_iff₀ hτ).mp h.1]
    · exact (div_le_iff₀ hτ).mp h.2
  window := by
    intro u hu
    have h : Real.exp (u-Real.log τ) ∈ Icc (1:ℝ) 8 := by
      by_contra hn; exact hu (hs _ hn)
    rw [Real.exp_sub,Real.exp_log hτ] at h
    exact ⟨by linarith [(le_div_iff₀ hτ).mp h.1],(div_le_iff₀ hτ).mp h.2⟩

theorem windowOfNormalized_physical {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ t ∉ Icc (1:ℝ) 8, f t = 0) (t : ℝ) :
    (windowOfNormalized hτ f hf hs).physical t = f (t/τ) := by
  by_cases ht : 0 < t
  · simp only [WinTest.physical,if_pos ht,windowOfNormalized,Real.exp_sub,Real.exp_log ht,Real.exp_log hτ]
  · rw [WinTest.physical,if_neg ht,hs]
    intro h
    linarith [h.1,div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) hτ.le]

theorem windowOfNormalized_intrinsic {τ : ℝ} (hτ : 0 < τ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ t ∉ Icc (1:ℝ) 8, f t = 0) :
    intrinsicWeight (windowOfNormalized hτ f hf hs) = fun t => f t/(t:ℂ) := by
  funext t
  unfold intrinsicWeight
  rw [windowOfNormalized_physical, mul_div_cancel_left₀ _ hτ.ne']

def cellDifference (F : ℝ → ℝ → ℝ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) (t : ℝ) :=
  (F x₁ y₁ t-F x₀ y₁ t)-(F x₁ y₀ t-F x₀ y₀ t)

theorem cell_smooth {F : ℝ → ℝ → ℝ → ℂ} (h : ∀ x y, ContDiff ℝ ∞ (F x y))
    (x₀ x₁ y₀ y₁ : ℝ) : ContDiff ℝ ∞ (cellDifference F x₀ x₁ y₀ y₁) :=
  ((h _ _).sub (h _ _)).sub ((h _ _).sub (h _ _))

theorem cell_support {F : ℝ → ℝ → ℝ → ℂ} (h : ∀ x y t, t ∉ Icc (1:ℝ) 8 → F x y t = 0)
    (x₀ x₁ y₀ y₁ : ℝ) (t : ℝ) (ht : t ∉ Icc (1:ℝ) 8) :
    cellDifference F x₀ x₁ y₀ y₁ t = 0 := by simp [cellDifference,h _ _ t ht]

theorem cell_iteratedDeriv {F : ℝ → ℝ → ℝ → ℂ} (h : ∀ x y, ContDiff ℝ ∞ (F x y))
    (x₀ x₁ y₀ y₁ : ℝ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (cellDifference F x₀ x₁ y₀ y₁) t =
      cellDifference (fun x y => iteratedDeriv j (F x y)) x₀ x₁ y₀ y₁ t := by
  have hj (x y : ℝ) : ContDiffAt ℝ j (F x y) t := ((h _ _).of_le (by exact_mod_cast le_top)).contDiffAt
  unfold cellDifference
  rw [iteratedDeriv_fun_sub ((hj _ _).sub (hj _ _)) ((hj _ _).sub (hj _ _)),
    iteratedDeriv_fun_sub (hj _ _) (hj _ _),iteratedDeriv_fun_sub (hj _ _) (hj _ _)]
end
end DiAdditiveResearch.Signed
end
