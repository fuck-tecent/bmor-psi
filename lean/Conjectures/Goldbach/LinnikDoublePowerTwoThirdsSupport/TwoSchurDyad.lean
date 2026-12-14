import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTrunc
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurCut
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurMinor

/- TwoTruncBlock -/
section

/-! Dyadic ranges for the least prime remaining after the initial sifting. -/
noncomputable section
namespace Lin2.Trunc
open Finset LinnikK3Outside.SteppedVariance

def least (N m : ℕ) : ℕ := if m = 1 then N+1 else m.minFac
def limit (N m : ℕ) : ℕ := min N (m * least N m)
def primes (N X Z : ℕ) : Finset ℕ :=
  (Ico Z (2*Z)).filter fun p => p.Prime ∧ y N ≤ p ∧ p < X
def blocks (N X : ℕ) : Finset ℕ :=
  ((range (Nat.log 2 N + 1)).image fun i => 2^i).filter fun Z => Z ≤ N ∧ y N ≤ 2*Z ∧ Z < X
def box (N X Z : ℕ) (g : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 (N/Z), ∑ p ∈ primes N X Z,
    if m*p ≤ limit N m then (g m : ℂ) * phase (((m*p : ℕ) : ℝ)*x) else 0

theorem primes_spec {N X Z p : ℕ} (hp : p ∈ primes N X Z) :
    p.Prime ∧ Z ≤ p ∧ p < 2*Z := by
  exact ⟨(mem_filter.mp hp).2.1, mem_Ico.mp (mem_filter.mp hp).1⟩

theorem blocks_spec {N X Z : ℕ} (hZ : Z ∈ blocks N X) :
    0 < Z ∧ Z ≤ N ∧ y N ≤ 2*Z ∧ Z < X := by
  obtain ⟨hi,hz⟩ := mem_filter.mp hZ
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact ⟨pow_pos (by decide) _, hz⟩

theorem blocks_card (N X : ℕ) : (blocks N X).card ≤ Nat.log 2 N + 1 :=
  (card_filter_le _ _).trans (card_image_le.trans (le_of_eq (card_range _)))

theorem box_continuous (N X Z : ℕ) (g : ℕ → ℝ) : Continuous (box N X Z g) := by
  unfold box
  refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun p _ => ?_
  by_cases he : m*p ≤ limit N m
  · simp only [ite_eq_left he]
    unfold phase
    fun_prop
  · simp only [ite_eq_right he]
    exact continuous_const

end Lin2.Trunc
end

end

/- TwoSchurBudget -/
section

/-! Uniform logarithmic savings down to the lower cutoff for the short primes. -/
namespace Lin2.SchurPrime
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped Topology
noncomputable section

theorem scale_saving {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10)
    (C : ℝ) (hC : 0 ≤ C) (l : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, Trunc.y N ≤ 2*Z →
      C * logScale N ^ l ≤ (Z:ℝ)^η := by
  have ht := (Trunc.log_div_y l hη).const_mul (2*C*4^l)
  rw [mul_zero] at ht
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    hlog.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0:ℕ)] with N hn hL hN
  intro Z hZ
  have hl : 1 ≤ Real.log (N:ℝ) := hL
  have hu : logScale N ≤ 4 * Real.log N := by linarith only [hl, logScale_le hN]
  have hS := one_le_logScale hN
  have h₁ : 2*C*4^l * (Real.log N ^ l / (Trunc.y N:ℝ)^η) < 1 := hn
  have hy := Trunc.y_pos N
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h₁
  have ht' : (2:ℝ)^η ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (hη'.trans (by norm_num : (1:ℝ)/10 ≤ 1))).trans_eq (Real.rpow_one _)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ ≤ 2 * (C * (4 * Real.log N) ^ l) := by gcongr
    _ = 2*C*4^l * Real.log N ^ l := by ring
    _ ≤ (Trunc.y N:ℝ)^η := h₁.le
    _ ≤ (2 * (Z:ℝ)) ^ η :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hZ) hη.le
    _ ≤ 2 * (Z:ℝ)^η := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ht' (by positivity)

theorem kernel_size {Z N : ℕ} (hN : 0 < N) (hZ : (Z:ℝ) ≤ (N:ℝ)^(1/3:ℝ)) :
    (N:ℝ) * logScale N ^ 6 + (Z:ℝ)*(N:ℝ)^(0.51:ℝ) ≤ 2 * (N:ℝ) * logScale N ^ 6 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hu : (Z:ℝ) * (N:ℝ)^(0.51:ℝ) ≤ N := by
    refine (mul_le_mul_of_nonneg_right hZ (by positivity : 0 ≤ (N:ℝ)^(0.51:ℝ))).trans ?_
    rw [← Real.rpow_add (by positivity : (0:ℝ)<N)]
    exact (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1:ℝ)/3+0.51 ≤ 1)).trans_eq (Real.rpow_one _)
  have hl : (N:ℝ) ≤ (N:ℝ)*logScale N^6 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_logScale hN))
  linarith

theorem envelope_le {Z N : ℕ} (hZ : 0 < Z) (hz : Z ≤ N) :
    (1 + 2 * Real.log (2 * (Z:ℝ))) ^ 2 ≤ (2 * logScale N)^2 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hZ.trans_le hz
  have h₁ : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have h₂ : (Z:ℝ) ≤ N := by exact_mod_cast hz
  have h₃ := Real.log_nonneg (show (1:ℝ) ≤ 2 * (Z:ℝ) by linarith)
  have h₄ := Real.log_le_log (by positivity : (0:ℝ) < 2*Z)
    (show (2:ℝ) * Z ≤ 2 * (N:ℝ)^2 by nlinarith)
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  unfold logScale
  linarith

theorem cost_le {Z N : ℕ} (hN : 0 < N) (hZ : 0 < Z) (hz : Z ≤ N)
    {η C F : ℝ} (hC : 0 ≤ C) {A : Set ℝ} {P : Detector N A} (hP : P.good Z η) :
    (1 + 2 * Real.log (2 * (Z:ℝ))) ^ 2 *
      (2 * (((N/Z:ℕ):ℝ)*F^2) * (C * (2 * (N:ℝ) * logScale N ^ 6)) * P.primeCost Z) ≤
        32 * C * F^2 * (N:ℝ)^2 * logScale N ^ 9 / (Z:ℝ)^η := by
  have hl := one_le_logScale hN
  have h := Detector.primeCost_le hP
  have hp : P.primeCost Z ≤ 2 * logScale N * (Z:ℝ)^(1-η) :=
    h.trans (mul_le_mul_of_nonneg_right (count_dyadic_le hN) (by positivity))
  have hn := P.primeCost_nonneg Z
  calc
    _ ≤ (2 * logScale N)^2 *
        (2 * ((N:ℝ)/Z*F^2) * (C * (2 * (N:ℝ) * logScale N ^ 6)) *
          (2 * logScale N * (Z:ℝ)^(1-η))) := by
      have he := envelope_le hZ hz
      have hd := Nat.cast_div_le (α := ℝ) (m := N) (n := Z)
      gcongr
    _ = _ := by
      rw [Real.rpow_sub (by positivity : (0:ℝ)<Z), Real.rpow_one]
      field_simp
      ring

theorem save_box {η N Z C F : ℝ} {k : ℕ} {L : ℝ}
    (hL : 0 < L) (hZ : 0 < Z) (hs : 128*C*F^2 * L^(2*k+11) ≤ Z^η) :
    32 * C * F^2 * N^2 * L^9 / Z^η ≤ (N / (2 * L^(k+1)))^2 := by
  rw [div_pow]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg N)
  rw [mul_comm 2 k, pow_add, pow_mul] at h
  rw [pow_add L k 1]
  linarith only [h]

end
end Lin2.SchurPrime

end

/- TwoSchurDyad -/
section

/-! Dyadic Type II bound for the full least-prime decomposition.
Only the original short prime sets are used on the divisor-counting side. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate
noncomputable section
namespace SchurPrime

theorem one_box {N X H Z : ℕ} (hN : 0 < N) (hx : X ≤ ⌈(N:ℝ)^(1/3:ℝ)⌉₊)
    (hb : Z ∈ Trunc.blocks N X) {A : Set ℝ} (hA : MeasurableSet A) (ha : A ⊆ line)
    {f : ℝ → ℂ} (hf : Continuous f) {C F η : ℝ} (hC : 0 < C)
    {P : Detector N A} (hp : P.good Z η) {k : ℕ}
    (hs : 128*C*F^2 * logScale N^(2*k+11) ≤ (Z:ℝ)^η)
    (hk : ∀ r t : ℕ, 0 < r → 0 < t → r*t ≤ N → ∀ j : ℤ,
      (∫ x in A, ‖f x‖^2 * ‖B t ((r:ℝ)*(x+(j:ℝ)/H))‖) ≤
        C * ((N:ℝ) * logScale N ^ 6 + (t:ℝ)*(N:ℝ)^(0.51:ℝ)))
    {g : ℕ → ℝ} (hg : ∀ m ∈ Icc 1 N, |g m| ≤ F) (j : ℤ) :
    ‖∫ x in A, conj (f x) * Trunc.box N X Z g (x+(j:ℝ)/H)‖ ≤
        (N:ℝ) / (2*logScale N^(k+1)) := by
  obtain ⟨hZ,hz,_,hX⟩ := Trunc.blocks_spec hb
  have hl : 0 < logScale N := zero_lt_one.trans_le (one_le_logScale hN)
  have htop := (Nat.lt_ceil.mp (hX.trans_le hx)).le
  let K := C * (2 * (N:ℝ) * logScale N ^ 6)
  have h₀ : (∫ x in A, ‖f x‖ ^ 2) ≤ K := by
    have hu := (hk 1 1 (by decide) (by decide) (by simpa using (show 1 ≤ N from hN)) j).trans
      (mul_le_mul_of_nonneg_left (kernel_size hN
        ((Nat.cast_le.mpr (show 1 ≤ Z from hZ)).trans htop)) hC.le)
    simpa only [B, Finset.sum_range_one, pow_zero, norm_one, mul_one] using hu
  have h₁ (r : ℕ) (hr : 0 < r) (hrz : r*Z ≤ N) :
      (∫ x in A, ‖f x‖ ^ 2 * ‖B Z ((r:ℝ)*(x+(j:ℝ)/H))‖) ≤ K :=
    (hk r Z hr hZ hrz j).trans (mul_le_mul_of_nonneg_left (kernel_size hN htop) hC.le)
  have hcoeff (m : ℕ) (hm : m ∈ Icc 1 (N/Z)) : ‖(g m:ℂ)‖ ≤ F := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hg m (Icc_subset_Icc_right (Nat.div_le_self N Z) hm)
  have hr : Trunc.primes N X Z ⊆ Ico Z (2*Z) :=
    fun _ h => mem_Ico.mpr (Trunc.primes_spec h).2
  have hpr := prime_cut_bound (Nat.div_pos hz hZ) hZ hr
    (fun _ h => (Trunc.primes_spec h).1) ((j:ℝ)/H) (Trunc.limit N) (a := fun m => (g m:ℂ))
    hcoeff hA ha P hf h₀ h₁
  have hu := hpr.trans ((cost_le (F := F) hN hZ hz hC.le hp).trans (save_box hl (by positivity) hs))
  exact le_of_sq_le_sq hu (by positivity)

end SchurPrime

theorem typeII (H : ℕ) (hH : 0 < H) (D F η : ℝ) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hη : 0 < η) (hη' : η ≤ 1/10) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ minor H N →
    ∀ {f : ℝ → ℂ}, Continuous f →
    (∀ x ∈ A, ‖f x‖ ≤ D * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
    ∀ {X : ℕ}, X ≤ ⌈(N:ℝ)^(1/3:ℝ)⌉₊ →
    (∀ Z ∈ Trunc.blocks N X, ∃ P : Detector N A, P.good Z η) →
    ∀ {g : ℕ → ℝ}, (∀ m ∈ Icc 1 N, |g m| ≤ F) → ∀ j : ℤ,
      ‖∫ x in A, conj (f x) * (∑ Z ∈ Trunc.blocks N X, Trunc.box N X Z g (x+(j:ℝ)/H))‖ ≤
        (N:ℝ) / logScale N ^ k
    := by
  obtain ⟨C,hC,hev⟩ := shifted_kernel H hH D hD
  have hs := SchurPrime.scale_saving hη hη' (128 * C * F^2)
    (mul_nonneg (by positivity) (pow_nonneg hF 2)) (2*k+11)
  filter_upwards [hev, hs, eventually_gt_atTop (0:ℕ)] with N hkernel hsave hN
  intro A hA ha f hf hdom X hX hP g hg j
  have hl := zero_lt_one.trans_le (one_le_logScale hN)
  have hline := ha.trans (minor_subset _ _)
  have hb (Z : ℕ) (hZ : Z ∈ Trunc.blocks N X) :
      ‖∫ x in A, conj (f x) * Trunc.box N X Z g (x+(j:ℝ)/H)‖ ≤
        (N:ℝ) / (2*logScale N^(k+1)) := by
    obtain ⟨P,hp⟩ := hP Z hZ
    exact SchurPrime.one_box hN hX hZ hA hline hf hC hp (hsave Z (Trunc.blocks_spec hZ).2.2.1)
      (hkernel hA ha hf hdom) hg j
  have hi (Z : ℕ) : IntegrableOn
      (fun x => conj (f x) * Trunc.box N X Z g (x+(j:ℝ)/H)) A :=
    Schur.int_on hline ((Complex.continuous_conj.comp hf).mul
      ((Trunc.box_continuous N X Z g).comp (continuous_id'.add continuous_const)))
  have hcard : ((Trunc.blocks N X).card:ℝ) ≤ 2 * logScale N :=
    (Nat.cast_le.mpr (Trunc.blocks_card N X)).trans
      (by simpa only [Nat.cast_add,Nat.cast_one] using count_dyadic_le hN)
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun Z _ => hi Z)]
  refine (norm_sum_le ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤
    (N:ℝ) / (2*logScale N^(k+1)))).trans_eq ?_
  rw [pow_succ]
  field_simp

end
end Lin2

end
