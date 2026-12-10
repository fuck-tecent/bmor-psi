import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertLemmaFive
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertSharpCompression

/-! Dyadic integration in the quadratic frequency for the bootstrap of §7. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm)
noncomputable section

def rsSlice (N a : ℝ) := ∫ g : ℝ in -(1/N^3)..1/N^3, rsOriginalSixth N a g

theorem rs_slice_continuous (N : ℝ) : Continuous (rsSlice N) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold rsOriginalSixth Function.uncurry rsQuartic eK
  fun_prop

theorem rs_slice_nonneg {N : ℝ} (hN : 0 < N) (a : ℝ) : 0 ≤ rsSlice N a :=
  intervalIntegral.integral_nonneg (neg_le_self (by positivity))
    (fun _ _ => by unfold rsOriginalSixth; positivity)

theorem rs_compress_slice {N D : ℝ} (hN : 0 < N) (hD : 0 < D) :
    D*rsI N ≤ 16*(∫ a : ℝ in 0..D, rsSlice N a) := by
  have h := rs_period_compression (rsBand N) hD (show 0 < 1/N^3 by positivity)
  have he (a g : ℝ) : rsRawSixth (rsBand N) a g = rsOriginalSixth N a g := by
    have hh (n : ℕ) : typeIPhase ((n:ℝ)^2*a+(n:ℝ)^4*g) = eK (rsQuartic a g n) := by
      apply congrArg eK
      unfold rsQuartic
      ring
    simp only [rsRawSixth,rsOriginalSixth,hh]
  simp_rw [he] at h
  exact h

theorem rs_dyadic_integral {F : ℝ → ℝ} (hf : Continuous F) (hp : ∀ x, 0 ≤ F x)
    {t D B U : ℝ} (ht : 0 < t) (hD : 0 < D) (hB : 0 ≤ B)
    (hbase : (∫ x : ℝ in 0..t, F x) ≤ U)
    (hband : ∀ δ : ℝ, t ≤ δ → δ ≤ D → (∫ x : ℝ in δ..2*δ, F x) ≤ B*δ) :
    (∫ x : ℝ in 0..D, F x) ≤ U+2*B*D := by
  have hmono {v w : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) : (∫ x : ℝ in 0..v, F x) ≤ ∫ x : ℝ in 0..w, F x :=
    intervalIntegral.integral_mono_interval le_rfl hv hw (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  by_cases hDt : D ≤ t
  · exact ((hmono hD.le hDt).trans hbase).trans (le_add_of_nonneg_right (by positivity))
  let b := fun k : ℕ => (2:ℝ)^k*t
  have h0 : b 0 = t := by simp [b]
  have hs (k : ℕ) : b (k+1) = 2*b k := by dsimp [b]; rw [pow_succ]; ring
  have hb0 (k : ℕ) : t ≤ b k := by
    dsimp [b]
    exact le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
  obtain ⟨m,hm⟩ := exists_nat_ge (D/t)
  have hex : ∃ n : ℕ, D ≤ b n := by
    refine ⟨m,(div_le_iff₀ ht).mp (hm.trans ?_)⟩
    exact_mod_cast (show m < 2^m from Nat.lt_two_pow_self).le
  let n := Nat.find hex
  have hn : D ≤ b n := Nat.find_spec hex
  have hmin (k : ℕ) (hk : k < n) : b k < D := lt_of_not_ge (Nat.find_min hex hk)
  have hpos : n ≠ 0 := by
    intro hz
    rw [hz,h0] at hn
    exact hDt hn
  have htop : b n ≤ 2*D := by
    have hcut := hmin (n-1) (by omega)
    have hh := hs (n-1)
    rw [show n-1+1=n by omega] at hh
    linarith
  have hsum : ∑ k ∈ range n, b k = b n-t := by
    have ht' := sum_range_sub b n
    simp_rw [hs,show ∀ v:ℝ, 2*v-v=v by intro v; ring] at ht'
    rwa [h0] at ht'
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := n)
    (fun j _ => hf.intervalIntegrable (μ := volume) (b j) (b (j+1)))
  rw [h0] at hi
  have hi' := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 t)
    (hf.intervalIntegrable t (b n))
  have hbnd : (∫ x : ℝ in t..b n, F x) ≤ B*(b n-t) := by
    rw [← hi,← hsum,mul_sum]
    apply sum_le_sum
    intro k hk
    rw [hs]
    exact hband (b k) (hb0 k) (hmin k (mem_range.mp hk)).le
  have htot := hmono hD.le hn
  have hend := mul_le_mul_of_nonneg_left (show b n-t ≤ 2*D by linarith) hB
  linarith only [htot,hi',hbase,hbnd,hend]

end
end RivatSargos2001

/-! Real-scale bounds used by the quadratic–quartic sixth moment bootstrap. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

def rsPowerBound (b : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ {N : ℝ}, 1 ≤ N → rsI N ≤ B*N^b

def rsSmallAlpha : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ {N : ℝ}, 16 ≤ N →
    (∫ a : ℝ in 0..1/Real.sqrt N, rsSlice N a) ≤ B*N^η

theorem rs_log_sixth_absorb {η N : ℝ} (hη : 0 < η) (hN : 1 ≤ N) :
    (Real.log N)^6 ≤ (6/η)^6*N^η := by
  have hN0 : 0 < N := by linarith
  have h := Real.log_le_rpow_div hN0.le (show 0 < η/6 by positivity)
  have hu : N^(η/6)/(η/6) = 6/η * N^(η/6) := by field_simp
  rw [hu] at h
  apply (pow_le_pow_left₀ (Real.log_nonneg hN) h 6).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hN0.le]
  congr 2
  ring

theorem rs_I_trivial {N : ℝ} (hN : 0 < N) : rsI N ≤ 128*N^3 := by
  let S := rsBand N
  have hcard : (S.card:ℝ) ≤ 2*N := by
    have hle : S.card ≤ ⌊2*N⌋₊ := by simp [S,rsBand]
    exact (show (S.card:ℝ) ≤ (⌊2*N⌋₊:ℝ) by exact_mod_cast hle).trans (Nat.floor_le (by positivity))
  have hpt (x y : ℝ) :
      ‖∑ n ∈ S, (1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6 ≤ (2*N)^6 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    have hh (n : ℕ) : ‖(1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖ = 1 := by
      rw [one_mul]; exact Complex.norm_exp_ofReal_mul_I _
    simpa only [hh,sum_const,nsmul_eq_mul,mul_one] using hcard
  have hp (y : ℝ) : rsProfile S (fun _ => 1) y ≤ (2*N)^6 := by
    have hc : Continuous (fun x : ℝ => ‖∑ n ∈ S, (1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6) := by
      unfold typeIPhase; fun_prop
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (hc.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hpt x y)
    unfold rsProfile
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using h
  let L := 1/N^3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hL)
    ((rs_profile_continuous S (fun _ => 1)).intervalIntegrable _ _) intervalIntegrable_const (fun y _ => hp y)
  refine h.trans_eq ?_
  simp only [intervalIntegral.integral_const,smul_eq_mul,L]
  field_simp
  ring

theorem rs_power_initial : rsPowerBound 4 := by
  refine ⟨128,by norm_num,?_⟩
  intro N hN
  apply (rs_I_trivial (by linarith : 0 < N)).trans
  rw [Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by omega)) (by norm_num)

end
end RivatSargos2001
