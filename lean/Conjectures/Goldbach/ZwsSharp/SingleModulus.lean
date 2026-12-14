import Conjectures.Goldbach.ZwsSharp.FixedCells
import Conjectures.Goldbach.ZwsSharp.ResidueLimits

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: SingleModulus. Grouped and scoped for this proof. -/
/- SingleModulus.lean -/
section
noncomputable section
namespace SpectralChen.Matrix
open Filter Real Wave LargeSieve
open scoped Topology

theorem volume_pos {N : ℕ} (hN : 1 < N) : 0 < volume N := by
  have hl := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  unfold volume
  positivity

lemma even_mono : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left

theorem band_length {b : Band} {N d : ℕ} (hN : 1 < N) (h : d ∈ b.mods N) :
    (d:ℝ) < (N:ℝ)^b.size := by
  obtain ⟨⟨hd,_⟩,_,_,ht⟩ := Band.mem.mp h
  have hm : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Wave.len, div_lt_iff₀ (Real.log_pos hm), mul_comm] at ht
  rw [Real.rpow_def_of_pos (by linarith),← Real.exp_log hp]
  exact Real.exp_lt_exp.mpr ht

theorem band_card (b : Band) {N : ℕ} (hN : 1 < N) :
    ((b.mods N).card : ℝ) ≤ (N:ℝ)^b.size := by
  by_cases h : (b.mods N).Nonempty
  · let d := (b.mods N).max' h
    have hs : b.mods N ⊆ Finset.Icc 1 d :=
      fun _ ht => Finset.mem_Icc.mpr ⟨(Band.mem.mp ht).1.1,Finset.le_max' _ _ ht⟩
    have hh : (b.mods N).card ≤ d := by simpa using Finset.card_le_card hs
    exact le_trans (by exact_mod_cast hh : ((b.mods N).card:ℝ) ≤ d)
      (band_length hN (Finset.max'_mem _ _)).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty,Nat.cast_zero]
    positivity

theorem single_sum (b : Band) (N : ℕ) :
    (∑ m ∈ center N, b.weight N m) =
      ∑ d ∈ b.mods N, b.cf N d * count (center N) d := by
  rw [Finset.sum_congr rfl fun m (hm : m ∈ center N) => b.expand hm,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [count_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by split <;> simp

def oneKernel (b : Band) (N : ℕ) : ℝ :=
  (∑ d ∈ b.mods N, b.cf N d * ((N.totient:ℝ)/(2*d))) / volume N

theorem one_error {N : ℕ} (b : Band) (hN : 1 < N) {B : ℝ}
    (hb : ∀ d ∈ b.mods N, |b.cf N d| ≤ B) :
    |mass b.weight N - oneKernel b N| ≤
      ((b.mods N).card : ℝ) * (B * (2 * tau N)) / volume N := by
  rw [mass,oneKernel,single_sum,← sub_div,abs_div,abs_of_pos (volume_pos hN),
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (volume_pos hN).le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ b.mods N, B * (2*tau N) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨⟨hd',_⟩,_,hc,_⟩ := Band.mem.mp hd
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hb d hd) (unit_error (by omega) hd' hc)
        (abs_nonneg _) ((abs_nonneg _).trans (hb d hd))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

lemma scale_one {x : ℝ} (hp : 0 < x) :
    x^(4/5:ℝ) * (x^(1/40:ℝ) * (2*x^(1/40:ℝ))) / (x / (2*log x)) =
      4 * log x * x^(-(3/20:ℝ)) := by
  have h : x^(4/5:ℝ) * x^(1/40:ℝ) * x^(1/40:ℝ) / x = x^(-(3/20:ℝ)) := by
    rw [← rpow_add hp,← rpow_add hp, show -(3/20:ℝ) = 4/5+1/40+1/40-1 by norm_num,
      rpow_sub hp, rpow_one]
  rw [← h]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem one_saving (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, |mass b.weight N - oneKernel b N| ≤ (N:ℝ)^(-(1/8:ℝ)) := by
  filter_upwards [eventually_ge_atTop 2,cf_subpower b (show 0 < (1/40:ℝ) by norm_num),
    tau_subpower (show 0 < (1/40:ℝ) by norm_num),
    log_loss_eventually 1 (C:=4) (by norm_num) (show 0 < (1/40:ℝ) by norm_num)] with
      N hN hc ht hl
  have hnp : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hm := (band_card b hN).trans (rpow_le_rpow_of_exponent_le hnp.le hb)
  have ht' := ht N (by omega) le_rfl
  rw [pow_one] at hl
  calc
    _ ≤ _ := one_error b hN hc
    _ ≤ (N:ℝ)^(4/5:ℝ) * ((N:ℝ)^(1/40:ℝ) * (2*(N:ℝ)^(1/40:ℝ))) / volume N := by
      have hv := volume_pos hN
      have htn := tau_nonneg N
      gcongr
    _ = 4 * log N * (N:ℝ)^(-(3/20:ℝ)) := scale_one hp
    _ ≤ (N:ℝ)^(1/40:ℝ) * (N:ℝ)^(-(3/20:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← rpow_add hp]; norm_num

theorem mass_of_kernel {b : Band} (hb : b.size ≤ 4/5) {x : ℝ}
    (hk : Tendsto (oneKernel b) evenInfinity (𝓝 x)) :
    Tendsto (mass b.weight) evenInfinity (𝓝 x) := by
  have hz := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left even_mono
  have he := bounded_zero (u := fun N => mass b.weight N - oneKernel b N)
    hz ((one_saving b hb).filter_mono even_mono)
  simpa using he.add hk

end SpectralChen.Matrix
end
end
