import Conjectures.Goldbach.ZwsSpectral.IsometryCutoffGroup
import Conjectures.Goldbach.ZwsSpectral.EndpointPairGroup
import Conjectures.Goldbach.ZwsSpectral.ShapeBoxMarkGroup
import Conjectures.Goldbach.ZwsSpectral.SmallVerifiedGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- Chen.lean
section
noncomputable section
namespace SpectralChen

theorem progressions : Matrix.ProgressionEstimates :=
  Sampling.layers.progressions Boxes.uniform_verified

theorem compact_moments : CompactMoments shapeSections Shape.K :=
  Matrix.compact Mellin.kernelEstimates progressions

theorem matrix_limits : FourLimits singularSeries reflectedWaves rowIntegral columnIntegral :=
  transfer compact_moments

theorem quantitative :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N :=
  quantitative_of_compact compact_moments Endpoint.row_bound.le Endpoint.column_bound.le

theorem positive_count :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < R₁ N + R₂ N := by
  obtain ⟨N₀,h⟩ := quantitative
  refine ⟨N₀,fun N hn he => ?_⟩
  have hs := singularSeries_pos N
  have hp : (0:ℝ) < (R₁ N:ℝ) + R₂ N := lt_of_le_of_lt (by positivity) (h N hn he)
  exact_mod_cast hp

theorem ordinary : EventuallyChen :=
  Endpoint.ordinary compact_moments

theorem ordinary_explicit :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q*r) := by
  obtain ⟨N₀,h⟩ := ordinary
  exact ⟨N₀,fun N hN he => represents_iff.mp (h N hN he)⟩

end SpectralChen
end
end

-- PaperCount.lean
section
noncomputable section
open SpectralChen Finset
open scoped Classical
namespace SpectralChen.PaperCount

def paper (N : ℕ) (A : ℕ → Prop) : ℕ :=
  ((range N).filter (fun p => p.Prime ∧ 2 ≤ N-p ∧ A (N-p))).card

theorem change_index (N : ℕ) (A : ℕ → Prop) (hA : ∀ m, A m → 2 ≤ m) :
    paper N A = ((range N).filter (fun m => A m ∧ (N-m).Prime)).card := by
  refine card_bij (fun p _ => N-p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,hp,_,ha⟩ := mem_filter.mp hp
    have hl := mem_range.mp h
    have hv := hp.pos
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),ha,by rwa [Nat.sub_sub_self hl.le]⟩
  · intro a ha b hb hab
    have h₁ := mem_range.mp (mem_filter.mp ha).1
    have h₂ := mem_range.mp (mem_filter.mp hb).1
    omega
  · intro m hm
    obtain ⟨h,ha,hp⟩ := mem_filter.mp hm
    have h₁ := hA m ha
    have h₂ := mem_range.mp h
    refine ⟨N-m,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,?_⟩,Nat.sub_sub_self h₂.le⟩
    rwa [Nat.sub_sub_self h₂.le,and_iff_right h₁]

theorem first (N : ℕ) : paper N (fun m => m.primeFactorsList.length = 1) = R₁ N := by
  rw [change_index _ _ (fun _ h => (prime_iff_length.mpr h).two_le),R₁]
  congr 1
  ext m
  simp only [mem_filter,prime_iff_length]

theorem semipos (m : ℕ) (h : m.primeFactorsList.length = 2) : 2 ≤ m := by
  obtain ⟨q,r,hq,hr,rfl⟩ := semiprime_iff_length.mpr h
  exact hq.two_le.trans (Nat.le_mul_of_pos_right _ hr.pos)

theorem second (N : ℕ) : paper N (fun m => m.primeFactorsList.length = 2) = R₂ N := by
  rw [change_index _ _ semipos,R₂]
  congr 1
  ext m
  simp only [mem_filter]

def outside (N m : ℕ) :=
  (m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2) ∧
    ¬ (N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)

theorem out (N : ℕ) : paper N (outside N) = ROut N := by
  have hA (m : ℕ) (h : outside N m) : 2 ≤ m :=
    h.1.elim (fun ha => (prime_iff_length.mpr ha).two_le) (semipos m)
  rw [change_index N _ hA,ROut,validRows]
  congr 1
  ext m
  have hP : Partner m ↔ m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
    rw [Partner,semiprime_iff_length,prime_iff_length]
  rw [mem_filter,mem_filter,Finset.mem_sdiff,mem_range,mem_center,hP,outside]
  tauto

theorem paper_statement :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (paper N (outside N) : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) ≤
        (paper N (fun m => m.primeFactorsList.length = 1) : ℝ) +
        paper N (fun m => m.primeFactorsList.length = 2) := by
  obtain ⟨M,h⟩ := quantitative
  refine ⟨M,fun N hN he => ?_⟩
  rw [first,second,out]
  exact (h N hN he).le

end SpectralChen.PaperCount
end
end

-- SharpCount.lean
section
noncomputable section
namespace SpectralChen.Endpoint
open Wave Shape Filter MeasureTheory Set

theorem row_sharp : rowIntegral < 0.12759715 := by
  rw [rowIntegral,row_shape_integral]
  let f := fun w => charge ratio (wave A w) (wave B w)
  have he : rowCost = rows.indicator f := by
    ext w
    by_cases hw : 2 ≤ w.1 <;> simp [rowCost, rows, Set.indicator, hw, f]
  rw [he,integral_indicator rows_measurable]
  have ha := (memLp_two_iff_integrable_sq mem_A.aestronglyMeasurable).mp mem_A
  have hb := (memLp_two_iff_integrable_sq mem_B₀.aestronglyMeasurable).mp mem_B₀
  have hd : Integrable (fun w => (wave B w-wave B₀ w)^2) law :=
    (memLp_two_iff_integrable_sq (mem_B.sub mem_B₀).aestronglyMeasurable).mp (mem_B.sub mem_B₀)
  have hf := charge_integrable (μ := law) ratio_ge measurable_A measurable_B ha
    ((memLp_two_iff_integrable_sq mem_B.aestronglyMeasurable).mp mem_B)
  have h₁ := ha.const_mul (0.000000021:ℝ)
  have h₂ := hb.const_mul (0.000000001:ℝ)
  have h₃ := hd.const_mul (12500000:ℝ)
  have hc := (h₁.add h₂).add h₃
  have hu := integral_mono (hf.integrableOn (s:=rows))
    (cost₀_integrable.integrableOn.add hc.integrableOn) (fun w =>
      charge_upper (wave A w) (wave B₀ w) (wave B w))
  rw [integral_add' cost₀_integrable.integrableOn hc.integrableOn,split_row] at hu
  have ht := setIntegral_le_integral (s:=rows) hc (Eventually.of_forall fun w => by
    simp only [Pi.add_apply]
    positivity)
  rw [integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂,integral_const_mul,
    integral_const_mul,integral_const_mul,norm_A,norm_B₀,row_difference] at ht
  apply hu.trans_lt
  norm_num [gap,a] at ht ⊢
  linarith only [ht,third_sharp,high_sharp]

end SpectralChen.Endpoint

namespace SpectralChen
open Filter

def certifiedPrice (N : ℕ) :=
  (3/20)*(reflectedWaves N).crossPrime N (H N) - 0.12759715 - (3/10)*0.06925269

theorem price_limit : Tendsto certifiedPrice evenInfinity (nhds 0.001627043) := by
  have h := ((matrix_limits.cross.const_mul (3/20:ℝ)).sub_const
    0.12759715).sub_const ((3/10)*0.06925269)
  rw [show (3/20:ℝ)*1-0.12759715-(3/10)*0.06925269 = 0.001627043 by norm_num] at h
  exact h

theorem signed_price : ∀ᶠ N in evenInfinity,
    0.001627 < certifiedPrice N - (reflectedWaves N).defectMoment N (H N) ∧
    certifiedPrice N - (reflectedWaves N).defectMoment N (H N) ≤ (reflectedWaves N).net N (H N) := by
  have h := price_limit.sub matrix_limits.defect
  rw [sub_zero] at h
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (0.001627:ℝ) < 0.001627043)),
    matrix_limits.short.eventually (Iio_mem_nhds Endpoint.row_sharp),
    matrix_limits.long.eventually (Iio_mem_nhds Endpoint.column_sharp)] with N hN hr hc
  refine ⟨hN,?_⟩
  change (reflectedWaves N).shortMoment N (H N) < 0.12759715 at hr
  change (reflectedWaves N).longMoment N (H N) < 0.06925269 at hc
  unfold certifiedPrice WaveData.net
  linarith only [hr,hc]

theorem sharp_count :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (74 * Real.log N ^ 2) <
        (R₁ N : ℝ) + R₂ N := by
  apply eventually_even_iff.mp
  filter_upwards [signed_price,waves_eventually,eventually_even_ge 5] with N hp hw hn
  have hh := H_pos (show 1 < N by omega)
  have hm := lt_of_lt_of_le hp.1 (hp.2.trans (hw.net_le hn hh))
  have hr : 0 ≤ (RCenter N : ℝ)/H N := by positivity
  have hc : (1:ℝ)/37 < RCenter N / H N := by
    linarith only [hm,mul_le_mul_of_nonneg_right hw.b_le hr]
  have he : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  have hd : singularSeries N * N / (74 * Real.log N ^ 2) = H N / 37 := by
    unfold H scale
    rw [div_div]; ring
  rw [he,hd]
  exact add_lt_add_right (by linarith only [(lt_div_iff₀ hh).mp hc]) _

theorem PaperCount.sharp_statement :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (PaperCount.paper N (PaperCount.outside N) : ℝ) + singularSeries N * N / (74 * Real.log N ^ 2) <
        (PaperCount.paper N (fun m => m.primeFactorsList.length = 1) : ℝ) +
        PaperCount.paper N (fun m => m.primeFactorsList.length = 2) := by
  obtain ⟨M,h⟩ := sharp_count
  refine ⟨M,fun N hN he => ?_⟩
  rw [PaperCount.first,PaperCount.second,PaperCount.out]
  exact h N hN he

end SpectralChen
end
end
