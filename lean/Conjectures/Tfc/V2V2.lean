import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory

private lemma memLp_max_min {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} {p : ENNReal} (hu : MemLp u p μ) (hv : MemLp v p μ) :
    MemLp (fun x => max (u x) (v x)) p μ ∧ MemLp (fun x => min (u x) (v x)) p μ := by
  have hsum : MemLp (fun x => ‖u x‖ + ‖v x‖) p μ := hu.norm.add hv.norm
  constructor
  · refine hsum.mono' (hu.aestronglyMeasurable.sup hv.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (u x) (v x) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (u x)]
    · rw [max_eq_left h]; linarith [abs_nonneg (v x)]
  · refine hsum.mono' (hu.aestronglyMeasurable.inf hv.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (v x)]
    · rw [min_eq_right h]; linarith [abs_nonneg (u x)]

private lemma integrable_pow_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f (k : ENNReal) μ) :
    Integrable (fun x => f x ^ k) μ := by
  have hnorm : Integrable (fun x => ‖f x‖ ^ k) μ := hf.integrable_norm_pow hk
  refine hnorm.mono' (hf.aestronglyMeasurable.pow k) ?_
  filter_upwards with x
  rw [norm_pow]

theorem Conjectures.Tfc.V2V2 : (by
    classical
    exact
      let X := EuclideanSpace ℝ (Fin 3)
      let m := fun (k : ℕ) (u : X → ℝ) => ∫ x, u x ^ k
      ∀ u v : X → ℝ, MeasureTheory.MemLp u 2 MeasureTheory.volume → MeasureTheory.MemLp v 2 MeasureTheory.volume →
        MeasureTheory.MemLp u 4 MeasureTheory.volume → MeasureTheory.MemLp v 4 MeasureTheory.volume →
        (∀ᵐ x, 0 < u x ∧ 0 < v x) → ¬(u =ᵐ[MeasureTheory.volume] v) →
        m 2 u = m 2 v → m 4 u = m 4 v →
        let hi := fun x => max (u x) (v x)
        let lo := fun x => min (u x) (v x)
        (MeasureTheory.MemLp hi 2 MeasureTheory.volume ∧ MeasureTheory.MemLp lo 2 MeasureTheory.volume ∧ MeasureTheory.MemLp hi 4 MeasureTheory.volume ∧ MeasureTheory.MemLp lo 4 MeasureTheory.volume) ∧
        ∀ k : ℕ, k = 2 ∨ k = 4 →
          let d := (∫ x, |u x ^ k - v x ^ k|) / 2
          0 < d ∧ d < m k u ∧ m k hi = m k u + d ∧ m k lo = m k u - d) := by
  classical
  intro X m u v hu2 hv2 hu4 hv4 hpos hne hm2 hm4 hi lo
  have h2 := memLp_max_min hu2 hv2
  have h4 := memLp_max_min hu4 hv4
  refine ⟨⟨h2.1, h2.2, h4.1, h4.2⟩, fun k hk => ?_⟩
  dsimp only
  have hk_pos : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hui : Integrable (fun x => u x ^ k) volume := by
    rcases hk with rfl | rfl
    · exact integrable_pow_of_memLp (by norm_num) (by simpa using hu2)
    · exact integrable_pow_of_memLp (by norm_num) (by simpa using hu4)
  have hvi : Integrable (fun x => v x ^ k) volume := by
    rcases hk with rfl | rfl
    · exact integrable_pow_of_memLp (by norm_num) (by simpa using hv2)
    · exact integrable_pow_of_memLp (by norm_num) (by simpa using hv4)
  have habsi : Integrable (fun x => |u x ^ k - v x ^ k|) volume := (hui.sub hvi).abs
  have hm_eq : m k u = m k v := by rcases hk with rfl | rfl <;> assumption
  have hhi_ae : (fun x => hi x ^ k) =ᵐ[volume]
      (fun x => (u x ^ k + v x ^ k + |u x ^ k - v x ^ k|) / 2) := by
    filter_upwards [hpos] with x ⟨hux, hvx⟩
    dsimp only [hi]
    rcases le_total (u x) (v x) with h | h
    · have hpow : u x ^ k ≤ v x ^ k := pow_le_pow_left₀ hux.le h k
      rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr hpow)]; ring
    · have hpow : v x ^ k ≤ u x ^ k := pow_le_pow_left₀ hvx.le h k
      rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr hpow)]; ring
  have hlo_ae : (fun x => lo x ^ k) =ᵐ[volume]
      (fun x => (u x ^ k + v x ^ k - |u x ^ k - v x ^ k|) / 2) := by
    filter_upwards [hpos] with x ⟨hux, hvx⟩
    dsimp only [lo]
    rcases le_total (u x) (v x) with h | h
    · have hpow : u x ^ k ≤ v x ^ k := pow_le_pow_left₀ hux.le h k
      rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr hpow)]; ring
    · have hpow : v x ^ k ≤ u x ^ k := pow_le_pow_left₀ hvx.le h k
      rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr hpow)]; ring
  have huv : Integrable (fun x => u x ^ k + v x ^ k) volume := hui.add hvi
  have hm_hi : m k hi = m k u + (∫ x, |u x ^ k - v x ^ k|) / 2 := by
    dsimp only [m] at hm_eq ⊢
    rw [integral_congr_ae hhi_ae, integral_div, integral_add huv habsi,
      integral_add hui hvi, ← hm_eq]
    ring
  have hm_lo : m k lo = m k u - (∫ x, |u x ^ k - v x ^ k|) / 2 := by
    dsimp only [m] at hm_eq ⊢
    rw [integral_congr_ae hlo_ae, integral_div, integral_sub huv habsi,
      integral_add hui hvi, ← hm_eq]
    ring
  have hd_pos : 0 < (∫ x, |u x ^ k - v x ^ k|) / 2 := by
    have hnn : 0 ≤ᵐ[volume] (fun x => |u x ^ k - v x ^ k|) :=
      Filter.Eventually.of_forall fun x => abs_nonneg _
    have hge : 0 ≤ ∫ x, |u x ^ k - v x ^ k| := integral_nonneg_of_ae hnn
    have hne0 : (∫ x, |u x ^ k - v x ^ k|) ≠ 0 := by
      intro h0
      have hae0 : (fun x => |u x ^ k - v x ^ k|) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn habsi).mp h0
      apply hne
      filter_upwards [hpos, hae0] with x ⟨hux, hvx⟩ hx0
      have hsub : u x ^ k = v x ^ k := sub_eq_zero.mp (abs_eq_zero.mp hx0)
      exact (pow_left_inj₀ hux.le hvx.le hk_ne).mp hsub
    have hlt : 0 < ∫ x, |u x ^ k - v x ^ k| := lt_of_le_of_ne hge (Ne.symm hne0)
    linarith
  have hlo_pos : 0 < m k lo := by
    have hloi : Integrable (fun x => lo x ^ k) volume := by
      rcases hk with rfl | rfl
      · exact integrable_pow_of_memLp (by norm_num) (by simpa using h2.2)
      · exact integrable_pow_of_memLp (by norm_num) (by simpa using h4.2)
    have hnn : 0 ≤ᵐ[volume] (fun x => lo x ^ k) := by
      filter_upwards [hpos] with x ⟨hux, hvx⟩
      exact pow_nonneg (le_min hux.le hvx.le) k
    have hge : 0 ≤ m k lo := integral_nonneg_of_ae hnn
    have hne0 : m k lo ≠ 0 := by
      intro h0
      have hae0 : (fun x => lo x ^ k) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn hloi).mp h0
      have hfalse : ∀ᵐ (x : X), False := by
        filter_upwards [hpos, hae0] with x ⟨hux, hvx⟩ hx0
        have hgt : 0 < lo x ^ k := pow_pos (lt_min hux hvx) k
        exact hgt.ne' hx0
      rw [ae_iff] at hfalse
      simp at hfalse
    exact lt_of_le_of_ne hge (Ne.symm hne0)
  refine ⟨hd_pos, by linarith, hm_hi, hm_lo⟩
