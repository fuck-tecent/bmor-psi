import Mathlib
open MeasureTheory Filter Topology
namespace TF44
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → ℝ → E} {f g : ℝ → E}

omit [CompleteSpace E] in
lemma dSq (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x - g x‖^2 := by
  rw [dist_eq_norm, ←real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy hz
  rw [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,hy,hz]

omit [CompleteSpace E] in
lemma sqSubseq (hi : ∀ i, MemLp (u i) 2 volume) (hf : MemLp f 2 volume)
    (ht : Tendsto (fun i => ∫ x, ‖u i x - f x‖^2) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂volume, Tendsto (fun i => u (j i) x) atTop (𝓝 (f x)) := by
  have h : Tendsto (fun i => (hi i).toLp (u i)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h' := ht.sqrt
    rw [Real.sqrt_zero] at h'
    apply h'.congr'
    filter_upwards with i
    rw [← dSq (hi i) hf, Real.sqrt_sq dist_nonneg]
  obtain ⟨j,hj,hx⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  refine ⟨j,hj,?_⟩
  filter_upwards [hx,hf.coeFn_toLp,ae_all_iff.mpr (fun i => (hi i).coeFn_toLp)] with x hx hy hz
  rw [←hy]
  exact hx.congr' (.of_forall fun i => hz (j i))

lemma sqComplete (hi : ∀ i, MemLp (u i) 2 volume)
    (hc : ∀ e : ℝ, 0 < e → ∃ n, ∀ i j : ℕ, n ≤ i → n ≤ j → (∫ x, ‖u i x - u j x‖^2) < e) :
    ∃ f : ℝ → E, MemLp f 2 volume ∧ Tendsto (fun i => ∫ x, ‖u i x - f x‖^2) atTop (𝓝 0) := by
  have h : CauchySeq (fun i => (hi i).toLp (u i)) := by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨n,hn⟩ := hc (e^2) (sq_pos_of_pos he)
    refine ⟨n, fun i hii j hjj => ?_⟩
    have h' := hn i j hii hjj
    rw [←dSq (hi i) (hi j)] at h'
    exact lt_of_pow_lt_pow_left₀ 2 he.le h'
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨f,Lp.memLp f,?_⟩
  have ht := (tendsto_iff_dist_tendsto_zero.mp hf).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr'
  filter_upwards with i
  have he := dSq (hi i) (Lp.memLp f)
  rw [show (Lp.memLp f).toLp f = f from Lp.ext (Lp.memLp f).coeFn_toLp] at he
  exact he
lemma weightedComplete (hi : ∀ i, MemLp (u i) 2 volume) (hf : MemLp f 2 volume)
    (ht : Tendsto (fun i => ∫ x, ‖u i x - f x‖^2) atTop (𝓝 0)) (w : ℝ → ℝ)
    (hw : ∀ i, MemLp (fun x => w x • u i x) 2 volume)
    (hc : ∀ e : ℝ, 0 < e → ∃ n, ∀ i j : ℕ, n ≤ i → n ≤ j →
      (∫ x, ‖w x • u i x - w x • u j x‖^2) < e) :
    MemLp (fun x => w x • f x) 2 volume ∧
    Tendsto (fun i => ∫ x, ‖w x • u i x - w x • f x‖^2) atTop (𝓝 0) := by
  obtain ⟨g,hg,tg⟩ := sqComplete hw hc
  obtain ⟨j,hj,hx⟩ := sqSubseq hi hf ht
  obtain ⟨k,hk,hy⟩ := sqSubseq (fun i => hw (j i)) hg (tg.comp hj.tendsto_atTop)
  have he : g =ᵐ[volume] fun x => w x • f x := by
    filter_upwards [hx,hy] with x hx hy
    exact tendsto_nhds_unique hy ((hx.comp hk.tendsto_atTop).const_smul (w x))
  refine ⟨hg.ae_eq he,tg.congr' ?_⟩
  filter_upwards with i
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
end TF44
