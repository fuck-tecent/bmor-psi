import Mathlib
import Conjectures.Goldbach.FixedEvenStripMovingZerosLogIntegral

open Set Filter Metric MeasureTheory Topology
noncomputable section
namespace StripFamily

def fn (c : ℕ → ℂ) (ξ z : ℂ) : ℂ :=
  (1-ξ*(2:ℂ)^(-z))*LSeries c z

def dom (w : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else w n / ((n:ℝ)^s)

variable {w : ℕ → ℝ} {s : ℝ}

lemma major (hw : Summable (fun n : ℕ => w (n+1)/((n+1 : ℝ)^s))) :
    Summable (dom w s) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [dom,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one] using hw

lemma term_bound {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ ≤ w i) {z : ℂ} (hz : s ≤ z.re)
    (i : ℕ) : ‖LSeries.term c z i‖ ≤ dom w s i := by
  apply (LSeries.norm_term_le_of_re_le_re c (s := (s:ℂ)) hz i).trans
  rw [LSeries.norm_term_eq,Complex.ofReal_re,dom]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (hc i) (by positivity)

lemma abscissa {c : ℕ → ℂ} (hw : Summable (dom w s))
    (hc : ∀ i, ‖c i‖ ≤ w i) : LSeries.abscissaOfAbsConv c ≤ (s:EReal) := by
  have h : LSeriesSummable c (s:ℂ) :=
    hw.of_norm_bounded (term_bound hc (z := (s:ℂ)) le_rfl)
  exact h.abscissaOfAbsConv_le

lemma diff {c : ℕ → ℂ} (hw : Summable (dom w s))
    (hc : ∀ i, ‖c i‖ ≤ w i) (ξ : ℂ) :
    DifferentiableOn ℂ (fn c ξ) {z : ℂ | s < z.re} := by
  intro z hz
  have h : LSeries.abscissaOfAbsConv c < (z.re:EReal) :=
    (abscissa hw hc).trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  have hx : Differentiable ℂ (fun v : ℂ => (2:ℂ)^(-v)) :=
    differentiable_id.neg.const_cpow (.inl (by norm_num))
  exact ((differentiableAt_const (1:ℂ) |>.sub ((hx z).const_mul ξ)).mul
    (LSeries_hasDerivAt h).differentiableAt).differentiableWithinAt

lemma nonzero {c : ℕ → ℂ} {ξ : ℂ} (hs : 1 < s) (hw : Summable (dom w s))
    (hc : ∀ i, ‖c i‖ ≤ w i) (hξ : ‖ξ‖ ≤ 1)
    {j : ℕ} (hj : 0 < j) (hn : 0 < ‖c j‖) :
    ∃ z ∈ {z : ℂ | s < z.re}, fn c ξ z ≠ 0 := by
  by_contra! h
  have he : (fun x : ℝ => LSeries c x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop s] with x hx
    have hq : ‖(2:ℂ)^(-(x:ℂ))‖ < 1 := by
      have hv := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) (-(x:ℂ))
      rw [Complex.neg_re,Complex.ofReal_re] at hv
      norm_num only [Complex.ofReal_ofNat] at hv
      rw [hv]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hlt : ‖ξ * (2:ℂ)^(-(x:ℂ))‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hξ).trans_lt hq
    have hh : 1 - ξ * (2:ℂ)^(-(x:ℂ)) ≠ 0 := by
      intro eq
      rw [← sub_eq_zero.mp eq,norm_one] at hlt
      exact lt_irrefl _ hlt
    exact (mul_eq_zero.mp (h (x:ℂ) hx)).resolve_left hh
  have hn' := (abscissa hw hc).trans_lt (EReal.coe_lt_top _)
  have hj0 := ((LSeries_eventually_eq_zero_iff'.mp he).resolve_right hn'.ne) j hj.ne'
  exact (norm_pos_iff.mp hn) hj0

set_option maxHeartbeats 600000 in
lemma converge (hw : Summable (dom w s)) {c : ℕ → ℕ → ℂ} {ξ : ℕ → ℂ}
    {d : ℕ → ℂ} {η : ℂ} (hc : ∀ m i, ‖c m i‖ ≤ w i)
    (hd : ∀ i, ‖d i‖ ≤ w i) (hlim : Tendsto c atTop (𝓝 d))
    (he : Tendsto ξ atTop (𝓝 η)) :
    TendstoLocallyUniformlyOn (fun m => fn (c m) (ξ m)) (fn d η)
      atTop {z : ℂ | s < z.re} := by
  have ho : IsOpen {z : ℂ | s < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [ho.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have h1 : Tendsto Prod.fst l atTop := tendsto_fst
  have h2 : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  have hts : Tendsto (fun p : ℕ × ℂ => LSeries (c p.1) p.2) l (𝓝 (LSeries d z)) := by
    refine tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun p : ℕ × ℂ => LSeries.term (c p.1) p.2)
      (g := LSeries.term d z) hw ?_ ?_
    · intro k
      simp only [LSeries.term_def]
      by_cases hk : k = 0
      · simp only [hk,ite_true]; exact tendsto_const_nhds
      simp only [hk,ite_false]
      have h0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk
      exact ((tendsto_pi_nhds.mp hlim k).comp h1).div (h2.const_cpow (.inl h0))
        (Complex.cpow_ne_zero_iff.mpr (.inl h0))
    · filter_upwards [h2.eventually (ho.eventually_mem hz)] with p hp
      exact term_bound (hc p.1) (le_of_lt hp)
  have hpow := h2.neg.const_cpow (.inl (by norm_num : (2:ℂ) ≠ 0))
  have hlate : Tendsto (fun p : ℕ × ℂ => fn (c p.1) (ξ p.1) p.2) l (𝓝 (fn d η z)) :=
    (tendsto_const_nhds.sub ((he.comp h1).mul hpow)).mul hts
  have hfirst : Tendsto (fun p : ℕ × ℂ => fn d η p.2) l (𝓝 (fn d η z)) :=
    (((diff hw hd η).differentiableAt (ho.mem_nhds hz)).continuousAt).tendsto.comp h2
  exact (hfirst.prodMk_nhds hlate).mono_right (nhds_le_uniformity _)

end StripFamily
end
open StripFamily



theorem Conjectures.Goldbach.FixedEvenDirichletFamilyUniformLocalLogBound : (by
  classical
  exact ∀ (σ₀ σ a b δ : ℝ) (j : ℕ) (w : ℕ → ℝ)
    (c : ℕ → ℕ → ℂ) (ξ : ℕ → ℂ),
    1 < σ₀ → σ₀ < σ → a < b → 0 < δ → 0 < j →
    Summable (fun n : ℕ => w (n+1)/((n+1 : ℝ)^σ₀)) →
    (∀ m n, ‖c m n‖ ≤ w n) → (∀ m, δ ≤ ‖c m j‖ ∧ ‖ξ m‖ ≤ 1) →
    let p := fun (m : ℕ) (t : ℝ) =>
      let z : ℂ := (σ : ℂ)+Complex.I*(t : ℂ)
      max 0 (-Real.log ‖(1-ξ m*(2:ℂ)^(-z))*LSeries (c m) z‖)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m,
      MeasureTheory.IntegrableOn (p m) (Set.Icc a b) ∧
      (∫ t in Set.Icc a b, p m t) ≤ C) := by
  intro σ₀ σ a b δ j w c ξ hs hσ hab hδ hj hw hc hx p
  have hw' := major hw
  let U := {z : ℂ | σ₀ < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hline : ∀ t ∈ Icc a b, (σ:ℂ) + Complex.I * t ∈ U := by
    intro t _
    simpa only [U,mem_ofPred_eq,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using hσ
  have hco : IsConnected U := (convex_halfSpace_gt Complex.reLm.isLinear σ₀).isConnected
    ⟨_,hline a (left_mem_Icc.mpr hab.le)⟩
  by_contra! hn
  have bad (k : ℕ) : ∃ m, IntegrableOn (p m) (Icc a b) →
      (k : ℝ) < ∫ t in Icc a b, p m t := hn k (Nat.cast_nonneg _)
  choose v hv using bad
  let X := Set.pi univ (fun i => closedBall (0:ℂ) (w i))
  have compact : IsCompact (X ×ˢ closedBall (0:ℂ) 1) :=
    (isCompact_univ_pi (fun i => isCompact_closedBall (0:ℂ) (w i))).prod (isCompact_closedBall _ _)
  let u := fun k => (c (v k), ξ (v k))
  have hu (k : ℕ) : u k ∈ X ×ˢ closedBall (0:ℂ) 1 := by
    exact ⟨fun i _ => by simpa only [u,mem_closedBall,dist_zero_right] using hc (v k) i,
      by simpa only [u,mem_closedBall,dist_zero_right] using (hx (v k)).2⟩
  obtain ⟨⟨d,η⟩,⟨hd,hη⟩,φ,hφ,hlim⟩ := compact.tendsto_subseq hu
  have hd' (i : ℕ) : ‖d i‖ ≤ w i := by
    simpa only [mem_closedBall,dist_zero_right] using hd i (mem_univ i)
  have hη' : ‖η‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hη
  let e := fun k => v (φ k)
  have hlim1 : Tendsto (fun k => c (e k)) atTop (𝓝 d) := (continuous_fst.tendsto (d,η)).comp hlim
  have hlim2 : Tendsto (fun k => ξ (e k)) atTop (𝓝 η) := (continuous_snd.tendsto (d,η)).comp hlim
  have hj' : 0 < ‖d j‖ :=
    hδ.trans_le (ge_of_tendsto (tendsto_pi_nhds.mp hlim1 j).norm
      (Eventually.of_forall (fun k => (hx (e k)).1)))
  have hconv := converge hw' (fun k => hc (e k)) hd' hlim1 hlim2
  obtain ⟨C,k₀,_,H⟩ := Conjectures.Goldbach.FixedEvenStripMovingZerosLogIntegral
    U σ a b (fn d η) (fun k => fn (c (e k)) (ξ (e k))) ho hco hab hline
    (diff hw' hd' η) (nonzero hs hw' hd' hη' hj hj') (fun k => diff hw' (hc (e k)) _) hconv
  obtain ⟨l,hl⟩ := exists_nat_gt C
  let k := max k₀ l
  have hk := H k (le_max_left _ _)
  have hl' : l ≤ φ k := (le_max_right k₀ l).trans (hφ.id_le k)
  exact (not_lt_of_ge hk.2.2) ((hl.trans_le (by exact_mod_cast hl' : (l:ℝ) ≤ φ k)).trans
    (hv (φ k) hk.2.1))
