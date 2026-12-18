import Conjectures.Erdos.P389.Part030


                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.pairCost (x y q : ℂ) : ℝ :=
  ‖conj x * y - q‖ + (1 - ‖q‖)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.costPoint {x y u v : ℂ} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (q : ℂ) :
    pairCost x y q ≤ ‖x-u‖ + ‖y-v‖ + 2 * ‖q - conj u * v‖ := by
  have h1 := mulDist (a:=conj x) (c:=conj u) (b:=y) (by rwa [Complex.norm_conj]) hv.le
  rw [← map_sub,Complex.norm_conj] at h1
  have h2 := norm_sub_norm_le (conj u * v) q
  rw [norm_mul,Complex.norm_conj,hu,hv,one_mul,norm_sub_rev] at h2
  have h3 := dist_triangle (conj x * y) (conj u * v) q
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (conj u * v)] at h3
  unfold pairCost
  linarith

variable {B : Type} [Fintype B] [Nonempty B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.costMean {v H : B → ℂ} (hH : ∀ h, ‖H h‖ ≤ 1)
    (hv : ∀ h, ‖v h‖ = 1) (Q : B → B → ℂ) :
    (𝔼 h, 𝔼 g, pairCost (H h) (H g) (Q h g)) ≤
      2 * (𝔼 h, ‖H h - v h‖) + 2 * distMean Q (rankOne v) := by
  refine (expect_le_expect fun h _ => expect_le_expect fun g _ =>
    costPoint (hH h) (y:=H g) (hv h) (hv g) (Q h g)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const,
    distMean,rankOne,two_mul,le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.meanToSq (u : B → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (𝔼 b, ‖u b‖ ^2) ≤ ε^2) : (𝔼 b, ‖u b‖) ≤ ε := by
  refine le_of_sq_le_sq (le_trans ?_ h) hε
  simpa only [one_mul,one_pow,Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun b => ‖u b‖)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.distMeanToSq (Q R : B → B → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (𝔼 b, 𝔼 g, ‖Q b g - R b g‖ ^2) ≤ ε^2) : distMean Q R ≤ ε := by
  have he := meanToSq (fun p : B × B => Q p.1 p.2 - R p.1 p.2) hε
  rw [← univ_product_univ,expect_product,expect_product] at he
  exact he h


variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.closeBridge {M N : Matrix ι ι ℂ} {v : ι → ℂ} {δ : ℝ}
    (hM : ∑ i, ∑ j, ‖M i j - N i j‖ ^2 ≤ δ^2) (hN : Close N v δ) :
    Close M v (5 * δ) := by
  have he := lengthSq_tri (fun p : ι × ι => M p.1 p.2)
    (fun p : ι × ι => N p.1 p.2) (fun p : ι × ι => v p.1 * conj (v p.2))
  simp only [lengthSq,Pi.sub_apply,Fintype.sum_prod_type] at he
  unfold Close at hN ⊢
  nlinarith [sq_nonneg δ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Accurate (M : Matrix ι ι ℂ) (δ : ℝ) :=
  ∃ v, 1 - δ ≤ lengthSq v ∧ lengthSq v ≤ 1 ∧ Close M v δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.physical (P : Packet ι B) {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1)
    {R : B → B → ℂ} {M : Matrix ι ι ℂ} {H : (ι → ℂ) → B → ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/5)
    (hr : P.Resolves R (ε^2)) (hm : ∑ i, P.mass i ≤ 1 + ε^2)
    (hR : (𝔼 h, 𝔼 g, ‖R h g - rankOne v h g‖ ^2) ≤ (ε^2)^2)
    (hM : ∑ i, ∑ j, ‖M i j - P.matrix R i j‖ ^2 ≤ (ε^2)^2)
    (hH : ∀ x, lengthSq x = 1 → (𝔼 h, ‖H x h - P.scalar R x h‖) ≤ ε) :
    Accurate M (5 * ε^2) ∧ ∃ x, Peak M x ∧ (𝔼 h, ‖H x h - v h‖) ≤ 9 * ε := by
  have he1 : 0 ≤ 5 * ε^2 := by positivity
  have he2 : 5 * ε^2 < 1 / 3 := by nlinarith
  have hp : Close M (P.proj v) (5 * ε^2) :=
    closeBridge hM ((P.matrixDist R v).trans hR)
  have hl : 1 - 5 * ε^2 ≤ lengthSq (P.proj v) := by
    refine le_trans ?_ (P.projLower hr hm (sq_nonneg _) hv)
    linarith [distMeanToSq R (rankOne v) (sq_nonneg _) hR]
  have hu : lengthSq (P.proj v) ≤ 1 := by
    simpa only [hv,one_pow,Fintype.expect_const,lengthSq] using P.proj_bound v
  refine ⟨⟨P.proj v,hl,hu,hp⟩,?_⟩
  obtain ⟨y,hy⟩ := existsPeak M
  obtain ⟨x,hx,hx'⟩ := hy.approx he1 he2 hl hu hp
  refine ⟨x,hx,?_⟩
  have h1 : (𝔼 h, ‖P.scalar R x h - v h‖^2) ≤ (8 * ε)^2 := by
    refine (P.scalarError hv R hx.1).trans ?_
    have h2 : ε^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_of_le_one_right (sq_nonneg ε) h2]
  have h2 := meanToSq (fun h => P.scalar R x h - v h) (by positivity) h1
  have ht (h : B) : ‖H x h - v h‖ ≤ ‖H x h - P.scalar R x h‖ + ‖P.scalar R x h - v h‖ := by
    simpa only [dist_eq_norm] using dist_triangle (H x h) (P.scalar R x h) (v h)
  refine (expect_le_expect fun h _ => ht h).trans ?_
  rw [expect_add_distrib]
  linarith [hH x hx.1]
end
end

                  
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι B : Type} [Fintype ι] [Fintype B] (P : Packet ι B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.sampleVec (m : ι → ℝ) (c : ι → ℂ) (i : ι) :=
  (Real.sqrt (m i) : ℂ) * c i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.sampleMatrix (m : ι → ℝ) (c : ι → ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => (Real.sqrt (m j * m i) : ℂ) * c j i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.sampleBound {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) : lengthSq (sampleVec m c) ≤ ∑ i, m i := by
  refine sum_le_sum fun i _ => ?_
  rw [sampleVec,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (hm _)]
  exact mul_le_of_le_one_right (hm _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.sampleCoord {δ : ℝ} (hd : 0 ≤ δ)
    {R : B → ℂ} {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (hr : ∀ h i, P.ψ i h ≠ 0 → ‖R h - c i‖ ≤ δ) (i : ι) :
    ‖sampleVec P.mass c i - P.proj R i‖^2 ≤
      2 * (P.mass i * δ^2 + (P.mass i - 𝔼 h, P.ψ i h)) := by
  let μ := 𝔼 h, P.ψ i h
  have hn : 0 ≤ μ := expect_nonneg fun _ _ => P.pos _ _
  have ht : μ ≤ P.mass i := P.dom _
  have hb : ‖P.mean R i - (μ : ℂ) * c i‖ ≤ P.mass i * δ := by
    have hu := P.mean_diff R (fun _ => c i) i
    have he : P.mean (fun _ => c i) i = (μ : ℂ) * c i := by
      rw [mean,← expect_mul,← Complex.ofReal_expect]
    rw [he] at hu
    refine hu.trans ?_
    calc
      _ ≤ 𝔼 h, P.ψ i h * δ := by
        refine expect_le_expect fun h _ => ?_
        by_cases hh : P.ψ i h = 0
        · rw [hh,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (hr _ _ hh) (P.pos _ _)
      _ ≤ _ := by rw [← expect_mul]; exact mul_le_mul_of_nonneg_right ht hd
  have hh : ‖(P.mass i : ℂ) * c i - (μ : ℂ) * c i‖ ≤ P.mass i - μ := by
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ht) (hc _)
  have he : sampleVec P.mass c i - P.proj R i =
      ((P.mass i : ℂ) * c i - P.mean R i) / (Real.sqrt (P.mass i) : ℂ) := by
    rw [sub_div,proj,sampleVec]
    congr 1
    rw [eq_div_iff (by exact_mod_cast (Real.sqrt_pos.mpr (P.massPos i)).ne')]
    rw [mul_right_comm,← Complex.ofReal_mul,Real.mul_self_sqrt (P.massPos i).le]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (P.massPos i).le,div_le_iff₀ (P.massPos i)]
  have he' := dist_triangle ((P.mass i : ℂ) * c i) ((μ : ℂ) * c i) (P.mean R i)
  simp only [dist_eq_norm] at he'
  rw [norm_sub_rev (P.mean R i)] at hb
  have hl := pow_le_pow_left₀ (norm_nonneg _) (he'.trans (add_le_add hh hb)) 2
  change _ ≤ 2 * (_ + (P.mass i - μ)) * _
  nlinarith [sq_nonneg ((P.mass i - μ) - P.mass i * δ), mul_nonneg hn (sub_nonneg.mpr ht)]


variable [Nonempty B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.sampleDist {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∑ i, P.mass i ≤ 1 + 3*δ) {R : B → ℂ} {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) (hr : ∀ h i, P.ψ i h ≠ 0 → ‖R h - c i‖ ≤ δ) :
    lengthSq (sampleVec P.mass c - P.proj R) ≤ 14 * δ := by
  refine (sum_le_sum fun i _ => P.sampleCoord hd hc hr i).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_sub_distrib,← expect_sum_comm]
  simp only [P.total,Fintype.expect_const]
  nlinarith [mul_le_mul_of_nonneg_right (show ∑ i, P.mass i ≤ 4 by linarith) (sq_nonneg δ)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.samplePair {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∑ i, P.mass i ≤ 1 + δ) {R : B → B → ℂ} {c : ι → ι → ℂ}
    (hc : ∀ i j, ‖c i j‖ ≤ 1)
    (hr : ∀ h g i j, P.ψ i h ≠ 0 → P.ψ j g ≠ 0 → ‖R h g - c i j‖ ≤ δ) :
    ∑ i, ∑ j, ‖sampleMatrix P.mass c i j - P.matrix R i j‖^2 ≤ 14 * δ := by
  have hm' : ∑ i, P.pair.mass i ≤ 1 + 3*δ := by
    simp only [pair,Fintype.sum_prod_type,← mul_sum,← sum_mul]
    have hn : 0 ≤ ∑ i, P.mass i := sum_nonneg fun i _ => (P.massPos i).le
    nlinarith [pow_le_pow_left₀ hn hm 2]
  have hr' : ∀ h i, P.pair.ψ i h ≠ 0 → ‖uncurry R h - uncurry c i‖ ≤ δ := by
    intro h i hi
    have hh := mul_ne_zero_iff.mp (show P.ψ i.1 h.1 * P.ψ i.2 h.2 ≠ 0 from hi)
    exact hr _ _ _ _ hh.1 hh.2
  have he := P.pair.sampleDist hd hd' hm' (fun i => hc _ _) hr'
  rw [sum_comm]
  rw [lengthSq,Fintype.sum_prod_type] at he
  exact he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.sampleScalar (m : ι → ℝ) (δ : ℝ) (x c : ι → ℂ) :=
  amp (sampleVec m c) x / ((1 + δ : ℝ) : ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.sampleScalarBound {m : ι → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hm : ∑ i, m i ≤ 1 + δ) (hp : ∀ i, 0 ≤ m i)
    {x c : ι → ℂ} (hx : lengthSq x = 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖sampleScalar m δ x c‖ ≤ 1 := by
  have he := amp_bound (sampleVec m c) x
  rw [hx,mul_one] at he
  rw [sampleScalar,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
    div_le_iff₀ (by linarith), one_mul]
  nlinarith [sampleBound hp hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.sampleScalarDist {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∑ i, P.mass i ≤ 1 + δ) {R : B → B → ℂ} {c : B → ι → ℂ}
    (hc : ∀ h i, ‖c h i‖ ≤ 1) (hr : ∀ h g i, P.ψ i g ≠ 0 → ‖R h g - c h i‖ ≤ δ)
    {x : ι → ℂ} (hx : lengthSq x = 1) (h : B) :
    ‖sampleScalar P.mass δ x (c h) - P.scalar R x h‖^2 ≤ 30 * δ := by
  let a := amp (sampleVec P.mass (c h)) x
  let b := sampleScalar P.mass δ x (c h)
  have he : a = b * ((1+δ:ℝ):ℂ) := by
    exact (div_mul_cancel₀ _ (show ((1+δ:ℝ):ℂ) ≠ 0 from
      Complex.ofReal_ne_zero.mpr (by linarith))).symm
  have hb : ‖b‖ ≤ 1 := sampleScalarBound hd hm (fun i => (P.massPos i).le) hx (hc h)
  have h1 : ‖b - a‖ ≤ δ := by
    rw [norm_sub_rev,he,Complex.ofReal_add, Complex.ofReal_one, mul_add,mul_one,
      (add_sub_cancel_left), norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact mul_le_of_le_one_left hd hb
  have h2 : ‖a - P.scalar R x h‖^2 ≤ 14 * δ := by
    unfold a scalar
    rw [← amp_first]
    refine (amp_bound _ _).trans ?_
    rw [hx,mul_one]
    exact P.sampleDist hd hd' (by linarith) (hc h) (hr h)
  have ht := dist_triangle b a (P.scalar R x h)
  simp only [dist_eq_norm] at ht
  change ‖b - _‖ ^2 ≤ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sq_nonneg (‖b-a‖ - ‖a - P.scalar R x h‖)]
end
end

                     
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.Sampling (W ι : Type) [TopologicalSpace W] [Fintype ι]
    (R : C(W × W, ℂ)) (δ : ℝ) where
  center : ι → W
  ψ : ι → C(W, ℝ)
  pos : ∀ i w, 0 ≤ ψ i w
  total : ∀ w, ∑ i, ψ i w = 1
  pair : ∀ w u i j, ψ i w ≠ 0 → ψ j u ≠ 0 → ‖R (w,u) - R (center i, center j)‖ ≤ δ
  single : ∀ w u j, ψ j u ≠ 0 → ‖R (w,u) - R (w,center j)‖ ≤ δ

variable {W : Type} [TopologicalSpace W]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.existsSampling [CompactSpace W] [Nonempty W]
    [TopologicalSpace.MetrizableSpace W] (R : C(W × W, ℂ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι), Nonempty (Sampling W ι R δ) := by
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous R.continuous) δ hd
  obtain ⟨s,_,hs,hc⟩ := finite_cover_balls_of_compact (isCompact_univ (X:=W)) hη
  let : Fintype s := hs.fintype
  have he (w : W) : ∃ i : s, dist w (i:W) < η := by
    obtain ⟨i,hi,hh⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ w))
    exact ⟨⟨i,hi⟩,hh⟩
  let p (i : s) (w : W) := max (η - dist w (i:W)) 0
  have hp (i : s) (w : W) : 0 ≤ p i w := le_max_right _ _
  have ht (w : W) : 0 < ∑ i, p i w := by
    obtain ⟨i,hi⟩ := he w
    exact (lt_of_lt_of_le (sub_pos.mpr hi) (le_max_left _ _)).trans_le
      (single_le_sum (f:=fun i => p i w) (fun j _ => hp j w) (mem_univ i))
  have hψ (i : s) : Continuous (fun w => p i w / ∑ j, p j w) := by
    have hpcont (j : s) : Continuous (fun w : W => p j w) :=
      (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
    have hden : Continuous (fun w : W => ∑ j, p j w) :=
      continuous_finsetSum _ (fun j _ => hpcont j)
    exact (hpcont i).div hden (fun w => (ht w).ne')
  have hu (w : W) (i : s) (hi : p i w / ∑ j, p j w ≠ 0) : dist w (i:W) < η := by
    by_contra! hh
    exact hi (by simp [p,max_eq_right (sub_nonpos.mpr hh)])
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨i,_⟩ := he w
  refine ⟨s, inferInstance, ⟨i⟩, ⟨⟨Subtype.val, fun j => ⟨_,hψ j⟩,
    fun j x => div_nonneg (hp j x) (ht x).le, ?_, ?_, ?_⟩⟩⟩
  · intro x
    change ∑ j, p j x / (∑ l, p l x) = 1
    rw [← sum_div, div_self (ht x).ne']
  · intro x y j l hj hl
    rw [← dist_eq_norm]
    exact (h (show dist (x,y) (j.val,l.val) < η from max_lt (hu x j hj) (hu y l hl))).le
  · intro x y j hj
    rw [← dist_eq_norm]
    exact (h (show dist (x,y) (x,j.val) < η by rw [dist_prod_same_left]; exact hu y j hj)).le


variable {ι : Type} [Fintype ι] {R : C(W × W, ℂ)} {δ : ℝ} (P : Sampling W ι R δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Sampling.operator (m : ι → ℝ) :=
  sampleMatrix m (fun i j => R (P.center i,P.center j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Sampling.eval (m : ι → ℝ) (x : ι → ℂ) (w : W) :=
  sampleScalar m δ x (fun i => R (w,P.center i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Sampling.eval_bound (hR : ∀ w, ‖R w‖ ≤ 1) (hd : 0 ≤ δ)
    {m : ι → ℝ} (hm : ∑ i, m i ≤ 1 + δ) (hp : ∀ i, 0 ≤ m i)
    {x : ι → ℂ} (hx : lengthSq x = 1) (w : W) : ‖P.eval m x w‖ ≤ 1 :=
  sampleScalarBound hd hm hp hx (fun _ => hR _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Sampling.eval_smul (m : ι → ℝ) (x : ι → ℂ) (w : W) (c : ℂ) :
    P.eval m (c • x) w = c * P.eval m x w := by
  rw [eval,eval,sampleScalar,sampleScalar,amp_smul,mul_div_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Sampling.op_cont : Continuous P.operator := by
  refine continuous_matrix fun i j => ?_
  unfold operator sampleMatrix
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Sampling.eval_cont : Continuous
    (fun p : (ι → ℝ) × (ι → ℂ) × W => P.eval p.1 p.2.1 p.2.2) := by
  unfold eval sampleScalar amp sampleVec
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Sampling.packet {B : Type} [Fintype B] (w : B → W) (m : ι → ℝ)
    (hp : ∀ i, 0 < m i) (hd : ∀ i, (𝔼 b, P.ψ i (w b)) ≤ m i) : Packet ι B where
  ψ i b := P.ψ i (w b)
  pos i b := P.pos i (w b)
  total b := P.total (w b)
  mass := m
  massPos := hp
  dom := hd


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Sampling.physical {B : Type} [Fintype B] [Nonempty B] [Nonempty ι]
    (hR : ∀ w, ‖R w‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1 / 5)
    (hd : 0 ≤ δ) (hd' : 30 * δ ≤ (ε^2)^2) {m : ι → ℝ} (hm : ∑ i, m i ≤ 1 + δ)
    (hp : ∀ i, 0 < m i) (w : B → W) (hw : ∀ i, (𝔼 b, P.ψ i (w b)) ≤ m i)
    {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1)
    (hr : (𝔼 h, 𝔼 g, ‖R (w h,w g) - rankOne v h g‖ ^2) ≤ (ε^2)^2) :
    Accurate (P.operator m) (5 * ε^2) ∧ ∃ x, Peak (P.operator m) x ∧
      (𝔼 h, ‖P.eval m x (w h) - v h‖) ≤ 9 * ε := by
  let L := P.packet w m hp hw
  let C := fun h g => R (w h,w g)
  let c := fun i j => R (P.center i,P.center j)
  have he2 : ε^2 ≤ 1 := by nlinarith
  have he4 : (ε^2)^2 ≤ ε^2 := by nlinarith [sq_nonneg ε]
  have hd2 : δ ≤ ε^2 := by linarith
  have hd1 := hd2.trans he2
  have hpair : ∀ h g i j, L.ψ i h ≠ 0 → L.ψ j g ≠ 0 → ‖C h g - c i j‖ ≤ δ :=
    fun h g i j => P.pair (w h) (w g) i j
  refine L.physical (R:=C) (H:=fun x h => P.eval m x (w h)) hv hε he ?_ ?_ hr ?_ ?_
  · exact ⟨c,fun h g i j hi hj => (hpair _ _ _ _ hi hj).trans hd2⟩
  · exact hm.trans (by linarith)
  · exact (L.samplePair hd hd1 hm (fun _ _ => hR _) hpair).trans (by linarith)
  · intro x hx
    refine expect_le univ_nonempty fun h _ => le_of_sq_le_sq ?_ hε
    exact (L.sampleScalarDist (R:=C) (c:=fun a i => R (w a,P.center i)) hd hd1 hm
      (fun _ _ => hR _) (fun _ _ _ => P.single _ _ _) hx h).trans (hd'.trans he4)
end
end

            
section
open Finset
noncomputable section



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.V (k : ℕ) := Finset (Fin k)
open E396Mid
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mid.Grid (k : ℕ) (B : Type) := V k → V k → B

variable {k : ℕ} {B : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.outer (w : Grid k B) (S : V k) := w S ∅

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.rotate (σ : Equiv.Perm (Fin k)) (x : V k → B) : V k → B :=
  fun S => x (S.map σ.toEmbedding)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.permGrid (σ : Equiv.Perm (Fin k)) (w : Grid k B) : Grid k B :=
  fun S => rotate σ (rotate σ w S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Glue (i : Fin k) (x y z : V k → B) : Prop :=
  ∀ S, i ∉ S → x S = z S ∧ x (insert i S) = y S ∧ y (insert i S) = z (insert i S)

                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Coherent (w : Grid k B) : Prop :=
  ∀ i S T, i ∉ S → i ∈ T → w S T = w (insert i S) T

variable [TopologicalSpace B]

                                                                          
                                                                         
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mid.Kernel (cubes : Set (V k → B)) where
  good : Set (Grid k B)
  cube : ∀ w ∈ good, outer w ∈ cubes
  part : ∀ w ∈ good, ∀ S, w S ∈ cubes
  coherent : ∀ w ∈ good, Coherent w
  closed : IsClosed good
  perm_cube : ∀ c ∈ cubes, ∀ σ, rotate σ c ∈ cubes
  perm_good : ∀ w ∈ good, ∀ σ, permGrid σ w ∈ good
  avg : (V k → B) → C(Grid k B, ℝ) →ₗ[ℝ] ℝ
  unit : ∀ c ∈ cubes, ∀ r, avg c (ContinuousMap.const _ r) = r
  mono : ∀ c ∈ cubes, ∀ f g : C(Grid k B, ℝ),
    (∀ w ∈ good, outer w = c → f w ≤ g w) → avg c f ≤ avg c g
  cont : ∀ f, ContinuousOn (fun c => avg c f) cubes
  perm : ∀ c ∈ cubes, ∀ σ, ∀ f g : C(Grid k B, ℝ),
    (∀ w, f w = g (permGrid σ w)) → avg c f = avg (rotate σ c) g
  glue : ∀ i c d e, c ∈ cubes → d ∈ cubes → e ∈ cubes → Glue i c d e →
    ∀ (f g h : C(Grid k B, ℝ)) (r : ℝ),
    (∀ u ∈ good, ∀ v ∈ good, ∀ w ∈ good, outer u = c → outer v = d →
      outer w = e → Glue i u v w → h w - f u - g v = r) →
    avg e h - avg c f - avg d g = r
  refine : ∀ w ∈ good, ∀ (f : C(Grid k B, ℝ)) (g : V k → C(Grid k B, ℝ)) (r : ℝ),
    (∀ Y : V k → Grid k B, Coherent Y → r ≤ f (outer Y) + ∑ S, g S (Y S)) →
    r ≤ avg (outer w) f + ∑ S, avg (w S) (g S)
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X A : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.symm (F : X → (Finset (Fin k) → B) → ℂ) (x : X) (w : Finset (Fin k) → B) :=
  𝔼 σ : Equiv.Perm (Fin k), F x (E396Mid.rotate σ w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_rotate (F : X → (Finset (Fin k) → B) → ℂ) (x : X)
    (w : Finset (Fin k) → B) (σ : Equiv.Perm (Fin k)) :
    E396Anchor.symm F x (E396Mid.rotate σ w) = E396Anchor.symm F x w := by
  refine Fintype.expect_equiv (Equiv.mulLeft σ) _ _ ?_
  intro τ
  congr 1
  funext S
  simp only [E396Mid.rotate,Finset.map_map,Equiv.coe_mulLeft]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_bound {F : X → (Finset (Fin k) → B) → ℂ}
    (hF : ∀ x w, ‖F x w‖ ≤ 1) (x : X) (w : Finset (Fin k) → B) :
    ‖E396Anchor.symm F x w‖ ≤ 1 :=
  (cs_norm_expect _).trans (expect_le univ_nonempty fun _ _ => hF _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_equiv {F : X → (Finset (Fin k) → B) → ℂ} {x y : X} {c : ℂ}
    (h : ∀ w, F y w = c * F x w) (w : Finset (Fin k) → B) :
    E396Anchor.symm F y w = c * E396Anchor.symm F x w := by
  simp only [E396Anchor.symm,h,mul_expect]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_cont [TopologicalSpace B] [TopologicalSpace X]
    {F : X → (Finset (Fin k) → B) → ℂ} (h : Continuous (uncurry F)) :
    Continuous (uncurry (E396Anchor.symm F)) := by
  unfold uncurry E396Anchor.symm
  simp only [Fintype.expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun σ _ => ?_) _
  have hr : Continuous (E396Mid.rotate (B:=B) σ) := continuous_pi fun S => continuous_apply _
  exact h.comp (continuous_fst.prodMk (hr.comp continuous_snd))

variable [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.record (b : A → B) (z : A) (h : Fin k → A) (S : Finset (Fin k)) :=
  b (corner z h S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rotate_record (b : A → B) (z : A) (h : Fin k → A)
    (σ : Equiv.Perm (Fin k)) :
    E396Mid.rotate σ (record b z h) = record b z (h ∘ σ) := by
  funext S
  simp only [E396Mid.rotate,record,corner,sum_map,Equiv.coe_toEmbedding,comp_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_vec (f : A → ℂ) (z : A) (h : Fin k → A)
    (σ : Equiv.Perm (Fin k)) : liftVec f z (h ∘ σ) = liftVec f z h := by
  unfold liftVec
  congr 2
  refine Fintype.prod_equiv σ.finsetCongr _ _ fun S => ?_
  simp only [corner,Equiv.finsetCongr_apply,card_map,sum_map,Equiv.coe_toEmbedding,comp_apply]

variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.symm_dist (F : X → (Finset (Fin k) → B) → ℂ) (x : X) (b : A → B)
    (f : A → ℂ) (z : A) :
    (𝔼 h, ‖E396Anchor.symm F x (record b z h) - liftVec f z h‖) ≤
      𝔼 h, ‖F x (record b z h) - liftVec f z h‖ := by
  have he (h : Fin k → A) : E396Anchor.symm F x (record b z h) - liftVec f z h =
      𝔼 σ : Equiv.Perm (Fin k), (F x (record b z (h ∘ σ)) - liftVec f z (h ∘ σ)) := by
    simp only [E396Anchor.symm,rotate_record,symm_vec,expect_sub_distrib,Fintype.expect_const]
  simp only [he]
  refine (expect_le_expect fun h _ => cs_norm_expect _).trans ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun σ _ => le_of_eq ?_
  exact Fintype.expect_equiv (Equiv.arrowCongr σ.symm (Equiv.refl A)) _ _ (fun h => rfl)
end
end

                 
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B A : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.pickL (i : Fin k) (S : Finset (Fin k)) :=
  if i ∈ S then insert i (S.filter fun j => j.val < i.val)
  else S.filter fun j => j.val < i.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.pickR (i : Fin k) (S : Finset (Fin k)) :=
  if i ∈ S then S.filter fun j => i.val < j.val
  else insert i (S.filter fun j => i.val < j.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.pick_mem (i : Fin k) (S : Finset (Fin k)) :
    i ∈ pickL i S ∨ i ∈ pickR i S := by
  by_cases hi : i ∈ S <;> simp [hi,pickL,pickR]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.pick_disjoint (i : Fin k) (S : Finset (Fin k)) :
    Disjoint (pickL i S) (pickR i S) := by
  rw [disjoint_left]
  intro j hj hj'
  by_cases hi : i ∈ S <;> simp [hi,pickL,pickR] at hj hj' <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.slice (i : Fin k) (w : E396Mid.Grid k B) (S : Finset (Fin k)) :=
  w (pickL i S) (pickR i S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.mixed (D : (Finset (Fin k) → B) → ℂ) (w : E396Mid.Grid k B) :=
  ∏ i, D (slice i w)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mixed_bound {D : (Finset (Fin k) → B) → ℂ} (hD : ∀ w, ‖D w‖ ≤ 1)
    (w : E396Mid.Grid k B) : ‖mixed D w‖ ≤ 1 :=
  prodBound _ _ (fun _ => hD _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mixed_cont [TopologicalSpace B] {D : (Finset (Fin k) → B) → ℂ}
    (hD : Continuous D) : Continuous (mixed D) := by
  refine continuous_finsetProd _ fun i _ => hD.comp (show Continuous (slice (B:=B) i) from ?_)
  unfold slice
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mixed_cancel (D : (Finset (Fin k) → B) → ℂ)
    (Y : Finset (Fin k) → E396Mid.Grid k B)
    (hY : ∀ i S U V, i ∉ S → Disjoint U V → (i ∈ U ∨ i ∈ V) →
      Y S U V = Y (insert i S) U V) :
    alt (fun S => mixed D (Y S)) = (‖alt (fun S => mixed D (Y S))‖ : ℂ) := by
  refine gridCancellation (fun i S => D (slice i (Y S))) ?_
  intro i S hi
  exact congrArg D (funext fun T => hY _ _ _ _ hi (pick_disjoint i T) (pick_mem i T))


variable [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.doubleRecord (b : A → B) (z : A) (h g : Fin k → A)
    (U V : Finset (Fin k)) := b (corner (corner z h U) g V)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.step_sum (h g : Fin k → A) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S) :
    ∑ j ∈ S, step i h g j =
      (∑ j ∈ S with j.val < i.val, h j) + ∑ j ∈ S with i.val < j.val, g j := by
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [step, update_of_ne hn,mix]
  have hn' := mt Fin.ext hn
  by_cases hh : j.val < i.val
  · simp [hh,not_lt.mpr hh.le]
  · simp [hh,show i.val < j.val by omega]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.step_corner (z : A) (h g : Fin k → A) (i : Fin k)
    (S : Finset (Fin k)) :
    corner (z+g i) (step i h g) S =
      corner (corner z h (pickL i S)) g (pickR i S) := by
  by_cases hi : i ∈ S
  · let T := S.erase i
    have hn : i ∉ T := notMem_erase i S
    rw [show S = insert i T from (insert_erase hi).symm]
    have hm : i ∉ T.filter (fun j => j.val < i.val) := by simp
    simp only [corner,pickL,pickR,mem_insert_self,ite_true,filter_insert,lt_self_iff_false,
      ite_false,sum_insert hn,sum_insert hm,step_sum h g i T hn]
    rw [show step i h g i = h i - g i by simp [step]]
    abel
  · have hm : i ∉ S.filter (fun j => i.val < j.val) := by simp
    simp only [corner,pickL,pickR,hi,ite_false,sum_insert hm,step_sum h g i S hi]
    abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mixed_record (D : (Finset (Fin k) → B) → ℂ) (b : A → B)
    (z : A) (h g : Fin k → A) :
    mixed D (doubleRecord b z h g) = outer (fun x t => D (record b x t)) z h g := by
  refine prod_congr rfl fun i _ => congrArg D (funext fun S => ?_)
  rw [slice,doubleRecord,record,step_corner]
end
end

               
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.midRecord {k : ℕ} {B A : Type} [AddCommGroup A] (b : A → B) (z : A)
    (h t : Fin k → A) : E396Mid.Grid k B :=
  fun S => record b (corner z h S) (branch h t S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.Transfer {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {cubes : Set (E396Mid.V k → B)} (w : E396Window) (b : ∀ X, ZMod (P X) → B)
    (K : E396Mid.Kernel cubes) : Prop where
  single : ∀ L : C(E396Mid.Grid k B, ℝ), ∀ a : ℝ, (∀ c ∈ cubes, K.avg c L ≤ a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in w.base, (𝔼 z, 𝔼 h, 𝔼 t, L (midRecord (b X) z h t)) ≤ a + ε
  double : ∀ L : C(E396Mid.Grid k B × E396Mid.Grid k B, ℝ), ∀ a : ℝ,
    (∀ᶠ X in w.base, ∀ z h, (𝔼 t, 𝔼 t', L (midRecord (b X) z h t,
      midRecord (b X) z h t')) ≤ a) →
    ∀ c ∈ cubes, ∀ T : C(E396Mid.Grid k B, ℝ),
    (∀ u, T u = K.avg c (L.curry u)) → K.avg c T ≤ a
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Decoupling (k : ℕ) (w : E396Window) (b : ∀ X, ZMod (P X) → B) : Prop :=
  ∀ D : C(V k → B, ℂ), (∀ y, ‖D y‖ ≤ 1) →
    ∃ R : C((V k → B) × (V k → B), ℂ), (∀ y, ‖R y‖ ≤ 1) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base, ∀ z,
      let Q := outer (fun x h => D (record (b X) x h)) z
      let S := fun h g => R (record (b X) z h, record (b X) z g)
      ‖rect Q Q - rect S Q‖ ≤ δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.RootLaw (k : ℕ) (w : E396Window) (b : ∀ X, ZMod (P X) → B) : Prop where
  dense : ∀ s : Set B, IsClosed s → (∀ᶠ X in w.base, ∀ z, b X z ∈ s) → ∀ u, u ∈ s
  real : ∃ L : C(V k → B, ℝ) →L[ℝ] C(B, ℝ), L 1 = 1 ∧
    (∀ ψ : C(V k → B, ℝ), (∀ y, 0 ≤ ψ y) → ∀ u, 0 ≤ L ψ u) ∧
    ∀ ψ : C(V k → B, ℝ), ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base, ∀ z,
      |(𝔼 h, ψ (record (b X) z h)) - L ψ (b X z)| ≤ δ
  cplx : ∃ L : C(V k → B, ℂ) →L[ℂ] C(B, ℂ), (∀ ψ, ‖L ψ‖ ≤ ‖ψ‖) ∧
    ∀ ψ : C(V k → B, ℂ), ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base, ∀ z,
      ‖(𝔼 h, ψ (record (b X) z h)) - L ψ (b X z)‖ ≤ δ
  decouple : Decoupling k w b

variable {ι : Type} [Fintype ι] {δ : ℝ}
    {R : C((V k → B) × (V k → B), ℂ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.RootLaw.mass [Nonempty ι] (H : RootLaw k w b)
    (S : Sampling (V k → B) ι R δ) (hd : 0 < δ) :
    ∃ m : C(B, ι → ℝ), (∀ u i, 0 < m u i) ∧ (∀ u, ∑ i, m u i ≤ 1 + δ) ∧
    ∀ᶠ X in w.base, ∀ z i, (𝔼 h, S.ψ i (record (b X) z h)) ≤ m (b X z) i := by
  obtain ⟨L,hL,hP,hE⟩ := H.real
  let e := δ / (Fintype.card ι : ℝ)
  have he : 0 < e := by unfold e; positivity
  let m : C(B, ι → ℝ) := ⟨fun u i => L (S.ψ i) u + e,
    continuous_pi fun i => (L (S.ψ i)).continuous.add continuous_const⟩
  refine ⟨m,fun u i => add_pos_of_nonneg_of_pos (hP (S.ψ i) (S.pos i) u) he,?_,?_⟩
  · have hs : ∑ i, S.ψ i = 1 := by
      ext y
      simp only [ContinuousMap.sum_apply,ContinuousMap.one_apply,S.total]
    have hm : ∑ i, L (S.ψ i) = 1 := by rw [← map_sum,hs,hL]
    intro u
    change ∑ i, (L (S.ψ i) u + e) ≤ 1 + δ
    rw [sum_add_distrib,← ContinuousMap.sum_apply,hm,ContinuousMap.one_apply,
      sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (congrArg (1 + ·) (mul_div_cancel₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)))
  · filter_upwards [eventually_all.mpr (fun i => hE (S.ψ i) e he)] with X hX z i
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hX i z))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.accurate_closed [T2Space B] (M : C(B, Matrix ι ι ℂ)) (ε : ℝ) :
    IsClosed {u | Accurate (M u) ε} := by
  let s := {p : B × (ι → ℂ) | 1 - ε ≤ lengthSq p.2 ∧ lengthSq p.2 ≤ 1 ∧ Close (M p.1) p.2 ε}
  have hs : IsClosed s := by
    have h : Continuous (fun p : B × (ι → ℂ) =>
        ∑ i, ∑ j, ‖M p.1 i j - p.2 i * conj (p.2 j)‖ ^2) := by fun_prop
    exact (isClosed_le continuous_const (lenCont.comp continuous_snd)).inter
      ((isClosed_le (lenCont.comp continuous_snd) continuous_const).inter
        (isClosed_le h continuous_const))
  have hc : IsCompact s := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ι → ℂ) 1)).of_isClosed_subset hs ?_
    intro ⟨u,v⟩ hp
    refine ⟨Set.mem_univ _,?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h : ‖v i‖ ^2 ≤ 1 :=
      (single_le_sum (f:=fun i => ‖v i‖ ^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hp.2.1
    nlinarith
  have h : {u | Accurate (M u) ε} = Prod.fst '' s := by
    ext x
    simp [s,Accurate]
  rw [h]
  exact (hc.image continuous_fst).isClosed
end
end

                 
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.meanToSq₂ {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (f : U → V → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : (𝔼 b, 𝔼 g, ‖f b g‖ ^2) ≤ ε^2) : (𝔼 b, 𝔼 g, ‖f b g‖) ≤ ε := by
  have he := meanToSq (fun p : U × V => f p.1 p.2) hε
  rw [← univ_product_univ,expect_product,expect_product] at he
  exact he h

variable {Y : Type} [TopologicalSpace Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.Profile (π : Y → B) (act : AddCircle (1:ℝ) → Y → Y)
    (A : C(Y × (V k → B), ℂ)) : Prop where
  bundle : E396CircleBundle π act
  bound : ∀ y c, ‖A (y,c)‖ ≤ 1
  equiv : ∀ t y c, A (act t y,c) = e396_character t * A (y,c)
  symm : ∀ σ y c, A (y,E396Mid.rotate σ c) = A (y,c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.Matches {U : Type} [AddCommGroup U] [Fintype U] (b : U → B)
    (φ : U → ℂ) (e : U → Y) (π : Y → B) (A : C(Y × (V k → B),ℂ)) (ε : ℝ) : Prop where
  proj : ∀ z, π (e z) = b z
  matchVec : ∀ z, (𝔼 h, ‖A (e z, record b z h) - liftVec φ z h‖) ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.RootLaw.round [Nonempty B] [TopologicalSpace.MetrizableSpace B]
    (H : RootLaw k w b) {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1/5) (hd : 0 < δ)
    (hs : 30 * δ ≤ (ε^2)^2) (hs' : 2 * (δ + 7 * (k * δ)) ≤ (ε^2)^2)
    {φ : ∀ X, ZMod (P X) → ℂ} (hφ : ∀ X z, ‖φ X z‖ = 1)
    (D : C(V k → B, ℂ)) (hD : ∀ c, ‖D c‖ ≤ 1)
    (hc : ∀ᶠ X in w.base, (𝔼 z, 𝔼 h, ‖cube k (φ X) z h - D (record (b X) z h)‖^2) ≤ δ^2) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (π : Y → B)
      (act : AddCircle (1:ℝ) → Y → Y) (A : C(Y × (V k → B), ℂ)),
      Profile π act A ∧ ∀ᶠ X in w.base, ∃ e, Matches (b X) (φ X) e π A (9 * ε) := by
  classical
  obtain ⟨R,hR,hr⟩ := H.decouple D hD
  obtain ⟨ι,fi,ni,⟨S⟩⟩ := existsSampling R hd
  obtain ⟨m,hp,hm,hw⟩ := H.mass S hd
  let M : C(B, Matrix ι ι ℂ) := ⟨_, S.op_cont.comp m.continuous⟩
  let : CompactSpace (PeakSpace M) := instCompactPeak M
  have hX : ∀ᶠ X in w.base, ∀ z,
      Accurate (M (b X z)) (5 * ε^2) ∧ ∃ x, Peak (M (b X z)) x ∧
        (𝔼 h, ‖S.eval (m (b X z)) x (record (b X) z h) - liftVec (φ X) z h‖) ≤ 9 * ε := by
    filter_upwards [hr δ hd,hc,hw] with X hr hc hw z
    refine S.physical hR hε.le he hd.le hs (hm _) (hp _) _ (hw z) (absVec (hφ X) z) ?_
    have he' : (𝔼 x, 𝔼 h, ‖D (record (b X) x h) - cube k (φ X) x h‖) ≤ δ := by
      exact meanToSq₂ _ hd.le (by simpa only [norm_sub_rev (cube k (φ X) _ _)] using hc)
    refine (uniformDecouple (hφ X) (D:=fun x h => D (record (b X) x h)) (fun _ _ => hD _)
      (R:=fun h g => R (record (b X) z h, record (b X) z g)) (fun _ _ => hR _) z).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (hr z)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (by positivity)) (by norm_num)))
        (by norm_num)) hs'
  have ha := H.dense _ (accurate_closed M (5 * ε^2)) (hX.mono fun _ h z => (h z).1)
  have hbundle : E396CircleBundle (peakBase M) (peakAct M) := by
    refine peakBundle M (ε:=5 * ε^2) (by positivity) (by nlinarith) ?_
    intro u
    obtain ⟨v,hv,_,hv'⟩ := ha u
    exact ⟨v,hv,hv'⟩
  let L : PeakSpace M → (V k → B) → ℂ := fun y c => S.eval (m (peakBase M y)) (peakVec M y) c
  have hL : Continuous (uncurry L) := by
    have h : Continuous (fun p : PeakSpace M × (V k → B) =>
          (m (peakBase M p.1),peakVec M p.1,p.2)) :=
      (m.continuous.comp ((peakCont M).comp continuous_fst)).prodMk
        (((vecCont M).comp continuous_fst).prodMk continuous_snd)
    have hcomp := S.eval_cont.comp h
    simp only [Function.comp_def] at hcomp
    change Continuous (fun p : PeakSpace M × (V k → B) =>
          S.eval (m (peakBase M p.1)) (peakVec M p.1) p.2)
    exact hcomp
  let A : C(PeakSpace M × (V k → B), ℂ) := ⟨_, symm_cont hL⟩
  refine ⟨PeakSpace M, inferInstance, inferInstance, inferInstance, peakBase M, peakAct M, A,
    ⟨hbundle,?_,?_,?_⟩,?_⟩
  · intro y c
    exact symm_bound (F:=L) (fun u w => S.eval_bound hR hd.le (hm _) (fun i => (hp _ i).le)
      (x:=peakVec M u) u.property.1 w) y c
  · intro t y c
    exact symm_equiv (F:=L) (x:=y) (y:=peakAct M t y)
      (fun r => S.eval_smul _ _ _ (e396_character t)) c
  · intro σ y c
    exact symm_rotate L y c σ
  · filter_upwards [hX] with X hx
    choose v hv he' using fun z => (hx z).2
    let e : ZMod (P X) → PeakSpace M := fun z => ⟨(b X z, v z),hv z⟩
    exact ⟨e,fun _ => rfl,fun z => (symm_dist L (e z) (b X) (φ X) z).trans (he' z)⟩
end
end

               
section
open Finset E396Anchor E396Rank
open scoped ComplexConjugate BigOperators
noncomputable section
open E396Mid

variable {k : ℕ} {A : Type} [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.delta (x : V k → A) := ∑ S, (-1:ℤ)^S.card • x S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.delta_add (x y : V k → A) :
    delta (fun S => x S + y S) = delta x + delta y := by
  simp only [delta,smul_add,sum_add_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.delta_glue (i : Fin k) (x y z : V k → A) (h : Glue i x y z) :
    delta z = delta x + delta y := by
  rw [← delta_add, ← sub_eq_zero]
  let g (S : V k) := (-1:ℤ)^S.card • z S - (-1:ℤ)^S.card • (x S + y S)
  unfold delta
  rw [← sum_sub_distrib]
  change ∑ S, g S = 0
  rw [← sum_filter_add_sum_filter_not univ (fun S : V k => i ∉ S)]
  simp only [not_not,← eq_neg_iff_add_eq_zero,← sum_neg_distrib]
  refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i)
    (fun S _ => by simp) (fun S _ => by simp) ?_ ?_ ?_
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro S hS
    have hi := (mem_filter.mp hS).2
    obtain ⟨h1,h2,h3⟩ := h S hi
    simp only [g,card_insert_of_notMem hi,pow_succ,mul_neg_one,neg_smul,h1,h2,h3,smul_add]
    abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.delta_axis (x : V k → A) (i : Fin k)
    (hx : ∀ S, i ∉ S → x S = x (insert i S)) : delta x = 0 := by
  have hh : delta x = delta x + delta x :=
    delta_glue i x x x (fun S h => ⟨rfl,(hx _ h).symm,rfl⟩)
  simpa using (add_left_cancel ((add_zero (delta x)).trans hh)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.delta_grid (w : Grid k A) (hw : Coherent w) :
    delta (fun S => delta (w S)) = delta (outer w) := by
  unfold delta
  simp only [Finset.smul_sum]
  rw [sum_comm,sum_eq_single (∅ : V k)]
  · simp [outer]
  · intro T _ ht
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    exact delta_axis (fun S => (-1:ℤ)^T.card • w S T) i
      (fun S h => congrArg _ (hw i S T h hi))
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.delta_perm (x : V k → A) (σ : Equiv.Perm (Fin k)) :
    delta (rotate σ x) = delta x := by
  refine sum_bij' (fun S _ => S.map σ.toEmbedding) (fun S _ => S.map σ.symm.toEmbedding)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro S _
    ext i
    simp
  · intro S _
    ext i
    simp
  · intro S _
    rw [card_map]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.alt_perm (x : V k → ℂ) (σ : Equiv.Perm (Fin k)) :
    alt (rotate σ x) = alt x := by
  refine prod_bij' (fun S _ => S.map σ.toEmbedding) (fun S _ => S.map σ.symm.toEmbedding)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro S _
    ext i
    simp
  · intro S _
    ext i
    simp
  · intro S _
    rw [card_map]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.norm_char (u : UnitAddCircle) : ‖e396_character u‖ = 1 :=
  Circle.norm_coe _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.char_sign (u : UnitAddCircle) (n : ℕ) :
    e396_character ((-1:ℤ)^n • u) = E396Rank.sign n (e396_character u) := by
  induction n with
  | zero => simp [E396Rank.sign]
  | succ n ih =>
    rw [pow_succ,mul_neg_one,neg_smul,addSign,← ih]
    apply mul_right_cancel₀ (e396_character_ne ((-1:ℤ)^n • u))
    rw [← e396_character_add,neg_add_cancel,e396_character_zero,unitCancel (norm_char _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.char_delta (x : V k → UnitAddCircle) :
    e396_character (delta x) = alt (e396_character ∘ x) := by
  unfold delta alt
  generalize (univ : Finset (V k)) = s
  induction s using Finset.induction_on with
  | empty => simp [e396_character_zero]
  | insert a s h ih =>
    rw [sum_insert h,prod_insert h,e396_character_add,ih,char_sign]
    rfl
end
end

                
section
open E396Mid E396Anchor E396Rank Finset Function
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} (K : Kernel cubes)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.reF {T : Type} [TopologicalSpace T] (f : C(T,ℂ)) : C(T,ℝ) :=
  ⟨fun x => (f x).re,Complex.continuous_re.comp f.continuous⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.imF {T : Type} [TopologicalSpace T] (f : C(T,ℂ)) : C(T,ℝ) :=
  ⟨fun x => (f x).im,Complex.continuous_im.comp f.continuous⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.cavg (c : V k → B) (f : C(Grid k B,ℂ)) : ℂ :=
  ⟨K.avg c (reF f),K.avg c (imF f)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_re (c : V k → B) (f : C(Grid k B,ℂ)) :
    (K.cavg c f).re = K.avg c (reF f) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_im (c : V k → B) (f : C(Grid k B,ℂ)) :
    (K.cavg c f).im = K.avg c (imF f) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.cont_alt {T : Type} [TopologicalSpace T] {f : T → V k → ℂ}
    (h : ∀ S, Continuous (fun x => f x S)) : Continuous (fun x => alt (f x)) := by
  refine continuous_finsetProd _ fun S _ => ?_
  unfold E396Rank.sign
  by_cases hh : Even S.card
  · simpa only [hh,↓reduceIte] using h S
  · simp only [hh,↓reduceIte]; exact (h S).star

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.prodFn (A : C(X × (V k → B),ℂ)) (x : V k → X) : C(Grid k B,ℂ) :=
  ⟨fun w => alt (fun S => A (x S,w S)),
    cont_alt (T:=Grid k B) (k:=k) (f:=fun w S => A (x S,w S))
      (fun S => A.continuous.comp (continuous_const.prodMk (continuous_apply S)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.prodFn_apply (A : C(X × (V k → B),ℂ)) (x : V k → X) (w : Grid k B) :
    prodFn A x w = alt (fun S => A (x S,w S)) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.prodAvg (A : C(X × (V k → B),ℂ)) (π : X → B) (x : V k → X) : ℂ :=
  K.cavg (π ∘ x) (prodFn A x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_mul (c : V k → B) (f : C(Grid k B,ℂ)) (z : ℂ) :
    K.cavg c (z • f) = z * K.cavg c f := by
  have hre : reF (z • f) = z.re • reF f - z.im • imF f := by
    ext x; exact Complex.mul_re _ _
  have him : imF (z • f) = z.re • imF f + z.im • reF f := by
    ext x; exact Complex.mul_im _ _
  apply Complex.ext <;> simp only [cavg_re,cavg_im,Complex.mul_re,Complex.mul_im,hre,him,map_add,
    map_sub,map_smul,smul_eq_mul]
end
end

               
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} (K : Kernel cubes) {c : V k → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.congr (hc : c ∈ cubes) {f g : C(Grid k B,ℝ)}
    (h : ∀ w ∈ K.good, outer w = c → f w = g w) : K.avg c f = K.avg c g :=
  le_antisymm (K.mono c hc _ _ (fun w hw he => (h w hw he).le))
    (K.mono c hc _ _ (fun w hw he => (h w hw he).ge))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_congr (hc : c ∈ cubes) {f g : C(Grid k B,ℂ)}
    (h : ∀ w ∈ K.good, outer w = c → f w = g w) : K.cavg c f = K.cavg c g := by
  apply Complex.ext
  · exact K.congr hc (fun w hw he => congrArg Complex.re (h w hw he))
  · exact K.congr hc (fun w hw he => congrArg Complex.im (h w hw he))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.le_avg (hc : c ∈ cubes) {r : ℝ} {f : C(Grid k B,ℝ)}
    (h : ∀ w ∈ K.good, outer w = c → r ≤ f w) : r ≤ K.avg c f :=
  (K.unit c hc r).ge.trans (K.mono c hc _ _ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.avg_le (hc : c ∈ cubes) {r : ℝ} {f : C(Grid k B,ℝ)}
    (h : ∀ w ∈ K.good, outer w = c → f w ≤ r) : K.avg c f ≤ r :=
  (K.mono c hc f (ContinuousMap.const _ r) h).trans (K.unit c hc r).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.avg_bound (hc : c ∈ cubes) {r : ℝ} {f : C(Grid k B,ℝ)}
    (h : ∀ w ∈ K.good, outer w = c → |f w| ≤ r) : |K.avg c f| ≤ r :=
  abs_le.mpr ⟨K.le_avg hc (fun w hw he => (abs_le.mp (h w hw he)).1),
    K.avg_le hc (fun w hw he => (abs_le.mp (h w hw he)).2)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_bound (hc : c ∈ cubes) {r : ℝ} {f : C(Grid k B,ℂ)}
    (h : ∀ w ∈ K.good, outer w = c → ‖f w‖ ≤ r) : ‖K.cavg c f‖ ≤ r := by
  let z := K.cavg c f
  let a := conj (e396_character (e396_argument z))
  have ha : ‖a‖ = 1 := by rw [show a = _ from rfl,Complex.norm_conj,norm_char]
  have he : a * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [hz]
    unfold a
    rw [e396_character_argument hz,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp
  have hh : K.avg c (reF (a • f)) ≤ r := K.avg_le hc (fun w hw hc =>
    (Complex.re_le_norm _).trans (by
      rw [ContinuousMap.smul_apply,smul_eq_mul,norm_mul,ha,one_mul]; exact h w hw hc))
  rw [← K.cavg_re,K.cavg_mul,he,Complex.ofReal_re] at hh
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_perm (hc : c ∈ cubes) (σ : Equiv.Perm (Fin k))
    {f g : C(Grid k B,ℂ)} (h : ∀ w, f w = g (permGrid σ w)) :
    K.cavg c f = K.cavg (rotate σ c) g := by
  apply Complex.ext
  · exact K.perm c hc _ _ _ (fun w => congrArg Complex.re (h w))
  · exact K.perm c hc _ _ _ (fun w => congrArg Complex.im (h w))


variable [CompactSpace B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.avg_cont {C : X → V k → B} (hC : Continuous C)
    (F : C(X × Grid k B,ℝ)) :
    ContinuousOn (fun x => K.avg (C x) (F.curry x)) {x | C x ∈ cubes} := by
  intro x hx
  let s := {x | C x ∈ cubes}
  have hh : Tendsto (fun y => K.avg (C y) (F.curry x)) (𝓝[s] x) (𝓝 (K.avg (C x) (F.curry x))) :=
    (K.cont _).comp hC.continuousOn (fun _ h => h) _ hx
  have hb : Tendsto (fun y => ‖F.curry y - F.curry x‖) (𝓝[s] x) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((F.curry.continuous.tendsto x).sub (tendsto_const_nhds (x:=F.curry x))).norm.mono_left
        (nhdsWithin_le_nhds (s:=s))
  change Tendsto _ (𝓝[s] x) _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun y => ‖F.curry y - F.curry x‖ + ‖K.avg (C y) (F.curry x) - K.avg (C x) (F.curry x)‖)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine (norm_sub_le_norm_sub_add_norm_sub _ (K.avg (C y) (F.curry x)) _).trans
      (add_le_add_left ?_ _)
    rw [← map_sub,Real.norm_eq_abs]
    exact K.avg_bound hy (fun w _ _ => (F.curry y - F.curry x).norm_coe_le_norm w)
  · simpa only [sub_self,norm_zero,add_zero] using hb.add (hh.sub (tendsto_const_nhds (x:=K.avg (C x) (F.curry x)))).norm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_cont {C : X → V k → B} (hC : Continuous C)
    (F : C(X × Grid k B,ℂ)) :
    ContinuousOn (fun x => K.cavg (C x) (F.curry x)) {x | C x ∈ cubes} := by
  have hr := K.avg_cont hC (reF F)
  have hi := K.avg_cont hC (imF F)
  change ContinuousOn (fun x => Complex.mk (K.avg (C x) ((reF F).curry x))
    (K.avg (C x) ((imF F).curry x))) _
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.comp_continuousOn hr).add
    ((Complex.continuous_ofReal.comp_continuousOn hi).mul (continuousOn_const (c:=Complex.I)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.prodAvg_cont {π : X → B} (hπ : Continuous π)
    (A : C(X × (V k → B),ℂ)) :
    ContinuousOn (K.prodAvg A π) {x | π ∘ x ∈ cubes} := by
  let T : C((V k → X) × Grid k B,ℂ) := ⟨fun y => prodFn A y.1 y.2,
    cont_alt (T:=(V k → X) × Grid k B) (k:=k) (f:=fun y S => A (y.1 S,y.2 S))
      (fun S => A.continuous.comp (((continuous_apply S).comp continuous_fst).prodMk
        ((continuous_apply S).comp continuous_snd)))⟩
  exact K.cavg_cont (C:=fun x => π ∘ x) (continuous_pi (fun i => hπ.comp
    (continuous_apply i))) T



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cont_avg (hc : c ∈ cubes) : Continuous (K.avg c) := by
  refine ((K.avg c).mkContinuous 1 (fun f => ?_)).continuous
  rw [Real.norm_eq_abs,one_mul]
  exact K.avg_bound hc (fun w _ _ => f.norm_coe_le_norm w)
end
end

                   
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Grid Kernel prodFn reF imF)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

variable {Y : Type} [TopologicalSpace Y] {π : Y → B} {act : AddCircle (1:ℝ) → Y → Y}
    {A : C(Y × (V k → B), ℂ)} {cubes : Set (V k → B)} {K : Kernel cubes}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Profile.prodBound (hA : Profile π act A) (x : V k → Y) (u : Grid k B) :
    ‖prodFn A x u‖ ≤ 1 :=
  alt_bound (fun S => hA.bound (x S) (u S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Profile.prodAvgBound (hA : Profile π act A) (K : Kernel cubes)
    {x : V k → Y} (hx : π ∘ x ∈ cubes) : ‖K.prodAvg A π x‖ ≤ 1 :=
  K.cavg_bound hx (fun u _ _ => hA.prodBound x u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Profile.prodChange (hA : Profile π act A) {x y : V k → Y}
    (hxy : π ∘ x = π ∘ y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u, prodFn A y u = c * prodFn A x u := by
  choose t ht using fun S => (hA.bundle.fibre (x S) (y S)).mp (congrFun hxy S)
  refine ⟨alt (e396_character ∘ t), ?_, ?_⟩
  · simp only [alt,norm_prod,absSign,comp_apply,Circle.norm_coe,e396_character,prod_const_one]
  · intro u
    simp only [E396Mid.prodFn_apply,← ht,hA.equiv,alt_mul]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.prodFn_cont {T : Type} [TopologicalSpace T] (A : C(Y × (V k → B), ℂ))
    {x : T → V k → Y} {u : T → Grid k B} (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun t => prodFn A (x t) (u t)) :=
  E396Mid.cont_alt (T:=T) (k:=k) (f:=fun t S => A (x t S,u t S))
    (fun S => A.continuous.comp (((continuous_apply S).comp hx).prodMk ((continuous_apply S).comp hu)))

variable {U : Type} [AddCommGroup U]

omit [TopologicalSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outer_mid (b : U → B) (z : U) (h t : Fin k → U) :
    E396Mid.outer (midRecord b z h t) = record b z h := by
  funext S
  simp [E396Mid.outer,midRecord,record,corner]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_vec {φ : U → ℂ} (hφ : ∀ z, ‖φ z‖ = 1) (z : U) (h t : Fin k → U) :
    alt (fun S => liftVec φ (corner z h S) (branch h t S)) = 1 := by
  simp only [liftVec,alt_mul,alt_conj]
  change cube k φ z h * conj (ternary (cube k φ) z h t) = 1
  rw [ternaryCube hφ, mul_comm, Complex.conj_mul', absCube hφ]
  simp

variable [Fintype U] {q : U → B} {φ : U → ℂ} {e : U → Y} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Matches.outer (he : Matches q φ e π A ε) (z : U) (h : Fin k → U) :
    π ∘ (e ∘ corner z h) = record q z h := by
  ext S
  exact he.proj _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Matches.prod_error (he : Matches q φ e π A ε) (hA : Profile π act A)
    (hφ : ∀ z, ‖φ z‖ = 1) (z : U) (h : Fin k → U) :
    (𝔼 t, ‖prodFn A (e ∘ corner z h) (midRecord q z h t) - 1‖) ≤ 2^k * ε := by
  let L := fun S t => ‖A (e (corner z h S), record q (corner z h S) t) -
    liftVec φ (corner z h S) t‖
  calc
    _ ≤ 𝔼 t, ∑ S, L S (branch h t S) := by
      refine expect_le_expect fun t _ => ?_
      rw [← alt_vec hφ z h t]
      exact alt_dist (x:=fun S => A (e (corner z h S),midRecord q z h t S))
        (fun S => hA.bound _ _) (fun S => (absVec hφ _ _).le)
    _ = ∑ S, 𝔼 t, L S t := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun S _ => branchLaw h S (L S)
    _ ≤ ∑ _S : V k, ε := sum_le_sum fun _ _ => he.matchVec _
    _ = _ := by simp [V,Fintype.card_finset,nsmul_eq_mul]
end
end

                   
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Grid Kernel prodFn reF imF)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

variable {Y : Type} [TopologicalSpace Y] {π : Y → B} {act : AddCircle (1:ℝ) → Y → Y}
    {A : C(Y × (V k → B), ℂ)} {cubes : Set (V k → B)} {K : Kernel cubes}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Pairing (A : C(Y × (V k → B), ℂ)) (π : Y → B)
    (L : C(Grid k B × Grid k B, ℝ)) : Prop :=
  ∀ x u v, π ∘ x = E396Mid.outer u →
    L (u,v) = 1 - (conj (prodFn A x u) * prodFn A x v).re

omit [CompactSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outer_cont :
    Continuous (E396Mid.outer (k:=k) (B:=B)) :=
  continuous_pi fun S => (continuous_apply ∅).comp (continuous_apply S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Profile.pairing [T2Space B] [CompactSpace Y]
    (hA : Profile π act A) : ∃ L, Pairing A π L := by
  choose r hr using hA.bundle.surj
  let f : Grid k B × Grid k B → ℝ := fun p =>
    let x := r ∘ E396Mid.outer p.1
    1 - (conj (prodFn A x p.1) * prodFn A x p.2).re
  have he (x : V k → Y) (u v : Grid k B) (h : π ∘ x = E396Mid.outer u) :
      f (u,v) = 1 - (conj (prodFn A x u) * prodFn A x v).re := by
    obtain ⟨c,hc,hc'⟩ := hA.prodChange (x:=x) (y:=r ∘ E396Mid.outer u)
      (by rw [h]; funext S; exact (hr _).symm)
    change 1 - (conj (prodFn A (r ∘ E396Mid.outer u) u) *
      prodFn A (r ∘ E396Mid.outer u) v).re = _
    rw [hc',hc',map_mul,mul_mul_mul_comm,Complex.conj_mul',hc]
    simp
  let S := {p : (V k → Y) × Grid k B × Grid k B | π ∘ p.1 = E396Mid.outer p.2.1}
  have hs : IsClosed S :=
    isClosed_eq (continuous_pi fun i =>
      hA.bundle.cont.comp ((continuous_apply i).comp continuous_fst))
      (outer_cont.comp continuous_snd.fst)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let q : S → Grid k B × Grid k B := fun p => p.val.2
  have hq : Continuous q := continuous_subtype_val.snd
  have hh : IsClosedMap q := fun _ h => (h.isCompact.image hq).isClosed
  have hQ : Topology.IsQuotientMap q := by
    refine hh.isQuotientMap hq fun p => ⟨⟨(r ∘ E396Mid.outer p.1,p),?_⟩,rfl⟩
    exact funext fun _ => hr _
  have hf : Continuous f := by
    apply hQ.continuous_iff.mpr
    have hu := prodFn_cont A (x:=fun p : S => p.val.1) (u:=fun p : S => p.val.2.1)
      continuous_subtype_val.fst hq.fst
    have hv := prodFn_cont A (x:=fun p : S => p.val.1) (u:=fun p : S => p.val.2.2)
      continuous_subtype_val.fst hq.snd
    exact (continuous_const.sub (Complex.continuous_re.comp (hu.star.mul hv))).congr
      (fun p => (he _ _ _ p.property).symm)
  exact ⟨⟨f,hf⟩,he⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.partner [T2Space B] (K : Kernel cubes) (hc : IsClosed cubes)
    (L : C(Grid k B × Grid k B, ℝ)) :
    ∃ J : C(Grid k B, ℝ),
      ∀ u, E396Mid.outer u ∈ cubes → J u = K.avg (E396Mid.outer u) (L.curry u) := by
  let s := {u : Grid k B | E396Mid.outer u ∈ cubes}
  have hs : IsClosed s := hc.preimage outer_cont
  let f : C(s, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp (K.avg_cont outer_cont L)⟩
  obtain ⟨J,hJ⟩ := ContinuousMap.exists_restrict_eq hs f
  exact ⟨J,fun u hu => DFunLike.congr_fun hJ ⟨u,hu⟩⟩
end
end

                    
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Grid Kernel prodFn reF imF)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

variable {Y : Type} [TopologicalSpace Y] {π : Y → B} {act : AddCircle (1:ℝ) → Y → Y}
    {A : C(Y × (V k → B), ℂ)} {cubes : Set (V k → B)} {K : Kernel cubes}

variable {L : C(Grid k B × Grid k B, ℝ)}

omit [CompactSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Pairing.inner (hL : Pairing A π L)
    {x : V k → Y} (hx : π ∘ x ∈ cubes) (K : Kernel cubes)
    (u : Grid k B) (hu : E396Mid.outer u = π ∘ x) :
    K.avg (π ∘ x) (L.curry u) =
      1 - (conj (prodFn A x u) * K.prodAvg A π x).re := by
  let z := conj (prodFn A x u)
  have he : L.curry u = ContinuousMap.const _ 1 - reF (z • prodFn A x) := by
    ext v
    exact hL x u v hu.symm
  rw [he,map_sub,K.unit _ hx,← K.cavg_re,K.cavg_mul]
  rfl

omit [CompactSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Pairing.marginal (hL : Pairing A π L)
    {x : V k → Y} (hx : π ∘ x ∈ cubes) (K : Kernel cubes)
    {T : C(Grid k B, ℝ)}
    (hT : ∀ u, E396Mid.outer u = π ∘ x → T u = K.avg (π ∘ x) (L.curry u)) :
    K.avg (π ∘ x) T = 1 - ‖K.prodAvg A π x‖^2 := by
  let z := K.prodAvg A π x
  have he : K.avg (π ∘ x) T =
      K.avg (π ∘ x) (ContinuousMap.const _ 1 - reF (conj z • prodFn A x)) := by
    refine K.congr hx fun u _ hu => ?_
    rw [hT u hu, hL.inner hx K u hu]
    change 1 - (conj (prodFn A x u) * z).re = 1 - (conj z * prodFn A x u).re
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he,map_sub,K.unit _ hx,← K.cavg_re,K.cavg_mul]
  change 1 - (conj z * z).re = 1 - ‖z‖^2
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Transfer.marginal [T2Space B] (H : Transfer w b K)
    (hc : IsClosed cubes) (hA : Profile π act A) (hL : Pairing A π L)
    {a : ℝ} (ha : ∀ᶠ X in w.base, ∀ z h, (𝔼 t, 𝔼 t', L (midRecord (b X) z h t,
      midRecord (b X) z h t')) ≤ a) :
    (∀ x, π ∘ x ∈ cubes → 1 - ‖K.prodAvg A π x‖^2 ≤ a) ∧
    ∃ J : C(Grid k B, ℝ),
      (∀ x, π ∘ x ∈ cubes → ∀ u, E396Mid.outer u = π ∘ x →
        J u = 1 - (conj (prodFn A x u) * K.prodAvg A π x).re) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
        (𝔼 z, 𝔼 h, 𝔼 t, J (midRecord (b X) z h t)) ≤ a + δ := by
  have hb (x : V k → Y) (hx : π ∘ x ∈ cubes) : 1 - ‖K.prodAvg A π x‖^2 ≤ a := by
    let T : C(Grid k B, ℝ) := ⟨_,(K.cont_avg hx).comp L.curry.continuous⟩
    rw [← hL.marginal hx K (T:=T) (fun _ _ => rfl)]
    exact H.double L a ha _ hx T (fun _ => rfl)
  obtain ⟨J,hJ⟩ := partner K hc L
  refine ⟨hb,J,?_,H.single J a ?_⟩
  · intro x hx u hu
    rw [hJ u (hu.symm ▸ hx),hu]
    exact hL.inner hx K u hu
  · intro c hc
    choose x hx using fun i => hA.bundle.surj (c i)
    have he : π ∘ x = c := funext hx
    subst c
    rw [hL.marginal hc K]
    · exact hb _ hc
    · intro u hu
      rw [hJ u (hu.symm ▸ hc),hu]
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Grid Kernel prodFn reF imF)

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}

variable {Y : Type} [TopologicalSpace Y] {π : Y → B} {act : AddCircle (1:ℝ) → Y → Y}
    {A : C(Y × (V k → B), ℂ)} {cubes : Set (V k → B)} {K : Kernel cubes}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.pair_loss {u : ℂ} (hu : ‖u‖ ≤ 1) (v : ℂ) :
    1 - (conj u * v).re ≤ ‖u - 1‖ + ‖v - 1‖ := by
  have h := mulDist (a:=conj u) (b:=v) (c:=1) (d:=1)
    (by rwa [Complex.norm_conj]) (by simp)
  have he : ‖conj u - 1‖ = ‖u - 1‖ := by rw [← Complex.norm_conj (u-1),map_sub,map_one]
  rw [one_mul,he,norm_sub_rev (conj u * v)] at h
  simpa only [Complex.sub_re,Complex.one_re] using (Complex.re_le_norm _).trans h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.single_loss {v : ℂ} (hv : ‖v‖ ≤ 1) (u : ℂ) :
    1 - v.re ≤ 1 - (conj u * v).re + ‖u - 1‖ := by
  have h : ‖conj u * v - v‖ ≤ ‖u - 1‖ := by
    rw [← sub_one_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_
    rw [← Complex.norm_conj (u-1),map_sub,map_one]
  have h' := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re] at h'
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.square_loss {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖v - 1‖^2 ≤ 2 * (1 - v.re) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_one,map_one,mul_one]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]

variable {U : Type} [AddCommGroup U] [Fintype U]
    {q : U → B} {φ : U → ℂ} {e : U → Y} {ε : ℝ}

omit [CompactSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Matches.loss_two (he : Matches q φ e π A ε) (hA : Profile π act A)
    (hφ : ∀ z, ‖φ z‖ = 1) {L : C(Grid k B × Grid k B, ℝ)} (hL : Pairing A π L)
    (z : U) (h : Fin k → U) :
    (𝔼 t, 𝔼 t', L (midRecord q z h t,midRecord q z h t')) ≤ 2 * (2^k * ε) := by
  let x := e ∘ corner z h
  let p := fun t => prodFn A x (midRecord q z h t)
  calc
    _ ≤ 𝔼 t, 𝔼 t', (‖p t - 1‖ + ‖p t' - 1‖) := by
      refine expect_le_expect fun t _ => expect_le_expect fun t' _ => ?_
      rw [hL x _ _ ((he.outer z h).trans (outer_mid q z h t).symm)]
      exact pair_loss (hA.prodBound _ _) _
    _ ≤ _ := by
      simp only [expect_add_distrib,Fintype.expect_const]
      have hp : (𝔼 t, ‖p t - 1‖) ≤ 2^k * ε := he.prod_error hA hφ z h
      linarith

omit [CompactSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Matches.loss_one (he : Matches q φ e π A ε) (hA : Profile π act A)
    (hφ : ∀ z, ‖φ z‖ = 1) (K : Kernel cubes)
    {J : C(Grid k B, ℝ)} (hJ : ∀ x, π ∘ x ∈ cubes → ∀ u, E396Mid.outer u = π ∘ x →
        J u = 1 - (conj (prodFn A x u) * K.prodAvg A π x).re)
    (z : U) (h : Fin k → U) (hc : record q z h ∈ cubes) :
    ‖K.prodAvg A π (e ∘ corner z h) - 1‖^2 ≤
      2 * ((𝔼 t, J (midRecord q z h t)) + 2^k * ε) := by
  let x := e ∘ corner z h
  have hx : π ∘ x ∈ cubes := by rw [show π ∘ x = _ from he.outer z h]; exact hc
  have hv := hA.prodAvgBound K hx
  refine (square_loss hv).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ 𝔼 t, (J (midRecord q z h t) + ‖prodFn A x (midRecord q z h t) - 1‖) := by
      refine le_expect univ_nonempty fun t _ => ?_
      rw [hJ x hx _ ((outer_mid q z h t).trans (he.outer z h).symm)]
      exact single_loss hv _
    _ ≤ _ := by
      rw [expect_add_distrib]
      exact add_le_add le_rfl (he.prod_error hA hφ z h)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Transfer.loss [T2Space B] [CompactSpace Y]
    (H : Transfer w b K) (hc : IsClosed cubes) (hq : ∀ X z h, record (b X) z h ∈ cubes)
    (hA : Profile π act A) {φ : ∀ X, ZMod (P X) → ℂ} (hφ : ∀ X z, ‖φ X z‖ = 1)
    (he : ∀ᶠ X in w.base, ∃ e, Matches (b X) (φ X) e π A ε)
    {η : ℝ} (hη : 0 < η) (hη' : 2 * (3 * (2^k * ε) + η^2 / 4) ≤ η^2) :
    (∀ x, π ∘ x ∈ cubes → 1 - ‖K.prodAvg A π x‖^2 ≤ 2 * (2^k * ε)) ∧
    ∀ᶠ X in w.base, ∀ e, Matches (b X) (φ X) e π A ε →
      (𝔼 z, 𝔼 h, ‖K.prodAvg A π (e ∘ corner z h) - 1‖) ≤ η := by
  obtain ⟨L,hL⟩ := hA.pairing
  have ha : ∀ᶠ X in w.base, ∀ z h, (𝔼 t, 𝔼 t', L (midRecord (b X) z h t,
      midRecord (b X) z h t')) ≤ 2 * (2^k * ε) := by
    filter_upwards [he] with X he
    obtain ⟨e,he⟩ := he
    exact he.loss_two hA (hφ X) hL
  obtain ⟨hh,J,hJ,hj⟩ := H.marginal hc hA hL ha
  refine ⟨hh,?_⟩
  filter_upwards [hj (η^2/4) (by positivity)] with X hj e he
  refine meanToSq₂ _ hη.le ?_
  have hd := expect_le_expect (s:=univ) (fun z _ => expect_le_expect (s:=univ)
    fun h _ => he.loss_one hA (hφ X) K hJ z h (hq X z h))
  simp only [← mul_expect,expect_add_distrib,Fintype.expect_const] at hd
  linarith
end
end

                   
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
open E396Mid (V)

section
variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {L : C(V k → B, ℂ) →L[ℂ] C(B, ℂ)}

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.uniform_readout (hL : ∀ ψ, ‖L ψ‖ ≤ ‖ψ‖)
    (hs : ∀ ψ : C(V k → B, ℂ), ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base, ∀ z,
      ‖(𝔼 h, ψ (record (b X) z h)) - L ψ (b X z)‖ ≤ δ)
    (U : C(Y, C(V k → B, ℂ))) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X in w.base, ∀ y z, ‖(𝔼 h, U y (record (b X) z h)) - L (U y) (b X z)‖ ≤ δ := by
  have hp : 0 < δ/3 := by positivity
  obtain ⟨s,_,hfin,hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_range U.continuous) hp
  have he : ∀ᶠ X in w.base, ∀ ψ ∈ s, ∀ z,
      ‖(𝔼 h, ψ (record (b X) z h)) - L ψ (b X z)‖ ≤ δ/3 :=
    hfin.eventually_all.mpr fun ψ _ => hs ψ _ hp
  filter_upwards [he] with X he y z
  obtain ⟨ψ,hψ⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self y))
  obtain ⟨hψ',hu⟩ := Set.mem_iUnion.mp hψ
  rw [Metric.mem_ball,dist_eq_norm] at hu
  let R := record (k:=k) (b X) z
  have h1 : ‖(𝔼 h, U y (R h)) - 𝔼 h, ψ (R h)‖ ≤ δ/3 := by
    rw [← expect_sub_distrib]
    refine (cs_norm_expect _).trans (expect_le univ_nonempty ?_)
    exact fun h _ => ((U y - ψ).norm_coe_le_norm (R h)).trans hu.le
  have h2 : ‖L (U y) (b X z) - L ψ (b X z)‖ ≤ δ/3 := by
    refine le_trans ((L (U y) - L ψ).norm_coe_le_norm _) ?_
    rw [← map_sub]
    exact (hL _).trans hu.le
  rw [norm_sub_rev] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 h, ψ (R h)) _).trans ?_
  refine le_trans (add_le_add h1 (norm_sub_le_norm_sub_add_norm_sub _ (L ψ (b X z)) _)) ?_
  exact le_trans (add_le_add le_rfl (add_le_add (he ψ hψ' z) h2)) (by linarith)

end



section

variable {k : ℕ} {B : Type} [TopologicalSpace B] {Y : Type} [TopologicalSpace Y]
    {π : Y → B} {A : C(Y × (V k → B), ℂ)}
    {U : Type} [AddCommGroup U] [Fintype U]
    {b : U → B} {φ : U → ℂ} {e : U → Y} {ε δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Matches.read_err (he : Matches b φ e π A ε)
    (hφ : ∀ z, ‖φ z‖ = 1) (D : C(V k → B,ℂ)) (hD : ∀ c, ‖D c‖ ≤ 1) (hd : 0 < δ)
    (hc : (𝔼 z, 𝔼 h, ‖cube k φ z h - D (record b z h)‖^2) ≤ δ^2)
    (F : Y → ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (hs : ∀ z, ‖(𝔼 h, A (e z, record b z h) * D (record b z h)) - F (e z)‖ ≤ δ) :
    err φ (F ∘ e) ≤ 2 * (ε + 2 * δ) := by
  let d := fun z h => ‖cube k φ z h - D (record b z h)‖
  have hd' : (𝔼 z, 𝔼 h, d z h) ≤ δ :=
    meanToSq₂ (fun z h => cube k φ z h - D (record b z h)) hd.le hc
  have he' (z : U) : ‖φ z - F (e z)‖^2 ≤ 2 * (ε + (𝔼 h, d z h) + δ) := by
    have hu : ‖φ z - F (e z)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hφ]; linarith [hF (e z)])
    rw [sq]
    refine mul_le_mul hu ?_ (norm_nonneg _) (by norm_num)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (𝔼 h, A (e z, record b z h) * D (record b z h)) _).trans ?_
    refine add_le_add ?_ (hs z)
    have ht (h : Fin k → U) : ‖φ z - A (e z, record b z h) * D (record b z h)‖ ≤
        ‖A (e z, record b z h) - liftVec φ z h‖ + d z h := by
      have hh := mulDist (b:=cube k φ z h) (c:=A (e z, record b z h))
        (absVec hφ z h).le (hD (record b z h))
      rw [show liftVec φ z h * cube k φ z h = φ z by
        rw [liftVec,mul_assoc,unitCancel (absCube hφ z h),mul_one], norm_sub_rev (liftVec _ _ _)] at hh
      exact hh
    calc
      _ = ‖𝔼 h, (φ z - A (e z, record b z h) * D (record b z h))‖ := by
        rw [expect_sub_distrib,Fintype.expect_const]
      _ ≤ _ := by
        refine (cs_norm_expect _).trans ((expect_le_expect fun h _ => ht h).trans ?_)
        rw [expect_add_distrib]
        exact add_le_add (he.matchVec z) le_rfl
  refine (expect_le_expect fun z _ => he' z).trans ?_
  rw [← mul_expect,expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const]
  linarith

end



section

variable {k : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    {w : E396Window} {b : ∀ X, ZMod (P X) → B}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {π : Y → B} {act : UnitAddCircle → Y → Y} {A : C(Y × (V k → B), ℂ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.RootLaw.readout (H : RootLaw k w b) (hA : Profile π act A)
    {ε δ : ℝ} (_hε : 0 < ε) (hd : 0 < δ)
    {φ : ∀ X, ZMod (P X) → ℂ} (hφ : ∀ X z, ‖φ X z‖ = 1)
    (D : C(V k → B, ℂ)) (hD : ∀ c, ‖D c‖ ≤ 1)
    (hc : ∀ᶠ X in w.base, (𝔼 z, 𝔼 h, ‖cube k (φ X) z h - D (record (b X) z h)‖^2) ≤ δ^2) :
    ∃ F : Y → ℂ, Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧ (∀ t y, F (act t y) = e396_character t * F y) ∧
      ∀ᶠ X in w.base, ∀ e, Matches (b X) (φ X) e π A ε → err (φ X) (F ∘ e) ≤ 2 * (ε + 2 * δ) := by
  obtain ⟨L,hL,hs⟩ := H.cplx
  let U : C(Y,C(V k → B, ℂ)) := ContinuousMap.curry
    (show C(Y × (V k → B), ℂ) from
      ⟨fun p => A p * D p.2, A.continuous.mul (D.continuous.comp continuous_snd)⟩)
  let F (y : Y) := L (U y) (π y)
  have hF (y : Y) : ‖F y‖ ≤ 1 := by
    refine ((L (U y)).norm_coe_le_norm _).trans ((hL _).trans ?_)
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro c
    change ‖A (y,c) * D c‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA.bound _ _)).trans (hD c)
  refine ⟨F,?_,hF,?_,?_⟩
  · exact (L.continuous.comp U.continuous).eval hA.bundle.cont
  · intro t y
    have hu : U (act t y) = e396_character t • U y := by
      ext c
      change A (act t y,c) * D c = e396_character t * (A (y,c) * D c)
      rw [hA.equiv,mul_assoc]
    unfold F
    rw [hu,map_smul,hA.bundle.proj_act]
    rfl
  · filter_upwards [hc,uniform_readout hL hs U hd] with X hc hs e he
    refine he.read_err (hφ X) D hD hd hc F hF ?_
    intro z
    unfold F
    rw [he.proj]
    exact hs (e z) z

end
end

                
section
open Function Finset Filter Topology E396Rank E396Anchor
open scoped BigOperators

section

variable {A V : Type} [AddCommGroup A] [NormedAddCommGroup V] {k : ℕ}

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Repair (D : A → (Fin k → A) → V) : Prop :=
  ∀ (z : A) (h : Fin k → A) (i : Fin k) (t : A),
    D z (update h i t) = D z h + D (z+h i) (update h i (t-h i))

variable {D : A → (Fin k → A) → V}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.increment (hD : E396Repair D) (z : A) (h g : Fin k → A)
    {j : ℕ} (hj : j ≤ k) :
    D z (mix j h g) = D z g + ∑ i : Fin k with i.val < j, D (z+g i) (step i h g) := by
  induction j with
  | zero =>
    simp [show mix 0 h g = g by funext i; simp [mix]]
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    have e : (univ.filter fun a : Fin k => a.val < j+1) =
        insert i (univ.filter fun a : Fin k => a.val < j) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      dsimp [i]
      omega
    have hi : i ∉ (univ.filter fun a : Fin k => a.val < j) := by simp [i]
    have hm : mix j h g i = g i := by simp [mix, i]
    rw [show mix (j+1) h g = _ from E396Anchor.next i h g, hD, hm, ih (by omega), e,
      sum_insert hi]
    unfold step
    change _ = _ + (D (z+g i) (update (mix j h g) i (h i - g i)) + _)
    abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.diff (hD : E396Repair D) (z : A) (h g : Fin k → A) :
    D z h - D z g = ∑ i : Fin k, D (z+g i) (step i h g) := by
  have hh := hD.increment z h g le_rfl
  rw [show mix k h g = h by funext i; simp [mix],
    show (univ.filter fun a : Fin k => a.val < k) = univ by simp] at hh
  rw [hh,add_sub_cancel_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.subdivide (hD : E396Repair D) (z : A) (h t : Fin k → A)
    (T : Finset (Fin k)) :
    D z h = ∑ S ∈ T.powerset, (-1:ℤ)^S.card • D (corner z h S) (twig h t T S) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : twig h t ∅ ∅ = h := by funext i; simp [twig]
    simp [corner,he]
  | @insert i T hi ih =>
    rw [ih, sum_powerset_insert hi, ← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hn := notMem_of_mem_powerset_of_notMem hS hi
    have hc : corner z h (insert i S) = corner z h S + h i := by
      unfold corner; rw [sum_insert hn]; abel
    have hu : twig h t T S i = h i := by simp [twig,hi]
    rw [hc, twigIns h t hn, twigIns', card_insert_of_notMem hn, pow_succ, mul_neg_one,
      neg_smul,hD,hu,smul_add]
    abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.ternary (hD : E396Repair D) (z : A) (h t : Fin k → A) :
    D z h = ∑ S : Finset (Fin k), (-1:ℤ)^S.card • D (corner z h S) (branch h t S) := by
  have he (S : Finset (Fin k)) : twig h t univ S = branch h t S := by
    funext j; simp [twig]
  simpa only [he,powerset_univ] using hD.subdivide z h t univ

end
end

               
section
open Finset E396Rank E396Anchor
open scoped BigOperators

section

variable {A V : Type} [AddCommGroup A] [NormedAddCommGroup V] {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_repair_sign (x : V) (j : ℕ) : ‖(-1:ℤ)^j • x‖ = ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,mul_neg_one,neg_smul,norm_neg,ih]

variable [Fintype A] {D : A → (Fin k → A) → V} {δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.variation (hD : E396Repair D) (z : A) :
    (𝔼 h, 𝔼 t, ‖D z h - D z t‖) ≤ (k:ℝ) * (𝔼 x, 𝔼 t, ‖D x t‖) := by
  simp only [hD.diff]
  refine (expect_le_expect fun h _ => expect_le_expect fun t _ => norm_sum_le _ _).trans ?_
  simp only [expect_sum_comm]
  have hs (i : Fin k) := stepLaw (fun x t => ‖D x t‖) z i
  simp only [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.center (hD : E396Repair D)
    (hδ : (𝔼 x, 𝔼 t, ‖D x t‖) ≤ δ) :
    ∃ b : A → V, (𝔼 x, ‖b x‖) ≤ (k+1:ℝ)*δ ∧
      ∀ z, (𝔼 t, ‖D z t - b z‖) ≤ k*δ := by
  have hc (z : A) : ∃ v : V, (𝔼 t, ‖D z t - v‖) ≤ k*δ := by
    have hz := (hD.variation z).trans (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _))
    rw [expect_comm] at hz
    obtain ⟨t,_,ht⟩ := exists_le_of_expect_le univ_nonempty hz
    exact ⟨D z t,ht⟩
  choose b hb using hc
  refine ⟨b,?_,hb⟩
  have he (z : A) : ‖b z‖ ≤ (𝔼 t, ‖D z t‖) + k*δ := by
    calc
      _ = 𝔼 _t : Fin k → A, ‖b z‖ := Fintype.expect_const _ |>.symm
      _ ≤ 𝔼 t, (‖D z t‖ + ‖D z t - b z‖) := by
        exact expect_le_expect fun t _ => by
          simpa only [sub_sub_cancel] using norm_sub_le (D z t) (D z t - b z)
      _ ≤ _ := by rw [expect_add_distrib]; gcongr; exact hb z
  refine (expect_le_expect fun z _ => he z).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.estimate (hD : E396Repair D) {b : A → V}
    (hb : ∀ z, (𝔼 t, ‖D z t - b z‖) ≤ δ) (z : A) (h : Fin k → A) :
    ‖D z h - ∑ S : Finset (Fin k), (-1:ℤ)^S.card • b (corner z h S)‖ ≤ 2^k * δ := by
  let f := fun (t : Fin k → A) (S : Finset (Fin k)) =>
    ‖D (corner z h S) (branch h t S) - b (corner z h S)‖
  have he (S) : (𝔼 t, f t S) ≤ δ := by
    refine le_trans ?_ (hb (corner z h S))
    exact (branchLaw h S (fun t => ‖D (corner z h S) t - b (corner z h S)‖)).le
  have ht : (𝔼 t, ∑ S, f t S) ≤ 2^k * δ := by
    rw [expect_sum_comm]
    refine (sum_le_sum fun S _ => he S).trans ?_
    simp
  obtain ⟨t,_,ht'⟩ := exists_le_of_expect_le univ_nonempty ht
  rw [hD.ternary z h t,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simpa only [← smul_sub,e396_repair_sign] using ht'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_repair_twist (k n : ℕ) (hn : n ≤ k) (v : V) :
    (-1:ℤ)^(k-n) • ((-1:ℤ)^(k+1) • v) = -((-1:ℤ)^n • v) := by
  have he : k - n + (k+1) = 2*(k-n)+(n+1) := by omega
  rw [smul_smul,← pow_add,he,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_succ,
    mul_neg_one,neg_smul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Repair.repair (hD : E396Repair D) (hδ : (𝔼 x, 𝔼 t, ‖D x t‖) ≤ δ) :
    ∃ c : A → V, (𝔼 x, ‖c x‖) ≤ (k+1:ℝ)*δ ∧ ∀ z h,
      ‖D z h + ∑ S ∈ (univ : Finset (Fin k)).powerset,
        (-1:ℤ)^(k-S.card) • c (corner z h S)‖ ≤ 2^k * (k*δ) := by
  obtain ⟨b,hb,hb'⟩ := hD.center hδ
  refine ⟨fun x => (-1:ℤ)^(k+1) • b x,?_,?_⟩
  · simpa only [e396_repair_sign] using hb
  intro z h
  have hn (S : Finset (Fin k)) : S.card ≤ k := by simpa using card_le_univ S
  simp only [powerset_univ,e396_repair_twist k _ (hn _),sum_neg_distrib,← sub_eq_add_neg]
  exact hD.estimate hb' z h

end
end

                  
section
open Function Finset Filter Topology E396Rank
open scoped BigOperators

section

variable {ι X A : Type} [TopologicalSpace X] [AddCommGroup A] {G : E396Nil ι} {d : ℕ}
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (d+1)) → X) → UnitAddCircle}
    (H : G.CubeBundle d π act D) {z : A → X}
    (hc : ∀ (x : A) (h : Fin (d+1) → A), π ∘ (z ∘ E396Rank.corner x h) ∈ G.cubes (d+1))

include H hc in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.pulled :
    E396Repair (fun x h => D (z ∘ E396Rank.corner x h)) := by
  intro x h i t
  refine H.glue i _ _ _ (hc x h) (hc (x+h i) (update h i (t-h i)))
    (hc x (update h i t)) ?_
  intro S hs
  simp only [comp_apply,E396Rank.corner,sum_insert hs, sum_update_of_notMem hs,update_self]
  exact ⟨trivial,congrArg z (by abel),congrArg z (by abel)⟩

include H hc in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.mean_uniform [Fintype A] {δ : ℝ}
    (hδ : (𝔼 x, 𝔼 h, ‖D (z ∘ E396Rank.corner x h)‖) ≤ δ) :
    ∃ c : A → UnitAddCircle, (𝔼 x, ‖c x‖) ≤ ((d+1:ℕ)+1:ℝ)*δ ∧ ∀ x h,
      ‖D (fun S => act (c (E396Rank.corner x h S)) (z (E396Rank.corner x h S)))‖ ≤ 2^(d+1) * ((d+1:ℕ)*δ) := by
  obtain ⟨c,hc',h⟩ := (H.pulled hc).repair hδ
  refine ⟨c,hc',fun x t => ?_⟩
  have he := H.equiv _ (hc x t) (c ∘ E396Rank.corner x t)
  exact (congrArg norm he).le.trans (h x t)

end

section

variable {ι X : Type} [TopologicalSpace X] {G : E396Nil ι} {d p : ℕ} [NeZero p]
    {π : X → G.Space} {act : UnitAddCircle → X → X}
    {D : (Finset (Fin (d+1)) → X) → UnitAddCircle}
    (H : G.CubeBundle d π act D)
    {g : ℝ → ι → ℝ} (hg : G.Seq g) (hp : G.Period g p)
    {z : ZMod p → X} (hz : ∀ x, π (z x) = G.proj (g x.val))

include H hg hp hz in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.cyclic_repair {δ : ℝ}
    (hδ : (𝔼 x, 𝔼 h, ‖D (z ∘ E396Rank.corner x h)‖) ≤ δ) :
    ∃ c : ZMod p → UnitAddCircle, (𝔼 x, ‖c x‖) ≤ ((d+1:ℕ)+1:ℝ)*δ ∧
      ∃ u : ℤ → X, (∀ n, u n = act (c n) (z n)) ∧
        (∀ n : ℤ, π (u n) = G.proj (g n)) ∧ Periodic u (p:ℤ) ∧
        e396_bundle_small D u (2^(d+1) * ((d+1:ℕ)*δ)) := by
  have hc (x : ZMod p) (h : Fin (d+1) → ZMod p) :
      π ∘ (z ∘ E396Rank.corner x h) ∈ G.cubes (d+1) := by
    have he : π ∘ (z ∘ E396Rank.corner x h) = fun S => G.proj (g (E396Rank.corner x h S).val) :=
      funext fun _ => hz _
    rw [he]
    exact hg.cyclic_cube hp x h
  obtain ⟨c,hc',h⟩ := H.mean_uniform hc hδ
  refine ⟨c,hc',fun n => act (c n) (z n),fun _ => rfl,?_,?_,?_⟩
  · intro n
    rw [H.toE396CircleBundle.proj_act,hz]
    exact E396Nil.periodic_proj_val hp rfl
  · intro n
    simp
  intro x t
  simpa only [Int.cast_add,Int.cast_sum,E396Rank.corner] using
    h (x : ZMod p) (fun i => (t i : ZMod p))

end
end

                
section
open Function Finset Filter Topology E396Rank
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_displacement (a : UnitAddCircle) :
    ‖e396_character a - 1‖ ≤ 8*‖a‖ := by
  obtain ⟨r,rfl,hr⟩ := e396_torus_lift_exists a
  rw [e396_character,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,
    mul_comm _ Complex.I, ← hr]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_character_read {T : Type} {act : UnitAddCircle → T → T} {F : T → ℂ}
    (hu : ∀ x, ‖F x‖ ≤ 1) (he : ∀ a x, F (act a x) = e396_character a * F x)
    (a : UnitAddCircle) (x : T) : ‖F (act a x) - F x‖ ≤ 8*‖a‖ := by
  rw [he,← sub_one_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hu _)).trans (e396_character_displacement _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_readout_triangle {x y z : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 4*‖y-z‖ := by
  have ht := norm_sub_le y z
  have h1 := norm_sub_le (x-y) (z-y)
  rw [sub_sub_sub_cancel_right,norm_sub_rev z y] at h1
  have hu : ‖y-z‖ ≤ 2 := by linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖x-y‖ - ‖y-z‖), norm_nonneg (y-z)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_readout_err {T A : Type} [Fintype A] [Nonempty A] {δ η β : ℝ}
    {act : UnitAddCircle → T → T} {F : T → ℂ}
    (hu : ∀ x, ‖F x‖ ≤ 1)
    (he : ∀ a x, ‖F (act a x) - F x‖ ≤ 8*‖a‖)
    {φ : A → ℂ} {z z' : A → T} (herr : err φ (F ∘ z) ≤ δ)
    {c : A → UnitAddCircle} (hc : (𝔼 x, ‖c x‖) ≤ β)
    (h : ∀ x, ∃ a : UnitAddCircle, ‖a‖ ≤ η ∧ act a (z' x) = act (c x) (z x)) :
    err φ (F ∘ z') ≤ 2*δ + 4*(8*η + 8*β) := by
  have hpt (x : A) : ‖F (z x)-F (z' x)‖ ≤ 8*η + 8*‖c x‖ := by
    obtain ⟨a,ha,hh⟩ := h x
    have h1 := he a (z' x)
    rw [hh] at h1
    have h2 := he (c x) (z x)
    rw [norm_sub_rev]
    have h3 := norm_sub_le (F (act (c x) (z x))-F (z x))
      (F (act (c x) (z x))-F (z' x))
    rw [sub_sub_sub_cancel_left] at h3
    linarith
  unfold err at herr ⊢
  simp only [comp_apply] at herr ⊢
  have hk (x : A) : ‖φ x - F (z' x)‖^2 ≤
      2*‖φ x-F (z x)‖^2 + 4*(8*η + 8*‖c x‖) := by
    exact (e396_readout_triangle (x:=φ x) (hu (z x)) (hu (z' x))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpt _) (by norm_num)))
  refine (expect_le_expect fun x _ => hk x).trans ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect,expect_add_distrib,
    Fintype.expect_const,← mul_expect]
  gcongr
end

                 
section
open Function Finset Filter Topology E396Rank
open scoped BigOperators

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_repair_cost (d : ℕ) (δ : ℝ) :=
  2*δ + 4*(8*(2^(d+1) * ((d+1:ℕ)*δ)) + 8*(((d+1:ℕ)+1:ℝ)*δ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_repair_threshold (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 3*(2^(d+1) * ((d+1:ℕ)*δ)) < 1 ∧ e396_repair_cost d δ ≤ ε := by
  have hc : Continuous (e396_repair_cost d) := by unfold e396_repair_cost; fun_prop
  have hc' : Continuous (fun t : ℝ => 3*(2^(d+1) * ((d+1:ℕ)*t))) := by fun_prop
  have h1 := (hc.tendsto 0).eventually (gt_mem_nhds (show e396_repair_cost d 0 < ε by
    simpa [e396_repair_cost]))
  have h2 := (hc'.tendsto 0).eventually (gt_mem_nhds (show (3:ℝ)*(2^(d+1) * ((d+1:ℕ)*(0:ℝ))) < 1 by
    simp))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ht,hu⟩ := (hpos.and ((h2.and h1).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,ht,hu.le⟩

variable {ι T : Type} [Fintype ι] [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {G : E396Nil ι} {d : ℕ}
    {π : T → G.Space} {act : UnitAddCircle → T → T}
    {D : (Finset (Fin (d+1)) → T) → UnitAddCircle}
    (H : G.CubeBundle d π act D)
    {F : T → ℂ} (hu : ∀ x, ‖F x‖ ≤ 1) (he : ∀ a x, ‖F (act a x)-F x‖ ≤ 8*‖a‖)
    {δ : ℝ} (hd : 1 ≤ d) (hw : ∀ i, G.w i ≤ d)
    (hδ : 3*(2^(d+1) * ((d+1:ℕ)*δ)) < 1)

include H hu he hd hw hδ in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.CubeBundle.cyclic_model :
    ∃ G' : E396Nil (Option ι), (∀ i, G'.w i < d+1) ∧ ∃ R : G'.Space ≃ₜ T,
      ∀ {p : ℕ} [NeZero p] {g : ℝ → ι → ℝ} {z : ZMod p → T} {φ : ZMod p → ℂ},
      G.Seq g → G.Period g p → (∀ x, π (z x) = G.proj (g x.val)) →
      (𝔼 x, 𝔼 h, ‖D (z ∘ E396Rank.corner x h)‖) ≤ δ → err φ (F ∘ z) ≤ δ →
      ∃ g' : ℝ → Option ι → ℝ, G'.Seq g' ∧ G'.Period g' p ∧
        err φ (fun x => F (R (G'.proj (g' x.val)))) ≤ e396_repair_cost d δ := by
  obtain ⟨G',hw',R,_,_,hlift⟩ := H.lift hw hd
  refine ⟨G',fun i => Nat.lt_succ_iff.mpr (hw' i),R,?_⟩
  intro p hp g z φ hg hper hz herr hf
  obtain ⟨c,hc,u,hu',hπ,hp',hsmall⟩ := H.cyclic_repair hg hper hz herr
  obtain ⟨g',hg',_,hper',hu''⟩ := hlift (NeZero.pos p) hδ hg hπ hp' hsmall
  refine ⟨g',hg',hper',?_⟩
  unfold e396_repair_cost
  change err φ (F ∘ (fun x => R (G'.proj (g' x.val)))) ≤ _
  have Hfinal := e396_readout_err (A:=ZMod p) (T:=T) (δ:=δ) (z:=z)
    (F:=F) (act:=act) (φ:=φ) (c:=c)
    (z' := fun x : ZMod p => R (G'.proj (g' x.val)))
    (η := (2:ℝ)^(d+1) * ((d+1:ℕ)*δ)) (β:=((d+1:ℕ)+1:ℝ)*δ)
    hu he hf hc
  exact Hfinal (by
    intro x
    obtain ⟨a,ha,ha'⟩ := hu'' x.val
    simpa only [hu',Int.cast_natCast,ZMod.natCast_zmod_val] using
      (show ∃ a : UnitAddCircle, ‖a‖ ≤ (2:ℝ)^(d+1) * ((d+1:ℕ)*δ) ∧
        act a (R (G'.proj (g' ((x.val:ℤ):ℝ)))) = u (x.val:ℤ) from ⟨a,ha,ha'⟩))
end
end

                 
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators

section

                                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.HasReadout {ι : Type} (G : E396Nil ι) (d : ℕ) {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    (w : E396Window) (g : ℕ → ℝ → ι → ℝ) (φ : Arr fun X => ZMod (P X)) (δ : ℝ) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
    (π : T → G.Space) (act : UnitAddCircle → T → T)
    (D : (Finset (Fin (d+1)) → T) → UnitAddCircle) (F : T → ℂ),
    G.CubeBundle d π act D ∧ Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧
    (∀ a x, F (act a x) = e396_character a * F x) ∧
    ∀ᶠ X in w.base, ∃ z : ZMod (P X) → T, (∀ x, π (z x) = G.proj (g X x.val)) ∧
      (𝔼 x, 𝔼 h, ‖D (z ∘ E396Rank.corner x h)‖) ≤ δ ∧
      err (φ X) (F ∘ z) ≤ δ

                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.ReadoutStep (w : E396Window) (d : ℕ) (P : ℕ → ℕ) [∀ X, NeZero (P X)] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : E396Nil ι), (∀ i, G.w i < d) →
    ∀ (g : ℕ → ℝ → ι → ℝ) (F : (Finset (Fin (d+1)) → G.Space) → ℂ)
      (φ : Arr fun X => ZMod (P X)), (∀ X, G.Seq (g X)) → (∀ X, G.Period (g X) (P X)) →
      G.Balanced w g → Continuous F → (∀ y, ‖F y‖ ≤ 1) → Phase φ →
      (∀ᶠ X in w.base, (𝔼 x, 𝔼 t, ‖cube (d+1) (φ X) x t -
          F (fun S => G.proj (g X (E396Rank.corner x t S).val))‖^2) ≤ η) →
      G.HasReadout d w g φ δ

end
end

                     
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.threshold (k : ℕ) {δ η : ℝ} (hd : 0 < δ) (hη : 0 < η) :
    ∃ ε ρ : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ 0 < ρ ∧ 30 * ρ ≤ (ε^2)^2 ∧
      2 * (ρ + 7 * (k * ρ)) ≤ (ε^2)^2 ∧ 2 * (2^k * (9 * ε)) ≤ η ∧
      2 * (3 * (2^k * (9 * ε)) + (δ/2)^2 / 4) ≤ (δ/2)^2 ∧ 2 * (9 * ε + 2 * ρ) ≤ δ := by
  let ε := min (min (1/5) (δ/22)) (min (η / (18 * 2^k)) ((δ/2)^2 / (108 * 2^k)))
  let ρ := min ε ((ε^2)^2 / (30 + 14 * k))
  have he : 0 < ε := by unfold ε; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have ha : ε ≤ 1/5 := (min_le_left _ _).trans (min_le_left _ _)
  have hb : ε ≤ δ/22 := (min_le_left _ _).trans (min_le_right _ _)
  have hc : ε ≤ η / (18 * 2^k) := (min_le_right _ _).trans (min_le_left _ _)
  have hd' : ε ≤ (δ/2)^2 / (108 * 2^k) := (min_le_right _ _).trans (min_le_right _ _)
  have he' : ρ ≤ ε := min_le_left _ _
  have hf : ρ ≤ (ε^2)^2 / (30 + 14 * k) := min_le_right _ _
  replace hc := (le_div_iff₀ (by positivity)).mp hc
  replace hd' := (le_div_iff₀ (by positivity)).mp hd'
  replace hf := (le_div_iff₀ (by positivity)).mp hf
  refine ⟨ε,ρ,he,ha,hr,?_,?_,?_,?_,?_⟩
  · linarith [show 0 ≤ k * ρ by positivity]
  · linarith
  · linarith
  · linarith
  · linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.ExactStep (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ {ι X : Type} [Fintype ι] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {G : E396Nil ι} {π : X → G.Space} {act : UnitAddCircle → X → X},
    E396CircleBundle π act →
    ∀ (K : Kernel (G.cubes (d+1))) (A : C(X × (V (d+1) → G.Space), ℂ)),
    (∀ y t, ‖A (y,t)‖ ≤ 1) →
    (∀ y t, t ∈ G.cubes (d+1) → π y = t ∅ → ∀ a, A (act a y,t) = e396_character a * A (y,t)) →
    (∀ y t, t ∈ G.cubes (d+1) → π y = t ∅ → ∀ σ, A (y,E396Mid.rotate σ t) = A (y,t)) →
    (∀ x, π ∘ x ∈ G.cubes (d+1) → 1 - ‖K.prodAvg A π x‖^2 ≤ η) →
    ∃ D, G.CubeBundle d π act D ∧ ∀ x, π ∘ x ∈ G.cubes (d+1) →
      ‖D x‖ ≤ δ + ‖K.prodAvg A π x - 1‖

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.ModelStep (k : ℕ) (w : E396Window) (P : ℕ → ℕ) [∀ X, NeZero (P X)] : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : E396Nil ι) (g : ℕ → ℝ → ι → ℝ),
    (∀ X, G.Seq (g X)) → (∀ X, G.Period (g X) (P X)) → G.Balanced w g →
    have := G.instCompact
    ∃ K : Kernel (G.cubes k), RootLaw k w (P:=P) (fun X z => G.proj (g X z.val)) ∧
      Transfer w (P:=P) (fun X z => G.proj (g X z.val)) K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.readoutStep {P : ℕ → ℕ} [∀ X, NeZero (P X)] {w : E396Window} {d : ℕ}
    (hex : ExactStep d) (hm : ModelStep (d+1) w P) : E396Nil.ReadoutStep w d P := by
  intro δ hd
  have hd' : 0 < δ/2 := by positivity
  obtain ⟨η,hη,hE⟩ := hex _ hd'
  obtain ⟨ε,ρ,he,he',hr,hs,hs',hb,hq,hc⟩ := threshold (d+1) hd hη
  refine ⟨ρ^2, by positivity, ?_⟩
  intro ι fi di G _ g D φ hg hp hbal hD hD' hφ hφ'
  have := G.instCompact
  have := G.instT2
  have := G.metrizable
  obtain ⟨K,H,T⟩ := hm G g hg hp hbal
  let b : ∀ X, ZMod (P X) → G.Space := fun X z => G.proj (g X z.val)
  have hcube : ∀ X z h, record (b X) z h ∈ G.cubes (d+1) :=
    fun X z h => (hg X).cyclic_cube (hp X) z h
  obtain ⟨Y,τ,hcY,htY,π,act,A,hA,heX⟩ := H.round he he' hr hs hs' hφ ⟨D,hD⟩ hD' hφ'
  obtain ⟨hc',hl⟩ := T.loss (G.cubes_closed _) hcube hA hφ heX hd' hq
  obtain ⟨F,hF,hF',hF'',hF'''⟩ := H.readout hA (by positivity : 0 < 9 * ε) hr hφ ⟨D,hD⟩ hD' hφ'
  obtain ⟨Δ,hΔ,hΔ'⟩ := hE hA.bundle K A hA.bound (fun y t _ _ a => hA.equiv a y t)
    (fun y t _ _ σ => hA.symm σ y t) (fun x hx => (hc' x hx).trans hb)
  refine ⟨Y,τ,hcY,htY,π,act,Δ,F,hΔ,hF,hF',hF'',?_⟩
  filter_upwards [heX,hl,hF'''] with X heX hl hF'''
  obtain ⟨e,he⟩ := heX
  refine ⟨e,he.proj,?_,(hF''' e he).trans hc⟩
  have hgap (x : ZMod (P X)) (h : Fin (d+1) → ZMod (P X)) :
      π ∘ (e ∘ corner x h) ∈ G.cubes (d+1) := by
    rw [he.outer x h]
    exact hcube X x h
  refine (expect_le_expect fun x _ => expect_le_expect fun h _ => hΔ' _ (hgap x h)).trans ?_
  simp only [expect_add_distrib,Fintype.expect_const]
  linarith [hl e he]
end
end

                
section
open Finset

                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_clear (D : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = D*x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.zero (D : ℕ) : e396_clear D 0 := ⟨0,by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.rat (a : ℚ) : e396_clear a.den (a:ℝ) := by
  refine ⟨a.num,?_⟩
  have ha : 0 < (a.den:ℝ) := by exact_mod_cast a.den_pos
  rw [Rat.cast_def]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.rational {x : ℝ} {D : ℕ} (h : e396_clear D x) (hD : 0 < D) :
    ∃ a : ℚ, (a:ℝ) = x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z/D,by push_cast; rw [hz]; field_simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.mono {x : ℝ} {D E : ℕ} (h : e396_clear D x)
    (hDE : D ∣ E) : e396_clear E x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨i,rfl⟩ := hDE
  exact ⟨(i:ℤ)*z,by push_cast; rw [hz]; ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.add {x y : ℝ} {D : ℕ} (hx : e396_clear D x)
    (hy : e396_clear D y) : e396_clear D (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [Int.cast_add,ha,hb,mul_add]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.sub {x y : ℝ} {D : ℕ} (hx : e396_clear D x)
    (hy : e396_clear D y) : e396_clear D (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [Int.cast_sub,ha,hb,mul_sub]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.mul {x y : ℝ} {D E : ℕ} (hx : e396_clear D x)
    (hy : e396_clear E y) : e396_clear (D*E) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b,by rw [Int.cast_mul,ha,hb,Nat.cast_mul]; ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.numerator {D B : ℕ} {x : ℝ} (h : e396_clear D x) (hx : |x| ≤ B) :
    ∃ z : ℤ, (z:ℝ) = D*x ∧ |z| ≤ (D:ℤ)*B := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,hz,?_⟩
  have hh : |(z:ℝ)| ≤ (D:ℝ)*B := by
    rw [hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  exact_mod_cast hh

                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wden {ι : Type} (w : ι → ℕ) (D : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, e396_clear (D^w i) (x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wsize {ι : Type} (w : ι → ℕ) (H : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, |x i| ≤ H^w i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396WHeight {ι : Type} (w : ι → ℕ) (D H : ℕ) (x : ι → ℝ) : Prop where
  posD : 0 < D
  posH : 0 < H
  den : e396_wden w D x
  size : e396_wsize w H x

variable {ι κ : Type} {rat : Bool} {w : ι → ℕ} {v : κ → ℕ} {d e : ℕ}
    {f : (ι → ℝ) → ℝ} {D H E B : ℕ} {x : ι → ℝ} {y : κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.den (hf : E396RPoly w d f) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D : ℕ) (x : ι → ℝ),
      e396_wden w D x → e396_clear (K*D^d) (f x) := by
  induction hf with
  | const a h =>
    obtain ⟨r,rfl⟩ := h rfl
    exact ⟨r.den,r.den_pos,fun _ _ _ => by simpa using e396_clear.rat r⟩
  | var i =>
    exact ⟨1,by decide,fun _ _ hx => by rw [one_mul]; exact hx i⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨K,hK,h⟩ := h₁
    obtain ⟨L,hL,h'⟩ := h₂
    exact ⟨K*L,by positivity,fun D x hx =>
      ((h D x hx).mono (mul_dvd_mul (dvd_mul_right _ _) dvd_rfl)).add
        ((h' D x hx).mono (mul_dvd_mul (dvd_mul_left _ _) dvd_rfl))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨K,hK,h⟩ := h₁
    obtain ⟨L,hL,h'⟩ := h₂
    refine ⟨K*L,by positivity,fun D x hx => ?_⟩
    rw [pow_add,mul_mul_mul_comm K L]
    exact (h D x hx).mul (h' D x hx)
  | mono _ h h₁ =>
    obtain ⟨K,hK,h'⟩ := h₁
    exact ⟨K,hK,fun D x hx => (h' D x hx).mono
      (mul_dvd_mul dvd_rfl (pow_dvd_pow _ h))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.arch (hf : E396WPoly rat w d f) :
    ∃ K : ℕ, 0 < K ∧ ∀ (H : ℝ), 1 ≤ H → ∀ x : ι → ℝ,
      e396_wsize w H x → |f x| ≤ K*H^d := by
  induction hf with
  | const a _ =>
    obtain ⟨K,hK⟩ := exists_nat_gt |a|
    exact ⟨K,by exact_mod_cast (abs_nonneg a).trans_lt hK,fun _ _ _ _ =>
      by simpa using hK.le⟩
  | var i =>
    exact ⟨1,by decide,fun _ _ _ hx => by simpa using hx i⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨K,hK,h⟩ := h₁
    obtain ⟨L,hL,h'⟩ := h₂
    refine ⟨K+L,by positivity,fun H hH x hx => ?_⟩
    rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h H hH x hx) (h' H hH x hx))
  | mul _ _ h₁ h₂ =>
    obtain ⟨K,hK,h⟩ := h₁
    obtain ⟨L,hL,h'⟩ := h₂
    refine ⟨K*L,by positivity,fun H hH x hx => ?_⟩
    dsimp only
    rw [abs_mul,Nat.cast_mul,pow_add,mul_mul_mul_comm (K:ℝ) L]
    exact mul_le_mul (h H hH x hx) (h' H hH x hx) (abs_nonneg _)
      ((abs_nonneg _).trans (h H hH x hx))
  | mono _ h h₁ =>
    obtain ⟨K,hK,h'⟩ := h₁
    exact ⟨K,hK,fun H hH x hx => (h' H hH x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH h) (by positivity))⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.ratPoint (hx : E396WHeight w D H x) : e396_ratPoint x :=
  fun i => (hx.den i).rational (pow_pos hx.posD _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.zero (hD : 0 < D) (hH : 0 < H) :
    E396WHeight w D H 0 :=
  ⟨hD,hH,fun _ => e396_clear.zero _,fun _ => by simp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.mono (hx : E396WHeight w D H x) (hE : 0 < E)
    (hDE : D ∣ E) (hHB : H ≤ B) : E396WHeight w E B x :=
  ⟨hE,hx.posH.trans_le hHB,fun i => (hx.den i).mono (pow_dvd_pow_of_dvd hDE _),
    fun i => (hx.size i).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hHB) _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.pair_common (hx : E396WHeight w D H x)
    (hy : E396WHeight v D H y) :
    E396WHeight (Sum.elim w v) D H (Sum.elim x y) :=
  ⟨hx.posD,hx.posH,by rintro (i|j); exact hx.den i; exact hy.den j,
    by rintro (i|j); exact hx.size i; exact hy.size j⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.pair (hx : E396WHeight w D H x)
    (hy : E396WHeight v E B y) :
    E396WHeight (Sum.elim w v) (D*E) (max H B) (Sum.elim x y) :=
  (hx.mono (Nat.mul_pos hx.posD hy.posD) (dvd_mul_right _ _) (le_max_left _ _)).pair_common
    (hy.mono (Nat.mul_pos hx.posD hy.posD) (dvd_mul_left _ _) (le_max_right _ _))

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.numerators (hx : E396WHeight w D H x) (hw : ∀ i, w i ≤ d) :
    ∃ z : ι → ℤ, ∀ i, (z i : ℝ) = (D:ℝ)^d * x i ∧ |z i| ≤ ((D:ℤ)*H)^d := by
  have hh (i : ι) : e396_clear (D^d) (x i) := (hx.den i).mono (pow_dvd_pow _ (hw i))
  have hs (i : ι) : |x i| ≤ ((H^d:ℕ):ℝ) := by
    refine (hx.size i).trans ?_
    exact_mod_cast Nat.pow_le_pow_right hx.posH (hw i)
  choose z hz hb using fun i => (hh i).numerator (hs i)
  exact ⟨z,fun i => ⟨by simpa using hz i,by simpa [mul_pow] using hb i⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.height (hf : E396RPoly w d f) (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ) (x : ι → ℝ), E396WHeight w D H x →
      e396_clear ((K*D)^d) (f x) ∧ |f x| ≤ ((K*H:ℕ):ℝ)^d := by
  obtain ⟨A,hA,h⟩ := hf.den
  obtain ⟨B,hB,hs⟩ := hf.arch
  refine ⟨A*B,by positivity,fun D H x hx => ⟨?_,?_⟩⟩
  · rw [mul_pow]
    exact (h D x hx.den).mono (mul_dvd_mul
      ((dvd_mul_right A B).trans (dvd_pow_self _ hd.ne')) dvd_rfl)
  · have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hx.posH
    refine (hs H hh x hx.size).trans ?_
    rw [Nat.cast_mul,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Nat.le_mul_of_pos_left B hA).trans (Nat.le_self_pow hd.ne' _)

                                                               
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.height [Fintype κ] {F : (ι → ℝ) → κ → ℝ} (hf : E396WMap true w v F)
    (hv : ∀ i, 0 < v i) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ) (x : ι → ℝ), E396WHeight w D H x →
      E396WHeight v (K*D) (K*H) (F x) := by
  choose L hL h using fun i => (hf i).height (hv i)
  let K := ∏ i, L i
  have hK : 0 < K := prod_pos fun i _ => hL i
  have hLK (i : κ) : L i ∣ K := dvd_prod_of_mem L (mem_univ i)
  refine ⟨K,hK,fun D H x hx =>
    ⟨Nat.mul_pos hK hx.posD,Nat.mul_pos hK hx.posH,fun i => ?_,fun i => ?_⟩⟩
  · exact (h i D H x hx).1.mono (pow_dvd_pow_of_dvd (mul_dvd_mul (hLK i) dvd_rfl) _)
  · exact (h i D H x hx).2.trans (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.mul_le_mul_right H (Nat.le_of_dvd hK (hLK i))) _)
end

                
section
open Finset Filter Polynomial

section

variable {f : ℝ → ℝ} {D p r : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.fwd_period (h : ∀ n : ℕ, e396_clear D (f ((n:ℝ)+p) - f n))
    (j n : ℕ) : e396_clear D ((fwdDiff 1)^[j] f ((n:ℝ)+p) - (fwdDiff 1)^[j] f n) := by
  induction j generalizing n with
  | zero => exact h _
  | succ j ih =>
    rw [Function.iterate_succ_apply',fwdDiff,fwdDiff,add_right_comm (n:ℝ),sub_sub_sub_comm]
    simpa only [Nat.cast_add,Nat.cast_one] using (ih (n+1)).sub (ih n)

                                                                            
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.period_coeff {P : ℝ[X]} (hr : 0 < r) (hd : P.natDegree ≤ r)
    (h : ∀ n : ℕ, e396_clear D (P.eval ((n:ℝ)+p) - P.eval (n:ℝ))) :
    e396_clear (D*r.factorial*p) (P.coeff r) := by
  have he (t : ℝ) : (fwdDiff 1)^[r] P.eval t = P.coeff r * r.factorial := by
    rcases hd.eq_or_lt with h'|h'
    · subst r
      rw [P.fwdDiff_iter_degree_eq_factorial,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]
      rfl
    · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h',Pi.zero_apply,
        coeff_eq_zero_of_natDegree_lt h',zero_mul]
  let F := (fwdDiff 1)^[r-1] P.eval
  have hs (t : ℝ) : F (t+1) - F t = P.coeff r * r.factorial := by
    change fwdDiff 1 F t = _
    unfold F
    rw [← Function.iterate_succ_apply' (fwdDiff 1) (r-1) P.eval,show (r-1).succ = r by omega,he]
  have ht (m : ℕ) : F m - F 0 = m * (P.coeff r * r.factorial) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← ih,← hs m]
      ring
  have hF : e396_clear D (F p - F 0) := by
    simpa only [Nat.cast_zero,zero_add] using e396_clear.fwd_period (f:=P.eval) h (r-1) 0
  obtain ⟨z,hz⟩ := hF
  exact ⟨z,by rw [hz,ht]; push_cast; ring⟩

end
end
