import Conjectures.BenGreen.OrchardDensity.Proof06C

noncomputable section
section
section SourceFiniteUniform
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def AllMeans (f : Index → ℝ) (c : ℝ) : Prop :=
  Homogeneous f c ∧ ∀ k : ℕ, 0 < k → ∃ d : ℝ,
    RectMean (fun p => |rectShift f k p - c|) d
variable {f g : Index → ℝ} {a b ε : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem UniformError.rect (h : UniformError f g ε) (u v : Bool) (i j : ℕ) :
    |rectangle f u v i j - rectangle g u v i j| ≤ ε := by
  have he := (abs_nonneg _).trans (h (0,0))
  rcases i.eq_zero_or_pos with rfl | hi
  · simpa [rectangle] using he
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa [rectangle] using he
  unfold rectangle
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  apply expect_le (nonempty_range_iff.mpr hj.ne')
  intro y _
  rw [← expect_sub_distrib]
  apply (abs_expect_le _ _).trans
  exact expect_le (nonempty_range_iff.mpr hi.ne') fun _ _ => h _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem UniformError.shifted (h : UniformError f g ε) (k : ℕ) (p : Index) :
    |rectShift f k p - rectShift g k p| ≤ ε :=
  UniformError.rect (f := fun q => f (q+p)) (g := fun q => g (q+p))
    (fun q => h (q+p)) _ _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem UniformError.deviation (h : UniformError f g ε) (k : ℕ) (hc : |a-b| ≤ ε) :
    UniformError (fun p => |rectShift f k p - a|) (fun p => |rectShift g k p - b|) (2*ε) := by
  intro p
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h.shifted _ _) hc)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.diagonal (h : RectMean f a) :
    Tendsto (fun n => rectangle f true true n n) U (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  obtain ⟨m,hm⟩ := h true true t ht
  filter_upwards [(eventually_ge_atTop m).filter_mono U_le] with n hn
  rw [Real.dist_eq]
  exact hm _ hn _ hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem RectMean.le (h : RectMean f a) (k : RectMean g b) (hfg : ∀ p, f p ≤ g p) : a ≤ b := by
  apply le_of_tendsto_of_tendsto' h.diagonal k.diagonal
  intro n
  exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => hfg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem UniformError.mean (h : UniformError f g ε) (hf : RectMean f a) (hg : RectMean g b) :
    |a-b| ≤ ε :=
  le_of_tendsto' (hf.diagonal.sub hg.diagonal).abs fun _ => h.rect _ _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem means_closed (h : ∀ ε : ℝ, 0 < ε → ∃ g b, UniformError f g ε ∧ RectMean g b) :
    ∃ a : ℝ, RectMean f a := by
  let v := fun n => rectangle f true true n n
  have hv : Tendsto v U (𝓝 (limit v)) := by
    obtain ⟨g,b,he,hg⟩ := h _ one_pos
    apply limit_bounded (M := |b| + 2)
    filter_upwards [Metric.tendsto_nhds.mp hg.diagonal _ one_pos] with n hn
    rw [Real.dist_eq] at hn
    have hh := he.rect true true n n
    unfold v
    exact (abs_sum_bound _ _).trans (by
      linarith only [hh,hn,abs_sub_le (rectangle f true true n n) (rectangle g true true n n) b])
  refine ⟨limit v,?_⟩
  intro u w t ht
  obtain ⟨g,b,he,hg⟩ := h (t/4) (by positivity)
  have hc : |limit v - b| ≤ t/4 :=
    le_of_tendsto' (hv.sub hg.diagonal).abs fun _ => he.rect _ _ _ _
  obtain ⟨m,hm⟩ := hg u w (t/4) (by positivity)
  refine ⟨m,fun i hi j hj => ?_⟩
  rw [abs_sub_comm] at hc
  apply lt_of_le_of_lt (abs_sub_le _ b _)
  apply lt_of_le_of_lt (add_le_add (abs_sub_le _ (rectangle g u w i j) _) hc)
  linarith only [ht, he.rect u w i j, hm _ hi _ hj]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniform_homogeneous (h : ∀ ε : ℝ, 0 < ε → ∃ g b, UniformError f g ε ∧ AllMeans g b) :
    ∃ a : ℝ, Homogeneous f a := by
  obtain ⟨a,ha⟩ := means_closed (f := f) fun t ht => by
    obtain ⟨g,b,he,hg⟩ := h t ht
    exact ⟨g,b,he,hg.1.1⟩
  have hall (k : ℕ) (hk : 0 < k) : ∃ d, RectMean (fun p => |rectShift f k p - a|) d := by
    apply means_closed
    intro t ht
    obtain ⟨g,b,he,hg⟩ := h _ (half_pos ht)
    obtain ⟨d,hd⟩ := hg.2 k hk
    have hh := he.deviation k (he.mean ha hg.1.1)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    exact ⟨_,_,hh,hd⟩
  refine ⟨a,ha,?_⟩
  intro t ht
  obtain ⟨g,b,he,hg⟩ := h (t/4) (by positivity)
  obtain ⟨k,hk,d,hd,hm⟩ := hg.1.2 _ (half_pos ht)
  obtain ⟨c,hc⟩ := hall k hk
  refine ⟨k,hk,c,?_,hc⟩
  have hh := (he.deviation k (he.mean ha hg.1.1)).mean hc hm
  exact lt_of_le_of_lt (abs_sum_bound _ d) (by linarith only [hd,hh])
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteUniform
section SourceFiniteTests
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Arrays
open TopologicalSpace
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    {T : Plane Ω}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Prediction.all_means {f g : Values Ω} {M : ℝ} (h : Prediction T f g M) :
    Typical (fun r => AllMeans (T.field r f) (here r g)) := by
  choose D hD using fun k => predict T (h.deviation_bound k)
  apply (h.homogeneous.and (h.field_const.and (Typical.nat (fun k => (hD k).rectangular)))).mono
  rintro r ⟨hr,hc,hs⟩
  refine ⟨hr,?_⟩
  rintro (_|k) hk
  · omega
  · exact ⟨_,by rw [← funext (h.deviation_eq hc k)]; exact hs k⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Supported (f : Index → ℝ) : Prop :=
  ∃ c : ℝ, Homogeneous f c ∧ ∀ p : Index, 0 < f p → 0 < c
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] (T) (A : Mask Ω) (v : ∀ n, Ω n → K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def testValues (A : Mask Ω) (v : ∀ n, Ω n → K) (f : K → ℝ) : Values Ω :=
  fun n x => if A n x then f (v n x) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testBound (f : C(K,ℝ)) : Bounded (testValues A v f) ‖f‖ := by
  intro n x
  unfold testValues
  split
  · exact f.norm_coe_le_norm _
  · rw [abs_zero]
    exact norm_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testClose {f g : C(K,ℝ)} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ k, |f k - g k| ≤ ε)
    (r : Root Ω) : UniformError (T.field r (testValues A v f)) (T.field r (testValues A v g)) ε := by
  intro p
  let s := move (T.translate p) r
  apply le_of_tendsto (((testBound A v f).sample_limit s).sub ((testBound A v g).sample_limit s)).abs
  filter_upwards with n
  unfold sample testValues
  split
  · exact h _
  · rwa [sub_zero,abs_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
theorem testMono {f g : C(K,ℝ)} (h : ∀ k, f k ≤ g k) (r : Root Ω) (p : Index) :
    T.field r (testValues A v f) p ≤ T.field r (testValues A v g) p := by
  let s := move (T.translate p) r
  apply le_of_tendsto_of_tendsto' ((testBound A v f).sample_limit s)
    ((testBound A v g).sample_limit s)
  intro n
  unfold sample testValues
  split
  · exact h _
  · exact le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lowerTest (f : C(K,ℝ)) (j : ℕ) : C(K,ℝ) :=
  ⟨fun x => max (f x - dyad j) 0, (f.continuous.sub continuous_const).max continuous_const⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [T2Space K] [SecondCountableTopology K] in
theorem positive_test (f : C(K,ℝ)) (j : ℕ) :
    Typical (fun r => Supported (T.field r (testValues A v (lowerTest f j)))) := by
  obtain ⟨g,hg⟩ := predict T (testBound A v (lowerTest f j))
  have hh (n) (x : Ω n) : 0 ≤ testValues A v (lowerTest f j) n x := by
    unfold testValues
    split
    · exact le_max_right _ _
    · exact le_rfl
  exact (hg.positive_density hh).mono fun _ hr => ⟨_,hr⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_tests :
    Typical (fun r => ∀ f : C(K,ℝ), ∃ c : ℝ, Homogeneous (T.field r (testValues A v f)) c ∧
      ((∀ k, 0 ≤ f k) → ∀ p, 0 < T.field r (testValues A v f) p → 0 < c)) := by
  let d := denseSeq C(K,ℝ)
  choose g hg using fun i => predict T (testBound A v (d i))
  have hh := Typical.nat (fun i => (hg i).all_means)
  have hc := Typical.nat (fun i => Typical.nat (fun j => positive_test T A v (d i) j))
  apply (hh.and hc).mono
  rintro r ⟨hr,hs⟩ f
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ i, ∀ k, |f k - d i k| ≤ ε := by
    obtain ⟨i,hi⟩ := (denseRange_denseSeq C(K,ℝ)).exists_dist_lt f hε
    refine ⟨i,fun k => ?_⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist _).trans hi.le
  obtain ⟨c,hm⟩ := uniform_homogeneous (f := T.field r (testValues A v f)) fun ε hε => by
    obtain ⟨i,hi⟩ := approx ε hε
    exact ⟨_,_,testClose T A v hε.le hi r,hr i⟩
  refine ⟨c,hm,?_⟩
  intro hf p hp
  obtain ⟨j,hj⟩ := ((tendsto_order.mp dyad_zero).2 _ (half_pos hp)).exists
  obtain ⟨i,hi⟩ := approx _ (dyad_pos j)
  let a := lowerTest (d i) j
  have ha (k) : a k ≤ f k := by
    have hlow : d i k - dyad j ≤ f k := by
      have := (abs_le.mp (hi k)).1
      linarith only [this]
    exact max_le hlow (hf k)
  have he (k) : |f k - a k| ≤ 2*dyad j := by
    rw [abs_of_nonneg (sub_nonneg.mpr (ha k))]
    have h' : d i k - dyad j ≤ a k := le_max_left _ _
    linarith only [h',(abs_le.mp (hi k)).2]
  have hw := (abs_le.mp (testClose T A v (by have := dyad_pos j; positivity) he r p)).2
  obtain ⟨b,hb,hb'⟩ := hs i j
  apply lt_of_lt_of_le (hb' p ?_) (hb.1.le hm.1 (testMono T A v ha r))
  change 0 < T.field r (testValues A v a) p
  linarith only [hw,hj]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def TestedField {V : Type*} [TopologicalSpace V] (T : Plane Ω) (A : Mask Ω)
    (v : ∀ n, Ω n → V) (r : Root Ω) : Prop :=
  ∀ f : V → ℝ, Continuous f → ∃ c : ℝ, Homogeneous (T.field r (testValues A v f)) c ∧
    ((∀ k, 0 ≤ f k) → ∀ p, 0 < T.field r (testValues A v f) p → 0 < c)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded_tests {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    [SecondCountableTopology V] (v : ∀ n, Ω n → V)
    {M : ℝ} (hM : 0 < M) (h : ∀ n x, A n x → ‖v n x‖ ≤ M) :
    Typical (TestedField T A v) := by
  let W := Metric.closedBall (0 : V) M
  have : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z : W := ⟨0,Metric.mem_closedBall.mpr ((dist_self _).le.trans hM.le)⟩
  let u := fun n x => if h' : A n x then (⟨v n x,by
    rw [show W = Metric.closedBall (0 : V) M from rfl,Metric.mem_closedBall,dist_zero_right]
    exact h _ _ h'⟩ : W) else z
  apply (continuous_tests T A u).mono
  intro r hr f hf
  let g : C(W,ℝ) := ⟨f ∘ Subtype.val,hf.comp continuous_subtype_val⟩
  have he : testValues A u g = testValues A v f := by
    funext n x
    by_cases hh : A n x
    · simp only [testValues,u,hh,if_true,dif_pos]
      rfl
    · simp only [testValues,hh,if_false]
  obtain ⟨c,hc,hp⟩ := hr g
  rw [he] at hc hp
  exact ⟨c,hc,fun hnn => hp (fun x => hnn x.val)⟩
end Arrays
end OrchardTriple.FiniteRank
end
end SourceFiniteTests
section SourceFiniteMeasured
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Kind := Option (Fin 3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Bundle (d : ℕ) := Fin 3 → (Fin d → ℝ) × (Fin 3 → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Assignment (d : ℕ) := B.Node → Fin 3 → Fin d → ℝ
variable (D : S.Data) {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sees : Kind → B.Node → Prop
  | none, p => B.chosen D p
  | some i, p => B.live D (B.atRole p i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bundle (v : B.Assignment d) (p : B.Node) : Bundle d :=
  fun i => if B.live D (B.atRole p i) then (v p i,B.attr D p i) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def readBundle (v : B.Decoration d) := B.bundle D (fun p i => v (B.atRole p i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def readValues (v : B.Decoration d) (k : Kind) (f : Bundle d → ℝ) : Index → ℝ :=
  B.cells fun p => if B.sees D k p then f (B.readBundle D v p) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Measured (v : B.Decoration d) : Prop where
  bounded : ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ j, |v l j| ≤ K
  law : ∀ k : Kind, ∀ f : Bundle d → ℝ, Continuous f →
    ∃ c : ℝ, Homogeneous (B.readValues D v k f) c ∧
      ((∀ x, 0 ≤ f x) → ∀ p, B.sees D k p → 0 < f (B.readBundle D v p) → 0 < c)
variable {B D}
namespace Physical
variable (P : B.Physical D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def project {d : ℕ} (x : (Fin d → ℝ) × (Fin 3 → ℝ)) : Feature d :=
  (x.1,x.2 0,(P.A ((mesh L a)⁻¹ • (x.2 1,x.2 2))).1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem project_continuous : Continuous (P.project (d := d)) := by
  unfold project
  fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem project_eq {p : B.Node} {r : Fin 3} (v : B.Decoration d)
    (h : B.live D (B.atRole p r)) :
    P.project (B.readBundle D v p r) = P.feature v (B.atRole p r) := by
  unfold readBundle bundle
  rw [if_pos h]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem live_eq (v : B.Decoration d) (r : Fin 3) (f : Feature d → ℝ) :
    P.liveField v r f = B.readValues D v (some r) (fun x => f (P.project (x r))) := by
  unfold liveField readValues
  congr 1
  funext p
  rw [sees]
  split
  · exact congrArg f (P.project_eq v (by assumption)).symm
  · rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mark_eq (v : B.Decoration d) (f : (Fin 3 → Feature d) → ℝ) :
    P.markedField v f = B.readValues D v none (fun x => f (P.project ∘ x)) := by
  unfold markedField readValues
  congr 1
  funext p
  rw [sees]
  split
  · rename_i h
    exact congrArg f (funext fun i => (P.project_eq v (P.good.chosen_live h i)).symm)
  · rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem measured {v : B.Decoration d} (h : B.Measured D v) : P.Generic v := by
  refine ⟨h.bounded,?_,?_⟩
  · intro r f hf
    let g := fun x : Bundle d => f (P.project (x r))
    have hg : Continuous g := hf.comp (P.project_continuous.comp (continuous_apply r))
    obtain ⟨c,hc,he⟩ := h.law (some r) g hg
    refine ⟨c,by rw [P.live_eq]; exact hc,?_⟩
    intro hn l hr hl hp
    let p := (B.rep l).1
    have hh : B.atRole p r = l := by
      rw [← hr]
      exact B.carrier_rep l
    have ha : B.live D (B.atRole p r) := by rwa [hh]
    apply he (fun x => hn _) p ha
    unfold g
    rwa [P.project_eq _ ha,hh]
  · intro f hf
    let g := fun x : Bundle d => f (P.project ∘ x)
    have hg : Continuous g := hf.comp (continuous_pi fun i =>
      P.project_continuous.comp (continuous_apply i))
    obtain ⟨c,hc,he⟩ := h.law none g hg
    refine ⟨c,by rw [P.mark_eq]; exact hc,?_⟩
    intro hn p hp hv
    have hh : P.project ∘ B.readBundle D v p = P.feature v ∘ B.atRole p :=
      funext fun i => P.project_eq v (P.good.chosen_live hp i)
    apply he (fun x => hn _) p hp
    unfold g
    rwa [hh]
end Physical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Good.bundle_bound (h : B.Good D)
    {K : ℝ} (hK : 0 < K) {v : B.Assignment d} (hv : ∀ p i j, |v p i j| ≤ K)
    (p : B.Node) : ‖B.bundle D v p‖ ≤ K+L+1/Patches.threshold L δ := by
  let c := K+L+1/Patches.threshold L δ
  have ht := S.threshold_pos
  have hL := (S.patch 0).L_pos
  have hc : 0 ≤ c := by unfold c; positivity
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  rw [bundle]
  split
  · rename_i hi
    have hh := h.live_bound hi
    rw [Prod.norm_def]
    apply max_le
    · apply (pi_norm_le_iff_of_nonneg hc).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact (hv _ _ _).trans (by unfold c; linarith [show 0 < 1 / Patches.threshold L δ by positivity])
    · apply (pi_norm_le_iff_of_nonneg hc).mpr
      intro j
      rw [Real.norm_eq_abs]
      change |B.attr D p i j| ≤ c
      fin_cases j
      · exact (B.slope_bound _).trans (by unfold c; linarith [show 0 < 1 / Patches.threshold L δ by positivity])
      · change |B.wx D (B.atRole p i)| ≤ c
        unfold c
        linarith only [hh,hK,hL,abs_nonneg (B.wy D (B.atRole p i))]
      · change |B.wy D (B.atRole p i)| ≤ c
        unfold c
        linarith only [hh,hK,hL,abs_nonneg (B.wx D (B.atRole p i))]
  · rw [norm_zero]
    exact hc
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteMeasured
section SourceFiniteRead
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d J : ℕ} {V : ℕ → B.Assignment d} {v : B'.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lookup (B : Rooted S) (x : Index) : B.Node :=
  if h : S.active (S.atIndex B.root x) then ⟨x,h⟩ else B.center
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def windowMask (B : Rooted S) (D : S.Data) (J : ℕ) (k : Kind) : Mask (Window.Cells J) :=
  fun n x => S.active (S.atIndex B.root (Window.decode J n x)) ∧
    B.sees D k (B.lookup (Window.decode J n x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def windowData (B : Rooted S) (D : S.Data) {d : ℕ} (J : ℕ) (V : ℕ → B.Assignment d) :
    ∀ n, Window.Cells J n → Bundle d :=
  fun n x => B.bundle D (V n) (B.lookup (Window.decode J n x))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Recorded (B : Rooted S) (D : S.Data) {d : ℕ} (J : ℕ) (V : ℕ → B.Assignment d)
    (r : Root (Window.Cells J)) : Prop :=
  ∀ k : Kind, TestedField (Window.plane J) (B.windowMask D J k) (B.windowData D J V) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Good.recorded (h : B.Good D) (J : ℕ)
    {K : ℝ} (hK : 0 < K) (hv : ∀ n p i j, |V n p i j| ≤ K) :
    Typical (B.Recorded D J V) := by
  apply Typical.all
  intro k
  apply bounded_tests _ _ _ (M := K+L+1/Patches.threshold L δ)
  · have := S.threshold_pos
    have := (S.patch 0).L_pos
    positivity
  · intro n x _
    exact h.bundle_bound hK (hv n) _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Transfers (B B' : Rooted S) (D : S.Data) {d : ℕ} (q : ℕ → Index)
    (V : ℕ → B.Assignment d) (v : B'.Decoration d) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => V n (B.copyNode q p n) i) U (𝓝 (v (B'.atRole p i)))
namespace Transport
variable (H : Transport B B' G q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_sees (k : Kind) (p : B'.Node) :
    ∀ᶠ n in U, B.sees D k (B.copyNode q p n) ↔ B'.sees D k p := by
  have he : B'.sees D k p ↔ ∀ᶠ n in U, B.sees D k (B.copyNode q p n) := by
    cases k with
    | none => exact H.copy_chosen _
    | some i => exact H.copy_live _ _
  rw [he]
  exact eventual_truth _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_bundle (h : Transfers B B' D q V v) (p : B'.Node) :
    Tendsto (fun n => B.bundle D (V n) (B.copyNode q p n)) U
      (𝓝 (B'.readBundle D v p)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he := H.copy_sees (some i) p
  unfold readBundle bundle
  by_cases hi : B'.live D (B'.atRole p i)
  · rw [if_pos hi]
    have ha : Tendsto (fun n => B.attr D (B.copyNode q p n) i) U
        (𝓝 (B'.attr D p i)) := tendsto_pi_nhds.mpr (fun c => H.copy_attr p i c)
    apply ((h p i hi).prodMk_nhds ha).congr'
    filter_upwards [he] with n hn
    rw [if_pos (show B.live D _ from hn.mpr hi)]
  · rw [if_neg hi]
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    rw [if_neg (show ¬ B.live D _ from mt hn.mp hi)]
variable {r : Root (Window.Cells J)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_eq (H : Transport B B' G (Window.centers J r))
    (h : Transfers B B' D (Window.centers J r) V v) (hi : Window.Interior J r)
    (k : Kind) {f : Bundle d → ℝ} (hf : Continuous f) :
    (Window.plane J).field r (testValues (B.windowMask D J k) (B.windowData D J V) f)
      = B'.readValues D v k f := by
  funext x
  let s := move ((Window.plane J).translate x) r
  let g := testValues (B.windowMask D J k) (B.windowData D J V) f
  have he : ∀ᶠ n in U, Window.decode J n (s n) = Window.centers J r n + x :=
    Window.shift J hi x
  suffices Tendsto (sample s g) U (𝓝 (B'.readValues D v k f x)) from this.limUnder_eq
  by_cases hx : S.active (S.atIndex B'.root x)
  · let p : B'.Node := ⟨x,hx⟩
    have hp : ∀ᶠ n in U, S.active (S.atIndex B.root (Window.centers J r n + x)) :=
      (H.active x).mp hx
    have hh := H.copy_sees k p
    have hw := (hf.tendsto _).comp (H.copy_bundle h p)
    have hc : B'.readValues D v k f x =
        if B'.sees D k p then f (B'.readBundle D v p) else 0 := B'.cells_node _ p
    rw [hc]
    by_cases hk : B'.sees D k p
    · rw [if_pos hk]
      apply hw.congr'
      filter_upwards [he,hp,hh] with n hn ha hb
      unfold sample g testValues windowMask windowData
      rw [hn,if_pos (show S.active _ ∧ B.sees D k (B.lookup (Window.centers J r n + x))
        from ⟨ha,hb.mpr hk⟩)]
      rfl
    · rw [if_neg hk]
      apply tendsto_const_nhds.congr'
      filter_upwards [he,hh] with n hn hb
      unfold sample g testValues windowMask
      rw [hn,if_neg (fun h => hk (hb.mp h.2))]
  · have hz : B'.readValues D v k f x = 0 := by rw [readValues,cells,dif_neg hx]
    rw [hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [he,H.inactive hx] with n hn ha
    unfold sample g testValues windowMask
    rw [hn,if_neg (fun h => ha h.1)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem measured (H : Transport B B' G (Window.centers J r))
    (h : Transfers B B' D (Window.centers J r) V v) (hi : Window.Interior J r)
    (ht : B.Recorded D J V r)
    (hb : ∃ K : ℝ, 0 < K ∧ ∀ l, ∀ j, |v l j| ≤ K) :
    B'.Measured D v := by
  refine ⟨hb,?_⟩
  intro k f hf
  obtain ⟨c,hc,he⟩ := ht k f hf
  rw [H.field_eq h hi k hf] at hc he
  refine ⟨c,hc,?_⟩
  intro hnn p hp hf'
  apply he hnn p
  rwa [readValues,B'.cells_node,if_pos hp]
end Transport
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteRead
end
section
section SourceFiniteInitial
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure ListData (G : Schedule D.tests) (B : Rooted S) {d : ℕ} (v : B.Decoration d) :
    Prop where
  root : Admissible G B
  measured : B.Measured D v
  redraws : B.Redraws D v
  spans : B.Spans D v
  one : ∃ j, ∀ l, B.live D l → v l j = 1
  slope : ∃ j, ∀ l, B.live D l → v l j = B.slope l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def firstPair (B : Rooted S) : B.Decoration 2 := fun l => ![1,B.slope l]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem firstPair_bound (B : Rooted S) (l : B.Carrier) (j : Fin 2) :
    |B.firstPair l j| ≤ L := by
  fin_cases j
  · exact abs_one.le.trans (S.patch 0).one_le
  · exact B.slope_bound _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem firstPair_redraws (B : Rooted S) (D : S.Data) : B.Redraws D B.firstPair := by
  intro p _ j
  fin_cases j
  · exact redraw_iff.mp (redraw_one B.atRole B.slope) p
  · exact redraw_iff.mp (redraw_slope B.atRole B.slope) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Admissible.firstPair_spans (h : Admissible G B) :
    B.Spans D B.firstPair := by
  intro θ hh
  let m := fun i => B.slope (B.atRole B.center i)
  have he (i) : θ 0 + m i * θ 1 = 0 := by
    have hu := hh _ (h.rich.good.chosen_live h.chosen i)
    simpa [firstPair, Fin.sum_univ_two, m] using hu
  have hn : m 0 ≠ m 1 := by
    have hs : a ≤ |m 0 - m 1| := B.cross (i := (B.center,0)) (j := (B.center,1)) (show (0:Fin 3) ≠ 1 by decide)
    exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le hs))
  have hz : θ 1 = 0 := by
    by_contra ht
    exact hn (mul_right_cancel₀ ht (by linarith only [he 0,he 1]))
  funext i
  fin_cases i
  · simpa [hz] using he 0
  · exact hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Admissible.many (h : Admissible G B) :
    ∃ E, Window.Populous 1 E ∧
      ∀ n, ∀ p ∈ E n, observed S.plane B.root D.markedCells p := by
  let A := observed S.plane B.root D.markedCells
  obtain ⟨c,hc,hm⟩ := h.rich.density
  refine ⟨fun n => votes A n n, ⟨.of_forall fun n => ?_,c/2,half_pos hc,?_⟩,
    fun _ _ hp => (mem_votes.mp hp).2⟩
  · rw [one_mul]
    exact fun _ hp => corner_subset _ (mem_votes.mp hp).1
  · filter_upwards [(RectMean.votes_near hm.1 (half_pos hc)).filter_mono U_le] with n hn
    rw [sub_half] at hn
    exact hn.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_list (G : Schedule D.tests) :
    ∃ B : Rooted S, ListData G B B.firstPair := by
  obtain ⟨B,h⟩ := admissible_exists G
  let V : ℕ → B.Assignment 2 := fun _ p i => B.firstPair (B.atRole p i)
  obtain ⟨E,hE,hm⟩ := h.many
  have hu := h.rich.good.recorded (V := V) 1 (S.patch 0).L_pos
    (fun _ _ _ _ => B.firstPair_bound _ _)
  obtain ⟨r,⟨ht,hr⟩,hi,he⟩ := hE.select ((h.transport 1).and hu)
  obtain ⟨B',H⟩ := ht hi (he.mono fun n => hm n _)
  have hv : Transfers B B' D (Window.centers 1 r) V B'.firstPair := by
    intro p i _
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact tendsto_const_nhds
    · exact H.copy_slope p i
  exact ⟨B',H.target,H.measured hv hi hr ⟨L,(S.patch 0).L_pos,B'.firstPair_bound⟩,
    B'.firstPair_redraws D,H.target.firstPair_spans,⟨0,fun _ _ => rfl⟩,⟨1,fun _ _ => rfl⟩⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteInitial
section SourceFiniteBadRoots
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d J t : ℕ} {v : B.Decoration d} {C ε : ℝ} {E : ℕ → Set Index}
    {z : ℕ → B.Node → Fin 3 → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem GoodNear.weaken {x y : Index} {s k : ℕ} {w : B.Node → Fin 3 → ℝ} {a b : ℝ}
    (h : B.GoodNear D w x s a) (hxy : y ∈ box x k) (hst : t+k ≤ s) (hab : a ≤ b) :
    B.GoodNear D w y t b := by
  have he : box y t ⊆ box x s := fun _ hp => box_mono hst (mem_box_add hp hxy)
  exact ⟨fun p hp hc => (h.1 p (he hp) hc).trans hab,
    fun p u hp hu i hi hl => (h.2 p u (he hp) (he hu) i hi hl).trans hab⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem FitsNear.reduce {x y : Index} {k : ℕ} {w : B.Node → Fin 3 → ℝ}
    (h : B.FitsNear D v C w y (t+k) ε) (hxy : y ∈ box x k) :
    B.FitsNear D v C w x t ε := by
  obtain ⟨θ,hθ,hh⟩ := h
  exact ⟨θ,hθ,fun p hp => hh p (mem_box_add hp (mem_box_comm.mp hxy))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trials (E : ℕ → Set Index) (D : S.Data) (v : B.Decoration d) (C : ℝ)
    (z : ℕ → B.Node → Fin 3 → ℝ) (J t : ℕ) (ε : ℝ) (n : ℕ) :=
  (box (0,0) (J*n)).filter fun q => q ∈ E n ∧ ¬ B.FitsNear D v C (z n) q t ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trials_many (h : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in U,
      η*(n:ℝ)^2 ≤ (trials E D v C z J t ε n).card := by
  unfold MostCenters at h
  push Not at h
  obtain ⟨η,hη,hh⟩ := h
  refine ⟨η,hη,?_⟩
  exact hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_candidates (h : B.Rich G)
    (hg : ∀ s : ℕ, ∀ b : ℝ, 0 < b → MostCenters J E (fun n q => B.GoodNear D (z n) q s b))
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ k : ℕ, ∃ s : ℕ → ℕ, Tendsto s U atTop ∧ ∃ F : ℕ → Finset Index,
      Window.Populous J F ∧ ∀ n, ∀ x ∈ F n,
        (¬ B.FitsNear D v C (z n) x t ε) ∧ B.GoodNear D (z n) x (s n) (dyad (s n)) ∧
        ∃ y ∈ box x k, observed S.plane B.root D.markedCells y := by
  obtain ⟨η,hη,hh⟩ := trials_many hf
  let A := observed S.plane B.root D.markedCells
  let f := fun x => gate (A x)
  obtain ⟨c,hc,hm⟩ := h.density
  have ht : 0 < η/4 := by positivity
  obtain ⟨k,hk⟩ := Window.few_miss J hm hc ht
  let W := fun n => (box (0,0) (J*n)).filter (Window.Miss f k)
  let V := fun j n => (box (0,0) (J*n)).filter fun q =>
    q ∈ E n ∧ ¬ B.GoodNear D (z n) q j (dyad j)
  have he (j) : ∀ᶠ n in U, ((V j n).card:ℝ) < η/4*(n:ℝ)^2 :=
    hg j _ (dyad_pos j) _ ht
  obtain ⟨s,hs,hv⟩ := slow _ he
  let R := trials E D v C z J t ε
  let F := fun n => R n \ (V (s n) n ∪ W n)
  refine ⟨k,s,hs,F,⟨?_,η/2,half_pos hη,?_⟩,?_⟩
  · exact .of_forall fun _ _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).1
  · filter_upwards [hh,hk,hv] with n hn hw hv'
    have hcard : (R n).card ≤ (F n).card + ((V (s n) n).card + (W n).card) := by
      apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
      exact (card_le_card (show R n ⊆ F n ∪ (V (s n) n ∪ W n) from by
        intro x hx
        by_cases hp : x ∈ V (s n) n ∪ W n
        · exact mem_union_right _ hp
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hp⟩))).trans (card_union_le _ _)
    have hle := Nat.cast_le (α := ℝ) |>.mpr hcard
    push_cast at hle
    change ((W n).card:ℝ) ≤ _ at hw
    change η * (n:ℝ)^2 ≤ (R n).card at hn
    linarith only [hle,hw,hn,hv' (s n) le_rfl]
  · intro n x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hi,ha,hf'⟩ := mem_filter.mp hx
    refine ⟨hf',?_,?_⟩
    · exact by_contra fun hp => hb (mem_union_left _ (mem_filter.mpr ⟨hi,ha,hp⟩))
    · have hmiss : ¬ Window.Miss f k x :=
        fun hp => hb (mem_union_right _ (mem_filter.mpr ⟨hi,hp⟩))
      unfold Window.Miss at hmiss
      push Not at hmiss
      obtain ⟨y,hy,hh⟩ := hmiss
      refine ⟨x+y,box_shift _ hy,?_⟩
      by_contra he
      exact hh.ne' (gate_of_not he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Nearby (B : Rooted S) (D : S.Data) (F : ℕ → Finset Index) (k n : ℕ) :=
  (F n).biUnion fun x => (box x k).filter (observed S.plane B.root D.markedCells)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearby_populous {F : ℕ → Finset Index} (h : Window.Populous J F) (k : ℕ)
    (he : ∀ n, ∀ x ∈ F n, ∃ y ∈ box x k, observed S.plane B.root D.markedCells y) :
    Window.Populous (J+k) (B.Nearby D F k) := by
  obtain ⟨η,hη,hh⟩ := h.dense
  refine ⟨?_,η/(2*(k:ℝ)+1)^2,by positivity,?_⟩
  · filter_upwards [h.inside,(eventually_ge_atTop 1).filter_mono U_le] with n hn ht
    intro y hy
    obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hy
    apply box_mono _ (mem_box_add (mem_filter.mp hx').1 (hn hx))
    rw [add_mul,add_comm]
    exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ ht)
  · filter_upwards [hh] with n hn
    let V := B.Nearby D F k n
    have hc : (F n).card ≤ V.card * (2*k+1)^2 := by
      have hh : F n ⊆ V.biUnion (fun y => box y k) := by
        intro x hx
        obtain ⟨y,hy,hz⟩ := he n x hx
        exact mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hz⟩⟩,
          mem_box_comm.mp hy⟩
      exact ((card_le_card hh).trans card_biUnion_le).trans (by
        simp only [card_box,sum_const,smul_eq_mul,le_refl])
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hn.trans (by exact_mod_cast hc)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bad_roots (h : B.Rich G)
    (hg : ∀ s : ℕ, ∀ b : ℝ, 0 < b → MostCenters J E (fun n q => B.GoodNear D (z n) q s b))
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ J' t' : ℕ, ∃ F : ℕ → Finset Index,
      Window.Populous J' F ∧ (∀ n, ∀ x ∈ F n, observed S.plane B.root D.markedCells x ∧
        ¬ B.FitsNear D v C (z n) x t' ε) ∧
      ∀ m : ℕ, ∀ b : ℝ, 0 < b → ∀ᶠ n in U, ∀ x ∈ F n, B.GoodNear D (z n) x m b := by
  obtain ⟨k,s,hs,X,hX,hh⟩ := many_candidates h hg hf
  let F := B.Nearby D X k
  refine ⟨J+k,t+k,F,nearby_populous hX k (fun n x hx => (hh n x hx).2.2),?_,?_⟩
  · intro n y hy
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hy
    obtain ⟨hxy,hm⟩ := mem_filter.mp hp
    exact ⟨hm,fun he => (hh n _ hx).1 (he.reduce hxy)⟩
  · intro m b hb
    filter_upwards [hs.eventually (eventually_ge_atTop (m+k)),
      (tendsto_order.mp (dyad_zero.comp hs)).2 _ hb] with n hn hk
    intro y hy
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hy
    exact (hh n _ hx).2.1.weaken (mem_filter.mp hp).1 hn hk.le
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteBadRoots
section SourceFiniteSpanning
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Spans.coefficient (h : B.Spans D v) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : Fin d → ℝ,
      (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C := by
  by_contra! he
  choose θ hb j hj using fun n : ℕ => he ((n:ℝ)+1) (by positivity)
  have hn (n : ℕ) : (n:ℝ)+1 ≤ ‖θ n‖ := by
    exact (hj n).le.trans (norm_le_pi_norm (θ n) (j n))
  have hp (n) : 0 < ‖θ n‖ := lt_of_lt_of_le (by positivity) (hn n)
  let f := fun n => ‖θ n‖⁻¹ • θ n
  have hf (n) : ‖f n‖ = 1 := by
    rw [show f n = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,
      inv_mul_cancel₀ (hp n).ne']
  have hl : Tendsto f U (𝓝 (limit f)) := by
    apply limit_compact (isCompact_closedBall (0 : Fin d → ℝ) 1)
    exact .of_forall fun n => by rw [Metric.mem_closedBall,dist_zero_right,hf]
  have hg : Tendsto (fun n => ‖θ n‖) U atTop :=
    tendsto_atTop_mono' U (.of_forall fun n => (le_add_of_nonneg_right zero_le_one).trans (hn n))
      (tendsto_natCast_atTop_atTop.mono_left U_le)
  have hz : limit f = 0 := by
    apply h
    intro l hh
    have hc : Continuous (fun x : Fin d → ℝ => |∑ i, v l i * x i|) := by fun_prop
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    apply le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hl) (hg.const_div_atTop K)
    intro n
    have h₁ : ∑ i, v l i * f n i = (∑ i, v l i * θ n i) / ‖θ n‖ := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      simp [f,div_eq_mul_inv]
      ring
    simp only [Function.comp_apply,h₁,abs_div,abs_of_pos (hp n)]
    exact div_le_div_of_nonneg_right (hb n l hh) (hp n).le
  have heq : ‖limit f‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hl.norm tendsto_const_nhds (.of_forall hf)
  rw [hz,norm_zero] at heq
  exact zero_ne_one heq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Covers (B B' : Rooted S) (D : S.Data) {d : ℕ} (v : B.Decoration d) (w : B'.Decoration d) :
    Prop :=
  ∀ l, B.live D l → ∀ j, ∃ l', B'.live D l' ∧ ‖w l' - v l‖ ≤ dyad j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Covers.bound (h : Covers B B' D v w) {K : ℝ} {θ : Fin d → ℝ}
    (hb : ∀ l', B'.live D l' → |∑ j, w l' j * θ j| ≤ K) :
    ∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K := by
  intro l hl
  choose u hu he using h l hl
  have hh : Tendsto (fun k => w (u k)) atTop (𝓝 (v l)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp dyad_zero).2 _ hε] with k hk
    rw [dist_eq_norm]
    exact (he k).trans_lt hk
  have hc : Continuous (fun x : Fin d → ℝ => |∑ i, x i * θ i|) := by fun_prop
  exact le_of_tendsto' ((hc.tendsto _).comp hh) fun k => hb _ (hu k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Covers.spans (h : Covers B B' D v w) (hs : B.Spans D v) : B'.Spans D w := by
  intro θ hθ
  have hb := h.bound (K := 0) (θ := θ) (fun l hl => by rw [hθ _ hl,abs_zero])
  exact hs θ fun l hl => abs_eq_zero.mp ((hb l hl).antisymm (abs_nonneg _))
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteSpanning
section SourceFiniteCover
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Recaptures (B : Rooted S) (D : S.Data) {d : ℕ} (v : B.Decoration d) (q : ℕ → Index) :
    Prop :=
  ∀ l, B.live D l → ∀ j, ∃ x : Index, ∀ᶠ n in U, ∃ p : B.Node, p.val = q n + x ∧
    B.live D (B.atRole p (B.role l)) ∧ ‖v (B.atRole p (B.role l)) - v l‖ < dyad j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Measured.recapture (h : B.Measured D v) (J : ℕ) :
    Typical (fun r : Root (Window.Cells J) => Window.Interior J r →
      B.Recaptures D v (Window.centers J r)) := by
  let Good := fun (l : {l : B.Carrier // B.live D l}) (j : ℕ) (r : Root (Window.Cells J)) =>
    Window.Interior J r → ∃ x : Index, ∀ᶠ n in U, ∃ p : B.Node, p.val = Window.centers J r n + x ∧
      B.live D (B.atRole p (B.role l.val)) ∧ ‖v (B.atRole p (B.role l.val)) - v l.val‖ < dyad j
  have hh (l : B.Carrier) (hl : B.live D l) (j : ℕ) : Typical (Good ⟨l,hl⟩ j) := by
    let i := B.role l
    let f := fun x : Bundle d => max (dyad j - ‖(x i).1 - v l‖) 0
    have hf : Continuous f := by unfold f; fun_prop
    obtain ⟨c,hc,he⟩ := h.law (some i) f hf
    have hp : B.atRole (B.rep l).1 i = l := B.carrier_rep l
    have hm : B.sees D (some i) (B.rep l).1 := by rw [sees,hp]; exact hl
    have hpos : 0 < c := by
      apply he (fun _ => le_max_right _ _) _ hm
      unfold f readBundle bundle
      rw [hp,if_pos hl]
      simp only [hp,sub_self,norm_zero,sub_zero]
      exact lt_of_lt_of_le (dyad_pos _) (le_max_left _ _)
    apply (Window.seen J hc hpos).mono
    intro r hr hi
    obtain ⟨x,hx⟩ := hr hi
    refine ⟨x,?_⟩
    filter_upwards [hx] with n hn
    unfold readValues cells at hn
    split at hn
    · rename_i hq
      let p : B.Node := ⟨Window.centers J r n + x,hq⟩
      change 0 < (if B.sees D (some i) p then f (B.readBundle D v p) else 0) at hn
      rw [sees] at hn
      split at hn
      · rename_i hu
        refine ⟨p,rfl,hu,?_⟩
        unfold f readBundle bundle at hn
        rw [if_pos hu,lt_max_iff] at hn
        exact sub_pos.mp (hn.resolve_right (lt_irrefl _))
      · exact (lt_irrefl _ hn).elim
    · exact (lt_irrefl _ hn).elim
  have ht := Typical.all (fun l : {l : B.Carrier // B.live D l} =>
    Typical.nat (fun j => hh l l.2 j))
  exact ht.mono fun _ hr hi l hl j => hr ⟨l,hl⟩ j hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Transport.cover (H : Transport B B' G q)
    (hu : B.Recaptures D v q)
    (hv : ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
      Tendsto (fun n => v (B.atRole (B.copyNode q p n) i)) U (𝓝 (w (B'.atRole p i)))) :
    Covers B B' D v w := by
  intro l hl j
  obtain ⟨x,hx⟩ := hu l hl j
  have hp : S.active (S.atIndex B'.root x) := by
    apply (H.active x).mpr
    filter_upwards [hx] with n hn
    obtain ⟨p,he,_⟩ := hn
    rw [← he]
    exact p.2
  let p : B'.Node := ⟨x,hp⟩
  let i := B.role l
  have hh : ∀ᶠ n in U, B.live D (B.atRole (B.copyNode q p n) i) ∧
      ‖v (B.atRole (B.copyNode q p n) i) - v l‖ < dyad j := by
    filter_upwards [hx,H.copy p] with n hn hk
    obtain ⟨u,he,hu⟩ := hn
    rw [show B.copyNode q p n = u from Subtype.ext (hk.trans he.symm)]
    exact hu
  have he := (H.copy_live p i).mpr (hh.mono fun _ hn => hn.1)
  exact ⟨_,he,le_of_tendsto ((hv p i he).sub_const (v l)).norm
    (hh.mono fun _ hn => hn.2.le)⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteCover
section SourceFiniteClone
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
variable {z : ℕ → B.Node → Fin 3 → ℝ} {g : B'.Carrier → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Along (B : Rooted S) (D : S.Data) (q : ℕ → Index) (z : ℕ → B.Node → Fin 3 → ℝ) : Prop :=
  ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, B.GoodNear D (z n) (q n) t ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def OldLimit (B B' : Rooted S) (D : S.Data) (q : ℕ → Index)
    (v : B.Decoration d) (w : B'.Decoration d) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => v (B.atRole (B.copyNode q p n) i)) U (𝓝 (w (B'.atRole p i)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def NewLimit (B B' : Rooted S) (D : S.Data) (q : ℕ → Index)
    (z : ℕ → B.Node → Fin 3 → ℝ) (g : B'.Carrier → ℝ) : Prop :=
  ∀ p : B'.Node, ∀ i, B'.live D (B'.atRole p i) →
    Tendsto (fun n => z n (B.copyNode q p n) i) U (𝓝 (g (B'.atRole p i)))
namespace Transport
variable (H : Transport B B' G q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem copy_mem (p : B'.Node) {t : ℕ} (ht : reach p ≤ t) :
    ∀ᶠ n in U, (B.copyNode q p n).val ∈ box (q n) t := by
  filter_upwards [H.copy p] with n hn
  rw [hn]
  exact box_mono ht (reach_mem _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem old_limit {K : ℝ} (hb : ∀ l, ∀ j, |v l j| ≤ K) :
    ∃ w : B'.Decoration d, OldLimit B B' D q v w ∧ ∀ l, ∀ j, |w l j| ≤ K := by
  let f := fun l n => v (B.atRole (B.copyNode q (B'.rep l).1 n) (B'.rep l).2)
  let w := fun l j => limit (fun n => f l n j)
  have he (l) (j) : Tendsto (fun n => f l n j) U (𝓝 (w l j)) :=
    limit_bounded (.of_forall fun _ => hb _ _)
  refine ⟨w,?_,fun l j => le_of_tendsto' (he l j).abs fun _ => hb _ _⟩
  intro p i _
  let l := B'.atRole p i
  have hh : B'.atRole (B'.rep l).1 (B'.rep l).2 = B'.atRole p i := B'.carrier_rep l
  apply (show Tendsto (f l) U (𝓝 (w l)) from tendsto_pi_nhds.mpr (he l)).congr'
  exact (H.copy_carrier hh).mono fun _ hn => congrArg v hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem along_change (ha : B.Along D q z) {p u : B'.Node} {i j : Fin 3}
    (hl : B'.live D (B'.atRole p i)) (he : B'.atRole p i = B'.atRole u j) :
    Tendsto (fun n => z n (B.copyNode q p n) i - z n (B.copyNode q u n) j) U (𝓝 0) := by
  have hh : i = j := B'.same_role (i := (p,i)) (j := (u,j)) he
  subst j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := max (reach p) (reach u)
  filter_upwards [ha t _ (half_pos hε),H.copy_mem p (le_max_left _ (reach u)),
    H.copy_mem u (le_max_right (reach p) _),H.copy_carrier he,(H.copy_live p i).mp hl]
    with n hn hp hu hk hv
  rw [Real.dist_eq,sub_zero]
  exact (hn.2 _ _ hp hu i hk hv).trans_lt (half_lt_self hε)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem new_limit {K : ℝ} (hb : ∀ n p i, |z n p i| ≤ K) (ha : B.Along D q z) :
    ∃ g : B'.Carrier → ℝ, NewLimit B B' D q z g ∧ ∀ l, |g l| ≤ K := by
  let f := fun l n => z n (B.copyNode q (B'.rep l).1 n) (B'.rep l).2
  let g := fun l => limit (f l)
  have he (l) : Tendsto (f l) U (𝓝 (g l)) := limit_bounded (.of_forall fun _ => hb _ _ _)
  refine ⟨g,?_,fun l => le_of_tendsto' (he l).abs fun _ => hb _ _ _⟩
  intro p i hp
  let l := B'.atRole p i
  have hh : B'.atRole p i = B'.atRole (B'.rep l).1 (B'.rep l).2 := (B'.carrier_rep l).symm
  have hu := (H.along_change ha hp hh).add (he l)
  rw [zero_add] at hu
  apply hu.congr'
  exact .of_forall fun _ => sub_add_cancel _ _
end Transport
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteClone
section SourceFiniteCloneDet
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
variable {z : ℕ → B.Node → Fin 3 → ℝ} {g : B'.Carrier → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem det_limit {x y : ℕ → Fin 3 → ℝ} {m u : Fin 3 → ℝ}
    (hx : ∀ i, Tendsto (fun n => x n i) U (𝓝 (m i)))
    (hy : ∀ i, Tendsto (fun n => y n i) U (𝓝 (u i))) :
    Tendsto (fun n => detTest (x n) (y n)) U (𝓝 (detTest m u)) :=
  tendsto_pi_nhds.mpr fun r =>
    ((((hx 1).sub (hx r)).mul (hy 0)).add (((hx r).sub (hx 0)).mul (hy 1))).add
      (((hx 0).sub (hx 1)).mul (hy r))
namespace Transport
variable (H : Transport B B' G q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem old_redraw (h : OldLimit B B' D q v w) (hv : B.Redraws D v) :
    B'.Redraws D w := by
  intro p hp j
  let s := fun n => B.copyNode q p n
  let x := fun n => B.slope ∘ B.atRole (s n)
  let y := fun n i => v (B.atRole (s n) i) j
  have hh := det_limit (x := x) (y := y) (m := B'.slope ∘ B'.atRole p)
    (u := fun i => w (B'.atRole p i) j) (H.copy_slope p)
      (fun i => (tendsto_pi_nhds.mp (h p i (H.target.rich.good.chosen_live hp i))) j)
  exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
    (((H.copy_chosen p).mp hp).mono fun _ hn => hv _ hn j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem new_redraw (h : NewLimit B B' D q z g) (ha : B.Along D q z) (p : B'.Node)
    (hp : B'.chosen D p) :
    detTest (B'.slope ∘ B'.atRole p) (g ∘ B'.atRole p) = 0 := by
  let s := fun n => B.copyNode q p n
  let x := fun n => B.slope ∘ B.atRole (s n)
  let y := fun n => z n (s n)
  have hh := det_limit (x := x) (y := y) (m := B'.slope ∘ B'.atRole p)
    (u := g ∘ B'.atRole p) (H.copy_slope p)
      (fun i => h p i (H.target.rich.good.chosen_live hp i))
  apply tendsto_nhds_unique hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha (reach p) _ (half_pos hε), H.copy_mem p le_rfl, (H.copy_chosen p).mp hp]
    with n hn hm hk
  rw [dist_zero_right]
  exact (hn.1 _ hm hk).trans_lt (half_lt_self hε)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem old_one (h : OldLimit B B' D q v w)
    (hv : ∃ j, ∀ l, B.live D l → v l j = 1) : ∃ j, ∀ l, B'.live D l → w l j = 1 := by
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,fun l hl => ?_⟩
  let p := (B'.rep l).1
  let i := (B'.rep l).2
  have he : B'.atRole p i = l := B'.carrier_rep l
  have hh : B'.live D (B'.atRole p i) := he.symm ▸ hl
  have hw := tendsto_pi_nhds.mp (h p i hh) j
  rw [he] at hw
  exact tendsto_nhds_unique_of_eventuallyEq hw tendsto_const_nhds
    (((H.copy_live p i).mp hh).mono fun _ hn => hj _ hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
include H in
theorem old_slope (h : OldLimit B B' D q v w)
    (hv : ∃ j, ∀ l, B.live D l → v l j = B.slope l) :
    ∃ j, ∀ l, B'.live D l → w l j = B'.slope l := by
  obtain ⟨j,hj⟩ := hv
  refine ⟨j,fun l hl => ?_⟩
  let p := (B'.rep l).1
  let i := (B'.rep l).2
  have he : B'.atRole p i = l := B'.carrier_rep l
  have hh : B'.live D (B'.atRole p i) := he.symm ▸ hl
  rw [← he]
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp (h p i hh) j)
    (H.copy_slope p i) (((H.copy_live p i).mp hh).mono fun _ hn => hj _ hn)
end Transport
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteCloneDet
section SourceFiniteCloneFit
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
variable {z : ℕ → B.Node → Fin 3 → ℝ} {g : B'.Carrier → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Transport.fit (H : Transport B B' G q)
    (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g)
    {θ : Fin d → ℝ} (he : ∀ l, B'.live D l → g l = ∑ j, w l j * θ j)
    {C : ℝ} (hc : ∀ j, |θ j| ≤ C) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, B.FitsNear D v C (z n) (q n) t ε := by
  let P := fun (n : ℕ) (x : Index) (i : Fin 3) =>
    ∀ p : B.Node, p.val = q n+x → B.live D (B.atRole p i) →
      |z n p i - ∑ j, v (B.atRole p i) j * θ j| ≤ ε
  have hh (x : Index) (i : Fin 3) : ∀ᶠ n in U, P n x i := by
    by_cases hx : S.active (S.atIndex B'.root x)
    · let u : B'.Node := ⟨x,hx⟩
      by_cases hl : B'.live D (B'.atRole u i)
      · have ha : Continuous (fun v : Fin d → ℝ => ∑ j, v j * θ j) := by fun_prop
        have hw := ((hg u i hl).sub ((ha.tendsto _).comp (hv u i hl))).abs
        rw [he _ hl,sub_self,abs_zero] at hw
        filter_upwards [H.copy u,(tendsto_order.mp hw).2 _ hε] with n hn hk
        intro p hp _
        rw [show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)]
        exact hk.le
      · have hh := Ultrafilter.eventually_not.mpr (mt (H.copy_live u i).mpr hl)
        filter_upwards [H.copy u,hh] with n hn hk
        intro p hp hv
        rw [show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)] at hv
        exact (hk hv).elim
    · filter_upwards [H.inactive hx] with n hn
      intro p hp _
      rw [← hp] at hn
      exact (hn p.2).elim
  have hh' : ∀ᶠ n in U, ∀ x ∈ box (0,0) t, ∀ i, P n x i :=
    (eventually_all_finite (box (0,0) t).finite_toSet).mpr
      fun x _ => eventually_all.mpr (hh x)
  filter_upwards [hh'] with n hn
  refine ⟨θ,hc,?_⟩
  intro p hp i hl
  have hm : p.val - q n ∈ box (0,0) t := by
    rw [mem_box] at hp ⊢
    simp only [Prod.fst_sub,Prod.snd_sub]
    omega
  exact hn _ hm i p (add_sub_cancel _ _).symm hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extended (w : B.Decoration d) (g : B.Carrier → ℝ) : B.Decoration (d+1) :=
  fun l => Fin.cons (g l) (w l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extended_spans (hw : B'.Spans D w)
    (he : ¬ ∃ θ : Fin d → ℝ, ∀ l, B'.live D l → g l = ∑ j, w l j * θ j) :
    B'.Spans D (extended w g) := by
  intro θ hθ
  have hs (l) (hl : B'.live D l) :
      g l * θ 0 + ∑ j : Fin d, w l j * θ j.succ = 0 := by
    simpa only [Fin.sum_univ_succ,extended,Fin.cons_zero,Fin.cons_succ] using hθ l hl
  have hz : θ 0 = 0 := by
    by_contra hn
    apply he
    refine ⟨fun j => -(θ j.succ) / θ 0,?_⟩
    intro l hl
    simp only [← mul_div_assoc, mul_neg, sum_neg_distrib,← sum_div]
    rw [eq_div_iff hn]
    linarith only [hs l hl]
  have hu : (fun j : Fin d => θ j.succ) = 0 := by
    apply hw
    intro l hl
    simpa [hz] using hs l hl
  funext i
  refine Fin.cases hz ?_ i
  intro j
  exact congrFun hu j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Transport.extra_spans (H : Transport B B' G q) (hc : Covers B B' D v w)
    (hs : B.Spans D v)
    (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g)
    {K C : ℝ} (hb : ∀ l, |g l| ≤ K)
    (hC : ∀ θ : Fin d → ℝ, (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C)
    {t : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ n in U, ¬ B.FitsNear D v C (z n) (q n) t ε) :
    B'.Spans D (extended w g) := by
  apply extended_spans (hc.spans hs)
  rintro ⟨θ,hθ⟩
  have he := hC θ (hc.bound (by intro l hl; rw [← hθ l hl]; exact hb l))
  obtain ⟨_,h₁,h₂⟩ := (hf.and (H.fit hv hg hθ he t hε)).exists
  exact h₁ h₂
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteCloneFit
section SourceFiniteAugment
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
variable {z : ℕ → B.Node → Fin 3 → ℝ} {g : B'.Carrier → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stacked (v : B.Decoration d) (z : ℕ → B.Node → Fin 3 → ℝ) :
    ℕ → B.Assignment (d+1) :=
  fun n p i => Fin.cons (z n p i) (v (B.atRole p i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stackBound {K M : ℝ} (hz : ∀ n p i, |z n p i| ≤ K)
    (hv : ∀ l, ∀ j, |v l j| ≤ M) :
    ∀ n p i j, |stacked v z n p i j| ≤ max K M := by
  intro n p i j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact (hz _ _ _).trans (le_max_left _ _)
  · simpa only [stacked,Fin.cons_succ] using
      (hv (B.atRole p i) u).trans (le_max_right K M)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extendedBound {K M : ℝ} (hg : ∀ l, |g l| ≤ K) (hw : ∀ l, ∀ j, |w l j| ≤ M) :
    ∀ l j, |extended w g l j| ≤ max K M := by
  intro l j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact (hg _).trans (le_max_left _ _)
  · simpa only [extended,Fin.cons_succ] using (hw l u).trans (le_max_right K M)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stacked_limit (hv : OldLimit B B' D q v w) (hg : NewLimit B B' D q z g) :
    Transfers B B' D q (stacked v z) (extended w g) := by
  intro p i hl
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact hg _ _ hl
  · simpa only [stacked,extended,Fin.cons_succ] using tendsto_pi_nhds.mp (hv p i hl) u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extendedRedraws (hw : B'.Redraws D w)
    (hg : ∀ p : B'.Node, B'.chosen D p → detTest (B'.slope ∘ B'.atRole p)
      (g ∘ B'.atRole p) = 0) : B'.Redraws D (extended w g) := by
  intro p hp j
  refine Fin.cases ?_ (fun u => ?_) j
  · exact hg _ hp
  · simpa only [extended,Fin.cons_succ] using hw p hp u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extended_preserves {f : B'.Carrier → ℝ}
    (h : ∃ j, ∀ l, B'.live D l → w l j = f l) :
    ∃ j, ∀ l, B'.live D l → extended w g l j = f l := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j.succ,fun l hl => by rw [extended,Fin.cons_succ,hj _ hl]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ListData.augment (h : ListData G B v) {K C : ℝ} (hK : 0 < K)
    (hC : ∀ θ : Fin d → ℝ, (∀ l, B.live D l → |∑ j, v l j * θ j| ≤ K) → ∀ j, |θ j| ≤ C)
    {J : ℕ} {E : ℕ → Set Index} (hb : ∀ n p i, |z n p i| ≤ K)
    (hg : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → MostCenters J E (fun n q => B.GoodNear D (z n) q t ε))
    {t : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf : ¬ MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)) :
    ∃ B' : Rooted S, ∃ w' : B'.Decoration (d+1), ListData G B' w' := by
  obtain ⟨J',t',F,hF,hbad,hgood⟩ := bad_roots h.root.rich hg hf
  obtain ⟨M,_,hm⟩ := h.measured.bounded
  have hp : 0 < max K M := hK.trans_le (le_max_left _ _)
  have he := h.root.rich.good.recorded J' hp (stackBound hb hm)
  obtain ⟨r,⟨hs,ht,hr⟩,hi,hx⟩ :=
    hF.select ((h.root.transport J').and (he.and (h.measured.recapture J')))
  let q := Window.centers J' r
  obtain ⟨B',H⟩ := hs hi (hx.mono fun n hn => (hbad n _ hn).1)
  have ha : B.Along D q z :=
    fun m b hb => (hx.and (hgood m b hb)).mono fun _ hn => hn.2 _ hn.1
  obtain ⟨w,hw,hw'⟩ := H.old_limit hm
  obtain ⟨g,hl,hl'⟩ := H.new_limit hb ha
  have hv := H.measured (stacked_limit hw hl) hi ht ⟨_,hp,extendedBound hl' hw'⟩
  have hc := H.cover (hr hi) (w := w) hw
  refine ⟨B',extended w g,H.target,hv,
    extendedRedraws (H.old_redraw hw h.redraws) (H.new_redraw hl ha),
    H.extra_spans hc h.spans hw hl hl' hC (t := t') hε (hx.mono fun n hn => (hbad n _ hn).2),
    ?_,?_⟩
  · exact extended_preserves (f := fun _ => 1) (H.old_one hw h.one)
  · exact extended_preserves (H.old_slope hw h.slope)
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteAugment
section SourceDimensionGram
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep.Dimension
variable {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Vec (d : ℕ) := Fin d → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Triple (d : ℕ) := Fin 3 → Vec d
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dot (x y : Vec d) : ℝ := ∑ j, x j * y j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_add (x y z : Vec d) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_smul (x y : Vec d) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_left_comm (x _) c, mul_sum]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_comm (x y : Vec d) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_self (x : Vec d) : 0 ≤ dot x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gramTest (x y : Vec d) (w : Triple d) := ∑ r, dot (w r) x * dot (w r) y
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_continuous (x y : Vec d) : Continuous (gramTest x y) := by
  unfold gramTest dot
  fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_comm (x y : Vec d) (w : Triple d) :
    gramTest x y w = gramTest y x w := sum_congr rfl fun _ _ => mul_comm _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_add (x y z : Vec d) (w : Triple d) :
    gramTest x (y+z) w = gramTest x y w + gramTest x z w := by
  simp only [gramTest, dot_add, mul_add, sum_add_distrib]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_smul (x y : Vec d) (c : ℝ) (w : Triple d) :
    gramTest x (c • y) w = c * gramTest x y w := by
  simp only [gramTest, dot_smul, mul_left_comm (dot _ x) c, mul_sum]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_nonneg (x : Vec d) (w : Triple d) : 0 ≤ gramTest x x w :=
  sum_nonneg fun _ _ => mul_self_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem gramTest_pos {x : Vec d} {w : Triple d} {r : Fin 3} (hr : dot (w r) x ≠ 0) :
    0 < gramTest x x w :=
  sum_pos' (fun _ _ => mul_self_nonneg _) ⟨r, mem_univ _, mul_self_pos.mpr hr⟩
variable {Site : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mean (S : ℕ → Finset Site) (w : Site → Triple d) (x y : Vec d) (n : ℕ) : ℝ :=
  (∑ p ∈ S n, gramTest x y (w p))/(n:ℝ)^2
variable {S : ℕ → Finset Site} {w : Site → Triple d} {g : Vec d → Vec d → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Limits (S : ℕ → Finset Site) (w : Site → Triple d) (g : Vec d → Vec d → ℝ) : Prop :=
  ∀ x y, Tendsto (mean S w x y) atTop (𝓝 (g x y))
namespace Limits
variable (H : Limits S w g)
include H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem comm (x y : Vec d) : g x y = g y x := by
  refine tendsto_nhds_unique (H x y) ?_
  exact (H y x).congr' (.of_forall fun n => by simp only [mean, gramTest_comm y x])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem add (x y z : Vec d) : g x (y+z) = g x y + g x z := by
  refine tendsto_nhds_unique (H x (y+z)) ?_
  exact ((H x y).add (H x z)).congr' (.of_forall fun n => by
    simp only [mean, gramTest_add, sum_add_distrib, add_div])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem smul (x y : Vec d) (c : ℝ) : g x (c • y) = c * g x y := by
  refine tendsto_nhds_unique (H x (c • y)) ?_
  exact ((H x y).const_mul c).congr' (.of_forall fun n => by
    simp only [mean, gramTest_smul, ← mul_sum, mul_div_assoc])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def form : LinearMap.BilinForm ℝ (Vec d) where
  toFun x :=
    { toFun := g x
      map_add' := H.add x
      map_smul' := fun c y => H.smul x y c }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change g (x+y) z = g x z + g y z
    rw [H.comm, H.add, H.comm z x, H.comm z y]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change g (c • x) z = c*g x z
    rw [H.comm, H.smul, H.comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem orthogonal (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ T : Fin d → Vec d, ∀ i j, g (T i) (T j) = if i = j then 1 else 0 := by
  have hs : LinearMap.IsSymm H.form := ⟨H.comm⟩
  have hd : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  let b := finCongr hd.symm
  let c (i : Fin d) := Real.sqrt (g (e (b i)) (e (b i)))
  refine ⟨fun i => (c i)⁻¹ • e (b i), fun i j => ?_⟩
  rw [H.smul, H.comm, H.smul]
  split
  · subst j
    have hu := hp _ (e.ne_zero (b i))
    have ht : c i ^ 2 = g (e (b i)) (e (b i)) := Real.sq_sqrt hu.le
    have hc : 0 < c i := Real.sqrt_pos.mpr hu
    rw [← ht]
    field_simp
  · have hh : g (e (b j)) (e (b i)) = 0 := he (b.injective.ne (Ne.symm ‹_›))
    rw [hh, mul_zero, mul_zero]
end Limits
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def transform (T : Fin d → Vec d) (x : Vec d) : Vec d := fun j => dot x (T j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def trace (w : Triple d) : ℝ := ∑ r, dot (w r) (w r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trace_nonneg (w : Triple d) : 0 ≤ trace w :=
  sum_nonneg fun _ _ => dot_self _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trace_eq (w : Triple d) :
    trace w = ∑ j, ∑ r, w r j * w r j := by unfold trace dot; rw [sum_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transform_bound (T : Fin d → Vec d) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : Triple d, (∀ r j, |w r j| ≤ C) → trace (transform T ∘ w) ≤ M := by
  let c (j : Fin d) := ∑ k, C*|T j k|
  refine ⟨∑ _r : Fin 3, ∑ j, c j*c j, sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _, fun w hw => ?_⟩
  refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
  have hh : |dot (w r) (T j)| ≤ c j := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw _ _) (abs_nonneg _)
  rw [← sq, ← sq]
  exact sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transform_redraw (T : Fin d → Vec d) {w : Triple d} {m : Fin 3 → ℝ}
    (h : ∀ j, detTest m (fun r => w r j) = 0) :
    ∀ j, detTest m (fun r => transform T (w r) j) = 0 := by
  intro j
  have he : (fun r => transform T (w r) j) = ∑ k, T j k • (fun r => w r k) := by
    funext r
    simp only [transform, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm (w r k) (T j k)
  rw [he, map_sum]
  exact sum_eq_zero fun k _ => by rw [map_smul, h k, smul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Isotropic (S : ℕ → Finset Site) (w : Site → Triple d) : Prop :=
  ∀ i j, Tendsto (fun n => (∑ p ∈ S n, ∑ r, w p r i * w p r j)/(n:ℝ)^2) atTop
    (𝓝 (if i = j then (1:ℝ) else 0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem normalize (H : Limits S w g) (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ T : Fin d → Vec d, Isotropic S (fun p => transform T ∘ w p) := by
  obtain ⟨T, hT⟩ := H.orthogonal hp
  refine ⟨T, fun i j => ?_⟩
  rw [← hT]
  exact H _ _
end OrchardTriple.FiniteRank.Sweep.Dimension
end
end SourceDimensionGram
section SourceDimensionSquares
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep.Dimension
variable {d : ℕ} {Site : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exchange {α β γ η : Type*} (s : Finset α) (t : Finset β)
    (u : Finset γ) (v : Finset η) (f : α → β → γ → η → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ i ∈ u, ∑ j ∈ v, f a b i j =
      ∑ i ∈ u, ∑ j ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b i j := by
  rw [← sum_product' s t, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_product' s t (fun a b => f a b i j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_sq (x y : Vec d) :
    dot x y ^ 2 = ∑ i, ∑ j, (x i * x j) * (y i * y j) := by
  unfold dot
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cov (w : Triple d) (i j : Fin d) : ℝ := ∑ r, w r i * w r j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def correlation (w z : Triple d) := ∑ r, ∑ s, dot (w r) (z s)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def squareSum (w : Site → Triple d) (V : Finset Site) :=
  ∑ p ∈ V, ∑ q ∈ V, correlation (w p) (w q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem correlation_eq (w z : Triple d) :
    correlation w z = ∑ i, ∑ j, cov w i j * cov z i j := by
  unfold correlation
  simp_rw [dot_sq]
  rw [exchange]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [cov, sum_mul, mul_sum]
  exact sum_comm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem squareSum_eq (w : Site → Triple d) (V : Finset Site) :
    squareSum w V = ∑ i, ∑ j, (∑ p ∈ V, cov (w p) i j)^2 := by
  unfold squareSum
  simp_rw [correlation_eq]
  rw [exchange]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [sq, sum_mul, mul_sum]
  exact sum_comm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem squareSum_nonneg (w : Site → Triple d) (V : Finset Site) : 0 ≤ squareSum w V := by
  rw [squareSum_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem squareSum_scaled (w : Site → Triple d) (V : Finset Site) (t : ℝ) :
    squareSum w V / t^2 = ∑ i, ∑ j, ((∑ p ∈ V, cov (w p) i j)/t)^2 := by
  simp only [squareSum_eq, div_pow]
  simp only [sum_div]
variable {S : ℕ → Finset Site} {w : Site → Triple d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Isotropic.trace_limit (H : Isotropic S w) :
    Tendsto (fun n => (∑ p ∈ S n, trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)) := by
  have hh := tendsto_finsetSum univ fun i _ => H i i
  simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  simp_rw [trace_eq]
  rw [sum_comm (s := S n), sum_div]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Isotropic.square_limit (H : Isotropic S w) :
    Tendsto (fun n => squareSum w (S n)/((n:ℝ)^2)^2) atTop (𝓝 (d:ℝ)) := by
  have hh := tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => (H i j).pow 2
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ (0:ℕ)), sum_ite_eq, mem_univ,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
  exact hh.congr' (.of_forall fun n => (squareSum_scaled w (S n) ((n:ℝ)^2)).symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Isotropic.enlarged_limit (H : Isotropic S w) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun n => squareSum w (S (K*n))/((n:ℝ)^2)^2) atTop (𝓝 ((K:ℝ)^4*d)) := by
  have ht : Tendsto (fun n : ℕ => K*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hK) tendsto_id
  have hh := (H.square_limit.comp ht).const_mul ((K:ℝ)^4)
  refine hh.congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [Nat.cast_mul]
  have hk : 0 < (K:ℝ) := by positivity
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Isotropic.subset_trace [DecidableEq Site] (H : Isotropic S w) {V : ℕ → Finset Site}
    (hv : ∀ n, V n ⊆ S n) (hl : Tendsto (fun n => ((S n \ V n).card : ℝ)/(n:ℝ)^2)
      atTop (𝓝 0)) {M : ℝ} (hm : ∀ p, trace (w p) ≤ M) :
    Tendsto (fun n => (∑ p ∈ V n, trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)) := by
  have hh : Tendsto (fun n => (∑ p ∈ S n \ V n, trace (w p))/(n:ℝ)^2) atTop (𝓝 0) := by
    have hu := hl.mul_const M
    rw [zero_mul] at hu
    apply squeeze_zero (fun n => div_nonneg
      (sum_nonneg fun _ _ => trace_nonneg _) (sq_nonneg _)) _ hu
    intro n
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := S n \ V n) (fun p _ => hm p)
  have he := H.trace_limit.sub hh
  rw [sub_zero] at he
  refine he.congr' (.of_forall fun n => ?_)
  rw [← sub_div, sum_sdiff_eq_sub (hv n), sub_sub_cancel]
end OrchardTriple.FiniteRank.Sweep.Dimension
end
end SourceDimensionSquares
section SourceDimensionPairs
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep.Dimension
variable {Site Label : Type*} [DecidableEq Label] {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rectangles (V T : Finset Site) (a b : Site → Label) (f : Label → Label → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) {u : ℝ} (hu : 0 ≤ u)
    (ha : ∀ p ∈ V, u ≤ ((T.filter fun x => a x = a p).card : ℝ))
    (hb : ∀ p ∈ V, u ≤ ((T.filter fun x => b x = b p).card : ℝ))
    (hp : ∀ i j, (V.filter fun p => a p = i ∧ b p = j).card ≤ 2) :
    u^2 * (∑ p ∈ V, f (a p) (b p)) ≤ 2 * ∑ x ∈ T, ∑ y ∈ T, f (a x) (b y) := by
  let R (p : Site) (w : Site × Site) := a p = a w.1 ∧ b p = b w.2
  let F (w : Site × Site) := f (a w.1) (b w.2)
  have he (p : Site) (h : p ∈ V) :
      u^2 * f (a p) (b p) ≤ ∑ w ∈ T ×ˢ T, if R p w then F w else 0 := by
    rw [← sum_filter]
    have hr : ((T ×ˢ T).filter (R p)) =
        (T.filter fun x => a x = a p) ×ˢ (T.filter fun y => b y = b p) := by
      rw [← filter_product]
      ext w
      simp only [mem_filter, R, eq_comm]
    have hi : ∑ w ∈ (T ×ˢ T).filter (R p), F w =
        ∑ _w ∈ (T ×ˢ T).filter (R p), f (a p) (b p) := by
      refine sum_congr rfl fun w hw => ?_
      obtain ⟨hl, hm⟩ := (mem_filter.mp hw).2
      rw [hl, hm]
    rw [hi, sum_const, nsmul_eq_mul, hr, card_product, Nat.cast_mul, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha _ h) (hb _ h) hu (by positivity)) (hf _ _)
  rw [mul_sum]
  apply (sum_le_sum he).trans
  rw [sum_comm, ← sum_product' T T, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((V.filter fun p => R p w).card : ℝ) ≤ 2 := by
    exact_mod_cast hp (a w.1) (b w.2)
  exact mul_le_mul_of_nonneg_right hcard (hf _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one_term (w z : Triple d) (r s : Fin 3) : dot (w r) (z s)^2 ≤ correlation w z := by
  apply le_trans (b := ∑ t, dot (w r) (z t)^2)
  · exact single_le_sum (f := fun t => dot (w r) (z t)^2) (fun _ _ => sq_nonneg _) (mem_univ s)
  · exact single_le_sum (f := fun i => ∑ t, dot (w i) (z t)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Signals (V T : Finset Site) (a : Site → Fin 3 → Label) (u : ℝ) : Prop :=
  ∀ p ∈ V, ∀ r, u ≤ ((T.filter fun x => a x r = a p r).card : ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def PairCap (V : Finset Site) (a : Site → Fin 3 → Label) : Prop :=
  ∀ r s, r ≠ s → ∀ i j, (V.filter fun p => a p r = i ∧ a p s = j).card ≤ 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def field (a : Site → Fin 3 → Label) (v : Label → Vec d) (p : Site) : Triple d :=
  v ∘ a p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cross (w : Triple d) :=
  dot (w 0) (w 1)^2 + dot (w 1) (w 2)^2 + dot (w 2) (w 0)^2
variable {V T : Finset Site} {a : Site → Fin 3 → Label} {u : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_square (v : Label → Vec d) (hu : 0 ≤ u)
    (h : Signals V T a u) (hp : PairCap V a) {r s : Fin 3} (hr : r ≠ s) :
    u^2 * (∑ p ∈ V, dot (field a v p r) (field a v p s)^2) ≤ 2 * squareSum (field a v) T := by
  have hh := rectangles V T (fun p => a p r) (fun p => a p s)
    (fun i j => dot (v i) (v j)^2) (fun _ _ => sq_nonneg _) hu
    (fun p h₁ => h p h₁ r) (fun p h₁ => h p h₁ s) (hp r s hr)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => one_term (field a v x) (field a v y) r s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cross_bound (v : Label → Vec d) (hu : 0 ≤ u)
    (h : Signals V T a u) (hp : PairCap V a) :
    u^2 * (∑ p ∈ V, cross (field a v p)) ≤ 10 * squareSum (field a v) T := by
  have h₁ := pair_square v hu h hp (by decide : (0 : Fin 3) ≠ 1)
  have h₂ := pair_square v hu h hp (by decide : (1 : Fin 3) ≠ 2)
  have h₃ := pair_square v hu h hp (by decide : (2 : Fin 3) ≠ 0)
  simp only [cross, sum_add_distrib, mul_add]
  linarith only [h₁, h₂, h₃, squareSum_nonneg (field a v) T]
end OrchardTriple.FiniteRank.Sweep.Dimension
end
end SourceDimensionPairs
section SourceDimensionTrace
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep.Dimension
variable {d : ℕ} {a L : ℝ} {w : Triple d} {m : Fin 3 → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem dot_relation (h : ∀ j, detTest m (fun r => w r j) = 0) (r : Fin 3) (x : Vec d) :
    (m 1-m r)*dot (w 0) x + (m r-m 0)*dot (w 1) x + (m 0-m 1)*dot (w r) x = 0 := by
  simp only [dot, mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  have hh := congrFun (h j) r
  rw [detTest_eq,Pi.zero_apply] at hh
  linear_combination x j * hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scalar_row {u v t x y z : ℝ} (hu : a ≤ |u|) (hv : |v| ≤ 2*L) (ht : |t| ≤ 2*L)
    (hx : 0 ≤ x) (he : u*x + v*y + t*z = 0) :
    a*x ≤ 2*L*(|y|+|z|) := by
  calc
    _ ≤ |u| * x := mul_le_mul_of_nonneg_right hu hx
    _ = |v*y+t*z| := by
      rw [← abs_of_nonneg hx, ← abs_mul, show u*x = -(v*y+t*z) by linarith only [he], abs_neg]
    _ ≤ |v*y|+|t*z| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Control (a L : ℝ) (w : Triple d) : Prop where
  bound : ∃ m : Fin 3 → ℝ, (∀ r, |m r| ≤ L) ∧ (∀ r s, r ≠ s → a ≤ |m r - m s|) ∧
    ∀ j, detTest m (fun r => w r j) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Control.trace_le (h : Control a L w) :
    a * trace w ≤ 2*L*(2*(|dot (w 0) (w 1)| + |dot (w 1) (w 2)| +
      |dot (w 2) (w 0)|)) := by
  obtain ⟨m, hm, hs, hd⟩ := h.bound
  have hb (i j : Fin 3) : |m i - m j| ≤ 2*L :=
    (abs_sub _ _).trans (by linarith only [hm i, hm j])
  have h₀ := scalar_row (hs 1 2 (by decide)) (hb 2 0) (hb 0 1)
    (dot_self (w 0)) (dot_relation hd 2 (w 0))
  have h₁ := scalar_row (hs 2 0 (by decide)) (hb 0 1) (hb 1 2)
    (x := dot (w 1) (w 1)) (y := dot (w 2) (w 1)) (z := dot (w 0) (w 1))
    (dot_self _) (by linarith only [dot_relation hd 2 (w 1)])
  have h₂ := scalar_row (hs 0 1 (by decide)) (hb 1 2) (hb 2 0)
    (x := dot (w 2) (w 2)) (y := dot (w 0) (w 2)) (z := dot (w 1) (w 2))
    (dot_self _) (by linarith only [dot_relation hd 2 (w 2)])
  rw [dot_comm (w 1) (w 0)] at h₀
  rw [dot_comm (w 2) (w 1)] at h₁
  rw [dot_comm (w 0) (w 2)] at h₂
  rw [trace, Fin.sum_univ_three]
  linarith only [h₀, h₁, h₂]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem three_square (x y z : ℝ) :
    (|x|+|y|+|z|)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (|x|-|y|), sq_nonneg (|y|-|z|), sq_nonneg (|z|-|x|),
    sq_abs x, sq_abs y, sq_abs z]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem doubled_square (x y z : ℝ) :
    (2*(|x|+|y|+|z|))^2 ≤ 36*(x^2+y^2+z^2) := by
  linarith only [three_square x y z, sq_nonneg x, sq_nonneg y, sq_nonneg z]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Control.trace_sq (h : Control a L w) (ha : 0 < a) :
    a^2 * trace w ^ 2 ≤ 144 * L^2 * cross w := by
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (mul_nonneg ha.le (trace_nonneg w)) h.trace_le 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (doubled_square _ _ _) (sq_nonneg _)).trans_eq
  unfold cross
  ring
variable {Site Label : Type*} {V T : Finset Site} {atRole : Site → Fin 3 → Label}
    {v : Label → Vec d} {u : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trace_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p)) :
    a^2 * (∑ p ∈ V, trace (field atRole v p))^2 ≤
      (V.card : ℝ) * (144*L^2 * ∑ p ∈ V, cross (field atRole v p)) := by
  apply (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg a)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun p hp => (hc p hp).trace_sq ha
variable [DecidableEq Label]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p))
    (hu : 0 ≤ u) (h : Signals V T atRole u) (hp : PairCap V atRole) :
    u^2 * (a^2 * (∑ p ∈ V, trace (field atRole v p))^2) ≤
      (V.card : ℝ) * (1440 * L^2 * squareSum (field atRole v) T) := by
  apply (mul_le_mul_of_nonneg_left (trace_bound ha hc) (sq_nonneg u)).trans
  rw [mul_left_comm, mul_left_comm (u^2) (144*L^2)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left (cross_bound v hu h hp) (by positivity : 0 ≤ 144*L^2)).trans_eq
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_bound (ha : 0 < a) (hc : ∀ p ∈ V, Control a L (field atRole v p))
    {c n : ℝ} (hu : 0 < c) (hn : 0 < n) (hv : (V.card : ℝ) ≤ 9 * n^2)
    (h : Signals V T atRole (c*n)) (hp : PairCap V atRole) :
    (c^2*a^2) * ((∑ p ∈ V, trace (field atRole v p))/n^2)^2 ≤
      (12960 * L^2) * (squareSum (field atRole v) T / (n^2)^2) := by
  have hh := finite_bound ha hc (mul_pos hu hn).le h hp
  have ht := squareSum_nonneg (field atRole v) T
  have he := hh.trans (mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 1440 * L^2 * squareSum (field atRole v) T))
  field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith only [he]
end OrchardTriple.FiniteRank.Sweep.Dimension
end
end SourceDimensionTrace
section SourceSweepRepeat
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def batch (B : Rooted S) (D : S.Data) (n : ℕ) :=
  ((View.mk (0,0) n 0).nodes B 1).filter (B.chosen D)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_batch {n : ℕ} {p : B.Node} :
    p ∈ batch B D n ↔ p.val ∈ box 0 n ∧ B.chosen D p := by
  simp only [batch,mem_filter,mem_nodes,one_mul]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expand (_S : Patches L a δ) : ℕ :=
  ⌈5 + (mesh L a)⁻¹ + (mesh L a)⁻¹ * (1 / Patches.threshold L δ)⌉₊
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_pos (S : Patches L a δ) : 0 < expand S := by
  have hh := mesh_pos S
  have hc := S.threshold_pos
  exact Nat.ceil_pos.mpr (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extended (h : B.Good D) (Z : B.Routing) {i : B.Incident}
    {k : ℤ} {n j : ℕ} (hn : 0 < n) (hi : i.1.val ∈ box 0 n)
    (hl : B.live D (B.carrier i)) (hb : ¬ B.bad G j i.1.val)
    (he : dyad j ≤ 1) (hk : k ∈ segment n) (hT : G.start j ≤ k.natAbs) :
    (Z.point i k).val ∈ box 0 (expand S*n) := by
  have hm := mesh_pos S
  have hδ := S.threshold_pos
  have hs : ‖B.velocity D (B.carrier i)‖ ≤ 1 / Patches.threshold L δ := by
    have hu := h.live_bound hl
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by unfold velocity; dsimp; linarith [abs_nonneg (B.wy D (B.carrier i))])
      (by unfold velocity; dsimp; linarith [abs_nonneg (B.wx D (B.carrier i))])
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  let c := (k:ℝ) • ((mesh L a)⁻¹ • B.velocity D (B.carrier i))
  have hc : ‖c‖ ≤ n * ((mesh L a)⁻¹ * (1 / Patches.threshold L δ)) := by
    unfold c
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm)]
    exact mul_le_mul (inside.mp hk) (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity) (by positivity)
  have he' : ‖indexReal ((Z.point i k).val - i.1.val) - c‖ ≤ 4 + (mesh L a)⁻¹*n := by
    refine (index_error h Z hb hT).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) he
      |>.trans (inside.mp hk)) (by positivity)
  rw [← index_le,Nat.cast_mul]
  have hid : indexReal ((Z.point i k).val - 0) = (indexReal ((Z.point i k).val - i.1.val)
      - c + c) + indexReal (i.1.val-0) := by
    rw [sub_add_cancel,← indexReal_add,sub_add_sub_cancel]
  rw [hid]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add he' hc)) (index_le.mpr hi)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  linarith only [hr]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem batches (G : Schedule D.tests) :
    ∃ K : ℕ, 0<K ∧ ∃ c : ℝ, 0<c ∧ ∀ {B : Rooted S}, B.Rich G →
      ∃ V : ℕ → Finset B.Node, (∀ n, V n ⊆ batch B D n) ∧
        Tendsto (fun n => ((batch B D n \ V n).card:ℝ)/(n:ℝ)^2) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ p ∈ V n, ∀ r,
          c*n ≤ (((batch B D (K*n)).filter fun b => B.atRole b r = B.atRole p r).card:ℝ) := by
  have hc := S.threshold_pos
  refine ⟨expand S,expand_pos S,Patches.threshold L δ*1/8,by positivity,?_⟩
  intro B h
  obtain ⟨Z⟩ := h.good.routing
  have ht : Thin (fun j p => gate (B.bad G j p)) :=
    ⟨.of_forall fun _ _ => gate_nonneg _,h.sparse.mono fun _ ⟨c,hc,hc'⟩ => ⟨c,hc,hc'.1⟩⟩
  obtain ⟨ν,hν,hb,hm⟩ := global.thin _ ht G.start
  let V (n : ℕ) := (batch B D n).filter (fun p => ¬ B.bad G (ν n) p.val)
  refine ⟨V,fun _ => filter_subset _ _,?_,?_⟩
  · apply squeeze_zero' (.of_forall fun _ => by positivity) _ (hm 1)
    refine .of_forall fun n => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [gate_sum,one_mul]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro p hp
    obtain ⟨hp,he⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨(mem_batch.mp hp).1,Classical.byContradiction fun hh => he (mem_filter.mpr ⟨hp,hh⟩)⟩
  have hh := (dyad_zero.comp hν).mul_const (2*(1:ℕ):ℝ)
  rw [zero_mul] at hh
  filter_upwards [eventually_ge_atTop (8:ℕ),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (dyad_zero.comp hν).eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds (by positivity : 0 < Patches.threshold L δ*1/16))]
    with n hn hT he hs
  have hn' : 0 < n := by omega
  intro p hp r
  let w := View.mk (0,0) n (ν n)
  obtain ⟨hp,hb'⟩ := mem_filter.mp hp
  obtain ⟨hp,hp'⟩ := mem_batch.mp hp
  have hl := h.good.chosen_live hp' r
  have hi : Anchor w G 1 (p,r) :=
    ⟨hl,mem_nodes.mpr (by rw [one_mul]; exact hp),hb'⟩
  obtain ⟨W,hcard,hW⟩ := steps_interval h.good Z hi (N := 1) (u := 0)
    hn' zero_lt_one (by norm_num) (by rw [one_mul]; exact_mod_cast hn)
    ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (le_of_lt hT)) (le_of_lt hs)
  apply hcard.trans
  rw [← card_image_of_injective W (Z.site_injective (p,r))]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨hk,ht,_,hp'⟩ := hW k hk
  rw [one_mul] at hk
  exact mem_filter.mpr ⟨mem_batch.mpr ⟨extended h.good Z (i := (p,r)) hn' hp hl hb'
    (le_of_lt he) hk ht,hp'⟩,Z.point_label _ _⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepRepeat
section SourceSweepBatch
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quad_card (n : ℕ) (z : Bool × Bool) : ((quad n z).card:ℝ) = (n:ℝ)^2 := by
  have hh := (quad_sum n z (fun _ => 1)).trans (signed_sum n z.1 z.2 _).symm
  rw [corner_sum] at hh
  simpa [sq] using hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover_difference (n : ℕ) {u : Index → ℝ} {M : ℝ} (hb : ∀ p, |u p| ≤ M) :
    |(∑ p ∈ box 0 n, u p) - ∑ z, ∑ p ∈ quad (n+1) z, u p| ≤ M * (4*n+3) := by
  have h₁ := sum_cover _ _ _ (fun p => M+u p) (fun i => by
    linarith only [(abs_le.mp (hb i)).1]) (signed_cover n)
  have h₂ := sum_cover _ _ _ (fun p => M-u p) (fun i => sub_nonneg.mpr (abs_le.mp (hb i)).2)
    (signed_cover n)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_box,quad_card,
    card_univ,Fintype.card_prod,Fintype.card_bool] at h₁ h₂
  push_cast at h₁ h₂
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem box_limit {u : Index → ℝ} {M c : ℝ} (hb : ∀ p, |u p| ≤ M)
    (h : RectMean u c) :
    Tendsto (fun n : ℕ => (∑ p ∈ box 0 n, u p) / (n:ℝ)^2) atTop (𝓝 (4*c)) := by
  have hh (z : Bool × Bool) : Tendsto (fun n : ℕ => (∑ p ∈ quad (n+1) z, u p) /
      (n:ℝ)^2) atTop (𝓝 c) := by
    have hu : Tendsto (fun n : ℕ => rectangle u z.1 z.2 (n+1) (n+1)) atTop (𝓝 c) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      obtain ⟨m,hm⟩ := h z.1 z.2 ε he
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [Real.dist_eq]
      exact hm _ (by omega) _ (by omega)
    have hv := hu.mul ((inv_nat.const_add 1).pow 2)
    rw [add_zero,one_pow,mul_one] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [quad_sum]
    push_cast
    field_simp
  have ht := tendsto_finsetSum univ (fun z _ => hh z)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,← sum_div] at ht
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num] at ht
  have hz := ((inv_nat.const_mul 4).add ((inv_nat.pow 2).const_mul 3)).const_mul M
  norm_num at hz
  refine close_limit ht 1 fun ε hε => ?_
  filter_upwards [hz.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n he hn
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),one_mul]
  apply le_trans (div_le_div_of_nonneg_right (cover_difference n hb) (sq_nonneg _))
  apply le_trans _ (le_of_lt he)
  exact le_of_eq (by field_simp)
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem batch_limit (h : B.MarkRegular D v) (f : (Fin 3 → Fin d → ℝ) → ℝ)
    (hf : Continuous f) :
    ∃ μ : ℝ, Tendsto (fun n => (∑ p ∈ batch B D n, f (v ∘ B.atRole p)) / (n:ℝ)^2)
      atTop (𝓝 μ) ∧ ((∀ x, 0 ≤ f x) →
        (∃ p, B.chosen D p ∧ 0 < f (v ∘ B.atRole p)) → 0 < μ) := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨c,hc',hp⟩ := h.marks f hf
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fin 3 → Fin d → ℝ) C).exists_bound_of_continuousOn
    hf.continuousOn
  have hb (p : Index) : |B.markValues D v f p| ≤ max 0 M := by
    unfold markValues cells
    split
    · dsimp only
      split
      · apply le_trans _ (le_max_right _ M)
        rw [← Real.norm_eq_abs]
        apply hM
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg hC.le).mpr fun r =>
          (pi_norm_le_iff_of_nonneg hC.le).mpr (hc _)
      exact abs_zero.trans_le (le_max_left _ _)
    exact abs_zero.trans_le (le_max_left _ _)
  refine ⟨4*c,(box_limit hb hc'.1).congr' ?_,?_⟩
  · refine .of_forall fun n => ?_
    dsimp only [batch]
    rw [sum_filter,nodes_sum,one_mul]
    rfl
  rintro hn ⟨p,hp',he⟩
  exact mul_pos (by norm_num) (hp hn p hp' he)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepBatch
section SourceDimensionBound
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Dimension
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem batch_card {V : Finset B.Node} {n : ℕ} (hn : 0 < n) (hV : V ⊆ batch B D n) :
    (V.card : ℝ) ≤ 9 * (n:ℝ)^2 := by
  have hh : V.card ≤ (2*n+1)^2 := by
    rw [← card_box 0]
    exact card_le_card_of_injOn Subtype.val (fun p hp => (mem_batch.mp (hV hp)).1)
      Subtype.val_injective.injOn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (V.card : ℝ) ≤ (2*(n:ℝ)+1)^2 := by exact_mod_cast hh
  exact h₂.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*(n:ℝ)+1 ≤ 3*n by linarith only [h₁]) 2).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem carrier_cap (V : Finset B.Node) : PairCap V B.atRole := by
  intro r s hrs i j
  by_cases hn : i = j
  · subst j
    have hh : (V.filter fun p => B.atRole p r = i ∧ B.atRole p s = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
      exact hrs (B.role_inj p (h₁.trans h₂.symm))
    rw [hh, card_empty]
    decide
  · apply B.pair_cap hn
    intro p hp
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
    exact ⟨⟨r,h₁⟩,s,h₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem isotropic_coordinates (h : B.Good D) (hv : B.MarkRegular D v) (hs : B.Spans D v) :
    ∃ T : Fin d → Vec d, Isotropic (batch B D) (field B.atRole (transform T ∘ v)) := by
  choose g hg hp using fun x y : Vec d =>
    batch_limit hv (gramTest x y) (gramTest_continuous x y)
  have hl : Limits (batch B D) (field B.atRole v) g := hg
  apply normalize hl
  intro x hx
  apply hp x x (gramTest_nonneg x)
  obtain ⟨Z⟩ := h.routing
  by_contra! h'
  apply hx
  apply hs
  intro l hl'
  obtain ⟨p, hh, he⟩ := Z.exists_chosen h hl'
  by_contra hn
  have hh' : dot ((v ∘ B.atRole p) (B.role l)) x ≠ 0 := by
    rw [Function.comp_apply, he]
    exact hn
  exact (gramTest_pos hh').not_ge (h' p hh)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transformed_control (hr : B.Redraws D v) (T : Fin d → Vec d)
    {p : B.Node} (hp : B.chosen D p) :
    Control a L (field B.atRole (transform T ∘ v) p) := by
  refine ⟨B.slope ∘ B.atRole p, fun r => B.slope_bound _, fun r s h =>
    B.cross (i := (p,r)) (j := (p,s)) h, ?_⟩
  exact transform_redraw T (w := v ∘ B.atRole p) (hr p hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bound_real {c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : B.Good D) (hv : B.MarkRegular D v) (hr : B.Redraws D v) (hs : B.Spans D v)
    {V : ℕ → Finset B.Node} (hV : ∀ n, V n ⊆ batch B D n)
    (hl : Tendsto (fun n => ((batch B D n \ V n).card : ℝ)/(n:ℝ)^2) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, Signals (V n) (batch B D (K*n)) B.atRole (c*n)) :
    (d:ℝ) ≤ 12960 * L^2 * (K:ℝ)^4 / (c^2*a^2) := by
  obtain ⟨T, ht⟩ := isotropic_coordinates h hv hs
  let w := field B.atRole (transform T ∘ v)
  obtain ⟨C, _, hC⟩ := hv.bounded
  obtain ⟨M, _, hM⟩ := transform_bound T C
  have hb (p : B.Node) : trace (w p) ≤ M :=
    hM (v ∘ B.atRole p) (fun _ _ => hC _ _)
  have ha := (S.patch 0).pos
  have h₁ := ((ht.subset_trace hV hl hb).pow 2).const_mul (c^2*a^2)
  have h₂ := (ht.enlarged_limit hK).const_mul (12960*L^2)
  have he : c^2*a^2 * (d:ℝ)^2 ≤ 12960 * L^2 * ((K:ℝ)^4*d) := by
    apply le_of_tendsto_of_tendsto h₁ h₂
    filter_upwards [hu, eventually_gt_atTop 0] with n hn hn'
    exact scaled_bound ha
      (fun p hp => transformed_control hr T (mem_batch.mp (hV n hp)).2)
      hc (Nat.cast_pos.mpr hn') (batch_card hn' (hV n)) hn (carrier_cap _)
  rw [le_div_iff₀ (by positivity : 0 < c^2*a^2)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, Nat.cast_zero, zero_mul]
    positivity
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : 0 < (d:ℝ))
    linarith only [he]
end Dimension
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniform_dimension (G : Schedule D.tests) :
    ∃ dmax : ℕ, ∀ {B : Rooted S} {d : ℕ}, B.Rich G → ∀ v : B.Decoration d,
      B.MarkRegular D v → B.Redraws D v → B.Spans D v → d ≤ dmax := by
  obtain ⟨K, hK, c, hc, h⟩ := batches G
  obtain ⟨N, hN⟩ := exists_nat_gt (12960 * L^2 * (K:ℝ)^4 / (c^2*a^2))
  refine ⟨N, ?_⟩
  intro B d hb v hv hr hs
  obtain ⟨V, hV, hl, hu⟩ := h hb
  have he := Dimension.bound_real hK hc hb.good hv hr hs hV hl hu
  exact Nat.cast_le.mp (he.trans hN.le)
end OrchardTriple.FiniteRank.Sweep
end
end SourceDimensionBound
section SourceFiniteSelection
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {q : ℕ → Index}
open Patches.Data
variable {d : ℕ} {v : B.Decoration d} {w : B'.Decoration d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MostCenters.congr {J : ℕ} {E : ℕ → Set Index} {P Q : ℕ → Index → Prop}
    (h : MostCenters J E P) (he : ∀ᶠ n in U, P n = Q n) : MostCenters J E Q := by
  intro ε hε
  filter_upwards [h ε hε,he] with n hn hk
  rw [← hk]
  exact hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ListData.reproduces (h : ListData G B v)
    (hmax : ¬∃ B' : Rooted S, ∃ w' : B'.Decoration (d+1), ListData G B' w') :
    B.Reproduces D v := by
  intro K hK
  obtain ⟨C,hC,hc⟩ := h.spans.coefficient K
  refine ⟨C,hC,?_⟩
  intro J E z hz hg t ε hε
  let u := fun n => if ∀ p r, |z n p r| ≤ K then z n else 0
  have hu (n) (p) (r) : |u n p r| ≤ K := by
    unfold u
    split
    · rename_i hn
      exact hn p r
    · simpa using hK.le
  have he : ∀ᶠ n in U, z n = u n := hz.mono fun _ hn => (if_pos hn).symm
  have hh : ∀ t : ℕ, ∀ ε : ℝ, 0 < ε →
      MostCenters J E (fun n q => B.GoodNear D (u n) q t ε) :=
    fun t ε hε => (hg t ε hε).congr (he.mono fun _ hn => by rw [hn])
  have hfit : MostCenters J E (fun n q => B.FitsNear D v C (u n) q t ε) := by
    by_contra hf
    exact hmax (h.augment hK hc hu hh hε hf)
  exact hfit.congr (he.mono fun _ hn => by rw [hn])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ListData.regular (h : ListData G B v) : B.MarkRegular D v := by
  obtain ⟨P,_,_⟩ := h.root.rich.physical h.root.trace
  exact (P.measured h.measured).regular
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem select_list (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ListData G B v ∧ B.Reproduces D v := by
  obtain ⟨m,hm⟩ := Sweep.uniform_dimension G
  let A := fun n => ∃ B : Rooted S, ∃ v : B.Decoration n, ListData G B v
  have hmax {n} (h : A n) : n ≤ m := by
    obtain ⟨_,v,hv⟩ := h
    exact hm hv.root.rich v hv.regular hv.redraws hv.spans
  obtain ⟨B,hB⟩ := first_list G
  have h₂ : A 2 := ⟨B,_,hB⟩
  let V := (range (m+1)).filter A
  have hh (n) : n ∈ V ↔ A n := ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax h)),h⟩⟩
  have hv : V.Nonempty := ⟨2,(hh _).mpr h₂⟩
  let d := V.max' hv
  obtain ⟨B,v,h⟩ := (hh d).mp (Finset.max'_mem _ _)
  exact ⟨d,B,v,h,h.reproduces (fun he =>
    (Nat.lt_succ_self d).not_ge (Finset.le_max' _ _ ((hh _).mpr he)))⟩
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteSelection
end
section
section SourceSlopeGenerate
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Slope
variable {Site Label σ : Type*}
open Polynomial
variable {atRole : Site → Fin 3 → Label} {m h : Label → ℝ}
    {v : Label → σ → ℝ} {D d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem piece_factor (q : Polynomial ℝ) (hd : q.natDegree ≤ d) (m h x : ℝ) :
    piece (d+1) ((X - C m) * q) x (m*x+h) = h * piece d q x (m*x+h) := by
  let y := m*x+h
  have hx : piece (d+1) (X*q) x y = y * piece d q x y := by
    rw [piece,piece,sum_range_succ',coeff_X_mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_X_mul,Nat.add_sub_add_right,pow_succ]
    ring
  have hc : piece (d+1) (C m*q) x y = m*x * piece d q x y := by
    rw [piece,piece,sum_range_succ,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le hd),mul_zero,zero_mul,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have he : d+1-j = d-j+1 := by rw [mem_range] at hj; omega
    rw [coeff_C_mul,he,pow_succ]
    ring
  have he : piece (d+1) ((X - C m) * q) x y =
      piece (d+1) (X*q) x y - piece (d+1) (C m*q) x y := by
    simp only [piece,sub_mul,coeff_sub,sum_sub_distrib]
  rw [he,hx,hc]
  unfold y
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem piece_add (p q : Polynomial ℝ) (d : ℕ) (h x y : ℝ) :
    piece d (p + C h * q) x y = piece d p x y + h * piece d q x y := by
  simp only [piece,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [coeff_add,coeff_C_mul]; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_scaling {u k : Label → ℝ} (hu : u ∈ redrawings atRole m)
    (hk : ∀ e, ∃ t, ∀ j, k (atRole e j) = t) :
    u * k ∈ redrawings atRole m := by
  rw [redraw_iff] at hu ⊢
  intro e
  obtain ⟨t,ht⟩ := hk e
  have he : (u*k) ∘ atRole e = t • (u ∘ atRole e) := by
    funext j
    simp only [Function.comp_apply,Pi.mul_apply,ht,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_smul,hu e,smul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.absorb (H : Frame atRole m v D) (hh : h ∈ redrawings atRole m)
    {target : Label → ℝ → ℝ} (hp : Reduced atRole m h v d target) :
    ∃ (P : ℕ → Label → Polynomial ℝ) (Q : Label → Polynomial ℝ),
      (∀ r < d, ∀ j, (fun i => (P r i).coeff j) ∈ redrawings atRole m) ∧
      (∀ j, (fun i => (Q i).coeff j) ∈ redrawings atRole m) ∧
      ∀ i x, target i x = (∑ r ∈ range d, piece r (P r i) x (m i * x + h i)) +
        piece d (Q i) x (m i * x + h i) := by
  obtain ⟨P,hc,ht,he⟩ := hp
  let q := fun i => P (d+1) i /ₘ (X - C (m i))
  have hq (e : Site) : ∃ t : Polynomial ℝ, t.natDegree ≤ d ∧
      (∀ j, P (d+1) (atRole e j) = (X - C (m (atRole e j))) * t) ∧
      ∀ j, q (atRole e j) = t := by
    obtain ⟨t,hd,hf⟩ := ht e
    refine ⟨t,hd,hf,fun j => ?_⟩
    unfold q
    rw [hf,mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  let Q := fun i => P d i + C (h i) * q i
  refine ⟨P,Q,fun r hr j => H.redraw_linear (hc _ (by omega) j),?_,?_⟩
  · intro j
    have hr : h * (fun i => (q i).coeff j) ∈ redrawings atRole m := by
      apply redraw_scaling hh
      intro e
      obtain ⟨t,_,_,hf⟩ := hq e
      exact ⟨t.coeff j,fun r => congrArg (fun p : Polynomial ℝ => p.coeff j) (hf r)⟩
    simp only [Q,coeff_add,coeff_C_mul]
    exact Submodule.add_mem _ (H.redraw_linear (hc _ (Nat.le_succ d) j)) hr
  · intro i x
    obtain ⟨e,j,rfl⟩ := H.used i
    obtain ⟨t,hd,hf,hq⟩ := hq e
    unfold Q
    rw [he,sum_range_succ,sum_range_succ,hf,hq,piece_factor _ hd,piece_add,add_assoc]
variable {Y : Site → ℝ × ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.generate_one (H : Frame atRole m v D) (hi : Incident atRole Y m h)
    (hp : AffineRepresented atRole Y m h v D) : GeneratedOne atRole Y m h := by
  intro f g hfg
  obtain ⟨P,Q,hp,hq,he⟩ := H.absorb (redraw_offset _ _ _ _ hi)
    (H.reduce (by have := H.high; omega) (hp f g hfg))
  let u := fun i => (P 0 i).coeff 0
  let v' := fun i => (Q i).coeff 0
  let w := fun i => (Q i).coeff 1
  have hc (i) : f i = u i + h i * w i ∧ g i = v' i + m i * w i := by
    have e₀ := he i 0
    have e₁ := he i 1
    norm_num [piece,sum_range_succ] at e₀ e₁
    unfold u v' w
    constructor <;> linarith
  exact ⟨u,hp 0 (by decide) 0,v',hq 0,w,hq 1,funext fun i => (hc i).1,
    funext fun i => (hc i).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Frame.generate_zero (H : Frame atRole m v D)
    (hp : ConstantRepresented atRole m h v D) {f : Label → ℝ}
    (hf : f ∈ redrawings atRole m) :
    ∃ a b : Label → ℝ, a ∈ evalOn v 1 ∧ b ∈ evalOn v 1 ∧
      (∀ e, ∃ t, ∀ j, b (atRole e j) = t) ∧ f = a + h * b := by
  obtain ⟨P,hc,ht,he⟩ := H.reduce (by have := H.high; omega) (hp f hf)
  refine ⟨fun i => (P 0 i).coeff 0, fun i => (P 1 i).coeff 1, hc 0 (by decide) 0,
    hc 1 (by decide) 1, ?_, ?_⟩
  · intro e
    obtain ⟨q,hq,hf⟩ := ht e
    refine ⟨q.coeff 0, fun j => ?_⟩
    change (P (0+1) (atRole e j)).coeff (0+1) = _
    rw [hf,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq),mul_zero,sub_zero]
  · funext i
    obtain ⟨e,j,rfl⟩ := H.used i
    obtain ⟨q,hq,hf⟩ := ht e
    have hh := he (atRole e j) 0
    rw [sum_range_succ,hf,piece_factor q hq] at hh
    simp only [Pi.add_apply,Pi.mul_apply,hf,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hq),mul_zero,sub_zero]
    simpa [piece] using hh
end OrchardTriple.FiniteRank.Slope
end
end SourceSlopeGenerate
section SourceSweepDetect
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem detectable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] {T : Set X} {W : ℕ → Set X}
    (hd : ∀ x ∈ T, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ y ∈ W n, dist y x < ε)
    (f : E → X → ℝ) (hf : Continuous (fun z : E × X => f z.1 z.2))
    (hl : ∀ (c : ℝ) a x, f (c • a) x = c * f a x)
    (ht : ∀ a, (∀ x ∈ T, f a x = 0) → a = 0) :
    ∀ᶠ n in U, ∀ a, (∀ x ∈ W n, f a x = 0) → a = 0 := by
  by_contra hn
  have hh : ∀ᶠ n in U, ∃ a : E, (∀ x ∈ W n, f a x = 0) ∧ ‖a‖ = 1 := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with n he
    push Not at he
    obtain ⟨a,ha,ha'⟩ := he
    exact ⟨‖a‖⁻¹ • a,fun x hx => by rw [hl,ha x hx,mul_zero],
      by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ‖a‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha')]⟩
  let R (n : ℕ) (a : E) := (∀ x ∈ W n, f a x = 0) ∧ ‖a‖ = 1
  let a := fun n => if h : ∃ a, R n a then h.choose else 0
  have ha : ∀ᶠ n in U, R n (a n) := by
    filter_upwards [hh] with n hn
    rw [show a n = hn.choose from dif_pos hn]
    exact hn.choose_spec
  obtain ⟨b,hb,hb'⟩ := (isCompact_sphere (0:E) 1).ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter ℕ)).map a)
    (le_principal_iff.mpr (ha.mono fun _ h => mem_sphere_zero_iff_norm.mpr h.2))
  have hb₀ : Tendsto a U (𝓝 b) := hb'
  have he : b = 0 := by
    apply ht
    intro x hx
    by_contra hn
    have hu : {z : E × X | f z.1 z.2 ≠ 0} ∈ 𝓝 (b,x) :=
      (isOpen_ne_fun hf continuous_const).mem_nhds hn
    obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hB
    obtain ⟨n,h₁,h₂,y,hy,hy'⟩ := (ha.and ((hb₀.eventually hA).and (hd x hx ε hε))).exists
    exact h (show (a n,y) ∈ A ×ˢ B from ⟨h₂,hε' (Metric.mem_ball.mpr hy')⟩) (h₁.1 y hy)
  exact zero_ne_one ((by rw [he,norm_zero] : (0:ℝ) = ‖b‖).trans
    (mem_sphere_zero_iff_norm.mp hb))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepDetect
section SourceSweepBasis
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem coordinates {T σ : Type*} [Fintype σ] (x : T → σ → ℝ) (b : ℕ) :
    ∃ (n : ℕ) (E : (Fin n → ℝ) ≃ₗ[ℝ] ↥(evalOn x b))
      (f : (Fin n → ℝ) → (σ → ℝ) → ℝ),
      Continuous (fun z : (Fin n → ℝ) × (σ → ℝ) => f z.1 z.2) ∧
      (∀ (c : ℝ) a y, f (c • a) y = c * f a y) ∧
      ∀ a i, f a (x i) = (E a).val i := by
  let V := evalOn x b
  let _ : Module.Finite ℝ V := by
    unfold V evalOn
    exact Module.Finite.map _ _
  let n := Module.finrank ℝ V
  let B := Module.finBasis ℝ V
  have hh (i : Fin n) : ∃ p : MvPolynomial σ ℝ,
      (fun t => MvPolynomial.eval (x t) p) = (B i).val := by
    obtain ⟨p,_,h⟩ := mem_evalOn.mp (B i).property
    exact ⟨p,h⟩
  choose p hp using hh
  let f := fun (a : Fin n → ℝ) (y : σ → ℝ) => ∑ i, a i * MvPolynomial.eval y (p i)
  refine ⟨n,B.equivFun.symm,f,?_,?_,?_⟩
  · exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((MvPolynomial.continuous_eval (p i)).comp continuous_snd))
  · intro c a y
    simp only [f,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  intro a t
  rw [B.equivFun_symm_apply,Submodule.coe_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  exact congrArg (a i * ·) (congrFun (hp i) t)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def stableOn {T σ : Type*} (x : T → σ → ℝ) (I : Finset T) (h : T → ℝ) : Prop :=
  ∀ f g k : T → ℝ, f ∈ evalOn x 4 → g ∈ evalOn x 4 → k ∈ evalOn x 4 →
    (∀ i ∈ I, f i + h i * g i + (h i)^2 * k i = 0) → f = 0 ∧ g = 0 ∧ k = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem quad_coeffs (a b c : ℝ)
    (h : ∀ t : ℝ, |t| < 1 → a+t*b+t^2*c=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := h 0 (by norm_num)
  have h₁ := h (1/2) (by norm_num)
  have h₂ := h (-1/2) (by norm_num)
  constructor
  · linarith
  constructor <;> linarith
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepBasis
section SourceSweepStable
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem stable {T σ : Type*} [Fintype σ] (x : T → σ → ℝ)
    (I : ℕ → Finset T) (h : ℕ → T → ℝ)
    (hd : ∀ i, ∀ t : ℝ, |t| < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ l ∈ I n,
      dist (x l) (x i) < ε ∧ |h n l - t| < ε) :
    ∀ᶠ n in U, stableOn x (I n) (h n) := by
  let T₀ : Set ((σ → ℝ) × ℝ) := {y | ∃ i, y.1 = x i ∧ |y.2| < 1}
  let W (n : ℕ) : Set ((σ → ℝ) × ℝ) := {y | ∃ i ∈ I n, y = (x i,h n i)}
  have hm : ∀ y ∈ T₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∃ z ∈ W n, dist z y < ε := by
    rintro ⟨y,t⟩ ⟨i,rfl,ht⟩ ε he
    filter_upwards [hd i t ht ε he] with n hn
    obtain ⟨l,hl,hx,ht'⟩ := hn
    exact ⟨(x l,h n l),⟨l,hl,rfl⟩,by
      rw [Prod.dist_eq,Real.dist_eq]
      exact max_lt hx ht'⟩
  obtain ⟨b,E,f,hf,hs,he⟩ := coordinates x 4
  let F (a : Fin 3 → Fin b → ℝ) (y : (σ → ℝ) × ℝ) :=
    f (a 0) y.1 + y.2 * f (a 1) y.1 + y.2^2 * f (a 2) y.1
  have hc : Continuous (fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => F z.1 z.2) := by
    have hu (j : Fin 3) : Continuous
        (fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => f (z.1 j) z.2.1) :=
      hf.comp (f := fun z : (Fin 3 → Fin b → ℝ) × ((σ → ℝ) × ℝ) => (z.1 j,z.2.1)) (by fun_prop)
    exact ((hu 0).add (continuous_snd.snd.mul (hu 1))).add
      ((continuous_snd.snd.pow 2).mul (hu 2))
  have hl (c : ℝ) (a : Fin 3 → Fin b → ℝ) (y : (σ → ℝ) × ℝ) :
      F (c • a) y = c * F a y := by
    simp only [F,Pi.smul_apply,hs]
    ring
  have ht (a : Fin 3 → Fin b → ℝ) (ha : ∀ y ∈ T₀, F a y = 0) : a = 0 := by
    have hu (i : T) : (E (a 0)).val i = 0 ∧ (E (a 1)).val i = 0 ∧ (E (a 2)).val i = 0 := by
      apply quad_coeffs
      intro t ht
      simpa only [F,he] using ha (x i,t) ⟨i,rfl,ht⟩
    funext j
    apply E.injective
    rw [Pi.zero_apply,map_zero]
    apply Subtype.ext
    funext i
    fin_cases j
    · exact (hu i).1
    · exact (hu i).2.1
    · exact (hu i).2.2
  filter_upwards [detectable hm F hc hl ht] with n hn
  intro u v w hu hv hw hz
  let a := ![E.symm ⟨u,hu⟩, E.symm ⟨v,hv⟩, E.symm ⟨w,hw⟩]
  have ha₀ : a 0 = E.symm ⟨u,hu⟩ := rfl
  have ha₁ : a 1 = E.symm ⟨v,hv⟩ := rfl
  have ha₂ : a 2 = E.symm ⟨w,hw⟩ := rfl
  have ha : a = 0 := by
    apply hn
    rintro _ ⟨i,hi,rfl⟩
    simp only [F,he,ha₀,ha₁,ha₂,
      E.apply_symm_apply]
    exact hz i hi
  have hh (j : Fin 3) : (E (a j)).val = 0 := by rw [ha,Pi.zero_apply,map_zero];rfl
  simpa only [ha₀,ha₁,ha₂,
    E.apply_symm_apply] using And.intro (hh 0) (And.intro (hh 1) (hh 2))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepStable
end
section
section SourceDeriv
open scoped Classical IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace OrchardTriple
variable {L : Type*} [Field L] [CharZero L]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem smooth_adjoin (S : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ S) L := by
  let R := Algebra.adjoin ℚ S
  let K := IntermediateField.adjoin ℚ S
  have : Algebra.FormallySmooth R K :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth K L := by
    obtain ⟨B,hB⟩ := exists_isTranscendenceBasis K L
    have := hB.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hB.1
  exact Algebra.FormallySmooth.comp R K L
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open TrivSqZeroExt in
theorem lift_derivation (R : Subalgebra ℚ L)
    [Algebra.FormallySmooth R L] (φ : R →ₐ[ℚ] TrivSqZeroExt L L)
    (hφ : ∀ a : R, (φ a).fst = (a : L)) :
    ∃ D : Derivation ℚ L L, ∀ a : R, D a = (φ a).snd := by
  let _ : Algebra R (TrivSqZeroExt L L) := φ.toRingHom.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[R] L :=
    { (fstHom ℚ L L).toRingHom with commutes' := hφ }
  have hg : Function.Surjective g := fun x => ⟨inl x, rfl⟩
  have hk : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq L L⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R L) g hg hk
  have hF (x : L) : (F x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) g hg hk x
  let d : L →ₗ[ℚ] L :=
    ((sndHom L L).toAddMonoidHom.comp F.toRingHom.toAddMonoidHom).toRatLinearMap
  have h1 : d 1 = 0 := by
    change (F 1).snd = 0
    rw [map_one]
    rfl
  have hm (x y : L) : d (x * y) = x • d y + y • d x := by
    change (F (x * y)).snd = x • (F y).snd + y • (F x).snd
    rw [map_mul, snd_mul, hF, hF, op_smul_eq_smul]
  refine ⟨⟨d,h1,hm⟩, fun a => ?_⟩
  change (F (algebraMap R L a)).snd = (φ a).snd
  rw [F.commutes]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exists_derivation_of_independent {ι : Type*} {v : ι → L}
    (hv : AlgebraicIndependent ℚ v) (f : ι → L) :
    ∃ D : Derivation ℚ L L, ∀ i, D (v i) = f i := by
  let R := Algebra.adjoin ℚ (Set.range v)
  have : Algebra.FormallySmooth R L := smooth_adjoin _
  let M : ι → TrivSqZeroExt L L := fun i => ⟨v i, f i⟩
  let H : MvPolynomial ι ℚ →ₐ[ℚ] TrivSqZeroExt L L := MvPolynomial.aeval M
  let φ : R →ₐ[ℚ] TrivSqZeroExt L L := H.comp hv.aevalEquiv.symm.toAlgHom
  have hX (i : ι) : H (MvPolynomial.X i) = M i := MvPolynomial.aeval_X M i
  have hH : (TrivSqZeroExt.fstHom ℚ L L).comp H = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, hX, MvPolynomial.aeval_X]
    rfl
  have hφ (a : R) : (φ a).fst = (a : L) := by
    obtain ⟨p, rfl⟩ := hv.aevalEquiv.surjective a
    change (H (hv.aevalEquiv.symm (hv.aevalEquiv p))).fst = _
    rw [AlgEquiv.symm_apply_apply, hv.aevalEquiv_apply_coe]
    exact DFunLike.congr_fun hH p
  obtain ⟨D,hD⟩ := lift_derivation R φ hφ
  refine ⟨D,fun i => ?_⟩
  have hi := hD (hv.aevalEquiv (MvPolynomial.X i))
  change D (hv.aevalEquiv (MvPolynomial.X i) : L) =
    (H (hv.aevalEquiv.symm (hv.aevalEquiv (MvPolynomial.X i)))).snd at hi
  rw [hv.aevalEquiv_apply_coe, MvPolynomial.aeval_X, AlgEquiv.symm_apply_apply, hX] at hi
  exact hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem algebraic_of_deriv {x : L} (h : ∀ D : Derivation ℚ L L, D x = 0) : IsAlgebraic ℚ x := by
  by_contra ht
  have ha : AlgebraicIndependent ℚ (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr ht
  obtain ⟨D,hD⟩ := exists_derivation_of_independent ha (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
end OrchardTriple
end
end SourceDeriv
section SourceAlgebraic
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Gauge
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Der := Derivation ℚ ℝ ℝ
variable {J : Type*} (w : Der → J → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Proportional (i j : J) : Prop :=
  ∃ q : ℝ, q ≠ 0 ∧ ∀ D, D q = (w D i - w D j) * q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def relation : Setoid J where
  r := Proportional w
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · exact fun i => ⟨1,one_ne_zero,fun D => by simp⟩
    · rintro i j ⟨q,hq,h⟩
      refine ⟨q⁻¹,inv_ne_zero hq,fun D => ?_⟩
      rw [D.leibniz_inv,smul_eq_mul,h]
      field_simp
      ring
    · rintro i j k ⟨q,hq,h⟩ ⟨q',hq',h'⟩
      refine ⟨q*q',mul_ne_zero hq hq',fun D => ?_⟩
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,h,h']
      ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scales :
    ∃ s : J → ℝ, (∀ i, s i ≠ 0) ∧ ∀ i j (q : ℝ),
      (∀ D, D q = (w D i - w D j) * q) → IsAlgebraic ℚ (q*s j/s i) := by
  let R := relation w
  let c (i : J) := Quotient.out (Quotient.mk R i)
  have he (i : J) : Proportional w i (c i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk R i)).symm
  choose s hs hD using he
  refine ⟨s,hs,?_⟩
  intro i j q h
  by_cases hq : q = 0
  · apply algebraic_of_deriv
    intro D
    simp [hq]
  have hc : c i = c j := congrArg Quotient.out
    (show Quotient.mk R i = Quotient.mk R j from Quotient.sound ⟨q,hq,h⟩)
  apply algebraic_of_deriv
  intro D
  rw [D.leibniz_div,D.leibniz,h,hD,hD,hc]
  simp only [smul_eq_mul]
  ring
end Gauge
open Gauge
variable {Site Label : Type*} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weight (a : Site → Fin 3 → Label) (m : Label → ℝ) (e : Site) (r : Fin 3) :=
  (m (a e r) - m (a e 0)) / (m (a e 1) - m (a e 0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem motion_deriv (hi : Incident a X m h) (hg : GeneratedOne a X m h) (D : Der) :
    ∃ w ∈ redrawings a m, (D ∘ m) - m*w ∈ redrawings a m := by
  have ha : AffineSection a X m (D ∘ h) (D ∘ m) := by
    intro e
    have hde (r : Fin 3) : (D ∘ h) (a e r) + (D ∘ m) (a e r) * (X e).1 =
        D (X e).2 + (-D (X e).1) * (m ∘ a e) r := by
      simp only [Function.comp_apply,hi e r,map_add,D.leibniz,smul_eq_mul]
      ring
    dsimp only
    simp_rw [hde]
    exact detTest_affine _ _ _
  obtain ⟨_,_,u,hu,w,hw,_,he⟩ := hg _ _ ha
  exact ⟨w,hw,by rw [he,add_sub_cancel_right]; exact hu⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_eq (ht : ∀ e, Function.Injective (m ∘ a e))
    {z : Label → ℝ} (hz : z ∈ redrawings a m) (e : Site) (r : Fin 3) :
    z (a e r) = z (a e 0) + weight a m e r * (z (a e 1) - z (a e 0)) :=
  detTest_join (redraw_iff.mp hz e) ((ht e).ne (by decide)) r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_mul (ht : ∀ e, Function.Injective (m ∘ a e)) (e : Site) (r : Fin 3) :
    m (a e r) - m (a e 0) = weight a m e r * (m (a e 1) - m (a e 0)) := by
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ((ht e).ne (by decide)))).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_deriv (ht : ∀ e, Function.Injective (m ∘ a e)) {D : Der} {w : Label → ℝ}
    (hw : w ∈ redrawings a m) (hu : (D ∘ m) - m*w ∈ redrawings a m)
    (e : Site) (r : Fin 3) :
    D (weight a m e r) = (w (a e r) - w (a e 1)) * weight a m e r ∧
    D (1 - weight a m e r) = (w (a e r) - w (a e 0)) * (1 - weight a m e r) := by
  have hb : m (a e 1) - m (a e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have he := weight_eq ht hu e r
  have hv := weight_eq ht hw e r
  simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply] at he
  have hh := congrArg D (weight_mul ht e r)
  simp only [map_sub,D.leibniz,smul_eq_mul] at hh
  have hd : D (weight a m e r) = (w (a e r) - w (a e 1)) * weight a m e r := by
    apply mul_right_cancel₀ hb
    linear_combination he - hh + w (a e r) * weight_mul ht e r + m (a e 0) * hv
  refine ⟨hd,?_⟩
  rw [map_sub,D.map_one_eq_zero,hd]
  linear_combination -hv
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem algebraic_weights (hi : Incident a X m h) (hg : GeneratedOne a X m h)
    (ht : ∀ e, Function.Injective (m ∘ a e)) :
    ∃ s : Label → ℝ, (∀ i, s i ≠ 0) ∧ ∀ e r,
      IsAlgebraic ℚ ((1-weight a m e r) * s (a e 0) / s (a e r)) ∧
      IsAlgebraic ℚ (weight a m e r * s (a e 1) / s (a e r)) := by
  choose w hw hu using motion_deriv hi hg
  obtain ⟨s,hs,h⟩ := scales w
  exact ⟨s,hs,fun e r =>
    ⟨h _ _ _ (fun D => (weight_deriv ht (hw D) (hu D) e r).2),
    h _ _ _ (fun D => (weight_deriv ht (hw D) (hu D) e r).1)⟩⟩
end OrchardTriple.FiniteRank
end
end SourceAlgebraic
section SourcePerturb
open Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.Correction
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pseudoinverse (D : E →ₗ[ℝ] F) :
    ∃ R : F →ₗ[ℝ] E, ∀ e, D (R (D e)) = D e := by
  obtain ⟨A,hA⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨B,hB⟩ := D.range.subtype.exists_leftInverse_of_injective D.range.ker_subtype
  refine ⟨A.comp B,fun e => ?_⟩
  have hh : B (D e) = D.rangeRestrict e := LinearMap.congr_fun hB (D.rangeRestrict e)
  rw [LinearMap.comp_apply,hh]
  exact congrArg Subtype.val (LinearMap.congr_fun hA (D.rangeRestrict e))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem split_kernel (D : E →ₗ[ℝ] G) (J : F →ₗ[ℝ] E) (h : D.ker ≤ J.range) :
    ∃ (R : G →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F),
      (∀ e, D (R (D e)) = D e) ∧ ∀ e, R (D e) + J (Q e) = e := by
  obtain ⟨R,hR⟩ := pseudoinverse D
  obtain ⟨K,hK⟩ := pseudoinverse J
  refine ⟨R,K.comp (LinearMap.id - R.comp D),hR,fun e => ?_⟩
  have hm : e - R (D e) ∈ D.ker := LinearMap.mem_ker.mpr (by rw [map_sub,hR,sub_self])
  obtain ⟨u,hu⟩ := h hm
  change R (D e) + J (K (e - R (D e))) = e
  rw [← hu,hK,hu,add_sub_cancel]
variable [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem op_limit (A : ι → E →ₗ[ℝ] E) (h : ∀ e, Tendsto (fun n => A n e) l (𝓝 e)) :
    Tendsto (fun n => (A n).toContinuousLinearMap) l (𝓝 (1 : E →L[ℝ] E)) := by
  let b := Module.finBasis ℝ E
  let Φ : (Fin (Module.finrank ℝ E) → E) →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap
  have he (f : E →ₗ[ℝ] E) : Φ (fun i => f (b i)) = f.toContinuousLinearMap := by
    change LinearMap.toContinuousLinearMap (b.constr ℝ _) = _
    rw [b.constr_self]
  have hid : Φ b = 1 := he LinearMap.id
  have hh : Tendsto (fun n i => A n (b i)) l (𝓝 (fun i => b i)) :=
    tendsto_pi_nhds.mpr fun i => h (b i)
  have ht := (Φ.continuous_of_finiteDimensional.tendsto b).comp hh
  simpa only [Function.comp_def,he,hid] using ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem solve_near_id (A : ι → E →ₗ[ℝ] E) (h : ∀ e, Tendsto (fun n => A n e) l (𝓝 e))
    (v : ι → E) (u : E) (hv : Tendsto v l (𝓝 u)) :
    ∃ w : ι → E, Tendsto w l (𝓝 u) ∧ ∀ᶠ n in l, A n (w n) = v n := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B (n) := (A n).toContinuousLinearMap
  have hb : Tendsto B l (𝓝 (1 : E →L[ℝ] E)) := op_limit A h
  have hu : ∀ᶠ n in l, IsUnit (B n) := hb.eventually (Units.isOpen.eventually_mem isUnit_one)
  have hi : Tendsto (fun n => Ring.inverse (B n)) l (𝓝 1) := by
    have hc : ContinuousAt Ring.inverse (1 : E →L[ℝ] E) :=
      NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)
    simpa only [Function.comp_def,Ring.inverse_one] using hc.tendsto.comp hb
  have happ : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨fun n => Ring.inverse (B n) (v n),(happ.tendsto _).comp (hi.prodMk_nhds hv),?_⟩
  filter_upwards [hu] with n hn
  change (B n * Ring.inverse (B n)) (v n) = v n
  rw [Ring.mul_inverse_cancel _ hn,one_apply_eq_self]
variable [FiniteDimensional ℝ G]

end OrchardTriple.Correction
end
end SourcePerturb
end
end
