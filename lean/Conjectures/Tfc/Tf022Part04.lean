import Mathlib
import Conjectures.Tfc.Tf022Part03

/-!
# TF-022.04. Outer profile and asymptotic constants

At the support scale the far-field coefficient cancels against the boundary
trace. Inverting the upper branch gives the profile away from the origin.
The strict lower bound on p makes its squared singularity integrable.
The two moment limits and the boundary scale then determine both rates.
-/

open TF022Prior

section
namespace T24
open TF022Prior TfcTf000 BoundaryScalar Filter Set
open scoped Topology

noncomputable def edgeValue (p r : ℝ) := boundaryNonlinearity p r (jumpValue p r)

noncomputable def solve (p r y : ℝ) := Classical.epsilon (fun s =>
  jumpValue p r < s ∧ boundaryNonlinearity p r s = y)

variable {p r y : ℝ}

theorem jump_pos (hp : 2 < p) (hpr : p < r) : 0 < jumpValue p r := by
  have hr : 0 < r := by linarith
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hr (sub_pos.mpr hp))
    (mul_pos two_pos (sub_pos.mpr hpr))) _

theorem edge_pos (hp : 2 < p) (hpr : p < r) : 0 < edgeValue p r := by
  have hj := jump_pos hp hpr
  exact add_pos (Real.rpow_pos_of_pos hj _) (Real.rpow_pos_of_pos hj _)

theorem boundary_strictMono (hp : 2 < p) (hpr : p < r) :
    StrictMonoOn (boundaryNonlinearity p r) (Ici (jumpValue p r)) := by
  have hJ := jump_pos hp hpr
  have hr2 := sub_pos.mpr (hp.trans hpr)
  have hpow : jumpValue p r ^ (r - 2) = r * (p - 2) / (2 * (r - p)) := by
    have hr : 0 < r := by linarith
    unfold jumpValue
    rw [one_div, Real.rpow_inv_rpow (by positivity) hr2.ne']
  have hcrit := strict_threshold_of_power hp hpr hJ hpow
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_boundaryNonlinearity (p:=p) (q:=r)
      (hJ.trans_le hx)).continuousAt.continuousWithinAt
  intro x hx
  have hle : jumpValue p r ≤ x := interior_subset hx
  have hx0 := hJ.trans_le hle
  rw [(hasDerivAt_boundaryNonlinearity (p:=p) (q:=r) hx0).deriv]
  refine mul_pos (Real.rpow_pos_of_pos hx0 _) ?_
  have h := Real.rpow_lt_rpow (lambdaStar_pos hp hpr).le (hcrit.trans_le hle) hr2
  rw [lambdaStar_power hp hpr,div_lt_iff₀ (sub_pos.mpr hpr)] at h
  linarith

theorem solve_spec (hp : 2 < p) (hpr : p < r) (hy : edgeValue p r < y) :
    jumpValue p r < solve p r y ∧ boundaryNonlinearity p r (solve p r y) = y := by
  unfold solve
  refine Classical.epsilon_spec (p:=fun s => jumpValue p r < s ∧ boundaryNonlinearity p r s = y) ?_
  obtain ⟨B,hB,hB'⟩ := ((eventually_ge_atTop (jumpValue p r)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hpr)).eventually (eventually_ge_atTop y))).exists
  have hJ := jump_pos hp hpr
  have hc : ContinuousOn (boundaryNonlinearity p r) (Icc (jumpValue p r) B) :=
    fun x hx => (hasDerivAt_boundaryNonlinearity (p:=p) (q:=r)
      (hJ.trans_le hx.1)).continuousAt.continuousWithinAt
  have hBy : y ≤ boundaryNonlinearity p r B :=
    hB'.trans (le_add_of_nonneg_left (Real.rpow_nonneg (hJ.trans_le hB).le _))
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hB hc (show y ∈ Icc _ _ from ⟨hy.le,hBy⟩)
  refine ⟨s,lt_of_le_of_ne hs.1 ?_,he⟩
  intro h
  exact hy.ne (h.symm ▸ he : boundaryNonlinearity p r (jumpValue p r) = y)

theorem solve_iff (hp : 2 < p) (hpr : p < r) (hy : edgeValue p r < y) (s : ℝ) :
    (jumpValue p r ≤ s ∧ boundaryNonlinearity p r s = y) ↔ s = solve p r y := by
  obtain ⟨hs,he⟩ := solve_spec hp hpr hy
  constructor
  · rintro ⟨h₁,h₂⟩
    exact (boundary_strictMono hp hpr).injOn h₁ hs.le (h₂.trans he.symm)
  · rintro rfl
    exact ⟨hs.le,he⟩

variable {ι : Type*} {l : Filter ι} {q s : ι → ℝ}

theorem tendsto_jump (hp : 2 < p) (hpr : p < r) (hq : Tendsto q l (𝓝 r)) :
    Tendsto (fun j => jumpValue p (q j)) l (𝓝 (jumpValue p r)) := by
  have hr : 0 < r := by linarith
  have hn := div_pos (mul_pos hr (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpr))
  unfold jumpValue
  apply Filter.Tendsto.rpow _ _ (Or.inl hn.ne')
  · exact (hq.mul_const _).div ((hq.sub_const _).const_mul _) (mul_pos two_pos (sub_pos.mpr hpr)).ne'
  · exact tendsto_const_nhds.div (hq.sub_const _) (sub_pos.mpr (hp.trans hpr)).ne'

theorem tendsto_edge (hp : 2 < p) (hpr : p < r) (hq : Tendsto q l (𝓝 r)) :
    Tendsto (fun j => edgeValue p (q j)) l (𝓝 (edgeValue p r)) := by
  have hJ := tendsto_jump hp hpr hq
  have h0 := jump_pos hp hpr
  exact (hJ.rpow_const (p:=2-p) (Or.inl h0.ne')).add
    (hJ.rpow (hq.sub_const p) (Or.inl h0.ne'))

/-- Bracket the inverse by two fixed points strictly above the moving jump. -/
theorem tendsto_solve (hp : 2 < p) (hpr : p < r) (hy : edgeValue p r < y)
    (hq : Tendsto q l (𝓝 r)) (hs : ∀ᶠ j in l, jumpValue p (q j) ≤ s j)
    (ht : Tendsto (fun j => boundaryNonlinearity p (q j) (s j)) l (𝓝 y)) :
    Tendsto s l (𝓝 (solve p r y)) := by
  obtain ⟨hsol,he⟩ := solve_spec hp hpr hy
  have hq' := hq.eventually (lt_mem_nhds hpr)
  have hJ := tendsto_jump hp hpr hq
  have hlim (x : ℝ) (hx : jumpValue p r < x) :
      Tendsto (fun j => boundaryNonlinearity p (q j) x) l (𝓝 (boundaryNonlinearity p r x)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.rpow (hq.sub_const p)
      (Or.inl ((jump_pos hp hpr).trans hx).ne'))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hzs⟩ := exists_between (max_lt hx hsol)
    obtain ⟨hxz,hz'⟩ := max_lt_iff.mp hz
    have hb := ((boundary_strictMono hp hpr) hz'.le hsol.le hzs).trans_eq he
    filter_upwards [hq',hs,hJ.eventually (gt_mem_nhds hz'),(hlim z hz').eventually_lt ht hb]
      with j hj hjs hjz hjb
    exact hxz.trans (((boundary_strictMono hp hj).lt_iff_lt hjz.le hjs).mp hjb)
  · intro x hx
    have hzx := hsol.trans hx
    have hb := he.symm.trans_lt ((boundary_strictMono hp hpr) hsol.le hzx.le hx)
    filter_upwards [hq',hs,hJ.eventually (gt_mem_nhds hzx),ht.eventually_lt (hlim x hzx) hb]
      with j hj hjs hjx hjb
    exact ((boundary_strictMono hp hj).lt_iff_lt hjs hjx.le).mp hjb

theorem solve_continuousAt (hp : 2 < p) (hpr : p < r) (hy : edgeValue p r < y) :
    ContinuousAt (solve p r) y := by
  apply tendsto_solve hp hpr hy (q:=fun _ => r) tendsto_const_nhds
  · filter_upwards [lt_mem_nhds hy] with z hz
    exact (solve_spec hp hpr hz).1.le
  · apply tendsto_id.congr'
    filter_upwards [lt_mem_nhds hy] with z hz
    exact (solve_spec hp hpr hz).2.symm

end T24
end

section
open TF022Prior TfcTf000 CriticalScale BoundaryScalar RadialBoundary MeasureTheory Filter Set
open scoped Topology

namespace T24

/-- At an interior point the continuous potential is squeezed by equation-valid
values from the two sides of its sphere, even for an a.e. solution. -/
theorem row {N : ℕ} {α p q R : ℝ} {v g : Profile N} {z : Space N}
    (hp : 2 < p) (h : CenteredWitness ⟨N,α,p,q⟩ g z v R)
    (x : Space N) (hx : 0 < ‖x‖) (hxR : ‖x‖ < R) :
    potential ⟨N,α,p,q⟩ v x = boundaryNonlinearity p q (v x) := by
  obtain ⟨-,⟨f,hf,he⟩,-,-,hpos,-,hg,-,-,hfloor⟩ := h
  have hpq : p < q := hg.isAdmissible.q_gt_p
  let W : WeakRadialWitness v := {
    radial := fun r => max (f r) 0
    antitone := fun _ ha _ hb hab =>
      max_le_max (hf (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb) hab) le_rfl
    nonnegative := fun _ _ => le_max_right _ _
    ae_eq := hg.isSolution.2.1.mono fun y hy => by
      change v y = max (f ‖y‖) 0
      rw [← he, max_eq_left hy] }
  let V := potential ⟨N,α,p,q⟩ v
  let B := boundaryNonlinearity p q
  have hc : ContinuousAt V x :=
    W.potential_continuousAt hg.isAdmissible hg.isSolution.1 hp (norm_pos_iff.mp hx)
  have hgood : ∀ᵐ y ∂(volume : Measure (Space N)), ‖y‖ < R → V y = B (v y) := by
    filter_upwards [hg.isSolution.2.2.2] with y hy hR
    exact boundaryNonlinearity_of_equation (hpos y hR) hy
  have near (S : Set (Space N)) (ho : IsOpen S) (hs : x ∈ closure S)
      (P : Space N → Prop) (hP : ∀ᶠ y in 𝓝 x, P y) :
      ∃ y ∈ S, P y ∧ ‖y‖ < R ∧ V y = B (v y) := by
    have hI : ∀ᶠ y in 𝓝 x, ‖y‖ < R := continuousAt_id.norm.eventually (gt_mem_nhds hxR)
    obtain ⟨O,hO,hopen,hxo⟩ := mem_nhds_iff.mp (hP.and hI)
    obtain ⟨y,heq,hy⟩ := ((volume : Measure (Space N)).dense_of_ae hgood).exists_mem_open
      (U:=O ∩ S) (hopen.inter ho) (mem_closure_iff.mp hs O hopen hxo)
    obtain ⟨hyP,hyR⟩ := hO hy.1
    exact ⟨y,hy.2,hyP,hyR,heq hyR⟩
  have hanti {a b : Space N} (ha : ‖a‖ < R) (hb : ‖b‖ < R) (hab : ‖a‖ ≤ ‖b‖) :
      B (v b) ≤ B (v a) := by
    apply (boundary_strictMono hp hpq).monotoneOn (hfloor b hb) (hfloor a ha)
    rw [he,he]
    exact hf (norm_nonneg a) (norm_nonneg b) hab
  change V x = B (v x)
  apply le_antisymm
  · by_contra! hlt
    have hs : x ∈ closure (Metric.closedBall (0 : Space N) ‖x‖)ᶜ := by
      rw [closure_compl, interior_closedBall _ hx.ne']
      simp
    obtain ⟨y,hy,hyP,hyR,hyE⟩ := near _ Metric.isClosed_closedBall.isOpen_compl hs
      (fun y => B (v x) < V y) (hc.eventually (lt_mem_nhds hlt))
    have hxy : ‖x‖ < ‖y‖ := by simpa using hy
    exact hyP.not_ge (hyE.le.trans (hanti hxR hyR hxy.le))
  · by_contra! hlt
    have hs : x ∈ closure (Metric.ball (0 : Space N) ‖x‖) := by
      rw [closure_ball _ hx.ne']
      simp
    obtain ⟨y,hy,hyP,hyR,hyE⟩ := near _ Metric.isOpen_ball hs
      (fun y => V y < B (v x)) (hc.eventually (gt_mem_nhds hlt))
    have hyx : ‖y‖ < ‖x‖ := by simpa using hy
    exact hyP.not_ge ((hanti hyR hxR hyx.le).trans hyE.ge)

end T24
end

section
open Filter MeasureTheory
open scoped Topology
namespace T24

/-- Divide the far-field expansion at a moving point by that at the
physical boundary. Both carry the same, nonzero mass coefficient. -/
theorem outer_field {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {m a b B : ℝ} {S c E J : ℕ → ℝ} {V P : ℕ → X → ℝ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hs : ∀ j, 0 < S j) (hc : ∀ j, 0 < c j) (ht : Tendsto S atTop atTop)
    (hE : Tendsto E atTop (𝓝 b))
    (htrace : Tendsto (fun j => S j ^ m * (c j * E j)) atTop (𝓝 a))
    (hedge : ∀ j x, ‖x‖ = S j → V j x = c j * E j)
    (hrel : ∀ j x, V j (S j • x) = c j * P j x)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : X, T ≤ ‖x‖ → |‖x‖^m * V j x - J j| < ε)
    (henv : ∀ᶠ j in atTop, ∀ x : X, V j x ≤ B * (1+‖x‖)^(-m)) :
    (∀ x : X, 0 < ‖x‖ → Tendsto (fun z : ℕ × X => P z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (b * ‖x‖^(-m)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ x : X, 0 < ‖x‖ →
      P j x ≤ C * ‖x‖^(-m)) := by
  let D := fun j => S j ^ m * c j
  have hd := div_pos ha hb
  have hD : Tendsto D atTop (𝓝 (a/b)) := by
    apply (htrace.div hE hb.ne').congr'
    filter_upwards [hE.eventually (lt_mem_nhds hb)] with j hj
    change 0 < E j at hj
    dsimp [D]
    field_simp
  have hJ : Tendsto J atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' := half_pos he
    obtain ⟨T,_,hfar'⟩ := hfar _ he'
    filter_upwards [hfar',ht.eventually_ge_atTop T,Metric.tendsto_nhds.mp htrace _ he'] with j hj hjt hj'
    obtain ⟨x,hx⟩ := exists_norm_eq X (hs j).le
    have h := hj x (hx.symm ▸ hjt)
    rw [hx,hedge j x hx] at h
    rw [Real.dist_eq] at hj' ⊢
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h,abs_lt.mp hj'])
  have iden (j : ℕ) (x : X) (hx : 0 < ‖x‖) :
      P j x = (‖S j • x‖ ^ m * V j (S j • x)) / D j * ‖x‖^(-m) := by
    rw [hrel,norm_smul,Real.norm_of_nonneg (hs j).le,Real.mul_rpow (hs j).le hx.le,
      Real.rpow_neg hx.le]
    have h1 := Real.rpow_pos_of_pos (hs j) m
    have h2 := Real.rpow_pos_of_pos hx m
    have h3 := hc j
    unfold D
    field_simp
  constructor
  · intro x hx
    let l : Filter (ℕ × X) := atTop ×ˢ 𝓝 x
    have h1 : Tendsto Prod.fst l atTop := tendsto_fst
    have h2 : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
    have ht' : Tendsto (fun z : ℕ × X => ‖S z.1 • z.2‖) l atTop := by
      have hu := (ht.comp h1).atTop_mul_const (half_pos hx)
      apply tendsto_atTop_mono' l _ hu
      filter_upwards [h2.norm.eventually (lt_mem_nhds (half_lt_self hx))] with z hz
      rw [norm_smul,Real.norm_of_nonneg (hs _).le]
      exact mul_le_mul_of_nonneg_left (le_of_lt hz) (hs z.1).le
    have lim : Tendsto (fun z : ℕ × X => ‖S z.1 • z.2‖^m * V z.1 (S z.1 • z.2)) l (𝓝 a) := by
      apply Metric.tendsto_nhds.mpr
      intro ε he
      obtain ⟨T,_,hT⟩ := hfar _ (half_pos he)
      filter_upwards [h1.eventually hT,ht'.eventually_ge_atTop T,
        Metric.tendsto_nhds.mp (hJ.comp h1) _ (half_pos he)] with z hz hz' hj
      have H := hz _ hz'
      change dist (J z.1) a < ε/2 at hj
      rw [Real.dist_eq] at hj ⊢
      exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp H,abs_lt.mp hj])
    have lim' := (lim.div (hD.comp h1) hd.ne').mul
      (h2.norm.rpow_const (p:=-m) (Or.inl hx.ne'))
    rw [show a / (a/b) = b by field_simp] at lim'
    apply lim'.congr'
    filter_upwards [h2.norm.eventually (lt_mem_nhds hx)] with z hz
    exact (iden z.1 z.2 hz).symm
  · refine ⟨B/(a/b/2),by positivity,?_⟩
    filter_upwards [henv,hD.eventually (lt_mem_nhds (half_lt_self hd))] with j hj hlow
    intro x hx
    rw [iden j x hx]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht0 : 0 < ‖S j • x‖ := by
      rw [norm_smul,Real.norm_of_nonneg (hs _).le]
      exact mul_pos (hs j) hx
    have htop : ‖S j • x‖^m * V j (S j • x) ≤ B := by
      apply (mul_le_mul_of_nonneg_left (hj _) (Real.rpow_nonneg ht0.le _)).trans
      rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖S j • x‖),←div_eq_mul_inv,←mul_div_assoc,
        div_le_iff₀ (by positivity : 0 < (1+‖S j • x‖)^m),mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le (by linarith) hm.le) hB.le
    exact (div_le_div_of_nonneg_right htop ((half_pos hd).trans hlow).le).trans
      (div_le_div_of_nonneg_left hB.le (half_pos hd) hlow.le)

end T24
end

section
open TF022Prior TfcTf000 BoundaryScalar MeasureTheory Filter Set
open scoped Topology

namespace T24

/-- Invert the field on the upper branch throughout the punctured unit ball.
The product filter allows the evaluation point to move with the index. -/
theorem outer_solve {N : ℕ} {p r m : ℝ} {q : ℕ → ℝ} {U P : ℕ → Profile N}
    (hp : 2 < p) (hpr : p < r) (hm : 0 < m) (hq : Tendsto q atTop (𝓝 r))
    (hfloor : ∀ j x, ‖x‖ < 1 → jumpValue p (q j) ≤ U j x)
    (heq : ∀ j x, 0 < ‖x‖ → ‖x‖ < 1 → P j x = boundaryNonlinearity p (q j) (U j x))
    (hf : ∀ x : Space N, 0 < ‖x‖ → Tendsto (fun z : ℕ × Space N => P z.1 z.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (edgeValue p r * ‖x‖^(-m)))) :
    ∃ U₀ : Profile N, (∀ x, 0 < ‖x‖ → ‖x‖ < 1 → ∀ s : ℝ,
      (jumpValue p r ≤ s ∧ boundaryNonlinearity p r s = edgeValue p r * ‖x‖^(-m)) ↔
        s = U₀ x) ∧
      (∀ x, 1 ≤ ‖x‖ → U₀ x = 0) ∧ (∀ x, 0 < ‖x‖ → ‖x‖ < 1 → 0 < U₀ x) ∧
      TendstoLocallyUniformlyOn U U₀ atTop {x | 0 < ‖x‖ ∧ ‖x‖ < 1} := by
  classical
  let y := fun x : Space N => edgeValue p r * ‖x‖^(-m)
  let S : Set (Space N) := {x | 0 < ‖x‖ ∧ ‖x‖ < 1}
  have hS : IsOpen S := by
    have h₁ : IsOpen {x : Space N | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have h₂ : IsOpen {x : Space N | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
    exact h₁.inter h₂
  have hy (x) (hx : x ∈ S) : edgeValue p r < y x := by
    apply lt_mul_of_one_lt_right (edge_pos hp hpr)
    rw [Real.rpow_neg hx.1.le, one_lt_inv₀ (Real.rpow_pos_of_pos hx.1 m)]
    exact Real.rpow_lt_one hx.1.le hx.2 hm
  let U₀ := fun x => if x ∈ S then solve p r (y x) else 0
  refine ⟨U₀, ?_, ?_, ?_, hS.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_⟩
  · intro x hx hx1 s
    rw [show U₀ x = solve p r (y x) from ite_eq_left (show x ∈ S from ⟨hx,hx1⟩)]
    exact solve_iff hp hpr (hy x ⟨hx,hx1⟩) s
  · intro x hx
    exact ite_eq_right (show x ∉ S from fun h => hx.not_gt h.2)
  · intro x hx hx1
    rw [show U₀ x = solve p r (y x) from ite_eq_left (show x ∈ S from ⟨hx,hx1⟩)]
    exact (jump_pos hp hpr).trans (solve_spec hp hpr (hy x ⟨hx,hx1⟩)).1
  intro x hx
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have h1 : Tendsto Prod.fst l atTop := tendsto_fst
  have h2 : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
  have hnear : ∀ᶠ z in l, z.2 ∈ S := h2.eventually (hS.eventually_mem hx)
  have hU : Tendsto (fun z : ℕ × Space N => U z.1 z.2) l (𝓝 (solve p r (y x))) := by
    apply tendsto_solve hp hpr (hy x hx) (hq.comp h1)
    · exact hnear.mono fun z hz => hfloor _ _ hz.2
    · exact (hf x hx.1).congr' (hnear.mono fun z hz => heq _ _ hz.1 hz.2)
  have h0 : Tendsto (fun z : ℕ × Space N => U₀ z.2) l (𝓝 (solve p r (y x))) := by
    have hlim : Tendsto (fun z : ℕ × Space N => y z.2) l (𝓝 (y x)) :=
      (h2.norm.rpow_const (p:=-m) (Or.inl hx.1.ne')).const_mul (edgeValue p r)
    apply ((solve_continuousAt hp hpr (hy x hx)).tendsto.comp hlim).congr'
    exact hnear.mono fun z hz => (ite_eq_left hz).symm
  exact (h0.prodMk_nhds hU).mono_right (nhds_le_uniformity _)

end T24
end

section
open TF022Prior TfcTf000 BoundaryScalar MeasureTheory Filter Topology Metric
namespace T24

private theorem outer_DCT {N : ℕ} {U : ℕ → Profile N} {b D : Profile N}
    (hm : ∀ j, AEStronglyMeasurable (U j) volume)
    (ht : ∀ᵐ x, Tendsto (fun j => U j x) atTop (𝓝 (b x)))
    (hi : Integrable D) (hd : ∀ᶠ j in atTop, ∀ᵐ x, (U j x)^2 ≤ D x) :
    Tendsto (fun j => eLpNorm (fun x => U j x-b x) (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    Integrable (fun x => b x ^ 2) ∧
    Tendsto (fun j => ∫ x, (U j x)^2) atTop (𝓝 (∫ x, b x ^ 2)) := by
  have hbm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hbd : ∀ᵐ x, b x ^ 2 ≤ D x := by
    obtain ⟨J,hJ⟩ := eventually_atTop.mp hd
    have hh : ∀ᵐ x, ∀ j : ℕ, J ≤ j → (U j x)^2 ≤ D x := by
      apply ae_all_iff.mpr
      intro j
      by_cases hj : J ≤ j
      · exact (hJ j hj).mono fun _ hx _ => hx
      exact ae_of_all _ fun _ hh => (hj hh).elim
    filter_upwards [hh,ht] with x hx htx
    exact le_of_tendsto (htx.pow 2) ((eventually_ge_atTop J).mono fun j hj => hx j hj)
  refine ⟨?_,hi.mono' (hbm.pow 2) ?_,?_⟩
  · have hdif : ∀ᶠ j in atTop, ∀ᵐ x, ‖(U j x-b x)^2‖ ≤ 4*D x := by
      filter_upwards [hd] with j hj
      filter_upwards [hj,hbd] with x hx hx'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (U j x+b x)]
    have hme (j) : AEStronglyMeasurable (fun x => U j x-b x) volume := (hm j).sub hbm
    have hlim : Tendsto (fun j => ∫ x, (U j x-b x)^2) atTop (𝓝 0) := by
      have hpt : ∀ᵐ x, Tendsto (fun j => (U j x-b x)^2) atTop (𝓝 0) := by
        filter_upwards [ht] with x hx
        simpa using ((hx.sub_const (b x)).pow 2)
      simpa only [integral_zero, Pi.pow_apply] using
        tendsto_integral_filter_of_dominated_convergence (fun x => 4*D x)
          (Eventually.of_forall fun j => (hme j).pow 2) hdif (hi.const_mul 4) hpt
    have hp := hlim.rpow_const (p:=(2:ℝ)⁻¹) (Or.inr (by positivity))
    have hf := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp
    rw [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0),ENNReal.ofReal_zero] at hf
    apply hf.congr'
    filter_upwards [hdif] with j hj
    have h2 : MemLp (fun x => U j x-b x) (ENNReal.ofReal 2) volume := by
      rw [show ENNReal.ofReal 2 = 2 by norm_num]
      exact (memLp_two_iff_integrable_sq (hme j)).mpr ((hi.const_mul 4).mono' ((hme j).pow 2) hj)
    rw [h2.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal zero_le_two]
    simp only [Function.comp_apply,Real.norm_eq_abs,Real.rpow_two,sq_abs]
  · simpa only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs] using hbd
  · apply tendsto_integral_filter_of_dominated_convergence D
    · exact Eventually.of_forall fun j => (hm j).pow 2
    · simpa only [Pi.pow_apply,Real.norm_eq_abs,abs_pow,sq_abs] using hd
    · exact hi
    · exact ht.mono fun _ hx => hx.pow 2

/-- Above the threshold, the exponent on the unit ball is strictly below
the dimension. The center need not have a finite pointwise limit. -/
theorem outer_limits {N : ℕ} {α p C : ℝ} {q : ℕ → ℝ} {U : ℕ → Profile N} {U₀ : Profile N}
    (hN : 1 ≤ N) (ha : 0 < α) (han : α < (N:ℝ)) (hp : 2 < p)
    (hp' : 2*((N:ℝ)+α)/N < p) (hqr : ∀ j, 2*(N:ℝ)*p/((N:ℝ)+α) < q j)
    (hm : ∀ j, AEStronglyMeasurable (U j) volume)
    (hu : ∀ j x, 0 ≤ U j x) (hz : ∀ j x, 1 ≤ ‖x‖ → U j x = 0)
    (hpos : ∀ x, 0 < ‖x‖ → ‖x‖ < 1 → 0 < U₀ x)
    (hz₀ : ∀ x, 1 ≤ ‖x‖ → U₀ x = 0)
    (hpt : ∀ x, 0 < ‖x‖ → ‖x‖ < 1 → Tendsto (fun j => U j x) atTop (𝓝 (U₀ x)))
    (hC : 0 < C)
    (hb : ∀ᶠ j in atTop, ∀ᵐ x, 0 < ‖x‖ → ‖x‖ < 1 →
      (U j x)^(q j-p) ≤ C*‖x‖^(-((N:ℝ)-α))) :
    Tendsto (fun j => eLpNorm (fun x => U j x-U₀ x) (ENNReal.ofReal 2) volume) atTop (𝓝 0) ∧
    0 < (∫ x, U₀ x ^ 2) ∧
    Tendsto (fun j => ∫ x, (U j x)^2) atTop (𝓝 (∫ x, U₀ x ^ 2)) := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hne : ∀ᵐ x : Space N, x ≠ 0 := volume.ae_ne _
  have hn := ha.trans han
  have hna : 0 < (N:ℝ)+α := by positivity
  have hgap := sub_pos.mpr han
  have hp₀ := zero_lt_two.trans hp
  let β := 2*((N:ℝ)+α)/p
  let a := β/((N:ℝ)-α)
  have hβ : β < (N:ℝ) := by
    rw [div_lt_iff₀ hp₀,mul_comm (N:ℝ)]
    exact (div_lt_iff₀ hn).mp hp'
  have hβ₀ : 0 < β := by unfold β; positivity
  have ha₀ := div_pos hβ₀ hgap
  have hpow (j : ℕ) : 2 ≤ (q j-p)*a := by
    have he : (2*(N:ℝ)*p/((N:ℝ)+α)-p)*a = 2 := by
      unfold a β
      field_simp
      ring
    exact he.ge.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (hqr j).le p) ha₀.le)
  let D : Profile N := (ball 0 1).indicator (fun x => (1+C)^a * ‖x‖^(-β))
  have hi : Integrable D := by
    apply (integrable_indicator_iff measurableSet_ball).2
    apply integrableOn_ball_of_norm_le_rpow (C := (1+C)^a) (α := β)
    · simpa only [Space,finrank_euclideanSpace_fin] using hβ
    · filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · simpa only [Space,finrank_euclideanSpace_fin] using hN
  have hd : ∀ᶠ j in atTop, ∀ᵐ x, (U j x)^2 ≤ D x := by
    filter_upwards [hb] with j hj
    filter_upwards [hj,hne] with x hx hxn
    have hx₀ := norm_pos_iff.mpr hxn
    unfold D
    by_cases h : ‖x‖ < 1
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr h)]
      rcases le_total (U j x) 1 with h1 | h1
      · refine (pow_le_one₀ (hu j x) h1).trans (one_le_mul_of_one_le_of_one_le ?_ ?_)
        · exact Real.one_le_rpow (by linarith) ha₀.le
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx₀ h.le (neg_nonpos.mpr hβ₀.le)
      have hh := (hx hx₀ h).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hx₀.le _))
      rw [← Real.rpow_two]
      refine (Real.rpow_le_rpow_of_exponent_le h1 (hpow j)).trans ?_
      rw [Real.rpow_mul (hu j x)]
      refine (Real.rpow_le_rpow (Real.rpow_nonneg (hu j x) _) hh ha₀.le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx₀.le,
        show -((N:ℝ)-α)*a = -β by unfold a; field_simp]
    · rw [Set.indicator_of_notMem (mt mem_ball_zero_iff.mp h),hz j x (le_of_not_gt h)]
      norm_num
  have ht : ∀ᵐ x, Tendsto (fun j => U j x) atTop (𝓝 (U₀ x)) := by
    filter_upwards [hne] with x hx
    rcases lt_or_ge ‖x‖ 1 with h|h
    · exact hpt x (norm_pos_iff.mpr hx) h
    simp only [hz₀ x h, hz _ x h, tendsto_const_nhds]
  obtain ⟨hl,hi₀,hae⟩ := outer_DCT hm ht hi hd
  refine ⟨hl,?_,hae⟩
  have hn₀ : 0 ≤ (fun x => U₀ x ^ 2) := fun _ => sq_nonneg _
  refine (integral_nonneg hn₀).lt_of_ne ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg hn₀ hi₀).mp he.symm
  obtain ⟨x,⟨hxn,hx0⟩,hx⟩ := (volume.dense_of_ae (hne.and hzero)).exists_mem_open
    (isOpen_ball (x:=(0:Space N)) (ε:=1)) (nonempty_ball.mpr zero_lt_one)
  exact (pow_pos (hpos x (norm_pos_iff.mpr hxn) (mem_ball_zero_iff.mp hx)) 2).ne' hx0

end T24
end

section
open TF022Prior TfcTf000 MeasureTheory Filter Topology
namespace T24

/-- The normalized profiles are capped by one, so their moving powers are
controlled by the integrable density envelope also in the outer regime. -/
theorem q_limit {N : ℕ} {p r β C : ℝ} {q : ℕ → ℝ}
    {w : ℕ → Profile N} {w₀ : Profile N}
    (hp : 0 < p) (hpr : p < r) (hq : Tendsto q atTop (𝓝 r))
    (hqr : ∀ j, r < q j) (hmeas : ∀ j, AEStronglyMeasurable (w j) volume)
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hpt : ∀ x, Tendsto (fun j => w j x) atTop (𝓝 (w₀ x)))
    (hβ : (N:ℝ) < β)
    (hdom : ∀ᶠ j in atTop, ∀ x, (w j x)^p ≤ C*(1+‖x‖)^(-β)) :
    Tendsto (fun j => ∫ x, |w j x|^(q j)) atTop (𝓝 (∫ x, (w₀ x)^r)) := by
  have hdim : (Module.finrank ℝ (Space N) : ℝ) < β := by
    simpa only [Space,finrank_euclideanSpace_fin] using hβ
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C*(1+‖x‖)^(-β))
  · exact Eventually.of_forall fun j =>
      ((hmeas j).aemeasurable.norm.pow_const (q j)).aestronglyMeasurable.congr
        (ae_of_all _ fun x => by simp only [Real.norm_eq_abs])
  · filter_upwards [hdom] with j hj
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (hcap j x).1]
    exact (Real.rpow_le_rpow_of_exponent_ge' (hcap j x).1 (hcap j x).2 hp.le
      (hpr.trans (hqr j)).le).trans (hj x)
  · exact (integrable_one_add_norm hdim).const_mul C
  · apply ae_of_all
    intro x
    have h₀ := ge_of_tendsto (hpt x) (Eventually.of_forall fun j => (hcap j x).1)
    simpa only [abs_of_nonneg h₀] using (hpt x).abs.rpow hq (Or.inr (hp.trans hpr))

end T24
end

section
namespace T24
open TF022Prior TfcTf000 MeasureTheory Set

private theorem beta_mass {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    (∫ x : Space N, (1 + ‖x‖^2/a^2)^(-(N:ℝ))) =
      a^(N:ℝ) * Real.pi^((N:ℝ)/2) * (Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ)) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn2 : 0 < (N : ℝ)/2 := by positivity
  let g := fun x : ℝ => (1 + x^2/a^2)^(-(N:ℝ))
  have hrad : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      a^(N:ℝ) * (ProbabilityTheory.beta ((N:ℝ)/2) ((N:ℝ)/2) / 2) := by
    have h := CriticalScale.radial_beta hn hn ha
    rw [show ((N:ℝ)+(N:ℝ))/2 = (N:ℝ) by ring] at h
    rw [← h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x^(N-1) * g x = x^((N:ℝ)-1) * g x
    rw [← Real.rpow_natCast x (N-1), Nat.cast_sub hN, Nat.cast_one]
  change (∫ x : Space N, g ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure (Space N)) g,
    show Module.finrank ℝ (Space N) = N by simp [Space], nsmul_eq_mul, smul_eq_mul,
    hrad, CriticalScale.unit_volume_real hN, ProbabilityTheory.beta, Real.Gamma_add_one hn2.ne',
    show (N:ℝ)/2 + (N:ℝ)/2 = (N:ℝ) by ring]
  have hG := Real.Gamma_pos_of_pos hn2
  have hG' := Real.Gamma_pos_of_pos hn
  field_simp

private theorem mass_normalize {n α c g h : ℝ} (hn : 0 < n) (ha : 0 < α)
    (hc : 0 < c) (hg : 0 < g) (hh : 0 < h) :
    (c / Real.pi^(α/2) * (g/h)^(α/n))^(-n/α) =
      (c^(-1/α))^n * Real.pi^(n/2) * (h/g) := by
  have hπ := Real.rpow_pos_of_pos Real.pi_pos (α/2)
  rw [Real.mul_rpow (div_pos hc hπ).le (Real.rpow_pos_of_pos (div_pos hg hh) _).le,
      Real.div_rpow hc.le hπ.le, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_mul (div_pos hg hh).le, ← Real.rpow_mul hc.le,
      show α/2 * (-n/α) = -(n/2) by field_simp,
      show α/n * (-n/α) = -1 by field_simp,
      show -1/α * n = -n/α by ring,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_neg_one, inv_div, div_inv_eq_mul]

theorem bubble_mass {N : ℕ} {α p : ℝ} (hN : 1 ≤ N) (ha : 0 < α)
    (han : α < (N : ℝ)) (hp : 2 < p) :
    let X := EuclideanSpace ℝ (Fin N)
    let r := (2 * (N : ℝ) * p / ((N : ℝ) + α))
    let m := (N : ℝ)-α
    let c₀ := Real.Gamma (m/2)/((2 : ℝ)^α*Real.Gamma (((N : ℝ)+α)/2))
    let a₀ := c₀^(-1/α)
    let w₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-((N : ℝ)+α)/(2*p))
    let C := Real.Gamma (m/2)/((2 : ℝ)^α*Real.pi^(α/2)*Real.Gamma (((N : ℝ)+α)/2)) *
      (Real.Gamma (N : ℝ)/Real.Gamma ((N : ℝ)/2))^(α/(N : ℝ))
    let d := C^(-(N : ℝ)/α)
    0 < d ∧ (∫ x : X, (w₀ x)^r) = d := by
  intro X r m c₀ a₀ w₀ C d
  have hn := ha.trans han
  have hp0 : 0 < p := by linarith
  have hm : 0 < m := sub_pos.mpr han
  have hc : 0 < c₀ := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.Gamma_pos_of_pos (by positivity)))
  have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos hc _
  have hg := Real.Gamma_pos_of_pos hn
  have hh := Real.Gamma_pos_of_pos (half_pos hn)
  have he : C = c₀ / Real.pi^(α/2) *
      (Real.Gamma (N:ℝ)/Real.Gamma ((N:ℝ)/2))^(α/(N:ℝ)) := by
    unfold C c₀
    rw [div_div, mul_right_comm ((2:ℝ)^α) (Real.pi^(α/2))]
  have hd : d = a₀^(N:ℝ) * Real.pi^((N:ℝ)/2) *
      (Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ)) := by
    unfold d
    rw [he, mass_normalize hn ha hc hg hh]
  rw [hd]
  refine ⟨mul_pos (mul_pos (Real.rpow_pos_of_pos ha₀ _) (Real.rpow_pos_of_pos Real.pi_pos _))
    (div_pos hh hg),?_⟩
  rw [← beta_mass hN ha₀]
  have hpow : -((N:ℝ)+α)/(2*p) * r = -(N:ℝ) := by
    unfold r
    field_simp
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [w₀]
  rw [← Real.rpow_mul (by positivity), hpow]

end T24
end

noncomputable section
open TF022Prior TfcTf000 CriticalScale MeasureTheory Filter
open scoped Topology

namespace T24

private theorem recover_moment {N : ℕ} {α p q r M : ℝ} (ha : 0 < α)
    (hr : r = 2*(N:ℝ)*p/((N:ℝ)+α)) (hM : 0 < M) (v : Profile N) :
    M^(((N:ℝ)+α)/α*(q-r)) * localLq q (fun x => v (M^((q-2*p)/α) • x)/M) =
      localLq q v := by
  have hna : 0 < (N:ℝ)+α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  have hid : ((N:ℝ)+α)/α*(q-r)+(-q+(q-2*p)/α*(-(N:ℝ))) = 0 := by
    rw [hr]
    field_simp
    ring
  rw [scaled_moment v q hM (Real.rpow_pos_of_pos hM _), ← mul_assoc,
    ← Real.rpow_mul hM.le, ← Real.rpow_add hM, ← Real.rpow_add hM,
    hid, Real.rpow_zero, one_mul]

private theorem physical_mass {N : ℕ} {α p q r : ℝ} {v : Profile N}
    (h : IsGroundState ⟨N,α,p,q⟩ v) (hp : 2 < p)
    (hr : r = 2*(N:ℝ)*p/((N:ℝ)+α)) :
    2/(q*(r-2)) * localLq q v = massL2 v / (q-r) := by
  have hm : 0 < massL2 v := h.isSolution.1.massL2_pos h.isSolution.2.2.1
  have hratio : 1/(q-r) = 2/(q*(r-2)) * (localLq q v / massL2 v) := by
    rw [hr]
    simpa only [Real.one_rpow, one_smul, div_one, localLq, absPow, massL2, lebesgue] using T23.moment h hp zero_lt_one
  rw [← mul_div_assoc] at hratio
  rw [← (eq_div_iff hm.ne').mp hratio]
  ring

private theorem outer_mass {N : ℕ} {v : Profile N} {R : ℝ} (hR : 0 < R) :
    (∫ x, v (R • x)^2) = (R^N)⁻¹ * massL2 v := by
  simpa only [Real.one_rpow, one_mul, div_one, localLq, absPow, Real.rpow_neg hR.le,
    Real.rpow_natCast, Real.rpow_two, sq_abs, massL2, lebesgue] using
    scaled_moment v (2:ℝ) zero_lt_one hR

private theorem peak_identity {N : ℕ} {α p M R δ : ℝ}
    (hn : 0 < (N:ℝ)) (ha : 0 < α) (hp : 0 < p)
    (hM : 0 < M) (hR : 0 < R) (hd : 0 < δ) :
    ((R*M^(p/((N:ℝ)+α)))^N/(R^N/δ))^(((N:ℝ)+α)/((N:ℝ)*p)) =
      M*δ^(((N:ℝ)+α)/((N:ℝ)*p)) := by
  have he : (p/((N:ℝ)+α)*(N:ℝ))*(((N:ℝ)+α)/((N:ℝ)*p)) = 1 := by field_simp
  rw [mul_pow, div_div_eq_mul_div, mul_assoc,
    mul_div_cancel_left₀ _ (pow_pos hR N).ne', Real.mul_rpow (by positivity) hd.le,
    ← Real.rpow_natCast (M^(_ : ℝ)), ← Real.rpow_mul hM.le, ← Real.rpow_mul hM.le,
    he, Real.rpow_one]

theorem rates {N : ℕ} {α p r A d CR : ℝ} {q M R : ℕ → ℝ} {v : ℕ → Profile N}
    (hp : 2 < p) (hr : r = 2*(N:ℝ)*p/((N:ℝ)+α)) (hq : Tendsto q atTop (𝓝 r))
    (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hM : ∀ j, 0 < M j) (hR : ∀ j, 0 < R j) (hd : 0 < d) (hA : 0 < A) (hCR : 0 < CR)
    (hlog : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0))
    (hscale : Tendsto (fun j => R j*M j^(p/((N:ℝ)+α))) atTop (𝓝 CR))
    (hw : Tendsto (fun j => ∫ x, |v j (M j^((q j-2*p)/α) • x)/M j|^(q j)) atTop (𝓝 d))
    (hU : Tendsto (fun j => ∫ x, v j (R j • x)^2) atTop (𝓝 A)) :
    let θ := ((N:ℝ)+α)/((N:ℝ)*p*(r-2))
    Tendsto (fun j => (R j)^N/(q j-r)) atTop (𝓝 (θ*d/A)) ∧
    Tendsto (fun j => M j*(q j-r)^(((N:ℝ)+α)/((N:ℝ)*p))) atTop
      (𝓝 ((CR^N*A/(θ*d))^(((N:ℝ)+α)/((N:ℝ)*p)))) := by
  intro θ
  have ha : 0 < α := (hg 0).1.2.1
  have han : α < (N:ℝ) := (hg 0).1.2.2.1
  have hn := ha.trans han
  have hp0 := zero_lt_two.trans hp
  have hpr : p < r := by
    rw [hr,lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left han hp0]
  have hr2 := hp.trans hpr
  have hr0 := hp0.trans hpr
  have hrs := sub_pos.mpr hr2
  have ht : 0 < θ := by unfold θ; positivity
  have hfac : Tendsto (fun j => 2/(q j*(r-2))) atTop (𝓝 θ) := by
    have he : θ = 2/(r*(r-2)) := by
      unfold θ
      rw [hr]
      field_simp
    rw [he]
    exact tendsto_const_nhds.div (hq.mul_const (r-2)) (mul_pos hr0 hrs).ne'
  have hcorr : Tendsto (fun j => M j^(((N:ℝ)+α)/α*(q j-r))) atTop (𝓝 1) := by
    have H := (hlog.const_mul (((N:ℝ)+α)/α)).rexp
    rw [mul_zero,Real.exp_zero] at H
    refine H.congr fun j => ?_
    rw [Real.rpow_def_of_pos (hM j)]
    congr 1
    ring
  have hB : Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 d) := by
    have H := hcorr.mul hw
    rw [one_mul] at H
    exact H.congr fun j => recover_moment ha hr (hM j) (v j)
  have hmass : Tendsto (fun j => massL2 (v j)/(q j-r)) atTop (𝓝 (θ*d)) :=
    (hfac.mul hB).congr fun j => physical_mass (hg j) hp hr
  have hrad : Tendsto (fun j => (R j)^N/(q j-r)) atTop (𝓝 (θ*d/A)) := by
    refine (hmass.div hU hA.ne').congr fun j => ?_
    have hm : 0 < massL2 (v j) := (hg j).isSolution.1.massL2_pos (hg j).isSolution.2.2.1
    have hrj := hR j
    rw [Pi.div_apply, outer_mass (v:=v j) hrj]
    field_simp
  refine ⟨hrad,?_⟩
  have H := ((hscale.pow N).div hrad (by positivity)).rpow_const
    (p:=((N:ℝ)+α)/((N:ℝ)*p)) (.inl (by positivity))
  rw [div_div_eq_mul_div] at H
  refine H.congr fun j => peak_identity hn ha hp0 (hM j) (hR j) ?_
  exact sub_pos.mpr (by rw [hr]; exact (hg j).1.2.2.2.2)

end T24
end

open TF022Prior
open TfcTf000 SmallSetInteraction CriticalScale HardCap MeasureTheory Filter Set TF022B BoundaryScalar
open scoped Topology

/- Centering, compactness, and the potential estimates below follow
   Conjectures.Tfc.Tf022Part02 (Goldbach Proofs, Apache-2.0).
   Keeping the same witnesses ties the two rescalings to the same radii. -/
set_option maxHeartbeats 5000000 in
theorem Conjectures.Tfc.Tf022Part04 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → 2*((N : ℝ)+α)/(N : ℝ) < p → let X := EuclideanSpace ℝ (Fin N);
    let r := (2 * (N : ℝ) * p / ((N : ℝ) + α));
    let m := (N : ℝ)-α;
    let t := 2*(N : ℝ)/((N : ℝ)+α);
    let c := Real.Gamma (m/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
    let c₀ := Real.Gamma (m/2)/((2 : ℝ)^α*Real.Gamma (((N : ℝ)+α)/2));
    let a₀ := c₀^(-1/α);
    let w₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-((N : ℝ)+α)/(2*p));
    let v₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-m/2);
    let ker : X → ℝ := fun z => if z=0 then 0 else c*‖z‖^(-m);
    let L := (r*(p-2)/(2*(r-p)))^(1/(r-2));
    let Vb := L^(2-p)+L^(r-p);
    let CR := a₀*Vb^(-1/m);
    let tend := fun (v : ℕ → ℝ) (b : ℝ) => Filter.Tendsto v Filter.atTop (nhds b);
    let strong := fun (k : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x - b x) (ENNReal.ofReal k) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (u : ℕ → X → ℝ), Antitone q → (∀ j, r < q j) → tend q r →
    (∀ j, target N α p (q j) (u j)) →
    let M := fun j => essSup (u j) MeasureTheory.volume;
    let μ := fun j => (M j)^(2-q j);
    let ℓ := fun j => (M j)^((q j-2*p)/α);
    let δ := fun j => q j-r;
    ∃ (z : ℕ → X) (u₀ : ℕ → X → ℝ) (R : ℕ → ℝ),
    (∀ j, (∀ᵐ x ∂MeasureTheory.volume, u₀ j x = u j (x+z j)) ∧
      (∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ ∀ x, u₀ j x = f ‖x‖) ∧
      u₀ j 0 = M j ∧ 0 < R j ∧ (∀ x, ‖x‖ < R j → 0 < u₀ j x) ∧ (∀ x, R j ≤ ‖x‖ → u₀ j x=0)) ∧
    let w := fun (j : ℕ) (x : X) => u₀ j (ℓ j • x) / M j;
    let ρ := fun (j : ℕ) (x : X) => (w j x)^p;
    let v := fun (j : ℕ) (x : X) => ∫ y : X, ker (x-y) * ρ j y;
    let C := Real.Gamma (m/2)/((2 : ℝ)^α*Real.pi^(α/2)*Real.Gamma (((N : ℝ)+α)/2)) *
      (Real.Gamma (N : ℝ)/Real.Gamma ((N : ℝ)/2))^(α/(N : ℝ));
    let d := C^(-(N : ℝ)/α);
    let θ := ((N : ℝ)+α)/((N : ℝ)*p*(r-2));
    let U := fun (j : ℕ) (x : X) => u₀ j (R j • x);
    ∃ U₀ : X → ℝ, (∀ x : X, 0 < ‖x‖ → ‖x‖ < 1 →
      ∀ s : ℝ, (L ≤ s ∧ s^(2-p)+s^(r-p)=Vb*‖x‖^(-m)) ↔ s=U₀ x) ∧
    (∀ x : X, 1 ≤ ‖x‖ → U₀ x=0) ∧
    strong 2 U U₀ ∧ TendstoLocallyUniformlyOn U U₀ Filter.atTop {x : X | 0 < ‖x‖ ∧ ‖x‖ < 1} ∧
    let A := ∫ x : X, (U₀ x)^2;
    0 < A ∧ tend (fun j => (R j)^N/δ j) (θ*d/A) ∧
    tend (fun j => M j*(δ j)^(((N : ℝ)+α)/((N : ℝ)*p))) ((CR^N*A/(θ*d))^(((N : ℝ)+α)/((N : ℝ)*p)))) := by
  classical
  intro target N α p hn ha han hp hpu X r m t c c₀ a₀ w₀ v₀ ker L Vb CR tend strong q u _ hqr hq hg M μ l δ
  have hq' : Tendsto q atTop (𝓝 r) := hq
  have hg' (j) : frozenGround N α p (q j) (u j) := hg j
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn').mpr haN
  have hgs j := from_frozen_one hn ha han (by linarith : 1+α/N<p) (hqr j) (hg' j)
  choose z v R hW using fun j => exists_centeredWitness (hgs j) hp
  obtain ⟨hv,hMt,_,_,hR,_⟩ := fixed_profile_compact hn ha han hp hq' hqr hg' z v R hW
  refine ⟨z,v,R,hv,?_⟩
  intro w ρ V Cstar d θ U
  have hnw j x : 0≤w j x := by
    have hvp : 0≤v j (l j • x) := by
      by_cases h : ‖l j • x‖ < R j
      · exact ((hv j).2.2.2.2.1 _ h).le
      · rw [(hv j).2.2.2.2.2 _ (le_of_not_gt h)]
    exact div_nonneg hvp (peak_ae_bound (hgs j)).2.le
  have hker : ker=rieszKernel N α := by
    funext x
    dsimp [ker,m,c,rieszKernel,rieszKernelWithOrigin,rieszConstant]
    rw [neg_sub]
  have hpot (j) : V j=densityPotential N α (absPow p (w j)) := by
    funext x
    change (∫ y, ker (x-y)*(w j y)^p) = ∫ y, rieszKernel N α (x-y)*|w j y|^p
    rw [hker]
    simp only [abs_of_nonneg (hnw j _)]
    rfl
  have extract (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun n => w (σ (φ n))) w₀ atTop ∧
        TendstoLocallyUniformly (fun n => V (σ (φ n))) v₀ atTop ∧
        Tendsto (fun n => eLpNorm (fun x => (w (σ (φ n)) x)^p-(w₀ x)^p) (ENNReal.ofReal t) volume) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => w (σ (φ n)) x-w₀ x) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    obtain ⟨φ,hφ,hw,hV,hρ,hstrong⟩ := fixed_explicit_subsequence hn ha han hp (hq'.comp hσ)
      (fun n => hqr (σ n)) (fun n => hg' (σ n)) (z ∘ σ) (v ∘ σ) (R ∘ σ) (fun n => hW (σ n))
    exact ⟨φ,hφ,hw,by simp only [hpot]; exact hV,hρ,hstrong⟩
  have hwloc : TendstoLocallyUniformly w w₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,hw,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hw⟩
  have hvloc : TendstoLocallyUniformly V v₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,_,hV,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hV⟩
  have hwstrong : Tendsto (fun j => eLpNorm (fun x => w j x-w₀ x)
      (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨φ,_,_,_,_,hw⟩ := extract σ hσ
    exact ⟨φ,hw⟩
  have hlog : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0) :=
    frozen_log_limit hn ha han hp hq' hqr hg'
  have hM (j) : 0 < M j := (peak_ae_bound (hgs j)).2
  have hl (j) : 0 < l j := Real.rpow_pos_of_pos (hM j) _
  have hp0 : 0 < p := by linarith
  have hVmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : v j y ≤ v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he,he]
    exact hf (norm_nonneg _) (norm_nonneg _) h
  have hmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : w j y ≤ w j x := by
    apply div_le_div_of_nonneg_right _ (hM j).le
    apply hVmono
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hcap j x : 0 ≤ w j x ∧ w j x ≤ 1 := by
    refine ⟨hnw j x,(div_le_one (hM j)).mpr ?_⟩
    exact (hVmono j 0 (l j • x) (by simp)).trans_eq (hv j).2.2.1
  have hs (j) : ∃ B : ℝ, ∀ x : X, B ≤ ‖x‖ → w j x = 0 := by
    refine ⟨R j/l j,fun x hx => ?_⟩
    have hy : R j ≤ ‖l j • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hl j),mul_comm]
      exact (div_le_iff₀ (hl j)).mp hx
    exact div_eq_zero_iff.mpr (Or.inl ((hv j).2.2.2.2.2 _ hy))
  have hgV j : IsGroundState ⟨N,α,p,q j⟩ (v j) := (hW j).2.2.2.2.2.2.1
  have hpm (j) : V j = potential ⟨N,α,p,q j⟩ (w j) := hpot j
  have hconv j x : V j x = ∫ y, rieszKernel N α (x-y)*(w j y)^p ∂lebesgue N := by
    rw [hpm]
    change (∫ y, rieszKernel N α (x-y)*|w j y|^p ∂lebesgue N) = _
    simp only [abs_of_nonneg (hnw j _)]
  have he j : ∀ᵐ x ∂lebesgue N,
      M j^(2-q j)*w j x+(w j x)^(q j-1)=V j x*(w j x)^(p-1) := by
    rw [hpm]
    exact peak_scale_equation (hgV j) (hM j)
  have hwmeas (j) : AEStronglyMeasurable (w j) volume := by
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl j).ne'
    exact (((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j)).aestronglyMeasurable
  have hmeas (j) : AEStronglyMeasurable (ρ j) volume :=
    ((hwmeas j).aemeasurable.pow_const p).aestronglyMeasurable
  have hρnn j x : 0 ≤ ρ j x := Real.rpow_nonneg (hnw j x) _
  obtain ⟨β,C,hβ,hC,hdom⟩ := profile_envelope hn ha haN hp (r:=r) rfl hq' hqr hM
    hlog hcap hmono hs hwstrong hconv he
  have hm : 0 < m := sub_pos.mpr haN
  have hmN : m < (N:ℝ) := sub_lt_self _ ha
  have hc : 0 < c := by
    unfold c
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hA : 0 < a₀ := by
    apply Real.rpow_pos_of_pos
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hfar : ∀ e : ℝ, 0 < e → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : X, T ≤ ‖x‖ → |‖x‖^m*V j x - c*(∫ y : X, ρ j y)| < e := by
    intro e he'
    obtain ⟨T,hT,hf⟩ := far_uniform hn hm hmN hβ hC.le c e he'
    exact ⟨T,hT,hdom.mono fun j hj => hf (ρ j) (hmeas j) (hρnn j) hj⟩
  let : NeZero N := ⟨by omega⟩
  obtain ⟨htrace,_⟩ := weighted_and_trace hm hA hvloc
    ⟨fun j => c*(∫ y : X, ρ j y),hfar⟩
  have hedge (j) (x : X) (hx : ‖x‖=R j/l j) : V j x = M j^(p-q j)*edgeValue p (q j) := by
    have hb := (hW j).2.2.2.2.2.2.2.2.1 (l j • x) (by
      rw [norm_smul,hx,Real.norm_eq_abs,abs_of_pos (hl j),mul_div_cancel₀ _ (hl j).ne'])
    rw [hpm]
    exact (peak_scale_field ⟨N,α,p,q j⟩ (v j) (hM j) ha x).trans
      (congrArg (fun s => M j^(p-q j)*s) hb)
  obtain ⟨hscale,_⟩ := boundary_radius_limit ha haN hp (r:=r) rfl hA hq' hMt
    (fun j => (hv j).2.2.2.1) hlog (htrace _ _ hR hedge)

  have hpr : p < r := by
    unfold r
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left haN hp0]
  have hR0 (j) : 0 < R j := (hv j).2.2.2.1
  let S := fun j => R j/l j
  let P := fun j (x : X) => potential ⟨N,α,p,q j⟩ (v j) (R j • x)
  have hrel (j) (x : X) : V j (S j • x) = M j^(p-q j)*P j x := by
    rw [hpm,peak_scale_field ⟨N,α,p,q j⟩ (v j) (hM j) ha (S j • x),smul_smul]
    unfold S
    rw [mul_div_cancel₀ _ (hl j).ne']
  obtain ⟨B,hB,hbd⟩ := far_decay hn hm hmN hβ hC.le c hc.le
  have henv : ∀ᶠ j in atTop, ∀ x : X, V j x ≤ B*(1+‖x‖)^(-m) :=
    hdom.mono fun j hj => hbd (ρ j) (hmeas j) (hρnn j) hj
  obtain ⟨hf,D,hD,hub⟩ := T24.outer_field (S:=S) (V:=V) (P:=P)
    (c:=fun j => M j^(p-q j)) (E:=fun j => edgeValue p (q j))
    (J:=fun j => c*(∫ y : X, ρ j y))
    hm (Real.rpow_pos_of_pos hA m) (edgeValue_pos hp hpr) hB
    (fun j => div_pos (hR0 j) (hl j)) (fun j => Real.rpow_pos_of_pos (hM j) _)
    hR (edgeValue_tendsto hp hpr hq') (htrace _ _ hR hedge) hedge hrel hfar henv
  have hinside (j) (x : X) (hx : ‖x‖ < 1) : ‖R j • x‖ < R j := by
    rw [norm_smul,Real.norm_of_nonneg (hR0 j).le]
    exact mul_lt_of_lt_one_right (hR0 j) hx
  have hfloor (j) (x : X) (hx : ‖x‖ < 1) : jumpValue p (q j) ≤ U j x :=
    (hW j).2.2.2.2.2.2.2.2.2 _ (hinside j x hx)
  have heq (j) (x : X) (hx : 0 < ‖x‖) (hx1 : ‖x‖ < 1) :
      P j x = boundaryNonlinearity p (q j) (U j x) := by
    apply T24.row hp (hW j) (R j • x) _ (hinside j x hx1)
    rw [norm_smul,Real.norm_of_nonneg (hR0 j).le]
    exact mul_pos (hR0 j) hx
  obtain ⟨U₀,hspec,hz₀,hpos,hlocal⟩ := T24.outer_solve (U:=U) (P:=P)
    hp hpr hm hq' hfloor heq hf
  have hz (j) (x : X) (hx : 1 ≤ ‖x‖) : U j x = 0 := by
    apply (hv j).2.2.2.2.2 (R j • x)
    rw [norm_smul,Real.norm_of_nonneg (hR0 j).le]
    exact le_mul_of_one_le_right (hR0 j).le hx
  have hUpos (j) (x : X) : 0 ≤ U j x := by
    rcases lt_or_ge ‖x‖ 1 with hx|hx
    · exact ((hv j).2.2.2.2.1 _ (hinside j x hx)).le
    · rw [hz j x hx]
  have hUm (j) : AEStronglyMeasurable (U j) volume :=
    (hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hR0 j).ne')
  have hb : ∀ᶠ j in atTop, ∀ᵐ x, 0 < ‖x‖ → ‖x‖ < 1 →
      (U j x)^(q j-p) ≤ D*‖x‖^(-m) := by
    filter_upwards [hub] with j hj
    apply ae_of_all
    intro x hx hx1
    have ht := hj x hx
    rw [heq j x hx hx1] at ht
    exact (le_add_of_nonneg_left (Real.rpow_nonneg (hUpos j x) (2-p))).trans ht
  obtain ⟨hstrong,hApos,hUlimit⟩ := T24.outer_limits (U:=U) (U₀:=U₀)
    hn ha haN hp hpu hqr hUm hUpos hz hpos hz₀
    (fun x hx hx1 => hlocal.tendsto_at ⟨hx,hx1⟩) hD hb
  obtain ⟨hd,heqd⟩ := T24.bubble_mass hn ha haN hp
  have hpt (x : X) : Tendsto (fun j => w j x) atTop (𝓝 (w₀ x)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hwloc).tendsto_at (Set.mem_univ x)
  have hwq : Tendsto (fun j => ∫ x, |w j x|^q j) atTop (𝓝 d) := by
    have heqd' : (∫ x, (w₀ x)^r) = d := heqd
    rw [← heqd']
    exact T24.q_limit hp0 hpr hq' hqr hwmeas hcap hpt hβ hdom
  have hCR : 0 < CR := mul_pos hA (Real.rpow_pos_of_pos (edgeValue_pos hp hpr) _)
  refine ⟨U₀,hspec,hz₀,hstrong,hlocal,hApos,?_⟩
  exact T24.rates (r:=r) (v:=v) hp rfl hq' hgV hM hR0 hd hApos hCR hlog hscale hwq hUlimit
