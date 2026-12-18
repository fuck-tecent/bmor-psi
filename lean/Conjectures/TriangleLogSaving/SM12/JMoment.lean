import Conjectures.TriangleLogSaving.SM12.JLocal

open Filter Metric MeasureTheory Set Real
open scoped Topology
noncomputable section
namespace Mesh12.Jensen

variable {ι : Type} [Fintype ι] {V D : Set ℂ} {Y : (ι → ℝ) → ℂ → ℂ}

private def Envelope (Y : (ι → ℝ) → ℂ → ℂ) (D : Set ℂ) (A : Set ((ι → ℝ) × ℂ)) : Prop :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ x ∈ cube ι, ∃ f : ℂ → ℝ,
    IntegrableOn f D ∧ (∀ z, 0 ≤ f z) ∧ (∫ z in D, f z) ≤ C ∧
      ∀ z : ℂ, (x,z) ∈ A → ∀ δ : ℝ, 0 < δ → δ ≤ d → ‖Y x z‖^(-δ) ≤ f z

omit [Fintype ι] in
private theorem env_empty : Envelope Y D ∅ :=
  ⟨1,1,one_pos,one_pos,fun _ _ => ⟨fun _ => 0,integrableOn_zero,fun _ => le_rfl,
    by simp,fun _ h => False.elim h⟩⟩

omit [Fintype ι] in
private theorem env_mono {A B : Set ((ι → ℝ) × ℂ)} (h : A ⊆ B)
    (he : Envelope Y D B) : Envelope Y D A := by
  obtain ⟨d,C,hd,hC,hf⟩ := he
  refine ⟨d,C,hd,hC,fun x hx => ?_⟩
  obtain ⟨f,hi,hp,hl,ha⟩ := hf x hx
  exact ⟨f,hi,hp,hl,fun z hz => ha z (h hz)⟩

omit [Fintype ι] in
private theorem env_union {A B : Set ((ι → ℝ) × ℂ)} (ha : Envelope Y D A)
    (hb : Envelope Y D B) : Envelope Y D (A ∪ B) := by
  obtain ⟨d,C,hd,hC,hf⟩ := ha
  obtain ⟨e,E,he,hE,hg⟩ := hb
  refine ⟨min d e,C+E,by positivity,by positivity,fun x hx => ?_⟩
  obtain ⟨f,hi,hp,hl,ha⟩ := hf x hx
  obtain ⟨g,hj,hq,hu,hb⟩ := hg x hx
  refine ⟨fun z => f z+g z,hi.add hj,fun z => add_nonneg (hp z) (hq z),?_,?_⟩
  · rw [integral_add hi hj]
    exact add_le_add hl hu
  · intro z hz δ hp' hd'
    rcases hz with hz|hz
    · exact (ha z hz δ hp' (le_min_iff.mp hd').1).trans (le_add_of_nonneg_right (hq z))
    · exact (hb z hz δ hp' (le_min_iff.mp hd').2).trans (le_add_of_nonneg_left (hp z))

private theorem env_local (hD : IsCompact D) (hDv : D ⊆ interior V) (hy : Regular V Y)
    (x : ι → ℝ) (hx : x ∈ cube ι) (c : ℂ) (hc : c ∈ D) :
    ∃ A ∈ 𝓝[cube ι ×ˢ D] (x,c), Envelope Y D A := by
  obtain ⟨r,m,hr,hr₁,hm,hsub,hmin⟩ := annulus (hDv hc) (hy.2.1 x)
  obtain ⟨L,hL,hLip⟩ := hy.2.2
  let U := closedBall c (2*r)
  have hax : ∀ u ∈ U, AnalyticAt ℂ (Y x) u ∧ analyticOrderAt (Y x) u ≠ ⊤ :=
    fun u hu => hy.2.1 x u (hsub hu)
  obtain ⟨s,hs⟩ := roots (isCompact_closedBall ..) hax
  let N := ∑ a ∈ s, (analyticOrderNatAt (Y x) a : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let T := volume.real D + N * ∫ z, cap z
  have hT : 0 ≤ T := add_nonneg measureReal_nonneg (mul_nonneg hN
    (integral_nonneg cap_nonneg))
  refine ⟨ball x (m/L) ×ˢ ball c (r/2),mem_nhdsWithin_of_mem_nhds
    (prod_mem_nhds (ball_mem_nhds x (by positivity)) (ball_mem_nhds c (by positivity))),?_⟩
  refine ⟨1/(1+N),exp |log m| * T+1,by positivity,by positivity,fun y hy' => ?_⟩
  by_cases hxy : y ∈ ball x (m/L)
  · have hsmall := (lt_div_iff₀ hL).mp (mem_ball.mp hxy)
    have happ (z : ℂ) (hz : z ∈ U) : ‖Y y z - Y x z‖ ≤ m := by
      apply (hLip y hy' x hx z (hsub hz)).trans
      linarith
    have hay : ∀ u ∈ U, AnalyticAt ℂ (Y y) u ∧ analyticOrderAt (Y y) u ≠ ⊤ :=
      fun u hu => hy.2.1 y u (hsub hu)
    have hb (u : ℂ) (h₀ : r/2 ≤ ‖u-c‖) (h₁ : ‖u-c‖ ≤ 2*r) : m ≤ ‖Y y u‖ := by
      have h₂ := happ u (mem_closedBall.mpr (by rwa [dist_eq_norm]))
      linarith [hmin u h₀ h₁,abs_le.mp (abs_norm_sub_norm_le (Y y u) (Y x u))]
    obtain ⟨t,ht⟩ := roots (isCompact_closedBall ..) hay
    have he : (∑ a ∈ t, (analyticOrderNatAt (Y y) a : ℝ)) = N := by
      refine count_same (by positivity) (fun z hz => ⟨(hay z hz).1,(hax z hz).1⟩) ?_ ht hs
      intro z hz
      have hz' : ‖z-c‖ = 2*r := by rwa [mem_sphere,dist_eq_norm] at hz
      have h₁ := hmin z (by linarith) hz'.le
      exact ⟨norm_pos_iff.mp (by linarith), by linarith [happ z (sphere_subset_closedBall hz)]⟩
    let M := budget (Y y) t
    have hpn (z : ℂ) : 0 ≤ M z := budget_nn .. 
    obtain ⟨hMi,hMe⟩ := budget_int (Y y) t
    rw [he] at hMe
    have hcst : IntegrableOn (fun _ : ℂ => (1:ℝ)) D :=
      integrableOn_const hD.measure_lt_top.ne
    refine ⟨fun z => exp |log m| * (1+M z), (hcst.add hMi.integrableOn).const_mul _,
      fun z => mul_nonneg (exp_pos _).le (add_nonneg zero_le_one (hpn z)),?_,?_⟩
    · rw [integral_const_mul,integral_add hcst hMi.integrableOn,setIntegral_const,
        smul_eq_mul,mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
      unfold T
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (exp_pos _).le
      rw [← hMe]
      exact setIntegral_le_integral hMi (ae_of_all _ hpn)
    · intro z hz δ hd hδ
      have hδ' := (le_div_iff₀ (by linarith : 0 < 1+N)).mp hδ
      apply local_est hr hr₁ hm hay hb ht hd (by nlinarith) _ hz.2
      rw [he]
      linarith
  · refine ⟨fun _ => 0,integrableOn_zero,fun _ => le_rfl,?_,fun z hz => False.elim (hxy hz.1)⟩
    rw [integral_zero]
    positivity

theorem moment (hD : IsCompact D) (hDv : D ⊆ interior V) (hy : Regular V Y) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ x ∈ cube ι,
      IntegrableOn (fun z => ‖Y x z‖^(-δ)) D ∧ (∫ z in D, ‖Y x z‖^(-δ)) ≤ C := by
  have hA : IsCompact (cube ι ×ˢ D) := isCompact_Icc.prod hD
  have he : Envelope Y D (cube ι ×ˢ D) :=
    hA.induction_on env_empty (fun _ _ h => env_mono h)
      (fun _ _ => env_union) (fun p hp => env_local hD hDv hy p.1 hp.1 p.2 hp.2)
  obtain ⟨d,C,hd,hC,hen⟩ := he
  let δ := min d (1/2)
  have hp : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,C,hp,lt_of_le_of_lt (min_le_right ..) (by norm_num),hC,fun x hx => ?_⟩
  obtain ⟨f,hi,hfn,hc,hf⟩ := hen x hx
  have hle : ∀ᵐ z ∂volume.restrict D, ‖Y x z‖^(-δ) ≤ f z := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    exact hf z ⟨hx,hz⟩ δ hp (min_le_left ..)
  have hcon : ContinuousOn (Y x) D := fun z hz =>
    (hy.2.1 x z (interior_subset (hDv hz))).1.continuousAt.continuousWithinAt
  have hm : AEStronglyMeasurable (fun z => ‖Y x z‖^(-δ)) (volume.restrict D) :=
    ((hcon.norm.aestronglyMeasurable hD.measurableSet).aemeasurable.pow_const _).aestronglyMeasurable
  have hI : IntegrableOn (fun z => ‖Y x z‖^(-δ)) D := by
    refine Integrable.mono' hi hm ?_
    filter_upwards [hle] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hz
  exact ⟨hI,(integral_mono_ae hI hi hle).trans hc⟩

end Mesh12.Jensen
