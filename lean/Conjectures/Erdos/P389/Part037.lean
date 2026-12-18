import Conjectures.Erdos.P389.Part036


              
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_flex_lift (X : ℕ) (Q : Finset ℕ) (a δ ε : ℝ) (φ : ℕ → ℂ) : Prop :=
  ∃ (I U V : Type) (_ : Fintype I) (_ : Fintype U) (_ : Fintype V)
    (L : ℝ) (_ : Fact (0 < L)) (T : I × U → ℝ) (η b C : ℝ) (K : ℕ)
    (F : I × U → AddCircle L → ℂ) (M : ℕ → Matrix V U ℂ)
    (D : I × U → ℕ) (W : I × U → ℝ → ℕ → ℂ),
    1 ≤ L ∧ L ≤ (X:ℝ)^δ ∧ (Fintype.card U:ℝ) ≤ (X:ℝ)^δ ∧
    (∀ i, (X:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1) ∧ Real.log (e396_B X) + 1 ≤ Real.log X + L ∧
    0 < K ∧ 2*(K:ℝ) ≤ (X:ℝ)^a ∧
    e396_mellin_L2 F ∧ e396_mellin_energy F ≤ (X:ℝ)^δ ∧
    0 ≤ C ∧ (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift F (L / (4*N)) - F) ≤ C / N) ∧
    e396_mellin_loss Q M F b ∧
    (∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ) ∧
    (∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1) ∧
    (∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) ∧
    0 < η ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n - e396_flex_profile T D W F n‖) +
      (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * (2 * C / K + b)) ≤ ε

variable {X R : ℕ} {Q : Finset ℕ} {a δ ε θ : ℝ} {φ : ℕ → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_flex_lift.approx (hf : e396_flex_lift X Q a (min θ (δ/2)) ε φ)
    (hX : 0 < X) (hδ : 0 < δ)
    (hne : Q.Nonempty) (hp : ∀ p ∈ Q, p.Prime) (hR : ∀ p ∈ Q, p ≤ 2*R)
    (hj : ∃ j : ℕ, ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^θ), ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^a →
        ∀ d : ℕ, (d:ℝ) ≤ (X:ℝ)^θ →
          (d:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) / (Q.card:ℝ)^j ≤
            (X:ℝ)^(δ/2)) :
    ∃ Z, e396_MellinSmall X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤ ε := by
  obtain ⟨I,U,V,hI,hU,hV,L,hl,T,η,b,C,K,F,M,D,W,hL,hLu,hd,hT,hw,hk,hK,
    hF,hE,hC,hc,hb,hD,hW,hm,hη,he⟩ := hf
  obtain ⟨j,hj⟩ := hj
  obtain ⟨S,hS,hcard,hres⟩ := e396_mellin_bundle hp hne hR hb hL hk j hF hC hc
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (min_le_left θ (δ/2))
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (min_le_right θ (δ/2))
  have h3 := h2.trans (Real.rpow_le_rpow_of_exponent_le hx (half_le_self hδ.le))
  have h4 := hj L ⟨hL,hLu.trans h1⟩ K (by linarith only [hK,Nat.cast_nonneg (α := ℝ) K])
    _ (hd.trans h1)
  have he' : (S.card:ℝ) * e396_mellin_energy F ≤ (X:ℝ)^δ := by
    refine le_trans (mul_le_mul (hcard.trans h4) (hE.trans h2) ?_ (by positivity)) ?_
    · exact sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    exact le_of_eq (by rw [← Real.rpow_add (by positivity), add_halves])
  obtain ⟨Z,hZ,hz⟩ := e396_flex_return_mean hX hT hw hF hL hK hS he'
    D (fun i => ⟨(hD i).1,(hD i).2.trans h3⟩) W hW hm hη φ le_rfl
  have hh := lowDigitHarm_nonneg X (e396_B X)
  refine ⟨Z,hZ,hz.trans (le_trans ?_ he)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hres (by positivity))) (by positivity))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.flexLift (w : E396Window) (Q : ℕ → Finset ℕ) (B : w.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    e396_flex_lift X (Q X) a δ ε (fun n => (B.val X n:ℂ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.sparse_of_flex {w : E396Window} {d u : ℕ} {F B : w.A}
    {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hF : w.SuperProjection d u H F) (hb : w.flexLift Q B) :
    w.mellinSparse B := by
  intro ε hε
  obtain ⟨a,ha⟩ := hb ε hε
  refine ⟨a,fun δ hδ => ?_⟩
  obtain ⟨θ,hθ,hm⟩ := hQ.mellin_matrix_cost hF a (δ/2) (half_pos hδ)
  filter_upwards [hm,ha (min θ (δ/2)) (lt_min hθ (half_pos hδ)),
    w.cofinal (eventually_gt_atTop 0)] with X he hl hX
  exact hl.approx hX hδ he.1 he.2.1 he.2.2.1 he.2.2.2


                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_flex_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
  ∀ (w : E396Window), w.harmonic e396_B → ∀ (T : ℕ → ℕ) (F : w.A),
    w.SuperProjection (2^d+2) u T F →
    ∀ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F T R Q →
    ∃ B ∈ w.tests (2^d+2) w.superScale, w.flexLift Q B ∧
      w.E ((F - w.E (w.Y u) • (1:w.A))*B) ≠ 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_flex (h : e396_flex_input) : carryInput := by
  apply carryInput_of_stationary
  intro d hd u₀
  obtain ⟨u,hu,hu'⟩ := h d hd u₀
  refine ⟨u,hu,?_⟩
  intro w hw T F hF R Q hQ
  obtain ⟨B,hB,hb,he⟩ := hu' w hw T F hF R Q hQ
  exact ⟨B,hB,hQ.sparse_of_flex hF hb,he⟩
end
end

                
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Unit := Set.Icc (0:ℝ) 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_unitPoint (n N : ℕ) : E396Unit :=
  Set.projIcc (0:ℝ) 1 zero_le_one ((n:ℝ) / N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitPoint_val {n N : ℕ} (hn : n < N) : (e396_unitPoint n N : ℝ) = (n:ℝ) / N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have he : (n:ℝ) / N ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (Nat.cast_le.mpr hn.le)⟩
  rw [e396_unitPoint,Set.projIcc_of_mem zero_le_one he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_unitExt (f : C(E396Unit,ℝ)) : C(ℝ,ℝ) :=
  f.comp ⟨Set.projIcc (0:ℝ) 1 zero_le_one, continuous_projIcc⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitExt_val (f : C(E396Unit,ℝ)) (x : E396Unit) :
    e396_unitExt f x.val = f x := by
  change f (Set.projIcc 0 1 zero_le_one x.val) = f x
  rw [Set.projIcc_of_mem zero_le_one x.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_unitAvg : C(E396Unit,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    {toFun := fun f => ∫ t : ℝ in 0..1, e396_unitExt f t
     map_add' := by
       intro f g
       exact intervalIntegral.integral_add
         ((e396_unitExt f).continuous.intervalIntegrable _ _)
         ((e396_unitExt g).continuous.intervalIntegrable _ _)
     map_smul' := by
       intro a f
       exact intervalIntegral.integral_const_mul a (fun t => e396_unitExt f t)}
    1 (by
      intro f
      change ‖∫ t : ℝ in 0..1, e396_unitExt f t‖ ≤ 1 * ‖f‖
      have hb (t : ℝ) (_ : t ∈ Set.uIoc (0:ℝ) 1) : ‖e396_unitExt f t‖ ≤ ‖f‖ :=
        f.norm_coe_le_norm _
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_apply (f : C(E396Unit,ℝ)) :
    e396_unitAvg f = ∫ t : ℝ in 0..1, f (Set.projIcc 0 1 zero_le_one t) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_one : e396_unitAvg 1 = 1 := by
  rw [e396_unitAvg_apply]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_nonneg (f : C(E396Unit,ℝ)) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ e396_unitAvg f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => hf _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_pos (f : C(E396Unit,ℝ)) (hf : ∀ t, 0 ≤ f t)
    {t : E396Unit} (ht : 0 < f t) : 0 < e396_unitAvg f := by
  apply intervalIntegral.integral_pos zero_lt_one (e396_unitExt f).continuous.continuousOn
    (fun _ _ => hf _)
  exact ⟨t,t.property,by rwa [e396_unitExt_val]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_bound (f : C(E396Unit,ℝ)) {B : ℝ} (hb : ∀ t, ‖f t‖ ≤ B) :
    ‖e396_unitAvg f‖ ≤ B := by
  rw [e396_unitAvg_apply]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (f:=fun t => f (Set.projIcc 0 1 zero_le_one t)) (fun _ _ => hb _)
  simpa using h




set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_riemann (f : C(E396Unit,ℝ)) :
    Tendsto (fun J : ℕ => 𝔼 i ∈ range J, f (e396_unitPoint i J)) atTop
      (𝓝 (e396_unitAvg f)) := by
  let F := e396_unitExt f
  have hc : Continuous F := F.continuous
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ (half_pos hε)
  have ht : Tendsto (fun J : ℕ => (1:ℝ)/J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with J hJ' hJ
  have hJr : 0 < (J:ℝ) := by positivity
  let a := fun i : ℕ => (i:ℝ)/J
  have ha (i : ℕ) : a (i+1) - a i = (1:ℝ)/J := by
    simp [a,add_div]
  have hi : e396_unitAvg f = ∑ i ∈ range J, ∫ t : ℝ in a i..a (i+1), F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ => hc.intervalIntegrable (a i) (a (i+1)))]
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a J = 1 := div_self hJr.ne'
    rw [ha0,ha1]
    rfl
  have he (i : ℕ) : |f (e396_unitPoint i J) / J - ∫ t : ℝ in a i..a (i+1), F t| ≤
      (ε/2) * (1/J) := by
    have hc' : f (e396_unitPoint i J) / J =
        ∫ _ : ℝ in a i..a (i+1), F (a i) := by
      rw [intervalIntegral.integral_const,ha,smul_eq_mul]
      change F (a i) / J = _
      ring
    rw [hc',← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),← Real.norm_eq_abs]
    have hle : a i ≤ a (i+1) := sub_nonneg.mp ((ha i).symm ▸ (by positivity : 0 ≤ (1:ℝ)/J))
    have hb (t) (ht : t ∈ Set.uIoc (a i) (a (i+1))) : ‖F (a i) - F t‖ ≤ ε/2 := by
      rw [Set.uIoc_of_le hle] at ht
      rw [← dist_eq_norm]
      apply le_of_lt
      apply hu
      refine lt_of_le_of_lt ((LipschitzWith.projIcc (show (0:ℝ) ≤ 1 by norm_num)).dist_le_mul _ _) ?_
      rw [NNReal.coe_one,one_mul,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact lt_of_le_of_lt ((sub_le_sub ht.2 (le_refl (a i))).trans_eq (ha i)) hJ'
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [ha,abs_of_pos (by positivity : 0 < (1:ℝ)/J)] at h
  rw [Real.dist_eq,expect_eq_sum_div_card,card_range,Finset.sum_div,hi,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => he i)))
  rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (J:ℝ) * (ε/2 * (1/J)) = ε/2 := by field_simp
  rw [hh]
  exact half_lt_self hε
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι) (D : ℕ) [NeZero D]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.productSlice (f : C(E396Unit × ZMod D × G.Space,ℝ)) (t : E396Unit) (r : ZMod D) :
    C(G.Space,ℝ) := (f.curry t).curry r

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productSlice_apply (f : C(E396Unit × ZMod D × G.Space,ℝ))
    (t : E396Unit) (r : ZMod D) (x : G.Space) :
    G.productSlice D f t r x = f (t,r,x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productSlice_continuous (f : C(E396Unit × ZMod D × G.Space,ℝ)) (r : ZMod D) :
    Continuous (fun t => G.productSlice D f t r) :=
  (show C(E396Unit × G.Space,ℝ) from ⟨fun p => f (p.1,r,p.2),f.continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩).curry.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.productFiber (f : C(E396Unit × ZMod D × G.Space,ℝ)) : C(E396Unit,ℝ) where
  toFun t := 𝔼 r, G.haar (G.productSlice D f t r)
  continuous_toFun := by
    simp only [expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun r _ => G.haar.continuous.comp
      (G.productSlice_continuous D f r))).div_const _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productFiber_apply (f : C(E396Unit × ZMod D × G.Space,ℝ)) (t : E396Unit) :
    G.productFiber D f t = 𝔼 r, G.haar (G.productSlice D f t r) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productFiber_bound (f : C(E396Unit × ZMod D × G.Space,ℝ)) (t : E396Unit) :
    (have := G.instCompact; ‖G.productFiber D f t‖ ≤ ‖f‖) := by
  have := G.instCompact
  rw [G.productFiber_apply,Real.norm_eq_abs]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty (fun r _ =>
    G.haar_bound (G.productSlice D f t r) (fun x => f.norm_coe_le_norm (t,r,x))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.productAvg : C(E396Unit × ZMod D × G.Space,ℝ) →L[ℝ] ℝ :=
  have := G.instCompact
  LinearMap.mkContinuous
    {toFun := fun f => e396_unitAvg (G.productFiber D f)
     map_add' := by
       intro f k
       change e396_unitAvg _ = e396_unitAvg _ + e396_unitAvg _
       rw [← map_add]
       congr 1
       ext t
       have he (r) : G.productSlice D (f+k) t r =
           G.productSlice D f t r + G.productSlice D k t r := rfl
       simp only [ContinuousMap.add_apply,G.productFiber_apply,he,map_add,expect_add_distrib]
     map_smul' := by
       intro a f
       change e396_unitAvg _ = a • e396_unitAvg _
       rw [← map_smul]
       congr 1
       ext t
       have he (r) : G.productSlice D (a • f) t r = a • G.productSlice D f t r := rfl
       simp only [ContinuousMap.smul_apply,G.productFiber_apply,he,map_smul,smul_eq_mul,mul_expect]}
    1 (by
      intro f
      change ‖e396_unitAvg (G.productFiber D f)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact e396_unitAvg_bound _ (G.productFiber_bound D f))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productAvg_apply (f : C(E396Unit × ZMod D × G.Space,ℝ)) :
    G.productAvg D f = e396_unitAvg (G.productFiber D f) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productAvg_one : G.productAvg D 1 = 1 := by
  have he : G.productFiber D 1 = 1 := by
    ext t
    rw [G.productFiber_apply]
    have h1 (r) : G.productSlice D 1 t r = 1 := rfl
    simp only [h1,G.haar_one,expect_const univ_nonempty,ContinuousMap.one_apply]
  rw [G.productAvg_apply,he,e396_unitAvg_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productAvg_nonneg (f : C(E396Unit × ZMod D × G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ G.productAvg D f := by
  apply e396_unitAvg_nonneg
  intro t
  rw [G.productFiber_apply]
  exact expect_nonneg (fun _ _ => G.haar_nonneg _ (fun _ => hf _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productAvg_pos (f : C(E396Unit × ZMod D × G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x)
    {x : E396Unit × ZMod D × G.Space} (hx : 0 < f x) :
    0 < G.productAvg D f := by
  apply e396_unitAvg_pos (G.productFiber D f) _ (t := x.1)
  · rw [G.productFiber_apply,expect_eq_sum_div_card]
    apply div_pos _ (by positivity)
    exact sum_pos' (fun _ _ => G.haar_nonneg _ (fun _ => hf _))
      ⟨x.2.1,mem_univ _,G.haar_pos _ (fun _ => hf _) (x := x.2.2) hx⟩
  · intro t
    rw [G.productFiber_apply]
    exact expect_nonneg (fun _ _ => G.haar_nonneg _ (fun _ => hf _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.productAvg_act (f k : C(E396Unit × ZMod D × G.Space,ℝ))
    (h : ∀ t r, ∃ a : ι → ℝ, ∀ x, f (t,r,x) = k (t,r,G.act a x)) :
    G.productAvg D f = G.productAvg D k := by
  rw [G.productAvg_apply,G.productAvg_apply]
  congr 1
  ext t
  rw [G.productFiber_apply,G.productFiber_apply]
  apply expect_congr rfl
  intro r _
  obtain ⟨a,ha⟩ := h t r
  have he : G.productSlice D f t r = G.slide a (G.productSlice D k t r) := ContinuousMap.ext ha
  rw [he,G.haar_act]
end
end

                
section
open Function Finset Filter
noncomputable section

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {H : E396Nil ι} {G : E396Nil κ} {r : ℕ} {χ : (κ → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.axis_slope {f : (ι → ℝ) → ℝ} (hf : E396RPoly H.w r f)
    {i : ι} (hi : H.w i = r) (x : ι → ℝ) (t : ℝ) :
    f (x + Pi.single i t) = f x + (f (Pi.single i 1) - f 0) * t := by
  subst r
  have hs : (Pi.single i t : ι → ℝ) = t • Pi.single i (1:ℝ) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hf.top_add H.pos x _ (H.single_low i t),hs,hf.high_line H.pos (H.single_low i 1)]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.axis_exists [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : E396RPoly H.w r f) {x y : ι → ℝ}
    (ha : ∀ i, H.w i < r → x i = y i) (hn : f x ≠ f y) :
    ∃ i, H.w i = r ∧ f (Pi.single i 1) ≠ f 0 := by
  by_contra! h
  let v (i : ι) : ι → ℝ := Pi.single i (x i - y i)
  have he (z : ι → ℝ) (i : ι) : f (z + v i) = f z := by
    rcases lt_trichotomy (H.w i) r with hi|hi|hi
    · simp [v,ha i hi]
    · unfold v
      rw [hf.axis_slope hi,h i hi,sub_self,zero_mul,add_zero]
    · apply hf.agree
      intro j hj
      have hji : j ≠ i := fun e => hi.not_ge (e ▸ hj)
      simp [v,hji]
  have hs (s : Finset ι) : f (y + ∑ i ∈ s, v i) = f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,add_comm (v i),← add_assoc,he,ih]
  have hx : y + ∑ i, v i = x := by
    ext j
    rw [Pi.add_apply,Finset.sum_apply,sum_eq_single j]
    · simp [v]
    · exact fun i _ hij => Pi.single_eq_of_ne hij.symm _
    · simp
  exact hn (hx ▸ hs univ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.pull [Fintype ι] {T : H.Morphism G} (hχ : G.WTest r χ)
    (hT : T.Filtered) {S : (κ → ℝ) → ι → ℝ}
    (hs : E396WMap true G.w H.w S) (hr : RightInverse S T.F) :
    H.WTest r (fun x => χ (T.F x)) := by
  have hp := hχ.poly.comp hT
  have h0 : χ (T.F 0) = 0 := by rw [T.zero,hχ.zero]
  refine ⟨hp,h0,?_,?_⟩
  · obtain ⟨i,hi,c,hc,h⟩ := hχ.slope
    have ha (j) (hj : H.w j < r) : S (Pi.single i 1) j = S 0 j :=
      (hs j).agree _ _ fun k hk => G.single_low i _ k (by omega)
    have hn : χ (T.F (S (Pi.single i 1))) ≠ χ (T.F (S 0)) := by
      rw [hr _,hr _]
      simpa only [zero_add] using
        (show χ (0 + Pi.single i 1) ≠ χ 0 by rw [h]; simp [hc])
    obtain ⟨j,hj,hne⟩ := hp.axis_exists ha hn
    obtain ⟨b,hb⟩ := hp.rat_value (e396_ratPoint_single j)
    refine ⟨j,hj,b,?_,?_⟩
    · intro he
      exact hne (by rw [← hb,he,Rat.cast_zero,h0])
    intro x t
    rw [hp.axis_slope hj,h0,sub_zero,hb]
  · have hh := hχ.defect.comp (E396WMap.comp hT (E396WMap.fst (v:=H.w)))
      (E396WMap.comp hT (E396WMap.snd (w:=H.w)))
    unfold E396BiPoly
    simp only [T.mul]
    exact hh

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.map [Fintype ι] {T : H.Morphism G} (hg : H.Strong U N g)
    (hT : T.Filtered) {S : (κ → ℝ) → ι → ℝ}
    (hs : E396WMap true G.w H.w S) (hr : RightInverse S T.F) :
    G.Strong U N (fun X t => T.F (g X t)) :=
  fun r _ hχ => hg r _ (hχ.pull hT hs hr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.map [Fintype ι] {T : H.Morphism G} {w : E396Window}
    {f : ℕ → ℝ → ι → ℝ} (hg : H.Balanced w f)
    (hT : T.Filtered) {S : (κ → ℝ) → ι → ℝ}
    (hs : E396WMap true G.w H.w S) (hr : RightInverse S T.F) :
    G.Balanced w (fun X t => T.F (f X t)) :=
  fun r _ hχ => hg r _ (hχ.pull hT hs hr)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.rescale [Fintype ι] (hg : H.Strong U N g) (d : ℕ) :
    (H.rescale d).Strong U N (fun X t => (H.rescaleCover d).F.symm (g X t)) := by
  let R := H.rescaleCover d
  let T : H.Morphism (H.rescale d) := ⟨R.F.symm,R.symm_mul,fun i => ⟨_,R.inv_poly i⟩⟩
  have ht : T.Filtered := by
    unfold E396Nil.Morphism.Filtered
    rw [H.rescale_weight]
    exact R.inv_poly
  exact hg.map ht R.poly R.F.symm_apply_apply
end
end

            
section
open Filter Finset Polynomial
section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {w : ι → ℕ} {v : κ → ℕ}
    {U : Ultrafilter α} {a : α → ℝ → ι → ℝ} {M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.uniform_den [Fintype κ] {p : (ι → ℝ) → κ → ℝ}
    (hp : E396WMap true w v p) (hw : ∀ i, 0 < w i) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ x : ι → ℝ, (∀ i, e396_clear M (x i)) →
      ∀ i, e396_clear K (p x i) := by
  classical
  choose D hD hd using fun i => (hp i).den
  let L (i : κ) := D i * M ^ (v i)
  refine ⟨∏ i, L i,prod_pos (fun i _ => Nat.mul_pos (hD _) (pow_pos hM _)),?_⟩
  intro x hx i
  have hh : e396_wden w M x := fun i => (hx i).mono (dvd_pow_self _ (hw i).ne')
  exact (hd i M x hh).mono (dvd_prod_of_mem L (mem_univ i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.den [Fintype ι] (ha : G.Rational U a) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ X in (U : Filter α), ∀ n : ℤ, ∀ i, e396_clear M (a X n i) := by
  classical
  choose D hD hd using ha.2
  refine ⟨∏ i, D i,prod_pos (fun i _ => hD i),?_⟩
  filter_upwards [eventually_all.mpr hd] with X hx n i
  exact (hx i n).mono (dvd_prod_of_mem D (mem_univ i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_cover_poly_den (P : ℝ[X]) (M d : ℕ) (hM : 0 < M) (hd : P.natDegree ≤ d)
    (h0 : P.eval 0 = 0) (hint : ∀ n : ℕ, e396_clear M (P.eval (n:ℝ))) :
    ∃ z : ℤ, (z:ℝ) = P.eval ((M * d.factorial:ℕ):ℝ) := by
  obtain ⟨z,hz⟩ := e396_cover_poly (C (M:ℝ) * P) M d
    (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hd)) (by simp [h0]) (fun n => by
      rw [eval_mul,eval_C]; exact hint n)
  rw [eval_mul,eval_C] at hz
  exact ⟨z,mul_left_cancel₀ (by positivity : (M:ℝ) ≠ 0) hz.symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.den_period [Fintype ι] (G : E396Nil ι) (hM : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ ∀ g : ℝ → ι → ℝ, G.Seq g →
      (∀ n : ℤ, ∀ i, e396_clear M (g n i)) → G.Period g D := by
  have hp := G.mprod (G.minv (E396WMap.fst (w:=G.w) (v:=G.w) (rat:=true))) .snd
  obtain ⟨K,hK,hh⟩ := hp.uniform_den (by rintro (i|i) <;> exact G.pos i) hM
  let d := univ.sup G.w
  refine ⟨K*d.factorial,Nat.mul_pos hK (Nat.factorial_pos d),?_⟩
  intro g hg hg' n
  let f := fun t : ℝ => G.mul (G.inv (g n)) (g (1*t+n))
  have hf : G.Seq f := (hg.reparam 1 n).left_const _
  have h0 : f 0 = 0 := by simp [f,G.inv_mul]
  have hi (u : ℕ) (i) : e396_clear K (f u i) := by
    have hu := hh (Sum.elim (g n) (g ((u:ℤ)+n:ℤ))) (by
      rintro (i|i)
      · exact hg' n i
      · exact hg' ((u:ℤ)+n) i) i
    change e396_clear K (G.mul (G.inv (g n)) (g ((u:ℤ)+n:ℤ)) i) at hu
    simpa only [f,one_mul,Int.cast_add,Int.cast_natCast] using hu
  symm
  rw [G.proj_eq_iff]
  intro i
  obtain ⟨P,hP,he⟩ := hf i
  have h := e396_cover_poly_den P K d hK (hP.trans (le_sup (mem_univ _))) (by rw [← he,h0]; rfl)
    (fun u => by rw [← he]; exact hi u i)
  rw [← he] at h
  simpa only [f,Int.cast_add,Int.cast_natCast,one_mul,add_comm (n:ℝ)] using h

end
end

                 
section
open Filter Finset

section

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
    {a : α → ℝ → ι → ℝ} {M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.stabilize {f : α → ℝ} (hM : 0 < M)
    (h : ∀ᶠ X in (U : Filter α), e396_clear M (f X) ∧ |f X| ≤ 1) :
    ∃ c : ℝ, (∃ q : ℚ, (q:ℝ) = c) ∧ ∀ᶠ X in (U : Filter α), f X = c := by
  let s := Icc (-(M:ℤ)) (M:ℤ)
  have he : ∃ z ∈ s, ∀ᶠ X in (U : Filter α), (z:ℝ) = M * f X := by
    by_contra! hne
    have hh : ∀ᶠ X in (U : Filter α), ∀ z ∈ s, (z:ℝ) ≠ M * f X :=
      (eventually_all_finset s).mpr hne
    obtain ⟨X,⟨hx,hb⟩,hn⟩ := (h.and hh).exists
    obtain ⟨z,hz,hz'⟩ := hx.numerator (B:=1) (by simpa using hb)
    exact hn z (mem_Icc.mpr (abs_le.mp (by simpa using hz'))) hz
  obtain ⟨z,_,hz⟩ := he
  refine ⟨(z:ℝ) / M,⟨(z:ℚ)/M,by push_cast; rfl⟩,?_⟩
  filter_upwards [hz] with X hz
  rw [hz,mul_comm,mul_div_cancel_right₀ _ (by positivity : (M:ℝ) ≠ 0)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rational_stabilize (G : E396Nil ι) {x : α → ι → ℝ} (hM : 0 < M)
    (h : ∀ᶠ X in (U : Filter α), ∀ i, e396_clear M (x X i)) :
    ∃ y, e396_ratPoint y ∧ ∀ᶠ X in (U : Filter α), G.proj (x X) = G.proj y := by
  obtain ⟨K,hK,hh⟩ := G.mul_poly.uniform_den (by rintro (i|i) <;> exact G.pos i) hM
  choose z hz hb using fun X => G.lattice_cover (x X)
  let f (X : α) (i : ι) := G.mul (x X) (z X) i
  have he (i : ι) : ∀ᶠ X in (U : Filter α), e396_clear K (f X i) ∧ |f X i| ≤ 1 := by
    filter_upwards [h] with X hX
    refine ⟨hh (Sum.elim (x X) (z X)) ?_ i,?_⟩
    · rintro (j|j)
      · exact hX _
      obtain ⟨u,hu⟩ := hz X j
      exact ⟨(M:ℤ)*u,by rw [Int.cast_mul,Int.cast_natCast,hu]; rfl⟩
    rw [abs_of_nonneg (hb X i).1]
    exact (hb X i).2.le
  choose y hy hh using fun i => e396_clear.stabilize (f:=fun X => f X i) hK (he i)
  refine ⟨y,hy,?_⟩
  filter_upwards [eventually_all.mpr hh] with X hX
  rw [← G.proj_mul_int _ (hz X)]
  exact congrArg G.proj (funext hX)

                                                                            
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.periodic (ha : G.Rational U a) :
    ∃ D : ℕ, 0 < D ∧ ∃ y : ZMod D → ι → ℝ, (∀ b, e396_ratPoint (y b)) ∧
      ∀ᶠ X in (U : Filter α), ∀ n : ℤ, G.proj (a X n) = G.proj (y n) := by
  obtain ⟨M,hM,he⟩ := ha.den
  obtain ⟨D,hD,hh⟩ := G.den_period hM
  let : NeZero D := ⟨hD.ne'⟩
  have he' (b : ZMod D) : ∀ᶠ X in (U : Filter α), ∀ i, e396_clear M (a X b.val i) := by
    filter_upwards [he] with X hX i
    simpa only [Int.cast_natCast] using hX b.val i
  choose y hy hz using fun b : ZMod D =>
    G.rational_stabilize (x:=fun X => a X b.val) hM (he' b)
  refine ⟨D,hD,y,hy,?_⟩
  filter_upwards [he,eventually_all.mpr hz] with X hX hz n
  exact (E396Nil.periodic_proj_val (hh _ (ha.1 X) hX) rfl).symm.trans (hz n)

end
end

               
section
open Filter Finset Function

section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.rescale {v : ℝ → κ → ℝ} (hv : H.Seq v) (d : ℕ) :
    (H.rescale d).Seq (fun t => (H.rescaleCover d).F.symm (v t)) := by
  apply hv.map
  rw [H.rescale_weight]
  exact (H.rescaleCover d).inv_poly.real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.packet (ha : G.Factor H U N g h) :
    ∃ (T : H.Morphism G) (l : α → ℝ → ι → ℝ) (M : ℕ) (y : ZMod M → ι → ℝ),
      T.Filtered ∧ T.Integral ∧ G.Smooth U N l ∧ 0 < M ∧ (∀ b, e396_ratPoint (y b)) ∧
      ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d →
        ∃ π : ZMod M → (H.rescale d).Space → G.Space, (∀ b, Continuous (π b)) ∧
          (∀ b x, π b ((H.rescale d).proj x) =
            G.proj (G.mul (T.F ((H.rescaleCover d).F x)) (y b))) ∧
          ∀ᶠ X in (U : Filter α), ∀ n : ℤ, G.proj (g X n) =
            G.act (l X n) (π n ((H.rescale d).proj ((H.rescaleCover d).F.symm (h X n)))) := by
  obtain ⟨T,l,r,hT,hi,hl,hr,he⟩ := ha
  obtain ⟨M,hM,y,hy,hr'⟩ := hr.periodic
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨D,hD,_,hv⟩ := T.packet hT y hy 1 Nat.zero_lt_one
  refine ⟨T,l,M,y,hT,hi,hl,hM,hy,D,hD,?_⟩
  intro d hd hD'
  choose π hπ hp using hv d hd hD'
  refine ⟨π,hπ,hp,?_⟩
  filter_upwards [he,hr'] with X he hr' n
  rw [he,hp,Equiv.apply_symm_apply,← G.act_proj,hr',G.act_mul,G.act_proj]
  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Factor.strong_packet [DecidableEq κ]
    (ha : G.Factor H U N g h) (hh : ∀ X, H.Seq (h X)) (hs : H.Strong U N h) :
    ∃ (L : E396Nil κ) (v : α → ℝ → κ → ℝ) (l : α → ℝ → ι → ℝ) (M : ℕ)
      (π : ZMod M → L.Space → G.Space), L.w = H.w ∧
      (∀ X, L.Seq (v X)) ∧ L.Strong U N v ∧ G.Smooth U N l ∧ 0 < M ∧ (∀ b, Continuous (π b)) ∧
      ∀ᶠ X in (U : Filter α), ∀ n : ℤ, G.proj (g X n) = G.act (l X n) (π n (L.proj (v X n))) := by
  obtain ⟨_,l,M,_,_,_,hl,hM,_,D,hD,h⟩ := ha.packet
  obtain ⟨π,hπ,_,he⟩ := h D hD dvd_rfl
  exact ⟨H.rescale D,_,l,M,π,H.rescale_weight _,fun X => (hh X).rescale D,hs.rescale D,
    hl,hM,hπ,he⟩

end
end

                
section
open Finset
noncomputable section

variable {ι : Type} {w : ι → ℕ} {d r : ℕ} {f g : (ι → ℝ) → ℝ}

                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_twice (w : ι → ℕ) (x : ι → ℝ) (i : ι) := (2:ℝ)^w i * x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Leading (w : ι → ℕ) (d : ℕ) (f g : (ι → ℝ) → ℝ) : Prop where
  src : E396RPoly w d f
  dst : E396RPoly w d g
  small : E396RPoly w (d-1) (fun x => f x - g x)
  exact0 : d = 0 → f = g
  twice : ∀ x, g (e396_twice w x) = 2^d * g x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.leading (hf : E396RPoly w d f) :
    ∃ g, E396Leading w d f g := by
  induction hf with
  | const c hc =>
    exact ⟨_,.mk (.const c hc) (.const c hc) (by simp; exact .zero) (fun _ => rfl) (by simp)⟩
  | var i =>
    exact ⟨_,.mk (.var i) (.var i) (by simp; exact .zero) (fun _ => rfl) (fun _ => rfl)⟩
  | @add d f g hf hg h₁ h₂ =>
    obtain ⟨F,H⟩ := h₁
    obtain ⟨G,K⟩ := h₂
    exact ⟨_,.mk (hf.add hg) (H.dst.add K.dst)
      (by simpa only [add_sub_add_comm] using H.small.add K.small)
      (fun he => by rw [H.exact0 he,K.exact0 he]) (by simp [H.twice,K.twice,mul_add])⟩
  | @mul d r f g hf hg h₁ h₂ =>
    obtain ⟨F,H⟩ := h₁
    obtain ⟨G,K⟩ := h₂
    refine ⟨_,.mk (hf.mul hg) (H.dst.mul K.dst) ?_ ?_ ?_⟩
    · have hL : E396RPoly w (d+r-1) (fun x => (f x - F x)*g x) := by
        by_cases hd : d = 0
        · simp only [H.exact0 hd,sub_self,zero_mul]; exact .zero
        exact .mono (H.small.mul hg) (by omega)
      have hR : E396RPoly w (d+r-1) (fun x => F x*(g x - G x)) := by
        by_cases hr : r = 0
        · simp only [K.exact0 hr,sub_self,mul_zero]; exact .zero
        exact .mono (H.dst.mul K.small) (by omega)
      convert hL.add hR using 1
      ext x
      ring
    · intro hd
      rw [H.exact0 (by omega),K.exact0 (by omega)]
    · intro x
      rw [H.twice,K.twice,pow_add]
      ring
  | @mono d r f hf h h₁ =>
    rcases h.eq_or_lt with rfl|h
    · exact h₁
    exact ⟨_,.mk (.mono hf h.le) .zero
      (by simpa using hf.mono (show d ≤ r-1 by omega)) (by omega) (by simp)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.twice_zero (hf : E396RPoly w d f) (hw : ∀ i, 0 < w i)
    (ht : ∀ x, f (e396_twice w x) = 2^r * f x) (h : d < r) : f = 0 := by
  induction d with
  | zero =>
    funext x
    have he := hf.agree (e396_twice w x) x (fun i hi => (not_lt.mpr hi (hw i)).elim)
    rw [ht] at he
    have hp : (1:ℝ) < 2 ^ r := one_lt_pow₀ (by norm_num) (by omega)
    exact (mul_eq_zero.mp (show ((2:ℝ)^r-1) * f x = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left
      (sub_ne_zero.mpr hp.ne')
  | succ d ih =>
    have he : E396RPoly w d (fun x => 2^(d+1) * f x - f (e396_twice w x)) := by
      have e : e396_wdilate w 2 = e396_twice w := by ext x i; simp [e396_twice,e396_wdilate]
      simpa only [e,Int.cast_ofNat,Nat.add_sub_cancel] using
        hf.dilate_error hw 2
    have hh := he.mul (E396WPoly.ratCast (d:=0) (((2:ℚ)^(d+1)-2^r)⁻¹))
    have hz : (2:ℝ)^(d+1) - 2^r ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h).ne
    refine ih ?_ (by omega)
    convert hh using 1
    ext x
    rw [ht,← sub_mul,Rat.cast_inv,Rat.cast_sub,Rat.cast_pow,Rat.cast_pow,Rat.cast_ofNat,
      mul_comm _ (f x),mul_assoc,mul_inv_cancel₀ hz,mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Leading.unique {g' : (ι → ℝ) → ℝ} (h : E396Leading w d f g)
    (h' : E396Leading w d f g') (hw : ∀ i, 0 < w i) : g = g' := by
  by_cases hd : d = 0
  · exact (h.exact0 hd).symm.trans (h'.exact0 hd)
  have he : E396RPoly w (d-1) (fun x => g x - g' x) := by
    convert h'.small.sub h.small using 1
    ext x
    ring
  exact sub_eq_zero.mp (he.twice_zero hw (r:=d) (by simp [h.twice,h'.twice,mul_sub]) (by omega))

end
end

             
section
noncomputable section

variable {ι κ μ : Type} {w : ι → ℕ} {v : κ → ℕ} {u : μ → ℕ}
    {f F : (ι → ℝ) → κ → ℝ} {g G : (κ → ℝ) → μ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Graded (w : ι → ℕ) (v : κ → ℕ) (f F : (ι → ℝ) → κ → ℝ) :=
  ∀ i, E396Leading w (v i) (fun x => f x i) (fun x => F x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.graded (hf : E396WMap true w v f) : ∃ F, E396Graded w v f F := by
  choose T hT using fun i => (hf i).leading
  exact ⟨fun x i => T i x,hT⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.src (hf : E396Graded w v f F) : E396WMap true w v f := fun i => (hf i).src

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.dst (hf : E396Graded w v f F) : E396WMap true w v F := fun i => (hf i).dst

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.twice (hf : E396Graded w v f F) (x) :
    F (e396_twice w x) = e396_twice v (F x) := funext fun i => (hf i).twice x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.unique {F' : (ι → ℝ) → κ → ℝ} (hf : E396Graded w v f F)
    (hf' : E396Graded w v f F') (hw : ∀ i, 0 < w i) : F = F' :=
  funext fun x => funext fun i => congrFun ((hf i).unique (hf' i) hw) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.equal {f' F' : (ι → ℝ) → κ → ℝ} (hf : E396Graded w v f F)
    (hf' : E396Graded w v f' F') (hw : ∀ i, 0 < w i) (h : ∀ x, f x = f' x) : ∀ x, F x = F' x :=
  congrFun (hf.unique ((funext h : f = f') ▸ hf') hw)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.self (hf : E396WMap true w v f)
    (ht : ∀ x, f (e396_twice w x) = e396_twice v (f x)) : E396Graded w v f f :=
  fun i => ⟨hf i,hf i,by simp; exact .zero,fun _ => rfl,fun x => congrFun (ht x) i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.id : E396Graded w w (fun x => x) (fun x => x) :=
  .self .id fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.fst :
    E396Graded (Sum.elim w v) w (fun x => x ∘ Sum.inl) (fun x => x ∘ Sum.inl) :=
  .self .fst fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.snd :
    E396Graded (Sum.elim w v) v (fun x => x ∘ Sum.inr) (fun x => x ∘ Sum.inr) :=
  .self .snd fun _ => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.zero : E396Graded w v (fun _ => 0) (fun _ => 0) :=
  .self .zero fun _ => funext fun i => by simp [e396_twice]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.pair {h H : (ι → ℝ) → μ → ℝ}
    (hf : E396Graded w v f F) (hh : E396Graded w u h H) :
    E396Graded w (Sum.elim v u) (fun x => Sum.elim (f x) (h x))
      (fun x => Sum.elim (F x) (H x)) := by
  rintro (i|i)
  · exact hf i
  · exact hh i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.small {d : ℕ} {a : (κ → ℝ) → ℝ}
    (hf : E396Graded w v f F) (ha : E396RPoly v d a) :
    E396RPoly w (d-1) (fun x => a (f x) - a (F x)) :=
  ha.diff hf.src hf.dst
    (fun i hi x => congrFun ((hf i).exact0 (by omega)) x) (fun i _ => (hf i).small)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Graded.comp (hg : E396Graded v u g G) (hf : E396Graded w v f F) :
    E396Graded w u (fun x => g (f x)) (fun x => G (F x)) := by
  intro i
  refine ⟨hg.src.comp hf.src i,hg.dst.comp hf.dst i,?_,?_,?_⟩
  · convert (hf.small (hg i).src).add ((hg i).small.comp hf.dst) using 1
    ext x
    ring
  · intro he
    ext x
    exact ((hg i).src.agree (f x) (F x) fun j hj =>
      congrFun ((hf j).exact0 (by omega)) x).trans (congrFun ((hg i).exact0 he) (F x))
  · intro x
    dsimp only
    rw [hf.twice,hg.twice]
    rfl

end
end

             
section
noncomputable section

variable {ι κ μ : Type} {v : μ → ℕ} (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gradMul (x y : ι → ℝ) : ι → ℝ := G.mul_poly.graded.choose (Sum.elim x y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gradInv : (ι → ℝ) → ι → ℝ := G.inv_poly.graded.choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_combine {f F g H : (μ → ℝ) → ι → ℝ}
    (hf : E396Graded v G.w f F) (hg : E396Graded v G.w g H) :
    E396Graded v G.w (fun x => G.mul (f x) (g x)) (fun x => G.gradMul (F x) (H x)) :=
  G.mul_poly.graded.choose_spec.comp (hf.pair hg)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_inv : E396Graded G.w G.w G.inv G.gradInv :=
  G.inv_poly.graded.choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_mul :
    E396Graded (Sum.elim G.w G.w) G.w
      (fun z => G.mul (z ∘ Sum.inl) (z ∘ Sum.inr))
      (fun z => G.gradMul (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
  G.grad_combine .fst .snd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_zero_mul (x) : G.gradMul 0 x = x :=
  (G.grad_combine .zero .id).equal .id G.pos G.zero_mul x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_mul_zero (x) : G.gradMul x 0 = x :=
  (G.grad_combine .id .zero).equal .id G.pos G.mul_zero x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_inv_mul (x) : G.gradMul (G.gradInv x) x = 0 :=
  (G.grad_combine G.grad_inv .id).equal .zero G.pos G.inv_mul x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_mul_inv (x) : G.gradMul x (G.gradInv x) = 0 :=
  (G.grad_combine .id G.grad_inv).equal .zero G.pos G.mul_inv x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_assoc (x y z) :
    G.gradMul (G.gradMul x y) z = G.gradMul x (G.gradMul y z) := by
  let W := Sum.elim G.w (Sum.elim G.w G.w)
  let a := fun t : ι ⊕ ι ⊕ ι → ℝ => t ∘ Sum.inl
  let b := fun t : ι ⊕ ι ⊕ ι → ℝ => t ∘ Sum.inr ∘ Sum.inl
  let c := fun t : ι ⊕ ι ⊕ ι → ℝ => t ∘ Sum.inr ∘ Sum.inr
  have ha : E396Graded W G.w a a := .fst
  have hb : E396Graded W G.w b b := E396Graded.fst.comp .snd
  have hc : E396Graded W G.w c c := E396Graded.snd.comp .snd
  exact (G.grad_combine (G.grad_combine ha hb) hc).equal
    (G.grad_combine ha (G.grad_combine hb hc))
    (by rintro (i|i|i) <;> exact G.pos i)
    (fun t => G.assoc (a t) (b t) (c t)) (Sum.elim x (Sum.elim y z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_mul {A : E396Nil κ} {G : E396Nil ι}
    (a : A.Morphism G) {F : (κ → ℝ) → ι → ℝ} (hf : E396Graded A.w G.w a.F F) (x y) :
    F (A.gradMul x y) = G.gradMul (F x) (F y) :=
  (hf.comp A.grad_mul).equal (G.grad_combine (hf.comp .fst) (hf.comp .snd))
    (by rintro (i|i) <;> exact A.pos i) (fun _ => a.mul _ _) (Sum.elim x y)

end
end

               
section
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] (G : E396Nil ι)

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gradK : ℕ :=
  (e396_scale_mul_int (M:=G.gradMul) G.grad_mul.dst G.grad_zero_mul G.grad_mul_zero).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradK_pos : 0 < G.gradK :=
  (e396_scale_mul_int (M:=G.gradMul) G.grad_mul.dst G.grad_zero_mul G.grad_mul_zero).choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gradScale : (ι → ℝ) ≃ (ι → ℝ) := e396_dilate_equiv ι G.gradK_pos

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_poly : E396WMap true G.w G.w G.gradScale :=
  E396WMap.id.scale_nat G.gradK

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_back : E396WMap true G.w G.w G.gradScale.symm :=
  E396WMap.id.scale_inv G.gradK

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_zero : G.gradScale 0 = 0 := smul_zero (G.gradK:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_zero' : G.gradScale.symm 0 = 0 := smul_zero (G.gradK:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_int (x y : ι → ℝ) (hx : e396_intPoint x) (hy : e396_intPoint y) :
    e396_intPoint (G.gradScale.symm (G.gradMul (G.gradScale x) (G.gradScale y))) :=
  (e396_scale_mul_int (M:=G.gradMul) G.grad_mul.dst G.grad_zero_mul G.grad_mul_zero).choose_spec.2
    G.gradK G.gradK_pos dvd_rfl x y hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.grad : E396Nil ι := by
  let T := G.gradScale
  let M := fun x y => T.symm (G.gradMul (T x) (T y))
  let I := fun x => T.symm (G.gradInv (T x))
  have hm : E396WMap true (Sum.elim G.w G.w) G.w
      (fun z => M (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    G.gradScale_back.comp (G.grad_mul.dst.comp
      ((G.gradScale_poly.comp .fst).pair (G.gradScale_poly.comp .snd)))
  have hi : E396WMap true G.w G.w I :=
    G.gradScale_back.comp (G.grad_inv.dst.comp G.gradScale_poly)
  have hl (x) : M 0 x = x := by simp [M,T,G.gradScale_zero,G.grad_zero_mul]
  have hr (x) : M x 0 = x := by simp [M,T,G.gradScale_zero,G.grad_mul_zero]
  have hL (x) : M (I x) x = 0 := by simp [M,I,T,G.grad_inv_mul,G.gradScale_zero']
  have hR (x) : M x (I x) = 0 := by simp [M,I,T,G.grad_mul_inv,G.gradScale_zero']
  have ha (x y z) : M (M x y) z = M x (M y z) := by simp [M,G.grad_assoc]
  exact ⟨G.w,G.pos,M,I,ha,hl,hr,hL,hR,hm,hi,fun {x y} => G.gradScale_int x y,
    fun {x} hx => e396_scale_inverse_int (M:=M) hm G.pos hl G.gradScale_int hx (hR x)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grad_w : G.grad.w = G.w := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_mul (x y) :
    G.gradScale (G.grad.mul x y) = G.gradMul (G.gradScale x) (G.gradScale y) :=
  G.gradScale.apply_symm_apply _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gradScale_symm_mul (x y) :
    G.gradScale.symm (G.gradMul x y) = G.grad.mul (G.gradScale.symm x) (G.gradScale.symm y) := by
  apply G.gradScale.injective
  simp [G.gradScale_mul]

variable {G} {A : E396Nil κ} (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.grad {F : (κ → ℝ) → ι → ℝ} (hf : E396Graded A.w G.w a.F F) :
    A.grad.Morphism G.grad where
  F := fun x => G.gradScale.symm (F (A.gradScale x))
  mul := by
    intro x y
    rw [A.gradScale_mul,a.grad_mul hf,G.gradScale_symm_mul]
  poly := fun i => ⟨_,(G.gradScale_back.comp (hf.dst.comp A.gradScale_poly)) i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_filtered {F : (κ → ℝ) → ι → ℝ}
    (hf : E396Graded A.w G.w a.F F) : (a.grad hf).Filtered :=
  G.gradScale_back.comp (hf.dst.comp A.gradScale_poly)

end
end

                     
section
open Function
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : E396Nil ι} {G : E396Nil κ} {χ : (κ → ℝ) → ℝ}

omit [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.grad_defect (hχ : G.grad.Horiz χ) {r : ℕ}
    (hp : E396RPoly G.w r χ) :
    E396BiPoly true G.w (r-1) (fun x y =>
      χ (G.gradScale.symm (G.mul x y)) -
      χ (G.gradScale.symm x) - χ (G.gradScale.symm y)) := by
  have he := G.grad_mul.small (hp.comp G.gradScale_back)
  unfold E396BiPoly
  simpa only [G.gradScale_symm_mul,hχ.law,sub_add_eq_sub_sub] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.grad_test (hχ : G.grad.Horiz χ) (i : κ)
    (hp : E396RPoly G.w (G.w i) χ) (hn : χ (Pi.single i 1) ≠ 0) :
    G.WTest (G.w i) (fun x => χ (G.gradScale.symm x)) := by
  have hd : χ (G.gradScale.symm 0) = 0 := by rw [G.gradScale_zero',hχ.zero]
  have hc := hp.comp G.gradScale_back
  refine ⟨hc,hd,?_,hχ.grad_defect hp⟩
  have hw (t : ℝ) : χ (G.gradScale.symm (Pi.single i t)) =
      (G.gradK:ℝ)⁻¹ * χ (Pi.single i 1) * t := by
    have hs : G.gradScale.symm (Pi.single i t) =
        ((G.gradK:ℝ)⁻¹ * t) • (Pi.single i (1:ℝ) : κ → ℝ) := by
      change (G.gradK:ℝ)⁻¹ • (Pi.single i t : κ → ℝ) = _
      ext j
      by_cases h : j = i <;> simp [h]
    rw [hs,hχ.top_smul hp _ (G.single_low i 1)]
    ring
  obtain ⟨q,hq⟩ := hc.rat_value (e396_ratPoint_single i)
  change (q:ℝ) = χ (G.gradScale.symm (Pi.single i 1)) at hq
  rw [hw,mul_one] at hq
  refine ⟨i,rfl,q,?_,?_⟩
  · have := G.gradK_pos
    exact fun h => (mul_ne_zero (show (G.gradK:ℝ)⁻¹ ≠ 0 by positivity) hn)
      (hq.symm.trans (by simp [h]))
  intro x t
  exact (hc.top_add G.pos x _ (G.single_low i t)).trans (by rw [hd,sub_zero,hw,hq])

variable (a : A.Morphism G) {F : (ι → ℝ) → κ → ℝ}

omit [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_corr (hf : E396Graded A.w G.w a.F F) (x) :
    (a.grad hf).F (A.gradScale.symm x) = G.gradScale.symm (F x) := by
  change G.gradScale.symm (F (A.gradScale (A.gradScale.symm x))) = _
  rw [Equiv.apply_symm_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_obstruction (hf : E396Graded A.w G.w a.F F)
    (h : ¬ Surjective (a.grad hf).F) :
    ∃ r : ℕ, ∃ ψ, G.WTest r ψ ∧ E396RPoly A.w (r-1) (fun x => ψ (a.F x)) := by
  obtain ⟨η,hη,⟨y,hy⟩,hz⟩ := (a.grad hf).obstruction h
  obtain ⟨i,hp,hn⟩ := hη.top_index (fun h => hy (congrFun h y))
  refine ⟨_,_,hη.grad_test i hp hn,?_⟩
  have he := hf.small (hp.comp G.gradScale_back)
  simpa only [← a.grad_corr hf,hz,sub_zero,G.grad_w] using he

end
end

                 
section
noncomputable section

open Finset Function

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ}
    {f : (ι → ℝ) → κ → ℝ} {L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.dilate (hL : E396Tangent f L)
    (hd : ∀ i x, f (fun j => (2:ℝ)^A.w j * x j) i = 2^G.w i * f x i) (i : κ) (x : ι → ℝ) :
    L (fun j => (2:ℝ)^A.w j * x j) i = 2^G.w i * L x i := by
  have he (t : ℝ) : f (t • (fun j => (2:ℝ)^A.w j * x j)) i = 2^G.w i * f (t • x) i := by
    rw [← hd]
    congr 2
    funext j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have h := hL.line (fun j => (2:ℝ)^A.w j * x j) i
  simp only [he] at h
  exact h.unique ((hL.line x i).const_mul _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Tangent.dilate_low [Finite ι] (hL : E396Tangent f L)
    (hd : ∀ i x, f (fun j => (2:ℝ)^A.w j * x j) i = 2^G.w i * f x i) (i : κ)
    (x : ι → ℝ) (hx : ∀ j, G.w i ≤ A.w j → x j = 0) : L x i = 0 := by
  classical
  let := Fintype.ofFinite ι
  have he : x = ∑ j : ι, Pi.single j (x j) := by
    funext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · exact fun k _ h => Pi.single_eq_of_ne h.symm _
    · simp
  rw [he,map_sum,Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : G.w i ≤ A.w j
  · simp [hx _ hj]
  have h := hL.dilate hd i (Pi.single j (x j))
  have hh : (fun k => (2:ℝ)^A.w k * (Pi.single j (x j) : ι → ℝ) k) =
      (2:ℝ)^A.w j • (Pi.single j (x j) : ι → ℝ) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [hh,map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left
    (ne_of_lt (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num) (lt_of_not_ge hj)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.graded_lift [Finite ι] [DecidableEq κ] {R : (κ → ℝ) → ι → ℝ}
    (hf : E396WMap true A.w G.w f) (h0 : f 0 = 0)
    (hd : ∀ i x, f (fun j => (2:ℝ)^A.w j * x j) i = 2^G.w i * f x i)
    (hp : ∀ i, ∃ d, E396RPoly G.w d (fun y => R y i)) (hR : R 0 = 0)
    (hi : RightInverse R f) :
    ∀ i, ∃ x, e396_ratPoint x ∧ (∀ j, A.w j < G.w i → x j = 0) ∧
      (∀ j, G.w j ≤ G.w i → f x j = (Pi.single i (1:ℝ) : κ → ℝ) j) := by
  obtain ⟨L,hL⟩ := hf.any.linearization
  obtain ⟨M,hM⟩ := (show E396UMap true G.w R from hp).linearization
  intro i
  let y : κ → ℝ := Pi.single i (1:ℝ)
  let x (j : ι) := if A.w j < G.w i then 0 else M y j
  have hx (j : ι) (hj : A.w j < G.w i) : x j = 0 := ite_eq_left hj
  refine ⟨x,?_,hx,?_⟩
  · intro j
    by_cases hj : A.w j < G.w i
    · exact ⟨0,by simp [hx j hj]⟩
    exact (hM.ratPoint (e396_ratPoint_single i) j).imp fun _ h => h.trans (ite_eq_right hj).symm
  · intro j hj
    rw [← hL.high_eq hf h0 hx j hj]
    rcases lt_or_eq_of_le hj with hj|hj
    · rw [hL.high_zero hf h0 hx j hj,G.single_low i 1 j hj]
    have he := hL.dilate_low hd j (M y - x) (by
      intro k hk
      have hk' : ¬A.w k < G.w i := by omega
      simp [x,hk'])
    rw [map_sub,Pi.sub_apply,hL.leftInverse hM hR hi y] at he
    exact (sub_eq_zero.mp he).symm
end
end

                     
section
open Function
noncomputable section

variable {ι κ : Type} {A : E396Nil ι} {G : E396Nil κ} (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.rightInverse_zero [Finite κ] (h : Surjective a.F) :
    ∃ R, E396UMap true G.w R ∧ R 0 = 0 ∧ RightInverse R a.F := by
  obtain ⟨R,hp,hR⟩ := a.rightInverse h
  change E396UMap true G.w R at hp
  have hc : E396WMap true G.w A.w (fun _ => R 0) :=
    .const _ (fun _ => hp.ratPoint e396_intPoint_zero.toRat)
  refine ⟨_,A.mprod_any (A.inv_poly.comp hc).any hp,A.inv_mul _,?_⟩
  intro y
  dsimp only
  rw [a.mul,a.inv,hR _,hR _,show G.inv 0 = 0 by simpa [G.mul_zero] using G.inv_mul 0,
    G.zero_mul]

variable [Fintype ι] [Fintype κ] {F : (ι → ℝ) → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_zero (hf : E396Graded A.w G.w a.F F) : F 0 = 0 := by
  have he := a.grad_corr hf 0
  rw [A.gradScale_zero',(a.grad hf).zero] at he
  exact G.gradScale.symm.injective (he.symm.trans G.gradScale_zero'.symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_inverse (hf : E396Graded A.w G.w a.F F)
    (h : Surjective (a.grad hf).F) :
    ∃ R, E396UMap true G.w R ∧ R 0 = 0 ∧ RightInverse R F := by
  obtain ⟨R,hp,h₀,hR⟩ := (a.grad hf).rightInverse_zero h
  refine ⟨fun y => A.gradScale (R (G.gradScale.symm y)),
    A.gradScale_poly.any.comp (hp.comp G.gradScale_back.any),?_,?_⟩
  · dsimp only
    rw [G.gradScale_zero',h₀,A.gradScale_zero]
  · intro y
    exact G.gradScale.symm.injective (hR (G.gradScale.symm y))

variable [DecidableEq κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.grad_lift (hf : E396Graded A.w G.w a.F F)
    (h : Surjective (a.grad hf).F) :
    ∃ R, E396WMap true G.w A.w R ∧ RightInverse R a.F := by
  obtain ⟨R,hp,h₀,hR⟩ := a.grad_inverse hf h
  have hl := hf.dst.graded_lift (a.grad_zero hf) (fun i => (hf i).twice) hp h₀ hR
  apply a.filtered_rightInverse hf.src
  intro i
  obtain ⟨x,hx,hs,he⟩ := hl i
  refine ⟨x,hx,hs,fun j hj => ?_⟩
  have ha := (hf j).small.agree x 0 fun k hk => hs k (by have := G.pos j; omega)
  rw [a.zero,a.grad_zero hf,Pi.zero_apply,sub_self] at ha
  exact (sub_eq_zero.mp ha).trans (he j hj)

                                                                         
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.filtered_dichotomy (hf : a.Filtered) :
    (∃ r : ℕ, ∃ χ, G.WTest r χ ∧ E396RPoly A.w (r-1) (fun x => χ (a.F x))) ∨
    ∃ R, E396WMap true G.w A.w R ∧ RightInverse R a.F := by
  obtain ⟨F,hF⟩ := E396WMap.graded hf
  by_cases h : Surjective (a.grad hF).F
  · exact .inr (a.grad_lift hF h)
  exact .inl (a.grad_obstruction hF h)

end
end

                 
section
open Finset Filter Polynomial

noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α} {N : α → ℕ}
    {a : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_interpolation_bound (d : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ[X], P.natDegree ≤ d →
      (∀ j : ℕ, j ≤ d → |P.eval (j:ℝ)| ≤ B) → ∀ j, |P.coeff j| ≤ C := by
  let S := range (d+1)
  let c (j : ℕ) := ∑ i ∈ S, B * |(Lagrange.basis S (fun k : ℕ => (k:ℝ)) i).coeff j|
  have hc : ∀ j, 0 ≤ c j := fun j => sum_nonneg fun i _ => mul_nonneg hB (abs_nonneg _)
  let C := ∑ j ∈ S, c j
  have hc' : 0 ≤ C := sum_nonneg fun j _ => hc j
  refine ⟨C,hc',?_⟩
  intro P hP he j
  by_cases hj : j ≤ d
  · have hh : Set.InjOn (fun i : ℕ => (i:ℝ)) ↑S := Nat.cast_injective.injOn
    have hd : P.degree < S.card := by
      rw [show S.card = d+1 from card_range _]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_iff.mpr hP)
    refine le_trans (b:=c j) ?_ (single_le_sum (f:=c) (fun k _ => hc k)
      (show j ∈ S from mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
    rw [Lagrange.eq_interpolate hh hd,Lagrange.interpolate_apply,finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [coeff_C_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (he i (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge hj)),abs_zero]
  exact hc'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_scaled_degree {P : ℝ[X]} (hP : P.natDegree ≤ d) (r : ℝ) :
    (P.comp (C r * X)).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt (hP.trans_lt hn),zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Slow.coeff {f : α → ℝ → ℝ} (h : E396Slow U N f)
    (hp : ∀ x, ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = f x t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in (U : Filter α),
      ∀ P : ℝ[X], (∀ t, P.eval t = f x t) → ∀ j, |P.coeff j| * (N x : ℝ)^j ≤ B := by
  obtain ⟨B,hB,he⟩ := h d (by positivity)
  obtain ⟨K,hK,hs⟩ := e396_interpolation_bound d hB
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with x hx P hP j
  obtain ⟨Q,hQ,hq⟩ := hp x
  have hD : P.natDegree ≤ d := (Polynomial.funext (p:=P) (q:=Q)
    (fun t => (hP t).trans (hq t).symm)) ▸ hQ
  have hl := hs (P.comp (C (N x:ℝ) * X)) (e396_poly_scaled_degree hD _) (by
    intro k hk
    rw [eval_comp,eval_mul,eval_C,eval_X,hP]
    apply hx
    rw [abs_mul,Nat.abs_cast,Nat.abs_cast,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)) j
  simpa only [comp_C_mul_X_coeff,abs_mul,abs_pow,Nat.abs_cast] using hl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.coeff (h : G.Smooth U N a) (i : ι) :
    ∃ B : ℝ, ∀ᶠ x in (U : Filter α),
      ∀ P : ℝ[X], (∀ t, P.eval t = a x t i) → ∀ j, |P.coeff j| * (N x : ℝ)^j ≤ B := by
  obtain ⟨B,_,hb⟩ := (h.2 i).coeff (d:=G.w i) (fun x => (h.1 x).apply_poly (.var i))
  exact ⟨B,hb⟩
end
end

                 
section
open Finset Filter Polynomial Topology

noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α} {N : α → ℕ}
    {a : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Slow.limit {f : α → ℝ → ℝ} (h : E396Slow U N f)
    (hp : ∀ x, ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = f x t) :
    ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ x in (U : Filter α),
      ∀ t : ℝ, |t| ≤ R → |f x ((N x:ℝ)*t) - Q.eval t| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := h.coeff hp
  choose P hP he using hp
  let c (j : ℕ) (x : α) := (P x).coeff j * (N x:ℝ)^j
  have hc (j : ℕ) : ∃ q, Tendsto (c j) (U : Filter α) (𝓝 q) := by
    have hu : ∀ᶠ x in (U : Filter α), c j x ∈ Set.Icc (-B) B := by
      filter_upwards [hb] with x hx
      exact abs_le.mp (by simpa only [c,abs_mul,abs_pow,Nat.abs_cast] using hx (P x) (he x) j)
    obtain ⟨q,_,hq⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (U.map (c j))
      (le_principal_iff.mpr hu)
    exact ⟨q,hq⟩
  choose q hq using hc
  let Q : ℝ[X] := ∑ j ∈ range (d+1), C (q j) * X^j
  have hdeg : Q.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    exact natDegree_mul_le.trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))
  refine ⟨Q,hdeg,?_⟩
  intro R ε hε
  have ht (j : ℕ) : Tendsto (fun x => |c j x - q j| * |R|^j) (U : Filter α) (𝓝 0) := by
    simpa using ((hq j).sub_const (q j)).abs.mul_const (|R|^j)
  have hu : Tendsto (fun x => ∑ j ∈ range (d+1), |c j x - q j| * |R|^j)
      (U : Filter α) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (a:=fun _ => (0:ℝ)) (range (d+1))
      (fun j _ => ht j)
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with x hx t ht'
  have evalP : f x ((N x:ℝ)*t) = ∑ j ∈ range (d+1), c j x * t^j := by
    rw [← he,eval_eq_sum_range' (Nat.lt_succ_iff.mpr (hP x))]
    simp only [c,mul_pow,mul_assoc]
  have evalQ : Q.eval t = ∑ j ∈ range (d+1), q j * t^j := by
    simp only [Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [evalP,evalQ,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum ?_) (le_of_lt hx))
  intro j _
  rw [← sub_mul,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (ht'.trans (le_abs_self R)) j) (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.limit [Finite ι] (h : G.Smooth U N a) :
    ∃ f : ℝ → ι → ℝ, G.Seq f ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ x in (U : Filter α),
      ∀ t : ℝ, |t| ≤ R → ∀ i, |a x ((N x:ℝ)*t) i - f t i| ≤ ε := by
  choose Q hQ he using fun i =>
    (h.2 i).limit (d:=G.w i) (fun x => (h.1 x).apply_poly (.var i))
  refine ⟨fun t i => (Q i).eval t,fun i => ⟨Q i,hQ i,fun _ => rfl⟩,?_⟩
  intro R ε hε
  filter_upwards [Filter.eventually_all.mpr (fun i => he i R ε hε)] with x hx t ht i
  exact hx i t ht
end
end

                    
section
open Polynomial Finset

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396Monom_normalize_scalar {P : Polynomial ℝ} {d : ℕ} (hP : P.natDegree ≤ d) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧
      (∀ n : ℤ, ∃ a : ℤ, (a:ℝ) = Q.eval (n:ℝ)) ∧ (∀ j, |(P+Q).coeff j| ≤ 1) := by
  let c (j : ℕ) : ℤ := -⌊P.coeff j⌋
  let Q : Polynomial ℝ := ∑ j ∈ range (d+1), C (c j:ℝ) * X^j
  have hQ : Q.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  refine ⟨Q,hQ,?_,?_⟩
  · intro n
    exact ⟨∑ j ∈ range (d+1), c j * n^j,by simp [Q,eval_finsetSum]⟩
  intro j
  rw [coeff_add]
  by_cases hj : j ≤ d
  · have he : Q.coeff j = (c j:ℝ) := by
      simp only [Q,finsetSum_coeff,coeff_C_mul_X_pow]
      rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj)),ite_eq_left rfl]
      exact fun _ _ h => ite_eq_right (Ne.symm h)
    rw [he,show (c j:ℝ) = -(⌊P.coeff j⌋:ℝ) by simp [c],← sub_eq_add_neg]
    exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le
  rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge hj)),
    coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (lt_of_not_ge hj))]
  simp

variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ}

                                                                       
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.normalize_weight (hg : G.Seq g) (d : ℕ) :
    ∃ h : ℝ → ι → ℝ, G.Seq h ∧ (∀ n : ℤ, e396_intPoint (h n)) ∧
      ∀ i, G.w i ≤ d → ∃ P : Polynomial ℝ, P.natDegree ≤ G.w i ∧
        (∀ t, P.eval t = G.mul (g t) (h t) i) ∧ (∀ j, |P.coeff j| ≤ 1) := by
  induction d with
  | zero =>
    exact ⟨fun _ => 0,G.seq_const 0,fun _ => e396_intPoint_zero,
      fun i hi => ((G.pos i).not_ge hi).elim⟩
  | succ d ih =>
    obtain ⟨h,hh,hi,hb⟩ := ih
    choose P hP he using hg.group_mul hh
    choose Q hQ hZ hB using fun i => e396Monom_normalize_scalar (hP i)
    let a (t : ℝ) (i : ι) := if G.w i = d+1 then (Q i).eval t else 0
    have ha : G.Seq a := by
      intro i
      by_cases hw : G.w i = d+1
      · exact ⟨Q i,hQ i,fun t => ite_eq_left hw⟩
      exact ⟨0,by simp,fun t => by simp [a,hw]⟩
    have hz (n : ℤ) : e396_intPoint (a n) := by
      intro i
      by_cases hw : G.w i = d+1
      · simpa only [a,ite_eq_left hw] using hZ i n
      exact ⟨0,by simp [a,hw]⟩
    refine ⟨fun t => G.mul (h t) (a t),hh.group_mul ha,fun n => G.int_mul (hi n) (hz n),?_⟩
    intro i hw
    have hmul (t : ℝ) : G.mul (g t) (G.mul (h t) (a t)) i = G.mul (g t) (h t) i + a t i := by
      rw [← G.assoc]
      exact G.triangular _ _ i fun j hj => ite_eq_right (by omega)
    rcases hw.eq_or_lt with hw|hw
    · refine ⟨P i + Q i,(natDegree_add_le _ _).trans (max_le (hP i) (hQ i)),?_,hB i⟩
      intro t
      rw [hmul,eval_add,← he i t]
      simp only [a,ite_eq_left hw]
    obtain ⟨R,hR,hr,hbr⟩ := hb i (Nat.le_of_lt_succ hw)
    refine ⟨R,hR,?_,hbr⟩
    intro t
    rw [hmul,hr]
    simp only [a,ite_eq_right hw.ne,add_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.normalize [Fintype ι] (hg : G.Seq g) :
    ∃ h : ℝ → ι → ℝ, G.Seq h ∧ (∀ n : ℤ, e396_intPoint (h n)) ∧
      ∀ i, ∃ P : Polynomial ℝ, P.natDegree ≤ G.w i ∧
        (∀ t, P.eval t = G.mul (g t) (h t) i) ∧ (∀ j, |P.coeff j| ≤ 1) := by
  obtain ⟨h,hh,hi,hb⟩ := hg.normalize_weight (univ.sup G.w)
  exact ⟨h,hh,hi,fun i => hb i (le_sup (mem_univ i))⟩
end

                 
section
open Filter Polynomial

variable {α : Type*} {ι : Type} [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ} {g h : α → ℝ → ι → ℝ}

                                                                    
                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.coeff_mul {r : ℕ} {χ : (ι → ℝ) → ℝ} (hχ : G.WTest r χ)
    {g h : ℝ → ι → ℝ} (hg : G.Seq g) (hh : G.Seq h)
    {P Q R : Polynomial ℝ} (hp : ∀ t, P.eval t = χ (g t)) (hq : ∀ t, Q.eval t = χ (h t))
    (hr : ∀ t, R.eval t = χ (G.mul (g t) (h t))) :
    R.coeff r = P.coeff r + Q.coeff r := by
  obtain ⟨A,hA,ha⟩ := hχ.defect_seq hg hh
  have he : R = P + Q + A := by
    apply Polynomial.funext
    intro t
    rw [hr,eval_add,eval_add,hp,hq,ha]
    ring
  have := hχ.pos
  rw [he,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (show A.natDegree < r by omega),add_zero]

                                                                    
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.add_clear (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X))
    (ht : ∀ X, G.Seq (h X)) (hd : ∀ r χ, G.WTest r χ → ∃ D : ℕ, 0 < D ∧
      ∀ᶠ X in (U : Filter α), ∀ n : ℕ, e396_clear D (χ (h X n))) :
    G.Strong U N (fun X t => G.mul (g X t) (h X t)) := by
  intro r χ hχ m hm C hC
  obtain ⟨D,hD,h⟩ := hd r χ hχ
  let L := D * r.factorial
  have hL : 0 < L := Nat.mul_pos hD (Nat.factorial_pos r)
  filter_upwards [h,hg r χ hχ (L*m) (Nat.mul_pos hL hm) (L*C) (by positivity)]
    with Y hy hy' R hr a
  obtain ⟨P,_,hp⟩ := (hs Y).apply_poly hχ.poly.real
  obtain ⟨Q,hQ,hq⟩ := (ht Y).apply_poly hχ.poly.real
  have he := hχ.coeff_mul (hs Y) (ht Y) hp hq hr
  have hclear : e396_clear L (Q.coeff r) := by
    have hu (n : ℕ) : e396_clear D (Q.eval ((n:ℝ)+(1:ℕ)) - Q.eval (n:ℝ)) := by
      rw [hq,hq]
      simpa only [Nat.cast_add] using (hy (n+1)).sub (hy n)
    simpa only [mul_one] using e396_clear.period_coeff hχ.pos hQ hu
  obtain ⟨b,hb⟩ := hclear
  have hz : ((L*m:ℕ):ℝ)*P.coeff r - ((L*a-m*b:ℤ):ℝ) =
      (L:ℝ)*((m:ℝ)*R.coeff r - (a:ℝ)) := by
    push_cast
    rw [he,hb]
    ring
  have hu := hy' P hp (L*a-m*b)
  rw [hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg L),mul_assoc] at hu
  exact lt_of_mul_lt_mul_left hu (Nat.cast_nonneg L)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.int_translate (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X))
    (ht : ∀ X, G.Seq (h X)) (hi : ∀ X, ∀ n : ℤ, e396_intPoint (h X n)) :
    G.Strong U N (fun X t => G.mul (g X t) (h X t)) := by
  refine hg.add_clear hs ht fun r χ hχ => ?_
  obtain ⟨K,hK,hc⟩ := hχ.poly.den
  refine ⟨K,hK,Eventually.of_forall fun X n => ?_⟩
  have hx : e396_wden G.w 1 (h X n) := fun i => by
    simpa [e396_clear] using hi X n i
  simpa only [one_pow,mul_one] using hc 1 (h X n) hx
end

                  
section
open Filter Polynomial

variable {α : Type*} {ι : Type} [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ} {a b g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.left_smooth (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X))
    (ha : G.Smooth U N a) : G.Strong U N (fun X t => G.mul (a X t) (g X t)) := by
  intro r χ hχ m hm C hC
  obtain ⟨B,hB,hb⟩ := (hχ.poly.slow ha.2).coeff
    (fun X => (ha.1 X).apply_poly hχ.poly.real)
  filter_upwards [hb,hg r χ hχ m hm (C + m*B) (by positivity)] with X hx hy R hr z
  obtain ⟨P,_,hp⟩ := (ha.1 X).apply_poly hχ.poly.real
  obtain ⟨Q,_,hq⟩ := (hs X).apply_poly hχ.poly.real
  have he := hχ.coeff_mul (ha.1 X) (hs X) hp hq hr
  have ht : |(m:ℝ)*Q.coeff r - z| ≤ |(m:ℝ)*R.coeff r - z| + m*|P.coeff r| := by
    have hu := abs_sub ((m:ℝ)*R.coeff r - (z:ℝ)) ((m:ℝ)*P.coeff r)
    rw [show (m:ℝ)*R.coeff r - (z:ℝ) - (m:ℝ)*P.coeff r = (m:ℝ)*Q.coeff r - z by rw [he]; ring,
      abs_mul,Nat.abs_cast] at hu
    exact hu
  have hu := (hy Q hq z).trans_le (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [add_mul,mul_assoc (m:ℝ)] at hu
  exact lt_of_add_lt_add_right (hu.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left (hx P hp r) (Nat.cast_nonneg _)) _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.right_rational (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X))
    (hb : G.Rational U b) : G.Strong U N (fun X t => G.mul (g X t) (b X t)) := by
  refine hg.add_clear hs hb.1 fun r χ hχ => ?_
  obtain ⟨D,hD,hd⟩ := hχ.poly.gridRat hb.2
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with X hx n
  simpa only [Int.cast_natCast] using hx (n:ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.adjust (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X))
    (ha : G.Smooth U N a) (hb : G.Rational U b) :
    G.Strong U N (fun X t => G.mul (G.mul (a X t) (g X t)) (b X t)) :=
  (hg.left_smooth hs ha).right_rational (fun X => (ha.1 X).group_mul (hs X)) hb
end

                
section
open Function Filter Polynomial
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {T : H.Morphism G}

                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.section_of_comp (hs : G.Strong U N g) (hh : ∀ X, H.Seq (h X))
    (hT : T.Filtered) (he : ∀ᶠ X in (U : Filter α), ∀ t, g X t = T.F (h X t)) :
    ∃ R, E396WMap true G.w H.w R ∧ RightInverse R T.F := by
  apply (T.filtered_dichotomy hT).resolve_left
  rintro ⟨r,χ,hχ,hp⟩
  obtain ⟨X,hX,heX⟩ := ((hs r χ hχ 1 (by decide) 0 le_rfl).and he).exists
  obtain ⟨P,hP,hval⟩ := (hh X).apply_poly hp.real
  have hc : P.coeff r = 0 := coeff_eq_zero_of_natDegree_lt
    (hP.trans_lt (Nat.sub_lt hχ.pos Nat.zero_lt_one))
  have hz := hX P (fun t => by rw [heX t,hval]) 0
  simp [hc] at hz

variable {a b : α → ℝ → ι → ℝ}

                                                                           
                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.section_of_factor (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X))
    (hh : ∀ X, H.Seq (h X)) (hT : T.Filtered) (ha : G.Smooth U N a) (hb : G.Rational U b)
    (he : ∀ᶠ X in (U : Filter α), ∀ t,
      g X t = G.mul (G.mul (a X t) (T.F (h X t))) (b X t)) :
    ∃ R, E396WMap true G.w H.w R ∧ RightInverse R T.F := by
  apply (hs.adjust hg ha.inv hb.inv).section_of_comp hh hT
  filter_upwards [he] with X hX t
  rw [hX,G.assoc (a X t),G.inv_mul_cancel,G.mul_inv_right]

end
end

             
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ} {A : E396Nil μ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {a : α → ℝ → μ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.Submersion (T : H.Morphism G) : Prop :=
  T.Filtered ∧ ∃ R, E396WMap true G.w H.w R ∧ RightInverse R T.F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.Track (T : H.Morphism G) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :=
  ∃ l r, G.Smooth U N l ∧ G.Rational U r ∧
    ∀ᶠ X in (U : Filter α), ∀ t, g X t = G.mul (G.mul (l X t) (T.F (h X t))) (r X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Image (G : E396Nil ι) (H : E396Nil κ) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :=
  ∃ T : H.Morphism G, T.Submersion ∧ T.Track U N g h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Match (G : E396Nil ι) (H : E396Nil κ) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :=
  ∃ T : H.Morphism G, T.Submersion ∧ Injective T.F ∧ T.Track U N g h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Close (U : Ultrafilter α) (N : α → ℕ) (f k : α → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n - k X n| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.refl {f : α → ℕ → ℝ} : E396Close U N f f :=
  fun _ h => Eventually.of_forall fun _ _ _ => by simpa using h.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.symm {f k : α → ℕ → ℝ} (h : E396Close U N f k) : E396Close U N k f :=
  fun ε hε => (h ε hε).mono fun _ e n hn => by rw [abs_sub_comm]; exact e n hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.trans {f k l : α → ℕ → ℝ} (h : E396Close U N f k) (h' : E396Close U N k l) :
    E396Close U N f l := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with X he he' n hn
  exact (abs_sub_le _ (k X n) _).trans ((add_le_add (he n hn) (he' n hn)).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Plot (G : E396Nil ι) where
  D : ℕ
  pos : 0 < D
  obs : C(E396Unit × ZMod D × G.Space,ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.eval (p : G.Plot) (N : ℕ) (g : ℝ → ι → ℝ) (n : ℕ) : ℝ :=
  p.obs (e396_unitPoint n N,n,G.proj (g n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.View (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ) (g : α → ℝ → ι → ℝ)
    (f : α → ℕ → ℝ) :=
  ∃ p : G.Plot, E396Close U N f (fun X => p.eval (N X) (g X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.unscale [Fintype ι] (G : E396Nil ι) (d : ℕ)
    (g : α → ℝ → ι → ℝ) (X : α) (t : ℝ) := (G.rescaleCover d).F.symm (g X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Sees [Fintype ι] (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (f : α → ℕ → ℝ) :=
  ∃ d : ℕ, 0 < d ∧ (G.rescale d).View U N (G.unscale d g) f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Inner (U : Ultrafilter α) (N : α → ℕ) (f k : α → ℕ → ℝ) : ℝ :=
  limUnder (U : Filter α) (fun X => 𝔼 n ∈ range (N X), f X n * k X n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Bound (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n| ≤ B
end
end

               
section
open Function Filter Finset
noncomputable section

variable {α : Type*} {ι κ μ : Type}
    {G : E396Nil ι} {H : E396Nil κ} {K : E396Nil μ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {k : α → ℝ → μ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.coordL (G : E396Nil ι) (H : E396Nil κ) : (G.prod H).Morphism G :=
  ⟨fun x => x ∘ Sum.inl,fun _ _ => rfl,fun i => ⟨_,E396WMap.fst i⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.coordR (G : E396Nil ι) (H : E396Nil κ) : (G.prod H).Morphism H :=
  ⟨fun x => x ∘ Sum.inr,fun _ _ => rfl,fun i => ⟨_,E396WMap.snd i⟩⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.align_map [Fintype μ] (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X))
    (hk : ∀ X, K.Seq (k X)) {p : H.Morphism G} (hp : p.Filtered)
    {T : K.Morphism H} (hT : T.Filtered) {a b : α → ℝ → κ → ℝ}
    (ha : H.Smooth U N a) (hb : H.Rational U b)
    (hf : ∀ᶠ X in (U : Filter α), ∀ t, g X t =
      p.F (H.mul (H.mul (a X t) (T.F (k X t))) (b X t))) :
    (T.chain hp hT).Submersion ∧ (T.chain hp hT).Track U N g k := by
  let S := T.chain hp hT
  have hs' : S.Filtered := fun i => (hp i).comp hT
  have hf' : ∀ᶠ X in (U : Filter α), ∀ t,
      g X t = G.mul (G.mul (p.F (a X t)) (S.F (k X t))) (p.F (b X t)) := by
    filter_upwards [hf] with X hx t
    rw [hx,p.mul,p.mul]
    rfl
  exact ⟨⟨hs',hs.section_of_factor hg hk hs' (ha.map hp) (hb.map hp) hf'⟩,
    _,_,ha.map hp,hb.map hp,hf'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.joint (hs : G.Strong U N g) (ht : H.Strong U N h)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X)) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (K : E396Nil μ)
      (k : α → ℝ → μ → ℝ) (L : K.Morphism G) (R : K.Morphism H),
      K.Strong U N k ∧ (∀ X, K.Seq (k X)) ∧ L.Submersion ∧ R.Submersion ∧
      Injective (fun x => (L.F x,R.F x)) ∧ L.Track U N g k ∧ R.Track U N h k := by
  let d := ∑ i, (G.prod H).w i
  have hw' : ∀ i, (G.prod H).w i ≤ d :=
    fun i => single_le_sum (f:=(G.prod H).w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨μ,hμ,dμ,K,k,_,hsk,hk,hf⟩ :=
    E396Nil.prepare_strong (U:=U) (N:=N) hw' (fun X => (hg X).prod (hh X))
  obtain ⟨T,a,b,hT,_,hJ,ha,hb,hf⟩ := hf
  have hL := hs.align_map hg hk (p:=G.coordL H) E396WMap.fst hT ha hb
    (hf.mono fun _ hx t => congrArg (G.coordL H).F (hx t))
  have hR := ht.align_map hh hk (p:=G.coordR H) E396WMap.snd hT ha hb
    (hf.mono fun _ hx t => congrArg (G.coordR H).F (hx t))
  refine ⟨μ,hμ,dμ,K,k,_,_,hsk,hk,hL.1,hR.1,?_,hL.2,hR.2⟩
  intro x y he
  apply hJ
  funext j
  cases j with
  | inl i => exact congrFun (congrArg Prod.fst he) i
  | inr i => exact congrFun (congrArg Prod.snd he) i

end
end

                     
section
noncomputable section

open Finset Function

variable {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ} {A : E396Nil μ}
    {T : H.Morphism G} {S : A.Morphism H}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.surjective (h : T.Submersion) : Surjective T.F := by
  obtain ⟨R,_,hR⟩ := h.2
  exact hR.surjective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.section_zero (h : T.Submersion) :
    ∃ R, E396WMap true G.w H.w R ∧ R 0 = 0 ∧ RightInverse R T.F := by
  obtain ⟨R,hp,hR⟩ := h.2
  have hc : E396WMap true G.w H.w (fun _ => R 0) :=
    .const _ (fun _ => hp.any.ratPoint e396_intPoint_zero.toRat)
  refine ⟨_,H.mprod (H.inv_poly.comp hc) hp,H.inv_mul _,?_⟩
  intro y
  dsimp only
  rw [T.mul,T.inv,hR _,hR _,show G.inv 0 = 0 by simpa [G.mul_zero] using G.inv_mul 0,
    G.zero_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.card_le [Fintype ι] [Fintype κ] (h : T.Submersion) :
    Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨R,hp,h0,hR⟩ := h.section_zero
  obtain ⟨L,hL⟩ := T.any.linearization
  obtain ⟨M,hM⟩ := hp.any.linearization
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (hL.leftInverse hM h0 hR).injective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.injective_of_card [Fintype ι] [Fintype κ]
    (h : T.Submersion) (hc : Fintype.card ι = Fintype.card κ) : Injective T.F := by
  classical
  obtain ⟨R,hp,h0,hR⟩ := h.section_zero
  obtain ⟨L,hL⟩ := T.any.linearization
  obtain ⟨M,hM⟩ := hp.any.linearization
  have hi := hL.leftInverse hM h0 hR
  have hs : Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [Module.finrank_pi] using hc)).mp hi.injective
  have hm (x : κ → ℝ) : M (L x) = x := by
    obtain ⟨y,rfl⟩ := hs x
    rw [hi y]
  have hk (x : κ → ℝ) (hx : T.F x = 0) : x = 0 := by
    by_contra hn
    let B := univ.filter (fun j => x j ≠ 0)
    have hB : B.Nonempty := by
      by_contra he
      exact hn (funext fun j => by
        by_contra hj
        exact he ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
    obtain ⟨i,hi,hle⟩ := B.exists_min_image H.w hB
    have hz : ∀ j, H.w j < H.w i → x j = 0 := by
      intro j hj
      by_contra h'
      exact hj.not_ge (hle _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
    have hu : ∀ j, G.w j < H.w i + 1 → L x j = 0 := by
      intro j hj
      rw [hL.high_eq h.1 T.zero hz j (Nat.le_of_lt_succ hj),hx,Pi.zero_apply]
    have he := hM.high_zero hp h0 hu i (Nat.lt_succ_self _)
    rw [hm] at he
    exact (mem_filter.mp hi).2 he
  intro x y he
  have hh := hk (H.mul (H.inv x) y) (by rw [T.mul,T.inv,he,G.inv_mul])
  exact (H.mul_zero x).symm.trans ((congrArg (H.mul x) hh.symm).trans (H.mul_inv_cancel _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.inverse (h : T.Submersion) (hi : Injective T.F) :
    ∃ R : G.Morphism H, R.Submersion ∧ RightInverse R.F T.F ∧ LeftInverse R.F T.F := by
  obtain ⟨R,hp,hR⟩ := h.2
  have hh (x y) : R (G.mul x y) = H.mul (R x) (R y) := by
    apply hi
    rw [hR _,T.mul,hR _,hR _]
  have hl : LeftInverse R T.F := fun x => hi (hR _)
  exact ⟨⟨R,hh,hp.any⟩,⟨hp,T.F,h.1,hl⟩,hR,hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.ident (G : E396Nil ι) :
    (Morphism.ident G).Submersion :=
  ⟨Morphism.filtered_ident G,id,.id,fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.chain (hT : T.Submersion) (hS : S.Submersion) :
    (S.chain hT.1 hS.1).Submersion := by
  obtain ⟨R,hp,hR⟩ := hT.2
  obtain ⟨Q,hq,hQ⟩ := hS.2
  refine ⟨fun i => (hT.1 i).comp hS.1,_,hq.comp hp,?_⟩
  intro y
  dsimp only [Morphism.chain]
  rw [hQ _,hR _]
end
end

                
section
noncomputable section

open Filter Function

variable {α : Type*} {ι κ μ : Type} {G : E396Nil ι} {H : E396Nil κ} {A : E396Nil μ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {a : α → ℝ → μ → ℝ} {T : H.Morphism G} {S : A.Morphism H}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.of_eq
    (he : ∀ᶠ X in (U : Filter α), ∀ t, g X t = T.F (h X t)) : T.Track U N g h :=
  ⟨_,_,Smooth.zero,Rational.zero,he.mono fun X hx t => by rw [G.zero_mul,G.mul_zero,hx]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.chain (he : T.Track U N g h) (he' : S.Track U N h a)
    (ht : T.Filtered) (hs : S.Filtered) : (S.chain ht hs).Track U N g a := by
  obtain ⟨l,r,hl,hr,hg⟩ := he
  obtain ⟨u,v,hu,hv,hh⟩ := he'
  refine ⟨_,_,hl.mul (hu.map ht),(hv.map ht).mul hr,?_⟩
  filter_upwards [hg,hh] with X hx hy t
  rw [hx,hy,T.mul,T.mul]
  simp only [G.assoc,Morphism.chain]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.reverse (he : T.Track U N g h) {R : G.Morphism H}
    (hr : R.Filtered) (hl : LeftInverse R.F T.F) : R.Track U N h g := by
  obtain ⟨u,v,hu,hv,hg⟩ := he
  refine ⟨_,_,hu.inv.map hr,hv.inv.map hr,?_⟩
  filter_upwards [hg] with X hx t
  rw [hx,← R.mul,← R.mul,G.assoc (u X t),G.inv_mul_cancel,G.mul_inv_right,hl _]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.refl : G.Match G U N g g :=
  ⟨Morphism.ident G,Morphism.Submersion.ident G,injective_id,
    Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.image (he : G.Match H U N g h) : G.Image H U N g h := by
  obtain ⟨T,ht,_,he⟩ := he
  exact ⟨T,ht,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.symm (he : G.Match H U N g h) : H.Match G U N h g := by
  obtain ⟨T,ht,hi,hg⟩ := he
  obtain ⟨R,hr,hr',hl⟩ := ht.inverse hi
  exact ⟨R,hr,hr'.injective,hg.reverse hr.1 hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.trans (he : G.Match H U N g h) (he' : H.Match A U N h a) :
    G.Match A U N g a := by
  obtain ⟨T,ht,hi,hg⟩ := he
  obtain ⟨S,hs,hj,hh⟩ := he'
  exact ⟨_,ht.chain hs,hi.comp hj,hg.chain hh ht.1 hs.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.refl : G.Image G U N g g := Match.refl.image

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.trans (he : G.Image H U N g h) (he' : H.Image A U N h a) :
    G.Image A U N g a := by
  obtain ⟨T,ht,hg⟩ := he
  obtain ⟨S,hs,hh⟩ := he'
  exact ⟨_,ht.chain hs,hg.chain hh ht.1 hs.1⟩

variable [Fintype ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.card_le (he : G.Image H U N g h) : Fintype.card ι ≤ Fintype.card κ := by
  obtain ⟨T,ht,_⟩ := he
  exact ht.card_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.match_of_card (he : G.Image H U N g h)
    (hc : Fintype.card ι = Fintype.card κ) : G.Match H U N g h := by
  obtain ⟨T,ht,hg⟩ := he
  exact ⟨T,ht,ht.injective_of_card hc,hg⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.card_eq (he : G.Match H U N g h) : Fintype.card ι = Fintype.card κ :=
  le_antisymm he.image.card_le he.symm.image.card_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.match_of_mutual (he : G.Image H U N g h) (he' : H.Image G U N h g) :
    G.Match H U N g h := he.match_of_card (le_antisymm he.card_le he'.card_le)

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_rescale (G : E396Nil ι) (d : ℕ) :
    G.Match (G.rescale d) U N g (G.unscale d g) := by
  let R := G.rescaleCover d
  let T : (G.rescale d).Morphism G := ⟨R.F,R.mul,R.poly.any⟩
  have hp : E396WMap true G.w (G.rescale d).w R.F.symm := by
    rw [G.rescale_weight]
    exact R.inv_poly
  refine ⟨T,⟨R.poly,R.F.symm,hp,R.F.apply_symm_apply⟩,R.F.injective,
    Morphism.Track.of_eq (Eventually.of_forall ?_)⟩
  intro X t
  exact (R.F.apply_symm_apply _).symm

omit [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_unscale (G : E396Nil ι) (d : ℕ) :
    (G.rescale d).Match G U N (G.unscale d g) g := (G.match_rescale d).symm
end
end

                 
section
open Function
noncomputable section

variable {ι κ : Type} {H : E396Nil ι} {G : E396Nil κ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.trivial (H : E396Nil ι) : H.Morphism H :=
  ⟨fun _ => 0,fun _ _ => (H.zero_mul _).symm,fun _ => ⟨0,.zero⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.filtered_trivial (H : E396Nil ι) :
    (Morphism.trivial H).Filtered := .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.continuous (h : E396Nil.KerLine T j γ) : Continuous γ :=
  (show Continuous (fun x : Unit → ℝ => γ (x ())) from
    continuous_pi fun i => (h.poly i).continuous).comp
      (show Continuous (fun t : ℝ => fun _ : Unit => t) from continuous_pi fun _ => continuous_id)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.period [Fintype ι] (h : E396Nil.KerLine T j γ) :
    ∃ d : ℕ, 0 < d ∧ e396_intPoint (γ d) := by
  obtain ⟨d,hd,h'⟩ := h.poly.scale_int h.zero
  have he := h' d 1 (by simp) (fun _ => 1) (fun _ => ⟨1,by simp⟩)
  exact ⟨d,hd,by simpa using he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.act_period (h : E396Nil.KerLine T j γ) {d : ℝ}
    (hi : e396_intPoint (γ d)) (x : H.Space) : H.act (γ d) x = x := by
  obtain ⟨y,rfl⟩ := H.proj_surjective x
  rw [H.act_proj,h.central,H.proj_mul_int _ hi]
end
end

                
section
open Filter Finset Function

section

variable {ι κ μ : Type} {A : E396Nil ι} {H : E396Nil κ} {G : E396Nil μ}
    (f : A.Morphism H) (g : A.Morphism G)

                                                                           
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.line_image [Fintype κ] (hf : Surjective f.F)
    {i : ι} {x : ι → ℝ} (hx : e396_ratPoint x)
    (hline : E396Nil.KerLine g i (A.epow x)) (hne : f.F x ≠ 0) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial H) j γ ∧
      ∀ t, ∃ y, f.F y = γ t ∧ g.F y = 0 := by
  classical
  let z := f.F x
  have hz : e396_ratPoint z := f.ratPoint hx
  let B := univ.filter fun k => z k ≠ 0
  have hB : B.Nonempty := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨j,hj,hmin⟩ := B.exists_min_image H.w hB
  have hn : z j ≠ 0 := (mem_filter.mp hj).2
  have hl (k : κ) (hk : H.w k < H.w j) : z k = 0 :=
    by_contradiction fun hh => hk.not_ge (hmin k (mem_filter.mpr ⟨mem_univ _,hh⟩))
  let γ (t : ℝ) := H.epow z (t * (z j)⁻¹)
  have he (t : ℝ) : f.F (A.epow x (t * (z j)⁻¹)) = γ t := f.epow _ _
  refine ⟨j,γ,⟨?_,?_,?_,?_,?_,?_,fun _ => rfl⟩,fun t =>
    ⟨_,he t,hline.ker _⟩⟩
  · have hc : E396RPoly (fun _ : Unit => H.w j) 0 (fun _ => (z j)⁻¹) := by
      obtain ⟨q,hq⟩ := hz j
      exact .const _ (fun _ => ⟨q⁻¹,by rw [Rat.cast_inv,hq]⟩)
    exact H.epow_poly (fun _ => hz) hl
      ((E396WPoly.var (w:=fun _ : Unit => H.w j) ()).mul hc)
  · intro t s
    unfold γ
    rw [add_mul,H.epow_add]
  · unfold γ
    rw [show 0 * (z j)⁻¹ = 0 by ring,H.epow_zero]
  · intro t
    unfold γ
    rw [H.epow_low_real hl _ _ le_rfl,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  · intro k hk t
    unfold γ
    rw [H.epow_low_real hl _ _ hk.le,hl k hk]
    ring
  · intro t y
    obtain ⟨u,rfl⟩ := hf y
    rw [← he,← f.mul,← f.mul,hline.central]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.project_line [Fintype ι] [Fintype κ] (hf : Surjective f.F)
    {S : (μ → ℝ) → ι → ℝ} (hS : E396UMap true G.w S) (hr : RightInverse S g.F)
    (hj : ∀ x, f.F x = 0 → g.F x = 0 → x = 0) (hni : ¬ Injective g.F) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial H) j γ ∧
      ∀ t, ∃ y, f.F y = γ t ∧ g.F y = 0 := by
  obtain ⟨i,x,hx,hi,hk,_,hline⟩ := g.ker_epow S hS hr hni
  refine f.line_image g hf hx hline ?_
  intro h
  rw [hj x h hk,Pi.zero_apply] at hi
  exact zero_ne_one hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.project_line_of_injective [Fintype ι] [Fintype κ]
    {R : (κ → ℝ) → ι → ℝ} (hf : RightInverse R f.F)
    {S : (μ → ℝ) → ι → ℝ} (hS : E396WMap true G.w A.w S) (hr : RightInverse S g.F)
    (hj : Injective fun x => (f.F x, g.F x)) (hni : ¬ Injective g.F) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial H) j γ ∧
      ∀ t, ∃ y, f.F y = γ t ∧ g.F y = 0 :=
  f.project_line g hf.surjective hS.any hr
    (fun _ u v => hj (Prod.ext (u.trans f.zero.symm) (v.trans g.zero.symm))) hni

end
end

                 
section
open Function Filter
noncomputable section

variable {α : Type*} {ι κ μ : Type}
    {G : E396Nil ι} {H : E396Nil κ} {K : E396Nil μ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {k : α → ℝ → μ → ℝ}
    {L : K.Morphism G} {R : K.Morphism H}

                                                                      
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.image_of_joint (hl : L.Submersion) (hr : R.Submersion) (hi : Injective R.F)
    (ht : L.Track U N g k) (hu : R.Track U N h k) : G.Image H U N g h := by
  obtain ⟨S,hs,_,hS⟩ := hr.inverse hi
  exact ⟨_,hl.chain hs,ht.chain (hu.reverse hs.1 hS) hl.1 hs.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_of_joint [Fintype ι] [Fintype κ]
    (hl : L.Submersion) (hr : R.Submersion) (hi : Injective R.F)
    (ht : L.Track U N g k) (hu : R.Track U N h k) (hc : Fintype.card ι = Fintype.card κ) :
    G.Match H U N g h :=
  (image_of_joint hl hr hi ht hu).match_of_card hc

                                                                     
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.line_of_joint [Fintype ι] [Fintype μ]
    (hl : L.Submersion) (hr : R.Submersion) (hi : Injective fun x => (L.F x,R.F x))
    (ht : L.Track U N g k) (hu : R.Track U N h k) (hn : ¬ G.Image H U N g h) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ ∧
      ∀ t, ∃ y, L.F y = γ t ∧ R.F y = 0 := by
  have hn' : ¬ Injective R.F := fun h => hn (image_of_joint hl hr h ht hu)
  obtain ⟨_,_,hV⟩ := hl.2
  obtain ⟨_,hS,hS'⟩ := hr.2
  exact L.project_line_of_injective R hV hS hS' hi hn'

end
end

               
section
open Finset

variable {V A J N : Type} [Group N]
    {G : E396LiftGraph V (E396LiftLabel A J)} (H : E396LiftTransport G N)

                                                                 
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftTransport.Link (x y : V) (f : E396LiftAction N) : Prop :=
  (∃ a, G.ok x a ∧ y = G.step x a ∧ f = H.edge x a) ∨
    (∃ a, G.ok y a ∧ x = G.step y a ∧ f = (H.edge y a).back)

inductive E396LiftTransport.Chain : ℕ → V → V → E396LiftAction N → Prop
  | nil (x : V) : Chain 0 x x (E396LiftAction.empty N)
  | cons {t x y z f g} (h : H.Link x y f) (i : Chain t y z g) : Chain (t+1) x z (f.join g)

variable {H} {x y z : V} {s t : ℕ} {f g : E396LiftAction N}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.join_empty (f : E396LiftAction N) :
    f.join (E396LiftAction.empty N) = f := by
  cases f
  simp [empty,join]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.back_empty :
    (E396LiftAction.empty N).back = E396LiftAction.empty N := by
  simp [empty,back]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.back_join (f g : E396LiftAction N) :
    (f.join g).back = g.back.join f.back := by
  simp only [back,join,MulEquiv.symm_trans_apply,mul_inv_rev,map_mul,map_inv,
    MulEquiv.symm_apply_apply]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftAction.back_back (f : E396LiftAction N) : f.back.back = f := by
  simp only [back,MulEquiv.symm_symm,← map_inv,inv_inv,MulEquiv.apply_symm_apply]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Link.back (h : H.Link x y f) : H.Link y x f.back := by
  rcases h with ⟨a,ha,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩
  · exact Or.inr ⟨_,ha,rfl,rfl⟩
  exact Or.inl ⟨_,ha,rfl,E396LiftAction.back_back _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Link.chain (h : H.Link x y f) : H.Chain 1 x y f := by
  simpa only [E396LiftAction.join_empty] using E396LiftTransport.Chain.cons h (.nil _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Chain.join (h : H.Chain s x y f) (h' : H.Chain t y z g) :
    H.Chain (s+t) x z (f.join g) := by
  induction h with
  | nil => rwa [E396LiftAction.empty_join,zero_add]
  | cons ha hi ih =>
    rw [E396LiftAction.join_assoc,Nat.succ_add]
    exact .cons ha (ih h')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.Chain.back (h : H.Chain s x y f) : H.Chain s y x f.back := by
  induction h with
  | nil => rw [E396LiftAction.back_empty]; exact .nil _
  | cons ha hi ih =>
    rw [E396LiftAction.back_join]
    exact ih.join ha.back.chain

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.chain_path (H : E396LiftTransport G N) {U : Finset V}
    {w : E396LiftList A J} (hw : G.walk U x w) :
    H.Chain w.length x (G.finish x w) (H.path x w) := by
  induction w generalizing x with
  | nil => exact .nil _
  | cons a w ih => exact .cons (Or.inl ⟨a,hw.2.1,rfl,rfl⟩) (ih hw.2.2)

variable [Fintype V] {w v : E396LiftList A J} {d : e396_liftData V A J t}
    {Q : H.law.Chart}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.chain_cross (hd : H.law.triple Q w d) :
    H.Chain (t+(w.length+t)) (H.cross w d).1 (H.cross w d).2.1 (H.cross w d).2.2 := by
  have he := (H.chain_path hd.2.1.1).back.join
    ((H.chain_path hd.1.1).join (H.chain_path hd.2.2.1))
  rw [List.length_ofFn,List.length_ofFn] at he
  exact he

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftTransport.chain_loop (H : E396LiftTransport G N) {U : Finset V}
    (hw : G.walk U x w) (hv : G.walk U x v) (he : G.finish x w = G.finish x v) :
    H.Chain (w.length+v.length) x x (H.Loop x w v) := by
  have ht := H.chain_path hv
  rw [← he] at ht
  exact (H.chain_path hw).join ht.back
end

                  
section
open Finset Polynomial

variable {ι : Type} {w : ι → ℕ} {D E H B : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_jet_curve (w : ι → ℕ) (x : E396JetIdx w → ℝ)
    (t : ℝ) (i : ι) : ℝ := (e396_jet_expand w x i).eval t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_jet_pair (w : ι → ℕ) (x y : E396JetIdx w → ℝ) :
    E396JetIdx (Sum.elim w w) → ℝ
  | ⟨Sum.inl i,j⟩ => x ⟨i,j⟩
  | ⟨Sum.inr i,j⟩ => y ⟨i,j⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396JetHeight (w : ι → ℕ) (D H : ℕ) (x : E396JetIdx w → ℝ) :=
  E396WHeight (e396_jet_w w) D H x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.jet_pair {x y : E396JetIdx w → ℝ} (hx : E396JetHeight w D H x)
    (hy : E396JetHeight w D H y) :
    E396JetHeight (Sum.elim w w) D H (e396_jet_pair w x y) :=
  ⟨hx.posD,hx.posH,by rintro ⟨i|i,j⟩; exact hx.den ⟨i,j⟩; exact hy.den ⟨i,j⟩,
    by rintro ⟨i|i,j⟩; exact hx.size ⟨i,j⟩; exact hy.size ⟨i,j⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.pow {x : ℝ} (hx : e396_clear D x) (t : ℕ) :
    e396_clear (D^t) (x^t) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a^t,by rw [Int.cast_pow,ha,mul_pow,Nat.cast_pow]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_jet_scale (w : ι → ℕ) (x : E396JetIdx w → ℝ)
    (r : ℝ) (j : E396JetIdx w) := x j * r^j.2.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_jet_scale_eval (x : E396JetIdx w → ℝ) (r t : ℝ) :
    e396_jet_curve w (e396_jet_scale w x r) t = e396_jet_curve w x (r*t) := by
  funext i
  simp only [e396_jet_curve,e396_jet_scale,e396_jet_expand,eval_finsetSum,
    eval_mul,eval_C,eval_pow,eval_X,mul_pow,mul_assoc]

                                                                  
                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.jet_scale {x : E396JetIdx w → ℝ} (hx : E396JetHeight w D H x)
    {r : ℝ} (hr : e396_clear E r) (he : 0 < E) (hb : 0 < B) (ha : |r| ≤ B) :
    E396JetHeight w (D*E) (H*B) (e396_jet_scale w x r) := by
  refine ⟨Nat.mul_pos hx.posD he,Nat.mul_pos hx.posH hb,fun j => ?_,fun j => ?_⟩
  · rw [mul_pow]
    exact ((hx.den j).mul (hr.pow j.2.val)).mono (mul_dvd_mul dvd_rfl
      (pow_dvd_pow _ (Nat.le_of_lt_succ j.2.isLt)))
  · rw [e396_jet_scale,abs_mul,abs_pow,Nat.cast_mul,mul_pow]
    exact mul_le_mul (hx.size j)
      ((pow_le_pow_left₀ (abs_nonneg _) ha _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hb) (Nat.le_of_lt_succ j.2.isLt)))
      (by positivity) (by positivity)

variable [Fintype ι] (G : E396Nil ι)

                                                                    
                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_mul_height :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ) (x y : E396JetIdx G.w → ℝ),
      E396JetHeight G.w D H x → E396JetHeight G.w D H y →
      ∃ z, E396JetHeight G.w (K*D) (K*H) z ∧ ∀ t,
        e396_jet_curve G.w z t = G.mul (e396_jet_curve G.w x t) (e396_jet_curve G.w y t) := by
  obtain ⟨J,hJ,h⟩ := G.mul_poly.jet
  obtain ⟨K,hK,h'⟩ := hJ.height (fun j => G.pos j.1)
  refine ⟨K,hK,fun D H x y hx hy =>
    ⟨J (e396_jet_pair G.w x y),h' _ _ _ (hx.jet_pair hy),fun t => ?_⟩⟩
  funext i
  exact h _ t i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_inv_height :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ) (x : E396JetIdx G.w → ℝ),
      E396JetHeight G.w D H x →
      ∃ z, E396JetHeight G.w (K*D) (K*H) z ∧ ∀ t,
        e396_jet_curve G.w z t = G.inv (e396_jet_curve G.w x t) := by
  obtain ⟨J,hJ,h⟩ := G.inv_poly.jet
  obtain ⟨K,hK,h'⟩ := hJ.height (fun j => G.pos j.1)
  exact ⟨K,hK,fun D H x hx => ⟨J x,h' _ _ _ hx,fun t => funext (h x t)⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_word_height :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ), 0 < D → 0 < H →
      ∀ l : List (E396JetIdx G.w → ℝ), (∀ x ∈ l, E396JetHeight G.w D H x) →
      ∃ z, E396JetHeight G.w (K^l.length*D) (K^l.length*H) z ∧
        ∀ t, e396_jet_curve G.w z t = l.foldr (fun x y => G.mul (e396_jet_curve G.w x t) y) 0 := by
  obtain ⟨K,hK,h⟩ := G.jet_mul_height
  refine ⟨K,hK,fun D H hD hH l hl => ?_⟩
  induction l with
  | nil =>
    refine ⟨0,by simpa using E396WHeight.zero (w:=e396_jet_w G.w) hD hH,fun t => ?_⟩
    funext i
    simp [e396_jet_curve,e396_jet_expand]
  | cons x l ih =>
    obtain ⟨y,hy,he⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hx := (hl x (by simp)).mono hy.posD (dvd_mul_left _ _)
      (Nat.le_mul_of_pos_left H (pow_pos hK l.length))
    obtain ⟨z,hz,hz'⟩ := h _ _ x y hx hy
    refine ⟨z,by simpa only [List.length_cons,pow_succ',mul_assoc] using hz,fun t => ?_⟩
    rw [hz',he]
    rfl
end

             
section
open Finset

variable {ι κ α : Type} {w : ι → ℕ} {D E H B : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WHeight.jet_zero {x : E396JetIdx w → ℝ} (hx : E396JetHeight w D H x) :
    E396WHeight w D H (e396_jet_curve w x 0) := by
  have he (i : ι) : e396_jet_curve w x 0 i = x ⟨i,0⟩ := by
    simp only [e396_jet_curve,e396_jet_expand,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    rw [sum_eq_single (0 : Fin (w i+1))]
    · simp
    · intro j _ hj
      rw [zero_pow (show j.val ≠ 0 from fun e => hj (Fin.ext e)),mul_zero]
    · simp
  exact ⟨hx.posD,hx.posH,fun i => by rw [he]; exact hx.den ⟨i,0⟩,
    fun i => by rw [he]; exact hx.size ⟨i,0⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.jet_height [Fintype ι] [Fintype κ] {Φ : κ → (ι → ℝ) → ι → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ j, E396WMap true w w (Φ j)) :
    ∃ K : ℕ, 0 < K ∧ ∀ (j : κ) (D H : ℕ) (x : E396JetIdx w → ℝ),
      E396JetHeight w D H x → ∃ z, E396JetHeight w (K*D) (K*H) z ∧
        ∀ t, e396_jet_curve w z t = Φ j (e396_jet_curve w x t) := by
  choose J hJ he using fun j => (hp j).jet
  choose L hL h using fun j => (hJ j).height (fun i => hw i.1)
  let K := ∏ i, L i
  have hK : 0 < K := prod_pos fun i _ => hL i
  have hd (j : κ) : L j ∣ K := dvd_prod_of_mem L (mem_univ j)
  exact ⟨K,hK,fun j D H x hx =>
    ⟨J j x,(h j D H x hx).mono (Nat.mul_pos hK hx.posD) (mul_dvd_mul (hd j) dvd_rfl)
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd hK (hd j))),
      fun t => funext (he j x t)⟩⟩

                                                                   
                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_path_gamma (G : E396Nil ι) (Φ : κ → (ι → ℝ) → ι → ℝ)
    (j : α → κ) (a b : α → ℕ) (p : α → E396JetIdx G.w → ℝ) :
    List α → ℝ → ι → ℝ
  | [], _ => 0
  | i::l, t => G.mul
    (Φ (j i) (e396_path_gamma G Φ j a b p l (((b i:ℝ)/a i)*t)))
    (e396_jet_curve G.w (p i) ((1/(a i:ℝ))*t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_path_gamma_zero (G : E396Nil ι) (Φ : κ → (ι → ℝ) → ι → ℝ)
    (j : α → κ) (a b : α → ℕ) (p : α → E396JetIdx G.w → ℝ) (l : List α) :
    e396_path_gamma G Φ j a b p l 0 =
      e396_path_gamma G Φ j (fun _ => 1) (fun _ => 1) p l 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [e396_path_gamma,mul_zero,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clear.ratio {a : ℕ} (ha : 0 < a) (b : ℕ) :
    e396_clear a ((b:ℝ)/a) := by
  refine ⟨b,?_⟩
  push_cast
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_ratio_size {a b : ℕ} (ha : 0 < a) (hb : b ≤ 2*a) :
    |(b:ℝ)/a| ≤ ((2:ℕ):ℝ) := by
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  exact_mod_cast hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_path_cost {L K D H A a t : ℕ} (hL : 0 < L) (hK : 0 < K)
    (hD : 0 < D) (hA : 0 < A) (ha : 0 < a) :
    let M := 2*K*L
    let W := L*(M^t*D*A*a)
    let Y := L*(M^t*H*2)
    0 < W ∧ D*a ∣ W ∧ H*2 ≤ Y ∧
    0 < M^(t+1)*D*(a*A) ∧ K*W ∣ M^(t+1)*D*(a*A) ∧ K*Y ≤ M^(t+1)*H := by
  intro M W Y
  have hM : 0 < M := by unfold M; positivity
  refine ⟨by unfold W; positivity,⟨L*M^t*A, by unfold W; ring⟩,?_,by positivity,
    ⟨2,?_⟩,?_⟩
  · have hh := Nat.le_mul_of_pos_left (H*2) (Nat.mul_pos hL (pow_pos hM t))
    exact hh.trans_eq (by unfold Y; ring)
  · rw [pow_succ]
    unfold W M
    ring
  · rw [pow_succ]
    exact le_of_eq (by unfold Y M; ring)


variable [Fintype ι] [Fintype κ] (G : E396Nil ι) {Φ : κ → (ι → ℝ) → ι → ℝ}

                                                                    
                                                                   
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.path_gamma_height (hΦ : ∀ i, E396WMap true G.w G.w (Φ i)) :
    ∃ M : ℕ, 0 < M ∧ ∀ (D H : ℕ), 0 < D → 0 < H →
      ∀ (j : α → κ) (a b : α → ℕ) (p : α → E396JetIdx G.w → ℝ) (l : List α),
      (∀ i ∈ l, 0 < a i ∧ b i ≤ 2*a i ∧ E396JetHeight G.w D H (p i)) →
      ∃ z, E396JetHeight G.w (M^l.length*D*(l.map a).prod) (M^l.length*H) z ∧
        ∀ t, e396_jet_curve G.w z t = e396_path_gamma G Φ j a b p l t := by
  obtain ⟨K,hK,hm⟩ := G.jet_mul_height
  obtain ⟨L,hL,hp⟩ := E396WMap.jet_height G.pos hΦ
  let M := 2*K*L
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,fun D H hD hH j a b p l hl => ?_⟩
  induction l with
  | nil =>
    refine ⟨0,by simpa using E396WHeight.zero (w:=e396_jet_w G.w) hD hH,fun t => ?_⟩
    funext i
    simp [e396_jet_curve,e396_jet_expand,e396_path_gamma]
  | cons i l ih =>
    obtain ⟨z,hz,he⟩ := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨ha,hb,hx⟩ := hl i (by simp)
    have hA : 0 < (l.map a).prod := Nat.pos_of_mul_pos_left hz.posD
    obtain ⟨hW,hW',hY,hR,hR',hR''⟩ :=
      e396_path_cost (H:=H) (t:=l.length) hL hK hD hA ha
    have hg := hz.jet_scale (e396_clear.ratio ha (b i)) ha (by decide : 0 < (2:ℕ))
      (e396_ratio_size ha hb)
    obtain ⟨y,hy,hy'⟩ := hp (j i) _ _ _ hg
    have h₁ : e396_clear (a i) (1/(a i:ℝ)) := by simpa using e396_clear.ratio ha 1
    have h₂ : |1/(a i:ℝ)| ≤ ((2:ℕ):ℝ) := by
      simpa using e396_ratio_size (b:=1) ha (by omega)
    have hx' := (hx.jet_scale h₁ ha (by decide : 0 < (2:ℕ)) h₂).mono hW hW' hY
    obtain ⟨r,hr,hr'⟩ := hm _ _ _ _ hy hx'
    refine ⟨r,hr.mono hR hR' hR'',?_⟩
    intro t
    rw [hr',hy',e396_jet_scale_eval,e396_jet_scale_eval,he,e396_path_gamma]

                                                                 
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.path_gamma_bounds (hΦ : ∀ i, E396WMap true G.w G.w (Φ i)) :
    ∃ M : ℕ, 0 < M ∧ ∀ (D H : ℕ), 0 < D → 0 < H →
      ∀ (j : α → κ) (a b : α → ℕ) (p : α → E396JetIdx G.w → ℝ) (l : List α),
      (∀ i ∈ l, 0 < a i ∧ b i ≤ 2*a i ∧ E396JetHeight G.w D H (p i)) →
      (∃ z, E396JetHeight G.w (M^l.length*D*(l.map a).prod) (M^l.length*H) z ∧
        ∀ t, e396_jet_curve G.w z t = e396_path_gamma G Φ j a b p l t) ∧
      E396WHeight G.w (M^l.length*D) (M^l.length*H) (e396_path_gamma G Φ j a b p l 0) := by
  obtain ⟨M,hM,h⟩ := G.path_gamma_height (α:=α) hΦ
  refine ⟨M,hM,fun D H hD hH j a b p l hl => ⟨h _ _ hD hH _ _ _ _ _ hl,?_⟩⟩
  obtain ⟨z,hz,he⟩ := h _ _ hD hH j (fun _ => 1) (fun _ => 1) p l
    (fun i hi => ⟨by decide,by decide,(hl i hi).2.2⟩)
  rw [e396_path_gamma_zero,← he 0]
  have h1 : (l.map (fun _ => (1:ℕ))).prod = 1 := by simp
  rw [h1,mul_one] at hz
  exact hz.jet_zero
end
