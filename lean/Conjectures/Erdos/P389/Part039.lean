import Conjectures.Erdos.P389.Part038


                    
section
open Finset Polynomial
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_eval_size {ι : Type} (G : E396Nil ι) {k K : ℕ}
    (hw : ∀ i, G.w i ≤ k) (p : E396JetIdx G.w → ℝ) (hp : ∀ j, |p j| ≤ K)
    (q : ℝ) : e396_wsize G.w ((((k+1)*K:ℕ):ℝ) * (1+|q|)) (e396_jet_curve G.w p q) := by
  intro i
  simp only [e396_jet_curve,e396_jet_expand,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  have hu : (G.w i+1)*K ≤ ((k+1)*K)^(G.w i) :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hw i))).trans (Nat.le_self_pow (G.pos i).ne' _)
  have he (j : Fin (G.w i+1)) :
      |p ⟨i,j⟩ * q^j.val| ≤ (K:ℝ)*(1+|q|)^(G.w i) := by
    rw [abs_mul,abs_pow]
    refine mul_le_mul (hp _) ?_ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_of_lt_succ j.isLt))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => he j)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

variable {V A J κ : Type} {n k M D Hgt c X H K T : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt)

                                                              
                                                                   
                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.gridObservation (L : W.Grid B.label c X H)
    (hw : M^(3*(10*k+5)*T) ≤ H) (g : V → E396JetIdx G.w → ℝ)
    (step : ∀ x a, W.ok x a → ∃ p : E396JetIdx G.w → ℝ, (∀ j, |p j| ≤ K) ∧
      ∀ t : ℝ, e396_jet_curve G.w (g x) (B.label a.1*t) =
        G.mul (e396_jet_curve G.w p (e396_grid_coord X H (L.node x) (B.label a.1*t)))
          (G.mul (P.Φ (B.j x a) (e396_jet_curve G.w (g (W.step x a)) (B.label a.2.1*t)))
            (e396_jet_curve G.w (B.γ x a) t))) :
    B.Observation ((k+1)*K+16) T where
  center := L.center
  width _ := (H:ℝ)^2
  g := g
  wide _ := by exact_mod_cast hw.trans (Nat.le_self_pow (by decide : 2 ≠ 0) H)
  near := by
    intro x a ha y
    have hh : (H:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H
    have hk : 16 ≤ (((k+1)*K+16:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left _ _
    have he := (L.close B.primes B.upper B.lower x a ha).trans
      (mul_le_mul hk hh (by positivity) (by positivity))
    have ht := le_mul_of_one_le_left (sq_nonneg (H:ℝ)) (by linarith only [hk] :
      1 ≤ (((k+1)*K+16:ℕ):ℝ))
    exact ⟨ht,ht,he,he⟩
  step := by
    intro x a ha q
    obtain ⟨p,hp,he⟩ := step x a ha
    refine ⟨e396_jet_curve G.w p (e396_grid_coord X H (L.node x) q),?_,?_⟩
    · have hq : 1 + |e396_grid_coord X H (L.node x) q| =
          e396JetRadius (L.center x) ((H:ℝ)^2) q := by
        rw [e396_grid_coord,abs_div,abs_of_nonneg (sq_nonneg (H:ℝ))]
        rfl
      have hh := G.jet_eval_size B.hw p hp (e396_grid_coord X H (L.node x) q)
      rw [hq] at hh
      have hh' : 0 ≤ e396JetRadius (L.center x) ((H:ℝ)^2) q :=
        zero_le_one.trans (e396JetRadius_lower (pow_pos (by exact_mod_cast L.pos) _) _ _)
      exact hh.mono (mul_nonneg (by positivity) hh') (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right ((k+1)*K) 16) hh')
    · have hz : (B.label a.1:ℝ) ≠ 0 := by exact_mod_cast (B.primes _).ne_zero
      have hh := he (q/B.label a.1)
      rw [mul_div_cancel₀ _ hz] at hh
      rw [realRatio,div_mul_eq_mul_div,mul_div_assoc]
      exact hh
end
end

                
section
open Function Finset Filter Polynomial
noncomputable section

                                                                         
                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.fixed_reparam {α β : Type*} {ι : Type} [DecidableEq ι]
    {G : E396Nil ι} {U : Ultrafilter α} {V : Ultrafilter β} {π : β → α}
    {M : β → ℕ} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {L : ℝ} {b : ℕ}
    (hf : G.Strong U N g) (hg : ∀ᶠ X in (U : Filter α), G.Seq (g X))
    (hπ : Tendsto π (V : Filter β) (U : Filter α))
    (hb : 0 < b) (hL : 0 < L)
    (hM : ∀ᶠ Y in (V : Filter β), (N (π Y) : ℝ) ≤ L * M Y)
    (a : β → ℝ) :
    G.Strong V M (fun Y t => g (π Y) (a Y + (b:ℝ)*t)) := by
  intro r χ hχ m hm C hC
  have hh := hf r χ hχ (m*b^r) (by positivity) (C*L^r) (by positivity)
  filter_upwards [hπ.eventually hg,hπ.eventually hh,hM] with Y hgY hY hM
  intro Q hQ z
  obtain ⟨P,hP,he⟩ := hgY.apply_poly hχ.poly.real
  have hc := e396_strong_affine_coeff (a:=a Y) (b:=(b:ℝ))
    hP (by positivity) (Q:=Q) (fun t => (hQ t).trans (he _).symm)
  have he' : (m:ℝ) * Q.coeff r = ((m*b^r:ℕ):ℝ) * P.coeff r := by
    rw [hc,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [he']
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^r by positivity)
  refine (hY P he z).trans_le ?_
  rw [mul_assoc,← mul_pow,mul_comm (M Y:ℝ) L]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM _) (abs_nonneg _)
end
end

                 
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_riemann {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : C(ℝ × X,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X,
      |(𝔼 i ∈ range N, F ((i:ℝ)/N,x)) - (∫ t : ℝ in 0..1, F (t,x))| < ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).uniformContinuousOn_of_continuous
      F.curry.continuous.continuousOn) _ (half_pos hε)
  have ht : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with N hN' hN x
  have hn : 0 < (N:ℝ) := by positivity
  let f (t : ℝ) := F (t,x)
  have hc : Continuous f := F.continuous.comp (continuous_id.prodMk continuous_const)
  let a (i : ℕ) := (i:ℝ)/N
  have ha (i : ℕ) : a (i+1) - a i = (1:ℝ)/N := by simp [a,add_div]
  have hi : (∫ t : ℝ in 0..1, F (t,x)) = ∑ i ∈ range N, ∫ t : ℝ in a i..a (i+1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ => hc.intervalIntegrable (a i) (a (i+1)))]
    have ha0 : a 0 = 0 := by simp [a]
    have ha1 : a N = 1 := div_self hn.ne'
    rw [ha0,ha1]
  have he (i : ℕ) (hi : i ∈ range N) : |F ((i:ℝ)/N,x) / N -
      ∫ t : ℝ in a i..a (i+1), f t| ≤ (ε/2) * (1/N) := by
    have hc' : F ((i:ℝ)/N,x) / N = ∫ _ : ℝ in a i..a (i+1), f (a i) := by
      rw [intervalIntegral.integral_const,ha,smul_eq_mul]
      change f (a i) / N = _
      ring
    rw [hc',← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),← Real.norm_eq_abs]
    have hle : a i ≤ a (i+1) := sub_nonneg.mp ((ha i).symm ▸ (by positivity : 0 ≤ (1:ℝ)/N))
    have hlo : 0 ≤ a i := by unfold a; positivity
    have hhi : a (i+1) ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr (mem_range.mp hi))
    have hb (t) (ht : t ∈ Set.uIoc (a i) (a (i+1))) : ‖f (a i) - f t‖ ≤ ε/2 := by
      rw [Set.uIoc_of_le hle] at ht
      have hd : dist (a i) t < δ := by
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact lt_of_le_of_lt ((sub_le_sub ht.2 (le_refl (a i))).trans_eq (ha i)) hN'
      have h := hu (a i) ⟨hlo,hle.trans hhi⟩ t ⟨hlo.trans ht.1.le,ht.2.trans hhi⟩ hd
      rw [dist_eq_norm] at h
      exact ((F.curry (a i) - F.curry t).norm_coe_le_norm x).trans h.le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [ha,abs_of_pos (by positivity : 0 < (1:ℝ)/N)] at h
  rw [expect_eq_sum_div_card,card_range,Finset.sum_div,hi,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum he))
  rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (N:ℝ) * (ε/2 * (1/N)) = ε/2 := by field_simp
  rw [hh]
  exact half_lt_self hε
end
end

                 
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ} {Q : E396Nil μ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}
    {q : H.Morphism Q} {S : (μ → ℝ) → ι → ℝ}
    {Y : Type*} [TopologicalSpace Y] (h : E396Nil.KerLine T j γ) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.KerLine.traj (d : ℕ) (F : C(Y × H.Space,ℝ)) :
    C(ℝ × (Y × H.Space),ℝ) where
  toFun p := F (p.2.1,H.act (γ (d*p.1)) p.2.2)
  continuous_toFun := F.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
    (H.continuous_act.comp ((h.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.KerLine.avg (d : ℕ) (F : C(Y × H.Space,ℝ)) : C(Y × H.Space,ℝ) where
  toFun p := ∫ t : ℝ in 0..1, h.traj d F (t,p)
  continuous_toFun := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun p t => h.traj d F (t,p)) ((h.traj d F).continuous.comp continuous_swap) 0 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_apply (d : ℕ) (F : C(Y × H.Space,ℝ)) (y : Y) (x : H.Space) :
    h.avg d F (y,x) = ∫ t : ℝ in 0..1, F (y,H.act (γ (d*t)) x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_bound (d : ℕ) (F : C(Y × H.Space,ℝ)) {B : ℝ}
    (hF : ∀ p, |F p| ≤ B) (p : Y × H.Space) : |h.avg d F p| ≤ B := by
  obtain ⟨y,x⟩ := p
  have hh (t : ℝ) (_ : t ∈ Set.uIoc (0:ℝ) 1) : ‖F (y,H.act (γ (d*t)) x)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hF _
  rw [h.avg_apply,← Real.norm_eq_abs]
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_invariant (hd : 0 < d) (hi : e396_intPoint (γ d))
    (F : C(Y × H.Space,ℝ)) (t : ℝ) (y : Y) (x : H.Space) :
    h.avg d F (y,H.act (γ t) x) = h.avg d F (y,x) := by
  let f (z : ℝ) := F (y,H.act (γ (d*z)) x)
  have hp : Periodic f 1 := by
    intro z
    unfold f
    rw [mul_add,mul_one,h.mul,H.act_mul,h.act_period hi]
  have he (z : ℝ) : F (y,H.act (γ (d*z)) (H.act (γ t) x)) = f (t / d + z) := by
    unfold f
    rw [← H.act_mul,← h.mul,mul_add,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),add_comm t]
  rw [h.avg_apply,h.avg_apply]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left f,add_zero]
  simpa only [zero_add] using hp.intervalIntegral_add_eq (t/d) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_riemann [Finite ι] [CompactSpace Y] (d : ℕ)
    (F : C(Y × H.Space,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (y : Y) (x : H.Space),
      |(𝔼 i ∈ range N, F (y,H.act (γ (d*((i:ℝ)/N))) x)) - h.avg d F (y,x)| < ε := by
  have := H.instCompact
  filter_upwards [e396_orbit_riemann (h.traj d F) ε hε] with N hN y x
  exact hN (y,x)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_descend (hs : E396WMap true Q.w H.w S)
    (hr : RightInverse S q.F) (hi : ∀ x, e396_intPoint x → e396_intPoint (S x))
    (he : ∀ x, ∃ t, S (q.F x) = H.mul x (γ t))
    (hd : 0 < d) (hγ : e396_intPoint (γ d)) (F : C(Y × H.Space,ℝ)) :
    ∃ B : C(Y × Q.Space,ℝ), ∀ (y : Y) x,
      B (y,Q.proj (q.F x)) = h.avg d F (y,H.proj x) := by
  choose b _ hb using fun y : Y => h.descend hs hr hi he (fun z => h.avg d F (y,z))
    ((h.avg d F).continuous.comp (continuous_const.prodMk continuous_id))
    (fun t x => h.avg_invariant hd hγ F t y x)
  let B (z : Y × Q.Space) := b z.1 z.2
  have hc : Continuous B := by
    refine ((IsOpenQuotientMap.id (X:=Y)).prodMap Q.openQuotient_proj).continuous_comp_iff.mp ?_
    have he' : B ∘ Prod.map id Q.proj =
        fun z : Y × (μ → ℝ) => h.avg d F (z.1,H.proj (S z.2)) := by
      funext z
      have hh := hb z.1 (S z.2)
      rw [hr z.2] at hh
      exact hh
    rw [he']
    exact (h.avg d F).continuous.comp (continuous_fst.prodMk
      (H.continuous_proj.comp ((continuous_pi fun i => (hs i).continuous).comp continuous_snd)))
  exact ⟨⟨B,hc⟩,hb⟩
end
end

                
section
open Function Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ} {Q : E396Nil μ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}
    {q : H.Morphism Q} {S : (μ → ℝ) → ι → ℝ}
    {Y : Type*} [TopologicalSpace Y] {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avg_descend_bound (h : E396Nil.KerLine T j γ)
    (hs : E396WMap true Q.w H.w S) (hr : RightInverse S q.F)
    (hi : ∀ x, e396_intPoint x → e396_intPoint (S x))
    (he : ∀ x, ∃ t, S (q.F x) = H.mul x (γ t))
    (hd : 0 < d) (hγ : e396_intPoint (γ d)) (F : C(Y × H.Space,ℝ)) :
    ∃ B : C(Y × Q.Space,ℝ),
      (∀ (y : Y) x, B (y,Q.proj (q.F x)) = h.avg d F (y,H.proj x)) ∧
        ∀ C : ℝ, (∀ p, |F p| ≤ C) → ∀ p, |B p| ≤ C := by
  obtain ⟨B,hB⟩ := h.avg_descend hs hr hi he hd hγ F
  refine ⟨B,hB,?_⟩
  rintro C hF ⟨y,z⟩
  obtain ⟨x,rfl⟩ := Q.proj_surjective z
  have hh := hB y (S x)
  rw [hr x] at hh
  rw [hh]
  exact h.avg_bound d F hF _

                                                                     
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.reduce [Fintype ι] [DecidableEq ι] [CompactSpace Y]
    (h : E396Nil.KerLine (E396Nil.Morphism.trivial H) j γ) :
    ∃ (d : ℕ) (Q : E396Nil {i // i ≠ j}) (q : H.Morphism Q)
      (S : ({i // i ≠ j} → ℝ) → ι → ℝ),
      0 < d ∧ e396_intPoint (γ d) ∧ (∀ i, Q.w i = H.w i.val) ∧ q.Filtered ∧
      E396WMap true Q.w H.w S ∧ Function.RightInverse S q.F ∧
      (∀ x, e396_intPoint x → e396_intPoint (S x)) ∧
      (∀ x, ∃ t, S (q.F x) = H.mul x (γ t)) ∧
      ∀ F : C(Y × H.Space,ℝ), ∃ B : C(Y × Q.Space,ℝ),
        (∀ (y : Y) x, B (y,Q.proj (q.F x)) = h.avg d F (y,H.proj x)) ∧
        (∀ C : ℝ, (∀ p, |F p| ≤ C) → ∀ p, |B p| ≤ C) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (y : Y) (x : ι → ℝ),
          |(𝔼 i ∈ range N, F (y,H.act (γ (d*((i:ℝ)/N))) (H.proj x))) -
            B (y,Q.proj (q.F x))| < ε := by
  obtain ⟨d,hd,hγ⟩ := h.period
  obtain ⟨Q,q,S,_,hw,hq,hs,hr,hi,he,_⟩ := h.quotient (E396Nil.Morphism.filtered_trivial H)
  refine ⟨d,Q,q,S,hd,hγ,hw,hq,hs,hr,hi,he,?_⟩
  intro F
  obtain ⟨B,hB,hC⟩ := h.avg_descend_bound hs hr hi he hd hγ F
  refine ⟨B,hB,hC,fun ε hε => ?_⟩
  filter_upwards [h.avg_riemann d F ε hε] with N hN y x
  rw [hB]
  exact hN y (H.proj x)
end
end

               
section
open Function
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι)
    {d D : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleCover_multiple (hd : 0 < d) (hD : 0 < D) (hm : D ∣ d)
    (x : ι → ℝ) :
    (G.rescaleCover D).F.symm ((G.rescaleCover d).F x) = ((d / D : ℕ):ℝ) • x := by
  apply (G.rescaleCover D).F.injective
  rw [Equiv.apply_symm_apply,G.rescaleCover_apply,G.rescaleCover_apply,smul_smul,
    ← Nat.cast_mul,rescaleDegree,rescaleDegree,max_eq_left hd,max_eq_left hD,
    mul_assoc,Nat.mul_div_cancel' hm]

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rescaleTower (hd : 0 < d) (hD : 0 < D) (hm : D ∣ d) :
    (G.rescale D).Cover (G.rescale d) where
  F := (G.rescaleCover d).F.trans (G.rescaleCover D).F.symm
  zero := by simp only [Equiv.trans_apply,E396Nil.Cover.zero,E396Nil.Cover.symm_zero]
  mul := fun x y => by simp only [Equiv.trans_apply,E396Nil.Cover.mul,E396Nil.Cover.symm_mul]
  poly := by
    have h : E396WMap true G.w (G.rescale D).w (G.rescaleCover D).F.symm := by
      rw [G.rescale_weight]
      exact (G.rescaleCover D).inv_poly
    exact h.comp (G.rescaleCover d).poly
  poly_old := by
    rw [G.rescale_weight]
    exact (G.rescaleCover D).inv_poly.comp (G.rescaleCover d).poly_old
  inv_poly := by
    rw [G.rescale_weight]
    exact (G.rescaleCover d).inv_poly.comp (G.rescaleCover D).poly_old
  int := by
    intro x hx
    rw [Equiv.trans_apply,G.rescaleCover_multiple hd hD hm]
    intro i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨((d/D:ℕ):ℤ)*a,by rw [Int.cast_mul,Int.cast_natCast,ha]; rfl⟩
  back := by
    refine ⟨d/D,Nat.div_pos (Nat.le_of_dvd hd hm) hD,?_⟩
    intro x hx
    rw [← G.rescaleCover_multiple hd hD hm x]
    simp only [Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply,
      Equiv.symm_apply_apply,hx]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rescaleTower_down (hd : 0 < d) (hD : 0 < D) (hm : D ∣ d) (x : ι → ℝ) :
    (G.rescaleTower hd hD hm).down ((G.rescale d).proj ((G.rescaleCover d).F.symm x)) =
      (G.rescale D).proj ((G.rescaleCover D).F.symm x) := by
  rw [E396Nil.Cover.down_proj]
  simp only [rescaleTower,Equiv.trans_apply,Equiv.apply_symm_apply]
end
end

                 
section
open Filter

                                                                           
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetBase (k M D Hgt C s : ℕ) : ℤ :=
  ((1 + (2*M)^s + C^s + C^2 * ((((C^s*D)*(2*M)^s)^k) * (C^s*Hgt)^k)^k : ℕ):ℤ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetBudget (k M D Hgt C s : ℕ) : ℤ :=
  3 * (e396JetBase k M D Hgt C s)^(k+2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetBase_ge (k M D Hgt C s : ℕ) :
    let B := e396JetBase k M D Hgt C s
    1 ≤ B ∧ (((2*M)^s:ℕ):ℤ) ≤ B ∧ ((C^s:ℕ):ℤ) ≤ B ∧
      ((C^2 * ((((C^s*D)*(2*M)^s)^k) * (C^s*Hgt)^k)^k : ℕ):ℤ) ≤ B := by
  intro B
  unfold B e396JetBase
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetBudget_ge (k M D Hgt C s : ℕ) :
    1 ≤ e396JetBudget k M D Hgt C s := by
  have hh := one_le_pow₀ (e396JetBase_ge k M D Hgt C s).1 (n:=k+2)
  unfold e396JetBudget
  omega

variable {k M D Hgt C s D' Hgt' C' s' : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetBase_mono (hM : 1 ≤ M) (hC : 1 ≤ C) (hD : D ≤ D') (hH : Hgt ≤ Hgt')
    (hC' : C ≤ C') (hs : s ≤ s') :
    e396JetBase k M D Hgt C s ≤ e396JetBase k M D' Hgt' C' s' := by
  have hu := Nat.pow_le_pow_right (show 0 < 2*M by omega) hs
  have hv := (Nat.pow_le_pow_left hC' s).trans (Nat.pow_le_pow_right (by omega) hs)
  unfold e396JetBase
  gcongr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetBudget_mono (hM : 1 ≤ M) (hC : 1 ≤ C) (hD : D ≤ D') (hH : Hgt ≤ Hgt')
    (hC' : C ≤ C') (hs : s ≤ s') :
    e396JetBudget k M D Hgt C s ≤ e396JetBudget k M D' Hgt' C' s' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (e396JetBase_ge _ _ _ _ _ _).1)
    (e396JetBase_mono hM hC hD hH hC' hs) _) (by decide)

variable {w : E396Window} {a b : ℕ → ℕ}

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MonomBound (w : E396Window) (a : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ X in w.base, a X ≤ X^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomBound.const (w : E396Window) (d : ℕ) :
    e396MonomBound w (fun _ => d) :=
  ⟨1,by simp only [pow_one]; exact w.cofinal (eventually_ge_atTop d)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomBound.mul (ha : e396MonomBound w a) (hb : e396MonomBound w b) :
    e396MonomBound w (fun X => a X * b X) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with X hx hy
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomBound.pow (ha : e396MonomBound w a) (l : ℕ) :
    e396MonomBound w (fun X => a X ^ l) := by
  obtain ⟨k,hk⟩ := ha
  refine ⟨k*l,?_⟩
  filter_upwards [hk] with X hx
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomBound.add (ha : e396MonomBound w a) (hb : e396MonomBound w b) :
    e396MonomBound w (fun X => a X + b X) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨max k l+1,?_⟩
  filter_upwards [hk,hl,w.cofinal (eventually_ge_atTop 2)] with X hx hy hX
  have hX' : 0 < X := by omega
  rw [pow_succ']
  refine le_trans ?_ (Nat.mul_le_mul_right _ hX)
  rw [two_mul]
  exact Nat.add_le_add (hx.trans (Nat.pow_le_pow_right hX' (le_max_left _ _)))
    (hy.trans (Nat.pow_le_pow_right hX' (le_max_right _ _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomBound.prime_pow (ha : e396MonomBound w a) {P : ℕ → ℕ}
    (hp : ∀ᶠ X in w.base, 2 ≤ P X) :
    ∀ᶠ X in w.base, a X < (P X)^((Nat.log 2 X)^2) := by
  obtain ⟨k,hk⟩ := ha
  filter_upwards [hk,hp,w.cofinal (e396_tendsto_log.eventually_ge_atTop (2*k+4))]
    with X hx hP hz
  have he : (Nat.log 2 X+1)*k < (Nat.log 2 X)^2 := by nlinarith
  calc
    _ ≤ (2^(Nat.log 2 X+1))^k :=
      hx.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)
    _ = 2^((Nat.log 2 X+1)*k) := (pow_mul _ _ _).symm
    _ < 2^((Nat.log 2 X)^2) := Nat.pow_lt_pow_right (by decide) he
    _ ≤ _ := Nat.pow_le_pow_left hP _


variable {F : w.A} {H P : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                         
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_budget (hQ : w.StableBand F H P Q)
    (hH : w.superScale H) (T : ℕ) (hT : 0 < T) (b k N D C : ℕ) (hC : 1 ≤ C) :
    ∃ m : ℕ, ∀ᶠ X in w.base, let Z := Nat.log 2 X
      let s := 2*e396_lift_D T (P X) X
      let size := e396JetBudget k (P X) D (X^b) C s
      let cost := e396JetBudget k (P X) D (X^b) C 1
      e396_jet_height N size ≤ ((X^m:ℕ):ℤ) ∧
        e396_edge_height N cost (e396_jet_height N size) < (((P X)^(Z^2):ℕ):ℤ) := by
  let L (X : ℕ) := 2*e396_lift_D T (P X) X
  have hp : ∀ᶠ X in w.base, 2 ≤ P X := by
    filter_upwards [hQ.lift_growth 1] with X hg
    obtain ⟨_,hz,hu,_⟩ := hg
    rw [pow_one] at hu
    exact hz.trans hu
  have hu : e396MonomBound w (fun X => (2*P X)^(L X)) := by
    refine ⟨16,?_⟩
    filter_upwards [hQ.lift_height hH T hT C 2] with X h
    unfold L
    rw [mul_comm 2 (e396_lift_D _ _ _),pow_mul,show 16 = 8*2 by decide,pow_mul X]
    exact Nat.pow_le_pow_left h.1 2
  have hv : e396MonomBound w (fun X => C^(L X)) := by
    refine ⟨1,?_⟩
    filter_upwards [hQ.lift_height hH T hT C 2] with X h
    unfold L
    rw [mul_comm 2 (e396_lift_D _ _ _),pow_mul,pow_one]
    exact h.2
  have hx : e396MonomBound w (fun X => X^b) := ⟨b,Eventually.of_forall fun _ => le_rfl⟩
  let S (X : ℕ) := 3 * (1 + (2*P X)^(L X) + C^(L X) +
    C^2 * ((((C^(L X)*D)*(2*P X)^(L X))^k) * (C^(L X)*X^b)^k)^k)^(k+2)
  have hs : e396MonomBound w S := by
    have h₁ := ((hv.mul (e396MonomBound.const w D)).mul hu).pow k
    have h₂ := (hv.mul hx).pow k
    have h₃ := (e396MonomBound.const w (C^2)).mul ((h₁.mul h₂).pow k)
    have h₄ := (((e396MonomBound.const w 1).add hu).add hv).add h₃
    exact (e396MonomBound.const w 3).mul (h₄.pow (k+2))
  have he (X : ℕ) : e396JetBudget k (P X) D (X^b) C (L X) = (S X:ℤ) := by
    unfold e396JetBudget e396JetBase S
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  let J (X : ℕ) := N.factorial * (S X)^N
  have hj : e396MonomBound w J := (e396MonomBound.const w N.factorial).mul (hs.pow N)
  have hed := (((e396MonomBound.const w ((N+1)^2)).mul hs).mul (hj.pow 2)).prime_pow hp
  obtain ⟨m,hm⟩ := hj
  refine ⟨m,?_⟩
  filter_upwards [hm,hed,hp,hQ.lift_length hH T hT] with X h₁ h₂ hP hL
  have hl : 1 ≤ L X := by
    have := hL.1
    unfold L
    omega
  have hc := e396JetBudget_mono (k:=k) (show 1 ≤ P X by omega) hC
    (le_refl D) (le_refl (X^b)) (le_refl C) hl
  have ht : e396_jet_height N (e396JetBudget k (P X) D (X^b) C (L X)) = (J X:ℤ) := by
    rw [he,e396_jet_height]
    simp only [J,Nat.cast_mul,Nat.cast_pow]
  intro Z s size cost
  change e396_jet_height N (e396JetBudget k (P X) D (X^b) C (L X)) ≤ _ ∧
    e396_edge_height N cost (e396_jet_height N (e396JetBudget k (P X) D (X^b) C (L X))) < _
  rw [ht]
  refine ⟨by exact_mod_cast h₁,?_⟩
  rw [he] at hc
  refine lt_of_le_of_lt (show e396_edge_height N cost (J X) ≤
      e396_edge_height N (S X) (J X) from ?_) ?_
  · unfold e396_edge_height
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Erdos389Aux.rootSqNonnegative _)) (Erdos389Aux.rootSqNonnegative _)
  unfold e396_edge_height Z
  exact_mod_cast h₂
end

                  
section
open Finset Filter Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_blocks (D J : ℕ) (f : ℕ → ℝ) :
    (𝔼 n ∈ range (D*J), f n) =
      𝔼 i ∈ range D, 𝔼 j ∈ range J, f (i+D*j) := by
  have he (k : ℕ) : (∑ n ∈ range (D*k), f n) =
      ∑ j ∈ range k, ∑ i ∈ range D, f (i+D*j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      simp only [add_comm (D*k)]
  simp only [expect_eq_sum_div_card,card_range,Nat.cast_mul]
  rw [he,sum_comm,← Finset.sum_div]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_point_dist {D i J j : ℕ} (hi : i < D) (hj : j < J) :
    dist (e396_unitPoint (i+D*j) (D*J)) (e396_unitPoint j J) ≤ (1:ℝ)/J := by
  have hD : 0 < D := Nat.zero_lt_of_lt hi
  have hJ : 0 < J := Nat.zero_lt_of_lt hj
  have hn : i+D*j < D*J := by
    have hh := Nat.mul_le_mul_left D hj
    rw [Nat.mul_succ] at hh
    omega
  rw [Subtype.dist_eq,Real.dist_eq,e396_unitPoint_val hn,e396_unitPoint_val hj]
  push_cast
  rw [show ((i:ℝ)+D*j)/(D*J) - j/J = i/(D*J:ℝ) by field_simp;ring,
    abs_of_nonneg (by positivity)]
  have he : (i:ℝ) ≤ D := by exact_mod_cast hi.le
  calc
    _ ≤ (D:ℝ)/(D*J) := by gcongr
    _ = _ := by field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_shift_riemann {D i : ℕ} (hi : i < D) (f : C(E396Unit,ℝ)) :
    Tendsto (fun J : ℕ => 𝔼 j ∈ range J, f (e396_unitPoint (i+D*j) (D*J))) atTop
      (𝓝 (e396_unitAvg f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ (half_pos hε)
  have ht : Tendsto (fun J : ℕ => (1:ℝ)/J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp (e396_unitAvg_riemann f) _ (half_pos hε)] with J hJ' hJ he
  refine lt_of_le_of_lt (dist_triangle _ (𝔼 j ∈ range J, f (e396_unitPoint j J)) _) ?_
  have hb : dist (𝔼 j ∈ range J, f (e396_unitPoint (i+D*j) (D*J)))
      (𝔼 j ∈ range J, f (e396_unitPoint j J)) ≤ ε/2 := by
    rw [Real.dist_eq,← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr hJ.ne') ?_)
    intro j hj
    rw [← Real.dist_eq]
    exact (hu ((e396_mixed_point_dist hi (mem_range.mp hj)).trans_lt hJ')).le
  exact (add_lt_add_of_le_of_lt hb he).trans_eq (add_halves ε)



                                                                            
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_riemann {D : ℕ} (F : ℕ → C(E396Unit,ℝ))
    (hF : ∀ i j : ℕ, F (i+D*j) = F i) :
    Tendsto (fun J : ℕ => 𝔼 n ∈ range (D*J), F n (e396_unitPoint n (D*J))) atTop
      (𝓝 (𝔼 i ∈ range D, e396_unitAvg (F i))) := by
  simp_rw [e396_mixed_blocks,hF]
  simp only [expect_eq_sum_div_card]
  refine Tendsto.div_const (tendsto_finsetSum _ (fun i hi => ?_)) _
  simpa only [expect_eq_sum_div_card] using e396_mixed_shift_riemann (mem_range.mp hi) (F i)



                                                                        
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_limit {α : Type*} {U : Filter α} {D T : α → ℕ} {L : ℝ}
    (F : α → ℕ → C(E396Unit,ℝ)) (hD : ∀ᶠ X in U, 0 < D X)
    (hF : ∀ᶠ X in U, ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hs : ∀ M : α → ℕ, T ≤ᶠ[U] M →
      Tendsto (fun X => 𝔼 n ∈ range (M X), F X n (e396_unitPoint n (M X))) U (𝓝 L)) :
    Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (F X i)) U (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let R (X : α) (M : ℕ) := 𝔼 n ∈ range M, F X n (e396_unitPoint n M)
  let A (X : α) := 𝔼 i ∈ range (D X), e396_unitAvg (F X i)
  have he (X : α) (hd : 0 < D X) (hf : ∀ i j : ℕ, F X (i+D X*j) = F X i) :
      ∃ M, T X ≤ M ∧ dist (R X M) (A X) < ε/2 := by
    obtain ⟨J,hJ,hj⟩ := ((eventually_ge_atTop (T X)).and
      (Metric.tendsto_nhds.mp (e396_mixed_riemann (F X) hf) _ (half_pos hε))).exists
    exact ⟨D X*J,hJ.trans (Nat.le_mul_of_pos_left J hd),hj⟩
  choose! M hm hd using he
  have hh : T ≤ᶠ[U] M := (hD.and hF).mono fun X hX => hm X hX.1 hX.2
  filter_upwards [hD,hF,Metric.tendsto_nhds.mp (hs M hh) _ (half_pos hε)] with X hX hY hZ
  refine lt_of_le_of_lt (dist_triangle _ (R X (M X)) _) ?_
  rw [dist_comm _ (R X (M X))]
  exact (add_lt_add (hd X hX hY) hZ).trans_eq (add_halves ε)
end

                 
section
open Finset Filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_gap (y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, y ≠ z → δ ≤ |y-z| := by
  by_cases h : ∃ n : ℤ, y = n
  · obtain ⟨n,rfl⟩ := h
    refine ⟨1,by norm_num,?_⟩
    intro z hz
    have hh : n ≠ z := fun e => hz (congrArg Int.cast e)
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hh)
  refine ⟨|y-(round y:ℝ)|,abs_pos.mpr (sub_ne_zero.mpr (fun e => h ⟨_,e⟩)),?_⟩
  exact fun z _ => round_le y z

                                                                       
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_separate (x y C : ℝ) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ M : ℕ in atTop, ∀ z : ℤ, |x / (M:ℝ)^r + y - z| * (M:ℝ)^r ≤ C →
      y = z ∧ |x| ≤ C := by
  obtain ⟨δ,hδ,hd⟩ := e396_mixed_gap y
  obtain ⟨T,hT⟩ := exists_nat_gt ((C+|x|)/δ)
  filter_upwards [eventually_gt_atTop T] with M hm
  have hm' : 0 < M := by omega
  have hx : C + |x| < (M:ℝ)^r * δ := by
    refine (div_lt_iff₀ hδ).mp ?_
    exact hT.trans_le (by exact_mod_cast hm.le.trans (Nat.le_self_pow hr.ne' _))
  intro z hz
  have hh : |x + (y-z)*(M:ℝ)^r| ≤ C := by
    rw [show x + (y-z)*(M:ℝ)^r =
      (x/(M:ℝ)^r + y - z) * (M:ℝ)^r by
        rw [sub_mul,sub_mul,add_mul,div_mul_cancel₀ _ (by positivity)];ring,
      abs_mul,abs_pow,Nat.abs_cast]
    exact hz
  have he : y = z := by
    by_contra hn
    apply hx.not_ge
    calc
      _ ≤ (M:ℝ)^r * |y-z| := mul_le_mul_of_nonneg_left (hd z hn) (by positivity)
      _ = |(x+(y-z)*(M:ℝ)^r)-x| := by
        rw [add_sub_cancel_left,abs_mul,abs_pow,Nat.abs_cast,mul_comm]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hh le_rfl)
  exact ⟨he,by simpa only [he,sub_self,zero_mul,add_zero] using hh⟩



                                                                    
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_scalar (x y C : ℝ) {r : ℕ} (hr : 0 < r)
    {β : ℝ} (hβ : β ≠ 0) (m q : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ z : ℤ,
      |(m:ℝ)*(x*(β/M)^r + y*(q:ℝ)^r) - z| * (M:ℝ)^r ≤ C →
      ∀ (R b : ℝ) (d : ℤ) (N : ℕ), |b| ≤ R → 0 < N →
      ∃ w : ℤ, |((m*q^r:ℕ):ℝ)*(x*(b/N)^r + y*(d:ℝ)^r) - w| * (N:ℝ)^r ≤
        C * (q:ℝ)^r * (R/|β|)^r := by
  filter_upwards [e396_mixed_separate ((m:ℝ)*x*β^r) ((m:ℝ)*y*q^r) C hr] with M hM
  intro z hz R b d N hb hN
  have he : (m:ℝ)*(x*(β/M)^r + y*(q:ℝ)^r) =
      (m:ℝ)*x*β^r / (M:ℝ)^r + (m:ℝ)*y*q^r := by
    rw [div_pow]; ring
  rw [he] at hz
  obtain ⟨hy,hx⟩ := hM z hz
  refine ⟨z*d^r,?_⟩
  push_cast
  rw [← hy]
  have hid : (m:ℝ) * (q:ℝ)^r * (x*(b/N)^r + y*(d:ℝ)^r) -
      (m:ℝ)*y*(q:ℝ)^r*(d:ℝ)^r =
      ((m:ℝ)*x*β^r) * (q:ℝ)^r * (b/β)^r / (N:ℝ)^r := by
    rw [div_pow,div_pow]; field_simp; ring
  rw [hid,abs_div,abs_pow (N:ℝ),Nat.abs_cast,div_mul_cancel₀ _ (by positivity),
    abs_mul,abs_mul,abs_pow (q:ℝ),Nat.abs_cast,abs_pow,abs_div]
  have hC := (abs_nonneg _).trans hx
  gcongr
end

                    
section
open Finset Filter

                                                                     
                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_threshold {α κ : Type*} [Countable κ] {U : Filter α} {N : α → ℕ}
    (hN : Tendsto N U atTop) (P : κ → α → ℕ → Prop)
    (hP : ∀ i, ∀ᶠ X in U, ∀ᶠ M in atTop, P i X M) :
    ∃ T : α → ℕ, Tendsto T U atTop ∧ ∀ M : α → ℕ, T ≤ᶠ[U] M →
      ∀ i, ∀ᶠ X in U, P i X (M X) := by
  classical
  rcases isEmpty_or_nonempty κ with h|h
  · exact ⟨N,hN,fun _ _ i => isEmptyElim i⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat κ
  choose! A hA using fun (i : ℕ) (X : α) (h : ∀ᶠ M in atTop, P (f i) X M) =>
    eventually_atTop.mp h
  let T (X : α) := max (N X) ((range (N X)).sup (fun i => A i X))
  refine ⟨T,tendsto_atTop_mono (fun _ => le_max_left _ _) hN,?_⟩
  intro M hM i
  obtain ⟨j,rfl⟩ := hf i
  filter_upwards [hP (f j),hN.eventually_gt_atTop j,hM] with X he hj hm
  exact hA j X he (M X) ((le_sup (f:=fun i => A i X) (mem_range.mpr hj)).trans
    ((le_max_right _ _).trans hm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.countable_wtest {ι : Type} [Finite ι] [DecidableEq ι] (G : E396Nil ι) :
    Countable {w : ℕ × ((ι → ℝ) → ℝ) // G.WTest w.1 w.2} := by
  choose p hp using fun w : {w : ℕ × ((ι → ℝ) → ℝ) // G.WTest w.1 w.2} =>
    w.property.poly.rat_repr
  have he : Function.Injective fun w => (w.val.1, p w) := by
    intro w v h
    obtain ⟨hr,he⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply Prod.ext hr
    funext x
    rw [hp w,he,hp v]
  exact he.countable
end

                
section
open Finset Filter Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mixed_affine_coeff {r : ℕ} {a b : ℝ} {P Q : ℝ[X]}
    (hr : 0 < r) (hP : P.natDegree ≤ r)
    (he : ∀ t, Q.eval t = P.eval (a+b*t)) : Q.coeff r = P.coeff r * b^r := by
  by_cases hb : b = 0
  · have hh : Q = C (P.eval a) := Polynomial.funext fun t => by simpa [hb] using he t
    rw [hh,coeff_C_of_ne_zero hr.ne',hb,zero_pow hr.ne',mul_zero]
  exact e396_strong_affine_coeff hP hb he

variable {ι : Type} [DecidableEq ι] {G : E396Nil ι} {r : ℕ} {χ : (ι → ℝ) → ℝ}
    {h v : ℝ → ι → ℝ}

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.mixed (hh : G.Seq h) (hv : G.Seq v) (a b c d : ℝ) :
    G.Seq (fun t => G.mul (h (a+b*t)) (v (c+d*t))) := by
  simpa only [add_comm _ a,add_comm _ c] using (hh.reparam b a).group_mul (hv.reparam d c)

                                                                       
                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.mixed_coeff (hχ : G.WTest r χ) (hh : G.Seq h) (hv : G.Seq v) :
    ∃ x y : ℝ, ∀ a b c d : ℝ, ∀ P : ℝ[X],
      (∀ t, P.eval t = χ (G.mul (h (a+b*t)) (v (c+d*t)))) →
      P.coeff r = x * b^r + y * d^r := by
  obtain ⟨H,hH,eH⟩ := hh.apply_poly hχ.poly.real
  obtain ⟨V,hV,eV⟩ := hv.apply_poly hχ.poly.real
  refine ⟨H.coeff r,V.coeff r,?_⟩
  intro a b c d P hP
  have ha : G.Seq (fun t => h (a+b*t)) := by simpa only [add_comm _ a] using hh.reparam b a
  have hc : G.Seq (fun t => v (c+d*t)) := by simpa only [add_comm _ c] using hv.reparam d c
  obtain ⟨A,_,eA⟩ := ha.apply_poly hχ.poly.real
  obtain ⟨B,_,eB⟩ := hc.apply_poly hχ.poly.real
  obtain ⟨D,hD,eD⟩ := hχ.defect_seq ha hc
  have he : P = A + B + D := by
    apply Polynomial.funext
    intro t
    rw [hP,eval_add,eval_add,eA,eB,eD]
    ring
  have hA := e396_mixed_affine_coeff (a:=a) (b:=b) (Q:=A) hχ.pos hH
    (fun t => (eA t).trans (eH _).symm)
  have hB := e396_mixed_affine_coeff (a:=c) (b:=d) (Q:=B) hχ.pos hV
    (fun t => (eB t).trans (eV _).symm)
  rw [he,coeff_add,coeff_add,hA,hB,coeff_eq_zero_of_natDegree_lt
    (hD.trans_lt (Nat.sub_lt hχ.pos (by decide))),add_zero]



omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.mixed_sample (hh : G.Seq h) (hv : G.Seq v) (a b c d M : ℝ) :
    G.Seq (fun t => G.mul (h (a+b*t/M)) (v (c+d*t))) := by
  simpa only [div_mul_eq_mul_div] using hh.mixed hv a (b/M) c d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.WTest.mixed_local (hχ : G.WTest r χ) (hh : G.Seq h) (hv : G.Seq v)
    {a b c R β C : ℝ} {d : ℤ} {q m N : ℕ} (hN : 0 < N) (hb : |b| ≤ R) (hβ : β ≠ 0)
    (hf : ∀ P : ℝ[X], (∀ t, P.eval t = χ (G.mul (h (a+b*t/N)) (v (c+d*t)))) →
      ∀ w : ℤ, C * (q:ℝ)^r * (R/|β|)^r < |((m*q^r:ℕ):ℝ)*P.coeff r-w| * (N:ℝ)^r) :
    ∀ᶠ M : ℕ in atTop, ∀ A s : ℝ, ∀ P : ℝ[X],
      (∀ t, P.eval t = χ (G.mul (h (A+β*t/M)) (v (s+q*t)))) →
      ∀ z : ℤ, C < |(m:ℝ)*P.coeff r-z| * (M:ℝ)^r := by
  obtain ⟨x,y,hxy⟩ := hχ.mixed_coeff hh hv
  obtain ⟨Q,_,hQ⟩ := (hh.mixed_sample hv a b c d N).apply_poly hχ.poly.real
  have he := hxy a (b/N) c d Q (by simpa only [div_mul_eq_mul_div] using hQ)
  have he' := hf Q hQ
  rw [he] at he'
  filter_upwards [e396_mixed_scalar x y C hχ.pos hβ m q] with M hM
  intro A s P hP z
  have hP' := hxy A (β/M) s q P (by simpa only [div_mul_eq_mul_div] using hP)
  rw [hP']
  by_contra! hz
  obtain ⟨w,hw⟩ := hM z hz R b d N hb hN
  exact (he' w).not_ge hw
end

                    
section
open Finset Filter Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι} {α : Type*}
    {U : Ultrafilter α} {N : α → ℕ} {g h v : α → ℝ → ι → ℝ}
    {R β : ℝ} {a b c : α → ℝ} {d : α → ℤ} {q : ℕ}

                                                                    
                                                                    
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.mixed (hf : G.Strong U N g)
    (hN : Tendsto N (U : Filter α) atTop)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (he : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X (c X+(d X:ℝ)*t)))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R) (hβ : β ≠ 0) (hq : 0 < q) :
    ∃ T : α → ℕ, Tendsto T (U : Filter α) atTop ∧ ∀ M : α → ℕ, T ≤ᶠ[(U : Filter α)] M →
      ∀ A s : α → ℝ, G.Strong U M (fun X t =>
        G.mul (h X (A X+β*t/M X)) (v X (s X+(q:ℝ)*t))) := by
  let W := {w : ℕ × ((ι → ℝ) → ℝ) // G.WTest w.1 w.2}
  let _ : Countable W := G.countable_wtest
  let P (k : W × ℕ × ℕ) (X : α) (M : ℕ) := 0 < k.2.1 → ∀ A s : ℝ, ∀ P : ℝ[X],
    (∀ t, P.eval t = k.1.val.2 (G.mul (h X (A+β*t/M)) (v X (s+(q:ℝ)*t)))) →
    ∀ z : ℤ, (k.2.2:ℝ) < |(k.2.1:ℝ)*P.coeff k.1.val.1-z| * (M:ℝ)^k.1.val.1
  have hp : ∀ k, ∀ᶠ X in (U : Filter α), ∀ᶠ M in atTop, P k X M := by
    rintro ⟨⟨⟨r,χ⟩,hχ⟩,m,C⟩
    by_cases hm : 0 < m
    · have hR : 0 ≤ R := by
        obtain ⟨X,hX⟩ := hb.exists
        exact (abs_nonneg _).trans hX
      have h₀ := hf r χ hχ (m*q^r) (by positivity)
        ((C:ℝ) * (q:ℝ)^r * (R/|β|)^r) (by positivity)
      filter_upwards [h₀,he,hb,hN.eventually_gt_atTop 0] with X hfX heX hbX hnX
      have ht := hχ.mixed_local (hh X) (hv X) hnX hbX hβ (q:=q) (m:=m)
        (a:=a X) (c:=c X) (d:=d X) (C:=C) (fun Q hQ =>
          hfX Q (fun t => (hQ t).trans (congrArg χ (heX t)).symm))
      exact ht.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hm h).elim
  obtain ⟨T,hT,h⟩ := e396_mixed_threshold hN P hp
  refine ⟨T,hT,?_⟩
  intro M hM A s r χ hχ m hm C _
  obtain ⟨j,hj⟩ := exists_nat_gt C
  filter_upwards [h M hM (⟨(r,χ),hχ⟩,m,j)] with X hX Q hQ z
  exact hj.trans (hX hm (A X) (s X) Q hQ z)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.mixed_distributed (hf : G.Strong U N g)
    (hN : Tendsto N (U : Filter α) atTop)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (he : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X (c X+(d X:ℝ)*t)))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R) (hβ : β ≠ 0) (hq : 0 < q) :
    ∃ T : α → ℕ, Tendsto T (U : Filter α) atTop ∧ ∀ M : α → ℕ, T ≤ᶠ[(U : Filter α)] M →
      ∀ A s : α → ℝ, G.Distributed U M (fun X t =>
        G.mul (h X (A X+β*t/M X)) (v X (s X+(q:ℝ)*t))) := by
  obtain ⟨T,hT,ht⟩ := hf.mixed hN hh hv he hb hβ hq
  refine ⟨T,hT,?_⟩
  intro M hM A s
  exact G.ready U M _ (tendsto_atTop_mono' _ hM hT)
    (fun X => (hh X).mixed_sample (hv X) _ _ _ _ _) (ht M hM A s).noFlat
end

                 
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] (G : E396Nil ι) (K : ℕ) [NeZero K]
    (D : ℕ) (h v : ℝ → ι → ℝ) (hh : Continuous h)
    (f : C(E396Unit × ZMod K × G.Space,ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.mixedSlice : C(E396Unit × ZMod K × G.Space,ℝ) → ℕ → C(E396Unit,ℝ) :=
  fun f i => ⟨fun u => f (u,(i:ZMod K),G.proj (G.mul (h u) (v i))),
    f.continuous.comp (continuous_id.prodMk
      (continuous_const.prodMk ((G.continuous_act_right (G.proj (v i))).comp
        (hh.comp continuous_subtype_val))))⟩

omit [Fintype ι] [NeZero K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedSlice_apply (i : ℕ) (u : E396Unit) :
    G.mixedSlice K h v hh f i u = f (u,(i:ZMod K),G.proj (G.mul (h u) (v i))) := rfl

omit [Fintype ι] [NeZero K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedSlice_period (hK : K ∣ D) (hv : G.Period v D) (i j : ℕ) :
    G.mixedSlice K h v hh f (i+D*j) = G.mixedSlice K h v hh f i := by
  have he : G.proj (v (↑(i+D*j : ℕ))) = G.proj (v ↑i) := by
    have hu := hv.periodic.zsmul (j:ℤ) (i:ℤ)
    change G.proj (v (↑((i:ℤ)+(j:ℤ) • (D:ℤ)))) = G.proj (v (↑(i:ℤ))) at hu
    rw [zsmul_eq_mul,Int.cast_id,mul_comm (j:ℤ)] at hu
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul] using hu
  ext u
  rw [G.mixedSlice_apply,G.mixedSlice_apply,← G.act_proj,he,G.act_proj,
    Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hK]
  simp

                                                                      
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.mixedAvg : C(E396Unit × ZMod K × G.Space,ℝ) →L[ℝ] ℝ :=
  have := G.instCompact
  LinearMap.mkContinuous
    {toFun := fun f => 𝔼 i ∈ range D, e396_unitAvg (G.mixedSlice K h v hh f i)
     map_add' := by
       intro f k
       have he (i) : G.mixedSlice K h v hh (f+k) i =
           G.mixedSlice K h v hh f i + G.mixedSlice K h v hh k i := rfl
       simp only [he,map_add,expect_add_distrib]
     map_smul' := by
       intro a f
       have he (i) : G.mixedSlice K h v hh (a • f) i = a • G.mixedSlice K h v hh f i := rfl
       simp only [he,map_smul,smul_eq_mul,mul_expect, RingHom.id_apply]}
    1 (by
      intro f
      rw [one_mul,Real.norm_eq_abs]
      rcases (range D).eq_empty_or_nonempty with hd|hd
      · simp [hd]
      refine (abs_expect_le _ _).trans (expect_le hd ?_)
      intro i _
      exact e396_unitAvg_bound _ (fun u =>
        f.norm_coe_le_norm (u,(i:ZMod K),G.proj (G.mul (h u) (v i)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedAvg_apply :
    G.mixedAvg K D h v hh f =
      𝔼 i ∈ range D, e396_unitAvg (G.mixedSlice K h v hh f i) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedAvg_one (hd : 0 < D) : G.mixedAvg K D h v hh 1 = 1 := by
  have he (i) : G.mixedSlice K h v hh 1 i = 1 := rfl
  simp only [G.mixedAvg_apply,he,e396_unitAvg_one,expect_const (nonempty_range_iff.mpr hd.ne')]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedAvg_nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ G.mixedAvg K D h v hh f :=
  expect_nonneg fun _ _ => e396_unitAvg_nonneg _ (fun _ => hf _)
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_product_zmod_expect (D : ℕ) [NeZero D] (f : ZMod D → ℝ) :
    (𝔼 r ∈ range D, f (r:ZMod D)) = 𝔼 r, f r := by
  let e : Fin D ≃ ZMod D := {
    toFun := fun i => (i.val:ZMod D)
    invFun := fun i => ⟨i.val,ZMod.val_lt i⟩
    left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := fun i => ZMod.natCast_zmod_val i}
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_univ,ZMod.card,
    ← Fin.sum_univ_eq_sum_range]
  exact congrArg (· / (D:ℝ)) (Fintype.sum_equiv e _ _ (fun _ => rfl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_product_chop (f : ℕ → ℝ) (b m l : ℕ) :
    (𝔼 n ∈ range (b*m*l), f n) =
      𝔼 i ∈ range m, 𝔼 r ∈ range b, 𝔼 j ∈ range l, f (b*j+(b*(i*l)+r)) := by
  simp only [expect_eq_sum_div_card,card_range,e396_orbit_chop f b m l,← Finset.sum_div,
    Nat.cast_mul]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_product_tail {f : ℕ → ℝ} {M t : ℕ} {B : ℝ} (hM : 0 < M) (_hB : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ B) :
    |(𝔼 n ∈ range (M+t), f n) - 𝔼 n ∈ range M, f n| ≤ t * (2*B) / ((M+t:ℕ):ℝ) := by
  let a := 𝔼 n ∈ range M, f n
  have ha : |a| ≤ B :=
    (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr hM.ne') (fun n _ => hf n))
  have hz : ∑ n ∈ range M, (f n - a) = 0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold a
    rw [expect_eq_sum_div_card,card_range,mul_div_cancel₀ _ (by positivity),sub_self]
  have h : (𝔼 n ∈ range (M+t), f n) - a = 𝔼 n ∈ range (M+t), (f n - a) := by
    rw [expect_sub_distrib,expect_const (nonempty_range_iff.mpr (by omega))]
  change |(𝔼 n ∈ range (M+t), f n) - a| ≤ _
  rw [h,expect_eq_sum_div_card,card_range,sum_range_add,hz,zero_add,abs_div,Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  have he : ∀ i, |f (M+i) - a| ≤ 2*B := fun i =>
    (abs_sub _ _).trans ((add_le_add (hf _) ha).trans_eq (two_mul _).symm)
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range t) (fun i _ => he i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_product_cut {α : Type*} {U : Filter α} {N : α → ℕ} {f : α → ℕ → ℝ}
    {B : ℝ} {b m : ℕ} (hN : Tendsto N U atTop) (hb : 0 < b) (hm : 0 < m)
    (hB : 0 ≤ B) (hf : ∀ X n, |f X n| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in U, |(𝔼 n ∈ range (N X), f X n) -
      𝔼 i ∈ range m, 𝔼 r ∈ range b, 𝔼 j ∈ range (N X/(b*m)),
        f X (b*j+(b*(i*(N X/(b*m)))+r))| < ε := by
  have ht : Tendsto (fun X => ((b*m:ℕ):ℝ) * (2*B) / N X) U (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [ht.eventually (gt_mem_nhds hε),hN.eventually (eventually_ge_atTop (b*m))]
    with X hX hL
  have hl := Nat.div_pos hL (by positivity)
  have he := e396_product_tail (M := b*m*(N X/(b*m))) (t := N X % (b*m)) (by positivity) hB (hf X)
  rw [Nat.div_add_mod,e396_product_chop] at he
  refine lt_of_le_of_lt (he.trans ?_) hX
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_lt _ (by positivity : 0 < b*m)).le) (by positivity)) (by positivity)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_product_limit {α : Type*} {U : Filter α} {N : α → ℕ} {f : α → ℕ → ℝ}
    {B a : ℝ} {b : ℕ} (hN : Tendsto N U atTop) (hb : 0 < b) (hB : 0 ≤ B)
    (hf : ∀ X n, |f X n| ≤ B) (K : ℕ → ℕ → ℕ → ℝ)
    (hk : Tendsto (fun m => 𝔼 i ∈ range m, 𝔼 r ∈ range b, K m i r) atTop (𝓝 a))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ i ∈ range m, ∀ r ∈ range b,
      ∀ᶠ X in U, |(𝔼 j ∈ range (N X/(b*m)), f X (b*j+(b*(i*(N X/(b*m)))+r))) - K m i r| ≤ ε) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), f X n) U (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,h₁,h₂,hm⟩ := ((h _ he).and ((Metric.tendsto_nhds.mp hk _ he).and
    (eventually_gt_atTop 0))).exists
  have he' : ∀ᶠ X in U, ∀ i ∈ range m, ∀ r ∈ range b,
      |(𝔼 j ∈ range (N X/(b*m)), f X (b*j+(b*(i*(N X/(b*m)))+r))) - K m i r| ≤ ε/3 :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun r hr => h₁ i hi r hr
  filter_upwards [e396_product_cut hN hb hm hB hf he,he'] with X hcut hX
  have hmid : |(𝔼 i ∈ range m, 𝔼 r ∈ range b, 𝔼 j ∈ range (N X/(b*m)),
      f X (b*j+(b*(i*(N X/(b*m)))+r))) - 𝔼 i ∈ range m, 𝔼 r ∈ range b, K m i r| ≤ ε/3 := by
    rw [← expect_sub_distrib]
    apply (abs_expect_le _ _).trans
    apply expect_le (nonempty_range_iff.mpr hm.ne')
    intro i hi
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr hb.ne') (hX i hi))
  rw [Real.dist_eq] at h₂ ⊢
  apply abs_lt.mpr
  obtain ⟨ha,hb'⟩ := abs_lt.mp hcut
  obtain ⟨hc,hd⟩ := abs_le.mp hmid
  obtain ⟨hm₁,hm₂⟩ := abs_lt.mp h₂
  constructor <;> linarith
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_idx_lt {N b m i j r : ℕ} (hi : i < m) (hr : r < b)
    (hj : j < N/(b*m)) :
    b*j + (b*(i*(N/(b*m)))+r) < b*((i+1)*(N/(b*m))) ∧ b*((i+1)*(N/(b*m))) ≤ N := by
  let l := N/(b*m)
  constructor
  · have h : b*j+r < b*l := by
      calc
        _ < b*j+b := Nat.add_lt_add_left hr _
        _ = b*(j+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left b hj
    change b*j+(b*(i*l)+r)<b*((i+1)*l)
    linarith
  · rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b hi)).trans (Nat.mul_div_le _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_block_unit_close {N b m i j r : ℕ} (hi : i < m) (hr : r < b)
    (hj : j < N/(b*m)) (hN : m * (b*m) ≤ N) :
    dist (e396_unitPoint (b*j+(b*(i*(N/(b*m)))+r)) N) (e396_unitPoint i m) ≤ (1:ℝ)/m := by
  let n := b*j+(b*(i*(N/(b*m)))+r)
  let l := N/(b*m)
  obtain ⟨hn,hb⟩ := e396_block_idx_lt hi hr hj
  have hnN : n < N := hn.trans_le hb
  have hN' : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hnN
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have hu : n*m ≤ (i+1)*N := by
    calc
      _ ≤ b*((i+1)*l)*m := Nat.mul_le_mul_right _ hn.le
      _ = (i+1)*(b*m*l) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hl : i*N ≤ n*m+N := by
    have h₀ : i*(b*m*l) ≤ n*m := by
      have hh : b*(i*l) ≤ n := by unfold n l; omega
      exact le_trans (le_of_eq (show i*(b*m*l)=b*(i*l)*m by ring)) (Nat.mul_le_mul_right _ hh)
    have h₁ : i*(N % (b*m)) ≤ N :=
      (Nat.mul_le_mul hi.le (Nat.mod_lt _ (Nat.mul_pos (Nat.zero_lt_of_lt hr)
        (Nat.zero_lt_of_lt hi))).le).trans hN
    calc
      _ = i*(b*m*l)+i*(N % (b*m)) := by rw [← Nat.left_distrib,Nat.div_add_mod]
      _ ≤ _ := Nat.add_le_add h₀ h₁
  have hu' : (n:ℝ)*m ≤ ((i:ℝ)+1)*N := by exact_mod_cast hu
  have hl' : (i:ℝ)*N ≤ (n:ℝ)*m+N := by exact_mod_cast hl
  change dist (e396_unitPoint n N) (e396_unitPoint i m) ≤ _
  rw [Subtype.dist_eq,Real.dist_eq,e396_unitPoint_val hnN,e396_unitPoint_val hi]
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.product_ap (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    {b m i r : ℕ} (hi : i < m) (hr : r < b) (f : C(G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 j ∈ range (N X/(b*m)),
      f (G.proj (g X (b*j+(b*(i*(N X/(b*m)))+r):ℕ)))) (U : Filter α) (𝓝 (G.haar f)) := by
  let L := fun X => N X/(b*m)
  let a := fun X => ((b*(i*L X)+r:ℕ):ℤ)
  let A := ((2*b*m:ℕ):ℝ)
  have hm := Nat.zero_lt_of_lt hi
  have hb := Nat.zero_lt_of_lt hr
  have hA : 1 ≤ A := by unfold A; exact_mod_cast (show 1 ≤ 2*b*m by exact Nat.succ_le_of_lt (by positivity))
  have hl : Tendsto L (U : Filter α) atTop :=
    (Nat.tendsto_div_const_atTop (by positivity : b*m ≠ 0)).comp hN
  have hlarge := hl.eventually (eventually_gt_atTop 0)
  have hn : ∀ᶠ X in (U : Filter α), (N X:ℝ) ≤ A * L X := by
    filter_upwards [hlarge] with X hX
    have h : N X < b*m*(L X+1) := Nat.lt_mul_div_succ _ (by positivity)
    have h' : b*m*(L X+1) ≤ 2*b*m*L X := by
      calc
        _ ≤ b*m*(L X+L X) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hX _)
        _ = _ := by ring
    unfold A
    exact_mod_cast h.le.trans h'
  have ha : ∀ᶠ X in (U : Filter α), |(a X:ℝ)| ≤ A * L X := by
    filter_upwards [hn,hlarge] with X hX hL
    obtain ⟨h₁,h₂⟩ := e396_block_idx_lt (N := N X) (j := 0) hi hr hL
    apply le_trans _ hX
    simp only [a,Int.cast_natCast,Nat.abs_cast,Nat.cast_le]
    simpa only [L,Nat.mul_zero,Nat.zero_add] using (h₁.trans_le h₂).le
  have hf := hnf.reparam hg hb hA ha hn
  have he := G.ready U L _ hl (fun X => (hg X).reparam b (a X)) hf f
  refine he.congr' (Eventually.of_forall ?_)
  intro X
  apply expect_congr rfl
  intro j _
  simp only [a,L,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul]
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.product_law (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (D : ℕ) [NeZero D] (f : C(E396Unit × ZMod D × G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 n ∈ range (N X),
      f (e396_unitPoint n (N X),(n:ZMod D),G.proj (g X n))) (U : Filter α)
      (𝓝 (G.productAvg D f)) := by
  have := G.instCompact
  let F := fun (X : α) (n : ℕ) => f (e396_unitPoint n (N X),(n:ZMod D),G.proj (g X n))
  let K := fun (m i r : ℕ) => G.haar (G.productSlice D f (e396_unitPoint i m) r)
  have hk : Tendsto (fun m => 𝔼 i ∈ range m, 𝔼 r ∈ range D, K m i r)
      atTop (𝓝 (G.productAvg D f)) := by
    refine (e396_unitAvg_riemann (G.productFiber D f)).congr' (Eventually.of_forall ?_)
    intro m
    apply expect_congr rfl
    intro i _
    rw [G.productFiber_apply,← e396_product_zmod_expect]
  apply e396_product_limit (f:=F) hN (NeZero.pos D) (norm_nonneg f)
    (fun X n => f.norm_coe_le_norm _) K hk
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.curry.continuous) _ (half_pos hε)
  have ht : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
  intro i hi r hr
  have hi' := mem_range.mp hi
  have hr' := mem_range.mp hr
  let k := G.productSlice D f (e396_unitPoint i m) (r:ZMod D)
  have hap := hnf.product_ap hN hg hi' hr' k
  filter_upwards [hN.eventually (eventually_ge_atTop (m*(D*m))),
    Metric.tendsto_nhds.mp hap _ (half_pos hε)] with X hX hap'
  let L := N X / (D*m)
  let n := fun j => D*j+(D*(i*L)+r)
  have hL : 0 < L := Nat.div_pos
    ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hi')).trans hX)
    (Nat.mul_pos (NeZero.pos D) (Nat.zero_lt_of_lt hi'))
  have hb : |(𝔼 j ∈ range L, F X (n j)) -
      𝔼 j ∈ range L, k (G.proj (g X (n j)))| ≤ ε/2 := by
    rw [← expect_sub_distrib]
    apply (abs_expect_le _ _).trans
    apply expect_le (nonempty_range_iff.mpr hL.ne')
    intro j hj
    have hmod : (n j : ZMod D) = (r:ZMod D) := by
      simp [n]
    have hclose := hu ((e396_block_unit_close hi' hr' (mem_range.mp hj) hX).trans_lt hm)
    rw [dist_eq_norm] at hclose
    change |f (e396_unitPoint (n j) (N X),(n j:ZMod D),G.proj (g X (n j))) -
      f (e396_unitPoint i m,(r:ZMod D),G.proj (g X (n j)))| ≤ _
    rw [hmod]
    exact ((f.curry (e396_unitPoint (n j) (N X)) - f.curry (e396_unitPoint i m)).norm_coe_le_norm
      ((r:ZMod D),G.proj (g X (n j)))).trans hclose.le
  rw [Real.dist_eq] at hap'
  exact (abs_sub_le _ _ _).trans ((add_le_add hb hap'.le).trans_eq (add_halves ε))
end
end

                 
section
open Finset Filter Topology
open scoped BigOperators

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {α : Type*}
    {U : Ultrafilter α} {N D : α → ℕ} {g h v : α → ℝ → ι → ℝ}
    {R β : ℝ} {a b c : α → ℝ} {d : α → ℤ} {q : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixed_law_of_noFlat
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (hf : ∃ T : α → ℕ, Tendsto T (U : Filter α) atTop ∧ ∀ M : α → ℕ,
      T ≤ᶠ[(U : Filter α)] M → G.NoFlat U M (fun X t => G.mul (h X (t/M X)) (v X t)))
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (K : ℕ) [NeZero K] (hK : ∀ᶠ X in (U : Filter α), K ∣ D X)
    (f : C(E396Unit × ZMod K × G.Space,ℝ)) :
    Tendsto (fun X => G.mixedAvg K (D X) (h X) (v X) (hh X).continuous f)
      (U : Filter α) (𝓝 (G.productAvg K f)) := by
  obtain ⟨T,hT,ht⟩ := hf
  let F (X : α) := G.mixedSlice K (h X) (v X) (hh X).continuous f
  apply e396_mixed_limit (T:=T) F hD
  · filter_upwards [hper,hK] with X hp hk
    exact G.mixedSlice_period K (D X) (h X) (v X) (hh X).continuous f hk hp
  intro M hM
  have hs (X : α) : G.Seq (fun t => G.mul (h X (t/M X)) (v X t)) := by
    simpa using (hh X).mixed_sample (hv X) 0 1 0 1 (M X)
  refine ((ht M hM).product_law (tendsto_atTop_mono' _ hM hT) hs K f).congr'
    (Eventually.of_forall ?_)
  intro X
  apply expect_congr rfl
  intro n hn
  unfold F
  rw [G.mixedSlice_apply,e396_unitPoint_val (mem_range.mp hn)]


variable [DecidableEq ι]

                                                                    
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.mixed_law (hf : G.Strong U N g)
    (hN : Tendsto N (U : Filter α) atTop)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (he : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X (c X+(d X:ℝ)*t)))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (K : ℕ) [NeZero K] (hK : ∀ᶠ X in (U : Filter α), K ∣ D X)
    (f : C(E396Unit × ZMod K × G.Space,ℝ)) :
    Tendsto (fun X => G.mixedAvg K (D X) (h X) (v X) (hh X).continuous f)
      (U : Filter α) (𝓝 (G.productAvg K f)) := by
  obtain ⟨T,hT,ht⟩ := hf.mixed hN hh hv he hb (β:=1) one_ne_zero (q:=1) zero_lt_one
  refine E396Nil.mixed_law_of_noFlat hh hv ⟨T,hT,?_⟩ hD hper K hK f
  intro M hM
  simpa using (ht M hM 0 0).noFlat
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.of_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n| ≤ B) :
    E396Bound U N f := ⟨B,hB,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.const (U : Ultrafilter α) (N : α → ℕ) (c : ℝ) :
    E396Bound U N (fun _ _ => c) :=
  ⟨|c|,abs_nonneg _,Eventually.of_forall fun _ _ _ => le_rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.zero (U : Ultrafilter α) (N : α → ℕ) : E396Bound U N 0 :=
  E396Bound.const U N 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.one (U : Ultrafilter α) (N : α → ℕ) : E396Bound U N 1 :=
  E396Bound.const U N 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.add (hf : E396Bound U N f) (hg : E396Bound U N g) :
    E396Bound U N (f + g) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hf,hg] with X hf hg n hn
  exact (abs_add_le _ _).trans (add_le_add (hf n hn) (hg n hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.sub (hf : E396Bound U N f) (hg : E396Bound U N g) :
    E396Bound U N (f - g) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  filter_upwards [hf,hg] with X hf hg n hn
  exact (abs_sub _ _).trans (add_le_add (hf n hn) (hg n hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.neg (hf : E396Bound U N f) : E396Bound U N (-f) := by
  simpa only [zero_sub] using (E396Bound.zero U N).sub hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.mul (hf : E396Bound U N f) (hg : E396Bound U N g) :
    E396Bound U N (f * g) := by
  obtain ⟨B,hB,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  filter_upwards [hf,hg] with X hf hg n hn
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact mul_le_mul (hf n hn) (hg n hn) (abs_nonneg _) hB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Bound.smul (hf : E396Bound U N f) (c : ℝ) : E396Bound U N (c • f) :=
  (E396Bound.const U N c).mul hf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.bound (hc : E396Close U N f k) (hk : E396Bound U N k) :
    E396Bound U N f := by
  obtain ⟨C,hC,hk⟩ := hk
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [hc 1 zero_lt_one,hk] with X he hk n hn
  calc
    |f X n| = |f X n - k X n + k X n| := by rw [sub_add_cancel]
    _ ≤ 1+C := (abs_add_le _ _).trans (add_le_add (he n hn) (hk n hn))

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {a : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.eval_bounded (p : G.Plot) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ) (b : ℝ → ι → ℝ) (n : ℕ), |p.eval m b n| ≤ B := by
  have := G.instCompact
  have : NeZero p.D := ⟨p.pos.ne'⟩
  refine ⟨‖p.obs‖,norm_nonneg _,fun m b n => ?_⟩
  rw [← Real.norm_eq_abs]
  exact p.obs.norm_coe_le_norm _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.bound (p : G.Plot) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) : E396Bound U N (fun X => p.eval (N X) (g X)) := by
  obtain ⟨B,hB,h⟩ := p.eval_bounded
  exact ⟨B,hB,Eventually.of_forall fun X n _ => h _ _ _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.bound (hv : G.View U N a f) : E396Bound U N f := by
  obtain ⟨p,hp⟩ := hv
  exact hp.bound (p.bound _ _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.bound (hs : G.Sees U N a f) : E396Bound U N f := by
  obtain ⟨d,hd,h⟩ := hs
  exact h.bound
end
end

              
section
open Filter Function Finset Topology
noncomputable section

variable {ι : Type} {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.move (p : G.Plot) (z : ι → ℝ) : G.Plot where
  D := p.D
  pos := p.pos
  obs := ⟨fun y => p.obs (y.1,y.2.1,G.act z y.2.2),
    p.obs.continuous.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk ((G.continuous_act_left z).comp
        (continuous_snd.comp continuous_snd))))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.move_obs (p : G.Plot) (z : ι → ℝ) (t : E396Unit) (b : ZMod p.D)
    (x : G.Space) : (p.move z).obs (t,b,x) = p.obs (t,b,G.act z x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.move_eval (p : G.Plot) (z : ι → ℝ) (N : ℕ) (g : ℝ → ι → ℝ) (n : ℕ) :
    (p.move z).eval N g n = p.obs (e396_unitPoint n N,n,G.act z (G.proj (g n))) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.move_zero (p : G.Plot) (N : ℕ) (g : ℝ → ι → ℝ) :
    (p.move 0).eval N g = p.eval N g := by
  funext n
  rw [move_eval,G.act_zero]
  rfl
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α}
    {N : α → ℕ} {g : α → ℝ → ι → ℝ}

                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.synchronize (p : G.Plot) {D : ℕ} (h : p.D ∣ D) :
    C(E396Unit × ZMod D × G.Space,ℝ) where
  toFun x := p.obs (x.1,ZMod.castHom h (ZMod p.D) x.2.1,x.2.2)
  continuous_toFun := by
    have hc : Continuous (ZMod.castHom h (ZMod p.D)) := continuous_of_discreteTopology
    exact p.obs.continuous.comp (continuous_fst.prodMk
      ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.synchronize_eval (p : G.Plot) {D : ℕ} (h : p.D ∣ D)
    (M : ℕ) (u : ℝ → ι → ℝ) (n : ℕ) :
    p.synchronize h (e396_unitPoint n M,(n:ZMod D),G.proj (u n)) = p.eval M u n := by
  change p.obs (_,ZMod.castHom h (ZMod p.D) (n : ZMod D),_) = _
  rw [map_natCast]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.synchronize_move (p : G.Plot) {D : ℕ} (h : p.D ∣ D)
    (a : ι → ℝ) (t : E396Unit) (r : ZMod D) (x : G.Space) :
    (p.move a).synchronize (D:=D) h (t,r,x) = p.synchronize h (t,r,G.act a x) := rfl

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.inner_avg (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (p q : G.Plot)
    {D : ℕ} [NeZero D] (hp : p.D ∣ D) (hq : q.D ∣ D) :
    E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (g X)) =
      G.productAvg D (p.synchronize hp * q.synchronize hq) := by
  unfold E396Inner
  exact Tendsto.limUnder_eq
    ((hnf.product_law hN hg D (p.synchronize hp * q.synchronize hq)).congr'
      (Eventually.of_forall fun X => expect_congr rfl fun n _ => by
        rw [ContinuousMap.mul_apply,p.synchronize_eval,q.synchronize_eval]))

                                                                     
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.inner_move (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (p q : G.Plot) (v : ι → ℝ) :
    E396Inner U N (fun X => (p.move v).eval (N X) (g X))
      (fun X => (q.move v).eval (N X) (g X)) =
    E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (g X)) := by
  let D := p.D * q.D
  have hp : p.D ∣ D := dvd_mul_right _ _
  have hq : q.D ∣ D := dvd_mul_left _ _
  have : NeZero D := ⟨(Nat.mul_pos p.pos q.pos).ne'⟩
  rw [hnf.inner_avg hN hg (p.move v) (q.move v) hp hq,hnf.inner_avg hN hg p q hp hq]
  exact G.productAvg_act D _ _ (fun _ _ => ⟨v,fun _ => rfl⟩)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.inner_swap (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (p q : G.Plot) (v : ι → ℝ) :
    E396Inner U N (fun X => (p.move v).eval (N X) (g X)) (fun X => q.eval (N X) (g X)) =
    E396Inner U N (fun X => p.eval (N X) (g X))
      (fun X => (q.move (G.inv v)).eval (N X) (g X)) := by
  have he (X : α) : ((q.move (G.inv v)).move v).eval (N X) (g X) = q.eval (N X) (g X) := by
    funext n
    change q.obs (e396_unitPoint n (N X),n,G.act (G.inv v) (G.act v (G.proj (g X n)))) = _
    rw [← G.act_mul,G.inv_mul,G.act_zero]
    rfl
  simpa only [he] using hnf.inner_move hN hg p (q.move (G.inv v)) v
end
end

                
section
open Filter

noncomputable section

variable {α : Type*} {ι : Type} {G : E396Nil ι} {U : Ultrafilter α} {N : α → ℕ}
    {a : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.limit_test [Fintype ι] (h : G.Smooth U N a)
    {V : Type} [NormedAddCommGroup V] (F : C(G.Space,V)) :
    ∃ f : ℝ → ι → ℝ, G.Seq f ∧ ∀ R ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α),
      ∀ t : ℝ, |t| ≤ R → ∀ x : G.Space,
        ‖F (G.act (a X ((N X:ℝ)*t)) x) - F (G.act (f t) x)‖ ≤ ε := by
  let : CompactSpace G.Space := G.instCompact
  obtain ⟨f,hf,he⟩ := h.limit
  refine ⟨f,hf,?_⟩
  intro R ε hε
  let Q : C((ι → ℝ) × G.Space,V) := ⟨_,F.continuous.comp G.continuous_act⟩
  have hc := (isCompact_Icc (a:=-R) (b:=R)).image hf.continuous
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_uniformity_dist.mp
    (hc.uniformContinuousAt_of_continuousAt Q.curry (fun _ _ => Q.curry.continuous.continuousAt)
      (Metric.dist_mem_uniformity hε))
  filter_upwards [he R (δ/2) (half_pos hδ)] with X hx t ht x
  let y := a X ((N X:ℝ)*t)
  have hy : dist (f t) y < δ := by
    rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hδ]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (hx t ht i).trans_lt (half_lt_self hδ)
  have hq : dist (Q.curry (f t)) (Q.curry y) < ε := hu hy ⟨t,abs_le.mp ht,rfl⟩
  rw [dist_comm,dist_eq_norm] at hq
  exact (ContinuousMap.norm_coe_le_norm (Q.curry y - Q.curry (f t)) x).trans hq.le
end
end

                
section
open Filter Function Finset Topology
section

variable {α : Type*} {ι κ : Type} [Fintype ι]
    {G : E396Nil ι} {U : Ultrafilter α} {N : α → ℕ}
    {l : α → ℝ → ι → ℝ}

                                                                          
                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.plot (hl : G.Smooth U N l) (p : G.Plot) :
    ∃ F : ℝ → ι → ℝ, G.Seq F ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α),
      ∀ n : ℕ, n < N X → ∀ b : ZMod p.D, ∀ x : G.Space,
        let t := e396_unitPoint n (N X)
        |p.obs (t,b,G.act (l X n) x) - p.obs (t,b,G.act (F t) x)| ≤ ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let Q : C(G.Space,C(E396Unit × ZMod p.D,ℝ)) :=
    ContinuousMap.curry (show C(G.Space × (E396Unit × ZMod p.D),ℝ) from
      ⟨fun y => p.obs (y.2.1,y.2.2,y.1), p.obs.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk
          continuous_fst))⟩)
  obtain ⟨F,hF,he⟩ := hl.limit_test Q
  refine ⟨F,hF,?_⟩
  intro ε hε
  filter_upwards [he 1 ε hε] with X he n hn b x
  let t := e396_unitPoint n (N X)
  have ht : |(t:ℝ)| ≤ 1 := by rw [abs_of_nonneg t.property.1]; exact t.property.2
  have he' := he t ht x
  have hN : (N X:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  have hn' : (N X:ℝ)*t = n := by
    rw [show (t:ℝ) = n / (N X:ℝ) from e396_unitPoint_val hn,mul_div_cancel₀ _ hN]
  rw [hn'] at he'
  have hh := ((Q (G.act (l X n) x) - Q (G.act (F t) x)).norm_coe_le_norm (t,b)).trans he'
  rw [Real.norm_eq_abs] at hh
  exact hh

end
end

           
section
                                                                             
                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Monom {ι : Type} (w : ι → ℕ) (k : ℕ) :=
  {u : (Σ l : Fin (k+1), Fin (l.val+1) → ι) // ((List.ofFn u.2).map w).sum ≤ k}

variable {ι : Type} {w : ι → ℕ} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Monom.word (m : E396Monom w k) : List ι := List.ofFn m.1.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Monom.wt (m : E396Monom w k) : ℕ := (m.word.map w).sum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Monom.valQ (m : E396Monom w k) (x : ι → ℚ) : ℚ := (m.word.map x).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Monom.valR (m : E396Monom w k) (x : ι → ℝ) : ℝ := (m.word.map x).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.le (m : E396Monom w k) : m.wt ≤ k := m.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.word_ne (m : E396Monom w k) : m.word ≠ [] :=
  fun h => Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.length_le (hw : ∀ i, 0 < w i) (l : List ι) :
    l.length ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := hw i
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.pos (m : E396Monom w k) (hw : ∀ i, 0 < w i) : 0 < m.wt :=
  lt_of_lt_of_le (List.length_pos_iff.mpr m.word_ne) (E396Monom.length_le hw m.word)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.cast_valQ (m : E396Monom w k) (x : ι → ℚ) :
    (m.valQ x : ℝ) = m.valR (fun i => (x i : ℝ)) := by
  unfold valQ valR
  change (Rat.castHom ℝ) (m.word.map x).prod = _
  rw [map_list_prod,List.map_map]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valQ_zero (m : E396Monom w k) : m.valQ 0 = 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ m.word_ne
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valR_zero (m : E396Monom w k) : m.valR 0 = 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ m.word_ne
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i,hi,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.word_inj : Function.Injective (@E396Monom.word ι w k) := by
  rintro ⟨⟨⟨a,ha⟩,f⟩,hf⟩ ⟨⟨⟨b,hb⟩,g⟩,hg⟩ h
  change List.ofFn f = List.ofFn g at h
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  have hab : a = b := Nat.succ.inj he
  subst b
  have hfg := List.ofFn_injective h
  subst g
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.exists_word (hw : ∀ i, 0 < w i) {l : List ι} (hn : l ≠ [])
    (h : (l.map w).sum ≤ k) : ∃ m : E396Monom w k, m.word = l := by
  have hl := (E396Monom.length_le hw l).trans h
  cases l with
  | nil => contradiction
  | cons i l =>
    simp only [List.length_cons] at hl
    let u : Σ j : Fin (k+1), Fin (j.val+1) → ι := ⟨⟨l.length,by omega⟩,(i::l).get⟩
    have hu : List.ofFn u.2 = i :: l := List.ofFn_get _
    exact ⟨⟨u,by rw [hu]; exact h⟩,hu⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Monom.single (hb : ∀ i, w i ≤ k) (i : ι) : E396Monom w k :=
  ⟨⟨⟨0,Nat.succ_pos k⟩,fun _ => i⟩, by simpa [List.ofFn_succ] using hb i⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.word_single (hb : ∀ i, w i ≤ k) (i : ι) :
    (E396Monom.single hb i).word = [i] := by
  simp [E396Monom.word,E396Monom.single,List.ofFn_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.wt_single (hb : ∀ i, w i ≤ k) (i : ι) :
    (E396Monom.single hb i).wt = w i := by
  simp [wt,word_single]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valQ_single (hb : ∀ i, w i ≤ k) (i : ι) (x : ι → ℚ) :
    (E396Monom.single hb i).valQ x = x i := by
  simp [valQ,word_single]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valR_single (hb : ∀ i, w i ≤ k) (i : ι) (x : ι → ℝ) :
    (E396Monom.single hb i).valR x = x i := by
  simp [valR,word_single]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Monom.cons (hw : ∀ i, 0 < w i) (i : ι) (m : E396Monom w k)
    (h : w i + m.wt ≤ k) : E396Monom w k :=
  (E396Monom.exists_word hw (l:=i::m.word) (List.cons_ne_nil _ _) h).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.word_cons (hw : ∀ i, 0 < w i) (i : ι) (m : E396Monom w k)
    (h : w i + m.wt ≤ k) : (E396Monom.cons hw i m h).word = i :: m.word :=
  (E396Monom.exists_word hw (l:=i::m.word) (List.cons_ne_nil _ _) h).choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.wt_cons (hw : ∀ i, 0 < w i) (i : ι) (m : E396Monom w k)
    (h : w i + m.wt ≤ k) : (E396Monom.cons hw i m h).wt = w i + m.wt := by
  simp [wt,word_cons]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valQ_cons (hw : ∀ i, 0 < w i) (i : ι) (m : E396Monom w k)
    (h : w i + m.wt ≤ k) (x : ι → ℚ) : (E396Monom.cons hw i m h).valQ x = x i * m.valQ x := by
  simp [valQ,word_cons]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valR_cons (hw : ∀ i, 0 < w i) (i : ι) (m : E396Monom w k)
    (h : w i + m.wt ≤ k) (x : ι → ℝ) : (E396Monom.cons hw i m h).valR x = x i * m.valR x := by
  simp [valR,word_cons]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.induction (hw : ∀ i, 0 < w i) (hb : ∀ i, w i ≤ k)
    {P : E396Monom w k → Prop} (hSingle : ∀ i, P (E396Monom.single hb i))
    (hCons : ∀ i m h, P m → P (E396Monom.cons hw i m h)) (m : E396Monom w k) : P m := by
  suffices hh : ∀ l : List ι, ∀ n : E396Monom w k, n.word = l → P n from hh _ _ rfl
  intro l
  induction l with
  | nil => exact fun n hn => (n.word_ne hn).elim
  | cons i l ih =>
    intro n hn
    by_cases hl : l = []
    · subst l
      rw [E396Monom.word_inj (hn.trans (E396Monom.word_single hb i).symm)]
      exact hSingle i
    have hw' := n.le
    rw [wt,hn,List.map_cons,List.sum_cons] at hw'
    obtain ⟨a,ha⟩ := E396Monom.exists_word hw hl (k:=k) (by omega)
    have h : w i + a.wt ≤ k := by rwa [wt,ha]
    rw [E396Monom.word_inj (show n.word = (E396Monom.cons hw i a h).word from by
      rw [hn,word_cons,ha])]
    exact hCons i a h (ih a ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.poly (m : E396Monom w k) {rat : Bool} :
    E396WPoly rat w m.wt m.valR := by
  suffices hh : ∀ l : List ι, E396WPoly rat w (l.map w).sum (fun x => (l.map x).prod) from
    hh m.word
  intro l
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,List.prod_nil]; exact .one
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact .mul (.var i) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Monom.order [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    LinearOrder (E396Monom w k) :=
  LinearOrder.lift' (fun m : E396Monom w k => toLex (m.wt,Fintype.equivFin _ m)) (by
    intro x y h
    exact (Fintype.equivFin _).injective (congrArg (fun z => (ofLex z).2) h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.wt_mono [Fintype ι] (w : ι → ℕ) (k : ℕ) :
    letI := E396Monom.order w k
    Monotone (@E396Monom.wt ι w k) := by
  letI := E396Monom.order w k
  intro x y h
  change toLex (x.wt,Fintype.equivFin _ x) ≤ toLex (y.wt,Fintype.equivFin _ y) at h
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt (fun he => le_of_eq he.1)
end

                 
section
open Finset

variable {ι κ : Type} {w : ι → ℕ} {v : κ → ℕ} {k d : ℕ}

                                                                           
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.word_terms {f : (κ ⊕ ι → ℝ) → ℝ} (hf : E396RPoly (Sum.elim v w) d f) :
    ∃ (I : Type) (_ : Fintype I) (l : I → List ι) (c : I → (κ → ℝ) → ℝ),
      (∀ i, ((l i).map w).sum ≤ d ∧ E396RPoly v (d - ((l i).map w).sum) (c i)) ∧
      ∀ a x, f (Sum.elim a x) = ∑ i, c i a * ((l i).map x).prod := by
  induction hf with
  | const r hr =>
    refine ⟨Unit,inferInstance,fun _ => [],fun _ _ => r,fun _ => ⟨le_rfl, .const r hr⟩,?_⟩
    simp
  | var i =>
    cases i with
    | inl i =>
      refine ⟨Unit,inferInstance,fun _ => [],fun _ a => a i,fun _ =>
        ⟨Nat.zero_le _,.var i⟩,?_⟩
      simp
    | inr i =>
      refine ⟨Unit,inferInstance,fun _ => [i],fun _ _ => 1,fun _ => ⟨?_,.one⟩,?_⟩ <;> simp
  | add _ _ h₁ h₂ =>
    obtain ⟨I,hI,l,c,hl,hc⟩ := h₁
    obtain ⟨J,hJ,m,b,hm,hb⟩ := h₂
    refine ⟨I ⊕ J,inferInstance,Sum.elim l m,Sum.elim c b,?_,?_⟩
    · rintro (i|j)
      · exact hl i
      · exact hm j
    intro a x
    dsimp only
    rw [hc,hb,Fintype.sum_sum_type]
    rfl
  | @mul d e f g _ _ h₁ h₂ =>
    obtain ⟨I,hI,l,c,hl,hc⟩ := h₁
    obtain ⟨J,hJ,m,b,hm,hb⟩ := h₂
    refine ⟨I × J,inferInstance,fun ij => l ij.1 ++ m ij.2,
      fun ij a => c ij.1 a * b ij.2 a,?_,?_⟩
    · rintro ⟨i,j⟩
      simp only [List.map_append,List.sum_append]
      obtain ⟨hi,hp⟩ := hl i
      obtain ⟨hj,hq⟩ := hm j
      exact ⟨Nat.add_le_add hi hj,(hp.mul hq).mono (by omega)⟩
    intro a x
    dsimp only
    rw [hc,hb,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [List.map_append,List.prod_append,mul_mul_mul_comm]
  | mono _ h ih =>
    obtain ⟨I,hI,l,c,hl,hc⟩ := ih
    exact ⟨I,hI,l,c,fun i => ⟨(hl i).1.trans h,
      (hl i).2.mono (Nat.sub_le_sub_right h _)⟩,hc⟩

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.monom_param {f : (κ ⊕ ι → ℝ) → ℝ}
    (hf : E396RPoly (Sum.elim v w) d f) (hw : ∀ i, 0 < w i) (hd : d ≤ k) :
    ∃ c : E396Monom w k → (κ → ℝ) → ℝ,
      (∀ m, E396RPoly v (d - m.wt) (c m)) ∧ (∀ m, d < m.wt → c m = 0) ∧
      ∀ a x, f (Sum.elim a x) = f (Sum.elim a 0) + ∑ m, c m a * m.valR x := by
  classical
  obtain ⟨I,hI,l,c,hl,hc⟩ := hf.word_terms
  let t (m : E396Monom w k) (i : I) := if m.word = l i then c i else 0
  refine ⟨fun m a => ∑ i, t m i a,?_,?_,?_⟩
  · intro m
    apply E396WPoly.sum _ (t m)
    intro i _
    unfold t
    split
    · next h =>
      rw [E396Monom.wt,h]
      exact (hl i).2
    exact .zero
  · intro m hm
    funext a
    refine sum_eq_zero fun i _ => ?_
    have hn : m.word ≠ l i := by
      intro he
      rw [E396Monom.wt,he] at hm
      exact (hl i).1.not_gt hm
    simp [t,hn]
  intro a x
  rw [hc,hc]
  simp only [sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun m i => t m i a * m.valR x),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hn : l i = []
  · simp [hn,t,E396Monom.word_ne]
  obtain ⟨m,hm⟩ := E396Monom.exists_word hw hn ((hl i).1.trans hd)
  rw [sum_eq_single m]
  · have hz : ((l i).map (0 : ι → ℝ)).prod = 0 := by
      rw [← hm]
      exact m.valR_zero
    simp [t,hm,hz,E396Monom.valR]
  · intro n _ hne
    have hh : n.word ≠ l i := fun he => hne (E396Monom.word_inj (he.trans hm.symm))
    simp [t,hh]
  · simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.monom {f : (ι → ℝ) → ℝ} (hf : E396RPoly w d f) (hw : ∀ i, 0 < w i)
    (hd : d ≤ k) : ∃ c : E396Monom w k → ℚ,
      (∀ m, d < m.wt → c m = 0) ∧ ∀ x, f x = f 0 + ∑ m, (c m : ℝ) * m.valR x := by
  have hp : E396RPoly (Sum.elim (fun _ : Unit => 1) w) d
      (fun z => f (fun i => z (.inr i))) :=
    hf.comp (v:=Sum.elim (fun _ : Unit => 1) w) (p:=fun z i => z (Sum.inr i))
      fun i => .var (Sum.inr i)
  obtain ⟨c,hc,hs,he⟩ := hp.monom_param hw hd
  have hr (m : E396Monom w k) : ∃ q : ℚ, (q:ℝ) = c m 0 := by
    obtain ⟨K,hK,h⟩ := (hc m).den
    exact (h 1 0 (fun _ => e396_clear.zero _)).rational (by positivity)
  choose q hq using hr
  refine ⟨q,?_,fun x => ?_⟩
  · intro m hm
    exact Rat.cast_injective (α:=ℝ) (by simp [hq,hs m hm])
  simpa only [hq,Sum.elim_inr] using he 0 x
end

                    
section
open Finset

variable {ι κ : Type} {w : ι → ℕ} {v : κ → ℕ} {k : ℕ}

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.dilate_pos (m : E396Monom w k) {j : ι → ℕ} (hj : ∀ i, 0 < j i) :
    0 < (m.word.map j).sum :=
  lt_of_lt_of_le (List.length_pos_iff.mpr m.word_ne) (E396Monom.length_le hj m.word)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.dilate_le (m : E396Monom w k) {j : ι → ℕ} (hj : ∀ i, j i ≤ w i) :
    (m.word.map j).sum ≤ m.wt := by
  suffices hh : ∀ l : List ι, (l.map j).sum ≤ (l.map w).sum from hh m.word
  intro l
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact Nat.add_le_add (hj i) ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.word_dilate {R : Type} [CommMonoid R] (l : List ι) (j : ι → ℕ)
    (ρ : R) (x : ι → R) :
    (l.map (fun i => ρ^(j i) * x i)).prod = ρ^(l.map j).sum * (l.map x).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]
    rw [mul_mul_mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valQ_dilate (m : E396Monom w k) (j : ι → ℕ) (ρ : ℚ) (x : ι → ℚ) :
    m.valQ (fun i => ρ^(j i) * x i) = ρ^(m.word.map j).sum * m.valQ x :=
  E396Monom.word_dilate m.word j ρ x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Monom.valR_dilate (m : E396Monom w k) (j : ι → ℕ) (ρ : ℝ) (x : ι → ℝ) :
    m.valR (fun i => ρ^(j i) * x i) = ρ^(m.word.map j).sum * m.valR x :=
  E396Monom.word_dilate m.word j ρ x

                                                                
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.monom_translate [Fintype ι] {f : (κ ⊕ ι → ℝ) → ℝ}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (m : E396Monom w k)
    (hf : E396RPoly (Sum.elim v w) m.wt f)
    (hzero : ∀ x, f (Sum.elim 0 x) = m.valR x) :
    ∃ c : E396Monom w k → (κ → ℝ) → ℝ,
      (∀ n, E396RPoly v (m.wt - n.wt) (c n)) ∧ (∀ n, m.wt ≤ n.wt → c n = 0) ∧
      ∀ a x, f (Sum.elim a x) = f (Sum.elim a 0) + m.valR x + ∑ n, c n a * n.valR x := by
  obtain ⟨c,hc,_,he⟩ := hf.monom_param hw m.le
  refine ⟨fun n a => c n a - c n 0,fun n => (hc n).sub ((hc n).comp E396WMap.zero),?_,?_⟩
  · intro n hn
    funext a
    have hh := (hc n).agree a 0 fun i hi => by
      have := hv i
      omega
    exact sub_eq_zero.mpr hh
  intro a x
  have hh := he 0 x
  rw [hzero,hzero,m.valR_zero,zero_add] at hh
  rw [he a x,hh]
  simp only [sub_mul,sum_sub_distrib]
  ring
end

                  
section
open Polynomial Finset
noncomputable section

variable {ι N : Type} [Group N] (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.RJSlot := Σ i : ι, Fin (G.w i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slotW (a : G.RJSlot) := G.w a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slotT (a : G.RJSlot) := a.2.val + 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.RJIndex (k : ℕ) := E396Monom G.slotW k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slotW_pos (a : G.RJSlot) : 0 < G.slotW a := G.pos a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slotW_le {k : ℕ} (h : ∀ i, G.w i ≤ k) (a : G.RJSlot) :
    G.slotW a ≤ k := h a.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slotT_pos (a : G.RJSlot) : 0 < G.slotT a := Nat.succ_pos _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slotT_le (a : G.RJSlot) : G.slotT a ≤ G.slotW a := a.2.isLt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rjTime {k : ℕ} (m : G.RJIndex k) := (m.word.map G.slotT).sum

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjTime_bounds {k : ℕ} (m : G.RJIndex k) :
    1 ≤ G.rjTime m ∧ G.rjTime m ≤ k :=
  ⟨m.dilate_pos G.slotT_pos,(m.dilate_le G.slotT_le).trans m.le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.posRead (x : E396JetIdx G.w → ℝ) (a : G.RJSlot) : ℝ :=
  x ⟨a.1,a.2.succ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.posEmbed (x : G.RJSlot → ℝ) (j : E396JetIdx G.w) : ℝ :=
  Fin.cases 0 (fun a => x ⟨j.1,a⟩) j.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.posRead_poly :
    E396WMap true (e396_jet_w G.w) G.slotW G.posRead :=
  fun a => E396WPoly.var (w:=e396_jet_w G.w) ⟨a.1,a.2.succ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.posEmbed_poly :
    E396WMap true G.slotW (e396_jet_w G.w) G.posEmbed := by
  rintro ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j
  · simp only [posEmbed,Fin.cases_zero]
    exact .zero
  · simp only [posEmbed,Fin.cases_succ]
    exact E396WPoly.var (w:=G.slotW) ⟨i,u⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.read_embed (x : G.RJSlot → ℝ) : G.posRead (G.posEmbed x) = x := by
  funext a
  simp [posRead,posEmbed]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.embed_zero : G.posEmbed 0 = 0 := by
  funext j
  rcases j with ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j <;> simp [posEmbed]

variable {G} (R : G.RJets N) {k p : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.top (z : N) (a : G.RJSlot) : ℚ := (R.coord z a.1).coeff (G.slotT a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.top_one : R.top 1 = 0 := by
  funext a
  simp [top,R.coord_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.read_jet (z : N) : G.posRead (R.jet z) = fun a => (R.top z a:ℝ) :=
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.embed_jet {z : N} (hz : R.clip z = 1) :
    G.posEmbed (fun a => (R.top z a:ℝ)) = R.jet z := by
  funext j
  rcases j with ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j
  · have h := congrFun ((R.clip_iff z).mp hz) i
    simp only [curve,e396RJCurve,Pi.zero_apply] at h
    simpa only [posEmbed,Fin.cases_zero,jet,Fin.val_zero,coeff_zero_eq_eval_zero] using h.symm
  · simp only [posEmbed,Fin.cases_succ]
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.top_sep {x y : N} (hx : R.clip x = 1) (hy : R.clip y = 1)
    (h : R.top x = R.top y) : x = y := by
  apply R.jet_inj
  rw [← R.embed_jet hx,← R.embed_jet hy,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.top_full (x : G.RJSlot → ℚ) :
    ∃ z, R.clip z = 1 ∧ R.top z = x := by
  let y (j : E396JetIdx G.w) : ℚ := Fin.cases 0 (fun a => x ⟨j.1,a⟩) j.2
  obtain ⟨z,hz⟩ := R.jet_full y
  refine ⟨z,(R.clip_iff z).mpr ?_,?_⟩
  · funext i
    have h := congrFun hz ⟨i,0⟩
    simp only [jet,Fin.val_zero,coeff_zero_eq_eval_zero,y,Fin.cases_zero,Rat.cast_zero] at h
    exact h
  · funext a
    have h := congrFun hz ⟨a.1,a.2.succ⟩
    simp only [jet,y,Fin.cases_succ] at h
    exact Rat.cast_injective (α:=ℝ) h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.val (k : ℕ) (z : N) (m : G.RJIndex k) := m.valQ (R.top z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.val_cast (z : N) (m : G.RJIndex k) :
    (R.val k z m : ℝ) = m.valR (G.posRead (R.jet z)) :=
  m.cast_valQ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.val_sep (hw : ∀ i, G.w i ≤ k) {x y : N} (hx : R.clip x = 1)
    (hy : R.clip y = 1) (h : R.val k x = R.val k y) : x = y := by
  apply R.top_sep hx hy
  funext a
  simpa only [val,E396Monom.valQ_single] using
    congrFun h (E396Monom.single (G.slotW_le hw) a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.val_scale (z : N) (r : ℚ) (m : G.RJIndex k) :
    R.val k (R.scale r z) m = r^(G.rjTime m) * R.val k z m := by
  have he : R.top (R.scale r z) = fun i => r^(G.slotT i) * R.top z i := by
    funext a
    rw [top,R.coeff_scale,mul_comm]
    rfl
  rw [val,he,m.valQ_dilate]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.val_integral (hw : ∀ i, G.w i ≤ k)
    {hp : G.RJGood p} {z : N} (hz : z ∈ R.sub hp false) (m : G.RJIndex k) :
    E396LiftIntegral p (R.val k z m) := by
  have h (a : G.RJSlot) : E396LiftIntegral p (R.top z a) :=
    (R.mem_sub.mp hz a.1).integral _
  unfold val
  refine E396Monom.induction G.slotW_pos (G.slotW_le hw)
    (P:=fun m => E396LiftIntegral p (m.valQ (R.top z))) ?_ ?_ m
  · intro i
    rw [E396Monom.valQ_single]
    exact h i
  · intro i n hn ih
    rw [E396Monom.valQ_cons]
    exact (h i).mul hp.prime ih

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.val_strong (hw : ∀ i, G.w i ≤ k)
    {hp : G.RJGood p} {z : N} (hz : z ∈ R.sub hp true) (m : G.RJIndex k) :
    E396LiftRes p (R.val k z m) 0 := by
  have h (a : G.RJSlot) : E396LiftRes p (R.top z a) 0 :=
    (R.mem_sub.mp hz a.1).strong rfl _ (G.slotT_pos a)
  unfold val
  refine E396Monom.induction G.slotW_pos (G.slotW_le hw)
    (P:=fun m => E396LiftRes p (m.valQ (R.top z)) 0) ?_ ?_ m
  · intro i
    rw [E396Monom.valQ_single]
    exact h i
  · intro i n hn ih
    rw [E396Monom.valQ_cons]
    exact E396LiftRes.mul_left_zero hp.prime (h i) ⟨0,ih⟩
end
end

                 
section
open Finset

variable {ι κ : Type} {v : κ → ℕ} {k : ℕ}

                                                                              
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomHeight [Fintype ι] {f : ι → (κ → ℝ) → ℝ}
    (hf : ∀ i, E396RPoly v k (f i)) (hv : ∀ j, 0 < v j) :
    ∃ K : ℕ, 0 < K ∧ ∀ (D H : ℕ) (x : κ → ℝ), 0 < D → 0 < H →
      (∀ j, e396_clear D (x j)) → (∀ j, |x j| ≤ H) → ∀ i, ∃ z : ℤ,
        (z:ℝ) = (K:ℝ)*D^k*f i x ∧ |z| ≤ (K:ℤ)^2*(D*H)^k := by
  choose A hA hden using fun i => (hf i).den
  choose B hB hsize using fun i => (hf i).arch
  let K := ∏ i, A i * B i
  have hK : 0 < K := prod_pos fun i _ => Nat.mul_pos (hA i) (hB i)
  have hdiv (i : ι) : A i * B i ∣ K := dvd_prod_of_mem _ (mem_univ i)
  refine ⟨K,hK,?_⟩
  intro D H x _ hH hd hs i
  have hu : e396_wden v D x := fun j => (hd j).mono (dvd_pow_self _ (hv j).ne')
  have hw : e396_wsize v H x := fun j => (hs j).trans (by exact_mod_cast Nat.le_self_pow (hv j).ne' H)
  have hz : e396_clear (K * D^k) (f i x) :=
    (hden i D x hu).mono (mul_dvd_mul ((dvd_mul_right _ _).trans (hdiv i)) dvd_rfl)
  have hB' : B i ≤ K := Nat.le_of_dvd hK ((dvd_mul_left _ _).trans (hdiv i))
  have hb : |f i x| ≤ ((K * H^k : ℕ):ℝ) := by
    refine (hsize i H (by exact_mod_cast hH) x hw).trans ?_
    exact_mod_cast Nat.mul_le_mul_right (H^k) hB'
  obtain ⟨z,he,h⟩ := hz.numerator hb
  refine ⟨z,by simpa using he,h.trans_eq ?_⟩
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.monom_integral {f : (κ → ℝ) → ℝ} (hf : E396RPoly v k f) :
    ∃ K : ℕ, ∀ p ≥ K, p.Prime → ∀ x : κ → ℚ, (∀ j, E396LiftIntegral p (x j)) →
      ∃ r : ℚ, (r:ℝ) = f (fun j => (x j:ℝ)) ∧ E396LiftIntegral p r := by
  induction hf with
  | const _ ha =>
    obtain ⟨q,rfl⟩ := ha rfl
    refine ⟨q.den+1,fun p h hp _ _ => ⟨q,rfl,.of_den hp ?_⟩⟩
    exact fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd q.den_pos hd)) h
  | var i => exact ⟨0,fun _ _ _ x hx => ⟨x i,rfl,hx i⟩⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    refine ⟨max A B,?_⟩
    intro p h hp x hx
    obtain ⟨a,ha,hu⟩ := hA p (le_trans (le_max_left _ _) h) hp x hx
    obtain ⟨b,hb,hv⟩ := hB p (le_trans (le_max_right _ _) h) hp x hx
    exact ⟨a+b,by rw [Rat.cast_add,ha,hb],hu.add hp hv⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨A,hA⟩ := h₁
    obtain ⟨B,hB⟩ := h₂
    refine ⟨max A B,?_⟩
    intro p h hp x hx
    obtain ⟨a,ha,hu⟩ := hA p (le_trans (le_max_left _ _) h) hp x hx
    obtain ⟨b,hb,hv⟩ := hB p (le_trans (le_max_right _ _) h) hp x hx
    exact ⟨a*b,by rw [Rat.cast_mul,ha,hb],hu.mul hp hv⟩
  | mono _ _ h => exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MonomIntegral [Fintype ι] {f : ι → (κ → ℝ) → ℝ}
    (hf : ∀ i, E396RPoly v k (f i)) :
    ∃ K : ℕ, ∀ p ≥ K, p.Prime → ∀ x : κ → ℚ, (∀ j, E396LiftIntegral p (x j)) →
      ∀ i, ∃ r : ℚ, (r:ℝ) = f i (fun j => (x j:ℝ)) ∧ E396LiftIntegral p r := by
  choose A hA using fun i => (hf i).monom_integral
  exact ⟨univ.sup A,fun p h hp x hx i => hA i p ((le_sup (mem_univ i)).trans h) hp x hx⟩
end

                   
section
open Finset Polynomial
noncomputable section

variable {ι κ μ N : Type} [Group N] {w : ι → ℕ} {v : μ → ℕ} {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.rjPair {a b : (μ → ℝ) → E396JetIdx w → ℝ}
    (ha : E396WMap true v (e396_jet_w w) a) (hb : E396WMap true v (e396_jet_w w) b) :
    E396WMap true v (e396_jet_w (Sum.elim w w))
      (fun x => e396_jet_pair w (a x) (b x)) := by
  rintro ⟨i|i,j⟩
  · exact ha ⟨i,j⟩
  · exact hb ⟨i,j⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WMap.rjClip {a : (μ → ℝ) → E396JetIdx w → ℝ}
    (ha : E396WMap true v (e396_jet_w w) a) :
    E396WMap true v (e396_jet_w w) (fun x => e396_jet_scale w (a x) 0) := by
  intro i
  exact (ha i).mul (E396WPoly.zero (rat:=true) (w:=v) (d:=0) |>.pow i.2.val |>.mono
    (show 0*i.2.val ≤ 0 by simp))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rjet_curve_zero (w : ι → ℕ) (t : ℝ) : e396_jet_curve w 0 t = 0 := by
  funext i
  simp [e396_jet_curve,e396_jet_expand]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rj_correction_poly (G : E396Nil ι) :
    ∃ C : (E396JetIdx G.w ⊕ G.RJSlot → ℝ) → G.RJSlot → ℝ,
      E396WMap true (Sum.elim (e396_jet_w G.w) G.slotW) G.slotW C ∧
      (∀ x, C (Sum.elim 0 x) = x) ∧
      ∀ {N : Type} [Group N] (R : G.RJets N) (u z : N), R.clip z = 1 →
        C (Sum.elim (R.jet u) (G.posRead (R.jet z))) =
          G.posRead (R.jet (u * z * (R.clip u)⁻¹)) := by
  obtain ⟨M,hM,he⟩ := G.mul_poly.jet
  obtain ⟨I,hI,hi⟩ := G.inv_poly.jet
  let mulJet (x y : E396JetIdx G.w → ℝ) := M (e396_jet_pair G.w x y)
  let right (x : E396JetIdx G.w → ℝ) := I (e396_jet_scale G.w x 0)
  let C := fun a : E396JetIdx G.w ⊕ G.RJSlot → ℝ =>
    mulJet (mulJet (a ∘ Sum.inl) (G.posEmbed (a ∘ Sum.inr))) (right (a ∘ Sum.inl))
  have hc : E396WMap true (Sum.elim (e396_jet_w G.w) G.slotW) (e396_jet_w G.w) C :=
    hM.comp ((hM.comp (E396WMap.fst.rjPair (G.posEmbed_poly.comp .snd))).rjPair
      (hI.comp (E396WMap.fst.rjClip)))
  have em (x y : E396JetIdx G.w → ℝ) (t : ℝ) :
      e396_jet_curve G.w (mulJet x y) t =
        G.mul (e396_jet_curve G.w x t) (e396_jet_curve G.w y t) :=
    funext (he (e396_jet_pair G.w x y) t)
  have er (x : E396JetIdx G.w → ℝ) (t : ℝ) :
      e396_jet_curve G.w (right x) t = G.inv (e396_jet_curve G.w x 0) := by
    have e : e396_jet_curve G.w (right x) t =
        G.inv (e396_jet_curve G.w (e396_jet_scale G.w x 0) t) :=
      funext (hi _ t)
    rw [e,e396_jet_scale_eval,show (0:ℝ)*t = 0 by simp]
  have ez := G.inv_mul 0
  rw [G.mul_zero] at ez
  refine ⟨_,G.posRead_poly.comp hc,?_,?_⟩
  · intro x
    have h : C (Sum.elim 0 x) = G.posEmbed x := by
      apply e396_rjet_curve_ext
      intro t
      change e396_jet_curve G.w (mulJet (mulJet 0 (G.posEmbed x)) (right 0)) t = _
      rw [em,em,er,e396_rjet_curve_zero,e396_rjet_curve_zero,G.zero_mul,ez,G.mul_zero]
    rw [h,G.read_embed]
  intro N _ R u z hz
  have h : C (Sum.elim (R.jet u) (G.posRead (R.jet z))) =
      R.jet (u * z * (R.clip u)⁻¹) := by
    apply e396_rjet_curve_ext
    intro t
    change e396_jet_curve G.w (mulJet (mulJet (R.jet u)
      (G.posEmbed (G.posRead (R.jet z)))) (right (R.jet u))) t = _
    rw [R.read_jet,R.embed_jet hz,em,em,er,R.curve_jet,R.curve_jet,R.curve_jet,
      R.curve_mul,R.curve_mul,R.curve_inv,R.curve_clip]
    rw [← R.curve_jet u 0,Rat.cast_zero]
  rw [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.rj_aut_poly (P : G.RJAlphabet κ) (i : κ) :
    ∃ C : (G.RJSlot → ℝ) → G.RJSlot → ℝ,
      E396WMap true G.slotW G.slotW C ∧ C 0 = 0 ∧
      ∀ {N : Type} [Group N] (R : G.RJets N) (z : N), R.clip z = 1 →
        C (G.posRead (R.jet z)) = G.posRead (R.jet (P.aut R i z)) := by
  obtain ⟨M,hM,he⟩ := (P.hΦ i).jet
  have hh (x t) : e396_jet_curve G.w (M x) t = P.Φ i (e396_jet_curve G.w x t) :=
    funext (he _ t)
  refine ⟨_,G.posRead_poly.comp (hM.comp G.posEmbed_poly),?_,?_⟩
  · have h : M 0 = 0 := by
      apply e396_rjet_curve_ext
      intro t
      rw [hh,e396_rjet_curve_zero]
      exact (P.m i).zero
    rw [G.embed_zero,h]
    rfl
  intro N _ R z hz
  have h : M (R.jet z) = R.jet (P.aut R i z) := by
    apply e396_rjet_curve_ext
    intro t
    rw [hh,R.curve_jet,R.curve_jet,P.curve_aut]
  rw [R.read_jet,R.embed_jet hz,h]
end
end

                  
section
open Finset Matrix
noncomputable section

                                                                 
                                                                    
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJTemplate {ι : Type} [Fintype ι] (G : E396Nil ι) (k : ℕ) where
  r : G.RJIndex k → (E396JetIdx G.w → ℝ) → ℝ
  c : G.RJIndex k → G.RJIndex k → (E396JetIdx G.w → ℝ) → ℝ
  rp : ∀ i, E396RPoly (e396_jet_w G.w) k (r i)
  cp : ∀ i j, E396RPoly (e396_jet_w G.w) k (c i j)
  tri : ∀ i j, i.wt ≤ j.wt → c i j = 0
  formula : ∀ {N : Type} [Group N] (R : G.RJets N) (u z : N), R.clip z = 1 →
    ∀ i, (R.val k (u*z*(R.clip u)⁻¹) i:ℝ) = r i (R.jet u) + (R.val k z i:ℝ) +
      ∑ j, c i j (R.jet u) * (R.val k z j:ℝ)

variable {ι N : Type} [Fintype ι] [Group N] {G : E396Nil ι} {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.template_exists (G : E396Nil ι) (k : ℕ) : Nonempty (G.RJTemplate k) := by
  obtain ⟨C,hC,h0,he⟩ := G.rj_correction_poly
  let f (i : G.RJIndex k) := fun x => i.valR (C x)
  have hf (i : G.RJIndex k) :
      E396RPoly (Sum.elim (e396_jet_w G.w) G.slotW) i.wt (f i) := i.poly.comp hC
  have he0 (i : G.RJIndex k) (x) : f i (Sum.elim 0 x) = i.valR x := by simp only [f,h0]
  choose c hc ht hh using fun i => (hf i).monom_translate
    (fun j => G.pos j.1) G.slotW_pos i (he0 i)
  refine ⟨fun i a => f i (Sum.elim a 0),c,?_,?_,ht,?_⟩
  · intro i
    exact ((hf i).comp (E396WMap.id.pair .zero)).mono i.le
  · intro i j
    exact (hc i j).mono ((Nat.sub_le _ _).trans i.le)
  intro N _ R u z hz i
  simp only [R.val_cast,← he R u z hz]
  exact hh i (R.jet u) (G.posRead (R.jet z))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.template (G : E396Nil ι) (k : ℕ) : G.RJTemplate k :=
  Classical.choice (G.template_exists k)

variable (Q : G.RJTemplate k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJTemplate.entry (ij : G.RJIndex k × Option (G.RJIndex k)) :
    (E396JetIdx G.w → ℝ) → ℝ :=
  match ij.2 with
  | none => Q.r ij.1
  | some j => Q.c ij.1 j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.entry_poly (ij : G.RJIndex k × Option (G.RJIndex k)) :
    E396RPoly (e396_jet_w G.w) k (Q.entry ij) := by
  rcases ij with ⟨i,_|j⟩
  · exact Q.rp i
  · exact Q.cp i j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJTemplate.threshold : ℕ := (e396MonomIntegral Q.entry_poly).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.integral (R : G.RJets N) {p : ℕ} (ht : Q.threshold ≤ p)
    {hp : G.RJGood p} {u : N} (hu : u ∈ R.sub hp false) (i j : G.RJIndex k) :
    ∃ r : ℚ, (r:ℝ) = Q.c i j (R.jet u) ∧ E396LiftIntegral p r :=
  (e396MonomIntegral Q.entry_poly).choose_spec p ht hp.prime
    (fun a => (R.coord u a.1).coeff a.2.val)
    (fun a => (R.mem_sub.mp hu a.1).integral a.2.val) (i,some j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.base (R : G.RJets N) {u : N} (h : R.clip u = 1)
    (i : G.RJIndex k) : Q.r i (R.jet u) = (R.val k u i:ℝ) := by
  have e (j : G.RJIndex k) : R.val k 1 j = 0 := by rw [RJets.val,R.top_one,j.valQ_zero]
  have he := Q.formula R u 1 (map_one _) i
  simpa [h,e] using he.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.left (R : G.RJets N) {p : ℕ} (ht : Q.threshold ≤ p)
    {hp : G.RJGood p} {u : N} (hu : u ∈ R.sub hp false) (hcu : R.clip u = 1)
    (i : G.RJIndex k) : ∃ W : G.RJIndex k → ℚ,
      (∀ j, E396LiftIntegral p (W j)) ∧ ∀ z, R.clip z = 1 →
        R.val k (u*z) i = R.val k u i + ∑ j, W j * R.val k z j := by
  classical
  choose v hv hi using Q.integral R ht hu i
  refine ⟨fun j => (if j = i then 1 else 0) + v j,fun j => ?_,fun z hz => ?_⟩
  · refine E396LiftIntegral.add hp.prime ?_ (hi j)
    split_ifs
    · exact .one hp.prime
    exact .zero hp.prime
  simp [add_mul,ite_mul,sum_add_distrib]
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_sum,← add_assoc]
  simp only [Rat.cast_mul,hv]
  have he := Q.formula R u z hz i
  rw [hcu,inv_one,mul_one,Q.base R hcu] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJTemplate.cost : ℕ :=
  (e396MonomHeight Q.entry_poly (fun j => G.pos j.1)).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.cost_pos : 0 < Q.cost :=
  (e396MonomHeight Q.entry_poly (fun j => G.pos j.1)).choose_spec.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.bound (D H : ℕ) (x : E396JetIdx G.w → ℝ) (hD : 0 < D)
    (hH : 0 < H) (hd : ∀ j, e396_clear D (x j)) (hs : ∀ j, |x j| ≤ H)
    (ij : G.RJIndex k × Option (G.RJIndex k)) :
    ∃ z : ℤ, (z:ℝ) = (Q.cost:ℝ)*D^k*Q.entry ij x ∧ |z| ≤ (Q.cost:ℤ)^2*(D*H)^k :=
  (e396MonomHeight Q.entry_poly (fun j => G.pos j.1)).choose_spec.2 D H x hD hH hd hs ij
end
end
