import Conjectures.Erdos.P389.Part041


                 
section
open Filter MeasureTheory Topology
open scoped ENNReal symmDiff

noncomputable section

variable {Ω : Type} (L : E396Law Ω)
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                             
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_set {s : Set (Ultrafilter Ω)} (hs : MeasurableSet s) :
    ∃ t : Set Ω, ∀ᵐ V ∂L.μ, V ∈ s ↔ t ∈ V := by
  classical
  have := L.regular
  have := L.probability
  let e (j : ℕ) := ((2:ℝ)⁻¹)^j
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose t ht using fun j => e396_law_approx L.μ hs (show 0 < e j by unfold e; positivity)
  let F (a : Set Ω) (X : ℕ) := ∑ x ∈ L.box X, if x ∈ a then L.weight x else 0
  have hF (a b : Set Ω) : Tendsto (F (a ∆ b)) L.w.base
      (𝓝 (L.μ.real (e396_law_event a ∆ e396_law_event b))) := by
    rw [← e396_law_event_symmDiff]
    exact L.event_tendsto _
  let R (k X : ℕ) := ∀ j ∈ Finset.range (k+1), F (t j ∆ t k) X < e j + e k
  have hR (k : ℕ) : ∀ᶠ X in L.w.base, R k X := by
    refine (eventually_all_finset _).mpr ?_
    intro j _
    refine (hF (t j) (t k)).eventually (gt_mem_nhds (show _ < e j + e k from ?_))
    refine (measureReal_symmDiff_le (t:=s) _).trans_lt (add_lt_add ?_ (ht k))
    rw [symmDiff_comm]
    exact ht j
  obtain ⟨k,hk,hkR⟩ := L.w.diagonal R hR
  let u := {x : Ω | x ∈ t (k (L.π x))}
  have hu (j : ℕ) : L.μ.real (e396_law_event (t j) ∆ e396_law_event u) ≤ e j + 0 := by
    refine le_of_tendsto_of_tendsto (hF (t j) u) ((he.comp hk).const_add (e j)) ?_
    filter_upwards [hkR,hk.eventually (eventually_ge_atTop j)] with X hx hj
    have heq : F (t j ∆ u) X = F (t j ∆ t (k X)) X := by
      apply Finset.sum_congr rfl
      intro x hx'
      simp only [Set.mem_symmDiff,u,Set.mem_ofPred_eq,L.level X x hx']
    rw [heq]
    exact (hx j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))).le
  have hv : L.μ.real (s ∆ e396_law_event u) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have he' : Tendsto (fun j => e j + (e j + 0)) atTop (𝓝 0) := by
      simpa only [add_zero] using he.add (he.add_const 0)
    refine ge_of_tendsto he' (Eventually.of_forall fun j => ?_)
    exact (measureReal_symmDiff_le (t:=e396_law_event (t j)) _).trans
      (add_le_add (ht j).le (hu j))
  have hv' := measure_symmDiff_eq_zero_iff.mp
    ((measureReal_eq_zero_iff (measure_ne_top L.μ _)).mp hv)
  exact ⟨u,hv'.mono fun _ h => h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_fibers {β : Type*} [Countable β] (f : Ultrafilter Ω → β)
    (hf : ∀ b : β, MeasurableSet {V | f V = b}) :
    ∃ h : Ω → β, ∀ᵐ V ∂L.μ, ∀ᶠ i in (V : Filter Ω), h i = f V :=
  e396_law_internal_countable f fun b => L.internal_set (hf b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_countable {β : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : Ultrafilter Ω → β} (hf : Measurable f) :
    ∃ h : Ω → β, ∀ᵐ V ∂L.μ, ∀ᶠ i in (V : Filter Ω), h i = f V :=
  L.internal_fibers f fun b => hf (measurableSet_singleton b)
end
end

                 
section
open Filter MeasureTheory Topology

noncomputable section

variable {Ω : Type} (L : E396Law Ω)
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_event_iff_zero (P : Ω → Prop) :
    (∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ i in (V : Filter Ω), P i) ↔
      L.μ.real (e396_law_event {i | ¬P i}) = 0 := by
  have := L.probability
  rw [ae_iff,measureReal_eq_zero_iff (measure_ne_top L.μ _)]
  have he : {V : Ultrafilter Ω | ¬∀ᶠ i in (V : Filter Ω), P i} =
      e396_law_event {i | ¬P i} := by
    ext V
    exact Ultrafilter.eventually_not.symm
  rw [he]

                                                                                   
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.diagonal (P : ℕ → Ω → Prop)
    (h : ∀ n : ℕ, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ i in (V : Filter Ω), P n i) :
    ∃ k : ℕ → ℕ, Tendsto k L.w.base atTop ∧
      ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ i in (V : Filter Ω), P (k (L.π i)) i := by
  classical
  let e (j : ℕ) := ((2:ℝ)⁻¹)^j
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let F (A : Ω → Prop) (X : ℕ) := ∑ x ∈ L.box X, if ¬ A x then L.weight x else 0
  have hF (A : Ω → Prop) : Tendsto (F A) L.w.base
      (𝓝 (L.μ.real (e396_law_event {i | ¬A i}))) := by
    have H := L.event_tendsto {i | ¬A i}
    simpa only [F,e396_law_event,Set.mem_ofPred_eq] using H
  have hR (j : ℕ) : ∀ᶠ X in L.w.base, F (P j) X < e j := by
    have hh := hF (P j)
    rw [(L.ae_event_iff_zero _).mp (h j)] at hh
    exact hh.eventually (gt_mem_nhds (show 0 < e j by unfold e; positivity))
  obtain ⟨k,hk,hkR⟩ := L.w.diagonal (fun j X => F (P j) X < e j) hR
  refine ⟨k,hk,(L.ae_event_iff_zero _).mpr (le_antisymm ?_ measureReal_nonneg)⟩
  let A (i : Ω) := P (k (L.π i)) i
  refine le_of_tendsto_of_tendsto (hF A) (he.comp hk) ?_
  filter_upwards [hkR] with X hx
  have heq : F A X = F (P (k X)) X := by
    refine Finset.sum_congr rfl fun x hx' => ?_
    simp only [A,L.level X x hx']
  rw [heq]
  exact hx.le

                                                                          
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.realize {β : Ω → Type*} (base : ∀ i, β i)
    (P : ℕ → ∀ i, β i → Prop)
    (h : ∀ k : ℕ, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ i in (V : Filter Ω), ∃ y, ∀ j ≤ k, P j i y) :
    ∃ f : ∀ i, β i, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ j, ∀ᶠ i in (V : Filter Ω), P j i (f i) := by
  classical
  obtain ⟨k,hk,ha⟩ := L.diagonal (fun k i => ∃ y, ∀ j ≤ k, P j i y) h
  have hx (i : Ω) : ∃ y, (¬ ∃ z, ∀ j ≤ k (L.π i), P j i z) ∨ ∀ j ≤ k (L.π i), P j i y := by
    by_cases hz : ∃ z, ∀ j ≤ k (L.π i), P j i z
    · exact ⟨hz.choose,Or.inr hz.choose_spec⟩
    exact ⟨base i,Or.inl hz⟩
  choose f hf using hx
  refine ⟨f,?_⟩
  filter_upwards [ha,L.ae_level] with V hV hv j
  filter_upwards [hV,(hk.comp hv).eventually (eventually_ge_atTop j)] with i hi hj
  exact (hf i).resolve_left (not_not.mpr hi) j hj
end
end

               
section
open Function Filter
noncomputable section

variable {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.instCountable [Finite ι] [Finite κ] : Countable (G.Morphism H) := by
  choose p hp using fun (T : G.Morphism H) i => (T.poly i).choose_spec.rat_repr
  have hc : Injective p := by
    intro T S h
    have he : T.F = S.F := by
      funext x i
      exact (hp T i x).trans ((congrArg (MvPolynomial.aeval x) (congrFun h i)).trans
        (hp S i x).symm)
    cases T
    cases S
    cases he
    rfl
  exact hc.countable

variable (G) (e : ι ≃ κ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.reindexMap : G.Morphism (G.reindex e) where
  F x := x ∘ e.symm
  mul := by
    intro x y
    funext j
    simp [reindex,comp_def]
  poly := fun i => ⟨_,.var (e.symm i)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindexMap_submersion : (G.reindexMap e).Submersion := by
  refine ⟨fun i => .var (e.symm i),fun x => x ∘ e,?_,?_⟩
  · intro j
    simpa only [reindex_w,Equiv.symm_apply_apply,comp_apply] using
      E396WPoly.var (rat:=true) (w:=(G.reindex e).w) (e j)
  · intro x
    funext j
    simp [reindexMap]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindexMap_injective : Injective (G.reindexMap e).F := by
  intro x y h
  exact funext fun i => by simpa [reindexMap] using congrFun h (e i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.reindexMap_integral : (G.reindexMap e).Integral :=
  fun _ hx i => hx (e.symm i)

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}
    {h : α → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.match_reindex :
    (G.reindex e).Match G U N (fun X t => g X t ∘ e.symm) g :=
  ⟨_,G.reindexMap_submersion e,G.reindexMap_injective e,
    E396Nil.Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl)⟩

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.FactorCode (G : E396Nil ι) where
  dim : ℕ
  group : E396Nil (Fin dim)
  proj : G.Morphism group
  sub : proj.Submersion

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.instCountable [Finite ι] : Countable G.FactorCode := by
  have _countGroups (n : ℕ) : Countable (E396Nil (Fin n)) := E396Nil.instCountable
  have _countMaps (n : ℕ) (H : E396Nil (Fin n)) : Countable (G.Morphism H) :=
    E396Nil.Morphism.instCountable
  let code := fun a : G.FactorCode =>
    (⟨a.dim,a.group,a.proj⟩ : Σ n, Σ K : E396Nil (Fin n), G.Morphism K)
  have hc : Injective code := by
    rintro ⟨m,M,S,hS⟩ ⟨n,K,T,hT⟩ h
    change (⟨m,M,S⟩ : Σ n, Σ K : E396Nil (Fin n), G.Morphism K) = ⟨n,K,T⟩ at h
    cases h
    rfl
  exact hc.countable

end
end

              
section
open Function Filter
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    (c : G.FactorCode)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.FactorCode.read (g : α → ℝ → ι → ℝ) (X : α) (t : ℝ) : Fin c.dim → ℝ :=
  c.proj.F (g X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.seq (hg : ∀ X, G.Seq (g X)) :
    ∀ X, c.group.Seq (c.read g X) :=
  fun X => (hg X).map (E396WMap.real c.sub.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.strong [Fintype ι] [DecidableEq ι] (hg : G.Strong U N g) :
    c.group.Strong U N (c.read g) := by
  obtain ⟨R,hp,hR⟩ := c.sub.2
  exact hg.map c.sub.1 hp hR

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.image : c.group.Image G U N (c.read g) g :=
  ⟨_,c.sub,E396Nil.Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.dim_le [Fintype ι] : c.dim ≤ Fintype.card ι := by
  simpa only [Fintype.card_fin] using c.sub.card_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.FactorCode.weight {i : Fin c.dim} {d : ℕ} (hw : ∀ j, G.w j ≤ d) :
    c.group.w i ≤ d := by
  obtain ⟨R,hp,hR⟩ := c.sub.2
  by_contra! h
  have he : R 0 = R (Pi.single i (1:ℝ)) := by
    funext j
    exact (hp j).agree _ _ fun k hk =>
      (c.group.single_low i _ k (hk.trans_lt ((hw j).trans_lt h))).symm
  have hu := congrArg c.proj.F he
  rw [hR _,hR _] at hu
  exact zero_ne_one (by simpa using congrFun hu i : (0:ℝ) = 1)

                                                                      
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.code [Fintype κ] (hx : H.Image G U N h g) :
    ∃ c : G.FactorCode, c.dim = Fintype.card κ ∧ H.Match c.group U N h (c.read g) := by
  let e := Fintype.equivFin κ
  obtain ⟨T,ht,he⟩ := hx
  let p := fun X t => T.F (g X t)
  have hm : H.Match H U N h p := by
    obtain ⟨a,b,ha,hb,hv⟩ := he
    exact ⟨_,Morphism.Submersion.ident H,injective_id,a,b,ha,hb,hv⟩
  let C : G.FactorCode := ⟨_,_,_,(H.reindexMap_submersion e).chain ht⟩
  exact ⟨C,rfl,hm.trans (H.match_reindex (g:=p) e).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.image_iff_code [Fintype κ] :
    H.Image G U N h g ↔ ∃ c : G.FactorCode, H.Match c.group U N h (c.read g) := by
  constructor
  · intro hx
    obtain ⟨c,_,hc⟩ := hx.code
    exact ⟨c,hc⟩
  rintro ⟨c,hc⟩
  exact hc.image.trans c.image

end
end

                 
section
open Filter Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetSpan (c X : ℕ) := 2^Nat.sqrt (Nat.log 2 X) * (16+c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetSpan_power (c p : ℕ) : ∀ᶠ X in atTop, e396JetSpan c X ^ p ≤ X := by
  filter_upwards [e396_B_factor_pow_le ((16+c)^p) p] with X h
  rw [e396JetSpan,mul_pow,mul_comm]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slowScale.jet_grid_size {w : E396Window} {H : ℕ → ℕ} (h : w.slowScale H) :
    ∀ᶠ X in w.base, H X ≤ 2^Nat.sqrt (Nat.log 2 X) := by
  obtain ⟨k,_,he,hk⟩ := h
  filter_upwards [hk,w.cofinal (e396_H_pow_le 4 4),
    w.cofinal (e396_tendsto_H.eventually_gt_atTop 0)] with X hh hu hp
  have h₁ : k X+1 ≤ e396_H X := (Nat.le_self_pow (Nat.succ_ne_zero (k X)) _).trans hh
  have h₂ : (e396_H X+1)*(k X+1) ≤ Nat.sqrt (Nat.log 2 X) := by
    refine Nat.le_sqrt.mpr ?_
    have h₃ : (e396_H X+1)*(k X+1) ≤ 2*e396_H X*e396_H X :=
      Nat.mul_le_mul (by omega) h₁
    exact (Nat.mul_le_mul h₃ h₃).trans ((le_of_eq (by ring)).trans hu)
  rw [he]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (Nat.log 2 X)).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h₂

variable {V A J : Type} {W : E396LiftGraph V (E396LiftLabel A J)}
    {π : A → ℕ} {c Y H : ℕ} [Fintype V] (L : W.Grid π c Y H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396LiftGraph.Grid.Fit (X S p : ℕ) : Prop where
  dim : Fintype.card V ≤ X^2
  card : ∀ U : Finset V, U.card ≤ X*S
  small : S^p ≤ X
  pos : 0 < S
  bound : 16*(H:ℝ) ≤ S
  low : ∀ x, (X:ℝ) ≤ L.center x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.dyadic {X j p : ℕ}
    (L : W.Grid π c (X*2^j) H)
    (hj : j ≤ Nat.sqrt (Nat.log 2 X)) (hh : H ≤ 2^Nat.sqrt (Nat.log 2 X))
    (hs : e396JetSpan c X ≤ X) (hp : e396JetSpan c X ^ p ≤ X) :
    L.Fit X (e396JetSpan c X) p := by
  have hU : Fintype.card V ≤ X*e396JetSpan c X := by
    refine L.card.trans ((Nat.mul_le_mul_right c (Nat.div_le_self _ H)).trans ?_)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left X (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hj) (Nat.le_add_left _ _))
  refine ⟨hU.trans (by rw [sq]; exact Nat.mul_le_mul_left X hs),
    fun U => (card_le_univ U).trans hU,hp,by unfold e396JetSpan; positivity,?_,?_⟩
  · have hb : 16*H ≤ e396JetSpan c X := by
      rw [mul_comm]
      exact Nat.mul_le_mul hh (Nat.le_add_right _ _)
    exact_mod_cast hb
  intro x
  exact (by exact_mod_cast (Nat.le_mul_of_pos_right X (by positivity : 0 < 2^j)) :
    (X:ℝ) ≤ ((X*2^j:ℕ):ℝ)).trans (L.range x).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_grid {w : E396Window} {F : w.A} {H M : ℕ → ℕ}
    {Q : ℕ → Finset ℕ} (hQ : w.StableBand F H M Q) (hslow : w.slowScale H)
    (k T p c : ℕ) :
    ∀ᶠ X in w.base, (M X)^(3*(10*k+5)*T) ≤ H X ∧
      ∀ j, j < Nat.sqrt (Nat.log 2 X) →
      ∀ {V A J : Type} [Fintype V] {π : A → ℕ} {W : E396LiftGraph V (E396LiftLabel A J)}
        (L : W.Grid π c (X*2^j) (H X)), L.Fit X (e396JetSpan c X) p := by
  filter_upwards [hQ.lift_growth (3*(10*k+5)*T),hslow.jet_grid_size,
    w.cofinal (e396JetSpan_power c p),w.cofinal (e396JetSpan_power c 1)] with X hg hh hp hs
  rw [pow_one] at hs
  exact ⟨hg.2.2.2.2.2.2.1,fun j hj _ _ _ _ _ _ L => L.dyadic hj.le hh hs hp⟩
end

                  
section
open Finset Polynomial
noncomputable section

variable {V A J κ : Type} {n k M D Hgt c X H K T : ℕ} {G : E396Nil (Fin n)}
    {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    {π : A → ℕ} (L : W.Grid π c X H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Grid.origin (x : V) : ℤ := ⌊L.center x⌋ - (H:ℤ)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Grid.unitCoord (x : V) (q : ℝ) := (q - L.origin x)/(H:ℝ)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.unitBound (x : V) (q : ℝ) :
    1 + |L.unitCoord x q| ≤ 3 * e396JetRadius (L.center x) ((H:ℝ)^2) q := by
  have hp : (1:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show 1 ≤ H^2 from pow_pos L.pos _)
  have hh : |L.center x - L.origin x| ≤ 2*(H:ℝ)^2 := by
    unfold origin
    push_cast
    exact abs_le.mpr ⟨by linarith only [hp,Int.floor_le (L.center x)],
      by linarith only [hp,Int.lt_floor_add_one (L.center x)]⟩
  have ht := abs_sub_le q (L.center x) (L.origin x:ℝ)
  have hu : |q - (L.origin x:ℝ)| ≤ |q - L.center x| + 2*(H:ℝ)^2 :=
    ht.trans (add_le_add_right hh _)
  have hz : 0 < (H:ℝ)^2 := zero_lt_one.trans_le hp
  have hw := div_le_div_of_nonneg_right hu hz.le
  rw [add_div,mul_div_cancel_right₀ _ hz.ne'] at hw
  rw [unitCoord,abs_div,abs_of_nonneg hz.le,e396JetRadius]
  linarith only [hw,div_nonneg (abs_nonneg (q-L.center x)) hz.le]

variable (B : E396Nil.RJGraph P W k M D Hgt)

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.GridStep (L : W.Grid B.label c X H)
    (g : V → E396JetIdx G.w → ℝ) (K : ℕ) : Prop :=
  ∀ x a, W.ok x a → ∃ p : E396JetIdx G.w → ℝ, (∀ j, |p j| ≤ K) ∧
    ∀ t : ℝ, e396_jet_curve G.w (g x) (B.label a.1*t) =
      G.mul (e396_jet_curve G.w p (L.unitCoord x (B.label a.1*t)))
        (G.mul (P.Φ (B.j x a) (e396_jet_curve G.w (g (W.step x a)) (B.label a.2.1*t)))
          (e396_jet_curve G.w (B.γ x a) t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.shiftedObservation (L : W.Grid B.label c X H)
    (hw : M^(3*(10*k+5)*T) ≤ H) (g : V → E396JetIdx G.w → ℝ) (step : B.GridStep L g K) :
    B.Observation (3*((k+1)*K)+16) T where
  center := L.center
  width _ := (H:ℝ)^2
  g := g
  wide _ := by exact_mod_cast hw.trans (Nat.le_self_pow (by decide : 2 ≠ 0) H)
  near := by
    intro x a ha y
    have hh : (H:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) H
    have hk : 16 ≤ ((3*((k+1)*K)+16:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left _ _
    have he := (L.close B.primes B.upper B.lower x a ha).trans
      (mul_le_mul hk hh (by positivity) (by positivity))
    have ht := le_mul_of_one_le_left (sq_nonneg (H:ℝ)) (by linarith only [hk] :
      1 ≤ ((3*((k+1)*K)+16:ℕ):ℝ))
    exact ⟨ht,ht,he,he⟩
  step := by
    intro x a ha q
    obtain ⟨p,hp,he⟩ := step x a ha
    refine ⟨e396_jet_curve G.w p (L.unitCoord x q),?_,?_⟩
    · have hq := L.unitBound x q
      have hh := G.jet_eval_size B.hw p hp (L.unitCoord x q)
      have hr : 0 ≤ e396JetRadius (L.center x) ((H:ℝ)^2) q :=
        zero_le_one.trans (e396JetRadius_lower (pow_pos (by exact_mod_cast L.pos) _) _ _)
      refine hh.mono (by positivity) ((mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_)
      rw [← mul_assoc,mul_comm _ (3:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (3*((k+1)*K)) 16) hr
    · have hz : (B.label a.1:ℝ) ≠ 0 := by exact_mod_cast (B.primes _).ne_zero
      have hh := he (q/B.label a.1)
      rw [mul_div_cancel₀ _ hz] at hh
      rw [realRatio,div_mul_eq_mul_div,mul_div_assoc]
      exact hh
end
end

                
section
open Polynomial Finset

                                                                    
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetIntDen (D k : ℕ) := D * k.factorial^k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetIntDen_pos {D : ℕ} (hD : 0 < D) (k : ℕ) :
    0 < e396JetIntDen D k := Nat.mul_pos hD (pow_pos (Nat.factorial_pos _) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetIntClear {D k : ℕ} {P : ℝ[X]} (hd : P.natDegree ≤ k)
    (h : ∀ n : ℕ, e396_clear D (P.eval (n:ℝ))) :
    ∀ j, e396_clear (e396JetIntDen D k) (P.coeff j) := by
  induction k generalizing D P with
  | zero =>
    intro j
    cases j with
    | zero => simpa only [e396JetIntDen,pow_zero,mul_one,Nat.cast_zero,coeff_zero_eq_eval_zero]
        using h 0
    | succ j =>
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.succ_pos j))]
      exact e396_clear.zero _
  | succ k ih =>
    let F := D*(k+1).factorial
    have hc : e396_clear F (P.coeff (k+1)) := by
      have hh := e396_clear.period_coeff (D:=D) (p:=1) (Nat.succ_pos k) hd
        (fun n => by simpa only [Nat.cast_add,Nat.cast_one] using (h (n+1)).sub (h n))
      simpa only [F,mul_one] using hh
    let Q := P - C (P.coeff (k+1)) * X^(k+1)
    have hQ : Q.natDegree ≤ k := by
      refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      unfold Q
      rw [coeff_sub,coeff_C_mul_X_pow]
      by_cases he : j = k+1
      · simp [he]
      rw [ite_eq_right he,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),sub_zero]
    have hh (n : ℕ) : e396_clear F (Q.eval (n:ℝ)) := by
      unfold Q
      rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
      refine ((h n).mono (dvd_mul_right _ _)).sub ?_
      obtain ⟨z,hz⟩ := hc
      exact ⟨z * n^(k+1),by rw [Int.cast_mul,hz,Int.cast_pow,Int.cast_natCast,mul_assoc]⟩
    have hb : e396JetIntDen F k ∣ e396JetIntDen D (k+1) := by
      unfold e396JetIntDen F
      rw [pow_succ' (k+1).factorial,← mul_assoc D]
      exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd
        (Nat.factorial_dvd_factorial (Nat.le_succ k)) k)
    intro j
    by_cases hj : j = k+1
    · rw [hj]
      exact hc.mono ((dvd_mul_right _ _).trans hb)
    have ht := (ih hQ hh j).mono hb
    simpa only [Q,coeff_sub,coeff_C_mul_X_pow,ite_eq_right hj,sub_zero] using ht
end

                        
section
open Polynomial Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetInterpolation (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ (P : ℝ[X]), P.natDegree ≤ k →
      ∀ Y : ℝ, 0 < Y → (∀ j : ℕ, j ≤ k → |P.eval (j:ℝ)| ≤ Y) →
      ∀ j, |P.coeff j| ≤ L*Y := by
  obtain ⟨C₀,hC,h⟩ := e396_interpolation_bound k (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨L,hL⟩ := exists_nat_gt C₀
  refine ⟨L,by exact_mod_cast hC.trans_lt hL,fun P hp Y hy hb j => ?_⟩
  have hc := h (C Y⁻¹ * P) ((natDegree_C_mul_le _ _).trans hp) ?_ j
  · rw [coeff_C_mul,abs_mul,abs_inv,abs_of_pos hy] at hc
    exact (inv_mul_le_iff₀ hy).mp (hc.trans hL.le) |>.trans_eq (mul_comm _ _)
  intro n hn
  rw [eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hy,inv_mul_le_iff₀ hy,mul_one]
  exact hb n hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396JetInterp (k : ℕ) := (e396JetInterpolation k).choose

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetInterp_pos (k : ℕ) : 0 < e396JetInterp k := (e396JetInterpolation k).choose_spec.1

variable {ι : Type} {G : E396Nil ι} {g : ℝ → ι → ℝ} {D k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.jet_bounded (hg : G.Seq g) (hw : ∀ i, G.w i ≤ k)
    {Y : ℝ} (hy : 0 < Y) (hb : ∀ j : ℕ, j ≤ k → ∀ i, |g j i| ≤ Y) :
    ∃ u : E396JetIdx G.w → ℝ, (∀ j, |u j| ≤ e396JetInterp k * Y) ∧
      ∀ t, e396_jet_curve G.w u t = g t := by
  choose P hP he using hg
  refine ⟨fun j => (P j.1).coeff j.2.val,fun j => ?_,fun t => funext (fun i => ?_)⟩
  · exact (e396JetInterpolation k).choose_spec.2 (P j.1) ((hP _).trans (hw _))
      Y hy (fun l hl => by rw [← he]; exact hb l hl _) _
  exact (e396_jet_expand_truncate G.w P hP i t).trans (he i t).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.jet_weighted (hg : G.Seq g) (hw : ∀ i, G.w i ≤ k)
    {Y : ℝ} (hy : 0 < Y) (hb : ∀ j : ℕ, j ≤ k → e396_wsize G.w Y (g j))
    (hD : 0 < D) (hz : ∀ n : ℕ, ∀ i, e396_clear D (g n i))
    {H : ℕ} (hH : e396JetInterp k * Y ≤ H) :
    ∃ u : E396JetIdx G.w → ℝ, E396JetHeight G.w (e396JetIntDen D k) H u ∧
      ∀ t, e396_jet_curve G.w u t = g t := by
  choose P hP he using hg
  have hL := e396JetInterp_pos k
  have hh : 0 < H := by exact_mod_cast (show (0:ℝ) < H from (by positivity : 0 <
    (e396JetInterp k:ℝ) * Y).trans_le hH)
  refine ⟨fun j => (P j.1).coeff j.2.val,
    ⟨e396JetIntDen_pos hD k,hh,?_,?_⟩,fun t => funext (fun i =>
      (e396_jet_expand_truncate G.w P hP i t).trans (he i t).symm)⟩
  · intro j
    have hc := e396JetIntClear (D:=D) ((hP j.1).trans (hw _))
      (fun n => by rw [← he]; exact hz n j.1) j.2.val
    exact hc.mono (dvd_pow_self _ (G.pos _).ne')
  intro j
  have hc := (e396JetInterpolation k).choose_spec.2 (P j.1) ((hP _).trans (hw _))
    (Y^G.w j.1) (by positivity) (fun l hl => by rw [← he]; exact hb l hl _) j.2.val
  refine hc.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hH (G.w j.1)))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_self_pow (G.pos j.1).ne' (e396JetInterp k)) (by positivity)
end

                 
section
open Finset
noncomputable section

                                                                    
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetLocalPoint {p M N H k j : ℕ} {m z : ℤ} (hp : 0 < p)
    (hj : j ≤ k) (hN : H^2 ≤ 3*N) (hl : N ≤ 2*(p*M))
    (hm : |(p:ℤ)*m - (z-N)| ≤ N) :
    |((z:ℝ)-(H:ℝ)^2 + (H:ℝ)^2*j)/p - m| ≤ (6*(k:ℝ)+18)*M := by
  have ht : |(p:ℝ)*m - ((z:ℝ)-N)| ≤ N := by exact_mod_cast hm
  have h₁ : (H:ℝ)^2 ≤ 3*N := by exact_mod_cast hN
  have h₂ : (N:ℝ) ≤ 2*(p*M:ℝ) := by exact_mod_cast hl
  have h₃ : (H:ℝ)^2*j ≤ 3*N*k := mul_le_mul h₁ (by exact_mod_cast hj) (by positivity)
    (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) k)
  have he (t : ℝ) : t/p - m = (t-p*m)/p := by field_simp
  have h₅ : 0 ≤ (H:ℝ)^2*j := by positivity
  have h₆ : 0 ≤ (N:ℝ)*k := by positivity
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (p:ℝ)),div_le_iff₀ (by positivity)]
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp ht).2,h₁,h₂,h₄,h₅,h₆,Nat.cast_nonneg (α:=ℝ) N]
  linarith only [(abs_le.mp ht).1,h₁,h₂,h₃,h₄,sq_nonneg (H:ℝ),Nat.cast_nonneg (α:=ℝ) N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetLeftSize (k : ℕ) (C : ℝ) : ℕ := e396JetInterp k * (⌈C⌉₊+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetLeftSize_pos (k : ℕ) (C : ℝ) : 0 < e396JetLeftSize k C :=
  Nat.mul_pos (e396JetInterp_pos _) (Nat.succ_pos _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Seq.jet_left {ι : Type} {G : E396Nil ι} {ε : ℝ → ι → ℝ}
    (hε : G.Seq ε) {k : ℕ} (hw : ∀ i, G.w i ≤ k)
    {p M N H : ℕ} {m z : ℤ} {C : ℝ}
    (hp : 0 < p) (hH : 0 < H) (hN : H^2 ≤ 3*N) (hl : N ≤ 2*(p*M))
    (hm : |(p:ℤ)*m - (z-N)| ≤ N)
    (he : ∀ t : ℝ, |t| ≤ (6*(k:ℝ)+18)*M → ∀ i, |ε t i| ≤ C) :
    ∃ e : E396JetIdx G.w → ℝ, (∀ j, |e j| ≤ e396JetLeftSize k C) ∧
      ∀ t : ℝ, e396_jet_curve G.w e ((p*t - ((z:ℝ)-(H:ℝ)^2))/(H:ℝ)^2) = ε (t-m) := by
  let a := (H:ℝ)^2/p
  let b := ((z:ℝ)-(H:ℝ)^2)/p - m
  have hb (j : ℕ) (hj : j ≤ k) (i : ι) : |ε (a*j+b) i| ≤ ((⌈C⌉₊+1:ℕ):ℝ) := by
    refine (he _ ?_ i).trans ((Nat.le_ceil C).trans (by exact_mod_cast Nat.le_succ ⌈C⌉₊))
    rw [show a*j+b = ((z:ℝ)-(H:ℝ)^2 + (H:ℝ)^2*j)/p - m by unfold a b; ring]
    exact e396JetLocalPoint hp hj hN hl hm
  obtain ⟨e,he',hh⟩ := (hε.reparam a b).jet_bounded hw
    (by positivity : 0 < ((⌈C⌉₊+1:ℕ):ℝ)) hb
  refine ⟨e,by simpa only [e396JetLeftSize,Nat.cast_mul] using he',?_⟩
  intro t
  rw [hh]
  dsimp only [a,b]
  congr 1
  field_simp
  ring
end
end

                  
section
open Finset
noncomputable section

variable {ι κ : Type} {G : E396Nil ι} {Φ : κ → (ι → ℝ) → ι → ℝ} {L K k X H : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ArchControl.right (h : G.ArchControl Φ L) (j : κ)
    {x y e z : ι → ℝ} {B : ℝ} (hb : 1 ≤ B)
    (hx : e396_wsize G.w B x) (hy : e396_wsize G.w B y) (he : e396_wsize G.w B e)
    (ht : x = G.mul e (G.mul (Φ j y) z)) :
    e396_wsize G.w ((L:ℝ)^3 * B) z := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast h.pos
  have h₁ := one_le_mul_of_one_le_of_one_le hL hb
  have h₂ := one_le_mul_of_one_le_of_one_le hL h₁
  have hx' := hx.mono (zero_le_one.trans hb) (le_mul_of_one_le_left (zero_le_one.trans hb) hL)
  have hc := h.mul _ h₂ _ _ (h.inv _ h₁ _ (h.map j _ hb y hy))
    (h.mul _ h₁ _ _ (h.inv _ hb e he) hx')
  rw [ht,G.inv_mul_cancel,G.inv_mul_cancel] at hc
  rwa [show (L:ℝ)^3 * B = L*(L*(L*B)) by ring]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetWidth_arg {t : ℝ} (hX : 0 < X) (ht : |t| ≤ (X:ℝ)^2*k) :
    1+|t| ≤ ((k:ℝ)+4)*X^2 := by
  have hh : (1:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (show 1 ≤ X^2 from pow_pos hX _)
  linarith only [ht,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetWidth_shift {t : ℝ} {z : ℤ} (hX : 0 < X) (hH : 0 < H)
    (hz : |(z:ℝ)| ≤ 2*(X:ℝ)^2) (ht : |t| ≤ (X:ℝ)^2*k) :
    1+|(t-((z:ℝ)-(H:ℝ)^2))/(H:ℝ)^2| ≤ ((k:ℝ)+4)*X^2 := by
  have hh : (1:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (show 1 ≤ X^2 from pow_pos hX _)
  have hd : (1:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show 1 ≤ H^2 from pow_pos hH _)
  have he : |t-(z:ℝ)| ≤ (X:ℝ)^2*k+2*(X:ℝ)^2 := (abs_sub _ _).trans (add_le_add ht hz)
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_div,div_self (by positivity : (H:ℝ)^2 ≠ 0)]
  have hw : |(t-(z:ℝ))/(H:ℝ)^2| ≤ (X:ℝ)^2*k+2*(X:ℝ)^2 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (H:ℝ))]
    exact (div_le_self (abs_nonneg _) hd).trans he
  have hu := abs_add_le ((t-(z:ℝ))/(H:ℝ)^2) 1
  rw [abs_one] at hu
  linarith only [hu,hh,hw]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396JetWidth (k K : ℕ) := (k+1)*K*(k+4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetWidth_pos (hK : 0 < K) (k : ℕ) : 0 < e396JetWidth k K := by
  unfold e396JetWidth
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_size_at (hw : ∀ i, G.w i ≤ k) (p : E396JetIdx G.w → ℝ)
    (hp : ∀ j, |p j| ≤ K) {t : ℝ} (ht : 1+|t| ≤ ((k:ℝ)+4)*X^2) :
    e396_wsize G.w (e396JetWidth k K * (X:ℝ)^2) (e396_jet_curve G.w p t) := by
  refine (G.jet_eval_size hw p hp t).mono (by positivity)
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  unfold e396JetWidth
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetWidth_nat {p j : ℕ} (hp : p ≤ X^2) (hj : j ≤ k) :
    |(p:ℝ)*j| ≤ (X:ℝ)^2*k := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.mul_le_mul hp hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ArchControl.gamma (h : G.ArchControl Φ L) (i : κ)
    (hw : ∀ i, G.w i ≤ k) {p q : ℕ} {o : ℤ}
    (hK : 0 < K) (hX : 0 < X) (hH : 0 < H)
    (ho : |(o:ℝ)| ≤ 2*(X:ℝ)^2) (hp : p ≤ X^2) (hq : q ≤ X^2)
    {x y e : E396JetIdx G.w → ℝ} (hx : ∀ j, |x j| ≤ K)
    (hy : ∀ j, |y j| ≤ K) (he : ∀ j, |e j| ≤ K)
    {z : ℝ → ι → ℝ} (ht : ∀ t : ℝ, e396_jet_curve G.w x (p*t) =
      G.mul (e396_jet_curve G.w e ((p*t-((o:ℝ)-(H:ℝ)^2))/(H:ℝ)^2))
        (G.mul (Φ i (e396_jet_curve G.w y (q*t))) (z t))) (j : ℕ) (hj : j ≤ k) :
    e396_wsize G.w ((L:ℝ)^3 * (e396JetWidth k K * (X:ℝ)^2)) (z j) := by
  have hB : 1 ≤ e396JetWidth k K * (X:ℝ)^2 := by
    exact_mod_cast (show 1 ≤ e396JetWidth k K * X^2 from
      Nat.mul_pos (e396JetWidth_pos hK _) (pow_pos hX _))
  exact h.right i hB
    (E396Nil.jet_size_at hw x hx (e396JetWidth_arg hX (e396JetWidth_nat hp hj)))
    (E396Nil.jet_size_at hw y hy (e396JetWidth_arg hX (e396JetWidth_nat hq hj)))
    (E396Nil.jet_size_at hw e he (e396JetWidth_shift hX hH ho (e396JetWidth_nat hp hj)))
    (ht j)
end
end

                     
section
open Finset
noncomputable section

                                                                    
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRound_offset {x y : ℝ} {d : ℤ}
    (h : |(d:ℝ)-(y-x)| ≤ 1) : |d-(⌊y⌋-⌊x⌋)| ≤ 1 := by
  have hh : |(d:ℝ)-((⌊y⌋:ℝ)-⌊x⌋)| < 2 := by
    refine abs_lt.mpr ⟨?_,?_⟩
    · linarith only [(abs_le.mp h).1,Int.floor_le y,Int.lt_floor_add_one x]
    · linarith only [(abs_le.mp h).2,Int.floor_le x,Int.lt_floor_add_one y]
  have h' : |d-(⌊y⌋-⌊x⌋)| < 2 := by exact_mod_cast hh
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRound_jump {X H p q : ℕ} {d : ℤ}
    (hp : 0 < p) (hq : 0 < q)
    (h : |(d:ℝ)-Real.log ((q:ℝ)/p)/e396_grid_pitch X H| ≤ 1) :
    ∃ u : ℤ, |u| ≤ 1 ∧ d = e396_grid_jump X H p q u := by
  rw [Real.log_div (by positivity) (by positivity),sub_div] at h
  exact ⟨_,e396JetRound_offset h,by unfold e396_grid_jump e396_grid_label; ring⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRound_floorCeil {x : ℝ} {d : ℤ} (h : d = ⌊x⌋ ∨ d = ⌈x⌉) :
    |(d:ℝ)-x| ≤ 1 := by
  rcases h with rfl | rfl
  · exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one x],
      by linarith only [Int.floor_le x]⟩
  exact abs_le.mpr ⟨by linarith only [Int.le_ceil x],
    by linarith only [Int.ceil_lt_add_one x]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396JetRound_pitch {X H : ℕ} (hH : 0 < H) (hX : H ≤ X) :
    X * e396_grid_pitch X H ≤ (3/2:ℝ)*H := by
  obtain ⟨hn,ha⟩ := e396_grid_num hH hX
  have hb : (0:ℝ) < ((X/H:ℕ):ℝ) := by exact_mod_cast hn
  have ht : (X:ℝ) ≤ 2*((X/H:ℕ):ℝ)*H := by exact_mod_cast ha
  have hl : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  unfold e396_grid_pitch
  rw [← mul_div_assoc]
  refine (div_le_iff₀ hb).mpr ?_
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X)).trans
    ((mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq (by ring))

variable {V A J : Type} {W : E396LiftGraph V (E396LiftLabel A J)}
    {π : A → ℕ} {c X H M : ℕ} (L : W.Grid π c X H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftGraph.Grid.rounded (W : E396LiftGraph V (E396LiftLabel A J))
    (π : A → ℕ) (hp : ∀ a, (π a).Prime)
    (hH : 0 < H) (hX : H ≤ X) (node : V → ℕ) (port : V → Fin c)
    (inside : ∀ x, node x ∈ e396_grid_nodes X H)
    (hinj : ∀ x y, node x = node y → port x = port y → x = y)
    (hr : ∀ x a, W.ok x a →
      let d := (node (W.step x a):ℤ) - node x
      let r := Real.log ((π a.2.1:ℝ)/π a.1) / e396_grid_pitch X H
      d = ⌊r⌋ ∨ d = ⌈r⌉) : W.Grid π c X H where
  pos := hH
  top := hX
  node := node
  port := port
  inside := inside
  inj := hinj
  jump := by
    intro x a ha
    obtain ⟨u,hu,he⟩ := e396JetRound_jump (hp _).pos (hp _).pos
      (e396JetRound_floorCeil (hr x a ha))
    exact ⟨u,hu,by omega⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.Grid.tight (hp : ∀ p, (π p).Prime) (hu : ∀ p, π p ≤ 2*M)
    (hl : ∀ p, M ≤ π p) (x : V) (a : E396LiftLabel A J) (ha : W.ok x a) :
    |(π a.2.1:ℝ)/π a.1 * L.center x - L.center (W.step x a)| ≤ 12*H := by
  obtain ⟨u,hu',he⟩ := L.jump x a ha
  have hX : 0 < X := L.pos.trans_le L.top
  have ha' : 0 < (π a.1:ℝ) := by exact_mod_cast (hp _).pos
  have hb' : 0 < (π a.2.1:ℝ) := by exact_mod_cast (hp _).pos
  have hqp : (π a.2.1:ℝ)/π a.1 ≤ 2 := (div_le_iff₀ ha').mpr
    (by exact_mod_cast (hu _).trans (Nat.mul_le_mul_left 2 (hl a.1)))
  have hx : 0 < L.center x := (by exact_mod_cast hX : 0 < (X:ℝ)).trans_le (L.range x).1
  have hy : 0 < L.center (W.step x a) :=
    (by exact_mod_cast hX : 0 < (X:ℝ)).trans_le (L.range _).1
  rw [abs_sub_comm]
  refine (e396_grid_log_distance hy (by positivity : 0 < (π a.2.1:ℝ)/π a.1 * L.center x)
    (C:=4*X) (by linarith only [(L.range (W.step x a)).2,hy]) ?_).trans ?_
  · exact (mul_le_mul hqp (L.range x).2 hx.le (by norm_num)).trans_eq (by ring)
  rw [Real.log_mul (by positivity) hx.ne',Real.log_div hb'.ne' ha'.ne',
    center,center,e396_grid_log_node hX,e396_grid_log_node hX]
  have he' : (L.node (W.step x a):ℝ) =
      L.node x + (e396_grid_jump X H (π a.1) (π a.2.1) u:ℝ) := by exact_mod_cast he
  rw [he']
  have hf := e396_grid_jump_error L.pos L.top (π a.1) (π a.2.1) hu'
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hf)
    (by positivity : (0:ℝ) ≤ 4*X)).trans ?_
  · congr 1
    ring
  linarith only [e396JetRound_pitch L.pos L.top]
end
end

              
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {ι κ μ : Type} {H : E396Nil ι} {G : E396Nil κ} {Q : E396Nil μ}
    {T : H.Morphism G} {j : ι} {γ : ℝ → ι → ℝ}
    {q : H.Morphism Q} {S : (μ → ℝ) → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.paired (p : H.Plot) : C((E396Unit × ZMod p.D) × H.Space,ℝ) :=
  ⟨fun z => p.obs (z.1.1,z.1.2,z.2),p.obs.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.fromPaired {D : ℕ} (hD : 0 < D)
    (F : C((E396Unit × ZMod D) × H.Space,ℝ)) : H.Plot where
  D := D
  pos := hD
  obs := ⟨fun z => F ((z.1,z.2.1),z.2.2),F.continuous.comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))⟩

variable (h : E396Nil.KerLine T j γ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.KerLine.avgPlot (d : ℕ) (p : H.Plot) : H.Plot :=
  E396Nil.Plot.fromPaired p.pos (h.avg d p.paired)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avgPlot_fixed (hd : 0 < d) (hi : e396_intPoint (γ d))
    (p : H.Plot) (t : ℝ) (N : ℕ) (g : ℝ → ι → ℝ) :
    ((h.avgPlot d p).move (γ t)).eval N g = (h.avgPlot d p).eval N g := by
  funext n
  exact h.avg_invariant hd hi p.paired t (e396_unitPoint n N,n) (H.proj (g n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avgPlot_riemann [Finite ι] (d : ℕ) (p : H.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ (N : ℕ) (g : ℝ → ι → ℝ) (n : ℕ),
      |(𝔼 i ∈ range J, (p.move (γ (d*((i:ℝ)/J)))).eval N g n) -
        (h.avgPlot d p).eval N g n| < ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  filter_upwards [h.avg_riemann d p.paired ε hε] with J hJ N g n
  exact hJ (e396_unitPoint n N,n) (H.proj (g n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.avgPlot_descend (hs : E396WMap true Q.w H.w S)
    (hr : RightInverse S q.F) (hi : ∀ x, e396_intPoint x → e396_intPoint (S x))
    (he : ∀ x, ∃ t, S (q.F x) = H.mul x (γ t))
    (hd : 0 < d) (hγ : e396_intPoint (γ d)) (p : H.Plot) :
    ∃ b : Q.Plot, ∀ (N : ℕ) (g : ℝ → ι → ℝ),
      b.eval N (fun t => q.F (g t)) = (h.avgPlot d p).eval N g := by
  obtain ⟨B,hB⟩ := h.avg_descend hs hr hi he hd hγ p.paired
  refine ⟨E396Nil.Plot.fromPaired p.pos B,?_⟩
  intro N g
  funext n
  exact hB (e396_unitPoint n N,n) (g n)
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plot_expect_bound {m : ℕ} {u : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, n < m → |u n| ≤ C) :
    |𝔼 n ∈ range m, u n| ≤ C := by
  rcases (range m).eq_empty_or_nonempty with h|h
  · simpa [h] using hC
  exact (abs_expect_le _ _).trans (expect_le h fun n hn => hu n (mem_range.mp hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.tendsto (hf : E396Bound U N f) (hk : E396Bound U N k) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), f X n * k X n) (U : Filter α)
      (𝓝 (E396Inner U N f k)) := by
  obtain ⟨C,hC,h⟩ := hf.mul hk
  let F := fun X => 𝔼 n ∈ range (N X), f X n * k X n
  have he : ∀ᶠ X in (U : Filter α), F X ∈ Set.Icc (-C) C :=
    h.mono fun X hx => abs_le.mp (e396_plot_expect_bound hC hx)
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map F)
    (le_principal_iff.mpr he)
  exact tendsto_nhds_limUnder ⟨b,hb⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.comm (U : Ultrafilter α) (N : α → ℕ) (f k : α → ℕ → ℝ) :
    E396Inner U N f k = E396Inner U N k f := by
  simp only [E396Inner,mul_comm (f _ _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.zero_left (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :
    E396Inner U N 0 f = 0 := by
  apply Tendsto.limUnder_eq
  simpa only [Pi.zero_apply,zero_mul,expect_eq_sum_div_card,sum_const_zero,zero_div] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=(U : Filter α)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.zero_right (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :
    E396Inner U N f 0 = 0 := by rw [E396Inner.comm, E396Inner.zero_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.add_left (hf : E396Bound U N f) (hg : E396Bound U N g) (hk : E396Bound U N k) :
    E396Inner U N (f + g) k = E396Inner U N f k + E396Inner U N g k := by
  refine Tendsto.limUnder_eq ?_
  simpa only [Pi.add_apply,add_mul,expect_add_distrib] using
    (E396Inner.tendsto hf hk).add (E396Inner.tendsto hg hk)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.add_right (hf : E396Bound U N f) (hg : E396Bound U N g) (hk : E396Bound U N k) :
    E396Inner U N f (g + k) = E396Inner U N f g + E396Inner U N f k := by
  rw [E396Inner.comm, E396Inner.add_left hg hk hf, E396Inner.comm _ _ g, E396Inner.comm _ _ k]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.sub_left (hf : E396Bound U N f) (hg : E396Bound U N g) (hk : E396Bound U N k) :
    E396Inner U N (f - g) k = E396Inner U N f k - E396Inner U N g k := by
  refine Tendsto.limUnder_eq ?_
  simpa only [Pi.sub_apply,sub_mul,expect_sub_distrib] using
    (E396Inner.tendsto hf hk).sub (E396Inner.tendsto hg hk)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.sub_right (hf : E396Bound U N f) (hg : E396Bound U N g) (hk : E396Bound U N k) :
    E396Inner U N f (g - k) = E396Inner U N f g - E396Inner U N f k := by
  rw [E396Inner.comm, E396Inner.sub_left hg hk hf, E396Inner.comm _ _ g, E396Inner.comm _ _ k]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.smul_left (hf : E396Bound U N f) (hk : E396Bound U N k) (c : ℝ) :
    E396Inner U N (c • f) k = c * E396Inner U N f k := by
  refine Tendsto.limUnder_eq ?_
  simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_expect] using
    (E396Inner.tendsto hf hk).const_mul c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.smul_right (hf : E396Bound U N f) (hk : E396Bound U N k) (c : ℝ) :
    E396Inner U N f (c • k) = c * E396Inner U N f k := by
  rw [E396Inner.comm, E396Inner.smul_left hk hf, E396Inner.comm _ _ k]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.mul_left (U : Ultrafilter α) (N : α → ℕ) (f g k : α → ℕ → ℝ) :
    E396Inner U N (f * g) k = E396Inner U N f (g * k) := by
  simp only [E396Inner,Pi.mul_apply,mul_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.mono (hf : E396Bound U N f) (hk : E396Bound U N k)
    (hg : E396Bound U N g) (hl : E396Bound U N l)
    (h : ∀ᶠ X in (U : Filter α), ∀ n, n < N X → f X n * k X n ≤ g X n * l X n) :
    E396Inner U N f k ≤ E396Inner U N g l :=
  le_of_tendsto_of_tendsto (E396Inner.tendsto hf hk) (E396Inner.tendsto hg hl)
    (h.mono fun _ hx => expect_le_expect fun n hn => hx n (mem_range.mp hn))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.nonneg (hf : E396Bound U N f) : 0 ≤ E396Inner U N f f :=
  ge_of_tendsto (E396Inner.tendsto hf hf)
    (Eventually.of_forall fun _ => expect_nonneg fun _ _ => mul_self_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.cauchy (hf : E396Bound U N f) (hk : E396Bound U N k) :
    (E396Inner U N f k)^2 ≤ E396Inner U N f f * E396Inner U N k k := by
  refine le_of_tendsto_of_tendsto ((E396Inner.tendsto hf hk).pow 2)
    ((E396Inner.tendsto hf hf).mul (E396Inner.tendsto hk hk)) (Eventually.of_forall fun X => ?_)
  simpa only [sq] using expect_mul_sq_le_sq_mul_sq (range (N X)) (f X) (k X)
end
end

               
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k l : α → ℕ → ℝ}

                                                                        
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.of_averages (hk : E396Bound U N k) (hl : E396Bound U N l)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (J : ℕ) (u : ℕ → α → ℕ → ℝ), 0 < J ∧
      (∀ i, E396Bound U N (u i)) ∧ (∀ i, E396Inner U N (u i) k = E396Inner U N f k) ∧
      ∀ᶠ X in (U : Filter α), ∀ n, n < N X → |(𝔼 i ∈ range J, u i X n) - l X n| ≤ ε) :
    E396Inner U N f k = E396Inner U N l k := by
  by_contra hn
  let δ := |E396Inner U N f k - E396Inner U N l k|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hk' := hk
  obtain ⟨C,hC,hb⟩ := hk'
  let ε := δ / (C+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨J,u,hJ,hu,he,happ⟩ := h ε hε
  let A (i : ℕ) (X : α) := 𝔼 n ∈ range (N X), u i X n * k X n
  have ha (i : ℕ) : Tendsto (A i) (U : Filter α) (𝓝 (E396Inner U N f k)) := by
    rw [← he i]
    exact E396Inner.tendsto (hu i) hk
  have ht : Tendsto (fun X => 𝔼 i ∈ range J, A i X) (U : Filter α) (𝓝 (E396Inner U N f k)) := by
    have hh := (tendsto_finsetSum (f:=A) (range J) (fun i _ => ha i)).div_const (J:ℝ)
    have hconst : (𝔼 _i ∈ range J, E396Inner U N f k) = E396Inner U N f k :=
      expect_const (by simpa using hJ.ne') _
    simp only [expect_eq_sum_div_card,card_range] at hconst ⊢
    rwa [hconst] at hh
  have hh : δ ≤ ε*C := by
    refine le_of_tendsto (ht.sub (E396Inner.tendsto hl hk)).abs ?_
    filter_upwards [happ,hb] with X hu hk
    unfold A
    rw [expect_comm,← expect_sub_distrib]
    apply e396_plot_expect_bound (by positivity)
    intro n hn
    rw [← expect_mul,← sub_mul,abs_mul]
    exact mul_le_mul (hu n hn) (hk n hn) (abs_nonneg _) hε.le
  have he' : ε*(C+1) = δ := div_mul_cancel₀ _ (by positivity : C+1 ≠ 0)
  linarith

variable {ι κ : Type} [Fintype ι] {G : E396Nil ι} {H : E396Nil κ}
    {T : G.Morphism H} {j : ι} {γ : ℝ → ι → ℝ}
    {g : α → ℝ → ι → ℝ} (h : E396Nil.KerLine T j γ) {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.inner_avgPlot (d : ℕ) (p : G.Plot)
    (hk : E396Bound U N k)
    (hi : ∀ t, E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X)) k =
      E396Inner U N (fun X => p.eval (N X) (g X)) k) :
    E396Inner U N (fun X => p.eval (N X) (g X)) k =
      E396Inner U N (fun X => (h.avgPlot d p).eval (N X) (g X)) k := by
  refine E396Inner.of_averages hk ((h.avgPlot d p).bound _ _ _) ?_
  intro ε hε
  obtain ⟨J,hJ,happrox⟩ := ((eventually_gt_atTop 0).and (h.avgPlot_riemann d p ε hε)).exists
  let a (i : ℕ) := (d:ℝ)*((i:ℝ)/J)
  exact ⟨J,fun i X => (p.move (γ (a i))).eval (N X) (g X),hJ,
    fun i => (p.move (γ (a i))).bound _ _ _,fun i => hi (a i),
    Eventually.of_forall fun _ _ _ => (happrox _ _ _).le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.inner_avgPlot_self (hd : 0 < d) (hi : e396_intPoint (γ d))
    (hf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (p : G.Plot) :
    E396Inner U N (fun X => p.eval (N X) (g X))
      (fun X => (h.avgPlot d p).eval (N X) (g X)) =
    E396Inner U N (fun X => (h.avgPlot d p).eval (N X) (g X))
      (fun X => (h.avgPlot d p).eval (N X) (g X)) := by
  refine h.inner_avgPlot d p ((h.avgPlot d p).bound _ _ _) ?_
  intro t
  have he := hf.inner_move hN hg p (h.avgPlot d p) (γ t)
  simp_rw [h.avgPlot_fixed hd hi] at he
  exact he
end
end

                   
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {j : ι} {γ : ℝ → ι → ℝ}

                                                                         
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.KerLine.reduce_plots
    (hl : E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ)
    (hg : G.Strong U N g) (sg : ∀ X, G.Seq (g X)) (hN : Tendsto N (U : Filter α) atTop)
    (hi : ∀ (p : G.Plot) (r : H.Plot) (t : ℝ),
      E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X)) (fun X => r.eval (N X) (h X)) =
      E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => r.eval (N X) (h X))) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q : E396Nil μ) (q : G.Morphism Q),
      Fintype.card μ < Fintype.card ι ∧ (∀ d, (∀ i, G.w i < d) → ∀ i, Q.w i < d) ∧
      q.Submersion ∧ ∀ p : G.Plot, ∃ b : Q.Plot,
        (∀ r : H.Plot, E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => r.eval (N X) (h X)) =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t))) (fun X => r.eval (N X) (h X))) ∧
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => b.eval (N X) (fun t => q.F (g X t))) =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t)))
           (fun X => b.eval (N X) (fun t => q.F (g X t))) := by
  obtain ⟨d,hd,hγ⟩ := hl.period
  obtain ⟨Q,q,S,_,hw,hq,hs,hr,hz,he,_⟩ := hl.quotient (E396Nil.Morphism.filtered_trivial G)
  refine ⟨_,inferInstance,inferInstance,Q,q,Fintype.card_subtype_lt (x:=j) (not_not.mpr rfl),
    fun _ h i => (hw i).trans_lt (h i.val),⟨hq,S,hs,hr⟩,?_⟩
  intro p
  obtain ⟨b,hb⟩ := hl.avgPlot_descend hs hr hz he hd hγ p
  refine ⟨b,?_⟩
  simp_rw [hb]
  exact ⟨fun r => hl.inner_avgPlot d p (r.bound _ _ _) (hi p r),
    hl.inner_avgPlot_self hd hγ hg.noFlat hN sg p⟩
end
end

                
section
open Filter Function Finset Topology
section

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {T : H.Morphism G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.packet (p : G.Plot) (hT : T.Filtered)
    {F : ℝ → ι → ℝ} (hF : G.Seq F)
    {M : ℕ} (hM : 0 < M) {y : ZMod M → ι → ℝ} (hy : ∀ b, e396_ratPoint (y b)) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d →
      ∃ (q : (H.rescale d).Plot) (c : ZMod q.D → ι → ℝ) (hq : p.D ∣ q.D),
        (∀ b, e396_ratPoint (c b)) ∧ (∀ n : ℕ, c n = y n) ∧
        ∀ (t : E396Unit) (b : ZMod q.D) x, q.obs (t,b,(H.rescale d).proj x) =
          p.obs (t,ZMod.castHom hq (ZMod p.D) b,
            G.proj (G.mul (G.mul (F t) (T.F ((H.rescaleCover d).F x))) (c b))) := by
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨D,hD,_,hv⟩ := T.packet hT y hy 1 Nat.zero_lt_one
  refine ⟨D,hD,?_⟩
  intro d hd hD'
  choose π hπ hp using hv d hd hD'
  let m := p.D * M
  have := (H.rescale d).instT2
  let : CompactSpace (H.rescale d).Space := (H.rescale d).instCompact
  let ρ := ZMod.castHom (show M ∣ m from dvd_mul_left _ _) (ZMod M)
  let σ := ZMod.castHom (show p.D ∣ m from dvd_mul_right _ _) (ZMod p.D)
  let A : C(ZMod m, C((H.rescale d).Space,G.Space)) :=
    ⟨fun b => ⟨π (ρ b),hπ _⟩,continuous_of_discreteTopology⟩
  let B : E396Unit × ZMod m × (H.rescale d).Space → ℝ :=
    fun z => p.obs (z.1,σ z.2.1,G.act (F z.1) (A z.2.1 z.2.2))
  have hB : Continuous B := by
    have hσ : Continuous σ := continuous_of_discreteTopology
    have hF' : Continuous (fun t : E396Unit => F (t:ℝ)) := hF.continuous.comp continuous_subtype_val
    exact p.obs.continuous.comp (continuous_fst.prodMk
      ((hσ.comp (continuous_fst.comp continuous_snd)).prodMk
        (G.continuous_act.comp ((hF'.comp continuous_fst).prodMk
          ((A.continuous.comp (continuous_fst.comp continuous_snd)).eval
            (continuous_snd.comp continuous_snd))))))
  let q : (H.rescale d).Plot := ⟨m,Nat.mul_pos p.pos hM,⟨B,hB⟩⟩
  refine ⟨q,fun b => y (ρ b),dvd_mul_right _ _,fun b => hy _,?_,?_⟩
  · intro n
    change y (ρ n) = y n
    rw [map_natCast]
  intro t b x
  change p.obs (t,σ b,G.act (F t) (π (ρ b) ((H.rescale d).proj x))) = _
  rw [hp,G.act_proj,← G.assoc]

end
end

               
section
open Filter Function Finset Topology
section

variable {α : Type*} {ι κ : Type} [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {T : H.Morphism G}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {l r : α → ℝ → ι → ℝ} {M d : ℕ} {y : ZMod M → ι → ℝ}
    {F : ℝ → ι → ℝ} {p : G.Plot} {q : (H.rescale d).Plot}
    {c : ZMod q.D → ι → ℝ} {hq : p.D ∣ q.D}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.packet_move (hc : ∀ n : ℕ, c n = y n)
    (hp : ∀ (t : E396Unit) (b : ZMod q.D) x, q.obs (t,b,(H.rescale d).proj x) =
          p.obs (t,ZMod.castHom hq (ZMod p.D) b,
            G.proj (G.mul (G.mul (F t) (T.F ((H.rescaleCover d).F x))) (c b))))
    {z : ι → ℝ} {v : κ → ℝ} (hv : T.F ((H.rescaleCover d).F v) = z)
    (t : E396Unit) (n : ℕ) (x : κ → ℝ) :
    (q.move v).obs (t,n,(H.rescale d).proj ((H.rescaleCover d).F.symm x)) =
      p.obs (t,n,G.act (F t) (G.act z (G.act (T.F x) (G.proj (y n))))) := by
  change q.obs (t,n,(H.rescale d).act v ((H.rescale d).proj ((H.rescaleCover d).F.symm x))) = _
  rw [(H.rescale d).act_proj,hp,map_natCast,hc,(H.rescaleCover d).mul,
    T.mul,hv,Equiv.apply_symm_apply,G.act_proj,G.act_proj,G.act_proj,G.assoc,G.assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.track_move
    (he : ∀ᶠ X in (U : Filter α), ∀ t,
      g X t = G.mul (G.mul (l X t) (T.F (h X t))) (r X t))
    (hr : ∀ᶠ X in (U : Filter α), ∀ n : ℤ, G.proj (r X n) = G.proj (y n))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X →
      ∀ b : ZMod p.D, ∀ x : G.Space, let t := e396_unitPoint n (N X)
      |p.obs (t,b,G.act (l X n) x) - p.obs (t,b,G.act (F t) x)| ≤ ε)
    (hc : ∀ n : ℕ, c n = y n)
    (hp : ∀ (t : E396Unit) (b : ZMod q.D) x, q.obs (t,b,(H.rescale d).proj x) =
          p.obs (t,ZMod.castHom hq (ZMod p.D) b,
            G.proj (G.mul (G.mul (F t) (T.F ((H.rescaleCover d).F x))) (c b))))
    (z : ι → ℝ) (v : κ → ℝ) (hz : ∀ a, G.mul z a = G.mul a z)
    (hv : T.F ((H.rescaleCover d).F v) = z) :
    E396Close U N (fun X => (p.move z).eval (N X) (g X))
      (fun X => (q.move v).eval (N X) (H.unscale d h X)) := by
  intro ε hε
  filter_upwards [he,hr,hl ε hε] with X he hr hl n hn
  have hr' : G.proj (r X n) = G.proj (y n) := by
    simpa only [Int.cast_natCast] using hr n
  have hq' := E396Nil.Plot.packet_move hc hp hv (e396_unitPoint n (N X)) n (h X n)
  change |(p.move z).eval (N X) (g X) n -
    (q.move v).obs (e396_unitPoint n (N X),n,
      (H.rescale d).proj ((H.rescaleCover d).F.symm (h X n)))| ≤ ε
  rw [hq',move_eval,he,← G.act_proj,G.act_mul,hr',← G.act_mul z,hz,G.act_mul]
  exact hl n hn _ _

end
end

              
section
open Filter Function Finset Topology
section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {T : H.Morphism G}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {f : α → ℕ → ℝ}

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.pull_full (ha : T.Track U N g h) (hT : T.Filtered) (p : G.Plot) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∃ q : (H.rescale d).Plot,
      E396Close U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (H.unscale d h X)) ∧
      (∀ z v, (∀ a, G.mul z a = G.mul a z) → T.F ((H.rescaleCover d).F v) = z →
        E396Close U N (fun X => (p.move z).eval (N X) (g X))
          (fun X => (q.move v).eval (N X) (H.unscale d h X))) ∧
      ∃ (F : ℝ → ι → ℝ) (y : ZMod q.D → ι → ℝ) (hq : p.D ∣ q.D),
        G.Seq F ∧ (∀ b, e396_ratPoint (y b)) ∧
        ∀ (t : E396Unit) (b : ZMod q.D) x, q.obs (t,b,(H.rescale d).proj x) =
          p.obs (t,ZMod.castHom hq (ZMod p.D) b,
            G.proj (G.mul (G.mul (F t) (T.F ((H.rescaleCover d).F x))) (y b))) := by
  obtain ⟨l,r,hl,hr,he⟩ := ha
  obtain ⟨M,hM,y,hy,hr'⟩ := hr.periodic
  obtain ⟨F,hF,hl'⟩ := hl.plot p
  obtain ⟨D,hD,hp⟩ := p.packet hT hF hM hy
  refine ⟨D,hD,?_⟩
  intro d hd hD'
  obtain ⟨q,c,hq,hc,hc',hp'⟩ := hp d hd hD'
  have hm := E396Nil.Plot.track_move he hr' hl' hc' hp'
  refine ⟨q,?_,hm,F,c,hq,hF,hc,hp'⟩
  simpa only [E396Nil.Plot.move_zero] using hm 0 0
    (by intro a; rw [G.zero_mul,G.mul_zero]) (by rw [(H.rescaleCover d).zero,T.zero])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.pull_move (ha : T.Track U N g h) (hT : T.Filtered) (p : G.Plot) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∃ q : (H.rescale d).Plot,
      E396Close U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (H.unscale d h X)) ∧
      ∀ z v, (∀ a, G.mul z a = G.mul a z) → T.F ((H.rescaleCover d).F v) = z →
        E396Close U N (fun X => (p.move z).eval (N X) (g X))
          (fun X => (q.move v).eval (N X) (H.unscale d h X)) := by
  obtain ⟨D,hD,hq⟩ := ha.pull_full hT p
  refine ⟨D,hD,fun d hd hD' => ?_⟩
  obtain ⟨q,hq',hm,_⟩ := hq d hd hD'
  exact ⟨q,hq',hm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.pull (ha : T.Track U N g h) (hT : T.Filtered) (p : G.Plot) :
    ∃ D : ℕ, 0 < D ∧ ∀ d : ℕ, 0 < d → D ∣ d → ∃ q : (H.rescale d).Plot,
      E396Close U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (H.unscale d h X)) ∧
      ∃ (F : ℝ → ι → ℝ) (y : ZMod q.D → ι → ℝ) (hq : p.D ∣ q.D),
        G.Seq F ∧ (∀ b, e396_ratPoint (y b)) ∧
        ∀ (t : E396Unit) (b : ZMod q.D) x, q.obs (t,b,(H.rescale d).proj x) =
          p.obs (t,ZMod.castHom hq (ZMod p.D) b,
            G.proj (G.mul (G.mul (F t) (T.F ((H.rescaleCover d).F x))) (y b))) := by
  obtain ⟨D,hD,hq⟩ := ha.pull_full hT p
  refine ⟨D,hD,fun d hd hD' => ?_⟩
  obtain ⟨q,hq',_,hp⟩ := hq d hd hD'
  exact ⟨q,hq',hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.track (hf : G.View U N g f) (hT : T.Filtered) (ha : T.Track U N g h) :
    H.Sees U N h f := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨D,hD,hq⟩ := ha.pull_move hT p
  obtain ⟨q,hq',_⟩ := hq D hD dvd_rfl
  exact ⟨D,hD,q,hp.trans hq'⟩

end
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n| ≤ A)
    (hk : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |k X n| ≤ B) :
    |E396Inner U N f k| ≤ A * B := by
  refine le_of_tendsto (E396Inner.tendsto (E396Bound.of_le hA hf) (E396Bound.of_le hB hk)).abs ?_
  filter_upwards [hf,hk] with X hf hk
  refine e396_plot_expect_bound (mul_nonneg hA hB) fun n hn => ?_
  rw [abs_mul]
  exact mul_le_mul (hf n hn) (hk n hn) (abs_nonneg _) hA

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.sub_bound (hg : E396Bound U N g) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (he : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n - g X n| ≤ ε)
    (hk : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |k X n| ≤ B) :
    |E396Inner U N f k - E396Inner U N g k| ≤ ε * B := by
  have hd : E396Bound U N (f-g) := ⟨ε,hε,he⟩
  have hf : E396Bound U N f := by simpa only [sub_add_cancel] using hd.add hg
  rw [← E396Inner.sub_left hf hg (E396Bound.of_le hB hk)]
  exact E396Inner.bound (f:=f-g) hε hB he hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.congr_left (hc : E396Close U N f g) (hg : E396Bound U N g)
    (hk : E396Bound U N k) : E396Inner U N f k = E396Inner U N g k := by
  obtain ⟨B,hB,hk⟩ := hk
  by_contra hn
  let δ := |E396Inner U N f k - E396Inner U N g k|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hn)
  have he : 0 < δ / (B + 1) := by positivity
  have hh : δ ≤ δ / (B + 1) * B := E396Inner.sub_bound hg he.le hB (hc _ he) hk
  have ht := mul_lt_mul_of_pos_left (lt_add_one B) he
  rw [div_mul_cancel₀ _ (by positivity)] at ht
  exact (not_lt_of_ge hh) ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.congr_right (hk : E396Bound U N k) (hc : E396Close U N f g)
    (hg : E396Bound U N g) : E396Inner U N k f = E396Inner U N k g := by
  rw [E396Inner.comm _ _ k f,E396Inner.comm _ _ k g]
  exact E396Inner.congr_left hc hg hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.congr (hc : E396Close U N f g) (hd : E396Close U N k l)
    (hg : E396Bound U N g) (hl : E396Bound U N l) :
    E396Inner U N f k = E396Inner U N g l :=
  (E396Inner.congr_left hc hg (hd.bound hl)).trans (E396Inner.congr_right hg hd hl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.tendsto_left {β : Type*} {L : Filter β} {v : β → α → ℕ → ℝ}
    (hf : E396Bound U N f) (hk : E396Bound U N k)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X →
      |v i X n - f X n| ≤ ε) :
    Tendsto (fun i => E396Inner U N (v i) k) L (𝓝 (E396Inner U N f k)) := by
  obtain ⟨B,hB,hk⟩ := hk
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have he : 0 < δ / (B + 1) := by positivity
  have ht := mul_lt_mul_of_pos_left (lt_add_one B) he
  rw [div_mul_cancel₀ _ (by positivity)] at ht
  filter_upwards [h _ he] with i hi
  rw [Real.dist_eq]
  exact (E396Inner.sub_bound hf he.le hB hi hk).trans_lt ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.tendsto_right {β : Type*} {L : Filter β} {v : β → α → ℕ → ℝ}
    (hf : E396Bound U N f) (hk : E396Bound U N k)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X →
      |v i X n - k X n| ≤ ε) :
    Tendsto (fun i => E396Inner U N f (v i)) L (𝓝 (E396Inner U N f k)) := by
  simp_rw [E396Inner.comm U N f]
  exact E396Inner.tendsto_left hk hf h
end
end

                   
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    {G : E396Nil ι} {H : E396Nil κ} {A : E396Nil μ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {a : α → ℝ → μ → ℝ} {T : A.Morphism G} {S : A.Morphism H}

omit [Fintype ι] [Fintype κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.plot_pull (p : G.Plot) (q : H.Plot) (r s : A.Plot)
    (hp : E396Close U N (fun X => p.eval (N X) (g X)) (fun X => r.eval (N X) (a X)))
    (hq : E396Close U N (fun X => q.eval (N X) (h X)) (fun X => s.eval (N X) (a X))) :
    E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (h X)) =
      E396Inner U N (fun X => r.eval (N X) (a X)) (fun X => s.eval (N X) (a X)) :=
  E396Inner.congr hp hq (r.bound _ _ _) (s.bound _ _ _)

variable [DecidableEq μ]

                                                                       
                                                                    
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.invariant_pair
    (ht : T.Track U N g a) (hs : S.Track U N h a) (hT : T.Filtered) (hS : S.Filtered)
    (hσ : A.Strong U N a) (ha : ∀ X, A.Seq (a X)) (hN : Tendsto N (U : Filter α) atTop)
    (p : G.Plot) (q : H.Plot) (z : ι → ℝ) (w : κ → ℝ)
    (hz : ∀ b, G.mul z b = G.mul b z) (hw : ∀ b, H.mul w b = H.mul b w)
    (hy : ∃ y, T.F y = z ∧ S.F y = w) :
    E396Inner U N (fun X => (p.move z).eval (N X) (g X))
      (fun X => (q.move w).eval (N X) (h X)) =
      E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (h X)) := by
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨D,hD,hp⟩ := ht.pull_move hT p
  obtain ⟨E,hE,hq⟩ := hs.pull_move hS q
  let d := D * E
  have hd : 0 < d := Nat.mul_pos hD hE
  obtain ⟨r,hr,hr'⟩ := hp d hd (dvd_mul_right _ _)
  obtain ⟨s,hs,hs'⟩ := hq d hd (dvd_mul_left _ _)
  let v := (A.rescaleCover d).F.symm y
  have hv : (A.rescaleCover d).F v = y := (A.rescaleCover d).F.apply_symm_apply _
  have hrz := hr' z v hz (by rw [hv,hy])
  have hsw := hs' w v hw (by rw [hv,hy'])
  refine (E396Inner.plot_pull _ _ _ _ hrz hsw).trans ?_
  refine Eq.trans ?_ (E396Inner.plot_pull _ _ _ _ hr hs).symm
  exact (hσ.rescale d).noFlat.inner_move hN (fun X => (ha X).rescale d) r s v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.invariant_line
    (ht : T.Track U N g a) (hs : S.Track U N h a) (hT : T.Submersion) (hS : S.Submersion)
    (hj : Injective fun x => (T.F x,S.F x)) (hni : ¬ Injective S.F)
    (hσ : A.Strong U N a) (ha : ∀ X, A.Seq (a X)) (hN : Tendsto N (U : Filter α) atTop) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ ∧
      ∀ (p : G.Plot) (q : H.Plot) (t : ℝ),
        E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X)) (fun X => q.eval (N X) (h X)) =
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (h X)) := by
  obtain ⟨fT,R,_,hR⟩ := hT
  obtain ⟨fS,P,hP,hr⟩ := hS
  obtain ⟨j,γ,hγ,hy⟩ := T.project_line_of_injective S hR hP hr hj hni
  refine ⟨j,γ,hγ,?_⟩
  intro p q t
  simpa only [q.move_zero] using ht.invariant_pair hs fT fS hσ ha hN p q (γ t) 0 (hγ.central t)
    (fun b => (H.zero_mul b).trans (H.mul_zero b).symm) (hy t)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.invariant_of_not_image [DecidableEq ι] [DecidableEq κ]
    (hσ : G.Strong U N g) (hτ : H.Strong U N h)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hn : ¬ G.Image H U N g h) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ ∧
      ∀ (p : G.Plot) (q : H.Plot) (t : ℝ),
        E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X)) (fun X => q.eval (N X) (h X)) =
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (h X)) := by
  obtain ⟨ν,hν,dν,B,b,L,R,hb,hb',hl,hr,hj,ht,hu⟩ := hσ.joint hτ hg hh
  exact ht.invariant_line hu hl hr hj (fun hi => hn (image_of_joint hl hr hi ht hu)) hb hb' hN



                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.invariant_of_not_image_rescale [DecidableEq ι] [DecidableEq κ]
    (hσ : G.Strong U N g) (hτ : H.Strong U N h)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hn : ¬ G.Image H U N g h) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ ∧
      ∀ (d : ℕ) (p : G.Plot) (r : (H.rescale d).Plot) (t : ℝ),
        E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X))
          (fun X => r.eval (N X) (H.unscale d h X)) =
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => r.eval (N X) (H.unscale d h X)) := by
  obtain ⟨ν,hν,dν,B,b,L,R,hb,hb',hl,hr,hj,ht,hu⟩ := hσ.joint hτ hg hh
  obtain ⟨j,γ,hγ,hy⟩ := line_of_joint hl hr hj ht hu hn
  refine ⟨j,γ,hγ,?_⟩
  intro d p r t
  obtain ⟨Q,hQ,_,hq⟩ := H.match_unscale (g:=h) (U:=U) (N:=N) d
  have he := hq.chain hu hQ.1 hr.1
  obtain ⟨y,hy,hy'⟩ := hy t
  have hm : (R.chain hQ.1 hr.1).F y = 0 := by
    change Q.F (R.F y) = 0
    rw [hy',Q.zero]
  have h0 (x) : (H.rescale d).mul 0 x = (H.rescale d).mul x 0 :=
    ((H.rescale d).zero_mul x).trans ((H.rescale d).mul_zero x).symm
  simpa only [r.move_zero] using ht.invariant_pair he hl.1 (hQ.chain hr).1 hb hb' hN p r
    (γ t) 0 (hγ.central t) h0 ⟨y,hy,hm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.invariant_of_not_image_sees [DecidableEq ι] [DecidableEq κ]
    (hσ : G.Strong U N g) (hτ : H.Strong U N h)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hn : ¬ G.Image H U N g h) :
    ∃ j γ, E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ ∧
      ∀ (p : G.Plot) (f : α → ℕ → ℝ), H.Sees U N h f → ∀ t : ℝ,
        E396Inner U N (fun X => (p.move (γ t)).eval (N X) (g X)) f =
        E396Inner U N (fun X => p.eval (N X) (g X)) f := by
  obtain ⟨j,γ,hγ,he⟩ := hσ.invariant_of_not_image_rescale hτ hg hh hN hn
  refine ⟨j,γ,hγ,?_⟩
  rintro p f ⟨d,_,r,hf⟩ t
  rw [E396Inner.congr_right ((p.move (γ t)).bound U N g) hf (r.bound _ _ _),
    E396Inner.congr_right (p.bound U N g) hf (r.bound _ _ _)]
  exact he d p r t
end
end

               
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.reduce_image
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q : E396Nil μ) (q : G.Morphism Q),
      Fintype.card μ < Fintype.card ι ∧ (∀ d, (∀ i, G.w i < d) → ∀ i, Q.w i < d) ∧
      q.Submersion ∧ ∀ p : G.Plot, ∃ b : Q.Plot,
        (∀ r : H.Plot, E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => r.eval (N X) (h X)) =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t))) (fun X => r.eval (N X) (h X))) ∧
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => b.eval (N X) (fun t => q.F (g X t))) =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t)))
           (fun X => b.eval (N X) (fun t => q.F (g X t))) := by
  obtain ⟨j,γ,hl,hi⟩ := hg.invariant_of_not_image hh sg sh hN hne
  exact hl.reduce_plots hg sg hN hi
end
end

              
section
open Filter Function Finset Topology
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}
    {f k l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.add (h : E396Close U N f k) {u v} (h' : E396Close U N u v) :
    E396Close U N (f+u) (k+v) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with X he he' n hn
  simp only [Pi.add_apply,add_sub_add_comm (f X n) (u X n)]
  exact (abs_add_le _ _).trans ((add_le_add (he n hn) (he' n hn)).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Close.smul (h : E396Close U N f k) (c : ℝ) :
    E396Close U N (c • f) (c • k) := by
  intro ε hε
  filter_upwards [h (ε/(|c|+1)) (by positivity)] with X he n hn
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul]
  have h' := (le_div_iff₀ (by positivity : 0 < |c|+1)).mp (he n hn)
  nlinarith only [h',abs_nonneg (f X n-k X n)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.direct (p : G.Plot) :
    G.View U N g (fun X => p.eval (N X) (g X)) := ⟨p,.refl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.congr (hf : G.View U N g f) (h : E396Close U N f k) :
    G.View U N g k := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,h.symm.trans hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.change (p : G.Plot) {M : ℕ} (_hm : 0 < M) (h : p.D ∣ M) :
    C(E396Unit × ZMod M × G.Space,ℝ) := by
  letI : NeZero M := ⟨_hm.ne'⟩
  letI : NeZero p.D := ⟨p.pos.ne'⟩
  have hc : Continuous (ZMod.castHom h (ZMod p.D)) := continuous_of_discreteTopology
  exact ⟨fun z => p.obs (z.1,ZMod.castHom h (ZMod p.D) z.2.1,z.2.2),
    p.obs.continuous.comp (continuous_fst.prodMk
      ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.change_nat (p : G.Plot) {M : ℕ} (hm : 0 < M) (h : p.D ∣ M)
    (t : E396Unit) (n : ℕ) (x : G.Space) :
    p.change hm h (t,n,x) = p.obs (t,n,x) := by
  change p.obs (t,ZMod.castHom h (ZMod p.D) (n:ZMod M),x) = _
  rw [map_natCast]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.add (hf : G.View U N g f) (hk : G.View U N g k) :
    G.View U N g (f+k) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hk
  let M := p.D*q.D
  have hm : 0 < M := Nat.mul_pos p.pos q.pos
  let r : G.Plot := ⟨M,hm,p.change hm (dvd_mul_right _ _)+q.change hm (dvd_mul_left _ _)⟩
  refine ⟨r,?_⟩
  have he : (fun X => r.eval (N X) (g X)) = (fun X => p.eval (N X) (g X)) +
      (fun X => q.eval (N X) (g X)) := by
    funext X n
    simp only [r,Plot.eval,ContinuousMap.add_apply,Plot.change_nat,Pi.add_apply]
  rw [he]
  exact hp.add hq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.smul (hf : G.View U N g f) (c : ℝ) :
    G.View U N g (c • f) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨⟨p.D,p.pos,c • p.obs⟩,hp.smul c⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.zero : G.View U N g 0 := ⟨⟨1,by decide,0⟩,.refl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.sub (hf : G.View U N g f) (hk : G.View U N g k) :
    G.View U N g (f-k) := by simpa [sub_eq_add_neg] using hf.add (hk.smul (-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.pull (p : G.Plot) (π : H.Space → G.Space) (hπ : Continuous π) : H.Plot :=
  ⟨p.D,p.pos,⟨fun z => p.obs (z.1,z.2.1,π z.2.2),p.obs.continuous.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (hπ.comp (continuous_snd.comp continuous_snd))))⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.pull (hf : G.View U N g f) {h : α → ℝ → κ → ℝ}
    (π : H.Space → G.Space) (hπ : Continuous π)
    (he : ∀ X t, π (H.proj (h X t)) = G.proj (g X t)) : H.View U N h f := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p.pull π hπ,?_⟩
  have hq : (fun X => (p.pull π hπ).eval (N X) (h X)) = (fun X => p.eval (N X) (g X)) := by
    funext X n
    change p.obs (_,_,π (H.proj (h X n))) = _
    rw [he]
    rfl
  rwa [hq]

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.sees (hf : G.View U N g f) : G.Sees U N g f :=
  ⟨1,by decide,hf.pull (G.rescaleCover 1).down (G.rescaleCover 1).down_cont
    (fun X t => by rw [unscale,Cover.down_proj,Equiv.apply_symm_apply])⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.larger_cover (G : E396Nil ι) {c d : ℕ} (hc : 0 < c) (hd : 0 < d) (h : c ∣ d) :
    ∃ π : (G.rescale d).Space → (G.rescale c).Space, Continuous π ∧ ∀ x,
      π ((G.rescale d).proj ((G.rescaleCover d).F.symm x)) =
        (G.rescale c).proj ((G.rescaleCover c).F.symm x) := by
  exact ⟨_,(G.rescaleTower hd hc h).down_cont,G.rescaleTower_down hd hc h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.larger (hf : G.Sees U N g f) :
    ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, 0 < m → d ∣ m → (G.rescale m).View U N (G.unscale m g) f := by
  obtain ⟨d,hd,hf⟩ := hf
  refine ⟨d,hd,fun m hm hdm => ?_⟩
  obtain ⟨π,hπ,he⟩ := G.larger_cover hd hm hdm
  exact hf.pull π hπ fun X t => he _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.add (hf : G.Sees U N g f) (hk : G.Sees U N g k) :
    G.Sees U N g (f+k) := by
  obtain ⟨d,hd,hf⟩ := hf.larger
  obtain ⟨e,he,hk⟩ := hk.larger
  have hp := Nat.mul_pos hd he
  exact ⟨_,hp,(hf _ hp (dvd_mul_right _ _)).add (hk _ hp (dvd_mul_left _ _))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.smul (hf : G.Sees U N g f) (c : ℝ) : G.Sees U N g (c • f) := by
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨d,hd,hf.smul c⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.sub (hf : G.Sees U N g f) (hk : G.Sees U N g k) :
    G.Sees U N g (f-k) := by simpa [sub_eq_add_neg] using hf.add (hk.smul (-1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.zero : G.Sees U N g 0 := View.zero.sees
end
end

                   
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α} {N : α → ℕ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.reduce_image_sees
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q : E396Nil μ) (q : G.Morphism Q),
      Fintype.card μ < Fintype.card ι ∧ (∀ d, (∀ i, G.w i < d) → ∀ i, Q.w i < d) ∧
      q.Submersion ∧ ∀ p : G.Plot, ∃ b : Q.Plot,
        (∀ f, H.Sees U N h f → E396Inner U N (fun X => p.eval (N X) (g X)) f =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t))) f) ∧
        E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => b.eval (N X) (fun t => q.F (g X t))) =
         E396Inner U N (fun X => b.eval (N X) (fun t => q.F (g X t)))
           (fun X => b.eval (N X) (fun t => q.F (g X t))) := by
  obtain ⟨j,γ,hl,hi⟩ := hg.invariant_of_not_image_sees hh sg sh hN hne
  obtain ⟨d,hd,hγ⟩ := hl.period
  obtain ⟨Q,q,S,_,hw,hq,hs,hr,hz,he,_⟩ := hl.quotient (E396Nil.Morphism.filtered_trivial G)
  refine ⟨_,inferInstance,inferInstance,Q,q,Fintype.card_subtype_lt (x:=j) (not_not.mpr rfl),
    fun _ h i => (hw i).trans_lt (h i.val),⟨hq,S,hs,hr⟩,?_⟩
  intro p
  obtain ⟨b,hb⟩ := hl.avgPlot_descend hs hr hz he hd hγ p
  refine ⟨b,?_⟩
  simp_rw [hb]
  exact ⟨fun f hf => hl.inner_avgPlot d p hf.bound (hi p f hf),
    hl.inner_avgPlot_self hd hγ hg.noFlat hN sg p⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.reduce_sees
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) {f : α → ℕ → ℝ} (hf : G.Sees U N g f) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (Q : E396Nil μ)
      (a : α → ℝ → μ → ℝ) (b : α → ℕ → ℝ),
      Fintype.card μ < Fintype.card ι ∧ (∀ d, (∀ i, G.w i < d) → ∀ i, Q.w i < d) ∧
      Q.Strong U N a ∧ (∀ X, Q.Seq (a X)) ∧ Q.Image G U N a g ∧ Q.Sees U N a b ∧
      (∀ k, H.Sees U N h k → E396Inner U N f k = E396Inner U N b k) ∧
      E396Inner U N f b = E396Inner U N b b := by
  obtain ⟨m,_,p,hp⟩ := hf
  have hn : ¬ (G.rescale m).Image H U N (G.unscale m g) h :=
    fun h => hne ((G.match_rescale _).image.trans h)
  obtain ⟨μ,fi,de,Q,q,hcard,hw,hq,hb⟩ :=
    (hg.rescale m).reduce_image_sees hh (fun X => (sg X).rescale m) sh hN hn
  obtain ⟨b,hb,hb'⟩ := hb p
  let a := fun X t => q.F (G.unscale m g X t)
  let B := fun X => b.eval (N X) (a X)
  have he : Q.Image (G.rescale m) U N a (G.unscale m g) :=
    ⟨q,hq,Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl)⟩
  obtain ⟨ht,S,hs,hr⟩ := hq
  refine ⟨μ,fi,de,Q,a,B,hcard,fun d hd => hw d (by rwa [G.rescale_weight]),
    (hg.rescale m).map ht hs hr,fun X => ((sg X).rescale m).map ht.real,
    he.trans (G.match_unscale _).image,(View.direct b).sees,?_,?_⟩
  · intro k hk
    exact (E396Inner.congr_left hp (p.bound _ _ _) hk.bound).trans (hb k hk)
  exact (E396Inner.congr_left hp (p.bound _ _ _) (b.bound _ _ _)).trans hb'
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Distance {α : Type*} (U : Ultrafilter α) (N : α → ℕ) (f g : α → ℕ → ℝ) :=
  E396Inner U N (f-g) (f-g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396UnitBound {α : Type*} (f : α → ℕ → ℝ) := ∀ X n, |f X n| ≤ 1

variable {α : Type*} {ι κ : Type} [Fintype ι] {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}
    {f k l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UnitBound.bound (hf : E396UnitBound f) (U : Ultrafilter α) (N : α → ℕ) :
    E396Bound U N f := ⟨1,by norm_num,Eventually.of_forall fun X n _ => hf X n⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Approx (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ) (g : α → ℝ → ι → ℝ)
    (k : α → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ p, G.Sees U N g p ∧ E396Distance U N k p < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Project (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (f k : α → ℕ → ℝ) : Prop where
  unit : E396UnitBound k
  approx : G.Approx U N g k
  orth : ∀ p, G.Sees U N g p → E396Inner U N (f-k) p = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Minimal (u d : ℕ) (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
    Fintype.card κ < u → (∀ j, H.w j < d) → H.Strong U N h → (∀ X, H.Seq (h X)) →
      ∀ p, H.Sees U N h p → E396Inner U N f p = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.clip (p : G.Plot) : G.Plot :=
  ⟨p.D,p.pos,⟨fun z => E396Nil.clip (p.obs z), continuous_const.max
    (continuous_const.min p.obs.continuous)⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.clip_contract (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  simp only [abs_le]
  constructor <;> cases le_total x y <;> grind [min_def,max_def,abs_eq_max_neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.clip (hf : G.Sees U N g f) :
    G.Sees U N g (fun X n => E396Nil.clip (f X n)) := by
  obtain ⟨d,hd,p,hp⟩ := hf
  refine ⟨d,hd,p.clip,fun ε hε => ?_⟩
  filter_upwards [hp ε hε] with X he n hn
  exact (clip_contract _ _).trans (he n hn)
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.tendsto (hf : E396Bound U N f) (hg : E396Bound U N g) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), (f X n - g X n)^2) (U : Filter α)
      (𝓝 (E396Distance U N f g)) := by
  simp only [sq]
  exact E396Inner.tendsto (hf.sub hg) (hf.sub hg)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.nonneg (hf : E396Bound U N f) (hg : E396Bound U N g) :
    0 ≤ E396Distance U N f g := E396Inner.nonneg (hf.sub hg)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.clip (hf : E396UnitBound f) (hg : E396Bound U N g) :
    E396Distance U N f (fun X n => E396Nil.clip (g X n)) ≤ E396Distance U N f g := by
  have hh : E396UnitBound (fun X n => E396Nil.clip (g X n)) := fun _ _ => E396Nil.clip_bound _
  refine le_of_tendsto_of_tendsto (E396Distance.tendsto (hf.bound _ _) (hh.bound _ _))
    (E396Distance.tendsto (hf.bound _ _) hg) (Eventually.of_forall fun X => ?_)
  exact expect_le_expect fun n _ => E396Nil.clip_sq (hf X n) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.comm (U : Ultrafilter α) (N : α → ℕ) (f g : α → ℕ → ℝ) :
    E396Distance U N f g = E396Distance U N g f := by
  have h (x y : ℝ) : (x-y)*(x-y) = (y-x)*(y-x) := by ring
  simp only [E396Distance,E396Inner,Pi.sub_apply,h (f _ _) (g _ _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.expand (hf : E396Bound U N f) (hg : E396Bound U N g) :
    E396Distance U N f g = E396Inner U N f f - 2*E396Inner U N f g + E396Inner U N g g := by
  rw [E396Distance,E396Inner.sub_left hf hg (hf.sub hg),E396Inner.sub_right hf hf hg,
    E396Inner.sub_right hg hf hg,E396Inner.comm _ _ g f]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.midpoint (hf : E396Bound U N f) (hg : E396Bound U N g)
    (hk : E396Bound U N k) :
    4 * E396Distance U N f ((1/2:ℝ) • (g+k)) =
      2 * (E396Distance U N f g + E396Distance U N f k) - E396Distance U N g k := by
  have h := hg.add hk
  rw [E396Distance.expand hf (h.smul _),E396Distance.expand hf hg,E396Distance.expand hf hk,
    E396Distance.expand hg hk,E396Inner.smul_right hf h,E396Inner.smul_left h (h.smul _),
    E396Inner.smul_right h h,E396Inner.add_right hf hg hk,E396Inner.add_left hg hk h,
    E396Inner.add_right hg hg hk,E396Inner.add_right hk hg hk,E396Inner.comm _ _ k g]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.line (hf : E396Bound U N f) (hg : E396Bound U N g)
    (hk : E396Bound U N k) (t : ℝ) :
    E396Distance U N f (g + t • k) = E396Distance U N f g -
      2*t*E396Inner U N (f-g) k + t^2 * E396Inner U N k k := by
  rw [E396Distance,← sub_sub,E396Inner.sub_left (hf.sub hg) (hk.smul _) ((hf.sub hg).sub (hk.smul _)),
    E396Inner.sub_right (hf.sub hg) (hf.sub hg) (hk.smul _),
    E396Inner.sub_right (hk.smul _) (hf.sub hg) (hk.smul _),
    E396Inner.smul_right (hf.sub hg) hk,E396Inner.smul_left hk (hf.sub hg),
    E396Inner.smul_left hk (hk.smul _),E396Inner.smul_right hk hk,E396Inner.comm _ _ k (f-g),
    E396Distance]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.triangle (hf : E396Bound U N f) (hg : E396Bound U N g)
    (hk : E396Bound U N k) :
    E396Distance U N f k ≤ 2 * (E396Distance U N f g + E396Distance U N g k) := by
  have hh := E396Distance.midpoint hg hf hk
  rw [E396Distance.comm U N g f] at hh
  linarith [E396Distance.nonneg hg ((hf.add hk).smul (1/2:ℝ))]
end
end

               
section
open Filter Function Finset Topology
section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {T : H.Morphism G}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.track (hf : G.Sees U N g f) (hT : T.Filtered) (ha : T.Track U N g h) :
    H.Sees U N h f := by
  obtain ⟨d,_,hv⟩ := hf
  obtain ⟨S,hS,he⟩ := (G.match_unscale (U:=U) (N:=N) (g:=g) d).image
  have hc : (T.chain hS.1 hT).Filtered := fun i => (hS.1 i).comp hT
  exact hv.track hc (he.chain ha hS.1 hT)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.image (hf : G.Sees U N g f) (hi : G.Image H U N g h) :
    H.Sees U N h f := by
  obtain ⟨T,hT,ha⟩ := hi
  exact hf.track hT.1 ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.factor (hf : G.Sees U N g f) (ha : G.Factor H U N g h) :
    H.Sees U N h f := by
  obtain ⟨T,l,r,hT,_,hl,hr,he⟩ := ha
  exact hf.track hT ⟨l,r,hl,hr,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.image (hf : G.Approx U N g f) (hi : G.Image H U N g h) :
    H.Approx U N h f := by
  intro ε hε
  obtain ⟨p,hp,he⟩ := hf ε hε
  exact ⟨p,hp.image hi,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.sees_iff (hm : G.Match H U N g h) :
    G.Sees U N g f ↔ H.Sees U N h f :=
  ⟨fun hf => hf.image hm.image,fun hf => hf.image hm.symm.image⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.approx_iff (hm : G.Match H U N g h) :
    G.Approx U N g f ↔ H.Approx U N h f :=
  ⟨fun hf => hf.image hm.image,fun hf => hf.image hm.symm.image⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.project_iff (hm : G.Match H U N g h) :
    G.Project U N g f k ↔ H.Project U N h f k :=
  ⟨fun hf => ⟨hf.unit,hm.approx_iff.mp hf.approx,fun p hp => hf.orth p (hm.sees_iff.mpr hp)⟩,
   fun hf => ⟨hf.unit,hm.approx_iff.mpr hf.approx,fun p hp => hf.orth p (hm.sees_iff.mp hp)⟩⟩

end
end

              
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f f' k l p b : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.zero_of_approx (hl : E396Bound U N l) (hk : E396Bound U N k)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p, E396Bound U N p ∧ E396Inner U N p k = 0 ∧
      E396Distance U N l p < ε) : E396Inner U N l k = 0 := by
  by_contra hn
  let δ := (E396Inner U N l k)^2
  have hd : 0 < δ := sq_pos_of_ne_zero hn
  have hq := E396Inner.nonneg hk
  let ε := δ / (E396Inner U N k k + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp,hz,hh⟩ := h ε he
  have hb : (E396Inner U N (l-p) k)^2 ≤ ε * E396Inner U N k k :=
    (E396Inner.cauchy (hl.sub hp) hk).trans (mul_le_mul_of_nonneg_right hh.le hq)
  rw [E396Inner.sub_left hl hp hk,hz,sub_zero] at hb
  have hu : ε * (E396Inner U N k k + 1) = δ := div_mul_cancel₀ _ (by positivity)
  exact (not_lt_of_ge hb) ((mul_lt_mul_of_pos_left (lt_add_one _) he).trans_eq hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.erase_projection (hl : E396Bound U N l) (hp : E396Bound U N p)
    (hb : E396Bound U N b) (ho : E396Inner U N l b = 0)
    (he : E396Inner U N p b = E396Inner U N b b) :
    E396Distance U N l (p-b) ≤ E396Distance U N l p := by
  rw [E396Distance.expand hl (hp.sub hb),E396Distance.expand hl hp,E396Inner.sub_right hl hp hb,
    E396Inner.sub_left hp hb (hp.sub hb),E396Inner.sub_right hp hp hb,E396Inner.sub_right hb hp hb,
    E396Inner.comm U N b p,he,ho]
  linarith only [E396Inner.nonneg hb]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : E396Nil ι} {H : E396Nil κ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {d : ℕ}

                                                                        
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.orth_nonimage (hp : G.Project U N g f l) (hf : E396Bound U N f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : H.Sees U N h k) : E396Inner U N l k = 0 := by
  have hl := hp.unit.bound U N
  refine E396Inner.zero_of_approx hl hk.bound ?_
  intro ε hε
  obtain ⟨p,hp',he⟩ := hp.approx ε hε
  obtain ⟨μ,fi,de,Q,a,b,hcard,hQ,hqa,ha,himg,hb,hpair,hself⟩ :=
    hg.reduce_sees hh sg sh hN hne hp'
  have ho : E396Inner U N l b = 0 := by
    have hu := hp.orth b (hb.image himg)
    rw [E396Inner.sub_left hf hl hb.bound,hmin Q a hcard (hQ d hw) hqa ha b hb,zero_sub] at hu
    exact neg_eq_zero.mp hu
  refine ⟨p-b,hp'.bound.sub hb.bound,?_,(E396Distance.erase_projection hl hp'.bound hb.bound ho
    hself).trans_lt he⟩
  rw [E396Inner.sub_left hp'.bound hb.bound hk.bound,hpair k hk,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.orth_approx_nonimage (hp : G.Project U N g f l) (hf : E396Bound U N f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : E396Bound U N k) (ha : H.Approx U N h k) :
    E396Inner U N l k = 0 := by
  rw [E396Inner.comm]
  refine E396Inner.zero_of_approx hk (hp.unit.bound U N) ?_
  intro ε hε
  obtain ⟨p,hp',he⟩ := ha ε hε
  refine ⟨p,hp'.bound,?_,he⟩
  rw [E396Inner.comm]
  exact hp.orth_nonimage hf hmin hw hg hh sg sh hN hne hp'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.orth_project_nonimage (hp : G.Project U N g f l) (hf : E396Bound U N f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : H.Project U N h f' k) : E396Inner U N l k = 0 :=
  hp.orth_approx_nonimage hf hmin hw hg hh sg sh hN hne (hk.unit.bound U N) hk.approx
end
end

               
section
open Function Filter TopologicalSpace
noncomputable section

variable {ι : Type} [Finite ι] (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plot_dense_fixed (D : ℕ) [NeZero D] :
    ∃ f : ℕ → C(E396Unit × ZMod D × G.Space,ℝ),
      ∀ p : C(E396Unit × ZMod D × G.Space,ℝ), ∀ ε : ℝ, 0 < ε →
        ∃ n, ∀ x, |p x - f n x| < ε := by
  have := G.instT2
  have := G.instCompact
  have := G.instSecondCountable
  obtain ⟨f,hf⟩ := exists_dense_seq C(E396Unit × ZMod D × G.Space,ℝ)
  refine ⟨f,fun p ε hε => ?_⟩
  obtain ⟨n,hn⟩ := hf.exists_dist_lt p hε
  rw [dist_eq_norm] at hn
  exact ⟨n,fun x => (Real.norm_eq_abs _).symm.trans_lt
    (((p-f n).norm_coe_le_norm x).trans_lt hn)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.plotAt (D : ℕ) (hD : 0 < D) (n : ℕ) : G.Plot := by
  letI : NeZero D := ⟨hD.ne'⟩
  exact ⟨D,hD,(G.plot_dense_fixed D).choose n⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.plotSeq (n : ℕ) : G.Plot :=
  G.plotAt (n.unpair.1+1) (Nat.succ_pos _) n.unpair.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plotSeq_pair (d n : ℕ) :
    G.plotSeq (Nat.pair d n) = G.plotAt (d+1) (Nat.succ_pos _) n := by
  simp [plotSeq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plotSeq_dense (p : G.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, (G.plotSeq n).D = p.D ∧ ∀ (t : E396Unit) (r : ℕ) (x : G.Space),
      |p.obs (t,r,x) - (G.plotSeq n).obs (t,r,x)| < ε := by
  obtain ⟨D,hD,F⟩ := p
  cases D with
  | zero => exact (Nat.not_lt_zero _ hD).elim
  | succ d =>
    obtain ⟨n,hn⟩ := (G.plot_dense_fixed (d+1)).choose_spec F ε hε
    refine ⟨Nat.pair d n,?_⟩
    rw [G.plotSeq_pair]
    exact ⟨rfl,fun t r x => hn (t,r,x)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plotSeq_eval (p : G.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, (G.plotSeq n).D = p.D ∧ ∀ N g a, |p.eval N g a - (G.plotSeq n).eval N g a| < ε := by
  obtain ⟨n,he,hn⟩ := G.plotSeq_dense p ε hε
  exact ⟨n,he,fun N g a => hn _ a _⟩

end
end

               
section
open Function Filter
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ}
    {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.plotTest (G : E396Nil ι) (N : α → ℕ) (g : α → ℝ → ι → ℝ)
    (n : ℕ) (X : α) : ℕ → ℝ :=
  ((G.rescale (n.unpair.1 + 1)).plotSeq n.unpair.2).eval (N X) (G.unscale (n.unpair.1+1) g X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plotTest_sees (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (n : ℕ) : G.Sees U N g (G.plotTest N g n) :=
  ⟨_,Nat.succ_pos _,(G.rescale (n.unpair.1+1)).plotSeq n.unpair.2,E396Close.refl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.test_approx (hk : G.Sees U N g k) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ᶠ X in (U : Filter α), ∀ j : ℕ, j < N X →
      |k X j - G.plotTest N g n X j| ≤ ε := by
  obtain ⟨d,hd,p,hp⟩ := hk
  cases d with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ d =>
    obtain ⟨n,_,hn⟩ := (G.rescale (d+1)).plotSeq_eval p _ (half_pos hε)
    refine ⟨Nat.pair d n,?_⟩
    unfold E396Nil.plotTest
    rw [Nat.unpair_pair]
    dsimp only
    filter_upwards [hp _ (half_pos hε)] with X he j hj
    exact (abs_sub_le _ (p.eval (N X) (G.unscale (d+1) g X) j) _).trans
      ((add_le_add (he j hj) (hn (N X) (G.unscale (d+1) g X) j).le).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.orth_iff_tests (G : E396Nil ι) (g : α → ℝ → ι → ℝ) (hf : E396Bound U N f) :
    (∀ k, G.Sees U N g k → E396Inner U N f k = 0) ↔
    (∀ n, E396Inner U N f (G.plotTest N g n) = 0) := by
  refine ⟨fun h n => h _ (G.plotTest_sees U N g n),?_⟩
  intro h k hk
  obtain ⟨B,hB,hf⟩ := hf
  rw [E396Inner.comm]
  by_contra hn
  let δ := |E396Inner U N k f|
  have hd : 0 < δ := abs_pos.mpr hn
  have he : 0 < δ / (B + 1) := by positivity
  obtain ⟨n,hk⟩ := hk.test_approx _ he
  have hh := E396Inner.sub_bound (G.plotTest_sees U N g n).bound he.le hB hk hf
  rw [E396Inner.comm _ _ (G.plotTest _ _ n), h n, sub_zero] at hh
  have ht := mul_lt_mul_of_pos_left (lt_add_one B) he
  rw [div_mul_cancel₀ _ (by positivity)] at ht
  exact (not_lt_of_ge hh) ht

end
end

                 
section
open Function Filter
noncomputable section

variable {α : Type*} {ι κ : Type}
    {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.weight_lt (hx : H.Image G U N h g) {d : ℕ} (hw : ∀ j, G.w j < d) :
    ∀ i, H.w i < d := by
  classical
  obtain ⟨T,⟨_,R,hp,hR⟩,_⟩ := hx
  intro i
  by_contra! h
  have he : R 0 = R (Pi.single i (1:ℝ)) := by
    funext j
    exact (hp j).agree _ _ fun k hk =>
      (H.single_low i _ k (hk.trans_lt ((hw j).trans_le h))).symm
  have hu := congrArg T.F he
  rw [hR _,hR _] at hu
  exact zero_ne_one (by simpa using congrFun hu i : (0:ℝ) = 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.orth_images_iff (G : E396Nil ι) (g : α → ℝ → ι → ℝ)
    (u : ℕ) (hf : E396Bound U N f) :
    (∀ {κ : Type} [Fintype κ] [DecidableEq κ] (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
      H.Image G U N h g → Fintype.card κ < u →
      ∀ p, H.Sees U N h p → E396Inner U N f p = 0) ↔
    (∀ c : G.FactorCode, c.dim < u → ∀ n : ℕ,
      E396Inner U N f (c.group.plotTest N (c.read g) n) = 0) := by
  constructor
  · intro hm c hc
    exact (c.group.orth_iff_tests _ hf).mp
      (hm _ _ c.image (by simpa only [Fintype.card_fin] using hc))
  · intro ht κ _ _ H h hi hu p hp
    obtain ⟨c,he,hm⟩ := hi.code
    exact (c.group.orth_iff_tests _ hf).mpr (ht c (he.trans_lt hu)) p (hm.sees_iff.mp hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Minimal.test [Fintype ι] [DecidableEq ι] {u d : ℕ} (hm : E396Nil.Minimal u d U N f)
    (hw : ∀ j, G.w j < d) (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X))
    (c : G.FactorCode) (hc : c.dim < u) (n : ℕ) :
    E396Inner U N f (c.group.plotTest N (c.read g) n) = 0 :=
  hm c.group (c.read g) (by simpa only [Fintype.card_fin] using hc)
    ((c.image (U:=U) (N:=N) (g:=g)).weight_lt hw) (c.strong hs) (c.seq hg) _
    (c.group.plotTest_sees U N (c.read g) n)

end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plot_diagonal (ht : Tendsto N (U : Filter α) atTop)
    (R : ℕ → α → Prop) (hR : ∀ j, ∀ᶠ X in (U : Filter α), R j X) :
    ∃ r : α → ℕ, Tendsto r (U : Filter α) atTop ∧ ∀ᶠ X in (U : Filter α), R (r X) X := by
  classical
  refine ⟨fun X => Nat.findGreatest (fun j => R j X) (N X), tendsto_atTop.2 ?_, ?_⟩
  · intro j
    filter_upwards [ht.eventually (eventually_ge_atTop j),hR j] with X hX hr
    exact Nat.le_findGreatest (P:=fun j => R j X) hX hr
  · filter_upwards [hR 0] with X hX
    exact Nat.findGreatest_spec (P:=fun j => R j X) (Nat.zero_le _) hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.diagonal (ht : Tendsto N (U : Filter α) atTop)
    (p : ℕ → α → ℕ → ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ j, E396UnitBound (p j))
    (hp : ∀ i j, E396Distance U N (p i) (p j) < 2*(e i+e j)) :
    ∃ k, E396UnitBound k ∧ ∀ j, E396Distance U N k (p j) ≤ 2*e j := by
  let R (i : ℕ) (X : α) := ∀ j ∈ range (i+1),
    (𝔼 n ∈ range (N X), (p i X n - p j X n)^2) < 2*(e i + e j)
  have hr (i : ℕ) : ∀ᶠ X in (U : Filter α), R i X := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact (E396Distance.tendsto ((hu i).bound _ _) ((hu j).bound _ _)).eventually
      (gt_mem_nhds (hp i j))
  obtain ⟨r,hR,hR'⟩ := e396_plot_diagonal ht R hr
  let k := fun X => p (r X) X
  have hk : E396UnitBound k := fun X n => hu (r X) X n
  refine ⟨k,hk,fun j => ?_⟩
  have he' := ((he.comp hR).add_const (e j)).const_mul 2
  rw [zero_add] at he'
  refine le_of_tendsto_of_tendsto (E396Distance.tendsto (hk.bound _ _) ((hu j).bound _ _)) he' ?_
  filter_upwards [hR',hR.eventually (eventually_ge_atTop j)] with X hx hX
  exact (hx j (mem_range.mpr (Nat.lt_succ_of_le hX))).le


variable {ι : Type} [Fintype ι] {G : E396Nil ι} {a : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.minimizing (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (a : α → ℝ → ι → ℝ) (hf : E396UnitBound f)
    (e : ℕ → ℝ) (he : ∀ j, 0 < e j) :
    ∃ (m : ℝ) (p : ℕ → α → ℕ → ℝ),
      (∀ z, G.Sees U N a z → m ≤ E396Distance U N f z) ∧
      (∀ j, G.Sees U N a (p j)) ∧ (∀ j, E396UnitBound (p j)) ∧
      (∀ j, E396Distance U N f (p j) < m + e j) ∧
      (∀ i j, E396Distance U N (p i) (p j) < 2*(e i + e j)) := by
  let S := (fun z => E396Distance U N f z) '' {z | G.Sees U N a z}
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact E396Distance.nonneg (hf.bound _ _) (E396Nil.Sees.bound hz)
  have hn : S.Nonempty := ⟨_,0,E396Nil.Sees.zero,rfl⟩
  let m := sInf S
  have hlo (z) (hz : G.Sees U N a z) : m ≤ E396Distance U N f z := csInf_le hb ⟨z,hz,rfl⟩
  have hc (j) : ∃ z, G.Sees U N a z ∧ E396UnitBound z ∧ E396Distance U N f z < m + e j := by
    obtain ⟨_,⟨z,hz,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right m (he j))
    change G.Sees U N a z at hz
    exact ⟨_,hz.clip,fun _ _ => E396Nil.clip_bound _,(E396Distance.clip hf hz.bound).trans_lt hlt⟩
  choose p hp hu hm using hc
  refine ⟨m,p,hlo,hp,hu,hm,fun i j => ?_⟩
  have hh := E396Distance.midpoint (hf.bound U N) (hp i).bound (hp j).bound
  have hs := hlo _ (((hp i).add (hp j)).smul (1/2:ℝ))
  linarith [hm i, hm j]
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_plot_square {m x e b q : ℝ} (hq : 0 ≤ q) (hx : x < m + e)
    (h : ∀ t : ℝ, m ≤ x - 2*t*b + t^2*q) : b^2 ≤ e * (q+1) := by
  let t := b / (q+1)
  have hq' : 0 < q+1 := by positivity
  have ht : t * (q+1) = b := div_mul_cancel₀ _ hq'.ne'
  have hu : t * (q+1) * t = b * t := congrArg (· * t) ht
  rw [← div_le_iff₀ hq', show b^2/(q+1) = t*b by unfold t; ring]
  linarith only [h t,hx,hu,sq_nonneg t]

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {a : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.orth_bound (hp : G.Sees U N a g) (hf : E396Bound U N f)
    (hk : E396Bound U N k) {ε m : ℝ}
    (hmin : ∀ z, G.Sees U N a z → m ≤ E396Distance U N f z)
    (hm : E396Distance U N f g < m + ε) (hd : E396Distance U N k g ≤ 2*ε)
    (hl : G.Sees U N a l) :
    (E396Inner U N (f-k) l)^2 ≤ ε * (6 * E396Inner U N l l + 2) := by
  have hb := E396Inner.nonneg hl.bound
  have hx : (E396Inner U N (f-g) l)^2 ≤ ε * (E396Inner U N l l + 1) := by
    refine e396_plot_square hb hm (fun t => ?_)
    rw [← E396Distance.line hf hp.bound hl.bound t]
    exact hmin _ (hp.add (hl.smul t))
  have hy : (E396Inner U N (k-g) l)^2 ≤ 2 * ε * E396Inner U N l l :=
    (E396Inner.cauchy (hk.sub hp.bound) hl.bound).trans (mul_le_mul_of_nonneg_right hd hb)
  have he : E396Inner U N (f-k) l = E396Inner U N (f-g) l - E396Inner U N (k-g) l := by
    rw [E396Inner.sub_left hf hk hl.bound,E396Inner.sub_left hf hp.bound hl.bound,
      E396Inner.sub_left hk hp.bound hl.bound]
    ring
  rw [he]
  linarith only [hx,hy,sq_nonneg (E396Inner U N (f-g) l + E396Inner U N (k-g) l)]

                                                                                 
                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.project_exists (G : E396Nil ι) (ht : Tendsto N (U : Filter α) atTop)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) :
    ∃ k, G.Project U N g f k := by
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,p,hmin,hp,hu,hm,hpair⟩ :=
    E396Nil.Sees.minimizing G U N g hf e (fun j => by unfold e; positivity)
  obtain ⟨k,hk,hk'⟩ := E396Distance.diagonal ht p e he hu hpair
  refine ⟨k,hk,?_,?_⟩
  · intro ε hε
    obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
    exact ⟨p j,hp j,(hk' j).trans_lt (by linarith)⟩
  · intro z hz
    have hh := he.mul_const (6 * E396Inner U N z z + 2)
    rw [show (0:ℝ) * (6 * E396Inner U N z z + 2) = 0 by ring] at hh
    have hx : (E396Inner U N (f-k) z)^2 ≤ 0 := by
      refine ge_of_tendsto hh (Eventually.of_forall fun j => ?_)
      exact (hp j).orth_bound (hf.bound _ _) (hk.bound _ _) hmin (hm j) (hk' j) hz
    exact sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
end
end
