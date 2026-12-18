import Conjectures.Erdos.P389.Part032


                 
section
open Filter Finset Topology Function
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {α ι κ : Type} {K : E396Nil α} (G : E396Nil ι) {H : E396Nil κ}
  [Finite ι] [Finite α] [Finite κ]

                                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_pos (f : C(G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x)
    {x : G.Space} (hx : 0 < f x) : 0 < G.haar f := by
  let U := fun a : ι → ℝ => {y : G.Space | f x / 2 < G.slide a f y}
  have ho : ∀ a, IsOpen (U a) :=
    fun a => isOpen_lt continuous_const (G.slide a f).continuous
  have hc : Set.univ ⊆ ⋃ a, U a := by
    intro y _
    obtain ⟨a,ha⟩ := G.act_transitive y x
    refine Set.mem_iUnion.mpr ⟨a,?_⟩
    change f x / 2 < f (G.act a y)
    rw [ha]
    exact half_lt_self hx
  have := G.instCompact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have h : G.haar (ContinuousMap.const _ (f x / 2)) ≤ G.haar (∑ a ∈ s, G.slide a f) := by
    apply G.haar_mono
    intro y
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y))
    obtain ⟨has,hay⟩ := Set.mem_iUnion.mp ha
    rw [ContinuousMap.sum_apply]
    exact le_trans (le_of_lt (show f x / 2 < G.slide a f y from hay))
      (single_le_sum (f:=fun a => G.slide a f y) (fun _ _ => hf _) has)
  rw [G.haar_const,map_sum] at h
  by_contra! hne
  exact (half_pos hx).not_ge (le_trans h (sum_nonpos fun a _ => by rwa [G.haar_act]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_strict {f g : C(G.Space,ℝ)} (h : ∀ x, f x ≤ g x)
    {x} (hx : f x < g x) : G.haar f < G.haar g := by
  rw [← sub_pos,← map_sub]
  exact G.haar_pos _ (fun y => sub_nonneg.mpr (h y)) (x:=x) (sub_pos.mpr hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.haar_zero (f : C(G.Space,ℝ)) (hf : ∀ x, 0 ≤ f x)
    (hz : G.haar f = 0) : ∀ x, f x = 0 := by
  intro x
  exact (hf x).eq_or_lt.elim Eq.symm fun hx => ((G.haar_pos _ hf hx).ne hz.symm).elim

variable {G} (D : E396Nil.Exact K G H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_pos (f : C(G.Space,ℝ)) {q : H.Space}
    (h : ∀ x, D.res.map x = q → 0 ≤ f x)
    {x} (hx : D.res.map x = q) (hf : 0 < f x) : 0 < D.avg f q := by
  obtain ⟨a,rfl⟩ := G.proj_surjective x
  subst q
  rw [D.avg_lift]
  exact K.haar_pos _ (fun z => h _ (D.orbit_res a z)) (x := K.proj 0) (by
    simp only [ContinuousMap.comp_apply, D.inc.orbit_proj, D.inc.zero, G.mul_zero, hf])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_mono {f g : C(G.Space,ℝ)} {q : H.Space}
    (h : ∀ x, D.res.map x = q → f x ≤ g x) : D.avg f q ≤ D.avg g q := by
  rw [← sub_nonneg,← ContinuousMap.sub_apply,← map_sub]
  exact D.avg_nonneg _ _ (fun x he => sub_nonneg.mpr (h x he))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_strict {f g : C(G.Space,ℝ)} {q : H.Space}
    (h : ∀ x, D.res.map x = q → f x ≤ g x)
    {x} (hx : D.res.map x = q) (hf : f x < g x) : D.avg f q < D.avg g q := by
  rw [← sub_pos,← ContinuousMap.sub_apply,← map_sub]
  exact D.avg_pos _ (fun x he => sub_nonneg.mpr (h x he)) hx (sub_pos.mpr hf)
end
end

              
section
open Filter Finset Topology Function
open scoped Classical ComplexConjugate BigOperators
noncomputable section

variable {α ι κ β μ ν : Type} {K : E396Nil α} {G : E396Nil ι} {H : E396Nil κ}
  {K' : E396Nil β} {G' : E396Nil μ} {H' : E396Nil ν} {𝕜 : Type} [RCLike 𝕜]
  [Finite ι] [Finite α] [Finite κ] [Finite μ] [Finite β] [Finite ν]
  (D : E396Nil.Exact K G H) (D' : E396Nil.Exact K' G' H')

                                                                       
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_push (φ : C(G.Space,G'.Space)) (q : H.Space) (q' : H'.Space)
    (hφ : ∀ b, D'.res.raw b = 0 → ∃ a, D.res.raw a = 0 ∧
      ∀ x, D.res.map x = q → φ (G.act a x) = G'.act b (φ x))
    (hf : ∀ x, D.res.map x = q → D'.res.map (φ x) = q') (f : C(G'.Space,𝕜)) :
    D.avg (f.comp φ) q = D'.avg f q' := by
  let L : C(G'.Space,𝕜) →L[𝕜] 𝕜 :=
    (ContinuousMap.evalCLM 𝕜 q).comp (D.avg.comp (ContinuousMap.compCLM 𝕜 𝕜 φ))
  apply D'.avg_unique q' L
  · intro b hb g
    obtain ⟨a,ha,he⟩ := hφ b hb
    change D.avg ((G'.slide b g).comp φ) q = D.avg (g.comp φ) q
    rw [← D.avg_invariant (g.comp φ) ha,← sub_eq_zero,← ContinuousMap.sub_apply,← map_sub]
    apply D.avg_support
    intro x hx
    simp only [ContinuousMap.sub_apply,ContinuousMap.comp_apply,G.slide_apply,G'.slide_apply,
      he x hx,sub_self]
  intro g c he
  exact D.avg_support _ _ _ (fun x hx => he _ (hf x hx))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_push_hom (φ : G.Hom G') (ψ : H.Hom H')
    (hres : ∀ x, D'.res.raw (φ.raw x) = ψ.raw (D.res.raw x))
    (hs : ∀ b, D'.res.raw b = 0 → ∃ a, D.res.raw a = 0 ∧ φ.raw a = b)
    (f : C(G'.Space,𝕜)) : D.avg (f.comp φ.map) = (D'.avg f).comp ψ.map := by
  ext q
  refine D.avg_push D' φ.map q (ψ.map q) ?_ ?_ f
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := hs b hb
    exact ⟨a,ha,fun x _ => φ.map_act a x⟩
  intro x hx
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  rw [← hx,φ.map_proj,D'.res.map_proj,hres,D.res.map_proj,ψ.map_proj]

                                                                           
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_congr {f g : C(G.Space,𝕜)} {q : H.Space}
    (h : ∀ x, D.res.map x = q → f x = g x) : D.avg f q = D.avg g q := by
  rw [← sub_eq_zero,← ContinuousMap.sub_apply,← map_sub]
  exact D.avg_support _ _ _ (fun x he => sub_eq_zero.mpr (h x he))

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_factor (f g : C(G.Space,𝕜)) {q : H.Space} {c : 𝕜}
    (h : ∀ x, D.res.map x = q → f x = c) : D.avg (f*g) q = c*D.avg g q := by
  rw [← smul_eq_mul c,← ContinuousMap.smul_apply,← map_smul]
  apply D.avg_congr
  intro x hx
  simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,h x hx,smul_eq_mul]



variable {ρ : Type} {J : E396Nil ρ} [Finite ρ]
  (A : E396Nil.Exact K' G G') (B : E396Nil.Exact J G' H)

omit [Finite ι] [Finite α] [Finite κ] [Finite μ] [Finite β] [Finite ρ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.composed (hm : ∀ a, B.res.raw (A.res.raw a) = D.res.raw a)
    (x : G.Space) : B.res.map (A.res.map x) = D.res.map x := by
  obtain ⟨x,rfl⟩ := G.proj_surjective x
  rw [A.res.map_proj,B.res.map_proj,hm,D.res.map_proj]

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_tower (hm : ∀ a, B.res.raw (A.res.raw a) = D.res.raw a)
    (f : C(G.Space,𝕜)) : B.avg (A.avg f) = D.avg f := by
  ext q
  let L : C(G.Space,𝕜) →L[𝕜] 𝕜 := (ContinuousMap.evalCLM 𝕜 q).comp (B.avg.comp A.avg)
  apply D.avg_unique q L
  · intro b hb g
    change B.avg (A.avg (G.slide b g)) q = B.avg (A.avg g) q
    rw [A.avg_slide, B.avg_invariant _ ((hm _).trans hb)]
  intro g c he
  apply B.avg_support
  intro y hy
  apply A.avg_support
  intro x hx
  exact he _ (by rw [← D.composed A B hm,hx,hy])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Exact.avg_independent (hm : ∀ a, B.res.raw (A.res.raw a) = D.res.raw a)
    (f : C(G'.Space,𝕜)) (g : C(G.Space,𝕜)) (h : C(H.Space,𝕜))
    (havg : A.avg g = h.comp B.res.map) :
    D.avg (f.comp A.res.map * g) = B.avg f * h := by
  rw [← D.avg_tower A B hm,A.avg_pull_mul,havg,mul_comm f,
    B.avg_pull_mul,mul_comm h]
end
end

                
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι)
  (Ω A B Δ : E396Shape α) {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_compose (h : Δ.top ⊆ A.top) (hb : A.base ⊆ Δ.base)
    (u : G.Coord Ω → ℝ) :
    G.restrict A Δ (G.restrict Ω A u) = G.restrict Ω Δ u := by
  ext p
  have hp := p.property
  have hh : p.val.1 ∈ A.top ∧ p.val.1 ∉ A.base ∧ p.val.1.card ≤ G.w p.val.2 :=
    ⟨h hp.1,fun hs => hp.2.1 (hb hs),hp.2.2⟩
  change G.faceCoeff A _ _ _ = _
  rw [faceCoeff,dite_eq_left hh]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_ker_lift (h : A.top ⊆ Ω.top) (hb : Ω.base ⊆ A.base)
    (hΔ : Δ.base ⊆ B.base)
    (hAB : ∀ S ∈ A.top, S ∈ B.top → S ∈ Δ.top)
    (b : G.Coord A → ℝ) (hz : G.restrict A Δ b = 0) :
    ∃ a : G.Coord Ω → ℝ, G.restrict Ω B a = 0 ∧ G.restrict Ω A a = b := by
  refine ⟨G.restrict A Ω b,?_,G.restrict_right Ω A h hb b⟩
  ext p
  have hp := p.property
  change G.faceCoeff Ω _ _ _ = 0
  rw [faceCoeff]
  split
  · change G.faceCoeff A b p.val.1 p.val.2 = 0
    by_cases hA : p.val.1 ∈ A.top
    · exact congrFun hz ⟨p.val, hAB _ hA hp.1, fun hs => hp.2.1 (hΔ hs), hp.2.2⟩
    simp [faceCoeff,hA]
  · rfl

variable [Finite ι] [Finite α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_haar (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (f : C((G.config A).Space,𝕜)) :
    (G.config Ω).haar (f.comp (G.configExact Ω A hA hA').res.map) = (G.config A).haar f := by
  refine (G.config Ω).haar_push _ ?_ f
  intro b
  let D := G.configExact Ω A hA hA'
  exact ⟨D.sec b,fun x => (D.res.map_act _ x).trans (by rw [D.right])⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_tower (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (hΔ : Δ.top ⊆ A.top) (hΔ' : Δ.base = A.base)
    (f : C((G.config Ω).Space,𝕜)) :
    (G.configExact A Δ hΔ hΔ').avg ((G.configExact Ω A hA hA').avg f) =
    (G.configExact Ω Δ (hΔ.trans hA) (hΔ'.trans hA')).avg f :=
  E396Nil.Exact.avg_tower (G.configExact Ω Δ (hΔ.trans hA) (hΔ'.trans hA')) (G.configExact Ω A hA hA') (G.configExact A Δ hΔ hΔ')
    (G.config_compose Ω A Δ hΔ hΔ'.ge) f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_push (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (hB : B.top ⊆ Ω.top) (hB' : B.base = Ω.base)
    (hΔ : Δ.top ⊆ A.top) (hΔ' : Δ.base = A.base)
    (hΔB : Δ.top ⊆ B.top) (hAB : ∀ S ∈ A.top, S ∈ B.top → S ∈ Δ.top)
    (f : C((G.config A).Space,𝕜)) :
    (G.configExact Ω B hB hB').avg (f.comp (G.configExact Ω A hA hA').res.map) =
    ((G.configExact A Δ hΔ hΔ').avg f).comp
      (G.configExact B Δ hΔB (hΔ'.trans (hA'.trans hB'.symm))).res.map := by
  refine E396Nil.Exact.avg_push_hom _ _ _ _ ?_ ?_ f
  · intro a
    exact (G.config_compose Ω A Δ hΔ hΔ'.ge a).trans
      (G.config_compose Ω B Δ hΔB (by rw [hB',← hA',hΔ']) a).symm
  exact G.config_ker_lift Ω A B Δ hA hA'.ge (by rw [hΔ',hA',hB']) hAB



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_independent (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (hB : B.top ⊆ Ω.top) (hB' : B.base = Ω.base)
    (hΔ : Δ.top ⊆ A.top) (hΔ' : Δ.base = A.base)
    (hΔB : Δ.top ⊆ B.top) (hAB : ∀ S ∈ A.top, S ∈ B.top → S ∈ Δ.top)
    (f : C((G.config B).Space,𝕜)) (g : C((G.config A).Space,𝕜)) :
    (G.configExact Ω Δ (hΔ.trans hA) (hΔ'.trans hA')).avg
      (f.comp (G.configExact Ω B hB hB').res.map * g.comp (G.configExact Ω A hA hA').res.map) =
    (G.configExact B Δ hΔB (hΔ'.trans (hA'.trans hB'.symm))).avg f *
      (G.configExact A Δ hΔ hΔ').avg g :=
  E396Nil.Exact.avg_independent (G.configExact Ω Δ (hΔ.trans hA) (hΔ'.trans hA'))
    (G.configExact Ω B hB hB') (G.configExact B Δ hΔB (hΔ'.trans (hA'.trans hB'.symm)))
    (G.config_compose Ω B Δ hΔB
    (by rw [hB',← hA',hΔ'])) f _ _ (G.config_push Ω A B Δ hA hA' hB hB' hΔ hΔ' hΔB hAB g)
end
end

              
section
open Finset
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι)
  (Ω A : E396Shape α) {𝕜 : Type} [RCLike 𝕜]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.atRoot (Ω : E396Shape α) : E396Shape α :=
  E396Shape.rooted Ω.top Ω.down

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.config_const (x : ι → ℝ) (p : G.Coord Ω) : ℝ :=
  if p.val.1 = ∅ then x p.val.2 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_const_cont : Continuous (G.config_const Ω) := by
  apply continuous_pi
  intro p
  by_cases h : p.val.1 = ∅ <;> simp [config_const,h] <;> fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_const_int {x : ι → ℝ} (hx : e396_intPoint x) :
    e396_intPoint (G.config_const Ω x) := by
  intro p
  by_cases h : p.val.1 = ∅
  · simpa only [config_const,ite_eq_left h] using hx p.val.2
  exact ⟨0,by simp [config_const,h]⟩

variable (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅)
include hΩ hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.eval_const (x : ι → ℝ) (T : Finset α) :
    G.evalFace Ω (G.config_const Ω x) T = x := by
  ext i
  have hc : ∅ ∈ Ω.top ∧ ∅ ∉ Ω.base ∧ (∅ : Finset α).card ≤ G.w i := by simp [hΩ,hb]
  unfold evalFace
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · rw [faceCoeff,dite_eq_left hc]
    simp [config_const]
  · intro S _ hs
    simp [faceCoeff,config_const,hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.root_kernel (u : G.Coord Ω → ℝ) :
    G.evalFace Ω u ∅ = 0 ↔
      ∃ z, G.restrict Ω.atRoot Ω z = u := by
  have ht : Ω.top ⊆ Ω.atRoot.top := subset_refl _
  have hb' : Ω.base ⊆ Ω.atRoot.base := by rw [hb]; exact empty_subset _
  constructor
  · intro hu
    refine ⟨G.restrict Ω Ω.atRoot u,?_⟩
    apply G.evalFace_ext Ω
    intro T hT
    rw [G.evalFace_restrict Ω.atRoot Ω ht hb' _ _ hT]
    refine G.evalFace_restrict_of_zero Ω Ω.atRoot u ?_ T hT
    intro S hs
    obtain rfl : S = ∅ := mem_singleton.mp hs
    exact hu
  · rintro ⟨z,rfl⟩
    rw [G.evalFace_restrict Ω.atRoot Ω ht hb' _ _ hΩ]
    exact G.evalFace_base _ _ (mem_singleton_self _)

omit hΩ hb in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rootExact (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) :
    E396Nil.Exact (G.config Ω.atRoot) (G.config Ω) G where
  inc := G.restrictHom Ω.atRoot Ω (subset_refl _) (by rw [hb]; exact empty_subset _)
  res := G.evalHom Ω ∅ hΩ
  sec := G.config_const Ω
  cont := G.config_const_cont Ω
  int := G.config_const_int Ω
  right := fun x => G.eval_const Ω hΩ hb x ∅
  ker := G.root_kernel Ω hΩ hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rootExact_value (x : ι → ℝ) (z : (G.config Ω.atRoot).Space)
    (T : Ω.top) : G.configMap Ω ((G.rootExact Ω hΩ hb).inc.orbit (G.config_const Ω x) z) T =
      G.act x (G.configMap Ω.atRoot z ⟨T.val,T.property⟩) := by
  obtain ⟨z,rfl⟩ := (G.config Ω.atRoot).proj_surjective z
  rw [E396Nil.Hom.orbit_proj,G.configMap_proj,G.configMap_proj Ω.atRoot z _,G.act_proj,
    G.evalFace_mul _ _ _ _ T.property,G.eval_const Ω hΩ hb]
  apply congrArg G.proj
  apply congrArg (G.mul x)
  exact G.evalFace_restrict Ω.atRoot Ω (subset_refl _) (by rw [hb];exact empty_subset _) _ _ T.property
end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Distributed.moving_test {U : Ultrafilter ℕ} {N : ℕ → ℕ}
    {g : ℕ → ℝ → ι → ℝ} (hd : G.Distributed U N g) (hN : ∀ X, 0 < N X)
    {F : ℕ → C(G.Space,ℝ)} {f : C(G.Space,ℝ)}
    (ht : Tendsto F (U : Filter ℕ) (𝓝 f)) :
    Tendsto (fun X => (𝔼 n ∈ range (N X), F X (G.proj (g X n))) - G.haar (F X))
      (U : Filter ℕ) (𝓝 0) := by
  have := G.instCompact
  let L (X : ℕ) (h : C(G.Space,ℝ)) := 𝔼 n ∈ range (N X), h (G.proj (g X n))
  have he : Tendsto (fun X => L X (F X) - L X f) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun X => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    unfold L
    rw [← expect_sub_distrib,Real.norm_eq_abs]
    refine (abs_expect_le _ _).trans ?_
    have hne : (range (N X)).Nonempty := by simpa using (hN X).ne'
    rw [← expect_const hne ‖F X - f‖]
    refine expect_le_expect (fun n _ => ?_)
    exact (Real.norm_eq_abs _).symm.le.trans ((F X - f).norm_coe_le_norm _)
  have he' : Tendsto (fun X => L X (F X)) (U : Filter ℕ) (𝓝 (G.haar f)) := by
    simpa only [zero_add,sub_add_cancel] using he.add (show Tendsto (fun X => L X f) _ _
      from hd f)
  simpa only [sub_self,L,Function.comp_apply] using he'.sub ((G.haar.continuous.tendsto f).comp ht)

variable {α : Type} [DecidableEq α] [Fintype α] {Ω : E396Shape α}

omit [Fintype α] [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configRead_continuous (G : E396Nil ι) (Ω : E396Shape α)
    (F : C((T : Ω.top) → G.Space,ℝ)) :
    Continuous (fun y => F.comp (G.configRead Ω y)) :=
  (ContinuousMap.curry (show C((ι → ℝ) × (G.config Ω).Space,ℝ) from
    ⟨_,F.continuous.comp (continuous_pi fun T => G.continuous_act.comp
      (continuous_fst.prodMk ((continuous_apply T).comp
        ((G.configMap Ω).continuous.comp continuous_snd))))⟩)).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.root_avg (G : E396Nil ι) (Ω : E396Shape α)
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) {𝕜 : Type} [RCLike 𝕜]
    (F : C((T : Ω.top) → G.Space,𝕜)) (y : ι → ℝ) :
    (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj y) =
      (G.config Ω.atRoot).haar (F.comp (G.configRead Ω.atRoot y)) := by
  rw [E396Nil.Exact.avg_proj]
  apply congrArg (G.config Ω.atRoot).haar
  ext u
  apply congrArg F
  funext T
  exact G.rootExact_value Ω hΩ hb y u T

variable [DecidableEq ι] {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.rooted_sequence (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) (hr : (G.config Ω.atRoot).Ready w.u)
    (F : C((T : Ω.top) → G.Space,ℝ)) (x : ∀ X, ZMod (P X)) :
    Tendsto (fun X => (𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) (x X) h)) -
      (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X (x X).val)))
      w.base (𝓝 0) := by
  have h₀ : ∀ T ∈ Ω.atRoot.base, T = ∅ := by simp [E396Shape.atRoot,E396Shape.rooted]
  have h₁ : ∅ ∈ Ω.atRoot.base := mem_singleton_self _
  obtain ⟨m,d,hm,hu⟩ := hbal.lineMean ht hg hp h₀ hr
  choose z hz hy using fun X => G.lattice_cover (f X (x X).val)
  let y (X : ℕ) := G.mul (f X (x X).val) (z X)
  have he (X) : y X ∈ Set.Icc (0:ι→ℝ) 1 :=
    ⟨fun i => (hy X i).1,fun i => (hy X i).2.le⟩
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b:=1)).ultrafilter_le_nhds (w.u.map y)
    (le_principal_iff.mpr (show ∀ᶠ X in w.base, y X ∈ Set.Icc (0:ι→ℝ) 1 from
      Eventually.of_forall he))
  have hF : Tendsto (fun X => F.comp (G.configRead Ω.atRoot (y X))) w.base
      (𝓝 (F.comp (G.configRead Ω.atRoot a))) :=
    ((G.configRead_continuous Ω.atRoot F).tendsto a).comp (show Tendsto y w.base _ from ha)
  let Y (X : ℕ) (u : α → ZMod (P X)) := F (G.configValue Ω (f X) (x X) u)
  let S (X : ℕ) (n : ℕ) : α → ZMod (P X) := fun j => (d X j : ZMod (P X))*n
  let C (X : ℕ) := (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X (x X).val))
  have hN (X) : 0 < P X ^ 2 := pow_pos (NeZero.pos _) _
  have hY (X : ℕ) :
      (𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) (x X) h)) - C X =
        𝔼 u : α → ZMod (P X), ((𝔼 n ∈ range (P X^2), Y X (u + S X n)) - C X) := by
    rw [expect_sub_distrib,Fintype.expect_const,e396_line_translate (hN X)]
  change Tendsto (fun X => (𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) (x X) h)) - C X) _ _
  simp_rw [hY]
  refine e396_line_mean (fun u => ?_)
  have hu' := hu (fun X => (x X).val) (fun X j => (u X j).val) y z
    (fun X _ => by simp only [Int.cast_natCast,y]) hz
  refine (hu'.moving_test hN hF).congr' (Eventually.of_forall ?_)
  intro X
  refine congrArg₂ (· - ·) (expect_congr rfl ?_) ?_
  · intro n _
    have hx := G.configRead_line (hg X) (hp X) h₀ (x X) (u X) (m X) (d X) (y X) (z X)
      (hm X) (fun _ => rfl) (hz X) n
    have hz' : (x X) + (m X:ZMod (P X))*(n:ZMod (P X)) = x X := by simp [hm X h₁]
    rw [hz'] at hx
    exact congrArg F hx
  · rw [← G.root_avg Ω hΩ hb F (y X),show G.proj (y X) = _ from G.proj_mul_int _ (hz X)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.rooted (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) (hr : (G.config Ω.atRoot).Ready w.u)
    (F : C((T : Ω.top) → G.Space,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ x : ZMod (P X),
      |(𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h)) -
        (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X x.val))| < ε := by
  have he := e396_line_uniform (f := fun X x =>
      (𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h)) -
        (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X x.val)))
    (hbal.rooted_sequence ht hg hp hΩ hb hr F) (Metric.ball_mem_nhds 0 hε)
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using he
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_line_complex {f : ℕ → ℂ} {a : ℂ} {l : Filter ℕ}
    (hr : Tendsto (fun X => (f X).re) l (𝓝 a.re))
    (hi : Tendsto (fun X => (f X).im) l (𝓝 a.im)) :
    Tendsto f l (𝓝 a) := by
  have he := ((Complex.continuous_ofReal.tendsto a.re).comp hr).add
    (((Complex.continuous_ofReal.tendsto a.im).comp hi).mul_const Complex.I)
  simpa only [Function.comp_apply,Complex.re_add_im] using he

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    {G : E396Nil ι} {Ω : E396Shape α} {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.free_complex (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : Ω.base = ∅) (hr : (G.config Ω).Ready w.u)
    (F : C((T : Ω.top) → G.Space,ℂ)) :
    Tendsto (fun X => 𝔼 x : ZMod (P X), 𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h))
      w.base (𝓝 ((G.config Ω).haar (F.comp (G.configMap Ω)))) := by
  let R : C((T : Ω.top) → G.Space,ℝ) := ⟨_,Complex.continuous_re.comp F.continuous⟩
  let I : C((T : Ω.top) → G.Space,ℝ) := ⟨_,Complex.continuous_im.comp F.continuous⟩
  apply e396_line_complex
  · have he := (G.config Ω).haar_re (F.comp (G.configMap Ω)) (R.comp (G.configMap Ω)) (fun _ => rfl)
    simp_rw [Complex.re_expect,← he]
    exact hbal.free ht hg hp hΩ hr R
  · have he := (G.config Ω).haar_clm (F.comp (G.configMap Ω)) Complex.imCLM
      (I.comp (G.configMap Ω)) (fun _ => rfl)
    change _ = Complex.im _ at he
    simp_rw [Complex.im_expect,← he]
    exact hbal.free ht hg hp hΩ hr I

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.rooted_complex (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) (hr : (G.config Ω.atRoot).Ready w.u)
    (F : C((T : Ω.top) → G.Space,ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ x : ZMod (P X),
      ‖(𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h)) -
        (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X x.val))‖ < ε := by
  let R : C((T : Ω.top) → G.Space,ℝ) := ⟨_,Complex.continuous_re.comp F.continuous⟩
  let I : C((T : Ω.top) → G.Space,ℝ) := ⟨_,Complex.continuous_im.comp F.continuous⟩
  let D (X : ℕ) (x : ZMod (P X)) :=
      (𝔼 h : α → ZMod (P X), F (G.configValue Ω (f X) x h)) -
        (G.rootExact Ω hΩ hb).avg (F.comp (G.configMap Ω)) (G.proj (f X x.val))
  have hd (x : ∀ X, ZMod (P X)) : Tendsto (fun X => D X (x X)) w.base (𝓝 0) := by
    apply e396_line_complex
    · have he (y) := (G.config Ω.atRoot).haar_re (F.comp (G.configRead Ω.atRoot y))
        (R.comp (G.configRead Ω.atRoot y)) (fun _ => rfl)
      simp_rw [D,Complex.sub_re,Complex.re_expect,G.root_avg,← he,← G.root_avg Ω hΩ hb,Complex.zero_re]
      exact hbal.rooted_sequence ht hg hp hΩ hb hr R x
    · have he (y) := (G.config Ω.atRoot).haar_clm (F.comp (G.configRead Ω.atRoot y)) Complex.imCLM
        (I.comp (G.configRead Ω.atRoot y)) (fun _ => rfl)
      change ∀ y, _ = Complex.im _ at he
      simp_rw [D,Complex.sub_im,Complex.im_expect,G.root_avg,← he,← G.root_avg Ω hΩ hb,Complex.zero_im]
      exact hbal.rooted_sequence ht hg hp hΩ hb hr I x
  simpa only [D,Metric.mem_ball,dist_zero_right] using
    e396_line_uniform (f:=D) hd (Metric.ball_mem_nhds 0 hε)
end
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype α] [Fintype ι]
    {G : E396Nil ι} {Ω : E396Shape α} {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.single (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) (hr : (G.config Ω).Ready w.u)
    (F : C(G.Space,ℝ)) :
    Tendsto (fun X => 𝔼 x : ZMod (P X), F (G.proj (f X x.val))) w.base (𝓝 (G.haar F)) := by
  let R : C((T : Ω.top) → G.Space,ℝ) :=
    ⟨_,F.continuous.comp (continuous_apply (⟨∅,hΩ⟩ : Ω.top))⟩
  have he : (G.config Ω).haar (R.comp (G.configMap Ω)) = G.haar F := by
    refine (G.config Ω).haar_push (G.evalHom Ω ∅ hΩ).map ?_ F
    intro b
    refine ⟨G.config_const Ω b,fun x => ?_⟩
    rw [E396Nil.Hom.map_act]
    exact congrArg (fun z => G.act z ((G.evalHom Ω ∅ hΩ).map x)) (G.eval_const Ω hΩ hb b ∅)
  rw [← he]
  refine (hbal.free ht hg hp hb hr R).congr' (Eventually.of_forall ?_)
  intro X
  apply expect_congr rfl
  intro x _
  simp [R,E396Nil.configValue]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.dense (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hΩ : ∅ ∈ Ω.top) (hb : Ω.base = ∅) (hr : (G.config Ω).Ready w.u)
    (S : Set G.Space) (hS : IsClosed S)
    (hs : ∀ᶠ X in w.base, ∀ x : ZMod (P X), G.proj (f X x.val) ∈ S) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  by_contra ha
  have := G.instCompact
  have := G.instT2
  obtain ⟨F,hF,h₁,h₀⟩ := exists_continuous_zero_one_of_isClosed
    hS (isClosed_singleton (x:=a)) (by simpa using ha)
  have hpos := G.haar_pos F (fun y => (h₀ y).1) (x:=a) (by rw [h₁ (Set.mem_singleton _)]; norm_num)
  have he := (hbal.single ht hg hp hΩ hb hr F).eventually (lt_mem_nhds hpos)
  obtain ⟨X,hX,hX'⟩ := (hs.and he).exists
  have hz (x : ZMod (P X)) : F (G.proj (f X x.val)) = 0 := hF (hX x)
  simp only [hz,Fintype.expect_const,lt_self_iff_false] at hX'
end
end

                   
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

open E396Mid (V Grid Kernel)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {w : E396Window}
    {f : ℕ → ℝ → ι → ℝ} {k d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.anchorLaw (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (hr : (G.config (E396Shape.cube (α:=Fin k) false)).Ready w.u)
    (hr' : (G.config (E396Shape.cube (α:=Fin k) false).atRoot).Ready w.u)
    (hd : Decoupling k w (P:=P) (fun X z => G.proj (f X z.val))) :
    (have := G.instCompact; RootLaw k w (P:=P) (fun X z => G.proj (f X z.val))) := by
  have := G.instCompact
  let Ω := E396Shape.cube (α:=Fin k) false
  have hm (S : V k) : S ∈ Ω.top := mem_univ _
  have hb : Ω.base = ∅ := rfl
  let emb : C((S : Ω.top) → G.Space,V k → G.Space) :=
    ⟨fun y S => y ⟨S,hm S⟩,continuous_pi fun S => continuous_apply _⟩
  have := (G.config Ω).instCompact
  let U := emb.comp (G.configMap Ω)
  let D := G.rootExact Ω (hm ∅) hb
  refine ⟨?_,?_,?_,hd⟩
  · intro s hs hs' u
    rw [hbal.dense (Ω:=Ω) ht hg hp (hm ∅) hb hr s hs hs']
    exact Set.mem_univ _
  · refine ⟨D.avg.comp (ContinuousMap.compCLM ℝ ℝ U), D.avg_one, ?_, ?_⟩
    · intro ψ hψ u
      exact D.avg_nonneg (ψ.comp U) u (fun _ _ => hψ _)
    · intro ψ δ hδ
      filter_upwards [hbal.rooted (Ω:=Ω) ht hg hp (hm ∅) hb hr' (ψ.comp emb) δ hδ] with X hX z
      exact (hX z).le
  · refine ⟨D.avg.comp (ContinuousMap.compCLM ℂ ℂ U),?_,?_⟩
    · intro ψ
      exact (D.avg_norm (ψ.comp U)).trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        (fun _ => ψ.norm_coe_le_norm _))
    · intro ψ δ hδ
      filter_upwards [hbal.rooted_complex (Ω:=Ω) ht hg hp (hm ∅) hb hr' (ψ.comp emb) δ hδ] with X hX z
      exact (hX z).le
end
end

                    
section
open Finset Topology
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unit_extension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace Y] {i : X → Y} (hi : IsClosedEmbedding i)
    (f : C(X,ℂ)) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : C(Y,ℂ), (∀ y, ‖g y‖ ≤ 1) ∧ ∀ x, g (i x) = f x := by
  obtain ⟨g,hg⟩ := f.exists_extension' hi
  let c (y : Y) := max 1 ‖g y‖
  have hc : Continuous c := continuous_const.max g.continuous.norm
  have hp (y : Y) : 0 < c y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨⟨fun y => (c y)⁻¹ • g y, (hc.inv₀ (fun y => (hp y).ne')).smul g.continuous⟩,?_,?_⟩
  · intro y
    change ‖(c y)⁻¹ • g y‖ ≤ 1
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (hp y).le,inv_mul_le_iff₀ (hp y),mul_one]
    exact le_max_right _ _
  · intro x
    have e : g (i x) = f x := congrFun hg x
    change (max 1 ‖g (i x)‖)⁻¹ • g (i x) = f x
    rw [e,max_eq_left (hf x),inv_one,one_smul]

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι)
    (Ω A B Δ : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.takeValues {X : Type} [TopologicalSpace X] (hA : A.top ⊆ Ω.top) :
    C((Ω.top → X),A.top → X) where
  toFun := fun y T => y ⟨T.val,hA T.property⟩
  continuous_toFun := continuous_pi fun _ => continuous_apply _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configValues_res (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (q : (G.config Ω).Space) :
    G.configMap A ((G.configExact Ω A hA hA').res.map q) =
      Ω.takeValues A hA (G.configMap Ω q) := by
  obtain ⟨u,rfl⟩ := (G.config Ω).proj_surjective q
  exact funext fun T => congrArg G.proj
    (G.evalFace_restrict Ω A hA hA'.le u T.val T.property)

variable [Finite ι] [Finite α]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.root_tower (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (h₀ : ∅ ∈ A.top) (hb : Ω.base = ∅)
    {𝕜 : Type} [RCLike 𝕜] (f : C((G.config Ω).Space,𝕜)) :
    (G.rootExact A h₀ (hA'.trans hb)).avg ((G.configExact Ω A hA hA').avg f) =
      (G.rootExact Ω (hA h₀) hb).avg f :=
  E396Nil.Exact.avg_tower (G.rootExact Ω (hA h₀) hb) (G.configExact Ω A hA hA')
    (G.rootExact A h₀ (hA'.trans hb))
    (fun u => G.evalFace_restrict Ω A hA hA'.le u ∅ h₀) f

end
end

                
section
open Finset Topology Function E396Anchor E396Mid
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Anchor.RAxis (k : ℕ) := Fin 4 × Fin k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectMain (k : ℕ) : E396Shape (RAxis k) :=
  E396Shape.free univ (by simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectFirst (k : ℕ) : E396Shape (RAxis k) :=
  E396Shape.free {U | ∀ p ∈ U, p.1 = 0 ∨ p.1 = 1} (by
    intro U T h hT
    exact mem_filter.mpr ⟨mem_univ _,fun p hp => (mem_filter.mp hT).2 p (h hp)⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectRest (k : ℕ) : E396Shape (RAxis k) :=
  E396Shape.free {U | (∀ p ∈ U, p.1 ≠ 0) ∨ ∀ p ∈ U, p.1 ≠ 1} (by
    intro U T h hT
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.imp
      (fun hh p hp => hh p (h hp)) (fun hh p hp => hh p (h hp))⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectPure (k : ℕ) : E396Shape (RAxis k) :=
  E396Shape.free {U | (∀ p ∈ U, p.1 = 0) ∨ ∀ p ∈ U, p.1 = 1} (by
    intro U T h hT
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.imp
      (fun hh p hp => hh p (h hp)) (fun hh p hp => hh p (h hp))⟩)

variable {k : ℕ} {U : Finset (RAxis k)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectFirst_mem :
    U ∈ (rectFirst k).top ↔ ∀ p ∈ U, p.1 = 0 ∨ p.1 = 1 := by
  simp [rectFirst,E396Shape.free]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectRest_mem :
    U ∈ (rectRest k).top ↔ (∀ p ∈ U, p.1 ≠ 0) ∨ ∀ p ∈ U, p.1 ≠ 1 := by
  simp [rectRest,E396Shape.free]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPure_mem :
    U ∈ (rectPure k).top ↔ (∀ p ∈ U, p.1 = 0) ∨ ∀ p ∈ U, p.1 = 1 := by
  simp [rectPure,E396Shape.free]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPure_first : (rectPure k).top ⊆ (rectFirst k).top := by
  intro T h
  exact rectFirst_mem.mpr fun p hp => (rectPure_mem.mp h).imp
    (fun hh => hh p hp) (fun hh => hh p hp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPure_rest : (rectPure k).top ⊆ (rectRest k).top := by
  intro T h
  exact rectRest_mem.mpr ((rectPure_mem.mp h).symm.imp
    (fun hh p hp => by rw [hh p hp]; decide)
    (fun hh p hp => by rw [hh p hp]; decide))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPure_inter (U : Finset (RAxis k)) (h : U ∈ (rectFirst k).top)
    (h' : U ∈ (rectRest k).top) : U ∈ (rectPure k).top :=
  rectPure_mem.mpr ((rectRest_mem.mp h').symm.imp
    (fun hh p hp => (rectFirst_mem.mp h p hp).resolve_right (hh p hp))
    (fun hh p hp => (rectFirst_mem.mp h p hp).resolve_left (hh p hp)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectLeg (a : Fin 4) (S : V k) : Finset (RAxis k) :=
  S.image (Prod.mk a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectLeg_fst {p : RAxis k} {a : Fin 4} {S : V k} (h : p ∈ rectLeg a S) :
    p.1 = a := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectLeg_image {a : Fin 4} (h : ∀ p ∈ U, p.1 = a) :
    rectLeg a (U.image Prod.snd) = U := by
  unfold rectLeg
  rw [image_image]
  exact image_congr (fun p hp => show (a,p.2) = p by rw [← h p hp]) |>.trans image_id

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectPair (a b : Fin 4) (S T : V k) : Finset (RAxis k) :=
  rectLeg a S ∪ rectLeg b T

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPair_fst {p : RAxis k} {a b : Fin 4} {S T : V k}
    (h : p ∈ rectPair a b S T) : p.1 = a ∨ p.1 = b :=
  (mem_union.mp h).imp rectLeg_fst rectLeg_fst

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPair_first (S T : V k) : rectPair 0 1 S T ∈ (rectFirst k).top :=
  rectFirst_mem.mpr fun _ hp => rectPair_fst hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPair_rest {a b : Fin 4}
    (h : (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 1 ∧ b ≠ 1)) (S T : V k) :
    rectPair a b S T ∈ (rectRest k).top := by
  have hn {i} (hi : a ≠ i ∧ b ≠ i) (p) (hp : p ∈ rectPair a b S T) : p.1 ≠ i :=
    (rectPair_fst hp).elim (fun e => e.symm ▸ hi.1) (fun e => e.symm ▸ hi.2)
  exact rectRest_mem.mpr (h.imp hn hn)

end
end

                       
section
open Finset Topology
open scoped ComplexConjugate BigOperators
noncomputable section

variable {α ι : Type} [DecidableEq α] (G : E396Nil ι)
    (Ω A B Δ : E396Shape α) [Finite ι] [Finite α]

                                                                         
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.config_separate (hA : A.top ⊆ Ω.top) (hA' : A.base = Ω.base)
    (hB : B.top ⊆ Ω.top) (hB' : B.base = Ω.base)
    (hΔ : Δ.top ⊆ A.top) (hΔ' : Δ.base = A.base)
    (hΔB : Δ.top ⊆ B.top) (hAB : ∀ S ∈ A.top, S ∈ B.top → S ∈ Δ.top)
    (h₀ : ∅ ∈ Δ.top) (hb : Ω.base = ∅)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (i : C((Δ.top → G.Space),Y)) (hi : Function.Injective i)
    (F : C((A.top → G.Space),ℂ)) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ∃ R : C(Y,ℂ), (∀ y, ‖R y‖ ≤ 1) ∧ ∀ T : C((B.top → G.Space),ℂ),
      (G.rootExact Ω (hA (hΔ h₀)) hb).avg
        (((T.comp (Ω.takeValues B hB)) *
          (F.comp (Ω.takeValues A hA) - (R.comp i).comp (Ω.takeValues Δ (hΔ.trans hA)))).comp
             (G.configMap Ω)) = 0 := by
  let D := G.configExact A Δ hΔ hΔ'
  let j := i.comp (G.configMap Δ)
  have := (G.config Δ).instCompact
  have hj : IsClosedEmbedding j :=
    j.continuous.isClosedEmbedding (hi.comp (G.configMap_injective Δ))
  let f := F.comp (G.configMap A)
  obtain ⟨R,hR,he⟩ := e396_unit_extension hj (D.avg f)
    (fun q => D.avg_bound f q (fun x _ => hF _))
  refine ⟨R,hR,fun T => ?_⟩
  let g := f - (R.comp j).comp D.res.map
  have hg : D.avg g = 0 := by
    change D.avg (f - (R.comp j).comp D.res.map) = 0
    rw [map_sub,D.avg_pull,sub_eq_zero]
    exact ContinuousMap.ext fun q => (he q).symm
  let L := G.configExact Ω B hB hB'
  let M := G.configExact Ω A hA hA'
  let t := T.comp (G.configMap B)
  have hv : ((T.comp (Ω.takeValues B hB)) *
          (F.comp (Ω.takeValues A hA) - (R.comp i).comp (Ω.takeValues Δ (hΔ.trans hA)))).comp
             (G.configMap Ω) = t.comp L.res.map * g.comp M.res.map := by
    ext x
    simp only [t,g,f,j,D,L,M,ContinuousMap.comp_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,G.configValues_res]
    rfl
  have hn := G.config_independent Ω A B Δ hA hA' hB hB' hΔ hΔ' hΔB hAB t g
  rw [hv,← G.root_tower Ω Δ (hΔ.trans hA) (hΔ'.trans hA') h₀ hb,hn,hg]
  simp

end
end

                    
section
open Finset Topology Function E396Anchor
open E396Mid (V Grid)
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {Y : Type} [TopologicalSpace Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectView (k : ℕ) (Y : Type) [TopologicalSpace Y] :
    C(((rectPure k).top → Y),(V k → Y) × (V k → Y)) where
  toFun := fun y => (fun S => y ⟨rectLeg 0 S,rectPure_mem.mpr (.inl fun _ h => rectLeg_fst h)⟩,
                     fun S => y ⟨rectLeg 1 S,rectPure_mem.mpr (.inr fun _ h => rectLeg_fst h)⟩)
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectView_injective :
    Function.Injective (rectView k Y) := by
  intro x y he
  funext U
  rcases rectPure_mem.mp U.property with h|h
  · have H := congrFun (congrArg Prod.fst he) (U.val.image Prod.snd)
    exact (show (⟨rectLeg 0 (U.val.image Prod.snd),rectPure_mem.mpr
      (.inl fun _ h => rectLeg_fst h)⟩ : (rectPure k).top) = U
      from Subtype.ext (rectLeg_image h)) ▸ H
  · have H := congrFun (congrArg Prod.snd he) (U.val.image Prod.snd)
    exact (show (⟨rectLeg 1 (U.val.image Prod.snd),rectPure_mem.mpr
      (.inr fun _ h => rectLeg_fst h)⟩ : (rectPure k).top) = U
      from Subtype.ext (rectLeg_image h)) ▸ H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectMix (D : C(V k → Y,ℂ)) {Ω : E396Shape (RAxis k)} (a b : Fin 4)
    (h : ∀ S T, rectPair a b S T ∈ Ω.top) : C((Ω.top → Y),ℂ) where
  toFun := fun y => mixed D (fun S T => y ⟨rectPair a b S T,h S T⟩)
  continuous_toFun := (mixed_cont D.continuous).comp
    (show Continuous (fun y : Ω.top → Y => fun S T => y ⟨rectPair a b S T,h S T⟩) from
      continuous_pi fun _ => continuous_pi fun _ => continuous_apply _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectL (D : C(V k → Y,ℂ)) : C(((rectFirst k).top → Y),ℂ) :=
  rectMix D 0 1 rectPair_first

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectR (D : C(V k → Y,ℂ)) : C(((rectRest k).top → Y),ℂ) :=
  let p := rectMix D (Ω := rectRest k) 0 3 (rectPair_rest (by decide))
  let q := rectMix D (Ω := rectRest k) 2 1 (rectPair_rest (by decide))
  let r := rectMix D (Ω := rectRest k) 2 3 (rectPair_rest (by decide))
  ⟨fun y => conj (p y) * conj (q y) * r y,by fun_prop⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectDiff (D : C(V k → Y,ℂ)) (R : C((V k → Y) × (V k → Y),ℂ)) :
    C(((rectMain k).top → Y),ℂ) :=
  ((rectR D).comp ((rectMain k).takeValues _ (subset_univ _))) *
    ((rectL D).comp ((rectMain k).takeValues _ (subset_univ _)) -
      (R.comp (rectView k Y)).comp ((rectMain k).takeValues _ (subset_univ _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rect_condition {ι : Type} [Finite ι] (G : E396Nil ι)
    (D : C(V k → G.Space,ℂ)) (hD : ∀ y, ‖D y‖ ≤ 1) :
    ∃ R : C((V k → G.Space) × (V k → G.Space),ℂ), (∀ y, ‖R y‖ ≤ 1) ∧
    (G.rootExact (rectMain k) (mem_univ _) rfl).avg
      ((rectDiff D R).comp (G.configMap (rectMain k))) = 0 := by
  have := G.instCompact
  have := G.instT2
  obtain ⟨R,hR,he⟩ := G.config_separate (rectMain k) (rectFirst k) (rectRest k) (rectPure k)
    (subset_univ _) rfl (subset_univ _) rfl rectPure_first rfl rectPure_rest rectPure_inter
    (rectPure_mem.mpr (by simp)) rfl (rectView k G.Space) rectView_injective
    (rectL D) (fun _ => mixed_bound hD _)
  exact ⟨R,hR,he (rectR D)⟩

end
end

                      
section
open Finset Topology Function E396Anchor E396Rank
open E396Mid (V Grid)
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {Y A : Type} [TopologicalSpace Y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectArgs (A : Type) (k : ℕ) :
    (RAxis k → A) ≃ ((Fin k → A) × (Fin k → A) × (Fin k → A) × (Fin k → A)) where
  toFun := fun u => (fun j => u (0,j),fun j => u (1,j),fun j => u (2,j),fun j => u (3,j))
  invFun := fun h p => ![h.1,h.2.1,h.2.2.1,h.2.2.2] p.1 p.2
  left_inv := by
    intro u
    funext ⟨i,j⟩
    fin_cases i <;> rfl
  right_inv := by rintro ⟨h,g,h',g'⟩; rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rect_expect [Fintype A] (Q R : (Fin k → A) → (Fin k → A) → ℂ) :
    rect Q Q - rect R Q = 𝔼 u : RAxis k → A,
      let a := rectArgs A k u
      tri Q a.1 a.2.1 a.2.2.1 a.2.2.2 * (Q a.1 a.2.1 - R a.1 a.2.1) := by
  let f (a : (Fin k → A) × (Fin k → A) × (Fin k → A) × (Fin k → A)) :=
    tri Q a.1 a.2.1 a.2.2.1 a.2.2.2 * (Q a.1 a.2.1 - R a.1 a.2.1)
  rw [Fintype.expect_equiv (rectArgs A k) _ f (fun _ => rfl)]
  simp only [← univ_product_univ,expect_product,f,mul_sub,expect_sub_distrib,rect]
  simp only [mul_comm]

variable [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectLeg_sum (u : RAxis k → A) (a : Fin 4) (S : V k) :
    ∑ p ∈ rectLeg a S, u p = ∑ j ∈ S, u (a,j) := by
  rw [rectLeg,sum_image]
  exact fun _ _ _ _ e => congrArg Prod.snd e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectPair_sum (u : RAxis k → A) {a b : Fin 4} (h : a ≠ b) (S T : V k) :
    ∑ p ∈ rectPair a b S T, u p = (∑ j ∈ S, u (a,j)) + ∑ j ∈ T, u (b,j) := by
  have hd : Disjoint (rectLeg a S) (rectLeg b T) :=
    disjoint_left.mpr fun _ hp hq => h ((rectLeg_fst hp).symm.trans (rectLeg_fst hq))
  rw [rectPair,sum_union hd,rectLeg_sum,rectLeg_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rectData (k : ℕ) (b : A → Y) (z : A) (u : RAxis k → A)
    (U : (rectMain k).top) := b (z + ∑ p ∈ U.val, u p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectMix_eval (D : C(V k → Y,ℂ)) (b : A → Y) (z : A) (u : RAxis k → A)
    {Ω : E396Shape (RAxis k)} (s : Ω.top ⊆ (rectMain k).top)
    (i j : Fin 4) (h : ∀ S T, rectPair i j S T ∈ Ω.top) (hn : i ≠ j) :
    rectMix D i j h ((rectMain k).takeValues Ω s (rectData k b z u)) =
    outer (fun x t => D (record b x t)) z (fun a => u (i,a)) (fun a => u (j,a)) := by
  rw [← mixed_record]
  refine congrArg (mixed D) (funext fun S => funext fun T => ?_)
  change b (z + ∑ p ∈ rectPair i j S T, u p) = b ((z + ∑ a ∈ S, u (i,a)) + ∑ a ∈ T, u (j,a))
  rw [rectPair_sum u hn,add_assoc]

end
end

                    
section
open Finset Topology Function E396Anchor E396Rank Filter
open E396Mid (V Grid)
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectView_eval (b : A → Y) (z : A) (u : RAxis k → A)
    (s : (rectPure k).top ⊆ (rectMain k).top) :
    rectView k Y ((rectMain k).takeValues _ s (rectData k b z u)) =
    (record b z (fun a => u (0,a)),record b z (fun a => u (1,a))) := by
  apply Prod.ext <;> funext S <;> simp only [rectView,ContinuousMap.coe_mk,E396Shape.takeValues,
    rectData,rectLeg_sum,record,corner]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectDiff_mean [Fintype A] (D : C(V k → Y,ℂ))
    (R : C((V k → Y) × (V k → Y),ℂ)) (b : A → Y) (z : A) :
    let Q := outer (fun x h => D (record b x h)) z
    let S := fun h g => R (record b z h, record b z g)
    rect Q Q - rect S Q = 𝔼 u : RAxis k → A, rectDiff D R (rectData k b z u) := by
  dsimp only
  rw [rect_expect]
  apply expect_congr rfl
  intro u _
  let s : (rectRest k).top ⊆ (rectMain k).top := subset_univ _
  have h₁ := rectMix_eval D b z u s 0 3 (rectPair_rest (by decide)) (by decide)
  have h₂ := rectMix_eval D b z u s 2 1 (rectPair_rest (by decide)) (by decide)
  have h₃ := rectMix_eval D b z u s 2 3 (rectPair_rest (by decide)) (by decide)
  have h₀ := rectMix_eval D b z u (Ω := rectFirst k) (subset_univ _) 0 1 rectPair_first (by decide)
  have hv := rectView_eval b z u (subset_univ _)
  exact (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg conj h₁) (congrArg conj h₂)) h₃)
    (congrArg₂ (· - ·) h₀ (congrArg R hv))).symm

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G : E396Nil ι} {w : E396Window}
    {P : ℕ → ℕ} [∀ X, NeZero (P X)] {f : ℕ → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Balanced.decouple (hbal : G.Balanced w f) (ht : Tendsto P w.base atTop)
    (hg : ∀ X, G.Seq (f X)) (hp : ∀ X, G.Period (f X) (P X))
    (k : ℕ) (hr : (G.config (rectMain k).atRoot).Ready w.u) :
    Decoupling (P := P) k w (fun X z => G.proj (f X z.val)) := by
  intro D hD
  obtain ⟨R,hR,he⟩ := G.rect_condition D hD
  refine ⟨R,hR,fun δ hδ => ?_⟩
  filter_upwards [hbal.rooted_complex ht hg hp (Ω := rectMain k) (mem_univ _) rfl hr
    (rectDiff D R) δ hδ] with X hX z
  have H := hX z
  rw [he,ContinuousMap.zero_apply,sub_zero] at H
  dsimp only
  rw [rectDiff_mean D R (fun x : ZMod (P X) => G.proj (f X x.val)) z]
  exact H.le

end
end

              
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.chord (a : UnitAddCircle) :
    4 * ‖a‖ ≤ ‖e396_character a - 1‖ := by
  obtain ⟨x,hx,he⟩ := e396_torus_lift_exists a
  have hh : |x| ≤ 1/2 := by
    rw [he]; simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x:=a) one_ne_zero
  have hp := Real.pi_pos
  have hθ : |Real.pi*x| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hh hp.le]
  have hs := Real.mul_abs_le_abs_sin hθ
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [← he,← hx,e396_character,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,
    mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show (2 * Real.pi * x) / 2 = Real.pi*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.chord_sub (a b : UnitAddCircle) :
    4 * ‖a-b‖ ≤ ‖e396_character a - e396_character b‖ := by
  have h := chord (a-b)
  have hh := norm_mul (e396_character (a-b)-1) (e396_character b)
  rw [norm_char,mul_one,sub_mul,one_mul,← e396_character_add,sub_add_cancel] at hh
  rwa [hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.argument_le (z : ℂ) (hz : z ≠ 0) : ‖e396_argument z‖ ≤ ‖z-1‖ := by
  have he : ‖e396_character (e396_argument z) - z‖ = |‖z‖ - 1| := by
    have H : e396_character (e396_argument z) * (‖z‖ : ℂ) = z := by
      rw [e396_character_argument hz,div_mul_cancel₀ _ (by simp [hz])]
    calc
      _ = ‖e396_character (e396_argument z) * ((‖z‖:ℂ)-1)‖ := by
        rw [mul_sub,H,mul_one,norm_sub_rev]
      _ = _ := by
        rw [norm_mul,norm_char,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs]
  have h := norm_sub_le_norm_sub_add_norm_sub (e396_character (e396_argument z)) z 1
  have hh := abs_norm_sub_norm_le z 1
  rw [he] at h
  rw [norm_one] at hh
  linarith [chord (e396_argument z),norm_nonneg (z-1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.lift_small (u : UnitAddCircle) (h : ‖u‖ < 1/3) :
    ContinuousAt e396_torus_lift u := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (1/3 - ‖u‖),lt_min hε (by linarith),?_⟩
  intro t ht
  rw [dist_eq_norm,lt_min_iff] at ht
  have ha : ‖t‖ < 1/3 := by linarith [norm_sub_norm_le t u]
  have hb : ‖t-u‖ < 1/3 := by linarith [norm_nonneg u]
  let r := max ‖t-u‖ (max ‖u‖ ‖t‖)
  have hr : r < 1/3 := max_lt hb (max_lt h ha)
  have he := e396_torus_lift_add (ε:=r) (by linarith)
    ((le_max_right ‖u‖ ‖t‖).trans (le_max_right _ _)) (le_max_left _ _)
    ((le_max_left ‖u‖ ‖t‖).trans (le_max_right _ _)) (sub_add_cancel t u).symm
  rw [dist_eq_norm,he,add_sub_cancel_right,Real.norm_eq_abs,e396_torus_lift_abs]
  exact ht.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.real_lift_small {x : ℝ} (h : |x| ≤ 1/2) :
    ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa only [abs_one])
end
end

                      
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.re_char_arg (z : ℂ) :
    (conj (e396_character (e396_argument z)) * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  suffices hh : conj (e396_character (e396_argument z)) * z = (‖z‖ : ℂ) by
    rw [hh,Complex.ofReal_re]
  rw [e396_character_argument hz,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
    mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.tangent (ε : ℝ) (t z : ℂ) (ht : ‖t‖ ≤ 1) (hz : ‖z‖ = 1) :
    ε * ‖t - z‖ + (conj z * t).re ≤ 1 + ε^2 / 2 := by
  have hs : ‖t-z‖^2 ≤ 2 * (1 - (conj z * t).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hz,mul_comm (conj z) t]
    nlinarith [pow_le_pow_left₀ (norm_nonneg t) ht 2]
  nlinarith [sq_nonneg (‖t-z‖ - ε)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.loss {T : Type} [TopologicalSpace T] (f : C(T,ℂ)) (u : UnitAddCircle) :
    C(T,ℝ) := ⟨fun t => ‖f t - e396_character u‖, (f.continuous.sub continuous_const).norm⟩

variable {k : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} (K : Kernel cubes) {c : V k → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.concentration (hc : c ∈ cubes) {f : C(Grid k B,ℂ)}
    (hf : ∀ w, ‖f w‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hH : 1 - ‖K.cavg c f‖^2 ≤ ε^2/2) :
    K.avg c (loss f (e396_argument (K.cavg c f))) ≤ ε := by
  let u := e396_argument (K.cavg c f)
  have he : K.avg c (ε • loss f u + reF (conj (e396_character u) • f)) ≤ 1 + ε^2/2 :=
    K.avg_le hc fun w _ _ => tangent ε (f w) (e396_character u) (hf w) (norm_char u)
  rw [map_add,map_smul,smul_eq_mul,← K.cavg_re,K.cavg_mul,re_char_arg] at he
  have hb : ‖K.cavg c f‖ ≤ 1 := K.cavg_bound hc (fun w _ _ => hf w)
  apply le_of_mul_le_mul_left _ hε
  nlinarith [mul_nonneg (norm_nonneg (K.cavg c f)) (sub_nonneg.mpr hb)]
end
end

              
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ} {x : V k → X}

                                                                       
                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mid.Raw (K : Kernel cubes) (π : X → B) (act : UnitAddCircle → X → X)
    (A : C(X × (V k → B),ℂ)) (ε : ℝ) : Prop where
  bundle : E396CircleBundle π act
  bound : ∀ y t, ‖A (y,t)‖ ≤ 1
  equiv : ∀ y t, t ∈ cubes → π y = t ∅ → ∀ a,
    A (act a y,t) = e396_character a * A (y,t)
  symm : ∀ y t, t ∈ cubes → π y = t ∅ → ∀ σ, A (y,rotate σ t) = A (y,t)
  near : ∀ x, π ∘ x ∈ cubes → 1 - ‖K.prodAvg A π x‖^2 ≤ ε^2/2
  pos : 0 < ε
  small : ε < 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.phase (K : Kernel cubes) (A : C(X × (V k → B),ℂ)) (π : X → B)
    (x : V k → X) : UnitAddCircle := e396_argument (K.prodAvg A π x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.cont_permGrid (σ : Equiv.Perm (Fin k)) :
    Continuous (permGrid σ (B:=B)) :=
  continuous_pi fun S => continuous_pi fun T =>
    (continuous_apply (T.map σ.toEmbedding)).comp (continuous_apply (S.map σ.toEmbedding))

omit [TopologicalSpace B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.outer_permGrid (σ : Equiv.Perm (Fin k)) (w : Grid k B) :
    outer (permGrid σ w) = rotate σ (outer w) := by
  ext S
  simp [outer,permGrid,rotate]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.permOn (K : Kernel cubes) {c : V k → B} (hc : c ∈ cubes)
    (σ : Equiv.Perm (Fin k)) {f g : C(Grid k B,ℝ)}
    (h : ∀ w ∈ K.good, outer w = c → f w = g (permGrid σ w)) :
    K.avg c f = K.avg (rotate σ c) g := by
  let G := g.comp ⟨permGrid σ,cont_permGrid σ⟩
  exact (K.congr hc (g:=G) h).trans (K.perm _ hc _ _ _ (fun _ => rfl))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.cavg_permOn (K : Kernel cubes) {c : V k → B} (hc : c ∈ cubes)
    (σ : Equiv.Perm (Fin k)) {f g : C(Grid k B,ℂ)}
    (h : ∀ w ∈ K.good, outer w = c → f w = g (permGrid σ w)) :
    K.cavg c f = K.cavg (rotate σ c) g := by
  apply Complex.ext
  · exact K.permOn hc σ (fun w hw he => congrArg Complex.re (h w hw he))
  · exact K.permOn hc σ (fun w hw he => congrArg Complex.im (h w hw he))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.act_comp (H : E396CircleBundle π act) (x : V k → X)
    (u : V k → UnitAddCircle) :
    π ∘ (fun S => act (u S) (x S)) = π ∘ x :=
  funext fun _ => H.proj_act _ _

variable (H : Raw K π act A ε)

include H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.nonzero (hx : π ∘ x ∈ cubes) : K.prodAvg A π x ≠ 0 := by
  intro he
  have hh := H.near x hx
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
  nlinarith [H.pos,H.small]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.phase_cont [CompactSpace B] :
    ContinuousOn (K.phase A π) {x | π ∘ x ∈ cubes} :=
  fun _ hx => (e396_argument_cont (H.nonzero hx)).comp_continuousWithinAt
    (K.prodAvg_cont H.bundle.cont A _ hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.phase_equiv (hx : π ∘ x ∈ cubes) (u : V k → UnitAddCircle) :
    K.phase A π (fun S => act (u S) (x S)) = K.phase A π x + delta u := by
  have he : K.prodAvg A π (fun S => act (u S) (x S)) =
      e396_character (delta u) * K.prodAvg A π x := by
    unfold Kernel.prodAvg
    rw [act_comp H.bundle,← K.cavg_mul]
    refine K.cavg_congr hx ?_
    intro w hw h
    rw [ContinuousMap.smul_apply,smul_eq_mul,prodFn_apply,prodFn_apply,char_delta,← alt_mul]
    exact congrArg alt (funext (fun S => H.equiv _ _ (K.part _ hw S) (congrFun h S).symm _))
  unfold Kernel.phase
  rw [he,e396_argument_mul _ (H.nonzero hx),add_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.phase_symm (hx : π ∘ x ∈ cubes) (σ : Equiv.Perm (Fin k)) :
    K.phase A π (rotate σ x) = K.phase A π x := by
  unfold Kernel.phase Kernel.prodAvg
  symm
  apply congrArg e396_argument
  refine K.cavg_permOn hx σ ?_
  intro w hw h
  rw [prodFn_apply,prodFn_apply,← alt_perm (fun S => A (x S,w S)) σ]
  apply congrArg alt
  funext S
  exact (H.symm _ _ (K.part _ hw (S.map σ.toEmbedding))
    (congrFun h (S.map σ.toEmbedding)).symm σ).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.phase_loss (hx : π ∘ x ∈ cubes) :
    K.avg (π ∘ x) (loss (prodFn A x) (K.phase A π x)) ≤ ε :=
  K.concentration hx (fun _ => alt_bound (fun _ => H.bound _ _)) H.pos (H.near _ hx)
end
end

                
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.alt_alt (p : Grid k ℂ) :
    alt (fun S => alt (p S)) = ∏ T, alt (fun S => E396Rank.sign T.card (p S T)) := by
  unfold alt
  rw [Finset.prod_comm]
  exact prod_congr rfl fun S _ => by
    unfold E396Rank.sign
    by_cases h : Even S.card <;> simp [h,map_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.alt_factor (p : Grid k ℂ) (hp : Coherent p) (hb : ∀ S T, ‖p S T‖ ≤ 1) :
    ∃ a : ℂ, a = (‖a‖ : ℂ) ∧ ‖a‖ ≤ 1 ∧ alt (fun S => alt (p S)) = alt (outer p) * a := by
  let q (T : V k) := alt (fun S => E396Rank.sign T.card (p S T))
  have hq : q ∅ = alt (outer p) := by simp [q,E396Rank.sign]; rfl
  refine ⟨∏ T ∈ univ.erase ∅, q T,?_,?_,?_⟩
  · rw [norm_prod, Complex.ofReal_prod]
    refine prod_congr rfl fun T hT => ?_
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1
    exact alt_axis _ i (fun S h => congrArg _ (hp i S T h hi))
  · exact prodBound _ _ (fun T => alt_bound fun S => by rw [absSign]; exact hb _ _)
  · rw [alt_alt,← hq,mul_prod_erase _ q (mem_univ ∅)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.factor_error {x a : ℂ} (hx : ‖x‖ ≤ 1) (ha : a = (‖a‖:ℂ))
    (hb : ‖a‖ ≤ 1) : ‖x*a - x‖ ≤ 1 - ‖x*a‖ := by
  have he : ‖a-1‖ = 1 - ‖a‖ := by
    calc
      ‖a-1‖ = ‖(1:ℂ) - (‖a‖:ℂ)‖ := by rw [norm_sub_rev]; nth_rw 1 [ha]
      _ = 1 - ‖a‖ := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hb)]
  rw [← mul_sub_one,norm_mul,he,norm_mul]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.alt_grid_loss (p : Grid k ℂ) (hp : Coherent p) (hb : ∀ S T, ‖p S T‖ ≤ 1) :
    ‖alt (fun S => alt (p S)) - alt (outer p)‖ ≤ ∑ S, (1 - ‖alt (p S)‖) := by
  obtain ⟨a,ha,hb',he⟩ := alt_factor p hp hb
  refine le_trans ?_ (alt_loss (x:=fun S => alt (p S)) (fun S => alt_bound (hb S)))
  rw [he]
  exact factor_error (alt_bound (fun S => hb _ _)) ha hb'

                                                                      
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.subgrid_error (p : Grid k ℂ) (hp : Coherent p) (hb : ∀ S T, ‖p S T‖ ≤ 1)
    (u : V k → UnitAddCircle) (v : UnitAddCircle) :
    ‖e396_character (delta u) - e396_character v‖ ≤
      ‖alt (outer p) - e396_character v‖ + ∑ S, 2 * ‖alt (p S) - e396_character (u S)‖ := by
  have he := alt_grid_loss p hp hb
  have ht := alt_dist (x:=fun S => alt (p S)) (y:=fun S => e396_character (u S))
    (fun S => alt_bound (hb S)) (fun S => (norm_char _).le)
  have hh : ∑ S, (1 - ‖alt (p S)‖) ≤ ∑ S, ‖alt (p S) - e396_character (u S)‖ := by
    refine sum_le_sum (fun S _ => ?_)
    rw [norm_sub_rev]
    simpa only [norm_char] using norm_sub_norm_le (e396_character (u S)) (alt (p S))
  rw [char_delta,← Finset.mul_sum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (alt (fun S => alt (p S))) _).trans ?_
  rw [norm_sub_rev (alt (e396_character ∘ u))]
  refine (add_le_add ht (norm_sub_le_norm_sub_add_norm_sub _ (alt (outer p)) _)).trans ?_
  linarith
end
end

                  
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.projGrid (π : X → B) (g : Grid k X) : Grid k B := fun S => π ∘ g S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.proj_outer (π : X → B) (g : Grid k X) :
    outer (projGrid π g) = π ∘ outer g := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.proj_symm (π : X → B) (g : Grid k X) (σ : Equiv.Perm (Fin k)) :
    projGrid π (permGrid σ g) = permGrid σ (projGrid π g) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.totalError (k : ℕ) (ε : ℝ) : ℝ :=
  (1 + 2 * (Fintype.card (V k) : ℝ)) * ε

variable [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ} {x : V k → X}
variable {g : Grid k X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.admits (K : Kernel cubes) (π : X → B) :=
  {g : Grid k X | Coherent g ∧ projGrid π g ∈ K.good}

omit [TopologicalSpace X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.subcube (K : Kernel cubes) (hg : g ∈ K.admits π) (S : V k) :
    π ∘ g S ∈ cubes := K.part _ hg.2 S

omit [TopologicalSpace X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.outside (K : Kernel cubes) (hg : g ∈ K.admits π) :
    π ∘ outer g ∈ cubes := K.cube _ hg.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.gap (K : Kernel cubes) (A : C(X × (V k → B),ℂ)) (π : X → B)
    (g : Grid k X) : UnitAddCircle :=
  delta (fun S => K.phase A π (g S)) - K.phase A π (outer g)

variable (H : Raw K π act A ε)

include H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.gap_chord (hg : g ∈ K.admits π) :
    ‖e396_character (delta (fun S => K.phase A π (g S))) -
        e396_character (K.phase A π (outer g))‖ ≤ totalError k ε := by
  let f (z : V k → X) := loss (prodFn A z) (K.phase A π z)
  refine (K.refine _ hg.2 (f (outer g)) (fun S => (2 : ℝ) • f (g S)) _ ?_).trans ?_
  · intro Y hY
    let p : Grid k ℂ := fun S T => A (g S T,Y S T)
    have hp : Coherent p := by
      intro i S T hi ht
      unfold p
      rw [hY _ _ _ hi ht,hg.1 _ _ _ hi ht]
    exact subgrid_error p hp (fun _ _ => H.bound _ _) _ _
  · refine (add_le_add (H.phase_loss (K.outside hg))
      (sum_le_sum (g:=fun _ => 2 * ε) (fun S _ => ?_))).trans ?_
    · rw [map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (H.phase_loss (K.subcube hg S)) (by norm_num)
    · rw [sum_const,card_univ,nsmul_eq_mul,totalError]; exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.gap_le (hg : g ∈ K.admits π) : ‖K.gap A π g‖ ≤ totalError k ε := by
  refine le_trans ?_ (H.gap_chord hg)
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans (chord_sub _ _)
end
end

            
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Coherent.perm {g : Grid k X} (hg : Coherent g) (σ : Equiv.Perm (Fin k)) :
    Coherent (permGrid σ g) := by
  intro i S T hS hT
  unfold permGrid rotate
  rw [map_insert]
  exact hg _ _ _ (by simpa) (by simpa)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Coherent.map {g : Grid k X} (hg : Coherent g) (π : X → B) :
    Coherent (projGrid π g) :=
  fun i S T hS hT => congrArg π (hg i S T hS hT)

variable [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ} {x : V k → X}
variable {g l : Grid k X}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.cont_projGrid (hπ : Continuous π) : Continuous (projGrid π (k:=k)) :=
  continuous_pi fun S => continuous_pi fun T =>
    hπ.comp ((continuous_apply T).comp (continuous_apply S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.cont_outer : Continuous (outer (B:=X) (k:=k)) :=
  continuous_pi fun S => (continuous_apply ∅).comp (continuous_apply S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.closed_coherent [T2Space X] : IsClosed {g : Grid k X | Coherent g} := by
  simp only [Coherent, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun S => isClosed_iInter fun T =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply T).comp (continuous_apply S))
    ((continuous_apply T).comp (continuous_apply (insert i S)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.closed_admits [T2Space X] (K : Kernel cubes) (hπ : Continuous π) :
    IsClosed (K.admits π) :=
  closed_coherent.inter (K.closed.preimage (cont_projGrid hπ))

omit [TopologicalSpace X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.admits_perm (K : Kernel cubes) (hg : g ∈ K.admits π)
    (σ : Equiv.Perm (Fin k)) : permGrid σ g ∈ K.admits π :=
  ⟨hg.1.perm σ,K.perm_good _ hg.2 σ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.coherent_fibre (H : E396CircleBundle π act)
    (hg : Coherent g) (hl : Coherent l) (he : projGrid π g = projGrid π l) :
    ∃ u : Grid k UnitAddCircle, Coherent u ∧ ∀ S T, act (u S T) (g S T) = l S T := by
  choose u hu using (fun S T => (H.fibre (g S T) (l S T)).mp (congrFun (congrFun he S) T))
  refine ⟨u,?_,hu⟩
  intro i S T hS hT
  apply H.free (g S T)
  change act (u S T) _ = act (u (insert i S) T) _
  rw [hu,hg i S T hS hT,hl i S T hS hT,hu]

variable (H : Raw K π act A ε)

include H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.gap_eq (hg : g ∈ K.admits π) (hl : l ∈ K.admits π)
    (he : projGrid π g = projGrid π l) :
    K.gap A π g = K.gap A π l := by
  obtain ⟨u,hu,heq⟩ := coherent_fibre H.bundle hg.1 hl.1 he
  have hh (S) : K.phase A π (l S) = K.phase A π (g S) + delta (u S) := by
    rw [← H.phase_equiv (K.subcube hg S)]
    exact congrArg _ (funext fun T => (heq S T).symm)
  have ho : K.phase A π (outer l) = K.phase A π (outer g) + delta (outer u) := by
    rw [← H.phase_equiv (K.outside hg)]
    exact congrArg _ (funext fun S => (heq S ∅).symm)
  simp only [Kernel.gap,hh,ho,delta_add,delta_grid _ hu,add_sub_add_right_eq_sub]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.gap_perm (hg : g ∈ K.admits π) (σ : Equiv.Perm (Fin k)) :
    K.gap A π (permGrid σ g) = K.gap A π g := by
  unfold Kernel.gap
  rw [outer_permGrid,H.phase_symm (K.outside hg)]
  have he (S) : K.phase A π (permGrid σ g S) =
      rotate σ (fun T => K.phase A π (g T)) S :=
    H.phase_symm (K.subcube hg (S.map σ.toEmbedding)) _
  simp only [he,delta_perm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.gap_cont [CompactSpace B] :
    ContinuousOn (K.gap A π) (K.admits π) := by
  unfold Kernel.gap delta
  refine ContinuousOn.sub (continuousOn_finsetSum _ (fun S _ => ?_))
    (H.phase_cont.comp cont_outer.continuousOn (fun _ hg => K.outside hg))
  exact (H.phase_cont.comp (continuous_apply S).continuousOn
    (fun _ hg => K.subcube hg S)).zsmul ((-1:ℤ)^S.card)
end
end

            
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.projGrid_sec {π : X → B} {s : B → X} (hs : RightInverse s π)
    (w : Grid k B) : projGrid π (projGrid s w) = w :=
  funext fun _ => funext fun _ => hs _

variable [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ} {x : V k → X}
variable {g : Grid k X} {w : Grid k B}

omit [TopologicalSpace X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.admits_sec (K : Kernel cubes) {s : B → X} (hs : RightInverse s π)
    (hw : w ∈ K.good) : projGrid s w ∈ K.admits π :=
  ⟨(K.coherent _ hw).map s,(projGrid_sec hs w).symm ▸ hw⟩

                                                                     
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.Arc (K : Kernel cubes) (A : C(X × (V k → B),ℂ)) (π : X → B)
    (R : C(Grid k B,ℝ)) : Prop :=
  ∀ g ∈ K.admits π, R (projGrid π g) = e396_torus_lift (K.gap A π g)

variable (H : Raw K π act A ε) {R : C(Grid k B,ℝ)}

include H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.arc_exists [CompactSpace B] [T2Space B] [CompactSpace X] [T2Space X]
    (he : totalError k ε ≤ 1/10) : ∃ R, K.Arc A π R := by
  let s := surjInv H.bundle.surj
  have hs : RightInverse s π := rightInverse_surjInv H.bundle.surj
  let f (w : K.good) := e396_torus_lift (K.gap A π (projGrid s w.val))
  let p : K.admits π → K.good := fun g => ⟨projGrid π g.val,g.property.2⟩
  have hp : Continuous p :=
    ((cont_projGrid H.bundle.cont).comp continuous_subtype_val).subtype_mk _
  have ht : Surjective p := by
    intro w
    exact ⟨⟨projGrid s w.val,K.admits_sec hs w.property⟩,Subtype.ext (projGrid_sec hs _)⟩
  let : CompactSpace (K.admits π) :=
    isCompact_iff_compactSpace.mp (K.closed_admits H.bundle.cont).isCompact
  have hq := IsQuotientMap.of_surjective_continuous ht hp
  have heq (g : K.admits π) : f (p g) = e396_torus_lift (K.gap A π g.val) :=
    congrArg e396_torus_lift (H.gap_eq (K.admits_sec hs g.property.2) g.property
      (projGrid_sec hs _))
  have hf : Continuous f := by
    rw [hq.continuous_iff,show f ∘ p = _ from funext heq]
    apply continuous_iff_continuousAt.mpr
    intro g
    exact ContinuousAt.comp (f := (K.admits π).domRestrict (K.gap A π))
      (lift_small _ ((H.gap_le g.property).trans_lt (by linarith)))
      H.gap_cont.domRestrict.continuousAt
  obtain ⟨R,hR⟩ := (⟨f,hf⟩ : C(K.good,ℝ)).exists_extension' K.closed.isClosedEmbedding_subtypeVal
  exact ⟨R,fun g hg => (congrFun hR (p ⟨g,hg⟩)).trans (heq ⟨g,hg⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.arc_le (hR : K.Arc A π R) (hw : w ∈ K.good) :
    |R w| ≤ totalError k ε := by
  obtain ⟨s,hs⟩ := H.bundle.surj.hasRightInverse
  have hg := K.admits_sec hs hw
  have hh := hR _ hg
  rw [projGrid_sec hs] at hh
  rw [hh,e396_torus_lift_abs]
  exact H.gap_le hg

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.arc_perm (hR : K.Arc A π R) (hw : w ∈ K.good)
    (σ : Equiv.Perm (Fin k)) : R (permGrid σ w) = R w := by
  obtain ⟨s,hs⟩ := H.bundle.surj.hasRightInverse
  have hg := K.admits_sec hs hw
  have hh := hR _ (K.admits_perm hg σ)
  rw [H.gap_perm hg,← hR _ hg,proj_symm,projGrid_sec hs] at hh
  exact hh
end
end

                
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X Y : Type} {i : Fin k} {x y z : V k → X} {u v w : V k → B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Glue.map (h : Glue i x y z) (f : X → Y) : Glue i (f ∘ x) (f ∘ y) (f ∘ z) := by
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := h S hs
  exact ⟨congrArg _ h₁,congrArg _ h₂,congrArg _ h₃⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Glue.zip (h : Glue i x y z) (h' : Glue i u v w) (f : X → B → Y) :
    Glue i (fun S => f (x S) (u S)) (fun S => f (y S) (v S)) (fun S => f (z S) (w S)) := by
  intro S hs
  obtain ⟨h₁,h₂,h₃⟩ := h S hs
  obtain ⟨h₁',h₂',h₃'⟩ := h' S hs
  exact ⟨congrArg₂ f h₁ h₁',congrArg₂ f h₂ h₂',congrArg₂ f h₃ h₃'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.liftRow (s : B → X) (x : X) (t : V k → B) : V k → X :=
  fun T => if T = ∅ then x else s (t T)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.liftGrid (s : B → X) (x : V k → X) (w : Grid k B) : Grid k X :=
  fun S => liftRow s (x S) (w S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.lift_outer (s : B → X) (x : V k → X) (w : Grid k B) :
    outer (liftGrid s x w) = x := by
  ext S
  simp [outer,liftGrid,liftRow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.lift_proj {π : X → B} {s : B → X} (hs : RightInverse s π)
    {w : Grid k B} (hw : outer w = π ∘ x) : projGrid π (liftGrid s x w) = w := by
  ext S T
  simp only [projGrid,liftGrid,liftRow,comp_apply]
  split
  · subst T; exact (congrFun hw S).symm
  · exact hs _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.lift_coherent (s : B → X) (x : V k → X) {w : Grid k B} (hw : Coherent w) :
    Coherent (liftGrid s x w) := by
  intro i S T hS hT
  simp only [liftGrid,liftRow,(ne_empty_of_mem hT),↓reduceIte,hw _ _ _ hS hT]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.small_lift {r : ℝ} (h : |r| ≤ 1/3) :
    e396_torus_lift (r : UnitAddCircle) = r := by
  let d := e396_torus_lift (r : UnitAddCircle) - r
  have hz : (d : UnitAddCircle) = 0 := by
    rw [show d = _ from rfl,AddCircle.coe_sub,e396_torus_lift_coe,sub_self]
  have hl : |d| < 1 := by
    refine (abs_sub _ _).trans_lt ?_
    rw [e396_torus_lift_abs,real_lift_small (by linarith : |r| ≤ 1/2)]
    linarith
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  simp only [zsmul_eq_mul,mul_one] at hn
  rw [← hn] at hl
  have hn' : |n| < 1 := by exact_mod_cast hl
  have := abs_lt.mp hn'
  exact sub_eq_zero.mp (hn.symm.trans (by simp [show n = 0 by omega]))

variable [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ}
variable {R : C(Grid k B,ℝ)} {U V' W : Grid k B}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Kernel.Arc.lift (hR : K.Arc A π R) {s : B → X} (hs : RightInverse s π)
    (hw : W ∈ K.good) (he : outer W = π ∘ x) :
    (R W : UnitAddCircle) = delta (fun S => K.phase A π (liftGrid s x W S)) - K.phase A π x := by
  have hh : liftGrid s x W ∈ K.admits π :=
    ⟨lift_coherent s x (K.coherent _ hw),by rw [lift_proj hs he]; exact hw⟩
  have hg := hR _ hh
  rw [lift_proj hs he] at hg
  rw [hg,e396_torus_lift_coe,Kernel.gap,lift_outer]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.arc_glue (H : Raw K π act A ε) (hR : K.Arc A π R)
    (he : totalError k ε ≤ 1/10) (h : Glue i x y z)
    (hu : U ∈ K.good) (hv : V' ∈ K.good) (hw : W ∈ K.good)
    (hx : outer U = π ∘ x) (hy : outer V' = π ∘ y) (hz : outer W = π ∘ z)
    (h' : Glue i U V' W) :
    R W - R U - R V' =
      e396_torus_lift (K.phase A π x + K.phase A π y - K.phase A π z) := by
  have ht : |R W - R U - R V'| ≤ 1/3 := by
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith [H.arc_le hR hu,H.arc_le hR hv,H.arc_le hR hw]
  obtain ⟨s,hs⟩ := H.bundle.surj.hasRightInverse
  have hh : Glue i (liftGrid s x U) (liftGrid s y V') (liftGrid s z W) :=
    h.zip h' (liftRow s)
  rw [← small_lift ht]
  apply congrArg e396_torus_lift
  rw [AddCircle.coe_sub,AddCircle.coe_sub,hR.lift hs hw hz,hR.lift hs hu hx,hR.lift hs hv hy]
  have hd := delta_glue _ _ _ _ (hh.map (K.phase A π))
  simp only [comp_def] at hd
  rw [hd]; abel
end
end

                
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
    {cubes : Set (V k → B)} {K : Kernel cubes} {π : X → B} {act : UnitAddCircle → X → X}
    {A : C(X × (V k → B),ℂ)} {ε : ℝ} {x : V k → X}
variable {y z : V k → X} {R : C(Grid k B,ℝ)}

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.Kernel.corrected (K : Kernel cubes) (A : C(X × (V k → B),ℂ)) (π : X → B)
    (R : C(Grid k B,ℝ)) (x : V k → X) : UnitAddCircle :=
  K.phase A π x + (K.avg (π ∘ x) R : UnitAddCircle)

variable (H : Raw K π act A ε)

include H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.corrected_cont [CompactSpace B] (R : C(Grid k B,ℝ)) :
    ContinuousOn (K.corrected A π R) {x | π ∘ x ∈ cubes} :=
  H.phase_cont.add ((AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn
    ((K.cont R).comp (continuous_pi (fun i => H.bundle.cont.comp
      (continuous_apply i))).continuousOn (fun _ hx => hx)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.corrected_symm (hR : K.Arc A π R) (hx : π ∘ x ∈ cubes)
    (σ : Equiv.Perm (Fin k)) :
    K.corrected A π R (rotate σ x) = K.corrected A π R x := by
  unfold Kernel.corrected
  rw [H.phase_symm hx, K.permOn hx σ (f:=R) (g:=R)
    (fun _ hw _ => (H.arc_perm hR hw σ).symm)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.corrected_equiv (R : C(Grid k B,ℝ)) (hx : π ∘ x ∈ cubes)
    (u : V k → UnitAddCircle) :
    K.corrected A π R (fun S => act (u S) (x S)) = K.corrected A π R x + delta u := by
  unfold Kernel.corrected
  rw [H.phase_equiv hx,act_comp H.bundle,add_right_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.corrected_glue (hR : K.Arc A π R) (he : totalError k ε ≤ 1/10)
    (hx : π ∘ x ∈ cubes) (hy : π ∘ y ∈ cubes) (hz : π ∘ z ∈ cubes)
    {i : Fin k} (h : Glue i x y z) :
    K.corrected A π R z = K.corrected A π R x + K.corrected A π R y := by
  have hh := K.glue _ _ _ _ hx hy hz (h.map π) R R R
    (e396_torus_lift (K.phase A π x + K.phase A π y - K.phase A π z))
    (fun _ hu _ hv _ hw => H.arc_glue hR he h hu hv hw)
  have hc := congrArg (fun t : ℝ => (t : UnitAddCircle)) hh
  simp only [AddCircle.coe_sub,e396_torus_lift_coe] at hc
  unfold Kernel.corrected
  rw [← sub_eq_zero]
  convert sub_eq_zero.mpr hc using 1
  abel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.Raw.corrected_le (hR : K.Arc A π R) (he : totalError k ε ≤ 1/10)
    (hx : π ∘ x ∈ cubes) :
    ‖K.corrected A π R x‖ ≤ totalError k ε + ‖K.prodAvg A π x - 1‖ := by
  have hh : |K.avg (π ∘ x) R| ≤ totalError k ε :=
    K.avg_bound hx (fun _ hw _ => H.arc_le hR hw)
  unfold Kernel.corrected
  refine (norm_add_le _ _).trans ?_
  rw [real_lift_small (by linarith : |K.avg (π ∘ x) R| ≤ 1/2),add_comm]
  exact add_le_add hh (argument_le _ (H.nonzero hx))
end
end

              
section
open E396Mid E396Anchor E396Rank Finset Function Topology Filter
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.reverse_delta {k : ℕ} (u : V k → UnitAddCircle) :
    (-1:ℤ)^k • delta u =
      ∑ S ∈ (univ : Finset (Fin k)).powerset, (-1:ℤ)^(k - S.card) • u S := by
  rw [powerset_univ,delta,Finset.smul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ k := by simpa using card_le_univ S
  rw [smul_smul,← pow_add,show k + S.card = (k - S.card) + 2*S.card by omega,
    pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.norm_signed (k : ℕ) (u : UnitAddCircle) : ‖(-1:ℤ)^k • u‖ = ‖u‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_neg_one,neg_smul,norm_neg,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.small_error (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ totalError k ε ≤ 1/10 ∧ totalError k ε ≤ δ := by
  let L : ℝ := 1 + 2 * (Fintype.card (V k) : ℝ)
  have hL : 0 < L := by unfold L; positivity
  let ε := min (1/10) δ / L
  have he : totalError k ε = min (1/10) δ := mul_div_cancel₀ _ hL.ne'
  have hu : totalError k ε ≤ 1/10 := he.le.trans (min_le_left _ _)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_,hu,he.le.trans (min_le_right _ _)⟩
  have hh : ε ≤ totalError k ε := le_mul_of_one_le_left hε.le (by simp)
  linarith

                                                                    
                                                                         
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.exact_defect (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ι X : Type} [Fintype ι] [TopologicalSpace X] [CompactSpace X]
      [T2Space X] {G : E396Nil ι} {π : X → G.Space} {act : UnitAddCircle → X → X},
      E396CircleBundle π act → ∀ (K : Kernel (G.cubes (j+1)))
      (A : C(X × (V (j+1) → G.Space),ℂ)),
      (∀ y t, ‖A (y,t)‖ ≤ 1) →
      (∀ y t, t ∈ G.cubes (j+1) → π y = t ∅ → ∀ a,
        A (act a y,t) = e396_character a * A (y,t)) →
      (∀ y t, t ∈ G.cubes (j+1) → π y = t ∅ → ∀ σ, A (y,rotate σ t) = A (y,t)) →
      (∀ x, π ∘ x ∈ G.cubes (j+1) → 1 - ‖K.prodAvg A π x‖^2 ≤ η) →
      ∃ D, G.CubeBundle j π act D ∧ ∀ x, π ∘ x ∈ G.cubes (j+1) →
        ‖D x‖ ≤ δ + ‖K.prodAvg A π x - 1‖ := by
  obtain ⟨ε,hε,hsmall,he,hd⟩ := small_error (j+1) hδ
  refine ⟨ε^2 / 2,by positivity,?_⟩
  intro ι X _ _ _ _ G π act Hb K A hb ha hs hn
  have := G.instCompact
  have := G.instT2
  have H : Raw K π act A ε := ⟨Hb,hb,ha,hs,hn,hε,hsmall⟩
  obtain ⟨R,hR⟩ := H.arc_exists he
  refine ⟨fun x => (-1:ℤ)^(j+1) • K.corrected A π R x,
    ⟨Hb,(H.corrected_cont R).zsmul _,?_,?_,?_⟩,?_⟩
  · intro x hx σ
    exact congrArg _ (H.corrected_symm hR hx σ)
  · intro i x y z hx hy hz h
    rw [H.corrected_glue hR he hx hy hz (i:=i) h,smul_add]
  · intro x hx u
    rw [H.corrected_equiv R hx,smul_add,reverse_delta]
  · intro x hx
    rw [norm_signed]
    exact (H.corrected_le hR he hx).trans (add_le_add hd le_rfl)
end
end

                
section
open Finset
noncomputable section

variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_bits (T : Finset α) (a : α) : ℝ := if a ∈ T then 1 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bits_prod (T S : Finset α) :
    ∏ a ∈ S, e396_bits T a = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    exact prod_eq_one fun _ ha => ite_eq_left (h ha)
  · obtain ⟨a,ha,ha'⟩ := not_subset.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero ha (ite_eq_right ha')

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bits_cube {k : ℕ} (e : Fin k ↪ α) :
    E396WCube (fun _ => 1) (fun S => e396_bits (S.map e)) := by
  apply E396WCube.of_coord
  intro a
  by_cases h : ∃ i, e i = a
  · obtain ⟨i,rfl⟩ := h
    have he : (fun S : Finset (Fin k) => fun _ : Unit => e396_bits (S.map e) (e i)) =
        e396_wterm {i} (fun _ => 1) := by
      funext S b
      by_cases h : i ∈ S <;> simp [e396_bits,e396_wterm,h]
    rw [he]
    exact E396WCube.term (by intro j hj; simp at hj)
  · have he (S : Finset (Fin k)) : e396_bits (S.map e) a = 0 :=
      ite_eq_right (by
        intro ha
        obtain ⟨i,_,hi⟩ := mem_map.mp ha
        exact h ⟨i,hi⟩)
    simp only [he]
    exact E396WCube.const _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.bits_delta {r : ℕ} {f : (α → ℝ) → ℝ}
    (hf : E396APoly (fun _ => 1) r f) (S : Finset α) (hs : r < S.card) :
    e389Coef (fun T => f (e396_bits T)) S = 0 := by
  rw [← e396_face_emb_univ S,e396_coef_map_delta]
  exact (hf.evalCube (e396_bits_cube (e396_face_emb S))).delta_zero () hs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_bits_monomial (S : Finset α) :
    E396APoly (fun _ : α => 1) S.card (fun x => ∏ a ∈ S, x a) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .one
  | @insert a S ha ih =>
    simp only [card_insert_of_notMem ha,prod_insert ha]
    rw [Nat.add_comm]
    exact (E396WPoly.var (w:=fun _ => 1) a).mul ih

variable (G : E396Nil ι) (Ω : E396Shape α)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.evalBits (u : G.Coord Ω → ℝ) (x : α → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ Ω.top, G.faceCoeff Ω u S i * ∏ a ∈ S, x a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalBits_poly (u : G.Coord Ω → ℝ) :
    E396WMap false (fun _ : α => 1) G.w (G.evalBits Ω u) := by
  intro i
  apply E396WPoly.sum Ω.top (fun S x => G.faceCoeff Ω u S i * ∏ a ∈ S, x a)
  intro S hs
  by_cases h : S.card ≤ G.w i
  · exact .mono ((E396WPoly.num (d:=0) _).mul (e396_bits_monomial S)) (by omega)
  simp only [faceCoeff,h,and_false,dite_false,MulZeroClass.zero_mul]
  exact .zero

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalBits_eq (u : G.Coord Ω → ℝ) {T : Finset α} (hT : T ∈ Ω.top) :
    G.evalBits Ω u (e396_bits T) = G.evalFace Ω u T := by
  have he : T.powerset = Ω.top.filter (fun S => S ⊆ T) := by
    ext S
    rw [mem_powerset,mem_filter]
    exact ⟨fun h => ⟨Ω.down h hT,h⟩,fun h => h.2⟩
  ext i
  simp [evalBits,evalFace,e396_bits_prod,he,sum_filter]

end
end

                 
section
open Finset
noncomputable section

variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

                                                                        
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Shape.Arrow (Ω : E396Shape α) (Δ : E396Shape β) where
  vert : Finset α → Finset β
  top : ∀ ⦃T⦄, T ∈ Ω.top → vert T ∈ Δ.top
  base : ∀ ⦃T⦄, T ∈ Ω.base → vert T ∈ Δ.base
  linear : ∃ f : (α → ℝ) → β → ℝ, E396WMap false (fun _ => 1) (fun _ => 1) f ∧
    ∀ T ∈ Ω.top, f (e396_bits T) = e396_bits (vert T)

variable {Ω : E396Shape α} {Δ : E396Shape β} {Λ : E396Shape γ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.Arrow.refl (Ω : E396Shape α) : Ω.Arrow Ω where
  vert T := T
  top _ h := h
  base _ h := h
  linear := ⟨_,.id,fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.Arrow.comp (φ : Δ.Arrow Λ) (ψ : Ω.Arrow Δ) : Ω.Arrow Λ where
  vert := φ.vert ∘ ψ.vert
  top _ h := φ.top (ψ.top h)
  base _ h := φ.base (ψ.base h)
  linear := by
    obtain ⟨f,hf,he⟩ := φ.linear
    obtain ⟨g,hg,he'⟩ := ψ.linear
    exact ⟨_,hf.comp hg,fun T ht => by rw [he' _ ht,he _ (ψ.top ht)]; rfl⟩

variable (G : E396Nil ι) (φ : Ω.Arrow Δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pullRaw (u : G.Coord Δ → ℝ) :=
  G.recover Ω (fun T => G.evalFace Δ u (φ.vert T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pullRaw_poly {rat : Bool} :
    E396WMap rat (G.config Δ).w (G.config Ω).w (G.pullRaw φ) :=
  G.recover_poly Ω _ (fun T _ => G.evalFace_poly Δ (φ.vert T))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_pullRaw (u : G.Coord Δ → ℝ) {T : Finset α} (hT : T ∈ Ω.top) :
    G.evalFace Ω (G.pullRaw φ u) T = G.evalFace Δ u (φ.vert T) := by
  refine G.evalFace_recover Ω _ (fun _ h => G.evalFace_base Δ u (φ.base h)) ?_ T hT
  intro S hs i hi
  obtain ⟨f,hf,he⟩ := φ.linear
  have hh := ((G.evalBits_poly Δ u i).comp hf).bits_delta S hi
  refine Eq.trans ?_ hh
  unfold e389Coef
  apply sum_congr rfl
  intro U hu
  have hU := Ω.down (mem_powerset.mp hu) hs
  dsimp only
  rw [he U hU,G.evalBits_eq Δ u (φ.top hU)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.pullHom : (G.config Δ).Hom (G.config Ω) where
  raw := G.pullRaw φ
  cont := continuous_pi fun p => (G.pullRaw_poly φ (rat:=true) p).continuous
  int := fun h => G.recover_int Ω (fun T _ => G.evalFace_int Δ h (φ.vert T))
  mul := by
    intro x y
    apply G.evalFace_ext Ω
    intro T ht
    rw [G.evalFace_pullRaw φ _ ht,G.evalFace_mul Δ _ _ _ (φ.top ht),G.evalFace_mul Ω _ _ _ ht,
      G.evalFace_pullRaw φ _ ht,G.evalFace_pullRaw φ _ ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.evalFace_pullHom (u : G.Coord Δ → ℝ) {T : Finset α} (hT : T ∈ Ω.top) :
    G.evalFace Ω ((G.pullHom φ).raw u) T = G.evalFace Δ u (φ.vert T) :=
  G.evalFace_pullRaw φ u hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.configMap_pullHom (q : (G.config Δ).Space) (T : Ω.top) :
    G.configMap Ω ((G.pullHom φ).map q) T =
      G.configMap Δ q ⟨φ.vert T.val, φ.top T.property⟩ := by
  obtain ⟨x,rfl⟩ := (G.config Δ).proj_surjective q
  rw [E396Nil.Hom.map_proj,G.configMap_proj,G.configMap_proj,G.evalFace_pullHom φ x T.property]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pullHom_onto (ψ : Δ.Arrow Ω) (h : ∀ T ∈ Ω.top, ψ.vert (φ.vert T) = T) :
    Function.Surjective (G.pullHom φ).raw := by
  intro u
  refine ⟨(G.pullHom ψ).raw u, G.evalFace_ext Ω fun T ht => ?_⟩
  rw [G.evalFace_pullHom φ _ ht,G.evalFace_pullHom ψ _ (φ.top ht),h T ht]

end
end

                
section
open Finset
noncomputable section

variable {A B A' B' ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']

                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridVert (x : A → Option B) : Finset (A × B) :=
  univ.filter (fun p => x p.1 = some p.2)

omit [DecidableEq A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridVert_mem (x : A → Option B) (a : A) (b : B) :
    (a,b) ∈ e396_gridVert x ↔ x a = some b := by simp [e396_gridVert]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev e396_gridOk (s : Finset B) (x : Option B) : Prop := ∀ b, x = some b → b ∈ s

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridCode (T : Finset (A × B)) (a : A) : Option B := by
  classical
  exact if h : ∃ b, (a,b) ∈ T then some h.choose else none

                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.grid (S : A → Finset B) : E396Shape (A × B) :=
  E396Shape.free (univ.filter (fun T => ∀ a b, (a,b) ∈ T →
    b ∈ S a ∧ ∀ c, (a,c) ∈ T → c = b)) (by
      intro U T h hT
      exact mem_filter.mpr ⟨mem_univ _,fun a b ha =>
        ⟨((mem_filter.mp hT).2 a b (h ha)).1,fun c hc => ((mem_filter.mp hT).2 a b (h ha)).2 c (h hc)⟩⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_iff (S : A → Finset B) (T : Finset (A × B)) :
    T ∈ (E396Shape.grid S).top ↔ ∀ a b, (a,b) ∈ T →
      b ∈ S a ∧ ∀ c, (a,c) ∈ T → c = b := by
  simp only [E396Shape.grid,E396Shape.free,mem_filter,mem_univ,true_and]

variable {S S₀ : A → Finset B} {U U₀ : A' → Finset B'}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_mono (h : ∀ a, S₀ a ⊆ S a) :
    (E396Shape.grid S₀).top ⊆ (E396Shape.grid S).top := by
  intro T ht
  rw [e396_grid_iff] at ht ⊢
  exact fun a b ha => ⟨h a (ht a b ha).1,(ht a b ha).2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridVert_iff (x : A → Option B) :
    e396_gridVert x ∈ (E396Shape.grid S).top ↔ ∀ a, e396_gridOk (S a) (x a) := by
  rw [e396_grid_iff]
  simp only [e396_gridVert_mem]
  refine ⟨fun h a b hb => (h a b hb).1,fun h a b hb => ?_⟩
  exact ⟨h a b hb,fun c hc => Option.some.inj (hc.symm.trans hb)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridCode_iff {T : Finset (A × B)} (hT : T ∈ (E396Shape.grid S).top)
    (a : A) (b : B) : e396_gridCode T a = some b ↔ (a,b) ∈ T := by
  rw [e396_grid_iff] at hT
  unfold e396_gridCode
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun h' => h' ▸ h.choose_spec,fun hb => (hT a b hb).2 h.choose h.choose_spec⟩
  · rename_i h
    exact ⟨(fun h' => by cases h'),fun hb => (h ⟨b,hb⟩).elim⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridCode_ok {T : Finset (A × B)} (hT : T ∈ (E396Shape.grid S).top) (a : A) :
    e396_gridOk (S a) (e396_gridCode T a) :=
  fun b hb => ((e396_grid_iff S T).mp hT a b ((e396_gridCode_iff hT a b).mp hb)).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridVert_code {T : Finset (A × B)} (hT : T ∈ (E396Shape.grid S).top) :
    e396_gridVert (e396_gridCode T) = T := by
  ext ⟨a,b⟩
  rw [e396_gridVert_mem,e396_gridCode_iff hT]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridCode_vert (x : A → Option B) :
    e396_gridCode (e396_gridVert x) = x := by
  funext a
  have ht : e396_gridVert x ∈ (E396Shape.grid (fun _ => univ)).top :=
    (e396_gridVert_iff _).mpr (fun _ _ _ => mem_univ _)
  cases h : x a with
  | none =>
    cases h' : e396_gridCode (e396_gridVert x) a with
    | none => rfl
    | some b =>
      have := (e396_gridVert_mem _ a b).mp ((e396_gridCode_iff ht a b).mp h')
      rw [h] at this
      cases this
  | some b => exact (e396_gridCode_iff ht a b).mpr ((e396_gridVert_mem _ _ _).mpr h)

end
end

               
section
open Finset E396Mid E396Shape
noncomputable section

variable {ι : Type} {k m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.embed (a : Fin k → Fin m) : Fin k ↪ Fin k × Fin m :=
  ⟨fun i => (i, a i),fun _ _ h => congrArg Prod.fst h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.embed_app (a : Fin k → Fin m) (i : Fin k) : embed a i = (i,a i) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.embed_mem (a : Fin k → Fin m) (T : V k) (i : Fin k) (j : Fin m) :
    (i,j) ∈ T.map (embed a) ↔ i ∈ T ∧ a i = j := by
  rw [mem_map]
  simp [embed_app,Prod.mk.injEq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.fst_embed (a : Fin k → Fin m) (T : V k) :
    (T.map (embed a)).image Prod.fst = T := by
  ext i
  simp [embed_app]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mid.endCode (a : Fin k → Fin m) (T : V k) (i : Fin k) : Option (Fin m) :=
  if i ∈ T then some (a i) else none

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.vert_endCode (a : Fin k → Fin m) (T : V k) :
    e396_gridVert (endCode a T) = T.map (embed a) := by
  ext ⟨i,j⟩
  rw [e396_gridVert_mem,embed_mem]
  by_cases h : i ∈ T <;> simp [endCode,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mid.ok_endCode {U : Fin k → Finset (Fin m)} {a : Fin k → Fin m}
    (h : ∀ i, a i ∈ U i) (T : V k) (i : Fin k) : e396_gridOk (U i) (endCode a T i) := by
  intro b hb
  by_cases hi : i ∈ T
  · rw [endCode,ite_eq_left hi,Option.some.injEq] at hb
    exact hb ▸ h i
  · simp [endCode,hi] at hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WCube.coef_zero {w : ι → ℕ} {c : V k → ι → ℝ}
    (hc : E396WCube w c) (i : ι) (T : V k) (ht : w i < T.card) :
    e389Coef (fun U => c U i) T = 0 := by
  obtain ⟨h,hh,he⟩ := hc
  simp only [he,Finset.sum_apply]
  exact (e396_coef_sum (fun S => h S i) T).trans (hh T i ht)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mid_recover {U : Fin k → Finset (Fin m)} {a : Fin k → Fin m}
    (ha : ∀ i, a i ∈ U i) (z : Finset (Fin k × Fin m) → ι → ℝ)
    {c : V k → ι → ℝ} (hc : E396WCube G.w c)
    (he : ∀ T, z (T.map (embed a)) = c T) (T : V k) :
    G.evalFace (grid U) (G.recover (grid U) z) (T.map (embed a)) = c T := by
  ext i
  rw [evalFace,e396_sum_powerset_map]
  refine Eq.trans ?_ (e396_sum_coef (fun S => c S i) T)
  apply sum_congr rfl
  intro S _
  have hs : S.map (embed a) ∈ (grid U).top :=
    (vert_endCode a S) ▸ (e396_gridVert_iff (endCode a S)).mpr (ok_endCode ha S)
  have hn : S.map (embed a) ∉ (grid U).base := notMem_empty _
  rw [faceCoeff]
  split
  · simp only [recover,e389Coef,e396_sum_powerset_map,card_map,he]
  · rename_i h
    exact (hc.coef_zero i S (lt_of_not_ge (fun hh => h ⟨hs,hn,by simpa using hh⟩))).symm
end
end

                   
section
open Finset E396Shape
noncomputable section

variable {A B A' B' ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridRead (a : A) (f : Option B → ℝ) (x : A × B → ℝ) :=
  f none + ∑ b, (f (some b) - f none) * x (a,b)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridRead_poly (a : A) (f : Option B → ℝ) :
    E396APoly (fun _ => 1) 1 (e396_gridRead a f) := by
  refine .add (.num _) (E396WPoly.sum _ (fun b x => (f (some b) - f none) * x (a,b)) ?_)
  intro b _
  exact .mul (.num (d:=0) _) (.var (w:=fun _ => 1) (a,b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridRead_vert (a : A) (f : Option B → ℝ) (x : A → Option B) :
    e396_gridRead a f (e396_bits (e396_gridVert x)) = f (x a) := by
  cases h : x a with
  | none => simp [e396_gridRead,e396_bits,e396_gridVert_mem,h]
  | some b =>
    simp [e396_gridRead,e396_bits,e396_gridVert_mem,h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev e396_gridFits (S : A → Finset B) (U : A' → Finset B') (σ : A ≃ A')
    (F : A → Option B → Option B') : Prop :=
  ∀ a b, e396_gridOk (S a) b → e396_gridOk (U (σ a)) (F a b)

variable (S : A → Finset B) (U : A' → Finset B') (σ : A ≃ A') (F : A → Option B → Option B')
    (hf : e396_gridFits S U σ F)

include hf in
omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B]
    [DecidableEq A'] [DecidableEq B'] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_image (x : A → Option B) (hx : ∀ a, e396_gridOk (S a) (x a)) :
    ∀ a, e396_gridOk (U a) (F (σ.symm a) (x (σ.symm a))) := by
  intro a
  simpa only [Equiv.apply_symm_apply] using hf (σ.symm a) _ (hx _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Shape.gridArrow (hf : e396_gridFits S U σ F) : (grid S).Arrow (grid U) where
  vert T := e396_gridVert (fun a => F (σ.symm a) (e396_gridCode T (σ.symm a)))
  top _ h := (e396_gridVert_iff _).mpr (e396_grid_image S U σ F hf _ (e396_gridCode_ok h))
  base _ h := (notMem_empty _ h).elim
  linear := by
    refine ⟨fun z p => e396_gridRead (σ.symm p.1)
      (fun x => if F (σ.symm p.1) x = some p.2 then 1 else 0) z,
      fun p => e396_gridRead_poly _ _,?_⟩
    intro T ht
    ext ⟨a,b⟩
    have he := e396_gridRead_vert (σ.symm a)
      (fun x => if F (σ.symm a) x = some b then 1 else 0) (e396_gridCode T)
    rw [e396_gridVert_code ht] at he
    simpa only [e396_bits,e396_gridVert_mem] using he

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gridMap (G : E396Nil ι) (S : A → Finset B) (U : A' → Finset B') (σ : A ≃ A')
    (F : A → Option B → Option B') (hf : e396_gridFits S U σ F) :
    (G.config (grid U)).Hom (G.config (grid S)) :=
  G.pullHom (gridArrow S U σ F hf)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gridMap_raw (q : G.Coord (grid U) → ℝ)
    (x : A → Option B) (hx : ∀ a, e396_gridOk (S a) (x a)) :
    G.evalFace (grid S) ((G.gridMap S U σ F hf).raw q) (e396_gridVert x) =
      G.evalFace (grid U) q (e396_gridVert (fun a => F (σ.symm a) (x (σ.symm a)))) := by
  rw [gridMap,G.evalFace_pullHom _ _ ((e396_gridVert_iff x).mpr hx)]
  simp only [gridArrow,e396_gridCode_vert]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gridMap_value (q : (G.config (grid U)).Space)
    (x : A → Option B) (hx : ∀ a, e396_gridOk (S a) (x a)) :
    G.configMap (grid S) ((G.gridMap S U σ F hf).map q)
      ⟨e396_gridVert x,(e396_gridVert_iff x).mpr hx⟩ =
      G.configMap (grid U) q ⟨e396_gridVert (fun a => F (σ.symm a) (x (σ.symm a))),
        (e396_gridVert_iff _).mpr (e396_grid_image S U σ F hf x hx)⟩ := by
  obtain ⟨y,rfl⟩ := (G.config (grid U)).proj_surjective q
  exact congrArg G.proj (G.gridMap_raw S U σ F hf y x hx)

end
end

                    
section
open Finset E396Shape
noncomputable section

variable {A B A' B' ι : Type} {S S₀ : A → Finset B} {U U₀ : A' → Finset B'}
    {σ : A ≃ A'} {F : A → Option B → Option B'}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridOk.mono {s t : Finset B} {x : Option B}
    (hx : e396_gridOk s x) (h : s ⊆ t) : e396_gridOk t x :=
  fun _ hb => h (hx _ hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev e396_gridExact (S S₀ : A → Finset B) (U₀ : A' → Finset B') (σ : A ≃ A')
    (F : A → Option B → Option B') : Prop :=
  ∀ a b, e396_gridOk (S a) b →
    (e396_gridOk (U₀ (σ a)) (F a b) ↔ e396_gridOk (S₀ a) b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_base (h : ∀ a, S₀ a ⊆ S a) (he : e396_gridExact S S₀ U₀ σ F) :
    e396_gridFits S₀ U₀ σ F :=
  fun a b hb => (he a b (hb.mono (h a))).mpr hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridFill (S : A → Finset B) (F : A → Option B → Option B')
    (a : A) (v : Option B') : Option B := by
  classical
  exact if h : ∃ t, e396_gridOk (S a) t ∧ F a t = v then h.choose else none

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridFill_ok (S : A → Finset B) (F : A → Option B → Option B')
    (a : A) (v : Option B') : e396_gridOk (S a) (e396_gridFill S F a v) := by
  unfold e396_gridFill
  split
  · rename_i h; exact h.choose_spec.1
  · simp [e396_gridOk]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridFill_base (he : e396_gridExact S S₀ U₀ σ F)
    (a : A) (v : Option B') (hv : e396_gridOk (U₀ (σ a)) v) :
    e396_gridOk (S₀ a) (e396_gridFill S F a v) := by
  unfold e396_gridFill
  split
  · rename_i h
    exact (he a _ h.choose_spec.1).mp (by rwa [h.choose_spec.2])
  · simp [e396_gridOk]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridFill_left (hi : ∀ a, Function.Injective (F a))
    (a : A) (b : Option B) (hb : e396_gridOk (S a) b) :
    e396_gridFill S F a (F a b) = b := by
  unfold e396_gridFill
  split
  · rename_i h; exact hi a h.choose_spec.2
  · rename_i h; exact (h ⟨b,hb,rfl⟩).elim

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
  (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gridAvg (S S₀ : A → Finset B) (h : ∀ a, S₀ a ⊆ S a) :=
  G.configExact (grid S) (grid S₀) (e396_grid_mono h) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gridAvg_val (h : ∀ a, S₀ a ⊆ S a) (u : G.Coord (grid S) → ℝ)
    {T : Finset (A × B)} (hT : T ∈ (grid S₀).top) :
    G.evalFace (grid S₀) ((G.gridAvg S S₀ h).res.raw u) T = G.evalFace (grid S) u T :=
  G.evalFace_restrict (grid S) (grid S₀) (e396_grid_mono h) (subset_refl _) u T hT

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gridAvg_zero (h : ∀ a, S₀ a ⊆ S a) (u : G.Coord (grid S) → ℝ) :
    (G.gridAvg S S₀ h).res.raw u = 0 ↔
      ∀ x : A → Option B, (∀ a, e396_gridOk (S₀ a) (x a)) →
       G.evalFace (grid S) u (e396_gridVert x) = 0 := by
  change G.restrict _ _ u = 0 ↔ _
  rw [G.restrict_zero_iff _ _ (e396_grid_mono h) (subset_refl _)]
  refine ⟨fun hh x hx => hh _ ((e396_gridVert_iff x).mpr hx),?_⟩
  intro hh T ht
  simpa only [e396_gridVert_code ht] using hh _ (e396_gridCode_ok ht)


variable (h : ∀ a, S₀ a ⊆ S a) (h' : ∀ a, U₀ a ⊆ U a) (σ : A ≃ A')
    (F : A → Option B → Option B') (hf : e396_gridFits S U σ F)
    (he : e396_gridExact S S₀ U₀ σ F) (hi : ∀ a, Function.Injective (F a))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grid_res_commute (u : G.Coord (grid U) → ℝ) :
    (G.gridAvg S S₀ h).res.raw ((G.gridMap S U σ F hf).raw u) =
      (G.gridMap S₀ U₀ σ F (e396_grid_base h he)).raw ((G.gridAvg U U₀ h').res.raw u) := by
  apply G.evalFace_ext (grid S₀)
  intro T ht
  rw [G.gridAvg_val h _ ht,gridMap,gridMap,G.evalFace_pullHom _ _ (e396_grid_mono h ht),
    G.evalFace_pullHom _ _ ht,G.gridAvg_val h' _ ((gridArrow _ _ _ _ (e396_grid_base h he)).top ht)]
  rfl

include he hi in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grid_kernel_onto (b : G.Coord (grid S) → ℝ)
    (hb : (G.gridAvg S S₀ h).res.raw b = 0) :
    ∃ a, (G.gridAvg U U₀ h').res.raw a = 0 ∧ (G.gridMap S U σ F hf).raw a = b := by
  rw [G.gridAvg_zero h] at hb
  let R := fun a' => e396_gridFill S F (σ.symm a')
  have hr : e396_gridFits U S σ.symm R :=
    fun a v _ => e396_gridFill_ok _ _ _ _
  refine ⟨(G.gridMap U S σ.symm R hr).raw b,?_,?_⟩
  · rw [G.gridAvg_zero h']
    intro x hx
    rw [G.gridMap_raw _ _ _ _ _ b x (fun a => (hx a).mono (h' a))]
    apply hb
    intro a
    simp only [R,Equiv.symm_symm,Equiv.symm_apply_apply]
    exact e396_gridFill_base he a _ (hx _)
  · apply G.evalFace_ext (grid S)
    intro T ht
    let x := e396_gridCode T
    have hx : ∀ a, e396_gridOk (S a) (x a) := e396_gridCode_ok ht
    have hT : T = e396_gridVert x := (e396_gridVert_code ht).symm
    rw [hT,G.gridMap_raw _ _ _ _ _ _ x hx,G.gridMap_raw _ _ _ _ _ b _
      (e396_grid_image S U σ F hf x hx)]
    simp only [R,Equiv.symm_symm,Equiv.symm_apply_apply,e396_gridFill_left hi _ _ (hx _)]

include hi in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.grid_push {𝕜 : Type} [RCLike 𝕜] [Finite ι] (f : C((G.config (grid S)).Space,𝕜)) :
    (G.gridAvg U U₀ h').avg (f.comp (G.gridMap S U σ F hf).map) =
      ((G.gridAvg S S₀ h).avg f).comp (G.gridMap S₀ U₀ σ F (e396_grid_base h he)).map :=
  (G.gridAvg U U₀ h').avg_push_hom (G.gridAvg S S₀ h) _ _
    (G.grid_res_commute h h' σ F hf he) (G.grid_kernel_onto h h' σ F hf he hi) f

end
end
