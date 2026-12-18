import Conjectures.Erdos.P389.Part042


                
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f k g l : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.congr_distance (hf : E396Bound U N f) (hg : E396Bound U N g)
    (hk : E396Bound U N k) (h : E396Distance U N f g = 0) :
    E396Inner U N f k = E396Inner U N g k := by
  have he := E396Inner.cauchy (hf.sub hg) hk
  rw [E396Inner.sub_left hf hg hk,show E396Inner U N (f-g) (f-g) = 0 from h,zero_mul] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {a : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.orth (hA : G.Approx U N a k) (hk : E396Bound U N k)
    (hf : E396Bound U N f) (he : ∀ p, G.Sees U N a p → E396Inner U N f p = 0) :
    E396Inner U N f k = 0 := by
  by_contra hn
  let B := E396Inner U N f f
  have hb : 0 ≤ B := E396Inner.nonneg hf
  let e := (E396Inner U N f k)^2 / (B+1)
  have he' : 0 < e := div_pos (sq_pos_of_ne_zero hn) (by positivity)
  obtain ⟨p,hp,hδ⟩ := hA _ he'
  have hc := E396Inner.cauchy hf (hk.sub hp.bound)
  rw [E396Inner.sub_right hf hk hp.bound,he p hp,sub_zero] at hc
  have ht := mul_lt_mul_of_pos_left (lt_add_one B) he'
  have hq : e * (B+1) = (E396Inner U N f k)^2 := div_mul_cancel₀ _ (by positivity)
  rw [hq,mul_comm e B] at ht
  exact (not_lt_of_ge (hc.trans (mul_le_mul_of_nonneg_left hδ.le hb))) ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.inner_eq (hA : G.Approx U N a k) (hk : E396Bound U N k)
    (hf : E396Bound U N f) (hg : E396Bound U N g)
    (he : ∀ p, G.Sees U N a p → E396Inner U N f p = E396Inner U N g p) :
    E396Inner U N f k = E396Inner U N g k := by
  rw [← sub_eq_zero,← E396Inner.sub_left hf hg hk]
  refine hA.orth hk (hf.sub hg) (fun p hp => ?_)
  rw [E396Inner.sub_left hf hg hp.bound,he _ hp,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.bound (h : G.Project U N a f k) : E396Bound U N k :=
  h.unit.bound U N

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.orth_approx (h : G.Project U N a f k) (hf : E396Bound U N f)
    (hl : E396Bound U N l) (hA : G.Approx U N a l) : E396Inner U N (f-k) l = 0 :=
  hA.orth hl (hf.sub h.bound) h.orth

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.inner (h : G.Project U N a f k) (hf : E396Bound U N f)
    (hl : E396Bound U N l) (hA : G.Approx U N a l) :
    E396Inner U N f l = E396Inner U N k l := by
  rw [← sub_eq_zero,← E396Inner.sub_left hf h.bound hl]
  exact h.orth_approx hf hl hA

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.energy (h : G.Project U N a f k) (hf : E396Bound U N f) :
    E396Inner U N f k = E396Inner U N k k := h.inner hf h.bound h.approx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.pythagoras (h : G.Project U N a f k) (hf : E396Bound U N f) :
    E396Distance U N f k + E396Inner U N k k = E396Inner U N f f := by
  rw [E396Distance.expand hf h.bound,h.energy hf]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.energy_le (h : G.Project U N a f k) (hf : E396Bound U N f) :
    E396Inner U N k k ≤ E396Inner U N f f := by
  rw [← h.pythagoras hf]
  exact le_add_of_nonneg_left (E396Distance.nonneg hf h.bound)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.unique (h : G.Project U N a f k) (hf : E396Bound U N f)
    (h' : G.Project U N a f l) : E396Distance U N k l = 0 := by
  have h1 := (h'.inner hf h.bound h.approx).symm.trans (h.energy hf)
  have h2 := (h.inner hf h'.bound h'.approx).symm.trans (h'.energy hf)
  rw [E396Inner.comm _ _ l k] at h1
  rw [E396Distance.expand h.bound h'.bound,← h1,← h2]
  ring
end
end

                 
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f f' k l p b : α → ℕ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : E396Nil ι} {H : E396Nil κ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ} {d : ℕ}

                                                                            
                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.orth_nonimage (ha : G.Approx U N g l) (hl : E396Bound U N l)
    (hv : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (Q : E396Nil μ) (a : α → ℝ → μ → ℝ),
      Q.Image G U N a g → Fintype.card μ < Fintype.card ι →
      ∀ p, Q.Sees U N a p → E396Inner U N l p = 0)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : H.Sees U N h k) : E396Inner U N l k = 0 := by
  refine E396Inner.zero_of_approx hl hk.bound ?_
  intro ε hε
  obtain ⟨p,hp,he⟩ := ha ε hε
  obtain ⟨μ,fi,de,Q,a,b,hcard,_,_,_,himg,hb,hpair,hself⟩ :=
    hg.reduce_sees hh sg sh hN hne hp
  have ho : E396Inner U N l b = 0 := hv Q a himg hcard b hb
  refine ⟨p-b,hp.bound.sub hb.bound,?_,(E396Distance.erase_projection hl hp.bound hb.bound ho
    hself).trans_lt he⟩
  rw [E396Inner.sub_left hp.bound hb.bound hk.bound,hpair k hk,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.orth_nonimage_tests (ha : G.Approx U N g l) (hl : E396Bound U N l)
    (hv : ∀ c : G.FactorCode, c.dim < Fintype.card ι → ∀ n : ℕ,
      E396Inner U N l (c.group.plotTest N (c.read g) n) = 0)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : H.Sees U N h k) : E396Inner U N l k = 0 :=
  ha.orth_nonimage hl ((E396Nil.orth_images_iff G g _ hl).mpr hv) hg hh sg sh hN hne hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.orth_nonimage_tests (hp : G.Project U N g f l) (hf : E396Bound U N f)
    (hv : ∀ c : G.FactorCode, c.dim < Fintype.card ι → ∀ n : ℕ,
      E396Inner U N f (c.group.plotTest N (c.read g) n) = 0)
    (hg : G.Strong U N g) (hh : H.Strong U N h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, H.Seq (h X)) (hN : Tendsto N (U : Filter α) atTop)
    (hne : ¬ G.Image H U N g h) (hk : H.Sees U N h k) : E396Inner U N l k = 0 := by
  refine hp.approx.orth_nonimage hp.bound ?_ hg hh sg sh hN hne hk
  intro μ fi de Q a hq hc p hq'
  have hu := hp.orth p (hq'.image hq)
  rw [E396Inner.sub_left hf hp.bound hq'.bound] at hu
  exact (sub_eq_zero.mp hu).symm.trans ((E396Nil.orth_images_iff G g _ hf).mpr hv Q a hq hc p hq')

omit [Fintype κ] [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.minimal (hp : G.Project U N g f l) (hf : E396Bound U N f)
    (hmin : Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (sg : ∀ X, G.Seq (g X)) (hN : Tendsto N (U : Filter α) atTop) :
    Minimal (Fintype.card ι) d U N l := by
  intro μ fi de Q a hc _ hq hs p hp'
  exact hp.orth_nonimage hf hmin hw hg hq sg hs hN (fun hi => hc.not_ge hi.card_le) hp'

omit [Fintype κ] [DecidableEq κ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Approx.minimal_of_tests (ha : G.Approx U N g l) (hl : E396Bound U N l)
    (hv : ∀ c : G.FactorCode, c.dim < Fintype.card ι → ∀ n : ℕ,
      E396Inner U N l (c.group.plotTest N (c.read g) n) = 0)
    (hg : G.Strong U N g) (sg : ∀ X, G.Seq (g X)) (hN : Tendsto N (U : Filter α) atTop) (d : ℕ) :
    Minimal (Fintype.card ι) d U N l := by
  intro μ fi de Q a hc _ hq hs p hp'
  exact ha.orth_nonimage_tests hl hv hg hq sg hs hN (fun hi => hc.not_ge hi.card_le) hp'
end
end

                
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {f : α → ℕ → ℝ} {v : β → α → ℕ → ℝ} {s : Finset β} {τ : ℝ} {u d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396UnitBound.energy_le (hf : E396UnitBound f) (U : Ultrafilter α) (N : α → ℕ) :
    E396Inner U N f f ≤ 1 := by
  have he : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, n < N X → |f X n| ≤ 1 :=
    Eventually.of_forall fun X n _ => hf X n
  exact (le_abs_self _).trans ((E396Inner.bound zero_le_one zero_le_one he he).trans_eq (one_mul _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.bessel (hf : E396Bound U N f) (hv : ∀ i ∈ s, E396Bound U N (v i))
    (he : ∀ i ∈ s, E396Inner U N f (v i) = E396Inner U N (v i) (v i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E396Inner U N (v i) (v j) = 0) :
    ∑ i ∈ s, E396Inner U N (v i) (v i) ≤ E396Inner U N f f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => rw [sum_empty]; exact E396Inner.nonneg hf
  | @insert i s hi ih =>
    have hv' (j) (hj : j ∈ s) := hv j (mem_insert_of_mem hj)
    have hvi := hv i (mem_insert_self _ _)
    have hsub (j) (hj : j ∈ s) :
        E396Inner U N (f-v i) (v j) = E396Inner U N (v j) (v j) := by
      have hne : i ≠ j := by rintro rfl; exact hi hj
      rw [E396Inner.sub_left hf hvi (hv' _ hj),hp i (mem_insert_self _ _) j
        (mem_insert_of_mem hj) hne,sub_zero,he _ (mem_insert_of_mem hj)]
    have hh := ih (hf.sub hvi) hv' hsub (fun a ha b hb => hp a (mem_insert_of_mem ha)
      b (mem_insert_of_mem hb))
    change _ ≤ E396Distance U N f (v i) at hh
    rw [E396Distance.expand hf hvi,he _ (mem_insert_self _ _)] at hh
    rw [sum_insert hi]
    linarith only [hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.bessel_count (hf : E396UnitBound f) (hv : ∀ i ∈ s, E396Bound U N (v i))
    (he : ∀ i ∈ s, E396Inner U N f (v i) = E396Inner U N (v i) (v i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E396Inner U N (v i) (v j) = 0)
    (ht : ∀ i ∈ s, τ ≤ E396Inner U N (v i) (v i)) :
    (s.card:ℝ) * τ ≤ 1 := by
  have hh := (sum_le_sum ht).trans ((E396Inner.bessel (hf.bound U N) hv he hp).trans
    (hf.energy_le U N))
  simpa only [sum_const,nsmul_eq_mul] using hh

variable {ι : β → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {G : ∀ i, E396Nil (ι i)} {g : ∀ i, α → ℝ → ι i → ℝ}

                                                                       
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.bessel_count (hf : E396UnitBound f) (hmin : Minimal u d U N f)
    (hN : Tendsto N (U : Filter α) atTop)
    (hc : ∀ i ∈ s, Fintype.card (ι i) = u) (hw : ∀ i ∈ s, ∀ j, (G i).w j < d)
    (hg : ∀ i ∈ s, (G i).Strong U N (g i)) (hs : ∀ i ∈ s, ∀ X, (G i).Seq (g i X))
    (hp : ∀ i ∈ s, (G i).Project U N (g i) f (v i))
    (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ (G i).Match (G j) U N (g i) (g j))
    (ht : ∀ i ∈ s, τ ≤ E396Inner U N (v i) (v i)) :
    (s.card:ℝ) * τ ≤ 1 := by
  refine E396Inner.bessel_count hf (fun i hi => (hp i hi).bound)
    (fun i hi => (hp i hi).energy (hf.bound _ _)) ?_ ht
  intro i hi j hj hij
  have hm : Minimal (Fintype.card (ι i)) d U N f := by rwa [hc i hi]
  have hn : ¬ (G i).Image (G j) U N (g i) (g j) :=
    fun h => hne i hi j hj hij (h.match_of_card ((hc i hi).trans (hc j hj).symm))
  exact (hp i hi).orth_project_nonimage (hf.bound _ _) hm (hw i hi) (hg i hi) (hg j hj)
    (hs i hi) (hs j hj) hN hn (hp j hj)
end
end

                    
section
noncomputable section

open Finset Function

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {T : H.Morphism G} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.bound (ht : T.Submersion) (hw : ∀ i, H.w i < d) :
    ∀ j, G.w j < d := by
  classical
  intro j
  by_contra hn
  obtain ⟨R,hp,hR⟩ := ht.2
  have he : R (Pi.single j 1) = R 0 := by
    funext i
    exact (hp i).agree _ _ fun k hk => G.single_low j 1 k (by have := hw i; omega)
  have he' : (Pi.single j 1 : ι → ℝ) = 0 := hR.injective he
  simpa using congrFun he' j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.bound (he : G.Image H U N g h) (hw : ∀ i, H.w i < d) :
    ∀ j, G.w j < d := by
  obtain ⟨_,ht,_⟩ := he
  exact ht.bound hw

variable [Fintype ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.level_le (ht : T.Submersion) (d : ℕ) :
    e396_levelRank G.w d ≤ e396_levelRank H.w d := by
  obtain ⟨R,hp,h0,hR⟩ := ht.section_zero
  obtain ⟨L,hL⟩ := T.any.linearization
  obtain ⟨M,hM⟩ := hp.any.linearization
  exact hM.level_le hp h0 (hL.leftInverse hM h0 hR).injective d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Submersion.weight_le (ht : T.Submersion) :
    (∑ i, G.w i) ≤ ∑ j, H.w j := by
  obtain ⟨R,hp,h0,hR⟩ := ht.section_zero
  obtain ⟨L,hL⟩ := T.any.linearization
  obtain ⟨M,hM⟩ := hp.any.linearization
  exact hM.weight_le hp h0 (hL.leftInverse hM h0 hR).injective

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.weight_le (he : G.Image H U N g h) :
    (∑ i, G.w i) ≤ ∑ j, H.w j := by
  obtain ⟨_,ht,_⟩ := he
  exact ht.weight_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.weight_eq (he : G.Match H U N g h) :
    (∑ i, G.w i) = ∑ j, H.w j :=
  le_antisymm he.image.weight_le he.symm.image.weight_le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.level_eq (he : G.Match H U N g h) (d : ℕ) :
    e396_levelRank G.w d = e396_levelRank H.w d := by
  obtain ⟨_,ht,_⟩ := he.image
  obtain ⟨_,hr,_⟩ := he.symm.image
  exact le_antisymm (ht.level_le d) (hr.level_le d)
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.plot_eq (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (p q : G.Plot)
    (hD : E396Distance U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (g X)) = 0)
    (L : ℕ) (v : ℝ → ι → ℝ) (n : ℕ) :
    p.eval L v n = q.eval L v n := by
  let D := p.D*q.D
  have hd : 0 < D := Nat.mul_pos p.pos q.pos
  have : NeZero D := ⟨hd.ne'⟩
  let F := p.change hd (dvd_mul_right _ _) - q.change hd (dvd_mul_left _ _)
  have he (L : ℕ) (v : ℝ → ι → ℝ) (n : ℕ) :
      F (e396_unitPoint n L,n,G.proj (v n)) = p.eval L v n - q.eval L v n := by
    simp only [F,ContinuousMap.sub_apply,Plot.change_nat,Plot.eval]
  have hz : G.productAvg D (F*F) = 0 := by
    have hl := hnf.product_law hN hg D (F*F)
    simp only [ContinuousMap.mul_apply,he] at hl
    exact hl.limUnder_eq.symm.trans hD
  by_contra hn
  have hp : 0 < G.productAvg D (F*F) := by
    apply G.productAvg_pos D _ (fun _ => mul_self_nonneg _)
      (x := (e396_unitPoint n L,n,G.proj (v n)))
    rw [ContinuousMap.mul_apply,he]
    exact mul_self_pos.mpr (sub_ne_zero.mpr hn)
  exact hp.ne' hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.plot_eq [DecidableEq ι] (hs : G.Strong U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X)) (p q : G.Plot)
    (hD : E396Distance U N (fun X => p.eval (N X) (g X)) (fun X => q.eval (N X) (g X)) = 0)
    (L : ℕ) (v : ℝ → ι → ℝ) (n : ℕ) :
    p.eval L v n = q.eval L v n :=
  hs.noFlat.plot_eq hN hg p q hD L v n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.view_close (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (hf : G.View U N g f) (hk : G.View U N g k)
    (hD : E396Distance U N f k = 0) : E396Close U N f k := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hk
  have hc : E396Close U N (f-k)
      ((fun X => p.eval (N X) (g X)) - (fun X => q.eval (N X) (g X))) := by
    simpa [sub_eq_add_neg] using hp.add (hq.smul (-1))
  have hb := (p.bound U N g).sub (q.bound U N g)
  have hD' := (E396Inner.congr hc hc hb hb).symm.trans hD
  have he : (fun X => p.eval (N X) (g X)) = fun X => q.eval (N X) (g X) := by
    funext X n
    exact hnf.plot_eq hN hg p q hD' _ _ _
  rw [he] at hp
  exact hp.trans hq.symm
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
  {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
  {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.unscale_poly (G : E396Nil ι) (d : ℕ) :
    E396WMap true G.w (G.rescale d).w (G.rescaleCover d).F.symm := by
  rw [G.rescale_weight]
  exact (G.rescaleCover d).inv_poly

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.unscale_seq (hg : ∀ X, G.Seq (g X)) (d : ℕ) (X : α) :
    (G.rescale d).Seq (G.unscale d g X) := by
  intro i
  obtain ⟨P,hP,he⟩ := (hg X).apply_poly (G.unscale_poly d i).real
  exact ⟨P,hP,fun t => (he t).symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.unscale (hnf : G.NoFlat U N g) (d : ℕ) :
    (G.rescale d).NoFlat U N (G.unscale d g) := by
  intro χ hχ hn P hP
  apply hnf _ (hχ.comp (G.unscale_poly d) (G.rescaleCover d).symm_mul) _ P hP
  intro hz
  apply hn
  ext x
  obtain ⟨a,rfl⟩ := (G.rescaleCover d).F.symm.surjective x
  exact congrFun hz a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.sees_close (hnf : G.NoFlat U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hg : ∀ X, G.Seq (g X)) (hf : G.Sees U N g f) (hk : G.Sees U N g k)
    (hD : E396Distance U N f k = 0) : E396Close U N f k := by
  obtain ⟨d,hd,hf⟩ := hf.larger
  obtain ⟨e,he,hk⟩ := hk.larger
  have hp := Nat.mul_pos hd he
  exact (hnf.unscale (d*e)).view_close hN (E396Nil.unscale_seq hg _)
    (hf _ hp (dvd_mul_right _ _)) (hk _ hp (dvd_mul_left _ _)) hD

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.of_refines (hf : G.View U N g f) (hr : G.Refines H U N g h) :
    H.Sees U N h f := by
  obtain ⟨T,l,r,hT,_,_,hl,hr,he⟩ := hr
  exact hf.track hT ⟨l,r,hl,hr,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.View.close_of_distance (hf : G.View U N g f) (hk : H.View U N h k)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X))
    (hD : E396Distance U N f k = 0) : E396Close U N f k := by
  classical
  let P := G.prod H
  let p := fun (X : α) (t : ℝ) => Sum.elim (g X t) (h X t)
  have hp : ∀ X, P.Seq (p X) := fun X => (hg X).prod (hh X)
  have hf' : P.View U N p f :=
    hf.pull (G.prodFst H) (G.continuous_prodFst H) (fun X t => G.prodFst_apply H _ _)
  have hk' : P.View U N p k :=
    hk.pull (G.prodSnd H) (G.continuous_prodSnd H) (fun X t => G.prodSnd_apply H _ _)
  have hw (i) : P.w i ≤ ∑ j, P.w j :=
    single_le_sum (f:=P.w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨μ,hμ,hδ,A,a,_,hs,ha,hr⟩ := E396Nil.prepare_strong (U:=U) (N:=N) hw hp
  exact hs.noFlat.sees_close hN ha (hf'.of_refines hr) (hk'.of_refines hr) hD

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.close_of_distance (hf : G.Sees U N g f) (hk : H.Sees U N h k)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X))
    (hD : E396Distance U N f k = 0) : E396Close U N f k := by
  obtain ⟨d,_,hf⟩ := hf
  obtain ⟨e,_,hk⟩ := hk
  exact hf.close_of_distance hk hN (E396Nil.unscale_seq hg d) (E396Nil.unscale_seq hh e) hD
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D : α → ℕ}
    {F H : α → ℕ → C(E396Unit,ℝ)}

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridUltra (U : Ultrafilter α) : Ultrafilter (α × ℕ) :=
  U.bind (fun x => (Ultrafilter.of (atTop : Filter ℕ)).map (fun j => (x,j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridUltra_eventually {P : α × ℕ → Prop} :
    (∀ᶠ XJ in (e396_gridUltra U : Filter (α × ℕ)), P XJ) ↔
      ∀ᶠ X in (U : Filter α), ∀ᶠ J in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), P (X,J) :=
  Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridLength (D : α → ℕ) (XJ : α × ℕ) := D XJ.1 * XJ.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridLength_atTop (hD : ∀ᶠ X in (U : Filter α), 0 < D X) :
    Tendsto (e396_gridLength D) (e396_gridUltra U : Filter (α × ℕ)) atTop := by
  apply tendsto_atTop.2
  intro b
  rw [e396_gridUltra_eventually]
  filter_upwards [hD] with X hx
  exact ((eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)).mono
    (fun J hJ => hJ.trans (Nat.le_mul_of_pos_left J hx))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_gridEval (D : α → ℕ) (F : α → ℕ → C(E396Unit,ℝ)) (XJ : α × ℕ) (n : ℕ) :=
  F XJ.1 n (e396_unitPoint n (e396_gridLength D XJ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridUltra_limit (D : α → ℕ) (F : α → ℕ → C(E396Unit,ℝ)) {a : ℝ}
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (ht : Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (F X i)) (U : Filter α) (𝓝 a)) :
    Tendsto (fun XJ => 𝔼 n ∈ range (e396_gridLength D XJ), e396_gridEval D F XJ n)
      (e396_gridUltra U : Filter (α × ℕ)) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [e396_gridUltra_eventually]
  filter_upwards [hF, Metric.tendsto_nhds.mp ht _ (half_pos hε)] with X hx hX
  have h := (Metric.tendsto_nhds.mp (e396_mixed_riemann (F X) hx) _ (half_pos hε)).filter_mono
    (Ultrafilter.of_le _)
  filter_upwards [h] with J hJ
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hJ hX).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridUltra_distance
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hH : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, H X (i+D X*j) = H X i)
    (ht : Tendsto (fun X => 𝔼 i ∈ range (D X),
      e396_unitAvg ((F X i-H X i)*(F X i-H X i))) (U : Filter α) (𝓝 0)) :
    E396Distance (e396_gridUltra U) (e396_gridLength D)
      (e396_gridEval D F) (e396_gridEval D H) = 0 := by
  let W := fun X i => (F X i-H X i)*(F X i-H X i)
  have he : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, W X (i+D X*j) = W X i := by
    filter_upwards [hF,hH] with X hf hh i j
    simp only [W,hf,hh]
  exact (e396_gridUltra_limit D W he ht).limUnder_eq
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_extract {D i : ℕ} (hi : i < D) (f k : C(E396Unit,ℝ)) (ε : ℝ)
    (h : ∀ᶠ J in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), ∀ j < J,
      |f (e396_unitPoint (i+D*j) (D*J)) - k (e396_unitPoint (i+D*j) (D*J))| ≤ ε) :
    ∀ t, |f t - k t| ≤ ε := by
  let W : C(E396Unit,ℝ) := ⟨fun t => max 0 (|f t - k t| - ε),by fun_prop⟩
  have hw : e396_unitAvg W = 0 := by
    have ht := (e396_mixed_shift_riemann hi W).mono_left (Ultrafilter.of_le _)
    apply tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with J hJ
    symm
    rw [expect_eq_sum_div_card]
    have hz : ∑ j ∈ range J, W (e396_unitPoint (i+D*j) (D*J)) = 0 := by
      exact sum_eq_zero (fun j hj => max_eq_left (sub_nonpos.mpr (hJ j (mem_range.mp hj))))
    rw [hz,zero_div]
  intro t
  by_contra! h'
  exact hw.not_gt (e396_unitAvg_pos W (fun _ => le_max_left _ _)
    (t:=t) ((sub_pos.mpr h').trans_le (le_max_right _ _)))

variable {α : Type*} {U : Ultrafilter α} {D : α → ℕ}
    {F H : α → ℕ → C(E396Unit,ℝ)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_uniform (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hH : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, H X (i+D X*j) = H X i)
    (hc : E396Close (e396_gridUltra U) (e396_gridLength D)
      (e396_gridEval D F) (e396_gridEval D H)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ i t, |F X i t - H X i t| ≤ ε := by
  intro ε hε
  have he := e396_gridUltra_eventually.mp (hc ε hε)
  filter_upwards [hD,hF,hH,he] with X hd hf hh hx
  have h (i : ℕ) (hi : i < D X) : ∀ t, |F X i t - H X i t| ≤ ε := by
    apply e396_grid_extract hi
    filter_upwards [hx] with J hJ j hj
    have hn : i+D X*j < D X*J := by
      have hh' := Nat.mul_le_mul_left (D X) hj
      rw [Nat.mul_succ] at hh'
      omega
    simpa only [e396_gridEval,e396_gridLength,hf,hh] using hJ (i+D X*j) hn
  intro i t
  have ha := hf (i % D X) (i/D X)
  have hb := hh (i % D X) (i/D X)
  rw [Nat.mod_add_div] at ha hb
  rw [ha,hb]
  exact h _ (Nat.mod_lt i hd) t
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {D : α → ℕ} {h v : α → ℝ → ι → ℝ} {k w : α → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.mixed (p : G.Plot) (h v : α → ℝ → ι → ℝ) (hh : ∀ X, G.Seq (h X)) :
    α → ℕ → C(E396Unit,ℝ) :=
  fun X => G.mixedSlice p.D (h X) (v X) (hh X).continuous p.obs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_apply (p : G.Plot) (hh : ∀ X, G.Seq (h X)) (X i t) :
    p.mixed h v hh X i t = p.obs (t,(i:ZMod p.D),G.proj (G.mul (h X t) (v X i))) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_period (p : G.Plot) (hh : ∀ X, G.Seq (h X))
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (hK : ∀ᶠ X in (U : Filter α), p.D ∣ D X) :
    ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, p.mixed h v hh X (i+D X*j) = p.mixed h v hh X i := by
  filter_upwards [hper,hK] with X hp hk
  exact G.mixedSlice_period p.D (D X) (h X) (v X) (hh X).continuous p.obs hk hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.gridOrbit (G : E396Nil ι) (D : α → ℕ) (h v : α → ℝ → ι → ℝ) (XJ : α × ℕ)
    (t : ℝ) : ι → ℝ := G.mul (h XJ.1 (t / e396_gridLength D XJ)) (v XJ.1 t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.gridOrbit_seq (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (D : α → ℕ) (XJ : α × ℕ) : G.Seq (G.gridOrbit D h v XJ) := by
  unfold E396Nil.gridOrbit
  simpa only [one_mul,zero_add] using
    (hh XJ.1).mixed_sample (hv XJ.1) 0 1 0 1 (e396_gridLength D XJ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.grid_view (p : G.Plot) (hh : ∀ X, G.Seq (h X)) :
    G.View (e396_gridUltra U) (e396_gridLength D) (G.gridOrbit D h v)
      (e396_gridEval D (p.mixed h v hh)) := by
  refine ⟨p,fun ε hε => Eventually.of_forall (fun XJ n hn => ?_)⟩
  simp only [e396_gridEval,p.mixed_apply,E396Nil.Plot.eval,E396Nil.gridOrbit,
    e396_unitPoint_val hn,sub_self,abs_zero]
  exact hε.le

variable [Fintype ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_close (p : G.Plot) (q : H.Plot)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X)) (hk : ∀ X, H.Seq (k X))
    (hw : ∀ X, H.Seq (w X)) (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hp : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (hq : ∀ᶠ X in (U : Filter α), H.Period (w X) (D X))
    (hpD : ∀ᶠ X in (U : Filter α), p.D ∣ D X)
    (hqD : ∀ᶠ X in (U : Filter α), q.D ∣ D X)
    (ht : Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg
      ((p.mixed h v hh X i - q.mixed k w hk X i)*(p.mixed h v hh X i - q.mixed k w hk X i)))
      (U : Filter α) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ i t,
      |p.mixed h v hh X i t - q.mixed k w hk X i t| ≤ ε := by
  have hp' := p.mixed_period hh hp hpD
  have hq' := q.mixed_period hk hq hqD
  have hd := e396_gridUltra_distance hp' hq' ht
  have hc := (p.grid_view hh).close_of_distance (q.grid_view hk) (e396_gridLength_atTop hD)
    (E396Nil.gridOrbit_seq hh hv D) (E396Nil.gridOrbit_seq hk hw D) hd
  exact e396_grid_uniform hD hp' hq' hc
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators

variable {w : E396Window} {H : ℕ → ℕ} {d u : ℕ} {F : w.A}

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.slowScale.super_pow (hs : w.slowScale H) (hH : w.superScale H)
    (a : ℕ) (ha : 0 < a) : w.superScale (fun X => H X ^ a) := by
  refine ⟨fun k => (hH.1 k).mono (fun _ hx => hx.trans (Nat.le_self_pow ha.ne' _)),?_⟩
  obtain ⟨k,_,he,hk⟩ := hs
  filter_upwards [hk,w.cofinal (e396_H_pow_le (8*a) 2),w.cofinal
    (e396_tendsto_H.eventually_gt_atTop 0),w.cofinal (eventually_gt_atTop 0)] with X hh hu hp hx
  have h₁ : k X + 1 ≤ e396_H X := (Nat.le_self_pow (Nat.succ_ne_zero (k X)) _).trans hh
  have h₂ : (e396_H X+1)*(k X+1) ≤ 2*e396_H X*e396_H X :=
    Nat.mul_le_mul (by omega) h₁
  rw [he,← pow_mul,← pow_mul]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (Nat.log 2 X)).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_of_le_log hx.ne'
  rw [← Nat.mul_assoc]
  change (e396_H X+1)*(k X+1)*(a*4) ≤ _
  exact (Nat.mul_le_mul_right _ h₂).trans ((le_of_eq (by ring)).trans hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_cube (hf : w.SuperProjection d u H F)
    (hw : w.harmonic e396_B) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : w.A, (0 ≤ G ∧ G ≤ 1) ∧ w.blockNil d (fun X => H X^3) (fun _ => 0) G ∧
      w.E ((F-G)^2) < ε := by
  have hH := hf.slow.super_pow hf.scale 3 (by decide)
  have he : F ∈ w.tests d (fun L => L = (fun X => (H X^3)^2)) := by
    simpa only [← pow_mul,show 3*2=6 by decide] using hf.local_mem 6 (by decide)
  exact (hw.nil_tests_sq e396_B_long (E396Nil.finiteInverse w (by omega)) hd hH (fun _ => 0)
    he).unit hf.unit ε hε



                                                                         
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_error_test (hf : w.SuperProjection d u H F)
    (hw : w.harmonic e396_B) (hd : 2 ≤ d) {G : w.A} (hG : 0 ≤ G ∧ G ≤ 1)
    (hn : w.blockNil d (fun X => H X^3) (fun _ => 0) G) :
    ∃ T : ℕ → ℕ, Tendsto T w.base atTop ∧ (F-G)^2 ∈ w.tests d (fun L => L=T) := by
  let : NeZero d := ⟨by omega⟩
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have ht := hn.test hw e396_B_long (hf.slow.super_pow hf.scale 3 (by decide)) (w.unit_bdd _ hG)
  have he : F ∈ w.tests d w.superScale :=
    w.tests_mono le_rfl (fun L h => by subst L; exact hf.scale) hf.mem
  have hc := (w.tests d w.superScale).pow_mem ((w.tests d w.superScale).sub_mem he ht) 2
  obtain ⟨T,hT,_,ha⟩ := hw.super_concentrate hf.scale hc
  exact ⟨T,hT.tendsto,by simpa only [pow_one] using ha 1 (by decide)⟩
end

                   
section
open Filter Finset Topology
open scoped BigOperators

variable {w : E396Window} {H : ℕ → ℕ} {d u : ℕ} {F : w.A} {G : ℕ → w.A}
    {k a : ℕ} {P : ℕ → Finset ℕ}

                                                                    
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_prefix_limit
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (hd : 2 ≤ d)
    (hu : ∀ i, 0 ≤ G i ∧ G i ≤ 1)
    (hn : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i))
    (hP : w.SuperBand H k a P) :
    Tendsto (fun X => ∑ p ∈ P X, (p:ℝ)⁻¹ * w.grid_prefix_cost F G k X p) w.base
      (𝓝 (w.E (hP.band.array hw e396_B_long) *
        ∑ i ∈ range (k+1), (2:ℝ)^i * w.E ((F-G i)^2))) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  choose T hT he using fun i => hf.nil_error_test hw hd (hu i) (hn i)
  have ht := tendsto_finsetSum (range (k+1)) (fun i _ =>
    (hP.band.grid_sampled_limit hw e396_B_long (hP.array_pos hw e396_B_long)
      hP.size hP.top (hT i) (he i)).const_mul ((2:ℝ)^i))
  rw [mul_sum]
  have hl : (∑ i ∈ range (k+1), w.E (hP.band.array hw e396_B_long) *
        ((2:ℝ)^i * w.E ((F-G i)^2))) =
      ∑ i ∈ range (k+1), (2:ℝ)^i * (w.E (hP.band.array hw e396_B_long) * w.E ((F-G i)^2)) :=
    sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hl]
  refine ht.congr (fun X => ?_)
  simp only [grid_prefix_cost,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_stage_cost
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (hd : 2 ≤ d)
    (hu : ∀ i, 0 ≤ G i ∧ G i ≤ 1)
    (hn : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i))
    (he : ∀ i, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i)
    (hP : w.SuperBand H k a P)
    (hM : ∀ᶠ X in w.base, e396_pmass P X ≤ 256 * ((k:ℝ)+1)^2) :
    ∀ᶠ X in w.base, (∑ p ∈ P X, (p:ℝ)⁻¹ * w.grid_total_cost F G k X p) ≤
      3 * Real.sqrt (w.E (hP.band.array hw e396_B_long)) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hp := hP.array_pos hw e396_B_long
  have hmass := le_of_tendsto (hP.band.mass_tendsto hw e396_B_long) hM
  have hb := hf.nil_prefix_limit hw hd hu hn hP
  obtain ⟨c,hc,ht⟩ := hP.band.super_stationary_limit hw e396_B_long hp hP.size
    hP.top hf.scale hP.four d u hf.unit hf.mem hf.orth
  have hm := (ht.add (hb.div_const ((k:ℝ)+1))).eventually
    (ge_mem_nhds (e396_grid_prefix_total (by positivity) hp hc
      (e396_grid_prefix_budget (fun i => w.E ((F-G i)^2)) he k) hmass))
  simpa only [grid_total_cost,dilationLoss,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] using hm
end

               
section
open Finset Filter Topology
open scoped BigOperators

variable {w : E396Window} {H R : ℕ → ℕ} {d u : ℕ} {F : w.A} {G : ℕ → w.A}
    {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_stable_stage
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (hd : 2 ≤ d)
    (hu : ∀ i, 0 ≤ G i ∧ G i ≤ 1)
    (hn : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i))
    (he : ∀ i, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i) (k : ℕ) :
    ∀ᶠ X in w.base, ∃ R : ℕ, ∃ Q : Finset ℕ, w.StableBandAt F H k X R Q ∧
      ∀ p ∈ Q, ∀ i ≤ k, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i := by
  have hP := hf.scale.select_band k 1 (fun _ => 0)
  have hc := hf.nil_stage_cost hw hd hu hn he hP
    (by filter_upwards [w.cofinal (e396_super_primes_mass k)] with X h; exact (h 0).2)
  have h := hP.narrow hw e396_B_long (w.grid_total_cost F G k)
    (w.grid_total_nonneg F G k) hc
  filter_upwards [h,hP.band.prime,hP.powers] with X hv hp hh
  obtain ⟨R,Q,hQ,h1,h2,_,h3,h4⟩ := hv
  have ht (p : ℕ) (hq : p ∈ Q) := E396Window.grid_total_small (h3 p hq).2.2
  exact ⟨R,Q,⟨h1,h2,fun p hq => hp p (hQ hq),fun p hq => (h3 p hq).1,
    fun p hq => (h3 p hq).2.1,fun p hq => hh p (hQ hq),fun p hq => (ht p hq).1,h4⟩,
    fun p hq => (ht p hq).2⟩

                                                                        
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Window.NilStable (w : E396Window) (d : ℕ) (F : w.A)
    (H R : ℕ → ℕ) (Q : ℕ → Finset ℕ) (G : ℕ → w.A) : Prop where
  band : w.StableBand F H R Q
  nil : ∀ i, w.blockNil d (fun X => H X^3) (fun _ => 0) (G i)
  unit : ∀ i, 0 ≤ G i ∧ G i ≤ 1
  close : ∀ i, w.E ((F-G i)^2) < ((1/2:ℝ)^i / 128) / 2^i
  sampled : ∀ i, ∀ᶠ X in w.base, ∀ p ∈ Q X, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.nil_stable
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (hd : 2 ≤ d) :
    ∃ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ) (G : ℕ → w.A), w.NilStable d F H R Q G := by
  choose G hu hn he using fun i : ℕ =>
    hf.nil_cube hw hd (((1/2:ℝ)^i / 128) / 2^i) (by positivity)
  let A (k X R : ℕ) (Q : Finset ℕ) := w.StableBandAt F H k X R Q ∧
      ∀ p ∈ Q, ∀ i ≤ k, w.grid_sample_cost F (G i) X p ≤ 16 / (2:ℝ)^i
  obtain ⟨k,hk,h⟩ := w.diagonal (fun k X => ∃ R Q, A k X R Q)
    (hf.nil_stable_stage hw hd hu hn he)
  choose! R Q hr using fun X (hh : ∃ R Q, A (k X) X R Q) => hh
  have hv := h.mono hr
  refine ⟨R,Q,G,⟨k,hk,hv.mono (fun _ h => h.1)⟩,hn,hu,he,?_⟩
  intro i
  filter_upwards [hv,hk.eventually_ge_atTop i] with X hx hi p hp
  exact hx.2 p hp i hi
end

                    
section
open Finset Filter Topology

variable {w : E396Window} {H R : ℕ → ℕ} {d : ℕ} {F : w.A} {G : ℕ → w.A}
    {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.NilStable.stage (h : w.NilStable d F H R Q G) (j : ℕ) :
    ∀ᶠ X in w.base, w.StableBandAt (G (j+4)) H j X (R X) (Q X) ∧
      w.avg X (((F-G (j+4))^2 : w.A).val X) < 1 / ((j:ℝ)+1) := by
  obtain ⟨k,hk,hb⟩ := h.band.good
  have hd := (h.close (j+4)).trans_le (e396_grid_rate j).2
  filter_upwards [hb,hk.eventually_ge_atTop (8*(j+1)),
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0),
    (w.limit _).eventually (gt_mem_nhds hd),h.sampled (j+4)] with X hs ht hx hv hp
  exact ⟨hs.grid_rep hx ht (V:=G (j+4)) hv.le
    (fun p hh => (hp p hh).trans (e396_grid_rate j).1),hv⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.NilStable.dilation (h : w.NilStable d F H R Q G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ X in w.base, ∀ p ∈ Q X, w.dilationLoss (G i) X p < ε := by
  have ht : Tendsto (fun j : ℕ => 16/((j:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,← mul_div_assoc,mul_one] using!
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (16:ℝ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (n+4)] with i hi
  have hi' : i-4+4=i := by omega
  have hh := h.stage (i-4)
  rw [hi'] at hh
  filter_upwards [hh] with X hx p hp
  exact (hx.1.cost p hp).trans_lt (hn _ (by omega))
end

               
section
open Function Filter Finset Polynomial
noncomputable section

variable {α : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.LocalTrack (T : H.Morphism G) (B D : ι → ℕ)
    (m : ℕ) (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ) :=
  ∃ l r, G.Seq l ∧ G.Seq r ∧
    (∀ i, ∀ P : ℝ[X], (∀ t, P.eval t = l t i) → ∀ j, |P.coeff j| * (m:ℝ)^j ≤ B i) ∧
    (∀ i, ∀ n : ℤ, e396_clear (D i) (r n i)) ∧
    ∀ t, x t = G.mul (G.mul (l t) (T.F (y t))) (r t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.smooth_of_coeff {l : α → ℝ → ι → ℝ} (hl : ∀ X, G.Seq (l X)) (B : ι → ℕ)
    (h : ∀ᶠ X in (U : Filter α), ∀ i, ∀ P : ℝ[X], (∀ t, P.eval t = l X t i) →
      ∀ j, |P.coeff j| * (N X : ℝ)^j ≤ B i) : G.Smooth U N l := by
  refine ⟨hl,?_⟩
  intro i R hR
  refine ⟨∑ j ∈ range (G.w i+1), (B i:ℝ)*R^j,by positivity,?_⟩
  filter_upwards [h] with x hx t ht
  obtain ⟨P,hP,he⟩ := (hl x).apply_poly (.var i)
  rw [← he,eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_pow]
  calc
    _ ≤ |P.coeff j| * (R*N x)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht j) (abs_nonneg _)
    _ = |P.coeff j| * (N x : ℝ)^j * R^j := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hx i P he j) (pow_nonneg hR j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.track_iff_local [Finite ι] (T : H.Morphism G) :
    T.Track U N g h ↔ ∃ B D : ι → ℕ, (∀ i, 0 < D i) ∧
      ∀ᶠ X in (U : Filter α), T.LocalTrack B D (N X) (g X) (h X) := by
  constructor
  · rintro ⟨l,r,hl,hr,he⟩
    choose b hb using hl.coeff
    choose B hB using fun i => exists_nat_gt (b i)
    choose D hD hd using hr.2
    refine ⟨B,D,hD,?_⟩
    filter_upwards [he,eventually_all.mpr hb,eventually_all.mpr hd] with X hx h1 h2
    exact ⟨l X,r X,hl.1 X,hr.1 X,fun i P hp j => (h1 i P hp j).trans (hB i).le,h2,hx⟩
  · rintro ⟨B,D,hD,hv⟩
    have hc (X : α) : ∃ l r, G.Seq l ∧ G.Seq r ∧
        (T.LocalTrack B D (N X) (g X) (h X) →
          (∀ i, ∀ P : ℝ[X], (∀ t, P.eval t = l t i) → ∀ j, |P.coeff j| * (N X:ℝ)^j ≤ B i) ∧
          (∀ i, ∀ n : ℤ, e396_clear (D i) (r n i)) ∧
          ∀ t, g X t = G.mul (G.mul (l t) (T.F (h X t))) (r t)) := by
      by_cases hx : T.LocalTrack B D (N X) (g X) (h X)
      · obtain ⟨l,r,hl,hr,he⟩ := hx
        exact ⟨l,r,hl,hr,fun _ => he⟩
      exact ⟨_,_,G.seq_const 0,G.seq_const 0,fun h => (hx h).elim⟩
    choose l r hl hr he using hc
    exact ⟨l,r,E396Nil.smooth_of_coeff hl B (hv.mono fun X hx => (he X hx).1),
      ⟨hr,fun i => ⟨D i,hD i,hv.mono fun X hx => (he X hx).2.1 i⟩⟩,
      hv.mono fun X hx => (he X hx).2.2⟩

end


noncomputable section

variable {α : Type} {ι κ : Type} [Finite ι] (G : E396Nil ι) (H : E396Nil κ)
    (N : α → ℕ) (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.isOpen_track {G : E396Nil ι} {H : E396Nil κ} (T : H.Morphism G)
    (N : α → ℕ) (g : α → ℝ → ι → ℝ) (h : α → ℝ → κ → ℝ) :
    IsOpen {U : Ultrafilter α | T.Track U N g h} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro U hu
  obtain ⟨B,D,hd,he⟩ := T.track_iff_local.mp hu
  let s := {X | T.LocalTrack B D (N X) (g X) (h X)}
  exact Filter.mem_of_superset ((ultrafilter_isOpen_basic s).mem_nhds he)
    (fun V hv => T.track_iff_local.mpr ⟨B,D,hd,hv⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isOpen_image :
    IsOpen {U : Ultrafilter α | G.Image H U N g h} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro U ⟨T,ht,he⟩
  exact Filter.mem_of_superset ((T.isOpen_track N g h).mem_nhds he)
    (fun V hv => ⟨T,ht,hv⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isOpen_match :
    IsOpen {U : Ultrafilter α | G.Match H U N g h} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro U ⟨T,ht,hi,he⟩
  exact Filter.mem_of_superset ((T.isOpen_track N g h).mem_nhds he)
    (fun V hv => ⟨T,ht,hi,hv⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isOpen_factor :
    IsOpen {U : Ultrafilter α | G.Factor H U N g h} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro U ⟨T,l,r,ht,hi,hl,hr,he⟩
  have hh : T.Track U N g h := ⟨l,r,hl,hr,he⟩
  refine Filter.mem_of_superset ((T.isOpen_track N g h).mem_nhds hh) ?_
  rintro V ⟨a,b,ha,hb,hv⟩
  exact ⟨T,a,b,ht,hi,ha,hb,hv⟩


end
end

                    
section
open Finset
noncomputable section

variable {ι N : Type} [Group N] {G : E396Nil ι} (R : G.RJets N) {k D H : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJets.Bounds (u : N) (D H : ℕ) : Prop :=
  0 < D ∧ 0 < H ∧ (∀ j, e396_clear D (R.jet u j)) ∧ ∀ j, |R.jet u j| ≤ H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.bounds_exist [Fintype ι] (u : N) :
    ∃ D H, R.Bounds u D H := by
  let c (j : E396JetIdx G.w) := (R.coord u j.1).coeff j.2.val
  let D := ∏ j, (c j).den
  let H := univ.sup (fun j => ⌈|R.jet u j|⌉₊) + 1
  refine ⟨D,H,prod_pos (fun j _ => (c j).den_pos),Nat.succ_pos _,fun j => ?_,fun j => ?_⟩
  · exact (e396_clear.rat (c j)).mono (dvd_prod_of_mem _ (mem_univ j))
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_sup (f:=fun a => ⌈|R.jet u a|⌉₊) (mem_univ j)).trans (Nat.le_succ _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.bounds_of_num (u : N) (hD : 0 < D) (hH : 0 < H)
    (h : ∀ i j, ∃ z : ℤ, (z:ℚ) = (D:ℚ)^k * (R.coord u i).coeff j ∧
      |z| ≤ ((D:ℤ)*H)^k) : R.Bounds u (D^k) (H^k) := by
  refine ⟨pow_pos hD _,pow_pos hH _,fun j => ?_,fun j => ?_⟩
  · obtain ⟨z,hz,_⟩ := h j.1 j.2.val
    refine ⟨z,?_⟩
    rw [jet,Nat.cast_pow]
    exact_mod_cast hz
  obtain ⟨z,hz,hb⟩ := h j.1 j.2.val
  have he : (z:ℝ) = (D:ℝ)^k * R.jet u j := by
    rw [jet]
    exact_mod_cast hz
  have h' : |(z:ℝ)| ≤ ((D:ℝ)*H)^k := by exact_mod_cast hb
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)^k),mul_pow] at h'
  rw [Nat.cast_pow]
  exact le_of_mul_le_mul_left h' (by positivity)

variable [Fintype ι] (Q : G.RJTemplate k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJTemplate.cleared {u : N} (hb : R.Bounds u D H) :
    ∃ (T : Matrix (G.RJIndex k) (G.RJIndex k) ℤ) (r : G.RJIndex k → ℤ),
      (∀ i j, i.wt ≤ j.wt → T i j = 0) ∧
      (∀ i j, |T i j| ≤ (Q.cost:ℤ)^2*(D*H)^k) ∧
      (∀ i, |r i| ≤ (Q.cost:ℤ)^2*(D*H)^k) ∧
      ∀ z, R.clip z = 1 → ∀ i,
        ((Q.cost * D^k:ℕ):ℚ)*R.val k (u*z*(R.clip u)⁻¹) i =
        r i + ((Q.cost * D^k:ℕ):ℚ)*R.val k z i + e396LiftDot T i (R.val k z) := by
  choose v hv hs using Q.bound D H (R.jet u) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  let T := Matrix.of fun i j => v (i,some j)
  let r := fun i => v (i,none)
  have ht (i j) : (T i j : ℝ) = (Q.cost:ℝ)*D^k * Q.c i j (R.jet u) := hv _
  have hr (i) : (r i : ℝ) = (Q.cost:ℝ)*D^k * Q.r i (R.jet u) := hv _
  refine ⟨T,r,?_,fun i j => hs _,fun i => hs _,?_⟩
  · intro i j h
    have e : (T i j:ℝ) = 0 := by rw [ht,Q.tri i j h]; simp
    exact_mod_cast e
  intro z hz i
  apply Rat.cast_injective (α:=ℝ)
  simp only [e396LiftDot,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_intCast,
    Rat.cast_natCast,Rat.cast_pow,Nat.cast_mul,Nat.cast_pow,ht,hr,Q.formula R u z hz,mul_add,mul_sum]
  simp only [mul_assoc]
end
end

             
section
open Finset
noncomputable section

variable {ι N κ : Type} [Group N] [Fintype κ] [Fintype ι] {G : E396Nil ι}
    (P : G.RJAlphabet κ) (R : G.RJets N) {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJAlphabet.cost (hw : ∀ i, G.w i ≤ k) : ℕ :=
  (G.template k).cost + (P.matrices k).cost + G.jetRate P.hΦ hw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.cost_bounds (hw : ∀ i, G.w i ≤ k) :
    0 < P.cost hw ∧ (G.template k).cost ≤ P.cost hw ∧
      (P.matrices k).cost ≤ P.cost hw ∧ G.jetRate P.hΦ hw ≤ P.cost hw := by
  have := (G.template k).cost_pos
  unfold cost
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJAlphabet.scaled_word (l : List κ) (r : ℚˣ) {u v : ℕ}
    (hr : (r:ℚ) = (u:ℚ)/v) (k : ℕ) :
    ∃ U : Matrix (G.RJIndex k) (G.RJIndex k) ℤ,
      (∀ i j, |U i j| ≤ ((P.matrices k).cost:ℤ)^l.length) ∧
      ∀ z, R.clip z = 1 → ∀ i,
        (((P.matrices k).den^l.length:ℕ):ℚ) *
          R.val k ((P.word R l * R.dilation r : MulAut N) z) i =
        e396LiftDot U i (fun m => ((u:ℚ)/v)^(G.rjTime m) * R.val k z m) := by
  obtain ⟨U,hu,h⟩ := (P.matrices k).word R l
  refine ⟨U,hu,fun z hz i => ?_⟩
  have hb : R.clip (R.scale (r:ℚ) z) = 1 := by
    rw [R.clip_iff,R.curve_scale,show (r:ℚ)*0 = 0 by simp]
    exact (R.clip_iff z).mp hz
  have hv : R.val k (R.scale (r:ℚ) z) =
      fun m => ((u:ℚ)/v)^(G.rjTime m) * R.val k z m := by
    funext m
    rw [R.val_scale,hr]
  rw [← hv,Nat.cast_pow]
  exact h _ hb i

variable {V A J : Type} {n M D Hgt : ℕ} {G₁ : E396Nil (Fin n)}
    {P₁ : G₁.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P₁ W k M D Hgt) (S : G₁.RJets N)
    (h : B.Ready) (ht : (G₁.template k).threshold ≤ M)
    [o : LinearOrder (G₁.RJIndex k)]
    (ho : ∀ i j : G₁.RJIndex k, o.le i j → i.wt ≤ j.wt)

include ho in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.raw (f : E396LiftAction N) (l : List κ) (r : ℚˣ)
    {u v d b : ℕ} (hv : 0 < v) (hr : (r:ℚ) = (u:ℚ)/v)
    (ha : f.act = (P₁.word S l * S.dilation r : MulAut N))
    (hf : S.Bounds f.factor d b) :
    let Q := G₁.template k
    let A₀ := P₁.matrices k
    let C₀ := Q.cost * d^k
    let D₀ := A₀.den^l.length
    ∃ L : (B.features S h ht).Linear f,
      (∀ i j, o.lt i j → (u:ℤ) ∣ (L.left + L.right) i j) ∧
      (∀ i, (L.left + L.right) i i ≡ -(C₀:ℤ)*D₀*v^k [ZMOD u]) ∧
      ∀ Y : ℤ, (u:ℤ) ≤ Y → (v:ℤ) ≤ Y →
        (Q.cost:ℤ)^2*(d*b)^k ≤ Y → (A₀.cost:ℤ)^l.length ≤ Y →
        (∀ i j, |(L.left + L.right) i j| ≤ 3*Y^(k+2)) ∧
        (∀ i, |L.rhs i| ≤ 3*Y^(k+2)) ∧
        (∀ i j t, |L.pair i j t| ≤ 3*Y^(k+2)) := by
  intro Q A₀ C₀ D₀
  obtain ⟨U,hU,hact⟩ := P₁.scaled_word S l r hr k
  rw [← ha] at hact
  obtain ⟨T,q,htri,hT,hq,hcor⟩ := Q.cleared S hf
  have hC₀ : 0 < C₀ := Nat.mul_pos Q.cost_pos (pow_pos hf.1 _)
  have hD₀ : 0 < D₀ := pow_pos A₀.pos _
  have hT' (i j) (hij : o.le i j) := htri i j (ho i j hij)
  obtain ⟨L,hu,hd,hb⟩ := (B.features S h ht).monom_linear f (u:=u) (r:=q)
    (T:=T) (P:=U) hv hC₀ hD₀ G₁.rjTime_bounds hT' hcor hact
  refine ⟨L,hu,hd,fun Y hy hv h1 h2 => hb Y hy hv ?_ ?_ (fun i j => (hT i j).trans h1)
    (fun i j => (hU i j).trans h2) (fun i => (hq i).trans h1)⟩
  · apply le_trans _ h1
    have hc : Q.cost * d^k ≤ Q.cost^2 * (d*b)^k :=
      Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hf.2.1) _)
    exact_mod_cast hc
  · exact (show (D₀:ℤ) ≤ (A₀.cost:ℤ)^l.length by
      exact_mod_cast Nat.pow_le_pow_left A₀.den_le l.length).trans h2
end
end

                
section
open Finset
noncomputable section

variable {V A J κ N : Type} [Group N] [Fintype κ] {n k M D Hgt : ℕ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)
    (h : B.Ready) (ht : (G.template k).threshold ≤ M)
    [o : LinearOrder (G.RJIndex k)]
    (ho : ∀ i j : G.RJIndex k, o.le i j → i.wt ≤ j.wt)

include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.local_cost (hC : P.cost B.hw < M) (s : ℕ) :
    ∀ a, ¬(B.label a:ℤ) ∣ -((G.template k).cost:ℤ) *
      (((G.jetRate P.hΦ B.hw)^s*D:ℕ):ℤ)^(k*k) * ((P.matrices k).den:ℤ)^s := by
  intro a
  obtain ⟨_,hQ,hA,hR⟩ := P.cost_bounds B.hw
  have hp := B.primes a
  have hlt : P.cost B.hw < B.label a := hC.trans_le (B.lower a)
  have he (m : ℕ) (hm : 0 < m) (hm' : m ≤ P.cost B.hw) : ¬B.label a ∣ m :=
    fun d => hlt.not_ge ((Nat.le_of_dvd hm d).trans hm')
  have hu := he _ (G.template k).cost_pos hQ
  have hv := he _ (P.matrices k).pos ((P.matrices k).den_le.trans hA)
  have hw := he _ (G.jetRate_pos P.hΦ B.hw) hR
  have hx : ¬B.label a ∣ (G.jetRate P.hΦ B.hw)^s*D :=
    fun hd => ((hp.dvd_mul.mp hd).elim (fun d => hw (hp.dvd_of_dvd_pow d)) (h.den a))
  have hy : ¬B.label a ∣ (G.template k).cost * ((G.jetRate P.hΦ B.hw)^s*D)^(k*k) *
      (P.matrices k).den^s := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim
      (fun h₀ => (hp.dvd_mul.mp h₀).elim hu (fun d => hx (hp.dvd_of_dvd_pow d)))
      (fun d => hv (hp.dvd_of_dvd_pow d))
  rw [neg_mul,neg_mul,dvd_neg]
  exact_mod_cast hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.local_size (s v : ℕ) (hv : v ≤ (2*M)^s) :
    let a := G.jetRate P.hΦ B.hw
    let d := ((a^s*D)*v)^k
    let b := (a^s*Hgt)^k
    ((G.template k).cost:ℤ)^2*(d*b)^k ≤ e396JetBase k M D Hgt (P.cost B.hw) s := by
  intro a d b
  obtain ⟨_,hQ,_,hA⟩ := P.cost_bounds B.hw
  apply le_trans _ (e396JetBase_ge k M D Hgt (P.cost B.hw) s).2.2.2
  unfold d b a
  push_cast
  gcongr
  exact_mod_cast hv

include ho in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.system (hC : P.cost B.hw < M)
    (f : E396LiftAction N) (l : List κ) (r : ℚˣ) {u v : ℕ}
    (hv : 0 < v) (hr : (r:ℚ) = (u:ℚ)/v)
    (ha : f.act = (P.word R l * R.dilation r : MulAut N)) :
    ∃ L : (B.features R h ht).Linear f,
      (B.transport R h).WordRatio B.label l.length f v u →
      let Y := e396JetBudget k M D Hgt (P.cost B.hw) l.length
      (∀ i j, o.lt i j → (u:ℤ) ∣ (L.left + L.right) i j) ∧
      (∀ i, ∃ (b : ℤ) (e : ℕ), (∀ a, ¬(B.label a:ℤ) ∣ b) ∧
        (L.left + L.right) i i ≡ b * (v:ℤ)^e [ZMOD u]) ∧
      (∀ i j, |(L.left + L.right) i j| ≤ Y) ∧
      (∀ i, |L.rhs i| ≤ Y) ∧
      (∀ i j t, |L.pair i j t| ≤ Y) := by
  by_cases hw : (B.transport R h).WordRatio B.label l.length f v u
  · have hc := (B.lift R h).wordRat hw
    have hu := (B.lift R h).wordRat hw.back
    let s := l.length
    let a := G.jetRate P.hΦ B.hw
    let d := ((a^s*D)*v)^k
    let b := (a^s*Hgt)^k
    have hp : 0 < a := G.jetRate_pos P.hΦ B.hw
    have hf : R.Bounds f.factor d b := R.bounds_of_num f.factor
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp _) B.hD) hv)
      (Nat.mul_pos (pow_pos hp _) B.hHgt) hc.2.2.1
    obtain ⟨L,hU,hdiag,hsize⟩ := B.raw R h ht ho f l r hv hr ha hf
    obtain ⟨_,hV,hA,_⟩ := e396JetBase_ge k M D Hgt (P.cost B.hw) s
    refine ⟨L,fun _ => ⟨hU,?_,hsize _ ?_ ?_ (B.local_size s v hc.2.1) ?_⟩⟩
    · intro i
      refine ⟨_,k*k+k,B.local_cost h hC s,?_⟩
      have he := hdiag i
      change (L.left + L.right) i i ≡ -(((G.template k).cost * d^k:ℕ):ℤ) *
        (((P.matrices k).den^s:ℕ):ℤ) * (v:ℤ)^k [ZMOD u] at he
      apply he.trans
      unfold Int.ModEq
      congr 1
      unfold d a
      push_cast
      rw [← pow_mul,mul_pow,pow_add]
      ring
    · exact (show (u:ℤ) ≤ (((2*M)^s:ℕ):ℤ) by exact_mod_cast hu.2.1).trans hV
    · exact (show (v:ℤ) ≤ (((2*M)^s:ℕ):ℤ) by exact_mod_cast hc.2.1).trans hV
    · have hL : (P.matrices k).cost^s ≤ (P.cost B.hw)^s :=
        Nat.pow_le_pow_left (P.cost_bounds B.hw).2.2.1 _
      exact (show ((P.matrices k).cost:ℤ)^l.length ≤ (((P.cost B.hw)^s:ℕ):ℤ)
        by exact_mod_cast hL).trans hA
  · obtain ⟨_,_,hb⟩ := R.bounds_exist f.factor
    obtain ⟨L,_⟩ := B.raw R h ht ho f l r hv hr ha hb
    exact ⟨L,fun hw' => (hw hw').elim⟩
end
end

                  
section
open Finset
noncomputable section

variable {V A J κ N : Type} [Group N] [Fintype κ] {n k M D Hgt : ℕ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)
    (h : B.Ready) (ht : (G.template k).threshold ≤ M)
    [o : LinearOrder (G.RJIndex k)]
    (ho : ∀ i j : G.RJIndex k, o.le i j → i.wt ≤ j.wt)
    (hC : P.cost B.hw < M)

include ho hC in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.edge_system (x : V) (a : E396LiftLabel A J) :
    ∃ L : (B.features R h ht).Linear ((B.transport R h).edge x a),
      ∀ i j t, W.ok x a → |L.pair i j t| ≤ e396JetBudget k M D Hgt (P.cost B.hw) 1 := by
  have ha : (B.edge R x a).act =
      (P.word R [B.j x a] * R.dilation (B.ratio a) : MulAut N) := by
    rw [P.word_cons,P.word_nil,mul_one,(P.aut_comm _ _ _).eq]
    rfl
  obtain ⟨L,hL⟩ := B.system R h ht ho hC _ _ _ (B.primes a.1).pos (B.ratio_coe a) ha
  exact ⟨L,fun i j t he =>
    (hL (E396LiftTransport.EdgeRatio.fwd (H:=B.transport R h) he).word).2.2.2.2 i j t⟩

variable [Fintype V] {s r : ℕ}

include ho hC in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.loop_system (s : ℕ) (x : V) (w v : E396LiftList A J) :
    ∃ L : (B.features R h ht).Linear ((B.transport R h).Loop x w v),
      E396LiftLaw.loop (G:=W) s x w v →
      let u := e396LiftNumerator B.label w v
      let d := e396LiftNumerator B.label v w
      let Y := e396JetBudget k M D Hgt (P.cost B.hw) (2*s)
      (∀ i j, o.lt i j → (u:ℤ) ∣ (L.left + L.right) i j) ∧
      (∀ i, ∃ (b : ℤ) (e : ℕ), (∀ a, ¬(B.label a:ℤ) ∣ b) ∧
        (L.left + L.right) i i ≡ b * (d:ℤ)^e [ZMOD u]) ∧
      (∀ i j, |(L.left + L.right) i j| ≤ Y) ∧
      (∀ i, |L.rhs i| ≤ Y) := by
  obtain ⟨l,hl,ha⟩ := B.loop_act R h x w v
  have hv : 0 < e396LiftNumerator B.label v w :=
    Nat.mul_pos (e396LiftPrimeProd_pos B.primes _) (e396LiftPrimeProd_pos B.primes _)
  obtain ⟨L,hL⟩ := B.system R h ht ho hC _ _ _ hv (B.cross_scale_coe w v) ha
  refine ⟨L,fun hw => ?_⟩
  have h' := (B.transport R h).loopRatio B.label hw.2.2.1 hw.2.2.2.1
  rw [← hl] at h'
  have he := hL h'
  have hl' : l.length = 2*s := by rw [hl,hw.1,hw.2.1,two_mul]
  rw [hl'] at he
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩

include ho hC in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.recovery
    (he : e396_edge_height (Fintype.card (G.RJIndex k))
      (e396JetBudget k M D Hgt (P.cost B.hw) 1)
      (e396_jet_height (Fintype.card (G.RJIndex k))
        (e396JetBudget k M D Hgt (P.cost B.hw) (2*s))) < ((M^r:ℕ):ℤ)) :
    ∃ (K : Type) (C : (B.features R h ht).Checks K) (L : C.Recovery s r M),
      L.size = e396JetBudget k M D Hgt (P.cost B.hw) (2*s) := by
  obtain ⟨K,C,hcheck⟩ := B.checks R h ht
  choose edge he₁ using B.edge_system R h ht ho hC
  choose loop hl using B.loop_system R h ht ho hC s
  refine ⟨K,C,⟨_,_,he,B.hM,B.lower,loop,edge,?_,?_,?_,fun x a ha i j t => he₁ x a i j t ha,?_⟩,rfl⟩
  · exact fun x w v hw => (hl x w v hw).2.2
  · exact fun x w v hw => (hl x w v hw).1
  · exact fun x w v hw => (hl x w v hw).2.1
  · exact fun a i j => (hcheck a i j).trans (e396JetBudget_ge _ _ _ _ _ _)
end
end

                 
section
open Finset Filter Topology
noncomputable section

variable {w : E396Window} {F : w.A} {H M₀ : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {κ : Type} [Fintype κ] [Nonempty κ] {n k : ℕ} {G : E396Nil (Fin n)}
    [LinearOrder (G.RJIndex k)]

                                                                         
                                                                        
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_rjet_period (hQ : w.StableBand F H M₀ Q)
    (hH : w.superScale H) (P : G.RJAlphabet κ) (hw : ∀ i, G.w i ≤ k)
    (D T : ℕ) (hT : 0 < T) (σ : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (p m : ℕ) (hp : 0 < p) :
    ∀ᶠ X in w.base, let Dpath := e396_lift_D T (M₀ X) X
      ∀ (V J N K : Type) [Fintype V] [Fintype J] [Nonempty J] [Group N]
      (W : E396LiftGraph V (E396LiftLabel (Q X) J))
      (M Hgt : ℕ) (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)
      (h : B.Ready) (ht : (G.template k).threshold ≤ M)
      (C : (B.features R h ht).Checks K) (r : ℕ) (L : C.Recovery Dpath r M)
      (U : Finset V) (d : V → E396Jet (G.RJIndex k)) (δ : ℝ),
      B.label = Subtype.val →
      L.terminal.Fit (Nat.log 2 X) T σ η δ U d →
      e396_jet_height (Fintype.card (G.RJIndex k)) L.size ≤ ((X^m : ℕ):ℤ) →
      (∀ a, (W.rev a).1 = a.2.1) →
      ∀ (S : ℕ) (ξ : V → ℝ) (E : ℝ),
      W.geometric U Subtype.val ξ E → 0 ≤ E → E ≤ S → 0 < S →
      U.card ≤ X*S → S^(e396_lift_period_cost (e396_tower_time k) p) ≤ X →
      (∀ x ∈ U, (X:ℝ) ≤ ξ x) →
      W.periodic U (L.terminal.satisfies d) Subtype.val
        (fun x => e396LiftDen (R.top ((B.features R h ht).decode (d x)))) X p (2*δ+ε) := by
  let Z := P.towerPair hw D
  filter_upwards [hQ.lift_growth T,hQ.lift_tower_period
    (τ:=fun _ => E396JetIdx G.w) (K:=fun _ => κ)
    hH T hT σ hη hε p m hp Z.time Z.pos
    (fun i => (Subtype.val : Z.Block i → G.RJSlot))
    (fun i => (Subtype.val : Z.Low i → G.RJSlot)) Z.cover Z.lower (fun i => Z.ops i)]
    with X hg he
  intro Dpath V J N K _ _ _ _ W M Hgt B R h ht C r L U d δ hl fit hsize hr S ξ E
    hgeo hE hE' hS hu hs hξ
  have hz : T ≤ (Nat.log 2 X)^2 := hg.1.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hc : 0 < (Q X).card := (pow_pos (hT.trans_le hg.1) T).trans_le hg.2.2.2.1
  let : Nonempty (Q X) := (card_pos.mp hc).to_subtype
  refine he V J _ _ W (B.transport R h).law r L.terminal U d δ fit hr
    (fun x => R.top ((B.features R h ht).decode (d x))) S ξ E ?_ hgeo hE hE' hS hu hs ?_
  · intro i
    have hh := B.tower_recovery R h ht L U d i
    rw [hl] at hh
    exact hh
  · intro x hx
    exact ⟨hξ x hx,B.tower_den R h ht L fit hT hz hsize x hx⟩
end
end

                
section
open Finset Filter
noncomputable section

variable {V A J κ N : Type} [Group N] {n k M D Hgt : ℕ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)

                                                                     
                                                                   
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.RJGraph.Correction [Fintype V] [Fintype A] [Fintype J]
    (X m N₀ p : ℕ) (δ : ℝ) where
  d : V → E396JetIdx G.w → ℝ
  period : V → ℕ
  U : Finset V
  edges : Finset (V × E396LiftLabel A J)
  vertexLoss : (Fintype.card V:ℝ) - U.card ≤ δ * Fintype.card V
  edgeLoss : (Fintype.card V:ℝ) * Fintype.card (E396LiftLabel A J) - edges.card ≤
    δ * Fintype.card V * Fintype.card (E396LiftLabel A J)
  ends : ∀ x a, (x,a) ∈ edges → x ∈ U ∧ W.ok x a ∧ W.step x a ∈ U
  zero : ∀ x, e396_jet_curve G.w (d x) 0 = 0
  height : ∀ x j, |d x j| ≤ ((X^m:ℕ):ℝ)
  den : ∀ x j, e396_clear (period x) (d x j)
  pos : ∀ x, 0 < period x
  multiple : ∀ x, N₀ ∣ period x
  size : ∀ x, (period x)^p ≤ X
  count : (univ.image period).card^p ≤ X
  same : ∀ x a, (x,a) ∈ edges → period x = period (W.step x a) ∧
    Nat.Coprime (B.label a.1 * B.label a.2.1) (period x)
  lift : ∀ x a, (x,a) ∈ edges → ∀ t : ℝ,
    P.Φ (B.j x a) (e396_jet_curve G.w (d (W.step x a)) (B.label a.2.1*t)) =
      G.mul (G.mul (e396_jet_curve G.w (B.γ x a) t)
        (e396_jet_curve G.w (d x) (B.label a.1*t)))
        (G.inv (e396_jet_curve G.w (B.γ x a) 0))
  lattice : ∀ x (r : ℤ), ∃ z, e396_intPoint z ∧
    G.mul (e396_jet_curve G.w (d x) ((r:ℝ)+period x))
      (G.inv (e396_jet_curve G.w (d x) r)) = fun i => (N₀:ℝ)*z i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rjet_continuous {ι : Type} {w : ι → ℕ} (x : E396JetIdx w → ℝ) :
    Continuous (e396_jet_curve w x) :=
  continuous_pi fun i => (e396_jet_expand w x i).continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.lift_real {x : V} {a : E396LiftLabel A J}
    (ha : W.ok x a) {u v : N}
    (he : (B.edge R x a).act v =
      (B.edge R x a).factor*u*(R.clip (B.edge R x a).factor)⁻¹) (t : ℝ) :
    P.Φ (B.j x a) (e396_jet_curve G.w (R.jet v) (B.label a.2.1*t)) =
      G.mul (G.mul (e396_jet_curve G.w (B.γ x a) t)
        (e396_jet_curve G.w (R.jet u) (B.label a.1*t)))
        (G.inv (e396_jet_curve G.w (B.γ x a) 0)) := by
  let f := fun t : ℝ => P.Φ (B.j x a)
    (e396_jet_curve G.w (R.jet v) (B.label a.2.1*t))
  let g := fun t : ℝ => G.mul (G.mul (e396_jet_curve G.w (B.γ x a) t)
    (e396_jet_curve G.w (R.jet u) (B.label a.1*t)))
      (G.inv (e396_jet_curve G.w (B.γ x a) 0))
  have hf : Continuous f := (P.m _).continuous.comp
    ((e396_rjet_continuous _).comp (continuous_const.mul continuous_id))
  have hg : Continuous g := G.continuous_mul.comp
    ((G.continuous_mul.comp ((e396_rjet_continuous _).prodMk
      ((e396_rjet_continuous _).comp (continuous_const.mul continuous_id)))).prodMk
        continuous_const)
  suffices hh : f = g from congrFun hh t
  apply Rat.denseRange_cast.equalizer hf hg
  funext q
  have hh := congrArg (fun z => R.curve z ((B.label a.1:ℚ)*q)) he
  have hp := (B.primes a.1).pos
  simp only [B.edge_act,R.curve_mul,R.curve_inv,R.curve_clip,B.edge_factor R ha,
    Rat.cast_mul,Rat.cast_natCast,Rat.cast_zero,zero_div] at hh
  rw [show (B.label a.2.1:ℚ) / B.label a.1 * (B.label a.1*q) = B.label a.2.1*q by field_simp,
    show (B.label a.1:ℝ) * q / B.label a.1 = q by field_simp,← R.curve_jet,← R.curve_jet,
    Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast] at hh
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJets.jet_den {z : N} (hz : R.clip z = 1) (j : E396JetIdx G.w) :
    e396_clear (e396LiftDen (R.top z)) (R.jet z j) := by
  rw [← R.embed_jet hz]
  rcases j with ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j
  · simp only [posEmbed,Fin.cases_zero]
    exact .zero _
  simp only [posEmbed,Fin.cases_succ]
  exact (e396_clear.rat _).mono (e396LiftDen_dvd _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rjet_count [Fintype V] (b : V → ℕ) {p X : ℕ}
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (b x)^p ≤ X) (hp : 0 < p) :
    (univ.image b).card^p ≤ X := by
  classical
  by_cases hn : (univ.image b).Nonempty
  · let m := (univ.image b).max' hn
    obtain ⟨x,_,hx⟩ := mem_image.mp (show m ∈ univ.image b from max'_mem _ hn)
    have hsub : univ.image b ⊆ Icc 1 m := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr ⟨hb z,le_max' _ _ hy⟩
    have hc : (univ.image b).card ≤ m := (card_le_card hsub).trans (by simp)
    exact (Nat.pow_le_pow_left hc _).trans (by rw [← hx]; exact hs _)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,zero_pow hp.ne']
  exact Nat.zero_le _
end
end

                  
section
open Finset

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_lift_dvd_gcd_pow {m n d j : ℕ} (h : d ∣ m^j) (h' : d ∣ n^j) :
    d ∣ (m.gcd n)^j := by
  rcases eq_or_ne m 0 with rfl|hm
  · simpa only [Nat.gcd_zero_left] using h'
  rcases eq_or_ne n 0 with rfl|hn
  · simpa only [Nat.gcd_zero_right] using h
  have hd := ne_zero_of_dvd_ne_zero (pow_ne_zero j hm) h
  have hg := (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)).ne'
  have h₁ := (Nat.factorization_le_iff_dvd hd (pow_ne_zero j hm)).mpr h
  have h₂ := (Nat.factorization_le_iff_dvd hd (pow_ne_zero j hn)).mpr h'
  rw [← Nat.factorization_le_iff_dvd hd (pow_ne_zero j hg),Nat.factorization_pow,
    Nat.factorization_gcd hm hn]
  rw [Nat.factorization_pow] at h₁ h₂
  intro p
  change d.factorization p ≤ j * min (m.factorization p) (n.factorization p)
  rcases Nat.le_total (m.factorization p) (n.factorization p) with hl|hr
  · rw [min_eq_left hl]
    exact h₁ p
  · rw [min_eq_right hr]
    exact h₂ p

variable {μ ι τ K : Type} {j L : ℕ} (B : E396LiftOps μ ι τ K j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.valid_gcd {v : μ → ℚ} {m n : ℕ} (h : B.valid v m) (h' : B.valid v n) :
    B.valid v (Nat.gcd m n) :=
  fun i => e396_lift_clear_of_den (e396_lift_dvd_gcd_pow
    (e396_lift_clear_den (h i)) (e396_lift_clear_den (h' i)))

variable [Fintype μ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.exists_valid (v : μ → ℚ) : ∃ m : ℕ, 0 < m ∧ B.valid v m :=
  ⟨e396LiftDen v,e396LiftDen_pos _,B.valid_den v⟩

                                                                 
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396LiftOps.minDen (v : μ → ℚ) : ℕ := by
  classical
  exact Nat.find (B.exists_valid v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.minDen_spec (v : μ → ℚ) :
    0 < B.minDen v ∧ B.valid v (B.minDen v) := by
  classical
  exact Nat.find_spec (B.exists_valid v)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.minDen_dvd {v : μ → ℚ} {m : ℕ} (h : B.valid v m) :
    B.minDen v ∣ m := by
  classical
  obtain ⟨hp,hv⟩ := B.minDen_spec v
  have hh : B.minDen v ≤ (B.minDen v).gcd m :=
    Nat.find_min' (B.exists_valid v) ⟨Nat.gcd_pos_of_pos_left m hp,B.valid_gcd hv h⟩
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left m hp) hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.minDen_le (v : μ → ℚ) : B.minDen v ≤ e396LiftDen v :=
  Nat.le_of_dvd (e396LiftDen_pos _) (B.minDen_dvd (B.valid_den v))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.valid_iff {v : μ → ℚ} {m : ℕ} :
    B.valid v m ↔ B.minDen v ∣ m :=
  ⟨B.minDen_dvd,fun h i => ((B.minDen_spec v).2 i).of_dvd (pow_dvd_pow_of_dvd h _)⟩

variable {B} [Fintype ι] {V A J : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {θ : V → ι → ℚ} {b : V → μ → ℚ}

                                                                   
                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.Steps.minDen_step (h : B.Steps G U P π θ b) (hc : B.Clear L)
    {x : V} {a : E396LiftLabel A J} (hx : x ∈ U) (ha : G.ok x a)
    (hy : G.step x a ∈ U) (hp : P x a) :
    B.minDen (b (G.step x a)) ∣ B.minDen (b x) * L * π a.2.1 := by
  apply B.minDen_dvd
  intro i
  have hv := (B.minDen_spec (b x)).2
  have hu := hc.advance (h.tag x a) i _ _ (B.input_clear hv (h.data x a) (π a.1))
  dsimp only at hu
  rw [h.advance x hx a ha hy hp i] at hu
  exact e396Clear.scale_pow (B.positive i) hu
end

                    
section
open Filter Finset Topology

section

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J]
  {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {q v : V → ℕ} {X k l N : ℕ} {δ : ℝ}

                                                                       
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftGraph.periodic.enlarge (h : G.periodic U P π q X (l*(k*2)) δ)
    (hπ : ∀ a, (π a).Prime) (hN : 0 < N) (hs : ∀ a, Nat.Coprime (π a) N)
    (hx : N^(k*2) ≤ X) (hv : ∀ x ∈ U, v x ∣ (q x)^l * N) :
    G.periodic U P π v X k δ := by
  obtain ⟨B,F,hF,hB,he,hl⟩ := h
  let C (x : V) := B x ^ l * N
  have hd (x) (hx : x ∈ U) : v x ∣ C x :=
    (hv x hx).trans (mul_dvd_mul (pow_dvd_pow_of_dvd (hB x hx).2.1 _) (dvd_refl _))
  have he' (x a) (ha : (x,a) ∈ F) :
      C x = C (G.step x a) ∧ Nat.Coprime (π a.1 * π a.2.1) (C x) := by
    obtain ⟨h₁,h₂⟩ := he x a ha
    exact ⟨by unfold C; rw [h₁],(h₂.pow_right l).mul_right ((hs _).mul_left (hs _))⟩
  refine ⟨C,F,?_,?_,he',hl⟩
  · rintro ⟨x,a⟩ ha
    obtain ⟨hx,hok,hy,hp,_⟩ := (G.mem_periodEdges _ _ _).mp (hF ha)
    obtain ⟨hxy,hc⟩ := he' x a ha
    obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_left.mp hc
    rw [hxy] at hc₂
    exact (G.mem_periodEdges _ _ _).mpr ⟨hx,hok,hy,hp,
      (hπ _).coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (hd _ hx) hc₁),
      (hπ _).coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (hd _ hy) hc₂)⟩
  · intro x hx'
    obtain ⟨hpos,_,hpow⟩ := hB x hx'
    exact ⟨Nat.mul_pos (pow_pos hpos l) hN,hd x hx',
      e396_lift_period_power (Nat.mul_comm (B x ^ l) N).le hx hpow⟩

end

variable {μ ι τ K : Type} {j : ℕ} [Fintype μ] (B : E396LiftOps μ ι τ K j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.den_dvd_minDen_pow (v : μ → ℚ) {l : ℕ} (hw : ∀ i, B.wt i ≤ l) :
    e396LiftDen v ∣ B.minDen v ^ l := by
  refine lcm_dvd fun i _ => ?_
  exact (e396_lift_clear_den ((B.minDen_spec v).2 i)).trans (pow_dvd_pow _ (hw i))

section
variable {V A J : Type} {G : E396LiftGraph V (E396LiftLabel A J)}
  {U : Finset V} {P : V → E396LiftLabel A J → Prop} {π : A → ℕ}
  {θ : V → ι → ℚ} {b : V → μ → ℚ}

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LiftOps.forward (G : E396LiftGraph V (E396LiftLabel A J)) (U : Finset V)
    (P : V → E396LiftLabel A J → Prop) (π : A → ℕ) (b : V → μ → ℚ) : Prop :=
  ∀ x ∈ U, ∀ a, G.ok x a → G.step x a ∈ U → P x a →
    ∃ (s : K) (z : τ → ℤ), ∀ i,
      B.advance s (B.input (b x) z (π a.1)) i =
        (π a.2.1:ℝ)^(B.wt i) * (b (G.step x a) i:ℝ)

variable {B}
omit [Fintype μ] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.Steps.forward [Fintype ι] (h : B.Steps G U P π θ b) :
    B.forward G U P π b :=
  fun x hx a ha hy hp => ⟨h.tag x a,h.data x a,h.advance x hx a ha hy hp⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LiftOps.forward.minDen_step {L : ℕ} (h : B.forward G U P π b) (hc : B.Clear L)
    (x : V) (hx : x ∈ U) (a : E396LiftLabel A J)
    (ha : G.ok x a) (hy : G.step x a ∈ U) (hp : P x a) :
    B.minDen (b (G.step x a)) ∣ B.minDen (b x) * L * π a.2.1 := by
  obtain ⟨s,z,hs⟩ := h x hx a ha hy hp
  apply B.minDen_dvd
  intro i
  have hv := (B.minDen_spec (b x)).2
  have hu := hc.advance s i _ _ (B.input_clear hv z (π a.1))
  dsimp only at hu
  rw [hs i] at hu
  exact e396Clear.scale_pow (B.positive i) hu

end

variable {w : E396Window} {F : w.A} {L R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
  [Fintype ι] [Fintype K] {η ε : ℝ}

                                                                           
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.lift_ops_period (hQ : w.StableBand F L R Q)
    (k l N : ℕ) (hk : 0 < k) (hl : 0 < l) (hw : ∀ i, B.wt i ≤ l)
    (hN : 0 < N) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∀ (V J C Y : Type) [Fintype V] [Fintype J]
      (G : E396LiftGraph V (E396LiftLabel (Q X) J))
      (R₀ : E396LiftLaw G C) (D r : ℕ) (H : R₀.Terminal Y D r)
      (Z T : ℕ) (σ δ : ℝ) (U : Finset V) (d : V → Y) (b : V → μ → ℚ),
      H.Fit Z T σ η δ U d →
      (∀ a, (G.rev a).1 = a.2.1) →
      (∀ x ∈ U, (e396LiftDen (b x))^(l*(k*2)*2) ≤ X) →
      B.forward G U (H.satisfies d) Subtype.val b →
      G.periodic U (H.satisfies d) Subtype.val (fun x => e396LiftDen (b x)*N)
        X k (2*δ+ε) := by
  obtain ⟨A,hA,hc⟩ := B.exists_clear
  filter_upwards [hQ.lift_period_data A (l*(k*2)) hA hη hε,
    hQ.lift_period_data N k hN hη hε,w.cofinal (eventually_ge_atTop (N^(k*2)))]
    with X h₁ h₂ hX
  obtain ⟨hπ,hs,hηX,M,hM,hm,hε'⟩ := h₁
  intro V J C Y _ _ G R₀ D r H Z T σ δ U d b hf hr hb hu
  have hq (x : V) (hx : x ∈ U) : 0 < B.minDen (b x) ∧ (B.minDen (b x))^(l*(k*2)*2) ≤ X :=
    ⟨(B.minDen_spec _).1,(Nat.pow_le_pow_left (B.minDen_le _) _).trans (hb x hx)⟩
  have ht := hf.periods_forward hr hπ Subtype.val_injective
    (by positivity : 0 < l*(k*2)) hηX hq hM hA hs hm hε' (hu.minDen_step hc)
  exact ht.enlarge hπ hN h₂.2.1 hX fun x _ =>
    mul_dvd_mul (B.den_dvd_minDen_pow _ hw) (dvd_refl _)
end

                 
section
open Finset Filter
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jet.coeff_bound {I : Type} {z : E396Jet I} {C : ℤ} {Y : ℕ}
    (hd : z.den ≠ 0) (hb : z.bound C) (hc : C ≤ (Y:ℤ)) (i : I) :
    |(z.coeff i:ℝ)| ≤ Y := by
  rw [coeff,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,abs_div]
  have h : (1:ℝ) ≤ |(z.den:ℝ)| := by
    exact_mod_cast Int.one_le_abs hd
  refine (div_le_self (abs_nonneg _) h).trans ?_
  exact_mod_cast (hb.2 i).trans hc

variable {V A J κ N K : Type} [Group N] {n k M D Hgt s r : ℕ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)
    (h : B.Ready) (ht : (G.template k).threshold ≤ M)
    [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J] [LinearOrder (G.RJIndex k)]
    {C : (B.features R h ht).Checks K} (L : C.Recovery s r M)
    {Z T Y X m N₀ p l b : ℕ} {σ η δ ε : ℝ} {U : Finset V} {d : V → E396Jet (G.RJIndex k)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.jet_size (fit : L.terminal.Fit Z T σ η δ U d) (hT : 0 < T)
    (hz : T ≤ Z^2) (hb : e396_jet_height (Fintype.card (G.RJIndex k)) L.size ≤ (Y:ℤ))
    (x : V) (hx : x ∈ U) (j : E396JetIdx G.w) :
    |R.jet ((B.features R h ht).decode (d x)) j| ≤ Y := by
  obtain ⟨hd,hb',hc,he⟩ := L.present fit hT hz _ hx
  let z := (B.features R h ht).decode (d x)
  have hc' : R.clip z = 1 := hc
  have hh (a : G.RJSlot) :
      R.top z a = (d x).coeff (E396Monom.single (G.slotW_le B.hw) a) := by
    refine Eq.trans ?_ (congrFun he (E396Monom.single (G.slotW_le B.hw) a))
    exact (E396Monom.valQ_single (G.slotW_le B.hw) a (R.top z)).symm
  rw [← R.embed_jet hc']
  rcases j with ⟨i,j⟩
  refine Fin.cases ?_ (fun u => ?_) j
  · simp [posEmbed]
  simp only [posEmbed,Fin.cases_succ,hh]
  exact E396Jet.coeff_bound hd hb' hb _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.extract (fit : L.terminal.Fit Z T σ η ε U d) (hT : 0 < T)
    (hz : T ≤ Z^2) (hb : e396_jet_height (Fintype.card (G.RJIndex k)) L.size ≤ ((X^m:ℕ):ℤ))
    (hle : ε ≤ δ) (hp : 0 < p) (hN : 0 < N₀) (hX : N₀^p ≤ X) (hl : 0 < l)
    (hlat : ∀ (v : E396JetIdx G.w → ℝ) (q : ℕ), 0 < q → (∀ j, e396_clear q (v j)) →
      ∀ N D : ℕ, q^l*(b*N) ∣ D → ∀ r : ℤ, ∃ z, e396_intPoint z ∧
        G.mul (e396_jet_curve G.w v ((r:ℝ)+D)) (G.inv (e396_jet_curve G.w v r)) =
          fun i => (N:ℝ) * z i)
    (hper : W.periodic U (L.terminal.satisfies d) B.label
      (fun x => e396LiftDen (R.top ((B.features R h ht).decode (d x))) ^ l * (b*N₀)) X p δ) :
    Nonempty (B.Correction X m N₀ p δ) := by
  classical
  obtain ⟨Q,E,hE,hQ,hcross,hloss⟩ := hper
  let z := fun x => (B.features R h ht).decode (d x)
  let a := fun x => if x ∈ U then R.jet (z x) else 0
  let q := fun x => if x ∈ U then Q x else N₀
  have hc (x) : R.clip (z x) = 1 := (B.features R h ht).decode_base _
  have hq (x) : 0 < q x := by
    by_cases hx : x ∈ U
    · rw [show q x = Q x from ite_eq_left hx]
      exact (hQ x hx).1
    rw [show q x = N₀ from ite_eq_right hx]
    exact hN
  have hs (x) : (q x)^p ≤ X := by
    by_cases hx : x ∈ U
    · rw [show q x = Q x from ite_eq_left hx]
      exact (hQ x hx).2.2
    rw [show q x = N₀ from ite_eq_right hx]
    exact hX
  have ends (x a) (he : (x,a) ∈ E) := (W.mem_periodEdges _ _ _).mp (hE he)
  refine ⟨a,q,U,E,fit.vertex.trans (by gcongr),hloss,?_,?_,?_,?_,hq,?_,hs,
    e396_rjet_count q hq hs hp,?_,?_,?_⟩
  · exact fun x a he => ⟨(ends x a he).1,(ends x a he).2.1,(ends x a he).2.2.1⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [show a x = R.jet (z x) from ite_eq_left hx,← Rat.cast_zero,R.curve_jet]
      exact (R.clip_iff _).mp (hc x)
    rw [show a x = 0 from ite_eq_right hx,e396_rjet_curve_zero]
  · intro x j
    by_cases hx : x ∈ U
    · rw [show a x = R.jet (z x) from ite_eq_left hx]
      exact B.jet_size R h ht L fit hT hz hb x hx _
    simp [a,hx]
  · intro x j
    by_cases hx : x ∈ U
    · rw [show a x = R.jet (z x) from ite_eq_left hx,show q x = Q x from ite_eq_left hx]
      exact (R.jet_den (hc x) j).mono
        ((dvd_pow_self _ hl.ne').trans ((dvd_mul_right _ _).trans (hQ x hx).2.1))
    rw [show a x = 0 from ite_eq_right hx]
    exact e396_clear.zero _
  · intro x
    by_cases hx : x ∈ U
    · rw [show q x = Q x from ite_eq_left hx]
      exact (dvd_mul_left _ _).trans ((dvd_mul_left _ _).trans (hQ x hx).2.1)
    rw [show q x = N₀ from ite_eq_right hx]
  · intro x e he
    obtain ⟨hx,_,hy,_⟩ := ends x e he
    rw [show q x = Q x from ite_eq_left hx,show q (W.step x e) = Q (W.step x e) from ite_eq_left hy]
    exact hcross x e he
  · intro x e he t
    obtain ⟨hx,hok,hy,hsat,_⟩ := ends x e he
    rw [show a x = R.jet (z x) from ite_eq_left hx,
      show a (W.step x e) = R.jet (z (W.step x e)) from ite_eq_left hy]
    exact B.lift_real R hok hsat.2.2 t
  intro x r
  by_cases hx : x ∈ U
  · rw [show a x = R.jet (z x) from ite_eq_left hx,show q x = Q x from ite_eq_left hx]
    exact hlat _ _ (e396LiftDen_pos _) (R.jet_den (hc x)) _ _ (hQ x hx).2.1 r
  rw [show a x = 0 from ite_eq_right hx,e396_rjet_curve_zero,e396_rjet_curve_zero,G.mul_inv]
  exact ⟨0,e396_intPoint_zero,by funext i; simp⟩
end
end

             
section
open Finset Filter
noncomputable section

variable {V A J κ N : Type} [Group N] [Fintype κ] {n k M D Hgt s X m Z T : ℕ}
    {G : E396Nil (Fin n)} {P : G.RJAlphabet κ} {W : E396LiftGraph V (E396LiftLabel A J)}
    (B : E396Nil.RJGraph P W k M D Hgt) (R : G.RJets N)
    (h : B.Ready) (ht : (G.template k).threshold ≤ M)
    [Fintype V] [Fintype A] [Fintype J] [Nonempty A] [Nonempty J]
    [o : LinearOrder (G.RJIndex k)] {σ η δ : ℝ} {cost : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.get_fit [DecidableEq A]
    (ho : ∀ i j : G.RJIndex k, o.le i j → i.wt ≤ j.wt)
    (hC : P.cost B.hw < M)
    (hu : e396_lift_uniform X Z T s (Fintype.card A) σ η δ)
    (hv : Fintype.card V ≤ X^2) (hg : W.missing ≤ η * Fintype.card V)
    (hc : ∀ t, T ≤ t → t ≤ s → (cost t)^2048 ≤ (Fintype.card A)^t)
    (S : (B.coord R h).Sample T (Z^4) cost)
    (hsize : e396_jet_height (Fintype.card (G.RJIndex k))
      (e396JetBudget k M D Hgt (P.cost B.hw) (2*s)) ≤ ((X^m:ℕ):ℤ))
    (he : e396_edge_height (Fintype.card (G.RJIndex k))
      (e396JetBudget k M D Hgt (P.cost B.hw) 1)
      (e396_jet_height (Fintype.card (G.RJIndex k))
        (e396JetBudget k M D Hgt (P.cost B.hw) (2*s))) < ((M^(Z^2):ℕ):ℤ)) :
    ∃ (K : Type) (C : (B.features R h ht).Checks K) (L : C.Recovery s (Z^2) M)
      (U : Finset V) (d : V → E396Jet (G.RJIndex k)),
      L.terminal.Fit Z T σ η δ U d ∧
        e396_jet_height (Fintype.card (G.RJIndex k)) L.size ≤ ((X^m:ℕ):ℤ) := by
  classical
  obtain ⟨K,C,L,hL⟩ := B.recovery R h ht ho hC he
  obtain ⟨U,d,fit⟩ := L.uniform hu hv hg hc (B.coord R h) S le_rfl
  exact ⟨K,C,L,U,d,fit,by rw [hL]; exact hsize⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.cover_period {q : V → ℕ} {l b N₀ p : ℕ}
    {U : Finset V} {E : V → E396LiftLabel A J → Prop}
    (hper : W.periodic U E B.label q X (l*(p*2)) δ) (hN : 0 < b*N₀)
    (hs : ∀ a, Nat.Coprime (B.label a) (b*N₀)) (hx : (b*N₀)^(p*2) ≤ X) :
    W.periodic U E B.label (fun x => q x ^ l * (b*N₀)) X p δ :=
  hper.enlarge B.primes hN hs hx fun _ _ => dvd_rfl
end
end

                 
section
noncomputable section

open Filter Function

variable {α β : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {T : H.Morphism G} {V : Ultrafilter β} {M : β → ℕ} {π : β → α} {p q : β → ℤ}
    {B : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.strong [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (he : G.Image H U N g h) (hs : H.Strong U N h) (hh : ∀ X, H.Seq (h X)) :
    G.Strong U N g := by
  obtain ⟨T,⟨ht,R,hp,hR⟩,l,r,hl,hr,hg⟩ := he
  have ha := (hs.map ht hp hR).adjust (fun X => (hh X).map ht.real) hl hr
  intro d χ hχ m hm C hC
  filter_upwards [hg,ha d χ hχ m hm C hC] with X hx hy P hP
  exact hy P fun t => (hP t).trans (congrArg χ (hx t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.affine (h : G.Smooth U N g)
    (hπ : Tendsto π (V : Filter β) (U : Filter α)) (hB : 0 ≤ B)
    (hp : ∀ᶠ Y in (V : Filter β), |(p Y:ℝ)| * M Y ≤ B * N (π Y))
    (hq : ∀ᶠ Y in (V : Filter β), |(q Y:ℝ)| ≤ B * N (π Y)) :
    G.Smooth V M (fun Y t => g (π Y) ((p Y:ℝ)*t+q Y)) := by
  refine ⟨fun Y => (h.1 _).reparam _ _,?_⟩
  intro i R hR
  obtain ⟨C,hC,hc⟩ := h.2 i (R * B + B) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,hq,hπ.eventually hc] with Y hy hz hx t ht
  apply hx
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,add_mul,mul_assoc]
  refine add_le_add ((mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_) hz
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hy hR

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Rational.affine (h : G.Rational U g)
    (hπ : Tendsto π (V : Filter β) (U : Filter α)) (p q : β → ℤ) :
    G.Rational V (fun Y t => g (π Y) ((p Y:ℝ)*t+q Y)) := by
  refine ⟨fun Y => (h.1 _).reparam _ _,?_⟩
  intro i
  obtain ⟨D,hD,hd⟩ := h.2 i
  refine ⟨D,hD,?_⟩
  filter_upwards [hπ.eventually hd] with Y hy n
  simpa only [Int.cast_add,Int.cast_mul] using hy (p Y*n+q Y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.Track.affine (he : T.Track U N g h)
    (hπ : Tendsto π (V : Filter β) (U : Filter α)) (hB : 0 ≤ B)
    (hp : ∀ᶠ Y in (V : Filter β), |(p Y:ℝ)| * M Y ≤ B * N (π Y))
    (hq : ∀ᶠ Y in (V : Filter β), |(q Y:ℝ)| ≤ B * N (π Y)) :
    T.Track V M (fun Y t => g (π Y) ((p Y:ℝ)*t+q Y)) (fun Y t => h (π Y) ((p Y:ℝ)*t+q Y)) := by
  obtain ⟨l,r,hl,hr,hg⟩ := he
  exact ⟨_,_,hl.affine hπ hB hp hq,hr.affine hπ p q,
    (hπ.eventually hg).mono fun Y hy t => hy _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Image.affine (he : G.Image H U N g h)
    (hπ : Tendsto π (V : Filter β) (U : Filter α)) (hB : 0 ≤ B)
    (hp : ∀ᶠ Y in (V : Filter β), |(p Y:ℝ)| * M Y ≤ B * N (π Y))
    (hq : ∀ᶠ Y in (V : Filter β), |(q Y:ℝ)| ≤ B * N (π Y)) :
    G.Image H V M (fun Y t => g (π Y) ((p Y:ℝ)*t+q Y)) (fun Y t => h (π Y) ((p Y:ℝ)*t+q Y)) := by
  obtain ⟨T,ht,hg⟩ := he
  exact ⟨T,ht,hg.affine hπ hB hp hq⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.affine (he : G.Match H U N g h)
    (hπ : Tendsto π (V : Filter β) (U : Filter α)) (hB : 0 ≤ B)
    (hp : ∀ᶠ Y in (V : Filter β), |(p Y:ℝ)| * M Y ≤ B * N (π Y))
    (hq : ∀ᶠ Y in (V : Filter β), |(q Y:ℝ)| ≤ B * N (π Y)) :
    G.Match H V M (fun Y t => g (π Y) ((p Y:ℝ)*t+q Y)) (fun Y t => h (π Y) ((p Y:ℝ)*t+q Y)) := by
  obtain ⟨T,ht,hi,hg⟩ := he
  exact ⟨T,ht,hi,hg.affine hπ hB hp hq⟩
end
end

               
section
open Filter Topology Function
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}

                                                                             
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Sample (U : Ultrafilter α) (N : α → ℕ) (V : Ultrafilter β) (M : β → ℕ) where
  π : β → α
  p : β → ℕ
  q : β → ℕ
  original : Tendsto N (U : Filter α) atTop
  sampled : Tendsto M (V : Filter β) atTop
  base : Tendsto π (V : Filter β) (U : Filter α)
  prime : ∀ᶠ Y in (V : Filter β), (p Y).Prime
  small : ∀ k : ℕ, ∀ᶠ Y in (V : Filter β), p Y ^ k ≤ N (π Y)
  generic : ∀ f : α → ℕ, ∀ᶠ Y in (V : Filter β), p Y ≠ f (π Y)
  inside : ∀ᶠ Y in (V : Filter β), q Y + p Y * M Y ≤ N (π Y)
  full : Tendsto (fun Y => (p Y : ℝ) * M Y / N (π Y)) (V : Filter β) (𝓝 1)

variable (s : E396Sample U N V M) {ι : Type} {G : E396Nil ι} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.read (f : α → ℕ → ℝ) (Y : β) (n : ℕ) := f (s.π Y) (s.p Y*n+s.q Y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.path (g : α → ℝ → ι → ℝ) (Y : β) (t : ℝ) := g (s.π Y) (s.p Y*t+s.q Y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.seq (hg : ∀ X, G.Seq (g X)) :
    ∀ Y, G.Seq (s.path g Y) := fun Y => (hg (s.π Y)).reparam _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.strong [DecidableEq ι] (hg : G.Strong U N g) (hs : ∀ X, G.Seq (g X)) :
    G.Strong V M (s.path g) := by
  have hc : ∀ᶠ Y in (V : Filter β), (N (s.π Y) : ℝ) ≤ 2*s.p Y*M Y := by
    filter_upwards [s.full.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      (s.original.comp s.base).eventually_gt_atTop 0] with Y he h
    have hp : (0:ℝ) < N (s.π Y) := by exact_mod_cast h
    have ht := (lt_div_iff₀ hp).mp he
    linarith
  unfold path
  simpa only [add_comm] using hg.prime_reparam (Eventually.of_forall hs)
    s.base s.prime s.small s.generic (by norm_num : (0:ℝ) ≤ 2) hc (fun Y => s.q Y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.mem : ∀ᶠ Y in (V : Filter β), ∀ n : ℕ, n < M Y →
    s.p Y*n+s.q Y < N (s.π Y) := by
  filter_upwards [s.inside,s.prime] with Y he h n hn
  have := Nat.mul_lt_mul_of_pos_left hn h.pos
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.close {f k : α → ℕ → ℝ} (h : E396Close U N f k) :
    E396Close V M (s.read f) (s.read k) := by
  intro ε hε
  filter_upwards [s.mem,s.base.eventually (h ε hε)] with Y hY he n hn
  exact he _ (hY n hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.bound {f : α → ℕ → ℝ} (h : E396Bound U N f) :
    E396Bound V M (s.read f) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [s.mem,s.base.eventually h] with Y hY he n hn
  exact he _ (hY n hn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.large : Tendsto s.p (V : Filter β) atTop := by
  rw [tendsto_atTop]
  intro n
  have h : ∀ᶠ Y in (V : Filter β), ∀ j ∈ Set.Iio n, s.p Y ≠ j :=
    (Filter.eventually_all_finite (Set.finite_Iio n)).mpr fun j _ => s.generic (fun _ => j)
  filter_upwards [h] with Y he
  exact le_of_not_gt fun h => he _ h rfl

variable {s : E396Sample U N V M}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.Regular {ι : Type} [Fintype ι] (s : E396Sample U N V M) (G : E396Nil ι)
    (g : α → ℝ → ι → ℝ) (f : α → ℕ → ℝ) (v : β → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k, G.Sees U N g k ∧ E396Distance U N f k < ε ∧
    E396Distance V M v (s.read k) < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.Structured (d : ℕ) (s : E396Sample U N V M)
    (f : α → ℕ → ℝ) (v : β → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (G : E396Nil ι)
    (g : α → ℝ → ι → ℝ) (k : α → ℕ → ℝ),
    (∀ i, G.w i < d) ∧ G.Strong U N g ∧ (∀ X,G.Seq (g X)) ∧ G.Sees U N g k ∧
      E396Distance U N f k < ε ∧ E396Distance V M v (s.read k) < ε
end
end

                
section
open Filter Finset Function Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {f k : α → ℕ → ℝ} {v w : β → ℕ → ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.pair_strong (hf : G.Sees U N g f) (hk : H.Sees U N h k)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X)) :
    ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ) (A : E396Nil μ) (a : α → ℝ → μ → ℝ),
      A.Strong U N a ∧ (∀ X, A.Seq (a X)) ∧ A.Sees U N a f ∧ A.Sees U N a k := by
  classical
  let d := ∑ i, (G.prod H).w i
  have hw : ∀ i, (G.prod H).w i ≤ d :=
    fun i => single_le_sum (f:=(G.prod H).w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨μ,hμ,dμ,A,a,_,hσ,ha,hA⟩ :=
    E396Nil.prepare_strong (U:=U) (N:=N) hw (fun X => (hg X).prod (hh X))
  refine ⟨μ,hμ,dμ,A,a,hσ,ha,?_,?_⟩
  · apply E396Nil.Sees.factor _ hA.factor
    exact hf.track (T:=G.coordL H) E396WMap.fst
      (Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl))
  · apply E396Nil.Sees.factor _ hA.factor
    exact hk.track (T:=G.coordR H) E396WMap.snd
      (Morphism.Track.of_eq (Eventually.of_forall fun _ _ => rfl))

                                                                          
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.match_limit (hf : E396Bound U N f) (hv : E396Bound V M v)
    (hk : E396Bound U N k) (hw : E396Bound V M w)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p q, E396Bound U N p ∧ E396Bound V M q ∧
      E396Distance U N f p < ε ∧ E396Distance V M v q < ε ∧
      E396Inner U N p k = E396Inner V M q w) :
    E396Inner U N f k = E396Inner V M v w := by
  by_contra hn
  let δ := E396Inner U N f k - E396Inner V M v w
  have hδ : 0 < δ^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
  let B := E396Inner U N k k
  let C := E396Inner V M w w
  have hb : 0 ≤ B := E396Inner.nonneg hk
  have hc : 0 ≤ C := E396Inner.nonneg hw
  let ε := δ^2 / (2*(B+C)+1)
  have he : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨p,q,hp,hq,hp',hq',heq⟩ := h ε he
  have ha : (E396Inner U N f k - E396Inner U N p k)^2 ≤ ε*B := by
    rw [← E396Inner.sub_left hf hp hk]
    exact (E396Inner.cauchy (hf.sub hp) hk).trans (mul_le_mul_of_nonneg_right hp'.le hb)
  have hd : (E396Inner V M v w - E396Inner V M q w)^2 ≤ ε*C := by
    rw [← E396Inner.sub_left hv hq hw]
    exact (E396Inner.cauchy (hv.sub hq) hw).trans (mul_le_mul_of_nonneg_right hq'.le hc)
  have hm : ε * (2*(B+C)+1) = δ^2 := div_mul_cancel₀ _ (by positivity)
  have hi (x y z : ℝ) : (x-y)^2 ≤ 2*((x-z)^2 + (y-z)^2) := by
    nlinarith only [sq_nonneg (x+y-2*z)]
  rw [← heq] at hd
  have hj : δ^2 ≤ 2*(ε*B+ε*C) :=
    (hi _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ha hd) (by norm_num))
  nlinarith only [hj,hm,he]
end
end

              
section
open Filter Finset Topology
section

                                                                            
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sample_time_le {p q M N n : ℕ} (h : q + p*M ≤ N) (hn : n < M)
    (hn' : p*n+q < N) :
    dist (e396_unitPoint (p*n+q) N) (e396_unitPoint n M) ≤ 1 - (p:ℝ)*M/N := by
  let t := e396_unitPoint n M
  have ht := t.property
  have hm : 0 < (M:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn'
  have hq : (q:ℝ) + p*M ≤ N := by exact_mod_cast h
  have he : (e396_unitPoint (p*n+q) N:ℝ) = ((p:ℝ)*M/N)*t + (q:ℝ)/N := by
    rw [e396_unitPoint_val hn',show (t:ℝ) = (n:ℝ)/M from e396_unitPoint_val hn]
    push_cast
    field_simp
  have hq' : (q:ℝ)/N ≤ 1 - (p:ℝ)*M/N := by
    rw [le_sub_iff_add_le,← add_div,div_le_one hN]
    exact hq
  have hh : 0 ≤ 1 - (p:ℝ)*M/N := le_trans (by positivity) hq'
  rw [Subtype.dist_eq,Real.dist_eq,he]
  change |((p:ℝ)*M/N)*(t:ℝ) + (q:ℝ)/N - t| ≤ _
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg hh (sub_nonneg.mpr ht.2), show 0 ≤ (q:ℝ)/N by positivity]
  · nlinarith only [mul_nonneg hh ht.1,hq']

variable {ι : Type} [Fintype ι] {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.time (p : G.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t u : E396Unit, dist t u < δ →
      ∀ r x, |p.obs (t,r,x) - p.obs (u,r,x)| ≤ ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : CompactSpace G.Space := G.instCompact
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.obs.curry.continuous) _ hε
  refine ⟨δ,hδ,fun t u htu r x => ?_⟩
  have hh := hu htu
  rw [dist_eq_norm] at hh
  have he := ((p.obs.curry t - p.obs.curry u).norm_coe_le_norm (r,x)).trans hh.le
  rw [Real.norm_eq_abs] at he
  exact he

end
end

                
section
open Filter Function Finset Topology
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    (s : E396Sample U N V M) {ι : Type} {G : E396Nil ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.perm (D : ℕ) (hD : 0 < D) :
    ∃ σ : Equiv.Perm (ZMod D), ∀ᶠ Y in (V : Filter β), ∀ n : ℕ,
      ((s.p Y*n+s.q Y:ℕ) : ZMod D) = σ (n : ZMod D) := by
  let : NeZero D := ⟨hD.ne'⟩
  let f (Y : β) : ZMod D × ZMod D := (s.p Y,s.q Y)
  have he : ∃ z, ∀ᶠ Y in (V : Filter β), f Y = z := by
    by_contra! h
    obtain ⟨Y,hY⟩ := (eventually_all.mpr h).exists
    exact hY _ rfl
  obtain ⟨z,hz⟩ := he
  obtain ⟨Y,hy,hp,hg⟩ := (hz.and (s.prime.and (s.large.eventually (eventually_gt_atTop D)))).exists
  have hc : Nat.Coprime (s.p Y) D := hp.coprime_iff_not_dvd.mpr fun h =>
    hg.not_ge (Nat.le_of_dvd hD h)
  let σ := (ZMod.unitOfCoprime (s.p Y) hc).mulLeft.trans (Equiv.addRight (s.q Y : ZMod D))
  refine ⟨σ,?_⟩
  filter_upwards [hz] with X hx n
  have he' := hx.trans hy.symm
  have h₁ : (s.p X : ZMod D) = s.p Y := congrArg Prod.fst he'
  have h₂ : (s.q X : ZMod D) = s.q Y := congrArg Prod.snd he'
  rw [Nat.cast_add,Nat.cast_mul,h₁,h₂]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.time (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ Y in (V : Filter β), ∀ n : ℕ, n < M Y →
      dist (e396_unitPoint (s.p Y*n+s.q Y) (N (s.π Y))) (e396_unitPoint n (M Y)) < δ := by
  filter_upwards [s.mem,s.inside,s.full.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hd))]
    with Y hm hi h n hn
  refine (e396_sample_time_le hi hn (hm n hn)).trans_lt ?_
  exact sub_lt_comm.mp h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.permute (p : G.Plot) (σ : Equiv.Perm (ZMod p.D)) : G.Plot where
  D := p.D
  pos := p.pos
  obs := ⟨fun z => p.obs (z.1,σ z.2.1,z.2.2),
    p.obs.continuous.comp (continuous_fst.prodMk
      (((show Continuous σ from continuous_of_discreteTopology).comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.permute_apply (p : G.Plot) (σ : Equiv.Perm (ZMod p.D))
    (t : E396Unit) (b : ZMod p.D) (x : G.Space) :
    (p.permute σ).obs (t,b,x) = p.obs (t,σ b,x) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.permute_back (p : G.Plot) (σ : Equiv.Perm (ZMod p.D))
    (m : ℕ) (a : ℝ → ι → ℝ) :
    ((p.permute σ.symm).permute σ).eval m a = p.eval m a := by
  funext n
  change p.obs (_,σ.symm (σ n),_) = _
  rw [Equiv.symm_apply_apply]
  rfl
end
end

                
section
open Filter Function Finset Topology
section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    (s : E396Sample U N V M) {ι : Type} [Fintype ι] {G : E396Nil ι}
    {g : α → ℝ → ι → ℝ} {f : α → ℕ → ℝ} {l : β → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.plot (p : G.Plot) (g : α → ℝ → ι → ℝ)
    {σ : Equiv.Perm (ZMod p.D)} (hσ : ∀ᶠ Y in (V : Filter β), ∀ n : ℕ,
      ((s.p Y*n+s.q Y:ℕ) : ZMod p.D) = σ (n : ZMod p.D)) :
    E396Close V M (s.read (fun X => p.eval (N X) (g X)))
      (fun Y => (p.permute σ).eval (M Y) (s.path g Y)) := by
  intro ε hε
  obtain ⟨δ,hd,hu⟩ := p.time ε hε
  filter_upwards [hσ,s.time δ hd] with Y hσ ht n hn
  change |p.obs (e396_unitPoint (s.p Y*n+s.q Y) (N (s.π Y)),
      ((s.p Y*n+s.q Y:ℕ) : ZMod p.D),G.proj (g (s.π Y) (s.p Y*n+s.q Y:ℕ))) -
    p.obs (e396_unitPoint n (M Y),σ n,G.proj (g (s.π Y) (s.p Y*(n:ℝ)+s.q Y)))| ≤ ε
  rw [hσ,Nat.cast_add,Nat.cast_mul]
  exact hu _ _ (ht n hn) _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.view (hf : G.View U N g f) :
    G.View V M (s.path g) (s.read f) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨σ,hσ⟩ := s.perm _ p.pos
  exact ⟨p.permute σ,(s.close hp).trans (s.plot p g hσ)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.sees (hf : G.Sees U N g f) :
    G.Sees V M (s.path g) (s.read f) := by
  obtain ⟨d,hd,hv⟩ := hf
  exact ⟨d,hd,s.view hv⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.reflect_view (hl : G.View V M (s.path g) l) :
    ∃ k, G.View U N g k ∧ E396Close V M l (s.read k) := by
  obtain ⟨p,hp⟩ := hl
  obtain ⟨σ,hσ⟩ := s.perm _ p.pos
  have he := s.plot (p.permute σ.symm) g (σ:=σ) hσ
  simp only [p.permute_back σ] at he
  exact ⟨_,E396Nil.View.direct (p.permute σ.symm),hp.trans he.symm⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.reflect (hl : G.Sees V M (s.path g) l) :
    ∃ k, G.Sees U N g k ∧ E396Close V M l (s.read k) := by
  obtain ⟨d,hd,hv⟩ := hl
  obtain ⟨k,hk,he⟩ := s.reflect_view (G:=G.rescale d) (g:=G.unscale d g) hv
  exact ⟨k,⟨d,hd,hk⟩,he⟩

end
end

                       
section
open Filter Function Finset Topology
open scoped BigOperators

section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    (s : E396Sample U N V M) {ι : Type} [Fintype ι] {G : E396Nil ι}
    {g : α → ℝ → ι → ℝ} {f : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.self_inner (p : G.Plot) [NeZero p.D] (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X)) :
    E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => p.eval (N X) (g X)) =
      G.productAvg p.D (p.obs * p.obs) :=
  Tendsto.limUnder_eq (hnf.product_law hN hg p.D (p.obs * p.obs))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.permute_avg (p : G.Plot) [NeZero p.D] (σ : Equiv.Perm (ZMod p.D)) :
    G.productAvg p.D ((p.permute σ).obs * (p.permute σ).obs) =
      G.productAvg p.D (p.obs * p.obs) := by
  let f : C(E396Unit × ZMod p.D × G.Space,ℝ) := (p.permute σ).obs * (p.permute σ).obs
  change G.productAvg p.D f = _
  rw [G.productAvg_apply,G.productAvg_apply]
  congr 1
  ext t
  rw [G.productFiber_apply,G.productFiber_apply]
  exact Fintype.expect_equiv σ _ _ fun _ => rfl

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.energy_view (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X))
    (hf : G.View U N g f) :
    E396Inner U N f f = E396Inner V M (s.read f) (s.read f) := by
  obtain ⟨p,hp⟩ := hf
  let : NeZero p.D := ⟨p.pos.ne'⟩
  obtain ⟨σ,hσ⟩ := s.perm _ p.pos
  have he := (s.close hp).trans (s.plot p g hσ)
  rw [E396Inner.congr hp hp (p.bound _ _ _) (p.bound _ _ _),
    E396Inner.congr he he ((p.permute σ).bound _ _ _) ((p.permute σ).bound _ _ _),
    p.self_inner hs.noFlat s.original hg]
  let : NeZero (p.permute σ).D := ⟨(p.permute σ).pos.ne'⟩
  rw [(p.permute σ).self_inner (s.strong hs hg).noFlat s.sampled (s.seq hg)]
  exact (p.permute_avg σ).symm

                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.energy (hs : G.Strong U N g) (hg : ∀ X, G.Seq (g X))
    (hf : G.Sees U N g f) :
    E396Inner U N f f = E396Inner V M (s.read f) (s.read f) := by
  obtain ⟨d,hd,hv⟩ := hf
  exact s.energy_view (hs.rescale d) (fun X => (hg X).rescale d) hv

end
end

                 
section
open Filter Finset Function Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    (s : E396Sample U N V M)
    {f k : α → ℕ → ℝ} {v w : β → ℕ → ℝ}
    {ι κ : Type} [Fintype ι] [Fintype κ] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}

                                                                     
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.inner (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X))
    (hf : G.Sees U N g f) (hk : H.Sees U N h k) :
    E396Inner U N f k = E396Inner V M (s.read f) (s.read k) := by
  obtain ⟨μ,hμ,dμ,A,a,hσ,ha,hf',hk'⟩ := hf.pair_strong hk hg hh
  have he : E396Distance U N f k = E396Distance V M (s.read f) (s.read k) :=
    s.energy hσ ha (hf'.sub hk')
  rw [E396Distance.expand hf.bound hk.bound,
    E396Distance.expand (s.bound hf.bound) (s.bound hk.bound),
    s.energy hσ ha hf',s.energy hσ ha hk'] at he
  linarith only [he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.distance (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, H.Seq (h X))
    (hf : G.Sees U N g f) (hk : H.Sees U N h k) :
    E396Distance U N f k = E396Distance V M (s.read f) (s.read k) := by
  rw [E396Distance.expand hf.bound hk.bound,
    E396Distance.expand (s.bound hf.bound) (s.bound hk.bound),
    s.inner hg hg hf hf,s.inner hg hh hf hk,s.inner hh hh hk hk]

variable {s : E396Sample U N V M} {d e : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.inner_sees_bound (hf : s.Structured d f v)
    (bf : E396Bound U N f) (bv : E396Bound V M v)
    (hh : ∀ X, H.Seq (h X)) (hk : H.Sees U N h k) :
    E396Inner U N f k = E396Inner V M v (s.read k) := by
  apply E396Inner.match_limit bf bv hk.bound (s.bound hk.bound)
  intro ε hε
  obtain ⟨μ,hμ,dμ,A,a,p,_,_,ha,hp,hp',hp''⟩ := hf ε hε
  exact ⟨p,s.read p,hp.bound,s.bound hp.bound,hp',hp'',s.inner ha hh hp hk⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.inner_sees (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (hh : ∀ X, H.Seq (h X)) (hk : H.Sees U N h k) :
    E396Inner U N f k = E396Inner V M v (s.read k) :=
  hf.inner_sees_bound (bf.bound U N) (bv.bound V M) hh hk

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.inner_bound (hf : s.Structured d f v) (hk : s.Structured e k w)
    (bf : E396Bound U N f) (bv : E396Bound V M v)
    (bk : E396Bound U N k) (bw : E396Bound V M w) :
    E396Inner U N f k = E396Inner V M v w := by
  apply E396Inner.match_limit bf bv bk bw
  intro ε hε
  obtain ⟨μ,hμ,dμ,A,a,p,_,_,ha,hp,hp',hp''⟩ := hf ε hε
  refine ⟨p,s.read p,hp.bound,s.bound hp.bound,hp',hp'',?_⟩
  rw [E396Inner.comm U,E396Inner.comm V]
  exact hk.inner_sees_bound bk bw ha hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.inner (hf : s.Structured d f v) (hk : s.Structured e k w)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (bk : E396UnitBound k) (bw : E396UnitBound w) :
    E396Inner U N f k = E396Inner V M v w :=
  hf.inner_bound hk (bf.bound U N) (bv.bound V M) (bk.bound U N) (bw.bound V M)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.distance (hf : s.Structured d f v) (hk : s.Structured e k w)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (bk : E396UnitBound k) (bw : E396UnitBound w) :
    E396Distance U N f k = E396Distance V M v w := by
  rw [E396Distance.expand (bf.bound _ _) (bk.bound _ _),
    E396Distance.expand (bv.bound _ _) (bw.bound _ _),
    hf.inner hf bf bv bf bv,hf.inner hk bf bv bk bw,hk.inner hk bk bw bk bw]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.distance_sees (hf : s.Structured d f v)
    (bf : E396UnitBound f) (bv : E396UnitBound v)
    (hh : ∀ X, H.Seq (h X)) (hk : H.Sees U N h k) :
    E396Distance U N f k = E396Distance V M v (s.read k) := by
  rw [E396Distance.expand (bf.bound _ _) hk.bound,
    E396Distance.expand (bv.bound _ _) (s.bound hk.bound),
    hf.inner hf bf bv bf bv,hf.inner_sees bf bv hh hk,s.inner hh hh hk hk]
end
end
