import Conjectures.Erdos.P389.Part046


             
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D N : α → ℕ}
    {F J : α → ℕ → C(E396Unit,ℝ)} {ι : Type} {G : E396Nil ι}
    {h v : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.mixedDiagonal (G : E396Nil ι) (N : α → ℕ)
    (h v : α → ℝ → ι → ℝ) (X : α) (t : ℝ) :=
  G.mul (h X (t/N X)) (v X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.mixedDiagonal_seq (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (N : α → ℕ) (X : α) : G.Seq (G.mixedDiagonal N h v X) := by
  unfold mixedDiagonal
  simpa only [zero_add,one_mul] using (hh X).mixed_sample (hv X) 0 1 0 1 (N X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_read (p : G.Plot) (hh : ∀ X, G.Seq (h X))
    (hF : E396MixedClose U F (p.mixed h v hh)) (N : α → ℕ) :
    E396Close U N (e396MixedRead N F) (fun X => p.eval (N X) (G.mixedDiagonal N h v X)) := by
  intro ε hε
  filter_upwards [hF ε hε] with X he n hn
  simpa only [e396MixedRead,p.mixed_apply,e396_unitPoint_val hn,eval,mixedDiagonal]
    using he n (e396_unitPoint n (N X))

variable [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_square (p : G.Plot) (hh : ∀ X, G.Seq (h X))
    (hv : ∀ X, G.Seq (v X)) (hN : Tendsto N (U : Filter α) atTop)
    (hs : G.Strong U N (G.mixedDiagonal N h v))
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (hK : ∀ᶠ X in (U : Filter α), p.D ∣ D X)
    (hF : E396MixedClose U F (p.mixed h v hh)) :
    Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (F X i*F X i)) (U : Filter α)
      (𝓝 (E396Inner U N (e396MixedRead N F) (e396MixedRead N F))) := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : CompactSpace G.Space := G.instCompact
  have hc := p.mixed_read hh hF N
  have hb := p.bound U N (G.mixedDiagonal N h v)
  have he := hs.noFlat.product_law hN (E396Nil.mixedDiagonal_seq hh hv N) p.D (p.obs*p.obs)
  rw [E396Inner.congr hc hc hb hb]
  rw [show E396Inner U N (fun X => p.eval (N X) (G.mixedDiagonal N h v X))
      (fun X => p.eval (N X) (G.mixedDiagonal N h v X)) = _ from he.limUnder_eq]
  have hB (X i t) : |p.mixed h v hh X i t| ≤ ‖p.obs‖ := by
    rw [← Real.norm_eq_abs]
    exact p.obs.norm_coe_le_norm _
  apply (hF.sq (norm_nonneg _) hB).limit hD
  exact hs.mixed_law (a:=fun _ => 0) (b:=fun _ => 1) (c:=fun _ => 0)
    (d:=fun _ => 1) (R:=1) hN hh hv
    (Eventually.of_forall fun _ _ => by simp [mixedDiagonal])
    (Eventually.of_forall fun _ => by simp) hD hper p.D hK (p.obs*p.obs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.mixed_pair (p q : G.Plot) (hh : ∀ X, G.Seq (h X))
    (hv : ∀ X, G.Seq (v X)) (hN : Tendsto N (U : Filter α) atTop)
    (hs : G.Strong U N (G.mixedDiagonal N h v))
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (hK : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), k ∣ D X)
    (hF : E396MixedClose U F (p.mixed h v hh))
    (hJ : E396MixedClose U J (q.mixed h v hh)) :
    Tendsto (fun X => 𝔼 i ∈ range (D X),
      e396_unitAvg ((F X i-J X i)*(F X i-J X i))) (U : Filter α)
      (𝓝 (E396Distance U N (e396MixedRead N F) (e396MixedRead N J))) := by
  let M := p.D*q.D
  have hm : 0 < M := Nat.mul_pos p.pos q.pos
  let r : G.Plot := ⟨M,hm,p.change hm (dvd_mul_right _ _)-q.change hm (dvd_mul_left _ _)⟩
  have he : p.mixed h v hh - q.mixed h v hh = r.mixed h v hh := by
    funext X i
    ext t
    simp only [Pi.sub_apply,ContinuousMap.sub_apply,Plot.mixed_apply,r,Plot.change_nat]
  have hc := hF.sub hJ
  rw [he] at hc
  exact r.mixed_square hh hv hN hs hD hper (hK _ hm) hc
end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D N : α → ℕ}
    {F J : α → ℕ → C(E396Unit,ℝ)} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ}
    {g h v l r : α → ℝ → ι → ℝ} {a b : α → ℝ → κ → ℝ}

                                                                    
                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.MixedView (G : E396Nil ι) (U : Ultrafilter α)
    (h v : α → ℝ → ι → ℝ) (F : α → ℕ → C(E396Unit,ℝ)) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ p : (G.rescale d).Plot,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ (i : ℕ) (t : E396Unit),
      |F X i t - p.obs (t,i,(G.rescale d).proj ((G.rescaleCover d).F.symm
        (G.mul (h X t) (v X i))))| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedView.larger (hf : G.MixedView U h v F) (hh : ∀ X, G.Seq (h X)) :
    ∃ c : ℕ, 0 < c ∧ ∀ d : ℕ, 0 < d → c ∣ d → ∃ p : (G.rescale d).Plot,
      E396MixedClose U F (p.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d)) := by
  obtain ⟨c,hc,p,hp⟩ := hf
  refine ⟨c,hc,?_⟩
  intro d hd hcd
  obtain ⟨π,hπ,he⟩ := G.larger_cover hc hd hcd
  refine ⟨p.pull π hπ,?_⟩
  intro ε hε
  filter_upwards [hp ε hε] with X hx i t
  change |F X i t - p.obs (t,i,π ((G.rescale d).proj
    ((G.rescale d).mul ((G.rescaleCover d).F.symm (h X t))
      ((G.rescaleCover d).F.symm (v X i)))))| ≤ ε
  rw [← E396Nil.Cover.symm_mul,he]
  exact hx i t

                                                                       
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedView.track (hf : G.MixedView U h v F)
    {T : H.Morphism G} (hT : T.Filtered) (hl : G.Smooth U N l) (hr : G.Rational U r)
    (he : ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (i : ℕ),
      G.mul (h X t) (v X i) = G.mul (l X ((N X:ℝ)*t))
        (G.mul (T.F (H.mul (a X t) (b X i))) (r X i))) :
    H.MixedView U a b F := by
  obtain ⟨c,hc,p,hp⟩ := hf
  obtain ⟨d,hd,hq⟩ := p.pull_separate_cover hT hl hr
  obtain ⟨q,hq⟩ := hq d hd dvd_rfl
  refine ⟨d,hd,q,?_⟩
  intro ε hε
  filter_upwards [he,hp _ (half_pos hε),hq _ (half_pos hε)] with X he hp hq i t
  have hp' := hp i t
  rw [he] at hp'
  exact (abs_sub_le _ _ _).trans ((add_le_add hp' (hq t i _)).trans_eq (add_halves ε))

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedView.distance (hf : G.MixedView U h v F) (hj : G.MixedView U h v J)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (hN : Tendsto N (U : Filter α) atTop) (hs : G.Strong U N (G.mixedDiagonal N h v))
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ d : ℕ, 0 < d → ∀ᶠ X in (U : Filter α),
      (G.rescale d).Period (G.unscale d v X) (D X))
    (hK : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), k ∣ D X) :
    Tendsto (fun X => 𝔼 i ∈ range (D X),
      e396_unitAvg ((F X i-J X i)*(F X i-J X i))) (U : Filter α)
      (𝓝 (E396Distance U N (e396MixedRead N F) (e396MixedRead N J))) := by
  obtain ⟨c,hc,hp⟩ := hf.larger hh
  obtain ⟨e,he,hq⟩ := hj.larger hh
  let d := c*e
  have hd : 0 < d := Nat.mul_pos hc he
  obtain ⟨p,hp⟩ := hp d hd (dvd_mul_right _ _)
  obtain ⟨q,hq⟩ := hq d hd (dvd_mul_left _ _)
  have heq : (G.rescale d).mixedDiagonal N (G.unscale d h) (G.unscale d v) =
      fun X t => (G.rescaleCover d).F.symm (G.mixedDiagonal N h v X t) := by
    funext X t
    exact ((G.rescaleCover d).symm_mul _ _).symm
  apply p.mixed_pair q (E396Nil.unscale_seq hh d) (E396Nil.unscale_seq hv d)
    hN _ hD (hper d hd) hK hp hq
  rw [heq]
  exact hs.rescale d
end
end

                
section
open Function Finset Filter Topology Polynomial
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.clockPair : E396Nil Bool where
  w _ := 1
  pos _ := one_pos
  mul x y := x + y
  inv x := -x
  assoc := add_assoc
  zero_mul := zero_add
  mul_zero := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel
  mul_poly i := .add (.var (Sum.inl i)) (.var (Sum.inr i))
  inv_poly i := .neg (.var i)
  int_mul := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,by rw [Int.cast_add,ha,hb]; rfl⟩
  int_inv := by
    intro x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨-a,by rw [Int.cast_neg,ha]; rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_clock (m D : ℕ) (t : ℝ) (i : Bool) : ℝ :=
  if i then t/m/2 else t/D

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clock_seq (m D : ℕ) : E396Nil.clockPair.Seq (e396_clock m D) := by
  intro i
  let c := e396_clock m D 1 i
  refine ⟨C c * X, natDegree_mul_le.trans (by simp [E396Nil.clockPair]),?_⟩
  intro t
  cases i <;> simp [eval_mul,c,e396_clock] <;> ring

variable {D : ℕ} [NeZero D]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_clock_label (v : E396Unit × ZMod D) : E396Nil.clockPair.Space :=
  E396Nil.clockPair.proj (fun i => if i then (v.1:ℝ)/2 else (v.2.val:ℝ)/D)

omit [NeZero D] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clock_label_continuous : Continuous (e396_clock_label (D:=D)) := by
  apply E396Nil.clockPair.continuous_proj.comp
  refine continuous_pi fun i => ?_
  cases i
  · exact (continuous_of_discreteTopology (f:=fun r : ZMod D => (r.val:ℝ)/D)).comp continuous_snd
  exact (continuous_subtype_val.comp continuous_fst).div_const _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_equal_of_small_lattice {x y : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1)
    (hy : y ∈ Set.Ico (0:ℝ) 1) (h : ∃ n : ℤ, (n:ℝ) = -x+y) : x = y := by
  obtain ⟨n,hn⟩ := h
  have hn' : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith [hx.2,hy.1])
  have hn'' : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith [hx.1,hy.2])
  rw [show n = 0 by omega,Int.cast_zero] at hn
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clock_label_injective : Injective (e396_clock_label (D:=D)) := by
  intro x y h
  have he := (E396Nil.clockPair.proj_eq _ _).mp h
  have ht (s : E396Unit) : (s:ℝ)/2 ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
  have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  have hr (r : ZMod D) : (r.val:ℝ)/D ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,by rw [div_lt_one hd]; exact_mod_cast r.val_lt⟩
  apply Prod.ext
  · apply Subtype.ext
    have := e396_equal_of_small_lattice (ht x.1) (ht y.1) (he true)
    linarith
  · apply ZMod.val_injective
    have := e396_equal_of_small_lattice (hr x.2) (hr y.2) (he false)
    exact_mod_cast (div_left_inj' hd.ne').mp this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_clock_label_eval {n m : ℕ} (hn : n < m) :
    e396_clock_label (e396_unitPoint n m,(n : ZMod D)) =
      E396Nil.clockPair.proj (e396_clock m D n) := by
  apply (E396Nil.clockPair.proj_eq _ _).mpr
  intro i
  cases i
  · refine ⟨(n / D : ℕ),?_⟩
    change (↑((n/D:ℕ):ℤ) : ℝ) = -(((n:ZMod D).val:ℝ)/D) + (n:ℝ)/D
    rw [Int.cast_natCast,ZMod.val_natCast]
    have hd : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
    have he : (↑(n % D) : ℝ) + D * (↑(n/D) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n D
    field_simp
    linarith
  · refine ⟨0,?_⟩
    change (↑(0:ℤ):ℝ) = -((e396_unitPoint n m:ℝ)/2) + (n:ℝ)/m/2
    rw [e396_unitPoint_val hn,Int.cast_zero,neg_add_cancel]

end
end

            
section
open Filter MeasureTheory Topology

noncomputable section

variable {n K d : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (S : E396Site → Finset (Fin K)) (g : Fin K → E396Site → E396JetIdx G.w → ℝ)
    {U : Ultrafilter E396Jump} {A B : Finset (Fin K)} {τ : ℝ}
    {f : E396Site → ℕ → ℝ} {v v' : E396Jump → ℕ → ℝ} {z : Fin K → E396Site → ℕ → ℝ}
    {s : E396Sample (U.map E396Jump.x) (E396Site.len H) U (E396Jump.len H)}
    {r : E396Sample (U.map (E396Jump.y H)) (E396Site.len H) U (E396Jump.len H)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetGood_of_samples
    (hX : ∀ᶠ e in (U : Filter E396Jump), e.x.i < e.x.width H)
    (hA : ∀ᶠ x in (U.map E396Jump.x : Filter E396Site), S x = A)
    (hB : ∀ᶠ x in (U.map (E396Jump.y H) : Filter E396Site), S x = B)
    (p : G.Packets d τ (U.map E396Jump.x) (E396Site.len H) f A (G.meshPath H g) z)
    (q : G.Packets d τ (U.map (E396Jump.y H)) (E396Site.len H) f B (G.meshPath H g) z)
    (ht : 0 ≤ τ) (hw : ∀ i,G.w i < d)
    (hf : E396UnitBound f) (hv : E396UnitBound v) (hv' : E396UnitBound v')
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (hs : s.Structured d f v) (hr : r.Structured d f v') (he : E396Distance U (E396Jump.len H) v v' = 0) :
    ∀ᶠ l in atTop, ∀ᶠ e in (U : Filter E396Jump), G.jetGood l H S g e := by
  rw [Ultrafilter.coe_map,eventually_map] at hA hB
  have hedge := G.jetEdge_eventually H g hX hπ hp hq hπ' hp' hq'
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hedge i)] with l hl
  filter_upwards [hA,hB,eventually_all.mpr fun i => eventually_all.mpr (hl i)] with e ha hb hu
  unfold jetGood
  rw [ha,hb]
  intro i hi
  obtain ⟨j,⟨hj,hm⟩,huniq⟩ := p.cross q ht hw hf hf hv hv' hs hr he i hi
  refine ⟨j,hj,(hu i j).1.mpr hm,(hu i j).2.mpr hm.symm,
    fun k hk he' => huniq k ⟨hk,(hu i k).1.mp he'⟩,?_⟩
  intro k hk he'
  have hu' := q.cross p ht hw hf hf hv' hv hr hs (by rw [E396Distance.comm,he]) j hj
  exact hu'.unique ⟨hk,(hu k j).2.mp he'⟩ ⟨hi,hm.symm⟩
end
end

                  
section
open Filter MeasureTheory Topology

noncomputable section

variable {α : Type} (L : E396Law α)

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.bad_tendsto (P : α → Prop) [DecidablePred P] :
    Tendsto (fun X => L.avg X (fun a => if P a then 0 else 1)) L.w.base
      (𝓝 (L.μ.real (e396_law_event {a | ¬P a}))) := by
  apply (L.event_tendsto {a | ¬P a}).congr'
  exact Eventually.of_forall fun X => Finset.sum_congr rfl fun a _ => by
    by_cases h : P a <;> simp [h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.bad_pos (P : α → Prop) [DecidablePred P]
    (hp : ¬ ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ a in (U : Filter α), P a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in L.w.base, δ < L.avg X (fun a => if P a then 0 else 1) := by
  rw [L.ae_event_iff_zero] at hp
  have hh := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  exact ⟨_,half_pos hh,(L.bad_tendsto P).eventually (lt_mem_nhds (half_lt_self hh))⟩

                                                                              
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.threshold_tendsto (P : ℕ → α → Prop)
    (hp : ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ j in atTop, ∀ᶠ a in (U : Filter α), P j a) :
    Tendsto (fun j => L.μ.real (e396_law_event {a | ¬P j a})) atTop (𝓝 0) := by
  have := L.probability
  let S := fun j => e396_law_event {a | ¬P j a}
  have hh : ∀ᵐ U ∂L.μ, ∀ᶠ j in atTop, U ∈ S j ↔ U ∈ (∅ : Set (Ultrafilter α)) := by
    filter_upwards [hp] with U hU
    filter_upwards [hU] with j hj
    exact iff_of_false (fun h => (Ultrafilter.eventually_not.mp h) hj) (Set.notMem_empty _)
  have he := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty (fun j => (E396Law.isClopen_event {a | ¬P j a}).isOpen.measurableSet) hh
  rw [measure_empty] at he
  exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.threshold (P : ℕ → α → Prop) [∀ j, DecidablePred (P j)]
    (hp : ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ j in atTop, ∀ᶠ a in (U : Filter α), P j a)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ᶠ X in L.w.base, L.avg X (fun a => if P j a then 0 else 1) < δ := by
  filter_upwards [(L.threshold_tendsto P hp).eventually (gt_mem_nhds hd)] with j hj
  exact (L.bad_tendsto (P j)).eventually (gt_mem_nhds hj)


                                                                           
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.threshold_envelope (P : ℕ → α → Prop) [∀ j, DecidablePred (P j)]
    (hp : ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ j in atTop, ∀ᶠ a in (U : Filter α), P j a) :
    ∃ b : ℕ → ℕ, Tendsto b L.w.base atTop ∧
      ∀ k : ℕ → ℕ, Tendsto k L.w.base atTop → (∀ᶠ X in L.w.base, k X ≤ b X) →
        Tendsto (fun X => L.avg X (fun a => if P (k X) a then 0 else 1)) L.w.base (𝓝 0) := by
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (j : ℕ) := L.μ.real (e396_law_event {a | ¬P j a})
  let R (j X : ℕ) := L.avg X (fun a => if P j a then 0 else 1) < f j + e j
  have hR (j : ℕ) : ∀ᶠ X in L.w.base, ∀ l ∈ Finset.range (j+1), R l X := by
    refine (eventually_all_finset _).mpr fun l _ =>
      (L.bad_tendsto (P l)).eventually (gt_mem_nhds (lt_add_of_pos_right _ (he l)))
  obtain ⟨b,hb,hb'⟩ := L.w.diagonal _ hR
  refine ⟨b,hb,fun k hk hk' => ?_⟩
  have hu : Tendsto (fun X => f (k X) + e (k X)) L.w.base (𝓝 0) := by
    simpa only [add_zero,Function.comp_def,f] using ((L.threshold_tendsto P hp).add het).comp hk
  refine squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun X => Finset.sum_nonneg fun a ha =>
      mul_nonneg (L.nonneg X a ha) (by dsimp only; split <;> simp)
  filter_upwards [hb',hk'] with X hx h'
  exact (hx (k X) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h'))).le
end
end

              
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.L (X : ℕ) : ℝ := Real.log (e396_B X) - Real.log X + 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.arc (X : ℕ) : Set ℝ := Set.Ioc (Real.log X) (Real.log (e396_B X))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.base (x : E396Site) (H : ℕ → ℕ) : ℝ := Real.log (x.node H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.cell (x : E396Site) (H : ℕ → ℕ) : Set ℝ :=
  Set.Ioc (x.base H) (x.base H + x.pitch H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.subPitch (x : E396Site) (H : ℕ → ℕ) (J : ℕ) : ℝ := x.pitch H / J

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.cut (x : E396Site) (H : ℕ → ℕ) (J b : ℕ) : ℝ :=
  x.base H + b * x.subPitch H J

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.subcell (x : E396Site) (H : ℕ → ℕ) {J : ℕ} (b : Fin J) : Set ℝ :=
  Set.Ioc (x.cut H J b.val) (x.cut H J (b.val+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.log_B (X : ℕ) (hX : 0 < X) :
    Real.log (e396_B X) = Real.log X + Nat.sqrt (Nat.log 2 X) * Real.log 2 := by
  simp only [e396_B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.L_eq (X : ℕ) :
    E396Mesh.L X = Nat.sqrt (Nat.log 2 X) * Real.log 2 + 2 := by
  by_cases hx : 0 < X
  · rw [L,log_B X hx]
    ring
  · simp [show X = 0 by omega,L,e396_B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.L_pos (X : ℕ) : 0 < E396Mesh.L X := by
  rw [L_eq]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.instFactL (X : ℕ) : Fact (0 < E396Mesh.L X) := ⟨E396Mesh.L_pos _⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.pitch_nonneg (x : E396Site) (H : ℕ → ℕ) : 0 ≤ x.pitch H := by
  unfold pitch e396_grid_pitch
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subPitch_nonneg (x : E396Site) (H : ℕ → ℕ) (J : ℕ) :
    0 ≤ x.subPitch H J := div_nonneg (x.pitch_nonneg H) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cut_succ (x : E396Site) (H : ℕ → ℕ) (J b : ℕ) :
    x.cut H J (b+1) = x.cut H J b + x.subPitch H J := by
  simp only [cut,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
end
end

                
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.domain (X : ℕ) := Set.Ioc (Real.log X) (Real.log X + E396Mesh.L X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.rep (X : ℕ) (u : AddCircle (L X)) : ℝ := by
  have := E396Mesh.instFactL X
  exact ((AddCircle.equivIoc (L X) (Real.log X)) u).val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.rep_mem (X : ℕ) (u : AddCircle (L X)) : rep X u ∈ domain X := by
  have := E396Mesh.instFactL X
  exact ((AddCircle.equivIoc (L X) (Real.log X)) u).property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.rep_coe {y : ℝ} (hy : y ∈ domain X) :
    rep X (y : AddCircle (L X)) = y := by
  have := E396Mesh.instFactL X
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hy)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.coe_rep (X : ℕ) (u : AddCircle (L X)) : (rep X u : AddCircle (L X)) = u := by
  have := E396Mesh.instFactL X
  exact AddCircle.coe_equivIoc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.rep_measurable (X : ℕ) : Measurable (rep X) := by
  have := E396Mesh.instFactL X
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (L X) (Real.log X)).measurable

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.arc_domain (X : ℕ) : arc X ⊆ domain X :=
  Set.Ioc_subset_Ioc le_rfl (by unfold L; linarith)

                                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.signal (H : ℕ → ℕ) (X : ℕ) (V : E396Site → Fin J → I → U → ℂ)
    (i : I × U) (t : AddCircle (L X)) : ℂ :=
  ∑ x ∈ E396Site.box H X, ∑ b : Fin J,
    (x.subcell H b).indicator (fun _ => V x b i.1 i.2) (rep X t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_measurable (H : ℕ → ℕ) (X : ℕ)
    (V : E396Site → Fin J → I → U → ℂ) (i : I × U) : Measurable (signal H X V i) := by
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun b _ => ?_
  exact (measurable_const.indicator measurableSet_Ioc).comp (rep_measurable X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_zero (V : E396Site → Fin J → I → U → ℂ)
    {t : AddCircle (L X)}
    (h : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, rep X t ∉ x.subcell H b) (i : I × U) :
    signal H X V i t = 0 :=
  sum_eq_zero fun x hx => sum_eq_zero fun b _ => Set.indicator_of_notMem (h x hx b) _
end
end

                     
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {ι κ : Type} [Fintype ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z : α → ℕ → ℝ} {z' : β → ℕ → ℝ}
    {d : ℕ}

                                                                           
                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.PlotTransfer (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (z : α → ℕ → ℝ) (V : Ultrafilter β) (M : β → ℕ)
    (h : β → ℝ → ι → ℝ) (z' : β → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (p : (G.rescale m).Plot) (σ : Equiv.Perm (ZMod p.D)),
    E396Distance U N z (fun X => p.eval (N X) (G.unscale m g X)) < ε ∧
    E396Distance V M z' (fun Y => (p.permute σ).eval (M Y) (G.unscale m h Y)) < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.transfer_energy (p : G.Plot) (σ : Equiv.Perm (ZMod p.D))
    (hg : G.NoFlat U N g) (hh : G.NoFlat V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) :
    E396Inner V M (fun Y => (p.permute σ).eval (M Y) (h Y))
      (fun Y => (p.permute σ).eval (M Y) (h Y)) =
    E396Inner U N (fun X => p.eval (N X) (g X)) (fun X => p.eval (N X) (g X)) := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : NeZero (p.permute σ).D := ⟨(p.permute σ).pos.ne'⟩
  rw [p.self_inner hg hN sg,(p.permute σ).self_inner hh hM sh]
  exact p.permute_avg σ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.projection_bound {p b : α → ℕ → ℝ} (hz : E396Bound U N z)
    (hp : E396Bound U N p) (hb : E396Bound U N b) (ho : E396Inner U N z b = 0)
    (he : E396Inner U N p b = E396Inner U N b b) :
    E396Inner U N b b ≤ E396Distance U N z p := by
  have hh := E396Distance.nonneg (hp.sub hz) hb
  rw [E396Distance.expand (hp.sub hz) hb,E396Inner.sub_left hp hz hb,he,ho] at hh
  rw [E396Distance.comm,E396Distance]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.erase_bound {p b : α → ℕ → ℝ} (hz : E396Bound U N z)
    (hp : E396Bound U N p) (hb : E396Bound U N b) :
    E396Distance U N z (p-b) ≤ 2*(E396Distance U N z p + E396Inner U N b b) := by
  have h := E396Distance.triangle hz hp (hp.sub hb)
  simpa only [E396Distance,sub_sub_cancel] using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Minimal.avgPlot_zero [DecidableEq ι]
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (sg : ∀ X, G.Seq (g X)) {j : ι} {γ : ℝ → ι → ℝ}
    (hl : E396Nil.KerLine (E396Nil.Morphism.trivial G) j γ)
    {r : ℕ} (hr : 0 < r) (hγ : e396_intPoint (γ r)) (p : G.Plot) :
    E396Inner U N z (fun X => (hl.avgPlot r p).eval (N X) (g X)) = 0 := by
  obtain ⟨Q,q,S,_,hQ,hq,hs,hS,hz,he,_⟩ := hl.quotient (E396Nil.Morphism.filtered_trivial G)
  obtain ⟨b,hb⟩ := hl.avgPlot_descend hs hS hz he hr hγ p
  let a := fun X t => q.F (g X t)
  have hc : Fintype.card {i // i ≠ j} < Fintype.card ι :=
    Fintype.card_subtype_lt (x:=j) (not_not.mpr rfl)
  have hu := hmin Q a hc (fun i => (hQ i).trans_lt (hw i.val)) (hg.map hq hs hS)
    (fun X => (sg X).map hq.real) _ (View.direct b).sees
  simpa only [a,hb] using hu
end
end

                  
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} {X : ℕ} {x : E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.injOn (X : ℕ) :
    Set.InjOn (fun t : ℝ => (t : AddCircle (E396Mesh.L X)))
      (Set.Icc (Real.log X) (Real.log (e396_B X)+1)) := by
  have := E396Mesh.instFactL X
  let e := AddCircle.equivIco (E396Mesh.L X) (Real.log X)
  have h {t : ℝ} (ht : t ∈ Set.Icc (Real.log X) (Real.log (e396_B X)+1)) :
      t ∈ Set.Ico (Real.log X) (Real.log X + E396Mesh.L X) :=
    ⟨ht.1,by unfold E396Mesh.L; linarith [ht.2]⟩
  intro t ht u hu he
  have hh : e.symm ⟨t,h ht⟩ = e.symm ⟨u,h hu⟩ := he
  exact congrArg Subtype.val (e.symm.injective hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.arc_subset (X : ℕ) :
    E396Mesh.arc X ⊆ Set.Icc (Real.log X) (Real.log (e396_B X)+1) :=
  fun _ h => ⟨h.1.le,le_trans h.2 (by linarith)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.pitch_pos (hx : x ∈ E396Site.box H X) : 0 < x.pitch H := by
  obtain ⟨_,_,hi⟩ := (E396Site.mem_box H X x).mp hx
  have ht : 0 < (x.width H:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  exact div_pos (Real.log_pos (by norm_num)) ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.pitch_eq_mass (hx : x ∈ E396Site.box H X) :
    x.pitch H = (E396Mesh.L X - 2) * x.mass H := by
  obtain ⟨he,hj,_⟩ := (E396Site.mem_box H X x).mp hx
  subst X
  have hj' : (Nat.sqrt (Nat.log 2 x.X) : ℝ) ≠ 0 :=
    (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne')
  rw [E396Mesh.L_eq,add_sub_cancel_right,mass]
  change Real.log 2 / (x.width H:ℝ) = _
  rw [div_eq_mul_inv]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.pitch_mass (hx : x ∈ E396Site.box H X) :
    x.pitch H / E396Mesh.L X ≤ x.mass H := by
  rw [x.pitch_eq_mass hx,div_le_iff₀ (E396Mesh.L_pos _),mul_comm (x.mass H)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold mass; positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.box_card (H : ℕ → ℕ) (X : ℕ) :
    (E396Site.box H X).card ≤ (e396_B X)^2 := by
  rw [box,card_map,card_sigma]
  refine (sum_le_sum (g:=fun _ => e396_B X) ?_).trans ?_
  · intro j hj
    rw [e396_grid_nodes,card_range]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hj).le))
  · rw [sum_const,card_range,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ ((Nat.sqrt_le_self _).trans
      ((Nat.log_le_self _ _).trans (e396_B_ge X)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.L_tendsto : Tendsto E396Mesh.L atTop atTop := by
  have ht : Tendsto (fun X => (Nat.sqrt (Nat.log 2 X) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp e396_tendsto_sqrt_log
  exact tendsto_atTop_mono (fun X => by rw [L_eq]; exact le_add_of_nonneg_right (by norm_num))
    (ht.atTop_mul_const (by exact Real.log_pos (by norm_num) : 0 < Real.log 2))
end
end

               
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.strip (a d : ℝ) (i : ℕ) :=
  Set.Ioc (a + i*d) (a + (i+1:ℝ)*d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.strip_subset {a d : ℝ} {i J : ℕ} (hd : 0 ≤ d) (hi : i < J) :
    E396Mesh.strip a d i ⊆ Set.Ioc a (a + J*d) := by
  intro t ht
  have hh : (i:ℝ) + 1 ≤ J := by exact_mod_cast hi
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ht.1,
    ht.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hh hd) a)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.strip_unique {a d t : ℝ} {i j : ℕ} (hd : 0 ≤ d)
    (hi : t ∈ E396Mesh.strip a d i) (hj : t ∈ E396Mesh.strip a d j) :
    i = j := by
  have hn {i j : ℕ} (hi : t ∈ E396Mesh.strip a d i) (hj : t ∈ E396Mesh.strip a d j)
      (h : i < j) : False := by
    have hh : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
    exact hj.1.not_ge (hi.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right hh hd) a))
  exact le_antisymm (le_of_not_gt (hn hj hi)) (le_of_not_gt (hn hi hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.strip_cover {a d t : ℝ} {J : ℕ}
    (ht : t ∈ Set.Ioc a (a + J*d)) : ∃ i < J, t ∈ E396Mesh.strip a d i := by
  induction J with
  | zero => simp at ht
  | succ J ih =>
    by_cases h : t ≤ a + J*d
    · obtain ⟨i,hi,he⟩ := ih ⟨ht.1,h⟩
      exact ⟨i,hi.trans (Nat.lt_succ_self _),he⟩
    · exact ⟨J,Nat.lt_succ_self _,lt_of_not_ge h,by simpa only [Nat.cast_succ] using ht.2⟩

variable (x : E396Site) (H : ℕ → ℕ) {J : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subcell_strip (b : Fin J) :
    x.subcell H b = E396Mesh.strip (x.base H) (x.subPitch H J) b.val := by
  simp only [subcell,cut,E396Mesh.strip,Nat.cast_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cell_split (hJ : 0 < J) :
    x.cell H = Set.Ioc (x.base H) (x.base H + J*x.subPitch H J) := by
  rw [subPitch,mul_div_cancel₀ _ (by positivity : (J:ℝ) ≠ 0)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subcell_subset (b : Fin J) : x.subcell H b ⊆ x.cell H := by
  rw [x.subcell_strip H b,x.cell_split H (Nat.zero_lt_of_lt b.isLt)]
  exact E396Mesh.strip_subset (x.subPitch_nonneg H J) b.isLt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subcell_cover (hJ : 0 < J) {t : ℝ} (ht : t ∈ x.cell H) :
    ∃ b : Fin J, t ∈ x.subcell H b := by
  rw [x.cell_split H hJ] at ht
  obtain ⟨i,hi,he⟩ := E396Mesh.strip_cover ht
  exact ⟨⟨i,hi⟩,by rw [x.subcell_strip]; exact he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subcell_unique {t : ℝ} {b c : Fin J} (hb : t ∈ x.subcell H b)
    (hc : t ∈ x.subcell H c) : b = c := by
  rw [x.subcell_strip] at hb hc
  exact Fin.ext (E396Mesh.strip_unique (x.subPitch_nonneg H J) hb hc)
end
end

                    
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Site.DecodeSite (x : E396Site) (H : ℕ → ℕ) : Prop where
  large : 64 ≤ H x.X
  fourth : H x.X ^ 4 ≤ x.X
  inside : x.i < x.width H
  pieces : 0 < Nat.sqrt (Nat.log 2 x.X)

                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.selected (x : E396Site) (H : ℕ → ℕ) (y : ℝ) (n : ℕ) :=
  x.A ≤ n ∧ y - Real.log n ∈ Set.Ioc 0 (x.T H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.fringe (x : E396Site) (H : ℕ → ℕ) :=
  (Ico (x.start H-1) (x.start H+8*H x.X) ∪ Ico (x.stop H) (x.stop H+8*H x.X)) ∪
    (if ¬ x.core H then Ico (x.start H) (x.stop H) else ∅)

variable {w : E396Window} {H : ℕ → ℕ} {x : E396Site} {y : ℝ} {n : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.decode_sites (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ x ∈ E396Site.box H X, x.DecodeSite H := by
  filter_upwards [hH.tendsto.eventually_ge_atTop 64,hH.2,
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0)] with X hh hx ht x h
  obtain ⟨rfl,_,hi⟩ := (E396Site.mem_box H X x).mp h
  exact ⟨hh,hx,hi,ht⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.hp (h : x.DecodeSite H) : 0 < H x.X :=
  lt_of_lt_of_le (by decide : 0 < 64) h.large

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.hsq (h : x.DecodeSite H) : H x.X ^ 2 ≤ x.X :=
  (Nat.pow_le_pow_right h.hp (by decide : 2 ≤ 4)).trans h.fourth

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.hA (h : x.DecodeSite H) : H x.X ≤ x.A :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (h.hsq.trans x.X_le_A)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.node_pos (h : x.DecodeSite H) : 0 < x.node H :=
  lt_of_lt_of_le (by exact_mod_cast h.hp.trans_le h.hA : (0:ℝ) < x.A)
    (x.node_range H ((by decide : 3 ≤ 64).trans h.large) h.hsq (mem_range.mpr h.inside)).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.hlen (h : x.DecodeSite H) : x.len H ≤ H x.X ^ 2 :=
  (x.len_bounds H ((by decide : 3 ≤ 64).trans h.large) h.hsq (mem_range.mpr h.inside)).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.start_len (h : x.DecodeSite H) : x.start H + x.len H = x.stop H :=
  x.start_len H ((by decide : 3 ≤ 64).trans h.large) h.hsq (mem_range.mpr h.inside)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.stop_bounds (h : x.DecodeSite H) :
    x.node H < (x.stop H : ℝ) + 1 ∧ (x.stop H : ℝ) ≤ x.node H :=
  ⟨Nat.lt_floor_add_one _, Nat.floor_le h.node_pos.le⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.T_bounds (h : x.DecodeSite H) : 0 < x.T H ∧ x.T H ≤ 1 := by
  have hh := h.hp
  have ha := hh.trans_le h.hA
  exact ⟨by unfold T; positivity,(x.T_bounds H ((by decide : 3 ≤ 64).trans h.large) h.hsq).2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.start_bounds (h : x.DecodeSite H) :
    x.node H - x.node H * x.T H - 1 ≤ x.start H ∧
      (x.start H : ℝ) ≤ x.node H - x.node H * x.T H + 1 := by
  have hp := mul_nonneg h.node_pos.le h.T_bounds.1.le
  have h₁ : x.node H * x.T H < (x.len H:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ : (x.len H:ℝ) ≤ x.node H * x.T H := Nat.floor_le hp
  have h₃ : (x.start H:ℝ) + x.len H = x.stop H := by exact_mod_cast h.start_len
  obtain ⟨h₄,h₅⟩ := h.stop_bounds
  constructor <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.second_order (h : x.DecodeSite H) :
    x.node H * x.T H * x.T H ≤ 1 := by
  have hu := (x.length_range H ((by decide : 3 ≤ 64).trans h.large)
    h.hsq (mem_range.mpr h.inside)).2
  refine (mul_le_mul_of_nonneg_right hu h.T_bounds.1.le).trans ?_
  have hA : (0:ℝ) < x.A := by exact_mod_cast h.hp.trans_le h.hA
  have hF : (H x.X:ℝ)^4 ≤ x.A := by exact_mod_cast h.fourth.trans x.X_le_A
  rw [T,← mul_div_assoc,div_le_one (by positivity)]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.exp_cell (h : x.DecodeSite H) (hy : y ∈ x.cell H) :
    Real.exp y ≤ x.node H + 4 * H x.X := by
  have hd := (e396_grid_node_diff h.hp h.hA (Nat.le_succ x.i) h.inside).2
  have he : Real.exp (x.base H + x.pitch H) = e396_grid_node x.A (H x.X) (x.i+1) := by
    rw [base,Real.exp_add,Real.exp_log h.node_pos,node,e396_grid_node,e396_grid_node,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add,mul_assoc]
    rfl
  refine (Real.exp_le_exp.mpr hy.2).trans ?_
  rw [he,node]
  push_cast at hd
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.selected_bounds (h : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hn : x.selected H y n) :
    x.start H-1 ≤ n ∧ n < x.stop H+8*H x.X := by
  obtain ⟨ha,h₁,h₂⟩ := hn
  have np : (0:ℝ) < n := by exact_mod_cast h.hp.trans_le (h.hA.trans ha)
  have he := Real.add_one_le_exp (Real.log n - Real.log (x.node H))
  rw [Real.exp_sub,Real.exp_log np,Real.exp_log h.node_pos,le_div_iff₀ h.node_pos] at he
  have hbase : Real.log (x.node H) < y := hy.1
  have h₃ := mul_le_mul_of_nonneg_right
    (show 1 - x.T H ≤ Real.log n - Real.log (x.node H) + 1 by linarith) h.node_pos.le
  have hl : x.start H ≤ n+1 := by
    have hu := h.start_bounds.2
    exact_mod_cast (show (x.start H:ℝ) ≤ n+1 by linarith)
  have h₄ : (n:ℝ) < Real.exp y := by
    rw [← Real.exp_log np]
    exact Real.exp_lt_exp.mpr (sub_pos.mp h₁)
  have hh : (1:ℝ) ≤ H x.X := by exact_mod_cast h.hp
  have hu : n < x.stop H + 8*H x.X := by
    exact_mod_cast (show (n:ℝ) < x.stop H + 8*H x.X by linarith [h.exp_cell hy,h.stop_bounds.1])
  omega


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.selected_of_trim (h : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hc : x.core H) (hl : x.start H + 8*H x.X ≤ n) (hu : n < x.stop H) :
    x.selected H y n := by
  have he := h.start_len
  have hn := x.mem_near h.large (h.hsq.trans x.X_le_A) hc (n := n-x.start H) (by omega)
  rw [Nat.add_sub_of_le (by omega : x.start H ≤ n)] at hn
  have ha := (mem_Ico.mp (mem_filter.mp hn).1).1
  have np : (0:ℝ) < n := by exact_mod_cast h.hp.trans_le (h.hA.trans ha)
  have hn' : (n:ℝ) < x.stop H := by exact_mod_cast hu
  have ht := Real.log_lt_log np (hn'.trans_le h.stop_bounds.2)
  refine ⟨ha, sub_pos.mpr (ht.trans hy.1), sub_le_iff_le_add.mpr ?_⟩
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log np]
  refine (h.exp_cell hy).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x.T H)) np.le))
  have hl' : (x.start H:ℝ) + 8 * H x.X ≤ n := by exact_mod_cast hl
  have hh : (1:ℝ) ≤ H x.X := by exact_mod_cast h.hp
  have hb := h.start_bounds.1
  have hx : x.node H - x.node H * x.T H - 1 ≤ n := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hx h.T_bounds.1.le
  linarith only [h.second_order,h.T_bounds.2,h₁,hb,hl',hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.outside (h : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hn : n ∉ x.fringe H) :
    x.selected H y n ↔ n ∈ Ico (x.start H) (x.stop H) := by
  simp only [fringe,mem_union,mem_Ico,not_or] at hn
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
  rw [mem_Ico]
  constructor
  · intro hn
    obtain ⟨hl,hu⟩ := h.selected_bounds hy hn
    omega
  · rintro ⟨hl,hu⟩
    have hc : x.core H := by
      by_contra ht
      rw [ite_eq_left ht] at h₃
      exact h₃ (mem_Ico.mpr ⟨hl,hu⟩)
    exact h.selected_of_trim hy hc (by omega) hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.fringe_card (h : x.DecodeSite H) :
    (x.fringe H).card ≤ 17 * H x.X + (if ¬ x.core H then H x.X ^ 2 else 0) := by
  unfold fringe
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans ?_) ?_)
  · rw [Nat.card_Ico,Nat.card_Ico]
    have := h.hp
    omega
  · split
    · rw [Nat.card_Ico]
      have := h.start_len
      have := h.hlen
      omega
    · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.start_lower (h : x.DecodeSite H) :
    x.A ≤ 2*(x.start H-1) := by
  have hn : x.A ≤ x.stop H := Nat.le_floor
    (x.node_range H ((by decide : 3 ≤ 64).trans h.large) h.hsq (mem_range.mpr h.inside)).1
  have hl := h.hlen
  have he := h.start_len
  have hh : 64 * H x.X ^ 2 ≤ x.A := by
    refine le_trans (Nat.mul_le_mul_right _ (h.large.trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))) ?_
    rw [← pow_add]
    exact h.fourth.trans x.X_le_A
  have hp := pow_pos h.hp 2
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.lower (h : x.DecodeSite H)
    (hn : n ∈ Ico (x.start H) (x.stop H) ∨ n ∈ x.fringe H) : x.A ≤ 2*n := by
  refine h.start_lower.trans (Nat.mul_le_mul_left _ ?_)
  have := h.start_len
  rcases hn with hn|hn
  · exact (Nat.sub_le _ _).trans (mem_Ico.mp hn).1
  simp only [fringe,mem_union] at hn
  rcases hn with (hn|hn)|hn
  · exact (mem_Ico.mp hn).1
  · have := (mem_Ico.mp hn).1
    omega
  split at hn
  · exact (Nat.sub_le _ _).trans (mem_Ico.mp hn).1
  exact False.elim (notMem_empty _ hn)
end
end

                 
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_len_lower (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ x ∈ E396Site.box H X, H x.X ^ 2 ≤ 3 * x.len H := by
  filter_upwards [hH.tendsto.eventually_ge_atTop 3,hH.2] with X h hx x hmem
  obtain ⟨rfl,_,hi⟩ := (E396Site.mem_box H X x).mp hmem
  exact (x.len_bounds H h
    ((Nat.pow_le_pow_right (by omega : 0 < H x.X) (by decide : 2 ≤ 4)).trans hx)
    (mem_range.mpr hi)).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_len_lower
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) :
    ∀ᵐ (V : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (V : Filter E396Site), H x.X ^ 2 ≤ 3 * x.len H :=
  hH.sites.ae_of_box _ hH.sites_len_lower

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_len_atTop
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) :
    ∀ᵐ (V : Ultrafilter E396Site) ∂hH.sites.μ,
      Tendsto (E396Site.len H) (V : Filter E396Site) atTop := by
  filter_upwards [hH.ae_len_lower,hH.sites.ae_level] with V hV hπ
  refine tendsto_atTop.mpr fun n => ?_
  have h : Tendsto (fun x => H x.X) (V : Filter E396Site) atTop := hH.tendsto.comp hπ
  filter_upwards [hV,h.eventually_ge_atTop (3*n)] with x he hh
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (H x.X)
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_x_scant (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) (f : E396Site → ℕ) :
    Tendsto (fun X => (hQ.jumps hH).avg X (fun e => if e.p = f e.x then 1 else 0))
      w.base (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hQ.card_tendsto)
  · exact Eventually.of_forall fun X => sum_nonneg fun e he =>
      mul_nonneg ((hQ.jumps hH).nonneg X e he) (by dsimp only; split <;> norm_num)
  filter_upwards [hQ.grid_many 0,hH.sites_total] with X hq ht
  have hne : (Q X).Nonempty := Finset.card_pos.mp (by simpa using hq)
  rw [hQ.jumps_avg hH]
  have hc : hH.sites.avg X (fun _ => ((Q X).card : ℝ)⁻¹) = ((Q X).card : ℝ)⁻¹ := by
    rw [E396Law.avg,← sum_mul]
    exact (congrArg (· * ((Q X).card : ℝ)⁻¹) ht).trans (one_mul _)
  refine (hH.sites.avg_mono X ?_).trans hc.le
  intro x _
  change (𝔼 i ∈ Q X, 𝔼 _ ∈ Q X, 𝔼 _ : Fin 3, if i = f x then (1:ℝ) else 0) ≤ _
  simp only [Fintype.expect_const,expect_const hne]
  rw [expect_eq_sum_div_card,sum_ite_eq']
  split <;> simp [one_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_generic
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ f : E396Site → ℕ,
      ∀ᶠ e in (V : Filter E396Jump), e.p ≠ f e.x :=
  (hQ.jumps hH).ae_generic E396Jump.p E396Jump.x (hQ.jumps_x_scant hH)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.full_of_loss {V : Ultrafilter E396Jump} {N p q : E396Jump → ℕ}
    (hs : Tendsto (fun e => H e.x.X) (V : Filter E396Jump) atTop)
    (hN : ∀ᶠ e in (V : Filter E396Jump), H e.x.X ^ 2 ≤ 3 * N e)
    (hi : ∀ᶠ e in (V : Filter E396Jump), q e + p e * e.len H ≤ N e)
    (hf : ∀ᶠ e in (V : Filter E396Jump), N e ≤ p e * e.len H + 128 * H e.x.X) :
    Tendsto (fun e => (p e : ℝ) * e.len H / N e) (V : Filter E396Jump) (𝓝 1) := by
  have hh : Tendsto (fun e => (H e.x.X : ℝ)) (V : Filter E396Jump) atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hl : Tendsto (fun e => 1 - 384/(H e.x.X : ℝ)) (V : Filter E396Jump) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (hh.const_div_atTop 384)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hN,hf,hs.eventually_gt_atTop 0] with e h h' hp
    have hr : (0:ℝ) < H e.x.X := by exact_mod_cast hp
    have h₁ : (H e.x.X : ℝ)^2 ≤ 3 * N e := by exact_mod_cast h
    have h₂ : (N e : ℝ) ≤ p e * (e.len H:ℝ) + 128 * H e.x.X := by exact_mod_cast h'
    have h₃ : (0:ℝ) < N e := by linarith [sq_pos_of_pos hr]
    have h₄ : 128*(H e.x.X : ℝ) ≤ 384 / H e.x.X * N e := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      nlinarith
    rw [le_div_iff₀ h₃]
    linarith
  · filter_upwards [hi] with e he
    exact div_le_one_of_le₀ (by exact_mod_cast (Nat.le_add_left _ _).trans he) (by positivity)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_sample_from
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) (x : E396Jump → E396Site) (p q : E396Jump → ℕ)
    (hp : ∀ X, ∀ e ∈ E396Jump.box H Q X, p e ∈ Q X)
    (hg : ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ f : E396Site → ℕ,
      ∀ᶠ e in (V : Filter E396Jump), p e ≠ f (x e))
    (hN : ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ e in (V : Filter E396Jump), H e.x.X ^ 2 ≤ 3 * (x e).len H)
    (hb : ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ e in (V : Filter E396Jump), q e + p e * e.len H ≤ (x e).len H ∧
        (x e).len H ≤ p e * e.len H + 128 * H e.x.X) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∃ s : E396Sample (V.map x) (E396Site.len H) V (E396Jump.len H),
        s.π = x ∧ s.p = p ∧ s.q = q := by
  filter_upwards [hg,hN,hb,(hQ.jumps hH).ae_level,(hQ.jumps hH).ae_box] with V he h ht hπ hmem
  have hs : Tendsto (fun e => H e.x.X) (V : Filter E396Jump) atTop := hH.tendsto.comp hπ
  have hpr : ∀ᶠ e in (V : Filter E396Jump), (p e).Prime := by
    filter_upwards [hmem,hπ.eventually (hQ.grid_bounds 1 zero_lt_one)] with e h₁ h₂
    exact (h₂ _ (hp _ _ h₁)).1
  have hsmall : ∀ k : ℕ, ∀ᶠ e in (V : Filter E396Jump), p e ^ k ≤ (x e).len H := by
    intro k
    filter_upwards [hmem,hπ.eventually (hQ.grid_bounds k zero_lt_one),h,
      hs.eventually_ge_atTop 3] with e h₁ h₂ h₃ h₄
    have hu : p e ^ k ≤ H e.x.X := (h₂ _ (hp _ _ h₁)).2.1
    have hl : 3 * H e.x.X ≤ H e.x.X ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h₄
    omega
  have hf := E396Jump.full_of_loss (N := fun e => (x e).len H) (p := p) (q := q)
    hs h (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)
  exact ⟨E396Sample.of_generic hpr hsmall he (ht.mono fun _ h => h.1) hf,rfl,rfl,rfl⟩
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_edge
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ e in (V : Filter E396Jump),
        E396GridEdge e.x.A (H e.x.X) ((Nat.log 2 e.x.X)^4)
          e.x.i (e.y H).i e.p e.q ((e.u.val:ℤ)-1) := by
  filter_upwards [hQ.ae_jump_core hH,(hQ.jumps hH).ae_of_box _ (hQ.jump_edges hH)]
    with V h hc
  filter_upwards [h,hc] with e he ht
  exact ht he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_bounds
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ e in (V : Filter E396Jump), e.Bounds H := by
  filter_upwards [hQ.ae_jump_core hH,(hQ.jumps hH).ae_of_box _ (hQ.jump_bounds hH)]
    with V h hc
  filter_upwards [h,hc] with e he ht
  exact ht he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_sample_left
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∃ s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H),
        s.π = E396Jump.x ∧ s.p = E396Jump.p ∧ s.q = E396Jump.left H := by
  refine hQ.ae_sample_from hH E396Jump.x E396Jump.p (E396Jump.left H)
    (fun X e he => ((E396Jump.mem_box H Q X e).mp he).2.1)
    (hQ.ae_jump_generic hH) ?_ ?_
  · filter_upwards [hQ.ae_jump_x hH hH.ae_len_lower] with V he
    rw [Ultrafilter.coe_map,eventually_map] at he
    exact he
  exact (hQ.ae_bounds hH).mono fun _ h => h.mono fun _ he => ⟨he.inside_left,he.full_left⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_sample_right
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∃ s : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H),
        s.π = E396Jump.y H ∧ s.p = E396Jump.q ∧ s.q = E396Jump.right H := by
  refine hQ.ae_sample_from hH (E396Jump.y H) E396Jump.q (E396Jump.right H)
    (fun X e he => ((E396Jump.mem_box H Q X e).mp he).2.2) ?_ ?_ ?_
  · filter_upwards [hQ.ae_jump_rev hH (hQ.ae_jump_generic hH)] with V he f
    specialize he f
    rw [Ultrafilter.coe_map,eventually_map] at he
    exact he
  · filter_upwards [hQ.ae_jump_y hH hH.ae_len_lower] with V he
    rw [Ultrafilter.coe_map,eventually_map] at he
    exact he
  exact (hQ.ae_bounds hH).mono fun _ h => h.mono fun _ he => ⟨he.inside_right,he.full_right⟩
end
end

              
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ}
    {U : Ultrafilter E396Site} {V : Ultrafilter E396Jump}
    (s : E396Sample U (E396Site.len H) V (E396Jump.len H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.read_x (e : E396Jump) (H : ℕ → ℕ) (hp : 0 < e.p) (F : w.A) (c : ℝ) (n : ℕ) :
    E396Site.word H F c e.x (e.p*n + e.left H) = E396Jump.word H F c e n := by
  have he : e.x.start H + (e.p*n + e.left H) = e.p*(e.first H+n) := by
    rw [mul_add,e.first_left H hp]
    omega
  have hh : (e.x.start H:ℤ) + (e.p*n + e.left H:ℕ) = e.p*((e.first H:ℤ)+n) := by
    exact_mod_cast he
  rw [E396Site.word,E396Jump.word,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.read_y (e : E396Jump) (H : ℕ → ℕ) (hp : 0 < e.q) (F : w.A) (c : ℝ) (n : ℕ) :
    E396Site.word H F c (e.y H) (e.q*n + e.right H) = E396Jump.word' H F c e n := by
  have he : (e.y H).start H + (e.q*n + e.right H) = e.q*(e.first H+n) := by
    rw [mul_add,e.first_right H hp]
    omega
  have hh : ((e.y H).start H:ℤ) + (e.q*n + e.right H:ℕ) = e.q*((e.first H:ℤ)+n) := by
    exact_mod_cast he
  rw [E396Site.word,E396Jump.word',hh]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.read_left_eq (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p)
    (hq : s.q = E396Jump.left H) (F : w.A) (c : ℝ) :
    s.read (E396Site.word H F c) =ᶠ[(V : Filter E396Jump)] E396Jump.word H F c := by
  filter_upwards [s.prime] with e he
  rw [hp] at he
  funext n
  rw [read,hπ,hp,hq]
  exact e.read_x H he.pos F c n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.read_right_eq (hπ : s.π = E396Jump.y H) (hp : s.p = E396Jump.q)
    (hq : s.q = E396Jump.right H) (F : w.A) (c : ℝ) :
    s.read (E396Site.word H F c) =ᶠ[(V : Filter E396Jump)] E396Jump.word' H F c := by
  filter_upwards [s.prime] with e he
  rw [hp] at he
  funext n
  rw [read,hπ,hp,hq]
  exact e.read_y H he.pos F c n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.read_left (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p)
    (hq : s.q = E396Jump.left H) (F : w.A) (c : ℝ) :
    E396Close V (E396Jump.len H) (s.read (E396Site.word H F c)) (E396Jump.word H F c) := by
  intro ε hε
  filter_upwards [s.read_left_eq hπ hp hq F c] with e he n _
  rw [he,sub_self,abs_zero]
  exact hε.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.read_right (hπ : s.π = E396Jump.y H) (hp : s.p = E396Jump.q)
    (hq : s.q = E396Jump.right H) (F : w.A) (c : ℝ) :
    E396Close V (E396Jump.len H) (s.read (E396Site.word H F c)) (E396Jump.word' H F c) := by
  intro ε hε
  filter_upwards [s.read_right_eq hπ hp hq F c] with e he n _
  rw [he,sub_self,abs_zero]
  exact hε.le
end
end

                       
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {d : ℕ} {r : ℕ → E396Nil.Candidate α d} {f k l : α → ℕ → ℝ}
    {a : ℕ → α → ℕ → ℝ} {v : β → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.congr_eventually_right (N : α → ℕ) (f : α → ℕ → ℝ)
    (h : k =ᶠ[(U : Filter α)] l) :
    E396Distance U N f k = E396Distance U N f l := by
  unfold E396Distance E396Inner limUnder
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [h] with X he
  simp only [Pi.sub_apply,he]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.congr_zero_left (hf : E396Bound U N f) (hk : E396Bound U N k)
    (hl : E396Bound U N l) (h : E396Distance U N f k = 0) :
    E396Distance U N f l = E396Distance U N k l := by
  rw [E396Distance.expand hf hl,E396Distance.expand hk hl,
    E396Inner.congr_distance hf hk hf h,E396Inner.comm _ _ k f,
    E396Inner.congr_distance hf hk hk h,E396Inner.congr_distance hf hk hl h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.strong_sees (b : E396Nil.Candidate α d)
    (hb : b.group.View U N b.path k) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (G : E396Nil ι)
        (g : α → ℝ → ι → ℝ),
      (∀ i,G.w i < d) ∧ G.Strong U N g ∧ (∀ X,G.Seq (g X)) ∧ G.Sees U N g k := by
  obtain ⟨ι,fi,de,G,g,hw,hs,hg,hr⟩ :=
    E396Nil.prepare_strong (U:=U) (N:=N) (d:=d-1)
      (fun i => Nat.le_sub_one_of_lt (b.weight i)) b.seq
  refine ⟨ι,fi,de,G,g,?_,hs,hg,hb.sees.factor hr.factor⟩
  intro i
  have := G.pos i
  have := hw i
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.LocalModels.of_candidates
    (hr : ∀ i, ∃ j, (r j).group.View U N (r j).path (a i))
    (hf : Tendsto (fun i => E396Distance U N f (a i)) atTop (𝓝 0)) :
    E396Nil.LocalModels d U N f := by
  intro ε hε
  obtain ⟨i,hi⟩ := (hf.eventually (gt_mem_nhds hε)).exists
  obtain ⟨j,hj⟩ := hr i
  obtain ⟨ι,fi,de,G,g,hw,hs,hg,hv⟩ := (r j).strong_sees hj
  exact ⟨ι,fi,de,G,g,a i,hw,hs,hg,hv,hi⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.structured_of_candidates (s : E396Sample U N V M)
    (hr : ∀ i, ∃ j, (r j).group.View U N (r j).path (a i))
    (hf : Tendsto (fun i => E396Distance U N f (a i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => E396Distance V M v (s.read (a i))) atTop (𝓝 0)) :
    s.Structured d f v := by
  intro ε hε
  obtain ⟨i,hi,hi'⟩ := ((hf.eventually (gt_mem_nhds hε)).and
    (hv.eventually (gt_mem_nhds hε))).exists
  obtain ⟨j,hj⟩ := hr i
  obtain ⟨ι,fi,de,G,g,hw,hs,hg,hk⟩ := (r j).strong_sees hj
  exact ⟨ι,fi,de,G,g,a i,hw,hs,hg,hk,hi,hi'⟩
end
end

                   
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {d u : ℕ} {F : w.A}
    {Q : ℕ → Finset ℕ} {G : ℕ → w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_small (hH : w.superScale H) (C : ℝ) :
    Tendsto (fun X => C/(H X:ℝ)) w.base (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp hH.tendsto).const_div_atTop C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.NilStable.sites_distance
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hs : w.NilStable d F H R Q G)
    (hF : w.SuperProjection d u H F) (hw : w.harmonic e396_B) (c : ℝ) :
    ∀ᵐ U ∂hF.scale.sites.μ, Tendsto (fun i => E396Distance U (E396Site.len H)
      (E396Site.word H F c) (E396Site.word H (G i) c)) atTop (𝓝 0) := by
  apply hF.scale.sites.ae_distance _ _ _ _ 1 zero_le_one
  · intro i ε hε
    have hc : 80 * w.E ((F-G i)^2) ≤ 1/(2:ℝ)^i := by
      have hh := (hs.close i).le.trans (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num) (n:=i)) (by norm_num : (0:ℝ) ≤ 128)) (by positivity))
      rw [div_right_comm] at hh
      linarith only [hh,show (0:ℝ) ≤ 1/2^i by positivity]
    have he : w.E ((F-G i)^2) < w.E ((F-G i)^2)+ε/160 := lt_add_of_pos_right _ (by positivity)
    change ∀ᶠ X in w.base, _
    filter_upwards [w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
      hF.scale.tendsto.eventually_ge_atTop 64,hF.scale.2,
      (hF.scale.sites_small 14).eventually (gt_mem_nhds (half_pos hε)),
      (hw.limit ((F-G i)^2)).eventually (gt_mem_nhds he)] with X ht hH hX hl hx
    have hp : 0 < H X := by omega
    let f := fun n : ℕ => (F.val X n - (G i).val X n)^2
    have hf (n) : 0 ≤ f n ∧ f n ≤ 1 :=
      mesh_sq_unit (mesh_val_unit hF.unit _ _) (mesh_val_unit (hs.unit i) _ _)
    have h3 := (Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)).trans hX
    have h2 := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)).trans hX
    have hu := (e396_grid_mesh_law ht (by omega : 8 ≤ H X) h2 f (fun n => (hf n).1)).2
    have hx' : lowDigitRAvg X (e396_B X) f < w.E ((F-G i)^2)+ε/160 := by
      simpa only [f,Subalgebra.coe_pow,Subalgebra.coe_sub,Pi.pow_apply,Pi.sub_apply] using hx
    rw [hF.scale.sites_error]
    refine (e396_left_mesh_compare ht hH h3 f hf).2.trans ?_
    linarith only [hu,hx',hl,hc]
  intro i x n
  rw [E396Site.word,E396Site.word,sub_sub_sub_cancel_right]
  exact mesh_abs_unit (mesh_val_unit hF.unit _ _) (mesh_val_unit (hs.unit i) _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.sites_positive
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hF : w.SuperProjection d u H F)
    (hw : w.harmonic e396_B) :
    0 < hF.scale.sites.μ {U | 0 < E396Inner U (E396Site.len H)
      (E396Site.word H F (w.E (w.Y u))) (E396Site.word H F (w.E (w.Y u)))} := by
  obtain ⟨c,hc,he⟩ := hF.grid_mesh_nonzero hw
  let f := E396Site.word H F (w.E (w.Y u))
  let E := fun U => E396Inner U (E396Site.len H) f f
  have hn (U) : 0 ≤ E U := E396Inner.nonneg (hF.word_unit.bound _ _)
  have hi : c/320 ≤ ∫ U, E U ∂hF.scale.sites.μ := by
    refine ge_of_tendsto (hF.scale.sites.tendsto_energy (E396Site.len H) hF.word_unit) ?_
    change ∀ᶠ X in w.base, _
    filter_upwards [w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
      hF.scale.tendsto.eventually_ge_atTop 64,hF.scale.2,
      (hF.scale.sites_small 5).eventually (gt_mem_nhds (half_pos hc)),he] with X ht hH hX hl hx
    have h3 := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 3 ≤ 4)).trans hX
    have hh := (e396_left_mesh_compare ht hH h3 (fun n => (F.val X n-w.E (w.Y u))^2)
      (fun n => mesh_sq_unit (mesh_val_unit hF.unit _ _) (w.mesh_mean_unit u))).1
    rw [hF.scale.sites_energy]
    linarith only [hx,hh,hl]
  by_contra! h
  have ha : ∀ᵐ U ∂hF.scale.sites.μ, E U = 0 := by
    have h0 : ∀ᵐ U ∂hF.scale.sites.μ, ¬ 0 < E U := ae_iff.mpr (by
      simp only [not_not]
      exact nonpos_iff_eq_zero.mp h)
    exact h0.mono fun U hu => le_antisymm (le_of_not_gt hu) (hn U)
  rw [integral_congr_ae ha,integral_zero] at hi
  linarith only [hi,hc]
end
end

                    
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}
    {d u : ℕ} {G : ℕ → w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.word_bound (hF : 0 ≤ F ∧ F ≤ 1) (c : ℝ)
    (V : Ultrafilter E396Jump) (H : ℕ → ℕ) :
    E396Bound V (E396Jump.len H) (E396Jump.word H F c) := by
  refine ⟨1+|c|,by positivity,Eventually.of_forall fun e n _ => ?_⟩
  have hh := E396Window.mesh_val_unit hF e.x.X (e.p*((e.first H:ℤ)+n))
  exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg hh.1).le.trans hh.2) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.word_right_bound (hF : 0 ≤ F ∧ F ≤ 1) (c : ℝ)
    (V : Ultrafilter E396Jump) (H : ℕ → ℕ) :
    E396Bound V (E396Jump.len H) (E396Jump.word' H F c) := by
  refine ⟨1+|c|,by positivity,Eventually.of_forall fun e n _ => ?_⟩
  have hh := E396Window.mesh_val_unit hF e.x.X (e.q*((e.first H:ℤ)+n))
  exact (abs_sub _ _).trans (add_le_add_left ((abs_of_nonneg hh.1).le.trans hh.2) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.jump_word_unit (hf : w.SuperProjection d u H F) :
    E396UnitBound (E396Jump.word H F (w.E (w.Y u))) :=
  fun _ _ => mesh_abs_unit (mesh_val_unit hf.unit _ _) (w.mesh_mean_unit u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.ae_site_models
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (c : ℝ) :
    ∀ᵐ U ∂hf.scale.sites.μ,
      E396Nil.LocalModels d U (E396Site.len H) (E396Site.word H F c) := by
  obtain ⟨r,hr⟩ := hf.scale.site_candidates G hN.nil c
  filter_upwards [hr,hN.sites_distance hf hw c] with U hu he
  exact E396Nil.LocalModels.of_candidates (r:=r) hu he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.ae_jump_structured
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q G) (c : ℝ) :
    ∀ᵐ V ∂(hN.band.jumps hf.scale).μ,
      ∃ (s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H))
        (t : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H)),
        s.π = E396Jump.x ∧ s.p = E396Jump.p ∧ s.q = E396Jump.left H ∧
        t.π = E396Jump.y H ∧ t.p = E396Jump.q ∧ t.q = E396Jump.right H ∧
        s.Structured d (E396Site.word H F c) (E396Jump.word H F c) ∧
        t.Structured d (E396Site.word H F c) (E396Jump.word H F c) := by
  obtain ⟨r,hr⟩ := hf.scale.site_candidates G hN.nil c
  have hh := hr.and (hN.sites_distance hf hw c)
  filter_upwards [hN.band.ae_jump_x hf.scale hh,hN.band.ae_jump_y hf.scale hh,
    hN.band.ae_sample_left hf.scale,hN.band.ae_sample_right hf.scale,
    hf.ae_jump_pair hw hN.band c,hf.ae_jump_cost hw hN c,hf.ae_jump_cost_right hw hN c]
    with V hx hy hs ht he hL hR
  obtain ⟨s,hπ,hp,hq⟩ := hs
  obtain ⟨t,hπ',hp',hq'⟩ := ht
  refine ⟨s,t,hπ,hp,hq,hπ',hp',hq',?_,?_⟩
  · apply s.structured_of_candidates (r:=r) hx.1 hx.2
    exact hL.congr' (Eventually.of_forall fun i =>
      (E396Distance.congr_eventually_right _ _ (s.read_left_eq hπ hp hq (G i) c)).symm)
  · apply t.structured_of_candidates (r:=r) hy.1 hy.2
    apply hR.congr'
    exact Eventually.of_forall fun i => ((E396Distance.congr_eventually_right _ _
      (t.read_right_eq hπ' hp' hq' (G i) c)).trans (E396Distance.congr_zero_left
        (E396Jump.word_bound hf.unit c V H) (E396Jump.word_right_bound hf.unit c V H)
        (E396Jump.word_right_bound (hN.unit i) c V H) he)).symm
end
end

                
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MixedTime (p q M N : ℕ) : C(E396Unit,E396Unit) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (((p:ℝ)*(M*t)+q)/N),
    continuous_projIcc.comp (by fun_prop)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MixedTime_val {p q M N : ℕ} (h : q+p*M ≤ N) (hn : 0 < N) (t : E396Unit) :
    (e396MixedTime p q M N t : ℝ) = ((p:ℝ)*(M*t)+q)/N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : (p:ℝ)*M+q ≤ N := by rw [add_comm]; exact_mod_cast h
  have ht : 0 ≤ (t:ℝ) := t.property.1
  have hu : ((p:ℝ)*(M*t)+q)/N ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr
      ((add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2) (Nat.cast_nonneg _)) _).trans hh)⟩
  change (Set.projIcc 0 1 zero_le_one (((p:ℝ)*(M*t)+q)/N) : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MixedTime_dist {p q M N : ℕ} (h : q+p*M ≤ N) (hn : 0 < N) (t : E396Unit) :
    dist (e396MixedTime p q M N t) t ≤ 1 - (p:ℝ)*M/N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hq : (q:ℝ)+p*M ≤ N := by exact_mod_cast h
  have hq' : (q:ℝ)/N ≤ 1 - (p:ℝ)*M/N := by
    rw [le_sub_iff_add_le,← add_div,div_le_one hn']
    exact hq
  have hh : 0 ≤ 1 - (p:ℝ)*M/N := le_trans (by positivity) hq'
  rw [Subtype.dist_eq,Real.dist_eq,e396MixedTime_val h hn,add_div,← mul_assoc,
    mul_div_right_comm,abs_le]
  constructor
  · nlinarith only [mul_nonneg hh (sub_nonneg.mpr t.property.2), show 0 ≤ (q:ℝ)/N by positivity]
  · nlinarith only [mul_nonneg hh t.property.1,hq']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MixedTime_diag {p q M N n : ℕ} (hn : n < M) :
    e396MixedTime p q M N (e396_unitPoint n M) = e396_unitPoint (p*n+q) N := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  change Set.projIcc 0 1 zero_le_one (((p:ℝ)*(M*(e396_unitPoint n M:ℝ))+q)/N) = _
  rw [e396_unitPoint_val hn,mul_div_cancel₀ _ hm,e396_unitPoint,Nat.cast_add,Nat.cast_mul]

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    (s : E396Sample U N V M) {ι : Type} {G : E396Nil ι}
    {h v : α → ℝ → ι → ℝ} {F : α → ℕ → C(E396Unit,ℝ)}

                                                                  
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.mixedRead (F : α → ℕ → C(E396Unit,ℝ)) (Y : β) (i : ℕ) : C(E396Unit,ℝ) :=
  (F (s.π Y) (s.p Y*i+s.q Y)).comp (e396MixedTime (s.p Y) (s.q Y) (M Y) (N (s.π Y)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.mixedPath (h : α → ℝ → ι → ℝ) (Y : β) (t : ℝ) :=
  h (s.π Y) (((s.p Y:ℝ)*(M Y*t)+s.q Y)/N (s.π Y))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.mixedSeq (hh : ∀ X, G.Seq (h X)) (Y : β) :
    G.Seq (s.mixedPath h Y) := by
  have he : s.mixedPath h Y = fun t =>
      h (s.π Y) (((s.p Y:ℝ)*M Y/N (s.π Y))*t + s.q Y/N (s.π Y)) := by
    funext t
    rw [mixedPath,add_div,← mul_assoc,mul_div_right_comm]
  rw [he]
  exact (hh _).reparam _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.mixedClose :
    E396Close V M (e396MixedRead M (s.mixedRead F)) (s.read (e396MixedRead N F)) := by
  intro ε hε
  refine Eventually.of_forall fun Y i hi => ?_
  simp only [mixedRead,e396MixedRead,read,ContinuousMap.comp_apply,e396MixedTime_diag hi,
    sub_self,abs_zero,hε.le]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.mixedView [Fintype ι] (hf : G.MixedView U h v F) :
    G.MixedView V (s.mixedPath h) (s.path v) (s.mixedRead F) := by
  obtain ⟨d,hd,p,hp⟩ := hf
  obtain ⟨σ,hσ⟩ := s.perm _ p.pos
  refine ⟨d,hd,p.permute σ,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := p.time _ (half_pos hε)
  filter_upwards [s.base.eventually (hp _ (half_pos hε)),s.inside,hσ,
    (s.original.comp s.base).eventually_gt_atTop 0,
    s.full.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hδ))] with Y he hi hσ hn h i t
  let T := e396MixedTime (s.p Y) (s.q Y) (M Y) (N (s.π Y))
  have ht : dist (T t) t < δ := (e396MixedTime_dist hi hn t).trans_lt (sub_lt_comm.mp h)
  have he' := he (s.p Y*i+s.q Y) (T t)
  rw [hσ,Nat.cast_add,Nat.cast_mul,show (T t:ℝ) = _ from e396MixedTime_val hi hn t] at he'
  exact (abs_sub_le _ _ _).trans ((add_le_add he' (hu _ _ ht _ _)).trans_eq (add_halves ε))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.mixedPeriod {D : α → ℕ}
    (hp : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X)) :
    ∀ᶠ Y in (V : Filter β), G.Period (s.path v Y) (D (s.π Y)) := by
  filter_upwards [s.base.eventually hp] with Y hY
  unfold path
  simpa only [Int.cast_natCast] using hY.affine (s.p Y) (s.q Y)
end
end

                    
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {A H n i X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_span_range (hH : 64 ≤ H) (hA : H^2 ≤ A)
    (hi : i ∈ e396_grid_nodes A H) (hn : n ∈ e396_left_span A H i) :
    (n:ℝ) ≤ e396_grid_node A H i ∧ e396_grid_node A H i ≤ n + (H:ℝ)^2 := by
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  have hp := (Nat.cast_nonneg (α:=ℝ) A).trans
    (e396_grid_node_range (by omega : 0 < H) ha (mem_range.mp hi).le).1
  refine ⟨(Nat.cast_le.mpr (mem_Ico.mp hn).2.le).trans (Nat.floor_le hp),?_⟩
  linarith only [(abs_le.mp (e396_left_span_near hH hA hi hn)).1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_count (hH : 64 ≤ H) (hA : H^2 ≤ A) (n : ℕ) :
    (e396_left_cover A H n).card ≤ 2*H+1 := by
  have hp : 0 < H := by omega
  have ha := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hA
  let S := e396_left_cover A H n
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    have hi : i ∈ S := min'_mem _ _
    have hl := (e396_left_span_range hH hA (mem_filter.mp hi).1 (mem_filter.mp hi).2).1
    have hu : S ⊆ Icc i (i+2*H) := by
      intro j hj
      have h := min'_le S j hj
      obtain ⟨hj',hr⟩ := mem_filter.mp hj
      have he := (e396_left_span_range hH hA hj' hr).2
      have hle := (e396_grid_node_diff hp ha h (mem_range.mp hj').le).1
      have hH' : 0 < (H:ℝ) := by exact_mod_cast hp
      have hj'' : (j:ℝ) ≤ i+2*H := by
        apply le_of_mul_le_mul_right _ hH'
        linarith only [hle,he,hl]
      exact mem_Icc.mpr ⟨h,by exact_mod_cast hj''⟩
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_blocks (hH : 64 ≤ H) (hX : H^2 ≤ X) (n t : ℕ) :
    ((range t).filter fun b => (e396_left_cover (X*2^b) H n).Nonempty).card ≤ 2 := by
  have hp : 0 < H := by omega
  have hX' : 0 < X := (pow_pos hp _).trans_le hX
  let T := (range t).filter fun b => (e396_left_cover (X*2^b) H n).Nonempty
  have hc (b) (hb : b ∈ T) : X*2^b ≤ n + H^2 ∧ n ≤ 2*(X*2^b) := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hb).2
    obtain ⟨hi',hn⟩ := mem_filter.mp hi
    have ha := hX.trans (Nat.le_mul_of_pos_right X (by positivity : 0 < (2:ℕ)^b))
    have ht := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans ha
    obtain ⟨hl,hu⟩ := e396_grid_node_range hp ht (mem_range.mp hi').le
    obtain ⟨h1,h2⟩ := e396_left_span_range hH ha hi' hn
    exact ⟨by exact_mod_cast hl.trans h2,by exact_mod_cast h1.trans hu⟩
  by_cases hs : T.Nonempty
  · let b := T.min' hs
    have hb : b ∈ T := min'_mem _ _
    have ht := hX.trans (Nat.le_mul_of_pos_right X (by positivity : 0 < (2:ℕ)^b))
    have hu : T ⊆ Icc b (b+1) := by
      intro j hj
      refine mem_Icc.mpr ⟨min'_le _ _ hj,?_⟩
      by_contra! h
      have hh : X*2^b*4 ≤ X*2^j := by
        calc
          _ = X*2^(b+2) := by rw [pow_add]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      have := (hc b hb).2
      have := (hc j hj).1
      have : 0 < X*2^b := by positivity
      omega
    exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)
  change T.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs]
  simp
end
end

               
section
open Function Finset Filter TopologicalSpace
open scoped BigOperators Classical
noncomputable section

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.model (p : G.Plot) (hd : 2 ≤ d) (hw : ∀ i, G.w i < d) :
    ∃ M : E396Nil.Model d, ∀ m : ℕ, ∀ g, G.Seq g →
      ∃ h : M.Path, ∀ n : ℕ, n < m → E396Nil.clip (p.eval m g n) = M.eval h n := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let A := E396Nil.clockPair
  let ρ (z : E396Unit × ZMod p.D × G.Space) := (e396_clock_label (z.1,z.2.1),z.2.2)
  have hc : Continuous ρ :=
    (e396_clock_label_continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
  have hj : Injective ρ := by
    rintro ⟨t,r,x⟩ ⟨s,a,y⟩ h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e396_clock_label_injective e)
    cases f
    rfl
  have := G.instT2
  have := G.instCompact
  have := A.instT2
  have := A.instCompact
  obtain ⟨q,hq⟩ := p.obs.exists_extension' (hc.isClosedEmbedding hj)
  let F (z : (A.prod G).Space) := E396Nil.clip (q (A.prodFst G z,A.prodSnd G z))
  have hF : Continuous F := continuous_const.max (continuous_const.min
    (q.continuous.comp ((A.continuous_prodFst G).prodMk (A.continuous_prodSnd G))))
  let M : E396Nil.Model d :=
    { ι := Bool ⊕ ι
      G := A.prod G
      weight := E396Nil.prod_weight (fun _ => hd) hw
      F := F
      cont := hF
      bound := fun _ => E396Nil.clip_bound _ }
  refine ⟨M,?_⟩
  intro m g hg
  refine ⟨⟨_,(e396_clock_seq m p.D).prod hg⟩,?_⟩
  intro n hn
  change E396Nil.clip (p.obs (e396_unitPoint n m,(n : ZMod p.D),G.proj (g n))) =
    E396Nil.clip (q (A.proj (e396_clock m p.D (n:ℤ)),G.proj (g (n:ℤ))))
  simp only [Int.cast_natCast]
  rw [← e396_clock_label_eval hn]
  exact congrArg E396Nil.clip (congrFun hq (e396_unitPoint n m,(n : ZMod p.D),G.proj (g n))).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.model_trial {α : Type} (c : E396Nil.Candidate α d)
    (N : α → ℕ) (j : ℕ) (hd : 2 ≤ d) :
    ∃ M : E396Nil.Model d, ∃ p : α → M.Path, ∀ X n, n < N X →
      c.group.trial N c.path j X n = M.eval (p X) n := by
  let s := j.unpair.1 + 1
  let a := (c.group.rescale s).plotSeq j.unpair.2
  have hw : ∀ i,(c.group.rescale s).w i < d := by rw [c.group.rescale_weight]; exact c.weight
  obtain ⟨M,hM⟩ := a.model hd hw
  choose p hp using fun X => hM (N X) _ ((c.seq X).rescale s)
  exact ⟨M,p,hp⟩

end
end

              
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.fullBlock (H : ℕ → ℕ) (x : E396Site) (b : ℕ) :=
  x.start H ≤ b * H x.X ∧ (b+1) * H x.X ≤ x.stop H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.trim (H : ℕ → ℕ) (z : E396Site → ℕ → ℝ) (x : E396Site) (n : ℕ) :=
  if x.fullBlock H ((x.start H + n) / H x.X) then z x n else 0

variable {w : E396Window} {H : ℕ → ℕ} {u z : E396Site → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.trim_unit (hz : E396UnitBound z) (H : ℕ → ℕ) :
    E396UnitBound (E396Site.trim H z) := by
  intro x n
  unfold trim
  split
  · exact hz x n
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.fullBlock_inner (x : E396Site) (hp : 0 < H x.X)
    (hl : x.start H + x.len H = x.stop H) {n : ℕ}
    (h₁ : H x.X ≤ n) (h₂ : n + H x.X ≤ x.len H) :
    x.fullBlock H ((x.start H+n)/H x.X) := by
  have ha := Nat.div_mul_le_self (x.start H+n) (H x.X)
  have hb := Nat.lt_mul_div_succ (x.start H+n) hp
  rw [Nat.mul_comm,add_mul,one_mul] at hb
  unfold fullBlock
  rw [add_mul,one_mul]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.trim_bound (x : E396Site) (hp : 0 < H x.X)
    (hl : x.start H + x.len H = x.stop H) (hN : H x.X ^ 2 ≤ 3*x.len H)
    (hu : E396UnitBound u) (hz : E396UnitBound z) :
    |𝔼 n ∈ range (x.len H), u x n * (z - E396Site.trim H z) x n| ≤ 6/(H x.X:ℝ) := by
  let S := (range (x.len H)).filter fun n => ¬x.fullBlock H ((x.start H+n)/H x.X)
  have hs : S ⊆ range (H x.X) ∪ Ico (x.len H - H x.X) (x.len H) := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    rw [mem_range] at hn
    rw [mem_union,mem_range,mem_Ico]
    by_cases h₁ : n < H x.X
    · exact Or.inl h₁
    exact Or.inr ⟨le_of_not_gt (fun h => hb (x.fullBlock_inner hp hl (by omega) (by omega))),hn⟩
  have hc : S.card ≤ 2*H x.X := (card_le_card hs).trans
    (Finset.card_union_le _ _ |>.trans (by rw [card_range,Nat.card_Ico]; omega))
  have he : |∑ n ∈ range (x.len H), u x n * (z - E396Site.trim H z) x n| ≤ S.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : (S.card:ℝ) = ∑ n ∈ range (x.len H),
        if ¬x.fullBlock H ((x.start H+n)/H x.X) then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [h]
    refine sum_le_sum fun n _ => ?_
    by_cases hn : x.fullBlock H ((x.start H+n)/H x.X)
    · simp [hn,trim]
    simpa [hn,trim,abs_mul] using mul_le_mul (hu x n) (hz x n) (abs_nonneg _) zero_le_one
  have hn : 0 < x.len H := by have := pow_pos hp 2; omega
  rw [expect_eq_sum_div_card,card_range,abs_div,Nat.abs_cast]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : S.card * H x.X ≤ 6*x.len H := (Nat.mul_le_mul_right _ hc).trans
    (by linarith only [hN])
  exact_mod_cast he'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_trim_inner
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H)
    (hu : E396UnitBound u) (hz : E396UnitBound z) :
    ∀ᵐ U ∂hH.sites.μ, E396Inner U (E396Site.len H) u (E396Site.trim H z) =
      E396Inner U (E396Site.len H) u z := by
  filter_upwards [hH.ae_core,hH.sites.ae_level] with U hc he
  have ht : Tendsto (fun x => H x.X) (U : Filter E396Site) atTop := hH.tendsto.comp he
  have hb := (E396Site.trim_unit hz H).bound U (E396Site.len H)
  have bu := hu.bound U (E396Site.len H)
  have bz := hz.bound U (E396Site.len H)
  rw [eq_comm,← sub_eq_zero,← E396Inner.sub_right bu bz hb]
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  have hd : Tendsto (fun x : E396Site => 6 / (H x.X:ℝ)) (U : Filter E396Site) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  refine le_of_tendsto_of_tendsto (E396Inner.tendsto bu (bz.sub hb)).abs hd ?_
  filter_upwards [hc,he.eventually hH.2,ht.eventually_ge_atTop 3] with x hx hX hp
  have hi := e396_grid_core_sub _ _ _ hx
  have h2 : H x.X ^ 2 ≤ x.X := (Nat.pow_le_pow_right (by omega : 0 < H x.X)
    (by decide : 2 ≤ 4)).trans hX
  exact x.trim_bound (by omega) (x.start_len H hp h2 hi) (x.len_bounds H hp h2 hi).1 hu hz

end
end

                  
section
open Filter Finset
noncomputable section

variable {n s k X : ℕ} (G : E396Nil (Fin n)) {H : ℕ → ℕ}
    {e : E396Jump} {x y : E396JetIdx G.w → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetLimit (s k : ℕ) := e396JetLeftSize k (G.jetBound s k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetThreshold (s k : ℕ) :=
  (G.jetAlphabet s).jetCut k (G.jetLimit s k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.unitCoord (H : ℕ → ℕ) (e : E396Jump) (t : ℝ) :=
  (t - ((⌊e.x.node H⌋:ℝ)-(H e.x.X:ℝ)^2))/(H e.x.X:ℝ)^2

                                                                
                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetStep (l k : ℕ) (H : ℕ → ℕ) (e : E396Jump)
    (x y : E396JetIdx G.w → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (z : E396JetIdx G.w → ℝ) : Prop :=
  (∃ i : G.jetTags l, f = (G.jetAlphabet l).Φ i) ∧
  (∀ a : ℤ, ∀ i, e396_clear (G.jetDen l) (e396_jet_curve G.w z a i)) ∧
  ∃ b : E396JetIdx G.w → ℝ, (∀ j, |b j| ≤ G.jetLimit l k) ∧
    ∀ t : ℝ, e396_jet_curve G.w x (e.p*t) =
      G.mul (e396_jet_curve G.w b (e.unitCoord H (e.p*t)))
        (G.mul (f (e396_jet_curve G.w y (e.q*t))) (e396_jet_curve G.w z t))

variable {G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetEdge.tight (h : G.jetEdge s H e x y)
    (hr : e.Room H) (hw : ∀ i, G.w i ≤ k)
    (hX : G.jetThreshold s k ≤ X) (hH : 0 < H e.x.X)
    (ho : |(⌊e.x.node H⌋:ℝ)| ≤ 2*(X:ℝ)^2)
    (hp : e.p ≤ X^2) (hq : e.q ≤ X^2) (hp' : 0 < e.p)
    (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    ∃ j : G.jetTags s, ∃ z, E396JetHeight G.w (e396JetIntDen (G.jetDen s) k) (X^3) z ∧
      ∀ l, G.jetEdge l H e x y → G.jetStep l k H e x y ((G.jetAlphabet s).Φ j) z := by
  obtain ⟨r,hh,ε,γ,hε,hγ,he,hz,ht⟩ := h.least
  let j : G.jetTags s := some (⟨r,hh s h⟩,false)
  let m := (e.first H:ℤ)
  have ht' (t : ℝ) : e396_jet_curve G.w x (e.p*(m+t)) = G.mul (ε t)
      (G.mul ((G.jetAlphabet s).Φ j (e396_jet_curve G.w y (e.q*(m+t)))) (γ t)) := by
    unfold m
    rw [Int.cast_natCast]
    exact (ht t).trans (G.assoc _ _ _)
  have hC (l : ℕ) (hl : G.jetEdge l H e x y) (t : ℝ)
      (hu : |t| ≤ (6*(k:ℝ)+18)*e.len H) (i : Fin n) : |ε t i| ≤ G.jetBound l k :=
    r.control (hh _ hl) hε he hu i
  have hD (l : ℕ) (hl : G.jetEdge l H e x y) (a : ℤ) (i : Fin n) :
      e396_clear (G.jetDen l) (γ a i) := (hz i a).mono (r.dvd_den (hh _ hl) i)
  obtain ⟨_,z,_,hz',hv,_⟩ := (G.jetAlphabet s).pairJet j hw hX hH ho hp hq hp'
    hr.large hr.half hr.first hx hy hε (hC s h) hγ (G.jetDen_pos _) (hD s h) ht'
  refine ⟨j,z,hz',?_⟩
  intro l hl
  refine ⟨⟨some (⟨r,hh l hl⟩,false),rfl⟩,?_,?_⟩
  · intro a i
    rw [hv,← Int.cast_sub]
    exact hD l hl _ _
  obtain ⟨b,hb,hb'⟩ := hε.jet_left hw hp' hH hr.large hr.half hr.first (hC l hl)
  refine ⟨b,hb,?_⟩
  intro t
  rw [E396Jump.unitCoord,hb',hv]
  simpa only [add_sub_cancel] using ht' (t-(m:ℝ))
end
end

                  
section
open Filter Finset
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396MeshLabel (Q : Finset ℕ) := E396LiftLabel Q (Fin 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MeshRev {Q : Finset ℕ} (a : E396MeshLabel Q) : E396MeshLabel Q :=
  (a.2.1,a.1,Fin.rev a.2.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MeshRev_rev {Q : Finset ℕ} (a : E396MeshLabel Q) :
    e396MeshRev (e396MeshRev a) = a := by
  simp only [e396MeshRev,Fin.rev_rev]

                                                                     
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396JetMesh {n : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (Q : Finset ℕ) (s c X j : ℕ) (V : Type) where
  node : V → ℕ
  port : V → Fin c
  inside : ∀ x, node x ∈ e396_grid_nodes (X*2^j) (H X)
  inj : ∀ x y, node x = node y → port x = port y → x = y
  g : V → E396JetIdx G.w → ℝ
  small : ∀ x i, |g x i| ≤ 1

variable {V : Type} {n s c X j : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {Q : Finset ℕ} (M : E396JetMesh G H Q s c X j V)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.site (x : V) : E396Site := ⟨X,j,M.node x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.jump (x : V) (a : E396MeshLabel Q) : E396Jump :=
  ⟨M.site x,a.1,a.2.1,a.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.test (x : V) (a : E396MeshLabel Q) (y : V) : Prop :=
  M.site y = (M.jump x a).y H ∧ G.jetEdge s H (M.jump x a) (M.g x) (M.g y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.link (x : V) (a : E396MeshLabel Q) (y : V) : Prop :=
  (M.jump x a).Room H ∧ M.test x a y ∧ ∀ z, M.test x a z → z = y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.mutual (x : V) (a : E396MeshLabel Q) (y : V) : Prop :=
  M.link x a y ∧ M.link y (e396MeshRev a) x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.symm {x y : V} {a : E396MeshLabel Q} (h : M.mutual x a y) :
    M.mutual y (e396MeshRev a) x := ⟨h.2,by rw [e396MeshRev_rev]; exact h.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.unique {x y z : V} {a : E396MeshLabel Q}
    (h : M.mutual x a y) (h' : M.mutual x a z) : z = y := h.1.2.2 z h'.1.2.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.step (x : V) (a : E396MeshLabel Q) : V := by
  classical
  exact if h : ∃ y, M.mutual x a y then h.choose else x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.step_eq {x y : V} {a : E396MeshLabel Q} (h : M.mutual x a y) :
    M.step x a = y := by
  have he : ∃ z, M.mutual x a z := ⟨y,h⟩
  rw [step,dite_eq_left he]
  exact M.unique h he.choose_spec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.W : E396LiftGraph V (E396MeshLabel Q) where
  step := M.step
  ok x a := ∃ y, M.mutual x a y
  rev := e396MeshRev
  invol := e396MeshRev_rev
  back := by
    rintro x a ⟨y,h⟩
    rw [M.step_eq h]
    exact ⟨⟨x,M.symm h⟩,M.step_eq (M.symm h)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.edge {x : V} {a : E396MeshLabel Q} (ha : M.W.ok x a) :
    M.link x a (M.W.step x a) := by
  obtain ⟨y,hy⟩ := ha
  change M.link x a (M.step x a)
  rw [M.step_eq hy]
  exact hy.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.reverse {x : V} {a : E396MeshLabel Q} (ha : M.W.ok x a) :
    M.jump (M.W.step x a) (M.W.rev a) = (M.jump x a).rev H := by
  rw [jump,(M.edge ha).2.1.1]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.grid (hH : 0 < H X) (hX : H X ≤ X*2^j) :
    M.W.Grid Subtype.val c (X*2^j) (H X) where
  pos := hH
  top := hX
  node := M.node
  port := M.port
  inside := M.inside
  inj := M.inj
  jump := by
    intro x a ha
    refine ⟨(a.2.2.val:ℤ)-1,?_,?_⟩
    · have := a.2.2.isLt
      rw [abs_le]
      omega
    obtain ⟨hr,⟨hy,_⟩,_⟩ := M.edge ha
    have hh := hr.jump
    rw [← hy] at hh
    exact hh
end
end

                    
section
open Filter Finset
noncomputable section

variable {V : Type} {n s c X j k R N a : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {Q : Finset ℕ} {η δ : ℝ} (M : E396JetMesh G H Q s c X j V)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396JetMesh.Data (k R : ℕ) :=
  E396Nil.RJGraph (G.jetAlphabet s) M.W k R (e396JetIntDen (G.jetDen s) k) (X^3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396JetMesh.TightStep (B : M.Data k R) : Prop :=
  ∀ x a, M.W.ok x a → ∀ l, G.jetEdge l H (M.jump x a) (M.g x) (M.g (M.W.step x a)) →
    G.jetStep l k H (M.jump x a) (M.g x) (M.g (M.W.step x a))
      ((G.jetAlphabet s).Φ (B.j x a)) (B.γ x a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.data (ho : Monotone G.w) (hw : ∀ i, G.w i ≤ k)
    (hx : G.jetThreshold s k ≤ X) (hH : 0 < H X) (hX : H X ≤ X*2^j)
    (hY : X*2^j ≤ X^2) (hR : 0 < R) (hR' : 2*R ≤ X^2)
    (hQ : ∀ p ∈ Q, p.Prime ∧ R ≤ p ∧ p ≤ 2*R) :
    ∃ B : M.Data k R, B.label = Subtype.val ∧ M.TightStep B ∧
      ∃ L : M.W.Grid B.label c (X*2^j) (H X), B.GridStep L M.g (G.jetLimit s k) := by
  classical
  let L := M.grid hH hX
  have hh (x : V) (a : E396MeshLabel Q) (ha : M.W.ok x a) :=
    (M.edge ha).2.1.2.tight (M.edge ha).1 hw hx hH (L.osize hY x)
      ((hQ _ a.1.property).2.2.trans hR') ((hQ _ a.2.1.property).2.2.trans hR')
      (hQ _ a.1.property).1.pos (M.small x) (M.small _)
  choose! tag z hz he using hh
  have hp := (G.jetAlphabet s).jetCut_pos k (e396JetLeftSize_pos k (G.jetBound s k))
  let B : M.Data k R :=
    ⟨ho,hw,Subtype.val,Subtype.val_injective,fun p => (hQ _ p.property).1,
      fun p => (hQ _ p.property).2.1,fun p => (hQ _ p.property).2.2,hR,
      e396JetIntDen_pos (G.jetDen_pos _) k,pow_pos (hp.trans_le hx) _,tag,z,hz⟩
  refine ⟨B,rfl,he,L,?_⟩
  intro x a ha
  obtain ⟨b,hb,ht⟩ := (he x a ha s (M.edge ha).2.1.2).2.2
  refine ⟨b,hb,?_⟩
  intro t
  unfold E396LiftGraph.Grid.unitCoord E396LiftGraph.Grid.origin
  push_cast
  exact ht t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetStage (G : E396Nil (Fin n)) (k s X R : ℕ) (H : ℕ → ℕ)
    (Q : Finset ℕ) (c N a : ℕ) (η δ : ℝ) : Prop :=
  ∀ j, j < Nat.sqrt (Nat.log 2 X) →
  ∀ {V : Type} [Fintype V] (M : E396JetMesh G H Q s c X j V),
    M.W.missing ≤ η * Fintype.card V →
    ∃ B : M.Data k R, B.label = Subtype.val ∧ M.TightStep B ∧
      Nonempty (B.Correction X (G.rjExponent 3 k) N a δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_stage {w : E396Window} {F : w.A}
    {R : ℕ → ℕ} {Q : ℕ → Finset ℕ} (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) (hslow : w.slowScale H) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n k : ℕ} (G : E396Nil (Fin n)), Monotone G.w →
      (∀ i, G.w i ≤ k) → ∀ s c N a, 0 < N → 0 < a →
      ∀ᶠ X in w.base, G.jetStage k s X (R X) H (Q X) c N a η δ := by
  obtain ⟨η,hη,hstage⟩ := hQ.rjet hH hslow hδ
  refine ⟨η,hη,?_⟩
  intro n k G ho hw s c N a hN ha
  filter_upwards [hstage (G.jetAlphabet s) hw (e396JetIntDen (G.jetDen s) k) 3
      (G.jetLimit s k) c N a hN ha,hQ.lift_growth 1,hH.2,
    w.cofinal (e396_B_factor_pow_le 1 1),w.cofinal (eventually_ge_atTop (G.jetThreshold s k))]
    with X hs hg hh hb hx
  obtain ⟨_,hz,hm,_,_,_,hm',hπ⟩ := hg
  rw [pow_one] at hm hm'
  rw [pow_one,one_mul] at hb
  have hm₀ : 2 ≤ R X := hz.trans hm
  have hh₀ := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hh
  have hmx : R X ≤ X := hm'.trans hh₀
  have hh' : 2*R X ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul (hm₀.trans hmx) hmx
  intro j hj V _ M hmiss
  have hY : X*2^j ≤ X^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left X ((Nat.pow_le_pow_right (by decide) hj.le).trans hb)
  obtain ⟨B,hb,ht,L,hstep⟩ := M.data ho hw hx (by omega)
    (hh₀.trans (Nat.le_mul_of_pos_right _ (by positivity))) hY (by omega) hh' hπ
  exact ⟨B,hb,ht,hs j hj V (Fin 3) M.W B L M.g hb (fun _ => rfl) hmiss hstep⟩
end
end

                   
section
open Filter Finset
noncomputable section

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.JetCorrection {n : ℕ} (G : E396Nil (Fin n)) where
  d : E396JetIdx G.w → ℝ
  period : ℕ

variable {n X m N a k l : ℕ} {G : E396Nil (Fin n)} (A : G.JetCorrection)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.h (x : E396JetIdx G.w → ℝ) (t : ℝ) :=
  G.mul (e396_jet_curve G.w x t) (e396_jet_curve G.w A.d t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.v (r : ℝ) := G.inv (e396_jet_curve G.w A.d r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.mixed (x : E396JetIdx G.w → ℝ) (t r : ℝ) :=
  G.mul (A.h x t) (A.v r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.diagonal (x : E396JetIdx G.w → ℝ) (t : ℝ) :
    A.mixed x t t = e396_jet_curve G.w x t := by
  rw [mixed,h,v,G.mul_inv_right]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.JetCorrection.Valid (X m N a : ℕ) : Prop where
  zero : e396_jet_curve G.w A.d 0 = 0
  height : ∀ j, |A.d j| ≤ ((X^m:ℕ):ℝ)
  den : ∀ j, e396_clear A.period (A.d j)
  pos : 0 < A.period
  multiple : N ∣ A.period
  size : A.period^a ≤ X
  proj : ∀ D, G.rescaleDegree D ∣ N →
    (G.rescale D).Period (fun t => (G.rescaleCover D).F.symm (A.v t)) A.period

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.Along (B : G.JetCorrection) (k l : ℕ)
    (H : ℕ → ℕ) (e : E396Jump) (x y : E396JetIdx G.w → ℝ) : Prop :=
  A.period = B.period ∧ Nat.Coprime (e.p*e.q) A.period ∧
  ∃ (i : G.jetTags l) (b z : E396JetIdx G.w → ℝ), (∀ j, |b j| ≤ G.jetLimit l k) ∧
    (∀ a : ℤ, ∀ j, e396_clear (G.jetDen l) (e396_jet_curve G.w z a j)) ∧
    ∀ t r : ℝ, A.mixed x (e.p*t) (e.p*r) =
      G.mul (e396_jet_curve G.w b (e.unitCoord H (e.p*t)))
        (G.mul ((G.jetAlphabet l).Φ i (B.mixed y (e.q*t) (e.q*r)))
          (e396_jet_curve G.w z r))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetDefault (G : E396Nil (Fin n)) (N : ℕ) : G.JetCorrection := ⟨0,N⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetDefault_valid (G : E396Nil (Fin n)) (hN : 0 < N) (ha : N^a ≤ X) (m : ℕ) :
    (G.jetDefault N).Valid X m N a := by
  refine ⟨e396_rjet_curve_zero _ _,?_,fun _ => e396_clear.zero _,hN,dvd_rfl,ha,?_⟩
  · intro j
    simp only [jetDefault,Pi.zero_apply,abs_zero]
    positivity
  intro D _ r
  simp only [JetCorrection.v,jetDefault,e396_rjet_curve_zero]

variable {V : Type} [Fintype V] {s c j R : ℕ} {H : ℕ → ℕ} {Q : Finset ℕ}
    {M : E396JetMesh G H Q s c X j V} {B : M.Data k R} {δ : ℝ}
    (C : B.Correction X m N a δ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.RJGraph.Correction.choice (x : V) : G.JetCorrection := ⟨C.d x,C.period x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.choice_valid (x : V) : (C.choice x).Valid X m N a :=
  ⟨C.zero x,C.height x,C.den x,C.pos x,C.multiple x,C.size x,fun _ h => C.v_project h x⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.RJGraph.Correction.choice_along (hb : B.label = Subtype.val)
    (ht : M.TightStep B) {x : V} {u : E396MeshLabel Q} (hu : (x,u) ∈ C.edges)
    (he : G.jetEdge l H (M.jump x u) (M.g x) (M.g (M.W.step x u))) :
    (C.choice x).Along (C.choice (M.W.step x u)) k l H
      (M.jump x u) (M.g x) (M.g (M.W.step x u)) := by
  obtain ⟨hs,hc⟩ := C.same x u hu
  rw [hb] at hc
  obtain ⟨⟨i,hi⟩,hz,b,hh,h⟩ := ht x u (C.ends x u hu).2.1 l he
  refine ⟨hs,hc,i,b,B.γ x u,hh,hz,?_⟩
  intro t r
  have hm := C.mixed_step M.g hu t r
  rw [hb,hi] at hm
  rw [hi] at h
  exact hm _ (h t)
end
end

                    
section
open Filter Finset
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MeshJump {Q : Finset ℕ} (X j i : ℕ) (a : E396MeshLabel Q) : E396Jump :=
  ⟨⟨X,j,i⟩,a.1,a.2.1,a.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396JetVertex {c : ℕ} (H : ℕ → ℕ) (X j : ℕ) (S : E396Site → Finset (Fin c)) :=
  {z : Fin ((X*2^j)/(H X)) × Fin c // z.2 ∈ S ⟨X,j,z.1⟩}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetVertex.card {c : ℕ} (H : ℕ → ℕ) (X j : ℕ) (S : E396Site → Finset (Fin c)) :
    Fintype.card (E396JetVertex H X j S) ≤ (e396_grid_nodes (X*2^j) (H X)).card*c := by
  simpa only [Fintype.card_prod,Fintype.card_fin,e396_grid_nodes,card_range] using
    (Fintype.card_le_of_injective (fun z : E396JetVertex H X j S => z.val) Subtype.val_injective)

variable {n c : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ) (Q : Finset ℕ) (s X j : ℕ)
    (S : E396Site → Finset (Fin c)) (g : Fin c → E396Site → E396JetIdx G.w → ℝ)
    (hg : ∀ i z b, |g i z b| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.packetMesh : E396JetMesh G H Q s c X j (E396JetVertex H X j S) where
  node x := x.val.1
  port x := x.val.2
  inside x := mem_range.mpr x.val.1.isLt
  inj _ _ h h' := Subtype.ext (Prod.ext (Fin.ext h) h')
  g x := g x.val.2 ⟨X,j,x.val.1⟩
  small _ := hg _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.packetMesh_edge (x : E396JetVertex H X j S) (a : E396MeshLabel Q)
    (y : E396JetVertex H X j S)
    (hy : (G.packetMesh H Q s X j S g hg).site y =
      (e396MeshJump X j x.val.1 a).y H)
    (hr : (e396MeshJump X j x.val.1 a).Room H)
    (hr' : ((e396MeshJump X j x.val.1 a).rev H).Room H)
    (he : G.jetEdge s H (e396MeshJump X j x.val.1 a)
      (g x.val.2 ⟨X,j,x.val.1⟩) (g y.val.2 ((e396MeshJump X j x.val.1 a).y H)))
    (he' : G.jetEdge s H ((e396MeshJump X j x.val.1 a).rev H)
      (g y.val.2 ((e396MeshJump X j x.val.1 a).y H)) (g x.val.2 ⟨X,j,x.val.1⟩))
    (hu : ∀ r ∈ S ((e396MeshJump X j x.val.1 a).y H), G.jetEdge s H
      (e396MeshJump X j x.val.1 a) (g x.val.2 ⟨X,j,x.val.1⟩)
        (g r ((e396MeshJump X j x.val.1 a).y H)) → r = y.val.2)
    (hu' : ∀ r ∈ S ⟨X,j,x.val.1⟩, G.jetEdge s H ((e396MeshJump X j x.val.1 a).rev H)
      (g y.val.2 ((e396MeshJump X j x.val.1 a).y H)) (g r ⟨X,j,x.val.1⟩) → r = x.val.2) :
    (G.packetMesh H Q s X j S g hg).mutual x a y := by
  let M := G.packetMesh H Q s X j S g hg
  let e := M.jump x a
  change M.site y = e.y H at hy
  have heq : M.jump y (e396MeshRev a) = e.rev H := by rw [E396JetMesh.jump,hy]; rfl
  have hx : M.site x = (e.rev H).y H := (e.y_rev H x.val.1.isLt).symm
  have hg' (z : E396JetVertex H X j S) : M.g z = g z.val.2 (M.site z) := rfl
  have hmem (z : E396JetVertex H X j S) : z.val.2 ∈ S (M.site z) := z.property
  refine ⟨⟨hr,⟨hy,?_⟩,?_⟩,⟨?_,⟨?_,?_⟩,?_⟩⟩
  · change G.jetEdge s H e (M.g x) (M.g y)
    rw [hg' y,hy]
    exact he
  · rintro z ⟨hz,ht⟩
    change M.site z = e.y H at hz
    refine M.inj _ _ (congrArg E396Site.i (hz.trans hy.symm)) ?_
    have h := hmem z
    change G.jetEdge s H e (M.g x) (M.g z) at ht
    rw [hg' z] at ht
    rw [hz] at ht h
    exact hu _ h ht
  · rw [heq]
    exact hr'
  · rw [heq]
    exact hx
  · change G.jetEdge s H (M.jump y (e396MeshRev a)) (M.g y) (M.g x)
    rw [heq,hg' y,hy]
    exact he'
  rintro z ⟨hz,ht⟩
  change M.site z = (M.jump y (e396MeshRev a)).y H at hz
  change G.jetEdge s H (M.jump y (e396MeshRev a)) (M.g y) (M.g z) at ht
  rw [heq,← hx] at hz
  refine M.inj _ _ (congrArg E396Site.i hz) ?_
  have h := hmem z
  rw [heq,hg' z,hg' y,hy] at ht
  rw [hz] at ht h
  exact hu' _ h ht
end
end

                  
section
open Filter Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MeshDrops (H : ℕ → ℕ) (Q : Finset ℕ) (X j : ℕ) (P : E396Jump → Prop) :=
  ((e396_grid_nodes (X*2^j) (H X)) ×ˢ (univ : Finset (E396MeshLabel Q))).filter
    (fun z => ¬ P (e396MeshJump X j z.1 z.2))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396MeshError (H : ℕ → ℕ) (Q : Finset ℕ) (X j : ℕ) (P : E396Jump → Prop) : ℝ :=
  ((e396MeshDrops H Q X j P).card:ℝ) /
    ((e396_grid_nodes (X*2^j) (H X)).card * (Fintype.card (E396MeshLabel Q):ℝ))

variable {V : Type} {n c s j X : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {Q : Finset ℕ} {S : E396Site → Finset (Fin c)}
    {g : Fin c → E396Site → E396JetIdx G.w → ℝ} (hg : ∀ i z b, |g i z b| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetReady (G : E396Nil (Fin n)) (s : ℕ) (H : ℕ → ℕ)
    (S : E396Site → Finset (Fin c)) (g : Fin c → E396Site → E396JetIdx G.w → ℝ)
    (e : E396Jump) : Prop :=
  e.Room H ∧ (e.rev H).Room H ∧ G.jetGood s H S g e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.packetMesh_ok (x : E396JetVertex H X j S) (a : E396MeshLabel Q)
    (h : G.jetReady s H S g (e396MeshJump X j x.val.1 a)) :
    (G.packetMesh H Q s X j S g hg).W.ok x a := by
  let e := e396MeshJump X j x.val.1 a
  obtain ⟨hr,hr',hh⟩ := h
  obtain ⟨l,hl,he,he',hu,hu'⟩ := hh _ x.property
  have hi : e.x.i < e.x.width H := x.val.1.isLt
  have hy : (e.y H).i < (X*2^j)/(H X) := e396_mesh_rotate_lt hi (e.delta H)
  let y : E396JetVertex H X j S := ⟨(⟨(e.y H).i,hy⟩,l),hl⟩
  exact ⟨y,G.packetMesh_edge H Q s X j S g hg x a y rfl hr hr' he he' hu hu'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.misses [Fintype V] (M : E396JetMesh G H Q s c X j V)
    (P : E396Jump → Prop) (h : ∀ x a, P (M.jump x a) → M.W.ok x a) :
    M.W.missing * Fintype.card (E396MeshLabel Q) ≤
      (e396MeshDrops H Q X j P).card * (c:ℝ) := by
  have hc : (univ.sigma M.W.badLabels).card ≤
      ((e396MeshDrops H Q X j P) ×ˢ (univ : Finset (Fin c))).card := by
    refine card_le_card_of_injOn
      (fun z : Σ _ : V, E396MeshLabel Q => ((M.node z.1,z.2),M.port z.1)) ?_ ?_
    · rintro ⟨x,a⟩ hz
      have ha := M.W.mem_badLabels.mp (mem_sigma.mp hz).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨M.inside x,mem_univ _⟩,
        fun hp => ha (h x a hp)⟩,mem_univ _⟩
    rintro ⟨x,a⟩ _ ⟨y,b⟩ _ he
    obtain ⟨he,hp⟩ := Prod.mk.inj he
    obtain ⟨hn,rfl⟩ := Prod.mk.inj he
    rw [M.inj x y hn hp]
  rw [card_sigma,card_product,card_univ,Fintype.card_fin] at hc
  rw [E396LiftGraph.missing,← Nat.cast_sum]
  by_cases hz : Fintype.card (E396MeshLabel Q) = 0
  · rw [hz,Nat.cast_zero,mul_zero]
    positivity
  rw [div_mul_cancel₀ _ (by exact_mod_cast hz)]
  exact_mod_cast hc
end
end

                 
section
open Filter Finset
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jump_room (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ e ∈ E396Jump.box H Q X, e.x.core H →
      e.Room H ∧ (e.rev H).Room H := by
  obtain ⟨k,_,hk⟩ := hQ.good
  filter_upwards [hk,hH.tendsto.eventually_ge_atTop 3,hH.2,
    hQ.jump_edges hH,hQ.jump_bounds hH] with X hg h0 hx he hb e hx' hc
  have hedge := he _ hx' hc
  have bounds := hb _ hx' hc
  obtain ⟨hx',hp,hq⟩ := (E396Jump.mem_box H Q X e).mp hx'
  have hX := ((E396Site.mem_box H X e.x).mp hx').1
  subst X
  have hh := (Nat.pow_le_pow_right (by omega : 0 < H e.x.X) (by decide : 2 ≤ 4)).trans hx
  have hi : e.x.i < e.x.width H := mem_range.mp hedge.left
  refine ⟨e.room H h0 hh hedge.left (hg.prime _ hp).pos hedge.jump
    bounds.inside_left bounds.half_left,
    (e.rev H).room H h0 hh hedge.right (hg.prime _ hq).pos ?_ ?_ ?_⟩
  · rw [e.y_rev H hi,e.delta_rev]
    change (e.x.i:ℤ) = (e.y H).i + -e.delta H
    exact (by rw [show ((e.y H).i:ℤ) = e.x.i + e.delta H from hedge.jump]; ring)
  · rw [e.left_rev H hi,e.len_rev H hi]
    exact bounds.inside_right
  rw [e.len_rev H hi]
  exact bounds.half_right
end
end

                 
section
open Finset
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Profile := ℕ → C(E396Unit,ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Profile.Unit (f : E396Profile) := ∀ i t, |f i t| ≤ 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_profileDist (D : ℕ) (f g : E396Profile) : ℝ :=
  𝔼 i ∈ range D, e396_unitAvg ((f i-g i)*(f i-g i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unitAvg_mono {f g : C(E396Unit,ℝ)} (h : ∀ t, f t ≤ g t) :
    e396_unitAvg f ≤ e396_unitAvg g := by
  have hh := e396_unitAvg_nonneg (g-f)
    (fun t => show 0 ≤ g t - f t from sub_nonneg.mpr (h t))
  rwa [map_sub,sub_nonneg] at hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_nonneg (D : ℕ) (f g : E396Profile) :
    0 ≤ e396_profileDist D f g :=
  expect_nonneg fun i _ => e396_unitAvg_nonneg _ fun t => mul_self_nonneg (f i t - g i t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_self (D : ℕ) (f : E396Profile) : e396_profileDist D f f = 0 := by
  simp [e396_profileDist]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_comm (D : ℕ) (f g : E396Profile) :
    e396_profileDist D f g = e396_profileDist D g f := by
  unfold e396_profileDist
  apply expect_congr rfl
  intro i _
  rw [← neg_sub (f i) (g i),neg_mul_neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_le (D : ℕ) {f g : E396Profile}
    (hf : E396Profile.Unit f) (hg : E396Profile.Unit g) :
    e396_profileDist D f g ≤ 4 := by
  rcases Nat.eq_zero_or_pos D with rfl|hD
  · simp [e396_profileDist]
  refine (expect_le_expect (g:=fun _ => (4:ℝ)) (s:=range D)
    (f:=fun i => e396_unitAvg ((f i-g i)*(f i-g i))) ?_).trans_eq
    (expect_const ⟨0,mem_range.mpr hD⟩ _)
  intro i _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply e396_unitAvg_bound
  intro t
  change ‖(f i t - g i t) * (f i t - g i t)‖ ≤ 4
  rw [Real.norm_eq_abs,abs_mul]
  have h : |f i t-g i t| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i t,hg i t])
  nlinarith [abs_nonneg (f i t - g i t)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_triangle (D : ℕ) (f g h : E396Profile) :
    e396_profileDist D f h ≤ 2 * (e396_profileDist D f g + e396_profileDist D g h) := by
  unfold e396_profileDist
  rw [← expect_add_distrib,mul_expect]
  apply expect_le_expect
  intro i _
  rw [← map_add,← smul_eq_mul (2:ℝ),← map_smul]
  apply e396_unitAvg_mono
  intro t
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.sub_apply,smul_eq_mul]
  nlinarith [sq_nonneg (f i t - 2*g i t + h i t)]
end
end
