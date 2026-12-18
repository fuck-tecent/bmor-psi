import Conjectures.Erdos.P389.Part048


                     
section
open Filter Finset Topology MeasureTheory
open scoped Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.down {n : ℕ} {G : E396Nil (Fin n)}
    {A : G.JetCorrection} {X m b N a : ℕ}
    (h : A.Valid X m (b+1).factorial (b+1)) (hN : 0 < N) (hn : N ≤ b) (ha : a ≤ b) :
    A.Valid X m N a := by
  have hd : N ∣ (b+1).factorial := Nat.dvd_factorial hN (by omega)
  exact ⟨h.zero,h.height,h.den,h.pos,hd.trans h.multiple,
    (Nat.pow_le_pow_right h.pos (by omega : a ≤ b+1)).trans h.size,
    fun D hD => h.proj D (hD.trans hd)⟩

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
variable [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]

variable {n c k : ℕ} {G : E396Nil (Fin n)} {w : E396Window}
    {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H) (hslow : w.slowScale H)
    {S : E396Site → Finset (Fin c)} {g : Fin c → E396Site → E396JetIdx G.w → ℝ}
    (ho : Monotone G.w) (hw : ∀ i, G.w i ≤ k) (hg : ∀ i z b, |g i z b| ≤ 1)
    (hgood : ∀ᵐ (U : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ᶠ s in atTop,
      ∀ᶠ e in (U : Filter E396Jump), G.jetGood s H S g e)

omit [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] in
include hgood hslow ho hw hg in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_diagonal :
    ∃ (D : Fin c → E396Site → G.JetCorrection) (b : ℕ → ℕ),
      Tendsto b w.base atTop ∧
      (∀ N a, 0 < N → ∀ᶠ X in w.base, ∀ z ∈ E396Site.box H X, ∀ i,
        (D i z).Valid z.X (G.rjExponent 3 k) N a) ∧
      Tendsto (fun X => (hQ.jumps hH).jetLoss X
        (fun e => G.jetKept k (b e.x.X) H S g D e)) w.base (𝓝 0) := by
  let ε (b : ℕ) := ((2:ℝ)⁻¹)^b
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let P (b X : ℕ) := ∃ D : Fin c → E396Site → G.JetCorrection,
      (∀ i z, z.j < Nat.sqrt (Nat.log 2 X) →
        (D i z).Valid X (G.rjExponent 3 k) (b+1).factorial (b+1)) ∧
      (hQ.jumps hH).jetLoss X (G.jetKept k b H S g D) < ε b
  obtain ⟨b,hb,hb'⟩ := w.diagonal P (fun b =>
    hQ.jet_approx hH hslow ho hw hg hgood b (by unfold ε; positivity))
  let : Nonempty G.JetCorrection := ⟨G.jetDefault 1⟩
  have hh (X : ℕ) (h : P (b X) X) := h
  unfold P at hh
  choose! d hd he using hh
  let D (i : Fin c) (z : E396Site) := d z.X i z
  refine ⟨D,b,hb,?_,?_⟩
  · intro N a hN
    filter_upwards [hb',hb.eventually_ge_atTop N,hb.eventually_ge_atTop a]
      with X h hn ha z hz i
    obtain ⟨hz,hj,_⟩ := (E396Site.mem_box H X z).mp hz
    subst X
    exact (hd _ h i z hj).down hN hn ha
  refine squeeze_zero' ?_ ?_ (hε.comp hb)
  · exact Eventually.of_forall fun X => sum_nonneg fun e h =>
      mul_nonneg ((hQ.jumps hH).nonneg X e h) (by dsimp only; split <;> norm_num)
  filter_upwards [hb'] with X h
  refine le_trans ((hQ.jumps hH).jetLoss_mono ?_) (he X h).le
  intro e he'
  have hz : e.x.X = X := (hQ.jumps hH).level _ _ he'
  subst X
  exact id

include hgood hslow ho hw hg in
                                                                       
                                                                     
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_corrections :
    ∃ D : Fin c → E396Site → G.JetCorrection,
      (∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ N a, 0 < N →
        ∀ᶠ x in (U : Filter E396Site), ∀ i, (D i x).Valid x.X (G.rjExponent 3 k) N a) ∧
      (∀ᵐ (U : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ l,
        ∀ᶠ e in (U : Filter E396Jump), ∀ i ∈ S e.x, ∀ b ∈ S (e.y H),
          G.jetEdge l H e (g i e.x) (g b (e.y H)) →
          (D i e.x).Along (D b (e.y H)) k l H e (g i e.x) (g b (e.y H))) := by
  obtain ⟨D,b,hb,hd,he⟩ := hQ.jet_diagonal hH hslow ho hw hg hgood
  refine ⟨D,?_,?_⟩
  · filter_upwards [hH.sites.ae_level,hH.sites.ae_box] with U hv hu N a hN
    filter_upwards [hv.eventually (hd N a hN),hu] with x hx h
    exact hx x h
  filter_upwards [(hQ.jumps hH).ae_level,(hQ.jumps hH).jetLoss_zero _ he] with U hv hu l
  filter_upwards [(hb.comp hv).eventually_ge_atTop l,hu] with e hl h i hi r hr
  exact h i hi r hr l hl
end
end

                
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

                                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Field (H : ℕ → ℕ) where
  n : ℕ
  G : E396Nil (Fin n)
  c : ℕ
  S : E396Site → Finset (Fin c)
  g : Fin c → E396Site → E396JetIdx G.w → ℝ
  z : Fin c → E396Site → ℕ → ℝ
  τ : ℝ
  pos : 0 < τ
  card : 0 < c
  ordered : Monotone G.w
  small : ∀ i x j, |g i x j| ≤ 1
  unit : ∀ i, E396UnitBound (z i)

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d u : ℕ} {Q : ℕ → Finset ℕ}
    {Y : ℕ → w.A} {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.path (P : E396Mesh.Field H) := P.G.meshPath H P.g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.Has (P : E396Mesh.Field H) (d : ℕ) (f : E396Site → ℕ → ℝ)
    (U : Ultrafilter E396Site) : Prop :=
  ∃ A, (∀ᶠ x in (U : Filter E396Site), P.S x = A) ∧
    P.G.Packets d P.τ U (E396Site.len H) f A P.path P.z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Samples (H : ℕ → ℕ) (d : ℕ) (f : E396Site → ℕ → ℝ)
    (v : E396Jump → ℕ → ℝ) (V : Ultrafilter E396Jump) : Prop :=
  ∃ (s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H))
    (r : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H)),
    s.π = E396Jump.x ∧ s.p = E396Jump.p ∧ s.q = E396Jump.left H ∧
    r.π = E396Jump.y H ∧ r.p = E396Jump.q ∧ r.q = E396Jump.right H ∧
    s.Structured d f v ∧ r.Structured d f v

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
variable [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Choice (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (d : ℕ) (f : E396Site → ℕ → ℝ) (v : E396Jump → ℕ → ℝ) (P : E396Mesh.Field H) : Prop where
  unit : E396UnitBound f
  jump : E396UnitBound v
  weight : ∀ i, P.G.w i < d
  packets : ∀ᵐ U ∂hH.sites.μ, P.Has d f U
  active : ¬ ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ x in (U : Filter E396Site), P.S x = ∅
  samples : ∀ᵐ V ∂(hQ.jumps hH).μ, E396Mesh.Samples H d f v V

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.mesh_choice
    (hf : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hN : w.NilStable d F H R Q Y) :
    ∃ P : E396Mesh.Field H, E396Mesh.Choice hf.scale hN.band d
      (E396Site.word H F (w.E (w.Y u))) (E396Jump.word H F (w.E (w.Y u))) P := by
  let f := E396Site.word H F (w.E (w.Y u))
  have hp : ¬ ∀ᵐ U ∂hf.scale.sites.μ, E396Inner U (E396Site.len H) f f = 0 := by
    intro he
    apply (hf.sites_positive hw).ne'
    simpa only [not_not,f] using ae_iff.mp (he.mono fun _ h => not_lt_of_ge h.le)
  obtain ⟨n,G,τ,c,a,z,S,ht,ho,hw',ha,hz,hA,hne⟩ :=
    E396Law.active_packets_ordered hf.word_unit hf.scale.ae_len_atTop
      (hf.ae_site_models hw hN _) hp
  have hc : 0 < c := by
    by_contra! h
    apply hne
    refine Eventually.of_forall fun _ => Eventually.of_forall fun x => eq_empty_of_forall_notMem ?_
    intro i _
    exact (Nat.not_lt_of_ge h) (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨g,hg,hp'⟩ := G.normalize_packets a ha (fun x => (x.start H:ℤ))
  refine ⟨⟨n,G,c,S,g,z,τ,ht,hc,ho,hg,hz⟩,hf.word_unit,hf.jump_word_unit,hw',?_,hne,
    hf.ae_jump_structured hw hN _⟩
  filter_upwards [hA] with U hU
  obtain ⟨A,hA,h⟩ := hU
  exact ⟨A,hA,hp' _ _ _ _ _ _ _ h⟩

omit [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.ae_inside (hH : w.superScale H) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ x in (U : Filter E396Site), x.i < x.width H :=
  hH.sites.ae_box.mono fun _ h => h.mono fun x hx => ((E396Site.mem_box H x.X x).mp hx).2.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.good (hc : E396Mesh.Choice hH hQ d f v P) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ᶠ s in atTop, ∀ᶠ e in (V : Filter E396Jump), P.G.jetGood s H P.S P.g e := by
  filter_upwards [hc.samples,hQ.ae_jump_x hH hH.ae_inside,
    hQ.ae_jump_x hH hc.packets,hQ.ae_jump_y hH hc.packets] with V hs hx hL hR
  obtain ⟨s,r,hπ,hp,hq,hπ',hp',hq',hs,hr⟩ := hs
  obtain ⟨A,hA,p⟩ := hL
  obtain ⟨B,hB,q⟩ := hR
  apply P.G.jetGood_of_samples H P.S P.g hx hA hB p q P.pos.le hc.weight hc.unit
    hc.jump hc.jump hπ hp hq hπ' hp' hq' hs hr
  simp [E396Distance,E396Inner]
  exact tendsto_const_nhds.limUnder_eq
end
end

              
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} (P : E396Mesh.Field H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.mean (x : E396Site) (n : ℕ) :=
  (∑ i ∈ P.S x, P.z i x n)/(P.c:ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.mask (i : Fin P.c) (x : E396Site) (n : ℕ) :=
  if i ∈ P.S x then P.z i x n else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.mask_unit (i : Fin P.c) : E396UnitBound (P.mask i) := by
  intro x n
  unfold mask
  split
  · exact P.unit i x n
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.mean_unit : E396UnitBound P.mean := by
  intro x n
  have hc : (0:ℝ) < P.c := by exact_mod_cast P.card
  rw [mean,abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => P.unit i x n)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_univ (P.S x)).trans_eq (Fintype.card_fin _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.mean_eq (x : E396Site) (n : ℕ) :
    P.mean x n = (∑ i, P.mask i x n)/(P.c:ℝ) := by
  simp [mean,mask,← Finset.sum_filter]
end
end

                     
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D : α → ℕ} {F J : α → E396Profile}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_gridEval_bound (D : α → ℕ) (uF : ∀ᶠ X in (U : Filter α), E396Profile.Unit (F X)) :
    E396Bound (e396_gridUltra U) (e396_gridLength D) (e396_gridEval D F) := by
  refine ⟨1,zero_le_one,e396_gridUltra_eventually.mpr ?_⟩
  filter_upwards [uF] with X hx
  exact Eventually.of_forall fun _ i _ => hx i _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_distance_of_tendsto
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hJ : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, J X (i+D X*j) = J X i)
    {a : ℝ} (ht : Tendsto (fun X => e396_profileDist (D X) (F X) (J X))
      (U : Filter α) (𝓝 a)) :
    E396Distance (e396_gridUltra U) (e396_gridLength D) (e396_gridEval D F) (e396_gridEval D J) =
      a := by
  let W := fun X i => (F X i - J X i)*(F X i - J X i)
  have he : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, W X (i+D X*j) = W X i := by
    filter_upwards [hF,hJ] with X hf hj i j
    simp only [W,hf,hj]
  exact (e396_gridUltra_limit D W he ht).limUnder_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_distance_tendsto
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hJ : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, J X (i+D X*j) = J X i)
    (uF : ∀ᶠ X in (U : Filter α), E396Profile.Unit (F X))
    (uJ : ∀ᶠ X in (U : Filter α), E396Profile.Unit (J X)) :
    Tendsto (fun X => e396_profileDist (D X) (F X) (J X)) (U : Filter α)
      (𝓝 (E396Distance (e396_gridUltra U) (e396_gridLength D)
        (e396_gridEval D F) (e396_gridEval D J))) := by
  let R := fun X => e396_profileDist (D X) (F X) (J X)
  have hb : ∀ᶠ X in (U : Filter α), R X ∈ Set.Icc (0:ℝ) 4 := by
    filter_upwards [uF,uJ] with X hf hj
    exact ⟨e396_profileDist_nonneg _ _ _,e396_profileDist_le _ hf hj⟩
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a:=0) (b:=(4:ℝ))).ultrafilter_le_nhds (U.map R)
    (le_principal_iff.mpr hb)
  have ht : Tendsto R (U : Filter α) (𝓝 a) := ha
  rw [e396_grid_distance_of_tendsto hF hJ ht]
  exact ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_distance
    (hF : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (hJ : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, J X (i+D X*j) = J X i)
    (uF : ∀ᶠ X in (U : Filter α), E396Profile.Unit (F X))
    (uJ : ∀ᶠ X in (U : Filter α), E396Profile.Unit (J X)) :
    E396Distance (e396_gridUltra U) (e396_gridLength D) (e396_gridEval D F) (e396_gridEval D J) =
      limUnder (U : Filter α) (fun X => e396_profileDist (D X) (F X) (J X)) :=
  (e396_grid_distance_tendsto hF hJ uF uJ).limUnder_eq.symm
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {D : α → ℕ} {F : α → E396Profile}
  {ι : Type} [Fintype ι] {G : E396Nil ι} {h v : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Sees.mixed_view
    (hf : G.Sees (e396_gridUltra U) (e396_gridLength D) (G.gridOrbit D h v) (e396_gridEval D F))
    (hh : ∀ X, G.Seq (h X)) (_hv : ∀ X, G.Seq (v X))
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ d : ℕ, 0 < d → ∀ᶠ X in (U : Filter α),
      (G.rescale d).Period (G.unscale d v X) (D X))
    (hK : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), k ∣ D X)
    (hp : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, F X (i+D X*j) = F X i) :
    G.MixedView U h v F := by
  obtain ⟨d,hd,p,hf⟩ := hf
  let J := p.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d)
  have hj : ∀ᶠ X in (U : Filter α), ∀ i j : ℕ, J X (i+D X*j) = J X i :=
    p.mixed_period (E396Nil.unscale_seq hh d) (hper d hd) (hK _ p.pos)
  have he (X i t) : J X i t = p.obs (t,i,(G.rescale d).proj
      ((G.rescaleCover d).F.symm (G.mul (h X t) (v X i)))) := by
    unfold J
    rw [p.mixed_apply,E396Nil.Cover.symm_mul]
    rfl
  have hc : E396Close (e396_gridUltra U) (e396_gridLength D) (e396_gridEval D F)
      (e396_gridEval D J) := by
    intro ε hε
    filter_upwards [hf ε hε] with XJ hx i hi
    have hu := hx i hi
    unfold e396_gridEval
    rw [he,e396_unitPoint_val hi]
    exact hu
  refine ⟨d,hd,p,?_⟩
  intro ε hε
  filter_upwards [e396_grid_uniform hD hp hj hc ε hε] with X hx i t
  rw [← he]
  exact hx i t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedView.grid_sees (hf : G.MixedView U h v F) (D : α → ℕ) :
    G.Sees (e396_gridUltra U) (e396_gridLength D) (G.gridOrbit D h v) (e396_gridEval D F) := by
  obtain ⟨d,hd,p,hp⟩ := hf
  refine ⟨d,hd,p,?_⟩
  intro ε hε
  rw [e396_gridUltra_eventually]
  filter_upwards [hp ε hε] with X hx
  refine Eventually.of_forall (fun J i hi => ?_)
  have hu := hx i (e396_unitPoint i (e396_gridLength D (X,J)))
  rw [e396_unitPoint_val hi] at hu
  exact hu
end
end

               
section
open Finset Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}

                                                                        
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Stage (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (z : E396Site → ℕ → ℝ) (X J : ℕ) (δ ε : ℝ) : Prop :=
  ∃ (I U : Type) (_ : Fintype I) (_ : Fintype U)
    (V : E396Site → Fin J → I → U → ℂ) (π : ℕ → Equiv.Perm U)
    (A : I × U → ℕ) (T : I × U → ℝ) (D : I × U → ℕ) (W : I × U → ℝ → ℕ → ℂ)
    (r : E396Site → ℝ) (s : E396Jump → ℝ),
    (Fintype.card U:ℝ) ≤ (X:ℝ)^δ ∧
    (∀ i, X ≤ A i ∧ A i ≤ e396_B X ∧ (A i:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1) ∧
    (∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ) ∧
    (∀ i h, ∀ n < D i, ‖W i h n‖ ≤ 1) ∧
    (∀ i, ∀ n < D i, IntegrableOn (fun h => W i h n) (Set.Ioc 0 (T i))) ∧
    (∀ x ∈ E396Site.box H X, ∀ b, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) ∧
    (∀ x ∈ E396Site.box H X, ∀ b (i : I × U),
      V x b i.1 i.2 ≠ 0 → A i = x.A ∧ T i = x.T H) ∧
    (∀ x ∈ E396Site.box H X, 0 ≤ r x) ∧
    (∀ x ∈ E396Site.box H X, ∀ b, ∀ y ∈ x.subcell H b,
      (𝔼 n ∈ range (x.len H), ‖E396Mesh.diag D W V x b y (x.start H+n) - (z x n:ℂ)‖) ≤ r x) ∧
    hH.sites.avg X r ≤ ε ∧
    (∀ e ∈ E396Jump.box H Q X, 0 ≤ s e) ∧
    (∀ e ∈ E396Jump.box H Q X, e.x.core H → ∀ b c : Fin J, ∀ t ∈ e.x.subcell H b,
      t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
      ∑ i, ∑ u, ‖V e.x b i (π e.p u) - V (e.y H) c i (π e.q u)‖^2 ≤ s e) ∧
    (hQ.jumps hH).avg X s ≤ ε

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Input (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (z : E396Site → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    E396Mesh.Stage hH hQ z X (X^b) δ ε
end
end

                
section
open Filter Finset Topology
noncomputable section

                                                                              
                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.obs_right {ι : Type} [Fintype ι] {G H : E396Nil ι}
    (C : G.Cover H) (p : H.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, (∀ i, |G.mul x (G.inv y) i| < δ) →
      ∀ z t b, |p.obs (t,b,H.proj (C.F.symm (G.mul x z))) -
        p.obs (t,b,H.proj (C.F.symm (G.mul y z)))| ≤ ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : CompactSpace H.Space := H.instCompact
  have hc : Continuous C.F.symm := continuous_pi fun i => (C.inv_poly i).continuous
  let Q : C((ι → ℝ) × E396Unit × ZMod p.D × H.Space,ℝ) :=
    ⟨fun z => p.obs (z.2.1,z.2.2.1,H.act (C.F.symm z.1) z.2.2.2),
      p.obs.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (H.continuous_act.comp ((hc.comp continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))))⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.continuous_iff.mp Q.curry.continuous 0 ε hε
  refine ⟨δ,hδ,fun x y h z t b => ?_⟩
  have hd : dist (G.mul x (G.inv y)) 0 < δ := by
    rw [dist_zero_right,pi_norm_lt_iff hδ]
    intro i
    rw [Real.norm_eq_abs]
    exact h i
  have he := hu _ hd
  rw [dist_eq_norm] at he
  have hq := ((Q.curry (G.mul x (G.inv y)) - Q.curry 0).norm_coe_le_norm
    (t,b,H.proj (C.F.symm (G.mul y z)))).trans he.le
  rw [Real.norm_eq_abs] at hq
  change |p.obs (t,b,H.act (C.F.symm (G.mul x (G.inv y))) (H.proj (C.F.symm (G.mul y z)))) -
    p.obs (t,b,H.act (C.F.symm 0) (H.proj (C.F.symm (G.mul y z))))| ≤ ε at hq
  rw [C.symm_zero,H.act_zero,H.act_proj,← C.symm_mul,G.assoc,G.inv_mul_cancel] at hq
  exact hq

variable {n : ℕ} (G : E396Nil (Fin n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_plot_close (m c : ℕ) (p : (G.rescale c).Plot) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (g : E396JetIdx G.w → ℝ) (A : G.JetCorrection),
      (∀ i, |g i| ≤ 1) → (∀ i, |A.d i| ≤ ((X^m:ℕ):ℝ)) →
      ∀ x y : ℝ, |x| ≤ (X:ℝ)^3 → |y| ≤ (X:ℝ)^3 →
      |x - y| ≤ ((X:ℝ)^(G.slidePower m+1))⁻¹ →
      ∀ r t b, |p.obs (t,b,(G.rescale c).proj ((G.rescaleCover c).F.symm (A.mixed g x r))) -
        p.obs (t,b,(G.rescale c).proj ((G.rescaleCover c).F.symm (A.mixed g y r)))| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := (G.rescaleCover c).obs_right p ε hε
  filter_upwards [G.monom_drift_small m δ hδ] with X h g A hg ha x y hx hy hxy r t b
  exact hu (A.h g x) (A.h g y) (h g A.d hg ha x y hx hy hxy) (A.v r) t b


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_exp_lip {x y M d : ℝ} (hx : Real.exp x ≤ M)
    (hy : Real.exp y ≤ M) (hd : |x-y| ≤ d) :
    |Real.exp x - Real.exp y| ≤ M*d := by
  have hd' := (abs_nonneg _).trans hd
  have h {u v : ℝ} (hu : Real.exp u ≤ M) (huv : u-v ≤ d) :
      Real.exp u - Real.exp v ≤ M*d := by
    have he := Real.add_one_le_exp (v-u)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hd')
    linarith only [he,mul_le_mul_of_nonneg_left huv (Real.exp_pos u).le]
  exact abs_sub_le_iff.mpr ⟨h hx (le_trans (le_abs_self _) hd),
    h hy (le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact hd))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.slide_subcell {X B : ℕ} (hB : e396_B X ≤ X^3) {H : ℕ → ℕ}
    {x : E396Site} (hx : x ∈ E396Site.box H X) {b : Fin (X^(B+4))}
    {y y' : ℝ} (hy : y ∈ x.subcell H b) (hy' : y' ∈ x.subcell H b) (t : E396Unit) :
    |e396_slide y (x.T H) t| ≤ (X:ℝ)^3 ∧ |e396_slide y' (x.T H) t| ≤ (X:ℝ)^3 ∧
    |e396_slide y (x.T H) t - e396_slide y' (x.T H) t| ≤ ((X:ℝ)^(B+1))⁻¹ := by
  have hX := X_pos_box hx
  have hB' : 0 < (e396_B X:ℝ) := by unfold e396_B; positivity
  have hp {s : ℝ} (hs : s ∈ x.subcell H b) : Real.exp s ≤ (X:ℝ)^3 := by
    have hs' := (cell_subset hx (x.subcell_subset H b hs)).2
    refine (Real.exp_le_exp.mpr hs').trans ?_
    rw [Real.exp_log hB']
    exact_mod_cast hB
  have hw : (1:ℝ) ≤ x.width H :=
    by exact_mod_cast Nat.zero_lt_of_lt ((mem_box H X x).mp hx).2.2
  have hpitch : x.pitch H ≤ 1 := by
    change Real.log 2 / (x.width H:ℝ) ≤ 1
    rw [div_le_one (zero_lt_one.trans_le hw)]
    exact le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by linarith)
  have hyy : |y-y'| ≤ ((X:ℝ)^(B+4))⁻¹ := by
    have h₁ := hy.2
    have h₂ := hy'.2
    rw [cut_succ] at h₁ h₂
    have h : |y-y'| ≤ x.subPitch H (X^(B+4)) :=
      abs_le.mpr ⟨by linarith only [h₂,hy.1],by linarith only [h₁,hy'.1]⟩
    refine h.trans ?_
    rw [subPitch,Nat.cast_pow,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hpitch
  let R := Real.exp (-x.T H) + (1 - Real.exp (-x.T H))*(t:ℝ)
  have hT : 0 ≤ x.T H := by unfold T; positivity
  have hr : 0 ≤ 1-Real.exp (-x.T H) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hR : |R| ≤ 1 := by
    unfold R
    rw [abs_of_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg hr t.property.1))]
    linarith only [mul_le_of_le_one_right hr t.property.2]
  have hu {s : ℝ} (hs : s ∈ x.subcell H b) : |e396_slide s (x.T H) t| ≤ (X:ℝ)^3 := by
    change |Real.exp s * R| ≤ _
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hR).trans (hp hs)
  refine ⟨hu hy,hu hy',?_⟩
  change |Real.exp y * R - Real.exp y' * R| ≤ _
  rw [← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hR).trans
    ((e396_slide_exp_lip (hp hy) (hp hy') hyy).trans_eq ?_)
  rw [show B+4 = B+1+3 by omega,pow_add _ (B+1) 3]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slide_close (m j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ → ℕ) (x : E396Site), x ∈ E396Site.box H X →
      ∀ (b : Fin (X ^ G.slideExp m)) (y y' : ℝ),
      y ∈ x.subcell H b → y' ∈ x.subcell H b →
      ∀ (g : E396JetIdx G.w → ℝ) (A : G.JetCorrection),
      (∀ i, |g i| ≤ 1) → (∀ i, |A.d i| ≤ ((X^m:ℕ):ℝ)) → ∀ (a r : ℕ) (t : E396Unit),
      |A.slide H g x y a j r t - A.slide H g x y' a j r t| ≤ ε := by
  filter_upwards [G.jet_plot_close m _ (G.trialPlot j) ε hε,e396_B_pow_le 1 1,
    eventually_gt_atTop 0] with X hp hB hX H x hx b y y' hy hy' g A hg ha a r t
  rw [one_mul,pow_one] at hB
  have hB' : e396_B X ≤ X^3 := hB.trans (Nat.pow_le_pow_right hX (by decide))
  obtain ⟨hu,hv,hd⟩ := E396Site.slide_subcell (B:=G.slidePower m) hB' hx hy hy' t
  rw [A.slide_apply,A.slide_apply]
  exact hp g A hg ha _ _ hu hv hd _ _ _
end
end

                  
section
open Finset Filter Topology
noncomputable section

variable {ι : Type} {G B : E396Nil ι} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.proj_back (C : G.Cover B) {x y : ι → ℝ}
    (h : B.proj (C.F.symm x) = B.proj (C.F.symm y)) : G.proj x = G.proj y := by
  obtain ⟨z,hz,he⟩ := (B.proj_eq_mul _ _).mp h
  refine (G.proj_eq_mul _ _).mpr ⟨C.F z,C.int z hz,?_⟩
  have hh := congrArg C.F he
  rwa [C.mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Period.congr_natural {v : ℝ → ι → ℝ} (hv : G.Period v d)
    {a b : ℕ} (he : a ≡ b [MOD d]) : G.proj (v a) = G.proj (v b) := by
  simpa only [Int.cast_natCast] using hv.congr_mod (Int.natCast_modEq_iff.mpr he)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_scramble {a D : ℕ} (ha : a ∈ e396_sel_units D) (z : ℕ) :
    a * (e396_sel_inv D a * z) ≡ z [MOD D] := by
  obtain ⟨hl,hc⟩ := e396_sel_units_mem.mp ha
  have he := (e396_sel_inv_mul (Nat.zero_lt_of_lt hl) hc).mul_right z
  rwa [mul_comm (e396_sel_inv D a),mul_assoc,one_mul] at he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_scramble_mod {a D : ℕ} (ha : a ∈ e396_sel_units D) (z : ℕ) :
    a * ((e396_sel_inv D a * z) % D) ≡ z [MOD D] :=
  ((Nat.mod_modEq _ D).mul_left a).trans (e396_sel_scramble ha z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_scramble_zmod {a D : ℕ} (hd : d ∣ D) (ha : a ∈ e396_sel_units D)
    (b i : ℕ) :
    (a : ZMod d) * (((e396_sel_inv D a * (b+i)) % D : ℕ) : ZMod d) - b = i := by
  have he := (ZMod.natCast_eq_natCast_iff _ _ d).mpr
    ((e396_sel_scramble_mod ha (b+i)).of_dvd hd)
  rw [Nat.cast_mul,Nat.cast_add] at he
  rw [he,add_sub_cancel_left]

section
variable {n X m N k a : ℕ} {G : E396Nil (Fin n)} {A : G.JetCorrection}
    (hv : A.Valid X m N k) (hd : G.rescaleDegree d ∣ N)

include hv hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.slideV_period (a : ℕ) :
    (G.rescale d).Period (fun t => (G.rescaleCover d).F.symm (A.slideV a t)) A.period := by
  simpa only [JetCorrection.slideV,Int.cast_natCast] using (hv.proj d hd).mul (a:ℤ)

include hv hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.mixed_mod (g : E396JetIdx G.w → ℝ)
    (t : ℝ) {a b : ℕ} (he : a ≡ b [MOD A.period]) :
    (G.rescale d).proj ((G.rescaleCover d).F.symm (A.mixed g t a)) =
    (G.rescale d).proj ((G.rescaleCover d).F.symm (A.mixed g t b)) := by
  simp only [JetCorrection.mixed,Cover.symm_mul]
  exact ((hv.proj d hd).left_const _).congr_natural he

include hv hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.slide_read (ha : a ∈ e396_sel_units A.period)
    (H : ℕ → ℕ) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y t : ℝ) (i : ℕ)
    (he : e396_slide y (x.T H) t = (x.start H:ℝ)+i) :
    (G.rescale d).proj ((G.rescaleCover d).F.symm (G.mul (A.slideH H g x y t)
      (A.slideV a ↑((e396_sel_inv A.period a*(x.start H+i)) % A.period)))) =
    (G.rescale d).proj ((G.rescaleCover d).F.symm
      (e396_jet_curve G.w g ((x.start H:ℝ)+i))) := by
  unfold JetCorrection.slideH JetCorrection.slideV
  rw [he]
  simpa only [Nat.cast_mul,Nat.cast_add,JetCorrection.diagonal] using!
    hv.mixed_mod hd g ((x.start H:ℝ)+i) (e396_sel_scramble_mod ha (x.start H+i))

include hv hd in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.slide_observe (ha : a ∈ e396_sel_units A.period)
    (H : ℕ → ℕ) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y : ℝ) (t : E396Unit) (i : ℕ)
    (he : e396_slide y (x.T H) t = (x.start H:ℝ)+i)
    (p : (G.rescale d).Plot) (hp : p.D ∣ A.period) :
    p.obs (t, (a : ZMod p.D) * (((e396_sel_inv A.period a*(x.start H+i)) % A.period:ℕ) : ZMod p.D)
      - x.start H, (G.rescale d).proj ((G.rescaleCover d).F.symm
        (G.mul (A.slideH H g x y t) (A.slideV a ↑((e396_sel_inv A.period a*(x.start H+i)) % A.period))))) =
    p.obs (t, i, (G.rescale d).proj ((G.rescaleCover d).F.symm
      (e396_jet_curve G.w g ((x.start H:ℝ)+i)))) := by
  rw [e396_sel_scramble_zmod hp ha (x.start H) i,hv.slide_read hd ha H g x y t i he]

end
end
end

                    
section
open Filter Finset Topology
noncomputable section

variable {α : Type*} {ι : Type} [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter α} {N D : α → ℕ} {g h v : α → ℝ → ι → ℝ}

                                                                     
                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.of_natural_proj (hg : G.Strong U N g)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ X, G.Seq (h X))
    (he : ∀ᶠ X in (U : Filter α), ∀ n : ℕ, G.proj (g X n) = G.proj (h X n)) :
    G.Strong U N h := by
  let k := fun X t => G.mul (G.inv (g X t)) (h X t)
  have sk (X) : G.Seq (k X) := (sg X).inv.group_mul (sh X)
  have ht : G.Strong U N (fun X t => G.mul (g X t) (k X t)) := by
    refine hg.add_clear sg sk fun r χ hχ => ?_
    obtain ⟨K,hK,hc⟩ := hχ.poly.den
    refine ⟨K,hK,?_⟩
    filter_upwards [he] with X he n
    have hh : e396_intPoint (k X n) := (G.proj_eq_iff _ _).mp (he n)
    have hx : e396_wden G.w 1 (k X n) := fun i => by
      simpa [e396_clear] using hh i
    simpa only [one_pow,mul_one] using hc 1 (k X n) hx
  simpa only [k,G.mul_inv_cancel] using ht

                                                                   
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Strong.grid {a b c : α → ℝ} {d : α → ℤ} {R : ℝ}
    (hg : G.Strong U N g) (hN : Tendsto N (U : Filter α) atTop)
    (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (he : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X (c X+(d X:ℝ)*t)))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X) :
    G.Strong (e396_gridUltra U) (e396_gridLength D) (G.gridOrbit D h v) := by
  intro r χ hχ m hm C hC
  rw [e396_gridUltra_eventually]
  obtain ⟨X,hbX⟩ := hb.exists
  have hR := (abs_nonneg _).trans hbX
  have h0 := hg r χ hχ (m*1^r) (by positivity)
    (C * ((1:ℕ):ℝ)^r * (R/|(1:ℝ)|)^r) (by positivity)
  filter_upwards [h0,he,hb,hN.eventually_gt_atTop 0,hD] with X hf he hb hNX hd
  have ht := hχ.mixed_local (hh X) (hv X) hNX hb one_ne_zero (q:=1) (m:=m)
    (a:=a X) (c:=c X) (d:=d X) (C:=C) (fun Q hQ =>
      hf Q (fun t => (hQ t).trans (congrArg χ (he t)).symm))
  have hJ : Tendsto (fun J => D X*J) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J hd) tendsto_id
  filter_upwards [(hJ.eventually ht).filter_mono (Ultrafilter.of_le _)] with J hP
  simpa only [E396Nil.gridOrbit,e396_gridLength,Nat.cast_one,one_mul,zero_add] using hP 0 0
end
end

                  
section
open Filter Finset Topology
noncomputable section

variable {n m : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {U : Ultrafilter E396Site}
    {A : E396Site → G.JetCorrection} {g : E396Site → E396JetIdx G.w → ℝ}
    {a : E396Site → ℕ} {y : E396Site → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_period
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (a : E396Site → ℕ) (d : ℕ) :
    ∀ᶠ x in (U : Filter E396Site),
    (G.rescale d).Period (G.unscale d (fun x => (A x).slideV (a x)) x) (A x).period := by
  filter_upwards [hv _ 1 (G.rescaleDegree_pos d)] with x he
  exact he.slideV_period dvd_rfl (a x)

                                                                     
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_strong
    (hg : G.Strong U (E396Site.len H) (fun x t =>
      e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)))
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (A x).period)
    (hs : ∃ b c : E396Site → ℝ, Tendsto b (U : Filter E396Site) (𝓝 0) ∧
      Tendsto c (U : Filter E396Site) (𝓝 1) ∧ ∀ᶠ x in (U : Filter E396Site), 0 < c x ∧
        ∀ t : ℝ, e396_slide (y x) (x.T H) t = (x.start H:ℝ) + x.len H * (b x + c x*t)) :
    G.Strong (e396_gridUltra U) (e396_gridLength (fun x => (A x).period))
      (G.gridOrbit (fun x => (A x).period)
        (fun x => (A x).slideH H (g x) x (y x)) (fun x => (A x).slideV (a x))) := by
  obtain ⟨b,c,_,hc,he⟩ := hs
  let L := E396Site.len H
  let D := fun x => (A x).period
  let h := fun x => (A x).slideH H (g x) x (y x)
  let v := fun x => (A x).slideV (a x)
  let r := fun x => e396_sel_inv (D x) (a x)
  let R := fun x => (r x:ℝ)*(x.start H)
  let B := fun x => -(b x)/c x
  let C := fun x => (c x)⁻¹
  let z := fun x (t : ℝ) => G.mul (h x (B x + C x*t/L x)) (v x (R x + ((r x:ℤ):ℝ)*t))
  have hh (x) : G.Seq (h x) := (A x).slideH_seq H (g x) x (y x)
  have ht (x) : G.Seq (v x) := (A x).slideV_seq (a x)
  have hz (x) : G.Seq (z x) := (hh x).mixed_sample (ht x) _ _ _ _ _
  have sg (x) : G.Seq (fun t => e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)) := by
    simpa only [one_mul,add_comm] using (G.rjSeq (g x)).reparam 1 (((x.start H:ℤ):ℝ))
  have hg' : G.Strong U L z := by
    refine hg.of_natural_proj sg hz ?_
    filter_upwards [he,ha,hv _ 1 (G.rescaleDegree_pos 1),hN.eventually_gt_atTop 0]
      with x hx hax hvx hNx i
    have hlen : (L x:ℝ) ≠ 0 := by exact_mod_cast hNx.ne'
    have hc' := hx.1.ne'
    have hs' : e396_slide (y x) (x.T H) (B x + C x*(i:ℝ)/L x) =
        (x.start H:ℝ)+i := by
      rw [hx.2]
      change (x.start H:ℝ) + (L x:ℝ) * (b x + c x * (B x+C x*(i:ℝ)/L x)) = _
      unfold B C
      field_simp
      ring
    have hproj := (G.rescaleCover 1).proj_back (hvx.mixed_mod dvd_rfl (g x)
      ((x.start H:ℝ)+i) (e396_sel_scramble hax (x.start H+i)))
    have hr : R x + ((r x:ℤ):ℝ)*i = (r x:ℝ) * ((x.start H:ℝ)+i) := by
      rw [Int.cast_natCast,mul_add]
    unfold z h v slideH slideV
    rw [Int.cast_natCast (x.start H),hs',hr]
    simpa only [Nat.cast_mul,Nat.cast_add,diagonal] using! hproj.symm
  have hb : ∀ᶠ x in (U : Filter E396Site), |C x| ≤ 2 := by
    have ht' := (hc.inv₀ one_ne_zero).abs
    rw [inv_one,abs_one] at ht'
    exact (ht'.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).mono
      (fun _ hx => hx.le)
  exact hg'.grid hN hh ht (a:=B) (c:=R) (d:=fun x => (r x:ℤ))
    (Eventually.of_forall fun _ _ => rfl) hb
    ((hv 1 1 zero_lt_one).mono fun _ hx => hx.pos)
end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pack_avoid {κ : Type*} [Fintype κ] (hκ : 0 < Fintype.card κ)
    (R : κ → ℕ → Prop) (hu : ∀ i j n, R i n → R j n → i = j) :
    ∃ i : κ, ∀ n : ℕ, n < Fintype.card κ - 1 → ¬ R i n := by
  by_contra! h
  choose f hf he using h
  let g (i : κ) : Fin (Fintype.card κ - 1) := ⟨f i,hf i⟩
  have hg : Function.Injective g := by
    intro i j hij
    have e : f i = f j := congrArg Fin.val hij
    exact hu i j (f j) (e ▸ he i) (he j)
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin] at hc
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pack_limit {α β : Type*} [Nonempty β] {U : Ultrafilter α}
    (K : α → Type*) [∀ X, Fintype (K X)] (P : ∀ X, K X → β)
    (R : α → β → ℕ → Prop)
    (hu : ∀ᶠ X in (U : Filter α), ∀ i j : K X, ∀ n, R X (P X i) n → R X (P X j) n → i = j)
    (hh : ∀ f : α → β, (∀ᶠ X in (U : Filter α), ∃ k : K X, f X = P X k) →
      ∃ n, ∀ᶠ X in (U : Filter α), R X (f X) n) :
    ∃ B : ℕ, ∀ᶠ X in (U : Filter α), Fintype.card (K X) ≤ B := by
  classical
  by_contra he
  have ht (B : ℕ) : ∀ᶠ X in (U : Filter α), B < Fintype.card (K X) :=
    (Ultrafilter.eventually_not.mpr (fun h => he ⟨B,h⟩)).mono (fun _ hx => lt_of_not_ge hx)
  have h : ∀ᶠ X in (U : Filter α), ∃ b : β, (∃ i : K X, b = P X i) ∧
      ∀ n : ℕ, n < Fintype.card (K X) - 1 → ¬ R X b n := by
    filter_upwards [hu,ht 0] with X hu hX
    obtain ⟨i,hi⟩ := e396_pack_avoid hX (fun i n => R X (P X i) n) hu
    exact ⟨P X i,⟨i,rfl⟩,hi⟩
  choose! f hf using fun X (hx : ∃ b : β, (∃ i : K X, b = P X i) ∧
      ∀ n : ℕ, n < Fintype.card (K X) - 1 → ¬ R X b n) => hx
  obtain ⟨n,hn⟩ := hh f (h.mono (fun X hX => (hf X hX).1))
  obtain ⟨X,hX,hh,hc⟩ := (h.and (hn.and (ht (n+1)))).exists
  exact (hf X hX).2 n (by omega) hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_grid_pack_close (D : ℕ) (f : E396Profile) (v : ℕ → ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ J in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), ∀ n : ℕ, n < D * J →
    |f n (e396_unitPoint n (D*J)) - v J n| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_pack_pair {D : ℕ} (hD : 0 < D) {f g : E396Profile}
    (hf : ∀ i j, f (i+D*j) = f i) (hg : ∀ i j, g (i+D*j) = g i)
    {v : ℕ → ℕ → ℝ} {ε : ℝ}
    (h : e396_grid_pack_close D f v ε) (k : e396_grid_pack_close D g v ε) :
    e396_profileDist D f g ≤ (ε + ε)^2 := by
  have he (i : ℕ) (hi : i < D) : ∀ t, |f i t - g i t| ≤ ε + ε := by
    apply e396_grid_extract hi
    filter_upwards [h,k] with J hJ kJ j hj
    have hn : i+D*j < D*J := by
      have hh := Nat.mul_le_mul_left D hj
      rw [Nat.mul_succ] at hh
      omega
    let n := i+D*j
    have hu := (abs_sub_le (f n (e396_unitPoint n (D*J))) (v J n)
      (g n (e396_unitPoint n (D*J)))).trans
        (add_le_add (hJ n hn) ((abs_sub_comm _ _).trans_le (kJ n hn)))
    simpa only [n,hf,hg] using hu
  refine (expect_le_expect (g:=fun _ => (ε+ε)^2) (s:=range D)
    (f:=fun i => e396_unitAvg ((f i-g i)*(f i-g i))) ?_).trans_eq
    (expect_const ⟨0,mem_range.mpr hD⟩ _)
  intro i hi
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply e396_unitAvg_bound
  intro t
  change ‖(f i t - g i t) * (f i t - g i t)‖ ≤ (ε+ε)^2
  rw [Real.norm_eq_abs,abs_mul, sq]
  exact mul_self_le_mul_self (abs_nonneg _) (he i (mem_range.mp hi) t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pack_grid {α : Type*} {U : Ultrafilter α}
    {ι : Type} [Fintype ι] (G : E396Nil ι)
    (D : α → ℕ) (K : α → Type*) [∀ X, Fintype (K X)] (P : ∀ X, K X → E396Profile)
    (h : α × ℕ → ℝ → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), ∀ k : K X, ∀ i j : ℕ, P X k (i+D X*j) = P X k i)
    (hsep : ∀ᶠ X in (U : Filter α), ∀ i j : K X, i ≠ j →
      ρ ≤ e396_profileDist (D X) (P X i) (P X j))
    (hall : ∀ f : α → E396Profile, (∀ᶠ X in (U : Filter α), ∃ k : K X, f X = P X k) →
      G.Sees (e396_gridUltra U) (e396_gridLength D) h (e396_gridEval D f)) :
    ∃ B : ℕ, ∀ᶠ X in (U : Filter α), Fintype.card (K X) ≤ B := by
  let ε := Real.sqrt ρ / 4
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : (ε+ε)^2 < ρ := by
    unfold ε
    nlinarith [Real.sq_sqrt hρ.le]
  let R (X : α) (f : E396Profile) (n : ℕ) :=
    e396_grid_pack_close (D X) f (fun J => G.plotTest (e396_gridLength D) h n (X,J)) ε
  refine e396_pack_limit K P R ?_ ?_
  · filter_upwards [hD,hper,hsep] with X hX hp hs i j n hi hj
    by_contra hne
    exact (hsmall.not_ge ((hs i j hne).trans
      (e396_grid_pack_pair hX (hp i) (hp j) hi hj)))
  · intro f hf
    obtain ⟨n,hn⟩ := (hall f hf).test_approx ε hε
    exact ⟨n,e396_gridUltra_eventually.mp hn⟩
end
end

                
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α}

                                                                          
                                                                        
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pack_uniform {β : α → Type*} [∀ X, Nonempty (β X)]
    (R : ∀ X, β X → Prop) (n : ∀ X, β X → ℕ)
    (hb : ∀ X, ∃ m : ℕ, ∀ b, R X b → n X b ≤ m)
    (hh : ∀ b : ∀ X, β X, (∀ᶠ X in (U : Filter α), R X (b X)) →
      ∃ B : ℕ, ∀ᶠ X in (U : Filter α), n X (b X) ≤ B) :
    ∃ B : ℕ, ∀ᶠ X in (U : Filter α), ∀ b, R X b → n X b ≤ B := by
  classical
  by_cases he : ∀ᶠ X in (U : Filter α), ∃ b, R X b
  · have h (X) (hX : ∃ b, R X b) : ∃ b, R X b ∧ ∀ c, R X c → n X c ≤ n X b := by
      obtain ⟨m,hm⟩ := hb X
      let S := (range (m+1)).filter (fun k => ∃ c, R X c ∧ n X c = k)
      have hs (c) (hc : R X c) : n X c ∈ S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hm c hc)),c,hc,rfl⟩
      obtain ⟨c,hc⟩ := hX
      obtain ⟨k,hk,hmax⟩ := S.exists_max_image id ⟨_,hs c hc⟩
      obtain ⟨b,hb,rfl⟩ := (mem_filter.mp hk).2
      exact ⟨b,hb,fun c hc => hmax _ (hs c hc)⟩
    choose! b hb using h
    obtain ⟨B,hB⟩ := hh b (he.mono fun X hX => (hb X hX).1)
    refine ⟨B,?_⟩
    filter_upwards [he,hB] with X hX hB c hc
    exact ((hb X hX).2 c hc).trans hB
  refine ⟨0,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr he] with X hX b hb
  exact False.elim (hX ⟨b,hb⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pack_forall {β : α → Type*} (P : ∀ X, β X → E396Profile)
    (R : α → E396Profile → Prop)
    (hh : ∀ g : α → E396Profile, (∀ᶠ X in (U : Filter α), ∃ k, g X = P X k) →
      ∀ᶠ X in (U : Filter α), R X (g X)) :
    ∀ᶠ X in (U : Filter α), ∀ k, R X (P X k) := by
  classical
  by_contra hn
  have he : ∀ᶠ X in (U : Filter α), ∃ f, (∃ k, f = P X k) ∧ ¬ R X f := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with X hX
    obtain ⟨k,hk⟩ := not_forall.mp hX
    exact ⟨P X k,⟨k,rfl⟩,hk⟩
  choose! g hg using fun X (hx : ∃ f, (∃ k, f = P X k) ∧ ¬ R X f) => hx
  obtain ⟨X,hX,h'⟩ := (he.and (hh g (he.mono fun X hX => (hg X hX).1))).exists
  exact (hg X hX).2 h'

variable {ι : Type} [Fintype ι] (G : E396Nil ι) {κ : α → Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pack_finset (D : α → ℕ) (S : ∀ X, Finset (κ X))
    (p : ∀ X, κ X → E396Profile) (h : α × ℕ → ℝ → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hsep : ∀ᶠ X in (U : Filter α), ∀ i ∈ S X, ∀ j ∈ S X, i ≠ j →
      ρ ≤ e396_profileDist (D X) (p X i) (p X j))
    (hall : ∀ g : α → E396Profile, (∀ᶠ X in (U : Filter α), ∃ k ∈ S X, g X = p X k) →
      (∀ᶠ X in (U : Filter α), ∀ i j : ℕ, g X (i+D X*j) = g X i) ∧
        G.Sees (e396_gridUltra U) (e396_gridLength D) h (e396_gridEval D g)) :
    ∃ B : ℕ, ∀ᶠ X in (U : Filter α), (S X).card ≤ B := by
  let K := fun X => ↥(S X)
  let P (X) (i : K X) := p X i.val
  have ha (g : α → E396Profile) (hg : ∀ᶠ X in (U : Filter α), ∃ i : K X, g X = P X i) :
      ∀ᶠ X in (U : Filter α), ∃ k ∈ S X, g X = p X k := by
    filter_upwards [hg] with X hX
    obtain ⟨i,hi⟩ := hX
    exact ⟨i.val,i.property,hi⟩
  have hp := e396_pack_forall P (fun X f => ∀ i j : ℕ, f (i+D X*j) = f i)
    (U:=U) (fun g hg => (hall g (ha g hg)).1)
  have he : ∀ᶠ X in (U : Filter α), ∀ i j : K X, i ≠ j →
      ρ ≤ e396_profileDist (D X) (P X i) (P X j) := by
    filter_upwards [hsep] with X hX i j hij
    exact hX _ i.property _ j.property (fun e => hij (Subtype.ext e))
  simpa only [K,Fintype.card_coe] using
    G.pack_grid D K P h hρ hD hp he (fun g hg => (hall g (ha g hg)).2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.pack_near (tag : ∀ X, κ X → ℕ × ℕ)
    (p : ∀ X, κ X → E396Profile) (S : ∀ X, Finset (κ X))
    (t : α → ℕ × ℕ) (f : α → E396Profile)
    (h : α × ℕ → ℝ → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hD : ∀ᶠ X in (U : Filter α), 0 < (t X).2)
    (hsep : ∀ᶠ X in (U : Filter α), ∀ i ∈ S X, ∀ j ∈ S X, i ≠ j → tag X i = tag X j →
      ρ ≤ e396_profileDist (tag X i).2 (p X i) (p X j))
    (hall : ∀ g : α → E396Profile, (∀ᶠ X in (U : Filter α),
      ∃ k ∈ S X, t X = tag X k ∧ e396_profileDist (t X).2 (f X) (p X k) < 4*ρ ∧ g X = p X k) →
      (∀ᶠ X in (U : Filter α), ∀ i j : ℕ, g X (i+(t X).2*j) = g X i) ∧
        G.Sees (e396_gridUltra U) (e396_gridLength (fun X => (t X).2)) h
          (e396_gridEval (fun X => (t X).2) g)) :
    ∃ B : ℕ, ∀ᶠ X in (U : Filter α),
      (e396_profileNear (tag X) (p X) ρ (S X) (t X) (f X)).card ≤ B := by
  refine G.pack_finset (fun X => (t X).2)
    (fun X => e396_profileNear (tag X) (p X) ρ (S X) (t X) (f X)) p h hρ hD ?_ ?_
  · filter_upwards [hsep] with X hs i hi j hj hij
    obtain ⟨hi,ei,_⟩ := mem_filter.mp hi
    obtain ⟨hj,ej,_⟩ := mem_filter.mp hj
    rw [ei]
    exact hs i hi j hj hij (ei.symm.trans ej)
  intro g hg
  refine hall g ?_
  filter_upwards [hg] with X hX
  obtain ⟨k,hk,e⟩ := hX
  obtain ⟨hk,ht,hd⟩ := mem_filter.mp hk
  exact ⟨k,hk,ht,hd,e⟩
end
end

                 
section
open Finset
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profile_norm_aux {ρ x y A B u v : ℝ} (hA : ρ ≤ A) (hA0 : 0 ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : A * u^2 = x) (hy : B * v^2 = y) :
    ρ * (u-v)^2 ≤ |x-y| + |A-B| * v^2 := by
  have hh : (u-v)^2 ≤ |u^2-v^2| := by
    rcases le_total u v with h|h
    · nlinarith only [mul_nonneg hu (sub_nonneg.mpr h),neg_le_abs (u^2-v^2)]
    nlinarith only [mul_nonneg hv (sub_nonneg.mpr h),le_abs_self (u^2-v^2)]
  have he : A * (u^2 - v^2) = x - y - (A-B)*v^2 := by rw [← hx,← hy]; ring
  refine (mul_le_mul hA hh (sq_nonneg _) hA0).trans ?_
  conv_lhs => rw [← abs_of_nonneg hA0,← abs_mul,he]
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg v)]

variable {κ : Type*} (tag : κ → ℕ × ℕ) (p : κ → E396Profile)
    {ρ : ℝ} (S : Finset κ) (t : ℕ × ℕ) (f g : E396Profile)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_norm (hρ : 0 < ρ) :
    ρ * (∑ j ∈ S, (e396_profilePsi tag p ρ S t f j - e396_profilePsi tag p ρ S t g j)^2) ≤
      2 * ∑ j ∈ S, |e396_profileMass tag p ρ t f j - e396_profileMass tag p ρ t g j| := by
  let A := e396_profileDen tag p ρ S t f
  let B := e396_profileDen tag p ρ S t g
  let F := e396_profileMass tag p ρ t f
  let G := e396_profileMass tag p ρ t g
  let u := e396_profilePsi tag p ρ S t f
  let v := e396_profilePsi tag p ρ S t g
  have he (h : E396Profile) (j : κ) : e396_profileDen tag p ρ S t h *
      (e396_profilePsi tag p ρ S t h j)^2 = e396_profileMass tag p ρ t h j := by
    rw [e396_profilePsi_sq tag p S t h hρ]
    exact mul_div_cancel₀ _ (e396_profileDen_pos tag p S t h hρ).ne'
  have hj (j : κ) : ρ * (u j-v j)^2 ≤ |F j-G j| + |A-B| * (v j)^2 :=
    e396_profile_norm_aux (le_max_left _ _) (e396_profileDen_pos tag p S t f hρ).le
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (he f j) (he g j)
  have hc : |A-B| ≤ ∑ j ∈ S, |F j-G j| := by
    change |max ρ (∑ j ∈ S, F j) - max ρ (∑ j ∈ S, G j)| ≤ _
    rw [max_comm ρ,max_comm ρ]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hv : (∑ j ∈ S, (v j)^2) ≤ 1 := e396_profilePsi_sum_le tag p S t g hρ
  rw [mul_sum]
  refine (sum_le_sum (fun j (_ : j ∈ S) => hj j)).trans ?_
  rw [sum_add_distrib,← mul_sum,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hc)
end
end

                   
section
open Finset
open scoped BigOperators
noncomputable section

variable {κ : Type*} (tag : κ → ℕ × ℕ) (p : κ → E396Profile)
    {ρ : ℝ} (S : Finset κ) (t : ℕ × ℕ) {f g : E396Profile}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileMass_diff (ρ : ℝ) (hf : E396Profile.Unit f) (hg : E396Profile.Unit g)
    {j : κ} (hj : E396Profile.Unit (p j)) :
    |e396_profileMass tag p ρ t f j - e396_profileMass tag p ρ t g j| ≤
      4 * Real.sqrt (e396_profileDist t.2 f g) := by
  unfold e396_profileMass
  split
  · rw [max_comm (0:ℝ),max_comm (0:ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact e396_profileDist_diff _ hf hg hj
  rw [sub_self,abs_zero]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_diff (hρ : 0 < ρ) (hp : ∀ j ∈ S, E396Profile.Unit (p j))
    (hf : E396Profile.Unit f) (hg : E396Profile.Unit g) {B : ℕ}
    (hB : (e396_profileNear tag p ρ S t f).card ≤ B)
    (hB' : (e396_profileNear tag p ρ S t g).card ≤ B) :
    (∑ j ∈ S, (e396_profilePsi tag p ρ S t f j - e396_profilePsi tag p ρ S t g j)^2) ≤
      16 * (B:ℝ) / ρ * Real.sqrt (e396_profileDist t.2 f g) := by
  classical
  let T := e396_profileNear tag p ρ S t f ∪ e396_profileNear tag p ρ S t g
  let F := e396_profileMass tag p ρ t f
  let G := e396_profileMass tag p ρ t g
  let b := Real.sqrt (e396_profileDist t.2 f g)
  have hc : (T.card:ℝ) ≤ 2*B := by
    exact_mod_cast (card_union_le _ _).trans
      ((Nat.add_le_add hB hB').trans_eq (two_mul _).symm)
  have hs : T ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : (∑ j ∈ T, |F j - G j|) = ∑ j ∈ S, |F j-G j| := by
    refine sum_subset hs ?_
    intro j hj hn
    have hz : F j = 0 := by
      by_contra h
      exact hn (mem_union_left _ (mem_filter.mpr ⟨hj,e396_profileMass_support tag p t f h⟩))
    have hz' : G j = 0 := by
      by_contra h
      exact hn (mem_union_right _ (mem_filter.mpr ⟨hj,e396_profileMass_support tag p t g h⟩))
    rw [hz,hz',sub_self,abs_zero]
  have hu : (∑ j ∈ S, |F j - G j|) ≤ 2*(B:ℝ) * (4*b) := by
    rw [← he]
    refine (sum_le_sum (g:=fun _ => 4*b) (fun j hj =>
      e396_profileMass_diff tag p t ρ hf hg (hp j (hs hj)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ hρ
  refine (e396_profilePsi_norm tag p S t f g hρ).trans
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold b
  field_simp
  ring
end
end

                
section
open Filter MeasureTheory Topology

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_equiv_pairs {α β : Type*} (P : α → β → Prop)
    (hx : ∀ i, ∃! j, P i j) (hy : ∀ j, ∃! i, P i j) :
    ∃ σ : α ≃ β, ∀ i, P i (σ i) := by
  choose x h using fun i => (hx i).exists
  have hb : Function.Bijective x := by
    refine ⟨?_,fun j => ?_⟩
    · intro i j he
      exact (hy (x i)).unique (h i) (by rw [he]; exact h j)
    obtain ⟨i,hi⟩ := (hy j).exists
    exact ⟨i,(hx i).unique (h i) hi⟩
  exact ⟨Equiv.ofBijective x hb,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_equiv_finset_pairs {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop)
    (hx : ∀ i ∈ A, ∃! j, j ∈ B ∧ P i j)
    (hy : ∀ j ∈ B, ∃! i, i ∈ A ∧ P i j) :
    ∃ σ : ↥A ≃ ↥B, ∀ i, P i.val (σ i).val := by
  refine e396_equiv_pairs (fun (i : ↥A) (j : ↥B) => P i.val j.val) (fun i => ?_) (fun j => ?_)
  · obtain ⟨j,⟨hj,hij⟩,hu⟩ := hx i.val i.property
    exact ⟨⟨j,hj⟩,hij,fun k hk => Subtype.ext (hu k.val ⟨k.property,hk⟩)⟩
  obtain ⟨i,⟨hi,hij⟩,hu⟩ := hy j.val j.property
  exact ⟨⟨i,hi⟩,hij,fun k hk => Subtype.ext (hu k.val ⟨k.property,hk⟩)⟩

variable {n K d l : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {S : E396Site → Finset (Fin K)} {g : Fin K → E396Site → E396JetIdx G.w → ℝ}
    {U : Ultrafilter E396Jump} {A B : Finset (Fin K)} {τ : ℝ} {e : E396Jump}
    {f : E396Site → ℕ → ℝ} {v v' : E396Jump → ℕ → ℝ} {z : Fin K → E396Site → ℕ → ℝ}
    {s : E396Sample (U.map E396Jump.x) (E396Site.len H) U (E396Jump.len H)}
    {r : E396Sample (U.map (E396Jump.y H)) (E396Site.len H) U (E396Jump.len H)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetGood.equiv (hx : G.jetGood l H S g e)
    (hy : G.jetGood l H S g (e.rev H)) (hi : e.x.i < e.x.width H) :
    ∃ σ : ↥(S e.x) ≃ ↥(S (e.y H)), ∀ i,
      G.jetEdge l H e (g i.val e.x) (g (σ i).val (e.y H)) ∧
      G.jetEdge l H (e.rev H) (g (σ i).val (e.y H)) (g i.val e.x) := by
  unfold jetGood at hy
  rw [e.y_rev H hi,e.rev_rev H hi] at hy
  refine e396_equiv_finset_pairs (S e.x) (S (e.y H)) (fun i j =>
    G.jetEdge l H e (g i e.x) (g j (e.y H)) ∧ G.jetEdge l H (e.rev H) (g j (e.y H)) (g i e.x))
    (fun i hi => ?_) (fun j hj => ?_)
  · obtain ⟨j,hj,h1,h2,hu,_⟩ := hx i hi
    exact ⟨j,⟨hj,h1,h2⟩,fun k hk => hu k hk.1 hk.2.1⟩
  obtain ⟨i,hi,h1,h2,hu,_⟩ := hy j hj
  exact ⟨i,⟨hi,h2,h1⟩,fun k hk => hu k hk.1 hk.2.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.cross_equiv
    (p : G.Packets d τ (U.map E396Jump.x) (E396Site.len H) f A (G.meshPath H g) z)
    (q : G.Packets d τ (U.map (E396Jump.y H)) (E396Site.len H) f B (G.meshPath H g) z)
    (ht : 0 ≤ τ) (hw : ∀ i,G.w i < d)
    (hf : E396UnitBound f) (hv : E396UnitBound v) (hv' : E396UnitBound v')
    (hs : s.Structured d f v) (hr : r.Structured d f v') (he : E396Distance U (E396Jump.len H) v v' = 0) :
    ∃ σ : ↥A ≃ ↥B, ∀ i, G.Match G U (E396Jump.len H)
      (s.path (G.meshPath H g i.val)) (r.path (G.meshPath H g (σ i).val)) := by
  refine e396_equiv_finset_pairs _ _ _ (p.cross q ht hw hf hf hv hv' hs hr he) ?_
  intro j hj
  obtain ⟨i,⟨hi,hm⟩,hu⟩ :=
    q.cross p ht hw hf hf hv' hv hr hs (by rw [E396Distance.comm,he]) j hj
  exact ⟨i,⟨hi,hm.symm⟩,fun k hk => hu k ⟨hk.1,hk.2.symm⟩⟩
end
end

                   
section
open Finset
open scoped BigOperators
noncomputable section

variable {D a b : ℕ} {f g : E396Profile}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.apply_mod (hf : ∀ i j, f (i+D*j) = f i) (i : ℕ) :
    f (i % D) = f i := by
  simpa only [Nat.mod_add_div] using (hf (i % D) (i/D)).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.apply_congr (hf : ∀ i j, f (i+D*j) = f i) {i j : ℕ}
    (h : i ≡ j [MOD D]) : f i = f j := by
  exact (E396Profile.apply_mod hf i).symm.trans
    ((congrArg f (show i % D = j % D from h)).trans (E396Profile.apply_mod hf j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_expect_affine_mod (ha : Nat.Coprime a D) (b : ℕ) (u : ℕ → ℝ) :
    (𝔼 i ∈ range D, u ((a*i+b) % D)) = 𝔼 i ∈ range D, u i := by
  let e (i : Fin D) : Fin D := ⟨(a*i.val+b) % D,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have he : Function.Injective e := by
    intro i j h
    have hh : a*i.val+b ≡ a*j.val+b [MOD D] := congrArg Fin.val h
    exact Fin.ext (((Nat.ModEq.add_right_cancel' b hh).cancel_left_of_coprime ha.symm).eq_of_lt_of_lt
      i.isLt j.isLt)
  have hs := (Finite.injective_iff_bijective.mp he).surjective
  refine expect_bij (fun i _ => (a*i+b) % D)
    (fun i hi => mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (mem_range.mp hi))))
    (fun _ _ => rfl) ?_ ?_
  · intro i hi j hj h
    exact congrArg Fin.val (he (a₁:=⟨i,mem_range.mp hi⟩) (a₂:=⟨j,mem_range.mp hj⟩) (Fin.ext h))
  intro j hj
  obtain ⟨i,hi⟩ := hs ⟨j,mem_range.mp hj⟩
  exact ⟨i.val,mem_range.mpr i.isLt,congrArg Fin.val hi⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_affine_mod (ha : Nat.Coprime a D) (b : ℕ) (f g : E396Profile) :
    e396_profileDist D (fun i => f ((a*i+b) % D)) (fun i => g ((a*i+b) % D)) =
      e396_profileDist D f g :=
  e396_expect_affine_mod ha b (fun j => e396_unitAvg ((f j-g j)*(f j-g j)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_affine (ha : Nat.Coprime a D) (b : ℕ)
    (hf : ∀ i j, f (i+D*j) = f i) (hg : ∀ i j, g (i+D*j) = g i) :
    e396_profileDist D (fun i => f (a*i+b)) (fun i => g (a*i+b)) = e396_profileDist D f g := by
  simpa only [E396Profile.apply_mod hf,E396Profile.apply_mod hg] using
    e396_profileDist_affine_mod ha b f g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_mul (ha : Nat.Coprime a D)
    (hf : ∀ i j, f (i+D*j) = f i) (hg : ∀ i j, g (i+D*j) = g i) :
    e396_profileDist D (fun i => f (a*i)) (fun i => g (a*i)) = e396_profileDist D f g := by
  simpa only [add_zero] using e396_profileDist_affine ha 0 hf hg
end
end

                 
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_exp {T : ℝ} (hT : 0 ≤ T) :
    1 - T ≤ Real.exp (-T) ∧ Real.exp (-T) ≤ 1 - T + T*T := by
  refine ⟨by linarith only [Real.add_one_le_exp (-T)],?_⟩
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp T) (Real.exp_pos (-T)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  apply le_of_mul_le_mul_left _ (show 0 < T+1 by positivity)
  exact hh.trans (by nlinarith only [pow_nonneg hT 3])

variable {x : E396Site} {H : ℕ → ℕ} {y : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_len_bound (h : x.DecodeSite H) :
    (H x.X:ℝ)^2 ≤ 3 * x.len H := by
  exact_mod_cast (x.len_bounds H ((by decide : 3 ≤ 64).trans h.large)
    h.hsq (mem_range.mpr h.inside)).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_len_pos (h : x.DecodeSite H) :
    (0:ℝ) < x.len H := by
  have hh := h.hp
  have ht : (0:ℝ) < (H x.X:ℝ)^2 := by positivity
  linarith only [h.slide_len_bound,ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_start_pos (h : x.DecodeSite H) :
    (0:ℝ) < x.start H := by
  have hn := (x.node_range H ((by decide : 3 ≤ 64).trans h.large) h.hsq
    (mem_range.mpr h.inside)).1
  have ha : x.A ≤ x.stop H := Nat.le_floor hn
  have hh : H x.X ^ 2 < H x.X ^ 4 :=
    Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide : 1 < 64) h.large) (by decide)
  have he := h.hlen.trans_lt (hh.trans_le (h.fourth.trans (x.X_le_A.trans ha)))
  exact_mod_cast (show 0 < x.start H by have := h.start_len; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_bounds (h : x.DecodeSite H) (hy : y ∈ x.cell H) :
    |e396_slide y (x.T H) 0 - (x.start H:ℝ)| ≤ 6 * H x.X ∧
    |e396_slide y (x.T H) 1 - (x.stop H:ℝ)| ≤ 5 * H x.X := by
  have hh : (1:ℝ) ≤ H x.X := by exact_mod_cast h.hp
  have hlo : x.node H ≤ Real.exp y := by
    exact (Real.exp_log h.node_pos).symm.le.trans (Real.exp_le_exp.mpr hy.1.le)
  have hhi := h.exp_cell hy
  have ht := h.T_bounds.1
  have he := e396_slide_exp ht.le
  have hx := (Real.exp_le_exp.mpr (neg_nonpos.mpr ht.le)).trans_eq Real.exp_zero
  have h₁ := mul_le_mul he.1 hlo h.node_pos.le (Real.exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_right hhi (Real.exp_pos (-x.T H)).le
  have h₃ := mul_le_mul_of_nonneg_left he.2 h.node_pos.le
  have h₄ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (H x.X:ℝ))
  have hs := h.start_bounds
  have hu := h.stop_bounds
  simp only [e396_slide,mul_zero,add_zero,mul_one,abs_le]
  constructor
  · constructor <;> linarith only [hh,h₁,h₂,h₃,h₄,hs,h.second_order]
  · constructor <;> linarith only [hh,hlo,hhi,hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.slideA (x : E396Site) (H : ℕ → ℕ) (y : ℝ) :=
  (e396_slide y (x.T H) 0 - x.start H) / x.len H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.slideB (x : E396Site) (H : ℕ → ℕ) (y : ℝ) :=
  (e396_slide y (x.T H) 1 - e396_slide y (x.T H) 0) / x.len H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_eval (h : x.DecodeSite H) (y t : ℝ) :
    e396_slide y (x.T H) t =
      (x.start H:ℝ) + x.len H * (x.slideA H y + x.slideB H y*t) := by
  have hh := h.slide_len_pos
  unfold slideA slideB e396_slide
  field_simp
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.slide_gap (h : x.DecodeSite H) (hy : y ∈ x.cell H) :
    |x.slideA H y| ≤ 18 / (H x.X:ℝ) ∧
      |x.slideB H y - 1| ≤ 33 / (H x.X:ℝ) := by
  have hp := h.hp
  have hl := h.slide_len_pos
  have ht : (x.start H:ℝ) + x.len H = x.stop H := by exact_mod_cast h.start_len
  obtain ⟨h₁,h₂⟩ := h.slide_bounds hy
  constructor
  · rw [slideA,abs_div,abs_of_pos hl,div_le_div_iff₀ hl (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (H x.X:ℝ))).trans
      (by linarith only [h.slide_len_bound])
  have hh : |e396_slide y (x.T H) 1 - e396_slide y (x.T H) 0 - x.len H| ≤
      11 * H x.X := by
    rw [abs_le]
    constructor <;> linarith only [ht,abs_le.mp h₁,abs_le.mp h₂]
  rw [slideB,div_sub_one hl.ne',abs_div,abs_of_pos hl,div_le_div_iff₀ hl (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (H x.X:ℝ))).trans
    (by linarith only [h.slide_len_bound])
end
end

                 
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

variable {α : Type*} {L : Filter α} {x : α → E396Site} {y : α → ℝ}
    {w : E396Window} {H : ℕ → ℕ} (hH : w.superScale H)

include hH

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.decode_eventually
    (hX : Tendsto (fun z => (x z).X) L w.base)
    (hi : ∀ᶠ z in L, (x z).i < (x z).width H) :
    ∀ᶠ z in L, (x z).DecodeSite H := by
  filter_upwards [hX.eventually (hH.tendsto.eventually_ge_atTop 64),hX.eventually hH.2,
    hX.eventually (w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0)),hi]
    with z hh hx ht hz
  exact ⟨hh,hx,hz,ht⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.slide_site
    (hX : Tendsto (fun z => (x z).X) L w.base)
    (hi : ∀ᶠ z in L, (x z).i < (x z).width H)
    (hy : ∀ᶠ z in L, y z ∈ (x z).cell H) :
    ∃ a b : α → ℝ, Tendsto a L (𝓝 0) ∧ Tendsto b L (𝓝 1) ∧
      ∀ᶠ z in L, 0 < b z ∧ ∀ t : ℝ, e396_slide (y z) ((x z).T H) t =
        ((x z).start H:ℝ) + (x z).len H * (a z + b z*t) := by
  have hd := hH.decode_eventually hX hi
  have ht : Tendsto (fun z => (H (x z).X:ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp (hH.tendsto.comp hX)
  have ha : Tendsto (fun z => (x z).slideA H (y z)) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hd,hy,(ht.const_div_atTop 18).eventually (gt_mem_nhds hε)]
      with z hz hy' h
    rw [Real.dist_eq,sub_zero]
    exact (hz.slide_gap hy').1.trans_lt h
  have hb : Tendsto (fun z => (x z).slideB H (y z)) L (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hd,hy,(ht.const_div_atTop 33).eventually (gt_mem_nhds hε)]
      with z hz hy' h
    rw [Real.dist_eq]
    exact (hz.slide_gap hy').2.trans_lt h
  refine ⟨_,_,ha,hb,?_⟩
  filter_upwards [hd,hb.eventually (lt_mem_nhds zero_lt_one)] with z hz he
  exact ⟨he,hz.slide_eval (y z)⟩
end
end

               
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unslide_of_slide {T z y t : ℝ} (hT : 0 < T) (hz : 0 < z)
    (he : e396_slide y T t = z) :
    e396_unslide T (y - Real.log z) = Set.projIcc (0:ℝ) 1 zero_le_one t := by
  have hh : 0 < 1 - Real.exp (-T) :=
    sub_pos.mpr ((Real.exp_lt_exp.mpr (neg_lt_zero.mpr hT)).trans_eq Real.exp_zero)
  rw [e396_unslide,neg_sub,Real.exp_sub,Real.exp_log hz,← he,e396_slide]
  congr 1
  rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne',add_sub_cancel_left,
    mul_div_cancel_left₀ _ hh.ne']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unslide_affine {a b ε : ℝ} (hε : 0 < ε) (ha : |a| < ε/8)
    (hb : |b-1| < ε/8) (h : 1/2 < b) (t : E396Unit) :
    dist (Set.projIcc (0:ℝ) 1 zero_le_one (((t:ℝ)-a)/b)) t < ε := by
  have hp := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul
    (((t:ℝ)-a)/b) (t:ℝ)
  rw [Set.projIcc_val,NNReal.coe_one,one_mul,Real.dist_eq] at hp
  refine hp.trans_lt ?_
  have h0 : 0 < b := by linarith only [h]
  rw [div_sub' h0.ne',abs_div,abs_of_pos h0,div_lt_iff₀ h0]
  have h₁ := mul_le_mul_of_nonneg_right t.property.2 (abs_nonneg (b-1))
  have h₂ : |(t:ℝ)-a-b*t| ≤ |b-1| + |a| := by
    rw [show (t:ℝ)-a-b*t = t*(1-b)-a by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg t.property.1,abs_sub_comm (1:ℝ)]
    exact add_le_add (by simpa only [one_mul] using h₁) le_rfl
  linarith only [h₂,ha,hb,hε,mul_lt_mul_of_pos_left h hε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.unslide_site {α : Type*} {L : Filter α}
    {x : α → E396Site} {y : α → ℝ} {w : E396Window} {H : ℕ → ℕ}
    (hH : w.superScale H) (hX : Tendsto (fun z => (x z).X) L w.base)
    (hi : ∀ᶠ z in L, (x z).i < (x z).width H)
    (hy : ∀ᶠ z in L, y z ∈ (x z).cell H)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in L, ∀ n : ℕ, n < (x z).len H →
      dist (e396_unslide ((x z).T H)
          (y z - Real.log (((x z).start H:ℝ)+n)))
        (e396_unitPoint n ((x z).len H)) < ε := by
  obtain ⟨a,b,ha,hb,hc⟩ := hH.slide_site hX hi hy
  have he : 0 < ε/8 := by positivity
  filter_upwards [hH.decode_eventually hX hi,hc,(Metric.tendsto_nhds.mp ha) _ he,
    (Metric.tendsto_nhds.mp hb) _ he,hb.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with z hd hz h₁ h₂ h₃ n hn
  rw [Real.dist_eq,sub_zero] at h₁
  rw [Real.dist_eq] at h₂
  let t := e396_unitPoint n ((x z).len H)
  have heq : e396_slide (y z) ((x z).T H) (((t:ℝ)-a z)/b z) =
      ((x z).start H:ℝ)+n := by
    rw [hz.2,mul_div_cancel₀ _ hz.1.ne',add_sub_cancel,show (t:ℝ) = _ from e396_unitPoint_val hn,
      mul_div_cancel₀ _ hd.slide_len_pos.ne']
  have hp := hd.slide_start_pos
  rw [e396_unslide_of_slide hd.T_bounds.1 (by positivity) heq]
  exact e396_unslide_affine hε h₁ h₂ h₃ t
end
end

               
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.exponent (P : E396Mesh.Field H) (d : ℕ) := P.G.rjExponent 3 d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.trial (P : E396Mesh.Field H) (i : Fin P.c) (j : ℕ) :=
  P.G.trial (E396Site.len H) (P.path i) j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.error (P : E396Mesh.Field H) (i : Fin P.c)
    (U : Ultrafilter E396Site) (j : ℕ) :=
  E396Distance U (E396Site.len H) (P.z i) (P.trial i j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.Has.small {U : Ultrafilter E396Site} (hp : P.Has d f U)
    {i : Fin P.c} (hi : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) (ε : ℝ) (he : 0 < ε) :
    ∃ j, P.error i U j < ε := by
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨x,hx,h⟩ := (hA.and hi).exists
  rw [hx] at h
  obtain ⟨p,hp',he'⟩ := (hp.project i h).approx _ (half_pos he)
  obtain ⟨j,hj⟩ := hp'.trial_le (P.unit i) (half_pos he)
  exact ⟨j,hj.trans_lt ((add_lt_add_left he' _).trans_eq (add_halves ε))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Mesh.Field.Corrections (P : E396Mesh.Field H) :=
  Fin P.c → E396Site → P.G.JetCorrection

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Lifted
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (d : ℕ) (P : E396Mesh.Field H) (A : P.Corrections) : Prop where
  valid : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ N k, 0 < N →
    ∀ᶠ x in (U : Filter E396Site), ∀ i, (A i x).Valid x.X (P.exponent d) N k
  along : ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ l,
    ∀ᶠ e in (V : Filter E396Jump), ∀ i ∈ P.S e.x, ∀ j ∈ P.S (e.y H),
      P.G.jetEdge l H e (P.g i e.x) (P.g j (e.y H)) →
      (A i e.x).Along (A j (e.y H)) d l H e (P.g i e.x) (P.g j (e.y H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.lifted
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P) (hs : w.slowScale H) :
    ∃ A : P.Corrections, E396Mesh.Lifted hH hQ d P A := by
  obtain ⟨A,ha,hb⟩ := hQ.jet_corrections hH hs P.ordered
    (fun i => (hc.weight i).le) P.small hc.good
  exact ⟨A,ha,hb⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Frame (P : E396Mesh.Field H) where
  A : P.Corrections
  label : Fin P.c → E396Site → ℕ

variable (B : E396Mesh.Frame P)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.D (i : Fin P.c) (x : E396Site) := (B.A i x).period

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.model (i : Fin P.c) (x : E396Site) (y : ℝ) (a j : ℕ) : E396Profile :=
  (B.A i x).slide H (P.g i x) x y a j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.profile (i : Fin P.c) (x : E396Site) (y : ℝ) (a : ℕ) : E396Profile :=
  fun r => B.model i x y a (B.label i x) (r % B.D i x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.profile_unit (i : Fin P.c) (x : E396Site) (y : ℝ) (a : ℕ) :
    E396Profile.Unit (B.profile i x y a) :=
  fun _ _ => (B.A i x).slide_bound _ _ _ _ _ _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.model_unit (i : Fin P.c) (x : E396Site) (y : ℝ) (a j : ℕ) :
    E396Profile.Unit (B.model i x y a j) :=
  fun _ _ => (B.A i x).slide_bound _ _ _ _ _ _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.profile_period (i : Fin P.c) (x : E396Site) (y : ℝ) (a r k : ℕ) :
    B.profile i x y a (r+B.D i x*k) = B.profile i x y a r := by
  simp only [profile,Nat.add_mul_mod_self_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.Fits (U : Ultrafilter E396Site) (i : Fin P.c) : Prop :=
  ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in (U : Filter E396Site), ∀ y ∈ x.cell H,
    ∀ a ∈ e396_sel_units (B.D i x),
      |e396_profileDist (B.D i x) (B.profile i x y a) (B.model i x y a j) - P.error i U j| < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Tracked
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (d : ℕ) (P : E396Mesh.Field H) (B : E396Mesh.Frame P) : Prop where
  lift : E396Mesh.Lifted hH hQ d P B.A
  fits : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ i,
    (∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) → B.Fits U i
end
end

                    
section
open Filter Finset Topology
noncomputable section

variable {n : ℕ} (G : E396Nil (Fin n))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.monomObs (j : ℕ) (t : E396Unit) (a i s : ℕ) (x : Fin n → ℝ) :=
  (G.trialPlot j).obs (t,(a:ZMod (G.trialPlot j).D)*i - s,
    (G.rescale (j.unpair.1+1)).proj ((G.rescaleCover (j.unpair.1+1)).F.symm x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_lift (j : ℕ) {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hj : j.unpair.1+1 ∣ d) (hm : (G.trialPlot j).D ∣ M) :
    ∃ f : C(E396Unit × ZMod M × (G.rescale d).Space,ℝ), ∀ (t : E396Unit) (a i s : ℕ)
      (x : Fin n → ℝ), G.monomObs j t a i s x = f (t,(a:ZMod M)*i - s,
        (G.rescale d).proj ((G.rescaleCover d).F.symm x)) := by
  obtain ⟨π,hπ,he⟩ := G.larger_cover (Nat.succ_pos _) hd hj
  let p := G.trialPlot j
  refine ⟨(p.pull π hπ).change hM hm,fun t a i s x => ?_⟩
  change G.monomObs j t a i s x =
    p.obs (t,ZMod.castHom hm (ZMod p.D) ((a:ZMod M)*i - s),
      π ((G.rescale d).proj ((G.rescaleCover d).F.symm x)))
  rw [map_sub,map_mul,map_natCast,map_natCast,map_natCast,he]
  rfl

                                                                               
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_pair (j k : ℕ) :
    ∃ (d : ℕ) (p : (G.rescale d).Plot), ∀ (t : E396Unit) (a i s : ℕ)
      (x : Fin n → ℝ), G.monomObs j t a i s x - G.monomObs k t a i s x =
        p.obs (t,(a:ZMod p.D)*i - s, (G.rescale d).proj ((G.rescaleCover d).F.symm x)) := by
  let d := (j.unpair.1+1)*(k.unpair.1+1)
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let M := (G.trialPlot j).D*(G.trialPlot k).D
  have hM : 0 < M := Nat.mul_pos (G.trialPlot j).pos (G.trialPlot k).pos
  obtain ⟨f,hf⟩ := G.monom_lift j hd hM (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨g,hg⟩ := G.monom_lift k hd hM (dvd_mul_left _ _) (dvd_mul_left _ _)
  refine ⟨d,⟨M,hM,f-g⟩,fun t a i s x => ?_⟩
  rw [hf,hg]
  rfl

variable {G} {α : Type} {U : Ultrafilter α} {N : α → ℕ} {u : α → ℝ → Fin n → ℝ}
    {a s : α → ℕ} {f q : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_grid_energy {d : ℕ} (p : (G.rescale d).Plot) [NeZero p.D]
    (hs : G.Strong U N u) (hN : Tendsto N (U : Filter α) atTop)
    (hu : ∀ X, G.Seq (u X)) (σ : Equiv.Perm (ZMod p.D))
    (hσ : ∀ᶠ X in (U : Filter α), ∀ i : ℕ, (a X:ZMod p.D)*i - s X = σ (i:ZMod p.D))
    (he : ∀ X i, i < N X → f X i - q X i =
      p.obs (e396_unitPoint i (N X),(a X:ZMod p.D)*i - s X,
        (G.rescale d).proj (G.unscale d u X i))) :
    E396Distance U N f q = (G.rescale d).productAvg p.D (p.obs * p.obs) := by
  have hc : E396Close U N (f-q)
      (fun X => (p.permute σ).eval (N X) (G.unscale d u X)) := by
    intro ε hε
    filter_upwards [hσ] with X hx i hi
    have hh := he X i hi
    rw [hx] at hh
    change (f-q) X i = (p.permute σ).eval (N X) (G.unscale d u X) i at hh
    rw [hh,sub_self,abs_zero]
    exact hε.le
  let : NeZero (p.permute σ).D := ⟨(p.permute σ).pos.ne'⟩
  rw [E396Distance,E396Inner.congr hc hc ((p.permute σ).bound _ _ _) ((p.permute σ).bound _ _ _)]
  exact ((p.permute σ).self_inner (hs.rescale d).noFlat hN (E396Nil.unscale_seq hu d)).trans
    (p.permute_avg σ)
end
end

                  
section
open Filter Finset Topology
noncomputable section

variable {α : Type*} {n m : ℕ} {G : E396Nil (Fin n)} {U : Ultrafilter α}
    {A : α → G.JetCorrection} {a D X : α → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_perm_trial {k : ℕ} (hk : 0 < k)
    (hdiv : ∀ᶠ x in (U : Filter α), k ∣ D x)
    (ha : ∀ᶠ x in (U : Filter α), a x ∈ e396_sel_units (D x)) (b : α → ℕ) :
    ∃ σ : Equiv.Perm (ZMod k), ∀ᶠ x in (U : Filter α), ∀ r : ℕ,
      (a x : ZMod k)*r-b x = σ (r:ZMod k) := by
  let : NeZero k := ⟨hk.ne'⟩
  let f (x : α) : ZMod k × ZMod k := (a x,b x)
  have he : ∃ z, ∀ᶠ x in (U : Filter α), f x = z := by
    by_contra! h
    obtain ⟨x,hx⟩ := (eventually_all.mpr h).exists
    exact hx _ rfl
  obtain ⟨z,hz⟩ := he
  obtain ⟨x,hx,hkx,hax⟩ := (hz.and (hdiv.and ha)).exists
  have hc : Nat.Coprime (a x) k := (e396_sel_units_mem.mp hax).2.of_dvd_right hkx
  let σ := (ZMod.unitOfCoprime (a x) hc).mulLeft.trans (Equiv.addRight (-(b x : ZMod k)))
  refine ⟨σ,?_⟩
  filter_upwards [hz] with y hy r
  have he' := hy.trans hx.symm
  have h₁ : (a y : ZMod k) = a x := congrArg Prod.fst he'
  have h₂ : (b y : ZMod k) = b x := congrArg Prod.snd he'
  rw [h₁,h₂,sub_eq_add_neg]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.slide_periodic {A : G.JetCorrection} {X N k : ℕ}
    (hv : A.Valid X m N k) (H : ℕ → ℕ) (g : E396JetIdx G.w → ℝ)
    (x : E396Site) (y : ℝ) (a j : ℕ) (hd : G.rescaleDegree (j.unpair.1+1) ∣ N)
    (hp : (G.trialPlot j).D ∣ A.period) (r s : ℕ) :
    A.slide H g x y a j (r+A.period*s) = A.slide H g x y a j r := by
  ext t
  let d := j.unpair.1+1
  have he : r+A.period*s ≡ r [MOD A.period] := by simp [Nat.ModEq]
  have hv' := ((hv.slideV_period hd a).left_const
    ((G.rescaleCover d).F.symm (A.slideH H g x y t))).congr_natural he
  unfold slide
  dsimp only [ContinuousMap.coe_mk]
  rw [Cover.symm_mul,Cover.symm_mul,hv',(ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hp)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_periodic_map
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter α), (A x).Valid (X x) m N k)
    (H : ℕ → ℕ) (g : α → E396JetIdx G.w → ℝ) (s : α → E396Site)
    (y : α → ℝ) (a : α → ℕ) (j : ℕ) :
    ∀ᶠ x in (U : Filter α), ∀ i l : ℕ, (A x).slide H (g x) (s x) (y x) (a x) j (i+(A x).period*l) =
      (A x).slide H (g x) (s x) (y x) (a x) j i := by
  filter_upwards [hv _ 1 (G.rescaleDegree_pos (j.unpair.1+1)),hv _ 1 (G.trialPlot j).pos]
    with x h₁ h₂
  exact h₁.slide_periodic H (g x) (s x) (y x) (a x) j dvd_rfl h₂.multiple

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_eval_map
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter α), (A x).Valid (X x) m N k)
    (ha : ∀ᶠ x in (U : Filter α), a x ∈ e396_sel_units (A x).period)
    (H : ℕ → ℕ) (g : α → E396JetIdx G.w → ℝ) (s : α → E396Site)
    (y : α → ℝ) (j : ℕ) :
    ∃ σ : Equiv.Perm (ZMod (G.trialPlot j).D),
      E396Close (e396_gridUltra U) (e396_gridLength (fun x => (A x).period))
        (e396_gridEval (fun x => (A x).period) (fun x => (A x).slide H (g x) (s x) (y x) (a x) j))
        (fun XJ => ((G.trialPlot j).permute σ).eval
          (e396_gridLength (fun x => (A x).period) XJ)
          (G.unscale (j.unpair.1+1)
            (G.gridOrbit (fun x => (A x).period)
              (fun x => (A x).slideH H (g x) (s x) (y x)) (fun x => (A x).slideV (a x))) XJ)) := by
  obtain ⟨σ,hσ⟩ := e396_sel_perm_trial (G.trialPlot j).pos
    ((hv _ 1 (G.trialPlot j).pos).mono (fun _ hx => hx.multiple)) ha (fun x => (s x).start H)
  refine ⟨σ,?_⟩
  intro ε hε
  rw [e396_gridUltra_eventually]
  filter_upwards [hσ] with x hx
  refine Eventually.of_forall fun J i hi => ?_
  unfold e396_gridEval slide Plot.eval unscale gridOrbit Plot.permute
  dsimp only [ContinuousMap.coe_mk]
  rw [hx i,e396_unitPoint_val hi,sub_self,abs_zero]
  exact hε.le

section
variable {U : Ultrafilter E396Site} {A : E396Site → G.JetCorrection} {a : E396Site → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_periodic
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (H : ℕ → ℕ) (g : E396Site → E396JetIdx G.w → ℝ) (y : E396Site → ℝ)
    (a : E396Site → ℕ) (j : ℕ) :
    ∀ᶠ x in (U : Filter E396Site), ∀ i l : ℕ, (A x).slide H (g x) x (y x) (a x) j (i+(A x).period*l) =
      (A x).slide H (g x) x (y x) (a x) j i :=
  slide_periodic_map hv H g id y a j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_eval
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (A x).period)
    (H : ℕ → ℕ) (g : E396Site → E396JetIdx G.w → ℝ) (y : E396Site → ℝ) (j : ℕ) :
    ∃ σ : Equiv.Perm (ZMod (G.trialPlot j).D),
      E396Close (e396_gridUltra U) (e396_gridLength (fun x => (A x).period))
        (e396_gridEval (fun x => (A x).period) (fun x => (A x).slide H (g x) x (y x) (a x) j))
        (fun XJ => ((G.trialPlot j).permute σ).eval
          (e396_gridLength (fun x => (A x).period) XJ)
          (G.unscale (j.unpair.1+1)
            (G.gridOrbit (fun x => (A x).period)
              (fun x => (A x).slideH H (g x) x (y x)) (fun x => (A x).slideV (a x))) XJ)) :=
  slide_eval_map hv ha H g id y j

end
end
end

                    
section
open Filter Finset Topology
noncomputable section

variable {α : Type} {n m : ℕ} {G : E396Nil (Fin n)} {U : Ultrafilter α}
    {N : α → ℕ} {u : α → ℝ → Fin n → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trial_monom (N : α → ℕ) (u : α → ℝ → Fin n → ℝ) (j : ℕ) (x : α) (i : ℕ) :
    G.trial N u j x i = G.monomObs j (e396_unitPoint i (N x)) 1 i 0 (u x i) := by
  rw [monomObs,Nat.cast_one,one_mul,Nat.cast_zero,sub_zero]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_trial_energy {j k d : ℕ} (p : (G.rescale d).Plot) [NeZero p.D]
    (hp : ∀ (t : E396Unit) (a i s : ℕ) (x : Fin n → ℝ),
      G.monomObs j t a i s x - G.monomObs k t a i s x =
        p.obs (t,(a:ZMod p.D)*i - s,(G.rescale d).proj ((G.rescaleCover d).F.symm x)))
    (hs : G.Strong U N u) (hN : Tendsto N (U : Filter α) atTop) (hu : ∀ X, G.Seq (u X)) :
    E396Distance U N (G.trial N u j) (G.trial N u k) =
      (G.rescale d).productAvg p.D (p.obs * p.obs) := by
  refine E396Nil.monom_grid_energy (a:=fun _ => 1) (s:=fun _ => 0)
    p hs hN hu (Equiv.refl _) (Eventually.of_forall fun _ _ => by simp) ?_
  intro X i _
  rw [trial_monom,trial_monom]
  exact hp _ _ _ _ _

variable {H : ℕ → ℕ} {A : α → G.JetCorrection} {g : α → E396JetIdx G.w → ℝ}
    {a : α → ℕ} {y : α → ℝ} {S : α → E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_grid_monom (XJ : α × ℕ) (j i : ℕ)
    (hi : i < e396_gridLength (fun x => (A x).period) XJ) :
    e396_gridEval (fun x => (A x).period)
      (fun x => (A x).slide H (g x) (S x) (y x) (a x) j) XJ i =
    G.monomObs j (e396_unitPoint i (e396_gridLength (fun x => (A x).period) XJ))
      (a XJ.1) i ((S XJ.1).start H)
      (G.gridOrbit (fun x => (A x).period)
        (fun x => (A x).slideH H (g x) (S x) (y x)) (fun x => (A x).slideV (a x)) XJ i) := by
  unfold e396_gridEval slide monomObs gridOrbit
  dsimp only [ContinuousMap.coe_mk]
  rw [e396_unitPoint_val hi]

section
variable {U : Ultrafilter E396Site} {A : E396Site → G.JetCorrection}
    {g : E396Site → E396JetIdx G.w → ℝ} {a : E396Site → ℕ} {y : E396Site → ℝ}

                                                                            
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_dist
    (hg : G.Strong U (E396Site.len H) (fun x t =>
      e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)))
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (A x).period)
    (hs : ∃ b c : E396Site → ℝ, Tendsto b (U : Filter E396Site) (𝓝 0) ∧
      Tendsto c (U : Filter E396Site) (𝓝 1) ∧ ∀ᶠ x in (U : Filter E396Site), 0 < c x ∧
        ∀ t : ℝ, e396_slide (y x) (x.T H) t = (x.start H:ℝ) + x.len H * (b x + c x*t))
    (j k : ℕ) :
    Tendsto (fun x => e396_profileDist (A x).period
      ((A x).slide H (g x) x (y x) (a x) j)
      ((A x).slide H (g x) x (y x) (a x) k)) (U : Filter E396Site)
      (𝓝 (E396Distance U (E396Site.len H)
        (G.trial (E396Site.len H) (fun x t =>
          e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)) j)
        (G.trial (E396Site.len H) (fun x t =>
          e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)) k))) := by
  let D := fun x => (A x).period
  let F := fun l x => (A x).slide H (g x) x (y x) (a x) l
  let u := fun (x : E396Site) (t : ℝ) => e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)
  have su (x) : G.Seq (u x) := by
    simpa only [u,one_mul,add_comm] using (G.rjSeq (g x)).reparam 1 (((x.start H:ℤ):ℝ))
  have hf (l) : ∀ᶠ x in (U : Filter E396Site), E396Profile.Unit (F l x) :=
    Eventually.of_forall fun x i t => (A x).slide_bound H (g x) x (y x) (a x) l i t
  have ht := e396_grid_distance_tendsto (D:=D) (F:=F j) (J:=F k)
    (slide_periodic hv H g y a j) (slide_periodic hv H g y a k) (hf j) (hf k)
  obtain ⟨d,p,hp⟩ := G.monom_pair j k
  let : NeZero p.D := ⟨p.pos.ne'⟩
  have hu := E396Nil.monom_trial_energy p hp hg hN su
  have hd : ∀ᶠ x in (U : Filter E396Site), 0 < D x :=
    (hv _ 1 zero_lt_one).mono fun _ hx => hx.pos
  have hdiv : ∀ᶠ x in (U : Filter E396Site), p.D ∣ D x :=
    (hv _ 1 p.pos).mono fun _ hx => hx.multiple
  obtain ⟨σ,hσ⟩ := e396_sel_perm_trial p.pos hdiv ha (E396Site.start H)
  have he : ∀ᶠ XJ in (e396_gridUltra U : Filter (E396Site × ℕ)), ∀ i : ℕ,
      (a XJ.1:ZMod p.D)*i - XJ.1.start H = σ (i:ZMod p.D) := by
    rw [e396_gridUltra_eventually]
    exact hσ.mono fun _ hx => Eventually.of_forall fun _ => hx
  have hh (x) := (A x).slideH_seq H (g x) x (y x)
  have hh' (x) := (A x).slideV_seq (a x)
  have hgrid : E396Distance (e396_gridUltra U) (e396_gridLength D)
      (e396_gridEval D (F j)) (e396_gridEval D (F k)) =
      (G.rescale d).productAvg p.D (p.obs*p.obs) := by
    refine E396Nil.monom_grid_energy (a:=fun XJ => a XJ.1) (s:=fun XJ => XJ.1.start H)
      p (slide_strong hg hN hv ha hs) (e396_gridLength_atTop hd) (E396Nil.gridOrbit_seq hh hh' D)
      σ he ?_
    intro XJ i hi
    have hl (l) := slide_grid_monom (A:=A) (H:=H) (g:=g) (a:=a) (S:=id) (y:=y) XJ l i hi
    exact (congrArg₂ (· - ·) (hl j) (hl k)).trans (hp _ _ _ _ _)
  rw [hgrid,← hu] at ht
  exact ht

end
end
end

                  
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.diff_sq {α : Type*} (U : Ultrafilter α) (N : α → ℕ)
    {f g h : α → ℕ → ℝ} (hf : E396UnitBound f) (hg : E396UnitBound g) (hh : E396UnitBound h) :
    |E396Distance U N f h - E396Distance U N g h|^2 ≤ 16 * E396Distance U N f g := by
  let d := E396Distance U N f h - E396Distance U N g h
  have he : 2*d*(E396Distance U N f h - E396Distance U N g h) ≤
      d^2 + 16 * E396Distance U N f g := by
    have hu := E396Distance.tendsto (hf.bound U N) (hh.bound U N)
    have hv := E396Distance.tendsto (hg.bound U N) (hh.bound U N)
    have hw := E396Distance.tendsto (hf.bound U N) (hg.bound U N)
    refine le_of_tendsto_of_tendsto ((hu.sub hv).const_mul (2*d))
      ((hw.const_mul 16).const_add (d^2)) (Eventually.of_forall fun X => ?_)
    dsimp only
    rcases Nat.eq_zero_or_pos (N X) with hX|hX
    · simp [hX,sq_nonneg]
    have hc : d^2 = 𝔼 _i ∈ range (N X), d^2 := (expect_const ⟨0,mem_range.mpr hX⟩ _).symm
    rw [← expect_sub_distrib,mul_expect,hc,mul_expect,← expect_add_distrib]
    apply expect_le_expect
    intro i _
    simpa only [sq] using e396_profile_square_aux d _ _ _ (hf X i) (hg X i) (hh X i)
  rw [sq_abs]
  unfold d at he
  linarith only [he]

variable {w : E396Window} {H : ℕ → ℕ} {P : E396Mesh.Field H}
    {d : ℕ} {U : Ultrafilter E396Site} (B : E396Mesh.Frame P) {i : Fin P.c}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.uniform_dist (hH : w.superScale H)
    (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hg : P.G.Strong U (E396Site.len H) (P.path i))
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (B.A i x).Valid x.X (P.exponent d) N k)
    (j k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in (U : Filter E396Site), ∀ y ∈ x.cell H, ∀ a ∈ e396_sel_units (B.D i x),
      |e396_profileDist (B.D i x) (B.model i x y a j) (B.model i x y a k) -
        E396Distance U (E396Site.len H) (P.trial i j) (P.trial i k)| < ε := by
  classical
  by_contra hn
  let R (x : E396Site) (y : ℝ) (a : ℕ) := y ∈ x.cell H ∧ a ∈ e396_sel_units (B.D i x) ∧
    ε ≤ |e396_profileDist (B.D i x) (B.model i x y a j) (B.model i x y a k) -
      E396Distance U (E396Site.len H) (P.trial i j) (P.trial i k)|
  have he : ∀ᶠ x in (U : Filter E396Site), ∃ y a, R x y a := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with x hx
    push Not at hx
    obtain ⟨y,hy,a,ha,hh⟩ := hx
    exact ⟨y,a,hy,ha,hh⟩
  choose! y a ha using fun x (hx : ∃ y a, R x y a) => hx
  have hu : ∀ᶠ x in (U : Filter E396Site), R x (y x) (a x) := he.mono fun x hx => ha x hx
  have hs := hH.slide_site (x:=id) (y:=y) hX hi (hu.mono fun x hx => hx.1)
  have ht := E396Nil.JetCorrection.slide_dist (H:=H) (G:=P.G) (g:=P.g i) (a:=a) (A:=B.A i)
    hg hN hv (hu.mono fun _ hx => hx.2.1) hs j k
  obtain ⟨x,hx,hx'⟩ := (hu.and ((Metric.tendsto_nhds.mp ht) _ hε)).exists
  rw [Real.dist_eq] at hx'
  exact hx.2.2.not_gt hx'
end
end

              
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}

    {V : E396Site → Fin J → I → U → ℂ}
open scoped Classical
variable {Q : ℕ → Finset ℕ} {err : E396Jump → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.cellCost (H : ℕ → ℕ) (err : E396Jump → ℝ) (p q : ℕ) (x : E396Site) : ℝ :=
  (∑ u : Fin 3, err ⟨x,p,q,u⟩) + 4 * (if ¬ x.core H then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cellCost_nonneg (hε : ∀ e ∈ E396Jump.box H Q X, 0 ≤ err e)
    {p q : ℕ} (hp : p ∈ Q X) (hq : q ∈ Q X) (x : E396Site) (hx : x ∈ E396Site.box H X) :
    0 ≤ cellCost H err p q x :=
  (add_nonneg) (sum_nonneg fun _ _ => hε _ ((E396Jump.mem_box H Q X _).mpr ⟨hx,hp,hq⟩))
    (mul_nonneg (by norm_num) (by split <;> norm_num))

variable [Fintype I] [Fintype U]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.loss_density (π : ℕ → Equiv.Perm U) (h0 : 0 < H X) (hX : H X ≤ X)
    (hJ : 0 < J) (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (htr : ∀ x ∈ E396Site.box H X, x.core H →
      ∀ p ∈ Q X, ∀ q ∈ Q X, ∀ t ∈ x.cell H,
      ∃ u : Fin 3, t + (Real.log q - Real.log p) ∈ ((E396Jump.mk x p q u).y H).cell H)
    (hε : ∀ e ∈ E396Jump.box H Q X, 0 ≤ err e)
    (hδ : ∀ e ∈ E396Jump.box H Q X, e.x.core H → ∀ b c : Fin J, ∀ t ∈ e.x.subcell H b,
      t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
      ∑ i, ∑ u, ‖V e.x b i (π e.p u) - V (e.y H) c i (π e.q u)‖^2 ≤ err e)
    {p q : ℕ} (hp : p ∈ Q X) (hq : q ∈ Q X) (t : ℝ) (ht : t ∈ domain X) :
    e396_mellin_density
      (move (π p) 0 (signal H X V) - move (π q) (Real.log q - Real.log p) (signal H X V))
        (t : AddCircle (L X)) ≤
      intervalCost (Real.log (e396_B X)) (Real.log X + L X) 4 t +
      ∑ x ∈ E396Site.box H X, intervalCost (x.base H) (x.base H + x.pitch H) (cellCost H err p q x) t := by
  let D := move (π p) 0 (signal H X V) - move (π q) (Real.log q - Real.log p) (signal H X V)
  have he : e396_mellin_density D (t : AddCircle (L X)) ≤ 4 := by
    refine density_diff ?_ ?_ <;> rw [move_density] <;> exact signal_density hV _
  have hn := cellCost_nonneg hε hp hq
  have hs : ∀ x ∈ E396Site.box H X,
      0 ≤ intervalCost (x.base H) (x.base H + x.pitch H) (cellCost H err p q x) t :=
    fun x hx => intervalCost_nonneg (hn x hx) _ _ _
  by_cases ht' : Real.log (e396_B X) < t
  · rw [intervalCost_eq (show t ∈ Set.Ioc (Real.log (e396_B X)) (Real.log X + L X) from ⟨ht',ht.2⟩)]
    exact he.trans (le_add_of_nonneg_right (sum_nonneg hs))
  obtain ⟨x,hx,hc⟩ := cover h0 hX (show t ∈ arc X from ⟨ht.1,not_lt.mp ht'⟩)
  have hh := single_le_sum hs hx
  rw [intervalCost_eq hc] at hh
  refine le_trans ?_ (hh.trans (le_add_of_nonneg_left (intervalCost_nonneg (by norm_num) _ _ _)))
  have hm (r : Fin 3) : (E396Jump.mk x p q r) ∈ E396Jump.box H Q X :=
    (E396Jump.mem_box H Q X _).mpr ⟨hx,hp,hq⟩
  have hn' (r : Fin 3) (_ : r ∈ univ) := hε _ (hm r)
  by_cases hi : x.core H
  · obtain ⟨r,hr⟩ := htr x hx hi p hp q hq t hc
    let e := E396Jump.mk x p q r
    obtain ⟨b,hb⟩ := x.subcell_cover H hJ hc
    obtain ⟨c,hc'⟩ := (e.y H).subcell_cover H hJ hr
    have hu := hδ e (hm r) hi b c t hb hc'
    rw [cellCost,ite_eq_right (not_not.mpr hi),mul_zero,add_zero]
    refine le_trans ?_ (hu.trans (single_le_sum hn' (mem_univ r)))
    simp only [e396_mellin_density,Fintype.sum_prod_type,Pi.sub_apply,move,
      ← AddCircle.coe_add,add_zero,signal_eq V hx hb,signal_eq V (e.y_box hx) hc']
    exact le_rfl
  · refine he.trans ?_
    rw [cellCost,ite_eq_left hi,mul_one]
    exact le_add_of_nonneg_left (sum_nonneg hn')
end
end

                    
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}

    {V : E396Site → Fin J → I → U → ℂ}
variable [Fintype I] [Fintype U] [Fact (0 < L X)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.change_density (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    {h : ℝ} (hh : 0 ≤ h) (t : ℝ) (ht : t ∈ domain X) :
    e396_mellin_density (e396_mellin_shift (signal H X V) h - signal H X V) (t : AddCircle (L X)) ≤
      intervalCost (Real.log X + L X - h) (Real.log X + L X) 4 t +
      ∑ z ∈ ends H X J, intervalCost (endAt H J z - h) (endAt H J z) 4 t := by
  let v : AddCircle (L X) := t
  have he : e396_mellin_density (e396_mellin_shift (signal H X V) h - signal H X V) v ≤ 4 :=
    density_diff (F:=e396_mellin_shift (signal H X V) h)
      (signal_density hV (v + (h : AddCircle (L X)))) (signal_density hV v)
  have hn : ∀ a b, 0 ≤ intervalCost a b 4 t := fun _ _ => intervalCost_nonneg (by norm_num) _ _ _
  have hs : ∀ z ∈ ends H X J, 0 ≤ intervalCost (endAt H J z - h) (endAt H J z) 4 t :=
    fun _ _ => hn _ _
  by_cases hend : t ∈ Set.Ioc (Real.log X + L X - h) (Real.log X + L X)
  · rw [intervalCost_eq hend]
    exact he.trans (le_add_of_nonneg_right (sum_nonneg hs))
  by_cases hf : ∃ z ∈ ends H X J, t ∈ Set.Ioc (endAt H J z - h) (endAt H J z)
  · obtain ⟨z,hz,hz'⟩ := hf
    have hu := single_le_sum hs hz
    rw [intervalCost_eq hz'] at hu
    exact he.trans (hu.trans (le_add_of_nonneg_left (hn _ _)))
  push Not at hf
  refine le_trans (le_of_eq ?_) (add_nonneg (hn _ _) (sum_nonneg hs))
  simp only [e396_mellin_density,Pi.sub_apply,e396_mellin_shift,steady V hh ht hend hf,
    sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.change_energy (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    {h : ℝ} (hh : 0 ≤ h) :
    L X * e396_mellin_energy (e396_mellin_shift (signal H X V) h - signal H X V) ≤
      (1 + ((ends H X J).card:ℝ)) * (4*h) := by
  have hf := (e396_mellin_shift_L2 (signal_L2 hV) h).sub (signal_L2 hV)
  refine (energy_cover hf (a:=Real.log X + L X - h) (b:=Real.log X + L X) (c:=4)
    (s:=ends H X J) (A:=fun z => endAt H J z - h) (B:=endAt H J) (C:=fun _ => 4)
    (sub_le_self _ hh) (by norm_num) (fun _ _ => sub_le_self _ hh)
    (fun _ _ => by norm_num) (change_density hV hh)).trans ?_
  simp only [sub_sub_cancel,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.derivativeCost (H : ℕ → ℕ) (X J : ℕ) : ℝ :=
  1 + 2 * ((E396Site.box H X).card:ℝ) * J

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_derivative (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (hJ : 0 < J) (N : ℕ) (hN : 0 < N) :
    e396_mellin_energy (e396_mellin_shift (signal H X V) (L X / (4*N)) - signal H X V)
      ≤ derivativeCost H X J / N := by
  have hp := L_pos X
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ hp
  refine (change_energy hV (show 0 ≤ L X / (4*N:ℝ) by positivity)).trans ?_
  rw [ends_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,derivativeCost]
  have hc : 1 + ((E396Site.box H X).card:ℝ) * (J+1:ℝ) ≤
      1 + 2 * ((E396Site.box H X).card:ℝ) * J := by
    linarith [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) (E396Site.box H X).card)]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
end
end

              
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}

    {V : E396Site → Fin J → I → U → ℂ}
open scoped Classical
variable {Q : ℕ → Finset ℕ} {err : E396Jump → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cellCost_sum (H : ℕ → ℕ) {Q : ℕ → Finset ℕ}
    (hQ : (Q X).Nonempty) (err : E396Jump → ℝ) :
    (𝔼 p ∈ Q X, 𝔼 q ∈ Q X, ((∑ x ∈ E396Site.box H X, x.mass H * cellCost H err p q x) + 8/L X)) =
      3 * (∑ e ∈ E396Jump.box H Q X, e.mass H Q * err e) +
      4 * (∑ x ∈ E396Site.box H X, x.mass H * (if ¬ x.core H then 1 else 0)) + 8/L X := by
  have he (x : E396Site) (p q : ℕ) :
      ∑ u : Fin 3, err ⟨x,p,q,u⟩ = 3 * (𝔼 u : Fin 3, err ⟨x,p,q,u⟩) := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat]
    exact (mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)).symm
  simp only [expect_add_distrib,expect_const hQ,expect_sum_comm,← mul_expect,cellCost,he]
  rw [E396Jump.sum_mass_mul,mul_sum,mul_sum,← sum_add_distrib]
  exact congrArg (· + 8/L X) (sum_congr rfl fun x _ => by ring)

variable [Fintype I] [Fintype U] [Fact (0 < L X)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.loss_energy (π : ℕ → Equiv.Perm U) (h0 : 0 < H X) (hX : H X ≤ X)
    (hJ : 0 < J) (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (htr : ∀ x ∈ E396Site.box H X, x.core H →
      ∀ p ∈ Q X, ∀ q ∈ Q X, ∀ t ∈ x.cell H,
      ∃ u : Fin 3, t + (Real.log q - Real.log p) ∈ ((E396Jump.mk x p q u).y H).cell H)
    (hε : ∀ e ∈ E396Jump.box H Q X, 0 ≤ err e)
    (hδ : ∀ e ∈ E396Jump.box H Q X, e.x.core H → ∀ b c : Fin J, ∀ t ∈ e.x.subcell H b,
      t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
      ∑ i, ∑ u, ‖V e.x b i (π e.p u) - V (e.y H) c i (π e.q u)‖^2 ≤ err e)
    {p q : ℕ} (hp : p ∈ Q X) (hq : q ∈ Q X) :
    e396_mellin_energy
      (move (π p) 0 (signal H X V) - move (π q) (Real.log q - Real.log p) (signal H X V)) ≤
      (∑ x ∈ E396Site.box H X, x.mass H * cellCost H err p q x) + 8/L X := by
  have hr := L_pos X
  apply le_of_mul_le_mul_left _ hr
  have hf := signal_L2 hV
  have hn := cellCost_nonneg hε hp hq
  have hg := (move_L2 hf (π p) 0).sub (move_L2 hf (π q) (Real.log q - Real.log p))
  refine (energy_cover hg (a:=Real.log (e396_B X)) (b:=Real.log X + L X) (c:=4)
    (s:=E396Site.box H X) (A:=fun x => x.base H) (B:=fun x => x.base H + x.pitch H)
    (C:=cellCost H err p q) (by unfold L; linarith) (by norm_num)
    (fun x _ => le_add_of_nonneg_right (x.pitch_nonneg H)) hn
    (loss_density π h0 hX hJ hV htr hε hδ hp hq)).trans ?_
  rw [mul_add,mul_sum,mul_div_cancel₀ _ hr.ne',add_comm _ (8:ℝ),
    show (Real.log X + L X - Real.log (e396_B X))*4 = 8 by unfold L; ring]
  refine add_le_add le_rfl (sum_le_sum fun x hx => ?_)
  rw [add_sub_cancel_left,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hr).mp (E396Site.pitch_mass hx) |>.trans_eq (mul_comm _ _)) (hn x hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_loss (π : ℕ → Equiv.Perm U) (h0 : 0 < H X) (hX : H X ≤ X)
    (hJ : 0 < J) (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (htr : ∀ x ∈ E396Site.box H X, x.core H →
      ∀ p ∈ Q X, ∀ q ∈ Q X, ∀ t ∈ x.cell H,
      ∃ u : Fin 3, t + (Real.log q - Real.log p) ∈ ((E396Jump.mk x p q u).y H).cell H)
    (hε : ∀ e ∈ E396Jump.box H Q X, 0 ≤ err e)
    (hδ : ∀ e ∈ E396Jump.box H Q X, e.x.core H → ∀ b c : Fin J, ∀ t ∈ e.x.subcell H b,
      t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
      ∑ i, ∑ u, ‖V e.x b i (π e.p u) - V (e.y H) c i (π e.q u)‖^2 ≤ err e)
    (hQ : (Q X).Nonempty) :
    e396_mellin_loss (Q X) (permMatrix π) (signal H X V)
      (3 * (∑ e ∈ E396Jump.box H Q X, e.mass H Q * err e) +
      4 * (∑ x ∈ E396Site.box H X, x.mass H * (if ¬ x.core H then 1 else 0)) + 8/L X) := by
  refine loss_pairs π _ _ ?_
  rw [← cellCost_sum H hQ err]
  exact expect_le_expect fun p hp => expect_le_expect fun q hq =>
    loss_energy π h0 hX hJ hV htr hε hδ hp hq
end
end

                   
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Profile.Candidate {n : ℕ} (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (K D : ℕ) (f : E396Profile) : Prop :=
  ∃ (A : G.JetCorrection) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y : ℝ) (a j : ℕ),
      j ≤ K ∧ A.period = D ∧ (∀ i k : ℕ, f (i+D*k) = f i) ∧ f = A.slide H g x y a j

variable {α : Type*} {U : Ultrafilter α} {n K : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.Candidate.unit {D : ℕ} {f : E396Profile}
    (hc : E396Profile.Candidate G H K D f) : E396Profile.Unit f := by
  obtain ⟨A,g,x,y,a,j,_,_,_,rfl⟩ := hc
  exact A.slide_bound H g x y a j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.Candidate.period {D : ℕ} {f : E396Profile}
    (hc : E396Profile.Candidate G H K D f) : ∀ i j : ℕ, f (i+D*j) = f i := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := hc
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pack_fixed {β : Type*} [Finite β] (P : α → β → Prop)
    (hp : ∀ᶠ X in (U : Filter α), ∃ b, P X b) :
    ∃ b, ∀ᶠ X in (U : Filter α), P X b := by
  classical
  by_contra hn
  have hh : ∀ᶠ X in (U : Filter α), ∀ b, ¬ P X b :=
    eventually_all.mpr fun b => Ultrafilter.eventually_not.mpr (fun he => hn ⟨b,he⟩)
  obtain ⟨X,⟨b,hb⟩,hX⟩ := (hp.and hh).exists
  exact hX b hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Plot.affineResidue {ι : Type} {L : E396Nil ι} (p : L.Plot)
    (a b : ZMod p.D) : L.Plot where
  D := p.D
  pos := p.pos
  obs := ⟨fun z => p.obs (z.1,a*z.2.1-b,z.2.2),
    p.obs.continuous.comp (continuous_fst.prodMk
      (((show Continuous (fun t : ZMod p.D => a*t-b) from continuous_of_discreteTopology).comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))⟩

variable {D : α → ℕ} {f : α → E396Profile}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.Candidate.mixed
    (hc : ∀ᶠ X in (U : Filter α), E396Profile.Candidate G H K (D X) (f X)) :
    ∃ h v : α → ℝ → Fin n → ℝ,
      (∀ X, G.Seq (h X)) ∧ (∀ X, G.Seq (v X)) ∧ G.MixedView U h v f := by
  classical
  let P (X : α) (j : Fin (K+1)) :=
    ∃ (A : G.JetCorrection) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y : ℝ) (a : ℕ),
      f X = A.slide H g x y a j.val
  have hP : ∀ᶠ X in (U : Filter α), ∃ j, P X j := by
    filter_upwards [hc] with X hX
    obtain ⟨A,g,x,y,a,j,hj,_,_,he⟩ := hX
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,A,g,x,y,a,he⟩
  obtain ⟨j,hj⟩ := e396_pack_fixed P hP
  let p := G.trialPlot j.val
  let d := j.val.unpair.1 + 1
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let L := {w : ℝ → Fin n → ℝ // G.Seq w}
  let : Nonempty L := ⟨⟨fun _ => 0,G.seq_const 0⟩⟩
  let R (X : α) (b : ZMod p.D × ZMod p.D) (w : L × L) :=
    ∀ i : ℕ, ∀ t : E396Unit, f X i t = (p.affineResidue b.1 b.2).obs (t,i,
      (G.rescale d).proj ((G.rescaleCover d).F.symm (G.mul (w.1.val t) (w.2.val i))))
  have hR : ∀ᶠ X in (U : Filter α), ∃ b w, R X b w := by
    filter_upwards [hj] with X hX
    obtain ⟨A,g,x,y,a,hx⟩ := hX
    refine ⟨(a,x.start H),(⟨_,A.slideH_seq H g x y⟩,⟨_,A.slideV_seq a⟩),?_⟩
    intro i t
    rw [hx]
    rfl
  obtain ⟨b,hb⟩ := e396_pack_fixed (fun X b => ∃ w, R X b w) hR
  choose! w hw using fun X (hx : ∃ w, R X b w) => hx
  refine ⟨fun X => (w X).1.val,fun X => (w X).2.val,fun X => (w X).1.property,
    fun X => (w X).2.property,d,Nat.succ_pos _,p.affineResidue b.1 b.2,?_⟩
  intro ε hε
  filter_upwards [hb] with X hX i t
  rw [hw X hX i t,sub_self,abs_zero]
  exact hε.le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.Candidate.sees
    (hc : ∀ᶠ X in (U : Filter α), E396Profile.Candidate G H K (D X) (f X)) :
    (∀ᶠ X in (U : Filter α), ∀ i j : ℕ, f X (i+D X*j) = f X i) ∧
    ∃ h : α × ℕ → ℝ → Fin n → ℝ, (∀ Y, G.Seq (h Y)) ∧
      G.Sees (e396_gridUltra U) (e396_gridLength D) h (e396_gridEval D f) := by
  obtain ⟨a,b,ha,hb,h⟩ := E396Profile.Candidate.mixed hc
  exact ⟨hc.mono fun _ h => h.period,_,E396Nil.gridOrbit_seq ha hb D,h.grid_sees D⟩
end
end
