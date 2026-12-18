import Conjectures.Erdos.P389.Part049


                       
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {ι κ : Type} [Fintype ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z : α → ℕ → ℝ} {z' : β → ℕ → ℝ}
    {k : β → ℝ → κ → ℝ} {l : β → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.symm (ht : G.PlotTransfer U N g z V M h z') :
    G.PlotTransfer V M h z' U N g z := by
  intro ε hε
  obtain ⟨m,p,σ,hp,hq⟩ := ht ε hε
  refine ⟨m,p.permute σ,σ.symm,hq,?_⟩
  have he (L) (a) : ((p.permute σ).permute σ.symm).eval L a = p.eval L a :=
    p.permute_back σ.symm L a
  simpa only [he] using hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.approx (ht : G.PlotTransfer U N g z V M h z') :
    G.Approx U N g z := by
  intro ε hε
  obtain ⟨m,p,_,hp,_⟩ := ht ε hε
  exact ⟨_,(View.direct p).sees.image (G.match_unscale _).image,hp⟩

variable [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.minimal
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) (hz₀ : E396Bound U N z) (e : ℕ) :
    E396Nil.Minimal (Fintype.card ι) e V M z' := by
  intro μ fi de Q a hc _ ha sa b hb
  exact ht.orth_nonimage hz hmin hw hg hh sg sh hN hM ha sa (fun h => hc.not_ge h.card_le)
    hb hz₀

variable [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.approx_of_correlates
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) (sk : ∀ Y, H.Seq (k Y))
    (hcard : Fintype.card κ ≤ Fintype.card ι) (bl : E396Bound V M l) (hl : H.Approx V M k l)
    (hcorr : E396Inner V M z' l ≠ 0) (hz₀ : E396Bound U N z) : G.Approx V M h l := by
  have he : ∃ b, H.Sees V M k b ∧ E396Inner V M z' b ≠ 0 := by
    by_contra! h
    apply hcorr
    rw [E396Inner.comm]
    apply E396Inner.zero_of_approx bl hz
    intro ε hε
    obtain ⟨p,hp,hp'⟩ := hl ε hε
    exact ⟨p,hp.bound,(E396Inner.comm _ _ _ _).trans (h p hp),hp'⟩
  obtain ⟨b,hb,hb'⟩ := he
  have ha := ht.all_sees_of_correlates hz hmin hw hg hh sg sh hN hM sk hcard hb hb' hz₀
  intro ε hε
  obtain ⟨p,hp,hp'⟩ := hl ε hε
  exact ⟨p,ha.2 _ hp,hp'⟩
end
end

                       
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z : α → ℕ → ℝ} {z' : β → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Distance.energy_close {p : α → ℕ → ℝ} (hz : E396Bound U N z)
    (hp : E396Bound U N p) {R ε : ℝ} (hR : E396Inner U N z z ≤ R) (hε : 0 < ε)
    (hd : E396Distance U N z p < min (ε/2) ((ε/4)^2/(R+1))) :
    |E396Inner U N p p - E396Inner U N z z| < ε := by
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  have hn := E396Distance.nonneg hz hp
  have hR' := (E396Inner.nonneg hz).trans hR
  have he := (lt_div_iff₀ (by positivity : 0 < R + 1)).mp hd₂
  have hC : (E396Inner U N z z - E396Inner U N z p)^2 < (ε/4)^2 := by
    have hc := E396Inner.cauchy hz (hz.sub hp)
    rw [E396Inner.sub_right hz hz hp] at hc
    exact hc.trans_lt ((mul_le_mul_of_nonneg_right (hR.trans (le_add_of_nonneg_right zero_le_one))
      hn).trans_lt ((mul_comm _ _).trans_lt he))
  have ha := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ ε/4)).mp
    (by rwa [sq_abs] : |E396Inner U N z z - E396Inner U N z p|^2 < (ε/4)^2))
  rw [E396Distance.expand hz hp] at hn hd₁
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.energy (ht : G.PlotTransfer U N g z V M h z')
    (hz : E396Bound U N z) (hz' : E396Bound V M z')
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) :
    E396Inner U N z z = E396Inner V M z' z' := by
  by_contra hn
  let R := E396Inner U N z z + E396Inner V M z' z'
  have hR : 0 ≤ R := add_nonneg (E396Inner.nonneg hz) (E396Inner.nonneg hz')
  let ε := |E396Inner U N z z - E396Inner V M z' z'|/2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨m,p,σ,hp,hp'⟩ := ht (min (ε/2) ((ε/4)^2/(R+1))) (by positivity)
  have he := p.transfer_energy σ (hg.rescale m).noFlat (hh.rescale m).noFlat
    (fun X => (sg X).rescale m) (fun Y => (sh Y).rescale m) hN hM
  have hl := E396Distance.energy_close hz (p.bound _ _ _)
    (le_add_of_nonneg_right (E396Inner.nonneg hz')) hε hp
  have hr := E396Distance.energy_close hz' ((p.permute σ).bound _ _ _)
    (le_add_of_nonneg_left (E396Inner.nonneg hz)) hε hp'
  rw [abs_sub_comm] at hl
  have ht' := (abs_sub_le _ _ _).trans_lt (add_lt_add hl (he ▸ hr))
  rw [show ε + ε = |E396Inner U N z z - E396Inner V M z' z'| from add_halves _] at ht'
  exact lt_irrefl _ ht'
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {d : ℕ}

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z f : α → ℕ → ℝ} {z' : β → ℕ → ℝ}
    {k : β → ℝ → κ → ℝ} {l : β → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.sees_of_close
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) (sk : ∀ Y, H.Seq (k Y))
    (hcard : Fintype.card κ ≤ Fintype.card ι) (hl : H.Sees V M k l)
    (hclose : E396Distance V M z' l < E396Inner U N z z) (hz₀ : E396Bound U N z) :
    G.Sees V M h l := by
  refine ht.sees_of_correlates hz hmin hw hg hh sg sh hN hM sk hcard hl ?_ hz₀
  intro he
  rw [E396Distance.expand hz hl.bound,ht.energy hz₀ hz hg hh sg sh hN hM,he] at hclose
  linarith only [hclose,E396Inner.nonneg hl.bound]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.transfer_sees_of_close
    (hp : G.Project U N g f z) (hf : E396Bound U N f)
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop)
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (sk : ∀ Y, H.Seq (k Y)) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hl : H.Sees V M k l) (hclose : E396Distance V M z' l < E396Inner U N z z) :
    G.Sees V M h l :=
  ht.sees_of_close hz (hp.minimal hf hmin hw hg sg hN) hw hg hh sg sh hN hM sk hcard hl
    hclose hp.bound

end

variable {n K : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {D : β → ℕ}
    {g : α → ℝ → Fin n → ℝ} {h : β × ℕ → ℝ → Fin n → ℝ} {z : α → ℕ → ℝ}
    {F J : β → E396Profile} {τ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.candidate_sees
    (ht : G.PlotTransfer U N g z (e396_gridUltra V) (e396_gridLength D) h (e396_gridEval D F))
    (hz : E396Bound U N z) (hmin : E396Nil.Minimal (Fintype.card (Fin n)) d U N z)
    (hw : ∀ i, G.w i < d) (hg : G.Strong U N g)
    (hh : G.Strong (e396_gridUltra V) (e396_gridLength D) h)
    (sg : ∀ X, G.Seq (g X)) (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hD : ∀ᶠ X in (V : Filter β), 0 < D X)
    (hF : ∀ᶠ X in (V : Filter β), ∀ i j : ℕ, F X (i+D X*j) = F X i)
    (uF : ∀ᶠ X in (V : Filter β), E396Profile.Unit (F X))
    (hτ : τ < E396Inner U N z z)
    (hc : ∀ᶠ X in (V : Filter β), E396Profile.Candidate G H K (D X) (J X))
    (hd : ∀ᶠ X in (V : Filter β), e396_profileDist (D X) (F X) (J X) ≤ τ) :
    (∀ᶠ X in (V : Filter β), ∀ i j : ℕ, J X (i+D X*j) = J X i) ∧
      G.Sees (e396_gridUltra V) (e396_gridLength D) h (e396_gridEval D J) := by
  obtain ⟨hJ,k,sk,hl⟩ := E396Profile.Candidate.sees hc
  have havg := e396_grid_distance_tendsto hF hJ uF (hc.mono fun _ h => h.unit)
  exact ⟨hJ,ht.sees_of_close (e396_gridEval_bound D uF) hmin hw hg hh sg sh hN
    (e396_gridLength_atTop hD) sk le_rfl hl ((le_of_tendsto havg hd).trans_lt hτ) hz⟩
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {a : α → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_perm (ha : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), Nat.Coprime (a X) k)
    (s : α → ℕ) {D : ℕ} (hD : 0 < D) :
    ∃ σ : Equiv.Perm (ZMod D), ∀ᶠ X in (U : Filter α), ∀ i : ℕ,
      (a X:ZMod D)*i - s X = σ (i:ZMod D) := by
  let : NeZero D := ⟨hD.ne'⟩
  let F (X : α) : ZMod D × ZMod D := (a X,s X)
  have he : ∃ z, ∀ᶠ X in (U : Filter α), F X = z := by
    by_contra! h
    obtain ⟨X,hX⟩ := (eventually_all.mpr h).exists
    exact hX _ rfl
  obtain ⟨z,hz⟩ := he
  obtain ⟨Y,hY,hc⟩ := (hz.and (ha D hD)).exists
  let σ := (ZMod.unitOfCoprime (a Y) hc).mulLeft.trans (Equiv.addRight (-(s Y:ZMod D)))
  refine ⟨σ,?_⟩
  filter_upwards [hz] with X hx i
  have h₁ : (a X:ZMod D) = a Y := congrArg Prod.fst (hx.trans hY.symm)
  have h₂ : (s X:ZMod D) = s Y := congrArg Prod.snd (hx.trans hY.symm)
  rw [h₁,h₂,sub_eq_add_neg]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.plotSeq_affine {ι : Type} [Finite ι] (G : E396Nil ι)
    (p : G.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ (t : E396Unit) (a i s : ℕ) (x : G.Space),
      |p.obs (t,(a:ZMod p.D)*i - s,x) -
        (G.plotSeq n).obs (t,(a:ZMod (G.plotSeq n).D)*i - s,x)| < ε := by
  obtain ⟨D,hD,F⟩ := p
  cases D with
  | zero => exact (Nat.not_lt_zero _ hD).elim
  | succ d =>
    obtain ⟨n,hn⟩ := (G.plot_dense_fixed (d+1)).choose_spec F ε hε
    refine ⟨Nat.pair d n,?_⟩
    rw [G.plotSeq_pair]
    exact fun _ _ _ _ _ => hn _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_grid_clip {x y : ℝ} (hx : |x| ≤ 1) : |x - E396Nil.clip y| ≤ |x-y| := by
  have he : E396Nil.clip x = x := by
    rw [E396Nil.clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  simpa only [he] using E396Nil.clip_contract x y

variable {n : ℕ} {G : E396Nil (Fin n)} {F : α → E396Profile} {h v : α → ℝ → Fin n → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedView.trial (hf : G.MixedView U h v F)
    (ha : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), Nat.Coprime (a X) k)
    (s : α → ℕ) (hu : ∀ᶠ X in (U : Filter α), E396Profile.Unit (F X))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ X in (U : Filter α), ∀ (i : ℕ) (t : E396Unit),
      |F X i t - (G.trialPlot j).obs (t,(a X:ZMod (G.trialPlot j).D)*i - s X,
        (G.rescale (j.unpair.1+1)).proj ((G.rescaleCover (j.unpair.1+1)).F.symm
          (G.mul (h X t) (v X i))))| ≤ ε := by
  obtain ⟨d,hd,p,hp⟩ := hf
  cases d with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ d =>
    obtain ⟨σ,hσ⟩ := e396_grid_perm ha s p.pos
    let H := G.rescale (d+1)
    obtain ⟨m,hm⟩ := H.plotSeq_affine (p.permute σ.symm) _ (half_pos hε)
    refine ⟨Nat.pair d m,?_⟩
    unfold E396Nil.trialPlot
    rw [Nat.unpair_pair]
    dsimp only
    filter_upwards [hp _ (half_pos hε),hu,hσ] with X hx hu' hσ' i t
    let y := H.proj ((G.rescaleCover (d+1)).F.symm (G.mul (h X t) (v X i)))
    have he := hm t (a X) i (s X) y
    change |p.obs (t,σ.symm ((a X:ZMod p.D)*i - s X),y) -
      (H.plotSeq m).obs (t,(a X:ZMod (H.plotSeq m).D)*i - s X,y)| < ε/2 at he
    rw [hσ',Equiv.symm_apply_apply] at he
    exact (e396_grid_clip (hu' i t)).trans ((abs_sub_le _ (p.obs (t,i,y)) _).trans
      ((add_le_add (hx i t) he.le).trans_eq (add_halves ε)))
end
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {d K : ℕ} {P : E396Mesh.Field H}
    {B : E396Mesh.Frame P} {i : Fin P.c} {U : Ultrafilter E396Site}
    {f : E396Site → ℕ → ℝ} {a : E396Site → ℕ} {y : E396Site → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.orbit (B : E396Mesh.Frame P) (i : Fin P.c)
    (y : E396Site → ℝ) (a : E396Site → ℕ) :=
  P.G.gridOrbit (B.D i) (fun x => (B.A i x).slideH H (P.g i x) x (y x))
    (fun x => (B.A i x).slideV (a x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.orbit_seq (B : E396Mesh.Frame P) (i : Fin P.c)
    (y : E396Site → ℝ) (a : E396Site → ℕ) : ∀ X, P.G.Seq (B.orbit i y a X) :=
  E396Nil.gridOrbit_seq (fun x => (B.A i x).slideH_seq H (P.g i x) x (y x))
    (fun x => (B.A i x).slideV_seq (a x)) (B.D i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.model_distance (hfit : B.Fits U i)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (B.D i x))
    (hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H) (j : ℕ) :
    E396Distance (e396_gridUltra U) (e396_gridLength (B.D i))
      (e396_gridEval (B.D i) (fun x => B.profile i x (y x) (a x)))
      (e396_gridEval (B.D i) (fun x => B.model i x (y x) (a x) j)) = P.error i U j := by
  refine e396_grid_distance_of_tendsto
    (Eventually.of_forall fun x => B.profile_period i x (y x) (a x))
    (E396Nil.JetCorrection.slide_periodic hv H (P.g i) y a j) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hfit j ε hε,ha,hy] with x hx hax hyx
  rw [Real.dist_eq]
  exact hx _ hyx _ hax

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.plot_transfer (hfit : B.Fits U i)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (B.D i x))
    (hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H)
    (hp : P.Has d f U) (hS : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) :
    P.G.PlotTransfer U (E396Site.len H) (P.path i) (P.z i)
      (e396_gridUltra U) (e396_gridLength (B.D i)) (B.orbit i y a)
      (e396_gridEval (B.D i) (fun x => B.profile i x (y x) (a x))) := by
  intro ε hε
  obtain ⟨j,hj⟩ := hp.small hS ε hε
  obtain ⟨σ,hσ⟩ := E396Nil.JetCorrection.slide_eval hv ha H (P.g i) y j
  refine ⟨j.unpair.1+1,P.G.trialPlot j,σ,hj,?_⟩
  have hb := e396_gridEval_bound (B.D i) (U:=U)
    (Eventually.of_forall (fun x => B.profile_unit i x (y x) (a x)))
  have he := E396Distance.close_right hb hσ
    (((P.G.trialPlot j).permute σ).bound _ _ _)
  exact he.symm.trans_lt ((hfit.model_distance hv ha hy j).trans_lt hj)


variable {J : E396Site → E396Profile} {ρ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.candidate_trial
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (B.D i x))
    (hC : ∀ᶠ x in (U : Filter E396Site), E396Profile.Candidate P.G H K (B.D i x) (J x))
    (hs : P.G.Sees (e396_gridUltra U) (e396_gridLength (B.D i)) (B.orbit i y a)
      (e396_gridEval (B.D i) J)) :
    ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ x in (U : Filter E396Site), ∀ r t,
      |J x r t - B.model i x (y x) (a x) j r t| ≤ ε := by
  have hd : ∀ᶠ x in (U : Filter E396Site), 0 < B.D i x :=
    (hv 1 1 zero_lt_one).mono fun _ h => h.pos
  have hk (k : ℕ) (hk : 0 < k) : ∀ᶠ x in (U : Filter E396Site), k ∣ B.D i x :=
    (hv k 1 hk).mono fun _ h => h.multiple
  have hc (k : ℕ) (hk' : 0 < k) : ∀ᶠ x in (U : Filter E396Site), Nat.Coprime (a x) k := by
    filter_upwards [ha,hk _ hk'] with x hx h'
    exact (e396_sel_units_mem.mp hx).2.of_dvd_right h'
  have hvw := hs.mixed_view
    (fun x => (B.A i x).slideH_seq H (P.g i x) x (y x))
    (fun x => (B.A i x).slideV_seq (a x)) hd
    (fun k _ => E396Nil.JetCorrection.slide_period hv a k) hk (hC.mono fun _ h => h.period)
  exact hvw.trial hc (E396Site.start H) (hC.mono fun _ h => h.unit)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.candidate (hfit : B.Fits U i)
    (hH : w.superScale H) (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (B.D i x))
    (hp : P.Has d f U) (hf : E396UnitBound f) (hw : ∀ j, P.G.w j < d)
    (hS : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) (hρ : 4*ρ < P.τ)
    (hC : ∀ᶠ x in (U : Filter E396Site), E396Profile.Candidate P.G H K (B.D i x) (J x) ∧
      e396_profileDist (B.D i x) (B.profile i x (y x) (a x)) (J x) < 4*ρ) :
    (∀ᶠ x in (U : Filter E396Site), ∀ r s : ℕ, J x (r+B.D i x*s) = J x r) ∧
    P.G.Sees (e396_gridUltra U) (e396_gridLength (B.D i)) (B.orbit i y a)
      (e396_gridEval (B.D i) J) ∧
    ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ x in (U : Filter E396Site), ∀ r t,
      |J x r t - B.model i x (y x) (a x) j r t| ≤ ε := by
  have ht := hfit.plot_transfer hv ha hy hp hS
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨x,hx,h⟩ := (hA.and hS).exists
  rw [hx] at h
  have hg := hp.strong i h
  have sg := hp.seq i h
  have hm : E396Nil.Minimal (Fintype.card (Fin P.n)) d U (E396Site.len H) (P.z i) := (hp.project i h).minimal (hf.bound U _) hp.minimal hw hg sg hN
  have hh : P.G.Strong (e396_gridUltra U) (e396_gridLength (B.D i)) (B.orbit i y a) :=
    E396Nil.JetCorrection.slide_strong (g:=P.g i) (y:=y) hg hN hv ha
      (hH.slide_site (x:=id) hX hi hy)
  have hd : ∀ᶠ x in (U : Filter E396Site), 0 < B.D i x :=
    (hv 1 1 zero_lt_one).mono fun _ h => h.pos
  obtain ⟨he,hs⟩ := ht.candidate_sees (P.unit i |>.bound U _) hm hw hg hh sg
    (B.orbit_seq i y a) hN hd (Eventually.of_forall (fun x => B.profile_period i x (y x) (a x)))
    (Eventually.of_forall (fun x => B.profile_unit i x (y x) (a x))) (hρ.trans (hp.large i h))
    (hC.mono fun _ h => h.1) (hC.mono fun _ h => h.2.le)
  exact ⟨he,hs,E396Mesh.Frame.candidate_trial hv ha (hC.mono fun _ h => h.1) hs⟩
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_unslide_exact {T y z : ℝ} (hT : 0 < T) (hz : 0 < z)
    (hl : e396_slide y T 0 ≤ z) (hu : z ≤ Real.exp y) :
    e396_slide y T (e396_unslide T (y - Real.log z)) = z := by
  have hh : 0 < 1 - Real.exp (-T) :=
    sub_pos.mpr ((Real.exp_lt_exp.mpr (neg_lt_zero.mpr hT)).trans_eq Real.exp_zero)
  have hy := Real.exp_pos y
  simp only [e396_slide,mul_zero,add_zero] at hl
  have hh' : (z/Real.exp y - Real.exp (-T))/(1-Real.exp (-T)) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hy).mpr ?_)) hh.le,
      (div_le_one hh).mpr (sub_le_sub ?_ le_rfl)⟩
    · rwa [mul_comm]
    · exact (div_le_one hy).mpr hu
  rw [e396_unslide,neg_sub,Real.exp_sub,Real.exp_log hz,Set.projIcc_of_mem zero_le_one hh',
    e396_slide,mul_div_cancel₀ _ hh.ne',add_sub_cancel,mul_div_cancel₀ _ hy.ne']

variable {H : ℕ → ℕ} {x : E396Site} {y : ℝ} {i : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.unslide_exact (hx : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hl : 6*H x.X ≤ i) (hi : i < x.len H) :
    e396_slide y (x.T H) (e396_unslide (x.T H) (y-Real.log ((x.start H:ℝ)+i))) =
      (x.start H:ℝ)+i := by
  have hp := hx.slide_start_pos
  refine e396_slide_unslide_exact hx.T_bounds.1 (by positivity) ?_ ?_
  · have hb := (abs_le.mp (hx.slide_bounds hy).1).2
    have hh : 6*(H x.X:ℝ) ≤ i := by exact_mod_cast hl
    linarith
  · have h₁ : (x.start H:ℝ)+i ≤ x.stop H := by
      exact_mod_cast ((Nat.add_le_add_left hi.le (x.start H)).trans_eq hx.start_len)
    exact (h₁.trans hx.stop_bounds.2).trans
      ((Real.exp_log hx.node_pos).symm.le.trans (Real.exp_le_exp.mpr hy.1.le))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.trim_mean (hx : x.DecodeSite H) (f : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ i, |f i| ≤ 2)
    (ht : ∀ i, 6*H x.X ≤ i → i < x.len H → |f i| ≤ ε) :
    (𝔼 i ∈ range (x.len H), |f i|) ≤ ε + 36 / (H x.X:ℝ) := by
  let L := x.len H
  let K := 6*H x.X
  have hp : (0:ℝ) < H x.X := by exact_mod_cast hx.hp
  have hL : (0:ℝ) < L := hx.slide_len_pos
  have hs : ∑ i ∈ range L, |f i| ≤ ∑ i ∈ range L, (ε + if i < K then 2 else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases h : i < K
    · rw [ite_eq_left h]
      linarith only [hf i,hε]
    rw [ite_eq_right h,add_zero]
    exact ht i (le_of_not_gt h) (mem_range.mp hi)
  have hsize : ((range L).filter (fun i => i < K)).card ≤ K := by
    simpa only [card_range] using
      card_le_card (show (range L).filter (fun i => i < K) ⊆ range K from
        fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hb : (∑ i ∈ range L, |f i|) / L ≤ ε + (6*(H x.X:ℝ)*2)/L := by
    rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne',mul_comm ε]
    apply hs.trans
    gcongr
    exact_mod_cast hsize
  rw [expect_eq_sum_div_card,card_range]
  apply hb.trans
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hL hp]
  change 6*(H x.X:ℝ)*2*H x.X ≤ 36*(x.len H:ℝ)
  linarith only [hx.slide_len_bound]
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {n m : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {U : Ultrafilter E396Site}
    {w : E396Window} {A : E396Site → G.JetCorrection} {g : E396Site → E396JetIdx G.w → ℝ}
    {a : E396Site → ℕ} {y : E396Site → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.slide_trial_exact {N k : ℕ} {x : E396Site} {a : ℕ} {y : ℝ}
    {A : G.JetCorrection} (hv : A.Valid x.X m N k)
    (ha : a ∈ e396_sel_units A.period)
    (g : E396JetIdx G.w → ℝ) (j : ℕ) (hd : G.rescaleDegree (j.unpair.1+1) ∣ N)
    (hp : (G.trialPlot j).D ∣ A.period)
    (hx : x.DecodeSite H) (hy : y ∈ x.cell H)
    (i : ℕ) (hl : 6*H x.X ≤ i) (hi : i < x.len H) :
    A.slide H g x y a j ((e396_sel_inv A.period a*(x.start H+i)) % A.period)
      (e396_unslide (x.T H) (y-Real.log ((x.start H+i:ℕ):ℝ))) =
    (G.trialPlot j).obs (e396_unslide (x.T H) (y-Real.log ((x.start H:ℝ)+i)),i,
      (G.rescale (j.unpair.1+1)).proj ((G.rescaleCover (j.unpair.1+1)).F.symm
        (e396_jet_curve G.w g ((x.start H:ℝ)+i)))) := by
  rw [Nat.cast_add]
  exact hv.slide_observe hd ha H g x y _ i (hx.unslide_exact hy hl hi) (G.trialPlot j) hp

                                                                         
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_trial
    (hH : w.superScale H) (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (A x).period)
    (g : E396Site → E396JetIdx G.w → ℝ) (j : ℕ) :
    Tendsto (fun x => 𝔼 i ∈ range (x.len H),
      |(A x).slide H (g x) x (y x) (a x) j
          ((e396_sel_inv (A x).period (a x)*(x.start H+i)) % (A x).period)
          (e396_unslide (x.T H) (y x-Real.log ((x.start H+i:ℕ):ℝ))) -
        G.trial (E396Site.len H) (fun x t => e396_jet_curve G.w (g x)
          (((x.start H:ℤ):ℝ)+t)) j x i|) (U : Filter E396Site) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' := half_pos hε
  obtain ⟨δ,hδ,ht⟩ := (G.trialPlot j).time _ hε'
  have hu := hH.unslide_site (x:=id) hX hi hy δ hδ
  have hd := hH.decode_eventually (x:=id) hX hi
  have htend : Tendsto (fun x => (H x.X:ℝ)) (U : Filter E396Site) atTop :=
    tendsto_natCast_atTop_atTop.comp (hH.tendsto.comp hX)
  filter_upwards [hu,hd,hy,ha,hv _ 1 (G.rescaleDegree_pos (j.unpair.1+1)),
    hv _ 1 (G.trialPlot j).pos,(htend.const_div_atTop 36).eventually (gt_mem_nhds hε')]
    with x hux hdx hyx hax hvx hpx hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg fun _ _ => abs_nonneg _)]
  refine lt_of_le_of_lt (hdx.trim_mean _ hε' ?_ ?_) ((add_lt_add_right hsmall _).trans_eq
    (add_halves ε))
  · intro i
    refine (abs_sub _ _).trans (le_trans ?_ (show (1:ℝ)+1 ≤ 2 by norm_num))
    exact add_le_add ((A x).slide_bound _ _ _ _ _ _ _ _) (G.trial_unit _ _ _ _ _)
  intro i hl hli
  rw [hvx.slide_trial_exact hax (g x) j dvd_rfl hpx.multiple hdx hyx i hl hli]
  unfold trial plotTest Plot.eval unscale
  simp only [Int.cast_natCast]
  exact ht _ _ (hux i hli) i ((G.rescale (j.unpair.1+1)).proj
    ((G.rescaleCover (j.unpair.1+1)).F.symm (e396_jet_curve G.w (g x) ((x.start H:ℝ)+i))))
end
end

               
section
open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

open E396Mesh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.L_bounds :
    ∀ᶠ X in atTop, 1 ≤ L X ∧ L X ≤ 2*(Nat.log 2 X:ℝ) ∧
      0 ≤ 2*L X / lowDigitHarm X (e396_B X) ∧ 2*L X / lowDigitHarm X (e396_B X) ≤ 8 := by
  filter_upwards [e396_tendsto_sqrt_log.eventually_ge_atTop 2,eventually_gt_atTop 0]
    with X hs hx
  have hh : (2:ℝ) ≤ Nat.sqrt (Nat.log 2 X) := by exact_mod_cast hs
  have hh' : (Nat.sqrt (Nat.log 2 X):ℝ) ≤ Nat.log 2 X := by exact_mod_cast Nat.sqrt_le_self _
  have hl : 1 ≤ L X := by
    rw [L_eq]
    exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have hu : L X ≤ 2*(Nat.sqrt (Nat.log 2 X):ℝ) := by
    rw [L_eq]
    linarith only [hh,mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le)
      (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (Nat.log 2 X)))]
  have he : (Nat.sqrt (Nat.log 2 X):ℝ)/2 ≤ lowDigitHarm X (e396_B X) :=
    (e396_harm_dyadic hx _).1
  have hp : 0 < lowDigitHarm X (e396_B X) := by linarith
  refine ⟨hl,hu.trans (by linarith),by positivity,?_⟩
  rw [div_le_iff₀ hp]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.L_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X in atTop, L X ≤ (X:ℝ)^δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
  have hm' : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) from lt_trans (by positivity) hm)
  have he : 1 ≤ δ*m := by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hm).le
  filter_upwards [L_bounds,e396_log_pow_le (2^m) m,eventually_ge_atTop 1] with X h hX hxp
  refine h.2.1.trans ?_
  apply le_of_pow_le_pow_left₀ hm'.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hxp) he)
  rw [Real.rpow_one,mul_pow]
  exact_mod_cast hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cutoff_size {X : ℕ} (hX : 2 ≤ X) (b : ℕ) :
    2 * ((X^(b+5) : ℕ):ℝ) ≤ (X:ℝ)^((b+6:ℕ):ℝ) := by
  rw [Real.rpow_natCast]
  exact_mod_cast (show 2*X^(b+5) ≤ X^(b+6) by
    rw [show b+6 = b+5+1 by omega,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ hX)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cutoff_cost (H : ℕ → ℕ) (b : ℕ) :
    ∀ᶠ X in atTop, 2 * derivativeCost H X (X^b) / ((X^(b+5):ℕ):ℝ) ≤ 1 / (X:ℝ) := by
  filter_upwards [e396_B_pow_le 6 2,eventually_ge_atTop 2] with X hB hX
  have hc : 6 * (E396Site.box H X).card ≤ X^3 :=
    (Nat.mul_le_mul_left _ (E396Site.box_card H X)).trans hB
  have h : 2 * (1 + 2 * (E396Site.box H X).card * X^b) ≤ X^(b+4) := by
    have hu := Nat.mul_le_mul_right (X^b) hc
    have h1 := hX.trans (Nat.le_self_pow (by omega : b+3 ≠ 0) X)
    rw [mul_assoc 2]
    rw [← pow_add,show 3 + b = b+3 by omega, mul_assoc 6] at hu
    have hf := Nat.pow_le_pow_right (by omega : 0 < X) (by omega : b+3 ≤ b+4)
    omega
  have hxp : 0 < X := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show b + 5 = b+4+1 by omega,pow_succ X (b+4),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by unfold derivativeCost; exact_mod_cast h) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cost_small (H : ℕ → ℕ) (b : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ X in atTop, 2 * derivativeCost H X (X^b) / ((X^(b+5):ℕ):ℝ) ≤ ξ := by
  have ht : Tendsto (fun X : ℕ => 1 / (X:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  filter_upwards [cutoff_cost H b,ht.eventually (gt_mem_nhds hξ)] with X hh hu
  exact hh.trans (le_of_lt hu)
end
end

                
section
open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

open E396Mesh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.budget {ε : ℝ} (hε : 0 < ε) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧
      9 * ξ + 8 * (η + (η⁻¹ + 1) * (9 * ξ)) ≤ ε := by
  let η := ε/16
  have hp : 0 < η := by unfold η; positivity
  let d := 9 + 72 * (η⁻¹ + 1)
  have hd : 0 < d := by unfold d; positivity
  let ξ := ε/2/d
  refine ⟨η,ξ,hp,by unfold ξ; positivity,?_⟩
  have he : d * ξ = ε/2 := mul_div_cancel₀ _ hd.ne'
  have he' : 16*η = ε := by unfold η; ring
  unfold d at he
  linarith only [he,he']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.spend {η ξ ε p E C d b : ℝ} (hη : 0 < η) (hξ : 0 < ξ)
    (ht : 9 * ξ + 8 * (η + (η⁻¹ + 1) * (9 * ξ)) ≤ ε)
    (hp : 0 ≤ p) (hp' : p ≤ 8) (hE : E ≤ 1) (hC : C ≤ ξ)
    (hd : d ≤ 9 * ξ) (hb : b ≤ 8 * ξ) :
    d + p * (η * E + (η⁻¹ + 1) * (C + b)) ≤ ε := by
  refine le_trans (add_le_add hd ?_) ht
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp)
    (mul_le_mul_of_nonneg_right hp' (by positivity))
  exact add_le_add (mul_le_of_le_one_right hη.le hE)
    (mul_le_mul_of_nonneg_left (by linarith only [hC,hb]) (by positivity))
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical ComplexConjugate
noncomputable section

open E396Mesh

variable {X J n : ℕ} {H : ℕ → ℕ} {I U : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.decode_mask (A : ℕ) (T : ℝ) (W : ℝ → ℂ) (n : ℕ) (y : ℝ) :=
  if A ≤ n ∧ y - Real.log n ∈ Set.Ioc 0 T then W (y - Real.log n) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.mask_integrable (A : ℕ) {T : ℝ} {W : ℝ → ℂ}
    (hm : IntegrableOn W (Set.Ioc 0 T)) (n : ℕ) : Integrable (decode_mask A T W n) := by
  by_cases ha : A ≤ n
  · have he : decode_mask A T W n =
        fun y => (Set.Ioc 0 T).indicator W (y - Real.log n) := by
      funext y
      simp only [decode_mask,ha,true_and,Set.indicator]
      split_ifs <;> rfl
    rw [he]
    exact (hm.integrable_indicator measurableSet_Ioc).comp_sub_right _
  · have he : decode_mask A T W n = fun _ => 0 := by funext y; simp [decode_mask,ha]
    rw [he]
    exact integrable_zero _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.mask_profile (A : ℕ) (T : ℝ) (W F : ℝ → ℂ) (n : ℕ) :
    (if A ≤ n then e396_mellin_mean T (fun h => W h * F (Real.log n + h)) else 0) =
      (T:ℂ)⁻¹ * ∫ y, decode_mask A T W n y * F y := by
  by_cases ha : A ≤ n
  · rw [ite_eq_left ha,e396_mellin_mean,← integral_indicator measurableSet_Ioc,
      ← integral_add_left_eq_self (fun y => decode_mask A T W n y * F y) (Real.log n)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [decode_mask,ha,true_and,add_sub_cancel_left,Set.indicator]
    split <;> simp
  · simp [decode_mask,ha]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.mask_range {A : ℕ} {T y : ℝ} {W : ℝ → ℂ} (hT : T ≤ 1) (hX : 0 < X)
    (hn : n ∈ Ico X (e396_B X)) (h : decode_mask A T W n y ≠ 0) :
    y ∈ Set.Ioc (Real.log X) (Real.log (e396_B X)+1) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hp := hX.trans_le hl
  have h₁ := Real.log_le_log (by positivity : 0 < (X:ℝ)) (by exact_mod_cast hl : (X:ℝ) ≤ n)
  have h₂ := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (by exact_mod_cast hu.le : (n:ℝ) ≤ e396_B X)
  unfold decode_mask at h
  split at h
  · rename_i he
    obtain ⟨_,ha,hb⟩ := he
    constructor <;> linarith
  contradiction

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_sq_mask (h0 : 0 < H X) (hX : H X ≤ X) (hJ : 0 < J)
    (V : E396Site → Fin J → I → U → ℂ) (i : I × U) (m : ℝ → ℂ) (y : ℝ)
    (hm : m y ≠ 0 → y ∈ Set.Ioc (Real.log X) (Real.log (e396_B X)+1)) :
    m y * (conj (signal H X V i y) * signal H X V i y) =
      ∑ x ∈ E396Site.box H X, ∑ b : Fin J,
        (x.subcell H b).indicator (fun z => m z * ((‖V x b i.1 i.2‖^2:ℝ):ℂ)) y := by
  by_cases ha : y ∈ arc X
  · obtain ⟨⟨x,b⟩,⟨hx,hb⟩,_⟩ := partition h0 hX hJ y ha
    change x ∈ E396Site.box H X at hx
    change y ∈ x.subcell H b at hb
    rw [sum_eq_single_of_mem x hx]
    · rw [sum_eq_single_of_mem b (mem_univ b)]
      · rw [Set.indicator_of_mem hb,signal_eq V hx hb,Complex.conj_mul',Complex.ofReal_pow]
      · intro c _ hc
        exact Set.indicator_of_notMem (fun h => hc (E396Mesh.unique hx hx h hb).2) _
    · intro z hz hzx
      refine sum_eq_zero fun c _ => ?_
      exact Set.indicator_of_notMem (fun h => hzx (E396Mesh.unique hz hx h hb).1) _
  · rw [sum_eq_zero]
    · by_cases hf : m y = 0
      · rw [hf,zero_mul]
      have hy := hm hf
      have hy' : Real.log (e396_B X) < y := lt_of_not_ge fun h => ha ⟨hy.1,h⟩
      rw [signal_out H V hy' hy.2,mul_zero,mul_zero]
    · intro x hx
      refine sum_eq_zero fun b _ => ?_
      exact Set.indicator_of_notMem
        (fun h => ha (E396Site.cell_subset hx (x.subcell_subset H b h))) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.mask_split (h0 : 0 < H X) (hX : H X ≤ X) (hJ : 0 < J)
    (V : E396Site → Fin J → I → U → ℂ) (i : I × U) (A : ℕ) {W : ℝ → ℂ}
    {T : ℝ} (hT : T ≤ 1) (hm : IntegrableOn W (Set.Ioc 0 T))
    (hn : n ∈ Ico X (e396_B X)) :
    (if A ≤ n then e396_mellin_mean T (fun h => W h *
      (conj (signal H X V i ((Real.log n+h:ℝ):AddCircle (L X))) *
        signal H X V i ((Real.log n+h:ℝ):AddCircle (L X)))) else 0) =
      ∑ x ∈ E396Site.box H X, ∑ b : Fin J, (T:ℂ)⁻¹ * ∫ y in x.subcell H b,
        decode_mask A T W n y * ((‖V x b i.1 i.2‖^2:ℝ):ℂ) := by
  let f (x : E396Site) (b : Fin J) := (x.subcell H b).indicator
    (fun y => decode_mask A T W n y * ((‖V x b i.1 i.2‖^2:ℝ):ℂ))
  have hi (x : E396Site) (b : Fin J) : Integrable (f x b) :=
    ((mask_integrable A hm n).mul_const _).indicator measurableSet_Ioc
  have hh : (fun y : ℝ => decode_mask A T W n y *
      (conj (signal H X V i y) * signal H X V i y)) =
      (fun y => ∑ x ∈ E396Site.box H X, ∑ b, f x b y) := funext fun y =>
    signal_sq_mask h0 hX hJ V i _ y (mask_range hT (h0.trans_le hX) hn)
  rw [mask_profile A T W (fun y => conj (signal H X V i y) * signal H X V i y),hh,
    integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun b _ => hi x b)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi x b),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold f
  rw [integral_indicator (show MeasurableSet (x.subcell H b) from measurableSet_Ioc)]
end
end

                  
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical ComplexConjugate
noncomputable section

open E396Mesh

variable {X J n : ℕ} {H : ℕ → ℕ} {I U : Type}
    {A : I × U → ℕ} {T : I × U → ℝ} {D : I × U → ℕ} {W : I × U → ℝ → ℕ → ℂ}
    {V : E396Site → Fin J → I → U → ℂ} {x : E396Site} {b : Fin J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.piece (A : I × U → ℕ) (T : I × U → ℝ) (D : I × U → ℕ)
    (W : I × U → ℝ → ℕ → ℂ) (V : E396Site → Fin J → I → U → ℂ)
    (x : E396Site) (b : Fin J) (n : ℕ) (i : I × U) (y : ℝ) :=
  decode_mask (A i) (T i) (fun h => W i h (n % D i)) n y * ((‖V x b i.1 i.2‖^2:ℝ):ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.piece_integrable (hD : ∀ i, 0 < D i)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (A : I × U → ℕ) (V : E396Site → Fin J → I → U → ℂ)
    (x : E396Site) (b : Fin J) (n : ℕ) (i : I × U) :
    Integrable (piece A T D W V x b n i) :=
  (mask_integrable _ (hm i _ (Nat.mod_lt n (hD i))) n).mul_const _

variable [Fintype I] [Fintype U]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.decode_eq
    (hs : ∀ i : I × U, V x b i.1 i.2 ≠ 0 → A i = x.A ∧ T i = x.T H)
    (D : I × U → ℕ) (W : I × U → ℝ → ℕ → ℂ) (n : ℕ) :
    (fun y => x.decode H y (diag D W V x b y) n) =
      fun y => ∑ i, piece A T D W V x b n i y := by
  funext y
  have he (i : I × U) :
      piece A T D W V x b n i y =
        if x.selected H y n then W i (y - Real.log n) (n % D i) * ((‖V x b i.1 i.2‖^2:ℝ):ℂ)
        else 0 := by
    by_cases h : V x b i.1 i.2 = 0
    · simp [piece,h]
    obtain ⟨ha,ht⟩ := hs i h
    rw [piece,ha,ht,decode_mask,E396Site.selected]
    split_ifs <;> simp
  simp only [he,Finset.sum_ite_irrel,sum_const_zero,E396Site.decode,diag]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.decode_integrable
    (hs : ∀ i : I × U, V x b i.1 i.2 ≠ 0 → A i = x.A ∧ T i = x.T H)
    (hD : ∀ i, 0 < D i)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (n : ℕ) :
    Integrable (fun y => x.decode H y (diag D W V x b y) n) := by
  rw [decode_eq hs]
  exact integrable_finsetSum _ (fun i _ => piece_integrable hD hm A V x b n i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.decode_sum
    (hs : ∀ i : I × U, V x b i.1 i.2 ≠ 0 → A i = x.A ∧ T i = x.T H)
    (hD : ∀ i, 0 < D i)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (n : ℕ) :
    (∑ i, (T i:ℂ)⁻¹ * ∫ y in x.subcell H b, piece A T D W V x b n i y) =
      (x.T H:ℂ)⁻¹ * ∫ y in x.subcell H b, x.decode H y (diag D W V x b y) n := by
  rw [decode_eq hs,integral_finsetSum _ (fun i _ =>
    (piece_integrable hD hm A V x b n i).integrableOn),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : V x b i.1 i.2 = 0
  · simp [piece,h]
  rw [(hs i h).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.profile_sum (h0 : 0 < H X) (hX : H X ≤ X) (hJ : 0 < J)
    (hT : ∀ i, T i ≤ 1) (hD : ∀ i, 0 < D i)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (hs : ∀ x ∈ E396Site.box H X, ∀ b (i : I × U), V x b i.1 i.2 ≠ 0 →
      A i = x.A ∧ T i = x.T H) (hn : n ∈ Ico X (e396_B X)) :
    e396_local_profile A T D W (signal H X V) n =
      ∑ x ∈ E396Site.box H X, ∑ b, (x.T H:ℂ)⁻¹ *
        ∫ y in x.subcell H b, x.decode H y (diag D W V x b y) n := by
  calc
    _ = ∑ i, ∑ x ∈ E396Site.box H X, ∑ b,
        (T i:ℂ)⁻¹ * ∫ y in x.subcell H b, piece A T D W V x b n i y := by
      exact sum_congr rfl fun i _ =>
        mask_split h0 hX hJ V i (A i) (hT i) (hm i _ (Nat.mod_lt n (hD i))) hn
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => decode_sum (hs x hx b) hD hm n
end
end

                    
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical ENNReal
noncomputable section

open E396Mesh

variable {X J n : ℕ} {H : ℕ → ℕ} {x : E396Site} {b : Fin J}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.subcell_volume (x : E396Site) (H : ℕ → ℕ) {J : ℕ} (b : Fin J) :
    volume.real (x.subcell H b) = x.subPitch H J := by
  rw [subcell,cut_succ,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right
    (x.subPitch_nonneg H J)),add_sub_cancel_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.sum_subPitch (x : E396Site) (H : ℕ → ℕ) (hJ : 0 < J) :
    ∑ _ : Fin J, x.subPitch H J = x.pitch H := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,subPitch]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.sum_target (x : E396Site) (H : ℕ → ℕ) (hJ : 0 < J) (z : ℕ → ℝ) (n : ℕ) :
    (∑ b : Fin J, (x.T H:ℂ)⁻¹ * ∫ _y in x.subcell H b, x.target H z n) =
      ((if n ∈ Ico (x.start H) (x.stop H) then x.pitch H / x.T H * z (n-x.start H)
        else 0 : ℝ):ℂ) := by
  simp only [setIntegral_const,subcell_volume,Complex.real_smul]
  rw [← mul_sum,← sum_mul,← Complex.ofReal_sum,x.sum_subPitch H hJ]
  unfold target
  split_ifs <;> push_cast <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.integral_avg (X B : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hμ : volume S ≠ ∞) {f : ℝ → ℕ → ℂ}
    (hi : ∀ n, IntegrableOn (fun y => f y n) S) {r : ℝ}
    (he : ∀ y ∈ S, lowDigitRAvg X B (fun n => ‖f y n‖) ≤ r) :
    lowDigitRAvg X B (fun n => ‖∫ y in S, f y n‖) ≤ volume.real S * r := by
  have hh (n : ℕ) : IntegrableOn (fun y => lowDigitWeightAB X B n * ‖f y n‖) S :=
    (hi n).norm.const_mul _
  calc
    _ ≤ ∑ n ∈ Ico X B, lowDigitWeightAB X B n * ∫ y in S, ‖f y n‖ :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (lowDigitWeightAB_nonneg _ _ _)
    _ = ∫ y in S, lowDigitRAvg X B (fun n => ‖f y n‖) := by
      unfold lowDigitRAvg
      rw [integral_finsetSum _ (fun n _ => hh n)]
      exact sum_congr rfl fun n _ => (integral_const_mul _ _).symm
    _ ≤ ∫ _y in S, r := setIntegral_mono_on
      (integrable_finsetSum _ (fun n _ => hh n)) (integrableOn_const hμ) hS he
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

variable {I U : Type} [Fintype I] [Fintype U]
    {A : I × U → ℕ} {T : I × U → ℝ} {D : I × U → ℕ} {W : I × U → ℝ → ℕ → ℂ}
    {V : E396Site → Fin J → I → U → ℂ} {z : E396Site → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.contribution (H : ℕ → ℕ) (D : I × U → ℕ)
    (W : I × U → ℝ → ℕ → ℂ) (V : E396Site → Fin J → I → U → ℂ)
    (z : E396Site → ℕ → ℝ) (x : E396Site) (b : Fin J) (n : ℕ) :=
  (x.T H:ℂ)⁻¹ * ∫ y in x.subcell H b,
    x.decode H y (diag D W V x b y) n - x.target H (z x) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.profile_difference (h0 : 0 < H X) (hX : H X ≤ X) (hJ : 0 < J)
    (hT : ∀ i, T i ≤ 1) (hD : ∀ i, 0 < D i)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (hs : ∀ x ∈ E396Site.box H X, ∀ b (i : I × U), V x b i.1 i.2 ≠ 0 →
      A i = x.A ∧ T i = x.T H) (z : E396Site → ℕ → ℝ) (hn : n ∈ Ico X (e396_B X)) :
    e396_local_profile A T D W (signal H X V) n - (E396Site.synth H z X n:ℂ) =
      ∑ x ∈ E396Site.box H X, ∑ b, contribution H D W V z x b n := by
  rw [profile_sum h0 hX hJ hT hD hm hs hn,E396Site.synth,Complex.ofReal_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← x.sum_target H hJ (z x) n,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hf : IntegrableOn (fun y => x.decode H y (diag D W V x b y) n) (x.subcell H b) :=
    (decode_integrable (hs x hx b) hD hm n).integrableOn
  have hg : IntegrableOn (fun _ => x.target H (z x) n) (x.subcell H b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [contribution,integral_sub hf hg,mul_sub]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.subcell_error (hx : x.DecodeSite H)
    (hz : ∀ n, |z x n| ≤ 1) (hD : ∀ i, 0 < D i)
    (hW : ∀ i h, ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i)))
    (hV : ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (hs : ∀ i : I × U, V x b i.1 i.2 ≠ 0 → A i = x.A ∧ T i = x.T H)
    {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ y ∈ x.subcell H b,
      (𝔼 n ∈ range (x.len H), ‖diag D W V x b y (x.start H+n) - (z x n:ℂ)‖) ≤ r) :
    lowDigitRAvg x.X (e396_B x.X) (fun n => ‖contribution H D W V z x b n‖) ≤
      (x.T H)⁻¹ * (x.subPitch H J * x.allowance H r) := by
  let f (y : ℝ) (n : ℕ) := x.decode H y (diag D W V x b y) n - x.target H (z x) n
  have hi (n : ℕ) : IntegrableOn (fun y => f y n) (x.subcell H b) :=
    (decode_integrable hs hD hm n).integrableOn.sub (integrableOn_const measure_Ioc_lt_top.ne)
  have hl := integral_avg x.X (e396_B x.X) (S:=x.subcell H b) measurableSet_Ioc measure_Ioc_lt_top.ne
    (f:=f) hi (fun y hy => hx.allow (x.subcell_subset H b hy)
      (diag_bound hD hW hV y) hz hr (he y hy))
  rw [x.subcell_volume H b] at hl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hx.T_bounds.1.le))
  rw [lowDigitRAvg,lowDigitRAvg,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [contribution,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx.T_bounds.1.le,mul_left_comm]
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

open E396Mesh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.avg_norm_sum {I : Type} (X B : ℕ) (s : Finset I) (f : I → ℕ → ℂ) :
    lowDigitRAvg X B (fun n => ‖∑ i ∈ s, f i n‖) ≤
      ∑ i ∈ s, lowDigitRAvg X B (fun n => ‖f i n‖) := by
  simp only [lowDigitRAvg]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (lowDigitWeightAB_nonneg _ _ _)).trans_eq
      (mul_sum _ _ _)

variable {w : E396Window} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.mesh_decode (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ {I U : Type} [Fintype I] [Fintype U] {J : ℕ} [NeZero J]
      {A : I × U → ℕ} {T : I × U → ℝ} {D : I × U → ℕ} {W : I × U → ℝ → ℕ → ℂ}
      {V : E396Site → Fin J → I → U → ℂ} {z : E396Site → ℕ → ℝ} {err : E396Site → ℝ},
      E396UnitBound z → (∀ i, T i ≤ 1) → (∀ i, 0 < D i) →
      (∀ i h, ∀ r < D i, ‖W i h r‖ ≤ 1) →
      (∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) →
      (∀ x ∈ E396Site.box H X, ∀ b, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) →
      (∀ x ∈ E396Site.box H X, ∀ b (i : I × U), V x b i.1 i.2 ≠ 0 →
        A i = x.A ∧ T i = x.T H) →
      (∀ x ∈ E396Site.box H X, 0 ≤ err x) →
      (∀ x ∈ E396Site.box H X, ∀ b, ∀ y ∈ x.subcell H b,
        (𝔼 n ∈ range (x.len H), ‖diag D W V x b y (x.start H+n) - (z x n:ℂ)‖) ≤ err x) →
      lowDigitRAvg X (e396_B X) (fun n =>
        ‖e396_local_profile A T D W (signal H X V) n - (E396Site.synth H z X n:ℂ)‖) ≤
        8 * hH.sites.avg X err + hH.decode_loss X := by
  filter_upwards [hH.tendsto.eventually_gt_atTop 0,hH.2,hH.decode_sites,hH.decode_aggregate]
    with X h0 h₄ hx ha
  intro I U _ _ J _ A T D W V z err hz hT hD hW hm hV hs hr he
  have hJ := NeZero.pos J
  have hX := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h₄
  have h₁ : lowDigitRAvg X (e396_B X) (fun n =>
      ‖e396_local_profile A T D W (signal H X V) n - (E396Site.synth H z X n:ℂ)‖) ≤
      ∑ x ∈ E396Site.box H X, lowDigitRAvg X (e396_B X)
        (fun n => ‖∑ b, contribution H D W V z x b n‖) := by
    refine le_trans ?_ (avg_norm_sum X (e396_B X) (E396Site.box H X)
      (fun x n => ∑ b, contribution H D W V z x b n))
    exact lowDigitRAvg_mono fun n hn =>
      (congrArg (fun c : ℂ => ‖c‖) (profile_difference h0 hX hJ hT hD hm hs z hn)).le
  refine h₁.trans (le_trans (sum_le_sum fun x h => ?_) (ha err hr))
  refine (avg_norm_sum X (e396_B X) univ (contribution H D W V z x)).trans ?_
  have hXX := ((E396Site.mem_box H X x).mp h).1
  have hb (b : Fin J) := subcell_error (hx x h) (hz x) hD hW hm (hV x h b)
    (hs x h b) (hr x h) (he x h b)
  rw [← hXX]
  refine (sum_le_sum (fun b _ => hb b)).trans_eq ?_
  rw [← mul_sum,← sum_mul,x.sum_subPitch H hJ]
  ring
end
end

               
section
open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

open E396Mesh

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q} {z : E396Site → ℕ → ℝ}

                                                                         
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Input.localLift (h : E396Mesh.Input hH hQ z) (hz : E396UnitBound z)
    : w.localLift Q (w.synthesize H z) := by
  intro ε hε
  obtain ⟨η,ξ,hη,hξ,ht⟩ := E396Mesh.budget hε
  obtain ⟨b,hb⟩ := h ξ hξ
  refine ⟨((b+6:ℕ):ℝ),?_⟩
  intro δ hδ
  filter_upwards [hb δ hδ,w.cofinal (eventually_ge_atTop 2),w.cofinal L_bounds,
    w.cofinal (L_small hδ),w.cofinal (cost_small H b hξ),
    w.cofinal ((L_tendsto.const_div_atTop 8).eventually (gt_mem_nhds hξ)),
    hH.sites_core_loss.eventually (gt_mem_nhds hξ),
    hH.decode_loss_tendsto.eventually (gt_mem_nhds hξ),hH.synthesize_eq hz,
    hH.mesh_decode,hH.tendsto.eventually_gt_atTop 0,hH.2,hQ.jump_translate hH,hQ.grid_many 0]
    with X hs hX hL hLu hC hbar hcore hdec hsyn hread h0 h4 htr hne
  have hh : H X ≤ X := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans h4
  have hQ' : (Q X).Nonempty := Finset.card_pos.mp (by simpa using hne)
  have := E396Mesh.instFactL X
  have hx : 0 < X := h0.trans_le hh
  have hJ : 0 < X^b := pow_pos hx _
  have : NeZero (X^b) := ⟨hJ.ne'⟩
  have hK : 0 < X^(b+5) := pow_pos hx _
  obtain ⟨I,U,hI,hU,V,π,A,T,D,W,r,s,hcard,hA,hD,hW,hm,hV,hAT,hr,hdiag,hr',hs,hstep,hs'⟩ := hs
  have hloss := E396Mesh.signal_loss π h0 hh hJ hV htr hs hstep hQ'
  let B := 3 * (hQ.jumps hH).avg X s + 4 * hH.sites.avg X (fun x =>
    if ¬ x.core H then 1 else 0) + 8/L X
  have hb' : B ≤ 8 * ξ := by
    change 8/L X < ξ at hbar
    change hH.sites.avg X (fun x => if ¬ x.core H then 1 else 0) < ξ at hcore
    unfold B
    linarith only [hs',hcore,hbar]
  have hE := E396Mesh.signal_energy hV
  refine ⟨I,U,U,hI,hU,hU,L X,E396Mesh.instFactL X,A,T,η,B,derivativeCost H X (X^b),
    X^(b+5),signal H X V,permMatrix π,D,W,hL.1,hLu,hcard,hA,
    by unfold L; linarith,hK,cutoff_size hX b,signal_L2 hV,hE.trans (hL.1.trans hLu),
    by unfold derivativeCost; positivity,
    fun N hN => signal_derivative hV hJ N (hK.trans_le hN),hloss,hD,
    fun i t _ n hn => hW i t n hn,hm,hη,?_⟩
  refine E396Mesh.spend hη hξ ht hL.2.2.1 hL.2.2.2 hE hC ?_ hb'
  have he := hread (A:=A) (T:=T) (D:=D) (W:=W) (V:=V) (err:=r)
    hz (fun i => (hA i).2.2.2) (fun i => (hD i).1) hW hm hV hAT hr hdiag
  have hsub (n : ℕ) :
      ‖((w.synthesize H z).val X n:ℂ) - e396_local_profile A T D W (signal H X V) n‖ =
      ‖e396_local_profile A T D W (signal H X V) n - (E396Site.synth H z X n:ℂ)‖ := by
    rw [hsyn n,norm_sub_rev]
  simp_rw [hsub]
  change hH.decode_loss X < ξ at hdec
  exact he.trans (by linarith only [hr',hdec])
end
end

                   
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.mesh_tags (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ j < Nat.sqrt (Nat.log 2 X),
      let a := X * 2^j
      let t := (H X:ℝ)^2 / (2*a)
      X ≤ a ∧ a ≤ e396_B X ∧ (a:ℝ)⁻¹ ≤ t ∧ t ≤ 1 := by
  filter_upwards [hH.tendsto.eventually_ge_atTop 2,hH.2] with X hh hx j hj
  intro a t
  have ha : X ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  have he : a ≤ e396_B X := Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le)
  have h₀ : (2:ℝ) ≤ H X := by exact_mod_cast hh
  have h₁ : (H X:ℝ)^2 ≤ a := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < H X)
      (by decide : 2 ≤ 4)).trans (hx.trans ha)
  have hp : (0:ℝ) < a := by nlinarith
  refine ⟨ha,he,?_,?_⟩
  · unfold t
    field_simp
    nlinarith
  · rw [show t = (H X:ℝ)^2 / (2*a) from rfl,div_le_one (by positivity)]
    linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.site_tags (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ x ∈ E396Site.box H X,
      X ≤ x.A ∧ x.A ≤ e396_B X ∧ (x.A:ℝ)⁻¹ ≤ x.T H ∧ x.T H ≤ 1 := by
  filter_upwards [hH.mesh_tags] with X h x hx
  obtain ⟨rfl,hj,_⟩ := (E396Site.mem_box H X x).mp hx
  exact h _ hj
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Filter α} {κ : α → Type*}
    (tag : ∀ X, κ X → ℕ × ℕ) (p : ∀ X, κ X → E396Profile)
    (S : ∀ X, Finset (κ X)) (t : α → ℕ × ℕ) {ρ : ℝ} {f g : α → E396Profile}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_tendsto (hρ : 0 < ρ)
    (hp : ∀ᶠ X in U, ∀ j ∈ S X, E396Profile.Unit (p X j))
    (hf : ∀ᶠ X in U, E396Profile.Unit (f X)) (hg : ∀ᶠ X in U, E396Profile.Unit (g X))
    (hB : ∃ B : ℕ, ∀ᶠ X in U, (e396_profileNear (tag X) (p X) ρ (S X) (t X) (f X)).card ≤ B)
    (hB' : ∃ B : ℕ, ∀ᶠ X in U, (e396_profileNear (tag X) (p X) ρ (S X) (t X) (g X)).card ≤ B)
    (he : Tendsto (fun X => e396_profileDist (t X).2 (f X) (g X)) U (𝓝 0)) :
    Tendsto (fun X => ∑ j ∈ S X,
      (e396_profilePsi (tag X) (p X) ρ (S X) (t X) (f X) j -
       e396_profilePsi (tag X) (p X) ρ (S X) (t X) (g X) j)^2) U (𝓝 0) := by
  obtain ⟨A,hA⟩ := hB
  obtain ⟨B,hB⟩ := hB'
  have hu := he.sqrt.const_mul (16 * ((max A B:ℕ):ℝ) / ρ)
  rw [Real.sqrt_zero,mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ hu
  filter_upwards [hp,hf,hg,hA,hB] with X hp hf hg ha hb
  exact e396_profilePsi_diff _ _ _ _ hρ hp hf hg
    (ha.trans (le_max_left _ _)) (hb.trans (le_max_right _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_tendsto_subtype (hρ : 0 < ρ)
    (hp : ∀ᶠ X in U, ∀ j ∈ S X, E396Profile.Unit (p X j))
    (hf : ∀ᶠ X in U, E396Profile.Unit (f X)) (hg : ∀ᶠ X in U, E396Profile.Unit (g X))
    (hB : ∃ B : ℕ, ∀ᶠ X in U, (e396_profileNear (tag X) (p X) ρ (S X) (t X) (f X)).card ≤ B)
    (hB' : ∃ B : ℕ, ∀ᶠ X in U, (e396_profileNear (tag X) (p X) ρ (S X) (t X) (g X)).card ≤ B)
    (he : Tendsto (fun X => e396_profileDist (t X).2 (f X) (g X)) U (𝓝 0)) :
    Tendsto (fun X => ∑ j : ↥(S X),
      (e396_profilePsi (tag X) (p X) ρ (S X) (t X) (f X) j.val -
       e396_profilePsi (tag X) (p X) ρ (S X) (t X) (g X) j.val)^2) U (𝓝 0) := by
  refine (e396_profilePsi_tendsto tag p S t hρ hp hf hg hB hB' he).congr' ?_
  exact Eventually.of_forall fun X => (Finset.sum_coe_sort (S X) (fun j =>
    (e396_profilePsi (tag X) (p X) ρ (S X) (t X) (f X) j -
     e396_profilePsi (tag X) (p X) ρ (S X) (t X) (g X) j)^2)).symm
end
end

                  
section
open Finset
open scoped BigOperators
noncomputable section

variable {M D c p : ℕ}

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_u_sum (hD : D ≤ M) (f : ℕ → ℝ) :
    (∑ u : E396SelUnit M, if u.1.val = D then f u.2.val else 0) =
      ∑ a ∈ e396_sel_units D, f a := by
  let d : Fin (M+1) := ⟨D,Nat.lt_succ_of_le hD⟩
  rw [Fintype.sum_sigma,sum_eq_single d]
  · change (∑ a : ↥(e396_sel_units D), if D=D then f a.val else 0) = _
    simp only [ite_true,Finset.sum_coe_sort]
  · intro j _ hj
    have hne : j.val ≠ D := fun he => hj (Fin.ext he)
    exact sum_eq_zero fun _ _ => ite_eq_right hne
  · intro hd
    exact (hd (mem_univ d)).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sel_term (c D : ℕ) (f : ℕ → ℝ) (u : E396SelUnit M) : ℝ :=
  if u.1.val = D then f u.2.val / Real.sqrt c / Real.sqrt D.totient else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_term_sub (c D : ℕ) (f g : ℕ → ℝ) (u : E396SelUnit M) :
    e396_sel_term c D f u - e396_sel_term c D g u =
      e396_sel_term c D (fun a => f a - g a) u := by
  unfold e396_sel_term
  split <;> simp only [sub_div,sub_self]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_term_perm (c : ℕ) (hp : Nat.Coprime p D) (f : ℕ → ℝ)
    (u : E396SelUnit M) :
    e396_sel_term c D f (e396_sel_perm M p u) =
      e396_sel_term c D (fun a => f ((p*a) % D)) u := by
  unfold e396_sel_term
  change (if u.1.val = D then f (e396_sel_perm M p u).2.val / Real.sqrt c / Real.sqrt D.totient else 0) = _
  by_cases h : u.1.val = D
  · rw [ite_eq_left h,ite_eq_left h]
    have he : (e396_sel_perm M p u).2.val = (p*u.2.val) % D := by
      exact (e396_sel_perm_snd u (h.symm ▸ hp)).trans (congrArg (fun d => p*u.2.val % d) h)
    rw [he]
  rw [ite_eq_right h,ite_eq_right h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_term_nonzero {f : ℕ → ℝ} {u : E396SelUnit M}
    (h : e396_sel_term c D f u ≠ 0) : u.1.val = D ∧ f u.2.val ≠ 0 := by
  unfold e396_sel_term at h
  split at h
  · exact ⟨by assumption,fun hf => h (by rw [hf,zero_div,zero_div])⟩
  exact (h rfl).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_term_sum (c : ℕ) (hD : D ≤ M) (f g : ℕ → ℝ) :
    (∑ u : E396SelUnit M, e396_sel_term c D f u ^ 2 * g u.2.val) =
      (𝔼 a ∈ e396_sel_units D, f a ^ 2 * g a) / c := by
  have he (u : E396SelUnit M) : e396_sel_term c D f u ^ 2 * g u.2.val =
      if u.1.val = D then f u.2.val ^ 2 * g u.2.val / (D.totient:ℝ) / (c:ℝ) else 0 := by
    unfold e396_sel_term
    split
    · rw [div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    simp
  simp_rw [he]
  rw [e396_sel_u_sum hD (fun a => f a ^ 2 * g a / (D.totient:ℝ) / (c:ℝ)),
    expect_eq_sum_div_card,e396_sel_units_card,Finset.sum_div,Finset.sum_div]
end
end

                    
section
open Finset
open scoped BigOperators
noncomputable section

variable {I κ τ : Type} [Fintype κ] [Fintype τ] {M c : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sel_v (M c : ℕ) (d : κ → ℕ) (ψ : κ → ℕ → I → ℝ)
    (j : I) (u : E396SelUnit M) : ℂ :=
  (Real.sqrt (∑ i, e396_sel_term c (d i) (fun a => ψ i a j) u ^ 2) : ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_v_sq (c : ℕ) (d : κ → ℕ) (ψ : κ → ℕ → I → ℝ) (j : I)
    (u : E396SelUnit M) :
    ‖e396_sel_v M c d ψ j u‖ ^ 2 =
      ∑ i, e396_sel_term c (d i) (fun a => ψ i a j) u ^ 2 := by
  rw [e396_sel_v,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_v_support {d : κ → ℕ} {ψ : κ → ℕ → I → ℝ} {j : I}
    {u : E396SelUnit M} (h : e396_sel_v M c d ψ j u ≠ 0) :
    ∃ i, u.1.val = d i ∧ ψ i u.2.val j ≠ 0 := by
  by_contra hn
  have he (i : κ) : e396_sel_term c (d i) (fun a => ψ i a j) u = 0 := by
    by_contra hi
    exact hn ⟨i,e396_sel_term_nonzero hi⟩
  apply h
  simp [e396_sel_v,he]

variable [Fintype I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_v_sum (c : ℕ) {d : κ → ℕ} (hd : ∀ i, d i ≤ M)
    (ψ : κ → ℕ → I → ℝ) (Z : I → ℕ → ℝ) :
    (∑ j, ∑ u, ‖e396_sel_v M c d ψ j u‖^2 * Z j u.2.val) =
      (∑ i, 𝔼 a ∈ e396_sel_units (d i), ∑ j, ψ i a j^2 * Z j a) / c := by
  simp_rw [e396_sel_v_sq,sum_mul]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [e396_sel_term_sum c (hd i)]
  rw [← Finset.sum_div,expect_sum_comm]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_limit (hcard : Fintype.card κ ≤ c) {err : ℝ} (herr : 0 ≤ err)
    {f : κ → ℝ} (h : ∀ i, f i ≤ err) :
    (∑ i, f i) / c ≤ err := by
  by_cases hc : c = 0
  · simpa [hc] using herr
  rw [div_le_iff₀ (by positivity : 0 < (c:ℝ))]
  calc
    _ ≤ ∑ _ : κ, err := sum_le_sum fun i _ => h i
    _ = (Fintype.card κ : ℝ) * err := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (c:ℝ) * err := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) herr
    _ = _ := mul_comm _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_v_mass (hcard : Fintype.card κ ≤ c) {d : κ → ℕ}
    (hd : ∀ i, 0 < d i ∧ d i ≤ M) {err : ℝ} (herr : 0 ≤ err)
    {ψ : κ → ℕ → I → ℝ}
    (hψ : ∀ i a, a < d i → Nat.Coprime a (d i) → ∑ j, ψ i a j ^ 2 ≤ err) :
    ∑ j, ∑ u, ‖e396_sel_v M c d ψ j u‖^2 ≤ err := by
  have he := e396_sel_v_sum c (fun i => (hd i).2) ψ (fun _ _ => 1)
  simp only [mul_one] at he
  rw [he]
  refine e396_sel_limit hcard herr fun i => expect_le (e396_sel_units_nonempty (hd i).1) ?_
  intro a ha
  exact hψ i a (e396_sel_units_mem.mp ha).1 (e396_sel_units_mem.mp ha).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_sqrt_diff (f g : κ → ℝ) :
    ‖((Real.sqrt (∑ i, f i ^ 2) : ℝ) : ℂ) - ((Real.sqrt (∑ i, g i ^ 2) : ℝ) : ℂ)‖^2
      ≤ ∑ i, (f i - g i)^2 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,sub_sq,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp_rw [sub_sq, mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,←mul_sum]
  linarith only [Real.sum_mul_le_sqrt_mul_sqrt univ f g]
end
end

                    
section
open Finset
open scoped BigOperators
noncomputable section

variable {I κ τ : Type} [Fintype κ] [Fintype τ] [Fintype I] {M c : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_v_jump (hcard : Fintype.card κ ≤ c) {d : κ → ℕ} {d' : τ → ℕ}
    (hd : ∀ i, 0 < d i ∧ d i ≤ M) {err : ℝ} (herr : 0 ≤ err)
    {ψ : κ → ℕ → I → ℝ} {ψ' : τ → ℕ → I → ℝ}
    (σ : κ ≃ τ) {p q : ℕ} (hσ : ∀ i, d i = d' (σ i))
    (hp : ∀ i, Nat.Coprime p (d i)) (hq : ∀ i, Nat.Coprime q (d i))
    (hψ : ∀ i a, a < d i → Nat.Coprime a (d i) →
      ∑ j, (ψ i (p*a % d i) j - ψ' (σ i) (q*a % d i) j)^2 ≤ err) :
    ∑ j, ∑ u, ‖e396_sel_v M c d ψ j (e396_sel_perm M p u) -
      e396_sel_v M c d' ψ' j (e396_sel_perm M q u)‖^2 ≤ err := by
  let δ : κ → ℕ → I → ℝ := fun i a j =>
    ψ i (p*a % d i) j - ψ' (σ i) (q*a % d i) j
  refine le_trans ?_ (e396_sel_v_mass (ψ := δ) hcard hd herr hψ)
  refine sum_le_sum fun j _ => sum_le_sum fun u _ => ?_
  rw [e396_sel_v_sq,e396_sel_v,e396_sel_v,← σ.sum_comp (fun i =>
    e396_sel_term c (d' i) (fun a => ψ' i a j) (e396_sel_perm M q u)^2)]
  refine (e396_sel_sqrt_diff _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  rw [← hσ i,e396_sel_term_perm _ (hp i),e396_sel_term_perm _ (hq i),e396_sel_term_sub]
 

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_L1 (hcard : Fintype.card κ ≤ c) {d : κ → ℕ} (hd : ∀ i, 0 < d i)
    {err : ℝ} (herr : 0 ≤ err) {s : Finset ℕ} {F : κ → ℕ → ℕ → ℝ} {z : κ → ℕ → ℝ}
    (hF : ∀ i a, a < d i → Nat.Coprime a (d i) →
      𝔼 n ∈ s, |F i a n - z i n| ≤ err) :
    (𝔼 n ∈ s, |(∑ i, 𝔼 a ∈ e396_sel_units (d i), F i a n) / c -
      (∑ i, z i n) / c|) ≤ err := by
  calc
    _ ≤ 𝔼 n ∈ s, (∑ i, 𝔼 a ∈ e396_sel_units (d i), |F i a n - z i n|) / c := by
      refine expect_le_expect fun n _ => ?_
      rw [← sub_div,abs_div,Nat.abs_cast,← sum_sub_distrib]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      have h := abs_expect_le (e396_sel_units (d i)) (fun a => F i a n - z i n)
      rw [expect_sub_distrib,expect_const (e396_sel_units_nonempty (hd i))] at h
      exact h
    _ ≤ err := by
      rw [← expect_div,expect_sum_comm]
      refine e396_sel_limit hcard herr fun i => ?_
      rw [expect_comm]
      refine expect_le (e396_sel_units_nonempty (hd i)) fun a ha => ?_
      exact hF i a (e396_sel_units_mem.mp ha).1 (e396_sel_units_mem.mp ha).2
end
end

                  
section
open Finset MeasureTheory
open scoped BigOperators
noncomputable section

variable {I : Type} {c J M p q : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.selVector (M : ℕ) (S : E396Site → Finset (Fin c)) (D : Fin c → E396Site → ℕ)
    (ψ : E396Site → Fin J → Fin c → ℕ → I → ℝ)
    (x : E396Site) (b : Fin J) : I → E396SelUnit M → ℂ :=
  e396_sel_v M c (fun i : ↥(S x) => D i.val x) (fun i => ψ x b i.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.selDecoder (d : I → ℕ) (W : I → ℝ → ℕ → ℝ) (i : I × E396SelUnit M)
    (h : ℝ) (n : ℕ) : ℂ :=
  (W i.1 h (e396_sel_inv (d i.1) i.2.2.val * n % d i.1) : ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selDecoder_bound {d : I → ℕ} {W : I → ℝ → ℕ → ℝ}
    (hd : ∀ j, 0 < d j) (hW : ∀ j h, ∀ n < d j, |W j h n| ≤ 1) (i : I × E396SelUnit M)
    (h : ℝ) (n : ℕ) : ‖selDecoder d W i h n‖ ≤ 1 := by
  rw [selDecoder,Complex.norm_real,Real.norm_eq_abs]
  exact hW _ _ _ (Nat.mod_lt _ (hd _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selDecoder_continuous {d : I → ℕ} {W : I → ℝ → ℕ → ℝ}
    (hd : ∀ j, 0 < d j) (hW : ∀ j, ∀ n < d j, Continuous fun h => W j h n)
    (i : I × E396SelUnit M) (n : ℕ) : Continuous fun h => selDecoder d W i h n := by
  exact Complex.continuous_ofReal.comp (hW _ _ (Nat.mod_lt _ (hd _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selDecoder_integrable {d : I → ℕ} {W : I → ℝ → ℕ → ℝ}
    (hd : ∀ j, 0 < d j) (hW : ∀ j, ∀ n < d j, Continuous fun h => W j h n)
    (i : I × E396SelUnit M) (n : ℕ) (t : ℝ) :
    IntegrableOn (fun h => selDecoder d W i h n) (Set.Ioc 0 t) :=
  ((selDecoder_continuous hd hW i n).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

variable {H : ℕ → ℕ} {S : E396Site → Finset (Fin c)} {D : Fin c → E396Site → ℕ}
    {ψ : E396Site → Fin J → Fin c → ℕ → I → ℝ}
    {x y : E396Site} {b b' : Fin J} {d A : I → ℕ} {T : I → ℝ} {W : I → ℝ → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_support
    (hs : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) → ∀ j, ψ x b i a j ≠ 0 →
      A j = x.A ∧ T j = x.T H)
    (i : I × E396SelUnit M) (hi : selVector M S D ψ x b i.1 i.2 ≠ 0) :
    A i.1 = x.A ∧ T i.1 = x.T H := by
  obtain ⟨k,hD,hk⟩ := e396_sel_v_support hi
  have ha := e396_sel_units_mem.mp i.2.2.property
  exact hs k.val k.property _ (ha.1.trans_eq hD) (by rw [← hD]; exact ha.2) _ hk

variable [Fintype I]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_unit
    (hD : ∀ i ∈ S x, 0 < D i x ∧ D i x ≤ M)
    (hψ : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) → ∑ j, ψ x b i a j^2 ≤ 1) :
    ∑ j, ∑ u, ‖selVector M S D ψ x b j u‖^2 ≤ 1 := by
  apply e396_sel_v_mass _ _ zero_le_one
  · exact fun i => hψ i.val i.property
  · rw [Fintype.card_coe]
    simpa using card_le_univ (S x)
  · exact fun i => hD i.val i.property

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_jump {err : ℝ} (herr : 0 ≤ err)
    (hD : ∀ i ∈ S x, 0 < D i x ∧ D i x ≤ M) (σ : ↥(S x) ≃ ↥(S y))
    (hσ : ∀ i, D i.val x = D (σ i).val y)
    (hp : ∀ i ∈ S x, Nat.Coprime p (D i x)) (hq : ∀ i ∈ S x, Nat.Coprime q (D i x))
    (hψ : ∀ i : ↥(S x), ∀ a < D i.val x, Nat.Coprime a (D i.val x) →
      ∑ j, (ψ x b i.val (p*a % D i.val x) j -
        ψ y b' (σ i).val (q*a % D i.val x) j)^2 ≤ err) :
    ∑ j, ∑ u, ‖selVector M S D ψ x b j (e396_sel_perm M p u) -
      selVector M S D ψ y b' j (e396_sel_perm M q u)‖^2 ≤ err := by
  exact e396_sel_v_jump (by rw [Fintype.card_coe]; simpa using card_le_univ (S x))
    (fun i => hD i.val i.property) herr σ hσ (fun i => hp i.val i.property)
    (fun i => hq i.val i.property) hψ
end
end

                   
section
open Finset
open scoped BigOperators
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {I : Type} [Fintype I] {J : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.SelSite (P : E396Mesh.Field H) (M : ℕ)
    (D : Fin P.c → E396Site → ℕ) (W : I → ℝ → ℕ → ℝ)
    (ψ : E396Site → Fin J → Fin P.c → ℕ → I → ℝ) (x : E396Site) (err : ℝ) : Prop :=
  (∀ i ∈ P.S x, 0 < D i x ∧ D i x ≤ M) ∧
  ∀ b : Fin J, ∀ y ∈ x.subcell H b, ∀ i ∈ P.S x, ∀ a < D i x, Nat.Coprime a (D i x) →
    (𝔼 n ∈ range (x.len H), |(∑ j, ψ x b i a j^2 *
      W j (y - Real.log (x.start H+n)) (e396_sel_inv (D i x) a * (x.start H+n) % D i x)) -
      P.z i x n|) ≤ err

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.SelJump (P : E396Mesh.Field H) (M : ℕ)
    (D : Fin P.c → E396Site → ℕ) (ψ : E396Site → Fin J → Fin P.c → ℕ → I → ℝ)
    (e : E396Jump) (err : ℝ) : Prop :=
  ∃ σ : ↥(P.S e.x) ≃ ↥(P.S (e.y H)),
    (∀ i ∈ P.S e.x, 0 < D i e.x ∧ D i e.x ≤ M) ∧
    (∀ i, D i.val e.x = D (σ i).val (e.y H)) ∧
    (∀ i ∈ P.S e.x, Nat.Coprime e.p (D i e.x)) ∧
    (∀ i ∈ P.S e.x, Nat.Coprime e.q (D i e.x)) ∧
    ∀ b c : Fin J, ∀ t ∈ e.x.subcell H b,
      t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
      ∀ i : ↥(P.S e.x), ∀ a < D i.val e.x, Nat.Coprime a (D i.val e.x) →
        ∑ j, (ψ e.x b i.val (e.p*a % D i.val e.x) j -
          ψ (e.y H) c (σ i).val (e.q*a % D i.val e.x) j)^2 ≤ err

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Selection (hH : w.superScale H) (hQ : w.StableBand F H R Q)
    (P : E396Mesh.Field H) (X J M : ℕ) (δ ε : ℝ)
    (D : Fin P.c → E396Site → ℕ) (A : I → ℕ) (T : I → ℝ) (d : I → ℕ)
    (W : I → ℝ → ℕ → ℝ) (ψ : E396Site → Fin J → Fin P.c → ℕ → I → ℝ)
    (r : E396Site → ℝ) (s : E396Jump → ℝ) : Prop where
  size : ((M:ℝ)+1)^2 ≤ (X:ℝ)^δ
  tags : ∀ j, X ≤ A j ∧ A j ≤ e396_B X ∧ (A j:ℝ)⁻¹ ≤ T j ∧ T j ≤ 1
  period : ∀ j, 0 < d j ∧ d j ≤ M
  bound : ∀ j h, ∀ n < d j, |W j h n| ≤ 1
  cont : ∀ j, ∀ n < d j, Continuous fun h => W j h n
  unit : ∀ x ∈ E396Site.box H X, ∀ b, ∀ i ∈ P.S x, ∀ a < D i x, Nat.Coprime a (D i x) →
    ∑ j, ψ x b i a j^2 ≤ 1
  support : ∀ x ∈ E396Site.box H X, ∀ b, ∀ i ∈ P.S x, ∀ a < D i x, Nat.Coprime a (D i x) →
    ∀ j, ψ x b i a j ≠ 0 → A j = x.A ∧ T j = x.T H ∧ d j = D i x
  site_nonneg : ∀ x ∈ E396Site.box H X, 0 ≤ r x
  site : ∀ x ∈ E396Site.box H X, 2 ≤ r x ∨ P.SelSite M D W ψ x (r x)
  site_avg : hH.sites.avg X r ≤ ε
  jump_nonneg : ∀ e ∈ E396Jump.box H Q X, 0 ≤ s e
  jump : ∀ e ∈ E396Jump.box H Q X, e.x.core H → 4 ≤ s e ∨ P.SelJump M D ψ e (s e)
  jump_avg : (hQ.jumps hH).avg X s ≤ ε
end
end

              
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d X K M : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.J (P : E396Mesh.Field H) (d X : ℕ) := X ^ P.G.slideExp (P.exponent d)

variable {J : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.center (H : ℕ → ℕ) (x : E396Site) {J : ℕ} (b : Fin J) :=
  x.cut H J (b.val+1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.center_mem {x : E396Site} (hx : x ∈ E396Site.box H X) (b : Fin J) :
    x.center H b ∈ x.subcell H b := by
  have hp := E396Site.pitch_pos hx
  have hJ : 0 < J := Nat.zero_lt_of_lt b.isLt
  have hs : 0 < x.subPitch H J := div_pos hp (by positivity)
  exact ⟨by rw [center,x.cut_succ]; linarith,le_rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.tag (B : E396Mesh.Frame P) (i : Fin P.c) (x : E396Site) :=
  (x.A,B.D i x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.atCenter (B : E396Mesh.Frame P) (x : E396Site) (b : Fin J)
    (i : Fin P.c) (a : ℕ) := B.profile i x (x.center H b) a

                                                                
                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Book (B : E396Mesh.Frame P) (X J K M : ℕ) (ρ : ℝ) where
  κ : Type
  S : Finset κ
  tag : κ → ℕ × ℕ
  p : κ → E396Profile
  period : ∀ j ∈ S, 0 < (tag j).2 ∧ (tag j).2 ≤ M
  site : ∀ j ∈ S, ∃ x ∈ E396Site.box H X, (tag j).1 = x.A
  candidate : ∀ j ∈ S, E396Profile.Candidate P.G H K (tag j).2 (p j)
  sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → tag i = tag j → ρ ≤ e396_profileDist (tag i).2 (p i) (p j)
  cover : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∀ i ∈ P.S x,
    0 < B.D i x → B.D i x ≤ M → ∀ a ∈ e396_sel_units (B.D i x), ∀ j ≤ K,
      (∀ r k : ℕ, B.model i x (x.center H b) a j (r+B.D i x*k) =
        B.model i x (x.center H b) a j r) →
      ∃ l ∈ S, B.tag i x = tag l ∧
        e396_profileDist (B.D i x) (B.model i x (x.center H b) a j) (p l) < ρ

variable (C : E396Mesh.Book B X J K M ρ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.A (j : ↥C.S) := (C.tag j.val).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.D (j : ↥C.S) := (C.tag j.val).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.T (j : ↥C.S) : ℝ := (H X:ℝ)^2 / (2 * C.A j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.W (j : ↥C.S) (h : ℝ) (r : ℕ) := C.p j.val r (e396_unslide (C.T j) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.ψ (x : E396Site) (b : Fin J) (i : Fin P.c) (a : ℕ) (j : ↥C.S) : ℝ :=
  e396_profilePsi C.tag C.p ρ C.S (B.tag i x) (B.atCenter x b i a) j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.near (x : E396Site) (b : Fin J) (i : Fin P.c) (a : ℕ) :=
  e396_profileNear C.tag C.p ρ C.S (B.tag i x) (B.atCenter x b i a)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.unit (j : C.κ) (hj : j ∈ C.S) : E396Profile.Unit (C.p j) :=
  (C.candidate j hj).unit

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.T_eq (j : ↥C.S) {x : E396Site} (hx : x ∈ E396Site.box H X)
    (he : C.A j = x.A) : C.T j = x.T H := by
  unfold T E396Site.T
  rw [he,((E396Site.mem_box H X x).mp hx).1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.sum_le (hρ : 0 < ρ) (x : E396Site) (b : Fin J) (i : Fin P.c) (a : ℕ) :
    ∑ j, C.ψ x b i a j ^ 2 ≤ 1 := by
  refine le_trans (le_of_eq (Finset.sum_coe_sort C.S (fun k =>
    (e396_profilePsi C.tag C.p ρ C.S (B.tag i x) (B.atCenter x b i a) k)^2))) ?_
  exact e396_profilePsi_sum_le C.tag C.p C.S (B.tag i x) (B.atCenter x b i a) hρ


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.support (hρ : 0 < ρ) (x : E396Site) (b : Fin J) (i : Fin P.c) (a : ℕ)
    (j : ↥C.S) (h : C.ψ x b i a j ≠ 0) :
    B.tag i x = C.tag j.val ∧ e396_profileDist (B.D i x) (B.atCenter x b i a) (C.p j.val) < 4*ρ :=
  e396_profilePsi_support C.tag C.p C.S (B.tag i x) (B.atCenter x b i a) hρ h
end
end

                 
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396EdgeShift (D a f i : ℕ) := (e396_sel_inv D a*(f+i)) % D

variable {D a : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396EdgeShift_inj (ha : a ∈ e396_sel_units D) (f : ℕ) :
    Set.InjOn (e396EdgeShift D a f) (↑(range D) : Set ℕ) := by
  intro i hi j hj he
  have hh : f+i ≡ f+j [MOD D] :=
    (e396_sel_scramble_mod ha (f+i)).symm.trans
      (show a*e396EdgeShift D a f i ≡ f+j [MOD D] by
        rw [he]; exact e396_sel_scramble_mod ha _)
  have he' := (ZMod.natCast_eq_natCast_iff _ _ D).mpr hh
  rw [Nat.cast_add,Nat.cast_add,add_right_inj] at he'
  have hu := (ZMod.natCast_eq_natCast_iff _ _ D).mp he'
  exact hu.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396EdgeShift_dist (ha : a ∈ e396_sel_units D) (f : ℕ) (F J : E396Profile) :
    e396_profileDist D F J =
      e396_profileDist D (F ∘ e396EdgeShift D a f) (J ∘ e396EdgeShift D a f) := by
  have hd := Nat.zero_lt_of_lt (e396_sel_units_mem.mp ha).1
  have hinj := e396EdgeShift_inj ha f
  have he : (range D).image (e396EdgeShift D a f) = range D := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hd)
    rw [card_image_of_injOn hinj]
  unfold e396_profileDist
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
  congr 1
  conv_lhs => arg 1; rw [← he]
  exact sum_image hinj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396EdgeShift_mul (ha : a ∈ e396_sel_units D) (p f i : ℕ) :
    ((p*a) % D)*e396EdgeShift D a f i ≡ p*(f+i) [MOD D] := by
  apply ((Nat.mod_modEq _ D).mul_right _).trans
  rw [mul_assoc]
  exact (e396_sel_scramble_mod ha (f+i)).mul_left p

variable {n X m N c : ℕ} {G : E396Nil (Fin n)} (A : G.JetCorrection)
    (H : ℕ → ℕ) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y : ℝ) (p f a j : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.reSlide : E396Profile :=
  A.slide H g x y ((p*a) % A.period) j ∘ e396EdgeShift A.period a f

variable {A H x p f a j}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.reSlide_apply (hv : A.Valid X m N c)
    (hd : G.rescaleDegree (j.unpair.1+1) ∣ N) (hm : (G.trialPlot j).D ∣ N)
    (ha : a ∈ e396_sel_units A.period)
    {q : ℕ} (he : x.start H + q = p*f) (i : ℕ) (t : E396Unit) :
    A.reSlide H g x y p f a j i t = (G.trialPlot j).obs (t,
      ((p*i+q:ℕ):ZMod (G.trialPlot j).D),
      (G.rescale (j.unpair.1+1)).proj ((G.rescaleCover (j.unpair.1+1)).F.symm
        (A.mixed g (e396_slide y (x.T H) t) (p*((f:ℝ)+i))))) := by
  have hh := e396EdgeShift_mul ha p f i
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hh.of_dvd (hm.trans hv.multiple))
  rw [Nat.cast_mul] at hz
  have he' : p*(f+i) = p*i+q+x.start H := by rw [mul_add,← he]; omega
  have hz' : (((p*a) % A.period:ℕ):ZMod (G.trialPlot j).D) *
      (e396EdgeShift A.period a f i : ZMod (G.trialPlot j).D) - x.start H =
        ((p*i+q:ℕ):ZMod (G.trialPlot j).D) := by
    rw [hz,he',Nat.cast_add,add_sub_cancel_right]
  unfold reSlide
  rw [Function.comp_apply,A.slide_apply,hz']
  have hu := hv.mixed_mod hd g (e396_slide y (x.T H) t) hh
  rw [Nat.cast_mul,Nat.cast_mul (α:=ℝ) p (f+i),Nat.cast_add] at hu
  rw [hu]
end
end

               
section
open Filter Finset Topology
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {a b : α → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {l r : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_drift (ha : Tendsto a (U : Filter α) (𝓝 0))
    (hb : Tendsto b (U : Filter α) (𝓝 1)) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X in (U : Filter α), ∀ t : E396Unit, dist (a X+b X*t) (t:ℝ) < δ ∧
        |a X+b X*t| ≤ 2 := by
  let d := min δ 1
  have hh : 0 < d := lt_min hd zero_lt_one
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos hh),
    Metric.tendsto_nhds.mp hb _ (half_pos hh)] with X hu hv t
  rw [Real.dist_eq,sub_zero] at hu
  rw [Real.dist_eq] at hv
  have ht : |(t:ℝ)| ≤ 1 := by rw [abs_of_nonneg t.property.1]; exact t.property.2
  have he : |a X + b X*t - t| < d := by
    rw [show a X+b X*t-t = a X+(b X-1)*t by ring]
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul]
    exact (add_lt_add hu ((mul_le_of_le_one_right (abs_nonneg _) ht).trans_lt hv)).trans_eq
      (add_halves d)
  rw [Real.dist_eq]
  refine ⟨he.trans_le (min_le_left _ _),?_⟩
  have hg := abs_sub_le (a X + b X*t) (t:ℝ) 0
  simp only [sub_zero] at hg
  linarith only [hg,ht,he.trans_le (min_le_right δ 1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.plot_shift (hl : G.Smooth U N l)
    (ha : Tendsto a (U : Filter α) (𝓝 0)) (hb : Tendsto b (U : Filter α) (𝓝 1))
    (p : G.Plot) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (i : ZMod p.D) (x : G.Space),
      |p.obs (t,i,G.act (l X ((N X:ℝ)*(a X+b X*t))) x) -
        p.obs (t,i,G.act (l X ((N X:ℝ)*t)) x)| ≤ ε := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : CompactSpace G.Space := G.instCompact
  let Q : C(G.Space,C(E396Unit × ZMod p.D,ℝ)) :=
    ContinuousMap.curry (show C(G.Space × (E396Unit × ZMod p.D),ℝ) from
      ⟨fun y => p.obs (y.2.1,y.2.2,y.1), p.obs.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk
          continuous_fst))⟩)
  obtain ⟨F,hF,he⟩ := hl.limit_test Q
  let W : C(ℝ × G.Space,C(E396Unit × ZMod p.D,ℝ)) :=
    ⟨fun z => Q (G.act (F z.1) z.2),
      Q.continuous.comp (G.continuous_act.comp
        ((hF.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  have h3 : 0 < ε/3 := by positivity
  have huc : UniformContinuousOn W.curry (Set.Icc (-2:ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous W.curry.continuous.continuousOn
  obtain ⟨δ,hd,hu⟩ := (Metric.uniformContinuousOn_iff (f:=W.curry)).mp huc _ h3
  filter_upwards [e396_slide_drift ha hb δ hd,he 2 _ h3] with X hw he t i x
  let u := a X + b X*t
  have ht : |(t:ℝ)| ≤ 2 := abs_le.mpr ⟨(by linarith [t.property.1]),by linarith [t.property.2]⟩
  have hΔ := hu u (show u ∈ Set.Icc (-2:ℝ) 2 from abs_le.mp (hw t).2)
    t (show (t:ℝ) ∈ Set.Icc (-2:ℝ) 2 from abs_le.mp ht) (hw t).1
  have ha' := ((Q (G.act (l X ((N X:ℝ)*u)) x) - Q (G.act (F u) x)).norm_coe_le_norm
    (t,i)).trans (he u (hw t).2 x)
  have hb' := ((Q (G.act (l X ((N X:ℝ)*t)) x) - Q (G.act (F t) x)).norm_coe_le_norm
    (t,i)).trans (he t ht x)
  have hc' := (ContinuousMap.dist_apply_le_dist (f:=W.curry u) (g:=W.curry t) x).trans hΔ.le
  have hc := (ContinuousMap.dist_apply_le_dist (f:=W.curry u x) (g:=W.curry t x) (t,i)).trans hc'
  rw [Real.norm_eq_abs] at ha' hb'
  rw [Real.dist_eq] at hc
  change |p.obs (t,i,G.act (l X ((N X:ℝ)*u)) x) - p.obs (t,i,G.act (F u) x)| ≤ ε/3 at ha'
  change |p.obs (t,i,G.act (l X ((N X:ℝ)*t)) x) - p.obs (t,i,G.act (F t) x)| ≤ ε/3 at hb'
  change |p.obs (t,i,G.act (F u) x) - p.obs (t,i,G.act (F t) x)| ≤ ε/3 at hc
  rw [abs_sub_comm] at hb'
  exact (abs_sub_le _ _ _).trans ((add_le_add ha'
    ((abs_sub_le _ _ _).trans (add_le_add hc hb'))).trans_eq (by ring))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Smooth.plot_shift_cover (hl : G.Smooth U N l)
    (ha : Tendsto a (U : Filter α) (𝓝 0)) (hb : Tendsto b (U : Filter α) (𝓝 1))
    {c : ℕ} (p : (G.rescale c).Plot) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (i : ZMod p.D) (x : ι → ℝ),
      |p.obs (t,i,(G.rescale c).proj ((G.rescaleCover c).F.symm
        (G.mul (l X ((N X:ℝ)*(a X+b X*t))) x))) -
        p.obs (t,i,(G.rescale c).proj ((G.rescaleCover c).F.symm
          (G.mul (l X ((N X:ℝ)*t)) x)))| ≤ ε := by
  let S : G.Morphism (G.rescale c) :=
    ⟨(G.rescaleCover c).F.symm,(G.rescaleCover c).symm_mul,(G.unscale_poly c).any⟩
  have hS : S.Filtered := G.unscale_poly c
  filter_upwards [(hl.map hS).plot_shift ha hb p ε hε] with X he t i x
  simp only [E396Nil.Cover.symm_mul,← E396Nil.act_proj]
  exact he t i _
end
end

               
section
open Filter Finset Topology
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ}
    {u w : α → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {g h v l r : α → ℝ → ι → ℝ}
    {k a b : α → ℝ → κ → ℝ} {f : α → ℕ → ℝ} {F : α → E396Profile}

                                                                     
                                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.MixedModel (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g h v : α → ℝ → ι → ℝ) (f : α → ℕ → ℝ) (F : α → E396Profile) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ p : (G.rescale d).Plot,
    E396Close U N f (fun X => p.eval (N X) (G.unscale d g X)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in (U : Filter α), ∀ (i : ℕ) (t : E396Unit),
      |F X i t - p.obs (t,i,(G.rescale d).proj ((G.rescaleCover d).F.symm
        (G.mul (h X t) (v X i))))| ≤ ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedModel.larger (hf : G.MixedModel U N g h v f F)
    (hh : ∀ X, G.Seq (h X)) :
    ∃ c : ℕ, 0 < c ∧ ∀ d : ℕ, 0 < d → c ∣ d → ∃ p : (G.rescale d).Plot,
      E396Close U N f (fun X => p.eval (N X) (G.unscale d g X)) ∧
      E396MixedClose U F (p.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d)) := by
  obtain ⟨c,hc,p,hf,hp⟩ := hf
  refine ⟨c,hc,?_⟩
  intro d hd hcd
  obtain ⟨π,hπ,he⟩ := G.larger_cover hc hd hcd
  refine ⟨p.pull π hπ,?_,?_⟩
  · intro ε hε
    filter_upwards [hf ε hε] with X hx i hi
    change |f X i - p.obs (e396_unitPoint i (N X),i,π ((G.rescale d).proj
      ((G.rescaleCover d).F.symm (g X i))))| ≤ ε
    rw [he]
    exact hx i hi
  intro ε hε
  filter_upwards [hp ε hε] with X hx i t
  change |F X i t - p.obs (t,i,π ((G.rescale d).proj
    ((G.rescale d).mul ((G.rescaleCover d).F.symm (h X t))
      ((G.rescaleCover d).F.symm (v X i)))))| ≤ ε
  rw [← E396Nil.Cover.symm_mul,he]
  exact hx i t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedModel.track (hf : G.MixedModel U N g h v f F)
    {T : H.Morphism G} (hT : T.Filtered) (hl : G.Smooth U N l) (hr : G.Rational U r)
    (hu : Tendsto u (U : Filter α) (𝓝 0)) (hw : Tendsto w (U : Filter α) (𝓝 1))
    (hdiag : ∀ᶠ X in (U : Filter α), ∀ i : ℕ,
      g X i = G.mul (l X i) (G.mul (T.F (k X i)) (r X i)))
    (he : ∀ᶠ X in (U : Filter α), ∀ (t : E396Unit) (i : ℕ),
      G.mul (h X t) (v X i) = G.mul (l X ((N X:ℝ)*(u X+w X*t)))
        (G.mul (T.F (H.mul (a X t) (b X i))) (r X i))) :
    H.MixedModel U N k a b f F := by
  obtain ⟨c,hc,p,hf,hp⟩ := hf
  obtain ⟨d,hd,hq⟩ := p.pull_separate_cover hT hl hr
  obtain ⟨q,hq⟩ := hq d hd dvd_rfl
  refine ⟨d,hd,q,hf.trans ?_,?_⟩
  · intro ε hε
    filter_upwards [hdiag,hq ε hε] with X hg hq i hi
    have hh := hq (e396_unitPoint i (N X)) i (k X i)
    have hN : (N X:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hi).ne'
    rw [e396_unitPoint_val hi,mul_div_cancel₀ _ hN,← hg] at hh
    exact hh
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [he,hp _ h3,hq _ h3,hl.plot_shift_cover hu hw p _ h3]
    with X he hp hq hs i t
  have hp' := hp i t
  rw [he] at hp'
  have hs' := hs t i (G.mul (T.F (H.mul (a X t) (b X i))) (r X i))
  have hq' := hq t i (H.mul (a X t) (b X i))
  exact (abs_sub_le _ _ _).trans ((add_le_add hp'
    ((abs_sub_le _ _ _).trans (add_le_add hs' hq'))).trans_eq (by ring))
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N D : α → ℕ}
    {a b : α → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : E396Nil ι} {g h v : α → ℝ → ι → ℝ}
    {f k : α → ℕ → ℝ} {F J : α → E396Profile} {R : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Plot.joint_square (p : G.Plot)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (hN : Tendsto N (U : Filter α) atTop) (hs : G.Strong U N g)
    (hdiag : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X t))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ᶠ X in (U : Filter α), G.Period (v X) (D X))
    (hK : ∀ᶠ X in (U : Filter α), p.D ∣ D X)
    (hc : E396Close U N f (fun X => p.eval (N X) (g X)))
    (hF : E396MixedClose U F (p.mixed h v hh)) :
    Tendsto (fun X => 𝔼 i ∈ range (D X), e396_unitAvg (F X i*F X i)) (U : Filter α)
      (𝓝 (E396Inner U N f f)) := by
  let : NeZero p.D := ⟨p.pos.ne'⟩
  let : CompactSpace G.Space := G.instCompact
  have hB := p.bound U N g
  have he := hs.noFlat.product_law hN hg p.D (p.obs*p.obs)
  rw [E396Inner.congr hc hc hB hB]
  rw [show E396Inner U N (fun X => p.eval (N X) (g X))
      (fun X => p.eval (N X) (g X)) = _ from he.limUnder_eq]
  have hu (X i t) : |p.mixed h v hh X i t| ≤ ‖p.obs‖ := by
    rw [← Real.norm_eq_abs]
    exact p.obs.norm_coe_le_norm _
  apply (hF.sq (norm_nonneg _) hu).limit hD
  exact hs.mixed_law (a:=a) (c:=fun _ => 0) (d:=fun _ => 1) hN hh hv
    (by simpa only [Int.cast_one,one_mul,zero_add] using hdiag) hb hD hper p.D hK (p.obs*p.obs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.MixedModel.distance
    (hF : G.MixedModel U N g h v f F) (hJ : G.MixedModel U N g h v k J)
    (hg : ∀ X, G.Seq (g X)) (hh : ∀ X, G.Seq (h X)) (hv : ∀ X, G.Seq (v X))
    (hN : Tendsto N (U : Filter α) atTop) (hs : G.Strong U N g)
    (hdiag : ∀ᶠ X in (U : Filter α), ∀ t : ℝ,
      g X t = G.mul (h X (a X+b X*t/N X)) (v X t))
    (hb : ∀ᶠ X in (U : Filter α), |b X| ≤ R)
    (hD : ∀ᶠ X in (U : Filter α), 0 < D X)
    (hper : ∀ d : ℕ, 0 < d → ∀ᶠ X in (U : Filter α),
      (G.rescale d).Period (G.unscale d v X) (D X))
    (hK : ∀ k : ℕ, 0 < k → ∀ᶠ X in (U : Filter α), k ∣ D X) :
    Tendsto (fun X => e396_profileDist (D X) (F X) (J X)) (U : Filter α)
      (𝓝 (E396Distance U N f k)) := by
  obtain ⟨c,hc,hp⟩ := hF.larger hh
  obtain ⟨e,he,hq⟩ := hJ.larger hh
  let d := c*e
  have hd : 0 < d := Nat.mul_pos hc he
  obtain ⟨p,hf,hp⟩ := hp d hd (dvd_mul_right _ _)
  obtain ⟨q,hk,hq⟩ := hq d hd (dvd_mul_left _ _)
  let M := p.D*q.D
  have hm : 0 < M := Nat.mul_pos p.pos q.pos
  let r : (G.rescale d).Plot :=
    ⟨M,hm,p.change hm (dvd_mul_right _ _)-q.change hm (dvd_mul_left _ _)⟩
  have heq : p.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d) -
      q.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d) =
      r.mixed (G.unscale d h) (G.unscale d v) (E396Nil.unscale_seq hh d) := by
    funext X i
    ext t
    simp only [Pi.sub_apply,ContinuousMap.sub_apply,Plot.mixed_apply,r,Plot.change_nat]
  have he' : (fun X => r.eval (N X) (G.unscale d g X)) =
      (fun X => p.eval (N X) (G.unscale d g X)) - (fun X => q.eval (N X) (G.unscale d g X)) := by
    funext X i
    simp only [Pi.sub_apply,ContinuousMap.sub_apply,Plot.eval,r,Plot.change_nat]
  have hc : E396Close U N (f-k) (fun X => r.eval (N X) (G.unscale d g X)) := by
    rw [he']
    simpa [sub_eq_add_neg] using hf.add (hk.smul (-1))
  have hm' := hp.sub hq
  rw [heq] at hm'
  have hu : ∀ᶠ X in (U : Filter α), ∀ t : ℝ, G.unscale d g X t =
      (G.rescale d).mul (G.unscale d h X (a X+b X*t/N X)) (G.unscale d v X t) := by
    filter_upwards [hdiag] with X he t
    rw [unscale,he]
    exact (G.rescaleCover d).symm_mul _ _
  exact r.joint_square (E396Nil.unscale_seq hg d) (E396Nil.unscale_seq hh d)
    (E396Nil.unscale_seq hv d) hN (hs.rescale d) hu hb hD (hper d hd) (hK _ hm) hc hm'
end
end

               
section
open Filter Finset Topology
noncomputable section

variable {n m : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {U : Ultrafilter E396Site} {V : Ultrafilter E396Jump}
    {g : E396Site → E396JetIdx G.w → ℝ} {A : E396Site → G.JetCorrection}
    {p a : E396Jump → ℕ} {π : E396Jump → E396Site}
    {y : E396Jump → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.rjSite (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (g : E396Site → E396JetIdx G.w → ℝ) (x : E396Site) (t : ℝ) :=
  e396_jet_curve G.w (g x) (((x.start H:ℤ):ℝ)+t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.rjSite_seq (G : E396Nil (Fin n)) (H : ℕ → ℕ)
    (g : E396Site → E396JetIdx G.w → ℝ) (x : E396Site) :
    G.Seq (G.rjSite H g x) := by
  unfold rjSite
  simpa only [one_mul,add_comm] using (G.rjSeq (g x)).reparam 1 (((x.start H:ℤ):ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.edgeV (A : G.JetCorrection) (p f : ℕ) (r : ℝ) :=
  A.v (p*((f:ℝ)+r))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.edgeV_seq (A : G.JetCorrection) (p f : ℕ) :
    G.Seq (A.edgeV p f) := by
  unfold edgeV
  simp_rw [mul_add,add_comm ((p:ℝ)*f)]
  exact A.vSeq.reparam _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.Valid.edgeV_period
    {X m N d c : ℕ} {A : G.JetCorrection} (hv : A.Valid X m N c)
    (hd : G.rescaleDegree d ∣ N) (p f : ℕ) :
    (G.rescale d).Period (fun r => (G.rescaleCover d).F.symm (A.edgeV p f r)) A.period := by
  have hh := (hv.proj d hd).affine (p:ℤ) ((p:ℤ)*f)
  simpa only [Int.cast_mul,Int.cast_natCast,edgeV,mul_add,add_comm ((p:ℝ)*f)] using hh

variable (s : E396Sample U (E396Site.len H) V (E396Jump.len H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.rjSite_path (g : E396Site → E396JetIdx G.w → ℝ)
    (hπ : s.π = π) (hp : s.p = p)
    (hf : ∀ᶠ e in (V : Filter E396Jump), (π e).start H+s.q e = p e*e.first H) :
    ∀ᶠ e in (V : Filter E396Jump), ∀ t : ℝ,
      s.path (G.rjSite H g) e t =
        e396_jet_curve G.w (g (π e)) (p e*((e.first H:ℝ)+t)) := by
  filter_upwards [hf] with e he t
  have ha : ((π e).start H:ℝ)+s.q e = (p e:ℝ)*e.first H := by exact_mod_cast he
  rw [path,hπ,hp,E396Nil.rjSite,Int.cast_natCast,mul_add,← ha]
  congr 1
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.slide_model (hπ : s.π = π) (hp : s.p = p)
    (hf : ∀ᶠ e in (V : Filter E396Jump), (π e).start H+s.q e = p e*e.first H)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ e in (V : Filter E396Jump), a e ∈ e396_sel_units (A (π e)).period)
    (g : E396Site → E396JetIdx G.w → ℝ) (y : E396Jump → ℝ) (j : ℕ) :
    G.MixedModel V (E396Jump.len H)
      (s.path (G.rjSite H g))
      (fun e => (A (π e)).slideH H (g (π e)) (π e) (y e))
      (fun e => (A (π e)).edgeV (p e) (e.first H))
      (s.read (G.trial (E396Site.len H) (G.rjSite H g) j))
      (fun e => (A (π e)).reSlide H (g (π e)) (π e) (y e) (p e) (e.first H) (a e) j) := by
  let d := j.unpair.1+1
  let P := G.trialPlot j
  obtain ⟨σ,hσ⟩ := s.perm _ P.pos
  refine ⟨d,Nat.succ_pos _,P.permute σ,?_,?_⟩
  · exact s.plot P (G.unscale d (G.rjSite H g)) hσ
  have hN := s.base.eventually (hv (G.rescaleDegree d * P.D) 1
    (Nat.mul_pos (G.rescaleDegree_pos _) P.pos))
  rw [hπ] at hN
  rw [hp] at hσ
  intro ε hε
  filter_upwards [hN,hf,ha,hσ] with e hN he ha hσ i t
  rw [hN.reSlide_apply _ _ (j:=j) (dvd_mul_right _ _) (dvd_mul_left _ _) ha he i t]
  have hi := hσ i
  change ((p e*i+s.q e:ℕ):ZMod (G.trialPlot j).D) = σ i at hi
  rw [hi]
  apply le_trans _ hε.le
  apply le_of_eq
  exact abs_eq_zero.mpr (sub_eq_zero.mpr rfl)
end
end

                  
section
open Filter Finset Topology
noncomputable section

variable {n m : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ}
    {U : Ultrafilter E396Site} {V : Ultrafilter E396Jump}
    {g : E396Site → E396JetIdx G.w → ℝ} {A : E396Site → G.JetCorrection}
    {p a : E396Jump → ℕ} {π : E396Jump → E396Site}
    {y u w : E396Jump → ℝ}
    (s : E396Sample U (E396Site.len H) V (E396Jump.len H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.slide_average (hπ : s.π = π) (hp : s.p = p)
    (hf : ∀ᶠ e in (V : Filter E396Jump), (π e).start H+s.q e = p e*e.first H)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (A x).Valid x.X m N k)
    (ha : ∀ᶠ e in (V : Filter E396Jump), a e ∈ e396_sel_units (A (π e)).period)
    (hg : G.Strong U (E396Site.len H) (G.rjSite H g))
    (hw : Tendsto w (V : Filter E396Jump) (𝓝 1))
    (ht : ∀ᶠ e in (V : Filter E396Jump), 0 < w e ∧ ∀ t : ℝ,
      e396_slide (y e) ((π e).T H) t =
        p e*((e.first H:ℝ)+e.len H*(u e+w e*t)))
    {f : E396Jump → ℕ → ℝ} {F : E396Jump → E396Profile}
    (hF : G.MixedModel V (E396Jump.len H)
      (s.path (G.rjSite H g))
      (fun e => (A (π e)).slideH H (g (π e)) (π e) (y e))
      (fun e => (A (π e)).edgeV (p e) (e.first H)) f F)
    (j : ℕ) :
    Tendsto (fun e => e396_profileDist (A (π e)).period (F e)
        ((A (π e)).reSlide H (g (π e)) (π e) (y e) (p e) (e.first H) (a e) j))
      (V : Filter E396Jump)
      (𝓝 (E396Distance V (E396Jump.len H) f
        (s.read (G.trial (E396Site.len H) (G.rjSite H g) j)))) := by
  let L := E396Jump.len H
  let B := fun e => -(u e)/w e
  let C := fun e => (w e)⁻¹
  have hc : ∀ᶠ e in (V : Filter E396Jump), |C e| ≤ 2 := by
    have hu := (hw.inv₀ one_ne_zero).abs
    rw [inv_one,abs_one] at hu
    exact (hu.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).mono (fun _ hx => hx.le)
  have he : ∀ᶠ e in (V : Filter E396Jump), ∀ t : ℝ,
      s.path (G.rjSite H g) e t =
        G.mul ((A (π e)).slideH H (g (π e)) (π e) (y e) (B e+C e*t/L e))
          ((A (π e)).edgeV (p e) (e.first H) t) := by
    filter_upwards [s.rjSite_path g hπ hp hf,ht,s.sampled.eventually_gt_atTop 0]
      with e hs ht hn t
    have hlen : (L e:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hw' := ht.1.ne'
    have he : e396_slide (y e) ((π e).T H) (B e+C e*t/L e) =
        p e*((e.first H:ℝ)+t) := by
      rw [ht.2]
      have h' : (L e:ℝ)*(u e+w e*(B e+C e*t/L e)) = t := by
        unfold B C
        field_simp
        ring
      rw [show e.len H = L e from rfl,h']
    rw [hs,E396Nil.JetCorrection.slideH,he]
    exact ((A (π e)).diagonal _ _).symm
  have hvalid (N : ℕ) (hN : 0 < N) : ∀ᶠ e in (V : Filter E396Jump),
      (A (π e)).Valid (π e).X m N 1 := by
    simpa only [hπ] using s.base.eventually (hv N 1 hN)
  have hJ := s.slide_model hπ hp hf hv ha g y j
  refine hF.distance hJ (s.seq (G.rjSite_seq _ _))
    (fun _ => E396Nil.JetCorrection.slideH_seq _ _ _ _ _)
    (fun _ => E396Nil.JetCorrection.edgeV_seq _ _ _)
    s.sampled (s.strong hg (G.rjSite_seq _ _)) he hc ?_ ?_ ?_
  · exact (hvalid 1 Nat.zero_lt_one).mono fun _ hv => hv.pos
  · intro d _
    filter_upwards [hvalid _ (G.rescaleDegree_pos d)] with e hv
    exact hv.edgeV_period dvd_rfl _ _
  intro k hk
  exact (hvalid k hk).mono fun _ hv => hv.multiple
end
end

               
section
open Finset Filter Function MeasureTheory Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.offset_zero {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β}
    {N : α → ℕ} {M : β → ℕ} (s : E396Sample U N V M) :
    Tendsto (fun Y => (s.q Y:ℝ) / N (s.π Y)) (V : Filter β) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [s.inside,(s.original.comp s.base).eventually_gt_atTop 0,
    s.full.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hε))] with Y hi hn ht
  change 0 < N (s.π Y) at hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have he : (s.q Y:ℝ) / N (s.π Y) + (s.p Y:ℝ)*M Y / N (s.π Y) ≤ 1 := by
    rw [← add_div,div_le_one (by positivity)]
    exact_mod_cast hi
  change 1-ε < (s.p Y:ℝ)*M Y / N (s.π Y) at ht
  linarith only [he,ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_sample_eq {p m n w j q : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hn : 0 < n) (he : p*w = j + q) (a b t : ℝ) :
    j+n*(a+b*t) = p*(w+m*((a-q/n)/(p*m/n)+b/(p*m/n)*t)) := by
  rw [mul_add p,he]
  field_simp
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_slide_shift_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (T y t z : ℝ) (he : e396_slide y T t = p*z) :
    e396_slide (y+(Real.log q-Real.log p)) T t = q*z := by
  unfold e396_slide at he ⊢
  rw [Real.exp_add,Real.exp_sub,Real.exp_log hq,Real.exp_log hp,mul_right_comm,he]
  field_simp

variable {w : E396Window} {H : ℕ → ℕ} {U : Ultrafilter E396Site}
    {V : Ultrafilter E396Jump} {y : E396Jump → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.slide_jump
    (s : E396Sample U (E396Site.len H) V (E396Jump.len H))
    (hH : w.superScale H) (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p)
    (hq : s.q = E396Jump.left H)
    (hX : Tendsto (fun e => e.x.X) (V : Filter E396Jump) w.base)
    (hi : ∀ᶠ e in (V : Filter E396Jump), e.x.i < e.x.width H)
    (hy : ∀ᶠ e in (V : Filter E396Jump), y e ∈ e.x.cell H)
    (hq' : ∀ᶠ e in (V : Filter E396Jump), 0 < e.q) :
    ∃ a b : E396Jump → ℝ, Tendsto a (V : Filter E396Jump) (𝓝 0) ∧
      Tendsto b (V : Filter E396Jump) (𝓝 1) ∧
      ∀ᶠ e in (V : Filter E396Jump), 0 < b e ∧ ∀ t : ℝ,
        e396_slide (y e) (e.x.T H) t =
          e.p*((e.first H:ℝ) + e.len H*(a e+b e*t)) ∧
        e396_slide (y e+(Real.log e.q-Real.log e.p)) ((e.y H).T H) t =
          e.q*((e.first H:ℝ) + e.len H*(a e+b e*t)) := by
  obtain ⟨a,b,ha,hb,hc⟩ := hH.slide_site (x:=E396Jump.x) hX hi hy
  let L : Filter E396Jump := V
  let r := fun e : E396Jump => (e.left H:ℝ) / e.x.len H
  let d := fun e : E396Jump => (e.p:ℝ)*e.len H / e.x.len H
  have hr : Tendsto r L (𝓝 0) := by simpa only [hπ,hq,r,L] using s.offset_zero
  have hd : Tendsto d L (𝓝 1) := by simpa only [hπ,hp,d,L] using s.full
  have ht : Tendsto (fun e => (a e-r e)/d e) L (𝓝 0) := by
    simpa only [sub_zero,zero_div] using! (ha.sub hr).div hd one_ne_zero
  have ht' : Tendsto (fun e => b e/d e) L (𝓝 1) := by
    simpa only [div_one] using! hb.div hd one_ne_zero
  refine ⟨_,_,ht,ht',?_⟩
  have hp' : ∀ᶠ e in (V : Filter E396Jump), 0 < e.p :=
    s.prime.mono fun e he => by rw [hp] at he; exact he.pos
  have hn := hH.decode_eventually (x:=E396Jump.x) hX hi
  filter_upwards [hc,hp',hq',hn,s.sampled.eventually_gt_atTop 0,
    ht'.eventually (lt_mem_nhds zero_lt_one)] with e h hp₀ hq₀ hx hm hw
  have hp₁ : (0:ℝ) < e.p := by exact_mod_cast hp₀
  have hq₁ : (0:ℝ) < e.q := by exact_mod_cast hq₀
  have hm' : (0:ℝ) < e.len H := by exact_mod_cast hm
  have he : (e.p:ℝ)*e.first H = (e.x.start H:ℝ) + e.left H :=
    by exact_mod_cast e.first_left H hp₀
  refine ⟨hw,fun t => ?_⟩
  have hf := (h.2 t).trans (e396_slide_sample_eq hp₁ hm' hx.slide_len_pos he (a e) (b e) t)
  exact ⟨hf,e396_slide_shift_log hp₁ hq₁ _ _ _ _ hf⟩
end
end
