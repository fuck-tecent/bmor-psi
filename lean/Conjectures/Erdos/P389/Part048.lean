import Conjectures.Erdos.P389.Part047


                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.intervalCost (a b c : ℝ) := (Set.Ioc a b).indicator (fun _ => c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.intervalCost_eq {a b t : ℝ} (ht : t ∈ Set.Ioc a b) (c : ℝ) :
    intervalCost a b c t = c := Set.indicator_of_mem ht _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.intervalCost_nonneg {c : ℝ} (hc : 0 ≤ c) (a b t : ℝ) : 0 ≤ intervalCost a b c t :=
  Set.indicator_nonneg (fun _ _ => hc) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.intervalCost_integrable (a b c : ℝ) : Integrable (intervalCost a b c) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.intervalCost_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ t, intervalCost a b c t) = (b-a)*c := by
  rw [intervalCost,integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc_of_le hab,smul_eq_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.energy_cover [Fintype U] [Fact (0 < L X)]
    {F : U → AddCircle (L X) → ℂ} (hF : e396_mellin_L2 F)
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) {s : Finset I}
    {A B C : I → ℝ} (hAB : ∀ i ∈ s, A i ≤ B i) (hC : ∀ i ∈ s, 0 ≤ C i)
    (h : ∀ t ∈ domain X, e396_mellin_density F (t : AddCircle (L X)) ≤
      intervalCost a b c t + ∑ i ∈ s, intervalCost (A i) (B i) (C i) t) :
    L X * e396_mellin_energy F ≤ (b-a)*c + ∑ i ∈ s, (B i - A i) * C i := by
  let G := fun t => intervalCost a b c t + ∑ i ∈ s, intervalCost (A i) (B i) (C i) t
  have hi (i : I) (_ : i ∈ s) := intervalCost_integrable (A i) (B i) (C i)
  have hg : Integrable G volume := (intervalCost_integrable _ _ _).add (integrable_finsetSum s hi)
  have hn : ∀ t, 0 ≤ G t := fun t => add_nonneg (intervalCost_nonneg hc _ _ _)
    (sum_nonneg fun i h => intervalCost_nonneg (hC i h) _ _ _)
  rw [← e396_mellin_energy_integral hF (Real.log X)]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun t => sum_nonneg (fun _ _ => sq_nonneg _)))
    hg.integrableOn ((ae_restrict_mem measurableSet_Ioc).mono h)).trans
      ((setIntegral_le_integral hg (ae_of_all _ hn)).trans ?_)
  unfold G
  rw [integral_add (intervalCost_integrable _ _ _) (integrable_finsetSum s hi),integral_finsetSum _ hi,
    intervalCost_integral hab]
  exact add_le_add le_rfl (sum_le_sum fun i hi => (intervalCost_integral (hAB i hi) _).le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.norm_diff {z w : ℂ} :
    ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2
  linarith only [h, sq_nonneg (‖z‖ - ‖w‖)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.density_diff [Fintype I] {F G : I → AddCircle (L X) → ℂ}
    {t : AddCircle (L X)} (hF : e396_mellin_density F t ≤ 1) (hG : e396_mellin_density G t ≤ 1) :
    e396_mellin_density (F-G) t ≤ 4 := by
  unfold e396_mellin_density at *
  simp only [Pi.sub_apply]
  refine (sum_le_sum (s:=univ) (fun i _ => norm_diff (z:=F i t) (w:=G i t))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith
end
end

                     
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z : α → ℕ → ℝ} {z' : β → ℕ → ℝ}
    {k : β → ℝ → κ → ℝ} {l : β → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.orth_nonimage [DecidableEq κ]
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop)
    (hk : H.Strong V M k) (sk : ∀ Y, H.Seq (k Y)) (hne : ¬ G.Image H V M h k)
    (hl : H.Sees V M k l) (hz₀ : E396Bound U N z) : E396Inner V M z' l = 0 := by
  apply E396Inner.zero_of_approx hz hl.bound
  intro ε hε
  obtain ⟨m,p,σ,hp,hp'⟩ := ht (ε/4) (by positivity)
  have hn : ¬ (G.rescale m).Image H V M (G.unscale m h) k :=
    fun hi => hne ((G.match_rescale _).image.trans hi)
  have sg' : ∀ X, (G.rescale m).Seq (G.unscale m g X) := fun X => (sg X).rescale m
  have sh' : ∀ Y, (G.rescale m).Seq (G.unscale m h Y) := fun Y => (sh Y).rescale m
  obtain ⟨j,γ,ha,hi⟩ := (hh.rescale m).invariant_of_not_image_sees hk sh' sk hM hn
  obtain ⟨r,hr,hγ⟩ := ha.period
  let b := ha.avgPlot r p
  let P := fun X => p.eval (N X) (G.unscale m g X)
  let B := fun X => b.eval (N X) (G.unscale m g X)
  let P' := fun Y => (p.permute σ).eval (M Y) (G.unscale m h Y)
  let B' := fun Y => (b.permute σ).eval (M Y) (G.unscale m h Y)
  have hP : E396Bound U N P := p.bound _ _ _
  have hB : E396Bound U N B := b.bound _ _ _
  have hP' : E396Bound V M P' := (p.permute σ).bound _ _ _
  have hB' : E396Bound V M B' := (b.permute σ).bound _ _ _
  have ho : E396Inner U N z B = 0 :=
    hmin.avgPlot_zero (by rwa [G.rescale_weight]) (hg.rescale m) sg' ha hr hγ p
  have he : E396Inner U N P B = E396Inner U N B B :=
    ha.inner_avgPlot_self hr hγ (hg.rescale m).noFlat hN sg' p
  have hb : E396Inner V M B' B' < ε/4 :=
    (b.transfer_energy σ (hg.rescale m).noFlat (hh.rescale m).noFlat sg' sh' hN hM).trans_lt
      ((E396Inner.projection_bound hz₀ hP hB ho he).trans_lt hp)
  have hc : E396Inner V M P' l = E396Inner V M B' l :=
    ha.inner_avgPlot r (p.permute σ) hl.bound (hi _ l hl)
  refine ⟨P'-B',hP'.sub hB',?_,?_⟩
  · rw [E396Inner.sub_left hP' hB' hl.bound,hc,sub_self]
  · have hh' : E396Distance V M z' P' < ε/4 := hp'
    exact (E396Distance.erase_bound hz hP' hB').trans_lt (by linarith)
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {I U : Type} [Fintype I] [Fintype U] {J : ℕ}

                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.diag (D : I × U → ℕ) (W : I × U → ℝ → ℕ → ℂ)
    (V : E396Site → Fin J → I → U → ℂ) (x : E396Site) (b : Fin J) (y : ℝ) (n : ℕ) : ℂ :=
  ∑ i : I × U, W i (y - Real.log n) (n % D i) * ((‖V x b i.1 i.2‖^2:ℝ):ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.diag_bound {D : I × U → ℕ} {W : I × U → ℝ → ℕ → ℂ}
    {V : E396Site → Fin J → I → U → ℂ} {x : E396Site} {b : Fin J}
    (hD : ∀ i, 0 < D i) (hW : ∀ i h, ∀ r < D i, ‖W i h r‖ ≤ 1)
    (hV : ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) (y : ℝ) (n : ℕ) :
    ‖diag D W V x b y n‖ ≤ 1 := by
  have hh : ∑ i : I × U, ‖V x b i.1 i.2‖^2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact hV
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => ?_)).trans hh)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (sq_nonneg _) (hW _ _ _ (Nat.mod_lt n (hD _)))
end
end

              
section
open Filter Finset Topology
noncomputable section

variable {H : ℕ → ℕ} {e : E396Jump} {n k l : ℕ} {G : E396Nil (Fin n)}
    {U : Ultrafilter E396Jump} {A B : E396Jump → G.JetCorrection}
    {x y : E396Jump → E396JetIdx G.w → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.unitCoord_edge (hr : e.Room H)
    (hi : e.left H+e.p*e.len H ≤ e.x.len H) (hl : e.x.len H ≤ H e.x.X ^ 2)
    {R t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R*e.len H) :
    |e.unitCoord H (e.p*(e.first H+t))| ≤ 1+R := by
  let L : ℝ := (H e.x.X:ℝ)^2
  have hn : (e.x.len H:ℝ) ≤ L := by unfold L; exact_mod_cast hl
  have hm : (e.p:ℝ)*e.len H ≤ L := by
    refine le_trans ?_ hn
    exact_mod_cast (show e.p*e.len H ≤ e.x.len H by omega)
  have hc : |(e.p:ℝ)*e.first H - ((⌊e.x.node H⌋:ℝ)-e.x.len H)| ≤ e.x.len H := by
    exact_mod_cast hr.first
  have hp : |(e.p:ℝ)*t| ≤ R*L := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (e.p:ℝ)*(R*e.len H) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = R*((e.p:ℝ)*e.len H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hR
  change |((e.p:ℝ)*(e.first H+t) - ((⌊e.x.node H⌋:ℝ)-L))/L| ≤ 1+R
  rcases (show 0 ≤ L by unfold L; positivity).eq_or_lt with hz|hh
  · rw [← hz,div_zero,abs_zero]
    positivity
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,
    show (e.p:ℝ)*(e.first H+t) - ((⌊e.x.node H⌋:ℝ)-L) =
      ((e.p:ℝ)*e.first H - ((⌊e.x.node H⌋:ℝ)-e.x.len H)) + e.p*t + (L-e.x.len H) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  exact (add_le_add_left ((abs_add_le _ _).trans (add_le_add hc hp)) _).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_edge_smooth {C : ℕ} (hw : ∀ i, G.w i ≤ k)
    (hroom : ∀ᶠ e in (U : Filter E396Jump), e.Room H)
    (hin : ∀ᶠ e in (U : Filter E396Jump), e.left H+e.p*e.len H ≤ e.x.len H)
    (hlen : ∀ᶠ e in (U : Filter E396Jump), e.x.len H ≤ H e.x.X ^ 2)
    (hb : ∀ᶠ e in (U : Filter E396Jump), ∀ j, |x e j| ≤ C) :
    G.Smooth U (E396Jump.len H) (fun e t =>
      e396_jet_curve G.w (x e) (e.unitCoord H (e.p*(e.first H+t)))) := by
  refine ⟨?_,?_⟩
  · intro e
    let L := (H e.x.X:ℝ)^2
    let c := ((e.p:ℝ)*e.first H - ((⌊e.x.node H⌋:ℝ)-L))/L
    have hu (t : ℝ) : e.unitCoord H (e.p*(e.first H+t)) = (e.p:ℝ)/L*t+c := by
      unfold E396Jump.unitCoord c L
      ring
    simp_rw [hu]
    exact (G.rjSeq _).reparam _ _
  intro i R hR
  let M := (((k+1)*C:ℕ):ℝ) * (1+(1+R))
  refine ⟨M^(G.w i),by unfold M; positivity,?_⟩
  filter_upwards [hroom,hin,hlen,hb] with e hr hi hl he t ht
  have hu := E396Jump.unitCoord_edge hr hi hl hR ht
  exact (G.jet_eval_size hw _ he _ i).trans
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_right hu _) (by positivity)) _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jet_edge_rat (hc : ∀ᶠ e in (U : Filter E396Jump), ∀ a : ℤ, ∀ j,
    e396_clear (G.jetDen l) (e396_jet_curve G.w (x e) a j)) :
    G.Rational U (fun e t => e396_jet_curve G.w (x e) (e.first H+t)) := by
  refine ⟨?_,fun i => ⟨G.jetDen l,G.jetDen_pos _,?_⟩⟩
  · intro e
    simpa only [one_mul,add_comm] using (G.rjSeq (x e)).reparam 1 (e.first H)
  filter_upwards [hc] with e he a
  simpa only [Int.cast_add,Int.cast_natCast] using he ((e.first H:ℤ)+a) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.edge_track (hw : ∀ i, G.w i ≤ k)
    (hroom : ∀ᶠ e in (U : Filter E396Jump), e.Room H)
    (hin : ∀ᶠ e in (U : Filter E396Jump), e.left H+e.p*e.len H ≤ e.x.len H)
    (hlen : ∀ᶠ e in (U : Filter E396Jump), e.x.len H ≤ H e.x.X ^ 2)
    (halong : ∀ᶠ e in (U : Filter E396Jump), (A e).Along (B e) k l H e (x e) (y e)) :
    ∃ (T : G.Morphism G) (ε γ : E396Jump → ℝ → Fin n → ℝ),
      T.Filtered ∧ G.Smooth U (E396Jump.len H) ε ∧ G.Rational U γ ∧
      ∀ᶠ e in (U : Filter E396Jump), ∀ t r : ℝ,
        (A e).mixed (x e) (e.p*(e.first H+t)) (e.p*(e.first H+r)) =
          G.mul (ε e t) (G.mul (T.F
            ((B e).mixed (y e) (e.q*(e.first H+t)) (e.q*(e.first H+r)))) (γ e r)) := by
  classical
  have he (e) (ha : (A e).Along (B e) k l H e (x e) (y e)) := ha.2.2
  choose! j b z hb hz he' using he
  have ht : ∃ i, ∀ᶠ e in (U : Filter E396Jump), j e = i := by
    by_contra! h
    obtain ⟨e,he⟩ := (eventually_all.mpr h).exists
    exact he _ rfl
  obtain ⟨i,hi⟩ := ht
  have hs := G.jet_edge_smooth hw hroom hin hlen (halong.mono hb)
  have hc := G.jet_edge_rat (H:=H) (halong.mono hz)
  refine ⟨(G.jetAlphabet l).m i,_,_,(G.jetAlphabet l).filtered i,hs,hc,?_⟩
  filter_upwards [halong,hi] with e ha hj t r
  have hh := he' e ha (e.first H+t) (e.first H+r)
  rw [hj] at hh
  exact hh
end
end

                   
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {z : E396Site → ℕ → ℝ} {X A h : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_left_block_mass (hH : 64 ≤ h) (hA : h^3 ≤ A) (n : ℕ) :
    ((e396_left_cover A h n).card:ℝ) * (e396_grid_pitch A h / ((h:ℝ)^2 / (2 * A))) ≤
      if (e396_left_cover A h n).Nonempty then 5 else 0 := by
  split
  · have hp : 0 < h := by omega
    have ha := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans hA
    have hc : ((e396_left_cover A h n).card:ℝ) ≤ 2*h+1 := by exact_mod_cast e396_left_count hH ha n
    refine (mul_le_mul_of_nonneg_left (e396_left_pitch_bound hH hA) (Nat.cast_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hc,show (64:ℝ) ≤ h by exact_mod_cast hH]
  next he =>
    rw [not_nonempty_iff_eq_empty.mp he]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.synth_mass (hH : 64 ≤ H X) (hX : H X^3 ≤ X) (n : ℕ) :
    E396Site.synth H (fun _ _ => 1) X n ≤ 10 := by
  let t := Nat.sqrt (Nat.log 2 X)
  let a := fun b => X*2^b
  let h := H X
  let c := fun b => e396_left_cover (a b) h n
  let r := fun b => e396_grid_pitch (a b) h / ((h:ℝ)^2 / (2 * a b))
  have he : E396Site.synth H (fun _ _ => 1) X n = ∑ b ∈ range t, ((c b).card:ℝ) * r b := by
    rw [synth,box,sum_map,Finset.sum_sigma]
    apply sum_congr rfl
    intro b _
    change (∑ i ∈ e396_grid_nodes (a b) h,
      if n ∈ e396_left_span (a b) h i then r b * 1 else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he]
  refine (sum_le_sum (s:=range t) (fun b _ => e396_left_block_mass hH
    (hX.trans (Nat.le_mul_of_pos_right X (by positivity : 0 < (2:ℕ)^b))) n)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have ha := (Nat.pow_le_pow_right (by omega : 0 < H X) (by decide : 2 ≤ 3)).trans hX
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (e396_left_blocks hH ha n t)
  rw [Nat.cast_ofNat] at hc
  change (((range t).filter fun b => (e396_left_cover (X*2^b) (H X) n).Nonempty).card:ℝ) * 5 ≤ 10
  linarith only [hc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.abs_synth (H : ℕ → ℕ) (hz : E396UnitBound z) (X n : ℕ) :
    |E396Site.synth H z X n| ≤ E396Site.synth H (fun _ _ => 1) X n := by
  unfold synth
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  split
  · rw [abs_mul,abs_of_nonneg (x.coeff_nonneg H),mul_one]
    exact mul_le_of_le_one_right (x.coeff_nonneg H) (hz _ _)
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synth_mass (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ n : ℕ, E396Site.synth H (fun _ _ => 1) X n ≤ 10 := by
  filter_upwards [hH.tendsto.eventually_ge_atTop 64,hH.2] with X ht hx
  exact E396Site.synth_mass ht ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans hx)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_eq (hH : w.superScale H) (hz : E396UnitBound z) :
    ∀ᶠ X in w.base, ∀ n : ℕ, (w.synthesize H z).val X n = E396Site.synth H z X n := by
  filter_upwards [hH.synth_mass] with X hx n
  obtain ⟨hl,hu⟩ := abs_le.mp ((E396Site.abs_synth H hz X n).trans (hx n))
  change Max.max (-10) (Min.min 10 (E396Site.synth H z X (n:ℤ).toNat)) = _
  rw [Int.toNat_natCast,min_eq_right hu,max_eq_right hl]
end
end

                
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_real_sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_real_sign_abs (x : ℝ) : |e396_real_sign x| = 1 := by
  unfold e396_real_sign
  split <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_real_sign_mul (x : ℝ) : e396_real_sign x * x = |x| := by
  unfold e396_real_sign
  split
  · rw [abs_of_neg (by assumption),neg_one_mul]
  rw [abs_of_nonneg (by linarith),one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_choose_block_atom {ι : Type} (x₀ : ι) (I : Finset ι) (S : Finset ℕ)
    (f : ℕ → ℝ) (V : ι → ℕ → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hA : ∑ i ∈ I, a i ≤ 10) :
    ∃ (i : ι) (r : ℝ), |r| ≤ 1 ∧ |∑ n ∈ S, f n * ∑ i ∈ I, a i * V i n| ≤
      10 * ∑ n ∈ S, f n * (r * V i n) := by
  let c (i : ι) := ∑ n ∈ S, f n * V i n
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (insert x₀ I) (fun i => |c i|)
    (insert_nonempty _ _)
  let r := e396_real_sign (c i)
  have he : (∑ n ∈ S, f n * (r * V i n)) = |c i| := by
    rw [← e396_real_sign_mul]
    unfold c r
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hh : (∑ n ∈ S, f n * ∑ i ∈ I, a i * V i n) = ∑ i ∈ I, a i * c i := by
    unfold c
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring
  refine ⟨i,r,(e396_real_sign_abs _).le,?_⟩
  rw [he,hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ I, a j * |c i| := sum_le_sum fun j hj => by
      rw [abs_mul,abs_of_nonneg (ha j hj)]
      exact mul_le_mul_of_nonneg_left (hmax j (mem_insert_of_mem hj)) (ha j hj)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_choose_block_atoms {ι : Type} (x₀ : ι) (I : Finset ι) (S : Finset ℕ)
    (b : ℕ → ℕ) (f : ℕ → ℝ) (V : ι → ℕ → ℝ) (a : ℕ → ι → ℝ)
    (ha : ∀ k, ∀ i ∈ I, 0 ≤ a k i) (hA : ∀ k, ∑ i ∈ I, a k i ≤ 10) :
    ∃ (p : ℕ → ι) (r : ℕ → ℝ), (∀ k, |r k| ≤ 1) ∧
      |∑ n ∈ S, f n * ∑ i ∈ I, a (b n) i * V i n| ≤
        10 * ∑ n ∈ S, f n * (r (b n) * V (p (b n)) n) := by
  choose p r hr he using fun k => e396_choose_block_atom x₀ I
    (S.filter fun n => b n = k) f V (a k) (ha k) (hA k)
  refine ⟨p,r,hr,?_⟩
  have hb : ∀ n ∈ S, b n ∈ S.image b := fun _ h => mem_image_of_mem b h
  rw [← sum_fiberwise_of_maps_to hb,← sum_fiberwise_of_maps_to hb
    (fun n => f n * (r (b n) * V (p (b n)) n)),Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h₁ : ∀ n ∈ S.filter (fun n => b n = k), f n * ∑ i ∈ I, a (b n) i * V i n =
      f n * ∑ i ∈ I, a k i * V i n := fun n hn => by rw [(mem_filter.mp hn).2]
  have h₂ : ∀ n ∈ S.filter (fun n => b n = k), f n * (r (b n) * V (p (b n)) n) =
      f n * (r k * V (p k) n) := fun n hn => by rw [(mem_filter.mp hn).2]
  rw [sum_congr rfl h₁,sum_congr rfl h₂]
  exact he k

end
end

                 
section
open Filter Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {n s c X j k R N a : ℕ} {G : E396Nil (Fin n)}
    {H : ℕ → ℕ} {Q : Finset ℕ} {η δ : ℝ} (M : E396JetMesh G H Q s c X j V)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.keep (hs : G.jetStage k s X R H Q c N a η δ)
    (hj : j < Nat.sqrt (Nat.log 2 X)) (hN : 0 < N) (ha : N^a ≤ X)
    (hη : 0 < η) (hδ : 0 < δ)
    (P : E396Jump → Prop) (h : ∀ x u, P (M.jump x u) → M.W.ok x u) :
    ∃ (d : V → G.JetCorrection) (E : Finset (V × E396MeshLabel Q)),
      (∀ x, (d x).Valid X (G.rjExponent 3 k) N a) ∧
      (Eᶜ.card:ℝ) ≤ δ * Fintype.card V * Fintype.card (E396MeshLabel Q) +
        c/η * (e396MeshDrops H Q X j P).card ∧
      ∀ x u, (x,u) ∈ E → M.W.ok x u ∧
        ∀ l, G.jetEdge l H (M.jump x u) (M.g x) (M.g (M.W.step x u)) →
          (d x).Along (d (M.W.step x u)) k l H (M.jump x u) (M.g x) (M.g (M.W.step x u)) := by
  by_cases hm : M.W.missing ≤ η * Fintype.card V
  · obtain ⟨B,hb,ht,⟨C⟩⟩ := hs j hj M hm
    refine ⟨C.choice,C.edges,C.choice_valid,?_,fun x u he =>
      ⟨(C.ends _ _ he).2.1,fun _ hl => C.choice_along hb ht he hl⟩⟩
    rw [card_compl,Nat.cast_sub (card_le_univ C.edges),Fintype.card_prod,Nat.cast_mul]
    exact C.edgeLoss.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨fun _ => G.jetDefault N,∅,fun _ => G.jetDefault_valid hN ha _,?_,
    fun _ _ he => (notMem_empty _ he).elim⟩
  rw [compl_empty,card_univ,Fintype.card_prod,Nat.cast_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hh := (mul_le_mul_of_nonneg_right (le_of_not_ge hm)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (E396MeshLabel Q)))).trans (M.misses P h)
  rw [mul_assoc,mul_comm _ (c:ℝ)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm]
  exact hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396JetMesh.drop_bound (P T : E396Jump → Prop)
    (E : Finset (V × E396MeshLabel Q))
    (h : ∀ i ∈ e396_grid_nodes (X*2^j) (H X), ∀ u : E396MeshLabel Q,
      P (e396MeshJump X j i u) → (∀ x, M.node x = i → (x,u) ∈ E) →
        T (e396MeshJump X j i u)) :
    (e396MeshDrops H Q X j T).card ≤ (e396MeshDrops H Q X j P).card + Eᶜ.card := by
  let f (z : V × E396MeshLabel Q) := (M.node z.1,z.2)
  refine (card_le_card ?_).trans ((card_union_le _ (Eᶜ.image f)).trans
    (Nat.add_le_add_left card_image_le _))
  rintro ⟨i,u⟩ hi
  obtain ⟨hm,ht⟩ := mem_filter.mp hi
  by_cases hp : P (e396MeshJump X j i u)
  · have hh : ¬ ∀ x, M.node x = i → (x,u) ∈ E :=
      fun hx => ht (h i (mem_product.mp hm).1 u hp hx)
    push Not at hh
    obtain ⟨x,hx,he⟩ := hh
    exact mem_union_right _ (mem_image.mpr ⟨(x,u),mem_compl.mpr he,Prod.ext hx rfl⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hm,hp⟩)
end
end

                 
section
open Finset
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profile_square_aux (d x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    2*d*((x-z)*(x-z) - (y-z)*(y-z)) ≤ d^2 + 16*((x-y)*(x-y)) := by
  have h : |(x-z)+(y-z)| ≤ 4 :=
    (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by linarith))
  have he : 2*d*((x-z)*(x-z) - (y-z)*(y-z)) = 2*d*(x-y)*((x-z)+(y-z)) := by ring
  rw [he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [sq_nonneg (|d| - 4*|x-y|),sq_abs d,sq_abs (x-y)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_sq_diff (D : ℕ) {f g h : E396Profile}
    (hf : E396Profile.Unit f) (hg : E396Profile.Unit g) (hh : E396Profile.Unit h) :
    |e396_profileDist D f h - e396_profileDist D g h|^2 ≤ 16 * e396_profileDist D f g := by
  rcases Nat.eq_zero_or_pos D with rfl|hD
  · simp [e396_profileDist]
  let d := e396_profileDist D f h - e396_profileDist D g h
  have hu : 2*d*(e396_profileDist D f h - e396_profileDist D g h) ≤
      d^2 + 16*e396_profileDist D f g := by
    unfold e396_profileDist
    have hc : d^2 = 𝔼 _i ∈ range D, d^2 := (expect_const ⟨0,mem_range.mpr hD⟩ _).symm
    rw [← expect_sub_distrib,mul_expect,hc,mul_expect,← expect_add_distrib]
    apply expect_le_expect
    intro i _
    have hc' : e396_unitAvg (d^2 • (1:C(E396Unit,ℝ))) = d^2 := by
      rw [map_smul,e396_unitAvg_one,smul_eq_mul,mul_one]
    rw [← hc',← map_sub,← smul_eq_mul (2*d),← map_smul,
      ← smul_eq_mul (16:ℝ),← map_smul,← map_add]
    apply e396_unitAvg_mono
    intro t
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact e396_profile_square_aux _ _ _ _ (hf i t) (hg i t) (hh i t)
  rw [sq_abs]
  unfold d at hu
  linarith only [hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDist_diff (D : ℕ) {f g h : E396Profile}
    (hf : E396Profile.Unit f) (hg : E396Profile.Unit g) (hh : E396Profile.Unit h) :
    |e396_profileDist D f h - e396_profileDist D g h| ≤ 4 * Real.sqrt (e396_profileDist D f g) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (e396_profileDist_nonneg _ _ _)]
  simpa only [show (4:ℝ)^2=16 by norm_num] using e396_profileDist_sq_diff D hf hg hh
end
end

                   
section
open Finset
open scoped BigOperators
noncomputable section

variable {κ : Type*} (tag : κ → ℕ × ℕ) (p : κ → E396Profile)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Profile.select [Fintype κ] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : Finset κ,
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → tag i = tag j →
        ρ ≤ e396_profileDist (tag i).2 (p i) (p j)) ∧
      ∀ i, ∃ j ∈ S, tag i = tag j ∧ e396_profileDist (tag i).2 (p i) (p j) < ρ := by
  classical
  let R (S : Finset κ) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → tag i = tag j →
    ρ ≤ e396_profileDist (tag i).2 (p i) (p j)
  let A := univ.filter R
  have ha : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ hi => False.elim (notMem_empty _ hi)⟩⟩
  obtain ⟨S,hS,hmax⟩ := A.exists_max_image card ha
  have hs := (mem_filter.mp hS).2
  refine ⟨S,hs,fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact ⟨i,hi,rfl,(e396_profileDist_self _ _).trans_lt hρ⟩
  by_contra hn
  have hd (j) (hj : j ∈ S) (he : tag i = tag j) :
      ρ ≤ e396_profileDist (tag i).2 (p i) (p j) :=
    le_of_not_gt fun h => hn ⟨j,hj,he,h⟩
  have hr : R (insert i S) := by
    intro x hx y hy hxy he
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact False.elim (hxy rfl)
    · exact hd _ hy' he
    · rw [e396_profileDist_comm,he]
      exact hd _ hx' he.symm
    exact hs x hx' y hy' hxy he
  have h := hmax _ (mem_filter.mpr ⟨mem_univ _,hr⟩)
  rw [card_insert_of_notMem hi] at h
  omega

variable (ρ : ℝ) (S : Finset κ) (t : ℕ × ℕ) (f : E396Profile)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_profileNear : Finset κ :=
  S.filter (fun j => t = tag j ∧ e396_profileDist t.2 f (p j) < 4*ρ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_profileMass (j : κ) :=
  if t = tag j then max 0 (4*ρ - e396_profileDist t.2 f (p j)) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_profileDen := max ρ (∑ j ∈ S, e396_profileMass tag p ρ t f j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_profilePsi (j : κ) :=
  Real.sqrt (e396_profileMass tag p ρ t f j / e396_profileDen tag p ρ S t f)
end
end

                
section
open Finset
open scoped BigOperators
noncomputable section

variable {κ : Type*} (tag : κ → ℕ × ℕ) (p : κ → E396Profile)
    {ρ : ℝ} (S : Finset κ) (t : ℕ × ℕ) (f : E396Profile)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileMass_nonneg (ρ : ℝ) (j : κ) : 0 ≤ e396_profileMass tag p ρ t f j := by
  unfold e396_profileMass
  split
  · exact le_max_left _ _
  exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileMass_support {j : κ} (h : e396_profileMass tag p ρ t f j ≠ 0) :
    t = tag j ∧ e396_profileDist t.2 f (p j) < 4*ρ := by
  unfold e396_profileMass at h
  split at h
  · exact ⟨‹_›,lt_of_not_ge (fun he => h (max_eq_left (sub_nonpos.mpr he)))⟩
  exact False.elim (h rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profileDen_pos (hρ : 0 < ρ) : 0 < e396_profileDen tag p ρ S t f :=
  hρ.trans_le (le_max_left _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_nonneg (ρ : ℝ) (j : κ) : 0 ≤ e396_profilePsi tag p ρ S t f j :=
  Real.sqrt_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_sq (hρ : 0 < ρ) (j : κ) :
    e396_profilePsi tag p ρ S t f j ^ 2 =
      e396_profileMass tag p ρ t f j / e396_profileDen tag p ρ S t f :=
  Real.sq_sqrt (div_nonneg (e396_profileMass_nonneg tag p t f ρ j)
    (e396_profileDen_pos tag p S t f hρ).le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_support (hρ : 0 < ρ) {j : κ}
    (hn : e396_profilePsi tag p ρ S t f j ≠ 0) :
    t = tag j ∧ e396_profileDist t.2 f (p j) < 4*ρ := by
  apply e396_profileMass_support tag p t f
  intro he
  apply (sq_pos_of_ne_zero hn).ne'
  rw [e396_profilePsi_sq tag p S t f hρ,he,zero_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_sum (hρ : 0 < ρ) :
    (∑ j ∈ S, e396_profilePsi tag p ρ S t f j ^ 2) =
      (∑ j ∈ S, e396_profileMass tag p ρ t f j) / e396_profileDen tag p ρ S t f := by
  simp only [e396_profilePsi_sq tag p S t f hρ,Finset.sum_div]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_sum_le (hρ : 0 < ρ) :
    (∑ j ∈ S, e396_profilePsi tag p ρ S t f j ^ 2) ≤ 1 := by
  rw [e396_profilePsi_sum tag p S t f hρ]
  exact (div_le_one (e396_profileDen_pos tag p S t f hρ)).mpr (le_max_right _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_profilePsi_sum_eq (hρ : 0 < ρ)
    (h : ∃ j ∈ S, t = tag j ∧ e396_profileDist t.2 f (p j) ≤ 2*ρ) :
    (∑ j ∈ S, e396_profilePsi tag p ρ S t f j ^ 2) = 1 := by
  obtain ⟨j,hj,he,hd⟩ := h
  have hh : ρ ≤ e396_profileMass tag p ρ t f j := by
    rw [e396_profileMass,if_pos he]
    exact (show ρ ≤ 4*ρ - e396_profileDist t.2 f (p j) by linarith).trans (le_max_right _ _)
  have hl := hh.trans (single_le_sum (f:=e396_profileMass tag p ρ t f)
    (fun i _ => e396_profileMass_nonneg tag p t f ρ i) hj)
  rw [e396_profilePsi_sum tag p S t f hρ,e396_profileDen,max_eq_right hl]
  exact div_self (hρ.trans_le hl).ne'
end
end

               
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}

    {V : E396Site → Fin J → I → U → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.ends (H : ℕ → ℕ) (X J : ℕ) :=
  E396Site.box H X ×ˢ (univ : Finset (Fin (J+1)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.endAt (H : ℕ → ℕ) (J : ℕ) (z : E396Site × Fin (J+1)) :=
  z.1.cut H J z.2.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.ends_card (H : ℕ → ℕ) (X J : ℕ) :
    (ends H X J).card = (E396Site.box H X).card * (J+1) := by
  simp [ends]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.steady (V : E396Site → Fin J → I → U → ℂ) {t h : ℝ} (hh : 0 ≤ h)
    (ht : t ∈ domain X) (hend : t ∉ Set.Ioc (Real.log X + L X - h) (Real.log X + L X))
    (hf : ∀ z ∈ ends H X J, t ∉ Set.Ioc (endAt H J z - h) (endAt H J z)) (i : I × U) :
    signal H X V i ((t : AddCircle (L X)) + (h : AddCircle (L X))) =
    signal H X V i (t : AddCircle (L X)) := by
  have ht' : t+h ∈ domain X := by
    refine ⟨ht.1.trans_le (le_add_of_nonneg_right hh),le_of_not_gt fun h' => ?_⟩
    exact hend ⟨by linarith,ht.2⟩
  rw [← AddCircle.coe_add]
  simp only [signal,rep_coe ht,rep_coe ht']
  refine sum_congr rfl fun x hx => sum_congr rfl fun b _ => ?_
  have hi (j : ℕ) (hj : j ≤ J) :
      t ∉ Set.Ioc (x.cut H J j - h) (x.cut H J j) :=
    hf (x,⟨j,Nat.lt_succ_of_le hj⟩) (mem_product.mpr ⟨hx,mem_univ _⟩)
  have he : t+h ∈ x.subcell H b ↔ t ∈ x.subcell H b := by
    constructor
    · intro h'
      refine ⟨lt_of_not_ge (fun hle => ?_),
        (le_add_of_nonneg_right hh).trans h'.2⟩
      exact hi b.val b.isLt.le ⟨sub_lt_iff_lt_add.mpr h'.1,hle⟩
    · intro h'
      refine ⟨h'.1.trans_le (le_add_of_nonneg_right hh),le_of_not_gt fun hle => ?_⟩
      exact hi (b.val+1) b.isLt ⟨sub_lt_iff_lt_add.mpr hle,h'.2⟩
  by_cases hb : t ∈ x.subcell H b
  · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (he.mpr hb)]
  · rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem (mt he.mp hb)]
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
def E396Mesh.permMatrix (π : ℕ → Equiv.Perm U) (p : ℕ) : Matrix U U ℂ := by
  classical
  exact Matrix.of (fun u v => if π p u = v then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.move (σ : Equiv.Perm U) (h : ℝ) (F : I × U → AddCircle (L X) → ℂ)
    (i : I × U) (u : AddCircle (L X)) := F (i.1,σ i.2) (u + (h : AddCircle (L X)))

variable [Fintype U] (π : ℕ → Equiv.Perm U)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.permMatrix_sum (p : ℕ) (u : U) (v : U → ℂ) :
    (∑ z, permMatrix π p u z * v z) = v (π p u) := by
  classical
  simp [permMatrix]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.permMatrix_iso (p : ℕ) (v : U → ℂ) :
    e396_mellin_vec ((permMatrix π p).mulVec v) = e396_mellin_vec v := by
  simp only [e396_mellin_vec,Matrix.mulVec,dotProduct,permMatrix_sum]
  exact Equiv.sum_comp (π p) (fun u => ‖v u‖^2)

omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.move_L2 [Fact (0 < L X)] {F : I × U → AddCircle (L X) → ℂ}
    (hF : e396_mellin_L2 F) (σ : Equiv.Perm U) (h : ℝ) :
    e396_mellin_L2 (move σ h F) := by
  intro i
  exact (hF (i.1,σ i.2)).comp_measurePreserving
    (measurePreserving_add_right haarAddCircle (h : AddCircle (L X)))

variable [Fintype I] {F : I × U → AddCircle (L X) → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.move_density (σ : Equiv.Perm U) (h : ℝ)
    (F : I × U → AddCircle (L X) → ℂ) (t : AddCircle (L X)) :
    e396_mellin_density (move σ h F) t =
    e396_mellin_density F (t + (h : AddCircle (L X))) := by
  simp only [e396_mellin_density,Fintype.sum_prod_type,move]
  exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun u => ‖F (i,u) (t + (h : AddCircle (L X)))‖^2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.move_error [Fact (0 < L X)] (F : I × U → AddCircle (L X) → ℂ) (p q : ℕ) :
    (∑ i, e396_mellin_energy
      (e396_mellin_map (permMatrix π p) (Real.log p) (e396_mellin_slice F i) -
       e396_mellin_map (permMatrix π q) (Real.log q) (e396_mellin_slice F i))) =
      e396_mellin_energy (move (π p) 0 F - move (π q) (Real.log q - Real.log p) F) := by
  unfold e396_mellin_energy
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  conv_rhs => rw [← integral_add_right_eq_self (μ:=haarAddCircle) _ ((Real.log p : ℝ) : AddCircle (L X))]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [Pi.sub_apply,e396_mellin_map,permMatrix_sum,e396_mellin_slice,move]
  simp [add_assoc]



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.loss_pairs [Fact (0 < L X)] (F : I × U → AddCircle (L X) → ℂ)
    (Q : Finset ℕ) {b : ℝ} (hb :
      (𝔼 p ∈ Q, 𝔼 q ∈ Q, e396_mellin_energy
        (move (π p) 0 F - move (π q) (Real.log q - Real.log p) F)) ≤ b) :
    e396_mellin_loss Q (permMatrix π) F b := by
  refine Or.inr ⟨fun p _ => permMatrix_iso π p,le_trans (le_of_eq ?_) hb⟩
  simp only [e396_mellin_error,expect_eq_sum_div_card,← sum_div,div_div,sq]
  rw [sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun p _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun q _ => move_error π F p q
end
end

                   
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} {X J : ℕ} {x y : E396Site} {t : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.A_pos_box (hx : x ∈ E396Site.box H X) : 0 < x.A :=
  Nat.zero_lt_of_lt (((E396Site.mem_box H X x).mp hx).2.2.trans_le (Nat.div_le_self _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.X_pos_box (hx : x ∈ E396Site.box H X) : 0 < X := by
  by_contra! h
  have ha := E396Site.A_pos_box hx
  simp [E396Site.A,((E396Site.mem_box H X x).mp hx).1,show X = 0 by omega] at ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.base_eq (x : E396Site) (H : ℕ → ℕ) (hA : 0 < x.A) :
    x.base H = Real.log x.A + x.i * x.pitch H := e396_grid_log_node hA _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cell_strip (x : E396Site) (H : ℕ → ℕ) (hA : 0 < x.A) :
    x.cell H = E396Mesh.strip (Real.log x.A) (x.pitch H) x.i := by
  simp only [cell,x.base_eq H hA,E396Mesh.strip,add_mul,one_mul,add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.block_strip (he : x.X = X) (hX : 0 < X) (hw : 0 < x.width H) :
    Set.Ioc (Real.log x.A) (Real.log x.A + x.width H*x.pitch H) =
      E396Mesh.strip (Real.log X) (Real.log 2) x.j := by
  have hlog : Real.log x.A = Real.log X + x.j * Real.log 2 := by
    simp only [A,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hp : (x.width H:ℝ)*x.pitch H = Real.log 2 :=
    mul_div_cancel₀ _ (by positivity : (x.width H:ℝ) ≠ 0)
  rw [hp,hlog]
  simp only [E396Mesh.strip,add_mul,one_mul,add_assoc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cell_dyadic (hx : x ∈ E396Site.box H X) :
    x.cell H ⊆ E396Mesh.strip (Real.log X) (Real.log 2) x.j := by
  obtain ⟨he,_,hi⟩ := (E396Site.mem_box H X x).mp hx
  rw [x.cell_strip H (A_pos_box hx),← E396Site.block_strip he (X_pos_box hx)
    (Nat.zero_lt_of_lt hi)]
  exact E396Mesh.strip_subset (x.pitch_nonneg H) hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cell_subset (hx : x ∈ E396Site.box H X) :
    x.cell H ⊆ E396Mesh.arc X := by
  rw [E396Mesh.arc,E396Mesh.log_B X (X_pos_box hx)]
  exact (E396Site.cell_dyadic hx).trans (E396Mesh.strip_subset (Real.log_pos
    (by norm_num)).le ((E396Site.mem_box H X x).mp hx).2.1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.cell_unique (hx : x ∈ E396Site.box H X) (hy : y ∈ E396Site.box H X)
    (ht : t ∈ x.cell H) (hu : t ∈ y.cell H) : x = y := by
  have hh := ((E396Site.mem_box H X x).mp hx).1.trans ((E396Site.mem_box H X y).mp hy).1.symm
  have hj := E396Mesh.strip_unique (Real.log_pos (by norm_num)).le
    (E396Site.cell_dyadic hx ht) (E396Site.cell_dyadic hy hu)
  have he : x.A = y.A := by rw [A,A,hh,hj]
  have hp : x.pitch H = y.pitch H := by rw [pitch,pitch,he,hh]
  rw [x.cell_strip H (A_pos_box hx),he,hp] at ht
  rw [y.cell_strip H (A_pos_box hy)] at hu
  have hi := E396Mesh.strip_unique (y.pitch_nonneg H) ht hu
  cases x
  cases y
  rw [E396Site.mk.injEq]
  exact ⟨hh,hj,hi⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.unique (hx : x ∈ E396Site.box H X) (hy : y ∈ E396Site.box H X)
    {b c : Fin J} (hb : t ∈ x.subcell H b) (hc : t ∈ y.subcell H c) :
    x = y ∧ b = c := by
  obtain rfl := E396Site.cell_unique hx hy (x.subcell_subset H b hb) (y.subcell_subset H c hc)
  exact ⟨rfl,x.subcell_unique H hb hc⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.cover (h0 : 0 < H X) (hX : H X ≤ X) (ht : t ∈ E396Mesh.arc X) :
    ∃ x ∈ E396Site.box H X, t ∈ x.cell H := by
  have hpos := h0.trans_le hX
  rw [arc,log_B X hpos] at ht
  obtain ⟨j,hj,hjt⟩ := strip_cover ht
  let z : E396Site := ⟨X,j,0⟩
  have hw : 0 < z.width H := Nat.div_pos (hX.trans z.X_le_A) h0
  rw [← E396Site.block_strip (x:=z) rfl hpos hw] at hjt
  obtain ⟨i,hi,hit⟩ := strip_cover hjt
  let x : E396Site := ⟨X,j,i⟩
  have hx : x ∈ E396Site.box H X := (E396Site.mem_box H X x).mpr ⟨rfl,hj,hi⟩
  refine ⟨x,hx,?_⟩
  rw [x.cell_strip H (E396Site.A_pos_box hx)]
  exact hit

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.partition (h0 : 0 < H X) (hX : H X ≤ X) (hJ : 0 < J) :
    ∀ t ∈ E396Mesh.arc X, ∃! a : E396Site × Fin J,
      a.1 ∈ E396Site.box H X ∧ t ∈ a.1.subcell H a.2 := by
  intro t ht
  obtain ⟨x,hx,htx⟩ := E396Mesh.cover h0 hX ht
  obtain ⟨b,hb⟩ := x.subcell_cover H hJ htx
  refine ⟨(x,b),⟨hx,hb⟩,?_⟩
  rintro ⟨y,c⟩ ⟨hy,hc⟩
  obtain ⟨he,hf⟩ := E396Mesh.unique hy hx hc hb
  exact Prod.ext he hf
end
end

                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

open E396Mesh
variable {X J : ℕ} {H : ℕ → ℕ} {I U : Type}

    {V : E396Site → Fin J → I → U → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_eq (V : E396Site → Fin J → I → U → ℂ)
    {x : E396Site} {b : Fin J} {y : ℝ} (hx : x ∈ E396Site.box H X)
    (hy : y ∈ x.subcell H b) (i : I × U) :
    signal H X V i (y : AddCircle (L X)) = V x b i.1 i.2 := by
  have hd := arc_domain X (E396Site.cell_subset hx (x.subcell_subset H b hy))
  unfold signal
  simp only [rep_coe hd]
  rw [sum_eq_single_of_mem x hx]
  · rw [sum_eq_single_of_mem b (mem_univ b)]
    · exact Set.indicator_of_mem hy _
    · intro c _ hc
      exact Set.indicator_of_notMem (fun h => hc (E396Mesh.unique hx hx h hy).2) _
  · intro z hz hzx
    refine sum_eq_zero fun c _ => ?_
    exact Set.indicator_of_notMem (fun h => hzx (E396Mesh.unique hz hx h hy).1) _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_out (H : ℕ → ℕ) (V : E396Site → Fin J → I → U → ℂ)
    {y : ℝ} (hy : Real.log (e396_B X) < y) (hy' : y ≤ Real.log (e396_B X)+1) (i : I × U) :
    signal H X V i (y : AddCircle (L X)) = 0 := by
  have hd : y ∈ domain X := by
    have hh := L_eq X
    have hn : 0 ≤ (Nat.sqrt (Nat.log 2 X) : ℝ) * Real.log 2 := by positivity
    unfold domain
    rw [Set.mem_Ioc]
    unfold L at *
    constructor <;> linarith
  refine signal_zero V ?_ i
  intro x hx b hb
  rw [rep_coe hd] at hb
  exact hy.not_ge (E396Site.cell_subset hx (x.subcell_subset H b hb)).2

variable [Fintype I] [Fintype U]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_norm (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (y : AddCircle (L X)) : ∑ i, ∑ u, ‖signal H X V (i,u) y‖^2 ≤ 1 := by
  by_cases h : ∃ x ∈ E396Site.box H X, ∃ b : Fin J, rep X y ∈ x.subcell H b
  · obtain ⟨x,hx,b,hb⟩ := h
    have he (i : I × U) : signal H X V i y = V x b i.1 i.2 := by
      simpa only [coe_rep] using signal_eq V hx hb i
    simp only [he]
    exact hV x hx b
  · push Not at h
    simp [signal_zero V h]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_density (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (y : AddCircle (L X)) : e396_mellin_density (signal H X V) y ≤ 1 := by
  rw [e396_mellin_density,Fintype.sum_prod_type]
  exact signal_norm hV y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_bound (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1)
    (i : I × U) (y : AddCircle (L X)) : ‖signal H X V i y‖ ≤ 1 := by
  have h : ‖signal H X V i y‖^2 ≤ 1 :=
    (single_le_sum (f:=fun i => ‖signal H X V i y‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (signal_density hV y)
  nlinarith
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
theorem E396Mesh.signal_L2 (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) :
    e396_mellin_L2 (signal H X V) :=
  fun i => MemLp.of_bound (signal_measurable H X V i).aestronglyMeasurable 1
    (ae_of_all _ (signal_bound hV i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.signal_energy (hV : ∀ x ∈ E396Site.box H X, ∀ b : Fin J, ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) :
    e396_mellin_energy (signal H X V) ≤ 1 := by
  have hp := L_pos X
  apply le_of_mul_le_mul_left _ hp
  rw [← e396_mellin_energy_integral (signal_L2 hV) (Real.log X)]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun t => sum_nonneg (fun _ _ => sq_nonneg _)))
    (integrable_const (1:ℝ)) (ae_of_all _ (fun t => signal_density hV _))).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hp.le),
    (add_sub_cancel_left),smul_eq_mul]
end
end

                        
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z f : α → ℕ → ℝ} {z' : β → ℕ → ℝ}
    {k : β → ℝ → κ → ℝ} {l : β → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.all_sees_of_correlates
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) (sk : ∀ Y, H.Seq (k Y))
    (hcard : Fintype.card κ ≤ Fintype.card ι) (hl : H.Sees V M k l)
    (hcorr : E396Inner V M z' l ≠ 0) (hz₀ : E396Bound U N z) :
    Fintype.card κ = Fintype.card ι ∧ ∀ b, H.Sees V M k b → G.Sees V M h b := by
  classical
  have hw' (i) : H.w i ≤ ∑ j, H.w j :=
    single_le_sum (f:=H.w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨μ,fi,de,Q,a,_,hs,sa,hr⟩ := E396Nil.prepare_strong (U:=V) (N:=M) hw' sk
  have himg : G.Image Q V M h a := by
    by_contra hn
    exact hcorr (ht.orth_nonimage hz hmin hw hg hh sg sh hN hM hs sa hn (hl.factor hr.factor) hz₀)
  have hc : Fintype.card μ ≤ Fintype.card κ := by
    obtain ⟨T,_,_,_,_,hi,_⟩ := hr
    exact T.card_le_of_injective hi
  have hm := himg.match_of_card (le_antisymm himg.card_le (hc.trans hcard))
  exact ⟨le_antisymm hcard (himg.card_le.trans hc),fun b hb => hm.sees_iff.mpr (hb.factor hr.factor)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PlotTransfer.sees_of_correlates
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396Bound V M z')
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N z) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop) (sk : ∀ Y, H.Seq (k Y))
    (hcard : Fintype.card κ ≤ Fintype.card ι) (hl : H.Sees V M k l)
    (hcorr : E396Inner V M z' l ≠ 0) (hz₀ : E396Bound U N z) : G.Sees V M h l :=
  (ht.all_sees_of_correlates hz hmin hw hg hh sg sh hN hM sk hcard hl hcorr hz₀).2 l hl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.transfer_orth_nonimage [DecidableEq κ]
    (hp : G.Project U N g f z) (hf : E396Bound U N f)
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop)
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396UnitBound z')
    (hk : H.Strong V M k) (sk : ∀ Y, H.Seq (k Y)) (hne : ¬ G.Image H V M h k)
    (hl : H.Sees V M k l) : E396Inner V M z' l = 0 :=
  ht.orth_nonimage (hz.bound _ _) (hp.minimal hf hmin hw hg sg hN)
    hw hg hh sg sh hN hM hk sk hne hl hp.bound

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.transfer_sees_of_correlates
    (hp : G.Project U N g f z) (hf : E396Bound U N f)
    (hmin : E396Nil.Minimal (Fintype.card ι) d U N f) (hw : ∀ i, G.w i < d)
    (hg : G.Strong U N g) (hh : G.Strong V M h) (sg : ∀ X, G.Seq (g X))
    (sh : ∀ Y, G.Seq (h Y)) (hN : Tendsto N (U : Filter α) atTop)
    (hM : Tendsto M (V : Filter β) atTop)
    (ht : G.PlotTransfer U N g z V M h z') (hz : E396UnitBound z')
    (sk : ∀ Y, H.Seq (k Y)) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hl : H.Sees V M k l) (hcorr : E396Inner V M z' l ≠ 0) : G.Sees V M h l :=
  ht.sees_of_correlates (hz.bound _ _) (hp.minimal hf hmin hw hg sg hN)
    hw hg hh sg sh hN hM sk hcard hl hcorr hp.bound
end
end

                       
section
open Filter Function Finset Topology
open scoped BigOperators
noncomputable section

variable {α β : Type*} {U : Ultrafilter α} {V : Ultrafilter β} {N : α → ℕ} {M : β → ℕ}
    {s : E396Sample U N V M} {ι κ : Type} [Fintype ι] {G : E396Nil ι} {H : E396Nil κ}
    {g : α → ℝ → ι → ℝ} {h : β → ℝ → ι → ℝ} {z f : α → ℕ → ℝ}
    {z' v : β → ℕ → ℝ} {k : β → ℝ → κ → ℝ} {l : β → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Regular.plotTransfer (hr : s.Regular G g z z')
    (hz : E396Bound U N z) (hz' : E396Bound V M z') :
    G.PlotTransfer U N g z V M (s.path g) z' := by
  intro ε hε
  obtain ⟨b,⟨m,_,p,hp⟩,he,he'⟩ := hr _ hε
  obtain ⟨σ,hσ⟩ := s.perm _ p.pos
  have hc := (s.close hp).trans (s.plot p (G.unscale m g) hσ)
  exact ⟨m,p,σ,(E396Distance.close_right hz hp (p.bound _ _ _)).symm.trans_lt he,
    (E396Distance.close_right hz' hc ((p.permute σ).bound _ _ _)).symm.trans_lt he'⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.Structured.project_plotTransfer (hs : s.Structured d f v)
    (hf : E396Bound U N f) (hv : E396Bound V M v) (sg : ∀ X, G.Seq (g X))
    (hp : G.Project U N g f z) (hp' : G.Project V M (s.path g) v z') :
    G.PlotTransfer U N g z V M (s.path g) z' :=
  (hs.projects_bound hf hv sg hp hp').1.plotTransfer hp.bound hp'.bound
end
end

                   
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {X : ℕ} {x : E396Site} {e : E396Jump}

                                                                              
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.y_box (e : E396Jump) (hx : e.x ∈ E396Site.box H X) :
    e.y H ∈ E396Site.box H X := by
  obtain ⟨he,hj,hi⟩ := (E396Site.mem_box H X e.x).mp hx
  refine (E396Site.mem_box H X _).mpr ⟨he,hj,?_⟩
  have hp : (0:ℤ) < e.x.width H := by omega
  have he := Int.emod_lt_of_pos ((e.x.i:ℤ)+e.delta H) hp
  change (((e.x.i:ℤ)+e.delta H) % (e.x.width H:ℤ)).toNat < e.x.width H
  omega

                                                                                 
                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.base_y (e : E396Jump) (H : ℕ → ℕ) (hA : 0 < e.x.A)
    (he : E396GridEdge e.x.A (H e.x.X) ((Nat.log 2 e.x.X)^4)
      e.x.i (e.y H).i e.p e.q ((e.u.val:ℤ)-1)) :
    (e.y H).base H = e.x.base H +
      ((e396_grid_label e.x.A (H e.x.X) e.q:ℝ) -
        (e396_grid_label e.x.A (H e.x.X) e.p:ℝ) + ((e.u.val:ℝ)-1)) * e.x.pitch H := by
  have hj := congrArg (Int.cast : ℤ → ℝ) he.jump
  unfold e396_grid_jump at hj
  push_cast at hj
  rw [(e.y H).base_eq H hA,e.x.base_eq H hA,hj]
  rw [show (e.y H).A = e.x.A from rfl,show (e.y H).pitch H = e.x.pitch H from rfl]
  ring

                                                                            
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.three_offsets {A H p q : ℕ} {a t : ℝ} (hd : 0 < e396_grid_pitch A H)
    (ht : t ∈ Set.Ioc a (a + e396_grid_pitch A H)) :
    ∃ u : Fin 3, let b := a +
      ((e396_grid_label A H q:ℝ) - (e396_grid_label A H p:ℝ) + ((u.val:ℝ)-1)) *
        e396_grid_pitch A H
      t + (Real.log q - Real.log p) ∈ Set.Ioc b (b + e396_grid_pitch A H) := by
  have he (r : ℕ) :
      (e396_grid_label A H r:ℝ) * e396_grid_pitch A H ≤ Real.log r ∧
      Real.log r < ((e396_grid_label A H r:ℝ)+1) * e396_grid_pitch A H :=
    ⟨(le_div_iff₀ hd).mp (Int.floor_le _),(div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩
  obtain ⟨hp,hp'⟩ := he p
  obtain ⟨hq,hq'⟩ := he q
  obtain ⟨ht,ht'⟩ := ht
  let d := e396_grid_pitch A H
  let b := a + ((e396_grid_label A H q:ℝ) - (e396_grid_label A H p:ℝ)) * d
  by_cases h : t + (Real.log q - Real.log p) ≤ b
  · refine ⟨0,?_⟩
    norm_num [Set.mem_Ioc]
    dsimp [b,d] at h
    constructor <;> linarith
  by_cases h' : t + (Real.log q - Real.log p) ≤ b + d
  · refine ⟨1,?_⟩
    norm_num [Set.mem_Ioc]
    exact ⟨lt_of_not_ge h,h'⟩
  · refine ⟨2,?_⟩
    norm_num [Set.mem_Ioc]
    dsimp [b,d] at h'
    constructor <;> linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.translate_cell (hx : x ∈ E396Site.box H X) {p q : ℕ}
    (he : ∀ u : Fin 3, E396GridEdge x.A (H x.X) ((Nat.log 2 x.X)^4)
      x.i ((E396Jump.mk x p q u).y H).i p q ((u.val:ℤ)-1))
    {t : ℝ} (ht : t ∈ x.cell H) :
    ∃ u : Fin 3, t + (Real.log q - Real.log p) ∈ ((E396Jump.mk x p q u).y H).cell H := by
  obtain ⟨u,hu⟩ := E396Mesh.three_offsets (A := x.A) (H := H x.X) (a := x.base H)
    (p := p) (q := q) (t := t) (E396Site.pitch_pos hx) ht
  refine ⟨u,?_⟩
  rw [cell,(E396Jump.mk x p q u).base_y H (E396Site.A_pos_box hx) (he u)]
  exact hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jump_translate (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ x ∈ E396Site.box H X, x.core H →
      ∀ p ∈ Q X, ∀ q ∈ Q X, ∀ t ∈ x.cell H,
      ∃ u : Fin 3, t + (Real.log q - Real.log p) ∈ ((E396Jump.mk x p q u).y H).cell H := by
  filter_upwards [hQ.jump_edges hH] with X he x hx hc p hp q hq t ht
  exact E396Site.translate_cell hx (fun u =>
    he ⟨x,p,q,u⟩ ((E396Jump.mem_box H Q X _).mpr ⟨hx,hp,hq⟩) hc) ht
end
end

                 
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.decode (x : E396Site) (H : ℕ → ℕ) (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if x.selected H y n then f n else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.target (x : E396Site) (H : ℕ → ℕ) (z : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n ∈ Ico (x.start H) (x.stop H) then (z (n-x.start H) : ℂ) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.allowance (x : E396Site) (H : ℕ → ℕ) (r : ℝ) : ℝ :=
  (2/(x.A:ℝ) / lowDigitHarm x.X (e396_B x.X)) *
    ((H x.X:ℝ)^2 * r + (x.fringe H).card)

variable {H : ℕ → ℕ} {x : E396Site} {y : ℝ} {n : ℕ}
    {f : ℕ → ℂ} {z : ℕ → ℝ} {r : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.error_at (h : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hz : ∀ n, |z n| ≤ 1) (n : ℕ) :
    ‖x.decode H y f n - x.target H z n‖ ≤
      (if n ∈ Ico (x.start H) (x.stop H) then ‖f n - (z (n-x.start H) : ℂ)‖ else 0) +
      (if n ∈ x.fringe H then 1 else 0) := by
  by_cases hn : n ∈ x.fringe H
  · rw [decode,target,ite_eq_left hn]
    by_cases h₁ : x.selected H y n <;> by_cases h₂ : n ∈ Ico (x.start H) (x.stop H)
    · simp [h₁,h₂]
    · simpa [h₁,h₂] using hf n
    · simp only [ite_eq_right h₁,ite_eq_left h₂,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      exact (hz _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · simp [h₁,h₂]
  · simp only [decode,target,h.outside hy hn,ite_eq_right hn,add_zero]
    split <;> simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.weight (h : x.DecodeSite H)
    (hn : n ∈ Ico (x.start H) (x.stop H) ∨ n ∈ x.fringe H) :
    lowDigitWeightAB x.X (e396_B x.X) n ≤ 2/(x.A:ℝ) / lowDigitHarm x.X (e396_B x.X) := by
  have ha := h.hp.trans_le h.hA
  have hc := h.lower hn
  have hp : 0 < n := by omega
  apply div_le_div_of_nonneg_right _ (lowDigitHarm_nonneg _ _)
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.sum_error (h : x.DecodeSite H)
    (he : (𝔼 n ∈ range (x.len H), ‖f (x.start H+n) - (z n:ℂ)‖) ≤ r)
    (hr : 0 ≤ r) :
    (∑ n ∈ Ico (x.start H) (x.stop H), ‖f n - (z (n-x.start H):ℂ)‖) ≤ (H x.X:ℝ)^2 * r := by
  have heq : (∑ n ∈ Ico (x.start H) (x.stop H), ‖f n - (z (n-x.start H):ℂ)‖) =
      ∑ n ∈ range (x.len H), ‖f (x.start H+n) - (z n:ℂ)‖ := by
    have := h.start_len
    refine sum_bij' (fun n _ => n-x.start H) (fun n _ => x.start H+n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [mem_Ico] at hn
      exact mem_range.mpr (by omega)
    · intro n hn
      rw [mem_range] at hn
      exact mem_Ico.mpr (by omega)
    · exact fun _ hn => Nat.add_sub_of_le (mem_Ico.mp hn).1
    · exact fun _ _ => Nat.add_sub_cancel_left _ _
    · intro n hn
      rw [Nat.add_sub_of_le (mem_Ico.mp hn).1]
  rw [heq]
  refine le_trans (b := (x.len H:ℝ)*r) ?_
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.hlen) hr)
  by_cases hl : x.len H = 0
  · simp [hl]
  rw [expect_eq_sum_div_card,card_range,div_le_iff₀ (by positivity),mul_comm] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.sum_restrict (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ s, (if n ∈ t then f n else 0) ≤ ∑ n ∈ t, f n := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2) fun n _ _ => hf n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.allow (h : x.DecodeSite H) (hy : y ∈ x.cell H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hz : ∀ n, |z n| ≤ 1) (hr : 0 ≤ r)
    (he : (𝔼 n ∈ range (x.len H), ‖f (x.start H+n) - (z n:ℂ)‖) ≤ r) :
    lowDigitRAvg x.X (e396_B x.X) (fun n => ‖x.decode H y f n - x.target H z n‖) ≤
      x.allowance H r := by
  let S := Ico (x.start H) (x.stop H)
  let a (n : ℕ) := ‖f n - (z (n-x.start H):ℂ)‖
  let b (n : ℕ) := (if n ∈ S then a n else 0) + (if n ∈ x.fringe H then (1:ℝ) else 0)
  let c := 2/(x.A:ℝ) / lowDigitHarm x.X (e396_B x.X)
  have hc : 0 ≤ c := div_nonneg (by positivity) (lowDigitHarm_nonneg _ _)
  calc
    _ ≤ ∑ n ∈ Ico x.X (e396_B x.X), c * b n := by
      refine sum_le_sum fun n _ =>
        (mul_le_mul_of_nonneg_left (h.error_at hy hf hz n) (lowDigitWeightAB_nonneg _ _ _)).trans ?_
      by_cases hn : n ∈ S ∨ n ∈ x.fringe H
      · exact mul_le_mul_of_nonneg_right (h.weight hn) (by split_ifs <;> positivity)
      · obtain ⟨hl,hu⟩ := not_or.mp hn
        simp only [b,S] at *
        simp [hl,hu]
    _ ≤ _ := by
      rw [← mul_sum,allowance]
      refine mul_le_mul_of_nonneg_left ?_ hc
      unfold b
      rw [sum_add_distrib]
      refine add_le_add ((E396Mesh.sum_restrict _ S a (fun _ => norm_nonneg _)).trans
        (h.sum_error he hr)) ?_
      exact (E396Mesh.sum_restrict _ (x.fringe H) (fun _ => 1) (fun _ => zero_le_one)).trans_eq
        (by simp)
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {x : E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.coefficient (h : x.DecodeSite H) :
    x.pitch H / x.T H * (2 / x.A / lowDigitHarm x.X (e396_B x.X)) * (H x.X:ℝ)^2 ≤
      8 * x.mass H := by
  let t := Nat.sqrt (Nat.log 2 x.X)
  let d := lowDigitHarm x.X (e396_B x.X)
  have ht : (0:ℝ) < t := by exact_mod_cast h.pieces
  have hh : (0:ℝ) < H x.X := by exact_mod_cast h.hp
  have ha : (0:ℝ) < x.A := by exact_mod_cast h.hp.trans_le h.hA
  have hm : (t:ℝ)/2 ≤ d := (e396_harm_dyadic (h.hp.trans_le
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.hsq)) t).1
  have hd : 0 < d := (half_pos ht).trans_le hm
  have hw : (0:ℝ) < x.width H := by exact_mod_cast Nat.div_pos h.hA h.hp
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = 4 * (Real.log 2 / x.width H) / d := by
      change x.pitch H / x.T H * (2 / (x.A:ℝ) / d) * (H x.X:ℝ)^2 = _
      rw [T]
      change (Real.log 2 / (x.width H:ℝ)) / _ * _ * _ = _
      field_simp
      ring
    _ ≤ 4 * (1 / (x.width H:ℝ)) / ((t:ℝ)/2) := by
      gcongr
    _ = 8 * x.mass H := by
      change _ = 8 * ((t:ℝ)⁻¹ * (x.width H:ℝ)⁻¹)
      field_simp
      ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.DecodeSite.total (h : x.DecodeSite H) {r : ℝ} (hr : 0 ≤ r) :
    x.pitch H / x.T H * x.allowance H r ≤
      x.mass H * (8 * (r + 17 / (H x.X:ℝ) + if ¬ x.core H then 1 else 0)) := by
  let c := x.pitch H / x.T H * (2 / x.A / lowDigitHarm x.X (e396_B x.X))
  let s := if ¬ x.core H then (1:ℝ) else 0
  have hc : 0 ≤ c := mul_nonneg (x.coeff_nonneg H)
    (div_nonneg (by positivity) (lowDigitHarm_nonneg _ _))
  have hs : 0 ≤ s := by unfold s; split <;> norm_num
  have hh : (0:ℝ) < H x.X := by exact_mod_cast h.hp
  have hf : ((x.fringe H).card:ℝ) ≤ 17 * (H x.X:ℝ) + (H x.X:ℝ)^2 * s := by
    have hu := h.fringe_card
    unfold s
    split
    · rw [ite_eq_left ‹_›] at hu
      rw [mul_one]
      exact_mod_cast hu
    · rw [ite_eq_right ‹_›] at hu
      rw [mul_zero]
      exact_mod_cast hu
  rw [allowance,← mul_assoc]
  calc
    _ ≤ c * ((H x.X:ℝ)^2 * r + (17 * H x.X + (H x.X:ℝ)^2 * s)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) hc
    _ = c * (H x.X:ℝ)^2 * (r + 17 / H x.X + s) := by field_simp; ring
    _ ≤ 8 * x.mass H * (r + 17 / H x.X + s) :=
      mul_le_mul_of_nonneg_right h.coefficient (by positivity)
    _ = _ := by change _ = _ * (8 * (r + 17 / (H x.X:ℝ) + s)); ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.superScale.decode_loss (hH : w.superScale H) (X : ℕ) :=
  8 * (17/(H X:ℝ) + hH.sites.avg X (fun x => if ¬ x.core H then 1 else 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.decode_loss_tendsto (hH : w.superScale H) :
    Tendsto hH.decode_loss w.base (𝓝 0) := by
  have hh : Tendsto (fun X => (H X:ℝ)) w.base atTop := tendsto_natCast_atTop_atTop.comp hH.tendsto
  simpa only [decode_loss,zero_add,mul_zero] using!
    (((hh.const_div_atTop 17).add hH.sites_core_loss).const_mul 8)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.decode_aggregate (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ err : E396Site → ℝ, (∀ x ∈ E396Site.box H X, 0 ≤ err x) →
      (∑ x ∈ E396Site.box H X, x.pitch H / x.T H * x.allowance H (err x)) ≤
        8 * hH.sites.avg X err + hH.decode_loss X := by
  filter_upwards [hH.decode_sites,hH.sites_total] with X hs ht err he
  refine le_trans (sum_le_sum fun x hx => (hs x hx).total (he x hx)) ?_
  have h₁ : ∑ x ∈ E396Site.box H X, x.mass H * (8 * (err x + 17 / (H x.X:ℝ) +
      if ¬ x.core H then 1 else 0)) =
      ∑ x ∈ E396Site.box H X, 8 * (x.mass H * err x + x.mass H * (17/(H X:ℝ)) +
        x.mass H * (if ¬ x.core H then (1:ℝ) else 0)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [((E396Site.mem_box H X x).mp hx).1]
    ring
  rw [h₁,← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,ht,decode_loss]
  simp only [E396Law.avg,sites]
  linarith
end
end

               
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_slide (y T t : ℝ) : ℝ := Real.exp y * (Real.exp (-T) + (1 - Real.exp (-T))*t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_unslide (T h : ℝ) : E396Unit :=
  Set.projIcc (0:ℝ) 1 zero_le_one ((Real.exp (-h) - Real.exp (-T))/(1 - Real.exp (-T)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_unslide_continuous (T : ℝ) : Continuous (e396_unslide T) :=
  continuous_projIcc.comp (by fun_prop)

variable {n : ℕ} {G : E396Nil (Fin n)} (A : G.JetCorrection)
    (H : ℕ → ℕ) (g : E396JetIdx G.w → ℝ) (x : E396Site) (y : ℝ) (a j : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.trialPlot (G : E396Nil (Fin n)) (j : ℕ) : (G.rescale (j.unpair.1+1)).Plot :=
  ((G.rescale (j.unpair.1+1)).plotSeq j.unpair.2).clip

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.trialPlot_bound (G : E396Nil (Fin n)) (j : ℕ) (b) :
    |(G.trialPlot j).obs b| ≤ 1 := clip_bound _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.hSeq : G.Seq (A.h g) :=
  (G.rjSeq g).group_mul (G.rjSeq A.d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.vSeq : G.Seq A.v := (G.rjSeq A.d).inv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.slideH (t : ℝ) := A.h g (e396_slide y (x.T H) t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.slideV (t : ℝ) := A.v ((a:ℝ)*t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slideH_seq : G.Seq (A.slideH H g x y) := by
  let T := x.T H
  have he (t : ℝ) : e396_slide y (x.T H) t =
      Real.exp y*(1-Real.exp (-T))*t + Real.exp y*Real.exp (-T) := by
    unfold e396_slide T
    ring
  unfold slideH
  simp_rw [he]
  exact (A.hSeq g).reparam _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slideV_seq : G.Seq (A.slideV a) := by
  change G.Seq (fun t => A.v ((a:ℝ)*t))
  simpa only [add_zero] using A.vSeq.reparam a 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.JetCorrection.slide (r : ℕ) : C(E396Unit,ℝ) :=
  let p := G.trialPlot j
  let c := j.unpair.1+1
  ⟨fun t => p.obs (t, (a : ZMod p.D)*r-x.start H,
      (G.rescale c).proj ((G.rescaleCover c).F.symm (G.mul (A.slideH H g x y t) (A.slideV a r)))),
    by
      have hh : Continuous (fun t : E396Unit => A.slideH H g x y t) := (A.slideH_seq H g x y).continuous.comp continuous_subtype_val
      have hi : Continuous (G.rescaleCover c).F.symm :=
        continuous_pi (fun i => ((G.rescaleCover c).inv_poly i).continuous)
      exact p.obs.continuous.comp (continuous_id.prodMk (continuous_const.prodMk
        ((G.rescale c).continuous_proj.comp (hi.comp (G.continuous_mul.comp
          (hh.prodMk continuous_const))))))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_apply (r : ℕ) (t : E396Unit) :
    A.slide H g x y a j r t = (G.trialPlot j).obs (t,
      (a : ZMod (G.trialPlot j).D)*r-x.start H,
      (G.rescale (j.unpair.1+1)).proj ((G.rescaleCover (j.unpair.1+1)).F.symm
        (A.mixed g (e396_slide y (x.T H) t) (a*r)))) := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.JetCorrection.slide_bound (r : ℕ) (t : E396Unit) :
    |A.slide H g x y a j r t| ≤ 1 := G.trialPlot_bound j _
end
end

                
section
open Finset Filter
noncomputable section

variable {ι κ : Type} {w : ι → ℕ} {d : ℕ} {rat : Bool} {f : (ι → ℝ) → ℝ}

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.monom_lip (hf : E396WPoly rat w d f) :
    ∃ C : ℕ, ∀ (H : ℝ), 1 ≤ H → ∀ x y, e396_wsize w H x → e396_wsize w H y →
      ∀ δ : ℝ, 0 ≤ δ → (∀ i, |x i - y i| ≤ δ) → |f x - f y| ≤ (C:ℝ) * H^d * δ := by
  induction hf with
  | const a _ =>
    exact ⟨0,fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | var i =>
    refine ⟨1,fun H hH x y _ _ δ hδ hxy => ?_⟩
    rw [Nat.cast_one,one_mul]
    exact (hxy i).trans (le_mul_of_one_le_left hδ (one_le_pow₀ hH))
  | @add d f g _ _ ihf ihg =>
    obtain ⟨K,hK⟩ := ihf
    obtain ⟨L,hL⟩ := ihg
    refine ⟨K+L,fun H hH x y hx hy δ hδ hxy => ?_⟩
    dsimp only
    rw [add_sub_add_comm,Nat.cast_add,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hK H hH x y hx hy δ hδ hxy)
      (hL H hH x y hx hy δ hδ hxy))
  | @mul d e f g hf hg ihf ihg =>
    obtain ⟨K,hK⟩ := ihf
    obtain ⟨L,hL⟩ := ihg
    obtain ⟨M,_,hM⟩ := hf.arch
    obtain ⟨N,_,hN⟩ := hg.arch
    refine ⟨K*N+M*L,fun H hH x y hx hy δ hδ hxy => ?_⟩
    dsimp only
    rw [show f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₀ : 0 ≤ H := zero_le_one.trans hH
    refine (add_le_add
      (mul_le_mul (hK H hH x y hx hy δ hδ hxy) (hN H hH x hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (hM H hH y hy) (hL H hH x y hx hy δ hδ hxy) (abs_nonneg _) (by positivity))).trans_eq ?_
    rw [pow_add]
    push_cast
    ring
  | mono _ h ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨K,fun H hH x y hx hy δ hδ hxy => ?_⟩
    exact (hK H hH x y hx hy δ hδ hxy).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH h) (Nat.cast_nonneg _)) hδ)

variable (G : E396Nil ι)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_mul₂ {x y : (κ → ℝ) → ι → ℝ}
    (hx : ∀ i, E396RPoly (fun _ => 1) (G.w i * 2) (fun z => x z i))
    (hy : ∀ i, E396RPoly (fun _ => 1) (G.w i * 2) (fun z => y z i)) (i : ι) :
    E396RPoly (fun _ => 1) (G.w i * 2) (fun z => G.mul (x z) (y z) i) :=
  (G.mul_poly i).comp_dilate (p:=fun z => Sum.elim (x z) (y z)) (by
    rintro (j|j)
    · exact hx j
    · exact hy j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_curve₂ (P : E396JetIdx G.w → κ) (T : κ) (i : ι) :
    E396RPoly (fun _ => 1) (G.w i * 2)
      (fun z : κ → ℝ => e396_jet_curve G.w (z ∘ P) (z T) i) := by
  simp only [e396_jet_curve,e396_jet_expand,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Function.comp_apply]
  refine E396WPoly.sum _ (fun j z => z (P ⟨i,j⟩) * (z T)^j.val) ?_
  intro j _
  refine ((E396WPoly.var (P ⟨i,j⟩)).mul ((E396WPoly.var T).pow j.val)).mono ?_
  have := G.pos i
  have := j.isLt
  simp only [one_mul]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Nil.MonomArg := (E396JetIdx G.w ⊕ E396JetIdx G.w) ⊕ Bool

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.monomArgs (g a : E396JetIdx G.w → ℝ) (x y : ℝ) : G.MonomArg → ℝ :=
  Sum.elim (Sum.elim g a) (fun b => if b then x else y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.monomPair (z : G.MonomArg → ℝ) (b : Bool) :=
  G.mul (e396_jet_curve G.w (fun i => z (.inl (.inl i))) (z (.inr b)))
    (e396_jet_curve G.w (fun i => z (.inl (.inr i))) (z (.inr b)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.monomDrift (z : G.MonomArg → ℝ) :=
  G.mul (G.monomPair z true) (G.inv (G.monomPair z false))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_drift₂ (i : ι) :
    E396RPoly (fun _ => 1) (G.w i * 2) (fun z => G.monomDrift z i) := by
  have h (b : Bool) (j : ι) :
      E396RPoly (fun _ => 1) (G.w j * 2) (fun z => G.monomPair z b j) :=
    G.monom_mul₂ (G.monom_curve₂ (κ:=G.MonomArg) (fun i => .inl (.inl i)) (.inr b))
      (G.monom_curve₂ (κ:=G.MonomArg) (fun i => .inl (.inr i)) (.inr b)) j
  exact G.monom_mul₂ (h true) (fun j => (G.inv_poly j).comp_dilate
    (p:=fun z => G.monomPair z false) (h false)) i


variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slidePower (m : ℕ) := (m+3)*(univ.sup G.w * 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.slideExp (m : ℕ) := G.slidePower m + 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.slideExp_pos (m : ℕ) : 0 < G.slideExp m := by
  unfold slideExp
  omega

                                                                             
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.monom_drift_small (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (g a : E396JetIdx G.w → ℝ),
      (∀ i, |g i| ≤ 1) → (∀ i, |a i| ≤ ((X^m:ℕ):ℝ)) →
      ∀ x y : ℝ, |x| ≤ (X:ℝ)^3 → |y| ≤ (X:ℝ)^3 →
      |x - y| ≤ ((X:ℝ)^(G.slidePower m+1))⁻¹ →
      ∀ i, |G.monomDrift (G.monomArgs g a x y) i| < δ := by
  choose C hC using fun i => (G.monom_drift₂ i).monom_lip
  let K := univ.sup C
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (K/δ),ht.eventually_ge_atTop 1]
    with X hK hX g a hg ha x y hx hy hxy i
  have hX' : 0 < (X:ℝ) := zero_lt_one.trans_le hX
  have hH : 1 ≤ (X:ℝ)^(m+3) := one_le_pow₀ hX
  have hA (t : ℝ) (ht : |t| ≤ (X:ℝ)^3) :
      e396_wsize (fun _ => 1) ((X:ℝ)^(m+3)) (G.monomArgs g a t y) := by
    rintro ((j|j)|(_|_)) <;> rw [pow_one]
    · exact (hg j).trans hH
    · have h := ha j
      rw [Nat.cast_pow] at h
      exact h.trans (pow_le_pow_right₀ hX (by omega))
    · exact hy.trans (pow_le_pow_right₀ hX (by omega))
    · exact ht.trans (pow_le_pow_right₀ hX (by omega))
  have he := hC i _ hH _ _ (hA x hx) (hA y hy) _ (by positivity :
      0 ≤ ((X:ℝ)^(G.slidePower m+1))⁻¹) (by
    rintro ((j|j)|(_|_))
    · simp [monomArgs]
    · simp [monomArgs]
    · simp [monomArgs]
    · exact hxy)
  have hz : G.monomDrift (G.monomArgs g a y y) = 0 := G.mul_inv _
  rw [hz,Pi.zero_apply,sub_zero] at he
  refine he.trans_lt ?_
  have hi : C i ≤ K := le_sup (f:=C) (mem_univ i)
  have hd : (m+3)*(G.w i * 2) ≤ G.slidePower m :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_sup (f:=G.w) (mem_univ i)))
  rw [← pow_mul]
  have h₂ : (K:ℝ)/(X:ℝ) < δ := by
    rw [div_lt_iff₀ hX',mul_comm]
    exact (div_lt_iff₀ hδ).mp hK
  refine lt_of_le_of_lt ?_ h₂
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hX',pow_succ,← mul_assoc (K:ℝ)]
  have hci : (C i:ℝ) ≤ K := by exact_mod_cast hi
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hci (pow_le_pow_right₀ hX hd)
      (by positivity) (Nat.cast_nonneg _)) hX'.le
end
end

                   
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_one_bounds (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ lowDigitHarm 1 n ∧ lowDigitHarm 1 n ≤ 1 + Real.log n := by
  have hlo := log_add_one_le_harmonic (n-1)
  have hhi := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc,← Ico_add_one_right_eq_Icc] at hhi hlo
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.sub_add_cancel hn] at hlo hhi
  refine ⟨hlo,le_trans ?_ hhi⟩
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ n))
    (fun _ _ _ => by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_harm_close_log {A B : ℕ} (hA : 0 < A) (hB : A ≤ B) :
    |lowDigitHarm A B - (Real.log B - Real.log A)| ≤ 1 := by
  have ha := e396_harm_one_bounds A hA
  have hb := e396_harm_one_bounds B (hA.trans_le hB)
  have he : lowDigitHarm 1 A + lowDigitHarm A B = lowDigitHarm 1 B :=
    sum_Ico_consecutive _ hA hB
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_harm_ratio :
    Tendsto (fun X => lowDigitHarm X (e396_B X)/(Nat.sqrt (Nat.log 2 X):ℝ))
      atTop (𝓝 (Real.log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun X => (Nat.sqrt (Nat.log 2 X):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp e396_tendsto_sqrt_log
  filter_upwards [eventually_gt_atTop 0,e396_tendsto_sqrt_log.eventually_gt_atTop 0,
    (ht.const_div_atTop (1:ℝ)).eventually (gt_mem_nhds hε)] with X hx h hε'
  let t := Nat.sqrt (Nat.log 2 X)
  have hn : (0:ℝ) < t := by exact_mod_cast h
  have hb := e396_harm_close_log hx (e396_B_ge X)
  have he : Real.log (e396_B X) - Real.log X = t*Real.log 2 := by
    unfold e396_B
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,add_sub_cancel_left]
  rw [he] at hb
  rw [Real.dist_eq]
  change |lowDigitHarm X (e396_B X)/(t:ℝ)-Real.log 2| < ε
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right hb hn.le).trans_lt hε'
end
end

                    
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.ratio (H : ℕ → ℕ) (x : E396Site) (n : ℕ) : ℝ :=
  (x.len H:ℝ) / (x.T H * (n:ℝ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Site.CorrBounds (H : ℕ → ℕ) (x : E396Site) : Prop where
  height : 64 ≤ H x.X
  cube : H x.X ^ 3 ≤ x.X
  index : x.i ∈ e396_grid_nodes x.A (H x.X)
  dyadic : x.j < Nat.sqrt (Nat.log 2 x.X)

variable {w : E396Window} {H : ℕ → ℕ} {x : E396Site} {n k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.corr_bounds (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ x ∈ E396Site.box H X, x.CorrBounds H := by
  filter_upwards [hH.tendsto.eventually_ge_atTop 64,hH.2] with X ht hx x h
  obtain ⟨rfl,hj,hi⟩ := (E396Site.mem_box H X x).mp h
  exact ⟨ht,(Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4)).trans hx,mem_range.mpr hi,hj⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.square (h : x.CorrBounds H) : H x.X ^ 2 ≤ x.X :=
  (Nat.pow_le_pow_right (by have := h.height; omega) (by decide : 2 ≤ 3)).trans h.cube

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.start_len (h : x.CorrBounds H) : x.start H + x.len H = x.stop H :=
  x.start_len H (by have := h.height; omega) h.square h.index

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.len_pos (h : x.CorrBounds H) : 0 < x.len H := by
  have ht := h.height
  have hp := pow_pos (by omega : 0 < H x.X) 2
  have hl := (x.len_bounds H (by omega) h.square h.index).1
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.support (h : x.CorrBounds H) (hc : x.core H)
    (hk : k < x.len H) : x.start H + k ∈ Ico x.X (e396_B x.X) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp
    (x.mem_near h.height (h.square.trans x.X_le_A) hc hk)).1
  refine mem_Ico.mpr ⟨x.X_le_A.trans hl,hu.trans_le ?_⟩
  unfold A e396_B
  rw [Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.dyadic)

                                                                 
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.ratio_close (h : x.CorrBounds H)
    (hn : n ∈ Ico (x.start H) (x.stop H)) : |x.ratio H n - 1| ≤ 4/(H x.X:ℝ) := by
  have hh := h.height
  have hp : (64:ℝ) ≤ H x.X := by exact_mod_cast hh
  have ht : 0 < (H x.X:ℝ) := by linarith
  have hl : (H x.X:ℝ)^3 ≤ x.A := by exact_mod_cast h.cube.trans x.X_le_A
  have hu : 2*(H x.X:ℝ)^2 ≤ x.A := by
    linarith only [hl,mul_le_mul_of_nonneg_right hp (sq_nonneg (H x.X:ℝ)),
      sq_nonneg (H x.X:ℝ)]
  obtain ⟨hl',hu'⟩ : (n:ℝ) ≤ x.node H ∧ x.node H ≤ n + (H x.X:ℝ)^2 :=
    e396_left_span_range h.height (h.square.trans x.X_le_A) h.index hn
  have ha := (x.node_range H (by omega) h.square h.index).1
  have hA : 0 < (x.A:ℝ) := (pow_pos ht 3).trans_le hl
  have hN : (x.A:ℝ) ≤ 2*n := by linarith only [hu,hu',ha]
  have hT : 0 < x.T H := by unfold T; positivity
  have h1 : (H x.X:ℝ)^2/4 ≤ x.T H * n := by
    unfold T
    field_simp
    linarith only [hN]
  have h2 : (H x.X:ℝ)^2 ≤ 4/(H x.X:ℝ) * n := by
    field_simp
    linarith only [hl,hN,Nat.cast_nonneg (α:=ℝ) n]
  have h3 : 1 ≤ 4/(H x.X:ℝ) * (x.T H * n) := by
    field_simp
    nlinarith only [hp,h1]
  have hs : (x.len H:ℝ) ≤ x.node H*x.T H := Nat.floor_le
    (mul_nonneg ((Nat.cast_nonneg _).trans ha) hT.le)
  have he : x.node H*x.T H < (x.len H:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : 0 < x.T H * n := lt_of_lt_of_le (by positivity) h1
  rw [ratio,div_sub_one hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
  constructor
  · linarith only [he,h3,mul_le_mul_of_nonneg_right hl' hT.le]
  linarith only [hs,mul_le_mul_of_nonneg_right hu' hT.le,mul_le_mul_of_nonneg_right h2 hT.le]
end
end

              
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.blockCoeff (H : ℕ → ℕ) (b : ℕ) (x : E396Site) :=
  if x.fullBlock H b then x.pitch H / x.T H else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Model.siteRead {d : ℕ} (M : E396Nil.Model d) (p : E396Site → M.Path)
    (σ : E396Site → ℝ) (x : E396Site) (n : ℕ) := σ x * M.eval (p x) n

variable {w : E396Window} {H : ℕ → ℕ} {d X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.blockCoeff_nonneg (H : ℕ → ℕ) (b : ℕ) (x : E396Site) :
    0 ≤ E396Site.blockCoeff H b x := by
  unfold blockCoeff
  split
  · exact x.coeff_nonneg H
  exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.fullBlock_mem (x : E396Site) {b n : ℕ} (h : x.fullBlock H b)
    (hl : b * H x.X ≤ n) (hu : n < (b+1) * H x.X) :
    n ∈ Ico (x.start H) (x.stop H) := mem_Ico.mpr ⟨h.1.trans hl,hu.trans_le h.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.blockCoeff_sum (hp : 0 < H X)
    (hh : ∀ n : ℕ, E396Site.synth H (fun _ _ => 1) X n ≤ 10) (b : ℕ) :
    ∑ x ∈ E396Site.box H X, E396Site.blockCoeff H b x ≤ 10 := by
  refine le_trans ?_ (hh (b*H X))
  refine sum_le_sum fun x hx => ?_
  have he := ((E396Site.mem_box H X x).mp hx).1
  unfold blockCoeff
  by_cases hf : x.fullBlock H b
  · have hn := x.fullBlock_mem hf (n:=b*H X) (by rw [he]) (by rw [he,add_mul,one_mul]; omega)
    simp [hf,hn]
  rw [ite_eq_right hf]
  split
  · simpa only [mul_one] using x.coeff_nonneg H
  exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.siteRead_unit (M : E396Nil.Model d) (p : E396Site → M.Path)
    {σ : E396Site → ℝ} (hs : ∀ x, |σ x| ≤ 1) : E396UnitBound (M.siteRead p σ) := by
  intro x n
  unfold siteRead
  rw [abs_mul]
  exact (mul_le_mul (hs _) (M.eval_bound _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.synth_trim (M : E396Nil.Model d) (p : E396Site → M.Path)
    (σ : E396Site → ℝ) (hp : 0 < H X) (n : ℕ) :
    E396Site.synth H (E396Site.trim H (M.siteRead p σ)) X n =
      ∑ x ∈ E396Site.box H X, E396Site.blockCoeff H (n/H X) x *
        (σ x * M.eval (M.shift (p x) (-(x.start H:ℤ))) n) := by
  refine sum_congr rfl fun x hx => ?_
  have he := ((E396Site.mem_box H X x).mp hx).1
  have hc : x.fullBlock H (n/H X) → n ∈ Ico (x.start H) (x.stop H) := by
    intro hf
    apply x.fullBlock_mem hf
    · rw [he]
      exact Nat.div_mul_le_self _ _
    · rw [he,mul_comm]
      exact Nat.lt_mul_div_succ n hp
  by_cases hn : n ∈ Ico (x.start H) (x.stop H)
  · have hl := (mem_Ico.mp hn).1
    rw [ite_eq_left hn,E396Site.trim,Nat.add_sub_of_le hl,he,E396Site.blockCoeff]
    by_cases hf : x.fullBlock H (n/H X)
    · rw [ite_eq_left hf,ite_eq_left hf,siteRead,M.eval_shift,Nat.cast_sub hl,sub_eq_add_neg]
    rw [ite_eq_right hf,ite_eq_right hf,MulZeroClass.zero_mul,MulZeroClass.mul_zero]
  rw [ite_eq_right hn,E396Site.blockCoeff,ite_eq_right (mt hc hn),MulZeroClass.zero_mul]

end
end

              
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H B : ℕ → ℕ} {d X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_synth_block_choice (M : E396Nil.Model d) (p : E396Site → M.Path)
    (σ : E396Site → ℝ) (hs : ∀ x, |σ x| ≤ 1) (Y : ℕ) (u : ℕ → ℝ)
    (hp : 0 < H X) (hh : ∀ n : ℕ, E396Site.synth H (fun _ _ => 1) X n ≤ 10) :
    ∃ (q : ℕ → M.Path) (r : ℕ → ℝ), (∀ k, |r k| ≤ 1) ∧
      |lowDigitRAvg X Y (fun n => u n *
        E396Site.synth H (E396Site.trim H (M.siteRead p σ)) X n)| ≤
        10 * lowDigitRAvg X Y (fun n => u n * (r (n/H X) * M.eval (q (n/H X)) n)) := by
  let v (x : E396Site) := M.shift (p x) (-(x.start H:ℤ))
  let V (x : E396Site) (n : ℕ) := σ x * M.eval (v x) n
  let f (n : ℕ) := lowDigitWeightAB X Y n * u n
  obtain ⟨a,r,hr,he⟩ := e396_choose_block_atoms ⟨0,0,0⟩ (E396Site.box H X) (Ico X Y)
    (fun n => n/H X) f V (E396Site.blockCoeff H)
    (fun k x _ => E396Site.blockCoeff_nonneg H k x) (E396Site.blockCoeff_sum hp hh)
  refine ⟨fun k => v (a k),fun k => r k * σ (a k),?_,?_⟩
  · intro k
    rw [abs_mul]
    exact (mul_le_mul (hr k) (hs _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  simp only [lowDigitRAvg,M.synth_trim p σ hp,f,V,v,mul_assoc] at he ⊢
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.harmonic.blocked_orth [NeZero d] (hw : w.harmonic B)
    (hB : lowDigitLong id B) (hH : w.superScale H) {u : w.A}
    (hu : ∀ v ∈ w.tests d w.superScale, w.E (u*v) = 0)
    (M : E396Nil.Model d) (q : ℕ → ℕ → M.Path) (r : ℕ → ℕ → ℝ) (hr : ∀ X k, |r X k| ≤ 1) :
    Tendsto (fun X => lowDigitRAvg X (B X) (fun n =>
      u.val X n * (r X (n/H X) * M.eval (q X (n/H X)) n))) w.base (𝓝 0) := by
  let b (X : ℕ) (n : ℤ) := (e396_blockIndex (H X) 0 n).toNat
  let z (X : ℕ) (n : ℤ) := r X (b X n) * M.eval (q X (b X n)) n
  have hz (X n) : |z X n| ≤ 1 := by
    unfold z
    rw [abs_mul]
    exact (mul_le_mul (hr _ _) (M.eval_bound _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  let v : w.A := ⟨z,w.bdd 1 hz⟩
  have hv : v ∈ w.tests d w.superScale := by
    let := M.finite
    apply hw.nil_piece hB hH (fun _ => 0) ⟨1,hz⟩ M.weight ⟨M.F,M.cont⟩
    refine Eventually.of_forall fun X k =>
      ⟨r X k.toNat,_,hr _ _,(q X k.toNat).property,?_⟩
    intro n hn
    change z X n = r X k.toNat * M.eval (q X k.toNat) n
    unfold z b
    rw [hn]
  rw [← hu v hv]
  refine (hw.limit (u*v)).congr' (Eventually.of_forall fun X => ?_)
  apply congrArg (lowDigitRAvg X (B X))
  funext n
  change u.val X n * z X n = _
  unfold z b e396_blockIndex
  rw [sub_zero,← Int.natCast_ediv,Int.toNat_natCast]

end
end

              
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H B : ℕ → ℕ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synth_trim_orth [NeZero d] (hH : w.superScale H)
    (hw : w.harmonic B) (hB : lowDigitLong id B) {u : w.A}
    (hu : ∀ v ∈ w.tests d w.superScale, w.E (u*v) = 0)
    (M : E396Nil.Model d) (p : E396Site → M.Path) (σ : E396Site → ℝ)
    (hs : ∀ x, |σ x| ≤ 1) :
    w.E (u * w.synthesize H (E396Site.trim H (M.siteRead p σ))) = 0 := by
  let z := E396Site.trim H (M.siteRead p σ)
  have hc (X : ℕ) : ∃ (q : ℕ → M.Path) (r : ℕ → ℝ), (∀ k, |r k| ≤ 1) ∧
      (0 < H X ∧ (∀ n : ℕ, E396Site.synth H (fun _ _ => 1) X n ≤ 10) →
      |lowDigitRAvg X (B X) (fun n => u.val X n * E396Site.synth H z X n)| ≤
        10 * lowDigitRAvg X (B X) (fun n => u.val X n * (r (n/H X) * M.eval (q (n/H X)) n))) := by
    by_cases h : 0 < H X ∧ (∀ n : ℕ, E396Site.synth H (fun _ _ => 1) X n ≤ 10)
    · obtain ⟨q,r,hr,he⟩ := e396_synth_block_choice M p σ hs (B X) (fun n => u.val X n) h.1 h.2
      exact ⟨q,r,hr,fun _ => he⟩
    exact ⟨fun _ => p ⟨0,0,0⟩,fun _ => 0,fun _ => by norm_num,fun he => (h he).elim⟩
  choose q r hr he using hc
  have ht := (hw.blocked_orth hB hH hu M q r hr).const_mul 10
  rw [mul_zero] at ht
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_tendsto_of_tendsto (hw.limit (u * w.synthesize H z)).abs ht ?_
  filter_upwards [hH.tendsto.eventually_gt_atTop 0,hH.synth_mass,
    hH.synthesize_eq (E396Site.trim_unit (M.siteRead_unit p hs) H)] with X hp hh hv
  have ha : (fun n : ℕ => (u * w.synthesize H z).val X n) =
      fun n : ℕ => u.val X n * E396Site.synth H z X n :=
    funext fun n => congrArg (u.val X n * ·) (hv n)
  change |lowDigitRAvg X (B X) (fun n : ℕ => (u * w.synthesize H z).val X n)| ≤ _
  rw [ha]
  exact he X ⟨hp,hh⟩

end
end

                    
section
open Filter Finset
open scoped Classical
noncomputable section

variable {n s c X j k R N a : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {Q : Finset ℕ}
    {η δ : ℝ} {S : E396Site → Finset (Fin c)} {g : Fin c → E396Site → E396JetIdx G.w → ℝ}
    (hg : ∀ i z b, |g i z b| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetKept (G : E396Nil (Fin n)) (k s : ℕ) (H : ℕ → ℕ)
    (S : E396Site → Finset (Fin c)) (g : Fin c → E396Site → E396JetIdx G.w → ℝ)
    (D : Fin c → E396Site → G.JetCorrection) (e : E396Jump) : Prop :=
  ∀ i ∈ S e.x, ∀ b ∈ S (e.y H), ∀ l ≤ s, G.jetEdge l H e (g i e.x) (g b (e.y H)) →
    (D i e.x).Along (D b (e.y H)) k l H e (g i e.x) (g b (e.y H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.jetExtend (N : ℕ) (d : E396JetVertex H X j S → G.JetCorrection)
    (i : Fin c) (z : E396Site) : G.JetCorrection :=
  if h : z.i < (X*2^j)/(H X) ∧ i ∈ S ⟨X,j,z.i⟩ then d ⟨(⟨z.i,h.1⟩,i),h.2⟩ else G.jetDefault N

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetExtend_apply (N : ℕ) (d : E396JetVertex H X j S → G.JetCorrection)
    (x : E396JetVertex H X j S) :
    jetExtend N d x.val.2 ⟨X,j,x.val.1⟩ = d x := by
  rw [jetExtend,dite_eq_left (And.intro x.val.1.isLt x.property)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetExtend_valid (hN : 0 < N) (ha : N^a ≤ X)
    (d : E396JetVertex H X j S → G.JetCorrection)
    (h : ∀ z, (d z).Valid X (G.rjExponent 3 k) N a) (i : Fin c) (z : E396Site) :
    (jetExtend N d i z).Valid X (G.rjExponent 3 k) N a := by
  unfold jetExtend
  split
  · exact h _
  exact G.jetDefault_valid hN ha _

include hg in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetExtend_kept (d : E396JetVertex H X j S → G.JetCorrection)
    (E : Finset (E396JetVertex H X j S × E396MeshLabel Q))
    (h : let M := G.packetMesh H Q s X j S g hg
         ∀ x u, (x,u) ∈ E → M.W.ok x u ∧
          ∀ l, G.jetEdge l H (M.jump x u) (M.g x) (M.g (M.W.step x u)) →
            (d x).Along (d (M.W.step x u)) k l H (M.jump x u) (M.g x) (M.g (M.W.step x u)))
    (N : ℕ) (i : ℕ) (hi : i ∈ e396_grid_nodes (X*2^j) (H X)) (u : E396MeshLabel Q)
    (he : ∀ x : E396JetVertex H X j S, x.val.1.val = i → (x,u) ∈ E) :
    G.jetKept k s H S g (jetExtend N d) (e396MeshJump X j i u) := by
  intro b hb r hr l hl ht
  let e := e396MeshJump X j i u
  let M := G.packetMesh H Q s X j S g hg
  have hi' : e.x.i < e.x.width H := mem_range.mp hi
  have hy : (e.y H).i < (X*2^j)/(H X) := e396_mesh_rotate_lt hi' (e.delta H)
  let x : E396JetVertex H X j S := ⟨(⟨i,hi'⟩,b),hb⟩
  let y : E396JetVertex H X j S := ⟨(⟨(e.y H).i,hy⟩,r),hr⟩
  obtain ⟨h0,h1⟩ := h x u (he x rfl)
  have heq : y = M.W.step x u := (M.edge h0).2.2 y ⟨rfl,G.jetEdge_mono H e _ _ hl ht⟩
  have h2 : (d x).Along (d y) k l H e (M.g x) (M.g y) := by
    have hh : G.jetEdge l H e (M.g x) (M.g y) := ht
    rw [heq] at hh ⊢
    exact h1 l hh
  change (jetExtend N d x.val.2 ⟨X,j,x.val.1⟩).Along
    (jetExtend N d y.val.2 ⟨X,j,y.val.1⟩) k l H e (M.g x) (M.g y)
  rw [jetExtend_apply,jetExtend_apply]
  exact h2
end
end

                   
section
open Filter Finset
open scoped Classical BigOperators
noncomputable section

variable {V : Type} [Fintype V] {n s c X j k R N a : ℕ} {G : E396Nil (Fin n)}
    {H : ℕ → ℕ} {Q : Finset ℕ} {η δ : ℝ} {S : E396Site → Finset (Fin c)}
    {g : Fin c → E396Site → E396JetIdx G.w → ℝ} (hg : ∀ i z b, |g i z b| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MeshError_bound (_hη : 0 < η) (hδ : 0 < δ)
    {P T : E396Jump → Prop} (E : Finset (V × E396MeshLabel Q))
    (hv : Fintype.card V ≤ (e396_grid_nodes (X*2^j) (H X)).card*c)
    (he : (Eᶜ.card:ℝ) ≤ δ * Fintype.card V * Fintype.card (E396MeshLabel Q) +
      c/η * (e396MeshDrops H Q X j P).card)
    (hd : (e396MeshDrops H Q X j T).card ≤ (e396MeshDrops H Q X j P).card + Eᶜ.card) :
    e396MeshError H Q X j T ≤ δ*c + (1+c/η)*e396MeshError H Q X j P := by
  let L : ℝ := Fintype.card (E396MeshLabel Q)
  let W : ℝ := (e396_grid_nodes (X*2^j) (H X)).card
  let B : ℝ := (e396MeshDrops H Q X j P).card
  let C : ℝ := (e396MeshDrops H Q X j T).card
  have hw : 0 ≤ W * L := by unfold W L; positivity
  change C / (W * L) ≤ δ*c + (1+c/η)*(B / (W * L))
  rcases hw.eq_or_lt with hz|hz
  · rw [← hz,div_zero,div_zero,mul_zero,add_zero]
    positivity
  have hh : C ≤ B + Eᶜ.card := by unfold C B; exact_mod_cast hd
  have hm : (Fintype.card V:ℝ) ≤ W*c := by unfold W; exact_mod_cast hv
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hδ.le)
    (show 0 ≤ L by unfold L; positivity)
  change (Eᶜ.card:ℝ) ≤ δ * Fintype.card V * L + c/η * B at he
  rw [← mul_div_assoc,div_le_iff₀ hz,add_mul,div_mul_cancel₀ _ hz.ne']
  linarith only [hh,hu,he]

include hg in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.jetStage.dyadic (hs : G.jetStage k s X R H Q c N a η δ)
    (hj : j < Nat.sqrt (Nat.log 2 X)) (hN : 0 < N) (ha : N^a ≤ X)
    (hη : 0 < η) (hδ : 0 < δ) (S : E396Site → Finset (Fin c)) :
    ∃ D : Fin c → E396Site → G.JetCorrection,
      (∀ i z, (D i z).Valid X (G.rjExponent 3 k) N a) ∧
      e396MeshError H Q X j (G.jetKept k s H S g D) ≤
        δ*c + (1+c/η)*e396MeshError H Q X j (G.jetReady s H S g) := by
  let M := G.packetMesh H Q s X j S g hg
  let P := G.jetReady s H S g
  obtain ⟨d,E,hd,hE,h⟩ := M.keep hs hj hN ha hη hδ P
    (fun x u he => packetMesh_ok hg x u he)
  refine ⟨jetExtend N d,jetExtend_valid hN ha d hd,?_⟩
  apply e396MeshError_bound hη hδ E (E396JetVertex.card H X j S) hE
  exact M.drop_bound P _ E (fun i hi u _ he => jetExtend_kept hg d E h N i hi u he)
end
end

                    
section
open Filter Finset
open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MeshExpect (Q : Finset ℕ) (f : ℕ → ℝ) :
    (𝔼 q : Q, f q) = 𝔼 q ∈ Q, f q := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,sum_coe_sort,card_univ,Fintype.card_coe]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396MeshError_eq (H : ℕ → ℕ) (Q : Finset ℕ) (X j : ℕ) (P : E396Jump → Prop) :
    e396MeshError H Q X j P =
      𝔼 i ∈ e396_grid_nodes (X*2^j) (H X),
        𝔼 p ∈ Q, 𝔼 q ∈ Q, 𝔼 u : Fin 3, if ¬ P ⟨⟨X,j,i⟩,p,q,u⟩ then (1:ℝ) else 0 := by
  have hh : e396MeshError H Q X j P =
      𝔼 z ∈ (e396_grid_nodes (X*2^j) (H X)) ×ˢ (univ : Finset (E396MeshLabel Q)),
        if ¬ P (e396MeshJump X j z.1 z.2) then (1:ℝ) else 0 := by
    rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      card_product,card_univ,Nat.cast_mul]
    rfl
  rw [hh,expect_product]
  refine expect_congr rfl fun i _ => ?_
  unfold E396MeshLabel E396LiftLabel e396MeshJump
  simp only [← univ_product_univ,expect_product]
  rw [← e396MeshExpect Q]
  refine expect_congr rfl fun p _ => ?_
  rw [← e396MeshExpect Q]

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ} {n k c s X N a : ℕ}
    {G : E396Nil (Fin n)} {η δ : ℝ} (hQ : w.StableBand F H R Q) (hH : w.superScale H)
    {g : Fin c → E396Site → E396JetIdx G.w → ℝ} (hg : ∀ i z b, |g i z b| ≤ 1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Law.jetLoss {Ω : Type} (L : E396Law Ω) (X : ℕ) (P : Ω → Prop) :=
  L.avg X (fun e => if ¬ P e then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jetLoss_eq (X : ℕ) (P : E396Jump → Prop) :
    (hQ.jumps hH).jetLoss X P =
      𝔼 j ∈ range (Nat.sqrt (Nat.log 2 X)), e396MeshError H (Q X) X j P := by
  simp only [E396Law.jetLoss,hQ.jumps_avg hH,hH.sites_avg,e396MeshError_eq]

include hg in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_average
    (hs : G.jetStage k s X (R X) H (Q X) c N a η δ)
    (ht : 0 < Nat.sqrt (Nat.log 2 X)) (hN : 0 < N) (ha : N^a ≤ X)
    (hη : 0 < η) (hδ : 0 < δ) (S : E396Site → Finset (Fin c)) :
    ∃ D : Fin c → E396Site → G.JetCorrection,
      (∀ i z, z.j < Nat.sqrt (Nat.log 2 X) → (D i z).Valid X (G.rjExponent 3 k) N a) ∧
      (hQ.jumps hH).jetLoss X (G.jetKept k s H S g D) ≤
        δ*c + (1+c/η)*(hQ.jumps hH).jetLoss X (G.jetReady s H S g) := by
  have h (j : ℕ) (hj : j < Nat.sqrt (Nat.log 2 X)) := hs.dyadic hg hj hN ha hη hδ S
  let : Nonempty G.JetCorrection := ⟨G.jetDefault N⟩
  choose! d hd he using h
  refine ⟨fun i z => d z.j i z,fun i z hz => hd _ hz i z,?_⟩
  rw [hQ.jetLoss_eq hH,hQ.jetLoss_eq hH]
  let J := range (Nat.sqrt (Nat.log 2 X))
  have hJ : J.Nonempty := ⟨0,mem_range.mpr ht⟩
  rw [← expect_const hJ (δ*c:ℝ),mul_expect,← expect_add_distrib]
  exact expect_le_expect fun j hj => he j (mem_range.mp hj)
end
end

                   
section
open Finset
open scoped BigOperators

                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_sel_units (D : ℕ) := (range D).filter (fun a => Nat.Coprime a D)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_units_mem {a D : ℕ} :
    a ∈ e396_sel_units D ↔ a < D ∧ Nat.Coprime a D := by
  simp only [e396_sel_units,mem_filter,mem_range]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_units_card (D : ℕ) :
    (e396_sel_units D).card = D.totient := by
  unfold e396_sel_units Nat.totient
  congr 1
  ext a
  simp only [mem_filter,Nat.coprime_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_units_nonempty {D : ℕ} (hD : 0 < D) : (e396_sel_units D).Nonempty := by
  rw [← card_pos,e396_sel_units_card]
  exact Nat.totient_pos.mpr hD

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_sel_inv (D a : ℕ) : ℕ := ((a : ZMod D)⁻¹).val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_inv_lt {D : ℕ} (hD : 0 < D) (a : ℕ) : e396_sel_inv D a < D := by
  let : NeZero D := ⟨hD.ne'⟩
  exact ZMod.val_lt _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_inv_mul {a D : ℕ} (hD : 0 < D) (ha : Nat.Coprime a D) :
    e396_sel_inv D a * a ≡ 1 [MOD D] := by
  let : NeZero D := ⟨hD.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,e396_sel_inv,ZMod.natCast_zmod_val,Nat.cast_one]
  exact ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_mul_mem {D p a : ℕ} (hp : Nat.Coprime p D) (ha : a ∈ e396_sel_units D) :
    (p*a) % D ∈ e396_sel_units D := by
  obtain ⟨hl,hc⟩ := e396_sel_units_mem.mp ha
  apply e396_sel_units_mem.mpr
  refine ⟨Nat.mod_lt _ (Nat.zero_lt_of_lt hl),?_⟩
  rw [Nat.Coprime,← Nat.gcd_rec]
  exact (hp.mul_left hc).symm

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396SelUnit (M : ℕ) := Σ D : Fin (M+1), ↥(e396_sel_units D.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_card (M : ℕ) : Fintype.card (E396SelUnit M) ≤ (M+1)^2 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (M+1), (M+1) := by
      refine sum_le_sum fun d _ => ?_
      rw [Fintype.card_coe,e396_sel_units_card]
      exact (Nat.totient_le _).trans d.isLt.le
    _ = _ := by simp [sq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_nonempty {M : ℕ} (hM : 0 < M) : Nonempty (E396SelUnit M) :=
  ⟨⟨⟨1,by omega⟩,⟨0,e396_sel_units_mem.mpr ⟨show 0<1 by decide,Nat.coprime_one_right _⟩⟩⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_sel_fiber_perm (D p : ℕ) : Equiv.Perm ↥(e396_sel_units D) :=
  if hp : Nat.Coprime p D then
    Equiv.ofBijective (fun a => ⟨(p*a.val) % D,e396_sel_mul_mem hp a.property⟩)
      (Finite.injective_iff_bijective.mp (by
        intro a b hab
        have h : p*a.val ≡ p*b.val [MOD D] := congrArg Subtype.val hab
        exact Subtype.ext ((h.cancel_left_of_coprime hp.symm).eq_of_lt_of_lt
          (e396_sel_units_mem.mp a.property).1 (e396_sel_units_mem.mp b.property).1)))
  else Equiv.refl _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_sel_perm (M p : ℕ) : Equiv.Perm (E396SelUnit M) :=
  Equiv.sigmaCongrRight (fun d => e396_sel_fiber_perm d.val p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_perm_fst {M : ℕ} (p : ℕ) (u : E396SelUnit M) :
    (e396_sel_perm M p u).1 = u.1 := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_perm_snd {M p : ℕ} (u : E396SelUnit M) (hp : Nat.Coprime p u.1.val) :
    (e396_sel_perm M p u).2.val = (p*u.2.val) % u.1.val := by
  change (e396_sel_fiber_perm u.1.val p u.2).val = _
  rw [e396_sel_fiber_perm,dite_eq_left hp]
  rfl
end

                    
section
open Filter Finset Topology MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : Type} (L : E396Law Ω)

                                                                    
                                                                       
                                         
variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.jetLoss_small (P : ℕ → Ω → Prop)
    (h : ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ∀ᶠ s in atTop, ∀ᶠ x in (U : Filter Ω), P s x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ᶠ X in L.w.base, L.jetLoss X (P s) < ε := by
  have := L.probability
  let S (s : ℕ) := {U : Ultrafilter Ω | {x | ¬P s x} ∈ U}
  let f (s : ℕ) := (S s).indicator (fun _ => (1:ℝ))
  have hf (s) : Continuous (f s) :=
    (E396Law.isClopen_event {x | ¬ P s x}).continuous_indicator continuous_const
  have hb (s) : ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ‖f s U‖ ≤ 1 := by
    refine Eventually.of_forall fun U => ?_
    unfold f Set.indicator
    split <;> norm_num
  have ht : ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, Tendsto (fun s => f s U) atTop (𝓝 0) := by
    filter_upwards [h] with U hU
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU] with s hs
    have hu : U ∉ S s := fun hn => Ultrafilter.eventually_not.mp hn hs
    exact (Set.indicator_of_notMem hu _).symm
  have hh := tendsto_integral_of_dominated_convergence (μ:=L.μ) (F:=f)
    (f:=fun _ => (0:ℝ)) (fun _ => 1) (fun s => (hf s).aestronglyMeasurable)
    (integrable_const _) hb ht
  rw [integral_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with s hs
  have he (x : Ω) : f s (pure x) = if ¬ P s x then 1 else 0 := by
    simp only [f,S,Set.indicator,Set.mem_ofPred_eq,Ultrafilter.mem_pure]
  simpa only [jetLoss,he] using (L.tendsto_integral _ (hf s)).eventually (gt_mem_nhds hs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.jetLoss_zero (P : Ω → Prop)
    (h : Tendsto (fun X => L.jetLoss X P) L.w.base (𝓝 0)) :
    ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ∀ᶠ x in (U : Filter Ω), P x := by
  filter_upwards [L.ae_support] with U hu
  exact (L.support_avoid hu (fun x => ¬ P x) h).mono fun _ h => not_not.mp h

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.ae_jump_room
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] :
    ∀ᵐ (U : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ᶠ e in (U : Filter E396Jump),
      e.Room H ∧ (e.rev H).Room H := by
  filter_upwards [hQ.ae_jump_core hH,(hQ.jumps hH).ae_of_box _ (hQ.jump_room hH)] with U hc hh
  filter_upwards [hc,hh] with e h he
  exact he h
end
end

                  
section
open Filter Finset Topology MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : Type} (L : E396Law Ω) {X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.jetLoss_mono {P T : Ω → Prop} (ht : ∀ x ∈ L.box X, P x → T x) :
    L.jetLoss X T ≤ L.jetLoss X P := by
  apply L.avg_mono
  intro x hx
  by_cases hp : P x
  · simp only [hp,ht x hx hp,not_true_eq_false,ite_false,le_refl]
  simp only [hp,not_false_eq_true,ite_true]
  split <;> norm_num

variable [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]

variable {n c k : ℕ} {G : E396Nil (Fin n)} {w : E396Window}
    {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hH : w.superScale H) (hslow : w.slowScale H)
    {S : E396Site → Finset (Fin c)} {g : Fin c → E396Site → E396JetIdx G.w → ℝ}
    (ho : Monotone G.w) (hw : ∀ i, G.w i ≤ k) (hg : ∀ i z b, |g i z b| ≤ 1)
    (hgood : ∀ᵐ (U : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ᶠ s in atTop,
      ∀ᶠ e in (U : Filter E396Jump), G.jetGood s H S g e)

include hgood in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_ready {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ᶠ X in w.base, (hQ.jumps hH).jetLoss X (G.jetReady s H S g) < ε := by
  apply (hQ.jumps hH).jetLoss_small _ _ hε
  filter_upwards [hQ.ae_jump_room hH,hgood] with U hr hu
  filter_upwards [hu] with s hs
  filter_upwards [hr,hs] with e h he
  exact ⟨h.1,h.2,he⟩

include hgood hslow ho hw hg in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jet_approx (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in w.base, ∃ D : Fin c → E396Site → G.JetCorrection,
      (∀ i z, z.j < Nat.sqrt (Nat.log 2 X) →
        (D i z).Valid X (G.rjExponent 3 k) (b+1).factorial (b+1)) ∧
      (hQ.jumps hH).jetLoss X (G.jetKept k b H S g D) < ε := by
  let δ := (ε/2)/((c:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,hstage⟩ := hQ.jet_stage hH hslow hδ
  have hh : δ*c < ε/2 := calc
    _ < δ*((c:ℝ)+1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = _ := div_mul_cancel₀ _ (by positivity)
  have h₀ : 0 < 1+(c:ℝ)/η := by positivity
  obtain ⟨s,hs,hb⟩ := ((hQ.jet_ready hH hgood
    (by positivity : 0 < (ε/2)/(1+(c:ℝ)/η))).and (eventually_ge_atTop b)).exists
  filter_upwards [hs,hstage G ho hw s c (b+1).factorial (b+1)
      (Nat.factorial_pos _) (Nat.succ_pos _),
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0),
    w.cofinal (eventually_ge_atTop ((b+1).factorial^(b+1)))]
    with X hl hx ht hX
  obtain ⟨D,hd,he⟩ := hQ.jet_average hH hg hx ht (Nat.factorial_pos _) hX hη hδ S
  refine ⟨D,hd,lt_of_le_of_lt (le_trans ?_ he) ?_⟩
  · apply (hQ.jumps hH).jetLoss_mono
    exact fun _ _ h i hi r hr l hl => h i hi r hr l (hl.trans hb)
  have h₁ := (lt_div_iff₀ h₀).mp hl
  rw [mul_comm] at h₁
  exact (add_lt_add hh h₁).trans_eq (add_halves _)
end
end
