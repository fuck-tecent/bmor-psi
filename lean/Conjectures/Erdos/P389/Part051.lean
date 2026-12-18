import Conjectures.Erdos.P389.Part050


                  
section
open Filter Finset Topology
noncomputable section

variable {n m k l : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {w : E396Window}
    {V : Ultrafilter E396Jump}
    {g g' : E396Site → E396JetIdx G.w → ℝ} {A B : E396Site → G.JetCorrection}
    {a : E396Jump → ℕ} {y : E396Jump → ℝ}
    (s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H))
    (r : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H))

                                                                  
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.slide_transfer (hH : w.superScale H) (hw : ∀ i, G.w i ≤ k)
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (hX : Tendsto (fun e => e.x.X) (V : Filter E396Jump) w.base)
    (hi : ∀ᶠ e in (V : Filter E396Jump), e.x.i < e.x.width H)
    (hr : ∀ᶠ e in (V : Filter E396Jump), e.Room H)
    (hv : ∀ N b : ℕ, 0 < N → ∀ᶠ x in (V.map E396Jump.x : Filter E396Site),
      (A x).Valid x.X m N b)
    (hv' : ∀ N b : ℕ, 0 < N → ∀ᶠ x in (V.map (E396Jump.y H) : Filter E396Site),
      (B x).Valid x.X m N b)
    (hg : G.Strong (V.map (E396Jump.y H)) (E396Site.len H) (G.rjSite H g'))
    (he : ∀ᶠ e in (V : Filter E396Jump),
      (A e.x).Along (B (e.y H)) k l H e (g e.x) (g' (e.y H)))
    (ha : ∀ᶠ e in (V : Filter E396Jump), a e ∈ e396_sel_units (A e.x).period)
    (hy : ∀ᶠ e in (V : Filter E396Jump), y e ∈ e.x.cell H) (j j' : ℕ) :
    Tendsto (fun e => e396_profileDist (A e.x).period
      ((A e.x).slide H (g e.x) e.x (y e) ((e.p*a e) % (A e.x).period) j)
      ((B (e.y H)).slide H (g' (e.y H)) (e.y H) (y e + (Real.log e.q-Real.log e.p))
        ((e.q*a e) % (B (e.y H)).period) j')) (V : Filter E396Jump)
      (𝓝 (E396Distance V (E396Jump.len H)
        (s.read (G.trial (E396Site.len H) (G.rjSite H g) j))
        (r.read (G.trial (E396Site.len H) (G.rjSite H g') j')))) := by
  have hf : ∀ᶠ e in (V : Filter E396Jump), e.x.start H+s.q e = e.p*e.first H := by
    filter_upwards [s.prime] with e h
    rw [hp] at h
    rw [hq]
    exact (e.first_left H h.pos).symm
  have hf' : ∀ᶠ e in (V : Filter E396Jump), (e.y H).start H+r.q e = e.q*e.first H := by
    filter_upwards [r.prime] with e h
    rw [hp'] at h
    rw [hq']
    exact (e.first_right H h.pos).symm
  have hpos : ∀ᶠ e in (V : Filter E396Jump), 0 < e.q := by
    filter_upwards [r.prime] with e h
    rw [hp'] at h
    exact h.pos
  have hin : ∀ᶠ e in (V : Filter E396Jump), e.left H+e.p*e.len H ≤ e.x.len H := by
    filter_upwards [s.inside] with e h
    rwa [hπ,hp,hq] at h
  have hlen : ∀ᶠ e in (V : Filter E396Jump), e.x.len H ≤ H e.x.X ^ 2 := by
    filter_upwards [hi,hX.eventually (hH.tendsto.eventually_ge_atTop 3),hX.eventually hH.2]
      with e hi hh hx
    have hc := (Nat.pow_le_pow_right (by omega : 0 < H e.x.X) (by decide : 2 ≤ 4)).trans hx
    exact (e.x.len_bounds H hh hc (mem_range.mpr hi)).2
  obtain ⟨u,b,hu,hb,ht⟩ := s.slide_jump hH hπ hp hq hX hi hy hpos
  let y' := fun e => y e + (Real.log e.q-Real.log e.p)
  have ht' : ∀ᶠ e in (V : Filter E396Jump), 0 < b e ∧ ∀ t : ℝ,
      e396_slide (y' e) ((e.y H).T H) t = e.q*((e.first H:ℝ)+e.len H*(u e+b e*t)) :=
    ht.mono fun _ h => ⟨h.1,fun t => (h.2 t).2⟩
  have ha' : ∀ᶠ e in (V : Filter E396Jump), a e ∈ e396_sel_units (B (e.y H)).period := by
    filter_upwards [ha,he] with e ha he
    rwa [← he.1]
  obtain ⟨T,ε,γ,hT,hε,hγ,hstep⟩ :=
    E396Nil.JetCorrection.edge_track (A:=fun e => A e.x) (B:=fun e => B (e.y H))
      (x:=fun e => g e.x) (y:=fun e => g' (e.y H)) hw hr hin hlen he
  let F := fun e : E396Jump =>
    (A e.x).reSlide H (g e.x) e.x (y e) e.p (e.first H) (a e) j
  have hF : G.MixedModel V (E396Jump.len H) (r.path (G.rjSite H g'))
      (fun e => (B (e.y H)).slideH H (g' (e.y H)) (e.y H) (y' e))
      (fun e => (B (e.y H)).edgeV e.q (e.first H))
      (s.read (G.trial (E396Site.len H) (G.rjSite H g) j)) F := by
    apply (s.slide_model hπ hp hf hv ha g y j).track hT hε hγ hu hb
    · filter_upwards [s.rjSite_path g hπ hp hf,r.rjSite_path g' hπ' hp' hf',hstep]
        with e hs hr hstep i
      rw [hs,hr]
      simpa only [E396Nil.JetCorrection.diagonal] using hstep i i
    filter_upwards [ht,hstep] with e ht hstep t i
    simp only [E396Nil.JetCorrection.slideH,E396Nil.JetCorrection.edgeV,y',
      (ht.2 t).1,(ht.2 t).2]
    exact hstep (e.len H*(u e+b e*t)) i
  have h := r.slide_average hπ' hp' hf' hv' ha' hg hb ht' hF j'
  refine h.congr' ?_
  filter_upwards [ha,he] with e ha he
  unfold F E396Nil.JetCorrection.reSlide
  rw [← he.1]
  exact (e396EdgeShift_dist ha (e.first H) _ _).symm
end
end

                    
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.synthMean {w : E396Window} (H : ℕ → ℕ) (V : w.A)
    (z : E396Site → ℕ → ℝ) (x : E396Site) : ℝ :=
  𝔼 k ∈ range (x.len H), if x.start H + k ∈ Ico x.X (e396_B x.X) then
    x.ratio H (x.start H + k) * (V.val x.X (↑(x.start H + k)) * z x k) else 0

variable {w : E396Window} {H : ℕ → ℕ} {x : E396Site} {V : w.A} {z : E396Site → ℕ → ℝ}
    {C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.synthMean_error (h : x.CorrBounds H) (hC : 0 ≤ C)
    (hv : ∀ X n,|V.val X n| ≤ C) (hz : E396UnitBound z) :
    |x.synthMean H V z - (𝔼 k ∈ range (x.len H), E396Site.word H V 0 x k * z x k)| ≤
      (4/(H x.X:ℝ) + (if ¬ x.core H then 1 else 0)) * C := by
  rw [synthMean,← expect_sub_distrib]
  have hb : 0 ≤ (if ¬ x.core H then (1:ℝ) else 0) := by split <;> norm_num
  apply e396_plot_expect_bound (by positivity)
  intro k hk
  have hc : |V.val x.X (↑(x.start H+k)) * z x k| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz x k)).trans (hv _ _)
  have he : E396Site.word H V 0 x k = V.val x.X (↑(x.start H+k)) := by
    simp only [word,Nat.cast_add,sub_zero]
  rw [he]
  split
  · rw [← sub_one_mul,abs_mul]
    have hn : x.start H + k ∈ Ico (x.start H) (x.stop H) := by
      rw [← h.start_len]
      exact mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩
    exact mul_le_mul ((h.ratio_close hn).trans (le_add_of_nonneg_right hb)) hc
      (abs_nonneg _) (by positivity)
  next hn =>
    have h' : ¬ x.core H := fun hx => hn (h.support hx hk)
    rw [zero_sub,abs_neg,ite_eq_left h']
    exact hc.trans (le_mul_of_one_le_left hC (le_add_of_nonneg_left (by positivity)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.CorrBounds.synthMean_sum (h : x.CorrBounds H) (V : w.A)
    (z : E396Site → ℕ → ℝ) :
    Real.log 2 * (x.mass H * x.synthMean H V z) =
      (Nat.sqrt (Nat.log 2 x.X):ℝ)⁻¹ * ∑ n ∈ Ico x.X (e396_B x.X),
        (n:ℝ)⁻¹ * (V.val x.X n * (if n ∈ Ico (x.start H) (x.stop H) then
          x.pitch H / x.T H * z x (n-x.start H) else 0)) := by
  have hl : (x.len H:ℝ) ≠ 0 := by exact_mod_cast h.len_pos.ne'
  rw [synthMean,expect_eq_sum_div_card,card_range]
  simp only [sum_div,mul_sum,mul_ite,mul_zero,← sum_filter]
  refine sum_bij' (fun k _ => x.start H+k) (fun n _ => n-x.start H) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk,he⟩ := mem_filter.mp hk
    rw [← h.start_len]
    exact mem_filter.mpr ⟨he,mem_Ico.mpr
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp hk) _⟩⟩
  · intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    rw [← h.start_len,mem_Ico] at ht
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le ht.1]⟩
  · exact fun _ _ => Nat.add_sub_cancel_left _ _
  · exact fun _ hn => Nat.add_sub_of_le (mem_Ico.mp (mem_filter.mp hn).2).1
  intro k _
  rw [Nat.add_sub_cancel_left]
  have hp : x.pitch H = Real.log 2 / (x.width H:ℝ) := rfl
  rw [hp,ratio,mass]
  rw [div_eq_mul_inv (x.len H:ℝ)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
end
end

                    
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.idealMean {w : E396Window} (H : ℕ → ℕ) (V : w.A)
    (z : E396Site → ℕ → ℝ) (x : E396Site) : ℝ :=
  𝔼 k ∈ range (x.len H), E396Site.word H V 0 x k * z x k

variable {w : E396Window} {H : ℕ → ℕ} {V : w.A} {z : E396Site → ℕ → ℝ} {C : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthMean_bound (hH : w.superScale H) (hC : 0 ≤ C)
    (hv : ∀ X n,|V.val X n| ≤ C) (hz : E396UnitBound z) :
    ∀ᶠ X in w.base,
      |hH.sites.avg X (E396Site.synthMean H V z) - hH.sites.avg X (E396Site.idealMean H V z)| ≤
        (4/(H X:ℝ) + hH.sites.avg X (fun x => if ¬ x.core H then 1 else 0)) * C := by
  filter_upwards [hH.corr_bounds,hH.sites_total] with X hc ht
  let e := fun x : E396Site => if ¬ x.core H then (1:ℝ) else 0
  let a := 4/(H X:ℝ)
  rw [E396Law.avg,E396Law.avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (∑ x ∈ E396Site.box H X, x.mass H * ((a+e x)*C)) =
      (a + hH.sites.avg X e) * C := by
    change _ = (a + ∑ x ∈ E396Site.box H X, x.mass H * e x) * C
    simp only [← mul_assoc,mul_add,sum_add_distrib,← sum_mul,ht,one_mul]
  refine le_trans (sum_le_sum ?_) he.le
  intro x hx
  have hx' : x.X = X := ((E396Site.mem_box H X x).mp hx).1
  have hh := (hc x hx).synthMean_error hC hv hz
  rw [hx'] at hh
  change |x.mass H * _ - x.mass H * _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (by unfold E396Site.mass; positivity : 0 ≤ x.mass H)]
  exact mul_le_mul_of_nonneg_left hh (by unfold E396Site.mass; positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthMean_limit
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) (hC : 0 ≤ C)
    (hv : ∀ X n,|V.val X n| ≤ C) (hz : E396UnitBound z) :
    Tendsto (fun X => hH.sites.avg X (E396Site.synthMean H V z)) w.base
      (𝓝 (∫ U,E396Inner U (E396Site.len H) (E396Site.word H V 0) z ∂hH.sites.μ)) := by
  let b := E396Site.synthMean H V z
  let a := E396Site.idealMean H V z
  have h : Tendsto (fun X => hH.sites.avg X a) w.base
      (𝓝 (∫ U,E396Inner U (E396Site.len H) (E396Site.word H V 0) z ∂hH.sites.μ)) := by
    apply hH.sites.tendsto_integral_limUnder a (C:=C)
    intro x
    refine e396_plot_expect_bound hC ?_
    intro k _
    rw [abs_mul,E396Site.word,sub_zero]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz x k)).trans (hv _ _)
  have he := ((hH.sites_small 4).add hH.sites_core_loss).mul_const C
  rw [add_zero,zero_mul] at he
  have ht : Tendsto (fun X => hH.sites.avg X b - hH.sites.avg X a) w.base (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hH.synthMean_bound hC hv hz) he
  simpa only [sub_add_cancel,zero_add] using ht.add h
end
end

                  
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {x : E396Site} {V : w.A} {z : E396Site → ℕ → ℝ}
    {X : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_synth_rescale (h : 0 < lowDigitHarm X (e396_B X)) (f : ℕ → ℝ) :
    lowDigitHarm X (e396_B X) / (Nat.sqrt (Nat.log 2 X):ℝ) * lowDigitRAvg X (e396_B X) f =
      (Nat.sqrt (Nat.log 2 X):ℝ)⁻¹ * ∑ n ∈ Ico X (e396_B X), (n:ℝ)⁻¹ * f n := by
  unfold lowDigitRAvg lowDigitWeightAB
  simp only [div_mul_eq_mul_div,← sum_div]
  field_simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_scaled (hH : w.superScale H) (V : w.A)
    (hz : E396UnitBound z) :
    ∀ᶠ X in w.base, Real.log 2 * hH.sites.avg X (E396Site.synthMean H V z) =
      lowDigitHarm X (e396_B X) / (Nat.sqrt (Nat.log 2 X):ℝ) *
        lowDigitRAvg X (e396_B X) (fun n => (V * w.synthesize H z : w.A).val X n) := by
  filter_upwards [hH.corr_bounds,hH.synthesize_eq hz,
    w.cofinal (e396_B_long.eventually (eventually_gt_atTop 0))] with X hc hs ht
  rw [e396_synth_rescale (X:=X) ht,E396Law.avg,mul_sum]
  have he (n : ℕ) : (V*w.synthesize H z : w.A).val X n = V.val X n * E396Site.synth H z X n := by
    change V.val X n * (w.synthesize H z).val X n = _
    rw [hs]
  simp only [he,E396Site.synth,mul_sum]
  rw [sum_comm (s:=Ico X (e396_B X))]
  apply sum_congr rfl
  intro x hx
  have hh := (hc x hx).synthMean_sum V z
  have hx' : x.X = X := ((E396Site.mem_box H X x).mp hx).1
  rw [hx'] at hh
  rw [mul_sum] at hh
  exact hh
end
end

                   
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {V F : w.A} {z : E396Site → ℕ → ℝ}
    {C : ℝ} {d u : ℕ}

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_corr_of_bound (hH : w.superScale H)
    (hw : w.harmonic e396_B) (hC : 0 ≤ C)
    (hv : ∀ X n,|V.val X n| ≤ C) (hz : E396UnitBound z) :
    w.E (V*w.synthesize H z) =
      ∫ U,E396Inner U (E396Site.len H) (E396Site.word H V 0) z ∂hH.sites.μ := by
  have hh := (e396_mesh_harm_ratio.mono_left w.cofinal).mul (hw.limit (V*w.synthesize H z))
  have ht := (hH.synthMean_limit hC hv hz).const_mul (Real.log 2)
  apply mul_left_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  exact tendsto_nhds_unique hh (ht.congr' (hH.synthesize_scaled V hz))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_corr (hH : w.superScale H)
    (hw : w.harmonic e396_B) (hv : ∀ X n,|V.val X n| ≤ 1) (hz : E396UnitBound z) :
    w.E (V*w.synthesize H z) =
      ∫ U,E396Inner U (E396Site.len H) (E396Site.word H V 0) z ∂hH.sites.μ :=
  hH.synthesize_corr_of_bound hw zero_le_one hv hz

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.synthesize_corr (hF : w.SuperProjection d u H F)
    (hw : w.harmonic e396_B) (hz : E396UnitBound z) :
    w.E ((F-w.E (w.Y u) • (1:w.A))*w.synthesize H z) =
      ∫ U,E396Inner U (E396Site.len H) (E396Site.word H F (w.E (w.Y u))) z ∂hF.scale.sites.μ := by
  let V := F-w.E (w.Y u) • (1:w.A)
  have he (X n) : V.val X n = F.val X n - w.E (w.Y u) := by simp [V]
  have hv (X n) : |V.val X n| ≤ 1 := by
    rw [he]
    exact mesh_abs_unit (mesh_val_unit hF.unit _ _) (w.mesh_mean_unit u)
  have hw' : E396Site.word H V 0 = E396Site.word H F (w.E (w.Y u)) := by
    funext x n
    rw [E396Site.word,he,sub_zero,E396Site.word]
  exact (hF.scale.synthesize_corr hw hv hz).trans (by rw [hw'])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.synthesize_positive (hF : w.SuperProjection d u H F)
    (hw : w.harmonic e396_B) (hz : E396UnitBound z)
    (hn : ∀ᵐ U ∂hF.scale.sites.μ, 0 ≤ E396Inner U (E396Site.len H)
      (E396Site.word H F (w.E (w.Y u))) z)
    (hp : ¬ ∀ᵐ U ∂hF.scale.sites.μ, E396Inner U (E396Site.len H)
      (E396Site.word H F (w.E (w.Y u))) z = 0) :
    0 < w.E ((F-w.E (w.Y u) • (1:w.A))*w.synthesize H z) := by
  have := hF.scale.sites.probability
  rw [hF.synthesize_corr hw hz]
  have hi := (hF.word_unit.continuous_inner (E396Site.len H) hz).integrable_of_hasCompactSupport
    (μ:=hF.scale.sites.μ) (HasCompactSupport.of_compactSpace _)
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn)
    (fun h => hp ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm))
end
end

                      
section
open Finset Filter Function Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d u : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {U : Ultrafilter E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.inner_mean (P : E396Mesh.Field H)
    (hf : E396Bound U (E396Site.len H) f) {A : Finset (Fin P.c)}
    (ha : ∀ᶠ x in (U : Filter E396Site), P.S x = A) :
    E396Inner U (E396Site.len H) f P.mean =
      (∑ i ∈ A, E396Inner U (E396Site.len H) f (P.z i)) / (P.c:ℝ) := by
  apply Tendsto.limUnder_eq
  refine ((tendsto_finsetSum A fun i _ => E396Inner.tendsto hf
    ((P.unit i).bound _ _)).div_const (P.c:ℝ)).congr' ?_
  filter_upwards [ha] with x hx
  simp only [mean,hx,← mul_div_assoc,mul_sum,expect_eq_sum_div_card]
  rw [← sum_div,← sum_div,sum_comm]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.Has.mean_nonneg (h : P.Has d f U) (hf : E396UnitBound f) :
    0 ≤ E396Inner U (E396Site.len H) f P.mean ∧
      (E396Inner U (E396Site.len H) f P.mean = 0 →
        ∀ᶠ x in (U : Filter E396Site), P.S x = ∅) := by
  obtain ⟨A,ha,hp⟩ := h
  have he (i) (hi : i ∈ A) : 0 < E396Inner U (E396Site.len H) f (P.z i) := by
    rw [(hp.project i hi).energy (hf.bound _ _)]
    exact P.pos.trans (hp.large i hi)
  rw [P.inner_mean (hf.bound U _) ha]
  refine ⟨div_nonneg (sum_nonneg fun i hi => (he i hi).le) (by positivity),?_⟩
  intro hh
  have hc : (0:ℝ) < P.c := by exact_mod_cast P.card
  have h0 : A = ∅ := by
    by_contra hn
    exact (div_pos (sum_pos he (nonempty_iff_ne_empty.mpr hn)) hc).ne' hh
  rwa [← h0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.mean_positive
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hF : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hc : E396Mesh.Choice hF.scale hQ d (E396Site.word H F (w.E (w.Y u))) v P) :
    0 < w.E ((F-w.E (w.Y u) • (1:w.A))*w.synthesize H P.mean) := by
  have ht := hc.packets.mono fun _ h => h.mean_nonneg hc.unit
  apply hF.synthesize_positive hw P.mean_unit (ht.mono fun _ h => h.1)
  intro he
  exact hc.active ((ht.and he).mono fun _ h => h.1.2 h.2)
end
end

                 
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {α : Type} {d : ℕ} {u z : α → ℕ → ℝ} {N : α → ℕ} {U : Ultrafilter α}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.inner_support_zero
    [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)] (L : E396Law α) (hU : U ∈ L.μ.support)
    (hu : E396UnitBound u) (hz : E396UnitBound z)
    (h : (∫ V, |E396Inner V N u z| ∂L.μ) = 0) : E396Inner U N u z = 0 := by
  have hc := (hu.continuous_inner N hz).abs
  have := L.probability
  have hi : Integrable (fun V => |E396Inner V N u z|) L.μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp h
  have hs : L.μ.support ⊆ {V | |E396Inner V N u z| = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) he
  exact abs_eq_zero.mp (hs hU)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.LocalModels.orth_trials (hm : E396Nil.LocalModels d U N z)
    (hu : E396UnitBound u) (hz : E396UnitBound z)
    (hh : ∀ c : E396Nil.Candidate α d, ∀ j, E396Inner U N u (c.group.trial N c.path j) = 0) :
    E396Inner U N u z = 0 := by
  rw [E396Inner.comm]
  refine E396Inner.zero_of_approx (hz.bound U N) (hu.bound U N) ?_
  intro ε hε
  obtain ⟨c,j,hj⟩ := hm.trial hz hε
  exact ⟨_,(c.group.trial_unit N c.path j).bound U N,
    (E396Inner.comm _ _ _ _).trans (hh c j),hj⟩

end
noncomputable section
variable {d : ℕ} {u z : E396Site → ℕ → ℝ} {N : E396Site → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Model.inner_sign (M : E396Nil.Model d) (p : E396Site → M.Path)
    (hu : E396UnitBound u) (hz : E396UnitBound z)
    (h : ∀ X n, n < N X → z X n = M.eval (p X) n) :
    ∃ σ : E396Site → ℝ, (∀ x, |σ x| ≤ 1) ∧
      ∀ U, E396Inner U N u (M.siteRead p σ) = |E396Inner U N u z| := by
  let c (x : E396Site) := 𝔼 n ∈ range (N x), u x n * z x n
  let σ (x : E396Site) := e396_real_sign (c x)
  have hs (x) : |σ x| ≤ 1 := (e396_real_sign_abs _).le
  refine ⟨σ,hs,?_⟩
  intro U
  have hb := M.siteRead_unit p hs
  refine tendsto_nhds_unique (E396Inner.tendsto (hu.bound U N) (hb.bound U N)) ?_
  refine (E396Inner.tendsto (hu.bound U N) (hz.bound U N)).abs.congr'
    (Eventually.of_forall fun x => ?_)
  change |c x| = 𝔼 n ∈ range (N x), u x n * M.siteRead p σ x n
  rw [← e396_real_sign_mul]
  change σ x * (𝔼 n ∈ range (N x), u x n * z x n) = _
  rw [Finset.mul_expect]
  refine expect_congr rfl fun n hn => ?_
  rw [h x n (mem_range.mp hn),siteRead]
  ring

end
end

                 
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mem_tests_of_unit_orth {R : (ℕ → ℕ) → Prop} {x : w.A}
    {C : ℝ} (hC : 0 < C) (hx : ∀ X n, |x.val X n| ≤ C)
    (h : ∀ u : w.A, (∀ X n, |u.val X n| ≤ 1) →
      (∀ v ∈ w.tests d R, w.E (u*v) = 0) → w.E (u*x) = 0) :
    x ∈ w.tests d R := by
  let V := C⁻¹ • x
  have hv (X n) : |V.val X n| ≤ 1 := by
    change |C⁻¹ * x.val X n| ≤ 1
    rw [abs_mul,abs_inv,abs_of_pos hC,inv_mul_le_iff₀ hC,mul_one]
    exact hx _ _
  obtain ⟨g,hg,hgu,ho⟩ := E396Window.test_project_signed (ν:=1) (d:=d) (R:=R)
    (V:=V) hv (by simp)
  let u := (2:ℝ)⁻¹ • (V-g)
  have bu (X n) : |u.val X n| ≤ 1 := by
    change |(2:ℝ)⁻¹ * (V.val X n - g.val X n)| ≤ 1
    rw [abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (abs_sub _ _).trans (by linarith only [hv X n,hgu X n])
  have hu (v) (hv : v ∈ w.tests d R) : w.E (u*v) = 0 := by
    unfold u
    rw [smul_mul_assoc,map_smul,ho v hv,smul_zero]
  have hz : w.E ((V-g)*x) = 0 := by
    have := h u bu hu
    unfold u at this
    rw [smul_mul_assoc,map_smul,smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have he : w.E ((V-g)^2) = 0 := by
    rw [sq,mul_sub,map_sub,ho g hg,sub_zero]
    change w.E ((V-g) * (C⁻¹ • x)) = 0
    rw [mul_smul_comm,map_smul,hz,smul_zero]
  have hm : V ∈ w.tests d R := by
    apply w.test_closed _ (w.duals_bdd d R) V ⟨1,hv⟩
    exact fun _ hε => ⟨g,hg,he.trans_lt hε⟩
  simpa only [V,smul_smul,mul_inv_cancel₀ hC.ne',one_smul] using (w.tests d R).smul_mem hm C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_orth
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) (hw : w.harmonic e396_B)
    (hd : 2 ≤ d) {u : w.A} (bu : ∀ X n, |u.val X n| ≤ 1)
    (hu : ∀ v ∈ w.tests d w.superScale, w.E (u*v) = 0)
    (hcorr : ∀ z, E396UnitBound z → w.E (u*w.synthesize H z) =
      ∫ U, E396Inner U (E396Site.len H) (E396Site.word H u 0) z ∂hH.sites.μ)
    {z : E396Site → ℕ → ℝ} (hz : E396UnitBound z)
    (hm : ∀ᵐ U ∂hH.sites.μ, E396Nil.LocalModels d U (E396Site.len H) z) :
    w.E (u*w.synthesize H z) = 0 := by
  let : NeZero d := ⟨by omega⟩
  let f := E396Site.word H u 0
  let N := E396Site.len H
  have hf : E396UnitBound f := fun x n => by
    unfold f E396Site.word
    rw [sub_zero]
    exact bu _ _
  rw [hcorr z hz]
  apply integral_eq_zero_of_ae
  filter_upwards [hH.sites.ae_support,hm] with U hU h
  refine h.orth_trials hf hz fun c j => ?_
  have hj := c.group.trial_unit N c.path j
  apply hH.sites.inner_support_zero hU hf hj
  obtain ⟨M,p,hp⟩ := c.model_trial N j hd
  obtain ⟨σ,hs,he⟩ := M.inner_sign p hf hj hp
  have ht := hH.synth_trim_orth hw e396_B_long hu M p σ hs
  rw [hcorr _ (E396Site.trim_unit (M.siteRead_unit p hs) H)] at ht
  refine (integral_congr_ae ?_).trans ht
  filter_upwards [hH.ae_trim_inner hf (M.siteRead_unit p hs)] with V hv
  exact (he V).symm.trans hv.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_test_of_corr
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) (hw : w.harmonic e396_B)
    (hd : 2 ≤ d) {z : E396Site → ℕ → ℝ} (hz : E396UnitBound z)
    (hm : ∀ᵐ U ∂hH.sites.μ, E396Nil.LocalModels d U (E396Site.len H) z)
    (hcorr : ∀ (u : w.A), (∀ X n, |u.val X n| ≤ 1) → ∀ v, E396UnitBound v →
      w.E (u*w.synthesize H v) =
        ∫ U, E396Inner U (E396Site.len H) (E396Site.word H u 0) v ∂hH.sites.μ) :
    w.synthesize H z ∈ w.tests d w.superScale :=
  E396Window.mem_tests_of_unit_orth (by norm_num : (0:ℝ) < 10) (w.synthesize_bound H z)
    (fun u bu hu => hH.synthesize_orth hw hd bu hu (hcorr u bu) hz hm)

end
end

              
section
open Function Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ} {P : E396Mesh.Field H}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.mask_models
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P) (i : Fin P.c) :
    ∀ᵐ U ∂hH.sites.μ, E396Nil.LocalModels d U (E396Site.len H) (P.mask i) := by
  filter_upwards [hc.packets] with U h
  obtain ⟨A,hA,hp⟩ := h
  intro ε hε
  by_cases hi : i ∈ A
  · obtain ⟨k,hk,he⟩ := (hp.project i hi).approx ε hε
    refine ⟨_,inferInstance,inferInstance,P.G,_,k,hc.weight,hp.strong i hi,hp.seq i hi,hk,?_⟩
    refine lt_of_eq_of_lt ?_ he
    unfold E396Distance E396Inner
    apply Tendsto.limUnder_eq
    refine (E396Distance.tendsto ((P.unit i).bound U (E396Site.len H)) hk.bound).congr' ?_
    filter_upwards [hA] with x hx
    simp [E396Mesh.Field.mask,hx,hi,sq]
  · have hs : E396Nil.empty.Strong U (E396Site.len H) (fun _ _ => 0) := by
      intro r χ hχ
      obtain ⟨j,_⟩ := hχ.slope
      exact Empty.elim j
    refine ⟨_,inferInstance,inferInstance,E396Nil.empty,_,0,fun j => Empty.elim j,hs,
      fun _ => E396Nil.empty.seq_const 0,E396Nil.Sees.zero,?_⟩
    refine lt_of_eq_of_lt ?_ hε
    unfold E396Distance E396Inner
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA] with x hx
    simp [E396Mesh.Field.mask,hx,hi]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.synth_mean (P : E396Mesh.Field H) (X n : ℕ) :
    E396Site.synth H P.mean X n =
      (P.c:ℝ)⁻¹ * ∑ i, E396Site.synth H (P.mask i) X n := by
  unfold E396Site.synth
  rw [sum_comm (s:=univ) (t:=E396Site.box H X),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hn : n ∈ Ico (x.start H) (x.stop H)
  · simp only [ite_eq_left hn,P.mean_eq,← mul_sum]
    ring
  simp [hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.synthesize_mean (P : E396Mesh.Field H) (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ n : ℕ, (w.synthesize H P.mean).val X n =
      ((P.c:ℝ)⁻¹ • (∑ i, w.synthesize H (P.mask i))).val X n := by
  filter_upwards [hH.synthesize_eq P.mean_unit,
    eventually_all.mpr (fun i => hH.synthesize_eq (P.mask_unit i))] with X he hs n
  rw [he,P.synth_mean]
  change _ = (P.c:ℝ)⁻¹ * w.ev X n (∑ i, w.synthesize H (P.mask i))
  rw [map_sum]
  exact congrArg ((P.c:ℝ)⁻¹ * ·) (sum_congr rfl fun i _ => (hs i n).symm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.mean_mem_of_mask (P : E396Mesh.Field H) (hH : w.superScale H)
    (hw : w.harmonic e396_B) (hm : ∀ i, w.synthesize H (P.mask i) ∈ w.tests d w.superScale) :
    w.synthesize H P.mean ∈ w.tests d w.superScale := by
  let a := (P.c:ℝ)⁻¹ • (∑ i, w.synthesize H (P.mask i))
  have ha : a ∈ w.tests d w.superScale := (w.tests d w.superScale).smul_mem
    ((w.tests d w.superScale).sum_mem fun i _ => hm i) _
  have he : w.E ((w.synthesize H P.mean - a)^2) = 0 := by
    refine tendsto_nhds_unique (hw.limit _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [P.synthesize_mean hH] with X hx
    refine Eq.symm (sum_eq_zero fun n _ => ?_)
    change lowDigitWeightAB X (e396_B X) n *
      (((w.synthesize H P.mean).val X n - a.val X n)^2) = 0
    rw [show (w.synthesize H P.mean).val X n = a.val X n from hx n]
    ring
  apply w.test_closed _ (w.duals_bdd d w.superScale) _ ⟨10,w.synthesize_bound H P.mean⟩
  exact fun _ hε => ⟨a,ha,he.trans_lt hε⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.synthesize_mem
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)] (hH : w.superScale H) (hw : w.harmonic e396_B)
    (hd : 2 ≤ d) {z : E396Site → ℕ → ℝ} (hz : E396UnitBound z)
    (hm : ∀ᵐ U ∂hH.sites.μ, E396Nil.LocalModels d U (E396Site.len H) z) :
    w.synthesize H z ∈ w.tests d w.superScale :=
  hH.synthesize_test_of_corr hw hd hz hm
    (fun _ hu _ hv => hH.synthesize_corr hw hu hv)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.mean_mem
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (hw : w.harmonic e396_B) (hd : 2 ≤ d) :
    w.synthesize H P.mean ∈ w.tests d w.superScale :=
  P.mean_mem_of_mask hH hw
    (fun i => hH.synthesize_mem hw hd (P.mask_unit i) (hc.mask_models i))

end
end

                  
section
open Filter Finset Topology
noncomputable section

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} (B : E396Mesh.Frame P)

                                                                     
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.CloseJump (d : ℕ) (e : E396Jump) (i j : Fin P.c) (ε : ℝ) : Prop :=
  B.D i e.x = B.D j (e.y H) ∧ Nat.Coprime (e.p*e.q) (B.D i e.x) ∧
  ∀ b c : Fin (e.x.X^P.G.slideExp (P.exponent d)), ∀ t ∈ e.x.subcell H b,
    t + (Real.log e.q - Real.log e.p) ∈ (e.y H).subcell H c →
    ∀ a ∈ e396_sel_units (B.D i e.x),
      e396_profileDist (B.D i e.x)
        (B.profile i e.x (e.x.cut H (e.x.X^P.G.slideExp (P.exponent d)) (b.val+1))
          (e.p*a % B.D i e.x))
        (B.profile j (e.y H) ((e.y H).cut H (e.x.X^P.G.slideExp (P.exponent d)) (c.val+1))
          (e.q*a % B.D i e.x)) < ε
end
end

                  
section
open Finset
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} {I : Type} [Fintype I] {c J M : ℕ}
    {S : E396Site → Finset (Fin c)} {D : Fin c → E396Site → ℕ}
    {ψ : E396Site → Fin J → Fin c → ℕ → I → ℝ}
    {x : E396Site} {b : Fin J} {d : I → ℕ} {W : I → ℝ → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_diag (W : I → ℝ → ℕ → ℝ)
    (hD : ∀ i ∈ S x, D i x ≤ M)
    (hs : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) → ∀ j, ψ x b i a j ≠ 0 →
      d j = D i x) (y : ℝ) (n : ℕ) :
    diag (fun i => d i.1) (selDecoder d W) (selVector M S D ψ) x b y n =
      (((∑ i : ↥(S x), 𝔼 a ∈ e396_sel_units (D i.val x), ∑ j,
        ψ x b i.val a j ^ 2 * W j (y - Real.log n)
          (e396_sel_inv (D i.val x) a * n % D i.val x)) / c : ℝ) : ℂ) := by
  let Z : I → ℕ → ℝ := fun j a => W j (y - Real.log n) (e396_sel_inv (d j) a * n % d j)
  calc
    _ = ((∑ j, ∑ u, ‖selVector M S D ψ x b j u‖^2 * Z j u.2.val : ℝ) : ℂ) := by
      rw [diag,Fintype.sum_prod_type,Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [selDecoder,Z,Complex.ofReal_mul,Nat.mul_mod_mod]
      rw [mul_comm]
    _ = _ := by
      unfold selVector
      rw [e396_sel_v_sum c (fun i : ↥(S x) => hD i.val i.property)]
      apply congrArg Complex.ofReal
      apply congrArg (fun t : ℝ => t / c)
      refine sum_congr rfl fun i _ => expect_congr rfl fun a ha =>
        sum_congr rfl fun j _ => ?_
      by_cases hj : ψ x b i.val a j = 0
      · simp [hj]
      obtain ⟨hl,hc⟩ := e396_sel_units_mem.mp ha
      unfold Z
      rw [hs i.val i.property a hl hc j hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_diag_L1 {err : ℝ} (herr : 0 ≤ err)
    (hD : ∀ i ∈ S x, 0 < D i x ∧ D i x ≤ M)
    (hs : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) → ∀ j, ψ x b i a j ≠ 0 →
      d j = D i x) {z : Fin c → ℕ → ℝ} {y : ℝ}
    (hz : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) →
      (𝔼 n ∈ range (x.len H), |(∑ j, ψ x b i a j^2 *
        W j (y - Real.log ((x.start H+n:ℕ):ℝ))
          (e396_sel_inv (D i x) a * (x.start H+n) % D i x)) - z i n|) ≤ err) :
    (𝔼 n ∈ range (x.len H), ‖diag (fun i => d i.1) (selDecoder d W)
      (selVector M S D ψ) x b y (x.start H+n) - (((∑ i ∈ S x, z i n)/c:ℝ):ℂ)‖) ≤ err := by
  let F : ↥(S x) → ℕ → ℕ → ℝ := fun i a n => ∑ j, ψ x b i.val a j^2 *
    W j (y - Real.log ((x.start H+n:ℕ):ℝ)) (e396_sel_inv (D i.val x) a *
      (x.start H+n) % D i.val x)
  have hc : Fintype.card ↥(S x) ≤ c := by
    rw [Fintype.card_coe]
    simpa using card_le_univ (S x)
  have ht := e396_sel_L1 (d := fun i : ↥(S x) => D i.val x)
    (s := range (x.len H)) (F := F) (z := fun i => z i.val)
    hc (fun i => (hD i.val i.property).1) herr (fun i => hz i.val i.property)
  refine le_trans (expect_le_expect ?_) ht
  intro n _
  rw [selVector_diag W (fun i hi => (hD i hi).2) hs,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Finset.sum_coe_sort (S x) (fun i => z i n)]
end
end

                      
section
open Finset
open scoped BigOperators
noncomputable section

variable {I U : Type} [Fintype I] [Fintype U] {c J M : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.selVector_unit_all (M : ℕ)
    {S : E396Site → Finset (Fin c)} {D : Fin c → E396Site → ℕ}
    {ψ : E396Site → Fin J → Fin c → ℕ → I → ℝ} {x : E396Site} {b : Fin J}
    (hψ : ∀ i ∈ S x, ∀ a < D i x, Nat.Coprime a (D i x) → ∑ j, ψ x b i a j^2 ≤ 1) :
    ∑ j, ∑ u, ‖selVector M S D ψ x b j u‖^2 ≤ 1 := by
  let f : ↥(S x) → ℝ := fun i =>
    if 0 < D i.val x ∧ D i.val x ≤ M then
      𝔼 a ∈ e396_sel_units (D i.val x), ∑ j, ψ x b i.val a j ^ 2
    else 0
  have hc : Fintype.card ↥(S x) ≤ c := by
    rw [Fintype.card_coe]
    simpa using card_le_univ (S x)
  have hf (i : ↥(S x)) : f i ≤ 1 := by
    unfold f
    split
    next hi =>
      refine expect_le (e396_sel_units_nonempty hi.1) fun a ha => ?_
      exact hψ i.val i.property a (e396_sel_units_mem.mp ha).1 (e396_sel_units_mem.mp ha).2
    exact zero_le_one
  refine le_trans (le_of_eq ?_) (e396_sel_limit hc zero_le_one hf)
  simp_rw [selVector,e396_sel_v_sq]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  split
  next hi =>
    rw [expect_sum_comm,Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    have he := e396_sel_term_sum c hi.2 (fun a => ψ x b i.val a j) (fun _ => 1)
    simpa only [mul_one] using he
  next hi =>
    rw [zero_div]
    refine sum_eq_zero fun j _ => sum_eq_zero fun u _ => ?_
    have hne : u.1.val ≠ D i.val x := by
      intro hh
      exact hi ⟨(Nat.zero_lt_of_lt (e396_sel_units_mem.mp u.2.property).1).trans_eq hh,
        hh ▸ Nat.le_of_lt_succ u.1.isLt⟩
    simp [e396_sel_term,hne]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_gap (V V' : I → U → ℂ) (π π' : Equiv.Perm U)
    (hV : ∑ i, ∑ u, ‖V i u‖^2 ≤ 1) (hV' : ∑ i, ∑ u, ‖V' i u‖^2 ≤ 1) :
    ∑ i, ∑ u, ‖V i (π u) - V' i (π' u)‖^2 ≤ 4 := by
  calc
    _ ≤ ∑ i, ∑ u, (2 * ‖V i (π u)‖^2 + 2 * ‖V' i (π' u)‖^2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun u _ => ?_
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
      nlinarith only [sq_nonneg (‖V i (π u)‖ - ‖V' i (π' u)‖)]
    _ = 2 * (∑ i, ∑ u, ‖V i u‖^2) + 2 * (∑ i, ∑ u, ‖V' i u‖^2) := by
      simp only [sum_add_distrib,← mul_sum]
      congr 2
      · exact sum_congr rfl fun i _ => Equiv.sum_comp π (fun u => ‖V i u‖^2)
      · exact sum_congr rfl fun i _ => Equiv.sum_comp π' (fun u => ‖V' i u‖^2)
    _ ≤ 4 := by linarith only [hV,hV']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.diag_error_unit {d : I × U → ℕ} {W : I × U → ℝ → ℕ → ℂ}
    {V : E396Site → Fin J → I → U → ℂ} {x : E396Site} {b : Fin J}
    (hd : ∀ i, 0 < d i) (hW : ∀ i h, ∀ r < d i, ‖W i h r‖ ≤ 1)
    (hV : ∑ i, ∑ u, ‖V x b i u‖^2 ≤ 1) (y : ℝ)
    (s : Finset ℕ) (g : ℕ → ℕ) {z : ℕ → ℝ} (hz : ∀ n, |z n| ≤ 1) :
    𝔼 n ∈ s, ‖diag d W V x b y (g n) - (z n:ℂ)‖ ≤ 2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  refine expect_le h fun n _ => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (diag_bound hd hW hV y (g n)) (hz n)).trans (by norm_num)
end
end

                   
section
open Finset
open scoped BigOperators
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q} {P : E396Mesh.Field H}
    {I : Type} [Fintype I] {X J M : ℕ} {δ ε : ℝ}
    {D : Fin P.c → E396Site → ℕ} {A : I → ℕ} {T : I → ℝ} {d : I → ℕ}
    {W : I → ℝ → ℕ → ℝ} {ψ : E396Site → Fin J → Fin P.c → ℕ → I → ℝ}
    {r : E396Site → ℝ} {s : E396Jump → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Selection.stage
    (h : E396Mesh.Selection hH hQ P X J M δ ε D A T d W ψ r s) :
    E396Mesh.Stage hH hQ P.mean X J δ ε := by
  have hd : ∀ j, 0 < d j := fun j => (h.period j).1
  have hd' : ∀ i : I × E396SelUnit M, 0 < d i.1 := fun i => hd i.1
  have hW : ∀ i : I × E396SelUnit M, ∀ t, ∀ n < d i.1,
      ‖selDecoder d W i t n‖ ≤ 1 :=
    fun i t n _ => selDecoder_bound hd h.bound i t n
  have hV : ∀ x ∈ E396Site.box H X, ∀ b,
      ∑ j, ∑ u, ‖selVector M P.S D ψ x b j u‖^2 ≤ 1 :=
    fun x hx b => selVector_unit_all M (h.unit x hx b)
  refine ⟨I,E396SelUnit M,inferInstance,inferInstance,selVector M P.S D ψ,e396_sel_perm M,
    (fun i => A i.1),(fun i => T i.1),(fun i => d i.1),selDecoder d W,r,s,
    ?_,(fun i => h.tags _),?_,hW,(fun i n _ => selDecoder_integrable hd h.cont i n _),
    hV,?_,h.site_nonneg,?_,h.site_avg,h.jump_nonneg,?_,h.jump_avg⟩
  · exact le_trans (by exact_mod_cast e396_sel_card M) h.size
  · intro i
    refine ⟨hd _,le_trans ?_ h.size⟩
    exact (by exact_mod_cast (h.period i.1).2 : (d i.1:ℝ) ≤ M).trans
      (by nlinarith only [sq_nonneg (M:ℝ),Nat.cast_nonneg (α := ℝ) M])
  · intro x hx b i hi
    refine selVector_support ?_ i hi
    intro k hk a ha hc j hj
    exact ⟨(h.support x hx b k hk a ha hc j hj).1,(h.support x hx b k hk a ha hc j hj).2.1⟩
  · intro x hx b y hy
    rcases h.site x hx with hb|⟨hD,hz⟩
    · exact (diag_error_unit hd' hW (hV x hx b) y (range (x.len H))
        (fun n => x.start H+n) (P.mean_unit x)).trans hb
    · unfold Field.mean
      refine selVector_diag_L1 (z := fun i => P.z i x) (h.site_nonneg x hx) hD ?_ ?_
      · exact fun i hi a ha hc j hj => (h.support x hx b i hi a ha hc j hj).2.2
      · simpa only [Nat.cast_add] using hz b y hy
  · intro e he core b c t ht ht'
    rcases h.jump e he core with hb|⟨σ,hD,hσ,hp,hq,hψ⟩
    · have hx := ((E396Jump.mem_box H Q X e).mp he).1
      exact (e396_sel_gap _ _ _ _ (hV _ hx b) (hV _ (e.y_box hx) c)).trans hb
    · exact selVector_jump (h.jump_nonneg e he) hD σ hσ hp hq (hψ b c t ht ht')
end
end

                   
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {P : E396Mesh.Field H}
    {d : ℕ} {U : Ultrafilter E396Site} (B : E396Mesh.Frame P)
    {f : E396Site → ℕ → ℝ} {i : Fin P.c}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Field.errorAt (P : E396Mesh.Field H) (i : Fin P.c) (x : E396Site) (j : ℕ) :=
  𝔼 n ∈ range (x.len H), (P.z i x n - P.trial i j x n)^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.error_tendsto (P : E396Mesh.Field H)
    (i : Fin P.c) (U : Ultrafilter E396Site) (j : ℕ) :
    Tendsto (fun x => P.errorAt i x j) (U : Filter E396Site) (𝓝 (P.error i U j)) :=
  E396Distance.tendsto ((P.unit i).bound _ _) ((P.G.trial_unit _ _ _).bound _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Field.error_close (P : E396Mesh.Field H)
    (i : Fin P.c) (U : Ultrafilter E396Site) (j k : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hk : P.error i U k < δ^2/16) :
    |E396Distance U (E396Site.len H) (P.trial i k) (P.trial i j) - P.error i U j| < δ := by
  rw [E396Mesh.Field.error,abs_sub_comm]
  apply lt_of_pow_lt_pow_left₀ 2 hd.le
  refine (E396Distance.diff_sq U (E396Site.len H) (P.unit i)
    (P.G.trial_unit _ _ k) (P.G.trial_unit _ _ j)).trans_lt ?_
  unfold E396Mesh.Field.error E396Mesh.Field.trial at *
  linarith only [hk]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.Tracks (i : Fin P.c) (x : E396Site) (k j : ℕ) (δ : ℝ) : Prop :=
  i ∈ P.S x → ∀ y ∈ x.cell H, ∀ a ∈ e396_sel_units (B.D i x),
    |e396_profileDist (B.D i x) (B.model i x y a k) (B.model i x y a j) - P.errorAt i x j| < δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.tracks_small (hH : w.superScale H)
    (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hg : P.G.Strong U (E396Site.len H) (P.path i))
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (B.A i x).Valid x.X (P.exponent d) N k)
    (j k : ℕ) {δ : ℝ} (hd : 0 < δ) (hk : P.error i U k < (δ/3)^2/16) :
    ∀ᶠ x in (U : Filter E396Site), B.Tracks i x k j δ := by
  have he : 0 < δ/3 := by positivity
  have hc := P.error_close i U j k he hk
  let r := E396Distance U (E396Site.len H) (P.trial i k) (P.trial i j)
  filter_upwards [B.uniform_dist hH hX hi hN hg hv k j he,
    (Metric.tendsto_nhds.mp (P.error_tendsto i U j)) _ he] with x hx h₁ _ y hy a ha
  rw [Real.dist_eq,abs_sub_comm] at h₁
  refine (abs_sub_le _ r _).trans_lt ((add_lt_add (hx y hy a ha)
    ((abs_sub_le _ (P.error i U j) _).trans_lt (add_lt_add hc h₁))).trans_eq ?_)
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.tracks_finite (hH : w.superScale H) (hP : P.Has d f U)
    (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hv : ∀ N k : ℕ, 0 < N → ∀ᶠ x in (U : Filter E396Site), (B.A i x).Valid x.X (P.exponent d) N k)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in (U : Filter E396Site), ∃ k, ∀ j ≤ n, B.Tracks i x k j δ := by
  by_cases ha : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x
  · obtain ⟨k,hk⟩ := hP.small ha ((δ/3)^2/16) (by positivity)
    obtain ⟨A,hA,hp⟩ := hP
    obtain ⟨x,hx,hx'⟩ := (hA.and ha).exists
    rw [hx] at hx'
    have h : ∀ᶠ x in (U : Filter E396Site), ∀ j ∈ range (n+1), B.Tracks i x k j δ :=
      (eventually_all_finset _).mpr fun j _ => B.tracks_small hH hX hi hN (hp.strong i hx') hv j k hd hk
    exact h.mono fun _ hx => ⟨k,fun j hj => hx j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  filter_upwards [Ultrafilter.eventually_not.mpr ha] with x hx
  exact ⟨0,fun _ _ h => False.elim (hx h)⟩
end
end

                   
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {U : Ultrafilter E396Site} (B : E396Mesh.Frame P)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.dist_profile (i : Fin P.c) (x : E396Site)
    (y : ℝ) (a j : ℕ) :
    e396_profileDist (B.D i x) (B.profile i x y a) (B.model i x y a j) =
    e396_profileDist (B.D i x) (B.model i x y a (B.label i x)) (B.model i x y a j) := by
  unfold e396_profileDist
  apply expect_congr rfl
  intro r hr
  simp only [profile,Nat.mod_eq_of_lt (mem_range.mp hr)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.fits_of_tracks (i : Fin P.c)
    (ht : ∀ n : ℕ, ∀ᶠ x in (U : Filter E396Site), ∀ j ≤ n,
      B.Tracks i x (B.label i x) j (1/((n:ℝ)+1)))
    (ha : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) : B.Fits U i := by
  intro j ε hε
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop j).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [ht n,ha,(Metric.tendsto_nhds.mp (P.error_tendsto i U j)) _ (half_pos hε)]
    with x hx hax he' y hy a ha'
  rw [Real.dist_eq] at he'
  rw [B.dist_profile]
  exact (abs_sub_le _ (P.errorAt i x j) _).trans_lt
    ((add_lt_add ((hx _ hn hax y hy a ha').trans he) he').trans_eq (add_halves ε))

                                                                       
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.tracks_exists
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (hl : E396Mesh.Lifted hH hQ d P B.A) (i : Fin P.c) :
    ∃ k : E396Site → ℕ, ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ n : ℕ, ∀ᶠ x in (U : Filter E396Site), ∀ j ≤ n,
        B.Tracks i x (k x) j (1/((n:ℝ)+1)) := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he (n) : 0 < e n := by unfold e; positivity
  have ha : Antitone e := by
    intro m n hm
    unfold e
    gcongr
  let R (n : ℕ) (x : E396Site) (k : ℕ) := ∀ j ≤ n, B.Tracks i x k j (e n)
  apply hH.sites.realize (β:=fun _ => ℕ) (fun _ => 0) R
  intro n
  filter_upwards [hc.packets,hH.sites.ae_level,hH.ae_inside,hH.ae_len_atTop,hl.valid]
    with U hP hX hi hN hv
  have h := B.tracks_finite hH hP hX hi hN (i:=i)
    (fun N k h => (hv N k h).mono fun _ hx => hx i) n (he n)
  filter_upwards [h] with x hx
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,fun m hm j hj hix y hy a ha' => ?_⟩
  exact (hk j (hj.trans hm) hix y hy a ha').trans_le (ha hm)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.track
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P) (hs : w.slowScale H) :
    ∃ B, E396Mesh.Tracked hH hQ d P B := by
  obtain ⟨A,hA⟩ := hc.lifted hs
  let B : E396Mesh.Frame P := ⟨A,fun _ _ => 0⟩
  choose k hk using B.tracks_exists hc hA
  let C : E396Mesh.Frame P := ⟨A,k⟩
  refine ⟨C,hA,?_⟩
  filter_upwards [ae_all_iff.mpr hk] with U hU i
  exact C.fits_of_tracks i (hU i)
end
end

                    
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scramble_dist_bound {D : ℕ} (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ)
    {f g h : E396Profile} (hf : E396Profile.Unit f) (hg : E396Profile.Unit g)
    (hh : E396Profile.Unit h) (he : ∀ i t, |g i t-h i t| ≤ δ) :
    e396_profileDist D f h ≤ e396_profileDist D f g + 4*δ := by
  have hd : e396_profileDist D g h ≤ δ^2 := by
    refine (expect_le_expect (g:=fun _ => δ^2) (s:=range D)
      (f:=fun i => e396_unitAvg ((g i-h i)*(g i-h i))) ?_).trans_eq
      (expect_const ⟨0,mem_range.mpr hD⟩ _)
    intro i _
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply e396_unitAvg_bound
    intro t
    change ‖(g i t - h i t) * (g i t - h i t)‖ ≤ δ^2
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_self_le_mul_self (abs_nonneg _) (he i t)
  have he' := (abs_le.mp (e396_profileDist_diff D hg hh hf)).1
  have hsq := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq hδ.le] at hsq
  rw [e396_profileDist_comm D f h,e396_profileDist_comm D f g]
  linarith only [he',hsq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scramble_cs {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ)
    {δ ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hd : δ ≤ ε^2/32)
    (he : (𝔼 k ∈ range N, (f k - g k)^2) ≤ 4*ρ + 6*δ) :
    (𝔼 k ∈ range N, |g k-f k|) ≤ 2*Real.sqrt ρ + ε/2 := by
  have hs := expect_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun k => |g k-f k|)
  simp only [one_mul,one_pow,sq_abs,expect_const (show (range N).Nonempty from
    ⟨0,mem_range.mpr hN⟩)] at hs
  have he' : (𝔼 k ∈ range N, (g k-f k)^2) ≤ 4*ρ + 6*δ := by
    refine le_trans (le_of_eq (expect_congr rfl fun k _ => ?_)) he
    ring
  apply le_of_sq_le_sq _ (by positivity)
  have hm := mul_nonneg (Real.sqrt_nonneg ρ) hε.le
  nlinarith only [Real.sq_sqrt hρ,hs,he',hd,hm,sq_nonneg ε]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_scramble_diag_bound {N : ℕ} (hN : 0 < N)
    (u v w f g : ℕ → ℝ) {δ ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hd : δ ≤ ε^2/32) (hd' : δ ≤ ε/8)
    (h₁ : ∀ i, |u i-v i| ≤ δ) (h₂ : ∀ i, |v i-w i| ≤ δ)
    (h₃ : (𝔼 i ∈ range N, |w i-g i|) ≤ ε/4)
    (h₄ : (𝔼 i ∈ range N, (f i-g i)^2) ≤ 4*ρ + 6*δ) :
    (𝔼 i ∈ range N, |u i-f i|) ≤ 2*Real.sqrt ρ + ε := by
  have hb : (𝔼 i ∈ range N, |u i-f i|) ≤
      𝔼 i ∈ range N, (δ+δ+|w i-g i|+|g i-f i|) := by
    refine expect_le_expect fun i _ => ?_
    have he := (abs_sub_le (u i) (v i) (w i)).trans (add_le_add (h₁ i) (h₂ i))
    exact (abs_sub_le _ (g i) _).trans (add_le_add
      ((abs_sub_le _ (w i) _).trans (add_le_add he le_rfl)) le_rfl)
  rw [expect_add_distrib,expect_add_distrib,expect_const
    (show (range N).Nonempty from ⟨0,mem_range.mpr hN⟩)] at hb
  linarith only [hb,h₃,e396_scramble_cs hN f g hρ hε hd h₄,hd']
end
end

                
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {X J K M : ℕ} {ρ : ℝ} (C : E396Mesh.Book B X J K M ρ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Book.Covered (x : E396Site) : Prop :=
  ∀ b : Fin J, ∀ i ∈ P.S x, ∀ a ∈ e396_sel_units (B.D i x),
    ∑ j, C.ψ x b i a j ^ 2 = 1
end
end

                 
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d X J K M : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ}

                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.book (B : E396Mesh.Frame P) (X J K M : ℕ) (hρ : 0 < ρ) :
    Nonempty (E396Mesh.Book B X J K M ρ) := by
  classical
  let L := ↥(E396Site.box H X) × Fin J × Fin P.c × Fin M × Fin (K+1)
  let t (u : L) := B.tag u.2.2.1 u.1.val
  let f (u : L) := B.model u.2.2.1 u.1.val (u.1.val.center H u.2.1) u.2.2.2.1.val u.2.2.2.2.val
  let R (u : L) := (0 < (t u).2 ∧ (t u).2 ≤ M) ∧
    ∀ r k, f u (r+(t u).2*k) = f u r
  let tag (u : Subtype R) := t u.val
  let p (u : Subtype R) := f u.val
  obtain ⟨S,hs,h⟩ := E396Profile.select tag p hρ
  refine ⟨Subtype R,S,tag,p,fun u _ => u.property.1,
    fun u _ => ⟨u.val.1.val,u.val.1.property,rfl⟩,?_,hs,?_⟩
  · intro u _
    obtain ⟨⟨⟨x,hx⟩,b,i,a,j⟩,h⟩ := u
    exact ⟨B.A i x, P.g i x, x, x.center H b, a.val, j.val, Nat.lt_succ_iff.mp j.isLt,
      rfl,h.2,rfl⟩
  · intro x hx b i _ hD hm a ha j hj hper
    have hu := (e396_sel_units_mem.mp ha).1.trans_le hm
    let u : L := (⟨x,hx⟩,b,i,⟨a,hu⟩,⟨j,Nat.lt_succ_of_le hj⟩)
    exact h ⟨u,⟨hD,hm⟩,hper⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.tags (C : E396Mesh.Book B X J K M ρ)
    (hx : ∀ x ∈ E396Site.box H X, X ≤ x.A ∧ x.A ≤ e396_B X ∧
      (x.A:ℝ)⁻¹ ≤ x.T H ∧ x.T H ≤ 1) (j : ↥C.S) :
    X ≤ C.A j ∧ C.A j ≤ e396_B X ∧ (C.A j:ℝ)⁻¹ ≤ C.T j ∧ C.T j ≤ 1 := by
  obtain ⟨x,h,he⟩ := C.site j.val j.property
  have he' : C.A j = x.A := he
  rw [C.T_eq j h he',he']
  exact hx _ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.support_eq (C : E396Mesh.Book B X J K M ρ) (hρ : 0 < ρ)
    (x : E396Site) (hx : x ∈ E396Site.box H X) (b : Fin J) (i : Fin P.c) (a : ℕ)
    (j : ↥C.S) (h : C.ψ x b i a j ≠ 0) : C.A j = x.A ∧ C.T j = x.T H ∧ C.D j = B.D i x := by
  have he := (C.support hρ x b i a j h).1.symm
  have hA : C.A j = x.A := congrArg Prod.fst he
  exact ⟨hA,C.T_eq j hx hA,congrArg Prod.snd he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.covered_one (C : E396Mesh.Book B X J K M ρ) (hρ : 0 < ρ)
    (x : E396Site) (hx : x ∈ E396Site.box H X) (b : Fin J) (i : Fin P.c) (hi : i ∈ P.S x)
    (hD : 0 < B.D i x) (hm : B.D i x ≤ M) (a : ℕ) (ha : a ∈ e396_sel_units (B.D i x))
    (j : ℕ) (hj : j ≤ K)
    (hp : ∀ r k, B.model i x (x.center H b) a j (r+B.D i x*k) =
      B.model i x (x.center H b) a j r)
    (he : e396_profileDist (B.D i x) (B.atCenter x b i a) (B.model i x (x.center H b) a j)
      < ρ^2/16) :
    ∑ l, (C.ψ x b i a l)^2 = 1 := by
  obtain ⟨l,hl,ht,hc⟩ := C.cover x hx b i hi hD hm a ha j hj hp
  have h := e396_profileDist_sq_diff (B.D i x) (B.profile_unit i x (x.center H b) a)
    (B.model_unit i x (x.center H b) a j) (C.unit l hl)
  refine (Finset.sum_coe_sort C.S (fun l =>
    (e396_profilePsi C.tag C.p ρ C.S (B.tag i x) (B.atCenter x b i a) l)^2)).trans ?_
  apply e396_profilePsi_sum_eq C.tag C.p C.S (B.tag i x) (B.atCenter x b i a) hρ
  refine ⟨l,hl,ht,?_⟩
  rw [sq_abs] at h
  change e396_profileDist (B.D i x) (B.profile i x (x.center H b) a) (C.p l) ≤ 2*ρ
  unfold Frame.atCenter at he
  nlinarith only [h,he,hc,hρ]
end
end

                 
section
open Finset Filter Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d u : ℕ} {Q : ℕ → Finset ℕ}
    {hQ : w.StableBand F H R Q} {v : E396Jump → ℕ → ℝ} {P : E396Mesh.Field H}

                                                                          
                                                                     
                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.exclude
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hF : w.SuperProjection d u H F) (hw : w.harmonic e396_B)
    (hd : 2 ≤ d) (hc : E396Mesh.Choice hF.scale hQ d
      (E396Site.word H F (w.E (w.Y u))) v P)
    (hi : E396Mesh.Input hF.scale hQ P.mean) : False := by
  let B := w.synthesize H P.mean
  have hb : B ∈ w.tests d w.superScale := hc.mean_mem hw hd
  have hs : w.mellinCut B := hQ.sparse_of_local hF (hi.localLift P.mean_unit)
  have ho := hs.orth hw u hb.1
  apply (hc.mean_positive hF hw).ne'
  change w.E ((F - w.E (w.Y u) • (1:w.A))*B) = 0
  rw [show (F-w.E (w.Y u) • (1:w.A))*B =
    (w.Y u-w.E (w.Y u) • (1:w.A))*B - (w.Y u-F)*B by ring,map_sub,hF.orth B hb,ho,sub_zero]


                                                                        
                                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_mesh
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]
    (hm : ∀ {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d : ℕ} {Q : ℕ → Finset ℕ}
      {hH : w.superScale H} {hQ : w.StableBand F H R Q}
      {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ} {P : E396Mesh.Field H},
      E396Mesh.Choice hH hQ d f v P → w.slowScale H → 2 ≤ d →
        E396Mesh.Input hH hQ P.mean) : carryInput := by
  apply carryInput_of_super
  intro d hd u
  refine ⟨u,le_rfl,fun w hw => ?_⟩
  by_contra hf
  obtain ⟨T,F,hF⟩ := hw.super_obstruction hf
  have hd' : 2 ≤ 2^d+2 := Nat.le_add_left _ _
  obtain ⟨R,Q,Y,hN⟩ := hF.nil_stable hw hd'
  obtain ⟨P,hc⟩ := hF.mesh_choice hw hN
  exact hc.exclude hF hw hd' (hm hc hF.slow hd')
end
end

                   
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {X J K M L L' d : ℕ} {ρ ε δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.diff (C : E396Mesh.Book B X J K M ρ) (hρ : 0 < ρ)
    {x y : E396Site} {b c : Fin J} {i j : Fin P.c} {a a' : ℕ}
    (ht : B.tag i x = B.tag j y) (hx : (C.near x b i a).card ≤ L)
    (hy : (C.near y c j a').card ≤ L') :
    ∑ k, (C.ψ x b i a k - C.ψ y c j a' k)^2 ≤
      16 * ((max L L':ℕ):ℝ) / ρ *
        Real.sqrt (e396_profileDist (B.D i x) (B.atCenter x b i a) (B.atCenter y c j a')) := by
  refine le_trans (le_of_eq (Finset.sum_coe_sort C.S (fun k =>
    (e396_profilePsi C.tag C.p ρ C.S (B.tag i x) (B.atCenter x b i a) k -
      e396_profilePsi C.tag C.p ρ C.S (B.tag j y) (B.atCenter y c j a') k)^2))) ?_
  unfold near at hy
  rw [← ht] at hy ⊢
  exact e396_profilePsi_diff _ _ _ _ hρ C.unit (B.profile_unit _ _ _ _)
    (B.profile_unit _ _ _ _) (hx.trans (le_max_left _ _)) (hy.trans (le_max_right _ _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_sel_delta (L : ℕ) {ρ ε : ℝ} (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 16 * (L:ℝ) / ρ * Real.sqrt δ ≤ ε := by
  let c := 16 * (L:ℝ) / ρ
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : 0 < c+1 := by positivity
  refine ⟨(ε / (c+1))^2,by positivity,?_⟩
  rw [Real.sqrt_sq (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith only : c ≤ c+1)
    (by positivity : 0 ≤ ε / (c+1))).trans_eq (mul_div_cancel₀ _ (ne_of_gt hc'))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.selJump {e : E396Jump}
    (C : E396Mesh.Book B e.x.X (P.J d e.x.X) K M ρ) (hρ : 0 < ρ)
    (hD : ∀ i, 0 < B.D i e.x ∧ B.D i e.x ≤ M)
    (hx : ∀ b : Fin (P.J d e.x.X), ∀ i ∈ P.S e.x, ∀ a ∈ e396_sel_units (B.D i e.x),
      (C.near e.x b i a).card ≤ L)
    (hy : ∀ b : Fin (P.J d e.x.X), ∀ i ∈ P.S (e.y H), ∀ a ∈ e396_sel_units (B.D i (e.y H)),
      (C.near (e.y H) b i a).card ≤ L')
    (σ : ↥(P.S e.x) ≃ ↥(P.S (e.y H)))
    (hs : ∀ i, B.CloseJump d e i.val (σ i).val δ)
    (he : 16 * ((max L L':ℕ):ℝ) / ρ * Real.sqrt δ ≤ ε) :
    P.SelJump M B.D C.ψ e ε := by
  have hp (i : ↥(P.S e.x)) : Nat.Coprime e.p (B.D i.val e.x) :=
    (Nat.coprime_mul_iff_left.mp (hs i).2.1).1
  have hq (i : ↥(P.S e.x)) : Nat.Coprime e.q (B.D i.val e.x) :=
    (Nat.coprime_mul_iff_left.mp (hs i).2.1).2
  refine ⟨σ,fun i _ => hD i,fun i => (hs i).1,fun i hi => hp ⟨i,hi⟩,
    fun i hi => hq ⟨i,hi⟩,?_⟩
  intro b c t ht ht' i a ha hc
  have hm := e396_sel_units_mem.mpr ⟨ha,hc⟩
  have hu := hx b i.val i.property _ (e396_sel_mul_mem (hp i) hm)
  have hv := hy c (σ i).val (σ i).property (e.q*a % B.D i.val e.x)
    (by rw [← (hs i).1]; exact e396_sel_mul_mem (hq i) hm)
  have heq : B.tag i.val e.x = B.tag (σ i).val (e.y H) :=
    Prod.ext rfl (hs i).1
  refine (C.diff hρ heq hu hv).trans (le_trans ?_ he)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((hs i).2.2 b c t ht ht' a hm).le) (by positivity)
end
end

                 
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d K : ℕ} {M : ℕ → ℕ}
    {Q : ℕ → Finset ℕ} {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ} {U : Ultrafilter E396Site}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.near_cell
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (C : ∀ X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ) (hr : 4*ρ < P.τ)
    (hp : P.Has d f U) (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    {i : Fin P.c} (hS : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) (hfit : B.Fits U i)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k) :
    ∃ L : ℕ, ∀ᶠ x in (U : Filter E396Site), ∀ y ∈ x.cell H,
      ∀ a ∈ e396_sel_units (B.D i x),
        (e396_profileNear (C x.X).tag (C x.X).p ρ (C x.X).S (B.tag i x)
          (B.profile i x y a)).card ≤ L := by
  let R' (x : E396Site) (b : ℝ × ℕ) := b.1 ∈ x.cell H ∧ b.2 ∈ e396_sel_units (B.D i x)
  let n (x : E396Site) (b : ℝ × ℕ) := (e396_profileNear (C x.X).tag (C x.X).p ρ (C x.X).S
    (B.tag i x) (B.profile i x b.1 b.2)).card
  have hb (x) : ∃ m : ℕ, ∀ b, R' x b → n x b ≤ m :=
    ⟨(C x.X).S.card,fun _ _ => card_le_card (filter_subset _ _)⟩
  have he (b : E396Site → ℝ × ℕ) (h : ∀ᶠ x in (U : Filter E396Site), R' x (b x)) :
      ∃ L : ℕ, ∀ᶠ x in (U : Filter E396Site), n x (b x) ≤ L := by
    let y := fun x => (b x).1
    let a := fun x => (b x).2
    have hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H := h.mono (fun _ hx => hx.1)
    have ha : ∀ᶠ x in (U : Filter E396Site), a x ∈ e396_sel_units (B.D i x) :=
      h.mono (fun _ hx => hx.2)
    have hD : ∀ᶠ x in (U : Filter E396Site), 0 < (B.tag i x).2 :=
      (hv 1 1 zero_lt_one).mono (fun _ hx => hx.pos)
    refine P.G.pack_near (κ := fun x : E396Site => (C x.X).κ)
      (fun x => (C x.X).tag) (fun x => (C x.X).p) (fun x => (C x.X).S) (B.tag i)
      (fun x => B.profile i x (y x) (a x)) (B.orbit i y a) hρ hD
      (Eventually.of_forall (fun x => (C x.X).sep)) ?_
    intro J hJ
    have hC : ∀ᶠ x in (U : Filter E396Site), E396Profile.Candidate P.G H K (B.D i x) (J x) ∧
        e396_profileDist (B.D i x) (B.profile i x (y x) (a x)) (J x) < 4*ρ := by
      filter_upwards [hJ] with x hx
      obtain ⟨j,hj,he,hd,hj'⟩ := hx
      rw [hj']
      have hp' := (C x.X).candidate j hj
      rw [← he] at hp'
      exact ⟨hp',hd⟩
    obtain ⟨hp',hs,_⟩ := hfit.candidate hH hX hi hN hy hv ha hp hc.unit hc.weight hS hr hC
    exact ⟨hp',hs⟩
  obtain ⟨L,hL⟩ := e396_pack_uniform (β:=fun _ => ℝ × ℕ) R' n hb he
  refine ⟨L,?_⟩
  filter_upwards [hL] with x hx y hy a ha
  exact hx (y,a) ⟨hy,ha⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.bound_near
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ) (hr : 4*ρ < P.τ) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∃ L : ℕ, ∀ᶠ x in (U : Filter E396Site),
      ∀ b : Fin (P.J d x.X), ∀ i ∈ P.S x, ∀ a ∈ e396_sel_units (B.D i x),
        ((C x.X).near x b i a).card ≤ L := by
  filter_upwards [hc.packets,hH.sites.ae_level,hH.ae_inside,hH.ae_len_atTop,ht.lift.valid,
    ht.fits,hH.sites.ae_box] with U hp hX hi hN hv hfit hbox
  have he (i : Fin P.c) : ∃ L : ℕ, ∀ᶠ x in (U : Filter E396Site),
      ∀ b : Fin (P.J d x.X), i ∈ P.S x → ∀ a ∈ e396_sel_units (B.D i x),
        ((C x.X).near x b i a).card ≤ L := by
    by_cases hS : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x
    · obtain ⟨L,hL⟩ := hc.near_cell C hρ hr hp hX hi hN hS (hfit i hS)
        (fun N k hn => (hv N k hn).mono (fun _ hx => hx i))
      refine ⟨L,?_⟩
      filter_upwards [hbox,hL] with x hx h b _
      exact h (x.center H b) (x.subcell_subset H b (E396Site.center_mem hx b))
    · refine ⟨0,?_⟩
      filter_upwards [Ultrafilter.eventually_not.mpr hS] with x hx _ h
      exact False.elim (hx h)
  choose L hL using he
  refine ⟨∑ i, L i,?_⟩
  filter_upwards [eventually_all.mpr hL] with x hx b i hi a ha
  exact (hx i b hi a ha).trans (single_le_sum (f:=L) (fun _ _ => Nat.zero_le _) (mem_univ i))
end
end

                 
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.convex_error {I : Type} [Fintype I] (L : ℕ) {c : ℝ} (a : I → ℝ)
    (F : I → ℕ → ℝ) (z : ℕ → ℝ) (ha : ∑ j, a j ^ 2 = 1)
    (he : ∀ j, a j ≠ 0 → (𝔼 n ∈ range L, |F j n - z n|) ≤ c) :
    (𝔼 n ∈ range L, |(∑ j, a j ^ 2 * F j n) - z n|) ≤ c := by
  calc
    _ ≤ 𝔼 n ∈ range L, ∑ j, a j ^ 2 * |F j n - z n| := by
      refine expect_le_expect fun n _ => ?_
      have hh : (∑ j, a j ^ 2 * F j n) - z n = ∑ j, a j ^ 2 * (F j n - z n) := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,ha,one_mul]
      rw [hh]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    _ = ∑ j, a j ^ 2 * (𝔼 n ∈ range L, |F j n - z n|) := by
      rw [expect_sum_comm]
      exact sum_congr rfl fun _ _ => (mul_expect _ _ _).symm
    _ ≤ ∑ j, a j ^ 2 * c := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : a j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_left (he j hj) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,ha,one_mul]

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {X J K M : ℕ} {ρ : ℝ} (C : E396Mesh.Book B X J K M ρ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.readError (B : E396Mesh.Frame P) (i : Fin P.c) (x : E396Site)
    (y : ℝ) (a : ℕ) (g : E396Profile) : ℝ :=
  𝔼 n ∈ range (x.len H),
    |g (e396_sel_inv (B.D i x) a * (x.start H+n) % B.D i x)
      (e396_unslide (x.T H) (y - Real.log ((x.start H:ℝ)+n))) - P.z i x n|

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.Compared (B : E396Mesh.Frame P) (i : Fin P.c) (x : E396Site)
    (J K : ℕ) (ρ e : ℝ) : Prop :=
  ∀ b : Fin J, ∀ y ∈ x.subcell H b, ∀ a ∈ e396_sel_units (B.D i x), ∀ g : E396Profile,
    E396Profile.Candidate P.G H K (B.D i x) g →
    e396_profileDist (B.D i x) (B.atCenter x b i a) g < 4*ρ →
    B.readError i x y a g ≤ e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Book.selSite_of {x : E396Site} (hx : x ∈ E396Site.box H X)
    (hρ : 0 < ρ) (hc : C.Covered x)
    (hd : ∀ i ∈ P.S x, 0 < B.D i x ∧ B.D i x ≤ M)
    {e : ℝ} (he : ∀ i ∈ P.S x, B.Compared i x J K ρ e) :
    P.SelSite M B.D C.W C.ψ x e := by
  refine ⟨hd, ?_⟩
  intro b y hy i hi a ha hp
  have hau := e396_sel_units_mem.mpr ⟨ha,hp⟩
  refine convex_error (x.len H) (C.ψ x b i a) (fun j n =>
      C.W j (y - Real.log ((x.start H:ℝ)+n))
        (e396_sel_inv (B.D i x) a * (x.start H+n) % B.D i x))
      (P.z i x) (hc b i hi a hau) ?_
  intro j hj
  obtain ⟨ht,hdist⟩ := C.support hρ x b i a j hj
  have hA : C.A j = x.A := congrArg Prod.fst ht.symm
  have hD : (C.tag j.val).2 = B.D i x := congrArg Prod.snd ht.symm
  have hcan := C.candidate j.val j.property
  rw [hD] at hcan
  simp only [W,C.T_eq j hx hA]
  exact he i hi b y hy a hau _ hcan hdist
end
end

                       
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {d K : ℕ} {P : E396Mesh.Field H}
    {B : E396Mesh.Frame P} {i : Fin P.c} {U : Ultrafilter E396Site}
    {f : E396Site → ℕ → ℝ} {a : E396Site → ℕ} {y y' : E396Site → ℝ}
    {J : E396Site → E396Profile} {ρ : ℝ}

                                                                    
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.read_candidate (hfit : B.Fits U i)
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
      e396_profileDist (B.D i x) (B.profile i x (y x) (a x)) (J x) < 4*ρ)
    (hbox : ∀ᶠ x in (U : Filter E396Site), x ∈ E396Site.box H x.X)
    (hcut : ∀ᶠ x in (U : Filter E396Site), ∃ b : Fin (P.J d x.X),
      y x ∈ x.subcell H b ∧ y' x ∈ x.subcell H b)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in (U : Filter E396Site), (𝔼 k ∈ range (x.len H),
      |J x ((e396_sel_inv (B.D i x) (a x)*(x.start H+k)) % B.D i x)
        (e396_unslide (x.T H) (y' x-Real.log ((x.start H:ℝ)+k))) - P.z i x k|) ≤
          2*Real.sqrt ρ + ε := by
  let δ := min (ε^2/32) (ε/8)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨_,_,ht⟩ := hfit.candidate hH hX hi hN hy hv ha hp hf hw hS hρ hC
  obtain ⟨j,hj⟩ := ht δ hδ
  have hy' : ∀ᶠ x in (U : Filter E396Site), y' x ∈ x.cell H := by
    filter_upwards [hcut] with x hx
    obtain ⟨b,_,h⟩ := hx
    exact x.subcell_subset H b h
  have hread := E396Nil.JetCorrection.slide_trial hH hX hi hy' hv ha (P.g i) j
  have hclose := hX.eventually (w.cofinal (P.G.slide_close (P.exponent d) j δ hδ))
  have hs : Tendsto (fun x => 𝔼 k ∈ range (x.len H), (P.z i x k-P.trial i j x k)^2)
      (U : Filter E396Site) (𝓝 (P.error i U j)) :=
    E396Distance.tendsto ((P.unit i).bound U _) ((P.G.trial_unit _ _ _).bound U _)
  filter_upwards [hj,hy,ha,hv 1 1 zero_lt_one,hC,hbox,hcut,hclose,hN.eventually_gt_atTop 0,
    hfit j δ hδ,Metric.tendsto_nhds.mp hs δ hδ,
    hread.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))]
    with x hjx hyx hax hvx hcx hbx hcutx hclx hnx hfitx hsx hrx
  obtain ⟨b,hb,hb'⟩ := hcutx
  have her := e396_scramble_dist_bound (D:=B.D i x) hvx.pos hδ (B.profile_unit i x (y x) (a x))
    hcx.1.unit (B.model_unit i x (y x) (a x) j) hjx
  have hρ' : 0 ≤ ρ := by linarith only [(e396_profileDist_nonneg _ _ _).trans hcx.2.le]
  let r (k : ℕ) := (e396_sel_inv (B.D i x) (a x)*(x.start H+k)) % B.D i x
  let t (k : ℕ) := e396_unslide (x.T H) (y' x-Real.log ((x.start H:ℝ)+k))
  refine e396_scramble_diag_bound hnx _
    (fun k => B.model i x (y x) (a x) j (r k) (t k))
    (fun k => B.model i x (y' x) (a x) j (r k) (t k))
    _ (P.trial i j x) hρ' he (min_le_left _ _) (min_le_right _ _) (fun k => hjx _ _) ?_ ?_ ?_
  · exact fun k => hclx H x hbx b _ _ hb hb' (P.g i x) (B.A i x) (P.small i x) hvx.height _ _ _
  · simp only [Nat.cast_add] at hrx
    exact hrx.le
  · rw [Real.dist_eq] at hsx
    change (𝔼 k ∈ range (x.len H), (P.z i x k-P.trial i j x k)^2) ≤ 4*ρ + 6*δ
    linarith only [hcx.2,her,abs_lt.mp (hfitx _ hyx _ hax),abs_lt.mp hsx]
end
end

              
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {i : Fin P.c} {U : Ultrafilter E396Site} {ρ : ℝ} {M : ℕ → ℕ}

                                                                       
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.compared (hfit : B.Fits U i)
    (hH : w.superScale H) (hX : Tendsto E396Site.X (U : Filter E396Site) w.base)
    (hN : Tendsto (E396Site.len H) (U : Filter E396Site) atTop)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (hp : P.Has d f U) (hf : E396UnitBound f) (hw : ∀ j, P.G.w j < d)
    (hS : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) (hr : 4*ρ < P.τ)
    (hbox : ∀ᶠ x in (U : Filter E396Site), x ∈ E396Site.box H x.X)
    (K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in (U : Filter E396Site),
      B.Compared i x (P.J d x.X) K ρ (2 * Real.sqrt ρ + ε) := by
  classical
  by_contra hn
  let Bad (x : E396Site) (y y' : ℝ) (a : ℕ) (g : E396Profile) :=
    (∃ b : Fin (P.J d x.X), y ∈ x.subcell H b ∧ y' ∈ x.subcell H b) ∧
    a ∈ e396_sel_units (B.D i x) ∧
    (E396Profile.Candidate P.G H K (B.D i x) g ∧
      e396_profileDist (B.D i x) (B.profile i x y a) g < 4*ρ) ∧
    2 * Real.sqrt ρ + ε < B.readError i x y' a g
  have hb : ∀ᶠ x in (U : Filter E396Site), ∃ y y' a g, Bad x y y' a g := by
    filter_upwards [hbox,Ultrafilter.eventually_not.mpr hn] with x hx hbad
    unfold E396Mesh.Frame.Compared at hbad
    push Not at hbad
    obtain ⟨b,y',hy',a,ha,g,hg,hd,he⟩ := hbad
    exact ⟨x.center H b,y',a,g,⟨b,E396Site.center_mem hx b,hy'⟩,ha,⟨hg,hd⟩,he⟩
  choose! y y' a g hg using fun x (hx : ∃ t t' a g, Bad x t t' a g) => hx
  have hh : ∀ᶠ x in (U : Filter E396Site), Bad x (y x) (y' x) (a x) (g x) :=
    hb.mono fun x hx => hg x hx
  have hi : ∀ᶠ x in (U : Filter E396Site), x.i < x.width H :=
    hbox.mono fun x hx => ((E396Site.mem_box H x.X x).mp hx).2.2
  have hy : ∀ᶠ x in (U : Filter E396Site), y x ∈ x.cell H := by
    filter_upwards [hh] with x hx
    obtain ⟨b,hb,_⟩ := hx.1
    exact x.subcell_subset H b hb
  have hk := hfit.read_candidate (y':=y') (a:=a) (J:=g) (K:=K) hH hX hi hN hy hv
    (hh.mono fun _ h => h.2.1) hp hf hw hS hr (hh.mono fun _ h => h.2.2.1) hbox
    (hh.mono fun _ h => h.1) ε he
  obtain ⟨x,hx,hx'⟩ := (hh.and hk).exists
  exact hx.2.2.2.not_ge hx'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.ae_compared
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B) (K : ℕ) (hr : 4*ρ < P.τ) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in (U : Filter E396Site), ∀ i ∈ P.S x,
        B.Compared i x (P.J d x.X) K ρ (2 * Real.sqrt ρ + ε) := by
  filter_upwards [ht.fits,ht.lift.valid,hc.packets,hH.sites.ae_level,hH.sites.ae_box,
    hH.ae_len_atTop] with U hfit hv hp hX hbox hN ε he
  refine eventually_all.mpr fun i => ?_
  by_cases hs : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x
  · have hh := (hfit i hs).compared hH hX hN (fun N k h => (hv N k h).mono
      fun _ hh => hh i) hp hc.unit hc.weight hs hr hbox K ε he
    exact hh.mono fun _ hx _ => hx
  · exact (Ultrafilter.eventually_not.mpr hs).mono fun _ hx hi => False.elim (hx hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.ae_selSite
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ X, E396Mesh.Book B X (P.J d X) K (M X) ρ)
    (hm : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X)
    (hρ : 0 < ρ) (hr : 4*ρ < P.τ) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in (U : Filter E396Site), (C x.X).Covered x →
        P.SelSite (M x.X) B.D (C x.X).W (C x.X).ψ x (2 * Real.sqrt ρ + ε) := by
  filter_upwards [hc.ae_compared ht K hr,ht.lift.valid,hH.sites.ae_box,hm]
    with U h hv hbox hm ε he
  filter_upwards [h ε he,hbox,hm,hv 1 1 zero_lt_one] with x hx hx' hm' hv' hcov
  exact (C x.X).selSite_of hx' hρ hcov (fun i _ => ⟨(hv' i).pos,hm' i⟩) hx
end
end

                  
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d X J K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ} {M : ℕ → ℕ}

                                                                 
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.coverage
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ K X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ)
    (hm : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ K in atTop, ∀ᶠ x in (U : Filter E396Site), (C K x.X).Covered x := by
  filter_upwards [hc.packets,ht.fits,ht.lift.valid,hm,hH.sites.ae_box] with U hp hf hv hm hb
  have h (i : Fin P.c) : ∀ᶠ K in atTop, ∀ᶠ x in (U : Filter E396Site),
      i ∈ P.S x → ∀ b : Fin (P.J d x.X), ∀ a ∈ e396_sel_units (B.D i x),
        ∑ l, ((C K x.X).ψ x b i a l)^2 = 1 := by
    by_cases h : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x
    · obtain ⟨j,hj⟩ := hp.small h (ρ^2/32) (by positivity)
      filter_upwards [eventually_ge_atTop j] with K hK
      filter_upwards [hb,hm,hf i h j (ρ^2/32) (by positivity),
        hv _ 1 (P.G.rescaleDegree_pos (j.unpair.1+1)),hv _ 1 (P.G.trialPlot j).pos]
        with x hx hM hfit h₁ h₂ hi b a ha
      have hx' : x ∈ E396Site.box H x.X := hx
      have hy := x.subcell_subset H b (E396Site.center_mem hx' b)
      refine (C K x.X).covered_one hρ x hx' b i hi (h₁ i).pos (hM i) a ha j hK
        ((h₁ i).slide_periodic H (P.g i x) x _ _ j dvd_rfl (h₂ i).multiple) ?_
      unfold Frame.atCenter
      linarith only [hj,(abs_lt.mp (hfit _ hy a ha)).2]
    exact Eventually.of_forall fun _ =>
      (Ultrafilter.eventually_not.mpr h).mono fun _ hn hi => (hn hi).elim
  filter_upwards [eventually_all.mpr h] with K hK
  filter_upwards [eventually_all.mpr hK] with x hx
  exact fun b i hi => hx i hi b
end
end

                 
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d X J K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {δ ε ρ : ℝ} {M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Tracked.periods
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (ht : E396Mesh.Tracked hH hQ d P B)
    (hδ : 0 < δ) :
    ∃ M : ℕ → ℕ, (∀ᶠ X in w.base, ((M X:ℝ)+1)^2 ≤ (X:ℝ)^δ) ∧
      ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
        ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X := by
  let a := δ / 4
  have ha : 0 < a := by unfold a; positivity
  let M (X : ℕ) := ⌊(X:ℝ)^a⌋₊
  refine ⟨M,?_,?_⟩
  · have hh : Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    filter_upwards [w.cofinal (hh.eventually_ge_atTop 2)] with X hx
    have hu : (M X:ℝ) ≤ (X:ℝ)^a := Nat.floor_le (by positivity)
    have h : (M X:ℝ)+1 ≤ ((X:ℝ)^a)^2 := by nlinarith
    refine le_trans (pow_le_pow_left₀ (by positivity) h 2) ?_
    rw [← pow_mul,← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    exact le_of_eq (congrArg (fun t : ℝ => (X:ℝ)^t) (by unfold a; norm_num))
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / a)
  have he := (div_lt_iff₀ ha).mp hk
  have hk' : 0 < k := by exact_mod_cast ((by positivity : 0 < 1 / a).trans hk)
  filter_upwards [ht.lift.valid,hH.sites.ae_level] with U hv ht
  have hX : ∀ᶠ x in (U : Filter E396Site), 1 ≤ x.X :=
    ht.eventually (w.cofinal (eventually_ge_atTop 1))
  filter_upwards [hv 1 k one_pos,hX] with x hx h1 i
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x.X)]
  calc
    _ ≤ (x.X:ℝ) := by exact_mod_cast (hx i).size
    _ = (x.X:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by linarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.penalty {α : Type} (L : E396Law α) (P : α → Prop) [DecidablePred P]
    {a b : ℝ} (hb : 0 ≤ a) (hm : b ≤ 4) (ha : a ≤ ε/2)
    (hX : L.avg X (fun _ => a) = a)
    (hp : L.avg X (fun t => if P t then 0 else 1) < ε/8) :
    L.avg X (fun t => if P t then a else b) ≤ ε := by
  have he : L.avg X (fun t => if P t then a else b) ≤
      L.avg X (fun _ => a) + 4 * L.avg X (fun t => if P t then 0 else 1) := by
    rw [avg,avg,avg,mul_sum,← sum_add_distrib]
    refine sum_le_sum (fun t ht => ?_)
    rw [mul_left_comm (4:ℝ),← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (L.nonneg _ _ ht)
    by_cases h : P t <;> simp [h]
    linarith
  linarith
end
end

                      
section
open Filter Finset Topology
noncomputable section

variable {n m k l : ℕ} {G : E396Nil (Fin n)} {H : ℕ → ℕ} {w : E396Window}
    {V : Ultrafilter E396Jump}
    {g g' : E396Site → E396JetIdx G.w → ℝ} {A B : E396Site → G.JetCorrection}
    (s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H))
    (r : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.slide_transfer_unif (hH : w.superScale H) (hw : ∀ i, G.w i ≤ k)
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (hX : Tendsto (fun e => e.x.X) (V : Filter E396Jump) w.base)
    (hi : ∀ᶠ e in (V : Filter E396Jump), e.x.i < e.x.width H)
    (hr : ∀ᶠ e in (V : Filter E396Jump), e.Room H)
    (hv : ∀ N b : ℕ, 0 < N → ∀ᶠ x in (V.map E396Jump.x : Filter E396Site),
      (A x).Valid x.X m N b)
    (hv' : ∀ N b : ℕ, 0 < N → ∀ᶠ x in (V.map (E396Jump.y H) : Filter E396Site),
      (B x).Valid x.X m N b)
    (hg : G.Strong (V.map (E396Jump.y H)) (E396Site.len H) (G.rjSite H g'))
    (he : ∀ᶠ e in (V : Filter E396Jump),
      (A e.x).Along (B (e.y H)) k l H e (g e.x) (g' (e.y H)))
    (j j' : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ e in (V : Filter E396Jump), ∀ a ∈ e396_sel_units (A e.x).period, ∀ y ∈ e.x.cell H,
      |e396_profileDist (A e.x).period
        ((A e.x).slide H (g e.x) e.x y ((e.p*a) % (A e.x).period) j)
        ((B (e.y H)).slide H (g' (e.y H)) (e.y H) (y + (Real.log e.q-Real.log e.p))
          ((e.q*a) % (B (e.y H)).period) j') -
      E396Distance V (E396Jump.len H)
        (s.read (G.trial (E396Site.len H) (G.rjSite H g) j))
        (r.read (G.trial (E396Site.len H) (G.rjSite H g') j'))| < ε := by
  classical
  by_contra hn
  let L := E396Distance V (E396Jump.len H)
    (s.read (G.trial (E396Site.len H) (G.rjSite H g) j))
    (r.read (G.trial (E396Site.len H) (G.rjSite H g') j'))
  let R (e : E396Jump) (a : ℕ) (y : ℝ) :=
    a ∈ e396_sel_units (A e.x).period ∧ y ∈ e.x.cell H ∧
      ε ≤ |e396_profileDist (A e.x).period
        ((A e.x).slide H (g e.x) e.x y ((e.p*a) % (A e.x).period) j)
        ((B (e.y H)).slide H (g' (e.y H)) (e.y H) (y + (Real.log e.q-Real.log e.p))
          ((e.q*a) % (B (e.y H)).period) j') - L|
  have hbad : ∀ᶠ e in (V : Filter E396Jump), ∃ a y, R e a y := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with e h
    push Not at h
    obtain ⟨a,ha,y,hy,hh⟩ := h
    exact ⟨a,y,ha,hy,hh⟩
  choose! a y h using fun e (he : ∃ a y, R e a y) => he
  have hb : ∀ᶠ e in (V : Filter E396Jump), R e (a e) (y e) := hbad.mono h
  have ht := s.slide_transfer r hH hw hπ hp hq hπ' hp' hq' hX hi hr hv hv' hg he
    (a:=a) (y:=y) (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1) j j'
  obtain ⟨e,he,h⟩ := (hb.and (Metric.tendsto_nhds.mp ht _ hε)).exists
  rw [Real.dist_eq] at h
  exact he.2.2.not_gt h
end
end

                     
section
open Filter Finset Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_dist_close {D : ℕ} {f g : E396Profile} {δ : ℝ}
    (hf : E396Profile.Unit f) (hg : E396Profile.Unit g)
    (hh : ∀ i t, |f i t-g i t| ≤ δ) (hD : 0 < D) :
    e396_profileDist D f g ≤ 2*δ := by
  refine (expect_le_expect (g:=fun _ => 2*δ) (s:=range D)
    (f:=fun i => e396_unitAvg ((f i-g i)*(f i-g i))) ?_).trans_eq
    (expect_const ⟨0,mem_range.mpr hD⟩ _)
  intro i _
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply e396_unitAvg_bound
  intro t
  change ‖(f i t - g i t) * (f i t - g i t)‖ ≤ 2*δ
  rw [Real.norm_eq_abs,abs_mul]
  have h : |f i t-g i t| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i t,hg i t])
  exact mul_le_mul h (hh i t) (abs_nonneg _) (by norm_num)

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {U : Ultrafilter E396Site} {i : Fin P.c} {d j : ℕ} {δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Mesh.Frame.NearTrial (B : E396Mesh.Frame P)
    (d : ℕ) (x : E396Site) (i : Fin P.c) (j : ℕ) (δ : ℝ) : Prop :=
  ∀ b : Fin (x.X^P.G.slideExp (P.exponent d)), ∀ t ∈ x.subcell H b,
    ∀ a ∈ e396_sel_units (B.D i x),
      e396_profileDist (B.D i x)
        (B.profile i x (x.cut H (x.X^P.G.slideExp (P.exponent d)) (b.val+1)) a)
        (B.model i x t a j) ≤ 8*δ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.Fits.near_trial (hf : B.Fits U i)
    (hX : Tendsto E396Site.X (U : Filter E396Site) atTop)
    (hbox : ∀ᶠ x in (U : Filter E396Site), x ∈ E396Site.box H x.X)
    (hv : ∀ N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
      (B.A i x).Valid x.X (P.exponent d) N k)
    (hδ : 0 < δ) (hj : P.error i U j < δ) :
    ∀ᶠ x in (U : Filter E396Site), B.NearTrial d x i j δ := by
  filter_upwards [hf j δ hδ,hbox,hX.eventually (P.G.slide_close (P.exponent d) j δ hδ),
    hv 1 1 zero_lt_one] with x hf hx hs hv
  intro b t ht a ha
  let c := x.cut H (x.X^P.G.slideExp (P.exponent d)) (b.val+1)
  have hc : c ∈ x.subcell H b := ⟨ht.1.trans_le ht.2,le_rfl⟩
  have he := (abs_lt.mp (hf c (x.subcell_subset H b hc) a ha)).2
  have hmid : e396_profileDist (B.D i x) (B.model i x c a j) (B.model i x t a j) ≤ 2*δ :=
    e396_mesh_dist_close (B.model_unit _ _ _ _ _) (B.model_unit _ _ _ _ _)
      (hs H x hx b c t hc ht (P.g i x) (B.A i x) (P.small i x) hv.height a) hv.pos
  exact (e396_profileDist_triangle _ _ (B.model i x c a j) _).trans
    (by linarith only [he,hj,hmid])
end
end

                       
section
open Filter Finset Topology
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_dist_chain {D : ℕ} {f g h k : E396Profile} {δ ε L : ℝ}
    (hx : e396_profileDist D f g ≤ 8*δ)
    (hy : e396_profileDist D k h ≤ 8*δ)
    (hz : |e396_profileDist D g h - L| < δ)
    (hL : L ≤ 4*δ) (hε : 68*δ ≤ ε) : e396_profileDist D f k < ε := by
  rw [e396_profileDist_comm] at hy
  linarith only [hx,hy,(abs_lt.mp hz).2,hL,hε,
    e396_profileDist_triangle D f g k,e396_profileDist_triangle D g h k]

variable {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {e : E396Jump} {i j : Fin P.c} {d k l : ℕ} {δ ε L : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.close_of_near_trials
    (hx : B.NearTrial d e.x i k δ) (hy : B.NearTrial d (e.y H) j l δ)
    (hD : B.D i e.x = B.D j (e.y H)) (hpq : Nat.Coprime (e.p*e.q) (B.D i e.x))
    (hz : ∀ a ∈ e396_sel_units (B.D i e.x), ∀ t ∈ e.x.cell H,
      |e396_profileDist (B.D i e.x)
        (B.model i e.x t (e.p*a % B.D i e.x) k)
        (B.model j (e.y H) (t + (Real.log e.q - Real.log e.p)) (e.q*a % B.D j (e.y H)) l)
        - L| < δ)
    (hL : L ≤ 4*δ) (hε : 68*δ ≤ ε) : B.CloseJump d e i j ε := by
  refine ⟨hD,hpq,?_⟩
  intro b c t ht ht' a ha
  obtain ⟨hp,hq⟩ := Nat.coprime_mul_iff_left.mp hpq
  have hx' := hx b t ht _ (e396_sel_mul_mem hp ha)
  have hy' := hy c _ ht' (e.q*a % B.D i e.x) (by rw [← hD]; exact e396_sel_mul_mem hq ha)
  have hz' := hz a ha t (e.x.subcell_subset H b ht)
  rw [← hD] at hy' hz'
  exact e396_mesh_dist_chain hx' hy' hz' hL hε
end
end

                      
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ} {M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Tracked.sel_jumps_of_close
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ)
    (hm : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X)
    (hnear : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∃ L : ℕ, ∀ᶠ x in (U : Filter E396Site), ∀ b : Fin (P.J d x.X),
        ∀ i ∈ P.S x, ∀ a ∈ e396_sel_units (B.D i x), ((C x.X).near x b i a).card ≤ L)
    (hclose : ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ e in (V : Filter E396Jump), ∃ σ : ↥(P.S e.x) ≃ ↥(P.S (e.y H)),
        ∀ i, B.CloseJump d e i.val (σ i).val ε) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ e in (V : Filter E396Jump), P.SelJump (M e.x.X) B.D (C e.x.X).ψ e ε := by
  filter_upwards [hQ.ae_jump_x hH hnear,hQ.ae_jump_y hH hnear,hQ.ae_jump_x hH hm,
    hQ.ae_jump_x hH ht.lift.valid,hclose] with V hx hy hm hv hc ε he
  obtain ⟨L,hx⟩ := hx
  obtain ⟨L',hy⟩ := hy
  specialize hv 1 1 one_pos
  rw [Ultrafilter.coe_map,eventually_map] at hx hy hm hv
  obtain ⟨δ,hδ,heδ⟩ := e396_sel_delta (max L L') hρ he
  filter_upwards [hx,hy,hm,hv,hc δ hδ] with e hx hy hm hv hs
  obtain ⟨σ,hs⟩ := hs
  exact (C e.x.X).selJump hρ (fun i => ⟨(hv i).pos,hm i⟩) hx hy σ hs heδ
end
end

                
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d X J K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {δ ε ρ : ℝ} {M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.sel_sites
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ K X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ) (hr : 4*ρ < P.τ)
    (hm : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X) (he : 0 < ε) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ K in atTop, ∀ᶠ x in (U : Filter E396Site),
      P.SelSite (M x.X) B.D (C K x.X).W (C K x.X).ψ x (2*Real.sqrt ρ + ε) := by
  filter_upwards [hc.coverage ht C hρ hm,ae_all_iff.mpr (fun k => hc.ae_selSite ht (C k) hm hρ hr)]
    with U h h'
  filter_upwards [h] with K hK
  filter_upwards [hK,h' K ε he] with x hx h'
  exact h' hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.stage_of_control
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]
    (C : ∀ K X, E396Mesh.Book B X (P.J d X) K (M X) ρ)
    (hρ : 0 < ρ) (he : 0 < ε) (hr : 2*Real.sqrt ρ ≤ ε/4)
    (hsize : ∀ᶠ X in w.base, ((M X:ℝ)+1)^2 ≤ (X:ℝ)^δ)
    (hs : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, ∀ᶠ K in atTop, ∀ᶠ x in (U : Filter E396Site),
      P.SelSite (M x.X) B.D (C K x.X).W (C K x.X).ψ x (2*Real.sqrt ρ + ε/4))
    (hj : ∀ K, ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ e in (V : Filter E396Jump), P.SelJump (M e.x.X) B.D (C K e.x.X).ψ e ε) :
    ∀ᶠ X in w.base, E396Mesh.Stage hH hQ P.mean X (P.J d X) δ ε := by
  let a := 2*Real.sqrt ρ + ε/4
  let b := ε/2
  let S (K : ℕ) (x : E396Site) := P.SelSite (M x.X) B.D (C K x.X).W (C K x.X).ψ x a
  obtain ⟨K,hK⟩ := (hH.sites.threshold S hs (show 0 < ε/8 by positivity)).exists
  let J (e : E396Jump) := P.SelJump (M e.x.X) B.D (C K e.x.X).ψ e b
  have hb : 0 < b := half_pos he
  have hJ : ∀ᶠ X in w.base, (hQ.jumps hH).avg X (fun e => if J e then 0 else 1) < ε/8 := by
    exact ((hQ.jumps hH).threshold (fun _ => J)
      ((hj K).mono fun _ hv => Eventually.of_forall fun _ => hv b hb)
      (show 0 < ε/8 by positivity)).exists.choose_spec
  let r (x : E396Site) := if S K x then a else (2:ℝ)
  let s (e : E396Jump) := if J e then b else (4:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  filter_upwards [hsize,hH.site_tags,hH.sites.avg_const a,(hQ.jumps hH).avg_const b,hK,hJ]
    with X hx hT hA hB hK hJ
  apply E396Mesh.Selection.stage (M:=M X) (D:=B.D) (A:=(C K X).A) (T:=(C K X).T)
    (d:=(C K X).D) (W:=(C K X).W) (ψ:=(C K X).ψ) (r:=r) (s:=s)
  refine ⟨hx,(C K X).tags hT,fun j => (C K X).period j.val j.property,?_,?_,?_,?_,
    ?_,?_,hH.sites.penalty (S K) (a:=a) (b:=2) (ε:=ε)
      ha (by norm_num) (by unfold a; linarith only [hr]) hA hK,
    ?_,?_,(hQ.jumps hH).penalty J hb.le le_rfl le_rfl hB hJ⟩
  · intro j h n _
    exact (C K X).unit _ j.property n _
  · intro j n _
    exact ((C K X).p j.val n).continuous.comp (e396_unslide_continuous _)
  · intro x _ b i _ a _ _
    exact (C K X).sum_le hρ x b i a
  · intro x hx b i _ a _ _ j h
    exact (C K X).support_eq hρ x hx b i a j h
  · intro x _
    unfold r
    split <;> first | assumption | norm_num
  · intro x hx
    obtain ⟨rfl,_⟩ := (E396Site.mem_box H X x).mp hx
    unfold r
    split
    · exact Or.inr ‹S K x›
    exact Or.inl le_rfl
  · intro e _
    unfold s
    split <;> first | exact hb.le | norm_num
  · intro e hx _
    obtain ⟨rfl,_⟩ := (E396Site.mem_box H X e.x).mp ((E396Jump.mem_box H Q X e).mp hx).1
    unfold s
    split
    · exact Or.inr ‹J e›
    exact Or.inl le_rfl
end
end

                      
section
open Filter Finset Topology
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {d : ℕ} {U : Ultrafilter E396Site} {V : Ultrafilter E396Jump}
    {f : E396Site → ℕ → ℝ} {i j : Fin P.c}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Frame.SiteData (B : E396Mesh.Frame P) (d : ℕ)
    (U : Ultrafilter E396Site) : Prop where
  level : Tendsto E396Site.X (U : Filter E396Site) atTop
  inside : ∀ᶠ x in (U : Filter E396Site), x ∈ E396Site.box H x.X
  valid : ∀ i N k, 0 < N → ∀ᶠ x in (U : Filter E396Site),
    (B.A i x).Valid x.X (P.exponent d) N k
  fits : ∀ i, (∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) → B.Fits U i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.SiteData.near (h : B.SiteData d U) (hp : P.Has d f U)
    (hi : ∀ᶠ x in (U : Filter E396Site), i ∈ P.S x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, P.error i U k < δ ∧ ∀ᶠ x in (U : Filter E396Site), B.NearTrial d x i k δ := by
  obtain ⟨k,hk⟩ := hp.small hi δ hδ
  exact ⟨k,hk,(h.fits i hi).near_trial h.level h.inside (h.valid i) hδ hk⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Mesh.Frame.JumpData (B : E396Mesh.Frame P) (w : E396Window)
    (d : ℕ) (V : Ultrafilter E396Jump) : Prop where
  left : B.SiteData d (V.map E396Jump.x)
  right : B.SiteData d (V.map (E396Jump.y H))
  level : Tendsto (fun e => e.x.X) (V : Filter E396Jump) w.base
  room : ∀ᶠ e in (V : Filter E396Jump), e.Room H
  along : ∀ l, ∀ᶠ e in (V : Filter E396Jump), ∀ i ∈ P.S e.x, ∀ j ∈ P.S (e.y H),
    P.G.jetEdge l H e (P.g i e.x) (P.g j (e.y H)) →
    (B.A i e.x).Along (B.A j (e.y H)) d l H e (P.g i e.x) (P.g j (e.y H))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.JumpData.inside (h : B.JumpData w d V) :
    ∀ᶠ e in (V : Filter E396Jump), e.x.i < e.x.width H := by
  have hh := h.left.inside
  rw [Ultrafilter.coe_map,eventually_map] at hh
  exact hh.mono fun e he => ((E396Site.mem_box H e.x.X e.x).mp he).2.2

variable {s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H)}
    {r : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.JumpData.along_of_match (h : B.JumpData w d V)
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (hi : ∀ᶠ x in (V.map E396Jump.x : Filter E396Site), i ∈ P.S x)
    (hj : ∀ᶠ x in (V.map (E396Jump.y H) : Filter E396Site), j ∈ P.S x)
    (hm : P.G.Match P.G V (E396Jump.len H) (s.path (P.path i)) (r.path (P.path j))) :
    ∃ l, ∀ᶠ e in (V : Filter E396Jump),
      (B.A i e.x).Along (B.A j (e.y H)) d l H e (P.g i e.x) (P.g j (e.y H)) := by
  obtain ⟨l,hl⟩ := (P.G.jetEdge_eventually H P.g h.inside hπ hp hq hπ' hp' hq' i j).exists
  refine ⟨l,?_⟩
  rw [Ultrafilter.coe_map,eventually_map] at hi hj
  filter_upwards [h.along l,hl,hi,hj] with e he hl hi hj
  exact he i hi j hj (hl.1.mpr hm)
end
end

                      
section
open Filter Finset Topology
noncomputable section

variable {w : E396Window} {H : ℕ → ℕ} {P : E396Mesh.Field H} {B : E396Mesh.Frame P}
    {d : ℕ} {V : Ultrafilter E396Jump} {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {i j : Fin P.c} {A C : Finset (Fin P.c)}
    {s : E396Sample (V.map E396Jump.x) (E396Site.len H) V (E396Jump.len H)}
    {r : E396Sample (V.map (E396Jump.y H)) (E396Site.len H) V (E396Jump.len H)}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Frame.JumpData.close_of_match (h : B.JumpData w d V)
    (hH : w.superScale H) (hw : ∀ i, P.G.w i < d)
    (hf : E396UnitBound f) (hv : E396UnitBound v)
    (hπ : s.π = E396Jump.x) (hp : s.p = E396Jump.p) (hq : s.q = E396Jump.left H)
    (hπ' : r.π = E396Jump.y H) (hp' : r.p = E396Jump.q) (hq' : r.q = E396Jump.right H)
    (hs : s.Structured d f v) (hr : r.Structured d f v) (he : E396Distance V (E396Jump.len H) v v = 0)
    (hA : ∀ᶠ x in (V.map E396Jump.x : Filter E396Site), P.S x = A)
    (hC : ∀ᶠ x in (V.map (E396Jump.y H) : Filter E396Site), P.S x = C)
    (p : P.G.Packets d P.τ (V.map E396Jump.x) (E396Site.len H) f A P.path P.z)
    (q : P.G.Packets d P.τ (V.map (E396Jump.y H)) (E396Site.len H) f C P.path P.z)
    (hi : i ∈ A) (hj : j ∈ C)
    (hm : P.G.Match P.G V (E396Jump.len H) (s.path (P.path i)) (r.path (P.path j)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ e in (V : Filter E396Jump), B.CloseJump d e i j ε := by
  let δ := ε/100
  have hδ : 0 < δ := by unfold δ; positivity
  have hi' : ∀ᶠ x in (V.map E396Jump.x : Filter E396Site), i ∈ P.S x :=
    hA.mono fun _ hx => by rwa [hx]
  have hj' : ∀ᶠ x in (V.map (E396Jump.y H) : Filter E396Site), j ∈ P.S x :=
    hC.mono fun _ hx => by rwa [hx]
  obtain ⟨l,hl⟩ := h.along_of_match hπ hp hq hπ' hp' hq' hi' hj' hm
  obtain ⟨a,ha,ha'⟩ := h.left.near (f:=f) ⟨A,hA,p⟩ hi' hδ
  obtain ⟨b,hb,hb'⟩ := h.right.near (f:=f) ⟨C,hC,q⟩ hj' hδ
  have hdist : E396Distance V (E396Jump.len H) (s.read (P.trial i a)) (r.read (P.trial j b)) ≤ 4*δ :=
    (p.cross_distance q hf hf hv hv hs hr he hi hj hm (P.G.trial_sees _ _ _ a)
      (P.G.trial_sees _ _ _ b)).trans (show 2*(P.error i (V.map E396Jump.x) a + P.error j (V.map (E396Jump.y H)) b) ≤ 4*δ from
        by linarith only [ha,hb])
  have hm' := s.slide_transfer_unif r (g:=P.g i) (g':=P.g j) (A:=B.A i) (B:=B.A j)
    hH (fun u => (hw u).le) hπ hp hq hπ' hp' hq' h.level h.inside h.room
    (h.left.valid i) (h.right.valid j) (q.strong j hj) hl a b δ hδ
  rw [Ultrafilter.coe_map,eventually_map] at ha' hb'
  filter_upwards [ha',hb',hl,hm'] with e hx hy he hm
  exact E396Mesh.Frame.close_of_near_trials (e:=e) (δ:=δ) (ε:=ε) hx hy he.1 he.2.1 hm hdist
    (by unfold δ; linarith only [hε])
end
end

                     
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
variable [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)]

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Tracked.site_data (ht : E396Mesh.Tracked hH hQ d P B) :
    ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ, B.SiteData d U := by
  filter_upwards [hH.sites.ae_level,hH.sites.ae_box,ht.lift.valid,ht.fits] with U hX hb hv hf
  exact ⟨hX.mono_right w.cofinal,hb,fun i N k hN => (hv N k hN).mono fun _ h => h i,hf⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Tracked.jump_data (ht : E396Mesh.Tracked hH hQ d P B) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, B.JumpData w d V := by
  filter_upwards [hQ.ae_jump_x hH ht.site_data,hQ.ae_jump_y hH ht.site_data,
    (hQ.jumps hH).ae_level,hQ.ae_jump_room hH,ht.lift.along] with V hx hy hX hr ha
  exact ⟨hx,hy,hX,hr.mono fun _ h => h.1,ha⟩

                                                                                   
                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.close_jumps (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ e in (V : Filter E396Jump), ∃ σ : ↥(P.S e.x) ≃ ↥(P.S (e.y H)),
        ∀ i, B.CloseJump d e i.val (σ i).val ε := by
  filter_upwards [ht.jump_data,hc.samples,hQ.ae_jump_x hH hc.packets,hQ.ae_jump_y hH hc.packets]
    with V h hs hL hR ε hε
  obtain ⟨s,r,hπ,hp,hq,hπ',hp',hq',hs,hr⟩ := hs
  obtain ⟨A,hA,p⟩ := hL
  obtain ⟨C,hC,q⟩ := hR
  have he : E396Distance V (E396Jump.len H) v v = 0 := by
    simp [E396Distance,E396Inner]
    exact tendsto_const_nhds.limUnder_eq
  obtain ⟨σ,hσ⟩ := p.cross_equiv q P.pos.le hc.weight hc.unit hc.jump hc.jump hs hr he
  have hm : ∀ᶠ e in (V : Filter E396Jump), ∀ i : ↥A, B.CloseJump d e i.val (σ i).val ε :=
    eventually_all.mpr fun i => h.close_of_match hH hc.weight hc.unit hc.jump hπ hp hq hπ' hp' hq'
      hs hr he hA hC p q i.property (σ i).property (hσ i) ε hε
  rw [Ultrafilter.coe_map,eventually_map] at hA hC
  filter_upwards [hA,hC,hm] with e ha hc hm
  rw [ha,hc]
  exact ⟨σ,hm⟩
end
end
