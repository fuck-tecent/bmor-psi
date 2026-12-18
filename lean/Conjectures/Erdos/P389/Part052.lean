import Conjectures.Erdos.P389.Part051


                   
section
open Filter Finset Topology MeasureTheory
open scoped BigOperators
noncomputable section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {d K : ℕ} {Q : ℕ → Finset ℕ}
    {hH : w.superScale H} {hQ : w.StableBand F H R Q}
    {f : E396Site → ℕ → ℝ} {v : E396Jump → ℕ → ℝ}
    {P : E396Mesh.Field H} {B : E396Mesh.Frame P} {ρ : ℝ} {M : ℕ → ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Mesh.Choice.sel_jumps
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P)
    (ht : E396Mesh.Tracked hH hQ d P B)
    (C : ∀ X, E396Mesh.Book B X (P.J d X) K (M X) ρ) (hρ : 0 < ρ) (hr : 4*ρ < P.τ)
    (hm : ∀ᵐ (U : Ultrafilter E396Site) ∂hH.sites.μ,
      ∀ᶠ x in (U : Filter E396Site), ∀ i, B.D i x ≤ M x.X) :
    ∀ᵐ (V : Ultrafilter E396Jump) ∂(hQ.jumps hH).μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ e in (V : Filter E396Jump), P.SelJump (M e.x.X) B.D (C e.x.X).ψ e ε :=
  ht.sel_jumps_of_close C hρ hm (hc.bound_near ht C hρ hr) (hc.close_jumps ht)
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
theorem E396Mesh.Choice.input
    [MeasurableSpace (Ultrafilter E396Site)] [BorelSpace (Ultrafilter E396Site)]
    [MeasurableSpace (Ultrafilter E396Jump)] [BorelSpace (Ultrafilter E396Jump)] (hc : E396Mesh.Choice hH hQ d f v P) (hs : w.slowScale H) :
    E396Mesh.Input hH hQ P.mean := by
  obtain ⟨B,ht⟩ := hc.track hs
  intro ε he
  let ρ := min (P.τ/8) ((ε/8)^2)
  have hρ : 0 < ρ := lt_min (div_pos P.pos (by norm_num)) (by positivity)
  have hr : 4*ρ < P.τ := by
    have := min_le_left (P.τ/8) ((ε/8)^2)
    unfold ρ
    linarith only [this,P.pos]
  have hsqrt : 2*Real.sqrt ρ ≤ ε/4 := by
    have h : Real.sqrt ρ ≤ ε/8 := (Real.sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩)
    linarith
  refine ⟨P.G.slideExp (P.exponent d),?_⟩
  intro δ hδ
  obtain ⟨M,hM,hm⟩ := ht.periods hδ
  let C (K X : ℕ) := Classical.choice (B.book X (P.J d X) K (M X) hρ)
  exact E396Mesh.Choice.stage_of_control C hρ he hsqrt hM
    (hc.sel_sites ht C hρ hr hm (by positivity)) (fun K => hc.sel_jumps ht (C K) hρ hr hm)

                                                                 
                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_carry_all : carryInput := by
  let := E396Law.instMeasurableUltrafilter E396Site
  have : BorelSpace (Ultrafilter E396Site) := E396Law.instBorelUltrafilter E396Site
  let := E396Law.instMeasurableUltrafilter E396Jump
  have : BorelSpace (Ultrafilter E396Jump) := E396Law.instBorelUltrafilter E396Jump
  apply carryInput_of_mesh
  intro w H R F d Q hH hQ f v P hc hs _
  exact hc.input hs


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rowGood_block (K : ℕ) :
    ∃ N, K < N ∧ SmallPrimeCond K N ∧
      ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i) :=
  carryBlock_of_input e396_carry_all K
end
end
