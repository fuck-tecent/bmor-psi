import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle042
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle050
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle051

section
namespace SmoothPred.M3
open Finset Real SmoothPred.M6Elimination SmoothPred.M2GateFibre
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 1800000 in
theorem major_only_norm {B : ℝ} (hb : 81 ≤ B) (hqp : (q:ℝ) ≤ B^(1/300:ℝ))
    {d : ℕ} (hN : N=q*d) (hn : B^10 ≤ (N:ℝ))
    (T : ℕ) (hcut : (T:ℝ)/(N:ℝ)≤ B^(1/300:ℝ)/B)
    (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (L R : Finset (V×ZMod N)) (K J ε τ C : ℝ)
    (hK : 0≤K) (hJ : 0≤J) (hε : 0≤ε) (hτ : 0≤τ)
    (hC : 0≤C) (hkb : K ≤ B) (hjb : J ≤ B^2) (htb : τ ≤ 2*C/B^24)
    (hlb : sqrt ((L.card:ℝ)*(R.card:ℝ)) ≤ B^3)
    (hvb : (Fintype.card (V×ZMod N):ℝ) ≤ B^15)
    (hw : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2‖≤K)
    (hz : ∀ x y, x∉L ∨ y∉R → W x.1 y.1 x.2 y.2=0)
    (hJact : ∀ x∈L, ∀ y∈R,
      |((cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs:ℤ):ℝ)|≤J)
    (hτact : ∀ x y : V×ZMod N, ‖W x.1 y.1 x.2 y.2-cutBoth T (W x.1 y.1) x.2 y.2‖≤τ)
    (hPhysical : ∀ i ∈ rationalGroups (B^(1/300:ℝ)),
      ‖majorGroupMatrix geo c u v W i.1 i.2 (B^(1/300:ℝ)/B)‖≤ε)
    : ‖∑ mr ∈ rationalGroups (B^(1/300:ℝ)),
       exactMajorGroup q B (B^(1/300:ℝ)) (baseCycle geo c u v W)
        (fun x y => cycleDet geo x.1 y.1) (fun x => x.2.valMinAbs) mr‖ ≤
       ε + 2*(2+2*Real.pi+2*C)/B^2 := by
  let P := B^(1/300:ℝ)
  have hb0 : 0 < B := by linarith
  have hp : 0 ≤ P := by unfold P; positivity
  have hq := NeZero.pos q
  obtain ⟨hcard,hsep,hgap⟩ := actual_group_parameters hb hq hqp
  let I := ↥(rationalGroups P)
  have hg (i : I) := (mem_rationalGroups hp).mp i.property
  have hmain := exact_major_groups_norm hN (fun i : I => i.val.1) (fun i : I => i.val.2)
    (fun i => (hg i).1) (fun i => (hg i).2.2.1)
    (fun i j hij => rationalGroups_distinct hp i.property j.property
      (fun he => hij (Subtype.ext he)))
    (div_nonneg hp hb0.le) hsep (fun i j _ => hgap i j) T hcut
    geo c u v W L R K J ε τ hK hJ hε hτ hw hz hJact hτact (fun i => hPhysical _ i.property)
  have hb1 : 1 ≤ B := by linarith only [hb]
  have hpB : B^(1/300:ℝ) ≤ B := by
    simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1/300:ℝ) ≤ 1)
  have he := combined_errors hb1 (Nat.cast_nonneg q) (hqp.trans hpB) hn
    (by positivity : 0 ≤ 2*C) hK hkb hJ hjb (sqrt_nonneg _) hlb (Nat.cast_nonneg _)
    hcard (Nat.cast_nonneg _) hvb hτ htb
  rw [← Finset.sum_coe_sort]
  exact hmain.trans (add_le_add le_rfl he)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.D5
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open SmoothPred.M1WindowBound SmoothPred.M1WindowMesh SmoothPred.M1Energy
open scoped Matrix Matrix.Norms.L2Operator Classical ContDiff
noncomputable section

set_option maxHeartbeats 650000 in
theorem scaled_budget {B e E : ℝ} (hB : 1≤B) (he : 0≤e) (h : e≤E) : B⁻¹*e≤E :=
  (mul_le_of_le_one_left he (inv_le_one_of_one_le₀ hB)).trans h

set_option maxHeartbeats 650000 in
theorem physical_major_total (w : PhysicalVec→PhysicalX→PhysicalX→ℂ) (R₀ a b P₀ : ℝ) (ha : 0<a)
    (hw : ContDiff ℝ ∞ (fun e : PhysicalVec × PhysicalX × PhysicalX => w e.1 e.2.1 e.2.2))
    (hs : ∀ p x y, w p x y ≠ 0 → x∈rect R₀ a b ∧ y∈rect R₀ a b) :
    ∃ C₀ D : ℝ, 0<C₀ ∧ 0≤D ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {N q d : ℕ} [NeZero N] [NeZero q] (hN : N=q*d)
      (L H : Finset (V × ZMod N)),
      ∀ (c : (ZMod q)ˣ) (u v : Vec q), det u v=1 →
      ∀ (geo : V → ℤ × ℤ), Function.Injective geo →
      ∀ (A C B : ℝ), 0<A → 0<C → A*C=B →
      ∀ (p : PhysicalVec) (σ τ S M₀ C₁ U J ε : ℝ),
        81≤B → B^((1:ℝ)/10)≤A → B^((1:ℝ)/10)≤C →
        ‖p‖≤P₀ → 0≤S → 0≤M₀ → 0≤C₁ →
        (∀ x y, ‖w p x y‖≤M₀) →
        (∀ x : PhysicalX×PhysicalX, ‖fderiv ℝ (Function.uncurry (w p)) x‖≤C₁) →
        WindowCertificate (B^(1/300:ℝ)) (physicalW (w p) p τ) σ →
        (∀ i ∈ L ∪ H, pointBound S (anchor A C B (cyclePos geo i))) →
        (∀ j ∈ rationalGroups (B^(1/300:ℝ)), ∀ i ∈ L ∪ H, ∀ x, x∈gridCell (q*j.1) A C B (cyclePos geo i) → pointBound S x) →
        (∀ j ∈ rationalGroups (B^(1/300:ℝ)), ∀ i ∈ L ∪ H, jointlyCoprime q (ringRow (q*j.1) (cyclePos geo i)).1) →
        b<(N:ℝ)/B/2 → (q:ℝ)≤B^(1/300:ℝ) → (q:ℝ)≤B → N=q*⌈B^10⌉₊ →
        0≤U → B⁻¹*M₀≤B → J≤B^2 → D*(1+|τ|)^28800 ≤ U*B^48 →
        sqrt ((L.card:ℝ)*(H.card:ℝ)) ≤ B^3 → (Fintype.card (V×ZMod N):ℝ) ≤ B^15 →
        0≤J → 0≤ε →
        (∀ x y : V × ZMod N, x∉L ∨ y∉H → physicalTable geo A C B (w p) p τ x.1 y.1 x.2 y.2=0) →
        (∀ x∈L, ∀ y∈H, |((cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs:ℤ):ℝ)|≤J) →
        (∀ i ∈ rationalGroups (B^(1/300:ℝ)), C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*physicalMeshError (q*i.1) B (B^(1/300:ℝ)) a P₀ S τ M₀ C₁*
            (sqrt (L.card:ℝ)*sqrt (H.card:ℝ)) ≤ ε) →
        let W := physicalTable (N:=N) geo A C B (w p) p τ
        ‖∑ mr ∈ rationalGroups (B^(1/300:ℝ)),
          exactMajorGroup q B (B^(1/300:ℝ)) (baseCycle geo c u v W)
            (fun x y => cycleDet geo x.1 y.1) (fun x => x.2.valMinAbs) mr‖ ≤
          ε+2*(2+2*Real.pi+2*U)/B^2 := by
  obtain ⟨C₀,hC₀,hop⟩ := physical_operator_uniform
  obtain ⟨D,hD,hcut⟩ := joint_cycle_cutoff w R₀ a b P₀ ha hw hs 28800
  refine ⟨C₀,D,hC₀,hD,?_⟩
  intro V iV dV N q d iN iq hN L H c u v huv geo hg A C B hA hC hprod
    p σ τ S M₀ C₁ U J ε hb81 hA1 hC1 hp hS hM hC₁ hwm hDV hcert hi hx hprim hb hqp hqb hNval hU hkb hjb hder hlb hvb hJ hε hz hJact hbudget
  dsimp only

  have hB : 0<B := by linarith only [hb81]
  have hB1 : 1≤B := by linarith only [hb81]
  let Q := B^(1/300:ℝ)
  have hwd : Differentiable ℝ (Function.uncurry (w p)) := by
    have he : ContDiff ℝ ∞ (fun x : PhysicalX × PhysicalX => (p,x)) := contDiff_const.prodMk contDiff_id
    exact (hw.comp he).differentiable (by simp)
  have hQ : 0≤Q := by unfold Q; positivity
  obtain ⟨N',T,hn',_,_,hT,hn,_,hte,hbound⟩ := actual_cut_choice (by linarith only [hb81] : 2≤B) (NeZero.pos q) hqb
  have he : N'=N := hn'.trans hNval.symm
  clear hn'
  subst N'
  have hτ := hbound (D*(1+|τ|)^28800) U
    (mul_nonneg hD (pow_nonneg (by positivity) _)) hU hder
  refine major_only_norm hb81 hqp hN hn T hte geo c u v
    (physicalTable geo A C B (w p) p τ) L H (B⁻¹*M₀) J ε (2*U/B^24) U (by positivity) hJ hε
    (by positivity) hU hkb hjb le_rfl hlb hvb ?_ hz hJact ?_ ?_
  · intro x y
    unfold physicalTable cycleWeight physicalW M1Operator.actualWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le,norm_mul,M1Oscillation.osc_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (hwm _ _) (by positivity)
  · intro x y
    unfold physicalTable
    rw [cutBoth_scaled,← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hB.le]
    have hn0 : 0 ≤ (N:ℝ)+(N:ℝ)^2 := by positivity
    have hey := mul_nonneg hD (pow_nonneg (by positivity : 0 ≤ 1+|τ|) 28800)
    have htn := div_nonneg
      (mul_nonneg hn0 (mul_nonneg hey (pow_nonneg (abs_nonneg (1/B)) 28800)))
      (pow_nonneg (by positivity : (0:ℝ)≤4*(T:ℝ)/(N:ℝ)) 28800)
    refine le_trans ?_ (scaled_budget hB1 htn hτ)
    exact mul_le_mul_of_nonneg_left (hcut p hp τ V geo A C B hB N hb T hT x y) (by positivity)
  · rintro ⟨m,r⟩ hir
    have hm := (mem_rationalGroups hQ).mp hir
    letI : NeZero m := ⟨hm.1.ne'⟩
    refine (hop L H (m:=m) (R:=q*m) hN rfl c r hm.2.2.2 u v huv geo hg A C B Q hA hC hprod
      (w p) p σ τ a P₀ S M₀ C₁ hB1 hA1 hC1 ha hp hS hM hC₁
      (fun x y h => ⟨(hs p x y h).1.2.1,(hs p x y h).2.2.1⟩) hwm hwd
      hDV hcert hi (hx (m,r) hir) (hprim (m,r) hir) (majorGroupMatrix geo c u v (physicalTable (N:=N) geo A C B (w p) p τ) m r (Q/B)) ?_ (fun _ _ _ _ => rfl)).trans (hbudget (m,r) hir)
    intro x y h
    exact (congrArg (fun z : ℂ => z * cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) * realGroup q m r (Q/B) (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs)) (hz x y h)).trans (by simp)

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real Filter SmoothPred.M1WindowMesh
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N : ℕ} [NeZero N]

theorem active_card {B G T : ℝ} (hB : 1≤B) (hG : 0≤G) (hT : 0≤T)
    (hV : (Fintype.card V:ℝ) ≤ G*B) (K : Finset (V×ZMod N))
    (hK : ∀ i∈K, |(i.2.valMinAbs:ℝ)| ≤ T*B) :
    (K.card:ℝ) ≤ (G*(2*T+3))*B^2 := by
  have hB0 : 0<B := by linarith
  let t := ⌈T*B⌉₊
  have ht : (t:ℝ)≤T*B+1 := (Nat.ceil_lt_add_one (by positivity : 0≤T*B)).le
  have ht' : T*B≤(t:ℝ) := Nat.le_ceil _
  have h₁ := support_card_of_centered K t (fun i hi => by
    have h := (hK i hi).trans ht'
    rw [← Int.cast_abs] at h
    exact_mod_cast h)
  have h₁' : (K.card:ℝ) ≤ (Fintype.card V:ℝ)*(2*(t:ℝ)+1) := by exact_mod_cast h₁
  have h₂ : 2*(t:ℝ)+1≤(2*T+3)*B := by nlinarith only [ht,hB]
  exact (h₁'.trans (mul_le_mul hV h₂ (by positivity) (by positivity))).trans_eq (by ring)

theorem active_sqrt_card {B G T : ℝ} (hB : 1≤B) (hG : 0≤G) (hT : 0≤T)
    (hV : (Fintype.card V:ℝ) ≤ G*B) (L H : Finset (V×ZMod N))
    (hL : ∀ i∈L, |(i.2.valMinAbs:ℝ)| ≤ T*B)
    (hH : ∀ i∈H, |(i.2.valMinAbs:ℝ)| ≤ T*B) :
    sqrt (L.card:ℝ)*sqrt (H.card:ℝ) ≤ (G*(2*T+3))*B^2 := by
  have h := active_card hB hG hT hV L hL
  have h' := active_card hB hG hT hV H hH
  rw [← sqrt_mul (by positivity)]
  exact (sqrt_le_sqrt (mul_le_mul h h' (by positivity) (by positivity))).trans_eq
    (by rw [←pow_two,sqrt_sq (by positivity)])

theorem eventual_phase_lip {C₁ S : ℝ} (hc : 0≤C₁) (hS : 0≤S) :
    ∀ᶠ B : ℝ in atTop, ∀ τ : ℝ, |τ| ≤ 128*B^(1/3600:ℝ) →
      C₁+1*realPhaseLipschitz (1/2) 48 S τ ≤ B^(1/100:ℝ) := by
  let K := (2*Real.pi)*((2*(2*48)*(2*48*S)*(2*(1/2:ℝ)⁻¹))+((2*48*S)^2)*(2/(1/2:ℝ)^2))
  have hK : 0≤K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100-1/3600)).eventually_ge_atTop
      (C₁+128*K)] with B hB bud τ ht
  have hB0 : 0<B := by linarith
  have h1 : 1 ≤ B^(1/3600:ℝ) := one_le_rpow hB (by norm_num)
  have h := mul_le_mul_of_nonneg_right bud (by positivity : 0≤B^(1/3600:ℝ))
  rw [← rpow_add hB0,sub_add_cancel] at h
  refine le_trans ?_ h
  rw [show realPhaseLipschitz (1/2) 48 S τ = K*|τ| by unfold K realPhaseLipschitz; ring]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hc,mul_le_mul_of_nonneg_left ht hK]


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Real Filter SmoothPred.M1WindowMesh
open scoped Classical
noncomputable section

def activeMesh (G T S : ℝ) : ℝ := (2+4*Real.pi*1*(4*S+2))*(G*(2*T+3))

def activeCost (G T S C₀ D₁ : ℝ) : ℝ := C₀*D₁+activeMesh G T S

theorem activeMesh_nonneg {G T S : ℝ} (hG : 0≤G) (hT : 0≤T) (hS : 0≤S) :
    0≤activeMesh G T S := by unfold activeMesh; positivity

theorem activeCost_nonneg {G T S C₀ D₁ : ℝ} (hG : 0≤G) (hT : 0≤T) (hS : 0≤S)
    (hC : 0≤C₀) (hD : 0≤D₁) : 0≤activeCost G T S C₀ D₁ :=
  (add_nonneg) (mul_nonneg hC hD) (activeMesh_nonneg hG hT hS)

variable {V : Type*} [Fintype V] {N : ℕ} [NeZero N]

set_option maxHeartbeats 800000 in
theorem active_mesh_budget {B τ G T S C₁ : ℝ} {q m : ℕ}
    (hB : 1≤B) (hG : 0≤G) (hT : 0≤T) (hS : 0≤S) (hc : 0≤C₁)
    (hLip : C₁+1*realPhaseLipschitz (1/2) 48 S τ ≤ B^(1/100:ℝ))
    (hq : (q:ℝ)≤B^(1/300:ℝ)) (hm : (m:ℝ)≤B^(1/300:ℝ))
    (hV : (Fintype.card V:ℝ) ≤ G*B) (L H : Finset (V×ZMod N))
    (hL : ∀ i∈L, |(i.2.valMinAbs:ℝ)| ≤ T*B)
    (hH : ∀ i∈H, |(i.2.valMinAbs:ℝ)| ≤ T*B) :
    (q:ℝ)/B^2*physicalMeshError (q*m) B (B^(1/300:ℝ)) (1/2) 48 S τ 1 C₁*
      (sqrt (L.card:ℝ)*sqrt (H.card:ℝ)) ≤ activeMesh G T S*B^(-(1/600:ℝ)) := by
  have hB0 : 0<B := by linarith
  have hq' := hq.trans (rpow_le_rpow_of_exponent_le hB (by norm_num : (1/300:ℝ)≤1/100))
  have hR : ((q*m:ℕ):ℝ) ≤ (q:ℝ)*B^(1/300:ℝ) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  let δ := physicalMeshError (q*m) B (B^(1/300:ℝ)) (1/2) 48 S τ 1 C₁
  have hδ : 0≤δ := physicalMeshError_nonneg _ _ _ _ _ _ _ _ _ hB0.le (by positivity)
    (by norm_num) (by norm_num) hS (by norm_num) hc
  have hcost : (q:ℝ)*δ ≤ (2+4*Real.pi*1*(4*S+2))*B^(-(3:ℝ)/50) := by
    have h := mesh_power_budget hB (Nat.cast_nonneg q) (Nat.cast_nonneg (q*m)) hLip
      (by unfold realPhaseLipschitz; positivity) (by norm_num : (0:ℝ)≤1) hS hq' hR
    simpa only [δ,physicalMeshError,mul_assoc] using h
  have hs := active_sqrt_card hB hG hT hV L H hL hH
  calc
    _ ≤ (q:ℝ)/B^2*δ*((G*(2*T+3))*B^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (q:ℝ)*δ*(G*(2*T+3)) := by field_simp
    _ ≤ ((2+4*Real.pi*1*(4*S+2))*B^(-(3:ℝ)/50))*(G*(2*T+3)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = activeMesh G T S*B^(-(3:ℝ)/50) := by unfold activeMesh; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hB (by norm_num)) (activeMesh_nonneg hG hT hS)

end
end SmoothPred.M3

end


section
open Finset Real Filter
open scoped Classical Matrix Matrix.Norms.L2Operator ContDiff
noncomputable section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Count SmoothPred.V4.Actual
open SmoothPred.M3 SmoothPred.V5PhysicalCutoff SmoothPred.M1WindowMesh
open SmoothPred.M2PhysicalBridge SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

theorem main_plus_mesh {B q τ C₀ D₁ Mesh Z : ℝ}
    (hb : 0 < B) (hq : 0 < q) (hc : 0 ≤ C₀) (hd : 0 ≤ D₁) (hm : 0 ≤ Mesh)
    (hz : Z ≤ Mesh*B^(-(1/600:ℝ))) :
    C₀*q^(-(1:ℝ)/4000)*(D₁*(1+log (2+B^(1/300:ℝ)))*(1+|τ|)^(-(1/20:ℝ))) + Z ≤
      (C₀*D₁+Mesh)*ambientRate B q τ := by
  have hlog := Real.log_nonneg (show 1 ≤ 2+B^(1/300:ℝ) by
    linarith [rpow_nonneg hb.le (1/300:ℝ)])
  rw [add_mul]
  refine add_le_add ?_ (hz.trans (mul_le_mul_of_nonneg_left (ambientRate_lower _ _ _ hb hq) hm))
  unfold ambientRate
  rw [neg_div]
  calc
    _ = C₀*D₁*((q^(-(1/4000:ℝ))*(1+|τ|)^(-(1/20:ℝ)))*(1+log (2+B^(1/300:ℝ)))) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem ambient_estimate : AmbientEstimate := by
  obtain ⟨C₁,D₁,hC₁,hD₁,hderiv,hcert⟩ := uniform_cutoff_certificate
  obtain ⟨C₀,U₀,hC₀,hU₀,hphys⟩ := physical_major_total.{0} cutoff 2000000 (1/2) 3 48
    (by norm_num) packedCut_contDiff
    (fun p x y h => ⟨(cutoff_support p x y h).1,(cutoff_support p x y h).2.1⟩)
  let U := U₀*2^28800
  let R := activeCost 2000000000000 3 2000000 C₀ D₁
  have hU : 0 ≤ U := mul_nonneg hU₀ (pow_nonneg (by norm_num) _)
  have hR : 0 ≤ R := activeCost_nonneg (by norm_num) (by norm_num) (by norm_num) hC₀.le hD₁
  obtain ⟨B₀,hlarge⟩ := eventually_atTop.1 ((eventually_ge_atTop (20000000000000:ℝ)).and
    (eventual_derivative_scale.and (eventual_phase_lip hC₁ (by norm_num : (0:ℝ)≤2000000))))
  refine ⟨B₀,R+2*(2+2*Real.pi+2*U),by positivity,?_⟩
  intro K d D W q iq m ρ S T C τ a γ ha hb hq hτ N iN hN hn hu
  obtain ⟨hbL,hd,hLip⟩ := hlarge _ hb
  have hb81 : (81:ℝ) ≤ m.B := by linarith only [hbL]
  have hb1 : (1:ℝ) ≤ m.B := by linarith only [hb81]
  have hb0 := zero_lt_one.trans_le hb1
  have hq0 : (0:ℝ)<q := Nat.cast_pos.mpr (NeZero.pos q)
  have hqp := hq.trans (rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1:ℝ)/3600 ≤ 1/300))
  have hqb : (q:ℝ) ≤ m.B := hqp.trans (by
    simpa using rpow_le_rpow_of_exponent_le hb1 (by norm_num : (1:ℝ)/300 ≤ 1))
  let L := C.cycleSupport N
  have hL (i) (hi : i∈L) := (C.mem_cycleSupport i).mp hi
  let σ := D₁*(1+log (2+(m.B:ℝ)^(1/300:ℝ)))*(1+|τ|)^(-(1/20:ℝ))
  have he : 0 ≤ R*ambientRate m.B q τ :=
    mul_nonneg hR ((by positivity : 0 ≤ (m.B:ℝ)^(-(1/600:ℝ))).trans (ambientRate_lower _ _ _ hb0 hq0))
  have hcost (i : ℕ×ℕ) (hi : i ∈ rationalGroups ((m.B:ℝ)^(1/300:ℝ))) :
      C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
        (q:ℝ)/(m.B:ℝ)^2*physicalMeshError (q*i.1) m.B ((m.B:ℝ)^(1/300:ℝ))
          (1/2) 48 2000000 τ 1 C₁ * (sqrt (L.card:ℝ)*sqrt (L.card:ℝ)) ≤
        R*ambientRate m.B q τ := by
    have hmi := ((mem_rationalGroups (by positivity : 0 ≤ (m.B:ℝ)^(1/300:ℝ))).mp hi).2.1
    exact main_plus_mesh hb0 hq0 hC₀.le hD₁ (activeMesh_nonneg (by norm_num) (by norm_num) (by norm_num))
      (active_mesh_budget hb1 (by norm_num) (by norm_num) (by norm_num) hC₁
        (hLip τ hτ) hqp hmi C.geo_card L L hL hL)
  have hprim := C.primitive_on_support (N:=N)
  obtain ⟨hvb,hlb⟩ := C.cycle_volume hbL hu
  obtain ⟨_,hA,hC⟩ := C.area_pos
  have hd' := hd τ U₀ hU₀ hτ
  have hcert' := hcert C.windowLinear τ _ C.windowLinear_norm
    (one_le_rpow hb1 (by norm_num : (0:ℝ) ≤ 1/300))
  have hcut : (m.B:ℝ)⁻¹ * 1 ≤ m.B := by
    rw [mul_one]; exact (inv_le_one_of_one_le₀ hb1).trans hb1
  have hJ : (500000000000:ℝ)*m.B ≤ (m.B:ℝ)^2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hbL]) hb0.le
  apply le_trans _ (ambient_tail hb1 hq0 hU (τ:=τ) (R:=R))
  have hh := hphys hN L L ha.unit (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂)
    (C.modular_columns_det_one γ) Subtype.val Subtype.val_injective C.A₁ C.A₂ m.B hA hC C.area
    C.windowLinear σ τ 2000000 1 C₁ U (500000000000*(m.B:ℝ)) _ hb81 C.scale₁ C.scale₂
    C.windowLinear_norm (by norm_num) (by norm_num) hC₁ (cutoff_norm _) (hderiv _) hcert'
    C.anchor_on_support (fun j hj i hi => C.cycle_grid_bound hb1 hqp j hj i
      (by simpa only [union_idempotent] using hi)) hprim
    (period_fits hb81 hn) hqp hqb hN hU hcut hJ hd' hlb hvb (by positivity) he
    (C.cutoff_support_zero τ) (fun x hx y hy => C.cycle_support_gap x y hx hy) hcost
  exact hh

end SmoothPred.TransitionMarkFibre.MarkBox.VZone
namespace SmoothPred.Assembly

theorem completed_exact_goal : ExactGoal :=
  exactGoal_of_ambient SmoothPred.TransitionMarkFibre.MarkBox.VZone.ambient_estimate

end SmoothPred.Assembly
end

end
