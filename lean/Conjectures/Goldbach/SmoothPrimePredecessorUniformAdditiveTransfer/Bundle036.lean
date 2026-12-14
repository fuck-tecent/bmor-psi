import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle015
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle035

section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

theorem eventually_slice_bound (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+8 < d6ReuseExponent θ K / 4) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → SpacingData θ L Z Δ ε →
      deepFreq θ L α → (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.slicePair (marks θ L) d V α a b ξ‖ ≤ m.volume d * L^(-E) := by
  have he' : 0 ≤ E+1 := by linarith
  filter_upwards [eventually_trimmed_pair hθ ht hc hd he' hv
      (show E+1+7 < d6ReuseExponent θ K / 4 by linarith) A,
    eventually_actual_delete hθ ht hc hd he' K A v,eventually_ge_atTop (2:ℝ)] with L hh hg hl
  intro m d P α a b ξ μ V Z Δ ε hB hG hD hF ha hb hξ
  have hcut := hh m d P α a b ξ μ V Z Δ ε hB hG hF ha hb hξ
  have herr := hg m d P α a b ξ μ V Z Δ ε hB hG hD ha hb hξ
  rw [m.slicePair_complete hB.disj hB.bound]
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add herr hcut).trans
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  apply (mul_le_mul_of_nonneg_right hl (rpow_nonneg (by linarith : 0 ≤ L) (-(E+1)))).trans
  conv_lhs => lhs; rw [← rpow_one L]
  rw [← rpow_add (by linarith : 0 < L),show 1+ -(E+1) = -E by ring]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

def twistCoeff (t : ℝ) (a b ξ : ℕ → ℂ) (p : Pair) (d : ℕ) : ℂ :=
  a p.1*b p.2*addPhase (t*((p.1*p.2:ℕ):ℝ))*ξ d

theorem raw_arcValue_swap (t d : ℝ) (a b ξ : ℕ → ℂ)
    (V : Fin K → ℝ) (p q : Pair) (e : SlotOp (Fin K) J ℕ)
    (hs : 0 < e.srcProd) (hd : 0 < e.dstProd) :
    arcValue V d t a b ξ (arc e p q) =
      ((statePrefactor V J * slotPrefactor V (d/e.sharedProd) J : ℝ) : ℂ) *
      (twistCoeff t a b ξ p e.newProd * star (twistCoeff t a b ξ q e.oldProd)) := by
  have hOp : SlotOp.ofSrc (fun i => (choice e i).1) (srcState e p q).2
      (fun i => (choice e i).2) = e := decodeSlot_arc e p q
  obtain ⟨he₁,he₂⟩ := endpoint_swap e p q a b hs hd
  simp only [arcValue, arc, PhysicalWalk.edgeValue, hOp, SlotOp.edgeWeight,
    phase_swap e p q t hs hd, he₁, he₂]
  have hphase (u v : ℝ) : phaseExp (2 * Real.pi) (u-v) = addPhase u * star (addPhase v) := by
    rw [sub_eq_add_neg, show phaseExp (2*Real.pi) (u + -v) = addPhase (u + -v) from rfl,
      addPhase_add]
    exact congrArg (addPhase u * ·) (phaseExp_neg (2*Real.pi) v)
  simp only [hphase, twistCoeff, Complex.ofReal_mul, star_mul', star_star]
  ring
theorem raw_sum_slot_swap (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {z : Pad K J} (hz : z ∈ allPads s J) (hD : 0 < padD z)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hru : ∏ i, r u i = u)
    (hrv : ∏ i, r v i = v) (p q : Pair) :
    (∑ k : Pick K J, arcValue V 1 t a b ξ
      (arc (slot r u v z k) p q)) =
    (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) * ((padW μ z : ℂ) *
      (twistCoeff t a b ξ p u * star (twistCoeff t a b ξ q v))) := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← slot_mass s μ V hc hz hD,
    Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  obtain ⟨hs,hd⟩ := slot_products r z k hru hrv
  have hs₁ : 0 < (slot r u v z k).srcProd := hs.symm ▸ Nat.mul_pos hD hv
  have hd₁ : 0 < (slot r u v z k).dstProd := hd.symm ▸ Nat.mul_pos hD hu
  rw [raw_arcValue_swap t 1 a b ξ V p q _ hs₁ hd₁]
  rw [show (slot r u v z k).newProd = u from hru,
    show (slot r u v z k).oldProd = v from hrv]
  rfl

theorem raw_physical_sum (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ)
    (hs : ∀ i u, u ∈ s i → 0 < u)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    (hr : ∀ u ∈ A, 0 < u ∧ ∏ i, r u i = u) :
    (∑ e ∈ actualArcs s r J S A, arcValue V 1 t a b ξ e) =
      (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) *
        paddedSquare s (forbid r) μ J S A (twistCoeff t a b ξ) := by
  have hin : Set.InjOn (encodeArc (J := J) r) (↑(packets s r J S A)) := by
    intro i hi j hj heq
    rw [← decode_mem s r S A hs hr i hi, ← decode_mem s r S A hs hr j hj,heq]
  rw [actualArcs, sum_image hin, packets, sum_filter, sum_product, paddedSquare, mul_sum]
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hru⟩ := hr u (mem_product.mp h).1
  obtain ⟨hv,hrv⟩ := hr v (mem_product.mp h).2
  dsimp only
  unfold paddedPair
  by_cases huv : u.Coprime v
  · rw [ite_eq_left huv, sum_product]
    conv_rhs => rw [← sum_product' S S]
    rw [mul_sum]
    apply sum_congr rfl
    rintro ⟨p,q⟩ _
    dsimp only
    rw [sum_product, padTerm, sum_filter, mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hg : ¬ padBad (forbid r u v) z
    · rw [ite_eq_left hg]
      by_cases ht : detGate (padD z) u v p q
      · rw [ite_eq_left ht]
        refine Eq.trans ?_ (raw_sum_slot_swap t a b ξ s r μ V hc hz (pad_pos hs hz) hu hv hru hrv p q)
        exact sum_congr rfl fun k _ => ite_eq_left (show packetOK r ((u,v),(p,q),z,k)
          from ⟨huv,hg,ht⟩)
      · rw [ite_eq_right ht,mul_zero,mul_zero]
        exact sum_eq_zero fun k _ => ite_eq_right (fun h' => ht h'.2.2)
    · rw [ite_eq_right hg,mul_zero]
      exact sum_eq_zero fun k _ => ite_eq_right (fun h' => hg h'.2.1)
  · rw [ite_eq_right huv,mul_zero]
    exact sum_eq_zero fun k _ => ite_eq_right (fun h' => huv h'.1)
def raw_boxPair (κ : ℝ) (x M N : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ)
    (V : Fin K → ℝ) (J : ℕ) (A : Finset ℕ) :=
  let E := actualArcs s r J (activeRect κ x M N) A
  let u := coeffAt a b (K := K) (J := J)
  D7.wpair (vertices E) (fun _ => statePrefactor V J) u
    (D7.applyKernel (vertices E) (graphMatrix E V 1 t ξ) u)

theorem raw_boxPair_eq (κ : ℝ) (x M N : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (J : ℕ) (A : Finset ℕ)
    (hs : ∀ i u, u ∈ s i → 0 < u)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    (hr : ∀ u ∈ A, 0 < u ∧ ∏ i, r u i = u) :
    raw_boxPair κ x M N t a b ξ s r V J A =
      (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) *
        paddedSquare s (forbid r) μ J (activeRect κ x M N) A (twistCoeff t a b ξ) := by
  unfold raw_boxPair
  dsimp only
  rw [graph_pair, raw_physical_sum t a b ξ s r μ V J _ A hs hc hr]

set_option maxHeartbeats 800000 in
theorem raw_mark_bound (κ : ℝ) {x Y M N : ℕ}
    (I T A : Finset ℕ) (η t : ℝ) (a b : ℕ → ℂ) (J : ℕ)
    (e : Fin K ≃ ↥T) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hx : 1 ≤ x) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hband : PrimeBands (localBands κ x)) (hsub : A ⊆ markingProducts (localBands κ x) T)
    (hw : ∀ i d, 0 ≤ μ i d) (hn : ∀ i, ∑ d ∈ localBands κ x (e i), μ i d = 1)
    (hc : ∀ i, ∀ d ∈ localBands κ x (e i), (d : ℝ) * μ i d = (V i)⁻¹)
    {W : ℝ} (hW : 0 ≤ W) (hmax : ∀ i, ∀ d ∈ localBands κ x (e i), μ i d ≤ W)
    {B U H D X : ℕ} (hB : 0 < B) (hA : ∀ d ∈ A, B ≤ d ∧ d ≤ U)
    (hU : U*H+1 ≤ X) (hXD : X^3 ≤ D^4) (hDH : D ≤ H) (hH : M*N ≤ B*H+1) :
    ∃ r : ℕ → Fin K → ℕ, (∀ u ∈ A, (∀ i, r u i ∈ localBands κ x (e i)) ∧ ∏ i, r u i = u) ∧
    (∏ i, (V i)⁻¹)^2 * ‖rawPiece κ x Y M N I T A η t a b‖^2 ≤
      (H:ℝ)*(1+|CI Y η|)^2 *
      (‖raw_boxPair κ x M N t a b (fun _ => 1) (fun i => localBands κ x (e i)) r V J A‖ +
      (U:ℝ)^2 * ((K:ℝ)*W + padAllowance (Fin K) J W) *
        costFactor H D 1) := by
  let s := fun i => localBands κ x (e i)
  let z := twistCoeff t a b (fun _ => 1)
  let S := activeRect κ x M N
  obtain ⟨r,hr⟩ := indexed_reps (localBands κ x) T A e hsub
  refine ⟨r,hr,?_⟩
  have hp : ∀ i p, p ∈ s i → p.Prime := fun i p h => hband.prime (e i) p h
  have hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j :=
    fun i j p h k => e.injective (Subtype.ext (hband.index_eq h k))
  have hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1 :=
    fun p h => rectSupport_bounded (M := M) (N := N) hx hH p (mem_filter.mp h).1
  have herror := normalized_pad_error s r μ (fun i => (V i)⁻¹) J S A z hp hd hw hn hc
    hW hmax hr hB hA hU hXD hDH hm (by norm_num : (0:ℝ) ≤ 1)
    (fun p _ u _ => by
      simp only [z,twistCoeff,norm_mul,norm_addPhase,norm_one,mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hb _))
  rw [Fintype.card_fin] at herror
  have heq := raw_boxPair_eq κ x M N t a b (fun _ => 1) s r μ V J A
    (fun i p h => (hp i p h).pos) hc (fun u h => ⟨hB.trans_le (hA u h).1,(hr u h).2⟩)
  have he := re_pair_error (sq_nonneg _) heq herror
  have hcs := cauchy S A (fun p => p.1*p.2) z (markGamma (localBands κ x) I T Y η)
    hB (fun u h => (hA u h).1) hm (fun h _ => gamma_bound (localBands κ x) I T Y η h)
  rw [fibre_sq_lift S A z (by decide : 0 < 1) hB (fun u h => (hA u h).1) hm] at hcs
  unfold rawPiece rawCoeff
  simp only [z,twistCoeff,mul_one] at hcs
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}
variable (m : MarkBox K)
def raw_slicePair (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :=
  let u := coeffAt a b (K := K) (J := J)
  D7.wpair (m.states J d) (fun _ => statePrefactor V J) u
    (D7.applyKernel (m.states J d) (m.mat J d V t ξ) u)

theorem raw_boxPair_decomp (J : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    raw_boxPair m.κ m.x m.M m.N t a b ξ m.s m.r V J m.A =
      ∑ j ∈ m.occupied J, ((2^j : ℕ):ℂ)⁻¹ * m.raw_slicePair J (2^j) V t a b ξ := by
  unfold raw_boxPair
  dsimp only
  rw [graph_pair]
  change (∑ u ∈ m.E J, arcValue V 1 t a b ξ u) = _
  have hmap : ∀ u ∈ m.E J, sharedIndex u ∈ m.occupied J := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j _
  rw [← m.slice_index J j]
  unfold raw_slicePair
  dsimp only
  unfold states mat
  rw [graph_pair,mul_sum]
  exact sum_congr rfl fun u _ => arc_scale _ (by positivity) _ _ _ _ _ u
def raw_endpoint (m : MarkBox K) (J d : ℕ) (a b : ℕ → ℂ) (p : Point) : ℂ :=
  if h : ∃ u ∈ m.states J d, u.1 = p then
    coeffAt a b (Classical.choose h)
  else 0

theorem raw_endpoint_eq {d : ℕ} (a b : ℕ → ℂ) {u : PhysicalState K J}
    (hu : u ∈ m.states J d) :
    m.raw_endpoint J d a b u.1 = coeffAt a b u := by
  have h : ∃ v ∈ m.states J d, v.1 = u.1 := ⟨u,hu,rfl⟩
  rw [raw_endpoint,dite_eq_left h]
  obtain ⟨hv,he⟩ := Classical.choose_spec h
  have heG := m.label_unique hv hu he
  unfold labelProdAt at heG
  unfold coeffAt
  rw [he,heG]

theorem raw_endpoint_bound {d : ℕ} (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (p : Point) :
    ‖m.raw_endpoint J d a b p‖ ≤ Real.log (m.N+1 : ℝ) := by
  unfold raw_endpoint
  split
  · rename_i h
    simp only [coeffAt,norm_mul,norm_star]
    have hN : 2 ≤ (m.N:ℝ) := by exact_mod_cast m.hN
    have h1 : 1 ≤ Real.log (m.N+1:ℝ) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans ((hb _).trans h1)
  · rw [norm_zero]
    exact Real.log_nonneg (by simp)

theorem raw_position_pair (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    m.raw_slicePair J d V t a b ξ =
      D7.wpair (m.states J d) (fun _ => statePrefactor V J)
        (fun u => m.raw_endpoint J d a b u.1)
        (D7.applyKernel (m.states J d) (m.mat J d V t ξ)
          (fun u => m.raw_endpoint J d a b u.1)) := by
  unfold raw_slicePair D7.wpair D7.applyKernel
  dsimp only
  apply sum_congr rfl
  intro u hu
  rw [m.raw_endpoint_eq a b hu]
  apply congrArg (fun z : ℂ => ((statePrefactor V J:ℝ):ℂ) * star (coeffAt a b u) * z)
  apply sum_congr rfl
  intro v hv
  rw [m.raw_endpoint_eq a b hv]

def raw_onStates (J d : ℕ) (a b : ℕ → ℂ) (u : PhysicalState K J) :=
  m.raw_endpoint J d a b u.1

def raw_fullPair (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (S : Finset (PhysicalState K J)) :=
  D7.wpair S (fun _ => statePrefactor V J) (m.raw_onStates J d a b)
    (D7.applyKernel S (m.fullMat J d P V t ξ) (m.raw_onStates J d a b))

theorem raw_onStates_vertical {d : ℕ} {u : PhysicalState K J} {a b : ℕ → ℂ}
    (h : m.raw_onStates J d a b u ≠ 0) : m.verticalOK u.1.2 := by
  by_contra hno
  have hn : ¬ ∃ w ∈ m.states J d, w.1 = u.1 := by
    rintro ⟨w,hw,he⟩
    apply hno
    rw [← he]
    exact (m.active_frame hw).2
  exact h (dite_eq_right hn)

theorem raw_pair_as_edges (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (S : Finset (PhysicalState K J)) :
    m.raw_fullPair J d P V t a b ξ S =
    ∑ y ∈ S ×ˢ S, ((statePrefactor V J:ℝ):ℂ) * star (m.raw_onStates J d a b y.1) *
      (m.fullMat J d P V t ξ y.1 y.2 * m.raw_onStates J d a b y.2) := by
  simp only [raw_fullPair,D7.wpair,D7.applyKernel,sum_product,mul_sum]

theorem raw_restrict_complete (hdis : m.disjoint) {d P : ℕ}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    {S : Finset (PhysicalState K J)} (hS : S ⊆ m.complete J d) :
    m.raw_fullPair J d P V t a b ξ S =
    m.raw_fullPair J d P V t a b ξ (S ∩ m.states J d) := by
  rw [raw_pair_as_edges,raw_pair_as_edges]
  symm
  refine sum_subset (product_subset_product inter_subset_left inter_subset_left) ?_
  rintro ⟨u,v⟩ h hnot
  obtain ⟨hu,hv⟩ := mem_product.mp h
  dsimp only
  by_cases h₁ : m.raw_onStates J d a b u = 0
  · rw [h₁,star_zero,mul_zero,zero_mul]
  by_cases h₂ : m.raw_onStates J d a b v = 0
  · rw [h₂,mul_zero,mul_zero]
  by_cases he : m.fullMat J d P V t ξ u v = 0
  · rw [he,zero_mul,mul_zero]
  obtain ⟨hu',hv'⟩ := m.fullMat_edge_support hdis (hS hu) (hS hv)
    (m.raw_onStates_vertical h₁) (m.raw_onStates_vertical h₂) he
  exact (hnot (mem_product.mpr ⟨mem_inter.mpr ⟨hu,hu'⟩,mem_inter.mpr ⟨hv,hv'⟩⟩)).elim

theorem raw_slicePair_complete (hdis : m.disjoint) {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (J : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    m.raw_slicePair J d V t a b ξ = m.raw_fullPair J d P V t a b ξ (m.complete J d) := by
  have hsub : m.states J d ⊆ m.complete J d := fun _ h => (m.active_frame h).1
  rw [m.raw_restrict_complete hdis V t a b ξ (Subset.refl _),inter_eq_right.mpr hsub,
    m.raw_position_pair]
  unfold raw_fullPair D7.wpair D7.applyKernel raw_onStates
  refine sum_congr rfl fun u hu => ?_
  apply congrArg (fun z : ℂ => ((statePrefactor V J:ℝ):ℂ) * star (m.raw_endpoint J d a b u.1) * z)
  refine sum_congr rfl fun v hv => ?_
  rw [m.mat_equal_active hdis hP V t ξ hu hv]

theorem raw_complete_energy {d : ℕ} (hd : 0 < d)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.complete J d) :
    D7.energy S (fun _ => statePrefactor V J) (m.raw_onStates J d a b) ≤ m.energyBudget d := by
  let B := fun z : Pad K (J+1) =>
    (S.filter (fun u => u.2 = z)).image (fun u => posNat u.1)
  have hmap : ∀ u ∈ S, u.2 ∈ allPads m.s (J+1) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mpr ((m.geometry (hS hu)).2.2.2.1 i)
  have hL : ∀ z ∈ allPads m.s (J+1), ∀ p ∈ B z, 0 < p.1 ∧
      p.1 ≤ 16*m.U d ∧ padD z ∣ p.1 ∧ (m.N+1)/2 ≤ p.2 ∧ p.2 ≤ 2*((m.N+1)/2) := by
    intro z _ p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu₀,rfl⟩ := mem_filter.mp hu
    obtain ⟨_,h₁,h₂,_,h₃⟩ := m.geometry (hS hu₀)
    exact ⟨(m.hU hd).trans_le h₁.1,h₁.2,h₃,h₂⟩
  have hbound := D7.state_mass_endpoint_le 16 (m.U d) ((m.N+1)/2) (by have := m.hN; omega)
    (allPads m.s (J+1)) padD (fun _ => statePrefactor V J) B
    (fun _ h => pad_pos m.positive h) (fun _ _ => weight_nonneg J hV) hL
    (m.listSum_le J V hV hn) (fun _ p => ‖m.raw_endpoint J d a b (restore p)‖)
    (Real.log_nonneg (show 1 ≤ (m.N:ℝ)+1 by simp))
    (fun _ _ p _ => ⟨norm_nonneg _,m.raw_endpoint_bound a b ha hb _⟩)
  refine le_trans (le_of_eq ?_) hbound
  unfold D7.energy
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hmap]
  apply sum_congr rfl
  intro z _
  have hin : Set.InjOn (fun u : PhysicalState K J => posNat u.1)
      ↑(S.filter (fun u => u.2 = z)) := by
    intro u hu v hv he
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact Prod.ext (posNat_inj (m.geometry (hS hu)).1 (m.geometry (hS hv)).1 he)
      (hu'.trans hv'.symm)
  unfold B
  rw [sum_image hin,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [restore_posNat (m.geometry (hS (mem_filter.mp hu).1)).1]
  rfl

theorem raw_complete_pair_trace {d P R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (t : ℝ) (a b ξ : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (good : PhysicalState K J → Prop) :
    ‖m.raw_fullPair J d P V t a b ξ (m.trimmed J d good)‖ ^ 2 ≤
      5 * m.energyBudget d * ((m.energyBudget d) ^ (1 - (1:ℝ)/R) *
        (((m.segBudget d:ℝ)*Real.log (m.N+1 : ℝ)^2 *
          m.fullEnergy J d P R V t ξ good) ^ ((1:ℝ)/R))) := by
  let S := m.trimmed J d good
  let T := S.image Prod.fst
  let G := T.image (m.seg d)
  have hS : S ⊆ m.complete J d := filter_subset _ _
  have hband : ∀ u ∈ S, ∀ v ∈ S,
      ¬ |m.seg d v.1 - m.seg d u.1| ≤ 2 → m.fullMat J d P V t ξ u v = 0 := by
    intro u hu v hv h
    exact sum_eq_zero fun k hk => (h (m.complete_band hd (hS hu) (hS hv) hk)).elim
  have hover (u : PhysicalState K J) (_ : u ∈ S) :
      (G.filter fun j => |j - m.seg d u.1| ≤ 2).card ≤ 5 := by
    have hs : (G.filter fun j => |j - m.seg d u.1| ≤ 2) ⊆
        Icc (m.seg d u.1-2) (m.seg d u.1+2) := by
      intro j hj
      have h := abs_le.mp (mem_filter.mp hj).2
      exact mem_Icc.mpr (by omega)
    refine (card_le_card hs).trans ?_
    rw [Int.card_Icc]
    omega
  have ht := D7.weighted_position_trace_pairing_sq S T G (m.fullMat J d P V t ξ)
    (fun _ => statePrefactor V J) Prod.fst (m.seg d) (fun j k => |j-k| ≤ 2)
    (fun _ _ => weight_nonneg J hV) (fun _ h => mem_image_of_mem _ h)
    (fun _ h => mem_image_of_mem _ h) hband
    (D7.constant_weight_balanced S _ _ (fun u _ v _ => m.fullMat_star hP V t ξ u v))
    (m.raw_endpoint J d a b) 5 R hR hover
    (Real.log (m.N+1:ℝ)) (m.segBudget d) (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    (fun p _ => m.raw_endpoint_bound a b ha hb p)
    (fun j _ => Nat.cast_le.mpr (m.complete_seg_card hd S hS j))
  dsimp only at ht
  rw [Nat.cast_ofNat] at ht
  have he := m.raw_complete_energy hd V hV hn a b ha hb S hS
  have he₀ := D7.energy_nonneg S (fun _ => statePrefactor V J) (m.raw_onStates J d a b)
    (fun _ _ => weight_nonneg J hV)
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hexp : 0 ≤ 1-(1:ℝ)/R := sub_nonneg.mpr (div_le_self zero_le_one hR')
  have ht₀ : 0 ≤ m.fullEnergy J d P R V t ξ good :=
    sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg J hV)
  refine ht.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow he₀ he hexp) (by
      exact Real.rpow_nonneg (mul_nonneg (by positivity) ht₀) _))
    (mul_nonneg (Real.rpow_nonneg he₀ _) (Real.rpow_nonneg (mul_nonneg (by positivity) ht₀) _))
    (mul_nonneg (by norm_num) (he₀.trans he))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}
variable (m : MarkBox K)
def raw_badSourceMass (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop) : ℝ :=
  ∑ u ∈ m.badSource J d good, ∑ v ∈ m.complete J d,
    |statePrefactor V J| * ‖m.raw_onStates J d a b u‖ * ‖m.raw_onStates J d a b v‖ *
      ∑ k ∈ m.fullChoices J d P u v, ‖PhysicalWalk.edgeValue V d t ξ u v k‖

private theorem union_sum_nonneg {α : Type*} [DecidableEq α] (S T : Finset α)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ S ∪ T, f i) ≤ (∑ i ∈ S, f i)+(∑ i ∈ T, f i) := by
  have he : S ∪ T = S ∪ (T \ S) := by
    ext i
    simp only [mem_union, mem_sdiff]
    tauto
  rw [he, sum_union disjoint_sdiff]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => hf i)




theorem raw_fullPair_trimmed_le_badSourceMass {d P : ℕ}
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) (good : PhysicalState K J → Prop) :
    ‖m.raw_fullPair J d P V t a b ξ (m.complete J d) -
      m.raw_fullPair J d P V t a b ξ (m.trimmed J d good)‖ ≤
      2*m.raw_badSourceMass J d P V t a b ξ good := by
  let S := m.complete J d
  let T := m.trimmed J d good
  let B := m.badSource J d good
  let z (u v : PhysicalState K J) :=
    ((statePrefactor V J:ℝ):ℂ)*star (m.raw_onStates J d a b u)*
      (m.fullMat J d P V t ξ u v*m.raw_onStates J d a b v)
  let f (q : PhysicalState K J × PhysicalState K J) := ‖z q.1 q.2‖
  have hsym (u v) : ‖z u v‖ = ‖z v u‖ := by
    unfold z
    simp only [norm_mul,norm_star,Complex.norm_real]
    rw [m.fullMat_star hP V t ξ u v, norm_star]
    ring
  have hsub : T ×ˢ T ⊆ S ×ˢ S := product_subset_product (filter_subset _ _) (filter_subset _ _)
  have hcover : (S×ˢS) \ (T×ˢT) ⊆ (B×ˢS) ∪ (S×ˢB) := by
    intro p hp
    obtain ⟨⟨hu,hv⟩,hn⟩ := And.imp_left mem_product.mp (mem_sdiff.mp hp)
    have hh : ¬ (good p.1 ∧ good p.2) := by
      rintro ⟨h1,h2⟩
      exact hn (mem_product.mpr ⟨mem_filter.mpr ⟨hu,h1⟩,mem_filter.mpr ⟨hv,h2⟩⟩)
    rcases not_and_or.mp hh with hh|hh
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hu,hh⟩,hv⟩))
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hv,hh⟩⟩))
  have hswap : (∑ q ∈ S×ˢB, f q) = ∑ q ∈ B×ˢS, f q := by
    rw [sum_product,sum_product,sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hsym v u
  rw [raw_pair_as_edges,raw_pair_as_edges]
  change ‖(∑ q ∈ S×ˢS, z q.1 q.2)-(∑ q ∈ T×ˢT, z q.1 q.2)‖ ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ?_
  change (∑ q ∈ (S×ˢS) \ (T×ˢT), f q) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => norm_nonneg _)).trans ?_
  refine (union_sum_nonneg _ _ f (fun _ => norm_nonneg _)).trans ?_
  rw [hswap, ← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_product]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => by
    unfold f z
    simp only [norm_mul, norm_star, Complex.norm_real,Real.norm_eq_abs]
    have he : ‖m.fullMat J d P V t ξ u v‖ ≤
        ∑ k ∈ m.fullChoices J d P u v, ‖PhysicalWalk.edgeValue V d t ξ u v k‖ :=
      norm_sum_le _ _
    rw [show |statePrefactor V J| * ‖m.raw_onStates J d a b u‖ *
      (‖m.fullMat J d P V t ξ u v‖ * ‖m.raw_onStates J d a b v‖) =
      (|statePrefactor V J| * ‖m.raw_onStates J d a b u‖ * ‖m.raw_onStates J d a b v‖) *
        ‖m.fullMat J d P V t ξ u v‖ by ring]
    exact mul_le_mul_of_nonneg_left he (by positivity)

theorem raw_badSourceMass_le_edge_counts {d P : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.raw_onStates J d a b u‖ ≤ F) :
    m.raw_badSourceMass J d P V t a b ξ good ≤
      (F^2*A^2*edgeRawMass J V) *
        (∑ c ∈ m.badEdgeCodes J d P good, ((m.badEdgeFibre J d P good c).card:ℝ)) := by
  let S := m.badEdges J d P good
  let w (e : Directed K J) :=
    |statePrefactor V J| *‖m.raw_onStates J d a b e.1‖*‖m.raw_onStates J d a b e.2.1‖*
      ‖PhysicalWalk.edgeValue V d t ξ e.1 e.2.1 e.2.2‖
  have hs : m.raw_badSourceMass J d P V t a b ξ good = ∑ e ∈ S, w e := by
    unfold raw_badSourceMass S badEdges w
    simp only [sum_sigma,mul_sum]
  rw [hs]
  have h₀ : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  have hbound : ∀ e ∈ S, w e ≤ F^2*A^2*edgeRawMass J V := by
    intro e he
    obtain ⟨h1,_,h2,_⟩ := m.mem_badEdges.mp he
    unfold w edgeRawMass
    refine (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (hF _ h1) (abs_nonneg _))
        (hF _ h2) (norm_nonneg _) (by positivity))
      (m.edge_norm_le hd he V t ξ hA0 hξ) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (sum_le_sum hbound).trans_eq ?_
  have hS (e : Directed K J) (he : e ∈ S) : edgeCode e ∈ m.badEdgeCodes J d P good :=
    mem_image.mpr ⟨e,he,rfl⟩
  rw [← sum_fiberwise_of_maps_to hS]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  unfold badEdgeFibre S
  ring

theorem raw_fullPair_trimmed_grid_budget {d P Q Smax : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2)
    {good : PhysicalState K J → Prop} (hdis : m.disjoint)
    (cells : SourceList K J → Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcells : ∀ l, cells l ⊆ range Q) (hsmall : ∀ l, ((cells l).card:ℝ)/(Q:ℝ) ≤ ε)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    (hmax : ∀ c ∈ m.badEdgeCodes J d P good, edgeTagProd c.1 ≤ Smax)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.raw_onStates J d a b u‖ ≤ F) :
    ‖m.raw_fullPair J d P V t a b ξ (m.complete J d) -
      m.raw_fullPair J d P V t a b ξ (m.trimmed J d good)‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*ε + badEdgeGridError J V (m.badEdgeCodes J d P good).card Q (m.U d) Smax) := by
  let U := m.U d
  let W : ℝ := ((U:ℕ):ℝ)*(((m.N+1)/2:ℕ):ℝ)
  let C := m.badEdgeCodes J d P good
  let r := edgeRawMass J V
  let E : ℝ := 48/(U:ℝ)+2*(Smax:ℝ)/(U:ℝ)^2
  have hU : (0:ℝ) < U := by exact_mod_cast m.hU hd
  have hN : 0 < ((m.N+1)/2:ℕ) := by have := m.hN; omega
  have hW : 0 < W := by unfold W; positivity
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hr : 0 ≤ r := by unfold r edgeRawMass; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hcount (c : EdgeCode K J) (hc : c ∈ C) :
      (m.badEdgeFibre J d P good c).card ≤ W*16*(
        16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/(edgeTagProd c.1:ℝ) +
        ((Q:ℝ)*E)) := by
    have h := m.edge_grid_wedge hd hQ hQH hUV cells hcells hcover hc
    change ((m.badEdgeFibre J d P good c).card:ℝ)/W ≤
      16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/(edgeTagProd c.1:ℝ) +
        ((edgeCells Q cells c).card:ℝ)*(3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2)) at h
    have hcell : ((edgeCells Q cells c).card:ℝ) ≤ Q := by
      exact_mod_cast (card_le_card ((filter_subset _ _).trans (hcells c.1.src))).trans_eq
        (card_range Q)
    have hpos : 0 ≤ 3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2 := by positivity
    have hE' : 3*16/(U:ℝ)+2*(edgeTagProd c.1:ℝ)/(U:ℝ)^2 ≤ E := by
      unfold E
      refine add_le_add (by norm_num) (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax c hc) (by norm_num)
    have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul hcell hE' hpos hQ0.le)) (by norm_num : (0:ℝ) ≤ 16))
    exact ((div_le_iff₀ hW).1 h').trans_eq (by ring)
  have hsum : r*(∑ c ∈ C, ((m.badEdgeFibre J d P good c).card:ℝ)) ≤
      W*16*(4608*ε+badEdgeGridError J V C.card Q U Smax) := by
    rw [mul_sum]
    have heq : (∑ c ∈ C, r*(W*16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/
        (edgeTagProd c.1:ℝ)+(Q:ℝ)*E))) =
        W*16*(256*(∑ c ∈ C, (r/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ))+
          badEdgeGridError J V C.card Q U Smax) := by
      change _ = W*16*(256*(∑ c ∈ C, (r/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ))+
        r*(C.card:ℝ)*(Q:ℝ)*E)
      have hconst : r*(C.card:ℝ)*(Q:ℝ)*E = ∑ _c ∈ C, r*(Q:ℝ)*E := by
        rw [sum_const,nsmul_eq_mul]
        ring
      rw [hconst,mul_sum,← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro c hc
      ring
    have hmain := m.normalized_edge_grid_mass (P:=P) (good:=good) hd hQ hdis cells hε hsmall V hV hn
    refine (sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hcount c hc) hr)).trans ?_
    rw [heq]
    apply mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmain (show (0:ℝ) ≤ 256 by norm_num)).trans_eq (by ring)
  refine (m.raw_fullPair_trimmed_le_badSourceMass hP V t a b ξ good).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (m.raw_badSourceMass_le_edge_counts hd V t a b ξ hA0 hF0 hξ hF) (by norm_num)).trans ?_
  have h := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2*F^2*A^2 by positivity)
  convert h using 1 <;> dsimp [W,U,C,r] <;> ring

theorem raw_finite_spacing_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2) (hdis : m.disjoint)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J), (∀ i j, l i j ≤ P) → ∀ (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.raw_onStates J d a b u‖ ≤ F) :
    ‖m.raw_fullPair J d P V t a b ξ (m.complete J d) -
      m.raw_fullPair J d P V t a b ξ (m.trimmed J d (m.spacingGate μ Z Δ ε))‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*((2:ℝ)^K*B/Q) + badEdgeGridError J V (edgeCodeCap K J P (m.H d))
          Q (m.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.spacingGate μ Z Δ ε
  let cells (l : SourceList K J) := if ∀ i j, l i j ≤ P then m.badGrid μ Z Δ ε l Q else ∅
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsmall (l : SourceList K J) : ((cells l).card:ℝ)/(Q:ℝ) ≤ (2:ℝ)^K*B/Q := by
    unfold cells
    split
    · rename_i h
      exact div_le_div_of_nonneg_right (hl.badGrid_card l hQ hΔ hΔsmall hε (hm l h) hB hcost) hQ0.le
    · simp only [card_empty,Nat.cast_zero,zero_div]
      positivity
  have hs (l : SourceList K J) : cells l ⊆ range Q := by
    unfold cells
    split
    · exact m.badGrid_subset μ Z Δ ε l Q
    · exact empty_subset _
  have hp (e) (he : e ∈ m.badEdges J d P good) : cells e.1.2 = m.badGrid μ Z Δ ε e.1.2 Q :=
    ite_eq_left (fun i j => hP _ _ ((m.geometry (m.mem_badEdges.mp he).1).2.2.2.1 i j))
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m hl
  refine (m.raw_fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) hs hsmall
    (fun e he => by rw [hp e he]; exact m.actual_spacing_grid_cover hd hQ μ Z Δ ε e he) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
    V hV hn t a b ξ hA0 hF0 hξ hF).trans ?_
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have h := m.edgeCode_count_cap (good:=good) hd hP
  unfold badEdgeGridError edgeCodeCap
  have h1 : 0 ≤ edgeRawMass J V := by unfold edgeRawMass; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1) (by positivity))
    (by positivity)


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}
variable (m : MarkBox K)
open Real Filter
variable {θ E v C δ : ℝ}
theorem raw_eventually_trimmed_pair (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+7 < d6ReuseExponent θ K / 4) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → deepFreq θ L α →
      (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.raw_fullPair (marks θ L) d P V α a b ξ
        (m.trimmed (marks θ L) d (m.spacingGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  filter_upwards [eventually_true_energy hθ ht hc hd (by linarith : 0 ≤ E+4) hv
    (show E+4+3 < d6ReuseExponent θ K / 4 by linarith) A,
    eventually_segment_scale (K := K) hθ hc,eventually_ge_atTop (1536:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with L he' hs hL hlog
  intro m d P α a b ξ μ V Z Δ ε hB hG hF ha hb hξ
  let R := ⌈L^(θ/2)/2⌉₊
  let g : PhysicalState K (marks θ L) → Prop := m.spacingGate μ Z Δ ε
  have hen := he' m d P α ξ μ V Z Δ ε hB hG hF hξ
  obtain ⟨hs',hr⟩ := hs m d hG.step
  have hV := fun i => (hB.law.positive i).le
  have hp := m.raw_complete_pair_trace hG.pos hr hB.bound V hV hB.law.sum_div α a b ξ ha hb g
  have hn := m.hN
  have hu := m.hU hG.pos
  have hv' : 0 < (m.N+1)/2 := by omega
  have hlo := log_pos (show (1:ℝ)<(m.N:ℝ)+1 by
    have h : (0:ℝ) < m.N := by exact_mod_cast (show 0 < m.N by omega)
    linarith)
  have hA : 0 < m.energyBudget d := by unfold energyBudget; positivity
  have hF' : 0 ≤ m.fullEnergy (marks θ L) d P R V α ξ g :=
    sum_nonneg fun _ _ => D7.energy_nonneg _ _ _ (fun _ _ => weight_nonneg _ hV)
  have hr' : (0:ℝ)<R := by exact_mod_cast (show 0<R by unfold R; omega)
  have hsf := segment_factor (H := log ((m.N:ℝ)+1)) hlog hs' (by positivity)
    (by unfold volume; positivity : 0 ≤ m.volume d) hen
  have heq : 32*m.volume d*log ((m.N:ℝ)+1)^2 = m.energyBudget d := by
    unfold volume energyBudget; ring
  rw [heq] at hsf
  apply (power_interp hA (by positivity) hF' hr' hp hsf).trans
  simpa only [add_sub_cancel_right] using pair_budget (E := E+4) (d := d) hL hG.small
theorem raw_eventually_actual_delete (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (K : ℕ) (A v : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → SpacingData θ L Z Δ ε →
      (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.raw_fullPair (marks θ L) d P V α a b ξ (m.complete (marks θ L) d) -
        m.raw_fullPair (marks θ L) d P V α a b ξ
          (m.trimmed (marks θ L) d (m.spacingGate μ Z Δ ε))‖ ≤ m.volume d * L^(-E) := by
  have he' : 0 ≤ E+3 := by linarith
  filter_upwards [eventually_edge_sizes hθ hc K, eventually_bad_ratio hθ he' K,
    exp_absorb (by norm_num : (0:ℝ)<1) (by positivity : 0<δ/2)
      (by norm_num : (0:ℝ) ≤ 0) he' 100,
    shrink_power (C := 5) (show θ/2 < 1 by linarith) (show 0 < δ/2 by positivity),
    (tendsto_rpow_atTop (show 0 < θ/10 by positivity)).eventually_ge_atTop (log 40000),
    eventually_ge_atTop (1024:ℝ)] with L hs hmain herr hsmall hs' hL
  intro m d P α a b ξ μ V Z Δ ε hB hG hD ha hb hξ
  let J := marks θ L
  let Q := gridSize θ L
  have hp : 0 < L := by linarith
  obtain ⟨hq,hq',hq''⟩ := grid_size θ L hp
  obtain ⟨hh,hh',hj,hr,hp',ht'⟩ := hs P (m.H d) V hB.sharp hG.step hB.law.positive hB.total
  have huv : m.U d ≤ (m.N+1)/2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans
      (hG.gap.trans m.height_round.2)
  obtain ⟨s,hsc⟩ := hD.scales
  have hΔ (i) : 0 < Δ i := by rw [(hsc i).2.2.2.1]; positivity
  have hε (i) : 0 < ε i := by rw [(hsc i).2.2.2.2]; positivity
  have hΔ' (i) : Δ i ≤ 1/4 := by
    rw [(hsc i).2.2.2.1,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : (40000:ℝ) ≤ exp (s i) :=
      (log_le_iff_le_exp (by norm_num)).mp (hs'.trans (hsc i).1)
    linarith
  have hr' : 0 ≤ badRatio K J θ L := by unfold badRatio; positivity
  have hF := log_height_bound (by linarith : 1 ≤ L) hG.small
  have hh₁ := m.raw_finite_spacing_pair_bound (J := J) hG.pos hq hB.bound hh huv hB.disj
    μ V hB.law Z Δ ε hΔ hΔ' hε (hD.key_cap hB.bound hp ht' hq' hp')
    (mul_nonneg hr' (Nat.cast_nonneg Q)) (hD.cost hp J Q) α a b ξ
    (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ 4*L) (fun i _ => hξ i)
    (fun u _ => (m.raw_endpoint_bound a b ha hb u.1).trans hF)
  rw [rpow_one] at hsmall
  rw [rpow_one,rpow_zero,mul_one] at herr
  have hE := (edge_error_bound (by positivity) hG.broad hh' hj hr hp' hq'' hsmall).trans herr
  have hz : (0:ℝ) < Q := Nat.cast_pos.mpr hq
  have hM : 4608*((2:ℝ)^K*(badRatio K J θ L*Q)/Q) ≤ L^(-(E+3)) := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ hz.ne']
    exact hmain
  apply hh₁.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hM hE) (by positivity)).trans
  change m.volume d * _ * _ ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  calc
    _ = 1024*L^2*L^(-(E+3)) := by ring
    _ ≤ L*L^2*L^(-(E+3)) := by gcongr
    _ = _ := by
      rw [← pow_succ',← rpow_natCast,← rpow_add hp]
      push_cast
      ring_nf
theorem raw_eventually_slice_bound (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+8 < d6ReuseExponent θ K / 4) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a b ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → SpacingData θ L Z Δ ε →
      deepFreq θ L α → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → (∀ i, ‖ξ i‖ ≤ 1) →
      ‖m.raw_slicePair (marks θ L) d V α a b ξ‖ ≤ m.volume d * L^(-E) := by
  have he' : 0 ≤ E+1 := by linarith
  filter_upwards [raw_eventually_trimmed_pair hθ ht hc hd he' hv
      (show E+1+7 < d6ReuseExponent θ K / 4 by linarith) A,
    raw_eventually_actual_delete hθ ht hc hd he' K A v,eventually_ge_atTop (2:ℝ)] with L hh hg hl
  intro m d P α a b ξ μ V Z Δ ε hB hG hD hF ha hb hξ
  have hcut := hh m d P α a b ξ μ V Z Δ ε hB hG hF ha hb hξ
  have herr := hg m d P α a b ξ μ V Z Δ ε hB hG hD ha hb hξ
  rw [m.raw_slicePair_complete hB.disj hB.bound]
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add herr hcut).trans
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold volume; positivity)
  apply (mul_le_mul_of_nonneg_right hl (rpow_nonneg (by linarith : 0 ≤ L) (-(E+1)))).trans
  conv_lhs => lhs; rw [← rpow_one L]
  rw [← rpow_add (by linarith : 0 < L),show 1+ -(E+1) = -E by ring]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


abbrev thetaD : ℝ := 1/20
abbrev kappaD : ℝ := 1/200
theorem theta_div : thetaD/10 = kappaD := by norm_num [thetaD,kappaD]
def loD : ℝ := log 2 / 2
theorem loD_pos : 0 < loD := half_pos (log_pos (by norm_num))
def constD (K : ℕ) : ℝ := 2+2*K+loD⁻¹ ^ K
theorem constD_pos (K : ℕ) : 0 < constD K := by
  have := loD_pos
  unfold constD; positivity

def limitP (L : ℝ) := ⌊exp (L^(thetaD/5))⌋₊
def massW (L : ℝ) := loD⁻¹ * exp (-(L^kappaD))
def scaleS (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := canonicalBandScale (L^kappaD) (e i)
def levelZ (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := ⌊exp (2*scaleS L e i/15)⌋₊
def levelΔ (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := 10000*exp (-(scaleS L e i))
def levelε (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := exp (-(scaleS L e i/4))

theorem scale_cap {e : Fin K → ℕ} (he : StrictMono e) (hl : 0 < L)
    (hs : ∀ i, m.s i = canonicalBand (L^kappaD) (e i)) :
    m.lowerCap (levelZ L e) := by
  intro I hi t ht
  let k := I.max' hi
  let J := I.erase k
  have hsub : J.image e ⊆ range (e k) := by
    intro u hu
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi'
    exact mem_range.mpr (he (lt_of_le_of_ne (I.le_max' _ hmem) hne))
  have hu : (∑ i ∈ J, 2*scaleS L e i) ≤ 2*scaleS L e k/15 := by
    let f := fun j => 2 * canonicalBandScale (L^kappaD) j
    calc
      _ = ∑ i ∈ J.image e, f i := (sum_image he.injective.injOn).symm
      _ ≤ ∑ j ∈ range (e k), f j := sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => by unfold f canonicalBandScale; positivity)
      _ ≤ _ := by
        unfold f scaleS canonicalBandScale
        rw [← mul_sum, ← sum_mul]
        have eq := geom_sum_mul (16:ℝ) (e k)
        have h : (∑ i ∈ range (e k), (16:ℝ)^i)*15 ≤ 16^(e k) := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L^kappaD)]
  apply (Nat.le_floor_iff (exp_pos _).le).mpr
  push_cast
  refine le_trans ?_ (exp_le_exp.mpr hu)
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ =>
    (mem_canonicalBand.mp ((hs i) ▸ ht i : t i ∈ canonicalBand (L^kappaD) (e i))).2.2)

theorem scale_margin {e : Fin K → ℕ}
    (hs : ∀ i, m.s i = canonicalBand (L^kappaD) (e i)) :
    m.margin (levelΔ L e) := by
  intro i p hp
  rw [hs] at hp
  have h : exp (scaleS L e i) < (p:ℝ) := (mem_canonicalBand.mp hp).2.1
  unfold levelΔ
  rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc]
  exact (div_lt_div_of_pos_left (by norm_num) (exp_pos _) h).trans
    (div_lt_div_of_pos_right (by norm_num) (exp_pos _))

theorem eventually_band_scale (e : Fin K → ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ i, L^kappaD ≤ scaleS L e i ∧ 2*scaleS L e i ≤ L^(thetaD/5) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [shrink_power (C := 2*(16:ℝ)^(e i)) (by norm_num [thetaD,kappaD] :
    kappaD < thetaD/5) (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℝ)] with L hs hl
  exact ⟨le_canonicalBandScale (by positivity) _, by
    simpa only [scaleS,canonicalBandScale,mul_assoc,one_mul] using hs⟩


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


def labelD (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := canonicalBand (L^kappaD) (e i)
def Vd (L : ℝ) (e : Fin K → ℕ) (i : Fin K) := ∑ p ∈ labelD L e i, (p:ℝ)⁻¹
def μd (L : ℝ) (e : Fin K → ℕ) (i : Fin K) (p : ℕ) := (Vd L e i)⁻¹ * (p:ℝ)⁻¹

structure Canonical (L : ℝ) (e : Fin K → ℕ) : Prop where
  hl : 1 ≤ L
  mono : StrictMono e
  scales : ∀ i, L^kappaD ≤ scaleS L e i ∧ 2*scaleS L e i ≤ L^(thetaD/5)
  weights : ∀ i, loD ≤ Vd L e i ∧ Vd L e i ≤ 2*log 2
  lower : L⁻¹ ≤ ∏ i, (Vd L e i)⁻¹

theorem eventually_canonical (e : Fin K → ℕ) (he : StrictMono e) :
    ∀ᶠ L : ℝ in atTop, Canonical L e := by
  have hθ : 0 < kappaD := by norm_num [kappaD]
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_band_scale e,
    (tendsto_rpow_atTop hθ).eventually eventually_canonicalBand_reciprocals_bounds,
    eventually_ge_atTop ((2*log 2)^K)] with L hl hs hw hc
  have hh : ∀ i, loD ≤ Vd L e i ∧ Vd L e i ≤ 2*log 2 := fun i => hw (e i)
  refine ⟨hl,he,hs,hh,?_⟩
  rw [prod_inv_distrib]
  have hv : ∀ i, 0 < Vd L e i := fun i => loD_pos.trans_le (hh i).1
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (prod_pos fun i _ => hv i)
  calc
    _ ≤ ∏ _i : Fin K, (2*log 2) := Finset.prod_le_prod₀ (fun i _ => (hv i).le)
      (fun i _ => (hh i).2)
    _ ≤ L := by simpa using hc

variable {e : Fin K → ℕ}
namespace Canonical
variable (h : Canonical L e)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.hl
theorem prime : PrimeBands (canonicalBand (L^kappaD)) :=
  canonicalBand_primeBands (Real.rpow_pos_of_pos h.pos _)
theorem vp (i : Fin K) : 0 < Vd L e i := loD_pos.trans_le (h.weights i).1
theorem scaled (i : Fin K) (p : ℕ) (hp : p ∈ labelD L e i) :
    exp (L^kappaD) ≤ p ∧ (p:ℝ) ≤ exp (L^(thetaD/5)) := by
  obtain ⟨_,ha,hb⟩ := mem_canonicalBand.mp hp
  exact ⟨(exp_le_exp.mpr (h.scales i).1).trans ha.le,hb.trans (exp_le_exp.mpr (h.scales i).2)⟩
theorem cap (i : Fin K) (p : ℕ) (hp : p ∈ labelD L e i) : p ≤ limitP L :=
  (Nat.le_floor_iff (exp_pos _).le).mpr (h.scaled i p hp).2
theorem nn (i : Fin K) (p : ℕ) : 0 ≤ μd L e i p :=
  mul_nonneg (inv_nonneg.mpr (h.vp i).le) (by positivity)
theorem prob (i : Fin K) : ∑ p ∈ labelD L e i, μd L e i p = 1 := by
  unfold μd
  rw [← mul_sum]
  exact inv_mul_cancel₀ (h.vp i).ne'
theorem den (i : Fin K) (p : ℕ) (hp : p ∈ labelD L e i) :
    (p:ℝ) * μd L e i p = (Vd L e i)⁻¹ := by
  have hp' := (exp_pos _).trans_le (h.scaled i p hp).1
  unfold μd
  rw [mul_left_comm,mul_inv_cancel₀ hp'.ne',mul_one]
theorem small (i : Fin K) (p : ℕ) (hp : p ∈ labelD L e i) : μd L e i p ≤ massW L := by
  unfold μd massW
  rw [exp_neg]
  exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le loD_pos (h.weights i).1) (by
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (h.scaled i p hp).1)
    (by positivity) (inv_nonneg.mpr loD_pos.le)

theorem data (hm : m.s = labelD L e) :
    m.BandData thetaD L (constD K) loD (limitP L) (μd L e) (Vd L e)
      (levelZ L e) (levelΔ L e) (levelε L e) ∧
    SpacingData thetaD L (levelZ L e) (levelΔ L e) (levelε L e) := by
  have hs : ∀ i, m.s i = canonicalBand (L^kappaD) (e i) := fun i => congrFun hm i
  have hl := h.pos
  refine ⟨⟨?_,hm.symm ▸ h.cap,?_,Nat.floor_le (exp_pos _).le,
    ⟨h.vp,h.nn,?_,?_⟩,fun i => (h.weights i).1,?_,scale_cap h.mono hl hs,
    scale_margin hs,fun i => (exp_pos _).le,?_⟩,⟨scaleS L e,?_⟩⟩
  · intro i j p hi hj
    rw [hs] at hi hj
    exact h.mono.injective (h.prime.index_eq hi hj)
  · intro i p hp
    rw [hm] at hp
    rw [theta_div]
    exact h.scaled i p hp
  · rw [hm]; exact h.prob
  · rw [hm]; exact h.den
  · calc
      _ ≤ ∏ _i : Fin K, loD⁻¹ := Finset.prod_le_prod₀
        (fun i _ => inv_nonneg.mpr (h.vp i).le) (fun i _ => by
          simpa only [one_div] using one_div_le_one_div_of_le loD_pos (h.weights i).1)
      _ ≤ exp (constD K) := by
        simp only [prod_const,card_univ,Fintype.card_fin]
        apply le_trans _ (add_one_le_exp _)
        unfold constD; linarith [(Nat.cast_nonneg (α := ℝ) K)]
  · intro i
    rw [theta_div]
    exact exp_le_exp.mpr (by linarith [(h.scales i).1])
  · intro i
    rw [theta_div]
    refine ⟨(h.scales i).1,?_,Nat.floor_le (exp_pos _).le,rfl,rfl⟩
    linarith [(h.scales i).1,(h.scales i).2,show 0 ≤ L^kappaD by positivity]
end Canonical


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


theorem shared_bound {P J : ℕ} (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    {u : Arc K J} (hu : u ∈ m.E J) : (decodeSlot u).sharedProd ≤ P^(K*J) := by
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,k⟩,hy,rfl⟩ := mem_image.mp hu
  simp only [packets,mem_filter,mem_product] at hy
  simp only [encodeArc,decodeSlot_arc]
  change padD z ≤ _
  calc
    _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, P := Finset.prod_le_prod fun i _ =>
      Finset.prod_le_prod fun j _ =>
        hp i _ (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hy.1.2.2.1 i) j)
    _ = _ := by simp [← pow_mul,Nat.mul_comm]

theorem occupied_le {P J j : ℕ} (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hj : j ∈ m.occupied J) : 2^j ≤ P^(K*J) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  exact (Nat.pow_log_le_self 2 (m.shared_pos hu).ne').trans (shared_bound hp hu)

def riseD (L : ℝ) := L^(21*thetaD/100)

theorem rise_one (hl : 1 ≤ L) : 1 ≤ riseD L :=
  Real.one_le_rpow hl (by norm_num [thetaD])

theorem upperD (K : ℕ) (hl : 1 ≤ L) :
    ((2*limitP L^(K*marks thetaD L)*limitP L^K:ℕ):ℝ) ≤ exp (constD K * riseD L) := by
  have hL := zero_lt_one.trans_le hl
  have hP : (limitP L:ℝ) ≤ exp (L^(thetaD/5)) := Nat.floor_le (exp_pos _).le
  have hJ : (marks thetaD L:ℝ) ≤ L^(thetaD/100) := Nat.floor_le (by positivity)
  have hr := rise_one hl
  have hm : L^(thetaD/100)*L^(thetaD/5) = riseD L := by
    rw [← Real.rpow_add hL, riseD]
    congr 1; ring
  have hle : L^(thetaD/5) ≤ riseD L :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num [thetaD])
  push_cast
  calc
    _ ≤ exp 1 * exp (L^(thetaD/5))^(K*marks thetaD L)*exp (L^(thetaD/5))^K :=
      mul_le_mul (mul_le_mul (by linarith [add_one_le_exp (1:ℝ)]) (pow_le_pow_left₀
        (by positivity) hP _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hP _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      push_cast
      have h1 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ L^(thetaD/5))
      rw [hm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) K)
      have h3 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) K)
      have h4 := mul_nonneg (pow_nonneg (inv_nonneg.mpr loD_pos.le) K)
        (zero_le_one.trans hr)
      unfold constD
      linarith only [h2,h3,h4,hr]

theorem step_bound (hl : 1 ≤ L) (hb : m.B ≤ limitP L^K)
    (hp : ∀ i p, p ∈ m.s i → p ≤ limitP L) {j : ℕ}
    (hj : j ∈ m.occupied (marks thetaD L)) :
    (m.H (2^j):ℝ) ≤ exp (constD K * riseD L) := by
  apply le_trans _ (upperD K hl)
  exact Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (occupied_le hp hj)) hb)

theorem mark_upper (K : ℕ) (hl : 1 ≤ L) :
    ((2*limitP L^K:ℕ):ℝ) ≤ exp (constD K * riseD L) := by
  have hL := zero_lt_one.trans_le hl
  have hP : 1 ≤ limitP L :=
    (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp (by positivity :
      0 ≤ L^(thetaD/5)))
  apply le_trans _ (upperD K hl)
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
    (pow_pos hP _)))


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


structure Profile (K : ℕ) (L : ℝ) : Prop where
  large : 100 ≤ L
  p4 : constD K * riseD L ≤ L/4
  rough : constD K * riseD L ≤ L^(1-kappaD)
  index : constD K * riseD L ≤ log 2 * L
  gap : log 4 + L^(9*thetaD/10)/2 + constD K * riseD L ≤ L^(77/100:ℝ)
  low : 8 ≤ exp (L^kappaD)

theorem eventually_profile (K : ℕ) : ∀ᶠ L : ℝ in atTop, Profile K L := by
  filter_upwards [eventually_ge_atTop (100:ℝ),
    shrink_power (C := constD K) (by norm_num [thetaD] : 21*thetaD/100 < (1:ℝ))
      (by norm_num : (0:ℝ)<1/4),
    shrink_power (C := constD K) (by norm_num [thetaD,kappaD] : 21*thetaD/100 < 1-kappaD)
      (by norm_num : (0:ℝ)<1),
    shrink_power (C := constD K) (by norm_num [thetaD] : 21*thetaD/100 < (1:ℝ))
      (log_pos (by norm_num : (1:ℝ)<2)),
    shrink_power (C := constD K + log 4) (by norm_num [thetaD] :
      21*thetaD/100 < (77/100:ℝ)) (by norm_num : (0:ℝ)<1/2),
    (tendsto_rpow_atTop (by norm_num [kappaD] : 0 < kappaD)).eventually_ge_atTop (log 8)]
    with L hl h4 hr hi hg h8
  rw [rpow_one] at h4 hi
  rw [one_mul] at hr
  refine ⟨hl,by unfold riseD; linarith,hr,hi,?_,(log_le_iff_le_exp (by norm_num)).mp h8⟩
  have h1 : 1 ≤ L := by linarith
  have h2 := mul_le_mul_of_nonneg_left (rise_one h1) (log_nonneg (by norm_num : (1:ℝ)≤4))
  have h3 := rpow_le_rpow_of_exponent_le h1 (by norm_num [thetaD] :
    9*thetaD/10 ≤ (77/100:ℝ))
  unfold riseD at *
  linarith

namespace Profile
variable (h : Profile K L)
include h
theorem one : 1 ≤ L := by linarith [h.large]
theorem pos : 0 < L := zero_lt_one.trans_le h.one
theorem card {S : Finset ℕ}
    (hb : ∀ j ∈ S, ((2^j:ℕ):ℝ) ≤ exp (constD K * riseD L)) :
    (S.card:ℝ) ≤ 2*L := by
  have hs : S ⊆ range (⌊L⌋₊+1) := by
    intro j hj
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_floor_iff h.pos.le).mpr
    have hh := (log_le_iff_le_exp (by positivity)).mpr (hb j hj)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hh
    exact le_of_mul_le_mul_right (hh.trans (h.index.trans_eq (mul_comm _ _)))
      (log_pos (by norm_num))
  have hc := card_le_card hs
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  push_cast
  linarith [Nat.floor_le h.pos.le,h.one]

theorem roughP : (limitP L:ℝ) ≤ exp (L^(1-kappaD)) := by
  exact (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr
    (rpow_le_rpow_of_exponent_le h.one (by norm_num [thetaD,kappaD])))

theorem bucket {B x : ℕ} (hx : 0 < x) (hl : L = log (x:ℝ)) (hb : B ≤ limitP L^K) :
    2*B ≤ roughCut kappaD x ∧ (2*B)^4 ≤ x := by
  have hh := (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hb)).trans (mark_upper K h.one)
  constructor
  · apply (Nat.le_floor_iff (exp_pos _).le).mpr
    exact hh.trans (exp_le_exp.mpr (hl ▸ h.rough))
  · have hh' := pow_le_pow_left₀ (by positivity) hh 4
    rw [← exp_nat_mul] at hh'
    have h' : (4:ℕ) * (constD K * riseD L) ≤ log (x:ℝ) := by
      push_cast; linarith [h.p4]
    have hl' := hh'.trans ((exp_le_exp.mpr h').trans_eq (exp_log (by positivity)))
    exact_mod_cast hl'

theorem minM {x M : ℕ} (hx : 0 < x) (hl : L = log (x:ℝ))
    (hm : vaughanCut x < M) : exp (1/5*L) ≤ M ∧ 2 ≤ M := by
  have hg : exp (1/5*L) ≤ M := by
    rw [hl,mul_comm, ← Real.rpow_def_of_pos (by positivity)]
    exact ((Nat.floor_lt (by positivity)).mp hm).le
  refine ⟨hg,?_⟩
  have h' : (2:ℝ) ≤ M := by linarith [add_one_le_exp (1/5*L),h.large]
  exact_mod_cast h'
end Profile

theorem zone {x Y : ℕ} {A t : ℝ} (hx : 0 < x) (ht : DeepZone A Y x t) :
    deepFreq thetaD (log (x:ℝ)) t := by
  obtain ⟨a,r,_,hg,h1,h2,h3⟩ := ht.2
  refine ⟨a,r,h1,?_,(Int.isCoprime_iff_gcd_eq_one.mpr hg).symm,h3⟩
  rw [exp_sub,exp_log (by positivity)]
  exact h2


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


def ratioD (L : ℝ) := exp (L^(77/100:ℝ))

theorem geomU (m : MarkBox K) {d : ℕ} (hd : 0 < d) :
    m.M ≤ m.U d ∧ m.U d ≤ m.H d * m.M ∧ m.U d ≤ d*m.B*m.M := by
  have h1 : 2 ≤ d*m.B := (show 2 ≤ m.B from m.hB).trans (Nat.le_mul_of_pos_left m.B hd)
  have h2 := Nat.mul_le_mul_right m.M h1
  have h3 : d*m.B*m.M ≤ m.H d*m.M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  unfold U
  omega

theorem Profile.graph {x d : ℕ} (h : Profile K L) (hx : 0 < x) (hl : L = log (x:ℝ))
    (hbox : typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) m.M m.N)
    (hord : m.M ≤ m.N) (hd : 0 < d) (hH : (m.H d:ℝ) ≤ exp (constD K * riseD L)) :
    m.GraphData thetaD L (constD K) (1/5) (log 2) d := by
  obtain ⟨hm,_,hmn,hup,hgap⟩ := hbox
  obtain ⟨hu,hU,_⟩ := m.geomU hd
  have hN : (m.N:ℝ) ≤ 8*x := by
    have hN' := (Nat.le_mul_of_pos_left m.N (by have := m.hM; omega : 0 < m.M)).trans hup
    exact_mod_cast hN'
  have hx' : exp L = (x:ℝ) := by rw [hl,exp_log (by positivity)]
  have hM : (m.M:ℝ) ≤ m.U d := Nat.cast_le.mpr hu
  refine ⟨hd,(h.minM hx hl hm).1.trans hM,?_,?_,?_,hH⟩
  · have ho : (m.M:ℝ) ≤ m.N := Nat.cast_le.mpr hord
    have hr : (m.M:ℝ) * ratioD L ≤ 2 * m.N := by
      rcases hgap with hg|hg
      · exact hg.le
      · exact (mul_le_mul_of_nonneg_right ho (exp_pos _).le).trans
          (hg.le.trans (mul_le_mul_of_nonneg_left ho (by norm_num)))
    have he : 4*(exp (L^(9*thetaD/10)/2)*(m.U d:ℝ)) ≤ 2*(m.N:ℝ) := by
      calc
        _ ≤ 4*(exp (L^(9*thetaD/10)/2) * (exp (constD K*riseD L)*m.M)) := by
          gcongr
          exact (by exact_mod_cast hU : (m.U d:ℝ) ≤ (m.H d:ℝ)*m.M).trans
            (mul_le_mul_of_nonneg_right hH (by positivity))
        _ = (m.M:ℝ) * exp (log 4 + L^(9*thetaD/10)/2 + constD K*riseD L) := by
          rw [exp_add,exp_add,exp_log (by norm_num)]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h.gap) (by positivity)).trans hr
    unfold height; linarith
  · rw [exp_sub,hx',exp_log (by norm_num),height,← mul_div_assoc]
    have hh : (x:ℝ) ≤ (m.M:ℝ)*m.N := by exact_mod_cast hmn
    exact div_le_div_of_nonneg_right (hh.trans
      (mul_le_mul_of_nonneg_right hM (by positivity))) (by norm_num)
  · rw [two_mul,exp_add,hx',height]
    have hxl : 4 ≤ (x:ℝ) := by linarith [h.large,add_one_le_exp L]
    nlinarith

theorem volume_le {x d : ℕ} (m : MarkBox K) (hd : 0 < d)
    (h : m.M*m.N ≤ 8*x) : m.volume d ≤ (d:ℝ)*m.B*(8*x) := by
  have hn : (m.N+1)/2 ≤ m.N := by have := m.hN; omega
  have hh : m.U d*((m.N+1)/2) ≤ d*m.B*(8*x) := calc
    _ ≤ d*m.B*m.M*m.N := Nat.mul_le_mul (m.geomU hd).2.2 hn
    _ ≤ _ := by rw [mul_assoc (d*m.B)]; exact Nat.mul_le_mul_left _ h
  unfold volume
  exact_mod_cast hh


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


def ReuseD (K : ℕ) := (80:ℝ)+8 < d6ReuseExponent thetaD K / 4

theorem exists_reuse : ∃ K : ℕ, 1 ≤ K ∧ ReuseD K := by
  obtain ⟨K,hk,hh⟩ := d6_fixed_K_exists (E := 86) (by norm_num [thetaD] : 0 < thetaD)
  exact ⟨K,hk,by unfold ReuseD; linarith⟩

theorem cost_pair {L B x : ℝ} (hL : 100 ≤ L) (hb : 0 ≤ B) (hx : 0 ≤ x) :
    2*L * (B*(8*x)*L^(-(80:ℝ))) ≤ B*x*L^(-(70:ℝ)) := by
  have hl : 0 < L := by linarith
  have h1 : 16*L ≤ L^(10:ℝ) := by
    calc
      _ ≤ L*L := mul_le_mul_of_nonneg_right (by linarith) hl.le
      _ = L^(2:ℝ) := by rw [Real.rpow_two,sq]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ = B*x*(16*L*L^(-(80:ℝ))) := by ring
    _ ≤ B*x*(L^(10:ℝ)*L^(-(80:ℝ))) := by gcongr
    _ = _ := by rw [← Real.rpow_add hl]; norm_num

def PairBudget (K : ℕ) (L : ℝ) : Prop :=
  ∀ (x : ℕ) (e : Fin K → ℕ) (m : MarkBox K) (α : ℝ) (a b : ℕ → ℂ),
    0 < x → L = log (x:ℝ) → Canonical L e → m.s = labelD L e →
    m.B ≤ limitP L^K → typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) m.M m.N →
    m.M ≤ m.N → deepFreq thetaD L α → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
    ‖raw_boxPair m.κ m.x m.M m.N α a b (fun _ => 1) m.s m.r (Vd L e)
      (marks thetaD L) m.A‖ ≤ (m.B:ℝ)*x*L^(-(70:ℝ))

theorem eventually_pair_budget (hk : ReuseD K) : ∀ᶠ L : ℝ in atTop, PairBudget K L := by
  filter_upwards [eventually_profile K,raw_eventually_slice_bound
      (by norm_num [thetaD] : 0 < thetaD) (by norm_num [thetaD]) (constD_pos K).le
      (by norm_num : (0:ℝ)<1/5) (by norm_num : (0:ℝ) ≤ 80) loD_pos hk (log 2)]
      with L h hsl
  intro x e m α a b hx hl he hs hb hbox ho hf ha hbb
  have hp := h.pos
  obtain ⟨hB,hD⟩ := he.data hs
  have hH := fun j (hj : j ∈ m.occupied (marks thetaD L)) =>
    step_bound h.one hb hB.bound hj
  have hc : ((m.occupied (marks thetaD L)).card:ℝ) ≤ 2*L := by
    apply h.card
    intro j hj
    apply le_trans _ (hH j hj)
    have h1 : 1 ≤ m.B := le_of_lt m.hB
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
      (Nat.le_mul_of_pos_right _ h1))
  rw [m.raw_boxPair_decomp]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ m.occupied (marks thetaD L), (m.B:ℝ)*(8*x)*L^(-(80:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hd : 0 < (2:ℕ)^j := by positivity
      have hg := h.graph hx hl hbox ho hd (hH j hj)
      have hu := hsl m (2^j) (limitP L) α a b (fun _ => 1) _ _ _ _ _ hB hg hD hf ha hbb
        (by simp)
      have hv := hu.trans (mul_le_mul_of_nonneg_right (m.volume_le hd hbox.2.2.2.1)
        (by positivity))
      rw [norm_mul,norm_inv,Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((↑(2^j:ℕ)):ℝ)⁻¹)).trans
      rw [mul_assoc (↑(2^j:ℕ):ℝ),mul_assoc (↑(2^j:ℕ):ℝ),inv_mul_cancel_left₀
        (by positivity : (↑(2^j:ℕ):ℝ) ≠ 0)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
        (cost_pair h.large (by positivity) (by positivity))


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


def bucketD (A : Finset ℕ) (j : ℕ) := A.filter fun u => Nat.log 2 u = j
def levelsD (A : Finset ℕ) := A.image (Nat.log 2)

theorem raw_piece_decomp (κ : ℝ) (x Y M N : ℕ) (I T A : Finset ℕ)
    (η t : ℝ) (a b : ℕ → ℂ) :
    rawPiece κ x Y M N I T A η t a b =
    ∑ j ∈ levelsD A, rawPiece κ x Y M N I T (bucketD A j) η t a b := by
  unfold rawPiece
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hm : ∀ u ∈ A.filter (fun u => u ∣ p.1*p.2-1), Nat.log 2 u ∈ levelsD A :=
    fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [mem_filter,bucketD,and_assoc,and_left_comm,and_comm]

structure Bucket (A : Finset ℕ) (j K : ℕ) (L : ℝ) : Prop where
  large : (1:ℕ) < 2^j
  upper : 2^j ≤ limitP L^K
  mark : ∀ u ∈ bucketD A j, 2^j ≤ u ∧ u < 2*2^j

variable {x : ℕ} {T : Finset ℕ}

def indicesD (e : Fin K ≃ ↥T) (i : Fin K) : ℕ := e i

theorem Profile.buckets (h : Profile K L) (hk : 1 ≤ K) (hl : L = log (x:ℝ))
    (e : Fin K ≃ ↥T) (he : Canonical L (indicesD e)) :
    let A := markingProducts (localBands kappaD x) T
    ((levelsD A).card:ℝ) ≤ 2*L ∧ ∀ j ∈ levelsD A, Bucket A j K L := by
  let A := markingProducts (localBands kappaD x) T
  obtain ⟨r,hr⟩ := indexed_reps (localBands kappaD x) T A e (Subset.refl _)
  have hu : ∀ u ∈ A, 8 ≤ u ∧ u ≤ limitP L^K := by
    intro u hm
    obtain ⟨hp,heq⟩ := hr u hm
    have hh : ∀ i, r u i ∈ labelD L (indicesD e) i := by rw [hl]; exact hp
    have hl' : ∀ i, 8 ≤ r u i := by
      intro i
      have h1 := h.low.trans (he.scaled i _ (hh i)).1
      exact_mod_cast h1
    rw [← heq]
    constructor
    · let i : Fin K := ⟨0,hk⟩
      exact (hl' i).trans (Nat.le_of_dvd (prod_pos fun j _ =>
        (by decide : 0 < 8).trans_le (hl' j)) (dvd_prod_of_mem _ (mem_univ i)))
    · calc
        _ ≤ ∏ _i : Fin K, limitP L := Finset.prod_le_prod fun i _ => he.cap i _ (hh i)
        _ = _ := by simp
  have hd : ∀ u ∈ A, 2^Nat.log 2 u ≤ u ∧ u < 2*2^Nat.log 2 u := by
    intro u hu'
    have h8 := (hu u hu').1
    exact ⟨Nat.pow_log_le_self _ (by omega),by simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) u⟩
  have hbk : ∀ j ∈ levelsD A, Bucket A j K L := by
    intro j hj
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hj
    obtain ⟨h8,hup⟩ := hu u hu'
    obtain ⟨hlb,hubb⟩ := hd u hu'
    refine ⟨by omega,hlb.trans hup,?_⟩
    intro v hv
    obtain ⟨hm,heq⟩ := mem_filter.mp hv
    rw [← heq]
    exact hd v hm
  refine ⟨h.card ?_,hbk⟩
  intro j hj
  have hh := (hbk j hj).upper
  exact (Nat.cast_le.mpr (hh.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans
    (mark_upper K h.one)


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


theorem scalar_bucket {x B H C D S R P : ℝ} (hl : 100 ≤ L)
    (hx : 0 ≤ x) (hb : 0 ≤ B) (hh : 0 ≤ H) (hc : 0 ≤ C) (hp : L⁻¹ ≤ P)
    (hbh : B*H ≤ 9*x)
    (hs : P^2*S^2 ≤ H*C^2*(R+D))
    (hr : R ≤ B*x*L^(-(70:ℝ))) (hd : D ≤ B*x*L^(-(70:ℝ))) :
    S ≤ x*C*L^(-(22:ℝ)) := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have h18 : 18 ≤ L^(24:ℝ) := by
    apply le_trans (b := L) (by linarith)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ) ≤ 24)
  have hsc : 18 * L^(-(70:ℝ)) ≤ (L⁻¹*L^(-(22:ℝ)))^2 := by
    apply (mul_le_mul_of_nonneg_right h18 (by positivity : 0 ≤ L^(-(70:ℝ)))).trans
    rw [← rpow_neg_one,← Real.rpow_add h0,← Real.rpow_add h0,sq,← Real.rpow_add h0]
    norm_num
  apply le_of_mul_le_mul_left _ (inv_pos.mpr h0)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (L⁻¹)^2*S^2 := mul_pow _ _ _
    _ ≤ P^2*S^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (sq_nonneg _)
    _ ≤ _ := hs
    _ ≤ H*C^2*(B*x*L^(-(70:ℝ))+B*x*L^(-(70:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hd) (by positivity)
    _ = B*H*(2*x*C^2*L^(-(70:ℝ))) := by ring
    _ ≤ 9*x*(2*x*C^2*L^(-(70:ℝ))) := mul_le_mul_of_nonneg_right hbh (by positivity)
    _ = (x*C)^2*(18*L^(-(70:ℝ))) := by ring
    _ ≤ (x*C)^2*(L⁻¹*L^(-(22:ℝ)))^2 := mul_le_mul_of_nonneg_left hsc (sq_nonneg _)
    _ = _ := by ring

theorem scalar_sum {x C : ℝ} (hl : 100 ≤ L) (hx : 0 ≤ x) (hc : 0 ≤ C) :
    2*L*(x*C*L^(-(22:ℝ))) ≤ x*C*L^(-(20:ℝ)) := by
  have h0 : 0 < L := by linarith
  have h1 : 2*L ≤ L^(2:ℝ) := by
    rw [rpow_two,sq]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
  calc
    _ = x*C*(2*L*L^(-(22:ℝ))) := by ring
    _ ≤ x*C*(L^(2:ℝ)*L^(-(22:ℝ))) := by gcongr
    _ = _ := by rw [← Real.rpow_add h0]; norm_num


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset Filter ArithmeticFunction
open scoped Classical BigOperators
noncomputable section

def mobiusEnd (a : ℕ → ℂ) (m : ℕ) : ℂ := a m * ((moebius m : ℤ) : ℂ)
def tailEnd (x X : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 X then b n * ((vaughanTail (vaughanCut x) n : ℝ) : ℂ)/(1+(Real.log (X:ℝ):ℂ))
  else 0

theorem mobiusEnd_bound (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖=1) (m : ℕ) :
    ‖mobiusEnd a m‖≤1 := by
  rw [mobiusEnd,norm_mul,ha,one_mul,Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m))

theorem tailEnd_bound (x X : ℕ) (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖=1) (hX : 1≤X) (n : ℕ) :
    ‖tailEnd x X b n‖≤1 := by
  unfold tailEnd
  split
  · rename_i hn
    have ht : Real.log (n:ℝ) ≤ Real.log (X:ℝ) := Real.log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hn).1) (Nat.cast_le.mpr (mem_Icc.mp hn).2)
    have hl := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX)
    rw [norm_div,norm_mul,hb,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (vaughanTail_nonneg _ _),
      ← Complex.ofReal_one, ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤1+Real.log (X:ℝ))]
    exact (div_le_one (by positivity)).mpr ((vaughanTail_le_log _ _).trans (by linarith))
  · simp

theorem activeRect_swap (κ : ℝ) (x M N : ℕ) (p : ℕ×ℕ) :
    p.swap∈activeRect κ x N M ↔ p∈activeRect κ x M N := by
  simp only [activeRect,rectSupport,Finset.mem_filter,Finset.mem_product]
  tauto

theorem rawPiece_swap (κ : ℝ) (x Y M N : ℕ) (I T A : Finset ℕ) (η t : ℝ)
    (a b : ℕ → ℂ) :
    rawPiece κ x Y M N I T A η t a b = rawPiece κ x Y N M I T A η t b a := by
  unfold rawPiece
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (fun p hp => (activeRect_swap κ x M N p).mpr hp)
    (fun p hp => (activeRect_swap κ x N M p).mpr hp)
    (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) ?_
  intro p _
  simp only [Prod.fst_swap,Prod.snd_swap,Nat.mul_comm p.2 p.1]
  apply Finset.sum_congr rfl
  intro d _
  unfold rawCoeff
  simp only [Prod.fst_swap,Prod.snd_swap,Nat.mul_comm p.2 p.1]
  ring

theorem offBox_swap {U x M N : ℕ} {R : ℝ} (h : typeIIOffDiagonalBox U x R M N) :
    typeIIOffDiagonalBox U x R N M := by
  unfold typeIIOffDiagonalBox at *
  rw [Nat.mul_comm N M]
  tauto

theorem rectanglePiece_eq_scaled_raw
    (κ : ℝ) {x Y X M N : ℕ} (I T A : Finset ℕ) (η t : ℝ) (a b : ℕ → ℂ) (hN : N≤X)
    (hX : 1≤X) :
    rectanglePiece κ x Y M N I T A η t a b (fun _ => 1) =
      (1+(Real.log (X:ℝ):ℂ))*rawPiece κ x Y M N I T A η t (mobiusEnd a) (tailEnd x X b) := by
  have hz : (1+(Real.log (X:ℝ):ℂ))≠0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add]
    exact_mod_cast (show 1+Real.log (X:ℝ)≠0 by
      have := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX)
      positivity)
  unfold rawPiece rectanglePiece
  simp_rw [Finset.mul_sum]
  trans (∑ p ∈ activeRect κ x M N, ∑ d ∈ A.filter (fun d => d ∣ p.1*p.2-1),
    markGamma (localBands κ x) I T Y η ((p.1*p.2-1)/d) *
       rectCoefficient κ x t a b (fun _ => 1) p d)
  · symm
    apply sum_subset (Finset.filter_subset _ _)
    intro p hp hbad
    have hh : ¬(Rough (roughCut κ x) p.1 ∧ Rough (roughCut κ x) p.2) :=
      fun h => hbad (Finset.mem_filter.mpr ⟨hp,h⟩)
    apply sum_eq_zero
    intro d _
    rcases not_and_or.mp hh with h|h
    · simp [rectCoefficient,rectLeft,rough,h]
    · simp [rectCoefficient,rectRight,rough,h]
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro d _
    obtain ⟨ho,hr₁,hr₂⟩ := mem_filter.mp hp
    obtain ⟨hh,hcut₁,hcut₂⟩ := mem_filter.mp ho
    have hn : p.2∈Icc 1 X :=
      mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hh).2).1),
        (mem_Ioc.mp (mem_product.mp hh).2).2.trans hN⟩
    simp only [rectCoefficient,rectLeft,rectRight,rough,hcut₁,hcut₂,hr₁,hr₂,ite_true,mul_one,
      rawCoeff,mobiusEnd,tailEnd,hn]
    field_simp [hz]



end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre

open Filter Finset
open scoped Classical BigOperators Topology
noncomputable section

private theorem log_nat_tendsto : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_ordered_budget (ε C : ℝ) (hε : 0<ε) (hC : 0≤C) :
    ∀ᶠ x : ℕ in atTop, ∀ X : ℕ, x≤X → X≤2*x →
      (1+Real.log (X:ℝ))*C*(Real.log (x:ℝ))^(-(20:ℝ)) ≤
        ε/(1+Real.log (X:ℝ)/Real.log 2)^2/(2*(2+4*Real.log (x:ℝ))^2) := by
  let k : ℝ := 1+2/Real.log 2
  let A : ℝ := 216*C*k^2
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hk : 0<k := by dsimp [k]; positivity
  filter_upwards [log_nat_tendsto.eventually_ge_atTop (max 1 (A/ε)),
    eventually_ge_atTop (2:ℕ)] with x hxlog hx X hxX hX
  let L := Real.log (x:ℝ)
  have hL : 1≤L := (le_max_left _ _).trans hxlog
  have hεL : A≤ε*L := by
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hxlog)
    simpa [mul_comm] using h
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hx0 : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hlogX : 0≤Real.log (X:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hxl : Real.log (X:ℝ) ≤ 2*L := by
    have hh : (X:ℝ)≤(x:ℝ)^2 := by exact_mod_cast
      (hX.trans (by nlinarith : 2*x≤x^2))
    have hc := Real.log_le_log hX0 hh
    rw [Real.log_pow] at hc
    exact hc
  have hcost : 1+Real.log (X:ℝ)/Real.log 2 ≤ k*L := by
    have hp := div_le_div_of_nonneg_right hxl h2.le
    dsimp [k]
    calc
      _ ≤ 1+2*L/Real.log 2 := by linarith
      _ ≤ L+2*L/Real.log 2 := by linarith
      _ = _ := by ring
  have htail : 1+Real.log (X:ℝ) ≤ 3*L := by linarith
  have hFar : 2+4*L ≤ 6*L := by linarith
  change _ ≤ ε/(1+Real.log (X:ℝ)/Real.log 2)^2/(2*(2+4*L)^2)
  apply (le_div_iff₀ (by positivity : 0<2*(2+4*L)^2)).mpr
  apply (le_div_iff₀ (by positivity : 0<(1+Real.log (X:ℝ)/Real.log 2)^2)).mpr
  calc
    _ ≤ (3*L)*C*L^(-(20:ℝ))*(2*(6*L)^2)*(k*L)^2 := by gcongr
    _ = A/L^15 := by
      unfold A
      rw [Real.rpow_neg hL0.le,show (20:ℝ)=((20:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      ring
    _ ≤ A/L := div_le_div_of_nonneg_left (by unfold A; positivity) hL0
      (le_self_pow₀ hL (by decide))
    _ ≤ ε := (div_le_iff₀ hL0).mpr hεL




theorem rectSmall_of_orderedDeep {η A : ℝ} {K : ℕ} (hK : 1≤K) (h : OrderedDeep η A K) :
    RectSmall η (1/200) K (DeepZone A) (77/100) := by
  intro N hN T hT ε hε
  obtain ⟨C,hC,hcenter⟩ := center_factor_bounded η
  have hTsub := (mem_powersetCard.mp hT).1
  have hTne : T.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hT).2]; omega)
  have hmarks : ∀ᶠ x : ℕ in atTop, ∀ d ∈ markingProducts (localBands (1/200) x) T, 8≤d := by
    filter_upwards [eventually_markingProducts_bounds (κ:=1/200) (by norm_num) (by norm_num) N
      (ε:=1) (by norm_num),
      (tendsto_bandWidth_atTop (κ:=1/200) (by norm_num)).eventually_ge_atTop (Real.log 8)]
      with x h₁ h₂
    intro d hd
    have he := (Real.exp_le_exp.mpr h₂).trans_lt (h₁ T hTsub hTne d hd).1
    rw [Real.exp_log (by norm_num)] at he
    exact_mod_cast he.le
  filter_upwards [eventually_block_start (h N hN T hT),
    eventually_block_start hmarks, eventually_ge_atTop (4:ℕ), eventually_block_start
      (eventually_ordered_budget ε C hε hC.le)] with Y hO hM hYfour hBud
  intro x X hblock hxX t ht M L hMX hLX hBox a b ha hb
  have hx : 1≤x := (show (1:ℕ)≤2 by decide).trans hblock.two
  have hCent := hcenter Y hYfour
  have hX : 1≤X := hx.trans hblock.le
  have hy : x≤Y := hblock.le.trans hblock.end_le
  let I := range N
  let S := markingProducts (localBands (1/200) x) T
  let u := mobiusEnd a
  let v := tailEnd x X b
  have hu : ∀ m, ‖u m‖≤1 := mobiusEnd_bound a ha
  have hv : ∀ n, ‖v n‖≤1 := tailEnd_bound x X b hb hX
  have hRaw :
      ‖rawPiece (1/200) x Y M L I T S η t u v‖ ≤
        (x:ℝ)*(1+|CI Y η|)*(Real.log (x:ℝ))^(-(20:ℝ)) := by
    by_cases hm : M≤L
    · exact hO x X hblock Y hy t ht M L hBox hm u v hu hv
    · rw [rawPiece_swap]
      exact hO x X hblock Y hy t ht L M (offBox_swap hBox) (by omega) v u hv hu
  rw [rect_eq_full_piece (1/200) I T η t a b hx hy hBox.2.2.2.1 (hM x X hblock),
    rectanglePiece_eq_scaled_raw (1/200) I T S η t a b hLX hX,
    norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by have := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX); positivity)]
  have hl : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  calc
    _ ≤ (1+Real.log (X:ℝ))*((x:ℝ)*(1+|CI Y η|)*(Real.log (x:ℝ))^(-(20:ℝ))) :=
      mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ ≤ (1+Real.log (X:ℝ))*((x:ℝ)*C*(Real.log (x:ℝ))^(-(20:ℝ))) := by gcongr
    _ = (x:ℝ)*((1+Real.log (X:ℝ))*C*(Real.log (x:ℝ))^(-(20:ℝ))) := by ring
    _ ≤ _ := by
      convert (mul_le_mul_of_nonneg_left (hBud x X hblock X hblock.le hblock.upper)
        (Nat.cast_nonneg x)) using 1 <;> ring


end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre.DRawPadCost

open Finset Filter Real SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section

private theorem log75_decay :
    Tendsto (fun x : ℕ => (Real.log (x:ℝ))^75 *
      Real.exp (- (Real.log (x:ℝ))^(1/200:ℝ))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15000:ℝ) 1 zero_lt_one).comp
    (tendsto_bandWidth_atTop (κ:=1/200) (by norm_num))
  apply ht.congr'
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (0:ℝ)] with x hl
  change 0≤Real.log (x:ℝ) at hl
  change (bandWidth (1/200) x)^(15000:ℝ)*Real.exp (-1*bandWidth (1/200) x)=_
  have hp : (bandWidth (1/200) x)^(15000:ℝ) = (Real.log (x:ℝ))^75 := by
    unfold bandWidth
    rw [← Real.rpow_mul hl, show (1/200:ℝ)*15000=(75:ℕ) by norm_num, Real.rpow_natCast]
  rw [hp,neg_one_mul]
  rfl

private theorem pad_H_window {x B : ℕ} (hB : 1≤B) (h4 : (2*B)^4≤x) :
    let H := 8*x/B+1
    let U := 2*B
    let X := U*H+1
    X^3≤H^4 ∧ 8*x≤B*H ∧ B*H≤9*x := by
  dsimp only
  let H := 8*x/B+1
  let U := 2*B
  let X := U*H+1
  have hb : 0<B := hB
  have hx : B≤x := calc
    _ ≤ 2*B := by omega
    _ ≤ (2*B)^4 := le_self_pow₀ (by omega) (by decide)
    _ ≤ _ := h4
  have hBH : B*H= B*(8*x/B)+B := by dsimp [H]; ring
  have hl : 8*x≤B*H := by
    have hd := Nat.mod_add_div (8*x) B
    have hz := Nat.mod_lt (8*x) hb
    rw [hBH]
    omega
  have hu : B*H≤9*x := by
    rw [hBH,mul_comm B (8*x/B)]
    nlinarith only [Nat.div_mul_le_self (8*x) B,hx]
  have hX : X≤3*(B*H) := by
    have hh : 1≤B*H := Nat.mul_pos hb (show 0<H from Nat.succ_pos _)
    dsimp [X,U]
    nlinarith
  have hH : 27*B^3≤H := by
    apply Nat.le_of_mul_le_mul_left _ hb
    nlinarith only [hl,h4]
  refine ⟨?_,hl,hu⟩
  calc
    _ ≤ (3*(B*H))^3 := Nat.pow_le_pow_left hX 3
    _ = (27*B^3)*H^3 := by ring
    _ ≤ H*H^3 := Nat.mul_le_mul_right _ hH
    _ = _ := by ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem eventually_raw_pad_cost (K : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, 1≤B → (2*B)^4≤x →
      let H := 8*x/B+1
      let U := 2*B
      let X := U*H+1
      let L := Real.log (x:ℝ)
      let J := marks (1/20) L
      let W := (Real.log 2/2)⁻¹ * Real.exp (-(L^(1/200:ℝ)))
      X^3≤H^4 ∧ 8*x≤B*H ∧ B*H≤9*x ∧
        (U:ℝ)^2*((K:ℝ)*W+padAllowance (Fin K) J W)*costFactor H H 1
          ≤ (B:ℝ)*x*L^(-(70:ℝ)) := by
  let C := 31104 * (K:ℝ) * (Real.log 2/2)⁻¹
  have hC : 0≤C := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold C
    positivity
  have hlim : Tendsto (fun x : ℕ => C*((Real.log (x:ℝ))^75 *
      Real.exp (-(Real.log (x:ℝ))^(1/200:ℝ)))) atTop (𝓝 0) := by
    have h := tendsto_const_nhds.mul log75_decay (a:=C)
    simpa only [mul_zero] using h
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim (gt_mem_nhds (by norm_num : (0:ℝ)<1)), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (9:ℕ)] with x hxexp hxlog hx B hB h4
  dsimp only
  let H := 8*x/B+1
  let L := Real.log (x:ℝ)
  let J := marks (1/20) L
  let W := (Real.log 2/2)⁻¹ * Real.exp (-(L^(1/200:ℝ)))
  obtain ⟨hx3,hlo,hhi⟩ := pad_H_window hB h4
  refine ⟨hx3,hlo,hhi,?_⟩
  have hL : 1≤L := hxlog
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hH : 0<(H:ℝ) := by exact_mod_cast (show 0<H from Nat.succ_pos _)
  have hlogH : Real.log (H:ℝ)≤2*L := by
    have hHC : H≤9*x := (by
      calc H=1*H := (one_mul _).symm
           _≤B*H := Nat.mul_le_mul_right _ hB
           _≤9*x := hhi)
    have hh : (H:ℝ)≤(x:ℝ)^2 := by exact_mod_cast
      (hHC.trans (by nlinarith : 9*x≤x^2))
    have ht := Real.log_le_log hH hh
    rwa [Real.log_pow] at ht
  have hJ : (J:ℝ)≤L := by
    unfold J marks
    exact (Nat.floor_le (Real.rpow_nonneg hL0.le _)).trans
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num : (1/20:ℝ)/100≤1)))
  have hhamb : 0 ≤ ∑ d ∈ Icc 1 H, (1:ℝ)/(d:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hham : (∑ d ∈ Icc 1 H, (1:ℝ)/(d:ℝ)) ≤ 3*L :=
    (D8.harmonic_bound H).trans (by linarith)
  have hW : 0≤W := by
    have hh := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold W
    positivity
  have hchoose : (J.choose 2:ℝ)≤L^2 :=
    (show (J.choose 2:ℝ)≤(J:ℝ)^2 by exact_mod_cast Nat.choose_le_pow J 2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 2)
  have hcK : 0≤(K:ℝ) := Nat.cast_nonneg _
  have hpad : (K:ℝ)*W+padAllowance (Fin K) J W≤4*(K:ℝ)*W*L^2 := by
    unfold padAllowance
    rw [Fintype.card_fin]
    have hLsq : L≤L^2 := le_self_pow₀ hL (by decide)
    have h₁ := mul_le_mul_of_nonneg_right hchoose hW
    have h₂ := mul_le_mul_of_nonneg_right hJ hW
    have h₃ := mul_le_mul_of_nonneg_right hLsq hW
    have h₄ := mul_le_mul_of_nonneg_right hL hW
    nlinarith only [h₁,h₂,h₃,h₄,
       mul_le_mul_of_nonneg_left (show W+(J.choose 2:ℝ)*W+(J:ℝ)*(2*W)≤4*W*L^2 by linarith) hcK]
  have hcost : costFactor H H 1≤216*(H:ℝ)*L^3 := by
    unfold costFactor
    have he := pow_le_pow_left₀ hhamb hham 3
    nlinarith only [mul_le_mul_of_nonneg_left he hH.le]
  have hbhR : (B:ℝ)*H≤9*(x:ℝ) := by exact_mod_cast hhi
  change ((2*B:ℕ):ℝ)^2*((K:ℝ)*W+padAllowance (Fin K) J W)*costFactor H H 1
    ≤ (B:ℝ)*(x:ℝ)*L^(-(70:ℝ))
  push_cast
  have hpad0 : 0≤(K:ℝ)*W+padAllowance (Fin K) J W := by unfold padAllowance; positivity
  have hc0 : 0 ≤ costFactor H H 1 := by unfold costFactor; positivity
  calc
    _ ≤ ((2:ℝ)*B)^2*(4*(K:ℝ)*W*L^2)*(216*(H:ℝ)*L^3) := by gcongr
    _ = (B:ℝ)*((B:ℝ)*H)*(3456*(K:ℝ)*W*L^5) := by ring
    _ ≤ (B:ℝ)*(9*(x:ℝ))*(3456*(K:ℝ)*W*L^5) := by gcongr
    _ = (B:ℝ)*(x:ℝ)*((C*(L^75*Real.exp (-(L^(1/200:ℝ)))))*L^(-(70:ℝ))) := by
      unfold W C
      rw [Real.rpow_neg hL0.le,show (70:ℝ)=((70:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      ring
    _ ≤ _ := by
      change C*(L^75*Real.exp (-(L^(1/200:ℝ))))<1 at hxexp
      have hxsmall := hxexp.le
      have hmul := mul_le_mul_of_nonneg_right hxsmall
        (Real.rpow_nonneg hL0.le (-(70:ℝ)))
      rw [one_mul] at hmul
      exact mul_le_mul_of_nonneg_left hmul (by positivity)


end
end SmoothPred.TransitionMarkFibre.DRawPadCost

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


set_option maxHeartbeats 1200000 in
theorem eventually_buckets (hk : 1 ≤ K) (hr : ReuseD K) (I T : Finset ℕ)
    (e : Fin K ≃ ↥T) (he : StrictMono (indicesD e)) (η : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (Y M N : ℕ) (t : ℝ) (a b : ℕ → ℂ),
      let L := log (x:ℝ)
      let A := markingProducts (localBands kappaD x) T
      deepFreq thetaD L t → typeIIOffDiagonalBox (vaughanCut x) x (ratioD L) M N →
      M ≤ N → (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
      ((levelsD A).card:ℝ) ≤ 2*L ∧ ∀ j ∈ levelsD A,
        ‖rawPiece kappaD x Y M N I T (bucketD A j) η t a b‖ ≤
          (x:ℝ)*(1+|CI Y η|)*L^(-(22:ℝ)) := by
  have hlim : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),hlim.eventually (eventually_profile K),
    hlim.eventually (eventually_canonical _ he),hlim.eventually (eventually_pair_budget hr),
    DRawPadCost.eventually_raw_pad_cost K] with x hx h hcan hpair hcost
  intro Y M N t a b L A hf hbox ho ha hb
  obtain ⟨hc,hbk⟩ := h.buckets hk rfl e hcan
  refine ⟨hc,?_⟩
  intro j hj
  let B := (2:ℕ)^j
  let S := bucketD A j
  let H := 8*x/B+1
  let U := 2*B
  let X := U*H+1
  let E := indicesD e
  let V := Vd L E
  let μ := μd L E
  let J := marks thetaD L
  let W := massW L
  have hS : S ⊆ markingProducts (localBands kappaD x) T := filter_subset _ _
  have hB := (hbk j hj).large
  have hBp : 0 < B := Nat.zero_lt_of_lt hB
  obtain ⟨hcut,hpow⟩ := h.bucket hx rfl (hbk j hj).upper
  obtain ⟨hx3,hbh,h9,herr⟩ := hcost B hBp hpow
  have hu : ∀ u ∈ S, B ≤ u ∧ u ≤ U := fun u hm =>
    ⟨((hbk j hj).mark u hm).1,((hbk j hj).mark u hm).2.le⟩
  have hw : 0 ≤ W := mul_nonneg (inv_nonneg.mpr loD_pos.le) (exp_pos _).le
  have hH : M*N ≤ B*H+1 := (hbox.2.2.2.1.trans hbh).trans (Nat.le_succ _)
  obtain ⟨r,hrep,hcs⟩ := raw_mark_bound (x := x) (Y := Y) (M := M) (N := N)
    kappaD I T S η t a b J e μ V hx ha hb hcan.prime hS hcan.nn hcan.prob
    hcan.den hw hcan.small (B := B) (H := H) (U := U) (D := H) (X := X)
    hBp hu le_rfl hx3 le_rfl hH
  have hp : ∀ i p, p ∈ labelD L E i → p ≤ roughCut kappaD x := by
    intro i p hmem
    apply (hcan.cap i p hmem).trans
    exact (Nat.le_floor_iff (exp_pos _).le).mpr h.roughP
  let m : MarkBox K := ⟨kappaD,x,M,N,B,labelD L E,r,S,hx,(h.minM hx rfl hbox.1).2,
    (h.minM hx rfl hbox.2.1).2,hB,hcut,fun i p hm => hcan.prime.prime (E i) p hm,
    hp,(hbk j hj).mark,hrep⟩
  have hrp := hpair x E m t a b hx rfl hcan rfl (hbk j hj).upper hbox ho hf ha hb
  have h9' : (B:ℝ)*H ≤ 9*x := by exact_mod_cast h9
  exact scalar_bucket h.large (Nat.cast_nonneg x) (Nat.cast_nonneg B)
    (Nat.cast_nonneg H) (by positivity) hcan.lower h9' hcs hrp herr


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ L : ℝ}


theorem ordered_deep (hk : 1 ≤ K) (hr : ReuseD K) (η A : ℝ) : OrderedDeep η A K := by
  intro n _ T ht
  have hcard := (mem_powersetCard.mp ht).2
  let e : Fin K ≃o ↥T := T.orderIsoOfFin hcard
  have he : StrictMono (indicesD e.toEquiv) := fun _ _ h => e.strictMono h
  have hlim : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_buckets hk hr (range n) T e.toEquiv he η,
    eventually_ge_atTop (1:ℕ),hlim.eventually_ge_atTop 100] with x hh hx hL
  intro Y _ t ht M N hbox ho a b ha hb
  let L := log (x:ℝ)
  let S := markingProducts (localBands kappaD x) T
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<100) hL
  obtain ⟨hc,hj⟩ := hh Y M N t a b (zone hx ht) hbox ho ha hb
  rw [raw_piece_decomp]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hj).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (scalar_sum hL (by positivity) (by positivity))

theorem rect_deep (hk : 1 ≤ K) (hr : ReuseD K) (η A : ℝ) :
    RectSmall η (1/200) K (DeepZone A) (77/100) :=
  rectSmall_of_orderedDeep hk (ordered_deep hk hr η A)

theorem deep_exists :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ η A : ℝ, RectSmall η (1/200) K (DeepZone A) (77/100) := by
  obtain ⟨K,hk,hr⟩ := exists_reuse
  exact ⟨K,hk,rect_deep hk hr⟩




end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox.VZone
open Finset Real Filter SmoothPred.D6 SmoothPred.D2 SmoothPred.D5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


structure Geometry (m : MarkBox K) (L C : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  broad : exp ((1/5)*L) ≤ m.U d
  gap : exp (L^(76/100:ℝ)/2)*(m.U d:ℝ) ≤ m.height
  large : exp (L-log 2) ≤ (m.U d:ℝ)*m.height
  small : m.height ≤ exp (2*L)
  step : (m.H d:ℝ) ≤ exp (C*L^(21/100:ℝ))
  lower : exp ((1/2)*L^(1/10:ℝ)) ≤ m.B
  range : exp L ≤ (m.M:ℝ)*m.N ∧ (m.M:ℝ)*m.N ≤ 8*exp L

def Frequency (m : MarkBox K) (L A α : ℝ) : Prop :=
  ∃ (a : ℤ) (q : ℕ) (β : ℝ), 0 < q ∧ Int.gcd a (q:ℤ) = 1 ∧
    (q:ℝ) ≤ exp (L^(1/20:ℝ)) ∧ α = (a:ℝ)/q + β ∧
    |β| *(m.M:ℝ)*m.N ≤ 16*exp (L^(1/20:ℝ)) ∧
    L^A < max (q:ℝ) (|β| *(m.M:ℝ)*m.N)

def Energy (K : ℕ) (C v A E : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (ξ : ℕ → ℂ)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
    m.BandData 1 L C v P μ V Z Δ ε → Geometry m L C d → SpacingData 1 L Z Δ ε →
    Frequency m L A α → (∀ i, ‖ξ i‖ ≤ 1) →
    m.enlargedEnergy (marks 1 L) d P ⌈L^((1:ℝ)/2)/2⌉₊ V α ξ (m.v1LocalGate μ Z Δ ε)
      ≤ 2*m.volume d*exp (-(E*(d6PathLength 1 L:ℝ)*log L))


end
end SmoothPred.TransitionMarkFibre.MarkBox.VZone

end
