import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle019
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle020
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle021

section
open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.PhaseBV

open SmoothPred.D5 SmoothPred.TransitionMarkFibre.MarkBox

def boundedCompanion (z w : Point) : Prop :=
  unitRow z w ∧ |(w.1:ℝ)| ≤ |(z.1:ℝ)|+1 ∧ |(w.2:ℝ)| ≤ |(z.2:ℝ)|+1

theorem exists_boundedCompanion {z : Point} (hz : IsCoprime z.1 z.2) :
    ∃ w, boundedCompanion z w := by
  let v := companion z
  have hv : unitRow z v := companion_unit hz
  by_cases h₁ : z.1=0
  · have hp : -(z.2*v.1)=1 := by simpa [unitRow,h₁] using hv
    have hp' : -(z.2:ℝ)*(v.1:ℝ)=1 := by exact_mod_cast (show -z.2*v.1=1 by linarith)
    have hv0 : v.1≠0 := by intro h; simp [h] at hp
    have hz0 : z.2≠0 := by intro h; simp [h] at hp
    have hm : |(z.2:ℝ)| *|(v.1:ℝ)|=1 := by simpa [abs_mul] using congrArg abs hp'
    have hn : 1≤|(z.2:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show 1≤|z.2| by have h := abs_pos.mpr hz0; omega)
    have hb : |(v.1:ℝ)|≤1 := by nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg (v.1:ℝ))]
    refine ⟨(v.1,0),?_,?_⟩
    · simpa [unitRow,h₁] using hp
    · exact ⟨by simpa [h₁] using hb,by simp; positivity⟩
  · let w := slide z v (-(v.1/z.1))
    have hw : unitRow z w := (slide_iff hv).mpr ⟨_,rfl⟩
    have he : w.1=v.1 % z.1 := by
      unfold w slide
      rw [Int.emod_def]
      ring
    have hnon : 0≤w.1 := by rw [he]; exact Int.emod_nonneg _ h₁
    have hle : w.1≤|z.1| := by
      rw [he]
      exact (Int.emod_lt_abs _ h₁).le
    have hx : |(w.1:ℝ)|≤|(z.1:ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast hnon), ← Int.cast_abs]
      exact_mod_cast hle
    have hz' : 1≤|(z.1:ℝ)| := by
      rw [←Int.cast_abs]
      exact_mod_cast (show 1≤|z.1| by have h := abs_pos.mpr h₁; omega)
    have hs : (z.1:ℝ)*(w.2:ℝ)=1+(z.2:ℝ)*(w.1:ℝ) := by
      unfold unitRow at hw
      exact_mod_cast (show z.1*w.2=1+z.2*w.1 by linarith)
    have hs' : |(z.1:ℝ)| *|(w.2:ℝ)|≤|(z.1:ℝ)| *(|(z.2:ℝ)|+1) := by
      rw [←abs_mul,hs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg (z.2:ℝ))]
    refine ⟨w,hw,by linarith,?_⟩
    exact le_of_mul_le_mul_left hs' (zero_lt_one.trans_le hz')

def smallCompanion (z : Point) : Point :=
  if hz : IsCoprime z.1 z.2 then (exists_boundedCompanion hz).choose else (0,0)

theorem smallCompanion_spec {z : Point} (hz : IsCoprime z.1 z.2) :
    boundedCompanion z (smallCompanion z) := by
  rw [smallCompanion,dite_eq_left hz]
  exact (exists_boundedCompanion hz).choose_spec

def rhoSmall (r : ℝ) (v : Point) : ℝ := tau r (smallCompanion v)/tau r v



end SmoothPred.V2.PhaseBV
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

structure BandData (m : MarkBox K) (θ L C v : ℝ) (P : ℕ)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) : Prop where
  disj : m.disjoint
  bound : ∀ i p, p ∈ m.s i → p ≤ P
  scale : m.scaledBands θ L
  sharp : (P:ℝ) ≤ exp (L^(θ/5))
  law : m.Law μ V
  lower : ∀ i, v ≤ V i
  total : (∏ i, (V i)⁻¹) ≤ exp C
  cap : m.lowerCap Z
  margin : m.margin Δ
  nonneg : ∀ i, 0 ≤ ε i
  tiny : ∀ i, ε i ≤ exp (-(L^(θ/10)/4))

structure GraphData (m : MarkBox K) (θ L C δ A : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  broad : exp (δ*L) ≤ m.U d
  gap : exp (L^(9*θ/10)/2)*(m.U d:ℝ) ≤ m.height
  large : exp (L-A) ≤ (m.U d:ℝ)*m.height
  small : m.height ≤ exp (2*L)
  step : (m.H d:ℝ) ≤ exp (C*L^(21*θ/100))

def deepFreq (θ L α : ℝ) :=
  ∃ (a : ℤ) (r : ℕ), exp (L^θ) ≤ (r:ℝ) ∧ (r:ℝ) ≤ exp (L-L^θ) ∧
    IsCoprime (r:ℤ) a ∧ |α - (a:ℝ)/r| ≤ 1/(r:ℝ)^2

def volume (m : MarkBox K) (d : ℕ) := (m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)

theorem height_round (m : MarkBox K) : 0 < m.height ∧ m.height ≤ (((m.N+1)/2:ℕ):ℝ) := by
  have hn := m.hN
  have h : m.N ≤ 2*((m.N+1)/2) := by omega
  have h' : (m.N:ℝ) ≤ 2*(((m.N+1)/2:ℕ):ℝ) := by exact_mod_cast h
  have hp : (0:ℝ) < m.N := by exact_mod_cast (show 0 < m.N by omega)
  unfold height
  constructor <;> linarith

theorem eventually_true_energy (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+3 < d6ReuseExponent θ K / 4) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      m.BandData θ L C v P μ V Z Δ ε → m.GraphData θ L C δ A d → deepFreq θ L α →
      (∀ i, ‖ξ i‖ ≤ 1) →
      m.fullEnergy (marks θ L) d P ⌈L^(θ/2)/2⌉₊ V α ξ (m.spacingGate μ Z Δ ε) ≤
        2*m.volume d*exp (-(E*d6PathLength θ L*log L)) := by
  filter_upwards [eventually_zero_energy hθ ht hc hd he hv hK,
    eventually_physical_nonzero hθ ht hd he hc A K,eventually_gt_atTop (0:ℝ)] with L h₁ h₂ hL
  intro m d P α ξ μ V Z Δ ε hB hG hF hξ
  obtain ⟨a,r,hlo,hhi,hcop,herr⟩ := hF
  obtain ⟨T,hT,hNZ⟩ := h₂ m d P α a r hG.pos hB.disj hB.bound hG.broad hG.gap hG.large
    hG.small hlo hhi hcop herr hG.step hB.sharp V ξ _ hB.law.positive hB.total hξ
    (m.spacing_shear μ Z Δ ε)
  have hU := m.hU hG.pos
  have hV := m.height_round
  have huv : m.U d ≤ (m.N+1)/2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity))).trans
      (hG.gap.trans hV.2)
  have hZ := h₁ m d P α ξ μ V Z Δ ε hG.pos hB.disj hB.scale hG.broad huv hG.step
    hB.sharp hξ hB.law hB.lower hB.cap hB.margin hB.nonneg hB.tiny T hT
  have hp : 0 < (m.U d:ℝ)*m.height := mul_pos (by positivity) hV.1
  have hq : (m.U d:ℝ)*m.height ≤ m.volume d := mul_le_mul_of_nonneg_left hV.2 (by positivity)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp] at hNZ
  have hZ := (div_le_iff₀ (hp.trans_le hq)).mp hZ
  let t := m.fullEnergy (marks θ L) d P ⌈L^(θ/2)/2⌉₊ V α ξ (m.spacingGate μ Z Δ ε)
  have hnn : t ≤ ‖(t:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  apply hnn.trans
  apply (norm_le_norm_sub_add (t:ℂ) (zeroSum T V d α ξ)).trans
  apply (add_le_add (hNZ.trans (mul_le_mul_of_nonneg_left hq (exp_pos _).le)) hZ).trans
  unfold volume
  exact le_of_eq (by ring)

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


open Filter SmoothPred.D6 SmoothPred.V2.PhaseBV SmoothPred.V2.Count
open scoped Matrix Matrix.Norms.L2Operator
variable {v E L C ρ : ℝ} {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}
  {S : Finset (PhysicalState K J)} {R : ℕ}

structure StateGate (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ)
    (Δ ε : Fin K → ℝ) (ρ : ℝ) (x : PhysicalState K J) : Prop where
  prim : IsCoprime x.1.1 x.1.2
  labels : slotListOK m.bands x.2
  lo : 1/16 ≤ tau ρ x.1
  hi : tau ρ x.1 ≤ 16
  mass : ∀ I : Finset (Fin K), ∀ hi : I.Nonempty,
    m.badMass μ x.2 I (Z (I.max' hi)) (rhoSmall ρ x.1) (Δ (I.max' hi)) ≤ ε (I.max' hi)

theorem coord_tau (ρ : ℝ) (z : Point) : rootCoord 1 ρ z = tau ρ z := by
  simp [rootCoord,tau]

theorem good_window (hb : m.BandData 1 L C v P μ V Z Δ ε)
    (hg : ∀ x ∈ S, StateGate m μ Z Δ ε ρ x) :
    Window m (goodPosition (S:=S) (P:=P) (H:=R)) goodMask 1 ρ μ V Z Δ R (smallMass L) := by
  have hz (x : GoodStateMask S P R) := hg x.val.1.val x.val.1.property
  refine ⟨⟨?_,fun x => x.property.2,fun x => (hz x).prim,?_,?_,fun x => (hz x).labels⟩,
    hb.disj,hb.bound,hb.law,hb.cap,hb.margin,fun x => x.property.1,(exp_pos _).le,?_⟩
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
  · intro x
    rw [coord_tau]
    exact (hz x).lo
  · intro x
    rw [coord_tau]
    exact (hz x).hi
  · intro x
    let z := (goodPosition x).1
    have hs : unitRow z (smallCompanion z) := (smallCompanion_spec (hz x).prim).1
    refine ⟨smallCompanion z,?_,?_⟩
    · change V5.det z (smallCompanion z) = 1
      rw [V5.det,mul_comm (smallCompanion z).1]
      exact hs
    · intro I hi
      rw [coord_tau,coord_tau]
      exact ((hz x).mass I hi).trans (hb.tiny _)

variable {q : ℕ} [NeZero q]
def emptyMiddle (S : Finset (PhysicalState K J)) (P R : ℕ)
    (m : MarkBox K) (d : ℕ) (V : Fin K → ℝ) (β U H s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : DetOneRows (ZMod q)) :=
  sliceMat m d (goodPosition (S:=S) (P:=P) (H:=R)) goodMask
    (modelEdgeValue V d β U H s t ρ a ξ γ) ∅ ∅

theorem middle_change (hb : m.BandData 1 L C v P μ V Z Δ ε) (hv : 0 < v)
    (hg : ∀ x ∈ S, StateGate m μ Z Δ ε ρ x) (hd : 0 < d)
    (hD : decay K J R (smallMass L) ≤ 1) (β U H s t : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (hξ : ∀ i, ‖ξ i‖ ≤ 1) (γ : DetOneRows (ZMod q)) :
    ‖goodMiddle (S:=S) (P:=P) (H:=R) m d V β U H s t ρ a ξ γ -
      emptyMiddle S P R m d V β U H s t ρ a ξ γ‖ ≤
      totalC K v * Real.sqrt (decay K J R (smallMass L)) := by
  have hc : Bounded m d P V (modelEdgeValue (J:=J) V d β U H s t ρ a ξ γ) :=
    fun x y k hk => model_atom (u:=(y,k)) hb.law.positive hd hk β U H s t ρ a ξ hξ γ
  exact (good_window hb hg).change_norm hc hv hb.lower hD

set_option maxHeartbeats 1000000 in
theorem eventually_good_middle (hv : 0 < v) (hE : 0 ≤ E) (hk : 2*E < d6ReuseExponent 1 K) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (C ρ : ℝ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
      (S : Finset (PhysicalState K (marks 1 L))),
      m.BandData 1 L C v P μ V Z Δ ε → (∀ x ∈ S, StateGate m μ Z Δ ε ρ x) →
      0 < d → ∀ (q : ℕ) [NeZero q] (β U H s t : ℝ) (a : ℤ) (ξ : ℕ → ℂ),
      (∀ i, ‖ξ i‖ ≤ 1) → ∀ γ : DetOneRows (ZMod q),
      ‖goodMiddle (S:=S) (P:=P) (H:=rankCap K L) m d V β U H s t ρ a ξ γ -
        emptyMiddle S P (rankCap K L) m d V β U H s t ρ a ξ γ‖ ≤ L^(-E) := by
  filter_upwards [eventually_scale hE hk v] with L hscale
  intro m d P C ρ μ V Z Δ ε S hb hg hd q _ β U H s t a ξ hξ γ
  exact (middle_change hb hv hg hd hscale.1 β U H s t a ξ hξ γ).trans hscale.2


end
end SmoothPred.V4.Actual

end


section
open Finset Set
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P : ℕ}

theorem tag_dvd_labelProdAt {u : (D5.PhysicalState K J)} {p : PrimeTag P} (hp : p ∈ stateTags u P) :
    tagValue p ∣ labelProdAt u := by
  obtain ⟨i,j,hij⟩ := (Finset.mem_filter.mp hp).2
  rw [← hij]
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

theorem fullChoice_shared_dvd_det (m : MarkBox K) {d : ℕ} {u v : (D5.PhysicalState K J)}
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v)
    {p : PrimeTag P} (hu : p ∈ stateTags u P) (hv : p ∈ stateTags v P) :
    (tagValue p:ℤ) ∣ crossV u.1 v.1 := by
  obtain ⟨_,hAllowed⟩ := PhysicalWalk.mem_admissibleChoices.mp hk
  let e := decodeSlot (u,v,k)
  have h₁ : e.srcProd=labelProdAt u := by
    unfold SlotOp.srcProd labelProdAt
    rw [decoded_src u v k]
  have h₂ : e.dstProd=labelProdAt v := by
    have hDst : e.dst=v.2 := hAllowed.2.1
    unfold SlotOp.dstProd labelProdAt
    rw [hDst]
  have hD : crossV u.1 v.1 = (e.srcProd:ℤ)-(e.dstProd:ℤ) := hAllowed.2.2.2.2.2
  rw [hD,h₁,h₂]
  exact dvd_sub (Int.natCast_dvd_natCast.mpr (tag_dvd_labelProdAt hu))
    (Int.natCast_dvd_natCast.mpr (tag_dvd_labelProdAt hv))

theorem fullChoice_shared_tagLine (m : MarkBox K) {d : ℕ} {u v : (D5.PhysicalState K J)}
    (hprimU : IsCoprime u.1.1 u.1.2) (hprimV : IsCoprime v.1.1 v.1.2)
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v)
    {p : PrimeTag P} (hu : p ∈ stateTags u P) (hv : p ∈ stateTags v P) :
    tagLine p u.1=tagLine p v.1 :=
  (tagLine_eq_iff p hprimU hprimV).mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (fullChoice_shared_dvd_det m hk hu hv))

theorem model_fullMat_shared_tagLine (m : MarkBox K) {d q : ℕ} [NeZero q]
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ)
    (γ : V2.Count.DetOneRows (ZMod q)) {u v : (D5.PhysicalState K J)}
    (hprimU : IsCoprime u.1.1 u.1.2) (hprimV : IsCoprime v.1.1 v.1.2)
    (hne : modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ u v ≠ 0)
    {p : PrimeTag P} (hu : p ∈ stateTags u P) (hv : p ∈ stateTags v P) :
    tagLine p u.1=tagLine p v.1 := by
  have hk : ∃ k, k ∈ m.fullChoices J d P u v := by
    by_contra! he
    exact hne (Finset.sum_eq_zero fun k hk => (he k hk).elim)
  obtain ⟨k,hk⟩ := hk
  exact fullChoice_shared_tagLine m hprimU hprimV hk hu hv

end SmoothPred.V2.Intrinsic
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Intrinsic SmoothPred.V4
open SmoothPred.V4.Register SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P d : ℕ} {m : MarkBox K}

def choicePick (k : (PhysicalChoice K J)) : ((Fin K → Fin (J+1))) := fun i => (k i).1

def retainedLabels (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) : Fin K → Fin (J+1) → ℕ :=
  fun i j => if j=pick i then 0 else u.2 i j

def retainedTags (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) : (Finset (PrimeTag P)) :=
  univ.filter fun p => ∃ i j, j≠pick i ∧ u.2 i j=tagValue p

def slotScalar (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) : ℕ :=
  ∏ i, u.2 i (pick i)

theorem retainedLabels_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)}
    (hk : k ∈ m.fullChoices J d P u v) :
    retainedLabels (choicePick k) u = retainedLabels (choicePick k) v := by
  funext i j
  unfold retainedLabels choicePick
  by_cases h : j = (k i).1
  · simp [h]
  · simp only [h,ite_false]
    have hL := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
      (padGate d) u v k hk i) j
    rw [Function.update_apply,ite_eq_right h] at hL
    exact hL.symm

theorem retainedTag_iff {u v : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))}
    (h : retainedLabels pick u = retainedLabels pick v) (p : PrimeTag P) :
    p∈retainedTags pick u ↔ p∈retainedTags pick v := by
  simp only [retainedTags,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,j,hij,hv⟩
    have hh := congrFun (congrFun h i) j
    simp only [retainedLabels,hij,ite_false] at hh
    exact ⟨i,j,hij,hh.symm.trans hv⟩
  · rintro ⟨i,j,hij,hv⟩
    have hh := congrFun (congrFun h i) j
    simp only [retainedLabels,hij,ite_false] at hh
    exact ⟨i,j,hij,hh.trans hv⟩

theorem retainedTag_state {u : (PhysicalState K J)} {pick : ((Fin K → Fin (J+1)))} {p : PrimeTag P}
    (hp : p ∈ retainedTags pick u) : p ∈ stateTags u P := by
  obtain ⟨i,j,_,hj⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,i,j,hj⟩

theorem empty_masks_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hk : k ∈ m.fullChoices J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (hm : middle u v E F a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue) = ∅)
    (hOut : leaving u k F = ∅) : E=F := by
  ext p
  constructor
  · intro hEp
    have hu := fun h => disjoint_left.mp hE h hEp
    by_cases hv : p ∈ stateTags v P
    · obtain ⟨i,j,hj⟩ := (mem_filter.mp hv).2
      have hh := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
        (padGate d) u v k hk i) j
      rw [Function.update_apply] at hh
      by_cases he : j=(k i).1
      · rw [ite_eq_left he] at hh
        have hi : i∈reused (v,k) (E.image tagValue) :=
          mem_filter.mpr ⟨mem_univ _,by
            unfold incoming
            rw [←hh,hj]
            exact mem_image_of_mem _ hEp⟩
        exact (show False by simpa only [hIn,Finset.notMem_empty] using hi).elim
      · rw [ite_eq_right he] at hh
        exact (hu (mem_filter.mpr ⟨mem_univ _,i,j,hh.symm.trans hj⟩)).elim
    · exact (kept_mask p hu hv hm).mp hEp
  · intro hFp
    have hv := fun h => disjoint_left.mp hF h hFp
    by_cases hu : p ∈ stateTags u P
    · obtain ⟨i,hi⟩ := released_fixed hk p hu hv
      have hI : i∈leaving u k F := mem_filter.mpr ⟨mem_univ _,hi ▸ mem_image_of_mem _ hFp⟩
      exact (show False by simpa only [hOut,Finset.notMem_empty] using hI).elim
    · exact (kept_mask p hu hv hm).mpr hFp

def supportedDraw (u : (PhysicalState K J)) (E : (Finset (PrimeTag P))) (a : Draw P) : Prop :=
  (∀ p∈stateTags u P, a p = tagLine p u.1) ∧
  (∀ p, p∉stateTags u P → p∉E → a p = ⟨0,Nat.succ_pos _⟩)

def freeDraw (E : (Finset (PrimeTag P))) (a : Draw P) : Draw P :=
  fun p => if p∈E then a p else ⟨0,Nat.succ_pos _⟩

def retainedLines (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) : Draw P :=
  fun p => if p∈retainedTags pick u then tagLine p u.1 else ⟨0,Nat.succ_pos _⟩

theorem middle_supported_col {u v : (PhysicalState K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hn : middle u v E F a b ≠ 0) : supportedDraw v F b := by
  have h := middleDraw_unique _ _ _ _ _ _ hn
  refine ⟨?_,?_⟩
  · intro p hp
    have hh := congrFun h p
    simpa [middleDraw,actualMode,hp,middleTarget] using hh
  · intro p hp hf
    have hh := congrFun h p
    simpa [middleDraw,actualMode,hp,hf,middleTarget] using hh

theorem middle_supported_row {u v : (PhysicalState K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hn : middle u v E F a b ≠ 0) : supportedDraw u E a := by
  have H : middle v u F E b a = star (middle u v E F a b) := by
    unfold middle
    rw [← Matrix.conjTranspose_apply,tensor_adjoint]
    simp_rw [frame_star]
  exact middle_supported_col (H ▸ (star_ne_zero.mpr hn))

theorem middle_unchanged_free {u v : (PhysicalState K J)} {E : (Finset (PrimeTag P))} {a b : Draw P}
    (hu : Disjoint (stateTags u P) E) (hv : Disjoint (stateTags v P) E)
    (hn : middle u v E E a b ≠ 0) : freeDraw E a=freeDraw E b := by
  funext p
  by_cases hp : p ∈ E
  · have h₁ : p ∉ stateTags u P := fun h => disjoint_left.mp hu h hp
    have h₂ : p ∉ stateTags v P := fun h => disjoint_left.mp hv h hp
    have h := congrFun (middleDraw_unique _ _ _ _ _ _ hn) p
    simp only [freeDraw,hp,ite_true]
    simpa only [middleDraw,actualMode,h₁,h₂,hp,ite_false,ite_true,middleTarget] using h.symm
  · simp only [freeDraw,hp,ite_false]

theorem retainedLines_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)}
    (hu : IsCoprime u.1.1 u.1.2) (hv : IsCoprime v.1.1 v.1.2)
    (hk : k ∈ m.fullChoices J d P u v) :
    retainedLines (P:=P) (choicePick k) u = retainedLines (choicePick k) v := by
  funext p
  have he := retainedTag_iff (retainedLabels_eq hk) p
  by_cases hp : p ∈ retainedTags (choicePick k) u
  · have hq := he.mp hp
    simp only [retainedLines,hp,hq,ite_true]
    exact fullChoice_shared_tagLine m hu hv hk (retainedTag_state hp) (retainedTag_state hq)
  · simp only [retainedLines,hp,he.not.mp hp,ite_false]

abbrev EmptyKey (K J P : ℕ) :=
  (Fin K → Fin (J+1) → ℕ) × Finset (PrimeTag P) × Draw P × Draw P

def emptyKey (pick : ((Fin K → Fin (J+1)))) (u : (PhysicalState K J)) (E : (Finset (PrimeTag P))) (a : Draw P) : EmptyKey K J P :=
  (retainedLabels pick u,E,freeDraw E a,retainedLines pick u)

theorem empty_key_eq {u v : (PhysicalState K J)} {k : (PhysicalChoice K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hpu : IsCoprime u.1.1 u.1.2) (hpv : IsCoprime v.1.1 v.1.2)
    (hk : k ∈ m.fullChoices J d P u v)
    (hE : Disjoint (stateTags u P) E) (hF : Disjoint (stateTags v P) F)
    (hm : middle u v E F a b ≠ 0)
    (hIn : reused (v,k) (E.image tagValue) = ∅)
    (hOut : leaving u k F = ∅) :
    emptyKey (choicePick k) u E a = emptyKey (choicePick k) v F b := by
  obtain rfl := empty_masks_eq hk hE hF hm hIn hOut
  exact Prod.ext (retainedLabels_eq hk) (Prod.ext rfl
    (Prod.ext (middle_unchanged_free hE hF hm) (retainedLines_eq hpu hpv hk)))

theorem slotScalar_injective_in_band (hD : m.disjoint) (pick : ((Fin K → Fin (J+1)))) {u v : (PhysicalState K J)}
    (hu : slotListOK m.bands u.2) (hv : slotListOK m.bands v.2)
    (hh : slotScalar pick u=slotScalar pick v) :
    ∀ i, u.2 i (pick i)=v.2 i (pick i) := by
  intro i
  exact SmoothPred.D6.band_prime_products_injective (univ : Finset (Fin K)) m.s
    (fun i j hij => disjoint_left.mpr fun p hi hj => hij (hD i j p hi hj))
    (fun i => u.2 i (pick i)) (fun i => v.2 i (pick i))
    (fun i _ => ⟨(hu i).2 _,m.hp _ _ ((hu i).2 _)⟩)
    (fun i _ => ⟨(hv i).2 _,m.hp _ _ ((hv i).2 _)⟩) hh i (mem_univ _)

theorem empty_key_position_scalar_inj {u v : (PhysicalState K J)} {E F : (Finset (PrimeTag P))} {a b : Draw P}
    (hD : m.disjoint) (pick : ((Fin K → Fin (J+1))))
    (hu : slotListOK m.bands u.2) (hv : slotListOK m.bands v.2)
    (ha : supportedDraw u E a) (hb : supportedDraw v F b)
    (hKey : emptyKey pick u E a=emptyKey pick v F b)
    (hpos : u.1=v.1) (hsc : slotScalar pick u=slotScalar pick v) : u=v ∧ E=F ∧ a=b := by
  have hL : retainedLabels pick u = retainedLabels pick v := congrArg Prod.fst hKey
  have he : E=F := congrArg (fun x : EmptyKey K J P => x.2.1) hKey
  subst F
  have hA : freeDraw E a=freeDraw E b := congrArg (fun x : EmptyKey K J P => x.2.2.1) hKey
  have hst : u=v := by
    apply Prod.ext hpos
    funext i j
    by_cases h : j=pick i
    · rw [h]
      exact slotScalar_injective_in_band hD pick hu hv hsc i
    · have h' := congrFun (congrFun hL i) j
      simpa only [retainedLabels,h,ite_false] using h'
  subst v
  refine ⟨rfl,rfl,?_⟩
  funext p
  by_cases h : p ∈ E
  · have H := congrFun hA p
    simpa only [freeDraw,h,ite_true] using H
  · by_cases hp : p ∈ stateTags u P
    · exact (ha.1 p hp).trans (hb.1 p hp).symm
    · exact (ha.2 p hp h).trans (hb.2 p hp h).symm

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ} (m : MarkBox K)

def badSource (J d : ℕ) (good : PhysicalState K J → Prop) :=
  (m.complete J d).filter fun u => ¬ good u

def badSourceMass (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop) : ℝ :=
  ∑ u ∈ m.badSource J d good, ∑ v ∈ m.complete J d,
    |statePrefactor V J| * ‖m.onStates J d a b u‖ * ‖m.onStates J d a b v‖ *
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




theorem fullPair_trimmed_le_badSourceMass {d P : ℕ}
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) (good : PhysicalState K J → Prop) :
    ‖m.fullPair J d P V t a b ξ (m.complete J d) -
      m.fullPair J d P V t a b ξ (m.trimmed J d good)‖ ≤
      2*m.badSourceMass J d P V t a b ξ good := by
  let S := m.complete J d
  let T := m.trimmed J d good
  let B := m.badSource J d good
  let z (u v : PhysicalState K J) :=
    ((statePrefactor V J:ℝ):ℂ)*star (m.onStates J d a b u)*
      (m.fullMat J d P V t ξ u v*m.onStates J d a b v)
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
  rw [pair_as_edges,pair_as_edges]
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
    rw [show |statePrefactor V J| * ‖m.onStates J d a b u‖ *
      (‖m.fullMat J d P V t ξ u v‖ * ‖m.onStates J d a b v‖) =
      (|statePrefactor V J| * ‖m.onStates J d a b u‖ * ‖m.onStates J d a b v‖) *
        ‖m.fullMat J d P V t ξ u v‖ by ring]
    exact mul_le_mul_of_nonneg_left he (by positivity)


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

abbrev Directed (K J : ℕ) := Σ _ : PhysicalState K J, Σ _ : PhysicalState K J, PhysicalChoice K J
abbrev EdgeCode (K J : ℕ) := SlotOp (Fin K) J ℕ × Point

variable {K J : ℕ} (m : MarkBox K)

def badEdges (J d P : ℕ) (good : PhysicalState K J → Prop) : Finset (Directed K J) :=
  (m.badSource J d good).sigma (fun u => (m.complete J d).sigma (m.fullChoices J d P u))

theorem mem_badEdges {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J} :
    e ∈ m.badEdges J d P good ↔ e.1 ∈ m.complete J d ∧ ¬ good e.1 ∧
      e.2.1 ∈ m.complete J d ∧ e.2.2 ∈ m.fullChoices J d P e.1 e.2.1 := by
  unfold badEdges badSource
  simp only [mem_sigma,mem_filter]
  tauto

def edgeComplement (u : Point) : Point :=
  if h : 0 < u.1 ∧ IsCoprime u.1 u.2 then
    Classical.choose (exists_unique_root h.1 h.2).exists else (0,0)

theorem edgeComplement_canonical {u : Point} (h : 0 < u.1 ∧ IsCoprime u.1 u.2) :
    canonical u (edgeComplement u) := by
  rw [edgeComplement,dite_eq_left h]
  exact Classical.choose_spec (exists_unique_root h.1 h.2).exists

theorem source_canonical {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    canonical e.1.1 (edgeComplement e.1.1) := by
  have hu := (m.mem_badEdges.mp he).1
  have h1 : 0 ≤ e.1.1.1 := (m.geometry hu).1.1
  have h2 : m.U d ≤ e.1.1.1.natAbs := (m.geometry hu).2.1.1
  have h3 := m.hU hd
  have h4 : IsCoprime e.1.1.1 e.1.1.2 := ((m.mem_complete _).mp hu).1.2
  exact edgeComplement_canonical ⟨by omega,h4⟩

def edgeCode (e : Directed K J) : EdgeCode K J :=
  (decodeSlot (e.1,e.2.1,e.2.2), extract e.1.1 (edgeComplement e.1.1) e.2.1.1)

def edgeRoot (e : Directed K J) : D3.Root :=
  ⟨e.1.1.1.natAbs,(edgeComplement e.1.1).1.natAbs,e.1.1.2.natAbs,(edgeComplement e.1.1).2⟩

def badEdgeCodes (J d P : ℕ) (good : PhysicalState K J → Prop) :=
  (m.badEdges J d P good).image edgeCode

def badEdgeFibre (J d P : ℕ) (good : PhysicalState K J → Prop) (c : EdgeCode K J) :=
  (m.badEdges J d P good).filter (fun e => edgeCode e = c)

theorem code_src (e : Directed K J) : (edgeCode e).1.src = e.1.2 :=
  decoded_src e.1 e.2.1 e.2.2

theorem code_dst {d P : ℕ} {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (edgeCode e).1.dst = e.2.1.2 := by
  exact (PhysicalWalk.mem_admissibleChoices.mp (m.mem_badEdges.mp he).2.2.2).2.2.1

theorem code_at (e : Directed K J) (i : Fin K) :
    ((edgeCode e).1.pick i,(edgeCode e).1.new i) = e.2.2 i := Prod.eta _

theorem root_range {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (0 ≤ e.1.1.1 ∧ 0 ≤ (edgeComplement e.1.1).1 ∧ 0 ≤ e.1.1.2) ∧
    (m.U d ≤ (edgeRoot e).u ∧ (edgeRoot e).u ≤ 16*m.U d) ∧
    ((m.N+1)/2 ≤ (edgeRoot e).v ∧ (edgeRoot e).v ≤ 2*((m.N+1)/2)) := by
  have hu := (m.mem_badEdges.mp he).1
  have hg := m.geometry hu
  exact ⟨⟨hg.1.1,(m.source_canonical hd he).2.1,hg.1.2⟩,hg.2.1,hg.2.2.1⟩

theorem edgeRoot_inj {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop} {c : EdgeCode K J} :
    Set.InjOn (edgeRoot : Directed K J → D3.Root) ↑(m.badEdgeFibre J d P good c) := by
  intro e he f hf h
  obtain ⟨he, hec⟩ := mem_filter.mp he
  obtain ⟨hf, hfc⟩ := mem_filter.mp hf
  have hc : edgeCode e = edgeCode f := hec.trans hfc.symm
  have hg₁ := (m.root_range hd he).1
  have hg₂ := (m.root_range hd hf).1
  simp only [edgeRoot,D3.Root.mk.injEq] at h
  have hup : e.1.1 = f.1.1 := Prod.ext (by omega) (by omega)
  have hu : e.1 = f.1 := Prod.ext hup (by rw [← code_src e, ← code_src f,hc])
  have hzp : e.2.1.1 = f.2.1.1 := by
    have hz : (edgeCode e).2 = (edgeCode f).2 := congrArg Prod.snd hc
    have hs := place_extract (m.source_canonical hd he).1 e.2.1.1
    have ht := place_extract (m.source_canonical hd hf).1 f.2.1.1
    change extract e.1.1 (edgeComplement e.1.1) e.2.1.1 =
      extract f.1.1 (edgeComplement f.1.1) f.2.1.1 at hz
    rw [hup] at hs hz
    rw [hz,ht] at hs
    exact hs.symm
  have hv : e.2.1 = f.2.1 := Prod.ext hzp (by rw [← m.code_dst he, ← m.code_dst hf,hc])
  have hk : e.2.2 = f.2.2 := by
    funext i
    rw [← code_at e i, ← code_at f i,hc]
  obtain ⟨u,v,k⟩ := e
  obtain ⟨u',v',k'⟩ := f
  dsimp only at hu hv hk ⊢
  rw [hu,hv,hk]

theorem edgeRoot_unit {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) : (edgeRoot e).IsUnit := by
  obtain ⟨h1,h2,h3⟩ := (m.root_range hd he).1
  simp only [D3.Root.IsUnit,edgeRoot,Int.natCast_natAbs,abs_of_nonneg h1,abs_of_nonneg h2,
    abs_of_nonneg h3]
  have hu := (m.source_canonical hd he).1
  change e.1.1.1 * (edgeComplement e.1.1).2 -
    e.1.1.2*(edgeComplement e.1.1).1 = 1 at hu
  linear_combination hu

theorem first_fraction_bounds {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    0 ≤ ((edgeRoot e).c:ℝ)/(edgeRoot e).u ∧
      ((edgeRoot e).c:ℝ)/(edgeRoot e).u ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  have hu0 : 0 < (edgeRoot e).u := (m.hU hd).trans_le (m.root_range hd he).2.1.1
  apply (div_le_one (Nat.cast_pos.mpr hu0)).2
  apply Nat.cast_le.mpr
  have hlt := (m.source_canonical hd he).2.2
  have hr := (m.root_range hd he).1
  unfold edgeRoot
  dsimp
  omega

theorem code_second_coord {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {e : Directed K J} (he : e ∈ m.badEdges J d P good) :
    (edgeCode e).2.2 = ((edgeCode e).1.srcProd:ℤ)-((edgeCode e).1.dstProd:ℤ) := by
  have hh := (PhysicalWalk.mem_admissibleChoices.mp (m.mem_badEdges.mp he).2.2.2).2.2.2.2.2.2
  change crossV e.1.1 e.2.1.1 = _ at hh
  exact hh

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ} (m : MarkBox K)

def edgeTags (e : SlotOp (Fin K) J ℕ) : Finset ℕ :=
  ((univ : Finset (Fin K × Fin (J+1))).image fun p => e.src p.1 p.2) ∪
    ((univ : Finset (Fin K × Fin (J+1))).image fun p => e.dst p.1 p.2)

def angleOf (r : D3.Root) : ℝ := (r.c:ℝ)/r.u

theorem edgeValid {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (he : e ∈ m.badEdges J d P good) : (edgeCode e).1.Valid m.bands :=
  (PhysicalWalk.mem_admissibleChoices.mp (m.mem_badEdges.mp he).2.2.2).2.1

theorem edgeTags_prime {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (he : e ∈ m.badEdges J d P good) : ∀ p ∈ edgeTags (edgeCode e).1, p.Prime := by
  intro p hp
  unfold edgeTags at hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    rw [code_src]
    exact m.hp _ _ ((m.geometry (m.mem_badEdges.mp he).1).2.2.2.1 i j)
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    rw [m.code_dst he]
    exact m.hp _ _ ((m.geometry (m.mem_badEdges.mp he).2.2.1).2.2.2.1 i j)

private theorem slot_divides_horiz {d : ℕ} {u : PhysicalState K J}
    (hu : u ∈ m.complete J d) (i : Fin K) (j : Fin (J+1)) :
    (u.2 i j:ℤ) ∣ u.1.1 := by
  have h := m.geometry hu
  have hh : u.2 i j ∣ labelProdAt u := (dvd_prod_of_mem (u.2 i) (mem_univ j)).trans
    (dvd_prod_of_mem (fun i => ∏ j, u.2 i j) (mem_univ i))
  have hp := hh.trans h.2.2.2.2
  have hp' : (u.2 i j:ℤ) ∣ (u.1.1.natAbs:ℤ) := by exact_mod_cast hp
  simpa only [Int.natCast_natAbs,abs_of_nonneg h.1.1] using hp'



theorem edge_labelled_line {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} {p : ℕ} (hp : p ∈ edgeTags c.1)
    (hc : (m.badEdgeFibre J d P good c).Nonempty) :
    ∃ x y z w : ℤ, x*w-y*z=1 ∧ ∀ e ∈ m.badEdgeFibre J d P good c,
      (p:ℤ) ∣ ((edgeRoot e).u:ℤ)*x + ((edgeRoot e).c:ℤ)*y := by
  unfold edgeTags at hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    refine ⟨1,0,0,1,by decide,?_⟩
    intro e he
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    have hu := (m.mem_badEdges.mp he).1
    have hh := m.slot_divides_horiz hu i j
    have hc1 : (edgeCode e).1 = c.1 := congrArg Prod.fst hcode
    have hr : c.1.src i j = e.1.2 i j := by rw [← hc1,code_src]
    rw [hr,edgeRoot]
    simp only [Int.natCast_natAbs,abs_of_nonneg (m.root_range hd he).1.1,mul_one,mul_zero,add_zero]
    exact hh
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
    obtain ⟨e,he⟩ := hc
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    have hv := (m.mem_badEdges.mp he).2.2.1
    have hz : c.2 = extract e.1.1 (edgeComplement e.1.1) e.2.1.1 := (congrArg Prod.snd hcode).symm
    have hep : place e.1.1 (edgeComplement e.1.1) c.2 = e.2.1.1 := by
      rw [hz,place_extract (m.source_canonical hd he).1]
    have hcop : IsCoprime c.2.1 c.2.2 := (place_primitive (m.source_canonical hd he).1 c.2).mp
      (by rw [hep]; exact ((m.mem_complete _).mp hv).1.2)
    obtain ⟨w,z,hwz⟩ := hcop
    refine ⟨c.2.1,c.2.2,-z,w,by linear_combination hwz,?_⟩
    intro f hf
    obtain ⟨hf,hcode'⟩ := mem_filter.mp hf
    have hv' := (m.mem_badEdges.mp hf).2.2.1
    have hc1 : (edgeCode f).1 = c.1 := congrArg Prod.fst hcode'
    have hr : c.1.dst i j = f.2.1.2 i j := by rw [← hc1,m.code_dst hf]
    rw [hr,edgeRoot]
    have hgeom := (m.root_range hd hf).1
    simp only [Int.natCast_natAbs,abs_of_nonneg hgeom.1,abs_of_nonneg hgeom.2.1]
    have hz' : c.2 = extract f.1.1 (edgeComplement f.1.1) f.2.1.1 := (congrArg Prod.snd hcode').symm
    have he' : f.1.1.1*c.2.1+(edgeComplement f.1.1).1*c.2.2 = f.2.1.1.1 :=
      congrArg Prod.fst (by rw [hz',place_extract (m.source_canonical hd hf).1] :
        place f.1.1 (edgeComplement f.1.1) c.2 = f.2.1.1)
    rw [he']
    exact m.slot_divides_horiz hv' i j




theorem edge_tau_range {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} {e : Directed K J} (he : e ∈ m.badEdgeFibre J d P good c) :
    (1:ℝ)/16 ≤ (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) ∧
      (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) ≤ 16 := by
  obtain ⟨he,hcode⟩ := mem_filter.mp he
  have g1 := m.geometry (m.mem_badEdges.mp he).1
  have g2 := m.geometry (m.mem_badEdges.mp he).2.2.1
  have hs := (m.root_range hd he).1
  have hU : (0:ℝ) < m.U d := by exact_mod_cast m.hU hd
  have hcast {z : ℤ} (hz : 0 ≤ z) : (z.natAbs:ℝ) = (z:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)
  have h1 : (m.U d:ℝ) ≤ (e.1.1.1:ℝ) := by
    have h : (m.U d:ℝ) ≤ (e.1.1.1.natAbs:ℝ) := by exact_mod_cast g1.2.1.1
    rwa [hcast hs.1] at h
  have h2 : (e.1.1.1:ℝ) ≤ 16*(m.U d:ℝ) := by
    have h : (e.1.1.1.natAbs:ℝ) ≤ 16*(m.U d:ℝ) := by exact_mod_cast g1.2.1.2
    rwa [hcast hs.1] at h
  have h3 : (m.U d:ℝ) ≤ (e.2.1.1.1:ℝ) := by
    have h : (m.U d:ℝ) ≤ (e.2.1.1.1.natAbs:ℝ) := by exact_mod_cast g2.2.1.1
    rwa [hcast g2.1.1] at h
  have h4 : (e.2.1.1.1:ℝ) ≤ 16*(m.U d:ℝ) := by
    have h : (e.2.1.1.1.natAbs:ℝ) ≤ 16*(m.U d:ℝ) := by exact_mod_cast g2.2.1.2
    rwa [hcast g2.1.1] at h
  have hu : (0:ℝ) < (e.1.1.1:ℝ) := hU.trans_le h1
  have hz : c.2 = extract e.1.1 (edgeComplement e.1.1) e.2.1.1 := (congrArg Prod.snd hcode).symm
  have heq : place e.1.1 (edgeComplement e.1.1) c.2 = e.2.1.1 := by
    rw [hz,place_extract (m.source_canonical hd he).1]
  have hp : ((e.1.1.1:ℝ)*(c.2.1:ℝ)+(edgeComplement e.1.1).1*(c.2.2:ℝ)) =
      (e.2.1.1.1:ℝ) := by exact_mod_cast congrArg Prod.fst heq
  have ht : (c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ) = (e.2.1.1.1:ℝ)/(e.1.1.1:ℝ) := by
    change (c.2.1:ℝ)+((edgeComplement e.1.1).1.natAbs:ℝ)/(e.1.1.1.natAbs:ℝ)*(c.2.2:ℝ) = _
    rw [hcast hs.1,hcast hs.2.1]
    apply (eq_div_iff hu.ne').2
    field_simp [hu.ne']
    linear_combination hp
  rw [ht,le_div_iff₀ hu,div_le_iff₀ hu]
  constructor <;> linarith

theorem bad_edge_fibre_wedge {d P : ℕ} (hd : 0 < d)
    (hUV : m.U d ≤ (m.N+1)/2) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good)
    {ι : Type*} (I : Finset ι) (lo hi : ι → ℝ)
    (hab : ∀ i ∈ I, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1)
    (hcov : ∀ e ∈ m.badEdgeFibre J d P good c, ∃ i ∈ I,
      angleOf (edgeRoot e) ∈ Set.Icc (lo i) (hi i)) :
    let S : ℝ := (∏ p ∈ edgeTags c.1, p : ℕ)
    ((m.badEdgeFibre J d P good c).card:ℝ)/((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      16*(16^2*(∑ i ∈ I, (hi i-lo i))/S +
        (I.card:ℝ)*(3*16/(m.U d:ℝ)+2*S/(m.U d:ℝ)^2)) := by
  let U := m.U d
  let V := (m.N+1)/2
  let F := m.badEdgeFibre J d P good c
  let Q := F.image edgeRoot
  let R (i : ι) := Q.filter fun q => angleOf q ∈ Set.Icc (lo i) (hi i)
  have hFne : F.Nonempty := by
    obtain ⟨e,he,hcode⟩ := mem_image.mp hc
    exact ⟨e, mem_filter.mpr ⟨he,hcode⟩⟩
  have hprime : ∀ p ∈ edgeTags c.1, p.Prime := by
    obtain ⟨e,he⟩ := hFne
    obtain ⟨he,hcode⟩ := mem_filter.mp he
    rw [← hcode]
    exact m.edgeTags_prime he
  have hQ : I.biUnion R = Q := by
    ext q
    rw [mem_biUnion]
    constructor
    · rintro ⟨i,_,h⟩
      exact (mem_filter.mp h).1
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨i,hi',hp⟩ := hcov _ he
      exact ⟨i,hi',mem_filter.mpr ⟨h,hp⟩⟩
  have hun (i) (_ : i ∈ I) (q) (hq : q ∈ R i) : q.IsUnit := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact m.edgeRoot_unit hd (mem_filter.mp he).1
  have hw : ∀ i ∈ I, ∀ q ∈ R i, U ≤ q.u ∧ q.u ≤ U+15*U ∧
      lo i ≤ angleOf q ∧ angleOf q ≤ hi i ∧ V ≤ q.v ∧ q.v ≤ V+V := by
    intro i _ q hq
    obtain ⟨hq',hl,hh⟩ := mem_filter.mp hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq'
    obtain ⟨_,⟨h1,h2⟩,h3,h4⟩ := m.root_range hd (mem_filter.mp he).1
    exact ⟨h1,by dsimp [U]; omega,hl,hh,h3,by dsimp [V]; omega⟩
  have htags : ∀ p ∈ edgeTags c.1, ∃ x y z w : ℤ, x*w-y*z=1 ∧
      ∀ i ∈ I, ∀ q ∈ R i, (p:ℤ) ∣ (q.u:ℤ)*x+(q.c:ℤ)*y := by
    intro p hp
    obtain ⟨x,y,z,w,hunit,hdiv⟩ := m.edge_labelled_line hd hp hFne
    refine ⟨x,y,z,w,hunit,?_⟩
    intro i _ q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact hdiv _ he
  have hf := card_labelled_real_wedges_normalized (X := 15*U) (Y := V) (edgeTags c.1)
    I lo hi R (m.hU hd) hUV 15 (by norm_num)
    (by simp [U]) (by dsimp [V]; linarith [Nat.cast_nonneg (α := ℝ) ((m.N+1)/2)])
    hprime hab hun hw htags
  rw [hQ,show Q.card = F.card from card_image_of_injOn (m.edgeRoot_inj hd)] at hf
  simp only [show (15:ℝ)+1=16 by norm_num] at hf
  exact hf


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ} (m : MarkBox K)

abbrev SourceList (K J : ℕ) := Fin K → Fin (J+1) → ℕ

def edgeTau (r : ℝ) (z : Point) : ℝ := (z.1:ℝ)+r*(z.2:ℝ)

def edgeCells (Q : ℕ) (cells : SourceList K J → Finset ℕ) (c : EdgeCode K J) :=
  (cells c.1.src).filter fun i : ℕ =>
    (1:ℝ)/32 ≤ edgeTau ((i:ℝ)/Q) c.2 ∧ edgeTau ((i:ℝ)/Q) c.2 ≤ 17

theorem edgeCode_height {d P : ℕ} {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    |(c.2.2:ℝ)| ≤ (m.H d:ℝ) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  have h := (m.fullStep (m.mem_badEdges.mp he).2.2.2).1
  exact h

theorem edgeCover_grid {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hQH : 32*m.H d ≤ Q) {good : PhysicalState K J → Prop}
    (cells : SourceList K J → Finset ℕ)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    ∀ e ∈ m.badEdgeFibre J d P good c, ∃ i ∈ edgeCells Q cells c,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) := by
  intro e he
  obtain ⟨he',hcode⟩ := mem_filter.mp he
  obtain ⟨i,hi,hangle⟩ := hcover e he'
  have hi' : i ∈ cells c.1.src := by rw [← hcode,code_src]; exact hi
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQH' : 32*(m.H d:ℝ) ≤ Q := by exact_mod_cast hQH
  have hdiff : |(i:ℝ)/Q-angleOf (edgeRoot e)| ≤ 1/(Q:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hangle.1),neg_sub]
    have hh := hangle.2
    change angleOf (edgeRoot e) ≤ ((i:ℝ)+1)/(Q:ℝ) at hh
    rw [add_div] at hh
    linarith
  have ht : |edgeTau ((i:ℝ)/Q) c.2 - edgeTau (angleOf (edgeRoot e)) c.2| ≤ (1:ℝ)/32 := by
    unfold edgeTau
    rw [show ((c.2.1:ℝ)+(i:ℝ)/Q*(c.2.2:ℝ)) -
        ((c.2.1:ℝ)+angleOf (edgeRoot e)*(c.2.2:ℝ)) =
        ((i:ℝ)/Q-angleOf (edgeRoot e))*(c.2.2:ℝ) by ring, abs_mul]
    refine (mul_le_mul hdiff (m.edgeCode_height hc) (abs_nonneg _) (by positivity)).trans ?_
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).2
    rw [one_div_mul_eq_div,mul_comm _ (32:ℝ), ← mul_div_assoc,div_le_iff₀ hQ0,one_mul]
    exact hQH'
  have hτ := m.edge_tau_range hd he
  change (1:ℝ)/16 ≤ edgeTau (angleOf (edgeRoot e)) c.2 ∧
    edgeTau (angleOf (edgeRoot e)) c.2 ≤ 16 at hτ
  exact ⟨i,mem_filter.mpr ⟨hi',by constructor <;> linarith
    [(abs_le.mp ht).1,(abs_le.mp ht).2,hτ.1,hτ.2]⟩,hangle⟩

theorem edge_grid_wedge {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (hcells : ∀ l, cells l ⊆ range Q)
    (hcover : ∀ e ∈ m.badEdges J d P good, ∃ i ∈ cells e.1.2,
      angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q))
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    let S : ℝ := (∏ p ∈ edgeTags c.1, p : ℕ)
    ((m.badEdgeFibre J d P good c).card:ℝ)/((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      16*(16^2*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)/S +
        ((edgeCells Q cells c).card:ℝ)*(3*16/(m.U d:ℝ)+2*S/(m.U d:ℝ)^2)) := by
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  let I := edgeCells Q cells c
  let lo (i:ℕ) : ℝ := (i:ℝ)/Q
  let hi (i:ℕ) : ℝ := ((i:ℝ)+1)/Q
  have hab (i : ℕ) (hi' : i ∈ I) : 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1 := by
    have h : i < Q := mem_range.mp (hcells c.1.src (mem_filter.mp hi').1)
    unfold lo hi
    refine ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hQ0.le,?_⟩
    apply (div_le_iff₀ hQ0).2
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt h
  have hw := m.bad_edge_fibre_wedge hd hUV hc I lo hi hab
    (m.edgeCover_grid hd hQ hQH cells hcover hc)
  have he : (∑ i ∈ I, (hi i-lo i)) = (I.card:ℝ)/Q := by
    have hh (i:ℕ) : hi i-lo i = (1:ℝ)/Q := by unfold hi lo; ring
    simp_rw [hh,sum_const,nsmul_eq_mul]
    ring
  dsimp only at hw ⊢
  rw [he] at hw
  convert hw using 1 <;> ring

def edgeCodesAt (S : Finset (EdgeCode K J)) (op : SlotOp (Fin K) J ℕ) := S.filter fun c => c.1 = op



theorem edge_grid_column_card {d P Q : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (op : SlotOp (Fin K) J ℕ) (i : ℕ) :
    ((edgeCodesAt (m.badEdgeCodes J d P good) op).filter
      (fun c => i ∈ edgeCells Q cells c)).card ≤ 18 := by
  let S := (edgeCodesAt (m.badEdgeCodes J d P good) op).filter
    (fun c => i ∈ edgeCells Q cells c)
  let δ : ℤ := (op.srcProd:ℤ)-(op.dstProd:ℤ)
  let q : ℝ := (i:ℝ)/Q
  let a : ℤ := ⌈(1:ℝ)/32-q*(δ:ℝ)⌉
  have hdata (c : EdgeCode K J) (hc : c ∈ S) :
      c.1 = op ∧ c.2.2 = δ ∧ (1:ℝ)/32 ≤ (c.2.1:ℝ)+q*(δ:ℝ) ∧
        (c.2.1:ℝ)+q*(δ:ℝ) ≤ 17 := by
    obtain ⟨hc,hi⟩ := mem_filter.mp hc
    obtain ⟨hc,hop⟩ := mem_filter.mp hc
    have hτ := (mem_filter.mp hi).2
    obtain ⟨e,he,hcode⟩ := mem_image.mp hc
    have hδ : c.2.2 = δ := by
      rw [← hcode] at hop ⊢
      rw [m.code_second_coord hd he, hop]
    change (1:ℝ)/32 ≤ (c.2.1:ℝ)+q*(c.2.2:ℝ) ∧
      (c.2.1:ℝ)+q*(c.2.2:ℝ) ≤ 17 at hτ
    rw [hδ] at hτ
    exact ⟨hop,hδ,hτ⟩
  have hm : Set.MapsTo (fun c : EdgeCode K J => c.2.1) ↑S ↑(Icc a (a+17)) := by
    intro c hc
    obtain ⟨_,_,hl,hh⟩ := hdata c hc
    have ha : ((1:ℝ)/32-q*(δ:ℝ)) ≤ (a:ℝ) := Int.le_ceil _
    apply mem_Icc.mpr
    refine ⟨Int.ceil_le.mpr (by linarith),?_⟩
    have hh' : (c.2.1:ℝ) ≤ (a:ℝ)+17 := by linarith
    exact_mod_cast hh'
  have hinj : Set.InjOn (fun c : EdgeCode K J => c.2.1) ↑S := by
    intro c hc c' hc' h
    obtain ⟨h1,h2,_,_⟩ := hdata c hc
    obtain ⟨h1',h2',_,_⟩ := hdata c' hc'
    exact Prod.ext (h1.trans h1'.symm) (Prod.ext h (h2.trans h2'.symm))
  change S.card ≤ 18
  exact (card_le_card_of_injOn _ hm hinj).trans (by rw [Int.card_Icc]; omega)

theorem edge_grid_sum_cards {d P Q : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop} (cells : SourceList K J → Finset ℕ)
    (op : SlotOp (Fin K) J ℕ) :
    (∑ c ∈ edgeCodesAt (m.badEdgeCodes J d P good) op, (edgeCells Q cells c).card) ≤
      18*(cells op.src).card := by
  let T := edgeCodesAt (m.badEdgeCodes J d P good) op
  have he (c : EdgeCode K J) (hc : c ∈ T) :
      (edgeCells Q cells c).card =
        ∑ i ∈ cells op.src, if i ∈ edgeCells Q cells c then 1 else 0 := by
    have h : edgeCells Q cells c ⊆ cells op.src := by
      have hop : c.1 = op := (mem_filter.mp hc).2
      rw [edgeCells,hop]
      exact filter_subset _ _
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    simp
  change (∑ c ∈ T, _) ≤ _
  conv_lhs => apply sum_congr rfl he
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ cells op.src, (18:ℕ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      simpa using m.edge_grid_column_card hd (P:=P) (good:=good) cells op i
    _ = _ := by simp [nsmul_eq_mul, mul_comm]



end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ} (m : MarkBox K)

def edgeRawMass (J : ℕ) (V : Fin K → ℝ) : ℝ :=
  |statePrefactor V J| * |slotPrefactor V (1:ℝ) J|

def edgeTagProd (op : SlotOp (Fin K) J ℕ) : ℕ := ∏ p ∈ edgeTags op, p

theorem edgeTagProd_pos {d P : ℕ} {good : PhysicalState K J → Prop} {c : EdgeCode K J}
    (hc : c ∈ m.badEdgeCodes J d P good) : 0 < edgeTagProd c.1 := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  exact Finset.prod_pos (fun p hp => (m.edgeTags_prime he p hp).pos)

theorem edge_ratio_le_one {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (hd : 0 < d) (he : e ∈ m.badEdges J d P good) :
    |(d:ℝ)/((edgeCode e).1.sharedProd:ℝ)| ≤ 1 := by
  obtain ⟨_,h⟩ := PhysicalWalk.mem_admissibleChoices.mp (m.mem_badEdges.mp he).2.2.2
  have hD : d ≤ (edgeCode e).1.sharedProd := h.2.2.2.2.1.1
  have hD0 : (0:ℝ) < (edgeCode e).1.sharedProd := by exact_mod_cast hd.trans_le hD
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hD0]
  exact (div_le_one hD0).2 (by exact_mod_cast hD)

theorem edge_norm_le {d P : ℕ} {good : PhysicalState K J → Prop} {e : Directed K J}
    (hd : 0 < d) (he : e ∈ m.badEdges J d P good)
    (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) {A : ℝ} (hA0 : 0 ≤ A)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A) :
    ‖PhysicalWalk.edgeValue V d t ξ e.1 e.2.1 e.2.2‖ ≤ |slotPrefactor V (1:ℝ) J| *A^2 := by
  let op := (edgeCode e).1
  obtain ⟨_,h⟩ := PhysicalWalk.mem_admissibleChoices.mp (m.mem_badEdges.mp he).2.2.2
  have hnew : op.newProd ∈ m.A := h.2.2.2.1
  have hold : op.oldProd ∈ m.A := h.2.2.1
  change ‖op.edgeWeight (PhysicalPath.realPoint e.1.1) (PhysicalPath.realPoint e.2.1.1) t
    (fun a => ((slotPrefactor V (d/a) J : ℝ):ℂ)) ξ (phaseExp (2*Real.pi))‖ ≤ _
  unfold SlotOp.edgeWeight
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,phaseExp,
    Complex.norm_exp_ofReal_mul_I,mul_one]
  have hpref (u : ℝ) : slotPrefactor V u J = slotPrefactor V (1:ℝ) J*u := by
    unfold slotPrefactor
    rw [mul_one]
  rw [hpref,abs_mul]
  calc
    _ = |slotPrefactor V (1:ℝ) J| *
        (|(d:ℝ)/(op.sharedProd:ℝ)| * (‖ξ op.newProd‖ * ‖ξ op.oldProd‖)) := by ring
    _ ≤ |slotPrefactor V (1:ℝ) J| * ((1:ℝ)*(A*A)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul (m.edge_ratio_le_one hd he)
        (mul_le_mul (hξ _ hnew) (hξ _ hold) (norm_nonneg _) hA0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring




theorem badSourceMass_le_edge_counts {d P : ℕ} (hd : 0 < d)
    {good : PhysicalState K J → Prop}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.onStates J d a b u‖ ≤ F) :
    m.badSourceMass J d P V t a b ξ good ≤
      (F^2*A^2*edgeRawMass J V) *
        (∑ c ∈ m.badEdgeCodes J d P good, ((m.badEdgeFibre J d P good c).card:ℝ)) := by
  let S := m.badEdges J d P good
  let w (e : Directed K J) :=
    |statePrefactor V J| *‖m.onStates J d a b e.1‖*‖m.onStates J d a b e.2.1‖*
      ‖PhysicalWalk.edgeValue V d t ξ e.1 e.2.1 e.2.2‖
  have hs : m.badSourceMass J d P V t a b ξ good = ∑ e ∈ S, w e := by
    unfold badSourceMass S badEdges w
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


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section

variable {K J : ℕ} (m : MarkBox K)

def edgeSourceTags (op : SlotOp (Fin K) J ℕ) : Finset ℕ :=
  ((univ : Finset (Fin K × Fin (J+1))).image fun p => op.src p.1 p.2)

def edgeNewTags (op : SlotOp (Fin K) J ℕ) : Finset ℕ := (univ : Finset (Fin K)).image op.new

theorem edgeTags_split (op : SlotOp (Fin K) J ℕ) :
    edgeTags op = edgeSourceTags op ∪ edgeNewTags op := by
  ext p
  simp only [edgeTags, edgeSourceTags, edgeNewTags, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (h|⟨⟨i,j⟩,rfl⟩)
    · exact Or.inl h
    · rw [op.dst_eq_update]
      by_cases hh : j = op.pick i
      · subst j
        exact Or.inr ⟨i,by simp⟩
      · exact Or.inl ⟨⟨i,j⟩,by simp [Function.update_of_ne hh]⟩
  · rintro (h|⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i,op.pick i⟩,by simp [SlotOp.dst]⟩

theorem edgeTagProd_eq_mul (hdis : m.disjoint) {op : SlotOp (Fin K) J ℕ}
    (hv : op.Valid m.bands) : edgeTagProd op = op.srcProd*op.newProd := by
  have h := (op.valid_iff_src m.bands).mp hv
  have hsrc (i j) : op.src i j ∈ m.s i := (h i).2.1 j
  have hnew (i) : op.new i ∈ m.s i := (h i).2.2.1
  have hsd : Disjoint (edgeSourceTags op) (edgeNewTags op) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,he⟩ := mem_image.mp hy
    have hik := hdis i k _ (hsrc i j) (he ▸ hnew k)
    subst k
    exact (h i).2.2.2 ⟨j,he.symm⟩
  unfold edgeTagProd
  rw [edgeTags_split,prod_union hsd]
  have hf : (∏ p ∈ edgeSourceTags op, p) = op.srcProd := by
    unfold edgeSourceTags SlotOp.srcProd
    rw [prod_image]
    · rw [← univ_product_univ,prod_product]
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
      dsimp only at he
      have hik := hdis i k _ (hsrc i j) (he ▸ hsrc k l)
      subst k
      exact Prod.ext rfl ((h i).1 he)
  have hg : (∏ p ∈ edgeNewTags op, p) = op.newProd := by
    unfold edgeNewTags SlotOp.newProd
    rw [prod_image]
    exact fun i _ j _ he => hdis i j _ (hnew i) (he ▸ hnew j)
  rw [hf,hg]



theorem raw_div_tags {op : SlotOp (Fin K) J ℕ} (hdis : m.disjoint) (hv : op.Valid m.bands)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i) :
    edgeRawMass J V / (edgeTagProd op:ℝ) =
      (((J+1:ℕ):ℝ)^K)⁻¹ * (statePrefactor V J / (padD op.src:ℝ)) *
        ∏ i, (V i)⁻¹/(op.new i:ℝ) := by
  have hstate := weight_nonneg J hV
  have hslot : 0 ≤ slotPrefactor V (1:ℝ) J := by
    unfold slotPrefactor
    have h : 0 ≤ ∏ i, (V i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hV i)
    positivity
  unfold edgeRawMass
  rw [abs_of_nonneg hstate,abs_of_nonneg hslot,m.edgeTagProd_eq_mul hdis hv,
    Nat.cast_mul,prod_div_distrib]
  unfold slotPrefactor SlotOp.newProd SlotOp.srcProd padD
  simp only [Fintype.card_fin, mul_one,Nat.cast_prod]
  ring

theorem normalized_ops_mass (S : Finset (SlotOp (Fin K) J ℕ))
    (hdis : m.disjoint) (hv : ∀ op ∈ S, op.Valid m.bands)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1) :
    (∑ op ∈ S, edgeRawMass J V/(edgeTagProd op:ℝ)) ≤ 1 := by
  let Pk := (univ : Finset (Fin K → Fin (J+1)))
  let Src := allPads m.s (J+1)
  let New := Fintype.piFinset m.s
  let X := Pk ×ˢ (Src ×ˢ New)
  let g : (Fin K → Fin (J+1)) × (Fin K → Fin (J+1) → ℕ) × (Fin K → ℕ) → ℝ :=
    fun t => (((J+1:ℕ):ℝ)^K)⁻¹ * (statePrefactor V J / (padD t.2.1:ℝ)) *
      ∏ i, (V i)⁻¹/(t.2.2 i:ℝ)
  let e := SlotOp.srcEquiv (ι := Fin K) (α := ℕ) (J := J)
  have hg : ∀ t, 0 ≤ g t := by
    intro t
    have hstate := weight_nonneg J hV
    have h : 0 ≤ ∏ i, (V i)⁻¹/(t.2.2 i:ℝ) :=
      prod_nonneg fun i _ => div_nonneg (inv_nonneg.mpr (hV i)) (Nat.cast_nonneg _)
    unfold g
    positivity
  have hh : S.image e ⊆ X := by
    intro t ht
    obtain ⟨op,hop,rfl⟩ := mem_image.mp ht
    have h := (op.valid_iff_src m.bands).mp (hv op hop)
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨?_,?_⟩⟩
    · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (h i).2.1
    · exact Fintype.mem_piFinset.mpr fun i => (h i).2.2.1
  calc
    _ = ∑ op ∈ S, g (e op) := sum_congr rfl fun op hop => m.raw_div_tags hdis (hv op hop) V hV
    _ = ∑ t ∈ S.image e, g t := (sum_image e.injective.injOn).symm
    _ ≤ ∑ t ∈ X, g t := sum_le_sum_of_subset_of_nonneg hh fun t _ _ => hg t
    _ ≤ 1 := by
      have hnew : (∑ p ∈ New, ∏ i, (V i)⁻¹/(p i:ℝ)) = 1 := by
        unfold New
        rw [← prod_univ_sum (κ := fun _ : Fin K => ℕ) m.s (fun i p => (V i)⁻¹/(p:ℝ))]
        exact prod_eq_one fun i _ => hn i
      have hcard : (Pk.card:ℝ) = ((J+1:ℕ):ℝ)^K := by
        simp [Pk]
      have hcoef : ((J+1:ℕ):ℝ)^K ≠ 0 := by positivity
      unfold X
      rw [sum_product]
      simp only [sum_product,g, ← mul_sum, hnew, mul_one]
      rw [sum_const,nsmul_eq_mul,hcard]
      rw [← mul_assoc,inv_mul_cancel₀ hcoef,one_mul]
      exact m.listSum_le J V hV hn


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)



theorem normalized_edge_grid_mass {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    {good : PhysicalState K J → Prop} (hdis : m.disjoint)
    (cells : SourceList K J → Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ l, ((cells l).card:ℝ)/(Q:ℝ) ≤ ε)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1) :
    (∑ c ∈ m.badEdgeCodes J d P good,
      (edgeRawMass J V/(edgeTagProd c.1:ℝ))*((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) ≤ 18*ε := by
  let S := m.badEdgeCodes J d P good
  let T := S.image Prod.fst
  let f (op : SlotOp (Fin K) J ℕ) := edgeRawMass J V/(edgeTagProd op:ℝ)
  let W (c : EdgeCode K J) := ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)
  have hf (op) : 0 ≤ f op := by unfold f edgeRawMass; positivity
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hg (c : EdgeCode K J) (hc : c ∈ S) : c.1 ∈ T := mem_image.mpr ⟨c,hc,rfl⟩
  have hv (op : SlotOp (Fin K) J ℕ) (ho : op ∈ T) : op.Valid m.bands := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ho
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact m.edgeValid he
  have hterm (op : SlotOp (Fin K) J ℕ) :
      (∑ c ∈ edgeCodesAt S op, f c.1 * W c) ≤ (18*ε)*f op := by
    have he : (∑ c ∈ edgeCodesAt S op, f c.1 * W c) =
        f op * (∑ c ∈ edgeCodesAt S op, W c) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c hc
      rw [(mem_filter.mp hc).2]
    rw [he,mul_comm (18*ε)]
    apply mul_le_mul_of_nonneg_left _ (hf op)
    unfold W
    rw [← sum_div]
    have h := m.edge_grid_sum_cards hd (P:=P) (good:=good) (Q:=Q) cells op
    have h' : (∑ c ∈ edgeCodesAt S op, ((edgeCells Q cells c).card:ℝ)) ≤
        18*((cells op.src).card:ℝ) := by exact_mod_cast h
    exact (div_le_div_of_nonneg_right h' hQ0.le).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hsmall _) (by norm_num))
  have he : (∑ c ∈ S, f c.1 * ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) =
      ∑ c ∈ S, f c.1 * W c := by
    exact sum_congr rfl fun c _ => (mul_div_assoc _ _ _)
  change (∑ c ∈ S, f c.1 * ((edgeCells Q cells c).card:ℝ)/(Q:ℝ)) ≤ _
  rw [he,← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (fun op _ => hterm op)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (m.normalized_ops_mass T hdis hv V hV hn) (by positivity)).trans_eq
    (mul_one _)

def badEdgeGridError (J : ℕ) (V : Fin K → ℝ) (C Q U S : ℕ) : ℝ :=
  edgeRawMass J V * (C:ℝ) * (Q:ℝ) * (48/(U:ℝ)+2*(S:ℝ)/(U:ℝ)^2)




theorem fullPair_trimmed_grid_budget {d P Q Smax : ℕ} (hd : 0 < d) (hQ : 0 < Q)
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
    (hF : ∀ u ∈ m.complete J d, ‖m.onStates J d a b u‖ ≤ F) :
    ‖m.fullPair J d P V t a b ξ (m.complete J d) -
      m.fullPair J d P V t a b ξ (m.trimmed J d good)‖ ≤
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
  refine (m.fullPair_trimmed_le_badSourceMass hP V t a b ξ good).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (m.badSourceMass_le_edge_counts hd V t a b ξ hA0 hF0 hξ hF) (by norm_num)).trans ?_
  have h := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 2*F^2*A^2 by positivity)
  convert h using 1 <;> dsimp [W,U,C,r] <;> ring


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

theorem edgeTagProd_le_pow {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {good : PhysicalState K J → Prop} (hdis : m.disjoint)
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    edgeTagProd c.1 ≤ (P+1)^(K*(J+2)) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  let op := (edgeCode e).1
  have hv := m.edgeValid he
  have h := (op.valid_iff_src m.bands).mp hv
  change edgeTagProd op ≤ _
  rw [m.edgeTagProd_eq_mul hdis hv]
  have hp (i : Fin K) (j : Fin (J+1)) : op.src i j ≤ P+1 := (hP i _ ((h i).2.1 j)).trans (Nat.le_succ P)
  have hn (i : Fin K) : op.new i ≤ P+1 := (hP i _ ((h i).2.2.1)).trans (Nat.le_succ P)
  have h1 : op.srcProd ≤ (P+1)^(K*(J+1)) := by
    unfold SlotOp.srcProd
    calc
      _ ≤ ∏ _i : Fin K, ∏ _j : Fin (J+1), (P+1) :=
        prod_le_prod (fun i _ => prod_le_prod (fun j _ => hp i j))
      _ = _ := by
        simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]
        rw [mul_comm (J+1) K]
  have h2 : op.newProd ≤ (P+1)^K := by
    unfold SlotOp.newProd
    calc
      _ ≤ ∏ _i : Fin K, (P+1) := prod_le_prod (fun i _ => hn i)
      _ = _ := by simp
  exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add]; congr 1)

theorem edgeCode_first_bound {d P : ℕ} (hd : 0 < d) {good : PhysicalState K J → Prop}
    {c : EdgeCode K J} (hc : c ∈ m.badEdgeCodes J d P good) :
    |c.2.1| ≤ (m.H d:ℤ)+16 := by
  obtain ⟨e,he,hcode⟩ := mem_image.mp hc
  have hf : e ∈ m.badEdgeFibre J d P good c := mem_filter.mpr ⟨he,hcode⟩
  have hτ := m.edge_tau_range hd hf
  have ha : 0 ≤ angleOf (edgeRoot e) ∧ angleOf (edgeRoot e) ≤ 1 := m.first_fraction_bounds hd he
  have hH := m.edgeCode_height hc
  have hm :
      |angleOf (edgeRoot e)*(c.2.2:ℝ)| ≤ (m.H d:ℝ) := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_mul ha.2 hH (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
  have hreal : |(c.2.1:ℝ)| ≤ (m.H d:ℝ)+16 := by
    rw [abs_le]
    constructor <;> linarith only [hτ.1,hτ.2,(abs_le.mp hm).1,(abs_le.mp hm).2]
  rw [← Int.cast_abs] at hreal
  exact_mod_cast hreal

theorem edgeCode_count_cap {d P : ℕ} (hd : 0 < d) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {good : PhysicalState K J → Prop} :
    (m.badEdgeCodes J d P good).card ≤
      (J+1)^K * (P+1)^(K*(J+2)) * (2*m.H d+33) := by
  let S := m.badEdgeCodes J d P good
  let s (_ : Fin K) := range (P+1)
  let L := Icc (-(m.H d:ℤ)-16) ((m.H d:ℤ)+16)
  let T := (univ : Finset (Fin K → Fin (J+1))) ×ˢ
    (allPads s (J+1) ×ˢ (Fintype.piFinset s ×ˢ L))
  let f (c : EdgeCode K J) :=
    (c.1.pick,c.1.src,c.1.new,c.2.1)
  have hdata (c : EdgeCode K J) (hc : c ∈ S) :
      (∀ i j, c.1.src i j ≤ P) ∧ (∀ i, c.1.new i ≤ P) ∧
        c.2.2 = (c.1.srcProd:ℤ)-(c.1.dstProd:ℤ) := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    have h := ((edgeCode e).1.valid_iff_src m.bands).mp (m.edgeValid he)
    exact ⟨fun i j => hP i _ ((h i).2.1 j), fun i => hP i _ ((h i).2.2.1),
      m.code_second_coord hd he⟩
  have hm : Set.MapsTo f ↑S ↑T := by
    intro c hc
    obtain ⟨hs,hn,_⟩ := hdata c hc
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩⟩
    · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr
        (fun j => mem_range.mpr (Nat.lt_succ_of_le (hs i j))))
    · exact Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (Nat.lt_succ_of_le (hn i)))
    · have hp := abs_le.mp (m.edgeCode_first_bound hd hc)
      exact mem_Icc.mpr ⟨by linarith [hp.1],hp.2⟩
  have hi : Set.InjOn f ↑S := by
    intro c hc e he hf
    obtain ⟨_,_,hc2⟩ := hdata c hc
    obtain ⟨_,_,he2⟩ := hdata e he
    have h1 : SlotOp.srcEquiv c.1 = SlotOp.srcEquiv e.1 := by
      change (c.1.pick,c.1.src,c.1.new) = (e.1.pick,e.1.src,e.1.new)
      exact congrArg (fun t => (t.1,t.2.1,t.2.2.1)) hf
    have hop := SlotOp.srcEquiv.injective h1
    exact Prod.ext hop (Prod.ext (congrArg (fun t => t.2.2.2) hf) (by rw [hc2,he2,hop]))
  have hL : L.card = 2*m.H d+33 := by
    unfold L
    rw [Int.card_Icc]
    omega
  have hT : T.card = (J+1)^K*(P+1)^(K*(J+2))*(2*m.H d+33) := by
    unfold T
    simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,hL]
    unfold allPads s
    simp only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
    rw [← pow_mul]
    have hx : (J+1)*K+K = K*(J+2) := by ring
    have he : (P+1)^((J+1)*K)*(P+1)^K = (P+1)^(K*(J+2)) := by rw [← pow_add,hx]
    rw [← mul_assoc ((P+1)^((J+1)*K)),he]
    ring
  exact (card_le_card_of_injOn f hm hi).trans_eq hT


end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K}

def gridCell (Q i : ℕ) := Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q)

def collides (Q i M : ℕ) (δ : ℝ) : Prop :=
  ∃ ρ ∈ gridCell Q i, ∃ k : ℤ, |(M:ℝ)*ρ-k| < δ

theorem nat_spread (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ)-j ≤ t) : (S.card:ℝ) ≤ t+1 := by
  by_cases hs : S.Nonempty
  · let x := S.min' hs
    let y := S.max' hs
    have hx : x ∈ S := S.min'_mem hs
    have hy : y ∈ S := S.max'_mem hs
    have hsub : S ⊆ Icc x y := fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi,S.le_max' _ hi⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hh : S.card + x ≤ y+1 := by have h : x ≤ y := S.min'_le _ hy; omega
    have he : (S.card:ℝ)+x ≤ (y:ℝ)+1 := by exact_mod_cast hh
    linarith [hw y hy x hx]
  · simp [not_nonempty_iff_eq_empty.mp hs]; linarith

theorem count_union {α β : Type*} (S : Finset α) (T : Finset β) (D : β → Finset α)
    (hcov : ∀ i ∈ S, ∃ t ∈ T, i ∈ D t)
    {B : ℝ} (hb : ∀ t ∈ T, ((D t).card:ℝ) ≤ B) : (S.card:ℝ) ≤ T.card * B := by
  have hs : S ⊆ T.biUnion D := fun i hi => mem_biUnion.mpr (hcov i hi)
  have hh := (card_le_card hs).trans card_biUnion_le
  have he : (S.card:ℝ) ≤ ∑ t ∈ T, ((D t).card:ℝ) := by exact_mod_cast hh
  exact he.trans ((sum_le_sum hb).trans (by rw [sum_const,nsmul_eq_mul]))

set_option maxHeartbeats 750000 in
theorem collision_count {M : ℕ} {δ : ℝ} (hM : 0 < M) (hq : 0 < Q)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hm : (M:ℝ) ≤ δ*Q) :
    (((range Q).filter (fun i => collides Q i M δ)).card:ℝ) ≤ 10*δ*Q := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  let D := fun k : ℕ => (range Q).filter fun i : ℕ => |(M:ℝ)*i-(k:ℝ)*Q| ≤ 2*δ*Q
  have hcov : ∀ i ∈ (range Q).filter (fun i => collides Q i M δ), ∃ k ∈ range (M+1), i ∈ D k := by
    intro i hi
    obtain ⟨hi,ρ,⟨hl,hu⟩,k,hk⟩ := mem_filter.mp hi
    have hii : (i:ℝ)+1 ≤ Q := by exact_mod_cast mem_range.mp hi
    have h0 : 0 ≤ ρ := le_trans (by positivity) hl
    have h1 : ρ ≤ 1 := hu.trans ((div_le_one hq').mpr hii)
    have hpos := mul_nonneg hM'.le h0
    have hle := mul_le_of_le_one_right hM'.le h1
    obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hk
    have ha : -1 < k := by exact_mod_cast (show (-1:ℝ) < k from by linarith)
    have hb : k < (M:ℤ)+1 := by exact_mod_cast (show (k:ℝ) < M+1 from by linarith)
    refine ⟨k.toNat,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,?_⟩⟩
    have he : (k.toNat:ℝ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    rw [he,abs_le]
    have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq').mp hl) hM'.le
    have h₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hq').mp hu) hM'.le
    have h₄ := mul_lt_mul_of_pos_right hk₁ hq'
    have h₅ := mul_lt_mul_of_pos_right hk₂ hq'
    constructor <;> linarith
  have hbound : ∀ k ∈ range (M+1), ((D k).card:ℝ) ≤ 4*δ*Q/M+1 := by
    intro k _
    apply nat_spread _ (by positivity)
    intro i hi j hj
    rw [le_div_iff₀ hM']
    linarith [(abs_le.mp (mem_filter.mp hi).2).2,(abs_le.mp (mem_filter.mp hj).2).1]
  apply (count_union _ _ D hcov hbound).trans
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  calc
    _ ≤ 2*(M:ℝ)*(4*δ*Q/M+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8*δ*Q+2*M := by field_simp; ring
    _ ≤ _ := by linarith

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}

def clash (Q i : ℕ) (A : Finset ℕ) (T : ℕ) (δ : ℝ) :=
  ∃ ρ ∈ gridCell Q i, ¬ spaced A T ρ δ

theorem clash_count {A : Finset ℕ} {T : ℕ} {δ : ℝ} (hT : 0 < T) (hq : 0 < Q)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) (hm : ∀ a ∈ A, (a:ℝ)*T ≤ δ*Q) :
    (((range Q).filter (fun i => clash Q i A T δ)).card:ℝ) ≤ (A.card:ℝ)^2*(10*δ*Q) := by
  let R := (A ×ˢ A).filter fun p => p.2 < p.1
  let D := fun p : ℕ × ℕ => (range Q).filter fun i => collides Q i ((p.1-p.2)*T) δ
  have hcov : ∀ i ∈ (range Q).filter (fun i => clash Q i A T δ), ∃ p ∈ R, i ∈ D p := by
    intro i hi
    obtain ⟨hi,ρ,hρ,he⟩ := mem_filter.mp hi
    unfold spaced at he
    push Not at he
    obtain ⟨a,ha,b,hb,hne,k,hk⟩ := he
    rcases lt_or_gt_of_ne hne with hab | hab
    · refine ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hab⟩,
        mem_filter.mpr ⟨hi,ρ,hρ,-k,?_⟩⟩
      simp only [Nat.cast_mul,Nat.cast_sub hab.le,Int.cast_neg]
      rw [← abs_neg]
      convert hk using 2
      ring
    · refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,
        mem_filter.mpr ⟨hi,ρ,hρ,k,?_⟩⟩
      simp only [Nat.cast_mul,Nat.cast_sub hab.le]
      convert hk using 2
      ring
  have hb (p) (hp : p ∈ R) : ((D p).card:ℝ) ≤ 10*δ*Q := by
    obtain ⟨hh,hu⟩ := mem_filter.mp hp
    apply collision_count (Nat.mul_pos (Nat.sub_pos_of_lt hu) hT) hq hd hd'
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
      (Nat.cast_nonneg T)).trans (hm _ (mem_product.mp hh).1)
  apply (count_union _ _ D hcov hb).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : R.card ≤ A.card*A.card := by simpa using card_le_card (filter_subset (fun p : ℕ × ℕ => p.2 < p.1) (A ×ˢ A))
  rw [sq]
  exact_mod_cast hh

theorem Law.arr_total (hl : Law m μ V) (I : Finset (Fin K)) :
    ∑ t ∈ m.arrSpace I, arrW μ t = 1 := by
  unfold arrSpace arrW
  rw [← prod_univ_sum (κ := fun _ : ↥I => ℕ) (fun i => m.s i.val) (fun i p => μ i.val p)]
  exact prod_eq_one fun i _ => hl.prob i.val

def badCells (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (L : Fin K → Fin (J+1) → ℕ)
    (I : Finset (Fin K)) (Z Q : ℕ) (δ ε : ℝ) :=
  (range Q).filter fun i => ∃ ρ ∈ gridCell Q i, ε < m.badMass μ L I Z ρ δ

theorem Law.badCells_le (hl : Law m μ V) (L : Fin K → Fin (J+1) → ℕ)
    (I : Finset (Fin K)) (Z : ℕ) {δ ε : ℝ} (hq : 0 < Q) (hd : 0 < δ)
    (hd' : δ ≤ 1/4) (he : 0 < ε)
    (hm : ∀ a ∈ keySet L Z, ∀ t ∈ m.arrSpace Iᶜ, (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ δ*Q) :
    ((m.badCells μ L I Z Q δ ε).card:ℝ) ≤
      (↑((J+1)^K*Z:ℕ):ℝ)^2 * (10*δ*Q) / ε := by
  let S := m.badCells μ L I Z Q δ ε
  let A := keySet L Z
  let U := m.arrSpace Iᶜ
  let D := fun t : ↥(Iᶜ) → ℕ => (range Q).filter fun i => clash Q i A (∏ k, t k) δ
  have hb (t) (ht : t ∈ U) : ((D t).card:ℝ) ≤ (↑((J+1)^K*Z:ℕ):ℝ)^2 * (10*δ*Q) := by
    have hpos : 0 < ∏ k, t k := prod_pos fun k _ =>
      (m.hp _ _ (Fintype.mem_piFinset.mp ht k)).pos
    apply (clash_count (A := A) hpos hq hd hd' (fun a ha => hm a ha t ht)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (keySet_card L Z)) _) (by positivity)
  rw [le_div_iff₀ he]
  calc
    _ = ∑ _i ∈ S, ε := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ t ∈ U, if i ∈ D t then arrW μ t else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,ρ,hρ,hb'⟩ := mem_filter.mp hi
      apply hb'.le.trans
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ht',hh⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨ht',mem_filter.mpr ⟨hi,ρ,hρ,hh⟩⟩
      · exact fun t _ _ => hl.arr_nn _
    _ ≤ ∑ t ∈ U, ((↑((J+1)^K*Z:ℕ):ℝ)^2 * (10*δ*Q))*arrW μ t := by
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hl.arr_nn _)
      exact (Nat.cast_le.mpr (card_le_card (show S.filter (fun i => i ∈ D t) ⊆ D t from
        fun i hi => (mem_filter.mp hi).2))).trans (hb t ht)
    _ = _ := by rw [← mul_sum,hl.arr_total,mul_one]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J Q : ℕ} {m : MarkBox K}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ} {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}

def badPart (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (Q : ℕ) (I : Finset (Fin K)) : Finset ℕ :=
  if hi : I.Nonempty then
    m.badCells μ L I (Z (I.max' hi)) Q (Δ (I.max' hi)) (ε (I.max' hi))
  else ∅

def badGrid (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (Q : ℕ) :=
  univ.biUnion (m.badPart μ Z Δ ε L Q)

theorem badGrid_subset (m : MarkBox K) (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (L : Fin K → Fin (J+1) → ℕ) (Q : ℕ) :
    m.badGrid μ Z Δ ε L Q ⊆ range Q := by
  intro i hi
  obtain ⟨I,_,hh⟩ := mem_biUnion.mp hi
  unfold badPart at hh
  split at hh
  · exact (mem_filter.mp hh).1
  · simp at hh

theorem Law.badGrid_card (hl : Law m μ V) (L : Fin K → Fin (J+1) → ℕ)
    (hq : 0 < Q) (hd : ∀ i, 0 < Δ i) (hd' : ∀ i, Δ i ≤ 1/4) (he : ∀ i, 0 < ε i)
    (hm : ∀ I : Finset (Fin K), ∀ hi : I.Nonempty, ∀ a ∈ keySet L (Z (I.max' hi)),
      ∀ t ∈ m.arrSpace Iᶜ, (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hb : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2 * (10*Δ i*Q) / ε i ≤ B) :
    ((m.badGrid μ Z Δ ε L Q).card:ℝ) ≤ 2^K * B := by
  have hh (I : Finset (Fin K)) (_ : I ∈ univ) : ((m.badPart μ Z Δ ε L Q I).card:ℝ) ≤ B := by
    unfold badPart
    split
    · rename_i hi
      exact (hl.badCells_le L I _ hq (hd _) (hd' _) (he _) (hm I hi)).trans (hcost _)
    · simpa
  have hh' := count_union (m.badGrid μ Z Δ ε L Q) univ (m.badPart μ Z Δ ε L Q)
    (fun _ hi => mem_biUnion.mp hi) hh
  simpa using hh'

theorem badGrid_mem {x : PhysicalState K J} {s : Point}
    (hx : ¬ m.spacingGate μ Z Δ ε x) (hs : unitRow x.1 s) (hp : 0 < x.1.1)
    {i : ℕ} (hi : i ∈ range Q) (hr : (s.1:ℝ)/x.1.1 ∈ gridCell Q i) :
    i ∈ m.badGrid μ Z Δ ε x.2 Q := by
  unfold spacingGate at hx
  push Not at hx
  obtain ⟨w,hw,I,hI,he⟩ := hx
  obtain ⟨k,rfl⟩ := (slide_iff hs).mp hw
  have he' : ((slide x.1 s k).1:ℝ)/x.1.1 = (s.1:ℝ)/x.1.1+k := by
    have h : (x.1.1:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [slide,Int.cast_add,Int.cast_mul]
    field_simp
  rw [he',badMass_translate] at he
  refine mem_biUnion.mpr ⟨I,mem_univ _,?_⟩
  rw [badPart,dite_eq_left hI]
  exact mem_filter.mpr ⟨hi,_,hr,he⟩

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

theorem actual_spacing_grid_cover {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (μ : Fin K → ℕ → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ) :
    ∀ e ∈ m.badEdges J d P (m.spacingGate μ Z Δ ε),
      ∃ i ∈ m.badGrid μ Z Δ ε e.1.2 Q,
        angleOf (edgeRoot e) ∈ Set.Icc ((i:ℝ)/Q) (((i:ℝ)+1)/Q) := by
  intro e he
  have hcan := m.source_canonical hd he
  have hρ0 := (m.first_fraction_bounds hd he).1
  let ρ := angleOf (edgeRoot e)
  let i := ⌊(Q:ℝ)*ρ⌋₊
  have hn := (m.root_range hd he).1
  have hcast {z : ℤ} (hz : 0 ≤ z) : (z.natAbs:ℝ) = (z:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)
  have hρ : ρ = ((edgeComplement e.1.1).1:ℝ)/(e.1.1.1:ℝ) := by
    change ((edgeComplement e.1.1).1.natAbs:ℝ)/(e.1.1.1.natAbs:ℝ) = _
    rw [hcast hn.1,hcast hn.2.1]
  have hp : 0 < e.1.1.1 := hcan.2.1.trans_lt hcan.2.2
  have hp' : (0:ℝ) < e.1.1.1 := by exact_mod_cast hp
  have hρ1 : ρ < 1 := by
    rw [hρ,div_lt_one hp']
    exact_mod_cast hcan.2.2
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQρ : 0 ≤ (Q:ℝ)*ρ := mul_nonneg hQ0.le hρ0
  have hi : i ∈ range Q := mem_range.mpr ((Nat.floor_lt hQρ).2
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hρ1 hQ0))
  have hmem : ρ ∈ gridCell Q i := by
    change (i:ℝ)/Q ≤ ρ ∧ ρ ≤ ((i:ℝ)+1)/Q
    exact ⟨(div_le_iff₀ hQ0).2 (by simpa only [mul_comm ρ] using Nat.floor_le hQρ),
      (le_div_iff₀ hQ0).2 (by simpa only [mul_comm ρ] using (Nat.lt_floor_add_one ((Q:ℝ)*ρ)).le)⟩
  refine ⟨i,badGrid_mem (m.mem_badEdges.mp he).2.1 hcan.1 hp hi (by rwa [← hρ]),hmem⟩

theorem Law.actual_density_sum {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ} (h : Law m μ V) :
    ∀ i, ∑ p ∈ m.s i, (V i)⁻¹/(p:ℝ) = 1 := by
  intro i
  rw [← h.prob i]
  apply sum_congr rfl
  intro p hp
  apply (div_eq_iff (by exact_mod_cast (m.hp i p hp).ne_zero)).2
  rw [mul_comm]
  exact (h.density i p hp).symm

def edgeCodeCap (K J P H : ℕ) : ℕ :=
  (J+1)^K*(P+1)^(K*(J+2))*(2*H+33)



theorem spacingGate_pair_bound {d P Q : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (hQH : 32*m.H d ≤ Q) (hUV : m.U d ≤ (m.N+1)/2) (hdis : m.disjoint)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (hl : Law m μ V)
    (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hΔsmall : ∀ i, Δ i ≤ 1/4) (hε : ∀ i, 0 < ε i)
    (hm : ∀ (l : SourceList K J) (I : Finset (Fin K)), ∀ hi : I.Nonempty,
      ∀ a ∈ keySet l (Z (I.max' hi)), ∀ t ∈ m.arrSpace Iᶜ,
        (a:ℝ)*(↑(∏ i, t i : ℕ):ℝ) ≤ Δ (I.max' hi)*Q)
    {B : ℝ} (hB : 0 ≤ B)
    (hcost : ∀ i, (↑((J+1)^K*Z i:ℕ):ℝ)^2*(10*Δ i*Q)/ε i ≤ B)
    (t : ℝ) (a b ξ : ℕ → ℂ) {A F : ℝ} (hA0 : 0 ≤ A) (hF0 : 0 ≤ F)
    (hξ : ∀ n ∈ m.A, ‖ξ n‖ ≤ A)
    (hF : ∀ u ∈ m.complete J d, ‖m.onStates J d a b u‖ ≤ F) :
    ‖m.fullPair J d P V t a b ξ (m.complete J d) -
      m.fullPair J d P V t a b ξ (m.trimmed J d (m.spacingGate μ Z Δ ε))‖ ≤
      ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) * (32*F^2*A^2) *
        (4608*((2:ℝ)^K*B/Q) + badEdgeGridError J V (edgeCodeCap K J P (m.H d))
          Q (m.U d) ((P+1)^(K*(J+2)))) := by
  let good : PhysicalState K J → Prop := m.spacingGate μ Z Δ ε
  let cells (l : SourceList K J) := m.badGrid μ Z Δ ε l Q
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsmall (l : SourceList K J) : ((cells l).card:ℝ)/(Q:ℝ) ≤ (2:ℝ)^K*B/Q :=
    div_le_div_of_nonneg_right (hl.badGrid_card l hQ hΔ hΔsmall hε (hm l) hB hcost) hQ0.le
  have hV := fun i => (hl.positive i).le
  have hn := Law.actual_density_sum m hl
  refine (m.fullPair_trimmed_grid_budget hd hQ hP hQH hUV (good:=good) hdis cells
    (by positivity) (fun l => m.badGrid_subset μ Z Δ ε l Q) hsmall
    (m.actual_spacing_grid_cover hd hQ μ Z Δ ε) (fun _ hc => m.edgeTagProd_le_pow hP hdis hc)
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
open Finset SmoothPred.D2 SmoothPred.D3 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)




def firstMultipliers (L : SourceList K J) (W : ℕ) : Finset ℕ :=
  (((Icc 1 W) ×ˢ (univ : Finset (Fin K → Fin (J+1)))).image
    (fun u => u.1*sharedKey L u.2)).filter (fun a => 0 < a)

theorem firstMultipliers_card (L : SourceList K J) (W : ℕ) :
    (firstMultipliers L W).card ≤ W*(J+1)^K := by
  unfold firstMultipliers
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  simp [Nat.card_Icc]

def firstGate (W : ℕ) (δ : ℝ) (x : PhysicalState K J) : Prop :=
  ∀ w : Point, unitRow x.1 w → ∀ a ∈ firstMultipliers x.2 W, ∀ k : ℤ,
    δ < |(a:ℝ)*((w.1:ℝ)/x.1.1)-(k:ℝ)|

theorem firstGate_shear (W : ℕ) (δ : ℝ) (k : ℤ) (x : PhysicalState K J) :
    firstGate W δ (PhysicalWalk.shearState k x) ↔ firstGate W δ x := by
  constructor
  · intro h w hw
    apply h (PhysicalWalk.shearPoint k w)
    simp only [PhysicalWalk.shearState,PhysicalWalk.shearPoint,unitRow] at *
    linear_combination hw
  · intro h w hw
    apply h (PhysicalWalk.shearPoint (-k) w)
    simp only [PhysicalWalk.shearState,PhysicalWalk.shearPoint,unitRow] at *
    linear_combination hw




def firstGrid (W T Q : ℕ) (δ : ℝ) (L : SourceList K J) : Finset ℕ :=
  (((firstMultipliers L W).filter (fun a => a ≤ T)).biUnion
    fun a => (range Q).filter (fun i => collides Q i a (2*δ)))

theorem firstGrid_subset (W T Q : ℕ) (δ : ℝ) (L : SourceList K J) :
    firstGrid W T Q δ L ⊆ range Q := by
  intro i hi
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp ha).1

theorem firstGrid_card {W T Q : ℕ} {δ : ℝ} (hQ : 0 < Q) (hδ : 0 < δ)
    (hδsmall : 2*δ ≤ 1/4) (hT : (T:ℝ) ≤ 2*δ*Q) (L : SourceList K J) :
    ((firstGrid W T Q δ L).card:ℝ)/(Q:ℝ) ≤ 20*δ*(W:ℝ)*(J+1:ℝ)^K := by
  let A := (firstMultipliers L W).filter (fun a => a ≤ T)
  let B (a : ℕ) := (range Q).filter (fun i => collides Q i a (2*δ))
  have hc : ∀ a ∈ A, ((B a).card:ℝ) ≤ 10*(2*δ)*Q := by
    intro a ha
    obtain ⟨ha,haT⟩ := mem_filter.mp ha
    exact collision_count (mem_filter.mp ha).2 hQ (by positivity) hδsmall
      ((by exact_mod_cast haT : (a:ℝ) ≤ T).trans hT)
  have hh := count_union (firstGrid W T Q δ L) A B
    (fun _ hi => mem_biUnion.mp hi) hc
  have hA : (A.card:ℝ) ≤ (W:ℝ)*(J+1:ℝ)^K := by
    have h := (card_filter_le (s := firstMultipliers L W) (fun a => a ≤ T)).trans (firstMultipliers_card L W)
    exact_mod_cast h
  have hQ0 : (0:ℝ) < Q := by exact_mod_cast hQ
  apply (div_le_iff₀ hQ0).2
  exact (hh.trans (mul_le_mul_of_nonneg_right hA (by positivity))).trans_eq (by ring)

theorem firstGrid_mem {W T Q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x : PhysicalState K J} {w : Point}
    (hx : ¬ firstGate W δ x) (hs : unitRow x.1 w) (hp : 0 < x.1.1)
    (hcap : ∀ a ∈ firstMultipliers x.2 W, a ≤ T)
    {i : ℕ} (hi : i ∈ range Q) (hρ : (w.1:ℝ)/x.1.1 ∈ gridCell Q i) :
    i ∈ firstGrid W T Q δ x.2 := by
  unfold firstGate at hx
  push Not at hx
  obtain ⟨w',hw',a,ha,k,hcoll⟩ := hx
  obtain ⟨z,rfl⟩ := (slide_iff hs).mp hw'
  have hrot : ((slide x.1 w z).1:ℝ)/x.1.1 = (w.1:ℝ)/x.1.1+(z:ℝ) := by
    have h : (x.1.1:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [slide,Int.cast_add,Int.cast_mul]
    field_simp
  rw [hrot] at hcoll
  refine mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hcap _ ha⟩,mem_filter.mpr ⟨hi,?_⟩⟩
  refine ⟨_,hρ,k-(a:ℤ)*z,?_⟩
  have he : (a:ℝ)*((w.1:ℝ)/x.1.1)-((k-(a:ℤ)*z:ℤ):ℝ) =
      (a:ℝ)*((w.1:ℝ)/x.1.1+(z:ℝ))-(k:ℝ) := by push_cast; ring
  rw [he]
  exact hcoll.trans_lt (by linarith)

theorem firstMultiplier_actual_cap {d P W : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    ∀ a ∈ firstMultipliers u.2 W, a ≤ W*(P+1)^(K*J) := by
  intro a ha
  obtain ⟨⟨l,pick⟩,ha',rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hl := (mem_Icc.mp (mem_product.mp ha').1).2
  have h := (m.geometry hu).2.2.2.1
  have hk : sharedKey u.2 pick ≤ (P+1)^(K*J) := by
    unfold sharedKey SlotOp.sharedProd SlotOp.ofSrc
    calc
      _ ≤ ∏ _i : Fin K, ∏ _j : Fin J, (P+1) :=
        prod_le_prod (fun i _ => prod_le_prod (fun j _ =>
          (hP i _ (h i ((pick i).succAbove j))).trans (Nat.le_succ P)))
      _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,← pow_mul]; rw [mul_comm J K]
  exact Nat.mul_le_mul hl hk



end
end SmoothPred.TransitionMarkFibre.MarkBox

end
