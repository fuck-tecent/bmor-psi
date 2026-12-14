import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle017

section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def positions (J d : ℕ) := (m.states J d).image Prod.fst
def width (d : ℕ) : ℝ := (m.H d:ℝ)/(m.U d:ℝ)^2
def slope (u : Point) : ℝ := (u.2.natAbs:ℝ)/(u.1.natAbs:ℝ)
def seg (d : ℕ) (u : Point) : ℤ := ⌊slope u/m.width d⌋
def segments (J d : ℕ) := (m.positions J d).image (m.seg d)
def segBudget (d : ℕ) := (2*16^2*m.H d+1)*(16+1)

theorem positions_nonneg {J d : ℕ} {p : Point} (hp : p ∈ m.positions J d) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  exact (m.vertexFacts hu).nonneg

theorem seg_card (J : ℕ) {d : ℕ} (hd : 0 < d) (j : ℤ) :
    ((m.positions J d).filter (fun p => m.seg d p = j)).card ≤ m.segBudget d := by
  let T := (m.positions J d).filter (fun p => m.seg d p = j)
  have hin : Set.InjOn posNat (↑T) :=
    fun _ hp _ hq h => posNat_inj (m.positions_nonneg (mem_filter.mp hp).1)
      (m.positions_nonneg (mem_filter.mp hq).1) h
  change T.card ≤ _
  rw [← card_image_of_injOn hin]
  apply D7.slope_segment_uniform_card (C := 16) (H := m.H d) (m.hU hd)
    (T.image posNat) ((j:ℝ)*m.width d)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp hq).1
    have h := m.vertexFacts hu
    apply Nat.isCoprime_iff_coprime.mp
    rw [← he]
    exact (show IsCoprime (restore (posNat u.1)).1 (restore (posNat u.1)).2 by
      rw [restore_posNat h.nonneg]; exact h.state.primitive)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₀,heq⟩ := mem_filter.mp hq
    obtain ⟨u,hu,he⟩ := mem_image.mp hq₀
    have h := (m.vertexFacts hu).horiz
    rw [he] at h
    have hδ : 0 < m.width d := div_pos (Nat.cast_pos.mpr (m.hH hd))
      (pow_pos (Nat.cast_pos.mpr (m.hU hd)) _)
    refine ⟨h.1,h.2,?_,?_⟩
    · change (j:ℝ) * m.width d ≤ slope q
      rw [← heq]
      exact (le_div_iff₀ hδ).mp (Int.floor_le _)
    · change slope q ≤ (j:ℝ)*m.width d + m.width d
      rw [← heq,← add_one_mul]
      exact ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le

theorem seg_edge {d : ℕ} (hd : 0 < d) {u v : PhysicalState K J}
    (hu : u ∈ m.states J d) (hv : v ∈ m.states J d)
    {k : PhysicalChoice K J} (hk : k ∈ options (m.slice J d) u v) :
    |m.seg d v.1 - m.seg d u.1| ≤ 2 := by
  have h₁ := m.vertexFacts hu
  have h₂ := m.vertexFacts hv
  have hdet := (m.stepBounds hk).det
  have hi : |crossV u.1 v.1| ≤ (m.H d:ℤ) := by exact_mod_cast hdet
  refine D7.determinant_band_implies_segment_band (C := 1) (m.hU hd) (m.hH hd)
    (posNat u.1) (posNat v.1) h₁.horiz.1 h₂.horiz.1 ?_
  change |crossV (restore (posNat u.1)) (restore (posNat v.1))| ≤ ((1:ℕ):ℤ) * m.H d
  rw [restore_posNat h₁.nonneg, restore_posNat h₂.nonneg,Nat.cast_one,one_mul]
  exact hi

theorem seg_overlap (J d : ℕ) (p : Point) :
    ((m.segments J d).filter fun j => |j - m.seg d p| ≤ 2).card ≤ 5 := by
  have hs : ((m.segments J d).filter fun j => |j - m.seg d p| ≤ 2) ⊆
      Icc (m.seg d p-2) (m.seg d p+2) := by
    intro j hj
    have h := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr (by omega)
  refine (card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

def posEnergy (J d R : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) :=
  ∑ p ∈ m.positions J d, D7.energy (m.states J d) (fun _ => statePrefactor V J)
    ((D7.applyKernel (m.states J d) (m.mat J d V t ξ))^[R] (D7.positionIndicator Prod.fst p))

theorem detailed (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (u : PhysicalState K J) (_ : u ∈ m.states J d)
    (v : PhysicalState K J) (_ : v ∈ m.states J d) :
    ((statePrefactor V J:ℝ):ℂ) * m.mat J d V t ξ u v =
      ((statePrefactor V J:ℝ):ℂ) * star (m.mat J d V t ξ v u) := by
  rw [m.mat_star J d V t ξ u v]

theorem rooted_energy (J R : ℕ) {d : ℕ} (hd : 0 < d) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) :
    ∃ T : Finset (PhysicalPath.Index (2*R) (coordRadius (2*R) (m.H d)) K (J+1) m.Z),
      (∀ y ∈ T, canonical (PhysicalPath.startOf y.2.1 y.2.2)
        (PhysicalPath.complementOf y.2.1 y.2.2) ∧ vertex y.1 (2*R) = (1,0)) ∧
      (m.posEnergy J d R V t ξ : ℂ) =
        ∑ c ∈ PhysicalPath.codes T, (PhysicalPath.rootBox T c).physical c V d t ξ := by
  obtain ⟨T,ht,he⟩ := m.slice_rooted J hd V t ξ (2*R)
  refine ⟨T,ht,?_⟩
  rw [← he,posEnergy,Complex.ofReal_sum]
  apply sum_congr rfl
  intro p _
  exact (D7.even_position_pair_energy (m.states J d) (m.mat J d V t ξ)
    (fun _ => statePrefactor V J) Prod.fst R (m.detailed J d V t ξ) p).symm

theorem pair_trace (J : ℕ) {d R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i) (t : ℝ) (a b ξ : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1) :
    let W := D7.energy (m.states J d) (fun _ => statePrefactor V J)
      (fun u => m.endpoint J d a b u.1)
    ‖m.slicePair J d V t a b ξ‖ ^ 2 ≤ 5 * W *
      (W ^ (1 - (1:ℝ)/R) *
        (((m.segBudget d:ℝ)*Real.log (m.N+1 : ℝ)^2 * m.posEnergy J d R V t ξ) ^ ((1:ℝ)/R))) := by
  rw [m.position_pair]
  have hband : ∀ u ∈ m.states J d, ∀ v ∈ m.states J d,
      ¬ |m.seg d v.1 - m.seg d u.1| ≤ 2 → m.mat J d V t ξ u v = 0 := by
    intro u hu v hv h
    exact sum_eq_zero fun k hk => (h (m.seg_edge hd hu hv hk)).elim
  have ht := D7.weighted_position_trace_pairing_sq (m.states J d)
    (m.positions J d) (m.segments J d) (m.mat J d V t ξ) (fun _ => statePrefactor V J)
    Prod.fst (m.seg d) (fun j k => |j-k| ≤ 2)
    (fun _ _ => weight_nonneg J hV) (fun _ h => mem_image_of_mem _ h)
    (fun _ h => mem_image_of_mem _ h) hband (m.detailed J d V t ξ)
    (m.endpoint J d a b) 5 R hR (fun u _ => m.seg_overlap J d u.1)
    (Real.log (m.N+1:ℝ)) (m.segBudget d) (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    (fun p _ => m.endpoint_bound a b ha hb p)
    (fun j _ => Nat.cast_le.mpr (m.seg_card J hd j))
  simpa only [Nat.cast_ofNat,posEnergy] using ht

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def frame (d : ℕ) (u : PhysicalState K J) : Prop :=
  (∃ w ∈ m.states J d, u.1.1 = w.1.1 ∧ u.2 = w.2) ∧ IsCoprime u.1.1 u.1.2

def verticalOK (y : ℤ) : Prop :=
  m.N/2 < y.natAbs ∧ vaughanCut m.x < y.natAbs ∧ Rough m.Z y.natAbs

def height : ℝ := (m.N:ℝ)/2

def complete (J d : ℕ) : Finset (PhysicalState K J) :=
  (((m.states J d) ×ˢ Icc (0:ℤ) m.N).image (fun w => ((w.1.1.1,w.2),w.1.2))).filter
    (fun u => IsCoprime u.1.1 u.1.2 ∧ m.height ≤ (u.1.2:ℝ))

theorem frame_shear (d : ℕ) (k : ℤ) (u : PhysicalState K J) :
    m.frame d (PhysicalWalk.shearState k u) ↔ m.frame d u := by
  simp only [frame,PhysicalWalk.shearState,PhysicalWalk.shearPoint,
    IsCoprime.add_mul_right_right_iff]

theorem mem_complete {d : ℕ} (u : PhysicalState K J) :
    u ∈ m.complete J d ↔ m.frame d u ∧ m.height ≤ (u.1.2:ℝ) ∧ (u.1.2:ℝ) ≤ 2*m.height := by
  have he : 2*m.height = (m.N:ℝ) := by unfold height; ring
  rw [he,complete,mem_filter]
  constructor
  · rintro ⟨hy,hcp,hl⟩
    obtain ⟨⟨w,y⟩,hw,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hi⟩ := mem_product.mp hw
    have hh : y ≤ (m.N:ℤ) := (mem_Icc.mp hi).2
    exact ⟨⟨⟨w,hs,rfl,rfl⟩,hcp⟩,hl,by exact_mod_cast hh⟩
  · rintro ⟨⟨⟨w,hw,he₁,he₂⟩,hcp⟩,hl,hu⟩
    have h₀ : 0 ≤ (u.1.2:ℝ) := le_trans (by unfold height; positivity) hl
    refine ⟨mem_image.mpr ⟨(w,u.1.2),mem_product.mpr ⟨hw,mem_Icc.mpr
      ⟨by exact_mod_cast h₀,by exact_mod_cast hu⟩⟩,?_⟩,hcp,hl⟩
    exact Prod.ext (Prod.ext he₁.symm rfl) he₂.symm

theorem complete_bounds {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    PhysicalWalk.StateBounds (m.U d) P u := by
  obtain ⟨⟨⟨w,hw,hx,hl⟩,hcop⟩,_⟩ := (m.mem_complete u).mp hu
  obtain h := m.vertexFacts hw
  refine ⟨by rw [hx];exact h.state.horizontal,hcop,?_⟩
  rw [hl]
  exact fun i j => ⟨m.positive _ _ (h.label i j),hP _ _ (h.label i j)⟩

theorem complete_long {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    0 ≤ u.1.2 ∧ u.1.2.natAbs ≤ m.N := by
  obtain ⟨_,hl,hh⟩ := (m.mem_complete u).mp hu
  have h₀ : 0 ≤ (u.1.2:ℝ) := le_trans (by unfold height; positivity) hl
  have he : 2*m.height = (m.N:ℝ) := by unfold height; ring
  rw [he] at hh
  have h₁ : 0 ≤ u.1.2 := by exact_mod_cast h₀
  have h₂ : u.1.2 ≤ (m.N:ℤ) := by exact_mod_cast hh
  omega

theorem active_frame {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    u ∈ m.complete J d ∧ m.verticalOK u.1.2 := by
  have h := m.vertexFacts hu
  obtain ⟨v,k,hk⟩ := m.source_mem hu
  obtain ⟨hh,_⟩ := mem_filter.mp hk
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,i⟩,hy,he⟩ := mem_image.mp hh
  simp only [packets,mem_filter,mem_product] at hy
  have hq : q ∈ m.S := hy.1.2.1.2
  have hl : q.2 = u.1.2.natAbs := by
    have he' : (q.2:ℤ) = u.1.2 := congrArg (fun y : Arc K J => y.1.1.2) he
    rw [← he',Int.natAbs_natCast]
  refine ⟨(m.mem_complete u).mpr ⟨⟨⟨u,hu,rfl,rfl⟩,h.state.primitive⟩,?_⟩,?_⟩
  · obtain ⟨h₁,h₂⟩ := h.vert
    have hn := h.nonneg.2
    have hh₁ : (m.N:ℤ) ≤ 2*u.1.2 := by omega
    have hh₂ : u.1.2 ≤ (m.N:ℤ) := by omega
    have h₃ : (m.N:ℝ) ≤ 2*(u.1.2:ℝ) := by exact_mod_cast hh₁
    have h₄ : (u.1.2:ℝ) ≤ (m.N:ℝ) := by exact_mod_cast hh₂
    unfold height
    constructor <;> linarith
  · unfold verticalOK
    rw [← hl]
    exact ⟨(m.active_mem hq).2.2.1,(mem_filter.mp (mem_filter.mp hq).1).2.2,
      (mem_filter.mp hq).2.2⟩

theorem short_witness {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    ∃ n, m.M/2 < n ∧ n ≤ m.M ∧ vaughanCut m.x < n ∧ Rough m.Z n ∧
      u.1.1 = (labelProdAt u:ℤ) * n := by
  obtain ⟨⟨⟨w,hw,hx,hl⟩,_⟩,_⟩ := (m.mem_complete u).mp hu
  obtain ⟨v,k,hk⟩ := m.source_mem hw
  obtain ⟨hh,_⟩ := mem_filter.mp hk
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,i⟩,hy,he⟩ := mem_image.mp hh
  simp only [packets,mem_filter,mem_product] at hy
  have hp : p ∈ m.S := hy.1.2.1.1
  obtain ⟨h₁,h₂,_,_,hrough,_,_⟩ := m.active_mem hp
  refine ⟨p.1,h₁,h₂,(mem_filter.mp (mem_filter.mp hp).1).2.1,hrough,?_⟩
  unfold labelProdAt
  rw [hx,hl]
  have hsrc : srcState (slot m.r a b z i) p q = w := congrArg Prod.fst he
  rw [← hsrc]
  rfl

theorem cross_pair {d : ℕ} {u v : PhysicalState K J} (hu : u ∈ m.complete J d)
    (hv : v ∈ m.complete J d) (hy : m.verticalOK v.1.2) :
    ∃ p ∈ m.S, u.1.1 = (labelProdAt u:ℤ)*p.1 ∧ v.1.2 = (p.2:ℤ) := by
  obtain ⟨n,hl,hh,hcut,hr,he⟩ := m.short_witness hu
  obtain ⟨hn,hN⟩ := m.complete_long hv
  refine ⟨(n,v.1.2.natAbs),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨hl,hh⟩,mem_Ioc.mpr ⟨hy.1,hN⟩⟩,hcut,hy.2.1⟩,hr,hy.2.2⟩,he,?_⟩
  simp [abs_of_nonneg hn]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def disjoint : Prop := ∀ i j p, p ∈ m.s i → p ∈ m.s j → i = j
def bands (i : Fin K) : Set ℕ := ↑(m.s i)
def markGate (a : ℕ) := a ∈ m.A
def padGate (d D : ℕ) := d ≤ D ∧ D < 2*d
def fullChoices (J d P : ℕ) :=
  PhysicalWalk.admissibleChoices (J := J) P m.bands m.markGate (padGate d)

theorem rep_unique (hdis : m.disjoint) {f : Fin K → ℕ}
    (hf : ∀ i, f i ∈ m.s i) (hA : (∏ i, f i) ∈ m.A) :
    m.r (∏ i, f i) = f := by
  obtain ⟨hr,he⟩ := m.hr _ hA
  funext i
  have hpr := m.hp i _ (hr i)
  have hv : m.r (∏ j, f j) i ∣ ∏ j, f j :=
    (dvd_prod_of_mem (m.r (∏ j, f j)) (mem_univ i)).trans (dvd_of_eq he)
  obtain ⟨j,_,hj⟩ := (hpr.prime.dvd_finsetProd_iff f).mp hv
  have hij := ((Nat.dvd_prime (m.hp j _ (hf j))).mp hj).resolve_left hpr.ne_one
  have ht := hdis i j _ (hr i) (hij.symm ▸ hf j)
  exact hij.trans (congrArg f ht.symm)

theorem op_description (hdis : m.disjoint) (e : SlotOp (Fin K) J ℕ)
    (he : e.Valid m.bands) (ho : e.oldProd ∈ m.A) (hn : e.newProd ∈ m.A) :
    slot m.r e.newProd e.oldProd e.kept e.pick = e ∧
    e.newProd.Coprime e.oldProd ∧ e.kept ∈ allPads m.s J ∧
    ¬ padBad (forbid m.r e.newProd e.oldProd) e.kept := by
  have h₁ : ∀ i, e.old i ∈ m.s i := fun i => (he i).2.2.1
  have h₂ : ∀ i, e.new i ∈ m.s i := fun i => (he i).2.2.2.1
  have hr₁ : m.r e.oldProd = e.old := m.rep_unique hdis h₁ ho
  have hr₂ : m.r e.newProd = e.new := m.rep_unique hdis h₂ hn
  refine ⟨?_,?_,?_,?_⟩
  · unfold slot
    rw [hr₁,hr₂]
  · by_contra h
    obtain ⟨i,hi⟩ := (D1.not_coprime_prod_iff_common_slot m.s m.hp hdis
      (Fintype.mem_piFinset.mpr h₂) (Fintype.mem_piFinset.mpr h₁)).mp h
    exact (he i).2.2.2.2.2.2 hi.symm
  · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (he i).2.1
  · rintro ⟨i,hi⟩
    rcases hi with ⟨j,l,hj,heq⟩ | ⟨j,hj⟩
    · exact (ne_of_lt hj) ((he i).1 heq)
    · simp only [forbid,mem_insert,mem_singleton,hr₁,hr₂] at hj
      exact hj.elim (fun h => (he i).2.2.2.2.2.1 ⟨j,h⟩)
        (fun h => (he i).2.2.2.2.1 ⟨j,h⟩)

theorem decoded_src (u v : PhysicalState K J) (k : PhysicalChoice K J) :
    (decodeSlot (u,v,k)).src = u.2 := by
  funext i
  exact Fin.insertNth_self_removeNth (k i).1 (u.2 i)

theorem choices_sub {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ options (m.slice J d) u v) : k ∈ m.fullChoices J d P u v := by
  obtain ⟨h₁,h₂⟩ := PhysicalWalk.mem_admissibleChoices.mp (m.edgeAllowed hk)
  refine PhysicalWalk.mem_admissibleChoices.mpr ⟨?_,h₂⟩
  intro i
  have hnew : (k i).2 ∈ m.s i := (h₂.1 i).2.2.2.1
  exact ⟨(h₁ i).1,hP i _ hnew⟩

theorem choices_converse (hdis : m.disjoint) {d P : ℕ}
    {u v : PhysicalState K J} (hu : u ∈ m.complete J d) (hv : v ∈ m.complete J d)
    (huy : m.verticalOK u.1.2) (hvy : m.verticalOK v.1.2)
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v) :
    k ∈ options (m.slice J d) u v := by
  obtain ⟨_,ha⟩ := PhysicalWalk.mem_admissibleChoices.mp hk
  let e := decodeSlot (u,v,k)
  have hsrc : e.src = u.2 := decoded_src u v k
  have hdst : e.dst = v.2 := ha.2.1
  have hvo : e.Valid m.bands := ha.1
  have ho : e.oldProd ∈ m.A := ha.2.2.1
  have hn : e.newProd ∈ m.A := ha.2.2.2.1
  have hd : padGate d e.sharedProd := ha.2.2.2.2.1
  have hdet : crossV u.1 v.1 = (e.srcProd:ℤ) - (e.dstProd:ℤ) := ha.2.2.2.2.2
  obtain ⟨hop,hco,hpad,hgood⟩ := m.op_description hdis e hvo ho hn
  obtain ⟨p,hp,hp₁,hp₂⟩ := m.cross_pair hu hv hvy
  obtain ⟨q,hq,hq₁,hq₂⟩ := m.cross_pair hv hu huy
  have hs : e.srcProd = labelProdAt u := by unfold SlotOp.srcProd labelProdAt; rw [hsrc]
  have ht : e.dstProd = labelProdAt v := by unfold SlotOp.dstProd labelProdAt; rw [hdst]
  have hs' : srcState e p q = u := by
    unfold srcState
    rw [hs,← hp₁,← hq₂,hsrc]
  have ht' : dstState e p q = v := by
    unfold dstState
    rw [ht,← hq₁,← hp₂,hdst]
  have hg : detGate (padD e.kept) e.newProd e.oldProd p q := by
    have hl : (srcState e p q).1 = u.1 := congrArg Prod.fst hs'
    have hr : (dstState e p q).1 = v.1 := congrArg Prod.fst ht'
    rw [← hl,← hr] at hdet
    simp only [srcState,dstState,SlotOp.srcProd_eq,SlotOp.dstProd_eq,
      mul_comm e.oldProd e.sharedProd,mul_comm e.newProd e.sharedProd,Nat.cast_mul] at hdet
    simpa only [detGate,liftPoint,Nat.cast_mul,show padD e.kept = e.sharedProd from rfl] using hdet
  apply mem_options.mpr
  refine mem_filter.mpr ⟨mem_image.mpr ⟨((e.newProd,e.oldProd),(p,q),e.kept,e.pick),?_,?_⟩,hd⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hn,ho⟩,mem_product.mpr
      ⟨mem_product.mpr ⟨hp,hq⟩,mem_product.mpr ⟨hpad,mem_univ _⟩⟩⟩,hco,hgood,hg⟩
  · change arc (slot m.r e.newProd e.oldProd e.kept e.pick) p q = (u,v,k)
    rw [hop,arc,hs',ht']
    rfl

theorem options_exact (hdis : m.disjoint) {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} (hu : u ∈ m.complete J d) (hv : v ∈ m.complete J d)
    (huy : m.verticalOK u.1.2) (hvy : m.verticalOK v.1.2) :
    options (m.slice J d) u v = m.fullChoices J d P u v := by
  ext k
  exact ⟨m.choices_sub hP,m.choices_converse hdis hu hv huy hvy⟩

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def fullMat (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) :=
  Slots.matrix (m.fullChoices J d P) (PhysicalWalk.edgeValue V d t ξ)

def onStates (J d : ℕ) (a b : ℕ → ℂ) (u : PhysicalState K J) :=
  m.endpoint J d a b u.1

def fullPair (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (S : Finset (PhysicalState K J)) :=
  D7.wpair S (fun _ => statePrefactor V J) (m.onStates J d a b)
    (D7.applyKernel S (m.fullMat J d P V t ξ) (m.onStates J d a b))

theorem onStates_vertical {d : ℕ} {u : PhysicalState K J} {a b : ℕ → ℂ}
    (h : m.onStates J d a b u ≠ 0) : m.verticalOK u.1.2 := by
  by_contra hno
  have hn : ¬ ∃ w ∈ m.states J d, w.1 = u.1 := by
    rintro ⟨w,hw,he⟩
    apply hno
    rw [← he]
    exact (m.active_frame hw).2
  exact h (dite_eq_right hn)

theorem mat_equal_active (hdis : m.disjoint) {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    {u v : PhysicalState K J} (hu : u ∈ m.states J d) (hv : v ∈ m.states J d) :
    m.mat J d V t ξ u v = m.fullMat J d P V t ξ u v := by
  obtain ⟨hu',h₁⟩ := m.active_frame hu
  obtain ⟨hv',h₂⟩ := m.active_frame hv
  unfold mat graphMatrix fullMat Slots.matrix
  rw [m.options_exact hdis hP hu' hv' h₁ h₂]

theorem fullMat_edge_support (hdis : m.disjoint) {d P : ℕ}
    {V : Fin K → ℝ} {t : ℝ} {ξ : ℕ → ℂ}
    {u v : PhysicalState K J} (hu : u ∈ m.complete J d) (hv : v ∈ m.complete J d)
    (h₁ : m.verticalOK u.1.2) (h₂ : m.verticalOK v.1.2)
    (hne : m.fullMat J d P V t ξ u v ≠ 0) :
    u ∈ m.states J d ∧ v ∈ m.states J d := by
  have ex : ∃ k, k ∈ m.fullChoices J d P u v := by
    by_contra! h
    apply hne
    exact sum_eq_zero fun k hk => (h k hk).elim
  obtain ⟨k,hk⟩ := ex
  have h := mem_options.mp (m.choices_converse hdis hu hv h₁ h₂ hk)
  exact ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨_,h,rfl⟩)),
    mem_union.mpr (Or.inr (mem_image.mpr ⟨_,h,rfl⟩))⟩

theorem pair_as_edges (J d P : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (S : Finset (PhysicalState K J)) :
    m.fullPair J d P V t a b ξ S =
    ∑ y ∈ S ×ˢ S, ((statePrefactor V J:ℝ):ℂ) * star (m.onStates J d a b y.1) *
      (m.fullMat J d P V t ξ y.1 y.2 * m.onStates J d a b y.2) := by
  simp only [fullPair,D7.wpair,D7.applyKernel,sum_product,mul_sum]

theorem restrict_complete (hdis : m.disjoint) {d P : ℕ}
    (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ)
    {S : Finset (PhysicalState K J)} (hS : S ⊆ m.complete J d) :
    m.fullPair J d P V t a b ξ S =
    m.fullPair J d P V t a b ξ (S ∩ m.states J d) := by
  rw [pair_as_edges,pair_as_edges]
  symm
  refine sum_subset (product_subset_product inter_subset_left inter_subset_left) ?_
  rintro ⟨u,v⟩ h hnot
  obtain ⟨hu,hv⟩ := mem_product.mp h
  dsimp only
  by_cases h₁ : m.onStates J d a b u = 0
  · rw [h₁,star_zero,mul_zero,zero_mul]
  by_cases h₂ : m.onStates J d a b v = 0
  · rw [h₂,mul_zero,mul_zero]
  by_cases he : m.fullMat J d P V t ξ u v = 0
  · rw [he,zero_mul,mul_zero]
  obtain ⟨hu',hv'⟩ := m.fullMat_edge_support hdis (hS hu) (hS hv)
    (m.onStates_vertical h₁) (m.onStates_vertical h₂) he
  exact (hnot (mem_product.mpr ⟨mem_inter.mpr ⟨hu,hu'⟩,mem_inter.mpr ⟨hv,hv'⟩⟩)).elim

theorem slicePair_complete (hdis : m.disjoint) {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (J : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    m.slicePair J d V t a b ξ = m.fullPair J d P V t a b ξ (m.complete J d) := by
  have hsub : m.states J d ⊆ m.complete J d := fun _ h => (m.active_frame h).1
  rw [m.restrict_complete hdis V t a b ξ (Subset.refl _),inter_eq_right.mpr hsub,
    m.position_pair]
  unfold fullPair D7.wpair D7.applyKernel onStates
  refine sum_congr rfl fun u hu => ?_
  apply congrArg (fun z : ℂ => ((statePrefactor V J:ℝ):ℂ) * star (m.endpoint J d a b u.1) * z)
  refine sum_congr rfl fun v hv => ?_
  rw [m.mat_equal_active hdis hP V t ξ hu hv]

theorem fullStep {d P : ℕ} {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    PhysicalWalk.StepBounds (m.H d) P u v k := by
  obtain ⟨hl,hc⟩ := PhysicalWalk.mem_admissibleChoices.mp hk
  let e := decodeSlot (u,v,k)
  have ho : e.oldProd ∈ m.A := hc.2.2.1
  have hn : e.newProd ∈ m.A := hc.2.2.2.1
  have hd : e.sharedProd < 2*d := hc.2.2.2.2.1.2
  have he : crossV u.1 v.1 = (e.srcProd:ℤ) - (e.dstProd:ℤ) := hc.2.2.2.2.2
  refine ⟨?_,hl⟩
  rw [he,SlotOp.srcProd_eq,SlotOp.dstProd_eq]
  obtain ⟨h₁,h₂⟩ := m.hA _ ho
  obtain ⟨h₃,h₄⟩ := m.hA _ hn
  have he' : |((e.oldProd*e.sharedProd : ℕ):ℤ) - ((e.newProd*e.sharedProd : ℕ):ℤ)| ≤
      (m.H d:ℤ) := by
    have hh : |(e.oldProd:ℤ)-(e.newProd:ℤ)| ≤ m.B := abs_le.mpr (by omega)
    rw [Nat.cast_mul,Nat.cast_mul,← sub_mul,abs_mul,Int.abs_natCast]
    unfold H
    rw [mul_comm (2*d),Nat.cast_mul]
    exact mul_le_mul hh (by exact_mod_cast hd.le) (by positivity) (by positivity)
  exact_mod_cast he'

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

theorem flip_full {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (hk : k ∈ m.fullChoices J d P u v) :
    back u k ∈ m.fullChoices J d P v u ∧ back v (back u k) = k ∧
    decodeSlot (v,u,back u k) = (decodeSlot (u,v,k)).reverse := by
  obtain ⟨_,hh⟩ := PhysicalWalk.mem_admissibleChoices.mp hk
  let e := decodeSlot (u,v,k)
  have hs : e.src = u.2 := decoded_src u v k
  have ht : e.dst = v.2 := hh.2.1
  have he : e.Valid m.bands := hh.1
  have hr : decodeSlot (v,u,back u k) = e.reverse := by
    change SlotOp.ofSrc e.pick v.2 e.old = e.reverse
    rw [← ht]
    exact SlotOp.srcEquiv.left_inv e.reverse
  refine ⟨?_,?_,hr⟩
  · apply PhysicalWalk.mem_admissibleChoices.mpr
    refine ⟨fun i => ⟨m.positive i _ (he i).2.2.1,hP i _ (he i).2.2.1⟩,?_⟩
    let f := decodeSlot (v,u,back u k)
    change f.Valid m.bands ∧ f.dst = u.2 ∧ m.markGate f.oldProd ∧ m.markGate f.newProd ∧
      padGate d f.sharedProd ∧ crossV v.1 u.1 = (f.srcProd:ℤ) - (f.dstProd:ℤ)
    have heq : crossV u.1 v.1 = (e.srcProd:ℤ) - (e.dstProd:ℤ) := hh.2.2.2.2.2
    unfold f
    rw [hr]
    refine ⟨(SlotOp.valid_reverse_iff e m.bands).mpr he,hs,hh.2.2.2.1,
      hh.2.2.1,hh.2.2.2.2.1,?_⟩
    rw [SlotOp.srcProd_reverse,SlotOp.dstProd_reverse]
    unfold crossV at heq ⊢
    linear_combination -heq
  · funext i
    refine Prod.ext rfl ?_
    change v.2 i (e.pick i) = e.new i
    rw [← ht]
    simp only [SlotOp.dst,Fin.insertNth_apply_same]

theorem fullMat_star {d P : ℕ} (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) (u v : PhysicalState K J) :
    m.fullMat J d P V t ξ u v = star (m.fullMat J d P V t ξ v u) := by
  unfold fullMat Slots.matrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k)
    (fun k hk => (m.flip_full hP hk).1) (fun k hk => (m.flip_full hP hk).1)
    (fun k hk => (m.flip_full hP hk).2.1) (fun k hk => (m.flip_full hP hk).2.1) ?_
  intro k hk
  have h := (m.flip_full hP hk).2.2
  let pf := fun a : ℕ => ((slotPrefactor V ((d:ℝ)/a) J : ℝ) : ℂ)
  change (decodeSlot (u,v,k)).edgeWeight (PhysicalPath.realPoint u.1)
    (PhysicalPath.realPoint v.1) t pf ξ (phaseExp (2*Real.pi)) =
    star ((decodeSlot (v,u,back u k)).edgeWeight (PhysicalPath.realPoint v.1)
      (PhysicalPath.realPoint u.1) t pf ξ (phaseExp (2*Real.pi)))
  rw [h]
  unfold pf
  rw [SlotOp.complexEdgeWeight_reverse,star_star]

def trimmed (J d : ℕ) (good : PhysicalState K J → Prop) :=
  (m.complete J d).filter good

def fullEnergy (J d P R : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop) : ℝ :=
  let S := m.trimmed J d good
  ∑ p ∈ S.image Prod.fst, D7.energy S (fun _ => statePrefactor V J)
    ((D7.applyKernel S (m.fullMat J d P V t ξ))^[R] (D7.positionIndicator Prod.fst p))

def NZ {n W K M P : ℕ} (c : Code n W K M P) : Prop :=
  ∃ p, pathSlope (range n) (codedEdges c) p ≠ 0

set_option maxHeartbeats 700000 in
theorem fullEnergy_split {d P : ℕ} (hd : 0 < d) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (J R : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (good : PhysicalState K J → Prop)
    (hgood : ∀ k u, good (PhysicalWalk.shearState k u) ↔ good u) :
    ∃ T : Finset (PhysicalPath.Index (2*R) (coordRadius (2*R) (m.H d)) K (J+1) P),
      (∀ y, y ∈ T ↔ canonical (PhysicalPath.startOf y.2.1 y.2.2) (PhysicalPath.complementOf y.2.1 y.2.2) ∧
        PhysicalPath.fromIndex y ∈ PhysicalWalk.paths (m.trimmed J d good) (m.fullChoices J d P) (2*R)) ∧
      (∀ c ∈ PhysicalPath.codes T, ∀ j, (codeOp c j).Valid m.bands ∧
        m.markGate (codeOp c j).oldProd ∧ m.markGate (codeOp c j).newProd ∧
        padGate d (codeOp c j).sharedProd) ∧
      (∀ c ∈ (PhysicalPath.codes T).filter NZ,
        (PhysicalPath.rootBox T c).Valid c (m.U d) m.height) ∧
      (m.fullEnergy J d P R V t ξ good : ℂ) =
        (∑ c ∈ (PhysicalPath.codes T).filter NZ,
          (PhysicalPath.rootBox T c).physical c V d t ξ) +
        (∑ c ∈ (PhysicalPath.codes T).filter (fun c => ¬ NZ c),
          (PhysicalPath.rootBox T c).physical c V d t ξ) := by
  let S := m.trimmed J d good
  let C := m.fullChoices J d P
  let Q := PhysicalWalk.paths S C (2*R)
  have hu : (0:ℝ) < m.U d := by exact_mod_cast m.hU hd
  have hS : ∀ u ∈ S, PhysicalWalk.StateBounds (m.U d) P u :=
    fun u h => m.complete_bounds hP (mem_filter.mp h).1
  have hC : ∀ u v k, k ∈ C u v → PhysicalWalk.StepBounds (m.H d) P u v k :=
    fun _ _ _ h => m.fullStep h
  have hup : PhysicalWalk.RespectsLists C :=
    PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d)
  have hroot (q) (hq : q ∈ Q) : q.HasRoot := PhysicalWalk.hasRoot_path hu hS hq
  have hb (q) (hq : q ∈ Q) :
      (q.rooted (q.complement (hroot q hq))).Bounded (coordRadius (2*R) (m.H d)) P :=
    PhysicalWalk.bounded_path hu (by positivity) hS hC hq (hroot q hq)
  let T := PhysicalPath.indices Q hroot hb
  refine ⟨T,PhysicalPath.mem_indices Q hroot hb,?_,?_,?_⟩
  · intro c hc j
    exact PhysicalWalk.coded_gates (states := S) m.bands m.markGate (padGate d) hroot hb c hc j
  · intro c hc
    have hs : ∀ k u, (m.frame d (PhysicalWalk.shearState k u) ∧ good (PhysicalWalk.shearState k u)) ↔
        (m.frame d u ∧ good u) := fun k u => and_congr (m.frame_shear d k u) (hgood k u)
    have hrect : ∀ u, u ∈ S ↔ (m.frame d u ∧ good u) ∧
      m.height ≤ (u.1.2:ℝ) ∧ (u.1.2:ℝ) ≤ 2*m.height := by
      intro u
      rw [show S = (m.complete J d).filter good from rfl,mem_filter,m.mem_complete]
      tauto
    exact PhysicalWalk.rootBox_valid (states := S) m.bands m.markGate (padGate d) hu.le
      hS (fun u => m.frame d u ∧ good u) hs hrect hroot hb c (mem_filter.mp hc).2
  · rw [sum_filter_add_sum_filter_not]
    have hsym := D7.constant_weight_balanced S (m.fullMat J d P V t ξ) (statePrefactor V J)
      (fun u _ v _ => m.fullMat_star hP V t ξ u v)
    trans ∑ p ∈ S.image Prod.fst, D7.wpair S (fun _ => statePrefactor V J)
      (D7.positionIndicator Prod.fst p)
      ((D7.applyKernel S (m.fullMat J d P V t ξ))^[2*R] (D7.positionIndicator Prod.fst p))
    · unfold fullEnergy
      dsimp only
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun p _ =>
        (D7.even_position_pair_energy S _ _ Prod.fst R hsym p).symm
    · rw [fullMat,PhysicalWalk.sum_matrix hup]
      exact PhysicalPath.sum_physical Q hroot hb V d t ξ

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
open Finset Set
open scoped BigOperators
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V2.Count
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

private theorem eNeg (x : ℝ) : e (-x) = star (e x) := by
  rw [← zero_sub x,e_sub]
  simp [e,Complex.star_def]

private theorem edgeModAngle_reverse (γ : (DetOneRows (ZMod q))) (G H : ℕ) (z z' : Point) :
    edgeModAngle γ H G z' z = -edgeModAngle γ G H z z' := by
  unfold edgeModAngle
  ring

theorem markbox_modelMat_star (m : MarkBox K) {d : ℕ}
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ)
    (γ : (DetOneRows (ZMod q))) (u v : (D5.PhysicalState K J)) :
    modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ u v =
      star (modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ v u) := by
  unfold modelMat Slots.matrix
  rw [star_sum]
  change (∑ k ∈ m.fullChoices J d P u v, modelEdgeValue ν d β U V s t ρ a ξ γ u v k) =
    ∑ k ∈ m.fullChoices J d P v u, star (modelEdgeValue ν d β U V s t ρ a ξ γ v u k)
  refine Finset.sum_bij' (fun k _ => back u k) (fun k _ => back v k)
    (fun k hk => (m.flip_full hP hk).1) (fun k hk => (m.flip_full hP hk).1)
    (fun k hk => (m.flip_full hP hk).2.1) (fun k hk => (m.flip_full hP hk).2.1) ?_
  intro k hk
  let e' := decodeSlot (u,v,k)
  let f' := decodeSlot (v,u,back u k)
  let pf := fun x : ℕ => ((slotPrefactor ν ((d:ℝ)/x) J : ℝ):ℂ)
  have hflip : f'=e'.reverse := (m.flip_full hP hk).2.2
  have hedge : f'.edgeWeight (realPlaced U V s t ρ v.1) (realPlaced U V s t ρ u.1) β pf ξ e =
      star (e'.edgeWeight (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β pf ξ e) := by
    rw [hflip]
    exact SlotOp.edgeWeight_reverse _ _ _ _ _ _ _ (fun _ => Complex.conj_ofReal _) eNeg
  have hmod : modularChar a (edgeModAngle γ f'.srcProd f'.dstProd v.1 u.1) =
      star (modularChar a (edgeModAngle γ e'.srcProd e'.dstProd u.1 v.1)) := by
    rw [hflip,SlotOp.srcProd_reverse,SlotOp.dstProd_reverse,edgeModAngle_reverse,modularChar_neg]
  change e'.edgeWeight (realPlaced U V s t ρ u.1) (realPlaced U V s t ρ v.1) β pf ξ e *
      modularChar a (edgeModAngle γ e'.srcProd e'.dstProd u.1 v.1) =
    star (f'.edgeWeight (realPlaced U V s t ρ v.1) (realPlaced U V s t ρ u.1) β pf ξ e *
      modularChar a (edgeModAngle γ f'.srcProd f'.dstProd v.1 u.1))
  rw [hedge,hmod,← star_mul',star_star]

theorem markbox_modelMoment_even_energy (m : MarkBox K) {d : ℕ}
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (R H : ℕ)
    (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (draw : Draw P)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    modelMoment (2*R) H m.bands m.markGate (padGate d) gate draw ν d β U V s t ρ a ξ γ =
      (D7.energy (modelStates H (gate s t ρ) draw) (fun _ => statePrefactor ν J)
        ((D7.applyKernel (modelStates H (gate s t ρ) draw)
          (modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ))^[R]
          (D7.positionIndicator Prod.fst (1,0))) : ℂ) := by
  let S := modelStates H (gate s t ρ) draw
  let A := modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ
  have hAdj := D7.constant_weight_balanced S A (statePrefactor ν J)
    (fun u _ v _ => markbox_modelMat_star m hP ν β U V s t ρ a ξ γ u v)
  exact D7.even_position_pair_energy S A (fun _ => statePrefactor ν J) Prod.fst R hAdj (1,0)

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P : ℕ}

def stateTags (u : (D5.PhysicalState K J)) (P : ℕ) : Finset (PrimeTag P) :=
  Finset.univ.filter fun p => ∃ i j, u.2 i j = tagValue p

def distinctLists (m : MarkBox K) (J : ℕ) : Finset (Fin K → Fin (J+1) → ℕ) :=
  (allPads m.s (J+1)).filter (slotListOK m.bands)

theorem lineHit_probability (u : (D5.PhysicalState K J)) :
    (∑ draw : Draw P, if lineHit draw u then lineDrawMass (tagSize (P:=P)) else 0) =
      ∏ p ∈ stateTags u P, (tagSize p:ℝ)⁻¹ := by
  have h := common_line_probability (tagSize (P:=P)) (fun _ => Nat.succ_pos _)
    (stateTags u P) (fun p => tagLine p u.1)
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  have he : lineHit a u ↔ ∀ p ∈ stateTags u P, a p = tagLine p u.1 := by
    simp only [lineHit,stateTags,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases ha : lineHit a u
  · rw [ite_eq_left ha,ite_eq_left (he.mp ha)]
  · rw [ite_eq_right ha,ite_eq_right (fun hp => ha (he.mpr hp))]

theorem stateTags_mass_as_slots (m : MarkBox K) (hD : m.disjoint)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P) (u : (D5.PhysicalState K J)) (hL : slotListOK m.bands u.2) :
    (∏ p ∈ stateTags u P, (tagSize p:ℝ)⁻¹) =
      ∏ j : ((Fin K × Fin (J+1))), ((u.2 j.1 j.2:ℝ)+1)⁻¹ := by
  let f (j : ((Fin K × Fin (J+1)))) : PrimeTag P :=
    tagOf (u.2 j.1 j.2) (hP _ _ ((hL j.1).2 j.2)) (m.hp _ _ ((hL j.1).2 j.2))
  symm
  refine Finset.prod_bij (fun j _ => f j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.1,j.2,rfl⟩
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    have he' : u.2 i j = u.2 i' j' := congrArg tagValue he
    have hi : i = i' := hD _ _ _ ((hL i).2 j) (he'.symm ▸ (hL i').2 j')
    subst i'
    exact Prod.ext rfl ((hL i).1 he')
  · intro p hp
    obtain ⟨i,j,he⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨(i,j),Finset.mem_univ _,tagValue_inj he⟩
  · intro j _
    simp only [tagSize,Nat.cast_succ]
    rfl

private theorem support_initial_mass_formula (ν : Fin K → ℝ) (u : (D5.PhysicalState K J)) :
    statePrefactor ν J * (∏ j : ((Fin K × Fin (J+1))), ((u.2 j.1 j.2:ℝ)+1)⁻¹) =
      ∏ j : ((Fin K × Fin (J+1))), (((u.2 j.1 j.2:ℝ)+1)*ν j.1)⁻¹ := by
  unfold statePrefactor
  simp only [mul_inv_rev,Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type (fun j : ((Fin K × Fin (J+1))) => (ν j.1)⁻¹)]
  simp [Finset.prod_const,Finset.card_univ]

set_option maxHeartbeats 4000000 in


theorem markbox_initial_energy_average_le_one (m : MarkBox K)
    (hD : m.disjoint) (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (ν : Fin K → ℝ) (hν : ∀ i, 0 < ν i)
    (hNorm : ∀ i, ∑ p ∈ m.s i, ((p:ℝ)*ν i)⁻¹=1)
    (R : ℕ) (gate : ℝ → ℝ → ℝ → (D5.PhysicalState K J) → Prop) (s t ρ : ℝ) :
    (∑ draw : Draw P, lineDrawMass (tagSize (P:=P)) *
        D7.energy (modelStates R (supportedGate m.bands gate s t ρ) draw)
          (fun _ => statePrefactor ν J) (D7.positionIndicator Prod.fst (1,0))) ≤ 1 := by
  classical
  let L := distinctLists m J
  let u (a : ((Fin K → Fin (J+1) → ℕ))) : (D5.PhysicalState K J) := ((1,0),a)
  let M := statePrefactor ν J
  let μ := lineDrawMass (tagSize (P:=P))
  have hM : 0 ≤ M := weight_nonneg J (fun i => (hν i).le)
  have hμ : 0 ≤ μ := by unfold μ lineDrawMass; positivity
  have hOnce (draw : Draw P) :
      D7.energy (modelStates R (supportedGate m.bands gate s t ρ) draw)
          (fun _ => statePrefactor ν J) (D7.positionIndicator Prod.fst (1,0)) ≤
        ∑ a ∈ L, if lineHit draw (u a) then M else 0 := by
    let S := modelStates R (supportedGate m.bands gate s t ρ) draw
    let S₀ := S.filter (fun z => z.1=(1,0))
    have he : D7.energy S (fun _ => M) (D7.positionIndicator Prod.fst (1,0)) =
        ∑ z ∈ S₀, M := by
      unfold D7.energy S₀
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z.1=(1,0) <;> simp [D7.positionIndicator,h]
    rw [he]
    let T := S₀.image Prod.snd
    have hi : Set.InjOn (Prod.snd : (D5.PhysicalState K J) → ((Fin K → Fin (J+1) → ℕ))) (S₀ : Set (D5.PhysicalState K J)) :=
      fun x hx y hy he => Prod.ext
        (((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm) he
    have hT : T ⊆ L := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      have hm := (mem_modelStates _ _ _ _).mp (Finset.mem_filter.mp hz).1
      have hLists := hm.2.2.1.2
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Fintype.mem_piFinset.mpr ((hLists i).2),hLists⟩
    have hF : ∀ a ∈ T, lineHit draw (u a) := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hz
      have hz' : u z.2 = z := Prod.ext hp.symm rfl
      rw [hz']
      exact ((mem_modelStates _ _ _ _).mp hs).2.2.2
    calc
      _ = ∑ a ∈ T, M := (Finset.sum_image hi).symm
      _ = ∑ a ∈ T, if lineHit draw (u a) then M else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [ite_eq_left (hF a ha)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT fun a _ _ => by split <;> positivity
  calc
    _ ≤ ∑ draw : Draw P, μ*(∑ a ∈ L, if lineHit draw (u a) then M else 0) :=
      Finset.sum_le_sum fun draw _ => mul_le_mul_of_nonneg_left (hOnce draw) hμ
    _ = ∑ a ∈ L, M*(∑ draw : Draw P, if lineHit draw (u a) then μ else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro draw _
      by_cases h : lineHit draw (u a) <;> simp [h,mul_comm]
    _ = ∑ a ∈ L, ∏ j : ((Fin K × Fin (J+1))), (((a j.1 j.2:ℝ)+1)*ν j.1)⁻¹ := by
      apply Finset.sum_congr rfl
      intro a ha
      have hL : slotListOK m.bands (u a).2 := (Finset.mem_filter.mp ha).2
      rw [lineHit_probability,stateTags_mass_as_slots m hD hP _ hL]
      exact support_initial_mass_formula ν (u a)
    _ ≤ 1 := by
      let Y := L.image (fun (a : ((Fin K → Fin (J+1) → ℕ))) (j : ((Fin K × Fin (J+1)))) => a j.1 j.2)
      have hY : Y ⊆ Fintype.piFinset (fun j : ((Fin K × Fin (J+1))) => m.s j.1) := by
        intro A hA
        obtain ⟨a,hLA,rfl⟩ := Finset.mem_image.mp hA
        apply Fintype.mem_piFinset.mpr
        intro j
        have hList : slotListOK m.bands a := (Finset.mem_filter.mp hLA).2
        exact (hList j.1).2 j.2
      have hI : Set.InjOn (fun a : ((Fin K → Fin (J+1) → ℕ)) => fun j : ((Fin K × Fin (J+1))) => a j.1 j.2) (L : Set ((Fin K → Fin (J+1) → ℕ))) := by
        intro a ha b hb he
        funext i j
        exact congrFun he (i,j)
      have h := root_label_mass_le_one (fun j : ((Fin K × Fin (J+1))) => m.s j.1) (fun j : ((Fin K × Fin (J+1))) => ν j.1)
        (fun j => hν j.1) (fun j p hp => m.positive _ _ hp)
        (fun j => hNorm j.1) Y hY
      rwa [Finset.sum_image hI] at h

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K J P q : ℕ} [NeZero q]

theorem fullChoices_released_card_le (m : MarkBox K) {d : ℕ} {u v : (D5.PhysicalState K J)}
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v) :
    (stateTags v P \ stateTags u P).card ≤ K := by
  let C := stateTags v P \ stateTags u P
  have hU := PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate (padGate d) u v k hk
  have hsub : C.image tagValue ⊆ Finset.univ.image (fun i : Fin K => (k i).2) := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨i,j,hvij⟩ := (Finset.mem_filter.mp hv).2
    have hj := congrFun (hU i) j
    rw [Function.update_apply] at hj
    by_cases he : j=(k i).1
    · rw [ite_eq_left he] at hj
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hj.symm.trans hvij⟩
    · rw [ite_eq_right he] at hj
      exact (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,j,hj.symm.trans hvij⟩)).elim
  calc
    _ = (C.image tagValue).card := (Finset.card_image_of_injective C tagValue_inj).symm
    _ ≤ (Finset.univ.image (fun i : Fin K => (k i).2)).card := Finset.card_le_card hsub
    _ ≤ _ := by simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=(Finset.univ:Finset (Fin K))) (f:=fun i => (k i).2))

abbrev RegisterState (K J P : ℕ) := D5.PhysicalState K J × Finset (PrimeTag P) × Draw P

def registerRank (x : (RegisterState K J P)) : ℕ := x.2.1.card

def stateMask (u : (D5.PhysicalState K J)) (E : Finset (PrimeTag P)) : Matrix (Draw P) (Draw P) ℂ :=
  tensorMatrix (maskFactor tagSize (stateTags u P) (fun p => tagLine p u.1) E)

theorem stateMask_zero_of_held {u : (D5.PhysicalState K J)} {E : Finset (PrimeTag P)} {p : PrimeTag P}
    (hp : p ∈ stateTags u P) (hE : p ∈ E) : stateMask u E = 0 := by
  unfold stateMask
  apply tensorMatrix_zero_of_factor_zero _ p
  simp only [maskFactor,hE,ite_true,nonconstFactor,hp]



def registeredKernel (m : MarkBox K) (d : ℕ)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (x y : (RegisterState K J P)) : ℂ :=
  modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ x.1 y.1 *
    (stateMask x.1 x.2.1 * stateMask y.1 y.2.1) x.2.2 y.2.2

set_option maxHeartbeats 2500000 in
theorem registeredKernel_rank_le (m : MarkBox K) (d : ℕ)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    {x y : (RegisterState K J P)} (hnt : registeredKernel m d ν β U V s t ρ a ξ γ x y ≠ 0) :
    registerRank x ≤ registerRank y+K := by
  have ha : modelMat (J:=J) m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ x.1 y.1 ≠ 0 := by
    intro h
    apply hnt
    unfold registeredKernel
    rw [h,zero_mul]
  have hb : stateMask x.1 x.2.1 * stateMask y.1 y.2.1 ≠ 0 := by
    intro h
    apply hnt
    unfold registeredKernel
    rw [h]
    simp
  have hk : ∃ k, k ∈ m.fullChoices J d P x.1 y.1 := by
    by_contra! hn
    apply ha
    exact Finset.sum_eq_zero fun k hk => (hn k hk).elim
  obtain ⟨k,hk⟩ := hk
  have hrelease := fullChoices_released_card_le m hk
  have hx : Disjoint (stateTags x.1 P) x.2.1 := by
    apply Finset.disjoint_left.mpr
    intro p hp hE
    exact hb (by rw [stateMask_zero_of_held hp hE,zero_mul])
  exact mask_transition_rank_bound tagSize (fun _ => Nat.succ_pos _)
    (stateTags x.1 P) (stateTags y.1 P) x.2.1 y.2.1 (fun p => tagLine p x.1.1)
    (fun p => tagLine p y.1.1) hx K hrelease hb

theorem registeredKernel_boundedRise (m : MarkBox K) (d : ℕ)
    (ν : Fin K → ℝ) (β U V s t ρ : ℝ) (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (S : Finset (RegisterState K J P)) :
    V3.boundedRise S registerRank (registeredKernel m d ν β U V s t ρ a ξ γ) K :=
  fun _ _ _ _ h => registeredKernel_rank_le m d ν β U V s t ρ a ξ γ h

def registeredInitial (x : (RegisterState K J P)) : ℂ :=
  if x.1.1=(1,0) then
    ∑ z : Draw P, stateMask x.1 x.2.1 x.2.2 z *
      tensorVector (endpointFactor tagSize (stateTags x.1 P) (fun p => tagLine p x.1.1)) z
  else 0

theorem registeredInitial_rank_zero (S : Finset (RegisterState K J P)) :
    V3.below S registerRank registeredInitial 0 := by
  intro x hx hR
  have hE : x.2.1.Nonempty := Finset.card_pos.mp hR
  unfold registeredInitial
  split
  · exact endpoint_nonconstant_mask_zero tagSize (fun _ => Nat.succ_pos _)
      (stateTags x.1 P) x.2.1 (fun p => tagLine p x.1.1) hE x.2.2
  · rfl

end SmoothPred.V2.Intrinsic
end

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


def Hit (a : Draw P) (p : ℕ) (v : Point) : Prop :=
  ∃ r : PrimeTag P, tagValue r = p ∧ a r = tagLine r v

theorem hit_cross {a : Draw P} {p : ℕ} {u v : Point}
    (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2)
    (h1 : Hit a p u) (h2 : Hit a p v) : (det u v : ZMod p) = 0 := by
  obtain ⟨r,rfl,h1⟩ := h1
  obtain ⟨r',hr',h2⟩ := h2
  have he := tagValue_inj hr'
  subst r'
  have hs := (tagLine_eq_iff r hu hv).mp (h1.symm.trans h2)
  simpa only [det,crossV,mul_comm v.1 u.2] using hs

def Realizes (a : Draw P) (z : Point) (p : ℕ) (r : Point) :=
  IsCoprime r.1 r.2 ∧ Hit a p r ∧ (det z r : ZMod p) ≠ 0

def refPoint (a : Draw P) (z : Point) (p : ℕ) : Point :=
  if he : ∃ r, Realizes a z p r then Classical.choose he else (0,0)

def recordedLine (a : Draw P) (z w : Point) (p : ℕ) : ZMod p × ZMod p :=
  (det (refPoint a z p) w,det z (refPoint a z p))

theorem hit_coordinates {a : Draw P} {p : ℕ} (hp : p.Prime) {z w v : Point}
    (hv : IsCoprime v.1 v.2) (hh : Hit a p v) (hj : (det z v:ZMod p) ≠ 0) :
    ∃ c : ZMod p, (det v w : ZMod p) = c*(recordedLine a z w p).1 ∧
      (det z v : ZMod p) = c*(recordedLine a z w p).2 := by
  let : Fact p.Prime := ⟨hp⟩
  let r := refPoint a z p
  have hr : Realizes a z p r := by
    have he : ∃ r, Realizes a z p r := ⟨v,hv,hh,hj⟩
    unfold r refPoint
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  have hx := hit_cross hv hr.1 hh hr.2.1
  have hdet : det v w * det z r - det z v * det r w = det z w * det v r := by
    unfold det; ring
  have hz := congrArg (fun x : ℤ => (x:ZMod p)) hdet
  simp only [Int.cast_sub,Int.cast_mul,hx,mul_zero,sub_eq_zero] at hz
  have hne : (det z r:ZMod p) ≠ 0 := hr.2.2
  refine ⟨(det z v:ZMod p)/(det z r:ZMod p),?_,(div_mul_cancel₀ _ hne).symm⟩
  change (det v w : ZMod p) = _ * (det r w:ZMod p)
  rw [div_mul_eq_mul_div,eq_div_iff hne]
  exact hz

theorem actual_near {a : Draw P} {p G code : ℕ} {z w v : Point} {s t : ℝ}
    (hp : p.Prime) (hG : ¬ p ∣ G) (hprim : det z w = 1)
    (hv : IsCoprime v.1 v.2) (hh : Hit a p v)
    (hd : det z v = (G:ℤ) - (p:ℤ)*code)
    (h0 : 0 ≤ rootCoord s t v) (h16 : rootCoord s t v ≤ 16) :
    Nonempty (NearWitness p G code (rootCoord s t z) (rootCoord s t w) (recordedLine a z w p)) := by
  have hj : (det z v:ZMod p) ≠ 0 := by
    rw [hd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,sub_zero]
    exact fun hz => hG ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  refine ⟨⟨det v w,det z v,rootCoord s t v,hd,hit_coordinates hp hv hh hj,h0,h16,?_⟩⟩
  conv_lhs => rw [line_coord z w v (det z v) hprim rfl]
  simp only [rootCoord,Int.cast_add,Int.cast_mul]
  ring


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Filter Real SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

def exactIndices (m : MarkBox K) (J d n P : ℕ) (good : PhysicalState K J → Prop)
    (T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)) : Prop :=
  ∀ y, y ∈ T ↔
    canonical (PhysicalPath.startOf y.2.1 y.2.2) (PhysicalPath.complementOf y.2.1 y.2.2) ∧
    PhysicalPath.fromIndex y ∈ PhysicalWalk.paths (m.trimmed J d good) (m.fullChoices J d P) n

theorem exactIndices_unique (m : MarkBox K) {J d n P : ℕ} {good : PhysicalState K J → Prop}
    {T T' : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}
    (h : m.exactIndices J d n P good T) (h' : m.exactIndices J d n P good T') :
    T = T' := Finset.ext fun y => (h y).trans (h' y).symm

def zeroSum {n W P : ℕ} (T : Finset (PhysicalPath.Index n W K (J+1) P))
    (V : Fin K → ℝ) (d α : ℝ) (ξ : ℕ → ℂ) :=
  ∑ c ∈ (PhysicalPath.codes T).filter (fun c => ¬ NZ c),
    (PhysicalPath.rootBox T c).physical c V d α ξ

set_option maxHeartbeats 800000 in
theorem eventually_physical_nonzero {θ δ E C : ℝ}
    (hθ : 0 < θ) (ht : θ < 1) (hδ : 0 < δ)
    (he : 0 ≤ E) (hc : 0 ≤ C) (A : ℝ) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (a : ℤ) (r : ℕ),
      0 < d → m.disjoint → (∀ i p, p ∈ m.s i → p ≤ P) →
      exp (δ*L) ≤ m.U d → exp (L^(9*θ/10)/2)*(m.U d:ℝ) ≤ m.height →
      exp (L-A) ≤ (m.U d:ℝ)*m.height → m.height ≤ exp (2*L) →
      exp (L^θ) ≤ (r:ℝ) → (r:ℝ) ≤ exp (L-L^θ) →
      IsCoprime (r:ℤ) a → |α - (a:ℝ)/r| ≤ 1/(r:ℝ)^2 →
      (m.H d:ℝ) ≤ exp (C*L^(21*θ/100)) → (P:ℝ) ≤ exp (L^(θ/5)) →
      ∀ (V : Fin K → ℝ) (ξ : ℕ → ℂ) (good : PhysicalState K (marks θ L) → Prop),
      (∀ i, 0 < V i) → (∏ i, (V i)⁻¹) ≤ exp C →
      (∀ n, ‖ξ n‖ ≤ 1) → (∀ k u, good (PhysicalWalk.shearState k u) ↔ good u) →
      ∃ T : Finset (PhysicalPath.Index (d6PathLength θ L)
        (coordRadius (d6PathLength θ L) (m.H d)) K (marks θ L+1) P),
        m.exactIndices (marks θ L) d (d6PathLength θ L) P good T ∧
        ‖(((m.fullEnergy (marks θ L) d P ⌈L^(θ/2)/2⌉₊ V α ξ good:ℝ):ℂ) -
          zeroSum T V d α ξ) / (((m.U d:ℝ)*m.height:ℝ):ℂ)‖ ≤
          exp (-(E*d6PathLength θ L*log L)) := by
  filter_upwards [eventually_physical_family hθ ht hδ he hc A K] with L hf
  intro m d P α a r hd hdis hP hu hv huv hv' hr hr' hcop herr hH hP' V ξ good hV hR hξ hgood
  obtain ⟨T,hT,hg,hb,hs⟩ := m.fullEnergy_split hd hP (marks θ L) ⌈L^(θ/2)/2⌉₊ V α ξ good hgood
  refine ⟨T,hT,?_⟩
  unfold d6PathLength
  let I := (PhysicalPath.codes T).filter NZ
  have hdis' : ∀ i j x, x ∈ m.bands i → x ∈ m.bands j → i=j := hdis
  have hvalid : ∀ c ∈ I, ∀ j, (codeOp c j).Valid m.bands :=
    fun c hc' j => (hg c (mem_filter.mp hc').1 j).1
  have hshare : ∀ c ∈ I, ∀ j, (d:ℝ) ≤ ((codeOp c j).sharedProd:ℝ) :=
    fun c hc' j => Nat.cast_le.mpr (hg c (mem_filter.mp hc').1 j).2.2.2.1
  have hn := hf (m.U d) m.height α a r hu hv huv hv' hr hr' hcop herr
    (m.H d) d P V ξ m.bands (Nat.cast_nonneg _) hH hP' (Nat.cast_pos.mpr hd)
    hV hR hξ hdis' I (PhysicalPath.rootBox T) hb hvalid hshare
  have hs₁ : (m.fullEnergy (marks θ L) d P ⌈L^(θ/2)/2⌉₊ V α ξ good:ℂ) =
      (∑ c ∈ I, (PhysicalPath.rootBox T c).physical c V d α ξ) + zeroSum T V d α ξ := hs
  rw [hs₁]
  simp only [add_sub_cancel_right]
  exact hn

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

theorem geometry {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.complete J d) :
    (0 ≤ u.1.1 ∧ 0 ≤ u.1.2) ∧ (m.U d ≤ u.1.1.natAbs ∧ u.1.1.natAbs ≤ 16*m.U d) ∧
    ((m.N+1)/2 ≤ u.1.2.natAbs ∧ u.1.2.natAbs ≤ 2*((m.N+1)/2)) ∧
    (∀ i j, u.2 i j ∈ m.s i) ∧ labelProdAt u ∣ u.1.1.natAbs := by
  obtain ⟨⟨⟨w,hw,hx,hl⟩,_⟩,hy,_⟩ := (m.mem_complete u).mp hu
  obtain ⟨hn,hu'⟩ := m.complete_long hu
  have h := m.vertexFacts hw
  have hh : (m.N:ℤ) ≤ 2*u.1.2 := by
    unfold height at hy
    exact_mod_cast (show (m.N:ℝ) ≤ 2*(u.1.2:ℝ) by linarith)
  obtain ⟨n,_,_,_,he⟩ := h.factor
  unfold labelProdAt at he ⊢
  rw [hx,hl]
  exact ⟨⟨h.nonneg.1,hn⟩,h.horiz,⟨by omega,by omega⟩,h.label,n,he⟩

theorem complete_seg_card {d : ℕ} (hd : 0 < d)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.complete J d) (j : ℤ) :
    ((S.image Prod.fst).filter (fun p => m.seg d p = j)).card ≤ m.segBudget d := by
  let T := (S.image Prod.fst).filter (fun p => m.seg d p = j)
  have nn : ∀ p ∈ T, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    exact (m.geometry (hS hu)).1
  have hin : Set.InjOn posNat (↑T) := fun _ hp _ hq he => posNat_inj (nn _ hp) (nn _ hq) he
  change T.card ≤ _
  rw [← card_image_of_injOn hin]
  apply D7.slope_segment_uniform_card (C := 16) (H := m.H d) (m.hU hd)
    (T.image posNat) ((j:ℝ)*m.width d)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp hq).1
    apply Nat.isCoprime_iff_coprime.mp
    change IsCoprime (restore (posNat q)).1 (restore (posNat q)).2
    rw [restore_posNat (nn _ hq),← he]
    exact ((m.mem_complete u).mp (hS hu)).1.2
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq₀,heq⟩ := mem_filter.mp hq
    obtain ⟨u,hu,he⟩ := mem_image.mp hq₀
    have h := (m.geometry (hS hu)).2.1
    rw [he] at h
    have hδ : 0 < m.width d := div_pos (Nat.cast_pos.mpr (m.hH hd))
      (pow_pos (Nat.cast_pos.mpr (m.hU hd)) _)
    refine ⟨h.1,h.2,?_,?_⟩
    · change (j:ℝ) * m.width d ≤ slope q
      rw [← heq]
      exact (le_div_iff₀ hδ).mp (Int.floor_le _)
    · change slope q ≤ (j:ℝ)*m.width d + m.width d
      rw [← heq,← add_one_mul]
      exact ((div_lt_iff₀ hδ).mp (Int.lt_floor_add_one _)).le

theorem complete_band {d P : ℕ} (hd : 0 < d) {u v : PhysicalState K J}
    (hu : u ∈ m.complete J d) (hv : v ∈ m.complete J d)
    {k : PhysicalChoice K J} (hk : k ∈ m.fullChoices J d P u v) :
    |m.seg d v.1 - m.seg d u.1| ≤ 2 := by
  have h₁ := m.geometry hu
  have h₂ := m.geometry hv
  have hdet := (m.fullStep hk).det
  have hi : |crossV u.1 v.1| ≤ (m.H d:ℤ) := by exact_mod_cast hdet
  refine D7.determinant_band_implies_segment_band (C := 1) (m.hU hd) (m.hH hd)
    (posNat u.1) (posNat v.1) h₁.2.1.1 h₂.2.1.1 ?_
  change |crossV (restore (posNat u.1)) (restore (posNat v.1))| ≤ ((1:ℕ):ℤ) * m.H d
  rw [restore_posNat h₁.1,restore_posNat h₂.1,Nat.cast_one,one_mul]
  exact hi

def energyBudget (d : ℕ) : ℝ :=
  2 * (16:ℝ) * (m.U d:ℝ) * (((m.N+1)/2 : ℕ):ℝ) * Real.log (m.N+1 : ℝ)^2

theorem complete_energy {d : ℕ} (hd : 0 < d)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (S : Finset (PhysicalState K J)) (hS : S ⊆ m.complete J d) :
    D7.energy S (fun _ => statePrefactor V J) (m.onStates J d a b) ≤ m.energyBudget d := by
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
    (m.listSum_le J V hV hn) (fun _ p => ‖m.endpoint J d a b (restore p)‖)
    (Real.log_nonneg (show 1 ≤ (m.N:ℝ)+1 by simp))
    (fun _ _ p _ => ⟨norm_nonneg _,m.endpoint_bound a b ha hb _⟩)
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

theorem complete_pair_trace {d P R : ℕ} (hd : 0 < d) (hR : 2 ≤ R)
    (hP : ∀ i p, p ∈ m.s i → p ≤ P)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (t : ℝ) (a b ξ : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (good : PhysicalState K J → Prop) :
    ‖m.fullPair J d P V t a b ξ (m.trimmed J d good)‖ ^ 2 ≤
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
    (m.endpoint J d a b) 5 R hR hover
    (Real.log (m.N+1:ℝ)) (m.segBudget d) (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    (fun p _ => m.endpoint_bound a b ha hb p)
    (fun j _ => Nat.cast_le.mpr (m.complete_seg_card hd S hS j))
  dsimp only at ht
  rw [Nat.cast_ofNat] at ht
  have he := m.complete_energy hd V hV hn a b ha hb S hS
  have he₀ := D7.energy_nonneg S (fun _ => statePrefactor V J) (m.onStates J d a b)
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
