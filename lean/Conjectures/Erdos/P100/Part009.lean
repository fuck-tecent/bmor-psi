import Conjectures.Erdos.P100.Part008

namespace Diameter100.Klein
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RegularIncidence (C : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ S : Finset Label, S.card ≤ m^2 → Regular S m →
    (∑ f ∈ motionList S false 2, (carried S false f).card) ≤ C*m^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_union {R B : Finset Label} {j k : ℕ} (hR : Regular R j) (hB : Regular B k) :
    Regular (R ∪ B) (j+k) := by
  classical
  constructor
  · intro f
    have he : carried (R ∪ B) true f = carried R true f ∪ carried B true f := by
      ext t
      simp only [mem_carried,Finset.mem_union]
      tauto
    rw [he]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (hR.1 f) (hB.1 f))
  intro W hw T hT hin
  have hh (A : Finset Label) : ∀ r ∈ T ∩ A, point r ∈ W := fun r hr => hin r (Finset.mem_inter.mp hr).1
  have he : T = (T∩R) ∪ (T∩B) := by
    ext r
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · intro hr
      rcases Finset.mem_union.mp (hT hr) with h | h
      · exact Or.inl ⟨hr,h⟩
      exact Or.inr ⟨hr,h⟩
    tauto
  rw [he]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add
    (hR.2 W hw _ Finset.inter_subset_right (hh R)) (hB.2 W hw _ Finset.inter_subset_right (hh B)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem RegularIncidence.balanced {C : ℕ} (h : RegularIncidence C) : Balanced (8*C) := by
  intro m hm R B V hr hb hR hB hv
  have hs : (R∪B).card ≤ (m+m)^2 := (Finset.card_union_le ..).trans
    ((Nat.add_le_add hr hb).trans (by nlinarith only [sq_nonneg (m:ℤ)]))
  have he : mass B V R = ∑ b ∈ B, (V b).card := Finset.sum_congr rfl
    (fun b hb => congrArg Finset.card (Finset.inter_eq_left.mpr (hv.sub b hb)))
  rw [he]
  exact (selected_incidence hv).trans ((h (m+m) (by omega) _ hs (regular_union hR hB)).trans_eq (by ring))
end Diameter100.Klein
namespace Diameter100.CellDegree
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Covers (U : Finset Link) (T : Finset Label) (J : Finset (Label × Circle)) : Prop :=
  ∀ e ∈ U, e.1 ∈ T → e.2 ∈ T → ∃ a, Touch e a ∧ (a,proper e.1 e.2) ∈ J
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covers_all (U : Finset Link) (T : Finset Label) (hm : ∀ e ∈ U, Match e.1 e.2) :
    ∃ J, Covers U T J ∧ J.card ≤ ∑ f ∈ motionList T false 2, (carried T false f).card := by
  classical
  let I := motionList T false 2
  let J := I.biUnion fun f => (carried T false f).image (fun r => (r,f.1))
  refine ⟨J,?_,Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun f _ => Finset.card_image_le))⟩
  intro e he h₁ h₂
  have h := hm e he
  let f := motion false e.1 e.2
  obtain ⟨ha,hb⟩ := h.carried_by false
  have hf : e.1 ∈ carried T false f := mem_carried.mpr ⟨h₁,ha⟩
  have hh : 2 ≤ (carried T false f).card := Finset.one_lt_card.mpr
    ⟨_,hf,_,mem_carried.mpr ⟨h₂,hb⟩,h.ne⟩
  have hi : f ∈ I := (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr (by exact_mod_cast hh)
  exact ⟨e.1,Or.inl rfl,Finset.mem_biUnion.mpr ⟨f,hi,Finset.mem_image.mpr ⟨_,hf,rfl⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cost (U : Finset Link) (T : Finset Label) : ℕ := by
  classical
  exact Nat.find (p:=fun n => ∃ J, Covers U T J ∧ J.card ≤ n)
    (show ∃ n, ∃ J, Covers U T J ∧ J.card ≤ n from
      ⟨_,U.image (fun e => (e.1,proper e.1 e.2)),fun e he _ _ =>
        ⟨_,Or.inl rfl,Finset.mem_image_of_mem _ he⟩,le_rfl⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_spec (U : Finset Link) (T : Finset Label) :
    ∃ J, Covers U T J ∧ J.card ≤ cost U T := by
  classical unfold cost; exact Nat.find_spec (p:=fun n => ∃ J, Covers U T J ∧ J.card ≤ n) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_le (U : Finset Link) (T : Finset Label) {J : Finset (Label × Circle)}
    (h : Covers U T J) : cost U T ≤ J.card := by
  classical unfold cost; exact Nat.find_min' _ ⟨J,h,le_rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_remove (U : Finset Link) (T D : Finset Label) (J : Finset (Label × Circle))
    (h : ∀ e ∈ U, e.1 ∈ T → e.2 ∈ T → (e.1 ∈ D ∨ e.2 ∈ D) →
      ∃ a, Touch e a ∧ (a,proper e.1 e.2) ∈ J) : cost U T ≤ cost U (T\D)+J.card := by
  classical
  obtain ⟨Q,hQ,hn⟩ := cost_spec U (T\D)
  apply (cost_le U T (J:=Q∪J) ?_).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right hn _))
  intro e he h₁ h₂
  by_cases hh : e.1 ∈ D ∨ e.2 ∈ D
  · obtain ⟨a,ha,hm⟩ := h e he h₁ h₂ hh
    exact ⟨a,ha,Finset.mem_union_right _ hm⟩
  push Not at hh
  obtain ⟨a,ha,hm⟩ := hQ e he (Finset.mem_sdiff.mpr ⟨h₁,hh.1⟩) (Finset.mem_sdiff.mpr ⟨h₂,hh.2⟩)
  exact ⟨a,ha,Finset.mem_union_left _ hm⟩
end Diameter100.CellDegree
namespace Diameter100.CellDegree
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Adj (U : Finset Link) (b r : Label) : Prop := (b,r) ∈ U ∨ (r,b) ∈ U
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Adj.matches {U : Finset Link} (hm : ∀ e ∈ U, Match e.1 e.2) {b r : Label}
    (h : Adj U b r) : Match b r := by
  rcases h with h | h
  · exact hm _ h
  exact (hm _ h).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def partners (U : Finset Link) (D : Finset Label) (b : Label) : Finset Label := by
  classical exact D.filter (Adj U b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def phases (U : Finset Link) (D : Finset Label) (b : Label) : Finset Circle :=
  (partners U D b).image (proper b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_phases (U : Finset Link) (T D : Finset Label) (hm : ∀ e ∈ U, Match e.1 e.2) :
    cost U T ≤ cost U (T\D) + ∑ b ∈ T, (phases U D b).card := by
  classical
  let J := T.biUnion fun b => (phases U D b).image (Prod.mk b)
  have hj : J.card ≤ ∑ b ∈ T, (phases U D b).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
  apply (cost_remove U T D J ?_).trans (Nat.add_le_add_left hj _)
  intro e he h₁ h₂ hd
  rcases hd with hd | hd
  · refine ⟨e.2,Or.inr rfl,Finset.mem_biUnion.mpr ⟨e.2,h₂,?_⟩⟩
    have hh : proper e.2 e.1 ∈ phases U D e.2 := Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hd,Or.inr he⟩)
    rw [(hm _ he).proper_swap] at hh
    exact Finset.mem_image_of_mem _ hh
  refine ⟨e.1,Or.inl rfl,Finset.mem_biUnion.mpr ⟨e.1,h₁,Finset.mem_image_of_mem _ ?_⟩⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hd,Or.inl he⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ruling_remove (A : Finset Plane) (U : Finset Link) (T D : Finset Label)
    (hm : ∀ e ∈ U, Match e.1 e.2) (hA : T ⊆ A ×ˢ A) {K : ℕ} (hK : Contacts.ConicCap A K)
    {W : Submodule ℝ Klein.Space} (hW : Klein.Ruling W) (hw : ∀ r ∈ D, Klein.point r ∈ W) :
    cost U T ≤ cost U (T\D) + (2*T.card+2*K*D.card) := by
  classical
  let V := partners U D
  have hc (b : Label) (_ : b ∈ T) (r : Label) (hr : r ∈ V b) : Contacts.evaluate r (Contacts.lift b) = 0 :=
    (Contacts.contact_iff ..).mpr (Adj.matches hm (Finset.mem_filter.mp hr).2).2
  have hh := hW.red_cost A T D V hA hw hc hK
  have hcount : (∑ b ∈ T, (phases U D b).card) ≤ Klein.mass T V D := by
    unfold Klein.mass
    apply Finset.sum_le_sum
    intro b _
    rw [Finset.inter_eq_left.mpr (show V b ⊆ D from Finset.filter_subset ..)]
    exact Finset.card_image_le
  exact (cost_phases U T D hm).trans (Nat.add_le_add_left (hcount.trans hh) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outside_phase {g : Motion} {a d b : Label} (ha : Carries true g a) (hd : Carries true g d)
    (hb : ¬Carries true g b) (hma : Match a b) (hmd : Match d b) : proper b a = proper b d := by
  by_cases he : a = d
  · rw [he]
  have hf := Klein.proper_of_two ha hd he hb hma hmd
  obtain ⟨h₁,h₂⟩ := (ha.matches hd he).carried_by false
  exact congrArg (fun f : Motion => f.1) ((hf.motion h₁ hma.ne.symm).trans (hf.motion h₂ hmd.ne.symm).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem plane_remove (U : Finset Link) (S T : Finset Label) (hT : T ⊆ S)
    (hm : ∀ e ∈ U, Match e.1 e.2) {H : ℕ}
    (hcap : ∀ e ∈ U, (carried S true (motion true e.1 e.2)).card ≤ H) (g : Motion) :
    let D := carried T true g
    cost U T ≤ cost U (T\D) + (T.card+H*D.card) := by
  classical
  let D := carried T true g
  have hd : D ⊆ T := fun _ hh => (mem_carried.mp hh).1
  have outside (b : Label) (hb : b ∈ T\D) : (phases U D b).card ≤ 1 := by
    have hbc : ¬ Carries true g b := fun hh => (Finset.mem_sdiff.mp hb).2 (mem_carried.mpr ⟨(Finset.mem_sdiff.mp hb).1,hh⟩)
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ha,hm₁⟩ := Finset.mem_filter.mp ha
    obtain ⟨hd,hm₂⟩ := Finset.mem_filter.mp hd
    exact outside_phase (mem_carried.mp ha).2 (mem_carried.mp hd).2 hbc (hm₁.matches hm).symm (hm₂.matches hm).symm
  have inside (b : Label) (hb : b ∈ D) : (phases U D b).card ≤ H := by
    rcases (partners U D b).eq_empty_or_nonempty with hh | ⟨a,ha⟩
    · simp [phases,hh]
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    have hbc := (mem_carried.mp hb).2
    have hac := (mem_carried.mp ha).2
    have hsize : D.card ≤ H := by
      have hsub := Finset.card_le_card (carried_mono hT true g)
      rcases he with he | he
      · have hx := hcap _ he
        rw [hbc.motion hac (hm _ he).ne] at hx
        exact hsub.trans hx
      have hx := hcap _ he
      rw [hac.motion hbc (hm _ he).ne] at hx
      exact hsub.trans hx
    exact Finset.card_image_le.trans ((Finset.card_le_card (show partners U D b ⊆ D from Finset.filter_subset ..)).trans hsize)
  have hout : (∑ b ∈ T\D, (phases U D b).card) ≤ (T\D).card := by
    simpa using Finset.sum_le_sum outside
  have hin : (∑ b ∈ D, (phases U D b).card) ≤ D.card*H := by
    simpa using Finset.sum_le_sum inside
  have hsum := Finset.sum_sdiff hd (f:=fun b => (phases U D b).card)
  have hcard := Finset.card_le_card (show T\D ⊆ T from Finset.sdiff_subset)
  apply (cost_phases U T D hm).trans (Nat.add_le_add_left _ _)
  rw [← hsum,Nat.mul_comm H]
  exact Nat.add_le_add (hout.trans hcard) hin
end Diameter100.CellDegree
namespace Diameter100.CellDegree
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_remainder (A : Finset Plane) (U : Finset Link) (S : Finset Label) (hS : S ⊆ A ×ˢ A)
    (hm : ∀ e ∈ U, Match e.1 e.2) {H K : ℕ} (hK : Contacts.ConicCap A K)
    (hcap : ∀ e ∈ U, (carried S true (motion true e.1 e.2)).card ≤ H) (m : ℕ) :
    ∃ X ⊆ S, Klein.Regular X m ∧ cost U S ≤ cost U X + 2*S.card*(S.card/(m+1)) + (H+2*K)*S.card := by
  classical
  apply Klein.peel (fun T => Klein.Regular T m) (cost U) m (2*S.card) (H+2*K) S
  intro T hT hn
  have hlen := Finset.card_le_card hT
  by_cases hi : ∀ g, (carried T true g).card ≤ m
  · have hn' : ¬ ∀ W, Klein.Ruling W → ∀ D ⊆ T, (∀ r ∈ D, Klein.point r ∈ W) → D.card ≤ m :=
      fun hh => hn ⟨hi,hh⟩
    push Not at hn'
    obtain ⟨W,hw,D,hd,hmem,hh⟩ := hn'
    refine ⟨D,hd,hh,(ruling_remove A U T D hm (hT.trans hS) hK hw hmem).trans ?_⟩
    rw [Nat.add_mul]
    omega
  push Not at hi
  obtain ⟨g,hg⟩ := hi
  let D := carried T true g
  have hd : D ⊆ T := fun _ he => (mem_carried.mp he).1
  refine ⟨D,hd,hg,(plane_remove U S T hT hm hcap g).trans ?_⟩
  change cost U (T\D)+(T.card+H*D.card) ≤ _
  rw [Nat.add_mul]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_bound {C : ℕ} (hC : Klein.RegularIncidence C) (A : Finset Plane)
    (U : Finset Link) (S : Finset Label) (hS : S ⊆ A ×ˢ A)
    (hm : ∀ e ∈ U, Match e.1 e.2) {H K : ℕ} (hK : Contacts.ConicCap A K)
    (hcap : ∀ e ∈ U, (carried S true (motion true e.1 e.2)).card ≤ H) :
    cost U S ≤ S.card*((4*C+2)*(Nat.sqrt S.card+1)+H+2*K) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using cost_le U ∅ (J:=∅) (fun e _ h => (Finset.notMem_empty _ h).elim)
  let n := S.card
  let m := Nat.sqrt n+1
  have hn : 0 < n := hne.card_pos
  have hm' : 0 < m := by dsimp [m]; omega
  have hs : 0 < Nat.sqrt n := Nat.sqrt_pos.mpr hn
  have hsq : n ≤ m^2 := by simpa only [m,pow_two] using (Nat.lt_succ_sqrt n).le
  have hd : n/(m+1) ≤ m := Nat.div_le_of_le_mul (hsq.trans (by rw [pow_two]; nlinarith))
  have hsq' : m^2 ≤ 4*n := calc
    _ ≤ (2*Nat.sqrt n)^2 := Nat.pow_le_pow_left (by dsimp [m]; omega) 2
    _ = 4*Nat.sqrt n^2 := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
  obtain ⟨X,hX,hreg,hcost⟩ := regular_remainder A U S hS hm hK hcap m
  obtain ⟨J,hJ,hcard⟩ := covers_all U X hm
  have hx := (cost_le U X hJ).trans (hcard.trans (hC m hm' X ((Finset.card_le_card hX).trans hsq) hreg))
  have hcube : C*m^3 ≤ C*(4*n)*m := by rw [pow_succ,Nat.mul_assoc C (4*n) m]; exact Nat.mul_le_mul_left C (Nat.mul_le_mul_right m hsq')
  change cost U S ≤ cost U X+2*n*(n/(m+1))+(H+2*K)*n at hcost
  calc
    _ ≤ C*(4*n)*m+2*n*m+(H+2*K)*n := hcost.trans (Nat.add_le_add_right (Nat.add_le_add (hx.trans hcube) (Nat.mul_le_mul_left _ hd)) _)
    _ = _ := by change _ = n*((4*C+2)*m+H+2*K); ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_degree {C : ℕ} (hC : Klein.RegularIncidence C) (A : Finset Plane) (hsep : Separated A)
    (S : Finset Label) (hS : S ⊆ A ×ˢ A) {H K : ℕ} (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    {r : ℝ} (hr : 0 < r) (he : ∀ z, ∀ e ∈ E z, e.1 ∈ S ∧ e.2 ∈ S ∧ r ≤ span e ∧
      (carried S true (motion true e.1 e.2)).card ≤ H) :
    weight E ≤ ((S.card*((4*C+2)*(Nat.sqrt S.card+1)+H+2*K):ℕ):ℝ)*(5/(4*r)) := by
  classical
  let U := (S ×ˢ S).filter fun e => ∃ z, e ∈ E z
  have hs (z : Circle) (e : Link) (h : e ∈ E z) : e ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(he z e h).1,(he z e h).2.1⟩,z,h⟩
  have hb := cost_bound hC A U S hS (fun e he => by
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp he).2
    exact (hE z).matches hsep hz) hK (fun e hu => by
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hu).2
    exact (he z e hz).2.2.2)
  obtain ⟨J,hJ,hc⟩ := cost_spec U S
  apply (incidence_weight hsep E hE J r hr (fun z e h =>
    ⟨(he z e h).2.2.1,hJ e (hs z e h) (he z e h).1 (he z e h).2.1⟩)).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc.trans hb)) (by positivity)
end Diameter100.CellDegree
namespace Diameter100.CellDegree
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem induced {C : ℕ} (hC : Klein.RegularIncidence C) (A : Finset Plane) (hsep : Separated A)
    (S : Finset Label) (hS : S ⊆ A ×ˢ A) {H K : ℕ} (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z)) {a s : ℝ}
    (hs : 0 < s) (ha : 1 ≤ a*s) (hN : (S.card:ℝ) ≤ (a*s)^2)
    (hH : (H:ℝ) ≤ a*s) (hk : (K:ℝ) ≤ a*s)
    (he : ∀ z, ∀ e ∈ E z, e.1 ∈ S ∧ e.2 ∈ S ∧ s/8 ≤ span e ∧
      (carried S true (motion true e.1 e.2)).card ≤ H) :
    weight E ≤ (10*(8*(C:ℝ)+7))*a*S.card := by
  have h := graph_degree hC A hsep S hS hK E hE (show 0 < s/8 by positivity) he
  push_cast at h
  have hsq : ((Nat.sqrt S.card:ℕ):ℝ)^2 ≤ S.card := by exact_mod_cast Nat.sqrt_le' S.card
  have hm : (Nat.sqrt S.card:ℝ) ≤ a*s := le_of_sq_le_sq (hsq.trans hN) (by linarith)
  have hz : ((4*(C:ℝ)+2)*(Nat.sqrt S.card+1)+H+2*K) ≤ (8*C+7)*(a*s) := by
    calc
      _ ≤ (4*(C:ℝ)+2)*(a*s+a*s)+(a*s)+2*(a*s) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ _ := h
    _ ≤ (S.card*((8*(C:ℝ)+7)*(a*s)))*(5/(4*(s/8))) := by gcongr
    _ = _ := by field_simp; ring
end Diameter100.CellDegree
namespace Diameter100.Colouring
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem insert_inter_power {α : Type*} [DecidableEq α]
    (a : α) (S D : Finset α) (ha : a ∉ S) (z : ℝ) :
    z^((insert a S)∩D).card = (if a ∈ D then z else 1)*z^(S∩D).card := by
  classical
  by_cases hd : a ∈ D
  · have he : (insert a S)∩D = insert a (S∩D) := by ext x; simp; grind
    have hn : a ∉ S∩D := fun h => ha (Finset.mem_inter.mp h).1
    simp [he,hd,hn,pow_succ,mul_comm]
  have he : (insert a S)∩D = S∩D := by ext x; simp; grind
  simp [he,hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem powerset_moment {α : Type*} [DecidableEq α] (S D : Finset α) (z : ℝ) :
    (∑ T ∈ S.powerset, z^(T∩D).card) = 2^S.card*((1+z)/2)^(S∩D).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha,Finset.card_insert_of_notMem ha,insert_inter_power a S D ha]
    have he : (∑ T ∈ S.powerset, z^((insert a T)∩D).card) =
        (if a ∈ D then z else 1)*(∑ T ∈ S.powerset, z^(T∩D).card) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun T hT => insert_inter_power a T D (fun h => ha (Finset.mem_powerset.mp hT h)) z)
    rw [he,ih,pow_succ]
    split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_complements {α : Type*} [DecidableEq α] (S : Finset α) (f : Finset α → ℝ) :
    (∑ T ∈ S.powerset, f (S\T)) = ∑ T ∈ S.powerset, f T := by
  classical
  apply Finset.sum_bij' (fun T _ => S\T) (fun T _ => S\T)
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T hT
    have hh := Finset.mem_powerset.mp hT
    ext x
    simp only [Finset.mem_sdiff]
    grind
  · intro T hT
    have hh := Finset.mem_powerset.mp hT
    ext x
    simp only [Finset.mem_sdiff]
    grind
  exact fun _ _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_ranges {α ι : Type*} [DecidableEq α] (S : Finset α) (J : Finset ι)
    (D : ι → Finset α) (M : ι → ℕ) {m : ℕ} (hs : ∀ j ∈ J, (S ∩ D j).card ≤ M j)
    (hm : ∀ j ∈ J, m ≤ M j) :
    let a : ℝ := 65/64
    let q : ℝ := ((1+a^16)/2)/a^9
    2*(J.card:ℝ)*q^m < 1 → ∃ T ⊆ S, ∀ j ∈ J,
      16*(T∩D j).card ≤ 9*M j ∧ 16*((S\T)∩D j).card ≤ 9*M j := by
  classical
  let a : ℝ := 65/64
  let b := (1+a^16)/2
  let q := b/a^9
  change 2*(J.card:ℝ)*q^m < 1 → _
  intro hsmall
  have ha : 1 ≤ a := by norm_num [a]
  have hb : 1 ≤ b := by norm_num [a,b]
  have hq : 0 ≤ q := by dsimp [q,b,a]; positivity
  have hq' : q ≤ 1 := by norm_num [q,b,a]
  let v := fun (j : ι) (T : Finset α) => (a^16)^(T ∩ D j).card/(a^9)^(M j)
  have hv (j : ι) (T : Finset α) : 0 ≤ v j T := by dsimp [v,a]; positivity
  have hbig (j : ι) (T : Finset α) (h : 9*M j < 16*(T∩D j).card) : 1 ≤ v j T := by
    apply (one_le_div (by dsimp [a]; positivity)).mpr
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ ha h.le
  have havg (j : ι) (hj : j ∈ J) : (∑ T ∈ S.powerset, v j T) ≤ 2^S.card*q^m := calc
    _ = ((2:ℝ)^S.card*b^(S∩D j).card)/(a^9)^(M j) := by
      dsimp only [v]
      rw [← Finset.sum_div,powerset_moment]
    _ ≤ ((2:ℝ)^S.card*b^(M j))/(a^9)^(M j) := by gcongr; exact hs j hj
    _ = 2^S.card*q^(M j) := by dsimp only [q,b]; simp only [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq' (hm j hj)) (by positivity)
  by_contra! hn
  have hbad (T : Finset α) (hT : T ∈ S.powerset) : 1 ≤ ∑ j ∈ J, (v j T+v j (S\T)) := by
    obtain ⟨j,hj,hh⟩ := hn T (Finset.mem_powerset.mp hT)
    have hi : 1 ≤ v j T + v j (S\T) := by
      by_cases h : 9*M j < 16*(T∩D j).card
      · exact (hbig j T h).trans (le_add_of_nonneg_right (hv ..))
      exact (hbig j _ (hh (Nat.le_of_not_gt h))).trans (le_add_of_nonneg_left (hv ..))
    exact hi.trans (Finset.single_le_sum (fun i _ => add_nonneg (hv i _) (hv i _)) hj)
  have hsum : (2:ℝ)^S.card ≤ ∑ T ∈ S.powerset, ∑ j ∈ J, (v j T+v j (S\T)) := by
    simpa using Finset.sum_le_sum hbad
  rw [Finset.sum_comm] at hsum
  have hh : (2:ℝ)^S.card ≤ (2:ℝ)^S.card*(2*J.card*q^m) := hsum.trans (calc
    _ ≤ ∑ _j ∈ J, (2^S.card*q^m+2^S.card*q^m) := Finset.sum_le_sum (fun j hj => by
      rw [Finset.sum_add_distrib,sum_complements]
      exact add_le_add (havg j hj) (havg j hj))
    _ = _ := by simp; ring)
  exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left hsmall (by positivity : 0 < (2:ℝ)^S.card)) (by simpa using hh)).false
end Diameter100.Colouring
namespace Diameter100.Klein
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def triplePlane (t : Label × Label × Label) : Submodule ℝ Space :=
  Submodule.span ℝ (Set.range (![point t.1,point t.2.1,point t.2.2] : Fin 3 → Space))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rulingRow (S : Finset Label) (t : Label × Label × Label) : Finset Label := by
  classical exact S.filter fun r => point r ∈ triplePlane t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ranges (S : Finset Label) : Finset (Finset Label) := by
  classical
  exact ((motionList S true 2).image (carried S true)) ∪
    (((S ×ˢ (S ×ˢ S)).filter fun t => Ruling (triplePlane t)).image (rulingRow S))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ranges_card (S : Finset Label) : (ranges S).card ≤ S.card^2+S.card^3 := by
  classical
  apply (Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_image_le.trans ?_)
    (Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset ..)).trans ?_)))
  · change ((S.offDiag.image fun e => motion true e.1 e.2).filter _).card ≤ _
    apply (Finset.card_le_card (Finset.filter_subset ..)).trans
    apply Finset.card_image_le.trans
    rw [Finset.offDiag_card,pow_two]
    omega
  rw [Finset.card_product,Finset.card_product]
  exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ranges_small {S : Finset Label} {m : ℕ} (hr : Regular S m) :
    ∀ D ∈ ranges S, D.card ≤ m := by
  classical
  intro D hd
  rcases Finset.mem_union.mp hd with hip | hir
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hip
    exact hr.1 g
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hir
  exact hr.2 _ (Finset.mem_filter.mp ht).2 _ (Finset.filter_subset ..)
    (fun _ hh => (Finset.mem_filter.mp hh).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_of_ranges {S T : Finset Label} {k : ℕ} (hT : T ⊆ S) (hk : 2 ≤ k)
    (h : ∀ D ∈ ranges S, (T∩D).card ≤ k) : Regular T k := by
  classical
  constructor
  · intro g
    by_contra! hh
    have h₀ : 2 ≤ (carried S true g).card :=
      hk.trans (hh.le.trans (Finset.card_le_card (carried_mono hT ..)))
    have hI := (mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr (by exact_mod_cast h₀)
    have hd := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (carried S true) hI))
    exact hh.not_ge ((Finset.card_le_card (show carried T true g ⊆ T∩carried S true g from
      fun _ hr => Finset.mem_inter.mpr ⟨(mem_carried.mp hr).1,carried_mono hT true g hr⟩)).trans hd)
  intro W hW U hU hu
  by_contra! hh
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (hk.trans_lt hh)
  let t : Label × Label × Label := (a,b,c)
  have he : triplePlane t = W := hW.three_span (hu _ ha) (hu _ hb) (hu _ hc) hab hac hbc
  have ht : t ∈ S ×ˢ (S ×ˢ S) := Finset.mem_product.mpr
    ⟨hT (hU ha),Finset.mem_product.mpr ⟨hT (hU hb),hT (hU hc)⟩⟩
  have hmem : rulingRow S t ∈ ranges S := Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨ht,he ▸ hW⟩))
  apply hh.not_ge ((Finset.card_le_card ?_).trans (h _ hmem))
  intro x hx
  exact Finset.mem_inter.mpr ⟨hU hx,Finset.mem_filter.mpr ⟨hT (hU hx),he ▸ hu x hx⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_split : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset Label, S.card ≤ m^2 → Regular S m →
    let k := (3*m+3)/4
    ∃ T ⊆ S, T.card ≤ k^2 ∧ (S\T).card ≤ k^2 ∧ Regular T k ∧ Regular (S\T) k := by
  classical
  let a : ℝ := 65/64
  let q := ((1+a^16)/2)/a^9
  have hq : 0 ≤ q := by norm_num [q,a]
  have hq' : ‖q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hq]; norm_num [q,a]
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 6 hq').tendsto_atTop_zero
  obtain ⟨m₀,hm₀⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/8))
  refine ⟨max 32 m₀,?_⟩
  intro m hm S hs hr
  have hm' : 32 ≤ m := le_trans (Nat.le_max_left ..) hm
  let k := (3*m+3)/4
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hround : 3*m ≤ 4*k := by dsimp [k]; omega
  have hmunit : 1 ≤ m := by omega
  let J := insert (m^2,S) ((ranges S).image fun D => (m,D))
  have hJ : J.card ≤ 1+m^4+m^6 := calc
    _ ≤ ((ranges S).image fun D => (m,D)).card+1 := Finset.card_insert_le ..
    _ ≤ (S.card^2+S.card^3)+1 := Nat.add_le_add_right (Finset.card_image_le.trans (ranges_card S)) _
    _ ≤ ((m^2)^2+(m^2)^3)+1 := by gcongr
    _ = _ := by ring
  have h6 : J.card ≤ 3*m^6 := hJ.trans (by
    have h₁ : 1 ≤ m^6 := Nat.one_le_pow 6 m hmunit
    have h₄ := Nat.pow_le_pow_right hmunit (by decide : 4 ≤ 6)
    omega)
  have hj : 2*(J.card:ℝ)*q^m < 1 := calc
    _ ≤ 2*(3*(m:ℝ)^6)*q^m := by gcongr; exact_mod_cast h6
    _ = 6*((m:ℝ)^6*q^m) := by ring
    _ < 1 := by
      have hh : (m:ℝ)^6*q^m < 1/8 := hm₀ m ((Nat.le_max_right ..).trans hm)
      exact (mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 6)).trans (by norm_num)
  have hsize (i : ℕ × Finset Label) (hi : i ∈ J) : (S∩i.2).card ≤ i.1 := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hs
    obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.card_le_card Finset.inter_subset_right).trans (ranges_small hr D hd)
  have hmin (i : ℕ × Finset Label) (hi : i ∈ J) : m ≤ i.1 := by
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change m ≤ m^2
      simpa only [pow_one] using Nat.pow_le_pow_right hmunit (by decide : 1 ≤ 2)
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp hi
    exact le_rfl
  obtain ⟨T,hT,hcol⟩ := Colouring.split_ranges S J Prod.snd Prod.fst hsize hmin hj
  have hnum (n : ℕ) (hn : 16*n ≤ 9*m^2) : n ≤ k^2 := by
    have hh := Nat.pow_le_pow_left hround 2
    nlinarith only [hh,hn]
  have ht := hcol _ (Finset.mem_insert_self (m^2,S) _)
  simp only [Finset.inter_eq_left.mpr hT,Finset.inter_eq_left.mpr (show S\T ⊆ S from Finset.sdiff_subset)] at ht
  refine ⟨T,hT,hnum _ ht.1,hnum _ ht.2,regular_of_ranges hT hk ?_,regular_of_ranges Finset.sdiff_subset hk ?_⟩
  · intro D hD
    have hh := (hcol (m,D) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hD))).1
    change 16*(T∩D).card ≤ 9*m at hh
    omega
  intro D hD
  have hh := (hcol (m,D) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hD))).2
  change 16*((S\T)∩D).card ≤ 9*m at hh
  omega
end Diameter100.Klein
namespace Diameter100.Klein
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IntersectionBound (C : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ S : Finset Label, S.card ≤ m^2 → Regular S m →
    (motionList S false 2).card ≤ C*m^3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidences (S : Finset Label) : ℕ :=
  ∑ f ∈ motionList S false 2, (carried S false f).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_mono {S T : Finset Label} (h : T ⊆ S) :
    motionList T false 2 ⊆ motionList S false 2 := by
  intro f hf
  rw [mem_motionList (by norm_num : (2:ℝ) ≤ 2)] at hf ⊢
  exact hf.trans (Nat.cast_le.mpr (Finset.card_le_card (carried_mono h ..)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_incidences {S T : Finset Label} (hT : T ⊆ S) :
    incidences S ≤ incidences T+incidences (S\T)+2*(motionList S false 2).card := by
  classical
  let I := motionList S false 2
  let B := S\T
  let v := fun (R : Finset Label) (f : Motion) =>
    if f ∈ motionList R false 2 then (carried R false f).card else 0
  have hval (R : Finset Label) (f : Motion) : (carried R false f).card ≤ v R f+1 := by
    by_cases hf : f ∈ motionList R false 2
    · simp [v,hf]
    have hh : ¬(2:ℝ) ≤ (carried R false f).card :=
      fun h => hf ((mem_motionList (by norm_num : (2:ℝ) ≤ 2)).mpr h)
    have hn : ¬ 2 ≤ (carried R false f).card := fun h => hh (by exact_mod_cast h)
    simp only [v,ite_eq_right hf,zero_add]
    omega
  have hsum (R : Finset Label) (hR : R ⊆ S) : (∑ f ∈ I, v R f) = incidences R := by
    have he : I.filter (fun f => f ∈ motionList R false 2) = motionList R false 2 :=
      Finset.filter_mem_eq_inter .. |>.trans (Finset.inter_eq_right.mpr (list_mono hR))
    simp only [v,← Finset.sum_filter,he,incidences]
  have hcar (f : Motion) : (carried S false f).card ≤ (carried T false f).card+(carried B false f).card := by
    apply (Finset.card_le_card (t:=carried T false f∪carried B false f) ?_).trans (Finset.card_union_le ..)
    intro r hr
    obtain ⟨hr,hc⟩ := mem_carried.mp hr
    by_cases hh : r ∈ T
    · exact Finset.mem_union_left _ (mem_carried.mpr ⟨hh,hc⟩)
    exact Finset.mem_union_right _ (mem_carried.mpr ⟨Finset.mem_sdiff.mpr ⟨hr,hh⟩,hc⟩)
  calc
    _ ≤ ∑ f ∈ I, (v T f+v B f+2) := Finset.sum_le_sum (fun f _ => by
      have ha := hval T f
      have hb := hval B f
      have hh := hcar f
      omega)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hsum _ hT,hsum _ Finset.sdiff_subset]; simp [I,Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem regular_recursion (F : Finset Label → ℕ) (c : ℕ)
    (base : ∀ M : ℕ, ∃ d : ℕ, ∀ m < M, 0 < m → ∀ S : Finset Label,
      S.card ≤ m^2 → Regular S m → F S ≤ d*m^3)
    (step : ∀ m : ℕ, 0 < m → ∀ S : Finset Label, S.card ≤ m^2 → Regular S m →
      ∀ T ⊆ S, F S ≤ F T+F (S\T)+c*m^3) :
    ∃ D : ℕ, ∀ m : ℕ, 0 < m → ∀ S : Finset Label, S.card ≤ m^2 → Regular S m → F S ≤ D*m^3 := by
  obtain ⟨m₀,hpart⟩ := regular_split
  let M := max 32 m₀
  obtain ⟨d,hd⟩ := base M
  let D := max d (100*c)
  refine ⟨D,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm S hs hr
    by_cases hlarge : M ≤ m
    · let k := (3*m+3)/4
      have hm32 : 32 ≤ m := (Nat.le_max_left ..).trans hlarge
      have hk : 0 < k := by dsimp [k]; omega
      have hkm : k < m := by dsimp [k]; omega
      have hfrac : 9*k ≤ 7*m := by dsimp [k]; omega
      obtain ⟨T,hT,h₁,h₂,h₃,h₄⟩ := hpart m ((Nat.le_max_right ..).trans hlarge) S hs hr
      have ht := ih k hkm hk T h₁ h₃
      have hb := ih k hkm hk (S\T) h₂ h₄
      have hsplit := step m hm S hs hr T hT
      have hcon : 729*(D*k^3) ≤ 343*(D*m^3) := calc
        _ = D*((9*k)^3) := by ring
        _ ≤ D*((7*m)^3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfrac _)
        _ = _ := by ring
      have hpay : 100*(c*m^3) ≤ D*m^3 := by
        simpa only [Nat.mul_assoc 100 c] using Nat.mul_le_mul_right (m^3) (Nat.le_max_right d (100*c))
      omega
    exact (hd m (by omega) hm S hs hr).trans (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IntersectionBound.regular_incidence {C : ℕ} (hC : IntersectionBound C) :
    ∃ D : ℕ, RegularIncidence D := by
  classical
  apply regular_recursion incidences (2*C)
  · intro M
    refine ⟨C*M^2,?_⟩
    intro m hm hm' S hs hr
    let I := motionList S false 2
    calc
      _ ≤ ∑ _f ∈ I, S.card := Finset.sum_le_sum (fun f _ =>
        Finset.card_le_card (show carried S false f ⊆ S from fun _ h => (mem_carried.mp h).1))
      _ = I.card*S.card := by simp
      _ ≤ (C*m^3)*M^2 := Nat.mul_le_mul (hC m hm' S hs hr) (hs.trans (Nat.pow_le_pow_left hm.le _))
      _ = _ := by ring
  intro m hm S hs hr T hT
  have hh := Nat.mul_le_mul_left 2 (hC m hm S hs hr)
  rw [← Nat.mul_assoc] at hh
  exact (split_incidences hT).trans (Nat.add_le_add_left hh _)
end Diameter100.Klein
namespace Diameter100.Klein
open scoped Classical
end Diameter100.Klein
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_at_member {A X : Finset Plane} {g : Shift} {i : ℕ} {x : Plane}
    (hX : X ∈ cells A g i) (hx : x ∈ X) : cell A g i (address g i x) = X := by
  obtain ⟨y,_,rfl⟩ := mem_cells.mp hX
  exact congrArg (cell A g i) (Finset.mem_filter.mp hx).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_within_ancestor (A : Finset Plane) (g : Shift) {i k : ℕ} (hik : i ≤ k) (x : Plane) :
    cell (cell A g k (address g k x)) g i (address g i x) = cell A g i (address g i x) := by
  ext y
  simp only [cell,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ancestors hik h.2⟩,h.2⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem across_cells {α : Type*} [DecidableEq α] (A : Finset Plane) (g : Shift) (i : ℕ)
    (L : Finset α) (f : α → Plane) (hL : ∀ t ∈ L, f t ∈ A) {c : ℝ}
    (h : ∀ Y ∈ cells A g i, ((L.filter fun t => f t ∈ Y).card:ℝ) ≤ c*Y.card) :
    (L.card:ℝ) ≤ c*A.card := by
  classical
  let F := fun Y : Finset Plane => L.filter fun t => f t ∈ Y
  have hsub : L ⊆ (cells A g i).biUnion F := by
    intro t ht
    have ha := hL t ht
    exact Finset.mem_biUnion.mpr ⟨_,mem_cells.mpr ⟨f t,ha,rfl⟩,Finset.mem_filter.mpr ⟨ht,self_cell ha g i⟩⟩
  calc
    _ ≤ ∑ Y ∈ cells A g i, ((F Y).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    _ ≤ ∑ Y ∈ cells A g i, c*Y.card := Finset.sum_le_sum h
    _ = _ := by rw [← Finset.mul_sum,cell_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assign_level (A : Finset Plane) (g h : Shift) (i : ℕ) (T : Finset Label)
    (ht : T ⊆ A ×ˢ A) {c : ℝ} (hc : 0 < c)
    (hcap : ∀ X ∈ cells A g i, ∀ Y ∈ cells A h i,
      ((T ∩ (X ×ˢ Y)).card:ℝ) ≤ (c*Y.card)*(c*X.card)) :
    ∃ U ⊆ T, (∀ x, ((U.filter fun t => t.1=x).card:ℝ) ≤ c*A.card) ∧
      ∀ y, (((T\U).filter fun t => t.2=y).card:ℝ) ≤ c*A.card := by
  classical
  let Xat := fun x => cell A g i (address g i x)
  let Yat := fun y => cell A h i (address h i y)
  have hlocal (X Y : Finset Plane) : ∃ V : Finset Label, X ∈ cells A g i → Y ∈ cells A h i →
      V ⊆ T ∩ (X ×ˢ Y) ∧ (∀ x, ((V.filter fun t => t.1=x).card:ℝ) ≤ c*Y.card) ∧
      ∀ y, ((((T ∩ (X ×ˢ Y))\V).filter fun t => t.2=y).card:ℝ) ≤ c*X.card := by
    by_cases hx : X ∈ cells A g i
    · by_cases hy : Y ∈ cells A h i
      · obtain ⟨y,hay,he⟩ := mem_cells.mp hy
        have hn : Y.Nonempty := ⟨y,he ▸ self_cell hay h i⟩
        obtain ⟨V,hV,hr,hc'⟩ := assign_coordinates (T ∩ (X ×ˢ Y))
          (mul_pos hc (Nat.cast_pos.mpr (Finset.card_pos.mpr hn))) (hcap X hx Y hy)
        exact ⟨V,fun _ _ => ⟨hV,hr,hc'⟩⟩
      exact ⟨∅,fun _ hz => (hy hz).elim⟩
    exact ⟨∅,fun hz => (hx hz).elim⟩
  choose V hV using hlocal
  let U := T.filter fun t => t ∈ V (Xat t.1) (Yat t.2)
  have hU : U ⊆ T := Finset.filter_subset ..
  refine ⟨U,hU,?_,?_⟩
  · intro x
    apply across_cells A h i _ Prod.snd (fun t ht' => (Finset.mem_product.mp (ht (hU (Finset.mem_filter.mp ht').1))).2)
    intro Y hY
    by_cases hx : x ∈ A
    · have hX : Xat x ∈ cells A g i := mem_cells.mpr ⟨x,hx,rfl⟩
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) ((hV _ _ hX hY).2.1 x)
      intro t ht'
      obtain ⟨hr,hy⟩ := Finset.mem_filter.mp ht'
      obtain ⟨hu,hx'⟩ := Finset.mem_filter.mp hr
      have hm := (Finset.mem_filter.mp hu).2
      change t ∈ V (Xat t.1) (cell A h i (address h i t.2)) at hm
      rw [hx',cell_at_member hY hy] at hm
      exact Finset.mem_filter.mpr ⟨hm,hx'⟩
    have he : (U.filter fun t => t.1=x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t hh
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hh
      exact hx (he ▸ (Finset.mem_product.mp (ht (hU hu))).1)
    simp only [he,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    positivity
  intro y
  apply across_cells A g i _ Prod.fst (fun t ht' =>
    (Finset.mem_product.mp (ht (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht').1).1)).1)
  intro X hX
  by_cases hy : y ∈ A
  · have hY : Yat y ∈ cells A h i := mem_cells.mpr ⟨y,hy,rfl⟩
    apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) ((hV _ _ hX hY).2.2 y)
    intro t ht'
    obtain ⟨hr,hx⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hu,hy'⟩ := Finset.mem_filter.mp hr
    obtain ⟨ht',hn⟩ := Finset.mem_sdiff.mp hu
    have hxy : t ∈ X ×ˢ Yat y := Finset.mem_product.mpr ⟨hx,hy' ▸ self_cell hy h i⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨ht',hxy⟩,?_⟩,hy'⟩
    intro hv
    apply hn
    apply Finset.mem_filter.mpr
    refine ⟨ht',?_⟩
    change t ∈ V (cell A g i (address g i t.1)) (Yat t.2)
    rwa [cell_at_member hX hx,hy']
  have he : ((T\U).filter fun t => t.2=y) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t hh
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hh
    exact hy (he ▸ (Finset.mem_product.mp (ht (Finset.mem_sdiff.mp hu).1)).2)
  simp only [he,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
  positivity
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assignment_levels (A : Finset Plane) (g : Shift) (J : Finset ℕ)
    (x : Plane) (w : ℕ) (l : ℝ)
    (h : ∀ i ∈ J, l*(2:ℝ)^i ≤ (cell A g i (address g i x)).card ∧
      LocalList.LevelsGood (cell A g i (address g i x)) g w i l x) :
    (J.card:ℝ) ≤ Scales.scaleLimit w := by
  by_cases hn : J.Nonempty
  · let k := J.max' hn
    have hk := (h k (Finset.max'_mem J hn)).2
    apply hk J
    intro i hi
    have hik : i ≤ k := Finset.le_max' J i hi
    rw [cell_within_ancestor A g hik]
    exact ⟨hik,(h i hi).1⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp hn]
  simpa using (zero_le_one.trans (Scales.scaleLimit_pos w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assigned_occurrences {α : Type*} [DecidableEq α] (A : Finset Plane) (g : Shift)
    (J : Finset ℕ) (L : ℕ → Finset α) (f : α → Plane) (w : ℕ) (l c : ℝ) (hc : 0 ≤ c)
    (hL : ∀ i ∈ J, ∀ t ∈ L i, f t ∈ A)
    (hrow : ∀ i ∈ J, ∀ x ∈ A, (((L i).filter fun t => f t=x).card:ℝ) ≤ c*A.card)
    (hgood : ∀ i ∈ J, ∀ t ∈ L i, l*(2:ℝ)^i ≤ (cell A g i (address g i (f t))).card ∧
      LocalList.LevelsGood (cell A g i (address g i (f t))) g w i l (f t)) :
    (∑ i ∈ J, ((L i).card:ℝ)) ≤ c*A.card^2*Scales.scaleLimit w := by
  classical
  let row := fun i x => (L i).filter fun t => f t=x
  have hcount (i : ℕ) (hi : i ∈ J) : ∑ x ∈ A, ((row i x).card:ℝ) = (L i).card := by
    have he : (L i).filter (fun t => f t ∈ A) = L i :=
      Finset.filter_eq_self.mpr (hL i hi)
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter (L i) A f).trans (congrArg Finset.card he)
  have hcol (x : Plane) (hx : x ∈ A) :
      (∑ i ∈ J, ((row i x).card:ℝ)) ≤ Scales.scaleLimit w*(c*A.card) := by
    let K := J.filter fun i => (row i x).Nonempty
    have hk : (K.card:ℝ) ≤ Scales.scaleLimit w := by
      apply assignment_levels A g K x w l
      intro i hi
      obtain ⟨hi,⟨t,ht⟩⟩ := Finset.mem_filter.mp hi
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
      simpa only [he] using hgood i hi t ht
    calc
      _ = ∑ i ∈ K, ((row i x).card:ℝ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro i hi hn
        have hzero : ¬ (row i x).Nonempty := fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)
        simp [Finset.not_nonempty_iff_eq_empty.mp hzero]
      _ ≤ ∑ _i ∈ K, c*A.card := Finset.sum_le_sum (fun i hi => hrow i (Finset.mem_filter.mp hi).1 x hx)
      _ = (K.card:ℝ)*(c*A.card) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
  calc
    _ = ∑ i ∈ J, ∑ x ∈ A, ((row i x).card:ℝ) := Finset.sum_congr rfl (fun i hi => (hcount i hi).symm)
    _ = ∑ x ∈ A, ∑ i ∈ J, ((row i x).card:ℝ) := Finset.sum_comm
    _ ≤ ∑ _x ∈ A, Scales.scaleLimit w*(c*A.card) := Finset.sum_le_sum hcol
    _ = _ := by simp; ring
end Diameter100.Propagation
namespace Diameter100.Propagation
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem varied_occurrences (A : Finset Plane) (g h : Shift) (J : Finset ℕ)
    (T : ℕ → Finset Label) (w : ℕ) (l₁ l₂ c : ℝ) (hc : 0 < c)
    (ht : ∀ i ∈ J, T i ⊆ A ×ˢ A)
    (hcap : ∀ i ∈ J, ∀ X ∈ cells A g i, ∀ Y ∈ cells A h i,
      (((T i) ∩ (X ×ˢ Y)).card:ℝ) ≤ (c*Y.card)*(c*X.card))
    (h₁ : ∀ i ∈ J, ∀ t ∈ T i, l₁*(2:ℝ)^i ≤ (cell A g i (address g i t.1)).card ∧
      LocalList.LevelsGood (cell A g i (address g i t.1)) g w i l₁ t.1)
    (h₂ : ∀ i ∈ J, ∀ t ∈ T i, l₂*(2:ℝ)^i ≤ (cell A h i (address h i t.2)).card ∧
      LocalList.LevelsGood (cell A h i (address h i t.2)) h w i l₂ t.2) :
    (∑ i ∈ J, ((T i).card:ℝ)) ≤ 2*c*A.card^2*Scales.scaleLimit w := by
  classical
  have ha (i : ℕ) : ∃ U, i ∈ J → U ⊆ T i ∧
      (∀ x, ((U.filter fun t => t.1=x).card:ℝ) ≤ c*A.card) ∧
      ∀ y, ((((T i)\U).filter fun t => t.2=y).card:ℝ) ≤ c*A.card := by
    by_cases hi : i ∈ J
    · obtain ⟨U,hu,hr,hc'⟩ := assign_level A g h i (T i) (ht i hi) hc (hcap i hi)
      exact ⟨U,fun _ => ⟨hu,hr,hc'⟩⟩
    exact ⟨∅,fun hj => (hi hj).elim⟩
  choose U hu using ha
  have hr := assigned_occurrences A g J U Prod.fst w l₁ c hc.le
    (fun i hi _ hh => (Finset.mem_product.mp (ht i hi ((hu i hi).1 hh))).1)
    (fun i hi x _ => (hu i hi).2.1 x)
    (fun i hi t hh => h₁ i hi t ((hu i hi).1 hh))
  have hb := assigned_occurrences A h J (fun i => T i\U i) Prod.snd w l₂ c hc.le
    (fun i hi _ hh => (Finset.mem_product.mp (ht i hi (Finset.mem_sdiff.mp hh).1)).2)
    (fun i hi y _ => (hu i hi).2.2 y)
    (fun i hi t hh => h₂ i hi t (Finset.mem_sdiff.mp hh).1)
  calc
    _ = ∑ i ∈ J, (((T i\U i).card:ℝ)+(U i).card) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card (hu i hi).1).symm
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
end Diameter100.Propagation
namespace Diameter100.CellDegree
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem thin_family {ι : Type*} [DecidableEq ι] {C : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hsep : Separated A) (J : Finset ι) (S Y V B : ι → Finset Label)
    (E : ι → Circle → Finset Link) (a s : ι → ℝ) (H K : ι → ℕ)
    (hS : ∀ j ∈ J, S j ⊆ A ×ˢ A) (hK : ∀ j ∈ J, Contacts.ConicCap A (K j))
    (hE : ∀ j ∈ J, ∀ z, Ready (A ×ˢ A) z (E j z))
    (hs : ∀ j ∈ J, 0 < s j) (ha : ∀ j ∈ J, 1 ≤ a j*s j)
    (hN : ∀ j ∈ J, ((S j).card:ℝ) ≤ (a j*s j)^2)
    (hh : ∀ j ∈ J, (H j:ℝ) ≤ a j*s j) (hk : ∀ j ∈ J, (K j:ℝ) ≤ a j*s j)
    (he : ∀ j ∈ J, ∀ z, ∀ e ∈ E j z, e.1 ∈ S j ∧ e.2 ∈ S j ∧ s j/8 ≤ span e ∧
      (carried (S j) true (motion true e.1 e.2)).card ≤ H j)
    (hc : ∀ j ∈ J, S j ⊆ (Y j ∪ V j) ∪ B j) :
    ∃ I ⊆ J, (∀ j ∈ I, (S j).card ≤ 2*(B j).card) ∧
      weight (fun z => (J\I).biUnion (fun j => E j z)) ≤
      (20*(8*(C:ℝ)+7))*(∑ j ∈ J, a j*((Y j).card+(V j).card)) := by
  classical
  let I := J.filter fun j => (Y j).card+(V j).card < (B j).card
  let D : ℝ := 10*(8*(C:ℝ)+7)
  have hsize (j : ι) (hj : j ∈ J) : (S j).card ≤ (Y j).card+(V j).card+(B j).card :=
    (Finset.card_le_card (hc j hj)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hapos (j : ι) (hj : j ∈ J) : 0 ≤ a j := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn (hs j hj)
    linarith only [this,ha j hj]
  have hcost (j : ι) (hj : j ∈ J\I) :
      weight (E j) ≤ (2*D)*(a j*((Y j).card+(V j).card)) := by
    obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
    have hB : (B j).card ≤ (Y j).card+(V j).card := le_of_not_gt (fun hb => hn (Finset.mem_filter.mpr ⟨hj,hb⟩))
    have hcount : ((S j).card:ℝ) ≤ 2*(((Y j).card:ℝ)+(V j).card) := by
      exact_mod_cast (show (S j).card ≤ 2*((Y j).card+(V j).card) by have := hsize j hj; omega)
    have hbound := induced hC A hsep (S j) (hS j hj) (hK j hj) (E j) (hE j hj)
      (hs j hj) (ha j hj) (hN j hj) (hh j hj) (hk j hj) (he j hj)
    calc
      _ ≤ D*a j*(S j).card := hbound
      _ ≤ D*a j*(2*(((Y j).card:ℝ)+(V j).card)) :=
        mul_le_mul_of_nonneg_left hcount (mul_nonneg (by dsimp [D]; positivity) (hapos j hj))
      _ = _ := by ring
  refine ⟨I,Finset.filter_subset ..,?_,?_⟩
  · intro j hj
    obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
    have := hsize j hj
    omega
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  have hQ (j : ι) (hj : j ∈ J\I) (z : Circle) : E j z ⊆ Q :=
    (hE j (Finset.mem_sdiff.mp hj).1 z).1.sub
  calc
    _ ≤ ∑ j ∈ J\I, weight (E j) := MotionIncidence.weight_cover (J\I) Q _ E
      (fun z _ hh' => by obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hh'; exact hQ j hj z hj')
      hQ (fun _ _ hh' => Finset.mem_biUnion.mp hh')
    _ ≤ ∑ j ∈ J\I, (2*D)*(a j*((Y j).card+(V j).card)) := Finset.sum_le_sum hcost
    _ ≤ ∑ j ∈ J, (2*D)*(a j*((Y j).card+(V j).card)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro j hj _
      have := hapos j hj
      dsimp [D]
      positivity
    _ = _ := by rw [← Finset.mul_sum]; dsimp [D]; ring
end Diameter100.CellDegree
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def incidentLabels (Q : Finset Label) (E : Circle → Finset Link) : Finset Label := by
  classical
  exact Q.filter fun t => ∃ z, ∃ e ∈ E z, e.1 = t ∨ e.2 = t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CellSparse {ι : Type*} (J : Finset ι) (Q : ι → Finset Label)
    (E : ι → Circle → Finset Link) (j : ℕ) : Prop :=
  ∀ i ∈ J, (∀ z, E i z ⊆ Q i ×ˢ Q i) ∧
    2^j*(incidentLabels (Q i) (E i)).card ≤ (Q i).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def familyWeight {ι : Type*} (J : Finset ι) (E : ι → Circle → Finset Link) : ℝ := by
  classical
  exact weight (fun z => J.biUnion (fun i => E i z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem CellSparse.initial {ι : Type*} {J : Finset ι} {Q : ι → Finset Label}
    {E : ι → Circle → Finset Link} (h : ∀ i ∈ J, ∀ z, E i z ⊆ Q i ×ˢ Q i) :
    CellSparse J Q E 0 := fun i hi => ⟨h i hi,by
      simpa only [pow_zero,one_mul] using (Finset.card_le_card (Finset.filter_subset ..) :
        (incidentLabels (Q i) (E i)).card ≤ (Q i).card)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem CellSparse.extinction {ι : Type*} {J : Finset ι} {Q : ι → Finset Label}
    {E : ι → Circle → Finset Link} {j : ℕ} (h : CellSparse J Q E j)
    (ht : ∀ i ∈ J, (Q i).card < 2^j) : familyWeight J E = 0 := by
  classical
  have he (z : Circle) : J.biUnion (fun i => E i z) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hs,hc⟩ := h i hi
    have hq := (Finset.mem_product.mp (hs z he)).1
    have hn : (incidentLabels (Q i) (E i)).Nonempty :=
      ⟨e.1,Finset.mem_filter.mpr ⟨hq,z,e,he,Or.inl rfl⟩⟩
    have hh := Nat.mul_le_mul_left (2^j) (Finset.card_pos.mpr hn)
    simp only [Nat.mul_one] at hh
    exact (ht i hi).not_ge (hh.trans hc)
  simp only [familyWeight,weight,he,Finset.card_empty,Nat.cast_zero]
  exact angleMean.const 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bin_of_halving {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type*) (J : Finset ι) (Q : ι → Finset Label) (a b : ℝ), 1 ≤ a → 0 ≤ b →
      ∀ (P : (ι → Circle → Finset Link) → Prop) (E : ι → Circle → Finset Link),
      P E → (∀ i ∈ J, ∀ z, E i z ⊆ Q i ×ˢ Q i) →
      (∀ j F, P F → CellSparse J Q F j → ∃ F', P F' ∧ CellSparse J Q F' (j+1) ∧
        familyWeight J F ≤ familyWeight J F'+b*r^j*(a+j)^k) →
      familyWeight J E ≤ b*(C*a^k) := by
  classical
  obtain ⟨C,hC,hbudget⟩ := geometric_budget hr hr' k
  refine ⟨C,hC,?_⟩
  intro ι J Q a b ha hb P E hE he hstep
  have haux (n : ℕ) : ∃ F, P F ∧ CellSparse J Q F n ∧
      familyWeight J E ≤ familyWeight J F+b*(∑ j ∈ Finset.range n, r^j*(a+j)^k) := by
    induction n with
    | zero => exact ⟨E,hE,CellSparse.initial he,by simp⟩
    | succ n ih =>
      obtain ⟨F,hF,hsp,hw⟩ := ih
      obtain ⟨F',hF',hsp',hw'⟩ := hstep n F hF hsp
      refine ⟨F',hF',hsp',?_⟩
      rw [Finset.sum_range_succ,mul_add]
      linarith only [hw,hw']
  let N := ∑ i ∈ J, (Q i).card
  obtain ⟨F,_,hs,hw⟩ := haux N
  have he' : familyWeight J F = 0 := hs.extinction (fun i hi =>
    (Finset.single_le_sum (f:=fun i => (Q i).card) (fun _ _ => Nat.zero_le _) hi).trans_lt N.lt_two_pow_self)
  rw [he',zero_add] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (hbudget a ha _) hb)
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem familyWeight_split {ι : Type*} [DecidableEq ι] (J I : Finset ι) (Q : Finset Link)
    (E : ι → Circle → Finset Link) (hI : I ⊆ J) (hQ : ∀ i ∈ J, ∀ z, E i z ⊆ Q) :
    familyWeight J E ≤ familyWeight I E+familyWeight (J\I) E := by
  classical
  let U := fun (T : Finset ι) (z : Circle) => T.biUnion (fun i => E i z)
  have hb (T : Finset ι) (hT : T ⊆ J) : Bnd (fun z => ((U T z).card:ℝ)) :=
    Bnd.count (fun z _ he => by
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      exact hQ i (hT hi) z he)
  change angleMean.val _ ≤ angleMean.val _+angleMean.val _
  rw [← angleMean.add (hb I hI) (hb (J\I) Finset.sdiff_subset)]
  apply angleMean.mono (hb J (Finset.Subset.refl _)) ((hb I hI).add (hb _ Finset.sdiff_subset))
  intro z
  have hsub : U J z ⊆ U I z∪U (J\I) z := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    by_cases hh : i ∈ I
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hh,he⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hh⟩,he⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem incidentLabels_union (Q : Finset Label) (E F : Circle → Finset Link) :
    incidentLabels Q (fun z => E z ∪ F z) = incidentLabels Q E ∪ incidentLabels Q F := by
  classical
  ext t
  unfold incidentLabels
  simp only [Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hq,z,e,he,ht⟩
    rcases he with he|he
    · exact Or.inl ⟨hq,z,e,he,ht⟩
    exact Or.inr ⟨hq,z,e,he,ht⟩
  rintro (⟨hq,z,e,he,ht⟩|⟨hq,z,e,he,ht⟩)
  · exact ⟨hq,z,e,Or.inl he,ht⟩
  exact ⟨hq,z,e,Or.inr he,ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recombine_halved {ι : Type*} (J : Finset ι) (Q : ι → Finset Label)
    (E F : ι → Circle → Finset Link) (B₁ B₂ : ι → Finset Label) (j : ℕ)
    (hE : ∀ i ∈ J, ∀ z, E i z ⊆ Q i ×ˢ Q i) (hF : ∀ i ∈ J, ∀ z, F i z ⊆ Q i ×ˢ Q i)
    (h₁ : ∀ i ∈ J, (incidentLabels (Q i) (E i)).card ≤ 2*(B₁ i).card)
    (h₂ : ∀ i ∈ J, (incidentLabels (Q i) (F i)).card ≤ 2*(B₂ i).card)
    (hb₁ : ∀ i ∈ J, 8*(2^j*(B₁ i).card) ≤ (Q i).card)
    (hb₂ : ∀ i ∈ J, 8*(2^j*(B₂ i).card) ≤ (Q i).card) :
    CellSparse J Q (fun i z => E i z∪F i z) (j+1) := by
  classical
  intro i hi
  refine ⟨fun z => Finset.union_subset (hE i hi z) (hF i hi z),?_⟩
  rw [incidentLabels_union,pow_succ]
  have hcount := (Finset.card_union_le (incidentLabels (Q i) (E i)) (incidentLabels (Q i) (F i))).trans
    (Nat.add_le_add (h₁ i hi) (h₂ i hi))
  calc
    _ ≤ (2^j*2)*(2*(B₁ i).card+2*(B₂ i).card) := Nat.mul_le_mul_left _ hcount
    _ = 4*(2^j*(B₁ i).card)+4*(2^j*(B₂ i).card) := by ring
    _ ≤ _ := by have := hb₁ i hi; have := hb₂ i hi; omega
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bin where
  Index : Type
  cells : Finset Index
  labels : Index → Finset Label
  start : Index → Circle → Finset Link
  allowed : (Index → Circle → Finset Link) → Prop
  admissible : allowed start
  endpoints : ∀ i ∈ cells, ∀ z, start i z ⊆ labels i ×ˢ labels i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bin.Halves (B : Bin) (r a b : ℝ) (k : ℕ) : Prop :=
  ∀ j F, B.allowed F → CellSparse B.cells B.labels F j →
    ∃ F', B.allowed F' ∧ CellSparse B.cells B.labels F' (j+1) ∧
      familyWeight B.cells F ≤ familyWeight B.cells F'+b*r^j*(a+j)^k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bins_uniform {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 1 ≤ a → 0 ≤ b →
      ∀ (I : Finset ℕ) (J : ℕ → Finset ℕ) (B : ℕ → ℕ → Bin),
      (∀ i ∈ I, ∀ j ∈ J i, (B i j).Halves r (a+i+j) (b*(r^i*r^j)) k) →
      (∑ i ∈ I, ∑ j ∈ J i, familyWeight (B i j).cells (B i j).start) ≤ C*(b*a^k) := by
  classical
  obtain ⟨D,hD,hd⟩ := bin_of_halving hr hr' k
  obtain ⟨L,hL,hl⟩ := density_bins hr hr' k
  refine ⟨D*L,mul_nonneg hD hL,?_⟩
  intro a b ha hb I J B hstep
  have hbin (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ J i) :
      familyWeight (B i j).cells (B i j).start ≤ (D*b)*(r^i*r^j*(a+i+j)^k) := by
    let T := B i j
    let d := b*(r^i*r^j)
    let p : ℝ := a+i+j
    have hp : 1 ≤ p := by dsimp [p]; linarith only [ha,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
    have hd' : 0 ≤ d := by dsimp [d]; positivity
    calc
      _ ≤ d*(D*p^k) := hd T.Index T.cells T.labels p d hp hd' T.allowed T.start T.admissible T.endpoints (hstep i hi j hj)
      _ = _ := by dsimp [d,p]; ring
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J i, (D*b)*(r^i*r^j*(a+i+j)^k) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hbin i hi))
    _ = (D*b)*∑ i ∈ I, ∑ j ∈ J i, r^i*r^j*(a+i+j)^k := by simp_rw [Finset.mul_sum]
    _ ≤ (D*b)*(L*a^k) := mul_le_mul_of_nonneg_left (hl a ha I J) (mul_nonneg hD hb)
    _ = _ := by ring
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover_by_bins (Q : Finset Link) (E R : Circle → Finset Link) (hE : ∀ z, E z ⊆ Q)
    (hR : ∀ z, R z ⊆ Q) (I : Finset ℕ) (J : ℕ → Finset ℕ) (B : ℕ → ℕ → Bin)
    (hc : ∀ z, ∀ e ∈ E z, e ∈ R z ∨ ∃ i ∈ I, ∃ j ∈ J i, ∃ u ∈ (B i j).cells, e ∈ (B i j).start u z) :
    weight E ≤ weight R + ∑ i ∈ I, ∑ j ∈ J i, familyWeight (B i j).cells (B i j).start := by
  classical
  let U := fun i j z => (B i j).cells.biUnion (fun u => (B i j).start u z)
  let V := fun i j z => ((U i j z).card:ℝ)
  have hb (i j : ℕ) : Bnd (V i j) := by
    let T := B i j
    apply Bnd.count (S:=T.cells.biUnion (fun u => T.labels u ×ˢ T.labels u))
    intro z e he
    obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨u,hu,T.endpoints u hu z he⟩
  let v := fun i z => ∑ j ∈ J i, V i j z
  have hv (i : ℕ) : Bnd (v i) := Bnd.sum _ _ (fun j _ => hb i j)
  have hp (z : Circle) : ((E z).card:ℝ) ≤ (R z).card+∑ i ∈ I, v i z := by
    have hsub : E z ⊆ R z ∪ I.biUnion (fun i => (J i).biUnion (fun j => U i j z)) := by
      intro e he
      rcases hc z e he with hh|⟨i,hi,j,hj,u,hu,he⟩
      · exact Finset.mem_union_left _ hh
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr
        ⟨j,hj,Finset.mem_biUnion.mpr ⟨u,hu,he⟩⟩⟩)
    have ht := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    have hsum := Finset.card_biUnion_le (s:=I) (t:=fun i => (J i).biUnion (fun j => U i j z))
    have hj : ∀ i ∈ I, ((J i).biUnion (fun j => U i j z)).card ≤ ∑ j ∈ J i, (U i j z).card :=
      fun _ _ => Finset.card_biUnion_le
    dsimp [v,V]
    exact_mod_cast ht.trans (Nat.add_le_add_left (hsum.trans (Finset.sum_le_sum hj)) _)
  have hh := angleMean.mono (Bnd.count hE) ((Bnd.count hR).add (Bnd.sum I v (fun i _ => hv i))) hp
  rw [angleMean.add (Bnd.count hR) (Bnd.sum I v (fun i _ => hv i)),angleMean.sum I v (fun i _ => hv i)] at hh
  apply hh.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact angleMean.sum (J i) (V i) (fun j _ => hb i j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def UniformDecomposition : Prop :=
  ∃ (r D M₀ : ℝ) (k : ℕ), 0 ≤ r ∧ r < 1 ∧ 0 ≤ D ∧
    ∀ A : Finset Plane, Separated A → Maximal A → M₀ ≤ density A →
    ∀ t, Optimal A t → ∀ E : Circle → Finset Link,
    (∀ z, Network (A ×ˢ A) z (graphCap t) (E z)) →
    (A.card:ℝ)^2*t*crowdProb A t^5 ≤ 10^133*weight E →
    let a := Real.log (100+density A+t)
    let b := D*(A.card:ℝ)^2*density A
    ∃ (R : Circle → Finset Link) (I : Finset ℕ) (J : ℕ → Finset ℕ) (B : ℕ → ℕ → Bin),
      (∀ z, R z ⊆ E z) ∧ weight R ≤ b*a^k ∧
      (∀ z, ∀ e ∈ E z, e ∈ R z ∨ ∃ i ∈ I, ∃ j ∈ J i, ∃ u ∈ (B i j).cells, e ∈ (B i j).start u z) ∧
      ∀ i ∈ I, ∀ j ∈ J i, (B i j).Halves r (a+i+j) (b*(r^i*r^j)) k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UniformDecomposition.graph (h : UniformDecomposition) : GraphUpper := by
  classical
  obtain ⟨r,D,M₀,k,hr,hr',hD,h⟩ := h
  obtain ⟨C,hC,hc⟩ := bins_uniform hr hr' k
  refine ⟨(1+C)*D,k,M₀,?_⟩
  intro A hsep hmax hd t ht E he hl
  let a := Real.log (100+density A+t)
  let b := D*(A.card:ℝ)^2*density A
  obtain ⟨R,I,J,B,hs,hw,hcover,hstep⟩ := h A hsep hmax hd t ht E he hl
  have ha : 1 ≤ a := by
    apply Real.le_log_iff_exp_le (by have := density_nonneg A; positivity) |>.mpr
    have := density_nonneg A
    linarith only [Real.exp_one_lt_d9,this,Nat.cast_nonneg (α:=ℝ) t]
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hD (sq_nonneg _)) (density_nonneg A)
  have hq (z : Circle) := (he z).1.1.sub
  have hu := cover_by_bins _ E R hq (fun z => (hs z).trans (hq z)) I J B hcover
  calc
    _ ≤ weight R + ∑ i ∈ I, ∑ j ∈ J i, familyWeight (B i j).cells (B i j).start := hu
    _ ≤ b*a^k+C*(b*a^k) := add_le_add hw (hc a b ha hb I J B hstep)
    _ = _ := by dsimp [a,b]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_bin_decomposition (h : UniformDecomposition) : Erdos100PublicTarget :=
  target_of_graph h.graph
end Diameter100.Iteration
namespace Diameter100.Rectangular
open Metric
open scoped Classical
end Diameter100.Rectangular
namespace Diameter100.Rectangular
open scoped Classical
open Metric
end Diameter100.Rectangular
namespace Diameter100.Rectangular
open scoped Classical
open Metric
end Diameter100.Rectangular
namespace Diameter100.Rectangular
open scoped Classical
open Metric Filter
end Diameter100.Rectangular
namespace Diameter100.Rectangular
open Metric
open scoped Classical
end Diameter100.Rectangular
namespace Diameter100.Spectrum
open scoped Classical
open Polynomial
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Contacts Metric
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Metric
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Metric
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Metric
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Metric Filter
end Diameter100.Spectrum
namespace Diameter100.Spectrum
open scoped Classical Pointwise
open Filter Metric
end Diameter100.Spectrum
namespace Diameter100.Pinned
open Metric Contacts
open scoped Classical RealInnerProductSpace ComplexConjugate
end Diameter100.Pinned
namespace Diameter100.Pinned
open Metric
open scoped Classical
end Diameter100.Pinned
namespace Diameter100.Pinned
open Metric
open scoped Classical
end Diameter100.Pinned
namespace Diameter100.Dyadic
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Spectrum
open Metric
open scoped Classical Pointwise
end Diameter100.Spectrum
namespace Diameter100.Dyadic
open Metric
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open Metric Filter
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open Metric Filter
open scoped Classical
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open Metric
open scoped Classical Pointwise
end Diameter100.Dyadic
namespace Diameter100.Pinned
open Metric
open scoped Classical
end Diameter100.Pinned
namespace Diameter100.Pinned
open Metric
open scoped Classical
end Diameter100.Pinned
namespace Diameter100.Pinned
end Diameter100.Pinned
namespace Diameter100.Bisectors
open Metric
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open Metric
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical Pointwise
open Diameter100.Dyadic
end Diameter100.Bisectors
namespace Diameter100.Bisectors
open scoped Classical
open Polynomial
end Diameter100.Bisectors
namespace Diameter100.Bisectors
end Diameter100.Bisectors
namespace Diameter100.Oblique
open Metric
open scoped Classical
end Diameter100.Oblique
namespace Diameter100.Oblique
open scoped Classical
end Diameter100.Oblique
namespace Diameter100.Oblique
open scoped Classical
end Diameter100.Oblique
namespace Diameter100.Oblique
open scoped Classical ComplexConjugate
end Diameter100.Oblique
namespace Diameter100.Translates
open Metric Oblique
open scoped Classical ComplexConjugate Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric Scales
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric Oblique
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Translates
open Metric
open scoped Classical Pointwise
end Diameter100.Translates
namespace Diameter100.Strips
open Metric
open scoped Classical
end Diameter100.Strips
namespace Diameter100.Strips
open Metric
open scoped Classical
end Diameter100.Strips
namespace Diameter100.Strips
open Metric Oblique
open scoped Classical ComplexConjugate
end Diameter100.Strips
namespace Diameter100.Strips
open Metric
open scoped Classical
end Diameter100.Strips
namespace Diameter100.Strips
open Metric
open scoped Classical
end Diameter100.Strips
namespace Diameter100.Projective
open Metric
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Projective
open Metric
open scoped Classical
end Diameter100.Projective
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric Diameter100.Dyadic
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical ComplexConjugate
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric MeasureTheory
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Sight
open Metric
open scoped Classical
end Diameter100.Sight
namespace Diameter100.Paths
open Metric
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Paths
open Metric
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Paths
open Metric Projective
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Paths
open Metric
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Paths
open Metric
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Paths
open Metric
open scoped Classical
end Diameter100.Paths
namespace Diameter100.Holes
open Metric
open scoped Classical
end Diameter100.Holes
namespace Diameter100.Holes
open Metric
open scoped Classical
end Diameter100.Holes
namespace Diameter100.Holes
open Metric
open scoped Classical
end Diameter100.Holes
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical ComplexConjugate
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.RadialCounts
open scoped Classical
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical
open MvPolynomial
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open Metric Mirrors
open scoped Classical
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open Metric
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.RadialCounts
open scoped Classical ComplexConjugate
end Diameter100.RadialCounts
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical ComplexConjugate
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Mirrors
open Metric Bisectors
open scoped Classical
end Diameter100.Mirrors
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GridTag := ℕ × ((Shift × Shift) × (Finset Plane × Finset Plane))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridCells (A : Finset Plane) (i : ℕ) :
    Finset ((Shift × Shift) × (Finset Plane × Finset Plane)) :=
  (Finset.univ : Finset (Shift × Shift)).biUnion fun gh =>
    (cells A gh.1 i ×ˢ cells A gh.2 i).image (Prod.mk gh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridTags (A : Finset Plane) (J : Finset ℕ) : Finset GridTag :=
  J.biUnion fun i => (gridCells A i).image (Prod.mk i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_gridTags {A : Finset Plane} {J : Finset ℕ} {t : GridTag} :
    t ∈ gridTags A J ↔ t.1 ∈ J ∧
      t.2.2.1 ∈ cells A t.2.1.1 t.1 ∧ t.2.2.2 ∈ cells A t.2.1.2 t.1 := by
  rcases t with ⟨i,⟨⟨g,h⟩,⟨X,Y⟩⟩⟩
  simp [gridTags, gridCells, and_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def graphLevels (A : Finset Plane) : Finset ℕ :=
  (Finset.range (Nat.log 2 A.card + 1)).image fun i => i+3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem level_span (A : Finset Plane) (hs : Separated A) (hd : 1 ≤ density A)
    {z : Circle} {E : Finset Link} (hE : Ready (A ×ˢ A) z E) {e : Link} (he : e ∈ E) :
    ∃ i ∈ graphLevels A, (2:ℝ)^i/8 ≤ span e ∧ span e < (2:ℝ)^i/4 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hE.1.sub he)
  have hx := (Finset.mem_product.mp ha).1
  have hy := (Finset.mem_product.mp hb).1
  have hD : D A ≤ A.card := by
    have h := (le_div_iff₀ (denom_pos A)).mp hd
    exact (le_max_right _ _).trans (by simpa only [one_mul] using h)
  have he₁ : 1 ≤ span e := one_le_dist hs hx hy (hE.matches hs he).1
  have he₂ : span e ≤ A.card := (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).trans hD
  let m := ⌊span e⌋₊
  have hm₁ : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using he₁)
  have hm₂ : m ≤ A.card := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ span e)).trans he₂
  let j := Nat.log 2 m
  have hlo : (2:ℝ)^j ≤ span e := by
    have h : (2:ℝ)^j ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    exact h.trans (Nat.floor_le (by linarith))
  have hhi : span e < 2*(2:ℝ)^j := by
    have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) m
    have h' : (m:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [pow_succ,mul_comm ((2:ℝ)^j)] at h'
    exact (Nat.lt_floor_add_one (span e)).trans_le h'
  have hj : j ∈ Finset.range (Nat.log 2 A.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm₂))
  refine ⟨j+3,Finset.mem_image_of_mem _ hj,?_⟩
  rw [pow_add,show (2:ℝ)^3=8 by norm_num]
  constructor <;> linarith only [hlo,hhi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fitsGrid (t : GridTag) (e : Link) : Prop :=
  (2:ℝ)^t.1/8 ≤ span e ∧ span e < (2:ℝ)^t.1/4 ∧ inside t.2.2 e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_gridTag (A : Finset Plane) (hs : Separated A) (hd : 1 ≤ density A)
    {z : Circle} {E : Finset Link} (hE : Ready (A ×ˢ A) z E) {e : Link} (he : e ∈ E) :
    ∃ t ∈ gridTags A (graphLevels A), fitsGrid t e := by
  obtain ⟨i,hi,hlo,hhi⟩ := level_span A hs hd hE he
  obtain ⟨g,hg⟩ := capture i (show dist e.1.1 e.2.1 ≤ (2:ℝ)^i/4 from hhi.le)
  obtain ⟨h,hh⟩ := capture i ((hE.matches hs he).2.symm.trans_le hhi.le)
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hE.1.sub he)
  obtain ⟨ha,ha'⟩ := Finset.mem_product.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_product.mp hb
  let X := cell A g i (address g i e.1.1)
  let Y := cell A h i (address h i e.1.2)
  refine ⟨(i,((g,h),(X,Y))),mem_gridTags.mpr ⟨hi,mem_cells.mpr ⟨_,ha,rfl⟩,
    mem_cells.mpr ⟨_,ha',rfl⟩⟩,hlo,hhi,?_⟩
  exact ⟨Finset.mem_product.mpr ⟨self_cell ha ..,self_cell ha' ..⟩,
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hb,hg.symm⟩,Finset.mem_filter.mpr ⟨hb',hh.symm⟩⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridTag (A : Finset Plane) (e : Link) : Option GridTag := by
  classical
  exact if h : ∃ t ∈ gridTags A (graphLevels A), fitsGrid t e then some h.choose else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridTag_spec {A : Finset Plane} {e : Link} {t : GridTag} (h : gridTag A e = some t) :
    t ∈ gridTags A (graphLevels A) ∧ fitsGrid t e := by
  classical
  unfold gridTag at h
  split at h
  · rename_i h'
    exact (Option.some.inj h) ▸ h'.choose_spec
  · simp at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridPart (A : Finset Plane) (E : Circle → Finset Link)
    (t : GridTag) (z : Circle) : Finset Link :=
  (E z).filter fun e => gridTag A e = some t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPart_sub (A : Finset Plane) (E : Circle → Finset Link)
    (t : GridTag) (z : Circle) : gridPart A E t z ⊆ E z := Finset.filter_subset ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPart_disjoint (A : Finset Plane) (E : Circle → Finset Link) (z : Circle) :
    (gridTags A (graphLevels A) : Set GridTag).PairwiseDisjoint fun t => gridPart A E t z := by
  intro t _ u _ hn
  apply Finset.disjoint_left.mpr
  intro e ht hu
  exact hn (Option.some.inj ((Finset.mem_filter.mp ht).2.symm.trans (Finset.mem_filter.mp hu).2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPart_partition (A : Finset Plane) (hs : Separated A) (hd : 1 ≤ density A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (z : Circle) :
    (gridTags A (graphLevels A)).biUnion (fun t => gridPart A E t z) = E z := by
  ext e
  constructor
  · intro he
    obtain ⟨t,_,he⟩ := Finset.mem_biUnion.mp he
    exact gridPart_sub A E t z he
  intro he
  have h := exists_gridTag A hs hd (hE z) he
  refine Finset.mem_biUnion.mpr ⟨h.choose,h.choose_spec.1,Finset.mem_filter.mpr ⟨he,?_⟩⟩
  simp only [gridTag,dite_eq_left h]
end Diameter100.Dyadic
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridLabels (t : GridTag) : Finset Label :=
  t.2.2.1 ×ˢ t.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridPart_endpoints {A : Finset Plane} {E : Circle → Finset Link}
    {t : GridTag} {z : Circle} :
    gridPart A E t z ⊆ gridLabels t ×ˢ gridLabels t :=
  fun _ he => Finset.mem_product.mpr (gridTag_spec (Finset.mem_filter.mp he).2).2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridCells_disjoint (A : Finset Plane) (i : ℕ) :
    ((Finset.univ : Finset (Shift × Shift)) : Set (Shift × Shift)).PairwiseDisjoint
      (fun gh => (cells A gh.1 i ×ˢ cells A gh.2 i).image (Prod.mk gh)) := by
  intro gh _ g'h' _ hne
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨b,_,he⟩ := Finset.mem_image.mp hw'
  exact hne (congrArg Prod.fst he).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridTags_disjoint (A : Finset Plane) (J : Finset ℕ) :
    (J : Set ℕ).PairwiseDisjoint (fun i => (gridCells A i).image (Prod.mk i)) := by
  intro i _ j _ hne
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨b,_,he⟩ := Finset.mem_image.mp hw'
  exact hne (congrArg Prod.fst he).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridTags_mass (A : Finset Plane) (J : Finset ℕ) :
    (∑ t ∈ gridTags A J, ((gridLabels t).card:ℝ)) = 16*(A.card:ℝ)^2*J.card := by
  classical
  unfold gridTags
  rw [Finset.sum_biUnion (gridTags_disjoint A J)]
  have hrow (i : ℕ) :
      (∑ q ∈ (gridCells A i).image (Prod.mk i), ((gridLabels q).card:ℝ)) = 16*(A.card:ℝ)^2 := by
    rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
    unfold gridCells
    rw [Finset.sum_biUnion (gridCells_disjoint A i)]
    have hgh (gh : Shift × Shift) :
        (∑ p ∈ (cells A gh.1 i ×ˢ cells A gh.2 i).image (Prod.mk gh),
          ((gridLabels (i,p)).card:ℝ)) = (A.card:ℝ)^2 := by
      rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.snd he),Finset.sum_product]
      simp only [gridLabels,Finset.card_product,Nat.cast_mul]
      simp_rw [← Finset.mul_sum,cell_sum]
      rw [← Finset.sum_mul,cell_sum,pow_two]
    rw [Finset.sum_congr rfl (fun gh _ => hgh gh)]
    have hcount : Fintype.card (Shift × Shift) = 16 := by decide
    simp [hcount]
  rw [Finset.sum_congr rfl (fun i _ => hrow i),Finset.sum_const,nsmul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphLevels_card (A : Finset Plane) :
    ((graphLevels A).card:ℝ) ≤ 2*(1+Real.log A.card) := by
  unfold graphLevels
  apply (Nat.cast_le.mpr Finset.card_image_le).trans
  have h := Scales.stride_bound A.card
  simp only [Scales.stride,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith
end Diameter100.Dyadic
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_grid_budget (A : Finset Plane) (J : Finset GridTag)
    (hJ : J ⊆ gridTags A (graphLevels A)) (F : GridTag → Circle → Finset Link)
    (j : ℕ) (hF : CellSparse J gridLabels F j) {a : ℝ} (ha : 0 ≤ a)
    (hcost : ∀ t ∈ J, weight (F t) ≤ a*((incidentLabels (gridLabels t) (F t)).card:ℝ)) :
    familyWeight J F ≤ (32*a/(2:ℝ)^j)*(A.card:ℝ)^2*(1+Real.log A.card) := by
  classical
  let Q := J.biUnion fun t => gridLabels t ×ˢ gridLabels t
  have hf (t : GridTag) (ht : t ∈ J) (z : Circle) : F t z ⊆ Q :=
    fun e he => Finset.mem_biUnion.mpr ⟨t,ht,(hF t ht).1 z he⟩
  have hcover : familyWeight J F ≤ ∑ t ∈ J, weight (F t) := by
    apply MotionIncidence.weight_cover J Q
    · intro z e he
      obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
      exact hf t ht z he
    · exact hf
    exact fun z e he => Finset.mem_biUnion.mp he
  have hpow : (0:ℝ) < 2^j := by positivity
  have hloc (t : GridTag) (ht : t ∈ J) :
      weight (F t) ≤ a/(2:ℝ)^j*((gridLabels t).card:ℝ) := by
    have hh : ((2:ℝ)^j)*((incidentLabels (gridLabels t) (F t)).card:ℝ) ≤ (gridLabels t).card :=
      by exact_mod_cast (hF t ht).2
    have hp : ((incidentLabels (gridLabels t) (F t)).card:ℝ) ≤ (gridLabels t).card/(2:ℝ)^j :=
      (le_div_iff₀ hpow).mpr ((mul_comm _ _).trans_le hh)
    refine (hcost t ht).trans ((mul_le_mul_of_nonneg_left hp ha).trans_eq ?_)
    ring
  calc
    _ ≤ ∑ t ∈ J, a/(2:ℝ)^j*((gridLabels t).card:ℝ) :=
      hcover.trans (Finset.sum_le_sum hloc)
    _ = a/(2:ℝ)^j*(∑ t ∈ J, ((gridLabels t).card:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ a/(2:ℝ)^j*(16*(A.card:ℝ)^2*(graphLevels A).card) := by
      rw [← gridTags_mass]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (graphLevels_card A)
        (show 0 ≤ a/(2:ℝ)^j*(16*(A.card:ℝ)^2) by positivity)).trans_eq ?_
      ring
end Diameter100.Iteration
namespace Diameter100.Dyadic
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridLabels_sub {A : Finset Plane} {J : Finset ℕ} {t : GridTag}
    (ht : t ∈ gridTags A J) : gridLabels t ⊆ A ×ˢ A :=
  Finset.product_subset_product (cell_sub (mem_gridTags.mp ht).2.1)
    (cell_sub (mem_gridTags.mp ht).2.2)
end Diameter100.Dyadic
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem terminal_grid_of_degree {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hsep : Separated A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (J : Finset GridTag) (hJ : J ⊆ gridTags A (graphLevels A))
    (F : GridTag → Circle → Finset Link) (hsub : ∀ t ∈ J, ∀ z, F t z ⊆ gridPart A E t z)
    (j : ℕ) (hF : CellSparse J gridLabels F j) {a : ℝ} (ha : 0 ≤ a)
    (hnum : ∀ t ∈ J, ((gridLabels t).card:ℝ) ≤ (a*(2:ℝ)^t.1)^2)
    (hplane : ∀ t ∈ J, ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ) ≤ a*(2:ℝ)^t.1)
    (hcap : ∀ t ∈ J, 1 ≤ a*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ a*(2:ℝ)^t.1) :
    familyWeight J F ≤ (32*(10*(8*(C:ℝ)+7))*a/(2:ℝ)^j)*(A.card:ℝ)^2*
      (1+Real.log A.card) := by
  refine (terminal_grid_budget A J hJ F j hF
    (show 0 ≤ (10*(8*(C:ℝ)+7))*a by positivity) ?_).trans_eq (by ring)
  intro t ht
  let S := incidentLabels (gridLabels t) (F t)
  have hS : S ⊆ gridLabels t := Finset.filter_subset ..
  have hmn := hplane t ht
  have hc := hcap t ht
  have hlocal (z : Circle) (e : Link) (he : e ∈ F t z) :
      e.1 ∈ S ∧ e.2 ∈ S ∧ (2:ℝ)^t.1/8 ≤ span e ∧
        (carried S true (motion true e.1 e.2)).card ≤ min t.2.2.1.card t.2.2.2.card := by
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp ((hF t ht).1 z he)
    have this := (gridTag_spec (Finset.mem_filter.mp (hsub t ht z he)).2).2.1
    exact ⟨Finset.mem_filter.mpr ⟨hx,z,e,he,Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨hy,z,e,he,Or.inr rfl⟩,this,carried_card hS ..⟩
  exact (CellDegree.induced hC A hsep S (hS.trans (gridLabels_sub (hJ ht))) hK (F t)
    (fun z => MotionIncidence.ready_subset (hE z) ((hsub t ht z).trans (gridPart_sub A E t z)))
    (by positivity) hc.1 ((Nat.cast_le.mpr (Finset.card_le_card hS)).trans (hnum t ht)) hmn hc.2
    hlocal)
end Diameter100.Iteration
namespace Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_population {A X : Finset Plane} (hmax : Maximal A) {g : Shift} {i : ℕ}
    (hX : X ∈ cells A g i) : (X.card:ℝ) ≤ 2*density A*(2:ℝ)^i := by
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp (cell_density hmax g i X hX)
end Diameter100.Dyadic
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem imbalanced_grid_budget {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hsep : Separated A) (hmax : Maximal A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    {L : ℝ} (hL : 1 ≤ L) (hlog : 1+Real.log A.card ≤ L) (hd : 2*density A ≤ L^4)
    (J : Finset GridTag) (hJ : J ⊆ gridTags A (graphLevels A))
    (hthin : ∀ t ∈ J, ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ) ≤ (2:ℝ)^t.1/L^8)
    (hlarge : ∀ t ∈ J, L^2 ≤ (2:ℝ)^t.1 ∧ (K:ℝ)*L^2 ≤ (2:ℝ)^t.1) :
    familyWeight J (gridPart A E) ≤ (32*(10*(8*(C:ℝ)+7)))*(A.card:ℝ)^2 := by
  classical
  have hLpos : 0 < L := by linarith
  have hLsq : 0 < L^2 := by positivity
  have hL8 : 0 < L^8 := by positivity
  have hpow : L^2 ≤ L^8 := pow_le_pow_right₀ hL (by norm_num)
  have hF : CellSparse J gridLabels (gridPart A E) 0 :=
    CellSparse.initial (fun _ _ _ => gridPart_endpoints)
  have hpart := terminal_grid_of_degree hC A hsep hK E hE J hJ (gridPart A E)
    (fun _ _ _ => Finset.Subset.refl _) 0 hF (a:=1/L^2) (by positivity)
  have hn (t : GridTag) (ht : t ∈ J) :
      ((gridLabels t).card:ℝ) ≤ (1/L^2 * (2:ℝ)^t.1)^2 := by
    let s := (2:ℝ)^t.1
    let x := (t.2.2.1.card:ℝ)
    let y := (t.2.2.2.card:ℝ)
    have hx : x ≤ L^4*s := (cell_population hmax (mem_gridTags.mp (hJ ht)).2.1).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
    have hy : y ≤ L^4*s := (cell_population hmax (mem_gridTags.mp (hJ ht)).2.2).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
    have hmin : min x y ≤ s/L^8 := by
      dsimp only [s,x,y]
      exact_mod_cast hthin t ht
    have hxy : x*y ≤ (s/L^8)*(L^4*s) := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy] at hmin
        exact mul_le_mul hmin hy (by dsimp [y]; positivity) (by dsimp [s]; positivity)
      rw [min_eq_right hyx] at hmin
      rw [mul_comm x y]
      exact mul_le_mul hmin hx (by dsimp [x]; positivity) (by dsimp [s]; positivity)
    have he : (s/L^8)*(L^4*s) = (1/L^2*s)^2 := by field_simp
    simpa only [gridLabels,Finset.card_product,Nat.cast_mul] using hxy.trans_eq he
  have hw (t : GridTag) (ht : t ∈ J) :
      ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ) ≤ 1/L^2*(2:ℝ)^t.1 := by
    rw [one_div,mul_comm _ ((2:ℝ)^t.1),← div_eq_mul_inv]
    exact (hthin t ht).trans (div_le_div_of_nonneg_left (by positivity) hLsq hpow)
  have hk (t : GridTag) (ht : t ∈ J) :
      1 ≤ 1/L^2*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 1/L^2*(2:ℝ)^t.1 := by
    rw [one_div,mul_comm _ ((2:ℝ)^t.1),← div_eq_mul_inv]
    exact ⟨(le_div_iff₀ hLsq).mpr (by simpa using (hlarge t ht).1),
      (le_div_iff₀ hLsq).mpr (hlarge t ht).2⟩
  have hh := hpart hn hw hk
  have hratio : (1+Real.log A.card)/L^2 ≤ 1 := by
    apply (div_le_iff₀ hLsq).mpr
    rw [one_mul]
    exact hlog.trans (by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ L by linarith)
      simpa only [mul_one,pow_two] using this)
  apply hh.trans
  simp only [pow_zero,div_one]
  let C' : ℝ := 32*(10*(8*(C:ℝ)+7))*(A.card:ℝ)^2
  calc
    _ = C'*((1+Real.log A.card)/L^2) := by dsimp only [C']; ring
    _ ≤ C'*1 := mul_le_mul_of_nonneg_left hratio (by dsimp only [C']; positivity)
    _ = _ := mul_one _
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_family {ι : Type*} [DecidableEq ι] {C : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hsep : Separated A) (J : Finset ι)
    (Q Y V B : ι → Finset Label) (F : ι → Circle → Finset Link)
    (a s : ι → ℝ) (H K : ι → ℕ)
    (hQ : ∀ i ∈ J, Q i ⊆ A ×ˢ A) (hK : ∀ i ∈ J, Contacts.ConicCap A (K i))
    (hR : ∀ i ∈ J, ∀ z, Ready (A ×ˢ A) z (F i z))
    (hF : ∀ i ∈ J, ∀ z, F i z ⊆ Q i ×ˢ Q i)
    (hs : ∀ i ∈ J, 0 < s i) (ha : ∀ i ∈ J, 1 ≤ a i*s i)
    (hN : ∀ i ∈ J, ((incidentLabels (Q i) (F i)).card:ℝ) ≤ (a i*s i)^2)
    (hh : ∀ i ∈ J, (H i:ℝ) ≤ a i*s i) (hk : ∀ i ∈ J, (K i:ℝ) ≤ a i*s i)
    (he : ∀ i ∈ J, ∀ z, ∀ e ∈ F i z, s i/8 ≤ span e ∧
      (carried (incidentLabels (Q i) (F i)) true (motion true e.1 e.2)).card ≤ H i)
    (hc : ∀ i ∈ J, incidentLabels (Q i) (F i) ⊆ (Y i ∪ V i) ∪ B i) :
    ∃ F', (∀ i z, F' i z ⊆ F i z) ∧
      (∀ i ∈ J, (incidentLabels (Q i) (F' i)).card ≤ 2*(B i).card) ∧
      familyWeight J F ≤ familyWeight J F'+
        (20*(8*(C:ℝ)+7))*(∑ i ∈ J, a i*((Y i).card+(V i).card)) := by
  classical
  let S := fun i => incidentLabels (Q i) (F i)
  have hS (i : ι) (hi : i ∈ J) : S i ⊆ A ×ˢ A := (Finset.filter_subset ..).trans (hQ i hi)
  have he' (i : ι) (hi : i ∈ J) (z : Circle) (e : Link) (h : e ∈ F i z) :
      e.1 ∈ S i ∧ e.2 ∈ S i ∧ s i/8 ≤ span e ∧
        (carried (S i) true (motion true e.1 e.2)).card ≤ H i := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hF i hi z h)
    exact ⟨Finset.mem_filter.mpr ⟨h₁,z,e,h,Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨h₂,z,e,h,Or.inr rfl⟩,he i hi z e h⟩
  obtain ⟨I,hI,hi,hcost⟩ :=
    CellDegree.thin_family hC A hsep J S Y V B F a s H K hS hK hR hs ha hN hh hk he' hc
  let G := fun i z => if i ∈ I then F i z else ∅
  have hG (i : ι) (z : Circle) : G i z ⊆ F i z := by
    by_cases h : i ∈ I
    · simp [G,h]
    simp [G,h]
  have hcard (i : ι) (hj : i ∈ J) : (incidentLabels (Q i) (G i)).card ≤ 2*(B i).card := by
    by_cases h : i ∈ I
    · simpa only [G,ite_eq_left h] using hi i h
    simp [G,h,incidentLabels]
  have hsame : familyWeight J G = familyWeight I F := by
    unfold familyWeight
    apply congrArg weight
    funext z
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      by_cases h : i ∈ I
      · exact Finset.mem_biUnion.mpr ⟨i,h,by simpa only [G,ite_eq_left h] using he⟩
      simp [G,h] at he
    intro he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,hI hi,by simpa only [G,ite_eq_left hi] using he⟩
  refine ⟨G,hG,hcard,?_⟩
  rw [hsame]
  exact (familyWeight_split J I ((A ×ˢ A) ×ˢ (A ×ˢ A)) F hI
    (fun i hi z => (hR i hi z).1.sub)).trans (add_le_add le_rfl hcost)
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem familyWeight_recombine_loss {ι : Type*} (J : Finset ι) (Q : Finset Link)
    (U V G H : ι → Circle → Finset Link)
    (hU : ∀ i ∈ J, ∀ z, U i z ⊆ Q) (hV : ∀ i ∈ J, ∀ z, V i z ⊆ Q)
    (hG : ∀ i ∈ J, ∀ z, G i z ⊆ U i z) (hH : ∀ i ∈ J, ∀ z, H i z ⊆ V i z)
    {a b : ℝ} (ha : familyWeight J U ≤ familyWeight J G+a)
    (hb : familyWeight J V ≤ familyWeight J H+b) :
    familyWeight J (fun i z => U i z ∪ V i z) ≤
      familyWeight J (fun i z => G i z ∪ H i z)+a+b := by
  classical
  let W := fun (F : ι → Circle → Finset Link) z => J.biUnion (fun i => F i z)
  let c := fun (F : ι → Circle → Finset Link) z => ((W F z).card:ℝ)
  let union := fun (F K : ι → Circle → Finset Link) i z => F i z ∪ K i z
  have hmono {F K : ι → Circle → Finset Link} (h : ∀ i ∈ J, ∀ z, F i z ⊆ K i z) (z : Circle) :
      W F z ⊆ W K z := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,hi,h i hi z he⟩
  have hbound (F : ι → Circle → Finset Link) (h : ∀ i ∈ J, ∀ z, F i z ⊆ Q) : Bnd (c F) :=
    Bnd.count (fun z _ he => by
      obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
      exact h i hi z he)
  have hG' : ∀ i ∈ J, ∀ z, G i z ⊆ Q := fun i hi z => (hG i hi z).trans (hU i hi z)
  have hH' : ∀ i ∈ J, ∀ z, H i z ⊆ Q := fun i hi z => (hH i hi z).trans (hV i hi z)
  have hUV := hbound (union U V) (fun i hi z => Finset.union_subset (hU i hi z) (hV i hi z))
  have hGH := hbound (union G H) (fun i hi z => Finset.union_subset (hG' i hi z) (hH' i hi z))
  have hcard (F K : ι → Circle → Finset Link) (z : Circle) :
      c (union F K) z+((W F z ∩ W K z).card:ℝ) = c F z+c K z := by
    change ((J.biUnion (fun i => F i z ∪ K i z)).card:ℝ)+
      ((W F z ∩ W K z).card:ℝ) = (W F z).card+(W K z).card
    rw [Finset.biUnion_union]
    exact_mod_cast Finset.card_union_add_card_inter (W F z) (W K z)
  have hpoint (z : Circle) : c (union U V) z+c G z+c H z ≤ c (union G H) z+c U z+c V z := by
    have hle : ((W G z ∩ W H z).card:ℝ) ≤ ((W U z ∩ W V z).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (hmono hG z) (hmono hH z))
    linarith only [hcard U V z,hcard G H z,hle]
  have hp := angleMean.mono ((hUV.add (hbound G hG')).add (hbound H hH'))
    ((hGH.add (hbound U hU)).add (hbound V hV)) hpoint
  rw [angleMean.add (hUV.add (hbound G hG')) (hbound H hH'),
    angleMean.add hUV (hbound G hG'),angleMean.add (hGH.add (hbound U hU)) (hbound V hV),
    angleMean.add hGH (hbound U hU)] at hp
  change familyWeight J (union U V)+familyWeight J G+familyWeight J H ≤
    familyWeight J (union G H)+familyWeight J U+familyWeight J V at hp
  change familyWeight J (union U V) ≤ familyWeight J (union G H)+a+b
  linarith only [hp,ha,hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_two_families {ι : Type*} (J : Finset ι) (Q : ι → Finset Label)
    (U V G H : ι → Circle → Finset Link) (B₁ B₂ : ι → Finset Label) (j : ℕ)
    (hU : ∀ i ∈ J, ∀ z, U i z ⊆ Q i ×ˢ Q i) (hV : ∀ i ∈ J, ∀ z, V i z ⊆ Q i ×ˢ Q i)
    (hG : ∀ i ∈ J, ∀ z, G i z ⊆ U i z) (hH : ∀ i ∈ J, ∀ z, H i z ⊆ V i z)
    (h₁ : ∀ i ∈ J, (incidentLabels (Q i) (G i)).card ≤ 2*(B₁ i).card)
    (h₂ : ∀ i ∈ J, (incidentLabels (Q i) (H i)).card ≤ 2*(B₂ i).card)
    (hb₁ : ∀ i ∈ J, 8*(2^j*(B₁ i).card) ≤ (Q i).card)
    (hb₂ : ∀ i ∈ J, 8*(2^j*(B₂ i).card) ≤ (Q i).card)
    {a b : ℝ} (ha : familyWeight J U ≤ familyWeight J G+a)
    (hb : familyWeight J V ≤ familyWeight J H+b) :
    CellSparse J Q (fun i z => G i z ∪ H i z) (j+1) ∧
      familyWeight J (fun i z => U i z ∪ V i z) ≤
        familyWeight J (fun i z => G i z ∪ H i z)+a+b := by
  classical
  refine ⟨recombine_halved J Q G H B₁ B₂ j
    (fun i hi z => (hG i hi z).trans (hU i hi z)) (fun i hi z => (hH i hi z).trans (hV i hi z))
    h₁ h₂ hb₁ hb₂,?_⟩
  let W := J.biUnion (fun i => Q i ×ˢ Q i)
  have hin (i : ι) (hi : i ∈ J) : Q i ×ˢ Q i ⊆ W :=
    fun _ he => Finset.mem_biUnion.mpr ⟨i,hi,he⟩
  exact familyWeight_recombine_loss J W U V G H
    (fun i hi z => (hU i hi z).trans (hin i hi)) (fun i hi z => (hV i hi z).trans (hin i hi))
    hG hH ha hb
end Diameter100.Iteration
namespace Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_density_band {b x : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    ∃ j : ℕ, b*(1/2:ℝ)^j ≤ x ∧ x < 2*(b*(1/2:ℝ)^j) := by
  have hb' := hx.trans_le hb
  have he : ∃ j : ℕ, b*(1/2:ℝ)^j ≤ x := by
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (x:=x/b) (by positivity) (by norm_num : (1/2:ℝ) < 1)
    exact ⟨j,by linarith only [(lt_div_iff₀ hb').mp hj]⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  generalize hj : Nat.find he = j
  cases j with
  | zero => simpa only [pow_zero,mul_one] using (show x < 2*b by linarith)
  | succ j =>
    have hn : ¬ b*(1/2:ℝ)^j ≤ x := Nat.find_min he (by omega)
    have hh : 2*(b*(1/2:ℝ)^(j+1)) = b*(1/2:ℝ)^j := by rw [pow_succ]; ring
    calc
      x < b*(1/2:ℝ)^j := lt_of_not_ge hn
      _ = _ := hh.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def densityIndex (b x : ℝ) : ℕ := by
  classical
  exact if h : 0 < x ∧ x ≤ b then (exists_density_band h.1 h.2).choose else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityIndex_spec {b x : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    b*(1/2:ℝ)^(densityIndex b x) ≤ x ∧ x < 2*(b*(1/2:ℝ)^(densityIndex b x)) := by
  classical
  simpa only [densityIndex,dite_eq_left (show 0 < x ∧ x ≤ b from ⟨hx,hb⟩)] using
    (exists_density_band hx hb).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def gridDensityCode (A : Finset Plane) (t : GridTag) : ℕ × ℕ :=
  (densityIndex (2*density A) ((t.2.2.1.card:ℝ)/(2:ℝ)^t.1),
    densityIndex (2*density A) ((t.2.2.2.card:ℝ)/(2:ℝ)^t.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gridDensityCode_spec {A : Finset Plane} (hA : Maximal A) {J : Finset ℕ}
    {t : GridTag} (ht : t ∈ gridTags A J) :
    let s := (2:ℝ)^t.1
    let u := (2*density A)*(1/2:ℝ)^(gridDensityCode A t).1
    let v := (2*density A)*(1/2:ℝ)^(gridDensityCode A t).2
    u*s ≤ t.2.2.1.card ∧ (t.2.2.1.card:ℝ) < 2*u*s ∧
    v*s ≤ t.2.2.2.card ∧ (t.2.2.2.card:ℝ) < 2*v*s := by
  have hm := mem_gridTags.mp ht
  have hn {i : ℕ} {g : Shift} {X : Finset Plane} (h : X ∈ cells A g i) : 0 < X.card := by
    obtain ⟨x,hx,rfl⟩ := mem_cells.mp h
    exact Finset.card_pos.mpr ⟨x,self_cell hx g i⟩
  have hs : 0 < (2:ℝ)^t.1 := by positivity
  have hx := densityIndex_spec (div_pos (Nat.cast_pos.mpr (hn hm.2.1)) hs)
    (cell_density hA _ _ _ hm.2.1)
  have hy := densityIndex_spec (div_pos (Nat.cast_pos.mpr (hn hm.2.2)) hs)
    (cell_density hA _ _ _ hm.2.2)
  exact ⟨(le_div_iff₀ hs).mp hx.1,(div_lt_iff₀ hs).mp hx.2,
    (le_div_iff₀ hs).mp hy.1,(div_lt_iff₀ hs).mp hy.2⟩
end Diameter100.Dyadic
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def densityGridBin (A : Finset Plane) (E : Circle → Finset Link)
    (G : Finset GridTag) (i j : ℕ) : Bin where
  Index := GridTag
  cells := G.filter (fun t => gridDensityCode A t = (i,j))
  labels := gridLabels
  start := gridPart A E
  allowed := fun F => ∀ t z, F t z ⊆ gridPart A E t z
  admissible := fun _ _ => Finset.Subset.refl _
  endpoints := fun _ _ _ => gridPart_endpoints
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_densityGridBin {A : Finset Plane} {E : Circle → Finset Link}
    {G : Finset GridTag} {i j : ℕ} {t : GridTag} :
    t ∈ (densityGridBin A E G i j).cells ↔ t ∈ G ∧ gridDensityCode A t = (i,j) :=
  Finset.mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityGridBin_sides {A : Finset Plane} (hA : Maximal A) {E : Circle → Finset Link}
    {G : Finset GridTag} {J : Finset ℕ} (hG : G ⊆ gridTags A J) {i j : ℕ} {t : GridTag}
    (ht : t ∈ (densityGridBin A E G i j).cells) :
    let s := (2:ℝ)^t.1
    let u := (2*density A)*(1/2:ℝ)^i
    let v := (2*density A)*(1/2:ℝ)^j
    u*s ≤ t.2.2.1.card ∧ (t.2.2.1.card:ℝ) < 2*u*s ∧
    v*s ≤ t.2.2.2.card ∧ (t.2.2.2.card:ℝ) < 2*v*s := by
  obtain ⟨ht,hc⟩ := mem_densityGridBin.mp ht
  simpa only [hc] using gridDensityCode_spec hA (hG ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityGrid_cover (A : Finset Plane) (hs : Separated A) (hd : 1 ≤ density A)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z)) (G : Finset GridTag) :
    ∃ (R : Circle → Finset Link) (I : Finset ℕ) (J : ℕ → Finset ℕ),
      (∀ z, R z ⊆ E z) ∧
      weight R ≤ ∑ t ∈ gridTags A (graphLevels A) \ G, weight (gridPart A E t) ∧
      ∀ z, ∀ e ∈ E z, e ∈ R z ∨ ∃ i ∈ I, ∃ j ∈ J i, ∃ u ∈ (densityGridBin A E G i j).cells,
        e ∈ (densityGridBin A E G i j).start u z := by
  classical
  let T := gridTags A (graphLevels A) \ G
  let R := fun z => T.biUnion (fun t => gridPart A E t z)
  let I := G.image (fun t => (gridDensityCode A t).1)
  let J := fun i => (G.filter (fun t => (gridDensityCode A t).1 = i)).image
    (fun t => (gridDensityCode A t).2)
  have hR (z : Circle) : R z ⊆ E z := by
    intro e he
    obtain ⟨t,_,h⟩ := Finset.mem_biUnion.mp he
    exact gridPart_sub A E t z h
  refine ⟨R,I,J,hR,?_,?_⟩
  · exact MotionIncidence.weight_cover T ((A ×ˢ A) ×ˢ (A ×ˢ A)) R (gridPart A E)
      (fun z => (hR z).trans (hE z).1.sub)
      (fun t _ z => (gridPart_sub A E t z).trans (hE z).1.sub)
      (fun _ _ he => Finset.mem_biUnion.mp he)
  intro z e he
  rw [← gridPart_partition A hs hd E hE z] at he
  obtain ⟨t,ht,he⟩ := Finset.mem_biUnion.mp he
  by_cases hg : t ∈ G
  · let ij := gridDensityCode A t
    refine Or.inr ⟨ij.1,Finset.mem_image_of_mem _ hg,ij.2,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,rfl⟩),t,
      ?_,he⟩
    exact mem_densityGridBin.mpr ⟨hg,(Prod.eta _).symm⟩
  exact Or.inl (Finset.mem_biUnion.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,hg⟩,he⟩)
end Diameter100.Iteration
namespace Diameter100.Iteration
open scoped Classical
open Diameter100.Dyadic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem densityGridBin_terminal {C K : ℕ} (hC : Klein.RegularIncidence C)
    (A : Finset Plane) (hs : Separated A) (hA : Maximal A) (hK : Contacts.ConicCap A K)
    (E : Circle → Finset Link) (hE : ∀ z, Ready (A ×ˢ A) z (E z))
    (G : Finset GridTag) (hG : G ⊆ gridTags A (graphLevels A))
    (i k j : ℕ) (F : GridTag → Circle → Finset Link)
    (hF : (densityGridBin A E G i k).allowed F)
    (hsp : CellSparse (densityGridBin A E G i k).cells gridLabels F j)
    {L : ℝ} (hL : 1 ≤ L) (hlog : 1+Real.log A.card ≤ L) (htail : L^2 ≤ (2:ℝ)^j)
    (hcap : ∀ t ∈ (densityGridBin A E G i k).cells,
      let d := Real.sqrt (((2*density A)*(1/2:ℝ)^i)*((2*density A)*(1/2:ℝ)^k))
      1 ≤ 2*d*(2:ℝ)^t.1 ∧ (K:ℝ) ≤ 2*d*(2:ℝ)^t.1) :
    familyWeight (densityGridBin A E G i k).cells F ≤
      (128*(10*(8*(C:ℝ)+7)))*(A.card:ℝ)^2*density A*
        (7/8:ℝ)^i*(7/8:ℝ)^k*(7/8:ℝ)^j := by
  classical
  let u := (2*density A)*(1/2:ℝ)^i
  let v := (2*density A)*(1/2:ℝ)^k
  let d := Real.sqrt (u*v)
  let T := (densityGridBin A E G i k).cells
  have hM := density_nonneg A
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdsq : d^2 = u*v := Real.sq_sqrt (by dsimp [u,v]; positivity)
  have hT : T ⊆ gridTags A (graphLevels A) := fun _ ht => hG (mem_densityGridBin.mp ht).1
  have hnum (t : GridTag) (ht : t ∈ T) : ((gridLabels t).card:ℝ) ≤ (2*d*(2:ℝ)^t.1)^2 := by
    let s := (2:ℝ)^t.1
    obtain ⟨_,hx,_,hy⟩ := densityGridBin_sides hA hG ht
    have hm : (t.2.2.1.card:ℝ)*(t.2.2.2.card:ℝ) ≤ (2*u*s)*(2*v*s) :=
      mul_le_mul hx.le hy.le (Nat.cast_nonneg _) (hx.le.trans' (Nat.cast_nonneg _))
    simp only [gridLabels,Finset.card_product,Nat.cast_mul]
    refine hm.trans_eq ?_
    calc (2*u*s)*(2*v*s) = 4*(u*v)*s^2 := by ring
      _ = (2*d*s)^2 := by rw [← hdsq]; ring
  have hplane (t : GridTag) (ht : t ∈ T) :
      ((min t.2.2.1.card t.2.2.2.card : ℕ):ℝ) ≤ 2*d*(2:ℝ)^t.1 := by
    let m : ℝ := (min t.2.2.1.card t.2.2.2.card : ℕ)
    have hm₁ : m ≤ t.2.2.1.card := Nat.cast_le.mpr (min_le_left _ _)
    have hm₂ : m ≤ t.2.2.2.card := Nat.cast_le.mpr (min_le_right _ _)
    have hn : 0 ≤ m := Nat.cast_nonneg _
    have hm := (mul_le_mul hm₁ hm₂ hn (Nat.cast_nonneg _)).trans (by
      simpa only [gridLabels,Finset.card_product,Nat.cast_mul] using hnum t ht)
    by_contra! h
    change 2*d*(2:ℝ)^t.1 < m at h
    have := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos
      (show 0 ≤ 2*d*(2:ℝ)^t.1 by positivity) ((show 0 ≤ 2*d*(2:ℝ)^t.1 by positivity).trans_lt h))
    nlinarith only [hm,this]
  have hd' : d ≤ (2*density A)*(7/8:ℝ)^i*(7/8:ℝ)^k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hpow (m : ℕ) : (1/2:ℝ)^m ≤ ((7/8:ℝ)^m)^2 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ = (2*density A)^2*((1/2:ℝ)^i*(1/2:ℝ)^k) := by dsimp [u,v]; ring
      _ ≤ (2*density A)^2*(((7/8:ℝ)^i)^2*((7/8:ℝ)^k)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hpow i) (hpow k) (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have hj : L/(2:ℝ)^j ≤ (7/8:ℝ)^j := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hp : (2:ℝ)^j ≤ (((7/8:ℝ)^j)*2^j)^2 := by
      rw [← mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    by_contra! h
    have := mul_pos (sub_pos.mpr h) (show 0 < L+(7/8:ℝ)^j*2^j from
      (add_pos_of_pos_of_nonneg) (by linarith) (by positivity))
    nlinarith only [this,htail.trans hp]
  have hbase := terminal_grid_of_degree hC A hs hK E hE T hT F (fun t _ z => hF t z)
    j hsp (show 0 ≤ 2*d by positivity) hnum hplane hcap
  apply hbase.trans
  calc
    _ = (64*(10*(8*(C:ℝ)+7))*(A.card:ℝ)^2)*d*((1+Real.log A.card)/(2:ℝ)^j) := by ring
    _ ≤ (64*(10*(8*(C:ℝ)+7))*(A.card:ℝ)^2)*d*(7/8:ℝ)^j :=
      mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hlog (by positivity)).trans hj) (by positivity)
    _ ≤ (64*(10*(8*(C:ℝ)+7))*(A.card:ℝ)^2)*
        ((2*density A)*(7/8:ℝ)^i*(7/8:ℝ)^k)*(7/8:ℝ)^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by positivity)) (by positivity)
    _ = _ := by ring
end Diameter100.Iteration

