import Mathlib
import Conjectures.Erdos.P1011.VendorShearer
import Conjectures.Erdos.P1011.VendorMolloy
import Conjectures.Erdos.P1011.FinalPart0A

namespace ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
section ProofMeshHelpers
section PM1011FinalPart0
open scoped BigOperators

theorem pm1011_joint_mask_table {Ω L : Type*} [Fintype Ω] [Fintype L] [DecidableEq L]
    (p : Ω→ℝ) (hmass : (∑ x,p x)=1) (o₁ f₁ o₂ f₂ : Ω→L)
    (h₁ : ∀ x,o₁ x≠f₁ x) (h₂ : ∀ x,o₂ x≠f₂ x)
    (hoo : ∀ x,o₁ x≠o₂ x) (hff : ∀ x,f₁ x≠f₂ x) :
    let fair := pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ))
    let q := fun x : Ω×(L→Bool) => p x.1*fair x.2
    pm1011_event_mass q (fun x => pm1011_bit_select (o₁ x.1) (f₁ x.1) x.2) = 1/4 ∧
      pm1011_event_mass q (fun x => pm1011_bit_select (o₁ x.1) (f₁ x.1) x.2 ∧ pm1011_bit_select (o₂ x.1) (f₂ x.1) x.2) =
       (1/16:ℝ)*(1-pm1011_event_mass p (fun x => o₁ x=f₂ x ∨ o₂ x=f₁ x)) := by
  classical
  let fair := pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ))
  let q := fun x : Ω×(L→Bool) => p x.1*fair x.2
  let bad := fun x => o₁ x=f₂ x ∨ o₂ x=f₁ x
  change pm1011_event_mass q (fun x => pm1011_bit_select (o₁ x.1) (f₁ x.1) x.2) = 1/4 ∧
    pm1011_event_mass q (fun x => pm1011_bit_select (o₁ x.1) (f₁ x.1) x.2 ∧ pm1011_bit_select (o₂ x.1) (f₂ x.1) x.2) =
      (1/16:ℝ)*(1-pm1011_event_mass p bad)
  constructor
  · calc
      _ = ∑ x : Ω,p x*pm1011_event_mass fair (pm1011_bit_select (o₁ x) (f₁ x)) :=
        pm1011_event_mass_product p fair (fun x y => pm1011_bit_select (o₁ x) (f₁ x) y)
      _ = ∑ x : Ω,p x*(1/4:ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [pm1011_single_prefixed_mask _ _ (h₁ x)]
      _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]
  · calc
      _ = ∑ x : Ω,p x*pm1011_event_mass fair
          (fun y => pm1011_bit_select (o₁ x) (f₁ x) y ∧ pm1011_bit_select (o₂ x) (f₂ x) y) :=
        pm1011_event_mass_product p fair (fun x y => pm1011_bit_select (o₁ x) (f₁ x) y ∧ pm1011_bit_select (o₂ x) (f₂ x) y)
      _ = (1/16:ℝ)*pm1011_event_mass p (fun x => ¬bad x) := by
        have hh : (1/16:ℝ)*pm1011_event_mass p (fun x => ¬bad x) =
          ∑ x : Ω,(1/16:ℝ)*(@ite ℝ (¬bad x) (Classical.propDecidable _) (p x) 0) := by
          unfold pm1011_event_mass
          rw [Finset.mul_sum]
        rw [hh]
        apply Finset.sum_congr rfl
        intro x hx
        calc
          _ = p x*(if bad x then 0 else 1/16) :=
            congrArg (fun z : ℝ => p x*z) (pm1011_pair_prefixed_mask _ _ _ _ (h₁ x) (h₂ x) (hoo x) (hff x))
          _ = _ := by by_cases he : bad x <;> simp [he,mul_comm]
      _ = _ := by rw [pm1011_event_mass_complement,hmass]

theorem pm1011_spread_law_weighted_action {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V)
    (C : Finset (Finset V)) (p : Finset V→ℝ) (lam hazard : V→ℝ) (D B ξ : ℝ)
    (hp : ∀ J∈C, 0 ≤ p J) (hmass : (∑ J∈C,p J)=1)
    (hlam : ∀ w∈U, 0 ≤ lam w)
    (hsets : ∀ J∈C, J ⊆ U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧
      (∀ w∈U, ((N w∩J).card:ℝ) ≤ B*D))
    (hhaz : ∀ u∈U, hazard u ≤ ∑ J∈C, if u∈J then p J else 0)
    (hgoal : ξ*D ≤ ∑ w∈U, lam w * ∑ u∈N w∩U,hazard u) :
    ∃ J : Finset V, J⊆U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧
      ξ*D ≤ ∑ w∈U,lam w*min ((N w∩J).card:ℝ) (B*D) := by
  classical
  let X := fun J : Finset V => fun w => min ((N w∩J).card:ℝ) (B*D)
  let score := fun J => ∑ w∈U,lam w*X J w
  have hx (J : Finset V) (hJ : J∈C) (w : V) (hw : w∈U) :
      X J w = ∑ u∈N w∩U, if u∈J then (1:ℝ) else 0 := by
    change min ((N w∩J).card:ℝ) (B*D) = _
    rw [min_eq_left ((hsets J hJ).2.2 w hw), ← Finset.sum_filter]
    have he : (N w∩U).filter (fun u => u∈J) = N w∩J := by
      ext u
      constructor
      · intro hu
        obtain ⟨hu',huj⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu').1,huj⟩
      · intro hu
        obtain ⟨hun,huj⟩ := Finset.mem_inter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hun,(hsets J hJ).1 huj⟩,huj⟩
    rw [he]
    simp
  have hmean :
      (∑ J∈C,p J*score J) = ∑ w∈U,lam w * ∑ u∈N w∩U, ∑ J∈C, if u∈J then p J else 0 := by
    calc
      _ = ∑ J∈C, ∑ w∈U, lam w*(p J*X J w) := by
        apply Finset.sum_congr rfl
        intro J hJ
        change p J*(∑ w∈U,lam w*X J w) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        ring
      _ = ∑ w∈U, ∑ J∈C, lam w*(p J*X J w) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [← Finset.mul_sum]
        apply congrArg (fun z : ℝ => lam w*z)
        calc
          _ = ∑ J∈C, ∑ u∈N w∩U, if u∈J then p J else 0 := by
            apply Finset.sum_congr rfl
            intro J hJ
            rw [hx J hJ w hw,Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u hu
            by_cases hm : u∈J <;> simp [hm]
          _ = _ := Finset.sum_comm
  have hh : (∑ w∈U, lam w*∑ u∈N w∩U,hazard u) ≤ ∑ J∈C,p J*score J := by
    rw [hmean]
    apply Finset.sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ (hlam w hw)
    apply Finset.sum_le_sum
    intro u hu
    exact hhaz u (Finset.mem_inter.mp hu).2
  obtain ⟨J,hJ,hj⟩ := pm1011_finite_expectation_select C p score hp hmass _ (hgoal.trans hh)
  exact ⟨J,(hsets J hJ).1,(hsets J hJ).2.1,hj⟩

noncomputable def pm1011_valid_spread_choices {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V) (cap : ℝ) : Finset (Finset V) := by
  classical
  exact U.powerset.filter (fun J =>
    (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧ (∀ w∈U,((N w∩J).card:ℝ)≤cap))

theorem pm1011_valid_spread_choices_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U J : Finset V) (cap : ℝ) :
    J∈pm1011_valid_spread_choices G N U cap ↔
      J⊆U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧ (∀ w∈U,((N w∩J).card:ℝ)≤cap) := by
  classical
  simp [pm1011_valid_spread_choices]

theorem pm1011_mixture_spread_expectation {V Ω : Type*} [DecidableEq V] [Fintype Ω]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V) (D B ξ : ℝ)
    (p : Ω→ℝ) (P : Ω→Finset V→ℝ) (lam hazard : V→ℝ)
    (hp : ∀ x,0≤p x) (hpSum : (∑ x,p x)=1) (hlam : ∀ w∈U,0≤lam w)
    (hP : ∀ x,∀ J∈pm1011_valid_spread_choices G N U (B*D),0≤P x J)
    (hPSum : ∀ x,(∑ J∈pm1011_valid_spread_choices G N U (B*D),P x J)=1)
    (hhaz : ∀ u∈U,hazard u ≤ ∑ x,p x*∑ J∈pm1011_valid_spread_choices G N U (B*D),if u∈J then P x J else 0)
    (hgoal : ξ*D ≤ ∑ w∈U,lam w*∑ u∈N w∩U,hazard u) :
    ∃ J : Finset V,J⊆U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧
      ξ*D ≤ ∑ w∈U,lam w*min ((N w∩J).card:ℝ) (B*D) := by
  classical
  let C := pm1011_valid_spread_choices G N U (B*D)
  let Q := fun J => ∑ x,p x*P x J
  have hQ (J : Finset V) (hJ : J∈C) : 0≤Q J :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hP x J hJ))
  have hQSum : ∑ J∈C,Q J=1 := by
    dsimp [Q]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x,p x*(∑ J∈C,P x J) :=
        Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ x,p x := by simp [C,hPSum]
      _ = _ := hpSum
  have heq (u : V) : (∑ J∈C,if u∈J then Q J else 0) =
      ∑ x,p x*∑ J∈C,if u∈J then P x J else 0 := by
    calc
      _ = ∑ J∈C,∑ x,p x*(if u∈J then P x J else 0) := by
        apply Finset.sum_congr rfl
        intro J hJ
        by_cases hu : u∈J <;> simp [Q,hu]
      _ = ∑ x,∑ J∈C,p x*(if u∈J then P x J else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  exact pm1011_spread_law_weighted_action G N U C Q lam hazard D B ξ hQ hQSum hlam
    (fun J hJ => (pm1011_valid_spread_choices_mem G N U J (B*D)).mp hJ)
    (fun u hu => (hhaz u hu).trans (heq u).symm.le) hgoal

theorem pm1011_sample_mask_local_law {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U M : Finset V) (hMU : M⊆U)
    (cap : ℝ) (hcap : 0≤cap) (f : ℕ→ℝ)
    (hLocal : ∃ P : Finset V→ℝ, (∀ J∈U.powerset,0≤P J) ∧ (∑ J∈U.powerset,P J)=1 ∧
      (∀ J∈U.powerset,0<P J → J⊆M ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v)) ∧
      (∀ u∈M,f (N u∩M).card ≤ ∑ J∈U.powerset,if u∈J then P J else 0)) :
    (by
      classical
      exact ∃ P : Finset V→ℝ,
        let C := pm1011_valid_spread_choices G N U cap
        (∀ J∈C,0≤P J) ∧ (∑ J∈C,P J)=1 ∧
          (∀ w∈U, (if (∀ w∈U,((N w∩M).card:ℝ)≤cap) ∧ w∈M then f (N w∩M).card else 0)
            ≤ ∑ J∈C,if w∈J then P J else 0)) := by
  classical
  let C := pm1011_valid_spread_choices G N U cap
  have hC : C⊆U.powerset := Finset.filter_subset _ _
  by_cases hGood : ∀ w∈U,((N w∩M).card:ℝ)≤cap
  · obtain ⟨P,hP0,hPS,hSupp,hMarg⟩ := hLocal
    have hzero (J : Finset V) (hJ : J∈U.powerset) (hJC : J∉C) : P J=0 := by
      by_contra h
      have hp : 0<P J := lt_of_le_of_ne (hP0 J hJ) (Ne.symm h)
      obtain ⟨hJM,hJI⟩ := hSupp J hJ hp
      apply hJC
      apply (pm1011_valid_spread_choices_mem G N U J cap).2
      refine ⟨hJM.trans hMU,hJI,?_⟩
      intro w hw
      have hh : N w∩J⊆N w∩M := fun u hu =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,hJM (Finset.mem_inter.mp hu).2⟩
      have hCard : ((N w∩J).card:ℝ)≤((N w∩M).card:ℝ) := by exact_mod_cast Finset.card_le_card hh
      exact hCard.trans (hGood w hw)
    refine ⟨P,fun J hJ=>hP0 J (hC hJ),?_,?_⟩
    · have he := Finset.sum_eq_of_subset hC P hzero
      exact he.trans hPS
    · intro w hw
      by_cases hwm : w∈M
      · rw [if_pos ⟨hGood,hwm⟩]
        have he : (∑ J∈C,if w∈J then P J else 0) = ∑ J∈U.powerset,if w∈J then P J else 0 := by
          apply Finset.sum_eq_of_subset hC _
          intro J hJ hJC
          simp [hzero J hJ hJC]
        rw [he]
        exact hMarg w hwm
      · simp only [hwm,and_false,if_false]
        exact Finset.sum_nonneg (fun J hJ => by
          by_cases hj : w∈J <;> simp [hj,hP0 J (hC hJ)])
  · let P := fun J : Finset V => if J=∅ then (1:ℝ) else 0
    have he : (∅ : Finset V)∈C := (pm1011_valid_spread_choices_mem G N U _ cap).2
      ⟨Finset.empty_subset _,by simp,by intro w hw; simpa using hcap⟩
    refine ⟨P,?_ ,?_ ,?_⟩
    · intro J hJ
      by_cases h : J=∅ <;> simp [P,h]
    · rw [Finset.sum_eq_single_of_mem ∅ he]
      · simp [P]
      · intro J _ hJ
        simp [P,hJ]
    · intro w hw
      simp only [hGood,false_and,if_false]
      exact Finset.sum_nonneg (fun J hJ => by
        by_cases hj : w∈J <;> by_cases heq : J=∅ <;> simp [P,hj,heq])

open scoped BigOperators

def pm1011_spread_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V) (cap : ℝ) (hazard : V→ℝ) : Prop :=
  ∃ C : Finset (Finset V), ∃ p : Finset V→ℝ,
    (∀ J∈C, 0≤p J) ∧ (∑ J∈C,p J)=1 ∧
    (∀ J∈C, J⊆U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧ (∀ u∈U,((N u∩J).card:ℝ)≤cap)) ∧
    (∀ u∈U,hazard u ≤ ∑ J∈C,if u∈J then p J else 0)

theorem pm1011_spread_bound_action {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V) (D B ξ : ℝ)
    (lam hazard : V→ℝ) (hNsub : ∀ u,N u⊆U)
    (hLam0 : ∀ u∈U,0≤lam u) (hLaw : pm1011_spread_bound G N U (B*D) hazard)
    (hGain : ξ*D ≤ ∑ u∈U,lam u * ∑ v∈N u,hazard v) :
    ∃ J : Finset V, J⊆U ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v) ∧
      ξ*D ≤ ∑ u∈U,lam u*min ((N u∩J).card:ℝ) (B*D) := by
  obtain ⟨C,p,hp,hmass,hsets,hhaz⟩ := hLaw
  apply pm1011_spread_law_weighted_action G N U C p lam hazard D B ξ hp hmass hLam0 hsets hhaz
  convert hGain using 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.inter_eq_left.mpr (hNsub u)]

theorem pm1011_sym_neighbor_exposure {V : Type*} [DecidableEq V]
    (U : Finset V) (N : V→Finset V) (hNsub : ∀ u,N u⊆U)
    (hsym : ∀ u v,v∈N u ↔ u∈N v) (lam r : V→ℝ) :
    (∑ w∈U, lam w*∑ u∈N w,r u) = ∑ u∈U,(∑ w∈N u,lam w)*r u := by
  classical
  calc
    _ = ∑ w∈U, ∑ u∈U, if u∈N w then lam w*r u else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mul_sum]
      exact pm1011_neighborhood_sum_indicator U (N w) (hNsub w) (fun u => lam w*r u)
    _ = ∑ u∈U, ∑ w∈U, if u∈N w then lam w*r u else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [hsym _ u]
      rw [← pm1011_neighborhood_sum_indicator U (N u) (hNsub u),Finset.sum_mul]

theorem pm1011_affine_spread_hazard_sum {V : Type*} [DecidableEq V]
    (U : Finset V) (N : V→Finset V) (hNsub : ∀ u,N u⊆U)
    (hsym : ∀ u v,v∈N u ↔ u∈N v) (lam r : V→ℝ) (D k : ℝ) :
    (∑ w∈U,lam w*∑ u∈N w,(99/100:ℝ)/k*(2-(((N u).card:ℝ)-r u)/D)) =
      ((99/100:ℝ)/k) * ((∑ w∈U,lam w*((N w).card:ℝ)) +
        (∑ w∈U,lam w*∑ u∈N w,(1-((N u).card:ℝ)/D)) +
          (∑ u∈U,(∑ w∈N u,lam w)*r u)/D) := by
  classical
  rw [← pm1011_sym_neighbor_exposure U N hNsub hsym lam r]
  have hu (u : V) : 2-(((N u).card:ℝ)-r u)/D =
      1+(1-((N u).card:ℝ)/D)+r u/D := by ring
  let A := (99/100:ℝ)/k
  have hR (w : V) : (∑ u∈N w, (2-(((N u).card:ℝ)-r u)/D)) =
      ((N w).card:ℝ)+(∑ u∈N w,(1-((N u).card:ℝ)/D))+(∑ u∈N w,r u)/D := by
    simp_rw [hu,Finset.sum_add_distrib]
    rw [←Finset.sum_div]
    simp
  calc
    _ = ∑ w∈U,A*(lam w*(∑ u∈N w, (2-(((N u).card:ℝ)-r u)/D))) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← Finset.mul_sum]
      dsimp [A]
      ring
    _ = A*(∑ w∈U,lam w*(∑ u∈N w, (2-(((N u).card:ℝ)-r u)/D))) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by
      apply congrArg (fun z : ℝ => A*z)
      simp only [hR,mul_add,Finset.sum_add_distrib,←mul_div_assoc,←Finset.sum_div]

theorem pm1011_weighted_actions_of_two_spread_laws {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V→Finset V) (U S : Finset V) (hSU : S⊆U)
    (D k B C : ℝ) (hD : 0<D) (hk : 0<k) (hB : 0≤B)
    (hsizeL : (4/10:ℝ)*k*D ≤ (U.card:ℝ)) (hsizeU : (U.card:ℝ) ≤ (51/100:ℝ)*k*D)
    (hNsub : ∀ u,N u⊆U) (hsym : ∀ u v,v∈N u ↔ u∈N v)
    (hInd : ∀ x,∀ u∈N x,∀ v∈N x,¬G.Adj u v)
    (hdeg : ∀ u∈U, ((N u).card:ℝ)≤D)
    (hSdeg : ∀ u∈S, (999/1000:ℝ)*D≤((N u).card:ℝ))
    (hPlain : pm1011_spread_bound G N U (B*D) (fun u => (99/100:ℝ)/k*(2-((N u).card:ℝ)/D)))
    (hPriority : ∀ lam : V→ℝ, (∀ u,0≤lam u) →
      (∀ J⊆U,(∀ u∈J,∀ v∈J,¬G.Adj u v) → (∑ u∈J,lam u)≤C/k) →
      D^2/5 ≤ (∑ w∈U,lam w*∑ x∈U,if B*D≤((N w∩N x).card:ℝ) then ((N w∩N x).card:ℝ) else 0) →
      ∃ r : V→ℝ, D^2/16 ≤ (∑ u∈U,(∑ w∈N u,lam w)*r u) ∧
        pm1011_spread_bound G N U (B*D) (fun u => (99/100:ℝ)/k*(2-(((N u).card:ℝ)-r u)/D))) :
    pm1011_weighted_actions G N U S D B (C/k) ((104/100:ℝ)/k) := by
  classical
  intro lam hlam hOff hMass
  let d := fun u => ((N u).card:ℝ)
  let E := ∑ w∈U,lam w*∑ u∈N w,(1-d u/D)
  let L := ∑ w∈U,lam w*d w
  have hL : (999/1000:ℝ)*D ≤ L := by
    calc
      _ = ∑ w∈U,lam w*((999/1000:ℝ)*D) := by rw [← Finset.sum_mul,hMass,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        by_cases h : w∈S
        · exact mul_le_mul_of_nonneg_left (hSdeg w h) (hlam w)
        · simp [hOff w h]
  have hE : 0≤E := by
    apply Finset.sum_nonneg
    intro w hw
    apply mul_nonneg (hlam w)
    apply Finset.sum_nonneg
    intro u hu
    exact sub_nonneg.mpr ((div_le_iff₀ hD).2 (by simpa [d] using hdeg u (hNsub w hu)))
  by_cases hDiff : ∀ J⊆U,(∀ u∈J,∀ v∈J,¬G.Adj u v) → (∑ u∈J,lam u)≤C/k
  · right
    by_cases hBig : (1/10:ℝ)*D≤E
    · apply pm1011_spread_bound_action G N U D B _ lam _ hNsub (fun u _=>hlam u) hPlain
      have he := pm1011_affine_spread_hazard_sum U N hNsub hsym lam (fun _=>0) D k
      simp only [sub_zero,mul_zero,Finset.sum_const_zero,zero_div,add_zero] at he
      rw [he]
      change ((104/100:ℝ)/k)*D ≤ ((99/100:ℝ)/k)*(L+E)
      field_simp [hk.ne']
      linarith
    · have hkl : (899/1000:ℝ)*D ≤ L-E := by linarith only [hL,lt_of_not_ge hBig]
      have hRows (w : V) : (∑ x∈U,((N w∩N x).card:ℝ)) = D*(d w-∑ u∈N w,(1-d u/D)) := by
        rw [pm1011_codegree_rows U N hNsub hsym]
        simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [←Finset.sum_div]
        dsimp [d]
        field_simp [hD.ne']; ring
      have hTotal : (∑ w∈U,lam w*∑ x∈U,((N w∩N x).card:ℝ))=D*(L-E) := by
        simp_rw [hRows]
        dsimp [L,E]
        rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        ring
      have hFull : ((12/10:ℝ)*D/k)*(U.card:ℝ)+D^2/5 ≤
          ∑ w∈U,lam w*∑ x∈U,((N w∩N x).card:ℝ) := by
        rw [hTotal]
        calc
          _ ≤ ((12/10:ℝ)*D/k)*((51/100:ℝ)*k*D)+D^2/5 := by
            have hs := mul_le_mul_of_nonneg_left hsizeU (by positivity : 0 ≤ (12/10:ℝ)*D/k)
            linarith only [hs]
          _ ≤ (899/1000:ℝ)*D^2 := by field_simp [hk.ne']; nlinarith
          _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hkl hD.le]
      rcases pm1011_uniform_or_macro U lam (fun w x => ((N w∩N x).card:ℝ)) (B*D)
        ((12/10:ℝ)*D/k) (D^2/5) (mul_nonneg hB hD.le) (fun w _=>hlam w) hFull with ⟨x,hx,hxSpec⟩ | hMacro
      · exact ⟨N x,hNsub x,hInd x,by
          apply le_trans _ hxSpec
          calc
            _ = (104/100:ℝ)*D/k := by ring
            _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hk.le⟩
      · obtain ⟨r,hr,hLaw⟩ := hPriority lam hlam hDiff hMacro
        apply pm1011_spread_bound_action G N U D B _ lam _ hNsub (fun u _=>hlam u) hLaw
        rw [pm1011_affine_spread_hazard_sum U N hNsub hsym]
        change ((104/100:ℝ)/k)*D ≤ ((99/100:ℝ)/k)*
          (L+E+(∑ u∈U,(∑ w∈N u,lam w)*r u)/D)
        have hcert : (1/16:ℝ)*D≤(∑ u∈U,(∑ w∈N u,lam w)*r u)/D := by
          apply (le_div_iff₀ hD).2
          nlinarith only [hr]
        calc
          _ = ((104/100:ℝ)*D)/k := by ring
          _ ≤ ((99/100:ℝ)*(L+E+(∑ u∈U,(∑ w∈N u,lam w)*r u)/D))/k :=
            div_le_div_of_nonneg_right (by linarith only [hD,hL,hE,hcert]) hk.le
          _ = _ := by ring
  · left
    push_neg at hDiff
    obtain ⟨J,hJ,hIndJ,hJmass⟩ := hDiff
    exact ⟨J,hJ,hIndJ,hJmass.le⟩

open scoped BigOperators
open Papers.arxiv_2501_00567

theorem pm1011_induced_shearer_to_ambient {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (U M : Finset V) (hMU : M⊆U) :
    ∃ P : Finset V→ℝ, (∀ J∈U.powerset,0≤P J) ∧ (∑ J∈U.powerset,P J)=1 ∧
      (∀ J∈U.powerset,0<P J → J⊆M ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v)) ∧
      (∀ u∈M,shearerFunc ((G.neighborFinset u∩M).card:ℝ) ≤ ∑ J∈U.powerset,if u∈J then P J else 0) := by
  classical
  let H := G.induce (M : Set V)
  have hH : H.CliqueFree 3 :=
    (SimpleGraph.cliqueFree_induce_iff G (M : Set V) 3).2 (SimpleGraph.CliqueFree.cliqueFreeOn G hG)
  obtain ⟨q,hq,hqMarg⟩ := exists_indepProb_ge_shearerFunc_degree hH
  obtain ⟨hq0,hqSum⟩ := ProbabilityTheory.isProbDist_iff.mp hq
  let lift : (PM1011ShearerGraph.indepSets H)→Finset V := fun I => I.val.map ⟨Subtype.val,Subtype.val_injective⟩
  let P : Finset V→ℝ := fun J => ∑ I : (PM1011ShearerGraph.indepSets H) with lift I = J,q I
  have hLift (I : (PM1011ShearerGraph.indepSets H)) : lift I⊆M := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
    exact u.property
  have hInd (I : (PM1011ShearerGraph.indepSets H)) : ∀ u∈lift I,∀ v∈lift I,¬G.Adj u v := by
    have hp : H.IsIndepSet (I.val : Set (M : Set V)) := (PM1011ShearerGraph.mem_indepSets_iff).mp I.property
    intro u hu v hv huv
    obtain ⟨u',hu',rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := Finset.mem_map.mp hv
    have hne : u'≠v' := fun he => huv.ne (congrArg Subtype.val he)
    exact hp hu' hv' hne huv
  have hMap (I : (PM1011ShearerGraph.indepSets H)) (_ : I∈Finset.univ) : lift I∈U.powerset :=
    Finset.mem_powerset.mpr ((hLift I).trans hMU)
  refine ⟨P,(fun J _ => Finset.sum_nonneg (fun I _ => hq0 I)),?_,?_,?_⟩
  · exact (Finset.sum_fiberwise_of_maps_to hMap q).trans hqSum
  · intro J hJ hjp
    have hNon : (Finset.univ.filter (fun I : (PM1011ShearerGraph.indepSets H) => lift I=J)).Nonempty := by
      by_contra hn
      have hh := Finset.not_nonempty_iff_eq_empty.mp hn
      have hz : P J=0 := by
        change (∑ I ∈ Finset.univ.filter (fun I : (PM1011ShearerGraph.indepSets H) => lift I=J),q I)=0
        rw [hh,Finset.sum_empty]
      exact (ne_of_gt hjp) hz
    obtain ⟨I,hI⟩ := hNon
    have he := (Finset.mem_filter.mp hI).2
    rw [← he]
    exact ⟨hLift I,hInd I⟩
  · intro u hu
    let u' : (M : Set V) := ⟨u,hu⟩
    have hDegree : H.degree u' = (G.neighborFinset u∩M).card :=
      pm1011_induced_degree_card G M u'
    have hmem (I : (PM1011ShearerGraph.indepSets H)) : u∈lift I ↔ u'∈I.val := by
      constructor
      · intro h
        obtain ⟨w,hw,he⟩ := Finset.mem_map.mp h
        have hn : w=u' := Subtype.ext he
        simpa [hn] using hw
      · intro h
        exact Finset.mem_map.mpr ⟨u',h,rfl⟩
    have he : (∑ J∈U.powerset,if u∈J then P J else 0) =
        ∑ I : (PM1011ShearerGraph.indepSets H), if u∈lift I then q I else 0 := by
      rw [←Finset.sum_fiberwise_of_maps_to hMap (fun I => if u∈lift I then q I else 0)]
      apply Finset.sum_congr rfl
      intro J hJ
      by_cases huJ : u∈J
      · simp only [if_pos huJ]
        apply Finset.sum_congr rfl
        intro I hI
        rw [(Finset.mem_filter.mp hI).2,if_pos huJ]
      · simp only [if_neg huJ]
        symm
        apply Finset.sum_eq_zero
        intro I hI
        rw [(Finset.mem_filter.mp hI).2,if_neg huJ]
    rw [he]
    simp_rw [hmem]
    rw [←(PM1011ShearerGraph.indepVertexProb_def H)]
    simpa [hDegree] using hqMarg u'

open scoped BigOperators

theorem pm1011_spread_from_mask_moments {V Ω : Type*} [DecidableEq V] [Fintype Ω]
    (G : SimpleGraph V) (N : V→Finset V) (U : Finset V) (M : Ω→Finset V)
    (D B τ h err : ℝ) (p : Ω→ℝ) (e target hazard : V→ℝ) (f : ℕ→ℝ)
    (hp : ∀ x,0≤p x) (hpSum : (∑ x,p x)=1) (hM : ∀ x,M x⊆U)
    (hcap : 0≤B*D) (hh : 0≤h) (hF : ∀ j,f j ≤ 1)
    (hInclude : ∀ v∈U,pm1011_event_mass p (fun x => v∈M x)=τ)
    (hDegree : ∀ v∈U,
      pm1011_event_mass (fun x => p x*((N v∩M x).card:ℝ)) (fun x=>v∈M x) ≤ τ*(τ*e v))
    (hSlope : ∀ v∈U,∀ j : ℕ, target v + h*(τ*e v-(j:ℝ))≤f j)
    (hBad : pm1011_event_mass p (fun x=>¬∀ v∈U,((N v∩M x).card:ℝ)≤B*D)≤err)
    (hHaz : ∀ v∈U,hazard v≤target v*τ-err)
    (hLocal : ∀ x, ∃ P : Finset V→ℝ, (∀ J∈U.powerset,0≤P J) ∧ (∑ J∈U.powerset,P J)=1 ∧
      (∀ J∈U.powerset,0<P J → J⊆M x ∧ (∀ u∈J,∀ v∈J,¬G.Adj u v)) ∧
      (∀ u∈M x,f (N u∩M x).card ≤ ∑ J∈U.powerset,if u∈J then P J else 0)) :
    pm1011_spread_bound G N U (B*D) hazard := by
  classical
  let C := pm1011_valid_spread_choices G N U (B*D)
  let Good := fun x => ∀ v∈U,((N v∩M x).card:ℝ)≤B*D
  have hL (x : Ω) := pm1011_sample_mask_local_law G N U (M x) (hM x) (B*D) hcap f (hLocal x)
  let P := fun x => Classical.choose (hL x)
  have hP (x : Ω) := Classical.choose_spec (hL x)
  let Q := fun J => ∑ x,p x*P x J
  have hQ (J : Finset V) (hJ : J∈C) : 0≤Q J :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) ((hP x).1 J hJ))
  have hQSum : ∑ J∈C,Q J=1 := by
    dsimp [Q]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x,p x*(∑ J∈C,P x J) :=
        Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ x,p x := Finset.sum_congr rfl (fun x _ => by rw [(hP x).2.1,mul_one])
      _ = _ := hpSum
  have heq (u : V) : (∑ J∈C,if u∈J then Q J else 0) =
      ∑ x,p x*∑ J∈C,if u∈J then P x J else 0 := by
    calc
      _ = ∑ J∈C,∑ x,p x*(if u∈J then P x J else 0) := by
        apply Finset.sum_congr rfl
        intro J hJ
        by_cases hu : u∈J <;> simp [Q,hu]
      _ = ∑ x,∑ J∈C,p x*(if u∈J then P x J else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  refine ⟨C,Q,hQ,hQSum,fun J hJ => (pm1011_valid_spread_choices_mem G N U J _).mp hJ,?_⟩
  intro u hu
  rw [heq]
  have hMarg : target u*τ ≤
      pm1011_event_mass (fun x => p x*f (N u∩M x).card) (fun x=>u∈M x) :=
    pm1011_affine_weighted_marginal p (fun x=>u∈M x) (fun x=>((N u∩M x).card:ℝ))
      (fun x=>f (N u∩M x).card) (target u) h (τ*e u) τ hp hh
      (fun x _ => hSlope u hu _) (hInclude u hu) (by simpa [mul_comm] using hDegree u hu)
  have hCorr :
      pm1011_event_mass (fun x=>p x*f (N u∩M x).card) (fun x=>u∈M x) ≤
        (∑ x,p x*(if Good x ∧ u∈M x then f (N u∩M x).card else 0)) +
          pm1011_event_mass p (fun x => ¬Good x) := by
    unfold pm1011_event_mass
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    by_cases hg : Good x <;> by_cases hm : u∈M x
    · simp [hg,hm]
    · simp [hg,hm]
    · simp only [hm,if_true,hg,false_and,if_false,mul_zero,not_false_eq_true,zero_add]
      exact mul_le_of_le_one_right (hp x) (hF _)
    · simp [hg,hm,hp]
  have hGoodLower :
      target u*τ-err ≤ ∑ x,p x*(if Good x ∧ u∈M x then f (N u∩M x).card else 0) := by
    change pm1011_event_mass p (fun x => ¬Good x) ≤ err at hBad
    linarith only [hMarg,hCorr,hBad]
  refine (hHaz u hu).trans (hGoodLower.trans ?_)
  apply Finset.sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left ((hP x).2.2 u hu) (hp x)

open scoped BigOperators

theorem pm1011_bit_weight_sum_one {L : Type*} [Fintype L] [DecidableEq L] (p : L→ℝ) :
    (∑ x : L→Bool,pm1011_independent_bits_weight p x)=1 := by
  classical
  have he := pm1011_mass_restrict_bits p (∅ : Finset L) (fun _=>true)
  simpa [pm1011_event_mass] using he

theorem pm1011_bit_weight_nonneg {L : Type*} [Fintype L]
    (p : L→ℝ) (h0 : ∀ l,0≤p l) (h1 : ∀ l,p l≤1) (x : L→Bool) :
    0≤pm1011_independent_bits_weight p x := by
  unfold pm1011_independent_bits_weight
  apply Finset.prod_nonneg
  intro l hl
  cases he:x l <;> simp [pm1011_bernoulli_factor,he,h0,h1]

theorem pm1011_event_mass_bounds {Ω : Type*} [Fintype Ω] (p : Ω→ℝ)
    (h0 : ∀ x,0≤p x) (h1 : (∑ x,p x)=1) (E : Ω→Prop) :
    0≤pm1011_event_mass p E ∧ pm1011_event_mass p E≤1 := by
  classical
  unfold pm1011_event_mass
  constructor
  · apply Finset.sum_nonneg
    intro x hx
    by_cases he:E x <;> simp [he,h0]
  · rw [←h1]
    apply Finset.sum_le_sum
    intro x hx
    by_cases he:E x <;> simp [he,h0]

noncomputable def pm1011_base_role_weight {V L : Type*} [Fintype V] [Fintype L]
    (p : L→ℝ) (x : (L→Bool)×((L⊕(V×Bool))→Bool)) : ℝ :=
  pm1011_independent_bits_weight p x.1 *
    pm1011_independent_bits_weight (fun _ : L⊕(V×Bool)=>(1/2:ℝ)) x.2

noncomputable def pm1011_base_role_selected {V L : Type*} [DecidableEq V]
    (U : Finset V) (S : V→Bool→Finset L)
    (x : (L→Bool)×((L⊕(V×Bool))→Bool)) : Finset V := by
  classical
  exact U.filter (fun u=>pm1011_bit_select (pm1011_cert_labels S u true x.1)
    (pm1011_cert_labels S u false x.1) x.2)

noncomputable def pm1011_role_collision {V L : Type*} [Fintype L] [DecidableEq L]
    (S : V→Bool→Finset L) (p : L→ℝ) (u v : V) : ℝ :=
  pm1011_event_mass (pm1011_independent_bits_weight p) (fun x =>
    pm1011_cert_labels S u true x=pm1011_cert_labels S v false x ∨
    pm1011_cert_labels S v true x=pm1011_cert_labels S u false x)

theorem pm1011_base_role_probs {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (U : Finset V) (S : V→Bool→Finset L) (p : L→ℝ) (u v : V)
    (hu : u∈U) (hv : v∈U) (huv : u≠v)
    (hOwnForbid : ∀ w∈U, Disjoint (S w true) (S w false))
    (hSame : ∀ b,Disjoint (S u b) (S v b)) :
    pm1011_event_mass (pm1011_base_role_weight p) (fun x=>u∈pm1011_base_role_selected U S x)=1/4 ∧
      pm1011_event_mass (pm1011_base_role_weight p)
        (fun x=>u∈pm1011_base_role_selected U S x∧v∈pm1011_base_role_selected U S x)=
          (1/16:ℝ)*(1-pm1011_role_collision S p u v) := by
  classical
  let o := fun w x => pm1011_cert_labels S w true x
  let f := fun w x => pm1011_cert_labels S w false x
  have hself (w : V) (hw : w∈U) (x : L→Bool) : o w x≠f w x :=
    pm1011_cert_labels_distinct S w w true false x (by simp) (hOwnForbid w hw)
  have hOther (b : Bool) (x : L→Bool) :
      pm1011_cert_labels S u b x≠pm1011_cert_labels S v b x :=
    pm1011_cert_labels_distinct S u v b b x (by simpa using huv) (hSame b)
  have h := pm1011_joint_mask_table (pm1011_independent_bits_weight p) (pm1011_bit_weight_sum_one p)
    (o u) (f u) (o v) (f v) (hself u hu) (hself v hv) (hOther true) (hOther false)
  constructor
  · calc
      _ = pm1011_event_mass (pm1011_base_role_weight p) (fun x=>pm1011_bit_select (o u x.1) (f u x.1) x.2) :=
        pm1011_event_mass_congr _ _ _ (by intro x; simp [pm1011_base_role_selected,hu,o,f])
      _ = _ := h.1
  · calc
      _ = pm1011_event_mass (pm1011_base_role_weight p)
        (fun x=>pm1011_bit_select (o u x.1) (f u x.1) x.2∧pm1011_bit_select (o v x.1) (f v x.1) x.2) :=
          pm1011_event_mass_congr _ _ _ (by intro x; simp [pm1011_base_role_selected,hu,hv,o,f])
      _ = _ := h.2

theorem pm1011_graph_role_collision_lower {V L : Type*} [Fintype L] [DecidableEq L]
    (S : V→Bool→Finset L) (p : L→ℝ) (u v : V)
    (h0 : ∀ l,0≤p l) (h1 : ∀ l,p l≤1)
    (hCap : (∑ l∈S v true∪S u false,p l)≤1/2) :
    (1/2:ℝ)*(∑ l∈S v true∩S u false,p l) ≤ pm1011_role_collision S p u v := by
  classical
  let I := S v true∩S u false
  let U := S v true∪S u false
  let w := pm1011_independent_bits_weight p
  have hIU : I⊆U := fun l hl => Finset.mem_union_left _ (Finset.mem_inter.mp hl).1
  have h := pm1011_weighted_isolation_lower p U I hIU h0 h1 hCap
  refine h.trans ?_
  unfold pm1011_role_collision pm1011_event_mass
  apply Finset.sum_le_sum
  intro x hx
  by_cases hIso : ∃ l∈I,pm1011_bit_isolated U l x
  · obtain ⟨l,hl,hIso'⟩ := hIso
    have he : pm1011_cert_labels S v true x=pm1011_cert_labels S u false x :=
      pm1011_unique_activation_roles S v u true false x l hl hIso'
    have hCross : pm1011_cert_labels S u true x=pm1011_cert_labels S v false x ∨
        pm1011_cert_labels S v true x=pm1011_cert_labels S u false x := Or.inr he
    simp [show (∃ l∈I,pm1011_bit_isolated U l x) from ⟨l,hl,hIso'⟩,hCross]
  · simp only [if_neg hIso]
    by_cases hCross : pm1011_cert_labels S u true x=pm1011_cert_labels S v false x ∨
         pm1011_cert_labels S v true x=pm1011_cert_labels S u false x
    · simpa [if_pos hCross] using pm1011_bit_weight_nonneg p h0 h1 x
    · simp [hCross]

open scoped BigOperators

theorem pm1011_event_degree_fubini {Ω V : Type*} [Fintype Ω] [DecidableEq V]
    (p : Ω→ℝ) (M : Ω→Finset V) (N : Finset V) (u : V) :
    pm1011_event_mass (fun x => p x*((N∩M x).card:ℝ)) (fun x=>u∈M x) =
      ∑ v∈N,pm1011_event_mass p (fun x=>u∈M x ∧ v∈M x) := by
  classical
  unfold pm1011_event_mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hu : u∈M x
  · simp only [hu,true_and,if_true]
    have hInt : N.filter (fun v=>v∈M x)=N∩M x := by ext v; simp
    have he : ((N∩M x).card:ℝ) = ∑ v∈N,if v∈M x then (1:ℝ) else 0 := by
      rw [←Finset.sum_filter,hInt]
      simp
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : v∈M x <;> simp [h]
  · simp [hu]

theorem pm1011_bernoulli_thin_single {V : Type*} [Fintype V] [DecidableEq V]
    (θ : ℝ) (u : V) :
    pm1011_event_mass (pm1011_independent_bits_weight (fun _ : V=>θ)) (fun x=>x u=true)=θ := by
  classical
  let p := pm1011_independent_bits_weight (fun _ : V=>θ)
  calc
    _ = pm1011_event_mass p (fun x=>∀ l∈({u}:Finset V),x l=true) :=
      pm1011_event_mass_congr p _ _ (by intro x; simp)
    _ = _ := by rw [pm1011_mass_restrict_bits]; simp [pm1011_bernoulli_factor]

theorem pm1011_bernoulli_thin_pair {V : Type*} [Fintype V] [DecidableEq V]
    (θ : ℝ) (u v : V) (huv : u≠v) :
    pm1011_event_mass (pm1011_independent_bits_weight (fun _ : V=>θ)) (fun x=>x u=true ∧ x v=true)=θ^2 := by
  classical
  let p := pm1011_independent_bits_weight (fun _ : V=>θ)
  calc
    _ = pm1011_event_mass p (fun x=>∀ l∈({u,v}:Finset V),x l=true) :=
      pm1011_event_mass_congr p _ _ (by intro x; simp)
    _ = _ := by rw [pm1011_mass_restrict_bits]; simp [pm1011_bernoulli_factor,huv,pow_two]

theorem pm1011_bernoulli_thin_moments {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    (p : Ω→ℝ) (M : Ω→Finset V) (N : V→Finset V) (u : V) (μ θ : ℝ) (r : V→ℝ)
    (hθ : 0≤θ) (hLoop : u∉N u) (hSingle : pm1011_event_mass p (fun x=>u∈M x)=μ)
    (hPair : ∀ v∈N u,pm1011_event_mass p (fun x=>u∈M x ∧ v∈M x) ≤ μ^2*r v) :
    let q := fun xy : Ω×(V→Bool)=>p xy.1*pm1011_independent_bits_weight (fun _=>θ) xy.2
    let T := fun xy : Ω×(V→Bool)=>(M xy.1).filter (fun v=>xy.2 v=true)
    pm1011_event_mass q (fun x=>u∈T x)=μ*θ ∧
      pm1011_event_mass (fun x=>q x*((N u∩T x).card:ℝ)) (fun x=>u∈T x) ≤
        (μ*θ)^2*∑ v∈N u,r v := by
  classical
  let bitP := pm1011_independent_bits_weight (fun _ : V=>θ)
  let q := fun xy : Ω×(V→Bool)=>p xy.1*bitP xy.2
  let T := fun xy : Ω×(V→Bool)=>(M xy.1).filter (fun v=>xy.2 v=true)
  change pm1011_event_mass q (fun x=>u∈T x)=μ*θ ∧
      pm1011_event_mass (fun x=>q x*((N u∩T x).card:ℝ)) (fun x=>u∈T x) ≤
        (μ*θ)^2*∑ v∈N u,r v
  constructor
  · calc
      _ = ∑ x : Ω,p x*pm1011_event_mass bitP (fun y => u∈T (x,y)) :=
        pm1011_event_mass_product p bitP (fun x y => u∈T (x,y))
      _ = θ*pm1011_event_mass p (fun x=>u∈M x) := by
        have hsum : θ*pm1011_event_mass p (fun x=>u∈M x) =
            ∑ x : Ω,θ*(@ite ℝ (u∈M x) (Classical.propDecidable _) (p x) 0) := by
          unfold pm1011_event_mass
          rw [Finset.mul_sum]
        rw [hsum]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hu : u∈M x
        · have he : pm1011_event_mass bitP (fun y => u∈T (x,y))=θ := by
            calc
              _ = pm1011_event_mass bitP (fun y=>y u=true) :=
                pm1011_event_mass_congr bitP _ _ (by intro y; simp [T,hu])
              _ = _ := pm1011_bernoulli_thin_single θ u
          rw [if_pos hu,he,mul_comm]
        · simp [pm1011_event_mass,T,hu]
      _ = _ := by rw [hSingle,mul_comm]
  · rw [pm1011_event_degree_fubini q T (N u) u,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have huv : u≠v := fun he=>hLoop (he.symm ▸ hv)
    have he : pm1011_event_mass q (fun x=>u∈T x ∧ v∈T x) =
        θ^2*pm1011_event_mass p (fun x=>u∈M x∧v∈M x) := by
      calc
        _ = ∑ x : Ω,p x*pm1011_event_mass bitP (fun y => u∈T (x,y) ∧ v∈T (x,y)) :=
          pm1011_event_mass_product p bitP (fun x y => u∈T (x,y) ∧ v∈T (x,y))
        _ = θ^2*pm1011_event_mass p (fun x=>u∈M x∧v∈M x) := by
          have hsum : θ^2*pm1011_event_mass p (fun x=>u∈M x∧v∈M x) =
              ∑ x : Ω,θ^2*(@ite ℝ (u∈M x∧v∈M x) (Classical.propDecidable _) (p x) 0) := by
            unfold pm1011_event_mass
            rw [Finset.mul_sum]
          rw [hsum]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : u∈M x ∧ v∈M x
          · rw [if_pos h]
            have hbit : pm1011_event_mass bitP (fun y=>u∈T (x,y)∧v∈T (x,y))=θ^2 := by
              calc
                _ = pm1011_event_mass bitP (fun y=>y u=true ∧ y v=true) :=
                  pm1011_event_mass_congr bitP _ _ (by intro y; simp [T,h.1,h.2])
                _ = _ := pm1011_bernoulli_thin_pair θ u v huv
            rw [hbit,mul_comm]
          · rw [if_neg h,mul_zero]
            have hfalse (y : V→Bool) : ¬(u∈T (x,y)∧v∈T (x,y)) := fun hy => h
              ⟨(Finset.mem_filter.mp hy.1).1,(Finset.mem_filter.mp hy.2).1⟩
            simp [pm1011_event_mass,hfalse]
    rw [he]
    calc
      _ ≤ θ^2*(μ^2*r v) := mul_le_mul_of_nonneg_left (hPair v hv) (sq_nonneg _)
      _ = _ := by ring

theorem pm1011_bernoulli_neighbor_pgf {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (θ : ℝ) :
    (∑ x : V→Bool, pm1011_independent_bits_weight (fun _=>θ) x *
        (2:ℝ)^(S.filter (fun v => x v=true)).card) = (1+θ)^S.card := by
  classical
  let a := fun v b => if v∈S ∧ b=true then (2:ℝ) else 1
  have hpow (x : V→Bool) : (2:ℝ)^(S.filter (fun v => x v=true)).card = ∏ v : V,a v (x v) := by
    rw [←Finset.prod_const]
    have he : Finset.univ.filter (fun v=>v∈S ∧ x v=true) = S.filter (fun v=>x v=true) := by ext v; simp
    rw [← he,Finset.prod_filter]
  calc
    _ = ∑ x : V→Bool, ∏ v : V,pm1011_bernoulli_factor θ (x v)*a v (x v) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hpow,pm1011_independent_bits_weight,Finset.prod_mul_distrib]
    _ = ∏ v : V, ∑ b : Bool, pm1011_bernoulli_factor θ b*a v b :=
      (Fintype.prod_sum (fun v b => pm1011_bernoulli_factor θ b*a v b)).symm
    _ = ∏ v : V,if v∈S then 1+θ else 1 := by
      apply Finset.prod_congr rfl
      intro v hv
      by_cases hs : v∈S <;> simp [a,hs,Fintype.univ_bool,pm1011_bernoulli_factor] <;> ring
    _ = _ := by
      rw [←Finset.prod_filter]
      have he : Finset.univ.filter (fun v : V=>v∈S)=S := by ext v; simp
      rw [he,Finset.prod_const]

open Filter
open scoped Topology

namespace P1011Analytic
open scoped BigOperators in
theorem bernoulli_pgf_tail {C : Type*} (S : Finset C) (mass : C → ℝ)
    (X : C → ℕ) (d : ℕ) {θ τ : ℝ}
    (hMass : ∀ c ∈ S, 0 ≤ mass c) (hθ : 0 ≤ θ)
    (hPGF : (∑ c ∈ S, mass c * (2 : ℝ) ^ X c) ≤ (1+θ)^d) :
    (∑ c ∈ S.filter (fun c => τ < (X c : ℝ)), mass c)
      ≤ Real.exp (θ * (d : ℝ) - τ * Real.log 2) := by
  classical
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hpoint (c : C) (hc : c ∈ S.filter (fun c => τ < (X c : ℝ))) :
      mass c * Real.exp (τ * Real.log 2) ≤ mass c * (2 : ℝ) ^ X c := by
    have hxc := (Finset.mem_filter.mp hc).2.le
    apply mul_le_mul_of_nonneg_left _ (hMass c (Finset.mem_filter.mp hc).1)
    calc
      Real.exp (τ * Real.log 2) ≤ Real.exp ((X c : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxc hlog)
      _ = (2 : ℝ) ^ X c := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hsum : (∑ c ∈ S.filter (fun c => τ < (X c : ℝ)), mass c) * Real.exp (τ * Real.log 2)
      ≤ (1+θ)^d := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum hpoint).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun c hc _ => mul_nonneg (hMass c hc) (by positivity))).trans hPGF
  have hpower : (1+θ)^d ≤ Real.exp (θ * (d : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp θ]) _
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (τ * Real.log 2))
  rw [← Real.exp_add, sub_add_cancel]
  exact hsum.trans hpower

open scoped BigOperators in
theorem bernoulli_support_union {C I : Type*} (S : Finset C) (T : Finset I)
    (mass : C → ℝ) (X : I → C → ℕ) (d : I → ℕ) {θ B D : ℝ}
    (hMass : ∀ c ∈ S, 0 ≤ mass c) (hθ : 0 ≤ θ) (hD : 0 ≤ D)
    (hsmall : θ ≤ B * Real.log 2 / 2)
    (hd : ∀ i ∈ T, (d i : ℝ) ≤ D)
    (hPGF : ∀ i ∈ T, (∑ c ∈ S, mass c * (2 : ℝ)^X i c) ≤ (1+θ)^(d i)) :
    (∑ c ∈ S.filter (fun c => ∃ i ∈ T, B*D < (X i c : ℝ)), mass c)
      ≤ (T.card : ℝ) * Real.exp (-(B * Real.log 2 / 2) * D) := by
  classical
  have hpoint (c : C) (hc : c ∈ S) :
      (if ∃ i ∈ T, B*D < (X i c : ℝ) then mass c else 0) ≤
        ∑ i ∈ T, if B*D < (X i c : ℝ) then mass c else 0 := by
    split_ifs with h
    · obtain ⟨i,hi,hx⟩ := h
      simpa [hx] using (Finset.single_le_sum
        (f := fun i => if B*D < (X i c : ℝ) then mass c else 0)
        (fun j _ => by split_ifs <;> first | exact hMass c hc | exact le_rfl) hi)
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> first | exact hMass c hc | exact le_rfl)
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ c ∈ S, ∑ i ∈ T, if B*D < (X i c : ℝ) then mass c else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ i ∈ T, ∑ c ∈ S.filter (fun c => B*D < (X i c : ℝ)), mass c := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _i ∈ T, Real.exp (-(B * Real.log 2 / 2) * D) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (bernoulli_pgf_tail S mass (X i) (d i) hMass hθ (hPGF i hi)).trans ?_
      apply Real.exp_le_exp.mpr
      have he := (mul_le_mul_of_nonneg_left (hd i hi) hθ).trans
        (mul_le_mul_of_nonneg_right hsmall hD)
      linarith only [he]
    _ = _ := by simp [nsmul_eq_mul]

theorem tendsto_sup_failure_scaled {D : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : ∀ᶠ x : ℝ in atTop, x ≤ D x) :
    Tendsto (fun x : ℝ => x^2 * D x * Real.exp (-c * D x)) atTop (𝓝 0) := by
  have hDlim : Tendsto D atTop atTop := tendsto_atTop_mono' _ hD tendsto_id
  have hbig : Tendsto (fun x : ℝ => (D x)^3 * Real.exp (-c * D x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 : ℕ) c hc).comp hDlim
  apply squeeze_zero' _ _ hbig
  · filter_upwards [hD, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hDx : 0 ≤ D x := hx0.trans hx
    positivity
  · filter_upwards [hD, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have hDx : 0 ≤ D x := hx0.trans hx
    have hp := pow_le_pow_left₀ hx0 hx 2
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hDx)
      (Real.exp_nonneg (-c * D x))
    simpa only [pow_succ] using hh

end P1011Analytic

open scoped BigOperators

theorem pm1011_role_weight_normalized {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (p : L→ℝ) :
    (∑ x, pm1011_base_role_weight (V:=V) p x)=1 := by
  classical
  unfold pm1011_base_role_weight
  rw [Fintype.sum_prod_type]
  have hb : (∑ x : (L⊕(V×Bool))→Bool,pm1011_independent_bits_weight (fun _=>(1/2:ℝ)) x)=1 :=
    pm1011_bit_weight_sum_one _
  calc
    _ = ∑ x : L→Bool,pm1011_independent_bits_weight p x * 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      change (∑ y : (L⊕(V×Bool))→Bool, pm1011_independent_bits_weight p x * pm1011_independent_bits_weight (fun _=>(1/2:ℝ)) y) = _
      rw [←Finset.mul_sum,hb]
    _ = _ := by simp [pm1011_bit_weight_sum_one]

theorem pm1011_role_single {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (U : Finset V) (S : V→Bool→Finset L) (p : L→ℝ) (u : V)
    (hu : u∈U) (hSelf : Disjoint (S u true) (S u false)) :
    pm1011_event_mass (pm1011_base_role_weight p) (fun x=>u∈pm1011_base_role_selected U S x)=1/4 := by
  classical
  let q := pm1011_independent_bits_weight (fun _ : L⊕(V×Bool)=>(1/2:ℝ))
  calc
    _ = ∑ x : L→Bool, pm1011_independent_bits_weight p x *
        pm1011_event_mass q (fun y=>u∈pm1011_base_role_selected U S (x,y)) :=
      pm1011_event_mass_product (pm1011_independent_bits_weight p) q (fun x y=>u∈pm1011_base_role_selected U S (x,y))
    _ = ∑ x : L→Bool, pm1011_independent_bits_weight p x * (1/4:ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply congrArg (fun z : ℝ => pm1011_independent_bits_weight p x*z)
      calc
        _ = pm1011_event_mass q (pm1011_bit_select (pm1011_cert_labels S u true x) (pm1011_cert_labels S u false x)) :=
          pm1011_event_mass_congr q _ _ (by intro y; simp [pm1011_base_role_selected,hu])
        _ = _ := pm1011_single_prefixed_mask _ _ (pm1011_cert_labels_distinct S u u true false x (by simp) hSelf)
    _ = _ := by rw [←Finset.sum_mul,pm1011_bit_weight_sum_one,one_mul]

abbrev pm1011_RoleOutcome (V L : Type*) := (L→Bool)×((L⊕(V×Bool))→Bool)

noncomputable def pm1011_repeat_role_selected {V L : Type*} [DecidableEq V]
    (U : Finset V) (S : V→Bool→Finset L) (R : ℕ)
    (x : Fin R→pm1011_RoleOutcome V L) : Finset V := by
  classical
  exact U.filter fun u=>∀ i : Fin R,u∈pm1011_base_role_selected U S (x i)

noncomputable def pm1011_repeat_role_weight {V L : Type*} [Fintype V] [Fintype L]
    (p : L→ℝ) (R : ℕ) (x : Fin R→pm1011_RoleOutcome V L) : ℝ :=
  ∏ i : Fin R,pm1011_base_role_weight p (x i)

theorem pm1011_repeat_role_probabilities {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    (U : Finset V) (S : V→Bool→Finset L) (p : L→ℝ) (R : ℕ)
    (h0 : ∀ l,0≤p l) (h1 : ∀ l,p l≤1)
    (hOwnForbid : ∀ u∈U,Disjoint (S u true) (S u false))
    (adj : V→V→Prop) (hNe : ∀ u v,adj u v→u≠v)
    (hSame : ∀ u v,adj u v→∀ b,Disjoint (S u b) (S v b)) :
    let W := pm1011_repeat_role_weight (V:=V) p R
    let M := pm1011_repeat_role_selected U S R
    (∀ x,0≤W x) ∧ (∑ x,W x)=1 ∧ (∀ x,M x⊆U) ∧
    (∀ u∈U,pm1011_event_mass W (fun x=>u∈M x)=(1/4:ℝ)^R) ∧
    (∀ u∈U,∀ v∈U,adj u v→
      pm1011_event_mass W (fun x=>u∈M x∧v∈M x) =
        ((1/4:ℝ)^R)^2 * (1-pm1011_role_collision S p u v)^R) := by
  classical
  let W := pm1011_repeat_role_weight (V:=V) p R
  let M := pm1011_repeat_role_selected U S R
  change (∀ x,0≤W x) ∧ (∑ x,W x)=1 ∧ (∀ x,M x⊆U) ∧
    (∀ u∈U,pm1011_event_mass W (fun x=>u∈M x)=(1/4:ℝ)^R) ∧
    (∀ u∈U,∀ v∈U,adj u v→
      pm1011_event_mass W (fun x=>u∈M x∧v∈M x) =
        ((1/4:ℝ)^R)^2*(1-pm1011_role_collision S p u v)^R)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    apply Finset.prod_nonneg
    intro i hi
    exact mul_nonneg (pm1011_bit_weight_nonneg p h0 h1 (x i).1)
      (pm1011_bit_weight_nonneg _ (by intro; norm_num) (by intro; norm_num) (x i).2)
  · unfold W pm1011_repeat_role_weight
    rw [←Fintype.prod_sum (fun _ : Fin R => pm1011_base_role_weight (V:=V) p)]
    simp [pm1011_role_weight_normalized]
  · intro x
    exact Finset.filter_subset _ _
  · intro u hu
    calc
      _ = pm1011_event_mass W (fun x=>∀ i : Fin R,u∈pm1011_base_role_selected U S (x i)) :=
        pm1011_event_mass_congr W _ _ (by intro x; simp [M,pm1011_repeat_role_selected,hu])
      _ = (pm1011_event_mass (pm1011_base_role_weight p) (fun x=>u∈pm1011_base_role_selected U S x))^R :=
        by
          change pm1011_event_mass (fun x : Fin R → pm1011_RoleOutcome V L => ∏ i : Fin R, pm1011_base_role_weight (V := V) p (x i)) _ = _
          exact (pm1011_repeat_mask_event (Ω := pm1011_RoleOutcome V L) (pm1011_base_role_weight (V := V) p) (fun x => u ∈ pm1011_base_role_selected U S x) R)
      _ = _ := by rw [pm1011_role_single U S p u hu (hOwnForbid u hu)]
  · intro u hu v hv huv
    calc
      _ = pm1011_event_mass W (fun x=>∀ i : Fin R,
          u∈pm1011_base_role_selected U S (x i)∧v∈pm1011_base_role_selected U S (x i)) :=
        pm1011_event_mass_congr W _ _ (by intro x; simp [M,pm1011_repeat_role_selected,hu,hv,forall_and])
      _ = (pm1011_event_mass (pm1011_base_role_weight p)
          (fun x=>u∈pm1011_base_role_selected U S x∧v∈pm1011_base_role_selected U S x))^R :=
        by
          change pm1011_event_mass (fun x : Fin R → pm1011_RoleOutcome V L => ∏ i : Fin R, pm1011_base_role_weight (V := V) p (x i)) _ = _
          exact (pm1011_repeat_mask_event (Ω := pm1011_RoleOutcome V L) (pm1011_base_role_weight (V := V) p) (fun x => u ∈ pm1011_base_role_selected U S x ∧ v ∈ pm1011_base_role_selected U S x) R)
      _ = _ := by
        rw [(pm1011_base_role_probs U S p u v hu hv (hNe u v huv) hOwnForbid (hSame u v huv)).2,mul_pow]
        have hpow : ((1/16:ℝ)^R)=((1/4:ℝ)^R)^2 := by
          rw [←pow_mul,mul_comm R 2,pow_mul]
          norm_num
        rw [hpow]

open scoped BigOperators

noncomputable def pm1011_priority_roles {V : Type*} [Fintype V] [DecidableEq V]
    (N : V→Finset V) (v : V) (b : Bool) : Finset (V×V) :=
  if b then pm1011_labelRows Finset.univ (fun x=>N v∩N x) else pm1011_labelRows (N v) N

theorem pm1011_priority_roles_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (N : V→Finset V) (d : ℕ)
    (hsym : ∀ u v,v∈N u ↔ u∈N v)
    (hTriangle : ∀ u v,v∈N u→Disjoint (N u) (N v))
    (hcap : ∀ u,(N u).card≤d) :
    (∀ u, Disjoint (pm1011_priority_roles N u true) (pm1011_priority_roles N u false)) ∧
    (∀ u v,v∈N u→∀ b,Disjoint (pm1011_priority_roles N u b) (pm1011_priority_roles N v b)) := by
  classical
  obtain ⟨hOne,hTwo,_⟩ := pm1011_minwise_labels N d hsym hTriangle hcap
  constructor
  · intro u
    simpa [pm1011_priority_roles] using (hOne u).2.2
  · intro u v huv b
    cases b
    · simpa [pm1011_priority_roles] using (hTwo u v huv).2
    · simpa [pm1011_priority_roles] using (hTwo u v huv).1

theorem pm1011_priority_rate_bounds {V : Type*}
    (lam : V→ℝ) (D k C : ℝ) (hD : 1≤D) (hk : 0<k) (hC : 0<C)
    (h0 : ∀ v,0≤lam v) (h1 : ∀ v,lam v≤C/k) :
    let p := fun x : V×V => (1/(4*D*(C/k)))*lam x.1
    (∀ x,0≤p x) ∧ (∀ x,p x≤1) := by
  let H := C/k
  let s := 1/(4*D*H)
  have hH : 0<H := div_pos hC hk
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hs : 0 ≤ s := by positivity
  change (∀ x : V×V,0 ≤ s*lam x.1) ∧ (∀ x : V×V,s*lam x.1≤1)
  constructor
  · intro x
    exact mul_nonneg hs (h0 _)
  · intro x
    calc
      _ ≤ s*H := mul_le_mul_of_nonneg_left (h1 _) hs
      _ = 1/(4*D) := by dsimp [s]; field_simp [hH.ne',hD0.ne']
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by nlinarith)

theorem pm1011_priority_collision_from_macro {V : Type*} [Fintype V] [DecidableEq V]
    (N : V→Finset V) (lam : V→ℝ) (D k C B : ℝ) (u v : V)
    (hD : 1≤D) (hk : 0<k) (hC : 0<C) (hB : 0≤B)
    (hsym : ∀ u v,v∈N u ↔ u∈N v) (hdeg : ∀ u,(N u).card≤D)
    (h0 : ∀ v,0≤lam v) (h1 : ∀ v,lam v≤C/k)
    (hLocal : ∀ w, (∑ x∈N w,lam x)≤C/k)
    (hTarget : (1/10:ℝ)/k ≤ ∑ x∈(N u).filter (fun x=>B*D ≤ ((N v∩N x).card:ℝ)),lam x) :
    let p := fun x : V×V => (1/(4*D*(C/k)))*lam x.1
    B/(80*C) ≤ pm1011_role_collision (pm1011_priority_roles N) p u v := by
  classical
  let H := C/k
  let s := 1/(4*D*H)
  let p := fun x : V×V => s*lam x.1
  let S := pm1011_priority_roles N
  let O := S v true
  let F := S u false
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hH : 0<H := div_pos hC hk
  have hs : 0 ≤ s := by positivity
  change B/(80*C) ≤ pm1011_role_collision S p u v
  obtain ⟨hb₀,hb₁⟩ := pm1011_priority_rate_bounds lam D k C hD hk hC h0 h1
  obtain ⟨hCap,hOverlap⟩ := pm1011_weighted_priority_geometry N lam D H B hsym h0 hD0.le hdeg hLocal
  have hO : (∑ l∈O,p l) ≤ s*(D*H) := by
    change (∑ l∈O,s*lam l.1) ≤ s*(D*H)
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCap v).1 hs
  have hF : (∑ l∈F,p l) ≤ s*(D*H) := by
    change (∑ l∈F,s*lam l.1) ≤ s*(D*H)
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCap u).2 hs
  have hUnion : (∑ l∈O∪F,p l)≤1/2 := by
    refine (pm1011_sum_union_priority_cap O F p (s*(D*H)) hb₀ hO hF).trans ?_
    dsimp [s]
    apply le_of_eq
    field_simp [hD0.ne',hH.ne']
    <;> ring
  calc
    _ = (1/2:ℝ)*s*(B*D*((1/10:ℝ)/k)) := by
      dsimp [s,H]
      field_simp [hD0.ne',hk.ne',hC.ne']
      <;> ring
    _ ≤ (1/2:ℝ)*s*(B*D*(∑ x∈(N u).filter (fun x=>B*D≤((N v∩N x).card:ℝ)),lam x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTarget (mul_nonneg hB hD0.le)) (by positivity)
    _ ≤ (1/2:ℝ)*(∑ l∈O∩F,p l) := by
      change _ ≤ (1/2:ℝ)*(∑ l∈O∩F,s*lam l.1)
      rw [←Finset.mul_sum,←mul_assoc]
      have ha : B*D*(∑ x∈(N u).filter (fun x=>B*D≤((N v∩N x).card:ℝ)),lam x) ≤ ∑ x∈O∩F,lam x.1 := hOverlap u v
      convert (mul_le_mul_of_nonneg_left ha (show 0 ≤ (1/2:ℝ)*s by positivity)) using 1 <;> ring
    _ ≤ _ := pm1011_graph_role_collision_lower S p u v hb₀ hb₁ hUnion

open scoped BigOperators

theorem pm1011_macro_double_count {V : Type*} [DecidableEq V]
    (U : Finset V) (N : V→Finset V) (lam : V→ℝ) (D B : ℝ)
    (hNsub : ∀ u,N u⊆U) (hsym : ∀ u v,v∈N u↔u∈N v) :
    (∑ u∈U,∑ v∈N u,∑ w ∈ (N u).filter (fun w=> B*D≤((N v∩N w).card:ℝ)),lam w) =
      ∑ w∈U,lam w * ∑ v∈U,if B*D≤((N w∩N v).card:ℝ) then ((N w∩N v).card:ℝ) else 0 := by
  classical
  let f := fun w v => if B*D≤((N v∩N w).card:ℝ) then lam w else 0
  have he : (∑ u∈U,∑ v∈N u,∑ w ∈ (N u).filter (fun w=> B*D≤((N v∩N w).card:ℝ)),lam w) =
      ∑ u∈U,∑ v∈N u,∑ w∈N u,f w v := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_filter]
  rw [he,pm1011_weighted_common_incidence U N hNsub hsym]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hc : B*D≤((N w∩N v).card:ℝ) <;> simp [f,hc,Finset.inter_comm,mul_comm]

theorem pm1011_priority_certified_exposure {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (N : V→Finset V) (lam : V→ℝ) (D k C B : ℝ) (R : ℕ)
    (hD : 1≤D) (hk : 0<k) (hC : 0<C) (hB : 0≤B)
    (hpow : (1-B/(80*C))^R≤1/2)
    (hsym : ∀ u v,v∈N u↔u∈N v) (hNsub : ∀ u,N u⊆U) (hdeg : ∀ u,(N u).card≤D)
    (h0 : ∀ v,0≤lam v) (h1 : ∀ v,lam v≤C/k)
    (hLocal : ∀ w, (∑ x∈N w,lam x)≤C/k)
    (hSize : (U.card:ℝ)≤(51/100:ℝ)*k*D)
    (hMacro : D^2/5 ≤ ∑ w∈U,lam w*∑ v∈U,if B*D≤((N w∩N v).card:ℝ) then ((N w∩N v).card:ℝ) else 0) :
    let p := fun x : V×V => (1/(4*D*(C/k)))*lam x.1
    let ρ := pm1011_role_collision (pm1011_priority_roles N) p
    let r := fun u => ∑ v∈N u,(1-(1-ρ u v)^R)
    (∀ u v, 0≤ρ u v ∧ ρ u v≤1) ∧ D^2/16≤∑ u∈U,(∑ w∈N u,lam w)*r u := by
  classical
  let p := fun x : V×V => (1/(4*D*(C/k)))*lam x.1
  let ρ := pm1011_role_collision (pm1011_priority_roles N) p
  let r := fun u v => 1-(1-ρ u v)^R
  let a := fun u => ∑ w∈N u,lam w
  let μ := fun u v => ∑ w ∈ (N u).filter (fun w=>B*D≤((N v∩N w).card:ℝ)),lam w
  obtain ⟨hp0,hp1⟩ := pm1011_priority_rate_bounds lam D k C hD hk hC h0 h1
  have hρ (u v : V) : 0≤ρ u v ∧ ρ u v≤1 := pm1011_event_mass_bounds
    (pm1011_independent_bits_weight p) (pm1011_bit_weight_nonneg p hp0 hp1) (pm1011_bit_weight_sum_one p) _
  have hr0 (u v : V) : 0≤r u v := by
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr (hρ u v).2) (sub_le_self _ (hρ u v).1)
  have hrGood (u v : V) (h : (1/10:ℝ)/k≤μ u v) : (1/2:ℝ)≤r u v := by
    have hGood : B/(80*C)≤ρ u v :=
      pm1011_priority_collision_from_macro N lam D k C B u v hD hk hC hB hsym hdeg h0 h1 hLocal h
    have he : (1-ρ u v)^R≤(1/2:ℝ) :=
      (pow_le_pow_left₀ (sub_nonneg.mpr (hρ u v).2) (sub_le_sub_left hGood 1) R).trans hpow
    change (1/2:ℝ)≤1-(1-ρ u v)^R
    linarith
  have hμ (u v : V) : μ u v≤a u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _=>h0 w)
  have hM : D^2/5≤∑ u∈U,∑v∈N u,μ u v :=
    hMacro.trans (pm1011_macro_double_count U N lam D B hNsub hsym).ge
  have hL := pm1011_weighted_count_with_cutoff U N a μ r D k ((51/100:ℝ)*k*D)
    (1/10:ℝ) (D^2/5) hk (by norm_num) (by linarith) hSize
    (fun u _=>hdeg u) (fun u=>Finset.sum_nonneg (fun w _=>h0 w)) hμ hr0 hrGood hM
  refine ⟨hρ,?_⟩
  change D^2/16≤∑ u∈U,a u*∑ v∈N u,r u v
  refine le_trans ?_ hL
  field_simp [hk.ne']
  nlinarith only [mul_nonneg (sq_nonneg D) hk.le]

open scoped BigOperators
open Papers.arxiv_2501_00567

theorem pm1011_shearer_spread_if_coefficients {V Ω : Type*}
    [Fintype V] [DecidableEq V] [Fintype Ω]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (U : Finset V) (M : Ω→Finset V) (D k B τ err : ℝ) (p : Ω→ℝ) (e : V→ℝ)
    (hD : 0<D) (hk : 0<k) (hτ : 0<τ) (hB : 0≤B)
    (hp : ∀ x,0≤p x) (hpSum : (∑ x,p x)=1) (hM : ∀ x,M x⊆U)
    (he : ∀ v∈U,0≤e v ∧ e v≤D)
    (hc₁ : (996/1000:ℝ)*D/k ≤ (τ*D)*shearerFunc (τ*D))
    (hc₂ : (996/1000:ℝ)*D/k ≤ -(τ*D)^2*deriv shearerFunc (τ*D))
    (herr : err≤(1/1000:ℝ)/k)
    (hInclude : ∀ v∈U,pm1011_event_mass p (fun x=>v∈M x)=τ)
    (hDegree : ∀ v∈U,
      pm1011_event_mass (fun x => p x*((G.neighborFinset v∩M x).card:ℝ)) (fun x=>v∈M x) ≤ τ*(τ*e v))
    (hBad : pm1011_event_mass p (fun x=>¬∀ v∈U,((G.neighborFinset v∩M x).card:ℝ)≤B*D)≤err) :
    pm1011_spread_bound G (fun v=>G.neighborFinset v) U (B*D) (fun v => (99/100:ℝ)/k*(2-e v/D)) := by
  classical
  let A := τ*D
  let h := -deriv shearerFunc A
  let target := fun v => shearerFunc A+h*(A-τ*e v)
  have hA : 0<A := mul_pos hτ hD
  have hh : 0≤h := neg_nonneg.mpr (deriv_shearerFunc_neg hA).le
  refine pm1011_spread_from_mask_moments G (fun v=>G.neighborFinset v) U M D B τ h err p e target (fun v => (99/100:ℝ)/k*(2-e v/D))
     (fun j=>shearerFunc (j:ℝ)) hp hpSum hM (mul_nonneg hB hD.le) hh
     (fun j=>shearerFunc_le_one _) hInclude hDegree ?_ hBad ?_ ?_
  · intro v hv j
    have hTang := shearerFunc_ge_add_deriv_mul hA (show (0:ℝ)≤(j:ℝ) by positivity)
    convert hTang using 1 <;> dsimp [target,h] <;> ring
  · intro v hv
    have hz : 0≤1-e v/D := sub_nonneg.mpr ((div_le_iff₀ hD).2 (by simpa using (he v hv).2))
    have he₂ : 1≤2-e v/D := by linarith
    have hCoeff : ((996/1000:ℝ)/k)*(2-e v/D) ≤ target v*τ := by
      have hb := add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₂ hz)
      calc
        _ = ((996/1000:ℝ)*D/k + (996/1000:ℝ)*D/k*(1-e v/D))/D := by field_simp [hk.ne',hD.ne']; ring
        _ ≤ ((τ*D)*shearerFunc (τ*D) + (-(τ*D)^2*deriv shearerFunc (τ*D))*(1-e v/D))/D :=
          div_le_div_of_nonneg_right hb hD.le
        _ = _ := by dsimp [target,h,A]; field_simp [hD.ne'] <;> ring
    have hstep : ((1/1000:ℝ)/k)≤((6/1000:ℝ)/k)*(2-e v/D) := by
      exact (div_le_div_of_nonneg_right (by norm_num : (1/1000:ℝ)≤6/1000) hk.le).trans
        (by simpa using mul_le_mul_of_nonneg_left he₂ (by positivity : 0≤(6/1000:ℝ)/k))
    calc
      _ = ((996/1000:ℝ)/k)*(2-e v/D) - ((6/1000:ℝ)/k)*(2-e v/D) := by ring
      _ ≤ _ := sub_le_sub hCoeff (herr.trans hstep)
  · intro x
    exact pm1011_induced_shearer_to_ambient G hG U (M x) (hM x)

open scoped BigOperators
open Papers.arxiv_2501_00567

theorem pm1011_thinned_mask_to_spread {Ω V : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (U : Finset V) (p : Ω→ℝ) (M : Ω→Finset V) (N : V→Finset V)
    (D k B μ θ err : ℝ) (r : V→V→ℝ)
    (hD : 0<D) (hk : 0<k) (hB : 0≤B) (hμ : 0<μ) (hθ : 0<θ) (hθ1 : θ≤1)
    (hp : ∀ x,0≤p x) (hpSum : (∑ x,p x)=1) (hM : ∀ x,M x⊆U)
    (hRelN : ∀ v∈U,N v=G.neighborFinset v ∩ U)
    (hr : ∀ u∈U,∀ v∈N u,0≤r u v ∧ r u v≤1)
    (hdeg : ∀ v∈U,((N v).card:ℝ)≤D)
    (hSingle : ∀ v∈U,pm1011_event_mass p (fun x=>v∈M x)=μ)
    (hPair : ∀ u∈U,∀ v∈N u,pm1011_event_mass p (fun x=>u∈M x∧v∈M x)≤μ^2*r u v)
    (hc₁ : (996/1000:ℝ)*D/k ≤ (μ*θ*D)*shearerFunc (μ*θ*D))
    (hc₂ : (996/1000:ℝ)*D/k ≤ -(μ*θ*D)^2*deriv shearerFunc (μ*θ*D))
    (hθsmall : θ≤B*Real.log 2/2)
    (hErrBig : (U.card:ℝ)*Real.exp (-(B*Real.log 2/2)*D)≤err)
    (hErr : err≤(1/1000:ℝ)/k) :
    pm1011_spread_bound G N U (B*D) (fun u=>(99/100:ℝ)/k*(2-(∑ v∈N u,r u v)/D)) := by
  classical
  let Q := fun xy : Ω×(V→Bool)=>p xy.1 * pm1011_independent_bits_weight (fun _ : V=>θ) xy.2
  let T := fun xy : Ω×(V→Bool)=>(M xy.1).filter (fun v=>xy.2 v=true)
  let e := fun u => ∑ v∈N u,r u v
  have hQ0 (x : Ω×(V→Bool)) : 0≤Q x :=
    mul_nonneg (hp x.1) (pm1011_bit_weight_nonneg _ (fun _=>hθ.le) (fun _=>hθ1) x.2)
  have hQS : ∑ x,Q x=1 := by
    unfold Q
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x,p x*(∑ b : V→Bool,pm1011_independent_bits_weight (fun _ : V=>θ) b) :=
        Finset.sum_congr rfl (fun x _=>(Finset.mul_sum _ _ _).symm)
      _ = _ := by rw [pm1011_bit_weight_sum_one]; simp [hpSum]
  have hT (x : Ω×(V→Bool)) : T x⊆U := (Finset.filter_subset _ _).trans (hM x.1)
  have hcap (v : V) (hv : v∈U) (J : Finset V) (hJU : J⊆U) :
      N v∩J=G.neighborFinset v∩J := by
    rw [hRelN v hv]
    ext w
    constructor
    · intro hw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1,(Finset.mem_inter.mp hw).2⟩
    · intro hw
      obtain ⟨hn,hj⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hn,hJU hj⟩,hj⟩
  have hOne (u : V) (hu : u∈U) : u∉N u := by
    intro hh
    rw [hRelN u hu] at hh
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp hh).1)
  have hEff (u : V) (hu : u∈U) : 0≤e u ∧ e u≤D := by
    constructor
    · exact Finset.sum_nonneg (fun v hv => (hr u hu v hv).1)
    · calc
        e u ≤ ∑ _v∈N u,(1:ℝ) := Finset.sum_le_sum (fun v hv => (hr u hu v hv).2)
        _ = ((N u).card:ℝ) := by simp
        _ ≤ _ := hdeg u hu
  have hMom (u : V) (hu : u∈U) := pm1011_bernoulli_thin_moments p M N u μ θ (r u)
    hθ.le (hOne u hu) (hSingle u hu) (hPair u hu)
  have hDegree (u : V) (hu : u∈U) :
      pm1011_event_mass (fun x=>Q x*((G.neighborFinset u∩T x).card:ℝ)) (fun x=>u∈T x)
        ≤ (μ*θ)*((μ*θ)*e u) := by
    have hb := (hMom u hu).2
    have hc : (fun x=>Q x*((G.neighborFinset u∩T x).card:ℝ)) = (fun x=>Q x*((N u∩T x).card:ℝ)) := by
      funext x
      rw [hcap u hu (T x) (hT x)]
    rw [hc]
    convert hb using 1 <;> dsimp [e] <;> ring
  have hPGF (u : V) (hu : u∈U) :
      (∑ x : Ω×(V→Bool), Q x * (2:ℝ)^((G.neighborFinset u∩T x).card)) ≤ (1+θ)^(N u).card := by
    have hmono (x : Ω×(V→Bool)) :
        (G.neighborFinset u∩T x).card ≤ ((N u).filter (fun v=>x.2 v=true)).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
      obtain ⟨hVM,hBit⟩ := Finset.mem_filter.mp h₂
      refine Finset.mem_filter.mpr ⟨?_,hBit⟩
      rw [hRelN u hu]
      exact Finset.mem_inter.mpr ⟨h₁,(hM _) hVM⟩
    calc
      _ ≤ ∑ x : Ω×(V→Bool),Q x * (2:ℝ)^((N u).filter (fun v=>x.2 v=true)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hmono x)) (hQ0 x)
      _ = _ := by
        unfold Q
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ x,p x * (∑ b : V→Bool,pm1011_independent_bits_weight (fun _ : V=>θ) b *
              (2:ℝ)^((N u).filter (fun v=>b v=true)).card) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            ring
          _ = _ := by simp_rw [pm1011_bernoulli_neighbor_pgf,← Finset.sum_mul,hpSum,one_mul]
  have hBad : pm1011_event_mass Q (fun x=>¬∀ v∈U,((G.neighborFinset v∩T x).card:ℝ)≤B*D)≤err := by
    calc
      _ = ∑ x ∈ (Finset.univ : Finset (Ω×(V→Bool))).filter
          (fun x=>∃ v∈U,B*D<((G.neighborFinset v∩T x).card:ℝ)),Q x := by
        unfold pm1011_event_mass
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x hx
        have hiff : (¬∀ v∈U,((G.neighborFinset v∩T x).card:ℝ)≤B*D) ↔
            ∃ v∈U,B*D<((G.neighborFinset v∩T x).card:ℝ) := by push_neg; rfl
        by_cases he : ∃ v∈U,B*D<((G.neighborFinset v∩T x).card:ℝ) <;> simp [hiff,he]
      _ ≤ (U.card:ℝ)*Real.exp (-(B*Real.log 2/2)*D) :=
        P1011Analytic.bernoulli_support_union Finset.univ U Q
          (fun v x=>(G.neighborFinset v∩T x).card) (fun v=>(N v).card)
          (fun x _=>hQ0 x) hθ.le hD.le hθsmall hdeg hPGF
      _ ≤ _ := hErrBig
  obtain ⟨choices,w,hw0,hwSum,hwSets,hwMarg⟩ :=
    pm1011_shearer_spread_if_coefficients G hG U T D k B (μ*θ) err Q e hD hk
      (mul_pos hμ hθ) hB hQ0 hQS hT hEff hc₁ hc₂ hErr
      (fun u hu=>(hMom u hu).1) hDegree hBad
  refine ⟨choices,w,hw0,hwSum,?_,hwMarg⟩
  intro J hJ
  obtain ⟨hJU,hI,hBnd⟩ := hwSets J hJ
  exact ⟨hJU,hI,fun v hv=>by rw [hcap v hv _ hJU]; exact hBnd v hv⟩

open scoped BigOperators
open Papers.arxiv_2501_00567

theorem pm1011_actual_weighted_actions {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (U S : Finset V) (hSU : S⊆U) (N : V→Finset V) (D k B C θ err : ℝ) (R : ℕ)
    (hD : 1≤D) (hk : 0<k) (hB : 0≤B) (hC : 0<C) (hθ : 0<θ) (hθ1 : θ≤1)
    (hRelN : ∀ v∈U,N v=G.neighborFinset v∩U)
    (hNsub : ∀ u,N u⊆U) (hsym : ∀ u v,v∈N u↔u∈N v)
    (hdeg : ∀ u,((N u).card:ℝ)≤D)
    (hSdeg : ∀ u∈S,(999/1000:ℝ)*D≤((N u).card:ℝ))
    (hsizeL : (4/10:ℝ)*k*D≤(U.card:ℝ)) (hsizeU : (U.card:ℝ)≤(51/100:ℝ)*k*D)
    (hpow : (1-B/(80*C))^R≤1/2)
    (hcPlain₁ : (996/1000:ℝ)*D/k≤(θ*D)*shearerFunc (θ*D))
    (hcPlain₂ : (996/1000:ℝ)*D/k≤-(θ*D)^2*deriv shearerFunc (θ*D))
    (hcPri₁ : (996/1000:ℝ)*D/k≤((1/4:ℝ)^R*θ*D)*shearerFunc ((1/4:ℝ)^R*θ*D))
    (hcPri₂ : (996/1000:ℝ)*D/k≤-((1/4:ℝ)^R*θ*D)^2*deriv shearerFunc ((1/4:ℝ)^R*θ*D))
    (hθsmall : θ≤B*Real.log 2/2)
    (hErrBig : (U.card:ℝ)*Real.exp (-(B*Real.log 2/2)*D)≤err)
    (hErr : err≤(1/1000:ℝ)/k) :
    pm1011_weighted_actions G N U S D B (C/k) ((104/100:ℝ)/k) := by
  classical
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hAdj (u v : V) (h : v∈N u) : G.Adj u v := by
    have hu : u∈U := hNsub v ((hsym u v).mp h)
    rw [hRelN u hu] at h
    exact (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp h).1
  have hInd (u : V) (v : V) (hv : v∈N u) (w : V) (hw : w∈N u) : ¬G.Adj v w :=
    pm1011_cliqueFree_neighborhood G hG u v w (hAdj u v hv) (hAdj u w hw)
  have hTriangle (u v : V) (h : v∈N u) : Disjoint (N u) (N v) := by
    apply Finset.disjoint_left.mpr
    intro w hwu hwv
    exact hInd u v h w hwu (hAdj v w hwv)
  have hPlain : pm1011_spread_bound G N U (B*D) (fun u=>(99/100:ℝ)/k*(2-((N u).card:ℝ)/D)) := by
    have hh := pm1011_thinned_mask_to_spread G hG U (fun _ : Unit=> (1:ℝ)) (fun _=>U) N D k B 1 θ err
      (fun _ _=>1) hD0 hk hB (by norm_num) hθ hθ1 (by simp) (by simp) (fun _ _ hh=>hh)
      hRelN (by simp) (fun v _=>hdeg v)
      (by intro v hv; simp [pm1011_event_mass,hv])
      (by intro u hu v hv; have hV := hNsub u hv; simp [pm1011_event_mass,hu,hV])
      (by simpa using hcPlain₁) (by simpa using hcPlain₂) hθsmall hErrBig hErr
    simpa using hh
  apply pm1011_weighted_actions_of_two_spread_laws G N U S hSU D k B C hD0 hk hB
    hsizeL hsizeU hNsub hsym hInd (fun u _=>hdeg u) hSdeg hPlain
  intro lam hlam hDiffuse hMacro
  let lamU := fun v => if v∈U then lam v else 0
  have hLam0 (v : V) : 0≤lamU v := by by_cases hv:v∈U <;> simp [lamU,hv,hlam]
  have hLam1 (v : V) : lamU v≤C/k := by
    by_cases hv:v∈U
    · have he := hDiffuse {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
      simpa [lamU,hv] using he
    · simpa [lamU,hv] using div_nonneg hC.le hk.le
  have hLocal (v : V) : (∑ w∈N v,lamU w)≤C/k := by
    calc
      _ = ∑ w∈N v,lam w := Finset.sum_congr rfl (fun w hw=>by simp [lamU,hNsub v hw])
      _ ≤ _ := hDiffuse (N v) (hNsub v) (hInd v)
  have hMacro' : D^2/5≤∑ w∈U,lamU w*∑ x∈U,
      if B*D≤((N w∩N x).card:ℝ) then ((N w∩N x).card:ℝ) else 0 := by
    convert hMacro using 1
    apply Finset.sum_congr rfl
    intro w hw
    simp [lamU,hw]
  let p := fun x : V×V => (1/(4*D*(C/k)))*lamU x.1
  let Srole := pm1011_priority_roles N
  let ρ := pm1011_role_collision Srole p
  let r := fun u v => (1-ρ u v)^R
  have hExp := pm1011_priority_certified_exposure U N lamU D k C B R hD hk hC hB hpow hsym hNsub hdeg hLam0 hLam1 hLocal hsizeU hMacro'
  obtain ⟨hp0,hp1⟩ := pm1011_priority_rate_bounds lamU D k C hD hk hC hLam0 hLam1
  have hNatDeg (u : V) : (N u).card≤Fintype.card V := Finset.card_le_univ _
  obtain ⟨hSelf,hSame⟩ := pm1011_priority_roles_disjoint N (Fintype.card V) hsym hTriangle hNatDeg
  have hNe (u v : V) (h:v∈N u) : u≠v := (hAdj u v h).ne
  have hMasks := pm1011_repeat_role_probabilities U Srole p R hp0 hp1
    (fun u _=>hSelf u) (fun u v=>v∈N u) hNe hSame
  let W := pm1011_repeat_role_weight (V:=V) p R
  let M := pm1011_repeat_role_selected U Srole R
  have hLaw : pm1011_spread_bound G N U (B*D) (fun u=>(99/100:ℝ)/k*(2-(∑ v∈N u,r u v)/D)) := by
    apply pm1011_thinned_mask_to_spread G hG U W M N D k B ((1/4:ℝ)^R) θ err r hD0 hk hB
      (by positivity) hθ hθ1 hMasks.1 hMasks.2.1 hMasks.2.2.1 hRelN
      _ (fun u _=>hdeg u) hMasks.2.2.2.1 _ hcPri₁ hcPri₂ hθsmall hErrBig hErr
    · intro u hu v hv
      obtain ⟨hρ0,hρ1⟩ := hExp.1 u v
      exact ⟨pow_nonneg (sub_nonneg.mpr hρ1) _,pow_le_one₀ (sub_nonneg.mpr hρ1) (sub_le_self _ hρ0)⟩
    · intro u hu v hv
      exact (hMasks.2.2.2.2 u hu v (hNsub u hv) hv).le
  let gain := fun u => ∑ v∈N u,(1-r u v)
  refine ⟨gain,?_,?_⟩
  · have he : (∑ u∈U,(∑ w∈N u,lam w)*gain u) =
      ∑ u∈U,(∑ w∈N u,lamU w)*gain u := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      apply Finset.sum_congr rfl
      intro w hw
      simp [lamU,hNsub u hw]
    rw [he]
    simpa only [gain,r,ρ,Srole,p] using hExp.2
  · have he (u : V) : ((N u).card:ℝ)-gain u=∑ v∈N u,r u v := by
      simp [gain,Finset.sum_sub_distrib]
    simpa only [he] using hLaw
end PM1011FinalPart0

end ProofMeshHelpers
end ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
