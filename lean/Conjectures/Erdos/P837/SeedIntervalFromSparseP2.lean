import Mathlib
import Conjectures.Erdos.P837.SeedIntervalFromSparseP1

namespace ProofMesh.Node_p837_seed_interval_from_sparse_v1
section ProofMeshHelpers

/- Proof module: ConeBoundCombineV2. -/
section PMCombined20

namespace P837SparseCone
open Finset P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxRecDepth 2400 in
theorem positive_apex_bounded_coords (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q y : V→ℝ) (a n L : ℝ) (hn : 0 < n) (hL : 0 < L)
    (hq : ∀ i, q i ≤ (4/9:ℝ)) (hD : ∀ p, pairDegree T p ≤ 2)
    (hmid : ∀ S : Finset V, 200 < S.card → (S.card:ℝ) ≤ n/(100*L) →
      ((inducedEdges T S).card:ℝ) ≤ (S.card:ℝ)^2/13)
    (hy : Feasible a y) (ha : 0 < a) (hb0 : 0<∑i,y i)
    (hp : (4/9:ℝ) < objective T q a y)
    (hSupp : 200 < (posSupport y).card)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y' ≤ objective T q a y) :
    (2/3:ℝ) < (∑ i,y i) ∧ ∀ i,y i < 400*L/n := by
  classical
  let b := ∑i,y i
  let z := fun i : V => y i/b
  let ρ := ∑i,(z i)^2
  let h := 1-2*a/b
  let S := posSupport z
  let N : ℝ := S.card
  let U := inducedEdges T S
  let d := linkWeight U z
  let D := ∑ i,d i
  let B := ∑ i,q i*(z i)^2
  obtain ⟨hz,hzAll,hNorm,hObj,hEq0⟩ := normalized_equations T hT q y a hy ha hb0 hmax
  change 0 < b at hb0
  change ∀i,0 ≤ z i at hz
  change (∑i,z i)=1 at hzAll
  change h=3-2/b at hNorm
  change objective T q a y=b^2*(1-ρ) at hObj
  change ∀ i,0 < y i → (1-h)*(1-z i)+2*linkWeight T z i+q i*(z i)^2=1-ρ at hEq0
  have hey (i : V) : y i=b*z i := by dsimp [z]; field_simp [hb0.ne']
  have hb1 : b ≤ 1 := by
    have ht : a+b=1 := hy.2.2
    linarith only [ht,hy.1]
  have hS : S=posSupport y := by
    ext i
    change i∈posSupport z ↔ i∈posSupport y
    rw [mem_posSupport,mem_posSupport,hey i]
    exact ⟨mul_pos hb0,fun hi => pos_of_mul_pos_right hi hb0.le⟩
  have hNat : 200 < S.card := by rwa [hS]
  have hN : 200 < N := by
    change (200:ℝ) < (S.card:ℝ)
    exact_mod_cast hNat
  have hS1 : ∑ i∈S,z i=1 := (support_sum z z (posSupport_vanish z hz)).trans hzAll
  have hS2 : ∑ i∈S,(z i)^2=ρ := by
    apply support_sum z
    intro i hi
    rw [posSupport_vanish z hz i hi,zero_pow (by decide : (2:ℕ)≠0)]
  have hSD : ∑ i∈S,d i=D := by
    exact support_sum z d (fun i hi => link_induced_zero_off_support T z i hi)
  have hSB : ∑ i∈S,q i*(z i)^2=B := by
    apply support_sum z
    intro i hi
    simp [posSupport_vanish z hz i hi]
  have hρ : 0 < ρ := by
    by_contra! hnρ
    have hf (i : V) : z i=0 := by
      have hh : (z i)^2 ≤ ρ := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      nlinarith only [hh,hnρ,hz i,sq_nonneg (z i)]
    simp [hf] at hzAll
  have hUT : U⊆T := Finset.filter_subset _ _
  have hU (e : Finset V) (he : e∈U) : e.card=3 := hT e (hUT he)
  have hDU (p : VPair V) : pairDegree U p ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hUT)).trans (hD p)
  have hEq (i : V) (hi : i∈S) : (1-h)*(1-z i)+2*d i+q i*(z i)^2=1-ρ := by
    change i∈posSupport z at hi
    have hzpos := (mem_posSupport z i).1 hi
    have hypos : 0 < y i := by rw [hey i]; exact mul_pos hb0 hzpos
    have he := hEq0 i hypos
    change (1-h)*(1-z i)+2*linkWeight (inducedEdges T (posSupport z)) z i+q i*(z i)^2=1-ρ
    rw [link_induced_eq_on_support T z hz i hi]
    exact he
  have hDind (i : V) : d i ≤ ρ-(z i)^2 := linkWeight_le_sum_sq U hDU z i
  have hDtot : D ≤ 1-ρ := by
    unfold D d
    rw [sum_linkWeight U hU]
    calc
      _ ≤ ∑ p : VPair V, 2*(∏ j∈p.val,z j) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDU p)
          (Finset.prod_nonneg (fun j _ => hz j))
      _ = 1-ρ := by
        rw [← Finset.mul_sum, twice_sum_pair_product, hzAll]
        simp [ρ]
  have hBtot : B ≤ (4/9:ℝ)*ρ := by
    unfold B ρ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)
  have hStat : (1-h)*(N-1)+2*D+B=N*(1-ρ) := by
    have hh := Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun i hi => hEq i hi)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_sub_distrib,hS1,hSD,hSB] at hh
    simpa only [N,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  have hWeighted : h*(1-ρ) ≤ 2*ρ := by
    have he : (∑ i∈S,z i*(2*d i+q i*(z i)^2)) =
         (∑ i∈S, ((1-ρ)*z i - (1-h)*(z i-(z i)^2))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hw := congrArg (fun x : ℝ => z i*x) (hEq i hi)
      nlinarith only [hw]
    calc
      h*(1-ρ) = ∑ i∈S,z i*(2*d i+q i*(z i)^2) := by
        rw [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,hS1,hS2]
        ring
      _ ≤ ∑ i∈S,(2*ρ)*z i := by
        apply Finset.sum_le_sum
        intro i _
        have hf : 2*d i+q i*(z i)^2 ≤ 2*ρ := by
          nlinarith only [hDind i,mul_le_mul_of_nonneg_right (hq i) (sq_nonneg (z i)),sq_nonneg (z i)]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hf (hz i)
      _ = 2*ρ := by rw [← Finset.mul_sum,hS1,mul_one]
  have hCS : D^2 ≤ 3*(U.card:ℝ)*ρ^2 := sum_linkWeight_sq_le U hU hDU z
  have hSparse : N ≤ n/(100*L) → (U.card:ℝ) ≤ N^2/13 := by
    intro hh
    exact hmid S hNat hh
  have for_any (i : V) (hi : i∈S) : (2/3:ℝ) < b ∧ z i < 400*L/n := by
    have hCoord : (1-h)*z i ≤ 3*ρ-h := by
      nlinarith only [hEq i hi,hDind i,mul_le_mul_of_nonneg_right (hq i) (sq_nonneg (z i)),sq_nonneg (z i)]
    have hp' : 4/9 < b^2*(1-ρ) := hObj ▸ hp
    obtain ⟨hb',_,_,_,_,hzi⟩ := P837SparseOptimizer.bounds N n L b ρ h D B U.card (z i)
      hN hn hL hb0 hρ (hz i) hp' hNorm hDtot hBtot hStat hWeighted hCoord hCS hSparse
    exact ⟨hb',hzi⟩
  have hS0 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hS0
  refine ⟨(for_any i hi).1,?_⟩
  intro j
  have hcmp : y j ≤ z j := by
    rw [hey]
    exact mul_le_of_le_one_left (hz j) hb1
  by_cases hj : j∈S
  · exact hcmp.trans_lt (for_any j hj).2
  · have hzero : z j=0 := posSupport_vanish z hz j hj
    exact hcmp.trans_lt (hzero ▸ (by positivity : (0:ℝ) < 400*L/n))

end P837SparseCone

end PMCombined20

/- Proof module: ConeZeroApex. -/
section PMCombined21

namespace P837SparseCone
open Finset Filter P837Pair
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma bottom_induced_aff (T : Finset (Finset V)) (q y u : V→ℝ)
    (hu : ∀ i, i∉posSupport y → u i=0) (hy : ∀ i, 0 ≤ y i) (t : ℝ) :
    bottom (inducedEdges T (posSupport y)) q (P837LocalSparse.aff y u t) =
    bottom T q (P837LocalSparse.aff y u t) := by
  unfold bottom inducedEdges
  congr 1
  congr 1
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hm
  have hn : ¬e⊆posSupport y := fun hs => hm (Finset.mem_filter.mpr ⟨he,hs⟩)
  obtain ⟨i,hi,his⟩ := Finset.not_subset.mp hn
  apply Finset.prod_eq_zero hi
  simp [P837LocalSparse.aff, hu i his,posSupport_vanish y hy i his]

lemma linkSum_eq (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3) (y : V→ℝ) :
    P837LocalSparse.linkSum T y = ∑ i, linkWeight T y i := by
  simp_rw [← erase_product_eq_linkWeight T hT y, Finset.sum_filter]
  unfold P837LocalSparse.linkSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have heq : Finset.univ.filter (fun i => i∈e) = e := by ext i; simp
  nth_rw 1 [← heq]
  exact (Finset.sum_filter (s:=Finset.univ) (fun i => i∈e) (fun i=>∏ j∈e.erase i,y j))

lemma derivative_weighted_cubes (q y u : V→ℝ) (c : ℝ)
    (h : ∀ i,y i=0 ∨ u i=c) :
    HasDerivAt (fun t => ∑ i,q i*(P837LocalSparse.aff y u t i)^3)
      (3*c*(∑ i,q i*(y i)^2)-3*(∑ i,q i*(y i)^3)) 0 := by
  have hx (i : V) : HasDerivAt (fun t => P837LocalSparse.aff y u t i) (u i-y i) 0 := by
    have hh := (hasDerivAt_const (x := (0:ℝ)) (c := y i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (u i-y i))
    convert hh using 1
    · funext t; rfl
    · ring
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset V))
    (fun i _ => ((hx i).pow 3).const_mul (q i))
  convert hd using 1
  simp only [P837LocalSparse.aff,zero_mul,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases h i with h0|hc
  · simp [h0]
  · rw [hc]; ring

set_option maxRecDepth 2400 in
theorem zero_apex_impossible (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q y : V→ℝ) (hq : ∀ i, q i ≤ (4/9:ℝ)) (hD : ∀ p, pairDegree T p ≤ 2)
    (hy : Feasible 0 y) (hp : (4/9:ℝ) < objective T q 0 y)
    (hN : 200 < (posSupport y).card)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y' ≤ objective T q 0 y) :
    False := by
  classical
  let S := posSupport y
  let U := inducedEdges T S
  let N : ℝ := S.card
  let c : ℝ := 1/N
  let u : V→ℝ := fun i => if i∈S then c else 0
  let ρ : ℝ := ∑ i,(y i)^2
  let D : ℝ := ∑ i,linkWeight U y i
  let B : ℝ := ∑ i,q i*(y i)^2
  have hySum : ∑ i,y i=1 := by simpa using hy.2.2
  have hN' : (200:ℝ) < N := by
    change (200:ℝ) < (S.card:ℝ)
    exact_mod_cast hN
  have hN0 : N≠0 := ne_of_gt (by linarith only [hN'])
  have hu0 (i : V) (hi : i∉S) : u i=0 := if_neg hi
  have huS (i : V) (hi : i∈S) : u i=c := if_pos hi
  have huSum : ∑ i,u i=1 := by
    unfold u
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j => j∈S) = S := by ext j; simp
    rw [hf]
    simp only [Finset.sum_const,nsmul_eq_mul]
    change N*(1/N)=1
    field_simp
  have hUs : U⊆T := Finset.filter_subset _ _
  have hU (e : Finset V) (he : e∈U) : e.card=3 := hT e (hUs he)
  have hUin (e : Finset V) (he : e∈U) (i : V) (hi : i∈e) : u i=c :=
    huS i ((Finset.mem_filter.mp he).2 hi)
  have hDU (p : VPair V) : pairDegree U p ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hUs)).trans (hD p)
  have hρ : 0 ≤ ρ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hDtot : D ≤ 1-ρ := by
    unfold D
    rw [sum_linkWeight U hU]
    calc
      _ ≤ ∑ p : VPair V,2*(∏ j∈p.val,y j) := by
        apply Finset.sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDU p)
          (Finset.prod_nonneg (fun j _ => hy.2.1 j))
      _ = 1-ρ := by
        rw [← Finset.mul_sum,twice_sum_pair_product,hySum]
        simp [ρ]
  have hBtot : B ≤ (4/9:ℝ)*ρ := by
    unfold B ρ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)
  have hdir (i : V) : y i=0 ∨ u i=c := by
    by_cases hi : i∈S
    · exact Or.inr (huS i hi)
    · exact Or.inl (posSupport_vanish y hy.2.1 i hi)
  have haff0 (i : V) : P837LocalSparse.aff y u 0 i=y i := by simp [P837LocalSparse.aff]
  have hnonneg (i : V) : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ P837LocalSparse.aff y u t i := by
    by_cases hi : i∈S
    · have hc : Continuous (fun t : ℝ => P837LocalSparse.aff y u t i) := by
        unfold P837LocalSparse.aff; fun_prop
      have hp0 : 0 < P837LocalSparse.aff y u 0 i := by rwa [haff0,← mem_posSupport]
      exact (hc.continuousAt.eventually_const_lt hp0).mono (fun t ht => le_of_lt ht)
    · filter_upwards with t
      simp [P837LocalSparse.aff, posSupport_vanish y hy.2.1 i hi,hu0 i hi]
  let f : ℝ→ℝ := fun t => bottom U q (P837LocalSparse.aff y u t)
  have hm : IsLocalMax f 0 := by
    have hall : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,0 ≤ P837LocalSparse.aff y u t i :=
      Filter.eventually_all.mpr hnonneg
    filter_upwards [hall] with t ht
    have hfeas : Feasible 0 (P837LocalSparse.aff y u t) := by
      refine ⟨le_rfl,ht,?_⟩
      simp only [P837LocalSparse.aff,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_sub_distrib,huSum,hySum,sub_self,mul_zero,add_zero,zero_add]
    have hh := hmax _ _ hfeas
    have hf : P837LocalSparse.aff y u 0=y := funext haff0
    change bottom U q (P837LocalSparse.aff y u t) ≤ bottom U q (P837LocalSparse.aff y u 0)
    change bottom (inducedEdges T (posSupport y)) q _ ≤ bottom (inducedEdges T (posSupport y)) q _
    rw [bottom_induced_aff T q y u hu0 hy.2.1, bottom_induced_aff T q y u hu0 hy.2.1,hf]
    simpa [objective] using hh
  have hd := ((P837LocalSparse.derivative_lag_toward_constant U hU y u c hUin).const_mul 6).add
    (derivative_weighted_cubes q y u c hdir)
  have hder : HasDerivAt f (3*(c*(2*D+B) - bottom U q y)) 0 := by
    convert hd using 1
    · rfl
    · rw [linkSum_eq U hU]
      unfold D B bottom P837LocalSparse.lag
      ring
  have hZ := hm.hasDerivAt_eq_zero hder
  have hP : bottom U q y=objective T q 0 y := by
    have hf : P837LocalSparse.aff y u 0=y := funext haff0
    have hR := bottom_induced_aff T q y u hu0 hy.2.1 0
    rw [hf] at hR
    simpa [objective] using hR
  apply P837SparseOptimizer.apex_zero_impossible hN' hp hρ hDtot hBtot
  rw [hP] at hZ
  dsimp [c] at hZ
  field_simp [hN0] at hZ
  linarith only [hZ]

end P837SparseCone

end PMCombined21

/- Proof module: ConeOptimizerAssembly. -/
section PMCombined22

namespace P837SparseCone
open Finset P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma objective_restrict_support (T : Finset (Finset V)) (q y : V→ℝ) (a : ℝ)
    (hy : ∀ i,0 ≤ y i) :
    objective (inducedEdges T (posSupport y)) q a y=objective T q a y := by
  unfold objective
  have h := bottom_induced_aff T q y (fun _=>0) (fun _ _=>rfl) hy 0
  have hf : P837LocalSparse.aff y (fun _=>0) 0=y := by funext i; simp [P837LocalSparse.aff]
  rw [hf] at h
  exact congrArg (fun b=>3*a*coneMass y+b) h

lemma objective_zero_bottom (T : Finset (Finset V)) (q : V→ℝ) (a : ℝ)
    (hT : ∀ e∈T,e.card=3) :
    objective T q a (fun _=>0)=0 := by
  have h : (∑ e∈T,∏ _i∈e,(0:ℝ))=0 := by
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.prod_const,hT e he]
    norm_num
  unfold objective bottom
  rw [h]
  simp [coneMass]

lemma support_small_induced (T : Finset (Finset V)) (S : Finset V) (hS : S.card ≤ 200)
    (hT : ∀ e∈T,e.card=3)
    (hsmall : ∀ C : Finset V, 2 ≤ C.card → C.card ≤ 200 → (inducedEdges T C).card ≤ C.card-2)
    (A : Finset V) (hA : 2 ≤ A.card) :
    (inducedEdges (inducedEdges T S) A).card ≤ A.card-2 := by
  classical
  have hAT : inducedEdges (inducedEdges T S) A ⊆ inducedEdges T A := by
    intro e he
    obtain ⟨hs,ha⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,ha⟩
  by_cases hA' : A.card ≤ 200
  · exact (Finset.card_le_card hAT).trans (hsmall A hA hA')
  · by_cases hS' : 2 ≤ S.card
    · have hh := (Finset.card_le_card (Finset.filter_subset (fun e : Finset V => e⊆A)
        (inducedEdges T S))).trans (hsmall S hS' hS)
      exact hh.trans (by omega)
    · have hz : inducedEdges T S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ht,hs⟩ := Finset.mem_filter.mp he
        have he' := Finset.card_le_card hs
        rw [hT e ht] at he'
        omega
      rw [hz]
      simp [inducedEdges]

theorem full_optimizer_bound_of_small (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q : V→ℝ) (hq : ∀ i,q i ≤ (4/9:ℝ)) (n L : ℝ) (hn : 0 < n) (hL : 0 < L)
    (hD : ∀ p, pairDegree T p ≤ 2)
    (hmid : ∀ S : Finset V, 200 < S.card → (S.card:ℝ) ≤ n/(100*L) →
      ((inducedEdges T S).card:ℝ) ≤ (S.card:ℝ)^2/13)
    (hsmall : ∀ C : Finset V, 2 ≤ C.card → C.card ≤ 200 → (inducedEdges T C).card ≤ C.card-2)
    (smallCap : ∀ (U : Finset (Finset V)), (∀ e∈U,e.card=3) →
      (∀ A : Finset V,2 ≤ A.card → (inducedEdges U A).card ≤ A.card-2) →
      (∀ p,pairDegree U p ≤ 2) →
      ∀ a y, Feasible a y → objective U q a y ≤ (4/9:ℝ))
    (a : ℝ) (y : V→ℝ) (hy : Feasible a y)
    (hp : (4/9:ℝ) < objective T q a y)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y'≤objective T q a y) :
    (2/3:ℝ) < (∑ i,y i) ∧ ∀ i,y i < 400*L/n := by
  let S := posSupport y
  let U := inducedEdges T S
  have hSupp : 200 < S.card := by
    by_contra! h
    have hUT : U⊆T := Finset.filter_subset _ _
    have hU : ∀ e∈U,e.card=3 := fun e he=>hT e (hUT he)
    have hDU (p : VPair V) : pairDegree U p ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hUT)).trans (hD p)
    have hCap := smallCap U hU (support_small_induced T S h hT hsmall) hDU a y hy
    rw [show objective U q a y=objective T q a y from objective_restrict_support T q y a hy.2.1] at hCap
    exact (not_lt_of_ge hCap) hp
  have ha : 0 < a := by
    by_contra! h
    have h0 : a=0 := le_antisymm h hy.1
    subst a
    exact zero_apex_impossible T hT q y hq hD hy hp hSupp hmax
  have hb : 0<∑ i,y i := by
    by_contra! h
    have hzero (i : V) : y i=0 :=
      le_antisymm ((Finset.single_le_sum (fun j _=>hy.2.1 j) (Finset.mem_univ i)).trans h) (hy.2.1 i)
    rw [show y=(fun _=>0) from funext hzero,objective_zero_bottom T q a hT] at hp
    norm_num at hp
  exact positive_apex_bounded_coords T hT q y a n L hn hL hq hD hmid hy ha hb hp hSupp hmax

end P837SparseCone

end PMCombined22

/- Proof module: ConeCapVerified. -/
section PMCombined23

namespace P837SparseCone
open Finset P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma small_cap (U : Finset (Finset V)) (hU : ∀ e∈U,e.card=3)
    (hsmall : ∀ A : Finset V,2 ≤ A.card → (inducedEdges U A).card ≤ A.card-2)
    (hD : ∀ p,pairDegree U p ≤ 2) (q : V→ℝ) (hq : ∀ i,q i ≤ (4/9:ℝ))
    (a : ℝ) (y : V→ℝ) (hy : Feasible a y) :
    objective U q a y ≤ (4/9:ℝ) := by
  simpa only [P837LocalSparse.coneValue,P837LocalSparse.lag,objective,bottom,coneMass,add_assoc] using
    (P837LocalSparse.sparse_cone_bound U hU hsmall hD q (4/9) a y
      le_rfl hq hy.1 hy.2.1 hy.2.2)

theorem optimizer_bound (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q : V→ℝ) (hq : ∀ i,q i ≤ (4/9:ℝ)) (n L : ℝ) (hn : 0 < n) (hL : 0 < L)
    (hD : ∀ p,pairDegree T p ≤ 2)
    (hmid : ∀ S : Finset V, 200 < S.card → (S.card:ℝ) ≤ n/(100*L) →
      ((inducedEdges T S).card:ℝ) ≤ (S.card:ℝ)^2/13)
    (hsmall : ∀ C : Finset V, 2 ≤ C.card → C.card ≤ 200 → (inducedEdges T C).card ≤ C.card-2)
    (a : ℝ) (y : V→ℝ) (hy : Feasible a y)
    (hp : (4/9:ℝ) < objective T q a y)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y'≤objective T q a y) :
    (2/3:ℝ) < (∑ i,y i) ∧ ∀ i,y i < 400*L/n :=
  full_optimizer_bound_of_small T hT q hq n L hn hL hD hmid hsmall
    (fun U hU hS hD a y hy=>small_cap U hU hS hD q hq a y hy) a y hy hp hmax

end P837SparseCone

end PMCombined23

/- Proof module: ConeEdgeCrossing. -/
section PMCombined24

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma objective_remove_edge (U : Finset (Finset V)) (e : Finset V) (he : e∈U)
    (q y : V→ℝ) (a : ℝ) :
    objective U q a y = objective (U.erase e) q a y + 6*(∏ i∈e,y i) := by
  have h := Finset.sum_erase_add U (fun d=>∏ i∈d,y i) he
  unfold objective bottom
  linarith only [h]

theorem edge_crossing (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q : V→ℝ) (p cap : ℝ) (hp : (4/9:ℝ) < p) (hc : 0 ≤ cap)
    (M : Finset (Finset V)→ℝ)
    (hmax : ∀ U⊆T, (∃ a y, Feasible a y ∧ objective U q a y=M U) ∧
      ∀ a y, Feasible a y → objective U q a y ≤ M U)
    (hCoords : ∀ U⊆T, ∀ a y, Feasible a y → objective U q a y=M U →
      (4/9:ℝ) < M U → ∀ i, y i ≤ cap)
    (hEmpty : M ∅≤p) (hFull : p < M T) :
    ∃ U⊆T, p < M U ∧ M U-p ≤ 6*cap^3 := by
  classical
  suffices H : ∀ U⊆T, p < M U → ∃ W⊆T, p < M W ∧ M W-p ≤ 6*cap^3 by exact H T (subset_refl _) hFull
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hUT hU
    have hu : U.Nonempty := by
      by_contra! h
      have h0 : U=∅ := h
      rw [h0] at hU
      exact (not_lt_of_ge hEmpty) hU
    obtain ⟨e,he⟩ := hu
    have hErase : U.erase e⊆T := (Finset.erase_subset _ _).trans hUT
    by_cases hs : p < M (U.erase e)
    · exact ih (U.erase e) (Finset.erase_ssubset he) hErase hs
    refine ⟨U,hUT,hU,?_⟩
    obtain ⟨a,y,hy,hey⟩ := (hmax U hUT).1
    have hs' : M (U.erase e) ≤ p := le_of_not_gt hs
    have hb : objective (U.erase e) q a y ≤ p := ((hmax _ hErase).2 a y hy).trans hs'
    have hcoord := hCoords U hUT a y hy hey (hp.trans hU)
    have hprod : (∏ i∈e,y i) ≤ cap^3 := by
      calc
        _ ≤ ∏ _i∈e,cap := Finset.prod_le_prod₀ (fun i _ => hy.2.1 i) (fun i _ => hcoord i)
        _ = cap^3 := by rw [Finset.prod_const,hT e (hUT he)]
    rw [← hey,objective_remove_edge U e he]
    linarith only [hb,hprod]

lemma uniform_value (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (n : ℝ) (hn : n≠0) (hV : (Fintype.card V:ℝ)=n) :
    objective T (fun _=>4/9) (1/3) (fun _=>2/(3*n)) =
      4/9-4/(9*n)+16*(T.card:ℝ)/(9*n^3)+32/(243*n^2) := by
  unfold objective coneMass bottom
  have hProd (e : Finset V) (he : e∈T) :
      (∏ _i∈e,(2:ℝ)/(3*n))=(2/(3*n))^3 := by rw [Finset.prod_const,hT e he]
  rw [Finset.sum_congr rfl hProd]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hV]
  field_simp
  ring

end P837SparseCone

end PMCombined24

/- Proof module: ConeCompact. -/
section PMCombined25

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma objective_continuous (T : Finset (Finset V)) (q : V→ℝ) :
    Continuous (fun w : Option V→ℝ => objective T q (w none) (fun i=>w (some i))) := by
  have ha : Continuous (fun w : Option V→ℝ => w none) := continuous_apply none
  have hy (i : V) : Continuous (fun w : Option V→ℝ => w (some i)) := continuous_apply (some i)
  have hs : Continuous (fun w : Option V→ℝ => ∑ i : V,w (some i)) :=
    continuous_finsetSum _ (fun i _=>hy i)
  have hsq : Continuous (fun w : Option V→ℝ => ∑ i : V,(w (some i))^2) :=
    continuous_finsetSum _ (fun i _=>(hy i).pow 2)
  have he : Continuous (fun w : Option V→ℝ => ∑ e∈T,∏ i∈e,w (some i)) :=
    continuous_finsetSum _ (fun e _=>continuous_finsetProd _ (fun i _=>hy i))
  have hq : Continuous (fun w : Option V→ℝ => ∑ i : V,q i*(w (some i))^3) :=
    continuous_finsetSum _ (fun i _=>continuous_const.mul ((hy i).pow 3))
  exact ((continuous_const.mul ha).mul ((hs.pow 2).sub hsq)).add ((continuous_const.mul he).add hq)

lemma simplex_maximum (f : (Option V→ℝ)→ℝ) (hc : Continuous f) :
    ∃ z : Option V→ℝ, z∈stdSimplex ℝ (Option V) ∧
      ∀ u : Option V→ℝ, u∈stdSimplex ℝ (Option V) → f u ≤ f z := by
  classical
  obtain ⟨z,hz,hm⟩ := (isCompact_stdSimplex ℝ (Option V)).exists_isMaxOn
    ⟨Pi.single none 1,single_mem_stdSimplex ℝ (none : Option V)⟩ hc.continuousOn
  exact ⟨z,hz,fun u hu=>hm hu⟩

lemma restrict_feasible (u : Option V→ℝ) (hu : u∈stdSimplex ℝ (Option V)) :
    Feasible (u none) (fun i=>u (some i)) := by
  have hsum : ∑ i : Option V,u i=1 := hu.2
  rw [Fintype.sum_option] at hsum
  exact ⟨hu.1 none,fun i=>hu.1 (some i),hsum⟩

lemma of_feasible_simplex (a : ℝ) (y : V→ℝ) (hy : Feasible a y) :
    (fun o : Option V=>o.elim a y)∈stdSimplex ℝ (Option V) := by
  refine ⟨?_,?_⟩
  · intro o
    cases o
    · exact hy.1
    · exact hy.2.1 _
  · change ∑ i : Option V, i.elim a y=1
    rw [Fintype.sum_option]
    exact hy.2.2

theorem exists_maximizer (T : Finset (Finset V)) (q : V→ℝ) :
    ∃ a y, Feasible a y ∧
      ∀ a' y', Feasible a' y' → objective T q a' y'≤objective T q a y := by
  let f (w : Option V→ℝ) := objective T q (w none) (fun i=>w (some i))
  obtain ⟨z,hz,hmax⟩ := simplex_maximum f (objective_continuous T q)
  refine ⟨z none,fun i=>z (some i),restrict_feasible z hz,?_⟩
  intro a y hy
  have h := hmax (fun o : Option V=>o.elim a y) (of_feasible_simplex a y hy)
  simpa only [f,Option.elim_none,Option.elim_some] using h

noncomputable def maximizer (T : Finset (Finset V)) (q : V→ℝ) : ℝ × (V→ℝ) :=
  ⟨(exists_maximizer T q).choose,(exists_maximizer T q).choose_spec.choose⟩

noncomputable def optimum (T : Finset (Finset V)) (q : V→ℝ) : ℝ :=
  objective T q (maximizer T q).1 (maximizer T q).2

lemma maximizer_feasible (T : Finset (Finset V)) (q : V→ℝ) :
    Feasible (maximizer T q).1 (maximizer T q).2 :=
  (exists_maximizer T q).choose_spec.choose_spec.1

lemma le_optimum (T : Finset (Finset V)) (q y : V→ℝ) (a : ℝ)
    (hy : Feasible a y) : objective T q a y ≤ optimum T q :=
  (exists_maximizer T q).choose_spec.choose_spec.2 a y hy

lemma bottom_cubic_le_one (a : ℝ) (y : V→ℝ) (hy : Feasible a y) :
    ∑ i,(y i)^3 ≤ 1 := by
  have hsum : ∑ i,y i ≤ 1 := by linarith only [hy.1,hy.2.2]
  calc
    _ ≤ ∑ i,y i := by
      apply Finset.sum_le_sum
      intro i _
      have h0 := hy.2.1 i
      have h1 := (Finset.single_le_sum (fun j _ => hy.2.1 j) (Finset.mem_univ i)).trans hsum
      have h2 : (y i)^2 ≤ 1 := by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1),h1]
      nlinarith only [mul_le_mul_of_nonneg_right h2 h0]
    _ ≤ _ := hsum

lemma objective_coeff_difference (T : Finset (Finset V)) (q r y : V→ℝ) (a : ℝ) :
    objective T r a y-objective T q a y = ∑ i,(r i-q i)*(y i)^3 := by
  unfold objective bottom
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

lemma optimum_sub_le (T : Finset (Finset V)) (q r : V→ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i,r i-q i ≤ c) :
    optimum T r - optimum T q ≤ c := by
  let z := maximizer T r
  have hz : Feasible z.1 z.2 := maximizer_feasible T r
  have hd := objective_coeff_difference T q r z.2 z.1
  have hq := le_optimum T q z.2 z.1 hz
  have hs : (∑ i,(r i-q i)*(z.2 i)^3) ≤ c := by
    calc
      _ ≤ ∑ i,c*(z.2 i)^3 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (h i) (pow_nonneg (hz.2.1 i) _)
      _ ≤ c := by
        rw [←Finset.mul_sum]
        simpa using mul_le_mul_of_nonneg_left (bottom_cubic_le_one z.1 z.2 hz) hc
  change objective T r z.1 z.2 - optimum T q ≤ c
  linarith only [hd,hq,hs]

theorem optimum_line_continuous (T : Finset (Finset V)) (R : Finset V) (q : V→ℝ) :
    Continuous (fun t : ℝ => optimum T (fun i => if i∈R then t else q i)) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
  constructor
  · have h := optimum_sub_le T (fun i=>if i∈R then s else q i)
        (fun i=>if i∈R then t else q i) |s-t| (abs_nonneg _) (by
          intro i
          by_cases hi : i∈R
          · simp only [if_pos hi]
            have h := neg_le_abs (s-t)
            linarith only [h]
          · simp [hi])
    linarith only [h]
  · apply optimum_sub_le T _ _ _ (abs_nonneg _)
    intro i
    split_ifs <;> first | exact le_abs_self (s-t) | simp

end P837SparseCone

end PMCombined25

/- Proof module: Starter. -/
section PMCombined26

namespace P837Starter

noncomputable def order (ε : ℝ) : ℕ := ⌊1/(40*ε)⌋₊
noncomputable def scale (n : ℕ) : ℝ := 400 * Real.exp 2000 * (Real.log (n:ℝ))^2
noncomputable def reserve (K : ℝ) : ℕ := ⌈(10:ℝ)^10 * K^10⌉₊

theorem order_bounds (ε : ℝ) (hε : 0 < ε) (he : ε ≤ Real.exp (-1000000000)) :
    100000000 < Real.log (order ε:ℝ) ∧
      (1/80:ℝ) ≤ (order ε:ℝ)*ε ∧ (order ε:ℝ)*ε ≤ 1/40 := by
  let x : ℝ := 1/(40*ε)
  have hx : 0 < x := by positivity
  have hsmall : ε ≤ 1/80 := by
    refine he.trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1000000000:ℝ)])
  have h2 : 2 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < 40*ε)).2
    linarith
  have hfloor : x < (order ε:ℝ)+1 := Nat.lt_floor_add_one x
  have hhalf : x/2 < (order ε:ℝ) := by linarith
  have htop : (order ε:ℝ) ≤ x := Nat.floor_le hx.le
  have hxe : x*ε = 1/40 := by dsimp [x]; field_simp
  have hm1 : (1/80:ℝ) ≤ (order ε:ℝ)*ε := by
    have hh := mul_le_mul_of_nonneg_right hhalf.le hε.le
    linarith only [hh,hxe]
  have hm2 : (order ε:ℝ)*ε ≤ 1/40 := by
    simpa only [hxe] using mul_le_mul_of_nonneg_right htop hε.le
  have hComp : Real.exp (100000000:ℝ) * 80 ≤ Real.exp 1000000000 := by
    have hl : 80 ≤ Real.exp (900000000:ℝ) := by
      linarith [Real.add_one_le_exp (900000000:ℝ)]
    have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos (100000000:ℝ)).le
    rw [← Real.exp_add, show (100000000:ℝ)+900000000=1000000000 by norm_num] at hh
    exact hh
  have he' : Real.exp (100000000:ℝ) * (80*ε) ≤ 1 := by
    calc
      _ = (Real.exp (100000000:ℝ)*80)*ε := by ring
      _ ≤ Real.exp 1000000000*Real.exp (-1000000000) :=
        mul_le_mul hComp he hε.le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have he'' : Real.exp (100000000:ℝ) ≤ x/2 := by
    have hex : x/2 = 1/(80*ε) := by dsimp [x]; field_simp <;> ring
    rw [hex]
    exact (le_div_iff₀ (by positivity)).2 he'
  exact ⟨(Real.lt_log_iff_exp_lt (by linarith [hx])).2 (he''.trans_lt hhalf),hm1,hm2⟩

theorem reserve_bounds (n : ℕ) (hT : (100000000:ℝ) ≤ Real.log (n:ℝ)) :
    1 ≤ scale n ∧ 8*(reserve (scale n):ℝ)*(scale n)^3 < (n:ℝ) ∧
    (10:ℝ)^10*(scale n)^10 ≤ (reserve (scale n):ℝ) := by
  let T := Real.log (n:ℝ)
  let K := scale n
  let k := reserve K
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 1 ≤ T^2 := by nlinarith [sq_nonneg (T-1)]
  have hK : 1 ≤ K := by
    have he : 1 ≤ Real.exp (2000:ℝ) := by linarith [Real.add_one_le_exp (2000:ℝ)]
    change 1 ≤ 400 * Real.exp 2000 * T^2
    calc
      (1:ℝ) ≤ 400*1*1 := by norm_num
      _ ≤ _ := by gcongr
  have hKp : 0 < K := by linarith
  have hK10 : 1 ≤ K^10 := one_le_pow₀ hK
  have hklo : (10:ℝ)^10*K^10 ≤ (k:ℝ) := Nat.le_ceil _
  have hku : (k:ℝ) ≤ 2*(10:ℝ)^10*K^10 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (10:ℝ)^10*K^10 by positivity)
    change (k:ℝ) < (10:ℝ)^10*K^10+1 at h
    linarith only [h,hK10]
  have hlogBase : Real.log (100000000:ℝ) ≤ 100 := by
    have h : Real.log (10:ℝ) ≤ 9 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
    rw [show (100000000:ℝ)=(10:ℝ)^8 by norm_num, Real.log_pow]
    norm_num
    linarith only [h]
  have hlogT : Real.log T ≤ 100 + T/100000000 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hTp (by norm_num : (0:ℝ) < 100000000))
    rw [Real.log_div hTp.ne' (by norm_num)] at h
    linarith only [h,hlogBase]
  have hlogK : Real.log K = Real.log 400 + 2000 + 2*Real.log T := by
    change Real.log (400*Real.exp 2000*T^2) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow]; norm_num
  have h400 : Real.log (400:ℝ) ≤ 400 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 400)]
  have h16 : Real.log (16:ℝ) ≤ 16 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have h10 : Real.log (10:ℝ) ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hln : Real.log (16*(10:ℝ)^10*K^13) < T := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, hlogK]
    norm_num
    linarith only [h400,h16,h10,hlogT,hT]
  have hn : 0 < (n:ℝ) := by
    by_contra! hh
    have he : (n:ℝ)=0 := le_antisymm hh (Nat.cast_nonneg _)
    rw [he, Real.log_zero] at hT
    linarith
  have hbound : 16*(10:ℝ)^10*K^13 < (n:ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hn]
    exact hln
  refine ⟨hK,?_ ,hklo⟩
  calc
    _ ≤ 8*(2*(10:ℝ)^10*K^10)*K^3 := by gcongr
    _ = 16*(10:ℝ)^10*K^13 := by ring
    _ < _ := hbound

end P837Starter
end PMCombined26

/- Proof module: Extras. -/
section PMCombined27

namespace P837Starter

theorem reserve_consequences {K k n ε : ℝ}
    (hK : 1 ≤ K) (hk : (10:ℝ)^10*K^10 ≤ k) (hn : 8*k*K^3 < n)
    (hε : 0 < ε) (he : (1/80:ℝ) ≤ n*ε) :
    (729/4:ℝ)*K^3 < n ∧ 2361960*K^8 < n^3 ∧
    314928*K^7 ≤ k ∧ 12754584*K^10/(n*ε) ≤ k ∧
    k < n/(3*K-1) ∧ k*K/n < 1/6 := by
  have hK0 : 0 ≤ K := by linarith
  have h3 : 1 ≤ K^3 := one_le_pow₀ hK
  have h8 : 1 ≤ K^8 := one_le_pow₀ hK
  have h10 : 1 ≤ K^10 := one_le_pow₀ hK
  have hk1 : (10:ℝ)^10 ≤ k := by
    have hh := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ (10:ℝ)^10)
    linarith only [hh,hk]
  have hk0 : 0 ≤ k := by linarith
  have hn0 : 0 < n := lt_of_le_of_lt (by positivity : 0 ≤ 8*k*K^3) hn
  have hnK : (8*10^10:ℝ)*K^13 < n := by
    have h := mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ 8*K^3 by positivity)
    have heq : (8*10^10:ℝ)*K^13 = ((10:ℝ)^10*K^10)*(8*K^3) := by ring
    rw [heq]
    exact h.trans_lt (by convert hn using 1 <;> ring)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith : (729/4:ℝ) ≤ 8*k)
      (pow_nonneg hK0 3)).trans_lt hn
  · have h := pow_lt_pow_left₀ hnK (by positivity : 0 ≤ (8*10^10:ℝ)*K^13) (by decide : (3:ℕ) ≠ 0)
    have heq : ((8*10^10:ℝ)*K^13)^3 = (8*10^10:ℝ)^3*K^39 := by ring
    rw [heq] at h
    calc
      _ ≤ (8*10^10:ℝ)^3*K^8 := by gcongr <;> norm_num
      _ ≤ (8*10^10:ℝ)^3*K^39 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) (by positivity)
      _ < _ := h
  · calc
      _ ≤ (10:ℝ)^10*K^7 := by gcongr <;> norm_num
      _ ≤ (10:ℝ)^10*K^10 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) (by positivity)
      _ ≤ k := hk
  · apply (div_le_iff₀ (mul_pos hn0 hε)).2
    calc
      _ ≤ ((10:ℝ)^10*K^10)*(1/80) := by
        have hh := mul_le_mul_of_nonneg_right
          (by norm_num : (12754584:ℝ) ≤ (10:ℝ)^10/80) (pow_nonneg hK0 10)
        nlinarith only [hh]
      _ ≤ k*(1/80) := by gcongr
      _ ≤ _ := by gcongr
  · apply (lt_div_iff₀ (by linarith : 0 < 3*K-1)).2
    have hK13 : K ≤ K^3 := by simpa using (pow_le_pow_right₀ hK (by decide : 1 ≤ (3:ℕ)))
    have hA : 3*K-1 ≤ 8*K^3 := by linarith
    have hh := mul_le_mul_of_nonneg_left hA hk0
    exact hh.trans_lt (by convert hn using 1 <;> ring)
  · apply (div_lt_iff₀ hn0).2
    have hK13 : K ≤ K^3 := by simpa using (pow_le_pow_right₀ hK (by decide : 1 ≤ (3:ℕ)))
    have hh := mul_le_mul_of_nonneg_left hK13 hk0
    nlinarith only [hh,hn,mul_nonneg hk0 (pow_nonneg hK0 3)]

theorem uniform_gap {n ε : ℝ} (hn : 10 ≤ n) (he : n*ε ≤ 1/40) :
    4/(45*n)-16/(9*n^3) ≥ 1/(20*n) ∧ ε < 1/(20*n) := by
  have hn0 : 0 < n := by linarith
  have hn2 : 100 ≤ n^2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hn 2
    norm_num at hh
    exact hh
  constructor
  · have hb : 0 ≤ (4/45:ℝ)*n^2 - 16/9 - (1/20)*n^2 := by linarith only [hn2]
    have hc := div_nonneg hb (pow_nonneg hn0.le 3)
    have heq : ((4/45:ℝ)*n^2 - 16/9 - (1/20)*n^2)/n^3 =
        4/(45*n)-16/(9*n^3)-1/(20*n) := by field_simp [hn0.ne'] <;> ring
    rw [heq] at hc
    linarith only [hc]
  · apply (lt_div_iff₀ (by positivity : 0 < 20*n)).2
    nlinarith only [he]

theorem starter_rounding_loss {ε n K δ : ℝ} (hn : 0 < n) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hd : δ ≤ 81*K^3/(4*n)) (hCube : 2361960*K^8 < n^3)
    (he : (1/80:ℝ) ≤ n*ε) :
    36*K^2*δ^2/n^2 ≤ (59049/4:ℝ)*K^8/n^4 ∧
    (59049/4:ℝ)*K^8/n^4 < 1/(160*n) ∧ 1/(160*n) ≤ ε/2 := by
  have hδ2 := pow_le_pow_left₀ hδ hd 2
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 36*K^2*(81*K^3/(4*n))^2/n^2 := by gcongr
      _ = _ := by field_simp [hn.ne'] <;> ring
  · apply (lt_div_iff₀ (by positivity : 0 < 160*n)).2
    have hb : 2361960*K^8/n^3 < 1 :=
      (div_lt_iff₀ (by positivity : 0 < n^3)).2 (by simpa only [one_mul] using hCube)
    have hc : (59049/4:ℝ)*K^8/n^4*(160*n) = 2361960*K^8/n^3 := by
      field_simp [hn.ne'] <;> ring
    simpa only [hc] using hb
  · apply (div_le_iff₀ (by positivity : 0 < 160*n)).2
    nlinarith only [he]

end P837Starter
end PMCombined27

/- Proof module: ConeStarterCrossing. -/
section PMCombined28

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniform_value_high (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (n ε : ℝ) (hV : (Fintype.card V:ℝ)=n)
    (hn : 10 ≤ n) (he : n*ε ≤ 1/40)
    (hEdges : (3/10:ℝ)*n^2-1 ≤ (T.card:ℝ)) :
    4/9+ε < optimum T (fun _=>(4/9:ℝ)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hFeas : Feasible (1/3) (fun _ : V=>2/(3*n)) := by
    refine ⟨by norm_num,fun _=>by positivity,?_⟩
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hV]
    field_simp
    <;> ring
  have hMax := le_optimum T (fun _=>(4/9:ℝ)) (fun _=>2/(3*n)) (1/3) hFeas
  rw [uniform_value T hT n hn0.ne' hV] at hMax
  have hh := P837Starter.uniform_gap hn he
  have hc : (16*(T.card:ℝ))/(9*n^3) ≥ 8/(15*n)-16/(9*n^3) := by
    have hmul := mul_le_mul_of_nonneg_left hEdges (by norm_num : (0:ℝ) ≤ 16)
    apply (le_div_iff₀ (by positivity : 0 < 9*n^3)).2
    have hEq : (8/(15*n)-16/(9*n^3))*(9*n^3)=16*((3/10:ℝ)*n^2-1) := by
      field_simp [hn0.ne'] <;> ring
    rw [hEq]
    simpa only [mul_comm] using hmul
  have hSum : (8:ℝ)/(15*n)-4/(9*n)=4/(45*n) := by
    field_simp [hn0.ne'] <;> ring
  have hplus : 0 ≤ (32:ℝ)/(243*n^2) := by positivity
  linarith only [hMax,hh.1,hh.2,hc,hSum,hplus]

theorem starter_choose_edges (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (n ε K : ℝ) (hV : (Fintype.card V:ℝ)=n) (hn : 10 ≤ n)
    (hε : 0 < ε) (he : n*ε ≤ 1/40) (hK : 0 ≤ K)
    (hEdges : (3/10:ℝ)*n^2-1 ≤ (T.card:ℝ))
    (hEmpty : optimum (∅ : Finset (Finset V)) (fun _=>(4/9:ℝ)) ≤ 4/9)
    (hCoords : ∀ U⊆T, ∀ a y, Feasible a y →
      objective U (fun _=>4/9) a y=optimum U (fun _=>4/9) →
      (4/9:ℝ) < optimum U (fun _=>4/9) → ∀ i,y i ≤ K/n) :
    ∃ U⊆T, 4/9+ε < optimum U (fun _=>4/9) ∧
      optimum U (fun _=>4/9)-(4/9+ε) ≤ 6*K^3/n^3 := by
  have hn0 : 0 < n := by linarith only [hn]
  let q : V→ℝ := fun _=>4/9
  have H (U : Finset (Finset V)) (_ : U⊆T) :
      (∃ a y, Feasible a y ∧ objective U q a y=optimum U q) ∧
        ∀ a y, Feasible a y → objective U q a y ≤ optimum U q :=
    ⟨⟨(maximizer U q).1,(maximizer U q).2,maximizer_feasible U q,rfl⟩,
      fun a y hy => le_optimum U q y a hy⟩
  obtain ⟨U,hUT,hOpen,hGap⟩ :=
    edge_crossing T hT q (4/9+ε) (K/n) (by linarith only [hε])
      (div_nonneg hK hn0.le) (fun U=>optimum U q) H hCoords
      (hEmpty.trans (by linarith only [hε]))
      (uniform_value_high T hT n ε hV hn he hEdges)
  refine ⟨U,hUT,hOpen,?_⟩
  convert hGap using 1 <;> field_simp [hn0.ne'] <;> ring

end P837SparseCone

end PMCombined28

/- Proof module: ConeTuning. -/
section PMCombined29

namespace P837SparseCone

theorem tune_down (g : ℝ→ℝ) (base p x step rate slow fast : ℝ)
    (hcont : Continuous g) (hbase : base < p) (hstep : 0 < step)
    (hr : 0 < rate) (hslow : 0 < slow) (hfast : 0 < fast)
    (hAt : slow ≤ g x-p) (hUp : g x-p ≤ rate*step)
    (hSlope : ∀ s∈Set.Icc (x-step) x, ∀ t∈Set.Icc s x, base < g s →
      rate*(t-s) < g t-g s ∧ g t-g s ≤ fast*(t-s)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ step ∧ g (x-d)=p ∧ slow/fast ≤ d := by
  have hleft : g (x-step) ≤ p := by
    by_contra! h
    have hs : x-step ∈ Set.Icc (x-step) x := ⟨le_rfl,by linarith only [hstep]⟩
    have ht : x ∈ Set.Icc (x-step) x := ⟨hs.2,le_rfl⟩
    have hS := (hSlope (x-step) hs x ht (hbase.trans h)).1
    linarith only [hS,h,hUp]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show x-step ≤ x by linarith only [hstep])
    hcont.continuousOn (show p ∈ Set.Icc (g (x-step)) (g x) from
      ⟨hleft,by linarith only [hslow,hAt]⟩)
  have hlt : s < x := by
    refine lt_of_le_of_ne hs.2 ?_
    intro heq
    rw [heq] at he
    linarith only [he,hAt,hslow]
  have hS := (hSlope s hs x ⟨hs.2,le_rfl⟩ (by rwa [he])).2
  refine ⟨x-s,by linarith only [hlt],by linarith only [hs.1],by convert he using 2 <;> ring,?_⟩
  rw [div_le_iff₀ hfast]
  rw [he] at hS
  nlinarith only [hS,hAt]

theorem tune_down_simple (g : ℝ→ℝ) (base p x step rate : ℝ)
    (hcont : Continuous g) (hbase : base < p) (hstep : 0 < step)
    (hx : p < g x) (hUp : g x-p ≤ rate*step)
    (hSlope : base < g (x-step) → rate*step < g x-g (x-step)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ step ∧ g (x-d)=p := by
  have hA : g (x-step) ≤ p := by
    by_contra! h
    have hs := hSlope (hbase.trans h)
    linarith only [hs,h,hUp]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (show x-step ≤ x by linarith only [hstep])
    hcont.continuousOn (show p ∈ Set.Icc (g (x-step)) (g x) from ⟨hA,hx.le⟩)
  have hz' : z < x := by
    refine lt_of_le_of_ne hz.2 ?_
    intro e
    rw [e] at he
    linarith only [he,hx]
  exact ⟨x-z,by linarith only [hz'],by linarith only [hz.1],by convert he using 2 <;> ring⟩

end P837SparseCone

end PMCombined29

/- Proof module: ConeCoeffShift. -/
section PMCombined30

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def lineCoeff (R : Finset V) (q : V→ℝ) (t : ℝ) (i : V) :=
  if i∈R then t else q i

theorem objective_line_shift (T : Finset (Finset V)) (R : Finset V) (q y : V→ℝ)
    (a s t : ℝ) :
    objective T (lineCoeff R q t) a y-objective T (lineCoeff R q s) a y =
      (t-s)*(∑ i∈R,(y i)^3) := by
  classical
  rw [objective_coeff_difference,Finset.mul_sum]
  conv_rhs => rw [← show (Finset.univ : Finset V).filter (fun i=>i∈R)=R from by ext i; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i∈R <;> simp [lineCoeff,h]

theorem line_slope_brackets (T : Finset (Finset V)) (R : Finset V) (q : V→ℝ) (s t : ℝ) :
    let xs := (maximizer T (lineCoeff R q s)).2
    let xt := (maximizer T (lineCoeff R q t)).2
    (t-s)*(∑ i∈R,(xs i)^3) ≤ optimum T (lineCoeff R q t)-optimum T (lineCoeff R q s) ∧
    optimum T (lineCoeff R q t)-optimum T (lineCoeff R q s) ≤ (t-s)*(∑ i∈R,(xt i)^3) := by
  dsimp only
  let zs := maximizer T (lineCoeff R q s)
  let zt := maximizer T (lineCoeff R q t)
  have hs := objective_line_shift T R q zs.2 zs.1 s t
  have ht := objective_line_shift T R q zt.2 zt.1 s t
  have hls := le_optimum T (lineCoeff R q t) zs.2 zs.1 (maximizer_feasible T (lineCoeff R q s))
  have hlt := le_optimum T (lineCoeff R q s) zt.2 zt.1 (maximizer_feasible T (lineCoeff R q t))
  change objective T (lineCoeff R q s) zt.1 zt.2 ≤ objective T (lineCoeff R q s) zs.1 zs.2 at hlt
  change objective T (lineCoeff R q t) zs.1 zs.2 ≤ objective T (lineCoeff R q t) zt.1 zt.2 at hls
  unfold optimum
  change (t-s)*(∑ i∈R,(zs.2 i)^3) ≤ objective T (lineCoeff R q t) zt.1 zt.2 -
      objective T (lineCoeff R q s) zs.1 zs.2 ∧ _ 
  exact ⟨by linarith only [hs,hls],by linarith only [ht,hlt]⟩

theorem line_monotone (T : Finset (Finset V)) (R : Finset V) (q : V→ℝ) :
    Monotone (fun t => optimum T (lineCoeff R q t)) := by
  intro s t h
  have hs := (line_slope_brackets T R q s t).1
  have hn : 0≤∑i∈R,((maximizer T (lineCoeff R q s)).2 i)^3 :=
    Finset.sum_nonneg (fun i _ => pow_nonneg ((maximizer_feasible T (lineCoeff R q s)).2.1 i) 3)
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h) hn).trans hs)

end P837SparseCone

end PMCombined30

/- Proof module: ConeCubicMass. -/
section PMCombined31

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cube_sum_sparse_jensen (S : Finset V) (y : V→ℝ) (hy : ∀ i,0 ≤ y i)
    (n : ℝ) (hn : 0 < n) (hV : (Fintype.card V:ℝ)=n) :
    (∑ i∈S,y i)^3 / n^2 ≤ ∑ i∈S,(y i)^3 := by
  classical
  let u : V→ℝ := fun i=>if i∈S then y i else 0
  have hu (i : V) : 0 ≤ u i := by unfold u; split_ifs; exact hy _; exact le_rfl
  have h := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset V)
      (fun _ => 1/n) u (by intro i hi; positivity) (by
        simp [Finset.sum_const,nsmul_eq_mul,hV,hn.ne']) (fun i _ => hu i) 3
  have h1 : ∑ i,u i=∑ i∈S,y i := by
    unfold u
    rw [←Finset.sum_filter]
    simp
  have h2 : ∑ i,(u i)^3=∑ i∈S,(y i)^3 := by
    simp_rw [u,apply_ite (fun v:ℝ=>v^3),zero_pow (by decide : (3:ℕ)≠0)]
    rw [←Finset.sum_filter]
    simp
  rw [←Finset.mul_sum,←Finset.mul_sum,h1,h2] at h
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  have hn3 : 0 < n^3 := pow_pos hn 3
  have ht := mul_le_mul_of_nonneg_right h hn3.le
  convert ht using 1 <;> field_simp <;> ring

theorem cube_sum_upper (S : Finset V) (y : V→ℝ) (hy : ∀ i,0 ≤ y i)
    (m : ℝ) (hm : 0 ≤ m) (hcap : ∀ i,y i ≤ m) (hMass : ∑ i,y i ≤ 1) :
    (∑ i∈S,(y i)^3) ≤ m^2 := by
  calc
    _ ≤ ∑ i∈S,m^2*y i := by
      apply Finset.sum_le_sum
      intro i _
      have h := pow_le_pow_left₀ (hy i) (hcap i) 2
      nlinarith only [mul_le_mul_of_nonneg_right h (hy i)]
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left
         ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hy i)).trans hMass)
           (sq_nonneg m)
      simpa using h

theorem reserve_exists (y : V→ℝ) (hy : ∀ i,0 ≤ y i) (n K : ℝ) (hn : 0 < n)
    (hV : (Fintype.card V:ℝ)=n) (hk : 1 ≤ K) (k : ℕ) (hs : 8*(k:ℝ)*K^3 < n)
    (hcap : ∀ i,y i ≤ K/n) (hmass : (2/3:ℝ)<∑ i,y i) :
    ∃ R : Finset V, R.card=k ∧ ∀ i∈R,1/(3*n) ≤ y i := by
  classical
  let S : Finset V := Finset.univ.filter (fun i=>1/(3*n) ≤ y i)
  have hw : k ≤ S.card := by
    by_contra! h
    have hSc : (S.card:ℝ) ≤ k := by exact_mod_cast h.le
    have hSK : (S.card:ℝ)*(K/n) ≤ 1/8 := by
      have hKN : 0 ≤ K/n := by positivity
      have hK2 : 1 ≤ K^2 := by nlinarith only [hk,sq_nonneg (K-1)]
      have hK3 : K ≤ K^3 := by nlinarith only [mul_le_mul_of_nonneg_right hK2 (show 0 ≤ K by linarith)]
      have hh := mul_le_mul_of_nonneg_left hK3 (show 0 ≤ (8:ℝ)*k by positivity)
      have hs' : (k:ℝ)*(K/n) ≤ 1/8 := by
        have ht : (k:ℝ)*K ≤ (1/8:ℝ)*n := by nlinarith only [hs,hh]
        convert (div_le_iff₀ hn).2 ht using 1 <;> ring
      exact (mul_le_mul_of_nonneg_right hSc hKN).trans hs'
    have hSsum : ∑ i∈S,y i ≤ (S.card:ℝ)*(K/n) := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=S) (fun i _ => hcap i))
    have hCsum : ∑ i∈Finset.univ \ S,y i ≤ (1/3:ℝ) := by
      calc
        _ ≤ ∑ _i∈Finset.univ \ S,1/(3*n) := by
          apply Finset.sum_le_sum
          intro i hi
          apply le_of_not_ge
          intro hp
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hp⟩)
        _ ≤ n*(1/(3*n)) := by
          simp only [Finset.sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← hV,←Finset.card_univ]
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : Finset.univ \ S⊆Finset.univ)
        _ = _ := by field_simp
    have ht := Finset.sum_sdiff (Finset.subset_univ S) (f:=y)
    linarith only [hmass,hSK,hSsum,hCsum,ht]
  obtain ⟨R,hRS,hR⟩ := Finset.exists_subset_card_eq hw
  exact ⟨R,hR,fun i hi=>(Finset.mem_filter.mp (hRS hi)).2⟩

end P837SparseCone

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem reserve_cubes (R : Finset V) (y : V→ℝ) (n : ℝ) (hn : 0 < n)
    (h : ∀ i∈R,1/(3*n) ≤ y i) :
    (R.card:ℝ)/(27*n^3)≤∑ i∈R,(y i)^3 := by
  have hi : (1:ℝ)/(3*n) ≥ 0 := by positivity
  calc
    _ = ∑ _i∈R,((1:ℝ)/(3*n))^3 := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      field_simp <;> ring
    _ ≤ _ := Finset.sum_le_sum fun i hm => pow_le_pow_left₀ hi (h i hm) 3

theorem complement_cubes (R : Finset V) (y : V→ℝ) (n K : ℝ) (hn : 0 < n)
    (hV : (Fintype.card V:ℝ)=n) (hy : ∀ i,0 ≤ y i) (hcap : ∀ i,y i ≤ K/n)
    (hMass : (2/3:ℝ)<∑ i,y i) (hReserve : (R.card:ℝ)*K/n < 1/6) :
    (1:ℝ)/(8*n^2)<∑ i∈Finset.univ \ R,(y i)^3 := by
  let C : Finset V := Finset.univ \ R
  have hR : ∑ i∈R,y i < (1/6:ℝ) := by
    have hh := (Finset.sum_le_sum (s:=R) (fun i _=>hcap i))
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    rw [mul_div_assoc] at hReserve
    exact hh.trans_lt hReserve
  have hsum : (1/2:ℝ)<∑ i∈C,y i := by
    have hh := Finset.sum_sdiff (Finset.subset_univ R) (f:=y)
    change (∑ i∈C,y i)+(∑ i∈R,y i)=∑ i,y i at hh
    linarith only [hMass,hR,hh]
  have h := cube_sum_sparse_jensen C y hy n hn hV
  have ht := pow_lt_pow_left₀ hsum (by norm_num : (0:ℝ) ≤ 1/2) (by decide : (3:ℕ)≠0)
  norm_num at ht
  calc
    _ = ((1/8:ℝ)/n^2) := by ring
    _ < ((∑ i∈C,y i)^3)/n^2 := div_lt_div_of_pos_right ht (sq_pos_of_pos hn)
    _ ≤ _ := h

end P837SparseCone

end PMCombined31

/- Proof module: ConeUniformTune. -/
section PMCombined32

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tune_uniform_coefficient (T : Finset (Finset V)) (ε n K : ℝ)
    (hε : 0 < ε) (hn : 0 < n) (hK : 0 < K) (hV : (Fintype.card V:ℝ)=n)
    (hParam : (729/4:ℝ)*K^3 < n)
    (hOpen : 4/9+ε < optimum T (fun _=>(4/9:ℝ)))
    (hGap : optimum T (fun _=>(4/9:ℝ))-(4/9+ε) ≤ 6*K^3/n^3)
    (hMass : ∀ s : ℝ, 0 ≤ s → s ≤ 4/9 → (4/9:ℝ) < optimum T (fun _=>s) →
      (2/3:ℝ)<∑ i,(maximizer T (fun _=>s)).2 i) :
    ∃ δ, 0 < δ ∧ δ ≤ 81*K^3/(4*n) ∧ δ < 1/9 ∧
      optimum T (fun _=>4/9-δ)=4/9+ε := by
  classical
  let g := fun s : ℝ => optimum T (fun _=>s)
  let step : ℝ := 81*K^3/(4*n)
  let rate : ℝ := 8/(27*n^2)
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstepUp : step < 1/9 := by
    dsimp [step]
    apply (div_lt_iff₀ (by positivity : 0 < 4*n)).2
    linarith only [hParam]
  have eqRate : rate*step=6*K^3/n^3 := by
    dsimp [rate,step]; field_simp [hn.ne'] <;> ring
  have hg : g = fun t => optimum T (lineCoeff Finset.univ (fun _=>0) t) := by
    funext t
    unfold g lineCoeff
    simp
  have hc : Continuous g := by
    rw [hg]
    exact optimum_line_continuous T Finset.univ _
  have hSlope (s t : ℝ) (hst : s < t) (h₀ : 0 ≤ s) (h₁ : s ≤ 4/9) (hOs : (4/9:ℝ) < g s) :
      rate*(t-s) < g t-g s := by
    let z := maximizer T (fun _=>s)
    have hz : Feasible z.1 z.2 := maximizer_feasible T (fun _=>s)
    have h1 := cube_sum_sparse_jensen (Finset.univ : Finset V) z.2 hz.2.1 n hn hV
    have h2 := hMass s h₀ h₁ hOs
    have h3 := pow_lt_pow_left₀ h2 (by norm_num : (0:ℝ) ≤ 2/3) (by decide : (3:ℕ)≠0)
    have h4 : rate<∑ i,(z.2 i)^3 := by
      dsimp [rate]
      calc
        _ = ((2/3:ℝ)^3)/n^2 := by ring
        _ < (∑ i,z.2 i)^3/n^2 := div_lt_div_of_pos_right h3 (sq_pos_of_pos hn)
        _ ≤ _ := h1
    have hDiff := objective_coeff_difference T (fun _=>s) (fun _=>t) z.2 z.1
    have ht := le_optimum T (fun _=>t) z.2 z.1 hz
    have h5 := mul_lt_mul_of_pos_left h4 (sub_pos.mpr hst)
    simp only [← Finset.mul_sum] at hDiff
    change objective T (fun _=>t) z.1 z.2-g s=(t-s)*∑ i,(z.2 i)^3 at hDiff
    change objective T (fun _=>t) z.1 z.2 ≤ g t at ht
    nlinarith only [hDiff,ht,h5]
  obtain ⟨δ,hδ,hδstep,hδEq⟩ := tune_down_simple g (4/9) (4/9+ε) (4/9) step rate
    hc (by linarith only [hε]) hstep hOpen (by rwa [eqRate])
    (fun hh => by
      have h := hSlope (4/9-step) (4/9) (by linarith only [hstep])
        (by linarith only [hstepUp]) (by linarith only [hstep]) hh
      have e : (4/9:ℝ)-(4/9-step)=step := by ring
      rwa [e] at h)
  exact ⟨δ,hδ,hδstep,hδstep.trans_lt hstepUp,hδEq⟩

end P837SparseCone

end PMCombined32

/- Proof module: ConeUniformToSplit. -/
section PMCombined33

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tune_split_coefficient (T : Finset (Finset V)) (R : Finset V)
    (p s δ n K : ℝ) (hp : (4/9:ℝ) < p) (hδ : 0 < δ) (hδUp : δ < 1/9)
    (hEq : s=4/9-δ) (hn : 0 < n) (hK : 0 < K) (hV : (Fintype.card V:ℝ)=n)
    (hR : R.Nonempty) (hRange : (R.card:ℝ)*K/n < 1/6)
    (hRoom : 8*(R.card:ℝ)*K^3 < n)
    (hStart : optimum T (fun _=>s)=p)
    (hSelected : ∀ i∈R,1/(3*n) ≤ (maximizer T (fun _=>s)).2 i)
    (hMax : ∀ q : V→ℝ, (∀ i,q i ≤ (4/9:ℝ)) →
      (4/9:ℝ) < optimum T q → (2/3:ℝ)<∑ i,(maximizer T q).2 i ∧
        (∀ i,(maximizer T q).2 i ≤ K/n)) :
    let C := Finset.univ \ R
    let g := fun t => optimum T (lineCoeff C (fun _=>4/9) t)
    ∃ d, 0 < d ∧ d ≤ 8*δ*(R.card:ℝ)*K^3/n ∧ d ≤ δ ∧ g (s-d)=p ∧
      δ*(R.card:ℝ)/(27*K^2*n) ≤ d := by
  classical
  dsimp only
  let C : Finset V := Finset.univ \ R
  let g : ℝ→ℝ := fun t=>optimum T (lineCoeff C (fun _=>4/9) t)
  let step : ℝ := 8*δ*(R.card:ℝ)*K^3/n
  let l : ℝ := δ*(R.card:ℝ)/(27*n^3)
  let upper : ℝ := K^2/n^2
  let rate : ℝ := 1/(8*n^2)
  have hcard : (0:ℝ) < (R.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hR
  have hstep : 0 < step := by dsimp [step]; positivity
  have hstepUp : step ≤ δ := by
    dsimp [step]
    apply (div_le_iff₀ hn).2
    have hc := mul_le_mul_of_nonneg_left hRoom.le hδ.le
    nlinarith only [hc]
  have hs : s ≤ 4/9 := by linarith only [hEq,hδ]
  have hsR : s-step ≤ s := by linarith only [hstep]
  have hQ (r : ℝ) (hr : r ≤ 4/9) (i : V) : lineCoeff C (fun _=>4/9) r i ≤ (4/9:ℝ) := by
    unfold lineCoeff
    split_ifs <;> linarith
  have hLfun (i : V) : lineCoeff C (fun _=>4/9) s i = lineCoeff R (fun _=>s) (4/9) i := by
    by_cases hi : i∈R <;> simp [C,lineCoeff,hi]
  have hRfun (i : V) : lineCoeff R (fun _=>s) s i=s := by simp [lineCoeff]
  have hgInc := line_slope_brackets T R (fun _=>s) s (4/9)
  rw [show lineCoeff R (fun _=>s) s=(fun _=>s) from funext hRfun,←funext hLfun,hStart] at hgInc
  change (4/9-s)*(∑ i∈R,((maximizer T (fun _=>s)).2 i)^3) ≤ g s-p ∧
    g s-p ≤ (4/9-s)*(∑ i∈R,((maximizer T (lineCoeff C (fun _=>4/9) s)).2 i)^3) at hgInc
  have hl : l ≤ g s-p := by
    have h1 := reserve_cubes R (maximizer T (fun _=>s)).2 n hn hSelected
    dsimp only [l]
    rw [show (4/9:ℝ)-s=δ by linarith only [hEq]] at hgInc
    have hh := (mul_le_mul_of_nonneg_left h1 hδ.le).trans hgInc.1
    simpa only [mul_div_assoc] using hh
  have hgs : (4/9:ℝ) < g s := by
    have hl0 : 0 < l := by dsimp [l]; positivity
    linarith only [hl0,hl,hp]
  have hUpper : g s-p ≤ rate*step := by
    let z := (maximizer T (lineCoeff C (fun _=>4/9) s)).2
    have hcap := (hMax _ (hQ s hs) hgs).2
    have hi (i : V) : (z i)^3 ≤ (K/n)^3 := pow_le_pow_left₀
      ((maximizer_feasible T (lineCoeff C (fun _=>4/9) s)).2.1 i) (hcap i) 3
    have hSumCap : (∑ i∈R,(z i)^3) ≤ (R.card:ℝ)*(K/n)^3 := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=R) (fun i _=>hi i)
    have ht : g s-p ≤ δ*((R.card:ℝ)*(K/n)^3) := by
      refine hgInc.2.trans ?_
      rw [show (4/9:ℝ)-s=δ by linarith only [hEq]]
      exact mul_le_mul_of_nonneg_left hSumCap hδ.le
    convert ht using 1
    dsimp [rate,step]
    field_simp [hn.ne'] <;> ring
  have hSlope (a : ℝ) (ha : a∈Set.Icc (s-step) s) (b : ℝ) (hb : b∈Set.Icc a s)
      (hga : (4/9:ℝ) < g a) :
      rate*(b-a) ≤ g b-g a ∧
      (a < b → rate*(b-a) < g b-g a) ∧ g b-g a ≤ upper*(b-a) := by
    let za := maximizer T (lineCoeff C (fun _=>4/9) a)
    let zb := maximizer T (lineCoeff C (fun _=>4/9) b)
    have hMa := hMax _ (hQ a (ha.2.trans hs)) hga
    have hgb : (4/9:ℝ) < g b := hga.trans_le (line_monotone T C (fun _=>4/9) hb.1)
    have hMb := hMax _ (hQ b (hb.2.trans hs)) hgb
    have hFa : Feasible za.1 za.2 := maximizer_feasible T _
    have hFb : Feasible zb.1 zb.2 := maximizer_feasible T _
    have hLo := complement_cubes R za.2 n K hn hV hFa.2.1 hMa.2 hMa.1 hRange
    have hTb : (∑ i,zb.2 i) ≤ 1 := by linarith only [hFb.1,hFb.2.2]
    have hHi := cube_sum_upper C zb.2 hFb.2.1 (K/n) (by positivity) hMb.2 hTb
    have he := line_slope_brackets T C (fun _=>4/9) a b
    have hf : (K/n)^2=upper := by dsimp [upper]; ring
    rw [hf] at hHi
    refine ⟨?_,?_,?_⟩
    · have h := mul_le_mul_of_nonneg_left hLo.le (sub_nonneg.mpr hb.1)
      rw [mul_comm rate]
      exact h.trans he.1
    · intro hlt
      have h := mul_lt_mul_of_pos_left hLo (sub_pos.mpr hlt)
      rw [mul_comm rate]
      exact h.trans_le he.1
    · rw [mul_comm upper]
      exact he.2.trans (mul_le_mul_of_nonneg_left hHi (sub_nonneg.mpr hb.1))
  have hGcont : Continuous g := optimum_line_continuous T C _
  obtain ⟨d,hd,hstepd,hgd⟩ := tune_down_simple g (4/9) p s step rate hGcont hp hstep
    (by have hl0 : 0 < l := by dsimp [l]; positivity
        linarith only [hl,hl0]) hUpper (fun hlow=>by
          have ht := (hSlope (s-step) ⟨le_rfl,hsR⟩ s ⟨hsR,le_rfl⟩ hlow).2.1
            (by linarith only [hstep])
          have he : s-(s-step)=step := by ring
          simpa only [he] using ht)
  refine ⟨d,hd,hstepd,hstepd.trans hstepUp,hgd,?_⟩
  have hInc := (hSlope (s-d) ⟨by linarith only [hstepd],by linarith only [hd]⟩
    s ⟨by linarith only [hd],le_rfl⟩ (by rwa [hgd])).2.2
  have hInc' : l ≤ upper*d := by
    have hE : s-(s-d)=d := by ring
    rw [hgd,hE] at hInc
    exact hl.trans hInc
  have hUpperPos : 0 < upper := by dsimp [upper]; positivity
  have hd' : l/upper ≤ d := (div_le_iff₀ hUpperPos).2 (by simpa only [mul_comm upper] using hInc')
  convert hd' using 1
  dsimp [l,upper]
  field_simp [hn.ne',hK.ne'] <;> ring

end P837SparseCone

end PMCombined33

/- Proof module: Round. -/
section PMCombined34

namespace P837Transfer

noncomputable def a : ℝ := 4/9
noncomputable def κ : ℝ := 1000/729
noncomputable def upIndex (x : ℝ) : ℕ := ⌈1/x⌉₊
noncomputable def downIndex (x : ℝ) : ℕ := ⌊1/x⌋₊
noncomputable def upError (x : ℝ) : ℝ := x-1/(upIndex x:ℝ)
noncomputable def downError (x : ℝ) : ℝ := 1/(downIndex x:ℝ)-x
noncomputable def curve (x : ℝ) : ℝ := x^2/(1+x)
noncomputable def beta (m : ℕ) : ℝ := a*(1-1/(m:ℝ))

theorem curve_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : curve x ≤ curve y := by
  have hy := hx.trans h
  unfold curve
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+x+x*y by positivity)
  nlinarith only [hh]

theorem up_round {x : ℝ} (hx : 0 < x) :
    1 ≤ upIndex x ∧ 0 ≤ upError x ∧ upError x ≤ curve x ∧
    beta (upIndex x) = a*(1-x)+a*upError x := by
  have hi : 0 < 1/x := by positivity
  have hl : 1/x ≤ (upIndex x:ℝ) := Nat.le_ceil _
  have hu : (upIndex x:ℝ) < 1/x+1 := Nat.ceil_lt_add_one hi.le
  have hp : 0 < (upIndex x:ℝ) := hi.trans_le hl
  have hpN : 0 < upIndex x := by exact_mod_cast hp
  have h0 : 0 ≤ upError x := by
    unfold upError
    apply sub_nonneg.mpr
    have h := one_div_le_one_div_of_le hi hl
    simpa using h
  have hC : upError x ≤ curve x := by
    have h := one_div_le_one_div_of_le hp hu.le
    unfold upError curve
    have he : x - 1/(1/x+1) = x^2/(1+x) := by
      field_simp [hx.ne',show 1+x ≠ 0 by positivity] <;> ring
    rw [← he]
    linarith only [h]
  exact ⟨hpN,h0,hC,by unfold beta upError; ring⟩

theorem upError_le_curve {x : ℝ} (hx : 0 ≤ x) : upError x ≤ curve x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [upError,curve]
  · exact (up_round h).2.2.1

theorem upError_first {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : upError x ≤ 1/2 := by
  exact (upError_le_curve hx).trans ((curve_mono hx h1).trans (by norm_num [curve]))

theorem upError_second {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 11/16) : upError x ≤ 3/16 := by
  by_cases h : x ≤ 1/2
  · exact (upError_le_curve hx).trans ((curve_mono hx h).trans (by norm_num [curve]))
  · have hx0 : 0 < x := by linarith
    have hhi : 1/x ≤ (2:ℝ) := (div_le_iff₀ hx0).2 (by linarith)
    have hlo : (1:ℝ) < 1/x := (lt_div_iff₀ hx0).2 (by linarith)
    have hu : upIndex x ≤ 2 := Nat.ceil_le.mpr (by simpa using hhi)
    have he : 1 < upIndex x := by
      have hcast : (1:ℝ) < (upIndex x:ℝ) := hlo.trans_le (Nat.le_ceil _)
      exact_mod_cast hcast
    have htwo : upIndex x = 2 := by omega
    unfold upError
    rw [htwo]
    norm_num
    linarith

theorem down_round {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    1 ≤ downIndex x ∧ 0 ≤ downError x ∧ downError x ≤ x^2/(1-x) ∧
    beta (downIndex x) = a*(1-x)-a*downError x := by
  have hi : 0 < 1/x := by positivity
  have hb : 0 < 1/x-1 := by
    have h : (1:ℝ) < 1/x := (lt_div_iff₀ hx).2 (by simpa)
    linarith
  have hl : 1/x < (downIndex x:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (downIndex x:ℝ) ≤ 1/x := Nat.floor_le hi.le
  have hp : 0 < (downIndex x:ℝ) := by linarith
  have hpN : 0 < downIndex x := by exact_mod_cast hp
  have h0 : 0 ≤ downError x := by
    unfold downError
    apply sub_nonneg.mpr
    have h := one_div_le_one_div_of_le hp hu
    simpa using h
  have hC : downError x ≤ x^2/(1-x) := by
    have hm : 1/x-1 ≤ (downIndex x:ℝ) := by linarith
    have hh := one_div_le_one_div_of_le hb hm
    have he : 1/(1/x-1)-x = x^2/(1-x) := by
      have h1' : 1-x ≠ 0 := sub_ne_zero.mpr h1.ne'
      field_simp [hx.ne',h1'] <;> ring
    rw [← he]
    unfold downError
    linarith only [hh]
  exact ⟨hpN,h0,hC,by unfold beta downError; ring⟩

theorem downError_bound {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    downError x ≤ x^2/(1-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [downError,downIndex]
  · exact (down_round h h1).2.2.1

theorem compensation_cap {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    κ*upError x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (upError_first hx hx1) (by norm_num [κ] : 0 ≤ κ)
  exact h.trans (by norm_num [κ])

end P837Transfer
end PMCombined34

/- Proof module: CubicBudget. -/
section PMCombined35

namespace P837Starter

theorem cubic_lower_budget {n K δ k loss t : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hδ : 0 < δ)
    (hd : δ ≤ 81*K^3/(4*n))
    (hk : 314928*K^7 ≤ k)
    (ht : δ*k/(27*K^2*n) ≤ t)
    (hl : loss ≤ 36*K^2*δ^2/n^2) :
    k/(432*K^2*n^3) ≤ (t-8*n^2*loss)/(8*δ*n^2) := by
  have h1 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 8*n^2)
  have hc : 8*n^2*(36*K^2*δ^2/n^2) = 288*K^2*δ^2 := by
    field_simp [hn.ne']
    <;> ring
  rw [hc] at h1
  have hDiff : δ*k/(27*K^2*n) - 288*K^2*δ^2 ≤ t - 8*n^2*loss :=
    sub_le_sub ht h1
  have hu : 36*K^2*δ/n^2 ≤ 729*K^5/n^3 := by
    calc
      _ ≤ 36*K^2*(81*K^3/(4*n))/n^2 := by gcongr
      _ = _ := by field_simp [hn.ne'] <;> ring
  have hbase : 729*K^5/n^3 ≤ k/(432*K^2*n^3) := by
    apply (le_div_iff₀ (by positivity : 0 < 432*K^2*n^3)).2
    have he : (729*K^5/n^3)*(432*K^2*n^3) = 314928*K^7 := by
      field_simp [hn.ne'] <;> ring
    simpa only [he] using hk
  calc
    _ ≤ k/(216*K^2*n^3) - 36*K^2*δ/n^2 := by
      have he : k/(216*K^2*n^3) = 2*(k/(432*K^2*n^3)) := by ring
      rw [he]
      linarith only [hu.trans hbase]
    _ = (δ*k/(27*K^2*n) - 288*K^2*δ^2)/(8*δ*n^2) := by
      field_simp [hn.ne',hK.ne',hδ.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right hDiff (by positivity)

theorem cubic_recovery_budget {n K ε k loss : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hε : 0 < ε)
    (hk : 12754584*K^10/(n*ε) ≤ k)
    (hLoss : loss ≤ (59049/4:ℝ)*K^8/n^4) :
    loss ≤ (ε/2)*(k/(432*K^2*n^3)) := by
  have h := (div_le_iff₀ (mul_pos hn hε)).1 hk
  calc
    _ ≤ (59049/4:ℝ)*K^8/n^4 := hLoss
    _ = (12754584*K^10)/(864*K^2*n^4) := by
      field_simp [hn.ne',hK.ne'] <;> ring
    _ ≤ (k*(n*ε))/(864*K^2*n^4) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp [hn.ne',hK.ne'] <;> ring

end P837Starter
end PMCombined35

/- Proof module: ConeStarterRound. -/
section PMCombined36

namespace P837SparseCone

lemma starter_beta_convention (m : ℕ) :
    P837Transfer.beta m = (4/9:ℝ)*(1-(m:ℝ)⁻¹) := by
  simp [P837Transfer.beta,P837Transfer.a,one_div]

theorem starter_round_coefficient (s δ : ℝ) (hδ : 0 < δ) (hδh : δ < 1/9)
    (hs1 : δ ≤ 4/9-s) (hs2 : 4/9-s ≤ 2*δ) :
    ∃ m : ℕ, 0 < m ∧ 0 ≤ s-P837Transfer.beta m ∧
      s-P837Transfer.beta m ≤ 36*δ^2 := by
  let x : ℝ := (4/9-s)/(4/9)
  have h0 : 0 < x := by
    dsimp [x]
    exact div_pos (hδ.trans_le hs1) (by norm_num)
  have hhalf : x ≤ 1/2 := by
    dsimp [x]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4/9)).2
    linarith only [hs2,hδh]
  have hx : x < 1 := by linarith only [hhalf]
  obtain ⟨hm,he0,he1,heq⟩ := P837Transfer.down_round h0 hx
  have hmul := mul_le_mul_of_nonneg_left he1 (by norm_num : (0:ℝ) ≤ 4/9)
  have hIdentity : (4/9:ℝ)*(1-x)=s := by dsimp [x]; ring
  change P837Transfer.beta (P837Transfer.downIndex x) =
    (4/9:ℝ)*(1-x)-(4/9:ℝ)*P837Transfer.downError x at heq
  rw [hIdentity] at heq
  refine ⟨P837Transfer.downIndex x,by omega,?_,?_⟩
  · rw [heq]
    linarith only [he0]
  · rw [heq]
    have hscale : x ≤ (9/2:ℝ)*δ := by dsimp [x]; linarith only [hs2]
    have hx2 := pow_le_pow_left₀ h0.le hscale 2
    have he2 : (4/9:ℝ)*(x^2/(1-x)) ≤ (8/9:ℝ)*x^2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sub_pos.mpr hx)).2
      nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/2-x by linarith)]
    have hb := mul_le_mul_of_nonneg_left hx2 (by norm_num : (0:ℝ) ≤ 8/9)
    nlinarith only [hmul,he2,hb,sq_nonneg δ]

end P837SparseCone

end PMCombined36

/- Proof module: ConeRoundRecovery. -/
section PMCombined37

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem starter_round_recover (T : Finset (Finset V)) (R : Finset V)
    (ε s δ d n K : ℝ) (hε : 0 < ε) (hn : 0 < n) (hK : 0 < K)
    (hV : (Fintype.card V:ℝ)=n) (hδ : 0 < δ) (hδSmall : δ < 1/9)
    (hδB : δ ≤ 81*K^3/(4*n)) (hs : s=4/9-δ)
    (hd : 0 < d) (hdSmall : d ≤ δ) (hdLower : δ*(R.card:ℝ)/(27*K^2*n) ≤ d)
    (hKcube : 2361960*K^8 < n^3) (hnε : (1/80:ℝ) ≤ n*ε)
    (hK7 : 314928*K^7 ≤ (R.card:ℝ))
    (hK10 : 12754584*K^10/(n*ε) ≤ (R.card:ℝ))
    (hReserve : (R.card:ℝ)*K/n < 1/6)
    (hsOpt : optimum T (fun _=>s)=4/9+ε)
    (hgOpt : optimum T (lineCoeff (Finset.univ \ R) (fun _=>4/9) (s-d))=4/9+ε)
    (hMax : ∀ q : V→ℝ, (∀ i,q i ≤ (4/9:ℝ)) →
      (4/9:ℝ) < optimum T q → (2/3:ℝ)<∑ i,(maximizer T q).2 i ∧
        (∀ i,(maximizer T q).2 i ≤ K/n)) :
    ∃ m : ℕ, 0 < m ∧ ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+ε/2),
      optimum T (lineCoeff R (fun _=>P837Transfer.beta m) u)=4/9+ε := by
  classical
  let C : Finset V := Finset.univ \ R
  let p : ℝ := 4/9+ε
  obtain ⟨m,hm,hRound0,hRound1⟩ := starter_round_coefficient (s-d) δ hδ hδSmall
    (by linarith only [hs,hd]) (by linarith only [hs,hdSmall])
  let t : ℝ := P837Transfer.beta m
  let g : ℝ→ℝ := fun u=>optimum T (lineCoeff C (fun _=>4/9) u)
  let v := g t
  change g (s-d)=p at hgOpt
  change optimum T (fun _=>s)=p at hsOpt
  change 0 ≤ s-d-t at hRound0
  change s-d-t ≤ 36*δ^2 at hRound1
  have ht : t ≤ s-d := by linarith only [hRound0]
  have hC (u : ℝ) (hu : u ≤ 4/9) (i : V) :
      lineCoeff C (fun _=>4/9) u i ≤ (4/9:ℝ) := by
    unfold lineCoeff
    split_ifs <;> linarith
  have hv : v ≤ p := (line_monotone T C (fun _=>4/9) ht).trans (le_of_eq hgOpt)
  let X := maximizer T (lineCoeff C (fun _=>4/9) (s-d))
  have hX := maximizer_feasible T (lineCoeff C (fun _=>4/9) (s-d))
  have hGopt : (4/9:ℝ) < g (s-d) := by rw [hgOpt]; dsimp [p]; linarith only [hε]
  have hCX : ∀ i,X.2 i ≤ K/n :=
    (hMax (lineCoeff C (fun _=>4/9) (s-d)) (hC (s-d) (by linarith only [hs,hδ,hd])) hGopt).2
  have hXsum : ∑ i,X.2 i ≤ 1 := by
    change Feasible X.1 X.2 at hX
    linarith only [hX.1,hX.2.2]
  have hCubX := cube_sum_upper C X.2 hX.2.1 (K/n) (by positivity) hCX hXsum
  have hIns := (line_slope_brackets T C (fun _=>4/9) t (s-d)).2
  change g (s-d)-v ≤ (s-d-t)*(∑ i∈C,(X.2 i)^3) at hIns
  rw [hgOpt] at hIns
  have hLoss : p-v ≤ 36*K^2*δ^2/n^2 := by
    calc
      _ ≤ (s-d-t)*(∑ i∈C,(X.2 i)^3) := hIns
      _ ≤ (s-d-t)*(K/n)^2 := mul_le_mul_of_nonneg_left hCubX hRound0
      _ ≤ (36*δ^2)*(K/n)^2 :=
        mul_le_mul_of_nonneg_right hRound1 (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨hLossB,hLossStrict,hLossE⟩ :=
    P837Starter.starter_rounding_loss hn hK.le hδ.le hδB hKcube hnε
  have hvbase : (4/9:ℝ) < v := by
    have hl := (hLoss.trans hLossB).trans_lt (hLossStrict.trans_le hLossE)
    dsimp [p] at hl
    linarith only [hl,hε]
  let Y := maximizer T (lineCoeff C (fun _=>4/9) t)
  have hY := maximizer_feasible T (lineCoeff C (fun _=>4/9) t)
  have hCY := hMax (lineCoeff C (fun _=>4/9) t) (hC t (by linarith only [ht,hs,hδ,hd])) hvbase
  have hCubY := complement_cubes R Y.2 n K hn hV hY.2.1 hCY.2 hCY.1 hReserve
  have hUniform := le_optimum T (fun _=>s) Y.2 Y.1 hY
  rw [hsOpt] at hUniform
  have hMixed (i : V) : lineCoeff C (fun _=>4/9) t i =
      lineCoeff C (lineCoeff R (fun _=>s) (4/9)) t i := by
    by_cases h : i∈R <;> simp [C,lineCoeff,h]
  have hOne (i : V) : lineCoeff R (fun _=>s) s i=s := by simp [lineCoeff]
  have hTwo (i : V) : lineCoeff C (lineCoeff R (fun _=>s) (4/9)) s i =
      lineCoeff R (fun _=>s) (4/9) i := by
    by_cases h : i∈R <;> simp [C,lineCoeff,h]
  have hdiff1 := objective_line_shift T R (fun _=>s) Y.2 Y.1 s (4/9)
  have hdiff2 := objective_line_shift T C (lineCoeff R (fun _=>s) (4/9)) Y.2 Y.1 s t
  rw [show lineCoeff R (fun _=>s) s=(fun _=>s) from funext hOne,
    show (4/9:ℝ)-s=δ by linarith only [hs]] at hdiff1
  rw [←funext hMixed,funext hTwo] at hdiff2
  change v-objective T (lineCoeff R (fun _=>s) (4/9)) Y.1 Y.2 =
      (t-s)*(∑ i∈C,(Y.2 i)^3) at hdiff2
  have hRetain : (d-8*n^2*(p-v))/(8*δ*n^2) ≤∑ i∈R,(Y.2 i)^3 := by
    have hh := mul_le_mul_of_nonneg_left hCubY.le hd.le
    have hh' := mul_le_mul_of_nonneg_right (show d ≤ s-t by linarith only [ht])
      (Finset.sum_nonneg (s:=C) (fun (i : V) _=>pow_nonneg (hY.2.1 i) 3))
    have hb : d/(8*n^2) ≤ (p-v)+δ*(∑ i∈R,(Y.2 i)^3) := by
      have h1 : d/(8*n^2) ≤ d*(∑ i∈C,(Y.2 i)^3) := by
        simpa only [mul_one_div] using hh
      change d*(∑ i∈C,(Y.2 i)^3) ≤ (s-t)*(∑ i∈C,(Y.2 i)^3) at hh'
      nlinarith only [hdiff1,hdiff2,hUniform,h1,hh']
    apply (div_le_iff₀ (by positivity : 0 < 8*δ*n^2)).2
    have hu := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 8*n^2 by positivity)
    have hvv : (d/(8*n^2))*(8*n^2)=d := by field_simp
    rw [hvv] at hu
    nlinarith only [hu]
  have hCubR := (P837Starter.cubic_lower_budget hn hK hδ hδB hK7 hdLower hLoss).trans hRetain
  have hRecovery := P837Starter.cubic_recovery_budget hn hK hε hK10 (hLoss.trans hLossB)
  let f := fun u : ℝ=>optimum T (lineCoeff R (fun _=>t) u)
  have hf0 : f (4/9)=v := by
    dsimp [f,v,g]
    congr 1
    funext i
    by_cases hi : i∈R <;> simp [C,lineCoeff,hi]
  have hI := (line_slope_brackets T R (fun _=>t) (4/9) (4/9+ε/2)).1
  have hYY : (maximizer T (lineCoeff R (fun _=>t) (4/9))).2=Y.2 := by
    dsimp [Y]
    congr 2
    funext i
    by_cases hi : i∈R <;> simp [C,lineCoeff,hi]
  rw [hYY] at hI
  change (4/9+ε/2-4/9)*(∑ i∈R,(Y.2 i)^3) ≤ f (4/9+ε/2)-f (4/9) at hI
  rw [hf0,show (4/9:ℝ)+ε/2-4/9=ε/2 by ring] at hI
  have hTop : p ≤ f (4/9+ε/2) := by
    have h := (hRecovery.trans (mul_le_mul_of_nonneg_left hCubR (by positivity : 0 ≤ ε/2))).trans hI
    linarith only [h]
  have hc : Continuous f := optimum_line_continuous T R _
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (4/9:ℝ) ≤ 4/9+ε/2 by linarith only [hε])
    hc.continuousOn (show p∈Set.Icc (f (4/9)) (f (4/9+ε/2)) from ⟨hf0.symm ▸ hv,hTop⟩)
  exact ⟨m,hm,u,hu,he⟩

end P837SparseCone

end PMCombined37

/- Proof module: P837SparseStatement. -/
section PMCombined38

namespace P837Contracts

def Sparse : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
    ∃ Q : Finset (Finset V),
      (∀ e ∈ Q, e.card = 3) ∧
      (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
      Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
      (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
        (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
      (∀ S : Finset V, 200 < S.card →
        (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
          (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
        ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)

end P837Contracts
end PMCombined38

/- Proof module: ExactStarter. -/
section PMCombined39

namespace P837Starter

theorem prop47_numeric (ε : ℝ) (hε : 0 < ε) (he : ε ≤ Real.exp (-1000000000)) :
    let n := order ε
    let K := scale n
    let k := reserve K
    100000000 < Real.log (n:ℝ) ∧
    (1/80:ℝ) ≤ (n:ℝ)*ε ∧ (n:ℝ)*ε ≤ 1/40 ∧
    1 ≤ K ∧ 8*(k:ℝ)*K^3 < (n:ℝ) ∧
    (10:ℝ)^10*K^10 ≤ (k:ℝ) ∧
    (729/4:ℝ)*K^3 < (n:ℝ) ∧ 2361960*K^8 < (n:ℝ)^3 ∧
    314928*K^7 ≤ (k:ℝ) ∧ 12754584*K^10/((n:ℝ)*ε) ≤ (k:ℝ) ∧
    (k:ℝ) < (n:ℝ)/(3*K-1) ∧ (k:ℝ)*K/(n:ℝ) < 1/6 ∧
    (1:ℝ)/(20*(n:ℝ)) ≤ 4/(45*(n:ℝ))-16/(9*(n:ℝ)^3) ∧
    ε < 1/(20*(n:ℝ)) := by
  dsimp only
  obtain ⟨hlog,hfloor,hceil⟩ := order_bounds ε hε he
  obtain ⟨hK,hcap,hlo⟩ := reserve_bounds (order ε) hlog.le
  obtain ⟨h729,hCube,h314,h127,hsel,hmass⟩ :=
    reserve_consequences hK hlo hcap hε hfloor
  have hn : 0 < order ε := by
    by_contra! hh
    have h0 : order ε = 0 := Nat.eq_zero_of_le_zero hh
    rw [h0,Nat.cast_zero,Real.log_zero] at hlog
    norm_num at hlog
  have hn10 : (10:ℝ) ≤ (order ε:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast hn : 0 < (order ε:ℝ))
    linarith
  have hgap := uniform_gap hn10 hceil
  exact ⟨hlog,hfloor,hceil,hK,hcap,hlo,h729,hCube,h314,h127,hsel,hmass,hgap.1,hgap.2⟩

end P837Starter

end PMCombined39

/- Proof module: ConeStarterFromSparse. -/
section PMCombined40

namespace P837SparseCone
open Finset P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxRecDepth 2000 in
 
theorem starter_step (sparseLaw : P837Contracts.Sparse) (ε : ℝ) (hε : 0 < ε) (hεMax : ε ≤ Real.exp (-1000000000)) :
    let n := P837Starter.order ε
    ∃ (T : Finset (Finset (Fin n))), (∀ e∈T,e.card=3) ∧
      ∃ (R : Finset (Fin n)) (m : ℕ), (0 < m) ∧
        ∃ u ∈ Set.Icc (4/9:ℝ) (4/9+ε/2),
          optimum T (lineCoeff R (fun _=>P837Transfer.beta m) u)=4/9+ε := by
  classical
  dsimp only
  let n := P837Starter.order ε
  change ∃ (T : Finset (Finset (Fin n))), _
  let K := P837Starter.scale n
  let k := P837Starter.reserve K
  let L := Real.exp 2000 * (Real.log (n:ℝ))^2
  have hV : (Fintype.card (Fin n):ℝ)=n := by simp
  obtain ⟨hLog,hLo,hHi,hK,hRoom,hkBig,hParam,hK3,hK7,hK10,_hSel,hReserve,_hU,_hU'⟩ :=
    P837Starter.prop47_numeric ε hε hεMax
  change 100000000 < Real.log (n:ℝ) at hLog
  change (1:ℝ) ≤ K at hK
  change 8*(k:ℝ)*K^3 < (n:ℝ) at hRoom
  change 314928*K^7 ≤ (k:ℝ) at hK7
  change 12754584*K^10/((n:ℝ)*ε) ≤ (k:ℝ) at hK10
  change (k:ℝ)*K/(n:ℝ) < 1/6 at hReserve
  change (10:ℝ)^10*K^10 ≤ (k:ℝ) at hkBig
  have hLog0 : (0:ℝ) < Real.log (n:ℝ) := by linarith only [hLog]
  have hn : 0 < (n:ℝ) := hLog0.trans_le (Real.log_le_self (by positivity))
  have hn10 : (10:ℝ) ≤ (n:ℝ) := by
    have he := Real.log_le_self hn.le
    linarith only [he,hLog]
  have hL : 0 < L := by dsimp [L]; positivity
  have hK0 : 0 < K := by linarith only [hK]
  have hLK : 400*L=K := by dsimp [L,K,P837Starter.scale]; ring
  have hk0 : 0 < k := by
    have hp : 0 < (10:ℝ)^10*K^10 := by positivity
    exact_mod_cast hp.trans_le hkBig
  obtain ⟨Q,hQ,hCodeg,hCard,hQsmall,hQmid⟩ := sparseLaw (Fin n)
    (by rw [hV]; norm_num; exact hLog.le)
  rw [hV] at hCard hQmid
  have hEdge : (3/10:ℝ)*(n:ℝ)^2-1 ≤ (Q.card:ℝ) := by
    rw [hCard]
    have h := Nat.lt_floor_add_one ((3/10:ℝ)*(n:ℝ)^2)
    linarith only [h]
  have hBnd (T : Finset (Finset (Fin n))) (hSub : T⊆Q) (q : Fin n→ℝ)
      (hq : ∀ i,q i ≤ (4/9:ℝ)) (a : ℝ) (y : Fin n→ℝ) (hy : Feasible a y)
      (he : objective T q a y=optimum T q) (hp : (4/9:ℝ) < optimum T q) :
      (2/3:ℝ)<∑i,y i ∧ ∀ i,y i ≤ K/n := by
    have hT : ∀ e∈T,e.card=3 := fun e h => hQ e (hSub h)
    have hDT (p : VPair (Fin n)) : pairDegree T p ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (hCodeg p.val p.property)
    have hSmall (A : Finset (Fin n)) (h1 : 2 ≤ A.card) (h2 : A.card ≤ 200) :
        (inducedEdges T A).card ≤ A.card-2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (hQsmall A h1 h2)
    have hMid (A : Finset (Fin n)) (h1 : 200 < A.card)
        (h2 : (A.card:ℝ) ≤ (n:ℝ)/(100*L)) :
        ((inducedEdges T A).card:ℝ) ≤ (A.card:ℝ)^2/13 := by
      have hh : (inducedEdges T A).card ≤ (inducedEdges Q A).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hSub)
      exact (show ((inducedEdges T A).card:ℝ) ≤ ((inducedEdges Q A).card:ℝ) by exact_mod_cast hh).trans
        (hQmid A h1 h2)
    have hh := optimizer_bound T hT q hq n L hn hL hDT hMid hSmall a y hy
      (he.symm ▸ hp) (fun a' y' hy'=>he.symm ▸ le_optimum T q y' a' hy')
    rw [hLK] at hh
    exact ⟨hh.1,fun i=>(hh.2 i).le⟩
  have hEmpty : optimum (∅ : Finset (Finset (Fin n))) (fun _=>4/9) ≤ (4/9:ℝ) := by
    let T : Finset (Finset (Fin n)) := ∅
    let z := maximizer T (fun _=>4/9)
    exact small_cap T (by simp [T]) (by simp [T,inducedEdges]) (by simp [T,pairDegree])
      (fun _=>4/9) (fun _=>le_rfl) z.1 z.2 (maximizer_feasible T _)
  obtain ⟨T,hTQ,hP,hPGap⟩ := starter_choose_edges Q hQ n ε K hV hn10 hε hHi hK0.le
    hEdge hEmpty (fun T hT a y hy he hp=>(hBnd T hT _ (fun i=>le_rfl) a y hy he hp).2)
  have hT (e : Finset (Fin n)) (he : e∈T) : e.card=3 := hQ e (hTQ he)
  have hM (q : Fin n→ℝ) (hq : ∀ i,q i ≤ (4/9:ℝ)) (hp : (4/9:ℝ) < optimum T q) :
      (2/3:ℝ)<∑i,(maximizer T q).2 i ∧ ∀i,(maximizer T q).2 i ≤ K/n :=
    hBnd T hTQ q hq (maximizer T q).1 (maximizer T q).2 (maximizer_feasible T q) rfl hp
  obtain ⟨δ,hδ,hδB,hδSmall,hδEq⟩ := tune_uniform_coefficient T ε n K hε hn hK0 hV
    hParam hP hPGap (fun s h0 h1 hp=>(hM (fun _=>s) (fun i=>h1) hp).1)
  let s : ℝ := 4/9-δ
  have hs : s ≤ (4/9:ℝ) := by dsimp [s]; linarith only [hδ]
  have hsp : (4/9:ℝ) < optimum T (fun _=>s) := by
    change optimum T (fun _=>s)=_ at hδEq
    rw [hδEq]
    linarith only [hε]
  let z := maximizer T (fun _=>s)
  obtain ⟨R,hR,hPick⟩ := reserve_exists z.2 (maximizer_feasible T _).2.1 n K hn hV hK k hRoom
    (hM _ (fun _=>hs) hsp).2 (hM _ (fun _=>hs) hsp).1
  have hRn : R.Nonempty := Finset.card_pos.mp (by simpa only [hR] using hk0)
  rw [←hR] at hRoom hReserve hK7 hK10
  obtain ⟨d,hd,_,hdSmall,hgd,hdLower⟩ :=
    tune_split_coefficient T R (4/9+ε) s δ n K (by linarith only [hε]) hδ hδSmall rfl
      hn hK0 hV hRn hReserve hRoom hδEq hPick hM
  obtain ⟨m,hm,u,hu,he⟩ := starter_round_recover T R ε s δ d n K hε hn hK0 hV hδ hδSmall hδB
    rfl hd hdSmall hdLower hK3 hLo hK7 hK10 hReserve hδEq hgd hM
  exact ⟨T,hT,R,m,hm,u,hu,he⟩

end P837SparseCone

end PMCombined40

/- Proof module: SubstitutionOpt3. -/
section PMCombined41
open scoped BigOperators
namespace P837Blowup
variable {V : Type*} [DecidableEq V]

def fiber (S : Finset V) (c : V → ℕ) (i : ℕ) : Finset V :=
  S.filter (fun x => c x = i)

def block (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ) : Finset (Finset V) :=
  ((fiber S c p.1 ×ˢ (fiber S c p.2.1 ×ˢ fiber S c p.2.2))).image
    (fun x => {x.1, x.2.1, x.2.2})

theorem block_card (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ)
    (h₁ : p.1 < p.2.1) (h₂ : p.2.1 < p.2.2) :
    (block S c p).card = (fiber S c p.1).card *
      ((fiber S c p.2.1).card * (fiber S c p.2.2).card) := by
  unfold block
  rw [Finset.card_image_of_injOn]
  · simp
  intro x hx y hy hxy
  rcases x with ⟨x₁,x₂,x₃⟩
  rcases y with ⟨y₁,y₂,y₃⟩
  simp only [Finset.mem_coe, Finset.mem_product, fiber, Finset.mem_filter] at hx hy
  change ({x₁,x₂,x₃} : Finset V) = {y₁,y₂,y₃} at hxy
  have hx₁ : x₁ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  have hx₂ : x₂ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  have hx₃ : x₃ ∈ ({y₁,y₂,y₃} : Finset V) := by rw [← hxy]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂ hx₃
  have elim {a b : V} (h : a = b) : c a = c b := congrArg c h
  have h1 : x₁ = y₁ := by rcases hx₁ with h|h|h <;> first | exact h | have hh := elim h; omega
  have h2 : x₂ = y₂ := by rcases hx₂ with h|h|h <;> first | exact h | have hh := elim h; omega
  have h3 : x₃ = y₃ := by rcases hx₃ with h|h|h <;> first | exact h | have hh := elim h; omega
  simp [h1,h2,h3]

theorem block_image_color (S : Finset V) (c : V → ℕ) (p : ℕ × ℕ × ℕ)
    {e : Finset V} (he : e ∈ block S c p) :
    e.image c = {p.1, p.2.1, p.2.2} := by
  obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
  simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
  simp [hm.1.2,hm.2.1.2,hm.2.2.2]

theorem blowup_card (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (c : V → ℕ) :
    (T.biUnion (block S c)).card =
      ∑ p ∈ T, (fiber S c p.1).card * ((fiber S c p.2.1).card * (fiber S c p.2.2).card) := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun p hp => block_card S c p (hT p hp).1 (hT p hp).2)
  intro p hp q hq hn
  change Disjoint (block S c p) (block S c q)
  rw [Finset.disjoint_left]
  intro e hep heq
  apply hn
  have h := (block_image_color S c p hep).symm.trans (block_image_color S c q heq)
  obtain ⟨hp₁,hp₂⟩ := hT p hp
  obtain ⟨hq₁,hq₂⟩ := hT q hq
  have hmem (t : ℕ) :
      (t = p.1 ∨ t = p.2.1 ∨ t = p.2.2) ↔ (t = q.1 ∨ t = q.2.1 ∨ t = q.2.2) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (show t ∈ ({p.1,p.2.1,p.2.2} : Finset ℕ) ↔ t ∈ ({q.1,q.2.1,q.2.2} : Finset ℕ) by rw [h])
  have h₁ := (hmem p.1).1 (Or.inl rfl)
  have h₂ := (hmem p.2.1).1 (Or.inr (Or.inl rfl))
  have h₃ := (hmem p.2.2).1 (Or.inr (Or.inr rfl))
  have h₄ := (hmem q.1).2 (Or.inl rfl)
  have h₅ := (hmem q.2.2).2 (Or.inr (Or.inr rfl))
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem blowup_induce [Fintype V] (T : Finset (ℕ × ℕ × ℕ)) (S : Finset V) (c : V → ℕ) :
    (T.biUnion (block (Finset.univ : Finset V) c)).filter (fun e => e ⊆ S) =
      T.biUnion (block S c) := by
  classical
  ext e
  simp only [Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p,hp,he⟩,hs⟩
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
    refine ⟨p,hp,Finset.mem_image.mpr ⟨(x,y,z),?_,rfl⟩⟩
    simp only [Finset.mem_product, fiber, Finset.mem_filter,Finset.mem_univ,true_and] at hm
    simp only [Finset.mem_product, fiber, Finset.mem_filter]
    exact ⟨⟨hs (by simp),hm.1⟩,⟨hs (by simp),hm.2.1⟩,⟨hs (by simp),hm.2.2⟩⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
    refine ⟨⟨p,hp,Finset.mem_image.mpr ⟨(x,y,z),?_,rfl⟩⟩,?_⟩
    · simpa [fiber] using And.intro hm.1.2 (And.intro hm.2.1.2 hm.2.2.2)
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      exact hm.1.1
      exact hm.2.1.1
      exact hm.2.2.1

theorem blowup_uniform (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (c : V → ℕ) {e : Finset V} (he : e ∈ T.biUnion (block S c)) :
    e.card = 3 := by
  obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp he
  obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨h₁,h₂⟩ := hT p hp
  simp only [Finset.mem_product, fiber, Finset.mem_filter] at hm
  have hxy : x ≠ y := by intro hh; have := congrArg c hh; omega
  have hxz : x ≠ z := by intro hh; have := congrArg c hh; omega
  have hyz : y ≠ z := by intro hh; have := congrArg c hh; omega
  rw [Finset.card_insert_of_notMem (by simp [hxy,hxz]), Finset.card_insert_of_notMem (by simpa using hyz)]
  simp

end P837Blowup
open Filter
open scoped Topology BigOperators
namespace P837Density

theorem choose_three_mul (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  have h₁ := Nat.choose_succ_right_eq m 1
  have h₂ := Nat.choose_succ_right_eq m 2
  norm_num at h₁ h₂
  calc
    6 * m.choose 3 = (m.choose 3 * 3) * 2 := by ring
    _ = (m.choose 2 * 2) * (m - 2) := by rw [h₂]; ring
    _ = m * (m - 1) * (m - 2) := by rw [h₁]

theorem choose_three_real (m : ℕ) (hm : 3 ≤ m) :
    6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  have h := congrArg (fun x : ℕ => (x : ℝ)) (choose_three_mul m)
  push_cast [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega)] at h
  exact h

noncomputable def correction (m : ℕ) : ℝ :=
  ((1 - (m : ℝ)⁻¹) * (1 - 2 * (m : ℝ)⁻¹))⁻¹

theorem correction_tendsto : Tendsto correction atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul h)
  have hp := h₁.mul h₂
  have hc : Tendsto (fun m : ℕ => (1 - (m : ℝ)⁻¹) * (1 - 2 * (m : ℝ)⁻¹)) atTop (𝓝 1) := by
    convert hp using 1 <;> norm_num
  unfold correction
  simpa only [inv_one] using hc.inv₀ one_ne_zero

theorem density_eq_correction (m e : ℕ) (hm : 3 ≤ m) :
    (e : ℝ) / (m.choose 3 : ℝ) =
      ((6 : ℝ) * e / (m : ℝ)^3) * correction m := by
  have h0 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have he := choose_three_real m hm
  unfold correction
  rw [show (m.choose 3 : ℝ) = ((m : ℝ) * ((m : ℝ)-1) * ((m : ℝ)-2)) / 6 by linarith]
  field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ)-1 ≠ 0 by linarith,
    show (m : ℝ)-2 ≠ 0 by linarith] <;> ring

theorem no_jump_of_density_witness {v : ℕ → ℕ}
    (G : (n : ℕ) → Finset (Finset (Fin (v n)))) {α β c : ℝ}
    (hv : Tendsto v atTop atTop) (hG : ∀ n e, e ∈ G n → e.card = 3)
    (hac : α < c)
    (hglobal : Tendsto (fun n => ((G n).card : ℝ) / ((v n).choose 3 : ℝ)) atTop (𝓝 c))
    (hlocal : ∀ S : (n : ℕ) → Finset (Fin (v n)),
      Tendsto (fun n => (S n).card) atTop atTop →
      ∀ᶠ n in atTop, (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ) ≤ β) :
    ¬ (∀ w : ℕ → ℕ, Tendsto w atTop atTop →
      ∀ H : (n : ℕ) → Finset (Finset (Fin (w n))),
      (∀ n e, e ∈ H n → e.card = 3) →
      α < liminf (fun n => ((H n).card : ℝ) / ((w n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (w n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((H n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  intro h
  obtain ⟨S,hS,hlim⟩ := h v hv G hG (hglobal.liminf_eq.symm ▸ hac)
  apply (not_lt_of_ge ?_) hlim
  exact liminf_le_of_frequently_le (hlocal S hS).frequently
    ⟨0, by
      change ∀ᶠ n in atTop, 0 ≤ (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
        ((S n).card.choose 3 : ℝ)
      exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩

end P837Density
open scoped BigOperators Topology
open Filter
namespace P837Glue
open P837Blowup P837Density

def color {A : ℕ} (a : Fin A → ℕ) (m : ℕ) (x : Fin (A*m)) : ℕ :=
  a (finProdFinEquiv.symm x).1

theorem card_full_fiber {A : ℕ} (a : Fin A → ℕ) (m i : ℕ) :
    (fiber Finset.univ (color a m) i).card = (fiber Finset.univ a i).card * m := by
  classical
  let e : Fin (A*m) ≃ Fin A × Fin m := finProdFinEquiv.symm
  have hmap : (fiber Finset.univ (color a m) i).map e.toEmbedding =
      (fiber Finset.univ a i ×ˢ (Finset.univ : Finset (Fin m))) := by
    ext x
    obtain ⟨u,v⟩ := x
    constructor
    · intro hx
      obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hx
      have hc : color a m z = i := (Finset.mem_filter.mp hz).2
      have hd : (e z).1 = u := congrArg Prod.fst he
      have hf : color a m z = a (e z).1 := rfl
      simp [fiber, ← hd, ← hf, hc]
    · intro hx
      have hc : a u = i := by simpa [fiber] using hx
      refine Finset.mem_map.mpr ⟨e.symm (u,v), ?_,e.apply_symm_apply (u,v)⟩
      have hf : color a m (e.symm (u,v)) = a (e (e.symm (u,v))).1 := rfl
      simp [fiber,hf,hc]
  simpa [Finset.card_product] using congrArg Finset.card hmap

noncomputable def cubic (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)

theorem cubic_uniform_size {V : Type*} [DecidableEq V]
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (S : Finset V) (a : V → ℕ) :
    ((6 : ℝ) * (T.biUnion (block S a)).card / (S.card : ℝ)^3) =
      cubic T (fun i => (fiber S a i).card / (S.card : ℝ)) := by
  unfold cubic
  rw [blowup_card T hT]
  push_cast
  rw [mul_div_assoc,Finset.sum_div]
  apply congrArg ((6 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hz : (S.card : ℝ) = 0
  · simp [hz]
  field_simp [hz]

theorem sum_fiber_eq {V : Type*} [DecidableEq V]
    (R : Finset ℕ) (S : Finset V) (a : V → ℕ) (ha : ∀ x ∈ S, a x ∈ R)
    (hS : 0 < S.card) :
    ∑ i ∈ R, (fiber S a i).card / (S.card : ℝ) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have he := Finset.card_eq_sum_card_fiberwise (f:=a) (s:=S) (t:=R)
    (fun x hx => ha x hx)
  change S.card = ∑ i ∈ R, (fiber S a i).card at he
  rw [← he, div_self]
  exact_mod_cast Nat.ne_of_gt hS
theorem no_jump_of_template {α β lam : ℝ} (hlamβ : lam < β) (hlam : 0 ≤ lam)
    (T : Finset (ℕ × ℕ × ℕ)) (hT : ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2)
    (R : Finset ℕ) (A : ℕ) (hA : 0 < A)
    (a : Fin A → ℕ) (ha : ∀ i, a i ∈ R)
    (hα : α < cubic T (fun i => (fiber Finset.univ a i).card / (A : ℝ)))
    (hb : ∀ w : ℕ → ℝ, (∀ i, 0 ≤ w i) → (∑ i ∈ R, w i) = 1 →
      cubic T w ≤ lam) :
    ¬ (∀ w : ℕ → ℕ, Tendsto w atTop atTop →
      ∀ H : (n : ℕ) → Finset (Finset (Fin (w n))),
      (∀ n e, e ∈ H n → e.card = 3) →
      α < liminf (fun n => ((H n).card : ℝ) / ((w n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (w n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((H n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  classical
  let v : ℕ → ℕ := (A * ·)
  let G (n : ℕ) : Finset (Finset (Fin (v n))) := T.biUnion (block Finset.univ (color a n))
  let M := cubic T (fun i => (fiber Finset.univ a i).card / (A : ℝ))
  have hv : Tendsto v atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by
      change b ≤ A*n
      exact hn.trans (by simpa using Nat.mul_le_mul_right n (show 1 ≤ A by omega))⟩)
  refine no_jump_of_density_witness G hv (fun n e he => blowup_uniform T hT _ _ he) hα ?_ ?_
  · have ht : Tendsto (fun n => M * correction (v n)) atTop (𝓝 (M * 1)) :=
      tendsto_const_nhds.mul (correction_tendsto.comp hv)
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hv.eventually_ge_atTop 3, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    rw [density_eq_correction _ _ hn]
    congr 1
    symm
    change ((6 : ℝ) * (T.biUnion (block Finset.univ (color a n))).card /
      (v n : ℝ)^3) = M
    rw [show (v n : ℝ) = ((Finset.univ : Finset (Fin (v n))).card : ℝ) by simp,
      cubic_uniform_size T hT]
    unfold M
    apply congrArg (cubic T)
    funext i
    rw [card_full_fiber]
    simp only [Finset.card_univ,Fintype.card_fin,v,Nat.cast_mul]
    have hnz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact mul_div_mul_right _ _ hnz
  · intro S hs
    have ht : Tendsto (fun n => lam * correction (S n).card) atTop (𝓝 (lam * 1)) :=
      tendsto_const_nhds.mul (correction_tendsto.comp hs)
    rw [mul_one] at ht
    filter_upwards [ht.eventually_lt_const hlamβ, hs.eventually_ge_atTop 3] with n hn h3
    apply le_of_lt
    refine lt_of_le_of_lt ?_ hn
    rw [density_eq_correction _ _ h3]
    apply mul_le_mul_of_nonneg_right _ _
    · change ((6 : ℝ) * ((T.biUnion (block Finset.univ (color a n))).filter
        (fun e => e ⊆ S n)).card / ((S n).card : ℝ)^3) ≤ lam
      rw [blowup_induce T (S n) (color a n),cubic_uniform_size T hT]
      exact hb _ (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (sum_fiber_eq R (S n) (color a n) (fun x _ => ha _) (by omega))
    · unfold correction
      apply inv_nonneg.mpr
      have hmn : (3 : ℝ) ≤ (S n).card := by exact_mod_cast h3
      have hp : 0 < ((S n).card : ℝ) := by linarith
      rw [← one_div, mul_one_div]
      apply mul_nonneg <;> rw [sub_nonneg] <;> apply (div_le_iff₀ hp).2 <;> linarith

end P837Glue

open Filter
open scoped BigOperators Topology

namespace P837Realize

def cubic (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  6 * ∑ p ∈ T, w p.1 * (w p.2.1 * w p.2.2)

theorem floor_limit (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (⌊(n:ℝ)*w⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 w) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => w - (n:ℝ)⁻¹) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (le_div_iff₀ hn').2
    have he : (w-(n:ℝ)⁻¹)*(n:ℝ) = (n:ℝ)*w-1 := by field_simp [hn'.ne']
    rw [he]
    linarith only [Nat.lt_floor_add_one ((n:ℝ)*w)]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ hn').2
    simpa [mul_comm] using (Nat.floor_le (mul_nonneg hn'.le hw))

theorem realization (R : Finset ℕ) (m : ℕ → ℕ) :
    ∃ a : Fin (∑ i ∈ R,m i) → ℕ,
      (∀ i, a i ∈ R) ∧
      (∀ j ∈ R, (Finset.univ.filter (fun i => a i = j)).card = m j) := by
  classical
  let X := Σ i : ↥R, Fin (m i.1)
  have hc : Fintype.card X = ∑ i ∈ R, m i := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach R m
  let E : Fin (∑ i ∈ R,m i) ≃ X :=
    (Equiv.cast (congrArg Fin hc.symm)).trans (Fintype.equivFin X).symm
  let a := fun i => (E i).1.1
  refine ⟨a, fun i => (E i).1.2, ?_⟩
  intro j hj
  let Y := ↥(Finset.univ.filter (fun i => a i = j))
  let e : Y ≃ Fin (m j) :=
    { toFun := fun i => Fin.cast (congrArg m (Finset.mem_filter.mp i.2).2) (E i.1).2
      invFun := fun b => ⟨E.symm ⟨⟨j,hj⟩,b⟩, by simp [a]⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply E.injective
        rw [Equiv.apply_symm_apply]
        have hmem := (Finset.mem_filter.mp i.2).2
        have he : (⟨j,hj⟩ : ↥R) = (E i.1).1 := Subtype.ext hmem.symm
        apply Sigma.ext he
        apply (Fin.heq_ext_iff (congrArg (fun r : ↥R => m r.1) he)).2
        rfl
      right_inv := by
        intro b
        apply Fin.ext
        change (E (E.symm ⟨⟨j,hj⟩,b⟩)).2.val = b.val
        rw [Equiv.apply_symm_apply] }
  have h := Fintype.card_congr e
  change Fintype.card ↥(Finset.univ.filter (fun i => a i = j)) = Fintype.card (Fin (m j)) at h
  rw [Fintype.card_coe, Fintype.card_fin] at h
  exact h

theorem exists_empirical (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℝ) (α : ℝ)
    (hw : ∀ i ∈ R, 0 ≤ w i) (hs : ∑ i ∈ R, w i = 1)
    (hT : ∀ p ∈ T, p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R)
    (hα : α < cubic T w) :
    ∃ (A : ℕ) (_ : 0 < A) (a : Fin A → ℕ),
      (∀ i, a i ∈ R) ∧
      α < cubic T (fun i => ((Finset.univ.filter (fun j => a j = i)).card:ℝ)/(A:ℝ)) := by
  classical
  let m : ℕ → ℕ → ℕ := fun n i => ⌊(n:ℝ)*w i⌋₊
  let q : ℕ → ℕ → ℝ := fun n i => (m n i:ℝ)/(n:ℝ)
  let u : ℕ → ℝ := fun n => ∑ i ∈ R, q n i
  let v : ℕ → ℕ → ℝ := fun n i => q n i / u n
  have hq (i : ℕ) (hi : i ∈ R) : Tendsto (fun n => q n i) atTop (𝓝 (w i)) :=
    floor_limit _ (hw i hi)
  have hu : Tendsto u atTop (𝓝 1) := by
    rw [← hs]
    exact tendsto_finsetSum R hq
  have hv (i : ℕ) (hi : i ∈ R) : Tendsto (fun n => v n i) atTop (𝓝 (w i)) := by
    have h := (hq i hi).div hu one_ne_zero
    rw [div_one] at h
    convert h using 1
  have hc : Tendsto (fun n => cubic T (v n)) atTop (𝓝 (cubic T w)) := by
    unfold cubic
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hT p hp
    exact (hv p.1 h₁).mul ((hv p.2.1 h₂).mul (hv p.2.2 h₃))
  have hchoose : ∀ᶠ n in atTop, 0 < u n ∧ α < cubic T (v n) :=
    (hu.eventually_const_lt zero_lt_one).and (hc.eventually_const_lt hα)
  obtain ⟨n,hn,hnα⟩ := hchoose.exists
  let A := ∑ i ∈ R,m n i
  have huA : u n = (A:ℝ)/(n:ℝ) := by simp [u,q,A, Finset.sum_div]
  have hA : 0 < A := by
    by_contra! hz
    have he : A=0 := Nat.eq_zero_of_le_zero hz
    simp [huA,he] at hn
  obtain ⟨a,ha,hf⟩ := realization R (m n)
  refine ⟨A,hA,a,ha,?_⟩
  have hvf (i : ℕ) (hi : i ∈ R) :
      ((Finset.univ.filter (fun j => a j = i)).card:ℝ)/(A:ℝ) = v n i := by
    rw [hf i hi]
    have hne : (n:ℝ) ≠ 0 := by intro hh; simp [huA,hh] at hn
    simp [v,q,huA,div_div_div_cancel_right₀,hne]
  convert hnα using 1
  unfold cubic
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hT p hp
  dsimp only
  rw [hvf p.1 h₁,hvf p.2.1 h₂,hvf p.2.2 h₃]

end P837Realize

namespace P837Glue
theorem exists_empirical_of_real_weights (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (w : ℕ → ℝ) (α : ℝ)
    (hw : ∀ i ∈ R, 0 ≤ w i) (hs : ∑ i ∈ R, w i = 1)
    (hT : ∀ p ∈ T, p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R)
    (hα : α < cubic T w) :
    ∃ (A : ℕ) (_ : 0 < A) (a : Fin A → ℕ),
      (∀ i, a i ∈ R) ∧
      α < cubic T (fun i => ((P837Blowup.fiber Finset.univ a i).card:ℝ)/(A:ℝ)) := by
  exact P837Realize.exists_empirical R T w α hw hs hT hα
end P837Glue

open scoped BigOperators
open Filter
namespace P837Range
open P837Glue

def Valid (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ p ∈ T, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    p.1 ∈ R ∧ p.2.1 ∈ R ∧ p.2.2 ∈ R

def Weights (R : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ R, 0 ≤ w i) ∧ ∑ i ∈ R, w i = 1

def Spectrum : Set ℝ := { x | 0 ≤ x ∧ ∀ ε > (0 : ℝ),
    ∃ (R : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (w : ℕ → ℝ),
      Valid R T ∧ Weights R w ∧ x - ε < cubic T w ∧
      ∀ u, Weights R u → cubic T u ≤ x }

theorem spectrum_closed_from_below (x : ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ y ∈ Spectrum, x - ε < y ∧ y ≤ x) :
    x ∈ Spectrum := by
  obtain ⟨z,hz,_,hzx⟩ := h 1 zero_lt_one
  refine ⟨hz.1.trans hzx,?_⟩
  intro ε hε
  obtain ⟨y,hy,hxy,hyx⟩ := h (ε/2) (by positivity)
  obtain ⟨R,T,w,hv,hw,hval,hupper⟩ := hy.2 (ε/2) (by positivity)
  exact ⟨R,T,w,hv,hw,by linarith,fun u hu => (hupper u hu).trans hyx⟩

theorem no_jump_of_spectrum {α β x : ℝ}
    (hα : α < x) (hx : x ∈ Spectrum) (hβ : x < β) :
    ¬ (∀ v : ℕ → ℕ, Tendsto v atTop atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
      (∀ n e, e ∈ G n → e.card = 3) →
      α < liminf (fun n => ((G n).card : ℝ) / ((v n).choose 3 : ℝ)) atTop →
      ∃ S : (n : ℕ) → Finset (Fin (v n)),
        Tendsto (fun n => (S n).card) atTop atTop ∧
        β < liminf (fun n => (((G n).filter (fun e => e ⊆ S n)).card : ℝ) /
          ((S n).card.choose 3 : ℝ)) atTop) := by
  obtain ⟨R,T,w,hT,hw,hval,hupper⟩ := hx.2 (x-α) (sub_pos.mpr hα)
  have hαw : α < cubic T w := by linarith
  obtain ⟨A,hA,a,ha,haval⟩ := exists_empirical_of_real_weights R T w α hw.1 hw.2
    (fun p hp => (hT p hp).2.2) hαw
  exact no_jump_of_template hβ hx.1 T (fun p hp => ⟨(hT p hp).1,(hT p hp).2.1⟩)
    R A hA a ha haval (fun u hu hs => hupper u ⟨fun i _ => hu i,hs⟩)

end P837Range
end PMCombined41
end ProofMeshHelpers
end ProofMesh.Node_p837_seed_interval_from_sparse_v1
