import Conjectures.Erdos.P100.Part020

namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_plane_count {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (S : Finset (Fin 3 → ℝ)) (j N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hplane : ∀ q ∈ W.components, q.totalDegree = 1 → (wallLines F a b q).card ≤ N)
    (hst : ∀ G ⊆ F, ∀ T : Finset (Fin 3 → ℝ),
      (∀ x ∈ T, j ≤ graphDegree G k a b x) →
      (T.card : ℝ) ≤ A*(G.card : ℝ)^2+B*G.card) :
    ((S.filter fun x => ∃ q ∈ W.components, q.totalDegree = 1 ∧
      j ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x).card : ℝ) ≤
      A*N*F.card+B*F.card := by
  classical
  let H := sharedWallLines F a b W
  let Q := W.components.filter fun q => q.totalDegree = 1
  let G := fun q => wallLines F a b q \ H
  let T := fun q => S.filter fun x => j ≤ graphDegree (G q) k a b x
  have hG (q : MvPolynomial (Fin 3) ℝ) : G q ⊆ F := Finset.sdiff_subset.trans (Finset.filter_subset ..)
  have hdis : (↑Q : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint G := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := Finset.mem_sdiff.mp hi
    have hj' := Finset.mem_sdiff.mp hj
    exact hi'.2 (mem_sharedWallLines_iff.mpr
      ⟨q,(Finset.mem_filter.mp hq).1,r,(Finset.mem_filter.mp hr).1,hne.symm,hi'.1,hj'.1⟩)
  have hsum : ∑ q ∈ Q, (G q).card ≤ F.card := by
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun q _ => hG q)
  have hU :
      S.filter (fun x => ∃ q ∈ W.components, q.totalDegree = 1 ∧ j ≤ graphDegree (G q) k a b x) =
        Q.biUnion T := by
    ext x
    simp only [Q,T,Finset.mem_filter,Finset.mem_biUnion]
    exact ⟨fun ⟨hx,q,hq,hd,h⟩ => ⟨q,⟨hq,hd⟩,hx,h⟩,
      fun ⟨q,⟨hq,hd⟩,hx,h⟩ => ⟨hx,q,hq,hd,h⟩⟩
  change ((S.filter fun x => ∃ q ∈ W.components, q.totalDegree = 1 ∧
    j ≤ graphDegree (G q) k a b x).card : ℝ) ≤ _
  rw [hU]
  calc
    _ ≤ ∑ q ∈ Q, ((T q).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := Q) (t := T))
    _ ≤ ∑ q ∈ Q, ((A*N+B)*((G q).card : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqm, hqd⟩ := Finset.mem_filter.mp hq
      have hgN : (G q).card ≤ N :=
        (Finset.card_le_card (Finset.sdiff_subset ..)).trans (hplane q hqm hqd)
      have ht := hst (G q) (hG q) (T q) fun x hx => (Finset.mem_filter.mp hx).2
      have hN : ((G q).card : ℝ) ≤ N := Nat.cast_le.mpr hgN
      have hh : ((G q).card : ℝ)^2 ≤ N*((G q).card : ℝ) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)
      refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_left hh hA) le_rfl).trans_eq ?_)
      ring
    _ = (A*N+B)*(∑ q ∈ Q, ((G q).card : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ (A*N+B)*(F.card : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_wall_count {ι : Type*} (F : Finset ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {P : MvPolynomial (Fin 3) ℝ} (W : WallFactors P)
    (S : Finset (Fin 3 → ℝ)) (hz : ∀ x ∈ S, eval x P = 0)
    (j N : ℕ) (hj : 3 ≤ j) (hrich : ∀ x ∈ S, j ≤ graphDegree F k a b x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hplane : ∀ q ∈ W.components, q.totalDegree = 1 → (wallLines F a b q).card ≤ N)
    (hst : ∀ G ⊆ F, ∀ T : Finset (Fin 3 → ℝ),
      (∀ x ∈ T, j-j/4 ≤ graphDegree G k a b x) →
      (T.card : ℝ) ≤ A*(G.card : ℝ)^2+B*G.card) :
    ∃ E ⊆ F, E.card ≤ 4*P.totalDegree^2 ∧
      (S.card : ℝ) ≤
        ((S.filter fun x => j-j/4 ≤ graphDegree E k a b x).card : ℝ) +
        20*(P.totalDegree : ℝ)*F.card/j + (A*N*F.card+B*F.card) := by
  classical
  obtain ⟨E,hE,hEs,Bad,_hBad,hsize,hcover⟩ :=
    graph_wall_rich_reduction F k a b ha hb hinj W S hz j hj hrich
  let S₁ := S.filter fun x => j-j/4 ≤ graphDegree E k a b x
  let S₂ := S.filter fun x => ∃ q ∈ W.components, q.totalDegree = 1 ∧
    j-j/4 ≤ graphDegree (wallLines F a b q \ sharedWallLines F a b W) k a b x
  have hc : S ⊆ (S₁ ∪ Bad) ∪ S₂ := by
    intro x hx
    by_cases hh : x ∈ Bad
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
    · rcases hcover x (Finset.mem_sdiff.mpr ⟨hx,hh⟩) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have hcard : S.card ≤ S₁.card+Bad.card+S₂.card := (Finset.card_le_card hc).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hcast : (Bad.card : ℝ)*j ≤ 20*(P.totalDegree : ℝ)*F.card := by exact_mod_cast hsize
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpc := graph_wall_plane_count F k a b W S (j-j/4) N A B hA hB hplane hst
  exact ⟨E,hE,hEs,(by exact_mod_cast hcard : (S.card : ℝ) ≤ _).trans
    (add_le_add (add_le_add le_rfl ((le_div_iff₀ hj').mpr hcast)) hpc)⟩
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphIncident_iff_exists {ι : Type*} (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    {i : ι} (ha : a i k = 0) (hb : b i k = 1) (x : Fin 3 → ℝ) :
    graphIncident k a b x i ↔ ∃ t : ℝ, x = fun r => a i r+t*b i r := by
  refine ⟨fun h => ⟨x k,h.symm⟩, ?_⟩
  rintro ⟨t,ht⟩
  have h := congrArg (fun y : Fin 3 → ℝ => y k) ht
  change x k = a i k+t*b i k at h
  rw [ha,hb,mul_one,zero_add] at h
  unfold graphIncident
  rw [h]
  exact ht.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_rich_polynomial_partition {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i k = 0) (hb : ∀ i ∈ F, b i k = 1)
    (S : Finset (Fin 3 → ℝ)) (j d : ℕ) (hd : 0 < d) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrich : ∀ x ∈ S, j ≤ graphDegree F k a b x)
    (hst : ∀ G ⊆ F, ∀ T : Finset (Fin 3 → ℝ),
      (∀ x ∈ T, j ≤ graphDegree G k a b x) →
      (T.card : ℝ) ≤ A*(G.card : ℝ)^2+B*G.card) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ((S.filter fun x => eval x P ≠ 0).card : ℝ) ≤
      (Real.sqrt (2*A*((S.card : ℝ)*60^3/(d : ℝ)^3))+2*B)*((F.card : ℝ)*(d+1)) := by
  classical
  obtain ⟨m,P,hP,hdeg,_,hD,U,hopen,hdisj,hwall,hK⟩ :=
    OMA.partition_of_degree_budget OMA.odd_zero S d hd
  let M := (S.card : ℝ)*60^3/(d : ℝ)^3
  have hcap (i : Fin (2^m)) : ((S.filter fun x => x ∈ U i).card : ℝ) ≤ M := by
    have h₁ : (2 : ℝ)^m*((S.filter fun x => x ∈ U i).card : ℝ) ≤ S.card := by exact_mod_cast hK i
    have h₂ : (d : ℝ)^3 ≤ 60^3*(2 : ℝ)^m := by exact_mod_cast hD
    apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) 3)).mpr
    calc
      _ ≤ ((S.filter fun x => x ∈ U i).card : ℝ)*(60^3*(2 : ℝ)^m) :=
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ = 60^3*((2 : ℝ)^m*((S.filter fun x => x ∈ U i).card : ℝ)) := by ring
      _ ≤ 60^3*(S.card : ℝ) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := mul_comm ..
  have heq (G : Finset ι) (hG : G ⊆ F) (x : Fin 3 → ℝ) :
      (G.filter fun i => ∃ t : ℝ, x = fun r => a i r+t*b i r).card = graphDegree G k a b x := by
    unfold graphDegree
    congr 1
    ext i
    simp only [Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    exact (graphIncident_iff_exists k a b (ha i (hG hi)) (hb i (hG hi)) x).symm
  have hcell := OMA.cellular_incidence_bound S F a b j A B M hA hB
    (fun x hx => by rw [heq F (Finset.Subset.refl _)]; exact hrich x hx)
    (fun T _ G hG h => hst G hG T fun x hx => (heq G hG x) ▸ h x hx)
    U hopen hdisj P hwall hcap
  refine ⟨P,hP,hdeg,hcell.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
open scoped Classical
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def threeRichExpression (b k N : ℝ) : ℝ :=
  (Real.sqrt b)^3/k^2+b*N/k^3+b/k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_three_rich_estimate {ι : Type*} (F : Finset ι) (c : Fin 3)
    (a b : ι → Fin 3 → ℝ) (ha : ∀ i ∈ F, a i c = 0) (hb : ∀ i ∈ F, b i c = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    (N : ℕ) (C : ℝ) (hC : 1 ≤ C)
    (hplane : ∀ G ⊆ F, ∀ P : MvPolynomial (Fin 3) ℝ,
      P.totalDegree = 1 → (wallLines G a b P).card ≤ N)
    (hst : ∀ G ⊆ F, ∀ j : ℕ, 2 ≤ j →
      ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, j ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ C/(j : ℝ)^3*(G.card : ℝ)^2+C/j*G.card) :
    ∀ G ⊆ F, ∀ j : ℕ, 3 ≤ j →
      ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, j ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ (256*(2^30*C))*threeRichExpression G.card j N := by
  classical
  let K : ℝ := 256*(2^30*C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKC : 64*C ≤ K := by dsimp only [K]; nlinarith only [hC]
  have ihMain : ∀ n : ℕ, ∀ G ⊆ F, G.card = n → ∀ j : ℕ, 3 ≤ j →
      ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, j ≤ graphDegree G c a b x) →
      (S.card : ℝ) ≤ K*threeRichExpression G.card j N := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G hGF hGn j hj S hrich
      by_contra! hlarge
      let L : ℝ := G.card
      let p : ℝ := S.card
      let k : ℝ := j
      have hk : 0 < k := Nat.cast_pos.mpr (by omega)
      have hk1 : 1 ≤ k := by
        change (1 : ℝ) ≤ (j : ℝ)
        exact_mod_cast (by omega : 1 ≤ j)
      have hL : 0 < L := by
        by_contra! hn
        have hzero : L = 0 := le_antisymm hn (Nat.cast_nonneg _)
        change K*threeRichExpression L k N < p at hlarge
        rw [hzero] at hlarge
        simp [threeRichExpression] at hlarge
        obtain ⟨x,hx⟩ : S.Nonempty :=
          Finset.card_pos.mp (Nat.cast_pos.mp hlarge)
        have hbound := (hrich x hx).trans (Finset.card_filter_le (s := G) _)
        have hg0 : G.card = 0 := Nat.cast_eq_zero.mp hzero
        omega
      have hp : 0 < p := (by
        unfold threeRichExpression
        positivity : 0 ≤ K*threeRichExpression L k N).trans_lt hlarge
      let T := threeRichExpression L k N
      change K*T < p at hlarge
      have hparam : K*(Real.sqrt L)^3 ≤ p*k^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hk)).mp
        have ht : (Real.sqrt L)^3/k^2 ≤ T := by
          dsimp only [T,threeRichExpression]
          exact (le_add_of_nonneg_right (by positivity : 0 ≤ L*N/k^3)).trans
            (le_add_of_nonneg_right (by positivity : 0 ≤ L/k))
        calc
          _ = K*((Real.sqrt L)^3/k^2) := by ring
          _ ≤ K*T := mul_le_mul_of_nonneg_left ht hK
          _ ≤ _ := hlarge.le
      have hlinear : 2*C*L ≤ p*k := by
        apply (div_le_iff₀ hk).mp
        have ht : L/k ≤ T := by
          dsimp only [T,threeRichExpression]
          exact le_add_of_nonneg_left (by positivity)
        calc
          _ = (2*C)*(L/k) := by ring
          _ ≤ K*(L/k) := mul_le_mul_of_nonneg_right (by linarith only [hC,hKC]) (by positivity)
          _ ≤ K*T := mul_le_mul_of_nonneg_left ht hK
          _ ≤ _ := hlarge.le
      obtain ⟨d,hd,hdlo,hdhi⟩ := choose_three_rich_partition_degree hC hL hp hk
        (hst G hGF j (by omega) S hrich) hlinear
      obtain ⟨hcellerr,hwallerr,hsize⟩ := three_rich_partition_budget hC hL hp hk1
        (by exact_mod_cast hd) hparam hdlo hdhi
      obtain ⟨P,hP,hdeg,hcell⟩ := graph_rich_polynomial_partition G c a b
        (fun i hi => ha i (hGF hi)) (fun i hi => hb i (hGF hi))
        S j d (by omega) (C/k^3) (C/k) (by positivity) (by positivity) hrich
        (fun D hDG U h => hst D (hDG.trans hGF) j (by omega) U h)
      let W := wallFactors P hP
      let S₀ := S.filter fun x => eval x P = 0
      let j' := j-j/4
      let k' : ℝ := j'
      have hj' : 3 ≤ j' := by dsimp only [j']; omega
      have hk' : k/2 ≤ k' := by
        apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
        change (j : ℝ) ≤ ((j' : ℝ)*2)
        exact_mod_cast (show j ≤ j'*2 by dsimp only [j']; omega)
      have hk'0 : 0 < k' := lt_of_lt_of_le (by positivity) hk'
      have hsplit : p = ((S.filter fun x => eval x P ≠ 0).card : ℝ)+(S₀.card : ℝ) := by
        have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => eval x P = 0)
        change (S.card : ℝ) = _ + _
        have h' : S.card = (S.filter fun x => eval x P ≠ 0).card+S₀.card :=
          h.symm.trans (Nat.add_comm ..)
        exact_mod_cast h'
      obtain ⟨E,hEG,hEsize,hwall⟩ := graph_wall_count G c a b
        (fun i hi => ha i (hGF hi)) (fun i hi => hb i (hGF hi))
        (fun i hi l hl h => hinj (hGF hi) (hGF hl) h)
        W S₀ (fun x hx => (Finset.mem_filter.mp hx).2) j N hj
        (fun x hx => hrich x (Finset.mem_filter.mp hx).1)
        (C/k'^3) (C/k') (by positivity) (by positivity)
        (fun P _ h => hplane G hGF P h)
        (fun D hDG U h => hst D (hDG.trans hGF) j' (by omega) U h)
      let e : ℝ := E.card
      have hdeg' : (P.totalDegree : ℝ) ≤ d := Nat.cast_le.mpr hdeg
      have hEsmall : e ≤ L/64 := by
        have hh : e ≤ 4*(P.totalDegree : ℝ)^2 := by
          change (E.card : ℝ) ≤ 4*(P.totalDegree : ℝ)^2
          exact_mod_cast hEsize
        exact hh.trans ( (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdeg' 2)
          (by norm_num)).trans hsize)
      have hEn : E.card < n := by
        rw [← hGn]
        have h : (E.card : ℝ) < (G.card : ℝ) := hEsmall.trans_lt (by linarith only [hL])
        exact_mod_cast h
      let S₁ := S₀.filter fun x => j' ≤ graphDegree E c a b x
      have h₁ : (S₁.card : ℝ) ≤ K*threeRichExpression e k' N :=
        ih E.card hEn E (hEG.trans hGF) rfl j' hj' S₁ (fun x hx => (Finset.mem_filter.mp hx).2)
      have hEterm : threeRichExpression e k' N ≤ T/8 :=
        three_rich_sparse_terms hL.le (Nat.cast_nonneg _) hk hk' (Nat.cast_nonneg _) hEsmall
      have hplanar : C/k'^3*N*L+C/k'*L ≤ 8*C*T :=
        three_rich_plane_terms (by linarith only [hC]) hL.le hk hk' (Nat.cast_nonneg _)
      have hcharge : 20*(P.totalDegree : ℝ)*L/k ≤ p/8 := calc
        _ ≤ 20*(d : ℝ)*L/k := by gcongr
        _ ≤ _ := hwallerr
      have hpTop : p ≤ p/8+(S₀.card : ℝ) := calc
        p = ((S.filter fun x => eval x P ≠ 0).card : ℝ)+(S₀.card : ℝ) := hsplit
        _ ≤ _ := add_le_add (hcell.trans hcellerr) le_rfl
      have hS₀ : (S₀.card : ℝ) ≤ K*(T/8)+p/8+8*C*T := by
        exact hwall.trans (add_le_add (add_le_add
          (h₁.trans (mul_le_mul_of_nonneg_left hEterm hK)) hcharge) hplanar)
      have hT : 0 ≤ T := by unfold T threeRichExpression; positivity
      have h8 : 8*C*T ≤ (K*T)/8 := by
        have hh := mul_le_mul_of_nonneg_right hKC hT
        nlinarith only [hh]
      nlinarith only [hpTop,hS₀,h8,hlarge,hp]
  intro G hGF j hj S hrich
  exact ihMain G.card G hGF rfl j hj S hrich
end Diameter100.AlgebraicGeometry
namespace Diameter100.Klein
open scoped Classical
open Diameter100.AlgebraicGeometry
open MvPolynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esGraphBase (i : Label) : Fin 3 → ℝ :=
  ![0, (OMA.esLine i.1 i.2).x, (OMA.esLine i.1 i.2).y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esGraphDirection (i : Label) : Fin 3 → ℝ :=
  ![1, (OMA.esLine i.1 i.2).u, (OMA.esLine i.1 i.2).v]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esGraph_eq_lineCoords (i : Label) (t : ℝ) :
    (fun k => esGraphBase i k+t*esGraphDirection i k) = (OMA.esLine i.1 i.2).coords t := by
  funext k
  fin_cases k <;> simp [esGraphBase,esGraphDirection,OMA.ESLine.coords]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esGraph_injective :
    Function.Injective (fun i => (esGraphBase i, esGraphDirection i)) := by
  intro i j h
  apply OMA.esLine_injective
  have h₁ := congrArg (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 1) h
  have h₂ := congrArg (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 2) h
  have h₃ := congrArg (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.2 1) h
  have h₄ := congrArg (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.2 2) h
  change (OMA.esLine i.1 i.2).x = (OMA.esLine j.1 j.2).x at h₁
  change (OMA.esLine i.1 i.2).y = (OMA.esLine j.1 j.2).y at h₂
  change (OMA.esLine i.1 i.2).u = (OMA.esLine j.1 j.2).u at h₃
  change (OMA.esLine i.1 i.2).v = (OMA.esLine j.1 j.2).v at h₄
  cases h₅ : OMA.esLine i.1 i.2
  cases h₆ : OMA.esLine j.1 j.2
  simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esCoordinates : OMA.Space ≃ (Fin 3 → ℝ) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv p := by rcases p with ⟨_,_,_⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esGraphDegree_eq (F : Finset Label) (p : OMA.Space) :
    graphDegree F 0 esGraphBase esGraphDirection (esCoordinates p) = esPointDegree F p := by
  unfold graphDegree esPointDegree
  congr 1
  ext i
  simp only [Finset.mem_filter,graphIncident]
  refine and_congr_right fun _ => ?_
  change ((fun k => esGraphBase i k + p.1*esGraphDirection i k) = esCoordinates p) ↔
    (OMA.esLine i.1 i.2).atHeight p.1 = p
  rw [esGraph_eq_lineCoords]
  change (esCoordinates ((OMA.esLine i.1 i.2).atHeight p.1) = esCoordinates p) ↔ _
  exact esCoordinates.injective.eq_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esGraph_planar :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ F : Finset Label, ∀ j : ℕ, 2 ≤ j →
      ∀ S : Finset (Fin 3 → ℝ), (∀ x ∈ S, j ≤ graphDegree F 0 esGraphBase esGraphDirection x) →
      (S.card : ℝ) ≤ C/(j : ℝ)^3*(F.card : ℝ)^2+C/j*F.card := by
  obtain ⟨C,hC,hst⟩ := OMA.planar_incidence_of_szemeredi_trotter
    (OMA.szemeredi_trotter_of_borsuk_ulam OMA.odd_zero)
  refine ⟨C,hC,?_⟩
  intro F j hj S hrich
  let X := F.image Prod.fst ∪ F.image Prod.snd
  have hFX : F ⊆ X ×ˢ X := by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  apply hst X F hFX j hj S
  intro x hx
  refine (hrich x hx).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi', hx'⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi', x 0, hx'.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem esGraph_plane_cap {F : Finset Label} {N : ℕ} (hplane : ESAffinePlaneBound F N)
    (G : Finset Label) (hG : G ⊆ F) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree = 1) :
    (wallLines G esGraphBase esGraphDirection P).card ≤ N := by
  obtain ⟨a,b,c,d,hn,hcoeff⟩ := degree_one_affine_equation hP
  apply hplane _ ((Finset.filter_subset ..).trans hG) a b c d hn
  intro i hi t
  have hz := (mem_wallLines_iff.mp hi).2 t
  rw [esGraph_eq_lineCoords, hcoeff] at hz
  exact hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_affine_three_rich_checked : ESAffineThreeRich := by
  classical
  obtain ⟨C,hC,hst⟩ := esGraph_planar
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  refine ⟨256*(2^30*C),by positivity,?_⟩
  intro X F N j hplane hj
  let Y := X.filter fun p => j ≤ esPointDegree F p
  let S := Y.map esCoordinates.toEmbedding
  have hR (x : Fin 3 → ℝ) (hx : x ∈ S) : j ≤ graphDegree F 0 esGraphBase esGraphDirection x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
    rw [show esCoordinates.toEmbedding p = esCoordinates p from rfl,esGraphDegree_eq]
    exact (Finset.mem_filter.mp hp).2
  have hh := graph_three_rich_estimate F 0 esGraphBase esGraphDirection
    (fun _ _ => rfl) (fun _ _ => rfl) esGraph_injective.injOn N C hC
    (esGraph_plane_cap hplane) (fun D _ => hst D) F (Finset.Subset.refl _) j hj S hR
  have hroot : (Real.sqrt (F.card : ℝ))^3 = (F.card : ℝ)^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  change ((Y.map esCoordinates.toEmbedding).card : ℝ) ≤
    (256*(2^30*C))*threeRichExpression F.card j N at hh
  rw [Finset.card_map,threeRichExpression,hroot] at hh
  exact hh
end Diameter100.Klein
namespace Diameter100.Iteration
open Filter
open scoped Topology
end Diameter100.Iteration
namespace Diameter100.Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_two_rich_and_conic
    (htwo : ∃ C, Klein.ESIntersectionBound C) (hconic : SublinearConicCap) :
    Erdos100PublicTarget :=
  target_of_affine_incidence_and_conic htwo Klein.es_affine_three_rich_checked hconic
end Diameter100.Iteration
open Filter Set
open scoped Topology
namespace Diameter100.AlgebraicGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_straight_segment_of_tangent_field
    (F : E → ℝ) (V : E → E) {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hV : ∀ y ∈ U, ContDiffAt ℝ 1 V y)
    (ht : ∀ y ∈ U, fderiv ℝ F y (V y) = 0)
    (ha : ∀ y ∈ U, F y = F x → fderiv ℝ V y (V y) = 0) :
    ∃ r > (0 : ℝ), ∀ t ∈ Metric.ball (0 : ℝ) r, F (x + t • V x) = F x := by
  obtain ⟨γ, hγ₀, ε, hε, hγ⟩ :=
    (hV x hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have ht₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by
    constructor <;> linarith
  have hcont : ContinuousAt γ 0 := (hγ 0 ht₀).continuousAt
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hcont.eventually (hU.mem_nhds (hγ₀.symm ▸ hx))
  have htnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (0 - ε) (0 + ε) :=
    Ioo_mem_nhds ht₀.1 ht₀.2
  have hder : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (V (γ t)) t :=
    htnear.mono (fun t ht => hγ t ht)
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp (hstay.and hder)
  let S := Metric.ball (0 : ℝ) r
  have hS : IsOpen S := Metric.isOpen_ball
  have hconn : IsPreconnected S := by
    dsimp only [S]
    rw [Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  have hmem : (0 : ℝ) ∈ S := Metric.mem_ball_self hr
  have hcurv : ∀ t ∈ S, HasDerivAt γ (V (γ t)) t := fun t ht => (hlocal t ht).2
  have hlevelDeriv : ∀ t ∈ S, HasDerivAt (F ∘ γ) 0 t := by
    intro t hy
    have h₁ := (hF _ (hlocal t hy).1).hasFDerivAt.comp_hasDerivAt t (hcurv t hy)
    rwa [ht _ (hlocal t hy).1] at h₁
  have hlevel : ∀ t ∈ S, F (γ t) = F x := by
    intro t hy
    have h₁ := hS.is_const_of_deriv_eq_zero hconn
      (fun y hy => (hlevelDeriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hlevelDeriv y hy).deriv) hy hmem
    simpa only [Function.comp_apply, hγ₀] using h₁
  have hvelDeriv : ∀ t ∈ S, HasDerivAt (V ∘ γ) 0 t := by
    intro t hy
    have h₁ := ((hV _ (hlocal t hy).1).differentiableAt (by decide)).hasFDerivAt
      |>.comp_hasDerivAt t (hcurv t hy)
    rwa [ha _ (hlocal t hy).1 (hlevel t hy)] at h₁
  have hvel : ∀ t ∈ S, V (γ t) = V x := by
    intro t hy
    have h₁ := hS.is_const_of_deriv_eq_zero hconn
      (fun y hy => (hvelDeriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hvelDeriv y hy).deriv) hy hmem
    simpa only [Function.comp_apply, hγ₀] using h₁
  let line := fun t : ℝ => x + t • V x
  have hlineDeriv (t : ℝ) : HasDerivAt line (V x) t := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (V x)).const_add x
  have hline : S.EqOn γ line :=
    hS.eqOn_of_deriv_eq hconn
      (fun t ht => (hcurv t ht).differentiableAt.differentiableWithinAt)
      (fun t _ => (hlineDeriv t).differentiableAt.differentiableWithinAt)
      (fun t hy => (hcurv t hy).deriv.trans <| (hvel t hy).trans (hlineDeriv t).deriv.symm)
      hmem (by simp [line, hγ₀])
  refine ⟨r, hr, fun t ht => ?_⟩
  change F (line t) = F x
  rw [← hline ht]
  exact hlevel t ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_straight_segment_of_normalized_null_field
    (F : E → ℝ) (V : E → E) (H : E → E →L[ℝ] E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ)
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hF : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hV : ∀ y ∈ U, ContDiffAt ℝ 1 V y)
    (hG : ∀ y ∈ U, HasFDerivAt (fderiv ℝ F) (H y) y)
    (hH : ∀ y ∈ U, DifferentiableAt ℝ H y)
    (hsym : ∀ y ∈ U, ∀ u w, H y u w = H y w u)
    (ht : ∀ y ∈ U, fderiv ℝ F y (V y) = 0)
    (hq : ∀ y ∈ U, H y (V y) (V y) = 0)
    (hn : ∀ y ∈ U, ℓ (V y) = 1)
    (hc : ∀ y ∈ U, F y = F x → fderiv ℝ H y (V y) (V y) (V y) = 0)
    (hker : ∀ y ∈ U, ∀ w, fderiv ℝ F y w = 0 → H y (V y) w = 0 → ℓ w = 0 → w = 0) :
    ∃ r > (0 : ℝ), ∀ t ∈ Metric.ball (0 : ℝ) r, F (x + t • V x) = F x := by
  apply exists_straight_segment_of_tangent_field F V hU hx hF hV ht
  intro y hy hyx
  let γ := fun t : ℝ => y + t • V y
  have hγ₀ : γ 0 = y := by simp [γ]
  have hγ : HasDerivAt γ (V y) 0 := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (V y)).const_add y
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt.eventually (hU.mem_nhds (hγ₀.symm ▸ hy))
  let A := fderiv ℝ V y (V y)
  have hVγ : HasDerivAt (V ∘ γ) A 0 := by
    have hv := ((hV y hy).differentiableAt (by decide)).hasFDerivAt
    rw [← hγ₀] at hv
    simpa only [hγ₀, A] using hv.comp_hasDerivAt 0 hγ
  have hGγ : HasDerivAt (fderiv ℝ F ∘ γ) (H y (V y)) 0 := by
    have hg : HasFDerivAt (fderiv ℝ F) (H y) (γ 0) := hγ₀.symm ▸ hG y hy
    exact hg.comp_hasDerivAt 0 hγ
  have hHγ : HasDerivAt (H ∘ γ) (fderiv ℝ H y (V y)) 0 := by
    have hh : HasFDerivAt H (fderiv ℝ H y) (γ 0) := hγ₀.symm ▸ (hH y hy).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := H) (f := γ) 0 hh hγ
  have hGT : (fun t => fderiv ℝ F (γ t) (V (γ t))) =ᶠ[𝓝 0] (fun _ => 0) :=
    hstay.mono fun _ hz => ht _ hz
  have hQT : (fun t => H (γ t) (V (γ t)) (V (γ t))) =ᶠ[𝓝 0] (fun _ => 0) :=
    hstay.mono fun _ hz => hq _ hz
  have hNT : (fun t => ℓ (V (γ t))) =ᶠ[𝓝 0] (fun _ => 1) :=
    hstay.mono fun _ hz => hn _ hz
  apply hker y hy A
  · have h₁ := ((hGγ.clm_apply hVγ).congr_of_eventuallyEq hGT.symm).deriv
    simpa only [Function.comp_apply, hγ₀, hq y hy, zero_add, deriv_const, eq_comm] using h₁
  · have h₁ := (((hHγ.clm_apply hVγ).clm_apply hVγ).congr_of_eventuallyEq hQT.symm).deriv
    simp only [deriv_const, Function.comp_apply, hγ₀, add_apply,
      hc y hy hyx, zero_add, hsym y hy A (V y)] at h₁
    linarith only [h₁]
  · have h₁ := ((ℓ.hasFDerivAt.comp_hasDerivAt 0 hVγ).congr_of_eventuallyEq hNT.symm).deriv
    simpa only [deriv_const, eq_comm] using h₁
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Topology ContDiff
namespace Diameter100.AlgebraicGeometry
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contDiff_wall_eval {n : ℕ∞ω} (P : MvPolynomial ι ℝ) :
    ContDiff ℝ n (fun x : ι → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      simpa only [eval_C] using (contDiff_const : ContDiff ℝ n (fun _ : ι → ℝ => r))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP =>
      have hi : ContDiff ℝ n (fun x : ι → ℝ => x i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff
      simpa only [map_mul, eval_X] using hP.mul hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_wall_line (P : MvPolynomial ι ℝ) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eval (x + s • v) P)
      (eval (x + t • v) (directionalDerivative v P)) t := by
  change HasDerivAt (fun s : ℝ => eval (fun i => x i+s*v i) P)
    (eval (fun i => x i+t*v i) (directionalDerivative v P)) t
  simpa only [derivative_restrictLine, eval_restrictLine] using (restrictLine x v P).hasDerivAt t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_wall_position (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_wall_first_derivative (P : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => eval y P) x v = eval x (directionalDerivative v P) := by
  have hd := (contDiff_wall_eval (n := 1) P).differentiable (by decide) x
  have hd' : HasFDerivAt (fun y : ι → ℝ => eval y P)
      (fderiv ℝ (fun y : ι → ℝ => eval y P) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have hl := hd'.comp_hasDerivAt 0 (hasDerivAt_wall_position x v 0)
  have hP := hasDerivAt_wall_line P x v 0
  simpa only [zero_smul, add_zero] using hl.deriv.symm.trans hP.deriv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def wallHessian (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun y : ι → ℝ => eval y P)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contDiff_wall_gradient {n : ℕ∞ω} (P : MvPolynomial ι ℝ) :
    ContDiff ℝ n (fderiv ℝ (fun x : ι → ℝ => eval x P)) :=
  (contDiff_wall_eval (n := n + 1) P).fderiv_right le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contDiff_wall_hessian {n : ℕ∞ω} (P : MvPolynomial ι ℝ) :
    ContDiff ℝ n (wallHessian P) :=
  (contDiff_wall_gradient (n := n + 1) P).fderiv_right le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wallHessian_symmetric (P : MvPolynomial ι ℝ) (x u v : ι → ℝ) :
    wallHessian P x u v = wallHessian P x v u := by
  exact ((contDiff_wall_eval (n := 2) P).contDiffAt
    |>.isSymmSndFDerivAt (by simp)) u v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_wall_second_derivative (P : MvPolynomial ι ℝ) (x u v : ι → ℝ) :
    wallHessian P x u v = eval x (directionalDerivative u (directionalDerivative v P)) := by
  let G := fderiv ℝ (fun y : ι → ℝ => eval y P)
  let γ := fun t : ℝ => x + t • u
  have hg₀ : HasFDerivAt G (wallHessian P x) x :=
    ((contDiff_wall_gradient (n := 1) P).differentiable (by decide) x).hasFDerivAt
  have hg : HasFDerivAt G (wallHessian P x) (γ 0) := by
    rw [show γ 0 = x by simp [γ]]
    exact hg₀
  have hl := (hg.comp_hasDerivAt 0 (hasDerivAt_wall_position x u 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have hfun : (fun t => G (γ t) v) = (fun t => eval (γ t) (directionalDerivative v P)) := by
    funext t
    exact eval_wall_first_derivative P (γ t) v
  have hder : HasDerivAt (fun t => G (γ t) v) (wallHessian P x u v) 0 := by
    simpa only [γ, Function.comp_apply, map_zero, add_zero] using hl
  rw [hfun] at hder
  have hP := hasDerivAt_wall_line (directionalDerivative v P) x u 0
  simpa only [γ, zero_smul, add_zero] using hder.deriv.symm.trans hP.deriv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_wall_third_derivative (P : MvPolynomial ι ℝ) (x u v w : ι → ℝ) :
    fderiv ℝ (wallHessian P) x u v w =
      eval x (directionalDerivative u (directionalDerivative v (directionalDerivative w P))) := by
  let γ := fun t : ℝ => x + t • u
  have hh : HasFDerivAt (wallHessian P) (fderiv ℝ (wallHessian P) x) (γ 0) := by
    simpa only [γ, zero_smul, add_zero] using
      ((contDiff_wall_hessian (n := 1) P).differentiable (by decide) x).hasFDerivAt
  have hhγ := HasFDerivAt.comp_hasDerivAt (l := wallHessian P) (f := γ) 0
    hh (hasDerivAt_wall_position x u 0)
  have hl := (hhγ.clm_apply
    (hasDerivAt_const (0 : ℝ) v)).clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hfun : (fun t => wallHessian P (γ t) v w) =
      (fun t => eval (γ t) (directionalDerivative v (directionalDerivative w P))) := by
    funext t
    exact eval_wall_second_derivative P (γ t) v w
  have hder : HasDerivAt (fun t => wallHessian P (γ t) v w)
      (fderiv ℝ (wallHessian P) x u v w) 0 := by
    simpa only [γ, Function.comp_apply, map_zero, zero_apply, add_zero] using hl
  rw [hfun] at hder
  have hP := hasDerivAt_wall_line (directionalDerivative v (directionalDerivative w P)) x u 0
  simpa only [γ, zero_smul, add_zero] using hder.deriv.symm.trans hP.deriv
end Diameter100.AlgebraicGeometry
open MvPolynomial Set
open scoped Topology
namespace Diameter100.AlgebraicGeometry
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrictLine_zero_of_normalized_null_field
    (P : MvPolynomial ι ℝ) (V : (ι → ℝ) → (ι → ℝ)) (ℓ : (ι → ℝ) →L[ℝ] ℝ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hx : x ∈ U) (h₀ : eval x P = 0)
    (hV : ∀ y ∈ U, ContDiffAt ℝ 1 V y)
    (ht : ∀ y ∈ U, eval y (directionalDerivative (V y) P) = 0)
    (hq : ∀ y ∈ U, eval y (directionalDerivative (V y) (directionalDerivative (V y) P)) = 0)
    (hn : ∀ y ∈ U, ℓ (V y) = 1)
    (hc : ∀ y ∈ U, eval y P = 0 →
      eval y (directionalDerivative (V y)
        (directionalDerivative (V y) (directionalDerivative (V y) P))) = 0)
    (hker : ∀ y ∈ U, ∀ w, eval y (directionalDerivative w P) = 0 →
      wallHessian P y (V y) w = 0 → ℓ w = 0 → w = 0) :
    restrictLine x (V x) P = 0 := by
  let F := fun y : ι → ℝ => eval y P
  have hF : Differentiable ℝ F := (contDiff_wall_eval (n := 1) P).differentiable (by decide)
  have hG : ∀ y, HasFDerivAt (fderiv ℝ F) (wallHessian P y) y :=
    fun y => ((contDiff_wall_gradient (n := 1) P).differentiable (by decide) y).hasFDerivAt
  have hH : Differentiable ℝ (wallHessian P) :=
    (contDiff_wall_hessian (n := 1) P).differentiable (by decide)
  obtain ⟨r, hr, hseg⟩ := exists_straight_segment_of_normalized_null_field
    F V (wallHessian P) ℓ hU hx (fun y _ => hF y) hV (fun y _ => hG y) (fun y _ => hH y)
    (fun y _ => wallHessian_symmetric P y)
    (fun y hy => (eval_wall_first_derivative P y (V y)).trans (ht y hy))
    (fun y hy => (eval_wall_second_derivative P y (V y) (V y)).trans (hq y hy)) hn
    (fun y hy h => (eval_wall_third_derivative P y (V y) (V y) (V y)).trans (hc y hy (h.trans h₀)))
    (fun y hy w hw => hker y hy w ((eval_wall_first_derivative P y w).symm.trans hw))
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hI : (Metric.ball (0 : ℝ) r).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Ioo_infinite (by linarith)
  refine hI.mono (fun t ht' => ?_)
  change (restrictLine x (V x) P).eval t = 0
  rw [eval_restrictLine]
  exact (hseg t ht').trans h₀
end Diameter100.AlgebraicGeometry
open MvPolynomial
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrictLine_natDegree_le {ι : Type*} (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    (restrictLine a v P).natDegree ≤ P.totalDegree := by
  classical
  let f (i : ι) : Polynomial ℝ := Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)
  let F := eval₂Hom Polynomial.C f
  have hf (i : ι) : (f i).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  change (F P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  change (eval₂Hom Polynomial.C f (monomial s (P.coeff s))).natDegree ≤ _
  rw [eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hf i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_wall_translate {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ 2) (x z : ι → ℝ) :
    eval (x+z) P = eval x P + eval x (directionalDerivative z P) + wallHessian P x z z/2 := by
  let Q := restrictLine x z P
  have hd : Q.natDegree < 3 := ((restrictLine_natDegree_le P x z).trans hP).trans_lt (by decide)
  have h₀ : Q.coeff 0 = eval x P := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa only [zero_mul,add_zero] using eval_restrictLine x z P 0
  have hD : Q.derivative = restrictLine x z (directionalDerivative z P) := derivative_restrictLine _ _ _
  have h₁ : Q.coeff 1 = eval x (directionalDerivative z P) := by
    have he : Q.derivative.eval 0 = eval x (directionalDerivative z P) :=
      (congrArg (Polynomial.eval 0) hD).trans (by rw [eval_restrictLine]; simp)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at he
    norm_num at he
    exact he
  have hD₂ : Q.derivative.derivative =
      restrictLine x z (directionalDerivative z (directionalDerivative z P)) := by
    rw [hD, derivative_restrictLine]
  have h₂ : Q.coeff 2 = wallHessian P x z z/2 := by
    have he : Q.derivative.derivative.eval 0 = wallHessian P x z z :=
      (congrArg (Polynomial.eval 0) hD₂).trans (by
        rw [eval_restrictLine, eval_wall_second_derivative]; simp)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative] at he
    norm_num at he
    linarith only [he]
  have h₁eval : Q.eval 1 = eval (x+z) P := by
    change (restrictLine x z P).eval 1 = eval (fun i => x i+z i) P
    simpa only [one_mul] using eval_restrictLine x z P 1
  have he := Polynomial.eval_eq_sum_range' hd (1 : ℝ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add] at he
  rw [← h₁eval, he, h₀, h₁, h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_wall_gradient_translate {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (hP : P.totalDegree ≤ 2) (x z u : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => eval y P) (x+z) u =
      fderiv ℝ (fun y : ι → ℝ => eval y P) x u + wallHessian P x z u := by
  let F := fun y : ι → ℝ => eval y P
  let G := fderiv ℝ F
  have hT (y v : ι → ℝ) : F (y+v) = F y+G y v+wallHessian P y v v/2 := by
    exact (quadratic_wall_translate P hP y v).trans (by rw [eval_wall_first_derivative])
  have hdiff (y : ι → ℝ) : F (y+u)-F (y+(-u)) = 2*G y u := by
    rw [hT y u, hT y (-u)]
    simp only [map_neg, neg_apply, neg_neg]
    ring
  have he := hdiff (x+z)
  rw [add_assoc, add_assoc, hT x (z+u), hT x (z+(-u))] at he
  simp only [map_add,map_neg,add_apply,neg_apply,wallHessian_symmetric P x u z] at he
  change G (x+z) u = G x u+wallHessian P x z u
  linarith only [he]
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def outerProduct (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => u i*v j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem outerProduct_of_det_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M ≠ 0) (hd : M.det = 0) :
    ∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ M = outerProduct u v := by
  obtain ⟨i,j,hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hM (funext fun i => funext (h i))
  let u := fun k => M k j
  let v := fun l => M i l / M i j
  have he : M = outerProduct u v := by
    funext k l
    change M k l = M k j*(M i l / M i j)
    rw [← mul_div_assoc]
    apply (eq_div_iff hij).mpr
    rw [Matrix.det_fin_two] at hd
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
    all_goals first
      | rfl
      | exact mul_comm _ _
      | change M 1 1*M 0 0 = M 1 0*M 0 1; linear_combination hd
      | change M 1 0*M 0 1 = M 1 1*M 0 0; linear_combination -hd
      | change M 0 1*M 1 0 = M 0 0*M 1 1; linear_combination -hd
      | change M 0 0*M 1 1 = M 0 1*M 1 0; linear_combination hd
  have hu : u ≠ 0 := fun h => hij (congrFun h i)
  have hv : v ≠ 0 := fun h => hM (by rw [he, h]; ext i j; simp [outerProduct])
  exact ⟨u,v,hu,hv,he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wedge₂ (u v : Fin 2 → ℝ) : ℝ := u 0*v 1-u 1*v 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem det_outerProduct_add (u v u' v' : Fin 2 → ℝ) :
    (outerProduct u v + outerProduct u' v').det = wedge₂ u u' * wedge₂ v v' := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, outerProduct, wedge₂]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem vector_proportional_of_wedge₂_zero {u v : Fin 2 → ℝ}
    (hu : u ≠ 0) (h : wedge₂ u v = 0) : ∃ t : ℝ, v = t • u := by
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro h₁
      apply hu
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    have hv₀ : v 0 = 0 := by
      have he : u 1*v 0 = 0 := by simpa [wedge₂, h₀] using h
      exact (mul_eq_zero.mp he).resolve_left h₁
    refine ⟨v 1/u 1, ?_⟩
    funext i
    fin_cases i
    · simp [h₀, hv₀]
    · exact (div_mul_cancel₀ _ h₁).symm
  · refine ⟨v 0/u 0, ?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ _ h₀).symm
    · change v 1 = (v 0/u 0)*u 1
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h₀).mpr
      unfold wedge₂ at h
      linear_combination h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_two_vector_coordinates (v w z : Fin 2 → ℝ) (h : wedge₂ v w ≠ 0) :
    ∃ s t : ℝ, z = s • v + t • w := by
  refine ⟨wedge₂ z w/wedge₂ v w, wedge₂ v z/wedge₂ v w,?_⟩
  funext i
  change z i = (wedge₂ z w/wedge₂ v w)*v i + (wedge₂ v z/wedge₂ v w)*w i
  field_simp
  fin_cases i
  · change z 0*wedge₂ v w = wedge₂ z w*v 0+wedge₂ v z*w 0
    unfold wedge₂
    ring
  · change z 1*wedge₂ v w = wedge₂ z w*v 1+wedge₂ v z*w 1
    unfold wedge₂
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proportional_column_of_outerProduct_eq
    {u v u' v' : Fin 2 → ℝ} (h : outerProduct u v = outerProduct u' v')
    (hn : outerProduct u v ≠ 0) : ∃ t : ℝ, u' = t • u := by
  have hv' : v' ≠ 0 := fun hv => hn (by rw [h,hv]; ext i j; simp [outerProduct])
  obtain ⟨j,hj⟩ : ∃ j, v' j ≠ 0 := by
    by_contra! hz
    exact hv' (funext hz)
  refine ⟨v j/v' j,?_⟩
  funext i
  change u' i = (v j/v' j)*u i
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hj).mpr
  have he : u i*v j = u' i*v' j := congrFun (congrFun h i) j
  simpa only [mul_comm (v j)] using he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrix_line_ruling (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M ≠ 0) (hN : N ≠ 0) (hdM : M.det = 0) (hdN : N.det = 0) (hd : (M+N).det = 0) :
    (∃ u v w : Fin 2 → ℝ, u ≠ 0 ∧ M = outerProduct u v ∧ N = outerProduct u w) ∨
    (∃ u v w : Fin 2 → ℝ, v ≠ 0 ∧ M = outerProduct u v ∧ N = outerProduct w v) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := outerProduct_of_det_zero M hM hdM
  obtain ⟨a,b,_,_,rfl⟩ := outerProduct_of_det_zero N hN hdN
  rw [det_outerProduct_add] at hd
  rcases mul_eq_zero.mp hd with hc|hr
  · obtain ⟨t,rfl⟩ := vector_proportional_of_wedge₂_zero hu hc
    refine Or.inl ⟨u,v,t • b,hu,rfl,?_⟩
    ext i j
    simp only [outerProduct, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨t,rfl⟩ := vector_proportional_of_wedge₂_zero hv hr
    refine Or.inr ⟨u,v,t • a,hv,rfl,?_⟩
    ext i j
    simp only [outerProduct, Pi.smul_apply, smul_eq_mul]
    ring
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Matrix
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrix_chart_of_quadratic_normal_form
    (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ)
    (U : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (a b c d e : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : ∀ y, let z := U (y-x)
      eval y P = a*z 2+b*z 0*z 1+c*z 0*z 2+d*z 1*z 2+e*(z 2)^2) :
    ∃ E : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      ∀ y : Fin 3 → ℝ, eval y P = b*(E (Fin.cons 1 y)).det := by
  let H : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearMap.pi fun i : Fin 3 => LinearMap.proj i.succ
  let τ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let A := U.toLinearMap.comp (H-τ.smulRight x)
  let S : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp A
  let T : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 1).comp A
  let R : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 2).comp A
  let Z := -(b⁻¹) • (a • τ+c • S+d • T+e • R)
  let F : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.pi fun i => LinearMap.pi (![![S,R],![Z,T]] i)
  have hFinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hs := congrFun (congrFun hy 0) 0
    have hr := congrFun (congrFun hy 0) 1
    have ht := congrFun (congrFun hy 1) 1
    have hz := congrFun (congrFun hy 1) 0
    change A y 0 = 0 at hs
    change A y 1 = 0 at ht
    change A y 2 = 0 at hr
    change -b⁻¹*(a*τ y+c*A y 0+d*A y 1+e*A y 2) = 0 at hz
    rw [hs, ht, hr, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hz
    have hτ : τ y = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero hb)))).resolve_left ha
    have hA : A y = 0 := by
      funext i
      fin_cases i
      · exact hs
      · exact ht
      · exact hr
    change U (H y-(τ y) • x) = 0 at hA
    rw [hτ, zero_smul, sub_zero] at hA
    have hH : H y = 0 := U.injective (hA.trans (map_zero U).symm)
    funext i
    fin_cases i
    · exact hτ
    · exact congrFun hH 0
    · exact congrFun hH 1
    · exact congrFun hH 2
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix])).mp hFinj
  let E := LinearEquiv.ofBijective F ⟨hFinj,hsurj⟩
  refine ⟨E,fun y => ?_⟩
  have hAy : A (Fin.cons 1 y) = U (y-x) := by
    change U (H (Fin.cons 1 y) - (1 : ℝ) • x) = U (y-x)
    rw [one_smul]
    rfl
  rw [hP y, Matrix.det_fin_two]
  change _ = b*(A (Fin.cons 1 y) 0*A (Fin.cons 1 y) 1
    -A (Fin.cons 1 y) 2*(-b⁻¹*(a*1+c*A (Fin.cons 1 y) 0+d*A (Fin.cons 1 y) 1+
      e*A (Fin.cons 1 y) 2)))
  rw [hAy]
  field_simp
  ring
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped Matrix
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matrix_chart_of_regular_two_lines
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (x v w n : Fin 3 → ℝ) (hx : eval x P = 0) (k : Fin 3)
    (hvk : v k = 1) (hwk : w k = 1) (hne : v ≠ w)
    (hv : restrictLine x v P = 0) (hw : restrictLine x w P = 0)
    (hn : eval x (directionalDerivative n P) ≠ 0) :
    ∃ E : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      ∀ y : Fin 3 → ℝ, eval y P = 0 ↔ (E (Fin.cons 1 y)).det = 0 := by
  have hline (z : Fin 3 → ℝ) (hz : restrictLine x z P = 0) :
      eval x (directionalDerivative z P) = 0 ∧ wallHessian P x z z = 0 := by
    have ht := directional_derivatives_of_contained_line x z P (fun t => by
      rw [← eval_restrictLine, hz, Polynomial.eval_zero])
    exact ⟨ht.1,(eval_wall_second_derivative P x z z).trans ht.2⟩
  obtain ⟨hDv,hHv⟩ := hline v hv
  obtain ⟨hDw,hHw⟩ := hline w hw
  have hspan := directions_span_tangent hn hDv hDw k hvk hwk hne
  let g := fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) x
  have hGn : g n ≠ 0 := by
    change fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) x n ≠ 0
    rwa [eval_wall_first_derivative]
  let Q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ∑ i : Fin 3, (LinearMap.proj i).smulRight (![v,w,n] i)
  have hQa (z : Fin 3 → ℝ) : Q z = z 0 • v+z 1 • w+z 2 • n := by
    simp [Q,Fin.sum_univ_three,add_assoc]
  have hQsurj : Function.Surjective Q := by
    intro z
    let r := g z/g n
    have ht : eval x (directionalDerivative (z-r • n) P) = 0 := by
      rw [← eval_wall_first_derivative]
      change g (z-r • n) = 0
      simp only [r, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hGn, sub_self]
    obtain ⟨s,t,hst⟩ := Submodule.mem_span_pair.mp (hspan _ ht)
    refine ⟨![s,t,r],?_⟩
    rw [hQa]
    change s • v+t • w+r • n = z
    rw [hst]
    abel
  have hQinj : Function.Injective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hQsurj
  let U := (LinearEquiv.ofBijective Q ⟨hQinj,hQsurj⟩).symm
  have hcoords (z : Fin 3 → ℝ) : z = U z 0 • v+U z 1 • w+U z 2 • n := by
    have he : Q (U z) = z := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective Q ⟨hQinj,hQsurj⟩) z
    exact he.symm.trans (hQa (U z))
  have hHvw : wallHessian P x v w ≠ 0 := by
    intro h0
    obtain ⟨z,hz,hnever⟩ := exists_noncontained_tangent P hP (by omega) x n hn
    obtain ⟨s,t,hst⟩ := Submodule.mem_span_pair.mp (hspan _ hz)
    have hHz : wallHessian P x z z = 0 := by
      rw [← hst]
      simp [map_add,map_smul,hHv,hHw,h0,wallHessian_symmetric P x w v]
    apply hnever
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun t ht => ?_
    change (restrictLine x z P).eval t = 0
    rw [eval_restrictLine]
    change eval (x+t • z) P = 0
    rw [quadratic_wall_translate P hd.le, hx]
    rw [← eval_wall_first_derivative, map_smul, smul_eq_mul, eval_wall_first_derivative, hz]
    simp [hHz]
  obtain ⟨E,hE⟩ := matrix_chart_of_quadratic_normal_form P x U
    (eval x (directionalDerivative n P)) (wallHessian P x v w) (wallHessian P x v n)
    (wallHessian P x w n) (wallHessian P x n n/2) hn hHvw (by
      intro y
      dsimp only
      let z := U (y-x)
      change _ = _*z 2+_*z 0*z 1+_*z 0*z 2+_*z 1*z 2+_*z 2^2
      have he := quadratic_wall_translate P hd.le x (y-x)
      rw [show x+(y-x) = y by abel] at he
      rw [he, ← eval_wall_first_derivative, hcoords (y-x)]
      simp only [map_add,map_smul,smul_eq_mul,Erdos100Aux.rootAddApply,Erdos100Aux.rootSmulApply]
      simp only [hx,eval_wall_first_derivative,hDv,hDw,hHv,hHw,mul_zero,zero_add,add_zero,
        wallHessian_symmetric P x w v,wallHessian_symmetric P x n v,wallHessian_symmetric P x n w]
      dsimp only [z]
      ring)
  refine ⟨E,fun y => ?_⟩
  rw [hE y,mul_eq_zero]
  exact ⟨fun h => h.resolve_left hHvw, Or.inr⟩
end Diameter100.AlgebraicGeometry
open scoped Matrix
namespace Diameter100.Klein
open Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_pairing_eq_coordinate_difference (r s : Label) :
    let L := OMA.esLine r.1 r.2
    let M := OMA.esLine s.1 s.2
    form (point r) (point s) = (M.x-L.x)*(M.v-L.v)-(M.y-L.y)*(M.u-L.u) := by
  rw [← fromESPlucker_point r, ← fromESPlucker_point s, esPlucker_pair_form]
  simp [esPlucker]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_zero_pairing_intersects_or_parallel (r s : Label) (h : form (point r) (point s) = 0) :
    let L := OMA.esLine r.1 r.2
    let M := OMA.esLine s.1 s.2
    (∃ t : ℝ, L.coords t = M.coords t) ∨ L.u = M.u ∧ L.v = M.v := by
  let L := OMA.esLine r.1 r.2
  let M := OMA.esLine s.1 s.2
  have he : (M.x-L.x)*(M.v-L.v)-(M.y-L.y)*(M.u-L.u) = 0 :=
    (es_pairing_eq_coordinate_difference r s).symm.trans h
  have finish {t : ℝ} (hx : t*(M.u-L.u) = L.x-M.x) (hy : t*(M.v-L.v) = L.y-M.y) :
      L.coords t = M.coords t := by
    have hx' : L.x+t*L.u = M.x+t*M.u := by linear_combination -hx
    have hy' : L.y+t*L.v = M.y+t*M.v := by linear_combination -hy
    simp only [OMA.ESLine.coords, hx', hy']
  by_cases hu : L.u = M.u
  · by_cases hv : L.v = M.v
    · exact Or.inr ⟨hu,hv⟩
    · have hx : M.x-L.x = 0 := by
        rw [hu, sub_self, mul_zero, sub_zero] at he
        exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (Ne.symm hv))
      let t := (L.y-M.y)/(M.v-L.v)
      exact Or.inl ⟨t, finish
        (by rw [hu,sub_self,mul_zero,(sub_eq_zero.mp hx).symm,sub_self])
        (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hv)))⟩
  · let t := (L.x-M.x)/(M.u-L.u)
    have ht : t*(M.u-L.u) = L.x-M.x := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hu))
    have hy : (t*(M.v-L.v))*(M.u-L.u) = (L.y-M.y)*(M.u-L.u) := by
      linear_combination (M.v-L.v)*ht - he
    exact Or.inl ⟨t, finish ht (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hu)) hy)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bivector_linear_pair (a b : Fin 4 → ℝ) (s t u v : ℝ) :
    bivector (s • a+t • b) (u • a+v • b) = (s*v-t*u) • bivector a b := by
  funext i
  fin_cases i <;> simp [bivector] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esHomogeneousBase (r : Label) : Fin 4 → ℝ :=
  let L := OMA.esLine r.1 r.2
  ![1,0,L.x,L.y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esHomogeneousDirection (r : Label) : Fin 4 → ℝ :=
  let L := OMA.esLine r.1 r.2
  ![0,1,L.u,L.v]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev MatrixChart :=
  (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def esHasCommonColumn (E : MatrixChart) (r : Label) : Prop :=
  ∃ u v w : Fin 2 → ℝ, u ≠ 0 ∧ E (esHomogeneousBase r) = outerProduct u v ∧
    E (esHomogeneousDirection r) = outerProduct u w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_column_coordinates (E : MatrixChart) (r : Label) (u v w : Fin 2 → ℝ)
    (hA : E (esHomogeneousBase r) = outerProduct u v)
    (hB : E (esHomogeneousDirection r) = outerProduct u w) (z : Fin 2 → ℝ) :
    ∃ s t : ℝ, E.symm (outerProduct u z) = s • esHomogeneousBase r+t • esHomogeneousDirection r := by
  have hv : v ≠ 0 := by
    intro h
    have hzero : E (esHomogeneousBase r) = 0 := by
      rw [hA, h]
      ext i j
      simp [outerProduct]
    have he := congrFun (E.injective (hzero.trans (map_zero E).symm)) 0
    exact one_ne_zero he
  have hw : wedge₂ v w ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := vector_proportional_of_wedge₂_zero hv h
    have he : E (esHomogeneousDirection r) = E (s • esHomogeneousBase r) := by
      rw [hB, map_smul, hA, hs]
      ext i j
      simp only [outerProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have he' := congrFun (E.injective he) 1
    change (1 : ℝ) = s*0 at he'
    exact one_ne_zero (he'.trans (mul_zero _))
  obtain ⟨s,t,rfl⟩ := exists_two_vector_coordinates v w z hw
  refine ⟨s,t, E.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul, hA, hB]
  ext i j
  simp only [outerProduct, Matrix.smul_apply, Matrix.add_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_common_column_of_zero_pairing (E : MatrixChart) (r s : Label)
    (hR : esHasCommonColumn E r) (hS : esHasCommonColumn E s)
    (h : form (point r) (point s) = 0) : r = s := by
  obtain ⟨u,v,w,_,hAr,hBr⟩ := hR
  obtain ⟨u',v',w',_,hAs,hBs⟩ := hS
  have shared :
      ∃ a b : Fin 2 → ℝ, outerProduct u a = outerProduct u' b ∧ outerProduct u a ≠ 0 := by
    rcases es_zero_pairing_intersects_or_parallel r s h with ⟨t,ht⟩|⟨hu,hv⟩
    · have he : esHomogeneousBase r+t • esHomogeneousDirection r =
          esHomogeneousBase s+t • esHomogeneousDirection s := by
        funext i
        fin_cases i
        · simp [esHomogeneousBase, esHomogeneousDirection]
        · simp [esHomogeneousBase, esHomogeneousDirection]
        · exact congrFun ht 1
        · exact congrFun ht 2
      have outer_eq (a b : Fin 2 → ℝ) : outerProduct u (a+t • b) =
          outerProduct u a + t • outerProduct u b := by
        ext i j
        simp only [outerProduct, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hor : E (esHomogeneousBase r+t • esHomogeneousDirection r) = outerProduct u (v+t • w) := by
        rw [map_add, map_smul, hAr, hBr, outer_eq]
      have hos : E (esHomogeneousBase s+t • esHomogeneousDirection s) = outerProduct u' (v'+t • w') := by
        rw [map_add, map_smul, hAs, hBs]
        ext i j
        simp only [outerProduct, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      refine ⟨v+t • w,v'+t • w',hor.symm.trans ((congrArg E he).trans hos),?_⟩
      intro hz
      have he := congrFun (E.injective ((hor.trans hz).trans (map_zero E).symm)) 0
      change (1 : ℝ)+t*0 = 0 at he
      simp at he
    · have he : esHomogeneousDirection r = esHomogeneousDirection s := by
        simp [esHomogeneousDirection, hu, hv]
      refine ⟨w,w',hBr.symm.trans ((congrArg E he).trans hBs),?_⟩
      intro hz
      have he := congrFun (E.injective ((hBr.trans hz).trans (map_zero E).symm)) 1
      exact one_ne_zero he
  obtain ⟨a,b,hab,hn⟩ := shared
  obtain ⟨t,ht⟩ := proportional_column_of_outerProduct_eq hab hn
  have scale (z : Fin 2 → ℝ) : outerProduct u' z = outerProduct u (t • z) := by
    rw [ht]
    ext i j
    simp only [outerProduct, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨α,β,hα⟩ := common_column_coordinates E r u v w hAr hBr (t • v')
  obtain ⟨γ,δ,hγ⟩ := common_column_coordinates E r u v w hAr hBr (t • w')
  have ha' : esHomogeneousBase s = α • esHomogeneousBase r+β • esHomogeneousDirection r := by
    rwa [← scale, ← hAs, LinearEquiv.symm_apply_apply] at hα
  have hb' : esHomogeneousDirection s = γ • esHomogeneousBase r+δ • esHomogeneousDirection r := by
    rwa [← scale, ← hBs, LinearEquiv.symm_apply_apply] at hγ
  have ha₀ := congrFun ha' 0
  have ha₁ := congrFun ha' 1
  have hb₀ := congrFun hb' 0
  have hb₁ := congrFun hb' 1
  change (1 : ℝ) = α*1+β*0 at ha₀
  change (0 : ℝ) = α*0+β*1 at ha₁
  change (0 : ℝ) = γ*1+δ*0 at hb₀
  change (1 : ℝ) = γ*0+δ*1 at hb₁
  simp only [mul_one,mul_zero,add_zero,zero_add] at ha₀ ha₁ hb₀ hb₁
  rw [← ha₀, ← ha₁, one_smul, zero_smul, add_zero] at ha'
  rw [← hb₀, ← hb₁, one_smul, zero_smul, zero_add] at hb'
  have hx := congrFun ha' 2
  have hy := congrFun ha' 3
  have hu := congrFun hb' 2
  have hv := congrFun hb' 3
  change (OMA.esLine s.1 s.2).x = (OMA.esLine r.1 r.2).x at hx
  change (OMA.esLine s.1 s.2).y = (OMA.esLine r.1 r.2).y at hy
  change (OMA.esLine s.1 s.2).u = (OMA.esLine r.1 r.2).u at hu
  change (OMA.esLine s.1 s.2).v = (OMA.esLine r.1 r.2).v at hv
  apply OMA.esLine_injective
  cases h₁ : OMA.esLine r.1 r.2
  cases h₂ : OMA.esLine s.1 s.2
  simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_column_ruling_cap {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m) (E : MatrixChart)
    (hcol : ∀ r ∈ T, esHasCommonColumn E r) : T.card ≤ m := by
  let Q (i j : Fin 2) := E.symm (outerProduct (Pi.single i 1) (Pi.single j 1))
  have expand (u v : Fin 2 → ℝ) :
      E.symm (outerProduct u v) =
        v 0 • (u 0 • Q 0 0+u 1 • Q 1 0) + v 1 • (u 0 • Q 0 1+u 1 • Q 1 1) := by
    apply E.injective
    simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, Q]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outerProduct] <;> ring
  apply es_regulus_ruling_cap hS hT hm (Q 0 0) (Q 1 0) (Q 0 1) (Q 1 1)
  · intro r hr
    obtain ⟨u,v,w,_,hA,hB⟩ := hcol r hr
    have hA' : esHomogeneousBase r = _ :=
      ((LinearEquiv.symm_apply_apply E _).symm.trans (congrArg E.symm hA)).trans (expand u v)
    have hB' : esHomogeneousDirection r = _ :=
      ((LinearEquiv.symm_apply_apply E _).symm.trans (congrArg E.symm hB)).trans (expand u w)
    refine ⟨u 0,u 1,v 0*w 1-v 1*w 0,?_⟩
    rw [esPlucker_bivector]
    change bivector (esHomogeneousBase r) (esHomogeneousDirection r) = _
    rw [hA', hB', bivector_linear_pair]
  · intro r hr s hs hne h
    exact hne (es_common_column_of_zero_pairing E r s (hcol r hr) (hcol s hs) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_matrix_quadric_cap {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m) (E : MatrixChart)
    (hzero : ∀ r ∈ T, ∀ t : ℝ,
      (E (esHomogeneousBase r+t • esHomogeneousDirection r)).det = 0) : T.card ≤ 2*m := by
  classical
  let E' := E.trans (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ)
  have hcase (r : Label) (hr : r ∈ T) : esHasCommonColumn E r ∨ esHasCommonColumn E' r := by
    let A := E (esHomogeneousBase r)
    let B := E (esHomogeneousDirection r)
    have hA : A ≠ 0 := by
      intro h
      have he := congrFun (E.injective (h.trans (map_zero E).symm)) 0
      exact one_ne_zero he
    have hB : B ≠ 0 := by
      intro h
      have he := congrFun (E.injective (h.trans (map_zero E).symm)) 1
      exact one_ne_zero he
    have hdA : A.det = 0 := by simpa only [zero_smul,add_zero] using hzero r hr 0
    have hp : (A+B).det = 0 := by simpa only [one_smul,map_add] using hzero r hr 1
    have hn : (A+-B).det = 0 := by simpa only [neg_one_smul,map_add,map_neg] using hzero r hr (-1)
    have hdB : B.det = 0 := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.neg_apply] at hdA hp hn ⊢
      linear_combination (hp+hn)/2-hdA
    rcases matrix_line_ruling A B hA hB hdA hdB hp with hcol|hrow
    · exact Or.inl hcol
    · obtain ⟨u,v,w,hv,hAu,hBw⟩ := hrow
      refine Or.inr ⟨v,u,w,hv,?_,?_⟩
      · change A.transpose = _
        rw [hAu]
        ext i j
        exact mul_comm _ _
      · change B.transpose = _
        rw [hBw]
        ext i j
        exact mul_comm _ _
  let X := T.filter (esHasCommonColumn E)
  let Y := T.filter fun r => ¬ esHasCommonColumn E r
  have hX : X.card ≤ m := es_column_ruling_cap hS ((Finset.filter_subset ..).trans hT) hm E
    (fun _ hr => (Finset.mem_filter.mp hr).2)
  have hY : Y.card ≤ m := es_column_ruling_cap hS ((Finset.filter_subset ..).trans hT) hm E'
    (fun _ hr => (hcase _ (Finset.mem_filter.mp hr).1).resolve_left (Finset.mem_filter.mp hr).2)
  have hsum : X.card+Y.card = T.card := Finset.card_filter_add_card_filter_not (s := T) _
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem es_quadric_cap_of_regular_two_lines {S T : Finset Label} {m : ℕ}
    (hS : Regular S m) (hT : T ⊆ S) (hm : 2 ≤ m)
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (x v w n : Fin 3 → ℝ) (hx : MvPolynomial.eval x P = 0)
    (hvk : v 0 = 1) (hwk : w 0 = 1) (hne : v ≠ w)
    (hv : restrictLine x v P = 0) (hw : restrictLine x w P = 0)
    (hn : MvPolynomial.eval x (directionalDerivative n P) ≠ 0)
    (hzero : ∀ r ∈ T, ∀ t : ℝ, MvPolynomial.eval ((OMA.esLine r.1 r.2).coords t) P = 0) :
    T.card ≤ 2*m := by
  obtain ⟨E,hE⟩ := matrix_chart_of_regular_two_lines P hP hd x v w n hx 0 hvk hwk hne hv hw hn
  refine es_matrix_quadric_cap hS hT hm E (fun r hr t => ?_)
  have he : esHomogeneousBase r + t • esHomogeneousDirection r =
      Fin.cons 1 ((OMA.esLine r.1 r.2).coords t) := by
    funext i
    fin_cases i <;> simp [esHomogeneousBase,esHomogeneousDirection,OMA.ESLine.coords]
  rw [he]
  exact (hE _).mp (hzero r hr t)
end Diameter100.Klein
open MvPolynomial Set
open scoped Matrix
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphBaseAtZero (k : Fin 3) (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a - a k • b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphBaseAtZero_height (k : Fin 3) (a b : Fin 3 → ℝ) (hb : b k = 1) :
    graphBaseAtZero k a b k = 0 := by
  simp [graphBaseAtZero, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphBaseAtZero_shift (k : Fin 3) (a b : Fin 3 → ℝ) (t : ℝ) :
    graphBaseAtZero k a b + t • b = a + (t-a k) • b := by
  rw [graphBaseAtZero, sub_smul]
  abel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_graph_family_on_two_walls {ι : Type*} (S : Set ι) (k : Fin 3)
    (a b : ι → Fin 3 → ℝ) (hb : ∀ i ∈ S, b i k = 1)
    (hinj : S.InjOn fun i => (graphBaseAtZero k (a i) (b i), b i))
    (P Q : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hPQ : ¬ P ∣ Q)
    (hzero : ∀ i ∈ S, ∀ t : ℝ, eval (a i+t • b i) P = 0 ∧ eval (a i+t • b i) Q = 0) :
    S.Finite := by
  classical
  by_contra hS
  obtain ⟨I,hIS,hI⟩ := (show S.Infinite from hS).exists_subset_card_eq
    (P.totalDegree*Q.totalDegree+1)
  have hbound := common_graph_line_count k
    (fun i : I => graphBaseAtZero k (a i) (b i)) (fun i : I => b i)
    (fun i => graphBaseAtZero_height k _ _ (hb i (hIS i.2)))
    (fun i => hb i (hIS i.2))
    (fun i j he => Subtype.ext (hinj (hIS i.2) (hIS j.2) he)) P Q hP hPQ
    (fun i t => by
      change eval (graphBaseAtZero k (a i) (b i) + t • b i) P = 0 ∧
        eval (graphBaseAtZero k (a i) (b i) + t • b i) Q = 0
      rw [graphBaseAtZero_shift]
      exact hzero i (hIS i.2) (t-a i k))
  rw [Fintype.card_coe, hI] at hbound
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_family_through_line_injective (S : Set ℝ) (k : Fin 3)
    (x w : Fin 3 → ℝ) (b : ℝ → Fin 3 → ℝ) (hw : w k = 1)
    (hb : ∀ s ∈ S, b s ≠ w) :
    S.InjOn fun s => (graphBaseAtZero k (x+s • w) (b s), b s) := by
  intro s hs t _ he
  have hdir := congrArg Prod.snd he
  have hbase := congrArg Prod.fst he
  change b s = b t at hdir
  change graphBaseAtZero k (x+s • w) (b s) = graphBaseAtZero k (x+t • w) (b t) at hbase
  by_contra hst
  apply hb s hs
  funext i
  rw [← hdir] at hbase
  have hi := congrFun hbase i
  simp only [graphBaseAtZero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hw, mul_one] at hi
  have hz : (s-t)*(w i-b s i) = 0 := by linear_combination hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normal_of_graph_directions (k : Fin 3) (w v : Fin 3 → ℝ)
    (hw : w k = 1) (hv : v k = 1) (hne : v ≠ w) :
    ∃ g : Fin 3 → ℝ, g ≠ 0 ∧ gradientForm g w = 0 ∧ gradientForm g v = 0 := by
  have hw₀ : w ≠ 0 := by intro h; rw [h] at hw; exact zero_ne_one hw
  have hi : LinearIndependent ℝ ![w,v] := by
    apply (LinearIndependent.pair_iff' hw₀).mpr
    intro a h
    have he := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul, hw, hv, mul_one] at he
    exact hne (by simpa only [he, one_smul] using h.symm)
  refine ⟨crossProduct w v, crossProduct_ne_zero_iff_linearIndependent.mpr hi, ?_, ?_⟩
  · rw [gradientForm_apply]
    exact dot_self_cross w v
  · rw [gradientForm_apply]
    exact dot_cross_self w v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_three_disjoint_contained_graph_lines
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : 1 < P.totalDegree)
    (S : Set ℝ) (hS : S.Infinite) (k : Fin 3)
    (x w : Fin 3 → ℝ) (b : ℝ → Fin 3 → ℝ) (hw : w k = 1)
    (hb : ∀ s ∈ S, b s k = 1 ∧ b s ≠ w)
    (hzero : ∀ s ∈ S, ∀ t : ℝ, eval (x + s • w + t • b s) P = 0) :
    ∃ c : Fin 3 → ℝ, (∀ i, c i ∈ S) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ t u : ℝ,
        x + c i • w + t • b (c i) ≠ x + c j • w + u • b (c j) := by
  classical
  let M := fun s => {t ∈ S | ∃ u v : ℝ, x+s • w+u • b s = x+t • w+v • b t}
  have hfin (s : ℝ) (hs : s ∈ S) : (M s).Finite := by
    obtain ⟨g,hg,hgw,hgb⟩ := normal_of_graph_directions k w (b s) hw (hb s hs).1 (hb s hs).2
    let Q := affinePlanePolynomial x g
    have hQ : Q ≠ 0 := by
      intro hz
      apply hg
      funext i
      have he := affinePlanePolynomial_eval x g (Pi.single i 1)
      simpa only [show affinePlanePolynomial x g = 0 from hz, map_zero, gradientForm_single,
        Pi.zero_apply] using he.symm
    have hPQ : ¬ P ∣ Q := by
      rintro ⟨q,hq⟩
      have hq₀ : q ≠ 0 := fun hz => hQ (by simp [hq,hz])
      have he := affinePlanePolynomial_degree x g
      change Q.totalDegree ≤ 1 at he
      rw [hq, totalDegree_mul_of_isDomain hP.ne_zero hq₀] at he
      omega
    apply finite_graph_family_on_two_walls (M s) k (fun t => x+t • w) b
      (fun t ht => (hb t ht.1).1)
      (graph_family_through_line_injective (M s) k x w b hw (fun t ht => (hb t ht.1).2))
      P Q hP hPQ
    intro t ht r
    refine ⟨hzero t ht.1 r, ?_⟩
    have hBt : gradientForm g (b t) = 0 := by
      by_cases hts : t = s
      · simpa only [hts] using hgb
      obtain ⟨u,v,he⟩ := ht.2
      have hv : v ≠ 0 := by
        intro hv0
        have ek := congrFun he k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, (hb s hs).1, hv0,
          mul_one, zero_mul, add_zero] at ek
        have hu : u = t-s := by linarith only [ek]
        apply (hb s hs).2
        funext i
        have ei := congrFun he i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv0, zero_mul, add_zero] at ei
        have hz : (t-s)*(b s i-w i) = 0 := by linear_combination ei
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hts))
      have hG := congrArg (gradientForm g) he
      simp only [map_add, map_smul, smul_eq_mul, hgw, hgb, mul_zero, add_zero] at hG
      have hmul : v*gradientForm g (b t) = 0 := by linarith only [hG]
      exact (mul_eq_zero.mp hmul).resolve_left hv
    have hG : gradientForm g (t • w+r • b t) = 0 := by simp [hgw, hBt]
    rw [add_assoc]
    exact (affinePlanePolynomial_eval x g _).trans hG
  obtain ⟨s,hs⟩ := hS.nonempty
  obtain ⟨t,ht,hts⟩ := (hS.sdiff (hfin s hs)).nonempty
  obtain ⟨u,hu,huM⟩ := (hS.sdiff ((hfin s hs).union (hfin t ht))).nonempty
  have hst (a b' : ℝ) : x+s • w+a • b s ≠ x+t • w+b' • b t :=
    fun he => hts ⟨ht,a,b',he⟩
  have hsu (a b' : ℝ) : x+s • w+a • b s ≠ x+u • w+b' • b u :=
    fun he => huM (Or.inl ⟨hu,a,b',he⟩)
  have htu (a b' : ℝ) : x+t • w+a • b t ≠ x+u • w+b' • b u :=
    fun he => huM (Or.inr ⟨hu,a,b',he⟩)
  refine ⟨![s,t,u], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hs
    · exact ht
    · exact hu
  · intro i j hij a b' he
    fin_cases i <;> fin_cases j
    all_goals first | exact hij rfl | exact hst _ _ he | exact hst _ _ he.symm |
      exact hsu _ _ he | exact hsu _ _ he.symm | exact htu _ _ he | exact htu _ _ he.symm
end Diameter100.AlgebraicGeometry
open MvPolynomial Set
open scoped Classical
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_second_singular_point_on_two_rich_quadratic_line
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (x v w : Fin 3 → ℝ) (k : Fin 3) (hvk : v k = 1) (hwk : w k = 1) (hne : v ≠ w)
    (hv : restrictLine x v P = 0) (hw : restrictLine x w P = 0)
    (hG : fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) x = 0) {t : ℝ} (ht : t ≠ 0) :
    fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) (x+t • v) ≠ 0 := by
  intro hG'
  have hH (z : Fin 3 → ℝ) : wallHessian P x v z = 0 := by
    have he := quadratic_wall_gradient_translate P hd.le x (t • v) z
    rw [hG',hG,Erdos100Aux.rootZeroApply,zero_add,map_smul,smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ht
  have hx : eval x P = 0 := by
    have he := eval_restrictLine x v P 0
    rw [hv,Polynomial.eval_zero] at he
    simpa only [zero_mul,add_zero] using he.symm
  have hHw : wallHessian P x w w = 0 := by
    rw [eval_wall_second_derivative]
    exact (directional_derivatives_of_contained_line x w P (fun s => by
      rw [← eval_restrictLine, hw, Polynomial.eval_zero])).2
  have hplane (s r : ℝ) : eval (x+(s • w+r • v)) P = 0 := by
    rw [quadratic_wall_translate P hd.le, hx, ← eval_wall_first_derivative,hG,Erdos100Aux.rootZeroApply]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      wallHessian_symmetric P x w v,hHw,hH,mul_zero,add_zero,zero_div]
  obtain ⟨g,hg,hgw,hgv⟩ := normal_of_graph_directions k w v hwk hvk hne
  let Q := affinePlanePolynomial x g
  have hQ : Q ≠ 0 := by
    intro he
    apply hg
    funext i
    have hxg := affinePlanePolynomial_eval x g (Pi.single i 1)
    simpa only [show affinePlanePolynomial x g = 0 from he,map_zero,gradientForm_single,
      Pi.zero_apply] using hxg.symm
  have hPQ : ¬ P ∣ Q := by
    rintro ⟨R,hR⟩
    have hR' : R ≠ 0 := fun he => hQ (by rw [hR,he,mul_zero])
    have hdeg := affinePlanePolynomial_degree x g
    change Q.totalDegree ≤ 1 at hdeg
    rw [hR,totalDegree_mul_of_isDomain hP.ne_zero hR',hd] at hdeg
    omega
  have hf : (Set.univ : Set ℝ).Finite := by
    apply finite_graph_family_on_two_walls Set.univ k (fun r => x+r • w) (fun _ => v)
      (fun _ _ => hvk) (graph_family_through_line_injective Set.univ k x w _ hwk (fun _ _ => hne))
      P Q hP hPQ
    intro r _ s
    rw [add_assoc]
    exact ⟨hplane r s,(affinePlanePolynomial_eval x g _).trans (by simp [hgw,hgv])⟩
  exact Set.infinite_univ hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_two_lines_point_unique {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    {i j : ι} (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j) {x y : Fin 3 → ℝ}
    (hix : graphIncident k a b x i) (hjx : graphIncident k a b x j)
    (hiy : graphIncident k a b y i) (hjy : graphIncident k a b y j) : x = y := by
  by_cases he : x k = y k
  · have hg : (fun r => a i r+y k*b i r) = y := hiy
    rw [← he] at hg
    exact hix.symm.trans hg
  · have hb : b i = b j := by
      funext r
      have ex := congrFun (hix.trans hjx.symm) r
      have ey := congrFun (hiy.trans hjy.symm) r
      have h : (x k-y k)*(b i r-b j r) = 0 := by
        change a i r+x k*b i r = a j r+x k*b j r at ex
        change a i r+y k*b i r = a j r+y k*b j r at ey
        linear_combination ex-ey
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he))
    have ha : a i = a j := by
      funext r
      have hx := congrFun (hix.trans hjx.symm) r
      change a i r+x k*b i r = a j r+x k*b j r at hx
      rw [hb] at hx
      exact add_right_cancel hx
    exact (hne (hinj hi hj (Prod.ext ha hb))).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_two_rich_card_le_pairs {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    (S : Finset (Fin 3 → ℝ)) (hrich : ∀ x ∈ S, 2 ≤ graphDegree F k a b x) :
    S.card ≤ F.card^2 := by
  classical
  have hp (x : (S : Set (Fin 3 → ℝ))) : ∃ i j : ι,
      i ∈ F ∧ j ∈ F ∧ i ≠ j ∧ graphIncident k a b x i ∧ graphIncident k a b x j := by
    obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp
      (hrich x x.2 : 1 < (F.filter (graphIncident k a b x)).card)
    exact ⟨i,j,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hj).1,hne,
      (Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  choose i j hi hj hne hix hjx using hp
  have hin : Function.Injective (fun x : S => ((⟨i x,hi x⟩,⟨j x,hj x⟩) : F × F)) := by
    intro x y he
    have hie : i x = i y := congrArg (fun p => p.1.1) he
    have hje : j x = j y := congrArg (fun p => p.2.1) he
    apply Subtype.ext
    exact graph_two_lines_point_unique F k a b hinj (hi x) (hj x) (hne x) (hix x) (hjx x)
      (hie.symm ▸ hix y) (hje.symm ▸ hjx y)
  have hcard := Fintype.card_le_of_injective _ hin
  simpa only [Fintype.card_prod,Fintype.card_coe,pow_two] using hcard
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrictLine_zero_of_graph_incident {ι : Type*}
    (P : MvPolynomial (Fin 3) ℝ) (k : Fin 3) (a b : ι → Fin 3 → ℝ)
    (i : ι) (x : Fin 3 → ℝ) (hzero : ∀ t : ℝ, eval (fun r => a i r+t*b i r) P = 0)
    (hx : graphIncident k a b x i) : restrictLine x (b i) P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_univ.mono fun t _ => ?_
  change (restrictLine x (b i) P).eval t = 0
  rw [eval_restrictLine, show (fun r => x r+t*b i r) = (fun r => a i r+(x k+t)*b i r) by
    funext r
    have he := congrFun hx r
    change a i r+x k*b i r = x r at he
    rw [← he]
    ring]
  exact hzero (x k+t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem singular_two_rich_quadratic_count {ι : Type*} (F : Finset ι)
    (k : Fin 3) (a b : ι → Fin 3 → ℝ) (hb : ∀ i ∈ F, b i k = 1)
    (hinj : Set.InjOn (fun i => (a i,b i)) (F : Set ι))
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (hd : P.totalDegree = 2)
    (hzero : ∀ i ∈ F, ∀ t : ℝ, eval (fun r => a i r+t*b i r) P = 0)
    (S : Finset (Fin 3 → ℝ)) (hrich : ∀ x ∈ S, 2 ≤ graphDegree F k a b x)
    (hsing : ∀ x ∈ S, fderiv ℝ (fun y : Fin 3 → ℝ => eval y P) x = 0) :
    S.card ≤ F.card := by
  classical
  have hrow (i : ι) (hi : i ∈ F) : (S.filter fun x => graphIncident k a b x i).card ≤ 1 := by
    by_contra! h
    obtain ⟨x,y,hx,hy,hne⟩ := Finset.one_lt_card_iff.mp h
    obtain ⟨hxS,hix⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS,hiy⟩ := Finset.mem_filter.mp hy
    let G := F.filter (graphIncident k a b x)
    obtain ⟨j,hj,hji⟩ : ∃ j ∈ G, j ≠ i := by
      by_contra! all
      have hs : G ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (all j hj)
      have hc := Finset.card_le_card hs
      have hg : 2 ≤ G.card := hrich x hxS
      rw [Finset.card_singleton] at hc
      omega
    obtain ⟨hjF,hjx⟩ := Finset.mem_filter.mp hj
    have hbij : b i ≠ b j := by
      intro h
      apply hji.symm
      refine hinj hi hjF (Prod.ext ?_ h)
      funext r
      have he := congrFun (hix.trans hjx.symm) r
      change a i r+x k*b i r = a j r+x k*b j r at he
      rw [h] at he
      exact add_right_cancel he
    have hk : y k ≠ x k := by
      intro he
      apply hne
      exact hix.symm.trans (by
        have hh : (fun r => a i r+y k*b i r) = y := hiy
        rwa [he] at hh)
    have he : y = x+(y k-x k) • b i := by
      funext r
      have h₁ := congrFun hix r
      have h₂ := congrFun hiy r
      change a i r+x k*b i r = x r at h₁
      change a i r+y k*b i r = y r at h₂
      change y r = x r+(y k-x k)*b i r
      rw [← h₁, ← h₂]
      ring
    exact no_second_singular_point_on_two_rich_quadratic_line P hP hd x (b i) (b j) k
      (hb i hi) (hb j hjF) hbij
      (restrictLine_zero_of_graph_incident P k a b i x (hzero i hi) hix)
      (restrictLine_zero_of_graph_incident P k a b j x (hzero j hjF) hjx)
      (hsing x hxS) (sub_ne_zero.mpr hk) (he ▸ hsing y hyS)
  calc
    _ = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ x ∈ S, graphDegree F k a b x := Finset.sum_le_sum (fun x hx => (by omega : 1 ≤ 2).trans (hrich x hx))
    _ = ∑ i ∈ F, (S.filter fun x => graphIncident k a b x i).card := sum_card_filter_flip S F (graphIncident k a b)
    _ ≤ ∑ _ ∈ F, 1 := Finset.sum_le_sum hrow
    _ = _ := by simp
end Diameter100.AlgebraicGeometry
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def normalizedNullSlope (a b c σ : ℝ) : ℝ :=
  (-b + σ * Real.sqrt (b ^ 2 - 4*a*c)) / (2*a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizedNullSlope_spec {a b c σ : ℝ} (ha : a ≠ 0)
    (hd : 0 < b ^ 2 - 4*a*c) (hσ : σ ^ 2 = 1) :
    let r := normalizedNullSlope a b c σ
    a*r^2 + b*r + c = 0 ∧
      2*a*r+b = σ * Real.sqrt (b^2-4*a*c) ∧ 2*a*r+b ≠ 0 := by
  let r := normalizedNullSlope a b c σ
  have hr : 2*a*r+b = σ * Real.sqrt (b^2-4*a*c) := by
    dsimp only [r,normalizedNullSlope]
    field_simp
    ring
  have hsq : (2*a*r+b)^2 = b^2-4*a*c := by
    rw [hr, mul_pow, hσ, one_mul, Real.sq_sqrt hd.le]
  have hz : 4*a*(a*r^2+b*r+c) = 0 := by
    linear_combination hsq
  have hs : σ ≠ 0 := by
    intro h
    simp [h] at hσ
  exact ⟨(mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) ha), hr,
    hr ▸ mul_ne_zero hs (Real.sqrt_pos.2 hd).ne'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalizedNullSlope_pos_ne_neg {a b c : ℝ}
    (ha : a ≠ 0) (hd : 0 < b^2-4*a*c) :
    normalizedNullSlope a b c 1 ≠ normalizedNullSlope a b c (-1) := by
  intro h
  have he₁ := (normalizedNullSlope_spec ha hd (by norm_num : (1 : ℝ)^2 = 1)).2.1
  have he₂ := (normalizedNullSlope_spec ha hd (by norm_num : (-1 : ℝ)^2 = 1)).2.1
  rw [h] at he₁
  have hh := Real.sqrt_pos.2 hd
  linarith only [he₁, he₂, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem null_quadratic_of_two_slopes {a b c s t : ℝ}
    (hst : s ≠ t) (hs : a*s^2+b*s+c = 0) (ht : a*t^2+b*t+c = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a ≠ 0 ∧ 0 < b^2-4*a*c) := by
  have hh : (s-t)*(a*(s+t)+b) = 0 := by linear_combination hs-ht
  have hb : a*(s+t)+b = 0 := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hst)
  have hb' : b = -a*(s+t) := by linarith only [hb]
  have hc : c = a*s*t := by linear_combination hs-s*hb
  by_cases ha : a = 0
  · exact Or.inl ⟨ha, by simp [hb', ha], by simp [hc, ha]⟩
  · refine Or.inr ⟨ha, ?_⟩
    rw [hb', hc, show (-a*(s+t))^2-4*a*(a*s*t) = (a*(s-t))^2 by ring]
    exact sq_pos_of_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hst))
end Diameter100.AlgebraicGeometry
open MvPolynomial Set
open scoped Topology ContDiff
namespace Diameter100.AlgebraicGeometry
variable {ι : Type*} [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_two_contained_null_fields
    (P : MvPolynomial ι ℝ) (u v : (ι → ℝ) → (ι → ℝ)) (ℓ : (ι → ℝ) →L[ℝ] ℝ)
    {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hu : ∀ y ∈ U, ContDiffAt ℝ 1 u y) (hv : ∀ y ∈ U, ContDiffAt ℝ 1 v y)
    (hspan : ∀ y ∈ U, ∀ w, eval y (directionalDerivative w P) = 0 ↔
      ∃ a b : ℝ, w = a • u y + b • v y)
    (hnorm : ∀ y ∈ U, ℓ (u y) = 1 ∧ ℓ (v y) = 0)
    (hA : ∀ y ∈ U, wallHessian P y (v y) (v y) ≠ 0)
    (hD : ∀ y ∈ U, 0 < (2*wallHessian P y (u y) (v y))^2 -
      4*wallHessian P y (v y) (v y)*wallHessian P y (u y) (u y))
    (hc : ∀ y ∈ U, eval y P = 0 → ∀ w,
      eval y (directionalDerivative w P) = 0 → wallHessian P y w w = 0 →
      eval y (directionalDerivative w (directionalDerivative w (directionalDerivative w P))) = 0) :
    ∃ V W : (ι → ℝ) → (ι → ℝ),
      (∀ y ∈ U, ContDiffAt ℝ 1 V y ∧ ContDiffAt ℝ 1 W y ∧
        ℓ (V y) = 1 ∧ ℓ (W y) = 1 ∧ V y ≠ W y) ∧
      ∀ y ∈ U, eval y P = 0 →
        restrictLine y (V y) P = 0 ∧ restrictLine y (W y) P = 0 := by
  let A := fun y => wallHessian P y (v y) (v y)
  let B := fun y => 2*wallHessian P y (u y) (v y)
  let C := fun y => wallHessian P y (u y) (u y)
  let Δ := fun y => B y ^ 2 - 4*A y*C y
  let r := fun σ y => normalizedNullSlope (A y) (B y) (C y) σ
  let V := fun σ y => u y + r σ y • v y
  have hNV (σ : ℝ) (y : ι → ℝ) (hy : y ∈ U) : ℓ (V σ y) = 1 := by
    simp [V, (hnorm y hy).1, (hnorm y hy).2]
  have hTV (σ : ℝ) (y : ι → ℝ) (hy : y ∈ U) :
      eval y (directionalDerivative (V σ y) P) = 0 := by
    apply (hspan y hy _).mpr
    exact ⟨1, r σ y, by simp only [V, one_smul]⟩
  have hQV (σ : ℝ) (hσ : σ ^ 2 = 1) (y : ι → ℝ) (hy : y ∈ U) :
      wallHessian P y (V σ y) (V σ y) = 0 := by
    have he := (normalizedNullSlope_spec (hA y hy) (hD y hy) hσ).1
    change A y*(r σ y)^2+B y*r σ y+C y = 0 at he
    simp only [V, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      wallHessian_symmetric P y (v y) (u y)]
    dsimp only [A, B, C] at he
    linear_combination he
  have hBV (σ : ℝ) (hσ : σ ^ 2 = 1) (y : ι → ℝ) (hy : y ∈ U) :
      wallHessian P y (V σ y) (v y) ≠ 0 := by
    have he := (normalizedNullSlope_spec (hA y hy) (hD y hy) hσ).2.2
    change 2*A y*r σ y+B y ≠ 0 at he
    intro hab
    apply he
    simp only [V, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hab
    dsimp only [A, B]
    linear_combination 2*hab
  have hD' (σ : ℝ) (y : ι → ℝ) (hy : y ∈ U) : ContDiffAt ℝ 1 (V σ) y := by
    have hH := (contDiff_wall_hessian (n := 1) P).contDiffAt (x := y)
    have hAs : ContDiffAt ℝ 1 A y := (hH.clm_apply (hv y hy)).clm_apply (hv y hy)
    have hBs : ContDiffAt ℝ 1 B y := contDiffAt_const.mul
      ((hH.clm_apply (hu y hy)).clm_apply (hv y hy))
    have hCs : ContDiffAt ℝ 1 C y := (hH.clm_apply (hu y hy)).clm_apply (hu y hy)
    have hΔs : ContDiffAt ℝ 1 Δ y := (hBs.pow 2).sub ((contDiffAt_const.mul hAs).mul hCs)
    have hrs : ContDiffAt ℝ 1 (r σ) y :=
      (hBs.neg.add (contDiffAt_const.mul (hΔs.sqrt (hD y hy).ne'))).div
        (contDiffAt_const.mul hAs) (mul_ne_zero (by norm_num) (hA y hy))
    exact (hu y hy).add (hrs.smul (hv y hy))
  have hl (σ : ℝ) (hσ : σ ^ 2 = 1) (x : ι → ℝ) (hx : x ∈ U) (h₀ : eval x P = 0) :
      restrictLine x (V σ x) P = 0 := by
    apply restrictLine_zero_of_normalized_null_field P (V σ) ℓ hU hx h₀ (hD' σ) (hTV σ)
      (fun y hy => (eval_wall_second_derivative P y (V σ y) (V σ y)).symm.trans (hQV σ hσ y hy))
      (hNV σ)
      (fun y hy hz => hc y hy hz (V σ y) (hTV σ y hy) (hQV σ hσ y hy))
    intro y hy w ht hb hn
    obtain ⟨a,b,rfl⟩ := (hspan y hy w).mp ht
    have ha : a = 0 := by
      simpa [(hnorm y hy).1, (hnorm y hy).2] using hn
    have hb' : b = 0 := by
      simp only [ha, zero_smul, zero_add, map_smul, smul_eq_mul] at hb
      exact (mul_eq_zero.mp hb).resolve_right (hBV σ hσ y hy)
    simp [ha, hb']
  refine ⟨V 1, V (-1), ?_, fun x hx h₀ => ⟨hl 1 (by norm_num) x hx h₀,
    hl (-1) (by norm_num) x hx h₀⟩⟩
  intro x hx
  refine ⟨hD' 1 x hx, hD' (-1) x hx, hNV 1 x hx, hNV (-1) x hx, ?_⟩
  intro he
  have hvx : v x ≠ 0 := fun hz => hA x hx (by simp [hz])
  have hs : (r 1 x-r (-1) x) • v x = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel he
  have hr : r 1 x = r (-1) x := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hvx)
  exact normalizedNullSlope_pos_ne_neg (hA x hx) (hD x hx) hr
end Diameter100.AlgebraicGeometry
open MvPolynomial
open scoped ContDiff
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pivotTangent (P : MvPolynomial (Fin 3) ℝ) (j i : Fin 3)
    (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Pi.single i 1 - (eval y (pderiv i P) / eval y (pderiv j P)) • Pi.single j 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem contDiffAt_pivotTangent (P : MvPolynomial (Fin 3) ℝ) (j i : Fin 3)
    (y : Fin 3 → ℝ) (hj : eval y (pderiv j P) ≠ 0) :
    ContDiffAt ℝ 1 (pivotTangent P j i) y := by
  have htop := (contDiff_wall_eval (n := 1) (pderiv i P)).contDiffAt (x := y)
  have hbot := (contDiff_wall_eval (n := 1) (pderiv j P)).contDiffAt (x := y)
  exact contDiffAt_const.sub ((htop.div hbot hj).smul_const _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivotTangent_height (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ)
    {j i : Fin 3} (hij : i ≠ j) :
    pivotTangent P j i y i = 1 := by
  simp [pivotTangent, hij]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivotTangent_of_ne (P : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ)
    {j i k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    pivotTangent P j i y k = 0 := by
  simp [pivotTangent, hki, hkj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pivotTangent_frame (P : MvPolynomial (Fin 3) ℝ) (y w : Fin 3 → ℝ)
    {j k l : Fin 3} (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    (hj : eval y (pderiv j P) ≠ 0) :
    eval y (directionalDerivative w P) = 0 ↔
      w = w k • pivotTangent P j k y + w l • pivotTangent P j l y := by
  have hall : (Finset.univ : Finset (Fin 3)) = {k,l,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hkj, hlj, hkl]
  let g := fun i => eval y (pderiv i P)
  have he : eval y (directionalDerivative w P) = w k*g k + w l*g l + w j*g j := by
    have hki : k ∉ ({l,j} : Finset (Fin 3)) := by simp [hkl, hkj]
    have hli : l ∉ ({j} : Finset (Fin 3)) := by simp [hlj]
    simp only [directionalDerivative, map_sum, map_mul, eval_C]
    rw [hall, Finset.sum_insert hki, Finset.sum_insert hli, Finset.sum_singleton]
    dsimp only [g]
    ring
  have hcore : w j*g j = -(w k*g k+w l*g l) ↔
      w j = -(w k*(g k/g j)+w l*(g l/g j)) := by
    have hs : g j ≠ 0 := hj
    constructor
    · intro hw
      calc
        _ = -(w k*g k+w l*g l)/g j := (eq_div_iff hs).mpr hw
        _ = _ := by ring
    · intro hw
      rw [hw]
      field_simp
  rw [he]
  constructor
  · intro hw
    have hj' : w j = -(w k*(g k/g j)+w l*(g l/g j)) :=
      hcore.mp (by linarith only [hw])
    funext i
    have hi : i ∈ ({k,l,j} : Finset (Fin 3)) := hall ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp [pivotTangent_height P y hkj, pivotTangent_of_ne P y hkl hkj]
    · simp [pivotTangent_height P y hlj, pivotTangent_of_ne P y hkl.symm hlj]
    · simp [pivotTangent, hkj.symm, hlj.symm]
      dsimp only [g] at hj'
      linarith only [hj']
  · intro hw
    have hj' := congrFun hw j
    simp [pivotTangent, hkj.symm, hlj.symm] at hj'
    have h' : w j = -(w k*(g k/g j)+w l*(g l/g j)) := by
      dsimp only [g]
      linarith only [hj']
    linarith only [hcore.mpr h']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_two_contained_graph_fields_of_cubic
    (P : MvPolynomial (Fin 3) ℝ) {j k l : Fin 3} (hkj : k ≠ j) (hlj : l ≠ j) (hkl : k ≠ l)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    (hpivot : ∀ y ∈ U, eval y (pderiv j P) ≠ 0)
    (hA : ∀ y ∈ U, wallHessian P y (pivotTangent P j l y) (pivotTangent P j l y) ≠ 0)
    (hD : ∀ y ∈ U, 0 < (2*wallHessian P y (pivotTangent P j k y) (pivotTangent P j l y))^2 -
      4*wallHessian P y (pivotTangent P j l y) (pivotTangent P j l y) *
        wallHessian P y (pivotTangent P j k y) (pivotTangent P j k y))
    (hc : ∀ y ∈ U, eval y P = 0 → ∀ w,
      eval y (directionalDerivative w P) = 0 → wallHessian P y w w = 0 →
      eval y (directionalDerivative w (directionalDerivative w (directionalDerivative w P))) = 0) :
    ∃ V W : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      (∀ y ∈ U, ContDiffAt ℝ 1 V y ∧ ContDiffAt ℝ 1 W y ∧
        V y k = 1 ∧ W y k = 1 ∧ V y ≠ W y) ∧
      ∀ y ∈ U, eval y P = 0 →
        restrictLine y (V y) P = 0 ∧ restrictLine y (W y) P = 0 := by
  let u := pivotTangent P j k
  let v := pivotTangent P j l
  let ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) k
  have hspan (y : Fin 3 → ℝ) (hy : y ∈ U) (w : Fin 3 → ℝ) :
      eval y (directionalDerivative w P) = 0 ↔ ∃ a b : ℝ, w = a • u y + b • v y := by
    rw [pivotTangent_frame P y w hkj hlj hkl (hpivot y hy)]
    constructor
    · exact fun h => ⟨w k, w l, h⟩
    · rintro ⟨a,b,h⟩
      have ha := congrFun h k
      have hb := congrFun h l
      have ha' : w k = a := by
        simpa [u, v, pivotTangent_height P y hkj, pivotTangent_of_ne P y hkl hkj] using ha
      have hb' : w l = b := by
        simpa [u, v, pivotTangent_height P y hlj, pivotTangent_of_ne P y hkl.symm hlj] using hb
      rw [ha', hb']
      exact h
  exact exists_two_contained_null_fields P u v ℓ hU
    (fun y hy => contDiffAt_pivotTangent P j k y (hpivot y hy))
    (fun y hy => contDiffAt_pivotTangent P j l y (hpivot y hy))
    hspan (fun y _ => ⟨pivotTangent_height P y hkj, pivotTangent_of_ne P y hkl hkj⟩)
    hA hD hc
end Diameter100.AlgebraicGeometry
open Filter Set
open scoped Topology
namespace Diameter100.AlgebraicGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_affine_parameter (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p + s • v) v t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_transverse_level_radius (F : E → ℝ) (hF : ContDiff ℝ 1 F)
    (p v n : E) (hline : ∀ s : ℝ, F (p + s • v) = 0)
    (hgrad : fderiv ℝ F p n ≠ 0) :
    ∃ r > (0 : ℝ), ∀ s t : ℝ, s ∈ Metric.ball (0 : ℝ) r → t ∈ Metric.ball (0 : ℝ) r →
      F (p + s • v + t • n) = 0 → t = 0 := by
  let a := fderiv ℝ F p n
  let d := fun z : ℝ × ℝ => a * fderiv ℝ F (p + z.1 • v + z.2 • n) n
  have hpoint : Continuous (fun z : ℝ × ℝ => p + z.1 • v + z.2 • n) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hd : Continuous d :=
    continuous_const.mul (((hF.continuous_fderiv (by decide)).comp hpoint).clm_apply continuous_const)
  have hpos : 0 < d (0,0) := by
    simpa only [d, a, zero_smul, add_zero, pow_two] using (sq_pos_of_ne_zero hgrad)
  have hnear : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), 0 < d z :=
    hd.continuousAt.eventually (Ioi_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨r, hr, fun s t hs ht hzero => ?_⟩
  let f := fun b : ℝ => a * F (p + s • v + b • n)
  have hf (b : ℝ) : HasDerivAt f (d (s,b)) b := by
    have hder := (hF.differentiable (by decide) (p + s • v + b • n)).hasFDerivAt
    have he := hder.comp_hasDerivAt b (hasDerivAt_affine_parameter (p + s • v) n b)
    exact he.const_mul a
  have hm : StrictMonoOn f (Metric.ball (0 : ℝ) r) := by
    have hc : Convex ℝ (Metric.ball (0 : ℝ) r) := by
      rw [Real.ball_eq_Ioo]
      exact convex_Ioo _ _
    apply strictMonoOn_of_deriv_pos hc
    · exact fun b _ => (hf b).continuousAt.continuousWithinAt
    · intro b hb
      rw [Metric.isOpen_ball.interior_eq] at hb
      rw [(hf b).deriv]
      apply hball (s,b)
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hs) (Metric.mem_ball.mp hb)
  have hft : f t = f 0 := by simp [f, hzero, hline s]
  exact hm.injOn ht (Metric.mem_ball_self hr) hft
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_intersects_contained_line
    (F : E → ℝ) (hF : ContDiff ℝ 1 F) (p v n : E)
    (L S T : E →L[ℝ] ℝ)
    (hplane : ∀ z, L z = 0 → z = S z • v + T z • n)
    (hline : ∀ s : ℝ, F (p + s • v) = 0)
    (hgrad : fderiv ℝ F p n ≠ 0)
    (a b : ℝ → E) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (href : ∃ t : ℝ, p = a 0 + t • b 0) (htrans : L (b 0) ≠ 0)
    (hon : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t : ℝ, F (a s + t • b s) = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t u : ℝ, a s + t • b s = p + u • v := by
  obtain ⟨r, hr, hlevel⟩ := exists_transverse_level_radius F hF p v n hline hgrad
  let τ := fun s : ℝ => (L p - L (a s))/L (b s)
  let ψ := fun s : ℝ => a s + τ s • b s
  have hLb : ContinuousAt (fun s => L (b s)) 0 := L.continuous.continuousAt.comp hb
  have hψc : ContinuousAt ψ 0 :=
    ha.add (((continuousAt_const.sub (L.continuous.continuousAt.comp ha)).div hLb htrans).smul hb)
  have hψ₀ : ψ 0 = p := by
    obtain ⟨t,ht⟩ := href
    have he : τ 0 = t := by
      apply (div_eq_iff htrans).mpr
      rw [ht]
      simp
    exact (congrArg (fun q : ℝ => a 0 + q • b 0) he).trans ht.symm
  have hLnear : ∀ᶠ s in 𝓝 (0 : ℝ), L (b s) ≠ 0 := by
    have hop : IsOpen {z : ℝ | z ≠ 0} := isClosed_singleton.isOpen_compl
    exact hLb.eventually (hop.mem_nhds htrans)
  have hSnear : ∀ᶠ s in 𝓝 (0 : ℝ), S (ψ s - p) ∈ Metric.ball (0 : ℝ) r := by
    have hc : ContinuousAt (fun s => S (ψ s-p)) 0 :=
      S.continuous.continuousAt.comp (hψc.sub continuousAt_const)
    have hm : Metric.ball (0 : ℝ) r ∈ 𝓝 (S (ψ 0 - p)) := by
      rw [hψ₀, sub_self, map_zero]
      exact Metric.ball_mem_nhds _ hr
    exact hc.eventually hm
  have hTnear : ∀ᶠ s in 𝓝 (0 : ℝ), T (ψ s - p) ∈ Metric.ball (0 : ℝ) r := by
    have hc : ContinuousAt (fun s => T (ψ s-p)) 0 :=
      T.continuous.continuousAt.comp (hψc.sub continuousAt_const)
    have hm : Metric.ball (0 : ℝ) r ∈ 𝓝 (T (ψ 0 - p)) := by
      rw [hψ₀, sub_self, map_zero]
      exact Metric.ball_mem_nhds _ hr
    exact hc.eventually hm
  filter_upwards [hon, hLnear, hSnear, hTnear] with s hs hLs hSs hTs
  have hL : L (ψ s - p) = 0 := by
    simp only [ψ, τ, map_sub, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLs]
    abel
  have hz := hplane _ hL
  have hψ : ψ s = p + S (ψ s - p) • v + T (ψ s - p) • n := calc
    ψ s = p + (ψ s - p) := by abel
    _ = _ := (congrArg (fun z => p+z) hz).trans (add_assoc ..).symm
  have hFψ : F (ψ s) = 0 := hs (τ s)
  have ht := hlevel _ _ hSs hTs (by rw [← hψ]; exact hFψ)
  rw [ht, zero_smul, add_zero] at hψ
  exact ⟨τ s, S (ψ s - p), hψ⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normal_derivative_ne_zero_of_transverse_plane
    (g L S T : E →L[ℝ] ℝ) (v w n : E)
    (hplane : ∀ z, L z = 0 → z = S z • v + T z • n)
    (hg : g ≠ 0) (hv : g v = 0) (hw : g w = 0) (hL : L w ≠ 0) : g n ≠ 0 := by
  intro hn
  apply hg
  ext z
  let c := L z/L w
  have hz : L (z-c • w) = 0 := by
    simp only [c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL, sub_self]
  have hz' : g (z-c • w) = 0 := by
    rw [hplane _ hz]
    simp [hv, hn]
  simpa [hw] using hz'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_intersects_contained_graph_line
    (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (p v : Fin 3 → ℝ) {k j r : Fin 3}
    (hkj : k ≠ j) (hkr : k ≠ r) (hjr : j ≠ r)
    (hregular : fderiv ℝ F p ≠ 0) (hline : ∀ s : ℝ, F (p + s • v) = 0)
    (a b : ℝ → Fin 3 → ℝ) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (href : ∃ t : ℝ, p = a 0 + t • b 0)
    (hv : v k = 1) (hw : b 0 k = 1) (hsep : b 0 j ≠ v j)
    (hon : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t : ℝ, F (a s + t • b s) = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t u : ℝ, a s + t • b s = p + u • v := by
  let proj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i
  let L := proj j - v j • proj k
  let S := proj k
  let T := proj r - v r • proj k
  let n : Fin 3 → ℝ := Pi.single r 1
  have hL : L (b 0) ≠ 0 := by
    change b 0 j - v j*b 0 k ≠ 0
    rw [hw, mul_one, sub_ne_zero]
    exact hsep
  have hplane (z : Fin 3 → ℝ) (hz : L z = 0) : z = S z • v + T z • n := by
    change z j-v j*z k = 0 at hz
    have hj : z j = v j*z k := sub_eq_zero.mp hz
    funext i
    have hi : i = k ∨ i = j ∨ i = r := by
      have hcover : ({k,j,r} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simp [hkj, hkr, hjr]
      have hm : i ∈ ({k,j,r} : Finset (Fin 3)) := hcover.symm ▸ Finset.mem_univ i
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    change z i = z k*v i + (z r-v r*z k)*n i
    rcases hi with rfl|rfl|rfl
    · simp [hv, n, hkr]
    · simp only [n, Pi.single_eq_of_ne hjr, mul_zero, add_zero]
      rw [hj, mul_comm]
    · simp only [n, Pi.single_eq_same, mul_one]
      ring
  have htangent (w : Fin 3 → ℝ) (hzero : ∀ s : ℝ, F (p + s • w) = 0) :
      fderiv ℝ F p w = 0 := by
    have hd : HasFDerivAt F (fderiv ℝ F p) (p+(0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact (hF.differentiable (by decide) p).hasFDerivAt
    have hf := hd.comp_hasDerivAt 0 (hasDerivAt_affine_parameter p w 0)
    have hz : (F ∘ (fun s : ℝ => p + s • w)) = (fun _ => 0) := funext hzero
    rw [hz] at hf
    exact hf.deriv.symm.trans (by simp)
  have hw₀ (s : ℝ) : F (p+s • b 0) = 0 := by
    obtain ⟨t, ht⟩ := href
    rw [ht, add_assoc, ← add_smul]
    exact hon.self_of_nhds (t+s)
  have hn := normal_derivative_ne_zero_of_transverse_plane (fderiv ℝ F p) L S T v (b 0) n
    hplane hregular (htangent v hline) (htangent (b 0) hw₀) hL
  exact eventually_intersects_contained_line F hF p v n L S T hplane hline hn a b ha hb href hL hon
end Diameter100.AlgebraicGeometry
open MvPolynomial
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quadratic_zero_on_line_of_three_points
    (Q : MvPolynomial (Fin 3) ℝ) (hQ : Q.totalDegree ≤ 2) (a b : Fin 3 → ℝ)
    {s t u : ℝ} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hs : eval (fun i => a i+s*b i) Q = 0)
    (ht : eval (fun i => a i+t*b i) Q = 0)
    (hu : eval (fun i => a i+u*b i) Q = 0) :
    ∀ x : ℝ, eval (fun i => a i+x*b i) Q = 0 := by
  rcases OMA.line_wall_dichotomy Q a b with hall|hcount
  · exact hall
  · let Z : Finset ℝ := {s,t,u}
    have hz : ∀ x ∈ Z, eval (fun i => a i+x*b i) Q = 0 := by
      intro x hx
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    have hZ : Z.card = 3 := by simp [Z, hst, hsu, htu]
    exact False.elim (by have he := (hcount Z hz).trans hQ; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quadratic_containing_three_lines (a b : Fin 3 → Fin 3 → ℝ) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      ∀ i : Fin 3, ∀ t : ℝ, eval (fun k => a i k + t*b i k) Q = 0 := by
  let V := restrictTotalDegree (Fin 3) ℝ 2
  let T : V →ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) :=
    { toFun := fun P it => eval (fun k => a it.1 k+(it.2.val : ℝ)*b it.1 k) P.1
      map_add' := by intro P Q; funext it; simp
      map_smul' := by intro c P; funext it; simp [Algebra.smul_def] }
  have hfin : Module.finrank ℝ (Fin 3 × Fin 3 → ℝ) < Module.finrank ℝ V := by
    rw [finrank_polynomials_degree_le]
    simp
    decide
  have hk : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
  obtain ⟨P,hP,hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he : T P = 0 := LinearMap.mem_ker.mp hP
  have hdeg : P.1.totalDegree ≤ 2 := (mem_restrictTotalDegree _ _ _).mp P.2
  have hval (i j : Fin 3) :
      eval (fun k => a i k+(j.val : ℝ)*b i k) P.1 = 0 := congrFun he (i,j)
  refine ⟨P.1, fun hz => hPne (Subtype.ext hz), hdeg, fun i => ?_⟩
  apply quadratic_zero_on_line_of_three_points P.1 hdeg (a i) (b i)
    (s := 0) (t := 1) (u := 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa using hval i 0
  · simpa using hval i 1
  · exact hval i 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_quadratic_containing_transversals (a b : Fin 3 → Fin 3 → ℝ)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ s t : ℝ,
      (fun k => a i k+s*b i k) ≠ (fun k => a j k+t*b j k)) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 2 ∧
      ∀ A B : Fin 3 → ℝ, (∀ i : Fin 3, ∃ s t : ℝ,
        (fun k => A k+s*B k) = (fun k => a i k+t*b i k)) →
        ∀ u : ℝ, eval (fun k => A k+u*B k) Q = 0 := by
  obtain ⟨Q,hQ,hdeg,hzero⟩ := exists_quadratic_containing_three_lines a b
  refine ⟨Q,hQ,hdeg,?_⟩
  intro A B hinter
  choose s t hi using hinter
  have hinj : Function.Injective s := by
    intro i j h
    by_contra hne
    exact hdisj i j hne (t i) (t j) (by
      rw [← hi i, ← hi j, h])
  have ht (i : Fin 3) : eval (fun k => A k+s i*B k) Q = 0 := by
    rw [hi i]
    exact hzero i (t i)
  exact quadratic_zero_on_line_of_three_points Q hdeg A B
    (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hinj.ne (by decide : (1 : Fin 3) ≠ 2)) (ht 0) (ht 1) (ht 2)
end Diameter100.AlgebraicGeometry
open MvPolynomial Filter Set
open scoped Topology
namespace Diameter100.AlgebraicGeometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_nhds_zero_infinite {S : Set ℝ} (hS : S ∈ 𝓝 (0 : ℝ)) : S.Infinite := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hS
  refine (Ioo_infinite (show (0 : ℝ)-r < 0+r by linarith)).mono ?_
  rw [← Real.ball_eq_Ioo]
  exact hball
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_zero_on_restrictLine_zero (P : MvPolynomial (Fin 3) ℝ)
    (a b : Fin 3 → ℝ) (h : restrictLine a b P = 0) (t : ℝ) :
    eval (a+t • b) P = 0 := by
  rw [show (a+t • b) = (fun i => a i+t*b i) by rfl, ← eval_restrictLine, h, Polynomial.eval_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_le_two_of_local_double_ruling
    (P : MvPolynomial (Fin 3) ℝ) (hP : Prime P) (k : Fin 3)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U) (h₀ : eval x P = 0)
    (V W : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hfields : ∀ y ∈ U, ContinuousAt V y ∧ ContinuousAt W y ∧ V y k = 1 ∧ W y k = 1 ∧ V y ≠ W y)
    (hregular : ∀ y ∈ U, eval y P = 0 → fderiv ℝ (fun z : Fin 3 → ℝ => eval z P) y ≠ 0)
    (hline : ∀ y ∈ U, eval y P = 0 → restrictLine y (V y) P = 0 ∧ restrictLine y (W y) P = 0) :
    P.totalDegree ≤ 2 := by
  by_contra hd
  have hdegree : 2 < P.totalDegree := by omega
  obtain ⟨hV,hW,hVk,hWk,hVW⟩ := hfields x hx
  let w := W x
  let v := V x
  let ref := fun t : ℝ => x+t • w
  let B := V ∘ ref
  have hrefc : ContinuousAt ref 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have href₀ : ref 0 = x := by simp [ref]
  have hBc : ContinuousAt B 0 := ContinuousAt.comp (href₀.symm ▸ hV) hrefc
  have hrefzero (t : ℝ) : eval (ref t) P = 0 :=
    eval_zero_on_restrictLine_zero P x w (hline x hx h₀).2 t
  let S := {t : ℝ | ref t ∈ U ∧ B t ≠ w}
  have hS : S ∈ 𝓝 (0 : ℝ) :=
    (hrefc.eventually (hU.mem_nhds (href₀.symm ▸ hx))).and
      (hBc.eventually (isClosed_singleton.isOpen_compl.mem_nhds
        (show B 0 ≠ w by simpa only [B, Function.comp_apply, href₀, w] using hVW)))
  have hR (t : ℝ) (ht : t ∈ S) (s : ℝ) : eval (ref t+s • B t) P = 0 :=
    eval_zero_on_restrictLine_zero P (ref t) (B t) (hline _ ht.1 (hrefzero t)).1 s
  obtain ⟨c,hc,hdisj⟩ := exists_three_disjoint_contained_graph_lines P hP (by omega)
    S (real_nhds_zero_infinite hS) k x w B hWk
    (fun t ht => ⟨(hfields _ ht.1).2.2.1,ht.2⟩) hR
  let p := fun i => ref (c i)
  let q := fun i => B (c i)
  obtain ⟨Q,hQ,hQd,htrans⟩ := exists_quadratic_containing_transversals p q hdisj
  have hPQ : ¬ P ∣ Q := by
    rintro ⟨C,hC⟩
    have hc₀ : C ≠ 0 := fun he => hQ (by simp [hC,he])
    rw [hC, totalDegree_mul_of_isDomain hP.ne_zero hc₀] at hQd
    omega
  let a := fun s : ℝ => x+s • v
  let b := W ∘ a
  have ha : ContinuousAt a 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have ha₀ : a 0 = x := by simp [a]
  have hb₀ : b 0 = w := by simp only [b, Function.comp_apply, ha₀, w]
  have hb : ContinuousAt b 0 := ContinuousAt.comp (ha₀.symm ▸ hW) ha
  have hstay : ∀ᶠ s in 𝓝 (0 : ℝ), a s ∈ U := ha.eventually (hU.mem_nhds (ha₀.symm ▸ hx))
  have haz (s : ℝ) : eval (a s) P = 0 :=
    eval_zero_on_restrictLine_zero P x v (hline x hx h₀).1 s
  have hbz {s : ℝ} (hs : a s ∈ U) (t : ℝ) : eval (a s+t • b s) P = 0 :=
    eval_zero_on_restrictLine_zero P (a s) (b s) (hline _ hs (haz s)).2 t
  have havoid : ∀ᶠ s in 𝓝 (0 : ℝ), b s ≠ v :=
    hb.eventually (isClosed_singleton.isOpen_compl.mem_nhds
      (show b 0 ≠ v by rw [hb₀]; exact hVW.symm))
  have hmeet (i : Fin 3) : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ t u : ℝ,
      a s+t • b s = p i+u • q i := by
    have hq : q i k = 1 := (hfields _ (hc i).1).2.2.1
    have hneq : b 0 ≠ q i := by simpa only [hb₀, q] using (hc i).2.symm
    obtain ⟨j,hj⟩ : ∃ j, b 0 j ≠ q i j := by
      by_contra! H
      exact hneq (funext H)
    have hbk : b 0 k = 1 := by simpa only [hb₀, w] using hWk
    have hkj : k ≠ j := by rintro rfl; exact hj (hbk.trans hq.symm)
    have hthird : ∀ k j : Fin 3, k ≠ j → ∃ r : Fin 3, k ≠ r ∧ j ≠ r := by decide
    obtain ⟨r,hkr,hjr⟩ := hthird k j hkj
    apply eventually_intersects_contained_graph_line
      (fun y => eval y P) (contDiff_wall_eval P) (p i) (q i) hkj hkr hjr
      (hregular _ (hc i).1 (hrefzero (c i))) (hR _ (hc i))
      a b ha hb ⟨c i, by simp only [p, ref, ha₀, hb₀]⟩ hq hbk hj
    exact hstay.mono (fun s hs t => hbz hs t)
  let J := {s : ℝ | a s ∈ U ∧ b s ≠ v ∧ ∀ i : Fin 3, ∃ t u : ℝ,
    a s+t • b s = p i+u • q i}
  have hJ : J ∈ 𝓝 (0 : ℝ) := hstay.and (havoid.and (eventually_all.mpr hmeet))
  have hfin : J.Finite := by
    apply finite_graph_family_on_two_walls J k a b
      (fun s hs => (hfields _ hs.1).2.2.2.1)
      (graph_family_through_line_injective J k x v b hVk (fun s hs => hs.2.1)) P Q hP hPQ
    intro s hs t
    exact ⟨hbz hs.1 t, htrans (a s) (b s) hs.2.2 t⟩
  exact (real_nhds_zero_infinite hJ) hfin
end Diameter100.AlgebraicGeometry

