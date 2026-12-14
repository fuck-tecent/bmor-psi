import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Erdos.E1191DisjointModularShortLagBudgets : (by
  classical
  exact ∀ (H n : ℕ) (B A : Finset ℕ) (w : ℕ → ℕ)
    (pool : Fin n → Finset ℕ) (modulus penalty : Fin n → ℕ),
    let pairs := fun (S : Finset ℕ) =>
      (S.product S).filter (fun z => z.1 < z.2)
    let lag := fun (z : ℕ × ℕ) => z.2 - z.1
    let old := (pairs B).image lag
    let available := (Finset.Icc 1 H).filter (fun d => d ∉ old)
    let newPairs := (pairs A).filter (fun z => lag z ≤ H ∧ ¬ (z.1 ∈ B ∧ z.2 ∈ B))
    let used := fun i => (newPairs.filter (fun z => lag z ∈ pool i)).card
    let missed := fun i => ((pool i).card - used i) % modulus i
    B ⊆ A →
    Set.InjOn lag (pairs A : Set (ℕ × ℕ)) →
    Pairwise (fun i j => Disjoint (pool i) (pool j)) →
    (∀ i, 2 ≤ modulus i ∧ pool i ⊆ available) →
    (∀ (i : Fin n) (J : Finset ℕ), J ⊆ pool i → J.card = missed i →
      penalty i ≤ J.sum w) →
    newPairs.sum (fun z => w (lag z)) + Finset.univ.sum penalty ≤ available.sum w) := by
  classical
  intro H n B A w pool modulus penalty pairs lag old available newPairs used missed
    hBA hlag_inj hpool_disj hpool_spec hpen
  have hnew_sub_pairs : newPairs ⊆ pairs A := Finset.filter_subset _ _
  have hlag_inj_new : Set.InjOn lag (newPairs : Set (ℕ × ℕ)) :=
    hlag_inj.mono (fun _ hx => hnew_sub_pairs hx)
  let usedSet : Finset ℕ := newPairs.image lag
  have husedSet_sub : usedSet ⊆ available := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨z, hz, rfl⟩
    have hz_pair : z ∈ pairs A := (Finset.mem_filter.mp hz).1
    have hz_cond : lag z ≤ H ∧ ¬ (z.1 ∈ B ∧ z.2 ∈ B) := (Finset.mem_filter.mp hz).2
    have hz_lt : z.1 < z.2 := (Finset.mem_filter.mp hz_pair).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by change 1 ≤ z.2 - z.1; omega, hz_cond.1⟩, ?_⟩
    intro hold
    rcases Finset.mem_image.mp hold with ⟨z', hz', hEq⟩
    have hz'_prod : z' ∈ B.product B := (Finset.mem_filter.mp hz').1
    have hz'_lt : z'.1 < z'.2 := (Finset.mem_filter.mp hz').2
    have hz'_B1 : z'.1 ∈ B := (Finset.mem_product.mp hz'_prod).1
    have hz'_B2 : z'.2 ∈ B := (Finset.mem_product.mp hz'_prod).2
    have hz'_pairsA : z' ∈ pairs A :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBA hz'_B1, hBA hz'_B2⟩, hz'_lt⟩
    have hzz' : z' = z := hlag_inj hz'_pairsA hz_pair hEq
    subst hzz'
    exact hz_cond.2 ⟨hz'_B1, hz'_B2⟩
  have hsum_new : newPairs.sum (fun z => w (lag z)) = usedSet.sum w :=
    (Finset.sum_image (fun x hx y hy hxy => hlag_inj_new hx hy hxy)).symm
  let rem : Fin n → Finset ℕ := fun i => pool i \ usedSet
  have hpen_le : ∀ i : Fin n, penalty i ≤ (rem i).sum w := by
    intro i
    have hinter_eq : pool i ∩ usedSet = (newPairs.filter (fun z => lag z ∈ pool i)).image lag := by
      ext d
      simp only [Finset.mem_inter, usedSet, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hd_pool, z, hz_new, rfl⟩
        exact ⟨z, ⟨hz_new, hd_pool⟩, rfl⟩
      · rintro ⟨z, ⟨hz_new, hz_pool⟩, rfl⟩
        exact ⟨hz_pool, z, hz_new, rfl⟩
    have hinter_card : (pool i ∩ usedSet).card = used i := by
      rw [hinter_eq]
      exact Finset.card_image_of_injOn
        (hlag_inj_new.mono (fun _ hx => (Finset.mem_filter.mp hx).1))
    have hrem_card : (rem i).card = (pool i).card - used i := by
      have hsplit := Finset.card_sdiff_add_card_inter (pool i) usedSet
      dsimp only [rem]
      omega
    have hmissed_le : missed i ≤ (rem i).card := by
      rw [hrem_card]
      exact Nat.mod_le ((pool i).card - used i) (modulus i)
    rcases Finset.exists_subset_card_eq hmissed_le with ⟨J, hJ_sub, hJ_card⟩
    have hJ_pool : J ⊆ pool i := hJ_sub.trans Finset.sdiff_subset
    have h1 : penalty i ≤ J.sum w := hpen i J hJ_pool hJ_card
    have h2 : J.sum w ≤ (rem i).sum w := Finset.sum_le_sum_of_subset hJ_sub
    omega
  have hsum_pen_le : Finset.univ.sum penalty ≤ Finset.univ.sum (fun i => (rem i).sum w) :=
    Finset.sum_le_sum (fun i _ => hpen_le i)
  have hrem_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) rem := by
    intro i _ j _ hij
    exact (hpool_disj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  have hbiU_sum : Finset.univ.sum (fun i => (rem i).sum w) = (Finset.univ.biUnion rem).sum w :=
    (Finset.sum_biUnion hrem_disj).symm
  have hbiU_sub : Finset.univ.biUnion rem ⊆ available \ usedSet := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨i, _, hdi⟩
    rcases Finset.mem_sdiff.mp hdi with ⟨hdp, hdu⟩
    exact Finset.mem_sdiff.mpr ⟨(hpool_spec i).2 hdp, hdu⟩
  have hbiU_le : (Finset.univ.biUnion rem).sum w ≤ (available \ usedSet).sum w :=
    Finset.sum_le_sum_of_subset hbiU_sub
  have htotal : (available \ usedSet).sum w + usedSet.sum w = available.sum w :=
    Finset.sum_sdiff husedSet_sub
  omega
