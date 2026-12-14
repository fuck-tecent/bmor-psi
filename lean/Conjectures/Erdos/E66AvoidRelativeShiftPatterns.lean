import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.E66AvoidRelativeShiftPatterns : (by
  classical
  exact ∀ (q m r : ℕ), 1 ≤ r → r ≤ m →
    ∀ B : Fin m → Finset (ZMod (q + 1)),
      let patterns := fun I : Finset (Fin m) =>
        ((Finset.univ : Finset (Fin m → ZMod (q + 1))).filter
          (fun b => ∀ i ∈ I, b i ∈ B i)).image
          (fun b (u : Fin m × Fin m) =>
            if u.1 ∈ I ∧ u.2 ∈ I then b u.1 - b u.2 else 0)
      (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (patterns I).card) <
        (q + 1) ^ (r - 1) →
      ∃ t : Fin m → ZMod (q + 1), ∀ z : ZMod (q + 1),
        ((Finset.univ : Finset (Fin m)).filter (fun i => z - t i ∈ B i)).card < r) := by
  classical
  intro q m r hr hrm B patterns hsum
  let mat : Finset (Fin m) → (Fin m → ZMod (q + 1)) → (Fin m × Fin m → ZMod (q + 1)) :=
    fun I t u => if u.1 ∈ I ∧ u.2 ∈ I then t u.2 - t u.1 else 0
  let hit : Finset (Fin m) → Finset (Fin m → ZMod (q + 1)) :=
    fun I => (Finset.univ : Finset (Fin m → ZMod (q + 1))).filter (fun t => mat I t ∈ patterns I)
  let bad : Finset (Fin m → ZMod (q + 1)) :=
    (Finset.univ : Finset (Fin m → ZMod (q + 1))).filter (fun t =>
      ∃ z : ZMod (q + 1), r ≤ ((Finset.univ : Finset (Fin m)).filter (fun i => z - t i ∈ B i)).card)
  have hbad_sub :
      bad ⊆ ((Finset.univ : Finset (Fin m)).powersetCard r).biUnion hit := by
    intro t ht
    have hmem := (Finset.mem_filter.mp ht).2
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hz
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ t, ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i => z - t i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      exact (Finset.mem_filter.mp (hIsub hi)).2
    · funext u
      dsimp only [mat]
      by_cases hu : u.1 ∈ I ∧ u.2 ∈ I
      · simp only [hu, ↓reduceIte]
        ring
      · simp only [hu, ↓reduceIte]
  have hhit_card :
      ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        (hit I).card ≤ (patterns I).card * (q + 1) ^ (m - r + 1) := by
    intro I hI
    have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hIne
    let K : Finset (Fin m) := insert i₀ (Finset.univ \ I)
    have hi₀_not : i₀ ∉ (Finset.univ : Finset (Fin m)) \ I := by
      simp [hi₀]
    have hKcard : K.card = m - r + 1 := by
      have hsdiff : ((Finset.univ : Finset (Fin m)) \ I).card = m - r := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIcard]
      rw [Finset.card_insert_of_notMem hi₀_not, hsdiff]
    let f : (Fin m → ZMod (q + 1)) →
        (Fin m × Fin m → ZMod (q + 1)) × ({k : Fin m // k ∈ K} → ZMod (q + 1)) :=
      fun t => (mat I t, fun k => t k.1)
    have hfinj : Function.Injective f := by
      intro t₁ t₂ hft
      have hmat : mat I t₁ = mat I t₂ := congrArg Prod.fst hft
      have hrest : (fun k : {k : Fin m // k ∈ K} => t₁ k.1) = fun k => t₂ k.1 :=
        congrArg Prod.snd hft
      have hi₀K : i₀ ∈ K := Finset.mem_insert_self i₀ _
      have ht₀ : t₁ i₀ = t₂ i₀ := congrFun hrest ⟨i₀, hi₀K⟩
      funext j
      by_cases hj : j ∈ I
      · have heq := congrFun hmat (i₀, j)
        simp only [mat, hi₀, hj, and_self, ite_true] at heq
        have hsub : t₁ j = (t₁ j - t₁ i₀) + t₁ i₀ := by ring
        have hsub2 : t₂ j = (t₂ j - t₂ i₀) + t₂ i₀ := by ring
        rw [hsub, hsub2, heq, ht₀]
      · have hjK : j ∈ K := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
        exact congrFun hrest ⟨j, hjK⟩
    let target : Finset ((Fin m × Fin m → ZMod (q + 1)) × ({k : Fin m // k ∈ K} → ZMod (q + 1))) :=
      patterns I ×ˢ (Finset.univ : Finset ({k : Fin m // k ∈ K} → ZMod (q + 1)))
    have hmaps : ∀ t ∈ hit I, f t ∈ target := by
      intro t ht
      rw [Finset.mem_product]
      exact ⟨(Finset.mem_filter.mp ht).2, Finset.mem_univ _⟩
    have hle : (hit I).card ≤ target.card :=
      Finset.card_le_card_of_injOn f hmaps (fun x _ y _ hxy => hfinj hxy)
    have htarget : target.card = (patterns I).card * (q + 1) ^ (m - r + 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun,
        ZMod.card (q + 1), Fintype.card_coe, hKcard]
    rw [← htarget]
    exact hle
  have hbad_lt : bad.card < (Finset.univ : Finset (Fin m → ZMod (q + 1))).card := by
    have h1 : bad.card ≤ (((Finset.univ : Finset (Fin m)).powersetCard r).biUnion hit).card :=
      Finset.card_le_card hbad_sub
    have h2 : (((Finset.univ : Finset (Fin m)).powersetCard r).biUnion hit).card ≤
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (hit I).card :=
      Finset.card_biUnion_le
    have h3 : (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (hit I).card) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (patterns I).card * (q + 1) ^ (m - r + 1) :=
      Finset.sum_le_sum hhit_card
    have h4 : (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (patterns I).card * (q + 1) ^ (m - r + 1)) =
        (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (patterns I).card) *
          (q + 1) ^ (m - r + 1) := by
      rw [Finset.sum_mul]
    have hpos : 0 < (q + 1) ^ (m - r + 1) := Nat.pow_pos (Nat.succ_pos q)
    have h5 : (∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r, (patterns I).card) *
          (q + 1) ^ (m - r + 1) < (q + 1) ^ (r - 1) * (q + 1) ^ (m - r + 1) :=
      Nat.mul_lt_mul_of_pos_right hsum hpos
    have h6 : (q + 1) ^ (r - 1) * (q + 1) ^ (m - r + 1) = (q + 1) ^ m := by
      rw [← pow_add]
      congr 1
      omega
    have huniv : (Finset.univ : Finset (Fin m → ZMod (q + 1))).card = (q + 1) ^ m := by
      rw [Finset.card_univ, Fintype.card_pi_const, ZMod.card (q + 1)]
    omega
  obtain ⟨t, _, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨t, ?_⟩
  intro z
  by_contra hge
  apply htnot
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ t, ⟨z, by omega⟩⟩
