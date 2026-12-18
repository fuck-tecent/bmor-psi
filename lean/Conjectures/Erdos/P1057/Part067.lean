import Conjectures.Erdos.P1057.Part066

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_grouped_actual_comparison
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c κ s z v D : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hz : 0 ≤ z) (hD : 0 ≤ D) :
    let A₀ := D + 2 * (s + 1)
    let q := 2 * κ + (s + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type u} [Fintype G] [DecidableEq G]
      {I : G → Type u} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    (∀ g, 0 < V g) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, L ^ (-v) ≤ V g) →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ (probes tails : ∀ g, Finset (I g)),
    (∀ g, Disjoint (probes g) (tails g)) →
    ∀ m ell : ℕ, 0 < m →
    (∀ g, (probes g).card = m) → (∀ g, (tails g).card = ell) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ active : Finset (Sigma I), activeᶜ = univ.sigma tails →
    (∀ U ∈ cleanNonemptySubsets (r.sigma probes) ∪ cleanNonemptySubsets (t.sigma probes),
      ∀ a : (∀ i : U, P i.1.1), Real.log (∏ i : U, (a i).val : ℕ) ≤ L ^ s) →
    (∀ U ∈ cleanNonemptySubsets (r.sigma probes) ∪ cleanNonemptySubsets (t.sigma probes),
      ∀ n : ℕ, (∑ a ∈ univ.filter (fun a : (∀ i : U, P i.1.1) => (∏ i : U, (a i).val : ℕ) = n),
        finiteProductWeight (physicalLabelLaw (P := fun i : U => P i.1.1) (fun i => V i.1.1)) a)
          ≤ L ^ κ / (n : ℝ)) →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : (∀ g, I g → P g) → ℂ,
    (∀ a, finiteGroupSlotSymmetric a f) → (∀ a, finiteGroupSlotSymmetric a g) →
    let kept := fun U : Finset (Sigma I) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f)
        (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (r.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f)
            (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma probes).card + (t.sigma probes).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  intro A₀ q w x
  filter_upwards [eventually_prime_arbitrary_test_comparison.{u} hZ c κ s z v D hc hκ hs hz hD,
    eventually_gt_atTop (0 : ℝ)] with L hcomp hL
  intro Q h ξ G _ _ I _ _ P V hV hP hmass hVlower hband probes tails hpt
    m ell hm hp ht r t hrt active hactive hlog hatom ζ Θ hζ f g hf hg kept
  apply prime_grouped_block_bound_of_free_tuple_estimates P V hV
    (fun a p hp => (hP a p hp).1.pos) hmass probes tails hpt m ell hm hp ht
    r t hrt active hactive Q h kept kept ζ Θ f g hf hg (L ^ (-D)) (by positivity)
  intro A hA B hB α fA gB
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr ((clean_mem_nonempty_subsets _ _).mp hA).1
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr ((clean_mem_nonempty_subsets _ _).mp hB).1
  obtain ⟨a₀, a₁, hPa, ha₀, ha₁⟩ := hband a.1
  obtain ⟨b₀, b₁, hPb, hb₀, hb₁⟩ := hband b.1
  have he := hcomp (fun i : A => P i.1.1) (fun i => V i.1.1) ⟨a, ha⟩
    (fun i : B => P i.1.1) (fun i => V i.1.1) ⟨b, hb⟩
    (fun i => hV i.1.1) (fun i => hV i.1.1)
    (fun i => hP i.1.1) (fun i => hP i.1.1)
    (fun i => hmass i.1.1) (fun i => hmass i.1.1)
    (hVlower a.1) (hVlower b.1) a₀ a₁ b₀ b₁ hPa hPb ha₀ ha₁ hb₀ hb₁
    (hlog A (mem_union_left _ hA)) (hlog B (mem_union_right _ hB))
    (hatom A (mem_union_left _ hA)) (hatom B (mem_union_right _ hB)) fA gB α ζ hζ
  have hEA : 0 ≤ ∑ a : (∀ i : A, P i.1.1),
      finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1.1) (fun i => V i.1.1)) a *
        ‖fA a‖ ^ 2 := by
    apply sum_nonneg
    intro a _
    apply mul_nonneg _ (sq_nonneg _)
    exact prod_nonneg (fun i _ => physical_label_law_nonneg (P := fun i : A => P i.1.1) (fun i : A => V i.1.1)
      (fun i => (hV i.1.1).le) i (a i))
  dsimp only at he
  rw [Real.sqrt_mul hEA] at he
  simpa only [finiteTwoKernelPairingError, finiteWeightedEnergy, mul_assoc] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_grouped_disjoint_pool_comparison
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type u} [Fintype G] [DecidableEq G]
      {I : G → Type u} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ (probes tails : ∀ g, Finset (I g)),
    (∀ g, Disjoint (probes g) (tails g)) →
    ∀ ell : ℕ,
    (∀ g, (probes g).card = m) → (∀ g, (tails g).card = ell) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ active : Finset (Sigma I), activeᶜ = univ.sigma tails →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : (∀ g, I g → P g) → ℂ,
    (∀ a, finiteGroupSlotSymmetric a f) → (∀ a, finiteGroupSlotSymmetric a g) →
    let kept := fun U : Finset (Sigma I) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f)
        (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (r.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f)
            (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma probes).card + (t.sigma probes).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  intro κ s' A₀ q w x
  have hκ : 0 ≤ a * Real.log (primeFiberFactorBound v m) :=
    mul_nonneg ha (Real.log_nonneg (one_le_primeFiberFactorBound v m))
  filter_upwards [eventually_prime_grouped_actual_comparison.{u} hZ c
    (a * Real.log (primeFiberFactorBound v m)) (s + ε) z 1 D hc hκ
    (add_nonneg hs hε.le) hz hD,
    eventually_prime_subset_product_log_rpow a s ε m hs hε,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / v)]
    with L hcomp hlogs hL hlarge
  intro Q h ξ G _ _ I _ _ P V hdisj hP hmass hV hlog hcard hband
    probes tails hpt ell hp ht r t hrt active hactive ζ Θ hζ f g hf hg kept
  have hVpos (g : G) : 0 < V g := hv.trans_le (hV g)
  have hVlower (g : G) : L ^ (-1 : ℝ) ≤ V g := by
    have hb := one_div_le_one_div_of_le (one_div_pos.mpr hv) hlarge
    have hb' : 1 / L ≤ v := by simpa only [one_div_one_div] using hb
    simpa only [Real.rpow_neg_one, one_div] using hb'.trans (hV g)
  have hprime (g : G) (p : ℕ) (hp : p ∈ P g) : p.Prime := (hP g p hp).1
  have hpos (g : G) (p : ℕ) (hp : p ∈ P g) : 0 < p := (hprime g p hp).pos
  have hm' (g : G) : (probes g).card ≤ m := (hp g).le
  apply hcomp P V hVpos hP hmass hVlower hband probes tails hpt m ell hm hp ht
    r t hrt active hactive ?_ ?_ ζ Θ hζ f g hf hg
  · intro U hU b
    rcases mem_union.mp hU with hU | hU
    · exact hlogs P r probes hm' hpos hlog hcard U
        ((clean_mem_nonempty_subsets _ _).mp hU).2 b
    · exact hlogs P t probes hm' hpos hlog hcard U
        ((clean_mem_nonempty_subsets _ _).mp hU).2 b
  · intro U hU n
    rcases mem_union.mp hU with hU | hU
    · exact prime_subset_physical_atom_rpow P V hprime hdisj r probes m hv hL hV hm'
        hcard U ((clean_mem_nonempty_subsets _ _).mp hU).2 n
    · exact prime_subset_physical_atom_rpow P V hprime hdisj t probes m hv hL hV hm'
        hcard U ((clean_mem_nonempty_subsets _ _).mp hU).2 n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_disjoint_pool_comparison
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : RepeatedBigLists P J ell → ℂ,
    f ∈ repeatedBigSymmetricSubspace → g ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
        (repeatedBigPrimeRawRow P V ζ Θ) f g -
      ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
            (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (repeatedBigActiveMass V (fun _ _ => 1)) f) *
        Real.sqrt (finiteWeightedEnergy (repeatedBigActiveMass V (fun _ _ => 1)) g) := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_prime_grouped_disjoint_pool_comparison.{0}
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm] with L hcomp
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ f g hf hg slots kept
  have hVpos (j : G) : 0 < V j := hv.trans_le (hV j)
  have hPpos (j : G) (p : ℕ) (hp : p ∈ P j) : 0 < p := (hP j p hp).1.pos
  have hμ (j : G) (p : P j) : physicalLabelLaw V j p ≠ 0 := by
    unfold physicalLabelLaw
    apply div_ne_zero one_ne_zero
    exact mul_ne_zero (hVpos j).ne' (by exact_mod_cast (hPpos j p.val p.property).ne')
  have hslots (j : G) : Disjoint (slots j) (repeatedBigPrimeTailSlots J ell) := by
    apply disjoint_left.mpr
    intro i hi ht
    rcases mem_map.mp hi with ⟨k, _, rfl⟩
    rcases mem_map.mp ht with ⟨l, _, he⟩
    cases he
  have hcount (j : G) : (slots j).card = m := by
    simpa only [slots, card_map] using hp j
  have htailcount (j : G) : (repeatedBigPrimeTailSlots J ell).card = ell := by
    simp only [repeatedBigPrimeTailSlots, card_map, card_univ, Fintype.card_fin]
  have hbound := hcomp P V hdisj hP hmass hV hlog hcard hband slots
    (fun _ => repeatedBigPrimeTailSlots J ell) hslots ell hcount htailcount
    r t hrt (repeatedBigFlatActive J ell) (repeatedBigPrimeTailSlots_compl J ell)
    ζ Θ hζ f g ((repeated_big_symmetric_iff_group_slot_symmetric f).mp hf)
      ((repeated_big_symmetric_iff_group_slot_symmetric g).mp hg)
  have hraw := repeated_big_prime_raw_pairing P V
    (fun j => physical_label_law_sum V j (hVpos j) (hmass j)) hμ ζ Θ f g
  change cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
    (repeatedBigPrimeRawRow P V ζ Θ) f g = _ at hraw
  have hsub (u : Finset G) : u.sigma slots ⊆ repeatedBigFlatActive J ell := by
    rintro ⟨j, i⟩ hi
    rcases mem_map.mp (mem_sigma.mp hi).2 with ⟨k, _, rfl⟩
    exact repeatedBigFlatActive_mem_inl J ell j k
  have hrt' : Disjoint (r.sigma slots) (t.sigma slots) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp hrt (mem_sigma.mp hi).1 (mem_sigma.mp hj).1
  have hpair (A : Finset (RepeatedBigFlatIndex G J ell))
      (hA : A ∈ cleanNonemptySubsets (r.sigma slots))
      (B : Finset (RepeatedBigFlatIndex G J ell))
      (hB : B ∈ cleanNonemptySubsets (t.sigma slots)) :
      cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
          (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g =
        cleanKernelPairing
          (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
          (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
            (fun i => V i.1) (repeatedBigFlatActive J ell) Q h kept kept ζ Θ A B)
          (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) f)
          (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) g) := by
    have ha := ((clean_mem_nonempty_subsets _ _).mp hA).2
    have hb := ((clean_mem_nonempty_subsets _ _).mp hB).2
    simpa only [finiteGroupedTailTest, repeatedBigPrimeTailSlots_compl] using
      repeated_big_prime_comparison_pairing_tail_eq P V hVpos hPpos hmass A B
        (ha.trans (hsub r)) (hb.trans (hsub t)) (hrt'.mono ha hb)
        Q h kept kept ζ Θ f g
  have hsum :
      (∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
            (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g) =
      ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing
            (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
            (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
              (fun i => V i.1) (repeatedBigFlatActive J ell) Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) f)
            (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) g) := by
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro B hB
    rw [hpair A hA B hB]
  rw [hraw, hsum, repeated_big_active_mass_product V]
  exact hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_projected_norm_le
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ u : RepeatedBigLists P J ell → ℂ, u ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun source => ∑ target,
        repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ source target * u target)) ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) u := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_repeated_big_prime_disjoint_pool_comparison
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm, eventually_gt_atTop (0 : ℝ)] with L hcomp hL
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu slots kept
  apply repeated_big_kernel_norm_le_of_bilinear V (fun j => (hv.trans_le (hV j)).le)
    (repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ) (by positivity) _ u hu
  intro f g hf hg
  rw [repeated_big_prime_difference_pairing]
  exact hcomp J ell P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt ζ Θ hζ f g hf hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_character_discrepancy (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a S T Bsave : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_prime_proxy_mellin_difference_bound ha hS hT hprecision,
    eventually_prime_logarithmic_proxy_principal_identity ha S T,
    eventually_prime_interval_mellin_power_bound hZ ha hT (Bsave+1),
    eventually_prime_logarithmic_proxy_mellin_power_bound ha hS hT (Bsave+1),
    eventually_ge_atTop (2 : ℝ)] with L hprincipal hidentity hprime hproxy hL2
  have hL : 0 < L := by linarith
  intro Y hY r hr χ hrT v hv m n hmn hYm hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  by_cases hχ : χ = 1
  · subst χ
    have heq : (∑ i ∈ Ioc m n,
        (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*(1 : DirichletCharacter ℂ r) (i : ZMod r)) =
        ∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i := by
      apply sum_congr rfl
      intro i hi
      have hiY : Real.exp (a*L) ≤ (i : ℝ) := hY.trans (hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1))
      have hiid := hidentity i hiY r hrpos hrT
      calc
        _ = ((((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            (1 : DirichletCharacter ℂ r) (i : ZMod r))*harmonicMellinWeight v i := by ring
        _ = _ := by rw [hiid]
    rw [heq]
    exact hprincipal Y hY v hv m n hmn hYm hn
  · have hp := hprime Y hY r hrpos hrT χ hχ v hv m n hmn hYm hn
    have hb := hproxy Y hY r χ hχ hrT v hv m n hmn hYm hn
    have heq : (∑ i ∈ Ioc m n,
        (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r)) =
        (∑ i ∈ (Ioc m n).filter Nat.Prime, harmonicMellinWeight v i*χ (i : ZMod r))-
        ∑ i ∈ Ioc m n, (primeLogarithmicProxy L S i : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r) := by
      simp only [sum_filter, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : i.Prime <;> simp [hi]
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hp hb).trans
    have he : L^(-(Bsave+1)) = L^(-Bsave)/L := by
      rw [show -(Bsave+1) = -Bsave+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
      ring
    rw [he, ← add_div]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL.le (-Bsave))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_character_discrepancy (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a γ C S T Bsave : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y → Y ≤ Real.exp (C*L) →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have hC1 : 0 < C+1 := by linarith
  filter_upwards [eventually_rough_test_proxy_mellin_difference_bound ha hγ hS hT hprecision,
    eventually_rough_test_proxy_principal_identity hγ S T,
    eventually_exponential_rough_test_mellin_bound hZ hγ hC1 hT (Bsave+1),
    eventually_rough_test_logarithmic_proxy_mellin_power_bound ha hγ hS hT (Bsave+1),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2/a)]
    with L hprincipal hidentity hrough hproxy hL2 hLa
  have hL : 0 < L := by linarith
  intro Y hY hYup r hr χ hrT v hv m n hmn hYm hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hY3 : 3 ≤ Y := by
    have hLa' := (div_le_iff₀ ha).mp hLa
    have hexp := Real.add_one_le_exp (a*L)
    nlinarith
  have hm1 : 1 ≤ (m : ℝ) := by
    push_cast at hYm
    linarith
  have hnexp : (n : ℝ) ≤ Real.exp ((C+1)*L) := by
    have htwo : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    calc
      _ ≤ 2*Y := hn
      _ ≤ 2*Real.exp (C*L) := mul_le_mul_of_nonneg_left hYup (by norm_num)
      _ ≤ Real.exp L*Real.exp (C*L) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp ((C+1)*L) := by rw [← Real.exp_add]; congr 1; ring
  by_cases hχ : χ = 1
  · subst χ
    have heq : (∑ i ∈ Ioc m n,
        ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*(1 : DirichletCharacter ℂ r) (i : ZMod r)) =
        ∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i := by
      apply sum_congr rfl
      intro i hi
      have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      have hiid := hidentity i hi0 r hrpos hrT
      calc
        _ = (((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            (1 : DirichletCharacter ℂ r) (i : ZMod r))*harmonicMellinWeight v i := by ring
        _ = _ := by rw [hiid]
    rw [heq]
    exact hprincipal Y hY v hv m n hmn hYm hn
  · have hp := hrough (m : ℝ) (n : ℝ) hm1 (Nat.cast_nonneg _) hnexp r hrpos hrT χ hχ v hv
    have hb := hproxy Y hY r χ hχ hrT v hv m n hmn hYm hn
    have heq : (∑ i ∈ Ioc m n,
        ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r)) =
        (∑ i ∈ roughBand (m : ℝ) (n : ℝ) (Real.exp (γ*L)), harmonicMellinWeight v i*χ (i : ZMod r))-
        ∑ i ∈ Ioc m n, (roughTestLogarithmicProxy γ L S i : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r) := by
      simp only [roughBand, Nat.floor_natCast, sum_filter, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : exponentialRoughTest γ L i
      · simp only [roughTestIndicator, if_pos hi, Complex.ofReal_one, one_mul]
        unfold exponentialRoughTest at hi
        rw [if_pos hi]
      · simp only [roughTestIndicator, if_neg hi, Complex.ofReal_zero, zero_mul]
        unfold exponentialRoughTest at hi
        rw [if_neg hi]
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hp hb).trans
    have he : L^(-(Bsave+1)) = L^(-Bsave)/L := by
      rw [show -(Bsave+1) = -Bsave+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
      ring
    rw [he, ← add_div]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL.le (-Bsave))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_pattern_norm_le
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ u : RepeatedBigLists P J ell → ℂ, u ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun source => ∑ target,
        (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
          ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
            repeatedBigPrimePatternWeight probes r t i *
              repeatedBigUnbannedKernel V (fun _ _ => 1)
                (repeatedBigPrimePatternCut probes r t i) ζ
                (repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i)
                aux source target *
              physicalReturnPhase Θ
                (repeatedBigD (repeatedBigPrimePatternCut probes r t i) source aux)) * u target)) ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) u := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_repeated_big_prime_projected_norm_le
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm] with L hnorm
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu slots kept
  have hb := hnorm J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu
  simpa only [repeated_big_prime_pattern_family_kernel] using hb
end Bounty.WeakZeroFree
section
open Finset Real
namespace ThirdCleanEnergy
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_mono {X : Type*} [Fintype X] (μ ν : X → ℝ)
    (h : ∀ x, μ x ≤ ν x) (f : X → ℂ) :
    cleanActiveNorm μ f ≤ cleanActiveNorm ν f := by
  apply sqrt_le_sqrt
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_le_scaled {X : Type*} [Fintype X] (μ ν : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ν x ≤ C * μ x) (f : X → ℂ) :
    cleanActiveNorm ν f ≤ sqrt C * cleanActiveNorm μ f := by
  unfold cleanActiveNorm
  rw [← sqrt_mul hC, mul_sum]
  apply sqrt_le_sqrt
  exact sum_le_sum fun x _ => by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖f x‖)
end ThirdCleanEnergy
end
section
open Finset Real
open scoped Classical
namespace ThirdCleanTransfer
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_mass_density {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (x : RepeatedBigLists P J ell) :
    repeatedBigTargetMass V b C x =
      repeatedBigTargetMass V (fun _ _ => 1) C x * cleanUnsharedDensity b C x := by
  classical
  simp only [repeated_big_target_mass_physical, cleanUnsharedDensity,
    tiltedPhysicalBirthLaw, div_eq_mul_inv, one_mul,
    prod_mul_distrib, inv_one, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unshared_density_bounds {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1)
    (C : G → Finset (Fin J)) (x : RepeatedBigLists P J ell) :
    1 ≤ cleanUnsharedDensity b C x ∧
    cleanUnsharedDensity b C x ≤ cleanActiveDensity b x := by
  have hfactor (g : G) (p : P g) : 1 ≤ 1 / b g p :=
    (le_div_iff₀ (hb g p).1).2 (by simpa using (hb g p).2)
  have hu : 1 ≤ cleanUnsharedDensity b C x :=
    one_le_prod₀ fun g _ => one_le_prod₀ fun s _ => hfactor g (x g s)
  refine ⟨hu, ?_⟩
  have hs : 1 ≤ cleanSharedDensity b C x :=
    one_le_prod₀ fun g _ => one_le_prod₀ fun s _ => hfactor g (x g s)
  rw [clean_active_density_split b C x]
  exact le_mul_of_one_le_left (zero_le_one.trans hu) hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem banned_density {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (a : PhysicalAuxLabels P C) (x y : RepeatedBigLists P J ell) :
    repeatedBigKernel V b C ζ K a x y =
      (cleanUnsharedDensity b C y : ℂ) *
        repeatedBigKernel V (fun _ _ => 1) C ζ K a x y := by
  classical
  unfold repeatedBigKernel
  split_ifs
  · rw [target_mass_density]
    push_cast
    ring
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scalar_error {d δ : ℝ} (hd : 1 ≤ d) (hδ : d ≤ 1 + δ) (z : ℂ) :
    ‖(d : ℂ)*z-z‖ ≤ δ*‖z‖ := by
  have heq : (d : ℂ)*z-z = ((d-1 : ℝ) : ℂ)*z := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem banned_density_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ}
    (hd : ∀ x : RepeatedBigLists P J ell, cleanActiveDensity b x ≤ 1 + δ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (a : PhysicalAuxLabels P C) (x y : RepeatedBigLists P J ell) :
    ‖repeatedBigKernel V b C ζ K a x y -
      repeatedBigKernel V (fun _ _ => 1) C ζ K a x y‖ ≤
      δ*‖repeatedBigKernel V (fun _ _ => 1) C ζ K a x y‖ := by
  rw [banned_density]
  have h := unshared_density_bounds b hb C y
  exact scalar_error h.1 (h.2.trans (hd y)) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bannedAction {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (f : RepeatedBigLists P J ell → ℂ) : RepeatedBigLists P J ell → ℂ :=
  fun x => ∑ y, (∑ a, repeatedBigKernel V b C ζ K a x y) * f y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unbannedAction {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (f : RepeatedBigLists P J ell → ℂ) : RepeatedBigLists P J ell → ℂ :=
  fun x => ∑ y, (∑ a, repeatedBigUnbannedKernel V b C ζ K a x y) * f y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tilt_operator_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x : RepeatedBigLists P J ell, cleanActiveDensity b x ≤ 1 + δ)
    (C : G → Finset (Fin J)) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (bannedAction V b C ζ K f - bannedAction V (fun _ _ => 1) C ζ K f) ≤
      (δ * B) * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  classical
  have h := repeated_big_dominated_schur V C hV hMass ζ K B hB hK
    (fun x y => ∑ a, (repeatedBigKernel V b C ζ K a x y -
      repeatedBigKernel V (fun _ _ => 1) C ζ K a x y)) δ hδ (fun x y => by
      calc
        _ ≤ ∑ a, ‖repeatedBigKernel V b C ζ K a x y -
          repeatedBigKernel V (fun _ _ => 1) C ζ K a x y‖ := norm_sum_le _ _
        _ ≤ ∑ a, δ * ‖repeatedBigKernel V (fun _ _ => 1) C ζ K a x y‖ :=
          sum_le_sum fun a _ => banned_density_error V b hb hd C ζ K a x y
        _ = _ := (mul_sum ..).symm) f
  simpa only [Pi.sub_def, bannedAction, sum_sub_distrib, sub_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_operator_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x : RepeatedBigLists P J ell, cleanActiveDensity b x ≤ 1 + δ)
    (C : G → Finset (Fin J)) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (bannedAction V b C ζ K f - unbannedAction V (fun _ _ => 1) C ζ K f) ≤
      (B * (δ + ∑ g, (C g).card * (2 * (J + ell : ℕ)) / (V g * Pmin))) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  classical
  have ht := tilt_operator_error V b hb hδ hd C hV hMass ζ K B hB hK f
  have he := repeated_big_ban_removal_operator_error V C hV hMass ζ K B hB hK hPmin hp f
  simp only [sum_sub_distrib, sub_mul] at he
  change cleanActiveNorm _ (unbannedAction V (fun _ _ => 1) C ζ K f -
    bannedAction V (fun _ _ => 1) C ζ K f) ≤ _ at he
  have htriangle := clean_active_norm_sub_le (repeatedBigActiveMass V (fun _ _ => 1))
    (fun x => repeated_big_untilted_active_mass_nonneg V (fun g => (hV g).le) x)
    (bannedAction V b C ζ K f - bannedAction V (fun _ _ => 1) C ζ K f)
    (unbannedAction V (fun _ _ => 1) C ζ K f - bannedAction V (fun _ _ => 1) C ζ K f)
  have hid : (bannedAction V b C ζ K f - bannedAction V (fun _ _ => 1) C ζ K f) -
      (unbannedAction V (fun _ _ => 1) C ζ K f - bannedAction V (fun _ _ => 1) C ζ K f) =
      bannedAction V b C ζ K f - unbannedAction V (fun _ _ => 1) C ζ K f := by abel
  rw [hid] at htriangle
  exact htriangle.trans ((add_le_add ht he).trans_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_operator_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x : RepeatedBigLists P J ell, cleanActiveDensity b x ≤ 1 + δ)
    (C : G → Finset (Fin J)) (F : ∀ g, Finset (P g)) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (bannedAction V b C ζ (cleanInitialBirthKernel F C K) f -
        unbannedAction V (fun _ _ => 1) C ζ K f) ≤
      (B * (δ + (∑ g, (C g).card * (2 * (J + ell : ℕ)) / (V g * Pmin)) +
        sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V C F Pmin))) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  have ht := full_operator_error V b hb hδ hd C hV hMass ζ
    (cleanInitialBirthKernel F C K) B hB
    (clean_initial_birth_kernel_norm_le F C K B hB hK) hPmin hp f
  have he := repeated_big_initial_birth_unbanned_error V C F hV hMass ζ K B hB hK hPmin hp f
  change cleanActiveNorm _ (unbannedAction V (fun _ _ => 1) C ζ K f -
    unbannedAction V (fun _ _ => 1) C ζ (cleanInitialBirthKernel F C K) f) ≤ _ at he
  have htriangle := clean_active_norm_sub_le (repeatedBigActiveMass V (fun _ _ => 1))
    (fun x => repeated_big_untilted_active_mass_nonneg V (fun g => (hV g).le) x)
    (bannedAction V b C ζ (cleanInitialBirthKernel F C K) f -
      unbannedAction V (fun _ _ => 1) C ζ (cleanInitialBirthKernel F C K) f)
    (unbannedAction V (fun _ _ => 1) C ζ K f -
      unbannedAction V (fun _ _ => 1) C ζ (cleanInitialBirthKernel F C K) f)
  have hid : (bannedAction V b C ζ (cleanInitialBirthKernel F C K) f -
      unbannedAction V (fun _ _ => 1) C ζ (cleanInitialBirthKernel F C K) f) -
      (unbannedAction V (fun _ _ => 1) C ζ K f -
      unbannedAction V (fun _ _ => 1) C ζ (cleanInitialBirthKernel F C K) f) =
      bannedAction V b C ζ (cleanInitialBirthKernel F C K) f -
      unbannedAction V (fun _ _ => 1) C ζ K f := by abel
  rw [hid] at htriangle
  exact htriangle.trans ((add_le_add ht he).trans_eq (by ring))
end ThirdCleanTransfer
end
section
open Finset Real
open scoped Classical
namespace ThirdCleanFamily
open Bounty ThirdCleanTransfer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projected_family_norm {I X : Type*} [Fintype I] [Fintype X]
    (μ ν : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hlower : ∀ x, μ x ≤ ν x) (hupper : ∀ x, ν x ≤ C*μ x)
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hP : ∀ g, cleanActiveNorm μ (P g) ≤ cleanActiveNorm μ g)
    (A B : I → X → ℂ) (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i) (f : X → ℂ)
    (herr : ∀ i, cleanActiveNorm μ (B i - A i) ≤ ε i * cleanActiveNorm μ f)
    (hmain : cleanActiveNorm μ (P (∑ i, A i)) ≤ M * cleanActiveNorm μ f) :
    cleanActiveNorm ν (P (∑ i, B i)) ≤
      (sqrt C * (M + ∑ i, ε i)) * cleanActiveNorm ν f := by
  have herror : cleanActiveNorm μ (P (∑ i, (B i - A i))) ≤
      (∑ i, ε i) * cleanActiveNorm μ f := by
    apply (hP _).trans
    apply (clean_active_norm_sum_le μ hμ _ _).trans
    simpa only [sum_mul] using sum_le_sum (fun i _ => herr i)
  have heq : P (∑ i, B i) = P (∑ i, A i) + P (∑ i, (B i - A i)) := by
    rw [sum_sub_distrib, map_sub]
    abel
  calc
    _ ≤ sqrt C * cleanActiveNorm μ (P (∑ i, B i)) :=
      ThirdCleanEnergy.norm_le_scaled μ ν hC hupper _
    _ ≤ sqrt C * ((M + ∑ i, ε i) * cleanActiveNorm μ f) := by
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      rw [heq]
      exact (clean_active_norm_add_le μ hμ _ _).trans
        ((add_le_add hmain herror).trans_eq (by ring))
    _ = (sqrt C * (M + ∑ i, ε i)) * cleanActiveNorm μ f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ThirdCleanEnergy.norm_mono μ ν hlower f)
      (mul_nonneg (sqrt_nonneg _) (add_nonneg hM (sum_nonneg fun i _ => hε i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem literal_family_norm {I G : Type*} [Fintype I] [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x : RepeatedBigLists P J ell,
      1 ≤ cleanActiveDensity b x ∧ cleanActiveDensity b x ≤ 1 + δ)
    (C : I → G → Finset (Fin J)) (F : ∀ g, Finset (P g)) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) (ζ : ℝ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (B : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hK : ∀ i x y a, ‖K i x y a‖ ≤ B i)
    {Pmin M : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (hM : 0 ≤ M) (f : RepeatedBigLists P J ell → ℂ)
    (hsigned : cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (∑ i, unbannedAction V (fun _ _ => 1) (C i) ζ (K i) f)) ≤
      M * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f) :
    cleanActiveNorm (repeatedBigActiveMass V b)
      (repeatedBigSymmetrizeLinear
        (∑ i, bannedAction V b (C i) ζ (cleanInitialBirthKernel F (C i) (K i)) f)) ≤
      (sqrt (1 + δ) * (M + ∑ i, B i *
        (δ + (∑ g, (C i g).card * (2 * (J + ell : ℕ)) / (V g * Pmin)) +
          sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V (C i) F Pmin)))) *
        cleanActiveNorm (repeatedBigActiveMass V b) f := by
  have hμ := repeated_big_untilted_active_mass_nonneg (P := P) (J := J) (ell := ell)
    V (fun g => (hV g).le)
  apply projected_family_norm _ _ hμ (by positivity) hM
    (fun x => by
      rw [repeated_big_active_mass_density V b x]
      exact le_mul_of_one_le_right (hμ x) (hd x).1)
    (fun x => by
      rw [repeated_big_active_mass_density V b x, mul_comm (1 + δ)]
      exact mul_le_mul_of_nonneg_left (hd x).2 (hμ x))
    repeatedBigSymmetrizeLinear
    (fun v => repeated_big_symmetrize_norm_le _ hμ (repeated_big_active_mass_permutation V _) v)
    _ _ _ _ f _ hsigned
  · intro i
    apply mul_nonneg (hB i)
    apply add_nonneg _ (sqrt_nonneg _)
    exact add_nonneg hδ (sum_nonneg fun g _ => div_nonneg (by positivity) (mul_nonneg (hV g).le hPmin.le))
  · intro i
    exact initial_operator_error V b hb hδ (fun x => (hd x).2) (C i) F hV hMass
      ζ (K i) (B i) (hB i) (hK i) hPmin hp f
end ThirdCleanFamily
end
section
open Finset Real
open scoped Classical
namespace ThirdCleanFamily
open Bounty ThirdCleanTransfer
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem literal_phase_family_norm {I G : Type*} [Fintype I] [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (hb : ∀ g p, 0 < b g p ∧ b g p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x : RepeatedBigLists P J ell,
      1 ≤ cleanActiveDensity b x ∧ cleanActiveDensity b x ≤ 1 + δ)
    (C : I → G → Finset (Fin J)) (F : ∀ g, Finset (P g)) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) (ζ Θ : ℝ) (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (B : I → ℝ) (hB : ∀ i, 0 ≤ B i) (hK : ∀ i x y a, ‖K i x y a‖ ≤ B i)
    {Pmin M : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (hM : 0 ≤ M) (f : RepeatedBigLists P J ell → ℂ)
    (hsigned : cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun x => ∑ y,
        (∑ i, ∑ aux, c i * repeatedBigUnbannedKernel V (fun _ _ => 1) (C i) ζ
          (K i) aux x y * physicalReturnPhase Θ (repeatedBigD (C i) x aux)) * f y)) ≤
      M * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f) :
    cleanActiveNorm (repeatedBigActiveMass V b)
      (repeatedBigSymmetrizeLinear (fun x => ∑ y,
        (∑ i, ∑ aux, repeatedBigKernel V b (C i) ζ
          (fun x y a => c i * cleanInitialBirthKernel F (C i) (K i) x y a) aux x y *
          physicalReturnPhase Θ (repeatedBigD (C i) x aux)) * f y)) ≤
      (sqrt (1 + δ) * (M + ∑ i, B i *
        (δ + (∑ g, (C i g).card * (2 * (J + ell : ℕ)) / (V g * Pmin)) +
          sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V (C i) F Pmin)))) *
        cleanActiveNorm (repeatedBigActiveMass V b) f := by
  let H := fun i x y a => c i * K i x y a * physicalReturnPhase Θ (repeatedBigD (C i) x a)
  have hu (i : I) (aux : PhysicalAuxLabels P (C i)) (x y : RepeatedBigLists P J ell) :
      repeatedBigUnbannedKernel V (fun _ _ => 1) (C i) ζ (H i) aux x y =
        c i * repeatedBigUnbannedKernel V (fun _ _ => 1) (C i) ζ (K i) aux x y *
          physicalReturnPhase Θ (repeatedBigD (C i) x aux) := by
    unfold repeatedBigUnbannedKernel H
    split_ifs <;> (try simp_all only [↓reduceIte]) <;> ring
  have hb' (i : I) (aux : PhysicalAuxLabels P (C i)) (x y : RepeatedBigLists P J ell) :
      repeatedBigKernel V b (C i) ζ (cleanInitialBirthKernel F (C i) (H i)) aux x y =
        repeatedBigKernel V b (C i) ζ
          (fun x y a => c i * cleanInitialBirthKernel F (C i) (K i) x y a) aux x y *
          physicalReturnPhase Θ (repeatedBigD (C i) x aux) := by
    unfold repeatedBigKernel cleanInitialBirthKernel H
    split_ifs <;> (try simp_all only [↓reduceIte]) <;> ring
  have hU : (∑ i, unbannedAction V (fun _ _ => 1) (C i) ζ (H i) f) =
      fun x => ∑ y, (∑ i, ∑ aux, c i * repeatedBigUnbannedKernel V (fun _ _ => 1)
        (C i) ζ (K i) aux x y * physicalReturnPhase Θ (repeatedBigD (C i) x aux)) * f y := by
    ext x
    simp only [Finset.sum_apply, unbannedAction, hu]
    rw [sum_comm]
    simp only [sum_mul]
  have hB' : (∑ i, bannedAction V b (C i) ζ (cleanInitialBirthKernel F (C i) (H i)) f) =
      fun x => ∑ y, (∑ i, ∑ aux, repeatedBigKernel V b (C i) ζ
        (fun x y a => c i * cleanInitialBirthKernel F (C i) (K i) x y a) aux x y *
        physicalReturnPhase Θ (repeatedBigD (C i) x aux)) * f y := by
    ext x
    simp only [Finset.sum_apply, bannedAction, hb']
    rw [sum_comm]
    simp only [sum_mul]
  have hH (i : I) (x y : RepeatedBigLists P J ell) (a : PhysicalAuxLabels P (C i)) :
      ‖H i x y a‖ ≤ B i := by
    simp only [H, norm_mul, physicalReturnPhase_norm, mul_one]
    exact (mul_le_mul (hc i) (hK i x y a) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := literal_family_norm V b hb hδ hd C F hV hMass ζ H B hB hH hPmin hp hM f
    (by rw [hU]; exact hsigned)
  rwa [hB'] at h
end ThirdCleanFamily
end
section
open Finset Real
open scoped Classical
namespace ThirdCleanNumeric
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_loss_le_numeric (s m J ell Q : ℕ) (xi T P v : ℝ)
    (hT : 0 ≤ T) (hP : 0 < P) (hv : 0 < v) :
    2 * ((s : ℝ) * (J + ell : ℕ)) * T / P ≤
      repeatedBigNumericError s (m + J) J ell Q xi T P v := by
  apply le_trans _ (repeated_big_density_le_numeric_error s (m + J) J ell Q xi T P v hT hP hv)
  apply div_le_div_of_nonneg_right _ hP.le
  apply mul_le_mul_of_nonneg_right _ hT
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (s : ℝ) by positivity) (show 0 ≤ (m : ℝ) by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem family_error_le_numeric {G : Type*} [Fintype G] [DecidableEq G]
    {J ell m : ℕ} (V : G → ℝ) (probes : G → Finset (Fin J)) (r t : Finset G)
    (hrt : Disjoint r t) (hp : ∀ g, (probes g).card ≤ m) (Q : ℕ) (xi T P v : ℝ)
    (hv : 0 < v) (hV : ∀ g, v ≤ V g) (hT : 0 ≤ T) (hP : 0 < P) :
    (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q xi i *
        (2 * ((Fintype.card G : ℝ) * (J + ell : ℕ)) * T / P +
          ∑ g, (repeatedBigPrimePatternCut probes r t i g).card *
            (2 * (J + ell : ℕ)) / (V g * P))) ≤
      repeatedBigNumericError (Fintype.card G) (m + J) J ell Q xi T P v := by
  let loss := (((2 * Fintype.card G * (ell + (m + J)) : ℕ) : ℝ) * T / P) +
    (Fintype.card G : ℝ) * (((m + J : ℕ) : ℝ) * (2 * (J + ell : ℕ))) / (v * P)
  have hp' : ∀ g, (probes g).card ≤ m + J := fun g => (hp g).trans (Nat.le_add_right m J)
  have hzero : 0 ≤ loss := by dsimp [loss]; positivity
  have hrow (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
      2 * ((Fintype.card G : ℝ) * (J + ell : ℕ)) * T / P +
        (∑ g, (repeatedBigPrimePatternCut probes r t i g).card *
          (2 * (J + ell : ℕ)) / (V g * P)) ≤ loss := by
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ hP.le
      apply mul_le_mul_of_nonneg_right _ hT
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card G : ℝ) by positivity) (show 0 ≤ (m : ℝ) by positivity)]
    · calc
        _ ≤ ∑ _g : G, ((m + J : ℕ) : ℝ) * (2 * (J + ell : ℕ)) / (v * P) := by
          apply sum_le_sum
          intro g _
          have hc : (repeatedBigPrimePatternCut probes r t i g).card ≤ m + J :=
            repeated_big_prime_pattern_cut_card_le probes r t hp' i g
          apply div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
            (mul_pos hv hP)
            (mul_le_mul_of_nonneg_right (hV g) hP.le)
        _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  have hcard : r.card + t.card ≤ Fintype.card G := by
    rw [← card_union_of_disjoint hrt]
    exact card_le_univ _
  calc
    _ ≤ ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        repeatedBigPrimePatternBound probes r t Q xi i * loss :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i)
        (repeated_big_prime_pattern_bound_nonneg probes r t Q xi i)
    _ = (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        repeatedBigPrimePatternBound probes r t Q xi i) * loss := (sum_mul ..).symm
    _ ≤ (1 + (2 : ℝ) ^ ((m + J) * (r.card + t.card)) * ((Q * Q : ℕ) / xi) ^ 2) * loss :=
      mul_le_mul_of_nonneg_right (repeated_big_prime_pattern_bound_sum_le probes r t hp' Q xi) hzero
    _ ≤ (1 + (2 : ℝ) ^ ((m + J) * Fintype.card G) * ((Q * Q : ℕ) / xi) ^ 2) * loss := by
      apply mul_le_mul_of_nonneg_right _ hzero
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left (m + J) hcard)
    _ = _ := rfl
end ThirdCleanNumeric
end
section
open Finset Filter Real
namespace ThirdCleanDensity
open Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_density_bound {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (b : ∀ g, P g → ℝ)
    {T Pmin : ℝ} (hT : 0 ≤ T) (hPmin : 0 < Pmin)
    (hp : ∀ g (p : P g), Pmin ≤ (p.val:ℝ))
    (hb : ∀ g (p : P g), b g p = 1-T/(p.val:ℝ))
    (hsmall : ((Fintype.card G:ℝ)*(J+ell:ℕ))*T/Pmin ≤ 1/2)
    (l : RepeatedBigLists P J ell) :
    1 ≤ cleanActiveDensity b l ∧
    cleanActiveDensity b l ≤ 1+2*(((Fintype.card G:ℝ)*(J+ell:ℕ))*T/Pmin) := by
  have h := physical_lifespan_tilt_density_bounds
    (I := G × PhysicalSlots J ell) (fun i => i.1) (fun i => l i.1 i.2)
    b hT hPmin (fun i => hp i.1 _) (fun i => hb i.1 _) (by
      simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul]
        using hsmall)
  simpa only [cleanActiveDensity, Fintype.prod_prod_type, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_mul] using h.1
end ThirdCleanDensity
end
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open Real in
theorem eventually_repeated_big_prime_initial_clean_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J ell : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (htau : 0 ≤ tau)
    (hell : 0 < ell) (hml : ell ≤ m)
    (hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let K := fun i => cleanInitialBirthKernel F (C i) (K₀ i)
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] (Ps : S → Finset ℕ) (N : G → ℕ) (k : ℤ)
      (p : FixedOrderedMemoryLabels P N),
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g j, NeZero (p g j).val],
    ∀ (d : PhysicalSharedLists Ps J)
      (f : RepeatedBigLists P J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ),
    cleanWeightedNorm (repeatedBigActiveMass V b)
      (cleanActiveMap repeatedBigSymmetrizeLinear
        (cleanHybridPatternCoreAction V b C ζ θ k p
          (fun i source target aux => weights i * K i source target aux) d
          (cleanActiveMap repeatedBigSymmetrizeLinear f))) ≤
      L ^ (-E) * cleanWeightedNorm (repeatedBigActiveMass V b) f := by
  intro κ s' A₀ q w x
  have hm : 0 < m := hell.trans_le hml
  have hexp := repeated_big_prime_kernel_exponents_nonneg s z a v D ε m hs hz ha hD hε.le
  have hq : 0 ≤ q := hexp.2.2.2.1
  have hx : 0 ≤ x := hexp.2.2.2.2.2
  filter_upwards [Bounty.WeakZeroFree.eventually_repeated_big_prime_pattern_norm_le
      hZ c s z a v D ε m hc hs hz ha hv hD hε hm,
    eventually_repeated_big_numeric_error_small (m + J) J ell ha hq hx htau hv hc (E + 1),
    eventually_repeated_big_numeric_error_small (m + J) J ell ha hq hx htau hv hc 1,
    eventually_repeated_big_initial_error_small m J ell ha hq hx hv hc hml (E + 1),
    eventually_repeated_big_baseline_pos (tau := tau) hc,
    eventually_ge_atTop (6 : ℝ)] with L hnorm herr hsmall hinit hbaseline hL
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ K weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ Ps N k p _ _ d f
  have hL0 : 0 < L := by linarith
  have hPmin : 0 < Pmin := (Real.exp_pos _).trans_le hPminexp
  have hVpos : ∀ g, 0 < V g := fun g => hv.trans_le (hV g)
  have hb' : ∀ g q, 0 < b g q ∧ b g q ≤ 1 := by
    intro g q
    rw [hb g q]
    refine ⟨(hbaseline T Pmin hT hTmax hPminexp).2 q.val (hpmin g q), ?_⟩
    exact sub_le_self _ (div_nonneg hT (hPmin.le.trans (hpmin g q)))
  have hp' : ∀ g, (probes g).card ≤ m := fun g => (hp g).le
  have hQ : (Q : ℝ) ≤ L ^ q := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  let δ := 2 * (((Fintype.card G : ℝ) * (J + ell : ℕ)) * T / Pmin)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδsmall : δ ≤ 1 := by
    have hnum := hsmall (Fintype.card G) Q ξ T Pmin hcard hQ le_rfl hT hTmax hPminexp
    have hloss := ThirdCleanNumeric.global_loss_le_numeric (Fintype.card G) m J ell Q ξ T Pmin v hT hPmin hv
    have hpow : L ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    apply le_trans _ (hnum.trans hpow)
    simpa only [δ, mul_div_assoc, mul_assoc] using hloss
  have hd (y : RepeatedBigLists P J ell) :
      1 ≤ cleanActiveDensity b y ∧ cleanActiveDensity b y ≤ 1 + δ := by
    apply ThirdCleanDensity.global_density_bound b hT hPmin hpmin hb _ y
    change 2 * _ ≤ 1 at hδsmall
    linarith
  have hnum : (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i *
        (δ + ∑ g, (C i g).card * (2 * (J + ell : ℕ)) / (V g * Pmin))) ≤ L ^ (-(E + 1)) := by
    have hn := (ThirdCleanNumeric.family_error_le_numeric V probes r t hrt hp' Q ξ T Pmin v
      hv hV hT hPmin).trans
      (herr (Fintype.card G) Q ξ T Pmin hcard hQ le_rfl hT hTmax hPminexp)
    convert hn using 1 <;> simp only [δ, C, mul_div_assoc, mul_assoc]
    apply sum_congr
    · exact Finset.ext (by intro i; simp only [mem_univ])
    · intro i _; rfl
  have hI : (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i * sqrt
        (repeatedBigInitialForbiddenProbability (ell := ell) V (C i) F Pmin)) ≤ L ^ (-(E + 1)) := by
    have hi := (repeated_big_prime_initial_pattern_error_le V probes r t hrt hp' F hF Q ξ
      hv hV hPmin).trans (hinit (Fintype.card G) Q ξ Pmin hcard hQ le_rfl hPminexp)
    convert hi using 1 <;> simp only [C, repeated_big_prime_pattern_weight_norm, one_mul]
    apply sum_congr
    · exact Finset.ext (by intro i; simp only [mem_univ])
    · intro i _; rfl
  let M := sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
    sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
    (3 : ℝ) ^ ((r.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card +
      (t.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card) * L ^ (-D)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have htheta : 0 < (ell : ℝ) ^ ell / (m : ℝ) ^ ell := by positivity
  have htheta1 : (ell : ℝ) ^ ell / (m : ℝ) ^ ell ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hml) ell
  have hM : M ≤ L ^ (-(E + 1)) := by
    exact repeated_big_positive_block_bound (E := E + 1) (D := D) m (Fintype.card G) r.card t.card
      ((r.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card +
        (t.sigma (fun g => (probes g).map (Function.Embedding.inl (β := Fin ell)))).card)
      (by linarith) htheta htheta1 hr ht hcard
      (repeated_big_prime_mapped_probe_card_le probes r t hrt hp')
      (by linarith [hgap]) (by linarith [hDgap])
  have htotal : (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i *
        (δ + (∑ g, (C i g).card * (2 * (J + ell : ℕ)) / (V g * Pmin)) +
          sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V (C i) F Pmin))) ≤
      2 * L ^ (-(E + 1)) := by
    simp_rw [mul_add, sum_add_distrib] at hnum ⊢
    linarith
  have hscale : sqrt (1 + δ) * (M + ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i *
        (δ + (∑ g, (C i g).card * (2 * (J + ell : ℕ)) / (V g * Pmin)) +
          sqrt (repeatedBigInitialForbiddenProbability (ell := ell) V (C i) F Pmin))) ≤ L ^ (-E) := by
    have hsqrt : sqrt (1 + δ) ≤ 2 := (sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    calc
      _ ≤ sqrt (1 + δ) * (3 * L ^ (-(E + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)
      _ ≤ 2 * (3 * L ^ (-(E + 1))) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ ≤ L ^ (-E) := by
        rw [show -(E + 1) = -E - 1 by ring, Real.rpow_sub hL0, Real.rpow_one]
        calc
          _ = (6 * L ^ (-E)) / L := by ring
          _ ≤ L ^ (-E) := (div_le_iff₀ hL0).2 (by
            nlinarith [mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le (-E))])
  apply clean_hybrid_symmetric_pattern_norm_le V (fun g => (hVpos g).le) b
    (fun g q => (hb' g q).1.le) C ζ θ k p
    (fun i source target aux => weights i * K i source target aux) d
    (L ^ (-E)) (Real.rpow_nonneg hL0.le _) _ f
  intro Θ u hu
  have hideal := hnorm J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu
  have hout := ThirdCleanFamily.literal_phase_family_norm V b hb' hδ hd C F hVpos hmass
    ζ Θ weights (fun i => (repeated_big_prime_pattern_weight_norm probes r t i).le)
    K₀ (repeatedBigPrimePatternBound probes r t Q ξ)
    (repeated_big_prime_pattern_bound_nonneg probes r t Q ξ)
    (fun i source target aux => repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ
      (Real.rpow_pos_of_pos hL0 _) i source target aux)
    hPmin hpmin hM0 u hideal
  exact hout.trans (mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_initial_full_memory_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J ell : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (htau : 0 ≤ tau)
    (hell : 0 < ell) (hml : ell ≤ m)
    (hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    ∀ hP : ∀ g p, p ∈ P g → p.Prime ∧ Q < p,
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let K := fun i => cleanInitialBirthKernel F (C i) (K₀ i)
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] (Ps : S → Finset ℕ) (fullB : ℕ) (k : ℤ)
      (ν : ∀ g, P g → ℝ) (ρ : ℝ),
    (∀ g p, 0 ≤ ν g p) → 0 ≤ ρ → ρ ≤ 1 →
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val] (d : PhysicalSharedLists Ps J),
    let _ : ∀ g (p : P g), NeZero p.val :=
      fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
    ∀ f : CleanFullMemoryState P J ell fullB → PhysicalResidues Ps → ℂ,
    cleanWeightedNorm
      (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1))
      (cleanFullMemoryActiveMap
        (cleanFullMemoryPatternDampedAction V b C ζ θ ρ k
          (fun i source target aux => weights i * K i source target aux) d
          (cleanFullMemoryActiveMap f))) ≤
      L ^ (-E) * cleanWeightedNorm
        (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)) f := by
  intro κ s' A₀ q w x
  filter_upwards [Bounty.WeakZeroFree.eventually_repeated_big_prime_initial_clean_power_bound
      hZ c s z a v D ε E beta tau m J ell hc hs hz ha hv hD hε htau hell hml hgap hDgap,
    eventually_repeated_big_baseline_pos (tau := tau) hc,
    eventually_gt_atTop (0 : ℝ)] with L hpower hbaseline hL
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ K weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ Ps fullB k ν ρ hν hρ0 hρ1 _ d
  let _ : ∀ g (p : P g), NeZero p.val :=
    fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
  intro _ f
  have hbpos : ∀ g p, 0 < b g p := by
    intro g p
    rw [hb g p]
    exact (hbaseline T Pmin hT hTmax hPminexp).2 p.val (hpmin g p)
  apply clean_full_memory_projected_damped_norm_le V b ν
    (fun g => (hv.trans_le (hV g)).le) (fun g p => (hbpos g p).le) hν
    C ζ θ ρ hρ0 hρ1 k (fun i source target aux => weights i * K i source target aux)
    d (L ^ (-E)) (Real.rpow_nonneg hL.le _) _ f
  intro N p u
  exact hpower P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF b T Pmin hT hTmax hPminexp hpmin hb
    S Ps (fun g => (N g).val) k p d u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_initial_full_memory_cutoff_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J ell : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (htau : 0 ≤ tau)
    (hell : 0 < ell) (hml : ell ≤ m)
    (hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    ∀ hP : ∀ g p, p ∈ P g → p.Prime ∧ Q < p,
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let K := fun i => cleanInitialBirthKernel F (C i) (K₀ i)
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] (Ps : S → Finset ℕ) (fullB : ℕ) (k : ℤ)
      (ν : ∀ g, P g → ℝ) (ρ : ℝ),
    (∀ g p, 0 ≤ ν g p) → 0 ≤ ρ → ρ ≤ 1 →
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val] (d : PhysicalSharedLists Ps J),
    let _ : ∀ g (p : P g), NeZero p.val :=
      fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
    ∀ f : CleanFullMemoryState P J ell fullB → PhysicalResidues Ps → ℂ,
    cleanWeightedNorm
      (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1))
      (cleanFullMemoryCutoff (cleanFullMemoryActiveMap
        (cleanFullMemoryPatternDampedAction V b C ζ θ ρ k
          (fun i source target aux => weights i * K i source target aux) d
          (cleanFullMemoryActiveMap (cleanFullMemoryCutoff f))))) ≤
      L ^ (-E) * cleanWeightedNorm
        (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)) f := by
  intro κ s' A₀ q w x
  filter_upwards [Bounty.WeakZeroFree.eventually_repeated_big_prime_initial_full_memory_power_bound
      hZ c s z a v D ε E beta tau m J ell hc hs hz ha hv hD hε htau hell hml hgap hDgap,
    eventually_repeated_big_baseline_pos (tau := tau) hc,
    eventually_gt_atTop (0 : ℝ)] with L hpower hbaseline hL
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ K weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ Ps fullB k ν ρ hν hρ0 hρ1 _ d
  let _ : ∀ g (p : P g), NeZero p.val :=
    fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
  intro _ f
  have hbpos : ∀ g p, 0 < b g p := by
    intro g p
    rw [hb g p]
    exact (hbaseline T Pmin hT hTmax hPminexp).2 p.val (hpmin g p)
  apply clean_full_memory_cutoff_sandwich_norm_le
    (fun g => tiltedPhysicalBirthLaw V g (b g)) ν
    (fun g p => tiltedPhysicalBirthLaw_nonneg V g (b g)
      (hv.trans_le (hV g)).le (fun p => (hbpos g p).le) p) hν
    (fun u => cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction V b C ζ θ ρ k
      (fun i source target aux => weights i * K i source target aux) d
        (cleanFullMemoryActiveMap u)))
    (L ^ (-E)) (Real.rpow_nonneg hL.le _) _ f
  intro u
  exact hpower P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF b T Pmin hT hTmax hPminexp hpmin hb
    S Ps fullB k ν ρ hν hρ0 hρ1 d u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_initial_literal_event_power_bound
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J ell : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (htau : 0 ≤ tau)
    (hell : 0 < ell) (hml : ell ≤ m)
    (hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    ∀ hP : ∀ g p, p ∈ P g → p.Prime ∧ Q < p,
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] (Ps : S → Finset ℕ) (fullB : ℕ) (k : ℤ)
      (ν : ∀ g, P g → ℝ) (ρ : ℝ),
    (∀ g p, 0 ≤ ν g p) → 0 ≤ ρ → ρ ≤ 1 →
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val] (d : PhysicalSharedLists Ps J),
    let _ : ∀ g (p : P g), NeZero p.val :=
      fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
    ∀ Dban : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ,
    ∀ f : CleanFullMemoryState P J ell fullB → PhysicalResidues Ps → ℂ,
    (∀ rs, ProductMemorySymmetric (fun x => f x rs)) →
    cleanWeightedNorm
      (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1))
      (cleanFullMemoryActiveMap (cleanFullMemoryInitialPatternEventAction F V b C ζ θ ρ k Dban
        (fun i source target aux => weights i * K₀ i source target aux) d
        (cleanFullMemoryActiveMap f))) ≤
      L ^ (-E) * cleanWeightedNorm
        (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)) f := by
  intro κ s' A₀ q w x
  filter_upwards [Bounty.WeakZeroFree.eventually_repeated_big_prime_initial_full_memory_cutoff_power_bound
    hZ c s z a v D ε E beta tau m J ell hc hs hz ha hv hD hε htau hell hml hgap hDgap]
    with L hpower
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ Ps fullB k ν ρ hν hρ0 hρ1 _ d
  let _ : ∀ g (p : P g), NeZero p.val :=
    fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
  intro _ Dban f hf
  let K := fun i => cleanInitialBirthKernel F (C i) (K₀ i)
  have hK : (fun (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) =>
      cleanInitialBirthKernel F (C i) (fun source target aux => weights i * K₀ i source target aux)) =
      (fun i source target aux => weights i * K i source target aux) := by
    funext i source target aux
    dsimp only [K, cleanInitialBirthKernel]
    split_ifs <;> simp only [mul_zero]
  rw [clean_full_memory_initial_projected_action F V b C ζ θ ρ k Dban
    (fun i source target aux => weights i * K₀ i source target aux) d f hf]
  erw [hK]
  exact hpower P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF b T Pmin hT hTmax hPminexp hpmin hb
    S Ps fullB k ν ρ hν hρ0 hρ1 d f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_clean_prime_power_bound
    (qsmall vsmall : ℝ) (ell : ℕ)
    (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vsmall) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    (_hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    ∀ hP : ∀ g p, p ∈ P g → p.Prime ∧ Q < p,
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (Ps : S → Finset ℕ) (fullB : ℕ) (k : ℤ)
      (ν : ∀ g, P g → ℝ) (ρ : ℝ),
    (∀ g p, 0 ≤ ν g p) → 0 ≤ ρ → ρ ≤ 1 →
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val],
    let _ : ∀ g (p : P g), NeZero p.val :=
      fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
    let W : CleanFullMemoryState P J ell fullB → ℝ := productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)
    ∀ (Vs : S → ℝ), (∀ s, vsmall ≤ Vs s) →
    ∀ sourceGate targetGate : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell fullB) → ℂ,
    (∀ s, ‖sourceGate s‖ ≤ 1) → (∀ s, ‖targetGate s‖ ≤ 1) →
    (∀ s (τ : FullActiveSlotPermutations (fun _ : G => J + ell)),
      sourceGate (s.1, fullActivePermutation τ s.2) = sourceGate s) →
    (∀ s (τ : FullActiveSlotPermutations (fun _ : G => J + ell)),
      targetGate (s.1, fullActivePermutation τ s.2) = targetGate s) →
    ∀ f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell fullB) → ℂ,
    (∀ s, ProductMemorySymmetric (fun x => targetGate (s,x) * f (s,x))) →
    physicalSmallBigEnergy Vs W
      (physicalSmallBigBigAverage (physicalMixedGatedCleanPatternAction F V b C ζ θ ρ k
        (fun i source target aux => weights i * K₀ i source target aux)
        Vs qsmall sourceGate targetGate (physicalSmallBigBigAverage f))) ≤
      A ^ (2 * Fintype.card S) * (L ^ (-E)) ^ 2 * physicalSmallBigEnergy Vs W f := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_clean_pairing_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro hZ c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap κ s' A₀ q w x
  filter_upwards [Bounty.WeakZeroFree.eventually_repeated_big_prime_initial_literal_event_power_bound
      hZ c s z a v D ε E beta tau m J ell hc hs hz ha hv hD hε htau hell hml hgap hDgap,
    eventually_repeated_big_baseline_pos (tau := tau) hc,
    eventually_gt_atTop (0 : ℝ)] with L hpower hbaseline hL
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ dS
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  intro Ps fullB k ν ρ hν hρ0 hρ1 _
  let _ : ∀ g (p : P g), NeZero p.val :=
    fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
  intro _ W Vs hVs sourceGate targetGate hsg htg hsgPerm htgPerm f hf
  have hbpos : ∀ g p, 0 < b g p := by
    intro g p
    rw [hb g p]
    exact (hbaseline T Pmin hT hTmax hPminexp).2 p.val (hpmin g p)
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg _ _
    (fun g p => tiltedPhysicalBirthLaw_nonneg V g (b g)
      (hv.trans_le (hV g)).le (fun p => (hbpos g p).le) p) (fun g p => hν g p.1)
  let K := fun i source target aux => weights i * K₀ i source target aux
  let output := physicalSmallBigBigAverage (physicalMixedGatedCleanPatternAction F V b C
    ζ θ ρ k K Vs qsmall sourceGate targetGate (physicalSmallBigBigAverage f))
  let Tclean := fun (d : PhysicalSharedLists Ps J)
      (u : CleanFullMemoryState P J ell fullB → PhysicalResidues Ps → ℂ) =>
    cleanFullMemoryActiveMap (cleanFullMemoryInitialPatternEventAction F V b C ζ θ ρ k
      (fun i => canonicalMixedEdgeD (C i) d) K d (cleanFullMemoryActiveMap u))
  have hPs : ∀ s p, p ∈ Ps s → 0 < p := by
    intro s p hp
    exact Nat.pos_of_ne_zero (NeZero.ne (show ℕ from (⟨s, ⟨p, hp⟩⟩ : PhysicalPrime Ps).2.val))
  have hpair (u : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell fullB) → ℂ) :
      (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) * output s) =
        ∑ d, ∑ rs, ∑ x, (W x : ℂ) *
          (starRingEnd ℂ) (physicalSmallBigCondition Vs qsmall (fun s => sourceGate s * u s) d x rs) *
          Tclean d (physicalSmallBigCondition Vs qsmall (fun s => targetGate s * f s) d) x rs := by
    exact physical_mixed_gated_clean_pattern_projected_pairing F V b C ζ θ ρ k K Vs
      (fun s => hvs.trans_le (hVs s)) qsmall ν sourceGate targetGate hsgPerm htgPerm
      u f hf hPs (fun g p hp => (hP g p hp).1.pos)
  apply hbound S (CleanFullMemoryState P J ell fullB) Ps J Vs hVs W hW
    sourceGate targetGate hsg htg (L ^ (-E)) (Real.rpow_nonneg hL.le _)
    f output (fun d => Tclean d (physicalSmallBigCondition Vs qsmall
      (fun s => targetGate s * f s) d)) _ hpair
  intro d
  exact hpower P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF b T Pmin hT hTmax hPminexp hpmin hb
    S Ps fullB k ν ρ hν hρ0 hρ1 d (fun i => canonicalMixedEdgeD (C i) d) _
    (fun rs => physical_small_big_condition_memory_symmetric Vs qsmall _ hf d rs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_clean_prime_joint_norm_bound
    (qsmall vsmall : ℝ) (ell : ℕ)
    (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vsmall) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    (_hZ : PrimitiveZeroFreeRightOf (23 / 24)) (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    ∀ hP : ∀ g p, p ∈ P g → p.Prime ∧ Q < p,
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ F : ∀ g, Finset (P g), (∀ g, (F g).card ≤ J + ell) →
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    let C := repeatedBigPrimePatternCut (ell := ell) probes r t
    let K₀ := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
    let weights := repeatedBigPrimePatternWeight (ell := ell) probes r t
    ∀ (b : ∀ g, P g → ℝ),
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), b g p = 1 - T / (p.val : ℝ)) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (Ps : S → Finset ℕ) (fullB : ℕ) (k : ℤ)
      (ν : ∀ g, P g → ℝ) (ρ : ℝ),
    (∀ g p, 0 ≤ ν g p) → 0 ≤ ρ → ρ ≤ 1 →
    ∀ [∀ q : PhysicalPrime Ps, NeZero q.2.val],
    let _ : ∀ g (p : P g), NeZero p.val :=
      fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
    let W : CleanFullMemoryState P J ell fullB → ℝ := productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)
    ∀ (Vs : S → ℝ), (∀ s, vsmall ≤ Vs s) →
    ∀ (Fs : ∀ s, Finset (Ps s))
      (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell fullB) → ℂ),
    (∀ s, ProductMemorySymmetric (fun x => f (s,x))) →
    cleanActiveNorm (physicalSmallBigMeasure Vs W)
      (physicalSmallBigJointAverage (physicalMixedGatedCleanPatternAction F V b C ζ θ ρ k
        (fun i source target aux => weights i * K₀ i source target aux)
        Vs qsmall cleanMixedSourceGate (cleanMixedTargetGate Fs) (physicalSmallBigJointAverage f))) ≤
      A ^ Fintype.card S * L ^ (-E) * cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ := Bounty.WeakZeroFree.exists_physical_mixed_clean_prime_power_bound
    qsmall vsmall ell hq0 hq1 hvs
  refine ⟨A, hA, ?_⟩
  intro hZ c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap κ s' A₀ q w x
  filter_upwards [hbound hZ c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau
      hell hml hgap hDgap,
    eventually_repeated_big_baseline_pos (tau := tau) hc,
    eventually_gt_atTop (0 : ℝ)] with L hpower hbaseline hL
  intro Q h ξ G _ dG
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF kept C K₀ weights b T Pmin hT hTmax hPminexp hpmin hb
    S _ dS
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  intro Ps fullB k ν ρ hν hρ0 hρ1 _
  let _ : ∀ g (p : P g), NeZero p.val :=
    fun g p => ⟨(hP g p.val p.property).1.pos.ne'⟩
  intro _ W Vs hVs Fs f hf
  have hbpos : ∀ g p, 0 < b g p := by
    intro g p
    rw [hb g p]
    exact (hbaseline T Pmin hT hTmax hPminexp).2 p.val (hpmin g p)
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg _ _
    (fun g p => tiltedPhysicalBirthLaw_nonneg V g (b g)
      (hv.trans_le (hV g)).le (fun p => (hbpos g p).le) p) (fun g p => hν g p.1)
  have hVs' : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  let K := fun i source target aux => weights i * K₀ i source target aux
  let row := physicalMixedGatedCleanPatternAction (B := fullB) F V b C ζ θ ρ k K
    Vs qsmall cleanMixedSourceGate (cleanMixedTargetGate Fs)
  have hbase := hpower P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ F hF b T Pmin hT hTmax hPminexp hpmin hb
    S Ps fullB k ν ρ hν hρ0 hρ1 Vs hVs
    cleanMixedSourceGate (cleanMixedTargetGate Fs)
    clean_mixed_source_gate_norm_le (clean_mixed_target_gate_norm_le Fs)
    clean_mixed_source_gate_big_permutation (clean_mixed_target_gate_big_permutation Fs)
    (physicalSmallBigAverage f)
    (clean_mixed_target_gate_mul_memory_symmetric Fs _
      (physical_small_big_average_memory_symmetric f hf))
  have heq : physicalSmallBigJointAverage (row (physicalSmallBigJointAverage f)) =
      physicalSmallBigAverage (physicalSmallBigBigAverage
        (row (physicalSmallBigBigAverage (physicalSmallBigAverage f)))) := by
    rw [physical_small_big_joint_average_eq_big_small f]
    rfl
  have hnonneg : 0 ≤ A ^ (2 * Fintype.card S) * (L ^ (-E)) ^ 2 :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (sq_nonneg _)
  have he : physicalSmallBigEnergy Vs W
      (physicalSmallBigJointAverage (row (physicalSmallBigJointAverage f))) ≤
      A ^ (2 * Fintype.card S) * (L ^ (-E)) ^ 2 * physicalSmallBigEnergy Vs W f := by
    rw [heq]
    exact (physical_small_big_average_energy_le Vs hVs' W hW _).trans
      (hbase.trans (mul_le_mul_of_nonneg_left
        (physical_small_big_average_energy_le Vs hVs' W hW f) hnonneg))
  have hn := physical_small_big_norm_le_of_energy Vs W
    (A ^ Fintype.card S * L ^ (-E)) 1
    (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (Real.rpow_nonneg hL.le _))
    zero_le_one f (physicalSmallBigJointAverage (row (physicalSmallBigJointAverage f)))
    (by simpa only [mul_pow, ← pow_mul, Nat.mul_comm, mul_one] using he)
  simp only [Real.sqrt_one, mul_one, row, K] at hn
  convert hn using 1
  all_goals congr 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_long_discrepancy (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a γ S T B : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        Real.exp (a*L) ≤ ((m+1 : ℕ) : ℝ) → (n : ℝ) ≤ Real.exp (2*L) →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_rough_test_proxy_character_discrepancy hZ (half_pos ha) hγ
    (by norm_num : (0 : ℝ) < 2) hS hT (Bsave := B+2) (by linarith),
    eventually_exp_half_le_half_exp ha, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2/Real.log 2+2)] with L hlocal hhalf hL hLbig
  intro r hr χ hrT t ht m n hm hn
  apply norm_Ioc_sum_le_rpow_of_dyadic (Real.exp_pos (a*L)) hL hLbig _ m n hm hn
  intro Y hY hYU lo hi hlohi hYlo hhi
  exact hlocal Y (hhalf.trans hY) hYU r χ hrT t ht lo hi hlohi hYlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_long_discrepancy (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a S T B : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        Real.exp (a*L) ≤ ((m+1 : ℕ) : ℝ) → (n : ℝ) ≤ Real.exp (2*L) →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_prime_proxy_character_discrepancy hZ (half_pos ha)
    hS hT (Bsave := B+2) (by linarith),
    eventually_exp_half_le_half_exp ha, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2/Real.log 2+2)] with L hlocal hhalf hL hLbig
  intro r hr χ hrT t ht m n hm hn
  apply norm_Ioc_sum_le_rpow_of_dyadic (Real.exp_pos (a*L)) hL hLbig _ m n hm hn
  intro Y hY _ lo hi hlohi hYlo hhi
  exact hlocal Y (hhalf.trans hY) r χ hrT t ht lo hi hlohi hYlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_interval_typeII_discrepancy_uniform
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {γ vMax S T B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientRoughIntervalTypeIIAlpha γ L S a v i : ℂ)*
          harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_rough_test_proxy_long_discrepancy hZ
    (by linarith : 0 < 1-vMax) hγ hS hT hprecision,
    eventually_ge_atTop (Real.log 33), eventually_ge_atTop (0 : ℝ)] with L hlong hL hL0
  intro a v hvMax r hr χ hrT t ht m n
  have hlower : Real.exp ((1-vMax)*L) ≤ Real.exp ((1-v)*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  have h33 : (33 : ℝ) ≤ Real.exp L := by
    calc
      _ = Real.exp (Real.log 33) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hL
  have hupper : 33*Real.exp L ≤ Real.exp (2*L) := by
    calc
      _ ≤ Real.exp L*Real.exp L := mul_le_mul_of_nonneg_right h33 (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simp only [ambientRoughIntervalTypeIIAlpha, ambient_rough_cofactor_range_eq_Icc,
    mul_assoc]
  apply norm_typeIIRestrict_Icc_sum_le _ _ _ _ m n (Nat.le_max_left _ _)
    (A := Real.exp ((1-vMax)*L)) (U := Real.exp (2*L))
  · exact hlower.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _)))
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans
      ((Nat.floor_le (by positivity)).trans hupper)
  · intro lo hi hlo hhi
    simpa only [mul_assoc] using hlong r χ hrT t ht lo hi hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_typeII_discrepancy
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {S T B : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientPrimeTypeIIAlpha κ L S i : ℂ)*
          harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_prime_proxy_long_discrepancy hZ
    (by norm_num : (0 : ℝ) < 2/5) hS hT hprecision,
    eventually_ge_atTop (0 : ℝ)] with L hlong hL
  intro κ hκ hκsmall r hr χ hrT t ht m n
  have hlower : Real.exp ((2/5 : ℝ)*L) ≤
      Real.exp (((1/2 : ℝ)-2*κ)*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  have hupper : Real.exp (((1/2 : ℝ)+2*κ)*L) ≤ Real.exp (2*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  simp only [ambientPrimeTypeIIAlpha, ambient_balanced_typeII_range_eq_Icc, mul_assoc]
  apply norm_typeIIRestrict_Icc_sum_le _ _ _ _ m n (Nat.le_max_left _ _)
    (A := Real.exp ((2/5 : ℝ)*L)) (U := Real.exp (2*L))
  · exact hlower.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _)))
  · exact (Nat.floor_le (by positivity)).trans hupper
  · intro lo hi hlo hhi
    simpa only [mul_assoc] using hlong r χ hrT t ht lo hi hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_uniform_shift_discrepancy
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {γ vMax S B0 Cmod Sfreq B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod + B + 5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L ^ Cmod →
      ∀ u σ : ℝ, |u| ≤ L ^ B0 → |σ| ≤ L ^ Sfreq → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientRoughIntervalTypeIIAlpha γ L S a v i : ℂ) *
          harmonicMellinWeight (u + σ) i * χ (i : ZMod r)‖ ≤ L ^ (-B) := by
  have hx : 0 ≤ max (max B0 Sfreq) Cmod :=
    hB0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ max (max B0 Sfreq) Cmod + 1 := by linarith
  filter_upwards [eventually_ambient_rough_interval_typeII_discrepancy_uniform
    hZ hγ hv hS hT (by linarith : (max (max B0 Sfreq) Cmod + 1) + B + 4 ≤ S),
    eventually_ge_atTop (2 : ℝ)] with L hdis hL
  intro a v hv' r hr χ hrange u σ hu hσ m n
  have hL1 : 1 ≤ L := by linarith
  apply hdis a v hv' r χ _ (u + σ) _ m n
  · exact hrange.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_right (max B0 Sfreq) Cmod]))
  · exact (abs_add_le_rpow_max_add_one hL hu hσ).trans
      (Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_left (max B0 Sfreq) Cmod]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_uniform_shift_discrepancy
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {S B0 Cmod Sfreq B : ℝ}
    (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod + B + 5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / 50 →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L ^ Cmod →
      ∀ u σ : ℝ, |u| ≤ L ^ B0 → |σ| ≤ L ^ Sfreq → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientPrimeTypeIIAlpha κ L S i : ℂ) *
          harmonicMellinWeight (u + σ) i * χ (i : ZMod r)‖ ≤ L ^ (-B) := by
  have hx : 0 ≤ max (max B0 Sfreq) Cmod :=
    hB0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ max (max B0 Sfreq) Cmod + 1 := by linarith
  filter_upwards [eventually_ambient_prime_typeII_discrepancy hZ hS hT
    (by linarith : (max (max B0 Sfreq) Cmod + 1) + B + 4 ≤ S),
    eventually_ge_atTop (2 : ℝ)] with L hdis hL
  intro κ hκ hκ' r hr χ hrange u σ hu hσ m n
  have hL1 : 1 ≤ L := by linarith
  apply hdis κ hκ hκ' r χ _ (u + σ) _ m n
  · exact hrange.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_right (max B0 Sfreq) Cmod]))
  · exact (abs_add_le_rpow_max_add_one hL hu hσ).trans
      (Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_left (max B0 Sfreq) Cmod]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_mellin_low_factor
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {γ vMax S B0 Cmod Sfreq B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod+B+5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^Cmod →
      ∀ ν : ℝ, |ν| ≤ L^Sfreq →
        (∀ n : ℕ, 0 < n → ‖ambientRoughMellinCoefficient γ L S a v ν χ n‖ ≤ 1) ∧
        ∀ u : ℝ, |u| ≤ L^B0 → ∀ lo hi : ℕ,
          ‖∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γ L S a v ν χ n*
            harmonicMellinWeight u n‖ ≤ L^(-B) := by
  filter_upwards [eventually_ambient_rough_uniform_shift_discrepancy hZ hγ hv hS hB0 hprecision,
    eventually_rough_typeII_restriction_properties hγ] with L hlow hbound
  intro a v hv' q hqInst χ hq ν hν
  constructor
  · intro n hn
    have halpha : ‖(ambientRoughIntervalTypeIIAlpha γ L S a v n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,ambientRoughIntervalTypeIIAlpha] using
        (hbound S (ambientRoughCofactorRange L a v) n).1
    have hphase : ‖(n : ℂ)^((ν : ℂ)*Complex.I)‖ = 1 := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
      simp
    unfold ambientRoughMellinCoefficient
    rw [norm_mul,norm_mul,hphase,mul_one]
    exact (mul_le_mul halpha (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro u hu lo hi
    rw [ambient_rough_mellin_polynomial_eq]
    exact hlow a v hv' q χ hq u ν hu hν lo hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_mellin_low_factor
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {S B0 Cmod Sfreq B : ℝ}
    (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod+B+5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^Cmod →
      ∀ ν : ℝ, |ν| ≤ L^Sfreq →
        (∀ n : ℕ, 0 < n → ‖ambientPrimeMellinCoefficient κ L S ν χ n‖ ≤ 1) ∧
        ∀ u : ℝ, |u| ≤ L^B0 → ∀ lo hi : ℕ,
          ‖∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κ L S ν χ n*
            harmonicMellinWeight u n‖ ≤ L^(-B) := by
  filter_upwards [eventually_ambient_prime_uniform_shift_discrepancy hZ hS hB0 hprecision,
    eventually_balanced_typeII_coefficient_properties S hS] with L hlow hbound
  intro κ hκ hκmax q hqInst χ hq ν hν
  constructor
  · intro n hn
    have halpha : ‖(ambientPrimeTypeIIAlpha κ L S n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        (hbound κ hκ hκmax n).1
    have hphase : ‖(n : ℂ)^((ν : ℂ)*Complex.I)‖ = 1 := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
      simp
    unfold ambientPrimeMellinCoefficient
    rw [norm_mul,norm_mul,hphase,mul_one]
    exact (mul_le_mul halpha (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro u hu lo hi
    rw [ambient_prime_mellin_polynomial_eq]
    exact hlow κ hκ hκmax q χ hq u ν hu hν lo hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ambient_prime_four_factor_integral_decay_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a beta c d Bcoeff A As H Et aLong : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hAs : A+2*Et+21 ≤ 2*As) (hH : A+2*Et+23 ≤ 2*H)
    (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ, A+B0+2*Et+7 ≤ 2*Bsave →
      ∀ S : ℝ, 0 ≤ S → max (max B0 Sfreq) Cmod+Bsave+5 ≤ S →
      ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ c*L →
      Real.exp (L^a)/2 ≤ P → P ≤ Real.exp (L^beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (lo hi : ℕ) (F : Finset ℕ) (γT : ℕ → ℂ) (UM UT BT : ℝ),
      0 < UM → 1 ≤ UT → 0 ≤ BT → BT ≤ L^Et →
      (∀ n ∈ F, ‖γT n‖ ≤ BT) →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (q : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ c*L →
      (∫ u in Set.Icc (-R) R,
        ‖primeReciprocalPolynomial s coeff u *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)), harmonicMellinWeight (u+σ) n*χ (n : ZMod q))*
          (∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κM L S ν χM n*harmonicMellinWeight u n)*
          (∑ n ∈ F, γT n*harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨B0,hB0,hmain⟩ := exists_literal_four_factor_integral_decay_log_radius
    (E := Et) ha ha1 hbeta hc hd hBcoeff hAs0 haLong hAs hH Tmod Sshift
  refine ⟨B0,hB0,?_⟩
  intro Bsave hsave S hS hprecision
  filter_upwards [hmain Bsave hsave,
    eventually_ambient_prime_mellin_low_factor hZ hS hB0.le hprecision]
    with L hdecay hlow
  intro s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    lo hi F γT UM UT BT hUM hUT hBT hBTpow hγT hMband hFband
    κM ν qM hqMInst χM hκ hκmax hqM hν UQ Alo Blo σ q hqInst χ hUQ hQA hAB hBQ hq hσ
    hmeanScale hresScale hlog
  have hM := hlow κM hκ hκmax qM χM hqM ν hν
  apply hdecay s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    (Ioc lo hi) F (ambientPrimeMellinCoefficient κM L S ν χM) γT
    UM UT 1 BT hUM hUT zero_le_one hBT (by simpa only [one_mul] using hBTpow) hBTpow
    (fun n hn => hM.1 n ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1))
    hγT hMband hFband UQ Alo Blo σ q χ hUQ hQA hAB hBQ hq hσ hmeanScale hresScale hlog
  intro u _ hu
  exact hM.2 u hu lo hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ambient_rough_four_factor_integral_decay_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24))
    {a beta c d Bcoeff A As H Et aLong γrough vMax : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (hAs : A+2*Et+21 ≤ 2*As) (hH : A+2*Et+23 ≤ 2*H)
    (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ, A+B0+2*Et+7 ≤ 2*Bsave →
      ∀ S : ℝ, 0 ≤ S → max (max B0 Sfreq) Cmod+Bsave+5 ≤ S →
      ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ c*L →
      Real.exp (L^a)/2 ≤ P → P ≤ Real.exp (L^beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (lo hi : ℕ) (F : Finset ℕ) (γT : ℕ → ℂ) (UM UT BT : ℝ),
      0 < UM → 1 ≤ UT → 0 ≤ BT → BT ≤ L^Et →
      (∀ n ∈ F, ‖γT n‖ ≤ BT) →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (q : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ c*L →
      (∫ u in Set.Icc (-R) R,
        ‖primeReciprocalPolynomial s coeff u *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)), harmonicMellinWeight (u+σ) n*χ (n : ZMod q))*
          (∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γrough L S aM v ν χM n*harmonicMellinWeight u n)*
          (∑ n ∈ F, γT n*harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨B0,hB0,hmain⟩ := exists_literal_four_factor_integral_decay_log_radius
    (E := Et) ha ha1 hbeta hc hd hBcoeff hAs0 haLong hAs hH Tmod Sshift
  refine ⟨B0,hB0,?_⟩
  intro Bsave hsave S hS hprecision
  filter_upwards [hmain Bsave hsave,
    eventually_ambient_rough_mellin_low_factor hZ hγ hv hS hB0.le hprecision]
    with L hdecay hlow
  intro s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    lo hi F γT UM UT BT hUM hUT hBT hBTpow hγT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ q hqInst χ hUQ hQA hAB hBQ hq hσ
    hmeanScale hresScale hlog
  have hM := hlow aM v hvM qM χM hqM ν hν
  apply hdecay s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    (Ioc lo hi) F (ambientRoughMellinCoefficient γrough L S aM v ν χM) γT
    UM UT 1 BT hUM hUT zero_le_one hBT (by simpa only [one_mul] using hBTpow) hBTpow
    (fun n hn => hM.1 n ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1))
    hγT hMband hFband UQ Alo Blo σ q χ hUQ hQA hAB hBQ hq hσ hmeanScale hresScale hlog
  intro u _ hu
  exact hM.2 u hu lo hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_original_filtered_prime_integral_precision_with_residual_multiplier_log_radius
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ ρ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) → (∀ n, ‖ρ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∫ u in Set.Icc (-R) R,
        ‖(∑ p ∈ s, (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p)*harmonicMellinWeight u p) *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
            typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n)*
          (∑ n ∈ (Ioc lo hi).filter (fun n =>
              (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
              χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n)*
          (∑ n ∈ F, candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) n*
              harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  refine ⟨C,hC,?_⟩
  intro B
  let X := max 0 ((A+2*(C+B)+23)/2)
  have hAs0 : 0 ≤ X := le_max_left _ _
  have hX : (A+2*(C+B)+23)/2 ≤ X := le_max_right _ _
  have hAs : A+2*(C+B)+21 ≤ 2*X := by linarith
  have hH : A+2*(C+B)+23 ≤ 2*X := by linarith
  obtain ⟨B0,hB0,hmain⟩ := exists_ambient_prime_four_factor_integral_decay_log_radius
    (a := (1/10 : ℝ)) (beta := (1/5 : ℝ)) (Et := C+B) hZ
    (by norm_num) (by norm_num) (by norm_num) hcLog hd hBcoeff hAs0 haLong
    hAs hH Tmod Sshift Cmod Sfreq
  let Bsave := (A+B0+2*(C+B)+7)/2
  have hsave : A+B0+2*(C+B)+7 ≤ 2*Bsave := by dsimp [Bsave]; linarith
  refine ⟨max 0 (max (max B0 Sfreq) Cmod+Bsave+5), le_max_left _ _, ?_⟩
  intro S hS0
  have hS : 0 ≤ S := (le_max_left _ _).trans hS0
  have hprecision : max (max B0 Sfreq) Cmod+Bsave+5 ≤ S := (le_max_right _ _).trans hS0
  filter_upwards [hmain Bsave hsave S hS hprecision,hres,hsmall,eventually_gt_atTop (0 : ℝ)]
    with L hdecay hresL hsmallL hL
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ρ ht hb hκ hρ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  obtain ⟨hsprime,hPlo,hPhi,hcoeff⟩ := hsmallL g hg s P hs hne hsp
  have hT := hresL B r jStar hr hj take hkeep ξ tmarks umarks big b κ
    (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n) ht hb hκ
    (fun n => by
      rw [norm_mul]
      exact (mul_le_mul (character_typeIIPhase_norm_le χT τT n) (hρ n)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hbound := hdecay s hsprime
    (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (p.val : ZMod qP)*typeIIPhase τP p.val))
    Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp
    (hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n))
    lo hi F (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
      tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n*ρ n))
    UM UT (L^(C+B)) hUM hUT (Real.rpow_nonneg hL.le _) le_rfl
    (fun n _ => hT n) hMband hFband
    κM ν qM χM hκM hκmax hqM hν UQ Alo Blo σ qQ χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog
  have hQeq (u : ℝ) :
      (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        typeIIPhase σ n*χQ (n : ZMod qQ)*harmonicMellinWeight u n) =
      ∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        harmonicMellinWeight (u+σ) n*χQ (n : ZMod qQ) := by
    apply sum_congr rfl
    intro n _
    rw [mul_right_comm,typeIIPhase_harmonic_mellin_shift]
  have hMeq (u : ℝ) :
      (∑ n ∈ Ioc lo hi, (ambientPrimeTypeIIAlpha κM L S n : ℂ)*
        χM (n : ZMod qM)*typeIIPhase ν n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κM L S ν χM n*harmonicMellinWeight u n := by
    apply sum_congr rfl
    intro n hn
    rw [ambient_prime_original_phase_coefficient κM L S ν χM
      ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1)]
  have hPeq (u : ℝ) := prime_reciprocal_polynomial_eq_harmonic_sum s
    (fun n : ℕ => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
      (χP (n : ZMod qP)*typeIIPhase τP n)) u
  simpa only [typeIIRestrict_nonzero_phase_mellin_sum,hPeq,hQeq,hMeq] using hbound
end Bounty.WeakZeroFree
end
