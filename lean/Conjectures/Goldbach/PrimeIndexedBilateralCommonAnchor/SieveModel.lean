import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveTransfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockFactors
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockSieve
import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelPrimes

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]

theorem sieveMean_primes (S : Finset ℕ) (hs : sievePrimes Q S)
    (F : ℕ → (ι → ZMod Q) → ℝ) (hf : ∀ p ∈ S, sieveDepends {p} (F p)) :
    sieveMean (fun x => ∏ p ∈ S, F p x) = ∏ p ∈ S, sieveMean (F p) := by
  refine sieveMean_indep S (fun p => {p}) ?_ ?_ F hf
  · intro p hp q hq
    obtain rfl := mem_singleton.mp hq
    exact hs _ hp
  · intro i _ j _ h
    simpa using h

variable [MeasurableSpace (ι → ZMod Q)] [MeasurableSingletonClass (ι → ZMod Q)]

theorem sieveMean_event (A : Set (ι → ZMod Q)) (c : ℝ) :
    sieveMean (fun x => 1 + c * (if x ∈ A then (1:ℝ) else 0)) =
      1 + c * (blockProb (ι → ZMod Q)).real A := by
  have he : sieveMean (fun x => if x ∈ A then (1:ℝ) else 0) =
      (blockProb (ι → ZMod Q)).real A := by
    rw [sieveMean,blockProb_real]
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← he, ← sieveMean_scale]
  simp only [sieveMean,sum_add_distrib,add_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
    div_self (by positivity : (Fintype.card (ι → ZMod Q):ℝ) ≠ 0)]

theorem sieve_block_factor (S : Finset ℕ) (hs : sievePrimes Q S)
    (A : ℕ → Set (ι → ZMod Q)) (ha : ∀ p ∈ S, sieveDepends {p} (fun x => x ∈ A p)) :
    blockFactor (blockProb (ι → ZMod Q)) S A := by
  intro c
  rw [blockProb_integral]
  refine (sieveMean_primes S hs
    (fun p x => 1 + c * (if x ∈ A p then (1:ℝ) else 0)) ?_).trans ?_
  · intro p hp x y hxy
    dsimp only
    rw [show (x ∈ A p) = (y ∈ A p) from ha p hp x y hxy]
  · exact prod_congr rfl fun p _ => sieveMean_event (A p) c

theorem sieve_event_split (S T : Finset ℕ) (hs : sievePrimes Q S) (ht : sievePrimes Q T)
    (hd : Disjoint S T) (U : (ι → ZMod Q) → ℝ) (hu : sieveDepends T U)
    (A : ℕ → Set (ι → ZMod Q)) (ha : ∀ p ∈ S, sieveDepends {p} (fun x => x ∈ A p)) (c : ℝ) :
    sieveMean (fun x => U x * ∏ p ∈ S, (1 + c * (if x ∈ A p then (1:ℝ) else 0))) =
      sieveMean U * ∏ p ∈ S, (1 + c * (blockProb (ι → ZMod Q)).real (A p)) := by
  have h : sieveDepends S (fun x => ∏ p ∈ S, (1 + c * (if x ∈ A p then (1:ℝ) else 0))) := by
    intro x y hxy
    refine prod_congr rfl fun p hp => ?_
    have he : (x ∈ A p) = (y ∈ A p) := ha p hp x y
      (fun q hq => hxy q ((mem_singleton.mp hq).symm ▸ hp))
    rw [he]
  have hb := sieve_block_factor S hs A ha c
  rw [blockProb_integral] at hb
  rw [sieveMean_disjoint ht hs hd.symm hu h]
  exact congrArg (fun r => sieveMean U * r) hb

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]
  [MeasurableSpace (ι → ZMod Q)] [MeasurableSingletonClass (ι → ZMod Q)]

omit [NeZero Q] [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ZMod Q)]
  [MeasurableSingletonClass (ι → ZMod Q)] in
theorem sieve_empty_test (S : Finset ℕ) (A : ℕ → Set (ι → ZMod Q)) (x : ι → ZMod Q) :
    (if (S.filter fun p => x ∈ A p) = ∅ then (1:ℝ) else 0) =
      ∏ p ∈ S, (1 + (-1) * (if x ∈ A p then (1:ℝ) else 0)) := by
  split
  next he =>
    symm
    refine prod_eq_one fun p hp => ?_
    have hx : x ∉ A p := fun hx =>
      (notMem_empty p) (he ▸ (mem_filter.mpr ⟨hp,hx⟩ : p ∈ S.filter fun p => x ∈ A p))
    simp [hx]
  next he =>
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact (prod_eq_zero h (by simp [h'])).symm

/-- Small-prime exclusions against a nonnegative independent weight.
Both the main and the tail products are taken on the original modulus. -/
theorem sieve_local_model
    (S T : Finset ℕ) (hs : sievePrimes Q S) (ht : sievePrimes Q T) (hst : Disjoint S T)
    (k : ℕ) (hk : Even k) (z : ℝ) (hz : 1 ≤ z) (hb : ∀ p ∈ S, (p:ℝ) ≤ z)
    (A : ℕ → Set (ι → ZMod Q)) (ha : ∀ p ∈ S, sieveDepends {p} (fun x => x ∈ A p))
    (U : (ι → ZMod Q) → ℝ) (hU : ∀ x, 0 ≤ U x) (hu : sieveDepends T U)
    (K : Finset (ι → ℤ)) (C D : ℝ) (hc : sieveCost ι Q U C)
    (hd : ∀ {w : (ι → ZMod Q) → ℝ} {c : ℝ}, sieveCost ι Q w c →
      |sieveSum K w - K.card * sieveMean w| ≤ c * D) :
    let F := fun x => U x * (if (S.filter fun p => x ∈ A p) = ∅ then (1:ℝ) else 0)
    let a := fun p => (blockProb (ι → ZMod Q)).real (A p)
    |sieveSum K F - K.card * (sieveMean U * ∏ p ∈ S, (1 - a p))| ≤
      2 * C * (z^k)^2 * D +
        2 * K.card * ((2:ℝ)⁻¹^k * (sieveMean U * ∏ p ∈ S, (1 + 2 * a p))) := by
  intro F a
  have hw (p : ℕ) (h : p ∈ S) : sieveCost ι Q (fun x => if x ∈ A p then 1 else 0) p := by
    let : NeZero p := ⟨(hs _ h).1.ne_zero⟩
    exact (ha p h).cost (hs _ h).2
  have hl := sieve_block_transfer S (fun p h => (hs p h).1) k hk z hz hb
    (fun p x => x ∈ A p) hw U hU K C D hc hd
  have he : sieveMean F = sieveMean U * ∏ p ∈ S, (1 - a p) := by
    unfold F
    simp_rw [sieve_empty_test]
    simpa only [neg_one_mul, sub_eq_add_neg, a] using sieve_event_split S T hs ht hst U hu A ha (-1)
  rw [← he]
  dsimp only [F,a]
  rw [← sieve_event_split S T hs ht hst U hu A ha 2]
  exact hl

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {ι γ : Type*} [Fintype γ] {Q : ℕ} [NeZero Q]

noncomputable def atomBunch (B : Finset ℕ) (k : ℕ)
    (A : ℕ → γ → Set (ι → ZMod Q)) (x : ι → ZMod Q) : ℝ :=
  ∏ j, E k (blockHits B A x j)

omit [NeZero Q] in
theorem atomBunch_nonneg (B : Finset ℕ) (k : ℕ) (hk : Even k)
    (A : ℕ → γ → Set (ι → ZMod Q)) (x : ι → ZMod Q) : 0 ≤ atomBunch B k A x := by
  exact prod_nonneg fun j _ => le_trans (by split <;> norm_num)
    (E_lower k hk (blockHits B A x j))

omit [NeZero Q] in
theorem atomBunch_depends (B : Finset ℕ) (k : ℕ) (A : ℕ → γ → Set (ι → ZMod Q))
    (ha : ∀ p ∈ B, ∀ j, sieveDepends {p} (fun x => x ∈ A p j)) :
    sieveDepends B (atomBunch B k A) := by
  intro x y hxy
  refine prod_congr rfl fun j _ => congrArg (E k) ?_
  refine filter_congr fun p hp => ?_
  exact Iff.of_eq (ha p hp j x y (fun q hq => hxy q ((mem_singleton.mp hq).symm ▸ hp)))

noncomputable def atomLargeWeight (B : ℕ → Finset ℕ) (n : ℕ)
    (A : ℕ → γ → Set (ι → ZMod Q)) (x : ι → ZMod Q) : ℝ :=
  ∏ i ∈ range n, atomBunch (B i) (2*(i+1)) A x

omit [NeZero Q] in
theorem atomLargeWeight_nonneg (B : ℕ → Finset ℕ) (n : ℕ)
    (A : ℕ → γ → Set (ι → ZMod Q)) (x : ι → ZMod Q) : 0 ≤ atomLargeWeight B n A x :=
  prod_nonneg fun _ _ => atomBunch_nonneg _ _ (even_two_mul _) A x

omit [NeZero Q] in
theorem atomLargeWeight_depends (B : ℕ → Finset ℕ) (n : ℕ)
    (A : ℕ → γ → Set (ι → ZMod Q))
    (ha : ∀ p ∈ (range n).biUnion B, ∀ j, sieveDepends {p} (fun x => x ∈ A p j)) :
    sieveDepends ((range n).biUnion B) (atomLargeWeight B n A) := by
  intro x y hxy
  refine prod_congr rfl fun i hi => atomBunch_depends _ _ _ ?_ x y ?_
  · exact fun p hp => ha p (mem_biUnion.mpr ⟨i,hi,hp⟩)
  · exact fun p hp => hxy p (mem_biUnion.mpr ⟨i,hi,hp⟩)

theorem atomLargeWeight_cost (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (A : ℕ → γ → Set (ι → ZMod Q))
    (hs : sievePrimes Q ((range n).biUnion (atomBlock S R z)))
    (ha : ∀ p ∈ (range n).biUnion (atomBlock S R z), ∀ j, sieveDepends {p} (fun x => x ∈ A p j)) :
    sieveCost ι Q (atomLargeWeight (atomBlock S R z) n A) (R^(16*Fintype.card γ)) := by
  let F := fun j i x => E (2*(i+1)) (blockHits (atomBlock S R z i) A x j)
  have he : atomLargeWeight (atomBlock S R z) n A =
      fun x => ∏ j, ∏ i ∈ range n, F j i x := by
    funext x
    exact prod_comm
  rw [he,← card_univ]
  refine atom_grow_finset _ n R hR F ?_
  intro j _ i hi
  have hu (p : ℕ) (h : p ∈ atomBlock S R z i) :
      p ∈ (range n).biUnion (atomBlock S R z) := mem_biUnion.mpr ⟨i,mem_range.mpr hi,h⟩
  refine (block_cut_cost (atomBlock S R z i) (fun p h => (hs p (hu p h)).1) _
    _ (Real.one_le_rpow hR (by positivity)) (fun _ h => (mem_filter.mp h).2.2)
    (fun p x => x ∈ A p j) ?_).1
  intro p hp
  let : NeZero p := ⟨(hs p (hu p hp)).1.ne_zero⟩
  exact (ha p (hu p hp) j).cost (hs p (hu p hp)).2

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

variable {ι γ : Type*} [Fintype γ] [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]
  [MeasurableSpace (ι → ZMod Q)] [MeasurableSingletonClass (ι → ZMod Q)]

theorem atomBunch_bound (y : ℝ) (hy : 50 ≤ y)
    (B : Finset ℕ) (hs : sievePrimes Q B) (hb : ∀ p ∈ B, y < (p:ℝ) ∧ (p:ℝ) ≤ y^2)
    (A : ℕ → γ → Set (ι → ZMod Q)) (k : ℕ) (hk : Even k) (hm : Fintype.card γ ≤ 20)
    (ha : ∀ p ∈ B, ∀ j, sieveDepends {p} (fun x => x ∈ A p j))
    (h₁ : ∀ p ∈ B, ∀ j, (blockProb _).real (A p j) = 1/(p:ℝ))
    (h₂ : ∀ p ∈ B, ∀ i j, i ≠ j → (blockProb _).real (A p i ∩ A p j) ≤ 1/(p:ℝ)^2) :
    sieveMean (atomBunch B k A) * (∏ p ∈ B, (p:ℝ)/(p-1))^Fintype.card γ ≤
    Real.exp (∑ p ∈ B, (1000:ℝ)/(p:ℝ)^2) + (2:ℝ)⁻¹^k * blockSieveError (Fintype.card γ) := by
  have hd : blockFactor (blockProb (ι → ZMod Q)) B (fun p => ⋃ j, A p j) := by
    refine sieve_block_factor B hs _ ?_
    intro p hp x y hxy
    apply propext
    simp only [Set.mem_iUnion]
    exact exists_congr fun j => iff_of_eq (ha p hp j x y hxy)
  have hu := block_uniform (blockProb _) y hy B (fun p hp => ⟨(hs p hp).1,hb p hp⟩)
    A k hk hm h₁ h₂ hd
  rw [blockProb_integral] at hu
  exact hu

/-- A uniform bound for the normalized contribution from all large primes.
The number and endpoints of the square-root blocks do not enter the constant. -/
theorem atomLargeWeight_bound (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R) (hz : 50 ≤ z)
    (n : ℕ) (A : ℕ → γ → Set (ι → ZMod Q)) (hm : Fintype.card γ ≤ 20)
    (hs : sievePrimes Q ((range n).biUnion (atomBlock S R z)))
    (ha : ∀ p ∈ (range n).biUnion (atomBlock S R z), ∀ j, sieveDepends {p} (fun x => x ∈ A p j))
    (h₁ : ∀ p ∈ (range n).biUnion (atomBlock S R z), ∀ j, (blockProb _).real (A p j) = 1/(p:ℝ))
    (h₂ : ∀ p ∈ (range n).biUnion (atomBlock S R z), ∀ i j, i ≠ j →
      (blockProb _).real (A p i ∩ A p j) ≤ 1/(p:ℝ)^2) :
    sieveMean (atomLargeWeight (atomBlock S R z) n A) *
        (∏ p ∈ (range n).biUnion (atomBlock S R z), (p:ℝ)/(p-1))^Fintype.card γ ≤
      Real.exp (20 + blockSieveError (Fintype.card γ)) := by
  let B := atomBlock S R z
  let U := fun i => atomBunch (B i) (2*(i+1)) A
  have hd := atomBlock_disjoint S R z hR n
  have hu (i : ℕ) (hi : i ∈ range n) (p : ℕ) (hp : p ∈ B i) :
      p ∈ (range n).biUnion B := mem_biUnion.mpr ⟨i,hi,hp⟩
  have ht (i : ℕ) (hi : i ∈ range n) : sievePrimes Q (B i) :=
    fun p hp => hs p (hu i hi p hp)
  have hl (i : ℕ) (_ : i < n) (p : ℕ) (hp : p ∈ B i) : 50 < p := by
    have he : (50:ℝ) < p := hz.trans_lt (max_lt_iff.mp (mem_filter.mp hp).2.1).1
    exact_mod_cast he
  have hm' := sieveMean_indep (range n) B ht hd U
    (fun i hi => atomBunch_depends _ _ A (fun p hp => ha p (hu i hi p hp)))
  change sieveMean (fun x => ∏ i ∈ range n, U i x) * _ ≤ _
  rw [hm',prod_biUnion hd,← prod_pow,← prod_mul_distrib]
  refine block_product_bound _ n _ B hd hl ?_
  intro i hi
  have hi' := mem_range.mpr hi
  constructor
  · refine mul_nonneg (sieveMean_nonneg (atomBunch_nonneg _ _ (even_two_mul _) A))
      (pow_nonneg (prod_nonneg ?_) _)
    intro p hp
    have h50 : (50:ℝ) < p := by exact_mod_cast hl i hi p hp
    exact div_nonneg (by positivity) (by linarith)
  · exact atomBunch_bound _ (hz.trans (le_max_left _ _)) _ (ht i hi')
      (fun p hp => (atomBlock_bounds S R z hR i p hp).2) A _ (even_two_mul _) hm
      (fun p hp => ha p (hu i hi' p hp)) (fun p hp => h₁ p (hu i hi' p hp))
      (fun p hp => h₂ p (hu i hi' p hp))

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical

namespace BilateralAnchor

/-- The reduction of a uniform vector has the uniform law on the smaller modulus. -/
theorem blockProb_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q q : ℕ} [NeZero Q] [NeZero q] (hd : q ∣ Q)
    [MeasurableSpace (ι → ZMod Q)] [MeasurableSingletonClass (ι → ZMod Q)]
    [MeasurableSpace (ι → ZMod q)] [MeasurableSingletonClass (ι → ZMod q)]
    (A : Set (ι → ZMod q)) :
    (blockProb (ι → ZMod Q)).real
        ((fun x i => ZMod.castHom hd (ZMod q) (x i)) ⁻¹' A) =
      (blockProb (ι → ZMod q)).real A := by
  let π (x : ι → ZMod Q) := fun i => ZMod.castHom hd (ZMod q) (x i)
  have he : (π ⁻¹' A).indicator (1 : (ι → ZMod Q) → ℝ) =
      fun x => A.indicator (1 : (ι → ZMod q) → ℝ) (π x) := by
    funext x
    simp [Set.indicator]
  rw [← integral_indicator_one (Set.toFinite (π ⁻¹' A)).measurableSet,
    ← integral_indicator_one (Set.toFinite A).measurableSet, he,
    blockProb_integral, blockProb_integral]
  exact block_projection Q q hd (A.indicator 1)

/-- The event that the shifted form indexed by i vanishes modulo p.
Taking representatives keeps the definition available for all p at once. -/
def atomLocalHit (Q : ℕ) (b : Fin 20 → ℤ) (p : ℕ) (i : Fin 20) :
    Set (Fin 6 → ZMod Q) :=
  {x | (b i : ZMod p) + ∑ k, (boxCoeffs i k : ZMod p) * ((x k).val : ZMod p) = 0}

variable {Q p : ℕ} [NeZero Q] [Fact p.Prime]

theorem atomLocalHit_project (hd : p ∣ Q) (b : Fin 20 → ℤ) (i : Fin 20) :
    atomLocalHit Q b p i =
      (fun x k => ZMod.castHom hd (ZMod p) (x k)) ⁻¹' cubeHit i (b i : ZMod p) := by
  have hcast (z : ZMod Q) : ZMod.castHom hd (ZMod p) z = (z.val : ZMod p) := by
    calc
      _ = ZMod.castHom hd (ZMod p) (z.val : ZMod Q) := by rw [ZMod.natCast_zmod_val]
      _ = _ := map_natCast _ _
  ext x
  simp only [atomLocalHit, Set.mem_ofPred_eq, Set.mem_preimage, cubeHit, hcast]

theorem atomLocalHit_depends (hd : p ∣ Q) (b : Fin 20 → ℤ) (i : Fin 20) :
    sieveDepends {p} (fun x => x ∈ atomLocalHit Q b p i) := by
  intro x y h
  rw [atomLocalHit_project hd]
  exact congrArg (fun z => z ∈ cubeHit i (b i : ZMod p)) (funext (h p (mem_singleton_self _) hd))

private theorem atomLocalHit_agree_filters {X : Type*} {h k : Fintype X} {f g : X → Prop}
    {hf : DecidablePred f} {hg : DecidablePred g} (hfg : ∀ x, f x ↔ g x) :
    @Finset.filter X f hf (@Finset.univ X h) = @Finset.filter X g hg (@Finset.univ X k) := by
  have he : h = k := Subsingleton.elim _ _
  subst k
  have he' : f = g := funext fun x => propext (hfg x)
  subst g
  rw [Subsingleton.elim hf hg]

/-- Each of the eight step forms has a coefficient equal to one, including
over the fields of order two and three. -/
theorem cubeHit_step [MeasurableSpace (Fin 6 → ZMod p)]
    [MeasurableSingletonClass (Fin 6 → ZMod p)] (i : Fin 20) (hi : 12 ≤ i.val) (b : ZMod p) :
    (blockProb (Fin 6 → ZMod p)).real (cubeHit i b) = 1 / (p:ℝ) := by
  have hs : ∃ s : Fin 6, boxCoeffs i s = 1 := by
    revert i
    decide +kernel
  obtain ⟨s,hs⟩ := hs
  have he := block_single (fun k => (boxCoeffs i k : ZMod p)) b s (by simp [hs])
  rw [ZMod.card] at he
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  rw [blockProb_real, div_eq_div_iff (by positivity) (by positivity), one_mul]
  norm_cast
  convert! he using 1 <;> congr 2
  · exact atomLocalHit_agree_filters fun _ => Iff.rfl
  · exact Subsingleton.elim _ _

variable [MeasurableSpace (Fin 6 → ZMod Q)] [MeasurableSingletonClass (Fin 6 → ZMod Q)]

theorem atomLocalHit_mass (hd : p ∣ Q) (hp : 3 < p) (b : Fin 20 → ℤ) (i : Fin 20) :
    (blockProb (Fin 6 → ZMod Q)).real (atomLocalHit Q b p i) = 1 / (p:ℝ) := by
  let : MeasurableSpace (Fin 6 → ZMod p) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod p) := ⟨fun _ => trivial⟩
  rw [atomLocalHit_project hd, blockProb_projection hd, cubeHit_mass hp]

theorem atomLocalHit_pair (hd : p ∣ Q) (hp : 3 < p) (b : Fin 20 → ℤ) (i j : Fin 20)
    (hij : i ≠ j) :
    (blockProb (Fin 6 → ZMod Q)).real (atomLocalHit Q b p i ∩ atomLocalHit Q b p j) =
      1 / (p : ℝ)^2 := by
  let : MeasurableSpace (Fin 6 → ZMod p) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod p) := ⟨fun _ => trivial⟩
  rw [atomLocalHit_project hd, atomLocalHit_project hd, ← Set.preimage_inter,
    blockProb_projection hd, cubeHit_pair hp i j hij]

theorem atomLocalHit_step (hd : p ∣ Q) (b : Fin 20 → ℤ) (i : Fin 20) (hi : 12 ≤ i.val) :
    (blockProb (Fin 6 → ZMod Q)).real (atomLocalHit Q b p i) = 1 / (p : ℝ) := by
  let : MeasurableSpace (Fin 6 → ZMod p) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod p) := ⟨fun _ => trivial⟩
  rw [atomLocalHit_project hd, blockProb_projection hd, cubeHit_step i hi]

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical

namespace BilateralAnchor

/-- The event that at least one of the selected forms vanishes at p. -/
def atomUnion (Q : ℕ) (b : Fin 20 → ℤ) (p : ℕ) (J : Finset (Fin 20)) :
    Set (Fin 6 → ZMod Q) :=
  ⋃ i : ↥J, atomLocalHit Q b p i.val

variable {Q p : ℕ} [NeZero Q]

theorem atomUnion_depends [Fact p.Prime] (hd : p ∣ Q) (b : Fin 20 → ℤ)
    (J : Finset (Fin 20)) : sieveDepends {p} (fun x => x ∈ atomUnion Q b p J) := by
  intro x y h
  apply propext
  simp only [atomUnion, Set.mem_iUnion]
  exact exists_congr fun i => iff_of_eq (atomLocalHit_depends hd b i.val x y h)

private theorem atom_rows_le (J : Finset (Fin 20)) : J.card ≤ 20 := by
  simpa only [Fintype.card_fin] using card_le_univ J

variable [MeasurableSpace (Fin 6 → ZMod Q)] [MeasurableSingletonClass (Fin 6 → ZMod Q)]

/-- A union bound valid also at the two small primes when the chosen
indices are restricted to the eight step forms. -/
theorem atomUnion_mass [Fact p.Prime] (hd : p ∣ Q) (b : Fin 20 → ℤ)
    (J : Finset (Fin 20)) (hsmall : p ≤ 3 → ∀ i ∈ J, 12 ≤ i.val) :
    (blockProb (Fin 6 → ZMod Q)).real (atomUnion Q b p J) ≤ 20 / (p : ℝ) := by
  have hu (i : ↥J) : (blockProb (Fin 6 → ZMod Q)).real (atomLocalHit Q b p i.val) =
      1 / (p : ℝ) := by
    rcases le_or_gt p 3 with hp|hp
    · exact atomLocalHit_step hd b i.val (hsmall hp i.val i.property)
    · exact atomLocalHit_mass hd hp b i.val
  refine (measureReal_iUnion_fintype_le (μ := blockProb (Fin 6 → ZMod Q))
    (fun i : ↥J => atomLocalHit Q b p i.val)).trans ?_
  simp only [hu, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast atom_rows_le J) (Nat.cast_nonneg _)

/-- Local density relative to the independent avoidance model. -/
noncomputable def atomDensity (Q : ℕ) [NeZero Q] [MeasurableSpace (Fin 6 → ZMod Q)]
    (b : Fin 20 → ℤ) (p : ℕ) (J : Finset (Fin 20)) : ℝ :=
  (1 - (blockProb (Fin 6 → ZMod Q)).real (atomUnion Q b p J)) *
    ((p : ℝ)/(p-1))^J.card

theorem atomDensity_cube [Fact p.Prime] (hd : p ∣ Q) (b : Fin 20 → ℤ)
    (V : Finset (Fin 8)) :
    atomDensity Q b p (cubeRows V) = cubeDensity b V p := by
  let : MeasurableSpace (Fin 6 → ZMod p) := ⊤
  let : MeasurableSingletonClass (Fin 6 → ZMod p) := ⟨fun _ => trivial⟩
  rw [atomDensity, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
    cubeDensity, dite_eq_left (Fact.out : p.Prime)]
  simp only [atomUnion, atomLocalHit_project hd, ← Set.preimage_iUnion,
    ← Set.preimage_compl, blockProb_projection hd, Fintype.card_coe]

theorem atomDensity_bound [Fact p.Prime] (hd : p ∣ Q) (hp : 50 < p)
    (b : Fin 20 → ℤ) (J : Finset (Fin 20)) :
    |atomDensity Q b p J - 1| ≤ 1000 / (p : ℝ)^2 := by
  have he := block_euler (blockProb (Fin 6 → ZMod Q))
    (fun i : ↥J => atomLocalHit Q b p i.val) (fun _ => (Set.toFinite _).measurableSet)
    (by rw [Fintype.card_coe]; exact atom_rows_le J) p hp
    (fun i => atomLocalHit_mass hd (by omega) b i.val)
    (fun i j hij => (atomLocalHit_pair hd (by omega) b i.val j.val
      (fun h => hij (Subtype.ext h))).le)
  rw [atomDensity, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  simpa only [atomUnion, Fintype.card_coe] using he

theorem atomDensity_nonneg (hp : p.Prime) (b : Fin 20 → ℤ) (J : Finset (Fin 20)) :
    0 ≤ atomDensity Q b p J := by
  rw [atomDensity, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  exact mul_nonneg measureReal_nonneg (pow_nonneg
    (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h)) _)

omit [MeasurableSingletonClass (Fin 6 → ZMod Q)] in
private theorem atomDensity_crude (hp : p.Prime) (b : Fin 20 → ℤ) (J : Finset (Fin 20)) :
    atomDensity Q b p J ≤ 2^20 := by
  have h : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  have hle : (p : ℝ) / (p-1) ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  rw [atomDensity]
  refine (mul_le_of_le_one_left (by positivity)
    (sub_le_self _ measureReal_nonneg)).trans ?_
  exact (pow_le_pow_left₀ (by positivity) hle J.card).trans
    (pow_le_pow_right₀ (by norm_num) (atom_rows_le J))

/-- The first fifty possible prime values lie in [2,51]. Beyond this
interval the local errors have a uniformly summable majorant. -/
theorem atomDensity_prod {S : Finset ℕ} (hs : sievePrimes Q S)
    (b : Fin 20 → ℤ) (J : ℕ → Finset (Fin 20)) :
    0 ≤ (∏ p ∈ S, atomDensity Q b p (J p)) ∧
      (∏ p ∈ S, atomDensity Q b p (J p)) ≤ (2 : ℝ)^(50*20) * Real.exp 20 := by
  let f (p : ℕ) := atomDensity Q b p (J p)
  have hf (p : ℕ) (hp : p ∈ S) : 0 ≤ f p := atomDensity_nonneg (hs p hp).1 b (J p)
  refine ⟨prod_nonneg hf, ?_⟩
  let T := S.filter fun p => p ≤ 51
  let U := S.filter fun p => ¬p ≤ 51
  have ht : T ⊆ Icc 2 51 := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hs p h).1.two_le, h'⟩
  have ht' : T.card ≤ 50 := (card_le_card ht).trans (by decide)
  have hsmall : ∏ p ∈ T, f p ≤ (2 : ℝ)^(50*20) := by
    calc
      _ ≤ ∏ _p ∈ T, (2 : ℝ)^20 := prod_le_prod₀
        (fun p hp => hf p (mem_filter.mp hp).1)
        (fun p hp => atomDensity_crude (hs p (mem_filter.mp hp).1).1 b (J p))
      _ ≤ _ := by
        rw [prod_const, ← pow_mul, Nat.mul_comm 50 20]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ ht')
  have hlarge : ∏ p ∈ U, f p ≤ Real.exp 20 := by
    have hu : ∀ p ∈ U, 51 < p := fun p hp => lt_of_not_ge (mem_filter.mp hp).2
    have he := block_cancel_sum 51 (by decide) U hu
    refine le_trans ?_ (Real.exp_le_exp.mpr (he.trans (by norm_num)))
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => hf p (mem_filter.mp hp).1) fun p hp => ?_
    obtain ⟨hpr,hd⟩ := hs p (mem_filter.mp hp).1
    let : Fact p.Prime := ⟨hpr⟩
    have h := (abs_le.mp (atomDensity_bound hd (lt_trans (by decide : 50 < 51) (hu p hp))
      b (J p))).2
    exact (sub_le_iff_le_add.mp h).trans (Real.add_one_le_exp _)
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ 51) f]
  exact mul_le_mul hsmall hlarge (prod_nonneg fun p hp => hf p (mem_filter.mp hp).1)
    (by positivity)

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- All positive integers up to M occur in the smooth-number Euler product. -/
private theorem harmonic_le_normal (M : ℕ) :
    (harmonic M : ℝ) ≤ ∏ p ∈ Nat.primesBelow (M+1), (p : ℝ) / (p-1 : ℝ) := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (M+1)).2
  let ι := Icc 1 M
  have hm (x : ι) : x.val ∈ Nat.smoothNumbers (M+1) := by
    obtain ⟨hx, hM⟩ := mem_Icc.mp x.property
    exact Nat.mem_smoothNumbers'.mpr fun _ _ hd =>
      lt_of_le_of_lt (Nat.le_of_dvd hx hd) (Nat.lt_succ_of_le hM)
  let e : ι ↪ Nat.smoothNumbers (M+1) :=
    ⟨fun x => ⟨x.val, hm x⟩, fun _ _ he =>
      Subtype.ext (congrArg (fun n : Nat.smoothNumbers (M+1) => n.val) he)⟩
  have h := sum_le_hasSum (univ.map e)
    (fun x _ => show 0 ≤ f x.val from inv_nonneg.mpr (Nat.cast_nonneg _)) hsum
  rw [sum_map] at h
  calc
    _ = ∑ x : ι, f (e x).val := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      exact (sum_attach ι (fun n => (n : ℝ)⁻¹)).symm
    _ ≤ _ := h.trans_eq (by
      refine prod_congr rfl fun p hp => ?_
      have hp' : 1 < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesBelow hp
      change (1 - (p : ℝ)⁻¹)⁻¹ = _
      have he : 1 - (p : ℝ)⁻¹ = ((p : ℝ)-1) / p := by
        rw [sub_div, div_self (by linarith : (p : ℝ) ≠ 0), one_div]
      rw [he, inv_div])

/-- Removing the Euler factors at two and three costs a factor of exactly three. -/
theorem atom_normal (R : ℝ) (hR : 6 ≤ R) :
    Real.log R ≤ 3 * ∏ p ∈ (Nat.primesBelow (⌊R⌋₊+1)).filter (fun p => 3 < p),
      (p : ℝ) / (p-1 : ℝ) := by
  have hm : 3 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
  let S := (Nat.primesBelow (⌊R⌋₊+1)).filter (fun p => 3 < p)
  have hset : Nat.primesBelow (⌊R⌋₊+1) = insert 2 (insert 3 S) := by
    ext p
    simp only [S, Nat.mem_primesBelow, mem_insert, mem_filter]
    constructor
    · rintro ⟨hp, hp'⟩
      have h := hp'.two_le
      by_cases he : 3 < p
      · exact Or.inr (Or.inr ⟨⟨hp,hp'⟩,he⟩)
      · omega
    · rintro (rfl|rfl|⟨h,_⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
      · exact h
  have h2 : 2 ∉ insert 3 S := by simp [S]
  have h3 : 3 ∉ S := by simp [S]
  refine (log_le_harmonic_floor R (by linarith)).trans ((harmonic_le_normal _).trans_eq ?_)
  conv_lhs => rw [hset, prod_insert h2, prod_insert h3, ← mul_assoc]
  congr 1
  norm_num

/- For the upper bound, use the logarithmic truncation from the finite
sieve argument in Conjectures/Goldbach/CentralSecondMoment.lean and the
Euler-factor comparison in PrimeIndexedBilateralCommonAnchor/Sieve.lean. -/

private theorem normal_cost (M : ℕ) (hM : 1 < M) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ M) :
    ∑ p ∈ S, Real.log p * (p : ℝ)⁻¹ ≤ 2 * Real.log M := by
  have h0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hsub : S ⊆ M.factorial.primeFactors := by
    intro p hp
    obtain ⟨h,hle⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨h,h.dvd_factorial.mpr hle,M.factorial_ne_zero⟩
  let w (p : ℕ) := (M.factorial.factorization p : ℝ) * Real.log p
  have hcost (p : ℕ) (hp : p ∈ S) :
      (M : ℝ) * (Real.log p * (p : ℝ)⁻¹) ≤ 2 * w p := by
    obtain ⟨h, hle⟩ := hs p hp
    have he : M / p ≤ M.factorial.factorization p := by
      rw [Nat.factorization_factorial h (show Nat.log p M < Nat.log p M + 2 by omega)]
      simpa only [pow_one] using single_le_sum (f := fun i : ℕ => M / p^i)
        (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p M + 2) by simp)
    have hd : M ≤ 2 * (M.factorial.factorization p * p) := by
      have hq : 1 ≤ M / p := Nat.div_pos hle h.pos
      nlinarith [Nat.mul_le_mul_left p hq, Nat.div_add_mod M p, Nat.mod_lt M h.pos,
        Nat.mul_le_mul_right p he]
    have hd' : (M : ℝ) ≤ 2 * ((M.factorial.factorization p : ℝ) * p) := by
      exact_mod_cast hd
    unfold w
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast h.pos : 0 < (p : ℝ))]
    linarith only [mul_le_mul_of_nonneg_right hd'
      (Real.log_nonneg (by exact_mod_cast h.one_le : 1 ≤ (p : ℝ)))]
  have hsum : ∑ p ∈ S, w p ≤ (M : ℝ) * Real.log M := by
    calc
      _ ≤ ∑ p ∈ M.factorial.primeFactors, w p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      _ = Real.log M.factorial := by
        have he : (∏ p ∈ M.factorial.primeFactors,
            (p : ℝ)^M.factorial.factorization p) = (M.factorial : ℝ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization M.factorial_ne_zero).symm
        rw [← he, Real.log_prod]
        · simp only [w, Real.log_pow]
        · exact fun p hp => pow_ne_zero _
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
      _ ≤ _ := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by exact_mod_cast M.factorial_pos)
          (by exact_mod_cast M.factorial_le_pow)
  apply le_of_mul_le_mul_left _ h0
  rw [mul_sum]
  exact (sum_le_sum hcost).trans (by rw [← mul_sum]; linarith)

private theorem normal_moment (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (∑ T ∈ S.powerset, Real.log (∏ p ∈ T, (p : ℝ)) * ∏ p ∈ T, (p : ℝ)⁻¹) ≤
      (∑ p ∈ S, Real.log p * (p : ℝ)⁻¹) * ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS : ∀ q ∈ S, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have h := hs p (mem_insert_self _ _)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast h.ne_zero
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h.one_le)
    rw [sum_powerset_insert hp, sum_insert hp, prod_insert hp]
    let u := (p : ℝ)⁻¹
    let P := ∏ q ∈ S, (1 + (q : ℝ)⁻¹)
    let W := ∑ T ∈ S.powerset, Real.log (∏ q ∈ T, (q : ℝ)) * ∏ q ∈ T, (q : ℝ)⁻¹
    have hu : 0 ≤ u := by unfold u; positivity
    have hP : 0 ≤ P := prod_nonneg fun _ _ => by positivity
    have hrec : (∑ T ∈ S.powerset, Real.log (∏ q ∈ insert p T, (q : ℝ)) *
        ∏ q ∈ insert p T, (q : ℝ)⁻¹) = u * (W + Real.log p * P) := by
      unfold P W u
      rw [prod_one_add, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun T ht => ?_
      have hpt : p ∉ T := fun h => hp (mem_powerset.mp ht h)
      have ht' : (∏ q ∈ T, (q : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr
        fun q hq => by exact_mod_cast (hS q (mem_powerset.mp ht hq)).ne_zero
      rw [prod_insert hpt, prod_insert hpt, Real.log_mul hp0 ht']
      ring
    rw [hrec]
    calc
      W + u * (W + Real.log p * P) = (1 + u) * W + Real.log p * u * P := by ring
      _ ≤ (1 + u) * ((∑ q ∈ S, Real.log q * (q : ℝ)⁻¹) * P) + Real.log p * u * P :=
        by exact add_le_add (mul_le_mul_of_nonneg_left (ih hS) (by positivity)) le_rfl
      _ ≤ (Real.log p * u + ∑ q ∈ S, Real.log q * (q : ℝ)⁻¹) * ((1 + u) * P) := by
        linarith only [mul_nonneg (mul_nonneg hl (sq_nonneg u)) hP]

private theorem normal_squarefree (M : ℕ) (hM : 1 < M) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ M) :
    ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ 2 * (1 + 4 * Real.log M) := by
  let P := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
  let f := fun T : Finset ℕ => ∏ p ∈ T, p
  let A := S.powerset.filter fun T => f T ≤ M^4
  let Q := ∑ T ∈ A, ∏ p ∈ T, (p : ℝ)⁻¹
  have hl : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  have hprime (T : Finset ℕ) (ht : T ∈ S.powerset) : ∀ p ∈ T, p.Prime :=
    fun p hp => (hs p (mem_powerset.mp ht hp)).1
  have hpos (T : Finset ℕ) (ht : T ∈ S.powerset) : 1 ≤ f T :=
    prod_pos fun p hp => (hprime T ht p hp).pos
  have hsmall : 4 * Real.log M * (P - Q) ≤ 2 * Real.log M * P := by
    refine le_trans ?_ ((normal_moment S (fun p hp => (hs p hp).1)).trans
      (mul_le_mul_of_nonneg_right (normal_cost M hM S hs) hP))
    unfold P Q A
    rw [prod_one_add, sum_filter, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun T ht => ?_
    have hw : 0 ≤ ∏ p ∈ T, (p : ℝ)⁻¹ := prod_nonneg fun _ _ => by positivity
    have hf : (1 : ℝ) ≤ ∏ p ∈ T, (p : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.one_le_cast.mpr (hpos T ht)
    split
    · rw [sub_self, mul_zero]
      exact mul_nonneg (Real.log_nonneg hf) hw
    · next h =>
        rw [sub_zero]
        apply mul_le_mul_of_nonneg_right _ hw
        have hle : ((M^4 : ℕ) : ℝ) ≤ ∏ p ∈ T, (p : ℝ) := by
          rw [← Nat.cast_prod]
          exact Nat.cast_le.mpr (le_of_not_ge h)
        have ha := Real.log_le_log (by positivity) hle
        rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at ha
  have hpq : P ≤ 2 * Q := by
    apply le_of_mul_le_mul_left _ hl
    linarith
  have hf (T : Finset ℕ) (ht : T ∈ A) : (f T).primeFactors = T :=
    Nat.primeFactors_prod (hprime T (mem_filter.mp ht).1)
  have hinj : Set.InjOn f A := by
    intro T ht U hu he
    rw [← hf T ht, ← hf U hu, he]
  have hsub : A.image f ⊆ Icc 1 (M^4) := by
    intro n hn
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨hpos T (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  refine hpq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    Q = ∑ n ∈ A.image f, (n : ℝ)⁻¹ := by
      rw [sum_image hinj]
      simp only [Q, f, Nat.cast_prod, prod_inv_distrib]
    _ ≤ ∑ n ∈ Icc 1 (M^4), (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log (M^4 : ℕ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log (M^4)
    _ = 1 + 4 * Real.log M := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

private theorem normal_ratio (M : ℕ) (hM : 1 < M) (S : Finset ℕ)
    (hs : S ⊆ Icc 2 M) :
    ∏ p ∈ S, (p : ℝ)^2 / ((p-1 : ℝ) * (p+1 : ℝ)) ≤ 2 := by
  let f := fun p : ℕ => (p : ℝ)^2 / ((p-1 : ℝ) * (p+1 : ℝ))
  have htel (n : ℕ) (hn : 1 ≤ n) : (∏ p ∈ Icc 2 n, f p) = 2 * n / ((n : ℝ)+1) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [prod_Icc_succ_top (f := f) (by omega : 2 ≤ n + 1), ih]
      unfold f
      push_cast
      rw [add_sub_cancel_right]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
  have hf (p : ℕ) (hp : p ∈ Icc 2 M) : 1 ≤ f p := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h' : 0 < (p : ℝ) - 1 := by linarith
    exact (one_le_div (mul_pos h' (by positivity : 0 < (p : ℝ) + 1))).mpr (by nlinarith)
  calc
    _ ≤ ∏ p ∈ Icc 2 M, f p :=
      prod_le_prod_of_subset_of_one_le₀ hs
        (fun p hp => zero_le_one.trans (hf p (hs hp))) (fun p hp _ => hf p hp)
    _ ≤ 2 := by rw [htel M hM.le, div_le_iff₀ (by positivity)]; linarith

theorem atom_normal_upper (R : ℝ) (hR : 6 ≤ R) :
    ∏ p ∈ (Nat.primesBelow (⌊R⌋₊+1)).filter (fun p => 3 < p),
      (p : ℝ) / (p-1 : ℝ) ≤ 20 * Real.log R := by
  let M := ⌊R⌋₊
  let S := (Nat.primesBelow (M+1)).filter (fun p => 3 < p)
  have hM : 1 < M := Nat.le_floor (by norm_num; linarith)
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≤ M := by
    obtain ⟨hlt,hprime⟩ := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact ⟨hprime, Nat.le_of_lt_succ hlt⟩
  have hsub : S ⊆ Icc 2 M :=
    fun p hp => mem_Icc.mpr ⟨(hs p hp).1.two_le, (hs p hp).2⟩
  have hl : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log M ≤ Real.log R :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (Nat.floor_le (by linarith))
  calc
    _ = (∏ p ∈ S, (1 + (p : ℝ)⁻¹)) *
        ∏ p ∈ S, (p : ℝ)^2 / ((p-1 : ℝ) * (p+1 : ℝ)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
      have h' : 0 < (p : ℝ) - 1 := by linarith
      have h'' : 0 < (p : ℝ) := by linarith
      field_simp
    _ ≤ 2 * (1 + 4 * Real.log M) * 2 := by
      refine (mul_le_mul_of_nonneg_left (normal_ratio M hM S hsub) ?_).trans ?_
      · exact prod_nonneg fun _ _ => by positivity
      · exact mul_le_mul_of_nonneg_right (normal_squarefree M hM S hs) (by norm_num)
    _ ≤ _ := by linarith

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def atomPrimes (R : ℝ) : Finset ℕ := Nat.primesBelow (⌊R⌋₊+1)

noncomputable def atomNorm (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p : ℝ)/(p-1 : ℝ)

theorem mem_atomPrimes {p : ℕ} {R : ℝ} :
    p ∈ atomPrimes R ↔ p.Prime ∧ (p : ℝ) ≤ R := by
  rw [atomPrimes, Nat.mem_primesBelow, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2, (Nat.le_floor_iff' h.2.ne_zero).mp h.1⟩,
    fun h => ⟨Nat.le_floor h.2, h.1⟩⟩

theorem atomNorm_split (R : ℝ) (hR : 6 ≤ R) :
    atomNorm (atomPrimes R) = 3 * atomNorm ((atomPrimes R).filter fun p => 3 < p) := by
  let S := (atomPrimes R).filter fun p => 3 < p
  have hset : atomPrimes R = insert 2 (insert 3 S) := by
    ext p
    simp only [S, mem_insert, mem_filter]
    constructor
    · intro hp
      have h := (mem_atomPrimes.mp hp).1.two_le
      by_cases he : 3 < p
      · exact Or.inr (Or.inr ⟨hp,he⟩)
      · omega
    · rintro (rfl|rfl|⟨h,_⟩)
      · exact mem_atomPrimes.mpr ⟨Nat.prime_two, by norm_num; linarith⟩
      · exact mem_atomPrimes.mpr ⟨Nat.prime_three, by norm_num; linarith⟩
      · exact h
  have h2 : 2 ∉ insert 3 S := by simp [S]
  have h3 : 3 ∉ S := by simp [S]
  unfold atomNorm
  conv_lhs => rw [hset, prod_insert h2, prod_insert h3, ← mul_assoc]
  congr 1
  norm_num

theorem atomNorm_bounds (R : ℝ) (hR : 6 ≤ R) :
    Real.log R ≤ atomNorm (atomPrimes R) ∧ atomNorm (atomPrimes R) ≤ 60 * Real.log R := by
  rw [atomNorm_split R hR]
  refine ⟨atom_normal R hR, ?_⟩
  unfold atomNorm atomPrimes
  linarith only [atom_normal_upper R hR]

private theorem atomNorm_factor {p : ℕ} (hp : p.Prime) :
    1 ≤ (p : ℝ) / (p-1 : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact (one_le_div (by linarith : 0 < (p : ℝ)-1)).mpr (by linarith)

theorem atomNorm_one (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    1 ≤ atomNorm S :=
  one_le_prod₀ fun p hp => atomNorm_factor (hs p hp)

theorem atomNorm_subset (R : ℝ) (hR : 6 ≤ R) (S : Finset ℕ)
    (hs : S ⊆ atomPrimes R) : atomNorm S ≤ 60 * Real.log R := by
  refine le_trans ?_ (atomNorm_bounds R hR).2
  exact prod_le_prod_of_subset_of_one_le₀ hs
    (fun p hp => zero_le_one.trans (atomNorm_factor (mem_atomPrimes.mp (hs hp)).1))
    (fun p hp _ => atomNorm_factor (mem_atomPrimes.mp hp).1)

theorem atomNorm_pow (R : ℝ) (hR : 6 ≤ R) (S : Finset ℕ) (hs : S ⊆ atomPrimes R)
    (t : ℕ → ℕ) (k : ℕ) (ht : ∀ p ∈ S, t p ≤ k) :
    ∏ p ∈ S, ((p : ℝ)/(p-1 : ℝ))^(t p) ≤ (60 * Real.log R)^k := by
  have hp (p : ℕ) (h : p ∈ S) := (mem_atomPrimes.mp (hs h)).1
  calc
    _ ≤ ∏ p ∈ S, ((p : ℝ)/(p-1 : ℝ))^k :=
      prod_le_prod₀
        (fun p h => pow_nonneg (zero_le_one.trans (atomNorm_factor (hp p h))) _)
        (fun p h => pow_le_pow_right₀ (atomNorm_factor (hp p h)) (ht p h))
    _ = (atomNorm S)^k := prod_pow _ _ _
    _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans (atomNorm_one S hp))
      (atomNorm_subset R hR S hs) k

/-- Local error factors bounded by twenty times the reciprocal prime
are absorbed into the fortieth power of the sieve normalization. -/
theorem atomNorm_twenty (R : ℝ) (hR : 6 ≤ R) (S : Finset ℕ) (hs : S ⊆ atomPrimes R)
    (a : ℕ → ℝ) (ha : ∀ p ∈ S, 0 ≤ a p ∧ a p ≤ 20 / (p : ℝ)) :
    ∏ p ∈ S, (1 + 2 * a p) ≤ (60 * Real.log R)^40 := by
  refine le_trans ?_ (atomNorm_pow R hR S hs (fun _ => 40) 40 (fun _ _ => le_rfl))
  refine prod_le_prod₀ (fun p hp => by have := (ha p hp).1; positivity) ?_
  intro p hp
  have h : 1 < (p : ℝ) := by exact_mod_cast (mem_atomPrimes.mp (hs hp)).1.one_lt
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  have hle : 20 / (p : ℝ) ≤ 20 / ((p : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (by linarith)
  have he : (p : ℝ) / (p - 1 : ℝ) = 1 + ((p : ℝ) - 1)⁻¹ := by
    field_simp
    ring
  rw [he]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [inv_pos.mpr h1]) 40)
  push_cast
  have htar := (ha p hp).2.trans hle
  rw [div_eq_mul_inv] at htar
  linarith

end BilateralAnchor

open Filter Topology

namespace BilateralAnchor

noncomputable def atomCut (H : ℕ) : ℕ := MrtTt2018.roughQ (2 * H + 1)

noncomputable def atomOrder (H : ℕ) : ℕ := 2 * ⌊(Real.log H) ^ (1/5 : ℝ)⌋₊

noncomputable def atomRadius (H : ℕ) : ℝ := (H : ℝ) ^ (1/10000 : ℝ)

theorem atom_cut_tendsto : Tendsto atomCut atTop atTop := by
  have h : Tendsto (fun H : ℕ => 2*H+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/10 by norm_num)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))))

private theorem atom_log_tendsto : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem atom_fifth_tendsto :
    Tendsto (fun H : ℕ => (Real.log H) ^ (1/5 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp atom_log_tendsto

private theorem atom_small_parameters (k : ℕ) : ∀ᶠ H : ℕ in atTop,
    let X := Real.log H
    let Y := X ^ (1/5 : ℝ)
    0 < (H : ℝ) ∧ 0 < (atomCut H : ℝ) ∧ 2 ≤ X ∧ 2 ≤ Y ∧
    Real.log (atomCut H) ≤ Y ∧ 100000 * Y^2 ≤ X ∧ (k : ℝ) * Real.log X ≤ Y / 4 ∧
    Y ≤ (atomOrder H : ℝ) ∧ (atomOrder H : ℝ) ≤ 2 * Y := by
  have hs := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).const_mul_left
    (k : ℝ)).bound (by norm_num : (0 : ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop 3, atom_cut_tendsto.eventually_ge_atTop 1,
    atom_log_tendsto.eventually_ge_atTop 2, atom_fifth_tendsto.eventually_ge_atTop 100000,
    atom_log_tendsto.eventually hs] with H hH hz hX hY hsm
  let X := Real.log H
  let Y := X ^ (1/5 : ℝ)
  change 2 ≤ X at hX
  change 100000 ≤ Y at hY
  have hp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hc : 0 < (atomCut H : ℝ) := by exact_mod_cast hz
  have hx : 0 < X := by linarith
  have hy : 0 < Y := by linarith
  refine ⟨hp, hc, hX, by change 2 ≤ Y; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have hH' : 3 ≤ (H : ℝ) := by exact_mod_cast hH
    have hln : Real.log (2*H+1 : ℕ) ≤ X^2 := by
      calc
        _ ≤ Real.log ((H : ℝ)^2) := by
          apply Real.log_le_log (by positivity)
          push_cast
          nlinarith
        _ = 2 * X := by rw [Real.log_pow]; norm_num [X]
        _ ≤ X^2 := by nlinarith
    calc
      _ ≤ Real.log (Real.exp ((Real.log (2*H+1 : ℕ)) ^ (1/10 : ℝ))) :=
        Real.log_le_log hc (Nat.floor_le (Real.exp_pos _).le)
      _ = _ := Real.log_exp _
      _ ≤ (X^2) ^ (1/10 : ℝ) :=
        Real.rpow_le_rpow (Real.log_natCast_nonneg _) hln (by norm_num)
      _ = Y := by
        rw [← Real.rpow_natCast_mul hx.le]
        norm_num [Y]
  · have hhigh : 100000 ≤ Y^3 :=
      hY.trans (le_self_pow₀ (by linarith : 1 ≤ Y) (by norm_num))
    calc
      100000 * Y^2 ≤ Y^3 * Y^2 := mul_le_mul_of_nonneg_right hhigh (sq_nonneg _)
      _ = Y^5 := by ring
      _ = X := by unfold Y; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  · change ‖(k : ℝ) * Real.log X‖ ≤ 1/4 * ‖Y‖ at hsm
    rw [Real.norm_of_nonneg hy.le] at hsm
    exact (le_abs_self _).trans (hsm.trans_eq (by ring))
  · change Y ≤ ((2 * ⌊Y⌋₊ : ℕ) : ℝ)
    push_cast
    linarith [Nat.lt_floor_add_one Y]
  · change ((2 * ⌊Y⌋₊ : ℕ) : ℝ) ≤ 2 * Y
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hy.le) (by norm_num)

theorem atom_cut_lt_radius : ∀ᶠ H : ℕ in atTop, (atomCut H : ℝ) < atomRadius H := by
  filter_upwards [atom_small_parameters 0] with H h
  obtain ⟨hp, hc, _, hy, hlog, hbig, _⟩ := h
  unfold atomRadius
  apply (Real.log_lt_log_iff hc (Real.rpow_pos_of_pos hp _)).mp
  rw [Real.log_rpow hp]
  nlinarith

/-- The normalized boundary cost tends to zero for any fixed logarithmic loss. -/
theorem atom_boundary_small (k : ℕ) :
    Tendsto (fun H : ℕ => (Real.log H)^k * (atomRadius H)^192 *
      (atomCut H : ℝ)^(2*atomOrder H) / H) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (atom_log_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with H
    have hh := Real.log_natCast_nonneg H
    unfold atomRadius
    positivity
  filter_upwards [atom_small_parameters k] with H h
  obtain ⟨hp, hc, hx, hy, hlog, hbig, hk, _, hb⟩ := h
  let X := Real.log H
  let Y := X ^ (1/5 : ℝ)
  change 2 ≤ X at hx
  change 2 ≤ Y at hy
  have hxp : 0 < X := by linarith
  have hr : 0 < atomRadius H := Real.rpow_pos_of_pos hp _
  have hcut : ((2 * atomOrder H : ℕ) : ℝ) * Real.log (atomCut H) ≤ 4 * Y^2 := by
    push_cast
    change (atomOrder H : ℝ) ≤ 2 * Y at hb
    change Real.log (atomCut H) ≤ Y at hlog
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (atomOrder H)),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ Y by linarith)]
  change X^k * (atomRadius H)^192 * (atomCut H : ℝ)^(2*atomOrder H) / (H : ℝ) ≤
    Real.exp (-(X/2))
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_div (by positivity) hp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_exp, atomRadius, Real.log_rpow hp]
  change 100000 * Y^2 ≤ X at hbig
  change (k : ℝ) * Real.log X ≤ Y / 4 at hk
  change (k : ℝ) * Real.log X + (↑(192 : ℕ) : ℝ) * (1/10000 * X) +
    ↑(2 * atomOrder H) * Real.log (atomCut H) - X ≤ -(X / 2)
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem atom_tail_small (k : ℕ) :
    Tendsto (fun H : ℕ => (Real.log H)^k * ((2 : ℝ)⁻¹)^(atomOrder H)) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (atom_fifth_tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with H
    have hh := Real.log_natCast_nonneg H
    positivity
  filter_upwards [atom_small_parameters k] with H h
  obtain ⟨_, _, hx, _, _, _, hk, hb, _⟩ := h
  have hxp : 0 < Real.log H := by linarith
  have h₂ : (1 : ℝ)/2 ≤ Real.log 2 := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hl
    linarith
  change (Real.log H)^k * ((2 : ℝ)⁻¹)^(atomOrder H) ≤ Real.exp (-((Real.log H)^(1/5 : ℝ)/4))
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv,
    Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (atomOrder H))]

end BilateralAnchor

open Finset

namespace BilateralAnchor

def atomRect (L U : Fin 6 → ℤ) : Finset (Fin 6 → ℤ) :=
  Fintype.piFinset fun i => Icc (L i) (U i)

def atomStep (j : Fin 8) (x : Fin 6 → ℤ) : ℤ :=
  ∑ i, boxCoeffs ⟨12+j.val, by omega⟩ i * x i

def atomRegion (L U : Fin 6 → ℤ) (l u : ℤ) : Finset (Fin 6 → ℤ) :=
  (atomRect L U).filter fun x => ∀ j : Fin 8, atomStep j x ∈ Icc l u

theorem mem_atomRect (L U x : Fin 6 → ℤ) :
    x ∈ atomRect L U ↔ ∀ i, x i ∈ Icc (L i) (U i) := Fintype.mem_piFinset

theorem mem_atomRegion (L U : Fin 6 → ℤ) (l u : ℤ) (x : Fin 6 → ℤ) :
    x ∈ atomRegion L U l u ↔
      (∀ i, x i ∈ Icc (L i) (U i)) ∧ ∀ j, atomStep j x ∈ Icc l u := by
  rw [atomRegion, mem_filter, mem_atomRect]

theorem atomRect_card (L U : Fin 6 → ℤ) (I : Finset ℤ)
    (hI : ∀ i, Icc (L i) (U i) ⊆ I) : (atomRect L U).card ≤ I.card^6 := by
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin 6 => I)).card :=
      card_le_card fun x hx => Fintype.mem_piFinset.mpr fun i =>
        hI i ((mem_atomRect L U x).mp hx i)
    _ = _ := by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem atomRegion_card (L U : Fin 6 → ℤ) (l u : ℤ) (I : Finset ℤ)
    (hI : ∀ i, Icc (L i) (U i) ⊆ I) : (atomRegion L U l u).card ≤ I.card^6 :=
  (card_filter_le _ _).trans (atomRect_card L U I hI)

private def rectCoeff (j i : Fin 6) : ℤ := if i = j then 1 else 0

private theorem rectCoeff_apply (j : Fin 6) (x : Fin 6 → ℤ) :
    ∑ i, rectCoeff j i * x i = x j := by
  simp [rectCoeff, ite_mul]

private theorem rectCoeff_size (j : Fin 6) : ∑ i, |rectCoeff j i| ≤ (3 : ℤ) := by
  simp [rectCoeff, apply_ite abs]

private def stepCoeff (j : Fin 8) := boxCoeffs ⟨12+j.val, by omega⟩

set_option maxHeartbeats 1000000 in
private theorem stepCoeff_stats (j : Fin 8) :
    (∃ i, stepCoeff j i ≠ 0) ∧ ∑ i, |stepCoeff j i| ≤ (3 : ℤ) := by
  revert j
  decide +kernel

variable {Q : ℕ} [NeZero Q] {f : (Fin 6 → ZMod Q) → ℝ} {c : ℝ}

theorem atomRect_lattice (L U : Fin 6 → ℤ) (I : Finset ℤ)
    (hI : ∀ i, Icc (L i) (U i) ⊆ I) (hf : sieveCost (Fin 6) Q f c) :
    |sieveSum (atomRect L U) f - (atomRect L U).card * sieveMean f| ≤
      c * (84 * (I.card : ℝ)^5) := by
  have hk (x : Fin 6 → ℤ) :
      x ∈ atomRect L U ↔ ∀ j, 0 + ∑ i, rectCoeff j i * x i ∈ Icc (L j) (U j) := by
    simp only [mem_atomRect, zero_add, rectCoeff_apply]
  have hh (x : Fin 6 → ℤ) (hx : x ∈ atomRect L U) (i : Fin 6) : x i ∈ I :=
    hI i ((mem_atomRect L U x).mp hx i)
  refine (sieve_lattice (fun _ => 0) L U rectCoeff 3
    (fun j => ⟨j, by simp [rectCoeff]⟩) rectCoeff_size _ I hk hh hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  norm_num [Fintype.card_fin]
  linarith [show 0 ≤ (I.card : ℝ)^5 by positivity]

/-- The six coordinate intervals and the eight step intervals are fourteen
linear constraints, all with coefficient absolute sum at most three. -/
theorem atomRegion_lattice (L U : Fin 6 → ℤ) (l u : ℤ) (I : Finset ℤ)
    (hI : ∀ i, Icc (L i) (U i) ⊆ I) (hf : sieveCost (Fin 6) Q f c) :
    |sieveSum (atomRegion L U l u) f - (atomRegion L U l u).card * sieveMean f| ≤
      c * (84 * (I.card : ℝ)^5) := by
  let lo : Fin 6 ⊕ Fin 8 → ℤ := Sum.elim L (fun _ => l)
  let hi : Fin 6 ⊕ Fin 8 → ℤ := Sum.elim U (fun _ => u)
  let a : Fin 6 ⊕ Fin 8 → Fin 6 → ℤ := Sum.elim rectCoeff stepCoeff
  have hn : ∀ j, ∃ i, a j i ≠ 0 := by
    rintro (j|j)
    · exact ⟨j, by simp [a, rectCoeff]⟩
    · exact (stepCoeff_stats j).1
  have ha : ∀ j, ∑ i, |a j i| ≤ (3 : ℤ) := by
    rintro (j|j)
    · exact rectCoeff_size j
    · exact (stepCoeff_stats j).2
  have hk (x : Fin 6 → ℤ) : x ∈ atomRegion L U l u ↔
      ∀ j, 0 + ∑ i, a j i * x i ∈ Icc (lo j) (hi j) := by
    simp only [mem_atomRegion, zero_add, Sum.forall, a, lo, hi, Sum.elim_inl, Sum.elim_inr,
      rectCoeff_apply]
    rfl
  have hh (x : Fin 6 → ℤ) (hx : x ∈ atomRegion L U l u) (i : Fin 6) : x i ∈ I :=
    hI i (((mem_atomRegion L U l u x).mp hx).1 i)
  refine (sieve_lattice (fun _ => 0) lo hi a 3 hn ha _ I hk hh hf).trans_eq ?_
  congr 1
  norm_num [Fintype.card_sum, Fintype.card_fin]
  ring

end BilateralAnchor
