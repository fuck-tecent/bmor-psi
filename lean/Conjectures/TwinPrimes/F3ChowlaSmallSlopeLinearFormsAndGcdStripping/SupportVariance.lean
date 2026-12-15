import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportBasis
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportWeights
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportBoundary
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportResidues
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportTwist
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportJets

/- BasisCopies -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {E F Z : R3} {l k a : ℕ}

noncomputable def basisCopies (E F : R3) (b : ℕ) : Finset (R3 × R3) :=
  (basisBox b).image fun h => (E,F+E*h^3)

theorem basisCopies_card (hE : E ≠ 0) (F : R3) (b : ℕ) :
    (basisCopies E F b).card = 3^b := by
  have hi : Function.Injective (fun h : R3 => (E,F+E*h^3)) := by
    intro x y he
    have hh : F+E*x^3 = F+E*y^3 := congrArg Prod.snd he
    exact frobenius_inj R3 3 (mul_left_cancel₀ hE (add_left_cancel hh))
  rw [basisCopies, card_image_of_injective _ hi, basisBox_card]

theorem basisCopies_det {t : R3 × R3} {b : ℕ} (h : t ∈ basisCopies E F b) :
    W t.1 t.2 = W E F := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact W_add_cube E F x

theorem basisCopies_degrees (hE : E ≠ 0)
    (he : E.natDegree = l) (hf : F.natDegree = k)
    {b : ℕ} (hb : 3*b ≤ k-l+2) {t : R3 × R3} (ht : t ∈ basisCopies E F b) :
    t.1.natDegree = l ∧ t.2.natDegree = k := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  refine ⟨he, ?_⟩
  change (F + E*x^3).natDegree = k
  by_cases hx0 : x = 0
  · simp [hx0,hf]
  have hx' := (natDegree_lt_iff_degree_lt hx0).mpr ((basisBox_mem b x).mp hx)
  have hd : (E*x^3).natDegree < F.natDegree := by
    rw [natDegree_mul hE (pow_ne_zero 3 hx0), natDegree_pow]
    omega
  exact (natDegree_add_eq_left_of_natDegree_lt hd).trans hf

noncomputable def columnBox (l k : ℕ) := (basisBox (l+1)) ×ˢ (basisBox (k+1))

theorem columnBox_card (l k : ℕ) :
    (columnBox l k).card = 3^(l+k+2) := by
  rw [columnBox, card_product, basisBox_card, basisBox_card, ← pow_add,
    show l+1+(k+1) = l+k+2 by omega]

theorem basisCopies_subset (hE : E ≠ 0) (he : E.natDegree = l) (hf : F.natDegree = k)
    {b : ℕ} (hb : 3*b ≤ k-l+2) : basisCopies E F b ⊆ columnBox l k := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := basisCopies_degrees hE he hf hb ht
  rw [columnBox, mem_product, basisBox_mem, basisBox_mem]
  exact ⟨degree_le_natDegree.trans_lt (by rw [h₁,Nat.cast_lt]; omega),
    degree_le_natDegree.trans_lt (by rw [h₂,Nat.cast_lt]; omega)⟩

/-- All such columns lie in a single fibre of W. -/
theorem basisCopies_lower {b : ℕ} (hb : 3*b ≤ k-l+2) (hz : Z ≠ 0)
    (h : ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k) :
    3^b ≤ ((columnBox l k).filter fun t => W t.1 t.2 = Z).card := by
  obtain ⟨E,F,hw,he,hf⟩ := h
  have hE : E ≠ 0 := by
    rintro rfl
    exact hz (by rw [← hw]; simp [W])
  rw [← basisCopies_card hE F b]
  exact card_le_card fun _ ht =>
    mem_filter.mpr ⟨basisCopies_subset hE he hf hb ht, (basisCopies_det ht).trans hw⟩

/-- Weighting the fibres by a nonnegative function permits an arbitrary
extension outside the chosen bases. -/
theorem basisCopies_sum {S : Finset R3} {b : ℕ} (hb : 3*b ≤ k-l+2)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k)
    (w : R3 → ℝ) (g : R3 × R3 → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hw : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = k → w Z ≤ g t) :
    (3:ℝ)^b * ∑ Z ∈ S, w Z ≤ ∑ t ∈ columnBox l k, g t := by
  let D (Z : R3) := (columnBox l k).filter fun t =>
    W t.1 t.2 = Z ∧ t.1.natDegree = l ∧ t.2.natDegree = k
  have hi : Set.PairwiseDisjoint (↑S : Set R3) D := by
    intro X _ Y _ hne
    exact disjoint_left.mpr fun _ hx hy =>
      hne ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1)
  have hsub : S.biUnion D ⊆ columnBox l k := by
    intro t ht
    obtain ⟨_,_,hd⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hd).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hg t))
  rw [sum_biUnion hi, mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  obtain ⟨hz,E,F,hwf,he,hf⟩ := hS Z hZ
  have hE : E ≠ 0 := by
    rintro rfl
    exact hz (by rw [← hwf]; simp [W])
  have hsub' : basisCopies E F b ⊆ D Z := by
    intro t ht
    exact mem_filter.mpr ⟨basisCopies_subset hE he hf hb ht,
      (basisCopies_det ht).trans hwf,basisCopies_degrees hE he hf hb ht⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub' (fun t _ _ => hg t))
  have hall : (3:ℝ)^b * w Z = ∑ _t ∈ basisCopies E F b, w Z := by
    rw [sum_const, basisCopies_card hE, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hall]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hd,h₁,h₂⟩ := (mem_filter.mp (hsub' ht)).2
  exact hw Z hZ t hd h₁ h₂

theorem basisCopies_mass {S : Finset R3} {b : ℕ} (hb : 3*b ≤ k-l+2)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k) :
    (3:ℝ)^b * S.card ≤ (3:ℝ)^(l+k+2) := by
  have ht := basisCopies_sum hb hS (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simpa only [sum_const, nsmul_eq_mul, mul_one, columnBox_card, Nat.cast_pow,
    Nat.cast_ofNat] using ht

theorem basisCopies_cauchy {S : Finset R3} {b : ℕ} (hb : 3*b ≤ k-l+2)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k)
    (f : R3 → ℂ) (g : R3 × R3 → ℂ)
    (hw : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = k → f Z = g t) :
    (3:ℝ)^(2*b) * ‖∑ Z ∈ S, f Z‖^2 ≤
      (3:ℝ)^(l+k+2) * ∑ t ∈ columnBox l k, ‖g t‖^2 := by
  have hh := basisCopies_sum hb hS (fun Z => ‖f Z‖^2) (fun t => ‖g t‖^2)
    (fun _ => sq_nonneg _) (fun Z hZ t ht he hf => le_of_eq (by rw [hw Z hZ t ht he hf]))
  have hsq : ‖∑ Z ∈ S, f Z‖^2 ≤ (S.card:ℝ) * ∑ Z ∈ S, ‖f Z‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans sq_sum_le_card_mul_sum_sq
  refine (mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 3^(2*b))).trans ?_
  rw [two_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (basisCopies_mass hb hS) hh (by positivity) (by positivity)

end Chowla02

/- CountAxis -/
namespace Chowla02
open Polynomial Finset

variable {ξ ζ c d c' d' : R3}

/-- On the zero set, a nonzero ξ determines d from c. -/
theorem countAxis_left (m k : ℕ) (hξ : ξ ≠ 0) :
    (((basisBox m) ×ˢ (basisBox k)).filter
      (fun t => t.2^3*ξ - t.1^3*ζ = 0)).card ≤ 3^m := by
  rw [← basisBox_card m]
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro t ht
    exact (mem_product.mp (mem_filter.mp ht).1).1
  · intro t ht u hu he
    have ht' := sub_eq_zero.mp (mem_filter.mp ht).2
    have hu' := sub_eq_zero.mp (mem_filter.mp hu).2
    refine Prod.ext he (frobenius_inj R3 3 (mul_right_cancel₀ hξ ?_))
    change t.2^3 * ξ = u.2^3 * ξ
    rw [ht', hu', he]

/-- On the same zero set, a nonzero ζ determines c from d. -/
theorem countAxis_right (m k : ℕ) (hζ : ζ ≠ 0) :
    (((basisBox m) ×ˢ (basisBox k)).filter
      (fun t => t.2^3*ξ - t.1^3*ζ = 0)).card ≤ 3^k := by
  rw [← basisBox_card k]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro t ht
    exact (mem_product.mp (mem_filter.mp ht).1).2
  · intro t ht u hu he
    have ht' := sub_eq_zero.mp (mem_filter.mp ht).2
    have hu' := sub_eq_zero.mp (mem_filter.mp hu).2
    refine Prod.ext (frobenius_inj R3 3 (mul_right_cancel₀ hζ ?_)) he
    change t.1^3 * ζ = u.1^3 * ζ
    rw [← ht', ← hu', he]

theorem countAxis_card (m k : ℕ) (h : ξ ≠ 0 ∨ ζ ≠ 0) :
    (((basisBox m) ×ˢ (basisBox k)).filter
      (fun t => t.2^3*ξ - t.1^3*ζ = 0)).card ≤ 3^(max m k) := by
  rcases h with hξ | hζ
  · exact (countAxis_left m k hξ).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  · exact (countAxis_right m k hζ).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Any two solutions are proportional, including solutions with a zero entry. -/
theorem countAxis_det (h : ξ ≠ 0 ∨ ζ ≠ 0)
    (h₁ : d^3*ξ - c^3*ζ = 0) (h₂ : d'^3*ξ - c'^3*ζ = 0) :
    c*d' - c'*d = 0 := by
  rw [sub_eq_zero] at h₁ h₂ ⊢
  apply frobenius_inj R3 3
  change (c*d')^3 = (c'*d)^3
  rw [mul_pow, mul_pow]
  rcases h with hξ | hζ
  · apply mul_right_cancel₀ hξ
    rw [mul_assoc (c^3), mul_assoc (c'^3), h₁, h₂]
    ring
  · apply mul_right_cancel₀ hζ
    rw [mul_comm (c^3), mul_comm (c'^3), mul_assoc (d'^3), mul_assoc (d^3), ← h₁, ← h₂]
    ring

end Chowla02

/- CountFactor -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {r j : ℕ} {U : R3} {A : Finset R3}

/-- Each product may come with its own set of primes. Take their union to
apply the common-band divisor estimate without any multiplicity factor. -/
theorem countFactor_degree (hj : 0 < j) (hU : U ≠ 0)
    (hA : ∀ Y ∈ A, ∃ S : Finset R3, Y = ∏ P ∈ S, P ∧
      ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ j ≤ P.natDegree) :
    (A.filter fun Y => Y ∣ U).card ≤ 2^(U.natDegree/j) := by
  have hex (Y : R3) : ∃ S : Finset R3, Y ∈ A → Y = ∏ P ∈ S, P ∧
      ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ j ≤ P.natDegree := by
    by_cases hy : Y ∈ A
    · obtain ⟨S,hs⟩ := hA Y hy
      exact ⟨S, fun _ => hs⟩
    exact ⟨∅, fun h => (hy h).elim⟩
  let S (Y : R3) := Classical.choose (hex Y)
  have hs (Y : R3) (hy : Y ∈ A) : Y = ∏ P ∈ S Y, P ∧
      ∀ P ∈ S Y, P.Monic ∧ Irreducible P ∧ j ≤ P.natDegree :=
    Classical.choose_spec (hex Y) hy
  let I := A.biUnion S
  have hi : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ j ≤ P.natDegree := by
    intro P hp
    obtain ⟨Y,hy,hp'⟩ := mem_biUnion.mp hp
    exact (hs Y hy).2 P hp'
  refine (card_le_card ?_).trans (bandProducts_dvd_card hj hU hi)
  intro Y hy
  obtain ⟨ha,hd⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨?_,hd⟩
  refine mem_image.mpr ⟨S Y, mem_powerset.mpr ?_, (hs Y ha).1.symm⟩
  exact fun _ hp => mem_biUnion.mpr ⟨Y,ha,hp⟩

/-- The inequality r ≤ 10 deg P expresses the exact lower threshold r/10
even when r is not divisible by ten. -/
theorem countFactor_filter (hr : 0 < r) (hU : U ≠ 0)
    (hA : ∀ Y ∈ A, ∃ S : Finset R3, Y = ∏ P ∈ S, P ∧
      ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree) :
    (A.filter fun Y => Y ∣ U).card ≤ 2^(10*U.natDegree/r) := by
  let k := (r+9)/10
  have hk : 0 < k := by unfold k; omega
  have he : r ≤ 10*k := by unfold k; omega
  refine (countFactor_degree hk hU (A := A) ?_).trans ?_
  · intro Y hy
    obtain ⟨S,hs,hp⟩ := hA Y hy
    refine ⟨S,hs,?_⟩
    intro P hP
    obtain ⟨hm,hi,hd⟩ := hp P hP
    exact ⟨hm,hi, by unfold k; omega⟩
  · apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le hr).mpr
    calc
      _ ≤ (U.natDegree/k)*(10*k) := Nat.mul_le_mul_left _ he
      _ = 10*(U.natDegree/k*k) := by ring
      _ ≤ 10*U.natDegree := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem countFactor (hr : 0 < r) (hU : U ≠ 0)
    (hA : ∀ Y ∈ A, Y ∣ U ∧ ∃ S : Finset R3, Y = ∏ P ∈ S, P ∧
      ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree) :
    A.card ≤ 2^(10*U.natDegree/r) := by
  have h := countFactor_filter hr hU (A := A) (fun Y hy => (hA Y hy).2)
  rwa [filter_true_of_mem (fun Y hy => (hA Y hy).1)] at h

end Chowla02

/- CountPairs -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def freqCross (ξ ζ : R3) (t : R3 × R3) : R3 :=
  t.2^3*ξ - t.1^3*ζ

def bandEligible (r : ℕ) (Y : R3) : Prop :=
  ∃ S : Finset R3, Y = ∏ P ∈ S, P ∧
    ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree

variable {m k u v r D : ℕ} {ξ ζ : R3} {t : R3 × R3} {A : Finset R3}

theorem basisBox_natDegree (h : ξ ∈ basisBox u) : ξ.natDegree ≤ u-1 := by
  by_cases hz : ξ = 0
  · simp [hz]
  have hd := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp h)
  omega

theorem freqCross_natDegree (hξ : ξ ∈ basisBox u) (hζ : ζ ∈ basisBox v)
    (ht : t ∈ basisBox m ×ˢ basisBox k) :
    (freqCross ξ ζ t).natDegree ≤ max (3*(k-1)+(u-1)) (3*(m-1)+(v-1)) := by
  obtain ⟨hc,hd⟩ := mem_product.mp ht
  exact natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 (basisBox_natDegree hd))
      (basisBox_natDegree hξ))
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 (basisBox_natDegree hc))
      (basisBox_natDegree hζ))

/-- A nonzero cross product admits only a bounded number of band divisors. -/
theorem countPairs_nonzero (hr : 0 < r) (hA : ∀ Y ∈ A, bandEligible r Y)
    (hD : ∀ t ∈ basisBox m ×ˢ basisBox k, (freqCross ξ ζ t).natDegree ≤ D) :
    (∑ t ∈ basisBox m ×ˢ basisBox k,
      (A.filter fun Y => freqCross ξ ζ t ≠ 0 ∧ Y ∣ freqCross ξ ζ t).card) ≤
      3^(m+k) * 2^(10*D/r) := by
  have ht (t : R3 × R3) (ht : t ∈ basisBox m ×ˢ basisBox k) :
      (A.filter fun Y => freqCross ξ ζ t ≠ 0 ∧ Y ∣ freqCross ξ ζ t).card ≤ 2^(10*D/r) := by
    by_cases hz : freqCross ξ ζ t = 0
    · simp [hz]
    simp only [hz, ne_eq, not_false_eq_true, true_and]
    refine (countFactor_filter hr hz hA).trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left 10 (hD t ht)))
  refine (sum_le_sum ht).trans ?_
  rw [sum_const, Nat.nsmul_eq_mul, card_product, basisBox_card, basisBox_card, ← pow_add]

/-- A zero cross product contributes every modulus, but the coefficients lie
on a single axis when the frequency is nonzero. -/
theorem countPairs_zero (m k : ℕ) (A : Finset R3) (hξζ : ξ ≠ 0 ∨ ζ ≠ 0) :
    (∑ t ∈ basisBox m ×ˢ basisBox k,
      (A.filter fun _ => freqCross ξ ζ t = 0).card) ≤ 3^(max m k) * A.card := by
  have he (t : R3 × R3) :
      (A.filter fun _ => freqCross ξ ζ t = 0).card =
        if freqCross ξ ζ t = 0 then A.card else 0 := by
    by_cases hz : freqCross ξ ζ t = 0 <;> simp [hz]
  simp only [he]
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (countAxis_card m k hξζ)

theorem countPairs_total (hr : 0 < r) (hA : ∀ Y ∈ A, bandEligible r Y)
    (hD : ∀ t ∈ basisBox m ×ˢ basisBox k, (freqCross ξ ζ t).natDegree ≤ D)
    (hξζ : ξ ≠ 0 ∨ ζ ≠ 0) :
    (∑ t ∈ basisBox m ×ˢ basisBox k, (A.filter fun Y => Y ∣ freqCross ξ ζ t).card) ≤
      3^(m+k) * 2^(10*D/r) + 3^(max m k) * A.card := by
  refine le_trans ?_ (Nat.add_le_add (countPairs_nonzero hr hA hD) (countPairs_zero m k A hξζ))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases hz : freqCross ξ ζ t = 0 <;> simp [hz]

end Chowla02

/- CountParallel -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- A rank-one pair over the polynomial ring has a common direction.
When the first vector vanishes, the second itself serves as direction. -/
theorem countParallel_factor {c d c' d' : R3} (h : c*d'-c'*d = 0) :
    ∃ u v x y : R3, c = x*u ∧ d = x*v ∧ c' = y*u ∧ d' = y*v := by
  by_cases hz : c = 0 ∧ d = 0
  · exact ⟨c',d',0,1, by simp [hz.1,hz.2]⟩
  let x := EuclideanDomain.gcd c d
  have hx : x ≠ 0 := fun he => hz (EuclideanDomain.gcd_eq_zero_iff.mp he)
  obtain ⟨u,hu⟩ : x ∣ c := EuclideanDomain.gcd_dvd_left c d
  obtain ⟨v,hv⟩ : x ∣ d := EuclideanDomain.gcd_dvd_right c d
  let a := EuclideanDomain.gcdA c d
  let b := EuclideanDomain.gcdB c d
  have hbez : x = c*a+d*b := EuclideanDomain.gcd_eq_gcd_ab c d
  have he : c*d' = c'*d := sub_eq_zero.mp h
  refine ⟨u,v,x,c'*a+d'*b,hu,hv,?_,?_⟩
  · apply mul_left_cancel₀ hx
    calc
      x*c' = (c*a + d*b)*c' := congrArg (· * c') hbez
      _ = c*(c'*a) + (c'*d)*b := by ring
      _ = (x*u)*(c'*a) + ((x*u)*d')*b := by rw [← he, hu]
      _ = _ := by ring
  · apply mul_left_cancel₀ hx
    calc
      x*d' = (c*a + d*b)*d' := congrArg (· * d') hbez
      _ = (c*d')*a + d*(d'*b) := by ring
      _ = (c'*(x*v))*a + (x*v)*(d'*b) := by rw [he, hv]
      _ = _ := by ring

private theorem parallel_length {m : ℕ} {x u v : R3} (hx : x ≠ 0)
    (hu : x*u ∈ basisBox m) (hv : x*v ∈ basisBox m) (hm : 0 < m) :
    max u.natDegree v.natDegree < m := by
  have h (t : R3) (ht : x*t ∈ basisBox m) : t.natDegree < m := by
    by_cases hz : t = 0
    · simpa [hz] using hm
    have hh := (natDegree_lt_iff_degree_lt (mul_ne_zero hx hz)).mpr
      ((basisBox_mem _ _).mp ht)
    rw [natDegree_mul hx hz] at hh
    omega
  exact max_lt (h u hu) (h v hv)

private theorem parallel_scale {m : ℕ} {x u v : R3} (huv : u ≠ 0 ∨ v ≠ 0)
    (hu : x*u ∈ basisBox m) (hv : x*v ∈ basisBox m) :
    x ∈ basisBox (m - max u.natDegree v.natDegree) := by
  apply (basisBox_mem _ _).mpr
  by_cases hx : x = 0
  · simp [hx]
  have h (t : R3) (ht : x*t ∈ basisBox m) (hz : t ≠ 0) :
      x.natDegree + t.natDegree < m := by
    have hh := (natDegree_lt_iff_degree_lt (mul_ne_zero hx hz)).mpr
      ((basisBox_mem _ _).mp ht)
    rwa [natDegree_mul hx hz] at hh
  apply (natDegree_lt_iff_degree_lt hx).mp
  by_cases h₁ : u = 0
  · have hl := h v hv (huv.resolve_left (not_not.mpr h₁))
    rw [h₁, natDegree_zero]
    omega
  have hl := h u hu h₁
  by_cases h₂ : v = 0
  · rw [h₂, natDegree_zero]
    omega
  have hr := h v hv h₂
  omega

private noncomputable def parallel_layer (m j : ℕ) : Finset ((R3 × R3) × (R3 × R3)) :=
  (((basisBox (j+1) ×ˢ basisBox (j+1)) ×ˢ
    (basisBox (m-j) ×ˢ basisBox (m-j)))).image fun t =>
      ((t.2.1*t.1.1,t.2.1*t.1.2),(t.2.2*t.1.1,t.2.2*t.1.2))

private theorem parallel_layer_card (m j : ℕ) (hj : j ∈ range m) :
    (parallel_layer m j).card ≤ 9*3^(2*m) := by
  apply card_image_le.trans
  simp only [card_product, basisBox_card, ← pow_add]
  have hl := mem_range.mp hj
  rw [show j+1+(j+1)+(m-j+(m-j)) = 2+2*m by omega, pow_add]
  exact le_rfl

/-- Count parallel ordered pairs, including the all-zero pair. -/
theorem countParallel_card {m k : ℕ} (hk : k ≤ m) :
    (((basisBox m ×ˢ basisBox k) ×ˢ (basisBox m ×ˢ basisBox k)).filter
      (fun t => t.1.1*t.2.2 - t.2.1*t.1.2 = 0)).card ≤ (9*m+1)*3^(2*m) := by
  let S := ((basisBox m ×ˢ basisBox k) ×ˢ (basisBox m ×ˢ basisBox k)).filter
      (fun t => t.1.1*t.2.2 - t.2.1*t.1.2 = 0)
  let U := (range m).biUnion (parallel_layer m)
  have hsub : S ⊆ insert ((0,0),(0,0)) U := by
    rintro ⟨⟨c,d⟩,c',d'⟩ ht
    simp only [S, mem_filter, mem_product] at ht
    obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,he⟩ := ht
    have hw : basisBox k ⊆ basisBox m := by
      intro t ht
      exact (basisBox_mem _ _).mpr (((basisBox_mem _ _).mp ht).trans_le (Nat.cast_le.mpr hk))
    replace h₂ := hw h₂
    replace h₄ := hw h₄
    obtain ⟨u,v,x,y,rfl,rfl,rfl,rfl⟩ := countParallel_factor he
    by_cases hz : ((x*u,x*v),(y*u,y*v)) = ((0,0),(0,0))
    · exact mem_insert.mpr (Or.inl hz)
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! hh
      exact hz (by simp [hh.1,hh.2])
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hh
      exact hz (by simp [hh.1,hh.2])
    have hm : 0 < m := by
      have hpos {t : R3} (ht : t ∈ basisBox m) (hne : t ≠ 0) : 0 < m :=
        Nat.zero_lt_of_lt ((natDegree_lt_iff_degree_lt hne).mpr ((basisBox_mem _ _).mp ht))
      rcases hxy with hx | hy <;> rcases huv with hu | hv
      · exact hpos h₁ (mul_ne_zero hx hu)
      · exact hpos h₂ (mul_ne_zero hx hv)
      · exact hpos h₃ (mul_ne_zero hy hu)
      · exact hpos h₄ (mul_ne_zero hy hv)
    let j := max u.natDegree v.natDegree
    have hj : j < m := hxy.elim (fun hx => parallel_length hx h₁ h₂ hm)
      (fun hy => parallel_length hy h₃ h₄ hm)
    have hbox (t : R3) (ht : t.natDegree ≤ j) : t ∈ basisBox (j+1) :=
      (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le ht)))
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩))
    exact mem_image.mpr ⟨((u,v),(x,y)), mem_product.mpr
      ⟨mem_product.mpr ⟨hbox u (le_max_left _ _),hbox v (le_max_right _ _)⟩,
        mem_product.mpr ⟨parallel_scale huv h₁ h₂, parallel_scale huv h₃ h₄⟩⟩, rfl⟩
  have hc : U.card ≤ m * (9*3^(2*m)) := by
    refine card_biUnion_le.trans ((sum_le_sum (parallel_layer_card m)).trans ?_)
    rw [sum_const, card_range, Nat.nsmul_eq_mul]
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  calc
    _ ≤ m * (9*3^(2*m)) + 3^(2*m) := Nat.add_le_add hc (Nat.succ_le_of_lt (by positivity))
    _ = _ := by ring

end Chowla02

/- CountFiber -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {H u v a : R3} {m : ℕ}

/-- Any solution in the box is a valid center for the whole residue class. -/
theorem countFiber_eq (hH : H ≠ 0) (hu : IsCoprime H u)
    (ha : a ∈ basisBox m) (hd : H ∣ u*a-v) :
    (basisBox m).filter (fun x => H ∣ u*x-v) = boundFiber H m 0 a := by
  have ha' : a ∈ V3 m := mem_degreeLT.mpr ((basisBox_mem m a).mp ha)
  ext x
  rw [mem_filter, boundFiber_mem hH]
  constructor
  · rintro ⟨hx, hd'⟩
    have hsub := dvd_sub hd' hd
    rw [sub_sub_sub_cancel_right, ← mul_sub] at hsub
    refine ⟨hu.dvd_of_dvd_mul_left hsub, ?_⟩
    exact mem_degreeLT.mp ((V3 m).sub_mem (mem_degreeLT.mpr ((basisBox_mem m x).mp hx)) ha')
  · rintro ⟨hx, hd'⟩
    refine ⟨(basisBox_mem m x).mpr (mem_degreeLT.mp (boundFiber_mem_box ha' hd')), ?_⟩
    rw [show u*x-v = u*(x-a) + (u*a-v) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hx u) hd

theorem countFiber_affine (hH : H ≠ 0) (hu : IsCoprime H u) (m : ℕ) (v : R3) :
    ((basisBox m).filter (fun x => H ∣ u*x-v)).card ≤ 3^(m-H.natDegree) := by
  rcases ((basisBox m).filter (fun x => H ∣ u*x-v)).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain ⟨hm,hd⟩ := mem_filter.mp ha
  rw [countFiber_eq hH hu hm hd, boundFiber_card hH, Nat.sub_zero]

theorem countFiber (hH : H ≠ 0) (m : ℕ) (a : R3) :
    ((basisBox m).filter (fun x => H ∣ x-a)).card ≤ 3^(m-H.natDegree) := by
  simpa only [one_mul] using countFiber_affine hH (show IsCoprime H 1 from
    ⟨0, 1, by simp⟩) m a

/-- The two coordinates may have different free lengths, including length zero. -/
theorem countFiber_pair (hH : H ≠ 0) (hu : IsCoprime H u) (m k : ℕ) (v w : R3) :
    (((basisBox m) ×ˢ (basisBox k)).filter
      (fun t => H ∣ u*t.1-v ∧ H ∣ u*t.2-w)).card ≤
      3^((m-H.natDegree)+(k-H.natDegree)) := by
  let A := (basisBox m).filter (fun x => H ∣ u*x-v)
  let B := (basisBox k).filter (fun y => H ∣ u*y-w)
  calc
    _ ≤ (A ×ˢ B).card := by
      apply card_le_card
      intro t ht
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,hx⟩, mem_filter.mpr ⟨hb,hy⟩⟩
    _ = A.card * B.card := card_product A B
    _ ≤ 3^(m-H.natDegree) * 3^(k-H.natDegree) :=
      Nat.mul_le_mul (countFiber_affine hH hu m v) (countFiber_affine hH hu k w)
    _ = _ := (pow_add _ _ _).symm

end Chowla02

/- CountTrim -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {U Y c d c₀ d₀ : R3} {S : Finset R3} {m k : ℕ}

/-- This also covers the singleton box when the degree loss exhausts the length. -/
theorem countTrim_mem (hU : U ≠ 0) (m : ℕ) (x : R3) :
    U*x ∈ basisBox m ↔ x ∈ basisBox (m-U.natDegree) := by
  rw [basisBox_mem, basisBox_mem]
  by_cases hx : x = 0
  · simp [hx]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hU hx), natDegree_mul hU hx,
    ← natDegree_lt_iff_degree_lt hx]
  omega

theorem countTrim (hU : U ≠ 0) (hc : c = U*c₀) (hd : d = U*d₀) (m k : ℕ) :
    (c,d) ∈ (basisBox m) ×ˢ (basisBox k) ↔
      (c₀,d₀) ∈ (basisBox (m-U.natDegree)) ×ˢ (basisBox (k-U.natDegree)) := by
  rw [hc, hd, mem_product, mem_product]
  exact and_congr (countTrim_mem hU m c₀) (countTrim_mem hU k d₀)

/-- Remove exactly the prime factors of Y dividing both coordinates.
No prime left in the complementary set divides both reduced coordinates. -/
theorem countTrim_split (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (c d : R3) :
    let T := S.filter fun P => P ∣ c ∧ P ∣ d
    let D := S \ T
    let U := ∏ P ∈ T, P
    let A := ∏ P ∈ D, P
    S = T ∪ D ∧ Disjoint T D ∧ Y = U*A ∧ U.Monic ∧ A.Monic ∧ IsCoprime U A ∧
    ∃ c₀ d₀ : R3, c = U*c₀ ∧ d = U*d₀ ∧
      ∀ P ∈ D, ¬ P ∣ c₀ ∨ ¬ P ∣ d₀ := by
  let T := S.filter fun P => P ∣ c ∧ P ∣ d
  let D := S \ T
  let U := ∏ P ∈ T, P
  let A := ∏ P ∈ D, P
  have ht : T ⊆ S := filter_subset _ _
  have hd : D ⊆ S := sdiff_subset
  have hdis : Disjoint T D := disjoint_sdiff
  have hsplit : S = T ∪ D := (union_sdiff_of_subset ht).symm
  have hp (P : R3) (hP : P ∈ S) (Q : R3) (hQ : Q ∈ S) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨hpm,hpi⟩ := hS P hP
    obtain ⟨hqm,hqi⟩ := hS Q hQ
    apply hpi.coprime_iff_not_dvd.mpr
    intro h
    exact hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
  have hu (x : R3) (hx : ∀ P ∈ T, P ∣ x) : U ∣ x :=
    Finset.prod_dvd_of_coprime (fun P hP Q hQ => hp P (ht hP) Q (ht hQ)) hx
  obtain ⟨f,hf⟩ := hu c (fun _ h => (mem_filter.mp h).2.1)
  obtain ⟨g,hg⟩ := hu d (fun _ h => (mem_filter.mp h).2.2)
  refine ⟨hsplit, hdis, ?_, monic_prod_of_monic T _ (fun P h => (hS P (ht h)).1),
    monic_prod_of_monic D _ (fun P h => (hS P (hd h)).1), ?_, f, g, hf, hg, ?_⟩
  · calc
      Y = ∏ P ∈ S, P := hY
      _ = ∏ P ∈ T ∪ D, P := congrArg (fun I : Finset R3 => ∏ P ∈ I, P) hsplit
      _ = U*A := prod_union hdis
  · refine IsCoprime.prod_left (fun P hP => IsCoprime.prod_right (fun Q hQ => ?_))
    apply hp P (ht hP) Q (hd hQ)
    exact fun he => disjoint_left.mp hdis hP (he.symm ▸ hQ)
  · intro P hP
    by_cases hpf : P ∣ f
    · right
      intro hpg
      apply (mem_sdiff.mp hP).2
      exact mem_filter.mpr ⟨hd hP, hf.symm ▸ (dvd_mul_of_dvd_right hpf U),
        hg.symm ▸ (dvd_mul_of_dvd_right hpg U)⟩
    exact Or.inl hpf

/-- Lift the splitting to a pair of prescribed coefficient boxes. -/
theorem countTrim_pair (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hY : Y = ∏ P ∈ S, P) (ht : (c,d) ∈ (basisBox m) ×ˢ (basisBox k)) :
    ∃ (T D : Finset R3) (U A c₀ d₀ : R3),
      T = S.filter (fun P => P ∣ c ∧ P ∣ d) ∧ D = S \ T ∧ S = T ∪ D ∧ Disjoint T D ∧
      U = (∏ P ∈ T, P) ∧ A = (∏ P ∈ D, P) ∧ Y = U*A ∧ U.Monic ∧ A.Monic ∧
      IsCoprime U A ∧ c = U*c₀ ∧ d = U*d₀ ∧
      (c₀,d₀) ∈ (basisBox (m-U.natDegree)) ×ˢ (basisBox (k-U.natDegree)) ∧
      ∀ P ∈ D, ¬ P ∣ c₀ ∨ ¬ P ∣ d₀ := by
  obtain ⟨hs,hd,hy,hu,ha,hco,f,g,hf,hg,hr⟩ := countTrim_split hS hY c d
  exact ⟨_, _, _, _, f, g, rfl, rfl, hs, hd, rfl, rfl, hy, hu, ha, hco, hf, hg,
    (countTrim hu.ne_zero hf hg m k).mp ht, hr⟩

end Chowla02

/- CountSupport -/
namespace Chowla02
open Finset
open scoped Classical

/-- Ordered pairs of coefficient vectors with a supporting modulus each.
We retain only vectors with nonzero determinant. -/
noncomputable def countSupport (m k : ℕ) (A : Finset R3) (ξ ζ : R3) :
    Finset (((R3 × R3) × R3) × ((R3 × R3) × R3)) :=
  let S := (basisBox m ×ˢ basisBox k) ×ˢ A
  (S ×ˢ S).filter fun p =>
    p.1.1.1*p.2.1.2 - p.2.1.1*p.1.1.2 ≠ 0 ∧
      p.1.2 ∣ freqCross ξ ζ p.1.1 ∧ p.2.2 ∣ freqCross ξ ζ p.2.1

variable {m k v r D : ℕ} {A : Finset R3} {ξ ζ : R3}

/-- At a nonzero frequency, two zero cross products would force the
coefficient vectors to be parallel. Thus there is no squared axis term. -/
theorem countSupport_card (hr : 0 < r) (hA : ∀ Y ∈ A, bandEligible r Y)
    (hD : ∀ t ∈ basisBox m ×ˢ basisBox k, (freqCross ξ ζ t).natDegree ≤ D)
    (hξζ : ξ ≠ 0 ∨ ζ ≠ 0) (hk : k ≤ m) (hv : A.card ≤ 3^v) :
    (countSupport m k A ξ ζ).card ≤ (3^(m+k)*2^(10*D/r))^2 +
      2*(3^(m+k)*2^(10*D/r))*(3^m*3^v) := by
  let S := (basisBox m ×ˢ basisBox k) ×ˢ A
  let N := S.filter fun p => freqCross ξ ζ p.1 ≠ 0 ∧ p.2 ∣ freqCross ξ ζ p.1
  let Z := S.filter fun p => freqCross ξ ζ p.1 = 0
  let b := 3^(m+k)*2^(10*D/r)
  let a := 3^m*3^v
  have hn : N.card ≤ b := by
    simpa only [N, S, b, card_filter, sum_product] using countPairs_nonzero hr hA hD
  have hz : Z.card ≤ a := by
    have h := countPairs_zero m k A hξζ
    rw [max_eq_left hk] at h
    simpa only [Z, S, a, card_filter, sum_product] using h.trans (Nat.mul_le_mul_left _ hv)
  have hsub : countSupport m k A ξ ζ ⊆ (N ×ˢ N) ∪ (N ×ˢ Z) ∪ (Z ×ˢ N) := by
    rintro ⟨⟨t,Y⟩,t',Y'⟩ hp
    change _ ∈ (S ×ˢ S).filter _ at hp
    obtain ⟨ht, hdet, hd, hd'⟩ := mem_filter.mp hp
    obtain ⟨ht,ht'⟩ := mem_product.mp ht
    rw [mem_union, mem_union]
    by_cases h : freqCross ξ ζ t = 0
    · have h' : freqCross ξ ζ t' ≠ 0 := fun h' => hdet (countAxis_det hξζ h h')
      exact Or.inr (mem_product.mpr ⟨mem_filter.mpr ⟨ht,h⟩,mem_filter.mpr ⟨ht',h',hd'⟩⟩)
    have hn' : (t,Y) ∈ N := mem_filter.mpr ⟨ht,h,hd⟩
    by_cases h' : freqCross ξ ζ t' = 0
    · exact Or.inl (Or.inr (mem_product.mpr ⟨hn',mem_filter.mpr ⟨ht',h'⟩⟩))
    exact Or.inl (Or.inl (mem_product.mpr ⟨hn',mem_filter.mpr ⟨ht',h',hd'⟩⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  rw [card_product, card_product, card_product]
  calc
    _ ≤ b*b + b*a + a*b := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul hn hn) (Nat.mul_le_mul hn hz)) (Nat.mul_le_mul hz hn)
    _ = _ := by unfold b a; ring

end Chowla02

/- CountParallelBand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def countMonicBox (n : ℕ) : Finset R3 :=
  (basisBox (n+1)).filter fun P => P.Monic ∧ P.natDegree = n

theorem countMonicBox_mem (n : ℕ) (P : R3) :
    P ∈ countMonicBox n ↔ P.Monic ∧ P.natDegree = n := by
  rw [countMonicBox, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨(basisBox_mem _ _).mpr ?_,h⟩⟩
  apply (natDegree_lt_iff_degree_lt h.1.ne_zero).mp
  rw [h.2]
  exact Nat.lt_succ_self _

theorem countMonicBox_card (n : ℕ) : (countMonicBox n).card = 3^n :=
  monicBoxCard (countMonicBox_mem n)

/-- Parallel coefficient vectors with two moduli admitting a common
monic factor of degree g. Different factorizations give just one pair. -/
noncomputable def countParallelBand (x y v g : ℕ) :
    Finset (((R3 × R3) × R3) × ((R3 × R3) × R3)) :=
  let C := basisBox x ×ˢ basisBox y
  let S := (C ×ˢ C).filter fun t => t.1.1*t.2.2 - t.2.1*t.1.2 = 0
  let T := countMonicBox g ×ˢ (countMonicBox (v-g) ×ˢ countMonicBox (v-g))
  (S ×ˢ T).image fun p =>
    ((p.1.1,p.2.1*p.2.2.1),(p.1.2,p.2.1*p.2.2.2))

variable {x y v g : ℕ} {t t' : R3 × R3} {Y Y' : R3}

theorem countParallelBand_mem :
    ((t,Y),(t',Y')) ∈ countParallelBand x y v g ↔
      t ∈ basisBox x ×ˢ basisBox y ∧ t' ∈ basisBox x ×ˢ basisBox y ∧
      t.1*t'.2 - t'.1*t.2 = 0 ∧
      ∃ G A A' : R3, G.Monic ∧ G.natDegree = g ∧
        A.Monic ∧ A.natDegree = v-g ∧ A'.Monic ∧ A'.natDegree = v-g ∧
        Y = G*A ∧ Y' = G*A' := by
  constructor
  · intro h
    obtain ⟨⟨⟨u,w⟩,G,A,A'⟩,hm,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    obtain ⟨hs,ht⟩ := mem_product.mp hm
    obtain ⟨hu,hw⟩ := mem_product.mp (mem_filter.mp hs).1
    obtain ⟨hg,ha⟩ := mem_product.mp ht
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    obtain ⟨hg₁,hg₂⟩ := (countMonicBox_mem _ _).mp hg
    obtain ⟨hi₁,hi₂⟩ := (countMonicBox_mem _ _).mp hi
    obtain ⟨hj₁,hj₂⟩ := (countMonicBox_mem _ _).mp hj
    exact ⟨hu,hw,(mem_filter.mp hs).2,G,A,A',hg₁,hg₂,hi₁,hi₂,hj₁,hj₂,rfl,rfl⟩
  · rintro ⟨ht,ht',hd,G,A,A',hg,eg,ha,ea,ha',ea',rfl,rfl⟩
    refine mem_image.mpr ⟨((t,t'),G,A,A'),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,ht'⟩,hd⟩
    · exact mem_product.mpr ⟨(countMonicBox_mem _ _).mpr ⟨hg,eg⟩,
        mem_product.mpr ⟨(countMonicBox_mem _ _).mpr ⟨ha,ea⟩,
          (countMonicBox_mem _ _).mpr ⟨ha',ea'⟩⟩⟩

theorem countParallelBand_card (hy : y ≤ x) (hg : g ≤ v) :
    (countParallelBand x y v g).card ≤ (9*x+1)*3^(2*x+(2*v-g)) := by
  unfold countParallelBand
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul_right _ (countParallel_card hy)).trans
  rw [card_product, card_product, countMonicBox_card, countMonicBox_card,
    mul_assoc, ← pow_add, ← pow_add, ← pow_add]
  exact le_of_eq (by congr 2; omega)

end Chowla02

/- CountCancel -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {H A : R3} {S : Finset R3} {r x y : ℕ} {t t' : R3 × R3}

noncomputable def cancelDet (t t' : R3 × R3) : R3 :=
  t.1*t'.2 - t'.1*t.2

theorem cancelDet_degree (ht : t ∈ basisBox x ×ˢ basisBox y)
    (ht' : t' ∈ basisBox x ×ˢ basisBox y) : (cancelDet t t').natDegree ≤ x+y := by
  obtain ⟨hc,hd⟩ := mem_product.mp ht
  obtain ⟨hc',hd'⟩ := mem_product.mp ht'
  have h₁ := natDegree_mul_le_of_le (basisBox_natDegree hc) (basisBox_natDegree hd')
  have h₂ := natDegree_mul_le_of_le (basisBox_natDegree hc') (basisBox_natDegree hd)
  exact (natDegree_sub_le_of_le h₁ h₂).trans (by omega)

theorem countCancel_moduli (hr : 0 < r) (hS : ∀ G ∈ S, bandEligible r G)
    (ht : t ∈ basisBox x ×ˢ basisBox y) (ht' : t' ∈ basisBox x ×ˢ basisBox y) :
    (S.filter fun G => cancelDet t t' ≠ 0 ∧ G ∣ cancelDet t t').card ≤ 2^(10*(x+y)/r) := by
  by_cases hz : cancelDet t t' = 0
  · simp [hz]
  simp only [hz, ne_eq, not_false_eq_true, true_and]
  refine (countFactor_filter hr hz hS).trans ?_
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left 10 (cancelDet_degree ht ht')))

/-- For fixed t, first restrict the second pair by the two congruences,
then sum the allowed divisors of the nonzero determinant. -/
theorem countCancel_sum (hH : H ≠ 0) (hu : IsCoprime H A) (hr : 0 < r)
    (hS : ∀ G ∈ S, bandEligible r G) (A' : R3) (x y : ℕ) :
    (∑ t ∈ basisBox x ×ˢ basisBox y,
      ∑ t' ∈ (basisBox x ×ˢ basisBox y).filter
        (fun t' => H ∣ A*t'.1-A'*t.1 ∧ H ∣ A*t'.2-A'*t.2),
        (S.filter fun G => cancelDet t t' ≠ 0 ∧ G ∣ cancelDet t t').card) ≤
      3^(x+y+(x-H.natDegree)+(y-H.natDegree)) * 2^(10*(x+y)/r) := by
  let B := basisBox x ×ˢ basisBox y
  let C (t : R3 × R3) := B.filter fun t' => H ∣ A*t'.1-A'*t.1 ∧ H ∣ A*t'.2-A'*t.2
  have hf (t : R3 × R3) (ht : t ∈ B) :
      (∑ t' ∈ C t, (S.filter fun G => cancelDet t t' ≠ 0 ∧ G ∣ cancelDet t t').card) ≤
        3^((x-H.natDegree)+(y-H.natDegree)) * 2^(10*(x+y)/r) := by
    refine (sum_le_sum (s := C t)
      (fun _ ht' => countCancel_moduli hr hS ht (mem_filter.mp ht').1)).trans ?_
    rw [sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (countFiber_pair hH hu x y (A'*t.1) (A'*t.2))
  refine (sum_le_sum hf).trans ?_
  unfold B
  rw [sum_const, Nat.nsmul_eq_mul, card_product, basisBox_card, basisBox_card,
    ← pow_add, ← Nat.mul_assoc, ← pow_add, Nat.add_assoc (x+y)]

/-- Count ordered triples (t,t',G) under simultaneous cancellation. -/
theorem countCancel (hH : H ≠ 0) (hu : IsCoprime H A) (hr : 0 < r)
    (hS : ∀ G ∈ S, bandEligible r G) (A' : R3) (x y : ℕ) :
    (((basisBox x ×ˢ basisBox y) ×ˢ (basisBox x ×ˢ basisBox y) ×ˢ S).filter
      (fun z => H ∣ A*z.2.1.1-A'*z.1.1 ∧ H ∣ A*z.2.1.2-A'*z.1.2 ∧
        cancelDet z.1 z.2.1 ≠ 0 ∧ z.2.2 ∣ cancelDet z.1 z.2.1)).card ≤
      3^(x+y+(x-H.natDegree)+(y-H.natDegree)) * 2^(10*(x+y)/r) := by
  refine le_trans (le_of_eq ?_) (countCancel_sum hH hu hr hS A' x y)
  rw [card_filter, sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_product, sum_filter]
  refine sum_congr rfl fun t' _ => ?_
  rw [card_filter]
  by_cases h₁ : H ∣ A*t'.1-A'*t.1
  · by_cases h₂ : H ∣ A*t'.2-A'*t.2 <;> simp [h₁,h₂]
  · simp [h₁]

end Chowla02

/- CountCancelBand -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S : Finset R3} {r x y v g h : ℕ} {t t' : R3 × R3} {Y Y' : R3}

private noncomputable def cancelData (v g h : ℕ) : Finset (R3 × R3 × R3) :=
  (countMonicBox (v-g) ×ˢ countMonicBox (v-g) ×ˢ countMonicBox h).filter
    fun z => IsCoprime z.2.2 z.1

private noncomputable def cancelTriples (A A' H : R3) (x y : ℕ) (S : Finset R3) :
    Finset ((R3 × R3) × (R3 × R3) × R3) :=
  ((basisBox x ×ˢ basisBox y) ×ˢ (basisBox x ×ˢ basisBox y) ×ˢ S).filter
    (fun z => H ∣ A*z.2.1.1-A'*z.1.1 ∧ H ∣ A*z.2.1.2-A'*z.1.2 ∧
      cancelDet z.1 z.2.1 ≠ 0 ∧ z.2.2 ∣ cancelDet z.1 z.2.1)

/-- Project away the auxiliary factors, counting every resulting pair once. -/
noncomputable def countCancelBand (x y v g h : ℕ) (S : Finset R3) :
    Finset (((R3 × R3) × R3) × ((R3 × R3) × R3)) :=
  (cancelData v g h).biUnion fun z =>
    (cancelTriples z.1 z.2.1 z.2.2 x y S).image fun w =>
      ((w.1, w.2.2*z.1), (w.2.1, w.2.2*z.2.1))

theorem countCancelBand_mem :
    ((t,Y),(t',Y')) ∈ countCancelBand x y v g h S ↔
      t ∈ basisBox x ×ˢ basisBox y ∧ t' ∈ basisBox x ×ˢ basisBox y ∧
      cancelDet t t' ≠ 0 ∧ ∃ G ∈ S, ∃ A A' H : R3,
        A.Monic ∧ A.natDegree = v-g ∧ A'.Monic ∧ A'.natDegree = v-g ∧
        H.Monic ∧ H.natDegree = h ∧ Y = G*A ∧ Y' = G*A' ∧ IsCoprime H A ∧
        H ∣ A*t'.1-A'*t.1 ∧ H ∣ A*t'.2-A'*t.2 ∧ G ∣ cancelDet t t' := by
  rw [countCancelBand, mem_biUnion]
  constructor
  · rintro ⟨⟨A,A',H⟩, hz, hw⟩
    simp only [cancelData, mem_filter, mem_product, countMonicBox_mem] at hz
    obtain ⟨⟨hA,hA',hH⟩,hc⟩ := hz
    obtain ⟨⟨s,s',G⟩, hm, he⟩ := mem_image.mp hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    simp only [cancelTriples, mem_filter, mem_product] at hm
    obtain ⟨⟨hs,hs',hg⟩,ha,hb,hn,hd⟩ := hm
    exact ⟨mem_product.mpr hs,mem_product.mpr hs',hn,G,hg,A,A',H,hA.1,hA.2,hA'.1,hA'.2,hH.1,hH.2,rfl,rfl,hc,ha,hb,hd⟩
  · rintro ⟨ht,ht',hn,G,hg,A,A',H,hm,hd,hm',hd',hH,hh,rfl,rfl,hc,ha,hb,hg'⟩
    refine ⟨(A,A',H), ?_, mem_image.mpr ⟨(t,t',G), ?_, rfl⟩⟩
    · simp only [cancelData, mem_filter, mem_product, countMonicBox_mem]
      exact ⟨⟨⟨hm,hd⟩,⟨hm',hd'⟩,hH,hh⟩,hc⟩
    · simp only [cancelTriples, mem_filter, mem_product]
      exact ⟨⟨mem_product.mp ht,mem_product.mp ht',hg⟩,ha,hb,hn,hg'⟩

private theorem cancelData_card (v g h : ℕ) :
    (cancelData v g h).card ≤ 3^(2*(v-g)+h) := by
  unfold cancelData
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_product, countMonicBox_card, countMonicBox_card,
    ← pow_add, ← pow_add, show (v-g)+(v-g+h) = 2*(v-g)+h by omega]

theorem countCancelBand_card (hr : 0 < r) (hS : ∀ G ∈ S, bandEligible r G)
    (x y v g h : ℕ) :
    (countCancelBand x y v g h S).card ≤
      3^(2*(v-g)+h+x+y+(x-h)+(y-h)) * 2^(10*(x+y)/r) := by
  let D := 3^(x+y+(x-h)+(y-h)) * 2^(10*(x+y)/r)
  unfold countCancelBand
  refine (card_biUnion_le_card_mul _ _ D ?_).trans ?_
  · rintro ⟨A,A',H⟩ hz
    simp only [cancelData, mem_filter, mem_product, countMonicBox_mem] at hz
    obtain ⟨⟨_,_,hm,hd⟩,hc⟩ := hz
    have he := countCancel hm.ne_zero hc hr hS A' x y
    rw [hd] at he
    exact card_image_le.trans he
  · refine (Nat.mul_le_mul_right D (cancelData_card v g h)).trans ?_
    unfold D
    rw [← Nat.mul_assoc, ← pow_add,
      show 2*(v-g)+h+(x+y+(x-h)+(y-h)) = 2*(v-g)+h+x+y+(x-h)+(y-h) by omega]

end Chowla02

/- SharedSlope -/
namespace Chowla02

variable {K : Type*} [Field K]
variable {u v u' v' z z' : K}

/-- At an invertible jet the two value constraints force the two
coefficient vectors to be parallel. -/
theorem sharedSlope_det {a b c d : K} (hZ : a*d - c*b ≠ 0)
    (h₁ : u*a + v*b = 0) (h₂ : u'*a + v'*b = 0) : u*v' - u'*v = 0 := by
  apply (mul_eq_zero.mp (show (u*v' - u'*v) * (a*d - c*b) = 0 from ?_)).resolve_right hZ
  calc
    _ = (u*a + v*b) * (u'*c + v'*d) - (u'*a + v'*b) * (u*c + v*d) := by ring
    _ = 0 := by rw [h₁, h₂, zero_mul, zero_mul, sub_zero]

private theorem sharedSlope_line {U V a b : K} (hne : U ≠ 0 ∨ V ≠ 0)
    (hdet : U*v - u*V = 0) (h : U*a + V*b = 0) : u*a + v*b = 0 := by
  rcases hne with hU | hV
  · apply (mul_eq_zero.mp (show U * (u*a + v*b) = 0 from ?_)).resolve_left hU
    calc
      _ = u * (U*a + V*b) + (U*v - u*V)*b := by ring
      _ = 0 := by rw [h, hdet, mul_zero, zero_mul, add_zero]
  · apply (mul_eq_zero.mp (show V * (u*a + v*b) = 0 from ?_)).resolve_left hV
    calc
      _ = v * (U*a + V*b) - (U*v - u*V)*a := by ring
      _ = 0 := by rw [h, hdet, mul_zero, zero_mul, sub_zero]

/-- A nonzero effective row cuts out exactly the common value constraint. -/
theorem sharedSlope_value_iff (hdet : u*v' - u'*v = 0)
    (hne : z*u - z'*u' ≠ 0 ∨ z*v - z'*v' ≠ 0) (a b : K) :
    (z*u - z'*u')*a + (z*v - z'*v')*b = 0 ↔
      u*a + v*b = 0 ∧ u'*a + v'*b = 0 := by
  constructor
  · intro h
    constructor
    · apply sharedSlope_line hne _ h
      calc
        _ = z' * (u*v' - u'*v) := by ring
        _ = 0 := by rw [hdet, mul_zero]
    · apply sharedSlope_line hne _ h
      calc
        _ = z * (u*v' - u'*v) := by ring
        _ = 0 := by rw [hdet, mul_zero]
  · rintro ⟨h₁, h₂⟩
    calc
      _ = z*(u*a + v*b) - z'*(u'*a + v'*b) := by ring
      _ = 0 := by rw [h₁, h₂, mul_zero, mul_zero, sub_zero]

/-- Transfer the derivative support condition to both original rows. -/
theorem sharedSlope_deriv_iff (hdet : u*v' - u'*v = 0)
    (hne : z*u - z'*u' ≠ 0 ∨ z*v - z'*v' ≠ 0) (α β : K) :
    (z*v - z'*v')*α - (z*u - z'*u')*β = 0 ↔
      v*α - u*β = 0 ∧ v'*α - u'*β = 0 := by
  simpa only [mul_neg, neg_add_eq_sub] using sharedSlope_value_iff hdet hne (-β) α

/-- If the effective row vanishes, the first value constraint suffices.
Only the second scaling factor needs to be nonzero. -/
theorem sharedSlope_cancel_iff (hz' : z' ≠ 0) (hU : z*u - z'*u' = 0)
    (hV : z*v - z'*v' = 0) (a b : K) :
    (u*a + v*b = 0 ∧ u'*a + v'*b = 0) ↔ u*a + v*b = 0 := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  apply (mul_eq_zero.mp (show z' * (u'*a + v'*b) = 0 from ?_)).resolve_left hz'
  calc
    _ = z*(u*a + v*b) - ((z*u - z'*u')*a + (z*v - z'*v')*b) := by ring
    _ = 0 := by rw [h, hU, hV, mul_zero, zero_mul, zero_mul, add_zero, sub_zero]

theorem sharedSlope_cancel_deriv_iff (hz' : z' ≠ 0) (hU : z*u - z'*u' = 0)
    (hV : z*v - z'*v' = 0) (α β : K) :
    (v*α - u*β = 0 ∧ v'*α - u'*β = 0) ↔ v*α - u*β = 0 := by
  simpa only [mul_neg, neg_add_eq_sub] using sharedSlope_cancel_iff hz' hU hV (-β) α

/-- The two rational phase terms combine with the same effective row. -/
theorem sharedSlope_phase (z z' u v u' v' c d Z : K) :
    z*(u*c + v*d)/Z^2 - z'*(u'*c + v'*d)/Z^2 =
      ((z*u - z'*u')*c + (z*v - z'*v')*d)/Z^2 := by
  rw [← sub_div]
  ring

theorem sharedSlope_cancel_phase (hU : z*u - z'*u' = 0)
    (hV : z*v - z'*v' = 0) (c d Z : K) :
    z*(u*c + v*d)/Z^2 - z'*(u'*c + v'*d)/Z^2 = 0 := by
  rw [sharedSlope_phase, hU, hV, zero_mul, zero_mul, add_zero, zero_div]

end Chowla02

/- SharedRatio -/
namespace Chowla02

open Polynomial

variable {K : Type*} [Field K] {G A A' P : R3} {z a a' : K}

/-- At a shared factor of G the derivative of GA scales by the value of A. -/
theorem sharedRatio_derivative (φ : R3 →+* K) (hG : φ G = 0) (A : R3) :
    φ (derivative (G * A)) = φ (derivative G) * φ A := by
  rw [derivative_mul, map_add, map_mul, map_mul, hG, zero_mul, add_zero]

/-- One copy of a in the CRT cofactor and two in the squared derivative
give a cube in the denominator. -/
theorem sharedRatio_crt (z D t a : K) :
    z / (D * a ^ 2) / (t * a) = z / D / t / a ^ 3 := by
  rw [div_div, div_div, div_div]
  ring

/-- For G = P T and Y = G A the CRT cofactor at P is T A. After
factoring out its A, the remaining coefficient is independent of A. -/
theorem sharedRatio_local (φ : R3 →+* K) (hG : φ G = 0) (A T p q L M H : R3) :
    -(φ H) / φ (q^3 * (p * derivative (G*A))^2 * L^2 * M^2) / φ (T*A) =
      -(φ H) / φ (q^3 * (p * derivative G)^2 * L^2 * M^2) / φ T / (φ A)^3 := by
  have hd : φ (q^3 * (p * derivative (G*A))^2 * L^2 * M^2) =
      φ (q^3 * (p * derivative G)^2 * L^2 * M^2) * (φ A)^2 := by
    simp only [map_mul, map_pow, sharedRatio_derivative φ hG A]
    ring
  rw [hd, map_mul φ T A, sharedRatio_crt]

variable [CharP K 3]

/-- Frobenius is injective, so cancellation tests the uncubed ratios.
The numerators c and c' may both vanish. -/
theorem sharedRatio_zero_iff (hz : z ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (c c' : K) :
    z / a^3 * c^3 - z / a'^3 * c'^3 = 0 ↔ a'*c - a*c' = 0 := by
  rw [sub_eq_zero, sub_eq_zero, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero 3 ha) (pow_ne_zero 3 ha'), mul_assoc z, mul_assoc z,
    ← mul_pow, ← mul_pow, mul_comm c a', mul_comm c' a]
  constructor
  · exact fun h => frobenius_inj K 3 (mul_left_cancel₀ hz h)
  · intro h
    rw [h]

/-- Descent to the polynomial divisibility condition at a shared prime. -/
theorem sharedRatio_dvd_iff (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (hz : z ≠ 0) (ha : φ A ≠ 0) (ha' : φ A' ≠ 0) (C C' : R3) :
    z / (φ A)^3 * (φ C)^3 - z / (φ A')^3 * (φ C')^3 = 0 ↔ P ∣ A'*C - A*C' := by
  rw [sharedRatio_zero_iff hz ha ha', ← hφ, map_sub, map_mul, map_mul]

/-- The effective row vanishes exactly when both uncubed coordinates agree
after clearing the two complementary factors of the moduli. -/
theorem sharedRatio_pair_iff (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (hz : z ≠ 0) (ha : φ A ≠ 0) (ha' : φ A' ≠ 0) (t t' : R3 × R3) :
    (z / (φ A)^3 * (φ t.1)^3 - z / (φ A')^3 * (φ t'.1)^3 = 0 ∧
     z / (φ A)^3 * (φ t.2)^3 - z / (φ A')^3 * (φ t'.2)^3 = 0) ↔
    P ∣ A'*t.1 - A*t'.1 ∧ P ∣ A'*t.2 - A*t'.2 := by
  rw [sharedRatio_dvd_iff φ hφ hz ha ha', sharedRatio_dvd_iff φ hφ hz ha ha']

/-- The complementary case gives the nonzero-row hypothesis of
`sharedSlope_value_iff` and `sharedSlope_deriv_iff`. -/
theorem sharedRatio_ne_iff (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (hz : z ≠ 0) (ha : φ A ≠ 0) (ha' : φ A' ≠ 0) (t t' : R3 × R3) :
    (z / (φ A)^3 * (φ t.1)^3 - z / (φ A')^3 * (φ t'.1)^3 ≠ 0 ∨
     z / (φ A)^3 * (φ t.2)^3 - z / (φ A')^3 * (φ t'.2)^3 ≠ 0) ↔
    (¬ P ∣ A'*t.1 - A*t'.1) ∨ (¬ P ∣ A'*t.2 - A*t'.2) :=
  or_congr (not_congr (sharedRatio_dvd_iff φ hφ hz ha ha' _ _))
    (not_congr (sharedRatio_dvd_iff φ hφ hz ha ha' _ _))

end Chowla02

/- SharedMode -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Local Fourier sum at a shared prime. Both value conditions are retained
and the two rational phases occur with opposite signs. -/
noncomputable def sharedMode (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 ∧ u*a+v*b = 0 ∧ u'*a+v'*b = 0 then
      ψ ((z*(u*c+v*d) - z'*(u'*c+v'*d))/(a*d-c*b)^2 + l*a + k*b + α*c + β*d)
    else 0

theorem sharedMode_nonparallel (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K)
    (hdet : u*v' - u'*v ≠ 0) : sharedMode ψ z z' u v u' v' l k α β = 0 := by
  unfold sharedMode
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ =>
    sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
  exact ite_eq_right fun h => hdet (sharedSlope_det h.1 h.2.1 h.2.2)

/-- A nonzero difference row gives one ordinary slope mode. -/
theorem sharedMode_effective (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K)
    (hdet : u*v' - u'*v = 0) (hne : z*u - z'*u' ≠ 0 ∨ z*v - z'*v' ≠ 0) :
    sharedMode ψ z z' u v u' v' l k α β =
      slopeMode ψ 1 (z*u - z'*u') (z*v - z'*v') l k α β := by
  unfold sharedMode slopeMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [← sharedSlope_value_iff hdet hne a b]
  rw [sub_div, sharedSlope_phase, one_mul]

/-- Complete cancellation leaves the first value condition in place. -/
theorem sharedMode_cancel (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K)
    (hz' : z' ≠ 0) (hU : z*u - z'*u' = 0) (hV : z*v - z'*v' = 0) :
    sharedMode ψ z z' u v u' v' l k α β = slopeMode ψ 0 u v l k α β := by
  unfold sharedMode slopeMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [sharedSlope_cancel_iff hz' hU hV a b]
  rw [sub_div, sharedSlope_cancel_phase hU hV, zero_mul, zero_div]

theorem sharedMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z z' u v u' v' l k α β : K) (hne : z*u - z'*u' ≠ 0 ∨ z*v - z'*v' ≠ 0) :
    ‖sharedMode ψ z z' u v u' v' l k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  by_cases hdet : u*v' - u'*v = 0
  · rw [sharedMode_effective ψ z z' u v u' v' l k α β hdet hne]
    exact slopeMode_bound ψ hp _ _ _ _ _ _ _ one_ne_zero hne
  rw [sharedMode_nonparallel ψ z z' u v u' v' l k α β hdet, norm_zero]
  positivity

/-- The unrestricted triangle bound counts at most three free coordinates. -/
theorem lineMode_card_bound (ψ : AddChar K ℂ) (z k α β : K) :
    ‖lineMode ψ z k α β‖ ≤ (Fintype.card K : ℝ)^3 := by
  have hn : ((nz K).card : ℝ) ≤ Fintype.card K := Nat.cast_le.mpr (card_le_univ _)
  have hq : 0 ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ ∑ _b ∈ nz K, ∑ _c ∈ nz K, ∑ _d : K, (1 : ℝ) := by
      unfold lineMode
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun d _ => (ψ.norm_apply _).le)
    _ = ((nz K).card : ℝ) * ((nz K).card * (Fintype.card K : ℝ)) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    _ ≤ (Fintype.card K : ℝ) * (Fintype.card K * (Fintype.card K : ℝ)) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_right hn hq) (mul_nonneg (Nat.cast_nonneg _) hq) hq
    _ = _ := by ring

theorem slopeMode_card_bound (ψ : AddChar K ℂ) (z u v l k α β : K)
    (hne : u ≠ 0 ∨ v ≠ 0) : ‖slopeMode ψ z u v l k α β‖ ≤ (Fintype.card K : ℝ)^3 := by
  by_cases hu : u = 0
  · have hv := hne.resolve_left (not_not.mpr hu)
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv]
    exact lineMode_card_bound ψ _ _ _ _
  rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
    slopeMode_axis ψ z u l _ α _ hu]
  exact lineMode_card_bound ψ _ _ _ _

theorem sharedMode_cancel_bound (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K)
    (hz' : z' ≠ 0) (hU : z*u - z'*u' = 0) (hV : z*v - z'*v' = 0)
    (hne : u ≠ 0 ∨ v ≠ 0) :
    ‖sharedMode ψ z z' u v u' v' l k α β‖ ≤ (Fintype.card K : ℝ)^3 := by
  rw [sharedMode_cancel ψ z z' u v u' v' l k α β hz' hU hV]
  exact slopeMode_card_bound ψ _ _ _ _ _ _ _ hne

/-- In both cases a nonzero Fourier coefficient is supported on both rows. -/
theorem sharedMode_support (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z z' u v u' v' l k α β : K) (hz' : z' ≠ 0)
    (h : sharedMode ψ z z' u v u' v' l k α β ≠ 0) :
    v*α - u*β = 0 ∧ v'*α - u'*β = 0 := by
  have hdet : u*v' - u'*v = 0 := by
    by_contra hd
    exact h (sharedMode_nonparallel ψ z z' u v u' v' l k α β hd)
  by_cases he : z*u - z'*u' ≠ 0 ∨ z*v - z'*v' ≠ 0
  · rw [sharedMode_effective ψ z z' u v u' v' l k α β hdet he] at h
    exact (sharedSlope_deriv_iff hdet he α β).mp (slopeMode_support ψ hp _ _ _ _ _ _ _ h)
  have hU := not_not.mp (not_or.mp he).1
  have hV := not_not.mp (not_or.mp he).2
  rw [sharedMode_cancel ψ z z' u v u' v' l k α β hz' hU hV] at h
  exact (sharedSlope_cancel_deriv_iff hz' hU hV α β).mpr (slopeMode_support ψ hp _ _ _ _ _ _ _ h)

end Chowla02

/- SharedSupport -/
namespace Chowla02
open Polynomial
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
variable {P T ξ ζ α β A A' : R3}

/-- Taking the cube root of the determinant relation is legitimate in the
residue field. This conclusion is independent of the choice of twist. -/
theorem sharedSupport_det (ψ : AddChar K ℂ)
    (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (t t' : R3 × R3) (z z' l k r s : K)
    (h : sharedMode ψ z z' ((φ t.1)^3) ((φ t.2)^3) ((φ t'.1)^3) ((φ t'.2)^3)
      l k r s ≠ 0) : P ∣ t.1*t'.2 - t'.1*t.2 := by
  rw [← hφ, map_sub, map_mul, map_mul, sub_eq_zero]
  have hc : (φ t.1)^3 * (φ t'.2)^3 - (φ t'.1)^3 * (φ t.2)^3 = 0 := by
    by_contra hn
    exact h (sharedMode_nonparallel ψ _ _ _ _ _ _ _ _ _ _ hn)
  rw [← mul_pow, ← mul_pow, sub_eq_zero] at hc
  exact frobenius_inj K 3 hc

/-- A nonzero transform at a shared prime forces three simultaneous
divisibilities, even after the common affine shear. -/
theorem sharedSupportDivisor (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (R : R3) (t t' : R3 × R3) (hR : φ R ≠ 0) (z z' l k : K) (hz' : z' ≠ 0)
    (hξ : P ∣ ξ - T^2 * derivative P * α) (hζ : P ∣ ζ - T^2 * derivative P * β)
    (h : sharedMode ψ z z' ((φ t.1)^3) ((φ t.2)^3) ((φ t'.1)^3) ((φ t'.2)^3)
      (l*φ R + φ α*φ (derivative R)) (k*φ R + φ β*φ (derivative R))
      (φ α*φ R) (φ β*φ R) ≠ 0) :
    P ∣ t.1*t'.2 - t'.1*t.2 ∧
    P ∣ t.2^3*ξ - t.1^3*ζ ∧ P ∣ t'.2^3*ξ - t'.1^3*ζ := by
  refine ⟨sharedSupport_det ψ φ hφ t t' _ _ _ _ _ _ h, ?_⟩
  obtain ⟨h₁, h₂⟩ := sharedMode_support ψ hp _ _ _ _ _ _ _ _ _ _ hz' h
  constructor
  · apply jetLocal_dvd hξ hζ
    rw [← hφ, map_sub, map_mul, map_mul, map_pow, map_pow]
    exact (jetShear_deriv φ hR _ _ _ _).mp h₁
  · apply jetLocal_dvd hξ hζ
    rw [← hφ, map_sub, map_mul, map_mul, map_pow, map_pow]
    exact (jetShear_deriv φ hR _ _ _ _).mp h₂

/-- Use the cardinality bound exactly when both complementary-factor
differences vanish modulo P. The differences are oriented as A t' - A' t. -/
theorem sharedSupport_bound (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (z : K) (hz : z ≠ 0) (ha : φ A ≠ 0) (ha' : φ A' ≠ 0)
    (t t' : R3 × R3) (ht : φ t.1 ≠ 0 ∨ φ t.2 ≠ 0) (l k r s : K) :
    ‖sharedMode ψ (z / (φ A)^3) (z / (φ A')^3)
      ((φ t.1)^3) ((φ t.2)^3) ((φ t'.1)^3) ((φ t'.2)^3) l k r s‖ ≤
      if P ∣ A*t'.1 - A'*t.1 ∧ P ∣ A*t'.2 - A'*t.2
      then (Fintype.card K : ℝ)^3 else 4 * (Fintype.card K : ℝ)^2 := by
  have he := (sharedRatio_pair_iff φ hφ hz ha ha' t t').trans
    (and_congr dvd_sub_comm dvd_sub_comm)
  split
  · rename_i hd
    obtain ⟨hU, hV⟩ := he.mpr hd
    exact sharedMode_cancel_bound ψ _ _ _ _ _ _ _ _ _ _
      (div_ne_zero hz (pow_ne_zero 3 ha')) hU hV (ht.imp (pow_ne_zero 3) (pow_ne_zero 3))
  · rename_i hd
    exact sharedMode_bound ψ hp _ _ _ _ _ _ _ _ _ _ (not_and_or.mp (mt he.mp hd))

end Chowla02

/- VarWindow -/
namespace Chowla02
namespace Window

variable {n d e r k l w g u : ℕ}

/-- Shift 11r degrees from the first witness to the second.
The combined witness degree is unchanged. -/
def wideV (d e r : ℕ) := v d e r + 11*r
def wideA (n d e r : ℕ) := a n d e r - 11*r

theorem wide_total (H : Window n d e r) :
    wideA n d e r + wideV d e r = a n d e r + v d e r ∧
    3*r ≤ wideA n d e r ∧ 3*r ≤ wideV d e r := by
  have h := H.witness.2.2.2.2
  unfold wideA wideV
  have h₁ : 11*r ≤ v d e r := by unfold v Δ; omega
  omega

theorem wide_budget (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*wideV d e r + 2*boundCost n d e r k g + 120*r ≤ wideA n d e r := by
  have := H.boundWindow_budget he hr hk hq
  unfold wideA wideV
  omega

def wideSplit (H : Window n d e r) (hr : 100 ≤ r) :
    BandSplit r (wideA n d e r) (wideV d e r) :=
  BandSplit.make hr H.wide_total.2.1 H.wide_total.2.2

theorem wide_residual (H : Window n d e r) {x y : ℕ}
    (h : x+y+(wideA n d e r+wideV d e r)+2 ≤ 2*n+2*r) :
    x+y+7*r+2 ≤ 4*m n d e r := by
  rw [H.wide_total.1] at h
  exact H.residual h

def wideLen (n d e r k : ℕ) :=
  (r+wideV d e r)+(2*(wideA n d e r+wideV d e r)-resLength r (m n d e r) k)

def coeffLen (n d e r k l u : ℕ) :=
  (wideLen n d e r k + 2 - l)/3 - u

theorem wide_slack (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    2*(wideLen n d e r k + 2) + 24*r + 2 ≤
      6*wideV d e r + wideA n d e r + 1 := by
  have hb := H.budget
  have hδ := (H.boundWindow_delta hr hk).2
  unfold boundDelta at hδ
  unfold wideLen wideA wideV a v s Δ m
  unfold m at hδ
  omega

theorem wide_coeff (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000)
    (hs : l+w = wideA n d e r+1) (hl : l ≤ w)
    (hu : u ≤ wideV d e r) :
    let b := (w-l+2)/3
    let x := coeffLen n d e r k l u
    let y := coeffLen n d e r k w u
    y ≤ x ∧ (0 < x → 2*x+8*r ≤ 2*(wideV d e r-u)+b) ∧
      (0 < y → 2*y+8*r+b ≤ 2*(wideV d e r-u)) := by
  have := H.wide_slack hr hk
  dsimp only [coeffLen]
  omega

def wideFreq (n d e r k g u h l : ℕ) :=
  2*(2*(wideV d e r-u)-h) - (l+1-boundCost n d e r k g)

theorem wide_freq (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k)
    (hs : l+w = wideA n d e r+1) (hl : l ≤ w)
    (hu : u ≤ wideV d e r) {h : ℕ} (hh : h ≤ wideV d e r-u) :
    let b := (w-l+2)/3
    let L := wideFreq n d e r k g u h l
    let D := wideFreq n d e r k g u h w
    D ≤ L ∧ (0 < L → 2*L+4*h ≤ 2*(wideV d e r-u)+3*b) ∧
      (0 < D → 2*D+4*h+3*b ≤ 2*(wideV d e r-u)) := by
  have hb := H.wide_budget he hr hk hq
  dsimp only [wideFreq]
  omega

end Window
end Chowla02

/- VarBudget -/
namespace Chowla02

/-- v is the active degree after trimming, b counts basis changes,
x,y are coefficient lengths, g is the degree shared by the two moduli,
h the degree on which their phases cancel, and L,D the two dual lengths. -/
structure VarBudget (r v b x y g h L D : ℕ) : Prop where
  hg : g ≤ v
  hh : h ≤ g
  hy : y ≤ x
  hxpos : 0 < x → 2*x+8*r ≤ 2*v+b
  hypos : 0 < y → 2*y+8*r+b ≤ 2*v
  hD : D ≤ L
  hLpos : 0 < L → 2*L+4*g ≤ 2*v+3*b
  hDpos : 0 < D → 2*D+4*g+3*b ≤ 2*v

namespace VarBudget

open Window

theorem of_window {n d e r k l w q u g h : ℕ}
    (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k)
    (hs : l+w = wideA n d e r+1) (hl : l ≤ w)
    (hu : u ≤ wideV d e r) (hg : g ≤ wideV d e r-u) (hh : h ≤ g) :
    VarBudget r (wideV d e r-u) ((w-l+2)/3)
      (coeffLen n d e r k l u) (coeffLen n d e r k w u) g h
      (wideFreq n d e r k q u g l) (wideFreq n d e r k q u g w) := by
  obtain ⟨hy,hx',hy'⟩ := H.wide_coeff hr hk hs hl hu
  obtain ⟨hD,hL',hD'⟩ := H.wide_freq he hr hk hq hs hl hu hg
  exact ⟨hg,hh,hy,hx',hy',hD,hL',hD'⟩

variable {r v b x y g h L D : ℕ}

theorem single (H : VarBudget r v b x y g h L D) (hx : 0 < x) :
    x + 4*r ≤ v+b := by
  have := H.hxpos hx
  omega

theorem parallel (H : VarBudget r v b x y g h L D) (hy : 0 < y) :
    (2*x+(2*v-g)+L+D) + 2*g+h+8*r ≤ 6*v+2*b := by
  rcases H with ⟨hg,hh,hyx,hx',hy',hD,hL',hD'⟩
  specialize hx' (hy.trans_le hyx)
  specialize hy' hy
  omega

theorem cancel (H : VarBudget r v b x y g h L D) (hy : 0 < y) :
    (2*(v-g)+h+x+y+(x-h)+(y-h)) + 2*g+h+8*r ≤ 6*v+2*b := by
  rcases H with ⟨hg,hh,hyx,hx',hy',hD,hL',hD'⟩
  specialize hx' (hy.trans_le hyx)
  specialize hy' hy
  omega

theorem nonzero (H : VarBudget r v b x y g h L D) (hy : 0 < y) (hL : 0 < L) :
    (2*(x+y)+L+D) + 2*g+h+8*r ≤ 6*v+2*b := by
  rcases H with ⟨hg,hh,hyx,hx',hy',hD,hL',hD'⟩
  specialize hx' (hy.trans_le hyx)
  specialize hy' hy
  specialize hL' hL
  omega

theorem one_axis (H : VarBudget r v b x y g h L D) (hy : 0 < y) (hL : 0 < L) :
    (x+(x+y)+v+L+D) + 2*g+h+8*r ≤ 6*v+2*b := by
  rcases H with ⟨hg,hh,hyx,hx',hy',hD,hL',hD'⟩
  specialize hx' (hy.trans_le hyx)
  specialize hy' hy
  specialize hL' hL
  omega

end VarBudget
end Chowla02

/- VarSingle -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {r v b x g h L D : ℕ} {E : R3} {A : Finset R3}

/-- At length zero the only polynomial is excluded by the nonzero condition. -/
theorem varSingle_empty (E : R3) (A : Finset R3) :
    ((basisBox 0 ×ˢ A).filter fun p => p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ht,hp',_⟩ := mem_filter.mp hp
  have hd := (basisBox_mem _ _).mp (mem_product.mp ht).1
  exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt hp').mpr hd)

theorem varSingle_card (H : VarBudget r v b x 0 g h L D) (hE : E ≠ 0) (hr : 0 < r)
    (hA : ∀ Y ∈ A, bandEligible r Y) :
    ((basisBox x ×ˢ A).filter fun p => p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E).card * 3^(4*r) ≤
      3^(v+b) * 2^(10*(3*x+E.natDegree)/r) := by
  by_cases hx : x = 0
  · rw [hx, varSingle_empty, card_empty, zero_mul]
    exact Nat.zero_le _
  let K := 2^(10*(3*x+E.natDegree)/r)
  have hcoeff (c : R3) (hc : c ∈ basisBox x) :
      (A.filter fun Y => c ≠ 0 ∧ Y ∣ c^3*E).card ≤ K := by
    by_cases hz : c = 0
    · simp [hz]
    simp only [ne_eq, hz, not_false_eq_true, true_and]
    have hne := mul_ne_zero (pow_ne_zero 3 hz) hE
    refine (countFactor_filter hr hne hA).trans ?_
    have hd := (natDegree_lt_iff_degree_lt hz).mpr ((basisBox_mem _ _).mp hc)
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    exact natDegree_mul_le_of_le (natDegree_pow_le_of_le 3 hd.le) le_rfl
  have hc : ((basisBox x ×ˢ A).filter fun p => p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E).card ≤ 3^x*K := by
    have hs := sum_le_sum hcoeff
    rw [sum_const, Nat.nsmul_eq_mul, basisBox_card] at hs
    simpa only [card_filter, sum_product] using hs
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_right_comm, ← pow_add]
  exact Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide) (H.single (Nat.pos_of_ne_zero hx)))

/-- A sum over the full coefficient and modulus box can be restricted
to the counted set when all other terms vanish. -/
theorem varSingle_sum (H : VarBudget r v b x 0 g h L D) (hE : E ≠ 0) (hr : 0 < r)
    (hA : ∀ Y ∈ A, bandEligible r Y) (f : R3 × R3 → ℂ)
    (hs : ∀ p ∈ basisBox x ×ˢ A, f p ≠ 0 → p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E)
    (hf : ∀ p ∈ basisBox x ×ˢ A, ‖f p‖ ≤ 1) :
    ‖∑ p ∈ basisBox x ×ˢ A, f p‖ * 3^(4*r) ≤
      (3:ℝ)^(v+b) * 2^(10*(3*x+E.natDegree)/r) := by
  let S := (basisBox x ×ˢ A).filter fun p => p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E
  have he : ∑ p ∈ S, f p = ∑ p ∈ basisBox x ×ˢ A, f p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    by_contra hz
    exact hn (mem_filter.mpr ⟨hp,hs p hp hz⟩)
  have hu : ‖∑ p ∈ S, f p‖ ≤ (S.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_le_sum (s := S) (fun p hp => hf p (mem_filter.mp hp).1))
  rw [← he]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  exact_mod_cast varSingle_card H hE hr hA

end Chowla02

/- VarNonzero -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

abbrev VarPair := ((R3 × R3) × R3) × ((R3 × R3) × R3)
abbrev VarTerm := VarPair × (R3 × R3)

def varLoss (x L r : ℕ) := 2^(10*(3*x+L)/r)

noncomputable def varNonzero (x y L D : ℕ) (A : Finset R3) : Finset VarTerm :=
  ((basisBox L ×ˢ basisBox D).erase (0,0)).biUnion fun t =>
    countSupport x y A t.1 t.2 ×ˢ {t}

variable {r v b x y g h L D : ℕ} {A : Finset R3}

theorem varNonzero_card (H : VarBudget r v b x y g h L D)
    (hr : 0 < r) (hA : ∀ Y ∈ A, bandEligible r Y) (hv : A.card ≤ 3^v) :
    (varNonzero x y L D A).card ≤
      3^(L+D)*((3^(x+y)*varLoss x L r)^2 + 2*(3^(x+y)*varLoss x L r)*(3^x*3^v)) := by
  let T := (basisBox L ×ˢ basisBox D).erase (0,0)
  have ht (t : R3 × R3) (ht : t ∈ T) :
      (countSupport x y A t.1 t.2 ×ˢ {t}).card ≤
        (3^(x+y)*varLoss x L r)^2 + 2*(3^(x+y)*varLoss x L r)*(3^x*3^v) := by
    obtain ⟨hn,hm⟩ := mem_erase.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    have hne : t.1 ≠ 0 ∨ t.2 ≠ 0 := by
      by_contra! he
      exact hn (Prod.ext he.1 he.2)
    rw [card_product, card_singleton, mul_one]
    apply countSupport_card (D := 3*x+L) hr hA _ hne H.hy hv
    intro u hu
    have hy := H.hy
    have hd := H.hD
    exact (freqCross_natDegree h₁ h₂ hu).trans (by omega)
  refine card_biUnion_le.trans ((sum_le_sum ht).trans ?_)
  rw [sum_const, Nat.nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [card_product, basisBox_card, basisBox_card, pow_add]

theorem varNonzero_bound (H : VarBudget r v b x y g h L D)
    (hr : 0 < r) (hy : 0 < y) (hA : ∀ Y ∈ A, bandEligible r Y) (hv : A.card ≤ 3^v) :
    (varNonzero x y L D A).card * 3^(2*g+h+8*r) ≤
      ((varLoss x L r)^2 + 2*varLoss x L r) * 3^(6*v+2*b) := by
  by_cases hL : 0 < L
  · let Q := varLoss x L r
    let J := 2*g+h+8*r
    refine (Nat.mul_le_mul_right _ (varNonzero_card H hr hA hv)).trans ?_
    have h₁ : 3^(2*(x+y)+L+D+J) ≤ 3^(6*v+2*b) :=
      Nat.pow_le_pow_right (by decide) (by have := H.nonzero hy hL; unfold J; omega)
    have h₂ : 3^(x+(x+y)+v+L+D+J) ≤ 3^(6*v+2*b) :=
      Nat.pow_le_pow_right (by decide) (by have := H.one_axis hy hL; unfold J; omega)
    calc
      _ = Q^2 * 3^(2*(x+y)+L+D+J) + 2*Q * 3^(x+(x+y)+v+L+D+J) := by
        change 3^(L+D)*((3^(x+y)*Q)^2 + 2*(3^(x+y)*Q)*(3^x*3^v))*3^J = _
        rw [show 2*(x+y) = x+y+(x+y) by omega]
        simp only [pow_add]
        ring
      _ ≤ Q^2 * 3^(6*v+2*b) + 2*Q * 3^(6*v+2*b) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
      _ = _ := (add_mul _ _ _).symm
  have hd := H.hD
  have h0 : basisBox 0 = {0} := by
    ext a
    rw [basisBox_mem, mem_singleton]
    by_cases ha : a = 0
    · simp [ha]
    simp [ha]
  have he : varNonzero x y L D A = ∅ := by
    simp [varNonzero, show L = 0 by omega, show D = 0 by omega, h0]
  rw [he, card_empty, zero_mul]
  exact Nat.zero_le _

end Chowla02

/- VarLayer -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def varBand (r v : ℕ) := (countMonicBox v).filter (bandEligible r)

theorem varBand_eligible {r v : ℕ} : ∀ Y ∈ varBand r v, bandEligible r Y :=
  fun _ h => (mem_filter.mp h).2

theorem varBand_card (r v : ℕ) : (varBand r v).card ≤ 3^v :=
  (card_filter_le _ _).trans (countMonicBox_card v).le

noncomputable def varLayer (r v x y g h L D : ℕ) : Finset VarTerm :=
  (countParallelBand x y v g ×ˢ (basisBox L ×ˢ basisBox D)) ∪
  (countCancelBand x y v g h (varBand r g) ×ˢ {(0,0)}) ∪
  varNonzero x y L D (varBand r v)

def varCost (x L r : ℕ) := 9*x+1 + varLoss x L r + ((varLoss x L r)^2+2*varLoss x L r)

variable {r v b x y g h L D : ℕ}

theorem varLayer_card (H : VarBudget r v b x y g h L D)
    (hr : 0 < r) (hy : 0 < y) :
    (varLayer r v x y g h L D).card * 3^(2*g+h+8*r) ≤ varCost x L r * 3^(6*v+2*b) := by
  let J := 2*g+h+8*r
  have hp :
      (countParallelBand x y v g ×ˢ (basisBox L ×ˢ basisBox D)).card * 3^J ≤
        (9*x+1)*3^(6*v+2*b) := by
    rw [card_product, card_product, basisBox_card, basisBox_card]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (countParallelBand_card H.hy H.hg))).trans ?_
    rw [mul_assoc (9*x+1), mul_assoc (9*x+1), ← pow_add, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by have := H.parallel hy; unfold J; omega))
  have hc : (countCancelBand x y v g h (varBand r g) ×ˢ ({(0,0)} : Finset (R3 × R3))).card * 3^J ≤
      varLoss x L r * 3^(6*v+2*b) := by
    rw [card_product, card_singleton, mul_one]
    refine (Nat.mul_le_mul_right _ (countCancelBand_card hr varBand_eligible x y v g h)).trans ?_
    rw [mul_comm _ (2^_), mul_assoc, ← pow_add]
    apply Nat.mul_le_mul
    · have := H.hy
      exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))
    · exact Nat.pow_le_pow_right (by decide) (by have := H.cancel hy; unfold J; omega)
  have hn := varNonzero_bound H hr hy varBand_eligible (varBand_card r v)
  unfold varLayer
  refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
  unfold varCost
  rw [add_mul, add_mul, add_mul _ _ (3^(6*v+2*b)), add_mul _ _ (3^(6*v+2*b))]
  exact Nat.add_le_add (Nat.add_le_add hp hc) hn

/-- Inputs are the two raw coefficient pairs, the two active moduli,
and the frequencies after a common change of scale. -/
theorem varLayer_mem {t t' f : R3 × R3} {Y Y' G A A' M : R3}
    (ht : t ∈ basisBox x ×ˢ basisBox y) (ht' : t' ∈ basisBox x ×ˢ basisBox y)
    (hY : Y ∈ varBand r v) (hY' : Y' ∈ varBand r v)
    (hf : f ∈ basisBox L ×ˢ basisBox D)
    (hG : G ∈ varBand r g)
    (hA : A.Monic) (ea : A.natDegree = v-g)
    (hA' : A'.Monic) (ea' : A'.natDegree = v-g)
    (hM : M.Monic) (hm : M.natDegree = h) (hc : IsCoprime M A)
    (eY : Y = G*A) (eY' : Y' = G*A')
    (hdet : G ∣ cancelDet t t')
    (h₁ : M ∣ A*t'.1-A'*t.1) (h₂ : M ∣ A*t'.2-A'*t.2)
    (h₃ : Y ∣ freqCross f.1 f.2 t) (h₄ : Y' ∣ freqCross f.1 f.2 t') :
    (((t,Y),(t',Y')),f) ∈ varLayer r v x y g h L D := by
  unfold varLayer
  rw [mem_union, mem_union]
  by_cases hd : cancelDet t t' = 0
  · obtain ⟨hg,eg⟩ := (countMonicBox_mem _ _).mp (mem_filter.mp hG).1
    exact Or.inl (Or.inl (mem_product.mpr ⟨countParallelBand_mem.mpr
      ⟨ht,ht',hd,G,A,A',hg,eg,hA,ea,hA',ea',eY,eY'⟩,hf⟩))
  by_cases hz : f = (0,0)
  · exact Or.inl (Or.inr (mem_product.mpr ⟨countCancelBand_mem.mpr
      ⟨ht,ht',hd,G,hG,A,A',M,hA,ea,hA',ea',hM,hm,eY,eY',hc,h₁,h₂,hdet⟩,mem_singleton.mpr hz⟩))
  exact Or.inr (mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨hz,hf⟩,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht,hY⟩,mem_product.mpr ⟨ht',hY'⟩⟩,
      hd,h₃,h₄⟩,mem_singleton_self _⟩⟩)

end Chowla02

/- VarShared -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Shared primes at which both components cancel. -/
noncomputable def varSharedPrimes (I J : Finset R3) (t t' : R3 × R3) : Finset R3 :=
  let A := ∏ P ∈ I \ J, P
  let A' := ∏ P ∈ J \ I, P
  (I ∩ J).filter fun P => P ∣ A*t'.1-A'*t.1 ∧ P ∣ A*t'.2-A'*t.2

noncomputable def varSharedM (I J : Finset R3) (t t' : R3 × R3) : R3 :=
  ∏ P ∈ varSharedPrimes I J t t', P

/-- Factor and degree data needed to put a pair into a variance layer. -/
structure VarShared (r v : ℕ) (t t' : R3 × R3) (Y Y' G A A' M : R3) : Prop where
  hY : Y ∈ countMonicBox v ∧ bandEligible r Y
  hY' : Y' ∈ countMonicBox v ∧ bandEligible r Y'
  hG : G ∈ countMonicBox G.natDegree ∧ bandEligible r G
  hg : G.natDegree ≤ v
  hA : A.Monic
  ea : A.natDegree = v-G.natDegree
  hA' : A'.Monic
  ea' : A'.natDegree = v-G.natDegree
  hM : M.Monic
  hm : M.natDegree ≤ G.natDegree
  hc : IsCoprime M A
  eY : Y = G*A
  eY' : Y' = G*A'
  hdet : G ∣ cancelDet t t'
  h₁ : M ∣ A*t'.1-A'*t.1
  h₂ : M ∣ A*t'.2-A'*t.2
  hMG : M ∣ G

variable {r v : ℕ} {I J : Finset R3}

private theorem varShared_coprime {P Q : R3} (hp : P.Monic ∧ Irreducible P)
    (hq : Q.Monic ∧ Irreducible Q) (hn : P ≠ Q) : IsCoprime P Q := by
  apply hp.2.coprime_iff_not_dvd.mpr
  exact fun hd => hn (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hd))

theorem varShared_prod_dvd {x : R3} (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (hx : ∀ P ∈ I, P ∣ x) : (∏ P ∈ I, P) ∣ x :=
  Finset.prod_dvd_of_coprime (fun P hp Q hq => varShared_coprime (hI P hp) (hI Q hq)) hx

theorem varShared_union_degree
    (hIJ : ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree)
    (hi : (∏ P ∈ I, P).natDegree = v) (hj : (∏ P ∈ J, P).natDegree = v) :
    (∏ P ∈ I ∪ J, P).natDegree = 2*v - (∏ P ∈ I ∩ J, P).natDegree := by
  have hI : I ⊆ I ∪ J := subset_union_left
  have hJ : J ⊆ I ∪ J := subset_union_right
  have hG : I ∩ J ⊆ I ∪ J := inter_subset_left.trans hI
  have hm (K : Finset R3) (hK : K ⊆ I ∪ J) : (∏ P ∈ K, P).Monic :=
    monic_prod_of_monic K _ (fun P hp => (hIJ P (hK hp)).1)
  have hd : (∏ P ∈ I ∪ J, P).natDegree + (∏ P ∈ I ∩ J, P).natDegree = v+v := by
    rw [← natDegree_mul (hm _ (Subset.refl _)).ne_zero (hm _ hG).ne_zero,
      prod_union_inter, natDegree_mul (hm _ hI).ne_zero (hm _ hJ).ne_zero, hi, hj]
  omega

theorem varShared (t t' : R3 × R3)
    (hIJ : ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree)
    (hi : (∏ P ∈ I, P).natDegree = v) (hj : (∏ P ∈ J, P).natDegree = v)
    (hdet : ∀ P ∈ I ∩ J, P ∣ cancelDet t t') :
    VarShared r v t t' (∏ P ∈ I, P) (∏ P ∈ J, P) (∏ P ∈ I ∩ J, P)
      (∏ P ∈ I \ J, P) (∏ P ∈ J \ I, P) (varSharedM I J t t') := by
  let D := varSharedPrimes I J t t'
  let G := ∏ P ∈ I ∩ J, P
  let A := ∏ P ∈ I \ J, P
  let A' := ∏ P ∈ J \ I, P
  have hI : I ⊆ I ∪ J := subset_union_left
  have hJ : J ⊆ I ∪ J := subset_union_right
  have hG : I ∩ J ⊆ I ∪ J := inter_subset_left.trans hI
  have hD : D ⊆ I ∩ J := filter_subset _ _
  have hA : I \ J ⊆ I ∪ J := sdiff_subset.trans hI
  have hA' : J \ I ⊆ I ∪ J := sdiff_subset.trans hJ
  have hmon (K : Finset R3) (hK : K ⊆ I ∪ J) : (∏ P ∈ K, P).Monic :=
    monic_prod_of_monic K _ (fun P hp => (hIJ P (hK hp)).1)
  have hel (K : Finset R3) (hK : K ⊆ I ∪ J) : bandEligible r (∏ P ∈ K, P) :=
    ⟨K, rfl, fun P hp => hIJ P (hK hp)⟩
  have hp (K : Finset R3) (hK : K ⊆ I ∪ J) (P : R3) (hP : P ∈ K) :
      P.Monic ∧ Irreducible P := ⟨(hIJ P (hK hP)).1, (hIJ P (hK hP)).2.1⟩
  have eY : (∏ P ∈ I, P) = G*A := (prod_inter_mul_prod_sdiff I J _).symm
  have eY' : (∏ P ∈ J, P) = G*A' := by
    unfold G
    rw [inter_comm]
    exact (prod_inter_mul_prod_sdiff J I _).symm
  have hg : G.Monic := hmon _ hG
  have ha : A.Monic := hmon _ hA
  have ha' : A'.Monic := hmon _ hA'
  have hd : varSharedM I J t t' ∣ G := prod_dvd_prod_of_subset D _ _ hD
  have de : G.natDegree + A.natDegree = v := by
    rw [← natDegree_mul hg.ne_zero ha.ne_zero, ← eY, hi]
  have de' : G.natDegree + A'.natDegree = v := by
    rw [← natDegree_mul hg.ne_zero ha'.ne_zero, ← eY', hj]
  have hc : IsCoprime (varSharedM I J t t') A := by
    refine IsCoprime.prod_left (fun P hP => IsCoprime.prod_right (fun Q hQ => ?_))
    apply varShared_coprime (hp _ hG P (hD hP)) (hp _ hA Q hQ)
    intro he
    exact (mem_sdiff.mp hQ).2 (he ▸ (mem_inter.mp (hD hP)).2)
  have hpd := hp _ (hD.trans hG)
  have hh (P : R3) (hP : P ∈ D) :
      P ∣ A*t'.1-A'*t.1 ∧ P ∣ A*t'.2-A'*t.2 := (mem_filter.mp hP).2
  exact ⟨⟨(countMonicBox_mem _ _).mpr ⟨hmon _ hI,hi⟩, hel _ hI⟩,
    ⟨(countMonicBox_mem _ _).mpr ⟨hmon _ hJ,hj⟩, hel _ hJ⟩,
    ⟨(countMonicBox_mem _ _).mpr ⟨hg,rfl⟩, hel _ hG⟩,
    show G.natDegree ≤ v by omega, ha, show A.natDegree = v-G.natDegree by omega,
    ha', show A'.natDegree = v-G.natDegree by omega,
    hmon _ (hD.trans hG), natDegree_le_of_dvd hd hg.ne_zero, hc, eY, eY',
    varShared_prod_dvd (hp _ hG) hdet, varShared_prod_dvd hpd (fun P hP => (hh P hP).1),
    varShared_prod_dvd hpd (fun P hP => (hh P hP).2), hd⟩

end Chowla02

/- VarProduct -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {B E : Finset R3} {r v g h : ℕ}

/-- Each factor consumes at least r/10 degrees. Summing before rounding
keeps the floor in the exponent of the local constants. -/
theorem varProduct_card (hB : ∀ P ∈ B, P.Monic ∧ r ≤ 10 * P.natDegree)
    (hr : 0 < r) (hdeg : (∏ P ∈ B, P).natDegree = 2*v - g) :
    B.card ≤ 20*v/r := by
  rw [natDegree_prod B _ (fun P hP => (hB P hP).1.ne_zero)] at hdeg
  apply (Nat.le_div_iff_mul_le hr).mpr
  calc
    B.card * r = ∑ _P ∈ B, r := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ P ∈ B, 10 * P.natDegree := sum_le_sum fun P hP => (hB P hP).2
    _ = 10 * (2*v - g) := by rw [← mul_sum, hdeg]
    _ ≤ 20*v := by omega

/-- Multiplication of the local bounds preserves the exact total degree
of the factors where the two phases cancel. -/
theorem varProduct_raw (hEB : E ⊆ B) (hB : ∀ P ∈ B, P.Monic) (f : R3 → ℂ)
    (hf : ∀ P ∈ B, ‖f P‖ * (3 : ℝ)^(2 * P.natDegree) ≤
      4 * (if P ∈ E then (3 : ℝ)^P.natDegree else 1)) :
    ‖∏ P ∈ B, f P‖ * (3 : ℝ)^(2 * (∏ P ∈ B, P).natDegree) ≤
      (4 : ℝ)^B.card * 3^(∏ P ∈ E, P).natDegree := by
  have hp : (∏ P ∈ B, ‖f P‖ * (3 : ℝ)^(2 * P.natDegree)) ≤
      ∏ P ∈ B, 4 * (if P ∈ E then (3 : ℝ)^P.natDegree else 1) :=
    prod_le_prod₀ (fun P _ => mul_nonneg (norm_nonneg _) (by positivity)) hf
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_ite_mem, inter_eq_right.mpr hEB,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← mul_sum] at hp
  rw [norm_prod, natDegree_prod B _ (fun P hP => (hB P hP).ne_zero),
    natDegree_prod E _ (fun P hP => (hB P (hEB hP)).ne_zero)]
  exact hp

/-- In the union of two degree-v moduli the shared part has degree g.
The fully cancelling subproduct contributes h additional powers of three. -/
theorem varProduct (hEB : E ⊆ B) (hB : ∀ P ∈ B, P.Monic ∧ r ≤ 10 * P.natDegree)
    (hr : 0 < r) (hdeg : (∏ P ∈ B, P).natDegree = 2*v - g) (hg : g ≤ v)
    (he : (∏ P ∈ E, P).natDegree = h) (f : R3 → ℂ)
    (hf : ∀ P ∈ B, ‖f P‖ * (3 : ℝ)^(2 * P.natDegree) ≤
      4 * (if P ∈ E then (3 : ℝ)^P.natDegree else 1)) :
    ‖∏ P ∈ B, f P‖ * (3 : ℝ)^(4*v) ≤ (4 : ℝ)^(20*v/r) * 3^(2*g+h) := by
  have hp := varProduct_raw hEB (fun P hP => (hB P hP).1) f hf
  rw [hdeg, he] at hp
  have hc : (4 : ℝ)^B.card ≤ 4^(20*v/r) :=
    pow_le_pow_right₀ (by norm_num) (varProduct_card hB hr hdeg)
  rw [show 4*v = 2*(2*v-g) + 2*g by omega, pow_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add, add_comm h (2*g)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end Chowla02

/- VarSum -/
namespace Chowla02
open Finset
open scoped Classical

variable {r v b x y g h L D : ℕ}

/-- A single layer of the paired sum. The outside power 3^(2*v+2*b)
accounts for the two active-modulus averages and the basis multiplicity. -/
theorem varLayer_sum (H : VarBudget r v b x y g h L D)
    (hr : 0 < r) (hy : 0 < y) (T : Finset VarTerm) (F : VarTerm → ℂ)
    (hs : ∀ z ∈ T, F z ≠ 0 → z ∈ varLayer r v x y g h L D ∧
      ‖F z‖ * 3^(4*v) ≤ (4:ℝ)^(20*v/r) * 3^(2*g+h)) :
    ‖∑ z ∈ T, F z‖ * 3^(8*r) ≤
      (varCost x L r : ℝ) * 4^(20*v/r) * 3^(2*v+2*b) := by
  let S := T.filter fun z => F z ≠ 0
  have he : ∑ z ∈ S, F z = ∑ z ∈ T, F z := by
    apply sum_subset (filter_subset _ _)
    exact fun z hz hn => Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hz,h⟩)
  have hS : S ⊆ varLayer r v x y g h L D :=
    fun z hz => (hs z (mem_filter.mp hz).1 (mem_filter.mp hz).2).1
  have hc : (S.card : ℝ) * 3^(2*g+h+8*r) ≤ (varCost x L r : ℝ) * 3^(6*v+2*b) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (card_le_card hS)).trans (varLayer_card H hr hy)
  have hu : ‖∑ z ∈ S, F z‖ * 3^(4*v) ≤ (S.card:ℝ) * (4^(20*v/r) * 3^(2*g+h)) := by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := S) (fun z hz => (hs z (mem_filter.mp hz).1 (mem_filter.mp hz).2).2))
  rw [← he]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^(4*v))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  calc
    _ = ((S.card:ℝ) * 3^(2*g+h+8*r)) * 4^(20*v/r) := by
      rw [pow_add _ (2*g+h)]
      ring
    _ ≤ ((varCost x L r : ℝ) * 3^(6*v+2*b)) * 4^(20*v/r) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show 6*v+2*b = 2*v+2*b+4*v by omega, pow_add _ (2*v+2*b)]
      ring

end Chowla02

/- VarAbsorb -/
namespace Chowla02

variable {r n x v L e : ℕ}

theorem var_square_le_three_pow (hr : 2 ≤ r) : r*r ≤ 3^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right r hr]

theorem varLoss_exponent (hr : 100 ≤ r) (hs : 200*n ≤ r*r)
    (hx : x ≤ n) (hL : L ≤ 4*n) :
    2*(10*(3*x+L)/r) ≤ r := by
  apply (Nat.mul_le_mul_right_iff (show 0 < r by omega)).mp
  rw [mul_assoc]
  have ht := Nat.div_mul_le_self (10*(3*x+L)) r
  omega

/-- Bound the linear and squared divisor losses by a common exponential. -/
theorem varCost_bound (hr : 100 ≤ r) (hn : 1000*r ≤ n) (hs : 200*n ≤ r*r)
    (hx : x ≤ n) (hL : L ≤ 4*n) : varCost x L r ≤ 3^(r+2) := by
  have hpoly : 9*x+1 ≤ 3^r :=
    (show 9*x+1 ≤ r*r by omega).trans (var_square_le_three_pow (by omega))
  have ht := varLoss_exponent hr hs hx hL
  have h₁ : varLoss x L r ≤ 3^r := by
    unfold varLoss
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : (varLoss x L r)^2 ≤ 3^r := by
    unfold varLoss
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  unfold varCost
  rw [pow_add, show 3^2 = (9:ℕ) by decide]
  omega

theorem varAbsorb (hr : 100 ≤ r) (hn : 1000*r ≤ n) (hs : 200*n ≤ r*r)
    (hx : x ≤ n) (hv : v ≤ n) (hL : L ≤ 4*n) :
    varCost x L r * 4^(20*v/r) ≤ 3^(2*r) := by
  have ht : 4*(20*v/r) ≤ r := by
    apply (Nat.mul_le_mul_right_iff (show 0 < r by omega)).mp
    rw [mul_assoc]
    have hu := Nat.div_mul_le_self (20*v) r
    omega
  have hu := Nat.pow_le_pow_left (by decide : 4 ≤ (3:ℕ)^2) (20*v/r)
  refine (Nat.mul_le_mul (varCost_bound hr hn hs hx hL) hu).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem varAbsorb_real (hr : 100 ≤ r) (hn : 1000*r ≤ n) (hs : 200*n ≤ r*r)
    (hx : x ≤ n) (hv : v ≤ n) (hL : L ≤ 4*n) :
    (varCost x L r : ℝ) * 4^(20*v/r) ≤ (3:ℝ)^(2*r) := by
  exact_mod_cast varAbsorb hr hn hs hx hv hL

theorem varSingle_absorb (hr : 100 ≤ r) (hs : 200*n ≤ r*r) (hx : x ≤ n) (he : e ≤ n) :
    2^(10*(3*x+e)/r) ≤ 3^r := by
  have ht := varLoss_exponent hr hs hx (show e ≤ 4*n by omega)
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem varSingle_absorb_real (hr : 100 ≤ r) (hs : 200*n ≤ r*r) (hx : x ≤ n) (he : e ≤ n) :
    (2:ℝ)^(10*(3*x+e)/r) ≤ (3:ℝ)^r := by
  exact_mod_cast varSingle_absorb hr hs hx he

end Chowla02

/- VarSave -/
namespace Chowla02
open Finset

variable {n d e r k l w u q v b x y g h L D : ℕ}

theorem varLayer_save (H : VarBudget r v b x y g h L D)
    (hr : 100 ≤ r) (hn : 1000*r ≤ n) (hs : 200*n ≤ r*r)
    (hx : x ≤ n) (hv : v ≤ n) (hL : L ≤ 4*n) (hy : 0 < y)
    (T : Finset VarTerm) (F : VarTerm → ℂ)
    (hf : ∀ z ∈ T, F z ≠ 0 → z ∈ varLayer r v x y g h L D ∧
      ‖F z‖ * 3^(4*v) ≤ (4:ℝ)^(20*v/r) * 3^(2*g+h)) :
    ‖∑ z ∈ T, F z‖ * 3^(6*r) ≤ (3:ℝ)^(2*v+2*b) := by
  have h₁ := varLayer_sum H (by omega) hy T F hf
  have h₂ := varAbsorb_real hr hn hs hx hv hL
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^(2*r))
  rw [mul_assoc, ← pow_add, show 6*r+2*r = 8*r by omega, mul_comm (_ ^ (2*v+2*b))]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem varSingle_save (H : VarBudget r v b x 0 g h L D)
    (hr : 100 ≤ r) (hs : 200*n ≤ r*r) (hx : x ≤ n)
    {E : R3} (hE : E ≠ 0) (he : E.natDegree ≤ n) {A : Finset R3}
    (hA : ∀ Y ∈ A, bandEligible r Y) (f : R3 × R3 → ℂ)
    (hsupp : ∀ p ∈ basisBox x ×ˢ A, f p ≠ 0 → p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E)
    (hf : ∀ p ∈ basisBox x ×ˢ A, ‖f p‖ ≤ 1) :
    ‖∑ p ∈ basisBox x ×ˢ A, f p‖ * 3^(3*r) ≤ (3:ℝ)^(v+b) := by
  have h₁ := varSingle_sum H hE (by omega) hA f hsupp hf
  have h₂ := varSingle_absorb_real hr hs hx he
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^r)
  rw [mul_assoc, ← pow_add, show 3*r+r = 4*r by omega]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem Window.varSizes (H : Window n d e r) (l u g q k : ℕ) :
    1000*r ≤ n ∧ Window.coeffLen n d e r k l u ≤ n ∧
    Window.wideV d e r-u ≤ n ∧ Window.wideFreq n d e r k q u g l ≤ 4*n := by
  have := H.budget
  unfold Window.wideFreq Window.coeffLen Window.wideLen Window.wideA Window.wideV
    Window.a Window.v Window.s Window.Δ
  omega

end Chowla02

/- VarLocal -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- A local product estimate and the necessary supporting congruences.
The two character coordinates may still be expressed before a common
unit change. The affine translation is allowed inside the majorization. -/
structure VarLocal (r v x y g h L D : ℕ) (z : VarTerm) (C : ℂ)
    (I J : Finset R3) (R : R3) (ξ ζ : R3) (F : R3 → ℂ) : Prop where
  ht : z.1.1.1 ∈ basisBox x ×ˢ basisBox y
  ht' : z.1.2.1 ∈ basisBox x ×ˢ basisBox y
  hf : z.2 ∈ basisBox L ×ˢ basisBox D
  hY : z.1.1.2 = ∏ P ∈ I, P
  hY' : z.1.2.2 = ∏ P ∈ J, P
  hi : (∏ P ∈ I, P).natDegree = v
  hj : (∏ P ∈ J, P).natDegree = v
  hg : (∏ P ∈ I ∩ J, P).natDegree = g
  hm : (varSharedM I J z.1.1.1 z.1.2.1).natDegree = h
  hp : ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree
  hr : IsCoprime (∏ P ∈ I ∪ J, P) R
  he : z.2 = (jetUnit (∏ P ∈ I ∪ J, P) R ξ, jetUnit (∏ P ∈ I ∪ J, P) R ζ)
  hdet : ∀ P ∈ I ∩ J, F P ≠ 0 → P ∣ cancelDet z.1.1.1 z.1.2.1
  h₁ : ∀ P ∈ I, F P ≠ 0 → P ∣ freqCross ξ ζ z.1.1.1
  h₂ : ∀ P ∈ J, F P ≠ 0 → P ∣ freqCross ξ ζ z.1.2.1
  hmajor : ‖C‖ ≤ ‖∏ P ∈ I ∪ J, F P‖
  hnorm : ∀ P ∈ I ∪ J, ‖F P‖ * (3 : ℝ)^(2 * P.natDegree) ≤
    4 * (if P ∈ varSharedPrimes I J z.1.1.1 z.1.2.1 then (3 : ℝ)^P.natDegree else 1)

variable {n d e r k l w q u v x y b g h L D : ℕ}

theorem VarLocal.bound {z : VarTerm} {C : ℂ} {I J : Finset R3} {R ξ ζ : R3} {F : R3 → ℂ}
    (H : VarLocal r v x y g h L D z C I J R ξ ζ F) (hr : 0 < r) (hz : C ≠ 0) :
    z ∈ varLayer r v x y g h L D ∧
      ‖C‖ * 3^(4*v) ≤ (4:ℝ)^(20*v/r) * 3^(2*g+h) := by
  have hn : ∏ P ∈ I ∪ J, F P ≠ 0 :=
    norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le H.hmajor)
  have hp := prod_ne_zero_iff.mp hn
  have hI : I ⊆ I ∪ J := subset_union_left
  have hJ : J ⊆ I ∪ J := subset_union_right
  have hG : I ∩ J ⊆ I ∪ J := inter_subset_left.trans hI
  have hc := varShared _ _ H.hp H.hi H.hj (fun P hP => H.hdet P hP (hp P (hG hP)))
  have hu (U : Finset R3) (hU : U ⊆ I ∪ J) (t : R3 × R3)
      (ht : ∀ P ∈ U, F P ≠ 0 → P ∣ freqCross ξ ζ t) :
      (∏ P ∈ U, P) ∣ freqCross z.2.1 z.2.2 t := by
    rw [H.he]
    exact (jetUnit_dvd H.hr (prod_dvd_prod_of_subset U _ _ hU) t.1 t.2 ξ ζ).mpr
      (varShared_prod_dvd (fun P hP => ⟨(H.hp P (hU hP)).1,(H.hp P (hU hP)).2.1⟩)
        (fun P hP => ht P hP (hp P (hU hP))))
  rw [← H.hg, ← H.hm]
  constructor
  · have he : z = (((z.1.1.1,∏ P ∈ I, P),(z.1.2.1,∏ P ∈ J, P)),z.2) := by
      rw [← H.hY, ← H.hY']
    rw [he]
    exact (varLayer_mem H.ht H.ht' (mem_filter.mpr hc.hY) (mem_filter.mpr hc.hY')
      H.hf (mem_filter.mpr hc.hG) hc.hA hc.ea hc.hA' hc.ea' hc.hM rfl hc.hc hc.eY hc.eY'
      hc.hdet hc.h₁ hc.h₂ (hu _ hI _ H.h₁) (hu _ hJ _ H.h₂))
  · have he : varSharedPrimes I J z.1.1.1 z.1.2.1 ⊆ I ∪ J :=
      (filter_subset _ _).trans hG
    exact (mul_le_mul_of_nonneg_right H.hmajor (by positivity)).trans
      (varProduct he (fun P hP => ⟨(H.hp P hP).1,(H.hp P hP).2.2⟩)
        hr (varShared_union_degree H.hp H.hi H.hj) hc.hg rfl F H.hnorm)

open Window

/-- Uniform estimate for a paired Fourier layer subject to the local inputs. -/
theorem varLocal_window (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hg : g ≤ wideV d e r-u) (hh : h ≤ g)
    (hy : 0 < coeffLen n d e r k w u)
    (T : Finset VarTerm) (F : VarTerm → ℂ)
    (hf : ∀ z ∈ T, F z ≠ 0 → ∃ I J R ξ ζ f,
      VarLocal r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        g h (wideFreq n d e r k q u g l) (wideFreq n d e r k q u g w) z (F z) I J R ξ ζ f) :
    ‖∑ z ∈ T, F z‖ * 3^(6*r) ≤ (3:ℝ)^(2*(wideV d e r-u)+2*((w-l+2)/3)) := by
  have hB := VarBudget.of_window H he hr hk hq hw hl hu hg hh
  obtain ⟨hn,hx,hv,hL⟩ := H.varSizes l u g q k
  apply varLayer_save hB hr hn hs hx hv hL hy
  intro z hz hz'
  obtain ⟨_,_,_,_,_,_,h⟩ := hf z hz hz'
  exact h.bound (by omega) hz'

end Chowla02

/- VarTotal -/
namespace Chowla02
open Window Finset
open scoped Classical

variable {n d e r k l w q u v : ℕ}

noncomputable def varIndices (v : ℕ) : Finset (ℕ × ℕ) :=
  ((range (v+1)) ×ˢ (range (v+1))).filter fun p => p.2 ≤ p.1

theorem varIndices_mem {p : ℕ × ℕ} :
    p ∈ varIndices v ↔ p.1 ≤ v ∧ p.2 ≤ p.1 := by
  simp only [varIndices, mem_filter, mem_product, mem_range]
  omega

theorem varIndices_card (hr : 100 ≤ r) (hs : 200*n ≤ r*r) (hv : v ≤ n) :
    (varIndices v).card ≤ 3^r := by
  have hk : 2 ≤ r/2 := by omega
  have hl : v+1 ≤ r/2*(r/2) := by
    have hh : r ≤ 3*(r/2) := by omega
    nlinarith [Nat.mul_le_mul hh hh]
  have hu := hl.trans (var_square_le_three_pow hk)
  unfold varIndices
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_range]
  refine (Nat.mul_le_mul hu hu).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A finite partition by the degree of the shared product and its
cancelling part. Zero terms may be placed into any layer. -/
theorem varPartition {α : Type*} (hr : 100 ≤ r) (hs : 200*n ≤ r*r) (hv : v ≤ n)
    (T : Finset α) (F : α → ℂ) (B : ℝ) (hb : 0 ≤ B)
    (P : α → ℕ × ℕ → Prop)
    (hc : ∀ z ∈ T, F z ≠ 0 → ∃ p ∈ varIndices v, P z p)
    (hh : ∀ p ∈ varIndices v, ∀ U : Finset α, U ⊆ T →
      (∀ z ∈ U, F z ≠ 0 → P z p) → ‖∑ z ∈ U, F z‖ * 3^(6*r) ≤ B) :
    ‖∑ z ∈ T, F z‖ * 3^(5*r) ≤ B := by
  have hx (z : α) : ∃ p ∈ varIndices v, z ∈ T → F z ≠ 0 → P z p := by
    by_cases h : z ∈ T ∧ F z ≠ 0
    · obtain ⟨p,hp,he⟩ := hc z h.1 h.2
      exact ⟨p,hp,fun _ _ => he⟩
    exact ⟨(0,0),varIndices_mem.mpr ⟨Nat.zero_le _,le_rfl⟩,fun hz hf => (h ⟨hz,hf⟩).elim⟩
  let i (z : α) := Classical.choose (hx z)
  have hi (z : α) : i z ∈ varIndices v ∧ (z ∈ T → F z ≠ 0 → P z (i z)) :=
    Classical.choose_spec (hx z)
  let U (p : ℕ × ℕ) := T.filter fun z => i z = p
  have hu (p : ℕ × ℕ) (hp : p ∈ varIndices v) :
      ‖∑ z ∈ U p, F z‖ * 3^(6*r) ≤ B := by
    apply hh p hp _ (filter_subset _ _)
    intro z hz hf
    obtain ⟨ht,he⟩ := mem_filter.mp hz
    rw [← he]
    exact (hi z).2 ht hf
  have he : ∀ z ∈ T, i z ∈ varIndices v := fun z _ => (hi z).1
  rw [← sum_fiberwise_of_maps_to he F]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^r)
  rw [mul_assoc, ← pow_add, show 5*r+r = 6*r by omega]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hu).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm B]
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast varIndices_card hr hs hv

/-- Sum over all degrees of the common part and of the cancelling part. -/
theorem varLocal_total (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    (T : Finset VarTerm) (F : VarTerm → ℂ)
    (hf : ∀ z ∈ T, F z ≠ 0 → ∃ g h I J R ξ ζ f,
      VarLocal r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        g h (wideFreq n d e r k q u g l) (wideFreq n d e r k q u g w) z (F z) I J R ξ ζ f) :
    ‖∑ z ∈ T, F z‖ * 3^(5*r) ≤ (3:ℝ)^(2*(wideV d e r-u)+2*((w-l+2)/3)) := by
  let P (z : VarTerm) (p : ℕ × ℕ) := ∃ I J R ξ ζ f,
    VarLocal r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
      p.1 p.2 (wideFreq n d e r k q u p.1 l) (wideFreq n d e r k q u p.1 w) z (F z) I J R ξ ζ f
  apply varPartition hr hs (H.varSizes l u 0 q k).2.2.1 T F _ (by positivity) P
  · intro z hz hne
    obtain ⟨g,h,I,J,R,ξ,ζ,f,H'⟩ := hf z hz hne
    refine ⟨(g,h),varIndices_mem.mpr ?_,I,J,R,ξ,ζ,f,H'⟩
    have hn : ∏ P ∈ I ∪ J, f P ≠ 0 :=
      norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_le H'.hmajor)
    have hG : I ∩ J ⊆ I ∪ J := inter_subset_left.trans subset_union_left
    have hc := varShared _ _ H'.hp H'.hi H'.hj
      (fun P hP => H'.hdet P hP (prod_ne_zero_iff.mp hn P (hG hP)))
    simp only [← H'.hg, ← H'.hm]
    exact ⟨hc.hg,hc.hm⟩
  · intro p hp U _ hu'
    obtain ⟨hg,hh⟩ := varIndices_mem.mp hp
    exact varLocal_window H he hr hk hq hs hw hl hu hg hh hy U F hu'

end Chowla02

/- VarColumns -/
namespace Chowla02
open Polynomial Finset

variable {R : R3} {S : Finset R3} {l k b : ℕ}

/-- A uniform bound for the mean of the squared norm on each affine
column box also bounds the mean over all columns. -/
theorem varColumns_energy (hR : R ≠ 0) (δ : ℕ) (g : R3 × R3 → ℂ) (C : ℝ)
    (hf : ∀ (x : V3 (l+1)) (y : V3 (k+1)),
      (∑ a ∈ boundFiber R (l+1) δ x.val, ∑ b' ∈ boundFiber R (k+1) δ y.val,
        ‖g (a,b')‖^2) ≤ (3:ℝ)^((l+1-δ-R.natDegree)+(k+1-δ-R.natDegree))*C) :
    (∑ t ∈ columnBox l k, ‖g t‖^2) ≤ (3:ℝ)^(l+k+2)*C := by
  let _ := boxFintype (l+1)
  let _ := boxFintype (k+1)
  let _ := boxFintype (l+1-δ-R.natDegree)
  let _ := boxFintype (k+1-δ-R.natDegree)
  let G : R3 → R3 → ℂ := fun a b' => ((‖g (a,b')‖^2 : ℝ) : ℂ)
  have hnorm (I J : Finset R3) :
      ‖∑ a ∈ I, ∑ b' ∈ J, G a b'‖ = ∑ a ∈ I, ∑ b' ∈ J, ‖g (a,b')‖^2 := by
    simp only [G, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hh := bound_average_columns hR (l+1) (k+1) δ G C
    (fun x y => by rw [hnorm]; exact hf x y)
  rw [columnBox, sum_product, ← hnorm, show l+k+2 = l+1+(k+1) by omega]
  simp_rw [basisBox_sum]
  exact hh

/-- Transfer the column estimate back through the Wronskian fibres. -/
theorem varColumns (hb : 3*b ≤ k-l+2)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k)
    (f : R3 → ℂ) (g : R3 × R3 → ℂ)
    (hw : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = k → f Z = g t)
    (hR : R ≠ 0) (δ : ℕ) (C : ℝ)
    (hf : ∀ (x : V3 (l+1)) (y : V3 (k+1)),
      (∑ a ∈ boundFiber R (l+1) δ x.val, ∑ b' ∈ boundFiber R (k+1) δ y.val,
        ‖g (a,b')‖^2) ≤ (3:ℝ)^((l+1-δ-R.natDegree)+(k+1-δ-R.natDegree))*C) :
    (3:ℝ)^(2*b) * ‖∑ Z ∈ S, f Z‖^2 ≤ (3:ℝ)^(2*(l+k+2))*C := by
  refine (basisCopies_cauchy hb hS f g hw).trans ?_
  rw [two_mul, pow_add (3:ℝ) (l+k+2) (l+k+2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (varColumns_energy hR δ g C hf)
    (by positivity : (0:ℝ) ≤ 3^(l+k+2))

end Chowla02

/- VarLift -/
namespace Chowla02
open Window Finset

variable {n d e r k l w q u b v a : ℕ}

/-- Recover the unnormalized first moment from the square sum on the
column box. Three extra degrees come from the ambient column count. -/
theorem varLift_square {s : ℝ} (hr : 6 ≤ r) (hw : l+w = a+1)
    (h : (3:ℝ)^(2*b) * s^2 ≤ 3^(2*(l+w+2)) * (3^(2*v+2*b) / 3^(5*r))) :
    s * 3^(2*r) ≤ 3^(a+v) := by
  have he : (s * 3^(2*r))^2 ≤ (3^(a+v))^2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^(2*b))
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact le_of_sq_le_sq he (by positivity)

/-- S is one reduced height layer. A single extension G is required only
on its exact-height bases. For every pair of nonempty affine fibres we
assume a Fourier expansion controlled termwise by the local estimates. -/
theorem varLift_witness (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    {S : Finset R3}
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : R3 → ℂ) (G : R3 × R3 → ℂ)
    (hext : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = w → f Z = G t)
    {R : R3} (hR : R ≠ 0) (δ : ℕ)
    (hrep : ∀ (X : V3 (l+1)) (Y : V3 (w+1)), ∃ (T : Finset VarTerm) (F : VarTerm → ℂ),
      (∑ E ∈ boundFiber R (l+1) δ X.val, ∑ K ∈ boundFiber R (w+1) δ Y.val, ‖G (E,K)‖^2) ≤
        (3:ℝ)^((l+1-δ-R.natDegree)+(w+1-δ-R.natDegree)) * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, F z ≠ 0 → ∃ g h I J R' ξ ζ f',
        VarLocal r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
          g h (wideFreq n d e r k q u g l) (wideFreq n d e r k q u g w) z (F z) I J R' ξ ζ f') :
    ‖∑ Z ∈ S, f Z‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-u)) := by
  apply varLift_square (b := (w-l+2)/3) (by omega) hw
  apply varColumns (by omega) hS f G hext hR δ
  intro X Y
  obtain ⟨T,F,hb,hf⟩ := hrep X Y
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (le_div_iff₀ (by positivity)).mpr
    (varLocal_total H he hr hk hq hs hw hl hu hy T F hf)

end Chowla02

/- VarSingleLift -/
namespace Chowla02
open Window Finset

variable {n d e r k l w q u : ℕ}

/-- Short coefficient box of length zero. It suffices to give one
representation for each actual base with nonzero determinant. -/
theorem varSingle_witness (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : coeffLen n d e r k w u = 0)
    {S : Finset R3}
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : R3 → ℂ)
    (hrep : ∀ Z ∈ S, ∀ E K : R3, W E K = Z → E.natDegree = l → K.natDegree = w →
      ∃ (A : Finset R3) (φ : R3 × R3 → ℂ),
      (∀ Y ∈ A, bandEligible r Y) ∧
      (∀ p ∈ basisBox (coeffLen n d e r k l u) ×ˢ A, φ p ≠ 0 → p.1 ≠ 0 ∧ p.2 ∣ p.1^3*E) ∧
      (∀ p ∈ basisBox (coeffLen n d e r k l u) ×ˢ A, ‖φ p‖ ≤ 1) ∧
      ‖f Z‖ ≤ ‖∑ p ∈ basisBox (coeffLen n d e r k l u) ×ˢ A, φ p‖) :
    ‖∑ Z ∈ S, f Z‖ * 3^(2*r) ≤ (3:ℝ)^(wideA n d e r+(wideV d e r-u)) := by
  let b := (w-l+2)/3
  let v := wideV d e r-u
  have hb : 3*b ≤ w-l+2 := by unfold b; omega
  have hB := VarBudget.of_window H he hr hk hq hw hl hu (Nat.zero_le _) (Nat.zero_le _)
  rw [hy] at hB
  have ha : wideA n d e r+1 ≤ n := by
    have := H.budget
    unfold wideA a Window.v s
    have hr' := H.pos
    omega
  have hi (Z : R3) (hz : Z ∈ S) : ‖f Z‖ * 3^(3*r) ≤ (3:ℝ)^(v+b) := by
    obtain ⟨hne,E,K,he',de,dk⟩ := hS Z hz
    have hE : E ≠ 0 := by
      rintro rfl
      exact hne (by rw [← he']; simp [W])
    obtain ⟨A,φ,hA,hu',hφ,hf⟩ := hrep Z hz E K he' de dk
    have hx := (H.varSizes l u 0 q k).2.1
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans
      (varSingle_save hB hr hs hx hE (by omega) hA φ hu' hφ)
  have hsum : ‖∑ Z ∈ S, f Z‖ * 3^(3*r) ≤ (S.card:ℝ) * 3^(v+b) := by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hi
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^(b+r))
  rw [mul_assoc, ← pow_add, show 2*r+(b+r) = 3*r+b by omega, pow_add _ (3*r), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
  rw [mul_comm _ ((3:ℝ)^b), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (basisCopies_mass hb hS) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold v; omega)

end Chowla02

/- VarFrequency -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {B R A ξ : R3} {m : ℕ}

/-- Canonical frequencies whose phase is constant on the whole affine box. -/
noncomputable def varFrequency (B R A : R3) (m : ℕ) : Finset R3 :=
  (basisBox (2*B.natDegree)).filter fun ξ =>
    ∀ x : V3 m, res3 (B^2) (ξ*(A+R*x.val)) = res3 (B^2) (ξ*A)

theorem varFrequency_mem (hB : B.Monic) :
    ξ ∈ varFrequency B R A m ↔ ξ ∈ basisBox (2*B.natDegree) ∧
      jetUnit B R ξ ∈ basisBox (2*B.natDegree-m) := by
  rw [varFrequency, mem_filter, jetUnit_short hB, basisBox_mem (2*B.natDegree-m)]
  by_cases hz : jetUnit B R ξ = 0
  · simp [hz]
  rw [or_iff_right hz, ← natDegree_lt_iff_degree_lt hz]
  exact and_congr_right fun _ => by omega

private theorem varFrequency_full (hB : B.Monic) :
    ξ ∈ basisBox (2*B.natDegree) ↔ ξ ∈ V3 (B^2).natDegree := by
  rw [basisBox_mem, mem_degreeLT, hB.natDegree_pow]

/-- Pulling the frequencies back along the unit multiplier identifies
them with the full short box, including when this box is a singleton. -/
theorem varFrequency_bijOn (hB : B.Monic) (hc : IsCoprime B R) (A : R3) (m : ℕ) :
    Set.BijOn (jetUnit B R) ↑(varFrequency B R A m) ↑(basisBox (2*B.natDegree-m)) := by
  refine ⟨fun _ hx => ((varFrequency_mem hB).mp hx).2, ?_, ?_⟩
  · intro ξ hξ ζ hζ he
    have hx : ξ ∈ V3 (B^2).natDegree :=
      (varFrequency_full hB).mp ((varFrequency_mem hB).mp hξ).1
    have hy : ζ ∈ V3 (B^2).natDegree :=
      (varFrequency_full hB).mp ((varFrequency_mem hB).mp hζ).1
    have hh : (⟨ξ,hx⟩ : V3 (B^2).natDegree) = ⟨ζ,hy⟩ :=
      (jetUnit_bijective hB hc).1 (Subtype.ext he)
    exact congrArg Subtype.val hh
  · intro η hη
    have hm : η ∈ V3 (B^2).natDegree := by
      apply (varFrequency_full hB).mp
      exact (basisBox_mem _ _).mpr (((basisBox_mem _ _).mp hη).trans_le
        (Nat.cast_le.mpr (Nat.sub_le _ _)))
    obtain ⟨x, hx⟩ := (jetUnit_bijective hB hc).2 ⟨η,hm⟩
    have he : jetUnit B R x.val = η := congrArg Subtype.val hx
    exact ⟨x.val, (varFrequency_mem hB).mpr
      ⟨(varFrequency_full hB).mpr x.property, by rw [he]; exact hη⟩, he⟩

theorem varFrequency_sum {E : Type*} [AddCommMonoid E] (hB : B.Monic) (hc : IsCoprime B R)
    (A : R3) (m : ℕ) (f : R3 → E) :
    ∑ ξ ∈ varFrequency B R A m, f (jetUnit B R ξ) =
      ∑ ξ ∈ basisBox (2*B.natDegree-m), f ξ := by
  have h := varFrequency_bijOn hB hc A m
  exact sum_bij (fun ξ _ => jetUnit B R ξ) (fun _ hx => h.1 hx)
    (fun _ hx _ hy he => h.2.1 hx hy he) (fun _ hy => by
      obtain ⟨a,ha,he⟩ := h.2.2 hy
      exact ⟨a,ha,he⟩) (fun _ _ => rfl)

theorem varFrequency_card (hB : B.Monic) (hc : IsCoprime B R) (A : R3) (m : ℕ) :
    (varFrequency B R A m).card = 3^(2*B.natDegree-m) := by
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, basisBox_card] using
    varFrequency_sum hB hc A m (fun _ => (1 : ℕ))

end Chowla02

/- VarOrthogonal -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {B : R3}

private theorem varFrequency_test {ξ : R3} (hξ : ξ ∈ basisBox (2*B.natDegree))
    (R A : R3) (m : ℕ) :
    ξ ∈ varFrequency B R A m ↔
      ∀ x : V3 m, res3 (B^2) (ξ*(A+R*x.val)) = res3 (B^2) (ξ*A) := by
  rw [varFrequency, mem_filter, and_iff_right hξ]

/-- Orthogonality on an affine box, with the constant phase retained. -/
theorem varOrthogonal (hB : B.Monic) (R A : R3) (m : ℕ) [Fintype (V3 m)]
    {ξ : R3} (hξ : ξ ∈ basisBox (2*B.natDegree)) :
    (∑ x : V3 m, ZMod.stdAddChar (res3 (B^2) (ξ*(A+R*x.val)))) =
      if ξ ∈ varFrequency B R A m then
        (3 : ℂ)^m * ZMod.stdAddChar (res3 (B^2) (ξ*A)) else 0 := by
  let ψ : AddChar (V3 m) ℂ :=
    { toFun := fun x => ZMod.stdAddChar (res3 (B^2) (jetUnit B R ξ * x.val))
      map_zero_eq_one' := by simp [res3_zero]
      map_add_eq_mul' := by
        intro x y
        rw [Submodule.coe_add, mul_add, res3_add, AddChar.map_add_eq_mul] }
  have he (x : V3 m) :
      ZMod.stdAddChar (res3 (B^2) (ξ*(A+R*x.val))) =
        ZMod.stdAddChar (res3 (B^2) (ξ*A)) * ψ x := by
    rw [jetUnit_affine hB, AddChar.map_add_eq_mul]
    rfl
  have hn : ψ = 0 ↔ ξ ∈ varFrequency B R A m := by
    rw [varFrequency_test hξ]
    constructor
    · intro hz x
      apply ZMod.injective_stdAddChar
      rw [he, hz, AddChar.zero_apply, mul_one]
    · intro ht
      apply DFunLike.ext
      intro x
      have hx := ht x
      rw [jetUnit_affine hB, add_eq_left] at hx
      change ZMod.stdAddChar (res3 (B^2) (jetUnit B R ξ * x.val)) = _
      rw [hx, AddChar.map_zero_eq_one, AddChar.zero_apply]
  simp_rw [he, ← mul_sum, AddChar.sum_eq_ite, hn, degreeLT_card_three]
  rw [mul_ite, mul_zero, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

end Chowla02

/- VarInverse -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {B : R3} [Fintype (V3 (B^2).natDegree)]

/-- The negative sign compensates for the positive character in coeffHat. -/
noncomputable def varHat (hB : B.Monic) (f : RP (B^2) (B^2) → ℂ) (ξ ζ : R3) : ℂ :=
  coeffHat f (-(resChar (B^2) (B^2) (residue3 (hB.pow 2) ξ,residue3 (hB.pow 2) ζ)))

theorem varInverse (hB : B.Monic) (f : RP (B^2) (B^2) → ℂ) (U V : R3) :
    f (residue3 (hB.pow 2) U,residue3 (hB.pow 2) V) =
      ∑ ξ ∈ basisBox (2*B.natDegree), ∑ ζ ∈ basisBox (2*B.natDegree),
        ZMod.stdAddChar (res3 (B^2) (ξ*U)) * ZMod.stdAddChar (res3 (B^2) (ζ*V)) *
          varHat hB f ξ ζ := by
  let e := Equiv.ofBijective _ (resChar_bijective (hB.pow 2) (hB.pow 2))
  have hrem (t : V3 (B^2).natDegree) : residue3 (hB.pow 2) t.val = t := by
    apply Subtype.ext
    change t.val %ₘ (B^2) = t.val
    apply (modByMonic_eq_self_iff (hB.pow 2)).mpr
    rw [degree_eq_natDegree (hB.pow 2).ne_zero]
    exact mem_degreeLT.mp t.property
  rw [coeffHat_inverse f (residue3 (hB.pow 2) U,residue3 (hB.pow 2) V),
    ← Equiv.sum_comp e, Fintype.sum_prod_type, ← hB.natDegree_pow 2]
  simp_rw [basisBox_sum]
  refine sum_congr rfl fun ξ _ => sum_congr rfl fun ζ _ => ?_
  simp only [e, Equiv.ofBijective_apply, resChar_apply, AddChar.map_add_eq_mul, varHat, hrem]

end Chowla02

/- VarReindex -/
namespace Chowla02
open Polynomial Finset

variable {B R U ξ : R3}

/-- An inverse modulo B² acts as a true inverse on the canonical box. -/
theorem varReindex_inverse (hB : B.Monic) (hU : B^2 ∣ U*R - 1)
    (hξ : ξ ∈ basisBox (2*B.natDegree)) : jetUnit B U (jetUnit B R ξ) = ξ := by
  have hsmall : ξ.degree < (B^2).degree := by
    rw [degree_eq_natDegree (hB.pow 2).ne_zero, hB.natDegree_pow]
    exact (basisBox_mem _ _).mp hξ
  have hd : B^2 ∣ U * jetUnit B R ξ - ξ := by
    have he := dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub (R*ξ) (B^2)) U)
      (dvd_mul_of_dvd_left hU ξ)
    convert he using 1
    unfold jetUnit
    ring
  exact (modByMonic_eq_of_dvd_sub (hB.pow 2) hd).trans
    ((modByMonic_eq_self_iff (hB.pow 2)).mpr hsmall)

/-- The same inverse reindexes every affine offset and every length. -/
theorem varReindex_sum {E : Type*} [AddCommMonoid E] (hB : B.Monic)
    (hc : IsCoprime B R) (hU : B^2 ∣ U*R - 1) (A : R3) (m : ℕ) (f : R3 → E) :
    ∑ ξ ∈ varFrequency B R A m, f ξ =
      ∑ ξ ∈ basisBox (2*B.natDegree-m), f (jetUnit B U ξ) := by
  rw [← varFrequency_sum hB hc A m (fun ξ => f (jetUnit B U ξ))]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [varReindex_inverse hB hU ((varFrequency_mem hB).mp hξ).1]

/-- Fix one inverse before summing over offsets. Pulling the short-box
frequencies back and applying R again recovers the original representatives. -/
theorem varReindex (hB : B.Monic) (hc : IsCoprime B R) :
    ∃ U : R3, (B^2 ∣ U*R - 1) ∧
      (∀ (A : R3) (m : ℕ) (f : R3 → ℂ), ∑ ξ ∈ varFrequency B R A m, f ξ =
        ∑ ξ ∈ basisBox (2*B.natDegree-m), f (jetUnit B U ξ)) ∧
      (∀ ξ ∈ basisBox (2*B.natDegree), jetUnit B R (jetUnit B U ξ) = ξ) := by
  obtain ⟨k, U, hk⟩ := (show IsCoprime (B^2) R from hc.pow_left)
  have hU : B^2 ∣ U*R - 1 := by
    refine ⟨-k, ?_⟩
    rw [← hk]
    ring
  refine ⟨U, hU, varReindex_sum hB hc hU, ?_⟩
  rw [mul_comm U R] at hU
  exact fun _ hξ => varReindex_inverse hB hU hξ

end Chowla02

/- VarFour -/
namespace Chowla02
open Finset
open scoped Classical

theorem varPoisson_four {X Y : Type*} [Fintype X] [Fintype Y] (S : Finset R3)
    (U : R3 → X → ℂ) (V : R3 → Y → ℂ) (W : R3 → R3 → ℂ) :
    (∑ x : X, ∑ y : Y, ∑ ξ ∈ S, ∑ ζ ∈ S, U ξ x * V ζ y * W ξ ζ) =
      ∑ ξ ∈ S, ∑ ζ ∈ S, (∑ x : X, U ξ x) * (∑ y : Y, V ζ y) * W ξ ζ := by
  have he :
      (∑ p ∈ univ ×ˢ univ, ∑ f ∈ S ×ˢ S, U f.1 p.1 * V f.2 p.2 * W f.1 f.2) =
       ∑ f ∈ S ×ˢ S, ∑ p ∈ univ ×ˢ univ, U f.1 p.1 * V f.2 p.2 * W f.1 f.2 :=
    sum_comm
  simp only [sum_product] at he
  rw [he]
  refine sum_congr rfl fun ξ _ => sum_congr rfl fun ζ _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, sum_mul]

theorem varPoisson_filter (S : Finset R3) (P Q : R3 → Prop)
    [DecidablePred P] [DecidablePred Q] (U V : R3 → ℂ) (W : R3 → R3 → ℂ)
    (m n : ℕ) :
    (∑ ξ ∈ S, ∑ ζ ∈ S,
      (if P ξ then (3:ℂ)^m * U ξ else 0) *
      (if Q ζ then (3:ℂ)^n * V ζ else 0) * W ξ ζ) =
      (3:ℂ)^(m+n) *
        ∑ ξ ∈ S.filter P, ∑ ζ ∈ S.filter Q, U ξ * V ζ * W ξ ζ := by
  rw [pow_add, mul_sum, sum_filter]
  refine sum_congr rfl fun ξ _ => ?_
  by_cases hξ : P ξ
  · rw [ite_eq_left hξ, ite_eq_left hξ, mul_sum, sum_filter]
    refine sum_congr rfl fun ζ _ => ?_
    by_cases hζ : Q ζ <;> simp only [hζ, ite_true, ite_false] <;> ring
  · simp [hξ]

end Chowla02

/- VarPoisson -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {B R : R3} [Fintype (V3 (B^2).natDegree)]

noncomputable def varTranslate (hB : B.Monic) (f : RP (B^2) (B^2) → ℂ)
    (A C ξ ζ : R3) : ℂ :=
  ZMod.stdAddChar (res3 (B^2) (ξ*A)) * ZMod.stdAddChar (res3 (B^2) (ζ*C)) *
    varHat hB f ξ ζ

theorem varTranslate_norm (hB : B.Monic) (f : RP (B^2) (B^2) → ℂ)
    (A C ξ ζ : R3) : ‖varTranslate hB f A C ξ ζ‖ = ‖varHat hB f ξ ζ‖ := by
  rw [varTranslate, norm_mul, norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul, one_mul]

theorem varPoisson_full (hB : B.Monic) (R A C : R3) (m n : ℕ)
    [Fintype (V3 m)] [Fintype (V3 n)] (f : RP (B^2) (B^2) → ℂ) :
    (∑ x : V3 m, ∑ y : V3 n,
      f (residue3 (hB.pow 2) (A+R*x.val), residue3 (hB.pow 2) (C+R*y.val))) =
      (3:ℂ)^(m+n) * ∑ ξ ∈ varFrequency B R A m, ∑ ζ ∈ varFrequency B R C n,
        varTranslate hB f A C ξ ζ := by
  let S := basisBox (2*B.natDegree)
  let U (ξ : R3) (x : V3 m) := ZMod.stdAddChar (res3 (B^2) (ξ*(A+R*x.val)))
  let V (ζ : R3) (y : V3 n) := ZMod.stdAddChar (res3 (B^2) (ζ*(C+R*y.val)))
  let P (ξ : R3) := ξ ∈ varFrequency B R A m
  let Q (ζ : R3) := ζ ∈ varFrequency B R C n
  have hp : S.filter P = varFrequency B R A m := by
    ext ξ
    exact mem_filter.trans ⟨And.right, fun h => ⟨((varFrequency_mem hB).mp h).1,h⟩⟩
  have hq : S.filter Q = varFrequency B R C n := by
    ext ζ
    exact mem_filter.trans ⟨And.right, fun h => ⟨((varFrequency_mem hB).mp h).1,h⟩⟩
  simp_rw [varInverse hB f]
  rw [varPoisson_four S U V (varHat hB f), ← hp, ← hq]
  refine Eq.trans ?_ (varPoisson_filter S P Q (fun ξ => ZMod.stdAddChar (res3 (B^2) (ξ*A)))
    (fun ζ => ZMod.stdAddChar (res3 (B^2) (ζ*C))) (varHat hB f) m n)
  refine sum_congr rfl fun ξ hξ => sum_congr rfl fun ζ hζ => ?_
  unfold U V P Q
  rw [varOrthogonal hB R A m hξ, varOrthogonal hB R C n hζ]

/-- Exact two-column affine completion. The inverse U is independent
of the centres A,C. Both short coordinates use the same inverse. -/
theorem varPoisson (hB : B.Monic) (hc : IsCoprime B R)
    {U : R3} (hU : B^2 ∣ U*R-1) (A C : R3) (m n : ℕ)
    [Fintype (V3 m)] [Fintype (V3 n)] (f : RP (B^2) (B^2) → ℂ) :
    (∑ x : V3 m, ∑ y : V3 n,
      f (residue3 (hB.pow 2) (A+R*x.val), residue3 (hB.pow 2) (C+R*y.val))) =
      (3:ℂ)^(m+n) * ∑ ξ ∈ basisBox (2*B.natDegree-m), ∑ ζ ∈ basisBox (2*B.natDegree-n),
        varTranslate hB f A C (jetUnit B U ξ) (jetUnit B U ζ) := by
  rw [varPoisson_full hB, varReindex_sum hB hc hU A m]
  exact congrArg ((3:ℂ)^(m+n) * ·) (sum_congr rfl fun ξ _ =>
    varReindex_sum hB hc hU C n (varTranslate hB f A C (jetUnit B U ξ)))

end Chowla02

/- VarFiber -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {R F U E : R3} {m δ : ℕ}

/-- The residue representative U is independent of the column F used
to prescribe the top coefficients. -/
noncomputable def varFiber (R F U : R3) (m δ : ℕ) :=
  (basisBox m).filter fun G => R ∣ G-U ∧ (G-F).degree < ↑(m-δ)

theorem varFiber_center (hR : R.Monic) (hF : F ∈ V3 m)
    (h : δ+R.natDegree ≤ m) (U : R3) :
    F + (U-F) %ₘ R ∈ varFiber R F U m δ := by
  have hd : (F + (U-F) %ₘ R - F).degree < ↑(m-δ) := by
    rw [add_sub_cancel_left]
    have hm := degree_modByMonic_lt (U-F) hR
    rw [degree_eq_natDegree hR.ne_zero] at hm
    exact hm.trans_le (Nat.cast_le.mpr (by omega))
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr
    (mem_degreeLT.mp (boundFiber_mem_box hF hd)),?_,hd⟩
  rw [show F + (U-F) %ₘ R - U = (U-F) %ₘ R - (U-F) by abel]
  exact dvd_modByMonic_sub _ _

theorem varFiber_eq (hR : R ≠ 0) (he : E ∈ varFiber R F U m δ) :
    varFiber R F U m δ = boundFiber R m δ E := by
  obtain ⟨hE,hU,hF⟩ := mem_filter.mp he
  have hem : E ∈ V3 m := mem_degreeLT.mpr ((basisBox_mem _ _).mp hE)
  have hd : E-F ∈ V3 (m-δ) := mem_degreeLT.mpr hF
  ext G
  rw [varFiber, mem_filter, boundFiber_mem hR]
  constructor
  · rintro ⟨_,hu,hf⟩
    rw [show G-E = G-F-(E-F) by abel]
    refine ⟨?_, mem_degreeLT.mp ((V3 _).sub_mem (mem_degreeLT.mpr hf) hd)⟩
    rw [show G-F-(E-F) = G-U-(E-U) by abel]
    exact dvd_sub hu hU
  · rintro ⟨hu,hf⟩
    refine ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp (boundFiber_mem_box hem hf)),?_,?_⟩
    · rw [show G-U = G-E+(E-U) by abel]
      exact dvd_add hu hU
    rw [show G-F = G-E+(E-F) by abel]
    exact mem_degreeLT.mp ((V3 _).add_mem (mem_degreeLT.mpr hf) hd)

theorem varFiber_card (hR : R.Monic) (hF : F ∈ V3 m)
    (h : δ+R.natDegree ≤ m) (U : R3) :
    (varFiber R F U m δ).card = 3^(m-δ-R.natDegree) := by
  rw [varFiber_eq hR.ne_zero (varFiber_center hR hF h U), boundFiber_card hR.ne_zero]

theorem varFiber_small (hR : R ≠ 0) (h : m ≤ δ+R.natDegree) (F U : R3) :
    (varFiber R F U m δ).card ≤ 1 := by
  rcases (varFiber R F U m δ).eq_empty_or_nonempty with he | ⟨E,he⟩
  · simp [he]
  rw [varFiber_eq hR he, boundFiber_card hR, show m-δ-R.natDegree = 0 by omega, pow_zero]

end Chowla02

/- Local source credit: Chowla02, Task02Variance.lean. The proof text is included here. -/
