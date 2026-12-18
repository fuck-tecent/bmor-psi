import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseProgress
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
import Conjectures.TwinPrimes.F3ChowlaTwoGroupWitnessVarianceAndSharedPrimes
import Conjectures.Goldbach.TgfqtLong.Stepanov
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.TwinPrimes.F3ChowlaLinWanLaurentTorusAndJetFourier
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Task02Weights -/
/- BandCount -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

/-- Products indexed by subsets of a band. The empty product is allowed. -/
noncomputable def bandProducts (P : Finset R3) : Finset R3 :=
  P.powerset.image fun S => ∏ p ∈ S, p

variable {j : ℕ} {P P₁ P₂ : Finset R3} {F G : R3}

/-- The degrees of the distinct monic irreducible divisors add, even when
the band contains several different degrees. -/
theorem band_prime_card (hj : 0 < j) (hF : F ≠ 0)
    (hP : ∀ p ∈ P, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree) :
    (P.filter fun p => p ∣ F).card ≤ F.natDegree / j := by
  let T := P.filter fun p => p ∣ F
  have ht (p : R3) (hp : p ∈ T) := hP p (mem_filter.mp hp).1
  have hprod : (∏ p ∈ T, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_)
      (fun p hp => (mem_filter.mp hp).2)
    obtain ⟨hpm, hpi, _⟩ := ht p hp
    obtain ⟨hqm, hqi, _⟩ := ht q hq
    apply hpi.coprime_iff_not_dvd.mpr
    intro hd
    exact hpq (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd))
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    T.card * j = ∑ _p ∈ T, j := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ T, p.natDegree := sum_le_sum fun p hp => (ht p hp).2.2
    _ = (∏ p ∈ T, p).natDegree :=
      (natDegree_prod T (fun p => p) (fun p hp => (ht p hp).1.ne_zero)).symm
    _ ≤ F.natDegree := natDegree_le_of_dvd hprod hF

/-- Every factor selected for a product dividing F already divides F. -/
theorem bandProducts_dvd_subset (P : Finset R3) (F : R3) :
    ((bandProducts P).filter fun Z => Z ∣ F) ⊆ bandProducts (P.filter fun p => p ∣ F) := by
  intro Z hZ
  obtain ⟨hm, hd⟩ := mem_filter.mp hZ
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hm
  refine mem_image.mpr ⟨T, mem_powerset.mpr ?_, rfl⟩
  intro p hp
  exact mem_filter.mpr ⟨mem_powerset.mp hT hp, (dvd_prod_of_mem (fun q => q) hp).trans hd⟩

theorem bandProducts_dvd_card (hj : 0 < j) (hF : F ≠ 0)
    (hP : ∀ p ∈ P, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree) :
    ((bandProducts P).filter fun Z => Z ∣ F).card ≤ 2 ^ (F.natDegree / j) := by
  let T := P.filter fun p => p ∣ F
  calc
    _ ≤ (bandProducts T).card := card_le_card (bandProducts_dvd_subset P F)
    _ ≤ T.powerset.card := card_image_le
    _ = 2 ^ T.card := card_powerset T
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (band_prime_card hj hF hP)

/-- The two bands may overlap. A monic pair is determined by its two
underlying polynomials, so an arbitrary subfamily costs no multiplicity. -/
theorem band_pair_card (hj : 0 < j) (hF : F ≠ 0) (hG : G ≠ 0)
    (hP₁ : ∀ p ∈ P₁, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree)
    (hP₂ : ∀ p ∈ P₂, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree)
    (J : Finset MonicPair3)
    (hJ : ∀ z ∈ J, z.1.val ∈ bandProducts P₁ ∧ z.2.val ∈ bandProducts P₂) :
    (J.filter fun z => z.1.val ∣ F ∧ z.2.val ∣ G).card ≤
      2 ^ ((F.natDegree + G.natDegree) / j) := by
  let U := (bandProducts P₁).filter fun Z => Z ∣ F
  let V := (bandProducts P₂).filter fun Y => Y ∣ G
  calc
    _ ≤ (U ×ˢ V).card := by
      refine card_le_card_of_injOn (fun z : MonicPair3 => (z.1.val, z.2.val)) ?_ ?_
      · intro z hz
        obtain ⟨hm, h₁, h₂⟩ := mem_filter.mp hz
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(hJ z hm).1, h₁⟩,
          mem_filter.mpr ⟨(hJ z hm).2, h₂⟩⟩
      · intro z _ y _ he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    _ = U.card * V.card := card_product U V
    _ ≤ 2 ^ (F.natDegree / j) * 2 ^ (G.natDegree / j) :=
      Nat.mul_le_mul (bandProducts_dvd_card hj hF hP₁) (bandProducts_dvd_card hj hG hP₂)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) Nat.div_add_div_le_add_div

end Chowla02

/- AvoidZero -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {p M L F₁ F₂ h Z Y H : R3} {j : ℕ} {I S : Finset R3}

/-- The determinant depends on the chosen axis and shift, but not on
the free parameter of the progression. -/
theorem witness_det (p : R3) (hdet : M * F₂ - L * F₁ = h) :
    W (p * (M * L)) h =
      M ^ 2 * W (L * p) F₂ - L ^ 2 * W (M * p) F₁ := by
  rw [W_pair_det, hdet, mul_comm p (M * L)]

/-- If either Wronskian vanished, the witness for the other one
would divide the fixed determinant. -/
theorem witness_avoids_zero (hdet : M * F₂ - L * F₁ = h)
    (hz : Z ∣ W (M * p) F₁) (hy : Y ∣ W (L * p) F₂)
    (hZ : ¬ Z ∣ W (p * (M * L)) h) (hY : ¬ Y ∣ W (p * (M * L)) h) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  constructor
  · intro h₁
    apply hY
    rw [witness_det p hdet, h₁, mul_zero, sub_zero]
    exact hy.mul_left _
  · intro h₂
    apply hZ
    rw [witness_det p hdet, h₂, mul_zero]
    exact dvd_sub (dvd_zero _) (hz.mul_left _)

theorem witnessWeight_avoids_zero (hdet : M * F₂ - L * F₁ = h)
    (hZ : ¬ Z ∣ W (p * (M * L)) h) (hY : ¬ Y ∣ W (p * (M * L)) h)
    (hw : witnessWeight Z Y p (W (M * p) F₁) (W (L * p) F₂) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  unfold witnessWeight at hw
  split at hw
  · rename_i hd
    exact witness_avoids_zero hdet hd.1 hd.2 hZ hY
  · exact (hw rfl).elim

/-- A coefficient may depend on the axis. Only active pairs must avoid
the two divisibilities, so this applies directly to weighted mixtures. -/
theorem witness_sum_avoids_zero {ι : Type*} (J : Finset ι) (z y : ι → R3) (c : ι → ℂ)
    (hdet : M * F₂ - L * F₁ = h)
    (hgood : ∀ i ∈ J, c i ≠ 0 →
      (¬ z i ∣ W (p * (M * L)) h) ∧ (¬ y i ∣ W (p * (M * L)) h))
    (hw : (∑ i ∈ J, c i * witnessWeight (z i) (y i) p (W (M * p) F₁) (W (L * p) F₂)) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hz, hy⟩ := hgood i hi (left_ne_zero_of_mul hne)
  exact witnessWeight_avoids_zero hdet hz hy (right_ne_zero_of_mul hne)

theorem pairMixture_avoids_zero (J : Finset MonicPair3) (c : R3 → MonicPair3 → ℂ)
    (hdet : M * F₂ - L * F₁ = h)
    (hgood : ∀ i ∈ J, c p i ≠ 0 →
      (¬ i.1.val ∣ W (p * (M * L)) h) ∧ (¬ i.2.val ∣ W (p * (M * L)) h))
    (hw : pairMixture J c p (W (M * p) F₁) (W (L * p) F₂) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 :=
  witness_sum_avoids_zero J (fun i => i.1.val) (fun i => i.2.val) (c p) hdet hgood hw

/-- Separability gives the precise obstruction at an irreducible axis. -/
theorem axis_det_not_dvd (hp : Irreducible p) (ha : ¬ p ∣ M * L * h) :
    ¬ p ∣ W (p * (M * L)) h := by
  rw [mul_comm p (M * L), axis_dvd_W_iff_mul hp]
  exact ha

theorem axis_det_ne_zero (hp : Irreducible p) (ha : ¬ p ∣ M * L * h) :
    W (p * (M * L)) h ≠ 0 := by
  intro he
  exact axis_det_not_dvd hp ha (he.symm ▸ dvd_zero p)

theorem axis_det_degree (p M L h : R3) :
    (W (p * (M * L)) h).natDegree ≤
      p.natDegree + M.natDegree + L.natDegree + h.natDegree - 1 := by
  apply (W_natDegree_le _ _).trans
  have h₁ : (p * (M * L)).natDegree ≤ p.natDegree + (M * L).natDegree := natDegree_mul_le
  have h₂ : (M * L).natDegree ≤ M.natDegree + L.natDegree := natDegree_mul_le
  omega

/-- The prime degrees may vary within a band. The loss from requiring
coprimality is at most deg H / j, by the distinct-prime count. -/
theorem prime_band_loss (hj : 0 < j) (hH : H ≠ 0)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ j ≤ q.natDegree) :
    I.card ≤ (I.filter fun q => IsCoprime q H).card + H.natDegree / j := by
  have hbad : (I.filter fun q => ¬ IsCoprime q H) ⊆ I.filter fun q => q ∣ H := by
    intro q hq
    obtain ⟨hi, hn⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hi, (hI q hi).2.1.dvd_iff_not_isCoprime.mpr hn⟩
  have hb := (card_le_card hbad).trans (band_prime_card hj hH hI)
  have hsum := Finset.card_filter_add_card_filter_not (s := I) (fun q => IsCoprime q H)
  omega

/-- A nonempty product of retained primes both avoids the determinant
and is coprime to it. The nonemptiness excludes the unit product. -/
theorem retained_product_avoids (hI : ∀ q ∈ I, Irreducible q)
    (hS : S ⊆ I.filter fun q => IsCoprime q H) (hne : S.Nonempty) :
    IsCoprime (∏ q ∈ S, q) H ∧ ¬ (∏ q ∈ S, q) ∣ H := by
  refine ⟨IsCoprime.prod_left (fun q hq => (mem_filter.mp (hS hq)).2), ?_⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hi, hc⟩ := mem_filter.mp (hS hq)
  exact fun hd => (hI q hi).coprime_iff_not_dvd.mp hc
    ((Finset.dvd_prod_of_mem (fun x => x) hq).trans hd)

/-- A fixed-degree band supplies an actual monic squarefree witness of
degree t*j after reserving enough candidates for all possible losses. -/
theorem exists_retained_witness {t : ℕ} (hj : 0 < j) (ht : 0 < t) (hH : H ≠ 0)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hsize : t + H.natDegree / j ≤ I.card) :
    ∃ S ⊆ I, S.card = t ∧
      (∏ q ∈ S, q).Monic ∧ Squarefree (∏ q ∈ S, q) ∧
      (∏ q ∈ S, q).natDegree = t * j ∧
      IsCoprime (∏ q ∈ S, q) H ∧ ¬ (∏ q ∈ S, q) ∣ H := by
  have hcount := prime_band_loss hj hH (I := I) fun q hq =>
    ⟨(hI q hq).1, (hI q hq).2.1, (hI q hq).2.2.ge⟩
  have enough : t ≤ (I.filter fun q => IsCoprime q H).card := by omega
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq enough
  have hsub : S ⊆ I := hS.trans (filter_subset _ _)
  have hq (q : R3) (hq : q ∈ S) := hI q (hsub hq)
  refine ⟨S, hsub, hs, monic_prod_of_monic S _ (fun q h => (hq q h).1), ?_, ?_,
    retained_product_avoids (fun q h => (hI q h).2.1) hS
      (card_pos.mp (hs.symm ▸ ht))⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun u hu v hv hne => ?_)
      (fun q h => (hq q h).2.1.squarefree)
    exact (hq u hu).2.1.isRelPrime_iff_not_dvd.mpr fun huv =>
      hne (eq_of_monic_of_associated (hq u hu).1 (hq v hv).1
        ((hq u hu).2.1.associated_of_dvd (hq v hv).2.1 huv))
  · rw [natDegree_prod S _ (fun q h => (hq q h).1.ne_zero)]
    calc
      _ = ∑ _q ∈ S, j := sum_congr rfl fun q h => (hq q h).2.2
      _ = t * j := by rw [sum_const, hs, smul_eq_mul]

end Chowla02

/- PrimeSupply -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

/-- Candidate axes are minimal polynomials of full-degree elements of the finite field. -/
noncomputable def primePool3 (r : ℕ) : Finset R3 :=
  letI := Fintype.ofFinite (GaloisField 3 r)
  ((univ : Finset (GaloisField 3 r)).image (minpoly (ZMod 3))).filter
    (fun p => p.natDegree = r)

theorem primePool3_spec (r : ℕ) (p : R3) (hp : p ∈ primePool3 r) :
    p.Monic ∧ Irreducible p ∧ p.natDegree = r := by
  unfold primePool3 at hp
  obtain ⟨hm, hd⟩ := mem_filter.mp hp
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  have hx : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral _
  exact ⟨minpoly.monic hx, minpoly.irreducible hx, hd⟩

private theorem primePool3_sum (r : ℕ) :
    2 * (∑ k ∈ range r, (3 : ℕ)^k) + 1 = 3^r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- At most r elements give any one degree-r minimal polynomial. Elements
of degree k < r are roots of X^(3^k)-X. Even summing over all smaller
positive k, not just divisors of r, loses less than half of the field. -/
theorem primePool3_card {r : ℕ} (hr : 0 < r) :
    3^r ≤ 2 * r * (primePool3 r).card := by
  let K := GaloisField 3 r
  let _ : Fintype K := Fintype.ofFinite K
  let rootsOf := fun p : R3 => (p.aroots K).toFinset
  let g := fun k : ℕ => (X^(3^k) - X : R3)
  have hroot (p : R3) : (rootsOf p).card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  let bad := (range r).biUnion (fun k => rootsOf (g k))
  let good := (primePool3 r).biUnion rootsOf
  have hb : bad.card ≤ ∑ k ∈ range r, (3 : ℕ)^k := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => (hroot (g k)).trans ?_)
    by_cases h : k = 0
    · simp [g, h]
    · exact (natDegree_X_pow_sub_X (Nat.one_lt_pow h (by omega : 1 < 3))).le
  have hg : good.card ≤ (primePool3 r).card * r := by
    apply card_biUnion_le_card_mul
    intro p hp
    exact (hroot p).trans (primePool3_spec r p hp).2.2.le
  have hall : (univ : Finset K) ⊆ bad ∪ good := by
    intro x _
    let p : R3 := minpoly (ZMod 3) x
    have hx : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral _
    have hpi : Irreducible p := minpoly.irreducible hx
    have hpx : aeval x p = 0 := minpoly.aeval _ _
    have hle : p.natDegree ≤ r :=
      (minpoly.natDegree_le x).trans (GaloisField.finrank 3 hr.ne').le
    rcases hle.eq_or_lt with he | hl
    · have hp : p ∈ primePool3 r := by
        unfold primePool3
        exact mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, he⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp,
        Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hpi.ne_zero, hpx⟩)⟩)
    · have hd : p ∣ g p.natDegree := by
        simpa only [Nat.card_zmod, g] using
          hpi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl p.natDegree)
      have hn : g p.natDegree ≠ 0 :=
        X_pow_sub_X_ne_zero (Nat.one_lt_pow hpi.natDegree_pos.ne' (by omega : 1 < 3))
      exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_range.mpr hl,
        Multiset.mem_toFinset.mpr
          (mem_aroots.mpr ⟨hn, aeval_eq_zero_of_dvd_aeval_eq_zero hd hpx⟩)⟩)
  have hc := (card_le_card hall).trans (card_union_le bad good)
  rw [card_univ, Fintype.card_eq_nat_card, show Nat.card K = 3^r from GaloisField.card 3 r hr.ne'] at hc
  have hs := primePool3_sum r
  rw [mul_assoc, mul_comm r]
  omega

theorem prime_supply_three {r : ℕ} (hr : 0 < r) :
    ∃ I : Finset R3, 3^r ≤ 2 * r * I.card ∧
      ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r :=
  ⟨primePool3 r, primePool3_card hr, primePool3_spec r⟩

end Chowla02

/- BandSplit -/
namespace Chowla02

/-- For the first witness choose t₁ primes of degree j₁ and one of degree
q₁. The second witness uses t₂ primes of degree j₂ and one of degree q₂. -/
structure BandSplit (r A B : ℕ) where
  j₁ : ℕ
  j₂ : ℕ
  q₁ : ℕ
  q₂ : ℕ
  t₁ : ℕ
  t₂ : ℕ
  lower : r ≤ 10 * j₁
  step : j₂ = j₁ + 1
  gap : j₂ < q₁
  sep : q₁ < q₂
  upper : 2 * q₂ ≤ r
  pos₁ : 0 < t₁
  pos₂ : 0 < t₂
  left : A = t₁ * j₁ + q₁
  right : B = t₂ * j₂ + q₂

namespace BandSplit

variable {r A B : ℕ}

/-- Reserve c copies of the repeated degree for the final prime.
Then the remainder can be absorbed even for an exact multiple of j. -/
theorem reserve {j w c : ℕ} (hj : 0 < j) (hw : (c + 1) * j ≤ w) :
    0 < w / j - c ∧ w = (w / j - c) * j + (c * j + w % j) := by
  have h := (Nat.le_div_iff_mul_le hj).mpr hw
  refine ⟨by omega, ?_⟩
  have hc : c * j ≤ w / j * j := Nat.mul_le_mul_right j (by omega)
  rw [Nat.sub_mul, ← add_assoc, Nat.sub_add_cancel hc, mul_comm (w / j), Nat.div_add_mod]

/-- The repeated degrees are consecutive, but their remainders go into
separate intervals [2j₁,3j₁) and [3j₂,4j₂). The ceiling in j₁ keeps
all four degrees at least r/10 as a real number. -/
def make (hr : 100 ≤ r) (hA : 3 * r ≤ A) (hB : 3 * r ≤ B) : BandSplit r A B := by
  let j₁ := (r + 9) / 10
  let j₂ := j₁ + 1
  have hj₁ : 0 < j₁ := by unfold j₁; omega
  have hj₂ : 0 < j₂ := by unfold j₂; omega
  have ha := reserve (c := 2) (w := A) hj₁ (by unfold j₁; omega)
  have hb := reserve (c := 3) (w := B) hj₂ (by unfold j₂ j₁; omega)
  have hmod₁ := Nat.mod_lt A hj₁
  have hmod₂ := Nat.mod_lt B hj₂
  refine ⟨j₁, j₂, 2 * j₁ + A % j₁, 3 * j₂ + B % j₂, A / j₁ - 2, B / j₂ - 3,
    ?_, rfl, ?_, ?_, ?_, ha.1, hb.1, ha.2, hb.2⟩ <;> omega

theorem ordered (b : BandSplit r A B) :
    r ≤ 10 * b.j₁ ∧ b.j₁ < b.j₂ ∧ b.j₂ < b.q₁ ∧ b.q₁ < b.q₂ ∧ 2 * b.q₂ ≤ r :=
  ⟨b.lower, by rw [b.step]; omega, b.gap, b.sep, b.upper⟩

theorem in_band (b : BandSplit r A B) {j : ℕ}
    (hj : j ∈ ({b.j₁, b.j₂, b.q₁, b.q₂} : Finset ℕ)) :
    r ≤ 10 * j ∧ 2 * j ≤ r := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := b.ordered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  omega

theorem bounds (b : BandSplit r A B) (hr : 0 < r) {j : ℕ}
    (hj : j ∈ ({b.j₁, b.j₂, b.q₁, b.q₂} : Finset ℕ)) :
    0 < b.j₁ ∧ r / 10 ≤ b.j₁ ∧ b.j₁ ≤ j ∧ j ≤ r / 2 ∧ j < r := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := b.ordered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  omega

theorem disjoint (b : BandSplit r A B) :
    Disjoint ({b.j₁, b.q₁} : Finset ℕ) {b.j₂, b.q₂} := by
  obtain ⟨_, h₁, h₂, h₃, _⟩ := b.ordered
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hj'
  omega

theorem factor_count {j q t w : ℕ} (hj : r ≤ 10 * j) (hq : r ≤ 10 * q)
    (hw : w = t * j + q) : (t + 1) * r ≤ 10 * w := by
  calc
    _ = t * r + r := by rw [Nat.add_mul, one_mul]
    _ ≤ t * (10 * j) + 10 * q := Nat.add_le_add (Nat.mul_le_mul_left t hj) hq
    _ = _ := by rw [hw]; ring

theorem counts (b : BandSplit r A B) :
    (b.t₁ + 1) * r ≤ 10 * A ∧ (b.t₂ + 1) * r ≤ 10 * B ∧
      (b.t₁ + b.t₂ + 2) * r ≤ 10 * (A + B) := by
  have ha := factor_count b.lower (b.in_band (j := b.q₁) (by simp)).1 b.left
  have hb := factor_count (b.in_band (j := b.j₂) (by simp)).1
    (b.in_band (j := b.q₂) (by simp)).1 b.right
  refine ⟨ha, hb, ?_⟩
  rw [show b.t₁ + b.t₂ + 2 = (b.t₁ + 1) + (b.t₂ + 1) by omega, add_mul, mul_add]
  exact Nat.add_le_add ha hb

end BandSplit

theorem exists_degree_split {r w : ℕ} (hr : 100 ≤ r) (hw : 3 * r ≤ w) :
    ∃ j t q : ℕ, r ≤ 10 * j ∧ j < q ∧ 2 * q ≤ r ∧ 0 < t ∧
      w = t * j + q ∧ (t + 1) * r ≤ 10 * w := by
  let b := BandSplit.make hr hw hw
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := b.ordered
  exact ⟨b.j₁, b.t₁, b.q₁, h₀, h₁.trans h₂, by omega, b.pos₁, b.left, b.counts.1⟩

namespace Window

variable {n d e r : ℕ}

def bandSplit (H : Window n d e r) (hr : 100 ≤ r) :
    BandSplit r (a n d e r) (v d e r) := by
  have hv : 3 * r ≤ v d e r := by unfold v Δ; omega
  have ha := H.witness.2.2.2.2
  exact BandSplit.make hr (by omega) hv

/-- The four prime classes use precisely the full witness budget. The
number of prime factors is bounded uniformly once n/r is bounded. -/
theorem split_budget (H : Window n d e r) (b : BandSplit r (a n d e r) (v d e r)) :
    (b.t₁ * b.j₁ + b.q₁) + (b.t₂ * b.j₂ + b.q₂) = s n d e r + Δ d e r ∧
    (b.t₁ + b.t₂ + 2) * r ≤ 10 * (s n d e r + Δ d e r) ∧
    b.t₁ + b.t₂ + 2 ≤ 10 * n / r := by
  have ht := H.witness.2.2.1
  have hcount := b.counts.2.2
  rw [ht] at hcount
  refine ⟨by rw [← b.left, ← b.right]; exact ht, hcount, ?_⟩
  apply (Nat.le_div_iff_mul_le H.pos).mpr
  apply hcount.trans
  have hb := H.budget
  unfold s m Δ
  omega

/-- One uniform pool size suffices for all four degrees, even after
deleting the prime divisors of a nonzero polynomial of degree D. -/
theorem split_supply_cost (H : Window n d e r) (b : BandSplit r (a n d e r) (v d e r))
    {j : ℕ} (hj : j ∈ ({b.j₁, b.j₂, b.q₁, b.q₂} : Finset ℕ)) (D : ℕ) :
    b.t₁ + b.t₂ + 2 + D / j ≤ 10 * (n + D) / r := by
  have hcount := (Nat.le_div_iff_mul_le H.pos).mp (H.split_budget b).2.2
  have hloss : D / j * r ≤ 10 * D := by
    calc
      _ ≤ D / j * (10 * j) := Nat.mul_le_mul_left _ (b.in_band hj).1
      _ = 10 * (D / j * j) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 10 (Nat.div_mul_le_self D j)
  apply (Nat.le_div_iff_mul_le H.pos).mpr
  rw [Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add hcount hloss

end Window

end Chowla02

/- BandSupply -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {I S T : Finset R3} {H Z : R3} {j t : ℕ}

/-- Among monic irreducibles, divisibility of subset products recovers
the inclusion of the underlying index sets. -/
theorem band_subset_of_prod_dvd
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q) (hS : S ⊆ I) (hT : T ⊆ I)
    (hd : (∏ q ∈ S, q) ∣ (∏ q ∈ T, q)) : S ⊆ T := by
  intro p hp
  obtain ⟨hpm, hpi⟩ := hI p (hS hp)
  have hpd : p ∣ ∏ q ∈ T, q := (dvd_prod_of_mem (fun q => q) hp).trans hd
  obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpd
  obtain ⟨hqm, hqi⟩ := hI q (hT hq)
  have he := eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hpq)
  exact he.symm ▸ hq

theorem band_prod_injOn (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q) (t : ℕ) :
    Set.InjOn (fun S : Finset R3 => ∏ q ∈ S, q) (I.powersetCard t : Set (Finset R3)) := by
  intro S hS T hT he
  have hs := (mem_powersetCard.mp hS).1
  have ht := (mem_powersetCard.mp hT).1
  exact Subset.antisymm (band_subset_of_prod_dvd hI hs ht (dvd_of_eq he))
    (band_subset_of_prod_dvd hI ht hs (dvd_of_eq he.symm))

/-- Products using exactly t distinct primes from I after excluding
all common factors with H. -/
noncomputable def goodProducts (I : Finset R3) (H : R3) (t : ℕ) : Finset R3 :=
  ((I.filter fun q => IsCoprime q H).powersetCard t).image fun S => ∏ q ∈ S, q

theorem goodProducts_subset (I : Finset R3) (H : R3) (t : ℕ) :
    goodProducts I H t ⊆ bandProducts I := by
  intro Z hZ
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hZ
  exact mem_image.mpr ⟨S, mem_powerset.mpr
    ((mem_powersetCard.mp hS).1.trans (filter_subset _ _)), rfl⟩

theorem goodProducts_card (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q)
    (H : R3) (t : ℕ) :
    (goodProducts I H t).card = Nat.choose (I.filter fun q => IsCoprime q H).card t := by
  have hi : ∀ q ∈ I.filter (fun q => IsCoprime q H), q.Monic ∧ Irreducible q :=
    fun q hq => hI q (mem_filter.mp hq).1
  rw [goodProducts, card_image_of_injOn (band_prod_injOn hi t), card_powersetCard]

theorem goodProducts_card_lower (hj : 0 < j) (hH : H ≠ 0)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j) (t : ℕ) :
    Nat.choose (I.card - H.natDegree / j) t ≤ (goodProducts I H t).card := by
  have hlo := prime_band_loss hj hH (I := I) fun q hq =>
    ⟨(hI q hq).1, (hI q hq).2.1, (hI q hq).2.2.ge⟩
  rw [goodProducts_card (fun q hq => ⟨(hI q hq).1, (hI q hq).2.1⟩)]
  exact Nat.choose_le_choose t (by omega)

/-- The canonical pool gives an explicit lower bound independent of I. -/
theorem goodProducts_primePool3_lower (hj : 0 < j) (hH : H ≠ 0) (t : ℕ) :
    Nat.choose (3 ^ j / (2 * j) - H.natDegree / j) t ≤
      (goodProducts (primePool3 j) H t).card := by
  apply le_trans _ (goodProducts_card_lower hj hH (primePool3_spec j) t)
  apply Nat.choose_le_choose
  apply Nat.sub_le_sub_right
  have hp : 0 < 2 * j := by omega
  exact (Nat.div_le_div_right (primePool3_card hj)).trans_eq
    (Nat.mul_div_cancel_left _ hp)

theorem goodProducts_spec
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hZ : Z ∈ goodProducts I H t) :
    Z.Monic ∧ Z.natDegree = t * j ∧ Squarefree Z ∧ IsCoprime Z H ∧ (0 < t → ¬ Z ∣ H) := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hZ
  obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hS
  have hq (q : R3) (h : q ∈ S) := hI q (mem_filter.mp (hs h)).1
  refine ⟨monic_prod_of_monic S _ (fun q h => (hq q h).1), ?_, ?_,
    IsCoprime.prod_left (fun q h => (mem_filter.mp (hs h)).2), ?_⟩
  · rw [natDegree_prod S _ (fun q h => (hq q h).1.ne_zero)]
    calc
      _ = ∑ _q ∈ S, j := sum_congr rfl fun q h => (hq q h).2.2
      _ = _ := by rw [sum_const, hcard, smul_eq_mul]
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun u hu v hv hne => ?_)
      (fun q h => (hq q h).2.1.squarefree)
    exact (hq u hu).2.1.isRelPrime_iff_not_dvd.mpr fun huv =>
      hne (eq_of_monic_of_associated (hq u hu).1 (hq v hv).1
        ((hq u hu).2.1.associated_of_dvd (hq v hv).2.1 huv))
  · intro ht
    exact (retained_product_avoids (fun q h => (hI q h).2.1) hs
      (card_pos.mp (hcard.symm ▸ ht))).2

/-- Products from two distinct prime degrees are automatically coprime. -/
theorem goodProducts_coprime_of_ne {k u : ℕ} {Y K : R3} {J : Finset R3}
    (hne : j ≠ k)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hJ : ∀ q ∈ J, q.Monic ∧ Irreducible q ∧ q.natDegree = k)
    (hZ : Z ∈ goodProducts I H t) (hY : Y ∈ goodProducts J K u) : IsCoprime Z Y := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp (goodProducts_subset I H t hZ)
  obtain ⟨T, hT, rfl⟩ := mem_image.mp (goodProducts_subset J K u hY)
  refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq => ?_
  obtain ⟨hpm, hpi, hpd⟩ := hI p (mem_powerset.mp hS hp)
  obtain ⟨hqm, hqi, hqd⟩ := hJ q (mem_powerset.mp hT hq)
  apply hpi.coprime_iff_not_dvd.mpr
  intro hd
  have he := eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd)
  exact hne (hpd.symm.trans ((congrArg Polynomial.natDegree he).trans hqd))

/-- Combining the two bands into a single modulus loses no candidates. -/
theorem goodProducts_pair_card {k u : ℕ} {K : R3} {J : Finset R3}
    (hne : j ≠ k)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hJ : ∀ q ∈ J, q.Monic ∧ Irreducible q ∧ q.natDegree = k) :
    ((goodProducts I H t ×ˢ goodProducts J K u).image fun z => z.1 * z.2).card =
      (goodProducts I H t).card * (goodProducts J K u).card := by
  rw [← card_product]
  apply card_image_of_injOn
  intro x hx y hy he
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.mp hy
  change x.1 * x.2 = y.1 * y.2 at he
  have hxy : x.1 ∣ y.1 := (goodProducts_coprime_of_ne hne hI hJ hx₁ hy₂).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right x.1 x.2)
  have hyx : y.1 ∣ x.1 := (goodProducts_coprime_of_ne hne hI hJ hy₁ hx₂).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right y.1 y.2)
  have hxm := (goodProducts_spec hI hx₁).1
  have h₁ := eq_of_monic_of_associated hxm (goodProducts_spec hI hy₁).1
    (associated_of_dvd_dvd hxy hyx)
  rw [← h₁] at he
  exact Prod.ext h₁ (mul_left_cancel₀ hxm.ne_zero he)

end Chowla02

/- Weights -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {j r n d e : ℕ} {P₁ P₂ : Finset R3} {J : Finset MonicPair3}

structure BandFamily (J : Finset MonicPair3) (P₁ P₂ : Finset R3) (j : ℕ) : Prop where
  pos : 0 < j
  left : ∀ p ∈ P₁, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree
  right : ∀ p ∈ P₂, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree
  pairs : ∀ z ∈ J, z.1.val ∈ bandProducts P₁ ∧ z.2.val ∈ bandProducts P₂

/-- The parameter B already includes the normalizing factor 3^t. -/
theorem band_amp {p F G : R3} (hF : F ≠ 0) (hG : G ≠ 0)
    (hband : BandFamily J P₁ P₂ j) (c : R3 → MonicPair3 → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ z ∈ J, ‖c p z‖ * (3 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B) :
    ‖pairMixture J c p F G‖ ≤ (2 : ℝ)^((F.natDegree+G.natDegree)/j) * B := by
  let D := J.filter fun z => z.1.val ∣ F ∧ z.2.val ∣ G
  have hD : D.card ≤ 2 ^ ((F.natDegree + G.natDegree) / j) :=
    band_pair_card hband.pos hF hG hband.left hband.right J hband.pairs
  have he : pairMixture J c p F G =
      ∑ z ∈ D, c p z * (3 : ℂ)^(z.1.val.natDegree + z.2.val.natDegree) := by
    simp only [pairMixture, witnessWeight, mul_ite, mul_zero, D, sum_filter]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro z hz
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    exact hc z (mem_filter.mp hz).1
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hB

theorem active_pair_bound {p M L F₁ F₂ h : R3} (hdet : M * F₂ - L * F₁ = h)
    (hband : BandFamily J P₁ P₂ j) (c : R3 → MonicPair3 → ℂ)
    (hgood : ∀ z ∈ J, c p z ≠ 0 →
      (¬ z.1.val ∣ W (p * (M * L)) h) ∧ (¬ z.2.val ∣ W (p * (M * L)) h))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ z ∈ J, ‖c p z‖ * (3 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B)
    (hdeg : (W (M*p) F₁).natDegree + (W (L*p) F₂).natDegree ≤ 2*n+2*r) :
    ‖pairMixture J c p (W (M*p) F₁) (W (L*p) F₂)‖ ≤ (2 : ℝ)^((2*n+2*r)/j) * B := by
  by_cases hz : pairMixture J c p (W (M*p) F₁) (W (L*p) F₂) = 0
  · rw [hz, norm_zero]
    positivity
  obtain ⟨h₁, h₂⟩ := pairMixture_avoids_zero J c hdet hgood hz
  exact (band_amp h₁ h₂ hband c hB hc).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.div_le_div_right hdeg)) hB)

/-- Truncate exactly those fibers on which the axis divides one of
the two Wronskians. The weight remains constant along cubic shifts. -/
noncomputable def goodWeight (ρ : R3 → R3 → R3 → ℂ) (p F G : R3) : ℂ :=
  if p ∣ F ∨ p ∣ G then 0 else ρ p F G

theorem goodWeight_le (ρ : R3 → R3 → R3 → ℂ) (p F G : R3) :
    ‖goodWeight ρ p F G‖ ≤ ‖ρ p F G‖ := by
  unfold goodWeight
  split
  · rw [norm_zero]
    exact norm_nonneg _
  · exact le_rfl

theorem cut_loss_at {M L a b x : R3} (I : Finset R3) (ρ : R3 → R3 → R3 → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ p ∈ I, ‖weight M L a b ρ p x‖ ≤ A)
    (hbad : (badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)).card ≤ 2*n/r) :
    ‖(∑ p ∈ I, weight M L a b ρ p x) - ∑ p ∈ I, weight M L a b (goodWeight ρ) p x‖ ≤
      ((2*n/r : ℕ) : ℝ) * A := by
  let D := badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)
  have hD (p : R3) : p ∈ D ↔ p ∈ I ∧
      (p ∣ W (M*p) (M*x+a) ∨ p ∣ W (L*p) (L*x+b)) := by
    unfold D
    rw [mem_union, mem_badAxes, mem_badAxes, and_or_left]
  have he : D = I.filter (fun p =>
      p ∣ W (M*p) (M*x+a) ∨ p ∣ W (L*p) (L*x+b)) := by
    ext p
    rw [hD, mem_filter]
  have hid : (∑ p ∈ I, weight M L a b ρ p x) - ∑ p ∈ I, weight M L a b (goodWeight ρ) p x =
      ∑ p ∈ D, weight M L a b ρ p x := by
    rw [← sum_sub_distrib, he, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold weight goodWeight
    split <;> simp
  rw [hid]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ A (fun p hp =>
    hw p ((hD p).mp hp).1)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad) hA

end Chowla02

/- WeightControl -/
namespace Chowla02
open Finset Polynomial

variable {n d e r N j k : ℕ} {M L a b h : R3}
variable {I S P₁ P₂ : Finset R3} {J : Finset MonicPair3}
variable {ρ : R3 → R3 → R3 → ℂ} {A : ℝ}

structure BoxControl (n r : ℕ) (S I : Finset R3) (M L a b : R3)
    (ρ : R3 → R3 → R3 → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  amp : ∀ x ∈ S, ∀ p ∈ I, ‖weight M L a b ρ p x‖ ≤ A
  bad : ∀ x ∈ S, (badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)).card ≤ 2*n/r

theorem boxControl_of_bands (H : Window n d e r)
    (hi : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hband : BandFamily J P₁ P₂ j) (c : R3 → MonicPair3 → ℂ)
    (hM : M ≠ 0) (hL : L ≠ 0) (hm : M.natDegree = e) (hl : L.natDegree = d)
    (hab : M*b = L*a+h)
    (hbox : ∀ x ∈ S, Monic (M*x+a) ∧ (M*x+a).natDegree = n-d ∧
      Monic (L*x+b) ∧ (L*x+b).natDegree = n-e)
    (hgood : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 →
      (¬ z.1.val ∣ W (p * (M * L)) h) ∧ (¬ z.2.val ∣ W (p * (M * L)) h))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ p ∈ I, ∀ z ∈ J, ‖c p z‖ * (3 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B) :
    BoxControl n r S I M L a b (pairMixture J c) ((2 : ℝ)^((2*n+2*r)/j) * B) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx p hp
    obtain ⟨_, hf, _, hg⟩ := hbox x hx
    have hdet : M*(L*x+b) - L*(M*x+a) = h := by rw [mul_add, hab]; ring
    apply active_pair_bound hdet hband c (hgood p hp) hB (hc p hp)
    have hF := W_natDegree_le (M*p) (M*x+a)
    have hG := W_natDegree_le (L*p) (L*x+b)
    have hmp := natDegree_mul_le_of_le hm.le (hi p hp).2.2.le
    have hlp := natDegree_mul_le_of_le hl.le (hi p hp).2.2.le
    have hde := H.degree_lt
    omega
  · intro x hx
    obtain ⟨hF, hf, hG, hg⟩ := hbox x hx
    exact badAxes_progression_card H.pos H.degree_lt.le hM hL hF.ne_zero hG.ne_zero hm hl hf hg hi

theorem BoxControl.energy (Wc : BoxControl n r S I M L a b ρ A) :
    ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b (goodWeight ρ) p x‖ ^ 2 ≤
      (I.card : ℝ) * A ^ 2 := by
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  by_cases hs : S.card = 0
  · simp [hs, sq_nonneg]
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs) : (0 : ℝ) < S.card)).mpr
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((goodWeight_le ρ p _ _).trans (Wc.amp x hx p hp)) 2

theorem BoxControl.loss (Wc : BoxControl n r S I M L a b ρ A)
    [Fintype (V3 N)] (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) :
    (Fintype.card (V3 N) : ℝ)⁻¹ *
      ∑ u : V3 N, ‖(∑ p ∈ I, boxWeight N M L a b ρ p u) -
        ∑ p ∈ I, boxWeight N M L a b (goodWeight ρ) p u‖ ≤ ((2*n/r : ℕ) : ℝ) * A := by
  let f (x : R3) := ‖(∑ p ∈ I, weight M L a b ρ p x) -
    ∑ p ∈ I, weight M L a b (goodWeight ρ) p x‖
  have he := energy_monic S hS f
  apply he.ge.trans
  have hpos : (0 : ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  apply (inv_mul_le_iff₀ hpos).mpr
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul S f _ (fun x hx => cut_loss_at I ρ Wc.nonneg (Wc.amp x hx) (Wc.bad x hx))

end Chowla02

/- JointEstimate -/
namespace Chowla02
open Finset Polynomial

variable {n d e r k : ℕ} {M L a b : R3}
variable {I S : Finset R3} {J : Finset MonicPair3} {c : R3 → MonicPair3 → ℂ}

/-- Two estimates still to prove for a particular family. Removing the
bad axes and bounding the high rank frequencies are accounted for. -/
theorem axis_estimate_of_mixture
    (H : Window n d e r) (hr : 6*k + 3 ≤ r)
    [Fintype (V3 (n-d-e))]
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (mu : R3 → ℤ) (ψ : R3 → ℂ) (B : Finset R3)
    (hi : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hB : B.Nonempty) (hz : ∀ z ∈ B, z.degree < Window.m n d e r)
    {A α ε : ℝ} (wc : BoxControl n r S I M L a b (pairMixture J c) A)
    (hc : ∑ p ∈ I, ∑ z ∈ J, c p z = 1)
    (hdual : ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) k ∧ x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α)
    (hsave : (3 : ℝ)^(12*k+4) * (α + ((2*n/r : ℕ) : ℝ) * A)^2 +
        (3 : ℝ)^(r-k) * (I.card * A^2) ≤ ε^2)
    (hlocal : ∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b (goodWeight (pairMixture J c)) p x‖ *
      ‖shortSum mu M L a b ψ B p x‖ ≤ (B.card : ℝ) * (S.card * ε)) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  refine axis_estimate_from_spectrum H hr hS mu M L a b ψ I B hi hB hz _
    ?_ wc.energy hsave hlocal
  intro χ hχ
  exact mixture_truncate I J c hc M L a b _ χ (hdual χ hχ) (wc.loss hS)

end Chowla02

/- Task02Local -/
/- CubicChar -/
namespace Chowla02
open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem quad_cube (u : F) : quadraticChar F (u^3) = quadraticChar F u := by
  by_cases hu : u = 0
  · simp [hu]
  rw [pow_succ, map_mul, quadraticChar_sq_one' hu, one_mul]

theorem quad_cubic_shift (hF : ringChar F = 3) (A B : F) (hB : B ≠ 0) :
    ∃ t : F, ∀ w : F, quadraticChar F (A + B*w^3) =
      quadraticChar F B * quadraticChar F (w+t) := by
  obtain ⟨t, ht, _⟩ := (cubicPart F hF).2 A B hB
  exact ⟨t, fun w => by rw [ht, map_mul, quad_cube]⟩

theorem quad_abs_le_one (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- Removing a square factor loses at most one unit for each distinct
root of that square. A zero of the odd factor needs no special case. -/
theorem quad_remove_square (f g : F → F) (D : Finset F)
    (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| + D.card := by
  let e := fun x => (quadraticChar F (f x * (g x)^2) : ℝ) - quadraticChar F (f x)
  have he (x : F) (hx : g x ≠ 0) : e x = 0 := by
    simp only [e, map_mul, quadraticChar_sq_one' hx, mul_one, sub_self]
  have he' : ∑ x : F, e x = ∑ x ∈ D, e x :=
    (sum_subset (subset_univ D) fun x _ hx => he x fun hg => hx (hD x hg)).symm
  have hb : |∑ x : F, e x| ≤ (D.card : ℝ) := by
    rw [he']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : F) (_ : x ∈ D) : |e x| ≤ 1 := by
      by_cases hx : g x = 0
      · simpa [e, hx] using quad_abs_le_one (f x)
      simp [he x hx]
    simpa using sum_le_card_nsmul D (fun x => |e x|) 1 hpt
  have hid : ∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ) =
      (∑ x : F, (quadraticChar F (f x) : ℝ)) + ∑ x : F, e x := by
    unfold e
    rw [sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

theorem quad_cube_scale (c : F) (f : F → F) :
    |∑ x : F, (quadraticChar F (c * (f x)^3) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| := by
  simp only [map_mul, quad_cube, Int.cast_mul, ← mul_sum, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (quad_abs_le_one c)

end Chowla02

/- CommunityBridge -/
namespace Chowla02
open Polynomial Finset

/-- After discarding even multiplicities, only distinct odd roots remain.
This is a complete local sum and does not assert a short interval bound. -/
theorem complete_cubic_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F = 3) (c : F) (g : F → F) (U D : Finset F)
    (hU : U.Nonempty) (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (c * (∏ y ∈ U, (x-y))^3 * g x^2) : ℝ)| ≤
      16 * (U.card : ℝ) * Real.sqrt (Fintype.card F) + D.card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  let f (x : F) := ∏ y ∈ U, (x-y)
  exact (quad_remove_square (fun x => c * (f x)^3) g D hD).trans
    (add_le_add ((quad_cube_scale c f).trans hsq) le_rfl)

noncomputable def pack3 (a b c : R3) := a^3 + X*b^3 + X^2*c^3

/-- Produce a Wronskian for any primitive packed polynomial. -/
theorem primitive_pack_exists (z₀ z₁ z₂ : R3)
    (hz : ∀ d : R3, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) :
    ∃ L K : R3, W L K = pack3 z₀ z₁ z₂ := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  obtain ⟨B, _, he₀, he₁, he₂, _, _⟩ := T.2.2.2 R3 z₀ z₁ z₂ hz
  refine ⟨pack3 (B 0 1) (B 1 1) (B 2 1), pack3 (B 0 2) (B 1 2) (B 2 2), ?_⟩
  have he := (T.1 (B 0 1) (B 1 1) (B 2 1) (B 0 2) (B 1 2) (B 2 2)).2
  rw [he₀, he₁, he₂] at he
  exact he

/-- At a shared irreducible factor both raw pairs lie on the same
projective line. Descend the field statement back to divisibility. -/
theorem shared_prime_dvd {P : R3} (hi : Irreducible P)
    (c d u v R S : R3) (ha : P ∣ c^3*R + d^3*S)
    (hb : P ∣ u^3*R + v^3*S) (hn : ¬ P ∣ R ∨ ¬ P ∣ S) :
    P ∣ c*v-u*d := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hc : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  have h3 := ringChar.eq (AdjoinRoot P) 3
  let f := AdjoinRoot.mk P
  have h := (Conjectures.TwinPrimes.F3ChowlaTwoGroupWitnessVarianceAndSharedPrimes.2.1.2
    (AdjoinRoot P) (f c) (f d) (f u) (f v) (f R) (f S) h3).1
  have ha' := (AdjoinRoot.mk_eq_zero (f := P)).mpr ha
  have hb' := (AdjoinRoot.mk_eq_zero (f := P)).mpr hb
  rw [map_add, map_mul, map_pow, map_mul, map_pow] at ha' hb'
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_mul]
  refine h ⟨ha', hb', ?_⟩
  exact hn.imp (fun h0 h1 => h0 (AdjoinRoot.mk_eq_zero.mp h1))
    (fun h0 h1 => h0 (AdjoinRoot.mk_eq_zero.mp h1))

end Chowla02

/- PelletMu -/
namespace Chowla02

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- The community support counts monic irreducible divisors once. The
normalized factors in the problem carry their full multiplicities. -/
theorem pellet_support_eq {f : R3} (hf : f ≠ 0) :
    FqtBezoutUnitsAndProgressionAvgAux.primes f = (normalizedFactors f).toFinset := by
  ext p
  rw [FqtBezoutUnitsAndProgressionAvgAux.mem_primes_iff hf, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff hf]
  exact and_left_comm

variable {mu : R3 → ℤ}

/-- The two definitions agree also at zero and on nonmonic polynomials. -/
theorem mu_eq_fqtPellet_all (hmu : IsMobius3 mu) (f : R3) :
    mu f = FqtPellet.mu f := by
  unfold FqtPellet.mu
  by_cases hs : Squarefree f
  · have hn := hs.ne_zero
    have hd := (squarefree_iff_nodup_normalizedFactors hn).mp hs
    rw [ite_eq_left hs, ((hmu f).2 hn).1 hs, pellet_support_eq hn,
      Multiset.toFinset_card_of_nodup hd]
  · rw [ite_eq_right hs]
    by_cases hf : f = 0
    · exact (hmu f).1 hf
    · exact ((hmu f).2 hf).2 hs

theorem mu_eq_fqtPellet (hmu : IsMobius3 mu) :
    ∀ f : R3, f.Monic → mu f = FqtPellet.mu f :=
  fun f _ => mu_eq_fqtPellet_all hmu f

private theorem odd_card_three : Odd (Fintype.card (ZMod 3)) := by
  rw [ZMod.card]
  exact ⟨1, rfl⟩

/-- Pellet's discriminant formula for the exact Möbius convention in Task 02. -/
theorem mu_pellet (hmu : IsMobius3 mu) (f : R3) (hf : f.Monic) :
    mu f = (-1 : ℤ) ^ f.natDegree * quadraticChar (ZMod 3) f.discr :=
  (mu_eq_fqtPellet hmu f hf).trans (FqtPellet.pellet odd_card_three f hf)

/-- The first Hasse derivative agrees with the ordinary derivative, so the
community resultant identity uses exactly the axis appearing in the task. -/
theorem mu_pellet_W (hmu : IsMobius3 mu) {A f : R3}
    (hf : f.Monic) (hc : IsCoprime f A) :
    mu f = (-1 : ℤ) ^ f.natDegree * quadraticChar (ZMod 3)
      ((FqtPellet.eps (ZMod 3) f.natDegree * f.resultant (W A f)) / f.resultant A) := by
  rw [mu_pellet hmu f hf, FqtPellet.deriv_relation hf hc, W, hasseDeriv_one]

theorem mu_zero_of_W_zero (hmu : IsMobius3 mu) {A f : R3}
    (hf : f.Monic) (hc : IsCoprime f A) (hn : 1 ≤ f.natDegree) (hw : W A f = 0) :
    mu f = 0 := by
  rw [mu_eq_fqtPellet hmu f hf]
  apply FqtPellet.deriv_zero odd_card_three hf hc hn
  simpa only [W, hasseDeriv_one] using hw

end Chowla02

/- TorusSides -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The second linear coefficient may be the only nonzero one.
Set v = s*t to reduce the phase to (κ/v + b*v)/s. -/
theorem second_linear_exact (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) :
    (∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)) =
      1 + (Fintype.card K : ℂ) * (((nz K).filter fun v => b*v^2 = -κ).card - (1:ℂ)) := by
  let z (v : K) := κ / v + b*v
  have hre (s : K) (hs : s ∈ nz K) :
      ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t) = ∑ v ∈ nz K, ψ (z v / s) := by
    have hs0 : s ≠ 0 := (mem_filter.mp hs).2
    refine sum_bij (fun t _ => s*t) ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, mul_ne_zero hs0 (mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ h => mul_left_cancel₀ hs0 h
    · intro v hv
      exact ⟨v/s, mem_filter.mpr ⟨mem_univ _, div_ne_zero (mem_filter.mp hv).2 hs0⟩,
        mul_div_cancel₀ _ hs0⟩
    · intro t ht
      have ht0 : t ≠ 0 := (mem_filter.mp ht).2
      unfold z
      congr 1
      field_simp
  have hn : ((nz K).card : ℂ) = Fintype.card K - (1:ℂ) := by
    have he : nz K = univ.erase (0 : K) := by ext; simp [nz]
    rw [he, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hpt (v : K) (hv : v ∈ nz K) : (∑ s ∈ nz K, ψ (z v / s)) =
      (if b*v^2 = -κ then (Fintype.card K : ℂ) else 0) - 1 := by
    have hv0 : v ≠ 0 := (mem_filter.mp hv).2
    have hiff : z v = 0 ↔ b*v^2 = -κ := by
      unfold z
      field_simp
      constructor <;> intro h <;> linear_combination h
    by_cases h : z v = 0
    · simp [h, hiff.mp h, hn]
    · rw [ite_eq_right (mt hiff.mpr h),
        unpunct ψ hp (fun s => z v / s) (scalInv _ h) (by simp), zero_sub]
  rw [sum_congr rfl hre, sum_comm, sum_congr rfl hpt, sum_sub_distrib, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hn]
  ring

theorem second_linear_bound (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ b : K) (hb : b ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + b*t)‖ ≤
      (Fintype.card K : ℝ) + 1 := by
  let E := (nz K).filter fun v => b*v^2 = -κ
  have hc : E.card ≤ 2 := by
    by_cases he : E.Nonempty
    · obtain ⟨v, hv⟩ := he
      have hev (u : K) (hu : u ∈ E) : b*u^2 = -κ := (mem_filter.mp hu).2
      refine le_trans (card_le_card (t := ({v,-v} : Finset K)) ?_) card_le_two
      intro u hu
      simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hb
        ((hev u hu).trans (hev v hv).symm)))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hnorm : ‖(E.card : ℂ) - 1‖ ≤ 1 := by
    have hr : (E.card : ℝ) ≤ 2 := by exact_mod_cast hc
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) E.card], by linarith⟩
  rw [second_linear_exact ψ hp κ b]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_natCast, add_comm (1 : ℝ)]
  exact add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) hnorm) le_rfl

theorem first_linear_transpose (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a : K) (ha : a ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s*t^2) + a*s)‖ ≤
      (Fintype.card K : ℝ) + 1 := by
  rw [sum_comm]
  simpa only [mul_comm _ (_^2)] using second_linear_bound ψ hp κ a ha

/-- The estimate applies also when either linear coefficient vanishes. -/
theorem torus_uniform [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (κ a b : K) (hκ : κ ≠ 0) :
    ‖∑ s ∈ nz K, ∑ t ∈ nz K, ψ (κ / (s^2*t) + a*s + b*t)‖ ≤
      4 * (Fintype.card K : ℝ) := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero]
    exact (oneSide ψ hp κ a hκ).trans (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card K)])
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, add_zero]
    refine (second_linear_bound ψ hp κ b hb).trans ?_
    have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    linarith
  exact fullBound ψ hp κ a b hκ ha hb

end Chowla02

/- Task02Moments -/
/- MomentSplit -/
namespace Chowla02

open Finset

variable {ι : Type*} {G : Finset ι} {d : ι → ℕ} {m : ℕ}

/-- In case C one can exceed half the budget strictly. Remove entries
while the sum of the remaining entries still exceeds m. At the final
step either the last entry or the remaining sum exceeds m/2. -/
theorem moment_split_strict (ht : m < ∑ i ∈ G, d i) (hd : ∀ i ∈ G, d i ≤ m) :
    ∃ J ⊆ G, m < 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m := by
  classical
  induction G using Finset.induction_on with
  | empty => simp at ht
  | @insert i G hi ih =>
    rw [sum_insert hi] at ht
    have hdi := hd i (mem_insert_self i G)
    by_cases htail : m < ∑ j ∈ G, d j
    · obtain ⟨J, hJ, hlo, hhi⟩ := ih htail (fun j hj => hd j (mem_insert_of_mem hj))
      exact ⟨J, hJ.trans (subset_insert _ _), hlo, hhi⟩
    by_cases hhalf : m < 2 * d i
    · exact ⟨{i}, singleton_subset_iff.mpr (mem_insert_self i G),
        by rw [sum_singleton]; exact hhalf, by rw [sum_singleton]; exact hdi⟩
    exact ⟨G, subset_insert _ _, by omega, by omega⟩

theorem moment_split (ht : m < ∑ i ∈ G, d i) (hd : ∀ i ∈ G, d i ≤ m) :
    ∃ J ⊆ G, m ≤ 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m := by
  obtain ⟨J, hJ, hlo, hhi⟩ := moment_split_strict ht hd
  exact ⟨J, hJ, hlo.le, hhi⟩

/-- The total fits, one term alone exceeds the budget, or a proper
nonempty collection uses between half and all of the budget. -/
theorem moment_trichotomy (G : Finset ι) (d : ι → ℕ) (m : ℕ) :
    (∑ i ∈ G, d i) ≤ m ∨
    (∃ i ∈ G, m < d i) ∨
    (m < (∑ i ∈ G, d i) ∧ (∀ i ∈ G, d i ≤ m) ∧
      ∃ J ⊆ G, J.Nonempty ∧ J ≠ G ∧
        m < 2 * (∑ i ∈ J, d i) ∧ (∑ i ∈ J, d i) ≤ m) := by
  classical
  rcases le_or_gt (∑ i ∈ G, d i) m with h | ht
  · exact Or.inl h
  right
  by_cases h : ∃ i ∈ G, m < d i
  · exact Or.inl h
  have hd : ∀ i ∈ G, d i ≤ m := fun i hi => le_of_not_gt fun he => h ⟨i, hi, he⟩
  obtain ⟨J, hJ, hlo, hhi⟩ := moment_split_strict ht hd
  refine Or.inr ⟨ht, hd, J, hJ, ?_, ?_, hlo, hhi⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    simp [he] at hlo
  · intro he
    rw [he] at hhi
    exact ht.not_ge hhi

end Chowla02

/- MomentPairs -/
namespace Chowla02

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {n r : ℕ}

/-- A value in an even-multiplicity tuple occurs at least twice. -/
theorem even_tuple_support (a : Fin (2 * r) → X)
    (ha : ∀ y : X, Even ((univ.filter fun i => a i = y).card)) :
    (univ.image a).card ≤ r := by
  have h : (univ.image a).card * 2 ≤ 2 * r := by
    calc
      (univ.image a).card * 2 = ∑ _y ∈ univ.image a, 2 := by
        rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨i, hi, he⟩ := mem_image.mp hy
        have hp : 0 < (univ.filter fun j => a j = y).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
        obtain ⟨k, hk⟩ := ha y
        omega
      _ = 2 * r := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  omega

/-- Encode a tuple with at most r different values by n labels and a table
of r values. A first entry fills unused slots, so X need not be inhabited. -/
theorem tuple_card_of_small_support [Fintype X] (hn : 0 < n)
    (S : Finset (Fin n → X)) (hs : ∀ a ∈ S, (univ.image a).card ≤ r) :
    S.card ≤ r^n * (Fintype.card X)^r := by
  let decode := fun z : (Fin n → Fin r) × (Fin r → X) => z.2 ∘ z.1
  have hsub : S ⊆ univ.image decode := by
    intro a ha
    let T := univ.image a
    have hT : Fintype.card T ≤ Fintype.card (Fin r) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hs a ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
    let f := fun i : Fin n => (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : T)
    let base := fun _ : Fin r => a ⟨0, hn⟩
    let g : Fin r → X := Function.extend e Subtype.val base
    refine mem_image.mpr ⟨(e ∘ f, g), mem_univ _, ?_⟩
    funext i
    exact e.injective.extend_apply Subtype.val base (f i)
  calc
    S.card ≤ (univ.image decode).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin n → Fin r) × (Fin r → X))).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

/-- Short support alone suffices for the moment count, including r = 0. -/
theorem moment_support_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X => (univ.image a).card ≤ r)).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  by_cases h : r = 0
  · subst r
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · refine tuple_card_of_small_support (by omega) _ ?_
    exact fun _ ha => (mem_filter.mp ha).2

/-- Diagonal tuples in the 2r-th moment, with the sharper label count r^(2r). -/
theorem moment_pairs_card_sharp (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X =>
      ∀ y : X, Even ((univ.filter fun i => a i = y).card))).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  refine le_trans (card_le_card ?_) (moment_support_card X r)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, even_tuple_support a (mem_filter.mp ha).2⟩

theorem moment_pairs_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X =>
      ∀ y : X, Even ((univ.filter fun i => a i = y).card))).card ≤
        (2 * r)^(2 * r) * (Fintype.card X)^r :=
  (moment_pairs_card_sharp X r).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : r ≤ 2 * r) _))

end Chowla02

/- MomentLift -/
namespace Chowla02

open Finset
open scoped Classical

/-- Lift a tuple count through a map whose fibers have at most K elements.
Only labels actually occurring in the image of π need to be counted. -/
theorem moment_lift_card {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {r K : ℕ} (π : X → Y) (hπ : ∀ y : Y, (univ.filter fun x => π x = y).card ≤ K)
    (S : Finset (Fin (2*r) → X))
    (hs : ∀ a ∈ S, (univ.image (π ∘ a)).card ≤ r) :
    S.card ≤ r^(2*r) * (univ.image π).card^r * K^(2*r) := by
  let T := univ.image π
  let B := univ.filter (fun b : Fin (2*r) → T => (univ.image b).card ≤ r)
  let lifts := fun b : Fin (2*r) → T =>
    Fintype.piFinset (fun i => univ.filter (fun x : X => π x = (b i).val))
  have hsub : S ⊆ B.biUnion lifts := by
    intro a ha
    let b := fun i => (⟨π (a i), mem_image_of_mem π (mem_univ _)⟩ : T)
    have hb : (univ.image b).card ≤ r := by
      rw [← card_image_of_injective _ (Subtype.val_injective (p := fun y => y ∈ T)),
        image_image]
      exact hs a ha
    refine mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, ?_⟩
    exact Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, rfl⟩)
  have hcount : B.card ≤ r^(2*r) * T.card^r := by
    rw [← Fintype.card_coe T]
    exact moment_support_card T r
  refine (card_le_card hsub).trans
    ((card_biUnion_le_card_mul B lifts (K^(2*r)) ?_).trans (Nat.mul_le_mul_right _ hcount))
  intro b _
  unfold lifts
  rw [Fintype.card_piFinset]
  exact (prod_le_pow_card _ _ K fun i _ => hπ (b i).val).trans_eq
    (by rw [card_univ, Fintype.card_fin])

end Chowla02

/- MomentOrbit -/
namespace Chowla02
open Finset
open scoped Classical

variable {X Y F ι : Type} [DecidableEq Y] [DecidableEq F] [Fintype ι] [Nonempty ι]
    {r : ℕ}

/-- Each row consists of distinct shifts. Coincidences between rows imply
equal labels. Thus a fully paired grid has no label occurring in just one row. -/
theorem grid_support (π : X → Y) (w : X → ι → F)
    (hin : ∀ x, Function.Injective (w x))
    (heq : ∀ x x' j j', w x j = w x' j' → π x = π x')
    (a : Fin (2*r) → X)
    (hp : ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        w (a ij.1) ij.2 = y).card)) :
    (univ.image (π ∘ a)).card ≤ r := by
  let f := π ∘ a
  have hr (y : Y) (hy : y ∈ univ.image f) :
      2 ≤ (univ.filter fun i => f i = y).card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨j⟩ := ‹Nonempty ι›
    have htwo : ∃ i' : Fin (2*r), i' ≠ i ∧ f i' = f i := by
      by_contra! hu
      have hs : (univ.filter fun ij : Fin (2*r) × ι =>
          w (a ij.1) ij.2 = w (a i) j) = {(i, j)} := by
        ext ⟨k,l⟩
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
        constructor
        · intro h
          have hk : k = i := by
            by_contra hki
            exact hu k hki (heq _ _ _ _ h)
          subst k
          exact ⟨rfl, hin _ h⟩
        · rintro ⟨rfl,rfl⟩
          rfl
      have he := hp (w (a i) j)
      rw [hs, card_singleton] at he
      exact Nat.not_even_one he
    obtain ⟨k, hki, hk⟩ := htwo
    have hsub : ({k,i} : Finset _) ⊆ univ.filter (fun u => f u = f i) := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [*]
    exact (card_pair hki).symm.le.trans (card_le_card hsub)
  have hc : (univ.image f).card * 2 ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ univ.image f, 2 := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image f, (univ.filter fun i => f i = y).card := sum_le_sum hr
      _ = _ := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  change (univ.image f).card ≤ r
  omega


/-- Project rows modulo a subgroup containing the shifts. Pairings can
connect different shifts and need not give equal row parameters. -/
theorem grid_paired_card [Fintype X] [AddCommGroup F] [Fintype F] {K : ℕ}
    (φ : X → F) (hφ : ∀ y, (univ.filter fun x => φ x = y).card ≤ K)
    (H : AddSubgroup F) [Fintype H] (s : ι → F) (hs : Function.Injective s)
    (hm : ∀ j, s j ∈ H) (S : Finset (Fin (2*r) → X))
    (hp : ∀ a ∈ S, ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) + s ij.2 = y).card)) :
    S.card ≤ r^(2*r) * (univ.image φ).card^r * (Fintype.card H * K)^(2*r) := by
  let q : F → F ⧸ H := QuotientAddGroup.mk
  let _ : Fintype (F ⧸ H) := Fintype.ofSurjective q QuotientAddGroup.mk_surjective
  let π := q ∘ φ
  have heq (x x' : X) (j j' : ι) (he : φ x + s j = φ x' + s j') : π x = π x' := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [show φ x - φ x' = s j' - s j from sub_eq_sub_iff_add_eq_add.mpr
      (by rw [add_comm (s j')]; exact he)]
    exact H.sub_mem (hm j') (hm j)
  have hπ (y : F ⧸ H) : (univ.filter fun x => π x = y).card ≤ Fintype.card H * K := by
    obtain ⟨z, rfl⟩ := (show Function.Surjective q from QuotientAddGroup.mk_surjective) y
    let T := fun h : H => univ.filter (fun x => φ x = h.val + z)
    have hsub : (univ.filter fun x => π x = q z) ⊆ univ.biUnion T := by
      intro x hx
      have hh : φ x - z ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨⟨_, hh⟩, mem_univ _, mem_filter.mpr
        ⟨mem_univ _, (sub_add_cancel (φ x) z).symm⟩⟩
    rw [← card_univ (α := H)]
    exact (card_le_card hsub).trans (card_biUnion_le_card_mul univ T K (fun h _ => hφ _))
  have hcount := moment_lift_card π hπ S (fun a ha =>
    grid_support π (fun x j => φ x + s j) (fun _ _ _ h => hs (add_left_cancel h)) heq a (hp a ha))
  have hcard : (univ.image π).card ≤ (univ.image φ).card := by
    unfold π
    rw [← image_image]
    exact card_image_le
  exact hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _)))

end Chowla02

/- MomentShifts -/
namespace Chowla02

open Finset
open scoped Classical

/-- The additive subgroup spanned over the prime field by the increments.
Its size depends on the number of increments, even when all subset sums
are used as shifts. -/
theorem moment_shift_subgroup {F J : Type*} [Field F] [Fintype J]
    (hF : ringChar F = 3) (h : J → F) :
    ∃ H : AddSubgroup F, Nat.card H ≤ 3^(Fintype.card J) ∧
      ∀ S : Finset J, (∑ j ∈ S, h j) ∈ H := by
  let : CharP F 3 := ringChar.of_eq hF
  let c : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  let f : (J → ZMod 3) →+ F :=
    { toFun := fun v => ∑ j, c (v j) * h j
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib] }
  refine ⟨f.range, ?_, ?_⟩
  · have hc := Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    rw [Nat.card_eq_fintype_card (α := J → ZMod 3), Fintype.card_fun, ZMod.card] at hc
    exact hc
  · intro S
    refine ⟨(fun j => if j ∈ S then 1 else 0), ?_⟩
    change (∑ j, c (if j ∈ S then 1 else 0) * h j) = ∑ j ∈ S, h j
    simp [apply_ite, ite_mul]

/-- Combine the subgroup size with the orbit count. Any choice of distinct
subset sums is allowed, in particular the full grid of binary shifts. -/
theorem grid_subset_sum_paired_card {F J X ι : Type} [Field F] [Fintype F]
    [DecidableEq F] [Fintype J] [Fintype X] [Fintype ι] [Nonempty ι] {r K : ℕ}
    (hF : ringChar F = 3) (h : J → F) (E : ι → Finset J)
    (hs : Function.Injective (fun i => ∑ j ∈ E i, h j))
    (φ : X → F) (hφ : ∀ y, (univ.filter fun x => φ x = y).card ≤ K)
    (S : Finset (Fin (2*r) → X))
    (hp : ∀ a ∈ S, ∀ y : F, Even ((univ.filter fun ij : Fin (2*r) × ι =>
      φ (a ij.1) + (∑ j ∈ E ij.2, h j) = y).card)) :
    S.card ≤ r^(2*r) * (univ.image φ).card^r * (3^(Fintype.card J) * K)^(2*r) := by
  obtain ⟨H, hc, hm⟩ := moment_shift_subgroup hF h
  let _ : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hc
  have hgrid := grid_paired_card φ hφ H (fun i => ∑ j ∈ E i, h j) hs
    (fun i => hm (E i)) S hp
  exact hgrid.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right K hc) _))

end Chowla02

/- MomentLocal -/
namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- The roots of the factors x + a i are the negatives of the shifts. -/
def momentMultiplicity (a : Fin (2 * r) → F) (y : F) : ℕ :=
  (univ.filter fun i => -a i = y).card

noncomputable def momentOddRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => ¬ Even (momentMultiplicity a y)

noncomputable def momentEvenRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => 0 < momentMultiplicity a y ∧ Even (momentMultiplicity a y)

theorem momentOddRoots_empty_iff (a : Fin (2 * r) → F) :
    momentOddRoots a = ∅ ↔ ∀ y : F, Even ((univ.filter fun i => a i = y).card) := by
  constructor
  · intro he y
    have h : Even (momentMultiplicity a (-y)) := by
      by_contra hn
      have hm : -y ∈ momentOddRoots a := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [he] at hm
      exact (notMem_empty _ hm).elim
    simpa only [momentMultiplicity, neg_inj] using h
  · intro he
    apply eq_empty_of_forall_notMem
    intro y hy
    apply (mem_filter.mp hy).2
    simpa only [momentMultiplicity, neg_eq_iff_eq_neg] using he (-y)

theorem momentMultiplicity_sum (a : Fin (2 * r) → F) :
    ∑ y : F, momentMultiplicity a y = 2 * r := by
  simpa only [momentMultiplicity, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    using sum_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun _ => (1 : ℕ))

theorem moment_root_cards (a : Fin (2 * r) → F) :
    (momentOddRoots a).card ≤ 2 * r ∧ (momentEvenRoots a).card ≤ r := by
  have count (s : Finset F) (m : ℕ) (hm : ∀ y ∈ s, m ≤ momentMultiplicity a y) :
      s.card * m ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ s, m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ s, momentMultiplicity a y := sum_le_sum hm
      _ ≤ ∑ y : F, momentMultiplicity a y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = _ := momentMultiplicity_sum a
  have hu := count (momentOddRoots a) 1 (by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [Nat.even_iff] at h
    omega)
  have he := count (momentEvenRoots a) 2 (by
    intro y hy
    obtain ⟨hp, hh⟩ := (mem_filter.mp hy).2
    rw [Nat.even_iff] at hh
    omega)
  omega

/-- At a positive even multiplicity the square retains the zero at the
root. Odd multiplicities can be replaced by one, including at zero. -/
private theorem quad_power_restrict (z : F) (m : ℕ) :
    quadraticChar F (z ^ m) =
      quadraticChar F ((if ¬ Even m then z else 1) *
        (if 0 < m ∧ Even m then z else 1) ^ 2) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases he : Even m
  · rw [ite_eq_right (not_not.mpr he), ite_eq_left (And.intro (Nat.pos_of_ne_zero hm) he), one_mul]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) := by rw [Nat.even_iff] at he; omega
    rw [h, pow_mul, map_pow, quadraticChar_sq_one' hz, one_pow]
  · rw [ite_eq_left he, ite_eq_right (fun h => he h.2), one_pow, mul_one]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) + 1 := by rw [Nat.even_iff] at he; omega
    rw [h, pow_succ, pow_mul, map_mul, map_pow, quadraticChar_sq_one' hz, one_pow, one_mul]

theorem moment_char_factor (a : Fin (2 * r) → F) (x : F) :
    quadraticChar F (∏ i, (x + a i)) =
      quadraticChar F ((∏ y ∈ momentOddRoots a, (x - y)) *
        (∏ y ∈ momentEvenRoots a, (x - y)) ^ 2) := by
  have hg : (∏ i, (x + a i)) = ∏ y : F, (x - y) ^ momentMultiplicity a y := by
    simpa only [momentMultiplicity, prod_const, sub_neg_eq_add] using
      (prod_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun y => x - y)).symm
  rw [hg, momentOddRoots, momentEvenRoots, prod_filter, prod_filter,
    ← prod_pow, ← prod_mul_distrib, map_prod, map_prod]
  exact prod_congr rfl fun y _ => quad_power_restrict (x - y) (momentMultiplicity a y)

/-- Distinct odd roots enter the Stepanov estimate. The loss from even
multiplicities is at most one per distinct positive even root. -/
theorem moment_local_roots (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      16 * ((momentOddRoots a).card : ℝ) * Real.sqrt (Fintype.card F) +
        (momentEvenRoots a).card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  simp_rw [moment_char_factor a]
  let g (x : F) := ∏ y ∈ momentEvenRoots a, (x - y)
  have hg (x : F) (hx : g x = 0) : x ∈ momentEvenRoots a := by
    obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hx
    exact (sub_eq_zero.mp he).symm ▸ hy
  exact (quad_remove_square (fun x => ∏ y ∈ momentOddRoots a, (x - y))
    g (momentEvenRoots a) hg).trans (add_le_add hsq le_rfl)

theorem moment_local (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  have hu := nonempty_iff_ne_empty.mpr (mt (momentOddRoots_empty_iff a).mp ha)
  obtain ⟨ho, he⟩ := moment_root_cards a
  have ho' : ((momentOddRoots a).card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast ho
  have he' : ((momentEvenRoots a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast he
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fintype.card_pos (α := F)))
  refine (moment_local_roots hF a hu).trans ?_
  calc
    _ ≤ 16 * (2 * (r : ℝ)) * Real.sqrt (Fintype.card F) +
        (r : ℝ) * Real.sqrt (Fintype.card F) :=
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho' (by norm_num))
        (Real.sqrt_nonneg _)) (he'.trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hs)))
    _ = _ := by ring

theorem moment_local_nonempty (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) :=
  moment_local hF a (fun he => hU.ne_empty ((momentOddRoots_empty_iff a).mpr he))

/-- On the all-even diagonal the character is exactly the indicator
of the complement of the positive even root set. -/
theorem moment_local_even (a : Fin (2 * r) → F)
    (ha : ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    (∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)) =
      (Fintype.card F : ℝ) - (momentEvenRoots a).card := by
  have hU := (momentOddRoots_empty_iff a).mpr ha
  calc
    _ = ∑ x : F, ((1 : ℝ) - if x ∈ momentEvenRoots a then 1 else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rw [moment_char_factor a, hU, prod_empty, one_mul]
      by_cases hx : x ∈ momentEvenRoots a
      · have hz : ∏ y ∈ momentEvenRoots a, (x - y) = 0 :=
          prod_eq_zero_iff.mpr ⟨x, hx, sub_self x⟩
        simp [hx, hz]
      · have hn : ∏ y ∈ momentEvenRoots a, (x - y) ≠ 0 := by
          intro hz
          obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hz
          exact hx ((sub_eq_zero.mp he).symm ▸ hy)
        simp [hx, quadraticChar_sq_one' hn]
    _ = _ := by
      rw [sum_sub_distrib, sum_ite_mem_eq (momentEvenRoots a) (fun _ => (1 : ℝ))]
      simp

theorem moment_local_trivial (a : Fin (2 * r) → F) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤ (Fintype.card F : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul univ
    (fun x : F => |(quadraticChar F (∏ i, (x + a i)) : ℝ)|) 1
    (fun _ _ => quad_abs_le_one _)

theorem moment_local_cases (hF : ringChar F = 3) (a : Fin (2 * r) → F) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      if (∀ y : F, Even ((univ.filter fun i => a i = y).card)) then
        (Fintype.card F : ℝ) else 33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  split
  · exact moment_local_trivial a
  · exact moment_local hF a ‹_›

end Chowla02

/- MomentGrid -/
namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ι : Type*} [Fintype ι] {r : ℕ}

omit [Field F] [Fintype F] in
/-- Reindexing does not change the multiplicity of any shift. -/
private theorem moment_grid_mult (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) (y : F) :
    (univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card =
      (univ.filter fun k => a (e.symm k).1 (e.symm k).2 = y).card := by
  calc
    _ = ∑ ij : Fin (2 * r) × ι, if a ij.1 ij.2 = y then (1 : ℕ) else 0 := by simp
    _ = ∑ k, if a (e.symm k).1 (e.symm k).2 = y then (1 : ℕ) else 0 :=
      Fintype.sum_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]
    _ = _ := by simp

private theorem moment_grid_sum (a : Fin (2 * r) → ι → F)
    (e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι))) :
    (∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)) =
      ∑ x : F, (quadraticChar F (∏ k, (x + a (e.symm k).1 (e.symm k).2)) : ℝ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [map_prod, Int.cast_prod, ← Fintype.prod_prod_type'
    (fun i j => (quadraticChar F (x + a i j) : ℝ))]
  exact Fintype.prod_equiv e _ _ fun ij => by simp only [e.symm_apply_apply]

theorem moment_grid (hF : ringChar F = 3) (a : Fin (2 * r) → ι → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card)) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤
      33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card F) := by
  let e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, mul_assoc])
  rw [moment_grid_sum a e, mul_assoc (33 : ℝ) (r : ℝ), ← Nat.cast_mul]
  apply moment_local hF (fun k => a (e.symm k).1 (e.symm k).2)
  intro he
  apply ha
  intro y
  rw [moment_grid_mult a e y]
  exact he y

theorem moment_grid_trivial (a : Fin (2 * r) → ι → F) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤ (Fintype.card F : ℝ) := by
  let e : Fin (2 * r) × ι ≃ Fin (2 * (r * Fintype.card ι)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, mul_assoc])
  rw [moment_grid_sum a e]
  exact moment_local_trivial (fun k => a (e.symm k).1 (e.symm k).2)

theorem moment_grid_cases (hF : ringChar F = 3) (a : Fin (2 * r) → ι → F) :
    |∑ x : F, ∏ i, ∏ j, (quadraticChar F (x + a i j) : ℝ)| ≤
      if (∀ y : F, Even ((univ.filter fun ij : Fin (2 * r) × ι => a ij.1 ij.2 = y).card))
      then (Fintype.card F : ℝ) else
        33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card F) := by
  split
  · exact moment_grid_trivial a
  · exact moment_grid hF a ‹_›

end Chowla02

/- MomentExpand -/
namespace Chowla02

open Finset

variable {A : Type*} [Fintype A]

/-- Each ordered tuple occurs once, with repeated entries allowed. -/
theorem moment_expand_eq {X : Type*} [Fintype X] (f : X → A → ℝ) (p : ℕ) :
    ∑ x : X, |∑ a : A, f x a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∑ x : X, ∏ i, f x (u i) := by
  simp_rw [pow_abs_two_mul, Fintype.sum_pow]
  rw [Finset.sum_comm]

/-- Take absolute values only after the complete sum in x. -/
theorem moment_expand_le {X : Type*} [Fintype X] (f : X → A → ℝ) (p : ℕ) :
    ∑ x : X, |∑ a : A, f x a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, |∑ x : X, ∏ i, f x (u i)| := by
  rw [moment_expand_eq]
  exact sum_le_sum fun _ _ => le_abs_self _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- After CRT identifies the complete residue space with its local
coordinates, independent factors separate exactly. -/
theorem moment_crt_factor (f : (i : ι) → X i → ℝ) :
    (∑ x : (i : ι) → X i, ∏ i, f i (x i)) = ∏ i, ∑ y : X i, f i y :=
  (Fintype.prod_sum f).symm

omit [Fintype A] in
theorem moment_crt_term (f : (i : ι) → X i → A → ℝ) {n : ℕ} (u : Fin n → A) :
    (∑ x : (i : ι) → X i, ∏ j, ∏ i, f i (x i) (u j)) =
      ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  calc
    _ = ∑ x : (i : ι) → X i, ∏ i, ∏ j, f i (x i) (u j) :=
      sum_congr rfl fun _ _ => Finset.prod_comm
    _ = _ := moment_crt_factor (fun i y => ∏ j, f i y (u j))

/-- The tuple u is shared across the local factors. -/
theorem moment_crt_eq (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) =
      ∑ u : Fin (2 * p) → A, ∏ i, ∑ y : X i, ∏ j, f i y (u j) := by
  rw [moment_expand_eq (fun x : (i : ι) → X i => fun a => ∏ i, f i (x i) a)]
  exact sum_congr rfl fun u _ => moment_crt_term f u

theorem moment_crt_le (f : (i : ι) → X i → A → ℝ) (p : ℕ) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, ∏ i, |∑ y : X i, ∏ j, f i y (u j)| := by
  rw [moment_crt_eq]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.abs_prod]
  exact le_abs_self _

/-- Local estimates may depend on the entire tuple, including its
individual collision pattern in the i-th residue space. -/
theorem moment_crt_bound (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (B : ι → (Fin (2 * p) → A) → ℝ)
    (hB : ∀ i u, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i u) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      ∑ u : Fin (2 * p) → A, ∏ i, B i u := by
  refine (moment_crt_le f p).trans (sum_le_sum fun u _ => ?_)
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB i u)

/-- On exceptional tuples the individual summands are only bounded by one.
Every other tuple receives the supplied local complete-sum bounds. -/
theorem moment_crt_exceptional (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i, |∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) * (∏ i, (Fintype.card (X i) : ℝ)) +
      (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, B i) := by
  classical
  refine (moment_crt_le f p).trans ?_
  rw [← sum_add_sum_compl S]
  apply add_le_add
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u _ =>
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _y : X i, (1 : ℝ) := by
        refine sum_le_sum fun y _ => ?_
        rw [Finset.abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf i y (u j))
      _ = _ := by simp
  · calc
      _ ≤ ∑ _u ∈ Sᶜ, ∏ i, B i :=
        sum_le_sum fun u hu => prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => hgood u (mem_compl.mp hu) i)
      _ ≤ ∑ _u : Fin (2 * p) → A, ∏ i, B i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          prod_nonneg fun i _ => hB i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]

/-- The normalized moment pays for the exceptional set in proportion
to its density in the space of ordered tuples. -/
theorem moment_crt_average [Nonempty A] (f : (i : ι) → X i → A → ℝ) (p : ℕ)
    (S : Finset (Fin (2 * p) → A)) (B : ι → ℝ)
    (hf : ∀ i y a, |f i y a| ≤ 1) (hB : ∀ i, 0 ≤ B i)
    (hgood : ∀ u : Fin (2 * p) → A, u ∉ S →
      ∀ i, |∑ y : X i, ∏ j, f i y (u j)| ≤ B i) :
    ∑ x : (i : ι) → X i,
      |(Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∏ i, f i (x i) a| ^ (2 * p) ≤
      (S.card : ℝ) / (Fintype.card A : ℝ) ^ (2 * p) * (∏ i, (Fintype.card (X i) : ℝ)) +
      ∏ i, B i := by
  have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [abs_mul, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow, ← Finset.mul_sum]
  apply (inv_mul_le_iff₀ (pow_pos ha (2 * p))).mpr
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (pow_pos ha (2 * p)).ne']
  exact moment_crt_exceptional f p S B hf hB hgood

end Chowla02

/- MomentHolder -/
namespace Chowla02

open Finset

variable {X : Type*} [Fintype X]

/-- Jensen moves the p-th power inside a probability average. Squaring
then separates the collision probability from the complete moment. -/
theorem moment_holder (ν f : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1)
    (p : ℕ) (hp : 0 < p) :
    (∑ x, ν x * |f x|) ^ (2 * p) ≤ (∑ x, ν x ^ 2) * ∑ x, |f x| ^ (2 * p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) (q + 1)).map_sum_le
    (w := ν) (p := fun x => |f x|) (fun x _ => hν x) hm (fun x _ => abs_nonneg (f x))
  simp only [smul_eq_mul] at hj
  have hpos : 0 ≤ ∑ x, ν x * |f x| :=
    sum_nonneg fun x _ => mul_nonneg (hν x) (abs_nonneg _)
  rw [Nat.mul_comm 2 (q + 1)]
  simp only [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hpos (q + 1)) hj 2).trans
    (sum_mul_sq_le_sq_mul_sq univ ν (fun x => |f x| ^ (q + 1)))

theorem moment_holder_bound (ν f : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hm : ∑ x, ν x = 1)
    {p : ℕ} (hp : 0 < p) {C B : ℝ}
    (hc : (∑ x, ν x ^ 2) ≤ C) (hb : (∑ x, |f x| ^ (2 * p)) ≤ B) :
    (∑ x, ν x * |f x|) ^ (2 * p) ≤ C * B :=
  (moment_holder ν f hν hm p hp).trans
    (mul_le_mul hc hb (sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
      ((sum_nonneg fun x _ => sq_nonneg (ν x)).trans hc))

end Chowla02

/- MomentBox -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {B : ℕ} [Fintype (V3 B)] {P : R3}

/-- A nonempty fiber of reduction modulo P consists of one translate of
the multiples P*q with q of degree less than B - deg P. Truncated natural
subtraction handles B ≤ deg P, when the only choice of q is zero. -/
theorem moment_box_fiber_eq (hP : P ≠ 0) (x : V3 B) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val).card =
      3 ^ (B - P.natDegree) := by
  let _ := boxFintype (B - P.natDegree)
  let S := univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = AdjoinRoot.mk P x.val
  let g : V3 (B - P.natDegree) → R3 := fun q => x.val + P * q.val
  have hg : Function.Injective g := by
    intro a b he
    exact Subtype.ext (mul_left_cancel₀ hP (add_left_cancel he))
  have he : S.image (fun v => v.val) = univ.image g := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      have hd : P ∣ v.val - x.val := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hv).2
      obtain ⟨q, hq⟩ := hd
      have hmem : q ∈ degreeLT (ZMod 3) (B - P.natDegree) := by
        by_cases hz : q = 0
        · rw [hz]
          exact Submodule.zero_mem _
        have hsub := (degreeLT (ZMod 3) B).sub_mem v.property x.property
        rw [hq, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz] at hsub
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
        omega
      refine mem_image.mpr ⟨⟨q, hmem⟩, mem_univ _, ?_⟩
      change x.val + P * q = v.val
      rw [← hq, add_sub_cancel]
    · intro hu
      obtain ⟨q, _, rfl⟩ := mem_image.mp hu
      have hm : P * q.val ∈ degreeLT (ZMod 3) B := by
        by_cases hz : q.val = 0
        · rw [hz, mul_zero]
          exact Submodule.zero_mem _
        have hqd : q.val.natDegree < B - P.natDegree :=
          (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property)
        rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hP hz),
          natDegree_mul hP hz]
        omega
      let v : V3 B := ⟨g q, (degreeLT (ZMod 3) B).add_mem x.property hm⟩
      refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      change AdjoinRoot.mk P (x.val + P * q.val) = AdjoinRoot.mk P x.val
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hcard := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective, card_image_of_injective _ hg,
    card_univ, degreeLT_card_three] at hcard
  exact hcard

theorem moment_box_fiber_card (B : ℕ) [Fintype (V3 B)] (hP : Irreducible P)
    (y : AdjoinRoot P) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y).card ≤
      3 ^ (B - P.natDegree) := by
  let S := univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · change S.card ≤ _
    rw [he, card_empty]
    exact Nat.zero_le _
  have hy : AdjoinRoot.mk P v.val = y := (mem_filter.mp hv).2
  rw [← hy]
  exact (moment_box_fiber_eq hP.ne_zero v).le

theorem moment_box_image_eq (B : ℕ) [Fintype (V3 B)] (hP : P ≠ 0) :
    (univ.image fun v : V3 B => AdjoinRoot.mk P v.val).card = 3 ^ min B P.natDegree := by
  let f : V3 B → AdjoinRoot P := fun v => AdjoinRoot.mk P v.val
  have htotal : (univ.image f).card * 3 ^ (B - P.natDegree) = 3 ^ B := by
    calc
      _ = ∑ _y ∈ univ.image f, 3 ^ (B - P.natDegree) := by rw [sum_const, smul_eq_mul]
      _ = ∑ y ∈ univ.image f, (univ.filter fun v => f v = y).card := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨v, _, rfl⟩ := mem_image.mp hy
        exact (moment_box_fiber_eq hP v).symm
      _ = (univ : Finset (V3 B)).card := (card_eq_sum_card_image f univ).symm
      _ = _ := by rw [card_univ, degreeLT_card_three]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ (B - P.natDegree) by positivity)
  rw [← pow_add, show min B P.natDegree + (B - P.natDegree) = B by omega]
  exact htotal

theorem moment_box_image_card (B : ℕ) [Fintype (V3 B)] (hP : Irreducible P) :
    (univ.image fun v : V3 B => AdjoinRoot.mk P v.val).card ≤ 3 ^ min B P.natDegree :=
  (moment_box_image_eq B hP.ne_zero).le

end Chowla02

/- MomentBound -/
namespace Chowla02
open Finset
open scoped Classical

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

/-- Complete moments for products of quadratic characters after differencing.
For each local field the shifts are distinct and contained in a small subgroup.
The first term charges all tuples fully paired at at least one local field.
The second term uses Stepanov in every local field. -/
theorem shifted_moment_bound (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      (↑(∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
        (Fintype.card (H i) * K i)^(2*r)) : ℝ) / (Fintype.card X : ℝ)^(2*r) *
        (∏ i, (Fintype.card (F i) : ℝ)) +
      ∏ i, 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i)) := by
  let T (i : I) := univ.filter fun a : Fin (2*r) → X =>
    ∀ y : F i, Even ((univ.filter fun ij : Fin (2*r) × ι =>
        φ (a ij.1) i + s i ij.2 = y).card)
  let S := univ.biUnion T
  have hc : S.card ≤ ∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
      (Fintype.card (H i) * K i)^(2*r) := by
    refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
    exact grid_paired_card (fun a => φ a i) (hφ i) (H i) (s i) (hs i) (hm i)
      (T i) fun a ha => (mem_filter.mp ha).2
  let f (i : I) (y : F i) (a : X) :=
    ∏ j, (quadraticChar (F i) (y + (φ a i + s i j)) : ℝ)
  let B (i : I) := 33 * (r : ℝ) * Fintype.card ι * Real.sqrt (Fintype.card (F i))
  have hf (i : I) (y : F i) (a : X) : |f i y a| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => quad_abs_le_one _
  have hb (i : I) : 0 ≤ B i := by unfold B; positivity
  have hg (u : Fin (2*r) → X) (hu : u ∉ S) (i : I) :
      |∑ y : F i, ∏ j, f i y (u j)| ≤ B i := by
    refine moment_grid (hF i) (fun k l => φ (u k) i + s i l) ?_
    intro he
    exact hu (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  refine (moment_crt_average f r S B hf hb hg).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hc) (by positivity)) (by positivity)

end Chowla02

/- MomentSave -/
namespace Chowla02
open Finset
open scoped Classical

theorem paired_budget {Y K H C D A : ℕ} (r : ℕ)
    (ha : Y * K ≤ A) (hd : D * K ≤ A) (hh : H ≤ C) :
    r^(2*r) * Y^r * (H*K)^(2*r) * D^r ≤ (r*C)^(2*r) * A^(2*r) := by
  calc
    _ = (r*H)^(2*r) * ((Y*K)*(D*K))^r := by simp only [mul_pow, pow_mul, pow_two]; ring
    _ ≤ (r*C)^(2*r) * (A*A)^r := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul ha hd) _)
    _ = _ := by rw [← sq A, ← pow_mul]

theorem density_sqrt {N A D : ℕ} {Q C : ℝ} (r : ℕ)
    (ha : 0 < A) (hq : 0 ≤ Q) (hd : Q ≤ (D : ℝ)^(2*r))
    (hc : (N : ℝ) * (D : ℝ)^r ≤ C * (A : ℝ)^(2*r)) :
    (N : ℝ) / (A : ℝ)^(2*r) * Q ≤ C * Real.sqrt Q := by
  have hroot : Real.sqrt Q ≤ (D : ℝ)^r := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by rw [← pow_mul, mul_comm r 2]; exact hd⟩
  have h1 : (N : ℝ) / (A : ℝ)^(2*r) * Real.sqrt Q ≤ C := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (A : ℝ)^(2*r))).mpr
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans hc
  simpa only [mul_assoc, Real.mul_self_sqrt hq] using
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg Q)

variable {I X ι : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
  [Fintype ι] [Nonempty ι] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, DecidableEq (F i)]

/-- Square-root growth of the unnormalized complete moment sum. Every
coordinate projection has at least D effective values, and the moment
order is chosen so D^(2*r) covers the complete modulus. -/
theorem shifted_sqrt_moment (r : ℕ) (hF : ∀ i, ringChar (F i) = 3)
    (φ : X → (i : I) → F i) (K : I → ℕ)
    (hφ : ∀ i y, (univ.filter fun x => φ x i = y).card ≤ K i)
    (H : ∀ i, AddSubgroup (F i)) [∀ i, Fintype (H i)]
    (s : ∀ i, ι → F i) (hs : ∀ i, Function.Injective (s i))
    (hm : ∀ i j, s i j ∈ H i) (C D : ℕ)
    (ha : ∀ i, (univ.image fun a => φ a i).card * K i ≤ Fintype.card X)
    (hd : ∀ i, D * K i ≤ Fintype.card X) (hh : ∀ i, Fintype.card (H i) ≤ C)
    (hq : (∏ i, (Fintype.card (F i) : ℝ)) ≤ (D : ℝ)^(2*r)) :
    ∑ x : (i : I) → F i,
      |(Fintype.card X : ℝ)⁻¹ * ∑ a : X, ∏ i, ∏ j,
        (quadraticChar (F i) (x i + (φ a i + s i j)) : ℝ)| ^ (2 * r) ≤
      ((Fintype.card I : ℝ) * ((r : ℝ)*C)^(2*r) +
        (33 * (r : ℝ) * Fintype.card ι)^Fintype.card I) *
          Real.sqrt (∏ i, (Fintype.card (F i) : ℝ)) := by
  have hc : (∑ i, r^(2*r) * (univ.image fun a => φ a i).card^r *
          (Fintype.card (H i) * K i)^(2*r)) * D^r ≤
      Fintype.card I * (r*C)^(2*r) * (Fintype.card X)^(2*r) := by
    rw [sum_mul, mul_assoc, ← card_univ (α := I), ← Nat.nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => paired_budget r (ha i) (hd i) (hh i)
  refine (shifted_moment_bound r hF φ K hφ H s hs hm).trans ?_
  rw [add_mul]
  apply add_le_add
  · exact density_sqrt r Fintype.card_pos (by positivity) hq (by exact_mod_cast hc)
  · rw [prod_mul_distrib, prod_const, card_univ, Real.sqrt_prod univ (fun i _ => Nat.cast_nonneg _)]

end Chowla02

/- MomentCollision -/
namespace Chowla02
open Finset
open scoped Classical

variable {J F : Type} [Fintype J] [DecidableEq J] [AddCommGroup F] [DecidableEq F]
  {X : J → Type} [∀ j, Fintype (X j)]
  (v : ∀ j, X j → F) (D : ℕ)
  (hv : ∀ j y, (univ.filter fun x => v j x = y).card * D ≤ Fintype.card (X j))
include hv

private theorem collisionLeft (S T : Finset J) (i : J) (hi : i ∈ S) (ht : i ∉ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  let e := Equiv.piSplitAt i X
  let R := (j : {j : J // j ≠ i}) → X j.val
  let P := fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)
  have hslice (b : R) :
      (univ.filter fun z : X i => P (e.symm (z,b))).card * D ≤ Fintype.card (X i) := by
    let g : J → F := fun j => if h : j = i then 0 else v j (b ⟨j,h⟩)
    have hother (U : Finset J) (hu : i ∉ U) (z : X i) :
        (∑ j ∈ U, v j (e.symm (z,b) j)) = ∑ j ∈ U, g j := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; exact hu hj
      simp [e, Equiv.piSplitAt, g, hji]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (hv i ((∑ j ∈ T, g j) - ∑ j ∈ S.erase i, g j))
    intro z hz
    have he := (mem_filter.mp hz).2
    unfold P at he
    rw [← add_sum_erase S _ hi, hother _ (notMem_erase _ _) z, hother T ht z] at he
    refine mem_filter.mpr ⟨mem_univ _, eq_sub_iff_add_eq.mpr ?_⟩
    simpa [e, Equiv.piSplitAt] using he
  have hcount : (univ.filter P).card = ∑ b : R, (univ.filter fun z : X i => P (e.symm (z,b))).card := by
    simp only [card_filter]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
  change (univ.filter P).card * D ≤ _
  rw [hcount, sum_mul, Fintype.card_congr e, Fintype.card_prod]
  refine le_trans (sum_le_sum (fun b _ => hslice b)) ?_
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm]

theorem moment_collision_card (S T : Finset J) (hne : S ≠ T) :
    (univ.filter fun x : ∀ j, X j => (∑ j ∈ S, v j (x j)) = ∑ j ∈ T, v j (x j)).card * D ≤
      Fintype.card (∀ j, X j) := by
  by_cases h : S ⊆ T
  · have ht : ¬ T ⊆ S := fun h' => hne (Subset.antisymm h h')
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp ht
    refine le_trans (Nat.mul_le_mul_right D (card_le_card ?_)) (collisionLeft v D hv T S i hi hj)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.symm⟩
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    exact collisionLeft v D hv S T i hi hj

theorem moment_collision_union_card :
    (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))).card * D ≤
      4 ^ Fintype.card J * Fintype.card (∀ j, X j) := by
  let L := (univ : Finset (Finset J × Finset J)).filter (fun z => z.1 ≠ z.2)
  let B := fun z : Finset J × Finset J => univ.filter (fun x : ∀ j, X j =>
     (∑ j ∈ z.1, v j (x j)) = ∑ j ∈ z.2, v j (x j))
  have hsub : (univ.filter fun x : ∀ j, X j =>
      ¬ Function.Injective (fun S : Finset J => ∑ j ∈ S, v j (x j))) ⊆ L.biUnion B := by
    intro x hx
    by_contra h
    apply (mem_filter.mp hx).2
    intro S T he
    by_contra hne
    exact h (mem_biUnion.mpr ⟨(S,T), mem_filter.mpr ⟨mem_univ _,hne⟩, mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans (Nat.mul_le_mul_right D ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum fun z hz => moment_collision_card v D hv z.1 z.2 (mem_filter.mp hz).2) ?_
  rw [sum_const, Nat.nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  exact le_rfl

end Chowla02

/- ShiftCollision -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {F₁ F₂ M L p P h : R3}

/-- A common zero in the residue ring forces the original determinant
to vanish there. This assertion does not use irreducibility. -/
theorem common_zero_dvd (hd : M*F₂ - L*F₁ = h) (z : AdjoinRoot P)
    (h₁ : AdjoinRoot.mk P F₁ + AdjoinRoot.mk P (M*p)*z^3 = 0)
    (h₂ : AdjoinRoot.mk P F₂ + AdjoinRoot.mk P (L*p)*z^3 = 0) :
    P ∣ h := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← hd, map_sub, map_mul, map_mul]
  rw [map_mul] at h₁ h₂
  linear_combination AdjoinRoot.mk P M * h₂ - AdjoinRoot.mk P L * h₁

/-- The local translations chosen by the cubic formula are distinct
away from the shift h. Their common root would be minus the translation. -/
theorem pellet_shifts_ne (hd : M*F₂ - L*F₁ = h) (hn : ¬ P ∣ h)
    (a b : AdjoinRoot P)
    (ha : ∀ z, AdjoinRoot.mk P F₁ + AdjoinRoot.mk P (M*p)*z^3 =
       AdjoinRoot.mk P (M*p) * (z+a)^3)
    (hb : ∀ z, AdjoinRoot.mk P F₂ + AdjoinRoot.mk P (L*p)*z^3 =
       AdjoinRoot.mk P (L*p) * (z+b)^3) : a ≠ b := by
  rintro rfl
  apply hn
  exact common_zero_dvd (p := p) hd (-a) (by rw [ha]; simp) (by rw [hb]; simp)

/-- Simultaneous membership in both prime supports is a separate
condition. It forces divisibility of the Wronskian determinant. -/
theorem common_support_dvd (hd : M*F₂ - L*F₁ = h)
    (h₁ : P ∣ W (M*p) F₁) (h₂ : P ∣ W (L*p) F₂) :
    P ∣ W (p*(M*L)) h := by
  rw [witness_det p hd]
  exact dvd_sub (h₂.mul_left _) (h₁.mul_left _)

/-- The reduction of a step S*v, for S coprime to P, has the same
fiber bound as v. This controls one free coordinate in a collision. -/
theorem step_fiber_card (B : ℕ) [Fintype (V3 B)] (hi : Irreducible P)
    (S : R3) (hs : ¬ P ∣ S) (y : AdjoinRoot P) :
    (univ.filter fun v : V3 B => AdjoinRoot.mk P (S*v.val) = y).card *
      3^(min B P.natDegree) ≤ Fintype.card (V3 B) := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hn : AdjoinRoot.mk P S ≠ 0 := fun hz => hs (AdjoinRoot.mk_eq_zero.mp hz)
  rw [degreeLT_card_three]
  have he : (univ.filter fun v : V3 B => AdjoinRoot.mk P (S*v.val) = y) =
      (univ.filter fun v : V3 B => AdjoinRoot.mk P v.val = y / AdjoinRoot.mk P S) := by
    ext v
    rw [mem_filter, mem_filter, map_mul, eq_div_iff hn, mul_comm]
  rw [he]
  apply (Nat.mul_le_mul_right _ (moment_box_fiber_card B hi (y / AdjoinRoot.mk P S))).trans
  rw [← pow_add, show B - P.natDegree + min B P.natDegree = B by omega]

end Chowla02
