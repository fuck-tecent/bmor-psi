import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Algebra.BigOperators.Associated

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

/- Local source credit: Chowla02, Task02Weights.lean. The proof text is included here. -/
