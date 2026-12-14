import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhBase
import Mathlib

section FiberSection
/-! Signed divisor fibers for both sides of the box comparison.
We use the four-prime decomposition and conjugation identities from
`TypeIIGrhBase`, and `mem_oddEvenPrimes` from `TypeIIGrhPairAvgMain`. -/

open scoped Classical
open GaussianChen

namespace FouvryIwaniec1997.Density

variable {p : ℕ} {u z : GaussianInt}

lemma gnorm_eq_of_mem_prime_shell (hz : z ∈ oddEvenPrimes (p - 1) p) : gnorm z = p := by
  have := mem_oddEvenPrimes.mp hz
  omega

/-- The two conjugate branches contribute two signs each, independently of
whether the norm has a repeated prime factor. -/
lemma primeFiber_card (hp : p.Prime) (hp4 : p % 4 = 1) (hd : p ∣ gnorm u) :
    ((oddEvenPrimes (p - 1) p).filter (fun z => z ∣ u)).card =
      if (p : GaussianInt) ∣ u then 4 else 2 := by
  obtain ⟨a, ha, hb, _, _, hna, _, _, _, _, hnb, hnon, hs, hcard⟩ :=
    oddEvenPrimes_prime_decomp hp hp4
  have hpa := (mem_oddEvenPrimes.mp ha).1
  have hpb := (mem_oddEvenPrimes.mp hb).1
  have hprod : a * gConjHom a = (p : GaussianInt) := by
    rw [mul_gConjHom_eq_gnorm, gnorm_eq_of_mem_prime_shell ha]
  have hone : a ∣ u ∨ gConjHom a ∣ u := by
    have hu : (p : GaussianInt) ∣ u * gConjHom u := by
      rw [mul_gConjHom_eq_gnorm]
      exact map_dvd (Nat.castRingHom GaussianInt) hd
    rw [← hprod] at hu
    refine (hpa.dvd_or_dvd ((dvd_mul_right a _).trans hu)).imp_right fun h => ?_
    have hi : gConjHom (gConjHom u) = u := by cases u; simp [gConjHom]
    exact hi ▸ map_dvd gConjHom h
  have hboth : (p : GaussianInt) ∣ u ↔ a ∣ u ∧ gConjHom a ∣ u := by
    rw [← hprod]
    constructor
    · exact fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨⟨w, rfl⟩, h⟩
      rcases hpb.dvd_or_dvd h with hba | ⟨v, hv⟩
      · exact (hnon (hpb.associated_of_dvd hpa hba).symm).elim
      · exact ⟨v, by rw [hv, mul_assoc]⟩
  rw [hs] at hcard ⊢
  by_cases h₁ : a ∣ u
  · by_cases h₂ : gConjHom a ∣ u
    · rw [if_pos (hboth.mpr ⟨h₁, h₂⟩)]
      simpa only [Finset.filter_insert, Finset.filter_singleton, neg_dvd, h₁, h₂,
        ↓reduceIte] using hcard
    · rw [if_neg (fun h => h₂ (hboth.mp h).2)]
      simpa only [Finset.filter_insert, Finset.filter_singleton, neg_dvd, h₁, h₂,
        ↓reduceIte, Finset.insert_empty] using Finset.card_pair hna
  · have h₂ := hone.resolve_left h₁
    rw [if_neg (fun h => h₁ (hboth.mp h).1)]
    simpa only [Finset.filter_insert, Finset.filter_singleton, neg_dvd, h₁, h₂,
      ↓reduceIte] using Finset.card_pair hnb

lemma two_le_primeFiber_card (hp : p.Prime) (hp4 : p % 4 = 1) (hd : p ∣ gnorm u) :
    2 ≤ ((oddEvenPrimes (p - 1) p).filter (fun z => z ∣ u)).card := by
  rw [primeFiber_card hp hp4 hd]
  split <;> decide

lemma primeFiber_card_eq_two (hp : p.Prime) (hp4 : p % 4 = 1) (hd : p ∣ gnorm u)
    (hn : ¬ (p : GaussianInt) ∣ u) :
    ((oddEvenPrimes (p - 1) p).filter (fun z => z ∣ u)).card = 2 := by
  rw [primeFiber_card hp hp4 hd, if_neg hn]

lemma primeFiber_card_le_four (hp : p.Prime) (hp4 : p % 4 = 1) (u : GaussianInt) :
    ((oddEvenPrimes (p - 1) p).filter (fun z => z ∣ u)).card ≤ 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcard⟩ := oddEvenPrimes_prime_decomp hp hp4
  exact (Finset.card_filter_le _ _).trans hcard.le

/-- The quotient stays in the odd-real, even-imaginary residue class.
The multiplication identity avoids rounding in subsequent sieve arguments. -/
lemma primeFiber_quotient (hu : (2 : GaussianInt) ∣ u - 1)
    (hz : z ∈ oddEvenPrimes (p - 1) p) (hd : z ∣ u) :
    u / z * z = u ∧ (2 : GaussianInt) ∣ u / z - 1 ∧
      gnorm (u / z) * p = gnorm u ∧ gnorm (u / z) = gnorm u / p := by
  have hz' := mem_oddEvenPrimes.mp hz
  have he : u / z * z = u := by
    rw [mul_comm, EuclideanDomain.mul_div_cancel' hz'.1.ne_zero hd]
  have hn := congrArg gnorm he
  rw [gnorm_mul, gnorm_eq_of_mem_prime_shell hz] at hn
  refine ⟨he, ?_, hn, ?_⟩
  · have heq : u / z - 1 = (u - 1) - u / z * (z - 1) := by
      rw [mul_sub, he, mul_one]; ring
    rw [heq]
    exact dvd_sub hu (dvd_mul_of_dvd_right hz'.2.2.2.2 _)
  · have hp : 0 < p := by omega
    rw [← hn, Nat.mul_div_cancel _ hp]

end FouvryIwaniec1997.Density
end FiberSection

section ModelBoxSection
/-! Reverse model-box estimate. We use the split-prime decomposition, conjugation
identities and shell count from TypeIIGrhBase. No primitivity assumption is needed:
the two multiplication images need only cover the model points, not be disjoint. -/

open scoped Classical
open GaussianChen

namespace FouvryIwaniec1997.Density

/-- Both ends are included, in particular for a repeated factor at the right endpoint. -/
noncomputable def modelBadQuotients (M N N' : ℕ) : Finset GaussianInt :=
  (ballSifted M N).filter fun w =>
    ∃ q : ℕ, Nat.Prime q ∧ N ≤ q ∧ q ≤ N' ∧ q ∣ gnorm w

/-- Divide by one of the two conjugate factors. Using the integer quotient in the
radius hypothesis allows for rounding down the radius of the smaller box. -/
lemma card_ballSiftedDiv_le_two_mul {Y M p : ℕ} (hp : Nat.Prime p)
    (hp4 : p % 4 = 1) (hM : Y / p ≤ M) :
    (ballSiftedDiv Y p p).card ≤ 2 * (ballSifted M p).card := by
  obtain ⟨z, hz, hc, _⟩ := oddEvenPrimes_prime_decomp hp hp4
  have hz' := mem_oddEvenPrimes.mp hz
  have hzp : gnorm z = p := by omega
  let W := ballSifted M p
  have cover : ballSiftedDiv Y p p ⊆
      W.image (fun w => z * w) ∪ W.image (fun w => gConjHom z * w) := by
    intro u hu
    obtain ⟨huB, hd, hs⟩ := Finset.mem_filter.mp hu
    obtain ⟨huG, hu2⟩ := Finset.mem_filter.mp huB
    have project (t : GaussianInt) (ht : t ∈ oddEvenPrimes (p - 1) p) (htu : t ∣ u) :
        u ∈ W.image (fun w => t * w) := by
      obtain ⟨w, rfl⟩ := htu
      have ht' := mem_oddEvenPrimes.mp ht
      have htp : gnorm t = p := by omega
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_gBall.mpr ?_, ?_⟩, ?_⟩, rfl⟩
      · have h := mem_gBall.mp huG
        rw [gnorm_mul, htp, mul_comm] at h
        exact ((Nat.le_div_iff_mul_le hp.pos).mpr h).trans hM
      · rw [show w - 1 = (t * w - 1) - (t - 1) * w by ring]
        exact dvd_sub hu2 (dvd_mul_of_dvd_left ht'.2.2.2.2 w)
      · intro q hq hlt hqw
        apply hs q hq hlt
        rw [gnorm_mul]
        exact dvd_mul_of_dvd_right hqw _
    have hzu : z ∣ u * gConjHom u := by
      obtain ⟨k, hk⟩ := hd
      rw [mul_gConjHom_eq_gnorm, hk, Nat.cast_mul, ← hzp, ← mul_gConjHom_eq_gnorm]
      exact dvd_mul_of_dvd_left (dvd_mul_right z _) _
    rcases hz'.1.dvd_or_dvd hzu with h | ⟨w, hw⟩
    · exact Finset.mem_union_left _ (project z hz h)
    · apply Finset.mem_union_right _
      apply project _ hc
      refine ⟨gConjHom w, ?_⟩
      have hcc : gConjHom (gConjHom u) = u := by ext <;> simp [gConjHom]
      exact hcc.symm.trans ((congrArg gConjHom hw).trans (map_mul gConjHom z w))
  rw [two_mul]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

private lemma modelBox_bound {Y M M' N N' p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1)
    (hNp : N < p) (hM : Y / p ≤ M) (hMM' : M ≤ M') :
    2 * (ballSiftedDiv Y p p).card ≤
      4 * (ballSifted M N').card + 4 * (modelBadQuotients M' N N').card := by
  have cover : ballSifted M p ⊆ ballSifted M N' ∪ modelBadQuotients M' N N' := by
    intro w hw
    obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
    by_cases hb : ∃ q : ℕ, Nat.Prime q ∧ N ≤ q ∧ q ≤ N' ∧ q ∣ gnorm w
    · obtain ⟨hwG, hw2⟩ := Finset.mem_filter.mp hwB
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_gBall.mpr ((mem_gBall.mp hwG).trans hMM'), hw2⟩,
          fun q hq hlt => hs q hq (hlt.trans hNp)⟩, hb⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwB, ?_⟩)
      intro q hq hlt hqw
      exact hb ⟨q, hq, le_of_not_gt (fun h => hs q hq (h.trans hNp) hqw), hlt.le, hqw⟩
  have h₁ := card_ballSiftedDiv_le_two_mul hp hp4 hM
  have h₂ := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

/-- Single split prime in the half-open box, including `p = N'`. -/
lemma two_mul_ballSiftedDiv_le_modelBox (Y M N N' p : ℕ) (hp : Nat.Prime p)
    (hp4 : p % 4 = 1) (hNp : N < p) (_hpN' : p ≤ N') (hY : Y ≤ M * p) :
    2 * (ballSiftedDiv Y p p).card ≤
      4 * (ballSifted M N').card + 4 * (modelBadQuotients M N N').card := by
  exact modelBox_bound hp hp4 hNp
    (Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self Y p).trans hY) hp.pos) le_rfl

/-- Sum over the box, charging all losses to the larger quotient radius `M'`. -/
lemma two_mul_sum_ballSiftedDiv_le_modelBox (Y M M' N N' : ℕ) (hN : 4 ≤ N)
    (hM : ∀ p ∈ Finset.Ioc N N', Y / p ≤ M) (hMM' : M ≤ M') :
    let P := (Finset.Ioc N N').filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    2 * ∑ p ∈ P, (ballSiftedDiv Y p p).card ≤
      (oddEvenPrimes N N').card * (ballSifted M N').card +
      (oddEvenPrimes N N').card * (modelBadQuotients M' N N').card := by
  intro P
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _p ∈ P, (4 * (ballSifted M N').card + 4 * (modelBadQuotients M' N N').card) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hI, hpr, hp4⟩ := Finset.mem_filter.mp hp
      exact modelBox_bound hpr hp4 (Finset.mem_Ioc.mp hI).1 (hM p hI) hMM'
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, oddEvenPrimes_card_eq_four_mul N N' hN]
      unfold P
      ring

end FouvryIwaniec1997.Density
end ModelBoxSection

section ModelUpperSection
/-! Upper model box (§4). Reuse the injection and the fourfold shell count from
FI's TypeIIGrhBase, with the closed-interval error set from Anon12Density.ModelBox.
The injection's gap and diagonal can overlap on the full box. Applying it on
(p - 1, p] instead makes the gap empty, so each bad quotient is charged only once. -/

open scoped Classical
open GaussianChen

namespace FouvryIwaniec1997.Density

/-- Contribution of a single split prime, in the normalization of the fourfold shell. -/
lemma modelBox_le_two_mul_ballSiftedDiv (Y M N N' p : ℕ) (hN : 5 ≤ N)
    (hp : Nat.Prime p) (hp4 : p % 4 = 1) (hNp : N < p) (hpN' : p ≤ N')
    (hY : M * p ≤ Y) :
    4 * (ballSifted M N).card ≤
      2 * (ballSiftedDiv Y p p).card + 4 * (modelBadQuotients M N N').card := by
  let V := ballSifted M (p - 1)
  let D := V.filter (fun w => p ∣ gnorm w)
  let G := V.filter (fun w => ∃ q : ℕ, Nat.Prime q ∧ p - 1 ≤ q ∧ q < p ∧ q ∣ gnorm w)
  have hinj : 2 * V.card ≤ (ballSiftedDiv Y p p).card + 2 * G.card + 2 * D.card :=
    two_mul_ballSifted_le_ballSiftedDiv M (p - 1) p Y p hp hp4 (by omega) le_rfl hY
  have hgap : G = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    rintro w _ ⟨q, hq, hlo, hhi, _⟩
    have hpo := hp.eq_two_or_odd
    have hqo := hq.eq_two_or_odd
    omega
  rw [hgap, Finset.card_empty] at hinj
  have hcover : ballSifted M N ⊆ (V \ D) ∪ modelBadQuotients M N N' := by
    intro w hw
    by_cases hb : w ∈ modelBadQuotients M N N'
    · exact Finset.mem_union_right _ hb
    have hfree (q : ℕ) (hq : Nat.Prime q) (hlo : N ≤ q) (hhi : q ≤ N') :
        ¬ q ∣ gnorm w := fun hd => hb (Finset.mem_filter.mpr ⟨hw, q, hq, hlo, hhi, hd⟩)
    obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hwB, ?_⟩, ?_⟩)
    · intro q hq hlt
      by_cases hqN : q < N
      · exact hs q hq hqN
      · exact hfree q hq (le_of_not_gt hqN) (by omega)
    · intro hd
      exact hfree p hp hNp.le hpN' (Finset.mem_filter.mp hd).2
  have hcount := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsplit := Finset.card_sdiff_add_card_eq_card (show D ⊆ V from Finset.filter_subset _ _)
  omega

/-- Unweighted upper box: C⁺ ≤ 2 Bⱼ(Y) + Gⱼ, including the diagonal at p = N'. -/
lemma modelBox_le_two_mul_sum_ballSiftedDiv (Y M N N' : ℕ) (hN : 5 ≤ N)
    (_hNN' : N < N') (hY : M * N' ≤ Y) :
    (oddEvenPrimes N N').card * (ballSifted M N).card ≤
      2 * (∑ p ∈ (Finset.Ioc N N').filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        (ballSiftedDiv Y p p).card) +
      (oddEvenPrimes N N').card * (modelBadQuotients M N N').card := by
  rw [oddEvenPrimes_card_eq_four_mul N N' (by omega)]
  set P := (Finset.Ioc N N').filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  calc
    _ = ∑ _p ∈ P, 4 * (ballSifted M N).card := by
      rw [Finset.sum_const, smul_eq_mul]
      ring
    _ ≤ ∑ p ∈ P, (2 * (ballSiftedDiv Y p p).card + 4 * (modelBadQuotients M N N').card) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hI, hpr, hp4⟩ := Finset.mem_filter.mp hp
      obtain ⟨hNp, hpN'⟩ := Finset.mem_Ioc.mp hI
      exact modelBox_le_two_mul_ballSiftedDiv Y M N N' p hN hpr hp4 hNp hpN'
        ((Nat.mul_le_mul_left M hpN').trans hY)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      ring

end FouvryIwaniec1997.Density
end ModelUpperSection

section WeightedBoxSection
/-! Lower weighted box, §4 of fi335-precheck. The weights and sieve are those of
FI Basic and TypeIIGrhBase. In contrast to FI's eight_mul_siftedSumDiv_le,
we bound the multiplicity from above, using `primeFiber_card_eq_two` from Fiber
for each signed product and the four possible coordinate signs. -/

open scoped Classical
open ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997.Density

/-- The exceptional products, before identifying their signs. -/
def weightedBoxBad (u : GaussianInt) : Prop :=
  ¬ Nat.Coprime u.re.natAbs u.im.natAbs ∨ u.re = 0 ∨ u.im = 0

/-- Charge every exceptional factorization in the lower box, not just its image. -/
noncomputable def weightedBoxError (X N N' : ℕ) : ℝ :=
  ∑ w ∈ ballSifted (X / N') N',
    ∑ z ∈ (oddEvenPrimes N N').filter (fun z => weightedBoxBad (w * z)),
      vonMangoldt (w * z).re.natAbs

/-- For a fixed signed product, keeping the second factor is injective.
This step also applies to exceptional products. -/
lemma weightedBox_signedFiber_le {p : ℕ} (D : Finset (GaussianInt × GaussianInt))
    (hz : ∀ x ∈ D, x.2 ∈ oddEvenPrimes (p - 1) p) (u : GaussianInt) :
    (D.filter (fun x => x.1 * x.2 = u)).card ≤
      ((oddEvenPrimes (p - 1) p).filter (fun z => z ∣ u)).card := by
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro x hx
    obtain ⟨hxD, he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hz x hxD, he ▸ dvd_mul_left x.2 x.1⟩
  · intro x hx y hy he
    obtain ⟨hxD, hx'⟩ := Finset.mem_filter.mp hx
    have hy' := (Finset.mem_filter.mp hy).2
    change x.2 = y.2 at he
    rw [← he] at hy'
    exact Prod.ext (mul_right_cancel₀ (mem_oddEvenPrimes.mp (hz x hxD)).1.ne_zero
      (hx'.trans hy'.symm)) he

private lemma primitive_not_dvd {p : ℕ} {u : GaussianInt} (hp : p.Prime)
    (hc : Nat.Coprime u.re.natAbs u.im.natAbs) : ¬ (p : GaussianInt) ∣ u := by
  rintro ⟨v, hv⟩
  have hr : (p : ℤ) ∣ u.re := ⟨v.re, by rw [hv]; simp [gmul_re]⟩
  have hi : (p : ℤ) ∣ u.im := ⟨v.im, by rw [hv]; simp [gmul_im]⟩
  have hd := Nat.dvd_gcd (Int.natCast_dvd.mp hr) (Int.natCast_dvd.mp hi)
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

/-- Fixed absolute coordinates and fixed split prime. No squarefreeness of
`p` in the norm is assumed. -/
lemma weightedBox_fiber_le_eight {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (D : Finset (GaussianInt × GaussianInt))
    (hz : ∀ x ∈ D, x.2 ∈ oddEvenPrimes (p - 1) p)
    {l m : ℕ} (hc : l.Coprime m)
    (habs : ∀ x ∈ D, (x.1 * x.2).re.natAbs = l ∧ (x.1 * x.2).im.natAbs = m) :
    D.card ≤ 8 := by
  let f : GaussianInt × GaussianInt → GaussianInt := fun x => x.1 * x.2
  have coords (u : GaussianInt) (hu : u ∈ D.image f) :
      u.re.natAbs = l ∧ u.im.natAbs = m := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact habs x hx
  have hsign : (D.image f).card ≤ 4 := by
    let S := ({(l : ℤ), -(l : ℤ)} : Finset ℤ) ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)
    calc
      _ ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun u : GaussianInt => (u.re, u.im)) ?_ ?_
        · intro u hu
          obtain ⟨hr, hi⟩ := coords u hu
          simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton]
          rw [← hr, ← hi]
          exact ⟨Int.natAbs_eq u.re, Int.natAbs_eq u.im⟩
        · intro u _ v _ h
          exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      _ ≤ 4 := by
        unfold S
        rw [Finset.card_product]
        exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  rw [Finset.card_eq_sum_card_image f D]
  calc
    _ ≤ ∑ _u ∈ D.image f, 2 := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hcop : Nat.Coprime u.re.natAbs u.im.natAbs := by
        rw [(coords u hu).1, (coords u hu).2]; exact hc
      have hd : p ∣ gnorm u := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        change p ∣ gnorm (x.1 * x.2)
        rw [gnorm_mul, gnorm_eq_of_mem_prime_shell (hz x hx)]
        exact dvd_mul_left _ _
      exact (weightedBox_signedFiber_le D hz u).trans
        (primeFiber_card_eq_two hp hp4 hd (primitive_not_dvd hp hcop)).le
    _ ≤ 8 := by rw [Finset.sum_const, smul_eq_mul]; omega

/-- An arbitrary subset of the good factorizations at one prime, with the
lower radius and the sieve threshold both determined by the right endpoint. -/
lemma weightedBox_prime_le (X N' p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hpN : p ≤ N')
    (D : Finset (GaussianInt × GaussianInt))
    (hD : ∀ x ∈ D, x.1 ∈ ballSifted (X / N') N' ∧ x.2 ∈ oddEvenPrimes (p - 1) p ∧
      ¬ weightedBoxBad (x.1 * x.2)) :
    ∑ x ∈ D, vonMangoldt (x.1 * x.2).re.natAbs ≤ 8 * siftedSumDiv X p p := by
  let A := (admissiblePairs X).filter (fun a => p ∣ a.1 ^ 2 + a.2 ^ 2 ∧
    ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ a.1 ^ 2 + a.2 ^ 2)
  let F : GaussianInt × GaussianInt → ℕ × ℕ := fun x =>
    ((x.1 * x.2).re.natAbs, (x.1 * x.2).im.natAbs)
  have hmap : ∀ x ∈ D, F x ∈ A := by
    rintro ⟨w, z⟩ hx
    obtain ⟨hw, hz, hgood⟩ := hD (w, z) hx
    change w ∈ ballSifted (X / N') N' at hw
    change z ∈ oddEvenPrimes (p - 1) p at hz
    change ¬ weightedBoxBad (w * z) at hgood
    obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwG, hw2⟩ := Finset.mem_filter.mp hwB
    have hpar := (two_dvd_sub_one_iff (w * z)).mp
      (mul_two_dvd_sub_one hw2 (mem_oddEvenPrimes.mp hz).2.2.2.2)
    have hc : Nat.Coprime (w * z).re.natAbs (w * z).im.natAbs :=
      of_not_not fun hn => hgood (Or.inl hn)
    have hi : (w * z).im ≠ 0 := fun h => hgood (Or.inr (Or.inr h))
    have hnorm : (w * z).re.natAbs ^ 2 + (w * z).im.natAbs ^ 2 = gnorm w * p := by
      have h : ((w * z).re.natAbs : ℤ) ^ 2 + ((w * z).im.natAbs : ℤ) ^ 2 =
          (gnorm (w * z) : ℤ) := by rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
      rw [gnorm_mul, gnorm_eq_of_mem_prime_shell hz] at h
      exact_mod_cast h
    apply Finset.mem_filter.mpr
    dsimp only [F]
    rw [hnorm]
    refine ⟨mem_admissiblePairs.mpr ⟨by omega, by omega, by omega, by omega, hc, ?_⟩,
      dvd_mul_left _ _, ?_⟩
    · change (w * z).re.natAbs ^ 2 + (w * z).im.natAbs ^ 2 ≤ X
      rw [hnorm]
      exact (Nat.mul_le_mul (mem_gBall.mp hwG) hpN).trans (Nat.div_mul_le_self X N')
    · intro q hq hlt hd
      rcases hq.dvd_mul.mp hd with hwq | hpq
      · exact hs q hq (hlt.trans_le hpN) hwq
      · exact hlt.ne (((Nat.dvd_prime hp).mp hpq).resolve_left hq.ne_one)
  change ∑ x ∈ D, pairWeight (F x) ≤ 8 * ∑ a ∈ A, pairWeight a
  rw [← Finset.sum_fiberwise_of_maps_to' hmap pairWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pairWeight_nonneg a)
  have hc := (mem_admissiblePairs.mp (Finset.mem_filter.mp ha).1).2.2.2.2.1
  have hcard : (D.filter (fun x => F x = a)).card ≤ 8 := by
    refine weightedBox_fiber_le_eight hp hp4 (D.filter (fun x => F x = a))
      (fun x hx => (hD x (Finset.mem_filter.mp hx).1).2.1) hc ?_
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  exact_mod_cast hcard

/-- The lower weighted box inequality. The endpoint `p = N'` is included. -/
theorem weightedBox_sub_error_le_eight_mul (X N N' : ℕ) :
    let W := ballSifted (X / N') N'
    let Z := oddEvenPrimes N N'
    let P := (Finset.Ioc N N').filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    (∑ w ∈ W, ∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) - weightedBoxError X N N' ≤
      8 * ∑ p ∈ P, siftedSumDiv X p p := by
  intro W Z P
  let D := (W ×ˢ Z).filter (fun x => ¬ weightedBoxBad (x.1 * x.2))
  have hsub : (∑ w ∈ W, ∑ z ∈ Z, vonMangoldt (w * z).re.natAbs) -
      weightedBoxError X N N' = ∑ x ∈ D, vonMangoldt (x.1 * x.2).re.natAbs := by
    unfold D
    rw [Finset.sum_filter (s := W ×ˢ Z), Finset.sum_product]
    unfold weightedBoxError
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : weightedBoxBad (w * z) <;> simp [h]
  have hmap : ∀ x ∈ D, gnorm x.2 ∈ P := by
    intro x hx
    have hz := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    obtain ⟨_, hlo, hhi, hp, _⟩ := mem_oddEvenPrimes.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp,
      (oddEvenPrimes_gnorm_ge_five hz).2⟩
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : GaussianInt × GaussianInt => gnorm x.2) hmap, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hpI, hpr, hp4⟩ := Finset.mem_filter.mp hp
  refine weightedBox_prime_le X N' p hpr hp4 (Finset.mem_Ioc.mp hpI).2 _ ?_
  intro x hx
  obtain ⟨hxD, he⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxWZ, hg⟩ := Finset.mem_filter.mp hxD
  obtain ⟨hw, hz⟩ := Finset.mem_product.mp hxWZ
  obtain ⟨hprime, hlo, _, hnorm, hpar⟩ := mem_oddEvenPrimes.mp hz
  exact ⟨hw, mem_oddEvenPrimes.mpr ⟨hprime, by omega, he.le, hnorm, hpar⟩, hg⟩

end FouvryIwaniec1997.Density
end WeightedBoxSection

section BadFiberSection
/-! Exceptional lower-box products (§4 of fi335-precheck). The minimum prime
factor fixes a single shell even when the product is not primitive. We reuse
each shell's injection from WeightedBox and the divisor bound from Fiber. -/


open scoped Classical
open ArithmeticFunction GaussianChen

namespace FouvryIwaniec1997.Density

/-- The right endpoint is allowed: the sieve only excludes primes strictly
below the shell norm. -/
lemma weightedBox_mul_mem_minFac {X N N' : ℕ} {w z : GaussianInt}
    (hw : w ∈ ballSifted (X / N') N') (hz : z ∈ oddEvenPrimes N N') :
    w * z ∈ ballSifted X N ∧ (gnorm (w * z)).minFac = gnorm z := by
  obtain ⟨hwB, hs⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwG, hw2⟩ := Finset.mem_filter.mp hwB
  obtain ⟨_, hlo, hhi, hp, hz2⟩ := mem_oddEvenPrimes.mp hz
  have hrough (q : ℕ) (hq : q.Prime) (hlt : q < gnorm z) : ¬ q ∣ gnorm (w * z) := by
    rw [gnorm_mul]
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact hs q hq (hlt.trans_le hhi) h
    · exact hlt.ne (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one)
  have hd : gnorm z ∣ gnorm (w * z) := by rw [gnorm_mul]; exact dvd_mul_left _ _
  have hne : gnorm (w * z) ≠ 1 := fun he => hp.not_dvd_one (he ▸ hd)
  constructor
  · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_gBall.mpr ?_,
      mul_two_dvd_sub_one hw2 hz2⟩, fun q hq hlt => hrough q hq (hlt.trans hlo)⟩
    rw [gnorm_mul]
    exact (Nat.mul_le_mul (mem_gBall.mp hwG) hhi).trans (Nat.div_mul_le_self X N')
  · exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
      (le_of_not_gt fun h => hrough _ (Nat.minFac_prime hne) h (Nat.minFac_dvd _))

/-- Any family of lower-box decompositions of a fixed signed product has
at most four elements. No coprimality or squarefreeness is needed. -/
lemma weightedBox_fiber_le_four (X N N' : ℕ) (u : GaussianInt)
    (D : Finset (GaussianInt × GaussianInt))
    (hD : ∀ x ∈ D, x.1 ∈ ballSifted (X / N') N' ∧ x.2 ∈ oddEvenPrimes N N' ∧
      x.1 * x.2 = u) : D.card ≤ 4 := by
  by_cases h : D.Nonempty
  · obtain ⟨y, hy⟩ := h
    let p := (gnorm u).minFac
    have hshell (x : GaussianInt × GaussianInt) (hx : x ∈ D) :
        x.2 ∈ oddEvenPrimes (p - 1) p := by
      obtain ⟨hw, hz, he⟩ := hD x hx
      have hm := (weightedBox_mul_mem_minFac (X := X) hw hz).2
      rw [he] at hm
      change p = gnorm x.2 at hm
      obtain ⟨hprime, hlo, _, hp, hpar⟩ := mem_oddEvenPrimes.mp hz
      exact mem_oddEvenPrimes.mpr ⟨hprime, by omega, hm.ge, hp, hpar⟩
    have hyz := hshell y hy
    have hp : p.Prime := gnorm_eq_of_mem_prime_shell hyz ▸ (mem_oddEvenPrimes.mp hyz).2.2.2.1
    have hp4 : p % 4 = 1 := gnorm_eq_of_mem_prime_shell hyz ▸ (oddEvenPrimes_gnorm_ge_five hyz).2
    have hinj := weightedBox_signedFiber_le D hshell u
    have hfilter : D.filter (fun x => x.1 * x.2 = u) = D :=
      Finset.filter_eq_self.mpr fun x hx => (hD x hx).2.2
    rw [hfilter] at hinj
    exact hinj.trans (primeFiber_card_le_four hp hp4 u)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Coordinate bound as in FI TypeIIGrhDispersion, here using odd real part
and the exact lower-box radius rather than an enlarged radius. -/
private lemma weightedBox_weight_le_log {X N : ℕ} {u : GaussianInt}
    (hu : u ∈ ballSifted X N) : vonMangoldt u.re.natAbs ≤ Real.log X := by
  obtain ⟨hg, htwo⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
  have hn := mem_gBall.mp hg
  have hpar := (two_dvd_sub_one_iff u).mp htwo
  have hpos : 0 < u.re.natAbs := by omega
  have hs : (u.re.natAbs : ℤ) ^ 2 ≤ (X : ℤ) := by
    rw [Int.natAbs_sq]
    exact (le_add_of_nonneg_right (sq_nonneg u.im)).trans
      ((gnorm_eq_int u).symm.le.trans (by exact_mod_cast hn))
  have hs' : u.re.natAbs ^ 2 ≤ X := by exact_mod_cast hs
  have hle : u.re.natAbs ≤ X := by nlinarith
  exact vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle))

/-- Keeping the minimum-prime interval makes the charged sets disjoint
when summing over consecutive boxes. -/
theorem weightedBoxError_le_four_mul_log_minFac (X N N' : ℕ) :
    weightedBoxError X N N' ≤ 4 * Real.log X *
      ((((ballSifted X N).filter weightedBoxBad).filter
        (fun u => (gnorm u).minFac ∈ Finset.Ioc N N')).card : ℝ) := by
  let D := (ballSifted (X / N') N' ×ˢ oddEvenPrimes N N').filter
    (fun x => weightedBoxBad (x.1 * x.2))
  let U := ((ballSifted X N).filter weightedBoxBad).filter
    (fun u => (gnorm u).minFac ∈ Finset.Ioc N N')
  let f : GaussianInt × GaussianInt → GaussianInt := fun x => x.1 * x.2
  let wt : GaussianInt → ℝ := fun u => vonMangoldt u.re.natAbs
  have herr : weightedBoxError X N N' = ∑ x ∈ D, wt (f x) := by
    unfold D
    rw [Finset.sum_filter, Finset.sum_product]
    simp only [weightedBoxError, Finset.sum_filter, wt, f]
  have hmap : ∀ x ∈ D, f x ∈ U := by
    intro x hx
    obtain ⟨hxB, hbad⟩ := Finset.mem_filter.mp hx
    obtain ⟨hw, hz⟩ := Finset.mem_product.mp hxB
    obtain ⟨hu, hm⟩ := weightedBox_mul_mem_minFac (X := X) hw hz
    obtain ⟨_, hlo, hhi, _⟩ := mem_oddEvenPrimes.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, hbad⟩,
      Finset.mem_Ioc.mpr ⟨hlo.trans_eq hm.symm, hm.trans_le hhi⟩⟩
  rw [herr, ← Finset.sum_fiberwise_of_maps_to' hmap wt]
  calc
    _ ≤ ∑ _u ∈ U, 4 * Real.log X := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (D.filter (fun x => f x = u)).card ≤ 4 := by
        refine weightedBox_fiber_le_four X N N' u _ ?_
        intro x hx
        obtain ⟨hxD, he⟩ := Finset.mem_filter.mp hx
        obtain ⟨hw, hz⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hxD).1
        exact ⟨hw, hz, he⟩
      have huB := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      exact mul_le_mul (by exact_mod_cast hc) (weightedBox_weight_le_log huB)
        vonMangoldt_nonneg (by norm_num)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exceptional lower-box error charged to the rough signed points. -/
theorem weightedBoxError_le_four_mul_log (X N N' : ℕ) (_hN : 5 ≤ N) (_hNN' : N < N') :
    weightedBoxError X N N' ≤
      4 * Real.log X * (((ballSifted X N).filter weightedBoxBad).card : ℝ) := by
  refine (weightedBoxError_le_four_mul_log_minFac X N N').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg X))
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

end FouvryIwaniec1997.Density
end BadFiberSection

section BadCountSection
/-! Count nonprimitive rough points for §4 of fi335-precheck. Use the disk
estimate GaussianChen.gBall_card_approx after dividing both coordinates,
and the reciprocal-square telescoping argument of Anon12Density.InertTail
(its lemma is private). BadFiber's minimum-prime interval excludes units. -/


open scoped Classical
open GaussianChen

namespace FouvryIwaniec1997.Density

private lemma badCount_disk_le {X q : ℕ} (hq : 0 < q) (hsq : q ^ 2 ≤ X) :
    ((gBall (X / q ^ 2)).card : ℝ) ≤ 50 * (X : ℝ) * (1 / (q : ℝ) ^ 2) := by
  let M := X / q ^ 2
  have hM : (1 : ℝ) ≤ M := by
    exact_mod_cast (show 1 ≤ M from Nat.div_pos hsq (pow_pos hq 2))
  have hdiv : (M : ℝ) ≤ (X : ℝ) / (q : ℝ) ^ 2 := by
    rw [← Nat.cast_pow]
    exact Nat.cast_div_le
  have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) M)
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr hM)
  have hb := (abs_le.mp (gBall_card_approx M)).2
  calc
    ((gBall M).card : ℝ) ≤ 50 * (M : ℝ) := by linarith only [hM, hpi, hs, hb]
    _ ≤ 50 * ((X : ℝ) / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := by ring

/-- A rough nonprimitive point has a common rational prime divisor at
least N. This counts all such points, not only the ones in a single box. -/
theorem nonprimitive_ballSifted_card_le (X N : ℕ) (hN : 5 ≤ N) :
    (((ballSifted X N).filter (fun u => ¬ Nat.Coprime u.re.natAbs u.im.natAbs)).card : ℝ) ≤
      100 * (X : ℝ) / N := by
  let Q := (Finset.Ico N (X + N + 1)).filter fun q => q ^ 2 ≤ X
  let D := fun q : ℕ => (gBall (X / q ^ 2)).image (fun v => (q : GaussianInt) * v)
  have cover : (ballSifted X N).filter (fun u => ¬ Nat.Coprime u.re.natAbs u.im.natAbs) ⊆
      Q.biUnion D := by
    intro u hu
    obtain ⟨huB, hnc⟩ := Finset.mem_filter.mp hu
    obtain ⟨huO, hs⟩ := Finset.mem_filter.mp huB
    have hn := mem_gBall.mp (Finset.mem_filter.mp huO).1
    have hn0 : gnorm u ≠ 0 := by
      intro he
      apply hs 2 Nat.prime_two (by omega)
      rw [he]
      exact dvd_zero _
    obtain ⟨q, hp, hr, hi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨a, ha⟩ := Int.natCast_dvd.mpr hr
    obtain ⟨b, hb⟩ := Int.natCast_dvd.mpr hi
    let v : GaussianInt := ⟨a, b⟩
    have he : u = (q : GaussianInt) * v := by
      ext <;> simp [v, gmul_re, gmul_im, ha, hb]
    have hnq : gnorm u = q ^ 2 * gnorm v := by rw [he, gnorm_mul, gnorm_natCast]
    have hd : q ^ 2 ∣ gnorm u := ⟨gnorm v, hnq⟩
    have hdq : q ∣ gnorm u := (show q ∣ q ^ 2 by rw [sq]; exact dvd_mul_right _ _).trans hd
    have hlo : N ≤ q := le_of_not_gt fun h => hs q hp h hdq
    have hhi := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdq).trans hn
    have hsq := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hn
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hlo, by omega⟩, hsq⟩, Finset.mem_image.mpr ⟨v, mem_gBall.mpr ?_, he.symm⟩⟩
    apply (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr
    rw [mul_comm, ← hnq]
    exact hn
  have htail : ∑ q ∈ Finset.Ico N (X + N + 1), (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / (N : ℝ) := by
    let f := fun k : ℕ => -(2 / (k : ℝ))
    calc
      _ ≤ ∑ q ∈ Finset.Ico N (X + N + 1), (f (q + 1) - f q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hlo := (Finset.mem_Ico.mp hq).1
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        have hq0 : (0 : ℝ) < q := by linarith
        unfold f
        push_cast
        field_simp <;> linarith
      _ = f (X + N + 1) - f N := Finset.sum_Ico_sub f (by omega)
      _ ≤ _ := by
        have hf : f (X + N + 1) ≤ 0 := neg_nonpos.mpr (by positivity)
        unfold f at hf ⊢
        linarith
  calc
    _ ≤ ∑ q ∈ Q, ((D q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s := Q) (t := D))
    _ ≤ ∑ q ∈ Q, 50 * (X : ℝ) * (1 / (q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
      have hlo := (Finset.mem_Ico.mp hqI).1
      refine le_trans ?_ (badCount_disk_le (by omega) hsq)
      exact Nat.cast_le.mpr Finset.card_image_le
    _ ≤ ∑ q ∈ Finset.Ico N (X + N + 1), 50 * (X : ℝ) * (1 / (q : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 50 * (X : ℝ) * (2 / (N : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

/-- A primitive point on an axis has norm one, outside the minimum-prime
interval. Thus the signed nonprimitive count absorbs all charged points. -/
theorem weightedBoxError_le_log_mul_div (X N N' : ℕ) (_hX : 16 ≤ X) (hN : 5 ≤ N)
    (_hNN' : N < N') : weightedBoxError X N N' ≤ 400 * Real.log X * X / N := by
  have hsub : ((ballSifted X N).filter weightedBoxBad).filter
      (fun u => (gnorm u).minFac ∈ Finset.Ioc N N') ⊆
      (ballSifted X N).filter (fun u => ¬ Nat.Coprime u.re.natAbs u.im.natAbs) := by
    intro u hu
    obtain ⟨hub, hm⟩ := Finset.mem_filter.mp hu
    obtain ⟨huB, hbad⟩ := Finset.mem_filter.mp hub
    refine Finset.mem_filter.mpr ⟨huB, fun hc => ?_⟩
    have hpar := (two_dvd_sub_one_iff u).mp (Finset.mem_filter.mp (Finset.mem_filter.mp huB).1).2
    have hi : u.im = 0 := by
      rcases hbad with hnc | hr | hi
      · exact (hnc hc).elim
      · omega
      · exact hi
    have hr : u.re.natAbs = 1 := by simpa [hi] using hc.gcd_eq_one
    have hn : gnorm u = 1 := by
      have he := gnorm_eq_int u
      rw [← Int.natAbs_sq, hr, hi] at he
      norm_num at he
      exact_mod_cast he
    have hlo := (Finset.mem_Ioc.mp hm).1
    rw [hn, Nat.minFac_one] at hlo
    omega
  have hc := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  refine (weightedBoxError_le_four_mul_log_minFac X N N').trans ?_
  calc
    _ ≤ 4 * Real.log X * (100 * (X : ℝ) / N) :=
      mul_le_mul_of_nonneg_left (hc.trans (nonprimitive_ballSifted_card_le X N hN))
        (mul_nonneg (by norm_num) (Real.log_natCast_nonneg X))
    _ = _ := by ring

end FouvryIwaniec1997.Density
end BadCountSection

section BoxAssemblySection
/-! Algebraic interface between the two radii in the box comparison and the
outer Buchstab identity. All counts here are cast to reals. The box errors
are absolute errors, not relative errors in the number of surviving primes. -/

open Filter Topology Finset

namespace FouvryIwaniec1997.Density

/-- Convert the dispersion estimate centred at the finite sieve ratio into
an estimate centred at its limiting value. -/
lemma recenter_box {f count μ b err : ℝ} (hc : 0 ≤ count)
    (h : |f - μ * count| ≤ err) :
    |f - 2 * b * count| ≤ err + |μ - 2 * b| * count := by
  calc
    _ = |(f - μ * count) + (μ - 2 * b) * count| := by ring_nf
    _ ≤ |f - μ * count| + |(μ - 2 * b) * count| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg hc]; exact add_le_add_left h _

/-- Lower comparison uses the smaller radius. The error on the weighted
side is paid only here. The gap counts pairs, not image points. -/
lemma lower_box {a model c f b gap bad err : ℝ} (hb : 0 ≤ b)
    (hA : f - bad ≤ 8 * a) (hB : 2 * model ≤ c + gap)
    (hd : |f - 2 * b * c| ≤ err) :
    b / 2 * model - (err + bad + 2 * b * gap) / 8 ≤ a := by
  linarith only [hA, (abs_le.mp hd).1, mul_le_mul_of_nonneg_left hB hb]

/-- Upper comparison uses the larger radius. -/
lemma upper_box {a model c f b gap err : ℝ} (hb : 0 ≤ b)
    (hA : 8 * a ≤ f) (hB : c ≤ 2 * model + gap)
    (hd : |f - 2 * b * c| ≤ err) :
    a ≤ b / 2 * model + (err + 2 * b * gap) / 8 := by
  linarith only [hA, (abs_le.mp hd).2, mul_le_mul_of_nonneg_left hB hb]

/-- A single error budget for both radii, after summation over all boxes. -/
lemma sum_box_bounds {ι : Type*} (J : Finset ι) (A lo hi D : ι → ℝ) (b : ℝ)
    (h : ∀ j ∈ J, b / 2 * lo j - D j ≤ A j ∧ A j ≤ b / 2 * hi j + D j) :
    b / 2 * (∑ j ∈ J, lo j) - (∑ j ∈ J, D j) ≤ (∑ j ∈ J, A j) ∧
      (∑ j ∈ J, A j) ≤ b / 2 * (∑ j ∈ J, hi j) + (∑ j ∈ J, D j) := by
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j hj => (h j hj).1
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => (h j hj).2

/-- The middle sum is subtracted, so the upper comparison supplies the
lower bound on the actual prime sum. The endpoint error covers both the
thin strip and the omitted primes below the square-root cutoff. -/
lemma buchstab_two_radii {p a m b lo hi ml mh topL topH main eA eB eM eT : ℝ}
    (ha : |p - (a - m)| ≤ eA)
    (hl : |a - b / 2 * lo| ≤ eB) (hh : |a - b / 2 * hi| ≤ eB)
    (hml : b / 2 * ml - eM ≤ m) (hmh : m ≤ b / 2 * mh + eM)
    (hbl : topL = lo - ml) (hbh : topH = hi - mh)
    (htl : b / 2 * topL ≤ main + eT) (hth : main - eT ≤ b / 2 * topH) :
    |p - main| ≤ eA + eB + eM + eT := by
  rw [hbl] at htl
  rw [hbh] at hth
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1, (abs_le.mp hh).1, hmh, hth],
    by linarith only [(abs_le.mp ha).2, (abs_le.mp hl).2, hml, htl]⟩

end FouvryIwaniec1997.Density
end BoxAssemblySection

section BoxCompareSection
/-! Actual and model sums on the same half-open prime interval.
Use ratio hypotheses before taking integer quotients; no endpoint is discarded. -/

open scoped Classical
open ArithmeticFunction GaussianChen Finset

namespace FouvryIwaniec1997.Density
noncomputable section

def boxPrimes (N U : ℕ) : Finset ℕ :=
  (Ioc N U).filter (fun p => Nat.Prime p ∧ p % 4 = 1)

def actualBox (X N U : ℕ) : ℝ := ∑ p ∈ boxPrimes N U, siftedSumDiv X p p

def modelBox (Y N U : ℕ) : ℝ := ∑ p ∈ boxPrimes N U, ((ballSiftedDiv Y p p).card : ℝ)

def boxWeight (M t N U : ℕ) : ℝ :=
  ∑ w ∈ ballSifted M t, ∑ z ∈ oddEvenPrimes N U, vonMangoldt (w * z).re.natAbs

def boxSize (M t N U : ℕ) : ℝ :=
  ((oddEvenPrimes N U).card : ℝ) * (ballSifted M t).card

def boxGap (X N U : ℕ) : ℝ :=
  ((oddEvenPrimes N U).card : ℝ) * (modelBadQuotients (X / N) N U).card

lemma smaller_box_quotient {X Y N U p : ℕ} (hN : 0 < N) (hU : 0 < U)
    (hY : Y * U ≤ X * N) (hp : N ≤ p) : Y / p ≤ X / U := by
  apply (Nat.le_div_iff_mul_le hU).2
  refine Nat.le_of_mul_le_mul_right ?_ hN
  calc
    Y / p * U * N = Y / p * N * U := by ring
    _ ≤ Y / p * p * U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ ≤ Y * U := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ X * N := hY

lemma larger_box_quotient {X Y N U : ℕ} (hN : 0 < N) (hY : X * U ≤ Y * N) :
    X / N * U ≤ Y := by
  refine Nat.le_of_mul_le_mul_right ?_ hN
  calc
    X / N * U * N = X / N * N * U := by ring
    _ ≤ X * U := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ Y * N := hY

/-- Compare both radii with one common per-box discrepancy bound. -/
theorem actualBox_compare {X Ylo Yhi N U : ℕ} {b err : ℝ}
    (hN : 5 ≤ N) (hU : N < U) (hb : 0 ≤ b)
    (hlo : Ylo * U ≤ X * N) (hhi : X * U ≤ Yhi * N)
    (hdlo : |boxWeight (X / U) U N U - 2 * b * boxSize (X / U) U N U| ≤ err)
    (hdhi : |boxWeight (X / N) N N U - 2 * b * boxSize (X / N) N N U| ≤ err) :
    b / 2 * modelBox Ylo N U - (err + weightedBoxError X N U + 2 * b * boxGap X N U) / 8
      ≤ actualBox X N U ∧
    actualBox X N U ≤ b / 2 * modelBox Yhi N U + (err + 2 * b * boxGap X N U) / 8 := by
  have hn : 0 < N := by omega
  have hu := hn.trans hU
  have hq : ∀ p ∈ Ioc N U, Ylo / p ≤ X / U := fun p hp =>
    smaller_box_quotient hn hu hlo (mem_Ioc.mp hp).1.le
  constructor
  · refine lower_box hb (weightedBox_sub_error_le_eight_mul X N U) ?_ hdlo
    have h := two_mul_sum_ballSiftedDiv_le_modelBox Ylo (X / U) (X / N) N U
      (by omega) hq (Nat.div_le_div_left hU.le hn)
    dsimp only at h
    unfold modelBox boxPrimes boxSize boxGap
    exact_mod_cast h
  · refine upper_box hb (eight_mul_siftedSumDiv_le X N U hN hU) ?_ hdhi
    have h := modelBox_le_two_mul_sum_ballSiftedDiv Yhi (X / N) N U hN hU
      (larger_box_quotient hn hhi)
    unfold modelBox boxPrimes boxSize boxGap
    exact_mod_cast h

end
end FouvryIwaniec1997.Density
end BoxCompareSection

section GapCountSection
/-! Counts for the closed gap of ModelBox. We use the lattice bound and the
four-to-one shell identity of FI TypeIIGrhBase. The inert estimate adapts the
square cutoff and reciprocal-square telescoping argument of InertTail (its
helpers are private), here starting at N and including the right endpoint. -/


open scoped Classical BigOperators
open GaussianChen

namespace FouvryIwaniec1997.Density

private lemma gap_prime_le {M N q : ℕ} (hN : 5 ≤ N) (hq : Nat.Prime q)
    (hl : N ≤ q) (hu : q ≤ M) :
    (((oddEvenBall M).filter (fun w => q ∣ gnorm w)).card : ℝ) ≤
      if q % 4 = 1 then 80 * (M : ℝ) / N else 40 * (M : ℝ) / (q : ℝ) ^ 2 := by
  have ho : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hb := card_oddEvenBall_dvd_prime_le M q hq ho
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  by_cases h : q % 4 = 1
  · rw [if_pos h, mul_div_assoc] at hb
    rw [if_pos h]
    have hx : 1 ≤ (M : ℝ) / q := (one_le_div hq0).mpr (by exact_mod_cast hu)
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hx)
    have hpi := mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 2 by linarith [Real.pi_le_four])
      (show 0 ≤ (M : ℝ) / q by positivity)
    calc
      _ ≤ 80 * (M : ℝ) / q := by
        rw [mul_div_assoc]
        linarith only [hb, hs, hx, hpi]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hl)
  · rw [if_neg h] at hb ⊢
    by_cases hsq : q ^ 2 ≤ M
    · rw [if_pos hsq, mul_div_assoc] at hb
      have hx : 1 ≤ (M : ℝ) / (q : ℝ) ^ 2 :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hsq)
      have hs := Real.sqrt_le_self_iff.mpr (Or.inr hx)
      have hpi := mul_le_mul_of_nonneg_right (show Real.pi / 4 ≤ 1 by linarith [Real.pi_le_four])
        (show 0 ≤ (M : ℝ) / (q : ℝ) ^ 2 by positivity)
      rw [mul_div_assoc]
      linarith only [hb, hs, hx, hpi]
    · rw [if_neg hsq] at hb
      exact hb.trans (by positivity)

private lemma gap_sum_le (M N N' : ℕ) (hN : 5 ≤ N) (hM : N' ≤ M) :
    ((modelBadQuotients M N N').card : ℝ) ≤
      ∑ q ∈ (Finset.Icc N N').filter Nat.Prime,
        if q % 4 = 1 then 80 * (M : ℝ) / N else 40 * (M : ℝ) / (q : ℝ) ^ 2 := by
  let Q := (Finset.Icc N N').filter Nat.Prime
  let D := fun q : ℕ => (oddEvenBall M).filter fun w => q ∣ gnorm w
  have cover : modelBadQuotients M N N' ⊆ Q.biUnion D := by
    intro w hw
    obtain ⟨hwS, q, hq, hl, hu, hd⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, hq⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwS).1, hd⟩⟩
  calc
    _ ≤ ∑ q ∈ Q, ((D q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_biUnion_le (s := Q) (t := D))
    _ ≤ _ := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
      exact gap_prime_le hN hp hl (hu.trans hM)

/-- Closed interval bound, zero in particular when the gap has no primes. -/
theorem modelBadQuotients_card_le (M N N' : ℕ) (hN : 5 ≤ N) (_hNN' : N < N') (hM : N' ≤ M) :
    ((modelBadQuotients M N N').card : ℝ) ≤
      100 * (M : ℝ) / N * (((Finset.Icc N N').filter Nat.Prime).card : ℝ) := by
  refine (gap_sum_le M N N' hN hM).trans ?_
  calc
    _ ≤ ∑ _q ∈ (Finset.Icc N N').filter Nat.Prime, 100 * (M : ℝ) / N := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hl := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      split
      · exact div_le_div_of_nonneg_right (by gcongr <;> norm_num) hN0.le
      · have hsq : N ≤ q ^ 2 := by nlinarith [show 1 ≤ q by omega]
        calc
          _ ≤ 40 * (M : ℝ) / N :=
            div_le_div_of_nonneg_left (by positivity) hN0 (by exact_mod_cast hsq)
          _ ≤ _ := div_le_div_of_nonneg_right (by gcongr <;> norm_num) hN0.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma gap_tail_le {M N N' : ℕ} (hN : 5 ≤ N) (hNN' : N < N') :
    ∑ q ∈ (Finset.Icc N N').filter Nat.Prime, 40 * (M : ℝ) / (q : ℝ) ^ 2 ≤
      80 * (M : ℝ) / N := by
  have ht : ∑ q ∈ Finset.Icc N N', (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / (N : ℝ) := by
    calc
      _ ≤ ∑ q ∈ Finset.Icc N N', (-(2 / ((q + 1 : ℕ) : ℝ)) - -(2 / (q : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hl := (Finset.mem_Icc.mp hq).1
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
        have hq0 : (0 : ℝ) < q := by linarith
        push_cast
        field_simp <;> linarith
      _ = -(2 / ((N' + 1 : ℕ) : ℝ)) - -(2 / (N : ℝ)) :=
        Finset.sum_Icc_sub hNN'.le (fun q : ℕ => -(2 / (q : ℝ)))
      _ ≤ _ := by linarith [show 0 ≤ (2 : ℝ) / ((N' + 1 : ℕ) : ℝ) by positivity]
  calc
    _ ≤ ∑ q ∈ Finset.Icc N N', 40 * (M : ℝ) / (q : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 40 * (M : ℝ) * ∑ q ∈ Finset.Icc N N', (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 40 * (M : ℝ) * (2 / N) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- The lower endpoint and the entire inert tail each cost at most 80 M/N.
Only the split primes in the half-open shell need to be counted. -/
theorem modelBadQuotients_card_le_split (M N N' : ℕ) (hN : 5 ≤ N) (hNN' : N < N')
    (hM : N' ≤ M) :
    ((modelBadQuotients M N N').card : ℝ) ≤
      160 * (M : ℝ) / N + 20 * (M : ℝ) / N * ((oddEvenPrimes N N').card : ℝ) := by
  let Q := (Finset.Icc N N').filter Nat.Prime
  let P := (Finset.Ioc N N').filter (fun q => Nat.Prime q ∧ q % 4 = 1)
  have sub : Q.filter (fun q => q % 4 = 1) ⊆ insert N P := by
    intro q hq
    obtain ⟨hqQ, h4⟩ := Finset.mem_filter.mp hq
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    rcases hl.eq_or_lt with he | ht
    · exact Finset.mem_insert.mpr (Or.inl he.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ht, hu⟩, hp, h4⟩))
  have hc : ((Q.filter (fun q => q % 4 = 1)).card : ℝ) ≤ (P.card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_insert_le N P)
  have hz : ((oddEvenPrimes N N').card : ℝ) = 4 * (P.card : ℝ) := by
    exact_mod_cast oddEvenPrimes_card_eq_four_mul N N' (by omega)
  refine (gap_sum_le M N N' hN hM).trans ?_
  calc
    _ ≤ ∑ q ∈ Q, ((if q % 4 = 1 then 80 * (M : ℝ) / N else 0) +
          40 * (M : ℝ) / (q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases h : q % 4 = 1
      · rw [if_pos h, if_pos h]
        exact le_add_of_nonneg_right (by positivity)
      · simp [h]
    _ ≤ ((P.card : ℝ) + 1) * (80 * (M : ℝ) / N) + 80 * (M : ℝ) / N := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) (gap_tail_le hN hNN')
    _ = _ := by rw [hz]; ring

/-- A factored bound in terms of the Gaussian prime box alone. -/
theorem modelBadQuotients_card_le_oddEvenPrimes (M N N' : ℕ) (hN : 5 ≤ N) (hNN' : N < N')
    (hM : N' ≤ M) :
    ((modelBadQuotients M N N').card : ℝ) ≤
      200 * (M : ℝ) / N * (1 + ((oddEvenPrimes N N').card : ℝ)) := by
  refine (modelBadQuotients_card_le_split M N N' hN hNN' hM).trans ?_
  rw [mul_add, mul_one]
  gcongr <;> norm_num

end FouvryIwaniec1997.Density
end GapCountSection

section BudgetSection
/-! Fixed mesh parameter H ≥ A³ and lower exponent 1/A. Each interval costs
O(X / (A H log² X)); hence the sum over O(H log X) intervals is O(X/(A log X)).
Using the number of intervals avoids any uniform short-interval Mertens estimate. -/

namespace FouvryIwaniec1997.Density

/-- All parameters are real casts. Here M is the larger quotient radius,
n the cardinality of the Gaussian prime shell, L = log X. -/
theorem single_box_budget {X L A H N M n b err gap bad : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hA : 0 < A) (hH : A ^ 3 ≤ H)
    (hN : 0 < N) (hM : 0 ≤ M) (hn : 0 ≤ n) (hb : 0 ≤ b) (hb' : b ≤ 3 / 2)
    (hsize : M * N ≤ X) (hscale : H * L ≤ A * N)
    (hpr : n ≤ 8 * A * N / (H * L))
    (herr : err ≤ M * n / (A ^ 2 * L))
    (hgap : gap ≤ 200 * M / N * (1 + n) * n)
    (hbad : bad ≤ X / (A * H * L ^ 2)) :
    (err + bad + 2 * b * gap) / 8 ≤ 6000 * X / (A * H * L ^ 2) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hpn : 1 + n ≤ 9 * A * N / (H * L) := by
    rw [le_div_iff₀ (by positivity : 0 < H * L)]
    linarith only [hscale, (le_div_iff₀ (by positivity : 0 < H * L)).mp hpr]
  have hmn : M * n / (A ^ 2 * L) ≤ 8 * (X / (A * H * L ^ 2)) := by
    calc
      _ ≤ M * (8 * A * N / (H * L)) / (A ^ 2 * L) := by gcongr
      _ = 8 * (M * N / (A * H * L ^ 2)) := by field_simp
      _ ≤ _ := by gcongr
  have hg : gap ≤ 1800 * (M * n / (A ^ 2 * L)) := by
    calc
      _ ≤ _ := hgap
      _ ≤ 200 * M / N * (9 * A * N / (H * L)) * n := by gcongr
      _ ≤ 200 * M / N * (9 * A * N / (A ^ 3 * L)) * n := by gcongr
      _ = _ := by field_simp; ring
  have hbG : 2 * b * gap ≤ 3 * (1800 * (M * n / (A ^ 2 * L))) := by
    calc
      _ ≤ 2 * b * (1800 * (M * n / (A ^ 2 * L))) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hb']) (by positivity)
  rw [mul_div_assoc]
  have hz : 0 ≤ X / (A * H * L ^ 2) := by positivity
  linarith only [herr, hbad, hbG, hmn, hz]

/-- Summation of the uniform error, allowing the final box to go past the cutoff. -/
theorem sum_mesh_budget {X L A H : ℝ} {J : ℕ} (D : ℕ → ℝ)
    (hX : 0 < X) (hL : 0 < L) (hA : 0 < A) (hH : 0 < H)
    (hJ : (J : ℝ) ≤ 5 * H * L)
    (hD : ∀ j ∈ Finset.range J, D j ≤ 6000 * X / (A * H * L ^ 2)) :
    ∑ j ∈ Finset.range J, D j ≤ 30000 / A * (X / L) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range J, 6000 * X / (A * H * L ^ 2) := Finset.sum_le_sum hD
    _ = (J : ℝ) * (6000 * X / (A * H * L ^ 2)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 5 * H * L * (6000 * X / (A * H * L ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

end FouvryIwaniec1997.Density
end BudgetSection

section MeshSection
/-!
Integer boxes for the middle range of the FI density argument.
The fixed-grid precedent is FI97, TypeIIGrhBase (geomGrid) and TypeIIGrh
(first crossing). Here the denominator is variable and there is no minimum
step correction. The partition uses Mathlib's Finset.sum_Ioc_consecutive.
-/

namespace FouvryIwaniec1997.Density

open Finset

/-- The left endpoint is excluded and the next endpoint is included. -/
def mesh (H a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => mesh H a j + mesh H a j / H

@[simp] theorem mesh_zero (H a : ℕ) : mesh H a 0 = a := rfl

theorem mesh_succ (H a j : ℕ) :
    mesh H a (j + 1) = mesh H a j + mesh H a j / H := rfl

theorem mesh_le_succ (H a j : ℕ) : mesh H a j ≤ mesh H a (j + 1) := by
  rw [mesh_succ]
  exact Nat.le_add_right _ _

theorem le_mesh (H a j : ℕ) : a ≤ mesh H a j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (mesh_le_succ H a j)

theorem mesh_strictMono {H a : ℕ} (hH : 1 ≤ H) (ha : H ≤ a) :
    StrictMono (mesh H a) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [mesh_succ]
  exact Nat.lt_add_of_pos_right (Nat.div_pos (ha.trans (le_mesh H a j)) hH)

/-- The first crossing, including the case where the initial point suffices. -/
theorem exists_mesh_stop {H a : ℕ} (hH : 1 ≤ H) (ha : H ≤ a) (X : ℕ) :
    ∃ J : ℕ, X ≤ mesh H a J ∧ ∀ j < J, mesh H a j < X := by
  have hex : ∃ j : ℕ, X ≤ mesh H a j := ⟨X, (mesh_strictMono hH ha).id_le X⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => lt_of_not_ge (Nat.find_min hex hj)⟩

theorem mesh_stop_lt {H a X J : ℕ} (hmin : ∀ j < J, mesh H a j < X) (hJ : 0 < J) :
    mesh H a J < X + X / H := by
  obtain _ | j := J
  · omega
  have h := hmin j (Nat.lt_succ_self j)
  have hd : mesh H a j / H ≤ X / H := Nat.div_le_div_right h.le
  rw [mesh_succ]
  omega

/-- The endpoint ratio bound in cross-multiplied form. -/
theorem mesh_stop_mul_lt {H a X J : ℕ} (hH : 1 ≤ H)
    (hmin : ∀ j < J, mesh H a j < X) (hJ : 0 < J) :
    mesh H a J * H < X * (H + 1) := by
  calc
    _ < (X + X / H) * H := mul_lt_mul_of_pos_right (mesh_stop_lt hmin hJ) hH
    _ ≤ X * (H + 1) := by
      rw [add_mul, mul_add, mul_one]
      exact Nat.add_le_add le_rfl (Nat.div_mul_le_self X H)

/-- No growth hypothesis is needed: any repeated points give empty boxes. -/
theorem sum_mesh_Ioc {α : Type*} [AddCommMonoid α] (H a J : ℕ) (f : ℕ → α) :
    (∑ j ∈ range J, ∑ p ∈ Ioc (mesh H a j) (mesh H a (j + 1)), f p) =
      ∑ p ∈ Ico (a + 1) (mesh H a J + 1), f p := by
  rw [Finset.Ico_add_one_add_one_eq_Ioc]
  induction J with
  | zero =>
    have hempty : Ioc a a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      (not_lt_of_ge (Finset.mem_Ioc.mp hp).2) (Finset.mem_Ioc.mp hp).1
    rw [Finset.range_zero, Finset.sum_empty, mesh_zero, hempty, Finset.sum_empty]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    exact Finset.sum_Ioc_consecutive f (le_mesh H a j) (mesh_le_succ H a j)

theorem sum_mesh_Ioc_filter {α : Type*} [AddCommMonoid α] (H a J : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → α) :
    (∑ j ∈ range J, ∑ p ∈ Ioc (mesh H a j) (mesh H a (j + 1)) with P p, f p) =
      ∑ p ∈ Ico (a + 1) (mesh H a J + 1) with P p, f p := by
  simp_rw [Finset.sum_filter]
  exact sum_mesh_Ioc H a J (fun p => if P p then f p else 0)

/-- Both radius comparisons only need the upper bound on the step ratio. -/
theorem radius_bounds_of_mul_le {H N N' : ℕ} (hH : 1 ≤ H)
    (hs : N' * H ≤ N * (H + 1)) (X : ℕ) :
    X * H / (H + 1) * N' ≤ X * N ∧ X * N' ≤ (X + X / H + 1) * N := by
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ hH
    calc
      _ = X * H / (H + 1) * (N' * H) := mul_assoc _ _ _
      _ ≤ X * H / (H + 1) * (N * (H + 1)) := Nat.mul_le_mul_left _ hs
      _ = X * H / (H + 1) * (H + 1) * N := by ring
      _ ≤ X * H * N := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = X * N * H := by ring
  · refine Nat.le_of_mul_le_mul_right ?_ hH
    calc
      _ = X * (N' * H) := mul_assoc _ _ _
      _ ≤ X * (N * (H + 1)) := Nat.mul_le_mul_left _ hs
      _ = (X * H + X) * N := by ring
      _ ≤ (X * H + H * (X / H + 1)) * N :=
        Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.lt_mul_div_succ X hH).le)
      _ = (X + X / H + 1) * N * H := by ring

theorem mesh_radius_bounds {H : ℕ} (hH : 1 ≤ H) (a j X : ℕ) :
    X * H / (H + 1) * mesh H a (j + 1) ≤ X * mesh H a j ∧
      X * mesh H a (j + 1) ≤ (X + X / H + 1) * mesh H a j := by
  refine radius_bounds_of_mul_le hH ?_ X
  rw [mesh_succ, add_mul, mul_add, mul_one]
  exact Nat.add_le_add le_rfl (Nat.div_mul_le_self _ _)

/-- Writing M = N + q, we have M ≤ 3 H q, so log M - log N ≥ q / M ≥ 1 / (3 H). -/
private theorem mesh_log_step {H N : ℕ} (hH : 1 ≤ H) (hN : H ≤ N) :
    1 ≤ 3 * (H : ℝ) * (Real.log ((N + N / H : ℕ) : ℝ) - Real.log N) := by
  let M := N + N / H
  have hM : M ≤ 3 * H * (N / H) := by
    have hf := Nat.lt_mul_div_succ N hH
    rw [mul_add, mul_one] at hf
    have h₁ : H ≤ H * (N / H) := by
      simpa only [mul_one] using Nat.mul_le_mul_left H (show 1 ≤ N / H from Nat.div_pos hN hH)
    have h₂ : N / H ≤ H * (N / H) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (N / H) hH
    rw [mul_assoc]
    dsimp only [M]
    omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M from (hH.trans hN).trans (Nat.le_add_right N (N / H)))
  have hl := Real.log_le_sub_one_of_pos (div_pos hn hm)
  rw [Real.log_div hn.ne' hm.ne'] at hl
  change 1 ≤ 3 * (H : ℝ) * (Real.log M - Real.log N)
  calc
    (1 : ℝ) ≤ (3 * (H : ℝ) * ((M : ℝ) - N)) / M := by
      have hd : (M : ℝ) - N = ((N / H : ℕ) : ℝ) := by
        dsimp only [M]
        rw [Nat.cast_add, add_sub_cancel_left]
      rw [le_div_iff₀ hm, one_mul, hd]
      exact_mod_cast hM
    _ = 3 * (H : ℝ) * (1 - (N : ℝ) / M) := by
      rw [mul_div_assoc, sub_div, div_self hm.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)

theorem mesh_index_le_log {H a : ℕ} (hH : 1 ≤ H) (ha : H ≤ a) (j : ℕ) :
    (j : ℝ) ≤ 3 * (H : ℝ) * Real.log (mesh H a j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, mesh_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hH.trans ha))
  | succ j ih =>
    have hs := mesh_log_step hH (ha.trans (le_mesh H a j))
    rw [Nat.cast_succ, mesh_succ]
    linarith only [ih, hs]

/-- For X ≥ 2, the one extra step costs at most 2 H log X. -/
theorem mesh_length_le {H a X J : ℕ} (hH : 1 ≤ H) (ha : H ≤ a) (hX : 1 < X)
    (hmin : ∀ j < J, mesh H a j < X) :
    (J : ℝ) ≤ 5 * (H : ℝ) * Real.log X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X from hX)
  have hlog : 1 / 2 ≤ Real.log X := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h₂
    exact le_trans (by linarith only [h₂]) (Real.log_le_log (by norm_num) hx)
  have hcost : 1 ≤ 2 * (H : ℝ) * Real.log X := by
    have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hp := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (H : ℝ) by positivity)
    linarith only [hh, hp]
  cases J with
  | zero => rw [Nat.cast_zero]; linarith only [hcost]
  | succ j =>
    have hn : 0 < mesh H a j := hH.trans (ha.trans (le_mesh H a j))
    have hle := Real.log_le_log (show (0 : ℝ) < mesh H a j by exact_mod_cast hn)
      (show (mesh H a j : ℝ) ≤ X by exact_mod_cast (hmin j (Nat.lt_succ_self j)).le)
    have hj := (mesh_index_le_log hH ha j).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
    rw [Nat.cast_succ]
    linarith only [hj, hcost]

end FouvryIwaniec1997.Density
end MeshSection

section MeshTransferSection
/-! Sum the two one-sided estimates on the integer mesh. The Buchstab
interval ends just after the last included prime candidate, not at it. -/

open scoped Classical
open Finset Real
namespace FouvryIwaniec1997.Density
noncomputable section

def actualBand (X z w : ℕ) : ℝ :=
  ∑ p ∈ (Ico z w).filter (fun p => Nat.Prime p ∧ p % 4 = 1), siftedSumDiv X p p

def modelBand (Y z w : ℕ) : ℝ :=
  ∑ p ∈ (Ico z w).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
    ((ballSiftedDiv Y p p).card : ℝ)

def BoxBound (X Ylo Yhi N U H : ℕ) (A b : ℝ) : Prop :=
  b / 2 * modelBox Ylo N U - 6000 * X / (A * H * log X ^ 2) ≤ actualBox X N U ∧
  actualBox X N U ≤ b / 2 * modelBox Yhi N U + 6000 * X / (A * H * log X ^ 2)

theorem mesh_transfer {X Ylo Yhi H a J : ℕ} {A b : ℝ}
    (hx : 1 < X) (hh : 1 ≤ H) (ha : H ≤ a) (hA : 0 < A)
    (hj : ∀ j < J, mesh H a j < X)
    (hbox : ∀ j < J, BoxBound X Ylo Yhi (mesh H a j) (mesh H a (j+1)) H A b) :
    b / 2 * modelBand Ylo (a+1) (mesh H a J + 1) - 30000 / A * (X / log X) ≤
      actualBand X (a+1) (mesh H a J + 1) ∧
    actualBand X (a+1) (mesh H a J + 1) ≤
      b / 2 * modelBand Yhi (a+1) (mesh H a J + 1) + 30000 / A * (X / log X) := by
  let D := fun _ : ℕ => 6000 * (X : ℝ) / (A * H * log X ^ 2)
  have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hx)
  have herr := sum_mesh_budget D (Nat.cast_pos.mpr (show 0 < X by omega)) hl hA
    (Nat.cast_pos.mpr (show 0 < H by omega)) (mesh_length_le hh ha hx hj) (fun _ _ => le_rfl)
  have hs := sum_box_bounds (range J)
    (fun j => actualBox X (mesh H a j) (mesh H a (j+1)))
    (fun j => modelBox Ylo (mesh H a j) (mesh H a (j+1)))
    (fun j => modelBox Yhi (mesh H a j) (mesh H a (j+1))) D b
    (fun j h => hbox j (mem_range.mp h))
  have hm (Y : ℕ) : (∑ j ∈ range J, modelBox Y (mesh H a j) (mesh H a (j+1))) =
      modelBand Y (a+1) (mesh H a J + 1) :=
    sum_mesh_Ioc_filter H a J (fun p => Nat.Prime p ∧ p % 4 = 1)
      (fun p => ((ballSiftedDiv Y p p).card : ℝ))
  have hw : (∑ j ∈ range J, actualBox X (mesh H a j) (mesh H a (j+1))) =
      actualBand X (a+1) (mesh H a J + 1) :=
    sum_mesh_Ioc_filter H a J (fun p => Nat.Prime p ∧ p % 4 = 1) (fun p => siftedSumDiv X p p)
  rw [hm Ylo, hm Yhi, hw] at hs
  exact ⟨(sub_le_sub le_rfl herr).trans hs.1, hs.2.trans (add_le_add le_rfl herr)⟩

end
end FouvryIwaniec1997.Density
end MeshTransferSection

section MeshCrossingSection
open Filter

namespace FouvryIwaniec1997.Density

/-- Stop at the first mesh point reaching the upper power cutoff. The preceding
points satisfy the window bounds, and even the overshoot stays below √(X/2). -/
theorem eventually_mesh_crossing {A : ℝ} {H : ℕ} (ha : 100 ≤ A) (hh : 1 ≤ H) :
    ∀ᶠ X : ℕ in atTop,
      let a := ⌊(X : ℝ) ^ (1 / A)⌋₊
      ∃ J : ℕ, H ≤ a ∧ 5 ≤ a ∧ (X : ℝ) ^ (1 / (2 * A)) ≤ (a : ℝ) ∧
        (∀ j < J, mesh H a j < X ∧
          (mesh H a j : ℝ) * (X : ℝ) ^ (1 / (2 * A)) ≤ Real.sqrt X) ∧
        (X : ℝ) ^ (1 / 2 - 1 / A) ≤ (mesh H a J : ℝ) ∧
        mesh H a J ≤ Nat.sqrt (X / 2) := by
  have hA : 0 < A := by linarith only [ha]
  have he : 1 / A ≤ 1 / (4 : ℝ) := by
    rw [div_le_iff₀ hA]
    linarith only [ha]
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / (2 * A))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (2 * A))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 5),
    ht.eventually (eventually_ge_atTop (H : ℝ))] with X hX ht5 htH
  let t := (X : ℝ) ^ (1 / (2 * A))
  let u := (X : ℝ) ^ (1 / A)
  let a := ⌊u⌋₊
  let y := (X : ℝ) ^ (1 / 2 - 1 / A)
  change 5 ≤ t at ht5
  change (H : ℝ) ≤ t at htH
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := zero_lt_one.trans_le hx
  have hsq : t * t = u := by
    unfold t u
    rw [← Real.rpow_add hx0, mul_comm (2 : ℝ) A, ← div_div, add_halves]
  have ht1 : t + 1 ≤ u := by
    rw [← hsq]
    nlinarith only [ht5, sq_nonneg (t - 1)]
  have hta : t ≤ (a : ℝ) := by
    have hu : u < (a : ℝ) + 1 := Nat.lt_floor_add_one u
    linarith only [ht1, hu]
  have hHa : H ≤ a := Nat.cast_le.mp (htH.trans hta)
  have h5a : 5 ≤ a := by exact_mod_cast ht5.trans hta
  have hy : 0 ≤ y := (Real.rpow_pos_of_pos hx0 _).le
  have hprod : y * u = Real.sqrt X := by
    unfold y u
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.sqrt_eq_rpow]
  obtain ⟨J, hstop, hmin⟩ := exists_mesh_stop hh hHa ⌈y⌉₊
  have hbefore : ∀ j < J, (mesh H a j : ℝ) < y := fun j hj => Nat.lt_ceil.mp (hmin j hj)
  have hlast : (mesh H a J : ℝ) ≤ 2 * y := by
    cases J with
    | zero =>
      rw [mesh_zero]
      have huy : u ≤ y := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [he])
      have hu : 0 ≤ u := by linarith only [ht1, ht5]
      exact (Nat.floor_le hu).trans (by linarith only [huy, hy])
    | succ j =>
      have hd : ((mesh H a j / H : ℕ) : ℝ) ≤ mesh H a j := Nat.cast_le.mpr (Nat.div_le_self _ _)
      rw [mesh_succ, Nat.cast_add]
      linarith only [hd, hbefore j (Nat.lt_succ_self j)]
  have hend : mesh H a J ≤ Nat.sqrt (X / 2) := by
    have htwice : 2 * (mesh H a J : ℝ) ≤ Real.sqrt X := by
      rw [← hprod]
      have hu4 : 4 ≤ u := by linarith only [ht5, ht1]
      linarith only [hlast, mul_le_mul_of_nonneg_left hu4 hy]
    have hs := pow_le_pow_left₀ (by positivity) htwice 2
    rw [Real.sq_sqrt hx0.le] at hs
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    have h : (mesh H a J : ℝ) ^ 2 * 2 ≤ X := by
      nlinarith only [hs, sq_nonneg (mesh H a J : ℝ)]
    exact_mod_cast h
  refine ⟨J, hHa, h5a, hta, ?_, (Nat.le_ceil y).trans (Nat.cast_le.mpr hstop), hend⟩
  intro j hj
  have hJX : mesh H a J ≤ X := hend.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
  refine ⟨(hmin j hj).trans_le (hstop.trans hJX), ?_⟩
  have htu : t ≤ u := by linarith only [ht1]
  have ht0 : 0 ≤ t := by linarith only [ht5]
  exact (mul_le_mul (hbefore j hj).le htu ht0 hy).trans hprod.le

end FouvryIwaniec1997.Density
end MeshCrossingSection
