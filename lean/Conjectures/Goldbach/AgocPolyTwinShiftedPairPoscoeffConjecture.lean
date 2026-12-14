import Mathlib

namespace TwinSplit
open Finset Polynomial

def hits (L p : ℕ) (x : ℤ) : Finset ℕ :=
  (range L).filter fun i => (p : ℤ) ∣ x + 2310 * i

lemma countHits {p : ℕ} (hp : p.Prime) (h : 12 ≤ p) (L : ℕ) (x : ℤ) :
    (hits L p x).card ≤ L / p + 1 := by
  have hc : p.Coprime 2310 := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [show 2310 = 2 * 3 * 5 * 7 * 11 by decide]
    simp only [hp.dvd_mul]
    rintro ((((a | a) | a) | a) | a) <;> have := Nat.le_of_dvd (by decide) a <;> omega
  rw [← card_range (L / p + 1)]
  apply card_le_card_of_injOn (fun i => i / p)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hi).1).le))
  · intro i hi j hj he
    change i / p = j / p at he
    have hm : i ≡ j [MOD p] := by
      apply Nat.ModEq.cancel_left_of_coprime hc
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd]
      push_cast
      have hd := dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
      simpa only [add_sub_add_left_eq_sub] using hd
    have hi' := Nat.mod_add_div i p
    rw [show i % p = j % p from hm, he, Nat.mod_add_div] at hi'
    exact hi'.symm

lemma boundTerm {p L : ℕ} (hp : 12 ≤ p) :
    ((↑(L / p + 1) : ℚ)) ^ 2 ≤
      (2 * (L : ℚ)^2 / ((p : ℚ)-1) - 2 * (L : ℚ)^2 / p) + 2 := by
  have h : (12 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℚ) < p := by linarith
  have h2 : (0 : ℚ) < (p : ℚ)-1 := by linarith
  have hdiv : (↑(L / p) : ℚ) ≤ (L : ℚ) / p := by
    rw [le_div_iff₀ h1]
    exact_mod_cast Nat.div_mul_le_self L p
  push_cast
  calc
    _ ≤ ((L : ℚ) / p + 1)^2 := by gcongr
    _ ≤ 2 * ((L : ℚ) / p)^2 + 2 := by nlinarith [sq_nonneg ((L : ℚ) / p - 1)]
    _ ≤ _ := by
      apply add_le_add_left
      field_simp
      nlinarith [sq_nonneg (L : ℚ)]

def bad (L p : ℕ) (x y : ℤ) : Finset (ℕ × ℕ) :=
  if p.Prime then hits L p x ×ˢ hits L p y else ∅

lemma fewBad {L M : ℕ} (hL : 100000 ≤ L) (hM : 12 ≤ M) (hm : M ≤ 2500 * L)
    (x y : ℤ) :
    2 * ((Ico 12 M).biUnion fun p => bad L p x y).card < L * L := by
  let F : ℕ → ℚ := fun k => -(2 * (L : ℚ)^2 / ((k : ℚ) - 1))
  have bound : ∀ p ∈ Ico 12 M, ((bad L p x y).card : ℚ) ≤ F (p+1) - F p + 2 := by
    intro p hp
    have hp' := (mem_Ico.mp hp).1
    have hc : (bad L p x y).card ≤ (L / p + 1)^2 := by
      unfold bad
      split
      next h =>
        rw [card_product, sq]
        exact Nat.mul_le_mul (countHits h hp' L x) (countHits h hp' L y)
      next => simp
    apply le_trans (b := ((↑(L / p + 1) : ℚ))^2) (by exact_mod_cast hc)
    simpa [F, sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using
      (boundTerm (L := L) hp')
  have hsum := sum_le_sum bound
  rw [sum_add_distrib, sum_Ico_sub F hM, sum_const, nsmul_eq_mul, Nat.card_Ico] at hsum
  have hcard : (((Ico 12 M).biUnion fun p => bad L p x y).card : ℚ) ≤
      ∑ p ∈ Ico 12 M, ((bad L p x y).card : ℚ) := by
    exact_mod_cast (card_biUnion_le (s := Ico 12 M) (t := fun p => bad L p x y))
  have hm' : ((M - 12 : ℕ) : ℚ) ≤ 2500 * (L : ℚ) := by
    exact_mod_cast (Nat.sub_le M 12).trans hm
  have hL' : (100000 : ℚ) ≤ L := by exact_mod_cast hL
  have hM' : (12 : ℚ) ≤ M := by exact_mod_cast hM
  have hF : F M ≤ 0 := by
    have : (0 : ℚ) < M - (1 : ℚ) := by linarith
    exact neg_nonpos.mpr (by positivity)
  have h12 : F 12 = -(2 * (L : ℚ)^2 / 11) := by norm_num [F]
  rw [h12] at hsum
  have H : (2 : ℚ) * (((Ico 12 M).biUnion fun p => bad L p x y).card : ℚ) <
      (L : ℚ) * L := by nlinarith
  exact_mod_cast H

lemma avoid {L M : ℕ} (hL : 100000 ≤ L) (hM : 12 ≤ M) (hm : M ≤ 2500 * L)
    (x y a b : ℤ) :
    ∃ i < L, ∃ j < L, ∀ p : ℕ, p.Prime → 12 ≤ p → p < M →
      (¬ ((p : ℤ) ∣ x + 2310 * i ∧ (p : ℤ) ∣ y + 2310 * j)) ∧
      (¬ ((p : ℤ) ∣ a - (x + 2310 * i) ∧ (p : ℤ) ∣ b - (y + 2310 * j))) := by
  let B := fun u v => (Ico 12 M).biUnion fun p => bad L p u v
  have hs : ¬ range L ×ˢ range L ⊆ B x y ∪ B (x-a) (y-b) := by
    intro hs
    have hh := (card_le_card hs).trans (card_union_le _ _)
    rw [card_product, card_range] at hh
    have hx : 2 * (B x y).card < L * L := fewBad hL hM hm x y
    have hy : 2 * (B (x-a) (y-b)).card < L * L := fewBad hL hM hm _ _
    omega
  obtain ⟨⟨i,j⟩, hij, hne⟩ := Set.not_subset.mp hs
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  refine ⟨i, mem_range.mp hi, j, mem_range.mp hj, ?_⟩
  intro p hp hp₀ hpM
  have hb : ∀ u v : ℤ, (p : ℤ) ∣ u + 2310 * i → (p : ℤ) ∣ v + 2310 * j →
      (i,j) ∈ B u v := by
    intro u v hu hv
    refine mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨hp₀,hpM⟩, ?_⟩
    rw [bad, ite_eq_left hp]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi,hu⟩, mem_filter.mpr ⟨hj,hv⟩⟩
  constructor
  · rintro ⟨hx, hy⟩
    exact hne (mem_union_left _ (hb _ _ hx hy))
  · rintro ⟨hx, hy⟩
    apply hne
    apply mem_union_right
    apply hb
    · rw [show x - a + 2310 * (i : ℤ) = -(a - (x + 2310 * i)) by ring]
      exact dvd_neg.mpr hx
    · rw [show y - b + 2310 * (j : ℤ) = -(b - (y + 2310 * j)) by ring]
      exact dvd_neg.mpr hy

end TwinSplit
namespace TwinSplit

def chooseR (b p : ℤ) := if p ∣ b-1 then (2 : ℤ) else 1

lemma safe {b z p : ℤ} (hp : 2 < p) (hc : p ∣ z - chooseR b p) :
    (¬ p ∣ z) ∧ (¬ p ∣ b - z) := by
  have h1 : ¬ p ∣ (1 : ℤ) := fun h => by have := Int.le_of_dvd (by decide) h; omega
  have h2 : ¬ p ∣ (2 : ℤ) := fun h => by have := Int.le_of_dvd (by decide) h; omega
  unfold chooseR at hc
  split at hc
  next h =>
    constructor
    · intro hz
      exact h2 (by simpa using dvd_sub hz hc)
    · intro hz
      have ht : p ∣ b - 2 := by simpa using dvd_add hz hc
      exact h1 (by simpa using dvd_sub h ht)
  next h =>
    constructor
    · intro hz
      exact h1 (by simpa using dvd_sub hz hc)
    · intro hz
      exact h (by simpa using dvd_add hz hc)

set_option maxHeartbeats 600000 in
lemma lead (b : ℤ) :
    ∃ y : ℤ, 1 ≤ y ∧ y ≤ 2310 ∧ ∀ j : ℕ,
      let z := y + 2310*j
      ¬ 2 ∣ z ∧ ¬ 3 ∣ z ∧ ¬ 5 ∣ z ∧ ¬ 7 ∣ z ∧ ¬ 11 ∣ z ∧
      ¬ 3 ∣ b-z ∧ ¬ 5 ∣ b-z ∧ ¬ 7 ∣ b-z ∧ ¬ 11 ∣ b-z := by
  let v := 1155 + 1540 * chooseR b 3 + 1386 * chooseR b 5 +
    330 * chooseR b 7 + 210 * chooseR b 11
  refine ⟨v % 2310, ?_, by omega, ?_⟩
  · have h : v % 2 = 1 := by unfold v; omega
    omega
  intro j
  dsimp only
  have h3 := safe (b := b) (z := v % 2310 + 2310 * j) (p := 3)
    (by decide) (by unfold v; omega)
  have h5 := safe (b := b) (z := v % 2310 + 2310 * j) (p := 5)
    (by decide) (by unfold v; omega)
  have h7 := safe (b := b) (z := v % 2310 + 2310 * j) (p := 7)
    (by decide) (by unfold v; omega)
  have h11 := safe (b := b) (z := v % 2310 + 2310 * j) (p := 11)
    (by decide) (by unfold v; omega)
  exact ⟨by unfold v; omega, h3.1,h5.1,h7.1,h11.1,h3.2,h5.2,h7.2,h11.2⟩

lemma lower (a : ℤ) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ 2310 ∧ ∀ i : ℕ,
      let z := x + 2310*i
      3 ∣ z ∧ 5 ∣ z ∧ 7 ∣ a-z ∧ 11 ∣ a-z ∧ ¬ 2 ∣ a-z := by
  refine ⟨(1695 * (a - 77) - 1) % 2310 + 1, ?_, by omega, ?_⟩
  · omega
  intro i
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma constPart (a : ℤ) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ 1334025 ∧
      3 ∣ x ∧ ¬ (3:ℤ)^2 ∣ x ∧ 5 ∣ x+1 ∧ ¬ (5:ℤ)^2 ∣ x+1 ∧
      7 ∣ a-x ∧ ¬ (7:ℤ)^2 ∣ a-x ∧ 11 ∣ a-x+1 ∧ ¬ (11:ℤ)^2 ∣ a-x+1 := by
  refine ⟨(557326 * 129 + 776700 * (a - 252) - 1) % 1334025 + 1, by omega, by omega, ?_⟩
  norm_num
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
end TwinSplit

namespace TwinSplit

def Clean (u v : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u → (p : ℤ) ∣ v → False

lemma small (p : ℕ) (hp : p.Prime) (hlt : p < 12) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> norm_num at *

lemma ltLimit {p : ℕ} {a b u v : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hua : u < a) (hvb : v < b) (pu : (p : ℤ) ∣ u) (pv : (p : ℤ) ∣ v) :
    p < (min a b).toNat := by
  have := Int.le_of_dvd hu pu
  have := Int.le_of_dvd hv pv
  omega

lemma pair {a b : ℤ} (ha : 250000000 ≤ a) (hb : 250000000 ≤ b) :
    ∃ u v : ℤ, 1 ≤ u ∧ u < a ∧ 1 ≤ v ∧ v < b ∧
      3 ∣ u ∧ 5 ∣ u ∧ 7 ∣ a-u ∧ 11 ∣ a-u ∧
      ¬ 3 ∣ v ∧ ¬ 5 ∣ v ∧ ¬ 7 ∣ b-v ∧ ¬ 11 ∣ b-v ∧
      Clean u v ∧ Clean (a-u) (b-v) := by
  let M := (min a b).toNat
  let L := (M-1) / 2310
  have hM : 250000000 ≤ M := by unfold M; omega
  have hL : 100000 ≤ L := by unfold L; omega
  have hm : M ≤ 2500 * L := by unfold L; omega
  obtain ⟨x,hx,hx',hxz⟩ := lower a
  obtain ⟨y,hy,hy',hyz⟩ := lead b
  obtain ⟨i,hi,j,hj,havoid⟩ := avoid hL (by omega : 12 ≤ M) hm x y a b
  let u := x + 2310*(i:ℤ)
  let v := y + 2310*(j:ℤ)
  have hu : 0 < u := by unfold u; omega
  have hv : 0 < v := by unfold v; omega
  have hua : u < a := by unfold u; unfold L M at hi; omega
  have hvb : v < b := by unfold v; unfold L M at hj; omega
  obtain ⟨h3,h5,h7,h11,h2⟩ := hxz i
  obtain ⟨e2,e3,e5,e7,e11,f3,f5,f7,f11⟩ := hyz j
  refine ⟨u,v,hu,hua,hv,hvb,h3,h5,h7,h11,e3,e5,f7,f11,?_,?_⟩
  · intro p hp pu pv
    by_cases h : 12 ≤ p
    · exact (havoid p hp h (ltLimit hu hv hua hvb pu pv)).1 ⟨pu,pv⟩
    rcases small p hp (by omega) with rfl|rfl|rfl|rfl|rfl
    · exact e2 pv
    · exact e3 pv
    · exact e5 pv
    · exact e7 pv
    · exact e11 pv
  · intro p hp pu pv
    by_cases h : 12 ≤ p
    · have hpm : p < M := ltLimit (by omega : 0 < a-u) (by omega : 0 < b-v)
        (by omega : a-u < a) (by omega : b-v < b) pu pv
      exact (havoid p hp h hpm).2 ⟨pu,pv⟩
    rcases small p hp (by omega) with rfl|rfl|rfl|rfl|rfl
    · exact h2 pu
    · exact f3 pv
    · exact f5 pv
    · exact f7 pv
    · exact f11 pv
end TwinSplit
namespace TwinSplit
open Polynomial Finset

lemma primitiveOfClean {f : ℤ[X]} {n : ℕ}
    (h : Clean (f.coeff 1) (f.coeff n)) : f.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd hn
  have hd : (p : ℤ) ∣ r := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpr)
  have hc := (C_dvd_iff_dvd_coeff r f).mp hr
  exact h p hp (hd.trans (hc 1)) (hd.trans (hc n))

lemma eisen {f : ℤ[X]} {p : ℤ} {n : ℕ} (hn : 2 ≤ n) (hd : f.natDegree = n)
    (hp : Prime p) (hc : Clean (f.coeff 1) (f.coeff n))
    (hl : ¬ p ∣ f.coeff n) (hm : ∀ k : ℕ, 0 < k → k < n → p ∣ f.coeff k)
    (h0 : p ∣ f.coeff 0) (h2 : ¬ p^2 ∣ f.coeff 0) : Irreducible f := by
  have he : f.IsEisensteinAt (Ideal.span {p}) := by
    constructor
    · rw [leadingCoeff, hd, Ideal.mem_span_singleton]
      exact hl
    · intro k hk
      rw [Ideal.mem_span_singleton]
      by_cases h : k = 0
      · exact h ▸ h0
      · exact hm k (by omega) (by omega)
    · rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact he.irreducible ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    (primitiveOfClean hc) (by omega)

lemma twins {f : ℤ[X]} {p q : ℤ} {n : ℕ} (hn : 2 ≤ n) (hd : f.natDegree = n)
    (hp : Prime p) (hq : Prime q) (hc : Clean (f.coeff 1) (f.coeff n))
    (hl : ¬ p ∣ f.coeff n) (hl' : ¬ q ∣ f.coeff n)
    (hm : ∀ k : ℕ, 0 < k → k < n → p ∣ f.coeff k ∧ q ∣ f.coeff k)
    (h0 : p ∣ f.coeff 0) (h2 : ¬ p^2 ∣ f.coeff 0)
    (h0' : q ∣ f.coeff 0 + 1) (h2' : ¬ q^2 ∣ f.coeff 0 + 1) :
    Irreducible f ∧ Irreducible (f + 1) := by
  refine ⟨eisen hn hd hp hc hl (fun k h h' => (hm k h h').1) h0 h2, ?_⟩
  have hpos : ∀ k : ℕ, 0 < k → (f+1).coeff k = f.coeff k := by
    intro k hk
    rw [coeff_add, coeff_one, ite_eq_right hk.ne', add_zero]
  have hz : (f+1).coeff 0 = f.coeff 0 + 1 := by rw [coeff_add, coeff_one, ite_eq_left rfl]
  have hdeg : (f+1).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [hpos k (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
    · rw [hpos n (by omega)]
      exact fun h => hl (h.symm ▸ dvd_zero _)
  apply eisen hn hdeg hq
  · rwa [hpos 1 (by decide), hpos n (by omega)]
  · rwa [hpos n (by omega)]
  · intro k h h'
    rw [hpos k h]
    exact (hm k h h').2
  · rwa [hz]
  · rwa [hz]

noncomputable def buildPoly (s : ℕ → ℤ) (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), monomial i (s i)

lemma buildCoeff (s : ℕ → ℤ) (n k : ℕ) :
    (buildPoly s n).coeff k = if k ≤ n then s k else 0 := by
  rw [buildPoly, finsetSum_coeff]
  simp only [coeff_monomial_apply, sum_ite_eq', mem_range, Nat.lt_succ_iff]

end TwinSplit
open TwinSplit Polynomial

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AgocPolyTwinShiftedPairPoscoeffConjecture : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    ∃ H₀ : ℕ, ∀ f : Polynomial ℤ,
      f.natDegree = n →
      (∀ k : ℕ, k ≤ n → (H₀ : ℤ) ≤ f.coeff k) →
      ∃ g h : Polynomial ℤ,
        g.natDegree = n ∧ h.natDegree = n ∧
        (∀ k : ℕ, k ≤ n → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
        Irreducible g ∧ Irreducible (g + 1) ∧
        Irreducible h ∧ Irreducible (h + 1) ∧
        g + h = f) := by
  intro n hn
  refine ⟨250000000, ?_⟩
  intro f hf h
  have lb : ∀ k : ℕ, k ≤ n → 250000000 ≤ f.coeff k := h
  obtain ⟨u,v,hu,hua,hv,hvb,u3,u5,u7,u11,v3,v5,v7,v11,cg,ch⟩ :=
    pair (lb 1 (by omega)) (lb n le_rfl)
  obtain ⟨w,hw,hw',w3,ww3,w5,ww5,w7,ww7,w11,ww11⟩ := constPart (f.coeff 0)
  choose t ht ht' htdiv using fun k : ℕ => lower (f.coeff k)
  let s := fun k : ℕ => if k = 0 then w else if k = n then v else if k = 1 then u else t k
  let g := buildPoly s n
  let r := f - g
  have gk : ∀ k : ℕ, k ≤ n → g.coeff k = s k := by
    intro k hk
    rw [show g = buildPoly s n from rfl, buildCoeff, ite_eq_left hk]
  have rk : ∀ k : ℕ, r.coeff k = f.coeff k - g.coeff k := fun k => coeff_sub _ _ _
  have g0 : g.coeff 0 = w := by rw [gk 0 (by omega)]; simp [s]
  have g1 : g.coeff 1 = u := by rw [gk 1 (by omega)]; simp [s, show 1 ≠ n by omega]
  have gn : g.coeff n = v := by rw [gk n le_rfl]; simp [s, show n ≠ 0 by omega]
  have pos : ∀ k : ℕ, k ≤ n → 1 ≤ g.coeff k ∧ 1 ≤ r.coeff k := by
    intro k hk
    rw [rk, gk k hk]
    have hk' := lb k hk
    have htk := ht k
    have htk' := ht' k
    unfold s
    split_ifs with h0 hN h1
    · omega
    · subst k; omega
    · subst k; omega
    · omega
  have gle : g.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    exact (buildCoeff s n k).trans (ite_eq_right (by omega))
  have gd : g.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero gle (by rw [gn]; omega)
  have rd : r.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [rk, coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k), sub_zero]
    · rw [rk, gn]; omega
  have mid : ∀ k : ℕ, 0 < k → k < n →
      (3 ∣ g.coeff k ∧ 5 ∣ g.coeff k) ∧ (7 ∣ r.coeff k ∧ 11 ∣ r.coeff k) := by
    intro k hk hkn
    rw [rk]
    by_cases h1 : k = 1
    · subst k; rw [g1]; exact ⟨⟨u3,u5⟩,u7,u11⟩
    · rw [gk k hkn.le]
      simp only [s, ite_eq_right hk.ne', ite_eq_right hkn.ne, ite_eq_right h1]
      obtain ⟨a,b,c,d,_⟩ := htdiv k 0
      simpa using And.intro (And.intro a b) (And.intro c d)
  have eg : Irreducible g ∧ Irreducible (g + 1) := by
    apply twins (p := 3) (q := 5) hn gd (by norm_num) (by norm_num)
    · rwa [g1, gn]
    · rwa [gn]
    · rwa [gn]
    · exact fun k hk hkn => (mid k hk hkn).1
    · rwa [g0]
    · rwa [g0]
    · rwa [g0]
    · rwa [g0]
  have er : Irreducible r ∧ Irreducible (r + 1) := by
    apply twins (p := 7) (q := 11) hn rd (by norm_num) (by norm_num)
    · rwa [rk, rk, g1, gn]
    · rwa [rk, gn]
    · rwa [rk, gn]
    · exact fun k hk hkn => (mid k hk hkn).2
    · rwa [rk, g0]
    · rwa [rk, g0]
    · rwa [rk, g0]
    · rwa [rk, g0]
  exact ⟨g,r,gd,rd,pos,eg.1,eg.2,er.1,er.2,by unfold r; abel⟩
