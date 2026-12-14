import Mathlib

/-! Definitions for the positive coefficient problem and its binary polynomial sieve. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

abbrev F := ZMod 2
abbrev R := Polynomial F

def Good (f : Polynomial ℤ) (n : ℕ) : Prop :=
  f.natDegree = n ∧ ∀ k : ℕ, k ≤ n → 3 ≤ f.coeff k

def Split (f : Polynomial ℤ) (n : ℕ) : Prop :=
  ∃ g h : Polynomial ℤ,
    g.natDegree = n ∧ h.natDegree = n ∧
    (∀ k : ℕ, k ≤ n → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
    Irreducible g ∧ Irreducible h ∧ g + h = f

def ofCoeffs (n : ℕ) (u : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ range (n+1), monomial k (u k)

def red (f : Polynomial ℤ) : R := f.map (Int.castRingHom F)

def monics (n : ℕ) : Finset R :=
  univ.image fun v : Fin n → F =>
    X ^ n + ∑ i : Fin n, monomial (i : ℕ) (v i)

def primes (n : ℕ) : Finset R := by
  classical
  exact (monics n).filter Irreducible

def phi3 : R := X ^ 2 + X + 1

def smallMod : R := (X + 1)^2 * phi3

def edge0 (f : Polynomial ℤ) : ℤ := if Even (f.coeff 0) then 1 else 2

def edgeN (f : Polynomial ℤ) (n : ℕ) : ℤ :=
  if Even (f.coeff n) then (if Even (f.coeff 0) then 3 else 1) else 2

def liftAt (f : Polynomial ℤ) (n : ℕ) (G : R) (k : ℕ) : ℤ :=
  if k = 0 then edge0 f else if k = n then edgeN f n else
    if (f.coeff k : F) = G.coeff k then 2 else 1

def liftH (f : Polynomial ℤ) (n : ℕ) (G : R) : Polynomial ℤ := ofCoeffs n (liftAt f n G)

def badRev (H : R) : Prop := ∃ P : R, P ∣ H ∧ P.reverse = P ∧
  0 < P.natDegree ∧ Even P.natDegree

def Usable (f : Polynomial ℤ) (n : ℕ) (G : R) : Prop :=
  G ∈ primes n ∧ ¬badRev (red f - G) ∧ (liftH f n G).eval (-1) ≠ 0 ∧
    (edge0 f = 2 → edgeN f n = 2 → (liftH f n G).reverse ≠ liftH f n G)

end PosSplit

end

/-! Linear tests for the change in the alternating sum of a lift. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

def revSum (n : ℕ) (A : R) : R := A + reflect n A

def tag (n : ℕ) (Δ A : R) : F :=
  ∑ i ∈ Icc 1 ((n-1)/2), Δ.coeff i * (revSum n A).coeff i

def askTag (n : ℕ) (Δ A : R) : F :=
  1 + tag n Δ A + (if Even n then ∑ i ∈ Icc 1 ((n-1)/2), Δ.coeff i else 0)

end PosSplit

end

/-! Coefficient and degree lemmas for the two finite polynomial constructions. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

def makeMonic (n : ℕ) (v : Fin n → F) : R :=
  X^n + ∑ i : Fin n, monomial (i : ℕ) (v i)

theorem coeff_makeMonic (n : ℕ) (v : Fin n → F) (k : ℕ) :
    (makeMonic n v).coeff k = if h : k < n then v ⟨k,h⟩ else if k = n then 1 else 0 := by
  rw [makeMonic, coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases h : k < n
  · rw [dite_eq_left h, ite_eq_right h.ne, zero_add, sum_eq_single (⟨k,h⟩ : Fin n)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [hne]
    · simp
  · rw [dite_eq_right h, sum_eq_zero, add_zero]
    intro i _
    have hne : i.val ≠ k := by omega
    simp [hne]

theorem makeMonic_monic (n : ℕ) (v : Fin n → F) :
    (makeMonic n v).Monic ∧ (makeMonic n v).natDegree = n := by
  have he : (makeMonic n v).coeff n = 1 := by simp [coeff_makeMonic]
  have h : (makeMonic n v).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by simp [he])
    intro k hk
    simp [coeff_makeMonic, not_lt.mpr hk.le, hk.ne']
  refine ⟨?_, h⟩
  change (makeMonic n v).coeff (makeMonic n v).natDegree = _
  rwa [h]

@[simp] theorem mem_monics {G : R} {n : ℕ} : G ∈ monics n ↔ G.Monic ∧ G.natDegree = n := by
  constructor
  · intro hg
    obtain ⟨v,_,rfl⟩ := mem_image.mp hg
    exact makeMonic_monic n v
  · rintro ⟨hm,hd⟩
    refine mem_image.mpr ⟨fun i => G.coeff i, mem_univ _, ?_⟩
    change makeMonic n _ = G
    ext k
    rw [coeff_makeMonic]
    split_ifs with hl he
    · rfl
    · exact (he.symm ▸ (show G.coeff n = 1 by rwa [← hd] : G.coeff n = 1)).symm
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

@[simp] theorem mem_primes {G : R} {n : ℕ} : G ∈ primes n ↔ G ∈ monics n ∧ Irreducible G := by
  classical
  exact mem_filter

@[simp] theorem coeff_ofCoeffs (n : ℕ) (u : ℕ → ℤ) {k : ℕ} (hk : k ≤ n) :
    (ofCoeffs n u).coeff k = u k := by
  simp [ofCoeffs, Finsupp.single_apply, hk]

theorem natDegree_ofCoeffs {n : ℕ} {u : ℕ → ℤ} (hu : u n ≠ 0) :
    (ofCoeffs n u).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    (by simpa only [coeff_ofCoeffs n u le_rfl] using hu)
  intro k hk
  simp [ofCoeffs, Finsupp.single_apply, hk.not_ge]

@[simp] theorem coeff_red (f : Polynomial ℤ) (k : ℕ) : (red f).coeff k = (f.coeff k : F) := by
  simp [red]

@[simp] theorem coeff_liftH (f : Polynomial ℤ) (n : ℕ) (G : R) {k : ℕ} (hk : k ≤ n) :
    (liftH f n G).coeff k = liftAt f n G k := coeff_ofCoeffs n _ hk

end PosSplit

end

/-! Passing from binary irreducibility to a positive decomposition over the integers. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

/-- A reduction preserving degree detects irreducibility of a primitive polynomial.
The reduction map need not be injective. -/
theorem irreducible_of_map {K : Type*} [Field K] {g : Polynomial ℤ} (φ : ℤ →+* K)
    (hp : g.IsPrimitive) (hd : (g.map φ).natDegree = g.natDegree)
    (hi : Irreducible (g.map φ)) : Irreducible g := by
  refine ⟨fun hu => hi.not_isUnit (hu.map (mapRingHom φ)), ?_⟩
  intro p q he
  have hpq : p ≠ 0 ∧ q ≠ 0 := mul_ne_zero_iff.mp (he ▸ hp.ne_zero)
  have hm : g.map φ = p.map φ * q.map φ := by rw [he, Polynomial.map_mul]
  have hx : (p.map φ).natDegree + (q.map φ).natDegree ≥ p.natDegree + q.natDegree := by
    rw [← natDegree_mul hpq.1 hpq.2, ← he, ← hd, hm]
    exact natDegree_mul_le
  have hpm : (p.map φ).natDegree ≤ p.natDegree := natDegree_map_le
  have hqm : (q.map φ).natDegree ≤ q.natDegree := natDegree_map_le
  rcases hi.isUnit_or_isUnit hm with h | h
  · have hp0 := natDegree_eq_zero_of_isUnit h
    have hpC := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    left
    rw [hpC]
    exact isUnit_C.mpr (hp _ ⟨q, by rw [← hpC, he]⟩)
  · have hq0 := natDegree_eq_zero_of_isUnit h
    have hqC := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
    right
    rw [hqC]
    exact isUnit_C.mpr (hp _ ⟨p, by rw [← hqC, he, mul_comm]⟩)

/-- If reduction modulo two is nonzero, a nonunit common divisor of the coefficients
forces any positive coefficient at most five to be exactly three or five and itself
to divide every coefficient. -/
private theorem small_common_divisor {g : Polynomial ℤ} {k : ℕ}
    (hp : ¬g.IsPrimitive) (hr : red g ≠ 0) (hlo : 1 ≤ g.coeff k) (hhi : g.coeff k ≤ 5) :
    (g.coeff k = 3 ∨ g.coeff k = 5) ∧ ∀ j, g.coeff k ∣ g.coeff j := by
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hp
  push Not at hp
  obtain ⟨d, hd, hnu⟩ := hp
  have hdvd (j : ℕ) : |d| ∣ g.coeff j :=
    (abs_dvd _ _).mpr ((C_dvd_iff_dvd_coeff _ _).mp hd j)
  have hu : |d| ≠ 1 := mt Int.isUnit_iff_abs_eq.mpr hnu
  have ho : ¬(2 : ℤ) ∣ |d| := by
    intro he
    have h2 := (C_dvd_iff_dvd_coeff 2 g).mpr (fun j => he.trans (hdvd j))
    obtain ⟨q, hq⟩ := h2
    apply hr
    rw [red, hq, Polynomial.map_mul, Polynomial.map_C]
    have hz : Int.castRingHom F 2 = 0 := by decide
    rw [hz, C_0, zero_mul]
  have hlow := abs_nonneg d
  have hup := Int.le_of_dvd (show 0 < g.coeff k by omega) (hdvd k)
  have hd' : |d| = 3 ∨ |d| = 5 := by omega
  have he : g.coeff k = |d| := by
    have h := hdvd k
    rcases hd' with h3 | h5
    · rw [h3] at h
      omega
    · rw [h5] at h
      omega
  rw [he]
  exact ⟨hd', hdvd⟩

/-- An irreducible summand with positive complementary coefficients, for which
only the primitivity of the complementary polynomial remains to be proved. -/
structure Candidate (f : Polynomial ℤ) (n : ℕ) (h : Polynomial ℤ) : Prop where
  deg : h.natDegree = n
  coeff : ∀ k ≤ n, 1 ≤ h.coeff k ∧ h.coeff k < f.coeff k
  irred : Irreducible h
  red_deg : (red (f-h)).natDegree = n
  red_irred : Irreducible (red (f-h))

namespace Candidate

variable {f h H : Polynomial ℤ} {n : ℕ}

theorem split (a : Candidate f n h) (hf : Good f n) (hp : (f-h).IsPrimitive) :
    Split f n := by
  have hd : (f-h).natDegree = n := by
    apply le_antisymm
    · exact (natDegree_sub_le _ _).trans (max_le hf.1.le a.deg.le)
    · exact a.red_deg.symm.le.trans (natDegree_map_le (f := Int.castRingHom F))
  refine ⟨f-h, h, hd, a.deg, ?_, ?_, a.irred, sub_add_cancel _ _⟩
  · intro k hk
    have hpos := a.coeff k hk
    rw [coeff_sub]
    omega
  · exact irreducible_of_map (Int.castRingHom F) hp (a.red_deg.trans hd.symm) a.red_irred

theorem split_one (a : Candidate f n h) (hf : Good f n)
    (hu : ∃ i, f.coeff i - h.coeff i = 1) : Split f n := by
  obtain ⟨i, hi⟩ := hu
  apply a.split hf
  intro d hd
  have hdi := (C_dvd_iff_dvd_coeff _ _).mp hd i
  rw [coeff_sub, hi] at hdi
  exact isUnit_of_dvd_one hdi

/-- Two distinct, coefficientwise adjacent candidates suffice when one coefficient
of the target is small. This works for arbitrary fixed endpoint choices. -/
theorem split_two (a : Candidate f n h) (b : Candidate f n H)
    (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6)
    (hne : h ≠ H) (hclose : ∀ k ≤ n, |h.coeff k - H.coeff k| ≤ 1) : Split f n := by
  by_cases hp : (f-h).IsPrimitive
  · exact a.split hf hp
  by_cases hq : (f-H).IsPrimitive
  · exact b.split hf hq
  obtain ⟨k, hk, hsmall⟩ := hs
  have ha := a.coeff k hk
  have hb := b.coeff k hk
  obtain ⟨hx, hxd⟩ := small_common_divisor (k := k) hp a.red_irred.ne_zero
    (by rw [coeff_sub]; omega) (by rw [coeff_sub]; omega)
  obtain ⟨hy, hyd⟩ := small_common_divisor (k := k) hq b.red_irred.ne_zero
    (by rw [coeff_sub]; omega) (by rw [coeff_sub]; omega)
  have he : (f-h).coeff k = (f-H).coeff k := by
    have hc := abs_le.mp (hclose k hk)
    rw [coeff_sub] at hx hy
    rw [coeff_sub, coeff_sub]
    omega
  rw [← he] at hyd
  exfalso
  apply hne
  ext j
  by_cases hj : j ≤ n
  · have hc := abs_le.mp (hclose j hj)
    have hd := dvd_sub (hxd j) (hyd j)
    rw [coeff_sub f h j, coeff_sub f H j] at hd
    rcases hx with h3 | h5
    · rw [h3] at hd
      omega
    · rw [h5] at hd
      omega
  · rw [coeff_eq_zero_of_natDegree_lt (a.deg.trans_lt (lt_of_not_ge hj)),
        coeff_eq_zero_of_natDegree_lt (b.deg.trans_lt (lt_of_not_ge hj))]

end Candidate
end PosSplit

end

/-! Turning the alternating-sum obstruction into a Hamming weight condition. -/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset

/-- Flip each interior bit by the parity of the target coefficient and its position. -/
def maskedBit (f : Polynomial ℤ) (G : R) (i : ℕ) : F :=
  G.coeff i + ((f.coeff i : F) + (i : F))

private theorem signed_bit (x y : F) (i : ℕ) :
    (if y = x then (2 : ℤ) else 1) * (-1)^i =
      (if Even i then 2 else -1) - ((x + (y + (i : F))).val : ℤ) := by
  have h2 : (2 : F) = 0 := by decide
  by_cases he : Even i
  · have hi : (i : F) = 0 := by
      obtain ⟨j, rfl⟩ := he
      rw [Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [ite_eq_left he, hi, he.neg_one_pow]
    decide +revert
  · have ho := Nat.not_even_iff_odd.mp he
    have hi : (i : F) = 1 := by
      obtain ⟨j, rfl⟩ := ho
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, zero_add, Nat.cast_one]
    rw [ite_eq_right he, hi, ho.neg_one_pow]
    decide +revert

/-- The alternating sum is a constant, independent of the choice of G, minus
the number of ones among the masked interior coefficients. -/
theorem eval_neg_one_masked (f : Polynomial ℤ) {n : ℕ} (hn : 2 ≤ n) (G : R) :
    (liftH f n G).eval (-1) =
      edge0 f + edgeN f n * (-1)^n + (∑ i ∈ Ico 1 n, if Even i then (2 : ℤ) else -1) -
        ∑ i ∈ Ico 1 n, ((maskedBit f G i).val : ℤ) := by
  have ht : Ico 0 n = insert 0 (Ico 1 n) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  have h0 : 0 ∉ Ico 1 n := by simp
  have hsum : (∑ i ∈ Ico 1 n, liftAt f n G i * (-1)^i) =
      (∑ i ∈ Ico 1 n, if Even i then (2 : ℤ) else -1) -
        ∑ i ∈ Ico 1 n, ((maskedBit f G i).val : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hin⟩ := mem_Ico.mp hi
    rw [liftAt, ite_eq_right (show i ≠ 0 by omega), ite_eq_right hin.ne]
    exact signed_bit _ _ i
  rw [liftH, ofCoeffs, eval_finsetSum]
  simp only [eval_monomial]
  rw [sum_range_succ, ← Nat.Ico_zero_eq_range n, ht, sum_insert h0, hsum]
  have hl : liftAt f n G 0 = edge0 f := by simp [liftAt]
  have hr : liftAt f n G n = edgeN f n := by simp [liftAt, show n ≠ 0 by omega]
  rw [hl, hr, pow_zero, mul_one]
  omega

theorem eval_mask (f : Polynomial ℤ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ b : Fin (n-1) → F, ∃ k : ℕ, k ≤ n - 1 ∧
      ∀ G : R, (liftH f n G).eval (-1) = 0 →
        (∑ i : Fin (n-1), (G.coeff (i.val+1) + b i).val) = k := by
  let b : Fin (n-1) → F := fun i => (f.coeff (i.val+1) : F) + ((i.val+1 : ℕ) : F)
  let w : R → ℕ := fun G => ∑ i : Fin (n-1), (G.coeff (i.val+1) + b i).val
  refine ⟨b, ?_⟩
  have hw (G : R) : (w G : ℤ) = ∑ i ∈ Ico 1 n, ((maskedBit f G i).val : ℤ) := by
    rw [sum_Ico_eq_sum_range]
    simp only [add_comm 1]
    change ((∑ i : Fin (n-1), (maskedBit f G (i.val+1)).val : ℕ) : ℤ) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => (maskedBit f G (i+1)).val), Nat.cast_sum]
  by_cases hx : ∃ J : R, (liftH f n J).eval (-1) = 0
  · obtain ⟨J, hJ⟩ := hx
    refine ⟨w J, ?_, ?_⟩
    · calc
        w J ≤ ∑ _i : Fin (n-1), (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.le_of_lt_succ (ZMod.val_lt _)
        _ = n-1 := by simp
    · intro G hG
      change w G = w J
      rw [eval_neg_one_masked f hn, ← hw] at hG hJ
      omega
  · exact ⟨0, Nat.zero_le _, fun G hG => (hx ⟨G,hG⟩).elim⟩

end PosSplit.Hamming

end

noncomputable section
namespace PosSplit
open Polynomial Finset

open scoped Classical

def pairBase (n : ℕ) (a b : R) :=
  (primes n).filter fun G => smallMod ∣ G - a ∨ smallMod ∣ G - b

@[simp] theorem mem_pairBase {n : ℕ} {a b G : R} :
    G ∈ pairBase n a b ↔ G ∈ primes n ∧ (smallMod ∣ G - a ∨ smallMod ∣ G - b) :=
  mem_filter

end PosSplit

end

/-! Reduction of the positive lift with prescribed ends. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

theorem natDegree_liftH (f : Polynomial ℤ) (n : ℕ) (G : R) :
    (liftH f n G).natDegree = n := by
  apply natDegree_ofCoeffs
  unfold liftAt edge0 edgeN
  split_ifs <;> decide

theorem binary_cases (x : F) : x = 0 ∨ x = 1 := by revert x; decide

theorem prime_zero {G : R} {n : ℕ} (hn : 2 ≤ n) (hG : G ∈ primes n) : G.coeff 0 = 1 := by
  rcases binary_cases (G.coeff 0) with h | h
  · have hx := irreducible_X.dvd_symm (mem_primes.mp hG).2 (X_dvd_iff.mpr h)
    have he := natDegree_le_of_dvd hx X_ne_zero
    rw [natDegree_X, (mem_monics.mp (mem_primes.mp hG).1).2] at he
    omega
  · exact h

theorem even_cast (x : ℤ) : Even x ↔ (x : F) = 0 := by
  rw [even_iff_two_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem edge0_cast (f : Polynomial ℤ) : (edge0 f : F) = (f.coeff 0 : F) - 1 := by
  simp only [edge0, even_cast]
  rcases binary_cases (f.coeff 0 : F) with h|h <;> rw [h] <;> decide

theorem edgeN_cast (f : Polynomial ℤ) (n : ℕ) :
    (edgeN f n : F) = (f.coeff n : F) - 1 := by
  simp only [edgeN, even_cast]
  rcases binary_cases (f.coeff n : F) with h|h <;> rcases binary_cases (f.coeff 0 : F) with h0|h0 <;> rw [h, h0] <;> decide

theorem red_liftH {f : Polynomial ℤ} {n : ℕ} {G : R} (hn : 2 ≤ n) (hf : Good f n)
    (hG : G ∈ primes n) : red (liftH f n G) = red f - G := by
  obtain ⟨hm, hd⟩ := mem_monics.mp (mem_primes.mp hG).1
  ext k
  rw [coeff_red, coeff_sub, coeff_red]
  by_cases hk : k ≤ n
  · rw [coeff_liftH f n G hk, liftAt]
    by_cases hk₀ : k = 0
    · rw [ite_eq_left hk₀, hk₀, prime_zero hn hG, edge0_cast]
    rw [ite_eq_right hk₀]
    by_cases hkn : k = n
    · have he : G.coeff n = 1 := by rwa [← hd]
      rw [ite_eq_left hkn, hkn, he, edgeN_cast]
    rw [ite_eq_right hkn]
    rcases binary_cases (f.coeff k : F) with h|h <;>
      rcases binary_cases (G.coeff k) with e|e <;> rw [h,e] <;> decide
  · have he := lt_of_not_ge hk
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_liftH]),
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < k by rwa [hf.1]),
      coeff_eq_zero_of_natDegree_lt (show G.natDegree < k by rwa [hd])]
    simp

end PosSplit

end

/-! A symmetric change of binary coefficients can force at least one
of two lifts to have nonzero alternating sum. -/

noncomputable section
namespace PosSplit
open Polynomial Finset PosSplit.Hamming

private theorem sum_pairs {n : ℕ} (hn : 2 ≤ n) (u : ℕ → ℤ)
    (hc : Even n → u (n/2) = 0) :
    ∑ i ∈ Ico 1 n, u i = ∑ i ∈ Icc 1 ((n-1)/2), (u i + u (n-i)) := by
  let b := (n-1)/2
  have hmid : ∑ i ∈ Ico (b+1) (n-b), u i = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    dsimp [b] at hi1 hi2
    rw [show i = n/2 by omega]
    exact hc (Nat.even_iff.mpr (by omega))
  have hleft : Icc 1 ((n-1)/2) = Ico 1 (b+1) := by
    ext i
    simp only [mem_Icc, mem_Ico, b]
    omega
  have hright : ∑ i ∈ Ico (n-b) n, u i = ∑ i ∈ Ico 1 (b+1), u (n-i) := by
    apply sum_bij' (fun i _ => n-i) (fun i _ => n-i)
    all_goals intro i hi; rw [mem_Ico] at hi; simp only [mem_Ico, b] at *
    all_goals first | omega | exact congrArg u (by omega)
  rw [hleft, ← sum_Ico_consecutive u (m := 1) (n := b+1) (k := n)
    (by omega) (by dsimp [b]; omega)]
  rw [← sum_Ico_consecutive u (m := b+1) (n := n-b) (k := n)
    (by dsimp [b]; omega) (by omega), hmid, zero_add, hright, sum_add_distrib]

private def changeAt (f : Polynomial ℤ) (G Δ : R) (i : ℕ) : ℤ :=
  (maskedBit f G i).val - ((maskedBit f (G+Δ) i).val : ℤ)

private def halfChange (f : Polynomial ℤ) (n : ℕ) (G Δ : R) (i : ℕ) : ℤ :=
  (Δ.coeff i).val * (((maskedBit f G i).val : ℤ) + (maskedBit f G (n-i)).val - 1)

private theorem pair_bits (a b d : F) :
    ((a.val : ℤ) - (a + d).val) + ((b.val : ℤ) - (b + d).val) =
      2 * (d.val * ((a.val : ℤ) + b.val - 1)) := by
  decide +revert

private theorem paired_change {n : ℕ} {f : Polynomial ℤ} {G Δ : R}
    (hs : reflect n Δ = Δ) {i : ℕ} (hi : i ≤ n) :
    changeAt f G Δ i + changeAt f G Δ (n-i) = 2 * halfChange f n G Δ i := by
  have he (j : ℕ) : maskedBit f (G+Δ) j = maskedBit f G j + Δ.coeff j := by
    simp only [maskedBit, coeff_add]
    abel
  have hd : Δ.coeff (n-i) = Δ.coeff i := by
    rw [← revAt_le hi, ← coeff_reflect n Δ, hs]
  rw [changeAt, changeAt, he, he, hd]
  exact pair_bits _ _ _

private theorem parity_cast {n i : ℕ} (hi : i ≤ n) :
    (i : F) + ((n-i : ℕ) : F) - 1 = if Even n then 1 else 0 := by
  rw [← Nat.cast_add, Nat.add_sub_of_le hi]
  by_cases he : Even n
  · rw [ite_eq_left he]
    obtain ⟨k,rfl⟩ := he
    rw [Nat.cast_add, CharTwo.add_self_eq_zero]
    decide
  · rw [ite_eq_right he]
    obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp he
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2 : F) = 0 by decide,
      zero_mul, zero_add, Nat.cast_one, sub_self]

private theorem cast_halfChange (f : Polynomial ℤ) {n : ℕ} (G Δ : R) {i : ℕ} (hi : i ≤ n) :
    (halfChange f n G Δ i : F) =
    Δ.coeff i * (revSum n G).coeff i + Δ.coeff i * (revSum n (red f)).coeff i +
      (if Even n then Δ.coeff i else 0) := by
  have hc : (if Even n then Δ.coeff i else 0) =
      Δ.coeff i * ((i : F) + ((n-i : ℕ) : F) - 1) := by
    rw [parity_cast hi]
    split <;> simp
  rw [hc]
  simp only [halfChange, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    ZMod.natCast_zmod_val, Int.cast_one, maskedBit, revSum, coeff_add,
    coeff_reflect, revAt_le hi, coeff_red]
  ring

/-- The parity tag is the alternating-sum difference divided by two, modulo two. -/
private theorem cast_sum_halfChange (f : Polynomial ℤ) (n : ℕ) (G Δ : R) :
    ((∑ i ∈ Icc 1 ((n-1)/2), halfChange f n G Δ i : ℤ) : F) =
    tag n Δ G + tag n Δ (red f) +
      (if Even n then ∑ i ∈ Icc 1 ((n-1)/2), Δ.coeff i else 0) := by
  rw [Int.cast_sum]
  have he (i : ℕ) (hi : i ∈ Icc 1 ((n-1)/2)) :=
    cast_halfChange f (n := n) G Δ (i := i) (by rw [mem_Icc] at hi; omega)
  rw [sum_congr rfl he, sum_add_distrib, sum_add_distrib]
  unfold tag
  split <;> simp_all only [ite_true, ite_false, sum_const_zero]

/-- No primality assumptions are required for the alternating sum test. -/
theorem alt_pair_of_tag {n : ℕ} {f : Polynomial ℤ} {G Δ : R}
    (hn : 2 ≤ n)
    (hs : reflect n Δ = Δ) (hc : Even n → Δ.coeff (n/2) = 0)
    (ht : tag n Δ G = askTag n Δ (red f)) :
    (liftH f n G).eval (-1) ≠ 0 ∨ (liftH f n (G+Δ)).eval (-1) ≠ 0 := by
  by_contra! hx
  obtain ⟨h1,h2⟩ := hx
  rw [eval_neg_one_masked f hn] at h1 h2
  have hm : Even n → changeAt f G Δ (n/2) = 0 := by
    intro he
    simp [changeAt, maskedBit, hc he]
  have hz : ∑ i ∈ Ico 1 n, changeAt f G Δ i = 0 := by
    unfold changeAt
    rw [sum_sub_distrib]
    omega
  rw [sum_pairs hn _ hm] at hz
  have hp (i : ℕ) (hi : i ∈ Icc 1 ((n-1)/2)) :=
    paired_change (f := f) (G := G) hs (i := i) (by rw [mem_Icc] at hi; omega)
  rw [sum_congr rfl hp, ← Finset.mul_sum] at hz
  have hz' : ∑ i ∈ Icc 1 ((n-1)/2), halfChange f n G Δ i = 0 := by omega
  have hcast := cast_sum_halfChange f n G Δ
  rw [hz', Int.cast_zero, ht, askTag] at hcast
  have impossible (a b : F) : (0 : F) ≠ 1 + a + b + a + b := by decide +revert
  exact impossible _ _ hcast

theorem alt_pair {n : ℕ} {f : Polynomial ℤ} {G Δ : R}
    (hn : 2 ≤ n) (_hf : Good f n) (_hG : G ∈ primes n) (_hG' : G+Δ ∈ primes n)
    (hs : reflect n Δ = Δ) (hc : Even n → Δ.coeff (n/2) = 0)
    (ht : tag n Δ G = askTag n Δ (red f)) :
    (liftH f n G).eval (-1) ≠ 0 ∨ (liftH f n (G+Δ)).eval (-1) ≠ 0 :=
  alt_pair_of_tag hn hs hc ht

end PosSplit

end

/-! The small polynomial modulus and its six unit classes. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

theorem natDegree_phi3 : phi3.natDegree = 2 := by
  unfold phi3
  compute_degree!

theorem phi3_irreducible : Irreducible phi3 := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_phi3]; decide
  intro x
  rw [IsRoot, phi3, eval_add, eval_add, eval_pow, eval_X, eval_one]
  revert x
  decide

theorem phi3_ne_zero : phi3 ≠ 0 := phi3_irreducible.ne_zero

theorem natDegree_Xp1 : (X + 1 : R).natDegree = 1 := by simp

theorem Xp1_ne_zero : (X + 1 : R) ≠ 0 := by
  intro h
  have hh := natDegree_Xp1
  rw [h, natDegree_zero] at hh
  contradiction

theorem phi3_coprime_X_add_one : IsCoprime phi3 (X + 1) := by
  rw [phi3_irreducible.coprime_iff_not_dvd]
  intro h
  have hd := natDegree_le_of_dvd h Xp1_ne_zero
  rw [natDegree_phi3, natDegree_Xp1] at hd
  omega

theorem smallMod_ne_zero : smallMod ≠ 0 := mul_ne_zero (pow_ne_zero _ Xp1_ne_zero) phi3_ne_zero

theorem natDegree_smallMod : smallMod.natDegree = 4 := by
  rw [smallMod, natDegree_mul (pow_ne_zero _ Xp1_ne_zero) phi3_ne_zero, natDegree_pow,
    natDegree_Xp1, natDegree_phi3]

def smallClass (j : ZMod 6) : R := X ^ j.val

theorem smallClass_coprime (j : ZMod 6) : IsCoprime (smallClass j) smallMod := by
  have h : IsCoprime (X : R) smallMod := by
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [smallMod, phi3]
  exact h.pow_left

end PosSplit

end
