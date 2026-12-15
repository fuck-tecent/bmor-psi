import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C035Sample

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Bins.Basic
/-! # Bounds on the prime mass of slots

The upper Chebyshev bound controls the mass of arbitrary disjoint bins.
In particular it applies to the last slot after conditioning on all
previous choices.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy

namespace Chowla.Bins

/-- The bounds needed at one slot between the deterministic cutoffs. -/
structure Admissible (n : ℕ) (A Z : ℝ) (s : Slot) : Prop where
  lo : ∀ i, A ≤ (s.bin i).x
  hi : ∀ i, ∀ p ∈ (s.bin i).S, (p : ℝ) < Z
  narrow : ∀ i, ∀ p ∈ (s.bin i).S,
    (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * (s.bin i).x
  size : ∀ i, ((s.bin i).m : ℝ) ≤ (s.bin i).x
  cap : ∀ i, (s.bin i).cap ≤ 256 * (n : ℝ)^2 * Real.log (s.bin i).x

theorem sum_log_primes_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hu : ∀ p ∈ S, (p : ℝ) ≤ X) :
    ∑ p ∈ S, Real.log p ≤ 2 * X := by
  have hs : S ⊆ Nat.primesLE ⌊X⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hX).mpr (hu p h), hp p h⟩
  have hθ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le)
    _ = Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_theta_coe_floor X, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := (Chebyshev.theta_le_log4_mul_x hX).trans (mul_le_mul_of_nonneg_right hθ hX)

/-- Logarithmic cost of publishing all residues of a selected bin. -/
theorem log_modulus_le (b : Bin) : Real.log b.q ≤ 4 * b.x := by
  have hx := b.x_pos
  unfold Bin.q Erase.modulus
  rw [Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (b.hp p h).ne_zero)]
  exact (sum_log_primes_le (X := 2*b.x) (by positivity) b.S b.hp b.hi).trans_eq (by ring)

/-- A multiplicative interval of width four allows for independent
rounding of the endpoints of the top prime range. -/
theorem mass_log_le (s : Slot) (I : Finset s.Label) {y : ℝ} (hy : 0 < y)
    (h : ∀ i ∈ I, y ≤ (s.bin i).x ∧ (s.bin i).x ≤ 4*y) :
    ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
  let T := I.biUnion (fun i => (s.bin i).S)
  have hp (p : ℕ) (ht : p ∈ T) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact (s.bin i).hp p hi
  have hu (p : ℕ) (ht : p ∈ T) : (p : ℝ) ≤ 8*y := by
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ht
    linarith only [(s.bin i).hi p hp, (h i hi).2]
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      unfold T
      rw [sum_biUnion (fun i _ j _ hij => s.disj i j hij)]
      refine sum_le_sum fun i hi => ?_
      let b := s.bin i
      calc
        _ ≤ b.x * (b.mass * Real.log b.x) :=
          mul_le_mul_of_nonneg_right (h i hi).1
            (mul_nonneg b.mass_pos.le (Real.log_nonneg b.hx))
        _ = ∑ _p ∈ b.S, Real.log b.x := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, Bin.mass, mul_div_cancel₀ _ b.x_pos.ne']
          rfl
        _ ≤ ∑ p ∈ b.S, Real.log p :=
          sum_le_sum fun p hp => Real.log_le_log b.x_pos (b.lo p hp)
    _ ≤ _ := (sum_log_primes_le (X := 8*y) (by positivity) T hp hu).trans_eq (by ring)

theorem dyadic_mass_le (s : Slot) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y),
      (s.bin i).mass) ≤ 16 / Real.log y := by
  have hy0 := zero_lt_one.trans hy
  let I := univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y)
  rw [le_div_iff₀ (Real.log_pos hy), sum_mul]
  refine le_trans ?_ (mass_log_le s I hy0 (fun i hi => ?_))
  · refine sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hy0 (mem_filter.mp hi).2.1)
      (s.bin i).mass_pos.le
  · obtain ⟨_, hu⟩ := (mem_filter.mp hi).2
    exact ⟨(mem_filter.mp hi).2.1, by linarith⟩

end Chowla.Bins
end
end

-- Chowla.Bins.Dense
/-! # Extracting dense bins in a dyadic interval

Partition the dyadic interval into n² equal parts. Discard each part
with fewer than Y / (16 n² log Y) primes. The elementary dyadic lower
bound ensures enough primes remain, and the threshold gives the cap
required by the ascent. No prime count in a short interval is needed.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
namespace Chowla.Bins

/-- Conditions on a single bin in the slot construction. -/
structure Fits (n : ℕ) (A Z : ℝ) (b : Bin) : Prop where
  lo : A ≤ b.x
  hi : ∀ p ∈ b.S, (p : ℝ) < Z
  narrow : ∀ p ∈ b.S, (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * b.x
  cap : b.cap ≤ 256 * (n : ℝ)^2 * Real.log b.x

theorem Admissible.fits {n : ℕ} {A Z : ℝ} {s : Slot}
    (h : Admissible n A Z s) (i : s.Label) : Fits n A Z (s.bin i) :=
  ⟨h.lo i, h.hi i, h.narrow i, h.cap i⟩

/-- Reindex a disjoint family using the finite type required by a slot. -/
theorem pack {n : ℕ} {A Z : ℝ} {ι : Type} [Fintype ι] (b : ι → Bin)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).S (b j).S)
    (hf : ∀ i, Fits n A Z (b i)) (hm : 0 < ∑ i, (b i).mass) :
    ∃ s : Slot, s.V = ∑ i, (b i).mass ∧ Admissible n A Z s := by
  have hpos : 0 < Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at hm
  let e := (Fintype.equivFin ι).symm
  let s : Slot := ⟨Fintype.card ι, hpos, fun i => b (e i),
    fun i j hij => hd _ _ (e.injective.ne hij)⟩
  refine ⟨s, e.sum_comp (fun i => (b i).mass), ?_⟩
  refine ⟨fun i => (hf (e i)).lo, fun i => (hf (e i)).hi, fun i => (hf (e i)).narrow,
    fun i => ?_, fun i => (hf (e i)).cap⟩
  exact (div_le_one (s.bin i).x_pos).mp (s.bin i).mass_le_one

namespace Shell

/-- Conditions sufficient for a whole band of good bins. -/
structure Large (n Y : ℕ) : Prop where
  hn : 2 ≤ n
  hY : 200^4 ≤ Y
  hnY : 4096 * (n : ℝ)^4 ≤ Y

variable {n Y i p : ℕ}

/-- Subinterval index and lower endpoint. -/
def index (n Y p : ℕ) : ℕ := (p - Y) * n^2 / Y

def left (n Y i : ℕ) : ℝ := Y + (i : ℝ) * Y / (n : ℝ)^2

def piece (n Y i : ℕ) : Finset ℕ := (primes Y).filter fun p => index n Y p = i

def kept (n Y : ℕ) : Finset ℕ :=
  (range (n^2)).filter fun i =>
    (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (piece n Y i).card

variable (d : Large n Y)

theorem left_lo (n Y i : ℕ) : (Y : ℝ) ≤ left n Y i := by
  unfold left
  exact le_add_of_nonneg_right (by positivity)

theorem sub_band {p : ℕ} (hp : p ∈ piece n Y i) : Y ≤ p ∧ p < 2 * Y :=
  (mem_primes.mp (mem_filter.mp hp).1).1

theorem prime (p : ℕ) (hp : p ∈ piece n Y i) : p.Prime :=
  (mem_primes.mp (mem_filter.mp hp).1).2

include d in
theorem pos : 0 < (Y : ℝ) := by
  exact_mod_cast (show 0 < Y from (by have := d.hY; omega))

include d in
theorem npos : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n from (by have := d.hn; omega))

include d in
theorem log_lower : 8 ≤ Real.log Y := by
  have hY : (2 : ℝ)^16 ≤ Y := by
    exact_mod_cast (show 2^16 ≤ Y by have := d.hY; omega)
  have h := Real.log_le_log (by positivity) hY
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

include d in
theorem index_lt (hp : p ∈ primes Y) : index n Y p < n^2 := by
  obtain ⟨h₁,h₂⟩ := (mem_primes.mp hp).1
  have hy := d.hY
  have hn := d.hn
  rw [index, Nat.div_lt_iff_lt_mul (by omega), mul_comm (n^2)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

include d in
theorem piece_range (hp : p ∈ piece n Y i) :
    left n Y i ≤ p ∧ (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * left n Y i := by
  have hY : 0 < Y := by have := d.hY; omega
  have hn := npos d
  have hpr := (sub_band hp).1
  have hi := (mem_filter.mp hp).2
  have hlow : i * Y ≤ (p-Y) * n^2 := by
    rw [← hi]
    exact Nat.div_mul_le_self _ _
  have hupp : (p-Y) * n^2 < (i+1) * Y := by
    rw [← Nat.div_lt_iff_lt_mul hY, ← hi]
    exact Nat.lt_succ_self _
  have hlow' : (i : ℝ) * Y ≤ ((p : ℝ)-Y) * (n : ℝ)^2 := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hlow
  have hupp' : ((p : ℝ)-Y) * (n : ℝ)^2 < (i+1 : ℝ) * Y := by
    rw [← Nat.cast_sub hpr]
    exact_mod_cast hupp
  constructor
  · unfold left
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    exact hlow'
  · have h : (p : ℝ) ≤ left n Y i + (Y : ℝ)/(n : ℝ)^2 := by
      unfold left
      rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith only [hupp']
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact h.trans (add_le_add_right (div_le_div_of_nonneg_right (left_lo n Y i) (by positivity)) _)

include d in
theorem large_threshold : 32 * (n : ℝ)^2 * Real.log Y ≤ Y := by
  have hy := pos d
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y := by
    have h := Real.log_le_self (Real.sqrt_nonneg (Y : ℝ))
    rw [Real.log_sqrt hy.le] at h
    linarith
  have hroot : 64 * (n : ℝ)^2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith only [d.hnY]
  calc
    _ ≤ 32 * (n : ℝ)^2 * (2 * Real.sqrt Y) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (64 * (n : ℝ)^2) * Real.sqrt Y := by ring
    _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hroot (by positivity)
    _ = _ := Real.mul_self_sqrt hy.le

include d in
theorem piece_large (hi : i ∈ kept n Y) : 2 ≤ (piece n Y i).card := by
  have hn := npos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h : (2 : ℝ) ≤ (piece n Y i).card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16 * (n : ℝ)^2 * Real.log Y)
    linarith only [large_threshold d, (mem_filter.mp hi).2]
  exact_mod_cast h

include d in
theorem piece_small (i : ℕ) : ∑ p ∈ piece n Y i, (p : ℝ)⁻¹ ≤ 1/2 := by
  have hy := pos d
  have hc : ((piece n Y i).card : ℝ) * Real.log Y ≤ 2 * (2 * (Y : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (fun p hp => Real.log_le_log hy
      (Nat.cast_le.mpr (sub_band hp).1))) (sum_log_primes_le (by positivity) _ prime ?_)
    intro p hp
    exact_mod_cast (sub_band hp).2.le
  have hcount : ((piece n Y i).card : ℝ) ≤ Y / 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left (log_lower d) (Nat.cast_nonneg (piece n Y i).card)]
  calc
    _ ≤ ∑ _p ∈ piece n Y i, (Y : ℝ)⁻¹ :=
      sum_le_sum fun p hp => by
        simpa only [one_div] using one_div_le_one_div_of_le hy (Nat.cast_le.mpr (sub_band hp).1)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ hy]
      linarith only [hcount]

/-- Each retained part defines one actual bin. -/
def bin (d : Large n Y) (i : ↥(kept n Y)) : Bin where
  x := left n Y i.val
  S := piece n Y i.val
  hx := le_trans (by exact_mod_cast (show 1 ≤ Y by have := d.hY; omega)) (left_lo n Y _)
  hm := piece_large d i.property
  hp := prime
  lo p hp := (piece_range d hp).1
  hi p hp := by
    have h : (p : ℝ) ≤ 2 * Y := by exact_mod_cast (sub_band hp).2.le
    exact h.trans (mul_le_mul_of_nonneg_left (left_lo n Y _) (by norm_num))
  small := piece_small d _

theorem bin_hi (i : ↥(kept n Y)) : (bin d i).x ≤ 2 * (Y : ℝ) := by
  obtain ⟨p, hp⟩ := card_pos.mp (bin d i).m_pos
  exact ((bin d i).lo p hp).trans (by exact_mod_cast (sub_band hp).2.le)

theorem bin_fits (i : ↥(kept n Y)) : Fits n (Y : ℝ) (2*Y) (bin d i) := by
  refine ⟨left_lo _ _ _, fun p hp => ?_, fun p hp => (piece_range d hp).2, ?_⟩
  · exact_mod_cast (sub_band hp).2
  · rw [Bin.cap, div_le_iff₀ (show 0 < ((bin d i).m : ℝ) by exact_mod_cast (bin d i).m_pos)]
    have h := (mem_filter.mp i.property).2
    change (Y : ℝ) ≤ 16 * (n : ℝ)^2 * Real.log Y * (bin d i).m at h
    have hlog : Real.log Y ≤ Real.log (bin d i).x := Real.log_le_log (pos d) (left_lo n Y _)
    have hinc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16 * (n : ℝ)^2 by positivity))
      (Nat.cast_nonneg (bin d i).m)
    linarith only [bin_hi d i, h, hinc]

theorem bin_disjoint (i j : ↥(kept n Y)) (hne : i ≠ j) :
    Disjoint (bin d i).S (bin d j).S := by
  refine disjoint_left.mpr fun p hi hj => hne (Subtype.ext ?_)
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

include d in
theorem kept_count :
    (Y : ℝ) ≤ 16 * Real.log Y * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) := by
  let T : ℝ := 16 * (n : ℝ)^2 * Real.log Y
  have htotal : (primes Y).card = ∑ i ∈ range (n^2), (piece n Y i).card :=
    card_eq_sum_card_fiberwise (s := primes Y) (f := index n Y) (t := range (n^2))
      fun _ hp => mem_range.mpr (index_lt d hp)
  have hfull : ((primes Y).card : ℝ) =
      ∑ i ∈ range (n^2), ((piece n Y i).card : ℝ) := by exact_mod_cast htotal
  have hus : T * (primes Y).card ≤
      T * (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) + (n : ℝ)^2 * Y := by
    rw [hfull, kept, sum_filter, mul_sum, mul_sum]
    have hy : (n : ℝ)^2 * Y = ∑ _i ∈ range (n^2), (Y : ℝ) := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow]
    rw [hy, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · next h =>
      rw [mul_zero, zero_add]
      exact (not_le.mp h).le
  have hn := npos d
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  unfold T at hus
  linarith only [hus, mul_le_mul_of_nonneg_left (Sieve.prime_count d.hY)
    (show (0 : ℝ) ≤ (n : ℝ)^2 by positivity)]

theorem mass_lower :
    1 / (32 * Real.log Y) ≤ ∑ i : ↥(kept n Y), (bin d i).mass := by
  have hy := pos d
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have hcount : (∑ i ∈ kept n Y, ((piece n Y i).card : ℝ)) ≤
      2 * (Y : ℝ) * (∑ i : ↥(kept n Y), (bin d i).mass) := by
    rw [← sum_coe_sort, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (bin_hi d i) (bin d i).mass_pos.le
    rw [Bin.mass, mul_div_cancel₀ _ (bin d i).x_pos.ne'] at h
    exact h
  rw [div_le_iff₀ (by positivity : 0 < 32 * Real.log Y)]
  apply le_of_mul_le_mul_left _ hy
  linarith only [kept_count d, mul_le_mul_of_nonneg_left hcount hl.le]

include d in
theorem exists_slot :
    ∃ s : Slot, 1 / (32 * Real.log Y) ≤ s.V ∧ Admissible n (Y : ℝ) (2*Y) s := by
  have hl : 0 < Real.log Y := by linarith only [log_lower d]
  have h := mass_lower d
  obtain ⟨s, hs, hf⟩ := pack (bin d) (bin_disjoint d) (bin_fits d)
    (lt_of_lt_of_le (by positivity) h)
  exact ⟨s, h.trans_eq hs.symm, hf⟩

end Shell
end Chowla.Bins
end
end

-- Chowla.Bins.Existence
/-! # Slots of prescribed mass with deterministic cutoffs

Accumulate dyadic bands. The increments of the double logarithm
telescope, so the upper cutoff can be fixed before any bin is chosen.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy
namespace Chowla.Bins

variable {n Y : ℕ} {A B Z v : ℝ} {s t : Slot}

theorem Admissible.weaken {a z : ℝ} (h : Admissible n A Z s)
    (ha : a ≤ A) (hz : Z ≤ z) : Admissible n a z s :=
  ⟨fun i => ha.trans (h.lo i), fun i p hp => (h.hi i p hp).trans_le hz,
    h.narrow, h.size, h.cap⟩

theorem Admissible.disjoint (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (i : s.Label) (j : t.Label) : Disjoint (s.bin i).S (t.bin j).S :=
  disjoint_left.mpr fun p hp hq =>
    (hs.hi i p hp).not_ge ((ht.lo j).trans ((t.bin j).lo p hq))

theorem Admissible.append (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (hab : A ≤ B) (hbz : B ≤ Z) :
    ∃ u : Slot, u.V = s.V + t.V ∧ Admissible n A Z u := by
  let b : s.Label ⊕ t.Label → Bin := Sum.elim s.bin t.bin
  have hd (i j : s.Label ⊕ t.Label) (hne : i ≠ j) : Disjoint (b i).S (b j).S := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.disj i j (fun e => hne (congrArg _ e))
      | inr j => exact hs.disjoint ht i j
    | inr i =>
      cases j with
      | inl j => exact (hs.disjoint ht j i).symm
      | inr j => exact t.disj i j (fun e => hne (congrArg _ e))
  have hf (i : s.Label ⊕ t.Label) : Fits n A Z (b i) := by
    cases i with
    | inl i => exact (hs.weaken le_rfl hbz).fits i
    | inr i => exact (ht.weaken hab le_rfl).fits i
  have he : (∑ i, (b i).mass) = s.V + t.V := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨u,hu,hf⟩ := pack b hd hf (he.symm ▸ add_pos s.V_pos t.V_pos)
  exact ⟨u,hu.trans he,hf⟩

/-- Stop accumulating bins once the requested mass is reached. -/
theorem Admissible.trim (hs : Admissible n A Z s) (hv : 0 < v) (h : v ≤ s.V) :
    ∃ t : Slot, v ≤ t.V ∧ t.V ≤ v + 1 ∧ Admissible n A Z t := by
  have aux (I : Finset s.Label) (hI : v ≤ ∑ i ∈ I, (s.bin i).mass) :
      ∃ J : Finset s.Label, v ≤ ∑ i ∈ J, (s.bin i).mass ∧
        (∑ i ∈ J, (s.bin i).mass) ≤ v + 1 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty] at hI; exact (hv.not_ge hI).elim
    | @insert i I hi ih =>
      by_cases h' : v ≤ ∑ j ∈ I, (s.bin j).mass
      · exact ih h'
      refine ⟨insert i I, hI, ?_⟩
      rw [sum_insert hi]
      linarith only [h', (s.bin i).mass_le_one]
  obtain ⟨J,hlo,hhi⟩ := aux univ h
  let b : ↥J → Bin := fun i => s.bin i.val
  have he : (∑ i, (b i).mass) = ∑ i ∈ J, (s.bin i).mass :=
    sum_coe_sort J (fun i => (s.bin i).mass)
  obtain ⟨t,ht,hf⟩ := pack b
    (fun i j h => s.disj _ _ fun he => h (Subtype.ext he)) (fun i => hs.fits i.val)
    (hv.trans_le (hlo.trans_eq he.symm))
  rw [← he, ← ht] at hlo hhi
  exact ⟨t,hlo,hhi,hf⟩

private theorem log_increment (d : Shell.Large n Y) :
    Real.log (Real.log (2 * (Y : ℝ))) - Real.log (Real.log Y) ≤
      32 * (1 / (32 * Real.log Y)) := by
  have hY := Shell.pos d
  have hlog : 0 < Real.log Y := by linarith only [Shell.log_lower d]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) hY.ne', ← Real.log_div (by positivity) hlog.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Total mass on consecutive complete dyadic bands. -/
theorem accumulated (d : Shell.Large n Y) (k : ℕ) :
    ∃ s : Slot, Real.log (Real.log ((Y : ℝ) * 2^(k+1))) - Real.log (Real.log Y) ≤
      32 * s.V ∧ Admissible n Y ((Y : ℝ) * 2^(k+1)) s := by
  induction k with
  | zero =>
    obtain ⟨s,hm,hs⟩ := Shell.exists_slot d
    rw [pow_one, mul_comm (Y : ℝ)]
    exact ⟨s,(log_increment d).trans (mul_le_mul_of_nonneg_left hm (by norm_num)),hs⟩
  | succ k ih =>
    obtain ⟨s,hms,hs⟩ := ih
    let D := Y * 2^(k+1)
    have hYD : Y ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hYD' : (Y : ℝ) ≤ D := by exact_mod_cast hYD
    have hD : (D : ℝ) = (Y : ℝ) * 2^(k+1) := by unfold D; push_cast; rfl
    have d' : Shell.Large n D := ⟨d.hn,d.hY.trans hYD,d.hnY.trans hYD'⟩
    obtain ⟨t,hmt,ht⟩ := Shell.exists_slot d'
    rw [← hD] at hms hs
    obtain ⟨u,hu,hf⟩ := hs.append ht hYD' (by linarith only [Shell.pos d'])
    have he : (Y : ℝ) * 2^(k+1+1) = 2 * (D : ℝ) := by
      rw [pow_succ _ (k+1), ← mul_assoc, ← hD, mul_comm]
    rw [he]
    refine ⟨u,?_,hf⟩
    rw [hu]
    linarith only [hms, hmt, log_increment d']

private theorem ceiling_cost (hA : 200^4 ≤ A) (hv : 1 ≤ v) :
    2 * (⌈A⌉₊ : ℝ) ^ Real.exp (32*v) ≤ A ^ Real.exp (34*v) := by
  have hA0 : 0 < A := by linarith
  have hA2 : 2 ≤ A := by linarith
  have hB0 : 0 < (⌈A⌉₊ : ℝ) := hA0.trans_le (Nat.le_ceil A)
  have hB : (⌈A⌉₊ : ℝ) ≤ A^2 := by
    nlinarith only [hA2, Nat.ceil_lt_add_one hA0.le]
  have hlB := Real.log_le_log hB0 hB
  rw [Real.log_pow, Nat.cast_ofNat] at hlB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have he1 : 1 ≤ Real.exp (32*v) := Real.one_le_exp (by linarith)
  have he2 : 3 ≤ Real.exp (2*v) := by linarith only [hv, Real.add_one_le_exp (2*v)]
  rw [Real.le_rpow_iff_log_le (by positivity) hA0,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0,
    show 34*v = 32*v + 2*v by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (32*v) * Real.log A + Real.exp (32*v) * (2 * Real.log A) :=
      (add_le_add) ((Real.log_le_log (by norm_num) hA2).trans
        (le_mul_of_one_le_left hlA.le he1))
        (mul_le_mul_of_nonneg_left hlB (Real.exp_pos _).le)
    _ = Real.exp (32*v) * 3 * Real.log A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le) hlA.le

/-- Construct a slot of prescribed mass. All primes lie below the indicated
deterministic cutoff, and every bin has a narrow range and a small cap. -/
theorem exists_slot_bounded (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ s.V ≤ v+1 ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  let B := ⌈A⌉₊
  have hAB : A ≤ B := Nat.le_ceil _
  have hB : 200^4 ≤ B := by exact_mod_cast hA.trans hAB
  have d : Shell.Large n B := ⟨hn,hB,hnA.trans hAB⟩
  have hB0 := Shell.pos d
  have hB1 : 1 ≤ (B : ℝ) := by linarith
  have hlog : 0 < Real.log B := by linarith only [Shell.log_lower d]
  let T := (B : ℝ) ^ Real.exp (32*v)
  have hBT : (B : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1
      (Real.one_le_exp (by linarith : 0 ≤ 32*v))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr hBT)
    (by norm_num : (1 : ℝ) < 2)
  have hlo : T ≤ (B : ℝ) * 2^(k+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hB0).mp hk').le
  have hhi : (B : ℝ) * 2^(k+1) ≤ A ^ Real.exp (34*v) := by
    apply le_trans _ (ceiling_cost hA hv)
    calc
      _ = 2 * (2^k * (B : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB0).mp hk) (by norm_num)
  obtain ⟨s,hm,hs⟩ := accumulated d k
  have hlogT : Real.log T = Real.exp (32*v) * Real.log B := Real.log_rpow hB0 _
  have hT : 0 < Real.log T := hlogT.symm ▸ mul_pos (Real.exp_pos _) hlog
  have hmax := Real.log_le_log hT (Real.log_le_log (hB0.trans_le hBT) hlo)
  rw [hlogT, Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hmax
  exact (hs.weaken hAB hhi).trim (by linarith only [hv]) (by linarith only [hm,hmax])

theorem exists_slot (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  obtain ⟨s,hlo,_,hs⟩ := exists_slot_bounded hn hA hnA hv
  exact ⟨s,hlo,hs⟩

end Chowla.Bins
end
end

-- Chowla.Bins.Supply
/-! # Disjoint slots on the deterministic schedule

The slots are sampled once for each site. A stage is a row of consecutive
sites and a block consists of all rows before a given cut. The growth of
the schedule pays for the product of the upper endpoints.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

structure Supply (Q : ℕ) where
  ranges : Ranges Q
  site : ℕ → Slot
  volume : ∀ t, v Q t ≤ (site t).V
  volume_le : ∀ t, (site t).V ≤ v Q t + 1
  adm : ∀ t, Admissible (n Q) ((X Q t)^4) (((X Q t)^4)^Real.exp (34*v Q t)) (site t)

namespace Supply

variable {Q : ℕ}

theorem exists_supply (h : Ranges Q) : Nonempty (Supply Q) := by
  have hl (t : ℕ) : X Q 0 ≤ (X Q t)^4 := (X_mono Q (Nat.zero_le t)).trans
    (le_self_pow₀ (X_gt_one Q t).le (by decide))
  let slots (t : ℕ) := exists_slot_bounded h.hn
    (h.large.trans (hl t)) (h.wide.trans (hl t)) (h.hv t)
  exact ⟨⟨h, fun t => (slots t).choose, fun t => (slots t).choose_spec.1,
    fun t => (slots t).choose_spec.2.1, fun t => (slots t).choose_spec.2.2⟩⟩

variable (s : Supply Q)

abbrev stage (j : ℕ) (i : Fin (k Q)) : Slot := s.site (j*k Q + i.val)
abbrev block (r : ℕ) (ji : Fin r × Fin (k Q)) : Slot := s.stage ji.1.val ji.2

theorem site_X (t : ℕ) (a : (s.site t).Label) :
    X Q t * ((s.site t).bin a).x ≤ X Q (t+1) := by
  obtain ⟨p,hp⟩ := card_pos.mp ((s.site t).bin a).m_pos
  exact (mul_le_mul_of_nonneg_left ((((s.site t).bin a).lo p hp).trans
    ((s.adm t).hi a p hp).le) (X_pos ..).le).trans (s.ranges.next t)

theorem site_lower (t : ℕ) : ∀ p ∈ (s.site t).S, X Q t < (p : ℝ) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (lt_self_pow₀ (X_gt_one Q t) (by decide : 1 < 4)).trans_le
    (((s.adm t).lo a).trans (((s.site t).bin a).lo p ha))

theorem site_upper (t : ℕ) : ∀ p ∈ (s.site t).S, (p : ℝ) < X Q (t+1) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact ((s.adm t).hi a p ha).trans_le
    ((le_mul_of_one_le_left (by have := X_pos Q t; positivity)
      (X_gt_one Q t).le).trans (s.ranges.next t))

theorem site_separate : StageBins.Separate s.site := by
  have disj (i j : ℕ) (h : i < j) : Disjoint (s.site i).S (s.site j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    exact (s.site_lower j p hj).not_ge ((s.site_upper i p hi).le.trans (X_mono Q h))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj i j h
  · exact (disj j i h).symm

theorem stage_separate (j : ℕ) : StageBins.Separate (s.stage j) := by
  intro i i' h
  exact s.site_separate (show j*k Q + i.val ≠ j*k Q + i'.val from
    fun he => h (Fin.ext (Nat.add_left_cancel he)))

theorem stage_lower (j : ℕ) : ∀ p ∈ StageBins.S (s.stage j), X Q (j*k Q) < (p : ℝ) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (X_mono Q (Nat.le_add_right _ i.val)).trans_lt (s.site_lower _ p hi)

theorem stage_upper (j : ℕ) :
    ∀ p ∈ StageBins.S (s.stage j), (p : ℝ) < X Q ((j+1)*k Q) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  apply (s.site_upper (j*k Q + i.val) p hi).trans_le
  apply X_mono
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left i.isLt _

theorem stage_coprime (j : ℕ) {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ X Q (j*k Q)) :
    (StageBins.q (s.stage j)).Coprime M := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun a _ =>
    Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ StageBins.S (s.stage j) :=
    mem_biUnion.mpr ⟨i, mem_univ _, (s.stage j i).bin_subset a hp⟩
  have hprime := StageBins.prime _ hmem
  exact hprime.coprime_iff_not_dvd.mpr fun hd =>
    (s.stage_lower j p hmem).not_ge (h p hprime hd)

theorem block_separate (r : ℕ) : StageBins.Separate (s.block r) := by
  have disj (i j : Fin r × Fin (k Q)) (h : i.1.val < j.1.val) :
      Disjoint (s.block r i).S (s.block r j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hlo := s.stage_lower j.1.val p (mem_biUnion.mpr ⟨j.2, mem_univ _, hj⟩)
    have hhi := s.stage_upper i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
    exact hlo.not_ge (hhi.le.trans (X_mono Q (Nat.mul_le_mul_right _ h)))
  rintro ⟨i,x⟩ ⟨j,y⟩ hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact disj (i,x) (j,y) h
  · have he : i = j := Fin.ext h
    subst j
    exact s.stage_separate i.val (show x ≠ y by rintro rfl; exact hij rfl)
  · exact (disj (j,y) (i,x) h).symm

theorem block_lower (r : ℕ) : ∀ p ∈ StageBins.S (s.block r), 2*Q < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hl := s.stage_lower i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
  have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast s.ranges.hQ
  have h : 2*(Q : ℝ) < (p : ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ 2*(Q : ℝ)) (by decide : (2 : ℕ) ≠ 0)).trans_lt
      ((s.ranges.base.trans (X_mono Q (Nat.zero_le _))).trans_lt hl)
  exact_mod_cast h

/-- A consecutive family of one-step growth bounds telescopes. -/
private theorem chain (Y : ℕ → ℝ) {r : ℕ} (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, Y i.val * f i ≤ Y (i.val+1)) :
    Y 0 * ∏ i, f i ≤ Y r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => h i.castSucc))
        (hf _)).trans (h (Fin.last r))

theorem stage_X (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) * Fixed.X (chosen (s.stage j) a) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.succ_mul]
  exact chain (fun i => X Q (j*k Q + i))
    (fun i => (chosen (s.stage j) a i).x)
    (fun i => (chosen (s.stage j) a i).x_pos.le) (fun i => s.site_X _ (a i))

theorem block_X (r : ℕ) (a : Label (s.block r)) :
    X Q 0 * Fixed.X (chosen (s.block r) a) ≤ X Q (r*k Q) := by
  rw [Fixed.X, Fintype.prod_prod_type]
  have h := chain (fun j => X Q (j*k Q))
    (fun j : Fin r => Fixed.X (chosen (s.stage j.val) (fun i => a (j,i))))
    (fun _ => (Fixed.X_pos _).le) (fun j => s.stage_X j.val (fun i => a (j,i)))
  rw [zero_mul] at h
  exact h

theorem stage_x_le (j : ℕ) (a : Label (s.stage j)) (i : Fin (k Q)) :
    (chosen (s.stage j) a i).x ≤ Fixed.X (chosen (s.stage j) a) := by
  let b := chosen (s.stage j) a
  rw [Fixed.X, ← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (b i).x_pos.le (one_le_prod₀ fun j _ => (b j).hx)

theorem stage_cap (j : ℕ) (hj : j < m Q) (a : Label (s.stage j)) :
    Fixed.cap (chosen (s.stage j) a) ≤ R Q j := by
  let b := chosen (s.stage j) a
  have hu : Fixed.X b ≤ X Q ((j+1)*k Q) :=
    (le_mul_of_one_le_left (Fixed.X_pos b).le (X_gt_one Q (j*k Q)).le).trans (s.stage_X j a)
  calc
    _ ≤ ∏ _ : Fin (k Q), Chowla.Sample.Schedule.cmp Q j := by
      refine prod_le_prod₀ (fun i _ => (b i).cap_pos.le) (fun i _ => ?_)
      exact ((s.adm _).cap (a i)).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (b i).x_pos
          ((s.stage_x_le j a i).trans hu)) (by positivity)).trans (s.ranges.cap j hj))
    _ = R Q j := by rw [prod_const, card_univ, Fintype.card_fin]; rfl

theorem stage_v (Q j : ℕ) (i : Fin (k Q)) :
    v Q (j*k Q + i.val) = v Q (j*k Q) := by
  unfold v
  by_cases hj : j < h Q
  · have hu : j*k Q + i.val < h Q*k Q := by
      calc
        _ < j*k Q + k Q := Nat.add_lt_add_left i.isLt _
        _ = (j+1)*k Q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hj
    rw [ite_eq_left hu, ite_eq_left ((Nat.le_add_right _ _).trans_lt hu)]
  · have hl := Nat.mul_le_mul_right (k Q) (not_lt.mp hj)
    rw [ite_eq_right (not_lt.mpr (hl.trans (Nat.le_add_right _ _))),
      ite_eq_right (not_lt.mpr hl)]

theorem stage_budget (j : ℕ) :
    StageBins.budget (s.stage j) ≤ 8 * k Q / v Q (j*k Q) := by
  have hv : 0 < v Q (j*k Q) := zero_lt_one.trans_le (s.ranges.hv _)
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 / v Q (j*k Q) := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num) hv ?_
      rw [← stage_v Q j i]
      exact s.volume _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Supply
end Chowla.Bins
end
end

-- Chowla.Bins.Geometry
/-! # Rounded lengths and period growth of a prime stage

The rounded product of the lower endpoints pays for the incoming length
and log period. The extra factor of the scheduled width absorbs rounding.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

theorem stage_X_lower (j : ℕ) (a : Label (s.stage j)) :
    (X Q (j*k Q))^4 ≤ Fixed.X (chosen (s.stage j) a) := by
  let i : Fin (k Q) := ⟨0,s.ranges.hk⟩
  exact ((s.adm _).lo (a i)).trans (s.stage_x_le j a i)

theorem stage_D_lower (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) ≤ (⌊Fixed.X (chosen (s.stage j) a)⌋₊ : ℝ) := by
  have hx : (200 : ℝ)^4 ≤ X Q (j*k Q) :=
    s.ranges.large.trans (X_mono Q (Nat.zero_le _))
  have h1 : 2 ≤ X Q (j*k Q) := by linarith only [hx]
  have h2 : X Q (j*k Q) + 1 ≤ (X Q (j*k Q))^2 := by nlinarith only [h1]
  have h3 : (X Q (j*k Q))^2 ≤ (X Q (j*k Q))^4 :=
    pow_le_pow_right₀ (X_gt_one ..).le (by decide)
  linarith only [h2,h3,s.stage_X_lower j a,Nat.lt_floor_add_one (Fixed.X (chosen (s.stage j) a))]

theorem stage_D_pos (j : ℕ) (a : Label (s.stage j)) :
    0 < ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast (X_pos ..).trans_le (s.stage_D_lower j a)

theorem stage_D_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    ⌊Fixed.X (chosen (s.stage j) a)⌋₊ ≤ Fixed.d (chosen (s.stage j) a) c := by
  exact_mod_cast (Nat.floor_le (Fixed.X_pos _).le).trans (Fixed.X_le _ c)

/-- The number of possible composite steps is paid for by the rounded
length multiplier. -/
theorem stage_count (j : ℕ) (a : Label (s.stage j)) :
    Fintype.card (Fixed.Choice (chosen (s.stage j) a)) ≤
      ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  rw [(b i).card]
  exact (s.adm _).size (a i)

theorem stage_H_le_D (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) : H ≤ ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast hh.trans (s.stage_D_lower j a)

theorem stage_H (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) :
    ((⌊Fixed.X (chosen (s.stage j) a)⌋₊ * H : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.cast_mul, mul_comm]
  exact (mul_le_mul hh (Nat.floor_le (Fixed.X_pos _).le)
    (by positivity) (X_pos ..).le).trans (s.stage_X j a)

include s in
theorem X_wide (t : ℕ) : 10*(n Q : ℝ)^2 ≤ X Q t := by
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have h := pow_le_pow_right₀ (by linarith : 1 ≤ (n Q : ℝ)) (by decide : 2 ≤ 4)
  exact (by linarith only [h,sq_nonneg (n Q : ℝ),s.ranges.wide] :
    10*(n Q : ℝ)^2 ≤ X Q 0).trans (X_mono Q (Nat.zero_le _))

theorem stage_rounding (j : ℕ) (a : Label (s.stage j)) :
    Fixed.X (chosen (s.stage j) a) ≤
      (1 + 1/(n Q : ℝ)^2) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let Y := Fixed.X (chosen (s.stage j) a)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hn' : 0 < (n Q : ℝ) := by linarith only [hn]
  have hd : 10*(n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) :=
    (s.X_wide _).trans (s.stage_D_lower j a)
  have hh : (n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) := by linarith only [hd,sq_nonneg (n Q : ℝ)]
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact (Nat.lt_floor_add_one Y).le.trans
    (add_le_add le_rfl ((one_le_div (by positivity)).mpr hh))

theorem stage_d_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    (Fixed.d (chosen (s.stage j) a) c : ℝ) ≤
      Sample.Schedule.L Q * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x := by
      refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      exact (s.adm _).narrow (a i) _ (c i).property
    _ = w^(k Q) * Fixed.X b := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    _ ≤ w^(k Q) * (w * ⌊Fixed.X b⌋₊) :=
      mul_le_mul_of_nonneg_left (s.stage_rounding j a) (by unfold w; positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ]; rfl

include s in
theorem k_le_n : k Q ≤ n Q := by
  have hm : 0 < m Q := by
    by_contra! hm
    have h := s.ranges.hn
    simp [n, Nat.eq_zero_of_le_zero hm] at h
  exact Nat.le_mul_of_pos_left _ hm

theorem stage_log_q (j : ℕ) (a : Label (s.stage j)) :
    Real.log (Fixed.q (chosen (s.stage j) a)) ≤
      8*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hx : Fixed.X b ≤ 2*D := by
    have hl : Fixed.X b < D+1 := Nat.lt_floor_add_one _
    linarith only [hl,hd]
  have hk : (k Q : ℝ) ≤ n Q := by exact_mod_cast s.k_le_n
  rw [Fixed.q, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (b i).q_pos.ne')]
  calc
    _ ≤ ∑ _ : Fin (k Q), 8*D := by
      refine sum_le_sum fun i _ => (log_modulus_le (b i)).trans ?_
      have hi : (b i).x ≤ Fixed.X b := s.stage_x_le j a i
      linarith only [hi,hx]
    _ ≤ 8*(n Q : ℝ)*D := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hd)]

theorem stage_period (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log (2 * ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ)) ≤
      10*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (0 : ℝ) < Fixed.q b := by exact_mod_cast Fixed.q_pos b
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hmq : Real.log (M : ℝ) ≤ D := hm.trans (s.stage_D_lower j a)
  have hu : Real.log (Fixed.q b) ≤ 8*(n Q : ℝ)*D := s.stage_log_q j a
  change Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) ≤ 10*(n Q : ℝ)*D
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (mul_pos hM' hq).ne',
    Real.log_mul hM'.ne' hq.ne']
  linarith only [hd, hmq, hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right hn (zero_le_one.trans hd)]

theorem stage_log (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  let b := chosen (s.stage j) a
  have hpos : (0 : ℝ) < (M * Fixed.q b : ℕ) :=
    by exact_mod_cast Nat.mul_pos hM (Fixed.q_pos b)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hwide : 10*(n Q : ℝ) ≤ X Q (j*k Q) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ (n Q : ℝ))
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num)).trans (s.X_wide _)
  calc
    _ ≤ Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) :=
      Real.log_le_log hpos (le_mul_of_one_le_left hpos.le (by norm_num))
    _ ≤ 10*(n Q : ℝ)*⌊Fixed.X b⌋₊ := s.stage_period j a hM hm
    _ ≤ X Q (j*k Q) * Fixed.X b :=
      mul_le_mul hwide (Nat.floor_le (Fixed.X_pos b).le) (by positivity) (X_pos ..).le
    _ ≤ _ := s.stage_X j a

end Chowla.Bins.Supply
end
end

-- Chowla.Bins.Atom
/-! # Conditional atom of the final prime

Keep all earlier choices fixed. If a prime belongs to the top band,
the last bin endpoint is confined to an interval of multiplicative
width four. This works for dyadic rounding and for integer rounding.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
open scoped BigOperators
namespace Chowla.Bins

private theorem one_band {P p : ℕ} {x : ℝ} (hP : 200^4 ≤ P)
    (hPx : (P : ℝ) ≤ x^2) (hp : p ∈ primes P) :
    (𝔼 q ∈ primes P, if q = p then (1 : ℝ) else 0) * p ≤ 32 * Real.log x := by
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hc : 0 < ((primes P).card : ℝ) :=
    by exact_mod_cast (card_pos.mpr ⟨p,hp⟩)
  have hlog := Real.log_le_log hP0 hPx
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hp' : (p : ℝ) < 2 * P := by exact_mod_cast (mem_primes.mp hp).1.2
  rw [expect_eq_sum_div_card, sum_ite_eq', ite_eq_left hp, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hc]
  linarith only [hp', Sieve.prime_count hP, mul_le_mul_of_nonneg_right hlog hc.le]

/-- The unconditional atom after choosing the last bin and then a uniform
prime in the resulting top band is at most 512 divided by p times V. -/
theorem top_prime_atom (s : Slot) (P : s.Label → ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hx : ∀ i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X ≤ (s.bin i).x)
    (hP : ∀ i, (P i : ℝ) ≤ X * (s.bin i).x ∧ X * (s.bin i).x < 2 * (P i : ℝ))
    (p : ℕ) :
    (∑ i, s.prior i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)) * p ≤
      512 / s.V := by
  have hV := s.V_pos
  by_cases h0 : p = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let I := univ.filter (fun i => p ∈ primes (P i))
  have hmass : ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
    refine mass_log_le s I (y := (p : ℝ) / (2*X)) (by positivity) fun i hi => ?_
    obtain ⟨hlo,hhi⟩ := (mem_primes.mp (mem_filter.mp hi).2).1
    have hlo' : (P i : ℝ) ≤ p := by exact_mod_cast hlo
    have hhi' : (p : ℝ) < 2 * P i := by exact_mod_cast hhi
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hhi', (hP i).1]
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hlo', (hP i).2]
  let f (i : s.Label) := 𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0
  have hz (i : s.Label) (hi : i ∉ I) : f i = 0 := by
    have h : p ∉ primes (P i) := fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    simp [f, expect_eq_sum_div_card, h]
  change (∑ i, s.prior i * f i) * p ≤ 512 / s.V
  rw [← sum_subset (subset_univ I) (fun i _ hi => by rw [hz i hi, mul_zero])]
  rw [le_div_iff₀ hV, sum_mul, sum_mul]
  calc
    _ ≤ ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x * 32 := by
      refine sum_le_sum fun i hi => ?_
      have hx0 := (s.bin i).x_pos
      have hsize : 200^4 ≤ P i := by
        have h : (200 : ℝ)^4 ≤ P i := by
          linarith only [(hx i).1, (hP i).2, mul_le_mul_of_nonneg_right hX hx0.le]
        exact_mod_cast h
      have hsq : (P i : ℝ) ≤ (s.bin i).x^2 :=
        (hP i).1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (hx i).2 hx0.le)
      have hb := one_band hsize hsq (mem_filter.mp hi).2
      calc
        _ = (s.bin i).mass * (f i * p) := by
          rw [Slot.prior]
          field_simp
        _ ≤ (s.bin i).mass * (32 * Real.log (s.bin i).x) :=
          mul_le_mul_of_nonneg_left hb (s.bin i).mass_pos.le
        _ = _ := by ring
    _ ≤ _ := by rw [← sum_mul]; linarith only [hmass]

end Chowla.Bins
end
end

-- Chowla.Bins.Last
/-! # The final prime band

These bounds allow any indexing of the selected suffix sites. They also
allow either integer or dyadic rounding when choosing the prime band.
Three suffix slots suffice for the separation used in record counting.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

variable {ι : Type*} [Fintype ι] {Q K P : ℕ}

namespace Supply

private theorem prod_ratios (Q z : ℕ) :
    X Q 0 * ∏ t ∈ range z, (X Q (t+1) / X Q t) = X Q z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [prod_range_succ, ← mul_assoc, ih, mul_div_cancel₀ _ (X_pos ..).ne']

variable (s : Supply Q)

/-- The product of any selection of earlier bin lengths is bounded by
the deterministic envelope immediately before the next site. -/
theorem selection_X (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) :
    Fixed.X (chosen (s.site ∘ t) a) ≤ X Q z := by
  let b := chosen (s.site ∘ t) a
  let g := fun u => X Q (u+1) / X Q u
  have h₁ (u : ℕ) : 1 ≤ g u := (one_le_div (X_pos ..)).mpr (X_mono Q (Nat.le_succ u))
  have ht : univ.image t ⊆ range z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hz i)
  calc
    _ ≤ ∏ u ∈ range z, g u := by
      refine prod_le_prod_of_injOn₀ t hi.injOn ht (fun i _ => ?_)
        (fun i _ => (b i).x_pos.le) (fun u _ _ => h₁ u)
      exact (le_div_iff₀ (X_pos ..)).mpr
        ((mul_comm _ _).le.trans (s.site_X (t i) (a i)))
    _ ≤ _ := (le_mul_of_one_le_left
      (prod_nonneg (fun u _ => zero_le_one.trans (h₁ u))) (X_gt_one Q 0).le).trans_eq
        (prod_ratios Q z)

/-- The geometric input to the last-slot atom estimate. -/
theorem last_dominates (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) (i : (s.site z).Label) :
    (200 : ℝ)^4 * 2 ≤ ((s.site z).bin i).x ∧
      Fixed.X (chosen (s.site ∘ t) a) ≤ ((s.site z).bin i).x := by
  have hl : (200 : ℝ)^4 ≤ X Q z := s.ranges.large.trans (X_mono _ (Nat.zero_le _))
  have h₁ := (s.adm z).lo i
  constructor
  · exact (by norm_num : (200 : ℝ)^4 * 2 ≤ ((200 : ℝ)^4)^4).trans
      ((pow_le_pow_left₀ (by norm_num) hl _).trans h₁)
  · exact (s.selection_X t hi hz a).trans
      ((le_self_pow₀ (X_gt_one Q z).le (by decide)).trans h₁)

omit [Fintype ι] in
theorem selection_lower (t : ι → ℕ) {z : ℕ} (hz : ∀ i, z ≤ t i)
    (hK : (K : ℝ) ≤ X Q z) (a : Label (s.site ∘ t)) (i : ι) :
    (K : ℝ)^4 ≤ (chosen (s.site ∘ t) a i).x :=
  (pow_le_pow_left₀ (by positivity) (hK.trans (X_mono Q (hz i))) _).trans
    ((s.adm (t i)).lo (a i))

omit [Fintype ι] in
theorem selection_separate (t : ι → ℕ) (hi : Function.Injective t) :
    StageBins.Separate (s.site ∘ t) :=
  fun _ _ h => s.site_separate (hi.ne h)

theorem selection_d_le (t : ι → ℕ) (a : Label (s.site ∘ t))
    (c : Fixed.Choice (chosen (s.site ∘ t) a)) :
    (Fixed.d (chosen (s.site ∘ t) a) c : ℝ) ≤
      (1 + 1/(n Q : ℝ)^2)^(Fintype.card ι) * Fixed.X (chosen (s.site ∘ t) a) := by
  let b := chosen (s.site ∘ t) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        (s.adm (t i)).narrow (a i) _ (c i).property)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; rfl

end Supply

/-- A suffix with sufficiently many slots above the initial segment cutoff K. -/
structure SeparatedBand (K P : ℕ) (b : ι → Bin) : Prop where
  cutoff : 4 ≤ K
  count : 3 ≤ Fintype.card ι
  wide : ∀ i, (K : ℝ)^4 ≤ (b i).x
  lo : (P : ℝ) ≤ Fixed.X b
  hi : Fixed.X b < 2 * (P : ℝ)

namespace SeparatedBand

variable {b : ι → Bin}

theorem of_floor (hK : 4 ≤ K) (hc : 3 ≤ Fintype.card ι)
    (hw : ∀ i, (K : ℝ)^4 ≤ (b i).x) :
    SeparatedBand K ⌊Fixed.X b⌋₊ b := by
  have hone : 1 ≤ Fixed.X b := one_le_prod₀ fun i _ => (b i).hx
  have h₁ : (1 : ℝ) ≤ ⌊Fixed.X b⌋₊ :=
    by exact_mod_cast (show 1 ≤ ⌊Fixed.X b⌋₊ from Nat.floor_pos.mpr hone)
  exact ⟨hK,hc,hw,Nat.floor_le (Fixed.X_pos b).le,
    by linarith only [h₁,Nat.lt_floor_add_one (Fixed.X b)]⟩

variable (g : SeparatedBand K P b)
include g

theorem large : K^9 ≤ P := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  have he : (K : ℝ)^12 ≤ Fixed.X b := by
    calc
      _ = ((K : ℝ)^4)^3 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^(Fintype.card ι) :=
        pow_le_pow_right₀ (one_le_pow₀ (by linarith)) g.count
      _ = ∏ _i : ι, (K : ℝ)^4 := by rw [prod_const,card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => g.wide i)
  have h₃ : 2 ≤ (K : ℝ)^3 :=
    (by linarith : (2 : ℝ) ≤ K).trans (le_self_pow₀ (by linarith) (by decide))
  have h : 2 * (K : ℝ)^9 ≤ (K : ℝ)^12 := by
    rw [show 12 = 3+9 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  exact_mod_cast (by linarith only [h,he,g.hi] : (K : ℝ)^9 ≤ P)

theorem lower : ∀ p ∈ Fixed.S b, K^3 < p := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have h : K^4 ≤ p := by exact_mod_cast (g.wide i).trans ((b i).lo p hi)
  exact (Nat.pow_lt_pow_right (by have := g.cutoff; omega) (by decide : 3 < 4)).trans_le h

/-- Separation by a power of the initial segment cutoff pays for the public
residue table of the suffix. -/
theorem record : ∀ p ∈ Fixed.S b, p*K^7 ≤ P := by
  classical
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  let S := (univ : Finset ι).erase i
  have hc : 2 ≤ S.card := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ i), card_univ]
    have := g.count
    omega
  have hs : (K : ℝ)^8 ≤ ∏ j ∈ S, (b j).x := by
    calc
      _ = ((K : ℝ)^4)^2 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^S.card := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hc
      _ = ∏ _j ∈ S, (K : ℝ)^4 := by rw [prod_const]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => g.wide j)
  have hh : 2 * ((p : ℝ)*K^7) ≤ Fixed.X b := by
    calc
      _ = (2*p : ℝ)*K^7 := (mul_assoc _ _ _).symm
      _ ≤ ((b i).x * K) * (K : ℝ)^7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [(b i).hi p hi, mul_le_mul_of_nonneg_left hk (b i).x_pos.le]
      _ = (b i).x * (K : ℝ)^8 := by ring
      _ ≤ (b i).x * ∏ j ∈ S, (b j).x :=
        mul_le_mul_of_nonneg_left hs (b i).x_pos.le
      _ = Fixed.X b := mul_prod_erase _ (fun j => (b j).x) (mem_univ i)
  exact_mod_cast (by linarith only [hh,g.hi] : (p : ℝ)*K^7 ≤ P)

theorem upper : ∀ p ∈ Fixed.S b, p < P := by
  intro p hp
  have hk := g.cutoff
  have h : 1 < K^7 := one_lt_pow₀ (by omega) (by decide)
  exact (lt_mul_of_one_lt_right (Fixed.prime b hp).pos h).trans_le (g.record p hp)

theorem d_lower (c : Fixed.Choice b) : P ≤ Fixed.d b c := by
  exact_mod_cast g.lo.trans (Fixed.X_le b c)

theorem d_upper (c : Fixed.Choice b) (hc : (Fixed.d b c : ℝ) ≤ 3/2 * Fixed.X b) :
    Fixed.d b c ≤ 3*P := by
  exact_mod_cast (by linarith only [hc,g.hi] : (Fixed.d b c : ℝ) ≤ 3*P)

end SeparatedBand

end Chowla.Bins
end
end

-- Chowla.Prefix.Scheduled
/-! # The initial segment cut on the scheduled slots -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scheduled

variable {Q P : ℕ}

/-- The maximum initial segment length used as the record budget parameter. -/
abbrev cutoff (Q : ℕ) := ⌊X Q (h Q * k Q)⌋₊

/-- The initial segment slots, ordered by stage and by position within the stage. -/
abbrev slots (s : Bins.Supply Q) := s.block (h Q)

theorem cutoff_lower (a : Ranges Q) : Q^2 ≤ cutoff Q := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine le_trans ?_ (a.base.trans (X_mono Q (Nat.zero_le _)))
  exact pow_le_pow_left₀ (Nat.cast_nonneg Q) (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) 2

theorem cutoff_large (a : Ranges Q) : 200 ≤ cutoff Q := by
  apply Nat.le_floor
  refine le_trans ?_ (a.large.trans (X_mono Q (Nat.zero_le _)))
  norm_num

theorem top (a : Ranges Q) (hp : cutoff Q ^ 6 ≤ P) : 3 * cutoff Q < P := by
  have hk := cutoff_large a
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)).trans hp)

/-- Every initial segment slot has early-slot reciprocal mass. -/
theorem volume (s : Bins.Supply Q) (i : Fin (h Q) × Fin (k Q)) :
    log (u Q)^10 ≤ (slots s i).V := by
  have hi : i.1.val * k Q + i.2.val < h Q * k Q := by
    have hmul := Nat.mul_le_mul_right (k Q) (show i.1.val + 1 ≤ h Q from i.1.isLt)
    rw [Nat.succ_mul] at hmul
    exact (Nat.add_lt_add_left i.2.isLt _).trans_le hmul
  simpa only [v, ite_eq_left hi] using s.volume (i.1.val * k Q + i.2.val)

/-- The same initial threshold works for every possible supply of slots. -/
theorem budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2 := by
  filter_upwards [Block.early_eventually hε] with Q h s
  exact h (slots s) (volume s)

theorem step_range (a : Large Q) : Sample.Schedule.L Q ^ h Q ≤ 3/2 :=
  (pow_le_pow_right₀ (L_ge_one Q) a.hm).trans a.L_m

theorem length (s : Bins.Supply Q) (b : Label (slots s)) :
    Q^2 * Block.step (chosen (slots s) b) ≤ cutoff Q := by
  exact Block.length_le _ ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) 2).trans
    s.ranges.base) (s.block_X _ b)

theorem cap (a : Large Q) (s : Bins.Supply Q) (b : Label (slots s))
    {B₀ : ℝ} (hB : 0 ≤ B₀) :
    B₀ * (Fixed.cap (chosen (slots s) b))^2 ≤ B Q B₀ (h Q) :=
  Block.cap_le _ hB fun j => s.stage_cap j.val (j.isLt.trans_le a.hm) (fun i => b (j,i))

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Costs
/-! # Uniform numerical bounds for the prime-row comparison -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Scheduled

variable {Q P : ℕ} {B₀ ε : ℝ}

private def majorant (Q : ℕ) : ℝ := exp (5 * exp (u Q / 4))

private theorem majorant_sq (a : Large Q) : majorant Q ^ 2 ≤ (Q:ℝ) := by
  have hw : 10 ≤ exp (3 * u Q / 4) := by
    linarith only [a.hu, add_one_le_exp (3*u Q/4)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le
  rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u] at he
  have hq : (0:ℝ) < Q := zero_lt_one.trans a.q1
  rw [← log_le_log_iff (by unfold majorant; positivity) hq, Real.log_pow,
    majorant, log_exp, Nat.cast_ofNat]
  linarith only [he]

private theorem u_le_majorant (a : Large Q) : u Q ≤ majorant Q := by
  unfold majorant
  linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (5 * exp (u Q / 4))]

private theorem majorant_le (a : Large Q) : majorant Q ≤ (Q:ℝ) :=
  (le_self_pow₀ (a.u1.trans (u_le_majorant a)) (show (2:ℕ) ≠ 0 by decide)).trans
    (majorant_sq a)

theorem log_prime_scale (a : Large Q) (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    log P ≤ exp (exp (u Q / 4)) := by
  have hn : (n Q:ℝ)^7 ≤ u Q ^ 14 := by
    rw [show (14:ℕ) = 2*7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) a.nhi 7
  refine (Real.log_le_log (Nat.cast_pos.mpr hp) hX).trans ?_
  rw [log_X]
  apply exp_le_exp.mpr
  linarith only [a.late_E (show n Q ≤ n Q from le_rfl), hn,
    a.tiny_pow (show 14 ≤ 20 by decide), (by positivity : 0 ≤ (n Q:ℝ)^7)]

private theorem product_bound (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    (B Q B₀ (h Q))^2 * log P ≤ majorant Q := by
  have hB : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
    rw [← log_le_log_iff (B_pos Q (zero_lt_one.trans_le hb) _) (exp_pos _), log_exp]
    exact a.log_B hb hb' a.hm
  refine (mul_le_mul_of_nonneg_left (log_prime_scale a hp hX) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B_pos _ (zero_lt_one.trans_le hb) _).le hB 2) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add, majorant]
  exact congrArg exp (by ring)

/-- On the actual schedule the explicit prime-row cost conditions reduce
to upper and lower bounds for the single prime scale and the seed cap. -/
theorem costs (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hP : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hε : 20000000 ≤ ε^2 * u Q) :
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt (top a.ranges hP)
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
  have hB := a.B_one hb (h Q)
  have hqK : (Q:ℝ)^2 ≤ cutoff Q := by exact_mod_cast cutoff_lower a.ranges
  refine ⟨cutoff_large a.ranges, hP, ?_, hq, hqK, hB, ?_, ?_⟩
  · have h₁ : exp (exp (u Q / 4)) ≤ majorant Q :=
      exp_le_exp.mpr (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    exact (log_prime_scale a hp hX).trans ((h₁.trans (majorant_le a)).trans
      ((le_self_pow₀ a.q1.le (by decide : (2:ℕ) ≠ 0)).trans hqK))
  · have ht : 4 ≤ exp (3 * exp (u Q / 4)) := by
      linarith only [a.hu, add_one_le_exp (u Q/4), add_one_le_exp (3 * exp (u Q/4))]
    have he : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
      rw [← log_le_log_iff (zero_lt_one.trans_le hB) (exp_pos _), log_exp]
      exact a.log_B hb hb' a.hm
    refine (mul_le_mul ht he (zero_le_one.trans hB) (exp_pos _).le).trans
      (le_trans ?_ (majorant_le a))
    rw [← exp_add, majorant, show (3:ℝ)*exp (u Q/4) + 2*exp (u Q/4) = 5*exp (u Q/4) by ring]
  · have h := hε.trans (mul_le_mul_of_nonneg_left (u_le_majorant a) (sq_nonneg _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (product_bound a hb hb' hp hX) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (a.u1.trans (u_le_majorant a)))).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (majorant_sq a) (sq_nonneg _)

theorem costs_eventually (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
      cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
      Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  filter_upwards [large, u_atTop.eventually_ge_atTop (20000000 / ε^2)]
    with Q a hu B₀ P hb hb' hP hX
  exact costs a hb hb' hP hX ((div_le_iff₀ (pow_pos hε 2)).mp hu |>.trans_eq (mul_comm _ _))

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Construction
/-! # The concrete initial segment in the paired prime construction

The family below uses exactly the initial seed, scheduled slots, products
of rounded stage lengths, and one common suffix prime band. It has no input
hypotheses about the number of labels or the size of the public record.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ B₀ e : ℝ} {cut : Cut}

/-- All the scale hypotheses for the initial segment follow from the slot bounds. -/
def scale (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) :
    Scale (slots s) Q P (cutoff Q) :=
  Block.scale (slots s) (step_range a) (s.block_separate _) s.ranges.hQ
    (s.block_lower _) (top s.ranges hp) (length s)
    (fun b c j => s.stage_d_le j.val (fun i => b (j,i)) (fun i => c (j,i)))

/-- The time and dictionary lengths are the initial lengths multiplied
by the same product of rounded stage factors. -/
theorem scale_lengths (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (b : Label (slots s)) :
    (scale a s hp).T b = Q * Block.step (chosen (slots s) b) ∧
    (scale a s hp).H b = Q^2 * Block.step (chosen (slots s) b) :=
  ⟨rfl,rfl⟩

theorem scale_weight (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z =
      Divisors.W A U V z * Fixed.L (chosen (slots s) b) z :=
  rfl

theorem scale_bound (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z ≤ B Q (V / Divisors.mass A) (h Q) :=
  ((scale a s hp).weight_bound hw b z).trans (cap a s b (zero_le_one.trans hw.capLo))

/-- Uniform numerical conditions on the initial scale. They do not
depend on the fitted prediction or the suffix choices. -/
structure Ready (N Q : ℕ) (ε : ℝ) : Prop where
  large : Large Q
  start : N ≤ Q
  budget : ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2
  comparison : ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
    cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε

theorem ready_eventually (N : ℕ) (hε : 0 < ε) : ∀ᶠ Q in atTop, Ready N Q ε := by
  filter_upwards [large, eventually_ge_atTop N, budget_eventually hε, costs_eventually hε]
    with Q ha hN hb hc
  exact ⟨ha, hN, hb, hc⟩

theorem Ready.start_le (a : Ready N Q ε) : N ≤ cutoff Q :=
  a.start.trans ((by rw [sq]; exact Nat.le_mul_self Q : Q ≤ Q^2).trans
    (cutoff_lower a.large.ranges))

theorem Ready.mass (a : Ready N Q ε) (cut : Cut)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε) :
    ((scale a.large s hp).family (ofWeights hw)).Mass ε :=
  (scale a.large s hp).mass_of_weights hw cut hδ (a.budget s)

/-- At each fixed suffix the remaining row estimate can be proved along
the simultaneous refinement filter. No particular accuracy is required
until extracting the final prediction. -/
theorem Ready.candidate (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s hp).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) e Y) :
    Combine.Candidate cut ε N e :=
  (scale a.large s hp).candidate_of_eventual hw a.start_le hε hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi hp hX) he

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Setting
/-! # Arithmetic setting for the suffix rows

A single factorial can be used for all complete-period integrals. Only
the smaller initial segment modulus is exposed to the row decoder.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
    (G : Scale s Q P K) (Z : Seed Q)

theorem W_period (a : Label s) :
    Haar.Depends (3*K).factorial ((G.family Z).W a) :=
  (Z.weight_period.of_dvd G.seed_dvd).mul
    ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))

theorem W_mul {d : ℕ} (hd : (3*K).factorial.Coprime d) (a : Label s) (n : ℕ) :
    (G.family Z).W a (d*n) = (G.family Z).W a n :=
  congrArg₂ (· * ·) (Z.weight_mul (hd.of_dvd_left G.seed_dvd).symm n)
    ((Fixed.L_flags (chosen s a)).mul (fun _ hr =>
      hd.of_dvd_left ((Fixed.prime_dvd_q _ hr).trans (G.chosen_dvd a))) n)

theorem W_mean_le {M : ℕ} [NeZero M] (hm : (3*K).factorial ∣ M) (a : Label s) :
    Haar.mean M ((G.family Z).W a) ≤ 1 := by
  have hd := G.seed_dvd.trans hm
  have hq := (G.chosen_dvd a).trans hm
  have h := Haar.mean_mul M hd hq
    (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
    (Fixed.L_dep (chosen s a))
  rw [((G.separate.fixed a).L_density hq).integral, mul_one] at h
  exact h.le.trans ((Haar.mean_mono M Z.weight_le).trans_eq (Z.uncut_mean hd))

end Scale

namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ R₀ ξ : ℝ} {J : Type*} [Fintype J]

/-- The suffix only needs separation and size information. All arithmetic
hypotheses on the old weight follow from the actual construction. -/
theorem Ready.setting (a : Ready N Q ε) (s : Bins.Supply Q)
    (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s))
    {M : ℕ} [NeZero M] (hM : (2*P).factorial ∣ M) (j : J → Bin)
    (hs : Fixed.Separate j) (hlo : ∀ c, P ≤ Fixed.d j c)
    (hhi : ∀ c, Fixed.d j c ≤ 3 * P)
    (hl : ∀ p ∈ Fixed.S j, 3 * cutoff Q < p) (hu : ∀ p ∈ Fixed.S j, p < P)
    (hcap : Fixed.cap j ≤ R₀) (hr : 1 + 16 * log P ≤ R₀)
    (hξ : 1 / (cutoff Q : ℝ) ≤ ξ) :
    Rows.Setting M P ((scale a.large s hp).H b) (3*cutoff Q).factorial j
      (((scale a.large s hp).family (ofWeights hw)).W b)
      (B Q (V / Divisors.mass A) (h Q)) R₀ ξ := by
  let G := scale a.large s hp
  have hc := a.comparison _ _ hw.capLo hw.capHi hp hX
  have ht := G.top
  have hb := G.length b
  have hk := hc.length
  have hK : (200:ℝ) ≤ cutoff Q := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ cutoff Q := by linarith only [hK]
  have hpk : (cutoff Q : ℝ) ≤ (primes P).card :=
    (le_self_pow₀ hk1 (show (4:ℕ) ≠ 0 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hc.band_card)
  have hpr : (0:ℝ) < (primes P).card := (zero_lt_one.trans_le hk1).trans_le hpk
  have hbase : (3*cutoff Q).factorial ∣ M :=
    (Nat.factorial_dvd_factorial (show 3*cutoff Q ≤ 2*P by omega)).trans hM
  have hcop (p) (h : p ∈ Fixed.S j) : (3*cutoff Q).factorial.Coprime p :=
    ((Fixed.prime j h).coprime_factorial_of_lt (hl p h)).symm
  refine ⟨?_, ?_, hs, card_pos.mp (Nat.cast_pos.mp hpr),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hk1) hpk).trans hξ, ?_, hcap, hlo, hhi,
    ?_, hu, hbase, ?_, ?_, hcop, ?_, G.W_period _ b, (G.family _).W_nonneg b,
    scale_bound a.large s hp hw b, G.W_mean_le _ hbase b, ?_, fun p h => G.W_prime _ h b⟩
  · have hq := a.large.hQ
    rw [(scale_lengths a.large s hp b).2]
    exact (by nlinarith only [hq] : 8 ≤ Q^2).trans
      (Nat.le_mul_of_pos_right _ (Block.step_pos _))
  · change G.H b < P
    omega
  · refine le_trans (add_le_add le_rfl ?_) hr
    rw [div_le_iff₀ hpr]
    linarith only [Sieve.prime_count hc.large_band]
  · intro p h
    exact hb.trans_lt ((show cutoff Q ≤ 3 * cutoff Q by omega).trans_lt (hl p h))
  · exact hs.q_dvd fun p h =>
      (Nat.dvd_factorial (Fixed.prime j h).pos (show p ≤ 2*P from by have := hu p h; omega)).trans hM
  · exact fun p h =>
      (Nat.dvd_factorial (mem_primes.mp h).2.pos (mem_primes.mp h).1.2.le).trans hM
  · exact fun p h => ((mem_primes.mp h).2.coprime_factorial_of_lt
      (ht.trans_le (mem_primes.mp h).1.1)).symm
  · intro c
    exact G.W_mul _ (Nat.Coprime.prod_right fun i _ =>
      hcop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)) b

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Selection
/-! # Selecting the suffix after the common refinement

The row estimates for different suffixes are allowed to depend on the fit.
Simultaneous refinement at finitely many precisions makes the entire averaged
estimate available before selecting a single prime band.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q N : ℕ} {A : Finset ℕ} {U V ε δ : ℝ} {cut : Cut}

/-- Extract one common suffix from a weighted mean bound which holds
eventually along the simultaneous refinement filter. -/
theorem Ready.select (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (P : J → ℕ) (hp : ∀ j, cutoff Q ^ 6 ≤ P j) (hX : ∀ j, (P j:ℝ) ≤ X Q (n Q))
    (hr : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∃ e : J → ℝ,
      (∀ j, (scale a.large s (hp j)).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) (e j) Y) ∧
      ∑ j, w j * e j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  let t := ε / ((3*cutoff Q).factorial : ℝ)
  have hm : (0:ℝ) < (3*cutoff Q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*cutoff Q).factorial:ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∀ j, Fit cut (cutoff Q * P j * 32) Y (t^2) :=
    Filter.eventually_all.mpr fun j => Ascent.eventually_fit cut _ (pow_pos ht 2)
  obtain ⟨Y, hf, e, hrec, he⟩ := (hfit.and hr).exists
  refine Combine.Candidate.select w e hw₀ h1 ?_ he
  intro j
  obtain ⟨σ,hσ,R,hrecord,herr⟩ := hrec j
  let G := scale a.large s (hp j)
  have htime (b : Label (slots s)) : G.T b * P j * 32 ≤ cutoff Q * P j * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le b).trans (G.length b)))
  exact G.candidate hw R a.start_le hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi (hp j) (hX j)) hrecord (hf j) htime ht.le hprec herr

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Words
/-! # Reusing the actual block dictionaries in the row decoder

The row alphabet is the upper word and one residue. Both words used
in fitting are drawn from the original dictionaries. The final upper
window is shortened by monotonicity of the unnormalized error.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Row

variable {H T P K M m F : ℕ} {cut : Cut} {Y : Obs}
    {B₀ R δ D t τ : ℝ} {W : ℕ → ℝ}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}

abbrev Letter (a : Ascent.Code H) := ↥a.book

theorem card (a : Ascent.Code H) : Fintype.card (Letter a) = a.book.card :=
  Fintype.card_coe _

def pick (a : Ascent.Code H) (X n : ℕ) : Letter a := ⟨_, a.mem X n⟩

def unpack (a : Ascent.Code H) (z : Letter a) : Fin H → ℝ := z.val

theorem one (a : Ascent.Code H) (z : Letter a) (i : Fin H) : |unpack a z i| ≤ 1 :=
  a.bound _ z.property _

theorem shorten {l v : ℕ} (h : l ≤ v) (a : Ascent.Code H)
    (hy : UnitBound Y) (hw : Bdd fun _ n => W n) (hn : ∀ n, 0 ≤ W n) :
    Rows.err cut l W a.read (Rows.view H Y) ≤ v * Ascent.err cut v Y W a := by
  rw [← Rows.ascent_err cut v a hy hw]
  exact I_prefix cut h
    (Rows.bdd_distance hw (show Rows.One a.read from a.abs_le) (Rows.one_view hy H))
    (fun X n => Rows.distance_nonneg hn n _ _)

/-- The right-hand side of the normalized estimate for one row. -/
def price (cut : Cut) (T P : ℕ) (j : J → Bin) (W : ℕ → ℝ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H)) (δ : ℝ) (Y : Obs) : ℝ :=
  250000 *
    (128 * Ascent.err cut (128*T) Y (Rows.lowerW j W P) a +
     128 * Ascent.err cut (128*(P*T)) Y (Rows.upperW j W) z + δ)

theorem bound [NeZero M]
    (s : Rows.Setting M P H m j W B₀ R δ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H))
    (hT : 0 < T) (hy : Fit cut F Y τ)
    (hr : Rows.Rate B₀ R δ D t)
    (hcost : log ((a.book.card*a.book.card:ℕ):ℝ) + 18 ≤ t * H * δ)
    (hl : 3*P*(T*128) ≤ F) (hc : Rows.maxWeight P B₀ R * τ ≤ δ)
    [Nonempty (Letter a)] :
    Combine.before cut T P H W (s.record (pick z)) (s.decode (unpack a) (unpack z)) Y ≤
      price cut T P j W a z δ Y := by
  have hcost' : log (Fintype.card (Letter a × Letter a)) + 18 ≤ t * H * δ := by
    rw [Fintype.card_prod, card]
    exact hcost
  have hp := s.P_pos
  refine (s.before_rate (one a) (one z) (pick a) (pick z) hT hy hr hcost' hl hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · change Rows.err cut (T*128) (Rows.lowerW j W P) a.read (Rows.view H Y) / T ≤ _
    rw [Nat.mul_comm T 128, Rows.ascent_err cut _ a hy.bound s.lower_bdd, Nat.cast_mul]
    push_cast
    field_simp
    exact le_rfl
  · have hlen : T*P*32 ≤ 128*(P*T) := by
      rw [Nat.mul_comm P T, Nat.mul_comm 128]
      exact Nat.mul_le_mul_left _ (by decide)
    refine (div_le_div_of_nonneg_right
      (shorten (cut := cut) hlen z hy.bound s.upper_bdd s.upper_nonneg)
      (by positivity : 0 ≤ (T:ℝ)*P)).trans ?_
    push_cast
    field_simp
    exact le_rfl

omit [DecidableEq J] in
theorem size (z : Ascent.Code (P*H)) (hK : 200 ≤ K)
    (g : Bins.SeparatedBand K P j) (hlog : log P ≤ K)
    (hcost : (K:ℝ)^6 * log z.book.card ≤ P) (hs : Fixed.Separate j) :
    (K:ℝ)^5 * log (Fintype.card (Rows.Alphabet (Letter z) (3*K).factorial j)) ≤ P := by
  unfold Rows.Alphabet
  rw [Fintype.card_prod, card, Fintype.card_fin]
  exact Combine.record_size hK g.large hlog z.card_pos hcost
    (Nat.factorial_pos _) le_rfl hs g.record

end Row

end Chowla.Prefix
end
end

-- Chowla.Prefix.Assembly
/-! # Assembling the row records for every initial segment

The decoder, the alphabet and the estimate of its cost are all obtained
from a pair of actual block codes. No uniform error in the suffix label
is needed.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}
    {Q P K M : ℕ} {U V ε δ B₀ R D t τ : ℝ}
    {A : Finset ℕ} {cut : Cut} {Y : Obs}
    (G : Scale s Q P K) (hw : Sample.SeedWeights A U V ε Q)
    (a : ∀ b, Ascent.Code (G.H b)) (z : ∀ b, Ascent.Code (P * G.H b))

def rowCost (cut : Cut) (j : J → Bin) (δ : ℝ) (Y : Obs) : ℝ :=
  ∑ b, prior s b * Row.price cut (G.T b) P j ((G.family (ofWeights hw)).W b)
    (a b) (z b) δ Y

theorem messages [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P)
    (hfit : ∀ b, Fit cut (3*P*(G.T b*128)) Y τ)
    (hc : Rows.maxWeight P B₀ R * τ ≤ δ) :
    G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let hn : ∀ b, Nonempty (Row.Letter (a b)) := fun b => ⟨Row.pick (a b) 0 0⟩
  let σ (b) := Rows.Alphabet (Row.Letter (z b)) (3*K).factorial j
  let r : Combine.Records (G.family (ofWeights hw)) B₀ σ := {
    pick := fun b => (l b).record (Row.pick (z b))
    row := fun b => (l b).decode (Row.unpack (a b)) (Row.unpack (z b))
    decodes := fun b => (l b).decodes _ _ (Row.one (a b)) }
  refine ⟨σ, inferInstance, r, fun b => Row.size (z b) hK g hlog (hz b) (l b).separate, ?_⟩
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (StageBins.prior_nonneg s b)
  exact Row.bound (l b) (a b) (z b) (G.time_pos b) (hfit b) hr (ha b) le_rfl hc

theorem messages_eventually [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let w := Rows.maxWeight P B₀ R
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label s))
  have hw₀ : 0 ≤ w := (l b).cap_nonneg
  have hw₁ : 0 < w + 1 := by linarith
  have ht := div_pos hr.small hw₁
  have hlim : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∀ b, Fit cut (3*P*(G.T b*128)) Y (δ/(w+1)) :=
    Filter.eventually_all.mpr fun _ => Ascent.eventually_fit cut _ ht
  have hprec : w * (δ/(w+1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show w ≤ w+1 by linarith) ht.le).trans_eq
      (mul_div_cancel₀ _ hw₁.ne')
  exact hlim.mono fun _ hf => G.messages hw a z g hK hlog l hr ha hz hf hprec

end Scale

end Chowla.Prefix
end
end
