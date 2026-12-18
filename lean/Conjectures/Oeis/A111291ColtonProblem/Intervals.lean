import Conjectures.Oeis.A111291ColtonProblem.Tables

/- ===================== Mod2C_Checks.lean ===================== -/

/-
Module 2C: Bit-packed O(1) prime-table lookups, Zelinsky disjoint generator check for
Colton's conjecture through 14,090,240, zero-calculus lower bounds on `π(x)` for
`[101, 10^7]` and `[2000, 10^7]`, and `θ(10^7)` integral pinning.
-/

namespace ColtonTables

open Finset Real Chebyshev OeisA111291 ColtonSieve ColtonSWAR ColtonSmall ColtonFactor ColtonBase4096 ColtonPiAbel

/- ### Bit-packed O(1) kernel lookup tables (`20 bits` per entry) -/

def pack20 : List Nat → Nat
  | [] => 0
  | x :: xs => x + (pack20 xs <<< 20)

def get20 (tbl i : Nat) : Nat := (tbl >>> (20 * i)) % 1048576

private lemma get20_pack20 : ∀ (xs : List Nat) (i : Nat),
    (∀ x ∈ xs, x < 1048576) → i < xs.length → get20 (pack20 xs) i = xs[i]! := by
  intro xs
  induction xs with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    intro i hlt hi
    have hx : x < 1048576 := hlt x (by simp)
    have hxs : ∀ y ∈ xs, y < 1048576 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    cases i with
    | zero =>
      unfold get20 pack20
      simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq]
      rw [show (2 : Nat) ^ 20 = 1048576 by decide, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      rfl
    | succ j =>
      have hsh : (x + (pack20 xs <<< 20)) >>> 20 = pack20 xs := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
          show (2 : Nat) ^ 20 = 1048576 by decide,
          Nat.add_mul_div_right _ _ (by decide : 0 < 1048576), Nat.div_eq_of_lt hx, Nat.zero_add]
      have hget : get20 (pack20 (x :: xs)) (j + 1) = get20 (pack20 xs) j := by
        change ((x + (pack20 xs <<< 20)) >>> (20 * (j + 1))) % 1048576 = (pack20 xs >>> (20 * j)) % 1048576
        rw [show 20 * (j + 1) = 20 + 20 * j by omega, Nat.shiftRight_add, hsh]
      rw [hget, ih j hxs (by simpa using hi)]
      rfl

def P0p : Nat := pack20 ((List.range 513).map (fun j => exactPiSmall (16 * j)))
def P1p : Nat := pack20 P1.toList
def P2p : Nat := pack20 P2.toList
def P3p : Nat := pack20 P3.toList
def P4p : Nat := pack20 P4.toList
def P5p : Nat := pack20 P5.toList

set_option maxHeartbeats 0 in
private def packedBoundsCheck : PLift (
    P1.toList.length = 129 ∧ P1.toList.all (fun x => decide (x < 1048576)) = true ∧
    P2.toList.length = 385 ∧ P2.toList.all (fun x => decide (x < 1048576)) = true ∧
    P3.toList.length = 513 ∧ P3.toList.all (fun x => decide (x < 1048576)) = true ∧
    P4.toList.length = 433 ∧ P4.toList.all (fun x => decide (x < 1048576)) = true ∧
    P5.toList.length = 733 ∧ P5.toList.all (fun x => decide (x < 1048576)) = true) := ⟨by decide +kernel⟩

private lemma get20_array_eq (arr : Array Nat) (n : Nat)
    (hlen : arr.toList.length = n) (hlt : arr.toList.all (fun x => decide (x < 1048576)) = true)
    {j : Nat} (hj : j < n) : get20 (pack20 arr.toList) j = arr[j]! := by
  have h1 := get20_pack20 arr.toList j
    (fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hlt x hx)) (hlen ▸ hj)
  rw [h1]
  have hlt_a : j < arr.size := by rw [← Array.length_toList, hlen]; exact hj
  have hlt_l : j < arr.toList.length := hlen ▸ hj
  rw [getElem!_pos arr j hlt_a, getElem!_pos arr.toList j hlt_l]
  rfl

private lemma get20_pack20_map (f : Nat → Nat) (n : Nat) (hf : ∀ i < n, f i < 1048576)
    {j : Nat} (hj : j < n) :
    get20 (pack20 ((List.range n).map f)) j = f j := by
  have hlt : ∀ x ∈ (List.range n).map f, x < 1048576 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hf i (List.mem_range.mp hi)
  have hpos : j < ((List.range n).map f).length := by simp [hj]
  rw [get20_pack20 ((List.range n).map f) j hlt hpos, getElem!_pos ((List.range n).map f) j hpos]
  simp [List.getElem_map, List.getElem_range]

lemma P0p_correct {j : Nat} (hj : j ≤ 512) : get20 P0p j = Nat.primeCounting (16 * j) := by
  unfold P0p
  have hf : ∀ i < 513, exactPiSmall (16 * i) < 1048576 := by
    intro i hi
    rw [exactPiSmall_correct (by omega : 16 * i ≤ 8192)]
    have hle := Nat.monotone_primeCounting (show 16 * i ≤ 8192 by omega)
    have h8k : Nat.primeCounting 8192 = 1028 := by
      rw [← exactPiSmall_correct (by decide : 8192 ≤ 8192)]; decide +kernel
    omega
  rw [get20_pack20_map (fun i => exactPiSmall (16 * i)) 513 hf (by omega)]
  exact exactPiSmall_correct (by omega : 16 * j ≤ 8192)

lemma P1p_correct {j : Nat} (hj : j ≤ 128) : get20 P1p j = Nat.primeCounting (8192 + 64 * j) := by
  obtain ⟨h1l, h1b, _⟩ := packedBoundsCheck.down
  rw [P1p, get20_array_eq P1 129 h1l h1b (by omega), P1_correct j hj]

lemma P2p_correct {j : Nat} (hj : j ≤ 384) : get20 P2p j = Nat.primeCounting (16384 + 128 * j) := by
  obtain ⟨_, _, h2l, h2b, _⟩ := packedBoundsCheck.down
  rw [P2p, get20_array_eq P2 385 h2l h2b (by omega), P2_correct j hj]

lemma P3p_correct {j : Nat} (hj : j ≤ 512) : get20 P3p j = Nat.primeCounting (65536 + 512 * j) := by
  obtain ⟨_, _, _, _, h3l, h3b, _⟩ := packedBoundsCheck.down
  rw [P3p, get20_array_eq P3 513 h3l h3b (by omega), P3_correct j hj]

lemma P4p_correct {j : Nat} (hj : j ≤ 432) : get20 P4p j = Nat.primeCounting (327680 + 4096 * j) := by
  obtain ⟨_, _, _, _, _, _, h4l, h4b, _⟩ := packedBoundsCheck.down
  rw [P4p, get20_array_eq P4 433 h4l h4b (by omega), P4_correct j hj]

lemma P5p_correct {j : Nat} (hj : j ≤ 732) : get20 P5p j = Nat.primeCounting (2097152 + 16384 * j) := by
  obtain ⟨_, _, _, _, _, _, _, _, h5l, h5b⟩ := packedBoundsCheck.down
  rw [P5p, get20_array_eq P5 733 h5l h5b (by omega), P5_correct j hj]

def piLoFast (n : Nat) : Nat :=
  if n ≤ 256 then exactPiSmall n
  else if n ≤ 8192 then get20 P0p (n / 16)
  else if n ≤ 16384 then get20 P1p ((n - 8192) / 64)
  else if n ≤ 65536 then get20 P2p ((n - 16384) / 128)
  else if n ≤ 327680 then get20 P3p ((n - 65536) / 512)
  else if n ≤ 2097152 then get20 P4p ((n - 327680) / 4096)
  else get20 P5p ((n - 2097152) / 16384)

def piHiFast (n : Nat) : Nat :=
  if n ≤ 256 then exactPiSmall n
  else if n ≤ 8192 then get20 P0p ((n + 15) / 16)
  else if n ≤ 16384 then get20 P1p ((n - 8192 + 63) / 64)
  else if n ≤ 65536 then get20 P2p ((n - 16384 + 127) / 128)
  else if n ≤ 327680 then get20 P3p ((n - 65536 + 511) / 512)
  else if n ≤ 2097152 then get20 P4p ((n - 327680 + 4095) / 4096)
  else get20 P5p ((n - 2097152 + 16383) / 16384)

theorem piLoFast_le {n : Nat} (hn : n ≤ 14090240) : piLoFast n ≤ n.primeCounting := by
  unfold piLoFast
  split_ifs with h0 h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct (by omega)]
  · rw [P0p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P1p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P2p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P3p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P4p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P5p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)

theorem le_piHiFast {n : Nat} (hn : n ≤ 14090240) : n.primeCounting ≤ piHiFast n := by
  unfold piHiFast
  split_ifs with h0 h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct (by omega)]
  · rw [P0p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P1p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P2p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P3p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P4p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P5p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)

def piHiTblFast (n : Nat) : Nat :=
  if n ≤ 8192 then exactPiSmall n
  else if n ≤ 16384 then get20 P1p ((n - 8192 + 63) / 64)
  else if n ≤ 65536 then get20 P2p ((n - 16384 + 127) / 128)
  else if n ≤ 327680 then get20 P3p ((n - 65536 + 511) / 512)
  else if n ≤ 2097152 then get20 P4p ((n - 327680 + 4095) / 4096)
  else get20 P5p ((n - 2097152 + 16383) / 16384)

theorem le_piHiTblFast {n : Nat} (hn : n ≤ 14090240) : n.primeCounting ≤ piHiTblFast n := by
  unfold piHiTblFast
  split_ifs with h1 h2 h3 h4 h5
  · rw [exactPiSmall_correct h1]
  · rw [P1p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P2p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P3p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P4p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)
  · rw [P5p_correct (by omega)]; exact Nat.monotone_primeCounting (by omega)

/- ### Zelinsky disjoint generator count + Colton verification on `[0, 14090240]` -/

theorem prime_le_top {p k : Nat} (hp : p.Prime) (hd : p ∣ k) (hk : k ≠ 0) :
    p ≤ k.primeFactors.sup id :=
  Finset.le_sup (f := id) (hp.mem_primeFactors hd hk)

theorem product_good {k p : Nat} (hk : 0 < k ∧ 2 * k.divisors.card ∣ k) (hp : p.Prime)
    (hlt : k.primeFactors.sup id < p) : (k * p).IsRefactorable := by
  have hnd : ¬ p ∣ k := fun h => hlt.not_ge (prime_le_top hp h hk.1.ne')
  have hc : k.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  refine ⟨Nat.mul_pos hk.1 hp.pos, ?_⟩
  rw [Nat.Coprime.card_divisors_mul hc, hp.divisors, Finset.card_pair hp.ne_one.symm]
  simpa [Nat.mul_comm] using dvd_mul_of_dvd_left hk.2 p

theorem maxPrime_inj {k p l q : Nat} (hk : 0 < k) (hl : 0 < l)
    (hp : p.Prime) (hq : q.Prime) (hkp : k.primeFactors.sup id < p) (hlq : l.primeFactors.sup id < q)
    (h : k * p = l * q) : k = l ∧ p = q := by
  have step {u v r s : Nat} (hu : 0 < u) (hr : r.Prime) (hs : s.Prime)
      (hus : u.primeFactors.sup id < s) (heq : v * r = u * s) : r ≤ s := by
    have hd : r ∣ u * s := heq ▸ dvd_mul_left r v
    rcases hr.dvd_mul.mp hd with hdu | hds
    · exact (prime_le_top hr hdu hu.ne').trans hus.le
    · exact Nat.le_of_dvd hs.pos hds
  have he := le_antisymm (step hl hp hq hlq h) (step hk hq hp hkp h.symm)
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos h, rfl⟩

theorem seed_add_generated {B n : Nat} (hBn : B ≤ n) (G : Finset Nat)
    (hG : ∀ k ∈ G, 0 < k ∧ 2 * k.divisors.card ∣ k) :
    countRefactorableNat B +
      ∑ k ∈ G, ((n / k).primeCounting - (max (k.primeFactors.sup id) (B / k)).primeCounting) ≤
      countRefactorableNat n := by
  classical
  let seed := (Icc 1 B).filter Nat.IsRefactorable
  let choices (k : Nat) := Nat.primesLE (n / k) \ Nat.primesLE (max (k.primeFactors.sup id) (B / k))
  have specs {k p : Nat} (hp : p ∈ choices k) :
      p.Prime ∧ max (k.primeFactors.sup id) (B / k) < p ∧ p ≤ n / k := by
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    obtain ⟨hp3, hp4⟩ := Nat.mem_primesLE.mp hp1
    exact ⟨hp4, lt_of_not_ge (fun h => hp2 (Nat.mem_primesLE.mpr ⟨h, hp4⟩)), hp3⟩
  have hs (k : Nat) :
      (n / k).primeCounting - (max (k.primeFactors.sup id) (B / k)).primeCounting ≤ (choices k).card := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      show (choices k).card = _ from Finset.card_sdiff ..]
    exact Nat.sub_le_sub_left (Finset.card_le_card Finset.inter_subset_left) _
  let products := G.sigma choices
  have hpgt {k p : Nat} (hk : 0 < k) (hp : max (k.primeFactors.sup id) (B / k) < p) : B < k * p := by
    have h := (Nat.div_lt_iff_lt_mul hk).mp ((le_max_right _ _).trans_lt hp)
    simpa [Nat.mul_comm] using h
  let f : Nat ⊕ (Σ _k : Nat, Nat) → Nat := Sum.elim id (fun t => t.1 * t.2)
  calc
    _ ≤ seed.card + products.card := by
      dsimp only [products]
      rw [Finset.card_sigma]
      exact Nat.add_le_add_left (Finset.sum_le_sum (fun k _ => hs k)) _
    _ = (seed.disjSum products).card := (Finset.card_disjSum _ _).symm
    _ ≤ _ := by
      unfold countRefactorableNat
      apply Finset.card_le_card_of_injOn f
      · rintro (a | ⟨k, p⟩) h
        · have ha := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp h)
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp ha.1).1, (mem_Icc.mp ha.1).2.trans hBn⟩, ha.2⟩
        · obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp h)
          obtain ⟨hpp, hpl, hpu⟩ := specs hp
          have hgen := hG k hk
          have hgood := product_good hgen hpp ((le_max_left _ _).trans_lt hpl)
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hgood.1, ?_⟩, hgood⟩
          change k * p ≤ n
          simpa only [Nat.mul_comm p k] using (Nat.le_div_iff_mul_le hgen.1).mp hpu
      · rintro (a | ⟨k, p⟩) ha (b | ⟨l, q⟩) hb heq
        · exact congrArg Sum.inl heq
        · have ha' := (mem_Icc.mp (mem_filter.mp (Finset.inl_mem_disjSum.mp ha)).1).2
          obtain ⟨hl, hq⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hb)
          have hgt : B < l * q := hpgt (hG l hl).1 (specs hq).2.1
          change a = l * q at heq
          omega
        · have hb' := (mem_Icc.mp (mem_filter.mp (Finset.inl_mem_disjSum.mp hb)).1).2
          obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ha)
          have hgt : B < k * p := hpgt (hG k hk).1 (specs hp).2.1
          change k * p = b at heq
          omega
        · obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp ha)
          obtain ⟨hl, hq⟩ := Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hb)
          obtain ⟨rfl, rfl⟩ := maxPrime_inj (hG k hk).1 (hG l hl).1 (specs hp).1 (specs hq).1
            ((le_max_left _ _).trans_lt (specs hp).2.1) ((le_max_left _ _).trans_lt (specs hq).2.1) heq
          rfl

def primesLe100 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma primesLe100_prime : ∀ p ∈ primesLe100, p.Prime := by decide +kernel
private lemma primesLe100_nodup : primesLe100.Nodup := by decide +kernel
private lemma primesLe100_cov : ∀ p, p.Prime → p < 101 → p ∈ primesLe100 := by
  intro p hp hlt
  have : ∀ k : Fin 101, k.val.Prime → k.val ∈ primesLe100 := by decide +kernel
  exact this ⟨p, hlt⟩ hp

/-- Precomputed `(k, max(P+(k), 4096/k), piHiFast(max(P+(k), 4096/k)))` for 221 generators ≤ 10,000. -/
def gens10kInfo : List (Nat × Nat × Nat) := [
  (8, 512, 97), (12, 341, 70), (36, 113, 30), (72, 56, 16), (80, 51, 15), (96, 42, 13), (128, 32, 11), (180, 22, 8),
  (240, 17, 7), (252, 16, 6), (288, 14, 6), (384, 10, 4), (396, 11, 5), (448, 9, 4), (468, 13, 6), (480, 8, 4),
  (560, 7, 4), (612, 17, 7), (640, 6, 3), (672, 7, 4), (684, 19, 8), (720, 5, 3), (828, 23, 9), (864, 4, 2),
  (880, 11, 5), (896, 7, 4), (972, 4, 2), (1040, 13, 6), (1044, 29, 10), (1056, 11, 5), (1116, 31, 11), (1152, 3, 2),
  (1200, 5, 3), (1248, 13, 6), (1332, 37, 12), (1344, 7, 4), (1360, 17, 7), (1408, 11, 5), (1440, 5, 3), (1476, 41, 13),
  (1520, 19, 8), (1548, 43, 14), (1620, 5, 3), (1632, 17, 7), (1664, 13, 6), (1680, 7, 4), (1692, 47, 15), (1800, 5, 3),
  (1824, 19, 8), (1840, 23, 9), (1908, 53, 16), (1920, 5, 3), (2000, 5, 3), (2016, 7, 4), (2124, 59, 17), (2160, 5, 3),
  (2176, 17, 7), (2196, 61, 18), (2208, 23, 9), (2240, 7, 4), (2320, 29, 10), (2412, 67, 19), (2432, 19, 8), (2480, 31, 11),
  (2556, 71, 20), (2560, 5, 3), (2628, 73, 21), (2640, 11, 5), (2688, 7, 4), (2784, 29, 10), (2844, 79, 22), (2944, 23, 9),
  (2960, 37, 12), (2976, 31, 11), (2988, 83, 23), (3120, 13, 6), (3168, 11, 5), (3204, 89, 24), (3280, 41, 13), (3360, 7, 4),
  (3440, 43, 14), (3456, 3, 2), (3492, 97, 25), (3528, 7, 4), (3552, 37, 12), (3600, 5, 3), (3636, 101, 26), (3708, 103, 27),
  (3712, 29, 10), (3744, 13, 6), (3760, 47, 15), (3852, 107, 28), (3924, 109, 29), (3936, 41, 13), (3968, 31, 11), (4032, 7, 4),
  (4068, 113, 30), (4080, 17, 7), (4128, 43, 14), (4224, 11, 5), (4240, 53, 16), (4320, 5, 3), (4480, 7, 4), (4512, 47, 15),
  (4560, 19, 8), (4572, 127, 31), (4716, 131, 32), (4720, 59, 17), (4736, 37, 12), (4880, 61, 18), (4896, 17, 7), (4928, 11, 5),
  (4932, 137, 33), (4992, 13, 6), (5000, 5, 3), (5004, 139, 34), (5040, 7, 4), (5088, 53, 16), (5248, 41, 13), (5280, 11, 5),
  (5360, 67, 19), (5364, 149, 35), (5436, 151, 36), (5472, 19, 8), (5504, 43, 14), (5520, 23, 9), (5652, 157, 37), (5664, 59, 17),
  (5680, 71, 20), (5760, 5, 3), (5824, 13, 6), (5840, 73, 21), (5856, 61, 18), (5868, 163, 38), (6000, 5, 3), (6012, 167, 39),
  (6016, 47, 15), (6048, 7, 4), (6144, 3, 2), (6160, 11, 5), (6228, 173, 40), (6240, 13, 6), (6320, 79, 22), (6432, 67, 19),
  (6444, 179, 41), (6516, 181, 42), (6528, 17, 7), (6624, 23, 9), (6640, 83, 23), (6720, 7, 4), (6784, 53, 16), (6816, 71, 20),
  (6876, 191, 43), (6912, 3, 2), (6948, 193, 44), (6960, 29, 10), (7008, 73, 21), (7040, 11, 5), (7092, 197, 45), (7120, 89, 24),
  (7164, 199, 46), (7280, 13, 6), (7296, 19, 8), (7392, 11, 5), (7440, 31, 11), (7500, 5, 3), (7552, 59, 17), (7584, 79, 22),
  (7596, 211, 47), (7616, 17, 7), (7680, 5, 3), (7760, 97, 25), (7776, 3, 2), (7808, 61, 18), (7920, 11, 5), (7968, 83, 23),
  (8028, 223, 48), (8064, 7, 4), (8080, 101, 26), (8100, 5, 3), (8160, 17, 7), (8172, 227, 49), (8240, 103, 27), (8244, 229, 50),
  (8320, 13, 6), (8352, 29, 10), (8388, 233, 51), (8400, 7, 4), (8512, 19, 8), (8544, 89, 24), (8560, 107, 28), (8576, 67, 19),
  (8604, 239, 52), (8676, 241, 53), (8712, 11, 5), (8720, 109, 29), (8736, 13, 6), (8832, 23, 9), (8880, 37, 12), (8928, 31, 11),
  (9036, 251, 54), (9040, 113, 30), (9088, 71, 20), (9120, 19, 8), (9252, 257, 58), (9312, 97, 25), (9344, 73, 21), (9360, 13, 6),
  (9408, 7, 4), (9468, 263, 58), (9504, 11, 5), (9520, 17, 7), (9600, 5, 3), (9684, 269, 58), (9696, 101, 26), (9756, 271, 58),
  (9840, 41, 13), (9856, 11, 5), (9888, 103, 27), (9972, 277, 61), (10000, 5, 3)
]

def grid14M : List Nat := [
  4096, 4512, 4848, 5104, 5440, 5824, 6256, 6640, 6944, 7296, 7696, 8080, 8512, 8960,
  9408, 9792, 10112, 10432, 10816, 11200, 11520, 12032, 12416, 12800, 13248, 13760, 14272, 14720,
  15232, 15680, 16064, 16512, 17024, 17408, 17920, 18432, 19200, 19968, 20736, 21504, 22272, 22912,
  23680, 24320, 25088, 25728, 26624, 27520, 28416, 29440, 30720, 32000, 33024, 34304, 35712, 37248,
  38784, 40448, 42112, 43904, 45952, 48128, 50304, 52864, 55552, 58112, 60928, 64000, 67072, 70656,
  74752, 78848, 83456, 88064, 93184, 98816, 104448, 111104, 118272, 126464, 135168, 144384, 154112, 164864,
  176640, 189440, 204288, 219648, 237056, 255488, 274944, 297472, 321536, 348160, 376832, 405504, 438272, 475136,
  516096, 561152, 606208, 655360, 708608, 770048, 835584, 905216, 983040, 1069056, 1159168, 1257472, 1359872, 1470464,
  1593344, 1724416, 1863680, 2015232, 2162688, 2326528, 2506752, 2686976, 2883584, 3096576, 3309568, 3538944, 3784704, 4046848,
  4308992, 4587520, 4882432, 5193728, 5505024, 5849088, 6193152, 6569984, 6946816, 7340032, 7749632, 8159232, 8601600, 9043968,
  9502720, 9977856, 10452992, 10944512, 11452416, 11960320, 12484608, 13008896, 13549568, 14090240
]

set_option maxHeartbeats 0 in
private lemma gens10kInfo_valid :
    (gens10kInfo.map Prod.fst).IsChain (· < ·) ∧
    gens10kInfo.all (fun t =>
      let ft := fastTauTop 14 primesLe100 t.1
      let cut := max ft.2 (4096 / t.1)
      decide (0 < t.1 ∧ t.1 ≤ 10000 ∧ t.1 % (2 * ft.1) = 0 ∧ t.2.1 = cut ∧ t.2.2 = piHiFast cut)) = true := by
  decide +kernel

private lemma nodup_of_isChain_lt {L : List Nat} (h : L.IsChain (· < ·)) : L.Nodup :=
  List.Pairwise.nodup (List.isChain_iff_pairwise.mp h)

private def checkGridStep (a b : Nat) : Bool :=
  let lb := 307 + (gens10kInfo.map (fun t =>
    let q := a / t.1
    if q ≤ t.2.1 then 0 else piLoFast q - t.2.2)).sum
  decide (piHiFast b ≤ 2 * lb)

private def checkGridList : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkGridStep a b && checkGridList (b :: rest)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def grid14MCheck : PLift (
    2 ≤ grid14M.length ∧
    grid14M.head? = some 4096 ∧
    grid14M.getLast? = some 14090240 ∧
    grid14M.IsChain (· ≤ ·) ∧
    checkGridList grid14M = true) := ⟨by decide +kernel⟩

private lemma info_sum_le_finset_sum {L : List (Nat × Nat × Nat)}
    (hnd : (L.map Prod.fst).Nodup) (f : Nat × Nat × Nat → Nat) (g : Nat → Nat)
    (hfg : ∀ t ∈ L, f t ≤ g t.1) :
    (L.map f).sum ≤ ∑ k ∈ (L.map Prod.fst).toFinset, g k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons] at hnd ⊢
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hx])]
    exact Nat.add_le_add (hfg x (by simp)) (ih hnd' (fun t ht => hfg t (List.mem_cons_of_mem _ ht)))

private lemma grid_step_sound {a b : Nat} (ha : 4096 ≤ a) (_hab : a ≤ b) (hb : b ≤ 14090240)
    (hchk : checkGridStep a b = true) :
    ∀ n, a ≤ n → n ≤ b → n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n han hnb
  have hnd : (gens10kInfo.map Prod.fst).Nodup := nodup_of_isChain_lt gens10kInfo_valid.1
  have hgen : ∀ k ∈ (gens10kInfo.map Prod.fst).toFinset, 0 < k ∧ 2 * k.divisors.card ∣ k := by
    intro k hk
    obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have hall := List.all_eq_true.mp gens10kInfo_valid.2 t htL
    obtain ⟨hk0, hk10k, hmod, _, _⟩ := decide_eq_true_eq.mp hall
    have hspec := fastTauTop_spec primesLe100_prime primesLe100_nodup primesLe100_cov
      hk0 (by omega : t.1 < 2 ^ 14) (by omega : t.1 < 101 * 101)
    rw [hspec.1] at hmod
    exact ⟨hk0, Nat.dvd_of_mod_eq_zero hmod⟩
  have hseed := seed_add_generated (B := 4096) (n := a) ha (gens10kInfo.map Prod.fst).toFinset hgen
  rw [countRefactorableNat_4096] at hseed
  have hsum : (gens10kInfo.map (fun t =>
      let q := a / t.1
      if q ≤ t.2.1 then 0 else piLoFast q - t.2.2)).sum ≤
      ∑ k ∈ (gens10kInfo.map Prod.fst).toFinset,
        ((a / k).primeCounting - (max (k.primeFactors.sup id) (4096 / k)).primeCounting) := by
    refine info_sum_le_finset_sum hnd _ _ fun t htL => ?_
    dsimp only
    split_ifs with hq
    · exact Nat.zero_le _
    · have hall := List.all_eq_true.mp gens10kInfo_valid.2 t htL
      obtain ⟨hk0, hk10k, _, hcut, hpiCut⟩ := decide_eq_true_eq.mp hall
      have hspec := fastTauTop_spec primesLe100_prime primesLe100_nodup primesLe100_cov
        hk0 (by omega : t.1 < 2 ^ 14) (by omega : t.1 < 101 * 101)
      have htop_le : t.1.primeFactors.sup id ≤ t.1 := by
        apply Finset.sup_le; intro p hp
        exact Nat.le_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
      rw [hpiCut, hspec.2]
      exact tsub_le_tsub (piLoFast_le (by have := Nat.div_le_self a t.1; omega))
        (le_piHiFast (by have := Nat.div_le_self 4096 t.1; omega))
  unfold checkGridStep at hchk
  have hchk' := decide_eq_true_eq.mp hchk
  have hpi : n.primeCounting ≤ piHiFast b :=
    (Nat.monotone_primeCounting hnb).trans (le_piHiFast hb)
  have href : countRefactorableNat a ≤ countRefactorableNat n := by
    unfold countRefactorableNat
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right han))
  omega

private lemma grid_chain_sound :
    ∀ (L : List Nat) (a b : Nat),
      2 ≤ L.length →
      L.head? = some a → L.getLast? = some b → 4096 ≤ a → b ≤ 14090240 →
      L.IsChain (· ≤ ·) → checkGridList L = true →
      ∀ n, a ≤ n → n ≤ b → n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro L
  induction L with
  | nil => intro _ _ hlen; simp at hlen
  | cons x rest ih =>
    rcases rest with _ | ⟨y, rest'⟩
    · intro _ _ hlen; simp at hlen
    · intro a b _ h1 h2 ha hb hch hok n hn1 hn2
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      obtain ⟨hxy, hch'⟩ := List.isChain_cons_cons.mp hch
      unfold checkGridList at hok
      obtain ⟨hstep, hok'⟩ := Bool.and_eq_true _ _ |>.mp hok
      have hlast' : (y :: rest').getLast? = some b := by simpa [List.getLast?_cons_cons] using h2
      have hyb : y ≤ b := by
        have hmem : ∀ (M : List Nat) (u v : Nat),
            M.head? = some u → M.getLast? = some v → M.IsChain (· ≤ ·) → u ≤ v := by
          intro M
          induction M with
          | nil => intro _ _ h; simp at h
          | cons u0 ms ihM =>
            rcases ms with _ | ⟨u1, ms'⟩
            · intro u v hu hv _; simp at hu hv; subst hu; subst hv; exact le_rfl
            · intro u v hu hv hc
              simp at hu; subst hu
              have h01 := (List.isChain_cons_cons.mp hc).1
              have h1v := ihM u1 v rfl (by simpa [List.getLast?_cons_cons] using hv)
                (List.isChain_cons_cons.mp hc).2
              omega
        exact hmem (y :: rest') y b rfl hlast' hch'
      by_cases hny : n ≤ y
      · exact grid_step_sound ha hxy (hyb.trans hb) hstep n hn1 hny
      · rcases rest' with _ | ⟨z, rest''⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
          subst hlast'; omega
        · exact ih y b (by simp) rfl hlast' (by omega) hb hch' hok' n (by omega) hn2

theorem colton_le_14M : ∀ n ≤ 14090240, n.primeCounting ≤ 2 * countRefactorableNat n := by
  intro n hn
  by_cases h4096 : n ≤ 4096
  · exact colton_le_4096 n h4096
  · obtain ⟨hlen, hhead, hlast, hch, hok⟩ := grid14MCheck.down
    exact grid_chain_sound grid14M 4096 14090240 hlen hhead hlast le_rfl le_rfl hch hok n (by omega) hn

/- ### Zero-calculus `π(x)` lower bounds on `[101, 10^7]` and `[2000, 10^7]` -/

private lemma f1_interval_sound {a b : Nat} {x : ℝ} (ha : 101 ≤ a) (hax : (a : ℝ) ≤ x) (hxb : x ≤ b)
    (hchk : 9400 * b * logScale * (logNatLo a + logScale) ≤ 10000 * a.primeCounting * (logNatLo a) ^ 2) :
    0.9400 * (x / Real.log x + x / (Real.log x) ^ 2) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have hlog_lo := (logRatBounds_correct (a := a) (b := 1) le_rfl ha1).1
  simp only [Nat.cast_one, div_one] at hlog_lo
  have hL_pos : 0 < logNatLo a := by
    by_contra h0
    have hL0 : logNatLo a = 0 := by omega
    rw [hL0] at hchk
    have : 9400 * b * logScale * (0 + logScale) = 0 := by omega
    have hbpos : 0 < b := by
      have : (101 : ℝ) ≤ b := by linarith [show (101 : ℝ) ≤ a by exact_mod_cast ha]
      exact_mod_cast (by linarith : (0 : ℝ) < b)
    have : 0 < 9400 * b * logScale * (0 + logScale) := by
      unfold logScale; positivity
    omega
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hLR_pos : (0 : ℝ) < (logNatLo a : ℝ) / logScale := by positivity
  have hlogx_ge : (logNatLo a : ℝ) / logScale ≤ Real.log x :=
    hlog_lo.trans (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) hax)
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hLR_pos hlogx_ge
  have h1 : x / Real.log x ≤ (b : ℝ) / ((logNatLo a : ℝ) / logScale) := by
    calc x / Real.log x ≤ (b : ℝ) / Real.log x := div_le_div_of_nonneg_right hxb hlogx_pos.le
      _ ≤ (b : ℝ) / ((logNatLo a : ℝ) / logScale) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg b) hLR_pos hlogx_ge
  have h2 : x / (Real.log x) ^ 2 ≤ (b : ℝ) / ((logNatLo a : ℝ) / logScale) ^ 2 := by
    have hsq : ((logNatLo a : ℝ) / logScale) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hLR_pos.le hlogx_ge 2
    calc x / (Real.log x) ^ 2 ≤ (b : ℝ) / (Real.log x) ^ 2 :=
          div_le_div_of_nonneg_right hxb (by positivity)
      _ ≤ (b : ℝ) / ((logNatLo a : ℝ) / logScale) ^ 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg b) (by positivity) hsq
  have hchkR : (9400 : ℝ) * b * logScale * ((logNatLo a : ℝ) + logScale) ≤
      10000 * (a.primeCounting : ℝ) * (logNatLo a : ℝ) ^ 2 := by exact_mod_cast hchk
  have h3 : 0.9400 * ((b : ℝ) / ((logNatLo a : ℝ) / logScale) +
      (b : ℝ) / ((logNatLo a : ℝ) / logScale) ^ 2) ≤ (a.primeCounting : ℝ) := by
    have hLne : (logNatLo a : ℝ) ≠ 0 := (by exact_mod_cast hL_pos : (0 : ℝ) < logNatLo a).ne'
    have hSne : (logScale : ℝ) ≠ 0 := hS_pos.ne'
    have heq : 0.9400 * ((b : ℝ) / ((logNatLo a : ℝ) / logScale) +
        (b : ℝ) / ((logNatLo a : ℝ) / logScale) ^ 2) =
        ((9400 : ℝ) * b * logScale * ((logNatLo a : ℝ) + logScale)) /
          (10000 * (logNatLo a : ℝ) ^ 2) := by
      field_simp; ring
    rw [heq, div_le_iff₀ (by positivity)]
    linarith
  have hpi : (a.primeCounting : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hax)
  linarith

private lemma f2_interval_sound {a b : Nat} {x : ℝ} (ha : 2000 ≤ a) (hax : (a : ℝ) ≤ x) (hxb : x ≤ b)
    (hgt : logScale < logNatLo a)
    (hchk : 990 * b * logScale ≤ 1000 * a.primeCounting * (logNatLo a - logScale)) :
    0.990 * (x / (Real.log x - 1)) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have ha1 : 1 ≤ a := by omega
  have hlog_lo := (logRatBounds_correct (a := a) (b := 1) le_rfl ha1).1
  simp only [Nat.cast_one, div_one] at hlog_lo
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  have hd_pos : (0 : ℝ) < ((logNatLo a - logScale : Nat) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hL_sub_pos : (0 : ℝ) < ((logNatLo a - logScale : Nat) : ℝ) / logScale :=
    div_pos hd_pos hS_pos
  have hlogx_ge : ((logNatLo a - logScale : Nat) : ℝ) / logScale ≤ Real.log x - 1 := by
    have h1 : (logNatLo a : ℝ) / logScale ≤ Real.log x :=
      hlog_lo.trans (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) hax)
    have hcast : ((logNatLo a - logScale : Nat) : ℝ) = (logNatLo a : ℝ) - logScale := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast, sub_div, div_self hS_pos.ne']
    linarith
  have hlogx1_pos : 0 < Real.log x - 1 := lt_of_lt_of_le hL_sub_pos hlogx_ge
  have h1 : x / (Real.log x - 1) ≤ (b : ℝ) / (((logNatLo a - logScale : Nat) : ℝ) / logScale) := by
    calc x / (Real.log x - 1) ≤ (b : ℝ) / (Real.log x - 1) :=
          div_le_div_of_nonneg_right hxb hlogx1_pos.le
      _ ≤ (b : ℝ) / (((logNatLo a - logScale : Nat) : ℝ) / logScale) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg b) hL_sub_pos hlogx_ge
  have hchkR : (990 : ℝ) * b * logScale ≤
      1000 * (a.primeCounting : ℝ) * ((logNatLo a - logScale : Nat) : ℝ) := by exact_mod_cast hchk
  have h2 : 0.990 * ((b : ℝ) / (((logNatLo a - logScale : Nat) : ℝ) / logScale)) ≤ (a.primeCounting : ℝ) := by
    have heq : 0.990 * ((b : ℝ) / (((logNatLo a - logScale : Nat) : ℝ) / logScale)) =
        ((990 : ℝ) * b * logScale) / (1000 * ((logNatLo a - logScale : Nat) : ℝ)) := by
      field_simp; ring
    rw [heq, div_le_iff₀ (mul_pos (by norm_num) hd_pos)]
    linarith
  have hpi : (a.primeCounting : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (Nat.le_floor hax)
  linarith

private def checkF1Step (lo step cnt : Nat) : Bool :=
  (List.range cnt).all (fun i =>
    let a := lo + step * i
    let b := a + step
    let L := logNatLo a
    decide (9400 * b * logScale * (L + logScale) ≤ 10000 * exactPiSmall a * L * L))

private def checkF2Step (lo step cnt : Nat) : Bool :=
  (List.range cnt).all (fun i =>
    let a := lo + step * i
    let b := a + step
    let L := logNatLo a
    decide (logScale < L ∧ 990 * b * logScale ≤ 1000 * exactPiSmall a * (L - logScale)))

private def checkF1Packed (tbl base step cnt : Nat) : Bool :=
  (List.range cnt).all (fun j =>
    let a := base + step * j
    let b := a + step
    let L := logNatLo a
    decide (9400 * b * logScale * (L + logScale) ≤ 10000 * get20 tbl j * L * L))

private def checkF2Packed (tbl base step cnt : Nat) : Bool :=
  (List.range cnt).all (fun j =>
    let a := base + step * j
    let b := a + step
    let L := logNatLo a
    decide (logScale < L ∧ 990 * b * logScale ≤ 1000 * get20 tbl j * (L - logScale)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def f1SmallCheck : PLift (
    checkF1Step 101 1 155 = true ∧
    checkF1Step 256 4 192 = true ∧
    checkF1Step 1024 32 224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def f1TiersCheck : PLift (
    checkF1Packed P1p 8192 64 128 = true ∧
    checkF1Packed P2p 16384 128 384 = true ∧
    checkF1Packed P3p 65536 512 512 = true ∧
    checkF1Packed P4p 327680 4096 432 = true ∧
    checkF1Packed P5p 2097152 16384 482 = true ∧
    9400 * 10000000 * logScale * (logNatLo 9994240 + logScale) ≤
      10000 * get20 P5p 482 * (logNatLo 9994240) ^ 2) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def f2SmallCheck : PLift (
    checkF2Step 2000 4 204 = true ∧
    checkF2Step 2816 16 144 = true ∧
    checkF2Step 5120 32 96 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def f2TiersCheck : PLift (
    checkF2Packed P1p 8192 64 128 = true ∧
    checkF2Packed P2p 16384 128 384 = true ∧
    checkF2Packed P3p 65536 512 512 = true ∧
    checkF2Packed P4p 327680 4096 432 = true ∧
    checkF2Packed P5p 2097152 16384 482 = true ∧
    logScale < logNatLo 9994240 ∧
    990 * 10000000 * logScale ≤ 1000 * get20 P5p 482 * (logNatLo 9994240 - logScale)) := ⟨by decide +kernel⟩

private lemma checkF1Step_at {lo step cnt j : Nat}
    (h : checkF1Step lo step cnt = true) (hj : j < cnt) :
    9400 * (lo + step * j + step) * logScale * (logNatLo (lo + step * j) + logScale) ≤
      10000 * exactPiSmall (lo + step * j) * (logNatLo (lo + step * j)) ^ 2 := by
  unfold checkF1Step at h
  rw [List.all_eq_true] at h
  have hres := decide_eq_true_eq.mp (h j (List.mem_range.mpr hj))
  simpa [sq, mul_assoc] using hres

private lemma checkF2Step_at {lo step cnt j : Nat}
    (h : checkF2Step lo step cnt = true) (hj : j < cnt) :
    logScale < logNatLo (lo + step * j) ∧
    990 * (lo + step * j + step) * logScale ≤
      1000 * exactPiSmall (lo + step * j) * (logNatLo (lo + step * j) - logScale) := by
  unfold checkF2Step at h
  rw [List.all_eq_true] at h
  exact decide_eq_true_eq.mp (h j (List.mem_range.mpr hj))

private lemma checkF1Packed_at {tbl base step cnt j : Nat}
    (h : checkF1Packed tbl base step cnt = true) (hj : j < cnt) :
    9400 * (base + step * j + step) * logScale * (logNatLo (base + step * j) + logScale) ≤
      10000 * get20 tbl j * (logNatLo (base + step * j)) ^ 2 := by
  unfold checkF1Packed at h
  rw [List.all_eq_true] at h
  have hres := decide_eq_true_eq.mp (h j (List.mem_range.mpr hj))
  simpa [sq, mul_assoc] using hres

private lemma checkF2Packed_at {tbl base step cnt j : Nat}
    (h : checkF2Packed tbl base step cnt = true) (hj : j < cnt) :
    logScale < logNatLo (base + step * j) ∧
    990 * (base + step * j + step) * logScale ≤ 1000 * get20 tbl j * (logNatLo (base + step * j) - logScale) := by
  unfold checkF2Packed at h
  rw [List.all_eq_true] at h
  exact decide_eq_true_eq.mp (h j (List.mem_range.mpr hj))

private lemma f1_floor_step {a b : Nat} {x : ℝ} (ha : 101 ≤ a) (hx0 : 0 ≤ x)
    (ham : a ≤ ⌊x⌋₊) (hmb : ⌊x⌋₊ + 1 ≤ b)
    (hchk : 9400 * b * logScale * (logNatLo a + logScale) ≤ 10000 * a.primeCounting * (logNatLo a) ^ 2) :
    0.9400 * (x / Real.log x + x / (Real.log x) ^ 2) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hax : (a : ℝ) ≤ x := le_trans (by exact_mod_cast ham) (Nat.floor_le hx0)
  have hxb : x ≤ (b : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hmb
    linarith
  exact f1_interval_sound ha hax hxb hchk

private lemma f2_floor_step {a b : Nat} {x : ℝ} (ha : 2000 ≤ a) (hx0 : 0 ≤ x)
    (ham : a ≤ ⌊x⌋₊) (hmb : ⌊x⌋₊ + 1 ≤ b)
    (hgt : logScale < logNatLo a)
    (hchk : 990 * b * logScale ≤ 1000 * a.primeCounting * (logNatLo a - logScale)) :
    0.990 * (x / (Real.log x - 1)) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hax : (a : ℝ) ≤ x := le_trans (by exact_mod_cast ham) (Nat.floor_le hx0)
  have hxb : x ≤ (b : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hmb
    linarith
  exact f2_interval_sound ha hax hxb hgt hchk

theorem pi_lower_101_10M {x : ℝ} (hx1 : 101 ≤ x) (hx2 : x ≤ (10 ^ 7 : ℝ)) :
    0.9400 * (x / Real.log x + x / (Real.log x) ^ 2) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨hs0, hs1, hs2⟩ := f1SmallCheck.down
  obtain ⟨h1, h2, h3, h4, h5, htail⟩ := f1TiersCheck.down
  have hx0 : 0 ≤ x := by linarith
  set m := ⌊x⌋₊
  have hm101 : 101 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm10M : m ≤ 10000000 := Nat.floor_le_of_le (by norm_num; linarith)
  by_cases c00 : m < 256
  · let j := m - 101
    have hchk := checkF1Step_at hs0 (show j < 155 by dsimp [j]; omega)
    rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
    exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
  · by_cases c01 : m < 1024
    · let j := (m - 256) / 4
      have hchk := checkF1Step_at hs1 (show j < 192 by dsimp [j]; omega)
      rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
      exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
    · by_cases c02 : m < 8192
      · let j := (m - 1024) / 32
        have hchk := checkF1Step_at hs2 (show j < 224 by dsimp [j]; omega)
        rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
        exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
      · by_cases c1 : m < 16384
        · let j := (m - 8192) / 64
          have hchk := checkF1Packed_at h1 (show j < 128 by dsimp [j]; omega)
          rw [P1p_correct (by dsimp [j]; omega)] at hchk
          exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
        · by_cases c2 : m < 65536
          · let j := (m - 16384) / 128
            have hchk := checkF1Packed_at h2 (show j < 384 by dsimp [j]; omega)
            rw [P2p_correct (by dsimp [j]; omega)] at hchk
            exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
          · by_cases c3 : m < 327680
            · let j := (m - 65536) / 512
              have hchk := checkF1Packed_at h3 (show j < 512 by dsimp [j]; omega)
              rw [P3p_correct (by dsimp [j]; omega)] at hchk
              exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
            · by_cases c4 : m < 2097152
              · let j := (m - 327680) / 4096
                have hchk := checkF1Packed_at h4 (show j < 432 by dsimp [j]; omega)
                rw [P4p_correct (by dsimp [j]; omega)] at hchk
                exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
              · by_cases c5 : m < 9994240
                · let j := (m - 2097152) / 16384
                  have hchk := checkF1Packed_at h5 (show j < 482 by dsimp [j]; omega)
                  rw [P5p_correct (by dsimp [j]; omega)] at hchk
                  exact f1_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk
                · have hp := P5p_correct (j := 482) (by decide)
                  have hidx : 2097152 + 16384 * 482 = 9994240 := by decide
                  rw [hidx] at hp
                  rw [hp] at htail
                  have hax : (9994240 : ℝ) ≤ x :=
                    le_trans (by exact_mod_cast (show 9994240 ≤ m by omega)) (Nat.floor_le hx0)
                  exact f1_interval_sound (a := 9994240) (b := 10000000) (by decide) hax (by norm_num at hx2 ⊢; linarith) htail

theorem pi_lower_sieve_2000_10M {x : ℝ} (hx1 : 2000 ≤ x) (hx2 : x ≤ (10 ^ 7 : ℝ)) :
    0.990 * (x / (Real.log x - 1)) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  obtain ⟨hs0, hs1, hs2⟩ := f2SmallCheck.down
  obtain ⟨h1, h2, h3, h4, h5, hgt_t, htail⟩ := f2TiersCheck.down
  have hx0 : 0 ≤ x := by linarith
  set m := ⌊x⌋₊
  have hm2000 : 2000 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm10M : m ≤ 10000000 := Nat.floor_le_of_le (by norm_num; linarith)
  by_cases c00 : m < 2816
  · let j := (m - 2000) / 4
    have hchk := checkF2Step_at hs0 (show j < 204 by dsimp [j]; omega)
    rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
    exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
  · by_cases c01 : m < 5120
    · let j := (m - 2816) / 16
      have hchk := checkF2Step_at hs1 (show j < 144 by dsimp [j]; omega)
      rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
      exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
    · by_cases c02 : m < 8192
      · let j := (m - 5120) / 32
        have hchk := checkF2Step_at hs2 (show j < 96 by dsimp [j]; omega)
        rw [exactPiSmall_correct (by dsimp [j]; omega)] at hchk
        exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
      · by_cases c1 : m < 16384
        · let j := (m - 8192) / 64
          have hchk := checkF2Packed_at h1 (show j < 128 by dsimp [j]; omega)
          rw [P1p_correct (by dsimp [j]; omega)] at hchk
          exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
        · by_cases c2 : m < 65536
          · let j := (m - 16384) / 128
            have hchk := checkF2Packed_at h2 (show j < 384 by dsimp [j]; omega)
            rw [P2p_correct (by dsimp [j]; omega)] at hchk
            exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
          · by_cases c3 : m < 327680
            · let j := (m - 65536) / 512
              have hchk := checkF2Packed_at h3 (show j < 512 by dsimp [j]; omega)
              rw [P3p_correct (by dsimp [j]; omega)] at hchk
              exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
            · by_cases c4 : m < 2097152
              · let j := (m - 327680) / 4096
                have hchk := checkF2Packed_at h4 (show j < 432 by dsimp [j]; omega)
                rw [P4p_correct (by dsimp [j]; omega)] at hchk
                exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
              · by_cases c5 : m < 9994240
                · let j := (m - 2097152) / 16384
                  have hchk := checkF2Packed_at h5 (show j < 482 by dsimp [j]; omega)
                  rw [P5p_correct (by dsimp [j]; omega)] at hchk
                  exact f2_floor_step (by dsimp [j]; omega) hx0 (by dsimp [j]; omega) (by dsimp [j]; omega) hchk.1 hchk.2
                · have hp := P5p_correct (j := 482) (by decide)
                  have hidx : 2097152 + 16384 * 482 = 9994240 := by decide
                  rw [hidx] at hp
                  rw [hp] at htail
                  have hax : (9994240 : ℝ) ≤ x :=
                    le_trans (by exact_mod_cast (show 9994240 ≤ m by omega)) (Nat.floor_le hx0)
                  exact f2_interval_sound (a := 9994240) (b := 10000000) (by decide) hax (by norm_num at hx2 ⊢; linarith) hgt_t htail

/- ### `θ(10^7)` integral pinning from our verified breakpoint table -/

def bpts10M : List (Nat × Nat) := [
  (2, 1), (3, 2), (5, 3), (10, 4), (20, 8), (40, 12), (80, 22), (160, 37),
  (320, 66), (640, 115), (1280, 207), (2560, 375), (4096, 564), (6144, 801), (8192, 1028), (9408, 1163),
  (10816, 1315), (12416, 1482), (14272, 1675), (16384, 1900), (18816, 2146), (21632, 2429), (24832, 2745), (28544, 3104),
  (32768, 3512), (37632, 3985), (43264, 4515), (49664, 5100), (57088, 5788), (65536, 6542), (75264, 7416), (86528, 8413),
  (99328, 9533), (114176, 10804), (131072, 12251), (150528, 13894), (173056, 15758), (198656, 17877), (228352, 20288), (262144, 23000),
  (301056, 26086), (344064, 29504), (393216, 33335), (450560, 37757), (516096, 42745), (589824, 48340), (675840, 54748), (774144, 62044),
  (888832, 70474), (1019904, 79968), (1171456, 90871), (1343488, 103109), (1544192, 117251), (1773568, 133210), (2035712, 151423), (2326528, 171292),
  (2670592, 194642), (3063808, 221051), (3522560, 251628), (4046848, 286283), (4653056, 325892), (5341184, 370564), (6127616, 421016), (7045120, 479543),
  (8093696, 545637), (9306112, 621559), (10000000, 664579)
]

private lemma bpts10M_pi : ∀ p ∈ bpts10M, p.2 = p.1.primeCounting := by
  intro p hp
  have hchk : bpts10M.all (fun q =>
      decide ((q.1 = 10000000 ∧ q.2 = 664579) ∨ (q.1 ≤ 14090240 ∧ piLoFast q.1 = q.2 ∧ piHiFast q.1 = q.2))) = true := by
    decide +kernel
  have h := decide_eq_true_eq.mp (List.all_eq_true.mp hchk p hp)
  rcases h with ⟨h1, h2⟩ | ⟨hle, hlo, hhi⟩
  · rw [h1, h2, pi_10M_eq]
  · have h1 := piLoFast_le hle
    have h2 := le_piHiFast hle
    omega

set_option maxHeartbeats 0 in
private lemma bpts10M_sums :
    bpts10M.head? = some (2, 1) ∧
    bpts10M.getLast? = some (10000000, 664579) ∧
    bpts10M.IsChain (fun p q => p.1 ≤ q.1) ∧
    piIntHiSum bpts10M ≤ 770000000000000 ∧
    650000000000000 ≤ piIntLoSum bpts10M := by
  decide +kernel

theorem theta_10M_integral_bounds :
    (36183 : ℝ) ≤ ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) ∧
    ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) ≤ 48222 := by
  obtain ⟨hhead, hlast, hch, hhi, hlo⟩ := bpts10M_sums
  refine theta_10M_integral_from_table bpts10M hhead hlast bpts10M_pi hch ?_ ?_
  · have hhiR : (piIntHiSum bpts10M : ℝ) ≤ 770000000000000 := by exact_mod_cast hhi
    norm_num [logScale]; linarith
  · have hloR : (650000000000000 : ℝ) ≤ (piIntLoSum bpts10M : ℝ) := by exact_mod_cast hlo
    norm_num [logScale]; linarith

end ColtonTables
