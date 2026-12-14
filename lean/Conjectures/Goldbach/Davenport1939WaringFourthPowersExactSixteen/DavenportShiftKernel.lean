import Mathlib

/-!
The reciprocal-distance block estimate and its support lemmas are adapted from the
project's Apache-2.0 accepted SingleNFourthPowerShiftEightGrh/WeylFourth.lean
(laoshucike, commit 12a4dba1391634cd3397a9b1eedf81f0051c793c).
The harmonic estimate is from SingleNMajorMainAndSieveL2.lean by the same contributor
(commit c7f739f029c3c743a0dd4d9caa4cac92d57d14fb).
The change permits an arbitrary additive shift inside the reciprocal-distance function.
It is the local input of Wooley's IMRN 2012 (2.13), not the mixed-moment transfer itself.
-/
namespace DavenportShiftKernel
open Finset
open scoped BigOperators
noncomputable section
lemma harmonic_sum_le_log_add_one (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2.ne' hm1.ne']
        have h1 : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          field_simp [hm2.ne']; push_cast; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
        rw [inv_div, h1] at hlog
        exact hlog
      linarith [ih hm]


def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases hk : k = round x
  · rw [hk]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have habs : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      have hcast : (1 : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast habs
      simpa using hcast
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  have h1 : distInt (x + (k : ℝ)) ≤ distInt x := by
    have := distInt_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    push_cast at this
    rw [add_sub_add_right_eq_sub] at this
    exact this
  have h2 : distInt x ≤ distInt (x + (k : ℝ)) := by
    have := distInt_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    push_cast at this
    have heq : x - ((round (x + (k : ℝ)) : ℝ) - (k : ℝ)) = (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by ring
    rwa [heq] at this
  exact le_antisymm h1 h2

lemma distInt_tri (x y : ℝ) : distInt x - |y| ≤ distInt (x + y) := by
  have h := distInt_le_abs_sub_int x (round (x + y))
  have htri : |x - (round (x + y) : ℝ)| ≤ |(x + y) - (round (x + y) : ℝ)| + |y| := by
    have heq : x - (round (x + y) : ℝ) = ((x + y) - (round (x + y) : ℝ)) + (-y) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  unfold distInt at h ⊢
  linarith

def recDist (M : ℝ) (x : ℝ) : ℝ :=
  if distInt x = 0 then M else min M (1 / (2 * distInt x))

lemma recDist_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ recDist M x := by
  unfold recDist
  split_ifs with h
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (mul_nonneg zero_le_two (distInt_nonneg x)))

lemma recDist_le_left (M x : ℝ) : recDist M x ≤ M := by
  unfold recDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma recDist_le_inv {M x : ℝ} (hpos : 0 < distInt x) :
    recDist M x ≤ 1 / (2 * distInt x) := by
  unfold recDist
  simp only [hpos.ne', ite_false]
  exact min_le_right _ _

lemma recDist_add_int (M x : ℝ) (k : ℤ) : recDist M (x + (k : ℝ)) = recDist M x := by
  unfold recDist
  rw [distInt_add_int]

def zmodDist (q : ℕ) (u : ZMod q) : ℕ := min u.val (q - u.val)

lemma distInt_zmod_eq (q : ℕ) [NeZero q] (z : ℤ) :
    distInt ((z : ℝ) / (q : ℝ)) = (zmodDist q (z : ZMod q) : ℝ) / (q : ℝ) := by
  have hqpos_nat : 0 < q := NeZero.pos q
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  set u : ZMod q := (z : ZMod q)
  have hu_lt : u.val < q := ZMod.val_lt u
  have hcong : ∃ k : ℤ, z = (u.val : ℤ) + k * (q : ℤ) := by
    have h1 : ((u.val : ℤ) : ZMod q) = (z : ZMod q) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 : (q : ℤ) ∣ (z - (u.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hcong
  have hshift : (z : ℝ) / (q : ℝ) = (u.val : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hkR : (z : ℝ) = (u.val : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hk
    rw [hkR]; field_simp [hqpos.ne']
  rw [hshift, distInt_add_int]
  set x : ℝ := (u.val : ℝ) / (q : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hu_lt)
  have hle_min : distInt x ≤ (zmodDist q u : ℝ) / (q : ℝ) := by
    dsimp only [zmodDist]
    by_cases hhalf : u.val ≤ q - u.val
    · rw [min_eq_left hhalf]
      have h0 := distInt_le_abs_sub_int x 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hx0] at h0
      exact h0
    · rw [min_eq_right (le_of_not_ge hhalf)]
      have h1 := distInt_le_abs_sub_int x 1
      have heq : |x - ((1 : ℤ) : ℝ)| = ((q - u.val : ℕ) : ℝ) / (q : ℝ) := by
        rw [Int.cast_one, abs_of_nonpos (by linarith), Nat.cast_sub hu_lt.le]
        dsimp only [x]; field_simp [hqpos.ne']; ring
      rwa [heq] at h1
  have hge_min : (zmodDist q u : ℝ) / (q : ℝ) ≤ distInt x := by
    unfold distInt
    set r : ℤ := round x
    have hr_bound : |(r : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x
    have hr_ge : -1 < (r : ℝ) := by linarith [(abs_le.mp hr_bound).1]
    have hr_lt : (r : ℝ) < 2 := by linarith [(abs_le.mp hr_bound).2]
    have hr_cases : r = 0 ∨ r = 1 := by
      have h1 : (-1 : ℤ) < r := by exact_mod_cast hr_ge
      have h2 : r < (2 : ℤ) := by exact_mod_cast hr_lt
      omega
    rcases hr_cases with hr0 | hr1
    · rw [hr0, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left u.val (q - u.val)) hqpos.le
    · rw [hr1, Int.cast_one, abs_of_nonpos (by linarith)]
      have heq : -(x - 1) = ((q - u.val : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hu_lt.le]; dsimp only [x]; field_simp [hqpos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right u.val (q - u.val)) hqpos.le
  exact le_antisymm hle_min hge_min

lemma card_zmodDist_le_two (q k : ℕ) [NeZero q] :
    (Finset.univ.filter (fun u : ZMod q => zmodDist q u = k)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun u : ZMod q => zmodDist q u = k) ⊆
      ({(k : ZMod q), -((k : ZMod q))} : Finset (ZMod q)) := by
    intro u hu
    have hk : min u.val (q - u.val) = k := (Finset.mem_filter.mp hu).2
    have hlt : u.val < q := ZMod.val_lt u
    rcases min_cases u.val (q - u.val) with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h1] at hk
      rw [Finset.mem_insert, ← hk, ZMod.natCast_zmod_val]
      exact Or.inl rfl
    · rw [h2] at hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      right
      have hsum : (u.val : ZMod q) + (k : ZMod q) = 0 := by
        rw [← Nat.cast_add, show u.val + k = q by omega, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma shifted_rec_dist_block_le {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α M : ℝ} (hM : 0 ≤ M) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (b : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α + t) ≤
      5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  set θ : ℝ := α - (a : ℝ) / (q : ℝ)
  have hθ : |θ| ≤ 1 / ((q : ℝ) ^ 2) := happrox
  set βb : ℝ := (b : ℝ) * (q : ℝ) * θ + t
  set kb : ℤ := round ((q : ℝ) * βb)
  set δb : ℝ := βb - (kb : ℝ) / (q : ℝ)
  have hδb : |δb| ≤ 1 / (2 * (q : ℝ)) := by
    have h1 : |(q : ℝ) * βb - (kb : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have heq : δb = ((q : ℝ) * βb - (kb : ℝ)) / (q : ℝ) := by
      dsimp only [δb]; field_simp [hqpos.ne']
    rw [heq, abs_div, abs_of_pos hqpos, div_le_div_iff₀ hqpos (by positivity)]
    nlinarith
  let φ : ℕ → ZMod q := fun r => ((r : ℤ) * a + kb : ZMod q)
  have hφ_bij : ∀ u : ZMod q, ∃! r ∈ Finset.Icc 1 q, φ r = u := by
    have hu_nat : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr (by
      have h := hcop; unfold Int.gcd at h; exact h)
    have hu_unit : IsUnit (a : ZMod q) := by
      rcases Int.natAbs_eq a with ha | ha
      · rw [ha, Int.cast_natCast]; exact hu_nat
      · rw [ha, Int.cast_neg, Int.cast_natCast]; exact hu_nat.neg
    obtain ⟨ua, hua⟩ := hu_unit
    intro u
    set w : ZMod q := ua⁻¹.val * (u - (kb : ZMod q))
    set r0 : ℕ := if w.val = 0 then q else w.val
    have hr0_mem : r0 ∈ Finset.Icc 1 q := by
      dsimp only [r0]
      split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hq, le_rfl⟩
      · have hlt := ZMod.val_lt w
        exact Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩
    have hr0_cast : (r0 : ZMod q) = w := by
      dsimp only [r0]
      split_ifs with h0
      · rw [ZMod.natCast_self]
        exact (ZMod.val_eq_zero w).mp h0 |>.symm
      · exact ZMod.natCast_zmod_val w
    refine ⟨r0, ⟨hr0_mem, ?_⟩, ?_⟩
    · dsimp only [φ]
      rw [Int.cast_natCast, hr0_cast, ← hua]
      dsimp only [w]
      calc (ua⁻¹ : (ZMod q)ˣ).val * (u - (kb : ZMod q)) * (ua : (ZMod q)ˣ).val + (kb : ZMod q)
          = ((ua⁻¹ : (ZMod q)ˣ).val * (ua : (ZMod q)ˣ).val) * (u - (kb : ZMod q)) + (kb : ZMod q) := by ring
        _ = 1 * (u - (kb : ZMod q)) + (kb : ZMod q) := by rw [Units.inv_mul]
        _ = u := by ring
    · intro r ⟨hr_mem, hru⟩
      have hmul : ((r : ZMod q) - (r0 : ZMod q)) * (ua : (ZMod q)ˣ).val = 0 := by
        dsimp only [φ] at hru
        rw [Int.cast_natCast, ← hua] at hru
        have hr0_eq : (r0 : ZMod q) * (ua : (ZMod q)ˣ).val + (kb : ZMod q) = u := by
          rw [hr0_cast]
          dsimp only [w]
          calc (ua⁻¹ : (ZMod q)ˣ).val * (u - (kb : ZMod q)) * (ua : (ZMod q)ˣ).val + (kb : ZMod q)
              = ((ua⁻¹ : (ZMod q)ˣ).val * (ua : (ZMod q)ˣ).val) * (u - (kb : ZMod q)) + (kb : ZMod q) := by ring
            _ = 1 * (u - (kb : ZMod q)) + (kb : ZMod q) := by rw [Units.inv_mul]
            _ = u := by ring
        linear_combination hru - hr0_eq
      have hrc : (r : ZMod q) = (r0 : ZMod q) := by
        have hmul2 := congrArg (· * (ua⁻¹ : (ZMod q)ˣ).val) hmul
        simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hmul2
        exact sub_eq_zero.mp hmul2
      have hmod : r % q = r0 % q := (ZMod.natCast_eq_natCast_iff r r0 q).mp hrc
      obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr_mem
      obtain ⟨hr01, hr0q⟩ := Finset.mem_Icc.mp hr0_mem
      by_cases h1 : r = q <;> by_cases h2 : r0 = q
      · rw [h1, h2]
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
  -- Pointwise bound per r in terms of zmodDist q (φ r)
  have hpt : ∀ r ∈ Finset.Icc 1 q,
      recDist M (((b * q + r : ℕ) : ℝ) * α + t) ≤
        if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ) := by
    intro r hr
    split_ifs with hdle
    · exact recDist_le_left M _
    · have hd3 : 3 ≤ zmodDist q (φ r) := by omega
      have hdR : (3 : ℝ) ≤ (zmodDist q (φ r) : ℝ) := by exact_mod_cast hd3
      have hdecomp : ((b * q + r : ℕ) : ℝ) * α + t =
          (((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ) + (δb + (r : ℝ) * θ) + ((b : ℤ) * a : ℤ) := by
        dsimp only [δb, βb, θ]
        push_cast
        field_simp [hqpos.ne']
        ring
      have hdist_eq : distInt (((b * q + r : ℕ) : ℝ) * α + t) =
          distInt ((((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ) + (δb + (r : ℝ) * θ)) := by
        rw [hdecomp, distInt_add_int]
      have hrθ : |(r : ℝ) * θ| ≤ 1 / (q : ℝ) := by
        have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        calc (r : ℝ) * |θ| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) := mul_le_mul hrq hθ (abs_nonneg _) hqpos.le
          _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
      have herr : |δb + (r : ℝ) * θ| ≤ 3 / (2 * (q : ℝ)) := by
        calc |δb + (r : ℝ) * θ| ≤ |δb| + |(r : ℝ) * θ| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hδb hrθ
          _ = 3 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
      have hdist_ge : (zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)) ≤
          distInt (((b * q + r : ℕ) : ℝ) * α + t) := by
        rw [hdist_eq]
        have htri := distInt_tri ((((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ)) (δb + (r : ℝ) * θ)
        have hz := distInt_zmod_eq q ((r : ℤ) * a + kb)
        have hcast_eq : (((r : ℤ) * a + kb : ℤ) : ZMod q) = φ r := by
          dsimp only [φ]; push_cast; rfl
        rw [hcast_eq] at hz
        rw [hz] at htri
        have hsub_ge : (zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)) ≤
            (zmodDist q (φ r) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          rw [show (zmodDist q (φ r) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) =
            (2 * (zmodDist q (φ r) : ℝ) - 3) / (2 * (q : ℝ)) by field_simp [hqpos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hdist_pos : 0 < distInt (((b * q + r : ℕ) : ℝ) * α + t) :=
        lt_of_lt_of_le (by positivity) hdist_ge
      calc recDist M (((b * q + r : ℕ) : ℝ) * α + t)
          ≤ 1 / (2 * distInt (((b * q + r : ℕ) : ℝ) * α + t)) := recDist_le_inv hdist_pos
        _ ≤ 1 / (2 * ((zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (q : ℝ) / (zmodDist q (φ r) : ℝ) := by field_simp [hqpos.ne']
  -- Push sum from Icc 1 q to ZMod q via bijection φ
  have hsum_zmod : ∑ r ∈ Finset.Icc 1 q,
      (if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ)) =
      ∑ u : ZMod q, (if zmodDist q u ≤ 2 then M else (q : ℝ) / (zmodDist q u : ℝ)) := by
    refine Finset.sum_bij (fun r _ => φ r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro r1 hr1 r2 hr2 heq
      obtain ⟨r', _, huniq⟩ := hφ_bij (φ r1)
      have h1 := huniq r1 ⟨hr1, rfl⟩
      have h2 := huniq r2 ⟨hr2, heq.symm⟩
      rw [h1, h2]
    · intro u _
      obtain ⟨r, ⟨hr, hru⟩, _⟩ := hφ_bij u
      exact ⟨r, hr, hru⟩
  have hsmall_card : (Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2)).card ≤ 5 := by
    have hsub : Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2) ⊆
        (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)) ∪
        ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)) ∪
        (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2))) := by
      intro u hu
      have hle : zmodDist q u ≤ 2 := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h0 : (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)).card ≤ 1 := by
      have hsub0 : Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0) ⊆ ({0} : Finset (ZMod q)) := by
        intro u hu
        have h0' : min u.val (q - u.val) = 0 := (Finset.mem_filter.mp hu).2
        have hlt := ZMod.val_lt u
        have huv : u.val = 0 := by omega
        exact Finset.mem_singleton.mpr ((ZMod.val_eq_zero u).mp huv)
      exact (Finset.card_le_card hsub0).trans (by simp)
    have h1 := card_zmodDist_le_two q 1
    have h2 := card_zmodDist_le_two q 2
    calc (Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2)).card
        ≤ ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)) ∪
            ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)) ∪
            (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)).card +
            ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)).card +
            (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2)).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 5 := by omega
  have hlarge_sum : ∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
      (q : ℝ) / (zmodDist q u : ℝ) ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hfib : ∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
        (q : ℝ) / (zmodDist q u : ℝ) =
        ∑ k ∈ Finset.Icc 1 q,
          ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
            (q : ℝ) / (zmodDist q u : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod q => zmodDist q u)]
      intro u hu
      have hgt : 2 < zmodDist q u := Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
      have hle : zmodDist q u ≤ q := (Nat.min_le_left _ _).trans (ZMod.val_lt u).le
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    rw [hfib]
    calc ∑ k ∈ Finset.Icc 1 q,
          ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
            (q : ℝ) / (zmodDist q u : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 q, 2 * ((q : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hcongr : ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
              (q : ℝ) / (zmodDist q u : ℝ) =
              (((Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k)).card : ℝ) *
                ((q : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k) ⊆
              Finset.univ.filter (fun u : ZMod q => zmodDist q u = k) := fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (card_zmodDist_le_two q k)
      _ = 2 * (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one q hq) (by positivity)
      _ = 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
  calc ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α + t)
      ≤ ∑ r ∈ Finset.Icc 1 q,
          (if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ∑ u : ZMod q, (if zmodDist q u ≤ 2 then M else (q : ℝ) / (zmodDist q u : ℝ)) := hsum_zmod
    _ = (∑ u ∈ Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2), M) +
        (∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
          (q : ℝ) / (zmodDist q u : ℝ)) := by
        rw [Finset.sum_ite]
    _ ≤ 5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
        refine add_le_add ?_ hlarge_sum
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall_card) hM

lemma shifted_rec_dist_le {H q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α M : ℝ} (hM : 0 ≤ M) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (t : ℝ) :
    ∑ h ∈ Finset.Icc 1 H, recDist M ((h : ℝ) * α + t) ≤
      ((H : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 ((H / q + 1) * q) := by
    intro h hh
    obtain ⟨h1, hH⟩ := Finset.mem_Icc.mp hh
    have hlt : H < (H / q + 1) * q := by
      have := Nat.lt_div_mul_add (a := H) (b := q) (by omega)
      nlinarith
    exact Finset.mem_Icc.mpr ⟨h1, hH.trans hlt.le⟩
  have hpart : ∑ h ∈ Finset.Icc 1 ((H / q + 1) * q), recDist M ((h : ℝ) * α + t) =
      ∑ b ∈ Finset.range (H / q + 1), ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α + t) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * q + p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro p hp
      obtain ⟨hb, hr⟩ := Finset.mem_product.mp hp
      have hb_lt := Finset.mem_range.mp hb
      obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h1 : p.1 * q + p.2 ≤ p.1 * q + q := Nat.add_le_add_left hrq _
      have h2 : (p.1 + 1) * q ≤ (H / q + 1) * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hb_lt)
      linarith
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hr1⟩ := Finset.mem_product.mp hp1
      obtain ⟨_, hr2⟩ := Finset.mem_product.mp hp2
      obtain ⟨hr1a, hr1b⟩ := Finset.mem_Icc.mp hr1
      obtain ⟨hr2a, hr2b⟩ := Finset.mem_Icc.mp hr2
      have heq' : p1.1 * q + (p1.2 - 1) = p2.1 * q + (p2.2 - 1) := by omega
      have hmod := congrArg (· % q) heq'
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p1.2 - 1 < q),
        Nat.mod_eq_of_lt (by omega : p2.2 - 1 < q)] at hmod
      have h2eq : p1.2 = p2.2 := by omega
      have h1eq : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)
      exact Prod.ext h1eq h2eq
    · intro h hh
      obtain ⟨h1, hhi⟩ := Finset.mem_Icc.mp hh
      refine ⟨((h - 1) / q, (h - 1) % q + 1), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        refine ⟨?_, by omega, Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))⟩
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      · have hdm : (h - 1) / q * q + (h - 1) % q = h - 1 := by
          rw [mul_comm]; exact Nat.div_add_mod (h - 1) q
        dsimp only
        omega
  have hdiv_le : ((H / q + 1 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) + 1 := by
    push_cast
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have h1 : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self H q
    linarith
  have hblk_nn : 0 ≤ 5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  calc ∑ h ∈ Finset.Icc 1 H, recDist M ((h : ℝ) * α + t)
      ≤ ∑ h ∈ Finset.Icc 1 ((H / q + 1) * q), recDist M ((h : ℝ) * α + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => recDist_nonneg hM _
    _ = ∑ b ∈ Finset.range (H / q + 1), ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α + t) :=
        hpart
    _ ≤ ∑ _b ∈ Finset.range (H / q + 1), (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun b _ => shifted_rec_dist_block_le hq hcop hM happrox b t
    _ = ((H / q + 1 : ℕ) : ℝ) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((H : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hdiv_le hblk_nn

/-- The averaged kernel for quartic shift-orthogonality. All constants are
absolute; this estimate allows an arbitrary shift in the cubic frequency. -/
theorem quartic_averaged_kernel {P q : ℕ} (hP : 2 ≤ P) (hq : 0 < q)
    {a : ℤ} (hcop : Int.gcd a q = 1) {α : ℝ} (happrox : |α - (a:ℝ)/q| ≤ 1/(q:ℝ)^2)
    (hqlo : (P:ℝ)^(3/4:ℝ) ≤ q) (hqhi : (q:ℝ) ≤ (P:ℝ)^(13/4:ℝ)) (t : ℝ) :
    (∑ y ∈ Finset.Icc 1 P, recDist (21*(P:ℝ)^3) (4*(y:ℝ)*α+t)) / (P:ℝ)
      ≤ 565*(P:ℝ)^(9/4:ℝ)*(1+Real.log P) := by
  let M : ℝ := 21*(P:ℝ)^3
  let U : ℝ := (P:ℝ)^(13/4:ℝ)
  let F (j : ℕ) := recDist M ((j:ℝ)*α+t)
  have hP2 : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hP1 : (1:ℝ) ≤ P := by linarith
  have hPpos : (0:ℝ) < P := by linarith
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hlog0 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hsum := shifted_rec_dist_le (H := 4*P) hq hcop hM0 happrox t
  have hsub : (Finset.Icc 1 P).image (fun y : ℕ => 4*y) ⊆ Finset.Icc 1 (4*P) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz1,hzP⟩ := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h₀ : (∑ y ∈ Finset.Icc 1 P, recDist M (4*(y:ℝ)*α+t))
      ≤ (4*(P:ℝ)/(q:ℝ)+1)*(5*M + 2*(q:ℝ)*(1+Real.log q)) := by
    calc
      _ = ∑ j ∈ (Finset.Icc 1 P).image (fun y : ℕ => 4*y), F j := by
        rw [Finset.sum_image (by intro x _ y _ h; change 4*x = 4*y at h; omega)]
        apply Finset.sum_congr rfl
        intro y _
        simp [F, Nat.cast_mul]
      _ ≤ ∑ j ∈ Finset.Icc 1 (4*P), F j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => recDist_nonneg hM0 _)
      _ ≤ _ := by simpa [F, Nat.cast_mul] using hsum
  have hU (n : ℕ) (hn : n ≤ 3) : (P:ℝ)^n ≤ U := by
    rw [← Real.rpow_natCast]
    have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have h₁ : (P:ℝ)^4/(q:ℝ) ≤ U := by
    rw [div_le_iff₀ hqpos]
    calc
      _ = U*(P:ℝ)^(3/4:ℝ) := by
        dsimp only [U]
        rw [← Real.rpow_add hPpos, show (13/4:ℝ)+3/4 = ((4:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left hqlo hU0
  have hlog : 1+Real.log q ≤ 4*(1+Real.log P) := by
    have hh := Real.log_le_log hqpos hqhi
    rw [Real.log_rpow hPpos] at hh
    linarith
  have hlogq : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg hq1]
  have hB : (4*(P:ℝ)/(q:ℝ)+1)*(5*M + 2*(q:ℝ)*(1+Real.log q))
      ≤ 565*U*(1+Real.log P) := by
    calc
      _ = 420*((P:ℝ)^4/(q:ℝ))+105*(P:ℝ)^3+8*(P:ℝ)*(1+Real.log q)
            +2*(q:ℝ)*(1+Real.log q) := by dsimp [M]; field_simp; ring
      _ ≤ 420*U+105*U+8*U*(4*(1+Real.log P))+2*U*(4*(1+Real.log P)) := by
        have hUP : (P:ℝ) ≤ U := by simpa using hU 1 (by decide)
        gcongr
        exact hU 3 (by decide)
      _ ≤ _ := by nlinarith [mul_nonneg hU0 hlog0]
  rw [div_le_iff₀ hPpos]
  refine (h₀.trans hB).trans_eq ?_
  have he : U = (P:ℝ)^(9/4:ℝ)*(P:ℝ) := by
    calc
      U = (P:ℝ)^((9/4:ℝ)+1) := by dsimp only [U]; norm_num
      _ = _ := by rw [Real.rpow_add hPpos, Real.rpow_one]
  rw [he]
  ring

end
end DavenportShiftKernel

