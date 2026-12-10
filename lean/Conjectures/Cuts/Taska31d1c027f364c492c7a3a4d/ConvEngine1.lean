import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine0

open scoped BigOperators

namespace TA31D

/-! ### Part 4A: `fastLog_gap`, `ValidBinFn`, `bin_card_bound_of_valid` (`Odd q`), and `splitSlot` -/

theorem fastLog_gap {p : ℕ} (hp1 : 1 ≤ p) (hpu : p ≤ upper) :
    ((fastLog p).1 : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
    (logScale : ℝ) * Real.log (p : ℝ) ≤ ((fastLog p).1 : ℝ) + 4195000 := by
  have hs := scaledLogSound hp1
  rw [← fastLog_eq tableOK] at hs
  refine ⟨hs.1, ?_⟩
  have hdiff : (fastLog p).2 ≤ (fastLog p).1 + 4195000 := by
    unfold fastLog logFudge
    have hlog2 : p.log2 ≤ 37 := by
      have : p < 2 ^ 38 := lt_of_le_of_lt hpu (by decide)
      by_contra hge
      have h38 : 2 ^ 38 ≤ 2 ^ p.log2 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.log2_self_le (show p ≠ 0 by omega)
      omega
    dsimp only; omega
  have hdiffR : ((fastLog p).2 : ℝ) ≤ ((fastLog p).1 : ℝ) + 4195000 := by exact_mod_cast hdiff
  linarith [hs.2]


theorem nat_lt_succ_div_mul (a b : ℕ) (hb : 0 < b) : a < (a / b + 1) * b := by
  have hm := Nat.div_add_mod a b; have hl := Nat.mod_lt a hb
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

theorem nat_le_ceilDiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have hm := Nat.div_add_mod (a + b - 1) b; have hl := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hm; omega

theorem nat_ceilDiv_mul_le (a b : ℕ) : (a + b - 1) / b * b ≤ a + b := by
  have := Nat.div_mul_le_self (a + b - 1) b; omega

/-- Unified approximate-log bin spec: `b ≤ R * log u < b + 1 + 1/32` (used for pairs). -/
def ValidBinFn (R : ℕ) (S : Finset ℕ) (binFn : ℕ → ℕ) : Prop :=
  ∀ u ∈ S, (binFn u : ℝ) ≤ (R : ℝ) * Real.log (u : ℝ) ∧
    (R : ℝ) * Real.log (u : ℝ) < (binFn u : ℝ) + 1 + 1 / 32

/-- Tighter `1/64`-bin spec for `H_lo` (used for both pairs and triples!). -/
def ValidBinFn64 (R : ℕ) (S : Finset ℕ) (binFn : ℕ → ℕ) : Prop :=
  ∀ u ∈ S, (binFn u : ℝ) ≤ (R : ℝ) * Real.log (u : ℝ) ∧
    (R : ℝ) * Real.log (u : ℝ) < (binFn u : ℝ) + 1 + 1 / 64

theorem ValidBinFn64.to32 {R : ℕ} {S : Finset ℕ} {binFn : ℕ → ℕ}
    (h : ValidBinFn64 R S binFn) : ValidBinFn R S binFn :=
  fun u hu => ⟨(h u hu).1, by linarith [(h u hu).2]⟩

theorem validBinFn_logBin {R : ℕ} {S : Finset ℕ} (hS : ∀ u ∈ S, 1 ≤ u) :
    ValidBinFn R S (logBin R) := fun u hu => by
  unfold logBin
  have hnn : 0 ≤ (R : ℝ) * Real.log (u : ℝ) := mul_nonneg (Nat.cast_nonneg R) (Real.log_nonneg (by exact_mod_cast hS u hu))
  exact ⟨Nat.floor_le hnn, by linarith [Nat.lt_floor_add_one ((R : ℝ) * Real.log (u : ℝ))]⟩


theorem validBinFn64_logBin {R : ℕ} {S : Finset ℕ} (hS : ∀ u ∈ S, 1 ≤ u) :
    ValidBinFn64 R S (logBin R) := by
  intro u hu
  have hnn : 0 ≤ (R : ℝ) * Real.log (u : ℝ) := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hS u hu))
  unfold logBin; exact ⟨Nat.floor_le hnn, lt_trans (Nat.lt_floor_add_one _) (by linarith)⟩
theorem mod_eq_dvd_sub {m a b : ℕ} (hab : a ≤ b) (hmod : a % m = b % m) : m ∣ (b - a) := by
  have h1 := Nat.div_add_mod a m; have h2 := Nat.div_add_mod b m
  have hle : a / m ≤ b / m := Nat.div_le_div_right hab
  refine ⟨b / m - a / m, ?_⟩
  rw [Nat.mul_sub]; omega

theorem odd_mod_eq_dvd_lcm2 {q a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : a ≤ b) (hmod : a % q = b % q) : Nat.lcm 2 q ∣ (b - a) := by
  have hd2 : 2 ∣ (b - a) := by
    obtain ⟨ka, rfl⟩ := ha; obtain ⟨kb, rfl⟩ := hb
    exact ⟨kb - ka, by omega⟩
  exact Nat.lcm_dvd hd2 (mod_eq_dvd_sub hab hmod)

theorem val6_odd (s : ℕ) : Odd (val6 0 s) := by
  unfold val6
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · rw [h]; exact ⟨3 * (s / 2), by omega⟩
  · rw [h]; exact ⟨3 * (s / 2) + 2, by omega⟩

theorem val6_mod6 (s : ℕ) : val6 0 s % 6 = 1 ∨ val6 0 s % 6 = 5 := by
  unfold val6
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · left; omega
  · right; omega

theorem log_sub_ge_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : a / b - 1 = -((b - a) / b) := by field_simp [hb.ne']; ring
  linarith

theorem bin_card_bound_step {R step M K : ℕ} {F : Finset ℕ} {binFn : ℕ → ℕ} {b : ℕ}
    (hR : 0 < R)
    (hF_pos : ∀ u ∈ F, 1 ≤ u) (hF_le : ∀ u ∈ F, u ≤ M)
    (hF_bin : ∀ u ∈ F, binFn u = b)
    (hv : ValidBinFn R F binFn)
    (hstep : ∀ u ∈ F, ∀ v ∈ F, u ≤ v → step ∣ (v - u))
    (hK : 33 * M ≤ 32 * R * step * K) :
    F.card ≤ K := by
  by_cases hne : F.Nonempty
  · set u0 := F.min' hne
    have hu0F : u0 ∈ F := Finset.min'_mem F hne
    have hsub : F ⊆ (Finset.range K).image (fun m => u0 + step * m) := by
      intro u huF
      have hle : u0 ≤ u := Finset.min'_le F u huF
      obtain ⟨m, hm⟩ := hstep u0 hu0F u huF hle
      have hm_lt : m < K := by
        by_contra hge
        have hmK : K ≤ m := by omega
        have hu_pos : (0 : ℝ) < u0 := by exact_mod_cast (show 0 < u0 by have := hF_pos u0 hu0F; omega)
        have hu_le : (u0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hle
        have hlog := log_sub_ge_div hu_pos hu_le
        have hbu0 := hv u0 hu0F; have hbu := hv u huF
        rw [hF_bin u0 hu0F] at hbu0; rw [hF_bin u huF] at hbu
        have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
        have hdiff_log : (R : ℝ) * (Real.log (u : ℝ) - Real.log (u0 : ℝ)) < 33 / 32 := by linarith [hbu0.1, hbu.2]
        have hmul_log : (R : ℝ) * (((u : ℝ) - (u0 : ℝ)) / (u : ℝ)) < 33 / 32 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog hRpos.le) hdiff_log
        have hu_pos' : (0 : ℝ) < u := lt_of_lt_of_le hu_pos hu_le
        have h1 : (32 : ℝ) * (R : ℝ) * ((u : ℝ) - (u0 : ℝ)) < 33 * (u : ℝ) := by
          rw [mul_div_assoc', div_lt_iff₀ hu_pos'] at hmul_log; linarith
        have h2 : (u : ℝ) - (u0 : ℝ) = ((step * m : ℕ) : ℝ) := by
          have : (u - u0 : ℕ) = step * m := hm
          have hsubR : ((u - u0 : ℕ) : ℝ) = (u : ℝ) - (u0 : ℝ) := Nat.cast_sub hle
          rw [← hsubR, this]
        have h3 : (u : ℝ) ≤ (M : ℝ) := by exact_mod_cast hF_le u huF
        have h4 : (32 : ℝ) * (R : ℝ) * ((step * m : ℕ) : ℝ) < 33 * (M : ℝ) := by rw [← h2]; linarith
        have h5 : 32 * R * step * K ≤ 32 * R * (step * m) := by
          rw [show 32 * R * (step * m) = 32 * R * step * m by ring]; exact Nat.mul_le_mul_left _ hmK
        have h5R : ((32 * R * step * K : ℕ) : ℝ) ≤ ((32 * R * (step * m) : ℕ) : ℝ) := by exact_mod_cast h5
        have hKR : ((33 * M : ℕ) : ℝ) ≤ ((32 * R * step * K : ℕ) : ℝ) := by exact_mod_cast hK
        push_cast at h4 h5R hKR; linarith
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

theorem bin_card_bound_of_valid {R q M K : ℕ} {S : Finset ℕ} {binFn : ℕ → ℕ}
    (hR : 0 < R) (_hq1 : 1 ≤ q)
    (hS_odd : ∀ u ∈ S, Odd u) (hS_pos : ∀ u ∈ S, 1 ≤ u) (hS_le : ∀ u ∈ S, u ≤ M)
    (hv : ValidBinFn R S binFn)
    (hK : 33 * M ≤ 32 * R * (Nat.lcm 2 q) * K) (b a : ℕ) :
    (S.filter fun u => binFn u = b ∧ u % q = a).card ≤ K :=
  bin_card_bound_step hR
    (fun u hu => hS_pos u (Finset.mem_filter.mp hu).1)
    (fun u hu => hS_le u (Finset.mem_filter.mp hu).1)
    (fun u hu => (Finset.mem_filter.mp hu).2.1)
    (fun u hu => hv u (Finset.mem_filter.mp hu).1)
    (fun u hu v hv' huv =>
      odd_mod_eq_dvd_lcm2 (hS_odd u (Finset.mem_filter.mp hu).1) (hS_odd v (Finset.mem_filter.mp hv').1)
        huv ((Finset.mem_filter.mp hu).2.2.trans (Finset.mem_filter.mp hv').2.2.symm))
    hK

def cap255Of (q : ℕ) : ℕ :=
  if Nat.beq (Nat.mod q 3) 0 then Nat.mul (Nat.lcm 2 q) 255
  else Nat.mul (Nat.lcm 6 q) 127

theorem bin_card_bound_val6_255 {R q M : ℕ} {S : Finset ℕ} {binFn : ℕ → ℕ}
    (hR : 0 < R) (hq1 : 1 ≤ q)
    (hS_mod6 : ∀ u ∈ S, u % 6 = 1 ∨ u % 6 = 5) (hS_pos : ∀ u ∈ S, 1 ≤ u) (hS_le : ∀ u ∈ S, u ≤ M)
    (hv : ValidBinFn R S binFn)
    (hK : 33 * M ≤ 32 * R * cap255Of q) (b a : ℕ) :
    (S.filter fun u => binFn u = b ∧ u % q = a).card ≤ 255 := by
  unfold cap255Of at hK
  by_cases h3 : Nat.mod q 3 = 0
  · have hb : Nat.beq (Nat.mod q 3) 0 = true := Nat.beq_eq.mpr h3
    rw [hb, if_pos rfl] at hK
    have hS_odd : ∀ u ∈ S, Odd u := fun u hu => by
      rcases hS_mod6 u hu with h1 | h5 <;> [exact ⟨u / 2, by omega⟩; exact ⟨u / 2, by omega⟩]
    exact bin_card_bound_of_valid hR hq1 hS_odd hS_pos hS_le hv
      (by rwa [show Nat.mul (Nat.lcm 2 q) 255 = Nat.lcm 2 q * 255 from rfl, ← Nat.mul_assoc] at hK) b a
  · have hb : Nat.beq (Nat.mod q 3) 0 = false := by
      cases h : Nat.beq (Nat.mod q 3) 0 with
      | false => rfl | true => exact absurd (Nat.beq_eq.mp h) h3
    rw [hb] at hK; simp only [Bool.false_eq_true, ite_false] at hK
    have hK' : 33 * M ≤ 32 * R * Nat.lcm 6 q * 127 := by
      rwa [show Nat.mul (Nat.lcm 6 q) 127 = Nat.lcm 6 q * 127 from rfl, ← Nat.mul_assoc] at hK
    set F := S.filter fun u => binFn u = b ∧ u % q = a
    set F1 := F.filter fun u => u % 6 = 1
    set F5 := F.filter fun u => u % 6 = 5
    have hsub : F ⊆ F1 ∪ F5 := fun u hu => by
      have huS := (Finset.mem_filter.mp hu).1
      rcases hS_mod6 u huS with h1 | h5
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h5⟩)
    have hbd : ∀ r, (F.filter fun u => u % 6 = r).card ≤ 127 := fun r =>
      bin_card_bound_step hR
        (fun u hu => hS_pos u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
        (fun u hu => hS_le u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1)
        (fun u hu => hv u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
        (fun u hu v hv' huv => Nat.lcm_dvd
          (mod_eq_dvd_sub huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv').2.symm))
          (mod_eq_dvd_sub huv ((Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).2.2.symm)))
        hK'
    have h1 : F1.card ≤ 127 := hbd 1; have h5 : F5.card ≤ 127 := hbd 5
    have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le F1 F5)
    omega


def splitSlot : ℕ := 105415

theorem splitSlot_spec : val6 0 (splitSlot - 1) ≤ splitMax ∧ splitMax < val6 0 splitSlot := by
  decide


/-! ### Part 4B: Generic `spreadLaneW` / `spreadLanePre` and Full `fTreeRcmP` Chunk Builder (`q = 23..47`) -/

noncomputable def mkLaneSpreadGo (wLane D S phi d_phi : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let b := Nat.shiftLeft 1 k
    let wBin := Nat.mul (Nat.mul 2 wLane) phi
    let wb := Nat.mul wLane b
    let wb2 := Nat.mul 2 wb
    let wb4 := Nat.mul 4 wb
    forceNat (repK (Nat.sub (Nat.sub d_phi 1) k) (allBits wb) wb4) fun base =>
    forceNat (Nat.land base (allBits wBin)) fun mBinLo =>
    forceNat (Nat.land base (allBits (Nat.sub wBin wb2))) fun mBinHi =>
    forceNat (repK D mBinLo S) fun mAllLo =>
    forceNat (repK D mBinHi S) fun mAllHi =>
      (wb, mAllLo, mAllHi) :: mkLaneSpreadGo wLane D S phi d_phi k

noncomputable def mkLaneSpread (wLane D S phi d_phi : ℕ) : List (ℕ × ℕ × ℕ) :=
  mkLaneSpreadGo wLane D S phi d_phi d_phi

noncomputable def spreadLanePre : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], cur => cur
  | (wb, mAllLo, mAllHi) :: rest, cur =>
    forceNat (Nat.land cur mAllLo) fun lo =>
    forceNat (Nat.land (Nat.shiftRight cur wb) mAllHi) fun hi =>
    forceNat (Nat.add lo (Nat.shiftLeft hi (Nat.mul 2 wb))) fun nxt =>
      spreadLanePre rest nxt

set_option maxHeartbeats 1600000 in
theorem spreadLanePre_mkGo_eq (wLane D S phi d_phi : ℕ)
    (hw0 : 0 < wLane) (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hS : 2 * wLane * phi ≤ S)
    {f : ℕ → ℕ → ℕ} (hf : ∀ t < 2 ^ D, ∀ j < phi, f t j < 2 ^ wLane) :
    ∀ k ≤ d_phi,
      let cur := packW S (2 ^ D) (fun t =>
        ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / 2 ^ k) * 2 ^ k) + wLane * (j % 2 ^ k)))
      spreadLanePre (mkLaneSpreadGo wLane D S phi d_phi k) cur =
        packW S (2 ^ D) (fun t => packW (2 * wLane) phi (f t)) := by
  intro k
  induction k with
  | zero =>
    intro _ cur
    unfold mkLaneSpreadGo spreadLanePre; dsimp only [cur]; unfold packW
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_one, Nat.mul_zero, Nat.add_zero, pow_mul]
  | succ r ih =>
    intro hr cur
    have hb_eq : Nat.shiftLeft 1 r = 2 ^ r := by change 1 <<< r = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    set b := 2 ^ r
    have hbpos : 0 < b := Nat.pow_pos (by decide : 0 < 2)
    have h2b : 2 ^ (r + 1) = 2 * b := by rw [pow_succ]; ring
    set wBin := 2 * wLane * phi
    have hwb0 : 0 < wBin := by dsimp [wBin]; positivity
    have hS0 : 0 < S := by omega
    set mBin := (repK (d_phi - 1 - r) (2 ^ (wLane * b) - 1) (4 * wLane * b)) &&& (2 ^ wBin - 1)
    set mBinHi := (repK (d_phi - 1 - r) (2 ^ (wLane * b) - 1) (4 * wLane * b)) &&& (2 ^ (wBin - 2 * wLane * b) - 1)
    have hstep_bin : ∀ t < 2 ^ D,
        let v := ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))
        (v &&& mBin) + (((v >>> (wLane * b)) &&& mBinHi) <<< (2 * wLane * b)) =
          ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / b) * b) + wLane * (j % b)) ∧
        v < 2 ^ S ∧ (((v >>> (wLane * b)) &&& mBinHi) <<< (2 * wLane * b)) < 2 ^ S := by
      intro t ht v
      let g_in : ℕ → ℕ := fun slot =>
        let q := slot / (4 * b); let r' := slot % (4 * b)
        if r' < 2 * b ∧ q * (2 * b) + r' < phi then f t (q * (2 * b) + r') else 0
      let g_out : ℕ → ℕ := fun slot =>
        let q := slot / (4 * b); let r' := slot % (4 * b)
        if r' < b ∧ q * (2 * b) + r' < phi then f t (q * (2 * b) + r')
        else if 2 * b ≤ r' ∧ r' < 3 * b ∧ q * (2 * b) + (r' - b) < phi then f t (q * (2 * b) + (r' - b))
        else 0
      have hgin_lt : ∀ slot < 2 * phi, g_in slot < 2 ^ wLane := fun s _ => by
        dsimp only [g_in]; split_ifs with h; exact hf t ht _ h.2; positivity
      have hv_pack : v = packW wLane (2 * phi) g_in := by
        dsimp only [v]; unfold packW; simp_rw [← pow_mul]
        have hbij : (∑ j ∈ Finset.range phi, f t j * 2 ^ (2 * wLane * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) =
            ∑ slot ∈ (Finset.range (2 * phi)).filter (fun slot => slot % (4 * b) < 2 * b ∧ (slot / (4 * b)) * (2 * b) + slot % (4 * b) < phi),
              g_in slot * 2 ^ (wLane * slot) := by
          refine Finset.sum_bij (fun j _ => 4 * b * (j / (2 * b)) + j % (2 * b)) ?_ ?_ ?_ ?_
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            have hrem : j % (2 * b) < 2 * b := Nat.mod_lt j (by omega)
            have hrem4 : j % (2 * b) < 4 * b := by omega
            have hdiv : (4 * b * (j / (2 * b)) + j % (2 * b)) / (4 * b) = j / (2 * b) := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem4, Nat.add_zero]
            have hmod : (4 * b * (j / (2 * b)) + j % (2 * b)) % (4 * b) = j % (2 * b) := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem4]
            have hlt2 : 4 * b * (j / (2 * b)) + j % (2 * b) < 2 * phi := by
              have d := Nat.div_add_mod j (2 * b)
              have : 4 * b * (j / (2 * b)) = 2 * (2 * b * (j / (2 * b))) := by ring
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2, by rw [hmod]; exact hrem, by
              rw [hdiv, hmod, Nat.mul_comm _ (2 * b), Nat.div_add_mod]; exact hj'⟩
          · intro j1 _ j2 _ he
            have h1 := Nat.div_add_mod j1 (2 * b); have h2 := Nat.div_add_mod j2 (2 * b)
            have hm1 := Nat.mod_lt j1 (show 0 < 2 * b by positivity); have hm2 := Nat.mod_lt j2 (show 0 < 2 * b by positivity)
            have hm1_4 : j1 % (2 * b) < 4 * b := lt_of_lt_of_le hm1 (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))
            have hm2_4 : j2 % (2 * b) < 4 * b := lt_of_lt_of_le hm2 (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))
            have hd1 : (4 * b * (j1 / (2 * b)) + j1 % (2 * b)) / (4 * b) = j1 / (2 * b) := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hm1_4, Nat.add_zero]
            have hd2 : (4 * b * (j2 / (2 * b)) + j2 % (2 * b)) / (4 * b) = j2 / (2 * b) := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hm2_4, Nat.add_zero]
            have hq : j1 / (2 * b) = j2 / (2 * b) := by rw [← hd1, ← hd2, he]
            have hmod_eq : j1 % (2 * b) = j2 % (2 * b) := by rw [hq] at he; omega
            rw [← h1, ← h2, hq, hmod_eq]
          · intro slot hs
            obtain ⟨_, hrem, hltp⟩ := Finset.mem_filter.mp hs
            set j := (slot / (4 * b)) * (2 * b) + slot % (4 * b)
            have hjdiv : j / (2 * b) = slot / (4 * b) := by
              dsimp only [j]; rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, Nat.add_zero]
            have hjmod : j % (2 * b) = slot % (4 * b) := by
              dsimp only [j]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
            refine ⟨j, Finset.mem_range.mpr hltp, ?_⟩
            rw [hjdiv, hjmod]; exact Nat.div_add_mod slot (4 * b)
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            have hrem : j % (2 * b) < 2 * b := Nat.mod_lt j (by positivity)
            have hrem4 : j % (2 * b) < 4 * b := lt_of_lt_of_le hrem (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))
            have hdiv : (4 * b * (j / (2 * b)) + j % (2 * b)) / (4 * b) = j / (2 * b) := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem4, Nat.add_zero]
            have hmod : (4 * b * (j / (2 * b)) + j % (2 * b)) % (4 * b) = j % (2 * b) := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem4]
            dsimp only [g_in]; rw [hdiv, hmod, Nat.mul_comm (j / (2 * b)) (2 * b), Nat.div_add_mod]
            simp only [hrem, hj', and_self, ite_true]
            congr 2; ring
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun slot _ => by dsimp only [g_in]; split_ifs <;> simp
      have hout_pack : (∑ j ∈ Finset.range phi, f t j * 2 ^ (2 * wLane * ((j / b) * b) + wLane * (j % b))) =
          packW wLane (2 * phi) g_out := by
        unfold packW; simp_rw [← pow_mul]
        have hbij : (∑ j ∈ Finset.range phi, f t j * 2 ^ (2 * wLane * ((j / b) * b) + wLane * (j % b))) =
            ∑ slot ∈ (Finset.range (2 * phi)).filter (fun slot =>
              (slot % (4 * b) < b ∧ (slot / (4 * b)) * (2 * b) + slot % (4 * b) < phi) ∨
              (2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b ∧ (slot / (4 * b)) * (2 * b) + (slot % (4 * b) - b) < phi)),
              g_out slot * 2 ^ (wLane * slot) := by
          refine Finset.sum_bij (fun j _ => 2 * b * (j / b) + j % b) ?_ ?_ ?_ ?_
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            have hrb : j % b < b := Nat.mod_lt j hbpos
            have h2s : 2 * b * (j / b) + j % b < 2 * phi := by
              have d := Nat.div_add_mod j b
              have : 2 * b * (j / b) = 2 * (b * (j / b)) := by ring
              omega
            have hpar := Nat.div_add_mod (j / b) 2
            have heq_slot : 2 * b * (j / b) + j % b = 4 * b * ((j / b) / 2) + (2 * b * ((j / b) % 2) + j % b) := by nlinarith
            have hrem_lt : 2 * b * ((j / b) % 2) + j % b < 4 * b := by have := Nat.mod_lt (j / b) (by decide : 0 < 2); nlinarith
            have hdiv : (2 * b * (j / b) + j % b) / (4 * b) = (j / b) / 2 := by
              rw [heq_slot, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
            have hmod : (2 * b * (j / b) + j % b) % (4 * b) = 2 * b * ((j / b) % 2) + j % b := by
              rw [heq_slot, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2s, ?_⟩
            rw [hdiv, hmod]
            rcases Nat.mod_two_eq_zero_or_one (j / b) with hp | hp
            · left; rw [hp]; simp only [mul_zero, zero_add]
              refine ⟨hrb, ?_⟩; have := Nat.div_add_mod j b; nlinarith
            · right; rw [hp]; simp only [mul_one]
              refine ⟨by omega, by omega, ?_⟩
              have hsub_b : 2 * b + j % b - b = b + j % b := by omega
              rw [hsub_b]; have := Nat.div_add_mod j b; nlinarith
          · intro j1 _ j2 _ he
            have h1 := Nat.div_add_mod j1 b; have h2 := Nat.div_add_mod j2 b
            have hm1 := Nat.mod_lt j1 hbpos; have hm2 := Nat.mod_lt j2 hbpos
            have hm1_2 : j1 % b < 2 * b := lt_of_lt_of_le hm1 (Nat.le_mul_of_pos_left b (by decide))
            have hm2_2 : j2 % b < 2 * b := lt_of_lt_of_le hm2 (Nat.le_mul_of_pos_left b (by decide))
            have hd1 : (2 * b * (j1 / b) + j1 % b) / (2 * b) = j1 / b := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hm1_2, Nat.add_zero]
            have hd2 : (2 * b * (j2 / b) + j2 % b) / (2 * b) = j2 / b := by
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hm2_2, Nat.add_zero]
            have hq : j1 / b = j2 / b := by rw [← hd1, ← hd2, he]
            have hmod_eq : j1 % b = j2 % b := by rw [hq] at he; omega
            rw [← h1, ← h2, hq, hmod_eq]
          · intro slot hs
            obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hs
            rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · set j := (slot / (4 * b)) * (2 * b) + slot % (4 * b)
              have hjdiv : j / b = 2 * (slot / (4 * b)) := by
                dsimp only [j]
                rw [show slot / (4 * b) * (2 * b) = b * (2 * (slot / (4 * b))) by ring,
                  Nat.mul_add_div hbpos, Nat.div_eq_of_lt h1, Nat.add_zero]
              have hjmod : j % b = slot % (4 * b) := by
                dsimp only [j]
                rw [show slot / (4 * b) * (2 * b) = b * (2 * (slot / (4 * b))) by ring,
                  Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
              refine ⟨j, Finset.mem_range.mpr h2, ?_⟩
              rw [hjdiv, hjmod, show 2 * b * (2 * (slot / (4 * b))) = 4 * b * (slot / (4 * b)) by ring]
              exact Nat.div_add_mod slot (4 * b)
            · set j := (slot / (4 * b)) * (2 * b) + (slot % (4 * b) - b)
              have hjdiv : j / b = 2 * (slot / (4 * b)) + 1 := by
                dsimp only [j]
                have hmul_b : slot / (4 * b) * (2 * b) = b * (2 * (slot / (4 * b))) := by ring
                have heq : slot / (4 * b) * (2 * b) + (slot % (4 * b) - b) =
                    b * (2 * (slot / (4 * b)) + 1) + (slot % (4 * b) - 2 * b) := by
                  rw [hmul_b, Nat.mul_add, Nat.mul_one]; omega
                have hsub_lt : slot % (4 * b) - 2 * b < b :=
                  Nat.sub_lt_left_of_lt_add h1 (by rw [show 2 * b + b = 3 * b by ring]; exact h2)
                rw [heq, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
              have hjmod : j % b = slot % (4 * b) - 2 * b := by
                dsimp only [j]
                have hmul_b : slot / (4 * b) * (2 * b) = b * (2 * (slot / (4 * b))) := by ring
                have heq : slot / (4 * b) * (2 * b) + (slot % (4 * b) - b) =
                    b * (2 * (slot / (4 * b)) + 1) + (slot % (4 * b) - 2 * b) := by
                  rw [hmul_b, Nat.mul_add, Nat.mul_one]; omega
                have hsub_lt : slot % (4 * b) - 2 * b < b :=
                  Nat.sub_lt_left_of_lt_add h1 (by rw [show 2 * b + b = 3 * b by ring]; exact h2)
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
              refine ⟨j, Finset.mem_range.mpr h3, ?_⟩
              rw [hjdiv, hjmod]
              have hdm := Nat.div_add_mod slot (4 * b)
              have : 2 * b * (2 * (slot / (4 * b)) + 1) = 4 * b * (slot / (4 * b)) + 2 * b := by ring
              omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            have hrb : j % b < b := Nat.mod_lt j hbpos
            have hpar := Nat.div_add_mod (j / b) 2
            have heq_slot : 2 * b * (j / b) + j % b = 4 * b * ((j / b) / 2) + (2 * b * ((j / b) % 2) + j % b) := by nlinarith
            have hrem_lt : 2 * b * ((j / b) % 2) + j % b < 4 * b := by have := Nat.mod_lt (j / b) (by decide : 0 < 2); nlinarith
            have hdiv : (2 * b * (j / b) + j % b) / (4 * b) = (j / b) / 2 := by
              rw [heq_slot, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
            have hmod : (2 * b * (j / b) + j % b) % (4 * b) = 2 * b * ((j / b) % 2) + j % b := by
              rw [heq_slot, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
            dsimp only [g_out]; rw [hdiv, hmod]
            rcases Nat.mod_two_eq_zero_or_one (j / b) with hp | hp
            · rw [hp]; simp only [mul_zero, zero_add]
              have hj_eq : (j / b) / 2 * (2 * b) + j % b = j := by have := Nat.div_add_mod j b; nlinarith
              rw [hj_eq]; simp only [hrb, hj', and_self, ite_true]; congr 2; ring
            · rw [hp]; simp only [mul_one]
              have hnot : ¬ (2 * b + j % b < b) := by omega
              have hsub_b : 2 * b + j % b - b = b + j % b := by omega
              have hj_eq : (j / b) / 2 * (2 * b) + (b + j % b) = j := by have := Nat.div_add_mod j b; nlinarith
              simp only [hnot, false_and, ite_false, hsub_b, hj_eq, hj', show 2 * b ≤ 2 * b + j % b by omega,
                show 2 * b + j % b < 3 * b by omega, and_self, ite_true]; congr 2; ring
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun slot _ => by
          dsimp only [g_out]
          by_cases h1 : slot % (4 * b) < b ∧ slot / (4 * b) * (2 * b) + slot % (4 * b) < phi
          · simp [h1]
          · by_cases h2 : 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b ∧ slot / (4 * b) * (2 * b) + (slot % (4 * b) - b) < phi
            · simp [h1, h2]
            · simp [h1, h2]
      have hmBin_pack : mBin = packW wLane (2 * phi) (fun slot => if slot % (4 * b) < b then 2 ^ wLane - 1 else 0) := by
        dsimp only [mBin]
        have hlt_m : ∀ slot < 2 * phi, (if slot % (4 * b) < b then 2 ^ wLane - 1 else 0) < 2 ^ wLane := fun _ _ => by
          split_ifs; exact Nat.sub_lt (by positivity) (by decide); positivity
        have hrep_le : wBin ≤ (4 * wLane * b) * 2 ^ (d_phi - 1 - r) := by
          dsimp only [wBin, b]
          have hpow : 2 ^ r * 2 ^ (d_phi - 1 - r) = 2 ^ (d_phi - 1) := by rw [← pow_add]; congr 1; omega
          have h2d : 2 * 2 ^ (d_phi - 1) = 2 ^ d_phi := by
            rw [← pow_succ']; congr 1; omega
          have : 4 * wLane * 2 ^ r * 2 ^ (d_phi - 1 - r) = 2 * wLane * (2 * 2 ^ (d_phi - 1)) := by
            calc 4 * wLane * 2 ^ r * 2 ^ (d_phi - 1 - r)
                = 2 * wLane * (2 * (2 ^ r * 2 ^ (d_phi - 1 - r))) := by ring
              _ = 2 * wLane * (2 * 2 ^ (d_phi - 1)) := by rw [hpow]
          rw [this, h2d]; exact Nat.mul_le_mul_left (2 * wLane) hphi
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
        by_cases hi : i < wBin
        · simp only [decide_eq_true hi, Bool.and_true]
          have hslot : i / wLane < 2 * phi := by dsimp [wBin] at hi; exact Nat.div_lt_of_lt_mul (by linarith)
          have htb_rhs : (packW wLane (2 * phi) (fun slot => if slot % (4 * b) < b then 2 ^ wLane - 1 else 0)).testBit i =
              decide ((i / wLane) % (4 * b) < b) := by
            have hg := packW_get (w := wLane) (L := 2 * phi) hslot hlt_m
            have h1 : (packW wLane (2 * phi) (fun slot => if slot % (4 * b) < b then 2 ^ wLane - 1 else 0)).testBit i =
                (if (i / wLane) % (4 * b) < b then 2 ^ wLane - 1 else 0).testBit (i % wLane) := by
              conv_rhs => rw [← hg]
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.div_add_mod i wLane]
              simp [Nat.mod_lt i hw0]
            rw [h1]; by_cases hc : (i / wLane) % (4 * b) < b
            · simp [hc, Nat.testBit_two_pow_sub_one, Nat.mod_lt i hw0]
            · simp [hc]
          rw [htb_rhs]
          have hrep_pk : repK (d_phi - 1 - r) (2 ^ (wLane * b) - 1) (4 * wLane * b) &&& (2 ^ ((4 * wLane * b) * 2 ^ (d_phi - 1 - r)) - 1) =
              packW (4 * wLane * b) (2 ^ (d_phi - 1 - r)) (fun _ => 2 ^ (wLane * b) - 1) :=
            repK_and_allBits_eq_packW (by positivity) le_rfl (by
              have h1 : 2 ^ (wLane * b) ≤ 2 ^ (4 * wLane * b) := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
              have h2 : 0 < 2 ^ (wLane * b) := by positivity
              omega)
          have hhi_lt : i < (4 * wLane * b) * 2 ^ (d_phi - 1 - r) := lt_of_lt_of_le hi hrep_le
          have h1 : (repK (d_phi - 1 - r) (2 ^ (wLane * b) - 1) (4 * wLane * b)).testBit i =
              (packW (4 * wLane * b) (2 ^ (d_phi - 1 - r)) (fun _ => 2 ^ (wLane * b) - 1)).testBit i := by
            rw [← hrep_pk, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hhi_lt, Bool.and_true]
          rw [h1]
          have hq4 : i / (4 * wLane * b) < 2 ^ (d_phi - 1 - r) := Nat.div_lt_of_lt_mul hhi_lt
          have hg := packW_get (w := 4 * wLane * b) (L := 2 ^ (d_phi - 1 - r)) hq4 (fun _ _ => by
            have h1 : 2 ^ (wLane * b) ≤ 2 ^ (4 * wLane * b) := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
            have h2 : 0 < 2 ^ (wLane * b) := by positivity
            exact lt_of_lt_of_le (Nat.sub_lt h2 (by decide : 0 < 1)) h1)
          have htb_lhs : (packW (4 * wLane * b) (2 ^ (d_phi - 1 - r)) (fun _ => 2 ^ (wLane * b) - 1)).testBit i =
              (2 ^ (wLane * b) - 1).testBit (i % (4 * wLane * b)) := by
            conv_rhs => rw [← hg]
            rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.div_add_mod i (4 * wLane * b)]
            simp [Nat.mod_lt i (by positivity : 0 < 4 * wLane * b)]
          rw [htb_lhs, Nat.testBit_two_pow_sub_one]
          have hiff : i % (4 * wLane * b) < wLane * b ↔ (i / wLane) % (4 * b) < b := by
            have hdiv_eq : i / (4 * wLane * b) = (i / wLane) / (4 * b) := by
              rw [show 4 * wLane * b = wLane * (4 * b) by ring, ← Nat.div_div_eq_div_mul]
            have h1 := Nat.div_add_mod i wLane
            have h2 := Nat.div_add_mod (i / wLane) (4 * b)
            have h3 := Nat.div_add_mod i (4 * wLane * b)
            have hrw : i % wLane < wLane := Nat.mod_lt i hw0
            have hmod_eq : i % (4 * wLane * b) = wLane * ((i / wLane) % (4 * b)) + i % wLane := by
              rw [hdiv_eq] at h3
              have : 4 * wLane * b * ((i / wLane) / (4 * b)) = wLane * (4 * b * ((i / wLane) / (4 * b))) := by ring
              nlinarith
            rw [hmod_eq]
            constructor
            · intro hlt; by_contra hge
              have : wLane * b ≤ wLane * ((i / wLane) % (4 * b)) := Nat.mul_le_mul_left wLane (by omega)
              omega
            · intro hlt
              have : wLane * (((i / wLane) % (4 * b)) + 1) ≤ wLane * b := Nat.mul_le_mul_left wLane (by omega)
              rw [Nat.mul_add, Nat.mul_one] at this; omega
          exact decide_eq_decide.mpr hiff
        · simp only [decide_eq_false hi, Bool.and_false]
          have hge : wLane * (2 * phi) ≤ i := by dsimp [wBin] at hi; linarith
          exact (Nat.testBit_lt_two_pow ((packW_lt hlt_m).trans_le (Nat.pow_le_pow_right (by decide) hge))).symm
      have hlo_v : (packW wLane (2 * phi) g_in) &&& mBin =
          packW wLane (2 * phi) (fun slot => if slot % (4 * b) < b then g_in slot else 0) := by
        rw [hmBin_pack]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
        have hlt_m : ∀ slot < 2 * phi, (if slot % (4 * b) < b then 2 ^ wLane - 1 else 0) < 2 ^ wLane := fun _ _ => by
          split_ifs; exact Nat.sub_lt (by positivity) (by decide); positivity
        have hlt_l : ∀ slot < 2 * phi, (if slot % (4 * b) < b then g_in slot else 0) < 2 ^ wLane := fun s hs => by
          split_ifs; exact hgin_lt s hs; positivity
        by_cases hslot : i / wLane < 2 * phi
        · have htb : ∀ (g : ℕ → ℕ), (∀ s < 2 * phi, g s < 2 ^ wLane) →
              (packW wLane (2 * phi) g).testBit i = (g (i / wLane)).testBit (i % wLane) := fun g hg => by
            rw [← packW_get (w := wLane) (L := 2 * phi) hslot hg, Nat.testBit_and, Nat.testBit_shiftRight,
              Nat.testBit_two_pow_sub_one, Nat.div_add_mod i wLane]; simp [Nat.mod_lt i hw0]
          rw [htb _ hgin_lt, htb _ hlt_m, htb _ hlt_l]
          by_cases hc : (i / wLane) % (4 * b) < b
          · simp [hc, Nat.testBit_two_pow_sub_one, Nat.mod_lt i hw0]
          · simp [hc]
        · have hge : wLane * (2 * phi) ≤ i := by
            have := Nat.div_add_mod i wLane; have := Nat.mul_le_mul_left wLane (show 2 * phi ≤ i / wLane by omega); omega
          rw [Nat.testBit_lt_two_pow ((packW_lt hgin_lt).trans_le (Nat.pow_le_pow_right (by decide) hge)),
            Nat.testBit_lt_two_pow ((packW_lt hlt_l).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]
      have hhi_v : (((packW wLane (2 * phi) g_in) >>> (wLane * b)) &&& mBinHi) <<< (2 * wLane * b) =
          packW wLane (2 * phi) (fun slot => if 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b then g_in (slot - b) else 0) := by
        have hlt_r : ∀ slot < 2 * phi, (if 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b then g_in (slot - b) else 0) < 2 ^ wLane := fun s hs => by
          split_ifs with h; exact hgin_lt (s - b) (by omega); positivity
        have hlt_m : ∀ slot < 2 * phi, (if slot % (4 * b) < b then 2 ^ wLane - 1 else 0) < 2 ^ wLane := fun _ _ => by
          split_ifs; exact Nat.sub_lt (by positivity) (by decide); positivity
        have hmHi_eq : mBinHi = mBin &&& (2 ^ (wBin - 2 * wLane * b) - 1) := by
          dsimp only [mBinHi, mBin]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          by_cases hk : k < wBin - 2 * wLane * b
          · have hkS : k < wBin := by omega
            simp [hk, hkS]
          · simp [hk]
        rw [hmHi_eq, hmBin_pack]; apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_shiftLeft]
        by_cases hge2 : 2 * wLane * b ≤ i
        · simp only [decide_eq_true hge2, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
          have hslot_sub : (i - 2 * wLane * b) / wLane = i / wLane - 2 * b := by
            have hmul : (2 * b) * wLane = 2 * wLane * b := by ring
            have hadd : i = (i - 2 * wLane * b) + (2 * b) * wLane := by rw [hmul]; omega
            have h1 := Nat.add_mul_div_right (i - 2 * wLane * b) (2 * b) hw0
            rw [← hadd] at h1; rw [h1, Nat.add_sub_cancel]
          by_cases hltS : i < wBin
          · have hltSub : i - 2 * wLane * b < wBin - 2 * wLane * b := by omega
            simp only [decide_eq_true hltSub, Bool.and_true]
            have hslot : i / wLane < 2 * phi := by dsimp [wBin] at hltS; exact Nat.div_lt_of_lt_mul (by linarith)
            have hsub_lt : (i - 2 * wLane * b) / wLane < 2 * phi := by omega
            have htb_m : (packW wLane (2 * phi) (fun slot => if slot % (4 * b) < b then 2 ^ wLane - 1 else 0)).testBit (i - 2 * wLane * b) =
                (if (i / wLane - 2 * b) % (4 * b) < b then 2 ^ wLane - 1 else 0).testBit (i % wLane) := by
              have hm : (i - 2 * wLane * b) % wLane = i % wLane := by
                have hmul : wLane * (2 * b) = 2 * wLane * b := by ring
                have : i = (i - 2 * wLane * b) + wLane * (2 * b) := by omega
                conv_rhs => rw [this]; rw [Nat.add_mul_mod_self_left]
              rw [← hslot_sub, ← hm]
              have hgm := packW_get (w := wLane) (L := 2 * phi) hsub_lt hlt_m
              conv_rhs => rw [← hgm]
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.div_add_mod (i - 2 * wLane * b) wLane]
              simp [Nat.mod_lt (i - 2 * wLane * b) hw0]
            have htb_r : (packW wLane (2 * phi) (fun slot => if 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b then g_in (slot - b) else 0)).testBit i =
                (if 2 * b ≤ (i / wLane) % (4 * b) ∧ (i / wLane) % (4 * b) < 3 * b then g_in (i / wLane - b) else 0).testBit (i % wLane) := by
              have hgr := packW_get (w := wLane) (L := 2 * phi) hslot hlt_r
              conv_rhs => rw [← hgr]
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.div_add_mod i wLane]
              simp [Nat.mod_lt i hw0]
            rw [htb_m, htb_r]
            have hcond : (i / wLane - 2 * b) % (4 * b) < b ↔ 2 * b ≤ (i / wLane) % (4 * b) ∧ (i / wLane) % (4 * b) < 3 * b := by
              have hge2b : 2 * b ≤ i / wLane := by
                have : wLane * (2 * b) ≤ i := by linarith
                exact Nat.le_div_iff_mul_le hw0 |>.mpr (by linarith)
              have h1 := Nat.div_add_mod (i / wLane) (4 * b)
              have h2 := Nat.mod_lt (i / wLane) (show 0 < 4 * b by omega)
              by_cases hc : 2 * b ≤ (i / wLane) % (4 * b)
              · have heq : i / wLane - 2 * b = 4 * b * ((i / wLane) / (4 * b)) + ((i / wLane) % (4 * b) - 2 * b) := by omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
              · have hqpos : 1 ≤ (i / wLane) / (4 * b) := by
                  by_contra h0
                  have hz : (i / wLane) / (4 * b) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
                  rw [hz, Nat.mul_zero, Nat.zero_add] at h1; clear * - h1 hge2b hc; omega
                have hstep : 4 * b * ((i / wLane) / (4 * b) - 1) + 4 * b = 4 * b * ((i / wLane) / (4 * b)) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel hqpos]
                have heq : i / wLane - 2 * b = 4 * b * ((i / wLane) / (4 * b) - 1) + ((i / wLane) % (4 * b) + 2 * b) := by omega
                rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
            by_cases hc : 2 * b ≤ (i / wLane) % (4 * b) ∧ (i / wLane) % (4 * b) < 3 * b
            · simp only [hc, and_self, ite_true, hcond.mpr hc, Nat.testBit_two_pow_sub_one,
                decide_eq_true (Nat.mod_lt i hw0), Bool.and_true]
              have hidx : wLane * b + (i - 2 * wLane * b) = wLane * (i / wLane - b) + i % wLane := by
                have hdm := Nat.div_add_mod i wLane
                have hge2b : 2 * b ≤ i / wLane := Nat.le_div_iff_mul_le hw0 |>.mpr (by linarith)
                have hmul : wLane * (i / wLane - b) = wLane * (i / wLane) - wLane * b := Nat.mul_sub _ _ _
                have hge_w : wLane * b ≤ wLane * (i / wLane) := Nat.mul_le_mul_left wLane (by omega)
                have h2w : 2 * wLane * b = wLane * b + wLane * b := by ring
                omega
              rw [hidx, ← packW_get (w := wLane) (L := 2 * phi) (show i / wLane - b < 2 * phi by omega) hgin_lt,
                Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
              simp [Nat.mod_lt i hw0]
            · have hc' : ¬ ((i / wLane - 2 * b) % (4 * b) < b) := fun h => hc (hcond.mp h)
              simp [hc, hc']
          · have hgeSub : ¬ (i - 2 * wLane * b < wBin - 2 * wLane * b) := by omega
            simp only [decide_eq_false hgeSub, Bool.and_false]
            have hge : wLane * (2 * phi) ≤ i := by dsimp [wBin] at hltS; linarith
            exact (Nat.testBit_lt_two_pow ((packW_lt hlt_r).trans_le (Nat.pow_le_pow_right (by decide) hge))).symm
        · simp only [decide_eq_false hge2, Bool.false_and]
          have hlt2b : i / wLane < 2 * b := Nat.div_lt_of_lt_mul (by linarith)
          by_cases hslot : i / wLane < 2 * phi
          · have hgr := packW_get (w := wLane) (L := 2 * phi) hslot hlt_r
            have htb_r : (packW wLane (2 * phi) (fun slot => if 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b then g_in (slot - b) else 0)).testBit i =
                (if 2 * b ≤ (i / wLane) % (4 * b) ∧ (i / wLane) % (4 * b) < 3 * b then g_in (i / wLane - b) else 0).testBit (i % wLane) := by
              conv_rhs => rw [← hgr]
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.div_add_mod i wLane]
              simp [Nat.mod_lt i hw0]
            rw [htb_r, Nat.mod_eq_of_lt (by omega : i / wLane < 4 * b)]
            simp [show ¬ (2 * b ≤ i / wLane) by omega]
          · have hge : wLane * (2 * phi) ≤ i := by
              have := Nat.div_add_mod i wLane; have := Nat.mul_le_mul_left wLane (show 2 * phi ≤ i / wLane by omega); omega
            exact (Nat.testBit_lt_two_pow ((packW_lt hlt_r).trans_le (Nat.pow_le_pow_right (by decide) hge))).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hv_pack, hout_pack, hlo_v, hhi_v, packW_add]
        unfold packW; refine Finset.sum_congr rfl fun slot _ => ?_
        congr 1; dsimp only [g_in, g_out]
        by_cases h1 : slot % (4 * b) < b
        · have h1' : slot % (4 * b) < 2 * b := by omega
          have h2 : ¬ (2 * b ≤ slot % (4 * b)) := by omega
          simp [h1, h1', h2]
        · by_cases h2 : 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b
          · have hsub4 : slot % (4 * b) - b < 4 * b := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt slot (by positivity))
            have hdiv_sub : (slot - b) / (4 * b) = slot / (4 * b) := by
              have := Nat.div_add_mod slot (4 * b)
              have heq : slot - b = 4 * b * (slot / (4 * b)) + (slot % (4 * b) - b) := by omega
              rw [heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsub4, Nat.add_zero]
            have hmod_sub : (slot - b) % (4 * b) = slot % (4 * b) - b := by
              have := Nat.div_add_mod slot (4 * b)
              have heq : slot - b = 4 * b * (slot / (4 * b)) + (slot % (4 * b) - b) := by omega
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub4]
            simp [h1, h2.1, h2.2, hdiv_sub, hmod_sub, show slot % (4 * b) - b < 2 * b by omega]
          · simp only [h1, h2, false_and, ite_false, Nat.add_zero]
            have hnot : ¬ (2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b ∧
                slot / (4 * b) * (2 * b) + (slot % (4 * b) - b) < phi) := fun h => h2 ⟨h.1, h.2.1⟩
            simp [hnot]
      · rw [hv_pack]
        have hleS : wLane * (2 * phi) ≤ S := by
          have : wLane * (2 * phi) = wBin := by dsimp [wBin]; ring
          omega
        exact (packW_lt hgin_lt).trans_le (Nat.pow_le_pow_right (by decide) hleS)
      · rw [hv_pack, hhi_v]
        have hlt_r : ∀ slot < 2 * phi, (if 2 * b ≤ slot % (4 * b) ∧ slot % (4 * b) < 3 * b then g_in (slot - b) else 0) < 2 ^ wLane := fun s hs => by
          split_ifs with h; exact hgin_lt (s - b) (by omega); positivity
        have hleS : wLane * (2 * phi) ≤ S := by
          have : wLane * (2 * phi) = wBin := by dsimp [wBin]; ring
          omega
        exact (packW_lt hlt_r).trans_le (Nat.pow_le_pow_right (by decide) hleS)
    unfold mkLaneSpreadGo; rw [hb_eq]; simp only [forceNat_eq]
    unfold spreadLanePre; simp only [forceNat_eq]
    have hmBin_lt : mBin < 2 ^ S := by
      dsimp only [mBin]; rw [Nat.and_two_pow_sub_one_eq_mod]
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [wBin]; exact hS))
    have hmBinHi_lt : mBinHi < 2 ^ S := by
      dsimp only [mBinHi]; rw [Nat.and_two_pow_sub_one_eq_mod]
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [wBin]; omega))
    have hcur_lt : ∀ t < 2 ^ D, (∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) < 2 ^ S :=
      fun t ht => (hstep_bin t ht).2.1
    have hcur_eq : cur = packW S (2 ^ D) (fun t => ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) := by
      dsimp only [cur]; rw [h2b]
    have hmBin_eq : Nat.land (repK (Nat.sub (Nat.sub d_phi 1) r) (allBits (Nat.mul wLane b)) (Nat.mul 4 (Nat.mul wLane b)))
        (allBits (Nat.mul (Nat.mul 2 wLane) phi)) = mBin := by
      change (repK (d_phi - 1 - r) (allBits (wLane * b)) (4 * (wLane * b)) &&& allBits wBin) = mBin
      rw [allBits_eq, allBits_eq, ← Nat.mul_assoc]
    have hmBinHi_eq : Nat.land (repK (Nat.sub (Nat.sub d_phi 1) r) (allBits (Nat.mul wLane b)) (Nat.mul 4 (Nat.mul wLane b)))
        (allBits (Nat.sub (Nat.mul (Nat.mul 2 wLane) phi) (Nat.mul 2 (Nat.mul wLane b)))) = mBinHi := by
      change (repK (d_phi - 1 - r) (allBits (wLane * b)) (4 * (wLane * b)) &&& allBits (wBin - 2 * (wLane * b))) = mBinHi
      rw [allBits_eq, allBits_eq, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hmAllLo_pack : repK D mBin S &&& (2 ^ (S * 2 ^ D) - 1) = packW S (2 ^ D) (fun _ => mBin) :=
      repK_and_allBits_eq_packW hS0 le_rfl hmBin_lt
    have hmAllHi_pack : repK D mBinHi S &&& (2 ^ (S * 2 ^ D) - 1) = packW S (2 ^ D) (fun _ => mBinHi) :=
      repK_and_allBits_eq_packW hS0 le_rfl hmBinHi_lt
    have hlo_all : (cur &&& repK D mBin S) =
        packW S (2 ^ D) (fun t => (∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) &&& mBin) := by
      rw [hcur_eq]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
      have hlt_l : ∀ t < 2 ^ D, ((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) &&& mBin) < 2 ^ S := fun _ _ => by
        apply lt_pow_two_of_testBit_eq_false; intro k hk
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hmBin_lt.trans_le (Nat.pow_le_pow_right (by decide) hk)), Bool.and_false]
      by_cases ht : i / S < 2 ^ D
      · have htbS : ∀ (g : ℕ → ℕ), (∀ t < 2 ^ D, g t < 2 ^ S) →
            (packW S (2 ^ D) g).testBit i = (g (i / S)).testBit (i % S) := fun g hg => by
          rw [← packW_get (w := S) (L := 2 ^ D) ht hg, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one, Nat.div_add_mod i S]; simp [Nat.mod_lt i hS0]
        have htb_m : (repK D mBin S).testBit i = mBin.testBit (i % S) := by
          have hi_lt : i < S * 2 ^ D := by have := Nat.div_add_mod i S; have := Nat.mod_lt i hS0; nlinarith
          have h1 : (repK D mBin S).testBit i = (repK D mBin S &&& (2 ^ (S * 2 ^ D) - 1)).testBit i := by
            rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi_lt, Bool.and_true]
          rw [h1, hmAllLo_pack, htbS _ (fun _ _ => hmBin_lt)]
        rw [htbS _ hcur_lt, htbS _ hlt_l, htb_m]; conv_rhs => rw [Nat.testBit_and]
      · have hge : S * 2 ^ D ≤ i := by
          have := Nat.div_add_mod i S; have := Nat.mul_le_mul_left S (show 2 ^ D ≤ i / S by omega); omega
        rw [Nat.testBit_lt_two_pow ((packW_lt hcur_lt).trans_le (Nat.pow_le_pow_right (by decide) hge)),
          Nat.testBit_lt_two_pow ((packW_lt hlt_l).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]
    have hhi0 : ((cur >>> (wLane * b)) &&& repK D mBinHi S) =
        packW S (2 ^ D) (fun t => ((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) >>> (wLane * b)) &&& mBinHi) := by
      rw [hcur_eq]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have hlt_rm : ∀ t < 2 ^ D, ((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) >>> (wLane * b)) &&& mBinHi < 2 ^ S := fun _ _ => by
        apply lt_pow_two_of_testBit_eq_false; intro k hk
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (hmBinHi_lt.trans_le (Nat.pow_le_pow_right (by decide) hk)), Bool.and_false]
      by_cases ht : i / S < 2 ^ D
      · have htbS : ∀ (g : ℕ → ℕ), (∀ t < 2 ^ D, g t < 2 ^ S) →
            (packW S (2 ^ D) g).testBit i = (g (i / S)).testBit (i % S) := fun g hg => by
          rw [← packW_get (w := S) (L := 2 ^ D) ht hg, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one, Nat.div_add_mod i S]; simp [Nat.mod_lt i hS0]
        have htb_m : (repK D mBinHi S).testBit i = mBinHi.testBit (i % S) := by
          have hi_lt : i < S * 2 ^ D := by have := Nat.div_add_mod i S; have := Nat.mod_lt i hS0; nlinarith
          have h1 : (repK D mBinHi S).testBit i = (repK D mBinHi S &&& (2 ^ (S * 2 ^ D) - 1)).testBit i := by
            rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi_lt, Bool.and_true]
          rw [h1, hmAllHi_pack, htbS _ (fun _ _ => hmBinHi_lt)]
        rw [htbS _ hlt_rm, htb_m]; conv_rhs => rw [Nat.testBit_and, Nat.testBit_shiftRight]
        by_cases hmbit : mBinHi.testBit (i % S) = true
        · simp only [hmbit, Bool.and_true]
          have hrem_lt : i % S < wBin - 2 * wLane * b := by
            dsimp only [mBinHi] at hmbit
            rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hmbit
            exact hmbit.2
          have hrem_sh : wLane * b + i % S < S := by
            have h2w : 2 * wLane * b = wLane * b + wLane * b := by ring
            have hwle : wBin ≤ S := hS
            omega
          have hidx : wLane * b + i = S * (i / S) + (wLane * b + i % S) := by have := Nat.div_add_mod i S; omega
          rw [hidx, ← packW_get (w := S) (L := 2 ^ D) ht hcur_lt, Nat.testBit_and, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one]
          simp [hrem_sh]
        · simp [hmbit]
      · have hge : S * 2 ^ D ≤ i := by
          have := Nat.div_add_mod i S; have := Nat.mul_le_mul_left S (show 2 ^ D ≤ i / S by omega); omega
        rw [Nat.testBit_lt_two_pow ((packW_lt hcur_lt).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow ((packW_lt hlt_rm).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]
    have hhi_all : (((cur >>> (wLane * b)) &&& repK D mBinHi S) <<< (2 * wLane * b)) =
        packW S (2 ^ D) (fun t => (((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) >>> (wLane * b)) &&& mBinHi) <<< (2 * wLane * b)) := by
      rw [hhi0, Nat.shiftLeft_eq]; unfold packW; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by dsimp only; rw [Nat.shiftLeft_eq]; ring
    rw [hmBin_eq, hmBinHi_eq]
    have hmul2 : Nat.mul 2 (Nat.mul wLane b) = 2 * wLane * b := by change 2 * (wLane * b) = _; ring
    change spreadLanePre (mkLaneSpreadGo wLane D S phi d_phi r)
      ((cur &&& repK D mBin S) + (((cur >>> (wLane * b)) &&& repK D mBinHi S) <<< (Nat.mul 2 (Nat.mul wLane b)))) = _
    rw [hmul2, hlo_all, hhi_all, packW_add]
    have hpack_eq : packW S (2 ^ D) (fun t =>
        ((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) &&& mBin) +
        ((((∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / (2 * b)) * (2 * b)) + wLane * (j % (2 * b)))) >>> (wLane * b)) &&& mBinHi) <<< (2 * wLane * b))) =
        packW S (2 ^ D) (fun t => ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / b) * b) + wLane * (j % b))) := by
      unfold packW; refine Finset.sum_congr rfl fun t ht => ?_
      congr 1; exact (hstep_bin t (Finset.mem_range.mp ht)).1
    rw [hpack_eq]
    exact ih (by omega)

theorem spreadLanePre_eq {wLane D S phi d_phi : ℕ} {f : ℕ → ℕ → ℕ}
    (hw0 : 0 < wLane) (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi) (hS : 2 * wLane * phi ≤ S)
    (hf : ∀ t < 2 ^ D, ∀ j < phi, f t j < 2 ^ wLane) :
    spreadLanePre (mkLaneSpread wLane D S phi d_phi) (packW S (2 ^ D) (fun t => packW wLane phi (f t))) =
      packW S (2 ^ D) (fun t => packW (2 * wLane) phi (f t)) := by
  unfold mkLaneSpread
  have heq : packW S (2 ^ D) (fun t => packW wLane phi (f t)) =
      packW S (2 ^ D) (fun t =>
        ∑ j ∈ Finset.range phi, f t j * 2 ^ ((2 * wLane) * ((j / 2 ^ d_phi) * 2 ^ d_phi) + wLane * (j % 2 ^ d_phi))) := by
    unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < 2 ^ d_phi := lt_of_lt_of_le (Finset.mem_range.mp hj) hphi
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; simp [pow_mul]
  rw [heq]
  exact spreadLanePre_mkGo_eq wLane D S phi d_phi hw0 hphi0 hphi hS hf d_phi le_rfl


theorem foldl_add_le_mul {α : Type} (l : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun s x => s + f x) 0 ≤ l.length * B := by
  rw [foldl_add_eq_sum_map, Nat.zero_add]
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

theorem spreadList_eq {w S D : ℕ} {f : ℕ → ℕ} (hw : 0 < w) (hS : w ≤ S)
    (hf : ∀ i < 2 ^ D, f i < 2 ^ w) :
    spreadList (mkSpreadList w S D D) (packW w (2 ^ D) f) = packW S (2 ^ D) f :=
  spreadList_packW hw hS le_rfl hf



/-! ### Part 4C: General `GrpDesc` RCM Builder (`RcmCtx`, `buildRcmTile512`, `buildRcmRange`) -/

structure RcmCtx where
  G : GrpDesc
  rl : ℕ
  dLane : ℕ
  kMain : ℕ
  remCnt : ℕ
  nRep : ℕ
  d_M : ℕ
  sMin : ℕ
  sCap : ℕ
  dlog : List (ℕ × ℕ)
  dlogBits : List (ℕ × ℕ)
  M_L : ℕ
  M_H : ℕ
  stepL : ℕ
  stepH : ℕ
  pad256 : ℕ
  mask64 : ℕ
  ones320 : ℕ
  comb : ℕ
  comb1 : ℕ
  modP : ℕ
  maskLaneRaw : ℕ
  binSpread : List (ℕ × ℕ × ℕ)
  laneSpread : List (ℕ × ℕ × ℕ)

noncomputable def mkRcmCtx (G : GrpDesc) (rl dLane kMain remCnt nRep d_M sMin sCap : ℕ) (dlog : List (ℕ × ℕ)) : RcmCtx :=
  let M := grpM G
  let P := Nat.mul 2 G.q
  let wBin := Nat.mul dLane P
  let S := Nat.mul 32 M
  let sp := stepPair rl
  let t := mkTile320 sp.1 sp.2
  let M_L := t.1
  let M_H := t.2.1
  let stepL := t.2.2.1
  let stepH := t.2.2.2
  let pad256 := repK 9 (allBits 256) 320
  let mask64 := repK 9 (allBits 64) 320
  let ones320 := repK 9 1 320
  let comb := repK nRep (packW dLane kMain (fun _ => 1)) P
  let comb1 := repK nRep 1 P
  let modP := Nat.sub (Nat.shiftLeft 1 P) 1
  let maskLaneRaw := repK 9 (Nat.sub (Nat.shiftLeft 1 dLane) 1) wBin
  let dlogBits := dlog.map fun p => (rcmBitPos dLane kMain p.1, Nat.mul 8 (grpKIdx G p.2))
  let binSpread := mkSpreadList wBin S 9 9
  let laneSpread := mkLaneSpread 8 9 S M d_M
  { G, rl, dLane, kMain, remCnt, nRep, d_M, sMin, sCap, dlog, dlogBits,
    M_L, M_H, stepL, stepH, pad256, mask64, ones320,
    comb, comb1, modP, maskLaneRaw, binSpread, laneSpread }

noncomputable def buildRcmTile512 (ctx : RcmCtx) (rough57 ePrev cL cH : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let P := Nat.mul 2 ctx.G.q
  let wPass := Nat.mul ctx.dLane ctx.kMain
  let wBin := Nat.mul ctx.dLane P
  let maxLen := Nat.mul (Nat.sub (Nat.shiftLeft 1 ctx.dLane) 2) P
  match evalTile320 ctx.M_L ctx.M_H ctx.pad256 ctx.mask64 ctx.ones320 cL cH with
  | none => none
  | some B =>
    forceNat (Nat.shiftRight B (Nat.mul 320 511)) fun eEnd =>
    forceNat (Nat.max ctx.sMin (minRaw (slotOfRaw ePrev) ctx.sCap)) fun sStart =>
    forceNat (Nat.max ctx.sMin (minRaw (slotOfRaw eEnd) ctx.sCap)) fun sEnd =>
    if Nat.ble sStart sEnd then
      forceNat (Nat.land (Nat.shiftRight rough57 sStart) (allBitsRaw (Nat.sub sEnd sStart))) fun bits =>
      match fTreeRcmP P maxLen ctx.dLane ctx.remCnt wPass wBin ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap 9 B sStart bits with
      | none => none
      | some Btree =>
        forceNat (remapCompactGo ctx.maskLaneRaw ctx.dlogBits Btree 0) fun B8 =>
        forceNat (spreadList ctx.binSpread B8) fun B8S =>
        forceNat (spreadLanePre ctx.laneSpread B8S) fun B16 =>
        forceNat (mulLo128 cL ctx.stepL) fun cL' =>
        forceNat (mulHi128 cH ctx.stepH) fun cH' =>
          some (B16, eEnd, cL', cH')
    else none

noncomputable def buildRcmRange (ctx : RcmCtx) (rough57 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, ePrev, cL, cH => some (0, ePrev, cL, cH)
  | 1, _, ePrev, cL, cH => buildRcmTile512 ctx rough57 ePrev cL cH
  | n + 2, fuel, ePrev, cL, cH =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let m := Nat.div (n + 2) 2
      let r := Nat.sub (n + 2) m
      let S := Nat.mul 32 (grpM ctx.G)
      match buildRcmRange ctx rough57 m fuel' ePrev cL cH with
      | none => none
      | some (accL, eMid, cLm, cHm) =>
        match buildRcmRange ctx rough57 r fuel' eMid cLm cHm with
        | none => none
        | some (accR, eEnd, cLe, cHe) =>
          forceNat (Nat.add accL (Nat.shiftLeft accR (Nat.mul S (Nat.mul 512 m)))) fun res =>
            some (res, eEnd, cLe, cHe)

theorem buildRcmTile512_sound {G : GrpDesc} {rl dLane kMain remCnt nRep d_M sMin sCap : ℕ}
    {dlog : List (ℕ × ℕ)} {rough57 bStart ePrev cL cH out eEnd cL' cH' : ℕ}
    (hrl : rl ≤ 18)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ rl * cap255Of G.q)
    (hd2 : 6 ≤ dLane) (hd7 : dLane ≤ 7) (hkMain : 0 < kMain)
    (hrem : dLane * kMain + remCnt = 2 * G.q)
    (hrep : (2 ^ dLane - 2) * (2 * G.q) + 2 * G.q ≤ 2 * G.q * 2 ^ nRep)
    (hdM : grpM G ≤ 2 ^ d_M)
    (h8w : 8 * grpM G ≤ dLane * (2 * G.q))
    (hwBin_le : dLane * (2 * G.q) ≤ 32 * grpM G)
    (hsm : sMin ≤ sCap) (hsCap : sCap ≤ 57 * blockLen)
    (hstepH : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 < 2 ^ 130)
    (hv : validDlog G dlog = true)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hePrev_a : ((ePrev - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)))
    (hePrev_b : Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (ePrev : ℝ))
    (hcL : (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)))
    (hcH : Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (hcle : cL ≤ cH)
    (hok : buildRcmTile512 (mkRcmCtx G rl dLane kMain remCnt nRep d_M sMin sCap dlog)
      rough57 ePrev cL cH = some (out, eEnd, cL', cH')) :
    out = packW (32 * grpM G) 512 (fun k =>
      packW 16 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k)) ∧
    ((eEnd - 1 : ℕ) : ℝ) < Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (eEnd : ℝ) ∧
    (cL' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
    cL' ≤ cH' := by
  obtain ⟨hG, _, hp_ok, _, _, _, _⟩ := validDlog_facts hv
  set ctx := mkRcmCtx G rl dLane kMain remCnt nRep d_M sMin sCap dlog
  set R := 2 ^ rl
  set M := grpM G
  set P := 2 * G.q
  set wBin := dLane * P
  set S := 32 * M
  have hR0 : 0 < R := by positivity
  have hq0 : 0 < G.q := by have := hG.1; omega
  have hM0 : 0 < M := grpM_pos hG
  have hdk : dLane * kMain ≤ 2 * G.q := by omega
  obtain ⟨mL, mH, hmL_eq, hmH_eq, hm_ok, hsL_b, hsH_b⟩ := mkTile320_spec hrl
  have hst_le : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 ≤ (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 := by
    have hleR : ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤
        ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := le_trans hsL_b hsH_b
    have hleR' : ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 : ℝ) ≤
        ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 : ℝ) :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ))).mp hleR
    exact_mod_cast hleR'
  unfold buildRcmTile512 at hok
  have hctx_ML : ctx.M_L = packW 320 512 mL := by dsimp [ctx, mkRcmCtx]; exact hmL_eq
  have hctx_MH : ctx.M_H = packW 320 512 mH := by dsimp [ctx, mkRcmCtx]; exact hmH_eq
  cases heval : evalTile320 ctx.M_L ctx.M_H ctx.pad256 ctx.mask64 ctx.ones320 cL cH with
  | none => rw [heval] at hok; cases hok
  | some B =>
    rw [heval] at hok; dsimp only at hok
    have heval' : evalTile320 (packW 320 512 mL) (packW 320 512 mH)
        (repK 9 (allBits 256) 320) (repK 9 (allBits 64) 320) (repK 9 1 320) cL cH = some B := by
      rw [← hctx_ML, ← hctx_MH]
      simpa only [ctx, mkRcmCtx, allBitsRaw_eq] using heval
    obtain ⟨E, hB_eq, hE_ok⟩ := evalTile320_sound hstepH hm_ok hcL hcH hcle heval'
    have hE64 : ∀ k < 512, E k < 2 ^ 64 := fun k hk => (hE_ok k hk).1
    have hE320 : ∀ k < 512, E k < 2 ^ 320 := fun k hk =>
      (hE64 k hk).trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))
    have hE_mono : ∀ i j, i ≤ j → j < 512 → E i ≤ E j := fun i j hij hj => by
      have ha := (hE_ok i (by omega)).2.1
      have hb := (hE_ok j hj).2.2
      have hexp : Real.exp (((bStart + 1 + i : ℕ) : ℝ) / (R : ℝ)) ≤
          Real.exp (((bStart + 1 + j : ℕ) : ℝ) / (R : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show bStart + 1 + i ≤ bStart + 1 + j by omega)) (by positivity))
      have hltN : E i - 1 < E j := by exact_mod_cast (lt_trans (lt_of_lt_of_le ha hexp) hb)
      omega
    have hePrev_le_E0 : ePrev ≤ E 0 := by
      have ha := hePrev_a
      have hb := (hE_ok 0 (by decide)).2.2
      have hexp : Real.exp ((bStart : ℝ) / (R : ℝ)) ≤ Real.exp (((bStart + 1 + 0 : ℕ) : ℝ) / (R : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show bStart ≤ bStart + 1 + 0 by omega)) (by positivity))
      have hltN : ePrev - 1 < E 0 := by exact_mod_cast (lt_trans (lt_of_lt_of_le ha hexp) hb)
      omega
    have heEnd_eq : Nat.shiftRight B (Nat.mul 320 511) = E 511 := by
      rw [hB_eq]; change packW 320 512 E >>> (320 * 511) = E 511
      have hlt_top : packW 320 512 E < 2 ^ (320 * 511 + 320) := packW_lt hE320
      have hsr_lt : packW 320 512 E >>> (320 * 511) < 2 ^ 320 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hlt_top
      rw [← Nat.mod_eq_of_lt hsr_lt, ← Nat.and_two_pow_sub_one_eq_mod]
      exact packW_get (w := 320) (L := 512) (by decide) hE320
    simp only [forceNat_eq, heEnd_eq, slotOfRaw_eq, minRaw_eq] at hok
    set clamp : ℕ → ℕ := fun e => max sMin (min (slotOf e) sCap)
    set sStart := clamp ePrev
    set sEnd := clamp (E 511)
    have hclamp1 : ctx.sMin.max (min (slotOf ePrev) ctx.sCap) = sStart := rfl
    have hclamp2 : ctx.sMin.max (min (slotOf (E 511)) ctx.sCap) = sEnd := rfl
    rw [hclamp1, hclamp2] at hok
    cases hble : Nat.ble sStart sEnd with
    | false => rw [hble] at hok; cases hok
    | true =>
      rw [hble] at hok; simp only [ite_true, forceNat_eq] at hok
      have hle_se : sStart ≤ sEnd := Nat.ble_eq.mp hble
      set bits := Nat.land (Nat.shiftRight rough57 sStart) (allBitsRaw (sEnd - sStart))
      have hbits_eq : (rough57.shiftRight sStart).land (allBitsRaw (sEnd.sub sStart)) = bits := rfl
      rw [hbits_eq] at hok
      cases hft : fTreeRcmP P ((2 ^ dLane - 2) * P) dLane remCnt (dLane * kMain) wBin
          ctx.comb ctx.comb1 ctx.modP sMin sCap 9 B sStart bits with
      | none =>
        have hft' : fTreeRcmP (Nat.mul 2 ctx.G.q) (Nat.mul (Nat.sub (Nat.shiftLeft 1 ctx.dLane) 2) (Nat.mul 2 ctx.G.q))
            ctx.dLane ctx.remCnt (Nat.mul ctx.dLane ctx.kMain) (Nat.mul ctx.dLane (Nat.mul 2 ctx.G.q))
            ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap 9 B sStart bits = none := by
          simpa [ctx, mkRcmCtx, P, wBin, Nat.shiftLeft_eq] using hft
        rw [hft'] at hok; cases hok
      | some Btree =>
        have hft' : fTreeRcmP (Nat.mul 2 ctx.G.q) (Nat.mul (Nat.sub (Nat.shiftLeft 1 ctx.dLane) 2) (Nat.mul 2 ctx.G.q))
            ctx.dLane ctx.remCnt (Nat.mul ctx.dLane ctx.kMain) (Nat.mul ctx.dLane (Nat.mul 2 ctx.G.q))
            ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap 9 B sStart bits = some Btree := by
          simpa [ctx, mkRcmCtx, P, wBin, Nat.shiftLeft_eq] using hft
        rw [hft'] at hok; simp only [forceNat_eq, Option.some.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
        have hle_0 : sStart ≤ clamp (E 0) := by dsimp only [sStart, clamp]; have := slotOf_mono hePrev_le_E0; omega
        have hbits_lt : bits < 2 ^ (clamp (E (0 + 2 ^ 9 - 1)) - sStart) := by
          dsimp only [bits, sEnd]; rw [allBitsRaw_eq]; exact subF_lt
        have hbits_tb : ∀ i < clamp (E (0 + 2 ^ 9 - 1)) - sStart,
            bits.testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac := fun i hi => by
          have hi' : i < clamp (E 511) - sStart := hi
          dsimp only [bits, sEnd]
          change ((rough57 >>> sStart) &&& allBits (clamp (E 511) - sStart)).testBit i = true ↔ _
          rw [allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi', Bool.and_true, Nat.testBit_shiftRight]
          have hsEnd_le : clamp (E 511) ≤ sCap := by dsimp [clamp]; omega
          exact hrough (sStart + i) (by omega)
        have hmodP : ctx.modP = 2 ^ P - 1 := by
          dsimp [ctx, mkRcmCtx, P]; change (1 <<< (2 * G.q)) - 1 = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hcomb_eq : ctx.comb = repK nRep (packW dLane kMain (fun _ => 1)) P := rfl
        have hcomb1_eq : ctx.comb1 = repK nRep 1 P := rfl
        have hBtree_pair := fTreeRcmP_sound (E := E) (nRep := nRep) hq0 (by omega) hkMain hrem hrep hE64 hE_mono
          9 0 sStart bits Btree (by decide) hle_0 hbits_lt hbits_tb
          (by rw [← hcomb_eq, ← hcomb1_eq, ← hmodP]; simp only [Nat.zero_add]; rw [show (2 ^ 9 : ℕ) = 512 by decide, ← hB_eq]; exact hft)
        obtain ⟨hBtree, hBcnt⟩ := hBtree_pair
        let cnt : ℕ → ℕ → ℕ := fun k r =>
          binSlotModCount (if k = 0 then sStart else clamp (E (k - 1))) (clamp (E k)) G.q r
        have hBtree_cnt : Btree = packW wBin 512 (fun k => packW dLane P (fun slot => cnt k (rcmInv dLane kMain slot))) := by
          simpa [cnt] using hBtree
        have hcnt_lt1 : ∀ k < 512, ∀ r < 2 * G.q, cnt k r < 2 ^ dLane - 1 := fun k hk r hr => by simpa [cnt] using hBcnt k hk r hr
        have hcnt_lt : ∀ k < 512, ∀ r < 2 * G.q, cnt k r < 2 ^ dLane := fun k hk r hr => by have := hcnt_lt1 k hk r hr; omega
        have hfilt_eq : ∀ k < M, dlog.filter (fun p => grpKIdx G p.2 == k) =
            if grpIsCanon G k then dlog.filter (fun p => p.2 == grpJOfK G k) else [] := by
          intro k _
          by_cases hc : grpIsCanon G k = true
          · rw [if_pos hc]
            obtain ⟨hk_eq, hj_lt⟩ := grpKIdx_grpJOfK hG hc
            have hsub : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 < G.phi) →
                l.filter (fun p => grpKIdx G p.2 == k) = l.filter (fun p => p.2 == grpJOfK G k) := by
              intro l; induction l with
              | nil => intros; rfl
              | cons p rest ihl =>
                intro hp
                have hp0 := hp p List.mem_cons_self
                have hrest := ihl fun x hx => hp x (List.mem_cons_of_mem _ hx)
                simp only [List.filter_cons]
                by_cases he : p.2 = grpJOfK G k
                · have hk' : grpKIdx G p.2 = k := by rw [he, hk_eq]
                  simp [he, hk_eq, hrest]
                · have hkne : grpKIdx G p.2 ≠ k := fun h => he (grpKIdx_inj hG hp0 hj_lt (h.trans hk_eq.symm))
                  simp [beq_false_of_ne he, beq_false_of_ne hkne, hrest]
            exact hsub dlog (fun p hp => (hp_ok p hp).2.1)
          · rw [if_neg hc]
            have hsub : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.2 < G.phi) →
                l.filter (fun p => grpKIdx G p.2 == k) = [] := by
              intro l; induction l with
              | nil => intros; rfl
              | cons p rest ihl =>
                intro hp
                have hp0 := hp p List.mem_cons_self
                have hkne : grpKIdx G p.2 ≠ k := fun h => hc (h ▸ grpIsCanon_grpKIdx hG hp0)
                simp [List.filter_cons, beq_false_of_ne hkne, ihl fun x hx => hp x (List.mem_cons_of_mem _ hx)]
            exact hsub dlog (fun p hp => (hp_ok p hp).2.1)
        have hcnt_eq_bin : ∀ t < 512, ∀ k < M,
            (dlog.filter (fun p => grpKIdx G p.2 == k)).foldl (fun s p => s + cnt t p.1) 0 =
              liftGrp G (binRoughCountRange sMin sCap R bStart G) t k := fun t ht k hk => by
          rw [hfilt_eq k hk]; unfold liftGrp
          by_cases hc : grpIsCanon G k = true
          · rw [if_pos hc, if_pos hc]
            obtain ⟨_, hj_lt⟩ := grpKIdx_grpJOfK hG hc
            have hb1 := (hE_ok t ht).2
            by_cases ht0 : t = 0
            · subst ht0; dsimp only [cnt]; simp only [ite_true, sStart, clamp]
              exact dlog_foldl_eq_binRoughCountRange (sMin := sMin) (sMax := sCap) (R := R) (b0 := bStart)
                hR0 hsm hv hj_lt (by simpa only [Nat.add_zero] using hePrev_a) (by simpa only [Nat.add_zero] using hePrev_b)
                (by simpa only [Nat.add_zero] using hb1.1) (by simpa only [Nat.add_zero] using hb1.2)
            · dsimp only [cnt]; simp only [ht0, ite_false, clamp]
              have hb0 := (hE_ok (t - 1) (by omega)).2
              exact dlog_foldl_eq_binRoughCountRange (sMin := sMin) (sMax := sCap) (R := R) (b0 := bStart)
                hR0 hsm hv hj_lt
                (by simpa only [show bStart + 1 + (t - 1) = bStart + t by omega] using hb0.1)
                (by simpa only [show bStart + 1 + (t - 1) = bStart + t by omega] using hb0.2)
                (by simpa only [show bStart + 1 + t = bStart + t + 1 by omega] using hb1.1)
                (by simpa only [show bStart + 1 + t = bStart + t + 1 by omega] using hb1.2)
          · rw [if_neg hc, if_neg hc]; rfl
        have hfold_lt8 : ∀ t < 512, ∀ k < M,
            0 + (dlog.filter (fun p => grpKIdx G p.2 == k)).foldl (fun s p => s + cnt t p.1) 0 < 2 ^ 8 := fun t ht k hk => by
          rw [Nat.zero_add, hcnt_eq_bin t ht k hk]; unfold liftGrp
          split_ifs with hc
          · unfold binRoughCountRange
            have hinj6 : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
            set S_u := (Finset.Ico sMin sCap).image (val6 0)
            have hle_img : ((Finset.Ico sMin sCap).filter fun m =>
                cutoff < (val6 0 m).minFac ∧ logBin R (val6 0 m) = bStart + t ∧ val6 0 m % G.q = grpRes G (grpJOfK G k)).card ≤
                (S_u.filter fun u => logBin R u = bStart + t ∧ u % G.q = grpRes G (grpJOfK G k)).card := by
              rw [← Finset.card_image_of_injective _ hinj6]
              apply Finset.card_le_card; intro u hu
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
              obtain ⟨hmI, _, hlb, hmq⟩ := Finset.mem_filter.mp hm
              exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, hmI, rfl⟩, hlb, hmq⟩
            have hU_pos : ∀ u ∈ S_u, 1 ≤ u := fun u hu => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; unfold val6; omega
            have hle255 := bin_card_bound_val6_255 (R := R) (q := G.q) (M := 179306496) (S := S_u)
              hR0 (by omega)
              (fun u hu => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact val6_mod6 s) hU_pos
              (fun u hu => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu; have := (Finset.mem_Ico.mp hs).2; unfold blockLen at hsCap; unfold val6; omega)
              (validBinFn64_logBin hU_pos).to32 hK255 (bStart + t) (grpRes G (grpJOfK G k))
            omega
          · decide
        have hrem_eq : remapCompactGo ctx.maskLaneRaw ctx.dlogBits Btree 0 =
            packW wBin 512 (fun t => packW 8 M (liftGrp G (binRoughCountRange sMin sCap R bStart G) t)) := by
          have hmask : ctx.maskLaneRaw = repK 9 (2 ^ dLane - 1) wBin := by
            dsimp [ctx, mkRcmCtx, wBin, P]; change repK 9 ((1 <<< dLane) - 1) (dLane * (2 * G.q)) = _
            rw [Nat.shiftLeft_eq, Nat.one_mul]
          have hzero : (0 : ℕ) = packW wBin 512 (fun _ => packW 8 M (fun _ => 0)) := by simp [packW]
          rw [hmask, hBtree_cnt, hzero]
          have hrc := remapCompactGo_eq hG (by omega) hkMain hdk le_rfl h8w hcnt_lt dlog (fun _ _ => 0)
            (fun p hp => ⟨(hp_ok p hp).1, (hp_ok p hp).2.1⟩) hfold_lt8
          have hdlog_eq : ctx.dlogBits = dlog.map (fun p => (rcmBitPos dLane kMain p.1, 8 * grpKIdx G p.2)) := rfl
          rw [hdlog_eq]; change remapCompactGo (repK 9 (2 ^ dLane - 1) (dLane * (2 * G.q))) _
            (packW (dLane * (2 * G.q)) 512 fun k => packW dLane (2 * G.q) fun slot => cnt k (rcmInv dLane kMain slot))
            (packW (dLane * (2 * G.q)) 512 fun _ => packW 8 M fun _ => 0) = _
          rw [hrc]
          unfold packW; refine Finset.sum_congr rfl fun t ht => ?_
          congr 1; refine Finset.sum_congr rfl fun k hk => ?_
          congr 1; dsimp only; rw [Nat.zero_add]; exact hcnt_eq_bin t (Finset.mem_range.mp ht) k (Finset.mem_range.mp hk)
        have hbin_lt8 : ∀ t < 512, ∀ k < M, liftGrp G (binRoughCountRange sMin sCap R bStart G) t k < 2 ^ 8 := fun t ht k hk => by
          rw [← hcnt_eq_bin t ht k hk]; have := hfold_lt8 t ht k hk; omega
        have hsp_eq : spreadList ctx.binSpread (remapCompactGo ctx.maskLaneRaw ctx.dlogBits Btree 0) =
            packW S 512 (fun t => packW 8 M (liftGrp G (binRoughCountRange sMin sCap R bStart G) t)) := by
          rw [hrem_eq]
          have hlt_wBin : ∀ t < 512, packW 8 M (liftGrp G (binRoughCountRange sMin sCap R bStart G) t) < 2 ^ wBin := fun t ht =>
            (packW_lt (hbin_lt8 t ht)).trans_le (Nat.pow_le_pow_right (by decide) h8w)
          exact spreadList_eq (w := wBin) (S := S) (D := 9) (by dsimp [wBin, P]; positivity) hwBin_le hlt_wBin
        have hlane_eq : spreadLanePre ctx.laneSpread (spreadList ctx.binSpread (remapCompactGo ctx.maskLaneRaw ctx.dlogBits Btree 0)) =
            packW S 512 (fun t => packW 16 M (liftGrp G (binRoughCountRange sMin sCap R bStart G) t)) := by
          rw [hsp_eq]
          exact spreadLanePre_eq (wLane := 8) (D := 9) (S := S) (phi := M) (d_phi := d_M)
            (by decide) hM0 hdM (by dsimp [S]; omega) hbin_lt8
        have hexp513 : ((bStart + 1 : ℕ) : ℝ) / (R : ℝ) + (512 : ℝ) / (R : ℝ) =
            ((bStart + 513 : ℕ) : ℝ) / (R : ℝ) := by
          rw [← add_div]; push_cast; ring_nf
        refine ⟨hlane_eq, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [show bStart + 1 + 511 = bStart + 512 by omega] using (hE_ok 511 (by decide)).2.1
        · simpa only [show bStart + 1 + 511 = bStart + 512 by omega] using (hE_ok 511 (by decide)).2.2
        · have h := mulLo128_lt (le_of_lt hcL) hsL_b (Or.inl hcL); rwa [hexp513] at h
        · have h := mulHi128_gt (le_of_lt hcH) hsH_b (Or.inl hcH); rwa [hexp513] at h
        · unfold mulLo128 mulHi128
          have h1 : cL * ctx.stepL ≤ cH * ctx.stepH := Nat.mul_le_mul hcle hst_le
          change (cL * ctx.stepL) >>> 128 ≤ (cH * ctx.stepH + (scale128 - 1)) >>> 128
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)

theorem buildRcmRange_sound {G : GrpDesc} {rl dLane kMain remCnt nRep d_M sMin sCap : ℕ}
    {dlog : List (ℕ × ℕ)} {rough57 : ℕ}
    (hrl : rl ≤ 18)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ rl * cap255Of G.q)
    (hd2 : 6 ≤ dLane) (hd7 : dLane ≤ 7) (hkMain : 0 < kMain)
    (hrem : dLane * kMain + remCnt = 2 * G.q)
    (hrep : (2 ^ dLane - 2) * (2 * G.q) + 2 * G.q ≤ 2 * G.q * 2 ^ nRep)
    (hdM : grpM G ≤ 2 ^ d_M)
    (h8w : 8 * grpM G ≤ dLane * (2 * G.q))
    (hwBin_le : dLane * (2 * G.q) ≤ 32 * grpM G)
    (hsm : sMin ≤ sCap) (hsCap : sCap ≤ 57 * blockLen)
    (hstepH : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 < 2 ^ 130)
    (hv : validDlog G dlog = true)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac) :
    let ctx := mkRcmCtx G rl dLane kMain remCnt nRep d_M sMin sCap dlog
    ∀ (fuel n bStart ePrev cL cH out eEnd cL' cH' : ℕ),
      ((ePrev - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) →
      Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (ePrev : ℝ) →
      (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) →
      Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) →
      cL ≤ cH →
      buildRcmRange ctx rough57 n fuel ePrev cL cH = some (out, eEnd, cL', cH') →
      out = packW (32 * grpM G) (512 * n) (fun k =>
        packW 16 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k)) ∧
      ((eEnd - 1 : ℕ) : ℝ) < Real.exp (((bStart + 512 * n : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp (((bStart + 512 * n : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (eEnd : ℝ) ∧
      (cL' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 512 * n + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp (((bStart + 512 * n + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
      cL' ≤ cH' := by
  intro ctx fuel
  induction fuel with
  | zero =>
    intro n bStart ePrev cL cH out eEnd cL' cH' heA heB hcL hcH hcle hok
    match n with
    | 0 =>
      unfold buildRcmRange at hok; injection hok with hok; cases hok
      exact ⟨by simp [packW], by simpa using heA, by simpa using heB, by simpa using hcL, by simpa using hcH, hcle⟩
    | 1 =>
      unfold buildRcmRange at hok
      have h := buildRcmTile512_sound hrl hK255 hd2 hd7 hkMain hrem hrep hdM h8w hwBin_le hsm hsCap hstepH hv hrough heA heB hcL hcH hcle hok
      simpa only [Nat.mul_one] using h
    | n + 2 => unfold buildRcmRange at hok; cases hok
  | succ fuel' ih =>
    intro n bStart ePrev cL cH out eEnd cL' cH' heA heB hcL hcH hcle hok
    match n with
    | 0 =>
      unfold buildRcmRange at hok; injection hok with hok; cases hok
      exact ⟨by simp [packW], by simpa using heA, by simpa using heB, by simpa using hcL, by simpa using hcH, hcle⟩
    | 1 =>
      unfold buildRcmRange at hok
      have h := buildRcmTile512_sound hrl hK255 hd2 hd7 hkMain hrem hrep hdM h8w hwBin_le hsm hsCap hstepH hv hrough heA heB hcL hcH hcle hok
      simpa only [Nat.mul_one] using h
    | n + 2 =>
      unfold buildRcmRange at hok; dsimp only at hok
      set m := (n + 2) / 2
      set r := (n + 2) - m
      have hm_eq : (n + 2).div 2 = m := rfl
      have hr_eq : (n + 2).sub m = r := rfl
      rw [hm_eq, hr_eq] at hok
      cases hL : buildRcmRange ctx rough57 m fuel' ePrev cL cH with
      | none => rw [hL] at hok; cases hok
      | some qL =>
        rcases qL with ⟨accL, eMid, cLm, cHm⟩
        rw [hL] at hok; dsimp only at hok
        cases hR : buildRcmRange ctx rough57 r fuel' eMid cLm cHm with
        | none => rw [hR] at hok; cases hok
        | some qR =>
          rcases qR with ⟨accR, eE, cLe, cHe⟩
          rw [hR] at hok; simp only [forceNat_eq, Option.some.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
          obtain ⟨haccL, heMA, heMB, hcLm, hcHm, hcm_le⟩ := ih m bStart ePrev cL cH accL eMid cLm cHm heA heB hcL hcH hcle hL
          obtain ⟨haccR, heEA, heEB, hcLe, hcHe, hce_le⟩ := ih r (bStart + 512 * m) eMid cLm cHm accR eE cLe cHe heMA heMB hcLm hcHm hcm_le hR
          have hmr : m + r = n + 2 := by dsimp [m, r]; omega
          have h512 : 512 * m + 512 * r = 512 * (n + 2) := by omega
          refine ⟨?_,
            by simpa [Nat.add_assoc, h512] using heEA,
            by simpa [Nat.add_assoc, h512] using heEB,
            by simpa [Nat.add_assoc, h512] using hcLe,
            by simpa [Nat.add_assoc, h512] using hcHe, hce_le⟩
          change accL + (accR <<< (32 * grpM G * (512 * m))) = _
          rw [haccL, haccR, packW_append, h512]
          unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
          congr 1; dsimp only
          by_cases hkm : k < 512 * m
          · simp [hkm]
          · simp only [hkm, ite_false]
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1; unfold liftGrp
            split_ifs
            · unfold binRoughCountRange; congr 1; ext s
              simp only [Finset.mem_filter, Finset.mem_Ico]
              rw [show bStart + 512 * m + (k - 512 * m) = bStart + k by omega]
            · rfl
structure Exp16to32Ctx where
  S16 : ℕ
  S32 : ℕ
  binSpread : List (ℕ × ℕ × ℕ)
  sp1632 : List (ℕ × ℕ × ℕ)

noncomputable def mkExp16to32Ctx (phi d_phi : ℕ) : Exp16to32Ctx :=
  let S16 := Nat.mul 32 phi
  let S32 := Nat.mul 64 phi
  { S16, S32,
    binSpread := mkSpreadList S16 S32 9 9,
    sp1632 := mkLaneSpread 16 9 S32 phi d_phi }

noncomputable def expand16to32Tile (ctx : Exp16to32Ctx) (tile16 : ℕ) : ℕ :=
  if Nat.beq tile16 0 then 0
  else
    forceNat (spreadList ctx.binSpread tile16) fun t1 =>
      spreadLanePre ctx.sp1632 t1

noncomputable def expand16to32Range (ctx : Exp16to32Ctx) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, x => expand16to32Tile ctx (Nat.land x (allBitsRaw (Nat.mul 512 ctx.S16)))
  | n + 2, fuel, x =>
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if Nat.beq x 0 then 0
      else
        let m := Nat.div (n + 2) 2
        let r := Nat.sub (n + 2) m
        let shIn := Nat.mul (Nat.mul 512 ctx.S16) m
        forceNat (Nat.land x (allBitsRaw shIn)) fun xL =>
        forceNat (Nat.shiftRight x shIn) fun xR =>
        forceNat (expand16to32Range ctx m fuel' xL) fun yL =>
        forceNat (expand16to32Range ctx r fuel' xR) fun yR =>
          Nat.add yL (Nat.shiftLeft yR (Nat.mul ctx.S32 (Nat.mul 512 m)))

theorem expand16to32Tile_eq {phi d_phi : ℕ} {f : ℕ → ℕ → ℕ}
    (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi)
    (hf : ∀ t < 512, ∀ j < phi, f t j < 2 ^ 16) :
    expand16to32Tile (mkExp16to32Ctx phi d_phi) (packW (32 * phi) 512 (fun t => packW 16 phi (f t))) =
      packW (64 * phi) 512 (fun t => packW 32 phi (f t)) := by
  have hlt16 : ∀ t < 512, packW 16 phi (f t) < 2 ^ (32 * phi) := fun t ht =>
    (packW_lt (hf t ht)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  unfold expand16to32Tile
  by_cases hz : packW (32 * phi) 512 (fun t => packW 16 phi (f t)) = 0
  · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
    symm; conv_lhs => rw [packW]
    apply Finset.sum_eq_zero; intro t ht
    have ht' := Finset.mem_range.mp ht
    have hbin0 : packW 16 phi (f t) = 0 := by
      have hg := packW_get (w := 32 * phi) (L := 512) ht' hlt16
      rw [hz] at hg; simpa using hg.symm
    have hinner0 : packW 32 phi (f t) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro j hj
      have hgj := packW_get (w := 16) (L := phi) (Finset.mem_range.mp hj) (hf t ht')
      rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
      simp [this]
    rw [hinner0, Nat.zero_mul]
  · have hbf : Nat.beq (packW (32 * phi) 512 (fun t => packW 16 phi (f t))) 0 = false := by
      cases h : Nat.beq (packW (32 * phi) 512 (fun t => packW 16 phi (f t))) 0 with
      | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq, mkExp16to32Ctx]
    have hm1 : Nat.mul 32 phi = 32 * phi := rfl
    have hm2 : Nat.mul 64 phi = 64 * phi := rfl
    rw [hm1, hm2, show (512 : ℕ) = 2 ^ 9 by decide]
    rw [spreadList_eq (w := 32 * phi) (S := 64 * phi) (D := 9) (by omega) (by omega) hlt16]
    exact spreadLanePre_eq (wLane := 16) (D := 9) (S := 64 * phi) (phi := phi) (d_phi := d_phi)
      (by decide) hphi0 hdphi (by omega) hf

theorem expand16to32Range_eq {phi d_phi : ℕ} (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi) :
    ∀ fuel n (f : ℕ → ℕ → ℕ),
      n ≤ 2 ^ fuel →
      (∀ t < 512 * n, ∀ j < phi, f t j < 2 ^ 16) →
      expand16to32Range (mkExp16to32Ctx phi d_phi) n fuel (packW (32 * phi) (512 * n) (fun t => packW 16 phi (f t))) =
        packW (64 * phi) (512 * n) (fun t => packW 32 phi (f t)) := by
  intro fuel; induction fuel with
  | zero =>
    intro n f hn hf
    match n with
    | 0 => simp [expand16to32Range, packW]
    | 1 =>
      unfold expand16to32Range
      have hlt : packW (32 * phi) (512 * 1) (fun t => packW 16 phi (f t)) < 2 ^ (512 * (32 * phi)) := by
        rw [Nat.mul_comm 512 (32 * phi)]
        simpa using packW_lt (w := 32 * phi) (L := 512) (fun t ht =>
          (packW_lt (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hand : Nat.land (packW (32 * phi) (512 * 1) (fun t => packW 16 phi (f t))) (allBitsRaw (512 * (32 * phi))) =
          packW (32 * phi) 512 (fun t => packW 16 phi (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits (512 * (32 * phi))) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [show Nat.mul 512 (mkExp16to32Ctx phi d_phi).S16 = 512 * (32 * phi) from rfl, hand, Nat.mul_one]
      exact expand16to32Tile_eq hphi0 hdphi (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 => simp at hn
  | succ fuel' ih =>
    intro n f hn hf
    match n with
    | 0 => simp [expand16to32Range, packW]
    | 1 =>
      unfold expand16to32Range
      have hlt : packW (32 * phi) (512 * 1) (fun t => packW 16 phi (f t)) < 2 ^ (512 * (32 * phi)) := by
        rw [Nat.mul_comm 512 (32 * phi)]
        simpa using packW_lt (w := 32 * phi) (L := 512) (fun t ht =>
          (packW_lt (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have hand : Nat.land (packW (32 * phi) (512 * 1) (fun t => packW 16 phi (f t))) (allBitsRaw (512 * (32 * phi))) =
          packW (32 * phi) 512 (fun t => packW 16 phi (f t)) := by
        rw [allBitsRaw_eq]; change (_ &&& allBits (512 * (32 * phi))) = _
        rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      rw [show Nat.mul 512 (mkExp16to32Ctx phi d_phi).S16 = 512 * (32 * phi) from rfl, hand, Nat.mul_one]
      exact expand16to32Tile_eq hphi0 hdphi (fun t ht j hj => hf t (by omega) j hj)
    | n + 2 =>
      unfold expand16to32Range
      by_cases hz : packW (32 * phi) (512 * (n + 2)) (fun t => packW 16 phi (f t)) = 0
      · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
        symm; conv_lhs => rw [packW]
        apply Finset.sum_eq_zero; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hbin0 : packW 16 phi (f t) = 0 := by
          have hg := packW_get (w := 32 * phi) (L := 512 * (n + 2)) ht' (fun k hk =>
            (packW_lt (hf k hk)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hz] at hg; simpa using hg.symm
        have hinner0 : packW 32 phi (f t) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro j hj
          have hgj := packW_get (w := 16) (L := phi) (Finset.mem_range.mp hj) (hf t ht')
          rw [hbin0] at hgj; have : f t j = 0 := by simpa using hgj.symm
          simp [this]
        rw [hinner0, Nat.zero_mul]
      · have hbf : Nat.beq (packW (32 * phi) (512 * (n + 2)) (fun t => packW 16 phi (f t))) 0 = false := by
          cases h : Nat.beq (packW (32 * phi) (512 * (n + 2)) (fun t => packW 16 phi (f t))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
        set m := (n + 2) / 2; set r := (n + 2) - m
        have hmr : m + r = n + 2 := by dsimp [m, r]; omega
        have h2f : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by rw [pow_succ']
        have hm_le : m ≤ 2 ^ fuel' := by dsimp [m]; omega
        have hr_le : r ≤ 2 ^ fuel' := by dsimp [m, r]; omega
        have h512 : 512 * (n + 2) = 512 * m + 512 * r := by omega
        have hsp := packW_split (w := 32 * phi) (A := 512 * m) (B := 512 * r) (f := fun t => packW 16 phi (f t))
          (fun t ht => (packW_lt (hf t (by omega))).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [← h512] at hsp
        have hm_eq : (n + 2).div 2 = m := rfl
        have hr_eq : (n + 2).sub m = r := rfl
        have hsh : Nat.mul (Nat.mul 512 (mkExp16to32Ctx phi d_phi).S16) m = 32 * phi * (512 * m) := by
          dsimp [mkExp16to32Ctx]; change 512 * (32 * phi) * m = _; ring
        have hxL : Nat.land (packW (32 * phi) (512 * (n + 2)) fun t => packW 16 phi (f t)) (allBitsRaw (32 * phi * (512 * m))) =
            packW (32 * phi) (512 * m) (fun t => packW 16 phi (f t)) := by
          rw [allBitsRaw_eq]; change (_ &&& allBits (32 * phi * (512 * m))) = _; rw [allBits_eq]; exact hsp.1
        have hxR : Nat.shiftRight (packW (32 * phi) (512 * (n + 2)) fun t => packW 16 phi (f t)) (32 * phi * (512 * m)) =
            packW (32 * phi) (512 * r) (fun t => packW 16 phi (f (512 * m + t))) := hsp.2
        rw [hm_eq, hr_eq, hsh, hxL, hxR]
        rw [ih m f hm_le (fun t ht j hj => hf t (by omega) j hj),
          ih r (fun t => f (512 * m + t)) hr_le (fun t ht j hj => hf (512 * m + t) (by omega) j hj)]
        have hS32 : (mkExp16to32Ctx phi d_phi).S32 = 64 * phi := rfl
        have hadd : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
        have hshl : ∀ a b, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
        have hmul : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
        rw [hS32, hadd, hshl, hmul, hmul, packW_append, ← h512]
        conv_lhs => rw [packW]
        conv_rhs => rw [packW]
        refine Finset.sum_congr rfl fun t _ => congrArg (· * (2 ^ (64 * phi)) ^ t) ?_
        by_cases htm : t < 512 * m
        · simp [htm]
        · simp [htm, show 512 * m + (t - 512 * m) = t by omega]



end TA31D
