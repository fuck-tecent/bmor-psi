import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSwitchDefs

/-!
Reindex the orbital terms by replacing r ∣ |c| with s = |c|/r.
The new height depends on the dyadic block of s.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom.Exchange

abbrev Pair := (Σ _ : ℕ, ℤ)
abbrev Triple := (Σ _ : ℕ, Pair)

def bands (R T : ℝ) : Finset ℕ :=
  (range (Nat.log 2 ⌊400000 * T / R⌋₊ + 1)).filter (fun j => (2 : ℝ) ^ j ≤ 400000 * T / R)

def block (R T S : ℝ) : Finset Pair :=
  (levels S).sigma (mods (min T (R * S)))

private def source (R T : ℝ) : Finset Pair := (Icc 1 ⌊3 * R⌋₊).sigma (mods T)

private def target (R T : ℝ) : Finset Triple :=
  (bands R T).sigma fun j => block R T (2 ^ j)

def quot (z : Pair) : ℕ := z.snd.natAbs / z.fst

private def fwd (z : Pair) : Triple := ⟨Nat.log 2 (quot z), quot z, z.snd⟩

private def bwd (w : Triple) : Pair := ⟨quot w.snd, w.snd.snd⟩

theorem mem_bands {R T : ℝ} {j : ℕ} : j ∈ bands R T ↔ (2 : ℝ) ^ j ≤ 400000 * T / R := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), h⟩
  refine Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_floor ?_)
  push_cast
  exact h

private theorem natAbs_eq (c : ℤ) : (c.natAbs : ℝ) = |(c : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem mem_mod {c : ℤ} {r : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    c ∈ mods T r ↔ c.natAbs ≠ 0 ∧ r ∣ c.natAbs ∧ |(c : ℝ)| ≤ 200000 * T := by
  rw [mods, mem_filter, mem_Icc, ← abs_le, Int.natCast_dvd, ← natAbs_eq, ← Int.natCast_natAbs,
    Int.ofNat_le, Nat.le_floor_iff (a := 200000 * T) (by positivity)]
  simp only [ne_eq, Int.natAbs_eq_zero]
  tauto

theorem level_range {S : ℝ} {s : ℕ} (h : s ∈ levels S) :
    1 ≤ s ∧ S ≤ s ∧ (s : ℝ) < 2 * S :=
  ⟨(mem_Icc.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

theorem level_log {s j : ℕ} (h : s ∈ levels (2 ^ j)) : Nat.log 2 s = j := by
  obtain ⟨_, hl, hu⟩ := level_range h
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · exact_mod_cast hl
  · rw [pow_succ, mul_comm]
    exact_mod_cast hu

private theorem level_self {s : ℕ} (hs : s ≠ 0) :
    s ∈ levels (2 ^ Nat.log 2 s) := by
  have hl : (2 : ℝ) ^ Nat.log 2 s ≤ s := by exact_mod_cast Nat.pow_log_le_self 2 hs
  have hu : (s : ℝ) < 2 * 2 ^ Nat.log 2 s := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    rw [pow_succ, mul_comm] at h
    exact_mod_cast h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor hu.le⟩, hl, hu⟩

private theorem quo_info {z : Pair} {T : ℝ} (hT : 0 ≤ T) (hc : z.snd ∈ mods T z.fst) :
    0 < quot z ∧ quot z ∣ z.snd.natAbs ∧ z.snd.natAbs / quot z = z.fst ∧
      (quot z : ℝ) * (z.fst : ℝ) = |(z.snd : ℝ)| := by
  obtain ⟨h₀, hd, _⟩ := (mem_mod hT).mp hc
  have hq := Nat.div_dvd_of_dvd hd
  refine ⟨Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero h₀), hq, Nat.div_div_self hd h₀, ?_⟩
  rw [← natAbs_eq]
  exact_mod_cast Nat.div_mul_cancel hd

theorem quot_ratio {c : ℤ} {s : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (hc : c ∈ mods T s) (hs : 0 < s) (R : ℝ) :
    ((c.natAbs / s : ℕ) : ℝ) / R = |(c : ℝ)| / ((s : ℝ) * R) := by
  rw [← (quo_info (z := ⟨s, c⟩) hT hc).2.2.2, ← div_div]
  exact congrArg (fun x : ℝ => x / R) (mul_div_cancel_right₀ _ (by exact_mod_cast hs.ne' : (s : ℝ) ≠ 0)).symm


private theorem fwd_mem {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {z : Pair} (hz : z ∈ source R T) (hlo : 1 / 2 ≤ (z.fst : ℝ) / R)
    (hhi : (z.fst : ℝ) / R ≤ 3) : fwd z ∈ target R T := by
  have hc : z.snd ∈ mods T z.fst := (mem_sigma.mp hz).2
  obtain ⟨hp, hd, _, hprod⟩ := quo_info (z := z) hT.le hc
  obtain ⟨hn, _, hm⟩ := (mem_mod hT.le).mp hc
  have hl := level_self hp.ne'
  obtain ⟨_, hl', hu'⟩ := level_range hl
  have h₁ := (le_div_iff₀ hR).mp hlo
  have h₂ := (div_le_iff₀ hR).mp hhi
  have h₃ : (quot z : ℝ) ≤ 400000 * T / R := by
    rw [le_div_iff₀ hR]
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (quot z))]
  have h₄ : |(z.snd : ℝ)| ≤ 200000 * (R * 2 ^ Nat.log 2 (quot z)) := by
    have h₅ := mul_le_mul h₂ hu'.le (Nat.cast_nonneg _) (by positivity)
    linarith [show 0 ≤ R * 2 ^ Nat.log 2 (quot z) by positivity]
  have hp' : 0 ≤ min T (R * 2 ^ Nat.log 2 (quot z)) := by positivity
  have h₅ : |(z.snd : ℝ)| ≤ 200000 * min T (R * 2 ^ Nat.log 2 (quot z)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 200000)]
    exact le_min hm h₄
  exact mem_sigma.mpr ⟨mem_bands.mpr (hl'.trans h₃), mem_sigma.mpr
    ⟨hl, (mem_mod hp').mpr ⟨hn, hd, h₅⟩⟩⟩

private theorem bwd_mem {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {w : Triple} (hw : w ∈ target R T) (hhi : ((bwd w).fst : ℝ) / R ≤ 3) :
    bwd w ∈ source R T := by
  have hc : w.snd.snd ∈ mods (min T (R * 2 ^ w.fst)) w.snd.fst :=
    (mem_sigma.mp (mem_sigma.mp hw).2).2
  have hp' : 0 ≤ min T (R * 2 ^ w.fst) := by positivity
  obtain ⟨hp, hd, _, _⟩ := quo_info (z := w.snd) hp' hc
  obtain ⟨hn, _, hm⟩ := (mem_mod hp').mp hc
  have h₁ : |(w.snd.snd : ℝ)| ≤ 200000 * T :=
    hm.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, Nat.le_floor ((div_le_iff₀ hR).mp hhi)⟩,
    (mem_mod hT.le).mpr ⟨hn, hd, h₁⟩⟩

private theorem bwd_fwd {R T : ℝ} (hT : 0 < T) {z : Pair} (hz : z ∈ source R T) :
    bwd (fwd z) = z := by
  have hc : z.snd ∈ mods T z.fst := (mem_sigma.mp hz).2
  have h := (quo_info (z := z) hT.le hc).2.2.1
  change (⟨z.snd.natAbs / quot z, z.snd⟩ : Pair) = z
  rw [h]

private theorem fwd_bwd {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {w : Triple} (hw : w ∈ target R T) : fwd (bwd w) = w := by
  have hl : w.snd.fst ∈ levels (2 ^ w.fst) :=
    (mem_sigma.mp (mem_sigma.mp hw).2).1
  have hc : w.snd.snd ∈ mods (min T (R * 2 ^ w.fst)) w.snd.fst :=
    (mem_sigma.mp (mem_sigma.mp hw).2).2
  have h : quot (bwd w) = w.snd.fst :=
    (quo_info (z := w.snd) (by positivity) hc).2.2.1
  rw [fwd, h, level_log hl]
  rfl

private theorem reindex {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (F : Pair → ℂ) (hs : ∀ z, F z ≠ 0 → 1 / 2 ≤ (z.fst : ℝ) / R ∧ (z.fst : ℝ) / R ≤ 3) :
    ∑ z ∈ source R T, F z = ∑ w ∈ target R T, F (bwd w) := by
  refine sum_bij_ne_zero (fun z _ _ => fwd z) ?_ ?_ ?_ ?_
  · intro z hz hn
    exact fwd_mem hR hT hz (hs z hn).1 (hs z hn).2
  · intro z hz _ z' hz' _ he
    simpa only [bwd_fwd hT hz, bwd_fwd hT hz'] using congrArg bwd he
  · intro w hw hn
    exact ⟨bwd w, bwd_mem hR hT hw (hs _ hn).2, hn, fwd_bwd hR hT hw⟩
  · intro z hz _
    exact congrArg F (bwd_fwd hT hz).symm

def coeff (M : ℝ) (c : ℤ) : ℂ := ((M / |(c : ℝ)| * lam M c : ℝ) : ℂ)

def dyadic (M R T S : ℝ) (ω : ℝ → ℝ) (β γ : Beta) : ℂ :=
  ∑ z ∈ block R T S, coeff M z.snd *
    ((ω (|(z.snd : ℝ)| / ((z.fst : ℝ) * R)) : ℂ) * J β γ (z.snd / T))

theorem exchange {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {ω : ℝ → ℝ} (hω : LevelCut ω) (M : ℝ) (β γ : Beta) :
    (∑ r ∈ Icc 1 ⌊3 * R⌋₊, (ω ((r : ℝ) / R) : ℂ) * off M T r β γ) =
      ∑ j ∈ bands R T, dyadic M R T (2 ^ j) ω β γ := by
  let F (z : Pair) := coeff M z.snd *
    ((ω ((z.fst : ℝ) / R) : ℂ) * J β γ (z.snd / T))
  have hs : ∀ z, F z ≠ 0 → 1 / 2 ≤ (z.fst : ℝ) / R ∧ (z.fst : ℝ) / R ≤ 3 := by
    intro z hn
    apply hω.2.2
    intro he
    simp [F, he] at hn
  calc
    _ = ∑ z ∈ source R T, F z := by
      rw [source, sum_sigma]
      refine sum_congr rfl fun r _ => ?_
      rw [off, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      simp only [F, coeff]
      ring
    _ = ∑ w ∈ target R T, F (bwd w) := reindex hR hT F hs
    _ = _ := by
      rw [target, sum_sigma]
      refine sum_congr rfl fun j _ => sum_congr rfl fun z hz => ?_
      have hc : z.snd ∈ mods (min T (R * 2 ^ j)) z.fst := (mem_sigma.mp hz).2
      have hp := (level_range (mem_sigma.mp hz).1).1
      simp only [F, bwd, quot]
      rw [quot_ratio (by positivity) hc hp]

end Dwork.Tau.Mean.Geom.Exchange
