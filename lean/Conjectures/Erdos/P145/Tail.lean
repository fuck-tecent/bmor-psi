import Mathlib
import Conjectures.Erdos.P145.GapBound

/-!
Uniform tail bound for the moments of squarefree gaps, assuming every gap is smaller than any
power of its left endpoint. Gaps are grouped dyadically by `Nat.log 2`; each gap of size `g`
contains at least `g / (4M)` starting points whose progressions have large prime square factors
(`run_good`), and those points are counted by `tuple_count`.
-/

namespace Erdos145

open Finset

/-- The length of the `i`-th gap. -/
noncomputable abbrev gap (i : ℕ) : ℕ := s (i + 1) - s i

open scoped Classical in
/-- Number of `n < T` whose progression terms `n + j M` all have prime square factors `> P`. -/
noncomputable def goodCount (k M T P : ℕ) : ℕ :=
  ((Finset.range T).filter (fun n => 0 < n ∧ ∀ j < k, ∃ p : ℕ, p.Prime ∧ P < p ∧
    p ^ 2 ∣ n + j * M)).card

lemma gap_pos (i : ℕ) : 1 ≤ gap i := by
  have := s_strictMono (show i < i + 1 by omega); unfold gap; omega

open scoped Classical in
/-- Combinatorial core: dyadic regrouping of the gap moments. -/
lemma core_bound (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (S : Finset ℕ) (T : ℕ)
    (hS : ∀ i ∈ S, 4 * Mk k * (k + 2) ≤ gap i ∧ 2 * s i < T) :
    ∑ i ∈ S, ((gap i : ℕ) : ℝ) ^ b ≤
      ∑ l ∈ S.image (fun i => Nat.log 2 (gap i)),
        4 * (Mk k : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) *
          goodCount k (Mk k) T (2 ^ l / (8 * k * Mk k)) := by
  set M := Mk k with hMdef
  have hM : 0 < M := Mk_pos k
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let lev : ℕ → ℕ := fun i => Nat.log 2 (gap i)
  let Pof : ℕ → ℕ := fun i => 2 ^ lev i / (8 * k * M)
  have hex : ∀ i, ∃ G : Finset ℕ, G ⊆ Finset.Ioo (s i) (s (i + 1)) ∧
      (∀ n ∈ G, ∀ j < k, ∃ p : ℕ, p.Prime ∧ Pof i < p ∧ p ^ 2 ∣ n + j * M) ∧
      ((s (i + 1) - s i : ℕ) : ℝ) / (2 * M) - (k : ℝ) / 2 - 1 - k * (Pof i) ≤ G.card :=
    fun i => run_good k hk i (Pof i)
  choose G hGsub hGgood hGcard using hex
  -- per-gap bound
  have hper : ∀ i ∈ S, ((gap i : ℕ) : ℝ) ^ b ≤
      4 * (M : ℝ) * (2 : ℝ) ^ ((lev i + 1) * (b - 1)) * (G i).card := by
    intro i hi
    obtain ⟨hg, _⟩ := hS i hi
    have hg1 := gap_pos i
    set g := gap i with hgdef
    have hgr : (0 : ℝ) < g := by exact_mod_cast hg1
    have hlev : g < 2 ^ (lev i + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
    have hlev2 : 2 ^ lev i ≤ g := Nat.pow_log_le_self 2 (by omega)
    have hP : (k : ℝ) * (Pof i) ≤ (g : ℝ) / (8 * M) := by
      have h1 : ((2 ^ lev i / (8 * k * M) : ℕ) : ℝ) ≤ ((2 ^ lev i : ℕ) : ℝ) / ((8 * k * M : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h2 : ((2 ^ lev i : ℕ) : ℝ) ≤ g := by exact_mod_cast hlev2
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h1
      calc (k : ℝ) * (Pof i) ≤ k * ((2 : ℝ) ^ lev i / (8 * k * M)) := by
            gcongr
        _ ≤ k * ((g : ℝ) / (8 * k * M)) := by
            gcongr
            exact_mod_cast hlev2
        _ = (g : ℝ) / (8 * M) := by field_simp
    have hcard : (g : ℝ) / (4 * M) ≤ (G i).card := by
      have h := hGcard i
      have hgM : (4 * M * (k + 2) : ℝ) ≤ g := by exact_mod_cast hg
      have e : (g : ℝ) / (2 * M) - (g : ℝ) / (8 * M) - (g : ℝ) / (4 * M) = (g : ℝ) / (8 * M) := by
        field_simp; ring
      have h3 : (k : ℝ) / 2 + 1 ≤ (g : ℝ) / (8 * M) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have : ((s (i + 1) - s i : ℕ) : ℝ) = g := rfl
      linarith
    have hpow : (g : ℝ) ^ (b - 1) ≤ (2 : ℝ) ^ ((lev i + 1) * (b - 1)) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ hgr.le
      exact_mod_cast hlev.le
    have e : (g : ℝ) ^ b = (g : ℝ) * (g : ℝ) ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    have h4 : (g : ℝ) ≤ 4 * M * (G i).card := by
      rw [div_le_iff₀ (by positivity)] at hcard; linarith
    calc (g : ℝ) * (g : ℝ) ^ (b - 1) ≤ (4 * M * (G i).card) * (2 : ℝ) ^ ((lev i + 1) * (b - 1)) :=
          mul_le_mul h4 hpow (by positivity) (by positivity)
      _ = _ := by ring
  -- fibre bound
  have hfib : ∀ l ∈ S.image lev,
      ∑ i ∈ S.filter (fun i => lev i = l), ((G i).card : ℝ) ≤
        goodCount k M T (2 ^ l / (8 * k * M)) := by
    intro l _
    have hdisj : ((S.filter (fun i => lev i = l) : Finset ℕ) : Set ℕ).PairwiseDisjoint G := by
      intro i _ i' _ hii'
      apply Finset.disjoint_left.2
      intro n hn hn'
      have h1 := Finset.mem_Ioo.1 (hGsub i hn)
      have h2 := Finset.mem_Ioo.1 (hGsub i' hn')
      rcases lt_or_gt_of_ne hii' with h | h
      · have := s_strictMono.monotone (show i + 1 ≤ i' by omega); omega
      · have := s_strictMono.monotone (show i' + 1 ≤ i by omega); omega
    have hsub : (S.filter (fun i => lev i = l)).biUnion G ⊆
        (Finset.range T).filter (fun n => 0 < n ∧ ∀ j < k, ∃ p : ℕ, p.Prime ∧
          2 ^ l / (8 * k * M) < p ∧ p ^ 2 ∣ n + j * M) := by
      intro n hn
      rw [Finset.mem_biUnion] at hn
      obtain ⟨i, hi, hn⟩ := hn
      rw [Finset.mem_filter] at hi
      have h1 := Finset.mem_Ioo.1 (hGsub i hn)
      have h2 := (hS i hi.1).2
      have h3 := s_succ_le_two_mul i
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      have := hGgood i n hn j hj
      simp only [Pof, hi.2] at this
      exact this
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at this
    unfold goodCount
    exact_mod_cast this
  calc ∑ i ∈ S, ((gap i : ℕ) : ℝ) ^ b
      ≤ ∑ i ∈ S, 4 * (M : ℝ) * (2 : ℝ) ^ ((lev i + 1) * (b - 1)) * (G i).card :=
        Finset.sum_le_sum hper
    _ = ∑ l ∈ S.image lev, ∑ i ∈ S.filter (fun i => lev i = l),
          4 * (M : ℝ) * (2 : ℝ) ^ ((lev i + 1) * (b - 1)) * (G i).card :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem lev hi) _).symm
    _ = ∑ l ∈ S.image lev, 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) *
          ∑ i ∈ S.filter (fun i => lev i = l), ((G i).card : ℝ) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [(Finset.mem_filter.1 hi).2]
    _ ≤ ∑ l ∈ S.image lev, 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) *
          goodCount k M T (2 ^ l / (8 * k * M)) := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        exact mul_le_mul_of_nonneg_left (hfib l hl) (by positivity)

lemma floor_ge_half {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have h2 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.one_le_floor_iff y |>.2 hy
  linarith

set_option maxHeartbeats 4000000 in
open scoped Classical in
/-- Uniform tail bound for natural exponents `b ≥ 1`, from a gap bound below every power. -/
theorem tail_pow
    (hgap : ∀ δ : ℝ, 0 < δ → ∃ N₁ : ℕ, ∀ i : ℕ, N₁ ≤ s i →
      ((s (i + 1) - s i : ℕ) : ℝ) ≤ (s i : ℝ) ^ δ)
    (b : ℕ) (hb : 1 ≤ b) :
    ∀ ε > (0 : ℝ), ∃ D : ℕ, 1 ≤ D ∧ ∃ X : ℝ, ∀ x ≥ X,
      (1 / x) * ∑ n ∈ (A x).filter (fun n => D ≤ s (n + 1) - s n),
        ((s (n + 1) - s n : ℕ) : ℝ) ^ b ≤ ε := by
  intro ε hε
  set k := b + 1 with hkdef
  have hk : 1 ≤ k := by omega
  set M := Mk k with hMdef
  have hM : 0 < M := Mk_pos k
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set θ : ℝ := 1 / (4 * k * b) with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  obtain ⟨N₁, hN₁⟩ := hgap θ hθpos
  set G0 := ∑ i ∈ Finset.range N₁, gap i with hG0def
  have hG0 : ∀ i, s i < N₁ → gap i ≤ G0 := by
    intro i hi
    have hi' : i < N₁ := lt_of_le_of_lt (s_strictMono.id_le i) hi
    exact Finset.single_le_sum (f := gap) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi')
  set KA : ℝ := 48 * M * 2 ^ (b - 1) * (16 * k * M) ^ k with hKA
  set KB : ℝ := 4 * M * 2 ^ (b - 1) * (8 * k + 1) with hKB
  have hKA0 : 0 < KA := by rw [hKA]; positivity
  have hKB0 : 0 < KB := by rw [hKB]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = k ^ 2 * M ^ 2 := ⟨_, rfl⟩
  have hQr : (Q : ℝ) = (k : ℝ) ^ 2 * (M : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  set D : ℕ := max (G0 + 1) (max (4 * M * (k + 2)) (max (32 * Q + 1)
    (⌈2 * KA / ε⌉₊ + 1))) with hD
  have hD1 : G0 + 1 ≤ D := le_max_left _ _
  have hD2 : 4 * M * (k + 2) ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD3 : 32 * Q + 1 ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hD4 : ⌈2 * KA / ε⌉₊ + 1 ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hDr : 2 * KA / ε ≤ (D : ℝ) := by
    have h := Nat.le_ceil (2 * KA / ε)
    have : ((⌈2 * KA / ε⌉₊ + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hD4
    push_cast at this
    linarith
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℕ) ≤ D := le_trans (by omega) hD1
    exact_mod_cast this
  refine ⟨D, le_trans (by omega) hD1, ?_⟩
  set U : ℝ := 2 * KB / ε + 1 with hU
  have hU1 : 1 ≤ U := by rw [hU]; have : 0 ≤ 2 * KB / ε := by positivity
                         linarith
  refine ⟨max ((k * M : ℕ) + 1 : ℝ) (U ^ (4 * k * b)), fun x hx => ?_⟩
  have hxkM : ((k * M : ℕ) : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (by have : (0 : ℝ) ≤ ((k * M : ℕ) : ℝ) := by positivity
                                   linarith) hxkM
  have hx0 : 0 < x := by linarith
  set u : ℝ := x ^ θ with hu
  have hxu : x = u ^ (4 * k * b) := by
    rw [hu, ← Real.rpow_mul_natCast hx0.le]
    have : θ * ((4 * k * b : ℕ) : ℝ) = 1 := by rw [hθ]; push_cast; field_simp
    rw [this, Real.rpow_one]
  have huU : U ≤ u := by
    have h1 : U ^ (4 * k * b) ≤ x := le_trans (le_max_right _ _) hx
    have h2 : (U ^ (4 * k * b)) ^ θ ≤ x ^ θ :=
      Real.rpow_le_rpow (by positivity) h1 hθpos.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h2
    have : ((4 * k * b : ℕ) : ℝ) * θ = 1 := by rw [hθ]; push_cast; field_simp
    rwa [this, Real.rpow_one] at h2
  have hu1 : 1 ≤ u := le_trans hU1 huU
  have hu0 : 0 < u := by linarith
  -- the index set
  set Sx := (A x).filter (fun n => D ≤ s (n + 1) - s n) with hSx
  have hmemS : ∀ i ∈ Sx, (s i : ℝ) ≤ x ∧ D ≤ gap i ∧ ((gap i : ℕ) : ℝ) ≤ u := by
    intro i hi
    rw [hSx, Finset.mem_filter, mem_A_iff] at hi
    have hsx : (s i : ℝ) ≤ x := by
      have := hi.1
      have h2 : ((s i : ℕ) : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast this
      exact h2.trans (Nat.floor_le hx0.le)
    refine ⟨hsx, hi.2, ?_⟩
    have hN : N₁ ≤ s i := by
      by_contra hlt
      push Not at hlt
      have := hG0 i hlt
      have : D ≤ gap i := hi.2
      omega
    have := hN₁ i hN
    calc ((gap i : ℕ) : ℝ) ≤ (s i : ℝ) ^ θ := this
      _ ≤ x ^ θ := Real.rpow_le_rpow (by positivity) hsx hθpos.le
  set T : ℕ := ⌊2 * x⌋₊ + 1 with hT
  have hT3 : (T : ℝ) ≤ 3 * x := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 * x by linarith)
    rw [hT]; push_cast; linarith
  have hcore := core_bound k b hk hb Sx T (by
    intro i hi
    obtain ⟨hsx, hDg, _⟩ := hmemS i hi
    refine ⟨le_trans hD2 hDg, ?_⟩
    have : 2 * s i ≤ ⌊2 * x⌋₊ := by
      apply Nat.le_floor; push_cast; linarith
    omega)
  -- the dyadic levels
  set L := Sx.image (fun i => Nat.log 2 (gap i)) with hL
  have hlev : ∀ l ∈ L, D < 2 ^ (l + 1) ∧ (2 : ℝ) ^ l ≤ u ∧ l < ⌊u⌋₊ := by
    intro l hl
    rw [hL, Finset.mem_image] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    obtain ⟨_, hDg, hgu⟩ := hmemS i hi
    have hg1 := gap_pos i
    have h1 : gap i < 2 ^ (Nat.log 2 (gap i) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ Nat.log 2 (gap i) ≤ gap i := Nat.pow_log_le_self 2 (by omega)
    have h3 : ((2 ^ Nat.log 2 (gap i) : ℕ) : ℝ) ≤ u :=
      le_trans (by exact_mod_cast h2) hgu
    refine ⟨by omega, by exact_mod_cast h3, ?_⟩
    have h4 : gap i ≤ ⌊u⌋₊ := Nat.le_floor hgu
    have h5 : Nat.log 2 (gap i) < 2 ^ Nat.log 2 (gap i) := Nat.lt_two_pow_self
    omega
  -- parameters for tuple_count
  set w : ℝ := u ^ (2 * b) with hw
  have hw1 : 1 ≤ w := one_le_pow₀ hu1
  set Y : ℕ := ⌊w⌋₊ with hY
  have hY1 : 1 ≤ Y := Nat.one_le_floor_iff w |>.2 hw1
  have hYw : w / 2 ≤ (Y : ℝ) := floor_ge_half hw1
  have hYw' : (Y : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hxw : x = (w ^ k) ^ 2 := by
    rw [hxu, hw, ← pow_mul, ← pow_mul]; congr 1; ring
  have hwk : w ≤ w ^ k := le_self_pow₀ hw1 (by omega)
  have hwk0 : 0 < w ^ k := by positivity
  have hwkx : w ^ k ≤ x / w := by
    rw [le_div_iff₀ (by linarith), hxw]; nlinarith
  set E : ℝ := (Y : ℝ) ^ k + k * ((T : ℝ) / Y + Nat.sqrt (T + k * M)) with hE
  have hEb : E ≤ (8 * k + 1) * (x / w) := by
    have e1 : (Y : ℝ) ^ k ≤ x / w :=
      (pow_le_pow_left₀ (by positivity) hYw' k).trans hwkx
    have e2 : (T : ℝ) / Y ≤ 6 * (x / w) := by
      rw [div_le_iff₀ (by exact_mod_cast hY1)]
      have : 6 * (x / w) * (Y : ℝ) ≥ 6 * (x / w) * (w / 2) := by
        apply mul_le_mul_of_nonneg_left hYw; positivity
      have e : 6 * (x / w) * (w / 2) = 3 * x := by field_simp; ring
      linarith
    have e3 : (Nat.sqrt (T + k * M) : ℝ) ≤ 2 * (x / w) := by
      have hN : ((T + k * M : ℕ) : ℝ) ≤ (2 * w ^ k) ^ 2 := by
        have h1 := Nat.floor_le (show (0 : ℝ) ≤ 2 * x by linarith)
        push_cast
        rw [hT]; push_cast
        have : (2 * w ^ k) ^ 2 = 4 * x := by rw [hxw]; ring
        rw [this]
        have : ((k * M : ℕ) : ℝ) = (k : ℝ) * M := by push_cast; ring
        linarith
      have hsq : ((Nat.sqrt (T + k * M) : ℕ) : ℝ) ^ 2 ≤ (2 * w ^ k) ^ 2 := by
        have := Nat.sqrt_le' (T + k * M)
        have : ((Nat.sqrt (T + k * M) ^ 2 : ℕ) : ℝ) ≤ ((T + k * M : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at this ⊢
        push_cast at hN
        linarith
      have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
      linarith
    have e4 : (k : ℝ) * ((T : ℝ) / Y + Nat.sqrt (T + k * M)) ≤ k * (8 * (x / w)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e5 : (8 * k + 1) * (x / w) = x / w + k * (8 * (x / w)) := by ring
    rw [hE, e5]
    linarith
  -- bound each level
  have hlevel : ∀ l ∈ L, 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) *
      goodCount k M T (2 ^ l / (8 * k * M)) ≤
      4 * M * 2 ^ (b - 1) * (16 * k * M) ^ k * T * ((1 / 2) ^ l * (1 / 2) ^ l) +
        4 * M * (2 * u) ^ (b - 1) * E := by
    intro l hl
    obtain ⟨hDl, h2u, _⟩ := hlev l hl
    set P := 2 ^ l / (8 * k * M) with hP
    have hPr : (2 : ℝ) ^ l / (16 * k * M) ≤ P := by
      have h1 : (8 * k * M : ℝ) ≤ 2 ^ l := by
        have : 8 * k * M ≤ 2 ^ l := by
          have hq : 1 ≤ k * M := Nat.mul_pos (by omega) hM
          have : 8 * k * M ≤ 16 * Q := by
            have e1 : 16 * Q = 16 * ((k * M) * (k * M)) := by rw [hQ]; ring
            have e2 : 8 * k * M = 8 * (k * M) := by ring
            rw [e1, e2]; nlinarith
          have : 2 * (16 * Q) < 2 ^ (l + 1) := by omega
          rw [pow_succ] at this; omega
        exact_mod_cast this
      have h2 := floor_ge_half (y := (2 : ℝ) ^ l / (8 * k * M)) (by
        rw [le_div_iff₀ (by positivity)]; linarith)
      have e : ((2 : ℝ) ^ l / (8 * k * M) / 2) = (2 : ℝ) ^ l / (16 * k * M) := by
        field_simp; ring
      have hfl : (⌊(2 : ℝ) ^ l / (8 * k * M)⌋₊ : ℝ) = P := by
        rw [hP]
        have : ((2 ^ l : ℕ) : ℝ) / ((8 * k * M : ℕ) : ℝ) = (2 : ℝ) ^ l / (8 * k * M) := by
          push_cast; ring
        rw [← this, Nat.floor_div_eq_div]
      rw [← hfl]; linarith
    have hPk : k * M < P := by
      have h1 : (16 * Q : ℝ) < 2 ^ l := by
        have : 2 * (16 * Q) < 2 ^ (l + 1) := by omega
        have : 16 * Q < 2 ^ l := by rw [pow_succ] at this; omega
        exact_mod_cast this
      have h2 : (k : ℝ) * M < P := by
        have : (k : ℝ) * M < (2 : ℝ) ^ l / (16 * k * M) := by
          rw [lt_div_iff₀ (by positivity)]; rw [hQr] at h1; nlinarith
        linarith
      exact_mod_cast h2
    have htc := tuple_count k M P Y T hM hPk hY1
    have hgc : (goodCount k M T P : ℝ) ≤ (T : ℝ) * (1 / (P : ℝ)) ^ k + E := by
      unfold goodCount; rw [hE]; linarith
    have hPpos : (0 : ℝ) < P := by
      have : (0 : ℝ) < (2 : ℝ) ^ l / (16 * k * M) := by positivity
      linarith
    have hinvP : (1 / (P : ℝ)) ^ k ≤ (16 * k * M) ^ k * ((1 / 2) ^ l) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hPpos]
      have : (16 * k * M : ℝ) * (1 / 2) ^ l * P ≥ (16 * k * M) * (1 / 2) ^ l *
          ((2 : ℝ) ^ l / (16 * k * M)) := by
        apply mul_le_mul_of_nonneg_left hPr; positivity
      have e : (16 * k * M : ℝ) * (1 / 2) ^ l * ((2 : ℝ) ^ l / (16 * k * M)) = 1 := by
        field_simp; rw [← mul_pow]; norm_num
      linarith
    have hpow1 : (2 : ℝ) ^ ((l + 1) * (b - 1)) * ((1 / 2) ^ l) ^ k =
        2 ^ (b - 1) * ((1 / 2) ^ l * (1 / 2) ^ l) := by
      have ht : (0 : ℝ) < 2 ^ l := by positivity
      have a1 : (2 : ℝ) ^ ((l + 1) * (b - 1)) = ((2 : ℝ) ^ l) ^ (b - 1) * 2 ^ (b - 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have a2 : ((1 : ℝ) / 2) ^ l = ((2 : ℝ) ^ l)⁻¹ := by rw [one_div, inv_pow]
      have e2 : k = (b - 1) + 2 := by omega
      rw [a1, a2, e2, pow_add]
      have h1 : ((2 : ℝ) ^ l) ^ (b - 1) * (((2 : ℝ) ^ l)⁻¹) ^ (b - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
      calc ((2 : ℝ) ^ l) ^ (b - 1) * 2 ^ (b - 1) * ((((2 : ℝ) ^ l)⁻¹) ^ (b - 1) *
            (((2 : ℝ) ^ l)⁻¹) ^ 2)
          = (((2 : ℝ) ^ l) ^ (b - 1) * (((2 : ℝ) ^ l)⁻¹) ^ (b - 1)) * 2 ^ (b - 1) *
            (((2 : ℝ) ^ l)⁻¹) ^ 2 := by ring
        _ = _ := by rw [h1]; ring
    have hpow2 : (2 : ℝ) ^ ((l + 1) * (b - 1)) ≤ (2 * u) ^ (b - 1) := by
      rw [pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      rw [pow_succ]; linarith
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    calc 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) * goodCount k M T P
        ≤ 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) *
            ((T : ℝ) * ((16 * k * M) ^ k * ((1 / 2) ^ l) ^ k) + E) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (T : ℝ) * (1 / (P : ℝ)) ^ k ≤ (T : ℝ) * ((16 * k * M) ^ k * ((1 / 2) ^ l) ^ k) :=
            mul_le_mul_of_nonneg_left hinvP (by positivity)
          linarith
      _ = 4 * M * (16 * k * M) ^ k * T * ((2 : ℝ) ^ ((l + 1) * (b - 1)) * ((1 / 2) ^ l) ^ k) +
            4 * M * (2 : ℝ) ^ ((l + 1) * (b - 1)) * E := by ring
      _ ≤ _ := by
          rw [hpow1]
          have : 4 * (M : ℝ) * (2 : ℝ) ^ ((l + 1) * (b - 1)) * E ≤ 4 * M * (2 * u) ^ (b - 1) * E := by
            apply mul_le_mul_of_nonneg_right _ hE0
            apply mul_le_mul_of_nonneg_left hpow2 (by positivity)
          nlinarith
  -- geometric part
  have hgeo : ∑ l ∈ L, ((1 : ℝ) / 2) ^ l * (1 / 2) ^ l ≤ 4 / (D : ℝ) := by
    have h1 : ∀ l ∈ L, ((1 : ℝ) / 2) ^ l * (1 / 2) ^ l ≤ (2 / (D : ℝ)) * (1 / 2) ^ l := by
      intro l hl
      obtain ⟨hDl, _, _⟩ := hlev l hl
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ hDpos]
      have : (D : ℝ) < 2 ^ (l + 1) := by exact_mod_cast hDl
      have e : ((1 : ℝ) / 2) ^ l * 2 ^ (l + 1) = 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) l]
    have h2 : ∑ l ∈ L, ((1 : ℝ) / 2) ^ l ≤ 2 := by
      have hsub : L ⊆ Finset.range ⌊u⌋₊ := by
        intro l hl; exact Finset.mem_range.2 (hlev l hl).2.2
      calc ∑ l ∈ L, ((1 : ℝ) / 2) ^ l ≤ ∑ l ∈ Finset.range ⌊u⌋₊, ((1 : ℝ) / 2) ^ l :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 2 := sum_geometric_two_le _
    calc ∑ l ∈ L, ((1 : ℝ) / 2) ^ l * (1 / 2) ^ l ≤ ∑ l ∈ L, (2 / (D : ℝ)) * (1 / 2) ^ l :=
          Finset.sum_le_sum h1
      _ = (2 / (D : ℝ)) * ∑ l ∈ L, ((1 : ℝ) / 2) ^ l := by rw [Finset.mul_sum]
      _ ≤ (2 / (D : ℝ)) * 2 := by apply mul_le_mul_of_nonneg_left h2; positivity
      _ = 4 / (D : ℝ) := by ring
  have hcardL : (L.card : ℝ) ≤ u := by
    have hsub : L ⊆ Finset.range ⌊u⌋₊ := by
      intro l hl; exact Finset.mem_range.2 (hlev l hl).2.2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact (by exact_mod_cast this : (L.card : ℝ) ≤ ⌊u⌋₊).trans (Nat.floor_le hu0.le)
  -- final assembly
  have hsum : ∑ i ∈ Sx, ((gap i : ℕ) : ℝ) ^ b ≤ ε * x := by
    have h1 := hcore.trans (Finset.sum_le_sum hlevel)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have hA : 4 * (M : ℝ) * 2 ^ (b - 1) * (16 * k * M) ^ k * T *
        ∑ l ∈ L, ((1 : ℝ) / 2) ^ l * (1 / 2) ^ l ≤ ε / 2 * x := by
      have h2 : 4 * (M : ℝ) * 2 ^ (b - 1) * (16 * k * M) ^ k * T *
          ∑ l ∈ L, ((1 : ℝ) / 2) ^ l * (1 / 2) ^ l ≤
          4 * (M : ℝ) * 2 ^ (b - 1) * (16 * k * M) ^ k * (3 * x) * (4 / D) := by
        apply mul_le_mul _ hgeo (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        apply mul_le_mul_of_nonneg_left hT3 (by positivity)
      have e : 4 * (M : ℝ) * 2 ^ (b - 1) * (16 * k * M) ^ k * (3 * x) * (4 / D) = KA * x / D := by
        rw [hKA]; ring
      have h3 : KA * x / D ≤ ε / 2 * x := by
        rw [div_le_iff₀ hDpos]
        have : 2 * KA ≤ ε * D := by rw [div_le_iff₀ hε] at hDr; linarith
        nlinarith
      linarith
    have hB : (L.card : ℝ) * (4 * M * (2 * u) ^ (b - 1) * E) ≤ ε / 2 * x := by
      have h2 : (L.card : ℝ) * (4 * M * (2 * u) ^ (b - 1) * E) ≤
          u * (4 * M * (2 * u) ^ (b - 1) * ((8 * k + 1) * (x / w))) := by
        apply mul_le_mul hcardL _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left hEb (by positivity)
      have e : u * (4 * M * (2 * u) ^ (b - 1) * ((8 * k + 1) * (x / w))) = KB * x / u ^ b := by
        rw [hKB, hw, mul_pow]
        have hb' : b = (b - 1) + 1 := by omega
        have : u ^ (2 * b) = u ^ b * u ^ b := by rw [← pow_add]; congr 1; ring
        rw [this]
        conv_lhs => rw [show u * (4 * M * (2 ^ (b - 1) * u ^ (b - 1)) * ((8 * k + 1) * (x / (u ^ b * u ^ b))))
          = 4 * M * 2 ^ (b - 1) * (8 * k + 1) * x * (u * u ^ (b - 1)) / (u ^ b * u ^ b) by ring]
        rw [show u * u ^ (b - 1) = u ^ b by rw [← pow_succ']; congr 1; omega]
        field_simp
      have h3 : KB * x / u ^ b ≤ ε / 2 * x := by
        have hub : u ≤ u ^ b := le_self_pow₀ hu1 (by omega)
        rw [div_le_iff₀ (by positivity)]
        have : 2 * KB / ε ≤ u := by linarith
        have h5 : 2 * KB ≤ ε * u := by rw [div_le_iff₀ hε] at this; linarith
        have h6 : ε * u ≤ ε * u ^ b := mul_le_mul_of_nonneg_left hub hε.le
        have h7 : 2 * KB * x ≤ ε * u ^ b * x :=
          mul_le_mul_of_nonneg_right (h5.trans h6) hx0.le
        linarith
      linarith
    linarith
  have hgoal : ∑ n ∈ Sx, ((s (n + 1) - s n : ℕ) : ℝ) ^ b = ∑ i ∈ Sx, ((gap i : ℕ) : ℝ) ^ b := rfl
  rw [hgoal]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hx0]
  linarith

end Erdos145
