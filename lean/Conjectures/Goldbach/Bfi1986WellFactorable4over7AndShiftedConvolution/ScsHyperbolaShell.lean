import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsHyperbola1D

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Master Hyperbola Reduction Theorem (`ScsHyperbola`).

Reduces `|∑_{n ≤ x} τ₃(n) d(n + h) - ∑_{q ≤ Q} (2 * scsMainAP x q h - scsMainAP (q * Q) q h)|`
to `O_ε(x^(8/9 + ε))` plus `O((log x)^4)` smooth sorted dyadic boxes `ScsBoxParams x h`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

/-- Valid parameter bundle for a non-trivial smooth symmetric dyadic box in Part 2. -/
structure ScsBoxParams (x : ℝ) (h : ℕ) where
  g : ℕ
  j : ℕ
  isSum2 : Bool
  Z₀ : ℝ
  P : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  Q₀ : ℝ
  isTop : Bool
  θ : ℝ
  hg1 : 1 ≤ g
  hg_dvd : g ∣ h
  hj1 : 1 ≤ j
  hj_sq : j ≤ g ^ 2
  hgj_lt : ((g * j : ℕ) : ℝ) < x ^ ((1 : ℝ) / 9)
  hP_eq : P = x ^ ((1 : ℝ) / 9)
  hA1 : 1 ≤ A
  hAB : A ≤ B
  hBC : B ≤ C
  hQ₀1 : 1 ≤ Q₀
  hQ₀_le : Q₀ ≤ Real.sqrt x / (g : ℝ)
  hZ₀_eq : if isSum2 then Z₀ = (⌊Real.sqrt x⌋₊ : ℝ) / (j : ℝ) else Z₀ = x / ((g * j : ℕ) : ℝ)
  hSum2_Q₀ : isSum2 = true → (1 / 4 : ℝ) * x ^ ((7 : ℝ) / 18) / (g : ℝ) ≤ Q₀
  hABC_le : A * B * C ≤ 16 * (if isSum2 then 2 * Q₀ * Z₀ else Z₀)
  hABQ_gt : x ^ ((8 : ℝ) / 9) < A * B * Q₀
  hθ_lo : 1 ≤ θ
  hθ_hi : θ ≤ 2

/-- The smooth `q'`-weight associated to a `ScsBoxParams`. -/
def ScsBoxParams.Wq {x : ℝ} {h : ℕ} (p : ScsBoxParams x h) : ℝ → ℝ :=
  if p.isTop then scsTopW p.P p.θ else scsDyadW0

/-- Vanishing of `scsBoxErr` when `A * B * C > 16 * Z_max`. -/
theorem scsBoxErr_eq_zero_of_large {h₁ j : ℕ} {isSum2 : Bool} {Z₀ P A B C Q₀ : ℝ}
    {W_q : ℝ → ℝ} (hZ₀ : 0 < Z₀) (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hQ₀ : 0 < Q₀)
    (hbig : 16 * (if isSum2 then 2 * Q₀ * Z₀ else Z₀) < A * B * C) :
    scsBoxErr h₁ j isSum2 Z₀ P A B C Q₀ W_q = 0 := by
  unfold scsBoxErr
  refine Finset.sum_eq_zero fun q' hq' => ?_
  have hq'_le : (q' : ℝ) ≤ 2 * Q₀ :=
    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2 : (q' : ℝ) ≤ (⌊2 * Q₀⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  suffices h0 : (∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
      scsDyadW0 ((a : ℝ) / A) *
        ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : (a : ℝ) / A ≤ 1 / 2
  · rw [scsDyadW0_zero_of_le_half ha, zero_mul]
  · push Not at ha
    suffices h1 : (∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
          scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
          ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
           (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) = 0 by
      rw [h1, mul_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hb : (b : ℝ) / B ≤ 1 / 2
    · rw [scsDyadW0_zero_of_le_half hb, zero_mul, zero_mul, zero_mul]
    · by_cases hc : (c : ℝ) / C ≤ 1 / 2
      · rw [scsDyadW0_zero_of_le_half hc, mul_zero, zero_mul, zero_mul]
      · push Not at hb hc
        have ha' : A / 2 < (a : ℝ) := by rw [lt_div_iff₀ hA] at ha; linarith
        have hb' : B / 2 < (b : ℝ) := by rw [lt_div_iff₀ hB] at hb; linarith
        have hc' : C / 2 < (c : ℝ) := by rw [lt_div_iff₀ hC] at hc; linarith
        have hZq_pos : 0 < (if isSum2 then (q' : ℝ) * Z₀ else Z₀) := by
          split_ifs
          · have hq'1 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
            positivity
          · exact hZ₀
        have hZq_le : (if isSum2 then (q' : ℝ) * Z₀ else Z₀) ≤ (if isSum2 then 2 * Q₀ * Z₀ else Z₀) := by
          cases isSum2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_right hq'_le hZ₀.le
        have habc_gt : (if isSum2 then (q' : ℝ) * Z₀ else Z₀) ≤ ((a * b * c : ℕ) : ℝ) := by
          push_cast
          have hprod : A * B * C / 8 < (a : ℝ) * (b : ℝ) * (c : ℝ) := by
            have h1 : (A / 2) * (B / 2) < (a : ℝ) * (b : ℝ) := mul_lt_mul'' ha' hb' (by positivity) (by positivity)
            have h2 : ((A / 2) * (B / 2)) * (C / 2) < ((a : ℝ) * (b : ℝ)) * (c : ℝ) :=
              mul_lt_mul'' h1 hc' (by positivity) (by positivity)
            linarith
          linarith
        rw [scsCutP_zero_of_one_le hP ((one_le_div hZq_pos).mpr habc_gt), mul_zero, zero_mul]

/-- Exact triple-dyadic decomposition of a single smooth `q'`-shell sum. -/
theorem scs_smooth_shell_eq_sum_boxes {h₁ j : ℕ} {isSum2 : Bool} {Z₀ P Q₀ : ℝ}
    {W_q : ℝ → ℝ} {L Q_cap : ℕ} (hZ₀ : 0 < Z₀) (hP : 0 < P) (_hQ₀ : 1 ≤ Q₀)
    (hQ_le : Q_cap ≤ ⌊2 * Q₀⌋₊)
    (hW_zero : ∀ q' : ℕ, Q_cap < q' → W_q ((q' : ℝ) / Q₀) = 0)
    (hZ_le : ∀ q' ∈ Finset.Icc 1 Q_cap, (if isSum2 then (q' : ℝ) * Z₀ else Z₀) ≤ (2 : ℝ) ^ L) :
    (∑ q' ∈ (Finset.Icc 1 Q_cap).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
      W_q ((q' : ℝ) / Q₀) *
        let Zq := if isSum2 then (q' : ℝ) * Z₀ else Z₀
        ((∑ u ∈ (Finset.Icc 1 ⌊Zq⌋₊).filter (fun u => q' ∣ j * u + h₁), scsCutP P ((u : ℝ) / Zq) * scsTau3 u) -
         (1 / ((Nat.totient q' : ℕ) : ℝ)) *
           ∑ u ∈ (Finset.Icc 1 ⌊Zq⌋₊).filter (fun u => u.Coprime q'), scsCutP P ((u : ℝ) / Zq) * scsTau3 u)) =
    ∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
      scsBoxErr h₁ j isSum2 Z₀ P ((2 : ℝ) ^ ia) ((2 : ℝ) ^ ib) ((2 : ℝ) ^ ic) Q₀ W_q := by
  -- Swap the `(ia, ib, ic)` sums inside `q'` on RHS, then use `sum_scsDyadW0_eq_one` + `scsTau3_eq_sum_triples`!
  set F_big := (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)
  set F_cap := (Finset.Icc 1 Q_cap).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)
  have hsub_F : F_cap ⊆ F_big := fun q' hq' => by
    obtain ⟨hq'I, hc⟩ := Finset.mem_filter.mp hq'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq'I).1, (Finset.mem_Icc.mp hq'I).2.trans hQ_le⟩, hc⟩
  -- Swap the `(ia, ib, ic)` sums inside `q'` on RHS, then restrict `F_big` to `F_cap`!
  have hRHS_swap' :
      (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
        scsBoxErr h₁ j isSum2 Z₀ P ((2 : ℝ) ^ ia) ((2 : ℝ) ^ ib) ((2 : ℝ) ^ ic) Q₀ W_q) =
      ∑ q' ∈ F_cap, W_q ((q' : ℝ) / Q₀) *
        ∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
          ∑ a ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ia⌋₊).filter (fun a => a.Coprime q'),
            scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) *
              ∑ b ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ib⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ic⌋₊,
                scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
                  scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
                  ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                   (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
    let T (ia ib ic q' : ℕ) : ℝ :=
      ∑ a ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ia⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) *
          ∑ b ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ib⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ic⌋₊,
            scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
              scsCutP P (((a * b * c : ℕ) : ℝ) / (if isSum2 then (q' : ℝ) * Z₀ else Z₀)) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))
    change (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
        ∑ q' ∈ F_big, W_q ((q' : ℝ) / Q₀) * T ia ib ic q') =
      ∑ q' ∈ F_cap, W_q ((q' : ℝ) / Q₀) * ∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1), T ia ib ic q'
    have hstep : ∀ ia ib ic, (∑ q' ∈ F_big, W_q ((q' : ℝ) / Q₀) * T ia ib ic q') =
        ∑ q' ∈ F_cap, W_q ((q' : ℝ) / Q₀) * T ia ib ic q' := fun ia ib ic => by
      symm; refine Finset.sum_subset hsub_F fun q' hq' hnot => ?_
      have hgt : Q_cap < q' := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1, hle⟩,
          (Finset.mem_filter.mp hq').2⟩)
      rw [hW_zero q' hgt, zero_mul]
    simp_rw [hstep]
    have hs1 : ∀ ia ib, (∑ ic ∈ Finset.range (L + 1), ∑ q' ∈ F_cap, W_q ((q' : ℝ) / Q₀) * T ia ib ic q') =
        ∑ q' ∈ F_cap, ∑ ic ∈ Finset.range (L + 1), W_q ((q' : ℝ) / Q₀) * T ia ib ic q' := fun _ _ => Finset.sum_comm
    simp_rw [hs1]
    have hs2 : ∀ ia, (∑ ib ∈ Finset.range (L + 1), ∑ q' ∈ F_cap, ∑ ic ∈ Finset.range (L + 1), W_q ((q' : ℝ) / Q₀) * T ia ib ic q') =
        ∑ q' ∈ F_cap, ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1), W_q ((q' : ℝ) / Q₀) * T ia ib ic q' := fun _ => Finset.sum_comm
    simp_rw [hs2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    simp_rw [← Finset.mul_sum]
  rw [hRHS_swap']
  refine Finset.sum_congr rfl fun q' hq' => congrArg _ ?_
  obtain ⟨hq'I, hcop_h, _⟩ := Finset.mem_filter.mp hq'
  set Zq : ℝ := if isSum2 then (q' : ℝ) * Z₀ else Z₀
  have hZq_pos : 0 < Zq := by
    dsimp only [Zq]; split_ifs
    · have hq'0 : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq'I).1
      exact mul_pos hq'0 hZ₀
    · exact hZ₀
  have hZq_le2L : Zq ≤ (2 : ℝ) ^ L := hZ_le q' hq'I
  set U : ℕ := ⌊Zq⌋₊
  have hU_le2L : (U : ℝ) ≤ (2 : ℝ) ^ L := (Nat.floor_le hZq_pos.le).trans hZq_le2L
  -- For EVERY `(ia, ib, ic) ∈ range (L + 1)`, extend `a, b, c` ranges to `Icc 1 (max U (2^(L+1)))` (or simply restrict to `a*b*c ≤ U` since `scsCutP P ((a*b*c)/Zq) = 0` for `a*b*c > U`!)
  set M_cap : ℕ := 2 ^ (L + 1)
  have hU_le_M : U ≤ M_cap := by
    have h1 : (U : ℝ) ≤ (M_cap : ℝ) := hU_le2L.trans (by
      have : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (L + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ L)
      exact_mod_cast this)
    exact_mod_cast h1
  have hfl_le_M : ∀ k ∈ Finset.range (L + 1), ⌊2 * (2 : ℝ) ^ k⌋₊ ≤ M_cap := fun k hk => by
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : 2 * (2 : ℝ) ^ k ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
      push_cast; rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact Nat.floor_le_of_le h1
  -- Extend each `(a, b, c)` sum to `Finset.Icc 1 M_cap` (zero outside `⌊2 * 2^k⌋₊` because `scsDyadW0 (t / 2^k) = 0` for `t > ⌊2 * 2^k⌋₊`)!
  have hext : ∀ ia ∈ Finset.range (L + 1), ∀ ib ∈ Finset.range (L + 1), ∀ ic ∈ Finset.range (L + 1),
      (∑ a ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ia⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) *
          ∑ b ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ib⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ic⌋₊,
            scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
              scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
      ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
          scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
          ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
           (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
    intro ia hia ib hib ic hic
    have hw_zero_gt : ∀ (k n : ℕ), ⌊2 * (2 : ℝ) ^ k⌋₊ < n → scsDyadW0 ((n : ℝ) / (2 : ℝ) ^ k) = 0 := fun k n hgt => by
      refine scsDyadW0_zero_of_two_le ?_
      rw [le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one (2 * (2 : ℝ) ^ k)).le.trans (by exact_mod_cast hgt)
    -- Step 1: Drop `a.Coprime q'` filter (identical to `scsBoxErr_perm_sort`), then extend `a, b, c` to `M_cap`!
    have hdrop : ∀ a ∈ Finset.Icc 1 M_cap,
        (if a.Coprime q' then
          scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) *
            ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
              scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))
        else 0) =
        ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := fun a _ => by
      by_cases ha : a.Coprime q'
      · rw [ite_eq_left ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        have hcop_iff : (a * b * c).Coprime q' ↔ (b * c).Coprime q' := by
          rw [mul_assoc]; exact ⟨fun h => h.coprime_dvd_left (dvd_mul_left (b * c) a), fun h => ha.mul_left h⟩
        simp only [hcop_iff]; ring
      · rw [ite_eq_right ha]; symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        have hndvd : ¬ q' ∣ j * (a * b * c) + h₁ := by
          intro hdvd; apply ha; rw [Nat.coprime_iff_gcd_eq_one]
          have hd1 : Nat.gcd a q' ∣ h₁ := (Nat.dvd_add_right
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q') b) c) j)).mp
            ((Nat.gcd_dvd_right a q').trans hdvd)
          have hd2 : Nat.gcd a q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right a q') hd1
          rw [hcop_h.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
        have hncop : ¬ (a * b * c).Coprime q' := fun h => ha (h.coprime_dvd_left ⟨b * c, by ring⟩)
        simp [hndvd, hncop]
    rw [← Finset.sum_congr rfl hdrop, ← Finset.sum_filter]
    have hsubA : (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ia⌋₊).filter (fun a => a.Coprime q') ⊆
        (Finset.Icc 1 M_cap).filter (fun a => a.Coprime q') := fun a ha => by
      obtain ⟨haI, hcop⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haI).1, (Finset.mem_Icc.mp haI).2.trans (hfl_le_M ia hia)⟩, hcop⟩
    rw [← Finset.sum_subset hsubA (fun a ha hnot => by
      have hgt : ⌊2 * (2 : ℝ) ^ ia⌋₊ < a := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1, hle⟩,
          (Finset.mem_filter.mp ha).2⟩)
      rw [hw_zero_gt ia a hgt, zero_mul])]
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    have hsubB : Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ib⌋₊ ⊆ Finset.Icc 1 M_cap :=
      Finset.Icc_subset_Icc_right (hfl_le_M ib hib)
    rw [← Finset.sum_subset hsubB (fun b hb hnot => by
      have hgt : ⌊2 * (2 : ℝ) ^ ib⌋₊ < b := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, hle⟩)
      refine Finset.sum_eq_zero fun c _ => by rw [hw_zero_gt ib b hgt, zero_mul, zero_mul, zero_mul])]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsubC : Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ic⌋₊ ⊆ Finset.Icc 1 M_cap :=
      Finset.Icc_subset_Icc_right (hfl_le_M ic hic)
    rw [← Finset.sum_subset hsubC (fun c hc hnot => by
      have hgt : ⌊2 * (2 : ℝ) ^ ic⌋₊ < c := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc).1, hle⟩)
      rw [hw_zero_gt ic c hgt, mul_zero, zero_mul, zero_mul])]
  -- Now swap `ia, ib, ic` inside `a, b, c ∈ Icc 1 M_cap` and sum `scsDyadW0` to `1`!
  have hsum_all :
      (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
        ∑ a ∈ (Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ia⌋₊).filter (fun a => a.Coprime q'),
          scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) *
            ∑ b ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ib⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ ic⌋₊,
              scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
      ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
        scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
          ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
           (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
    have h1 := Finset.sum_congr rfl fun ia hia => Finset.sum_congr rfl fun ib hib =>
      Finset.sum_congr rfl fun ic hic => hext ia hia ib hib ic hic
    rw [h1]
    -- Collapse `∑ ia, ∑ ib, ∑ ic` by Fubini (for each `a, b, c ∈ Icc 1 M_cap`, if `a * b * c ≤ U` then `a, b, c ≤ 2^L` so each sum = 1; else `scsCutP = 0`)!
    let K (a b c : ℕ) : ℝ :=
      scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
        ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
         (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))
    have hsw : (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
        ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) * K a b c) =
        ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          (∑ ia ∈ Finset.range (L + 1), scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia)) *
          (∑ ib ∈ Finset.range (L + 1), scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib)) *
          (∑ ic ∈ Finset.range (L + 1), scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic)) * K a b c := by
      have hf : ∀ (a b c : ℕ),
          (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
            scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) * K a b c) =
          (∑ ia ∈ Finset.range (L + 1), scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia)) *
          (∑ ib ∈ Finset.range (L + 1), scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib)) *
          (∑ ic ∈ Finset.range (L + 1), scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic)) * K a b c := fun a b c => by
        calc (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
              scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) * K a b c)
            = ∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1),
                (scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib)) *
                  ((∑ ic ∈ Finset.range (L + 1), scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic)) * K a b c) :=
              Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun ib _ => by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun ic _ => by ring
          _ = ∑ ia ∈ Finset.range (L + 1),
                (scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * (∑ ib ∈ Finset.range (L + 1), scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib))) *
                  ((∑ ic ∈ Finset.range (L + 1), scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic)) * K a b c) :=
              Finset.sum_congr rfl fun ia _ => by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ ia ∈ Finset.range (L + 1), scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia)) *
                (∑ ib ∈ Finset.range (L + 1), scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib)) *
                (∑ ic ∈ Finset.range (L + 1), scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic)) * K a b c := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              ring
      -- Swap `(ia, ib, ic)` inside `(a, b, c)` cleanly one step at a time!
      let F6 (ia ib ic a b c : ℕ) : ℝ :=
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) * K a b c
      have hswap3 : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℝ) (S₁ S₂ S₃ T : Finset ℕ),
          (∑ i ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, f i a b c) =
          ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, ∑ i ∈ T, f i a b c := fun f S₁ S₂ S₃ T => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      have s1 : (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1),
          ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap, F6 ia ib ic a b c) =
          ∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1),
          ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          ∑ ic ∈ Finset.range (L + 1), F6 ia ib ic a b c :=
        Finset.sum_congr rfl fun ia _ => Finset.sum_congr rfl fun ib _ =>
          hswap3 (fun ic a b c => F6 ia ib ic a b c) _ _ _ _
      have s2 : (∑ ia ∈ Finset.range (L + 1), ∑ ib ∈ Finset.range (L + 1),
          ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          ∑ ic ∈ Finset.range (L + 1), F6 ia ib ic a b c) =
          ∑ ia ∈ Finset.range (L + 1),
          ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
          ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1), F6 ia ib ic a b c :=
        Finset.sum_congr rfl fun ia _ =>
          hswap3 (fun ib a b c => ∑ ic ∈ Finset.range (L + 1), F6 ia ib ic a b c) _ _ _ _
      have s3 := hswap3 (fun ia a b c => ∑ ib ∈ Finset.range (L + 1), ∑ ic ∈ Finset.range (L + 1), F6 ia ib ic a b c)
        (Finset.Icc 1 M_cap) (Finset.Icc 1 M_cap) (Finset.Icc 1 M_cap) (Finset.range (L + 1))
      exact (s1.trans (s2.trans s3)).trans
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => hf a b c)
    have hmul_K : ∀ ia ib ic a b c : ℕ,
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) *
          scsCutP P (((a * b * c : ℕ) : ℝ) / Zq) *
          ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
           (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
        scsDyadW0 ((a : ℝ) / (2 : ℝ) ^ ia) * scsDyadW0 ((b : ℝ) / (2 : ℝ) ^ ib) * scsDyadW0 ((c : ℝ) / (2 : ℝ) ^ ic) * K a b c :=
      fun _ _ _ _ _ _ => by dsimp only [K]; ring
    simp_rw [hmul_K]
    change _ = ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap, K a b c
    rw [hsw]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
    have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; have hc1 := (Finset.mem_Icc.mp hc).1
    by_cases habc : a * b * c ≤ U
    · have haU : a ≤ U := ((Nat.le_mul_of_pos_right a hb1).trans (Nat.le_mul_of_pos_right (a * b) hc1)).trans habc
      have hbU : b ≤ U := ((Nat.le_mul_of_pos_left b ha1).trans (Nat.le_mul_of_pos_right (a * b) hc1)).trans habc
      have hcU : c ≤ U := (Nat.le_mul_of_pos_left c (Nat.mul_pos ha1 hb1)).trans habc
      have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ L := (show (a : ℝ) ≤ (U : ℝ) by exact_mod_cast haU).trans hU_le2L
      have hb_le : (b : ℝ) ≤ (2 : ℝ) ^ L := (show (b : ℝ) ≤ (U : ℝ) by exact_mod_cast hbU).trans hU_le2L
      have hc_le : (c : ℝ) ≤ (2 : ℝ) ^ L := (show (c : ℝ) ≤ (U : ℝ) by exact_mod_cast hcU).trans hU_le2L
      rw [sum_scsDyadW0_eq_one (by exact_mod_cast ha1) ha_le,
        sum_scsDyadW0_eq_one (by exact_mod_cast hb1) hb_le,
        sum_scsDyadW0_eq_one (by exact_mod_cast hc1) hc_le, one_mul, one_mul, one_mul]
    · push Not at habc
      have hge1 : 1 ≤ ((a * b * c : ℕ) : ℝ) / Zq := by
        rw [one_le_div hZq_pos]
        exact (Nat.lt_floor_add_one Zq).le.trans (by exact_mod_cast habc)
      have hK0 : K a b c = 0 := by dsimp only [K]; rw [scsCutP_zero_of_one_le hP hge1, zero_mul]
      rw [hK0, mul_zero]
  rw [hsum_all]
  -- Group `(a, b, c)` by `u = a * b * c ∈ Icc 1 U` and apply `scsTau3_eq_sum_triples`!
  let G (u : ℕ) : ℝ :=
    scsCutP P ((u : ℝ) / Zq) *
      ((if q' ∣ j * u + h₁ then (1 : ℝ) else 0) -
       (if u.Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))
  have hLHS_G :
      ((∑ u ∈ (Finset.Icc 1 U).filter (fun u => q' ∣ j * u + h₁), scsCutP P ((u : ℝ) / Zq) * scsTau3 u) -
       (1 / ((Nat.totient q' : ℕ) : ℝ)) *
         ∑ u ∈ (Finset.Icc 1 U).filter (fun u => u.Coprime q'), scsCutP P ((u : ℝ) / Zq) * scsTau3 u) =
      ∑ u ∈ Finset.Icc 1 U, G u * scsTau3 u := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by dsimp only [G]; split_ifs <;> ring
  rw [hLHS_G]
  have htri : ∀ u ∈ Finset.Icc 1 U, G u * scsTau3 u =
      ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
        if a * b * c = u then G (a * b * c) else 0 := fun u hu => by
    rw [scsTau3_eq_sum_triples u (Finset.mem_Icc.mp hu).1, Finset.mul_sum]
    have hsub : Finset.Icc 1 u ⊆ Finset.Icc 1 M_cap :=
      Finset.Icc_subset_Icc_right ((Finset.mem_Icc.mp hu).2.trans hU_le_M)
    symm; rw [← Finset.sum_subset hsub (fun a ha hnot => by
      refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
      have hgt : u < a := by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, not_lt.mp hle⟩)
      have hb1 := (Finset.mem_Icc.mp hb).1; have hc1 := (Finset.mem_Icc.mp hc).1
      rw [ite_eq_right]; intro heq
      have h1 : a ≤ a * b * c := (Nat.le_mul_of_pos_right a hb1).trans (Nat.le_mul_of_pos_right (a * b) hc1)
      omega)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset hsub (fun b hb hnot => by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hgt : u < b := by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1, not_lt.mp hle⟩)
      have ha1 := (Finset.mem_Icc.mp ha).1; have hc1 := (Finset.mem_Icc.mp hc).1
      rw [ite_eq_right]; intro heq
      have h1 : b ≤ a * b * c := (Nat.le_mul_of_pos_left b ha1).trans (Nat.le_mul_of_pos_right (a * b) hc1)
      omega)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum, ← Finset.sum_subset hsub (fun c hc hnot => by
      have hgt : u < c := by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc).1, not_lt.mp hle⟩)
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
      rw [ite_eq_right]; intro heq
      have h1 : c ≤ a * b * c := Nat.le_mul_of_pos_left c (Nat.mul_pos ha1 hb1)
      omega)]
    refine Finset.sum_congr rfl fun c _ => by split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl htri]
  -- Swap `u ∈ Icc 1 U` inside `(a, b, c) ∈ Icc 1 M_cap^3`!
  have hsw2 :
      (∑ u ∈ Finset.Icc 1 U, ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
        if a * b * c = u then G (a * b * c) else 0) =
      ∑ a ∈ Finset.Icc 1 M_cap, ∑ b ∈ Finset.Icc 1 M_cap, ∑ c ∈ Finset.Icc 1 M_cap,
        ∑ u ∈ Finset.Icc 1 U, if a * b * c = u then G (a * b * c) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hsw2]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => ?_
  have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; have hc1 := (Finset.mem_Icc.mp hc).1
  by_cases habc : a * b * c ≤ U
  · rw [Finset.sum_eq_single (a * b * c)]
    · rw [ite_eq_left rfl]
    · intro u _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha1 hb1) hc1, habc⟩))
  · push Not at habc
    have h0 : (∑ u ∈ Finset.Icc 1 U, if a * b * c = u then G (a * b * c) else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => ite_eq_right (by have := (Finset.mem_Icc.mp hu).2; omega)
    have hge1 : 1 ≤ ((a * b * c : ℕ) : ℝ) / Zq := by
      rw [one_le_div hZq_pos]
      exact (Nat.lt_floor_add_one Zq).le.trans (by exact_mod_cast habc)
    have hG0 : G (a * b * c) = 0 := by dsimp only [G]; rw [scsCutP_zero_of_one_le hP hge1, zero_mul]
    rw [h0]; exact hG0.symm

/-- Smooth `u`-cut discrepancy for a single reduced modulus `q'`. -/
def scsSmoothDisc (h₁ j : ℕ) (isSum2 : Bool) (Z₀ P : ℝ) (q' : ℕ) : ℝ :=
  let Zq := if isSum2 then (q' : ℝ) * Z₀ else Z₀
  (∑ u ∈ (Finset.Icc 1 ⌊Zq⌋₊).filter (fun u => q' ∣ j * u + h₁),
    scsCutP P ((u : ℝ) / Zq) * scsTau3 u) -
  (1 / ((Nat.totient q' : ℕ) : ℝ)) *
    ∑ u ∈ (Finset.Icc 1 ⌊Zq⌋₊).filter (fun u => u.Coprime q'),
      scsCutP P ((u : ℝ) / Zq) * scsTau3 u

/-- Bound a single smooth `q'`-shell sum via `scs_smooth_shell_eq_sum_boxes`,
`scsBoxErr_perm_sort`, `scsBoxErr_le_1d_trivial`, and a sorted-box bound `hCbox`. -/
theorem scs_single_shell_bound {ε δ C_box C_1d x Z₀ P θ_top : ℝ} {h g j L k : ℕ} {isSum2 isTop : Bool}
    {W_q : ℝ → ℝ}
    (_hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε / 4)
    (hCbox_pos : 0 < C_box) (hC1d_pos : 0 < C_1d)
    (hx_small : (2 : ℝ) ^ (18 : ℕ) ≤ x)
    (hh : 1 ≤ h) (_hhx : (h : ℝ) ≤ x ^ ((2 : ℝ) / 3))
    (hg1 : 1 ≤ g) (hgh : g ∣ h) (hj1 : 1 ≤ j) (hj_sq : j ≤ g ^ 2)
    (hgj_lt : ((g * j : ℕ) : ℝ) < x ^ ((1 : ℝ) / 9))
    (hP_eq : P = x ^ ((1 : ℝ) / 9)) (hP_ge1 : 1 ≤ P)
    (hZ₀_eq : if isSum2 then Z₀ = (⌊Real.sqrt x⌋₊ : ℝ) / (j : ℝ) else Z₀ = x / ((g * j : ℕ) : ℝ))
    (hZ₀_pos : 0 < Z₀)
    (hθ_lo : 1 ≤ θ_top) (hθ_hi : θ_top ≤ 2)
    (h2k_le : (2 : ℝ) ^ k ≤ ((⌊Real.sqrt x⌋₊ / g : ℕ) : ℝ))
    (hS2k : isSum2 = true → (1 / 4 : ℝ) * x ^ ((7 : ℝ) / 18) / (g : ℝ) ≤ (2 : ℝ) ^ k)
    (hWq_01 : ∀ t, 0 ≤ W_q t ∧ W_q t ≤ 1)
    (hWq_eq : W_q = if isTop then scsTopW P θ_top else scsDyadW0)
    (hWq_z : ∀ q' : ℕ, ⌊Real.sqrt x⌋₊ / g < q' → W_q ((q' : ℝ) / (2 : ℝ) ^ k) = 0)
    (hcap_or : ⌊Real.sqrt x⌋₊ / g ≤ ⌊2 * (2 : ℝ) ^ k⌋₊ ∨ W_q = scsDyadW0)
    (hZq_le2L : ∀ q' ∈ Finset.Icc 1 (⌊Real.sqrt x⌋₊ / g),
      (if isSum2 then (q' : ℝ) * Z₀ else Z₀) ≤ (2 : ℝ) ^ L)
    (hC1d : ∀ (h₁ j' : ℕ) (isS : Bool) (Z₀' P' A' B' C' Q₀' : ℝ) (W' : ℝ → ℝ),
      1 ≤ h₁ → 1 ≤ j' → 0 < Z₀' → 1 ≤ P' → 1 ≤ A' → 1 ≤ B' → 1 ≤ C' → 1 ≤ Q₀' →
      (∀ t, 0 ≤ W' t ∧ W' t ≤ 1) →
      |scsBoxErr h₁ j' isS Z₀' P' A' B' C' Q₀' W'| ≤ C_1d * A' * B' * Q₀' * (2 * Q₀') ^ δ)
    (hCbox : ∀ p : ScsBoxParams x h,
      |scsBoxErr (h / p.g) p.j p.isSum2 p.Z₀ p.P p.A p.B p.C p.Q₀ p.Wq| ≤
        C_box * x ^ ((8 : ℝ) / 9 + ε / 4)) :
    |∑ q' ∈ (Finset.Icc 1 (⌊Real.sqrt x⌋₊ / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
      W_q ((q' : ℝ) / (2 : ℝ) ^ k) * scsSmoothDisc (h / g) j isSum2 Z₀ P q'| ≤
      (((L + 1 : ℕ) : ℝ) ^ 3) * (C_box + 2 * C_1d) * x ^ ((8 : ℝ) / 9 + ε / 4) := by
  have hxpos : 0 < x := by linarith [show (1 : ℝ) < (2 : ℝ) ^ (18 : ℕ) by norm_num]
  have hP_pos : 0 < P := by linarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hQ_le : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  set Q : ℕ := ⌊Real.sqrt x⌋₊
  set F_cop := (Finset.Icc 1 (Q / g)).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j)
  set Q₀ : ℝ := (2 : ℝ) ^ k
  have hQ₀_ge1 : 1 ≤ Q₀ := one_le_pow₀ (by norm_num)
  have hQ₀_le_sqrt : Q₀ ≤ Real.sqrt x / (g : ℝ) :=
    h2k_le.trans (Nat.cast_div_le.trans (div_le_div_of_nonneg_right hQ_le hg_pos.le))
  set Q_cap : ℕ := min (Q / g) ⌊2 * Q₀⌋₊
  have hFcop_cap : (∑ q' ∈ F_cop, W_q ((q' : ℝ) / Q₀) * scsSmoothDisc (h / g) j isSum2 Z₀ P q') =
      ∑ q' ∈ (Finset.Icc 1 Q_cap).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j),
        W_q ((q' : ℝ) / Q₀) * scsSmoothDisc (h / g) j isSum2 Z₀ P q' := by
    have hsub : (Finset.Icc 1 Q_cap).filter (fun q' => q'.Coprime (h / g) ∧ q'.Coprime j) ⊆ F_cop := fun q' hq' => by
      obtain ⟨hq'I, hc⟩ := Finset.mem_filter.mp hq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq'I).1, (Finset.mem_Icc.mp hq'I).2.trans (min_le_left _ _)⟩, hc⟩
    symm; refine Finset.sum_subset hsub fun q' hq' hnot => ?_
    have hgt : ⌊2 * Q₀⌋₊ < q' := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1,
        le_min (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2 hle⟩, (Finset.mem_filter.mp hq').2⟩)
    rcases hcap_or with hQg_le | hWq_d
    · exfalso; have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2; omega
    · rw [hWq_d, scsDyadW0_zero_of_two_le, zero_mul]
      rw [le_div_iff₀ (by positivity)]
      exact (Nat.lt_floor_add_one (2 * Q₀)).le.trans (by exact_mod_cast hgt)
  have hWq_z_cap : ∀ q' : ℕ, Q_cap < q' → W_q ((q' : ℝ) / Q₀) = 0 := fun q' hgt => by
    rcases lt_or_ge (Q / g) q' with h1 | h1
    · exact hWq_z q' h1
    · have h2 : ⌊2 * Q₀⌋₊ < q' := by dsimp only [Q_cap] at hgt; omega
      rcases hcap_or with hQg_le | hWq_d
      · omega
      · rw [hWq_d]; refine scsDyadW0_zero_of_two_le ?_
        rw [le_div_iff₀ (by positivity)]
        exact (Nat.lt_floor_add_one (2 * Q₀)).le.trans (by exact_mod_cast h2)
  have hshell_eq := scs_smooth_shell_eq_sum_boxes (h₁ := h / g) (j := j) (isSum2 := isSum2)
    (Z₀ := Z₀) (P := P) (Q₀ := Q₀) (W_q := W_q) (L := L) (Q_cap := Q_cap)
    hZ₀_pos hP_pos hQ₀_ge1 (min_le_right _ _) hWq_z_cap
    (fun q' hq' => hZq_le2L q' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq').1, (Finset.mem_Icc.mp hq').2.trans (min_le_left _ _)⟩))
  change |∑ q' ∈ F_cop, W_q ((q' : ℝ) / Q₀) * scsSmoothDisc (h / g) j isSum2 Z₀ P q'| ≤ _
  rw [hFcop_cap]
  unfold scsSmoothDisc
  rw [hshell_eq]
  have hper_box : ∀ ia ∈ Finset.range (L + 1), ∀ ib ∈ Finset.range (L + 1), ∀ ic ∈ Finset.range (L + 1),
      |scsBoxErr (h / g) j isSum2 Z₀ P ((2 : ℝ) ^ ia) ((2 : ℝ) ^ ib) ((2 : ℝ) ^ ic) Q₀ W_q| ≤
      (C_box + 2 * C_1d) * x ^ ((8 : ℝ) / 9 + ε / 4) := fun ia _ ib _ ic _ => by
    obtain ⟨A', B', C', hAB', hBC', hms, heq_sort⟩ :=
      scsBoxErr_perm_sort (h / g) j isSum2 Z₀ P ((2 : ℝ) ^ ia) ((2 : ℝ) ^ ib) ((2 : ℝ) ^ ic) Q₀ W_q
    rw [heq_sort]
    have hmem_ge1 : ∀ t : ℝ, t ∈ ({A', B', C'} : Multiset ℝ) → 1 ≤ t := fun t ht => by
      have ht' : t = (2 : ℝ) ^ ia ∨ t = (2 : ℝ) ^ ib ∨ t = (2 : ℝ) ^ ic := by
        rw [hms] at ht; simpa using ht
      rcases ht' with rfl | rfl | rfl <;> exact one_le_pow₀ (by norm_num)
    have hA'1 : 1 ≤ A' := hmem_ge1 A' (by simp)
    have hB'1 : 1 ≤ B' := hmem_ge1 B' (by simp)
    have hC'1 : 1 ≤ C' := hmem_ge1 C' (by simp)
    by_cases hbig : 16 * (if isSum2 then 2 * Q₀ * Z₀ else Z₀) < A' * B' * C'
    · rw [scsBoxErr_eq_zero_of_large hZ₀_pos hP_pos (by linarith) (by linarith) (by linarith) (by linarith) hbig, abs_zero]
      positivity
    · push Not at hbig
      by_cases hsmall_abq : A' * B' * Q₀ ≤ x ^ ((8 : ℝ) / 9)
      · have h1d := hC1d (h / g) j isSum2 Z₀ P A' B' C' Q₀ W_q
          (Nat.div_pos (Nat.le_of_dvd hh hgh) hg1) hj1 hZ₀_pos hP_ge1 hA'1 hB'1 hC'1 hQ₀_ge1 hWq_01
        have h2Q_le : 2 * Q₀ ≤ x := by
          have h1 : Q₀ ≤ Real.sqrt x := hQ₀_le_sqrt.trans (div_le_self (Real.sqrt_nonneg x) (by exact_mod_cast hg1))
          have h2 : 2 * Real.sqrt x ≤ x := by
            have : (2 : ℝ) ≤ Real.sqrt x := by
              rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) by norm_num]
            nlinarith [Real.sq_sqrt hxpos.le]
          linarith
        have hrp : (2 * Q₀) ^ δ ≤ x ^ (ε / 4) :=
          (Real.rpow_le_rpow (by positivity) h2Q_le hδ_pos.le).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) by norm_num]) hδ_le)
        calc |scsBoxErr (h / g) j isSum2 Z₀ P A' B' C' Q₀ W_q|
            ≤ C_1d * (A' * B' * Q₀) * (2 * Q₀) ^ δ := by linarith [h1d]
          _ ≤ C_1d * x ^ ((8 : ℝ) / 9) * x ^ (ε / 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsmall_abq hC1d_pos.le) hrp (by positivity) (by positivity)
          _ = C_1d * x ^ ((8 : ℝ) / 9 + ε / 4) := by rw [mul_assoc, ← Real.rpow_add hxpos]
          _ ≤ (C_box + 2 * C_1d) * x ^ ((8 : ℝ) / 9 + ε / 4) := by
              nlinarith [hCbox_pos, hC1d_pos, show (0 : ℝ) < x ^ ((8 : ℝ) / 9 + ε / 4) by positivity]
      · push Not at hsmall_abq
        let bp : ScsBoxParams x h :=
          { g := g, j := j, isSum2 := isSum2, Z₀ := Z₀, P := P, A := A', B := B', C := C', Q₀ := Q₀,
            isTop := isTop, θ := θ_top, hg1 := hg1, hg_dvd := hgh, hj1 := hj1, hj_sq := hj_sq,
            hgj_lt := hgj_lt, hP_eq := hP_eq, hA1 := hA'1, hAB := hAB', hBC := hBC',
            hQ₀1 := hQ₀_ge1, hQ₀_le := hQ₀_le_sqrt, hZ₀_eq := hZ₀_eq,
            hSum2_Q₀ := hS2k, hABC_le := hbig, hABQ_gt := hsmall_abq, hθ_lo := hθ_lo, hθ_hi := hθ_hi }
        have hW_eq_bp : W_q = bp.Wq := hWq_eq
        rw [hW_eq_bp]
        exact (hCbox bp).trans (by
          nlinarith [hC1d_pos, show (0 : ℝ) < x ^ ((8 : ℝ) / 9 + ε / 4) by positivity])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ia ∈ Finset.range (L + 1), ∑ _ib ∈ Finset.range (L + 1), ∑ _ic ∈ Finset.range (L + 1),
          ((C_box + 2 * C_1d) * x ^ ((8 : ℝ) / 9 + ε / 4)) :=
        Finset.sum_le_sum fun ia hia => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ib hib => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ic hic => hper_box ia hia ib hib ic hic))
    _ = (((L + 1 : ℕ) : ℝ) ^ 3) * (C_box + 2 * C_1d) * x ^ ((8 : ℝ) / 9 + ε / 4) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Bfi47Scs
