import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad.L14
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Bad.L5
import Conjectures.Goldbach.KcTargetThm16Interval.Defs

/-! Bad-state removal, part L69: fiber counts, summation and final numerics.

Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2 (Minor/Bad/L69.lean) for
Karalis-Cleveland Zenodo v4 (Section 17.1-17.2 Step 2, Proposition 10.3(i)): mark
exponent threshold 50 * (2*k*ι + E + 4*C + 3*A₀ + 3), test (G1#), and M * N₀ ≤ H. -/

namespace KcThm16.BadB

open KcThm16

open scoped BigOperators

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}

/-! Region L6 -/

-- Self-contained helpers (solver 1): the j0 window lemma for a cell of width 1/G.
namespace S1PrepJ0

/-- Over a cell `[i/G, (i+1)/G]` with `|j1| ≤ G`, the integers `j0` for which
`j0 + j1 * r` lands in `[1/16, 16]` for some `r` in the cell lie in a window
`[lo, lo + 17]` of at most 18 integers. -/
theorem s1_j0_window (G : ℕ) (hG : 1 ≤ G) (j1 : ℤ) (hj1 : |j1| ≤ (G : ℤ)) (i : ℕ) :
    ∃ lo : ℤ, ∀ j0 : ℤ,
      (∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        1 / 16 ≤ (j0 : ℝ) + (j1 : ℝ) * r ∧ (j0 : ℝ) + (j1 : ℝ) * r ≤ 16) →
      lo ≤ j0 ∧ j0 ≤ lo + 17 := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  set x : ℝ := -((j1 : ℝ) * ((i : ℝ) / G)) with hx
  refine ⟨⌈x - 15 / 16⌉, ?_⟩
  intro j0 ⟨r, hr1, hr2, hlo, hhi⟩
  have hj1R : |(j1 : ℝ)| ≤ (G : ℝ) := by exact_mod_cast hj1
  have hj1a : -(G : ℝ) ≤ (j1 : ℝ) := (abs_le.mp hj1R).1
  have hj1b : (j1 : ℝ) ≤ (G : ℝ) := (abs_le.mp hj1R).2
  set d : ℝ := r - (i : ℝ) / G with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hGd : (G : ℝ) * d ≤ 1 := by
    have h1 : r * G ≤ (i : ℝ) + 1 := (le_div_iff₀ hGpos).mp hr2
    have h2 : (i : ℝ) / G * G = i := div_mul_cancel₀ _ hGpos.ne'
    rw [hd]; nlinarith
  have hu : (j1 : ℝ) * d ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hj1b hd0]
  have hl : -1 ≤ (j1 : ℝ) * d := by nlinarith [mul_le_mul_of_nonneg_right hj1a hd0]
  have hsplit : (j1 : ℝ) * r = -x + (j1 : ℝ) * d := by rw [hx, hd]; ring
  have hj0lo : x - 15 / 16 ≤ (j0 : ℝ) := by rw [hsplit] at hlo; linarith
  have hj0hi : (j0 : ℝ) ≤ x + 17 := by rw [hsplit] at hhi; linarith
  constructor
  · exact Int.ceil_le.mpr hj0lo
  · have hc : x - 15 / 16 ≤ ((⌈x - 15 / 16⌉ : ℤ) : ℝ) := Int.le_ceil _
    have hlt : (j0 : ℝ) < ((⌈x - 15 / 16⌉ + 18 : ℤ) : ℝ) := by
      push_cast; linarith
    have := (Int.cast_lt (R := ℝ)).mp hlt
    omega

/-- Cardinality form: any finset of integers `j0` satisfying the cell condition
has at most 18 elements. -/
theorem s1_j0_card_le (G : ℕ) (hG : 1 ≤ G) (j1 : ℤ) (hj1 : |j1| ≤ (G : ℤ)) (i : ℕ)
    (S : Finset ℤ)
    (hS : ∀ j0 ∈ S, ∃ r : ℝ, (i : ℝ) / G ≤ r ∧ r ≤ ((i : ℝ) + 1) / G ∧
        1 / 16 ≤ (j0 : ℝ) + (j1 : ℝ) * r ∧ (j0 : ℝ) + (j1 : ℝ) * r ≤ 16) :
    S.card ≤ 18 := by
  obtain ⟨lo, hlo⟩ := s1_j0_window G hG j1 hj1 i
  have hsub : S ⊆ Finset.Icc lo (lo + 17) := by
    intro j0 hj0
    exact Finset.mem_Icc.mpr (hlo j0 (hS j0 hj0))
  calc S.card ≤ (Finset.Icc lo (lo + 17)).card := Finset.card_le_card hsub
    _ = 18 := by rw [Int.card_Icc]; omega

end S1PrepJ0

-- For |j1| ≤ G a cell of width 1/G meets the window j0 + j1 r ∈ [1/16, 16] for at most 18 values j0.
open Classical in
theorem L6_j0_count (s : Finset ℤ) (j₁ : ℤ) (G i : ℕ) (hG : 1 ≤ G) (hj₁ : |j₁| ≤ (G : ℤ)) :
    (s.filter (fun j₀ : ℤ => ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16)).card ≤ 18 := by
  classical
  apply S1PrepJ0.s1_j0_card_le G hG j₁ hj₁ i
  intro j0 hj0
  rw [Finset.mem_filter] at hj0
  exact hj0.2


/-! Region L7 -/

theorem L7_card_le_of_abs {β : Type*} {s t : Finset β} {X m e : ℝ} (hX : 0 < X)
    (h : |(t.card : ℝ) / X - m| ≤ e) (hst : s ⊆ t) : (s.card : ℝ) ≤ X * (m + e) := by
  have h1 : (t.card : ℝ) / X ≤ m + e := by linarith [le_abs_self ((t.card : ℝ) / X - m)]
  have h2 : (t.card : ℝ) ≤ X * (m + e) := by
    rw [div_le_iff₀ hX] at h1; linarith
  have h3 : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  linarith

theorem L7_prod_inv_succ_le (S : ℕ) (hS : Squarefree S) :
    ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 / (S : ℝ) := by
  have hprod : ∏ p ∈ S.primeFactors, p = S := Nat.prod_primeFactors_of_squarefree hS
  calc ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
      ≤ ∏ p ∈ S.primeFactors, (1 : ℝ) / (p : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          exact one_div_le_one_div_of_le hp0 (by linarith)
    _ = 1 / (S : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hprod]

-- Per-cell count from the fiber equidistribution statement FiberEquiStmt
-- (A = D*Y*M, B0 = N0, S = c*a, a-range [1,16], b-range [1,2], c-range [i/G, (i+1)/G],
-- 90/π² ≤ 10 and ∏_{p ∣ S} 1/(p+1) ≤ 1/S).
theorem L7a_cell_count (hFib : FiberEquiStmt) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ H₇ : ℕ, 4 ≤ H₇ ∧
      ∀ H : ℕ, H₇ ≤ H → CellProp H δ c₀ C_F := by
  obtain ⟨c₀, C, hc₀, hC, H₀, hH₀, hF⟩ := hFib δ hδ0 hδ1
  refine ⟨c₀, C, hc₀, hC, H₀, hH₀, ?_⟩
  intro H hH D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH
    hline hG hi
  have hH4 : 4 ≤ H := le_trans hH₀ hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHrp : (0 : ℝ) < (H : ℝ) ^ δ := Real.rpow_pos_of_pos hHpos _
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hHrp hM
  have hN₀pos : (0 : ℝ) < N₀ := lt_of_lt_of_le hHrp hN₀
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hA : (H : ℝ) ^ δ ≤ (D : ℝ) * Y * M := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith
    have : (M : ℝ) ≤ (D : ℝ) * Y * M := by nlinarith
    linarith
  have hc1 : 0 < c := Nat.pos_of_ne_zero hcsq.ne_zero
  have ha1 : 0 < a := Nat.pos_of_ne_zero hasq.ne_zero
  have hS1 : 1 ≤ c * a := Nat.mul_pos hc1 ha1
  have hSsq : Squarefree (c * a) := (Nat.squarefree_mul hca).mpr ⟨hcsq, hasq⟩
  have hSH : Nat.Coprime (c * a) H := Nat.Coprime.mul_left hcH haH
  let ap : ℕ → ℤ := fun p => if p ∣ c then 1 else j₀
  let bp : ℕ → ℤ := fun p => if p ∣ c then 0 else j₁
  have hlineF : ∀ p ∈ (c * a).primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p) := by
    intro p hp ⟨h1, h2⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpc : p ∣ c
    · simp only [ap, hpc, ite_true] at h1
      have : p ∣ 1 := by exact_mod_cast h1
      exact hpp.not_dvd_one this
    · simp only [ap, bp, hpc, ite_false] at h1 h2
      have hpa : p ∣ a :=
        ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
      exact hline p (Nat.mem_primeFactors.mpr ⟨hpp, hpa, hasq.ne_zero⟩) ⟨h1, h2⟩
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hc₁ : (0 : ℝ) ≤ (i : ℝ) / G := by positivity
  have hc₁₂ : (i : ℝ) / G ≤ ((i : ℝ) + 1) / G :=
    div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : ((i : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i + 1 ≤ G := hi
    exact_mod_cast this
  have h := hF H hH ((D : ℝ) * Y * M) (N₀ : ℝ) hA hN₀ hHDYMN (c * a) hS1 hSsq hSH hcaH
    ap bp hlineF 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) le_rfl (by norm_num) le_rfl
    le_rfl (by norm_num) le_rfl hc₁ hc₁₂ hc₂
  have hAB : (0 : ℝ) < (D : ℝ) * Y * M * N₀ := by positivity
  refine (L7_card_le_of_abs hAB h ?_).trans ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨htH, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd, hgcd, hcx, hax, hr1, hr2⟩ := ht
    have hM1 : 0 < M := Nat.cast_pos.mp hMpos
    have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    refine ⟨⟨htH, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [Nat.ceil_le]
      have : ((D * Y * M : ℕ) : ℝ) ≤ t.2.1 := by exact_mod_cast hx1
      push_cast at this; linarith
    · apply Nat.le_floor
      have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
      push_cast at this; linarith
    · rw [Nat.ceil_le]
      have : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
      linarith
    · apply Nat.le_floor
      have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
      push_cast at this; linarith
    · set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) with hz
      have : NeZero t.2.1 := ⟨hxpos.ne'⟩
      have hyz : (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z := by
        rw [hz, Int.mul_ediv_cancel' hdvd]; ring
      have hcop : Nat.Coprime t.2.1 z.natAbs := by
        rw [Int.gcd_eq_natAbs] at hgcd
        simpa using hgcd
      have hunit : IsUnit ((z : ZMod t.2.1)) := by
        have hic : IsCoprime (t.2.1 : ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
        obtain ⟨u, v, huv⟩ := hic
        apply IsUnit.of_mul_eq_one (v : ZMod t.2.1)
        have := congrArg (fun w : ℤ => (w : ZMod t.2.1)) huv
        push_cast at this
        rw [ZMod.natCast_self, mul_zero, zero_add] at this
        rw [mul_comm]; exact this
      refine ⟨z, hyz, hcop, ((z : ZMod t.2.1)⁻¹).val, ZMod.val_lt _, ?_, ?_, ?_, ?_⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]
      · exact (le_div_iff₀ hxr).mp hr1
      · exact (div_le_iff₀ hxr).mp hr2
      · intro p hp
        by_cases hpc : p ∣ c
        · simp only [ap, bp, hpc, ite_true]
          have : (p : ℤ) ∣ (t.2.1 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpc hcx)
          simpa using this
        · simp only [ap, bp, hpc, ite_false]
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpa : p ∣ a :=
            ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
          exact dvd_trans (Int.natCast_dvd_natCast.mpr hpa) hax
  · refine mul_le_mul_of_nonneg_left ?_ hAB.le
    refine add_le_add ?_ le_rfl
    have hP := L7_prod_inv_succ_le (c * a) hSsq
    have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have hcG : ((i : ℝ) + 1) / G - i / G = 1 / G := by field_simp; ring
    rw [hcG]
    have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
    rw [hca_r] at hP
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
    have har : (0 : ℝ) < a := by exact_mod_cast ha1
    have hpi0 : 0 < Real.pi ^ 2 := by positivity
    have h6 : 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        ≤ 10 * (1 / (G : ℝ)) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hP hP0 (by positivity)
      _ = 10 / ((G : ℝ) * c * a) := by field_simp


theorem L7_CF_nonneg {H : ℕ} {c₀ C_F : ℝ} (hH : 1 ≤ H) (hδ1 : δ ≤ 1) (hc₀ : 0 ≤ c₀)
    (hcell : CellProp H δ c₀ C_F) :
    0 ≤ C_F := by
  by_contra hneg0
  have hneg : C_F < 0 := not_le.mp hneg0
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHc : 0 < (H : ℝ) ^ (-c₀) := Real.rpow_pos_of_pos hHpos _
  set δ' : ℝ := -C_F * (H : ℝ) ^ (-c₀) with hδ
  have hδpos : 0 < δ' := by rw [hδ]; nlinarith
  set G : ℕ := ⌈10 / δ'⌉₊ + 1 with hG
  have hG1 : 1 ≤ G := by omega
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hGr : 10 / δ' < (G : ℝ) := by
    have := Nat.le_ceil (10 / δ')
    rw [hG]; push_cast; linarith
  have hHrp : (H : ℝ) ^ δ ≤ (H : ℝ) := by
    calc (H : ℝ) ^ δ ≤ (H : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 hδ1
      _ = H := Real.rpow_one _
  have h1 := hcell 1 1 H H 1 1 G 0 0 0 le_rfl le_rfl hHrp hHrp (by push_cast; nlinarith)
    squarefree_one squarefree_one (Nat.coprime_one_left 1) (Nat.coprime_one_left H)
    (Nat.coprime_one_left H) (by push_cast; exact Real.one_le_rpow hH1 hc₀) (by simp)
    hG1 (by omega)
  have h10 : 10 / (G : ℝ) < δ' := by
    rw [div_lt_iff₀ hGpos]; rw [div_lt_iff₀ hδpos] at hGr; linarith
  have hneg3 : 10 / (G : ℝ) + C_F * (H : ℝ) ^ (-c₀) < 0 := by rw [hδ] at h10; linarith
  have hHH : (0 : ℝ) < (H : ℝ) * H := by positivity
  have hm := mul_neg_of_pos_of_neg hHH hneg3
  push_cast at h1
  simp only [one_mul, mul_one, one_pow] at h1
  have hc0 := le_trans (Nat.cast_nonneg _) h1
  linarith

theorem L7_card_le_of_cover {β : Type*} (s : Finset β) (I : Finset ℕ) (f : β → ℕ) (b : ℝ)
    (hf : ∀ x ∈ s, f x ∈ I) (hb : ∀ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ I.card * b := by
  rw [Finset.card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ ∑ _i ∈ I, b := Finset.sum_le_sum hb
    _ = I.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
theorem L7b_j0_sum {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ} {c₀ C_F : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) (hC_F0 : 0 ≤ C_F) (hcell : CellProp H δ c₀ C_F)
    (hM_lo : (H : ℝ) ^ δ ≤ (M : ℝ)) (hN₀_lo : (H : ℝ) ^ δ ≤ (N₀ : ℝ))
    (hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (hS : ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    K ≤ L →
    ∀ c ∈ C_set, ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ) ≤
        18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
  intro L zE J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hL2 c hc a ha j₁ hj₁
  have hJp_card : Jp.card = k := hJp.card
  obtain ⟨hcIcc, hcprod⟩ := Finset.mem_filter.mp hc
  obtain ⟨haIcc, haprod⟩ := Finset.mem_filter.mp ha
  obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcIcc
  obtain ⟨haY, ha4⟩ := Finset.mem_Icc.mp haIcc
  obtain ⟨hsq_c, hcop_cH, -, -, -⟩ :=
    prodCard_props (m := J + 1) (c := c) hH hk hJp.sp2 hJp.lo hJp_card hcprod
  obtain ⟨hsq_a, hcop_aH, -, -, -⟩ := activeProd_props (a := a) hH hk hJp haprod
  have hca_nat : c * a ≤ 32 * D * Y ^ 2 := by
    calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
      _ = 32 * D * Y ^ 2 := by ring
  have hca_le : ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ :=
    le_trans (by exact_mod_cast hca_nat) hS
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hHDYMN : (H : ℝ) ≤ (D : ℝ) * Y * M * N₀ := by
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  have hCF : 0 ≤ C_F := hC_F0
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hM1 : 0 < M := by
    have : (0 : ℝ) < M :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _) hM_lo
    exact_mod_cast this
  set Bd : ℝ := (D : ℝ) * Y * M * N₀ *
    (10 / ((G : ℝ) * c * a) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) with hBd
  have hBd0 : 0 ≤ Bd :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hCF (by positivity)) (by positivity)))
  let badI : Finset ℕ := (Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)
  have hNB : NBc c = badI.card := rfl
  let win : ℕ → ℤ → Prop := fun i j₀ => ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧
    r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16
  have key : ∀ j₀ : ℤ,
      (Ncount c a j₁ j₀ : ℝ) ≤ ((badI.filter (fun i => win i j₀)).card : ℝ) * Bd := by
    intro j₀
    by_cases hcond : Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁))
    · refine L7_card_le_of_cover _ _
        (fun t : ℕ × (ℕ × ℕ) => ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊) Bd ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨htmem, -, -, hgood, -, -, -, hw1, hw2⟩ := ht
        have htB := (Finset.mem_product.mp htmem).2
        have hx := (Finset.mem_Icc.mp (Finset.mem_product.mp htB).1).1
        have hxpos : 0 < t.2.1 := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1) hx
        have hxr : (0 : ℝ) < t.2.1 := by exact_mod_cast hxpos
        have : NeZero t.2.1 := ⟨hxpos.ne'⟩
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr1 : r_fib t.1 t.2 < 1 := by
          show ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ)) < 1
          rw [div_lt_one hxr]
          exact_mod_cast ZMod.val_lt _
        set r := r_fib t.1 t.2 with hr
        have hrG0 : 0 ≤ r * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r * G⌋₊ : ℝ) ≤ r * G := Nat.floor_le hrG0
        have hfl2 : r * G < ⌊r * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hiG : ⌊r * G⌋₊ < G := by
          have h' : r * G < G := by nlinarith
          exact (Nat.floor_lt hrG0).mpr h'
        have hlo : (⌊r * G⌋₊ : ℝ) / G ≤ r := by rw [div_le_iff₀ hGpos]; linarith
        have hhi : r ≤ ((⌊r * G⌋₊ : ℝ) + 1) / G := by rw [le_div_iff₀ hGpos]; linarith
        show ⌊r * (G : ℝ)⌋₊ ∈ badI.filter (fun i => win i j₀)
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        exact ⟨⟨hiG, r, hlo, hhi, hr0, hr1, hgood⟩, r, hlo, hhi, hw1, hw2⟩
      · intro i hi
        have hiG : i < G :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        refine le_trans ?_ (hcell D Y M N₀ c a G i j₁ j₀ hD1 hY1 hM_lo hN₀_lo hHDYMN hsq_c hsq_a
          (Nat.Coprime.symm hcond.1) hcop_cH hcop_aH hca_le hcond.2 hG1 hiG)
        refine Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨ht1, hti⟩ := ht
        rw [Finset.mem_filter] at ht1
        obtain ⟨htmem, hfib, hcx, -, -, -, hax, -, -⟩ := ht1
        obtain ⟨hf1, hf2⟩ := hfib
        have hr0 : 0 ≤ r_fib t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrG0 : 0 ≤ r_fib t.1 t.2 * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (⌊r_fib t.1 t.2 * G⌋₊ : ℝ) ≤ r_fib t.1 t.2 * G := Nat.floor_le hrG0
        have hfl2 : r_fib t.1 t.2 * G < ⌊r_fib t.1 t.2 * G⌋₊ + 1 := Nat.lt_floor_add_one _
        have hti' : ⌊r_fib t.1 t.2 * (G : ℝ)⌋₊ = i := hti
        rw [hti'] at hfl1 hfl2
        rw [Finset.mem_filter]
        refine ⟨htmem, hf1, hf2, hcx, hax, ?_, ?_⟩
        · show (i : ℝ) / G ≤ r_fib t.1 t.2
          rw [div_le_iff₀ hGpos]; linarith
        · show r_fib t.1 t.2 ≤ ((i : ℝ) + 1) / G
          rw [le_div_iff₀ hGpos]; linarith
    · have h0 : Ncount c a j₁ j₀ = 0 := by
        show (((Finset.range H) ×ˢ B_D).filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t - ⟨-, -, -, h1, h2, -⟩
        exact hcond ⟨h1, h2⟩
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hBd0
  have hswap : ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (badI.filter (fun i => win i j₀)).card =
      ∑ i ∈ badI, ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ)
      ≤ ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ((badI.filter (fun i => win i j₀)).card : ℝ) * Bd :=
        Finset.sum_le_sum (fun j₀ _ => key j₀)
    _ = (∑ i ∈ badI, (((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter
          (fun j₀ => win i j₀)).card : ℝ)) * Bd := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast hswap
    _ ≤ (∑ _i ∈ badI, (18 : ℝ)) * Bd := by
        refine mul_le_mul_of_nonneg_right ?_ hBd0
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h6 : ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win i j₀)).card ≤ 18 :=
          L6_j0_count (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) j₁ G i hG1 hj₁
        exact_mod_cast h6
    _ = 18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hNB, hBd]; ring

/-! Region L8 -/


open Classical in
theorem L8a_card_facts {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    K ≤ L →
      0 < V ∧
      (∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k) ∧
      ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V ∧
      κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 ∧
      (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) ∧
      (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) ∧
      (∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y) ∧
      (∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y) := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hVj hL2
  have hJp_card := hJp.card
  have hΛ2 := hJp.sp2
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have h4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hVpos : 0 < V := Finset.prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hVj j hj)
  have hact : ∀ a, isActiveProd a →
      Squarefree a ∧ Nat.Coprime a H ∧ (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp T < (a : ℝ) ∧ (a : ℝ) ≤ Real.exp K :=
    fun a ha => activeProd_props hH hk hJp ha
  have hexpL : Real.exp K ≤ (H : ℝ) := by
    calc Real.exp K ≤ Real.exp L := Real.exp_le_exp.mpr hL2
      _ = (H : ℝ) := Real.exp_log hHpos
  have hBcard : ∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k := by
    intro c hc
    obtain ⟨_hcI, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
    have hsub : Bset c ⊆
        (Jp.pi S).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2) := by
      intro b hb
      obtain ⟨hbdiv, hbA, _, _⟩ := Finset.mem_filter.mp hb
      have hbc : b ∣ c := (Nat.mem_divisors.mp hbdiv).1
      obtain ⟨_, f, hf, hb_eq⟩ := Finset.mem_filter.mp hbA
      refine Finset.mem_image.mpr ⟨fun j _ => f j, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro j hj
        have hfj := hf j hj
        have hdvd : f j ∣ c := by
          have h1 : f j ∣ ∏ i ∈ Jp, f i := Finset.dvd_prod_of_mem f hj
          rw [← hb_eq] at h1
          exact h1.trans hbc
        rw [hc_eq] at hdvd
        obtain ⟨j', hj', hdvd'⟩ := prime_dvd_finset_prod hfj.1 hdvd
        obtain ⟨p, hp, hdvdp⟩ := prime_dvd_finset_prod hfj.1 hdvd'
        have hpS := (Finset.mem_powersetCard.mp (hS j' hj')).1 hp
        have hpP := (Finset.mem_filter.mp hpS).2
        have hfp : f j = p := (Nat.prime_dvd_prime_iff_eq hfj.1 hpP.1).mp hdvdp
        by_cases hjj : j = j'
        · subst hjj
          rw [hfp]
          exact hp
        · exfalso
          rw [hfp] at hfj
          exact inInt_disjoint hΛ2 hjj ⟨hfj.2.2.1, hfj.2.2.2⟩ ⟨hpP.2.2.1, hpP.2.2.2⟩
      · show ∏ j ∈ Jp.attach, f j.1 = b
        rw [Finset.prod_attach Jp f]
        exact hb_eq.symm
    calc (Bset c).card
        ≤ ((Jp.pi S).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (Jp.pi S).card := Finset.card_image_le
      _ = ∏ j ∈ Jp, (S j).card := Finset.card_pi _ _
      _ = ∏ _j ∈ Jp, (J + 1) :=
          Finset.prod_congr rfl fun j hj => (Finset.mem_powersetCard.mp (hS j hj)).2
      _ = (J + 1) ^ k := by rw [Finset.prod_const, hJp_card]
  have hAsum : ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V := by
    have hsub : A_Y ⊆
        (Jp.pi P_j).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2) := by
      intro a ha
      obtain ⟨_, f, hf, ha_eq⟩ := Finset.mem_filter.mp ha
      have hpr := hact a ⟨f, hf, ha_eq⟩
      have ha_pos : 0 < a := Nat.pos_of_ne_zero hpr.1.ne_zero
      refine Finset.mem_image.mpr ⟨fun j _ => f j, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hf j hj).1.one_lt.le, ?_⟩, hf j hj⟩
        have hdvd : f j ∣ a := by
          have h1 : f j ∣ ∏ i ∈ Jp, f i := Finset.dvd_prod_of_mem f hj
          rw [← ha_eq] at h1
          exact h1
        have hle : f j ≤ a := Nat.le_of_dvd ha_pos hdvd
        have hle' : (f j : ℝ) ≤ (H : ℝ) :=
          le_trans (by exact_mod_cast hle) (hpr.2.2.2.2.trans hexpL)
        exact_mod_cast hle'
      · show ∏ j ∈ Jp.attach, f j.1 = a
        rw [Finset.prod_attach Jp f]
        exact ha_eq.symm
    calc ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ (Jp.pi P_j).image (fun g : (∀ j ∈ Jp, ℕ) => ∏ j ∈ Jp.attach, g j.1 j.2),
            (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ g ∈ Jp.pi P_j, (1 : ℝ) / ((∏ j ∈ Jp.attach, g j.1 j.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ g ∈ Jp.pi P_j, ∏ j ∈ Jp.attach, (1 : ℝ) / ((g j.1 j.2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Nat.cast_prod]
          simp only [one_div]
          rw [Finset.prod_inv_distrib]
      _ = ∏ j ∈ Jp, ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ) :=
          (Finset.prod_sum Jp P_j (fun _ p => (1 : ℝ) / (p : ℝ))).symm
  have hκ : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := by
    have h := prodCard_sum_inv_le (H := H) (k := k) (m := J + 1) (N := 8 * D * Y)
      hJp.sp2 hJp_card
    have h' : ((Nat.factorial (J + 1) : ℝ) ^ k) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤
        V ^ (J + 1) := h
    have hVp : 0 < V ^ (J + 1) := pow_pos hVpos _
    calc κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)
        = (((Nat.factorial (J + 1) : ℝ) ^ k) * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ)) / V ^ (J + 1) := by
          simp only [κ_J]
          ring
      _ ≤ V ^ (J + 1) / V ^ (J + 1) := by gcongr
      _ = 1 := div_self hVp.ne'
  have hCcard : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := by
    have h : C_set.card ≤ 8 * D * Y := by
      calc C_set.card ≤ (Finset.Icc 1 (8 * D * Y)).card := Finset.card_filter_le _ _
        _ = 8 * D * Y := by rw [Nat.card_Icc]; omega
    exact_mod_cast h
  have hAcard : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := by
    have h : A_Y.card ≤ 4 * Y := by
      calc A_Y.card ≤ (Finset.Icc Y (4 * Y)).card := Finset.card_filter_le _ _
        _ = 4 * Y + 1 - Y := Nat.card_Icc _ _
        _ ≤ 4 * Y := by omega
    exact_mod_cast h
  have hCprops : ∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y := by
    intro c hc
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hcI
    obtain ⟨hsq, hcop, _⟩ := prodCard_props (H := H) (k := k) (m := J + 1) (c := c)
      hH hk hJp.sp2 hJp.lo hJp_card hcP
    exact ⟨hsq, hcop, h1, h2⟩
  have hAprops : ∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y := by
    intro a ha
    obtain ⟨haI, haP⟩ := Finset.mem_filter.mp ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hsq, hcop, _⟩ := hact a haP
    exact ⟨hsq, hcop, h1, h2⟩
  exact ⟨hVpos, hBcard, hAsum, hκ, hCcard, hAcard, hCprops, hAprops⟩

theorem L8_aux_sum (C : Finset ℕ) (Bs : ℕ → Finset ℕ) (A : Finset ℕ)
    (inner : ℕ → ℕ → ℕ → ℝ) (κ Kb NB X G V P Q D Y CF Z Hc : ℝ)
    (hκ0 : 0 ≤ κ) (hKb0 : 0 ≤ Kb) (hNB0 : 0 ≤ NB) (hX0 : 0 ≤ X) (hG0 : 0 < G) (hV0 : 0 < V)
    (hQ0 : 0 ≤ Q) (hD0 : 0 ≤ D) (hY0 : 0 ≤ Y) (hE0 : 0 ≤ CF * Z * Hc)
    (hCpos : ∀ c ∈ C, (0 : ℝ) < (c : ℝ)) (hApos : ∀ a ∈ A, (0 : ℝ) < (a : ℝ))
    (hinner : ∀ c ∈ C, ∀ b ∈ Bs c, ∀ a ∈ A,
      inner c b a ≤ Kb * 18 * NB * X * (10 / (G * (c : ℝ) * (a : ℝ)) + CF * Z * Hc))
    (hBs : ∀ c ∈ C, ((Bs c).card : ℝ) ≤ Q)
    (hAsum : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ V)
    (hκsum : κ * ∑ c ∈ C, (1 : ℝ) / (c : ℝ) ≤ 1)
    (hCc : (C.card : ℝ) ≤ 8 * D * Y) (hAc : (A.card : ℝ) ≤ 4 * Y)
    (hKbQ : Kb * Q = P / V) :
    κ * ∑ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      X * (180 * P * (NB / G) + κ * (32 * D * Y ^ 2) * P / V * 18 * NB * CF * Z * Hc) := by
  have hW0 : 0 ≤ Kb * 18 * NB * X := by positivity
  have hWE : 0 ≤ Kb * 18 * NB * X * (CF * Z * Hc) := mul_nonneg hW0 hE0
  have hcb : ∀ c ∈ C, ∀ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
        4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
    intro c hc b hb
    have hc0 := hCpos c hc
    have hc1 : 0 ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) := by positivity
    calc ∑ a ∈ A, inner c b a
        ≤ ∑ a ∈ A, (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * (1 / (a : ℝ)) +
            Kb * 18 * NB * X * (CF * Z * Hc)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          refine (hinner c hc b hb a ha).trans (le_of_eq ?_)
          ring
      _ = Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) +
            (A.card : ℝ) * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by
          gcongr
  have hc_sum : ∀ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a ≤
      Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
        Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by
    intro c hc
    have hc0 := hCpos c hc
    have hT0 : 0 ≤ Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
        4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)) := by positivity
    calc ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a
        ≤ ∑ b ∈ Bs c, (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) :=
          Finset.sum_le_sum fun b hb => hcb c hc b hb
      _ = ((Bs c).card : ℝ) * (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * (Kb * 18 * NB * X * 10 / G * (1 / (c : ℝ)) * V +
            4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) :=
          mul_le_mul_of_nonneg_right (hBs c hc) hT0
      _ = Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
            Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by ring
  have hQ1 : 0 ≤ Q * (Kb * 18 * NB * X * 10 / G * V) := by positivity
  have hQ2 : 0 ≤ Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc))) := by positivity
  have hKbQV : Kb * Q * V = P := by
    rw [hKbQ]
    field_simp
  calc κ * ∑ c ∈ C, ∑ b ∈ Bs c, ∑ a ∈ A, inner c b a
      ≤ κ * ∑ c ∈ C, (Q * (Kb * 18 * NB * X * 10 / G * V) * (1 / (c : ℝ)) +
          Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc_sum) hκ0
    _ = Q * (Kb * 18 * NB * X * 10 / G * V) * (κ * ∑ c ∈ C, (1 : ℝ) / (c : ℝ)) +
          κ * (C.card : ℝ) * (Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Q * (Kb * 18 * NB * X * 10 / G * V) * 1 +
          κ * (8 * D * Y) * (Q * (4 * Y * (Kb * 18 * NB * X * (CF * Z * Hc)))) := by
        gcongr
    _ = (Kb * Q * V) * (180 * NB * X / G) +
          κ * (32 * D * Y ^ 2) * (Kb * Q) * (18 * NB * X * (CF * Z * Hc)) := by
        ring
    _ = P * (180 * NB * X / G) +
          κ * (32 * D * Y ^ 2) * (P / V) * (18 * NB * X * (CF * Z * Hc)) := by
        rw [hKbQV, hKbQ]
    _ = X * (180 * P * (NB / G) + κ * (32 * D * Y ^ 2) * P / V * 18 * NB * CF * Z * Hc) := by
        ring

open Classical in
theorem L8_sum {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ} {c₀ C_F : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hA₀ : 0 < A₀)
    (hc₀ : 0 < c₀) (hC_F : 0 < C_F) (hcell : CellProp H δ c₀ C_F)
    (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hG1 : 1 ≤ G)
    (hM_lo : (H : ℝ) ^ δ ≤ (M : ℝ)) (hN₀_lo : (H : ℝ) ^ δ ≤ (N₀ : ℝ))
    (hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := (Finset.Ioc N₁ N₂).filter
      (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
    let M_arc : Set ℝ :=
      {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
        ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
          Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
    let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
      (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let goodState := fun (c : ℕ) (r : ℝ) =>
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
      (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := Λ i_star
        let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
        let V_out := ∏ j ∈ Jp \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    let NBc := fun c : ℕ => ((Finset.range G).filter (fun i : ℕ =>
      ∃ r : ℝ, (i : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((i : ℝ) + 1) / (G : ℝ) ∧ 0 ≤ r ∧ r < 1 ∧
        ¬ goodState c r)).card
    MH H k Λ Jp T K →
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j) →
    K ≤ L →
    (Y : ℝ) ≤ Real.exp K →
    ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) →
    ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ →
      RS ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * PhiB H k J Y D G T K A₀ c₀ C_F V κ_J := by
  intro L z J inInt P_j V_j V isActiveProd isProdCard A_Y I_M I_N M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS NBc
    hJp hVj hL2 hYexp hG hS
  have h8a := L8a_card_facts (H := H) (k := k) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH hk hY1 hD1 hJp hVj hL2
  have hVpos : 0 < V := h8a.1
  have hBcard : ∀ c ∈ C_set, (Bset c).card ≤ (J + 1) ^ k := h8a.2.1
  have hAsum : ∑ a ∈ A_Y, (1 : ℝ) / (a : ℝ) ≤ V := h8a.2.2.1
  have hκsum : κ_J * ∑ c ∈ C_set, (1 : ℝ) / (c : ℝ) ≤ 1 := h8a.2.2.2.1
  have hCcard : (C_set.card : ℝ) ≤ 8 * (D : ℝ) * (Y : ℝ) := h8a.2.2.2.2.1
  have hAcard : (A_Y.card : ℝ) ≤ 4 * (Y : ℝ) := h8a.2.2.2.2.2.1
  have hCprops : ∀ c ∈ C_set, Squarefree c ∧ Nat.Coprime c H ∧ 1 ≤ c ∧ c ≤ 8 * D * Y :=
    h8a.2.2.2.2.2.2.1
  have hAprops : ∀ a ∈ A_Y, Squarefree a ∧ Nat.Coprime a H ∧ Y ≤ a ∧ a ≤ 4 * Y :=
    h8a.2.2.2.2.2.2.2
  have h3 : ∀ b a : ℕ, ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) :=
    L3c_sum_kb (H := H) (k := k) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hA₀ hH hY1 hVpos
  have h5 : ∀ c ∈ C_set, (NBc c : ℝ) ≤ NBmaxB k J Y D G T K :=
    L5_bad_cells (H := H) (k := k) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hH hk hY1 hD1 hG1 hJp hVj hL2 hYexp
  have h7 : ∀ c ∈ C_set, ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Ncount c a j₁ j₀ : ℝ) ≤
        18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
            C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) :=
    L7b_j0_sum (H := H) (k := k) (ι := ι) (ζ := ζ) (A₀ := A₀) (η := η) (ψ := ψ)
      (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
      (D := D) (G := G) hH hk hY1 hD1 hG1 hC_F.le hcell hM_lo hN₀_lo hHYMN hS hJp hL2
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hLA : (0 : ℝ) ≤ L ^ (3 * A₀) := Real.rpow_nonneg hLpos.le _
  have hNB0 : 0 ≤ NBmaxB k J Y D G T K := by
    unfold NBmaxB
    positivity
  have hX0 : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hκ0 : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hQ0 : (0 : ℝ) < ((J + 1 : ℝ) ^ k) := by positivity
  have hKb0 : 0 ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) := by positivity
  have hKbQ : (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * ((J + 1 : ℝ) ^ k) =
      (1 + 176 * L ^ (3 * A₀)) / V := by
    field_simp
  have hGn : 10 * D * Y ≤ G := by exact_mod_cast hG
  have hHc0 : (0 : ℝ) ≤ (H : ℝ) ^ (-c₀) := by positivity
  have hE0 : 0 ≤ C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
  have hCpos : ∀ c ∈ C_set, (0 : ℝ) < (c : ℝ) := by
    intro c hc
    have h1 := (hCprops c hc).2.2.1
    exact_mod_cast h1
  have hApos : ∀ a ∈ A_Y, (0 : ℝ) < (a : ℝ) := by
    intro a ha
    have h1 := (hAprops a ha).2.2.1
    have h2 : 1 ≤ a := le_trans hY1 h1
    exact_mod_cast h2
  have hBs : ∀ c ∈ C_set, ((Bset c).card : ℝ) ≤ ((J + 1 : ℝ) ^ k) := by
    intro c hc
    have h1 := hBcard c hc
    exact_mod_cast h1
  have hinner : ∀ c ∈ C_set, ∀ b ∈ Bset c, ∀ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NBmaxB k J Y D G T K *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by
    intro c hc b hb a ha
    have hc8 := (hCprops c hc).2.2.2
    have ha4 := (hAprops a ha).2.2.2
    have hc0 := hCpos c hc
    have ha0 := hApos a ha
    have hlt2D : c / b < 2 * D := (Finset.mem_filter.mp hb).2.2.2
    have hca : ((c * a : ℕ) : ℝ) ^ 5 ≤ (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 := by
      have h1 : c * a ≤ 32 * D * Y ^ 2 := by
        calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
          _ = 32 * D * Y ^ 2 := by ring
      have h2 : ((c * a : ℕ) : ℝ) ≤ 32 * (D : ℝ) * (Y : ℝ) ^ 2 := by exact_mod_cast h1
      exact pow_le_pow_left₀ (by positivity) h2 5
    have hb1 : (0 : ℝ) ≤ 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
        C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
    have hb2 : 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) ≤
        10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by
      have h1 := mul_le_mul_of_nonneg_left hca hC_F.le
      have h2 := mul_le_mul_of_nonneg_right h1 hHc0
      linarith
    have hb3 : (0 : ℝ) ≤ 10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
        C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := le_trans hb1 hb2
    have hNBX : (0 : ℝ) ≤ 18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hNB0) hX0
    calc ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
          ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
        = ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
              (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            (18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hkb0 : 0 ≤ kb b a m := by
            show 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
              ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
            have hif : (0 : ℝ) ≤ (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hkb0
          have hm' := Finset.mem_Icc.mp hm
          have hmabs : |m| ≤ 5 * (Y : ℤ) := abs_le.mpr ⟨hm'.1, hm'.2⟩
          have hd : ((c / b : ℕ) : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hlt2D.le
          have hj1 : |((c / b : ℕ) : ℤ) * m| ≤ (G : ℤ) := by
            rw [abs_mul, Nat.abs_cast]
            calc ((c / b : ℕ) : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
                  mul_le_mul hd hmabs (abs_nonneg _) (by positivity)
              _ = ((10 * D * Y : ℕ) : ℤ) := by push_cast; ring
              _ ≤ (G : ℤ) := by exact_mod_cast hGn
          refine (h7 c hc a ha _ hj1).trans ?_
          have hNBc := h5 c hc
          calc 18 * (NBc c : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))
              ≤ 18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
                refine mul_le_mul_of_nonneg_right ?_ hb1
                refine mul_le_mul_of_nonneg_right ?_ hX0
                linarith
            _ ≤ 18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                  C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) :=
                mul_le_mul_of_nonneg_left hb2 hNBX
      _ = (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m) *
            (18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          rw [Finset.sum_mul]
      _ ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) *
            (18 * NBmaxB k J Y D G T K * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
          mul_le_mul_of_nonneg_right (h3 b a) (mul_nonneg hNBX hb3)
      _ = (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NBmaxB k J Y D G T K *
            ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by ring
  have key := L8_aux_sum C_set Bset A_Y
    (fun c b a => ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ))
    κ_J ((1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V)) (NBmaxB k J Y D G T K)
    ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) (G : ℝ) V (1 + 176 * L ^ (3 * A₀))
    ((J + 1 : ℝ) ^ k) (D : ℝ) (Y : ℝ) C_F ((32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5) ((H : ℝ) ^ (-c₀))
    hκ0 hKb0 hNB0 hX0 hG0 hVpos hQ0.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE0
    hCpos hApos hinner hBs hAsum hκsum hCcard hAcard hKbQ
  exact key

/-! Region L9 -/

theorem L9_of_eventually {P : ℝ → Prop} (h : ∀ᶠ L in Filter.atTop, P L) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H → P (Real.log (H : ℝ)) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 4 ⌈Real.exp L₀⌉₊, le_max_left _ _, fun H hH => hL₀ _ ?_⟩
  have h1 : Real.exp L₀ ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.exp_pos _) h1
  exact (Real.le_log_iff_exp_le hHpos).2 h1

theorem L9_ev_small (C p a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ L : ℝ in Filter.atTop, C * (L ^ p * Real.exp (-b * L ^ a)) ≤ 1 / 2 := by
  have h1 : Filter.Tendsto (fun L : ℝ => L ^ a) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop ha
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / a) b hb).comp h1).const_mul C
  rw [mul_zero] at h2
  have h4 := (tendsto_order.1 h2).2 (1 / 2) (by norm_num)
  filter_upwards [h4, Filter.eventually_gt_atTop 0] with L hL hL0
  have hL' : C * ((L ^ a) ^ (p / a) * Real.exp (-b * L ^ a)) < 1 / 2 := hL
  rw [← Real.rpow_mul hL0.le, mul_div_cancel₀ _ ha.ne'] at hL'
  exact hL'.le

theorem L9_phi_alg {P Q G X W κ V S Hm Hc E1 E2 CF e18 eK eS : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hHc1 : 1 ≤ Hc) (hHcG : Hc ≤ G) (hG2 : G ≤ Hc + 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1030 * Q * E1) (hX2 : X ≤ 1030 * Q)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 100 * Q * e18) (he18 : 1 ≤ e18) (he18E : e18 ≤ Hc * E2)
    (hHm : Hm * (Hc * Hc) = 1) (hκ : 0 ≤ κ) (hV : 0 < V) (hκV : κ / V ≤ eK)
    (hS0 : 0 ≤ S) (hS : S ≤ eS) (hCF : 0 ≤ CF) (hE2 : 0 ≤ E2)
    (hprod : eK * eS ^ 6 * e18 ≤ Hc * E2) :
    180 * P * ((G * X + W) / G) + κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm ≤
      P * Q * (185400 * E1 + (18000 + 38880 * CF) * E2) := by
  have hHc0 : 0 < Hc := by linarith
  have hG0 : 0 < G := by linarith
  have hHcc : 0 < Hc * Hc := mul_pos hHc0 hHc0
  have hHm' : Hm = 1 / (Hc * Hc) := by
    rw [eq_div_iff hHcc.ne']; exact hHm
  have hHm0 : 0 ≤ Hm := by rw [hHm']; positivity
  have he180 : 0 ≤ e18 := by linarith
  -- first term
  have h1 : (G * X + W) / G ≤ 1030 * Q * E1 + 100 * Q * E2 := by
    have hWG : W / G ≤ 100 * Q * E2 := by
      rw [div_le_iff₀ hG0]
      calc W ≤ 100 * Q * e18 := hW1
        _ ≤ 100 * Q * (Hc * E2) := by gcongr
        _ ≤ 100 * Q * (G * E2) := by gcongr
        _ = 100 * Q * E2 * G := by ring
    have hsplit : (G * X + W) / G = X + W / G := by
      rw [add_div, mul_div_cancel_left₀ _ hG0.ne']
    rw [hsplit]; linarith
  -- NB * Hm
  have h2 : (G * X + W) * Hm ≤ 2160 * Q * e18 / Hc := by
    have hGX : G * X ≤ (Hc + 1) * (1030 * Q) := mul_le_mul hG2 hX2 hX0 (by linarith)
    have ha : Q ≤ Q * Hc := le_mul_of_one_le_right hQ hHc1
    have hb : Q * Hc ≤ Q * Hc * e18 := le_mul_of_one_le_right (mul_nonneg hQ hHc0.le) he18
    have hc : Q * e18 ≤ Q * e18 * Hc := le_mul_of_one_le_right (mul_nonneg hQ he180) hHc1
    have hNB' : G * X + W ≤ 2160 * Q * e18 * Hc := by nlinarith
    rw [hHm', mul_one_div, div_le_div_iff₀ hHcc hHc0]
    calc (G * X + W) * Hc ≤ (2160 * Q * e18 * Hc) * Hc := mul_le_mul_of_nonneg_right hNB' hHc0.le
      _ = 2160 * Q * e18 * (Hc * Hc) := by ring
  -- second term
  have h3 : κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm ≤ 38880 * CF * P * Q * E2 := by
    have hrw : κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm =
        18 * CF * P * (κ / V) * S ^ 6 * ((G * X + W) * Hm) := by ring
    have hS6 : S ^ 6 ≤ eS ^ 6 := pow_le_pow_left₀ hS0 hS 6
    have heK0 : 0 ≤ eK := le_trans (div_nonneg hκ hV.le) hκV
    have hNBH0 : 0 ≤ (G * X + W) * Hm := by positivity
    rw [hrw]
    calc 18 * CF * P * (κ / V) * S ^ 6 * ((G * X + W) * Hm)
        ≤ 18 * CF * P * eK * eS ^ 6 * (2160 * Q * e18 / Hc) := by gcongr
      _ = 38880 * CF * P * Q * (eK * eS ^ 6 * e18) / Hc := by ring
      _ ≤ 38880 * CF * P * Q * (Hc * E2) / Hc := by gcongr 38880 * CF * P * Q * ?_ / Hc
      _ = 38880 * CF * P * Q * E2 := by field_simp
  calc 180 * P * ((G * X + W) / G) + κ * S * P / V * 18 * (G * X + W) * CF * S ^ 5 * Hm
      ≤ 180 * P * (1030 * Q * E1 + 100 * Q * E2) + 38880 * CF * P * Q * E2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
    _ = P * Q * (185400 * E1 + (18000 + 38880 * CF) * E2) := by ring

theorem L9_ev_pow (C a b : ℝ) (hab : a < b) :
    ∀ᶠ L : ℝ in Filter.atTop, C * L ^ a ≤ L ^ b := by
  have h := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < b - a)).eventually_ge_atTop C
  filter_upwards [h, Filter.eventually_gt_atTop 0] with L hL hL0
  have e : L ^ b = L ^ (b - a) * L ^ a := by rw [← Real.rpow_add hL0]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)

-- Choice of H₀ for polylog marks: all numeric side conditions and the final smallness of PhiB.
set_option maxHeartbeats 2000000 in
theorem L9_choose {θ₂ ϱ A₀ C E c₀ C_F B₀ : ℝ} {k : ℕ} (hθ₂ : 0 < θ₂) (hι : 0 < ι)
    (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀)
    (hk : 1 ≤ k) (hC : 0 < C) (hE : 0 < E) (hc₀ : 0 < c₀) (hC_F : 0 < C_F)
    (hB₀ : 50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ ι⌋₊
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ∧
      ∀ T K : ℝ, B₀ * Real.log L ≤ T → 0 ≤ K → K ≤ 7 / 3 * L ^ θ₂ →
      ∀ Y D : ℕ, 1 ≤ Y → Real.exp T / 4 ≤ (Y : ℝ) → (Y : ℝ) ≤ Real.exp K →
        1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ ∧
        ((10 * D * Y : ℕ) : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) ∧
        ∀ (G : ℕ) (V κ : ℝ), (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) → (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 →
          ((1 : ℝ) / 30) ^ k ≤ V → 0 ≤ κ →
          κ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) →
          2 * (L ^ C * L ^ C) ^ 2 * PhiB H k J Y D G T K A₀ c₀ C_F V κ ≤ 1 / L ^ E := by
  obtain ⟨Kc, hKdef⟩ : ∃ Kc : ℝ, Kc = 17 * (k : ℝ) + 96 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 4 * C + 3 * A₀ + 2 * (k : ℝ) * ι + E := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (ϱ - ι) / (2 * ι) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; apply div_pos <;> linarith
  have hιs : ι * (1 + s) < ϱ := by
    rw [hsdef, mul_add, mul_one, mul_div_assoc', mul_comm ι (ϱ - ι),
      mul_div_mul_right _ _ hι.ne']
    linarith
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * 185400 :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ,
      C₂ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (18000 + 38880 * C_F) := ⟨_, rfl⟩
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ^ (1 : ℝ) ∧ 7 / 3 * L ^ θ₂ ≤ L ^ ϱ ∧
      4 * L ^ ι ≤ L ^ ϱ ∧ 14 / 3 * L ^ (ι + θ₂) ≤ L ^ ϱ ∧
      2 ^ (1 + s) / s * L ^ (ι * (1 + s)) ≤ L ^ ϱ ∧ 15 * L ^ ι ≤ L ^ ϱ ∧
      (4 * Kc / c₀) * L ^ ϱ ≤ L ^ (1 : ℝ) ∧ 32 ≤ L ^ ϱ ∧
      C₁ * L ^ (-(3 : ℝ)) ≤ 1 / 2 ∧
      C₂ * (L ^ p * Real.exp (-(c₀ / 4) * L ^ (1 : ℝ))) ≤ 1 / 2 := by
    have e0 := Filter.eventually_ge_atTop (Real.exp 20)
    have e1 := L9_ev_pow (7 / 3) θ₂ 1 (by linarith)
    have e2 := L9_ev_pow (7 / 3) θ₂ ϱ (by linarith)
    have e3 := L9_ev_pow 4 ι ϱ (by linarith)
    have e4 := L9_ev_pow (14 / 3) (ι + θ₂) ϱ (by linarith)
    have e5 := L9_ev_pow (2 ^ (1 + s) / s) (ι * (1 + s)) ϱ hιs
    have e6 := L9_ev_pow 15 ι ϱ (by linarith)
    have e7 := L9_ev_pow (4 * Kc / c₀) ϱ 1 hϱ1
    have e8 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ϱ)).eventually_ge_atTop 32
    have e9 := L9_ev_pow (2 * C₁) (-(3 : ℝ)) 0 (by norm_num)
    have e10 := L9_ev_small C₂ p 1 (c₀ / 4) one_pos (by positivity)
    filter_upwards [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with L h0 h1 h2 h3 h4 h5 h6
      h7 h8 h9 h10
    rw [Real.rpow_zero] at h9
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, h10⟩
  obtain ⟨H₉, hH₉4, hall⟩ := L9_of_eventually hev
  refine ⟨H₉, hH₉4, fun H hH => ?_⟩
  obtain ⟨h20, hθL, hθr, hιr, hιθr, hfacr, h15r, hKcr, hr32, hmain, herr⟩ := hall H hH
  clear hall hev
  rw [Real.rpow_one] at hθL hKcr herr
  have hH4 : 4 ≤ H := hH₉4.trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 (by omega)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  dsimp only
  unfold PhiB NBmaxB
  set L := Real.log (H : ℝ) with hLdef
  set J := ⌊L ^ ι⌋₊ with hJdef
  set r := L ^ ϱ with hrdef
  have h20' : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hJι : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι.le
  clear_value L J r
  refine ⟨h20, hθL, ?_⟩
  intro T K hT hK0 hKθ Y D hY1 hYlo hYhi hD1 hDhi
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hB0 : 0 ≤ B₀ := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hT0 : 0 ≤ T := le_trans (mul_nonneg hB0 hlogL) hT
  have hr0 : 0 ≤ r := by linarith
  have hKr : K ≤ r := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.2 hY1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2); nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 hexp2
  have hlogY : Real.log Y ≤ K := (Real.log_le_iff_le_exp hYpos).2 hYhi
  have hJK : (J : ℝ) * K ≤ 7 / 3 * L ^ (ι + θ₂) := by
    calc (J : ℝ) * K ≤ L ^ ι * (7 / 3 * L ^ θ₂) := mul_le_mul hJι hKθ hK0 (by positivity)
      _ = 7 / 3 * L ^ (ι + θ₂) := by rw [Real.rpow_add hL0]; ring
  have hlogD : Real.log D ≤ 8 * r := by
    have h1 : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * J) := by exact_mod_cast hDhi
    have h2 : Real.log D ≤ Real.log ((4 * (Y : ℝ)) ^ (2 * J)) := Real.log_le_log hDpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    push_cast at h2
    have ha : (J : ℝ) * Real.log 4 ≤ (J : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 hJ0
    have hb : (J : ℝ) * Real.log Y ≤ (J : ℝ) * K := mul_le_mul_of_nonneg_left hlogY hJ0
    nlinarith
  have hDexp : (D : ℝ) ≤ Real.exp (8 * r) := (Real.log_le_iff_le_exp hDpos).1 hlogD
  have hYexp : (Y : ℝ) ≤ Real.exp (2 * r) := hYhi.trans (Real.exp_le_exp.2 (by linarith))
  have hexpr : (32 : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hS : (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp (13 * r) := by
    calc (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) ^ 2 := by
          gcongr
      _ = Real.exp (13 * r) := by
          rw [show (13 : ℝ) * r = r + 8 * r + (2 * r + 2 * r) by ring, Real.exp_add,
            Real.exp_add, Real.exp_add]; ring
  have h10 : (10 : ℝ) * D * Y ≤ Real.exp (11 * r) := by
    calc (10 : ℝ) * D * Y ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) := by gcongr; linarith
      _ = Real.exp (11 * r) := by
          rw [show (11 : ℝ) * r = r + 8 * r + 2 * r by ring, Real.exp_add, Real.exp_add]
  have hHrpow : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (L * x) := by
    intro x; rw [hLdef]; exact Real.rpow_def_of_pos hHpos x
  have hKc96 : (96 : ℝ) ≤ Kc := by
    rw [hKdef]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hKcL : 4 * Kc * r ≤ L * c₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at hKcr; linarith
  have h96r : 96 * r ≤ Kc * r := mul_le_mul_of_nonneg_right hKc96 hr0
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [hHrpow]
    refine hS.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  · push_cast
    rw [hHrpow]
    refine h10.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  intro G V κ hGlo hGhi hV hκ0 hκ
  set Hc := (H : ℝ) ^ (c₀ / 2) with hHcdef
  have hHc1 : 1 ≤ Hc := by rw [hHcdef]; exact Real.one_le_rpow hH1 (by linarith)
  clear_value Hc
  have hHm : (H : ℝ) ^ (-c₀) * (Hc * Hc) = 1 := by
    rw [hHcdef, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos,
      show -c₀ + (c₀ / 2 + c₀ / 2) = 0 by ring, Real.rpow_zero]
  set E1 := Real.exp (-(1 / 50) * T) with hE1def
  set E2 := Real.exp (-(c₀ / 4) * L) with hE2def
  have hE1pos : 0 < E1 := by rw [hE1def]; exact Real.exp_pos _
  have hE2pos : 0 < E2 := by rw [hE2def]; exact Real.exp_pos _
  have hE1le : E1 ≤ 1 := by
    rw [hE1def]; exact Real.exp_le_one_iff.2 (by linarith)
  have hE12 : Real.exp (-(1 / 12) * T) ≤ E1 := by
    rw [hE1def]; exact Real.exp_le_exp.2 (by linarith)
  have hE1L : E1 ≤ L ^ (-(p + 3)) := by
    rw [hE1def]
    calc Real.exp (-(1 / 50) * T) ≤ Real.exp (Real.log L * (-(B₀ / 50))) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = L ^ (-(B₀ / 50)) := (Real.rpow_def_of_pos hL0 _).symm
      _ ≤ L ^ (-(p + 3)) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hpdef]; linarith)
  clear_value E1 E2
  have hKexp : Real.exp (Kc * r) ≤ Hc * E2 := by
    rw [hHcdef, hHrpow, hE2def, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hinvV : 1 / V ≤ (30 : ℝ) ^ k := by
    rw [div_le_iff₀ hVpos]
    calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 30 ^ k * V := by gcongr
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h30 : (30 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (30 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
  have hJ1pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hfac : (Nat.factorial (J + 1) : ℝ) ≤
      Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
    calc (Nat.factorial (J + 1) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le_pow (J + 1)
      _ = ((J : ℝ) + 1) ^ (J + 1) := by push_cast; ring
      _ = Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
          rw [show ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) =
              ((J + 1 : ℕ) : ℝ) * Real.log ((J : ℝ) + 1) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hJ1pos]
  have hJlog : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ r := by
    have h1 : Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) ^ s / s :=
      Real.log_le_rpow_div hJ1pos.le hs0
    have h2 : ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) = ((J : ℝ) + 1) ^ (1 + s) / s := by
      rw [Real.rpow_add hJ1pos, Real.rpow_one]; ring
    have h3 : ((J : ℝ) + 1) ^ (1 + s) ≤ (2 * L ^ ι) ^ (1 + s) :=
      Real.rpow_le_rpow hJ1pos.le (by linarith) (by linarith)
    have h4 : (2 * L ^ ι) ^ (1 + s) = 2 ^ (1 + s) * L ^ (ι * (1 + s)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
    calc ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) :=
          mul_le_mul_of_nonneg_left h1 hJ1pos.le
      _ = ((J : ℝ) + 1) ^ (1 + s) / s := h2
      _ ≤ (2 * L ^ ι) ^ (1 + s) / s := div_le_div_of_nonneg_right h3 hs0.le
      _ = 2 ^ (1 + s) / s * L ^ (ι * (1 + s)) := by rw [h4]; ring
      _ ≤ r := hfacr
  have hκV : κ / V ≤ Real.exp (17 * (k : ℝ) * r) := by
    have hinvV0 : 0 ≤ 1 / V := (one_div_pos.2 hVpos).le
    calc κ / V = κ * (1 / V) := by ring
      _ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k / V ^ (J + 1)) * (1 / V) :=
          mul_le_mul_of_nonneg_right hκ hinvV0
      _ = (Nat.factorial (J + 1) : ℝ) ^ k * (1 / V) ^ (J + 1 + 1) := by
          rw [one_div_pow, mul_one_div, mul_one_div, div_div, ← pow_succ]
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            ((30 : ℝ) ^ k) ^ (J + 1 + 1) := by gcongr
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            (Real.exp 5 ^ k) ^ (J + 1 + 1) := by gcongr
      _ = Real.exp ((k : ℝ) * (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2))) := by
          rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ Real.exp (17 * (k : ℝ) * r) := by
          apply Real.exp_le_exp.2
          have hq : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2) ≤ 17 * r := by
            linarith
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hq hk0
          linarith
  have hP0 : 0 ≤ 1 + 176 * L ^ (3 * A₀) := by positivity
  have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by linarith)
  have hP177 : 1 + 176 * L ^ (3 * A₀) ≤ 177 * L ^ (3 * A₀) := by linarith
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
  have hQ0 : 0 ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by positivity
  have hJk : ((J : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by
    have h1 : ((J : ℝ) + 1) ^ k ≤ ((J : ℝ) + 1) ^ (2 * k) := pow_le_pow_right₀ hJ1 (by omega)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : ((J : ℝ) + 1) ^ (2 * k) ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hYhalf : (Y : ℝ) ^ (-(1 : ℝ) / 50) ≤ 3 * E1 := by
    have hlogY_lo : T - 2 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le hYpos]
      calc Real.exp (T - 2) = Real.exp T / Real.exp 2 := Real.exp_sub T 2
        _ ≤ Real.exp T / 4 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hexp2
        _ ≤ Y := hYlo
    rw [Real.rpow_def_of_pos hYpos, hE1def]
    calc Real.exp (Real.log Y * (-(1 : ℝ) / 50)) ≤ Real.exp (1 + (-(1 / 50) * T)) := by
          apply Real.exp_le_exp.2; linarith
      _ = Real.exp 1 * Real.exp (-(1 / 50) * T) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(1 / 50) * T) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]
  have hX0 : 0 ≤ 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T) := by positivity
  have hX1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T) ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 := by
    have h1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50) ≤
        10 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * (3 * E1) := by gcongr
    have h2 : 1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T) ≤
        1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 := by gcongr
    linarith
  have hX2 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 50) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * Real.exp (-(1 / 12) * T) ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) := by
    have h1 : 1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 ≤
        1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * 1 := by gcongr
    linarith
  have hW0 : 0 ≤ 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) := by
    positivity
  have hW1 : 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) ≤
      100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by
    have h1 : (D : ℝ) * Real.exp (10 * K) ≤ Real.exp (18 * r) := by
      calc (D : ℝ) * Real.exp (10 * K) ≤ Real.exp (8 * r) * Real.exp (10 * r) := by
            gcongr <;> linarith
        _ = Real.exp (18 * r) := by rw [← Real.exp_add]; ring_nf
    calc 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) =
          100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * ((D : ℝ) * Real.exp (10 * K)) := by
          ring
      _ ≤ 100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by gcongr
  have he18 : 1 ≤ Real.exp (18 * r) := Real.one_le_exp (by positivity)
  have hK18 : 18 * r ≤ Kc * r := by
    have h18 : (18 : ℝ) ≤ Kc := by linarith
    exact mul_le_mul_of_nonneg_right h18 hr0
  have he18E : Real.exp (18 * r) ≤ Hc * E2 := (Real.exp_le_exp.2 hK18).trans hKexp
  have hprod : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) ≤
      Hc * E2 := by
    have h1 : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) =
        Real.exp (Kc * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hKdef]; congr 1; push_cast; ring
    rw [h1]; exact hKexp
  have hPhi := L9_phi_alg (P := 1 + 176 * L ^ (3 * A₀))
    (Q := (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) (G := (G : ℝ)) (κ := κ) (V := V)
    (S := 32 * (D : ℝ) * (Y : ℝ) ^ 2) (Hm := (H : ℝ) ^ (-c₀)) (Hc := Hc) (E1 := E1) (E2 := E2)
    (CF := C_F) (e18 := Real.exp (18 * r)) (eK := Real.exp (17 * (k : ℝ) * r))
    (eS := Real.exp (13 * r)) hP0 hQ0 hHc1 hGlo hGhi hX0 hX1 hX2 hW0 hW1 he18 he18E hHm hκ0
    hVpos hκV (by positivity) hS hC_F.le hE2pos.le hprod
  have hLE : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  rw [le_div_iff₀ hLE]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhi (by positivity))
    hLE.le) ?_
  have hJ1L : (J : ℝ) + 1 ≤ 2 * L ^ ι := by linarith
  have hLp : L ^ p = (L ^ C * L ^ C) ^ 2 * L ^ (3 * A₀) * (L ^ ι) ^ (2 * k) * L ^ E := by
    rw [hpdef, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0,
      show 4 * C = C + C + C + C by ring, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0,
      show (2 : ℝ) * (k : ℝ) * ι = ι * ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hL0.le ι, Real.rpow_natCast]
    ring
  have hLpE1 : L ^ p * E1 ≤ L ^ (-(3 : ℝ)) := by
    calc L ^ p * E1 ≤ L ^ p * L ^ (-(p + 3)) :=
          mul_le_mul_of_nonneg_left hE1L (Real.rpow_nonneg hL0.le _)
      _ = L ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hL0]; ring_nf
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁def]; positivity
  calc 2 * (L ^ C * L ^ C) ^ 2 * ((1 + 176 * L ^ (3 * A₀)) *
        ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((177 * L ^ (3 * A₀)) * ((2 : ℝ) ^ k * (2 * L ^ ι) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E := by gcongr
    _ = C₁ * (L ^ p * E1) + C₂ * (L ^ p * E2) := by rw [hC₁def, hC₂def, hLp]; ring
    _ ≤ C₁ * L ^ (-(3 : ℝ)) + 1 / 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hLpE1 hC₁0) herr
    _ ≤ 1 / 2 + 1 / 2 := by linarith
    _ = 1 := by norm_num

/-! Region Core -/

-- The bad-state removal for abstract marks (generalised main theorem of the source).
open Classical in
theorem bad_core (hFib : FiberEquiStmt) {θ₂ ϱ A₀ C E B₀ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hB₀ : 50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      Real.exp 20 ≤ Real.log (H : ℝ) ∧ 7 / 3 * Real.log (H : ℝ) ^ θ₂ ≤ Real.log (H : ℝ) ∧
      ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MH H k Λ Jp T K →
      B₀ * Real.log (Real.log (H : ℝ)) ≤ T → K ≤ 7 / 3 * Real.log (H : ℝ) ^ θ₂ →
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ζ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧
          Real.exp (Λ j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ M₁ M₂ N₁ N₂ Y D : ℕ,
        (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        M * N₀ ≤ H →
        1 ≤ Y →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D →
        D ≤ (4 * Y) ^ (2 * J) →
      ∀ αc β : ℕ → ℂ, (∀ m, ‖αc m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
        let I_N := (Finset.Ioc N₁ N₂).filter
          (fun n => (n = 1 ∨ z < (n.minFac : ℝ)) ∧ Nat.Coprime n H)
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
        let H_min := fun (t : ℤ) (a b : ℕ) =>
          if (H : ℤ) ∣ t then
            ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
        let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
        let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
          (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
            Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
        let S_fiber := fun (α : ℕ) =>
          (B_D.filter (inFiber α)).biUnion (fun v =>
            (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
              (fun c => (v, c)))
        let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
          (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
        let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
        let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
          ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
        let goodState := fun (c : ℕ) (r : ℝ) =>
          (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
              (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
          (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
            let i_star := I.max' hI
            let lam_star := Λ i_star
            let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
            let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
            let V_out := ∏ j ∈ Jp \ I, V_j j
            let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
              (fun b => c / b)
            let badT := fun (Tf : ℕ) =>
              ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                d₁ * Z₁ ≠ d₂ * Z₂ ∧
                distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                  100 * Real.exp (-lam_star)
            ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
        let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
          let d := Nat.gcd u.2 u'.2
          let b := u.2 / d
          let a := u'.2 / d
          let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
          if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
            (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
              η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
              H_min (detv / (d : ℤ)) a b
          else 0
        let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
          if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
        let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
          if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
            αc (u.1.1 / u.2) * β u.1.2
          else 0
        let pairT : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
        let pairA : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
        ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨c₀, C_F, hc₀, hC_F, H₇, hH₇, hcell⟩ := L7a_cell_count (δ := δ) hFib hδ0 hδ1
  obtain ⟨H₉, hH₉, hnum⟩ := L9_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (B₀ := B₀) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀ hC_F hB₀
  refine ⟨max H₇ H₉, le_trans hH₉ (le_max_right _ _), fun H hH => ?_⟩
  have hH7 : H₇ ≤ H := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ H := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum H hH9
  refine ⟨h20, hθL, ?_⟩
  intro Λ Jp T K hJp hT hKθ L z J inInt P_j V_j V isActiveProd isProdCard
    M N₀ M₁ M₂ N₁ N₂ Y D hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hHYMN
    hAY_ne hD1 hD_hi αc β hα hβ A_Y I_M I_N M_arc m_arc H_min κ_J B_D inFiber S_fiber r_fib
    distInt isProdOn goodState K_T K_A f_D pairT pairA
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, haT, haK⟩ := activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, hYa2⟩ := Finset.mem_Icc.1 ha₀I
  have hYa1' : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa1
  have hYa2' : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hYa2
  have hY_lo : Real.exp T / 4 ≤ (Y : ℝ) := by linarith
  have hY_hi : (Y : ℝ) ≤ Real.exp K := hYa1'.trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD T K hT hK0 hKθ Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := Vj_bounds hH4 hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF : 0 ≤ L ^ C * L ^ C := by positivity
  -- bad-point weight
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := by
    intro α u
    show 0 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := by
    intro α u
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 →
      (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h
    by_contra hc
    apply h
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]
  have hwf : ∀ α u, f_D u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u hf hg
    have hc : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      show (if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        αc (u.1.1 / u.2) * β u.1.2 else 0) = 0
      rw [ite_eq_right hc]
    show 1 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    rw [ite_eq_left ⟨hc, hg⟩]
  -- L1: reduction to bad rows
  have hf : ∀ u, ‖f_D u‖ ≤ L ^ C * L ^ C := fun u => L1b_fD_norm hF (fun m n => by
    rw [norm_mul]; exact mul_le_mul (hα m) (hβ n) (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)) u
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    have h' : K_T u' u = star (K_T u u') :=
      L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
        (A_Y := A_Y) hD1 hHsym u u'
    rw [h', norm_star]
  have h1 := L1_reduction (Finset.range H) S_fiber κ_J (L ^ C * L ^ C) hκ_nn hF f_D K_T K_A
    (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  -- L4: reindexing
  have h4 := L4_reindex (ι := ι) (ζ := ζ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w hw0 hw1 hwsupp
  -- L8: summation
  have h8 := L8_sum (ι := ι) (ζ := ζ) (δ := δ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hc₀ hC_F (hcell H hH7) hY1 hD1 hG1
    hM_lo hN₀_lo hHYMN hJp hVj' hJp.KL hY_hi hG10' hS32
  -- L9: final smallness
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hP : κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        PhiB H k J Y D G T K A₀ c₀ C_F V κ_J := le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 * PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

end KcThm16.BadB
