import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISeam
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiDual
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLi

/-!
# Seam Range L² Bound Assembly (`primal_jacobi_line_l2_seam_HBLi` & `seam_dyadic_bilinear_offdiag_le`)

Completes the seam range `L^(99/100) ≤ D ≤ L^(101/100)` on top of `RoughFISpinTypeIISeam`:
1. `card_pairs_gcd_re_and_p2_le` & `seam_bad_pairs_all_t0_bound`: bounds all bad pairs across `t₀ < p^2`.
2. `seam_good_t0_basis_box`, `seam_r_sf_range_exp_le`, `seam_fixed_tuple_square_box_bound`, and
   `seam_good_t0_slice_qls_bound`: swaps good pairs on a fixed good `t₀` and `(c₄, s_pos)` slice
   and bounds the swapped sum via `seam_square_box_fourier_qls_le` + `primal_jacobi_line_l2_qls`.
3. `primal_jacobi_line_l2_seam_HBLi` & `seam_dyadic_bilinear_offdiag_le`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 1: Harmonic Tail & Bad-Pair Count Across All `t₀ < p^2` -/

lemma seam_harmonic_sq_tail {B N : ℕ} (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Ioc B N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (B : ℝ) := by
  have hterm : ∀ n ∈ Finset.Ioc B N,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hgt : B < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    have hsub : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h1, hn_pos.ne']
      ring
    rw [hsub, sq]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  calc ∑ n ∈ Finset.Ioc B N, (1 : ℝ) / (n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Ioc B N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / (B : ℝ) := by
        by_cases hBN : B ≤ N
        · have htele : ∀ k : ℕ,
              ∑ n ∈ Finset.Ioc B (B + k), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                1 / (B : ℝ) - 1 / ((B + k : ℕ) : ℝ) := by
            intro k
            induction k with
            | zero => simp [Finset.Ioc_self]
            | succ k ih =>
              have hIoc : Finset.Ioc B (B + (k + 1)) =
                  insert (B + (k + 1)) (Finset.Ioc B (B + k)) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
              have hsub1 : B + (k + 1) - 1 = B + k := by omega
              rw [hsub1]; ring
          have hN_eq : N = B + (N - B) := by omega
          rw [hN_eq, htele (N - B)]
          have : (0 : ℝ) ≤ 1 / ((B + (N - B) : ℕ) : ℝ) := by positivity
          linarith
        · have hempty : Finset.Ioc B N = ∅ := by
            ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]
          positivity
    _ ≤ 2 / (B : ℝ) := by
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        exact div_le_div_of_nonneg_right (by norm_num) hB_pos.le

set_option maxHeartbeats 800000 in
/-- Direct box count of pairs `(z₁, z₂) ∈ boxPrimOdd L × boxPrimOdd L` with
`¬ p ∣ z₁.1`, `p^2 ∣ z2Det z₁ z₂`, and `g ∣ z₁.1 ∧ g ∣ z₂.1`: at most `216 * L^4 / (g^2 * p^2)`. -/
lemma card_pairs_gcd_re_and_p2_le {L p g : ℕ} (hL : 1 ≤ L) (hp : p.Prime) (hp2L : p ^ 2 ≤ L)
    (hg : 1 ≤ g) (hgL : g ≤ L) :
    (((boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z =>
      ¬ (p : ℤ) ∣ z.1.1 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧
      (g : ℤ) ∣ z.1.1 ∧ (g : ℤ) ∣ z.2.1)).card : ℝ) ≤
      216 * (L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
  set S₁ := (boxPrimOdd L).filter (fun z => ¬ (p : ℤ) ∣ z.1 ∧ (g : ℤ) ∣ z.1)
  have hS₁_card : (S₁.card : ℝ) ≤ 12 * (L : ℝ) ^ 2 / (g : ℝ) := by
    have hsub : S₁ ⊆ (boxPrimOdd L).filter (fun z => (g : ℤ) ∣ z.1) := fun z hz =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.2⟩
    have h1 : (S₁.card : ℝ) ≤ (((boxPrimOdd L).filter (fun z => (g : ℤ) ∣ z.1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact h1.trans (card_boxPrimOdd_re_dvd_le hL hg hgL)
  have hfiber : ∀ z₁ ∈ S₁,
      (((boxPrimOdd L).filter (fun z₂ => ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧ (g : ℤ) ∣ z₂.1)).card : ℝ) ≤
      15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2) := by
    intro z₁ hz₁
    have hnp1 : ¬ (p : ℤ) ∣ z₁.1 := (Finset.mem_filter.mp hz₁).2.1
    obtain ⟨t₀, ⟨_, hLat1⟩, _⟩ := existsUnique_t0_mod_prime_sq hp hnp1
    have hLat2 : ∀ z₂, ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ → InCongLattice (p ^ 2) t₀ z₂ := by
      intro z₂ hd
      have hmul : ((p ^ 2 : ℕ) : ℤ) ∣ z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) := by
        have hid : z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) =
            z2Det z₁ z₂ + z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by unfold z2Det; ring
        rw [hid]; exact dvd_add hd (dvd_mul_of_dvd_right hLat1 _)
      have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) z₁.1 := by
        have h1 : IsCoprime (p : ℤ) z₁.1 :=
          (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnp1
        simpa [Nat.cast_pow] using h1.pow_left (m := 2)
      exact hcop.dvd_of_dvd_mul_left hmul
    set F := (boxPrimOdd L).filter (fun z₂ => ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧ (g : ℤ) ∣ z₂.1)
    set X_set : Finset ℤ := Finset.Icc (-((L / g : ℕ) : ℤ)) ((L / g : ℕ) : ℤ)
    have hF_fib : F.card = ∑ x ∈ X_set, (F.filter (fun z₂ => z₂.1 = (g : ℤ) * x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z₂
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hz₂
          rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, _, hgz₂⟩
          have hz₂_box := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₂B).1).1
          set x := z₂.1 / (g : ℤ)
          have hgx : (g : ℤ) * x = z₂.1 := Int.mul_ediv_cancel' hgz₂
          have hx_mem : x ∈ X_set := by
            rw [Finset.mem_Icc]
            have hna : g * x.natAbs = z₂.1.natAbs := by
              have := congrArg Int.natAbs hgx; simpa [Int.natAbs_mul] using this
            have hleL : z₂.1.natAbs ≤ L := by omega
            have hx_na : x.natAbs ≤ L / g := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
            omega
          exact ⟨x, hx_mem, hz₂, hgx.symm⟩
        · rintro ⟨_, _, hz₂, _⟩; exact hz₂
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z₂ h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (mul_left_cancel₀ (by exact_mod_cast (by omega : g ≠ 0) : (g : ℤ) ≠ 0) (e1.symm.trans e2))
    have hper_x : ∀ x ∈ X_set, (F.filter (fun z₂ => z₂.1 = (g : ℤ) * x)).card ≤ 2 * (L / p ^ 2) + 3 := by
      intro x _
      set Gx := F.filter (fun z₂ => z₂.1 = (g : ℤ) * x)
      set q : ℤ := ((p ^ 2 : ℕ) : ℤ)
      have hq_pos : 0 < q := by have := hp.pos; positivity
      set r0 : ℤ := (t₀ : ℤ) * ((g : ℤ) * x) % q
      set a0 : ℤ := (-(L : ℤ) - r0) / q
      have hinj : Gx.card ≤ (Finset.Icc a0 (a0 + (2 * ((L / p ^ 2 : ℕ) : ℤ) + 2))).card := by
        refine Finset.card_le_card_of_injOn (fun z₂ => (z₂.2 - r0) / q) ?_ ?_
        · intro z₂ hz₂
          rcases Finset.mem_filter.mp hz₂ with ⟨hz₂F, hz₂1⟩
          rcases Finset.mem_filter.mp hz₂F with ⟨hz₂B, hdet, _⟩
          have hL2 := hLat2 z₂ hdet
          unfold InCongLattice at hL2
          rw [hz₂1] at hL2
          have hmod_eq : q ∣ (z₂.2 - r0) := by
            have h1 : q ∣ ((t₀ : ℤ) * ((g : ℤ) * x) - r0) := ⟨(t₀ : ℤ) * ((g : ℤ) * x) / q, by
              have := Int.mul_ediv_add_emod ((t₀ : ℤ) * ((g : ℤ) * x)) q; linarith⟩
            rw [show z₂.2 - r0 = (z₂.2 - (t₀ : ℤ) * ((g : ℤ) * x)) + ((t₀ : ℤ) * ((g : ℤ) * x) - r0) by ring]
            exact dvd_add hL2 h1
          have hmul_q : q * ((z₂.2 - r0) / q) = z₂.2 - r0 := Int.mul_ediv_cancel' hmod_eq
          have hy_bd := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz₂B).1).2
          change (z₂.2 - r0) / q ∈ Finset.Icc a0 (a0 + (2 * ((L / p ^ 2 : ℕ) : ℤ) + 2))
          rw [Finset.mem_Icc]
          have hlo : a0 ≤ (z₂.2 - r0) / q := Int.ediv_le_ediv hq_pos (by linarith)
          have hhi : (z₂.2 - r0) / q ≤ a0 + (2 * ((L / p ^ 2 : ℕ) : ℤ) + 2) := by
            have ha0_mod := Int.mul_ediv_add_emod (-(L : ℤ) - r0) q
            have ha0_rem : (-(L : ℤ) - r0) % q < q := Int.emod_lt_of_pos _ hq_pos
            have hL_lt : (L : ℤ) < ((L / p ^ 2 : ℕ) : ℤ) * q + q := by
              have h1 : L < (L / p ^ 2) * p ^ 2 + p ^ 2 := by
                have := Nat.lt_div_mul_add (a := L) (b := p ^ 2) (by have := hp.pos; positivity)
                nlinarith
              have h1Z : (L : ℤ) < (((L / p ^ 2) * p ^ 2 + p ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
              rw [Nat.cast_add, Nat.cast_mul] at h1Z
              exact h1Z
            have hdiff_lt : q * ((z₂.2 - r0) / q - a0) < q * (2 * ((L / p ^ 2 : ℕ) : ℤ) + 3) := by
              have h1 : q * ((z₂.2 - r0) / q - a0) = z₂.2 - r0 - q * a0 := by linarith
              have h2 : q * a0 > -(L : ℤ) - r0 - q := by linarith
              linarith
            have hlt_int : (z₂.2 - r0) / q - a0 < 2 * ((L / p ^ 2 : ℕ) : ℤ) + 3 := by nlinarith
            omega
          exact ⟨hlo, hhi⟩
        · intro z₁' hz₁' z₂' hz₂' heq
          dsimp only at heq
          rcases Finset.mem_filter.mp hz₁' with ⟨hz₁'F, hz₁'1⟩
          rcases Finset.mem_filter.mp hz₂' with ⟨hz₂'F, hz₂'1⟩
          have hL1' := hLat2 z₁' (Finset.mem_filter.mp hz₁'F).2.1
          have hL2' := hLat2 z₂' (Finset.mem_filter.mp hz₂'F).2.1
          unfold InCongLattice at hL1' hL2'
          rw [hz₁'1] at hL1'; rw [hz₂'1] at hL2'
          have hq1 : q ∣ (z₁'.2 - r0) := by
            have h1 : q ∣ ((t₀ : ℤ) * ((g : ℤ) * x) - r0) := ⟨(t₀ : ℤ) * ((g : ℤ) * x) / q, by
              have := Int.mul_ediv_add_emod ((t₀ : ℤ) * ((g : ℤ) * x)) q; linarith⟩
            rw [show z₁'.2 - r0 = (z₁'.2 - (t₀ : ℤ) * ((g : ℤ) * x)) + ((t₀ : ℤ) * ((g : ℤ) * x) - r0) by ring]
            exact dvd_add hL1' h1
          have hq2 : q ∣ (z₂'.2 - r0) := by
            have h1 : q ∣ ((t₀ : ℤ) * ((g : ℤ) * x) - r0) := ⟨(t₀ : ℤ) * ((g : ℤ) * x) / q, by
              have := Int.mul_ediv_add_emod ((t₀ : ℤ) * ((g : ℤ) * x)) q; linarith⟩
            rw [show z₂'.2 - r0 = (z₂'.2 - (t₀ : ℤ) * ((g : ℤ) * x)) + ((t₀ : ℤ) * ((g : ℤ) * x) - r0) by ring]
            exact dvd_add hL2' h1
          have hy_eq : z₁'.2 = z₂'.2 := by
            have e1 := Int.mul_ediv_cancel' hq1
            have e2 := Int.mul_ediv_cancel' hq2
            rw [heq] at e1; linarith
          exact Prod.ext (hz₁'1.trans hz₂'1.symm) hy_eq
      refine hinj.trans ?_
      rw [Int.card_Icc]; omega
    have hX_card : X_set.card ≤ 3 * (L / g) := by
      have hdiv_ge : 1 ≤ L / g := Nat.div_pos hgL (by omega)
      rw [Int.card_Icc]; omega
    have hper_le : 2 * (L / p ^ 2) + 3 ≤ 5 * (L / p ^ 2) := by
      have : 1 ≤ L / p ^ 2 := Nat.div_pos hp2L (by have := hp.pos; positivity)
      omega
    have hF_nat : F.card ≤ (3 * (L / g)) * (5 * (L / p ^ 2)) := by
      calc F.card = ∑ x ∈ X_set, (F.filter (fun z₂ => z₂.1 = (g : ℤ) * x)).card := hF_fib
        _ ≤ ∑ _x ∈ X_set, (5 * (L / p ^ 2)) := Finset.sum_le_sum fun x hx => (hper_x x hx).trans hper_le
        _ = X_set.card * (5 * (L / p ^ 2)) := by simp
        _ ≤ (3 * (L / g)) * (5 * (L / p ^ 2)) := Nat.mul_le_mul_right _ hX_card
    have hF_real : (F.card : ℝ) ≤ 15 * ((L / g : ℕ) : ℝ) * ((L / p ^ 2 : ℕ) : ℝ) := by
      have h1 : (F.card : ℝ) ≤ (((3 * (L / g)) * (5 * (L / p ^ 2)) : ℕ) : ℝ) := by exact_mod_cast hF_nat
      push_cast at h1; linarith
    have hLg : ((L / g : ℕ) : ℝ) ≤ (L : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < g) : (0 : ℝ) < (g : ℝ))]
      exact_mod_cast Nat.div_mul_le_self L g
    have hLp : ((L / p ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) / (p : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by have := hp.pos; positivity : (0 : ℝ) < (p : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self L (p ^ 2)
    calc (F.card : ℝ) ≤ 15 * ((L / g : ℕ) : ℝ) * ((L / p ^ 2 : ℕ) : ℝ) := hF_real
      _ ≤ 15 * ((L : ℝ) / (g : ℝ)) * ((L : ℝ) / (p : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLg (by norm_num)) hLp (by positivity) (by positivity)
      _ = 15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2) := by ring
  -- Sum fiber bounds over `z₁ ∈ S₁`
  set P := (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z =>
    ¬ (p : ℤ) ∣ z.1.1 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ (g : ℤ) ∣ z.1.1 ∧ (g : ℤ) ∣ z.2.1)
  have hP_card : P.card = ∑ z₁ ∈ S₁,
      ((boxPrimOdd L).filter (fun z₂ => ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧ (g : ℤ) ∣ z₂.1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    by_cases h1 : ¬ (p : ℤ) ∣ z₁.1 ∧ (g : ℤ) ∣ z₁.1
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      by_cases h2 : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧ (g : ℤ) ∣ z₂.1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h1.1, h2.1, h1.2, h2.2⟩ hn),
            ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.2.1, h.2.2.2⟩ h2),
            ite_eq_right_iff.mpr (fun h => absurd h h2)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
      refine Finset.sum_eq_zero fun z₂ _ => ?_
      rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.2.1⟩ h1)]
  calc (P.card : ℝ)
      = ∑ z₁ ∈ S₁, (((boxPrimOdd L).filter (fun z₂ =>
          ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z₁ z₂ ∧ (g : ℤ) ∣ z₂.1)).card : ℝ) := by
        rw [hP_card]; push_cast; rfl
    _ ≤ ∑ _z₁ ∈ S₁, (15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2)) := Finset.sum_le_sum hfiber
    _ = (S₁.card : ℝ) * (15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2)) := by simp
    _ ≤ (12 * (L : ℝ) ^ 2 / (g : ℝ)) * (15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hS₁_card (by positivity)
    _ ≤ 216 * (L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
        have h1 : (12 * (L : ℝ) ^ 2 / (g : ℝ)) * (15 * (L : ℝ) ^ 2 / ((g : ℝ) * (p : ℝ) ^ 2)) =
            180 * ((L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by ring
        have h2 : 216 * (L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2) =
            216 * ((L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by ring
        rw [h1, h2]
        have : (0 : ℝ) ≤ (L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2) := by positivity
        linarith

/-- Total cardinality of all non-collinear bad pairs across all `t₀ < p^2`. -/
lemma seam_bad_pairs_all_t0_bound {L p E₂ G_s B_s Δ_min : ℕ}
    (hL : 1 ≤ L) (hp : p.Prime) (hp2L : p ^ 2 ≤ L)
    (hE₂ : 1 ≤ E₂) (hGs : 1 ≤ G_s) (_hGsL : G_s ≤ L) (hBs : 1 ≤ B_s) (_hΔ : 1 ≤ Δ_min) :
    (((boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z =>
      ¬ (p : ℤ) ∣ z.1.1 ∧ ¬ (p : ℤ) ∣ z.2.1 ∧
      ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ z2Det z.1 z.2 ≠ 0 ∧
      ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min z.1 z.2)).card : ℝ) ≤
      240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3 +
      120 * (L : ℝ) ^ 2 * (Δ_min : ℝ) +
      432 * (L : ℝ) ^ 4 / ((G_s : ℝ) * (p : ℝ) ^ 2) +
      240 * (L : ℝ) ^ 4 / ((E₂ : ℝ) * (p : ℝ) ^ 2) +
      480 * (L : ℝ) ^ 4 / ((B_s : ℝ) * (p : ℝ) ^ 2) := by
  set B2 := boxPrimOdd L ×ˢ boxPrimOdd L
  set q₂ := p ^ 2 * 2 ^ (Nat.log 2 E₂ + 1)
  set P_all := B2.filter (fun z => ¬ (p : ℤ) ∣ z.1.1 ∧ ¬ (p : ℤ) ∣ z.2.1 ∧
      ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧ z2Det z.1 z.2 ≠ 0 ∧
      ¬ IsGoodSeamPair p E₂ G_s B_s Δ_min z.1 z.2)
  set P₁ := B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 3 : ℕ) : ℤ) ∣ z2Det z.1 z.2)
  set P₂ := (Finset.Ico 1 Δ_min).biUnion fun k =>
      B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * p ^ 2)
  set P₃ := (Finset.Ioc G_s L).biUnion fun g =>
      B2.filter (fun z => ¬ (p : ℤ) ∣ z.1.1 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧
        (g : ℤ) ∣ z.1.1 ∧ (g : ℤ) ∣ z.2.1)
  set P₄ := B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q₂ : ℤ) ∣ z2Det z.1 z.2)
  set P₅ := (Finset.Ioc B_s (2 * L)).biUnion fun s =>
      B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 * s ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2)
  have hsub : P_all ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅ := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hnp1, hnp2, hp2_det, hdet_ne, hnot_good⟩
    by_cases h1 : ((p ^ 3 : ℕ) : ℤ) ∣ z2Det z.1 z.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzB, hdet_ne, h1⟩))))
    by_cases h2 : (z2Det z.1 z.2).natAbs / p ^ 2 < Δ_min
    · have hp2_na : p ^ 2 ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hp2_det
      have hk_pos : 1 ≤ (z2Det z.1 z.2).natAbs / p ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hp2_na) (by have := hp.pos; positivity)
      have hk_eq : (z2Det z.1 z.2).natAbs = ((z2Det z.1 z.2).natAbs / p ^ 2) * p ^ 2 :=
        (Nat.div_mul_cancel hp2_na).symm
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_Ico.mpr ⟨hk_pos, h2⟩,
          Finset.mem_filter.mpr ⟨hzB, hk_eq⟩⟩))))
    by_cases h3 : G_s < Nat.gcd z.1.1.natAbs z.2.1.natAbs
    · set g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
      have hz1B := (Finset.mem_product.mp hzB).1
      have ha1_le : z.1.1.natAbs ≤ L := by
        have := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz1B).1).1; omega
      have ha1_pos : 0 < z.1.1.natAbs := by
        have hodd := (Finset.mem_filter.mp hz1B).2.2
        rcases hodd with ⟨t, ht⟩; omega
      have hg_leL : g ≤ L := (Nat.le_of_dvd ha1_pos (Nat.gcd_dvd_left _ _)).trans ha1_le
      have hg1 : (g : ℤ) ∣ z.1.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : (g : ℤ) ∣ z.2.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_Ioc.mpr ⟨h3, hg_leL⟩,
          Finset.mem_filter.mpr ⟨hzB, hnp1, hp2_det, hg1, hg2⟩⟩)))
    set g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
    set m₀ := (z2Det z.1 z.2).natAbs / (p ^ 2 * g)
    have hpg_dvd : p ^ 2 * g ∣ (z2Det z.1 z.2).natAbs := by
      have hp2_na : p ^ 2 ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hp2_det
      have hg_det : (g : ℤ) ∣ z2Det z.1 z.2 := by
        unfold z2Det
        exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
          (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
      have hg_na : g ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hg_det
      have hcop_pg : Nat.Coprime (p ^ 2) g := by
        have h1 : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun hpg =>
          hnp1 (Int.natCast_dvd.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _)))
        exact h1.pow_left 2
      exact hcop_pg.mul_dvd_of_dvd_of_dvd hp2_na hg_na
    have hm₀_mul : p ^ 2 * g * m₀ = (z2Det z.1 z.2).natAbs := Nat.mul_div_cancel' hpg_dvd
    by_cases h4 : E₂ < 2 ^ (m₀.factorization 2)
    · have hexp_ge : Nat.log 2 E₂ + 1 ≤ m₀.factorization 2 := by
        by_contra hlt; push Not at hlt
        have h1 : m₀.factorization 2 ≤ Nat.log 2 E₂ := by omega
        have h2 : 2 ^ (m₀.factorization 2) ≤ 2 ^ (Nat.log 2 E₂) :=
          Nat.pow_le_pow_right (by norm_num) h1
        have h3 : 2 ^ (Nat.log 2 E₂) ≤ E₂ := Nat.pow_log_le_self 2 (by omega)
        omega
      have h2pow_m₀ : 2 ^ (Nat.log 2 E₂ + 1) ∣ m₀ :=
        dvd_trans (Nat.pow_dvd_pow 2 hexp_ge) (Nat.ordProj_dvd m₀ 2)
      have hq₂_na : q₂ ∣ (z2Det z.1 z.2).natAbs := by
        rw [← hm₀_mul]
        calc p ^ 2 * 2 ^ (Nat.log 2 E₂ + 1) ∣ p ^ 2 * m₀ := Nat.mul_dvd_mul_left _ h2pow_m₀
          _ ∣ p ^ 2 * g * m₀ := by
              rw [show p ^ 2 * g * m₀ = g * (p ^ 2 * m₀) by ring]; exact dvd_mul_left _ _
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hzB, hdet_ne, Int.natCast_dvd.mpr hq₂_na⟩))
    · -- Must fail the squarefree-tail condition `∀ s > B_s, ¬ s^2 ∣ q_odd`
      have h5 : ∃ s : ℕ, B_s < s ∧ s ^ 2 ∣ (m₀ / 2 ^ (m₀.factorization 2)) := by
        by_contra hno; push Not at hno
        exact hnot_good ⟨hdet_ne, h1, by omega, by omega, by simpa only [g, m₀] using not_lt.mp h4, hno⟩
      rcases h5 with ⟨s, hs_gt, hs2_dvd⟩
      have hs2_m₀ : s ^ 2 ∣ m₀ := dvd_trans hs2_dvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m₀ 2))
      have hp2s2_na : p ^ 2 * s ^ 2 ∣ (z2Det z.1 z.2).natAbs := by
        rw [← hm₀_mul]
        calc p ^ 2 * s ^ 2 ∣ p ^ 2 * m₀ := Nat.mul_dvd_mul_left _ hs2_m₀
          _ ∣ p ^ 2 * g * m₀ := by
              rw [show p ^ 2 * g * m₀ = g * (p ^ 2 * m₀) by ring]; exact dvd_mul_left _ _
      have hs_le : s ≤ 2 * L := by
        have hdet_le := z2Det_natAbs_le_of_mem_boxPrimOdd (Finset.mem_product.mp hzB).1
          (Finset.mem_product.mp hzB).2
        have hle1 : p ^ 2 * s ^ 2 ≤ 2 * L ^ 2 :=
          (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hp2s2_na).trans hdet_le
        have hs2_le : s ^ 2 ≤ 2 * L ^ 2 := by
          have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos; nlinarith
        nlinarith
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Ioc.mpr ⟨hs_gt, hs_le⟩,
        Finset.mem_filter.mpr ⟨hzB, hdet_ne, Int.natCast_dvd.mpr hp2s2_na⟩⟩)
  -- Helper: count pairs in `B2` with `z2Det ≠ 0` and `q ∣ z2Det` is `≤ 240 * L^4 / q`
  have hcnt_dvd : ∀ q : ℕ, 1 ≤ q →
      ((B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2)).card : ℝ) ≤
        240 * (L : ℝ) ^ 4 / (q : ℝ) := by
    intro q hq
    have hsub_q : B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2) ⊆
        (Finset.Icc 1 (2 * L ^ 2 / q)).biUnion fun k =>
          B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * q) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzB, hne, hqd⟩
      have hq_na : q ∣ (z2Det z.1 z.2).natAbs := Int.natCast_dvd.mp hqd
      have hdet_le := z2Det_natAbs_le_of_mem_boxPrimOdd (Finset.mem_product.mp hzB).1
        (Finset.mem_product.mp hzB).2
      have hk1 : 1 ≤ (z2Det z.1 z.2).natAbs / q :=
        Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hq_na) hq
      have hk2 : (z2Det z.1 z.2).natAbs / q ≤ 2 * L ^ 2 / q := Nat.div_le_div_right hdet_le
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr ⟨hk1, hk2⟩,
        Finset.mem_filter.mpr ⟨hzB, (Nat.div_mul_cancel hq_na).symm⟩⟩
    have hnat : (B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2)).card ≤
        (2 * L ^ 2 / q) * (120 * L ^ 2) := by
      calc _ ≤ ((Finset.Icc 1 (2 * L ^ 2 / q)).biUnion fun k =>
              B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * q)).card := Finset.card_le_card hsub_q
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * L ^ 2 / q),
              (B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.Icc 1 (2 * L ^ 2 / q), (120 * L ^ 2) :=
            Finset.sum_le_sum fun k _ => card_pairs_z2Det_eq_le hL (Finset.Subset.refl _)
        _ = (2 * L ^ 2 / q) * (120 * L ^ 2) := by simp
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hdiv_le : ((2 * L ^ 2 / q : ℕ) : ℝ) ≤ (2 * (L : ℝ) ^ 2) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * L ^ 2) q
    calc ((B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ (q : ℤ) ∣ z2Det z.1 z.2)).card : ℝ)
        ≤ (((2 * L ^ 2 / q) * (120 * L ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((2 * L ^ 2 / q : ℕ) : ℝ) * (120 * (L : ℝ) ^ 2) := by push_cast; ring
      _ ≤ ((2 * (L : ℝ) ^ 2) / (q : ℝ)) * (120 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = 240 * (L : ℝ) ^ 4 / (q : ℝ) := by ring
  have hP₁ : (P₁.card : ℝ) ≤ 240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3 := by
    have h := hcnt_dvd (p ^ 3) (Nat.one_le_pow 3 p hp.pos)
    push_cast at h; exact h
  have hP₂ : (P₂.card : ℝ) ≤ 120 * (L : ℝ) ^ 2 * (Δ_min : ℝ) := by
    have h1 : (P₂.card : ℝ) ≤ ∑ k ∈ Finset.Ico 1 Δ_min,
        ((B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * p ^ 2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ k ∈ Finset.Ico 1 Δ_min,
        ((B2.filter (fun z => (z2Det z.1 z.2).natAbs = k * p ^ 2)).card : ℝ) ≤ 120 * (L : ℝ) ^ 2 := by
      intro k hk
      exact_mod_cast card_pairs_z2Det_eq_le (m := k * p ^ 2) hL (Finset.Subset.refl _)
    calc (P₂.card : ℝ) ≤ ∑ _k ∈ Finset.Ico 1 Δ_min, (120 * (L : ℝ) ^ 2) :=
          h1.trans (Finset.sum_le_sum h2)
      _ = ((Finset.Ico 1 Δ_min).card : ℝ) * (120 * (L : ℝ) ^ 2) := by simp
      _ ≤ (Δ_min : ℝ) * (120 * (L : ℝ) ^ 2) := by
          rw [Nat.card_Ico]; gcongr; exact_mod_cast Nat.sub_le Δ_min 1
      _ = 120 * (L : ℝ) ^ 2 * (Δ_min : ℝ) := by ring
  have hP₃ : (P₃.card : ℝ) ≤ 432 * (L : ℝ) ^ 4 / ((G_s : ℝ) * (p : ℝ) ^ 2) := by
    have h1 : (P₃.card : ℝ) ≤ ∑ g ∈ Finset.Ioc G_s L,
        ((B2.filter (fun z => ¬ (p : ℤ) ∣ z.1.1 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧
          (g : ℤ) ∣ z.1.1 ∧ (g : ℤ) ∣ z.2.1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (P₃.card : ℝ) ≤ ∑ g ∈ Finset.Ioc G_s L,
            (216 * (L : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (p : ℝ) ^ 2)) :=
          h1.trans (Finset.sum_le_sum fun g hg =>
            card_pairs_gcd_re_and_p2_le hL hp hp2L (by have := (Finset.mem_Ioc.mp hg).1; omega)
              (Finset.mem_Ioc.mp hg).2)
      _ = (216 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * ∑ g ∈ Finset.Ioc G_s L, (1 : ℝ) / (g : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (216 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (2 / (G_s : ℝ)) :=
          mul_le_mul_of_nonneg_left (seam_harmonic_sq_tail hGs) (by positivity)
      _ = 432 * (L : ℝ) ^ 4 / ((G_s : ℝ) * (p : ℝ) ^ 2) := by ring
  have hP₄ : (P₄.card : ℝ) ≤ 240 * (L : ℝ) ^ 4 / ((E₂ : ℝ) * (p : ℝ) ^ 2) := by
    have hq₂_pos : 1 ≤ q₂ := Nat.mul_pos (Nat.one_le_pow 2 p hp.pos) (by positivity)
    have hq₂_ge : (E₂ : ℝ) * (p : ℝ) ^ 2 ≤ (q₂ : ℝ) := by
      have h1 : E₂ < 2 ^ (Nat.log 2 E₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) E₂
      have h2 : E₂ * p ^ 2 ≤ p ^ 2 * 2 ^ (Nat.log 2 E₂ + 1) := by nlinarith
      exact_mod_cast h2
    refine (hcnt_dvd q₂ hq₂_pos).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by have := hp.pos; positivity) hq₂_ge
  have hP₅ : (P₅.card : ℝ) ≤ 480 * (L : ℝ) ^ 4 / ((B_s : ℝ) * (p : ℝ) ^ 2) := by
    have h1 : (P₅.card : ℝ) ≤ ∑ s ∈ Finset.Ioc B_s (2 * L),
        ((B2.filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 * s ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (P₅.card : ℝ) ≤ ∑ s ∈ Finset.Ioc B_s (2 * L),
            (240 * (L : ℝ) ^ 4 / ((p : ℝ) ^ 2 * (s : ℝ) ^ 2)) :=
          h1.trans (Finset.sum_le_sum fun s hs => by
            have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp hs).1; omega
            have h := hcnt_dvd (p ^ 2 * s ^ 2) (Nat.mul_pos (Nat.one_le_pow 2 p hp.pos) (by positivity))
            push_cast at h; exact h)
      _ = (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * ∑ s ∈ Finset.Ioc B_s (2 * L), (1 : ℝ) / (s : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 2) * (2 / (B_s : ℝ)) :=
          mul_le_mul_of_nonneg_left (seam_harmonic_sq_tail hBs) (by positivity)
      _ = 480 * (L : ℝ) ^ 4 / ((B_s : ℝ) * (p : ℝ) ^ 2) := by ring
  have hunion : (P_all.card : ℝ) ≤ (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) + (P₄.card : ℝ) + (P₅.card : ℝ) := by
    have hnat : P_all.card ≤ P₁.card + P₂.card + P₃.card + P₄.card + P₅.card :=
      (Finset.card_le_card hsub).trans (by
        calc (P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅).card
            ≤ (P₁ ∪ P₂ ∪ P₃ ∪ P₄).card + P₅.card := Finset.card_union_le _ _
          _ ≤ (P₁ ∪ P₂ ∪ P₃).card + P₄.card + P₅.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (P₁ ∪ P₂).card + P₃.card + P₄.card + P₅.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ P₁.card + P₂.card + P₃.card + P₄.card + P₅.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _)
    exact_mod_cast hnat
  linarith

/-! ### Section 2: Good-`t₀` Gauss Basis Box & `r_sf`-Range Exponential Tail -/

set_option maxHeartbeats 800000 in
/-- For a good `t₀` (no nonzero vector in `Λ(p^2, t₀)` has `z2NormSq < (p / K_lat)^2`),
extract a Gauss-reduced basis `(v₁, v₂)` of `Λ(p^2, t₀)` with `z2Det v₁ v₂ = p^2` such that every
`z ∈ boxPrimOdd L ∩ Λ(p^2, t₀)` has unique primitive coordinates `(u, v) ∈ [-M', M']^2` where
`M' = 4 * (L * K_lat / p + 1)`. -/
lemma seam_good_t0_basis_box {L p K_lat t₀ : ℕ} (hp : p.Prime) (hK : 1 ≤ K_lat) (hKp : K_lat ≤ p)
    (hgood : ∀ v : ℤ × ℤ, v ≠ (0, 0) → InCongLattice (p ^ 2) t₀ v →
      ((p / K_lat : ℕ) : ℤ) ^ 2 ≤ z2NormSq v) :
    ∃ v₁ v₂ : ℤ × ℤ,
      InCongLattice (p ^ 2) t₀ v₁ ∧ InCongLattice (p ^ 2) t₀ v₂ ∧
      z2Det v₁ v₂ = ((p ^ 2 : ℕ) : ℤ) ∧
      let M' := 4 * (L * K_lat / p + 1)
      ∀ z ∈ boxPrimOdd L, InCongLattice (p ^ 2) t₀ z →
        ∃ u v : ℤ,
          z = (u * v₁.1 + v * v₂.1, u * v₁.2 + v * v₂.2) ∧
          u ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ∧
          v ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ∧
          Int.gcd u v = 1 := by
  have hp2_ge1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  obtain ⟨v₁, v₂, hv1, hv2, hdet, hv1_pos, hv12, _, hprod⟩ :=
    exists_gauss_reduced_basis (p ^ 2) t₀ hp2_ge1
  refine ⟨v₁, v₂, hv1, hv2, hdet, ?_⟩
  dsimp only
  set M' := 4 * (L * K_lat / p + 1)
  have hv1_ne : v₁ ≠ (0, 0) := by
    intro h0; rw [h0] at hv1_pos; simp [z2NormSq] at hv1_pos
  have hv1_lb : ((p / K_lat : ℕ) : ℤ) ^ 2 ≤ z2NormSq v₁ := hgood v₁ hv1_ne hv1
  -- Since `1 ≤ K_lat ≤ p`, `p ≤ 2 * (p / K_lat) * K_lat`, so `z2NormSq v₂ ≤ 6 * p^2 * K_lat^2`.
  have hp_le_2 : p ≤ 2 * (p / K_lat) * K_lat := by
    have hdiv_ge1 : 1 ≤ p / K_lat := Nat.div_pos hKp (by omega)
    have hlt : p < (p / K_lat + 1) * K_lat := by
      have := Nat.lt_div_mul_add (a := p) (b := K_lat) (by omega); nlinarith
    nlinarith
  have hv1_sq_lb : (p : ℤ) ^ 2 ≤ 4 * (K_lat : ℤ) ^ 2 * z2NormSq v₁ := by
    have h1 : (p : ℤ) ≤ 2 * ((p / K_lat : ℕ) : ℤ) * (K_lat : ℤ) := by exact_mod_cast hp_le_2
    have h2 : (p : ℤ) ^ 2 ≤ (2 * ((p / K_lat : ℕ) : ℤ) * (K_lat : ℤ)) ^ 2 := by nlinarith
    nlinarith
  have hv2_ub : z2NormSq v₂ ≤ 6 * (p : ℤ) ^ 2 * (K_lat : ℤ) ^ 2 := by
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
    have h1 : 3 * ((p : ℤ) ^ 2) * z2NormSq v₂ ≤ 3 * (4 * (K_lat : ℤ) ^ 2 * z2NormSq v₁) * z2NormSq v₂ := by
      have hv2_nn := z2NormSq_nonneg v₂
      nlinarith
    have h2 : 3 * (4 * (K_lat : ℤ) ^ 2 * z2NormSq v₁) * z2NormSq v₂ =
        4 * (K_lat : ℤ) ^ 2 * (3 * z2NormSq v₁ * z2NormSq v₂) := by ring
    have hprod' : 3 * z2NormSq v₁ * z2NormSq v₂ ≤ 4 * ((p : ℤ) ^ 2) ^ 2 := by
      simpa [Nat.cast_pow] using hprod
    have h3 : 3 * (p : ℤ) ^ 2 * z2NormSq v₂ ≤ 16 * (K_lat : ℤ) ^ 2 * (p : ℤ) ^ 4 := by
      nlinarith [sq_nonneg (K_lat : ℤ)]
    nlinarith
  intro z hz hLat_z
  obtain ⟨u, v, hz_eq, _, _, hu_le, hv_le⟩ := cramer_lattice_coords hp2_ge1 hv1 hv2 hdet hLat_z
  have hz_box := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  have hz1_le : |z.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz_box.1)
  have hz2_le : |z.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz_box.2)
  have hz_norm : z2NormSq z ≤ 2 * (L : ℤ) ^ 2 := by
    unfold z2NormSq
    have h1 : z.1 ^ 2 ≤ (L : ℤ) ^ 2 := by nlinarith [sq_abs z.1, abs_nonneg z.1]
    have h2 : z.2 ^ 2 ≤ (L : ℤ) ^ 2 := by nlinarith [sq_abs z.2, abs_nonneg z.2]
    linarith
  have hM'_ge : 4 * (L : ℤ) * (K_lat : ℤ) ≤ (M' : ℤ) * (p : ℤ) := by
    have h1 : L * K_lat < (L * K_lat / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := L * K_lat) (b := p) hp.pos; nlinarith
    have h2 : 4 * L * K_lat ≤ M' * p := by dsimp only [M']; nlinarith
    exact_mod_cast h2
  have hu_bd : |u| ≤ (M' : ℤ) := by
    have h1 : u ^ 2 * ((p : ℤ) ^ 2) ^ 2 ≤ (2 * (L : ℤ) ^ 2) * (6 * (p : ℤ) ^ 2 * (K_lat : ℤ) ^ 2) := by
      have h' : u ^ 2 * ((p : ℤ) ^ 2) ^ 2 ≤ z2NormSq z * z2NormSq v₂ := by
        simpa [Nat.cast_pow] using hu_le
      exact h'.trans (mul_le_mul hz_norm hv2_ub (z2NormSq_nonneg _) (by positivity))
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
    have h2 : u ^ 2 * (p : ℤ) ^ 2 ≤ 12 * (L : ℤ) ^ 2 * (K_lat : ℤ) ^ 2 := by nlinarith
    have h3 : (u * (p : ℤ)) ^ 2 ≤ ((M' : ℤ) * (p : ℤ)) ^ 2 := by
      have h12 : 12 * (L : ℤ) ^ 2 * (K_lat : ℤ) ^ 2 ≤ (4 * (L : ℤ) * (K_lat : ℤ)) ^ 2 := by nlinarith
      have hsq : (4 * (L : ℤ) * (K_lat : ℤ)) ^ 2 ≤ ((M' : ℤ) * (p : ℤ)) ^ 2 := by
        nlinarith [show (0 : ℤ) ≤ 4 * (L : ℤ) * (K_lat : ℤ) by positivity]
      have hrew : (u * (p : ℤ)) ^ 2 = u ^ 2 * (p : ℤ) ^ 2 := by ring
      linarith
    have h4 : |u * (p : ℤ)| ≤ (M' : ℤ) * (p : ℤ) := by
      nlinarith [sq_abs (u * (p : ℤ)), abs_nonneg (u * (p : ℤ)),
        show (0 : ℤ) ≤ (M' : ℤ) * (p : ℤ) by positivity]
    rw [abs_mul, abs_of_pos (by exact_mod_cast hp.pos : (0 : ℤ) < (p : ℤ))] at h4
    nlinarith [show (0 : ℤ) < (p : ℤ) by exact_mod_cast hp.pos]
  have hv_bd : |v| ≤ (M' : ℤ) := by
    have h1 : v ^ 2 * ((p : ℤ) ^ 2) ^ 2 ≤ (2 * (L : ℤ) ^ 2) * (6 * (p : ℤ) ^ 2 * (K_lat : ℤ) ^ 2) := by
      have h' : v ^ 2 * ((p : ℤ) ^ 2) ^ 2 ≤ z2NormSq z * z2NormSq v₁ := by
        simpa [Nat.cast_pow] using hv_le
      exact h'.trans (mul_le_mul hz_norm (hv12.trans hv2_ub) (z2NormSq_nonneg _) (by positivity))
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
    have h2 : v ^ 2 * (p : ℤ) ^ 2 ≤ 12 * (L : ℤ) ^ 2 * (K_lat : ℤ) ^ 2 := by nlinarith
    have h3 : (v * (p : ℤ)) ^ 2 ≤ ((M' : ℤ) * (p : ℤ)) ^ 2 := by
      have h12 : 12 * (L : ℤ) ^ 2 * (K_lat : ℤ) ^ 2 ≤ (4 * (L : ℤ) * (K_lat : ℤ)) ^ 2 := by nlinarith
      have hsq : (4 * (L : ℤ) * (K_lat : ℤ)) ^ 2 ≤ ((M' : ℤ) * (p : ℤ)) ^ 2 := by
        nlinarith [show (0 : ℤ) ≤ 4 * (L : ℤ) * (K_lat : ℤ) by positivity]
      have hrew : (v * (p : ℤ)) ^ 2 = v ^ 2 * (p : ℤ) ^ 2 := by ring
      linarith
    have h4 : |v * (p : ℤ)| ≤ (M' : ℤ) * (p : ℤ) := by
      nlinarith [sq_abs (v * (p : ℤ)), abs_nonneg (v * (p : ℤ)),
        show (0 : ℤ) ≤ (M' : ℤ) * (p : ℤ) by positivity]
    rw [abs_mul, abs_of_pos (by exact_mod_cast hp.pos : (0 : ℤ) < (p : ℤ))] at h4
    nlinarith [show (0 : ℤ) < (p : ℤ) by exact_mod_cast hp.pos]
  have hprim_uv : Int.gcd u v = 1 := by
    have hz_prim : Int.gcd z.1 z.2 = 1 := (Finset.mem_filter.mp hz).2.1
    set d := Int.gcd u v
    have hdu : (d : ℤ) ∣ u := Int.gcd_dvd_left u v
    have hdv : (d : ℤ) ∣ v := Int.gcd_dvd_right u v
    have hd1 : (d : ℤ) ∣ z.1 := by
      rw [hz_eq]; exact dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
    have hd2 : (d : ℤ) ∣ z.2 := by
      rw [hz_eq]; exact dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
    have hd_gcd : d ∣ Int.gcd z.1 z.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
    rw [hz_prim] at hd_gcd
    exact Nat.eq_one_of_dvd_one hd_gcd
  exact ⟨u, v, hz_eq, Finset.mem_Icc.mpr (abs_le.mp hu_bd), Finset.mem_Icc.mpr (abs_le.mp hv_bd), hprim_uv⟩

/-- Exponential tail bound for `r_sf` outside `[R_lo, R_hi]` on a good pair. -/
lemma seam_r_sf_range_exp_le {Δ' e g m' r_sf D E₂ G_s B_s Δ_min R_lo R_hi : ℕ} {c_exp U_hi : ℝ}
    (hc : 0 ≤ c_exp) (hD : 1 ≤ D) (hrsf : 1 ≤ r_sf) (hΔ_min : 1 ≤ Δ_min)
    (he : 2 ^ e ≤ E₂) (hg : 1 ≤ g) (hg_le : g ≤ G_s) (hm' : 1 ≤ m') (hm'_le : m' ≤ B_s)
    (hΔ_lo : Δ_min ≤ Δ') (hΔ_hi : (Δ' : ℝ) ≤ U_hi)
    (hRlo : (R_lo : ℝ) * Real.exp c_exp ≤ (Δ_min : ℝ) / ((E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ)))
    (hRhi : U_hi / (D : ℝ) * Real.exp c_exp ≤ (R_hi : ℝ))
    (hout : r_sf < R_lo ∨ R_hi < r_sf) :
    Real.exp (-(Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))) ^ 2) ≤
      Real.exp (-c_exp ^ 2) := by
  have hden_pos : (0 : ℝ) < ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) := by positivity
  have hE₂_pos : (0 : ℝ) < (E₂ : ℝ) := by
    have : 1 ≤ E₂ := (Nat.one_le_pow e 2 (by norm_num)).trans he; exact_mod_cast this
  have hGs_pos : (0 : ℝ) < (G_s : ℝ) := by exact_mod_cast hg.trans hg_le
  have hBs_pos : (0 : ℝ) < (B_s : ℝ) := by exact_mod_cast hm'.trans hm'_le
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hΔ_pos : (0 : ℝ) < (Δ' : ℝ) := by exact_mod_cast hΔ_min.trans hΔ_lo
  refine Real.exp_le_exp.mpr ?_
  rw [neg_le_neg_iff]
  have habs_ge : c_exp ≤ |Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))| := by
    rcases hout with hlt | hgt
    · have hrsf_le : (r_sf : ℝ) ≤ (R_lo : ℝ) := by exact_mod_cast hlt.le
      have hprod_le : ((2 ^ e * g * m' ^ 2 * D : ℕ) : ℝ) ≤ (E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ) := by
        push_cast
        have h1 : ((2 : ℝ) ^ e) ≤ (E₂ : ℝ) := by exact_mod_cast he
        have h2 : (g : ℝ) ≤ (G_s : ℝ) := by exact_mod_cast hg_le
        have h3 : (m' : ℝ) ^ 2 ≤ (B_s : ℝ) ^ 2 := by
          have hmb : (m' : ℝ) ≤ (B_s : ℝ) := by exact_mod_cast hm'_le
          nlinarith
        have h12 : (2 : ℝ) ^ e * (g : ℝ) ≤ (E₂ : ℝ) * (G_s : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have h123 : (2 : ℝ) ^ e * (g : ℝ) * (m' : ℝ) ^ 2 ≤ (E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 :=
          mul_le_mul h12 h3 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h123 hD_pos.le
      have hrat_ge : Real.exp c_exp ≤ (Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) := by
        rw [le_div_iff₀ hden_pos]
        have h1 : (r_sf : ℝ) * Real.exp c_exp ≤ (Δ_min : ℝ) / ((E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ)) :=
          (mul_le_mul_of_nonneg_right hrsf_le (Real.exp_pos _).le).trans hRlo
        have h2 : (r_sf : ℝ) * Real.exp c_exp * ((E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ)) ≤ (Δ_min : ℝ) :=
          (le_div_iff₀ (by positivity)).mp h1
        have h3 : Real.exp c_exp * ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) ≤
            (r_sf : ℝ) * Real.exp c_exp * ((E₂ : ℝ) * (G_s : ℝ) * (B_s : ℝ) ^ 2 * (D : ℝ)) := by
          have hrew : ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) =
              (r_sf : ℝ) * ((2 ^ e * g * m' ^ 2 * D : ℕ) : ℝ) := by push_cast; ring
          rw [hrew]
          have hfac : Real.exp c_exp * ((r_sf : ℝ) * ((2 ^ e * g * m' ^ 2 * D : ℕ) : ℝ)) =
              ((r_sf : ℝ) * Real.exp c_exp) * ((2 ^ e * g * m' ^ 2 * D : ℕ) : ℝ) := by ring
          rw [hfac]
          exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
        exact h3.trans (h2.trans (by exact_mod_cast hΔ_lo))
      have hlog_ge : c_exp ≤ Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ)) := by
        calc c_exp = Real.log (Real.exp c_exp) := (Real.log_exp c_exp).symm
          _ ≤ Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ)) :=
              Real.log_le_log (Real.exp_pos _) hrat_ge
      exact hlog_ge.trans (le_abs_self _)
    · have hrsf_ge : (R_hi : ℝ) ≤ (r_sf : ℝ) := by exact_mod_cast hgt.le
      have hprod_ge : (D : ℝ) * (r_sf : ℝ) ≤ ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ e * g * m' ^ 2 :=
          Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow e 2 (by norm_num)) hg) (Nat.pow_pos hm')
        have h2 : D * r_sf ≤ 2 ^ e * g * m' ^ 2 * r_sf * D := by
          calc D * r_sf = 1 * (r_sf * D) := by ring
            _ ≤ (2 ^ e * g * m' ^ 2) * (r_sf * D) := Nat.mul_le_mul_right _ h1
            _ = 2 ^ e * g * m' ^ 2 * r_sf * D := by ring
        exact_mod_cast h2
      have hrat_le : (Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) ≤ Real.exp (-c_exp) := by
        rw [div_le_iff₀ hden_pos, Real.exp_neg]
        have h1 : U_hi / (D : ℝ) * Real.exp c_exp ≤ (r_sf : ℝ) := hRhi.trans hrsf_ge
        have h2 : U_hi * Real.exp c_exp ≤ (D : ℝ) * (r_sf : ℝ) := by
          rw [div_mul_eq_mul_div] at h1
          have := (div_le_iff₀ hD_pos).mp h1
          linarith
        have h3 : (Δ' : ℝ) * Real.exp c_exp ≤ ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_right hΔ_hi (Real.exp_pos _).le).trans (h2.trans hprod_ge)
        rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos c_exp)]
        linarith
      have hlog_le : Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ)) ≤ -c_exp := by
        calc Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))
            ≤ Real.log (Real.exp (-c_exp)) := Real.log_le_log (div_pos hΔ_pos hden_pos) hrat_le
          _ = -c_exp := Real.log_exp _
      exact (by linarith : c_exp ≤ -Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))).trans
        (neg_le_abs _)
  nlinarith [sq_abs (Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ))),
    abs_nonneg (Real.log ((Δ' : ℝ) / ((2 ^ e * g * m' ^ 2 * r_sf * D : ℕ) : ℝ)))]

/-! ### Section 3: Grid-Box Partition, Fourier+QLS Square-Box Bound & `r_sf` Factorization -/

def seamGridIdx (M' s_b : ℕ) (p : ℤ × ℤ) : ℕ × ℕ :=
  ((p.1 + (M' : ℤ)).toNat / s_b, (p.2 + (M' : ℤ)).toNat / s_b)

lemma seamGridIdx_mem_range {M' K_box : ℕ} (hK : 1 ≤ K_box) {p : ℤ × ℤ}
    (hp : p ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ)) :
    seamGridIdx M' (2 * M' / K_box + 1) p ∈ Finset.range K_box ×ˢ Finset.range K_box := by
  set s_b := 2 * M' / K_box + 1
  have hlt_mul : 2 * M' < K_box * s_b := by
    have := Nat.lt_div_mul_add (a := 2 * M') (b := K_box) (by omega)
    dsimp only [s_b]; nlinarith
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  rcases Finset.mem_Icc.mp h1 with ⟨h1l, h1u⟩
  rcases Finset.mem_Icc.mp h2 with ⟨h2l, h2u⟩
  have hn1 : (p.1 + (M' : ℤ)).toNat ≤ 2 * M' := by omega
  have hn2 : (p.2 + (M' : ℤ)).toNat ≤ 2 * M' := by omega
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
  · exact Nat.div_lt_of_lt_mul (by nlinarith)
  · exact Nat.div_lt_of_lt_mul (by nlinarith)

lemma seamGridIdx_diam_le {M' s_b : ℕ} (hs : 1 ≤ s_b) {p q : ℤ × ℤ}
    (hp : p ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ))
    (hq : q ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ))
    (heq : seamGridIdx M' s_b p = seamGridIdx M' s_b q) :
    |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ) := by
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  rcases Finset.mem_Icc.mp hp1 with ⟨hp1l, _⟩
  rcases Finset.mem_Icc.mp hp2 with ⟨hp2l, _⟩
  rcases Finset.mem_Icc.mp hq1 with ⟨hq1l, _⟩
  rcases Finset.mem_Icc.mp hq2 with ⟨hq2l, _⟩
  have h1 : (p.1 + (M' : ℤ)).toNat / s_b = (q.1 + (M' : ℤ)).toNat / s_b := congrArg Prod.fst heq
  have h2 : (p.2 + (M' : ℤ)).toNat / s_b = (q.2 + (M' : ℤ)).toNat / s_b := congrArg Prod.snd heq
  have hdiff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a.toNat / s_b = b.toNat / s_b → |a - b| ≤ (s_b : ℤ) := by
    intro a b ha hb hd
    have hpos : 0 < s_b := by omega
    have ha_lo : ((a.toNat / s_b) * s_b : ℤ) ≤ a := by
      rw [← Int.toNat_of_nonneg ha]; exact_mod_cast Nat.div_mul_le_self a.toNat s_b
    have ha_hi : a < (((a.toNat / s_b) * s_b : ℕ) : ℤ) + (s_b : ℤ) := by
      have hlt : a.toNat < (a.toNat / s_b) * s_b + s_b := by
        have := Nat.lt_div_mul_add (a := a.toNat) (b := s_b) hpos; nlinarith
      rw [← Int.toNat_of_nonneg ha]; exact_mod_cast hlt
    have hb_lo : ((a.toNat / s_b) * s_b : ℤ) ≤ b := by
      rw [← Int.toNat_of_nonneg hb]; exact_mod_cast (hd ▸ Nat.div_mul_le_self b.toNat s_b)
    have hb_hi : b < (((a.toNat / s_b) * s_b : ℕ) : ℤ) + (s_b : ℤ) := by
      have hlt : b.toNat < (a.toNat / s_b) * s_b + s_b := by
        rw [hd]; have := Nat.lt_div_mul_add (a := b.toNat) (b := s_b) hpos; nlinarith
      rw [← Int.toNat_of_nonneg hb]; exact_mod_cast hlt
    rw [abs_le]
    have ha_lo' : (((a.toNat / s_b) * s_b : ℕ) : ℤ) ≤ a := by push_cast at ha_lo ⊢; exact ha_lo
    have hb_lo' : (((a.toNat / s_b) * s_b : ℕ) : ℤ) ≤ b := by push_cast at hb_lo ⊢; exact hb_lo
    constructor <;> linarith
  constructor
  · simpa [sub_add_sub_cancel] using hdiff (p.1 + (M' : ℤ)) (q.1 + (M' : ℤ)) (by omega) (by omega) h1
  · simpa [sub_add_sub_cancel] using hdiff (p.2 + (M' : ℤ)) (q.2 + (M' : ℤ)) (by omega) (by omega) h2

lemma seam_grid_sum_sqrt_le {K_box M' s_b : ℕ} {S : Finset (ℤ × ℤ)}
    (hmap : ∀ p ∈ S, seamGridIdx M' s_b p ∈ Finset.range K_box ×ˢ Finset.range K_box) :
    ∑ i ∈ Finset.range K_box ×ˢ Finset.range K_box,
      Real.sqrt (((S.filter (fun p => seamGridIdx M' s_b p = i)).card : ℕ) : ℝ) ≤
      (K_box : ℝ) * Real.sqrt (S.card : ℝ) := by
  set G := Finset.range K_box ×ˢ Finset.range K_box
  have hpart : ∑ i ∈ G, ((S.filter (fun p => seamGridIdx M' s_b p = i)).card : ℝ) = (S.card : ℝ) := by
    have hnat : ∑ i ∈ G, (S.filter (fun p => seamGridIdx M' s_b p = i)).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨seamGridIdx M' s_b p, hmap p hp, hp, rfl⟩⟩
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G
    (fun _ => (1 : ℝ))
    (fun i => Real.sqrt (((S.filter (fun p => seamGridIdx M' s_b p = i)).card : ℕ) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hcs
  rw [hpart] at hcs
  have hGcard : (G.card : ℝ) = (K_box : ℝ) ^ 2 := by
    dsimp only [G]; rw [Finset.card_product, Finset.card_range]; push_cast; ring
  rw [hGcard] at hcs
  have hlhs_nn : 0 ≤ ∑ i ∈ G, Real.sqrt (((S.filter (fun p => seamGridIdx M' s_b p = i)).card : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hrhs_sq : ((K_box : ℝ) * Real.sqrt (S.card : ℝ)) ^ 2 = (K_box : ℝ) ^ 2 * (S.card : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith [mul_nonneg (Nat.cast_nonneg K_box) (Real.sqrt_nonneg (S.card : ℝ))]

/-- On any active square pair `(B₁, B₂)` of side `s_b` in `[-M', M']^2` containing a pair
`(p1_0, p2_0)` with `Δ_min ≤ |z2Det p1_0 p2_0|`, if `8 * M' * s_b ≤ Δ_min`, then every
`(p₁, p₂) ∈ B₁ × B₂` satisfies `Δ_min / 2 ≤ |z2Det p₁ p₂|` AND constant `intSign`. -/
lemma seam_active_box_det_and_sign {M' s_b Δ_min : ℕ}
    {B₁ B₂ : Finset (ℤ × ℤ)}
    (hB₁_box : B₁ ⊆ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ))
    (hB₂_box : B₂ ⊆ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ))
    (hB₁_diam : ∀ p q, p ∈ B₁ → q ∈ B₁ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hB₂_diam : ∀ p q, p ∈ B₂ → q ∈ B₂ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hsmall : 8 * M' * s_b < Δ_min)
    {p1_0 p2_0 : ℤ × ℤ} (hp1_0 : p1_0 ∈ B₁) (hp2_0 : p2_0 ∈ B₂)
    (hdet0 : Δ_min ≤ (z2Det p1_0 p2_0).natAbs) :
    ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂,
      Δ_min / 2 ≤ (z2Det p₁ p₂).natAbs ∧ intSign (z2Det p₁ p₂) = intSign (z2Det p1_0 p2_0) := by
  intro p₁ hp₁ p₂ hp₂
  have hbox : ∀ p ∈ B₁ ∪ B₂, |p.1| ≤ (M' : ℤ) ∧ |p.2| ≤ (M' : ℤ) := by
    intro p hp
    have hmem : p ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ) := by
      rcases Finset.mem_union.mp hp with h | h
      · exact hB₁_box h
      · exact hB₂_box h
    exact ⟨abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1),
      abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2)⟩
  have h1 := hbox p₁ (Finset.mem_union_left _ hp₁)
  have h2 := hbox p₂ (Finset.mem_union_right _ hp₂)
  have h10 := hbox p1_0 (Finset.mem_union_left _ hp1_0)
  have h20 := hbox p2_0 (Finset.mem_union_right _ hp2_0)
  have hd1 := hB₁_diam p₁ p1_0 hp₁ hp1_0
  have hd2 := hB₂_diam p₂ p2_0 hp₂ hp2_0
  have hdiff : |z2Det p₁ p₂ - z2Det p1_0 p2_0| ≤ 4 * (M' : ℤ) * (s_b : ℤ) := by
    have hid : z2Det p₁ p₂ - z2Det p1_0 p2_0 =
        (p₁.1 - p1_0.1) * p₂.2 + p1_0.1 * (p₂.2 - p2_0.2) -
        ((p₁.2 - p1_0.2) * p₂.1 + p1_0.2 * (p₂.1 - p2_0.1)) := by unfold z2Det; ring
    rw [hid]
    have hmul : ∀ a b : ℤ, |a| ≤ (s_b : ℤ) → |b| ≤ (M' : ℤ) → |a * b| ≤ (M' : ℤ) * (s_b : ℤ) := by
      intro a b ha hb; rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    have hmul' : ∀ a b : ℤ, |a| ≤ (M' : ℤ) → |b| ≤ (s_b : ℤ) → |a * b| ≤ (M' : ℤ) * (s_b : ℤ) := by
      intro a b ha hb; rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
    have t1 := hmul _ _ hd1.1 h2.2
    have t2 := hmul' _ _ h10.1 hd2.2
    have t3 := hmul _ _ hd1.2 h2.1
    have t4 := hmul' _ _ h10.2 hd2.1
    calc |(p₁.1 - p1_0.1) * p₂.2 + p1_0.1 * (p₂.2 - p2_0.2) -
            ((p₁.2 - p1_0.2) * p₂.1 + p1_0.2 * (p₂.1 - p2_0.1))|
        ≤ |(p₁.1 - p1_0.1) * p₂.2 + p1_0.1 * (p₂.2 - p2_0.2)| +
            |(p₁.2 - p1_0.2) * p₂.1 + p1_0.2 * (p₂.1 - p2_0.1)| := abs_sub _ _
      _ ≤ (|(p₁.1 - p1_0.1) * p₂.2| + |p1_0.1 * (p₂.2 - p2_0.2)|) +
            (|(p₁.2 - p1_0.2) * p₂.1| + |p1_0.2 * (p₂.1 - p2_0.1)|) :=
          (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ 4 * (M' : ℤ) * (s_b : ℤ) := by linarith
  have hdet0_Z : (Δ_min : ℤ) ≤ |z2Det p1_0 p2_0| := by
    have : ((z2Det p1_0 p2_0).natAbs : ℤ) = |z2Det p1_0 p2_0| := Int.natCast_natAbs _
    linarith [show (Δ_min : ℤ) ≤ ((z2Det p1_0 p2_0).natAbs : ℤ) by exact_mod_cast hdet0]
  have hsmall_Z : 8 * (M' : ℤ) * (s_b : ℤ) < (Δ_min : ℤ) := by exact_mod_cast hsmall
  have h4_lt : 2 * (4 * (M' : ℤ) * (s_b : ℤ)) < (Δ_min : ℤ) := by linarith
  constructor
  · have hna : ((z2Det p₁ p₂).natAbs : ℤ) = |z2Det p₁ p₂| := Int.natCast_natAbs _
    have htri : |z2Det p1_0 p2_0| - |z2Det p₁ p₂ - z2Det p1_0 p2_0| ≤ |z2Det p₁ p₂| := by
      have := abs_sub_abs_le_abs_sub (z2Det p1_0 p2_0) (z2Det p₁ p₂)
      rw [abs_sub_comm] at this; linarith
    omega
  · unfold intSign
    rcases le_or_gt 0 (z2Det p1_0 p2_0) with hpos0 | hneg0
    · have hge1 : 0 ≤ z2Det p₁ p₂ := by
        rw [abs_of_nonneg hpos0] at hdet0_Z
        have := (abs_le.mp hdiff).1; linarith [show (0 : ℤ) ≤ 4 * (M' : ℤ) * (s_b : ℤ) by positivity]
      simp [hpos0, hge1]
    · have hlt1 : z2Det p₁ p₂ < 0 := by
        rw [abs_of_neg hneg0] at hdet0_Z
        have := (abs_le.mp hdiff).2; linarith [show (0 : ℤ) ≤ 4 * (M' : ℤ) * (s_b : ℤ) by positivity]
      simp [not_le.mpr hneg0, not_le.mpr hlt1]

set_option maxHeartbeats 800000 in
/-- Fourier-truncated + QLS bound for a single active square pair `(B₁, B₂)` with Gaussian weight
`exp(-(log(|z2Det p₁ p₂| / (C_scale * r)))^2)`. -/
theorem seam_fixed_tuple_square_box_bound {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R T_τ D₀ Q_det g s_b Δ_lo : ℕ}
    (hM : 1 ≤ M) (hR : 1 ≤ R) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * R)
    (hg : 1 ≤ g) (hΔ : 1 ≤ Δ_lo)
    (v₁ v₂ : ℤ × ℤ)
    {B₁ B₂ : Finset (ℤ × ℤ)}
    (hB₁_box : B₁ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hB₂_box : B₂ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hB₁_diam : ∀ p q, p ∈ B₁ → q ∈ B₁ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hB₂_diam : ∀ p q, p ∈ B₂ → q ∈ B₂ → |p.1 - q.1| ≤ (s_b : ℤ) ∧ |p.2 - q.2| ≤ (s_b : ℤ))
    (hB₁_prim : ∀ p ∈ B₁, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hB₂_prim : ∀ p ∈ B₂, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hB_det_ge : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, Δ_lo ≤ (z2Det p₁ p₂).natAbs)
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w₀ : ℕ → ℂ} (hw₀ : ∀ r, ‖w₀ r‖ ≤ 1) {C_scale T_f : ℝ} (hCscale : 0 < C_scale) (hTf : 1 ≤ T_f) :
    let Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
    let L_f := 2 * M + 2
    let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
        ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
      if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w₀ r * (Real.exp (-(Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (C_scale * (r : ℝ)))) ^ 2) : ℂ) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0‖ ≤
      (2 * T_f) * B_tot * Real.sqrt ((B₁.card : ℝ) * (B₂.card : ℝ)) +
      (4 * Real.exp (-(T_f ^ 2) / 4) + 8 * T_f ^ 2 * (M : ℝ) * (s_b : ℝ) / (Δ_lo : ℝ)) *
        ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
  dsimp only
  set Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  set L_f := 2 * M + 2
  set K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
  set M_qls : ℝ := (D₀ : ℝ) +
    4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
  set B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
  set I_set : Set ℝ := Set.Icc (-T_f) T_f
  set c_pi : ℂ := ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ)
  let Rfilt (p₁ p₂ : ℤ × ℤ) : Finset ℕ :=
    Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs)
  let uVal (p₁ p₂ : ℤ × ℤ) (r : ℕ) : ℝ :=
    Real.log (((z2Det p₁ p₂).natAbs : ℝ) / (C_scale * (r : ℝ)))
  let kerApprox (p₁ p₂ : ℤ × ℤ) (r : ℕ) : ℂ :=
    c_pi * ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
      Complex.exp (Complex.I * (ξ : ℂ) * (uVal p₁ p₂ r : ℂ))
  let S_orig : ℂ :=
    ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
      if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Rfilt p₁ p₂,
          w₀ r * (Real.exp (-(uVal p₁ p₂ r) ^ 2) : ℂ) * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0
  let S_approx : ℂ :=
    ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
      if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Rfilt p₁ p₂,
          w₀ r * kerApprox p₁ p₂ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0
  -- Step 1: Truncation error `‖S_orig - S_approx‖ ≤ 4 * exp(-T_f^2 / 4) * ∑ τ(|Δ'|)`
  have herr_trunc : ‖S_orig - S_approx‖ ≤
      (4 * Real.exp (-(T_f ^ 2) / 4)) *
        ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
    have hdiff : S_orig - S_approx =
        ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Rfilt p₁ p₂,
              w₀ r * ((Real.exp (-(uVal p₁ p₂ r) ^ 2) : ℂ) - kerApprox p₁ p₂ r) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0 := by
      dsimp only [S_orig, S_approx]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs
      · rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      · simp
    rw [hdiff, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => ?_)
    split_ifs with hQ
    · have hdet_pos : 0 < (z2Det p₁ p₂).natAbs := by
        have := hB_det_ge p₁ hp₁ p₂ hp₂; omega
      have hcard_R : (Rfilt p₁ p₂).card ≤ (z2Det p₁ p₂).natAbs.divisors.card := by
        refine Finset.card_le_card fun r hr => ?_
        have hdvd := (Finset.mem_filter.mp hr).2.1
        exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hdvd, hdet_pos.ne'⟩
      have hnorm_inner : ‖∑ r ∈ Rfilt p₁ p₂,
            w₀ r * ((Real.exp (-(uVal p₁ p₂ r) ^ 2) : ℂ) - kerApprox p₁ p₂ r) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤
          (4 * Real.exp (-(T_f ^ 2) / 4)) * ((Rfilt p₁ p₂).card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ r ∈ Rfilt p₁ p₂, ‖w₀ r * ((Real.exp (-(uVal p₁ p₂ r) ^ 2) : ℂ) - kerApprox p₁ p₂ r) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖
            ≤ ∑ _r ∈ Rfilt p₁ p₂, (4 * Real.exp (-(T_f ^ 2) / 4)) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_mul, norm_mul]
              have hjs : ‖(jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]
                exact_mod_cast (by
                  rcases jacobiSym.trichotomy (a' p₁ * a' p₂) r with h | h | h <;> simp [h] :
                  |(jacobiSym (a' p₁ * a' p₂) r : ℤ)| ≤ 1)
              have htr := gaussian_fourier_trunc_err (uVal p₁ p₂ r) hTf
              calc ‖w₀ r‖ * ‖(Real.exp (-(uVal p₁ p₂ r) ^ 2) : ℂ) - kerApprox p₁ p₂ r‖ *
                    ‖(jacobiSym (a' p₁ * a' p₂) r : ℂ)‖
                  ≤ 1 * (4 * Real.exp (-(T_f ^ 2) / 4)) * 1 :=
                    mul_le_mul (mul_le_mul (hw₀ r) htr (norm_nonneg _) (by norm_num)) hjs
                      (norm_nonneg _) (by positivity)
                _ = 4 * Real.exp (-(T_f ^ 2) / 4) := by ring
          _ = (4 * Real.exp (-(T_f ^ 2) / 4)) * ((Rfilt p₁ p₂).card : ℝ) := by simp [mul_comm]
      rw [norm_mul, norm_mul]
      calc ‖β₁ p₁‖ * ‖β₂ p₂‖ * ‖∑ r ∈ Rfilt p₁ p₂, _‖
          ≤ 1 * 1 * ((4 * Real.exp (-(T_f ^ 2) / 4)) * ((Rfilt p₁ p₂).card : ℝ)) :=
            mul_le_mul (mul_le_mul (hβ₁ p₁) (hβ₂ p₂) (norm_nonneg _) (by norm_num)) hnorm_inner
              (norm_nonneg _) (by norm_num)
        _ ≤ (4 * Real.exp (-(T_f ^ 2) / 4)) * (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) := by
            rw [one_mul, one_mul]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_R) (by positivity)
    · simp
  -- Step 2: Swap finite sum inside `∫ ξ in I_set` and bound by `2 * T_f * sup_{|ξ| ≤ T_f} ‖F ξ‖`
  let F (ξ : ℝ) : ℂ :=
    ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
      if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
        ∑ r ∈ Rfilt p₁ p₂,
          (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0
  have hS_approx_eq : S_approx = c_pi * ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * F ξ := by
    have hterm_eq : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, ∀ r ∈ Rfilt p₁ p₂, ∀ ξ : ℝ,
        Complex.exp (Complex.I * (ξ : ℂ) * (uVal p₁ p₂ r : ℂ)) =
        Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ)) := by
      intro p₁ hp₁ p₂ hp₂ r hr ξ
      have hdet_pos : (0 : ℝ) < ((z2Det p₁ p₂).natAbs : ℝ) := by
        have := hB_det_ge p₁ hp₁ p₂ hp₂; exact_mod_cast (by omega : 0 < (z2Det p₁ p₂).natAbs)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        have hr_mem := mem_oddSqf_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        exact_mod_cast hr_mem.1
      have hlog : uVal p₁ p₂ r = Real.log ((z2Det p₁ p₂).natAbs : ℝ) - Real.log (C_scale * (r : ℝ)) :=
        Real.log_div hdet_pos.ne' (mul_pos hCscale hr_pos).ne'
      rw [hlog, ← Complex.exp_add]; congr 1; push_cast; ring
    have hint : ∀ g : ℝ → ℂ, Continuous g → IntegrableOn g I_set volume :=
      fun g hg => hg.continuousOn.integrableOn_Icc
    have hsum_int : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ → ℂ),
        (∀ i ∈ s, IntegrableOn (g i) I_set volume) →
        IntegrableOn (fun ξ => ∑ i ∈ s, g i ξ) I_set volume ∧
        (∑ i ∈ s, ∫ ξ in I_set, g i ξ) = ∫ ξ in I_set, ∑ i ∈ s, g i ξ := by
      intro ι _ s g hg
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp, by simp⟩
      | @insert a s ha ih =>
        have h1 : IntegrableOn (g a) I_set volume := hg a (Finset.mem_insert_self a s)
        have hih := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        have hsum_eq : (fun ξ => ∑ i ∈ insert a s, g i ξ) = fun ξ => g a ξ + ∑ i ∈ s, g i ξ :=
          funext fun ξ => Finset.sum_insert ha
        refine ⟨hsum_eq ▸ h1.add hih.1, ?_⟩
        rw [Finset.sum_insert ha, hih.2, ← MeasureTheory.integral_add h1 hih.1, hsum_eq]
    have hpull_r : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂,
        (∑ r ∈ Rfilt p₁ p₂, w₀ r * kerApprox p₁ p₂ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
        c_pi * ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
          Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
          ∑ r ∈ Rfilt p₁ p₂,
            (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ) := by
      intro p₁ hp₁ p₂ hp₂
      have h1 : ∀ r ∈ Rfilt p₁ p₂,
          w₀ r * kerApprox p₁ p₂ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ) =
          c_pi * ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
            Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
            ((w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ)) := by
        intro r hr
        dsimp only [kerApprox]
        rw [show w₀ r * (c_pi * ∫ ξ in I_set, _) * (jacobiSym (a' p₁ * a' p₂) r : ℂ) =
            c_pi * ((w₀ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) *
              ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
                Complex.exp (Complex.I * (ξ : ℂ) * (uVal p₁ p₂ r : ℂ))) by ring]
        congr 1
        rw [← integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
        rw [hterm_eq p₁ hp₁ p₂ hp₂ r hr ξ]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; congr 1
      rw [(hsum_int (Rfilt p₁ p₂)
        (fun r ξ => Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
          Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
          ((w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ))) (fun r _ => hint _ (by fun_prop))).2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
      rw [Finset.mul_sum]
    dsimp only [S_approx]
    have houter : ∀ p₁ ∈ B₁,
        (∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ * ∑ r ∈ Rfilt p₁ p₂, w₀ r * kerApprox p₁ p₂ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) =
        c_pi * ∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
          ∑ p₂ ∈ B₂,
            if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
              β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
              ∑ r ∈ Rfilt p₁ p₂,
                (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0 := by
      intro p₁ hp₁
      have h2 : ∀ p₂ ∈ B₂,
          (if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ * ∑ r ∈ Rfilt p₁ p₂, w₀ r * kerApprox p₁ p₂ r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) =
          c_pi * ∫ ξ in I_set,
            if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
              Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
                (β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
                ∑ r ∈ Rfilt p₁ p₂,
                  (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ))
            else 0 := by
        intro p₂ hp₂
        split_ifs
        · rw [hpull_r p₁ hp₁ p₂ hp₂]
          rw [show β₁ p₁ * β₂ p₂ * (c_pi * ∫ ξ in I_set, _) = c_pi * ((β₁ p₁ * β₂ p₂) * ∫ ξ in I_set, _) by ring]
          congr 1; rw [← integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ξ _ => by ring
        · simp
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]; congr 1
      rw [(hsum_int B₂
        (fun p₂ ξ => if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
          Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
            (β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
            ∑ r ∈ Rfilt p₁ p₂,
              (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ))
          else 0) (fun p₂ _ => by split_ifs; exact hint _ (by fun_prop); exact integrableOn_zero)).2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]; congr 1
    rw [(hsum_int B₁
      (fun p₁ ξ => Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
        ∑ p₂ ∈ B₂,
          if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
            ∑ r ∈ Rfilt p₁ p₂,
              (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0)
      (fun p₁ _ => by
        have hrew : (fun ξ : ℝ => Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
            ∑ p₂ ∈ B₂,
              if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
                β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
                ∑ r ∈ Rfilt p₁ p₂,
                  (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0) =
            fun ξ : ℝ => ∑ p₂ ∈ B₂,
              if (Q_det : ℤ) ∣ z2Det p₁ p₂ then
                Complex.exp (-((ξ : ℂ) ^ 2) / 4) *
                  (β₁ p₁ * β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂).natAbs : ℝ) : ℂ)) *
                  ∑ r ∈ Rfilt p₁ p₂,
                    (w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))) *
                      (jacobiSym (a' p₁ * a' p₂) r : ℂ))
              else 0 := funext fun ξ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
        rw [hrew]
        exact (hsum_int B₂ _ (fun p₂ _ => by split_ifs; exact hint _ (by fun_prop); exact integrableOn_zero)).1)).2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
    dsimp only [F]; rw [Finset.mul_sum]
  -- Step 3: Uniform bound on `‖Complex.exp (-ξ^2/4) * F ξ‖` for `ξ ∈ I_set`
  set B_sup : ℝ := B_tot * Real.sqrt ((B₁.card : ℝ) * (B₂.card : ℝ)) +
    (4 * T_f * (M : ℝ) * (s_b : ℝ) / (Δ_lo : ℝ)) *
      ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
        if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0
  have hF_bd : ∀ ξ ∈ I_set, ‖Complex.exp (-((ξ : ℂ) ^ 2) / 4) * F ξ‖ ≤ B_sup := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ T_f := abs_le.mpr (Set.mem_Icc.mp hξ)
    have hexp_le : ‖Complex.exp (-((ξ : ℂ) ^ 2) / 4)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-((ξ : ℂ) ^ 2) / 4).re = -(ξ ^ 2) / 4 := by
        have : -((ξ : ℂ) ^ 2) / 4 = ((-(ξ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
    have hw_bd : ∀ r : ℕ, ‖w₀ r * Complex.exp (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ))‖ ≤ 1 := by
      intro r; rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ)).re = 0 := by
        rw [show -Complex.I * (ξ : ℂ) * (Real.log (C_scale * (r : ℝ)) : ℂ) =
            ((-(ξ * Real.log (C_scale * (r : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [hre, Real.exp_zero, mul_one]; exact hw₀ r
    have hsq := seam_square_box_fourier_qls_le (T_τ := T_τ) (Q_det := Q_det) hC hε hPrimal hM hR hD₀ hD₀_le hg hΔ v₁ v₂
      hB₁_box hB₂_box hB₁_diam hB₂_diam hB₁_prim hB₂_prim hB_det_ge hβ₁ hβ₂ hw_bd ξ
    dsimp only at hsq
    have hsum_nn : 0 ≤ ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
        if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hF_le : ‖F ξ‖ ≤ B_sup := by
      refine hsq.trans ?_
      dsimp only [B_sup]
      have h1 : 4 * |ξ| * (M : ℝ) * (s_b : ℝ) / (Δ_lo : ℝ) ≤ 4 * T_f * (M : ℝ) * (s_b : ℝ) / (Δ_lo : ℝ) := by
        gcongr
      nlinarith
    rw [norm_mul]
    calc ‖Complex.exp (-((ξ : ℂ) ^ 2) / 4)‖ * ‖F ξ‖ ≤ 1 * B_sup :=
          mul_le_mul hexp_le hF_le (norm_nonneg _) (by norm_num)
      _ = B_sup := one_mul _
  have hc_pi_le : ‖c_pi‖ ≤ 1 := by
    dsimp only [c_pi]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]; linarith
  have hS_approx_le : ‖S_approx‖ ≤ (2 * T_f) * B_sup := by
    rw [hS_approx_eq, norm_mul]
    have hint_le : ‖∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * F ξ‖ ≤ (2 * T_f) * B_sup := by
      have hmeas : volume.real I_set = 2 * T_f := by
        dsimp only [I_set]
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring
      calc ‖∫ ξ in I_set, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * F ξ‖
          ≤ B_sup * volume.real I_set :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const (by
              dsimp only [I_set]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hF_bd
        _ = (2 * T_f) * B_sup := by rw [hmeas]; ring
    calc ‖c_pi‖ * ‖∫ ξ in I_set, _‖ ≤ 1 * ((2 * T_f) * B_sup) :=
          mul_le_mul hc_pi_le hint_le (norm_nonneg _) (by norm_num)
      _ = (2 * T_f) * B_sup := one_mul _
  have htri : ‖S_orig‖ ≤ ‖S_orig - S_approx‖ + ‖S_approx‖ := by
    calc ‖S_orig‖ = ‖(S_orig - S_approx) + S_approx‖ := by ring_nf
      _ ≤ ‖S_orig - S_approx‖ + ‖S_approx‖ := norm_add_le _ _
  calc ‖S_orig‖ ≤ ‖S_orig - S_approx‖ + ‖S_approx‖ := htri
    _ ≤ (4 * Real.exp (-(T_f ^ 2) / 4)) *
          (∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂, if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0) +
        (2 * T_f) * B_sup := add_le_add herr_trunc hS_approx_le
    _ = (2 * T_f) * B_tot * Real.sqrt ((B₁.card : ℝ) * (B₂.card : ℝ)) +
        (4 * Real.exp (-(T_f ^ 2) / 4) + 8 * T_f ^ 2 * (M : ℝ) * (s_b : ℝ) / (Δ_lo : ℝ)) *
          ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
            if (Q_det : ℤ) ∣ z2Det p₁ p₂ then (((z2Det p₁ p₂).natAbs.divisors.card : ℕ) : ℝ) else 0 := by
        dsimp only [B_sup]; ring

/-- Count of pairs `(p₁, p₂) ∈ ([-M', M']^2)^2` with `p₁.1 ≠ 0`, `p₂.1 ≠ 0`, and
`∃ h > B_u, h ∣ p₁.1 ∧ h ∣ p₂.1`: at most `162 * M'^4 / B_u`. -/
lemma seam_card_pairs_h_gt_le {M' B_u : ℕ} (hM : 1 ≤ M') (hBu : 1 ≤ B_u) :
    ((((Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ)) ×ˢ
       (Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ))).filter (fun z =>
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1)).card : ℝ) ≤
      162 * (M' : ℝ) ^ 4 / (B_u : ℝ) := by
  set Box := Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ)
  have hsub : (Box ×ˢ Box).filter (fun z =>
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1) ⊆
      (Finset.Ioc B_u M').biUnion fun h =>
        (Box.filter (fun p => (h : ℤ) ∣ p.1)) ×ˢ (Box.filter (fun p => (h : ℤ) ∣ p.1)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzB, hne1, _, h, hh_gt, hh1, hh2⟩
    rcases Finset.mem_product.mp hzB with ⟨hz1, hz2⟩
    have hna1 : z.1.1.natAbs ≤ M' := by
      have := Finset.mem_Icc.mp (Finset.mem_product.mp hz1).1; omega
    have hh_le : h ≤ M' := (Nat.le_of_dvd (Int.natAbs_pos.mpr hne1) (Int.natCast_dvd.mp hh1)).trans hna1
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_Ioc.mpr ⟨hh_gt, hh_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz1, hh1⟩, Finset.mem_filter.mpr ⟨hz2, hh2⟩⟩⟩
  have hsingle : ∀ h ∈ Finset.Ioc B_u M',
      ((Box.filter (fun p => (h : ℤ) ∣ p.1)).card : ℝ) ≤ 9 * (M' : ℝ) ^ 2 / (h : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := by have := (Finset.mem_Ioc.mp hh).1; omega
    have hhM : h ≤ M' := (Finset.mem_Ioc.mp hh).2
    have hmap : Box.filter (fun p => (h : ℤ) ∣ p.1) ⊆
        (Finset.Icc (-((M' / h : ℕ) : ℤ)) ((M' / h : ℕ) : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ)).image
          (fun ky => (ky.1 * (h : ℤ), ky.2)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpB, hdvd⟩
      rcases Finset.mem_product.mp hpB with ⟨hp1, hp2⟩
      rcases hdvd with ⟨k, hk⟩
      have hk_na : k.natAbs ≤ M' / h := by
        have h1 : h * k.natAbs = p.1.natAbs := by
          have := congrArg Int.natAbs hk; simpa [Int.natAbs_mul] using this.symm
        have h2 : p.1.natAbs ≤ M' := by have := Finset.mem_Icc.mp hp1; omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      refine Finset.mem_image.mpr ⟨(k, p.2), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), hp2⟩,
        Prod.ext (by linarith) rfl⟩
    have hcard_nat : (Box.filter (fun p => (h : ℤ) ∣ p.1)).card ≤ (2 * (M' / h) + 1) * (2 * M' + 1) := by
      have hI1 : (Finset.Icc (-((M' / h : ℕ) : ℤ)) ((M' / h : ℕ) : ℤ)).card = 2 * (M' / h) + 1 := by
        rw [Int.card_Icc]; omega
      have hI2 : (Finset.Icc (-(M' : ℤ)) (M' : ℤ)).card = 2 * M' + 1 := by
        rw [Int.card_Icc]; omega
      calc _ ≤ _ := Finset.card_le_card hmap
        _ ≤ _ := Finset.card_image_le
        _ = (2 * (M' / h) + 1) * (2 * M' + 1) := by rw [Finset.card_product, hI1, hI2]
    have hdiv_ge : 1 ≤ M' / h := Nat.div_pos hhM (by omega)
    have h3 : (2 * (M' / h) + 1) * (2 * M' + 1) ≤ (3 * (M' / h)) * (3 * M') :=
      Nat.mul_le_mul (by omega) (by omega)
    have hdiv_le : ((M' / h : ℕ) : ℝ) ≤ (M' : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < h) : (0 : ℝ) < (h : ℝ))]
      exact_mod_cast Nat.div_mul_le_self M' h
    calc ((Box.filter (fun p => (h : ℤ) ∣ p.1)).card : ℝ)
        ≤ (((3 * (M' / h)) * (3 * M') : ℕ) : ℝ) := by exact_mod_cast hcard_nat.trans h3
      _ = 9 * ((M' / h : ℕ) : ℝ) * (M' : ℝ) := by push_cast; ring
      _ ≤ 9 * ((M' : ℝ) / (h : ℝ)) * (M' : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) (by positivity)
      _ = 9 * (M' : ℝ) ^ 2 / (h : ℝ) := by ring
  have hbi : (((Box ×ˢ Box).filter (fun z =>
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1)).card : ℝ) ≤
      ∑ h ∈ Finset.Ioc B_u M', ((Box.filter (fun p => (h : ℤ) ∣ p.1)).card : ℝ) ^ 2 := by
    have hnat : ((Box ×ˢ Box).filter (fun z =>
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ ∃ h : ℕ, B_u < h ∧ (h : ℤ) ∣ z.1.1 ∧ (h : ℤ) ∣ z.2.1)).card ≤
      ∑ h ∈ Finset.Ioc B_u M', (Box.filter (fun p => (h : ℤ) ∣ p.1)).card ^ 2 := by
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ h ∈ Finset.Ioc B_u M',
              ((Box.filter (fun p => (h : ℤ) ∣ p.1)) ×ˢ (Box.filter (fun p => (h : ℤ) ∣ p.1))).card :=
            Finset.card_biUnion_le
        _ = ∑ h ∈ Finset.Ioc B_u M', (Box.filter (fun p => (h : ℤ) ∣ p.1)).card ^ 2 := by
            refine Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, sq]
    exact_mod_cast hnat
  calc _ ≤ ∑ h ∈ Finset.Ioc B_u M', (9 * (M' : ℝ) ^ 2 / (h : ℝ)) ^ 2 :=
        hbi.trans (Finset.sum_le_sum fun h hh => by
          have hs := hsingle h hh
          nlinarith [show (0 : ℝ) ≤ ((Box.filter (fun p => (h : ℤ) ∣ p.1)).card : ℝ) by positivity])
    _ = (81 * (M' : ℝ) ^ 4) * ∑ h ∈ Finset.Ioc B_u M', (1 : ℝ) / (h : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
    _ ≤ (81 * (M' : ℝ) ^ 4) * (2 / (B_u : ℝ)) :=
        mul_le_mul_of_nonneg_left (seam_harmonic_sq_tail hBu) (by positivity)
    _ = 162 * (M' : ℝ) ^ 4 / (B_u : ℝ) := by ring

/-- Exact `r_sf = r_sh * h * r'` factorization lemma for primitive `p₁, p₂` with `p₁.1 ≠ 0, p₂.1 ≠ 0`. -/
lemma seam_r_sf_coprime_split {Q₀ r_sf : ℕ} {p₁ p₂ : ℤ × ℤ}
    (hQ₀ : 1 ≤ Q₀) (hrsf_odd : Odd r_sf) (hrsf_sqf : Squarefree r_sf)
    (hp1_prim : Int.gcd p₁.1 p₁.2 = 1) (hp2_prim : Int.gcd p₂.1 p₂.2 = 1)
    (hdvd_det : (r_sf : ℤ) ∣ z2Det p₁ p₂) :
    let r_sh := Nat.gcd r_sf Q₀
    let r₁ := r_sf / r_sh
    let h := Nat.gcd r₁ p₁.1.natAbs
    let r' := r₁ / h
    r_sf = r_sh * h * r' ∧
    Odd r_sh ∧ Squarefree r_sh ∧ r_sh ∣ Q₀ ∧
    Odd h ∧ Squarefree h ∧ Nat.Coprime h Q₀ ∧ h ∣ p₁.1.natAbs ∧ h ∣ p₂.1.natAbs ∧
    Odd r' ∧ Squarefree r' ∧ Nat.Coprime r' (Q₀ * h) ∧
    Nat.Coprime r' p₁.1.natAbs ∧ Nat.Coprime r' p₂.1.natAbs := by
  dsimp only
  set r_sh := Nat.gcd r_sf Q₀
  set r₁ := r_sf / r_sh
  set h := Nat.gcd r₁ p₁.1.natAbs
  set r' := r₁ / h
  have hrsh_dvd : r_sh ∣ r_sf := Nat.gcd_dvd_left _ _
  have hrsh_Q₀ : r_sh ∣ Q₀ := Nat.gcd_dvd_right _ _
  have hr1_mul : r_sh * r₁ = r_sf := Nat.mul_div_cancel' hrsh_dvd
  have hh_dvd : h ∣ r₁ := Nat.gcd_dvd_left _ _
  have hh_p1 : h ∣ p₁.1.natAbs := Nat.gcd_dvd_right _ _
  have hr'_mul : h * r' = r₁ := Nat.mul_div_cancel' hh_dvd
  have hfac : r_sf = r_sh * h * r' := by rw [← hr1_mul, ← hr'_mul]; ring
  have hodd_of_dvd : ∀ d, d ∣ r_sf → Odd d := fun d hd => by
    rcases hd with ⟨t, ht⟩; rw [ht] at hrsf_odd; exact (Nat.odd_mul.mp hrsf_odd).1
  have hsqf_of_dvd : ∀ d, d ∣ r_sf → Squarefree d := fun d hd => hrsf_sqf.squarefree_of_dvd hd
  have hcop_of_mul : ∀ a b, a * b ∣ r_sf → Nat.Coprime a b := fun a b hab => by
    have hsq := hsqf_of_dvd (a * b) hab
    exact (Nat.squarefree_mul_iff.mp hsq).1
  have hcop_r1_Q₀ : Nat.Coprime r₁ Q₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hpos : 0 < Nat.gcd r₁ Q₀ := Nat.gcd_pos_of_pos_right _ (by omega)
    obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_r1 : q ∣ r₁ := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_Q₀ : q ∣ Q₀ := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq_rsh : q ∣ r_sh := Nat.dvd_gcd (dvd_trans hq_r1 ⟨r_sh, by rw [mul_comm, hr1_mul]⟩) hq_Q₀
    have hcop_sr := hcop_of_mul r_sh r₁ ⟨1, by rw [mul_one, hr1_mul]⟩
    exact hq_p.ne_one (Nat.eq_one_of_dvd_one (hcop_sr ▸ Nat.dvd_gcd hq_rsh hq_r1))
  have hcop_h_Q₀ : Nat.Coprime h Q₀ := hcop_r1_Q₀.coprime_dvd_left hh_dvd
  have hcop_r'_Q₀ : Nat.Coprime r' Q₀ := hcop_r1_Q₀.coprime_dvd_left ⟨h, by rw [mul_comm, hr'_mul]⟩
  have hcop_r'_h : Nat.Coprime r' h :=
    (hcop_of_mul h r' ⟨r_sh, by rw [hr'_mul, mul_comm, hr1_mul]⟩).symm
  have hcop_r'_p1 : Nat.Coprime r' p₁.1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_r' : q ∣ r' := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_p1 : q ∣ p₁.1.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq_h : q ∣ h := Nat.dvd_gcd (dvd_trans hq_r' ⟨h, by rw [mul_comm, hr'_mul]⟩) hq_p1
    exact hq_p.ne_one (Nat.eq_one_of_dvd_one (hcop_r'_h ▸ Nat.dvd_gcd hq_r' hq_h))
  have hh_p2 : h ∣ p₂.1.natAbs := by
    have hh_det : (h : ℤ) ∣ z2Det p₁ p₂ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hh_dvd ⟨r_sh, by rw [mul_comm, hr1_mul]⟩)) hdvd_det
    have hh_mul : (h : ℤ) ∣ p₁.2 * p₂.1 := by
      have hid : p₁.2 * p₂.1 = p₁.1 * p₂.2 - z2Det p₁ p₂ := by unfold z2Det; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hh_p1) _) hh_det
    have hcop_h_p12 : Nat.Coprime h p₁.2.natAbs := by
      have : Nat.Coprime p₁.1.natAbs p₁.2.natAbs := hp1_prim
      exact this.coprime_dvd_left hh_p1
    exact hcop_h_p12.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hh_mul)
  have hcop_r'_p2 : Nat.Coprime r' p₂.1.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_p, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_r' : q ∣ r' := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
    have hq_p2 : q ∣ p₂.1.natAbs := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
    have hq_det : (q : ℤ) ∣ z2Det p₁ p₂ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hq_r' ⟨r_sh * h, by rw [hfac]; ring⟩)) hdvd_det
    have hq_mul : (q : ℤ) ∣ p₁.1 * p₂.2 := by
      have hid : p₁.1 * p₂.2 = z2Det p₁ p₂ + p₁.2 * p₂.1 := by unfold z2Det; ring
      rw [hid]; exact dvd_add hq_det (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hq_p2) _)
    have hcop_q_p22 : Nat.Coprime q p₂.2.natAbs := by
      have : Nat.Coprime p₂.1.natAbs p₂.2.natAbs := hp2_prim
      exact this.coprime_dvd_left hq_p2
    have hq_p1 : q ∣ p₁.1.natAbs :=
      hcop_q_p22.dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_mul)
    exact hq_p.ne_one (Nat.eq_one_of_dvd_one (hcop_r'_p1 ▸ Nat.dvd_gcd hq_r' hq_p1))
  exact ⟨hfac, hodd_of_dvd r_sh hrsh_dvd, hsqf_of_dvd r_sh hrsh_dvd, hrsh_Q₀,
    hodd_of_dvd h (dvd_trans hh_dvd ⟨r_sh, by rw [mul_comm, hr1_mul]⟩),
    hsqf_of_dvd h (dvd_trans hh_dvd ⟨r_sh, by rw [mul_comm, hr1_mul]⟩),
    hcop_h_Q₀, hh_p1, hh_p2,
    hodd_of_dvd r' ⟨r_sh * h, by rw [hfac]; ring⟩,
    hsqf_of_dvd r' ⟨r_sh * h, by rw [hfac]; ring⟩,
    hcop_r'_Q₀.mul_right hcop_r'_h, hcop_r'_p1, hcop_r'_p2⟩

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
