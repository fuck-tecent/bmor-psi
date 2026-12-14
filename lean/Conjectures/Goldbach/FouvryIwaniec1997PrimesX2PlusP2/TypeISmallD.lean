import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-- Elementary count of integers `m' ∈ [1, M]` in a fixed residue class `a (mod d)`. -/
lemma card_Icc_mod_eq (M d a : ℕ) (hd : 1 ≤ d) :
    |(((Finset.Icc 1 M).filter (fun m => m % d = a % d)).card : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 2 := by
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  set r := a % d
  have hr : r < d := Nat.mod_lt a hdpos
  -- Count of k ≥ 0 with 1 ≤ k*d + r ≤ M
  let S := (Finset.Icc 1 M).filter (fun m => m % d = r)
  have hS_inj : ∀ m ∈ S, m / d ∈ Finset.range (M / d + 1) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hmM))
  have hcard_le : S.card ≤ M / d + 1 := by
    have hinj : Set.InjOn (fun m => m / d) (S : Set ℕ) := by
      intro x hx y hy hq
      dsimp only at hq
      have hxr : x % d = r := (Finset.mem_filter.1 hx).2
      have hyr : y % d = r := (Finset.mem_filter.1 hy).2
      have hx' := Nat.div_add_mod x d
      have hy' := Nat.div_add_mod y d
      rw [hq] at hx'
      omega
    have himg : S.image (fun m => m / d) ⊆ Finset.range (M / d + 1) := by
      intro q hq
      rcases Finset.mem_image.1 hq with ⟨m, hm, rfl⟩
      exact hS_inj m hm
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by simp)
  have hcard_ge : M / d - 1 ≤ S.card := by
    by_cases hM : M / d ≤ 1
    · omega
    · let K := Finset.Icc 1 (M / d - 1)
      have hmap : K.image (fun k => k * d + r) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
        simp only [K, Finset.mem_Icc] at hk
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
        · nlinarith
        · have h1 : (k + 1) * d ≤ M := by
            have : k + 1 ≤ M / d := by omega
            exact (Nat.mul_le_mul_right d this).trans (Nat.div_mul_le_self M d)
          nlinarith
        · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      have hinj : Set.InjOn (fun k => k * d + r) (K : Set ℕ) := by
        intro x _ y _ heq
        dsimp only at heq
        have : x * d = y * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hdpos this
      have hc : K.card ≤ S.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hmap
      have hKcard : K.card = M / d - 1 := by simp [K]
      omega
  have hdiv_le : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hdiv_ge : (M : ℝ) / (d : ℝ) - 1 ≤ ((M / d : ℕ) : ℝ) := by
    have hlt : M < (M / d + 1) * d := by
      have := Nat.div_add_mod M d
      have := Nat.mod_lt M hdpos
      nlinarith
    have hltR : (M : ℝ) < ((M / d : ℕ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith
  have hSc_le : (S.card : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
  have hSc_ge : ((M / d : ℕ) : ℝ) - 1 ≤ (S.card : ℝ) := by
    by_cases h0 : M / d = 0
    · rw [h0]; simp; linarith [Nat.cast_nonneg (α := ℝ) S.card]
    · have h1 : 1 ≤ M / d := Nat.one_le_iff_ne_zero.2 h0
      have : ((M / d - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
      rw [Nat.cast_sub h1, Nat.cast_one] at this
      exact this
  rw [abs_le]
  constructor <;> linarith

/-- Asymptotic for `totalMass X = (π / 8) * X + O(X^{3/4} (log X)^3)`. -/
theorem totalMass_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      |totalMass X - (Real.pi / 8) * (X : ℝ)| ≤
        C * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨Cs, hCs, hsqrt_sum⟩ := sum_odd_vonMangoldt_sqrt_asymp
  obtain ⟨Cg, hCg, hgrh⟩ := grh_progression_bound
  refine ⟨Cs + 32 * Cg + 40, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) h4)
  -- Compare totalMass X with divMass0 X 1 = ∑_{(l,m) ∈ oddEvenPairs X} Λ(l)
  have hdrop : |totalMass X - divMass0 X 1| ≤ 8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 : totalMass X = divMass X 1 := by
      unfold totalMass divMass
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp
    rw [h1]
    have hsplit : (oddEvenPairs X).filter (fun p => 1 ∣ p.1 ^ 2 + p.2 ^ 2) =
        (admissiblePairs X).filter (fun p => 1 ∣ p.1 ^ 2 + p.2 ^ 2) ∪
        (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, one_dvd, and_true, mem_oddEvenPairs, mem_admissiblePairs]
      tauto
    have hdisj : Disjoint ((admissiblePairs X).filter (fun p => 1 ∣ p.1 ^ 2 + p.2 ^ 2))
        ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, mem_admissiblePairs] at hp1 hp2
      exact hp2.2 hp1.1.2.2.2.2.1
    unfold divMass divMass0
    rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => pairWeight_nonneg _)]
    exact sum_noncoprime_oddEven_le X (by omega)
  -- Express divMass0 X 1 as ∑_{l odd ≤ √X} Λ(l) * ⌊√(X - l^2) / 2⌋
  let L := Nat.sqrt X
  have hdiv0_eq : divMass0 X 1 =
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) := by
    unfold divMass0
    have hfilt1 : (oddEvenPairs X).filter (fun p => 1 ∣ p.1 ^ 2 + p.2 ^ 2) = oddEvenPairs X := by
      ext p; simp
    rw [hfilt1]
    have hbij : oddEvenPairs X =
        ((Finset.Icc 1 L).filter (fun l => l % 2 = 1)).biUnion (fun l =>
          (Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).image (fun k => (l, 2 * k))) := by
      ext ⟨l, m⟩
      simp only [mem_oddEvenPairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨hl1, hm2, hlodd, hmeven, hleX⟩
        refine ⟨l, ⟨⟨hl1, Nat.le_sqrt.2 (by nlinarith)⟩, hlodd⟩, m / 2, ⟨by omega, ?_⟩, ?_⟩
        · have hmle : m ≤ Nat.sqrt (X - l ^ 2) := Nat.le_sqrt.2 (by rw [← sq]; omega)
          exact Nat.div_le_div_right hmle
        · ext <;> dsimp <;> omega
      · rintro ⟨l', ⟨⟨hl1, hlL⟩, hlodd⟩, k, ⟨hk1, hkle⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨hl_eq, hm_eq⟩
        subst hl_eq; subst hm_eq
        refine ⟨hl1, by omega, hlodd, by omega, ?_⟩
        have h2k : 2 * k ≤ Nat.sqrt (X - l' ^ 2) := by omega
        have hsq : (2 * k) ^ 2 ≤ X - l' ^ 2 := by
          have := Nat.mul_le_mul h2k h2k
          simpa [sq] using this.trans (Nat.sqrt_le _)
        have hl2 : l' ^ 2 ≤ X := by
          have := Nat.mul_le_mul hlL hlL
          simpa [sq] using this.trans (Nat.sqrt_le X)
        omega
    rw [hbij, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_image (fun x _ y _ h => by have := (Prod.mk.inj h).2; omega)]
      simp only [pairWeight, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    · intro l1 _ l2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Compare ⌊√(X - l^2) / 2⌋ with √(X - l^2) / 2 (error ≤ 2 per term)
  have hfloor_err : ∀ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
      |((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) - Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2| ≤ 2 := by
    intro l hl
    have hlL : l ≤ L := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
    have hl2 : l ^ 2 ≤ X := by simpa [sq] using (Nat.mul_le_mul hlL hlL).trans (Nat.sqrt_le X)
    have hsubR : ((X - l ^ 2 : ℕ) : ℝ) = (X : ℝ) - (l : ℝ) ^ 2 := by
      rw [Nat.cast_sub hl2, Nat.cast_pow]
    have hsq1 : (Nat.sqrt (X - l ^ 2) : ℝ) ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) := by
      rw [← hsubR, Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le (X - l ^ 2)
    have hsq2 : Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤ (Nat.sqrt (X - l ^ 2) : ℝ) + 1 := by
      rw [← hsubR]
      have hlt : X - l ^ 2 < (Nat.sqrt (X - l ^ 2) + 1) ^ 2 := by
        rw [pow_two (Nat.sqrt (X - l ^ 2) + 1)]; exact Nat.lt_succ_sqrt (X - l ^ 2)
      have hltR : ((X - l ^ 2 : ℕ) : ℝ) ≤ ((Nat.sqrt (X - l ^ 2) : ℝ) + 1) ^ 2 := by exact_mod_cast hlt.le
      exact (Real.sqrt_le_sqrt hltR).trans_eq (Real.sqrt_sq (by positivity))
    have hdiv1 : ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) ≤ (Nat.sqrt (X - l ^ 2) : ℝ) / 2 := Nat.cast_div_le
    have hdiv2 : (Nat.sqrt (X - l ^ 2) : ℝ) / 2 - 1 ≤ ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) := by
      have : Nat.sqrt (X - l ^ 2) ≤ 2 * (Nat.sqrt (X - l ^ 2) / 2) + 1 := by omega
      have hR : (Nat.sqrt (X - l ^ 2) : ℝ) ≤ 2 * ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [abs_le]
    constructor <;> linarith
  -- Bound ∑_{l ≤ L, l odd} Λ(l) ≤ (16 * Cg + 4) * X^{3/4} (log X)^2
  have hsum_L : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l ≤
      (16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hL2 : 2 ≤ L := Nat.le_sqrt.2 (by omega)
    have hgrhL := hgrh 2 1 L (by norm_num) (by norm_num) hL2
    rw [Nat.totient_two, Nat.cast_one, div_one] at hgrhL
    have heqS : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l =
        ∑ k ∈ (Finset.range (L + 1)).filter (fun k => k % 2 = 1 % 2), vonMangoldt k := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
    rw [heqS]
    have hL_le : (L : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
    have hsqrtL : Real.sqrt (L : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt (Real.sqrt (X : ℝ)) := Real.sqrt_le_sqrt hL_le
        _ = (X : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; norm_num
    have hlogL : Real.log (2 * (2 : ℝ) * (L : ℝ)) ≤ 4 * Real.log (X : ℝ) := by
      have h4L : 2 * (2 : ℝ) * (L : ℝ) ≤ (X : ℝ) ^ 4 := by
        have hLX : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
        have hX4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
        nlinarith [sq_nonneg ((X : ℝ) - 1)]
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * L) : 0 < 2 * (2 : ℝ) * (L : ℝ)) h4L
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) * (L : ℝ)) := by
      have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      exact Real.log_nonneg (by linarith)
    have hlogsq : (Real.log (2 * (2 : ℝ) * (L : ℝ))) ^ 2 ≤ 16 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlogL 2; linarith
    have hX14_le : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have h1 := (abs_le.1 hgrhL).2
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    have h34pos : (0 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hgrh_bd : Cg * Real.sqrt (L : ℝ) * (Real.log (2 * 2 * (L : ℝ))) ^ 2 ≤
        16 * Cg * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      calc _ ≤ Cg * (X : ℝ) ^ (1 / 4 : ℝ) * (16 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrtL hCg.le) hlogsq (by positivity) (by positivity)
        _ ≤ Cg * (X : ℝ) ^ (3 / 4 : ℝ) * (16 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX14_le hCg.le) (by positivity)
        _ = 16 * Cg * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hL_bd : (L : ℝ) ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have h1' : (L : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := hL_le.trans hsqrt_le
      nlinarith only [h1', hlog2_ge1, h34pos]
    have h1' : ∑ k ∈ (Finset.range (L + 1)).filter (fun k => k % 2 = 1 % 2), vonMangoldt k - (L : ℝ) ≤
        Cg * Real.sqrt (L : ℝ) * (Real.log (2 * 2 * (L : ℝ))) ^ 2 := by
      convert h1 using 2
    calc ∑ k ∈ (Finset.range (L + 1)).filter (fun k => k % 2 = 1 % 2), vonMangoldt k
        ≤ (L : ℝ) + Cg * Real.sqrt (L : ℝ) * (Real.log (2 * 2 * (L : ℝ))) ^ 2 := by linarith only [h1']
      _ ≤ 4 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
          16 * Cg * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := add_le_add hL_bd hgrh_bd
      _ = (16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  have hmid : |divMass0 X 1 - (1 / 2) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| ≤
      2 * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l := by
    rw [hdiv0_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            (vonMangoldt l * ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) -
              1 / 2 * (vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)))|
        ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            |vonMangoldt l * (((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) -
              Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [show vonMangoldt l * ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) -
              1 / 2 * (vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) =
              vonMangoldt l * (((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) -
              Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2) by ring]
      _ ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l * 2 := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (hfloor_err l hl) vonMangoldt_nonneg
      _ = 2 * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmain_s := hsqrt_sum X hX
  have hmain_half : |(1 / 2 : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 8) * (X : ℝ)| ≤
      (1 / 2) * (Cs * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
    have heq : (1 / 2 : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 8) * (X : ℝ) =
        (1 / 2) * ((∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 4) * (X : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left hmain_s (by norm_num)
  have hlog_pow : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
    nlinarith [sq_nonneg (Real.log (X : ℝ))]
  have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  have htri1 := abs_sub_le (totalMass X) (divMass0 X 1) ((Real.pi / 8) * (X : ℝ))
  have htri2 := abs_sub_le (divMass0 X 1)
    ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
      vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))
    ((Real.pi / 8) * (X : ℝ))
  have hX34_nn : 0 ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hlog3_nn : 0 ≤ (Real.log (X : ℝ)) ^ 3 := by positivity
  have hC1 : (1 / 2 : ℝ) * (Cs * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
      Cs * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg hCs.le hX34_nn)
    have hnn2 : 0 ≤ Cs * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    linarith only [hmul, hnn2]
  have hC2 : 2 * ((16 * Cg + 4) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) ≤
      (32 * Cg + 8) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (by positivity : (0 : ℝ) ≤ 32 * Cg + 8) hX34_nn)
    nlinarith only [hmul]
  have hC3 : 8 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
      8 * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le hlog3_nn
    linarith only [hmul]
  have htot_sum : (Cs + 32 * Cg + 16) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
      (Cs + 32 * Cg + 40) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    nlinarith only [hX34_nn, hlog3_nn]
  linarith only [htri1, htri2, hdrop, hmid, hsum_L, hmain_half, hC1, hC2, hC3, htot_sum]

/-! ### Part 3: Trivial Type I Bound for `d ≤ X^{0.48}` and Gaussian Disk Bound for `B(X)` -/

/-- For an odd good modulus `d`, counting even `m ∈ [2, √(X - l^2)]` with `d ∣ l^2 + m^2`
when `Nat.Coprime l d` equals `(rho d / d) * √(X - l^2) / 2 + O(rho d)`. -/
lemma divMass_pointwise_err (X d : ℕ) (hX : 16 ≤ X) (hd : IsGoodModulus d) :
    |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
        ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))| ≤
      4 * (rhoSqNegOne d : ℝ) * (∑ l ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun l => l % 2 = 1), vonMangoldt l) +
      ∑ p ∈ (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
  have hd_pos : 0 < d := hd.1
  have hd_odd : d % 2 = 1 := isGoodModulus_odd hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let L := Nat.sqrt X
  -- Compare divMass X d with the sum over odd l ≤ L coprime to d, and even m = 2*k with d ∣ l^2 + (2*k)^2
  let S_cop := (oddEvenPairs X).filter (fun p => Nat.Coprime p.1 d ∧ d ∣ p.1 ^ 2 + p.2 ^ 2)
  have hsub_adm : (admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) ⊆ S_cop := by
    intro p hp
    simp only [Finset.mem_filter, mem_admissiblePairs, S_cop, mem_oddEvenPairs] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.2⟩, ?_, hp.2⟩
    -- Since gcd(l, m) = 1 and d ∣ l^2 + m^2, we must have gcd(l, d) = 1!
    refine Nat.coprime_iff_gcd_eq_one.2 ?_
    by_contra hne
    set g := Nat.gcd p.1 d
    have hg_gt1 : 1 < g := by
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
      omega
    set q := g.minFac
    have hqp : Nat.Prime q := Nat.minFac_prime (by omega)
    have hqg : q ∣ g := Nat.minFac_dvd g
    have hql : q ∣ p.1 := dvd_trans hqg (Nat.gcd_dvd_left p.1 d)
    have hqd : q ∣ d := dvd_trans hqg (Nat.gcd_dvd_right p.1 d)
    have hqsum : q ∣ p.1 ^ 2 + p.2 ^ 2 := dvd_trans hqd hp.2
    have hqm2 : q ∣ p.2 ^ 2 := (Nat.dvd_add_right (dvd_pow hql two_ne_zero)).1 hqsum
    have hqm : q ∣ p.2 := hqp.dvd_of_dvd_pow hqm2
    have hq1 : q ∣ 1 := by
      rw [← hp.1.2.2.2.2.1.gcd_eq_one]
      exact Nat.dvd_gcd hql hqm
    exact hqp.not_dvd_one hq1
  have hdiff_cop : |(∑ p ∈ S_cop, pairWeight p) - divMass X d| ≤
      ∑ p ∈ (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p := by
    unfold divMass
    rw [abs_of_nonneg (sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg hsub_adm (fun _ _ _ => pairWeight_nonneg _)))]
    rw [← Finset.sum_sdiff hsub_adm]
    rw [add_sub_cancel_right]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pairWeight_nonneg _)
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, S_cop, mem_oddEvenPairs, mem_admissiblePairs] at hp ⊢
    refine ⟨hp.1.1, fun hcop => hp.2 ⟨⟨hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2.1, hp.1.1.2.2.2.1, hcop, hp.1.1.2.2.2.2⟩, hp.1.2.2⟩, hp.1.2.2⟩
  -- For each odd l ≤ L coprime to d, decompose {k ∈ [1, ⌊√(X-l^2)/2⌋] : d ∣ l^2 + (2k)^2}
  -- into rhoSqNegOne d disjoint residue classes mod d: k ≡ (r * inv2 * l) (mod d)
  let Rset := (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0)
  have hRcard : Rset.card = rhoSqNegOne d := rfl
  let inv2 : ℕ := (d + 1) / 2
  have h2inv2 : (2 * inv2) % d = 1 % d := by
    have : 2 * inv2 = d + 1 := by omega
    rw [this, Nat.add_mod_left]
  have hScop_eq : ∑ p ∈ S_cop, pairWeight p =
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
        vonMangoldt l *
          ∑ r ∈ Rset, (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
            (fun k => k % d = (r * inv2 * l) % d)).card : ℝ) := by
    -- Biject S_cop with sigma over l, r, k
    let Fiber (l : ℕ) := (Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
      (fun k => d ∣ l ^ 2 + (2 * k) ^ 2)
    have hScop_bi : S_cop =
        ((Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d)).biUnion (fun l =>
          (Fiber l).image (fun k => (l, 2 * k))) := by
      ext ⟨l, m⟩
      simp only [S_cop, Fiber, Finset.mem_filter, mem_oddEvenPairs, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hl1, hm2, hlodd, hmeven, hleX⟩, hcopl, hdvd⟩
        refine ⟨l, ⟨⟨hl1, Nat.le_sqrt.2 (by nlinarith)⟩, hlodd, hcopl⟩, m / 2, ?_, ?_⟩
        · refine ⟨⟨by omega, Nat.div_le_div_right (Nat.le_sqrt.2 (by rw [← sq]; omega))⟩, ?_⟩
          have : 2 * (m / 2) = m := by omega
          rwa [this]
        · ext <;> dsimp <;> omega
      · rintro ⟨l', ⟨⟨hl1, hlL⟩, hlodd, hcopl⟩, k, ⟨⟨hk1, hkle⟩, hdvd⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨hl_eq, hm_eq⟩
        subst hl_eq; subst hm_eq
        have h2k : 2 * k ≤ Nat.sqrt (X - l' ^ 2) := by omega
        have hsq : (2 * k) ^ 2 ≤ X - l' ^ 2 := by
          simpa [sq] using (Nat.mul_le_mul h2k h2k).trans (Nat.sqrt_le _)
        have hl2 : l' ^ 2 ≤ X := by simpa [sq] using (Nat.mul_le_mul hlL hlL).trans (Nat.sqrt_le X)
        exact ⟨⟨hl1, by omega, hlodd, by omega, by omega⟩, hcopl, hdvd⟩
    rw [hScop_bi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.sum_image (fun x _ y _ h => by have := (Prod.mk.inj h).2; omega)]
      simp only [pairWeight, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      -- Partition Fiber l by r ∈ Rset
      have hcopl : Nat.Coprime l d := (Finset.mem_filter.1 hl).2.2
      have hpart : Fiber l = Rset.biUnion (fun r =>
          (Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter (fun k => k % d = (r * inv2 * l) % d)) := by
        ext k
        simp only [Fiber, Rset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hkIcc, hdvd⟩
          -- Since gcd(l, d) = 1, l is invertible mod d; take r = (2 * k * l⁻¹) mod d
          let lInv := (Nat.gcdA l d % (d : ℤ)).toNat % d
          have hlInv : (l * lInv) % d = 1 % d := by
            have hbez : (l : ℤ) * Nat.gcdA l d + (d : ℤ) * Nat.gcdB l d = 1 := by
              have := Nat.gcd_eq_gcd_ab l d
              rw [hcopl.gcd_eq_one] at this
              exact_mod_cast this.symm
            have hmodZ : ((l : ℤ) * (Nat.gcdA l d % (d : ℤ))) % (d : ℤ) = 1 % (d : ℤ) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
              have : (l : ℤ) * Nat.gcdA l d = 1 - (d : ℤ) * Nat.gcdB l d := by linarith
              rw [this, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
            have hnn : 0 ≤ Nat.gcdA l d % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (by omega : d ≠ 0))
            have htoNat : ((lInv : ℕ) : ℤ) % (d : ℤ) = (Nat.gcdA l d % (d : ℤ)) % (d : ℤ) := by
              dsimp only [lInv]
              rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, Int.emod_emod]
            have hcast : (((l * lInv) % d : ℕ) : ℤ) = ((1 % d : ℕ) : ℤ) := by
              rw [Int.natCast_emod, Nat.cast_mul, Int.mul_emod, htoNat, Int.emod_emod, ← Int.mul_emod]
              have hsub : (l : ℤ) * Nat.gcdA l d = 1 - (d : ℤ) * Nat.gcdB l d := by linarith
              rw [hsub, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, Int.natCast_emod, Nat.cast_one]
            exact_mod_cast hcast
          let r := (2 * k * lInv) % d
          refine ⟨r, ⟨Nat.mod_lt _ hd_pos, ?_⟩, hkIcc, ?_⟩
          · -- Show (r^2 + 1) % d = 0
            have h1 : (r ^ 2 + 1) % d = (((2 * k) ^ 2 + l ^ 2) * lInv ^ 2) % d := by
              have hsq1 : (r ^ 2) % d = ((2 * k) ^ 2 * lInv ^ 2) % d := by
                dsimp only [r]
                rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, mul_pow]
              have hsq2 : (l ^ 2 * lInv ^ 2) % d = 1 % d := by
                rw [← mul_pow, Nat.pow_mod, hlInv, ← Nat.pow_mod, one_pow]
              calc (r ^ 2 + 1) % d = ((r ^ 2) % d + 1 % d) % d := Nat.add_mod _ _ _
                _ = (((2 * k) ^ 2 * lInv ^ 2) % d + (l ^ 2 * lInv ^ 2) % d) % d := by rw [hsq1, hsq2]
                _ = ((2 * k) ^ 2 * lInv ^ 2 + l ^ 2 * lInv ^ 2) % d := (Nat.add_mod _ _ _).symm
                _ = (((2 * k) ^ 2 + l ^ 2) * lInv ^ 2) % d := by ring_nf
            rw [h1, add_comm ((2 * k) ^ 2) (l ^ 2)]
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd _)
          · -- Show k % d = (r * inv2 * l) % d via ZMod d
            rw [← ZMod.natCast_eq_natCast_iff']
            have hrZ : (r : ZMod d) = (2 * k * lInv : ZMod d) := by
              dsimp only [r]; rw [ZMod.natCast_mod]; push_cast; ring
            have h2iZ : ((2 : ZMod d) * (inv2 : ZMod d)) = 1 := by
              have := (ZMod.natCast_eq_natCast_iff' (2 * inv2) 1 d).2 h2inv2
              simpa using this
            have hlZ : ((l : ZMod d) * (lInv : ZMod d)) = 1 := by
              have := (ZMod.natCast_eq_natCast_iff' (l * lInv) 1 d).2 hlInv
              simpa using this
            push_cast
            rw [hrZ]
            calc (k : ZMod d) = (k : ZMod d) * 1 * 1 := by ring
              _ = (k : ZMod d) * ((2 : ZMod d) * (inv2 : ZMod d)) * ((l : ZMod d) * (lInv : ZMod d)) := by
                  rw [h2iZ, hlZ]
              _ = (2 * (k : ZMod d) * (lInv : ZMod d)) * (inv2 : ZMod d) * (l : ZMod d) := by ring
        · rintro ⟨r, ⟨_, hr2⟩, hkIcc, hkmod⟩
          refine ⟨hkIcc, ?_⟩
          apply Nat.dvd_of_mod_eq_zero
          have h2k : (2 * k) % d = (r * l) % d := by
            rw [← ZMod.natCast_eq_natCast_iff']
            have hkZ : (k : ZMod d) = ((r * inv2 * l : ℕ) : ZMod d) := (ZMod.natCast_eq_natCast_iff' _ _ d).2 hkmod
            have h2iZ : ((2 : ZMod d) * (inv2 : ZMod d)) = 1 := by
              have := (ZMod.natCast_eq_natCast_iff' (2 * inv2) 1 d).2 h2inv2
              simpa using this
            push_cast at hkZ ⊢
            rw [hkZ]
            calc (2 : ZMod d) * ((r : ZMod d) * (inv2 : ZMod d) * (l : ZMod d))
                = ((2 : ZMod d) * (inv2 : ZMod d)) * ((r : ZMod d) * (l : ZMod d)) := by ring
              _ = 1 * ((r : ZMod d) * (l : ZMod d)) := by rw [h2iZ]
              _ = (r : ZMod d) * (l : ZMod d) := one_mul _
          calc (l ^ 2 + (2 * k) ^ 2) % d
              = (l ^ 2 + (r * l) ^ 2) % d := by
                  rw [Nat.add_mod, Nat.pow_mod (2 * k), h2k, ← Nat.pow_mod, ← Nat.add_mod]
            _ = (l ^ 2 * (r ^ 2 + 1)) % d := by ring_nf
            _ = ((l ^ 2) % d * ((r ^ 2 + 1) % d)) % d := Nat.mul_mod _ _ _
            _ = 0 := by rw [hr2, mul_zero, Nat.zero_mod]
      rw [hpart, Finset.card_biUnion]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 2; ext k; simp only [Finset.mem_filter]; congr 1
        rw [show r * inv2 * l = l * (r * inv2) by ring]
      · intro r1 hr1 r2 hr2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter] at hk1 hk2
        simp only [Finset.mem_coe, Rset, Finset.mem_filter, Finset.mem_range] at hr1 hr2
        have hmod : (r1 * inv2 * l) % d = (r2 * inv2 * l) % d := hk1.2.symm.trans hk2.2
        have hcop_2l : Nat.Coprime (inv2 * l) d := by
          have hcop2 : Nat.Coprime inv2 d := by
            refine Nat.coprime_iff_gcd_eq_one.2 ?_
            have h1 : Nat.gcd inv2 d ∣ 2 * inv2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
            have h2 : Nat.gcd inv2 d ∣ d := Nat.gcd_dvd_right _ _
            have h3 : 2 * inv2 = d + 1 := by omega
            have h4 : Nat.gcd inv2 d ∣ 1 := by
              rw [h3] at h1
              exact (Nat.dvd_add_right h2).1 h1
            exact Nat.dvd_one.1 h4
          exact hcop2.mul_left hcopl
        have hmodZ : ((r1 : ℤ) - r2) * (inv2 * l : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by
          rw [Int.ModEq, Int.zero_emod]
          have h1 : (((r1 * inv2 * l) % d : ℕ) : ℤ) = (((r2 * inv2 * l) % d : ℕ) : ℤ) := by exact_mod_cast hmod
          simp only [Int.natCast_emod, Nat.cast_mul] at h1
          have h2 : ((r1 : ℤ) - r2) * (inv2 * l : ℤ) =
              (r1 : ℤ) * (inv2 : ℤ) * (l : ℤ) - (r2 : ℤ) * (inv2 : ℤ) * (l : ℤ) := by ring
          rw [h2, Int.sub_emod, h1, sub_self, Int.zero_emod]
        have hdvd_Z : (d : ℤ) ∣ ((r1 : ℤ) - r2) * (inv2 * l : ℤ) :=
          Int.dvd_of_emod_eq_zero hmodZ
        have hcopZ : IsCoprime (d : ℤ) (inv2 * l : ℤ) := by
          exact_mod_cast hcop_2l.symm.isCoprime
        have hdvd_diff : (d : ℤ) ∣ (r1 : ℤ) - r2 := hcopZ.dvd_of_dvd_mul_right hdvd_Z
        have hr1_lt : (r1 : ℤ) < (d : ℤ) := by exact_mod_cast hr1.1
        have hr2_lt : (r2 : ℤ) < (d : ℤ) := by exact_mod_cast hr2.1
        have hzero : (r1 : ℤ) - r2 = 0 := by
          rcases hdvd_diff with ⟨t, ht⟩
          have ht0 : t = 0 := by nlinarith
          rw [ht0, mul_zero] at ht
          exact ht
        exact hne (by exact_mod_cast sub_eq_zero.1 hzero)
    · intro l1 _ l2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Now bound |∑_{p ∈ S_cop} Λ(l) - main term| using card_Icc_mod_eq
  have hmain_err : |(∑ p ∈ S_cop, pairWeight p) - ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
        ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))| ≤
      4 * (rhoSqNegOne d : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l := by
    rw [hScop_eq]
    have hrew : ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) =
        ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
          vonMangoldt l * ∑ _r ∈ Rset, (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_const, hRcard, nsmul_eq_mul]; ring
    rw [hrew, ← Finset.sum_sub_distrib]
    calc |∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            (vonMangoldt l * ∑ r ∈ Rset, (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                (fun k => k % d = (r * inv2 * l) % d)).card : ℝ) -
             vonMangoldt l * ∑ _r ∈ Rset, (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))))|
        ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            vonMangoldt l * ∑ r ∈ Rset,
              |(((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                (fun k => k % d = (r * inv2 * l) % d)).card : ℝ) -
               Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) vonMangoldt_nonneg
      _ ≤ ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            vonMangoldt l * (4 * (rhoSqNegOne d : ℝ)) := by
          refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
          have hstep : ∀ r ∈ Rset,
              |(((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter
                (fun k => k % d = (r * inv2 * l) % d)).card : ℝ) -
               Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))| ≤ 4 := by
            intro r _
            have h1 := card_Icc_mod_eq (Nat.sqrt (X - l ^ 2) / 2) d (r * inv2 * l) hd_pos
            have hlL : l ≤ L := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
            have hl2 : l ^ 2 ≤ X := by simpa [sq] using (Nat.mul_le_mul hlL hlL).trans (Nat.sqrt_le X)
            have hsubR : ((X - l ^ 2 : ℕ) : ℝ) = (X : ℝ) - (l : ℝ) ^ 2 := by
              rw [Nat.cast_sub hl2, Nat.cast_pow]
            have hfl : |((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) - Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2| ≤ 2 := by
              have hsq1 : (Nat.sqrt (X - l ^ 2) : ℝ) ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) := by
                rw [← hsubR, Real.le_sqrt (by positivity) (by positivity), sq]
                exact_mod_cast Nat.sqrt_le (X - l ^ 2)
              have hsq2 : Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤ (Nat.sqrt (X - l ^ 2) : ℝ) + 1 := by
                rw [← hsubR]
                have hlt : X - l ^ 2 < (Nat.sqrt (X - l ^ 2) + 1) ^ 2 := by
                  rw [pow_two (Nat.sqrt (X - l ^ 2) + 1)]; exact Nat.lt_succ_sqrt (X - l ^ 2)
                have hltR : ((X - l ^ 2 : ℕ) : ℝ) ≤ ((Nat.sqrt (X - l ^ 2) : ℝ) + 1) ^ 2 := by exact_mod_cast hlt.le
                exact (Real.sqrt_le_sqrt hltR).trans_eq (Real.sqrt_sq (by positivity))
              have hdiv1 : ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) ≤ (Nat.sqrt (X - l ^ 2) : ℝ) / 2 := Nat.cast_div_le
              have hdiv2 : (Nat.sqrt (X - l ^ 2) : ℝ) / 2 - 1 ≤ ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) := by
                have : Nat.sqrt (X - l ^ 2) ≤ 2 * (Nat.sqrt (X - l ^ 2) / 2) + 1 := by omega
                have hR : (Nat.sqrt (X - l ^ 2) : ℝ) ≤ 2 * ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
                linarith
              rw [abs_le]; constructor <;> linarith
            have h2 : |((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) / (d : ℝ) -
                Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ))| ≤ 2 := by
              have heq : ((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) / (d : ℝ) -
                  Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)) =
                  (((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) - Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / 2) / (d : ℝ) := by
                field_simp [hdR.ne']
              rw [heq, abs_div, abs_of_pos hdR, div_le_iff₀ hdR]
              have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
              nlinarith
            have htri := abs_sub_le
              (((Finset.Icc 1 (Nat.sqrt (X - l ^ 2) / 2)).filter (fun k => k % d = (r * inv2 * l) % d)).card : ℝ)
              (((Nat.sqrt (X - l ^ 2) / 2 : ℕ) : ℝ) / (d : ℝ))
              (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (2 * (d : ℝ)))
            linarith
          calc ∑ r ∈ Rset, _ ≤ ∑ _r ∈ Rset, (4 : ℝ) := Finset.sum_le_sum hstep
            _ = 4 * (rhoSqNegOne d : ℝ) := by rw [Finset.sum_const, hRcard, nsmul_eq_mul]; ring
      _ ≤ 4 * (rhoSqNegOne d : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l := by
          rw [← Finset.sum_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          intro l hl; simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩
  have htri := abs_sub_le (divMass X d) (∑ p ∈ S_cop, pairWeight p)
    (((rhoSqNegOne d : ℝ) / (d : ℝ)) *
      ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)))
  rw [abs_sub_comm] at hdiff_cop
  dsimp only [L] at htri hmain_err
  linarith only [htri, hdiff_cop, hmain_err]

/-- Sum of Type I remainders over all good moduli `d ≤ D` via elementary residue counting:
`∑_{d ≤ D, good} |divMass X d - (rho d / d) * totalMass X| ≤ C * (D * X^{1/2 + 1/100} + X^{7/8})`. -/
theorem typeI_small_d_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 16 ≤ X → D ≤ X →
      ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
        |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        C * ((D : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) := by
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 200) (by norm_num)
  obtain ⟨Cdrop, hCdrop, hdrop⟩ := coprime_drop_sum_le
  obtain ⟨Ctot, hCtot, htot⟩ := totalMass_asymp
  obtain ⟨Csq, hCsq, hsqrt⟩ := sum_odd_vonMangoldt_sqrt_asymp
  obtain ⟨Cg, hCg, hgrh⟩ := grh_progression_bound
  -- Notice: log X ≤ C_log * X^{1/200}, and (log X)^3 ≤ C_log3 * X^{1/16}
  have hev1 : ∃ K1 : ℝ, 1 ≤ K1 ∧ ∀ x : ℝ, 4 ≤ x → (Real.log x) ^ 3 ≤ K1 * x ^ (1 / 200 : ℝ) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ (1 / 200 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => (200 * u) ^ 3 * Real.exp (-u)) atTop (nhds 0) := by
        have : (fun u : ℝ => (200 * u) ^ 3 * Real.exp (-u)) =
            fun u => (200 : ℝ) ^ 3 * (u ^ 3 * Real.exp (-u)) := by ext u; ring
        rw [this]; simpa using hpow.const_mul ((200 : ℝ) ^ 3)
      have hcomp := h1.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 200))
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      rw [Function.comp_apply, mul_div_cancel₀ _ (by norm_num : (200 : ℝ) ≠ 0),
        Real.rpow_def_of_pos hxpos, div_eq_mul_inv, Real.exp_neg, one_div]
      ring
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim 1 (by norm_num)
    let B := max 4 M
    refine ⟨max 1 ((Real.log B) ^ 3), le_max_left _ _, fun x hx => ?_⟩
    have hxpos : 0 < x := by linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hxe : 0 < x ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hxpos _
    by_cases hle : x ≤ B
    · have hlog_le : Real.log x ≤ Real.log B := Real.log_le_log hxpos hle
      have h1 : (1 : ℝ) ≤ x ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have h3 : (Real.log x) ^ 3 ≤ (Real.log B) ^ 3 :=
        pow_le_pow_left₀ hlogx_nn hlog_le 3
      calc (Real.log x) ^ 3 ≤ (Real.log B) ^ 3 := h3
        _ ≤ max 1 ((Real.log B) ^ 3) * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ max 1 ((Real.log B) ^ 3) * x ^ (1 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    · push Not at hle
      have hxM : M ≤ x := le_trans (le_max_right _ _) hle.le
      have hd := hM x hxM
      have hdiv_nn : 0 ≤ (Real.log x) ^ 3 / x ^ (1 / 200 : ℝ) := div_nonneg (pow_nonneg hlogx_nn 3) hxe.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nn] at hd
      have hle1 : (Real.log x) ^ 3 ≤ 1 * x ^ (1 / 200 : ℝ) := (div_le_iff₀ hxe).1 hd.le
      exact hle1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxe.le)
  obtain ⟨K1, hK1, hlog3_bd⟩ := hev1
  let C := 1000 * ((Cd + Cd ^ 2) * K1 ^ 2 * (Cg + Ctot + Csq + 4) + Cdrop * K1 + 10)
  refine ⟨C, by positivity, fun X D hX hDX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) hX4)
  have hlog3X : (Real.log (X : ℝ)) ^ 3 ≤ K1 * (X : ℝ) ^ (1 / 200 : ℝ) := hlog3_bd (X : ℝ) hX4
  have hlog2X : (Real.log (X : ℝ)) ^ 2 ≤ K1 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
      nlinarith [sq_nonneg (Real.log (X : ℝ))]
    exact this.trans hlog3X
  have hlog1X : Real.log (X : ℝ) ≤ K1 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    exact this.trans hlog2X
  let L := Nat.sqrt X
  -- Bound ∑_{l ≤ L, l odd} Λ(l) ≤ (16 * Cg + 4) * √X * (log X)^2? Even tighter: ≤ (16 * Cg + 2) * √X!
  have hsumL : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l ≤
      (16 * Cg + 4) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hL2 : 2 ≤ L := Nat.le_sqrt.2 (by omega)
    have hgrhL := hgrh 2 1 L (by norm_num) (by norm_num) hL2
    rw [Nat.totient_two, Nat.cast_one, div_one] at hgrhL
    have heqS : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l =
        ∑ k ∈ (Finset.range (L + 1)).filter (fun k => k % 2 = 1 % 2), vonMangoldt k := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]; omega
    rw [heqS]
    have hL_le : (L : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
    have hsqrtL : Real.sqrt (L : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le_self X)
    have hlogL : Real.log (2 * (2 : ℝ) * (L : ℝ)) ≤ 4 * Real.log (X : ℝ) := by
      have h4L : 2 * (2 : ℝ) * (L : ℝ) ≤ (X : ℝ) ^ 4 := by
        have hLX : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
        nlinarith [sq_nonneg ((X : ℝ) - 1)]
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * L) : 0 < 2 * (2 : ℝ) * (L : ℝ)) h4L
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) * (L : ℝ)) := by
      have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      exact Real.log_nonneg (by linarith)
    have hlogsq : (Real.log (2 * (2 : ℝ) * (L : ℝ))) ^ 2 ≤ 16 * (Real.log (X : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ hlog_nn hlogL 2; linarith
    have h1 := (abs_le.1 hgrhL).2
    norm_num at h1
    have hlog2_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hsq_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hgrh_bd : Cg * Real.sqrt (L : ℝ) * (Real.log (2 * 2 * (L : ℝ))) ^ 2 ≤
        16 * Cg * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      calc _ ≤ Cg * Real.sqrt (X : ℝ) * (16 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrtL hCg.le) hlogsq (by positivity) (by positivity)
        _ = 16 * Cg * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
    have hL_bd : (L : ℝ) ≤ 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      nlinarith only [hL_le, hlog2_ge1, hsq_nn]
    rw [show (4 : ℝ) * (L : ℝ) = 2 * 2 * (L : ℝ) by ring] at h1
    linarith only [h1, hgrh_bd, hL_bd]
  -- For each good d ≤ D, rhoSqNegOne d ≤ (Nat.divisors d).card ≤ Cd * X^{1/200}
  have hrho_le : ∀ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
      (rhoSqNegOne d : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) := by
    intro d hd
    have hdg : IsGoodModulus d := (Finset.mem_filter.1 hd).2
    have hd1 : 1 ≤ d := hdg.1
    have hdX : d ≤ X := (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).2.trans hDX
    have hcard_le : rhoSqNegOne d ≤ (Nat.divisors d).card := by
      rw [rhoSqNegOne_eq_two_pow hdg, Nat.card_divisors (by omega)]
      have h2le : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
      rw [h2le]
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpos : 1 ≤ d.factorization p := by
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact (hpr.dvd_iff_one_le_factorization (by omega)).1 hpdvd
      omega
    calc (rhoSqNegOne d : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ Cd * (d : ℝ) ^ (1 / 200 : ℝ) := hdiv d hd1
      _ ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdX) (by norm_num)) hCd.le
  -- Bound the missing non-coprime l terms in the main sum for each d:
  -- ∑_{l ≤ L, l odd, ¬ Coprime l d} Λ(l) √(X - l^2) ≤ (d.primeFactors.card) * (4 log X) * log X * √X ≤ 4 * Cd * X^{1/200} * √X * (log X)^2
  have hmiss_l : ∀ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤
      4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro d hd
    have hdg : IsGoodModulus d := (Finset.mem_filter.1 hd).2
    let S := (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d ∧ IsPrimePow l)
    have hrew : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) =
        ∑ l ∈ S, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) := by
      symm
      refine Finset.sum_subset (fun l hl => ?_) (fun l hl hnot => ?_)
      · simp only [S, Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
      · simp only [S, Finset.mem_filter] at hl hnot
        have hnp : ¬ IsPrimePow l := fun h => hnot ⟨hl.1, hl.2.1, hl.2.2, h⟩
        rw [vonMangoldt_eq_zero_iff.2 hnp, zero_mul]
    rw [hrew]
    -- Every l ∈ S is q^k with q ∈ d.primeFactors and 1 ≤ k ≤ Nat.log 2 L + 1
    let Q := d.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 L + 1)
    have hsubQ : S ⊆ Q.image (fun qk => qk.1 ^ qk.2) := by
      intro l hl
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hl
      rcases (isPrimePow_nat_iff l).1 hl.2.2.2 with ⟨q, k, hqp, hk, rfl⟩
      have hqd : q ∣ d := by
        by_contra hnot
        have hcop : Nat.Coprime q d := hqp.coprime_iff_not_dvd.2 hnot
        exact hl.2.2.1 (hcop.pow_left k)
      have hqmem : q ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hqp, hqd, by have := hdg.1; omega⟩
      have hkL : k ≤ Nat.log 2 L + 1 := by
        have h2k : 2 ^ k ≤ L := (Nat.pow_le_pow_left hqp.two_le k).trans hl.1.2
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        omega
      exact Finset.mem_image.2 ⟨(q, k), Finset.mem_product.2 ⟨hqmem, Finset.mem_Icc.2 ⟨by omega, hkL⟩⟩, rfl⟩
    have hcardS : (S.card : ℝ) ≤ (d.primeFactors.card : ℝ) * (4 * Real.log (X : ℝ)) := by
      have hc1 : S.card ≤ d.primeFactors.card * (Nat.log 2 L + 1) := by
        have := (Finset.card_le_card hsubQ).trans Finset.card_image_le
        simpa [Q, Finset.card_product] using this
      have hlog2L : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 4 * Real.log (X : ℝ) := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 L) ≤ (L : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.sqrt_pos.2 (by omega)))
        have hLleX : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
        have hlog_pow : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (by positivity) (hpow.trans hLleX)
          rwa [Real.log_pow] at this
        have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        push_cast; nlinarith
      calc (S.card : ℝ) ≤ (d.primeFactors.card : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) := by exact_mod_cast hc1
        _ ≤ (d.primeFactors.card : ℝ) * (4 * Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2L (by positivity)
    have hpf_le : (d.primeFactors.card : ℝ) ≤ Cd * (X : ℝ) ^ (1 / 200 : ℝ) := by
      have hle2 : d.primeFactors.card ≤ 2 ^ d.primeFactors.card := Nat.le_of_lt Nat.lt_two_pow_self
      rw [← rhoSqNegOne_eq_two_pow hdg] at hle2
      exact (by exact_mod_cast hle2 : (d.primeFactors.card : ℝ) ≤ (rhoSqNegOne d : ℝ)).trans (hrho_le d hd)
    have heach : ∀ l ∈ S, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤
        Real.log (X : ℝ) * Real.sqrt (X : ℝ) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).1
      have hlL : l ≤ L := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
      have hvm : vonMangoldt l ≤ Real.log (X : ℝ) :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < l))
          (by exact_mod_cast (hlL.trans (Nat.sqrt_le_self X))))
      have hsq : Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤ Real.sqrt (X : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      exact mul_le_mul hvm hsq (Real.sqrt_nonneg _) (by positivity)
    calc ∑ l ∈ S, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)
        ≤ (S.card : ℝ) * (Real.log (X : ℝ) * Real.sqrt (X : ℝ)) := by
          calc ∑ l ∈ S, _ ≤ ∑ _l ∈ S, (Real.log (X : ℝ) * Real.sqrt (X : ℝ)) := Finset.sum_le_sum heach
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Cd * (X : ℝ) ^ (1 / 200 : ℝ)) * (4 * Real.log (X : ℝ))) * (Real.log (X : ℝ) * Real.sqrt (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact hcardS.trans (mul_le_mul_of_nonneg_right hpf_le (by positivity))
      _ = 4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Combine pointwise error + missing l terms + main term error (totalMass vs 1/2 ∑ Λ √(X-l^2))
  have hmain_diff : |totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| ≤
      (Ctot + Csq) * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
    have h1 := htot X hX
    have h2 := hsqrt X hX
    have h2' : |(1 / 2 : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 8) * (X : ℝ)| ≤
        Csq * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
      have heq : (1 / 2 : ℝ) * (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 8) * (X : ℝ) =
          (1 / 2) * ((∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) - (Real.pi / 4) * (X : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hlog_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3 := by
        nlinarith [sq_nonneg (Real.log (X : ℝ))]
      have h34 : (0 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hCsq.le h34)
      have hnn2 : 0 ≤ Csq * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
      linarith only [h2, hmul, hnn2]
    have htri := abs_sub_le (totalMass X) ((Real.pi / 8) * (X : ℝ))
      ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2))
    rw [abs_sub_comm ((Real.pi / 8) * (X : ℝ))] at htri
    linarith
  -- Sum over all good d ∈ [1, D]
  have hsum_inv : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hsub : (Finset.Icc 1 D).filter IsGoodModulus ⊆ Finset.Icc 1 X := fun d hd =>
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).1,
        (Finset.mem_Icc.1 (Finset.mem_filter.1 hd).1).2.trans hDX⟩
    have h1 : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (1 : ℝ) / (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hsplit : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at h1
    have h2 : ∑ n ∈ Finset.Icc 2 X, (1 : ℝ) / (n : ℝ) ≤ Real.log (X : ℝ) := by
      have hstep : ∀ n ∈ Finset.Icc 2 X, (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← Real.log_div hnpos.ne' hnm1.ne']
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hnpos hnm1)
        rw [inv_div] at hlog
        have heq : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          rw [hsub1]; field_simp [hnpos.ne']; ring
        linarith
      have htel_all : ∀ M : ℕ, 2 ≤ M →
          ∑ n ∈ Finset.Icc 2 M, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
            Real.log (M : ℝ) - Real.log 1 := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp
      calc ∑ n ∈ Finset.Icc 2 X, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ Finset.Icc 2 X, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = Real.log (X : ℝ) - Real.log 1 := htel_all X (by omega)
        _ = Real.log (X : ℝ) := by simp
    simp only [Nat.cast_one, div_one] at h1
    linarith
  have hpoint : ∀ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
      |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        (4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ) +
        (1 / (d : ℝ)) * (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) +
        |divMass X d - divMass0 X d| := by
    intro d hd
    have hdg : IsGoodModulus d := (Finset.mem_filter.1 hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdg.1
    have hpw := divMass_pointwise_err X d hX hdg
    -- Note the noncoprime term in hpw equals |divMass X d - divMass0 X d|
    have hnc_eq : ∑ p ∈ (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 2 + p.2 ^ 2), pairWeight p =
        |divMass X d - divMass0 X d| := by
      unfold divMass divMass0
      have hsplit : (oddEvenPairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) =
          (admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2) ∪
          (oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 2 + p.2 ^ 2) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, mem_oddEvenPairs, mem_admissiblePairs]; tauto
      have hdisj : Disjoint ((admissiblePairs X).filter (fun p => d ∣ p.1 ^ 2 + p.2 ^ 2))
          ((oddEvenPairs X).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ d ∣ p.1 ^ 2 + p.2 ^ 2)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter, mem_admissiblePairs] at hp1 hp2; exact hp2.2.1 hp1.1.2.2.2.2.1
      rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => pairWeight_nonneg _)]
    rw [hnc_eq] at hpw
    -- Split sum over l odd into Coprime l d + ¬ Coprime l d
    have hsplit_l : (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) -
        (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) =
        ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) := by
      have hu : (Finset.Icc 1 L).filter (fun l => l % 2 = 1) =
          (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d) ∪
          (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d) := by
        ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdj : Disjoint ((Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d))
          ((Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d)) := by
        rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      rw [hu, Finset.sum_union hdj, add_sub_cancel_left]
    have hrho := hrho_le d hd
    have h51 : (X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) = (X : ℝ) ^ (51 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    have ht1 : 4 * (rhoSqNegOne d : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l ≤
        (4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ) := by
      calc 4 * (rhoSqNegOne d : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1), vonMangoldt l
          ≤ 4 * (Cd * (X : ℝ) ^ (1 / 200 : ℝ)) *
              ((16 * Cg + 4) * Real.sqrt (X : ℝ) * (K1 * (X : ℝ) ^ (1 / 200 : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hrho (by norm_num))
              (hsumL.trans (mul_le_mul_of_nonneg_left hlog2X (by positivity)))
              (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg) (by positivity)
        _ = (4 * (16 * Cg + 4) * Cd * K1) * ((X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
        _ = (4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ) := by rw [h51]
    have h76a : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) = (X : ℝ) ^ (76 / 100 : ℝ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    have h51_le_76 : (X : ℝ) ^ (51 / 100 : ℝ) ≤ (X : ℝ) ^ (76 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hmiss := hmiss_l d hd
    have ht2 : ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          (|totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| +
           (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) ≤
        (1 / (d : ℝ)) * (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) := by
      have hA : |totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| ≤
          (Ctot + Csq) * K1 * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := by
        calc _ ≤ (Ctot + Csq) * (X : ℝ) ^ (3 / 4 : ℝ) * (K1 * (X : ℝ) ^ (1 / 200 : ℝ)) :=
              hmain_diff.trans (mul_le_mul_of_nonneg_left hlog3X (by positivity))
          _ = _ := by ring
      have hB : (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) ≤
          2 * Cd * K1 * (X : ℝ) ^ (51 / 100 : ℝ) := by
        calc _ ≤ (1 / 2 : ℝ) * (4 * Cd * (X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (K1 * (X : ℝ) ^ (1 / 200 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hmiss.trans (mul_le_mul_of_nonneg_left hlog2X (by positivity))) (by norm_num)
          _ = 2 * Cd * K1 * ((X : ℝ) ^ (1 / 200 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
          _ = 2 * Cd * K1 * (X : ℝ) ^ (51 / 100 : ℝ) := by rw [h51]
      have h76b : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) ≤ (X : ℝ) ^ (76 / 100 : ℝ) := by
        rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have h76a' : (X : ℝ) ^ (1 / 200 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) =
          (X : ℝ) ^ (76 / 100 : ℝ) := by
        rw [← mul_assoc]; exact h76a
      set W := |totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| +
           (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)
      have hW_nn : 0 ≤ W := add_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)))
      have hW_le : W ≤ (Ctot + Csq) * K1 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) +
          2 * Cd * K1 * (X : ℝ) ^ (51 / 100 : ℝ) := by
        dsimp only [W]
        have hA' : |totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
              vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| ≤
            (Ctot + Csq) * K1 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by
          linarith only [hA, show (Ctot + Csq) * K1 * (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) =
            (Ctot + Csq) * K1 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) by ring]
        exact add_le_add hA' hB
      calc ((rhoSqNegOne d : ℝ) / (d : ℝ)) * W
          = (1 / (d : ℝ)) * ((rhoSqNegOne d : ℝ) * W) := by ring
        _ ≤ (1 / (d : ℝ)) * ((Cd * (X : ℝ) ^ (1 / 200 : ℝ)) *
              ((Ctot + Csq) * K1 * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) +
               2 * Cd * K1 * (X : ℝ) ^ (51 / 100 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hrho hW_le hW_nn (by positivity)) (by positivity)
        _ = (1 / (d : ℝ)) * (Cd * (Ctot + Csq) * K1 *
              ((X : ℝ) ^ (1 / 200 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ))) +
              2 * Cd ^ 2 * K1 * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ))) := by ring
        _ ≤ (1 / (d : ℝ)) * (Cd * (Ctot + Csq) * K1 * (X : ℝ) ^ (76 / 100 : ℝ) +
              2 * Cd ^ 2 * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [h76a']
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h76b (by positivity))
        _ ≤ (1 / (d : ℝ)) * (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hnn : 0 ≤ K1 * (X : ℝ) ^ (76 / 100 : ℝ) := by positivity
            have hcoef : Cd * (Ctot + Csq) + 2 * Cd ^ 2 ≤ 4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) := by
              nlinarith only [hCd, hCtot, hCsq, sq_nonneg Cd]
            have hmul := mul_le_mul_of_nonneg_right hcoef hnn
            linarith only [hmul]
    have htri := abs_sub_le (divMass X d)
      (((rhoSqNegOne d : ℝ) / (d : ℝ)) *
        ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
          vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)))
      (((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X)
    have hmid_diff : |((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          ((1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) -
        ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X| ≤
        ((rhoSqNegOne d : ℝ) / (d : ℝ)) *
          (|totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| +
           (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_sub_comm]
      have hrewrite : totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) =
          (totalMass X - (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) +
          (1 / 2 : ℝ) * ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1 ∧ ¬ Nat.Coprime l d),
            vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) := by
        linarith [hsplit_l]
      rw [hrewrite]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)))]
    linarith [htri, hpw, hmid_diff, ht1, ht2]
  -- Sum hpoint over d ∈ (Icc 1 D).filter IsGoodModulus
  calc ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
          |divMass X d - ((rhoSqNegOne d : ℝ) / (d : ℝ)) * totalMass X|
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus,
          ((4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ) +
           (1 / (d : ℝ)) * (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) +
           |divMass X d - divMass0 X d|) := Finset.sum_le_sum hpoint
    _ ≤ C * ((D : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) + (X : ℝ) ^ (7 / 8 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_mul]
        have hcardD : (((Finset.Icc 1 D).filter IsGoodModulus).card : ℝ) ≤ (D : ℝ) := by
          have : ((Finset.Icc 1 D).filter IsGoodModulus).card ≤ D :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast this
        have hdrop_sub : ∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, |divMass X d - divMass0 X d| ≤
            Cdrop * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 3 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
            (hdrop X D (by omega))
        have hdrop_78 : Cdrop * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
            Cdrop * K1 * (X : ℝ) ^ (7 / 8 : ℝ) := by
          calc _ ≤ Cdrop * (X : ℝ) ^ (5 / 8 : ℝ) * (K1 * (X : ℝ) ^ (1 / 200 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog3X (by positivity)
            _ = Cdrop * K1 * ((X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
            _ ≤ Cdrop * K1 * (X : ℝ) ^ (7 / 8 : ℝ) := by
                rw [← Real.rpow_add hXpos]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
        have hmid_78 : (∑ d ∈ (Finset.Icc 1 D).filter IsGoodModulus, (1 : ℝ) / (d : ℝ)) *
              (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) ≤
            (8 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2) * (X : ℝ) ^ (7 / 8 : ℝ) := by
          calc _ ≤ (2 * (K1 * (X : ℝ) ^ (1 / 200 : ℝ))) *
                (4 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 * (X : ℝ) ^ (76 / 100 : ℝ)) :=
                mul_le_mul_of_nonneg_right (hsum_inv.trans (mul_le_mul_of_nonneg_left hlog1X (by norm_num))) (by positivity)
            _ = (8 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2) * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ)) := by ring
            _ ≤ (8 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2) * (X : ℝ) ^ (7 / 8 : ℝ) := by
                rw [← Real.rpow_add hXpos]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by positivity)
        have hfirst : (((Finset.Icc 1 D).filter IsGoodModulus).card : ℝ) *
              ((4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ)) ≤
            (4 * (16 * Cg + 4) * Cd * K1) * ((D : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hcardD (by positivity : 0 ≤ (4 * (16 * Cg + 4) * Cd * K1) * (X : ℝ) ^ (51 / 100 : ℝ))
          linarith
        have hC_ge1 : 4 * (16 * Cg + 4) * Cd * K1 ≤ C := by
          dsimp only [C]
          have hK1_sq : K1 ≤ K1 ^ 2 := by nlinarith only [hK1]
          have hCd_le : Cd ≤ Cd + Cd ^ 2 := by have : 0 ≤ Cd ^ 2 := sq_nonneg Cd; linarith only [this]
          have h1' : (16 * Cg + 4) * Cd * K1 ≤ 16 * (Cg + Ctot + Csq + 4) * (Cd + Cd ^ 2) * K1 ^ 2 := by
            have ha : 16 * Cg + 4 ≤ 16 * (Cg + Ctot + Csq + 4) := by linarith only [hCg, hCtot, hCsq]
            have hb : Cd * K1 ≤ (Cd + Cd ^ 2) * K1 ^ 2 :=
              mul_le_mul hCd_le hK1_sq (by linarith only [hK1]) (by linarith only [hCd, hCd_le])
            have hmul := mul_le_mul ha hb (by positivity) (by positivity)
            linarith only [hmul]
          have hnn1 : 0 ≤ (Cd + Cd ^ 2) * K1 ^ 2 * (Cg + Ctot + Csq + 4) := by positivity
          have hnn2 : 0 ≤ Cdrop * K1 := by positivity
          linarith only [h1', hnn1, hnn2]
        have hC_ge2 : 8 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2 + Cdrop * K1 ≤ C := by
          dsimp only [C]
          have ha : Ctot + Csq + 4 ≤ Cg + Ctot + Csq + 4 := by linarith only [hCg]
          have hb : 0 ≤ (Cd + Cd ^ 2) * K1 ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left ha hb
          have hnn1 : 0 ≤ (Cd + Cd ^ 2) * K1 ^ 2 * (Cg + Ctot + Csq + 4) := by positivity
          have hnn2 : 0 ≤ Cdrop * K1 := by positivity
          have heq : (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2 = (Cd + Cd ^ 2) * K1 ^ 2 * (Ctot + Csq + 4) := by ring
          linarith only [hmul, hnn1, hnn2, heq]
        have hterm1 : (4 * (16 * Cg + 4) * Cd * K1) * ((D : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)) ≤
            C * ((D : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
        have hterm2 : (8 * (Cd + Cd ^ 2) * (Ctot + Csq + 4) * K1 ^ 2 + Cdrop * K1) * (X : ℝ) ^ (7 / 8 : ℝ) ≤
            C * (X : ℝ) ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
        linarith [hfirst, hmid_78, hdrop_sub, hdrop_78, hterm1, hterm2]

/-- Gaussian disk congruence count on `oddEvenBall X` for odd `d : GaussianInt` (`IsCoprime 2 d`):
`#{w ∈ oddEvenBall X : d ∣ w} = (π X / 4) / gnorm d + O(√(X / gnorm d) + 1)`. -/
lemma oddEvenBall_congruence_card (X : ℕ) {d : GaussianInt} (hd : d ≠ 0)
    (hcop : IsCoprime (2 : GaussianInt) d) :
    |(((oddEvenBall X).filter (fun w => d ∣ w)).card : ℝ) -
      (Real.pi * (X : ℝ) / 4) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) + 29 := by
  -- Find a ∈ ℤ[i] with 2 ∣ (a - 1) and d ∣ a via Bezout: u * 2 + v * d = 1 => a = v * d!
  rcases hcop with ⟨u, v, huv⟩
  let a : GaussianInt := v * d
  have ha_mod2 : (2 : GaussianInt) ∣ a - 1 := ⟨-u, by dsimp only [a]; linear_combination huv⟩
  have ha_modd : d ∣ a := ⟨v, by dsimp only [a]; ring⟩
  have h2d_ne : (2 : GaussianInt) * d ≠ 0 := mul_ne_zero (by decide) hd
  have hcop' : IsCoprime (2 : GaussianInt) d := ⟨u, v, huv⟩
  have hset_eq : (oddEvenBall X).filter (fun w => d ∣ w) =
      (gBall X).filter (fun w => (2 : GaussianInt) * d ∣ w - a) := by
    ext w
    simp only [oddEvenBall, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hwB, h2w⟩, hdw⟩
      refine ⟨hwB, ?_⟩
      have h2sub : (2 : GaussianInt) ∣ w - a := by
        have : w - a = (w - 1) - (a - 1) := by ring
        rw [this]; exact dvd_sub h2w ha_mod2
      have hdsub : d ∣ w - a := dvd_sub hdw ha_modd
      exact hcop'.mul_dvd h2sub hdsub
    · rintro ⟨hwB, h2dw⟩
      have h2sub : (2 : GaussianInt) ∣ w - a := dvd_trans (dvd_mul_right 2 d) h2dw
      have hdsub : d ∣ w - a := dvd_trans (dvd_mul_left d 2) h2dw
      refine ⟨⟨hwB, ?_⟩, ?_⟩
      · have : w - 1 = (w - a) + (a - 1) := by ring
        rw [this]; exact dvd_add h2sub ha_mod2
      · have : w = (w - a) + a := by ring
        rw [this]; exact dvd_add hdsub ha_modd
  rw [hset_eq]
  have hc := congruence_disk_card X h2d_ne a
  have hgn : gnorm ((2 : GaussianInt) * d) = 4 * gnorm d := by
    rw [gnorm_mul]
    have hgn2 : gnorm (2 : GaussianInt) = 4 := by decide
    rw [hgn2]
  rw [hgn, Nat.cast_mul, Nat.cast_ofNat] at hc
  have hdiv1 : Real.pi * (X : ℝ) / (4 * (gnorm d : ℝ)) = (Real.pi * (X : ℝ) / 4) / (gnorm d : ℝ) := by ring
  rw [hdiv1] at hc
  have hsqrt_le : Real.sqrt ((X : ℝ) / (4 * (gnorm d : ℝ))) ≤ Real.sqrt ((X : ℝ) / (gnorm d : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
    exact div_le_div_of_nonneg_left (by positivity) hgn_pos (by linarith)
  linarith

/-- Sum of `oddEvenBall` Type I errors over all odd primary Gaussian integers `d` with `gnorm d ≤ D`. -/
theorem oddEvenBall_typeI_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℕ, 16 ≤ X → 1 ≤ D → D ≤ X →
      ∑ d ∈ (gPrimaryBall D).filter (fun d => IsCoprime (2 : GaussianInt) d),
        |(((oddEvenBall X).filter (fun w => d ∣ w)).card : ℝ) -
          (Real.pi * (X : ℝ) / 4) / (gnorm d : ℝ)| ≤
        C * (Real.sqrt ((X : ℝ) * (D : ℝ)) + (D : ℝ)) := by
  refine ⟨5000, by norm_num, fun X D hX hD1 hDX => ?_⟩
  -- For each d, error ≤ 10 * √(X / gnorm d) + 29; group by dyadic norm or bound via gPrimaryBall_card!
  -- Actually even simpler: for each n ∈ [1, D], #{d ∈ gPrimaryBall D : gnorm d = n} ≤ (Nat.divisors n).card ≤ ...
  -- Wait: for ANY k ≤ D, (gPrimaryBall k).card ≤ 4 * k (by congruence_disk_card for d = 1: |gBall k| ≤ π k + 10 √k + 29 ≤ 43 k)!
  -- By Abel summation on #{d ∈ gPrimaryBall D : gnorm d ≤ t} ≤ 16 * t:
  -- ∑_{d ∈ gPrimaryBall D} 1 / √(gnorm d) ≤ 100 * √D!
  have hball_card : ∀ M : ℕ, 1 ≤ M → ((gPrimaryBall M).card : ℝ) ≤ 44 * (M : ℝ) := by
    intro M hM
    have hsub : gPrimaryBall M ⊆ gBall M := fun d hd => by
      simp only [mem_gPrimaryBall, mem_gBall] at hd ⊢; exact hd.2
    have h1 : ((gPrimaryBall M).card : ℝ) ≤ ((gBall M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hdisk := congruence_disk_card M (d := 1) one_ne_zero 0
    have hfilt : (gBall M).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall M := by ext z; simp
    rw [hfilt, gnorm_one, Nat.cast_one, div_one, div_one] at hdisk
    have hup := (abs_le.1 hdisk).2
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    nlinarith
  have hpoint : ∀ d ∈ (gPrimaryBall D).filter (fun d => IsCoprime (2 : GaussianInt) d),
      |(((oddEvenBall X).filter (fun w => d ∣ w)).card : ℝ) -
        (Real.pi * (X : ℝ) / 4) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt (X : ℝ) / Real.sqrt (gnorm d : ℝ) + 29 := by
    intro d hd
    rcases Finset.mem_filter.1 hd with ⟨hdB, hcop⟩
    have hd_ne : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hdB).1
    have h1 := oddEvenBall_congruence_card X hd_ne hcop
    rw [Real.sqrt_div (by positivity)] at h1
    linarith [show 10 * (Real.sqrt (X : ℝ) / Real.sqrt (gnorm d : ℝ)) =
      10 * Real.sqrt (X : ℝ) / Real.sqrt (gnorm d : ℝ) by ring]
  have hsqrt2_pow : ∀ n : ℕ, (Real.sqrt 2) ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
  -- Sum 1 / √(gnorm d) over d ∈ gPrimaryBall D via dyadic shells 2^j ≤ gnorm d < 2^{j+1}
  have hsum_inv_sqrt : ∑ d ∈ gPrimaryBall D, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 400 * Real.sqrt (D : ℝ) := by
    let K := Nat.log 2 D
    have hcover : gPrimaryBall D ⊆ (Finset.range (K + 1)).biUnion (fun j =>
        (gPrimaryBall D).filter (fun d => 2 ^ j ≤ gnorm d ∧ gnorm d < 2 ^ (j + 1))) := by
      intro d hd
      have hpos : 1 ≤ gnorm d := (gnorm_pos_iff d).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1)
      have hleD : gnorm d ≤ D := (mem_gPrimaryBall.1 hd).2
      let j := Nat.log 2 (gnorm d)
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right hleD)), ?_⟩
      exact Finset.mem_filter.2 ⟨hd, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (gnorm d)⟩
    have h1 : ∑ d ∈ gPrimaryBall D, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤
        ∑ j ∈ Finset.range (K + 1),
          ∑ d ∈ (gPrimaryBall D).filter (fun d => 2 ^ j ≤ gnorm d ∧ gnorm d < 2 ^ (j + 1)),
            (1 : ℝ) / Real.sqrt (gnorm d : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)).trans
        (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
    have hshell : ∀ j ∈ Finset.range (K + 1),
        ∑ d ∈ (gPrimaryBall D).filter (fun d => 2 ^ j ≤ gnorm d ∧ gnorm d < 2 ^ (j + 1)),
          (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 88 * (Real.sqrt 2) ^ j := by
      intro j _
      let Sj := (gPrimaryBall D).filter (fun d => 2 ^ j ≤ gnorm d ∧ gnorm d < 2 ^ (j + 1))
      have hsub : Sj ⊆ gPrimaryBall (2 ^ (j + 1)) := by
        intro d hd
        simp only [Sj, Finset.mem_filter, mem_gPrimaryBall] at hd ⊢
        exact ⟨hd.1.1, hd.2.2.le⟩
      have hcard : (Sj.card : ℝ) ≤ 44 * ((2 ^ (j + 1) : ℕ) : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub : (Sj.card : ℝ) ≤ ((gPrimaryBall (2 ^ (j + 1))).card : ℝ)).trans
          (hball_card (2 ^ (j + 1)) (Nat.one_le_pow _ _ (by norm_num)))
      have heach : ∀ d ∈ Sj, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ (1 : ℝ) / (Real.sqrt 2) ^ j := by
        intro d hd
        have hge : ((2 ^ j : ℕ) : ℝ) ≤ (gnorm d : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hd).2.1
        have hsq : (Real.sqrt 2) ^ j = Real.sqrt ((2 ^ j : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, hsqrt2_pow]
        rw [hsq]
        exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hge)
      calc ∑ d ∈ Sj, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)
          ≤ (Sj.card : ℝ) * ((1 : ℝ) / (Real.sqrt 2) ^ j) := by
            calc _ ≤ ∑ _d ∈ Sj, ((1 : ℝ) / (Real.sqrt 2) ^ j) := Finset.sum_le_sum heach
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (44 * ((2 ^ (j + 1) : ℕ) : ℝ)) * ((1 : ℝ) / (Real.sqrt 2) ^ j) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 88 * (Real.sqrt 2) ^ j := by
            have h2j : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((Real.sqrt 2) ^ j * (Real.sqrt 2) ^ j) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', ← mul_pow, Real.mul_self_sqrt (by norm_num)]
            have hpos : (Real.sqrt 2) ^ j ≠ 0 := pow_ne_zero j (Real.sqrt_pos.2 (by norm_num)).ne'
            rw [h2j]; field_simp [hpos]; ring
    -- Geometric series ∑_{j=0}^K (√2)^j = ((√2)^{K+1} - 1) / (√2 - 1) ≤ 4 * (√2)^K ≤ 4 * √D!
    have hgeom : ∑ j ∈ Finset.range (K + 1), (Real.sqrt 2) ^ j ≤ 4 * Real.sqrt (D : ℝ) := by
      have hne : Real.sqrt 2 ≠ 1 := by
        intro h; have := congrArg (fun x => x ^ 2) h; norm_num at this
      rw [geom_sum_eq hne]
      have hsqrt2_gt : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsqrt2_lt : Real.sqrt 2 ≤ (15 / 10 : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hpowK : (Real.sqrt 2) ^ K ≤ Real.sqrt (D : ℝ) := by
        rw [hsqrt2_pow]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      have hnum : (Real.sqrt 2) ^ (K + 1) - 1 ≤ (15 / 10 : ℝ) * Real.sqrt (D : ℝ) := by
        rw [pow_succ']
        have := mul_le_mul hsqrt2_lt hpowK (by positivity) (by norm_num)
        linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.sqrt_nonneg (D : ℝ)]
    calc ∑ d ∈ gPrimaryBall D, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)
        ≤ ∑ j ∈ Finset.range (K + 1), (88 * (Real.sqrt 2) ^ j) :=
          h1.trans (Finset.sum_le_sum hshell)
      _ = 88 * ∑ j ∈ Finset.range (K + 1), (Real.sqrt 2) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ 88 * (4 * Real.sqrt (D : ℝ)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ ≤ 400 * Real.sqrt (D : ℝ) := by nlinarith [Real.sqrt_nonneg (D : ℝ)]
  calc ∑ d ∈ (gPrimaryBall D).filter (fun d => IsCoprime (2 : GaussianInt) d),
          |(((oddEvenBall X).filter (fun w => d ∣ w)).card : ℝ) -
            (Real.pi * (X : ℝ) / 4) / (gnorm d : ℝ)|
      ≤ ∑ d ∈ (gPrimaryBall D).filter (fun d => IsCoprime (2 : GaussianInt) d),
          (10 * Real.sqrt (X : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) := Finset.sum_le_sum hpoint
    _ ≤ ∑ d ∈ gPrimaryBall D, (10 * Real.sqrt (X : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 10 * Real.sqrt (X : ℝ) * (∑ d ∈ gPrimaryBall D, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) +
          29 * ((gPrimaryBall D).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (29 : ℝ), Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 10 * Real.sqrt (X : ℝ) * (400 * Real.sqrt (D : ℝ)) + 29 * (44 * (D : ℝ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv_sqrt (by positivity))
            (mul_le_mul_of_nonneg_left (hball_card D hD1) (by norm_num))
    _ ≤ 5000 * (Real.sqrt ((X : ℝ) * (D : ℝ)) + (D : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
          nlinarith [Real.sqrt_nonneg (X : ℝ), Real.sqrt_nonneg (D : ℝ)]

end

end FouvryIwaniec1997
