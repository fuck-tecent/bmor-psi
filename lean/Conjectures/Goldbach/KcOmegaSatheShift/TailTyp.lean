import Mathlib
import Conjectures.Goldbach.KcOmegaChainPattern
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W

/-!
# Tail definitions, Case (1) (`W = 1` on typical shifts), block Mertens bounds, and helpers
-/

namespace KcSatheShift

namespace Tail

noncomputable section

open Finset Filter
open scoped Classical

/-! ## Case split definitions for `Blk1110U` -/

/-- Primes `p ≤ x` with `Ω(|p - b|) = j` (and squarefree when `flat = true`). -/
def Pset (flat : Bool) (b : ℤ) (j x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j ∧
      (flat = true → Squarefree (shiftNat b p)))

lemma piSel_eq (flat : Bool) (b : ℤ) (j x : ℕ) :
    (piSel flat b j x : ℝ) = ((Pset flat b j x).card : ℝ) := by
  congr 1
  unfold piSel Pset
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte, pib]
    congr 1
    apply Finset.filter_congr
    intro p _
    unfold shiftNat
    simp
  · simp only [↓reduceIte, pibb]
    congr 1
    apply Finset.filter_congr
    intro p _
    unfold shiftNat
    constructor
    · rintro ⟨hp, hsq, hc⟩
      refine ⟨hp, ?_, fun _ => hsq⟩
      rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hc]
    · rintro ⟨hp, hc, hsq⟩
      have hsq' := hsq trivial
      refine ⟨hp, hsq', ?_⟩
      rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq'.ne_zero).mpr hsq', hc]

/-- Cofactor `e = |p - b| / P+(|p - b|)`. -/
def cofE (b : ℤ) (p : ℕ) : ℕ := shiftNat b p / Pplus (shiftNat b p)

/-- The `i`-th index block `[blkA, blkB]` (`i < k`), separated by gaps of at least `3`. -/
def blkA (B k i : ℕ) : ℕ := i * (B / k) + 1
def blkB (B k i : ℕ) : ℕ := i * (B / k) + (B / k - 3)

/-- The union of marks in the `i`-th block. -/
def Vblk (lam0 : ℝ) (b : ℤ) (B k i : ℕ) : Finset ℕ :=
  (Finset.Icc (blkA B k i) (blkB B k i)).biUnion (markP lam0 b)

/-- `e = cofE b p` is good: coprime to `b`, `b * e` even, not flawed, and hits every block. -/
def GoodU (lam0 : ℝ) (b : ℤ) (B k p : ℕ) : Prop :=
  Nat.Coprime (cofE b p) (Int.natAbs b) ∧ Even (b * (cofE b p : ℤ)) ∧
    ¬ (∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p) ∧
    ∀ i, i < k → ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧ 1 ≤ omegaI lam0 b h (cofE b p)

/-- Common shape of the three tail counting bounds (Cases 2, 3, 4). -/
def UStmt (bad : Bool → ℝ → ℝ → ℝ → ℕ → ℕ → ℤ → ℕ → ℕ → ℕ → Prop)
    (errK : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      (((Pset flat b j x).filter (fun p => bad flat η lam (lam0Of x) (BOf x) k b x j p)).card : ℝ) ≤
        (errK K γ η lam (j - 1 - varpi b) + ε) * Hstar b x (j - 1 - varpi b)

/-- Case (2): `p ≥ η x` and `e` is not good. -/
def bad2 (_flat : Bool) (η _lam lam0 : ℝ) (B k : ℕ) (b : ℤ) (x _j p : ℕ) : Prop :=
  η * (x : ℝ) ≤ (p : ℝ) ∧ ¬ GoodU lam0 b B k p

/-- Case (3): `p ≥ η x` and `P+(|p - b|) ≤ x ^ lam`. -/
def bad3 (_flat : Bool) (η lam _lam0 : ℝ) (_B _k : ℕ) (b : ℤ) (x _j p : ℕ) : Prop :=
  η * (x : ℝ) ≤ (p : ℝ) ∧ (Pplus (shiftNat b p) : ℝ) ≤ (x : ℝ) ^ lam

/-- Case (4): `p < η x`. -/
def bad4 (_flat : Bool) (η _lam _lam0 : ℝ) (_B _k : ℕ) (_b : ℤ) (x _j p : ℕ) : Prop :=
  (p : ℝ) < η * (x : ℝ)

def U2Stmt : Prop := UStmt bad2 (fun K γ _η _lam r' => K * Real.exp (-γ * (r' : ℝ) / 3))
def U3Stmt : Prop := UStmt bad3 (fun K _γ _η lam _r' => K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)))
def U4Stmt : Prop := UStmt bad4 (fun K _γ η _lam _r' => K * η)

/-! ## Block arithmetic and Mertens lower bound for `Vblk` (using `MertensB`) -/

lemma blk_le (B k i : ℕ) (_hk : 1 ≤ k) (hi : i < k) : blkB B k i ≤ B := by
  unfold blkB
  have h1 : (i + 1) * (B / k) ≤ k * (B / k) := Nat.mul_le_mul_right _ (by omega)
  have h2 : k * (B / k) ≤ B := Nat.mul_div_le B k
  rw [add_mul, one_mul] at h1
  generalize i * (B / k) = t at h1 ⊢
  generalize k * (B / k) = w at h1 h2
  generalize B / k = u at h1 ⊢
  omega

lemma mem_Vblk (lam0 : ℝ) (b : ℤ) (B k i p : ℕ) (hp : p ∈ Vblk lam0 b B k i) :
    ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧ p ∈ markP lam0 b h := by
  unfold Vblk at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨h, hh, hp⟩ := hp
  exact ⟨h, (Finset.mem_Icc.mp hh).1, (Finset.mem_Icc.mp hh).2, hp⟩

lemma not_dvd_of_miss (lam0 : ℝ) (b : ℤ) (B k i e : ℕ) (he : 1 ≤ e)
    (hmiss : ∀ h, blkA B k i ≤ h → h ≤ blkB B k i → omegaI lam0 b h e = 0) :
    ∀ p ∈ Vblk lam0 b B k i, ¬ (p ∣ e) := by
  intro p hp hpe
  obtain ⟨h, h1, h2, hph⟩ := mem_Vblk lam0 b B k i p hp
  have h0 := hmiss h h1 h2
  unfold omegaI at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hm := Finset.mem_filter.mp hph
  apply h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hpe)))
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hpe⟩

/-- Weight `t_p` of Lemma 11.5 at base point `b`. -/
def tpb (b : ℤ) (p : ℕ) : ℝ :=
  if p = 2 then (if Odd b then 1 / 2 else 0)
  else if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) - 2)) else 0

lemma tpb_ge (b : ℤ) (p : ℕ) (hp : 2 < p) (hpb : ¬ ((p : ℤ) ∣ b)) : 1 / (p : ℝ) ≤ tpb b p := by
  unfold tpb
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, hpb⟩)]
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

lemma mark_gt (lam0 : ℝ) (hl : 1 ≤ lam0) (b : ℤ) (h p : ℕ) (hp : p ∈ markP lam0 b h) :
    Real.exp lam0 < (p : ℝ) ∧ 2 < p ∧ Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) := by
  have hm := Finset.mem_filter.mp hp
  have h1 := exp_le_mark lam0 (by linarith) (h - 1)
  have hlt : Real.exp lam0 < (p : ℝ) := lt_of_le_of_lt h1 hm.2.2.1
  have he : (2 : ℝ) < Real.exp lam0 := by
    have := Real.add_one_lt_exp (show lam0 ≠ 0 by linarith)
    linarith
  refine ⟨hlt, ?_, hm.2.1, hm.2.2.2.2⟩
  have : (2 : ℝ) < p := by linarith
  exact_mod_cast this

lemma sum_inv_primes_Ioc (x1 x2 : ℝ) (hx1 : 0 ≤ x1) (hx2 : x1 ≤ x2) :
    (∑ p ∈ (Finset.Ioc 0 (Nat.floor x2)).filter Nat.Prime, (1 : ℝ) / p) -
      (∑ p ∈ (Finset.Ioc 0 (Nat.floor x1)).filter Nat.Prime, (1 : ℝ) / p) =
    ∑ p ∈ (Finset.range (Nat.floor x2 + 1)).filter
        (fun p : ℕ => p.Prime ∧ x1 < (p : ℝ) ∧ (p : ℝ) ≤ x2), (1 : ℝ) / p := by
  set A := (Finset.Ioc 0 (Nat.floor x2)).filter Nat.Prime with hA
  set B := (Finset.Ioc 0 (Nat.floor x1)).filter Nat.Prime with hB
  have hBA : B ⊆ A := by
    intro p hp
    rw [hB, Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [hA, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_le_floor hx2)⟩, hp.2⟩
  rw [← Finset.sum_sdiff_eq_sub hBA]
  congr 1
  ext p
  simp only [hA, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hp0, hp2⟩, hpP⟩, hnot⟩
    have hgt : Nat.floor x1 < p := by
      by_contra hle; push Not at hle; exact hnot ⟨⟨hp0, hle⟩, hpP⟩
    exact ⟨by omega, hpP, (Nat.floor_lt hx1).mp hgt, (Nat.le_floor_iff (le_trans hx1 hx2)).mp hp2⟩
  · rintro ⟨_, hpP, h1, h2⟩
    refine ⟨⟨⟨hpP.pos, Nat.le_floor h2⟩, hpP⟩, ?_⟩
    rintro ⟨⟨_, hle⟩, _⟩
    have : (p : ℝ) ≤ x1 := (Nat.le_floor_iff hx1).mp hle
    linarith

lemma exists_mark_in_block (lam0 : ℝ) (_hl : 0 ≤ lam0) (b : ℤ) (a c p : ℕ) (ha : 1 ≤ a)
    (hac : a ≤ c) (hp : p.Prime) (hpb : ¬ ((p : ℤ) ∣ b))
    (h1 : Real.exp (((2 : ℕ) ^ (a - 1) : ℝ) * lam0) < (p : ℝ))
    (h2 : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ c : ℝ) * lam0)) :
    ∃ h, a ≤ h ∧ h ≤ c ∧ p ∈ markP lam0 b h := by
  have hex : ∃ h : ℕ, a ≤ h ∧ (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ h : ℝ) * lam0) := ⟨c, hac, h2⟩
  set h0 := Nat.find hex with hh0
  have hspec := Nat.find_spec hex
  have hle : h0 ≤ c := Nat.find_min' hex ⟨hac, h2⟩
  refine ⟨h0, hspec.1, hle, (mem_markP lam0 b h0 p).mpr ⟨hp, ?_, hspec.2, hpb⟩⟩
  by_cases heq : h0 = a
  · rw [heq]; exact h1
  · have hlt : a ≤ h0 - 1 := by omega
    have hprev := Nat.find_min hex (show h0 - 1 < h0 by omega)
    push Not at hprev
    exact hprev hlt

/-- Elementary Mertens lower bound on `Vblk` via a single endpoint subtraction (`MertensB`). -/
lemma Vblk_tp_lower (b : ℤ) (hb : b ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      4 ≤ lam0Of x ∧ 4 * k ≤ BOf x ∧
      ∀ i, i < k →
        (1 / (40 * (k : ℝ))) * (mb b x + 2) ≤ ∑ p ∈ Vblk (lam0Of x) b (BOf x) k i, tpb b p := by
  obtain ⟨Cm, hCm⟩ := Mertens.sum_prime_div_eq_log_log
  set C : ℝ := max Cm 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hCm' : ∀ y : ℝ, 2 ≤ y →
      |∑ p ∈ (Finset.Ioc 0 (Nat.floor y)).filter Nat.Prime, (1 : ℝ) / p - Real.log (Real.log y)| ≤ C :=
    fun y hy => le_trans (hCm y hy) (le_max_left Cm 0)
  obtain ⟨x1, hx1⟩ := ev_exp_lam0_ge 0 ((Int.natAbs b : ℝ) + 3) le_rfl (by positivity)
  set T : ℝ := max 70 (max (40 * (k : ℝ)) (120 * (k : ℝ) * (2 * C + 5))) with hT
  obtain ⟨x2, hx2⟩ := ev_log2_ge T
  refine ⟨max x1 x2, fun x hx => ?_⟩
  obtain ⟨hL1, hlam4, hexp_b⟩ := hx1 x (le_of_max_le_left hx)
  have hL2T : T ≤ Real.log (Real.log (x : ℝ)) := hx2 x (le_of_max_le_right hx)
  set L2 := Real.log (Real.log (x : ℝ)) with hL2def
  set lam0 := lam0Of x with hlam0def
  set B := BOf x with hBdef
  have hL2_70 : 70 ≤ L2 := le_trans (le_max_left _ _) hL2T
  have hL2_40k : 40 * (k : ℝ) ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2T
  have hL2_C : 120 * (k : ℝ) * (2 * C + 5) ≤ L2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2T
  have hB_lo : L2 / 10 ≤ (B : ℝ) := BOf_lower x hL2_70
  have h4kB : 4 * k ≤ B := by
    have : (4 * k : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hlam4, h4kB, fun i hi => ?_⟩
  have hBk4 : 4 ≤ B / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  set a := blkA B k i with ha
  set c := blkB B k i with hc
  have ha1 : 1 ≤ a := by unfold blkA at ha; omega
  have hac : a ≤ c := by unfold blkA at ha; unfold blkB at hc; omega
  set y1 := Real.exp (((2 : ℕ) ^ (a - 1) : ℝ) * lam0) with hy1
  set y2 := Real.exp (((2 : ℕ) ^ c : ℝ) * lam0) with hy2
  have hexp_ge : (Int.natAbs b : ℝ) + 3 ≤ Real.exp lam0 := by
    simpa [Real.rpow_zero] using hexp_b
  have hy1_ge_exp : Real.exp lam0 ≤ y1 := exp_le_mark lam0 (by linarith) (a - 1)
  have hy1_2 : 2 ≤ y1 :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (Int.natAbs b)]) (le_trans hexp_ge hy1_ge_exp)
  have hy1_le_y2 : y1 ≤ y2 := by
    apply Real.exp_le_exp.mpr
    have hpow : ((2 : ℕ) ^ (a - 1) : ℝ) ≤ ((2 : ℕ) ^ c : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (by linarith)
  have hy2_2 : 2 ≤ y2 := le_trans hy1_2 hy1_le_y2
  -- Every prime in `(y1, y2]` lies in `Vblk`
  have hsub : (Finset.range (Nat.floor y2 + 1)).filter
      (fun p : ℕ => p.Prime ∧ y1 < (p : ℝ) ∧ (p : ℝ) ≤ y2) ⊆ Vblk lam0 b B k i := by
    intro p hp
    obtain ⟨_, hpr, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpb : ¬ ((p : ℤ) ∣ b) := by
      intro hdiv
      have hdiv' : p ∣ Int.natAbs b := Int.natCast_dvd.mp hdiv
      have hle : p ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdiv'
      have hleR : (p : ℝ) ≤ (Int.natAbs b : ℝ) := by exact_mod_cast hle
      exact not_lt_of_ge (le_trans hleR (le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3))
        (le_trans hexp_ge hy1_ge_exp))) hp1
    obtain ⟨h, hh1, hh2, hpm⟩ := exists_mark_in_block lam0 (by linarith) b a c p ha1 hac hpr hpb hp1 hp2
    unfold Vblk
    exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨hh1, hh2⟩, hpm⟩
  have hsum_ge : ∑ p ∈ (Finset.range (Nat.floor y2 + 1)).filter
      (fun p : ℕ => p.Prime ∧ y1 < (p : ℝ) ∧ (p : ℝ) ≤ y2), (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Vblk lam0 b B k i, tpb b p := by
    calc ∑ p ∈ (Finset.range (Nat.floor y2 + 1)).filter
            (fun p : ℕ => p.Prime ∧ y1 < (p : ℝ) ∧ (p : ℝ) ≤ y2), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Vblk lam0 b B k i, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ Vblk lam0 b B k i, tpb b p := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨h, _, _, hph⟩ := mem_Vblk lam0 b B k i p hp
          obtain ⟨_, hp2, _, hpb⟩ := mark_gt lam0 (by linarith) b h p hph
          exact tpb_ge b p hp2 hpb
  rw [← sum_inv_primes_Ioc y1 y2 (le_trans zero_le_two hy1_2) hy1_le_y2] at hsum_ge
  have hm1 := (abs_le.mp (hCm' y1 hy1_2)).2
  have hm2 := (abs_le.mp (hCm' y2 hy2_2)).1
  have hll1 : Real.log (Real.log y1) = ((a - 1 : ℕ) : ℝ) * Real.log 2 + Real.log lam0 := by
    rw [hy1, Real.log_exp, Real.log_mul (by positivity) (by linarith)]
    push_cast; rw [Real.log_pow]
  have hll2 : Real.log (Real.log y2) = (c : ℝ) * Real.log 2 + Real.log lam0 := by
    rw [hy2, Real.log_exp, Real.log_mul (by positivity) (by linarith)]
    push_cast; rw [Real.log_pow]
  have hdiff_ac : (c : ℝ) - ((a - 1 : ℕ) : ℝ) = ((B / k - 3 : ℕ) : ℝ) := by
    have hca : c - (a - 1) = B / k - 3 := by unfold blkA at ha; unfold blkB at hc; omega
    have hle_ac : a - 1 ≤ c := by omega
    rw [← Nat.cast_sub hle_ac, hca]
  have hBdiv : (B : ℝ) / (k : ℝ) - 4 ≤ ((B / k - 3 : ℕ) : ℝ) := by
    have h1 : B < (B / k) * k + k := by
      have := Nat.div_add_mod B k
      have := Nat.mod_lt B (show 0 < k by omega)
      have := Nat.mul_comm k (B / k)
      omega
    have h1R : (B : ℝ) < ((B / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast h1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h2 : (B : ℝ) / (k : ℝ) - 1 ≤ ((B / k : ℕ) : ℝ) := by
      rw [div_sub_one hkpos.ne', div_le_iff₀ hkpos]; linarith
    have h3 : ((B / k : ℕ) : ℝ) - 3 ≤ ((B / k - 3 : ℕ) : ℝ) := by
      have : B / k ≤ (B / k - 3) + 3 := by omega
      have : ((B / k : ℕ) : ℝ) ≤ ((B / k - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hB_div_lo : L2 / (10 * (k : ℝ)) - 4 ≤ ((B / k - 3 : ℕ) : ℝ) := by
    have h1 : L2 / (10 * (k : ℝ)) ≤ (B : ℝ) / (k : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hB_lo hkpos.le
    linarith
  have hmul_log2 : (L2 / (10 * (k : ℝ)) - 4) * (1 / 2) ≤ ((B / k - 3 : ℕ) : ℝ) * Real.log 2 := by
    have hnn : 0 ≤ L2 / (10 * (k : ℝ)) - 4 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    exact mul_le_mul hB_div_lo hlog2.le (by norm_num) (Nat.cast_nonneg _)
  have hmb_le : mb b x + 2 ≤ L2 + 2 := by
    unfold mb; linarith [sb_nonneg b]
  have hkey : (1 / (40 * (k : ℝ))) * (L2 + 2) ≤ (L2 / (10 * (k : ℝ)) - 4) * (1 / 2) - 2 * C := by
    have h1 : 120 * (k : ℝ) * (2 * C + 5) ≤ L2 := hL2_C
    have h2 : (2 * C + 5) ≤ L2 / (120 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (1 / (40 * (k : ℝ))) * (L2 + 2) = L2 / (40 * (k : ℝ)) + 1 / (20 * (k : ℝ)) := by ring
    have h4 : (L2 / (10 * (k : ℝ)) - 4) * (1 / 2) = L2 / (20 * (k : ℝ)) - 2 := by ring
    have h5 : 1 / (20 * (k : ℝ)) ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_one (by positivity)]; linarith [hk1]
    have h6 : L2 / (20 * (k : ℝ)) - L2 / (40 * (k : ℝ)) = L2 / (40 * (k : ℝ)) := by ring
    have h7 : L2 / (120 * (k : ℝ)) ≤ L2 / (40 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ L2 := by linarith
      nlinarith
    linarith
  have hmb_mul : (1 / (40 * (k : ℝ))) * (mb b x + 2) ≤ (1 / (40 * (k : ℝ))) * (L2 + 2) :=
    mul_le_mul_of_nonneg_left hmb_le (by positivity)
  have hdiff_eq : Real.log (Real.log y2) - Real.log (Real.log y1) =
      ((B / k - 3 : ℕ) : ℝ) * Real.log 2 := by
    rw [hll2, hll1, ← hdiff_ac]; ring
  linarith

/-! ## Case (1): `Wfun = 1` on typical integers (`KcOmegaChainPattern`) -/

def Hn (lam0 : ℝ) (b : ℤ) (B n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun i => 1 ≤ omegaI lam0 b i n)

def gr (lam0 : ℝ) (b : ℤ) (B n : ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn lam0 b B n})
    (fun _ gt => sInf {h : ℕ | h ∈ Hn lam0 b B n ∧ gt + 3 ≤ h}) t

lemma gr_zero (lam0 : ℝ) (b : ℤ) (B n : ℕ) :
    gr lam0 b B n 0 = sInf {h : ℕ | h ∈ Hn lam0 b B n} := rfl

lemma gr_succ (lam0 : ℝ) (b : ℤ) (B n t : ℕ) :
    gr lam0 b B n (t + 1) = sInf {h : ℕ | h ∈ Hn lam0 b B n ∧ gr lam0 b B n t + 3 ≤ h} := rfl

lemma zero_not_mem_Hn (lam0 : ℝ) (b : ℤ) (B n : ℕ) : 0 ∉ Hn lam0 b B n := by
  intro h; have := Finset.mem_Icc.mp (Finset.mem_filter.mp h).1; omega

lemma gr_step (lam0 : ℝ) (b : ℤ) (B n t : ℕ) (hmem : gr lam0 b B n (t + 1) ∈ Hn lam0 b B n) :
    gr lam0 b B n t + 3 ≤ gr lam0 b B n (t + 1) := by
  let S : Set ℕ := {h : ℕ | h ∈ Hn lam0 b B n ∧ gr lam0 b B n t + 3 ≤ h}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hz : gr lam0 b B n (t + 1) = 0 := by
      rw [gr_succ]; change sInf S = 0; rw [hemp, Nat.sInf_empty]
    rw [hz] at hmem
    exact zero_not_mem_Hn lam0 b B n hmem
  rw [gr_succ]
  exact (Nat.sInf_mem hne).2

lemma typical_of_blocks (lam0 : ℝ) (b : ℤ) (B n k : ℕ) (a c : ℕ → ℕ)
    (hgap : ∀ i, i + 1 < k → c i + 3 ≤ a (i + 1))
    (hhit : ∀ i, i < k → ∃ h ∈ Hn lam0 b B n, a i ≤ h ∧ h ≤ c i) :
    ∀ i, i < k → gr lam0 b B n i ∈ Hn lam0 b B n ∧ gr lam0 b B n i ≤ c i := by
  intro i
  induction i with
  | zero =>
    intro hk
    obtain ⟨h, hh, _, hhc⟩ := hhit 0 hk
    refine ⟨?_, ?_⟩
    · rw [gr_zero]; exact Nat.sInf_mem ⟨h, hh⟩
    · rw [gr_zero]; exact le_trans (Nat.sInf_le hh) hhc
  | succ i ih =>
    intro hk
    obtain ⟨_, hic⟩ := ih (by omega)
    obtain ⟨h, hh, hah, hhc⟩ := hhit (i + 1) hk
    have hg := hgap i hk
    have hmemS : h ∈ ({h : ℕ | h ∈ Hn lam0 b B n ∧ gr lam0 b B n i + 3 ≤ h} : Set ℕ) :=
      ⟨hh, by omega⟩
    refine ⟨?_, ?_⟩
    · rw [gr_succ]; exact (Nat.sInf_mem ⟨h, hmemS⟩).1
    · rw [gr_succ]; exact le_trans (Nat.sInf_le hmemS) hhc

lemma gr_add (lam0 : ℝ) (b : ℤ) (B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 b B n i ∈ Hn lam0 b B n) :
    ∀ d i, i + d < k → gr lam0 b B n i + 3 * d ≤ gr lam0 b B n (i + d) := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hid
    have h1 := ih i (by omega)
    have hmem := hall (i + d + 1) (Finset.mem_range.mpr (by omega))
    have h2 := gr_step lam0 b B n (i + d) hmem
    rw [show i + (d + 1) = i + d + 1 by ring]
    omega

lemma pattern_mem_chains (lam0 : ℝ) (b : ℤ) (B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 b B n i ∈ Hn lam0 b B n) :
    (Finset.range k).image (gr lam0 b B n) ∈ chains k B := by
  have hmono : ∀ i j, i < j → j < k → gr lam0 b B n i + 3 ≤ gr lam0 b B n j := by
    intro i j hij hjk
    have h := gr_add lam0 b B n k hall (j - i) i (by omega)
    rw [show i + (j - i) = j by omega] at h
    omega
  have hinj : Set.InjOn (gr lam0 b B n) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono i j h hj; omega
    · have := hmono j i h hi; omega
  unfold chains
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hall i hi)).1
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · have := hmono i j h hj'; right; omega
    · exact absurd (by rw [h]) hxy
    · have := hmono j i h hi'; left; omega

def PhiU (lam0 : ℝ) (b : ℤ) (B k : ℕ) (J : Finset ℕ) (n : ℕ) : ℕ :=
  if (∀ i ∈ Finset.range k, gr lam0 b B n i ∈ Hn lam0 b B n) ∧
      (Finset.range k).image (gr lam0 b B n) = J then 1 else 0

lemma sum_PhiU (lam0 : ℝ) (b : ℤ) (B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 b B n i ∈ Hn lam0 b B n) :
    (∑ J ∈ chains k B, (PhiU lam0 b B k J n : ℝ)) = 1 := by
  have h : ∀ J ∈ chains k B, (PhiU lam0 b B k J n : ℝ) =
      if (Finset.range k).image (gr lam0 b B n) = J then 1 else 0 := by
    intro J _
    unfold PhiU
    by_cases hJ : (Finset.range k).image (gr lam0 b B n) = J
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hall, hJ⟩),
        ite_eq_left_of_eq_true _ _ (eq_true hJ)]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hJ h.2)),
        ite_eq_right_of_eq_false _ _ (eq_false hJ)]; norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq,
    ite_eq_left_of_eq_true _ _ (eq_true (pattern_mem_chains lam0 b B n k hall))]

lemma Pplus_mul_prime' {c q : ℕ} (hc : c ≠ 0) (hq : q.Prime) (hcq : ∀ p ∈ c.primeFactors, p ≤ q) :
    Pplus (c * q) = q := by
  have hmem : q ∈ (c * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q c, mul_ne_zero hc hq.ne_zero⟩
  have hne : (c * q).primeFactors.Nonempty := ⟨q, hmem⟩
  unfold Pplus
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · apply Finset.max'_le
    intro p hp
    rw [Nat.primeFactors_mul hc hq.ne_zero, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hcq p hp
    · rw [Nat.Prime.primeFactors hq, Finset.mem_singleton] at hp; omega
  · exact Finset.le_max' _ _ hmem

lemma AJ_spec (lam0 : ℝ) (b : ℤ) (k B : ℕ) (J : Finset ℕ) (hJ : J ∈ chains k B) (a : ℕ)
    (ha : a ∈ AJ lam0 b J) :
    a ≠ 0 ∧ ArithmeticFunction.cardFactors a = k ∧
      ∀ p, p.Prime → p ∣ a → ∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 b i := by
  obtain ⟨hJsub, hJcard⟩ := chains_sub hJ
  unfold AJ at ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hfm : ∀ j : J, f j ∈ markP lam0 b j := fun j => Fintype.mem_piFinset.mp hf j
  have hfp : ∀ j : J, (f j).Prime := fun j => (Finset.mem_filter.mp (hfm j)).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => (hfp j).ne_zero
  · rw [cardFactors_prod_primes Finset.univ f (fun j _ => hfp j), Finset.card_univ,
      Fintype.card_coe, hJcard]
  · intro p hp hpa
    obtain ⟨j, _, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpa
    have hpeq : p = f j := (Nat.prime_dvd_prime_iff_eq hp (hfp j)).mp hpj
    have hjB := Finset.mem_Icc.mp (hJsub j.2)
    exact ⟨j, hjB.1, hjB.2, hpeq ▸ hfm j⟩

lemma mark_le (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (b : ℤ) (B i p : ℕ) (hiB : i ≤ B)
    (hp : p ∈ markP lam0 b i) : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) := by
  have h1 : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) := (Finset.mem_filter.mp hp).2.2.2.1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have : (((2 : ℕ) ^ i : ℕ) : ℝ) ≤ (((2 : ℕ) ^ B : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hiB
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hlam0

/-- Case (1): `Wfun = 1` at typical integers with `q > x ^ lam`. -/
theorem Wfun_eq_one (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x e q : ℕ)
    (hb : b ≠ 0) (hlam0 : 1 ≤ lam0) (hk : 1 ≤ k) (hkB : k ≤ B)
    (hmark : Real.exp (((2 : ℕ) ^ B : ℝ) * lam0) < (x : ℝ) ^ lam)
    (hq : q.Prime) (hqx : (x : ℝ) ^ lam < (q : ℝ))
    (he : e ≠ 0) (heq : ∀ p ∈ e.primeFactors, p ≤ q)
    (hΩ : ArithmeticFunction.cardFactors e = r) (hcop : Nat.Coprime e (Int.natAbs b))
    (hsq : flat = true → Squarefree e)
    (hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 b i) → ¬ p ^ 2 ∣ e)
    (htyp : ∀ i ∈ Finset.range k, gr lam0 b B e i ∈ Hn lam0 b B e) :
    Wfun flat lam lam0 b B k r x (e * q) = 1 := by
  have hcp := (Conjectures.Goldbach.KcOmegaChainPattern b lam0 B k hb hlam0 hk hkB) e
    (Nat.one_le_iff_ne_zero.mpr he)
  have hlam0' : 0 ≤ lam0 := by linarith
  have hinner : ∀ J ∈ chains k B,
      (∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e * q),
          cLam lam x (cStar flat lam0 b B k r J) (e * q / a)) = (PhiU lam0 b B k J e : ℝ) := by
    intro J hJ
    have h2 : (∑ a ∈ (AJ lam0 b J).filter (fun a => a ∣ e), gJ lam0 b B J (e / a)) =
        (PhiU lam0 b B k J e : ℝ) := (hcp.2.1 J hJ).2.2 hns
    rw [← h2]
    have hfilt : (AJ lam0 b J).filter (fun a => a ∣ e * q) = (AJ lam0 b J).filter (fun a => a ∣ e) := by
      apply Finset.filter_congr
      intro a ha
      obtain ⟨_, _, hpa⟩ := AJ_spec lam0 b k B J hJ a ha
      have hcopq : Nat.Coprime a q := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
        intro hqa
        obtain ⟨i, _, hiB, hmi⟩ := hpa q hq hqa
        have := mark_le lam0 hlam0' b B i q hiB hmi
        linarith
      exact ⟨fun h => hcopq.dvd_of_dvd_mul_right h, fun h => Dvd.dvd.mul_right h q⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨haJ, hae⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, haΩ, _⟩ := AJ_spec lam0 b k B J hJ a haJ
    obtain ⟨c, rfl⟩ := hae
    have hc0 : c ≠ 0 := by rintro rfl; simp at he
    have hdiv1 : a * c * q / a = c * q := by
      rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)
    have hdiv2 : a * c / a = c := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)
    rw [hdiv1, hdiv2]
    have hcq : ∀ p ∈ c.primeFactors, p ≤ q := by
      intro p hp
      apply heq p
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hp) a, he⟩
    have hPp := Pplus_mul_prime' hc0 hq hcq
    unfold cLam
    rw [hPp, ite_eq_left_of_eq_true _ _ (eq_true hqx), Nat.mul_div_cancel _ hq.pos]
    unfold cStar
    have hΩc : ArithmeticFunction.cardFactors c + k = r := by
      rw [← hΩ, ArithmeticFunction.cardFactors_mul ha0 hc0, haΩ]; ring
    have hcopc : Nat.Coprime c (Int.natAbs b) :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_left c a) hcop
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hΩc, hcopc⟩)]
    cases flat
    · simp
    · have hsqc : Squarefree c := (hsq rfl).of_mul_right
      simp [hsqc]
  unfold Wfun
  rw [Finset.sum_congr rfl hinner]
  exact sum_PhiU lam0 b B e k htyp

/-! ## Cofactor, counting, and analytic helpers for `TailU` -/

lemma Pplus_spec (n : ℕ) (hn : 2 ≤ n) :
    Pplus n ∈ n.primeFactors ∧ ∀ p ∈ n.primeFactors, p ≤ Pplus n := by
  have hne : n.primeFactors.Nonempty := by rw [Nat.nonempty_primeFactors]; omega
  unfold Pplus
  simp only [hne, ↓reduceDIte]
  exact ⟨Finset.max'_mem _ _, fun p hp => Finset.le_max' _ p hp⟩

lemma cofactor_facts (n : ℕ) (hn : 2 ≤ n) :
    let q := Pplus n
    let e := n / q
    q.Prime ∧ e * q = n ∧ 1 ≤ e ∧ e.primeFactors.sup id ≤ q ∧
      ArithmeticFunction.cardFactors e + 1 = ArithmeticFunction.cardFactors n := by
  intro q e
  obtain ⟨hq, hmax⟩ := Pplus_spec n hn
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have heq : e * q = n := Nat.div_mul_cancel hqd
  have he0 : e ≠ 0 := by intro h0; rw [h0, zero_mul] at heq; omega
  refine ⟨hqp, heq, Nat.one_le_iff_ne_zero.mpr he0, ?_, ?_⟩
  · apply Finset.sup_le
    intro p hp
    have hpn : p ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, Dvd.dvd.trans hp.2.1 ⟨q, heq.symm⟩, by omega⟩
    exact hmax p hpn
  · rw [← heq, ArithmeticFunction.cardFactors_mul he0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp]

lemma pair_spec {flat : Bool} {b : ℤ} {j x p : ℕ} (hp : p ∈ Pset flat b j x) (hj : 2 ≤ j) :
    p ≤ x ∧ p.Prime ∧ 1 ≤ cofE b p ∧ (Pplus (shiftNat b p)).Prime ∧
      cofE b p * Pplus (shiftNat b p) = shiftNat b p ∧
      (∀ l ∈ (cofE b p).primeFactors, l ≤ Pplus (shiftNat b p)) ∧
      ArithmeticFunction.cardFactors (cofE b p) = j - 1 ∧
      (flat = true → Squarefree (shiftNat b p)) := by
  obtain ⟨hpx, hpp, hΩ, hsq⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpx
  set n := shiftNat b p with hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    · rw [h1, ArithmeticFunction.cardFactors_one] at hΩ; omega
  obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts n hn2
  refine ⟨by omega, hpp, he1, hqp, heq, ?_, by unfold cofE; rw [← hn]; omega, hsq⟩
  intro l hl
  exact le_trans (Finset.le_sup (f := id) hl) hsup

lemma cofE_dvd (b : ℤ) (p : ℕ) : cofE b p ∣ shiftNat b p := by
  unfold cofE
  by_cases hn : 2 ≤ shiftNat b p
  · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (Pplus_spec (shiftNat b p) hn).1)
  · have hP : Pplus (shiftNat b p) = 1 := by
      have hne : ¬ (shiftNat b p).primeFactors.Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty, Nat.primeFactors_eq_empty]; omega
      unfold Pplus
      simp only [hne, ↓reduceDIte]
    rw [hP, Nat.div_one]

/-- (2a): `¬ Coprime (cofE b p) |b|` forces `p ∣ |b|`, hence `p ≤ |b|`. -/
lemma count_ncop_shift (S : Finset ℕ) (b : ℤ) (hb : b ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ Int.natAbs b < p) :
    (((S.filter (fun p => ¬ Nat.Coprime (cofE b p) (Int.natAbs b))).card : ℕ) : ℝ) = 0 := by
  have hemp : S.filter (fun p => ¬ Nat.Coprime (cofE b p) (Int.natAbs b)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpp, hpgt⟩ := hS p hp.1
    rw [Nat.Prime.not_coprime_iff_dvd] at hp
    obtain ⟨l, hl, hle, hlb⟩ := hp.2
    have hln : l ∣ shiftNat b p := Dvd.dvd.trans hle (cofE_dvd b p)
    have hlnZ : (l : ℤ) ∣ ((shiftNat b p : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hln
    rw [(shiftNat_eq_of_gt hpgt).2.1] at hlnZ
    have hlbZ : (l : ℤ) ∣ b := Int.natCast_dvd.mpr hlb
    have hlpZ : (l : ℤ) ∣ (p : ℤ) := by
      have := dvd_add hlnZ hlbZ
      simpa using this
    have hlp : l ∣ p := Int.natCast_dvd_natCast.mp hlpZ
    have hpeq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).mp hlp
    subst hpeq
    have hle_b : l ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hlb
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- (2a'): `¬ Even (b * cofE b p)` forces `p = 2`. -/
lemma count_odd_shift (S : Finset ℕ) (b : ℤ) (j : ℕ) (hj : 3 ≤ j ∨ Even b)
    (hS : ∀ p ∈ S, p.Prime ∧ Int.natAbs b < p ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j)
    (hj2 : 2 ≤ j) :
    (((S.filter (fun p => ¬ Even (b * (cofE b p : ℤ)))).card : ℕ) : ℝ) ≤ 1 := by
  have hsub : S.filter (fun p => ¬ Even (b * (cofE b p : ℤ))) ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpp, hpgt, hΩ⟩ := hS p hp.1
    rw [Finset.mem_singleton]
    by_contra hp2
    have hodd : ¬ Even b ∧ ¬ Even (cofE b p) := by
      have hne := hp.2
      rw [Int.even_mul] at hne
      refine ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr ?_)⟩
      rw [even_iff_two_dvd] at h ⊢
      exact Int.natCast_dvd_natCast.mpr h
    have hj3 : 3 ≤ j := by rcases hj with h | h; exact h; exact absurd h hodd.1
    have hn2 : 2 ≤ shiftNat b p := by
      by_contra h
      have : shiftNat b p = 0 ∨ shiftNat b p = 1 := by omega
      rcases this with h0 | h0 <;> rw [h0] at hΩ <;> simp at hΩ <;> omega
    obtain ⟨hqp, heq, he1, hsup, hΩe⟩ := cofactor_facts (shiftNat b p) hn2
    have hpodd : Odd (p : ℤ) := by exact_mod_cast hpp.odd_of_ne_two hp2
    have hbodd : Odd b := Int.not_even_iff_odd.mp hodd.1
    have hnevenZ : Even ((shiftNat b p : ℕ) : ℤ) := by
      rw [(shiftNat_eq_of_gt hpgt).2.1]
      exact hpodd.sub_odd hbodd
    have hneven : Even (shiftNat b p) := by
      rw [even_iff_two_dvd] at hnevenZ ⊢
      exact Int.natCast_dvd_natCast.mp hnevenZ
    have h2q : 2 ∣ Pplus (shiftNat b p) := by
      have h2n : 2 ∣ cofE b p * Pplus (shiftNat b p) := by
        rw [cofE, heq]; exact even_iff_two_dvd.mp hneven
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2n with h | h
      · exact absurd (even_iff_two_dvd.mpr h) hodd.2
      · exact h
    have hq2 : Pplus (shiftNat b p) = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q).symm
    have he1' : cofE b p = 1 := by
      by_contra hne
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (show cofE b p ≠ 1 from hne)
      have hrle : r ≤ 2 := by
        have : r ∈ (cofE b p).primeFactors := by
          rw [Nat.mem_primeFactors]; exact ⟨hr, hrd, by unfold cofE; omega⟩
        exact le_trans (Finset.le_sup (f := id) this) (hsup.trans (le_of_eq hq2))
      have hr2 : r = 2 := le_antisymm hrle hr.two_le
      subst hr2
      exact hodd.2 (even_iff_two_dvd.mpr hrd)
    have hsn2 : shiftNat b p = 2 := by
      rw [← heq]; change cofE b p * Pplus (shiftNat b p) = 2; rw [he1', hq2]
    rw [hsn2, ArithmeticFunction.cardFactors_apply_prime Nat.prime_two] at hΩ
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  exact_mod_cast this

/-- (2b): flawed shifted integers. -/
lemma count_flawed_shift (S : Finset ℕ) (b : ℤ) (x : ℕ) (lam0 : ℝ)
    (hY : 1 ≤ Nat.floor (Real.exp lam0))
    (hS : ∀ p ∈ S, p ≤ x ∧ Int.natAbs b < p) :
    (((S.filter (fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p)).card : ℕ) : ℝ)
      ≤ ((x + Int.natAbs b : ℕ) : ℝ) / (Nat.floor (Real.exp lam0) : ℝ) := by
  refine le_trans ?_ (bad_count (x + Int.natAbs b) _ hY)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (shiftNat b) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨hpx, hpgt⟩ := hS p hp'.1
    obtain ⟨_, _, hsn1, hsnle⟩ := shiftNat_eq_of_gt hpgt
    obtain ⟨l, hl, hlY, hld⟩ := hp'.2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    exact ⟨by omega, by omega, l, hl, (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
  · intro p hp q hq hpq
    exact shiftNat_injOn b (hS p (Finset.mem_filter.mp hp).1).2 (hS q (Finset.mem_filter.mp hq).1).2 hpq

lemma poly_exp (t : ℝ) (ht : 0 ≤ t) :
    (2 + t / 2) ^ 2 * Real.exp (-(t / 2)) ≤ 72 * Real.exp (-(t / 3)) := by
  have h1 : 1 + t / 6 + (t / 6) ^ 2 / 2 ≤ Real.exp (t / 6) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 6 by positivity)
    linarith
  have h2 : (2 + t / 2) ^ 2 ≤ 72 * Real.exp (t / 6) := by nlinarith
  have h3 : Real.exp (-(t / 3)) = Real.exp (t / 6) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  have := Real.exp_pos (-(t / 2))
  nlinarith

lemma Mx_le_Mr (x : ℝ) (hx : 1 ≤ x) (r : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) (S : ℕ → Prop)
    (V : Finset ℕ) (hSV : ∀ d, 1 ≤ d → S d → ∀ p ∈ V, ¬ p ∣ d) :
    (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then w d / (d : ℝ) else 0) ≤
      ∑ d ∈ (Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1)).filter
          (fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0 := by
  set P : ℕ → Prop := fun e : ℕ => (∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x) ∧ ∀ p ∈ V, ¬ (p ∣ e)
  have hf2 : ∀ d, 0 ≤ (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) := by
    intro d
    split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg _)
  calc (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        then w d / (d : ℝ) else 0)
      ≤ ∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
          if P d then (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0)
          else 0 := by
        refine Finset.sum_le_sum fun d _ => ?_
        by_cases hc : 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        · have hPd : P d := ⟨hc.2.2.2, hSV d hc.1 hc.2.1⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hPd),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, hc.2.2.1⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg _)
    _ = ∑ d ∈ (Finset.range (Nat.floor (x ^ (r : ℝ)) + 1)).filter P,
          (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) := by
        rw [Finset.sum_filter]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hf2 d)
        apply Finset.filter_subset_filter
        intro d hd
        rw [Finset.mem_range] at hd ⊢
        have hle : Nat.floor (x ^ (r : ℝ)) ≤ Nat.floor ((3 * x) ^ (r : ℝ)) :=
          Nat.floor_le_floor (Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _))
        omega

lemma Mx_le_D (x : ℝ) (hx : 1 ≤ x) (r : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    (∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
        if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x)
        then w d / (d : ℝ) else 0) ≤
      ∑ d ∈ (Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1)).filter
          (fun e : ℕ => ∀ p ∈ e.primeFactors, ((p : ℕ) : ℝ) ≤ x),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0 := by
  rw [Finset.sum_filter]
  have hsub : Finset.range (Nat.floor (x ^ (r : ℝ)) + 1) ⊆
      Finset.range (Nat.floor ((3 * x) ^ (r : ℝ)) + 1) := by
    apply Finset.range_subset_range.mpr
    apply Nat.add_le_add_right
    exact Nat.floor_le_floor (Real.rpow_le_rpow (by linarith) (by linarith) (Nat.cast_nonneg _))
  have hnn : ∀ d : ℕ, 0 ≤ (if (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x) then
      (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) else 0) := by
    intro d; split_ifs <;> first | exact le_rfl | exact div_nonneg (hw d) (Nat.cast_nonneg d)
  calc _ ≤ ∑ d ∈ Finset.range (Nat.floor (x ^ (r : ℝ)) + 1),
          (if (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x) then
            (if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = r then w d / (d : ℝ) else 0) else 0) := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hc : 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, ((p : ℕ) : ℝ) ≤ x)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc.2.2.2),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, hc.2.2.1⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact hnn d
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnn d)

lemma oterm (R A c : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) + 2 →
      2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) ≤ c * (x : ℝ) * Real.log (x : ℝ) ^ (-A) := by
  set C0 : ℝ := (R + 2) * (2 * R + 4 + A + |Real.log (c / 2)|) + 1 with hC0
  have hC0pos : 0 < C0 := by positivity
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < 1 / C0 by positivity)
  obtain ⟨Lth, hLth⟩ := Filter.eventually_atTop.mp (hlo.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨⌈Real.exp (max Lth (Real.exp 1))⌉₊, fun x hx j hj1 hjR => ?_⟩
  have hxge : Real.exp (max Lth (Real.exp 1)) ≤ (x : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hx)
  have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hxge
  set L := Real.log (x : ℝ) with hL
  have hLge : max Lth (Real.exp 1) ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hxge; rwa [Real.log_exp] at this
  obtain ⟨hLo, hLe⟩ := hLth L (le_trans (le_max_left _ _) hLge)
  have hLe1 : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLge
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLe1
  set L2 := Real.log L with hL2
  have hL21 : 1 ≤ L2 := by rw [hL2, Real.le_log_iff_exp_le hLpos]; exact hLe1
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hLpos.le] at hLo
  have hkey : C0 * L2 ^ 2 ≤ L := by
    have := mul_le_mul_of_nonneg_left hLo hC0pos.le
    have he : C0 * (1 / C0 * L) = L := by field_simp
    linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hJ : (j : ℝ) ≤ (R + 2) * L2 := by nlinarith
  have hlog2j : Real.log (2 * (j : ℝ)) ≤ 2 * (j : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * j by positivity); linarith
  have hexpo : Real.log (2 * (j : ℝ)) + A * L2 - Real.log (c / 2) ≤ L / (j : ℝ) := by
    rw [le_div_iff₀ hj0]
    have h1 : Real.log (2 * (j : ℝ)) + A * L2 - Real.log (c / 2) ≤
        (2 * R + 4 + A + |Real.log (c / 2)|) * L2 := by
      have hab1 := neg_abs_le (Real.log (c / 2))
      have hab2 : 0 ≤ |Real.log (c / 2)| := abs_nonneg _
      nlinarith
    rcases le_or_gt 0 (Real.log (2 * (j : ℝ)) + A * L2 - Real.log (c / 2)) with h2 | h2
    · calc (Real.log (2 * (j : ℝ)) + A * L2 - Real.log (c / 2)) * (j : ℝ)
          ≤ ((2 * R + 4 + A + |Real.log (c / 2)|) * L2) * ((R + 2) * L2) :=
            mul_le_mul h1 hJ hj0.le (by positivity)
        _ ≤ C0 * L2 ^ 2 := by rw [hC0]; nlinarith
        _ ≤ L := hkey
    · nlinarith
  have hexp0 : 0 ≤ 1 - 1 / (j : ℝ) := by rw [sub_nonneg, div_le_one hj0]; exact hj1R
  have hexp1 : 1 - 1 / (j : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (j : ℝ) := by positivity
    linarith
  have h2pow : (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ)) ≤ 2 * (x : ℝ) ^ (1 - 1 / (j : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hxpos.le]
    have h2le : (2 : ℝ) ^ (1 - 1 / (j : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - 1 / (j : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hxpos.le _)
  have hrpow : (x : ℝ) ^ (1 - 1 / (j : ℝ)) = (x : ℝ) * Real.exp (-(L / (j : ℝ))) := by
    rw [Real.rpow_def_of_pos hxpos, ← hL, show L * (1 - 1 / (j : ℝ)) = L + (-(L / (j : ℝ))) by ring,
      Real.exp_add, Real.exp_log hxpos]
  have hLA : L ^ (-A) = Real.exp (-(A * L2)) := by
    rw [Real.rpow_def_of_pos hLpos, ← hL2]; ring_nf
  have h2j : 2 * (j : ℝ) = Real.exp (Real.log (2 * (j : ℝ))) := (Real.exp_log (by positivity)).symm
  have hc2 : c / 2 = Real.exp (Real.log (c / 2)) := (Real.exp_log (by positivity)).symm
  have hmain : 2 * (j : ℝ) * Real.exp (-(L / (j : ℝ))) ≤ (c / 2) * Real.exp (-(A * L2)) := by
    rw [h2j, hc2, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 2 * (j : ℝ) * (2 * (x : ℝ)) ^ (1 - 1 / (j : ℝ))
      ≤ 2 * (j : ℝ) * (2 * (x : ℝ) ^ (1 - 1 / (j : ℝ))) :=
        mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = 2 * (2 * (j : ℝ) * Real.exp (-(L / (j : ℝ)))) * (x : ℝ) := by rw [hrpow]; ring
    _ ≤ 2 * ((c / 2) * Real.exp (-(A * L2))) * (x : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain (by norm_num)) hxpos.le
    _ = c * (x : ℝ) * L ^ (-A) := by rw [hLA]; ring

end

end Tail

end KcSatheShift
