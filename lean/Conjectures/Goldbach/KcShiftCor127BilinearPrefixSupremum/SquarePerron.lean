import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.AssembleSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
import Conjectures.Goldbach.KcShiftLem126FirstCoefficientRegularV2
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Cauchy--Schwarz, Theorem 2.3 assembly, and Perron transfer for Corollary 12.7

Exports:
* `KcShiftCor127.square127 : Square127Stmt`
* `KcShiftCor127.thm23_127_assemble : Square127Stmt → Prop33_127Stmt → Prop34_127Stmt → Thm23_127Stmt`
* `KcShiftCor127.cor127Sigma_of_thm23 : Thm23_127Stmt → Cor127SigmaStmt`
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShiftCor127

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftReg

/-! ## Part 1: Section 3.1 Cauchy--Schwarz (`square127`) -/

section Square127

private def SY127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ) : ℂ :=
  ∑ a ∈ AYR x N k lam Y, ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a *
    ∑ m ∈ I₁, ∑ n ∈ I₂, if ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)
      then α m * β n else 0

private lemma VmassR_nonneg (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ VmassR x N k lam :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma AYR_subset_AY {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (hY : 1 ≤ Y) :
    AYR x N k lam Y ⊆ AY x N k lam Y := by
  classical
  intro a ha
  unfold AYR at ha; unfold AY; rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp ha.1).1
  exact ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) ha1).mp ha.2).1

private lemma SY127_empty (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ)
    (hne : ¬ (AYR x N k lam Y).Nonempty) : SY127 x N k lam η h I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [SY127, hne]

private lemma inner_eq127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J U Qm : ℕ) (hU1 : 1 ≤ U)
    (hUQ : U ≤ Qm) (g : ℕ → ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ a, a ∈ S ↔ (InAR x N k lam a ∧ a ∣ U))
    (hA : ∀ a, InAR x N k lam a → a ∣ U → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ S, g a (U / a) := by
  classical
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ S, (if a ∣ U then g a (U / a) else 0) *
        ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j; rw [Finset.sum_comm]
    have hq : ∀ a, ∑ q ∈ Finset.Icc 1 Qm,
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if a ∣ U then g a (U / a) else 0) *
          ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a
      rw [sum_q_ite' Qm U a hU1 hUQ (fun q => g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ))]
      split_ifs <;> simp
    simp only [hq]
    set G := fun a : ℕ => (if a ∣ U then g a (U / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hG
    have hl : ∑ a ∈ AYR x N k lam (2 ^ j), G a = ∑ a ∈ AYR x N k lam (2 ^ j) ∩ S, G a := by
      symm; refine Finset.sum_subset Finset.inter_subset_left (fun a ha hna => ?_)
      have hndvd : ¬ a ∣ U := fun hd => hna (Finset.mem_inter.mpr ⟨ha, (hS a).mpr ⟨(Finset.mem_filter.mp ha).2, hd⟩⟩)
      simp [hG, hndvd]
    have hr : ∑ a ∈ S, G a = ∑ a ∈ AYR x N k lam (2 ^ j) ∩ S, G a := by
      symm; refine Finset.sum_subset Finset.inter_subset_right (fun a ha hna => ?_)
      have hInA : InAR x N k lam a := ((hS a).mp ha).1
      have hnot : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun h =>
        hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩, ha⟩)
      have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
        apply isBump_bump0.2.1
        have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rcases not_and_or.mp hnot with h | h
        · left; rw [div_le_one hY]; exact_mod_cast (Nat.lt_of_not_le h).le
        · right; rw [le_div_iff₀ hY]; push_cast; exact_mod_cast (Nat.lt_of_not_le h).le
      simp only [hG]; rw [hb, Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
  simp only [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [← Finset.mul_sum]
  have hm := (hS a).mp ha; have hb := hA a hm.1 hm.2
  have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
  have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
  rw [this, mul_one, ite_eq_left hm.2]

open Classical in
private lemma GhR_eq (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) (hu : 0 < u) :
    GhR x N k lam h c u = (1 / (VmassR x N k lam : ℂ)) *
      ∑ a ∈ (AsetR x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a) := by
  unfold GhR; rw [ite_eq_left hu]

open Classical in
private lemma sq_decomp127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (J : ℕ)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ))
    (hA : ∀ a, InAR x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N) =
      (1 / (VmassR x N k lam : ℂ)) * ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY127 x N k lam bump0 h I₁ I₂ α β (2 ^ j) q := by
  set Qm := Nat.floor (5 * x)
  set U : ℕ → ℕ → ℕ := fun m n => ((((m * n : ℕ) : ℤ) - N).toNat)
  have hU : ∀ m ∈ I₁, ∀ n ∈ I₂, ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N ∧ 1 ≤ U m n ∧ U m n ≤ Qm := by
    intro m hm n hn; obtain ⟨h1, h2⟩ := hmn m hm n hn
    have he : ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (by omega)
    refine ⟨he, ?_, ?_⟩
    · have : (1 : ℤ) ≤ ((U m n : ℕ) : ℤ) := by rw [he]; exact h1
      exact_mod_cast this
    · have : ((U m n : ℕ) : ℤ) ≤ ((Qm : ℕ) : ℤ) := by rw [he]; exact h2
      exact_mod_cast this
  have hcond : ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a q : ℕ, (((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ↔ U m n = a * q) := by
    intro m hm n hn a q; rw [← (hU m hm n hn).1]
    exact ⟨fun h => by exact_mod_cast h, fun h => by rw [h]; push_cast; ring⟩
  set F := fun (j q a m n : ℕ) =>
    (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * SY127 x N k lam bump0 h I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AYR x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q; simp only [SY127, Finset.mul_sum, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    by_cases hc : U m n = a * q
    · rw [ite_eq_left ((hcond m hm n hn a q).mpr hc), ite_eq_left hc]; ring
    · rw [ite_eq_right (fun h' => hc ((hcond m hm n hn a q).mp h')), ite_eq_right hc]; ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j), F j q a m n := fun j => by
    have : ∀ q, ∑ a ∈ AYR x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AYR x N k lam (2 ^ j), F j q a m n := fun q => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [this]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [e2]; rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨_, hU1, hUQ⟩ := hU m hm n hn
  have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by have := (hmn m hm n hn).1; omega
  have hAset : ∀ a, a ∈ (AsetR x N k lam).filter (fun a => a ∣ U m n) ↔ (InAR x N k lam a ∧ a ∣ U m n) := by
    intro a; simp only [AsetR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h => ⟨h.1.2, h.2⟩, fun ⟨hA', hd⟩ => ?_⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hd (by omega)
    have hale : a ≤ U m n := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨⟨ha1, by omega⟩, hA'⟩, hd⟩
  have hin := inner_eq127 x N k lam J (U m n) Qm hU1 hUQ (fun a q => h a * c q)
    ((AsetR x N k lam).filter (fun a => a ∣ U m n)) hAset
    (fun a hA' hd => hA a hA' (le_trans (Nat.le_of_dvd (by omega) hd) hUQ))
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j), F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
        (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
        (α m * β n) := by simp only [Finset.sum_mul, hF]
  rw [e3, hin, GhR_eq x N k lam h c _ hpos]; ring

private lemma cauchy_scale127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (a₁ b₁ c₂ d₂ M₁ M₂ : ℕ) (ς : ℝ)
    (hI₁ : (Finset.Ioc a₁ b₁).Nonempty) (hI₂ : (Finset.Ioc c₂ d₂).Nonempty)
    (ha : M₁ ≤ a₁) (hb : b₁ ≤ 2 * M₁) (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hN : N.natAbs ≤ M₁ * M₂) (Y : ℕ) (hY : 1 ≤ Y)
    (hcQ : ∑ q ∈ Finset.Icc 1 ((5 * M₁ * M₂) / Y), ‖c q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) *
        QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y := by
  classical
  set I₁ := Finset.Ioc a₁ b₁; set I₂ := Finset.Ioc c₂ d₂; set Qm := Nat.floor (5 * x)
  set Q₀ := Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1
  set S := fun q => SY127 x N k lam bump0 h I₁ I₂ α β Y q with hSdef
  set T := (Finset.Icc 1 Qm).filter (fun q => q * Y ≤ 5 * M₁ * M₂ ∧ q ≤ Q₀) with hTdef
  have hsup_ge : M₁ * M₂ ≤ I₁.sup id * I₂.sup id := by
    obtain ⟨m₀, hm₀⟩ := hI₁; obtain ⟨n₀, hn₀⟩ := hI₂
    exact Nat.mul_le_mul (le_trans ha (le_trans (Finset.mem_Ioc.mp hm₀).1.le (Finset.le_sup (f := id) hm₀)))
      (le_trans hc (le_trans (Finset.mem_Ioc.mp hn₀).1.le (Finset.le_sup (f := id) hn₀)))
  have hvan : ∀ q, ¬ (q * Y ≤ 5 * M₁ * M₂ ∧ q ≤ Q₀) → S q = 0 := by
    intro q hq; simp only [hSdef, SY127]
    refine Finset.sum_eq_zero fun a ha => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm =>
      Finset.sum_eq_zero fun n hn => ?_)
    split_ifs with heq
    · exfalso; apply hq
      have haY : Y ≤ a := by simp only [AYR, Finset.mem_filter, Finset.mem_Icc] at ha; exact ha.1.1
      have hmn : m * n ≤ 4 * (M₁ * M₂) :=
        (Nat.mul_le_mul (le_trans (Finset.mem_Ioc.mp hm).2 hb) (le_trans (Finset.mem_Ioc.mp hn).2 hd)).trans_eq (by ring)
      have h1 : ((a * q : ℕ) : ℤ) ≤ ((5 * M₁ * M₂ : ℕ) : ℤ) := by
        push_cast at heq ⊢
        have hmn' : ((m * n : ℕ) : ℤ) ≤ 4 * ((M₁ : ℤ) * (M₂ : ℤ)) := by exact_mod_cast hmn
        have hN' : ((N.natAbs : ℕ) : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hN
        have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
        push_cast at hmn'; nlinarith
      have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
      have hqY1 : q * Y ≤ 5 * M₁ * M₂ := le_trans h2 (by exact_mod_cast h1)
      have hmns : m * n ≤ I₁.sup id * I₂.sup id :=
        Nat.mul_le_mul (Finset.le_sup (f := id) hm) (Finset.le_sup (f := id) hn)
      have h3 : ((a * q : ℕ) : ℤ) ≤ ((5 * (I₁.sup id * I₂.sup id) : ℕ) : ℤ) := by
        push_cast at heq ⊢
        have hmns' : (m : ℤ) * (n : ℤ) ≤ ((I₁.sup id : ℕ) : ℤ) * ((I₂.sup id : ℕ) : ℤ) := by exact_mod_cast hmns
        have hN' : |N| ≤ ((I₁.sup id : ℕ) : ℤ) * ((I₂.sup id : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast le_trans hN hsup_ge
        have hS0 : (0 : ℤ) ≤ ((I₁.sup id : ℕ) : ℤ) * ((I₂.sup id : ℕ) : ℤ) := by positivity
        linarith [neg_le_abs N]
      have hqY2 : q * Y ≤ 5 * (I₁.sup id * I₂.sup id) := le_trans h2 (by exact_mod_cast h3)
      have hqY2R : (q : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hY : (0 : ℝ) < (Y : ℝ))]; exact_mod_cast hqY2
      have hfl : q ≤ Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) := Nat.le_floor hqY2R
      exact ⟨hqY1, by omega⟩
    · rfl
  have hsplit : ∑ q ∈ Finset.Icc 1 Qm, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h; · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QYR x N k lam bump0 h I₁ I₂ α β Y = ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 := rfl
  have hTsub1 : T ⊆ Finset.Icc 1 Q₀ := fun q hq => by
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq; exact Finset.mem_Icc.mpr ⟨hq.1.1, hq.2.2⟩
  have hTsub2 : T ⊆ Finset.Icc 1 ((5 * M₁ * M₂) / Y) := fun q hq => by
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Finset.mem_Icc.mpr ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2.1⟩
  have hcT : ∑ q ∈ T, ‖c q‖ ^ 2 ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTsub2 (fun _ _ _ => by positivity)) hcQ
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => by rw [norm_mul])
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub1 (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖c q‖ * ‖S q‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ T, ‖c q‖ ^ 2) * ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)
    _ ≤ (ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) * ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 :=
        mul_le_mul hcT hsub (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma scale_bd_127 {x θ₂ B₀ K ς : ℝ} {N : ℤ} {k M₁ M₂ a₁ b₁ c₂ d₂ j : ℕ}
    {lam : ℕ → ℝ} {h c α β : ℕ → ℂ}
    (hxpos : 0 < x) (hL1 : 1 < Real.log x) (hB : 0 < B₀)
    (hLk : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x / 10)
    (hF : Family x k lam B₀ θ₂) (hX1 : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ))
    (hI₁ : (Finset.Ioc a₁ b₁).Nonempty) (hI₂ : (Finset.Ioc c₂ d₂).Nonempty)
    (haM : M₁ ≤ a₁) (hbM : b₁ ≤ 2 * M₁) (hcM : M₂ ≤ c₂) (hdM : d₂ ≤ 2 * M₂)
    (hXN : N.natAbs ≤ M₁ * M₂) (hK : 0 ≤ K) (hς : 0 ≤ ς)
    (hcς : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q)
    (hQ : (AYR x N k lam (2 ^ j)).Nonempty →
      QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      if (AYR x N k lam (2 ^ j)).Nonempty then
        Real.sqrt 5 * Real.sqrt K * VmassR x N k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς
      else 0 := by
  classical
  set V := VmassR x N k lam; set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hV0 : 0 ≤ V := VmassR_nonneg x N k lam
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  split_ifs with hne
  · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      obtain ⟨a', ha'⟩ := hne
      have ha'A : a' ∈ AY x N k lam (2 ^ j) := AYR_subset_AY hF hB hL1 hY1 ha'
      have h1 := AY_le_exp hF hB hL1 ha'A
      have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (AY_facts hF hB hL1 ha'A).1.1
      have h4 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ))]
      have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hYle (by positivity)
      have hMM : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
      push_cast at this ⊢
      have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
      linarith
    have hcQ := hcς _ hQge; rw [Nat.floor_div_eq_div] at hcQ
    have hCs := cauchy_scale127 x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ ς hI₁ hI₂ haM hbM hcM hdM hXN (2 ^ j) hY1 hcQ
    have hQj' : QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by push_cast; exact hQ hne
    have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ^ 2 ≤ Bd ^ 2 := by
      refine le_trans hCs ?_
      calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
            QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j)
          ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hQj' (by positivity)
        _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by rw [hX]; push_cast; field_simp
        _ = Bd ^ 2 := by rw [hBd]; simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
  · simp [fun q => SY127_empty x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q hne]

/-- Section 3.1 Cauchy--Schwarz with density `ς` for Corollary 12.7. -/
theorem square127 : Square127Stmt := by
  classical
  intro θ₂ ζ δ ε₁ C ζβ B₀ k hθ₂0 hθ₂h hθ₂ζ _hζ1 hδ0 _hδ1 hε10 _hε1δ _hC _hζβ hB₀ hk
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large_127 hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨_, hL30, _, hLk, _, _, _⟩ := hx₀ x hx
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  intro N _ hN35 lam M₁ M₂ a₁ b₁ c₂ d₂ α βc hdata h _ c _ ς hς hcς K hK hQ
  obtain ⟨hF, _, _, hX1, hX2, haM, _hab, hbM, hcM, _hcd, hdM, _⟩ := hdata
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hS0 : 0 ≤ Sbound k lam := by
    unfold Sbound
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi => by
      have hi' := Finset.mem_Icc.mp hi
      exact le_trans (lam_one_pos hF hB hL1).le (lam_one_le hF hB hL1 i hi'.1 hi'.2)
    have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg hsum0 (Real.log_pos (by norm_num)).le
    linarith
  by_cases hne12 : (Finset.Ioc a₁ b₁).Nonempty ∧ (Finset.Ioc c₂ d₂).Nonempty
  swap
  · rcases not_and_or.mp hne12 with he | he
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by positivity) hς
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [Finset.sum_empty, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (by positivity) hς
  obtain ⟨hI₁, hI₂⟩ := hne12
  have hXNr : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have hx320 : (2 : ℝ) ≤ x ^ (3 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (3 / 20 : ℝ)); linarith
    have hx35 : (1 : ℝ) ≤ x ^ (3 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hmul : 2 * x ^ (3 / 5 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      calc 2 * x ^ (3 / 5 : ℝ) ≤ x ^ (3 / 20 : ℝ) * x ^ (3 / 5 : ℝ) := mul_le_mul_of_nonneg_right hx320 (by positivity)
        _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    linarith
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by exact_mod_cast hXNr
  have h5xn : 5 * M₁ * M₂ ≤ Nat.floor (5 * x) := Nat.le_floor (by push_cast; linarith)
  set J := Nat.floor (5 * x)
  have hmn : ∀ m ∈ Finset.Ioc a₁ b₁, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm; obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega); nlinarith
    have hup : m * n ≤ 4 * (M₁ * M₂) :=
      (Nat.mul_le_mul (le_trans hm2 hbM) (le_trans hn2 hdM)).trans_eq (by ring)
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (M₁ * M₂) : ℕ) : ℤ) := by exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have h5z : ((5 * M₁ * M₂ : ℕ) : ℤ) ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by exact_mod_cast h5xn
    push_cast at hlowz hupz hXz h5z ⊢
    constructor <;> linarith [neg_abs_le N, le_abs_self N]
  have hA : ∀ a, InAR x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := fun a hA' haJ => by
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2; have hcard := hA'.2.1; interval_cases a <;> simp at hcard <;> omega
  rw [sq_decomp127 x N k lam h c α βc _ _ J hmn hA]
  set V := VmassR x N k lam; have hV0 : 0 ≤ V := VmassR_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      if (AYR x N k lam (2 ^ j)).Nonempty then Bd else 0 := fun j _ =>
    scale_bd_127 hxpos hL1 hB hLk hF hX1 hI₁ hI₂ haM hbM hcM hdM (by omega) hK hς hcς (hQ j)
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℕ) : ℝ) ≤ Sbound k lam := by
    have hsub : (Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty) ⊆
        (Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty) := fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨a', ha'⟩ := hj.2
      exact ⟨hj.1, ⟨a', AYR_subset_AY hF hB hL1 Nat.one_le_two_pow ha'⟩⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_scales (N := N) hF hB hL1 hk J)
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY127 x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) * ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς := by rw [hX]; ring

end Square127

/-! ## Part 2: Theorem 2.3 assembly (`thm23_127_assemble`) -/

/-- Corollary 12.7 Theorem 2.3 assembled from Cauchy--Schwarz, major arcs, and minor arcs. -/
theorem thm23_127_assemble (hsq : Square127Stmt) (hmaj : Prop33_127Stmt) (hmin : Prop34_127Stmt) :
    Thm23_127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar
  have hPar' := hPar
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, hζ1, _, _, _, _, hδ0, hδ1, hC, _, hε10, hε1δ, hζβ, _, hk, _⟩ := hPar'
  have hB36 := (paramHyp127_facts hPar).2.2.2.2.2.2.2.2.1
  have hB₀ : 2 ≤ B0127 C E ζ ζβ ι ϱ ε₁ k := by linarith
  obtain ⟨x₁, hx₁, hS⟩ := hsq θ₂ ζ δ ε₁ C ζβ (B0127 C E ζ ζβ ι ϱ ε₁ k) k
    hθ₂0 hθ₂h hθ₂ζ hζ1 hδ0 hδ1 hε10 hε1δ hC hζβ hB₀ hk
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh c hc ς hς hcς
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hQ : ∀ j : ℕ, (AYR x N k lam (2 ^ j)).Nonempty →
      QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
        K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh (2 ^ j) hY1 hne
    set Q := QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    set Qm := QmajYR x N k lam bump0 cutoff0 (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      simpa using norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
    push_cast at e3 e4
    have : K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh c hc ς hς hcς K (by positivity) hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)), ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

/-! ## Part 3: Structure helpers & `71R` bridge for `cor127Sigma_of_thm23` -/

section Struct127

open Classical

private def prR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) (i : Fin k) : ℕ :=
  ∑ p ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i), p

private lemma markSetR_disjoint_adm {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (markSetR x N k lam i) (markSetR x N k lam j) := by
  rw [markSetR_eq_filter, markSetR_eq_filter]
  exact (KcShiftTII.F.markSet_disjoint (x := x) (N := N) h hij).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma filterR_eq_singleton {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) :
    a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) = {prR x N k lam a i} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (ha.2.2 i); rw [hy]; simp [prR, hy]

private lemma prR_mem_primeFactors {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) : prR x N k lam a i ∈ a.primeFactors := by
  have : prR x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) := by
    rw [filterR_eq_singleton ha i]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).1

private lemma prR_mem_markSetR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {a : ℕ}
    (ha : InAR x N k lam a) (i : Fin k) : prR x N k lam a i ∈ markSetR x N k lam i := by
  have : prR x N k lam a i ∈ a.primeFactors.filter (fun p => p ∈ markSetR x N k lam i) := by
    rw [filterR_eq_singleton ha i]; exact Finset.mem_singleton_self _
  exact (Finset.mem_filter.mp this).2

private lemma prR_injective {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InAR x N k lam a) : Function.Injective (prR x N k lam a) := by
  intro i j hij; by_contra hne
  have h1 := prR_mem_markSetR ha i; rw [hij] at h1
  exact Finset.disjoint_left.mp (markSetR_disjoint_adm (x := x) (N := N) h hne) h1 (prR_mem_markSetR ha j)

private lemma eq_prod_prR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) {a : ℕ}
    (ha : InAR x N k lam a) : a = ∏ i : Fin k, prR x N k lam a i := by
  have hpf : a.primeFactors = Finset.univ.image (prR x N k lam a) := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact prR_mem_primeFactors ha i
    · rw [ha.2.1, Finset.card_image_of_injective _ (prR_injective h ha), Finset.card_univ, Fintype.card_fin]
  have h1 := Nat.prod_primeFactors_of_squarefree ha.1
  rw [hpf, Finset.prod_image (fun i _ j _ hij => prR_injective h ha hij)] at h1
  exact h1.symm

private lemma sum_inv_le_VR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) (S : Finset ℕ)
    (hS : ∀ a ∈ S, InAR x N k lam a) : ∑ a ∈ S, (1 : ℝ) / (a : ℝ) ≤ VmassR x N k lam := by
  have e : ∀ a ∈ S, (1 : ℝ) / (a : ℝ) = ∏ i : Fin k, (1 : ℝ) / (prR x N k lam a i : ℝ) := fun a ha => by
    conv_lhs => rw [eq_prod_prR h (hS a ha)]
    push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl e]; unfold VmassR; rw [Finset.prod_univ_sum]
  have hinj : Set.InjOn (fun a => fun i : Fin k => prR x N k lam a i) (S : Set ℕ) := fun a ha b hb hab => by
    rw [eq_prod_prR h (hS a ha), eq_prod_prR h (hS b hb)]
    exact Finset.prod_congr rfl fun i _ => congrFun hab i
  rw [← Finset.sum_image (f := fun y : Fin k → ℕ => ∏ i : Fin k, (1 : ℝ) / (y i : ℝ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hy
  rw [Fintype.mem_piFinset]; exact fun i => prR_mem_markSetR (hS a haS) i

private lemma inv_VR_sum_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (VmassR x N k lam : ℂ))‖ * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1 := by
  rcases (AsetR x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.sum_empty, mul_zero]; exact zero_le_one
  have hmem : ∀ a' ∈ AsetR x N k lam, 1 ≤ a' ∧ InAR x N k lam a' := fun a' ha' =>
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1, (Finset.mem_filter.mp ha').2⟩
  have hS := sum_inv_le_VR h (AsetR x N k lam) (fun a' ha' => (hmem a' ha').2)
  have hpos : 0 < ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / (a' : ℝ) :=
    Finset.sum_pos (fun a' ha' => by
      have : (1 : ℝ) ≤ a' := by exact_mod_cast (hmem a' ha').1
      positivity) hA
  have hV : 0 < VmassR x N k lam := lt_of_lt_of_le hpos hS
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, one_div, inv_mul_le_iff₀ hV]
  linarith

private lemma inv_VR_card_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (VmassR x N k lam : ℂ))‖ * ((AsetR x N k lam).card : ℝ) ≤ Real.exp (4 * (k : ℝ) * lam k) := by
  rcases (AsetR x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hmem : ∀ a' ∈ AsetR x N k lam, 1 ≤ a' ∧ InAR x N k lam a' := fun a' ha' =>
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1, (Finset.mem_filter.mp ha').2⟩
  have hInA : ∀ a' ∈ AsetR x N k lam, InA x N k lam a' := fun a' ha' =>
    ((inAR_iff_inA_coprime (fun i j hij => KcShiftTII.F.markSet_disjoint (x := x) (N := N) h hij)
      (hmem a' ha').1).mp (hmem a' ha').2).1
  obtain ⟨a₀, ha₀⟩ := hA
  have hS := sum_inv_le_VR h {a₀} (fun a' ha' => by rw [Finset.mem_singleton] at ha'; rw [ha']; exact (hmem a₀ ha₀).2)
  rw [Finset.sum_singleton] at hS
  have ha₀1 : (1 : ℝ) ≤ a₀ := by exact_mod_cast (hmem a₀ ha₀).1
  have hV : 0 < VmassR x N k lam := lt_of_lt_of_le (by positivity) hS
  have hVinv : 1 / VmassR x N k lam ≤ a₀ := by rw [div_le_iff₀ hV]; rw [div_le_iff₀ (by linarith)] at hS; linarith
  have hE : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := le_exp_top h (hInA a₀ ha₀)
  have hcard : ((AsetR x N k lam).card : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
    have hsub : AsetR x N k lam ⊆ Finset.Icc 1 ⌊Real.exp (2 * (k : ℝ) * lam k)⌋₊ := fun a' ha' =>
      Finset.mem_Icc.mpr ⟨(hmem a' ha').1, Nat.le_floor (le_exp_top h (hInA a' ha'))⟩
    have h1 := Finset.card_le_card hsub; rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
  calc 1 / VmassR x N k lam * ((AsetR x N k lam).card : ℝ)
      ≤ Real.exp (2 * (k : ℝ) * lam k) * Real.exp (2 * (k : ℝ) * lam k) :=
        mul_le_mul (le_trans hVinv hE) hcard (by positivity) (by positivity)
    _ = Real.exp (4 * (k : ℝ) * lam k) := by rw [← Real.exp_add]; ring_nf

private lemma markSetR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (i : Fin k) :
    markSetR x N k lam i = markSet71R N k lam i := by
  have hik : lam ((i : ℕ) + 1) ≤ lam k := HA.lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) := Real.exp_le_exp.mpr (by linarith)
  ext ℓ; simp only [markSetR, markSet71R, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi, hnd⟩
    exact ⟨⟨h1, by exact_mod_cast le_trans (le_trans hhi hexp) (Nat.le_ceil _)⟩, hp, hlo, hhi, hnd⟩
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi, hnd⟩
    have : ℓ ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans (le_trans hhi hexp) h5)
    exact ⟨⟨h1, by omega⟩, hp, hlo, hhi, hnd⟩

private lemma VmassR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) : VmassR x N k lam = Vmass71R N k lam := by
  unfold VmassR Vmass71R; exact Finset.prod_congr rfl fun i _ => by rw [markSetR_eq_71R hF hB hL h5 i]

private lemma InAR_iff_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x) (a : ℕ) : InAR x N k lam a ↔ InA71R N k lam a := by
  have hfe : ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ markSetR x N k lam i)).card =
      (a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i)).card := fun i => by
    congr 1; ext ℓ; simp only [Finset.mem_filter, markSetR_eq_71R hF hB hL h5 i]
  unfold InAR InA71R
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => by rw [← hfe i]; exact h3 i⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => by rw [hfe i]; exact h3 i⟩⟩

private lemma AsetR_eq_71R {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : Family x k lam B θ₂) (hB : 0 < B) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (h5 : Real.exp (2 * lam k) ≤ 5 * x)
    (h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x) :
    AsetR x N k lam = Aset71R N k lam := by
  ext a; simp only [AsetR, Aset71R, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, hAR⟩
    have hA := ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) h1).mp hAR).1
    have hb := (InA_exp_bounds hF hB hL hk hA).2
    exact ⟨⟨h1, by exact_mod_cast le_trans hb (Nat.le_ceil _)⟩, (InAR_iff_71R (N := N) hF hB hL h5 a).mp hAR⟩
  · rintro ⟨⟨h1, _⟩, hA71⟩
    have hAR := (InAR_iff_71R (N := N) hF hB hL h5 a).mpr hA71
    have hA := ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) h1).mp hAR).1
    have hb := (InA_exp_bounds hF hB hL hk hA).2
    have : a ≤ Nat.floor (5 * x) := Nat.le_floor (le_trans hb h5')
    exact ⟨⟨h1, by omega⟩, hAR⟩

end Struct127

/-! ## Part 4: Perron transfer (`cor127Sigma_of_thm23`) -/

section Perron127

open Classical

private lemma cor127_t_bound
    {θ₂ ζ ι ϱ δ C E ε₁ ζβ C₀ x T ς : ℝ} {k M₁ M₂ a b : ℕ} {N : ℤ}
    {lam : ℕ → ℝ} {β c : ℕ → ℂ}
    (hL1 : 1 ≤ Real.log x) (hC : 0 < C) (hTx3 : T ≤ x ^ 3)
    (hfam : Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂)
    (hM₁lo : x ^ δ ≤ (M₁ : ℝ)) (hM₂lo : max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ))
    (hX1 : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)) (hX2 : (M₁ : ℝ) * (M₂ : ℝ) ≤ x)
    (ha : M₁ ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M₁)
    (hβ : ∀ n, ‖β n‖ ≤ Real.log x ^ C)
    (hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)
    (hmainx : ∀ (α' β' : ℕ → ℂ),
      TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b M₂ (2 * M₂) α' β' →
      CondMStarR x N (A0127 C E ζ ζβ ι ϱ k)
        (Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10) M₁ α' →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          α' m * β' n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς)
    (h126x : ∀ u' v' : ℕ, M₁ ≤ u' → v' ≤ 2 * M₁ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ∀ w : ℝ, |w| ≤ x ^ 3 → ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
      (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ Real.log x ^ A0127 C E ζ ζβ ι ϱ k ∧ q = N.natAbs * κ) →
      ∀ t' : ℝ, |t'| ≤ x ^ 3 →
      ‖∑ m ∈ Finset.Ioc u' v',
          (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
            then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) *
          ((m : ℂ) ^ (-(σ : ℂ) + I * ((w + t' : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-(Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10))) :
    let L := Real.log x
    let ν : ℕ → ℂ := fun m =>
      (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0)
    let Vc : ℂ := 1 / (VmassR x N k lam : ℂ)
    let F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
      (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
        then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0))
    let s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
      (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetR x N k lam
    ∀ t' : ℝ, |t'| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t' : ℂ))‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς := by
  intro L ν Vc F s t' ht' h hh
  have htx : |t'| ≤ x ^ 3 := le_trans ht' hTx3
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hν_le : ∀ m, ‖ν m‖ ≤ 1 := fun m => by
    simp only [ν, norm_mul]
    have h2 : ‖if Nat.Coprime m N.natAbs then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul (norm_nu_le _ m) h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hBe := hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetR x N k lam) ν β c h Vc N t'
  refine le_trans (le_of_eq (congrArg norm hBe)) ?_
  set αt : ℕ → ℂ := fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t' : ℂ)) else 0
  set βt : ℕ → ℂ := fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t' : ℂ)) else 0
  have hdata : TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b M₂ (2 * M₂) αt βt := by
    refine ⟨hfam, hM₁lo, hM₂lo, hX1, hX2, ha, hab, hb, le_rfl, by omega, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro m; dsimp only [αt]
      split_ifs with hm
      · rw [norm_mul, norm_natCpow_le m (by omega) t', mul_one]; linarith [hν_le m]
      · rw [norm_zero]; linarith
    · intro n; dsimp only [βt]
      split_ifs with hn
      · by_cases hn0 : n = 0
        · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
        · rw [norm_mul, norm_natCpow_le n (by omega) t', mul_one]; exact hβ n
      · rw [norm_zero]; linarith
    · intro m hm; dsimp only [αt]
      split_ifs with h1
      · have : ν m = 0 := by
          simp only [ν]
          by_cases hr : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
          · have hnc : ¬ Nat.Coprime m N.natAbs := fun hc' => hm ⟨by omega, by omega, hr, hc'⟩
            simp only [hnc, ↓reduceIte, mul_zero]
          · simp only [hr, ↓reduceIte, zero_mul]
        rw [this, zero_mul]
      · rfl
    · intro n hn; dsimp only [βt]
      split_ifs with h1
      · rw [hβs n hn, zero_mul]
      · rfl
  have hcond : CondMStarR x N (A0127 C E ζ ζβ ι ϱ k)
      (Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10) M₁ αt := by
    intro q _ ξ hq u' v' hu' hv' τ hτ
    have key := h126x (max u' a) (min v' b) (le_max_of_le_left hu') (min_le_of_left_le hv')
      0 le_rfl zero_le_one t' htx q ξ hq τ hτ
    refine le_trans (le_of_eq (congrArg norm ?_)) key
    have hset : Finset.Ioc (max u' a) (min v' b) = (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Ioc] at hm; dsimp only [αt]
    by_cases habm : a < m ∧ m ≤ b
    · rw [ite_eq_left habm, ite_eq_left habm]
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
      have hexp : (-((0 : ℝ) : ℂ) + I * ((t' + τ : ℝ) : ℂ)) = I * (t' : ℂ) + I * (τ : ℂ) := by push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hm0]; dsimp only [ν, L]; ring
    · rw [ite_eq_right habm, ite_eq_right habm]; ring
  exact hmainx αt βt hdata hcond h hh

private lemma cor127_err_combine
    {θ₂ δ C E C₀ x T ℓ Λ₀ ς : ℝ} {k M₁ M₂ : ℕ} {N : ℤ} {lam : ℕ → ℝ}
    (hxpos : 0 < x) (hC₀ : 0 < C₀) (hL1 : 1 ≤ Real.log x) (hlogL : 1 ≤ Real.log (Real.log x))
    (e98 : 98 ≤ Real.log x)
    (eexp : 6 * Real.log x ^ (C + E / 2 + 1 + 1) * Real.exp (4 * (k : ℝ) * Real.log x ^ θ₂) ≤
      Real.exp (δ * Real.log x))
    (hM₂δ : x ^ δ ≤ (M₂ : ℝ)) (hlamk : lam k ≤ Real.log x ^ θ₂)
    (hS1 : 1 ≤ Sbound k lam) (hς : 0 ≤ ς)
    (hZ : 2 * C + E + 6 ≥ 4) (hΛ₀le : Λ₀ ≤ ((2 * C + E + 6) + 4) * Real.log (Real.log x))
    (hΛ₀L : Λ₀ ≤ Real.log x) (hΛ₀0 : 0 ≤ Λ₀)
    (hsqrtT : Real.sqrt T = Real.log x ^ ((2 * C + E + 6) / 2))
    (hΛ₀eq : Λ₀ = 2 + Real.log (max 1 (T * ℓ)))
    (hW1 : ‖(1 / (VmassR x N k lam : ℂ))‖ * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1)
    (hW2 : ‖(1 / (VmassR x N k lam : ℂ))‖ * ((AsetR x N k lam).card : ℝ) ≤ Real.exp (4 * (k : ℝ) * lam k)) :
    let L := Real.log x
    let Z := 2 * C + E + 6
    let Vc : ℂ := 1 / (VmassR x N k lam : ℂ)
    let B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς
    (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ *
      ∑ a' ∈ AsetR x N k lam, (((M₁ : ℝ) * M₂) *
        (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀)) ≤
    ((Z + 4) * C₀ + 1) * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
      (ς + 1 / L) * Real.log L := by
  intro L Z Vc B
  have hL0 : 0 < L := by linarith
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have : 0 ≤ Sbound k lam := by linarith
    have : 0 ≤ L ^ (-(E / 2)) := Real.rpow_nonneg hL0.le _
    exact mul_nonneg (by positivity) hς
  have hsum : ∑ a' ∈ AsetR x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
      ((AsetR x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a' _ => by ring
  rw [hsum]
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr; linarith
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX; have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef; have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
      ((AsetR x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    rw [show L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
        ((AsetR x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((AsetR x N k lam).card : ℝ)) * (M₁ * K2)) by ring]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; dsimp only [Z]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL0).mpr (by linarith)) (by positivity)
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]; exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le; rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)
        = 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2, mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2))
        ≤ L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity) (by positivity)) hLC0
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq2 hM₁0) (by positivity)
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM₁exp hR0.le) (by positivity)
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by linarith only [hΛ₀eq, hΛ₀le]
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith only [hS1, hlogL]
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le; nlinarith only [hSL, h0]
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetR x N k lam, (1 : ℝ) / a' +
        ((AsetR x N k lam).card : ℝ) * (M₁ * K2))
      ≤ (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith only [hS1]
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith only [hlogL]
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith only [hZ]) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        dsimp only [B]; rw [expand, h2]; linarith only [n1, n2, hXR']

/-- Corollary 12.7 Perron transfer from Theorem 2.3 using `KcShiftLem126FirstCoefficientRegularV2`. -/
theorem cor127Sigma_of_thm23 (hT23 : Thm23_127Stmt) : Cor127SigmaStmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar
  have hPar' := hPar
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, _, _, _, hδ0, _, hC, hE, hε10, _, _, _, hk, _⟩ := hPar'
  have hfacts := paramHyp127_facts hPar
  have hA₀1 : 1 < A0127 C E ζ ζβ ι ϱ k := hfacts.2.2.2.2.2.1
  have hEs : 0 < Es127 C E ζ ζβ ι ϱ k := hfacts.2.2.2.2.2.2.1
  have hB36 : 36 ≤ B0127 C E ζ ζβ ι ϱ ε₁ k := hfacts.2.2.2.2.2.2.2.2.1
  have hB₀ : 0 < B0127 C E ζ ζβ ι ϱ ε₁ k := by linarith only [hB36]
  have hA₁ : 0 < Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10 := by linarith only [hEs, hA₀1, hC]
  obtain ⟨x₁, hx₁, h126⟩ := Conjectures.Goldbach.KcShiftLem126FirstCoefficientRegularV2
    ζ (A0127 C E ζ ζβ ι ϱ k) δ (Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10)
    hζ56 hζ1 (by linarith only [hA₀1]) hδ0 hA₁
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ 1 (4 * (k : ℝ))
    (by positivity) hδ0 hθ₂0 hθ₂ζ (by linarith only [hθ₂h]) (by positivity)
  obtain ⟨x₂, _, hx₂⟩ := x_large_127 hδ0 hε10 hθ₂0 hθ₂h hθ₂ζ hk
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (max x₂ (Real.exp L₀)),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hN35 hnb lam hfam M₁ M₂ hM₁lo hM₂lo hX1 hX2 a b ha hb ua va huav
    βc hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith only [hx3]
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hLL₀ : L₀ ≤ Real.log x := by rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, _, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hLk10 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x / 10 := (hx₂ x hxx₂).2.2.2.1
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith only [e98]
  have hL1 : 1 ≤ L := by linarith only [e98]
  have hL1lt : 1 < L := by linarith only [e98]
  have hlogL : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hL0]; linarith only [e98, Real.exp_one_lt_d9]
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hadm : Adm k lam := ⟨by linarith only [hfam.1, le_mul_of_one_le_right hB₀.le hlogL, hB₀], hfam.2.2⟩
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
      (lam_pos hadm i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).le
    have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 (Real.log_pos (by norm_num)).le
    linarith only [this]
  by_cases hab : a ≤ b
  swap
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    have : 0 ≤ ς + 1 / L := by positivity
    have : 0 ≤ Sbound k lam := by linarith only [hS1]
    have : 0 ≤ Real.log L := by linarith only [hlogL]
    positivity
  have hsum_lam_le : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
    have h1 : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * lam k := by
      calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
            Finset.sum_le_sum fun i hi => HA.lam_mono hfam hB₀ hL1lt i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
        _ = (k : ℝ) * lam k := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have h2 : (k : ℝ) * lam k ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hfam.2.1 (Nat.cast_nonneg _)
    linarith only [h1, h2, hLk10, hL0]
  have h5exp : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2l : 2 * lam k ≤ L := by nlinarith only [hfam.2.1, hLk10, hk1r, Real.rpow_nonneg hL0.le θ₂, hL0]
    exact (Real.exp_le_exp.mpr h2l).trans (by rw [hexpL]; linarith only [hxpos])
  have h5exp' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x :=
    (Real.exp_le_exp.mpr hsum_lam_le).trans (by rw [hexpL]; linarith only [hxpos])
  have hAset_eq : AsetR x N k lam = Aset71R N k lam := AsetR_eq_71R hfam hB₀ hL1lt hk h5exp h5exp'
  have hVmass_eq : VmassR x N k lam = Vmass71R N k lam := VmassR_eq_71R hfam hB₀ hL1lt h5exp
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₂δ : x ^ δ ≤ (M₂ : ℝ) := (le_max_left _ _).trans hM₂lo
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁lo
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith only [hM₁r, hM₂r, hX2]
  have hcop : ∀ a' ∈ AsetR x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with rfl | h1; · exact Nat.coprime_one_left a'
    · have ha'1 : 1 ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hA : InA x N k lam a' := ((inAR_iff_inA_coprime (fun i j hij => KcShiftTII.F.markSet_disjoint (x := x) (N := N)
        hadm hij) ha'1).mp (Finset.mem_filter.mp ha').2).1
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith only [hfam.2.1, eθ])
      linarith only [h1, this]
  set u : ℕ → ℝ := fun a' => if a' ∈ AsetR x N k lam then ua a' else 1 with hudef
  set v : ℕ → ℝ := fun a' => if a' ∈ AsetR x N k lam then va a' else 1 with hvdef
  have huv : ∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x := fun a' => by
    simp only [hudef, hvdef]
    split_ifs with ha'
    · exact huav a' (hAset_eq ▸ ha')
    · exact ⟨one_pos, le_rfl, by linarith only [hx1]⟩
  have hrew_uv :
      (∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          βc n * (1 / (Vmass71R N k lam : ℂ)) *
            ∑ a' ∈ (Aset71R N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      (∑ m ∈ Finset.Ioc a b,
        ((if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0)) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          βc n * (1 / (VmassR x N k lam : ℂ)) *
            ∑ a' ∈ (AsetR x N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) := by
    rw [← hVmass_eq, ← hAset_eq]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.sum_congr rfl fun n _ =>
      congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl))
    ext a'; simp only [Finset.mem_filter, hudef, hvdef]
    constructor <;> rintro ⟨ha', h1, h2, h3, h4⟩
    · exact ⟨ha', h1, h2, by simp only [ha', ↓reduceIte]; exact h3, by simp only [ha', ↓reduceIte]; exact h4⟩
    · simp only [ha', ↓reduceIte] at h3 h4; exact ⟨ha', h1, h2, h3, h4⟩
  rw [hrew_uv]
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith only [hC, hE]
  set T : ℝ := L ^ Z with hT; set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]; calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hZ4])
  have hT4 : 4 ≤ T := by linarith only [hTL, e98]
  have hT0 : 0 < T := by linarith only [hT4]
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith only [hL1]
  have hTℓ1 : 1 ≤ T * ℓ := by
    have : 1 ≤ ℓ := by rw [hℓ]; linarith only [hL1]
    nlinarith only [hT4, this]
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h1 := Real.log_le_log hℓ0 (by rw [hℓ]; linarith only [e98] : ℓ ≤ 2 * L)
    rw [Real.log_mul (by norm_num) hL0.ne'] at h1
    have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith only [h1, hl2]
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, max_eq_right hTℓ1, Real.log_mul hT0.ne' hℓ0.ne', hT, Real.log_rpow hL0 Z]
    linarith only [hlogℓ, hlogL]
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by rw [hΛ₀]; linarith only [Real.log_nonneg (le_max_left 1 (T * ℓ))]
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hZL : Z * Real.log L ≤ L := le_trans (by linarith only [hlogL]) eZ
    push_cast; linarith only [hZL, hL0]
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := fun y => by
    have : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    linarith only [this]
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun _ => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by
    have : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans (Nat.ceil_mono (huv y).2.1) (Nat.ceil_le_floor_add_one (v y))
    linarith only [this]
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := fun y => by
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 := Real.log_le_log (hβ0 y) (by linarith only [hfl, hx1] : (⌊v y⌋₊ : ℝ) + 1 / 2 ≤ 6 * x)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 := Real.log_le_log (by norm_num) (by linarith only [hc1] : (1 / 2 : ℝ) ≤ (⌈u y⌉₊ : ℝ) - 1 / 2)
    have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    rw [hℓ]; linarith only [h1, h2, h3, h6, hl2]
  set ν : ℕ → ℂ := fun m =>
    (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) with hν
  have hν_le : ∀ m, ‖ν m‖ ≤ 1 := fun m => by
    simp only [hν, norm_mul]
    have h2 : ‖if Nat.Coprime m N.natAbs then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul (norm_nu_le _ m) h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  set Vc : ℂ := 1 / (VmassR x N k lam : ℂ)
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (βc i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetR x N k lam with hs
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetR x N k lam) ν βc c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB := cor127_t_bound (θ₂ := θ₂) (ζ := ζ) (ι := ι) (ϱ := ϱ) (δ := δ) (C := C) (E := E)
    (ε₁ := ε₁) (ζβ := ζβ) (C₀ := C₀) (T := T) (ς := ς) hL1 hC hTx3 hfam hM₁lo hM₂lo hX1 hX2 ha hab hb
    hβ hβs
    (fun α' β' hD hcond h hh => hmain x hxx₀ N hN hN35 lam M₁ M₂ a b M₂ (2 * M₂) α' β' hD hcond h hh c hc ς hς hςc)
    (fun u' v' hu' hv' σ hσ0 hσ1 w hw q _ ξ hQex t' ht' =>
      h126 x hxx₁ N hN hN35 hnb M₁ hM₁lo hM₁x u' v' hu' hv' σ hσ0 hσ1 w hw q ξ hQex t' ht')
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    rintro ⟨⟨m, n⟩, a'⟩ hi; simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    dsimp only; exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T
    (C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς) hT0 hB
  refine le_trans hPW ?_
  have hFbd : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi; simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨_, ha'⟩ := hi; simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          rw [← Int.toNat_of_nonneg hQ.1.le]; exact Int.natCast_dvd_natCast.mpr hQ.2
        have hcp : Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨hcop a' ha' m hνm, hdv⟩
        rw [ite_eq_left hQ, ite_eq_left hcp, norm_mul (ν m), norm_mul (βc n * Vc), norm_mul (βc n)]
        calc ‖ν m‖ * (‖βc n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖)
            ≤ 1 * (L ^ C * ‖Vc‖ * 1) :=
              mul_le_mul (hν_le m) (mul_le_mul (mul_le_mul_of_nonneg_right (hβ n) (norm_nonneg _)) (hc _)
                (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [ite_eq_right hQ, mul_zero, mul_zero, norm_zero]; split_ifs <;> [exact hW0; exact le_rfl]
    · have : ν m = 0 := by simp only [hν, hνm, ↓reduceIte, zero_mul]
      rw [this, zero_mul, norm_zero]; split_ifs <;> [exact hW0; exact le_rfl]
  have hApos : ∀ a' ∈ AsetR x N k lam, 0 < a' := fun a' ha' => by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1; omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (AsetR x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hFbd T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  exact cor127_err_combine hxpos hC₀ hL1 hlogL e98 eexp hM₂δ hfam.2.1 hS1 hς hZ4 hΛ₀le
    hΛ₀L hΛ₀0 hsqrtT rfl (inv_VR_sum_le (x := x) (N := N) hadm)
    (inv_VR_card_le (x := x) (N := N) hadm)

end Perron127

end KcShiftCor127
