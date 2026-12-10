import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift Section 3.1 Cauchy--Schwarz with density `ς`

Proves `KcShiftReg.squareR : KcShiftReg.SquareRStmt` by porting `KcShiftUnif.squareSigmaU`
to `TIIDataR`, `AsetR`, `AYR`, `VmassR`, `GhR`, and `QYR`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftReg

open KcShiftTII KcShiftTII.HA

private def SYR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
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
  unfold AYR at ha
  unfold AY
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp ha.1).1
  exact ((inAR_iff_inA_coprime (fun i j hij => HA.markSet_disjoint hF hB hL hij) ha1).mp ha.2).1

private lemma SYR_empty (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ)
    (hne : ¬ (AYR x N k lam Y).Nonempty) : SYR x N k lam η h I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [SYR, hne]

private lemma inner_eqR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J U Qm : ℕ) (hU1 : 1 ≤ U)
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
    intro j
    rw [Finset.sum_comm]
    have hq : ∀ a, ∑ q ∈ Finset.Icc 1 Qm,
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if a ∣ U then g a (U / a) else 0) *
          ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a
      rw [sum_q_ite' Qm U a hU1 hUQ
        (fun q => g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ))]
      split_ifs <;> simp
    simp only [hq]
    set G := fun a : ℕ => (if a ∣ U then g a (U / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hG
    have hl : ∑ a ∈ AYR x N k lam (2 ^ j), G a = ∑ a ∈ AYR x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun a ha hna => ?_)
      have hInA : InAR x N k lam a := (Finset.mem_filter.mp ha).2
      have hndvd : ¬ a ∣ U := fun hd =>
        hna (Finset.mem_inter.mpr ⟨ha, (hS a).mpr ⟨hInA, hd⟩⟩)
      simp [hG, hndvd]
    have hr : ∑ a ∈ S, G a = ∑ a ∈ AYR x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right (fun a ha hna => ?_)
      have hInA : InAR x N k lam a := ((hS a).mp ha).1
      have hnot : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := by
        intro h
        exact hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩, ha⟩)
      have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
        apply isBump_bump0.2.1
        have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rcases not_and_or.mp hnot with h | h
        · left
          rw [div_le_one hY]
          exact_mod_cast (Nat.lt_of_not_le h).le
        · right
          rw [le_div_iff₀ hY]
          push_cast
          exact_mod_cast (Nat.lt_of_not_le h).le
      simp only [hG]
      rw [hb, Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [← Finset.mul_sum]
  have hm := (hS a).mp ha
  have hb := hA a hm.1 hm.2
  have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
  have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
  rw [this, mul_one, ite_eq_left hm.2]

open Classical in
private lemma GhR_eq (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) (hu : 0 < u) :
    GhR x N k lam h c u = (1 / (VmassR x N k lam : ℂ)) *
      ∑ a ∈ (AsetR x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a) := by
  unfold GhR
  rw [ite_eq_left hu]

open Classical in
private lemma sq_decompR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (J : ℕ)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ))
    (hA : ∀ a, InAR x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N) =
      (1 / (VmassR x N k lam : ℂ)) * ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SYR x N k lam bump0 h I₁ I₂ α β (2 ^ j) q := by
  set Qm := Nat.floor (5 * x) with hQm
  set U : ℕ → ℕ → ℕ := fun m n => ((((m * n : ℕ) : ℤ) - N).toNat) with hUdef
  have hU : ∀ m ∈ I₁, ∀ n ∈ I₂, ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N ∧ 1 ≤ U m n ∧
      U m n ≤ Qm := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := hmn m hm n hn
    have he : ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (by omega)
    refine ⟨he, ?_, ?_⟩
    · have : (1 : ℤ) ≤ ((U m n : ℕ) : ℤ) := by rw [he]; exact h1
      exact_mod_cast this
    · have : ((U m n : ℕ) : ℤ) ≤ ((Qm : ℕ) : ℤ) := by rw [he]; exact h2
      exact_mod_cast this
  have hcond : ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a q : ℕ,
      (((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ) ↔ U m n = a * q) := by
    intro m hm n hn a q
    rw [← (hU m hm n hn).1]
    constructor
    · intro h; exact_mod_cast h
    · intro h; rw [h]; push_cast; ring
  set F := fun (j q a m n : ℕ) =>
    (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * SYR x N k lam bump0 h I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AYR x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SYR, Finset.mul_sum, hF]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m hm =>
      Finset.sum_congr rfl (fun n hn => ?_)))
    by_cases hc : U m n = a * q
    · rw [ite_eq_left ((hcond m hm n hn a q).mpr hc), ite_eq_left hc]; ring
    · rw [ite_eq_right (fun h' => hc ((hcond m hm n hn a q).mp h')), ite_eq_right hc]; ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
      ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j), F j q a m n := by
    intro j
    have : ∀ q, ∑ a ∈ AYR x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AYR x N k lam (2 ^ j), F j q a m n := by
      intro q
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
  simp only [e2]
  rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_comm (s := Finset.range J), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  obtain ⟨hUe, hU1, hUQ⟩ := hU m hm n hn
  have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by have := (hmn m hm n hn).1; omega
  have hAset : ∀ a, a ∈ (AsetR x N k lam).filter (fun a => a ∣ U m n) ↔
      (InAR x N k lam a ∧ a ∣ U m n) := by
    intro a
    simp only [AsetR, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hA'⟩, hd⟩; exact ⟨hA', hd⟩
    · rintro ⟨hA', hd⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hd (by omega)
      have hale : a ≤ U m n := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨⟨ha1, by omega⟩, hA'⟩, hd⟩
  have hin := inner_eqR x N k lam J (U m n) Qm hU1 hUQ (fun a q => h a * c q)
    ((AsetR x N k lam).filter (fun a => a ∣ U m n)) hAset
    (fun a hA' hd => hA a hA' (le_trans (Nat.le_of_dvd (by omega) hd) hUQ))
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
      F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYR x N k lam (2 ^ j),
        (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0)) * (α m * β n) := by
    simp only [Finset.sum_mul, hF]
  rw [e3, hin, GhR_eq x N k lam h c _ hpos]
  ring

private lemma cauchy_scaleR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (a₁ b₁ c₂ d₂ M₁ M₂ : ℕ) (ς : ℝ)
    (hI₁ : (Finset.Ioc a₁ b₁).Nonempty) (hI₂ : (Finset.Ioc c₂ d₂).Nonempty)
    (ha : M₁ ≤ a₁) (hb : b₁ ≤ 2 * M₁) (hc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hN : N.natAbs ≤ M₁ * M₂) (Y : ℕ) (hY : 1 ≤ Y)
    (hcQ : ∑ q ∈ Finset.Icc 1 ((5 * M₁ * M₂) / Y), ‖c q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) *
        QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y := by
  classical
  set I₁ := Finset.Ioc a₁ b₁ with hI₁def
  set I₂ := Finset.Ioc c₂ d₂ with hI₂def
  set Qm := Nat.floor (5 * x)
  set Q₀ := Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) + 1 with hQ₀def
  set S := fun q => SYR x N k lam bump0 h I₁ I₂ α β Y q with hSdef
  set T := (Finset.Icc 1 Qm).filter (fun q => q * Y ≤ 5 * M₁ * M₂ ∧ q ≤ Q₀) with hTdef
  have hsup_ge : M₁ * M₂ ≤ I₁.sup id * I₂.sup id := by
    obtain ⟨m₀, hm₀⟩ := hI₁
    obtain ⟨n₀, hn₀⟩ := hI₂
    have hm1 : M₁ ≤ I₁.sup id :=
      le_trans ha (le_trans (Finset.mem_Ioc.mp hm₀).1.le (Finset.le_sup (f := id) hm₀))
    have hn1 : M₂ ≤ I₂.sup id :=
      le_trans hc (le_trans (Finset.mem_Ioc.mp hn₀).1.le (Finset.le_sup (f := id) hn₀))
    exact Nat.mul_le_mul hm1 hn1
  have hvan : ∀ q, ¬ (q * Y ≤ 5 * M₁ * M₂ ∧ q ≤ Q₀) → S q = 0 := by
    intro q hq
    simp only [hSdef, SYR]
    refine Finset.sum_eq_zero fun a ha => ?_
    refine mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    split_ifs with heq
    · exfalso
      apply hq
      have haY : Y ≤ a := by
        simp only [AYR, Finset.mem_filter, Finset.mem_Icc] at ha
        exact ha.1.1
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      have hmn : m * n ≤ 4 * (M₁ * M₂) := by
        calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
          _ = 4 * (M₁ * M₂) := by ring
      have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
      have h1 : ((a * q : ℕ) : ℤ) ≤ ((5 * M₁ * M₂ : ℕ) : ℤ) := by
        push_cast at heq ⊢
        have hmn' : ((m * n : ℕ) : ℤ) ≤ 4 * ((M₁ : ℤ) * (M₂ : ℤ)) := by exact_mod_cast hmn
        have hN' : ((N.natAbs : ℕ) : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hN
        push_cast at hmn'
        nlinarith
      have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
      have hqY1 : q * Y ≤ 5 * M₁ * M₂ := le_trans h2 (by exact_mod_cast h1)
      have hms : m ≤ I₁.sup id := Finset.le_sup (f := id) hm
      have hns : n ≤ I₂.sup id := Finset.le_sup (f := id) hn
      have hmns : m * n ≤ I₁.sup id * I₂.sup id := Nat.mul_le_mul hms hns
      have h3 : ((a * q : ℕ) : ℤ) ≤ ((5 * (I₁.sup id * I₂.sup id) : ℕ) : ℤ) := by
        push_cast at heq ⊢
        have hmns' : ((m * n : ℕ) : ℤ) ≤ ((I₁.sup id * I₂.sup id : ℕ) : ℤ) := by exact_mod_cast hmns
        have hN' : ((N.natAbs : ℕ) : ℤ) ≤ ((I₁.sup id * I₂.sup id : ℕ) : ℤ) := by
          exact_mod_cast le_trans hN hsup_ge
        push_cast at hmns' hN'
        nlinarith [neg_le_abs N]
      have hqY2 : q * Y ≤ 5 * (I₁.sup id * I₂.sup id) := le_trans h2 (by exact_mod_cast h3)
      have hqY2R : (q : ℝ) ≤ 5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ) := by
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
        rw [le_div_iff₀ hYpos]
        exact_mod_cast hqY2
      have hqQ₀ : q ≤ Q₀ := by
        have hfl : q ≤ Nat.floor (5 * ((I₁.sup id * I₂.sup id : ℕ) : ℝ) / (Y : ℝ)) :=
          Nat.le_floor hqY2R
        omega
      exact ⟨hqY1, hqQ₀⟩
    · rfl
  have hsplit : ∑ q ∈ Finset.Icc 1 Qm, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QYR x N k lam bump0 h I₁ I₂ α β Y = ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 := rfl
  have hTsub1 : T ⊆ Finset.Icc 1 Q₀ := by
    intro q hq
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Finset.mem_Icc.mpr ⟨hq.1.1, hq.2.2⟩
  have hTsub2 : T ⊆ Finset.Icc 1 ((5 * M₁ * M₂) / Y) := by
    intro q hq
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Finset.mem_Icc.mpr ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2.1⟩
  have hcT : ∑ q ∈ T, ‖c q‖ ^ 2 ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTsub2 (fun _ _ _ => by positivity)) hcQ
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub1 (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  have hsum0 : 0 ≤ ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖c q‖ * ‖S q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ T, ‖c q‖ ^ 2) * ∑ q ∈ T, ‖S q‖ ^ 2 := hcs
    _ ≤ (ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) * ∑ q ∈ Finset.Icc 1 Q₀, ‖S q‖ ^ 2 :=
        mul_le_mul hcT hsub hsum0 (by positivity)

/-- Regular-shift Section 3.1 Cauchy--Schwarz with density `ς`. -/
theorem squareR : SquareRStmt := by
  classical
  intro θ θ₂ ζ C B₀ k hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hζ1 hC hB₀ hk
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large_reg (θ := θ) (θ₂ := θ₂) (ζ := ζ) (k := k)
    hθ0 hθh hθ₂0 hθ₂h hθ₂ζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hL20, hL30, _, hLk, _, _⟩ := hx₀ x hx
  have hx3 : 3 ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  intro N _ hNbd lam M₁ M₂ a₁ b₁ c₂ d₂ α βc hdata h _ c _ ς hς hcς K hK hQ
  obtain ⟨hF, _, _, hX1, hX2, haM, hab, hbM, hcM, hcd, hdM, _⟩ := hdata
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := by linarith
  have hS0 : 0 ≤ Sbound k lam := by
    unfold Sbound
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi => by
      have hi' := Finset.mem_Icc.mp hi
      exact le_trans (lam_one_pos hF hB hL1).le (lam_one_le hF hB hL1 i hi'.1 hi'.2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg hsum0 hlog2.le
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
    have hx14 : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 4))
      linarith
    have hx12 : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hθ12 : x ^ θ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθh.le
    have hmul : 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      calc 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hx14 (by positivity)
        _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    linarith
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by exact_mod_cast hXNr
  have h5x : ((5 * M₁ * M₂ : ℕ) : ℝ) ≤ 5 * x := by push_cast; linarith
  have h5xn : 5 * M₁ * M₂ ≤ Nat.floor (5 * x) := Nat.le_floor h5x
  set J := Nat.floor (5 * x) with hJ
  have hmn : ∀ m ∈ Finset.Ioc a₁ b₁, ∀ n ∈ Finset.Ioc c₂ d₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hup : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
    have hNabs' : N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self N
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (M₁ * M₂) : ℕ) : ℤ) := by exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have h5z : ((5 * M₁ * M₂ : ℕ) : ℤ) ≤ ((Nat.floor (5 * x) : ℕ) : ℤ) := by exact_mod_cast h5xn
    push_cast at hlowz hupz hXz h5z ⊢
    constructor <;> linarith [neg_abs_le N, le_abs_self N]
  have hA : ∀ a, InAR x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haJ
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  rw [sq_decompR x N k lam h c α βc _ _ J hmn hA]
  set V := VmassR x N k lam with hV
  have hV0 : 0 ≤ V := VmassR_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      if (AYR x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        obtain ⟨a', ha'⟩ := hne
        have ha'A : a' ∈ AY x N k lam (2 ^ j) := AYR_subset_AY hF hB hL1 hY1 ha'
        have h1 := AY_le_exp hF hB hL1 ha'A
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
          exact_mod_cast (AY_facts hF hB hL1 ha'A).1.1
        have h3 : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by linarith
        have h4 : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3
        linarith
      have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hYpos']
        have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
        have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hYle h0
        have hMM : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
        push_cast at this ⊢
        have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
        linarith
      have hcQ := hcς _ hQge
      rw [Nat.floor_div_eq_div] at hcQ
      have hCs := cauchy_scaleR x N k lam h c α βc a₁ b₁ c₂ d₂ M₁ M₂ ς hI₁ hI₂ haM hbM hcM hdM
        (by omega) (2 ^ j) hY1 hcQ
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ^ 2 ≤
          Bd ^ 2 := by
        refine le_trans hCs ?_
        have hQj' : QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
            K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by
          push_cast; exact hQj
        calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j)
            ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj' (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q = 0 :=
        fun q => SYR_empty _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : ((((Finset.range J).filter
      (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℕ) : ℝ) ≤ Sbound k lam := by
    have hsub : (Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty) ⊆
        (Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      obtain ⟨a', ha'⟩ := hj.2
      exact ⟨a', AYR_subset_AY hF hB hL1 Nat.one_le_two_pow ha'⟩
    have hc : (((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) ≤
        (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hc (card_scales (N := N) hF hB hL1 hk J)
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SYR x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α βc (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AYR x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς := by rw [hX]; ring

end KcShiftReg
