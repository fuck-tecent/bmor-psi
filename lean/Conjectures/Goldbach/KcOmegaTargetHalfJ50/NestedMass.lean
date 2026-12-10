import Conjectures.Goldbach.KcOmegaTargetHalfJ50.Bands

namespace KcOmegaHalfJ50
open Finset Filter ArithmeticFunction KcOmegaHalfJ50.Beta25
open scoped BigOperators Classical
noncomputable section

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nonneg (fun x _ => hf x)).trans (add_le_add le_rfl ih)

/-! ### 1. The 20 disjoint prime cells -/

def CellIdx (N r : ℕ) : Finset ℕ :=
  if r = 0 then Finset.Icc 1 (Bk N 7)
  else Finset.Icc (Bk N (r + 6) + 1) (Bk N (r + 7))

def Cell (j N : ℕ) (i : Fin 20) : Finset ℕ :=
  if i.val < 19 then
    (CellIdx N i.val).biUnion (Pblock N)
  else
    (Finset.Icc 1 (Zcut j N)).filter (fun p =>
      Nat.Prime p ∧ ¬ (p ∣ N) ∧ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) < (p : ℝ))

def CellMass (j N : ℕ) (i : Fin 20) : ℝ :=
  ∑ p ∈ Cell j N i, (1 : ℝ) / (p : ℝ)

def Tuples (j N : ℕ) {n : ℕ} (c : Fin n → Fin 20) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun u : Fin n => Cell j N (c u))

def sepTuple (N : ℕ) {n : ℕ} (f : Fin n → ℕ) : Prop :=
  Function.Injective f ∧
  ∀ u₁ u₂ : Fin n, u₁ ≠ u₂ →
    ∀ b₁ ∈ Finset.Icc 1 (Bk N 25), ∀ b₂ ∈ Finset.Icc 1 (Bk N 25),
      f u₁ ∈ Pblock N b₁ → f u₂ ∈ Pblock N b₂ → 3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁

lemma biUnion_Pblock_eq {N a b : ℕ} (hlam : 1 ≤ lamBase N) (hab : a < b) :
    (Finset.Icc (a + 1) b).biUnion (Pblock N) =
      (Finset.Icc 1 ⌊Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N)⌋₊).filter (fun p =>
        Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ a : ℝ) * lamBase N) < (p : ℝ) ∧ ¬ (p ∣ N)) := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Pblock, Finset.mem_range,
    Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, _, hpr, hlo, hup, hnd⟩
    have hpow_hi : ((2 : ℕ) ^ i : ℝ) ≤ ((2 : ℕ) ^ b : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi2
    have hpow_lo : ((2 : ℕ) ^ a : ℝ) ≤ ((2 : ℕ) ^ (i - 1) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hup' : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N) :=
      hup.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow_hi (by linarith)))
    have hlo' : Real.exp (((2 : ℕ) ^ a : ℝ) * lamBase N) < (p : ℝ) :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow_lo (by linarith))).trans_lt hlo
    exact ⟨⟨hpr.one_le, Nat.le_floor hup'⟩, hpr, hlo', hnd⟩
  · rintro ⟨⟨_, hpfl⟩, hpr, hlo, hnd⟩
    have hp_ub : (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N) :=
      (by exact_mod_cast hpfl : (p : ℝ) ≤ (⌊Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N)⌋₊ : ℝ)).trans
        (Nat.floor_le (Real.exp_pos _).le)
    let S := (Finset.Icc (a + 1) b).filter (fun i => (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lamBase N))
    have hSne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp_ub⟩⟩
    let i0 := S.min' hSne
    have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
    obtain ⟨hi0_Icc, hi0_ub⟩ := Finset.mem_filter.mp hi0_mem
    obtain ⟨hi0_1, hi0_2⟩ := Finset.mem_Icc.mp hi0_Icc
    have hi0_lb : Real.exp (((2 : ℕ) ^ (i0 - 1) : ℝ) * lamBase N) < (p : ℝ) := by
      by_cases heq : i0 = a + 1
      · rw [heq, Nat.add_sub_cancel]; exact hlo
      · have hnot : i0 - 1 ∉ S := fun h => by
          have hle := Finset.min'_le S (i0 - 1) h
          omega
        by_contra hle
        push_neg at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
    exact ⟨i0, ⟨hi0_1, hi0_2⟩, Nat.lt_succ_of_le (Nat.le_floor hi0_ub), hpr, hi0_lb, hi0_ub, hnd⟩

lemma CellIdx_subset_Icc {j N r : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η) (hr : r < 19) :
    CellIdx N r ⊆ Finset.Icc 1 (Bk N 25) := by
  intro b hb
  unfold CellIdx at hb
  split_ifs at hb with hr0
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Bk_le_Bk25 hS (by decide))⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by omega, h2.trans (Bk_le_Bk25 hS (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩

lemma CellIdx_disjoint {j N r₁ r₂ : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    (hr₁ : r₁ < 19) (hr₂ : r₂ < 19) (hne : r₁ ≠ r₂) :
    Disjoint (CellIdx N r₁) (CellIdx N r₂) := by
  have hmono : ∀ a b : ℕ, 7 ≤ a → a ≤ b → b ≤ 25 → Bk N a ≤ Bk N b := by
    intro a b ha hab hb
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    induction d with
    | zero => exact le_rfl
    | succ m ih => exact (ih (by omega) (by omega)).trans (hS.hBk_mono (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hlt : ∀ a b : ℕ, a < b → b < 19 → Disjoint (CellIdx N a) (CellIdx N b) := by
    intro a b hab hb
    rw [Finset.disjoint_left]
    intro x ha_mem hb_mem
    have h1 : x ≤ Bk N (a + 7) := by
      unfold CellIdx at ha_mem
      split_ifs at ha_mem with h0
      · subst h0; exact (Finset.mem_Icc.mp ha_mem).2
      · exact (Finset.mem_Icc.mp ha_mem).2
    have h2 : Bk N (b + 6) + 1 ≤ x := by
      unfold CellIdx at hb_mem
      rw [ite_eq_right (by omega : b ≠ 0)] at hb_mem
      exact (Finset.mem_Icc.mp hb_mem).1
    have hle := hmono (a + 7) (b + 6) (by omega) (by omega) (by omega)
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt r₁ r₂ h hr₂
  · exact (hlt r₂ r₁ h hr₁).symm

lemma Cell_disjoint {j N : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    {i₁ i₂ : Fin 20} (hne : i₁ ≠ i₂) : Disjoint (Cell j N i₁) (Cell j N i₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  unfold Cell at h1 h2
  by_cases hi1 : i₁.val < 19 <;> by_cases hi2 : i₂.val < 19
  · rw [ite_eq_left hi1] at h1; rw [ite_eq_left hi2] at h2
    obtain ⟨b₁, hb₁, hp₁⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨b₂, hb₂, hp₂⟩ := Finset.mem_biUnion.mp h2
    have hne_val : i₁.val ≠ i₂.val := Fin.val_ne_of_ne hne
    have hbeq : b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp (CellIdx_disjoint hS hi1 hi2 hne_val) hb₁ (h ▸ hb₂)
    exact Finset.disjoint_left.mp (Pblock_disjoint hS.hlam1 hbeq) hp₁ hp₂
  · rw [ite_eq_left hi1] at h1; rw [ite_eq_right hi2] at h2
    obtain ⟨b₁, hb₁, hp₁⟩ := Finset.mem_biUnion.mp h1
    have hb25 : b₁ ≤ Bk N 25 := (Finset.mem_Icc.mp (CellIdx_subset_Icc hS hi1 hb₁)).2
    have hup := (Finset.mem_filter.mp hp₁).2.2.2.1
    have hlo := (Finset.mem_filter.mp h2).2.2.2
    have hpow : ((2 : ℕ) ^ b₁ : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb25
    have hle : Real.exp (((2 : ℕ) ^ b₁ : ℝ) * lamBase N) ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
    linarith
  · rw [ite_eq_right hi1] at h1; rw [ite_eq_left hi2] at h2
    obtain ⟨b₂, hb₂, hp₂⟩ := Finset.mem_biUnion.mp h2
    have hb25 : b₂ ≤ Bk N 25 := (Finset.mem_Icc.mp (CellIdx_subset_Icc hS hi2 hb₂)).2
    have hup := (Finset.mem_filter.mp hp₂).2.2.2.1
    have hlo := (Finset.mem_filter.mp h1).2.2.2
    have hpow : ((2 : ℕ) ^ b₂ : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb25
    have hle : Real.exp (((2 : ℕ) ^ b₂ : ℝ) * lamBase N) ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
    linarith
  · exact hne (Fin.ext (by omega))

lemma Cell_mem_props {j N : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η)
    {i : Fin 20} {p : ℕ} (hp : p ∈ Cell j N i) :
    p.Prime ∧ ¬ (p ∣ N) ∧ p ≤ Zcut j N ∧
      (i.val < 19 → ∃ b ∈ CellIdx N i.val, p ∈ Pblock N b) ∧
      (i.val = 19 → ∀ b ∈ Finset.Icc 1 (Bk N 25), p ∉ Pblock N b) := by
  unfold Cell at hp
  by_cases hi : i.val < 19
  · rw [ite_eq_left hi] at hp
    obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨_, hpr, _, hup, hnd⟩ := Finset.mem_filter.mp hpb
    have hb25 : b ≤ Bk N 25 := (Finset.mem_Icc.mp (CellIdx_subset_Icc hS hi hb)).2
    have hpow : ((2 : ℕ) ^ b : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb25
    have hpZ : (p : ℝ) ≤ (Zcut j N : ℝ) := calc
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N) := hup
      _ ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
      _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := hS.hBk_half
      _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (by linarith [hS.hL2] : (0 : ℝ) ≤ Real.log (N : ℝ)) (1 / 2 : ℝ)])
      _ ≤ (Zcut j N : ℝ) := hS.hA_Z
    refine ⟨hpr, Int.natCast_dvd_natCast.not.mp hnd, by exact_mod_cast hpZ,
      fun _ => ⟨b, hb, hpb⟩, fun h19 => by omega⟩
  · rw [ite_eq_right hi] at hp
    obtain ⟨hIcc, hpr, hnd, hlo⟩ := Finset.mem_filter.mp hp
    refine ⟨hpr, hnd, (Finset.mem_Icc.mp hIcc).2, fun h => by omega, fun _ b hb hpb => ?_⟩
    have hb25 : b ≤ Bk N 25 := (Finset.mem_Icc.mp hb).2
    have hup := (Finset.mem_filter.mp hpb).2.2.2.1
    have hpow : ((2 : ℕ) ^ b : ℝ) ≤ ((2 : ℕ) ^ (Bk N 25) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb25
    have hle : Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N) ≤ Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow (by linarith [hS.hlam1]))
    linarith

/-! ### 2. Mertens estimates on prime intervals and `CellMass` -/

lemma primeFactors_card_le_two_log {N : ℕ} (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hpowR : ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ N.primeFactors.card : ℕ)) hpowR
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]

lemma mertens_interval {C M : ℝ} (hC : 0 < C)
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ (p ∣ N)),
        (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      2 * C / Real.log a + 2 * Real.log (N : ℝ) / a := by
  let Sa := (Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime
  let Sb := (Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime
  let Sdiff := (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ))
  let Sgood := (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ (p ∣ N))
  let Sbad := (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ p ∣ N)
  have hSa_sub : Sa ⊆ Sb := by
    intro p hp
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
      (Finset.mem_Icc.mp hIcc).2.trans (Nat.floor_mono hab)⟩, hpr⟩
  have hSdiff_eq : Sdiff = Sb \ Sa := by
    ext p
    simp only [Sdiff, Sa, Sb, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr, hgt⟩
      refine ⟨⟨⟨h1, h2⟩, hpr⟩, fun h => ?_⟩
      have hle : (p : ℝ) ≤ a := (by exact_mod_cast h.1.2 : (p : ℝ) ≤ (⌊a⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
      linarith
    · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hnot⟩
      refine ⟨⟨h1, h2⟩, hpr, ?_⟩
      by_contra hle; push Not at hle
      exact hnot ⟨⟨h1, Nat.le_floor hle⟩, hpr⟩
  have hsum_diff : (∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Sb, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Sa, (1 : ℝ) / (p : ℝ)) := by
    rw [hSdiff_eq, Finset.sum_sdiff_eq_sub hSa_sub]
  have hsplit : (∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Sgood, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ)) := by
    have heq1 : Sgood = Sdiff.filter (fun p => ¬ (p ∣ N)) := by
      ext p; simp only [Sgood, Sdiff, Finset.mem_filter]; tauto
    have heq2 : Sbad = Sdiff.filter (fun p => p ∣ N) := by
      ext p; simp only [Sbad, Sdiff, Finset.mem_filter]; tauto
    rw [heq1, heq2, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Sdiff (fun p => p ∣ N) (fun p => (1 : ℝ) / (p : ℝ))).symm
  have hbad_le : ∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) / a := by
    have hsubN : Sbad ⊆ N.primeFactors := by
      intro p hp
      obtain ⟨_, hpr, _, hdvd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
    calc ∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ Sbad, (1 : ℝ) / a := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt := (Finset.mem_filter.mp hp).2.2.1
          exact one_div_le_one_div_of_le (by linarith) hgt.le
      _ = (Sbad.card : ℝ) * (1 / a) := by simp
      _ ≤ (N.primeFactors.card : ℝ) * (1 / a) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubN) (by positivity)
      _ ≤ (2 * Real.log (N : ℝ)) * (1 / a) := by
          gcongr; exact primeFactors_card_le_two_log hN
      _ = 2 * Real.log (N : ℝ) / a := by ring
  have hbad_nn : 0 ≤ ∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hma := hMert a ha
  have hmb := hMert b (ha.trans hab)
  have hlog_a : 0 < Real.log a := Real.log_pos (by linarith)
  have hCb : C / Real.log b ≤ C / Real.log a :=
    div_le_div_of_nonneg_left hC.le hlog_a (Real.log_le_log (by linarith) hab)
  have htri1 : |(∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      2 * C / Real.log a := by
    rw [hsum_diff]
    have heq : ((∑ p ∈ Sb, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Sa, (1 : ℝ) / (p : ℝ))) -
        (Real.log (Real.log b) - Real.log (Real.log a)) =
        ((∑ p ∈ Sb, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) + M)) -
        ((∑ p ∈ Sa, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log a) + M)) := by ring
    rw [heq]
    calc _ ≤ |(∑ p ∈ Sb, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) + M)| +
             |(∑ p ∈ Sa, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log a) + M)| := abs_sub _ _
      _ ≤ C / Real.log b + C / Real.log a := add_le_add hmb hma
      _ ≤ C / Real.log a + C / Real.log a := add_le_add hCb le_rfl
      _ = 2 * C / Real.log a := by ring
  have heq2 : (∑ p ∈ Sgood, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a)) =
      ((∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a))) -
      (∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ)) := by linarith [hsplit]
  rw [heq2]
  calc _ ≤ |(∑ p ∈ Sdiff, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a))| +
           |∑ p ∈ Sbad, (1 : ℝ) / (p : ℝ)| := abs_sub _ _
    _ ≤ 2 * C / Real.log a + 2 * Real.log (N : ℝ) / a := by
        rw [abs_of_nonneg hbad_nn]; exact add_le_add htri1 hbad_le

theorem eventually_cell_and_band_masses (hM : mertensWindowStmt) {j : ℕ} (hj : 50 ≤ j)
    (B0 : ℝ) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∀ᶠ N : ℕ in atTop,
      NestedScales j N B0 η ∧
      (∀ b ∈ Finset.Icc 1 (Bk N 25), ∑ p ∈ Pblock N b, (1 : ℝ) / (p : ℝ) ≤ 2) ∧
      (∀ i : Fin 20, (1 - 3 * gVal j) * (wQ i : ℝ) * Real.log (Real.log (N : ℝ)) ≤ CellMass j N i ∧
        CellMass j N i ≤ Real.log (Real.log (N : ℝ))) := by
  obtain ⟨C, M, hC, hMert⟩ := hM
  have hj1 : 1 ≤ j := by omega
  have hg0 : 0 < gVal j := gVal_pos hj1
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl2 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have hwmin : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 20 => (wQ i : ℝ)) := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact_mod_cast wQ_pos i
  let w0 := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 20 => (wQ i : ℝ))
  have hw0_pos : 0 < w0 := hwmin
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Need: (2*log(L2) + 4) ≤ (gVal j * w0) * L2 eventually
  have hsmall_err : ∀ᶠ N : ℕ in atTop,
      2 * Real.log (Real.log (Real.log (N : ℝ))) + 6 ≤
        gVal j * w0 * Real.log (Real.log (N : ℝ)) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
      (show 0 < gVal j * w0 / 4 by positivity)
    filter_upwards [hl2.eventually h1, hl2.eventually_ge_atTop (max 2 (12 / (gVal j * w0)))] with N h hL2
    have hL2_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith [(le_max_left _ _).trans hL2]
    change ‖Real.log (Real.log (Real.log (N : ℝ)))‖ ≤ _ * ‖(Real.log (Real.log (N : ℝ))) ^ (1 : ℝ)‖ at h
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg (by linarith [(le_max_left _ _).trans hL2])),
      Real.norm_of_nonneg hL2_pos.le] at h
    have h6 : 6 ≤ (gVal j * w0 / 2) * Real.log (Real.log (N : ℝ)) := by
      have hge := (le_max_right _ _).trans hL2
      have := (div_le_iff₀ (show 0 < gVal j * w0 by positivity)).mp hge
      linarith
    linarith
  have hBk_strict : ∀ᶠ N : ℕ in atTop,
      Bk N 7 < Bk N 8 ∧ (∀ k ∈ Finset.Icc 7 24, Bk N k < Bk N (k + 1)) := by
    have hdmin : 0 < (Finset.Icc 7 24).inf' (by decide) (fun k => thetaK (k + 1) - thetaK k) := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      have := thetaK_mono (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      linarith
    let dm := (Finset.Icc 7 24).inf' (by decide) (fun k => thetaK (k + 1) - thetaK k)
    filter_upwards [hl2.eventually_ge_atTop (4 / dm), eventually_nested_scales hj1 B0 hη0 hη4] with N hL2 hS
    change 4 / dm ≤ Real.log (Real.log (N : ℝ)) at hL2
    have hstep : ∀ k ∈ Finset.Icc 7 24, Bk N k < Bk N (k + 1) := by
      intro k hk
      have hdm : dm ≤ thetaK (k + 1) - thetaK k := Finset.inf'_le _ hk
      have hL2_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith [hS.hL2_pos]
      have hLpos : 0 < Real.log (N : ℝ) := by linarith [hS.hL2]
      have hlam_pos : 0 < lamBase N := by linarith [hS.hlam1]
      have hdiff : 2 * Real.log 2 <
          Real.log ((Real.log (N : ℝ)) ^ (thetaK (k + 1)) / lamBase N) -
          Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) := by
        rw [Real.log_div (by positivity) hlam_pos.ne', Real.log_div (by positivity) hlam_pos.ne',
          Real.log_rpow hLpos, Real.log_rpow hLpos]
        have h1 : 4 ≤ dm * Real.log (Real.log (N : ℝ)) := by
          have := (div_le_iff₀ hdmin).mp hL2; linarith
        have h2 : dm * Real.log (Real.log (N : ℝ)) ≤ (thetaK (k + 1) - thetaK k) * Real.log (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hdm hL2_pos.le
        linarith [Real.log_two_lt_d9]
      have hfl1 : (Bk N k : ℝ) ≤ Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2 := by
        apply Nat.floor_le
        have hge := hS.hBk_ge k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        by_contra hneg; push Not at hneg
        have hz : Bk N k = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have := (Finset.mem_Icc.mp hk).1; omega
      have hfl2 : Real.log ((Real.log (N : ℝ)) ^ (thetaK (k + 1)) / lamBase N) / Real.log 2 <
          (Bk N (k + 1) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv : 2 < Real.log ((Real.log (N : ℝ)) ^ (thetaK (k + 1)) / lamBase N) / Real.log 2 -
          Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2 := by
        rw [← sub_div, lt_div_iff₀ hlog2_pos]; exact hdiff
      have hltR : (Bk N k : ℝ) < (Bk N (k + 1) : ℝ) := by linarith
      exact_mod_cast hltR
    exact ⟨hstep 7 (by decide), hstep⟩
  filter_upwards [eventually_nested_scales hj1 B0 hη0 hη4, hsmall_err, hBk_strict,
    hl2.eventually_ge_atTop (max (4 * C + 4) 10)] with N hS herr hBkS hL2big
  have hLpos : 0 < Real.log (N : ℝ) := by linarith [hS.hL2]
  have hL2pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith [hS.hL2_pos]
  have hlam_ge : 4 * C + 4 ≤ lamBase N := by
    have h1 : 4 * C + 4 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hL2big
    have h2 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
    unfold lamBase; nlinarith
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (lamBase N) := by
    have h1 := Real.add_one_le_exp (lamBase N); linarith [hS.hlam1]
  have h2L_le_exp : 2 * Real.log (N : ℝ) ≤ Real.exp (lamBase N) := by
    have hL2_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
    have h2l : Real.log 2 + Real.log (Real.log (N : ℝ)) ≤ lamBase N := by
      unfold lamBase; linarith [Real.log_two_lt_d9, sq_nonneg (Real.log (Real.log (N : ℝ)) - 2)]
    calc 2 * Real.log (N : ℝ) = Real.exp (Real.log 2 + Real.log (Real.log (N : ℝ))) := by
           rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hLpos]
      _ ≤ Real.exp (lamBase N) := Real.exp_le_exp.mpr h2l
  have herr_mert : ∀ a : ℝ, Real.exp (lamBase N) ≤ a →
      2 * C / Real.log a + 2 * Real.log (N : ℝ) / a ≤ 1 := by
    intro a ha
    have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
    have hloga : lamBase N ≤ Real.log a := by
      rw [← Real.log_exp (lamBase N)]; exact Real.log_le_log (Real.exp_pos _) ha
    have h1 : 2 * C / Real.log a ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith [hS.hlam1])]
      linarith [hlam_ge, hloga]
    have h2 : 2 * Real.log (N : ℝ) / a ≤ 1 / 2 := by
      -- wait: 2*L ≤ exp(lamBase) gives ≤ 1; actually let's use 4*L ≤ exp(lamBase)
      have h4l : Real.log 4 + Real.log (Real.log (N : ℝ)) ≤ lamBase N := by
        have hL2_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
        have hl4 : Real.log 4 < 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        unfold lamBase; nlinarith
      have h4 : 4 * Real.log (N : ℝ) ≤ a := by
        calc 4 * Real.log (N : ℝ) = Real.exp (Real.log 4 + Real.log (Real.log (N : ℝ))) := by
               rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hLpos]
          _ ≤ Real.exp (lamBase N) := Real.exp_le_exp.mpr h4l
          _ ≤ a := ha
      rw [div_le_iff₀ ha_pos]; linarith
    linarith
  have hPblock_le : ∀ b ∈ Finset.Icc 1 (Bk N 25), ∑ p ∈ Pblock N b, (1 : ℝ) / (p : ℝ) ≤ 2 := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hset : Pblock N b = (Finset.Icc 1 ⌊Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N)⌋₊).filter
        (fun p => Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (b - 1) : ℝ) * lamBase N) < (p : ℝ) ∧ ¬ (p ∣ N)) := by
      have h1 := biUnion_Pblock_eq (N := N) (a := b - 1) (b := b) hS.hlam1 (by omega)
      have hIcc : Finset.Icc (b - 1 + 1) b = {b} := by ext x; simp; omega
      rw [hIcc, Finset.singleton_biUnion] at h1
      exact h1
    rw [hset]
    let a := Real.exp (((2 : ℕ) ^ (b - 1) : ℝ) * lamBase N)
    let c := Real.exp (((2 : ℕ) ^ b : ℝ) * lamBase N)
    have hpow1 : (1 : ℝ) ≤ ((2 : ℕ) ^ (b - 1) : ℝ) := by exact_mod_cast Nat.one_le_pow (b - 1) 2 (by decide)
    have ha_ge : Real.exp (lamBase N) ≤ a :=
      Real.exp_le_exp.mpr (le_mul_of_one_le_left (by linarith [hS.hlam1]) hpow1)
    have hac : a ≤ c := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (by linarith [hS.hlam1]))
    have hm := mertens_interval hC hMert hS.hN2 (hexp_ge2.trans ha_ge) hac
    have hdiff_log : Real.log (Real.log c) - Real.log (Real.log a) = Real.log 2 := by
      dsimp [a, c]
      rw [Real.log_exp, Real.log_exp,
        Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
        Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
        Real.log_pow, Real.log_pow]
      have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb1, Nat.cast_one]
      rw [hb_cast]; ring
    have hm1 := (abs_sub_le_iff.mp hm).1
    rw [hdiff_log] at hm1
    have herr1 := herr_mert a ha_ge
    have hle1 : (∑ p ∈ (Finset.Icc 1 ⌊c⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
        (1 : ℝ) / (p : ℝ)) - Real.log 2 ≤ 1 := hm1.trans herr1
    dsimp only [a, c] at hle1
    linarith [hle1, Real.log_two_lt_d9]
  have hCell : ∀ i : Fin 20,
      (1 - 3 * gVal j) * (wQ i : ℝ) * Real.log (Real.log (N : ℝ)) ≤ CellMass j N i ∧
      CellMass j N i ≤ Real.log (Real.log (N : ℝ)) := by
    have hBk_lo : ∀ k ∈ Finset.Icc 7 25,
        thetaK k * Real.log (Real.log (N : ℝ)) - 2 * Real.log (Real.log (Real.log (N : ℝ))) - Real.log 2 ≤
          (Bk N k : ℝ) * Real.log 2 := by
      intro k hk
      have hfl : Real.log ((Real.log (N : ℝ)) ^ (thetaK k) / lamBase N) / Real.log 2 < (Bk N k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hmul := (div_lt_iff₀ hlog2_pos).mp hfl
      rw [Real.log_div (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
        Real.log_rpow hLpos, lamBase, Real.log_pow] at hmul
      push_cast at hmul
      linarith
    have hBk_hi : ∀ k ∈ Finset.Icc 7 25,
        (Bk N k : ℝ) * Real.log 2 ≤
          thetaK k * Real.log (Real.log (N : ℝ)) - 2 * Real.log (Real.log (Real.log (N : ℝ))) := by
      intro k hk
      have hlog := Real.log_le_log (mul_pos (by positivity) (by linarith [hS.hlam1])) (hS.hBk_upper k hk)
      rw [Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
        Real.log_pow, Nat.cast_ofNat, Real.log_rpow hLpos, lamBase, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    intro i
    have hw_ge : w0 ≤ (wQ i : ℝ) := Finset.inf'_le (fun i : Fin 20 => (wQ i : ℝ)) (Finset.mem_univ i)
    have hwi_pos : 0 < (wQ i : ℝ) := by exact_mod_cast wQ_pos i
    have hwi_le1 : (wQ i : ℝ) ≤ 1 := by
      have h1 : wQ i ≤ ∑ x : Fin 20, wQ x := Finset.single_le_sum (fun x _ => wQ_nonneg x) (Finset.mem_univ i)
      rw [sum_wQ] at h1; exact_mod_cast h1
    by_cases hi0 : i.val = 0
    · have hCell_eq : Cell j N i =
          (Finset.Icc 1 ⌊Real.exp (((2 : ℕ) ^ (Bk N 7) : ℝ) * lamBase N)⌋₊).filter (fun p =>
            Nat.Prime p ∧ Real.exp (lamBase N) < (p : ℝ) ∧ ¬ (p ∣ N)) := by
        unfold Cell CellIdx
        rw [ite_eq_left (by omega : i.val < 19), ite_eq_left hi0]
        simpa using biUnion_Pblock_eq (N := N) (a := 0) (b := Bk N 7) hS.hlam1
          (by have := hS.hBk_ge 7 (by decide); omega)
      have hwi_eq : (wQ i : ℝ) = thetaK 7 := by
        unfold wQ thetaK; simp [hi0]
      let a := Real.exp (lamBase N)
      let b := Real.exp (((2 : ℕ) ^ (Bk N 7) : ℝ) * lamBase N)
      have hab : a ≤ b := Real.exp_le_exp.mpr (le_mul_of_one_le_left (by linarith [hS.hlam1])
        (by exact_mod_cast Nat.one_le_pow (Bk N 7) 2 (by decide)))
      have hm := mertens_interval hC hMert hS.hN2 hexp_ge2 hab
      have hlog_diff : Real.log (Real.log b) - Real.log (Real.log a) = (Bk N 7 : ℝ) * Real.log 2 := by
        dsimp [a, b]
        rw [Real.log_exp, Real.log_exp, Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
          Real.log_pow]
        ring
      rw [CellMass, hCell_eq]
      have hm1 := (abs_sub_le_iff.mp hm).1
      have hm2 := (abs_sub_le_iff.mp hm).2
      rw [hlog_diff] at hm1 hm2
      have he1 := herr_mert a le_rfl
      have hup1 : (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
          (1 : ℝ) / (p : ℝ)) - (Bk N 7 : ℝ) * Real.log 2 ≤ 1 := hm1.trans he1
      have hdn1 : (Bk N 7 : ℝ) * Real.log 2 -
          (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
          (1 : ℝ) / (p : ℝ)) ≤ 1 := by linarith
      dsimp only [a, b] at hup1 hdn1
      have hlo7 := hBk_lo 7 (by decide)
      have hhi7 := hBk_hi 7 (by decide)
      have hlogL2_nn : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
        Real.log_nonneg (by linarith [hS.hL2_pos])
      have hθ7_le : thetaK 7 ≤ 1 / 2 := (thetaK_lt_bound (by decide) (by decide)).le.trans (by norm_num)
      have hL2_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
      constructor
      · rw [hwi_eq]
        have herr' : 2 * Real.log (Real.log (Real.log (N : ℝ))) + 6 ≤
            gVal j * thetaK 7 * Real.log (Real.log (N : ℝ)) :=
          herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwi_eq ▸ hw_ge) hg0.le) hL2pos.le)
        have hθ7_pos : 0 < thetaK 7 := thetaK_pos (by decide) (by decide)
        have hmul0 : 0 ≤ gVal j * thetaK 7 * Real.log (Real.log (N : ℝ)) := by positivity
        linarith only [Real.log_two_lt_d9, hdn1, hlo7, herr', hmul0]
      · have hθL2 : thetaK 7 * Real.log (Real.log (N : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hθ7_le hL2pos.le
        linarith only [hup1, hhi7, hlogL2_nn, hθL2, hL2_10]
    · by_cases hi19 : i.val < 19
      · have hCell_eq : Cell j N i =
            (Finset.Icc 1 ⌊Real.exp (((2 : ℕ) ^ (Bk N (i.val + 7)) : ℝ) * lamBase N)⌋₊).filter (fun p =>
              Nat.Prime p ∧ Real.exp (((2 : ℕ) ^ (Bk N (i.val + 6)) : ℝ) * lamBase N) < (p : ℝ) ∧ ¬ (p ∣ N)) := by
          unfold Cell CellIdx
          rw [ite_eq_left hi19, ite_eq_right hi0]
          exact biUnion_Pblock_eq (N := N) (a := Bk N (i.val + 6)) (b := Bk N (i.val + 7)) hS.hlam1
            (hBkS.2 (i.val + 6) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hwi_eq : (wQ i : ℝ) = thetaK (i.val + 7) - thetaK (i.val + 6) := by
          unfold wQ thetaK; simp [hi0, hi19]
        let a := Real.exp (((2 : ℕ) ^ (Bk N (i.val + 6)) : ℝ) * lamBase N)
        let b := Real.exp (((2 : ℕ) ^ (Bk N (i.val + 7)) : ℝ) * lamBase N)
        have ha_ge : Real.exp (lamBase N) ≤ a := Real.exp_le_exp.mpr
          (le_mul_of_one_le_left (by linarith [hS.hlam1]) (by exact_mod_cast Nat.one_le_pow _ 2 (by decide)))
        have hpow_ab : ((2 : ℕ) ^ (Bk N (i.val + 6)) : ℝ) ≤ ((2 : ℕ) ^ (Bk N (i.val + 7)) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
            (hBkS.2 (i.val + 6) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le
        have hab : a ≤ b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpow_ab (by linarith [hS.hlam1]))
        have hm := mertens_interval hC hMert hS.hN2 (hexp_ge2.trans ha_ge) hab
        have hlog_diff : Real.log (Real.log b) - Real.log (Real.log a) =
            ((Bk N (i.val + 7) : ℝ) - (Bk N (i.val + 6) : ℝ)) * Real.log 2 := by
          dsimp [a, b]
          rw [Real.log_exp, Real.log_exp,
            Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
            Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
            Real.log_pow, Real.log_pow]
          ring
        rw [CellMass, hCell_eq]
        have hm1 := (abs_sub_le_iff.mp hm).1
        have hm2 := (abs_sub_le_iff.mp hm).2
        rw [hlog_diff] at hm1 hm2
        have he1 := herr_mert a ha_ge
        have hup1 : (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
            (1 : ℝ) / (p : ℝ)) - ((Bk N (i.val + 7) : ℝ) - (Bk N (i.val + 6) : ℝ)) * Real.log 2 ≤ 1 :=
          hm1.trans he1
        have hdn1 : ((Bk N (i.val + 7) : ℝ) - (Bk N (i.val + 6) : ℝ)) * Real.log 2 -
            (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
            (1 : ℝ) / (p : ℝ)) ≤ 1 := by linarith
        dsimp only [a, b] at hup1 hdn1
        have hlo_hi := hBk_lo (i.val + 7) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hhi_hi := hBk_hi (i.val + 7) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hlo_lo := hBk_lo (i.val + 6) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hhi_lo := hBk_hi (i.val + 6) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hlogL2_nn : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
          Real.log_nonneg (by linarith [hS.hL2_pos])
        have herr' : 2 * Real.log (Real.log (Real.log (N : ℝ))) + 6 ≤
            gVal j * (wQ i : ℝ) * Real.log (Real.log (N : ℝ)) :=
          herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge hg0.le) hL2pos.le)
        constructor
        · rw [hwi_eq] at herr' ⊢
          have hmul0 : 0 ≤ gVal j * (thetaK (i.val + 7) - thetaK (i.val + 6)) * Real.log (Real.log (N : ℝ)) := by
            have : 0 < thetaK (i.val + 7) - thetaK (i.val + 6) := by rw [← hwi_eq]; exact hwi_pos
            positivity
          linarith only [Real.log_two_lt_d9, hdn1, hlo_hi, hhi_lo, herr', hlogL2_nn, hmul0]
        · have hsub1 : thetaK (i.val + 7) - thetaK (i.val + 6) ≤ 1 / 2 := by
            have hstep : ∀ d m : ℕ, 7 ≤ m → m + d ≤ 25 → thetaK m ≤ thetaK (m + d) := by
              intro d; induction d with
              | zero => intro m _ _; simp
              | succ r ih =>
                intro m hm1 hm2
                rw [← Nat.add_assoc]
                exact (ih m hm1 (by omega)).trans (thetaK_mono (by omega) (by omega)).le
            have hlt : thetaK (i.val + 7) ≤ thetaK 25 := by
              have h := hstep (25 - (i.val + 7)) (i.val + 7) (by omega) (by omega)
              rwa [Nat.add_sub_of_le (by omega)] at h
            have hp6 := thetaK_pos (by omega : 7 ≤ i.val + 6) (by omega : i.val + 6 ≤ 25)
            linarith [thetaK_25_lt_half]
          have hL2_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
          have hmul_sub : (thetaK (i.val + 7) - thetaK (i.val + 6)) * Real.log (Real.log (N : ℝ)) ≤
              (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub1 hL2pos.le
          linarith only [Real.log_two_lt_d9, hup1, hhi_hi, hlo_lo, hmul_sub, hL2_10]
      · -- Cell 19: (exp(2^(Bk 25) * lamBase), Zcut j N]
        have hi_eq : i.val = 19 := by omega
        have hwi_eq : (wQ i : ℝ) = 1 - thetaK 25 := by
          unfold wQ thetaK; simp [hi0, hi19]
        let a := Real.exp (((2 : ℕ) ^ (Bk N 25) : ℝ) * lamBase N)
        let b := (Zcut j N : ℝ)
        have ha_ge : Real.exp (lamBase N) ≤ a := Real.exp_le_exp.mpr
          (le_mul_of_one_le_left (by linarith [hS.hlam1]) (by exact_mod_cast Nat.one_le_pow _ 2 (by decide)))
        have hab : a ≤ b := calc
          a ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := hS.hBk_half
          _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hLpos.le (1 / 2 : ℝ)])
          _ ≤ b := hS.hA_Z
        have hCell_eq : Cell j N i =
            (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ (p ∣ N)) := by
          unfold Cell; rw [ite_eq_right hi19]
          dsimp [b]; rw [Nat.floor_natCast]
          ext p; simp only [Finset.mem_filter]; tauto
        have hm := mertens_interval hC hMert hS.hN2 (hexp_ge2.trans ha_ge) hab
        have hlog_b_lo : (Real.log (N : ℝ)) ^ (zetaVal j) - 1 ≤ Real.log b := by
          have hfl := Nat.lt_floor_add_one (Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)))
          have hb_ge : Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j) - 1) ≤ b := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hge2 : (2 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) := by
              have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (zetaVal j) :=
                Real.one_le_rpow (by linarith [hS.hL2]) (by linarith [(zetaVal_bounds hj1).1])
              exact he1.trans (Real.exp_le_exp.mpr h1)
            have hhalf : Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) / Real.exp 1 ≤
                Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) - 1 := by
              rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
            rw [Real.exp_sub]
            exact hhalf.trans (by dsimp [b, Zcut]; linarith)
          rw [← Real.log_exp ((Real.log (N : ℝ)) ^ (zetaVal j) - 1)]
          exact Real.log_le_log (Real.exp_pos _) hb_ge
        have hlog_b_hi : Real.log b ≤ (Real.log (N : ℝ)) ^ (zetaVal j) := by
          have hb_le : b ≤ Real.exp ((Real.log (N : ℝ)) ^ (zetaVal j)) := Nat.floor_le (Real.exp_pos _).le
          rw [← Real.log_exp ((Real.log (N : ℝ)) ^ (zetaVal j))]
          exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (ha_ge.trans hab)) hb_le
        have hloglog_b_lo : zetaVal j * Real.log (Real.log (N : ℝ)) - 1 ≤ Real.log (Real.log b) := by
          have hLζ : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (zetaVal j) := by
            have h1 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (99 / 100 : ℝ) := by
              have h4 : (4 : ℝ) ^ (99 / 100 : ℝ) ≤ (Real.log (N : ℝ)) ^ (99 / 100 : ℝ) := by
                have hL4 : 4 ≤ Real.log (N : ℝ) := by
                  have h10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
                  have := Real.add_one_le_exp (Real.log (Real.log (N : ℝ)))
                  rw [Real.exp_log hLpos] at this; linarith
                exact Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
              have h42 : (2 : ℝ) ≤ (4 : ℝ) ^ (99 / 100 : ℝ) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
                simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2 * (99 / 100))
              exact h42.trans h4
            exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hS.hL2]) (zetaVal_bounds hj1).1.le)
          have hhalf : (Real.log (N : ℝ)) ^ (zetaVal j) / Real.exp 1 ≤ Real.log b := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h1 : (Real.log (N : ℝ)) ^ (zetaVal j) / Real.exp 1 ≤ (Real.log (N : ℝ)) ^ (zetaVal j) - 1 := by
              rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
            exact h1.trans hlog_b_lo
          have hlog2 := Real.log_le_log (by positivity) hhalf
          rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hLpos] at hlog2
          exact hlog2
        have hloglog_b_hi : Real.log (Real.log b) ≤ zetaVal j * Real.log (Real.log (N : ℝ)) := by
          have hb_pos : 0 < Real.log b := by
            have := Real.log_pos (by linarith [hexp_ge2, ha_ge, hab] : (1 : ℝ) < b); exact this
          have h := Real.log_le_log hb_pos hlog_b_hi
          rwa [Real.log_rpow hLpos] at h
        have hloglog_a : Real.log (Real.log a) = (Bk N 25 : ℝ) * Real.log 2 + Real.log (lamBase N) := by
          dsimp [a]
          rw [Real.log_exp, Real.log_mul (by positivity) (by linarith [hS.hlam1] : lamBase N ≠ 0),
            Real.log_pow]
        have hlog_lam : Real.log (lamBase N) = 2 * Real.log (Real.log (Real.log (N : ℝ))) := by
          unfold lamBase; rw [Real.log_pow]; push_cast; rfl
        have hloglog_a_hi : Real.log (Real.log a) ≤ thetaK 25 * Real.log (Real.log (N : ℝ)) := by
          rw [hloglog_a, hlog_lam]; linarith [hBk_hi 25 (by decide)]
        have hloglog_a_lo : thetaK 25 * Real.log (Real.log (N : ℝ)) - Real.log 2 ≤ Real.log (Real.log a) := by
          rw [hloglog_a, hlog_lam]; linarith [hBk_lo 25 (by decide)]
        rw [CellMass, hCell_eq]
        have hm1 := (abs_sub_le_iff.mp hm).1
        have hm2 := (abs_sub_le_iff.mp hm).2
        have he1 := herr_mert a ha_ge
        have hup1 : (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
            (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log b) - Real.log (Real.log a)) ≤ 1 := hm1.trans he1
        have hdn1 : (Real.log (Real.log b) - Real.log (Real.log a)) -
            (∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ ¬ p ∣ N),
            (1 : ℝ) / (p : ℝ)) ≤ 1 := by linarith
        have hlogL2_nn : 0 ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
          Real.log_nonneg (by linarith [hS.hL2_pos])
        have herr' : 2 * Real.log (Real.log (Real.log (N : ℝ))) + 6 ≤
            gVal j * (wQ i : ℝ) * Real.log (Real.log (N : ℝ)) :=
          herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge hg0.le) hL2pos.le)
        constructor
        · have h12 : (1 / 2 : ℝ) ≤ 1 - thetaK 25 := by linarith [thetaK_25_lt_half]
          have hzeta_sub : (1 - 2 * gVal j) * (1 - thetaK 25) ≤ zetaVal j - thetaK 25 := by
            unfold zetaVal
            have hg0' : 0 ≤ gVal j := hg0.le
            nlinarith only [h12, hg0']
          have hzeta_L2 : (1 - 2 * gVal j) * (1 - thetaK 25) * Real.log (Real.log (N : ℝ)) ≤
              (zetaVal j - thetaK 25) * Real.log (Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hzeta_sub hL2pos.le
          rw [hwi_eq] at herr' ⊢
          linarith only [hloglog_b_lo, hloglog_a_hi, hzeta_L2, hdn1, herr', hlogL2_nn]
        · have hθ25_ge : (1 / 4 : ℝ) ≤ thetaK 25 := by rw [thetaK_eq]; norm_num
          have hL2_10 : 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hL2big
          have hζ1 := (zetaVal_bounds hj1).2
          have hsub_le : (zetaVal j - thetaK 25) * Real.log (Real.log (N : ℝ)) ≤
              (3 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hL2pos.le
          linarith only [hloglog_b_hi, hloglog_a_lo, hup1, hsub_le, Real.log_two_lt_d9, hL2_10]
  exact ⟨hS, hPblock_le, hCell⟩

/-! ### 3. Bad-tuple subtraction and mapping separated tuples into `EJtr` -/

lemma sum_inv_sq_le_one (M : ℕ) : ∑ p ∈ Finset.Icc 2 M, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  induction M with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsub : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ p ∈ Finset.Icc 2 m, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) = 1 - (1 : ℝ) / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; simp
          · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
            have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ihr hr1]
            push_cast; ring
      have hterm : ∀ p ∈ Finset.Icc 2 (k + 1),
          (1 : ℝ) / (p : ℝ) ^ 2 ≤ (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (p : ℝ) := by linarith
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc ∑ p ∈ Finset.Icc 2 (k + 1), (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ p ∈ Finset.Icc 2 (k + 1), ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := htele (k + 1) (by omega)
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity]

lemma bad_tuples_bound {j N n : ℕ} {B0 η : ℝ} (hS : NestedScales j N B0 η) (hn : 2 ≤ n)
    (hPb : ∀ b ∈ Finset.Icc 1 (Bk N 25), ∑ p ∈ Pblock N b, (1 : ℝ) / (p : ℝ) ≤ 2)
    (hCell_ub : ∀ i : Fin 20, CellMass j N i ≤ Real.log (Real.log (N : ℝ)))
    (c : Fin n → Fin 20) :
    ∑ f ∈ (Tuples j N c).filter (fun f => ¬ sepTuple N f), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) ≤
      (n : ℝ) ^ 2 * (20 * (Bk N 25 : ℝ) + 1) * (Real.log (Real.log (N : ℝ))) ^ (n - 2) := by
  let L2 := Real.log (Real.log (N : ℝ))
  have hL2_nn : 0 ≤ L2 := by dsimp [L2]; linarith [hS.hL2_pos]
  let badPair (u₁ u₂ : Fin n) (f : Fin n → ℕ) : Prop :=
    f u₁ = f u₂ ∨ ∃ b₁ ∈ Finset.Icc 1 (Bk N 25), ∃ b₂ ∈ Finset.Icc 1 (Bk N 25),
      f u₁ ∈ Pblock N b₁ ∧ f u₂ ∈ Pblock N b₂ ∧ ¬ (3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁)
  let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter (fun t => t.1 ≠ t.2)
  have hcov : (Tuples j N c).filter (fun f => ¬ sepTuple N f) ⊆
      pairs.biUnion (fun t => (Tuples j N c).filter (badPair t.1 t.2)) := by
    intro f hf
    obtain ⟨hfT, hnot⟩ := Finset.mem_filter.mp hf
    unfold sepTuple at hnot
    by_cases hinj : Function.Injective f
    · have h2 : ¬ ∀ u₁ u₂ : Fin n, u₁ ≠ u₂ →
          ∀ b₁ ∈ Finset.Icc 1 (Bk N 25), ∀ b₂ ∈ Finset.Icc 1 (Bk N 25),
            f u₁ ∈ Pblock N b₁ → f u₂ ∈ Pblock N b₂ → 3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁ :=
        fun h => hnot ⟨hinj, h⟩
      push Not at h2
      obtain ⟨u₁, u₂, hne, b₁, hb₁, b₂, hb₂, hp₁, hp₂, hclose⟩ := h2
      exact Finset.mem_biUnion.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hfT, Or.inr ⟨b₁, hb₁, b₂, hb₂, hp₁, hp₂, fun h => by omega⟩⟩⟩
    · unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨u₁, u₂, heq, hne⟩ := hinj
      exact Finset.mem_biUnion.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hfT, Or.inl heq⟩⟩
  have hpair_bound : ∀ t ∈ pairs,
      ∑ f ∈ (Tuples j N c).filter (badPair t.1 t.2), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) ≤
        (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2) := by
    intro ⟨u₁, u₂⟩ ht
    have hne : u₁ ≠ u₂ := (Finset.mem_filter.mp ht).2
    let R : Finset (Fin n) := (Finset.univ.erase u₁).erase u₂
    have hRcard : R.card = n - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin]
      omega
    have hrest : ∑ g ∈ Fintype.piFinset (fun u : R => Cell j N (c u.val)),
          ∏ u : R, (1 : ℝ) / (g u : ℝ) ≤ L2 ^ (n - 2) := by
      rw [← Finset.prod_univ_sum (t := fun u : R => Cell j N (c u.val)) (f := fun _ p => (1 : ℝ) / (p : ℝ))]
      calc ∏ u : R, CellMass j N (c u.val)
          ≤ ∏ _u : R, L2 := Finset.prod_le_prod₀
            (fun u _ => Finset.sum_nonneg fun _ _ => by positivity) (fun u _ => hCell_ub (c u.val))
        _ = L2 ^ R.card := by simp
        _ = L2 ^ (n - 2) := by rw [hRcard]
    let Q := ((Cell j N (c u₁)) ×ˢ (Cell j N (c u₂))).filter (fun pq =>
      pq.1 = pq.2 ∨ ∃ b₁ ∈ Finset.Icc 1 (Bk N 25), ∃ b₂ ∈ Finset.Icc 1 (Bk N 25),
        pq.1 ∈ Pblock N b₁ ∧ pq.2 ∈ Pblock N b₂ ∧ ¬ (3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁))
    have hQ_bound : ∑ pq ∈ Q, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) ≤
        20 * (Bk N 25 : ℝ) + 1 := by
      let Q1 := ((Cell j N (c u₁)) ×ˢ (Cell j N (c u₂))).filter (fun pq => pq.1 = pq.2)
      let Q2 := ((Cell j N (c u₁)) ×ˢ (Cell j N (c u₂))).filter (fun pq =>
        ∃ b₁ ∈ Finset.Icc 1 (Bk N 25), ∃ b₂ ∈ Finset.Icc 1 (Bk N 25),
          pq.1 ∈ Pblock N b₁ ∧ pq.2 ∈ Pblock N b₂ ∧ ¬ (3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁))
      have hQsub : Q ⊆ Q1 ∪ Q2 := by
        intro pq hpq
        simp only [Q, Q1, Q2, Finset.mem_union, Finset.mem_filter] at hpq ⊢
        rcases hpq.2 with h1 | h2
        · exact Or.inl ⟨hpq.1, h1⟩
        · exact Or.inr ⟨hpq.1, h2⟩
      have hQ1 : ∑ pq ∈ Q1, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) ≤ 1 := by
        have hsub1 : Q1 ⊆ (Finset.Icc 2 (Zcut j N)).image (fun p => (p, p)) := by
          intro pq hpq
          obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hpq
          have hp := Cell_mem_props hS (Finset.mem_product.mp hmem).1
          exact Finset.mem_image.mpr ⟨pq.1, Finset.mem_Icc.mpr ⟨hp.1.two_le, hp.2.2.1⟩, Prod.ext rfl heq⟩
        calc ∑ pq ∈ Q1, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))
            ≤ ∑ pq ∈ (Finset.Icc 2 (Zcut j N)).image (fun p => (p, p)),
                (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
          _ ≤ ∑ p ∈ Finset.Icc 2 (Zcut j N), (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
              refine le_of_eq (Finset.sum_congr rfl fun p _ => by ring)
          _ ≤ 1 := sum_inv_sq_le_one (Zcut j N)
      have hQ2 : ∑ pq ∈ Q2, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) ≤ 20 * (Bk N 25 : ℝ) := by
        let B := Finset.Icc 1 (Bk N 25)
        let closePairs := (B ×ˢ B).filter (fun bb => ¬ (3 ≤ bb.1 - bb.2 ∨ 3 ≤ bb.2 - bb.1))
        have hsub2 : Q2 ⊆ closePairs.biUnion (fun bb => Pblock N bb.1 ×ˢ Pblock N bb.2) := by
          intro pq hpq
          simp only [Q2, Finset.mem_filter] at hpq
          obtain ⟨_, b₁, hb₁, b₂, hb₂, hp₁, hp₂, hcl⟩ := hpq
          exact Finset.mem_biUnion.mpr ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, hcl⟩,
            Finset.mem_product.mpr ⟨hp₁, hp₂⟩⟩
        have hcp_card : (closePairs.card : ℝ) ≤ 5 * (Bk N 25 : ℝ) := by
          have hsubB : closePairs ⊆ B.biUnion (fun b₁ => (Finset.Icc (b₁ - 2) (b₁ + 2)).image (fun b₂ => (b₁, b₂))) := by
            intro ⟨b₁, b₂⟩ hbb
            obtain ⟨hmem, hcl⟩ := Finset.mem_filter.mp hbb
            obtain ⟨hb₁, _⟩ := Finset.mem_product.mp hmem
            exact Finset.mem_biUnion.mpr ⟨b₁, hb₁, Finset.mem_image.mpr
              ⟨b₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
          have hc : closePairs.card ≤ 5 * Bk N 25 := by
            calc closePairs.card
                ≤ (B.biUnion (fun b₁ => (Finset.Icc (b₁ - 2) (b₁ + 2)).image (fun b₂ => (b₁, b₂)))).card :=
                  Finset.card_le_card hsubB
              _ ≤ ∑ b₁ ∈ B, ((Finset.Icc (b₁ - 2) (b₁ + 2)).image (fun b₂ => (b₁, b₂))).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _b₁ ∈ B, 5 := Finset.sum_le_sum fun b₁ _ =>
                  Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
              _ = 5 * Bk N 25 := by rw [Finset.sum_const, Nat.card_Icc]; simp; ring
          exact_mod_cast hc
        calc ∑ pq ∈ Q2, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))
            ≤ ∑ pq ∈ closePairs.biUnion (fun bb => Pblock N bb.1 ×ˢ Pblock N bb.2),
                (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
          _ ≤ ∑ bb ∈ closePairs, ∑ pq ∈ Pblock N bb.1 ×ˢ Pblock N bb.2,
                (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) :=
              sum_biUnion_le_nonneg (fun _ => by positivity)
          _ ≤ ∑ _bb ∈ closePairs, (4 : ℝ) := by
              refine Finset.sum_le_sum fun bb hbb => ?_
              obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hbb).1
              rw [Finset.sum_product]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              have h1 := hPb bb.1 hb1; have h2 := hPb bb.2 hb2
              have hn1 : 0 ≤ ∑ p ∈ Pblock N bb.1, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
              have hn2 : 0 ≤ ∑ p ∈ Pblock N bb.2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
              nlinarith
          _ = (closePairs.card : ℝ) * 4 := by simp
          _ ≤ (5 * (Bk N 25 : ℝ)) * 4 := mul_le_mul_of_nonneg_right hcp_card (by norm_num)
          _ = 20 * (Bk N 25 : ℝ) := by ring
      calc ∑ pq ∈ Q, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))
          ≤ ∑ pq ∈ Q1 ∪ Q2, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun _ _ _ => by positivity)
        _ ≤ (∑ pq ∈ Q1, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))) +
            (∑ pq ∈ Q2, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))) :=
            sum_union_le_nonneg (fun _ _ => by positivity)
        _ ≤ 1 + 20 * (Bk N 25 : ℝ) := add_le_add hQ1 hQ2
        _ = 20 * (Bk N 25 : ℝ) + 1 := by ring
    -- Factor sum over (Tuples.filter (badPair u₁ u₂)) as (sum over Q) * (sum over R)
    let split : (Fin n → ℕ) → (ℕ × ℕ) × (R → ℕ) := fun f => ((f u₁, f u₂), fun u => f u.val)
    have hsplit_inj : Set.InjOn split (((Tuples j N c).filter (badPair u₁ u₂) : Finset (Fin n → ℕ)) : Set (Fin n → ℕ)) := by
      intro f₁ _ f₂ _ heq
      have h1 := congrArg (fun z => z.1.1) heq
      have h2 := congrArg (fun z => z.1.2) heq
      have h3 := congrArg Prod.snd heq
      ext u
      by_cases hu1 : u = u₁
      · subst hu1; exact h1
      · by_cases hu2 : u = u₂
        · subst hu2; exact h2
        · have huR : u ∈ R := Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ u⟩⟩
          exact congrFun h3 ⟨u, huR⟩
    have hsplit_mem : ∀ f ∈ (Tuples j N c).filter (badPair u₁ u₂),
        split f ∈ Q ×ˢ Fintype.piFinset (fun u : R => Cell j N (c u.val)) := by
      intro f hf
      obtain ⟨hfT, hbp⟩ := Finset.mem_filter.mp hf
      have hf' := Fintype.mem_piFinset.mp hfT
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hf' u₁, hf' u₂⟩, hbp⟩,
        Fintype.mem_piFinset.mpr fun u => hf' u.val⟩
    have hprod_split : ∀ f : Fin n → ℕ,
        (∏ u : Fin n, (1 : ℝ) / (f u : ℝ)) =
          ((1 : ℝ) / (f u₁ : ℝ) * ((1 : ℝ) / (f u₂ : ℝ))) * ∏ u : R, (1 : ℝ) / (f u.val : ℝ) := by
      intro f
      have h1 := Finset.mul_prod_erase Finset.univ (fun u : Fin n => (1 : ℝ) / (f u : ℝ)) (Finset.mem_univ u₁)
      have hu2_mem : u₂ ∈ Finset.univ.erase u₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩
      have h2 := Finset.mul_prod_erase (Finset.univ.erase u₁) (fun u : Fin n => (1 : ℝ) / (f u : ℝ)) hu2_mem
      rw [Finset.prod_coe_sort R (fun u => (1 : ℝ) / (f u : ℝ))]
      dsimp only [R]
      rw [mul_assoc, h2, h1]
    let term : (ℕ × ℕ) × (R → ℕ) → ℝ := fun z =>
      ((1 : ℝ) / (z.1.1 : ℝ) * ((1 : ℝ) / (z.1.2 : ℝ))) * ∏ u : R, (1 : ℝ) / (z.2 u : ℝ)
    calc ∑ f ∈ (Tuples j N c).filter (badPair u₁ u₂), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ)
        = ∑ f ∈ (Tuples j N c).filter (badPair u₁ u₂), term (split f) :=
          Finset.sum_congr rfl fun f _ => hprod_split f
      _ = ∑ z ∈ ((Tuples j N c).filter (badPair u₁ u₂)).image split, term z :=
          (Finset.sum_image (f := term) hsplit_inj).symm
      _ ≤ ∑ z ∈ Q ×ˢ Fintype.piFinset (fun u : R => Cell j N (c u.val)), term z :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz; exact hsplit_mem f hf)
            (fun _ _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      _ = (∑ pq ∈ Q, (1 : ℝ) / (pq.1 : ℝ) * ((1 : ℝ) / (pq.2 : ℝ))) *
            (∑ g ∈ Fintype.piFinset (fun u : R => Cell j N (c u.val)), ∏ u : R, (1 : ℝ) / (g u : ℝ)) := by
          dsimp only [term]
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2) :=
          mul_le_mul hQ_bound hrest (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            (by positivity)
  have hpairs_card : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : pairs.card ≤ n * n := by
      calc pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).card :=
             Finset.card_le_card (Finset.filter_subset _ _)
        _ = n * n := by simp
    have h2 : (pairs.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
    simpa [sq] using h2
  calc ∑ f ∈ (Tuples j N c).filter (fun f => ¬ sepTuple N f), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ)
      ≤ ∑ f ∈ pairs.biUnion (fun t => (Tuples j N c).filter (badPair t.1 t.2)),
          ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ t ∈ pairs, ∑ f ∈ (Tuples j N c).filter (badPair t.1 t.2), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) :=
        sum_biUnion_le_nonneg (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ _t ∈ pairs, (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2) := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ℝ) * ((20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2)) := by simp
    _ ≤ (n : ℝ) ^ 2 * ((20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2)) :=
        mul_le_mul_of_nonneg_right hpairs_card (by positivity)
    _ = (n : ℝ) ^ 2 * (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2) := by ring

lemma gsB_eq_orderEmb_of_sep {H : Finset ℕ} (_hpos : ∀ x ∈ H, 1 ≤ x)
    (hsep : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → 3 ≤ a - b ∨ 3 ≤ b - a) :
    ∀ t (ht : t < H.card), gsB H t = H.orderEmbOfFin rfl ⟨t, ht⟩ := by
  let e : Fin H.card ↪o ℕ := H.orderEmbOfFin rfl
  have he_mem : ∀ u : Fin H.card, e u ∈ H := fun u => Finset.orderEmbOfFin_mem H rfl u
  have he_range : ∀ x ∈ H, ∃ u : Fin H.card, e u = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  intro t
  induction t with
  | zero =>
    intro h0
    change sInf {h : ℕ | h ∈ H} = e ⟨0, h0⟩
    apply le_antisymm
    · exact Nat.sInf_le (he_mem ⟨0, h0⟩)
    · apply le_csInf ⟨e ⟨0, h0⟩, he_mem ⟨0, h0⟩⟩
      intro h hh
      obtain ⟨u, rfl⟩ := he_range h hh
      exact e.monotone (Nat.zero_le u.val)
  | succ m ih =>
    intro hm1
    have ihm : gsB H m = e ⟨m, by omega⟩ := ih (by omega)
    change sInf {h : ℕ | h ∈ H ∧ gsB H m + 3 ≤ h} = e ⟨m + 1, hm1⟩
    rw [ihm]
    have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm1⟩ := e.strictMono (by simp)
    have hgap : e ⟨m, by omega⟩ + 3 ≤ e ⟨m + 1, hm1⟩ := by
      rcases hsep _ (he_mem ⟨m, by omega⟩) _ (he_mem ⟨m + 1, hm1⟩) hlt.ne with h1 | h2 <;> omega
    apply le_antisymm
    · exact Nat.sInf_le ⟨he_mem ⟨m + 1, hm1⟩, hgap⟩
    · apply le_csInf (⟨e ⟨m + 1, hm1⟩, ⟨he_mem ⟨m + 1, hm1⟩, hgap⟩⟩ :
        {h : ℕ | h ∈ H ∧ e ⟨m, by omega⟩ + 3 ≤ h}.Nonempty)
      rintro h ⟨hh, hge⟩
      obtain ⟨u, rfl⟩ := he_range h hh
      have hgt : e ⟨m, by omega⟩ < e u := by omega
      have hu : m < u.val := by
        by_contra hle; push Not at hle
        exact hgt.not_ge (e.monotone (show u ≤ ⟨m, by omega⟩ from hle))
      exact e.monotone (show (⟨m + 1, hm1⟩ : Fin H.card) ≤ u from hu)

lemma sepTuple_mem_EJtr {j N : ℕ} {B0 η : ℝ} (hj : 50 ≤ j) (hS : NestedScales j N B0 η)
    {c : Fin (j - 1) → Fin 20} (hc : isGoodAssign (j - 1) c)
    {f : Fin (j - 1) → ℕ} (hfT : f ∈ Tuples j N c) (hfS : sepTuple N f) :
    ∃ k ∈ Finset.Icc 7 25, ∃ J ∈ Chains N k, (∏ u : Fin (j - 1), f u) ∈ EJtr j N k J := by
  have hj1 : 1 ≤ j := by omega
  have hf' := Fintype.mem_piFinset.mp hfT
  have hfpr : ∀ u : Fin (j - 1), (f u).Prime ∧ ¬ (f u ∣ N) ∧ f u ≤ Zcut j N := fun u => by
    have h := Cell_mem_props hS (hf' u); exact ⟨h.1, h.2.1, h.2.2.1⟩
  let d0 := ∏ u : Fin (j - 1), f u
  have hd0_pf : d0.primeFactors = Finset.univ.image f := by
    have h1 : ∀ p ∈ Finset.univ.image f, p.Prime := fun p hp => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact (hfpr u).1
    dsimp [d0]
    rw [← Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hfS.1 h)]
    exact Nat.primeFactors_prod h1
  have hd0_sqf : Squarefree d0 := by
    have ht := Nat.squarefree_prod_primeFactors d0
    rw [hd0_pf, Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => hfS.1 h)] at ht
    exact ht
  have hd0_card : d0.primeFactors.card = j - 1 := by
    rw [hd0_pf, Finset.card_image_of_injective _ hfS.1, Finset.card_univ, Fintype.card_fin]
  have hd0_pos : 0 < d0 := Finset.prod_pos fun u _ => (hfpr u).1.pos
  have hd0_cop : d0.Coprime N := Nat.Coprime.prod_left fun u _ =>
    (hfpr u).1.coprime_iff_not_dvd.mpr (hfpr u).2.1
  have hd0_200 : (d0 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
    calc (d0 : ℝ) = ∏ u : Fin (j - 1), (f u : ℝ) := by dsimp [d0]; rw [Nat.cast_prod]
      _ ≤ ∏ _u : Fin (j - 1), (Zcut j N : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun u _ => by exact_mod_cast (hfpr u).2.2)
      _ = (Zcut j N : ℝ) ^ (j - 1) := by simp
      _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) := hS.hZ_prod
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := hS.hN2; omega)
  have hd0_5 : (d0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    hd0_200.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  -- Exact characterization of omegaB N b d0
  have homega_le1 : ∀ b ∈ Finset.Icc 1 (Bk N 25), omegaB N b d0 ≤ 1 := by
    intro b hb
    by_contra hgt
    push Not at hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hgt
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hp1_pb : p₁ ∈ Pblock N b := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h1.2.2.2.1)),
        h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
    have hp2_pb : p₂ ∈ Pblock N b := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h2.2.2.2.1)),
        h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
    have hp1_pf : p₁ ∈ d0.primeFactors := Nat.mem_primeFactors.mpr ⟨h1.2.1, h1.2.2.2.2.2, hd0_pos.ne'⟩
    have hp2_pf : p₂ ∈ d0.primeFactors := Nat.mem_primeFactors.mpr ⟨h2.2.1, h2.2.2.2.2.2, hd0_pos.ne'⟩
    rw [hd0_pf] at hp1_pf hp2_pf
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hp1_pf
    obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hp2_pf
    have hune : u₁ ≠ u₂ := fun h => hpne (congrArg f h)
    have hsep := hfS.2 u₁ u₂ hune b hb b hb hp1_pb hp2_pb
    omega
  -- HnB N d0 is 3-separated
  have hHn_sep : ∀ b₁ ∈ HnB N d0, ∀ b₂ ∈ HnB N d0, b₁ ≠ b₂ → 3 ≤ b₁ - b₂ ∨ 3 ≤ b₂ - b₁ := by
    intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨hb₁_Icc, hpos₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂_Icc, hpos₂⟩ := Finset.mem_filter.mp hb₂
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp hpos₁
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hpos₂
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hp1_pb : p₁ ∈ Pblock N b₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h1.2.2.2.1)),
        h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
    have hp2_pb : p₂ ∈ Pblock N b₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h2.2.2.2.1)),
        h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
    have hp1_pf : p₁ ∈ d0.primeFactors := Nat.mem_primeFactors.mpr ⟨h1.2.1, h1.2.2.2.2.2, hd0_pos.ne'⟩
    have hp2_pf : p₂ ∈ d0.primeFactors := Nat.mem_primeFactors.mpr ⟨h2.2.1, h2.2.2.2.2.2, hd0_pos.ne'⟩
    rw [hd0_pf] at hp1_pf hp2_pf
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hp1_pf
    obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hp2_pf
    have hune : u₁ ≠ u₂ := by
      intro h; subst h
      exact Finset.disjoint_left.mp (Pblock_disjoint hS.hlam1 hne) hp1_pb hp2_pb
    exact hfS.2 u₁ u₂ hune b₁ hb₁_Icc b₂ hb₂_Icc hp1_pb hp2_pb
  -- typfamB N (HnB N d0) from isGoodAssign
  have htypfam : typfamB N (HnB N d0) := by
    obtain ⟨r, hr, hcard_r⟩ := hc
    have hr19 : r < 19 := Finset.mem_range.mp hr
    let k := r + 7
    have hk_Icc : k ∈ Finset.Icc 7 25 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let U := Finset.univ.filter (fun u : Fin (j - 1) => (c u).val ≤ r)
    have hU_band : ∀ u ∈ U, ∃ b ∈ HnB N d0, b ≤ Bk N k ∧ f u ∈ Pblock N b := by
      intro u hu
      have hcu_le : (c u).val ≤ r := (Finset.mem_filter.mp hu).2
      have hcu_19 : (c u).val < 19 := by omega
      obtain ⟨b, hb_ci, hpb⟩ := (Cell_mem_props hS (hf' u)).2.2.2.1 hcu_19
      have hb_25 := CellIdx_subset_Icc hS hcu_19 hb_ci
      have hb_le_k : b ≤ Bk N k := by
        have hstep : ∀ d a : ℕ, 7 ≤ a → a + d ≤ 25 → Bk N a ≤ Bk N (a + d) := by
          intro d
          induction d with
          | zero => intro a _ _; simp
          | succ m ih =>
            intro a ha hm2
            have h1 := ih a ha (by omega)
            have h2 := hS.hBk_mono (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            simpa only [Nat.add_assoc] using h1.trans h2
        have hmono : ∀ a b' : ℕ, 7 ≤ a → a ≤ b' → b' ≤ 25 → Bk N a ≤ Bk N b' := by
          intro a b' ha hab hb'
          have h := hstep (b' - a) a ha (by omega)
          rwa [Nat.add_sub_of_le hab] at h
        unfold CellIdx at hb_ci
        split_ifs at hb_ci with h0
        · exact (Finset.mem_Icc.mp hb_ci).2.trans (hmono 7 k le_rfl (by omega) (by omega))
        · exact (Finset.mem_Icc.mp hb_ci).2.trans (hmono ((c u).val + 7) k (by omega) (by omega) (by omega))
      have hb_Hn : b ∈ HnB N d0 := by
        refine Finset.mem_filter.mpr ⟨hb_25, Finset.card_pos.mpr ⟨f u, ?_⟩⟩
        obtain ⟨_, hpr, hlo, hup, hnd⟩ := Finset.mem_filter.mp hpb
        have hdvd : f u ∣ d0 := Finset.dvd_prod_of_mem f (Finset.mem_univ u)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hd0_pos hdvd)),
          hpr, hlo, hup, hnd, hdvd⟩
      exact ⟨b, hb_Hn, hb_le_k, hpb⟩
    choose bandOf hband_Hn hband_le hband_pb using hU_band
    let Bsub := U.attach.image (fun u => bandOf u.val u.property)
    have hbinj : Set.InjOn (fun u : {x // x ∈ U} => bandOf u.val u.property) (U.attach : Set {x // x ∈ U}) := by
      intro u₁ _ u₂ _ heq
      by_contra hne
      have hne' : u₁.val ≠ u₂.val := Subtype.coe_ne_coe.mpr hne
      have h1 := hband_pb u₁.val u₁.property
      have h2 := hband_pb u₂.val u₂.property
      dsimp only at heq
      rw [heq] at h1
      have hsep := hfS.2 u₁.val u₂.val hne' _ (Finset.mem_filter.mp (hband_Hn u₂.val u₂.property)).1
        _ (Finset.mem_filter.mp (hband_Hn u₂.val u₂.property)).1 h1 h2
      omega
    have hBsub_card : k ≤ Bsub.card := by
      rw [Finset.card_image_of_injOn hbinj, Finset.card_attach]
      exact hcard_r
    have hBsub_sub : Bsub ⊆ (HnB N d0).filter (· ≤ Bk N k) := by
      intro b hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨hband_Hn u.val u.property, hband_le u.val u.property⟩
    have hH_filt_card : k ≤ ((HnB N d0).filter (· ≤ Bk N k)).card :=
      hBsub_card.trans (Finset.card_le_card hBsub_sub)
    have hH_card : k ≤ (HnB N d0).card :=
      hH_filt_card.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hgs := gsB_eq_orderEmb_of_sep (H := HnB N d0)
      (fun x hx => (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1) hHn_sep
    refine ⟨k, hk_Icc, ?_, ?_⟩
    · intro t ht
      have htk : t < (HnB N d0).card := (Finset.mem_range.mp ht).trans_le hH_card
      rw [hgs t htk]
      exact Finset.orderEmbOfFin_mem (HnB N d0) rfl ⟨t, htk⟩
    · have hk1_lt : k - 1 < (HnB N d0).card := by omega
      rw [hgs (k - 1) hk1_lt]
      -- If the (k-1)-th smallest element were > Bk N k, fewer than k elements could be ≤ Bk N k
      by_contra hgt; push Not at hgt
      let e := (HnB N d0).orderEmbOfFin rfl
      change Bk N k < e ⟨k - 1, hk1_lt⟩ at hgt
      have hsub_lt : (HnB N d0).filter (· ≤ Bk N k) ⊆
          (Finset.range (k - 1)).attach.image (fun t => e ⟨t.val, by have := Finset.mem_range.mp t.property; omega⟩) := by
        intro x hx
        obtain ⟨hxH, hxle⟩ := Finset.mem_filter.mp hx
        have hxR : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxH
        obtain ⟨u, rfl⟩ := hxR
        have hu_lt : u.val < k - 1 := by
          by_contra hge; push Not at hge
          have hle : e ⟨k - 1, hk1_lt⟩ ≤ e u := e.monotone hge
          omega
        exact Finset.mem_image.mpr ⟨⟨u.val, Finset.mem_range.mpr hu_lt⟩, Finset.mem_attach _ _, by simp⟩
      have hcard_lt : ((HnB N d0).filter (· ≤ Bk N k)).card ≤ k - 1 := by
        calc ((HnB N d0).filter (· ≤ Bk N k)).card
            ≤ ((Finset.range (k - 1)).attach.image _).card := Finset.card_le_card hsub_lt
          _ ≤ (Finset.range (k - 1)).attach.card := Finset.card_image_le
          _ = k - 1 := by rw [Finset.card_attach, Finset.card_range]
      omega
  -- Pick prime q ∈ (N^(1/2), 2 * (⌊N^(1/2)⌋₊ + 1)] via Bertrand
  let M := ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1
  obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hq_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) < (q : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 : ℝ))
    have hM_lt : (M : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt
    dsimp [M] at hM_lt; push_cast at hM_lt; linarith
  have hq_ub : (q : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hfl : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hqR : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq_le
    dsimp [M] at hqR; push_cast at hqR; linarith
  have hn_le3N : ((d0 * q : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Nat.cast_mul]
    have h1 : (d0 : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) * (4 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hd0_200 hq_ub (Nat.cast_nonneg _) (by positivity)
    have h2 : (N : ℝ) ^ (1 / 200 : ℝ) * (4 * (N : ℝ) ^ (1 / 2 : ℝ)) = 4 * (N : ℝ) ^ (101 / 200 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hNpos]; norm_num
    have h3 : (4 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) ≤ 3 * (N : ℝ) := by
      -- wait: use hS.hNest_ineq: exp(2*L^(1/2)) * N^(1/5) < N^(1/2), and L ≥ 2 -> N ≥ e^2 > 7,
      -- actually N^(99/200) ≥ 4 holds since N^(1/200) ≥ exp(2*L^(1/2)) ≥ exp(2) > 7!
      have hN200 : (7 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := by
        have he2 : (7 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have hLhalf : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by linarith [hS.hL2]) (by norm_num)
        calc (7 : ℝ) ≤ Real.exp 2 := he2
          _ ≤ Real.exp (2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ ≤ (N : ℝ) ^ (1 / 200 : ℝ) := hS.hA_cap
      have hpow99 : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) ^ (99 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hsplit : (N : ℝ) ^ (101 / 200 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hpos : 0 ≤ (N : ℝ) ^ (101 / 200 : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hN200.trans hpow99) hpos]
    linarith
  have hW1 : Wfull j N (d0 * q) = 1 :=
    (nested_weight_spec hj1 hS (Nat.mul_pos hd0_pos hq_pr.pos) hn_le3N).2
      d0 q rfl hq_pr hq_sqrt hd0_5 (by simpa using hd0_cop) hd0_sqf hd0_card htypfam homega_le1
  -- Extract witness (k, J, a, d) from Wfull j N (d0 * q) = 1 ≠ 0
  have hex : ∃ k ∈ Finset.Icc 7 25, ∃ J ∈ Chains N k,
      ∃ a ∈ (AJ N J).filter (fun a => a ∣ d0 * q), cJ j N k J ((d0 * q) / a) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : Wfull j N (d0 * q) = 0 :=
      Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun J hJ =>
        Finset.sum_eq_zero fun a ha => hall k hk J hJ a ha
    linarith
  obtain ⟨k, hk, J, hJ, a, ha_mem, hcJ_ne⟩ := hex
  obtain ⟨ha_AJ, ha_dvd⟩ := Finset.mem_filter.mp ha_mem
  have haP := AJ_props hS hk hJ ha_AJ
  -- Show a ∣ d0 because every prime factor of a is ≤ N^(1/200) < N^(1/2) < q
  have ha_cop_q : a.Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hpr hpa hpq
    have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
    subst hpq_eq
    have hp_le : (p : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) :=
      (by exact_mod_cast Nat.le_of_dvd (by omega) hpa : (p : ℝ) ≤ (a : ℝ)).trans haP.2.2.2.2.2.1
    have hlt : (N : ℝ) ^ (1 / 200 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have ha_dvd_d0 : a ∣ d0 := ha_cop_q.dvd_of_dvd_mul_right ha_dvd
  -- Extract d from cJ j N k J ((d0 * q) / a) ≠ 0
  have hd_ex : ∃ d ∈ Finset.range ((d0 * q) / a + 1),
      (1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧ d ∣ (d0 * q) / a ∧
        Nat.Prime (((d0 * q) / a) / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((((d0 * q) / a) / d : ℕ) : ℝ)) ∧
      cstar j N k J d = 1 := by
    by_contra hnone
    push Not at hnone
    apply hcJ_ne
    unfold cJ
    refine Finset.sum_eq_zero fun d hd => ?_
    by_cases hc' : 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) ∧ d ∣ (d0 * q) / a ∧
        Nat.Prime (((d0 * q) / a) / d) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < ((((d0 * q) / a) / d : ℕ) : ℝ)
    · rw [ite_eq_left hc']
      have hne1 := hnone d hd hc'
      unfold cstar at hne1 ⊢
      split_ifs at hne1 ⊢
      · exact (hne1 rfl).elim
      · rfl
    · rw [ite_eq_right hc']
  obtain ⟨d, _, ⟨hd1, hd5, hd_dvd, hquot_pr, _⟩, hcstar1⟩ := hd_ex
  have hdiv_eq : (d0 * q) / a = (d0 / a) * q := (Nat.div_mul_right_comm ha_dvd_d0 q).symm
  rw [hdiv_eq] at hd_dvd hquot_pr
  have hd_cop_q : d.Coprime q := by
    apply Nat.coprime_of_dvd
    intro p hpr hpd hpq
    have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
    subst hpq_eq
    have hp_le : (p : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      (by exact_mod_cast Nat.le_of_dvd (by omega) hpd : (p : ℝ) ≤ (d : ℝ)).trans hd5
    have hlt : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have hd_dvd_q0 : d ∣ d0 / a := hd_cop_q.dvd_of_dvd_mul_right hd_dvd
  have hq_mul : ((d0 / a) * q) / d = ((d0 / a) / d) * q := (Nat.div_mul_right_comm hd_dvd_q0 q).symm
  rw [hq_mul] at hquot_pr
  have hquot1 : (d0 / a) / d = 1 := by
    rcases (Nat.prime_mul_iff.mp hquot_pr) with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact (hq_pr.ne_one h1).elim
    · exact h1
  have hd_eq : d = d0 / a := by
    have h1 := Nat.mul_div_cancel' hd_dvd_q0
    rw [hquot1, mul_one] at h1
    exact h1
  have hd_dvd_d0 : d ∣ d0 := hd_eq ▸ Nat.div_dvd_of_dvd ha_dvd_d0
  have hd_mem_DJtr : d ∈ DJtr j N k J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, ?_⟩, hcstar1, ?_⟩
    · exact Nat.le_floor ((by exact_mod_cast Nat.le_of_dvd hd0_pos hd_dvd_d0 : (d : ℝ) ≤ (d0 : ℝ)).trans hd0_200)
    · intro p hp
      have hp_d0 := Nat.primeFactors_mono hd_dvd_d0 hd0_pos.ne' hp
      rw [hd0_pf] at hp_d0
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp_d0
      exact (hfpr u).2.2
  refine ⟨k, hk, J, hJ, Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha_AJ, hd_mem_DJtr⟩, ?_⟩⟩
  rw [hd_eq, Nat.mul_div_cancel' ha_dvd_d0]

/-! ### 4. Main nested reciprocal mass lower bound -/

theorem nested_mass_lower (hM : mertensWindowStmt) {j : ℕ} (hj : 50 ≤ j)
    (B0 : ℝ) {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - 3 / 10000) * beta25 (j - 1) - δ) *
        (Real.log (Real.log (N : ℝ))) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ) ≤
      ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) := by
  let n := j - 1
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  have hj1 : 1 ≤ j := by omega
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl2 := Real.tendsto_log_atTop.comp hl
  let Cbad : ℝ := (20 : ℝ) ^ n * (n : ℝ) ^ 2 * 41
  filter_upwards [eventually_cell_and_band_masses hM hj B0 hη0 hη4,
    hl2.eventually_ge_atTop (max 2 (Cbad / δ))] with N ⟨hS, hPb, hCell⟩ hL2_big
  let L2 := Real.log (Real.log (N : ℝ))
  have hL2_pos : 0 < L2 := by dsimp [L2]; linarith [hS.hL2_pos]
  let goodAssigns := (Finset.univ : Finset (Fin n → Fin 20)).filter (isGoodAssign n)
  let totalPairs := goodAssigns.sigma (fun c => (Tuples j N c).filter (sepTuple N))
  let allEJ := (Finset.Icc 7 25).biUnion (fun k => (Chains N k).biUnion (fun J => EJtr j N k J))
  -- Map each pair ⟨c, f⟩ in totalPairs to product d0 = ∏ u, f u ∈ allEJ
  have hmaps : ∀ x ∈ totalPairs, (∏ u : Fin n, x.2 u) ∈ allEJ := by
    intro ⟨c, f⟩ hx
    obtain ⟨hc, hf⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hfT, hfS⟩ := Finset.mem_filter.mp hf
    obtain ⟨k, hk, J, hJ, he⟩ := sepTuple_mem_EJtr hj hS (Finset.mem_filter.mp hc).2 hfT hfS
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨J, hJ, he⟩⟩
  -- Each fiber over d0 ∈ allEJ has cardinality ≤ n!
  have hfiber : ∀ d0 ∈ allEJ,
      (totalPairs.filter (fun x => (∏ u : Fin n, x.2 u) = d0)).card ≤ Nat.factorial n := by
    intro d0 _
    let F := totalPairs.filter (fun x => (∏ u : Fin n, x.2 u) = d0)
    by_cases hFne : F.Nonempty
    swap
    · change F.card ≤ Nat.factorial n
      rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨⟨c0, f0⟩, hx0⟩ := hFne
    have h0_mem := (Finset.mem_filter.mp hx0).1
    have h0_prod : ∏ u : Fin n, f0 u = d0 := (Finset.mem_filter.mp hx0).2
    have h0_T := (Finset.mem_filter.mp (Finset.mem_sigma.mp h0_mem).2).1
    have h0_S := (Finset.mem_filter.mp (Finset.mem_sigma.mp h0_mem).2).2
    have hd0_pf : d0.primeFactors = Finset.univ.image f0 := by
      rw [← h0_prod, ← Finset.prod_image (f := fun p : ℕ => p) (fun x _ y _ h => h0_S.1 h)]
      exact Nat.primeFactors_prod fun p hp => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
        exact (Cell_mem_props hS (Fintype.mem_piFinset.mp h0_T u)).1
    have hd0_card : d0.primeFactors.card = n := by
      rw [hd0_pf, Finset.card_image_of_injective _ h0_S.1, Finset.card_univ, Fintype.card_fin]
    -- Map each ⟨c, f⟩ ∈ F injectively to a permutation of Fin n (via f0⁻¹ ∘ f)
    let iso : Fin n ≃ d0.primeFactors :=
      Equiv.ofBijective (fun u => ⟨f0 u, by rw [hd0_pf]; exact Finset.mem_image_of_mem f0 (Finset.mem_univ u)⟩)
        ⟨fun u₁ u₂ h => h0_S.1 (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
          rw [hd0_pf] at hp; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp; exact ⟨u, rfl⟩⟩
    let toPerm : (Σ _c : Fin n → Fin 20, Fin n → ℕ) → Equiv.Perm (Fin n) := fun x =>
      if hx : x ∈ F then
        let hfT := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).1
        let hfS := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1).2).2
        let hprod := (Finset.mem_filter.mp hx).2
        have hpf : d0.primeFactors = Finset.univ.image x.2 := by
          rw [← hprod, ← Finset.prod_image (f := fun p : ℕ => p) (fun a _ b _ h => hfS.1 h)]
          exact Nat.primeFactors_prod fun p hp => by
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
            exact (Cell_mem_props hS (Fintype.mem_piFinset.mp hfT u)).1
        let g : Fin n → Fin n := fun u => iso.symm ⟨x.2 u, by
          rw [hpf]; exact Finset.mem_image_of_mem x.2 (Finset.mem_univ u)⟩
        have hginj : Function.Injective g := fun u₁ u₂ h =>
          hfS.1 (congrArg Subtype.val (iso.symm.injective h))
        Equiv.ofBijective g ⟨hginj, Finite.injective_iff_bijective.mp hginj |>.2⟩
      else Equiv.refl _
    have hinj : Set.InjOn toPerm (F : Set _) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ∈ F := hx₁; have h2 : x₂ ∈ F := hx₂
      have hf_eq : x₁.2 = x₂.2 := by
        ext u
        have hu := congrArg (fun σ : Equiv.Perm (Fin n) => (iso (σ u)).val) heq
        simp only [toPerm, dite_eq_left h1, dite_eq_left h2] at hu
        change (iso (iso.symm ⟨x₁.2 u, _⟩)).val = (iso (iso.symm ⟨x₂.2 u, _⟩)).val at hu
        simpa only [Equiv.apply_symm_apply] using hu
      have hc_eq : x₁.1 = x₂.1 := by
        ext u
        have hT1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h1).1).2).1 u
        have hT2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp h2).1).2).1 u
        rw [hf_eq] at hT1
        by_contra hne
        exact Finset.disjoint_left.mp (Cell_disjoint hS (Fin.ne_of_val_ne hne)) hT1 hT2
      exact Sigma.ext hc_eq (heq_of_eq hf_eq)
    calc F.card = (F.image toPerm).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
      _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]
  -- Sum over totalPairs ≤ n! * ∑ d0 ∈ allEJ, 1/d0 ≤ n! * ∑ k ∑ J ∑ e, 1/e
  have hupper : ∑ x ∈ totalPairs, ∏ u : Fin n, (1 : ℝ) / (x.2 u : ℝ) ≤
      (Nat.factorial n : ℝ) * ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) := by
    have h1 : ∑ x ∈ totalPairs, ∏ u : Fin n, (1 : ℝ) / (x.2 u : ℝ) =
        ∑ d0 ∈ allEJ, ∑ x ∈ totalPairs.filter (fun x => (∏ u : Fin n, x.2 u) = d0),
          (1 : ℝ) / (d0 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun x hx => ?_
      have heq := (Finset.mem_filter.mp hx).2
      rw [← heq, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    have h2 : ∑ d0 ∈ allEJ, ∑ _x ∈ totalPairs.filter (fun x => (∏ u : Fin n, x.2 u) = d0),
          (1 : ℝ) / (d0 : ℝ) ≤ (Nat.factorial n : ℝ) * ∑ d0 ∈ allEJ, (1 : ℝ) / (d0 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d0 hd0 => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber d0 hd0) (by positivity)
    have h3 : ∑ d0 ∈ allEJ, (1 : ℝ) / (d0 : ℝ) ≤
        ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) := by
      calc ∑ d0 ∈ allEJ, (1 : ℝ) / (d0 : ℝ)
          ≤ ∑ k ∈ Finset.Icc 7 25, ∑ d0 ∈ (Chains N k).biUnion (fun J => EJtr j N k J), (1 : ℝ) / (d0 : ℝ) :=
            sum_biUnion_le_nonneg (fun _ => by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum fun k _ => sum_biUnion_le_nonneg (fun _ => by positivity)
    rw [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  -- Lower bound on ∑ x ∈ totalPairs, ∏ u, 1/(x.2 u)
  have hlower : ((1 - 3 / 10000) * beta25 n - δ) * L2 ^ n ≤
      ∑ x ∈ totalPairs, ∏ u : Fin n, (1 : ℝ) / (x.2 u : ℝ) := by
    rw [Finset.sum_sigma]
    have hsplit_c : ∀ c ∈ goodAssigns,
        (∑ f ∈ (Tuples j N c).filter (sepTuple N), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ)) =
        (∏ u : Fin n, CellMass j N (c u)) -
        (∑ f ∈ (Tuples j N c).filter (fun f => ¬ sepTuple N f), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ)) := by
      intro c _
      have htot : ∑ f ∈ Tuples j N c, ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) = ∏ u : Fin n, CellMass j N (c u) := by
        unfold Tuples CellMass
        rw [← Finset.prod_univ_sum (t := fun u : Fin n => Cell j N (c u)) (f := fun _ p => (1 : ℝ) / (p : ℝ))]
      have hadd := Finset.sum_filter_add_sum_filter_not (Tuples j N c) (sepTuple N)
        (fun f => ∏ u : Fin n, (1 : ℝ) / (f u : ℝ))
      linarith
    rw [Finset.sum_congr rfl hsplit_c, Finset.sum_sub_distrib]
    have hmain_lb : (1 - 3 / 10000) * beta25 n * L2 ^ n ≤
        ∑ c ∈ goodAssigns, ∏ u : Fin n, CellMass j N (c u) := by
      have hbern : (1 - 3 / 10000 : ℝ) ≤ (1 - 3 * gVal j) ^ n := by
        have hg_le : (-2 : ℝ) ≤ -(3 * gVal j) := by linarith [gVal_le_ppm j]
        have h1 := one_add_mul_le_pow hg_le n
        rw [← sub_eq_add_neg] at h1
        have h2 : (n : ℝ) * gVal j ≤ 1 / 10000 := by
          have hle : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show n ≤ j by dsimp [n]; omega)
          exact (mul_le_mul_of_nonneg_right hle (gVal_pos hj1).le).trans (gVal_mul_j_le hj1)
        linarith
      have hbeta_eq : beta25 n = ∑ c ∈ goodAssigns, ∏ u : Fin n, (wQ (c u) : ℝ) := by
        unfold beta25 beta25Q goodAssigns
        rw [Finset.sum_filter, Rat.cast_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : isGoodAssign n c <;> simp [hc]
      have h0_le : 0 ≤ 1 - 3 * gVal j := by linarith [gVal_le_ppm j]
      have hterm : ∀ c ∈ goodAssigns,
          ((1 - 3 * gVal j) ^ n * L2 ^ n) * (∏ u : Fin n, (wQ (c u) : ℝ)) ≤
            ∏ u : Fin n, CellMass j N (c u) := by
        intro c _
        calc ((1 - 3 * gVal j) ^ n * L2 ^ n) * (∏ u : Fin n, (wQ (c u) : ℝ))
            = ∏ u : Fin n, ((1 - 3 * gVal j) * (wQ (c u) : ℝ) * L2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]; ring
          _ ≤ ∏ u : Fin n, CellMass j N (c u) :=
              Finset.prod_le_prod₀ (fun u _ => mul_nonneg (mul_nonneg h0_le (by exact_mod_cast wQ_nonneg (c u))) hL2_pos.le)
                (fun u _ => (hCell (c u)).1)
      have hbeta_nn : 0 ≤ beta25 n := by
        rw [hbeta_eq]; exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by exact_mod_cast wQ_nonneg _
      calc (1 - 3 / 10000) * beta25 n * L2 ^ n
          ≤ ((1 - 3 * gVal j) ^ n * L2 ^ n) * beta25 n := by
            have := mul_le_mul_of_nonneg_right hbern (mul_nonneg hbeta_nn (pow_nonneg hL2_pos.le n))
            linarith
        _ = ∑ c ∈ goodAssigns, ((1 - 3 * gVal j) ^ n * L2 ^ n) * (∏ u : Fin n, (wQ (c u) : ℝ)) := by
            rw [hbeta_eq, Finset.mul_sum]
        _ ≤ ∑ c ∈ goodAssigns, ∏ u : Fin n, CellMass j N (c u) := Finset.sum_le_sum hterm
    have hbad_ub : ∑ c ∈ goodAssigns,
          ∑ f ∈ (Tuples j N c).filter (fun f => ¬ sepTuple N f), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ) ≤
        δ * L2 ^ n := by
      have hcard_g : (goodAssigns.card : ℝ) ≤ (20 : ℝ) ^ n := by
        have h1 : goodAssigns.card ≤ Fintype.card (Fin n → Fin 20) := Finset.card_le_univ _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hBk_41 : 20 * (Bk N 25 : ℝ) + 1 ≤ 41 * L2 := by
        have h1 := hS.hBk_log 25 (by decide)
        linarith [hS.hL2_pos]
      have hpow_eq : L2 * L2 ^ (n - 2) = L2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hpow_n : L2 * L2 ^ (n - 1) = L2 ^ n := by
        rw [← pow_succ']; congr 1; omega
      have hCbad_le : Cbad ≤ δ * L2 := by
        change max 2 (Cbad / δ) ≤ L2 at hL2_big
        have := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hL2_big)
        linarith
      calc ∑ c ∈ goodAssigns,
            ∑ f ∈ (Tuples j N c).filter (fun f => ¬ sepTuple N f), ∏ u : Fin n, (1 : ℝ) / (f u : ℝ)
          ≤ ∑ _c ∈ goodAssigns, (n : ℝ) ^ 2 * (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2) :=
            Finset.sum_le_sum fun c _ => bad_tuples_bound hS hn2 hPb (fun i => (hCell i).2) c
        _ = (goodAssigns.card : ℝ) * ((n : ℝ) ^ 2 * (20 * (Bk N 25 : ℝ) + 1) * L2 ^ (n - 2)) := by simp
        _ ≤ (20 : ℝ) ^ n * ((n : ℝ) ^ 2 * (41 * L2) * L2 ^ (n - 2)) := by gcongr
        _ = Cbad * (L2 * L2 ^ (n - 2)) := by dsimp [Cbad]; ring
        _ = Cbad * L2 ^ (n - 1) := by rw [hpow_eq]
        _ ≤ (δ * L2) * L2 ^ (n - 1) := mul_le_mul_of_nonneg_right hCbad_le (by positivity)
        _ = δ * (L2 * L2 ^ (n - 1)) := by ring
        _ = δ * L2 ^ n := by rw [hpow_n]
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac_pos]
  have hcomb := hlower.trans hupper
  change ((1 - 3 / 10000) * beta25 n - δ) * L2 ^ n ≤
    (Nat.factorial n : ℝ) * ∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ) at hcomb
  change ((1 - 3 / 10000) * beta25 n - δ) * L2 ^ n ≤
    (∑ k ∈ Finset.Icc 7 25, ∑ J ∈ Chains N k, ∑ e ∈ EJtr j N k J, (1 : ℝ) / (e : ℝ)) * (Nat.factorial n : ℝ)
  linarith

end
end KcOmegaHalfJ50
