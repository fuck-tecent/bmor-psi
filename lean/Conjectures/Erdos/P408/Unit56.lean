import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Conjectures.Erdos.P408.Unit53
import Conjectures.Erdos.P408.Unit54
import Conjectures.Erdos.P408.Unit55
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.Complex

section
namespace Erdos408.OneSided
open Filter Finset Real
theorem eventually_lowRank_sum_le (K: ℕ) {C₀ Ce G E: ℝ} (hC₀: 1 ≤ C₀) (hCe: 0 ≤ Ce)
    (hG : 0 ≤ G) (hGE : G = E + 4) :
    ∀ᶠ L : ℝ in atTop, ∀ N J Q : ℕ, L ^ (1 / 2 : ℝ) ≤ N → (J : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (Q : ℝ) ≤ L ^ 4 →
      ∑ r ∈ range ⌈L ^ (9 / 20 : ℝ)⌉₊, (Q : ℝ) ^ (2 * r) *
          (C₀ ^ (N + 1) * L ^ (-G * N + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) ≤
        L ^ (-((E + 2) * N)) := by
  set A := 2 * (Ce + G) + 8 with hA
  have hA0 : 0 ≤ A := by positivity
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (C₀ ^ 4),
    eventually_ge_atTop (Real.exp 1),
    eventually_mul_rpow_add_one_le 2 (show (0 : ℝ) ≤ 9 / 20 by norm_num)
      (show (9 / 20 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_rpow_add_one_le (2 * K) (show (0 : ℝ) ≤ 1 / 100 by norm_num)
      (show (1 / 100 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_rpow_add_one_le (2 * A) (show (0 : ℝ) ≤ 9 / 20 by norm_num)
      (show (9 / 20 : ℝ) < 1 / 2 by norm_num)]
    with L hL16 hLC hLe h₁ h₂ h₃ N J Q hN hJ hQ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hLe
  have hlog0 : 0 ≤ Real.log L := by linarith
  obtain ⟨hr₀', hr₀⟩ := rankCut_bounds hL0.le
  set r₀ := ⌈L ^ (9 / 20 : ℝ)⌉₊
  have hr₀pos : (0 : ℝ) < r₀ := lt_of_lt_of_le (by positivity) hr₀'
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs4 : 4 ≤ s := four_le_rpow_half hL16
  set n : ℝ := (N : ℝ) with hn
  have hn4 : 4 ≤ n := by linarith
  set T := C₀ ^ (N + 1) * 2 ^ (K * (J + 1)) * L ^ (-G * n + A * r₀) with hT
  have hterm : ∀ r ∈ range r₀, (Q : ℝ) ^ (2 * r) *
      (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) ≤ T := by
    intro r hr
    have hr' : (r : ℝ) ≤ r₀ := by exact_mod_cast (mem_range.1 hr).le
    have hQr : (Q : ℝ) ^ (2 * r) ≤ L ^ ((8 * r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      calc (Q : ℝ) ^ (2 * r) ≤ (L ^ 4) ^ (2 * r) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
        _ = L ^ (8 * r) := by rw [← pow_mul]; ring_nf
    have hcomb : L ^ ((8 * r : ℕ) : ℝ) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) =
        L ^ (-G * n + A * r) := by
      rw [← Real.rpow_add hL0, hA]
      push_cast
      ring_nf
    have hexp : L ^ (-G * n + A * r) ≤ L ^ (-G * n + A * r₀) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by
        have := mul_le_mul_of_nonneg_left hr' hA0
        linarith)
    calc (Q : ℝ) ^ (2 * r) *
          (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1)))
        ≤ L ^ ((8 * r : ℕ) : ℝ) *
          (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1))) := by
          gcongr
      _ = C₀ ^ (N + 1) * 2 ^ (K * (J + 1)) *
          (L ^ ((8 * r : ℕ) : ℝ) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ))) := by ring
      _ ≤ T := by
          rw [hcomb, hT]
          gcongr
  have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have e₁ : Real.log r₀ ≤ n / 2 * Real.log L := by
    have : Real.log r₀ ≤ r₀ := (Real.log_le_sub_one_of_pos hr₀pos).trans (by linarith)
    have : (r₀ : ℝ) ≤ n / 2 := by linarith
    calc Real.log r₀ ≤ n / 2 * 1 := by linarith
      _ ≤ n / 2 * Real.log L := mul_le_mul_of_nonneg_left hlog (by linarith)
  have e₂ : (N + 1 : ℝ) * Real.log C₀ ≤ n / 2 * Real.log L := by
    have h4 : 4 * Real.log C₀ ≤ Real.log L := by
      have : Real.log (C₀ ^ 4) = 4 * Real.log C₀ := by
        rw [Real.log_pow]
        norm_num
      rw [← this]
      exact Real.log_le_log (by positivity) hLC
    have hN1 : (N + 1 : ℝ) ≤ 2 * n := by linarith
    calc (N + 1 : ℝ) * Real.log C₀ ≤ 2 * n * Real.log C₀ :=
          mul_le_mul_of_nonneg_right hN1 hlogC
      _ = n / 2 * (4 * Real.log C₀) := by ring
      _ ≤ n / 2 * Real.log L := mul_le_mul_of_nonneg_left h4 (by linarith)
  have e₃ : ((K * (J + 1) : ℕ) : ℝ) * Real.log 2 ≤ n / 2 * Real.log L := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hK : ((K * (J + 1) : ℕ) : ℝ) ≤ n / 2 := by
      push_cast
      have : (K : ℝ) * (J + 1) ≤ K * (L ^ (1 / 100 : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    calc ((K * (J + 1) : ℕ) : ℝ) * Real.log 2 ≤ ((K * (J + 1) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ ≤ n / 2 * 1 := by linarith
      _ ≤ n / 2 * Real.log L := mul_le_mul_of_nonneg_left hlog (by linarith)
  have e₄ : A * r₀ * Real.log L ≤ n / 2 * Real.log L := by
    have : A * r₀ ≤ n / 2 := by
      have : A * r₀ ≤ A * (L ^ (9 / 20 : ℝ) + 1) := mul_le_mul_of_nonneg_left hr₀ hA0
      linarith
    exact mul_le_mul_of_nonneg_right this hlog0
  have hfinal : (r₀ : ℝ) * T ≤ L ^ (-((E + 2) * n)) := by
    have hC₀N : C₀ ^ (N + 1) = Real.exp ((N + 1 : ℝ) * Real.log C₀) := by
      rw [← Real.exp_log (show 0 < C₀ ^ (N + 1) by positivity), Real.log_pow]
      push_cast
      rfl
    have h2 : (2 : ℝ) ^ (K * (J + 1)) = Real.exp (((K * (J + 1) : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    calc (r₀ : ℝ) * T = Real.exp (Real.log r₀ + (N + 1 : ℝ) * Real.log C₀ +
          ((K * (J + 1) : ℕ) : ℝ) * Real.log 2 + Real.log L * (-G * n + A * r₀)) := by
          rw [hT, hC₀N, h2, Real.rpow_def_of_pos hL0, Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log hr₀pos]
          ring
      _ ≤ Real.exp (Real.log L * (-((E + 2) * n))) := by
          refine Real.exp_le_exp.2 ?_
          rw [hGE]
          linarith
      _ = L ^ (-((E + 2) * n)) := (Real.rpow_def_of_pos hL0 _).symm
  calc ∑ r ∈ range r₀, (Q : ℝ) ^ (2 * r) *
        (C₀ ^ (N + 1) * L ^ (-G * n + (Ce + G) * ((2 * r : ℕ) : ℝ)) * 2 ^ (K * (J + 1)))
      ≤ ∑ _r ∈ range r₀, T := sum_le_sum hterm
    _ = r₀ * T := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ L ^ (-((E + 2) * n)) := hfinal
end Erdos408.OneSided
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {α: Type*} [Fintype α] [DecidableEq α]
def unitRoot (P: ℕ): ℂ := Complex.exp (2 * Real.pi * Complex.I / P)
theorem norm_unitRoot {P: ℕ} (hP: 0 < P): ‖unitRoot P‖ = 1 :=
  (Complex.isPrimitiveRoot_exp P hP.ne').norm'_eq_one hP.ne'
theorem dvd_add_mul_iff {P p p' : ℕ} (hP: 0 < P) (hp: p < P) (hp' : p' < P) :
    P ∣ p + (P - 1) * p' ↔ p = p' := by
  obtain ⟨P, rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · intro h
    have h₁ : p % (P + 1) = (p + P * p' + p') % (P + 1) := by
      rw [show p + P * p' + p' = p + (P + 1) * p' by ring, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod] at h₁
    rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at h₁
  · rintro rfl
    exact ⟨p, by ring⟩
def fourierFactor (P k: ℕ): Option ℕ → Option ℕ → ℂ
  | some p, some p' => unitRoot P ^ (k * (p + (P - 1) * p'))
  | _, _ => 0
theorem fourierFactor_average {P: ℕ} (hP: 0 < P) {o o' : Option ℕ}
    (ho : ∀ p, o = some p → p < P) (ho' : ∀ p, o' = some p → p < P) :
    (P : ℂ)⁻¹ * ∑ k ∈ range P, fourierFactor P k o o' = if o ≠ none ∧ o = o' then 1 else 0 := by
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rcases o with _ | p
  · simp [fourierFactor]
  rcases o' with _ | p'
  · simp [fourierFactor]
  have hζ : IsPrimitiveRoot (unitRoot P) P := Complex.isPrimitiveRoot_exp P hP.ne'
  set m := p + (P - 1) * p'
  have hsum : ∑ k ∈ range P, fourierFactor P k (some p) (some p') =
      ∑ k ∈ range P, (unitRoot P ^ m) ^ k :=
    sum_congr rfl fun k _ => by
      simp only [fourierFactor, ← pow_mul]
      rw [mul_comm]
  rw [hsum]
  by_cases hm : P ∣ m
  ·
    have h1 : unitRoot P ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hm
    have hpp : p = p' := (dvd_add_mul_iff hP (ho p rfl) (ho' p' rfl)).1 hm
    simp [h1, hpp, hP']
  ·
    have h1 : unitRoot P ^ m ≠ 1 := fun h => hm ((hζ.pow_eq_one_iff_dvd m).1 h)
    have hpp : p ≠ p' := fun h => hm ((dvd_add_mul_iff hP (ho p rfl) (ho' p' rfl)).2 h)
    have hP1 : (unitRoot P ^ m) ^ P = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, hP1, sub_self, zero_div, mul_zero]
    simp [hpp]
theorem exists_pivot {𝒞: Finset (Finset α)} (h𝒞: 𝒞 ∈ blockSystems α) :
    ∃ piv : α → α, ∀ C ∈ 𝒞, ∀ a ∈ C, piv a ∈ C ∧ ∀ a' ∈ C, piv a' = piv a := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨id, fun C _ a _ => (IsEmpty.false a).elim⟩
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  have hrep : ∀ C ∈ 𝒞, ∃ c, c ∈ C := fun C hC =>
    card_pos.1 (by have := hcard C hC; omega)
  choose! rep hrep using hrep
  have hblk : ∀ a ∈ 𝒞.biUnion id, ∃ C ∈ 𝒞, a ∈ C := fun a ha => by
    simpa using mem_biUnion.1 ha
  choose! blk hblk using hblk
  have key : ∀ C ∈ 𝒞, ∀ a ∈ C, blk a = C := fun C hC a ha =>
    have h := hblk a (mem_biUnion.2 ⟨C, hC, ha⟩)
    Set.PairwiseDisjoint.elim_finset hdisj h.1 hC a h.2 ha
  refine ⟨fun a => rep (blk a), fun C hC a ha => ⟨?_, fun a' ha' => ?_⟩⟩
  · show rep (blk a) ∈ C
    rw [key C hC a ha]
    exact hrep C hC
  · simp only [key C hC a ha, key C hC a' ha']
open scoped Classical in
theorem prod_blockRealized_eq {𝒞: Finset (Finset α)} (h𝒞: 𝒞 ∈ blockSystems α)
    {piv : α → α} (hpiv : ∀ C ∈ 𝒞, ∀ a ∈ C, piv a ∈ C ∧ ∀ a' ∈ C, piv a' = piv a)
    (β : α → Option ℕ) :
    (∏ C ∈ 𝒞, if BlockRealized β C then 1 else 0 : ℂ) =
      ∏ a ∈ 𝒞.biUnion id, if β a ≠ none ∧ β a = β (piv a) then 1 else 0 := by
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  rw [prod_biUnion hdisj]
  refine prod_congr rfl fun C hC => ?_
  obtain ⟨c, hc⟩ : ∃ c, c ∈ C := card_pos.1 (by have := hcard C hC; omega)
  have hiff : BlockRealized β C ↔ ∀ a ∈ C, β a ≠ none ∧ β a = β (piv a) := by
    constructor
    · rintro ⟨p, hp⟩ a ha
      exact ⟨by simp [hp a ha], by rw [hp a ha, hp _ (hpiv C hC a ha).1]⟩
    · intro h
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (h c hc).1
      refine ⟨p, fun a ha => ?_⟩
      rw [(h a ha).2, (hpiv C hC c hc).2 a ha, ← (h c hc).2, hp]
  simp only [prod_boole, id]
  by_cases h : BlockRealized β C
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.1 h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.2 h))]
def blockPhase (P: ℕ) (U: Finset α) (piv: α → α) (κ: α → ℕ) (a: α): Option ℕ → ℂ :=
  if a ∈ U then fun o =>
    o.elim 0 fun p => unitRoot P ^ (p * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a'))
  else fun _ => 1
omit [Fintype α] in
theorem norm_blockPhase_le {P: ℕ} (hP: 0 < P) (U: Finset α) (piv: α → α) (κ: α → ℕ)
    (a : α) (o : Option ℕ) : ‖blockPhase P U piv κ a o‖ ≤ 1 := by
  unfold blockPhase
  split_ifs
  · rcases o with _ | p
    · simp
    · simp [norm_pow, norm_unitRoot hP]
  · simp
theorem prod_fourierFactor_eq (P: ℕ) {U: Finset α} {piv: α → α}
    (hpiv : ∀ a ∈ U, piv a ∈ U) (κ : α → ℕ) (β : α → Option ℕ) :
    ∏ a, (if a ∈ U then fourierFactor P (κ a) (β a) (β (piv a)) else 1) =
      ∏ a, blockPhase P U piv κ a (β a) := by
  by_cases hperf : ∀ a ∈ U, ∃ p, β a = some p
  · choose! val hval using hperf
    have hL : ∀ a, (if a ∈ U then fourierFactor P (κ a) (β a) (β (piv a)) else 1) =
        if a ∈ U then unitRoot P ^ (κ a * (val a + (P - 1) * val (piv a))) else 1 := by
      intro a
      split_ifs with ha
      · rw [hval a ha, hval _ (hpiv a ha)]
        rfl
      · rfl
    have hR : ∀ a, blockPhase P U piv κ a (β a) =
        if a ∈ U then
          unitRoot P ^ (val a * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a'))
        else 1 := by
      intro a
      unfold blockPhase
      split_ifs with ha
      · rw [hval a ha]
        rfl
      · rfl
    simp only [hL, hR, Fintype.prod_ite_mem, prod_pow_eq_pow_sum]
    congr 1
    have hfib : ∑ a ∈ U, val a * ∑ a' ∈ U with piv a' = a, κ a' =
        ∑ a ∈ U, κ a * val (piv a) := by
      rw [← sum_fiberwise_of_maps_to hpiv (fun a => κ a * val (piv a))]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a' ha' => ?_
      rw [(mem_filter.1 ha').2, mul_comm]
    have e₁ : ∑ a ∈ U, κ a * (val a + (P - 1) * val (piv a)) =
        ∑ a ∈ U, κ a * val a + (P - 1) * ∑ a ∈ U, κ a * val (piv a) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    have e₂ : ∑ a ∈ U, val a * (κ a + (P - 1) * ∑ a' ∈ U with piv a' = a, κ a') =
        ∑ a ∈ U, κ a * val a + (P - 1) * ∑ a ∈ U, val a * ∑ a' ∈ U with piv a' = a, κ a' := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [e₁, e₂, hfib]
  ·
    push Not at hperf
    obtain ⟨a, ha, hnone⟩ := hperf
    have hβ : β a = none := by
      rcases h : β a with _ | p
      · rfl
      · exact (hnone p h).elim
    rw [prod_eq_zero (mem_univ a) (by simp [ha, hβ, fourierFactor]),
      prod_eq_zero (mem_univ a) (by simp [blockPhase, ha, hβ])]
open scoped Classical in
theorem exists_blockPhase {𝒞: Finset (Finset α)} (h𝒞: 𝒞 ∈ blockSystems α) {P: ℕ}
    (hP : 0 < P) :
    ∃ ψ : (α → ℕ) → α → Option ℕ → ℂ,
      (∀ κ a o, ‖ψ κ a o‖ ≤ 1) ∧
      (∀ κ a, a ∉ 𝒞.biUnion id → ψ κ a = fun _ => 1) ∧
      ∀ β : α → Option ℕ, (∀ a p, β a = some p → p < P) →
        (∏ C ∈ 𝒞, if BlockRealized β C then 1 else 0 : ℂ) =
          ((P : ℂ) ^ Fintype.card α)⁻¹ *
            ∑ κ ∈ Fintype.piFinset fun _ : α => range P, ∏ a, ψ κ a (β a) := by
  obtain ⟨piv, hpiv⟩ := exists_pivot h𝒞
  set U := 𝒞.biUnion id with hU
  have hpivU : ∀ a ∈ U, piv a ∈ U := fun a ha => by
    obtain ⟨C, hC, haC⟩ := mem_biUnion.1 ha
    exact mem_biUnion.2 ⟨C, hC, (hpiv C hC a haC).1⟩
  refine ⟨blockPhase P U piv, norm_blockPhase_le hP U piv, fun κ a ha => by
    simp [blockPhase, ha], fun β hβ => ?_⟩
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hb : ∀ a, ∀ p, β a = some p → p < P := hβ
  rw [prod_blockRealized_eq h𝒞 hpiv β]
  calc ∏ a ∈ U, (if β a ≠ none ∧ β a = β (piv a) then 1 else 0 : ℂ)
      = ∏ a, ((P : ℂ)⁻¹ * ∑ k ∈ range P,
          if a ∈ U then fourierFactor P k (β a) (β (piv a)) else 1) := by
        rw [← Fintype.prod_ite_mem]
        refine prod_congr rfl fun a _ => ?_
        by_cases ha : a ∈ U
        · simp only [ha, ↓reduceIte]
          rw [fourierFactor_average hP (hb a) (hb (piv a))]
        · simp [ha, hP']
    _ = ((P : ℂ) ^ Fintype.card α)⁻¹ * ∑ κ ∈ Fintype.piFinset fun _ : α => range P,
          ∏ a, (if a ∈ U then fourierFactor P (κ a) (β a) (β (piv a)) else 1) := by
        rw [prod_mul_distrib, prod_const, card_univ, inv_pow,
          prod_univ_sum (fun _ => range P)
            (fun a k => if a ∈ U then fourierFactor P k (β a) (β (piv a)) else 1)]
    _ = ((P : ℂ) ^ Fintype.card α)⁻¹ * ∑ κ ∈ Fintype.piFinset fun _ : α => range P,
          ∏ a, blockPhase P U piv κ a (β a) := by
        congr 1
        exact sum_congr rfl fun κ _ => prod_fourierFactor_eq P hpivU κ β
theorem card_biUnion_le_two_mul_blockRank {𝒞: Finset (Finset α)}
    (h𝒞 : 𝒞 ∈ blockSystems α) : #(𝒞.biUnion id) ≤ 2 * blockRank 𝒞 := by
  classical
  obtain ⟨-, hdisj, hcard⟩ := mem_filter.1 h𝒞
  rw [card_biUnion hdisj, blockRank, mul_sum]
  exact sum_le_sum fun C hC => by
    have := hcard C hC
    simp only [id]
    omega
theorem blockRank_le_card {𝒞: Finset (Finset α)} (h𝒞: 𝒞 ∈ blockSystems α) :
    blockRank 𝒞 ≤ Fintype.card α := by
  classical
  obtain ⟨-, hdisj, -⟩ := mem_filter.1 h𝒞
  calc blockRank 𝒞 ≤ #(𝒞.biUnion id) := by
        rw [card_biUnion hdisj, blockRank]
        exact sum_le_sum fun C _ => Nat.sub_le _ _
    _ ≤ Fintype.card α := card_le_univ _
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
section Norms
variable {ι κ: Type*} [Fintype ι] [Fintype κ]
theorem wnormSq_nonneg {μ: ι → ℝ} (hμ: ∀ i, 0 ≤ μ i) (f: ι → ℂ): 0 ≤ wnormSq μ f :=
  sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
theorem NormLe.abs {μ: ι → ℝ} {ν: κ → ℝ} {T: (κ → ℂ) → ι → ℂ} {c: ℝ}
    (hT : NormLe μ ν T c) : NormLe μ ν T |c| := fun f => by
  rw [sq_abs]
  exact hT f
theorem normLe_foldr {β: Type*} {μ: ι → ℝ} (T: β → (ι → ℂ) → ι → ℂ) (c: β → ℝ)
    {S : (ι → ℂ) → ι → ℂ} {c₀ : ℝ} (hS : NormLe μ μ S c₀) :
    ∀ l : List β, (∀ b ∈ l, NormLe μ μ (T b) (c b)) →
      NormLe μ μ (fun f => l.foldr T (S f)) ((l.map c).prod * c₀)
  | [], _ => by simpa using hS
  | b :: l, hl => by
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (hl b List.mem_cons_self).comp
      (normLe_foldr T c hS l fun b' hb' => hl b' (List.mem_cons_of_mem b hb'))
theorem norm_sum_mul_le_of_normLe {μ: ι → ℝ} (hμ: ∀ i, 0 ≤ μ i)
    {T : (ι → ℂ) → ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (hT : NormLe μ μ T c) {f g : ι → ℂ}
    (hg : ∀ i, ‖g i‖ ≤ ‖f i‖) :
    ‖∑ i, (μ i : ℂ) * g i * T f i‖ ≤ c * wnormSq μ f := by
  have hW := wnormSq_nonneg hμ f
  have hX : 0 ≤ ∑ i, μ i * ‖f i‖ * ‖T f i‖ :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hμ i) (norm_nonneg _)) (norm_nonneg _)
  have hsq : (∑ i, μ i * ‖f i‖ * ‖T f i‖) ^ 2 ≤ (c * wnormSq μ f) ^ 2 :=
    calc (∑ i, μ i * ‖f i‖ * ‖T f i‖) ^ 2 ≤ wnormSq μ f * wnormSq μ (T f) :=
          sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (hμ i) (sq_nonneg _))
            (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
      _ ≤ wnormSq μ f * (c ^ 2 * wnormSq μ f) := mul_le_mul_of_nonneg_left (hT f) hW
      _ = (c * wnormSq μ f) ^ 2 := by ring
  calc ‖∑ i, (μ i : ℂ) * g i * T f i‖ ≤ ∑ i, μ i * ‖f i‖ * ‖T f i‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ i)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg i) (hμ i))
          (norm_nonneg _)
    _ ≤ c * wnormSq μ f := (sq_le_sq₀ hX (mul_nonneg hc hW)).1 hsq
end Norms
theorem norm_sum_blockCoef_mul_le {α: Type*} [Fintype α] [DecidableEq α]
    {S : Finset (Finset (Finset α))} (hS : S ⊆ blockSystems α) {R : Finset ℕ}
    (hR : ∀ 𝒞 ∈ S, blockRank 𝒞 ∈ R) (z : Finset (Finset α) → ℂ) {f : ℕ → ℝ}
    (hf : ∀ r ∈ R, 0 ≤ f r) (hz : ∀ 𝒞 ∈ S, ‖z 𝒞‖ ≤ f (blockRank 𝒞)) :
    ‖∑ 𝒞 ∈ S, (blockCoef 𝒞 : ℂ) * z 𝒞‖ ≤ ∑ r ∈ R, (Fintype.card α : ℝ) ^ (2 * r) * f r := by
  have hcoef : ∀ r, ∑ 𝒞 ∈ S with blockRank 𝒞 = r, |(blockCoef 𝒞 : ℝ)| ≤
      (Fintype.card α : ℝ) ^ (2 * r) := fun r =>
    calc ∑ 𝒞 ∈ S with blockRank 𝒞 = r, |(blockCoef 𝒞 : ℝ)| ≤
          ∑ 𝒞 ∈ blockSystems α with blockRank 𝒞 = r, |(blockCoef 𝒞 : ℝ)| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS) fun _ _ _ => abs_nonneg _
      _ ≤ (Fintype.card α : ℝ) ^ (2 * r) := by exact_mod_cast sum_abs_blockCoef_le (α := α) r
  calc ‖∑ 𝒞 ∈ S, (blockCoef 𝒞 : ℂ) * z 𝒞‖ ≤ ∑ 𝒞 ∈ S, |(blockCoef 𝒞 : ℝ)| * f (blockRank 𝒞) :=
        (norm_sum_le _ _).trans (sum_le_sum fun 𝒞 h𝒞 => by
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (hz 𝒞 h𝒞) (abs_nonneg _))
    _ = ∑ r ∈ R, (∑ 𝒞 ∈ S with blockRank 𝒞 = r, |(blockCoef 𝒞 : ℝ)|) * f r := by
        rw [← sum_fiberwise_of_maps_to hR]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun 𝒞 h𝒞 => by rw [(mem_filter.1 h𝒞).2]
    _ ≤ ∑ r ∈ R, (Fintype.card α : ℝ) ^ (2 * r) * f r :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hcoef r) (hf r hr)
section Chain
variable (q A₀ x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
theorem phasedEdge_one (N: ℕ) :
    phasedEdge q A₀ x d Y d₀ u v r B N (fun _ _ => 1) = chainEdge q A₀ x d Y d₀ u v r B N := by
  unfold phasedEdge chainEdge
  congr 1
  funext s c
  simp [phasedEdgeCoef]
open scoped Classical in
def blockSum (N: ℕ) (𝒞: Finset (Finset (BirthAddr (K := K) x B N))): ℂ :=
  ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
    ∑ h ∈ histories x d Y d₀ u v r B N, chainWeight q A₀ s h *
      (∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0) *
        chainInit x d Y d₀ u v r B (chainEnd s h)
open scoped Classical in
theorem distinctSum_eq_sum_blockSum (N: ℕ) :
    distinctSum q A₀ x d Y d₀ u v r B N =
      ∑ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
        (blockCoef 𝒞 : ℂ) * blockSum q A₀ x d Y d₀ u v r B N 𝒞 := by
  have hpart : ∀ s : ChainState x d Y d₀ u v r B, ∀ h : History x d Y d₀ u v r N,
      (if BirthsDistinct (births s h) then (1 : ℂ) else 0) =
        ∑ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N), (blockCoef 𝒞 : ℂ) *
          ∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0 := by
    intro s h
    have := congrArg (Int.cast : ℤ → ℂ) (birthsDistinct_indicator_eq (births s h))
    push_cast at this
    exact this
  calc distinctSum q A₀ x d Y d₀ u v r B N
      = ∑ s, ∑ h ∈ histories x d Y d₀ u v r B N, ∑ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
          (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
            ((blockCoef 𝒞 : ℂ) * (chainWeight q A₀ s h *
              (∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0) *
                chainInit x d Y d₀ u v r B (chainEnd s h))) := by
        unfold distinctSum
        refine sum_congr rfl fun s _ => ?_
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [← mul_sum, ← boole_mul, hpart s h, sum_mul]
        congr 1
        exact sum_congr rfl fun 𝒞 _ => by ring
    _ = ∑ 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N),
          (blockCoef 𝒞 : ℂ) * blockSum q A₀ x d Y d₀ u v r B N 𝒞 := by
        rw [funext fun s => sum_comm (s := histories x d Y d₀ u v r B N)
          (t := blockSystems (BirthAddr (K := K) x B N)), sum_comm]
        refine sum_congr rfl fun 𝒞 _ => ?_
        rw [blockSum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun h _ => by ring
end Chain
section Bounds
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
theorem chainState_mem_band (s: ChainState x d Y d₀ u v r B) (i: Fin K)
    (k : Fin (padCount x + 1)) : s.2.1.1 i k ∈ band x (d.a i) := by
  have h := s.2.1.2
  unfold lists at h
  exact Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 i) k
theorem particle_mem_bandPrimes (xp: Particle x d): xp.1.1 ∈ bandPrimes x d := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 xp.2
  obtain ⟨ℓ, -, hℓ⟩ := mem_image.1 hxp
  rw [← hℓ]
  exact hp
theorem births_mem_bandPrimes {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    {h : History x d Y d₀ u v r N} (hh : h ∈ histories x d Y d₀ u v r B N) :
    ∀ a p, births s h a = some p → p ∈ bandPrimes x d := by
  rintro (⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩) p hp
  ·
    obtain rfl : s.2.1.1 i k = p := Option.some_injective _ hp
    exact mem_biUnion.2 ⟨i, mem_univ _, chainState_mem_band s i k⟩
  ·
    simp only [births] at hp
    split_ifs at hp
    obtain rfl := Option.some_injective _ hp
    have he := Fintype.mem_piFinset.1 (mem_product.1 hh).2 j
    simp only [edgeChoices, mem_product, Fintype.mem_piFinset] at he
    exact mem_biUnion.2 ⟨i, mem_univ _, (he.2.2.2.1 i).1⟩
  ·
    simp only [births] at hp
    have hmem := List.mem_of_getElem? hp
    rw [batchPrimes, Multiset.mem_sort, Multiset.mem_sum] at hmem
    obtain ⟨xp, -, hxp⟩ := hmem
    rw [Multiset.eq_of_mem_replicate hxp]
    exact particle_mem_bandPrimes xp
theorem chainMeasure_nonneg {N: ℕ} (hν: ∀ p ∈ bandPrimes x d, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) : 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
  mul_nonneg
    (prod_nonneg fun i _ => prod_nonneg fun k _ =>
      hν _ (mem_biUnion.2 ⟨i, mem_univ _, chainState_mem_band s i k⟩))
    (memWeight_nonneg (fun xp => hν _ (particle_mem_bandPrimes xp)) _)
variable (q x d) in
theorem primeWeight_le_two_div (hq: 0 ≤ q) {N p: ℕ} {i: Fin K}
    (hp : p ∈ band x (d.a i))
    (hV : 1 / 2 ≤ harmonicMass (band x (d.a i))) (hpN : 2 * (N + 1) ≤ p + 1) :
    0 ≤ primeWeight q x d N p ∧
      primeWeight q x d N p ≤ 2 / (harmonicMass (band x (d.a i)) * p) := by
  set V := harmonicMass (band x (d.a i)) with hVdef
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hb : 1 / 2 ≤ baseline q N p := by
    have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ N + 1 :=
      calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
            sum_le_sum fun j _ => by
              unfold dampDefect
              split_ifs <;> linarith [Real.sqrt_nonneg q]
        _ = N + 1 := by simp
    have hpN' : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast hpN
    have h : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    unfold baseline
    linarith
  have hmass : V ≤ primeMass x d p := by
    have hle := single_le_sum (s := univ)
      (f := fun i' => if p ∈ band x (d.a i') then harmonicMass (band x (d.a i')) else 0)
      (fun i' _ => by
        split_ifs
        · exact sum_nonneg fun p _ => by positivity
        · exact le_rfl) (mem_univ i)
    simpa [hp, primeMass] using hle
  have hV0 : 0 < V := by linarith
  have hpos : 0 < V * p / 2 := by positivity
  have hden : V * p / 2 ≤ primeMass x d p * ((p : ℝ) + 1) * baseline q N p :=
    calc V * p / 2 = V * p * (1 / 2) := by ring
      _ ≤ primeMass x d p * ((p : ℝ) + 1) * baseline q N p :=
          mul_le_mul (mul_le_mul hmass (by linarith) (by positivity) (by linarith)) hb
            (by norm_num) (mul_nonneg (by linarith) (by positivity))
  unfold primeWeight
  refine ⟨(one_div_pos.2 (hpos.trans_le hden)).le, ?_⟩
  calc 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p) ≤ 1 / (V * p / 2) :=
        one_div_le_one_div_of_le hpos hden
    _ = 2 / (V * p) := by field_simp
variable (q x d) in
theorem sum_band_primeWeight_le (hq: 0 ≤ q) {N: ℕ} {i: Fin K}
    (hV : 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hpN : ∀ p ∈ band x (d.a i), 2 * (N + 1) ≤ p + 1) :
    ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 2 := by
  have hV0 : 0 < harmonicMass (band x (d.a i)) := by linarith
  calc ∑ p ∈ band x (d.a i), primeWeight q x d N p
      ≤ ∑ p ∈ band x (d.a i), 2 / (harmonicMass (band x (d.a i)) * p) :=
        sum_le_sum fun p hp => (primeWeight_le_two_div q x d hq hp hV (hpN p hp)).2
    _ = 2 / harmonicMass (band x (d.a i)) * harmonicMass (band x (d.a i)) := by
        rw [harmonicMass, mul_sum]
        exact sum_congr rfl fun p _ => by rw [div_mul_div_comm, mul_one]
    _ = 2 := div_mul_cancel₀ _ hV0.ne'
theorem wnormSq_chainInit_le {N: ℕ} (hν₀: ∀ p ∈ bandPrimes x d, 0 ≤ primeWeight q x d N p)
    (hν : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 2) :
    wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B) ≤
      2 ^ (K * (padCount x + 1)) := by
  have hpt : ∀ s : ChainState x d Y d₀ u v r B,
      chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ ^ 2 =
        (if s.1.1 = (1, 0) then 1 else 0) *
          ((∏ i, ∏ k, primeWeight q x d N (s.2.1.1 i k)) *
            if memSize s.2.2.1 = 0 then 1 else 0) := by
    intro s
    unfold chainInit chainMeasure
    by_cases h₁ : s.1.1 = (1, 0) <;> by_cases h₂ : memSize s.2.2.1 = 0 <;> simp [h₁, h₂]
    have h0 : ∀ xp, s.2.2.1 xp = 0 := fun xp => by
      have := le_memSize s.2.2.1 xp
      omega
    simp [memWeight, h0]
  have hz : ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      (if z.1 = (1, 0) then (1 : ℝ) else 0) ≤ 1 := by
    have hc : #(univ.filter fun z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
        z.1 = (1, 0)) ≤ 1 :=
      card_le_one.2 fun a ha b hb =>
        Subtype.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    rw [sum_boole]
    exact_mod_cast hc
  have hS : ∑ S : MemState (Particle x d) B, (if memSize S.1 = 0 then (1 : ℝ) else 0) ≤ 1 := by
    have hc : #(univ.filter fun S : MemState (Particle x d) B => memSize S.1 = 0) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => Subtype.ext (funext fun xp => ?_)
      have ha' := le_memSize a.1 xp
      have hb' := le_memSize b.1 xp
      rw [(mem_filter.1 ha).2] at ha'
      rw [(mem_filter.1 hb).2] at hb'
      omega
    rw [sum_boole]
    exact_mod_cast hc
  have hlists : ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k) ≤
      2 ^ (K * (padCount x + 1)) :=
    calc ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)
        = ∑ a ∈ lists x d (padCount x), ∏ i, ∏ k, primeWeight q x d N (a i k) :=
          sum_coe_sort _ (fun a : Lists K (padCount x) => ∏ i, ∏ k, primeWeight q x d N (a i k))
      _ ≤ ∑ a ∈ Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (padCount x + 1) =>
            band x (d.a i), ∏ i, ∏ k, primeWeight q x d N (a i k) := by
          refine sum_le_sum_of_subset_of_nonneg (by unfold lists; exact filter_subset _ _)
            fun a ha _ => prod_nonneg fun i _ => prod_nonneg fun k _ => hν₀ _ ?_
          exact mem_biUnion.2 ⟨i, mem_univ _,
            Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 ha i) k⟩
      _ = ∏ i, ∑ a ∈ Fintype.piFinset fun _ : Fin (padCount x + 1) => band x (d.a i),
            ∏ k, primeWeight q x d N (a k) :=
          (prod_univ_sum (fun i => Fintype.piFinset fun _ : Fin (padCount x + 1) =>
            band x (d.a i)) fun i a => ∏ k, primeWeight q x d N (a k)).symm
      _ = ∏ i, ∏ _k : Fin (padCount x + 1), ∑ p ∈ band x (d.a i), primeWeight q x d N p :=
          prod_congr rfl fun i _ => sum_prod_piFinset _ _
      _ ≤ ∏ _i : Fin K, ∏ _k : Fin (padCount x + 1), (2 : ℝ) :=
          prod_le_prod₀ (fun i _ => prod_nonneg fun k _ =>
              sum_nonneg fun p hp => hν₀ p (mem_biUnion.2 ⟨i, mem_univ _, hp⟩))
            fun i _ => prod_le_prod₀ (fun k _ =>
              sum_nonneg fun p hp => hν₀ p (mem_biUnion.2 ⟨i, mem_univ _, hp⟩))
              fun k _ => hν i
      _ = 2 ^ (K * (padCount x + 1)) := by
          rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm]
  have hL : 0 ≤ ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k) :=
    sum_nonneg fun a _ => prod_nonneg fun i _ => prod_nonneg fun k _ =>
      hν₀ _ (mem_biUnion.2 ⟨i, mem_univ _,
        Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 a.2).1 i) k⟩)
  calc wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B)
      = ∑ s : ChainState x d Y d₀ u v r B, (if s.1.1 = (1, 0) then 1 else 0) *
          ((∏ i, ∏ k, primeWeight q x d N (s.2.1.1 i k)) *
            if memSize s.2.2.1 = 0 then 1 else 0) := sum_congr rfl fun s _ => hpt s
    _ = (∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
          (if z.1 = (1, 0) then (1 : ℝ) else 0)) *
        ((∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)) *
          ∑ S : MemState (Particle x d) B, (if memSize S.1 = 0 then (1 : ℝ) else 0)) := by
        rw [sum_mul_sum, sum_mul_sum]
        simp only [Fintype.sum_prod_type, mul_sum]
    _ ≤ 1 * ((∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)) * 1) := by
        gcongr
    _ ≤ 2 ^ (K * (padCount x + 1)) := by rw [one_mul, mul_one]; exact hlists
theorem normLe_phasedProduct {N: ℕ} {L G Ce C₀: ℝ} (hL: 1 ≤ L) (hCe: 0 ≤ Ce + G)
    (hC₀ : 0 ≤ C₀) (hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s)
    (hG : ∀ (j : ℕ) (ψ : Fin B → Option ℕ → ℂ), (∀ k o, ‖ψ k o‖ ≤ 1) →
      NormLe (chainMeasure q x d Y d₀ u v r B N) (chainMeasure q x d Y d₀ u v r B N)
        (phasedGhost q x d Y d₀ u v r B N j ψ) C₀)
    (hE : ∀ ψ : Fin K → Option ℕ → ℂ, (∀ i o, ‖ψ i o‖ ≤ 1) →
      NormLe (chainMeasure q x d Y d₀ u v r B N) (chainMeasure q x d Y d₀ u v r B N)
        (phasedEdge q A₀ x d Y d₀ u v r B N ψ) (L ^ Ce))
    (hE₀ : NormLe (chainMeasure q x d Y d₀ u v r B N) (chainMeasure q x d Y d₀ u v r B N)
      (chainEdge q A₀ x d Y d₀ u v r B N) (L ^ (-G)))
    {U : Finset (BirthAddr (K := K) x B N)} {ψ : BirthAddr (K := K) x B N → Option ℕ → ℂ}
    (hψ : ∀ a o, ‖ψ a o‖ ≤ 1) (hψU : ∀ a ∉ U, ψ a = fun _ => 1) :
    NormLe (chainMeasure q x d Y d₀ u v r B N) (chainMeasure q x d Y d₀ u v r B N)
      (phasedProduct q A₀ x d Y d₀ u v r B N ψ)
      (C₀ ^ (N + 1) * L ^ (-G * N + (Ce + G) * #U)) := by
  have hL0 : 0 < L := by linarith
  set m : Fin N → ℕ := fun j =>
    #(univ.filter fun i : Fin K => (.inr (.inl (j, i)) : BirthAddr (K := K) x B N) ∈ U) with hm
  have hstep : ∀ j ∈ List.finRange N, NormLe (chainMeasure q x d Y d₀ u v r B N)
      (chainMeasure q x d Y d₀ u v r B N)
      (fun g => phasedGhost q x d Y d₀ u v r B N j (fun k => ψ (.inr (.inr (j.castSucc, k))))
        (phasedEdge q A₀ x d Y d₀ u v r B N (fun i => ψ (.inr (.inl (j, i)))) g))
      (C₀ * L ^ (-G + (Ce + G) * m j)) := by
    intro j _
    refine NormLe.comp (hG j _ fun k o => hψ _ o) ?_
    by_cases hj : m j = 0
    ·
      have hone : (fun i => ψ (.inr (.inl (j, i)))) = fun _ _ => 1 := by
        funext i
        refine hψU _ fun hi => ?_
        rw [hm, card_eq_zero, filter_eq_empty_iff] at hj
        exact hj (mem_univ i) hi
      rw [hone, phasedEdge_one, hj, Nat.cast_zero, mul_zero, add_zero]
      exact hE₀
    ·
      have h1 : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      refine NormLe.mono hμ (Real.rpow_nonneg hL0.le _) ?_ (hE _ fun i o => hψ _ o)
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      have : (Ce + G) * 1 ≤ (Ce + G) * m j := mul_le_mul_of_nonneg_left h1 hCe
      linarith
  have hfold := normLe_foldr _ (fun j : Fin N => C₀ * L ^ (-G + (Ce + G) * m j))
    (hG N (fun k => ψ (.inr (.inr (Fin.last N, k)))) fun k o => hψ _ o) (List.finRange N) hstep
  have hmU : ∑ j, m j ≤ #U := by
    have hsum : ∑ j, m j = #((univ : Finset (Fin N × Fin K)).filter fun ji =>
        (.inr (.inl ji) : BirthAddr (K := K) x B N) ∈ U) := by
      simp only [hm, card_filter, Fintype.sum_prod_type]
    rw [hsum]
    refine card_le_card_of_injOn (fun ji => .inr (.inl ji)) (fun ji hji => (mem_filter.1 hji).2)
      fun a _ b _ hab => ?_
    exact Sum.inl_injective (Sum.inr_injective hab)
  have hmU' : ∑ j, (m j : ℝ) ≤ #U := by exact_mod_cast hmU
  have hconst : ((List.finRange N).map fun j : Fin N => C₀ * L ^ (-G + (Ce + G) * m j)).prod *
      C₀ = C₀ ^ (N + 1) * L ^ (-G * N + (Ce + G) * ∑ j, (m j : ℝ)) := by
    rw [← Fin.prod_univ_def, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← Real.rpow_sum_of_pos hL0, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      ← mul_sum, nsmul_eq_mul, pow_succ]
    ring_nf
  rw [hconst] at hfold
  refine NormLe.mono hμ (by positivity) ?_ hfold
  gcongr
open scoped Classical in
theorem norm_blockSum_le {N: ℕ} (hμ: ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s)
    {𝒞 : Finset (Finset (BirthAddr (K := K) x B N))}
    (h𝒞 : 𝒞 ∈ blockSystems (BirthAddr (K := K) x B N)) {P : ℕ} (hP : 0 < P)
    (hβ : ∀ s : ChainState x d Y d₀ u v r B, ∀ h ∈ histories x d Y d₀ u v r B N, ∀ a p,
      births s h a = some p → p < P)
    {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ ψ : BirthAddr (K := K) x B N → Option ℕ → ℂ, (∀ a o, ‖ψ a o‖ ≤ 1) →
      (∀ a ∉ 𝒞.biUnion id, ψ a = fun _ => 1) →
      NormLe (chainMeasure q x d Y d₀ u v r B N) (chainMeasure q x d Y d₀ u v r B N)
        (phasedProduct q A₀ x d Y d₀ u v r B N ψ) c) :
    ‖blockSum q A₀ x d Y d₀ u v r B N 𝒞‖ ≤
      c * wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B) := by
  obtain ⟨ψ, hψ, hψU, hid⟩ := exists_blockPhase h𝒞 hP
  set F := Fintype.piFinset fun _ : BirthAddr (K := K) x B N => range P with hF
  set Q := Fintype.card (BirthAddr (K := K) x B N) with hQ
  set ι : (BirthAddr (K := K) x B N → ℕ) → ChainState x d Y d₀ u v r B → ℂ := fun κ s =>
    ∏ a : Fin K × Fin (padCount x + 1), ψ κ (.inl a) (some (s.2.1.1 a.1 a.2)) with hι
  have hs : ∀ s, ∑ h ∈ histories x d Y d₀ u v r B N, chainWeight q A₀ s h *
      (∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0) *
        chainInit x d Y d₀ u v r B (chainEnd s h) =
      ((P : ℂ) ^ Q)⁻¹ * ∑ κ ∈ F,
        ι κ s * phasedProduct q A₀ x d Y d₀ u v r B N (ψ κ) (chainInit x d Y d₀ u v r B) s := by
    intro s
    calc ∑ h ∈ histories x d Y d₀ u v r B N, chainWeight q A₀ s h *
          (∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0) *
            chainInit x d Y d₀ u v r B (chainEnd s h)
        = ∑ h ∈ histories x d Y d₀ u v r B N, chainWeight q A₀ s h *
          (((P : ℂ) ^ Q)⁻¹ * ∑ κ ∈ F, ∏ a, ψ κ a (births s h a)) *
            chainInit x d Y d₀ u v r B (chainEnd s h) :=
          sum_congr rfl fun h hh => by rw [hid _ (hβ s h hh)]
      _ = ((P : ℂ) ^ Q)⁻¹ * ∑ κ ∈ F, ∑ h ∈ histories x d Y d₀ u v r B N,
          chainWeight q A₀ s h * (∏ a, ψ κ a (births s h a)) *
            chainInit x d Y d₀ u v r B (chainEnd s h) := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ((P : ℂ) ^ Q)⁻¹ * ∑ κ ∈ F, ι κ s *
          phasedProduct q A₀ x d Y d₀ u v r B N (ψ κ) (chainInit x d Y d₀ u v r B) s := by
          congr 1
          refine sum_congr rfl fun κ _ => ?_
          rw [phasedProduct_eq_sum_history, mul_sum]
          refine sum_congr rfl fun h _ => ?_
          have hinit : ∀ a : Fin K × Fin (padCount x + 1),
              births s h (.inl a) = some (s.2.1.1 a.1 a.2) := fun a => rfl
          rw [Fintype.prod_sum_type]
          simp only [hinit, hι]
          ring
  have hsum : blockSum q A₀ x d Y d₀ u v r B N 𝒞 = ((P : ℂ) ^ Q)⁻¹ * ∑ κ ∈ F, ∑ s,
      (chainMeasure q x d Y d₀ u v r B N s : ℂ) * (chainInit x d Y d₀ u v r B s * ι κ s) *
        phasedProduct q A₀ x d Y d₀ u v r B N (ψ κ) (chainInit x d Y d₀ u v r B) s := by
    rw [blockSum]
    simp only [hs, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hκ : ∀ κ ∈ F, ‖∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) *
      (chainInit x d Y d₀ u v r B s * ι κ s) *
        phasedProduct q A₀ x d Y d₀ u v r B N (ψ κ) (chainInit x d Y d₀ u v r B) s‖ ≤
      c * wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B) :=
    fun κ _ => norm_sum_mul_le_of_normLe hμ hc (hT (ψ κ) (hψ κ) (hψU κ)) fun s => by
      have hι1 : ‖ι κ s‖ ≤ 1 := by
        rw [hι, norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hψ κ _ _
      rw [norm_mul]
      calc ‖chainInit x d Y d₀ u v r B s‖ * ‖ι κ s‖ ≤ ‖chainInit x d Y d₀ u v r B s‖ * 1 :=
            mul_le_mul_of_nonneg_left hι1 (norm_nonneg _)
        _ = ‖chainInit x d Y d₀ u v r B s‖ := mul_one _
  have hcard : (#F : ℝ) = (P : ℝ) ^ Q := by
    rw [hF, Fintype.card_piFinset, prod_const, card_range, card_univ]
    push_cast
    rfl
  have hPQ : (0 : ℝ) < (P : ℝ) ^ Q := by positivity
  rw [hsum, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((P : ℝ) ^ Q)⁻¹ * ‖∑ κ ∈ F, ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) *
        (chainInit x d Y d₀ u v r B s * ι κ s) *
          phasedProduct q A₀ x d Y d₀ u v r B N (ψ κ) (chainInit x d Y d₀ u v r B) s‖
      ≤ ((P : ℝ) ^ Q)⁻¹ * ∑ _κ ∈ F,
          c * wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hκ)) (by positivity)
    _ = c * wnormSq (chainMeasure q x d Y d₀ u v r B N) (chainInit x d Y d₀ u v r B) := by
        rw [sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hPQ.ne', one_mul]
open scoped Classical in
theorem norm_blockSum_le_realized {N: ℕ} (hμ: ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B N s)
    (𝒞 : Finset (Finset (BirthAddr (K := K) x B N))) :
    ‖blockSum q A₀ x d Y d₀ u v r B N 𝒞‖ ≤
      ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ *
        ∑ h ∈ histories x d Y d₀ u v r B N,
          ‖chainWeight q A₀ s h‖ * ‖chainInit x d Y d₀ u v r B (chainEnd s h)‖ *
            ∏ C ∈ 𝒞, (if BlockRealized (births s h) C then 1 else 0) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ s)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_))
    (mul_nonneg (hμ s) (norm_nonneg _))
  refine sum_congr rfl fun h _ => ?_
  have hind : ‖(∏ C ∈ 𝒞, if BlockRealized (births s h) C then 1 else 0 : ℂ)‖ =
      ∏ C ∈ 𝒞, (if BlockRealized (births s h) C then 1 else 0 : ℝ) := by
    rw [norm_prod]
    exact prod_congr rfl fun C _ => by split_ifs <;> simp
  rw [norm_mul, norm_mul, hind]
  ring
end Bounds
theorem two_mul_momentPower_mem {x: ℝ} (hL: 0 < Real.log x) :
    Real.log x ^ (1 / 2 : ℝ) ≤ ((2 * momentPower x : ℕ) : ℝ) ∧
      ((2 * momentPower x : ℕ) : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) + 2 := by
  have hpos : 0 < Real.log x ^ (1 / 2 : ℝ) / 2 := by positivity
  have h₁ : Real.log x ^ (1 / 2 : ℝ) / 2 ≤ momentPower x := Nat.le_ceil _
  have h₂ : (momentPower x : ℝ) < Real.log x ^ (1 / 2 : ℝ) / 2 + 1 :=
    Nat.ceil_lt_add_one hpos.le
  push_cast
  constructor <;> linarith
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
section Cap
variable {q A₀ x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B B' : ℕ}
theorem chainVisit_zero {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) : chainVisit s h 0 = s :=
  rfl
theorem chainVisit_succ {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) (j : Fin N) :
    chainVisit s h j.succ = chainEdgeOut x d Y d₀ u v r B
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j) := by
  simp only [chainVisit, Fin.induction_succ]
def capEmbed (hB: B ≤ B') (s: ChainState x d Y d₀ u v r B): ChainState x d Y d₀ u v r B' :=
  (s.1, s.2.1, ⟨s.2.2.1, mem_memStates.2 ((mem_memStates.1 s.2.2.2).trans hB)⟩)
theorem capEmbed_injective (hB: B ≤ B') :
    Function.Injective (capEmbed (x := x) (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v)
      (r := r) hB) := by
  rintro ⟨z, l, S⟩ ⟨z', l', S'⟩ h
  simp only [capEmbed, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  have hS : S = S' := Subtype.ext (Subtype.mk.inj h)
  rw [hS]
theorem mem_range_capEmbed (hB: B ≤ B') {s: ChainState x d Y d₀ u v r B'}
    (hs : memSize s.2.2.1 ≤ B) : s ∈ Set.range (capEmbed hB) :=
  ⟨(s.1, s.2.1, ⟨s.2.2.1, mem_memStates.2 hs⟩), rfl⟩
theorem memSize_capEmbed_le (hB: B ≤ B') (s: ChainState x d Y d₀ u v r B) :
    memSize (capEmbed hB s).2.2.1 ≤ B :=
  mem_memStates.1 s.2.2.2
theorem GhostValid.mono {X: Type*} [Fintype X] [DecidableEq X] {hit: X → Prop}
    [DecidablePred hit] {S : X → ℕ} {c : (X → ℕ) × (X → ℕ)} (h : GhostValid hit B S c)
    (hB : B ≤ B') : GhostValid hit B' S c :=
  ⟨h.1, h.2.1, h.2.2.trans hB⟩
theorem GhostValid.memSize_le {X: Type*} [Fintype X] [DecidableEq X] {hit: X → Prop}
    [DecidablePred hit] {S : X → ℕ} {c : (X → ℕ) × (X → ℕ)} (h : GhostValid hit B S c) :
    memSize c.2 ≤ B :=
  le_trans (sum_le_sum fun x _ => by omega) h.2.2
theorem ghostOut_val_of_valid {X: Type*} [Fintype X] [DecidableEq X] {hit: X → Prop}
    [DecidablePred hit] {S : MemState X B} {c : (X → ℕ) × (X → ℕ)}
    (h : GhostValid hit B S.1 c) : (ghostOut hit B S c).1 = fun x => S.1 x - c.1 x + c.2 x := by
  rw [ghostOut, dite_eq_left h]
theorem ghostOut_val_of_not {X: Type*} [Fintype X] [DecidableEq X] {hit: X → Prop}
    [DecidablePred hit] {S : MemState X B} {c : (X → ℕ) × (X → ℕ)}
    (h : ¬ GhostValid hit B S.1 c) : (ghostOut hit B S c).1 = S.1 := by
  rw [ghostOut, dite_eq_right h]
theorem ghostValid_of_chainGhostCoef_ne_zero {N j: ℕ} {t: ChainState x d Y d₀ u v r B}
    {c : GhostChoice x d} (hc : chainGhostCoef q x d Y d₀ u v r B N j t c ≠ 0) :
    GhostValid (HitsAt x d t.1.1) B t.2.2.1 c := by
  by_contra hv
  exact hc (by rw [chainGhostCoef, ghostCoef, ite_eq_right hv])
private theorem chainGhostOut_capEmbed_of_iff (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d)
    (hiff : GhostValid (HitsAt x d t.1.1) B' t.2.2.1 c ↔
      GhostValid (HitsAt x d t.1.1) B t.2.2.1 c) :
    chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c =
      capEmbed hB (chainGhostOut x d Y d₀ u v r B t c) := by
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  change (ghostOut (HitsAt x d t.1.1) B' (capEmbed hB t).2.2 c).1 =
    (ghostOut (HitsAt x d t.1.1) B t.2.2 c).1
  by_cases hv : GhostValid (HitsAt x d t.1.1) B' t.2.2.1 c
  · rw [ghostOut_val_of_valid (S := (capEmbed hB t).2.2) hv,
      ghostOut_val_of_valid (S := t.2.2) (hiff.1 hv)]
    rfl
  · rw [ghostOut_val_of_not (S := (capEmbed hB t).2.2) hv,
      ghostOut_val_of_not (S := t.2.2) (fun h => hv (hiff.2 h))]
    rfl
private theorem chainGhostCoef_capEmbed_of_iff (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d)
    (hiff : GhostValid (HitsAt x d t.1.1) B' t.2.2.1 c ↔ GhostValid (HitsAt x d t.1.1) B t.2.2.1 c)
    (N j : ℕ) :
    chainGhostCoef q x d Y d₀ u v r B' N j (capEmbed hB t) c =
      chainGhostCoef q x d Y d₀ u v r B N j t c := by
  by_cases hv : GhostValid (HitsAt x d t.1.1) B' t.2.2.1 c
  · rw [chainGhostCoef, chainGhostCoef, ghostCoef, ghostCoef,
      ite_eq_left (show GhostValid (HitsAt x d (capEmbed hB t).1.1) B' (capEmbed hB t).2.2.1 c
        from hv), ite_eq_left (hiff.1 hv)]
    rfl
  · rw [chainGhostCoef, chainGhostCoef, ghostCoef, ghostCoef,
      ite_eq_right (show ¬ GhostValid (HitsAt x d (capEmbed hB t).1.1) B'
        (capEmbed hB t).2.2.1 c from hv), ite_eq_right (fun h => hv (hiff.2 h))]
private theorem ghostValid_iff_of_le (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d)
    (hc : memSize (chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) :
    GhostValid (HitsAt x d t.1.1) B' t.2.2.1 c ↔ GhostValid (HitsAt x d t.1.1) B t.2.2.1 c := by
  refine ⟨fun hv => ⟨hv.1, hv.2.1, ?_⟩, fun hv => hv.mono hB⟩
  have h := hc
  change memSize (ghostOut (HitsAt x d t.1.1) B' (capEmbed hB t).2.2 c).1 ≤ B at h
  rw [ghostOut_val_of_valid (S := (capEmbed hB t).2.2) hv] at h
  exact h
theorem chainGhostOut_capEmbed (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d)
    (hc : memSize (chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) :
    chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c =
      capEmbed hB (chainGhostOut x d Y d₀ u v r B t c) :=
  chainGhostOut_capEmbed_of_iff hB t c (ghostValid_iff_of_le hB t c hc)
theorem chainGhostCoef_capEmbed (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : GhostChoice x d)
    (hc : memSize (chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) (N j : ℕ) :
    chainGhostCoef q x d Y d₀ u v r B' N j (capEmbed hB t) c =
      chainGhostCoef q x d Y d₀ u v r B N j t c :=
  chainGhostCoef_capEmbed_of_iff hB t c (ghostValid_iff_of_le hB t c hc) N j
theorem memSize_chainGhostOut_capEmbed_le (hB: B ≤ B') {N j: ℕ}
    {t : ChainState x d Y d₀ u v r B} {c : GhostChoice x d}
    (hc : chainGhostCoef q x d Y d₀ u v r B N j t c ≠ 0) :
    memSize (chainGhostOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B := by
  have hv := ghostValid_of_chainGhostCoef_ne_zero hc
  rw [chainGhostOut_capEmbed_of_iff hB t c ⟨fun _ => hv, fun h => h.mono hB⟩]
  exact memSize_capEmbed_le hB _
theorem edgeValid_capEmbed (hB: B ≤ B') {t: ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (h : EdgeValid x d Y d₀ u v r B t c) :
    EdgeValid x d Y d₀ u v r B' (capEmbed hB t) c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    mem_memStates.2 ((mem_memStates.1 h.2.2.2.2.2.2.2.2.2).trans hB)⟩
theorem edgeValid_of_capEmbed (hB: B ≤ B') {t: ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (h : EdgeValid x d Y d₀ u v r B' (capEmbed hB t) c)
    (hm : memSize (edgeMem t c) ≤ B) : EdgeValid x d Y d₀ u v r B t c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, mem_memStates.2 hm⟩
private theorem edgeValid_iff_of_le (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r)
    (hc : memSize (chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) :
    EdgeValid x d Y d₀ u v r B' (capEmbed hB t) c ↔ EdgeValid x d Y d₀ u v r B t c := by
  refine ⟨fun hv => edgeValid_of_capEmbed hB hv ?_, edgeValid_capEmbed hB⟩
  have h := hc
  rw [chainEdgeOut, dite_eq_left hv] at h
  exact h
private theorem chainEdge_capEmbed_of_iff (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r)
    (hiff : EdgeValid x d Y d₀ u v r B' (capEmbed hB t) c ↔ EdgeValid x d Y d₀ u v r B t c) :
    chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c =
        capEmbed hB (chainEdgeOut x d Y d₀ u v r B t c) ∧
      ∀ N, chainEdgeCoef q A₀ x d Y d₀ u v r B' N (capEmbed hB t) c =
        chainEdgeCoef q A₀ x d Y d₀ u v r B N t c := by
  by_cases hv : EdgeValid x d Y d₀ u v r B' (capEmbed hB t) c
  · refine ⟨?_, fun N => ?_⟩
    · rw [chainEdgeOut, chainEdgeOut, dite_eq_left hv, dite_eq_left (hiff.1 hv)]
      rfl
    · rw [chainEdgeCoef, chainEdgeCoef, ite_eq_left hv, ite_eq_left (hiff.1 hv)]
      rfl
  · refine ⟨?_, fun N => ?_⟩
    · rw [chainEdgeOut, chainEdgeOut, dite_eq_right hv, dite_eq_right (fun h => hv (hiff.2 h))]
    · rw [chainEdgeCoef, chainEdgeCoef, ite_eq_right hv, ite_eq_right (fun h => hv (hiff.2 h))]
theorem chainEdgeOut_capEmbed (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r)
    (hc : memSize (chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) :
    chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c =
      capEmbed hB (chainEdgeOut x d Y d₀ u v r B t c) :=
  (chainEdge_capEmbed_of_iff (q := 0) (A₀ := 0) hB t c (edgeValid_iff_of_le hB t c hc)).1
theorem chainEdgeCoef_capEmbed (hB: B ≤ B') (t: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r)
    (hc : memSize (chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B) (N : ℕ) :
    chainEdgeCoef q A₀ x d Y d₀ u v r B' N (capEmbed hB t) c =
      chainEdgeCoef q A₀ x d Y d₀ u v r B N t c :=
  (chainEdge_capEmbed_of_iff hB t c (edgeValid_iff_of_le hB t c hc)).2 N
theorem memSize_chainEdgeOut_capEmbed_le (hB: B ≤ B') {N: ℕ}
    {t : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : chainEdgeCoef q A₀ x d Y d₀ u v r B N t c ≠ 0) :
    memSize (chainEdgeOut x d Y d₀ u v r B' (capEmbed hB t) c).2.2.1 ≤ B := by
  have hv : EdgeValid x d Y d₀ u v r B t c := by
    by_contra hv
    exact hc (by rw [chainEdgeCoef, ite_eq_right hv])
  rw [(chainEdge_capEmbed_of_iff (q := q) (A₀ := A₀) hB t c
    ⟨fun _ => hv, edgeValid_capEmbed hB⟩).1]
  exact memSize_capEmbed_le hB _
variable (B) in
def StaysBelow {N: ℕ} (s: ChainState x d Y d₀ u v r B') (h: History x d Y d₀ u v r N) :
    Prop :=
  ∀ j, memSize (chainVisit s h j).2.2.1 ≤ B ∧
    memSize (chainGhostOut x d Y d₀ u v r B' (chainVisit s h j) (h.1 j)).2.2.1 ≤ B
theorem chainVisit_capEmbed_of_staysBelow (hB: B ≤ B') {N: ℕ}
    {s : ChainState x d Y d₀ u v r B} {h : History x d Y d₀ u v r N}
    (hs : StaysBelow B (capEmbed hB s) h) (j : Fin (N + 1)) :
    chainVisit (capEmbed hB s) h j = capEmbed hB (chainVisit s h j) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hg := chainGhostOut_capEmbed hB (chainVisit s h j.castSucc) (h.1 j.castSucc)
      (by have := (hs j.castSucc).2; rwa [ih] at this)
    have he := chainEdgeOut_capEmbed hB
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j)
      (by have := (hs j.succ).1; rwa [chainVisit_succ, ih, hg] at this)
    rw [chainVisit_succ, chainVisit_succ, ih, hg, he]
theorem chainWeight_capEmbed_of_staysBelow (hB: B ≤ B') {N: ℕ}
    {s : ChainState x d Y d₀ u v r B} {h : History x d Y d₀ u v r N}
    (hs : StaysBelow B (capEmbed hB s) h) :
    chainWeight q A₀ (capEmbed hB s) h = chainWeight q A₀ s h ∧
      chainEnd (capEmbed hB s) h = capEmbed hB (chainEnd s h) := by
  have hv := chainVisit_capEmbed_of_staysBelow hB hs
  have hc : ∀ j, memSize (chainGhostOut x d Y d₀ u v r B' (capEmbed hB (chainVisit s h j))
      (h.1 j)).2.2.1 ≤ B := fun j => by have := (hs j).2; rwa [hv j] at this
  have hg : ∀ j, chainGhostOut x d Y d₀ u v r B' (chainVisit (capEmbed hB s) h j) (h.1 j) =
      capEmbed hB (chainGhostOut x d Y d₀ u v r B (chainVisit s h j) (h.1 j)) := fun j => by
    rw [hv j]
    exact chainGhostOut_capEmbed hB _ _ (hc j)
  refine ⟨?_, ?_⟩
  · rw [chainWeight, chainWeight]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun j _ => ?_
      rw [hv j]
      exact chainGhostCoef_capEmbed hB _ _ (hc j) _ _
    · refine prod_congr rfl fun j _ => ?_
      rw [hg j.castSucc]
      refine chainEdgeCoef_capEmbed hB _ (h.2 j) ?_ N
      have := (hs j.succ).1
      rwa [chainVisit_succ, hg j.castSucc] at this
  · unfold chainEnd
    exact hg (Fin.last N)
theorem coef_ne_zero_of_chainWeight_ne_zero {N: ℕ} {s: ChainState x d Y d₀ u v r B}
    {h : History x d Y d₀ u v r N} (hw : chainWeight q A₀ s h ≠ 0) :
    (∀ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j) ≠ 0) ∧
      ∀ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B N
        (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc))
          (h.2 j) ≠ 0 := by
  unfold chainWeight at hw
  rw [mul_ne_zero_iff, prod_ne_zero_iff, prod_ne_zero_iff] at hw
  exact ⟨fun j => hw.1 j (mem_univ j), fun j => hw.2 j (mem_univ j)⟩
theorem staysBelow_capEmbed_of_ne_zero (hB: B ≤ B') {N: ℕ}
    {s : ChainState x d Y d₀ u v r B} {h : History x d Y d₀ u v r N}
    (hw : chainWeight q A₀ s h ≠ 0) : StaysBelow B (capEmbed hB s) h := by
  obtain ⟨hG, hE⟩ := coef_ne_zero_of_chainWeight_ne_zero hw
  have hv : ∀ j, chainVisit (capEmbed hB s) h j = capEmbed hB (chainVisit s h j) := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hg := chainGhostOut_capEmbed hB (chainVisit s h j.castSucc) (h.1 j.castSucc)
        (memSize_chainGhostOut_capEmbed_le hB (hG j.castSucc))
      have he := chainEdgeOut_capEmbed hB _ (h.2 j)
        (memSize_chainEdgeOut_capEmbed_le hB (hE j))
      rw [chainVisit_succ, chainVisit_succ, ih, hg, he]
  intro j
  rw [hv j, chainGhostOut_capEmbed hB _ _ (memSize_chainGhostOut_capEmbed_le hB (hG j))]
  exact ⟨memSize_capEmbed_le hB _, memSize_capEmbed_le hB _⟩
theorem mem_histories_of_ne_zero {N: ℕ} {s: ChainState x d Y d₀ u v r B}
    {h : History x d Y d₀ u v r N} (hw : chainWeight q A₀ s h ≠ 0)
    (hh : ∀ j, h.2 j ∈ edgeChoices x d Y d₀ u v r) : h ∈ histories x d Y d₀ u v r B N := by
  obtain ⟨hG, -⟩ := coef_ne_zero_of_chainWeight_ne_zero hw
  simp only [histories, mem_product, Fintype.mem_piFinset]
  refine ⟨fun j => ?_, hh⟩
  have hv := ghostValid_of_chainGhostCoef_ne_zero (hG j)
  have hS := mem_memStates.1 (chainVisit s h j).2.2.2
  simp only [multBox, Fintype.mem_piFinset, mem_range]
  refine ⟨fun xp => ?_, fun xp => ?_⟩
  · have h₁ := hv.1 xp
    have h₂ := le_memSize (chainVisit s h j).2.2.1 xp
    unfold hitPart at h₁
    split_ifs at h₁ <;> omega
  · have h₁ := le_memSize (h.1 j).2 xp
    have h₂ := hv.memSize_le
    omega
theorem birthsDistinct_comp_iff {α β: Type*} {φ: α → β} (hφ: Function.Injective φ)
    {b : β → Option ℕ} (hb : ∀ a ∉ Set.range φ, b a = none) :
    BirthsDistinct (b ∘ φ) ↔ BirthsDistinct b := by
  constructor
  · intro h a a' p ha ha'
    obtain ⟨c, rfl⟩ : a ∈ Set.range φ := by
      by_contra hc
      rw [hb a hc] at ha
      exact absurd ha (by simp)
    obtain ⟨c', rfl⟩ : a' ∈ Set.range φ := by
      by_contra hc
      rw [hb a' hc] at ha'
      exact absurd ha' (by simp)
    rw [h c c' p ha ha']
  · intro h c c' p hc hc'
    exact hφ (h _ _ p hc hc')
theorem batchPrimes_length_eq_memSize (n: Particle x d → ℕ) :
    (batchPrimes x d n).length = memSize n := by
  simp [batchPrimes, memSize, Multiset.card_sum]
theorem birthsDistinct_capEmbed_iff (hB: B ≤ B') {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    {h : History x d Y d₀ u v r N} (hh : ∀ j, memSize (h.1 j).2 ≤ B) :
    BirthsDistinct (births (capEmbed hB s) h) ↔ BirthsDistinct (births s h) := by
  set φ : BirthAddr (K := K) x B N → BirthAddr (K := K) x B' N :=
    Sum.map id (Sum.map id (Prod.map id (Fin.castLE hB))) with hφ
  have hinj : Function.Injective φ :=
    Function.Injective.sumMap Function.injective_id
      (Function.Injective.sumMap Function.injective_id
        (Function.Injective.prodMap Function.injective_id (Fin.castLE_injective hB)))
  have hcomp : births (capEmbed hB s) h ∘ φ = births s h := by
    funext a
    rcases a with ⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩ <;> rfl
  rw [← hcomp, birthsDistinct_comp_iff hinj]
  rintro (⟨i, k⟩ | ⟨j, i⟩ | ⟨j, k⟩) ha
  · exact absurd ⟨Sum.inl (i, k), rfl⟩ ha
  · exact absurd ⟨Sum.inr (Sum.inl (j, i)), rfl⟩ ha
  · have hk : B ≤ k.1 := by
      by_contra hk
      exact ha ⟨Sum.inr (Sum.inr (j, ⟨k.1, by omega⟩)), rfl⟩
    show (batchPrimes x d (h.1 j).2)[k.1]? = none
    rw [List.getElem?_eq_none_iff, batchPrimes_length_eq_memSize]
    exact (hh j).trans hk
open scoped Classical in
theorem sum_histories_capEmbed (hB: B ≤ B') (N: ℕ) (s: ChainState x d Y d₀ u v r B) :
    ∑ h ∈ (histories x d Y d₀ u v r B N).filter (fun h => BirthsDistinct (births s h)),
        chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h) =
      ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
          (fun h => BirthsDistinct (births (capEmbed hB s) h))).filter
          (fun h => StaysBelow B (capEmbed hB s) h),
        chainWeight q A₀ (capEmbed hB s) h *
          chainInit x d Y d₀ u v r B' (chainEnd (capEmbed hB s) h) := by
  set F : History x d Y d₀ u v r N → ℂ := fun h =>
    if BirthsDistinct (births (capEmbed hB s) h) ∧ StaysBelow B (capEmbed hB s) h then
      chainWeight q A₀ (capEmbed hB s) h *
        chainInit x d Y d₀ u v r B' (chainEnd (capEmbed hB s) h)
    else 0 with hF
  have hsub : histories x d Y d₀ u v r B N ⊆ histories x d Y d₀ u v r B' N := by
    intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset, multBox, mem_range] at hh ⊢
    exact ⟨fun j => ⟨fun xp => by have := (hh.1 j).1 xp; omega,
      fun xp => by have := (hh.1 j).2 xp; omega⟩, hh.2⟩
  rw [filter_filter, sum_filter, sum_filter]
  have hcongr : ∀ h ∈ histories x d Y d₀ u v r B N,
      (if BirthsDistinct (births s h) then
        chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h) else 0) = F h := by
    intro h _
    by_cases hw : chainWeight q A₀ s h = 0
    · rw [hF]
      dsimp only
      split_ifs with h₁ h₂ h₂
      · rw [(chainWeight_capEmbed_of_staysBelow hB h₂.2).1, hw, zero_mul, zero_mul]
      · rw [hw, zero_mul]
      · rw [(chainWeight_capEmbed_of_staysBelow hB h₂.2).1, hw, zero_mul]
      · rfl
    · have hs := staysBelow_capEmbed_of_ne_zero hB hw
      obtain ⟨hw', he'⟩ := chainWeight_capEmbed_of_staysBelow (q := q) (A₀ := A₀) hB hs
      have hbatch : ∀ j, memSize (h.1 j).2 ≤ B := fun j =>
        (ghostValid_of_chainGhostCoef_ne_zero
          ((coef_ne_zero_of_chainWeight_ne_zero hw).1 j)).memSize_le
      rw [hF]
      dsimp only
      rw [birthsDistinct_capEmbed_iff hB s hbatch, hw', he']
      simp only [hs, and_true]
      rfl
  rw [sum_congr rfl hcongr]
  refine sum_subset hsub fun h hh hh' => ?_
  split_ifs with h₁
  · by_contra hne
    have hw : chainWeight q A₀ (capEmbed hB s) h ≠ 0 := left_ne_zero_of_mul hne
    rw [(chainWeight_capEmbed_of_staysBelow hB h₁.2).1] at hw
    refine hh' (mem_histories_of_ne_zero hw fun j => ?_)
    exact (Fintype.mem_piFinset.1 (mem_product.1 hh).2) j
  · rfl
open scoped Classical in
theorem distinctSum_sub_eq (hB: B ≤ B') (N: ℕ) :
    distinctSum q A₀ x d Y d₀ u v r B' N - distinctSum q A₀ x d Y d₀ u v r B N =
      ∑ s, (chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s *
        ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
            (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h),
          chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h) := by
  have hB' : distinctSum q A₀ x d Y d₀ u v r B N =
      ∑ s, (chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s *
        ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
            (fun h => BirthsDistinct (births s h))).filter (fun h => StaysBelow B s h),
          chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h) := by
    unfold distinctSum
    refine Fintype.sum_of_injective (capEmbed hB) (capEmbed_injective hB) _ _ (fun s hs => ?_)
      (fun s => ?_)
    · have h0 : chainInit x d Y d₀ u v r B' s = 0 := by
        unfold chainInit
        refine ite_eq_right fun h => absurd (mem_range_capEmbed hB ?_) hs
        rw [h.2]
        exact Nat.zero_le _
      rw [h0, mul_zero, zero_mul]
    · rw [sum_histories_capEmbed hB N s]
      rfl
  rw [hB']
  unfold distinctSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sub, ← sum_filter_add_sum_filter_not _ (fun h => StaysBelow B s h), add_sub_cancel_left]
variable (x d Y d₀ u v r) in
def ghostBirths {N: ℕ} (h: History x d Y d₀ u v r N): ℕ := ∑ j, memSize (h.1 j).2
theorem memSize_chainGhostOut_le_add (t: ChainState x d Y d₀ u v r B) (c: GhostChoice x d) :
    memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤ memSize t.2.2.1 + memSize c.2 := by
  by_cases hv : GhostValid (HitsAt x d t.1.1) B t.2.2.1 c
  · simp only [chainGhostOut, ghostOut, hv, dite_true]
    unfold memSize
    rw [← sum_add_distrib]
    exact sum_le_sum fun xp _ => by omega
  · simp only [chainGhostOut, ghostOut, hv, dite_false]
    exact Nat.le_add_right _ _
theorem sum_card_stored_le (t: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    ∑ xp : Particle x d, (c.2.1.filter fun i => edgeStored t c i = xp.1).card ≤ K := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ i ∈ c.2.1, ∑ xp : Particle x d, (if edgeStored t c i = xp.1 then 1 else 0)
      ≤ ∑ _i ∈ c.2.1, 1 := by
        refine sum_le_sum fun i _ => ?_
        rw [← card_filter]
        refine card_le_one.2 fun a ha b hb => Subtype.ext ?_
        rw [← (mem_filter.1 ha).2, ← (mem_filter.1 hb).2]
    _ = c.2.1.card := by rw [card_eq_sum_ones]
    _ ≤ K := by
        have := card_le_univ c.2.1
        rwa [Fintype.card_fin] at this
theorem memSize_chainEdgeOut_le_add (t: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    memSize (chainEdgeOut x d Y d₀ u v r B t c).2.2.1 ≤ memSize t.2.2.1 + K := by
  by_cases hv : EdgeValid x d Y d₀ u v r B t c
  · simp only [chainEdgeOut, hv, dite_true]
    calc memSize (edgeMem t c)
        ≤ ∑ xp, (t.2.2.1 xp + (c.2.1.filter fun i => edgeStored t c i = xp.1).card) :=
          sum_le_sum fun xp _ => by unfold edgeMem; omega
      _ ≤ memSize t.2.2.1 + K := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left (sum_card_stored_le t c) _
  · simp only [chainEdgeOut, hv, dite_false]
    exact Nat.le_add_right _ _
theorem memSize_chainVisit_le {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) (j : Fin (N + 1)) :
    memSize (chainVisit s h j).2.2.1 ≤
      memSize s.2.2.1 + K * j + ∑ i, if i.1 < j.1 then memSize (h.1 i).2 else 0 := by
  induction j using Fin.induction with
  | zero => simp [chainVisit_zero]
  | succ j ih =>
    rw [chainVisit_succ]
    have hsplit : ∑ i : Fin (N + 1), (if i.1 < j.succ.1 then memSize (h.1 i).2 else 0) =
        (∑ i : Fin (N + 1), if i.1 < j.castSucc.1 then memSize (h.1 i).2 else 0) +
          memSize (h.1 j.castSucc).2 := by
      have : ∀ i : Fin (N + 1), (if i.1 < j.succ.1 then memSize (h.1 i).2 else 0) =
          (if i.1 < j.castSucc.1 then memSize (h.1 i).2 else 0) +
            if i = j.castSucc then memSize (h.1 i).2 else 0 := by
        intro i
        by_cases hi : i = j.castSucc
        · subst hi
          simp
        · have : i.1 ≠ j.1 := fun h' => hi (Fin.ext h')
          simp only [Fin.val_succ, Fin.val_castSucc, hi, ite_false, add_zero]
          by_cases h₁ : i.1 < j.1
          · simp [h₁, show i.1 < j.1 + 1 by omega]
          · simp [h₁, show ¬ i.1 < j.1 + 1 by omega]
      rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq']
      simp
    have h₁ := memSize_chainEdgeOut_le_add
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc)) (h.2 j)
    have h₂ := memSize_chainGhostOut_le_add (chainVisit s h j.castSucc) (h.1 j.castSucc)
    rw [hsplit, Fin.val_succ, Nat.mul_succ]
    simp only [Fin.val_castSucc] at ih ⊢
    linarith
theorem lt_of_not_staysBelow {N: ℕ} {s: ChainState x d Y d₀ u v r B'}
    (hs : memSize s.2.2.1 = 0) {h : History x d Y d₀ u v r N}
    (hh : ¬ StaysBelow B s h) : B < K * N + ghostBirths x d Y d₀ u v r h := by
  unfold StaysBelow at hh
  push Not at hh
  obtain ⟨j, hj⟩ := hh
  have hv := memSize_chainVisit_le s h j
  have hg := memSize_chainGhostOut_le_add (chainVisit s h j) (h.1 j)
  have hsum : (∑ i : Fin (N + 1), if i.1 < j.1 then memSize (h.1 i).2 else 0) +
      memSize (h.1 j).2 ≤ ghostBirths x d Y d₀ u v r h := by
    unfold ghostBirths
    calc (∑ i : Fin (N + 1), if i.1 < j.1 then memSize (h.1 i).2 else 0) + memSize (h.1 j).2
        = ∑ i : Fin (N + 1), ((if i.1 < j.1 then memSize (h.1 i).2 else 0) +
            if i = j then memSize (h.1 i).2 else 0) := by
          simp [sum_add_distrib]
      _ ≤ ∑ i, memSize (h.1 i).2 := by
          refine sum_le_sum fun i _ => ?_
          by_cases h₁ : i = j
          · subst h₁
            simp
          · simp only [h₁, ite_false, add_zero]
            split_ifs <;> omega
  have hjN : K * j.1 ≤ K * N := Nat.mul_le_mul_left K (Nat.lt_succ_iff.1 j.2)
  by_cases h₁ : B < memSize (chainVisit s h j).2.2.1
  · rw [hs] at hv
    linarith
  · have h₂ := hj (by omega)
    rw [hs] at hv
    linarith
end Cap
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
section Majorant
variable (q x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B: ℕ)
open scoped Classical in
def dblGhostCoef (N j: ℕ) (s: ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ℂ :=
  ghostCoef (HitsAt x d s.1.1) (fun xp : Particle x d => primeWeight q x d N xp.1.1)
      (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
    (fun xp : Particle x d => 2 * (-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q))
    B s.2.2 c
def truncV: ℝ := 1 / (pendingWeight q * (1 - pendingWeight q ^ 2))
variable {q x d Y d₀ u v r B}
theorem norm_dblGhostCoef (N j: ℕ) (s: ChainState x d Y d₀ u v r B) (c: GhostChoice x d) :
    ‖dblGhostCoef q x d Y d₀ u v r B N j s c‖ =
      2 ^ memSize c.2 * ‖chainGhostCoef q x d Y d₀ u v r B N j s c‖ := by
  by_cases hv : GhostValid (HitsAt x d s.1.1) B s.2.2.1 c
  · rw [dblGhostCoef, chainGhostCoef, ghostCoef, ghostCoef, ite_eq_left hv, ite_eq_left hv,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show (∏ xp : Particle x d, ghostFactor (fun xp : Particle x d => primeWeight q x d N xp.1.1)
        (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
        (fun xp : Particle x d => 2 * (-dampDefect q N j * primeMass x d xp.1.1 /
          pendingWeight q)) xp (hitPart (HitsAt x d s.1.1) s.2.2.1 xp) (c.1 xp) (c.2 xp)) =
        (2 : ℝ) ^ memSize c.2 * ∏ xp : Particle x d, ghostFactor
          (fun xp : Particle x d => primeWeight q x d N xp.1.1)
          (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
          (fun xp : Particle x d => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q)
          xp (hitPart (HitsAt x d s.1.1) s.2.2.1 xp) (c.1 xp) (c.2 xp) by
      rw [memSize, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun xp _ => ?_
      simp only [ghostFactor, mul_pow]
      ring, abs_mul, abs_of_nonneg (pow_nonneg zero_le_two _)]
  · rw [dblGhostCoef, chainGhostCoef, ghostCoef, ghostCoef, ite_eq_right hv, ite_eq_right hv,
      norm_zero, mul_zero]
theorem norm_chainWeight_mul_two_pow {A₀: ℝ} {N: ℕ} (s: ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) :
    ‖chainWeight q A₀ s h‖ * 2 ^ ghostBirths x d Y d₀ u v r h =
      (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j)‖) *
        ∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N
          (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) (h.1 j.castSucc))
            (h.2 j)‖ := by
  simp only [chainWeight, ghostBirths, norm_mul, norm_prod, norm_dblGhostCoef,
    prod_mul_distrib, prod_pow_eq_pow_sum]
  ring
private theorem fst_mem_bandPrimes' (xp: Particle x d): xp.1.1 ∈ bandPrimes x d := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 xp.2
  obtain ⟨ℓ, -, hℓ⟩ := mem_image.1 hxp
  rw [← hℓ]
  exact hp
private theorem sum_hits_le_sum_bandPrimes' (z: ℤ × ℤ) {f: ℕ → ℝ} (hf: ∀ p, 0 ≤ f p) :
    ∑ xp with HitsAt x d z xp, f xp.1.1 ≤ ∑ p ∈ bandPrimes x d, f p := by
  rw [← sum_image (f := f) (g := fun xp : Particle x d => xp.1.1)]
  · exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun xp _ => fst_mem_bandPrimes' xp) fun p _ _ => hf p
  · intro xp hxp yp hyp h
    have hxp' : lineOf xp.1.1 z = xp.1.2 := (mem_filter.1 (mem_coe.1 hxp)).2
    have hyp' : lineOf yp.1.1 z = yp.1.2 := (mem_filter.1 (mem_coe.1 hyp)).2
    refine Subtype.ext (Prod.ext h ?_)
    rw [← hxp', ← hyp']
    exact congrArg (lineOf · z) h
private theorem sum_one_div_bandPrimes_le' (hV: ∀ i, harmonicMass (band x (d.a i)) ≤ 1) :
    ∑ p ∈ bandPrimes x d, (1 : ℝ) / p ≤ K :=
  calc ∑ p ∈ bandPrimes x d, (1 : ℝ) / p
      ≤ ∑ p ∈ bandPrimes x d, ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
        calc (1 : ℝ) / p = if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              (ite_eq_left hpi).symm
          _ ≤ ∑ i, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 :=
              single_le_sum (f := fun i => if p ∈ band x (d.a i) then (1 : ℝ) / p else 0)
                (fun j _ => by split_ifs <;> positivity) (mem_univ i)
    _ = ∑ i, ∑ p ∈ bandPrimes x d, if p ∈ band x (d.a i) then (1 : ℝ) / p else 0 := sum_comm
    _ = ∑ i, harmonicMass (band x (d.a i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_mem, inter_eq_right.2
          (show band x (d.a i) ⊆ bandPrimes x d from fun p hp => mem_biUnion.2 ⟨i, mem_univ i, hp⟩)]
        rfl
    _ ≤ ∑ _i : Fin K, (1 : ℝ) := sum_le_sum fun i _ => hV i
    _ = K := by simp
private theorem primeMass_nonneg'' (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact sum_nonneg fun p _ => by positivity
    · exact le_rfl
private theorem pendingWeight_pow_four' (hq: 0 < q): pendingWeight q ^ 4 = Real.sqrt q := by
  unfold pendingWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]
  norm_num
private theorem dampDefect_mem_Icc' (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
theorem one_le_truncV (hq: 0 < q) (hq₁: q < 1): 1 ≤ truncV q := by
  have hρ0 : 0 < pendingWeight q := Real.rpow_pos_of_pos hq _
  have hρ1 : pendingWeight q < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : pendingWeight q ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  have hw : pendingWeight q * (1 - pendingWeight q ^ 2) ≤ 1 :=
    calc pendingWeight q * (1 - pendingWeight q ^ 2) ≤ 1 * 1 :=
          mul_le_mul hρ1.le (by nlinarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  rw [truncV, le_div_iff₀ (mul_pos hρ0 (by linarith)), one_mul]
  exact hw
theorem sum_dblGhostCoef_le (hq: 0 < q) (hq₁: q < 1) {N: ℕ}
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hVν : ∀ p ∈ bandPrimes x d, primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p))
    (hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1) (j : ℕ) (t : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ multBox B ×ˢ multBox B, ‖dblGhostCoef q x d Y d₀ u v r B N j t c‖ *
        truncV q ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
      Real.exp (truncV q * (4 * K / pendingWeight q)) * truncV q ^ memSize t.2.2.1 := by
  set ρ := pendingWeight q with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hq.le hq₁ (by norm_num)
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 (by norm_num)
  have hv₀ : 0 < truncV q := lt_of_lt_of_le zero_lt_one (one_le_truncV hq hq₁)
  obtain ⟨hη0, hη1⟩ := dampDefect_mem_Icc' hq hq₁ N j
  have hsurv0 : 0 ≤ (1 - dampDefect q N j) / ρ ^ 2 := div_nonneg (by linarith) (by positivity)
  have hsurv1 : (1 - dampDefect q N j) / ρ ^ 2 ≤ ρ ^ 2 := by
    have hqs : q ≤ Real.sqrt q := by
      have h₁ := Real.mul_self_sqrt hq.le
      have h₂ : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
      calc q = Real.sqrt q * Real.sqrt q := h₁.symm
        _ ≤ Real.sqrt q * 1 := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)
        _ = Real.sqrt q := mul_one _
    have hqj : 1 - dampDefect q N j ≤ ρ ^ 4 := by
      rw [hρ, pendingWeight_pow_four' hq]
      unfold dampDefect
      split_ifs <;> linarith
    rw [div_le_iff₀ (by positivity)]
    calc 1 - dampDefect q N j ≤ ρ ^ 4 := hqj
      _ = ρ ^ 2 * ρ ^ 2 := by ring
  have hdel : (1 - dampDefect q N j) / ρ ^ 2 + |-dampDefect q N j / ρ| / truncV q ≤ 1 := by
    have h₁ : |-dampDefect q N j / ρ| ≤ 1 / ρ := by
      rw [abs_div, abs_neg, abs_of_nonneg hη0, abs_of_pos hρ0]
      exact div_le_div_of_nonneg_right hη1 hρ0.le
    have h₂ : 1 / ρ / truncV q = 1 - ρ ^ 2 := by
      rw [truncV, ← hρ]
      field_simp
    calc (1 - dampDefect q N j) / ρ ^ 2 + |-dampDefect q N j / ρ| / truncV q
        ≤ ρ ^ 2 + 1 / ρ / truncV q := add_le_add hsurv1 (div_le_div_of_nonneg_right h₁ hv₀.le)
      _ = 1 := by rw [h₂]; ring
  have hcre : ∑ xp with HitsAt x d t.1.1 xp,
      |2 * (-dampDefect q N j * primeMass x d xp.1.1 / ρ)| * primeWeight q x d N xp.1.1 ≤
        4 * K / ρ :=
    calc ∑ xp with HitsAt x d t.1.1 xp,
          |2 * (-dampDefect q N j * primeMass x d xp.1.1 / ρ)| * primeWeight q x d N xp.1.1
        ≤ ∑ xp with HitsAt x d t.1.1 xp, 4 / ρ * (1 / (xp.1.1 : ℝ)) := by
          refine sum_le_sum fun xp _ => ?_
          have h := hVν _ (fst_mem_bandPrimes' xp)
          rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_nonneg hη0,
            abs_of_nonneg (primeMass_nonneg'' _), abs_of_pos hρ0, abs_two]
          calc 2 * (dampDefect q N j * primeMass x d xp.1.1 / ρ) * primeWeight q x d N xp.1.1
              = 2 * dampDefect q N j / ρ *
                  (primeMass x d xp.1.1 * primeWeight q x d N xp.1.1) := by ring
            _ ≤ 2 * 1 / ρ * (2 * (1 / (xp.1.1 : ℝ))) :=
                mul_le_mul (div_le_div_of_nonneg_right (by linarith) hρ0.le) h
                  (mul_nonneg (primeMass_nonneg'' _) (hν _)) (by positivity)
            _ = 4 / ρ * (1 / (xp.1.1 : ℝ)) := by ring
      _ ≤ ∑ p ∈ bandPrimes x d, 4 / ρ * (1 / (p : ℝ)) :=
          sum_hits_le_sum_bandPrimes' t.1.1 (f := fun p => 4 / ρ * (1 / (p : ℝ)))
            fun p => by positivity
      _ = 4 / ρ * ∑ p ∈ bandPrimes x d, (1 : ℝ) / p := (mul_sum _ _ _).symm
      _ ≤ 4 / ρ * K := mul_le_mul_of_nonneg_left (sum_one_div_bandPrimes_le' hV₁) (by positivity)
      _ = 4 * K / ρ := by ring
  calc ∑ c ∈ multBox B ×ˢ multBox B, ‖dblGhostCoef q x d Y d₀ u v r B N j t c‖ *
        truncV q ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1
      ≤ Real.exp (truncV q * ∑ xp with HitsAt x d t.1.1 xp,
          |2 * (-dampDefect q N j * primeMass x d xp.1.1 / ρ)| * primeWeight q x d N xp.1.1) *
          truncV q ^ memSize t.2.2.1 :=
        ghost_row (fun xp => hν _) hsurv0 hv₀ hdel t.2.2
    _ ≤ Real.exp (truncV q * (4 * K / ρ)) * truncV q ^ memSize t.2.2.1 :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcre hv₀.le)) (pow_nonneg hv₀.le _)
theorem sum_chainEdgeCoef_weight_le {A₀ v₀ R: ℝ} {N: ℕ} (hv₀: 1 ≤ v₀)
    (t : ChainState x d Y d₀ u v r B)
    (hR : ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ ≤ R) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t c).2.2.1 ≤
      v₀ ^ K * R * v₀ ^ memSize t.2.2.1 :=
  calc ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B t c).2.2.1
      ≤ ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖ *
          (v₀ ^ K * v₀ ^ memSize t.2.2.1) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← pow_add, add_comm K]
        exact pow_le_pow_right₀ hv₀ (memSize_chainEdgeOut_le_add t c)
    _ = (∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N t c‖) *
          (v₀ ^ K * v₀ ^ memSize t.2.2.1) := (sum_mul _ _ _).symm
    _ ≤ R * (v₀ ^ K * v₀ ^ memSize t.2.2.1) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = v₀ ^ K * R * v₀ ^ memSize t.2.2.1 := by ring
open scoped Classical in
theorem norm_distinctSum_sub_mul_le {A₀ v₀ RG RE: ℝ} {B' N: ℕ} (hB: B ≤ B') (hv₀: 1 ≤ v₀)
    (hRG : 0 ≤ RG) (hRE : 0 ≤ RE) (hμ : ∀ s, 0 ≤ chainMeasure q x d Y d₀ u v r B' N s)
    (hG : ∀ (j : ℕ) (t : ChainState x d Y d₀ u v r B'),
      ∑ c ∈ multBox B' ×ˢ multBox B', ‖dblGhostCoef q x d Y d₀ u v r B' N j t c‖ *
          v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B' t c).2.2.1 ≤
        RG * v₀ ^ memSize t.2.2.1)
    (hE : ∀ t : ChainState x d Y d₀ u v r B',
      ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N t c‖ *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B' t c).2.2.1 ≤
        RE * v₀ ^ memSize t.2.2.1) :
    ‖distinctSum q A₀ x d Y d₀ u v r B' N - distinctSum q A₀ x d Y d₀ u v r B N‖ *
        2 ^ (B + 1) ≤
      2 ^ (K * N) * RG ^ (N + 1) * RE ^ N *
        ∑ s, chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ := by
  set C := (2 : ℝ) ^ (K * N) * RG ^ (N + 1) * RE ^ N with hC
  have hC0 : 0 ≤ C := by positivity
  have hrow : ∀ s : ChainState x d Y d₀ u v r B',
      ∑ h ∈ histories x d Y d₀ u v r B' N,
        (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B' N j (chainVisit s h j) (h.1 j)‖) *
          (∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N
            (chainGhostOut x d Y d₀ u v r B' (chainVisit s h j.castSucc) (h.1 j.castSucc))
              (h.2 j)‖) * 1 ≤
        RG ^ (N + 1) * RE ^ N * v₀ ^ memSize s.2.2.1 := by
    intro s
    have := sum_history_le_of_rows (h := fun t => v₀ ^ memSize t.2.2.1) (f := fun _ => 1)
      (fun t => one_le_pow₀ hv₀) N
      (fun j t c => ‖dblGhostCoef q x d Y d₀ u v r B' N j t c‖)
      (fun _ t e => ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N t e‖) (fun _ => RG) (fun _ => RE)
      (fun _ _ _ => norm_nonneg _) (fun _ _ _ => norm_nonneg _) (fun _ => hRG) (fun _ => hRE)
      (fun j t => hG j t) (fun _ t => hE t) s
    simpa only [prod_const, card_univ, Fintype.card_fin] using this
  have hpt : ∀ s : ChainState x d Y d₀ u v r B',
      ‖(chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s *
          ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
              (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h),
            chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ * 2 ^ (B + 1) ≤
        C * (chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖) := by
    intro s
    by_cases h0 : chainInit x d Y d₀ u v r B' s = 0
    · simp [h0]
    have hs : memSize s.2.2.1 = 0 := by
      by_contra hs
      exact h0 (by rw [chainInit]; exact ite_eq_right fun h => hs h.2)
    set H := ((histories x d Y d₀ u v r B' N).filter
      (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h) with hH
    set P : History x d Y d₀ u v r N → ℝ := fun h =>
      (∏ j : Fin (N + 1), ‖dblGhostCoef q x d Y d₀ u v r B' N j (chainVisit s h j) (h.1 j)‖) *
        ∏ j : Fin N, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B' N
          (chainGhostOut x d Y d₀ u v r B' (chainVisit s h j.castSucc) (h.1 j.castSucc))
            (h.2 j)‖ with hP
    have hP0 : ∀ h, 0 ≤ P h := fun h =>
      mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _)
    have hh : ∀ h ∈ H, ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
        2 ^ (B + 1) ≤ 2 ^ (K * N) * P h := by
      intro h hh
      have hlt := lt_of_not_staysBelow hs (mem_filter.1 hh).2
      have hb : ‖chainInit x d Y d₀ u v r B' (chainEnd s h)‖ ≤ 1 := by
        unfold chainInit
        split_ifs <;> simp
      have h2 : (2 : ℝ) ^ (B + 1) ≤ 2 ^ (K * N) * 2 ^ ghostBirths x d Y d₀ u v r h := by
        rw [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
      calc ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ * 2 ^ (B + 1)
          ≤ ‖chainWeight q A₀ s h‖ * 1 * (2 ^ (K * N) * 2 ^ ghostBirths x d Y d₀ u v r h) := by
            rw [norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) h2 (by positivity)
              (by positivity)
        _ = 2 ^ (K * N) * P h := by
            rw [mul_one, mul_left_comm, norm_chainWeight_mul_two_pow]
    have hX : ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
        2 ^ (B + 1) ≤ C :=
      calc ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
            2 ^ (B + 1)
          ≤ (∑ h ∈ H, ‖chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖) *
              2 ^ (B + 1) :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
        _ ≤ ∑ h ∈ H, 2 ^ (K * N) * P h := by
            rw [sum_mul]
            exact sum_le_sum hh
        _ ≤ ∑ h ∈ histories x d Y d₀ u v r B' N, 2 ^ (K * N) * P h :=
            sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (filter_subset _ _))
              fun h _ _ => mul_nonneg (by positivity) (hP0 h)
        _ = 2 ^ (K * N) * ∑ h ∈ histories x d Y d₀ u v r B' N, P h * 1 := by
            rw [mul_sum]
            simp only [mul_one]
        _ ≤ 2 ^ (K * N) * (RG ^ (N + 1) * RE ^ N * v₀ ^ memSize s.2.2.1) :=
            mul_le_mul_of_nonneg_left (hrow s) (by positivity)
        _ = C := by rw [hs, pow_zero, mul_one, hC]; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ s)]
    calc chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ *
          ‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
          2 ^ (B + 1)
        = chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ *
            (‖∑ h ∈ H, chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ *
              2 ^ (B + 1)) := by ring
      _ ≤ chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ * C :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg (hμ s) (norm_nonneg _))
      _ = C * (chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖) := by
          ring
  rw [distinctSum_sub_eq hB N]
  calc ‖∑ s, (chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s *
          ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
              (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h),
            chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖ * 2 ^ (B + 1)
      ≤ (∑ s, ‖(chainMeasure q x d Y d₀ u v r B' N s : ℂ) * chainInit x d Y d₀ u v r B' s *
          ∑ h ∈ ((histories x d Y d₀ u v r B' N).filter
              (fun h => BirthsDistinct (births s h))).filter (fun h => ¬ StaysBelow B s h),
            chainWeight q A₀ s h * chainInit x d Y d₀ u v r B' (chainEnd s h)‖) * 2 ^ (B + 1) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ s, C * (chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖) := by
        rw [sum_mul]
        exact sum_le_sum fun s _ => hpt s
    _ = C * ∑ s, chainMeasure q x d Y d₀ u v r B' N s * ‖chainInit x d Y d₀ u v r B' s‖ :=
        (mul_sum _ _ _).symm
end Majorant
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem log_bound_le {L N M B Kr a b c: ℝ} (hL: 16 ≤ L) (hN0: 0 ≤ N)
    (hN : N ≤ L ^ (1 / 2 : ℝ) + 2) (hM : M ≤ L ^ (1 / 100 : ℝ) + 1)
    (hB : L ^ 2 ≤ B) (hK : 0 ≤ Kr) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hL' : 6 * (4 * Kr * Real.log 2 + 3 * c + 2 * a + 2 * b) ≤ L) :
    Kr * N * Real.log 2 + (N + 1) * c + N * (a + b * L ^ (1 / 5 : ℝ)) +
        Kr * M * Real.log 2 + L ^ 2 / 2 ≤ (B + 1) * Real.log 2 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set s := L ^ (1 / 2 : ℝ) with hs
  have hss : s * s = L := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hs0 : 0 ≤ s := by positivity
  have hs4 : 4 ≤ s := by
    by_contra h
    push Not at h
    have : s * s < 4 * 4 := mul_lt_mul'' h h hs0 hs0
    linarith
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hN2 : N ≤ 2 * s := by linarith
  have hsL : 2 * s ≤ L := by nlinarith
  have hfifth : L ^ (1 / 5 : ℝ) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hfifth0 : 0 ≤ L ^ (1 / 5 : ℝ) := by positivity
  have hNf : N * L ^ (1 / 5 : ℝ) ≤ 2 * L :=
    calc N * L ^ (1 / 5 : ℝ) ≤ (2 * s) * s := mul_le_mul hN2 hfifth hfifth0 (by linarith)
      _ = 2 * L := by rw [mul_assoc, hss]
  have hcent : L ^ (1 / 100 : ℝ) ≤ L := by
    calc L ^ (1 / 100 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hM2 : M ≤ 2 * L := by linarith
  have hNL : N ≤ L := by linarith
  have h₁ : Kr * N * Real.log 2 ≤ Kr * L * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hNL hK
    nlinarith
  have h₂ : (N + 1) * c ≤ 2 * L * c := mul_le_mul_of_nonneg_right (by linarith) hc
  have h₃ : N * (a + b * L ^ (1 / 5 : ℝ)) ≤ L * a + 2 * L * b := by
    have e₁ : N * a ≤ L * a := mul_le_mul_of_nonneg_right hNL ha
    have e₂ : N * (b * L ^ (1 / 5 : ℝ)) ≤ 2 * L * b := by
      calc N * (b * L ^ (1 / 5 : ℝ)) = b * (N * L ^ (1 / 5 : ℝ)) := by ring
        _ ≤ b * (2 * L) := mul_le_mul_of_nonneg_left hNf hb
        _ = 2 * L * b := by ring
    nlinarith
  have h₄ : Kr * M * Real.log 2 ≤ 2 * Kr * L * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hM2 hK
    nlinarith
  have h₅ : (4 * Kr * Real.log 2 + 3 * c + 2 * a + 2 * b) * L ≤ L ^ 2 / 6 := by
    have := mul_le_mul_of_nonneg_right hL' hL0.le
    nlinarith
  have h₆ : L ^ 2 * Real.log 2 ≤ B * Real.log 2 := mul_le_mul_of_nonneg_right hB (by linarith)
  have h₇ : 0.6931471803 * L ^ 2 ≤ L ^ 2 * Real.log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have h₈ : 0 ≤ Kr * L * Real.log 2 := by positivity
  have h₉ : 0 ≤ L * c := by positivity
  have h₁₀ : 0 ≤ L * a := by positivity
  have h₁₁ : 0 ≤ L * b := by positivity
  linarith
section Facts
variable {q x: ℝ} {d: Data K} {N: ℕ}
private theorem half_le_baseline' (hq: 0 < q) {p: ℕ} (hp: 2 * N + 1 ≤ p) :
    1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => by
            have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
            unfold dampDefect
            split_ifs <;> linarith
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
private theorem primeMass_nonneg₃ (p: ℕ): 0 ≤ primeMass x d p :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact sum_nonneg fun p _ => by positivity
    · exact le_rfl
private theorem half_le_primeMass₃ (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    {i : Fin K} {p : ℕ} (hp : p ∈ band x (d.a i)) : 1 / 2 ≤ primeMass x d p :=
  calc 1 / 2 ≤ harmonicMass (band x (d.a i)) := hV i
    _ = if p ∈ band x (d.a i) then harmonicMass (band x (d.a i)) else 0 := (ite_eq_left hp).symm
    _ ≤ primeMass x d p :=
        single_le_sum (f := fun i => if p ∈ band x (d.a i) then harmonicMass (band x (d.a i))
          else 0) (fun j _ => by
            split_ifs
            · exact sum_nonneg fun p _ => by positivity
            · exact le_rfl) (mem_univ i)
private theorem primeWeight_nonneg₃ (hb: ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p)
    (p : ℕ) : 0 ≤ primeWeight q x d N p := by
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg (primeMass_nonneg₃ p) (by positivity))
      (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    rw [h0]
    simp
private theorem primeMass_mul_primeWeight_le {p: ℕ} (hp0: 0 < p) (hV: 0 < primeMass x d p)
    (hb : 1 / 2 ≤ baseline q N p) : primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p) := by
  have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
  have hb0 : baseline q N p ≠ 0 := by linarith
  unfold primeWeight
  calc primeMass x d p * (1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p))
      = 1 / (((p : ℝ) + 1) * baseline q N p) := by field_simp
    _ ≤ 1 / (p * (1 / 2)) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul (by linarith) hb (by norm_num) (by linarith))
    _ = 2 * (1 / p) := by field_simp
end Facts
private theorem eventually_two_mul_add_one_le' {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
theorem memCap_le {x: ℝ} {d: Data K} {ahi: ℝ} (hahi: ahi ≤ 1 / 5)
    (ha : ∀ i, d.a i ≤ ahi) (hL : 1 ≤ Real.log x) :
    (memCap x d : ℝ) ≤ K * Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) :=
  calc (memCap x d : ℝ) ≤ ∑ i, ((band x (d.a i)).card : ℝ) := by
        unfold memCap bandPrimes
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i : Fin K, Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) :=
        sum_le_sum fun i _ => (card_band_le x (d.a i)).trans (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
            ((ha i).trans hahi)) (by norm_num)))
    _ = K * Real.exp (2 * Real.log x ^ (1 / 5 : ℝ)) := by simp
theorem eventually_le_memCap {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) (hK: 1 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ⌈Real.log x ^ 2⌉₊ ≤ memCap x d := by
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 3,
    eventually_harmonicMass_band halo.le, Real.tendsto_log_atTop.eventually_ge_atTop 4]
    with x hbig hV hL d hd
  set L := Real.log x with hLdef
  set i₀ : Fin K := ⟨0, hK⟩
  have hL3 : (0 : ℝ) < L ^ (3 : ℝ) := by positivity
  have hL3' : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
  have hcard : L ^ (3 : ℝ) / 2 ≤ (band x (d.a i₀)).card := by
    have h₁ := (hV (d.a i₀) (hd.window i₀).1).1
    have h₂ : harmonicMass (band x (d.a i₀)) ≤ (band x (d.a i₀)).card * (1 / L ^ (3 : ℝ)) := by
      unfold harmonicMass
      calc ∑ p ∈ band x (d.a i₀), (1 : ℝ) / p ≤ ∑ _p ∈ band x (d.a i₀), 1 / L ^ (3 : ℝ) :=
            sum_le_sum fun p hp =>
              one_div_le_one_div_of_le hL3 (hbig (d.a i₀) (hd.window i₀).1 p hp).le
        _ = (band x (d.a i₀)).card * (1 / L ^ (3 : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
    have h₃ : (1 : ℝ) / 2 ≤ (band x (d.a i₀)).card * (1 / L ^ (3 : ℝ)) := h₁.trans h₂
    rw [mul_one_div, le_div_iff₀ hL3] at h₃
    linarith
  have hsub : (band x (d.a i₀)).card ≤ memCap x d :=
    card_le_card fun p hp => mem_biUnion.2 ⟨i₀, mem_univ _, hp⟩
  have hceil : (⌈L ^ 2⌉₊ : ℝ) < L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcube : L ^ 2 + 1 ≤ L ^ (3 : ℝ) / 2 := by
    rw [hL3']
    nlinarith
  have : (⌈L ^ 2⌉₊ : ℝ) ≤ memCap x d := by
    have : ((band x (d.a i₀)).card : ℝ) ≤ memCap x d := by exact_mod_cast hsub
    linarith
  exact_mod_cast this
private theorem two_pow_eq_exp (n: ℕ): (2: ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]
theorem edgeRow_le_exp {L v₀ A₀ Bc: ℝ} (hL: 1 ≤ L) (hv₀: 1 ≤ v₀) (hA₀: 0 ≤ A₀)
    (hB0 : 0 ≤ Bc) (hB : Bc ≤ K * Real.exp (2 * L ^ (1 / 5 : ℝ))) :
    v₀ ^ K * (2 ^ K * (2 * Bc + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀)))) ≤
      Real.exp ((K * Real.log v₀ + K * Real.log 2 + K * Real.log (2 * K + 4) +
        Real.log 848) + (2 * K + 15 * A₀) * L ^ (1 / 5 : ℝ)) := by
  set e := Real.exp (2 * L ^ (1 / 5 : ℝ)) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h₁ : 2 * Bc + 4 ≤ (2 * K + 4) * e := by nlinarith
  have hLp : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL (by positivity)
  have h₂ : 16 * (1 + 52 * L ^ (3 * A₀)) ≤ 848 * L ^ (3 * A₀) := by linarith
  have h₃ : L ^ (3 * A₀) ≤ Real.exp (15 * A₀ * L ^ (1 / 5 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 1 / 5)
    have : Real.log L * (3 * A₀) ≤ L ^ (1 / 5 : ℝ) / (1 / 5) * (3 * A₀) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    linarith
  have hexp : Real.exp ((K * Real.log v₀ + K * Real.log 2 + K * Real.log (2 * K + 4) +
      Real.log 848) + (2 * K + 15 * A₀) * L ^ (1 / 5 : ℝ)) =
        v₀ ^ K * (2 ^ K * ((2 * K + 4) ^ K * e ^ K) *
          (848 * Real.exp (15 * A₀ * L ^ (1 / 5 : ℝ)))) := by
    rw [show (K * Real.log v₀ + K * Real.log 2 + K * Real.log (2 * K + 4) + Real.log 848) +
        (2 * K + 15 * A₀) * L ^ (1 / 5 : ℝ) = K * Real.log v₀ + K * Real.log 2 +
          K * Real.log (2 * K + 4) + K * (2 * L ^ (1 / 5 : ℝ)) + Real.log 848 +
            15 * A₀ * L ^ (1 / 5 : ℝ) by ring]
    simp only [Real.exp_add, Real.exp_nat_mul]
    rw [Real.exp_log (by linarith), Real.exp_log two_pos, Real.exp_log (by positivity),
      Real.exp_log (by norm_num)]
    ring
  rw [hexp]
  have h₄ : (2 * Bc + 4) ^ K ≤ (2 * K + 4) ^ K * e ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ K
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by positivity))
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))) (by positivity) (by positivity))
    (by positivity)
section Boundary
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
private theorem chainState_mem_band' (s: ChainState x d Y d₀ u v r B) (i: Fin K)
    (k : Fin (padCount x + 1)) : s.2.1.1 i k ∈ band x (d.a i) := by
  have h := s.2.1.2
  unfold lists at h
  exact Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 i) k
private theorem particle_mem_bandPrimes' (xp: Particle x d): xp.1.1 ∈ bandPrimes x d := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 xp.2
  obtain ⟨ℓ, -, hℓ⟩ := mem_image.1 hxp
  rw [← hℓ]
  exact hp
theorem chainMeasure_nonneg' (hν: ∀ p ∈ bandPrimes x d, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) : 0 ≤ chainMeasure q x d Y d₀ u v r B N s :=
  mul_nonneg
    (prod_nonneg fun i _ => prod_nonneg fun k _ =>
      hν _ (mem_biUnion.2 ⟨i, mem_univ _, chainState_mem_band' s i k⟩))
    (memWeight_nonneg (fun xp => hν _ (particle_mem_bandPrimes' xp)) _)
theorem sum_chainMeasure_norm_chainInit_le {c: ℝ}
    (hν₀ : ∀ p ∈ bandPrimes x d, 0 ≤ primeWeight q x d N p)
    (hν : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ c) :
    ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ ≤
      c ^ (K * (padCount x + 1)) := by
  have hpt : ∀ s : ChainState x d Y d₀ u v r B,
      chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖ =
        (if s.1.1 = (1, 0) then 1 else 0) *
          ((∏ i, ∏ k, primeWeight q x d N (s.2.1.1 i k)) *
            if memSize s.2.2.1 = 0 then 1 else 0) := by
    intro s
    unfold chainInit chainMeasure
    by_cases h₁ : s.1.1 = (1, 0) <;> by_cases h₂ : memSize s.2.2.1 = 0 <;> simp [h₁, h₂]
    have h0 : ∀ xp, s.2.2.1 xp = 0 := fun xp => by
      have := le_memSize s.2.2.1 xp
      omega
    simp [memWeight, h0]
  have hz : ∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      (if z.1 = (1, 0) then (1 : ℝ) else 0) ≤ 1 := by
    have hc : #(univ.filter fun z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
        z.1 = (1, 0)) ≤ 1 :=
      card_le_one.2 fun a ha b hb =>
        Subtype.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    rw [sum_boole]
    exact_mod_cast hc
  have hS : ∑ S : MemState (Particle x d) B, (if memSize S.1 = 0 then (1 : ℝ) else 0) ≤ 1 := by
    have hc : #(univ.filter fun S : MemState (Particle x d) B => memSize S.1 = 0) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => Subtype.ext (funext fun xp => ?_)
      have ha' := le_memSize a.1 xp
      have hb' := le_memSize b.1 xp
      rw [(mem_filter.1 ha).2] at ha'
      rw [(mem_filter.1 hb).2] at hb'
      omega
    rw [sum_boole]
    exact_mod_cast hc
  have hlists : ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k) ≤
      c ^ (K * (padCount x + 1)) :=
    calc ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)
        = ∑ a ∈ lists x d (padCount x), ∏ i, ∏ k, primeWeight q x d N (a i k) :=
          sum_coe_sort _ (fun a : Lists K (padCount x) => ∏ i, ∏ k, primeWeight q x d N (a i k))
      _ ≤ ∑ a ∈ Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (padCount x + 1) =>
            band x (d.a i), ∏ i, ∏ k, primeWeight q x d N (a i k) := by
          refine sum_le_sum_of_subset_of_nonneg (by unfold lists; exact filter_subset _ _)
            fun a ha _ => prod_nonneg fun i _ => prod_nonneg fun k _ => hν₀ _ ?_
          exact mem_biUnion.2 ⟨i, mem_univ _,
            Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 ha i) k⟩
      _ = ∏ i, ∑ a ∈ Fintype.piFinset fun _ : Fin (padCount x + 1) => band x (d.a i),
            ∏ k, primeWeight q x d N (a k) :=
          (prod_univ_sum (fun i => Fintype.piFinset fun _ : Fin (padCount x + 1) =>
            band x (d.a i)) fun i a => ∏ k, primeWeight q x d N (a k)).symm
      _ = ∏ i, ∏ _k : Fin (padCount x + 1), ∑ p ∈ band x (d.a i), primeWeight q x d N p :=
          prod_congr rfl fun i _ => sum_prod_piFinset _ _
      _ ≤ ∏ _i : Fin K, ∏ _k : Fin (padCount x + 1), c :=
          prod_le_prod₀ (fun i _ => prod_nonneg fun k _ =>
              sum_nonneg fun p hp => hν₀ p (mem_biUnion.2 ⟨i, mem_univ _, hp⟩))
            fun i _ => prod_le_prod₀ (fun k _ =>
              sum_nonneg fun p hp => hν₀ p (mem_biUnion.2 ⟨i, mem_univ _, hp⟩))
              fun k _ => hν i
      _ = c ^ (K * (padCount x + 1)) := by
          rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm]
  have hL : 0 ≤ ∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k) :=
    sum_nonneg fun a _ => prod_nonneg fun i _ => prod_nonneg fun k _ =>
      hν₀ _ (mem_biUnion.2 ⟨i, mem_univ _,
        Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 a.2).1 i) k⟩)
  calc ∑ s, chainMeasure q x d Y d₀ u v r B N s * ‖chainInit x d Y d₀ u v r B s‖
      = ∑ s : ChainState x d Y d₀ u v r B, (if s.1.1 = (1, 0) then 1 else 0) *
          ((∏ i, ∏ k, primeWeight q x d N (s.2.1.1 i k)) *
            if memSize s.2.2.1 = 0 then 1 else 0) := sum_congr rfl fun s _ => hpt s
    _ = (∑ z : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
          (if z.1 = (1, 0) then (1 : ℝ) else 0)) *
        ((∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)) *
          ∑ S : MemState (Particle x d) B, (if memSize S.1 = 0 then (1 : ℝ) else 0)) := by
        rw [sum_mul_sum, sum_mul_sum]
        simp only [Fintype.sum_prod_type, mul_sum]
    _ ≤ 1 * ((∑ a : ↥(lists x d (padCount x)), ∏ i, ∏ k, primeWeight q x d N (a.1 i k)) * 1) := by
        gcongr
    _ ≤ c ^ (K * (padCount x + 1)) := by rw [one_mul, mul_one]; exact hlists
end Boundary
theorem eventually_norm_distinctSum_sub_le {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q)
    (hq₁ : q < 1) (hC : 0 < C) (hD : 0 < Dstar) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hK : bandThreshold Dstar C ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ,
        ‖distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (memCap x d)
              (2 * momentPower x) -
            distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r ⌈Real.log x ^ 2⌉₊
              (2 * momentPower x)‖ ≤
          Real.exp (-(Real.log x ^ 2 / 2)) := by
  set A₀ := arcExp Dstar C with hA₀def
  have hK1 : 1 ≤ K := (one_le_bandThreshold hD hC).trans hK
  have hA₀ : 0 ≤ A₀ := by
    rw [hA₀def]
    unfold arcExp edgePrec momentPrec squarePrec
    linarith
  have hv₀ : 1 ≤ truncV q := one_le_truncV hq hq₁
  have hρ0 : 0 < pendingWeight q := Real.rpow_pos_of_pos hq _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set cG := truncV q * (4 * K / pendingWeight q) with hcG
  set a := K * Real.log (truncV q) + K * Real.log 2 + K * Real.log (2 * K + 4) +
    Real.log 848 with ha
  set b := 2 * (K : ℝ) + 15 * A₀ with hb
  have hcG0 : 0 ≤ cG := by positivity
  have ha0 : 0 ≤ a := by
    have h₁ := Real.log_nonneg hv₀
    have h₃ : 0 ≤ Real.log (2 * K + 4) := Real.log_nonneg (by linarith)
    have h₄ : 0 ≤ Real.log 848 := Real.log_nonneg (by norm_num)
    positivity
  have hb0 : 0 ≤ b := by positivity
  filter_upwards [eventually_le_memCap halo hK1, eventually_harmonicMass_band halo.le,
    eventually_two_mul_add_one_le' halo,
    Real.tendsto_log_atTop.eventually_ge_atTop
      (max 16 (6 * (4 * (2 * (K : ℝ)) * Real.log 2 + 3 * cG + 2 * a + 2 * b))),
    eventually_gt_atTop 0] with x hcap hV hbig hL hx d hd j k u v r
  set L := Real.log x with hLdef
  set N := 2 * momentPower x with hN
  set B := ⌈L ^ 2⌉₊ with hB
  set M := padCount x + 1 with hM
  have hL16 : 16 ≤ L := le_of_max_le_left hL
  have hL' : 6 * (4 * (2 * (K : ℝ)) * Real.log 2 + 3 * cG + 2 * a + 2 * b) ≤ L :=
    le_of_max_le_right hL
  have hL0 : 0 < L := by linarith
  have hV₀ : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV _ (hd.window i).1).1
  have hV₁ : ∀ i, harmonicMass (band x (d.a i)) ≤ 1 := fun i => (hV _ (hd.window i).1).2
  have hbase : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p :=
    fun p hp => half_le_baseline' hq (hbig d hd p hp)
  have hν : ∀ p, 0 ≤ primeWeight q x d N p := primeWeight_nonneg₃ hbase
  have hVp : ∀ i, ∀ p ∈ band x (d.a i), 1 / 2 ≤ primeMass x d p :=
    fun i p hp => half_le_primeMass₃ hV₀ hp
  have hVν : ∀ p ∈ bandPrimes x d, primeMass x d p * primeWeight q x d N p ≤ 2 * (1 / p) := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    exact primeMass_mul_primeWeight_le (TypeII.band_prime hpi).pos
      (by linarith [hVp i p hpi]) (hbase p hp)
  have hν4 : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 4 := by
    intro i
    calc ∑ p ∈ band x (d.a i), primeWeight q x d N p
        ≤ ∑ p ∈ band x (d.a i), 4 * (1 / (p : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          have h₁ := hVν p (mem_biUnion.2 ⟨i, mem_univ i, hp⟩)
          have h₂ : 1 / 2 * primeWeight q x d N p ≤ primeMass x d p * primeWeight q x d N p :=
            mul_le_mul_of_nonneg_right (hVp i p hp) (hν p)
          linarith
      _ = 4 * harmonicMass (band x (d.a i)) := (mul_sum _ _ _).symm
      _ ≤ 4 := by linarith [hV₁ i]
  have hd₀ : (0 : ℝ) < 2 ^ k := by positivity
  have hY : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm :=
    mul_pos (by positivity) (lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hd.Hm_ge)
  set R := (2 : ℝ) ^ K * (2 * (memCap x d : ℝ) + 4) ^ K * (16 * (1 + 52 * L ^ (3 * A₀)))
    with hR
  have hR0 : 0 ≤ R := by positivity
  have hmain := norm_distinctSum_sub_mul_le (q := q) (A₀ := A₀) (x := x) (d := d) (Y := 2 ^ j)
    (d₀ := 2 ^ k) (u := u) (v := v) (r := r) (B := B) (B' := memCap x d) (N := N) (hcap d hd)
    hv₀ (Real.exp_pos cG).le (by positivity : 0 ≤ truncV q ^ K * R)
    (fun s => chainMeasure_nonneg' (fun p _ => hν p) s)
    (fun j t => sum_dblGhostCoef_le hq hq₁ hν hVν hV₁ j t)
    (fun t => sum_chainEdgeCoef_weight_le hv₀ t
      (sum_norm_chainEdgeCoef_le hq hq₁ hd₀ hY hU hL0 hν hν4 hVp t))
  have hbdry := sum_chainMeasure_norm_chainInit_le (q := q) (x := x) (d := d) (Y := 2 ^ j)
    (d₀ := 2 ^ k) (u := u) (v := v) (r := r) (B := memCap x d) (N := N) (c := 4)
    (fun p _ => hν p) hν4
  have hedge : truncV q ^ K * R ≤ Real.exp (a + b * L ^ (1 / 5 : ℝ)) :=
    edgeRow_le_exp (by linarith) hv₀ hA₀ (Nat.cast_nonneg _)
      (memCap_le hahi.le (fun i => (hd.window i).2) (by linarith))
  have hNr : (N : ℝ) ≤ L ^ (1 / 2 : ℝ) + 2 := by
    have hpos : 0 ≤ L ^ (1 / 2 : ℝ) / 2 := by positivity
    have h₂ : (momentPower x : ℝ) < L ^ (1 / 2 : ℝ) / 2 + 1 := Nat.ceil_lt_add_one hpos
    rw [hN]
    push_cast
    linarith
  have hMr : (M : ℝ) ≤ L ^ (1 / 100 : ℝ) + 1 := by
    rw [hM]
    push_cast
    have : (padCount x : ℝ) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    linarith
  have hBr : L ^ 2 ≤ (B : ℝ) := Nat.le_ceil _
  set E := (2 * (K : ℝ)) * N * Real.log 2 + (N + 1) * cG + N * (a + b * L ^ (1 / 5 : ℝ)) +
    (2 * (K : ℝ)) * M * Real.log 2 with hE
  have hfin : E + L ^ 2 / 2 ≤ (B + 1) * Real.log 2 :=
    log_bound_le hL16 (Nat.cast_nonneg _) hNr hMr hBr (by positivity) ha0 hb0 hcG0 hL'
  have hT : (2 : ℝ) ^ (K * N) * Real.exp cG ^ (N + 1) * (truncV q ^ K * R) ^ N * 4 ^ (K * M) ≤
      Real.exp E := by
    have e₁ : (2 : ℝ) ^ (K * N) ≤ Real.exp ((2 * (K : ℝ)) * N * Real.log 2) := by
      rw [two_pow_eq_exp]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have : 0 ≤ (K : ℝ) * N * Real.log 2 := by positivity
      linarith
    have e₂ : Real.exp cG ^ (N + 1) = Real.exp ((N + 1) * cG) := by
      rw [← Real.exp_nat_mul]
      push_cast
      rfl
    have e₃ : (truncV q ^ K * R) ^ N ≤ Real.exp (N * (a + b * L ^ (1 / 5 : ℝ))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hedge N
    have e₄ : (4 : ℝ) ^ (K * M) = Real.exp ((2 * (K : ℝ)) * M * Real.log 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, two_pow_eq_exp]
      push_cast
      ring_nf
    rw [hE, Real.exp_add, Real.exp_add, Real.exp_add, e₂, e₄]
    gcongr
  have h2B : (0 : ℝ) < 2 ^ (B + 1) := by positivity
  have hexp : Real.exp E ≤ 2 ^ (B + 1) * Real.exp (-(L ^ 2 / 2)) := by
    rw [two_pow_eq_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have hcoef : 0 ≤ (2 : ℝ) ^ (K * N) * Real.exp cG ^ (N + 1) * (truncV q ^ K * R) ^ N := by
    positivity
  refine le_of_mul_le_mul_right ?_ h2B
  calc _ ≤ (2 : ℝ) ^ (K * N) * Real.exp cG ^ (N + 1) * (truncV q ^ K * R) ^ N *
        ∑ s, chainMeasure q x d (2 ^ j) (2 ^ k) u v r (memCap x d) N s *
          ‖chainInit x d (2 ^ j) (2 ^ k) u v r (memCap x d) s‖ := hmain
    _ ≤ (2 : ℝ) ^ (K * N) * Real.exp cG ^ (N + 1) * (truncV q ^ K * R) ^ N * 4 ^ (K * M) :=
        mul_le_mul_of_nonneg_left hbdry hcoef
    _ ≤ Real.exp E := hT
    _ ≤ 2 ^ (B + 1) * Real.exp (-(L ^ 2 / 2)) := hexp
    _ = Real.exp (-(L ^ 2 / 2)) * 2 ^ (B + 1) := mul_comm _ _
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
def truncCap (x: ℝ): ℕ := ⌈Real.log x ^ 2⌉₊
theorem eventually_distinctSum_truncation {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q)
    (hq₁ : q < 1) (hC : 0 < C) (hD : 0 < Dstar) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5)
    (hK : bandThreshold Dstar C ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
        ‖distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (memCap x d)
              (2 * momentPower x) -
            distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (truncCap x)
              (2 * momentPower x)‖ ≤
          Real.exp (-(Real.log x ^ 2 / 2)) := by
  filter_upwards [eventually_norm_distinctSum_sub_le hq hq₁ hC hD halo hahi hK]
    with x hx d hd j k u v r _ _ _ _ _ _
  exact hx d hd j k u v r
theorem eventually_norm_distinctSum_le {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q)
    (hq₁ : q < 1) (hC : 0 < C) (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo)
    (hahi : ahi < 1 / 5) (hK : bandThreshold Dstar C ≤ K) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * ((2 : ℝ) ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
        ‖distinctSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r (truncCap x)
            (2 * momentPower x)‖ ≤
          2 * Real.log x ^ (-((momentPrec Dstar C + 2) * (2 * momentPower x : ℕ))) := by
  have hE₀ : 0 < momentPrec Dstar C := by
    unfold momentPrec squarePrec
    linarith
  have hG₀ : 0 ≤ edgePrec Dstar C := by
    unfold edgePrec
    linarith
  obtain ⟨C₀, hG⟩ := exists_phasedGhost_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    (g := g) hq hq₁ halo
  obtain ⟨Ce, hE⟩ := exists_phasedEdge_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    (A₀ := arcExp Dstar C) hq hq₁ halo hg
  obtain ⟨C₁, hR⟩ := exists_realized_history_le (K := K) (C := C) (CX := CX) (ahi := ahi)
    (g := g) (A₀ := arcExp Dstar C) hq hq₁ halo
  obtain ⟨C₀', hC₀'1, hC₀'⟩ : ∃ C₀' : ℝ, 1 ≤ C₀' ∧ |C₀| ≤ C₀' :=
    ⟨|C₀| + 1, by linarith [abs_nonneg C₀], by linarith⟩
  obtain ⟨Ce', hCe'0, hCe'⟩ : ∃ Ce' : ℝ, 0 ≤ Ce' ∧ Ce ≤ Ce' :=
    ⟨max Ce 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₁', hC₁'1, hC₁'⟩ : ∃ C₁' : ℝ, 1 ≤ C₁' ∧ |C₁| ≤ C₁' :=
    ⟨|C₁| + 1, by linarith [abs_nonneg C₁], by linarith⟩
  have hlog := Real.tendsto_log_atTop
  filter_upwards [hG, hE, hR, eventually_chainEdge_normLe hq hq₁ hC hD hCX halo hahi hK hg,
    eventually_rpow_lt_of_mem_band (by linarith : (0 : ℝ) < alo) 1,
    eventually_harmonicMass_band halo.le,
    hlog.eventually (eventually_highRank_sum_le (C₁ := C₁') (E := momentPrec Dstar C)
      (by linarith) hE₀.le halo.le),
    hlog.eventually (eventually_lowRank_sum_le K (E := momentPrec Dstar C) hC₀'1 hCe'0 hG₀ rfl),
    hlog.eventually (eventually_addrCount_le K), hlog.eventually_ge_atTop 16]
    with x hGx hEx hRx hE₀x hbig hV hhigh hlow haddr hL16 d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set N := 2 * momentPower x with hNdef
  set B := truncCap x with hBdef
  obtain ⟨hN₁, hN₂⟩ := two_mul_momentPower_mem hL0
  have hB : (B : ℝ) ≤ L ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hB3 : (B : ℝ) ≤ L ^ 3 :=
    calc (B : ℝ) ≤ L ^ 2 + 1 := hB
      _ ≤ L ^ 2 + 15 * L ^ 2 := by linarith [one_le_pow₀ (n := 2) hL1]
      _ = 16 * L ^ 2 := by ring
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right hL16 (by positivity)
      _ = L ^ 3 := by ring
  have hJ : (padCount x : ℝ) ≤ L ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  set Q := Fintype.card (BirthAddr (K := K) x B N) with hQdef
  have hQ : (Q : ℝ) ≤ L ^ 4 := by
    have hQeq : Q = K * (padCount x + 1) + (N * K + (N + 1) * B) := by
      simp [hQdef, BirthAddr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hQeq]
    exact haddr N (padCount x) B hN₂ hJ hB
  have hpN : ∀ p ∈ bandPrimes x d, 2 * (N + 1) ≤ p + 1 := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    have hLp := hbig (d.a i) (hd.window i).1 p hpi
    rw [Real.rpow_one] at hLp
    have hs := four_le_rpow_half hL16
    have hss : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h4s : 4 * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have : 2 * ((N : ℝ) + 1) ≤ p + 1 := by linarith
    exact_mod_cast this
  have hν₀ : ∀ p ∈ bandPrimes x d, 0 ≤ primeWeight q x d N p := by
    intro p hp
    obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
    exact (primeWeight_le_two_div q x d hq.le hpi (hV (d.a i) (hd.window i).1).1
      (hpN p hp)).1
  have hν : ∀ i, ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 2 := fun i =>
    sum_band_primeWeight_le q x d hq.le (hV (d.a i) (hd.window i).1).1 fun p hp =>
      hpN p (mem_biUnion.2 ⟨i, mem_univ _, hp⟩)
  have hμ : ∀ s, 0 ≤ chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s := chainMeasure_nonneg hν₀
  have hW := wnormSq_chainInit_le (Y := 2 ^ j) (d₀ := 2 ^ k) (u := u) (v := v) (r := r) (B := B)
    hν₀ hν
  set P := (bandPrimes x d).sup id + 1 with hP
  have hβ : ∀ s : ChainState x d (2 ^ j) (2 ^ k) u v r B,
      ∀ h ∈ histories x d (2 ^ j) (2 ^ k) u v r B N, ∀ a p, births s h a = some p → p < P :=
    fun s h hh a p hp => Nat.lt_succ_of_le (le_sup (f := id) (births_mem_bandPrimes s hh a p hp))
  have hGψ : ∀ (j' : ℕ) (ψ : Fin B → Option ℕ → ℂ), (∀ k o, ‖ψ k o‖ ≤ 1) →
      NormLe (chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N)
        (chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N)
        (phasedGhost q x d (2 ^ j) (2 ^ k) u v r B N j' ψ) C₀' := fun j' ψ hψ =>
    NormLe.mono hμ (abs_nonneg _) hC₀'
      (hGx d hd (2 ^ j) (2 ^ k) u v r B N j' hB3 rfl ψ hψ).abs
  have hEψ : ∀ ψ : Fin K → Option ℕ → ℂ, (∀ i o, ‖ψ i o‖ ≤ 1) →
      NormLe (chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N)
        (chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N)
        (phasedEdge q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N ψ) (L ^ Ce') :=
    fun ψ hψ => NormLe.mono hμ (Real.rpow_nonneg hL0.le _)
      (Real.rpow_le_rpow_of_exponent_le hL1 hCe')
      (hEx d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B N hB3 rfl ψ hψ)
  have hE₀ := hE₀x d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B N hB3 rfl
  set r₀ := ⌈L ^ (9 / 20 : ℝ)⌉₊ with hr₀def
  have hlo : ∀ 𝒞 ∈ (blockSystems (BirthAddr (K := K) x B N)).filter (blockRank · < r₀),
      ‖blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N 𝒞‖ ≤
        C₀' ^ (N + 1) * L ^ (-edgePrec Dstar C * N +
          (Ce' + edgePrec Dstar C) * ((2 * blockRank 𝒞 : ℕ) : ℝ)) *
            2 ^ (K * (padCount x + 1)) := by
    intro 𝒞 h𝒞
    have h𝒞' := (mem_filter.1 h𝒞).1
    have hU : ((𝒞.biUnion id).card : ℝ) ≤ ((2 * blockRank 𝒞 : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le_two_mul_blockRank h𝒞'
    have hc0 : 0 ≤ C₀' ^ (N + 1) * L ^ (-edgePrec Dstar C * N +
        (Ce' + edgePrec Dstar C) * (𝒞.biUnion id).card) :=
      mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hL0.le _)
    calc ‖blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N 𝒞‖
        ≤ C₀' ^ (N + 1) * L ^ (-edgePrec Dstar C * N +
            (Ce' + edgePrec Dstar C) * (𝒞.biUnion id).card) *
          wnormSq (chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N)
            (chainInit x d (2 ^ j) (2 ^ k) u v r B) :=
          norm_blockSum_le hμ h𝒞' (Nat.succ_pos _) hβ hc0 fun ψ hψ hψU =>
            normLe_phasedProduct hL1 (by linarith) (by linarith) hμ hGψ hEψ hE₀ hψ hψU
      _ ≤ C₀' ^ (N + 1) * L ^ (-edgePrec Dstar C * N +
            (Ce' + edgePrec Dstar C) * ((2 * blockRank 𝒞 : ℕ) : ℝ)) *
          2 ^ (K * (padCount x + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)) hW
            (wnormSq_nonneg hμ _) (mul_nonneg (pow_nonneg (by linarith) _)
              (Real.rpow_nonneg hL0.le _))
          exact Real.rpow_le_rpow_of_exponent_le hL1
            (add_le_add_right (mul_le_mul_of_nonneg_left hU (by linarith)) _)
  have hhi : ∀ 𝒞 ∈ (blockSystems (BirthAddr (K := K) x B N)).filter (¬blockRank · < r₀),
      ‖blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N 𝒞‖ ≤
        L ^ (C₁' * (N + 1)) * (C₁' * Real.exp (-L ^ alo)) ^ blockRank 𝒞 := by
    intro 𝒞 h𝒞
    have h := hRx d hd j k u v r hu₁ hu₂ hv₁ hv₂ hr₀ hr₁ B N hB3 rfl 𝒞 (mem_filter.1 h𝒞).1
    refine (norm_blockSum_le_realized hμ 𝒞).trans (h.trans ?_)
    have ha : L ^ (C₁ * (N + 1)) ≤ L ^ (C₁' * (N + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hL1
        (mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans hC₁') (by positivity))
    have hb : (C₁ * Real.exp (-L ^ alo)) ^ blockRank 𝒞 ≤
        (C₁' * Real.exp (-L ^ alo)) ^ blockRank 𝒞 := by
      refine (le_abs_self _).trans ?_
      rw [abs_pow, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hC₁' (Real.exp_pos _).le) _
    calc L ^ (C₁ * (N + 1)) * (C₁ * Real.exp (-L ^ alo)) ^ blockRank 𝒞
        ≤ L ^ (C₁ * (N + 1)) * (C₁' * Real.exp (-L ^ alo)) ^ blockRank 𝒞 :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hL0.le _)
      _ ≤ L ^ (C₁' * (N + 1)) * (C₁' * Real.exp (-L ^ alo)) ^ blockRank 𝒞 :=
          mul_le_mul_of_nonneg_right ha
            (pow_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) _)
  have hlowsum := norm_sum_blockCoef_mul_le (filter_subset _ _) (R := range r₀)
    (fun 𝒞 h => mem_range.2 (mem_filter.1 h).2)
    (blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N)
    (f := fun t => C₀' ^ (N + 1) * L ^ (-edgePrec Dstar C * N +
      (Ce' + edgePrec Dstar C) * ((2 * t : ℕ) : ℝ)) * 2 ^ (K * (padCount x + 1)))
    (fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (Real.rpow_nonneg hL0.le _)) (by positivity)) hlo
  have hhighsum := norm_sum_blockCoef_mul_le (filter_subset _ _) (R := Ico r₀ (Q + 1))
    (fun 𝒞 h => mem_Ico.2 ⟨not_lt.1 (mem_filter.1 h).2,
      Nat.lt_succ_of_le (blockRank_le_card (mem_filter.1 h).1)⟩)
    (blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N)
    (f := fun t => L ^ (C₁' * (N + 1)) * (C₁' * Real.exp (-L ^ alo)) ^ t)
    (fun _ _ => mul_nonneg (Real.rpow_nonneg hL0.le _)
      (pow_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) _)) hhi
  rw [distinctSum_eq_sum_blockSum, ← sum_filter_add_sum_filter_not _ (blockRank · < r₀)]
  calc ‖∑ 𝒞 ∈ (blockSystems (BirthAddr (K := K) x B N)).filter (blockRank · < r₀),
          (blockCoef 𝒞 : ℂ) * blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N 𝒞 +
        ∑ 𝒞 ∈ (blockSystems (BirthAddr (K := K) x B N)).filter (¬blockRank · < r₀),
          (blockCoef 𝒞 : ℂ) * blockSum q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N 𝒞‖
      ≤ L ^ (-((momentPrec Dstar C + 2) * N)) + L ^ (-((momentPrec Dstar C + 2) * N)) :=
        (norm_add_le _ _).trans (add_le_add
          (hlowsum.trans (hlow N (padCount x) Q hN₁ hJ hQ))
          (hhighsum.trans (hhigh N Q hN₂ hQ)))
    _ = 2 * L ^ (-((momentPrec Dstar C + 2) * N)) := by ring
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem omitProd_le {J: ℕ} {p: Lists K J} {Λ: ℝ} (hΛ: 1 ≤ Λ)
    (hp : ∀ i h, (p i h : ℝ) ≤ Λ) (o : Fin K → Fin (J + 1)) :
    (omitProd p o : ℝ) ≤ Λ ^ (K * (J + 1)) := by
  unfold omitProd
  push_cast
  calc ∏ i, ∏ h ∈ univ.erase (o i), (p i h : ℝ) ≤ ∏ _i : Fin K, Λ ^ (J + 1) := by
        refine prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ => ?_
        calc ∏ h ∈ univ.erase (o i), (p i h : ℝ) ≤ ∏ _h ∈ univ.erase (o i), Λ :=
              prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hp i h
          _ = Λ ^ J := by
              rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
                Nat.add_sub_cancel]
          _ ≤ Λ ^ (J + 1) := pow_le_pow_right₀ hΛ (Nat.le_succ J)
    _ = Λ ^ (K * (J + 1)) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
theorem listProd_le_pow {J: ℕ} {p: Lists K J} {Λ: ℝ} (hp: ∀ i h, (p i h: ℝ) ≤ Λ) :
    (listProd p : ℝ) ≤ Λ ^ (K * (J + 1)) := by
  unfold listProd
  push_cast
  calc ∏ i, ∏ h, (p i h : ℝ) ≤ ∏ _i : Fin K, ∏ _h : Fin (J + 1), Λ :=
        prod_le_prod₀ (fun i _ => prod_nonneg fun h _ => Nat.cast_nonneg _) fun i _ =>
          prod_le_prod₀ (fun h _ => Nat.cast_nonneg _) fun h _ => hp i h
    _ = Λ ^ (K * (J + 1)) := by
        simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
theorem prod_le_pow_of_forall {x: ℝ} {d: Data K} {Λ: ℝ} (hΛ: 1 ≤ Λ)
    (hband : ∀ i, ∀ q ∈ band x (d.a i), (q : ℝ) ≤ Λ) {T : Fin K → ℕ}
    (hT : ∀ i, T i = 1 ∨ T i ∈ band x (d.a i)) : ((∏ i, T i : ℕ) : ℝ) ≤ Λ ^ K := by
  push_cast
  calc ∏ i, (T i : ℝ) ≤ ∏ _i : Fin K, Λ := by
        refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        rcases hT i with h | h
        · rw [h, Nat.cast_one]
          exact hΛ
        · exact hband i _ h
    _ = Λ ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
theorem card_piFinset_le {x: ℝ} {d: Data K} {Λ: ℝ} (hΛ: 1 ≤ Λ)
    (hcard : ∀ i, ((band x (d.a i)).card : ℝ) ≤ Λ) (t : Fin K → Finset ℕ)
    (ht : ∀ i, t i = {1} ∨ t i = band x (d.a i)) :
    ((Fintype.piFinset t).card : ℝ) ≤ Λ ^ K := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ i, ((t i).card : ℝ) ≤ ∏ _i : Fin K, Λ := by
        refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        rcases ht i with h | h
        · rw [h, card_singleton, Nat.cast_one]
          exact hΛ
        · rw [h]
          exact hcard i
    _ = Λ ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
theorem eq_one_or_mem_band_of_mem_selections {x: ℝ} {d: Data K} {I: Finset (Fin K)}
    {i : Fin K} {Z : Fin K → ℕ} (hZ : Z ∈ selections x d I i) (j : Fin K) :
    Z j = 1 ∨ Z j ∈ band x (d.a j) := by
  have h := Fintype.mem_piFinset.1 hZ j
  split_ifs at h
  · exact Or.inr h
  · exact Or.inl (mem_singleton.1 h)
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
