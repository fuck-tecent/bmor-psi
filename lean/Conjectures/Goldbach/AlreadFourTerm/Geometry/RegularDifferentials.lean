import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase
import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

section
/-! 用赋值环描述函数域的正则微分及低亏格曲线。 -/

/- P.M01137 · PadicValuationGraphs.IooCarrierCondition -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers IntermediateField Module
open Polynomial hiding map_ne_zero
namespace w932223
def v967360 (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (P : ValuationSubring L) (π : L)
    (n : ℕ) : Submodule k L :=
  { carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O}
  , add_mem' := by
      intro a b ha hb O hO
      simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
    zero_mem' := by
      intro O _
      simp
    smul_mem' := by
      intro c f hf O hO
      simp only [Algebra.smul_def, mul_assoc]
      exact O.mul_mem _ _ (hO c) (hf O hO) }
def w369767 {L : Type} [Field L] (P : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ P.valuation π < 1 ∧ ∀ f : L, f ≠ 0 → ∃ n : ℤ, P.valuation (f * π ^ n) = 1
theorem w246149 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (f : L)
    (hf : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → f ∈ O) :
    ∃ c : k, algebraMap k L c = f := by
  by_contra w713276
  push Not at w713276
  have hnot : f ∉ (integralClosure k L).toSubring := by
    intro hmem
    have hint : IsIntegral k f := hmem
    obtain ⟨c, hc⟩ := hC.2 f hint.isAlgebraic
    exact w713276 c hc
  obtain ⟨V, w410659, w118556⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  refine w118556 (hf V fun c => w410659 ?_)
  show algebraMap k L c ∈ (integralClosure k L).toSubring
  exact isIntegral_algebraMap
theorem w454636 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)
theorem w882987 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2
theorem w129891 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (w454636 P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [w882987 P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, w882987 P hk hp]
theorem w158402 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have w190203 : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [w129891 P hk ht q w190203, mul_one]
theorem w637181 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := w158402 P hk ht s hs
  obtain ⟨n, hn⟩ := w158402 P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]
theorem w078312 {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, w802658⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact w802658 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)
theorem w322311 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with w573381
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra w713276
    push Not at w713276
    apply w078312 P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := w713276
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi w931535 heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have w163131 : (g j : L) ≠ 0 := left_ne_zero_of_mul w931535
      obtain ⟨scaledDifferentialMinor, w706241, hi⟩ := w637181 P hk ht _ (g i).2 hgi
      obtain ⟨w353001, w887069, hj⟩ := w637181 P hk ht _ (g j).2 w163131
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (w706241 + w353001) (w887069 + scaledDifferentialMinor)
      calc v (x i) * v t ^ (w706241 + w353001)
          = v (x i) * (v (g i : L) * v t ^ scaledDifferentialMinor) * v t ^ w353001 := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ scaledDifferentialMinor * v t ^ w353001) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ scaledDifferentialMinor * v t ^ w353001) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ w353001) * v t ^ scaledDifferentialMinor := by ac_rfl
        _ = v (x j) * v t ^ (w887069 + scaledDifferentialMinor) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega
theorem w285265 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (w591162 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' w591162 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)
theorem w465194 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (w350689 : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have w591162 : γ ≤ 1 := ha.trans w350689.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (w285265 hγ w591162 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (w285265 hγ w591162 hb w350689 hmn))
theorem w666119 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (w591162 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' w591162 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)
theorem w494184 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (w846707 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (w029106 : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    w322311 P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ w029106)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w846707)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w029106)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact w666119 hγ ht.le hc hf hlt h
  · exact w666119 hγ ht.le hc hf hlt h.symm
theorem w078466 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (w846707 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have w217862 : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using w217862
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w846707)
  have w713276 : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    w322311 P hk ht (fun i => f (i : ℕ)) (fun i => w713276 i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact w465194 hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h
theorem w550786 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (w452736 : 0 < P.valuation π) (w237831 : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ w452736 w237831
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this
theorem w688268 {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (w628411 : P.valuation t ≤ P.valuation π) (w452736 : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (w628411.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have w410050 : π ≠ 0 := (Valuation.ne_zero_iff _).1 w452736.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ w452736, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ w452736]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f w410050).symm
      rw [e, map_mul, hn, pow_succ]
theorem w508413 {k L : Type} [Field k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) :
    ∃ t : L, t ≠ 0 ∧ P.valuation t < 1 ∧ FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨s, hs, hfin⟩, -⟩ := hC
  obtain ⟨hk, hres⟩ := hP
  by_cases hsP : s ∈ P
  · obtain ⟨c, hc⟩ := hres s hsP
    refine ⟨s - algebraMap k L c, ?_, hc, ?_⟩
    · intro h
      apply hs
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    · have e : k⟮s - algebraMap k L c⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2
            (sub_mem (mem_adjoin_simple_self k s) (IntermediateField.algebraMap_mem _ c))
        · apply adjoin_simple_le_iff.2
          have := add_mem (mem_adjoin_simple_self k (s - algebraMap k L c))
            (IntermediateField.algebraMap_mem k⟮s - algebraMap k L c⟯ c)
          simpa using this
      rw [e]
      exact hfin
  · have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
    · have : 1 < P.valuation s := by
        rw [← not_le, P.valuation_le_one_iff]
        exact hsP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ this
    · have e : k⟮s⁻¹⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))
        · apply adjoin_simple_le_iff.2
          simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)
      rw [e]
      exact hfin
theorem w516615 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) : ∃ π : L, w369767 P π := by
  obtain ⟨t, w846707, ht, hfin⟩ := w508413 hC P hP
  have hk : ∀ c : k, algebraMap k L c ∈ P := hP.1
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w846707)
  obtain ⟨a, ⟨π, w291169, w628411, w237831⟩, hmax⟩ := Set.exists_max_image _ id
    (w078466 P hk w846707 ht) ⟨P.valuation t, t, rfl, le_rfl, ht⟩
  subst w291169
  have w452736 : 0 < P.valuation π := hγ.trans_le w628411
  have w098429 : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := w550786 P (w078466 P hk w846707 ht) w452736 w237831
  have w800715 : ∀ f : L, f ≠ 0 → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
    intro f w029106 hf1
    obtain ⟨N, hN⟩ := w494184 P hk w846707 ht f w029106 hf1
    apply w688268 P w628411 w452736 w098429 (M * N) f _ hf1
    calc P.valuation π ^ (M * N) = (P.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ P.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ P.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 w452736.ne', w237831, ?_⟩
  intro f w029106
  rcases lt_trichotomy (P.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := w800715 f w029106 h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ w452736.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : P.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := w800715 f⁻¹ (inv_ne_zero w029106) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 w029106)]
theorem w741593 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨t0, w846707, hfin⟩, -⟩ := hC
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton w846707 ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let w886916 := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let w302779 := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ w886916 := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ w886916 := Algebra.toModule
  let : SMul k⟮t⟯ w886916 := Algebra.toSMul
  let : Algebra k⟮t0⟯ w302779 := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ w302779 := Algebra.toModule
  let : SMul k⟮t0⟯ w302779 := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ w886916 :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional w886916 L := by
    unfold w886916
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ w302779 L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ w302779 L
  have : IsScalarTower k⟮t⟯ w886916 L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ w886916 L
theorem w545947 {k L : Type} [Field k] [Field L] [Algebra k L] (t f : L) :
    (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → f ∈ O) ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : f ∈ (integralClosure (Algebra.adjoin k {t}).toSubring L).toSubring ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := Iff.rfl
  rw [← key, ← h, Subring.mem_iInf]
  constructor
  · rintro hf ⟨V, hV⟩
    exact hf V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  · intro hf O hk ht
    refine hf ⟨O, ?_⟩
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · rw [Set.mem_singleton_iff.mp hx]
      exact ht
theorem w207063 {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) {ι : Type}
    [Fintype ι] (g : ι → k⟮t⟯) :
    ∃ D : k[X], aeval t D ≠ 0 ∧ ∀ l, ∃ P : k[X], aeval t P = (g l : L) * aeval t D := by
  classical
  have h1 : ∀ l, ∃ P Q : k[X], aeval t Q ≠ 0 ∧ (g l : L) = aeval t P / aeval t Q := by
    intro l
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g l : L)).1 (g l).2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs]
      simp
    · exact ⟨r, s, hs, hrs⟩
  choose P Q hQ hPQ using h1
  refine ⟨∏ l, Q l, ?_, fun l => ⟨P l * ∏ l' ∈ Finset.univ.erase l, Q l', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hQ l
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ l), hPQ l]
    simp only [map_mul, map_prod]
    field_simp [hQ l]
theorem w662901 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (t : L) (ht : Transcendental k t) (n m : ℕ) (s : Fin m → L)
    (hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {t}) L)
    (hind : ∀ c : Fin m → k,
      (∑ i, c i • s i) * (t ^ n)⁻¹ ∈ integralClosure (Algebra.adjoin k {t}) L → c = 0) :
    m ≤ n * finrank k⟮t⟯ L := by
  classical
  set S := integralClosure (Algebra.adjoin k {t}) L with hS
  have w846707 : t ≠ 0 := ht.ne_zero
  have hinj : Function.Injective (aeval (R := k) t) := transcendental_iff_injective.mp ht
  letI : Algebra k[X] L := (aeval (R := k) t).toRingHom.toAlgebra
  have w387345 : ∀ (p : k[X]) (x : L), p • x = aeval t p * x := fun p x => Algebra.smul_def p x
  have : Module.IsTorsionFree k[X] L := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [w387345] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact hinj (by simpa using h)
    · right
      exact h
  have hA : ∀ p : k[X], aeval t p ∈ S := fun p =>
    (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := L)
        (x := ⟨aeval t p, Polynomial.aeval_mem_adjoin_singleton k t⟩))
  set M : Submodule k[X] L := Submodule.span k[X] (Set.range s) with hM
  have w247499 : ∀ x ∈ M, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs i
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [w387345]
      exact S.mul_mem (hA a) hx
  have : Module.Finite k[X] M := Module.Finite.span_of_finite _ (Set.finite_range s)
  have : Module.Free k[X] M := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis k[X] M with hb
  have : FiniteDimensional k⟮t⟯ L := w741593 hC t ht
  have hr : Fintype.card (Module.Free.ChooseBasisIndex k[X] M) ≤ finrank k⟮t⟯ L := by
    apply LinearIndependent.fintype_card_le_finrank (b := fun l => ((b l : M) : L))
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨D, hD, hP⟩ := w207063 t g
    choose P hP using hP
    have h0 : ∑ l, P l • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, w387345, hP, ZeroMemClass.coe_zero]
      have := congrArg (fun z => aeval t D * z) hg
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Algebra.smul_def]
      change (g l' : L) * aeval t D * (b l' : L) = aeval t D * ((g l' : L) * (b l' : L))
      ring
    have hPl := Fintype.linearIndependent_iff.mp b.linearIndependent P h0 l
    have := hP l
    rw [hPl, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right hD)
  have hmem : ∀ i, s i ∈ M := fun i => Submodule.subset_span ⟨i, rfl⟩
  let v : Fin m → (Module.Free.ChooseBasisIndex k[X] M × Fin n → k) := fun i w526082 =>
    (b.repr ⟨s i, hmem i⟩ w526082.1).coeff w526082.2
  have w573381 : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      apply hind c
      set x : M := ∑ i, (C (c i)) • (⟨s i, hmem i⟩ : M) with hx
      have hxL : (x : L) = ∑ i, c i • s i := by
        simp only [hx, Submodule.coe_sum, Submodule.coe_smul, w387345, aeval_C, Algebra.smul_def]
      have w734129 : ∀ l, ∀ j < n, (b.repr x l).coeff j = 0 := by
        intro l j hj
        have := congrFun hc (l, ⟨j, hj⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [← this, hx, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, finsetSum_coeff, coeff_C_mul]
      have w672845 : ∀ l, X ^ n ∣ b.repr x l := fun l => X_pow_dvd_iff.2 (w734129 l)
      choose q hq using w672845
      have hxy : x = (X ^ n : k[X]) • ∑ l, q l • b l := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hq l, mul_smul]
      rw [← hxL, hxy, Submodule.coe_smul, w387345, map_pow, aeval_X, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n w846707), one_mul]
      exact w247499 _ (Submodule.coe_mem _)
    intro i
    rw [hc0]
    rfl
  have hm := w573381.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hm
  calc m ≤ Fintype.card (Module.Free.ChooseBasisIndex k[X] M) * n := hm
    _ ≤ finrank k⟮t⟯ L * n := Nat.mul_le_mul_right n hr
    _ = n * finrank k⟮t⟯ L := Nat.mul_comm _ _
theorem w166545 {L S : Type} [Field L] [CommRing S] [Algebra S L]
    (O : ValuationSubring L) (hO : ∀ s : S, algebraMap S L s ∈ O) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1 := by
  let φ : S →+* O := (algebraMap S L).codRestrict O hO
  refine ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap]
  exact ValuationSubring.valuation_lt_one_iff O (φ s)
theorem w228871 {S : Type} [CommRing S] [IsDedekindDomain S] (Q : Ideal S)
    [hQ : Q.IsMaximal] (c d : S) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ z, z ∉ Q ∧ ∃ s, z * c = d * s ∨ (z * d = c * s ∧ s ∈ Q) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hc
  have hd' : Ideal.span {d} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  obtain ⟨w121925, w380577, w009678⟩ := Ideal.eq_prime_pow_mul_coprime hc' Q
  obtain ⟨w504786, w485398, w469865⟩ := Ideal.eq_prime_pow_mul_coprime hd' Q
  generalize Multiset.count Q _ = γ at w009678
  generalize Multiset.count Q _ = δ at w469865
  have w968726 : ∀ J : Ideal S, Q ⊔ J = ⊤ → ¬ J ≤ Q := fun J w513829 hle =>
    hQ.ne_top (by rw [← w513829, sup_eq_left.mpr hle])
  rcases le_or_gt δ γ with h | h
  · obtain ⟨z, hzJ, w500641⟩ := SetLike.not_le_iff_exists.mp (w968726 w504786 w485398)
    have w395796 : c ∈ Q ^ δ := by
      have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
      rw [w009678] at this
      have h1 : c ∈ Q ^ γ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have w100591 : z * c ∈ Ideal.span {d} := by
      rw [w469865, mul_comm (Q ^ δ)]
      exact Ideal.mul_mem_mul hzJ w395796
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp w100591
    exact ⟨z, w500641, s, Or.inl (by rw [← hs]; ring)⟩
  · obtain ⟨z, hzJ, w500641⟩ := SetLike.not_le_iff_exists.mp (w968726 w121925 w380577)
    have hdmem : d ∈ Q ^ (γ + 1) := by
      have : d ∈ Ideal.span {d} := Ideal.mem_span_singleton_self d
      rw [w469865] at this
      have h1 : d ∈ Q ^ δ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have w775185 : z * d ∈ Ideal.span {c} * Q := by
      have e : Ideal.span {c} * Q = w121925 * Q ^ (γ + 1) := by rw [w009678]; ring
      rw [e]
      exact Ideal.mul_mem_mul hzJ hdmem
    obtain ⟨s, w034466, hs⟩ := Ideal.mem_span_singleton_mul.mp w775185
    exact ⟨z, w500641, s, Or.inr ⟨hs.symm, w034466⟩⟩
theorem w455973 {L S : Type} [Field L] [CommRing S] [IsDedekindDomain S]
    [Algebra S L] [IsFractionRing S L] (O P : ValuationSubring L) (Q : Ideal S) [Q.IsMaximal]
    (hO : ∀ s : S, algebraMap S L s ∈ O) (hP : ∀ s : S, algebraMap S L s ∈ P)
    (w960047 : ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1)
    (hQP : ∀ s, s ∈ Q ↔ P.valuation (algebraMap S L s) < 1) : O ≤ P := by
  intro x hx
  by_contra hxP
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.zero_mem)
  have w883883 : P.valuation x⁻¹ < 1 := by
    have hle : P.valuation x⁻¹ ≤ 1 :=
      (P.valuation_le_one_iff _).mpr ((P.mem_or_inv_mem x).resolve_left hxP)
    refine lt_of_le_of_ne hle fun h => hxP ((P.valuation_le_one_iff x).mp ?_)
    rw [map_inv₀, inv_eq_one] at h
    exact h.le
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective S x⁻¹
  have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have w364810 : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have w697155 : algebraMap S L c ≠ 0 := by
    intro h
    rw [h, zero_div] at hcd
    exact hx0 (inv_eq_zero.mp hcd.symm)
  have hc0 : c ≠ 0 := fun h => w697155 (by rw [h, map_zero])
  obtain ⟨z, w500641, s, hs⟩ := w228871 Q c d hc0 w579870
  have w490566 : O.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (hO z)) (not_lt.mp fun h => w500641 ((w960047 z).mpr h))
  have w138866 : P.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((P.valuation_le_one_iff _).mpr (hP z)) (not_lt.mp fun h => w500641 ((hQP z).mpr h))
  have w353545 : algebraMap S L z ≠ 0 := fun h => by rw [h, map_zero] at w490566; exact zero_ne_one w490566
  rcases hs with hs | ⟨hs, w034466⟩
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hs' : algebraMap S L s = algebraMap S L z * x⁻¹ := by
      rw [← hcd, mul_div_assoc', eq_div_iff w364810]
      linear_combination -hm
    have hsP : P.valuation (algebraMap S L s) < 1 := by
      rw [hs', map_mul, w138866, one_mul]
      exact w883883
    have w290170 := (w960047 s).mp ((hQP s).mpr hsP)
    have w598112 : O.valuation x⁻¹ < 1 := by
      have e : x⁻¹ = algebraMap S L s * (algebraMap S L z)⁻¹ := by
        rw [hs']
        field_simp
      rw [e, map_mul, map_inv₀, w490566, inv_one, mul_one]
      exact w290170
    have w538510 : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
    have hlt : O.valuation x * O.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' w538510) w598112
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hlt
    exact lt_irrefl _ hlt
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hx' : x = algebraMap S L s * (algebraMap S L z)⁻¹ := by
      have e : x = algebraMap S L d / algebraMap S L c := by rw [← inv_div, hcd, inv_inv]
      rw [e, ← div_eq_mul_inv, div_eq_div_iff w697155 w353545]
      linear_combination hm
    have w808739 : P.valuation x < 1 := by
      rw [hx', map_mul, map_inv₀, w138866, inv_one, mul_one]
      exact (hQP s).mp w034466
    exact hxP ((P.valuation_le_one_iff x).mp w808739.le)
theorem w177360 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : w369767 P π)
    (n : ℕ) : ∃ u ∈ integralClosure (Algebra.adjoin k {π}) L, P.valuation u = 1 ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → π ∈ O →
        u * (π ^ n)⁻¹ ∈ O := by
  have w248363 := hP.1
  have w635700 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hD : ∀ f, f ∈ integralClosure (Algebra.adjoin k {π}) L → ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf O hk w997113 => (w545947 π f).mpr hf O hk w997113
  have w628411 : Transcendental k π := by
    intro halg
    have hmem : π⁻¹ ∈ integralClosure (Algebra.adjoin k {π}) L :=
      halg.inv.isIntegral.tower_top
    have h1 := (P.valuation_le_one_iff _).mpr (hD _ hmem P w248363 w635700)
    have h2 : P.valuation π * P.valuation π⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one] at h2
    exact lt_irrefl _ h2
  have : FiniteDimensional k⟮π⟯ L := w741593 hC π w628411
  have : IsPrincipalIdealRing (Algebra.adjoin k {π}) := by
    have hinj : Function.Injective (Polynomial.aeval (R := k) π) :=
      transcendental_iff_injective.mp w628411
    let e := (AlgEquiv.ofInjective (Polynomial.aeval (R := k) π) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k π).symm)
    exact IsPrincipalIdealRing.of_surjective (e : k[X] →+* Algebra.adjoin k {π}) e.surjective
  have : IsDedekindDomain (Algebra.adjoin k {π}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable k⟮π⟯ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k
    ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
    k ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1
    k ({π} : Set L) L
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {π}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {π}) k⟮π⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {π}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮π⟯ L
  have w799368 : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      ∀ s : integralClosure (Algebra.adjoin k {π}) L,
        algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s ∈ O :=
    fun O hk h s => hD s s.2 O hk h
  have w084684 : π ∈ integralClosure (Algebra.adjoin k {π}) L :=
    (w545947 π π).mp (fun O _ h => h)
  let π' : integralClosure (Algebra.adjoin k {π}) L := ⟨π, w084684⟩
  obtain ⟨w989620, w682591, hQP⟩ := w166545 P (w799368 P w248363 w635700)
  have w505960 : π' ∈ w989620 := (hQP π').mpr hπ.2.1
  have w963526 : π' ≠ 0 := fun h => hπ.1 (congrArg Subtype.val h)
  have w647840 : w989620.IsMaximal := w682591.isMaximal (fun h => w963526 (by
    rw [h] at w505960
    exact (Submodule.mem_bot _).mp w505960))
  have hI : Ideal.span {π' ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ w963526
  obtain ⟨J, w513829, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI w989620
  generalize Multiset.count w989620 _ = a at hIJ
  have w417636 : ¬ J ≤ w989620 := fun hle => w647840.ne_top (by rw [← w513829, sup_eq_left.mpr hle])
  obtain ⟨u, w556180, w565316⟩ := SetLike.not_le_iff_exists.mp w417636
  refine ⟨(u : L), u.2, ?_, ?_⟩
  · exact le_antisymm ((P.valuation_le_one_iff _).mpr (w799368 P w248363 w635700 u))
      (not_lt.mp fun h => w565316 ((hQP u).mpr h))
  · intro O w034648 w483739 w997113
    obtain ⟨w926827, w327334, w960047⟩ := w166545 O (w799368 O w034648 w997113)
    have w713276 : ¬ w989620 ^ a ≤ w926827 := by
      intro hle
      have h1 : w989620 ≤ w926827 := w327334.le_of_pow_le hle
      have h2 : w926827 ≠ ⊤ := fun h => by
        have w860464 := (w960047 1).mp (h ▸ Submodule.mem_top)
        rw [map_one, map_one] at w860464
        exact lt_irrefl _ w860464
      have h3 : w989620 = w926827 := w647840.eq_of_le h2 h1
      have w007035 : ∀ s, s ∈ w989620 ↔
          O.valuation (algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s) < 1 := by
        rw [h3]
        exact w960047
      exact w483739 (le_antisymm
        (w455973 O P w989620 (w799368 O w034648 w997113) (w799368 P w248363 w635700) w007035 hQP)
        (w455973 P O w989620 (w799368 P w248363 w635700) (w799368 O w034648 w997113) hQP w007035))
    obtain ⟨q, hqa, w071167⟩ := SetLike.not_le_iff_exists.mp w713276
    have w708448 : u * q ∈ Ideal.span {π' ^ n} := by
      rw [hIJ, mul_comm]
      exact Ideal.mul_mem_mul w556180 hqa
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp w708448
    have w094685 : O.valuation (q : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (w799368 O w034648 w997113 q))
        (not_lt.mp fun h => w071167 ((w960047 q).mpr h))
    have w190203 : (q : L) ≠ 0 := fun h => by rw [h, map_zero] at w094685; exact zero_ne_one w094685
    have hs' : (s : L) * π ^ n = (u : L) * (q : L) := by
      have h := congrArg Subtype.val hs
      simpa using h
    have heq : (u : L) * (π ^ n)⁻¹ = (s : L) * (q : L)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hπ.1) w190203]
      linear_combination -hs'
    rw [heq]
    apply (O.valuation_le_one_iff _).mp
    rw [map_mul, map_inv₀, w094685, inv_one, mul_one]
    exact (O.valuation_le_one_iff _).mpr (w799368 O w034648 w997113 s)
theorem w198230 {L : Type} [Field L] {P : ValuationSubring L} {π : L}
    (hπ : w369767 P π) {x : L} (hx : P.valuation x < 1) : x * π⁻¹ ∈ P := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨m, hm⟩ := hπ.2.2 x hx0
  rcases m with j | j
  · exfalso
    have h1 : P.valuation (π ^ j) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hπ.2.1.le j
    have h2 : P.valuation (x * π ^ (Int.ofNat j)) < 1 := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hx
    rw [hm] at h2
    exact lt_irrefl _ h2
  · have w452736 : π ≠ 0 := hπ.1
    have e : x * π⁻¹ = (x * π ^ Int.negSucc j) * π ^ j := by
      rw [zpow_negSucc]
      field_simp
      ring
    rw [e]
    refine P.mul_mem _ _ ?_ (P.pow_mem ?_ j)
    · exact (P.valuation_le_one_iff _).mp hm.le
    · exact (P.valuation_le_one_iff _).mp hπ.2.1.le
theorem w390097 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} (hP : ∀ c : k, algebraMap k L c ∈ P) (π : L) (n : ℕ) (f : L) :
    f ∈ v967360 k P π n ↔ (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P →
      f ∈ O) ∧ f * π ^ n ∈ P := by
  constructor
  · intro hf
    refine ⟨fun O hO w483739 => ?_, ?_⟩
    · have := hf O hO
      rwa [ite_eq_right w483739, mul_one] at this
    · have := hf P hP
      rwa [ite_eq_left rfl] at this
  · rintro ⟨h1, h2⟩ O hO
    by_cases w483739 : O = P
    · subst w483739
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right w483739, mul_one]
      exact h1 O hO w483739
theorem w153949 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (π : L) : v967360 k P π 0 ≤ k ∙ (1 : L) := by
  intro f hf
  obtain ⟨c, hc⟩ := w246149 hC f (fun O hO => by
    have := hf O hO
    simpa using this)
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
theorem w342914 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : w369767 P π) (n : ℕ) :
    ∃ f₀ : L, v967360 k P π (n + 1) ≤ v967360 k P π n ⊔ k ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ v967360 k P π (n + 1), f₀ ∉ v967360 k P π n
  swap
  · push Not at h
    exact ⟨0, fun g hg => Submodule.mem_sup_left (h g hg)⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h
  refine ⟨f₀, fun g hg => ?_⟩
  have w452736 : π ≠ 0 := hπ.1
  rw [w390097 hP.1] at hf₀ hf₀' hg
  have hn : f₀ * π ^ n ∉ P := fun h => hf₀' ⟨hf₀.1, h⟩
  set u := f₀ * π ^ (n + 1) with hu
  have hvu : P.valuation u = 1 := by
    rcases lt_or_eq_of_le ((P.valuation_le_one_iff _).mpr hf₀.2) with hlt | heq
    · exfalso
      apply hn
      have := w198230 hπ hlt
      convert this using 1
      rw [hu]
      field_simp
      ring
    · exact heq
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact zero_ne_one hvu
  have w029106 : f₀ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu, h0, zero_mul]
  have hy : g * π ^ (n + 1) * u⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_mul, map_inv₀, hvu, inv_one, mul_one,
      P.valuation_le_one_iff]
    exact hg.2
  obtain ⟨c, hc⟩ := hP.2 _ hy
  have hmem : g - c • f₀ ∈ v967360 k P π n := by
    rw [w390097 hP.1]
    refine ⟨fun O hO w483739 => ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact O.sub_mem (hg.1 O hO w483739) (O.mul_mem _ _ (hO c) (hf₀.1 O hO w483739))
    · have e1 : (g - c • f₀) * π ^ (n + 1) =
          (g * π ^ (n + 1) * u⁻¹ - algebraMap k L c) * u := by
        rw [Algebra.smul_def]
        field_simp
        ring
      have hlt : P.valuation ((g - c • f₀) * π ^ (n + 1)) < 1 := by
        rw [e1, map_mul, hvu, mul_one]
        exact hc
      have := w198230 hπ hlt
      convert this using 1
      field_simp
      ring
  have : g = (g - c • f₀) + c • f₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f₀))
theorem w812931 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : w369767 P π) :
    finrank k (v967360 k P π 0) ≤ 1 ∧ ∀ n : ℕ, FiniteDimensional k (v967360 k P π n) ∧
      finrank k (v967360 k P π (n + 1)) ≤ finrank k (v967360 k P π n) + 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional k (v967360 k P π n) := by
    intro n
    induction n with
    | zero => exact Submodule.finiteDimensional_of_le (w153949 hC P π)
    | succ n ih =>
      obtain ⟨f₀, hf₀⟩ := w342914 P hP π hπ n
      have := Submodule.finiteDimensional_sup (v967360 k P π n) (k ∙ f₀)
      exact Submodule.finiteDimensional_of_le hf₀
  refine ⟨?_, fun n => ⟨hfin n, ?_⟩⟩
  · calc finrank k (v967360 k P π 0) ≤ finrank k (k ∙ (1 : L)) :=
          Submodule.finrank_mono (w153949 hC P π)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({(1 : L)} : Set L)
          simpa using this
  · obtain ⟨f₀, hf₀⟩ := w342914 P hP π hπ n
    have := hfin n
    have := Submodule.finiteDimensional_sup (v967360 k P π n) (k ∙ f₀)
    calc finrank k (v967360 k P π (n + 1)) ≤ finrank k ↥(v967360 k P π n ⊔ k ∙ f₀) :=
          Submodule.finrank_mono hf₀
      _ ≤ finrank k (v967360 k P π n) + finrank k (k ∙ f₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank k (v967360 k P π n) + 1 := by
          have := finrank_span_le_card (R := k) ({f₀} : Set L)
          simp at this
          omega
theorem w806787 {L : Type} [Field L] (P : ValuationSubring L) (π : L)
    (hπ : w369767 P π) : π⁻¹ ∉ P := by
  intro h
  have h1 : P.valuation π⁻¹ ≤ 1 := (P.valuation_le_one_iff _).mpr h
  have h2 : P.valuation π * P.valuation π⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one]
  have h3 : P.valuation π * P.valuation π⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
  exact (ne_of_lt h3) h2
theorem w314010 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) (π : L) (w635700 : π ∈ P)
    (hπi : π⁻¹ ∉ P) : ∀ (m : ℕ) (b : ℕ → k),
      (∑ i ∈ Finset.range m, algebraMap k L (b i) * π ^ i) * (π ^ m)⁻¹ ∈ P →
        ∀ i < m, b i = 0 := by
  have w452736 : π ≠ 0 := by
    rintro rfl
    exact hπi (by simp)
  intro m
  induction m with
  | zero => intro b _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro b hb
    rw [Finset.sum_range_succ'] at hb
    have hY : ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ (i + 1) =
        π * ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hY] at hb
    set Y := ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i with w850221
    set X := (π * Y + algebraMap k L (b 0) * π ^ 0) * (π ^ (m + 1))⁻¹ with w836095
    have w498202 : Y ∈ P :=
      P.sum_mem fun i _ => P.mul_mem _ _ (hk _) (P.pow_mem w635700 i)
    have hXe : algebraMap k L (b 0) = π * (X * π ^ m - Y) := by
      rw [w836095]
      field_simp
      ring
    have w055743 : b 0 = 0 := by
      by_contra h0
      apply hπi
      have hc : algebraMap k L (b 0) ≠ 0 := (map_ne_zero (algebraMap k L)).mpr h0
      have w512847 : X * π ^ m - Y ≠ 0 := by
        intro w512847
        rw [w512847, mul_zero] at hXe
        exact hc hXe
      have e : π⁻¹ = algebraMap k L (b 0)⁻¹ * (X * π ^ m - Y) := by
        rw [map_inv₀, hXe, mul_inv, mul_assoc, inv_mul_cancel₀ w512847, mul_one]
      rw [e]
      exact P.mul_mem _ _ (hk _) (P.sub_mem (P.mul_mem _ _ hb (P.pow_mem w635700 m)) w498202)
    have hb' : Y * (π ^ m)⁻¹ ∈ P := by
      have e : Y * (π ^ m)⁻¹ = X := by
        rw [w836095, w055743, map_zero, zero_mul, add_zero, pow_succ]
        field_simp
      rw [e]
      exact hb
    intro i hi
    cases i with
    | zero => exact w055743
    | succ i => exact ih (fun j => b (j + 1)) hb' i (by omega)
theorem w069054 {k L : Type} [Field k] [Field L] [Algebra k L] (π : L) (m : ℕ) :
    ∃ V : Submodule k L, ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O :=
  ⟨{ carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O}
   , add_mem' := by
       intro a b ha hb O hO
       simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
     zero_mem' := by
       intro O _
       simp
     smul_mem' := by
       intro c f hf O hO
       simp only [Algebra.smul_def, mul_assoc]
       exact O.mul_mem _ _ (hO c) (hf O hO) }, fun _ => Iff.rfl⟩
theorem w525379 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : w369767 P π) (w592256 : Transcendental k π) (n : ℕ) (V : Submodule k L)
    (hV : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ n) ∈ O)
    (hfin : FiniteDimensional k V) :
    finrank k V + n ≤ finrank k (v967360 k P π n) + n * finrank k⟮π⟯ L := by
  have := hfin
  have w635700 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := w806787 P π hπ
  have w092814 : ∀ f : L, (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      f ∈ O) → f ∈ integralClosure (Algebra.adjoin k {π}) L :=
    fun f h => (w545947 π f).mp h
  have w808628 : ∀ f ∈ integralClosure (Algebra.adjoin k {π}) L, ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf => (w545947 π f).mpr hf
  have w833823 : v967360 k P π n ≤ V := by
    intro f hf
    rw [hV]
    intro O hO
    have h1 : f * (if O = P then π ^ n else 1) ∈ O := hf O hO
    by_cases w483739 : O = P
    · rw [if_pos w483739] at h1
      rwa [if_neg (w483739 ▸ hπi)]
    · rw [if_neg w483739, mul_one] at h1
      split_ifs with h
      · rwa [mul_one]
      · exact O.mul_mem _ _ h1 (O.pow_mem ((O.mem_or_inv_mem π).resolve_right h) n)
  have : FiniteDimensional k (v967360 k P π n) := Submodule.finiteDimensional_of_le w833823
  set W : Submodule k V := (v967360 k P π n).comap V.subtype with w591657
  have h1 : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    Submodule.finrank_quotient_add_finrank W
  have h2 : finrank k W = finrank k (v967360 k P π n) :=
    (Submodule.comapSubtypeEquivOfLe w833823).finrank_eq
  set r := finrank k (V ⧸ W) with hr
  let w810407 := Module.finBasis k (V ⧸ W)
  choose v w573381 using fun j => Submodule.Quotient.mk_surjective W (w810407 j)
  have w647452 : ∀ a : Fin r → k, (∑ j, a j • (v j : L)) ∈ v967360 k P π n → a = 0 := by
    intro a ha
    have hmem : (∑ j, a j • v j) ∈ W := by
      rw [w591657, Submodule.mem_comap]
      simpa using ha
    have h0 : W.mkQ (∑ j, a j • v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [map_sum] at h0
    simp only [map_smul, Submodule.mkQ_apply, w573381] at h0
    funext j
    exact Fintype.linearIndependent_iff.mp w810407.linearIndependent a h0 j
  obtain ⟨u, w625383, hu1, w204069⟩ := w177360 hC P hP π hπ n
  let s : Fin (r + n) → L := Fin.append (fun j : Fin r => π ^ n * (v j : L))
    (fun i : Fin n => π ^ (i : ℕ) * u)
  have hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {π}) L := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [s, Fin.append_left]
      apply w092814
      intro O hO w997113
      have := (hV _).mp (v j).2 O hO
      split_ifs at this with h
      · exact O.mul_mem _ _ (O.pow_mem w997113 n) (by simpa using this)
      · rwa [mul_comm]
    | right i =>
      simp only [s, Fin.append_right]
      apply w092814
      intro O hO w997113
      exact O.mul_mem _ _ (O.pow_mem w997113 _) (w808628 u w625383 O hO w997113)
  have hind : ∀ c : Fin (r + n) → k, (∑ i, c i • s i) * (π ^ n)⁻¹ ∈
      integralClosure (Algebra.adjoin k {π}) L → c = 0 := by
    intro c hc
    set w : L := ∑ j, c (Fin.castAdd n j) • (v j : L) with hw
    let w128421 : ℕ → k := fun i => if h : i < n then c (Fin.natAdd r ⟨i, h⟩) else 0
    set B : L := ∑ i ∈ Finset.range n, algebraMap k L (w128421 i) * π ^ i with hB
    have hsum : ∑ i, c i • s i = π ^ n * w + B * u := by
      rw [Fin.sum_univ_add]
      simp only [s, Fin.append_left, Fin.append_right]
      congr 1
      · rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · rw [hB, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w128421, i.isLt, dif_pos, Fin.eta, Algebra.smul_def]
        ring
    rw [hsum] at hc
    set T := (π ^ n * w + B * u) * (π ^ n)⁻¹ with hT
    have w382930 := w808628 T hc
    have w868228 : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → B ∈ O :=
      fun O hO w997113 => O.sum_mem fun i _ => O.mul_mem _ _ (hO _) (O.pow_mem w997113 i)
    have hwV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (v j).2
    have w188908 : w ∈ v967360 k P π n := by
      intro O hO
      by_cases w483739 : O = P
      · rw [if_pos w483739]
        have w997113 : π ∈ O := w483739 ▸ w635700
        have e : w * π ^ n = T * π ^ n - B * u := by
          rw [hT]
          field_simp [hπ.1]
          ring
        rw [e]
        exact O.sub_mem (O.mul_mem _ _ (w382930 O hO w997113) (O.pow_mem w997113 n))
          (O.mul_mem _ _ (w868228 O hO w997113) (w808628 u w625383 O hO w997113))
      · rw [if_neg w483739, mul_one]
        by_cases h : π⁻¹ ∈ O
        · have := (hV w).mp hwV O hO
          rwa [if_pos h, mul_one] at this
        · have w997113 : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
          have e : w = T - B * (u * (π ^ n)⁻¹) := by
            rw [hT]
            field_simp [hπ.1]
            ring
          rw [e]
          exact O.sub_mem (w382930 O hO w997113) (O.mul_mem _ _ (w868228 O hO w997113) (w204069 O hO w483739 w997113))
    have ha : (fun j => c (Fin.castAdd n j)) = 0 := w647452 _ w188908
    have hca : ∀ j, c (Fin.castAdd n j) = 0 := fun j => congrFun ha j
    have hw0 : w = 0 := by
      rw [hw]
      simp [hca]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hui : u⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, hu1, inv_one]
    have w638418 : B * (π ^ n)⁻¹ ∈ P := by
      have e : B * (π ^ n)⁻¹ = T * u⁻¹ := by
        rw [hT, hw0, mul_zero, zero_add, mul_right_comm, mul_inv_cancel_right₀ hu0]
      rw [e]
      exact P.mul_mem _ _ (w382930 P hP.1 w635700) hui
    have w917417 := w314010 P hP.1 π w635700 hπi n w128421 w638418
    funext i
    induction i using Fin.addCases with
    | left j => exact hca j
    | right i =>
      have := w917417 i i.isLt
      simp only [w128421, dif_pos i.isLt, Fin.eta] at this
      exact this
  have hE := w662901 hC π w592256 n (r + n) s hs hind
  generalize n * finrank k⟮π⟯ L = D at hE ⊢
  omega
theorem w380675 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : CastPosDefCondition) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : w369767 P π) (n : ℕ) : n + 1 ≤ finrank k (v967360 k P π n) + functionFieldGenus k L := by
  have w635700 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := w806787 P π hπ
  have w592256 : Transcendental k π := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 π halg
    apply hπi
    rw [← hc, ← map_inv₀]
    exact hP.1 _
  have w046262 : Transcendental k π⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 _ halg
    exact hπi (hc ▸ hP.1 c)
  have hadj : k⟮π⁻¹⟯ = k⟮π⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k π)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k π⁻¹)
  have : FiniteDimensional k⟮π⟯ L := w741593 hC π w592256
  have hd : 0 < finrank k⟮π⟯ L := Module.finrank_pos
  obtain ⟨n₀, hn₀⟩ := hR k L hC π⁻¹ w046262
  have key : ∀ m, n₀ ≤ m → m + 1 ≤ finrank k (v967360 k P π m) + functionFieldGenus k L := by
    intro m hm
    obtain ⟨V, hV⟩ := w069054 (k := k) π m
    have hiff : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ m ∈ O) := by
      intro f
      rw [hV]
      refine forall_congr' fun O => forall_congr' fun _ => ?_
      by_cases h : π⁻¹ ∈ O
      · simp [h]
      · have w997113 : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
        have e : f / π⁻¹ ^ m = f * π ^ m := by rw [inv_pow, div_inv_eq_mul]
        rw [if_neg h, e]
        constructor
        · exact fun hf => Or.inr ⟨h, hf⟩
        · rintro (hf | ⟨_, hf⟩)
          · exact O.mul_mem _ _ hf (O.pow_mem w997113 m)
          · exact hf
    have w907243 := hn₀ m hm V hiff
    rw [hadj] at w907243
    have w424745 : m ≤ m * finrank k⟮π⟯ L := Nat.le_mul_of_pos_right m hd
    by_cases hfin : FiniteDimensional k V
    · have hc := w525379 hC P hP π hπ w592256 m V hV hfin
      generalize m * finrank k⟮π⟯ L = D at w907243 hc w424745
      omega
    · rw [Module.finrank_of_not_finite hfin] at w907243
      generalize m * finrank k⟮π⟯ L = D at w907243 w424745
      omega
  obtain ⟨_, hG⟩ := w812931 hC P hP π hπ
  have w127870 : ∀ j, finrank k (v967360 k P π (n + j)) ≤ finrank k (v967360 k P π n) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hG (n + j)).2
      show finrank k (v967360 k P π (n + j + 1)) ≤ finrank k (v967360 k P π n) + (j + 1)
      omega
  have h1 := key (n + n₀) (by omega)
  have h2 := w127870 n₀
  omega
theorem w894344 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : w369767 P π) (n : ℕ) (f : L)
    (hf : f ∈ v967360 k P π (n + 1)) (hf' : f ∉ v967360 k P π n) :
    P.valuation (f * π ^ (n + 1)) = 1 ∧ f ∉ P ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
    intro O w970075 w713276
    have h := hf O w970075
    rwa [if_neg w713276, mul_one] at h
  have w773064 : f * π ^ n ∉ P := by
    intro h
    apply hf'
    intro O w970075
    by_cases w483739 : O = P
    · subst O
      rwa [if_pos rfl]
    · rw [if_neg w483739, mul_one]
      exact hO O w970075 w483739
  have w195795 : f * π ^ (n + 1) ∈ P := by
    have h := hf P hP.1
    rwa [if_pos rfl] at h
  have w635700 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfP : f ∉ P := fun h => w773064 (P.mul_mem _ _ h (P.pow_mem w635700 n))
  have w029106 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  refine ⟨?_, hfP, hO⟩
  obtain ⟨N, hN⟩ := hπ.2.2 f w029106
  have w528902 : 0 < P.valuation π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hπ.1
  have w591162 : P.valuation π < 1 := hπ.2.1
  have w573381 : P.valuation f * P.valuation π ^ N = 1 := by
    rw [← map_zpow₀, ← map_mul]
    exact hN
  have hvf : P.valuation f = P.valuation π ^ (-N) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left w573381
  have h1 : ¬ (P.valuation π ^ (-N + (n : ℤ)) ≤ 1) := by
    rw [zpow_add₀ w528902.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact w773064
  have h2 : P.valuation π ^ (-N + ((n + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_add₀ w528902.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact w195795
  rw [zpow_le_one_iff_right_of_lt_one₀ w528902 w591162] at h1 h2
  have hN1 : N = ((n + 1 : ℕ) : ℤ) := by push_cast at h2 ⊢; omega
  rw [map_mul, map_pow, hvf, ← zpow_natCast, ← zpow_add₀ w528902.ne', hN1, neg_add_cancel, zpow_zero]
theorem w500780 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L) (hπ : w369767 P π) (n : ℕ) (f : L)
    (hf : f ∈ v967360 k P π (n + 1)) (hf' : f ∉ v967360 k P π n) (m : ℕ) (g : L) :
    g ∈ v967360 k P π (m * (n + 1)) ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      g ∈ O ∨ (f ∉ O ∧ g / f ^ m ∈ O) := by
  obtain ⟨hu, hfP, hO⟩ := w894344 P hP π hπ n f hf hf'
  have w635700 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have w029106 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  have key : g / f ^ m ∈ P ↔ g * π ^ (m * (n + 1)) ∈ P := by
    rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff]
    have e : g * π ^ (m * (n + 1)) = g / f ^ m * (f * π ^ (n + 1)) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ w029106)]
    rw [e, map_mul, map_pow, hu, one_pow, mul_one]
  constructor
  · intro hg O w970075
    by_cases w483739 : O = P
    · subst O
      have h := hg P w970075
      rw [if_pos rfl] at h
      exact Or.inr ⟨hfP, key.2 h⟩
    · have h := hg O w970075
      rw [if_neg w483739, mul_one] at h
      exact Or.inl h
  · intro hg O w970075
    by_cases w483739 : O = P
    · subst O
      rw [if_pos rfl]
      rcases hg P w970075 with h | ⟨_, h⟩
      · exact P.mul_mem _ _ h (P.pow_mem w635700 _)
      · exact key.1 h
    · rw [if_neg w483739, mul_one]
      rcases hg O w970075 with h | ⟨h1, _⟩
      · exact h
      · exact absurd (hO O w970075 w483739) h1
theorem w597867 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : CastPosDefCondition) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ pointsImpl k L) (π : L)
    (hπ : w369767 P π) (n : ℕ) (f : L) (hf : f ∈ v967360 k P π (n + 1)) (hf' : f ∉ v967360 k P π n) :
    finrank k⟮f⟯ L = n + 1 := by
  obtain ⟨hu, hfP, hO⟩ := w894344 P hP π hπ n f hf hf'
  have hT : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 f halg
    exact hfP (hc ▸ hP.1 c)
  obtain ⟨m₀, hm₀⟩ := hR k L hC f hT
  obtain ⟨h0, w424931⟩ := w812931 hC P hP π hπ
  have w974735 : ∀ N : ℕ, finrank k (v967360 k P π N) ≤ N + 1 := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih => have := (w424931 N).2; omega
  have w907243 := hm₀ (max m₀ (functionFieldGenus k L + 1)) (le_max_left _ _)
    (v967360 k P π (max m₀ (functionFieldGenus k L + 1) * (n + 1)))
    (fun g => w500780 P hP π hπ n f hf hf' _ g)
  have w800715 := w380675 hR hC P hP π hπ (max m₀ (functionFieldGenus k L + 1) * (n + 1))
  have w821551 := w974735 (max m₀ (functionFieldGenus k L + 1) * (n + 1))
  have w575453 : functionFieldGenus k L + 1 ≤ max m₀ (functionFieldGenus k L + 1) := le_max_right _ _
  generalize max m₀ (functionFieldGenus k L + 1) = m at w907243 w800715 w821551 w575453
  generalize finrank k⟮f⟯ L = d at w907243 ⊢
  generalize functionFieldGenus k L = g at w907243 w800715 w821551 w575453
  generalize finrank k (v967360 k P π (m * (n + 1))) = r at w907243 w800715 w821551
  have hm : 0 < m := by omega
  have ha : m * (n + 1) ≤ m * d := by linarith
  have hb : m * d < m * (n + 1 + 1) := by nlinarith
  have w110546 : n + 1 ≤ d := Nat.le_of_mul_le_mul_left ha hm
  have w469865 : d < n + 1 + 1 := Nat.lt_of_mul_lt_mul_left hb
  omega
theorem w578873 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {n : ℕ} {f : L} :
    f ∈ v967360 k P π n ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O := Iff.rfl
theorem w727333 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} : (1 : L) ∈ v967360 k P π 0 := by
  rw [w578873]
  intro O _
  split_ifs <;> simp [O.one_mem]
theorem w662951 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {m n : ℕ} {f g : L} (hf : f ∈ v967360 k P π m)
    (hg : g ∈ v967360 k P π n) : f * g ∈ v967360 k P π (m + n) := by
  rw [w578873] at hf hg ⊢
  intro O hO
  have h1 := O.mul_mem _ _ (hf O hO) (hg O hO)
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    convert h1 using 1
    ring
  · simp only [h, ite_false, mul_one] at h1 ⊢
    exact h1
theorem w728314 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : π ∈ P) {m n : ℕ} (hmn : m ≤ n) {f : L}
    (hf : f ∈ v967360 k P π m) : f ∈ v967360 k P π n := by
  rw [w578873] at hf ⊢
  intro O hO
  have h1 := hf O hO
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    have h2 := mul_mem h1 (pow_mem hπ (n - m))
    convert h2 using 1
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  · simpa only [h, ite_false] using h1
theorem w441675 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : w369767 P π) {m : ℕ} {f : L}
    (hf : f ∈ v967360 k P π (m + 1)) (hf' : f ∉ v967360 k P π m) :
    (∀ c : k, algebraMap k L c ∈ P) ∧ P.valuation (f * π ^ (m + 1)) = 1 := by
  obtain ⟨w452736, w237831, hU⟩ := hπ
  rw [w578873] at hf hf'
  push Not at hf'
  obtain ⟨O, hO, w439759⟩ := hf'
  have w483739 : O = P := by
    by_contra h
    have h1 := hf O hO
    simp only [h, ite_false] at h1 w439759
    exact w439759 h1
  subst w483739
  refine ⟨hO, ?_⟩
  have w248210 := hf O hO
  simp only [ite_true] at w248210 w439759
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at w439759
  obtain ⟨e, he⟩ := hU f w029106
  rcases lt_or_ge e ((m : ℤ) + 1) with hlt | w112245
  · exfalso
    apply w439759
    rw [← O.valuation_le_one_iff]
    have h1 : f * π ^ m = f * π ^ e * π ^ ((m : ℤ) - e).toNat := by
      rw [mul_assoc, ← zpow_natCast π ((m : ℤ) - e).toNat, ← zpow_add₀ w452736,
        ← zpow_natCast π m]
      congr 2
      omega
    rw [h1, Valuation.map_mul, he, one_mul, map_pow]
    exact pow_le_one' w237831.le _
  · rcases eq_or_lt_of_le w112245 with heq | hgt
    · have h1 : π ^ e = π ^ (m + 1) := by
        rw [← heq, ← zpow_natCast]
        push_cast
        rfl
      rw [h1] at he
      exact he
    · exfalso
      have h1 : f * π ^ e = f * π ^ (m + 1) * π ^ (e - ((m : ℤ) + 1)).toNat := by
        rw [mul_assoc, ← zpow_natCast π (e - ((m : ℤ) + 1)).toNat, ← zpow_natCast π (m + 1),
          ← zpow_add₀ w452736]
        congr 2
        omega
      rw [h1, Valuation.map_mul] at he
      have h2 : O.valuation (f * π ^ (m + 1)) ≤ 1 := (O.valuation_le_one_iff _).2 w248210
      have h3 : O.valuation (π ^ (e - ((m : ℤ) + 1)).toNat) < 1 := by
        rw [map_pow]
        exact pow_lt_one' w237831 (by omega)
      have h4 := mul_lt_one_of_lt_of_le h3 h2
      rw [mul_comm, he] at h4
      exact lt_irrefl _ h4
theorem w608356 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hk : ∀ c : k, algebraMap k L c ∈ P)
    (w237831 : P.valuation π < 1) {a : k} {t r : L} (ht : P.valuation t = 1) (hr : r ∈ P)
    (h : algebraMap k L a * t + π * r = 0) : a = 0 := by
  by_contra ha
  have hA : P.valuation (algebraMap k L a) = 1 := by
    have hu : IsUnit (⟨algebraMap k L a, hk a⟩ : P) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L a⁻¹, hk a⁻¹⟩, ?_⟩
      ext
      simp [ha]
    exact (P.valuation_eq_one_iff _).1 hu
  have h1 : P.valuation (algebraMap k L a * t) = 1 := by
    rw [Valuation.map_mul, hA, ht, one_mul]
  have h2 : P.valuation (π * r) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 hr)) w237831
  have h3 := Valuation.map_add_eq_of_lt_left _ (h2.trans_eq h1.symm)
  rw [h, map_zero, h1] at h3
  exact zero_ne_one h3
theorem w105159 {k L : Type} [Field k] [Field L] [Algebra k L] {P : ValuationSubring L}
    (hP : P ∈ pointsImpl k L) {π : L} (hπ : w369767 P π) (w689020 : FiniteDimensional k (v967360 k P π 6))
    (w911673 : finrank k (v967360 k P π 6) ≤ 6) (x y : L) (hx : x ∈ v967360 k P π 2) (hx' : x ∉ v967360 k P π 1)
    (hy : y ∈ v967360 k P π 3) (hy' : y ∉ v967360 k P π 2) :
    ∃ a0 a1 a2 a3 w560602 w142267 : k, a0 ≠ 0 ∧
      y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
        algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L w560602 * x +
          algebraMap k L w142267 := by
  obtain ⟨hk, hu⟩ := w441675 hπ (m := 1) hx hx'
  obtain ⟨-, hw⟩ := w441675 hπ (m := 2) hy hy'
  replace hu : P.valuation (x * π ^ 2) = 1 := hu
  replace hw : P.valuation (y * π ^ 3) = 1 := hw
  obtain ⟨w452736, w237831, -⟩ := hπ
  have w635700 : π ∈ P := (P.valuation_le_one_iff _).1 w237831.le
  have w399601 : ∀ {n : ℕ} {f : L}, n ≤ 6 → f ∈ v967360 k P π n → f ∈ v967360 k P π 6 :=
    fun h hf => w728314 w635700 h hf
  let e : Fin 7 → v967360 k P π 6 := ![⟨1, w399601 (by norm_num) w727333⟩,
    ⟨x, w399601 (by norm_num) hx⟩, ⟨y, w399601 (by norm_num) hy⟩,
    ⟨x * x, w399601 (by norm_num) (w662951 hx hx)⟩,
    ⟨x * y, w399601 (by norm_num) (w662951 hx hy)⟩,
    ⟨x * x * x, w399601 (by norm_num) (w662951 (w662951 hx hx) hx)⟩,
    ⟨y * y, w399601 (by norm_num) (w662951 hy hy)⟩]
  have hnot : ¬ LinearIndependent k e := fun hli => by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have w977443 := congrArg Subtype.val hg
  simp only [Fin.sum_univ_seven, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, e,
    Matrix.cons_val, Algebra.smul_def] at w977443
  set A := algebraMap k L with w948971
  have R : A (g 0) + A (g 1) * x + A (g 2) * y + A (g 3) * (x * x) + A (g 4) * (x * y) +
      A (g 5) * (x * x * x) + A (g 6) * (y * y) = 0 := by
    linear_combination w977443
  have w734126 : x * π ^ 2 ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have hwP : y * π ^ 3 ∈ P := (P.valuation_le_one_iff _).1 hw.le
  set w773159 := A (g 1) * (x * π ^ 2) + π * (π * A (g 0)) with w807921
  set w080042 := A (g 2) * (y * π ^ 3) + π * w773159 with w347094
  set r2 := A (g 3) * (x * π ^ 2) ^ 2 + π * w080042 with w367731
  set r1 := A (g 4) * ((x * π ^ 2) * (y * π ^ 3)) + π * r2 with hr1
  have w258653 : w773159 ∈ P := add_mem (mul_mem (hk _) w734126) (mul_mem w635700 (mul_mem w635700 (hk _)))
  have w894543 : w080042 ∈ P := add_mem (mul_mem (hk _) hwP) (mul_mem w635700 w258653)
  have w066881 : r2 ∈ P := add_mem (mul_mem (hk _) (pow_mem w734126 2)) (mul_mem w635700 w894543)
  have m1 : r1 ∈ P := add_mem (mul_mem (hk _) (mul_mem w734126 hwP)) (mul_mem w635700 w066881)
  have E : A (g 5) * (x * π ^ 2) ^ 3 + A (g 6) * (y * π ^ 3) ^ 2 + π * r1 = 0 := by
    rw [hr1, w367731, w347094, w807921]
    linear_combination π ^ 6 * R
  have hu3 : P.valuation ((x * π ^ 2) ^ 3) = 1 := by rw [map_pow, hu, one_pow]
  have w503105 : P.valuation ((y * π ^ 3) ^ 2) = 1 := by rw [map_pow, hw, one_pow]
  have hu2 : P.valuation ((x * π ^ 2) ^ 2) = 1 := by rw [map_pow, hu, one_pow]
  have huw : P.valuation ((x * π ^ 2) * (y * π ^ 3)) = 1 := by
    rw [Valuation.map_mul, hu, hw, one_mul]
  have w651705 : ∀ s : L, π * s = 0 → s = 0 := fun s hs =>
    (mul_eq_zero.1 hs).resolve_left w452736
  have w022138 : g 5 ≠ 0 ∧ g 6 ≠ 0 := by
    by_contra hcon
    have both : g 5 = 0 ∧ g 6 = 0 := by
      rcases not_and_or.1 hcon with h5 | w458281
      · have w095809 : g 5 = 0 := not_not.1 h5
        refine ⟨w095809, w608356 hk w237831 w503105 m1 ?_⟩
        rw [w095809, map_zero] at E
        linear_combination E
      · have w360414 : g 6 = 0 := not_not.1 w458281
        refine ⟨w608356 hk w237831 hu3 m1 ?_, w360414⟩
        rw [w360414, map_zero] at E
        linear_combination E
    rw [both.1, both.2, map_zero] at E
    have e1 : r1 = 0 := w651705 _ (by linear_combination E)
    have w905775 : g 4 = 0 := w608356 hk w237831 huw w066881 (by rw [← hr1]; exact e1)
    have e2 : r2 = 0 := w651705 _ (by rw [hr1, w905775, map_zero] at e1; linear_combination e1)
    have w915672 : g 3 = 0 := w608356 hk w237831 hu2 w894543 (by rw [← w367731]; exact e2)
    have w694113 : w080042 = 0 := w651705 _ (by rw [w367731, w915672, map_zero] at e2; linear_combination e2)
    have c2 : g 2 = 0 := w608356 hk w237831 hw w258653 (by rw [← w347094]; exact w694113)
    have w033666 : w773159 = 0 := w651705 _ (by rw [w347094, c2, map_zero] at w694113; linear_combination w694113)
    have c1 : g 1 = 0 := w608356 hk w237831 hu (mul_mem w635700 (hk _))
      (by rw [← w807921]; exact w033666)
    have w574061 : A (g 0) = 0 := by
      rw [w807921, c1, map_zero] at w033666
      exact w651705 _ (w651705 _ (by linear_combination w033666))
    have c0 : g 0 = 0 := (map_eq_zero_iff A (algebraMap k L).injective).1 w574061
    have w264725 : ∀ j : Fin 7, g j = 0 := by
      intro j
      fin_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact w915672
      · exact w905775
      · exact both.1
      · exact both.2
    exact hi (w264725 i)
  obtain ⟨h5, w223888⟩ := w022138
  have hd : A (g 6) * (A (g 6))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero A).2 w223888)
  refine ⟨-(g 5) / g 6, g 4 / g 6, -(g 3) / g 6, g 2 / g 6, -(g 1) / g 6, -(g 0) / g 6,
    div_ne_zero (neg_ne_zero.2 h5) w223888, ?_⟩
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  linear_combination (A (g 6))⁻¹ * R - y ^ 2 * hd
theorem w068919 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (z : L) (hz : finrank k⟮z⟯ L ≠ 0) : Transcendental k z := by
  intro halg
  obtain ⟨⟨t, ht, _⟩, hconst⟩ := hC
  obtain ⟨c, hc⟩ := hconst z halg
  have hbot : k⟮z⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.finrank_bot'] at hz
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)
theorem w285253 {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L)
    (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3) : k⟮x, y⟯ = ⊤ := by
  have h2 : finrank k⟮x, y⟯ L ∣ 2 := hx ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_left k x y))
  have h3 : finrank k⟮x, y⟯ L ∣ 3 := hy ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_right k x y))
  have h1 : finrank k⟮x, y⟯ L = 1 := by
    have := Nat.dvd_gcd h2 h3
    simpa using this
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
theorem w343823 {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (x y : L) (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3)
    (a0 a1 a2 a3 w560602 w142267 : k) (ha0 : a0 ≠ 0)
    (hrel : y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
      algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L w560602 * x +
        algebraMap k L w142267) :
    SquarefreeNatDegreeCondition k L := by
  have htop := w285253 x y hx hy
  have w254762 := w068919 hC x (by omega)
  obtain ⟨c1, rfl⟩ : ∃ c : k, a1 = 2 * c := ⟨a1 / 2, by field_simp⟩
  obtain ⟨w915672, rfl⟩ : ∃ c : k, a3 = 2 * c := ⟨a3 / 2, by field_simp⟩
  set η : L := y + algebraMap k L c1 * x + algebraMap k L w915672 with hη
  set f : k[X] := C a0 * X ^ 3 + C (a2 + c1 ^ 2) * X ^ 2 + C (w560602 + 2 * c1 * w915672) * X +
    C (w142267 + w915672 ^ 2) with hf
  have hfx : η ^ 2 = aeval x f := by
    simp only [hη, hf, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at hrel ⊢
    linear_combination hrel
  have w547617 : f.natDegree = 3 := Polynomial.natDegree_cubic ha0
  have w029106 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hsq : Squarefree f
  · refine Or.inr ⟨f, x, η, hsq, w547617, w254762, ?_, hfx, hx⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    have hxm : x ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_left k x η
    have w523214 : η ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_right k x η
    intro w hw
    rcases hw with rfl | hw
    · exact hxm
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L w915672 := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem w523214 (mul_mem (IntermediateField.algebraMap_mem _ _) hxm))
        (IntermediateField.algebraMap_mem _ _)
  · left
    simp only [Squarefree, not_forall] at hsq
    obtain ⟨q, ⟨r, hr⟩, w396826⟩ := hsq
    have w190203 : q ≠ 0 := by rintro rfl; simp at hr; exact w029106 hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact w029106 hr
    have w795580 : f.natDegree = q.natDegree + q.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (mul_ne_zero w190203 w190203) hr0,
        Polynomial.natDegree_mul w190203 w190203]
    have w094685 : q.natDegree ≠ 0 := by
      intro h0
      apply w396826
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply w190203
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hr1 : r.natDegree = 1 := by omega
    have w863331 := Polynomial.eq_X_add_C_of_natDegree_le_one hr1.le
    have he : r.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hr0
      rwa [Polynomial.leadingCoeff, hr1] at this
    have w255491 : aeval x q ≠ 0 := fun h => w254762 ⟨q, w190203, h⟩
    set u : L := η / aeval x q with hu
    have hu2 : u ^ 2 = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
      have h1 : η ^ 2 = aeval x q ^ 2 * aeval x r := by
        rw [hfx, hr, map_mul, map_mul]; ring
      have h2 : aeval x r = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
        conv_lhs => rw [w863331]
        simp
      rw [hu, div_pow, h1, ← h2]
      field_simp
    have hxu : x ∈ k⟮u⟯ := by
      have : x = algebraMap k L (r.coeff 1)⁻¹ * (u ^ 2 - algebraMap k L (r.coeff 0)) := by
        have w681963 : algebraMap k L (r.coeff 1) ≠ 0 := (map_ne_zero _).mpr he
        rw [hu2, add_sub_cancel_right, map_inv₀, ← mul_assoc, inv_mul_cancel₀ w681963, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k u) 2)
          (IntermediateField.algebraMap_mem _ _))
    have w487519 : aeval x q ∈ k⟮u⟯ := by
      exact Algebra.adjoin_le (S := (k⟮u⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxu)
        (Polynomial.aeval_mem_adjoin_singleton k x)
    have w052094 : η ∈ k⟮u⟯ := by
      have : η = u * aeval x q := by rw [hu]; field_simp
      rw [this]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self k u) w487519
    refine ⟨u, ?_⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact hxu
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L w915672 := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem w052094 (mul_mem (IntermediateField.algebraMap_mem _ _) hxu))
        (IntermediateField.algebraMap_mem _ _)
end w932223
theorem w932223 : TaylorExpansionCondition_3 := by
  intro hR _ k L _ _ _ _ hC hg w557215
  obtain ⟨P, hP⟩ := w557215
  obtain ⟨π, hπ⟩ := Arithmetic.PadicValuationGraphs.w932223.w516615 hC P hP
  obtain ⟨h0, w424931⟩ := Arithmetic.PadicValuationGraphs.w932223.w812931 hC P hP π hπ
  have w800715 := Arithmetic.PadicValuationGraphs.w932223.w380675 hR hC P hP π hπ
  have w795580 := Arithmetic.PadicValuationGraphs.w932223.w597867 hR hC P hP π hπ
  by_cases h1 : ∃ f ∈ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 1, f ∉ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 0
  · obtain ⟨f, hf, hf'⟩ := h1
    exact Or.inl ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (w795580 0 f hf hf')⟩
  · push Not at h1
    have fin := fun n => (w424931 n).1
    have f1 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 1) ≤ 1 :=
      (Submodule.finrank_mono (fun f hf => h1 f hf)).trans h0
    have f2 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 2) ≤ finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 1) + 1 := (w424931 1).2
    have w207706 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 3) ≤ finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 2) + 1 := (w424931 2).2
    have w816711 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 4) ≤ finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 3) + 1 := (w424931 3).2
    have w337210 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 5) ≤ finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 4) + 1 := (w424931 4).2
    have w182488 : finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 6) ≤ finrank k (Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 5) + 1 := (w424931 5).2
    have l2Impl := w800715 2
    have expLeNorm := w800715 3
    obtain ⟨x, hx2, hx1⟩ : ∃ x ∈ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 2, x ∉ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 1 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 1) (fun f hf => h f hf)
      omega
    obtain ⟨y, w722886, hy2⟩ : ∃ y ∈ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 3, y ∉ Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 2 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := Arithmetic.PadicValuationGraphs.w932223.v967360 k P π 2) (fun f hf => h f hf)
      omega
    obtain ⟨a0, a1, a2, a3, w560602, w142267, ha0, hrel⟩ :=
      Arithmetic.PadicValuationGraphs.w932223.w105159 hP hπ (fin 6) (by omega) x y hx2 hx1 w722886 hy2
    exact Arithmetic.PadicValuationGraphs.w932223.w343823 hC x y (w795580 1 x hx2 hx1) (w795580 2 y w722886 hy2)
      a0 a1 a2 a3 w560602 w142267 ha0 hrel
end Arithmetic.PadicValuationGraphs
end
end

/- P.M95401 · DirectionalValuations.Isomorphic2 -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField
namespace w228319
open Polynomial IntermediateField
variable {k L : Type} [Field k] [Field L] [Algebra k L]
def v831783 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)
theorem w367916 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    v831783 t ht htop RatFunc.X = t := by
  simp [v831783, RatFunc.algEquivOfTranscendental_X]
theorem w783761 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    v831783 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (v831783 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [w367916] using h
theorem w765690 {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩
def w003700 (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t
theorem w975794 (t : L) (q : k[X]) : (aeval (w003700 t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (w003700 t) q
  simpa [w003700] using h.symm
theorem w193148 {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (w003700 t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, w975794, isUnit_iff_ne_zero]
  exact w765690 ht (nonZeroDivisors.coe_ne_zero y)
def v034202 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (w193148 ht)).comp (v831783 t ht htop).symm.toAlgHom
theorem w092908 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (v034202 t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (w193148 ht)) =
      (v831783 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (w193148 ht) (algebraMap k[X] (RatFunc k) X)).fst =
      v831783 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, w783761]
    exact w975794 (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((v831783 t ht htop).symm x)) h
  simpa [v034202] using h2
theorem w495628 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    v034202 t ht htop t = w003700 t := by
  have h : (v831783 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, w783761, aeval_X]
  change IsLocalization.lift (w193148 ht) ((v831783 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _
def aevalEqPolynomial (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (v034202 t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, w092908, mul_comm])
theorem w970561 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : aevalEqPolynomial t ht htop t = t := by
  simp [aevalEqPolynomial, w495628, w003700]
end w228319
namespace w228319
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem w383039 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho
theorem w153852 {u : Valuation L Γ} (hu : PlaceImpl k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  w383039 (by simpa using hc) (hu.1 _) (hu.2 c)
theorem w543429 {u : Valuation L Γ} (hu : PlaceImpl k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (w153852 hu hc).le
theorem w553654 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)
theorem w150279 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _
theorem w367366 {u : Valuation L Γ} (hu : PlaceImpl k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := w543429 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, w153852 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          w150279 hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)
theorem w986434 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (w553654 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w553654 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w553654 hk hz s)) hlt
  simp at this
end w228319
namespace w228319
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]
theorem w489512 {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra w713276
  have h1 := natDegree_le_of_dvd h w713276
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact w713276 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)
theorem w283391 (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (w886603 : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt w886603 g
  have w055743 : aeval z b ≠ 0 := w765690 hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := w986434 hk hz hab hle
  have w350689 : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (w553654 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' w350689 (mul_le_mul' (w553654 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]
def w001460 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp
def v759745 : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w001460)
theorem w698362 : StrictMono v759745 := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩
theorem w172264 (y : WithZero (Multiplicative ℤ)) : logLeNatAbs (v759745 y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [logLeNatAbs, v759745]
  | coe n => simp [logLeNatAbs, v759745, w001460] <;> rfl
theorem w718779 {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, PlaceImpl k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (v831783 z hz htop).symm.toAlgHom.toRingHom).map ⟨v759745, w698362.monotone⟩
  have w107972 : ∀ q, u (aeval z q) = v759745 (v.intValuation q) := by
    intro q
    have h : (v831783 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, w783761]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] <;> rfl
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [w107972, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact w172264 _
  · by_cases hc : c = 0
    · simp [hc, primrecSucc]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [primrecSucc] <;> rfl
  · rw [w107972, ← map_one v759745]
    exact w698362.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [w107972, ← map_one v759745]
    apply w698362
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π
end w228319
namespace w228319
open Polynomial IntermediateField Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem w273055 {t : L} (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have w718680 : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp w718680
  exact hs (hc' ▸ isAlgebraic_algebraMap c')
theorem w604854 {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)
theorem v044035 (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      PairSpaceCondition D ∧ PlaceImpl k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := w273055 hc htop
  have w846707 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := w604854 ht htop
  set D := aevalEqPolynomial t ht htop with hD
  have w378312 : D t = t := w970561 t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, w378312, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, w523595, -⟩ := w718779 ht htop irreducible_X
  rw [aeval_X] at w523595
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have w055743 := w765690 ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, w378312] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [w055743] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right w846707
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra w713276
      exact w765690 ht w713276 h1
    have hda : derivative a = 0 := w489512
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := w489512
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := w543429 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := w283391 D hk ht htop h g hg
      rw [w378312] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := w283391 D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have w055743 := w765690 ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases w700477 : b.natDegree = 0
    · by_cases w437290 : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero w437290, eq_C_of_natDegree_eq_zero w700477]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := w718779 hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [w846707] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at w437290
        have hua := w367366 hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero w700477, h3, C_0])
        have w108786 : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero w700477, aeval_C]
          exact w153852 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, w108786, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut w437290))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => w700477 (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, w146873⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, w237831, hcop⟩ := w718779 ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right w146873)
      have w108786 : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := w146873
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) w237831
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) w108786
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := w543429 (k := k) hu0
    have h' := w283391 D hk ht htop w523595.le g hg
    rw [w378312] at h'
    exact lt_of_le_of_lt h' w523595
end w228319
theorem w228319 : CharZeroDerivationCondition_12 := by
  intro k L _ _ _ _ t hc htop
  exact Arithmetic.FourTermEighthPowers.w228319.v044035 k L t hc htop
end Arithmetic.FourTermEighthPowers
end
end

/- P.M21678 · DirectionalValuations.DirCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace w665436
def w192698 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (u: Fin 4 → F)
    (S: DualNumberInProof 2 K F D) (q0: F → F) (q: S.Dir → F → F): Prop :=
  Loc ∧ SubMatrixRelEqCases D u ∧ (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 ∧ (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) ∧
    SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u ∧ ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u ∧ ArithmeticLevelSevenCondition S.finsuppStrictBound u
def w114185 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F) (w: Valuation F Γ)
    (δ: F → F) (u: Fin 4 → F): Γ :=
  Finset.univ.sup fun k: Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)
def w882494 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (S: DualNumberInProof 2 K F D)
    (τ: F) (d: S.Dir): ℤ :=
  max (max 0 (primrecSucc (S.w d τ))) (max (primrecSucc (S.w d (τ+1))) (-primrecSucc (S.w d τ)))
def w224903 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F} (u: Fin 4 → F)
    (S: DualNumberInProof 2 K F D) (τ: F): Prop :=
  subringIdentity D (u 1 / u 3) ≠ 0 ∧
    S.finsuppStrictBound (subringIdentity D (u 2 / u 3) - τ^2*subringIdentity D (u 1 / u 3)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧
    S.finsuppStrictBound τ = 1 ∧ S.finsuppStrictBound (τ+1) = 1
theorem w639056 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (hO: ∀ i j, w (u i+u j) < Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u) (i: Fin 4) :
    w (u i) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u = w (u k) := hk
  have hle: w (u i) ≤ Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h
theorem w264243 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w (u ∘ σ) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h
theorem w682151 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio Arithmetic.LevelSeven.pp
  rw [w264243 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c: Fin 4 × Fin 4 => w (u c.1*u c.2*subringIdentity D (u c.1 / u c.2)^7) /
        Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u^2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c: Fin 4 × Fin 4 => w ((u ∘ σ) c.1*(u ∘ σ) c.2 *
        subringIdentity D ((u ∘ σ) c.1 / (u ∘ σ) c.2)^7) / Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u^2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h
theorem w129228 (a x: Γ) (ha: a ≠ 0): (a^4)^2*(x / a)^7 / a = x^7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]
theorem w617096 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D: Derivation K F F} {u: Fin 4 → F} {S: DualNumberInProof 2 K F D} {q0: F → F} {q: S.Dir → F → F}
    (hS: w192698 u S q0 q) :
    S.finsuppStrictBound (prodMemF D S.δ0 q0 u)^7 < max (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u)^2 := by
  obtain ⟨_, hu, _, _, _, w285542, hL15, hO⟩ := hS
  have hL5 := w639056 S.finsuppStrictBound u hO
  have hnot: ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i u) := fun i h =>
    hL15 ⟨i, lt_of_lt_of_eq h.1 (by exact w682151 D S.finsuppStrictBound u (Equiv.swap 1 i.succ))⟩
  have h1 := w285542 (Equiv.refl _) (prodMemF D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨hL5 0, rfl⟩⟩)
  have ha: Arithmetic.FourTermSeventhPowers.maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hL5 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have hL261: S.finsuppStrictBound (∏ i, u i) = Arithmetic.FourTermSeventhPowers.maxCoordinateValuation S.finsuppStrictBound u^4 := by
    rw [map_prod, Fin.prod_univ_four, hL5 0, hL5 1, hL5 2, hL5 3]
    simp only [pow_succ, pow_zero, one_mul]
  have hL215: isUnitIffEval S.finsuppStrictBound u (prodMemF D S.δ0 q0 u / u 0) = (S.finsuppStrictBound (prodMemF D S.δ0 q0 u)^7)^7 := by
    unfold isUnitIffEval
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, hL261, hL5 0,
      w129228 _ _ ha]
  have hR: dEqAdd D S.finsuppStrictBound S.δ0 u =
      (max (maxWronskianRatio D S.finsuppStrictBound u) (w114185 D S.finsuppStrictBound S.δ0 u)^2)^7 := by
    rw [dEqAdd, dif_neg hL15, ← pow_mul]
    rfl
  rw [hL215, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)
theorem w749567 {F: Type} [Field F] (w: Valuation F Γ) (M: Γ) (x y: F)
    (hx: w x^7 ≤ M) (hy: w y^7 ≤ M): w (x+y)^7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy
theorem w157056 {F: Type} [Field F] (w: Valuation F Γ) (M: Γ) (x y: F)
    (hx: w x^7 < M) (hy: w y^7 < M): w (x+y)^7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy
theorem w190034 {F: Type} [Field F] (w: Valuation F Γ) (M: Γ) (k y z: F)
    (hk: w k < 1) (hy: w y^7 ≤ M) (hz: w z^7 ≤ M) (hM: 0 < M) :
    w (k*y*z)^7 < M^2 := by
  have hL205: w k^7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2: M^2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k^7*(w y^7*w z^7) ≤ w k^7*M^2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1*M^2 := mul_lt_mul_of_pos_right hL205 (zero_lt_iff.mpr hM2)
    _ = M^2 := one_mul _
theorem w276665 {F: Type} [Field F] (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1)
    (hL22: (2: F) ≠ 0) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (g: F) (hg: w (g - 1) < 1) :
    ∃ s r: F, q g / g^2 = s^2+r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have hL119: g = 1+e := by rw [he]; ring
  have hL27: w g = 1 := by
    rw [hL119, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0: g ≠ 0 := by intro h; rw [h, w.map_zero] at hL27; exact zero_ne_one hL27
  have hL284: w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hL22
  have hmax: max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have hL118: w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ: w (δ (1+e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have hL73: w (q 1+(δ 1 / 2)^2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2)^2 = -(q 1+(δ 1 / 2)^2) by ring,
      Valuation.map_neg] at this
  have hqa: w (q (1+e) - q 1 - q e - 1*e - ((δ (1+e) - δ 1 - δ e) / 2)^2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have hL213: w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1+e) - δ 1 - δ e with w963605
  set s0 := (Δ+δ 1) / 2 with hs0
  have hL145: w s0 ≤ 1 := by
    have h: w (Δ+δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ hL118)
    have h' : s0*2 = Δ+δ 1 := by rw [hs0]; field_simp
    have h'' : w s0*w 2 ≤ 1*w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr hL284)))
  set w575353 := q g - s0^2 with hr0
  have hL222: w575353 = (q (1+e) - q 1 - q e - 1*e - (Δ / 2)^2)+(q 1+(δ 1 / 2)^2) +
      q e+e+(-(δ 1*s0)) := by
    rw [hr0, hs0, hL119]; field_simp; ring
  have hds: w (-(δ 1*s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1)*w s0 ≤ w 2*1 := mul_le_mul' hL118 hL145
      _ < 1 := by rwa [mul_one]
  have hL218: w w575353 < 1 := by
    rw [hL222]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hL213)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt hL73 h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, w575353 / g^2, ?_, ?_, ?_⟩
  · rw [show q g = s0^2+w575353 by rw [hr0]; ring]; field_simp
  · rw [map_div₀, hL27, div_one]; exact hL145
  · rw [map_div₀, map_pow, hL27, one_pow, div_one]; exact hL218
theorem w828276 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (w: Valuation F Γ) (δ q: F → F) (hL: Loc)
    (hu: SubMatrixRelEqCases D u) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hO: ArithmeticLevelSevenCondition w u) :
    w (subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3))^7 ≤ maxWronskianRatio D w u^2 ∧
    ∃ X: F, w (prodMemF D δ q u - X^2 - subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3))^7 <
        max (maxWronskianRatio D w u) (w X^7)^2 ∧
      w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3))^7 ≤ max (maxWronskianRatio D w u) (w X^7) := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL22: (2: F) ≠ 0 := two_ne_zero
  have hN: ∀ i, w (u i) = maxCoordinateValuation w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle: w (u i) ≤ maxCoordinateValuation w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have hL2: maxCoordinateValuation w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp: ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j))^7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hL2)
  have hle: ∀ i j, w (subringIdentity D (u i / u j))^7 ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hL35: 0 < maxWronskianRatio D w u := by
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have hx: u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho: subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have: w (subringIdentity D (u i / u j))^7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom: ∀ i, subringIdentity D (-u i / u 3) = subringIdentity D (u i / u 3) := by
    intro i
    unfold subringIdentity
    rw [neg_div, map_neg, neg_div_neg_eq]
  have hL152: ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1: -u i / u 3 - 1 = -((u i+u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (maxCoordinateValuation w u))
    rw [one_mul, div_mul_cancel₀ _ hL2] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, w510753, hsg, w917250, w737166⟩ := w276665 w δ q h2 hL22 hA hF _ (hL152 1)
  obtain ⟨sh, w156232, w800729, w430599, w216287⟩ := w276665 w δ q h2 hL22 hA hF _ (hL152 2)
  have hL96: prodMemF D δ q u = jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)^2 +
      (sg^2+w510753)*subringIdentity D (u 2 / u 3)^2+(sh^2+w156232)*subringIdentity D (u 1 / u 3)^2 +
      subringIdentity D (u 1 / u 3)*subringIdentity D (u 2 / u 3) := by
    unfold prodMemF natDegreeIdentity
    rw [hsg, w800729, hom 1, hom 2]
  set a := subringIdentity D (u 1 / u 3) with ha
  set c := subringIdentity D (u 2 / u 3) with hc
  set n := jjImpl D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have hL164: w a^7 ≤ maxWronskianRatio D w u := hle 1 3
  have hL170: w c^7 ≤ maxWronskianRatio D w u := hle 2 3
  refine ⟨?_, n+sg*c+sh*a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' hL164 hL170
  set X := n+sg*c+sh*a with hX
  set M := max (maxWronskianRatio D w u) (w X^7) with hM
  have hL12: 0 < M := lt_of_lt_of_le hL35 (le_max_left _ _)
  have haM: w a^7 ≤ M := hL164.trans (le_max_left _ _)
  have hcM: w c^7 ≤ M := hL170.trans (le_max_left _ _)
  have hL244: w X^7 ≤ M := le_max_right _ _
  have hL32: ∀ s y: F, w s ≤ 1 → w y^7 ≤ M → w (-(s*y))^7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have hL105: w n^7 ≤ M := by
    have e2: n = X + -(sg*c) + -(sh*a) := by rw [hX]; ring
    rw [e2]
    exact w749567 w M _ _ (w749567 w M _ _ hL244 (hL32 _ _ w917250 hcM))
      (hL32 _ _ w430599 haM)
  refine ⟨?_, hL105⟩
  have h2s: ∀ s: F, w s ≤ 1 → w (-(2*s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2*w s ≤ w 2*1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have hL292: w (-(2*sg*sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2*w sg*w sh ≤ w 2*1*1 := mul_le_mul' (mul_le_mul' le_rfl w917250) w430599
      _ < 1 := by rwa [mul_one, mul_one]
  have w694113: prodMemF D δ q u - X^2 - a*c = w510753*c*c+w156232*a*a+(-(2*sg))*n*c +
      (-(2*sh))*n*a+(-(2*sg*sh))*a*c := by
    rw [hL96, hX]; ring
  rw [w694113]
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ hL292 haM hcM hL12)
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ (h2s _ w430599) hL105 haM hL12)
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ (h2s _ w917250) hL105 hcM hL12)
  exact w157056 w _ _ _ (w190034 w M _ _ _ w737166 hcM hcM hL12)
    (w190034 w M _ _ _ w216287 haM haM hL12)
theorem w221620 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {p: ℕ}
    (hA: IsHomogeneousSubalgebraCondition p w δ): δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h
theorem w133286 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h0 := w221620 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e: δ (-1) = -(0 - δ 1 - δ (-1))+(δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1
theorem w645546 {F: Type} [Field F] (w: Valuation F Γ) {x y: F} {M: Γ}
    (h: w (x - y) ≤ M) (hy: w y ≤ M): w x ≤ M := by
  simpa using Valuation.map_add_le w h hy
theorem w459566 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  simp [subringIdentity, neg_div_neg_eq]
theorem w940886 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  simp only [jjImpl, symbol]
  ring
theorem w002320 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL6: (2: F) ≠ 0) {g g' h: F}
    (hg: g ≠ 0) (hg' : g' ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, w948971⟩ : ∃ A, A = δ (g*g') - g*δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← w948971] at hm
  have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h = A*subringIdentity D h / (g*g' * 2) := by
    have hd: δ (g*g') = A+g*δ g' + g' * δ g := by rw [w948971]; ring
    simp only [jjImpl, symbol, subringIdentity, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos: 0 < w g*w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, hL6⟩
  rw [div_le_iff₀ hpos]
  calc w A*w (subringIdentity D h) ≤ w 2*(w g*w g')*w (subringIdentity D h) := mul_le_mul_left hm _
    _ = w (subringIdentity D h)*(w g*w g' * w 2) := by ac_rfl
theorem w943737 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hL6: (2: F) ≠ 0) {g h: F}
    (hg: g ≠ 0) (hh: h ≠ 0): w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h) := by
  have h1 := w002320 D w δ hA hL6 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0: w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
    have hn := w133286 hA
    have e: jjImpl D δ (-1) h = -(δ (-1)*subringIdentity D h / 2) := by
      simp only [jjImpl, symbol, subringIdentity, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp: 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hL6)
    rw [div_le_iff₀ hp]
    calc w (δ (-1))*w (subringIdentity D h) ≤ w 2*w (subringIdentity D h) := mul_le_mul_left hn _
      _ = w (subringIdentity D h)*w 2 := mul_comm _ _
  have e2: jjImpl D δ (-g) h - jjImpl D δ g h =
      (jjImpl D δ (-g) h - jjImpl D δ (-1) h - jjImpl D δ g h)+jjImpl D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0
theorem w244528 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (hL6: (2: F) ≠ 0) {g h: F} (hg: g ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ g (-h) - jjImpl D δ g h) ≤ w (subringIdentity D g) := by
  have e: jjImpl D δ g (-h) - jjImpl D δ g h = -(jjImpl D δ (-h) g - jjImpl D δ h g) := by
    rw [w940886 D δ g (-h), w940886 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact w943737 D w δ hA hL6 hh hg
theorem w393892 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (hL6: (2: F) ≠ 0) {g g' h: F} (hg: g ≠ 0) (hg' : g' ≠ 0) (hh: h ≠ 0) :
    w (jjImpl D δ (g / g') h - (jjImpl D δ g h - jjImpl D δ g' h)) ≤ w (subringIdentity D h) := by
  have h1 := w002320 D w δ hA hL6 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e: jjImpl D δ (g / g') h - (jjImpl D δ g h - jjImpl D δ g' h) =
      -(jjImpl D δ g h - jjImpl D δ (g / g') h - jjImpl D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1
theorem w544386 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ)
    (hL6: (2: F) ≠ 0) {g h h' : F} (hg: g ≠ 0) (hh: h ≠ 0) (hh' : h' ≠ 0) :
    w (jjImpl D δ g (h / h') - (jjImpl D δ g h - jjImpl D δ g h')) ≤ w (subringIdentity D g) := by
  have e: jjImpl D δ g (h / h') - (jjImpl D δ g h - jjImpl D δ g h') =
      -(jjImpl D δ (h / h') g - (jjImpl D δ h g - jjImpl D δ h' g)) := by
    rw [w940886 D δ g (h / h'), w940886 D δ g h, w940886 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact w393892 D w δ hA hL6 hh hh' hg
theorem w822951 {F: Type} [Field F] (w: Valuation F Γ) {x y z X Y Z: F} {M: Γ}
    (hx: w x = w z) (hy: w y = w z) (hz: z ≠ 0) (hk: w (y*X+x*Y) ≤ w (z*Z))
    (hX: w X ≤ M) (hL15: w Z ≤ M): w Y ≤ M := by
  have hL14: 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0: x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact hL14.ne hx
  have e: Y = ((y*X+x*Y) - y*X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ hL14]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left hL15 _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _
theorem w697723 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
end w665436
end Arithmetic.LevelSeven
end
end
end
