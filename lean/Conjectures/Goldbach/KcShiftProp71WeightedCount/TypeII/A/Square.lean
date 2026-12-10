import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic

/-! Block H-A: the square, Section 3.1 of the fixed-shift paper (owner KSA).
Forked from KcTargetThm26BilinearV2/Assembly.lean (decomp, cauchy_scale) with the shift
`m n - N = a q`, the weight `h`, the cofactor range `q ≤ 5x`, and the count of the scales. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

/-! ## The bump -/

theorem rho_eq_zero {y : ℝ} (hy : y ≤ 1) : rho y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rho_eq_one {y : ℝ} (hy : 2 ≤ y) : rho y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rho_mono : Monotone rho := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem isBump_bump0 : IsBump bump0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) rho :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => rho (y / 2)) :=
      h1.comp (contDiff_id.div_const 2)
    exact h1.sub h2
  · intro u hu
    rcases hu with hu | hu
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self]
    · simp only [bump0, rho_eq_one (show 2 ≤ u by linarith),
        rho_eq_one (show 2 ≤ u / 2 by linarith), sub_self]
  · intro u
    have hle1 : rho u ≤ 1 := Real.smoothTransition.le_one _
    have hge0 : 0 ≤ rho (u / 2) := Real.smoothTransition.nonneg _
    refine ⟨?_, by simp only [bump0]; linarith⟩
    by_cases hu : u ≤ 1
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self,
        le_refl]
    · have : rho (u / 2) ≤ rho u := rho_mono (by linarith)
      simp only [bump0]; linarith

/-- Partition of unity on the dyadic scales `Y = 2^j`, `j < J`. -/
theorem sum_bump0_eq_one {J a : ℕ} (ha : 2 ≤ a) (haJ : a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 1 := by
  have hstep : ∀ j : ℕ, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) =
      rho ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) - rho ((a : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
    intro j
    simp only [bump0]
    congr 2
    push_cast
    rw [pow_succ, div_div]
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_range_sub']
  have h0 : rho ((a : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) = 1 := by
    apply rho_eq_one
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    simpa using this
  have hJ : rho ((a : ℝ) / ((2 ^ J : ℕ) : ℝ)) = 0 := by
    apply rho_eq_zero
    have hpos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast haJ
  rw [h0, hJ, sub_zero]

/-! ## Regrouping by cofactor and scale -/

theorem sum_q_ite' (Qm u a : ℕ) (hu1 : 1 ≤ u) (huQ : u ≤ Qm) (f : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Qm, (if u = a * q then f q else 0) = if a ∣ u then f (u / a) else 0 := by
  classical
  by_cases ha : a ∣ u
  · obtain ⟨q₀, hq₀⟩ := ha
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; omega
      · exact h
    have hq₀1 : 1 ≤ q₀ := by
      rcases Nat.eq_zero_or_pos q₀ with h | h
      · subst h; omega
      · exact h
    have hq₀N : q₀ ≤ Qm := le_trans (Nat.le_mul_of_pos_left q₀ ha0) (hq₀ ▸ huQ)
    have hdiv : u / a = q₀ := by rw [hq₀, Nat.mul_div_cancel_left _ ha0]
    rw [if_pos ⟨q₀, hq₀⟩, hdiv]
    rw [Finset.sum_eq_single q₀]
    · rw [if_pos hq₀]
    · intro q _ hq
      rw [if_neg]
      intro h
      apply hq
      rw [hq₀] at h
      exact (Nat.eq_of_mul_eq_mul_left ha0 h).symm
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hq₀1, hq₀N⟩) h
  · rw [if_neg ha]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [if_neg]
    intro h
    exact ha ⟨q, h⟩

/-- For one `u = m n - N`: summing the scales and the cofactors recovers the divisor sum. -/
theorem inner_eq' (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J U Qm : ℕ) (hU1 : 1 ≤ U)
    (hUQ : U ≤ Qm) (g : ℕ → ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ a, a ∈ S ↔ (InA x N k lam a ∧ a ∣ U))
    (hA : ∀ a, InA x N k lam a → a ∣ U → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j),
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ S, g a (U / a) := by
  classical
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j),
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
    have hl : ∑ a ∈ AY x N k lam (2 ^ j), G a = ∑ a ∈ AY x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun a ha hna => ?_)
      have hInA : InA x N k lam a := (Finset.mem_filter.mp ha).2
      have hndvd : ¬ a ∣ U := fun hd =>
        hna (Finset.mem_inter.mpr ⟨ha, (hS a).mpr ⟨hInA, hd⟩⟩)
      simp [hG, hndvd]
    have hr : ∑ a ∈ S, G a = ∑ a ∈ AY x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right (fun a ha hna => ?_)
      have hInA : InA x N k lam a := ((hS a).mp ha).1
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
  rw [this, mul_one, if_pos hm.2]

open Classical in
lemma Gh_eq (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) (hu : 0 < u) :
    Gh x N k lam h c u = (1 / (Vmass x N k lam : ℂ)) *
      ∑ a ∈ (Aset x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a) := by
  unfold Gh
  rw [if_pos hu]

open Classical in
/-- The decomposition of Section 3.1 into cofactors and scales. -/
theorem sq_decomp (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (J : ℕ)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ ((Nat.floor (5 * x) : ℕ) : ℤ))
    (hA : ∀ a, InA x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N) =
      (1 / (Vmass x N k lam : ℂ)) * ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY x N k lam bump0 h I₁ I₂ α β (2 ^ j) q := by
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
  have e1 : ∀ j q, c q * SY x N k lam bump0 h I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AY x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SY, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m hm =>
      Finset.sum_congr rfl (fun n hn => ?_)))
    by_cases hc : U m n = a * q
    · rw [if_pos ((hcond m hm n hn a q).mpr hc), if_pos hc]; ring
    · rw [if_neg (fun h' => hc ((hcond m hm n hn a q).mp h')), if_neg hc]; ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j),
      ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j), F j q a m n := by
    intro j
    have : ∀ q, ∑ a ∈ AY x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AY x N k lam (2 ^ j), F j q a m n := by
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
  have hAset : ∀ a, a ∈ (Aset x N k lam).filter (fun a => a ∣ U m n) ↔
      (InA x N k lam a ∧ a ∣ U m n) := by
    intro a
    simp only [Aset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hA'⟩, hd⟩; exact ⟨hA', hd⟩
    · rintro ⟨hA', hd⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hd (by omega)
      have hale : a ≤ U m n := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨⟨ha1, by omega⟩, hA'⟩, hd⟩
  have hin := inner_eq' x N k lam J (U m n) Qm hU1 hUQ (fun a q => h a * c q)
    ((Aset x N k lam).filter (fun a => a ∣ U m n)) hAset
    (fun a hA' hd => hA a hA' (le_trans (Nat.le_of_dvd (by omega) hd) hUQ))
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j),
      F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AY x N k lam (2 ^ j),
        (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0)) * (α m * β n) := by
    simp only [Finset.sum_mul, hF]
  rw [e3, hin, Gh_eq x N k lam h c _ hpos]
  ring

/-- Cauchy's inequality (3.1): only `q ≤ 5X/Y` contribute. -/
theorem cauchy_scale' (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (a₁ b₁ c₂ d₂ M₁ M₂ : ℕ) (hc : ∀ u, ‖c u‖ ≤ 1) (hb : b₁ ≤ 2 * M₁) (hd : d₂ ≤ 2 * M₂)
    (hN : N.natAbs ≤ M₁ * M₂) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q‖ ^ 2 ≤
      ((5 * M₁ * M₂ : ℕ) / (Y : ℝ)) *
        QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y := by
  classical
  set Qm := Nat.floor (5 * x)
  set S := fun q => SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q with hSdef
  set T := (Finset.Icc 1 Qm).filter (fun q => q * Y ≤ 5 * M₁ * M₂) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ 5 * M₁ * M₂) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1.1
    have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
    have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn.1).2 hd
    have hmn : m * n ≤ 4 * (M₁ * M₂) := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = 4 * (M₁ * M₂) := by ring
    have hNabs : -N ≤ (N.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact neg_le_abs N
    have h1 : ((a * q : ℕ) : ℤ) ≤ ((5 * M₁ * M₂ : ℕ) : ℤ) := by
      have he := hn.2
      push_cast at he ⊢
      have : ((m * n : ℕ) : ℤ) ≤ 4 * ((M₁ : ℤ) * (M₂ : ℤ)) := by exact_mod_cast hmn
      have hN' : ((N.natAbs : ℕ) : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hN
      push_cast at this
      nlinarith
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 (by exact_mod_cast h1))
  have hsplit : ∑ q ∈ Finset.Icc 1 Qm, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y =
      ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 Qm := Finset.filter_subset _ _
  have hcard : (T.card : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ) := by
    have hT' : T ⊆ Finset.Icc 1 ((5 * M₁ * M₂) / Y) := by
      intro q hq
      rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
      rw [Finset.mem_Icc]
      exact ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2⟩
    have h1 := Finset.card_le_card hT'
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : (((5 * M₁ * M₂) / Y : ℕ) : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ) :=
      Nat.cast_div_le
    exact le_trans (by exact_mod_cast h1) h2
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖S q‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => ?_))
    rw [norm_mul]
    have := hc q
    have h0 := norm_nonneg (S q)
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun q => ‖S q‖)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  have hsum0 : 0 ≤ ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖S q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (T.card : ℝ) * ∑ q ∈ T, ‖S q‖ ^ 2 := hcs
    _ ≤ (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) * ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
        mul_le_mul hcard hsub hsum0 (by positivity)

theorem SY_empty' (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ)
    (hne : ¬ (AY x N k lam Y).Nonempty) : SY x N k lam η h I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [SY, hne]

/-! ## The number of scales -/

lemma card_le_of_real_interval (S : Finset ℕ) (A B : ℝ)
    (hS : ∀ j ∈ S, A < (j : ℝ) ∧ (j : ℝ) ≤ B) (hne : S.Nonempty) :
    (S.card : ℝ) ≤ B - A + 1 := by
  set lo := S.min' hne
  set hi := S.max' hne
  have hsub : S ⊆ Finset.Icc lo hi := fun j hj =>
    Finset.mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩
  have hlohi : lo ≤ hi := S.min'_le_max' hne
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : (S.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by
    have : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast hc
  have h1 := (hS lo (S.min'_mem hne)).1
  have h2 := (hS hi (S.max'_mem hne)).2
  linarith

/-- The number of scales `Y = 2^j` with `A ∩ [Y, 4Y]` nonempty is at most `Sbound`. -/
lemma card_scales {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) (J : ℕ) :
    ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℕ) : ℝ) ≤
      Sbound k lam := by
  classical
  set Λ := ∑ i ∈ Finset.Icc 1 k, lam i with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i hi => by
    have := Finset.mem_Icc.mp hi
    exact le_trans (lam_one_pos hF hB hL).le (lam_one_le hF hB hL i this.1 this.2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmem : ∀ j ∈ (Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty),
      Λ / Real.log 2 - 2 < (j : ℝ) ∧ (j : ℝ) ≤ 2 * Λ / Real.log 2 := by
    intro j hj
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
    have haI := (Finset.mem_filter.mp ha)
    have hA := haI.2
    have hIcc := Finset.mem_Icc.mp haI.1
    obtain ⟨hlo, hhi⟩ := InA_exp_bounds hF hB hL hk hA
    have ha1 : ((2 : ℝ) ^ j) ≤ (a : ℝ) := by exact_mod_cast hIcc.1
    have ha4 : (a : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
      have : a ≤ 4 * 2 ^ j := hIcc.2
      have h' : ((a : ℕ) : ℝ) ≤ ((4 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
      rw [pow_add]; push_cast at h'; linarith
    constructor
    · have h1 : Real.exp Λ < (2 : ℝ) ^ (j + 2) := lt_of_lt_of_le hlo ha4
      have h2 : Λ < ((j + 2 : ℕ) : ℝ) * Real.log 2 := by
        rw [← Real.log_pow, ← Real.exp_lt_exp, Real.exp_log (by positivity)]
        exact h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2]
      push_cast at h2; linarith
    · have h1 : (2 : ℝ) ^ j ≤ Real.exp (2 * Λ) := le_trans ha1 hhi
      have h2 : (j : ℝ) * Real.log 2 ≤ 2 * Λ := by
        rw [← Real.log_pow, ← Real.log_exp (2 * Λ)]
        exact Real.log_le_log (by positivity) h1
      rw [le_div_iff₀ hlog2]; exact h2
  by_cases hne : ((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).Nonempty
  · have := card_le_of_real_interval _ _ _ hmem hne
    unfold Sbound
    rw [← hΛ]
    have : 2 * Λ / Real.log 2 - (Λ / Real.log 2 - 2) + 1 = Λ / Real.log 2 + 3 := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    unfold Sbound
    rw [← hΛ]
    have : 0 ≤ Λ / Real.log 2 := div_nonneg hΛ0 hlog2.le
    push_cast; linarith

/-! ## The square -/

lemma rpow_three_quarters_ge {x : ℝ} (hx : 0 < x) :
    1 + (3 / 4) * Real.log x ≤ x ^ (3 / 4 : ℝ) := by
  rw [Real.rpow_def_of_pos hx]
  have := Real.add_one_le_exp (Real.log x * (3 / 4))
  linarith

theorem square : SquareStmt := by
  intro θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk N hN
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, _, _⟩ := hx₀ x hx
  intro lam M₁ M₂ a₁ b₁ c₂ d₂ α β hdata h hh c hc K hK hQ
  obtain ⟨hF, hR, _⟩ := hdata
  obtain ⟨_, _, hX1, hX2, haM, hbM, hcM, hdM⟩ := hR
  have hB : 0 < B₀ := by linarith
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith) hL20
  -- X ≥ |N| + 1
  have hXNr : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have := rpow_three_quarters_ge hxpos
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
  have hA : ∀ a, InA x N k lam a → a ≤ Nat.floor (5 * x) → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haJ
    refine ⟨?_, le_trans haJ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  rw [sq_decomp x N k lam h c α β _ _ J hmn hA]
  set V := Vmass x N k lam with hV
  have hV0 : 0 ≤ V := Vmass_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      if (AY x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hCs := cauchy_scale' x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ hc hbM hdM
        (by omega) (2 ^ j) hY1
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
          c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ^ 2 ≤
          Bd ^ 2 := by
        refine le_trans hCs ?_
        have hQj' : QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
            K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ) := by
          push_cast; exact hQj
        calc (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j)
            ≤ (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj' (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q = 0 :=
        fun q => SY_empty' _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scales (N := N) hF hB hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hcard0 : (0 : ℝ) ≤
      (((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) :=
    Nat.cast_nonneg _
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X := by positivity
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
        c q * SY x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AY x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) := by rw [hX]; ring

end KcShiftTII.HA
