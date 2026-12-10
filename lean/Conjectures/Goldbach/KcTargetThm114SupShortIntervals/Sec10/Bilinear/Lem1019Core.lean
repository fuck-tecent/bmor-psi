import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Interface
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Struct
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Tools
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.PerronW
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Err
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Windows

/-! Block (b): Single-`N` Lemma 10.19 (`KcSec10.Lem1019AtStmt`).

Combines:
* truncated Perron (`perron_weighted`) with one interval `I a ⊆ T a` per multiplier;
* Perron truncation error (`err_triple_bound`);
* dyadic partition of unity over scales `Y = 2^j` (`sum_bump0_dyadic`);
* dyadic sorting of `AY N k lam Y` by `nuY` relative to `l / (N - Pm)`, window covering
  (`window_cover`, Lemma 10.18), `SigmaStarBd` and Cauchy-Schwarz. -/

namespace KcSec10.Bil

open Finset Complex Filter Asymptotics
open Classical

/-! ## Elementary complex power and geometric sum helpers -/

theorem norm_natDiv_cpow_It {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ‖((x : ℂ) / (y : ℂ)) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have hxy : (0 : ℝ) < (x : ℝ) / (y : ℝ) := by positivity
  have hcast : ((x : ℂ) / (y : ℂ)) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hxy]
  simp

theorem natDiv_cpow_mul {m n M₁ M₂ : ℕ} (hm : 0 < m) (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (t : ℝ) :
    (((m : ℂ) / (M₁ : ℂ)) ^ (Complex.I * (t : ℂ))) *
        (((n : ℂ) / (M₂ : ℂ)) ^ (Complex.I * (t : ℂ))) *
        (((M₁ * M₂ : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hM1r : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM2r : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have e : ∀ (x : ℝ), 0 < x → ((x : ℂ) ^ (Complex.I * (t : ℂ))) =
      Complex.exp ((Real.log x : ℂ) * (Complex.I * (t : ℂ))) := by
    intro x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
  have e1 : ((m : ℂ) / (M₁ : ℂ)) = (((m : ℝ) / (M₁ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((n : ℂ) / (M₂ : ℂ)) = (((n : ℝ) / (M₂ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have e3 : ((M₁ * M₂ : ℕ) : ℂ) = (((M₁ : ℝ) * (M₂ : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have e4 : ((m * n : ℕ) : ℂ) = (((m : ℝ) * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, e3, e4, e _ (by positivity), e _ (by positivity), e _ (by positivity),
    e _ (by positivity), ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Real.log_div hmr.ne' hM1r.ne', Real.log_div hnr.ne' hM2r.ne',
    Real.log_mul hM1r.ne' hM2r.ne', Real.log_mul hmr.ne' hnr.ne']
  push_cast
  ring

theorem sum_two_quarter_pow_le (J : ℕ) :
    ∑ r ∈ Finset.range (J + 1), ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r ≤
      12 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ J := by
  set q : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hq_gt : (7 : ℝ) / 6 < q := by
    by_contra h
    push Not at h
    have h1 : q ^ 4 ≤ ((7 : ℝ) / 6) ^ 4 := pow_le_pow_left₀ hq0.le h 4
    rw [hq4] at h1
    norm_num at h1
  have hq_le : q ≤ 2 := by
    rw [hq]
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hq_ne : q ≠ 1 := by linarith
  have hsum := geom_sum_eq hq_ne (J + 1)
  rw [hsum]
  have hden : (1 : ℝ) / 6 < q - 1 := by linarith
  have hnum : q ^ (J + 1) - 1 ≤ 2 * q ^ J := by
    rw [pow_succ]
    have hqJ : 0 ≤ q ^ J := by positivity
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  have hqJ : 0 ≤ q ^ J := by positivity
  nlinarith

theorem norm_nuc_le' (N : ℕ) (ζ : ℝ) (m : ℕ) : ‖nuc N ζ m‖ ≤ 1 := by
  unfold nuc
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

theorem nuc_eq_zero_of_not_coprime' {N : ℕ} {ζ : ℝ} {m : ℕ} (h : ¬ Nat.Coprime m N) :
    nuc N ζ m = 0 := by
  unfold nuc; rw [if_neg (fun h' => h h'.2)]

/-! ## Rewriting one scale in terms of `SYT` -/

theorem sum_q_int_eq (N a u : ℕ) (ha : 1 ≤ a) (hu : 1 ≤ u) (huN : u ≤ N) (g : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 N, (if (u : ℤ) = (a : ℤ) * (q : ℤ) then g q else 0) =
      if a ∣ u then g (u / a) else 0 := by
  have heq : ∀ q : ℕ, ((u : ℤ) = (a : ℤ) * (q : ℤ)) ↔ u = a * q := by
    intro q; exact_mod_cast Iff.rfl
  by_cases hd : a ∣ u
  · rw [if_pos hd]
    obtain ⟨q₀, hq₀⟩ := hd
    have hq0 : u / a = q₀ := by rw [hq₀]; exact Nat.mul_div_cancel_left q₀ (by omega)
    rw [hq0, Finset.sum_eq_single q₀]
    · rw [if_pos ((heq q₀).mpr hq₀)]
    · intro q _ hq
      rw [if_neg]
      intro h
      apply hq
      have h' := (heq q).mp h
      rw [hq₀] at h'
      exact (Nat.eq_of_mul_eq_mul_left (by omega) h').symm
    · intro hq
      exfalso
      apply hq
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos q₀ with h | h
        · rw [h, Nat.mul_zero] at hq₀; omega
        · exact h
      · calc q₀ ≤ a * q₀ := Nat.le_mul_of_pos_left q₀ (by omega)
          _ = u := hq₀.symm
          _ ≤ N := huN
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    intro h
    exact hd ⟨q, (heq q).mp h⟩

theorem sum4_comm' {α β γ δ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, ∑ a ∈ A, f a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := Finset.sum_comm
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ b ∈ B, ∑ a ∈ A, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => Finset.sum_comm))

/-- One scale with cells `T` and weight `h`: the `q`-sum of `c q * SYT ... (q : ℤ)` equals the
triple sum over `(m, n, a)` with `a ∈ AY N k lam Y`. -/
theorem scale_SYT_identity19 (N k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) (hY : 1 ≤ Y) (I₁ I₂ : Finset ℕ)
    (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) :
    ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T Y (q : ℤ) =
      ∑ m ∈ I₁, ∑ n ∈ I₂,
        ∑ a ∈ (KcThm26.AY N k lam Y).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
            (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
          ((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n *
            c ((N - m * n) / a) := by
  have hL : ∑ q ∈ Finset.Icc 1 N,
      c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T Y (q : ℤ) =
      ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ KcThm26.AY N k lam Y, ∑ m ∈ I₁, ∑ n ∈ I₂,
        if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) ∧
            (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2 then
          c q * (((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n)
        else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold KcThm114.SYT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hL, sum4_comm']
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  by_cases hT : (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2
  · by_cases hlt : m * n < N
    · have hu1 : 1 ≤ N - m * n := by omega
      have huN : N - m * n ≤ N := Nat.sub_le _ _
      have hcast : (N : ℤ) - (m : ℤ) * (n : ℤ) = ((N - m * n : ℕ) : ℤ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; ring
      have hcongr : ∑ q ∈ Finset.Icc 1 N,
          (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) ∧
              (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2 then
            c q * (((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n) else 0) =
          ∑ q ∈ Finset.Icc 1 N,
            if ((N - m * n : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) then
              c q * (((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n) else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcast]
        by_cases hq : ((N - m * n : ℕ) : ℤ) = (a : ℤ) * (q : ℤ)
        · rw [if_pos ⟨hq, hT⟩, if_pos hq]
        · rw [if_neg (fun h' => hq h'.1), if_neg hq]
      rw [hcongr, sum_q_int_eq N a (N - m * n) ha1 hu1 huN]
      by_cases hd : a ∣ N - m * n
      · rw [if_pos hd, if_pos ⟨hlt, hd, hT⟩]; ring
      · rw [if_neg hd, if_neg (fun h' => hd h'.2.1)]
    · rw [if_neg (fun h' => hlt h'.1)]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [if_neg]
      intro hcond
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hpos : (0 : ℤ) < (a : ℤ) * (q : ℤ) := by
        have : 0 < a * q := Nat.mul_pos (by omega) (by omega)
        exact_mod_cast this
      have : (m : ℤ) * (n : ℤ) < (N : ℤ) := by linarith [hcond.1]
      have : m * n < N := by exact_mod_cast this
      exact hlt this
  · rw [if_neg (fun h' => hT h'.2.2)]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg (fun h' => hT h'.2)]

/-- Summing `scale_SYT_identity19` over all dyadic scales `Y = 2^j`, `j < log₂ N + 2`, when every
multiplier with `InA` is at most `N`. -/
theorem scales_SYT_identity (N k : ℕ) (hk : 1 ≤ k) (lam : ℕ → ℝ)
    (hleN : ∀ a, KcThm26.InA N k lam a → a ≤ N)
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (T : ℕ → ℝ × ℝ) :
    ∑ m ∈ I₁, ∑ n ∈ I₂,
      ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
          (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
        h a * α m * β n * c ((N - m * n) / a) =
      ∑ j ∈ Finset.range (Nat.log 2 N + 2),
        ∑ q ∈ Finset.Icc 1 N,
          c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T (2 ^ j) (q : ℤ) := by
  have hr : ∀ j ∈ Finset.range (Nat.log 2 N + 2),
      ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T (2 ^ j) (q : ℤ) =
      ∑ m ∈ I₁, ∑ n ∈ I₂,
        ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
            (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
          ((KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) * h a * α m * β n *
            c ((N - m * n) / a) := by
    intro j _
    rw [scale_SYT_identity19 N k lam (2 ^ j) Nat.one_le_two_pow I₁ I₂ α β h c T]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    set P : ℕ → Prop := fun a => m * n < N ∧ a ∣ N - m * n ∧
      (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2
    set g : ℕ → ℂ := fun a => ((KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) *
      h a * α m * β n * c ((N - m * n) / a)
    have hYr : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hsub : (KcThm26.AY N k lam (2 ^ j)).filter P ⊆ (KcThm114.Aset N k lam).filter P := by
      intro a ha
      obtain ⟨haY, hP⟩ := Finset.mem_filter.mp ha
      obtain ⟨haI, hInA⟩ := Finset.mem_filter.mp haY
      have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp haI).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hleN a hInA⟩, hInA⟩, hP⟩
    refine Finset.sum_subset hsub ?_
    intro a ha hna
    obtain ⟨haA, hP⟩ := Finset.mem_filter.mp ha
    have hInA : KcThm26.InA N k lam a := (Finset.mem_filter.mp haA).2
    have hnotY : a ∉ KcThm26.AY N k lam (2 ^ j) := fun h => hna (Finset.mem_filter.mpr ⟨h, hP⟩)
    have hrange : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := fun h =>
      hnotY (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩)
    have hb : KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
      rcases not_and_or.mp hrange with h | h
      · exact bump0_eq_zero_of_le hYr (by exact_mod_cast (show a ≤ 2 ^ j by omega))
      · exact bump0_eq_zero_of_ge hYr (by exact_mod_cast (show 4 * 2 ^ j ≤ a by omega))
    simp only [hb, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl hr]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA := (Finset.mem_filter.mp ha).1
  have hInA : KcThm26.InA N k lam a := (Finset.mem_filter.mp haA).2
  have haN : a ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).2
  have ha2 : 2 ≤ a := two_le hk hInA
  have hpull : ∑ j ∈ Finset.range (Nat.log 2 N + 2),
      ((KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) * h a * α m * β n *
        c ((N - m * n) / a) =
      (∑ j ∈ Finset.range (Nat.log 2 N + 2),
        ((KcThm26.bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) *
        (h a * α m * β n * c ((N - m * n) / a)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, ← Complex.ofReal_sum, sum_bump0_dyadic N a ha2 haN, Complex.ofReal_one, one_mul]

/-! ## One bucket at one scale: window cover + `SigmaStarBd` + Cauchy-Schwarz -/

/-- Support of `SYT` restricted to `U ⊆ AY` via `hU a = if a ∈ U then h a else 0`: every `q ∈ [1, N]`
with `SYT ... q ≠ 0` lies in one of the covering intervals `[z, z + 3 l / Y]`. -/
theorem syt_eq_zero_outside_cover (N k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y) (l : ℝ)
    (U : Finset ℕ) (zs : Finset ℝ)
    (hcov : ∀ a ∈ U, ∃ z ∈ zs, z ≤ ((N : ℝ) - (T a).2) / a ∧ ((N : ℝ) - (T a).1) / a ≤ z + 3 * l / Y)
    (q : ℕ) (hq : ∀ z ∈ zs, ¬ (z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y)) :
    KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β (fun a => if a ∈ U then h a else 0) T Y (q : ℤ) = 0 := by
  unfold KcThm114.SYT
  refine Finset.sum_eq_zero fun a ha => ?_
  by_cases haU : a ∈ U
  · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n hn => ?_
    exfalso
    obtain ⟨_, heq, hT1, hT2⟩ := Finset.mem_filter.mp hn
    have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hqeq : (q : ℝ) = ((N : ℝ) - ((m * n : ℕ) : ℝ)) / (a : ℝ) := by
      have h1 : (N : ℝ) - ((m * n : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) := by
        have h2 : ((N : ℤ) - (m : ℤ) * (n : ℤ) : ℝ) = ((a : ℤ) * (q : ℤ) : ℝ) := by
          exact_mod_cast heq
        push_cast at h2 ⊢
        exact h2
      rw [eq_div_iff hapos.ne']
      linarith
    obtain ⟨z, hz, hz1, hz2⟩ := hcov a haU
    apply hq z hz
    rw [hqeq]
    refine ⟨le_trans hz1 ?_, le_trans ?_ hz2⟩
    · exact div_le_div_of_nonneg_right (by linarith) hapos.le
    · exact div_le_div_of_nonneg_right (by linarith) hapos.le
  · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    simp [haU]

set_option maxHeartbeats 1500000 in
/-- Cauchy-Schwarz for one bucket `U ⊆ AY` covered by `zs` with `zs.card ≤ Mz`. -/
theorem bucket_cauchy (N k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y) (l : ℝ) (hl : 0 < l)
    (hsqrt : Real.sqrt (N : ℝ) ≤ 3 * l / (Y : ℝ))
    (U : Finset ℕ) (zs : Finset ℝ) (Mz : ℝ) (hMz : (zs.card : ℝ) ≤ Mz) (hMz0 : 0 ≤ Mz)
    (hcov : ∀ a ∈ U, ∃ z ∈ zs, z ≤ ((N : ℝ) - (T a).2) / a ∧ ((N : ℝ) - (T a).1) / a ≤ z + 3 * l / Y)
    (sc : ℝ) (hsc : SigmaStarBd N c sc)
    (Sbd : ℝ) (hSbd0 : 0 ≤ Sbd)
    (hSq : ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
          (fun a => if a ∈ U then h a else 0) T Y q‖ ^ 2 ≤ Sbd * (Y : ℝ)) :
    ‖∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
          (fun a => if a ∈ U then h a else 0) T Y (q : ℤ)‖ ≤
      sc * Real.sqrt (3 * Mz * l * Sbd) := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set hU : ℕ → ℂ := fun a => if a ∈ U then h a else 0
  set Q := (Finset.Icc 1 N).filter (fun q : ℕ => ∃ z ∈ zs, z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y)
    with hQdef
  have hrestr : ∑ q ∈ Finset.Icc 1 N,
      c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ) =
      ∑ q ∈ Q, c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_
    have hnot : ∀ z ∈ zs, ¬ (z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y) := by
      intro z hz hcond
      exact hnq (Finset.mem_filter.mpr ⟨hq, z, hz, hcond⟩)
    rw [syt_eq_zero_outside_cover N k lam I₁ I₂ α β h T Y hY l U zs hcov q hnot, mul_zero]
  rw [hrestr]
  -- bound `∑_{q ∈ Q} ‖c q‖^2` using `SigmaStarBd` and union over `z ∈ zs`
  have hcpart : ∑ q ∈ Q, ‖c q‖ ^ 2 ≤ Mz * (sc ^ 2 * (3 * l / (Y : ℝ))) := by
    have hpt : ∀ q ∈ Q, ‖c q‖ ^ 2 ≤
        ∑ z ∈ zs, if z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y then ‖c q‖ ^ 2 else 0 := by
      intro q hq
      obtain ⟨_, z₀, hz₀, hcond⟩ := Finset.mem_filter.mp hq
      calc ‖c q‖ ^ 2 = (if z₀ ≤ (q : ℝ) ∧ (q : ℝ) ≤ z₀ + 3 * l / Y then ‖c q‖ ^ 2 else 0) := by
            rw [if_pos hcond]
        _ ≤ ∑ z ∈ zs, if z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y then ‖c q‖ ^ 2 else 0 :=
            Finset.single_le_sum (f := fun z => if z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y then ‖c q‖ ^ 2 else 0)
              (fun z _ => by split_ifs <;> positivity) hz₀
    calc ∑ q ∈ Q, ‖c q‖ ^ 2
        ≤ ∑ q ∈ Q, ∑ z ∈ zs, if z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y then ‖c q‖ ^ 2 else 0 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Finset.Icc 1 N, ∑ z ∈ zs,
            if z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y then ‖c q‖ ^ 2 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = ∑ z ∈ zs, ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) ≤ z + 3 * l / Y),
            ‖c q‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ zs, sc ^ 2 * (3 * l / (Y : ℝ)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hsub : (z + 3 * l / (Y : ℝ)) - z = 3 * l / (Y : ℝ) := by ring
          have := hsc.2 z (z + 3 * l / (Y : ℝ)) (by rw [hsub]; exact hsqrt)
          rwa [hsub] at this
      _ = (zs.card : ℝ) * (sc ^ 2 * (3 * l / (Y : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Mz * (sc ^ 2 * (3 * l / (Y : ℝ))) :=
          mul_le_mul_of_nonneg_right hMz (by have := hsc.1; positivity)
  -- bound `∑_{q ∈ Q} ‖SYT ... (q : ℤ)‖^2` by the full `[-4N, 4N]` sum
  have hSpart : ∑ q ∈ Q, ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖ ^ 2 ≤
      Sbd * (Y : ℝ) := by
    refine le_trans ?_ hSq
    have hmap : ∑ q ∈ Q, ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖ ^ 2 =
        ∑ q ∈ Q.image (fun n : ℕ => (n : ℤ)),
          ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y q‖ ^ 2 := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Int.ofNat.inj hab
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro x hx
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp hx
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1
    rw [Finset.mem_Icc]
    constructor <;> omega
  -- Cauchy-Schwarz
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Q (fun q => ‖c q‖)
    (fun q => ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖)
  have hsum_nn : 0 ≤ ∑ q ∈ Q, ‖c q‖ * ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hprod : (∑ q ∈ Q, ‖c q‖ * ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖) ^ 2 ≤
      (sc * Real.sqrt (3 * Mz * l * Sbd)) ^ 2 := by
    have h1 := hCS.trans (mul_le_mul hcpart hSpart (Finset.sum_nonneg fun _ _ => by positivity)
      (by have := hsc.1; positivity))
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  calc ‖∑ q ∈ Q, c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖
      ≤ ∑ q ∈ Q, ‖c q‖ * ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun q _ => norm_mul _ _
    _ = Real.sqrt ((∑ q ∈ Q, ‖c q‖ * ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β hU T Y (q : ℤ)‖) ^ 2) :=
        (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((sc * Real.sqrt (3 * Mz * l * Sbd)) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = sc * Real.sqrt (3 * Mz * l * Sbd) := Real.sqrt_sq (mul_nonneg hsc.1 (Real.sqrt_nonneg _))

/-! ## Dyadic `nuY` decomposition for one scale `Y` -/

set_option maxHeartbeats 2500000 in
/-- Bound at one active scale `Y`: dyadic sorting by `nuY` + `window_cover` + `bucket_cauchy`. -/
theorem scale_bound_of_hSq (N k : ℕ) (lam : ℕ → ℝ) (hadm : Adm k lam)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (I₁ I₂ : Finset ℕ) (α β h c : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1)
    (Pm l Mprod E d₁ Csq : ℝ) (hl : 0 < l) (hPmN : l ≤ (N : ℝ) - Pm)
    (hMprod : 0 < Mprod) (hCsq : 0 < Csq) (hLpos : 0 < Real.log (N : ℝ))
    (hd1 : Real.log (N : ℝ) ^ (-(2 * d₁)) * ((N : ℝ) - Pm) ≤ min 1 (l / Mprod) * l)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (hY : 1 ≤ Y)
    (hT : ∀ a ∈ KcThm26.AY N k lam Y, Pm ≤ (T a).1 ∧ (T a).2 ≤ (N : ℝ) ∧ (T a).2 - (T a).1 = l)
    (hsqrt : Real.sqrt (N : ℝ) ≤ 3 * l / (Y : ℝ))
    (sc : ℝ) (hsc : SigmaStarBd N c sc)
    (hSq : ∀ υ₁ : ℝ, 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / Mprod) →
      ∀ h' : ℕ → ℂ, (∀ a, ‖h' a‖ ≤ 1) →
      (∀ a ∈ KcThm26.AY N k lam Y, υ₁ < KcThm114.nuY N k lam T Y a → h' a = 0) →
      ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
          ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h' T Y q‖ ^ 2 ≤
        Csq * Mprod * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) *
          Real.sqrt (υ₁ * min 1 (l / Mprod))) :
    ‖∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T Y (q : ℤ)‖ ≤
      72 * Real.sqrt Csq * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) * Real.sqrt Mprod *
        (min 1 (l / Mprod)) ^ ((1 : ℝ) / 4) * Real.log (N : ℝ) ^ (-E / 2) * sc := by
  set A := KcThm26.AY N k lam Y with hAdef
  set L := Real.log (N : ℝ) with hLdef
  set μ := min 1 (l / Mprod) with hμdef
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hNPpos : 0 < (N : ℝ) - Pm := by linarith
  have hratio1 : 1 ≤ ((N : ℝ) - Pm) / l := by rw [one_le_div hl]; exact hPmN
  set K : ℕ := ⌊((N : ℝ) - Pm) / l⌋₊ with hKdef
  have hK1 : 1 ≤ K := Nat.le_floor hratio1
  set J : ℕ := Nat.log 2 K with hJdef
  have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ ((N : ℝ) - Pm) / l := by
    have h1 : 2 ^ J ≤ K := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have h2J1_gt : ((N : ℝ) - Pm) / l < ((2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 : K < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have h2 : ((N : ℝ) - Pm) / l < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (K : ℝ) + 1 ≤ ((2 ^ (J + 1) : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ 2 ^ (J + 1) by omega)
    linarith
  -- every `a ∈ A` has `nuY a ≤ 1`
  have hnu_le_one : ∀ a ∈ A, KcThm114.nuY N k lam T Y a ≤ 1 := by
    intro a _
    unfold KcThm114.nuY
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => varpi_nonneg N k lam hV b)) ?_
    exact sum_varpi_le_one hadm A (fun b hb => (Finset.mem_filter.mp hb).2) hV
  -- dyadic buckets `U r` for `r ∈ range (J + 1)`
  let U : ℕ → Finset ℕ := fun r =>
    if r < J then
      A.filter (fun a => (2 : ℝ) ^ (-((r : ℤ) + 1)) < KcThm114.nuY N k lam T Y a ∧
        KcThm114.nuY N k lam T Y a ≤ (2 : ℝ) ^ (-(r : ℤ)))
    else
      A.filter (fun a => KcThm114.nuY N k lam T Y a ≤ (2 : ℝ) ^ (-(J : ℤ)))
  have hU_sub : ∀ r ∈ Finset.range (J + 1), U r ⊆ A := by
    intro r _
    dsimp only [U]
    split_ifs <;> exact Finset.filter_subset _ _
  -- every `a ∈ A` lies in a unique bucket `r ∈ range (J + 1)`
  have hU_part : ∀ a ∈ A, (∑ r ∈ Finset.range (J + 1), if a ∈ U r then (1 : ℂ) else 0) = 1 := by
    intro a ha
    set v := KcThm114.nuY N k lam T Y a with hv
    have hv1 : v ≤ 1 := hnu_le_one a ha
    by_cases hvJ : v ≤ (2 : ℝ) ^ (-(J : ℤ))
    · rw [Finset.sum_eq_single J]
      · have : a ∈ U J := by
          simp only [U, lt_irrefl J, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨ha, hvJ⟩
        rw [if_pos this]
      · intro r hr hrJ
        have hlt : r < J := by have := Finset.mem_range.mp hr; omega
        rw [if_neg]
        intro hmem
        simp only [U, hlt, ↓reduceIte] at hmem
        have hgt := (Finset.mem_filter.mp hmem).2.1
        have hmono : (2 : ℝ) ^ (-(J : ℤ)) ≤ (2 : ℝ) ^ (-((r : ℤ) + 1)) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      · intro hJmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self J)) hJmem
    · push Not at hvJ
      -- find the unique `r < J` with `2^(-(r+1)) < v ≤ 2^(-r)`
      have hex : ∃ r : ℕ, r < J ∧ (2 : ℝ) ^ (-((r : ℤ) + 1)) < v ∧ v ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
        set S : Finset ℕ := (Finset.range J).filter (fun r : ℕ => (2 : ℝ) ^ (-((r : ℤ) + 1)) < v)
        have hSne : S.Nonempty := by
          have hJpos : 0 < J := by
            by_contra h0
            have : J = 0 := by omega
            rw [this] at hvJ
            simp at hvJ
            linarith
          refine ⟨J - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
          have heq : (2 : ℝ) ^ (-(((J - 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-(J : ℤ)) := by
            congr 1; omega
          linarith
        set r₀ : ℕ := S.min' hSne
        have hr₀S : r₀ ∈ S := S.min'_mem hSne
        have hr₀J : r₀ < J := Finset.mem_range.mp (Finset.mem_filter.mp hr₀S).1
        have hr₀gt : (2 : ℝ) ^ (-((r₀ : ℤ) + 1)) < v := (Finset.mem_filter.mp hr₀S).2
        refine ⟨r₀, hr₀J, hr₀gt, ?_⟩
        rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
        · rw [h0]; simpa using hv1
        · by_contra hgt
          push Not at hgt
          have hmem : r₀ - 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have heq : (2 : ℝ) ^ (-(((r₀ - 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-(r₀ : ℤ)) := by
              congr 1; omega
            linarith
          have hle := S.min'_le (r₀ - 1) hmem
          omega
      obtain ⟨r₀, hr₀J, hr₀1, hr₀2⟩ := hex
      rw [Finset.sum_eq_single r₀]
      · have : a ∈ U r₀ := by
          simp only [U, hr₀J, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨ha, hr₀1, hr₀2⟩
        rw [if_pos this]
      · intro r hr hne
        rw [if_neg]
        intro hmem
        by_cases hrJ : r < J
        · simp only [U, hrJ, ↓reduceIte] at hmem
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hmem
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hmono : (2 : ℝ) ^ (-(r₀ : ℤ)) ≤ (2 : ℝ) ^ (-((r : ℤ) + 1)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            linarith
          · have hmono : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-((r₀ : ℤ) + 1)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            linarith
        · simp only [U, hrJ, ↓reduceIte] at hmem
          have h2 := (Finset.mem_filter.mp hmem).2
          linarith
      · intro hrmem; exact absurd (Finset.mem_range.mpr (by omega)) hrmem
  -- split `SYT ... h` into the sum over buckets `r ∈ range (J + 1)`
  have hsplit : ∑ q ∈ Finset.Icc 1 N,
      c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β h T Y (q : ℤ) =
      ∑ r ∈ Finset.range (J + 1), ∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
          (fun a => if a ∈ U r then h a else 0) T Y (q : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold KcThm114.SYT
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (∑ r ∈ Finset.range (J + 1),
        ((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * (if a ∈ U r then h a else 0) * α m * β n) =
        (∑ r ∈ Finset.range (J + 1), if a ∈ U r then (1 : ℂ) else 0) *
          (((KcThm26.bump0 ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [h1, hU_part a ha, one_mul]
  -- bound each bucket `r ∈ range (J + 1)`
  have hbuck : ∀ r ∈ Finset.range (J + 1),
      ‖∑ q ∈ Finset.Icc 1 N,
          c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
            (fun a => if a ∈ U r then h a else 0) T Y (q : ℤ)‖ ≤
        6 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * sc * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := by
    intro r hr
    have hrJ : r ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨zs, hcov, hcard1, hcard2⟩ :=
      window_cover N k lam hadm hV Pm l hl (by linarith) T Y hT hY (U r) (hU_sub r hr)
    -- `zs.card ≤ 12 * 2^r`
    have hMz : (zs.card : ℝ) ≤ 12 * (2 : ℝ) ^ r := by
      by_cases hlt : r < J
      · have hν : (0 : ℝ) < (2 : ℝ) ^ (-((r : ℤ) + 1)) := by positivity
        have hνU : ∀ a ∈ U r, (2 : ℝ) ^ (-((r : ℤ) + 1)) < KcThm114.nuY N k lam T Y a := by
          intro a ha
          simp only [U, hlt, ↓reduceIte] at ha
          exact (Finset.mem_filter.mp ha).2.1
        have h6 := hcard2 ((2 : ℝ) ^ (-((r : ℤ) + 1))) hν hνU
        have e : (2 : ℝ) ^ (-((r : ℤ) + 1)) = ((2 : ℝ) ^ (r + 1))⁻¹ := by
          rw [zpow_neg]; norm_cast
        rw [e, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h6
        rw [pow_succ] at h6
        linarith
      · have hr_eq : r = J := by omega
        subst hr_eq
        have h1 : 4 * ((N : ℝ) - Pm) / l + 1 ≤ 5 * (((N : ℝ) - Pm) / l) := by
          have : 4 * ((N : ℝ) - Pm) / l = 4 * (((N : ℝ) - Pm) / l) := by ring
          linarith
        have h2 : ((2 ^ (J + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ J := by
          push_cast; rw [pow_succ]; ring
        linarith
    -- square bound with `υ₁ = 2^(-r)`
    set υ₁ : ℝ := (2 : ℝ) ^ (-(r : ℤ)) with hυdef
    have hυ0 : 0 < υ₁ := by positivity
    have hυ1 : υ₁ ≤ 1 := by
      rw [hυdef]
      calc (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 := zpow_zero 2
    have hυ_ge : l / ((N : ℝ) - Pm) ≤ υ₁ := by
      rw [hυdef, zpow_neg, zpow_natCast, div_le_iff₀ hNPpos]
      have h2r : (2 : ℝ) ^ r ≤ ((2 ^ J : ℕ) : ℝ) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) hrJ
      have h2r' : (2 : ℝ) ^ r ≤ ((N : ℝ) - Pm) / l := le_trans h2r h2J_le
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [le_div_iff₀ hl] at h2r'
      calc l ≤ (((N : ℝ) - Pm) / (2 : ℝ) ^ r) := by rw [le_div_iff₀ hpos2]; linarith
        _ = ((2 : ℝ) ^ r)⁻¹ * ((N : ℝ) - Pm) := by field_simp
    have hd1' : L ^ (-(2 * d₁)) ≤ υ₁ * μ := by
      have h1 : L ^ (-(2 * d₁)) ≤ (l / ((N : ℝ) - Pm)) * μ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hNPpos]
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right hυ_ge hμ0.le)
    have hSq_r := hSq υ₁ hυ0 hυ1 hd1' (fun a => if a ∈ U r then h a else 0)
      (fun a => by split_ifs; exact hh a; simp)
      (fun a ha hgt => by
        rw [if_neg]
        intro haU
        by_cases hlt : r < J
        · simp only [U, hlt, ↓reduceIte] at haU
          linarith [(Finset.mem_filter.mp haU).2.2]
        · simp only [U, hlt, ↓reduceIte] at haU
          have : r = J := by omega
          subst this
          linarith [(Finset.mem_filter.mp haU).2])
    set Sbd : ℝ := Csq * Mprod * L ^ (-E) * Real.sqrt (υ₁ * μ) with hSbddef
    have hSbd0 : 0 ≤ Sbd := by positivity
    have hSq_r' : ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
          (fun a => if a ∈ U r then h a else 0) T Y q‖ ^ 2 ≤ Sbd * (Y : ℝ) := by
      refine hSq_r.trans (le_of_eq ?_)
      rw [hSbddef]; ring
    have hbc := bucket_cauchy N k lam I₁ I₂ α β h c T Y hY l hl hsqrt (U r) zs
      (12 * (2 : ℝ) ^ r) hMz (by positivity) hcov sc hsc Sbd hSbd0 hSq_r'
    refine hbc.trans (le_of_eq ?_)
    -- algebraic identity for the square root
    have htarget_nn : 0 ≤ 6 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod *
        μ ^ ((1 : ℝ) / 4) * L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := by positivity
    have hsq_eq : 3 * (12 * (2 : ℝ) ^ r) * l * Sbd =
        (6 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 := by
      rw [hSbddef]
      have h1 : (Real.sqrt Csq) ^ 2 = Csq := Real.sq_sqrt hCsq.le
      have h2 : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
      have h3 : (Real.sqrt Mprod) ^ 2 = Mprod := Real.sq_sqrt hMprod.le
      have h4 : (μ ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt μ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]; norm_num
      have h5 : (L ^ (-E / 2)) ^ 2 = L ^ (-E) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      have h6 : (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 = (2 : ℝ) ^ r * Real.sqrt υ₁ := by
        have h2pos : (0 : ℝ) < 2 := by norm_num
        rw [hυdef, zpow_neg, zpow_natCast, Real.sqrt_inv, Real.sqrt_eq_rpow]
        have hr1 : (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 = (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)),
            ← Real.rpow_mul h2pos.le]
          congr 1; push_cast; ring
        have hr2 : ((2 : ℝ) ^ r) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul h2pos.le]
          congr 1; ring
        have hr3 : (2 : ℝ) ^ r = (2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ ((r : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add h2pos]
          congr 1; ring
        rw [hr1, hr2, hr3]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / 2) := by positivity
        field_simp
      rw [Real.sqrt_mul hυ0.le μ]
      have hexp : (6 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 =
          36 * (Real.sqrt Csq) ^ 2 * (Real.sqrt l) ^ 2 * (Real.sqrt Mprod) ^ 2 *
            (μ ^ ((1 : ℝ) / 4)) ^ 2 * (L ^ (-E / 2)) ^ 2 * (((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r) ^ 2 := by
        ring
      rw [hexp, h1, h2, h3, h4, h5, h6]
      ring
    rw [hsq_eq, Real.sqrt_sq htarget_nn]
    ring
  -- sum over `r ∈ range (J + 1)`
  rw [hsplit]
  set P : ℝ := 6 * Real.sqrt Csq * Real.sqrt l * Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) *
    L ^ (-E / 2) * sc with hPdef
  have hP0 : 0 ≤ P := by have := hsc.1; positivity
  have hgeom := sum_two_quarter_pow_le J
  have h2J4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ J ≤ (((N : ℝ) - Pm) / l) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) J,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) (by simpa using h2J_le) (by norm_num)
  have hcomb : Real.sqrt l * (((N : ℝ) - Pm) / l) ^ ((1 : ℝ) / 4) =
      (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hNPpos.le hl.le, Real.mul_rpow hNPpos.le hl.le]
    have e : l ^ ((1 : ℝ) / 2) = l ^ ((1 : ℝ) / 4) * l ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hl]; norm_num
    have hl4 : 0 < l ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hl _
    rw [e]; field_simp
  calc ‖∑ r ∈ Finset.range (J + 1), ∑ q ∈ Finset.Icc 1 N,
          c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
            (fun a => if a ∈ U r then h a else 0) T Y (q : ℤ)‖
      ≤ ∑ r ∈ Finset.range (J + 1), ‖∑ q ∈ Finset.Icc 1 N,
          c q * KcThm114.SYT N k lam KcThm26.bump0 I₁ I₂ α β
            (fun a => if a ∈ U r then h a else 0) T Y (q : ℤ)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (J + 1), P * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r :=
        Finset.sum_le_sum hbuck
    _ = P * ∑ r ∈ Finset.range (J + 1), ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ P * (12 * ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ J) := mul_le_mul_of_nonneg_left hgeom hP0
    _ ≤ P * (12 * (((N : ℝ) - Pm) / l) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2J4 (by norm_num)) hP0
    _ = 72 * Real.sqrt Csq * (Real.sqrt l * (((N : ℝ) - Pm) / l) ^ ((1 : ℝ) / 4)) *
          Real.sqrt Mprod * μ ^ ((1 : ℝ) / 4) * L ^ (-E / 2) * sc := by rw [hPdef]; ring
    _ = _ := by rw [hcomb]

/-! ## All scales + Perron truncation at one `N` -/

set_option maxHeartbeats 2500000 in
/-- Combining all active scales at fixed `t` and `h`. -/
theorem all_scales_bound (N k : ℕ) (hk : 1 ≤ k) (lam : ℕ → ℝ) (hadm : Adm k lam)
    (hV : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ))
    (hsmall : ∀ a, KcThm26.InA N k lam a → (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4))
    (hN1 : 1 ≤ N) (ζ : ℝ) (M₁ M₂ x₁ x₂ y₁ y₂ : ℕ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hx₁ : M₁ ≤ x₁) (hy₁ : M₂ ≤ y₁)
    (β h c : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1) (t : ℝ)
    (Pm Pp l E d₁ Csq : ℝ) (hPm : 0 ≤ Pm) (hPpN : Pp ≤ (N : ℝ))
    (hl34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ l) (hlT : l ≤ Pp - Pm)
    (hCsq : 0 < Csq) (hLpos : 0 < Real.log (N : ℝ))
    (hd1 : Real.log (N : ℝ) ^ (-(2 * d₁)) * ((N : ℝ) - Pm) ≤
      min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) * l)
    (T : ℕ → ℝ × ℝ)
    (hT : ∀ a ∈ KcThm114.Aset N k lam, Pm ≤ (T a).1 ∧ (T a).2 ≤ Pp ∧ (T a).2 - (T a).1 = l)
    (sc : ℝ) (hsc : SigmaStarBd N c sc)
    (hSq : ∀ υ₁ : ℝ, 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
      ∀ h' : ℕ → ℂ, (∀ a, ‖h' a‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y →
      (∀ a ∈ KcThm26.AY N k lam Y, υ₁ < KcThm114.nuY N k lam T Y a → h' a = 0) →
      ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
          ‖KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
            (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h' T Y q‖ ^ 2 ≤
        Csq * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) *
          Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))) :
    ‖∑ m ∈ Finset.Ioc x₁ x₂, ∑ n ∈ Finset.Ioc y₁ y₂,
        ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
            (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
          h a * (nuc N ζ m * β n * c ((N - m * n) / a)) *
            ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
      (nScales N k lam : ℝ) *
        (72 * Real.sqrt Csq * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) *
          (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
          Real.log (N : ℝ) ^ (-E / 2) * sc) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hl : 0 < l := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hl34
  have hMprod : (0 : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  have hleN : ∀ a, KcThm26.InA N k lam a → a ≤ N := by
    intro a ha
    have h1 := hsmall a ha
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  -- pull out `(M₁ M₂)^(it)` of norm 1
  have htw : ∑ m ∈ Finset.Ioc x₁ x₂, ∑ n ∈ Finset.Ioc y₁ y₂,
      ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
          (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
        h a * (nuc N ζ m * β n * c ((N - m * n) / a)) *
          ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
      (((M₁ * M₂ : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))) *
        ∑ m ∈ Finset.Ioc x₁ x₂, ∑ n ∈ Finset.Ioc y₁ y₂,
          ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
              (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
            h a * twA N ζ x₁ x₂ M₁ t m * twB β M₂ t n * c ((N - m * n) / a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hm' := Finset.mem_Ioc.mp hm
    have hn' := Finset.mem_Ioc.mp hn
    have hm0 : 0 < m := by omega
    have hn0 : 0 < n := by omega
    rw [twA, if_pos hm', twB]
    have hpow := natDiv_cpow_mul hm0 hn0 hM₁ hM₂ t
    calc h a * (nuc N ζ m * β n * c ((N - m * n) / a)) * ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))
        = h a * (nuc N ζ m * β n * c ((N - m * n) / a)) *
            ((((m : ℂ) / (M₁ : ℂ)) ^ (Complex.I * (t : ℂ))) *
             (((n : ℂ) / (M₂ : ℂ)) ^ (Complex.I * (t : ℂ))) *
             (((M₁ * M₂ : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)))) := by rw [hpow]
      _ = _ := by ring
  rw [htw, norm_mul, norm_natCpow_It (M₁ * M₂) (Nat.mul_pos hM₁ hM₂) t, one_mul,
    scales_SYT_identity N k hk lam hleN (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
      (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h c T]
  refine (norm_sum_le _ _).trans ?_
  rw [nScales, ← Finset.sum_filter_add_sum_filter_not (Finset.range (Nat.log 2 N + 2))
    (fun j => (KcThm26.AY N k lam (2 ^ j)).Nonempty)]
  have hz : ∑ j ∈ (Finset.range (Nat.log 2 N + 2)).filter
      (fun j => ¬ (KcThm26.AY N k lam (2 ^ j)).Nonempty),
      ‖∑ q ∈ Finset.Icc 1 N,
        c q * KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
          (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h T (2 ^ j) (q : ℤ)‖ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hE : KcThm26.AY N k lam (2 ^ j) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hj).2
    have : ∀ q, KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
        (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h T (2 ^ j) q = 0 := by
      intro q; unfold KcThm114.SYT; rw [hE, Finset.sum_empty]
    simp [this]
  rw [hz, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨a₀, ha₀⟩ := (Finset.mem_filter.mp hj).2
  have ha₀Y : 2 ^ j ≤ a₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1).1
  have ha₀InA : KcThm26.InA N k lam a₀ := (Finset.mem_filter.mp ha₀).2
  have hYle : ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
    le_trans (by exact_mod_cast ha₀Y) (hsmall a₀ ha₀InA)
  have hsqrt : Real.sqrt (N : ℝ) ≤ 3 * l / ((2 ^ j : ℕ) : ℝ) := by
    have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hYpos, Real.sqrt_eq_rpow]
    calc (N : ℝ) ^ ((1 : ℝ) / 2) * ((2 ^ j : ℕ) : ℝ)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hYle (by positivity)
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ l := hl34
      _ ≤ 3 * l := by linarith
  have hTY : ∀ a ∈ KcThm26.AY N k lam (2 ^ j),
      Pm ≤ (T a).1 ∧ (T a).2 ≤ (N : ℝ) ∧ (T a).2 - (T a).1 = l := by
    intro a ha
    obtain ⟨haI, hInA⟩ := Finset.mem_filter.mp ha
    have haA : a ∈ KcThm114.Aset N k lam :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans Nat.one_le_two_pow (Finset.mem_Icc.mp haI).1,
        hleN a hInA⟩, hInA⟩
    obtain ⟨h1, h2, h3⟩ := hT a haA
    exact ⟨h1, le_trans h2 hPpN, h3⟩
  exact scale_bound_of_hSq N k lam hadm hV (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
    (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h c hh Pm l ((M₁ : ℝ) * (M₂ : ℝ)) E d₁ Csq hl
    (by linarith) hMprod hCsq hLpos hd1 T (2 ^ j) Nat.one_le_two_pow hTY hsqrt sc hsc
    (fun υ₁ hυ0 hυ1 hd h' hh' hsupp => hSq υ₁ hυ0 hυ1 hd h' hh' (2 ^ j) Nat.one_le_two_pow hsupp)

/-! ## Asymptotic conditions and `Lem1019AtStmt` -/

theorem lem1019_asym (k : ℕ) (θ₂ C δ Z : ℝ) (hθ₂1 : θ₂ < 1) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧ 16 ≤ N ∧
      2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ ≤ min (1 / 4) (δ / 2) * Real.log (N : ℝ) ∧
      3 + (Z + 4 * (k : ℝ) + 40 + 1) * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      3 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ (Z / 4) ≤ (N : ℝ) ^ (δ / 2) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmin : 0 < min ((1 : ℝ) / 4) (δ / 2) := lt_min (by norm_num) (by positivity)
  have e1 : ∀ᶠ N : ℕ in atTop, Real.exp 1 + 3 ≤ Real.log (N : ℝ) :=
    hL.eventually (eventually_ge_atTop (Real.exp 1 + 3))
  have e2 : ∀ᶠ N : ℕ in atTop,
      2 * (k : ℝ) * Real.log (N : ℝ) ^ θ₂ ≤ min (1 / 4) (δ / 2) * Real.log (N : ℝ) :=
    hL.eventually (by
      have ht := (tendsto_rpow_atTop (show 0 < 1 - θ₂ by linarith)).eventually_ge_atTop
        ((2 * ((k : ℝ) + 1)) / min (1 / 4) (δ / 2))
      filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hsplit : x = x ^ θ₂ * x ^ (1 - θ₂) := by rw [← Real.rpow_add hx0]; simp
      have hxp : 0 ≤ x ^ θ₂ := Real.rpow_nonneg hx0.le _
      have h1 : 2 * (k : ℝ) * x ^ θ₂ ≤ 2 * ((k : ℝ) + 1) * x ^ θ₂ := by nlinarith
      have h2 : (2 * ((k : ℝ) + 1)) / min (1 / 4) (δ / 2) * x ^ θ₂ ≤ x ^ (1 - θ₂) * x ^ θ₂ :=
        mul_le_mul_of_nonneg_right hx hxp
      rw [div_mul_eq_mul_div, div_le_iff₀ hmin] at h2
      have h3 : min (1 / 4) (δ / 2) * x = x ^ (1 - θ₂) * x ^ θ₂ * min (1 / 4) (δ / 2) := by
        conv_lhs => rw [hsplit]
        ring
      show 2 * (k : ℝ) * x ^ θ₂ ≤ min (1 / 4) (δ / 2) * x
      linarith)
  have e3 : ∀ᶠ N : ℕ in atTop,
      3 + (Z + 4 * (k : ℝ) + 40 + 1) * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
    hL.eventually (by
      set W : ℝ := Z + 4 * (k : ℝ) + 40 + 1
      have hW : 0 < |W| + 1 := by positivity
      have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (2 * (|W| + 1)) by positivity)
      filter_upwards [h, eventually_ge_atTop (6 : ℝ)] with x hx hx6
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos (by linarith : (0 : ℝ) < x)] at hx
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hl : Real.log x ≤ 1 / (2 * (|W| + 1)) * x := le_trans (le_abs_self _) hx
      have hWle : W ≤ |W| + 1 := by linarith [le_abs_self W]
      have h1 : W * Real.log x ≤ (|W| + 1) * Real.log x := mul_le_mul_of_nonneg_right hWle hlog0
      have h2 : (|W| + 1) * Real.log x ≤ (|W| + 1) * (1 / (2 * (|W| + 1)) * x) :=
        mul_le_mul_of_nonneg_left hl hW.le
      have h3 : (|W| + 1) * (1 / (2 * (|W| + 1)) * x) = x / 2 := by field_simp
      show 3 + W * Real.log x ≤ x
      linarith)
  have e4 : ∀ᶠ N : ℕ in atTop, 3 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ (Z / 4) ≤ (N : ℝ) ^ (δ / 2) := by
    have h := (isLittleO_log_rpow_rpow_atTop (Z / 4) (show 0 < δ / 2 by positivity)).bound
      (show (0 : ℝ) < 1 / (3 * (2 : ℝ) ^ k) by positivity)
    have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
    filter_upwards [h2] with N ⟨hN, hN1⟩
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hN
    have h3k : (0 : ℝ) < 3 * (2 : ℝ) ^ k := by positivity
    calc 3 * (2 : ℝ) ^ k * Real.log (N : ℝ) ^ (Z / 4)
        ≤ 3 * (2 : ℝ) ^ k * (1 / (3 * (2 : ℝ) ^ k) * (N : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hN h3k.le
      _ = (N : ℝ) ^ (δ / 2) := by field_simp
  have e5 := eventually_ge_atTop (16 : ℕ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ N hN
  try simp only [Function.comp] at h1 h2 h3
  have hL3 : 3 ≤ Real.log (N : ℝ) := by linarith [Real.exp_pos 1]
  have hlogL : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  exact ⟨hL3, hlogL, h5, h2, h3, h4⟩

set_option maxHeartbeats 3000000 in
/-- **Single-`N` Lemma 10.19** (`KcSec10.Lem1019AtStmt`). -/
theorem lem1019At : Lem1019AtStmt := by
  intro θ₂ C E δ Z d₁ hθ₂ hθ₂' hC hE hδ hZ hd₁ k hk B hB2 Csq hCsq
  obtain ⟨N₀, hN₀⟩ := lem1019_asym k θ₂ C δ Z (by linarith) hδ
  set TpExp : ℝ := Z + 4 * (k : ℝ) + 40 with hTpExp
  have hTpExp_pos : 0 < TpExp := by rw [hTpExp]; positivity
  set C' : ℝ := max (2 ^ k * (TpExp + 3) * (72 * Real.sqrt Csq)) 8 with hC'def
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C', hC'pos, N₀, ?_⟩
  intro N hN lam hfam hVlow ζ M₁ M₂ x₁ x₂ y₁ y₂ hM₁ hM₂ hMprod hx₁ hx₂ hy₁ hy₂ β hβ
    Pm Pp l T hPm hPmPp hPpN hl34 hlT hd1 hT hSq I hIT c sc hc hsc
  obtain ⟨hL3, hlogL, hN16, hΛbd, hLL, hNδ⟩ := hN₀ N hN
  set L := Real.log (N : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogL0 : 0 ≤ Real.log L := by linarith
  obtain ⟨hfam1, hfamk, hfam7⟩ := hfam
  have hlam1 : 0 < lam 1 := by
    have : 0 < B * Real.log L := by positivity
    linarith
  have hadm : Adm k lam := ⟨hlam1, hfam7⟩
  have hVpos_i : ∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) :=
    fun i => lt_of_lt_of_le (by norm_num) (hVlow i)
  have hVge : ((1 : ℝ) / 2) ^ k ≤ KcThm26.Vmass N k lam := by
    unfold KcThm26.Vmass
    calc ((1 : ℝ) / 2) ^ k = ∏ _i : Fin k, ((1 : ℝ) / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hVlow i)
  have hVpos : 0 < KcThm26.Vmass N k lam := lt_of_lt_of_le (by positivity) hVge
  have hinvV : 1 / KcThm26.Vmass N k lam ≤ (2 : ℝ) ^ k := by
    rw [div_le_iff₀ hVpos]
    have h2 : (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ k := h2.symm
      _ ≤ (2 : ℝ) ^ k * KcThm26.Vmass N k lam := mul_le_mul_of_nonneg_left hVge (by positivity)
  have hM1ge1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow hNr hδ.le) hM₁
    exact_mod_cast this
  have hM2ge1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ M₂ := le_trans (Real.one_le_rpow hNr hδ.le) hM₂
    exact_mod_cast this
  -- bound on `a` and `|Aset|`
  have hsumlam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * L ^ θ₂ := by
    have hle : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ L ^ θ₂ := by
      intro i
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
      · have h1 := lam_mono hadm ((i : ℕ) + 1) k (by omega) h le_rfl
        have h2 := lam_pos hadm ((i : ℕ) + 1) (by omega) (by omega)
        linarith
      · have : (i : ℕ) + 1 = k := by omega
        rw [this]; exact hfamk
    calc ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ ∑ _i : Fin k, L ^ θ₂ :=
          Finset.sum_le_sum fun i _ => hle i
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexpN : ∀ s : ℝ, Real.exp (s * L) = (N : ℝ) ^ s := fun s => by
    rw [Real.rpow_def_of_pos hNpos, hLdef]; ring_nf
  have ha_le : ∀ a, KcThm26.InA N k lam a → (a : ℝ) ≤ (N : ℝ) ^ (min ((1 : ℝ) / 4) (δ / 2)) := by
    intro a ha
    rw [← hexpN]
    refine le_trans (le_exp_Lam hadm ha) (Real.exp_le_exp.mpr ?_)
    linarith
  have hsmall : ∀ a, KcThm26.InA N k lam a → (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := fun a ha =>
    le_trans (ha_le a ha) (Real.rpow_le_rpow_of_exponent_le hNr (min_le_left _ _))
  have hcard : ((KcThm114.Aset N k lam).card : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
    have hsub : KcThm114.Aset N k lam ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ (δ / 2)⌋₊ := by
      intro a ha
      have h := Finset.mem_filter.mp ha
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h.1).1, Nat.le_floor ?_⟩
      exact le_trans (ha_le a h.2) (Real.rpow_le_rpow_of_exponent_le hNr (min_le_right _ _))
    calc ((KcThm114.Aset N k lam).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊(N : ℝ) ^ (δ / 2)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (N : ℝ) ^ (δ / 2) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
  -- set up `perron_weighted` on the triples `(m, n, a)` with `mn ∈ T a`
  have hhi : ∀ a : ℕ, ∃ α β : ℝ, 1 / 2 ≤ α ∧ α ≤ β ∧ β ≤ (N : ℝ) ∧
      (∀ v : ℕ, 1 ≤ v → v < N → ((α < (v : ℝ) ∧ (v : ℝ) < β) ↔ ((I a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (I a).2))) ∧
      (∀ v : ℕ, (v : ℝ) ≠ α ∧ (v : ℝ) ≠ β) :=
    fun a => halfint_endpoints N hN1 (I a).1 (I a).2
  choose α₀ β₀ hα1 hαβ hβN hiff hne using hhi
  set s := (Finset.Ioc x₁ x₂ ×ˢ Finset.Ioc y₁ y₂ ×ˢ KcThm114.Aset N k lam).filter
    (fun p : ℕ × ℕ × ℕ => p.1 * p.2.1 < N ∧ p.2.2 ∣ N - p.1 * p.2.1 ∧
      (T p.2.2).1 ≤ ((p.1 * p.2.1 : ℕ) : ℝ) ∧ ((p.1 * p.2.1 : ℕ) : ℝ) ≤ (T p.2.2).2) with hsdef
  set F : ℕ × ℕ × ℕ → ℂ := fun p =>
    nuc N ζ p.1 * β p.2.1 * c ((N - p.1 * p.2.1) / p.2.2) with hFdef
  set ℓ : ℝ := Real.log (2 * (N : ℝ)) with hℓdef
  have hℓpos : 0 < ℓ := Real.log_pos (by linarith)
  have hℓαβ : ∀ a : ℕ, Real.log (β₀ a) - Real.log (α₀ a) ≤ ℓ := by
    intro a
    have h1 : Real.log (β₀ a) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith [hα1 a, hαβ a]) (hβN a)
    have h2 : Real.log (1 / 2) ≤ Real.log (α₀ a) := Real.log_le_log (by norm_num) (hα1 a)
    rw [hℓdef, Real.log_mul (by norm_num) (by linarith)]
    rw [one_div, Real.log_inv] at h2
    linarith
  have hvpos : ∀ p ∈ s, 0 < p.1 * p.2.1 := by
    intro p hp
    have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp2 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1
    have hm1 := (Finset.mem_Ioc.mp hp1).1
    have hn1 := (Finset.mem_Ioc.mp hp2).1
    exact Nat.mul_pos (by omega) (by omega)
  set Tp : ℝ := L ^ TpExp with hTpdef
  have hTp_pos : 0 < Tp := Real.rpow_pos_of_pos hLpos _
  set Bmain : ℝ := (nScales N k lam : ℝ) *
    (72 * Real.sqrt Csq * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
      Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) *
      (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
      L ^ (-E / 2) * sc) with hBmain
  have hBnd : ∀ t : ℝ, |t| ≤ Tp → ∀ h : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      ‖∑ p ∈ s, h p.2.2 * F p * ((p.1 * p.2.1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤ Bmain := by
    intro t ht h hh
    have hsum_eq : ∑ p ∈ s, h p.2.2 * F p * ((p.1 * p.2.1 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
        ∑ m ∈ Finset.Ioc x₁ x₂, ∑ n ∈ Finset.Ioc y₁ y₂,
          ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
              (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
            h a * (nuc N ζ m * β n * c ((N - m * n) / a)) *
              ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
      rw [hsdef, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_filter]
    rw [hsum_eq]
    exact all_scales_bound N k hk lam hadm hVpos_i hsmall hN1 ζ M₁ M₂ x₁ x₂ y₁ y₂ hM1ge1 hM2ge1
      hx₁ hy₁ β h c hh t Pm Pp l E d₁ Csq hPm hPpN hl34 hlT hCsq hLpos hd1 T hT sc hsc
      (fun υ₁ hυ0 hυ1 hd h' hh' Y hY hsupp => hSq υ₁ hυ0 hυ1 hd t ht h' hh' Y hY hsupp)
  have hP := perron_weighted s (fun p => p.1 * p.2.1) (fun p => p.2.2) F α₀ β₀
    (fun a => by linarith [hα1 a]) hαβ ℓ hℓpos hℓαβ hvpos (fun p _ => (hne p.2.2 _).1)
    (fun p _ => (hne p.2.2 _).2) Tp Bmain hTp_pos hBnd
  -- rewrite `BilSum` in terms of the left side of `perron_weighted`
  have hBil : BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I =
      (∑ p ∈ s, if α₀ p.2.2 < ((p.1 * p.2.1 : ℕ) : ℝ) ∧ ((p.1 * p.2.1 : ℕ) : ℝ) < β₀ p.2.2
        then F p else 0) / (KcThm26.Vmass N k lam : ℂ) := by
    unfold BilSum
    rw [hsdef, Finset.sum_filter, Finset.sum_product, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_product, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hm1 := (Finset.mem_Ioc.mp hm).1
    have hn1 := (Finset.mem_Ioc.mp hn).1
    have hmn1 : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    by_cases h1 : m * n < N ∧ a ∣ N - m * n ∧ (I a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (I a).2
    · obtain ⟨hlt, hdvd, hI1, hI2⟩ := h1
      obtain ⟨hIT1, hIT2⟩ := hIT a ha
      have hTa : (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2 :=
        ⟨le_trans hIT1 hI1, le_trans hI2 hIT2⟩
      have hαβ' := (hiff a (m * n) hmn1 hlt).mpr ⟨hI1, hI2⟩
      rw [if_pos ⟨hlt, hdvd, hI1, hI2⟩, if_pos ⟨hlt, hdvd, hTa.1, hTa.2⟩, if_pos hαβ', hFdef]
    · rw [if_neg h1]
      by_cases h2 : m * n < N ∧ a ∣ N - m * n ∧ (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2
      · rw [if_pos h2]
        have hnotI : ¬ ((I a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (I a).2) :=
          fun hI => h1 ⟨h2.1, h2.2.1, hI.1, hI.2⟩
        rw [if_neg (fun hαβ' => hnotI ((hiff a (m * n) hmn1 h2.1).mp hαβ')), zero_div]
      · rw [if_neg h2, zero_div]
  -- bound the Perron error by `err_triple_bound`
  set M := max 1 (Tp * ℓ) with hMdef
  set D := 2 + Real.log M with hDdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hD0 : 0 ≤ D := by rw [hDdef]; linarith [Real.log_nonneg hM1]
  have hlogM : Real.log M ≤ Real.log 2 + (TpExp + 1) * Real.log L := by
    have hlog2N : ℓ ≤ 2 * L := by
      rw [hℓdef, Real.log_mul (by norm_num) (by linarith), hLdef]
      have := Real.log_two_lt_d9
      linarith
    have hTl : Tp * ℓ ≤ 2 * L ^ (TpExp + 1) := by
      have : L ^ (TpExp + 1) = Tp * L := by rw [hTpdef, Real.rpow_add hLpos, Real.rpow_one]
      rw [this]; nlinarith [hTp_pos.le]
    have hMle : M ≤ 2 * L ^ (TpExp + 1) := by
      rw [hMdef]
      refine max_le ?_ hTl
      have : 1 ≤ L ^ (TpExp + 1) := Real.one_le_rpow hL1 (by linarith)
      linarith
    calc Real.log M ≤ Real.log (2 * L ^ (TpExp + 1)) := Real.log_le_log (by linarith) hMle
      _ = Real.log 2 + (TpExp + 1) * Real.log L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos]
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hDL : D ≤ L := by rw [hDdef]; linarith
  have hmain1 : 1 + Real.log M ≤ (TpExp + 3) * Real.log L := by nlinarith
  set τ : ℝ := L ^ (-(TpExp / 2)) with hτdef
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hττ : τ * τ * Tp = 1 := by
    rw [hτdef, hTpdef, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    have : -(TpExp / 2) + -(TpExp / 2) + TpExp = 0 := by ring
    rw [this, Real.rpow_zero]
  have herr_sum : ∑ p ∈ s, ‖F p‖ * min D
      (1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / α₀ p.2.2)|) +
        1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / β₀ p.2.2)|)) ≤
      L ^ C * (D * (6 * τ * (N : ℝ) * KcThm26.Vmass N k lam + 2 * (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) +
        τ * ((M₁ : ℝ) * (M₂ : ℝ) * KcThm26.Vmass N k lam + (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) := by
    have hAs : ∀ a ∈ KcThm114.Aset N k lam, 1 ≤ a ∧ Nat.Coprime a N := fun a ha => by
      have h := Finset.mem_filter.mp ha
      exact ⟨(Finset.mem_Icc.mp h.1).1, coprime_N hadm h.2⟩
    have hW := sum_inv_le_V hadm (KcThm114.Aset N k lam) (fun a ha => (Finset.mem_filter.mp ha).2)
    have hET := err_triple_bound N (KcThm114.Aset N k lam) hAs (KcThm26.Vmass N k lam) hW
      M₁ M₂ x₁ x₂ y₁ y₂ hM1ge1 hx₁ hx₂ hy₁ hy₂ α₀ β₀
      (fun a => ⟨by linarith [hα1 a], le_trans (hαβ a) (hβN a)⟩)
      (fun a => ⟨by linarith [hα1 a, hαβ a], hβN a⟩) Tp τ D hTp_pos hττ hτ0 hτ1 hD0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hET (by positivity))
    rw [hsdef, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc x₁ x₂) (fun m => Nat.Coprime m N)]
    have hnc : (∑ m ∈ (Finset.Ioc x₁ x₂).filter (fun m => ¬ Nat.Coprime m N),
        ∑ y ∈ Finset.Ioc y₁ y₂ ×ˢ KcThm114.Aset N k lam,
          if m * y.1 < N ∧ y.2 ∣ N - m * y.1 ∧ (T y.2).1 ≤ ((m * y.1 : ℕ) : ℝ) ∧
              ((m * y.1 : ℕ) : ℝ) ≤ (T y.2).2 then
            ‖F (m, y)‖ * min D
              (1 / (Real.pi * Tp * |Real.log (((m * y.1 : ℕ) : ℝ) / α₀ y.2)|) +
                1 / (Real.pi * Tp * |Real.log (((m * y.1 : ℕ) : ℝ) / β₀ y.2)|)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun y _ => ?_
      split_ifs
      · simp [hFdef, nuc_eq_zero_of_not_coprime' (Finset.mem_filter.mp hm).2]
      · rfl
    rw [hnc, add_zero]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    set e := 1 / (Real.pi * Tp * |Real.log (((m * n : ℕ) : ℝ) / α₀ a)|) +
      1 / (Real.pi * Tp * |Real.log (((m * n : ℕ) : ℝ) / β₀ a)|)
    have hmin0 : 0 ≤ min D e := le_min hD0 (by positivity)
    have hFn : ‖F (m, n, a)‖ ≤ L ^ C := by
      rw [hFdef, norm_mul, norm_mul]
      calc ‖nuc N ζ m‖ * ‖β n‖ * ‖c ((N - m * n) / a)‖
          ≤ 1 * L ^ C * 1 := by
            refine mul_le_mul (mul_le_mul (norm_nuc_le' N ζ m) (hβ n) (norm_nonneg _) zero_le_one)
              (hc _) (norm_nonneg _) (by positivity)
        _ = L ^ C := by ring
    split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_right hFn hmin0
    · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
    · exact mul_nonneg (by positivity) hmin0
    all_goals first | exact le_rfl | simp | positivity
  -- numerical cleanup for the error term
  have hErrNum : L ^ C * (D * (6 * τ * (N : ℝ) * KcThm26.Vmass N k lam +
        2 * (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) +
      τ * ((M₁ : ℝ) * (M₂ : ℝ) * KcThm26.Vmass N k lam +
        (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) / KcThm26.Vmass N k lam ≤
      8 * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) := by
    have hM1N : (M₁ : ℝ) * (N : ℝ) ^ δ ≤ (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hM₂ (by positivity)) hMprod
    have hNδ_split : (N : ℝ) ^ δ = (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hMA : (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ) * (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) := by
      have h1 : ((KcThm114.Aset N k lam).card : ℝ) * (N : ℝ) ^ (δ / 2) ≤ (N : ℝ) ^ δ := by
        rw [hNδ_split]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      calc (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ) * (N : ℝ) ^ (δ / 2)
          = (M₁ : ℝ) * (((KcThm114.Aset N k lam).card : ℝ) * (N : ℝ) ^ (δ / 2)) := by ring
        _ ≤ (M₁ : ℝ) * (N : ℝ) ^ δ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (N : ℝ) := hM1N
    -- first part (with `Vmass`)
    have hτL : L ^ C * L * τ ≤ L ^ (C + 9 / 2 - Z / 4) := by
      rw [hτdef]
      have e : L ^ C * L * L ^ (-(TpExp / 2)) = L ^ (C + 1 - TpExp / 2) := by
        conv_lhs => rw [show L ^ C * L * L ^ (-(TpExp / 2)) =
          L ^ C * L ^ (1 : ℝ) * L ^ (-(TpExp / 2)) by rw [Real.rpow_one]]
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 1; try ring_nf
      rw [e]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      rw [hTpExp]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hpart1 : L ^ C * (6 * D * τ * (N : ℝ) + τ * ((M₁ : ℝ) * (M₂ : ℝ))) ≤
        7 * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) := by
      have h6D : 6 * D + 1 ≤ 7 * L := by linarith
      calc L ^ C * (6 * D * τ * (N : ℝ) + τ * ((M₁ : ℝ) * (M₂ : ℝ)))
          ≤ L ^ C * (6 * D * τ * (N : ℝ) + τ * (N : ℝ)) := by gcongr
        _ = L ^ C * ((6 * D + 1) * τ * (N : ℝ)) := by ring
        _ ≤ L ^ C * ((7 * L) * τ * (N : ℝ)) := by gcongr
        _ = 7 * ((N : ℝ) * (L ^ C * L * τ)) := by ring
        _ ≤ 7 * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) := by gcongr
    -- second part (with `M₁ * |Aset| / Vmass`)
    have hpart2 : (2 : ℝ) ^ k * (L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) ≤
        (N : ℝ) * L ^ (C + 9 / 2 - Z / 4) := by
      have h2D : 2 * D + τ ≤ 3 * L := by linarith
      have hL19 : L ^ C * L ≤ L ^ (C + 9 / 2 - Z / 4) * L ^ (Z / 4) := by
        rw [← Real.rpow_add hLpos]
        conv_lhs => rw [show L ^ C * L = L ^ (C + 1) by rw [Real.rpow_add hLpos, Real.rpow_one]]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hkey : (2 : ℝ) ^ k * (L ^ C * ((3 * L) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) ≤
          (N : ℝ) * L ^ (C + 9 / 2 - Z / 4) := by
        have hLZ : 0 < L ^ (Z / 4) := Real.rpow_pos_of_pos hLpos _
        have h1 : (2 : ℝ) ^ k * (L ^ C * ((3 * L) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) ≤
            (3 * (2 : ℝ) ^ k * L ^ (Z / 4)) * (((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) *
              L ^ (C + 9 / 2 - Z / 4)) := by
          have : (2 : ℝ) ^ k * (L ^ C * ((3 * L) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) =
              3 * (2 : ℝ) ^ k * (L ^ C * L) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) := by ring
          rw [this]
          have h2 := mul_le_mul_of_nonneg_left hL19 (by positivity : (0 : ℝ) ≤ 3 * (2 : ℝ) ^ k)
          have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))
          linarith
        refine h1.trans ?_
        calc (3 * (2 : ℝ) ^ k * L ^ (Z / 4)) * (((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) *
              L ^ (C + 9 / 2 - Z / 4))
            ≤ (N : ℝ) ^ (δ / 2) * (((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) *
                L ^ (C + 9 / 2 - Z / 4)) := by gcongr
          _ = ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ) * (N : ℝ) ^ (δ / 2)) *
                L ^ (C + 9 / 2 - Z / 4) := by ring
          _ ≤ (N : ℝ) * L ^ (C + 9 / 2 - Z / 4) := by gcongr
      calc (2 : ℝ) ^ k * (L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))))
          ≤ (2 : ℝ) ^ k * (L ^ C * ((3 * L) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) := by gcongr
        _ ≤ _ := hkey
    rw [div_le_iff₀ hVpos]
    have hV2 : 1 ≤ KcThm26.Vmass N k lam * (2 : ℝ) ^ k := by
      rw [div_le_iff₀ hVpos] at hinvV; linarith
    have heq : L ^ C * (D * (6 * τ * (N : ℝ) * KcThm26.Vmass N k lam +
          2 * (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)) +
        τ * ((M₁ : ℝ) * (M₂ : ℝ) * KcThm26.Vmass N k lam +
          (M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) =
        L ^ C * (6 * D * τ * (N : ℝ) + τ * ((M₁ : ℝ) * (M₂ : ℝ))) * KcThm26.Vmass N k lam +
        L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) := by ring
    rw [heq]
    have h2' : L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) ≤
        ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) * KcThm26.Vmass N k lam := by
      have hnn : 0 ≤ L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))) := by positivity
      calc L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))
          ≤ (KcThm26.Vmass N k lam * (2 : ℝ) ^ k) *
              (L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ)))) := by nlinarith
        _ = ((2 : ℝ) ^ k * (L ^ C * ((2 * D + τ) * ((M₁ : ℝ) * ((KcThm114.Aset N k lam).card : ℝ))))) *
              KcThm26.Vmass N k lam := by ring
        _ ≤ ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) * KcThm26.Vmass N k lam :=
            mul_le_mul_of_nonneg_right hpart2 hVpos.le
    have h1' := mul_le_mul_of_nonneg_right hpart1 hVpos.le
    linarith
  -- combine main term and error term
  rw [hBil, norm_div, Complex.norm_real, Real.norm_of_nonneg hVpos.le]
  have hBmain0 : 0 ≤ Bmain := by
    have := hsc.1
    have : 0 ≤ (N : ℝ) - Pm := by linarith
    have : 0 ≤ l := le_trans (by positivity) hl34
    have : 0 ≤ min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) := le_min zero_le_one (by positivity)
    rw [hBmain]; positivity
  have hmain_bound : (1 + Real.log M) * Bmain / KcThm26.Vmass N k lam ≤
      C' * ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
        L ^ (-E / 2) * sc * Real.log L) := by
    have h1 : (1 + Real.log M) * Bmain / KcThm26.Vmass N k lam ≤
        ((TpExp + 3) * Real.log L) * Bmain * (1 / KcThm26.Vmass N k lam) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmain1 hBmain0) hVpos.le
    refine h1.trans ?_
    have h2 : ((TpExp + 3) * Real.log L) * Bmain * (1 / KcThm26.Vmass N k lam) ≤
        ((TpExp + 3) * Real.log L) * Bmain * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hinvV (by positivity)
    refine h2.trans ?_
    have hC1 : (2 : ℝ) ^ k * (TpExp + 3) * (72 * Real.sqrt Csq) ≤ C' := le_max_left _ _
    have hcore0 : 0 ≤ (nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
        L ^ (-E / 2) * sc * Real.log L := by
      have := hsc.1
      have : 0 ≤ (N : ℝ) - Pm := by linarith
      have : 0 ≤ l := le_trans (by positivity) hl34
      have : 0 ≤ min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) := le_min zero_le_one (by positivity)
      positivity
    calc ((TpExp + 3) * Real.log L) * Bmain * (2 : ℝ) ^ k
        = ((2 : ℝ) ^ k * (TpExp + 3) * (72 * Real.sqrt Csq)) *
            ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) *
              (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
              L ^ (-E / 2) * sc * Real.log L) := by rw [hBmain]; ring
      _ ≤ C' * ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) *
            (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
            L ^ (-E / 2) * sc * Real.log L) := mul_le_mul_of_nonneg_right hC1 hcore0
  have hC2 : (8 : ℝ) ≤ C' := le_max_right _ _
  have herr_bound : (∑ p ∈ s, ‖F p‖ * min D
      (1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / α₀ p.2.2)|) +
        1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / β₀ p.2.2)|))) /
      KcThm26.Vmass N k lam ≤ C' * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) := by
    refine le_trans (div_le_div_of_nonneg_right herr_sum hVpos.le) (hErrNum.trans ?_)
    exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  calc ‖∑ p ∈ s, if α₀ p.2.2 < ((p.1 * p.2.1 : ℕ) : ℝ) ∧ ((p.1 * p.2.1 : ℕ) : ℝ) < β₀ p.2.2
          then F p else 0‖ / KcThm26.Vmass N k lam
      ≤ ((1 + Real.log M) * Bmain + ∑ p ∈ s, ‖F p‖ * min D
          (1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / α₀ p.2.2)|) +
            1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / β₀ p.2.2)|))) /
          KcThm26.Vmass N k lam := div_le_div_of_nonneg_right hP hVpos.le
    _ = (1 + Real.log M) * Bmain / KcThm26.Vmass N k lam +
          (∑ p ∈ s, ‖F p‖ * min D
            (1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / α₀ p.2.2)|) +
              1 / (Real.pi * Tp * |Real.log (((p.1 * p.2.1 : ℕ) : ℝ) / β₀ p.2.2)|))) /
            KcThm26.Vmass N k lam := add_div _ _ _
    _ ≤ C' * ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
          L ^ (-E / 2) * sc * Real.log L) +
        C' * ((N : ℝ) * L ^ (C + 9 / 2 - Z / 4)) := add_le_add hmain_bound herr_bound
    _ = _ := by ring

end KcSec10.Bil
