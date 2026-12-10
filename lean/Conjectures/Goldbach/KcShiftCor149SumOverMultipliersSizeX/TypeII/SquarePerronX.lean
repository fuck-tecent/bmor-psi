import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Defs
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Basic
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Square
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
import Conjectures.Goldbach.KcShiftLem146FirstCoefficientSizeXV2

/-!
# Bilinear square assembly and Perron transfer for size-x shifts

Proves:
1. `thm144SigmaX_of_major_minor : Prop33XStmt -> Prop34XStmt -> Thm144SigmaXStmt`
   via Cauchy-Schwarz over dyadic scales `Y = 2^j`, uniformly in `|N| <= M₁ M₂ / 250`.
2. `cor147SigmaX_of_thm144 : Thm144SigmaXStmt -> Cor147SigmaXStmt`
   via the truncated Perron formula (`KcShiftTII.F.perron_weighted`, `err_total`) and
   `Conjectures.Goldbach.KcShiftLem146FirstCoefficientSizeXV2`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShift148.TypeII

open KcShift148 KcShiftTII KcShiftTII.HA KcShiftTII.F

/-- Smoothly weighted dyadic cofactor sum over `AYX`. -/
def SYX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ) : ℂ :=
  ∑ a ∈ AYX x N k lam Y, ∑ m ∈ I₁, ∑ n ∈ I₂,
    if ((m : ℤ) * (n : ℤ) - N = (a : ℤ) * (q : ℤ)) then
      ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n
    else 0

lemma VmassX_nonneg (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : 0 ≤ VmassX x N k lam :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma InAX_exp_bounds {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k)
    (hA : InAX x N k lam a) :
    Real.exp (∑ i ∈ Finset.Icc 1 k, lam i) < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB hL hij
  obtain ⟨f, hf, heq⟩ := inAX_prod hdisj hA
  rw [← sum_fin_lam, heq, Nat.cast_prod, Real.exp_sum, Finset.mul_sum, Real.exp_sum]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨Finset.prod_lt_prod_of_nonempty₀ (fun i _ => Real.exp_pos _)
    (fun i _ => (mem_markSetX.mp (hf i)).2.2.1) hne, ?_⟩
  exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    (fun i _ => (mem_markSetX.mp (hf i)).2.2.2.1)

lemma AYX_le_exp {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y a : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (ha : a ∈ AYX x N k lam Y) :
    (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) := by
  classical
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB hL hij
  obtain ⟨f, hf, heq⟩ := inAX_prod hdisj (Finset.mem_filter.mp ha).2
  rw [heq, Nat.cast_prod]
  have hle : ∀ i : Fin k, ((f i : ℕ) : ℝ) ≤ Real.exp (2 * Real.log x ^ θ₂) := by
    intro i
    have hfi := mem_markSetX.mp (hf i)
    have hlk : lam ((i : ℕ) + 1) ≤ lam k :=
      lam_mono hF hB hL ((i : ℕ) + 1) k (by omega) (by omega) le_rfl
    exact hfi.2.2.2.1.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1]))
  calc ∏ i : Fin k, ((f i : ℕ) : ℝ) ≤ ∏ _i : Fin k, Real.exp (2 * Real.log x ^ θ₂) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hle i)
    _ = Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf

lemma SYX_empty (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ)
    (hne : ¬ (AYX x N k lam Y).Nonempty) : SYX x N k lam η h I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  simp [SYX, hne]

lemma card_scalesX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) (hk : 1 ≤ k) (J : ℕ) :
    ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℕ) : ℝ) ≤
      Sbound k lam := by
  classical
  set Λ := ∑ i ∈ Finset.Icc 1 k, lam i with hΛ
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i hi => by
    have := Finset.mem_Icc.mp hi
    exact le_trans (lam_one_pos hF hB hL).le (lam_one_le hF hB hL i this.1 this.2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmem : ∀ j ∈ (Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty),
      Λ / Real.log 2 - 2 < (j : ℝ) ∧ (j : ℝ) ≤ 2 * Λ / Real.log 2 := by
    intro j hj
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
    have haI := Finset.mem_filter.mp ha
    have hA := haI.2
    have hIcc := Finset.mem_Icc.mp haI.1
    obtain ⟨hlo, hhi⟩ := InAX_exp_bounds hF hB hL hk hA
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
  by_cases hne : ((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).Nonempty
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

lemma inner_eqX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J U Qm : ℕ) (hU1 : 1 ≤ U)
    (hUQ : U ≤ Qm) (g : ℕ → ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ a, a ∈ S ↔ (InAX x N k lam a ∧ a ∣ U))
    (hA : ∀ a, InAX x N k lam a → a ∣ U → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j),
        (if U = a * q then g a q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ S, g a (U / a) := by
  classical
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j),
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
    have hl : ∑ a ∈ AYX x N k lam (2 ^ j), G a = ∑ a ∈ AYX x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun a ha hna => ?_)
      have hInA : InAX x N k lam a := (Finset.mem_filter.mp ha).2
      have hndvd : ¬ a ∣ U := fun hd =>
        hna (Finset.mem_inter.mpr ⟨ha, (hS a).mpr ⟨hInA, hd⟩⟩)
      simp [hG, hndvd]
    have hr : ∑ a ∈ S, G a = ∑ a ∈ AYX x N k lam (2 ^ j) ∩ S, G a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right (fun a ha hna => ?_)
      have hInA : InAX x N k lam a := ((hS a).mp ha).1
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
lemma sq_decompX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ)
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    (h c α β : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (Qm J : ℕ)
    (hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ (Qm : ℤ))
    (hA : ∀ a, InAX x N k lam a → a ≤ Qm → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GhX x N k lam h c (((m * n : ℕ) : ℤ) - N) =
      (1 / (VmassX x N k lam : ℂ)) * ∑ j ∈ Finset.range J,
        ∑ q ∈ Finset.Icc 1 Qm,
          c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q := by
  set U : ℕ → ℕ → ℕ := fun m n => ((((m * n : ℕ) : ℤ) - N).toNat) with hUdef
  have hU : ∀ m ∈ I₁, ∀ n ∈ I₂, ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N ∧ 1 ≤ U m n ∧
      U m n ≤ Qm := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := hmn m hm n hn
    have he : ((U m n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) - N := Int.toNat_of_nonneg (by omega)
    refine ⟨he, ?_, ?_⟩
    · have : (1 : ℤ) ≤ ((U m n : ℕ) : ℤ) := by rw [he]; exact h1
      exact_mod_cast this
    · have : ((U m n : ℕ) : ℤ) ≤ (Qm : ℤ) := by rw [he]; exact h2
      exact_mod_cast this
  have hcond : ∀ m ∈ I₁, ∀ n ∈ I₂, ∀ a q : ℕ,
      (((m : ℤ) * (n : ℤ)) - N = (a : ℤ) * (q : ℤ) ↔ U m n = a * q) := by
    intro m hm n hn a q
    have hUeq := (hU m hm n hn).1
    push_cast at hUeq
    rw [← hUeq]
    constructor
    · intro h; exact_mod_cast h
    · intro h; rw [h]; push_cast; ring
  set F := fun (j q a m n : ℕ) =>
    (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0) * (α m * β n) with hFdef
  have e1 : ∀ j q, c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q =
      ∑ a ∈ AYX x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SYX, Finset.mul_sum, hFdef]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun m hm =>
      Finset.sum_congr rfl (fun n hn => ?_)))
    by_cases hc : U m n = a * q
    · rw [if_pos ((hcond m hm n hn a q).mpr hc), if_pos hc]; ring
    · rw [if_neg (fun h' => hc ((hcond m hm n hn a q).mp h')), if_neg hc]; ring
  simp only [e1]
  have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j),
      ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
      ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j), F j q a m n := by
    intro j
    have : ∀ q, ∑ a ∈ AYX x N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AYX x N k lam (2 ^ j), F j q a m n := by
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
  have hAset : ∀ a, a ∈ (AsetX x N k lam).filter (fun a => a ∣ U m n) ↔
      (InAX x N k lam a ∧ a ∣ U m n) := by
    intro a
    rw [Finset.mem_filter, mem_AsetX_iff hF hB hL]
  have hin := inner_eqX x N k lam J (U m n) Qm hU1 hUQ (fun a q => h a * c q)
    ((AsetX x N k lam).filter (fun a => a ∣ U m n)) hAset
    (fun a hA' hd => hA a hA' (le_trans (Nat.le_of_dvd (by omega) hd) hUQ))
  have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j),
      F j q a m n =
      (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm, ∑ a ∈ AYX x N k lam (2 ^ j),
        (if U m n = a * q then (h a * c q) * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)
          else 0)) * (α m * β n) := by
    simp only [Finset.sum_mul, hFdef]
  rw [e3, hin]
  unfold GhX
  rw [if_pos hpos]
  ring

lemma cauchy_scale_sigmaX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c α β : ℕ → ℂ)
    (a₁ b₁ c₂ d₂ M₁ M₂ : ℕ) (ς : ℝ) (hb : b₁ ≤ 2 * M₁) (hd : d₂ ≤ 2 * M₂)
    (hN : N.natAbs ≤ M₁ * M₂) (Y : ℕ) (hY : 1 ≤ Y)
    (hcQ : ∑ q ∈ Finset.Icc 1 ((5 * M₁ * M₂) / Y), ‖c q‖ ^ 2 ≤
      ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) :
    ‖∑ q ∈ Finset.Icc 1 (4 * ((Finset.Ioc a₁ b₁).sup id) * ((Finset.Ioc c₂ d₂).sup id) + N.natAbs),
        c q * SYX x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q‖ ^ 2 ≤
      ς ^ 2 * ((5 * M₁ * M₂ : ℕ) / (Y : ℝ)) *
        QYX x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y := by
  classical
  set Qm := 4 * ((Finset.Ioc a₁ b₁).sup id) * ((Finset.Ioc c₂ d₂).sup id) + N.natAbs
  set S := fun q => SYX x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y q with hSdef
  set T := (Finset.Icc 1 Qm).filter (fun q => q * Y ≤ 5 * M₁ * M₂) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ 5 * M₁ * M₂) → S q = 0 := by
    intro q hq
    simp only [hSdef, SYX]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero ?_))
    intro n hn
    split_ifs with he
    · exfalso
      have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      have hmn : m * n ≤ 4 * (M₁ * M₂) := by
        calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
          _ = 4 * (M₁ * M₂) := by ring
      have hNabs : -N ≤ (N.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs N
      have h1 : ((a * q : ℕ) : ℤ) ≤ ((5 * M₁ * M₂ : ℕ) : ℤ) := by
        push_cast at he ⊢
        have : ((m * n : ℕ) : ℤ) ≤ 4 * ((M₁ : ℤ) * (M₂ : ℤ)) := by exact_mod_cast hmn
        have hN' : ((N.natAbs : ℕ) : ℤ) ≤ (M₁ : ℤ) * (M₂ : ℤ) := by exact_mod_cast hN
        push_cast at this
        nlinarith
      have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
      exact hq (le_trans h2 (by exact_mod_cast h1))
    · rfl
  have hsplit : ∑ q ∈ Finset.Icc 1 Qm, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QYX x N k lam bump0 h (Finset.Ioc a₁ b₁) (Finset.Ioc c₂ d₂) α β Y =
      ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 Qm := Finset.filter_subset _ _
  have hTsub2 : T ⊆ Finset.Icc 1 ((5 * M₁ * M₂) / Y) := by
    intro q hq
    rw [hTdef, Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_Icc]
    exact ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr hq.2⟩
  have hcT : ∑ q ∈ T, ‖c q‖ ^ 2 ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ)) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hTsub2 (fun _ _ _ => by positivity)) hcQ
  have hnorm : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖ * ‖S q‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q _ => ?_))
    rw [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)
  have hsub : ∑ q ∈ T, ‖S q‖ ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
  rw [hsplit, hQ]
  have hsum0 : 0 ≤ ∑ q ∈ T, ‖S q‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ‖∑ q ∈ T, c q * S q‖ ^ 2 ≤ (∑ q ∈ T, ‖c q‖ * ‖S q‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ T, ‖c q‖ ^ 2) * ∑ q ∈ T, ‖S q‖ ^ 2 := hcs
    _ ≤ (ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / (Y : ℝ))) * ∑ q ∈ Finset.Icc 1 Qm, ‖S q‖ ^ 2 :=
        mul_le_mul hcT hsub hsum0 (by positivity)

lemma x_large_unif {θ₂ ζ : ℝ} {k : ℕ} (hθ : 0 < θ₂) (hθ1 : θ₂ < 1) (hθζ : θ₂ < ζ) (hk : 1 ≤ k) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      0 < x ∧ Real.exp 20 ≤ Real.log x ∧ 4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ ∧
      32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x := by
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) (k := k) 1 hθ hθ1 hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨h1, h2, _, h4, h5⟩ := hx₀ x hx
  exact ⟨h1, h2, h4, h5⟩

lemma sqrt_mean_sq_to_sum {Q ς : ℝ} {c : ℕ → ℂ} (hQ : 0 < Q) (hς : 0 ≤ ς)
    (h : Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ ς) :
    ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q := by
  have hs0 : 0 ≤ ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h1 : (1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (mul_nonneg (by positivity) hs0)] at hsq
  have h2 := mul_le_mul_of_nonneg_right h1 hQ.le
  rwa [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hQ.ne'] at h2

set_option maxHeartbeats 800000 in
/-- Bilinear theorem `Thm144SigmaXStmt` assembled from `Prop33XStmt` and `Prop34XStmt`. -/
theorem thm144SigmaX_of_major_minor (hmaj : Prop33XStmt) (hmin : Prop34XStmt) :
    Thm144SigmaXStmt := by
  intro θ₂ ζ ι ϱ C E ζβ k hP
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hC, hE, _, _, hk, _⟩ := hP'
  have hpf := paramHypX_facts hP
  have hB₀ : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith [hpf.2.2.2.2.2.2.2.2.2]
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large_unif (ζ := ζ) (k := k) hθ (by linarith) hθζ hk
  obtain ⟨C₃, hC₃, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  obtain ⟨C₄, hC₄, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  refine ⟨Real.sqrt 5 * Real.sqrt (C₃ + C₄), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxpos, hL20, _, hLk⟩ := hx₁' x hx1
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (20 : ℝ); linarith) hL20
  have hLpos : 0 < Real.log x := by linarith
  intro N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD hM h hh c _hc ς hς hcς
  have ⟨hF, hR, _⟩ := hD
  obtain ⟨_, _, hX1, _, hNX, haM, hbM, hcM, hdM⟩ := hR
  set L := Real.log x with hLdef
  set K : ℝ := (C₃ + C₄) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  -- X >= 2 and |N| + 1 <= M₁ * M₂
  have hXge2 : (2 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have h34 := rpow_three_quarters_ge hxpos
    have hLge20 : (20 : ℝ) ≤ Real.log x := by
      have := Real.add_one_le_exp (20 : ℝ); linarith only [this, hL20]
    linarith only [h34, hLge20, hX1]
  have hXN : N.natAbs + 1 ≤ M₁ * M₂ := by
    have h1 : (N.natAbs : ℝ) + 1 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by linarith only [hNX, hXge2]
    exact_mod_cast h1
  set I₁ := Finset.Ioc a₁ b₁ with hI₁
  set I₂ := Finset.Ioc c₂ d₂ with hI₂
  set Qm := 4 * (I₁.sup id) * (I₂.sup id) + N.natAbs with hQm
  set J := Qm with hJ
  have hmn : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ ((m * n : ℕ) : ℤ) - N ∧
      ((m * n : ℕ) : ℤ) - N ≤ (Qm : ℤ) := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hlow : M₁ * M₂ + 1 ≤ m * n := by
      have : (M₁ + 1) * (M₂ + 1) ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hms : m ≤ I₁.sup id := Finset.le_sup (f := id) hm
    have hns : n ≤ I₂.sup id := Finset.le_sup (f := id) hn
    have hup : m * n ≤ 4 * (I₁.sup id) * (I₂.sup id) := by
      have h1 : m * n ≤ (I₁.sup id) * (I₂.sup id) := Nat.mul_le_mul hms hns
      nlinarith
    have hlowz : ((M₁ * M₂ + 1 : ℕ) : ℤ) ≤ ((m * n : ℕ) : ℤ) := by exact_mod_cast hlow
    have hupz : ((m * n : ℕ) : ℤ) ≤ ((4 * (I₁.sup id) * (I₂.sup id) : ℕ) : ℤ) := by
      exact_mod_cast hup
    have hXz : ((N.natAbs + 1 : ℕ) : ℤ) ≤ ((M₁ * M₂ : ℕ) : ℤ) := by exact_mod_cast hXN
    have hQmz : ((4 * (I₁.sup id) * (I₂.sup id) + N.natAbs : ℕ) : ℤ) = (Qm : ℤ) := rfl
    have hNabs1 : -N ≤ |N| := neg_le_abs N
    have hNabs2 : N ≤ |N| := le_abs_self N
    push_cast at hlowz hupz hXz hQmz ⊢
    constructor <;> linarith only [hlowz, hupz, hXz, hQmz, hNabs1, hNabs2]
  have hA : ∀ a, InAX x N k lam a → a ≤ Qm → 2 ≤ a ∧ a ≤ 2 ^ J := by
    intro a hA' haQ
    refine ⟨?_, le_trans haQ (Nat.lt_two_pow_self).le⟩
    by_contra h2
    have hcard := hA'.2.1
    interval_cases a <;> simp at hcard <;> omega
  have hQ : ∀ j : ℕ, (AYX x N k lam (2 ^ j)).Nonempty →
      QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) ≤
        K * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 N hN lam M₁ M₂ a₁ b₁ c₂ d₂ α β hD h hh (2 ^ j) hY1 hne
    set Q := QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j)
    set Qm' := QmajYX x N k lam bump0 cutoff0 (A0par C E ζ ζβ ι ϱ k) h I₁ I₂ α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm'‖ + ‖Qm'‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm') Qm'
      simpa using this
    have : K * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) =
        C₄ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
        C₃ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hsqd := sq_decompX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ hF hB₀ hL1 h c α β I₁ I₂ Qm J
    hmn hA
  have hsum_cast : (∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GhX x N k lam h c ((m : ℤ) * (n : ℤ) - N)) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * GhX x N k lam h c (((m * n : ℕ) : ℤ) - N) := by
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    push_cast; rfl
  rw [hsum_cast, hsqd]
  set V := VmassX x N k lam with hV
  have hV0 : 0 ≤ V := VmassX_nonneg x N k lam
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Bd : ℝ := Real.sqrt 5 * Real.sqrt K * V * X * ς with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (by positivity) hς
  have hT : ∀ j ∈ Finset.range J, ‖∑ q ∈ Finset.Icc 1 Qm,
      c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ≤
      if (AYX x N k lam (2 ^ j)).Nonempty then Bd else 0 := by
    intro j _
    split_ifs with hne
    · have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hYle : ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        classical
        obtain ⟨a', ha'⟩ := hne
        have h1 := AYX_le_exp hF hB₀ hL1 ha'
        have h2 : ((2 ^ j : ℕ) : ℝ) ≤ (a' : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
        have hθ0 : 0 ≤ Real.log x ^ θ₂ := by positivity
        have h3' : 2 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x * (1 / 4) := by nlinarith
        have h4' : Real.exp (2 * (k : ℝ) * Real.log x ^ θ₂) ≤ x ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr h3'
        linarith
      have hQge : x ^ (1 / 2 : ℝ) ≤ ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        have hYpos' : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hYpos']
        have e : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
        have : x ^ (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hYle h0
        push_cast at this ⊢
        have : 5 * (M₁ : ℝ) * (M₂ : ℝ) = 5 * ((M₁ : ℝ) * (M₂ : ℝ)) := by ring
        linarith
      have hQpos : 0 < ((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQge
      have hcQ := sqrt_mean_sq_to_sum hQpos hς (hcς _ hQge)
      rw [Nat.floor_div_eq_div] at hcQ
      have hCs := cauchy_scale_sigmaX x N k lam h c α β a₁ b₁ c₂ d₂ M₁ M₂ ς hbM hdM
        (by omega) (2 ^ j) hY1 hcQ
      have hQj := hQ j hne
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hsq : ‖∑ q ∈ Finset.Icc 1 Qm,
          c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ^ 2 ≤ Bd ^ 2 := by
        refine le_trans hCs ?_
        calc ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              QYX x N k lam bump0 h I₁ I₂ α β (2 ^ j)
            ≤ ς ^ 2 * (((5 * M₁ * M₂ : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) *
              (K * V ^ 2 * X * ((2 ^ j : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hQj (by positivity)
          _ = 5 * K * V ^ 2 * X ^ 2 * ς ^ 2 := by
              rw [hX]; push_cast; field_simp
          _ = Bd ^ 2 := by
              rw [hBd]
              simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sq_sqrt hK0]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd0 two_ne_zero).mp hsq
    · have : ∀ q, SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q = 0 :=
        fun q => SYX_empty _ _ _ _ _ _ _ _ _ _ _ _ hne
      simp [this]
  have hsum : ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm,
      c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖ ≤
      (((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hT) ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_scalesX (N := N) hF hB₀ hL1 hk J
  have hinvV : ‖(1 / (V : ℂ))‖ * V ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
    rcases hV0.lt_or_eq with hVp | hVz
    · rw [one_div_mul_cancel hVp.ne']
    · rw [← hVz]; simp
  rw [norm_mul]
  have hW : 0 ≤ Real.sqrt 5 * Real.sqrt K * X * ς := mul_nonneg (by positivity) hς
  have hsK : Real.sqrt K = Real.sqrt (C₃ + C₄) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  calc ‖(1 / (V : ℂ))‖ * ‖∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 Qm,
        c q * SYX x N k lam bump0 h I₁ I₂ α β (2 ^ j) q‖
      ≤ ‖(1 / (V : ℂ))‖ *
        ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) * Bd) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (‖(1 / (V : ℂ))‖ * V) *
        ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) := by rw [hBd]; ring
    _ ≤ 1 * ((((Finset.range J).filter (fun j => (AYX x N k lam (2 ^ j)).Nonempty)).card : ℝ) *
          (Real.sqrt 5 * Real.sqrt K * X * ς)) :=
        mul_le_mul_of_nonneg_right hinvV (by positivity)
    _ ≤ Sbound k lam * (Real.sqrt 5 * Real.sqrt K * X * ς) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcount hW
    _ = Real.sqrt 5 * Real.sqrt (C₃ + C₄) * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) *
        L ^ (-(E / 2)) * ς := by rw [hX, hsK]; ring

/-! ## Perron transfer (`Cor147SigmaXStmt` from `Thm144SigmaXStmt`) -/

lemma inv_VX_sum_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) :
    ‖(1 / (VmassX x N k lam : ℂ))‖ * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1 := by
  rw [sum_inv_AsetX_eq_VmassX hF hB hL]
  have hV0 : 0 ≤ VmassX x N k lam := VmassX_nonneg x N k lam
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hV0]
  rcases hV0.lt_or_eq with hVp | hVz
  · rw [one_div_mul_cancel hVp.ne']
  · rw [← hVz]; simp

lemma inv_VX_card_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x) :
    ‖(1 / (VmassX x N k lam : ℂ))‖ * ((AsetX x N k lam).card : ℝ) ≤
      Real.exp (4 * (k : ℝ) * lam k) := by
  have hkl : 0 ≤ (k : ℝ) * lam k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · exact mul_nonneg (Nat.cast_nonneg _)
        (le_trans (lam_one_pos hF hB hL).le (lam_one_le hF hB hL k (by omega) le_rfl))
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * lam k := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i
        ≤ ∑ _i ∈ Finset.Icc 1 k, lam k := Finset.sum_le_sum fun i hi =>
          lam_mono hF hB hL i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
      _ = (k : ℝ) * lam k := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hcard : ((AsetX x N k lam).card : ℝ) ≤
      Real.exp (2 * (k : ℝ) * lam k) * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / (a' : ℝ) := by
    rw [Finset.mul_sum]
    calc ((AsetX x N k lam).card : ℝ) = ∑ _a' ∈ AsetX x N k lam, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ a' ∈ AsetX x N k lam, Real.exp (2 * (k : ℝ) * lam k) * ((1 : ℝ) / (a' : ℝ)) := by
          refine Finset.sum_le_sum fun a' ha' => ?_
          obtain ⟨h1, hle, _, _⟩ := inAX_bounds hF hB hL ((mem_AsetX_iff hF hB hL).mp ha')
          have ha0 : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast (show 0 < a' by omega)
          rw [mul_one_div, one_le_div ha0]
          exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have h1 := inv_VX_sum_le (N := N) hF hB hL
  have h2 : Real.exp (2 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * lam k) :=
    Real.exp_le_exp.mpr (by linarith)
  calc ‖(1 / (VmassX x N k lam : ℂ))‖ * ((AsetX x N k lam).card : ℝ)
      ≤ ‖(1 / (VmassX x N k lam : ℂ))‖ *
          (Real.exp (2 * (k : ℝ) * lam k) * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / (a' : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard (norm_nonneg _)
    _ = Real.exp (2 * (k : ℝ) * lam k) *
          (‖(1 / (VmassX x N k lam : ℂ))‖ * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / (a' : ℝ)) := by ring
    _ ≤ Real.exp (2 * (k : ℝ) * lam k) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (4 * (k : ℝ) * lam k) := by linarith

lemma coprime_of_roughX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {a' m : ℕ} (ha' : a' ∈ AsetX x N k lam)
    (hm : m = 1 ∨ Real.exp (2 * lam k) < (m.minFac : ℝ)) :
    Nat.Coprime m a' := by
  rcases hm with rfl | hgt
  · exact Nat.coprime_one_left a'
  · have hA := (mem_AsetX_iff hF hB hL).mp ha'
    obtain ⟨h1, _, _, hpf⟩ := inAX_bounds hF hB hL hA
    apply Nat.coprime_of_dvd
    intro p hp hpm hpa
    have hmem : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
    have hple : (p : ℝ) ≤ Real.exp (2 * lam k) := (hpf p hmem).2.1
    have hmin : (m.minFac : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpm
    linarith

open Classical in
set_option maxHeartbeats 8000000 in
/-- Perron transfer from `Thm144SigmaXStmt` to `Cor147SigmaXStmt`. -/
theorem cor147SigmaX_of_thm144 (hT144 : Thm144SigmaXStmt) : Cor147SigmaXStmt := by
  intro θ₂ ζ ι ϱ C E ζβ k hP
  have hP' := hP
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT144 θ₂ ζ ι ϱ C E ζβ k hP
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζ56, hι, hϱ1, hϱ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP'
  have hpf := paramHypX_facts hP
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by linarith [hpf.2.2.1]
  have hA₁ : 0 < (EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2 := by
    have := hpf.2.2.2.1; linarith
  have hB₀ : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith [hpf.2.2.2.2.2.2.2.2.2]
  obtain ⟨x₁, hx₁, h146⟩ := Conjectures.Goldbach.KcShiftLem146FirstCoefficientSizeXV2
    ζ (A0par C E ζ ζβ ι ϱ k) (1 / 20 : ℝ) ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2)
    hζ56 hζ1 hA₀ (by norm_num) hA₁
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) (39 / 100 : ℝ) θ₂ ζ 1 (4 * (k : ℝ))
    (by positivity) (by norm_num) hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNx hnb lam hfam M₁ M₂ hM₁lo hM₂lo hX1 hX2 hNX a b ha hb ua va huav
    β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, _, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hx120 : 1 ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hx39 : 1 ≤ x ^ (39 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hx120 hM₁lo
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hx39 hM₂lo
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith only [hM₁r, hM₂r, hX2]
  have hcop : ∀ a' ∈ AsetX x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    apply coprime_of_roughX hfam hB₀ hL1 ha'
    rcases hm with rfl | hgt
    · exact Or.inl rfl
    · right
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith [hfam.2.1])
      linarith
  -- extend ua, va cleanly outside AsetX
  set u : ℕ → ℝ := fun a' => if a' ∈ AsetX x N k lam then ua a' else 1 with hudef
  set v : ℕ → ℝ := fun a' => if a' ∈ AsetX x N k lam then va a' else 1 with hvdef
  have huv : ∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x := by
    intro a'
    simp only [hudef, hvdef]
    split_ifs with ha'
    · exact huav a' ha'
    · exact ⟨one_pos, le_rfl, by linarith⟩
  have hrew_uv :
      (∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (VmassX x N k lam : ℂ)) *
            ∑ a' ∈ (AsetX x N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) =
      (∑ m ∈ Finset.Ioc a b,
        ((if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0)) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (VmassX x N k lam : ℂ)) *
            ∑ a' ∈ (AsetX x N k lam).filter (fun a' =>
              0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
              u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a'
    simp only [Finset.mem_filter, hudef, hvdef]
    constructor <;> rintro ⟨ha', h1, h2, h3, h4⟩
    · exact ⟨ha', h1, h2, by rwa [if_pos ha'], by rwa [if_pos ha']⟩
    · exact ⟨ha', h1, h2, by rwa [if_pos ha'] at h3, by rwa [if_pos ha'] at h4⟩
  rw [hrew_uv]
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hT4 : 4 ≤ T := by linarith only [hTL, e98]
  have hT0 : 0 < T := by linarith only [hT4]
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith only [hL1]
  have hTℓ1 : 1 ≤ T * ℓ := by
    have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith only [hL1]
    nlinarith only [hT4, hℓ1]
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    linarith only [hlogℓ, hlogL]
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith only [this]
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hZL : Z * Real.log L ≤ L := le_trans (by linarith only [hlogL]) eZ
    push_cast; linarith only [hZL, hL0]
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  set ν : ℕ → ℂ := fun m =>
    (if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
    (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) with hν
  have hν_le : ∀ m, ‖ν m‖ ≤ 1 := by
    intro m
    simp only [hν, norm_mul]
    have h1 : ‖if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0‖ ≤ 1 := norm_nu_le _ m
    have h2 : ‖if Nat.Coprime m N.natAbs then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs <;> simp
    exact mul_le_one₀ h1 (norm_nonneg _) h2
  set Vc : ℂ := 1 / (VmassX x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ AsetX x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1.le hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact le_trans (lam_one_pos hfam hB₀ hL1).le (lam_one_le hfam hB₀ hL1 i hi.1 hi.2)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetX x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    have hBe := hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (AsetX x N k lam) ν β c h Vc N t
    have hBe' :
        ∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ)) =
        ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          (if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) *
          (if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) *
          GhX x N k lam h c ((m : ℤ) * (n : ℤ) - N) := by
      rw [hBe]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      unfold GhX
      push_cast
      rfl
    refine le_trans (le_of_eq (congrArg norm hBe')) ?_
    have hcoef : CoeffsX x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          linarith [hν_le m]
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]
            by_cases hr : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
            · have hnc : ¬ Nat.Coprime m N.natAbs := fun hc' => hm ⟨h1.1, h1.2, hr, hc'⟩
              rw [if_neg hnc, mul_zero]
            · rw [if_neg hr, zero_mul]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMSharpX x N (A0par C E ζ ζβ ι ϱ k)
        ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro Q _ ξ hQex t' ht' u' v' hu' hv'
      have key := h146 x hxx₁ N hN hNx hnb M₁ hM₁lo hM₁x (max u' a) (min v' b)
        (le_max_of_le_left hu') (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx Q ξ hQex t' ht'
      refine le_trans (le_of_eq (congrArg norm ?_)) key
      have hset : Finset.Ioc (max u' a) (min v' b) =
          (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ioc] at hm
      dsimp only
      by_cases hab : a < m ∧ m ≤ b
      · rw [if_pos hab, if_pos hab]
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
        have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
            I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
        rw [hexp, Complex.cpow_add _ _ hm0]
        simp only [hν]
        ring
      · rw [if_neg hab, if_neg hab]; ring
    exact hmain x hxx₀ N hN lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁lo, hM₂lo, hX1, hX2, hNX, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  have hFbd : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul (ν m), norm_mul (β n * Vc), norm_mul (β n)]
        have h1 := hν_le m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm, zero_mul]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ AsetX x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (AsetX x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hFbd T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  have hsum : ∑ a' ∈ AsetX x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
      ((AsetX x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_VX_sum_le (N := N) hfam hB₀ hL1
  have hW2 := inv_VX_card_le (N := N) hfam hB₀ hL1
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1.le (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
      ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a' +
        ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ AsetX x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((AsetX x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hfam.2.1 (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp ((39 / 100 : ℝ) * L) ≤ X := by
    have h1 : x ^ (39 / 100 : ℝ) = Real.exp ((39 / 100 : ℝ) * L) := by
      rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂lo hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤
      Real.exp ((39 / 100 : ℝ) * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp ((39 / 100 : ℝ) * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp ((39 / 100 : ℝ) * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp ((39 / 100 : ℝ) * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith only [hΛ₀le]
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith only [hS1, hlogL]
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith only [hSL, h0]
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ AsetX x N k lam,
        (1 : ℝ) / a' + ((AsetX x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith only [hS1]
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith only [hlogL]
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith only [hZ4]) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith only [n1, n2, hXR']

end KcShift148.TypeII
