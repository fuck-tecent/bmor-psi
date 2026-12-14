import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.KernelSplit

open Finset

namespace GoldbachDenseDivisors

noncomputable section

/-! ### Part 1: Divisor bijections and Möbius inversion helpers -/

lemma sum_moebius_divisors_eq_ite (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have hcoe : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  exact_mod_cast hcoe

/-- Bijection between divisors of `a * b` (for coprime `a, b > 0`) and `a.divisors ×ˢ b.divisors`. -/
lemma sum_divisors_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (f : ℕ → ℝ) :
    ∑ d ∈ (a * b).divisors, f d =
      ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d => (d.gcd a, d.gcd b)) (fun p => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hp1) (Nat.dvd_of_mem_divisors hp2),
       (Nat.mul_pos ha hb).ne'⟩
  · intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    dsimp only
    calc
      d.gcd a * d.gcd b = d.gcd (a * b) := (hcop.gcd_mul d).symm
      _ = d := Nat.gcd_eq_left hdab
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hd1 : p.1 ∣ a := Nat.dvd_of_mem_divisors hp1
    have hd2 : p.2 ∣ b := Nat.dvd_of_mem_divisors hp2
    have hcop1b : p.1.Coprime b := hcop.coprime_dvd_left hd1
    have hcop2a : p.2.Coprime a := hcop.symm.coprime_dvd_left hd2
    ext
    · dsimp
      rw [hcop2a.gcd_mul_right_cancel p.1, Nat.gcd_eq_left hd1]
    · dsimp
      rw [mul_comm p.1 p.2, hcop1b.gcd_mul_right_cancel p.2, Nat.gcd_eq_left hd2]
  · intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    dsimp only
    congr 1
    calc
      d = d.gcd (a * b) := (Nat.gcd_eq_left hdab).symm
      _ = d.gcd a * d.gcd b := hcop.gcd_mul d

/-- Swap `∑_{m | M} ∑_{d | m} F m d` into `∑_{d | M} ∑_{e | M/d} F (d*e) d`. -/
lemma sum_divisors_swap {M : ℕ} (hM : 0 < M) (F : ℕ → ℕ → ℝ) :
    ∑ m ∈ M.divisors, ∑ d ∈ m.divisors, F m d =
      ∑ d ∈ M.divisors, ∑ e ∈ (M / d).divisors, F (d * e) d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hmM, _⟩, ⟨hdm, hm0⟩⟩ := hp
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
    have hdM : d ∣ M := hdm.trans hmM
    have hMd : M / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hM hdM) hdpos).ne'
    refine ⟨⟨hdM, hM.ne'⟩, ⟨?_, hMd⟩⟩
    exact (Nat.dvd_div_iff_mul_dvd hdM).mpr (by rwa [Nat.mul_div_cancel' hdm])
  · intro ⟨d, e⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hdM, _⟩, ⟨heMd, hMd0⟩⟩ := hq
    have hdeM : d * e ∣ M := (Nat.dvd_div_iff_mul_dvd hdM).mp heMd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos heMd (Nat.pos_of_ne_zero hMd0)
    exact ⟨⟨hdeM, hM.ne'⟩, ⟨dvd_mul_right d e, (Nat.mul_pos hdpos hepos).ne'⟩⟩
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
  · intro ⟨d, e⟩ hq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hq.1.1 hM
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left e hdpos))
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

/-! ### Part 2: Factorized Möbius coefficients `C₁` and `C₂` -/

def C1_coeff (N k l d₁ : ℕ) : ℝ :=
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => Bₛ < exclusive (g * (d₁ * e₁)) l),
    (ArithmeticFunction.moebius e₁ : ℝ)

def C2_coeff (N k l d₂ : ℕ) : ℝ :=
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => Bₛ < exclusive (g * (d₂ * e₂)) k),
    (ArithmeticFunction.moebius e₂ : ℝ)

lemma C1_eq_of_gt {N k l d₁ : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd₁ : d₁ ∣ k / k.gcd l)
    (hgt : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (k.gcd l * d₁) l) :
    C1_coeff N k l d₁ = if d₁ = k / k.gcd l then 1 else 0 := by
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hkg : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)) hg
  have hd₁0 : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁ hkg
  have hfilt : ((k / g) / d₁).divisors.filter (fun e₁ => Bₛ < exclusive (g * (d₁ * e₁)) l) =
      ((k / g) / d₁).divisors := by
    rw [Finset.filter_eq_self]
    intro e₁ he₁
    have he₁d : e₁ ∣ (k / g) / d₁ := Nat.dvd_of_mem_divisors he₁
    have hd1e1 : d₁ * e₁ ∣ k / g := (Nat.dvd_div_iff_mul_dvd hd₁).mp he₁d
    have hex_dvd : exclusive (g * d₁) l ∣ exclusive (g * (d₁ * e₁)) l :=
      exclusive_dvd_of_dvd hk hl (dvd_mul_right d₁ e₁) hd1e1
    exact lt_of_lt_of_le hgt (Nat.le_of_dvd (exclusive_pos _ _) hex_dvd)
  unfold C1_coeff
  dsimp only
  change ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => Bₛ < exclusive (g * (d₁ * e₁)) l),
    (ArithmeticFunction.moebius e₁ : ℝ) = _
  rw [hfilt, sum_moebius_divisors_eq_ite]
  have hiff : (k / g) / d₁ = 1 ↔ d₁ = k / g := by
    constructor
    · intro h
      have hmul := Nat.mul_div_cancel' hd₁
      rw [h, mul_one] at hmul
      exact hmul
    · rintro rfl
      exact Nat.div_self hkg
  by_cases h : d₁ = k / g
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

lemma C1_eq_of_le {N k l d₁ : ℕ} (hk : 0 < k) (_hl : 0 < l)
    (hd₁ : d₁ ∣ k / k.gcd l)
    (hle : exclusive (k.gcd l * d₁) l ≤ ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊)
    (hfull : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive k l) :
    C1_coeff N k l d₁ =
      - ∑ e₁ ∈ ((k / k.gcd l) / d₁).divisors.filter
          (fun e₁ => exclusive (k.gcd l * (d₁ * e₁)) l ≤ ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊),
        (ArithmeticFunction.moebius e₁ : ℝ) := by
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hkg : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk hgk) hg
  have hne : d₁ ≠ k / g := by
    rintro rfl
    rw [Nat.mul_div_cancel' hgk] at hle
    omega
  have hqne : (k / g) / d₁ ≠ 1 := by
    intro h
    have hmul := Nat.mul_div_cancel' hd₁
    rw [h, mul_one] at hmul
    exact hne hmul
  have htot : (∑ e₁ ∈ ((k / g) / d₁).divisors, (ArithmeticFunction.moebius e₁ : ℝ)) = 0 := by
    rw [sum_moebius_divisors_eq_ite, ite_eq_right hqne]
  have hsplit : (∑ e₁ ∈ ((k / g) / d₁).divisors, (ArithmeticFunction.moebius e₁ : ℝ)) =
      (∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => Bₛ < exclusive (g * (d₁ * e₁)) l),
        (ArithmeticFunction.moebius e₁ : ℝ)) +
      (∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
        (ArithmeticFunction.moebius e₁ : ℝ)) := by
    have hnot : ((k / g) / d₁).divisors.filter (fun e₁ => ¬ Bₛ < exclusive (g * (d₁ * e₁)) l) =
        ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ) := by
      ext e₁; simp only [Finset.mem_filter, not_lt]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  unfold C1_coeff
  dsimp only
  change ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => Bₛ < exclusive (g * (d₁ * e₁)) l),
    (ArithmeticFunction.moebius e₁ : ℝ) = _
  linarith

lemma C2_eq_C1_swap (N k l d₂ : ℕ) :
    C2_coeff N k l d₂ = C1_coeff N l k d₂ := by
  unfold C2_coeff C1_coeff
  simp only [Nat.gcd_comm k l]

/-! ### Part 3: The four explicit large-divisor sub-kernels -/

def F_BB (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (∑ b ∈ crtRoots N a q t k l,
    ∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
      ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
          exclusive (g * d₂) k ≤ Bₛ ∧ g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y),
        ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
          ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
            ((d₁ * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
              (ArithmeticFunction.moebius e₂ : ℝ) * discTerm D g (d₁ * d₂) b I) /
    ((s / g : ℕ) : ℝ)

def F_BA (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (-(∑ b ∈ crtRoots N a q t k l,
    ∑ d₁ ∈ (k / g).divisors.filter (fun d₁ =>
        exclusive (g * d₁) l ≤ Bₛ ∧ d₁ * l ≤ R ∧ R < d₁ * l * Y),
      ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
        ((g * d₁ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
          discTerm D g (d₁ * (l / g)) b I)) / (k : ℝ)

def F_AB (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (-(∑ b ∈ crtRoots N a q t k l,
    ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
        exclusive (g * d₂) k ≤ Bₛ ∧ d₂ * k ≤ R ∧ R < d₂ * k * Y),
      ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
        ((g * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₂ : ℝ) *
          discTerm D g ((k / g) * d₂) b I)) / (l : ℝ)

def F_AA_count (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  if k.lcm l ≤ R ∧ R < k.lcm l * Y then
    ∑ b ∈ crtRoots N a q t k l,
      ((I.filter (fun r => r.Coprime D ∧ r % k.lcm l = b % k.lcm l)).card : ℝ)
  else 0

def F_AA_dens (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  if k.lcm l ≤ R ∧ R < k.lcm l * Y then
    ∑ _b ∈ crtRoots N a q t k l,
      ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (k.lcm l : ℝ))
  else 0

/-! ### Part 4: Main exact decomposition theorem for `F_large_d` -/

private lemma inner_large_d_eq_product (N D k l R b : ℕ) (I : Finset ℕ)
    (hN : 1 ≤ N) (hk : 0 < k) (hl : 0 < l)
    (hgMax : k.gcd l ≤ ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊) :
    let s := k.lcm l
    let g := k.gcd l
    let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
    let Y := ⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊
    (∑ m ∈ (s / g).divisors.filter (fun m =>
        R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) * discTerm D g d b I) =
    ∑ d₁ ∈ (k / g).divisors, ∑ d₂ ∈ (l / g).divisors,
      if g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y then
        ((d₁ * d₂ : ℕ) : ℝ) * discTerm D g (d₁ * d₂) b I *
          C1_coeff N k l d₁ * C2_coeff N k l d₂
      else 0 := by
  intro s g Bₛ Y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hgs : g ∣ s := hgk.trans (Nat.dvd_lcm_left k l)
  have hsg : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hkg : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk hgk) hg
  have hlg : 0 < l / g := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have hcop : (k / g).Coprime (l / g) := coprime_div_gcd k l hk
  have hsg_mul : s / g = (k / g) * (l / g) := lcm_div_gcd_eq_mul k l hk
  -- Step 1: Rewrite filtered sums with indicators and swap m, d
  have h1 : (∑ m ∈ (s / g).divisors.filter (fun m =>
        R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) * discTerm D g d b I) =
      ∑ d ∈ (s / g).divisors, ∑ e ∈ ((s / g) / d).divisors,
        if (R < g * (d * e) ^ 2 ∧ Bₛ < exclusive (g * (d * e)) l ∧
            Bₛ < exclusive (g * (d * e)) k) ∧ (g * d ≤ R ∧ R < g * d * Y)
        then (d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * discTerm D g d b I else 0 := by
    rw [Finset.sum_filter]
    have hrew : ∀ m ∈ (s / g).divisors,
        (if R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k
          then ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y),
            (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) * discTerm D g d b I
          else 0) =
        ∑ d ∈ m.divisors,
          if (R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k) ∧
              (g * d ≤ R ∧ R < g * d * Y)
          then (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) * discTerm D g d b I
          else 0 := by
      intro m _
      by_cases hm : R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k
      · simp only [hm, true_and, ite_true, Finset.sum_filter]
      · simp only [hm, false_and, ite_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hrew, sum_divisors_swap hsg]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    apply Finset.sum_congr rfl
    intro e _
    rw [Nat.mul_div_cancel_left e hdpos]
  rw [h1]
  -- Step 2: Drop the redundant `R < g * (d * e)^2` condition
  have h2 : (∑ d ∈ (s / g).divisors, ∑ e ∈ ((s / g) / d).divisors,
      if (R < g * (d * e) ^ 2 ∧ Bₛ < exclusive (g * (d * e)) l ∧
          Bₛ < exclusive (g * (d * e)) k) ∧ (g * d ≤ R ∧ R < g * d * Y)
      then (d : ℝ) * (ArithmeticFunction.moebius e : ℝ) * discTerm D g d b I else 0) =
      ∑ d ∈ (s / g).divisors,
        if g * d ≤ R ∧ R < g * d * Y then
          (d : ℝ) * discTerm D g d b I *
            ∑ e ∈ ((s / g) / d).divisors.filter (fun e =>
                Bₛ < exclusive (g * (d * e)) l ∧ Bₛ < exclusive (g * (d * e)) k),
              (ArithmeticFunction.moebius e : ℝ)
        else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ s / g := Nat.dvd_of_mem_divisors hd
    by_cases hgd : g * d ≤ R ∧ R < g * d * Y
    · rw [ite_eq_left hgd, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      have hepos : 0 < e := Nat.pos_of_mem_divisors he
      have hde_dvd : d * e ∣ s / g := (Nat.dvd_div_iff_mul_dvd hd_dvd).mp (Nat.dvd_of_mem_divisors he)
      have hgde_dvd : g * (d * e) ∣ s := (Nat.dvd_div_iff_mul_dvd hgs).mp hde_dvd
      by_cases hex : Bₛ < exclusive (g * (d * e)) l ∧ Bₛ < exclusive (g * (d * e)) k
      · have hlong : R < g * (d * e) ^ 2 :=
          long_period_redundant N g d e k l R hN hg hdpos hepos hk.ne' hl.ne' hgde_dvd
            hgMax hex.1 hex.2 hgd.2
        simp only [hlong, hex.1, hex.2, hgd.1, hgd.2, and_self, ite_true]
        ring
      · have hnot : ¬ ((R < g * (d * e) ^ 2 ∧ Bₛ < exclusive (g * (d * e)) l ∧
            Bₛ < exclusive (g * (d * e)) k) ∧ (g * d ≤ R ∧ R < g * d * Y)) := by
          tauto
        rw [ite_eq_right hnot, ite_eq_right hex]
    · rw [ite_eq_right hgd]
      apply Finset.sum_eq_zero
      intro e _
      have hnot : ¬ ((R < g * (d * e) ^ 2 ∧ Bₛ < exclusive (g * (d * e)) l ∧
          Bₛ < exclusive (g * (d * e)) k) ∧ (g * d ≤ R ∧ R < g * d * Y)) := by
        tauto
      rw [ite_eq_right hnot]
  rw [h2, hsg_mul, sum_divisors_mul_coprime hkg hlg hcop]
  -- Step 3: Factor the e-sum into C1_coeff * C2_coeff for each (d₁, d₂)
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  apply Finset.sum_congr rfl
  intro d₂ hd₂
  have hd₁_dvd : d₁ ∣ k / g := Nat.dvd_of_mem_divisors hd₁
  have hd₂_dvd : d₂ ∣ l / g := Nat.dvd_of_mem_divisors hd₂
  have hd₁pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
  have hd₂pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
  by_cases hgd : g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y
  · rw [ite_eq_left hgd, ite_eq_left hgd]
    have hdiv_eq : (k / g * (l / g)) / (d₁ * d₂) = ((k / g) / d₁) * ((l / g) / d₂) := by
      have h1 : k / g = d₁ * ((k / g) / d₁) := (Nat.mul_div_cancel' hd₁_dvd).symm
      have h2 : l / g = d₂ * ((l / g) / d₂) := (Nat.mul_div_cancel' hd₂_dvd).symm
      conv_lhs => rw [h1, h2]
      rw [show d₁ * ((k / g) / d₁) * (d₂ * ((l / g) / d₂)) =
        (d₁ * d₂) * (((k / g) / d₁) * ((l / g) / d₂)) by ring]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos hd₁pos hd₂pos)
    have hq1_pos : 0 < (k / g) / d₁ := Nat.div_pos (Nat.le_of_dvd hkg hd₁_dvd) hd₁pos
    have hq2_pos : 0 < (l / g) / d₂ := Nat.div_pos (Nat.le_of_dvd hlg hd₂_dvd) hd₂pos
    have hcop_q : ((k / g) / d₁).Coprime ((l / g) / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd₂_dvd)
    have hfactor : (∑ e ∈ (((k / g) * (l / g)) / (d₁ * d₂)).divisors.filter (fun e =>
          Bₛ < exclusive (g * (d₁ * d₂ * e)) l ∧ Bₛ < exclusive (g * (d₁ * d₂ * e)) k),
        (ArithmeticFunction.moebius e : ℝ)) = C1_coeff N k l d₁ * C2_coeff N k l d₂ := by
      rw [hdiv_eq, Finset.sum_filter, sum_divisors_mul_coprime hq1_pos hq2_pos hcop_q]
      unfold C1_coeff C2_coeff
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro e₁ he₁
      apply Finset.sum_congr rfl
      intro e₂ he₂
      have he₁_dvd : e₁ ∣ (k / g) / d₁ := Nat.dvd_of_mem_divisors he₁
      have he₂_dvd : e₂ ∣ (l / g) / d₂ := Nat.dvd_of_mem_divisors he₂
      have hcop_e : e₁.Coprime e₂ :=
        (hcop_q.coprime_dvd_left he₁_dvd).coprime_dvd_right he₂_dvd
      have hd1e1 : d₁ * e₁ ∣ k / g := (Nat.dvd_div_iff_mul_dvd hd₁_dvd).mp he₁_dvd
      have hd2e2 : d₂ * e₂ ∣ l / g := (Nat.dvd_div_iff_mul_dvd hd₂_dvd).mp he₂_dvd
      have hre : d₁ * d₂ * (e₁ * e₂) = (d₁ * e₁) * (d₂ * e₂) := by ring
      have hex1 : exclusive (g * (d₁ * d₂ * (e₁ * e₂))) l = exclusive (g * (d₁ * e₁)) l := by
        rw [hre]
        exact exclusive_mul_right_cancel hk hl hd1e1 hd2e2
      have hex2 : exclusive (g * (d₁ * d₂ * (e₁ * e₂))) k = exclusive (g * (d₂ * e₂)) k := by
        rw [show d₁ * d₂ * (e₁ * e₂) = (d₂ * e₂) * (d₁ * e₁) by ring]
        simpa only [Nat.gcd_comm l k] using
          exclusive_mul_right_cancel hl hk (by rwa [Nat.gcd_comm l k]) (by rwa [Nat.gcd_comm l k])
      have hμ : (ArithmeticFunction.moebius (e₁ * e₂) : ℝ) =
          (ArithmeticFunction.moebius e₁ : ℝ) * (ArithmeticFunction.moebius e₂ : ℝ) := by
        exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e
      change (if Bₛ < exclusive (g * (d₁ * d₂ * (e₁ * e₂))) l ∧
          Bₛ < exclusive (g * (d₁ * d₂ * (e₁ * e₂))) k
          then (ArithmeticFunction.moebius (e₁ * e₂) : ℝ) else 0) =
        (if Bₛ < exclusive (g * (d₁ * e₁)) l then (ArithmeticFunction.moebius e₁ : ℝ) else 0) *
        (if Bₛ < exclusive (g * (d₂ * e₂)) k then (ArithmeticFunction.moebius e₂ : ℝ) else 0)
      rw [hex1, hex2, hμ]
      split_ifs <;> simp_all
    rw [hfactor]
    ring
  · rw [ite_eq_right hgd, ite_eq_right hgd]

theorem F_large_d_eq_four_parts (N a q t D k l R : ℕ) (I : Finset ℕ)
    (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hkK : ⌊(N : ℝ) ^ (1 / 250 : ℝ)⌋₊ < k)
    (hlK : ⌊(N : ℝ) ^ (1 / 250 : ℝ)⌋₊ < l)
    (hgMax : k.gcd l ≤ ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊) :
    let Y := ⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊
    F_large_d N a q t D k l R Y I =
      F_BB N a q t D k l R Y I + F_BA N a q t D k l R Y I +
        F_AB N a q t D k l R Y I +
        (F_AA_count N a q t D k l R Y I - F_AA_dens N a q t D k l R Y I) := by
  intro Y
  let s := k.lcm l
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  have hk : 0 < k := by omega
  have hl : 0 < l := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hgs : g ∣ s := hgk.trans (Nat.dvd_lcm_left k l)
  have hkg : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk hgk) hg
  have hlg : 0 < l / g := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have hsg : 0 < s / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hsg_mul : s / g = (k / g) * (l / g) := lcm_div_gcd_eq_mul k l hk
  have hfull_k : Bₛ < exclusive k l := exclusive_full_gt_Bs N k l hN hkK hl hgMax
  have hfull_l : Bₛ < exclusive l k :=
    exclusive_full_gt_Bs N l k hN hlK hk (by rwa [Nat.gcd_comm])
  have hsg_r : ((s / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsg.ne'
  have hk_r : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hl_r : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hg_r : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hkg_r : ((k / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkg.ne'
  have hlg_r : ((l / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hlg.ne'
  have hmul_k : (g : ℝ) * ((k / g : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgk
  have hmul_l : (g : ℝ) * ((l / g : ℕ) : ℝ) = (l : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgl
  have hmul_sg : ((s / g : ℕ) : ℝ) = ((k / g : ℕ) : ℝ) * ((l / g : ℕ) : ℝ) := by
    exact_mod_cast hsg_mul
  have hmul_s : (g : ℝ) * ((s / g : ℕ) : ℝ) = (s : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgs
  -- Define per-b four-way split
  have hper_b (b : ℕ) :
      (∑ d₁ ∈ (k / g).divisors, ∑ d₂ ∈ (l / g).divisors,
        if g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y then
          ((d₁ * d₂ : ℕ) : ℝ) * discTerm D g (d₁ * d₂) b I *
            C1_coeff N k l d₁ * C2_coeff N k l d₂
        else 0) / ((s / g : ℕ) : ℝ) =
      (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
        ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
            exclusive (g * d₂) k ≤ Bₛ ∧ g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y),
          ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
            ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
              ((d₁ * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
                (ArithmeticFunction.moebius e₂ : ℝ) * discTerm D g (d₁ * d₂) b I) /
        ((s / g : ℕ) : ℝ) +
      (-(∑ d₁ ∈ (k / g).divisors.filter (fun d₁ =>
          exclusive (g * d₁) l ≤ Bₛ ∧ d₁ * l ≤ R ∧ R < d₁ * l * Y),
        ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
          ((g * d₁ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
            discTerm D g (d₁ * (l / g)) b I) / (k : ℝ)) +
      (-(∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
          exclusive (g * d₂) k ≤ Bₛ ∧ d₂ * k ≤ R ∧ R < d₂ * k * Y),
        ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
          ((g * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₂ : ℝ) *
            discTerm D g ((k / g) * d₂) b I) / (l : ℝ)) +
      (if s ≤ R ∧ R < s * Y then
        (((I.filter (fun r => r.Coprime D ∧ r % s = b % s)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (s : ℝ)))
      else 0) := by
    let term := fun d₁ d₂ : ℕ =>
      if g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y then
        ((d₁ * d₂ : ℕ) : ℝ) * discTerm D g (d₁ * d₂) b I *
          C1_coeff N k l d₁ * C2_coeff N k l d₂
      else 0
    -- Split d₁ into ≤ Bₛ and > Bₛ, and d₂ into ≤ Bₛ and > Bₛ
    have hsplit_d1 : (∑ d₁ ∈ (k / g).divisors, ∑ d₂ ∈ (l / g).divisors, term d₁ d₂) =
        (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
          ∑ d₂ ∈ (l / g).divisors, term d₁ d₂) +
        (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l),
          ∑ d₂ ∈ (l / g).divisors, term d₁ d₂) := by
      have hnot : (k / g).divisors.filter (fun d₁ => ¬ exclusive (g * d₁) l ≤ Bₛ) =
          (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l) := by
        ext d₁; simp only [Finset.mem_filter, not_le]
      rw [← hnot, Finset.sum_filter_add_sum_filter_not]
    have hsplit_d2 (S₁ : Finset ℕ) :
        (∑ d₁ ∈ S₁, ∑ d₂ ∈ (l / g).divisors, term d₁ d₂) =
        (∑ d₁ ∈ S₁, ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ), term d₁ d₂) +
        (∑ d₁ ∈ S₁, ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k), term d₁ d₂) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d₁ _
      have hnot : (l / g).divisors.filter (fun d₂ => ¬ exclusive (g * d₂) k ≤ Bₛ) =
          (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k) := by
        ext d₂; simp only [Finset.mem_filter, not_le]
      rw [← hnot, Finset.sum_filter_add_sum_filter_not]
    -- Piece 1: BB
    have hBB : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
        ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ), term d₁ d₂) =
        ∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
          ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
              exclusive (g * d₂) k ≤ Bₛ ∧ g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y),
            ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
              ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
                ((d₁ * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
                  (ArithmeticFunction.moebius e₂ : ℝ) * discTerm D g (d₁ * d₂) b I := by
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      have hd₁m := Finset.mem_filter.mp hd₁
      have hfilt2 : (l / g).divisors.filter (fun d₂ =>
            exclusive (g * d₂) k ≤ Bₛ ∧ g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y) =
          ((l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ)).filter
            (fun d₂ => g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y) := by
        rw [Finset.filter_filter]
      rw [hfilt2]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      have hd₂m := Finset.mem_filter.mp hd₂
      dsimp only [term]
      by_cases hgd : g * (d₁ * d₂) ≤ R ∧ R < g * (d₁ * d₂) * Y
      · rw [ite_eq_left hgd, ite_eq_left hgd]
        rw [C1_eq_of_le hk hl (Nat.dvd_of_mem_divisors hd₁m.1) hd₁m.2 hfull_k]
        rw [C2_eq_C1_swap,
            C1_eq_of_le hl hk (by rw [Nat.gcd_comm]; exact Nat.dvd_of_mem_divisors hd₂m.1)
              (by rw [Nat.gcd_comm]; exact hd₂m.2) hfull_l]
        simp only [Nat.gcd_comm l k, mul_neg, neg_mul, neg_neg]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e₁ _
        apply Finset.sum_congr rfl
        intro e₂ _
        ring
      · rw [ite_eq_right hgd, ite_eq_right hgd]
    -- Piece 2: BA
    have hBA : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ),
        ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k), term d₁ d₂) /
        ((s / g : ℕ) : ℝ) =
        -(∑ d₁ ∈ (k / g).divisors.filter (fun d₁ =>
            exclusive (g * d₁) l ≤ Bₛ ∧ d₁ * l ≤ R ∧ R < d₁ * l * Y),
          ∑ e₁ ∈ ((k / g) / d₁).divisors.filter (fun e₁ => exclusive (g * (d₁ * e₁)) l ≤ Bₛ),
            ((g * d₁ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₁ : ℝ) *
              discTerm D g (d₁ * (l / g)) b I) / (k : ℝ) := by
      have hl_mem : l / g ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hlg.ne'⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hgl]
      have hinner (d₁ : ℕ) (hd₁ : d₁ ∈ (k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ)) :
          (∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k), term d₁ d₂) =
          term d₁ (l / g) := by
        refine Finset.sum_eq_single (l / g) ?_ (fun h => absurd hl_mem h)
        intro d₂ hd₂ hne
        have hd₂m := Finset.mem_filter.mp hd₂
        have hc2 : C2_coeff N k l d₂ = 0 := by
          rw [C2_eq_C1_swap,
              C1_eq_of_gt hl hk (by rw [Nat.gcd_comm]; exact Nat.dvd_of_mem_divisors hd₂m.1)
                (by rw [Nat.gcd_comm]; exact hd₂m.2)]
          rw [Nat.gcd_comm l k, ite_eq_right hne]
        dsimp only [term]
        rw [hc2, mul_zero, ite_self]
      rw [Finset.sum_congr rfl hinner]
      have hfilt1 : (k / g).divisors.filter (fun d₁ =>
            exclusive (g * d₁) l ≤ Bₛ ∧ d₁ * l ≤ R ∧ R < d₁ * l * Y) =
          ((k / g).divisors.filter (fun d₁ => exclusive (g * d₁) l ≤ Bₛ)).filter
            (fun d₁ => d₁ * l ≤ R ∧ R < d₁ * l * Y) := by
        rw [Finset.filter_filter]
      rw [hfilt1]
      conv_rhs => rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      rw [Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      have hd₁m := Finset.mem_filter.mp hd₁
      have hgd_eq : g * (d₁ * (l / g)) = d₁ * l := by
        rw [mul_left_comm, Nat.mul_div_cancel' hgl]
      have hc2_one : C2_coeff N k l (l / g) = 1 := by
        rw [C2_eq_C1_swap,
            C1_eq_of_gt hl hk (by rw [Nat.gcd_comm])
              (by rw [Nat.gcd_comm, Nat.mul_div_cancel' hgl]; exact hfull_l)]
        rw [Nat.gcd_comm l k, ite_eq_left rfl]
      dsimp only [term]
      rw [hgd_eq, hc2_one, mul_one]
      by_cases hcond : d₁ * l ≤ R ∧ R < d₁ * l * Y
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        rw [C1_eq_of_le hk hl (Nat.dvd_of_mem_divisors hd₁m.1) hd₁m.2 hfull_k]
        rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div,
            ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e₁ _
        push_cast
        rw [hmul_sg, ← hmul_k]
        field_simp [hg_r, hkg_r, hlg_r]
      · rw [ite_eq_right hcond, ite_eq_right hcond, zero_div, neg_zero, zero_div]
    -- Piece 3: AB
    have hAB : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l),
        ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ), term d₁ d₂) /
        ((s / g : ℕ) : ℝ) =
        -(∑ d₂ ∈ (l / g).divisors.filter (fun d₂ =>
            exclusive (g * d₂) k ≤ Bₛ ∧ d₂ * k ≤ R ∧ R < d₂ * k * Y),
          ∑ e₂ ∈ ((l / g) / d₂).divisors.filter (fun e₂ => exclusive (g * (d₂ * e₂)) k ≤ Bₛ),
            ((g * d₂ : ℕ) : ℝ) * (ArithmeticFunction.moebius e₂ : ℝ) *
              discTerm D g ((k / g) * d₂) b I) / (l : ℝ) := by
      have hk_mem : k / g ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hkg.ne'⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hgk]
      have houter : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l),
          ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ), term d₁ d₂) =
          ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ),
            term (k / g) d₂ := by
        refine Finset.sum_eq_single (k / g) ?_ (fun h => absurd hk_mem h)
        intro d₁ hd₁ hne
        have hd₁m := Finset.mem_filter.mp hd₁
        have hc1 : C1_coeff N k l d₁ = 0 := by
          rw [C1_eq_of_gt hk hl (Nat.dvd_of_mem_divisors hd₁m.1) hd₁m.2, ite_eq_right hne]
        apply Finset.sum_eq_zero
        intro d₂ _
        dsimp only [term]
        rw [hc1, mul_zero, zero_mul, ite_self]
      rw [houter]
      have hfilt2 : (l / g).divisors.filter (fun d₂ =>
            exclusive (g * d₂) k ≤ Bₛ ∧ d₂ * k ≤ R ∧ R < d₂ * k * Y) =
          ((l / g).divisors.filter (fun d₂ => exclusive (g * d₂) k ≤ Bₛ)).filter
            (fun d₂ => d₂ * k ≤ R ∧ R < d₂ * k * Y) := by
        rw [Finset.filter_filter]
      rw [hfilt2]
      conv_rhs => rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      rw [Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      have hd₂m := Finset.mem_filter.mp hd₂
      have hgd_eq : g * ((k / g) * d₂) = d₂ * k := by
        rw [← mul_assoc, Nat.mul_div_cancel' hgk, mul_comm]
      have hc1_one : C1_coeff N k l (k / g) = 1 := by
        rw [C1_eq_of_gt hk hl (dvd_refl _) (by rw [Nat.mul_div_cancel' hgk]; exact hfull_k),
            ite_eq_left rfl]
      dsimp only [term]
      rw [hgd_eq, hc1_one, mul_one]
      by_cases hcond : d₂ * k ≤ R ∧ R < d₂ * k * Y
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        rw [C2_eq_C1_swap,
            C1_eq_of_le hl hk (by rw [Nat.gcd_comm]; exact Nat.dvd_of_mem_divisors hd₂m.1)
              (by rw [Nat.gcd_comm]; exact hd₂m.2) hfull_l]
        simp only [Nat.gcd_comm l k]
        rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div,
            ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro e₂ _
        push_cast
        rw [hmul_sg, ← hmul_l]
        field_simp [hg_r, hkg_r, hlg_r]
      · rw [ite_eq_right hcond, ite_eq_right hcond, zero_div, neg_zero, zero_div]
    -- Piece 4: AA
    have hAA : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l),
        ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k), term d₁ d₂) /
        ((s / g : ℕ) : ℝ) =
        if s ≤ R ∧ R < s * Y then
          (((I.filter (fun r => r.Coprime D ∧ r % s = b % s)).card : ℝ) -
            ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (s : ℝ)))
        else 0 := by
      have hk_mem : k / g ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hkg.ne'⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hgk]
      have hl_mem : l / g ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, hlg.ne'⟩, ?_⟩
        rwa [Nat.mul_div_cancel' hgl]
      have h1 : (∑ d₁ ∈ (k / g).divisors.filter (fun d₁ => Bₛ < exclusive (g * d₁) l),
          ∑ d₂ ∈ (l / g).divisors.filter (fun d₂ => Bₛ < exclusive (g * d₂) k), term d₁ d₂) =
          term (k / g) (l / g) := by
        rw [Finset.sum_eq_single (k / g) _ (fun h => absurd hk_mem h)]
        · refine Finset.sum_eq_single (l / g) ?_ (fun h => absurd hl_mem h)
          intro d₂ hd₂ hne
          have hd₂m := Finset.mem_filter.mp hd₂
          have hc2 : C2_coeff N k l d₂ = 0 := by
            rw [C2_eq_C1_swap,
                C1_eq_of_gt hl hk (by rw [Nat.gcd_comm]; exact Nat.dvd_of_mem_divisors hd₂m.1)
                  (by rw [Nat.gcd_comm]; exact hd₂m.2),
                Nat.gcd_comm l k, ite_eq_right hne]
          dsimp only [term]
          rw [hc2, mul_zero, ite_self]
        · intro d₁ hd₁ hne
          have hd₁m := Finset.mem_filter.mp hd₁
          have hc1 : C1_coeff N k l d₁ = 0 := by
            rw [C1_eq_of_gt hk hl (Nat.dvd_of_mem_divisors hd₁m.1) hd₁m.2, ite_eq_right hne]
          apply Finset.sum_eq_zero
          intro d₂ _
          dsimp only [term]
          rw [hc1, mul_zero, zero_mul, ite_self]
      rw [h1]
      have hgd_eq : g * ((k / g) * (l / g)) = s := by
        rw [← hsg_mul, Nat.mul_div_cancel' hgs]
      have hc1_one : C1_coeff N k l (k / g) = 1 := by
        rw [C1_eq_of_gt hk hl (dvd_refl _) (by rw [Nat.mul_div_cancel' hgk]; exact hfull_k),
            ite_eq_left rfl]
      have hc2_one : C2_coeff N k l (l / g) = 1 := by
        rw [C2_eq_C1_swap,
            C1_eq_of_gt hl hk (by rw [Nat.gcd_comm])
              (by rw [Nat.gcd_comm, Nat.mul_div_cancel' hgl]; exact hfull_l),
            Nat.gcd_comm l k, ite_eq_left rfl]
      dsimp only [term]
      rw [hgd_eq, hc1_one, hc2_one, mul_one, mul_one, ← hsg_mul]
      by_cases hcond : s ≤ R ∧ R < s * Y
      · rw [ite_eq_left hcond, ite_eq_left hcond, mul_div_cancel_left₀ _ hsg_r]
        unfold discTerm
        rw [Nat.mul_div_cancel' hgs, mul_assoc (D : ℝ), hmul_s]
      · rw [ite_eq_right hcond, ite_eq_right hcond, zero_div]
    -- Combine the 4 pieces
    change (∑ d₁ ∈ (k / g).divisors, ∑ d₂ ∈ (l / g).divisors, term d₁ d₂) / ((s / g : ℕ) : ℝ) = _
    rw [hsplit_d1, hsplit_d2, hsplit_d2, add_div, add_div, add_div, hBB, hBA, hAB, hAA]
    ring
  -- Finally sum over b ∈ crtRoots
  unfold F_large_d F_BB F_BA F_AB F_AA_count F_AA_dens
  dsimp only
  change (∑ b ∈ crtRoots N a q t k l,
    ∑ m ∈ (s / g).divisors.filter (fun m =>
      R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          discTerm D g d b I) / ((s / g : ℕ) : ℝ) = _
  rw [Finset.sum_congr rfl (fun b _ => inner_large_d_eq_product N D k l R b I hN hk hl hgMax)]
  rw [Finset.sum_div]
  rw [Finset.sum_congr rfl (fun b _ => hper_b b)]
  simp only [Finset.sum_add_distrib, Finset.sum_div, neg_div, Finset.sum_neg_distrib]
  have hAA_sum : (∑ b ∈ crtRoots N a q t k l,
      if s ≤ R ∧ R < s * Y then
        (((I.filter (fun r => r.Coprime D ∧ r % s = b % s)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (s : ℝ)))
      else 0) =
      (if s ≤ R ∧ R < s * Y then
        ∑ b ∈ crtRoots N a q t k l,
          ((I.filter (fun r => r.Coprime D ∧ r % s = b % s)).card : ℝ)
      else 0) -
      (if s ≤ R ∧ R < s * Y then
        ∑ _b ∈ crtRoots N a q t k l,
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (s : ℝ))
      else 0) := by
    by_cases hcond : s ≤ R ∧ R < s * Y
    · simp only [ite_eq_left hcond, Finset.sum_sub_distrib]
    · simp only [ite_eq_right hcond, Finset.sum_const_zero, sub_self]
  rw [hAA_sum]

end

end GoldbachDenseDivisors
