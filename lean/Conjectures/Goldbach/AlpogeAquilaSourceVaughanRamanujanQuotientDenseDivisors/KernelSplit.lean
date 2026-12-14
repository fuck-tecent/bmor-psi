import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace GoldbachDenseDivisors

noncomputable section

def A_fn (N h U q v : ℕ) : ℝ :=
  ∑ d ∈ (q / v).divisors.filter (fun d =>
      U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
        (N : ℝ) ^ (47 / 100 : ℝ) < ((v * d : ℕ) : ℝ)),
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)

def S_fn (N a q J : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
    x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))

def w_fn (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2

def exclusive (u v : ℕ) : ℕ :=
  ∏ p ∈ u.primeFactors.filter (fun p => ¬ p ^ u.factorization p ∣ v),
    p ^ u.factorization p

def crtRoots (N a q t k l : ℕ) : Finset ℕ :=
  (Finset.range (k.lcm l)).filter (fun b : ℕ =>
    (a * q * b) % k = N % k ∧ (a * t * b) % l = N % l)

def discTerm (D g d b : ℕ) (I : Finset ℕ) : ℝ :=
  (((I.filter (fun r => r.Coprime D ∧ r % (g * d) = b % (g * d))).card : ℝ) -
    ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (g : ℝ) * (d : ℝ)))

def F_dense (N a q t D k l R : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (∑ b ∈ crtRoots N a q t k l,
    ∑ m ∈ (s / g).divisors.filter (fun m =>
      R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          discTerm D g d b I) / ((s / g : ℕ) : ℝ)

def F_small_d (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (∑ b ∈ crtRoots N a q t k l,
    ∑ m ∈ (s / g).divisors.filter (fun m =>
      R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ g * d * Y ≤ R),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          discTerm D g d b I) / ((s / g : ℕ) : ℝ)

def F_large_d (N a q t D k l R Y : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊
  (∑ b ∈ crtRoots N a q t k l,
    ∑ m ∈ (s / g).divisors.filter (fun m =>
      R < g * m ^ 2 ∧ Bₛ < exclusive (g * m) l ∧ Bₛ < exclusive (g * m) k),
      ∑ d ∈ m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y),
        (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
          discTerm D g d b I) / ((s / g : ℕ) : ℝ)

theorem F_dense_eq_small_add_large (N a q t D k l R Y : ℕ) (I : Finset ℕ) :
    F_dense N a q t D k l R I =
      F_small_d N a q t D k l R Y I + F_large_d N a q t D k l R Y I := by
  let g := k.gcd l
  unfold F_dense F_small_d F_large_d
  dsimp only
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  have hdisj : Disjoint
      (m.divisors.filter (fun d => g * d ≤ R ∧ g * d * Y ≤ R))
      (m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (Finset.mem_filter.mp hd1).2.2
    have h2 := (Finset.mem_filter.mp hd2).2.2
    omega
  have hunion : m.divisors.filter (fun d => g * d ≤ R) =
      m.divisors.filter (fun d => g * d ≤ R ∧ g * d * Y ≤ R) ∪
      m.divisors.filter (fun d => g * d ≤ R ∧ R < g * d * Y) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hle⟩
      by_cases hY : g * d * Y ≤ R
      · exact Or.inl ⟨hd, hle, hY⟩
      · exact Or.inr ⟨hd, hle, by omega⟩
    · rintro (⟨hd, hle, _⟩ | ⟨hd, hle, _⟩) <;> exact ⟨hd, hle⟩
  rw [hunion, Finset.sum_union hdisj]

/-! ### Exclusive prime-power lemmas -/

lemma exclusive_pos (u v : ℕ) : 0 < exclusive u v := by
  unfold exclusive
  refine Finset.prod_pos fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hpr.pos _

lemma exclusive_pair_dvd {n k l : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hl : l ≠ 0) (hd : n ∣ k.lcm l) :
    exclusive n l * exclusive n k ∣ n := by
  classical
  let S := n.primeFactors.filter (fun p => ¬ p ^ n.factorization p ∣ l)
  let T := n.primeFactors.filter (fun p => ¬ p ^ n.factorization p ∣ k)
  let f := fun p : ℕ => p ^ n.factorization p
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpT
    obtain ⟨hp, hnl⟩ := Finset.mem_filter.mp hpS
    have hnk := (Finset.mem_filter.mp hpT).2
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hfac := (Nat.factorization_le_iff_dvd hn (Nat.lcm_ne_zero hk hl)).2 hd p
    rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply] at hfac
    change n.factorization p ≤ max (k.factorization p) (l.factorization p) at hfac
    rcases le_max_iff.mp hfac with h | h
    · exact hnk ((hp'.pow_dvd_iff_le_factorization hk).2 h)
    · exact hnl ((hp'.pow_dvd_iff_le_factorization hl).2 h)
  have hsub : S ∪ T ⊆ n.primeFactors :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  change (∏ p ∈ S, f p) * (∏ p ∈ T, f p) ∣ n
  rw [← Finset.prod_union hdis]
  exact (Finset.prod_dvd_prod_of_subset _ _ f hsub).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm)

lemma short_support_bound (N g m k l : ℕ) (hN : 1 ≤ N)
    (hg : 1 ≤ g) (hm : 1 ≤ m) (hk : k ≠ 0) (hl : l ≠ 0)
    (hglcm : g * m ∣ k.lcm l)
    (hgMax : g ≤ ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊)
    (hL : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) l)
    (hR : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * m) k) :
    (N : ℝ) ^ (1 / 6250 : ℝ) < (m : ℝ) := by
  let x := (N : ℝ)
  have hx : 0 < x := by
    dsimp [x]
    exact_mod_cast (show 0 < N by omega)
  let A := x ^ (21 / 200000 : ℝ)
  let B := x ^ (1 / 20000 : ℝ)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hL' : A < (exclusive (g * m) l : ℝ) := (Nat.floor_lt (by positivity)).mp hL
  have hR' : A < (exclusive (g * m) k : ℝ) := (Nat.floor_lt (by positivity)).mp hR
  have hg' : (g : ℝ) ≤ B :=
    (show (g : ℝ) ≤ (⌊B⌋₊ : ℕ) by exact_mod_cast hgMax).trans (Nat.floor_le hB.le)
  have hmul : (exclusive (g * m) l : ℝ) * (exclusive (g * m) k : ℝ) ≤ (g : ℝ) * (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg hm)
      (exclusive_pair_dvd (Nat.mul_pos hg hm).ne' hk hl hglcm)
  have hs : x ^ (1 / 6250 : ℝ) * B = A * A := by
    dsimp [A, B]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  have hc : x ^ (1 / 6250 : ℝ) * B < (m : ℝ) * B := by
    rw [hs]
    calc
      _ < (exclusive (g * m) l : ℝ) * (exclusive (g * m) k : ℝ) :=
        mul_lt_mul_of_pos hL' hR' hA (hA.trans hR')
      _ ≤ (g : ℝ) * (m : ℝ) := hmul
      _ ≤ _ := by rw [mul_comm (m : ℝ)]; exact mul_le_mul_of_nonneg_right hg' (by positivity)
  by_contra hnot
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hB.le)) hc

/-- For `g * d * Y > R` (with `Y = ⌊N^(1/100000)⌋₊`), the long-period filter `R < g * (d * e)^2`
is automatically implied by the two exclusive lower bounds. -/
lemma long_period_redundant (N g d e k l R : ℕ) (hN : 1 ≤ N)
    (hg : 1 ≤ g) (hd : 1 ≤ d) (he : 1 ≤ e) (hk : k ≠ 0) (hl : l ≠ 0)
    (hglcm : g * (d * e) ∣ k.lcm l)
    (hgMax : g ≤ ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊)
    (hL : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * (d * e)) l)
    (hR_excl : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive (g * (d * e)) k)
    (hLargeD : R < g * d * ⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊) :
    R < g * (d * e) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hRsmall : (R : ℝ) ≤ (N : ℝ) ^ (1 / 6250 : ℝ)
  · have hm : (N : ℝ) ^ (1 / 6250 : ℝ) < ((d * e : ℕ) : ℝ) :=
      short_support_bound N g (d * e) k l hN hg (Nat.mul_pos hd he) hk hl hglcm hgMax hL hR_excl
    have hRlt : R < d * e := by exact_mod_cast hRsmall.trans_lt hm
    have h1 : d * e ≤ (d * e) ^ 2 := by
      simpa [pow_two] using Nat.le_mul_of_pos_right (d * e) (Nat.mul_pos hd he)
    have h2 : (d * e) ^ 2 ≤ g * (d * e) ^ 2 := by
      simpa using Nat.mul_le_mul_right ((d * e) ^ 2) hg
    omega
  · push Not at hRsmall
    have hY_le : (⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) :=
      Nat.floor_le (by positivity)
    have hg_le : (g : ℝ) ≤ (N : ℝ) ^ (1 / 20000 : ℝ) :=
      (by exact_mod_cast hgMax : (g : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hgdY : (R : ℝ) < (g : ℝ) * (d : ℝ) * (N : ℝ) ^ (1 / 100000 : ℝ) := by
      have h1 : (R : ℝ) < (g : ℝ) * (d : ℝ) * (⌊(N : ℝ) ^ (1 / 100000 : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hLargeD
      exact h1.trans_le (mul_le_mul_of_nonneg_left hY_le (by positivity))
    have hsq : (R : ℝ) ^ 2 < ((g : ℝ) * (d : ℝ)) ^ 2 * (N : ℝ) ^ (2 / 100000 : ℝ) := by
      have h2 := pow_lt_pow_left₀ hgdY (Nat.cast_nonneg R) (by decide : 2 ≠ 0)
      rw [mul_pow] at h2
      have hp : ((N : ℝ) ^ (1 / 100000 : ℝ)) ^ 2 = (N : ℝ) ^ (2 / 100000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
      rwa [hp] at h2
    have hR_ge : (N : ℝ) ^ (7 / 100000 : ℝ) < (R : ℝ) := by
      have hle : (N : ℝ) ^ (7 / 100000 : ℝ) ≤ (N : ℝ) ^ (1 / 6250 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      exact hle.trans_lt hRsmall
    have hprod_le : (g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ) ≤ (N : ℝ) ^ (7 / 100000 : ℝ) := by
      calc
        (g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ)
            ≤ (N : ℝ) ^ (1 / 20000 : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_right hg_le (by positivity)
        _ = (N : ℝ) ^ (7 / 100000 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
    have hRpos : (0 : ℝ) < (R : ℝ) := (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 6250 : ℝ)).trans hRsmall
    have hgd2 : (R : ℝ) < (g : ℝ) * (d : ℝ) ^ 2 := by
      have hmul : (R : ℝ) * ((g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ)) < (R : ℝ) ^ 2 := by
        rw [pow_two]
        exact mul_lt_mul_of_pos_left (hprod_le.trans_lt hR_ge) hRpos
      have hchain : (R : ℝ) * ((g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ)) <
          ((g : ℝ) * (d : ℝ) ^ 2) * ((g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ)) := by
        calc
          _ < (R : ℝ) ^ 2 := hmul
          _ < ((g : ℝ) * (d : ℝ)) ^ 2 * (N : ℝ) ^ (2 / 100000 : ℝ) := hsq
          _ = ((g : ℝ) * (d : ℝ) ^ 2) * ((g : ℝ) * (N : ℝ) ^ (2 / 100000 : ℝ)) := by ring
      exact lt_of_mul_lt_mul_right hchain (by positivity)
    have hgd2_nat : R < g * d ^ 2 := by exact_mod_cast hgd2
    have hde : d ^ 2 ≤ (d * e) ^ 2 := by
      have : d ≤ d * e := Nat.le_mul_of_pos_right d he
      exact Nat.pow_le_pow_left this 2
    exact lt_of_lt_of_le hgd2_nat (Nat.mul_le_mul_left g hde)

/-! ### Exact coprime factorization of `s / g` and `exclusive` -/

lemma coprime_div_gcd (k l : ℕ) (hk : 0 < k) :
    (k / k.gcd l).Coprime (l / k.gcd l) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left l hk)

lemma lcm_div_gcd_eq_mul (k l : ℕ) (hk : 0 < k) :
    k.lcm l / k.gcd l = (k / k.gcd l) * (l / k.gcd l) := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hgs : g ∣ k.lcm l := hgk.trans (Nat.dvd_lcm_left k l)
  apply Nat.eq_of_mul_eq_mul_left hg
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    g * (g * (k.lcm l / g)) = g * k.lcm l := by rw [Nat.mul_div_cancel' hgs]
    _ = k * l := Nat.gcd_mul_lcm k l
    _ = (g * (k / g)) * (g * (l / g)) := by rw [Nat.mul_div_cancel' hgk, Nat.mul_div_cancel' hgl]
    _ = g * (g * ((k / g) * (l / g))) := by ring

/-- When `u₁ ∣ k/g` and `u₂ ∣ l/g` with `g = k.gcd l`, `exclusive (g * (u₁ * u₂)) l = exclusive (g * u₁) l`. -/
lemma exclusive_mul_right_cancel {k l u₁ u₂ : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hu₁ : u₁ ∣ k / k.gcd l) (hu₂ : u₂ ∣ l / k.gcd l) :
    exclusive (k.gcd l * (u₁ * u₂)) l = exclusive (k.gcd l * u₁) l := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hcop : (k / g).Coprime (l / g) := coprime_div_gcd k l hk
  have hcop_u : u₁.Coprime u₂ := hcop.coprime_dvd_left hu₁ |>.coprime_dvd_right hu₂
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hu₁0 : u₁ ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hu₁
    exact (Nat.div_pos (Nat.le_of_dvd hk hgk) hg).ne' hu₁
  have hu₂0 : u₂ ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hu₂
    exact (Nat.div_pos (Nat.le_of_dvd hl hgl) hg).ne' hu₂
  have hgu1_ne : g * u₁ ≠ 0 := Nat.mul_ne_zero hg.ne' hu₁0
  have hgu12_ne : g * (u₁ * u₂) ≠ 0 := Nat.mul_ne_zero hg.ne' (Nat.mul_ne_zero hu₁0 hu₂0)
  have hgu2_dvd_l : g * u₂ ∣ l := by
    have := Nat.mul_dvd_mul_left g hu₂
    rwa [Nat.mul_div_cancel' hgl] at this
  have hfac_eq : ∀ p : ℕ, p.Prime → ¬ p ^ (g * (u₁ * u₂)).factorization p ∣ l →
      (g * (u₁ * u₂)).factorization p = (g * u₁).factorization p := by
    intro p hp hnd
    have hnot_u2 : ¬ p ∣ u₂ := by
      intro hp2
      have hnot_u1 : ¬ p ∣ u₁ := fun hp1 =>
        hp.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
      have hfac0 : u₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_u1
      have hfac_eq' : (g * (u₁ * u₂)).factorization p = (g * u₂).factorization p := by
        rw [Nat.factorization_mul hg.ne' (Nat.mul_ne_zero hu₁0 hu₂0),
            Nat.factorization_mul hu₁0 hu₂0, Nat.factorization_mul hg.ne' hu₂0,
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hfac0, zero_add]
      rw [hfac_eq'] at hnd
      exact hnd ((Nat.ordProj_dvd (g * u₂) p).trans hgu2_dvd_l)
    have hfac2 : u₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_u2
    rw [Nat.factorization_mul hg.ne' (Nat.mul_ne_zero hu₁0 hu₂0),
        Nat.factorization_mul hu₁0 hu₂0, Nat.factorization_mul hg.ne' hu₁0,
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hfac2, add_zero]
  have hfilt : (g * (u₁ * u₂)).primeFactors.filter
        (fun p => ¬ p ^ (g * (u₁ * u₂)).factorization p ∣ l) =
      (g * u₁).primeFactors.filter (fun p => ¬ p ^ (g * u₁).factorization p ∣ l) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpd, _⟩, hnd⟩
      have heq := hfac_eq p hp hnd
      rw [heq] at hnd
      have hpos : 0 < (g * u₁).factorization p := by
        by_contra h0
        have hz : (g * u₁).factorization p = 0 := by omega
        rw [hz, pow_zero] at hnd
        exact hnd (one_dvd l)
      exact ⟨⟨hp, Nat.dvd_of_factorization_pos hpos.ne', hgu1_ne⟩, hnd⟩
    · rintro ⟨⟨hp, hpd, _⟩, hnd⟩
      have hnot_u2 : ¬ p ∣ u₂ := by
        intro hp2
        have hnot_u1 : ¬ p ∣ u₁ := fun hp1 =>
          hp.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
        have hfac0 : u₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_u1
        have hfg : (g * u₁).factorization p = g.factorization p := by
          rw [Nat.factorization_mul hg.ne' hu₁0, Finsupp.add_apply, hfac0, add_zero]
        rw [hfg] at hnd
        exact hnd ((Nat.ordProj_dvd g p).trans hgl)
      have hfac2 : u₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_u2
      have heq : (g * (u₁ * u₂)).factorization p = (g * u₁).factorization p := by
        rw [Nat.factorization_mul hg.ne' (Nat.mul_ne_zero hu₁0 hu₂0),
            Nat.factorization_mul hu₁0 hu₂0, Nat.factorization_mul hg.ne' hu₁0,
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hfac2, add_zero]
      have hdvd : p ∣ g * (u₁ * u₂) := by
        have : g * u₁ ∣ g * (u₁ * u₂) := ⟨u₂, by ring⟩
        exact hpd.trans this
      exact ⟨⟨hp, hdvd, hgu12_ne⟩, heq.symm ▸ hnd⟩
  unfold exclusive
  rw [hfilt]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hnd := (Finset.mem_filter.mp hp).2
  have hmem : p ∈ (g * (u₁ * u₂)).primeFactors.filter
      (fun p => ¬ p ^ (g * (u₁ * u₂)).factorization p ∣ l) := by
    rwa [hfilt]
  rw [hfac_eq p hp' (Finset.mem_filter.mp hmem).2]

lemma exclusive_dvd_of_dvd {k l u₁ u₁' : ℕ} (hk : 0 < k) (_hl : 0 < l)
    (hu₁ : u₁ ∣ u₁') (hu₁' : u₁' ∣ k / k.gcd l) :
    exclusive (k.gcd l * u₁) l ∣ exclusive (k.gcd l * u₁') l := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hu₁'0 : u₁' ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hu₁'
    exact (Nat.div_pos (Nat.le_of_dvd hk hgk) hg).ne' hu₁'
  have hu₁0 : u₁ ≠ 0 := ne_zero_of_dvd_ne_zero hu₁'0 hu₁
  have hgu_dvd : g * u₁ ∣ g * u₁' := Nat.mul_dvd_mul_left g hu₁
  have hsub : (g * u₁).primeFactors.filter (fun p => ¬ p ^ (g * u₁).factorization p ∣ l) ⊆
      (g * u₁').primeFactors.filter (fun p => ¬ p ^ (g * u₁').factorization p ∣ l) := by
    intro p hp
    obtain ⟨hpm, hnd⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hle : (g * u₁).factorization p ≤ (g * u₁').factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hg.ne' hu₁0) (Nat.mul_ne_zero hg.ne' hu₁'0)).2
        hgu_dvd p
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hpr, (Nat.dvd_of_mem_primeFactors hpm).trans hgu_dvd, Nat.mul_ne_zero hg.ne' hu₁'0⟩, ?_⟩
    intro hdiv
    exact hnd ((Nat.pow_dvd_pow p hle).trans hdiv)
  unfold exclusive
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hle : (g * u₁).factorization p ≤ (g * u₁').factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hg.ne' hu₁0) (Nat.mul_ne_zero hg.ne' hu₁'0)).2
      hgu_dvd p
  exact Nat.pow_dvd_pow p hle

lemma dvd_exclusive_of_dvd_div_gcd {k l u₁ : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hu₁ : u₁ ∣ k / k.gcd l) :
    u₁ ∣ exclusive (k.gcd l * u₁) l := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hcop : (k / g).Coprime (l / g) := coprime_div_gcd k l hk
  have hu₁0 : u₁ ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hu₁
    exact (Nat.div_pos (Nat.le_of_dvd hk hgk) hg).ne' hu₁
  have hgu1_ne : g * u₁ ≠ 0 := Nat.mul_ne_zero hg.ne' hu₁0
  have hsub : u₁.primeFactors ⊆
      (g * u₁).primeFactors.filter (fun p => ¬ p ^ (g * u₁).factorization p ∣ l) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpu1 : p ∣ u₁ := Nat.dvd_of_mem_primeFactors hp
    have hnot_lg : ¬ p ∣ l / g := fun hplg =>
      hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hpu1.trans hu₁) hplg)
    have hfac_lg : (l / g).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_lg
    have hfac_l : l.factorization p = g.factorization p := by
      have hmul : g * (l / g) = l := Nat.mul_div_cancel' hgl
      rw [← hmul, Nat.factorization_mul hg.ne' (Nat.div_pos (Nat.le_of_dvd hl hgl) hg).ne',
          Finsupp.add_apply, hfac_lg, add_zero]
    have hfac_u1_pos : 0 < u₁.factorization p := hpr.factorization_pos_of_dvd hu₁0 hpu1
    have hgt : l.factorization p < (g * u₁).factorization p := by
      rw [Nat.factorization_mul hg.ne' hu₁0, Finsupp.add_apply, hfac_l]
      omega
    refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu1.trans (dvd_mul_left u₁ g), hgu1_ne⟩, ?_⟩
    intro hdiv
    have hle := (hpr.pow_dvd_iff_le_factorization hl.ne').mp hdiv
    omega
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hu₁0]
  unfold exclusive
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hle : u₁.factorization p ≤ (g * u₁).factorization p := by
    rw [Nat.factorization_mul hg.ne' hu₁0, Finsupp.add_apply]; omega
  exact Nat.pow_dvd_pow p hle

lemma exclusive_full_gt_Bs (N k l : ℕ) (hN : 1 ≤ N)
    (hkK : ⌊(N : ℝ) ^ (1 / 250 : ℝ)⌋₊ < k) (hl : 0 < l)
    (hgMax : k.gcd l ≤ ⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊) :
    ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < exclusive k l := by
  let g := k.gcd l
  have hk : 0 < k := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hdvd : k / g ∣ exclusive k l := by
    have h := dvd_exclusive_of_dvd_div_gcd hk hl (dvd_refl (k / g))
    rwa [Nat.mul_div_cancel' hgk] at h
  have hle_ex : k / g ≤ exclusive k l := Nat.le_of_dvd (exclusive_pos k l) hdvd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk' : (N : ℝ) ^ (1 / 250 : ℝ) < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hkK
  have hg' : (g : ℝ) ≤ (N : ℝ) ^ (1 / 20000 : ℝ) :=
    (by exact_mod_cast hgMax : (g : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 20000 : ℝ)⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hB' : (⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (21 / 200000 : ℝ) :=
    Nat.floor_le (by positivity)
  have hprod : (⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ : ℝ) * (g : ℝ) < (k : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (21 / 200000 : ℝ) * (N : ℝ) ^ (1 / 20000 : ℝ) :=
        mul_le_mul hB' hg' (Nat.cast_nonneg g) (by positivity)
      _ = (N : ℝ) ^ (31 / 200000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 250 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ < (k : ℝ) := hk'
  have hprod_nat : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ * g < k := by exact_mod_cast hprod
  have hlt_div : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ < k / g := by
    have : ⌊(N : ℝ) ^ (21 / 200000 : ℝ)⌋₊ * g < (k / g) * g := by
      rwa [Nat.div_mul_cancel hgk]
    exact lt_of_mul_lt_mul_right this (Nat.zero_le g)
  exact lt_of_lt_of_le hlt_div hle_ex

end

end GoldbachDenseDivisors
