import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.PairUpper
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.FinishDefs

/-! The k-th odd prime is at least 2k+1. This suffices for a square-root
bound on the local correction, including the first prime and the empty set. -/

open Finset Filter
noncomputable section
namespace Five.Collision

private lemma factor_count (s : Finset ℕ) (p : ℕ) (hp : p % 2 = 1)
    (hp' : 2 < p) (hs : ∀ q ∈ s, 2 < q ∧ q % 2 = 1) (hlt : ∀ q ∈ s, q < p) :
    2 * s.card + 3 ≤ p := by
  have hh : s.card ≤ (Icc 1 (p / 2 - 1)).card := by
    refine card_le_card_of_injOn (fun q => q / 2) ?_ ?_
    · intro q hq
      obtain ⟨h₂, ho⟩ := hs q hq
      have := hlt q hq
      exact mem_Icc.mpr (show 1 ≤ q / 2 ∧ q / 2 ≤ p / 2 - 1 from ⟨by omega, by omega⟩)
    · intro x hx y hy hxy
      have h := (hs x hx).2
      have g := (hs y hy).2
      change x / 2 = y / 2 at hxy
      omega
  rw [Nat.card_Icc] at hh
  omega

private lemma factor_square (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p ∧ p % 2 = 1) :
    (∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2)) ^ 2 ≤ 4 * (s.card:ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => norm_num
  | insert p s hlt ih =>
    have hp : p ∉ s := fun hp => (lt_irrefl p) (hlt _ hp)
    obtain ⟨h₂, ho⟩ := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, 2 < q ∧ q % 2 = 1 :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hcount : 2 * (s.card:ℝ) + 3 ≤ p := by
      exact_mod_cast factor_count s p ho h₂ hs' hlt
    have hp2 : 2 < (p:ℝ) := by exact_mod_cast h₂
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, mul_pow]
    refine (mul_le_mul_of_nonneg_left (ih hs') (sq_nonneg _)).trans ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hcount) (show 0 ≤ 4 * (p:ℝ) - 6 by linarith)]

private lemma log_count {m n : ℕ} (hm : m ≤ n) :
    m.primeFactors.card ≤ Nat.log 2 n := by
  by_cases hz : m = 0
  · simp [hz]
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ m.primeFactors, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd m)
    _ ≤ n := hm

private lemma correction_square {m n l : ℕ} (hm : m ≤ n) (hl : l = Nat.log 2 n / 20)
    (hl1 : 1 ≤ l) :
    PairUpper.correction m ^ 2 ≤ 161 * (l:ℝ) := by
  let s := m.primeFactors.filter (fun p => 2 < p)
  have hs : ∀ p ∈ s, 2 < p ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact ⟨h,(Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left (by omega)⟩
  refine (factor_square s hs).trans ?_
  have hc := (card_filter_le m.primeFactors (fun p => 2 < p)).trans (log_count hm)
  have hcs : s.card ≤ 40*l := by
    change s.card ≤ Nat.log 2 n at hc
    omega
  have hh : 4*s.card+1 ≤ 161*l := by omega
  exact_mod_cast hh

private lemma length_large (K : ℕ) : ∀ᶠ n : ℕ in atTop, K ≤ Nat.log 2 n / 20 := by
  filter_upwards [eventually_ge_atTop (2^(20*K))] with n hn
  have : 20*K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  omega

private lemma rep_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, l = Nat.log 2 n / 20 →
      ∀ m ≤ n, Even m → rep m ≤ δ * n * (l:ℝ) := by
  obtain ⟨B,hB,h⟩ := PairUpper.uniform
  obtain ⟨K,hK⟩ := exists_nat_ge (161 * B^2 / δ^2)
  filter_upwards [eventually_ge_atTop 1, length_large 1, length_large K]
    with n hn h1 hlarge l hl m hm he
  have hstart : rep m ≤ B * (n:ℝ) * PairUpper.correction m := h n m hn hm he
  have hbound : 161 * B^2 ≤ δ^2 * (l:ℝ) := by
    rw [mul_comm (δ^2)]
    exact (div_le_iff₀ (by positivity)).mp
      (hK.trans (by exact_mod_cast (show K ≤ l by rwa [hl])))
  have hb : B * PairUpper.correction m ≤ δ * (l:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow]
    have hs := correction_square hm hl (by rwa [hl])
    linarith only [mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α:=ℝ) l),
      mul_le_mul_of_nonneg_left hs (sq_nonneg B)]
  refine hstart.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) n)]

theorem loss {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ l : ℕ, l = Nat.log 2 n / 20 →
      (∑ i ∈ Icc 1 l, ∑ a ∈ Icc 1 l, ∑ b ∈ Icc 1 l, ∑ c ∈ Icc 1 l,
        rep (n - (2^i + 2^i + (2^a + 2^b + 2^c)))) ≤ δ * n * (l:ℝ)^5 := by
  filter_upwards [rep_small hδ] with n h he l hl
  have hev : ∀ j ∈ Icc 1 l, Even (2^j : ℕ) :=
    fun j hj => Nat.even_pow.mpr ⟨even_two, by have := (mem_Icc.mp hj).1; omega⟩
  calc
    _ ≤ ∑ _i ∈ Icc 1 l, ∑ _a ∈ Icc 1 l, ∑ _b ∈ Icc 1 l, ∑ _c ∈ Icc 1 l,
        δ * (n:ℝ) * (l:ℝ) := by
      refine sum_le_sum fun i hi => sum_le_sum fun a ha =>
        sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
      exact h l hl _ (Nat.sub_le _ _) (he.tsub
        (((hev i hi).add (hev i hi)).add (((hev a ha).add (hev b hb)).add (hev c hc))))
    _ = _ := by simp; ring

end Five.Collision
