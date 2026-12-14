import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APNearSum

/-! Recover an arbitrary interval of near moduli from closed dyadic blocks.
The powers of two below x form a divisor set, so the same divisor estimate
that bounds the coefficients also bounds the number of blocks. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh.Sharp

def BlockPay (x : ℕ) : Prop :=
  ∀ {a : ℤ} {c b y Q N : ℕ}, Basic x a c b → y ≤ x → Near x Q → N ≤ 2*Q →
    |∑ q ∈ mods a c b Q N, projected a q y x| ≤ (x : ℝ) / L x ^ 249

private theorem split_sum (a : ℤ) (c b Q v : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ mods a c b Q v, f q) =
    (∑ q ∈ mods a c b Q (min v (2*Q-1)), f q) +
      ∑ q ∈ mods a c b (2*Q) v, f q := by
  have hlo : (mods a c b Q v).filter (fun q => q < 2*Q) =
      mods a c b Q (min v (2*Q-1)) := by
    ext q
    simp only [mods, mem_filter, mem_Icc]
    omega
  have hhi : (mods a c b Q v).filter (fun q => ¬q < 2*Q) =
      mods a c b (2*Q) v := by
    ext q
    simp only [mods, mem_filter, mem_Icc]
    omega
  rw [← hlo, ← hhi, sum_filter_add_sum_filter_not]

private theorem dyadic {x c b y v : ℕ} {a : ℤ}
    (h : BlockPay x) (hb : Basic x a c b) (hy : y ≤ x)
    (hv : (v : ℝ) ≤ Real.sqrt x * L x ^ 500) (k Q : ℕ)
    (hQ : Real.sqrt x / L x ^ 500 ≤ (Q:ℝ)) (hvQ : v < 2^k * Q) :
    |∑ q ∈ mods a c b Q v, projected a q y x| ≤ (k : ℝ) * ((x:ℝ) / L x ^ 249) := by
  have hl : 1 ≤ L x := one_le_L ((show 1 ≤ 2 by decide).trans hb.hx)
  induction k generalizing Q with
  | zero =>
    simp only [pow_zero, one_mul] at hvQ
    simp [mods, Icc_eq_empty_of_lt hvQ]
  | succ k ih =>
    by_cases hqv : Q ≤ v
    · have hn : Near x Q := ⟨hQ, (Nat.cast_le.mpr hqv).trans hv⟩
      have hp := h hb hy hn (show min v (2*Q-1) ≤ 2*Q by omega)
      have ht := ih (2*Q) (hQ.trans (Nat.cast_le.mpr (by omega : Q ≤ 2*Q))) (by
        rwa [pow_succ, mul_assoc] at hvQ)
      rw [split_sum a c b Q v (fun q => projected a q y x), Nat.cast_succ, add_mul, one_mul, add_comm ((k:ℝ) * _)]
      exact (abs_add_le _ _).trans (add_le_add hp ht)
    · have he := Icc_eq_empty_of_lt (lt_of_not_ge hqv)
      simp only [mods, he, filter_empty, sum_empty, abs_zero]
      positivity

private theorem levels {x : ℕ} (hx : 1 ≤ x)
    (ht : ∀ n : ℕ, n ≤ x^10 → (n.divisors.card : ℝ) ≤ L x) :
    ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ L x := by
  have hp : 2^(Nat.log 2 x) ≤ x^10 :=
    (Nat.pow_log_le_self 2 (by omega : x ≠ 0)).trans (Nat.le_self_pow (by decide) x)
  simpa only [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] using ht _ hp

theorem reduce (h : ∀ᶠ x : ℕ in atTop, BlockPay x) : ProjectedBound := by
  filter_upwards [h, tau_small] with x hh ht
  intro a c b y u v hb hy hv
  have hx : 1 ≤ x := (le_trans (by decide) hb.hx)
  have hl := one_le_L hx
  let s := (mods a c b u v).filter (Near x)
  change |∑ q ∈ s, projected a q y x| ≤ _
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he, sum_empty, abs_zero]
    positivity
  let Q := s.min' he
  obtain ⟨hm,hn⟩ := mem_filter.mp (s.min'_mem he)
  obtain ⟨hi,hc⟩ := mem_filter.mp hm
  have hs : s = mods a c b Q v := by
    ext q
    constructor
    · intro hq
      obtain ⟨hi',hc'⟩ := mem_filter.mp (mem_filter.mp hq).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨s.min'_le q hq, (mem_Icc.mp hi').2⟩, hc'⟩
    · intro hq
      obtain ⟨hi',hc'⟩ := mem_filter.mp hq
      obtain ⟨hQq,hqv⟩ := mem_Icc.mp hi'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_Icc.mp hi).1.trans hQq,hqv⟩,hc'⟩,
        hn.1.trans (Nat.cast_le.mpr hQq), (Nat.cast_le.mpr hqv).trans hv⟩
  have hvx : v ≤ x := Nat.cast_le.mp (hv.trans (sqrt_le_X hx))
  have hvQ : v < 2^(Nat.log 2 x + 1) * Q :=
    (hvx.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)).trans_le
      (Nat.le_mul_of_pos_right _ hc.1)
  rw [hs]
  apply (dyadic hh hb hy hv _ Q hn.1 hvQ).trans
  apply (mul_le_mul_of_nonneg_right (levels hx ht) (by positivity : 0 ≤ (x:ℝ) / L x ^ 249)).trans
  rw [← mul_div_assoc, mul_comm (L x) (x:ℝ)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (Nat.cast_nonneg _)

end TDAP.Mesh.Sharp
end
