import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime

/- TriExtra -/
section

/-! Counting the possible exceptional parts of the shift.
Separate the prime multiplicities modulo a fixed integer k.  The reduced
part divides a fixed power of 2x and the remaining kth power has small base. -/

open Finset Filter
namespace Tri

private theorem factor_split {n b k : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hk : 0 < k) (hs : n.primeFactors ⊆ b.primeFactors) :
    ∃ d r : ℕ, d ∣ b^k ∧ 0 < r ∧ r^k ≤ n ∧ n = d*r^k := by
  let d := ∏ p ∈ n.primeFactors, p^(n.factorization p % k)
  let r := ∏ p ∈ n.primeFactors, p^(n.factorization p / k)
  have hd : d ∣ b^k := by
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd ((Nat.prod_primeFactors_dvd_iff hb.ne').mpr hs) k)
    rw [← Finset.prod_pow]
    exact prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (Nat.mod_lt _ hk).le
  have hr : 0 < r := prod_pos fun _ h =>
    pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  have he : n = d*r^k := by
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans ?_
    unfold d r
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← pow_mul', ← pow_add, Nat.mod_add_div]
  exact ⟨d,r,hd,hr,Nat.le_of_dvd hn ⟨d,he.trans (mul_comm _ _)⟩,he⟩

private theorem extra_card {k x N : ℕ} (hk : 0 < k) (hx : 0 < x) (hN : N ≤ x)
    (hL : 0 ≤ L x) (hpow : L x ^ k = x)
    (ht : (((2*x)^k).divisors.card:ℝ) ≤ L x) :
    (((Icc 1 N).image (extra x)).card:ℝ) ≤ L x ^ 2 := by
  let P := ((2*x)^k).divisors ×ˢ Icc 1 ⌊L x⌋₊
  have hsub : (Icc 1 N).image (extra x) ⊆ P.image (fun z => z.1 * z.2^k) := by
    intro n hn
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hn
    obtain ⟨hf₁,hf₂⟩ := mem_Icc.mp hf
    have hd : extra x f ∣ f := Nat.gcd_dvd_left _ _
    have hh : (extra x f).primeFactors ⊆ (2*x).primeFactors := by
      have hb : (2*x)^f ≠ 0 := by positivity
      have hp := Nat.primeFactors_mono (Nat.gcd_dvd_right f ((2*x)^f)) hb
      rwa [Nat.primeFactors_pow _ (show f ≠ 0 by omega)] at hp
    obtain ⟨d,r,h₁,h₂,h₃,h₄⟩ := factor_split (Nat.pos_of_dvd_of_pos hd hf₁)
      (by positivity : 0 < 2*x) hk hh
    have hr : (r:ℝ) ≤ L x := by
      apply le_of_pow_le_pow_left₀ hk.ne' hL
      rw [hpow]
      exact_mod_cast h₃.trans ((Nat.le_of_dvd hf₁ hd).trans (hf₂.trans hN))
    exact mem_image.mpr ⟨(d,r), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨h₁, by positivity⟩, mem_Icc.mpr ⟨h₂, Nat.le_floor hr⟩⟩, h₄.symm⟩
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans ?_
  unfold P
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, sq]
  exact mul_le_mul ht (Nat.floor_le hL) (Nat.cast_nonneg _) hL

private theorem extra_count (x N : ℕ) :
    (∑ f ∈ Icc 1 N, extra x f) ≤ N*((Icc 1 N).image (extra x)).card := by
  let T := (Icc 1 N).image (extra x)
  have hf : ∀ f ∈ Icc 1 N, extra x f ∈ T := fun f h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _ ∈ T, N := by
      apply sum_le_sum
      intro d _
      let S := (Icc 1 N).filter fun f => extra x f = d
      have hc : S ⊆ (range N.succ).filter fun f => f ≠ 0 ∧ d ∣ f := by
        intro f h
        obtain ⟨h,he⟩ := mem_filter.mp h
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, ?_⟩
        rw [← he]
        exact Nat.gcd_dvd_left _ _
      calc
        _ = ∑ _ ∈ S, d := sum_congr rfl fun _ h => (mem_filter.mp h).2
        _ ≤ N := by
          rw [sum_const, smul_eq_mul]
          have hl := card_le_card hc
          rw [Nat.card_multiples'] at hl
          exact (Nat.mul_le_mul_right _ hl).trans (Nat.div_mul_le_self _ _)
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]


theorem extra_at : ∀ᶠ x : ℕ in atTop, ExtraAt x := by
  obtain ⟨k, hk, hLk⟩ : ∃ k : ℕ, 0 < k ∧ ∀ x : ℕ, L x ^ k = x := by
    refine ⟨1000000, by decide, fun x => ?_⟩
    rw [l_pow]
    norm_num
  obtain ⟨A, hA⟩ := eventually_atTop.mp (Tri.tau_eventually_aux (k*(2*k)))
  filter_upwards [l_big A, l_big 2, eventually_ge_atTop 2] with x hA' hL hx
  have hx' : 0 < x := by omega
  have hl : 0 ≤ L x := by linarith only [hL]
  have hτ : (((2*x)^k).divisors.card:ℝ) ≤ L x := by
    apply hA _ hA' _ (by positivity)
    rw [pow_mul, hLk, pow_mul, ← Nat.cast_pow]
    exact_mod_cast Nat.pow_le_pow_left (show 2*x ≤ x^2 by nlinarith) k
  intro N hN
  have hc := extra_card hk hx' hN hl (hLk x) hτ
  have hsum : (∑ f ∈ Icc 1 N, (extra x f:ℝ)) ≤ (N:ℝ)*L x^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N))
    exact_mod_cast extra_count x N
  have habs : L x ^ 2 + 1 ≤ L x ^ 5 := by
    calc
      _ ≤ L x ^ 2 * 2 := by nlinarith only [hL]
      _ ≤ L x ^ 3 := by rw [pow_succ _ 2]; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one]
  exact (add_le_add_left hsum (N:ℝ)).trans
    (by simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg N))

end Tri

end
