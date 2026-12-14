import Mathlib

namespace TrPrime

open Finset Filter
open scoped Topology

noncomputable section

def θ (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

theorem theta_exact (q a n : ℕ) (ha : 0 < a) (hu : a < q) :
    (∑ t ∈ range n, θ (q*t+a)) =
    ∑ p ∈ (Ioc 0 (q*n)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), Real.log p := by
  have hq : 0 < q := by omega
  unfold θ
  rw [← sum_filter]
  apply sum_bij (fun t _ => q*t+a)
  · intro t ht
    obtain ⟨tn,pt⟩ := mem_filter.mp ht
    have ht' := Nat.mul_le_mul_left q (show t+1 ≤ n from mem_range.mp tn)
    rw [Nat.mul_succ] at ht'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,pt,by
      simp [Nat.ModEq, Nat.add_mod]⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hij)
  · intro p hp
    obtain ⟨hp,pp,eq⟩ := mem_filter.mp hp
    have ep : p % q = a := Eq.trans eq (Nat.mod_eq_of_lt hu)
    have e : q*(p/q) + a = p := by rw [← ep, Nat.div_add_mod]
    have hn : p/q < n := by
      have := (mem_Ioc.mp hp).2
      by_contra! he
      have := Nat.mul_le_mul_left q he
      omega
    exact ⟨p/q,mem_filter.mpr ⟨mem_range.mpr hn,by rwa [e]⟩,e⟩
  · exact fun _ _ => rfl

theorem theta_limit (q a : ℕ) (ha : 0 < a) (hu : a < q) (hc : a.Coprime q) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, θ (q*t+a)) / (n:ℝ))
      atTop (𝓝 ((q:ℝ) / (q.totient:ℝ))) := by
  have hq : 0 < q := by omega
  let : NeZero q := ⟨hq.ne'⟩
  have ht : Tendsto (fun n : ℕ => ((q*n:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul]
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have h := ((Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hc).comp ht).const_mul (q:ℝ)
  rw [div_eq_mul_inv]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.floor_natCast, theta_exact q a n ha hu]
  push_cast
  field_simp

theorem totient {W k : ℕ} (hk : 0 < k) (hw : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    (W*k).totient = k * W.totient := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k = 1
    · simp [he]
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨l,rfl⟩ := hpk
    have hl : 0 < l := Nat.pos_of_mul_pos_left hk
    have hlp : l < p*l := by nlinarith [hp.two_le]
    have hpw := hw p hp (by simpa using Nat.mul_le_mul_left p hl)
    rw [show W*(p*l) = p*(W*l) by ring,
      Nat.totient_mul_of_dvd (dvd_mul_of_dvd_left hpw l),
      ih l hlp hl (fun r h hr => hw r h (hr.trans hlp.le)),mul_assoc]

theorem coprime {W b k j : ℕ} (hb : b.Coprime W) (hk : 0 < k)
    (hw : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) : (W*j+b).Coprime (W*k) := by
  have h0 : (W*j+b).Coprime W := by simpa using hb
  refine Nat.coprime_mul_iff_right.mpr ⟨h0,?_⟩
  by_contra hn
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact hp.not_dvd_one (h0.gcd_eq_one ▸ Nat.dvd_gcd hp1 (hw p hp (Nat.le_of_dvd hk hp2)))

end
end TrPrime


namespace TrPrime

open Finset Filter
open scoped Topology
noncomputable section

def weight (W b i : ℕ) : ℝ := (W.totient : ℝ) / W * θ (W*i+b)

theorem wlim {W b k j : ℕ} (hW : 1 ≤ W) (hb : 0 < b) (hb' : b < W) (hcop : b.Coprime W)
    (hk : 0 < k) (hj : j < k) (hw : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, (weight W b (k*t+j) - 1)) / (n:ℝ))
      atTop (𝓝 0) := by
  have he : W*j+b < W*k := by
    have := Nat.mul_le_mul_left W (show j+1 ≤ k from hj)
    rw [Nat.mul_succ] at this
    omega
  have h := theta_limit (W*k) (W*j+b) (by omega) he (coprime hcop hk hw)
  have h₁ := (h.const_mul ((W.totient:ℝ) / W)).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hw' : (W:ℝ) ≠ 0 := by positivity
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hφ : (W.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
  rw [totient hk hw, Nat.cast_mul, Nat.cast_mul,
    show (W.totient:ℝ) / W * (W*k / (k*W.totient:ℝ)) - 1 = 0 by field_simp; ring] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [weight, show ∀ t : ℕ, W*(k*t+j)+b = W*k*t+(W*j+b) by intro t;ring,
    sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hnp : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem residue {n k j : ℕ} (hj : j < k) (f : ℕ → ℝ) :
    ∃ m ≤ n, (∑ i ∈ (range n).filter (fun i => i % k = j), f i) =
       ∑ t ∈ range m, f (k*t+j) := by
  have hk : 0 < k := by omega
  let m := (n + k - 1 - j)/k
  have iff' (t : ℕ) : t < m ↔ k*t+j < n := by
    unfold m
    rw [Nat.lt_div_iff_mul_lt hk, mul_comm t k]
    omega
  refine ⟨m, ?_, ?_⟩
  · by_contra! h
    have := (iff' n).mp h
    have := Nat.le_mul_of_pos_left n hk
    omega
  symm
  apply sum_bij (fun t _ => k*t+j)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr ((iff' t).mp (mem_range.mp ht)),
      by rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]⟩
  · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel h)
  · intro i hi
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    have he : k*(i/k)+j = i := by rw [← eq,Nat.div_add_mod]
    exact ⟨i/k,mem_range.mpr ((iff' _).mpr (by rw [he];exact mem_range.mp hi)),he⟩
  · exact fun _ _ => rfl

theorem uniform {f : ℕ → ℝ} (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ n ≤ M, |f n| ≤ ε * (M:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((h.norm.eventually (gt_mem_nhds (by simpa using hε : ‖(0:ℝ)‖ < ε))).and (eventually_gt_atTop 0))
  have hB := (Tendsto.const_mul_atTop hε (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (∑ n ∈ range N, |f n|)
  filter_upwards [hB] with M hM
  intro n hn
  rcases lt_or_ge n N with h' | h'
  · exact (single_le_sum (f:=fun i => |f i|) (fun i _ => abs_nonneg _) (mem_range.mpr h')).trans hM
  obtain ⟨hl,h0⟩ := hN n h'
  change ‖f n / (n:ℝ)‖ < ε at hl
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hl
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hl).le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hε.le)

end
end TrPrime
