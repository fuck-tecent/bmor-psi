import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base

/-! Absorb the uniform and the high-density local row bounds at the chosen powers. -/

namespace TFI

private theorem row_first {x k p l E : ℝ}
    (hk : 1000000 ≤ k) (hp0 : 0 < p) (hp : p ≤ 2 * k^20) (hx : 1 ≤ x)
    (hl : l ≤ k / 1000000)
    (hs : E ≤ 4 * (10000 * p * (x*l)) + 32) : E ≤ k^21*x := by
  have hk' : 1 ≤ k := by linarith
  have hm : 1000000 ≤ k^21*x := calc
    _ ≤ k := hk
    _ ≤ k^21 := by simpa only [pow_one] using (pow_le_pow_right₀ hk' (show 1 ≤ 21 by decide))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hx
  calc
    _ ≤ 4 * (10000 * p * (x*(k/1000000))) + 32 := hs.trans (by gcongr)
    _ ≤ 4 * (10000 * (2*k^20) * (x*(k/1000000))) + 32 := by gcongr
    _ = 2 / 25 * (k^21*x) + 32 := by ring
    _ ≤ _ := by linarith

private theorem row_strong {x k p l m E : ℝ}
    (hk : 1000000 ≤ k) (hp : p ≤ 2 * k^20) (hx : 1 ≤ x)
    (hl0 : 0 ≤ l) (hl : l ≤ k / 1000000)
    (hs : 1000 * p * (x*l) ≤ m^2 → E ≤ 4 * (121*p * ((x*l) / m)^2) + 32)
    (hxk : k^63 ≤ x) (hm : x ≤ m * (2*k^21)) : E ≤ k^65 := by
  have hk' : 1 ≤ k := by linarith
  have hm0 : 0 < m := pos_of_mul_pos_left
    ((zero_lt_one.trans_le hx).trans_le hm) (by positivity)
  have htest : 1000 * p * (x*l) ≤ m^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*k^21)^2)
    calc
      _ ≤ 1000 * (2*k^20) * (x*(k/1000000)) * (2*k^21)^2 := by gcongr
      _ = 1 / 125 * x * k^63 := by ring
      _ ≤ 1 / 125 * x * x := by gcongr
      _ ≤ x^2 := by nlinarith [sq_nonneg x]
      _ ≤ (m * (2*k^21))^2 := by gcongr
      _ = _ := mul_pow _ _ _
  have hratio : x*l/m ≤ k^22 := by
    apply (div_le_iff₀ hm0).mpr
    calc
      _ ≤ m * (2*k^21) * (k/1000000) := by gcongr
      _ = (k^22 * m) / 500000 := by ring
      _ ≤ _ := div_le_self (by positivity) (by norm_num)
  calc
    _ ≤ 4 * (121*(2*k^20) * (k^22)^2) + 32 := (hs htest).trans (by gcongr)
    _ = 968 * k^64 + 32 := by ring
    _ ≤ 1000 * k^64 := by linarith only [one_le_pow₀ hk' (n := 64)]
    _ ≤ k * k^64 := by gcongr; linarith
    _ = _ := by ring

theorem row_power {K N q : ℕ} {E : ℝ} (hK : 10^6 ≤ K) (hq : q ≤ 2*K^20)
    (hq0 : 0 < q) (hN : 1 ≤ N) (hl : Real.log N ^ 2 ≤ (K:ℝ) / 1000000)
    (hS : E ≤ 4*(10000*(q:ℝ)*H N)+32)
    (hL : 1000*(q:ℝ)*H N ≤ (mu N q)^2 → E ≤ 4*(121*(q:ℝ)*(H N / mu N q)^2)+32)
    (hadm : 0 < (Adm N q).card) :
    E ≤ (K:ℝ)^21*N ∧ (K^63 ≤ N → (N:ℝ) ≤ M N * K → E ≤ (K:ℝ)^65) := by
  have hk : (1000000:ℝ) ≤ K := by exact_mod_cast (show 1000000 ≤ K from hK)
  have hp : (q:ℝ) ≤ 2 * (K:ℝ)^20 := by exact_mod_cast hq
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨row_first hk (by exact_mod_cast hq0) hp hx hl hS,?_⟩
  intro hnx hmass
  refine row_strong hk hp hx (sq_nonneg _) hl hL (by exact_mod_cast hnx) ?_
  have hd : ((Adm N q).card:ℝ) ≤ q := by
    exact_mod_cast (Finset.card_filter_le (Finset.range q) _).trans_eq (Finset.card_range q)
  have hpos : ((Adm N q).card:ℝ) ≠ 0 := by exact_mod_cast hadm.ne'
  have hmu : 0 ≤ mu N q := by unfold mu M; positivity
  calc
    _ ≤ M N * K := hmass
    _ = mu N q * (Adm N q).card * K := by rw [mu, div_mul_cancel₀ _ hpos]
    _ ≤ mu N q * q * K := by gcongr
    _ ≤ mu N q * (2*(K:ℝ)^20) * K := by gcongr
    _ = _ := by ring

end TFI
