import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.PrimeInterval

namespace OriginSieve
open Filter Finset ChenCore SieveDirect

lemma error_size {N d X : ℕ} {C : ℝ} (hN : 2 ≤ N)
    (hL : 1000000 ≤ Real.log N) (hc : 0 < C) (hd : d^3 ≤ N^2)
    (hx : d*X ≤ N) (hx1 : 2 ≤ X) (hxN : X ≤ N)
    (hb : Real.log N ^ 2 ≤ 1/(1000000*(1+4*C)) *
      (N:ℝ)^(697/800-5/6:ℝ)) :
    (d:ℝ) + (d:ℝ) * (C * Real.sqrt X * Real.log (2*(X:ℝ))^2) ≤
      (N:ℝ)^(697/800:ℝ) / 1000000 := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hx2 : (2:ℝ) ≤ X := by exact_mod_cast hx1
  have hx' : (X:ℝ) ≤ N := by exact_mod_cast hxN
  have hlu := Real.log_le_log (by positivity : (0:ℝ) < 2*X)
    (show 2*(X:ℝ) ≤ (N:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlu
  norm_num at hlu
  have hls := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*X)) hlu 2
  let V := (N:ℝ)^(5/6:ℝ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hdv : (d:ℝ) ≤ V := (d_small (by omega) hd).trans
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have he : (d:ℝ) * Real.sqrt X ≤ V := sqrt_error (by omega) hd hx
  calc
    _ = d + C * ((d:ℝ)*Real.sqrt X) * Real.log (2*(X:ℝ))^2 := by ring
    _ ≤ V + C*V*(2*Real.log N)^2 := by gcongr
    _ ≤ (1+4*C) * V * Real.log N ^ 2 := by
      have hl : 1 ≤ Real.log N ^ 2 := one_le_pow₀ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hl hv]
    _ ≤ (1+4*C) * V * (1/(1000000*(1+4*C)) * (N:ℝ)^(697/800-5/6:ℝ)) := by gcongr
    _ = _ := by
      unfold V
      rw [Real.rpow_sub (by positivity : (0:ℝ) < N)]
      field_simp

def lastPrimes (N T d : ℕ) := primeInterval (bot N T d) (top N T d)

lemma slices :
    ∀ᶠ N : ℕ in atTop, ∀ T d : ℕ, eligible N T → 20 ≤ T → 1 ≤ d →
      32*d ≤ N → d^3 ≤ N^2 →
      (d:ℝ) * (lastPrimes N T d).card * (Real.log N - Real.log d) ≤
        10003/10000 * (lengthI T : ℝ) := by
  obtain ⟨C,hc,hp⟩ := grh_primeInterval_card_mul_log_le
  obtain ⟨B,hB,hb⟩ := exists_nat_log_pow_le_rpow (c := 1/(1000000*(1+4*C)))
    (α := 697/800-5/6) (by positivity) (by norm_num) 2
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop B,lg.eventually_ge_atTop 1000000] with N hN hl
  intro T d hT ht hd hs hd3
  change 1000000 ≤ Real.log N at hl
  obtain ⟨hl2,hlx,hxn,hxl,hdx,hdw⟩ := endpoint_facts ht hT.1 hd hs
  have hlog := log_compare hl hd hl2 hd3 hxl (by omega)
  have hcost := error_size (by omega) hl hc hd3 hdx (hl2.trans hlx) hxn (hb N hN)
  have hlen : (T:ℝ) ≤ 5*(lengthI T : ℝ) := by
    exact_mod_cast (show T ≤ 5*lengthI T by unfold lengthI; omega)
  have hdiff : (d:ℝ)*top N T d ≤ lengthI T + (d:ℝ)*bot N T d + d := by exact_mod_cast hdw
  have h := mul_le_mul_of_nonneg_left (hp _ _ hl2 hlx) (Nat.cast_nonneg (α := ℝ) d)
  unfold lastPrimes
  refine (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (d:ℝ)*((primeInterval (bot N T d) (top N T d)).card:ℝ))).trans ?_
  linarith only [h,hcost,hlen,hdiff,hT.2,Nat.cast_nonneg (α := ℝ) (lengthI T)]
end OriginSieve
