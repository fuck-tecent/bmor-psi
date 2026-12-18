import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.BoxGrowthGeneral

namespace SelectionLeinster

theorem main_power_eventually (n c j k : ℕ) (hn : 1 ≤ n)
    (h : 4*(7+2*c+2*(j+8)*k) ≤ n) :
    7*n^5+2*(c+(j+8)*n^5*k) ≤ n^6/4 := by
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have hp : 1 ≤ n^5 := Nat.one_le_pow _ _ hn
  have hc : c ≤ c*n^5 := by simpa using Nat.mul_le_mul_left c hp
  rw [pow_succ' n 5]
  have hh := Nat.mul_le_mul_right (n^5) h
  have ht := Nat.mul_le_mul_left 8 hc
  calc
    _ ≤ (4*(7+2*c+2*(j+8)*k))*n^5 := by
      calc
        (7*n^5+2*(c+(j+8)*n^5*k))*4 ≤
            (7*n^5+2*(c*n^5+(j+8)*n^5*k))*4 := by gcongr
        _ = (4*(7+2*c+2*(j+8)*k))*n^5 := by ring
    _ ≤ n*n^5 := hh

theorem paper_radius_slack (n : ℕ) (hn : 20 ≤ n) :
    n^6/4-5*n^5 ≤ ((n-10)*n^2)^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have he : (n-10)*n^2 + 10*n^2 = n^3 := by
    rw [← add_mul, Nat.sub_add_cancel (by omega : 10 ≤ n)]
    ring
  have hs : ((n-10)*n^2)^2 + 20*n^5 = n^6+100*n^4 := by
    have hmul := congrArg (fun x : ℕ => x^2) he
    have hh : ((n-10)*n^2)^2 + 20*n^5 =
        (((n-10)*n^2)+10*n^2)^2 + 100*n^4 := by
      have ht := congrArg (fun x : ℕ => 20*n^2*x) he
      push_cast at ht
      nlinarith [ht]
    rw [hh, he]
    ring
  have hpow : (n^6/4)*4 ≤ n^6 := Nat.div_mul_le_self _ _
  by_cases h : 5*n^5 ≤ n^6/4
  · have hde := Nat.sub_add_cancel h
    have heq := congrArg (fun x : ℕ => x*4) hde
    rw [Nat.add_mul] at heq
    omega
  · have h0 : n^6/4-5*n^5=0 := Nat.sub_eq_zero_of_le (by omega)
    simp [h0]

theorem ratio_window_of_sums {M d e ε : ℝ}
    (hM : 0 < M) (hd : M < d) (he : M < e) (hε : ε < 1)
    (hde : d ≤ e) (hE : e ≤ (1+ε)*M) :
    2*(1-ε)/(1+ε) ≤ 2*(2*M-e)/d ∧ 2*(2*M-e)/d < 2 := by
  have hε0 : 0 < ε := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn hM.le
    nlinarith only [he,hE,hh]
  have h1 : 0 < 1+ε := by linarith
  have hd0 : 0 < d := hM.trans hd
  constructor
  · apply (div_le_div_iff₀ h1 hd0).2
    have h := mul_le_mul_of_nonneg_left (hde.trans hE) (show 0 ≤ 2*(1-ε) by linarith)
    have he' : 2*(1-ε)*M ≤ 2*(2*M-e) := by nlinarith only [hE]
    have hh := mul_le_mul_of_nonneg_right he' h1.le
    exact h.trans (by linarith only [hh])
  · apply (div_lt_iff₀ hd0).2
    linarith only [hd,he]

end SelectionLeinster
