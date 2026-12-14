import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Logs


namespace Robin1984
theorem robin_euler_constant_lower : (57721/100000 : ℝ) ≤ Real.eulerMascheroniConstant := by
  have h := gamma_lower 256 (by decide)
  have hh : (61243449/10000000 : ℝ) ≤ (harmonic 256 : ℝ) := by
    have hv : (61243449/10000000 : ℚ) ≤ harmonic 256 := by decide +kernel
    have hc := (Rat.cast_le (K:=ℝ)).2 hv
    push_cast at hc
    exact hc
  have hl : Real.log 256 = 8*Real.log 2 := by rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow];norm_num
  norm_num only [Nat.cast_ofNat] at h
  rw [hl] at h
  linarith only [h,hh,Real.log_two_lt_d9]
end Robin1984
section
namespace Robin1984

def robinLogScaledLower (q : Rat) (k N : Nat) : Rat :=
  (k : Rat) * (693147180559945309 / 1000000000000000000) +
    robinLogLower (q / 2^k) N

def robinLogScaledUpper (q : Rat) (k N : Nat) : Rat :=
  (k : Rat) * (693147180559945310 / 1000000000000000000) +
    robinLogUpper (q / 2^k) N

theorem robin_log_scaled_bounds {q : Rat} (k N : Nat) (hq : (2 : Rat)^k <= q) :
    And ((robinLogScaledLower q k N : Real) <= Real.log (q : Real))
      (Real.log (q : Real) <= (robinLogScaledUpper q k N : Real)) := by
  have hp : (0 : Rat) < (2 : Rat)^k := pow_pos (by norm_num) k
  have hz : (1 : Rat) <= q / 2^k := by
    have h := div_le_div_of_nonneg_right hq hp.le
    simpa only [div_self hp.ne'] using h
  have hEq : (2 : Real)^k * ((q / 2^k : Rat) : Real) = (q : Real) := by
    push_cast
    field_simp
  have h := robin_log_bounds_of_dyadic_bracket
    (q := q / 2^k) (r := q / 2^k) k N hz hz hEq.le hEq.ge
  simpa only [robinLogScaledLower, robinLogScaledUpper, Rat.cast_add, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using h

end Robin1984
end
section
namespace Robin1984

def robinLayerGainRatioRat (c j : Nat) : Rat :=
  1 + ((c : Rat) - 1) / ((c : Rat) * ((c : Rat)^j - 1))

theorem robinLayerGainRatioRat_ge_one {c j : Nat} (hc : 2 <= c) (hj : 0 < j) :
    (1 : Rat) <= robinLayerGainRatioRat c j := by
  have hpow : (1 : Rat) < (c : Rat)^j := by
    exact_mod_cast (Nat.one_lt_pow hj.ne' (by omega : 1 < c))
  have hcR : (2 : Rat) <= c := by exact_mod_cast hc
  unfold robinLayerGainRatioRat
  have h : (0 : Rat) <= ((c : Rat) - 1) / ((c : Rat) * ((c : Rat)^j - 1)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

theorem robinLayerGainRatioRat_cast (c j : Nat) :
    (robinLayerGainRatioRat c j : Real) =
      1 + ((c : Real) - 1) / ((c : Real) * ((c : Real)^j - 1)) := by
  unfold robinLayerGainRatioRat
  push_cast
  rfl

def RobinLayerTopCheck (lambda : Rat) (c j k : Nat) : Prop :=
  And (2 <= c) (And (0 < j) (And (2^k <= c)
    (lambda * robinLogScaledUpper c k 20 <= robinLogLower (robinLayerGainRatioRat c j) 20)))

def RobinLayerNextCheck (lambda : Rat) (c j k : Nat) : Prop :=
  And (2 <= c) (And (0 < j) (And (2^k <= c)
    (robinLogUpper (robinLayerGainRatioRat c j) 20 <= lambda * robinLogScaledLower c k 20)))

instance (lambda : Rat) (c j k : Nat) : Decidable (RobinLayerTopCheck lambda c j k) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))

instance (lambda : Rat) (c j k : Nat) : Decidable (RobinLayerNextCheck lambda c j k) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))

theorem RobinLayerTopCheck.sound {lambda : Rat} {c j k : Nat}
    (hlambda : 0 <= lambda) (h : RobinLayerTopCheck lambda c j k) :
    (lambda : Real) * Real.log c <= Robin1984.FiniteSupport.simplifiedLayerGain c j := by
  have hLog := (robin_log_scaled_bounds (q := (c : Rat)) k 20 (by exact_mod_cast h.2.2.1)).2
  have hGain := robinLogLower_le_log (robinLayerGainRatioRat_ge_one h.1 h.2.1) 20
  have hLam : (0 : Real) <= lambda := by exact_mod_cast hlambda
  have hMul := mul_le_mul_of_nonneg_left hLog hLam
  have hCheck : (lambda : Real) * (robinLogScaledUpper c k 20 : Real) <=
      (robinLogLower (robinLayerGainRatioRat c j) 20 : Real) := by
    exact_mod_cast h.2.2.2
  rw [robinLayerGainRatioRat_cast] at hGain
  exact hMul.trans (hCheck.trans hGain)

theorem RobinLayerNextCheck.sound {lambda : Rat} {c j k : Nat}
    (hlambda : 0 <= lambda) (h : RobinLayerNextCheck lambda c j k) :
    Robin1984.FiniteSupport.simplifiedLayerGain c j <= (lambda : Real) * Real.log c := by
  have hLog := (robin_log_scaled_bounds (q := (c : Rat)) k 20 (by exact_mod_cast h.2.2.1)).1
  have hGain := log_le_robinLogUpper (robinLayerGainRatioRat_ge_one h.1 h.2.1) 20
  have hLam : (0 : Real) <= lambda := by exact_mod_cast hlambda
  have hMul := mul_le_mul_of_nonneg_left hLog hLam
  have hCheck : (robinLogUpper (robinLayerGainRatioRat c j) 20 : Real) <=
      (lambda : Real) * (robinLogScaledLower c k 20 : Real) := by
    exact_mod_cast h.2.2.2
  rw [robinLayerGainRatioRat_cast] at hGain
  exact hGain.trans (hCheck.trans hMul)

def RobinLayerChecks (cuts : List Nat) (lambda : Rat) : Prop :=
  And (0 <= lambda)
    (And (forall i : Fin cuts.length,
      RobinLayerTopCheck lambda cuts[i.val]! (i.val + 1) (Nat.log2 cuts[i.val]!))
    (And (forall i : Fin cuts.length,
      RobinLayerNextCheck lambda (cuts[i.val]! + 1) (i.val + 1) (Nat.log2 (cuts[i.val]! + 1)))
      (RobinLayerNextCheck lambda 2 (cuts.length + 1) 1)))

instance (cuts : List Nat) (lambda : Rat) : Decidable (RobinLayerChecks cuts lambda) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))


theorem RobinLayerChecks.sound {cuts : List Nat} {lambda : Rat}
    (h : RobinLayerChecks cuts lambda) :
    And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0) := by
  apply robinLayerBox_complete_signs
  . intro i hi _
    exact (h.2.1 (Fin.mk i hi)).sound h.1
  . intro i hi
    have hc : 2 <= cuts[i]! := (h.2.1 (Fin.mk i hi)).1
    rw [max_eq_right (by omega : 2 <= cuts[i]! + 1)]
    exact (h.2.2.1 (Fin.mk i hi)).sound h.1
  . exact h.2.2.2.sound h.1

end Robin1984
end
section
namespace Robin1984

def robinRatLogScale (q : Rat) : Nat := Nat.log2 (q.num.natAbs / q.den)

structure RobinFiniteRow where
  lo : Rat
  hi : Rat
  lambda : Rat
  cuts : List Nat
  gainUpper : Rat
  heightExponent : Nat
  heightMantissa : Rat
  logLoLower : Rat
  logHiLower : Rat

def robinFiniteRowHeightLower (r : RobinFiniteRow) : Rat :=
  (r.heightExponent : Rat) * (693147180559945309 / 1000000000000000000) +
    robinLogLower r.heightMantissa 20

def robinFiniteRowObjectiveUpper (r : RobinFiniteRow) : Rat :=
  robinLogScaledUpper r.gainUpper (robinRatLogScale r.gainUpper) 20 -
    r.lambda * robinFiniteRowHeightLower r

def RobinFiniteProductChecks (r : RobinFiniteRow) : Prop :=
  And (1 <= r.gainUpper)
    (And ((2 : Rat)^(robinRatLogScale r.gainUpper) <= r.gainUpper)
    (And (1 <= r.heightMantissa)
    (And ((robinBoxProduct r.cuts (fun v => v.1^(v.2 + 1) - 1) : Rat) <=
      r.gainUpper * (robinBoxProduct r.cuts (fun v => v.1 * (v.1^v.2 - 1)) : Rat))
      ((2 : Rat)^r.heightExponent * r.heightMantissa <=
        (robinBoxProduct r.cuts Prod.fst : Rat)))))

def RobinFiniteEndpointCheck (H ell lambda upper : Rat) : Prop :=
  And (1 < H) (And (1 <= ell)
    (And ((2 : Rat)^(robinRatLogScale H) <= H)
    (And (ell <= robinLogScaledLower H (robinRatLogScale H) 20)
    (And ((2 : Rat)^(robinRatLogScale ell) <= ell)
      (upper < 57721 / 100000 + robinLogScaledLower ell (robinRatLogScale ell) 20 - lambda * H)))))

def RobinFiniteRowChecks (r : RobinFiniteRow) : Prop :=
  And (RobinLayerChecks r.cuts r.lambda)
    (And (RobinFiniteProductChecks r)
    (And (RobinFiniteEndpointCheck r.lo r.logLoLower r.lambda (robinFiniteRowObjectiveUpper r))
      (RobinFiniteEndpointCheck r.hi r.logHiLower r.lambda (robinFiniteRowObjectiveUpper r))))

instance (r : RobinFiniteRow) : Decidable (RobinFiniteProductChecks r) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))

instance (H ell lambda upper : Rat) : Decidable (RobinFiniteEndpointCheck H ell lambda upper) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ (And _ _))))))

instance (r : RobinFiniteRow) : Decidable (RobinFiniteRowChecks r) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ _))))


theorem RobinFiniteProductChecks.sound {r : RobinFiniteRow}
    (hlambda : 0 <= r.lambda) (h : RobinFiniteProductChecks r) :
    (robinLayerBox r.cuts).sum (robinRawEventWeight r.lambda) <=
      (robinFiniteRowObjectiveUpper r : Real) := by
  let A := robinBoxProduct r.cuts (fun v => v.1^(v.2 + 1) - 1)
  let B := robinBoxProduct r.cuts (fun v => v.1 * (v.1^v.2 - 1))
  let Q := robinBoxProduct r.cuts Prod.fst
  have hShape : forall v, Membership.mem (robinLayerBox r.cuts) v -> And (2 <= v.1) (0 < v.2) := by
    intro v hv
    have hm := robinLayerBox_mem.mp hv
    exact And.intro hm.2.2.1.two_le hm.1
  have hPos := robinPacketProducts_pos hShape
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct at hPos
  rw [robinLayerBox_prod, robinLayerBox_prod, robinLayerBox_prod] at hPos
  have hA : (0 : Real) < A := by exact_mod_cast hPos.1
  have hB : (0 : Real) < B := by exact_mod_cast hPos.2.1
  have hQ : (0 : Real) < Q := by exact_mod_cast hPos.2.2
  have hGain : (A : Real) <= (r.gainUpper : Real) * B := by exact_mod_cast h.2.2.2.1
  have hRatio : (A : Real) / B <= (r.gainUpper : Real) := by
    calc
      (A : Real) / B <= ((r.gainUpper : Real) * B) / B :=
        div_le_div_of_nonneg_right hGain hB.le
      _ = r.gainUpper := by field_simp
  have hLogG := Real.log_le_log (div_pos hA hB) hRatio
  rw [Real.log_div hA.ne' hB.ne'] at hLogG
  have hGUpper := (robin_log_scaled_bounds
    (robinRatLogScale r.gainUpper) 20 h.2.1).2
  have hM : (0 : Real) < r.heightMantissa := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) h.2.2.1)
  have hHeight : (2 : Real)^r.heightExponent * (r.heightMantissa : Real) <= Q := by
    exact_mod_cast h.2.2.2.2
  have hLogQ := Real.log_le_log (mul_pos (pow_pos (by norm_num) _) hM) hHeight
  rw [Real.log_mul (by positivity) hM.ne', Real.log_pow] at hLogQ
  have hMLog := robinLogLower_le_log h.2.2.1 20
  have hLog2 := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.1
    (Nat.cast_nonneg r.heightExponent : (0 : Real) <= r.heightExponent)
  have hQLower : (robinFiniteRowHeightLower r : Real) <= Real.log Q := by
    unfold robinFiniteRowHeightLower
    push_cast
    linarith
  have hLam : (0 : Real) <= r.lambda := by exact_mod_cast hlambda
  have hPayment := mul_le_mul_of_nonneg_left hQLower hLam
  rw [robinRawEventWeight_sum_eq_box_products]
  change Real.log A - Real.log B - (r.lambda : Real) * Real.log Q <= _
  unfold robinFiniteRowObjectiveUpper
  push_cast
  linarith

theorem RobinFiniteEndpointCheck.sound {H ell lambda upper : Rat}
    (h : RobinFiniteEndpointCheck H ell lambda upper) :
    (upper : Real) < Real.eulerMascheroniConstant + Real.log (Real.log (H : Real)) -
      (lambda : Real) * H := by
  have hLog := (robin_log_scaled_bounds (robinRatLogScale H) 20 h.2.2.1).1
  have hEll : (ell : Real) <= (robinLogScaledLower H (robinRatLogScale H) 20 : Real) := by
    exact_mod_cast h.2.2.2.1
  have hEllPos : (0 : Real) < ell := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) h.2.1)
  have hLogLog := Real.log_le_log hEllPos (hEll.trans hLog)
  have hEllLog := (robin_log_scaled_bounds (robinRatLogScale ell) 20 h.2.2.2.2.1).1
  have hCmp : (upper : Real) < 57721 / 100000 +
      (robinLogScaledLower ell (robinRatLogScale ell) 20 : Real) - (lambda : Real) * H := by
    have hRaw : (upper : Real) <
        ((57721 / 100000 + robinLogScaledLower ell (robinRatLogScale ell) 20 - lambda * H : Rat) : Real) :=
      Rat.cast_lt.mpr h.2.2.2.2.2
    push_cast at hRaw
    exact hRaw
  linarith [robin_euler_constant_lower]

theorem RobinFiniteRowChecks.sound {r : RobinFiniteRow} (h : RobinFiniteRowChecks r)
    {n : Nat} (hn : 5040 < n)
    (hLo : (r.lo : Real) <= Real.log (n : Real))
    (hHi : Real.log (n : Real) <= (r.hi : Real)) :
    Robin1984.Core.NativeRobinInequality n := by
  have hnPos : 0 < n := by omega
  have hLam : (0 : Real) <= r.lambda := by exact_mod_cast h.1.1
  have hObj := robin_objective_le_finite_box h.1.sound hnPos
  have hProd := h.2.1.sound h.1.1
  have hLeft := h.2.2.1.sound
  have hRight := h.2.2.2.sound
  have hMin := min_logLogCATangentEndpoint_le hLam
    (by exact_mod_cast h.2.2.1.1) (hLo.trans hHi) (And.intro hLo hHi)
  have hMinBound : (robinFiniteRowObjectiveUpper r : Real) < Real.eulerMascheroniConstant +
      min (Real.log (Real.log (r.lo : Real)) - (r.lambda : Real) * r.lo)
        (Real.log (Real.log (r.hi : Real)) - (r.lambda : Real) * r.hi) := by
    rcases le_total
      (Real.log (Real.log (r.lo : Real)) - (r.lambda : Real) * r.lo)
      (Real.log (Real.log (r.hi : Real)) - (r.lambda : Real) * r.hi) with hLe | hLe
    . rw [min_eq_left hLe]
      linarith
    . rw [min_eq_right hLe]
      linarith
  have hLogBound : Real.log (abundancy n) < Real.log (robinBoundRatio n) := by
    rw [log_robinBoundRatio_eq_of_cutoff hn]
    linarith
  have hRatio := (Real.log_lt_log_iff (abundancy_pos hnPos) (robinBoundRatio_pos_of_cutoff hn)).mp hLogBound
  exact (strictRobinInequality_iff_abundancy_lt_bound hnPos).mpr hRatio

end Robin1984
end
