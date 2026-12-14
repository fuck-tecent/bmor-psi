import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.CutToGrid
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ConditionalTests
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.AlignedSpectrum
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicModels
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrdersOfTwo

/- FiberWeights -/
section

/-! On a reduced residue class we divide both weights by the local prime density. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

def cutoffR (N : ℕ) : ℕ := ⌊(N:ℝ)^(0.2857:ℝ)⌋₊

def normW (M : ℕ) : ℝ := M.totient / (M:ℝ)

def primeAt (M N n : ℕ) : ℝ :=
  if cutoffR N < n then normW M * pw n else 0

def primeSite (M T r : ℕ) [NeZero T] (t : ZMod T) : ℝ :=
  primeAt M (M*T) (r + M*t.val)

def selSite (u : ℝ → ℝ) (M T r : ℕ) [NeZero T] (t : ZMod T) : ℝ :=
  normW M * ShiftSel.F u (cutoffR (M*T)) ((r:ℤ)+(M:ℤ)*t.val)

def diffSite (M T r : ℕ) [NeZero T] (t : ZMod T) : ℂ :=
  ((primeSite M T r t - 1 : ℝ) : ℂ)

def aligned (d m M T : ℕ) : Prop :=
  (Real.log ((M*T:ℕ):ℝ))^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 ∧
  (2:ℝ)^(d*m) ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ)

def shiftDiv (d m M : ℕ) : Prop :=
  ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1)

end
end GBLin.Fiber

end

/- FiberSignal -/
section

/-! Uniform fourth moment of the centered prime signal after two shifts.
Only on the representatives of the residue class do we identify the
prime weight with its extension supported on the finite interval. -/

noncomputable section
open Finset Filter
open scoped BigOperators
namespace GBLin.Fiber

private def weightOn (M N : ℕ) (z : ℤ) : ℝ :=
  if z.toNat ≤ N then primeAt M N z.toNat else 0

private theorem weightOn_nonneg (M N : ℕ) (z : ℤ) : 0 ≤ weightOn M N z := by
  unfold weightOn primeAt normW
  split_ifs <;> first | exact le_rfl | exact mul_nonneg (by positivity) (pw_nonneg _)

private theorem weightOn_bound (M N : ℕ) (hN : 1 ≤ N) (z : ℤ)
    (hz : weightOn M N z ≠ 0) :
    z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
      weightOn M N z ≤ ((M.totient:ℝ) / M) * Real.log N := by
  have hu : z.toNat ≤ N := by
    by_contra h
    exact hz (by simp [weightOn, h])
  have hl : cutoffR N < z.toNat := by
    by_contra h
    exact hz (by simp [weightOn, primeAt, h])
  have hp : z.toNat.Prime := by
    by_contra h
    exact hz (by simp [weightOn, primeAt, pw, h])
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨hp, (Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1/10:ℝ) ≤ 0.2857)).trans_lt (Nat.lt_of_floor_lt hl), ?_⟩
  rw [weightOn, ite_eq_left hu, primeAt, ite_eq_left hl, pw, ite_eq_left hp, normW]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hu)) (by positivity)

private theorem site_identity {M T r : ℕ} [NeZero T] (hr : r < M) (t : ZMod T) :
    primeSite M T r t = tupleSite M r (weightOn M (M*T)) t := by
  have hle : r + M*t.val ≤ M*T := by
    have hl := Nat.mul_le_mul_left M (show t.val+1 ≤ T from t.val_lt)
    rw [Nat.mul_succ] at hl
    omega
  have he : (r:ℤ) + (t.val:ℤ)*M = ((r+M*t.val : ℕ):ℤ) := by push_cast; ring
  rw [tupleSite, he, weightOn, Int.toNat_natCast, ite_eq_left hle, primeSite]

private theorem minus_one {x : ℝ} (hx : 0 ≤ x) : ‖((x-1:ℝ):ℂ)‖^4 ≤ x^4 + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total x 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (pow_le_pow_left₀ (abs_nonneg _) (show |x-1| ≤ x by
      rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) 4).trans
      (le_add_of_nonneg_right zero_le_one)

private theorem move_signal {d m M T r : ℕ} [NeZero T] [NeZero m] (hr : r < M)
    (a b : Fin d) :
    CP.fourth (CP.synth phase (CP.nextCoeff phase (shifts T M d m) b
      (CP.nextCoeff phase (shifts T M d m) a (coef (diffSite M T r))))) ≤
    (𝔼 t : ZMod T, (𝔼 i : Fin m, 𝔼 j : Fin m,
        tupleSite M r (weightOn M (M*T))
          (t - (tupleH M d b i : ZMod T) - (tupleH M d a j : ZMod T)))^4) + 1 := by
  rw [← expect_const (univ_nonempty (α := ZMod T)) (1:ℝ), ← expect_add_distrib]
  refine expect_le_expect fun t _ => ?_
  simp only [CP.next_synth phase _ phase_waves, synth_coef, diffSite, site_identity hr,
    ← Complex.ofReal_expect, expect_sub_distrib, Fintype.expect_const, shifts]
  exact minus_one (expect_nonneg fun _ _ => expect_nonneg fun _ _ => weightOn_nonneg _ _ _)

theorem two_signal :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) [NeZero d] (M : ℕ), 0 < M → 2 ∣ M →
      ∀ η : ℝ, 0 < η → η ≤ 1 → TupleOrder d M (3^24-1) (1+η) →
      ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m] (r : ℕ), r < M →
      shiftDiv d m M → aligned d m M T →
      CP.TwoSignal phase (shifts T M d m) (coef (diffSite M T r)) K := by
  obtain ⟨K, hK, ht⟩ := tuple_periodic_fourth
  refine ⟨16*K*(4+3*(Real.exp 48*((2:ℝ)+1)))^4 + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro d _ M hM h₂ η _ hη ho
  have ho' : TupleOrder d M (3^24-1) 2 := fun s hs => (ho s hs).trans (by linarith)
  let : NeZero M := ⟨hM.ne'⟩
  have hgo := Aligned.tendsto_mul M
  filter_upwards [hgo.eventually (ht d M 2 hM h₂ ho'), hgo.eventually (eventually_ge_atTop 4),
    hgo.eventually (Aligned.log_square d zero_lt_one)] with T hp hn hlog
  intro _ m _ r hr hd hal a b
  have hlen : 2 * Real.log ((M*T:ℕ):ℝ) ≤ (m:ℝ)^2 := by
    simpa only [one_mul] using hlog m hal.1
  have hsize : 2*2^(d*m) ≤ M*T := Aligned.twice_pow hn
    (by simpa only [show (2805/10000:ℝ) = 0.2805 by norm_num] using hal.2)
  refine (move_signal hr a b).trans (add_le_add_left ?_ 1)
  exact hp T rfl _ (weightOn_nonneg _ _) (weightOn_bound _ _ (le_trans (by decide : 1 ≤ 4) hn))
    m hlen hsize hd r b a

end GBLin.Fiber

end

end

/- FiberBlend -/
section

/-! Two translations control the spectrum of the auxiliary periodic weight. -/

namespace GBLin.Fiber
open Finset Filter
open scoped BigOperators ComplexConjugate
noncomputable section

open CP
variable {T d m : ℕ} [NeZero T]

def high (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℝ) : ℝ :=
  ∑ i with (5221:ℝ)/10000 < density phase h i, ‖coef (fun t => (w t:ℂ)) i‖^2

theorem two_back (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℝ)
    (a : Fin d) :
    synth phase (nextCoeff phase h a (coef (fun t => (w t:ℂ)))) =
      fun t => (back h a w t : ℂ) := by
  funext t
  rw [next_synth phase h phase_waves, synth_coef, back, Complex.ofReal_expect]

theorem two_power (h : Fin d → Fin m → ZMod T) (w : ZMod T → ℝ)
    (a b : Fin d) :
    sqMean (back h b (back h a w)) =
      ∑ i, ‖coef (fun t => (w t:ℂ)) i‖^2 * ‖CP.sym phase h i a‖^2 * ‖CP.sym phase h i b‖^2 := by
  let r := coef (fun t => (w t:ℂ))
  have he : synth phase (nextCoeff phase h b (nextCoeff phase h a r)) =
      fun t => (back h b (back h a w) t : ℂ) := by
    funext t
    rw [next_synth phase h phase_waves, show synth phase (nextCoeff phase h a r)
      = _ from two_back h w a, back, Complex.ofReal_expect]
  have ht := orth_energy phase phase_orth (nextCoeff phase h b (nextCoeff phase h a r))
  rw [he] at ht
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, nextCoeff, norm_mul,
    RCLike.norm_conj, mul_pow, ← sum_mul] at ht
  rw [sqMean, Fintype.expect_eq_sum_div_card, ZMod.card, ht, mul_div_cancel_right₀
    _ (show (T:ℝ) ≠ 0 by exact_mod_cast NeZero.ne T)]

variable [NeZero d]

theorem two_weight_spectral (h : Fin d → Fin m → ZMod T) {w : ZMod T → ℝ}
    {u : ℝ} (hw : TwoWeight h w u) :
    (∑ i, ‖coef (fun t => (w t:ℂ)) i‖^2 * density phase h i ^ 2) ≤ u^2 := by
  have he : (𝔼 a, 𝔼 b, sqMean (back h b (back h a w))) =
      ∑ i, ‖coef (fun t => (w t:ℂ)) i‖^2 * density phase h i ^ 2 := by
    simp only [two_power, expect_sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [show (𝔼 a, 𝔼 b, ‖coef (fun t => (w t:ℂ)) i‖^2 * ‖CP.sym phase h i a‖^2 *
      ‖CP.sym phase h i b‖^2) = _ from
      (expect_congr rfl fun a _ => (mul_expect _ _ _).symm).trans
        ((expect_mul _ _ _).symm)]
    rw [← mul_expect, density, sq (𝔼 a, ‖CP.sym phase h i a‖^2), mul_assoc]
  rw [← he]
  exact expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun b _ => hw a b

theorem high_of_weight (h : Fin d → Fin m → ZMod T) {w : ZMod T → ℝ}
    {u : ℝ} (hw : TwoWeight h w u) : high h w ≤ 4*u^2 := by
  unfold high
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (two_weight_spectral h hw) (by norm_num))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => (5221:ℝ)/10000 < density phase h i) univ)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_filter.mp hi).2
  change (5221:ℝ)/10000 < density phase h i at hi'
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (by nlinarith)

end
end GBLin.Fiber

end

/- FiberHotPeriod -/
section

/-!
Simultaneous control of every pole with denominator dividing D, and of
the reduced-residue model itself. The endpoint identity is the periodic
shift argument of ArcLocal, without subtracting a mean or singling out
a nearest rational.
-/

namespace GBLin.FiberHot

open Finset LongArc GoldbachLiLiuCanonicalPrefix LinnikK3Outside.SteppedVariance
noncomputable section

/-- A shift of the sum by one period removes all but two blocks of length D. -/
private theorem shift_bound (N D : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ n, f (n+D) = f n) (hM : ∀ n, ‖(f n : ℂ)‖ ≤ M) (t : ℝ) :
    ‖sharpSum N f t‖ * ‖phase ((D:ℝ)*t) - 1‖ ≤ 2 * D * M := by
  let g (i : ℕ) := (f (1+i) : ℂ) * phase (((1+i:ℕ):ℝ)*t)
  have hI : Icc 1 N = Ico 1 (N+1) := by ext i; simp
  have hx : sharpSum N f t = ∑ i ∈ range N, g i := by
    rw [sharpSum, hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hp (i : ℕ) : g (D+i) = g i * phase ((D:ℝ)*t) := by
    unfold g
    rw [show 1+(D+i) = 1+i+D by omega, hf, Nat.cast_add, add_mul, phase_add, mul_assoc]
  have hb (s : ℕ) : ‖∑ i ∈ range D, g (s+i)‖ ≤ D * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range D, M := by
        refine sum_le_sum fun i _ => ?_
        unfold g
        rw [norm_mul, norm_phase, mul_one]
        exact hM _
      _ = D * M := by rw [sum_const, card_range, nsmul_eq_mul]
  have hs : (∑ i ∈ range N, g i) * (phase ((D:ℝ)*t) - 1) =
      (∑ i ∈ range D, g (N+i)) - ∑ i ∈ range D, g (0+i) := by
    have hc := sum_range_add g D N
    rw [Nat.add_comm D N, sum_range_add] at hc
    simp only [hp, ← sum_mul] at hc
    simp only [Nat.zero_add, mul_sub, mul_one]
    linear_combination -hc
  rw [hx, ← norm_mul, hs]
  exact (norm_sub_le _ _).trans ((add_le_add (hb N) (hb 0)).trans_eq (by ring))

private theorem shift_far (N D J : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ n, f (n+D) = f n) (hM : ∀ n, ‖(f n : ℂ)‖ ≤ M) (t : ℝ)
    (ht : 1 / 2 ≤ (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) :
    ‖sharpSum N f t‖ ≤ (4 * D * M) * J := by
  have h1 := mul_le_mul_of_nonneg_left ht (norm_nonneg (sharpSum N f t))
  have h2 := mul_le_mul_of_nonneg_right (shift_bound N D f M hf hM t)
    (Nat.cast_nonneg (α := ℝ) J)
  linarith only [h1, h2]

private theorem model_far (N D J : ℕ) (t : ℝ)
    (ht : 1 / 2 ≤ (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) :
    ‖sharpSum N (model D) t‖ ≤ (4 * D * ((D:ℝ)/D.totient)) * J := by
  refine shift_far N D J _ _ ?_ ?_ t ht
  · intro n
    simp [model, Nat.coprime_add_self_left]
  · intro n
    rw [Complex.norm_real, Real.norm_eq_abs, model]
    split
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]
      positivity

private theorem phase_shift {D q : ℕ} (hq : 0 < q) (h : q ∣ D) (a : ℕ) (t : ℝ) :
    phase ((D:ℝ)*(t - (a:ℝ)/q)) = phase ((D:ℝ)*t) := by
  obtain ⟨u, rfl⟩ := h
  have hh : phase ((u*a:ℕ):ℝ) = 1 := by
    unfold phase
    convert Complex.exp_nat_mul_two_pi_mul_I (u*a) using 2
    push_cast
    ring
  have hsum : ((q*u:ℕ):ℝ) * (t - (a:ℝ)/q) + ((u*a:ℕ):ℝ) = ((q*u:ℕ):ℝ) * t := by
    push_cast
    field_simp
    ring
  rw [← hsum, phase_add, hh, mul_one]

private theorem sq_dvd {D q Y : ℕ} (hD : 0 < D)
    (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) (hqY : q ≤ Y) (hs : Squarefree q) : q ∣ D := by
  have hp : q.primeFactors ⊆ D.primeFactors := by
    intro p h
    have hpr := Nat.prime_of_mem_primeFactors h
    exact Nat.mem_primeFactors.mpr ⟨hpr, hd p hpr ((Nat.le_of_mem_primeFactors h).trans hqY), hD.ne'⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hp).trans (Nat.prod_primeFactors_dvd D)

private theorem pole_far {D J q Y : ℕ} (hD : 0 < D)
    (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    (hq : 0 < q) (hqY : q ≤ Y) (N a : ℕ) (t : ℝ)
    (ht : 1 / 2 ≤ (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) :
    ‖pole N q (t - (a:ℝ)/q)‖ ≤ (‖principalBase q‖ * (4 * D)) * J := by
  rw [pole, norm_mul]
  by_cases hs : Squarefree q
  · have h := shift_far N D J (fun _ => 1) 1 (fun _ => rfl) (fun _ => by simp)
      (t - (a:ℝ)/q) (by rw [phase_shift hq (sq_dvd hD hd hqY hs)]; exact ht)
    rw [mul_one] at h
    rw [mul_assoc ‖principalBase q‖]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · rw [principalBase_zero hs]
    simp

/-- Pole mass involving only the large denominators. -/
def upperTail (N Y : ℕ) (t : ℝ) :=
  ∑ q ∈ (Q N).filter (Y < ·), ∑ a ∈ openNumerators q, ‖pole N q (t - (a:ℝ)/q)‖^2

theorem upperTail_continuous (N Y : ℕ) : Continuous (upperTail N Y) := by
  unfold upperTail
  exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun a _ =>
    (((pole_continuous N q).comp (continuous_id.sub continuous_const)).norm.pow 2)

theorem upperTail_nonneg (N Y : ℕ) (t : ℝ) : 0 ≤ upperTail N Y t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private def lowCost (Y D : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Y, ∑ _a ∈ openNumerators q, (‖principalBase q‖ * (4 * D))^2

private theorem low_far {D Y J : ℕ} (hD : 0 < D) (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    (N : ℕ) (t : ℝ) (ht : 1 / 2 ≤ (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) :
    tails N t ≤ upperTail N Y t + lowCost Y D * (J:ℝ)^2 := by
  unfold tails upperTail lowCost
  rw [← sum_filter_add_sum_filter_not (Q N) (Y < ·)]
  refine add_le_add le_rfl ?_
  rw [sum_mul]
  have hsub : (Q N).filter (fun q => ¬Y < q) ⊆ Icc 1 Y := by
    intro q h
    exact mem_Icc.mpr ⟨Q_pos (mem_filter.mp h).1, le_of_not_gt (mem_filter.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq0,hqY⟩ := mem_Icc.mp hq
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pole_far hD hd hq0 hqY N a t ht) _

def cost (Y D : ℕ) : ℝ := 8 * lowCost Y D + 2 * (4 * D * ((D:ℝ)/D.totient))^2

theorem cost_nonneg (Y D : ℕ) : 0 ≤ cost Y D := by
  have h : 0 ≤ lowCost Y D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold cost
  positivity

theorem E_eq (N D : ℕ) (t : ℝ) :
    E N D t = SΛ N t - sharpSum N (model D) t := by
  simp only [E, SΛ, sharpSum, errorCoeff, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem far_point {D Y J : ℕ} (hD : 0 < D) (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    (N : ℕ) (t : ℝ) (ht : 1 / 2 ≤ (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) :
    ‖E N D t‖^2 ≤ 2 * excess N t + 8 * upperTail N Y t + cost Y D * (J:ℝ)^2 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (model_far N D J t ht) 2
  rw [mul_pow] at hm
  have hx : ‖SΛ N t‖^2 - 4 * tails N t ≤ excess N t := le_max_left _ _
  rw [E_eq]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (SΛ N t) (sharpSum N (model D) t)) 2
  unfold cost
  linarith only [he, hm, hx, low_far hD hd N t ht,
    sq_nonneg (‖SΛ N t‖ - ‖sharpSum N (model D) t‖)]

end
end GBLin.FiberHot

end

/- FiberHotStep -/
section

/-!
The near region is measured by the chord distance at frequency D.
The lower bound on the geometric sum is adapted from LongGridStep of this
development, after LinnikK3GrhOutsideL2Mass.DyadicWindow by kronos-00,
commit 09cbd2520500f71cdb405e82a8133da1037483d6.
-/
namespace GBLin.FiberHot
open Finset Filter MeasureTheory LongArc LinnikK3Outside.SteppedVariance
open scoped Interval

noncomputable section

private lemma pow_sub_one_le (t : ℝ) (j : ℕ) :
    ‖phase t ^ j - 1‖ ≤ (j : ℝ) * ‖phase t - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show phase t ^ j * phase t - 1 =
      phase t ^ j * (phase t - 1) + (phase t ^ j - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_phase, one_pow, one_mul, Nat.cast_succ]
    linarith

private lemma half_le_norm_B (H : ℕ) (t : ℝ) (ht : (H : ℝ) * ‖phase t - 1‖ ≤ 1 / 2) :
    (H : ℝ) / 2 ≤ ‖B H t‖ := by
  have hsum : ‖B H t - (H : ℂ)‖ ≤ (H : ℝ) / 2 := by
    unfold B
    rw [show (H : ℂ) = ∑ j ∈ range H, (1 : ℂ) by simp, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range H, (1 / 2 : ℝ) := by
        refine sum_le_sum fun j hj => (pow_sub_one_le t j).trans ?_
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _)).trans ht
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hh : ‖(H : ℂ)‖ ≤ ‖B H t‖ + ‖B H t - (H : ℂ)‖ := by
    convert norm_sub_le (B H t) (B H t - (H : ℂ)) using 1
    ring_nf
  simp at hh
  linarith

/-- A majorant near every D-th root of unity, with small whole-circle integral. -/
def nearWeight (N D J : ℕ) (t : ℝ) : ℝ :=
  (2 / (J:ℝ))^2 * ‖E N D t * B J (-(D:ℝ) * t)‖^2

private theorem near_continuous (N D J : ℕ) : Continuous (nearWeight N D J) := by
  have he : Continuous (E N D) := continuous_sharpSum _ _
  have hb := continuous_B J
  unfold nearWeight
  fun_prop

private theorem near_nonneg (N D J : ℕ) (t : ℝ) : 0 ≤ nearWeight N D J t :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem near_point {J : ℕ} (hJ : 0 < J) (N D : ℕ) (t : ℝ)
    (ht : (J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖ ≤ 1 / 2) : ‖E N D t‖^2 ≤ nearWeight N D J t := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have h1 : 1 ≤ (2 / (J:ℝ)) * ‖B J (-(D:ℝ)*t)‖ := by
    rw [neg_mul, norm_B_neg, div_mul_eq_mul_div, le_div_iff₀ hj]
    linarith only [half_le_norm_B J _ ht]
  unfold nearWeight
  rw [norm_mul, ← mul_pow, mul_left_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) h1) 2

private theorem point_bound {D Y J : ℕ} (hD : 0 < D) (hJ : 0 < J)
    (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) (N : ℕ) (t : ℝ) :
    ‖E N D t‖^2 ≤ 2 * excess N t + 8 * upperTail N Y t + cost Y D * (J:ℝ)^2 +
      nearWeight N D J t := by
  rcases le_total ((J:ℝ) * ‖phase ((D:ℝ)*t) - 1‖) (1 / 2) with ht | ht
  · have h1 := excess_nonneg N t
    have h2 := upperTail_nonneg N Y t
    have h3 := cost_nonneg Y D
    exact (near_point hJ N D t ht).trans (le_add_of_nonneg_left (by positivity))
  · exact (far_point hD hd N t ht).trans (le_add_of_nonneg_right (near_nonneg _ _ _ _))

theorem near_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N D J : ℕ, 0 < D → 0 < J → D * J ≤ N →
      (∫ t in Set.Ioc (0:ℝ) 1, nearWeight N D J t) ≤ C * N * logScale N ^ 5 / J := by
  obtain ⟨C,hC,hv⟩ := stepped_variance (New.zeros_on_line New.grh)
  refine ⟨4*C,by positivity,?_⟩
  intro N D J hD hJ hj
  have hv' := hv N D J hD hJ hj
  rw [intervalIntegral.integral_of_le zero_le_one] at hv'
  unfold nearWeight
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg _)).trans_eq (by field_simp; ring)

theorem error_integral {N D Y J : ℕ} (hD : 0 < D) (hJ : 0 < J)
    (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    {A : Set ℝ} (hA : A ⊆ Set.Ioc (0:ℝ) 1) :
    (∫ t in A, ‖E N D t‖^2) ≤ 2 * (∫ t in A, excess N t) +
      8 * (∫ t in A, upperTail N Y t) + cost Y D * (J:ℝ)^2 +
      (∫ t in Set.Ioc (0:ℝ) 1, nearWeight N D J t) := by
  have hi : IntegrableOn (fun t => 2 * excess N t) A :=
    ((excess_continuous N).integrableOn_Ioc.mono_set hA).const_mul _
  have hj : IntegrableOn (fun t => 8 * upperTail N Y t) A :=
    ((upperTail_continuous N Y).integrableOn_Ioc.mono_set hA).const_mul _
  have hk : IntegrableOn (fun _t => cost Y D * (J:ℝ)^2) A :=
    continuous_const.integrableOn_Ioc.mono_set hA
  have hl : IntegrableOn (nearWeight N D J) (Set.Ioc (0:ℝ) 1) :=
    (near_continuous N D J).integrableOn_Ioc
  have hc : Continuous (E N D) := continuous_sharpSum _ _
  have hsum : IntegrableOn (fun t => 2 * excess N t + 8 * upperTail N Y t) A := hi.add hj
  have hsum' : IntegrableOn
      (fun t => 2 * excess N t + 8 * upperTail N Y t + cost Y D * (J:ℝ)^2) A := hsum.add hk
  have hsum'' : IntegrableOn
      (fun t => 2 * excess N t + 8 * upperTail N Y t + cost Y D * (J:ℝ)^2 +
        nearWeight N D J t) A := hsum'.add (hl.mono_set hA)
  calc
    _ ≤ ∫ t in A, (2 * excess N t + 8 * upperTail N Y t + cost Y D * (J:ℝ)^2 +
        nearWeight N D J t) := integral_mono ((hc.norm.pow 2).integrableOn_Ioc.mono_set hA)
          hsum'' (point_bound hD hJ hd N)
    _ ≤ _ := by
      rw [integral_add hsum' (hl.mono_set hA), integral_add hsum hk, integral_add hi hj,
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      have hvol : volume.real A ≤ 1 :=
        (measureReal_mono hA (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans_eq (by rw [Real.volume_real_Ioc]; norm_num)
      exact add_le_add (add_le_add le_rfl
        (mul_le_of_le_one_left (mul_nonneg (cost_nonneg _ _) (sq_nonneg _)) hvol))
        (setIntegral_mono_set hl (ae_of_all _ (near_nonneg _ _ _)) (ae_of_all _ hA))

end
end GBLin.FiberHot

end

/- FiberHotScale -/
section

/-! A logarithmic step length, uniform in the length of the binary sum.
The endpoint error can have any fixed constant depending on Y and D. -/
namespace GBLin.FiberHot
open Filter MeasureTheory LongArc LinnikK3Outside.SteppedVariance
open scoped Topology

private theorem log_small (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, K * (2 * (Real.log (N:ℝ))^6)^2 ≤ (N:ℝ) := by
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)^12 / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop ((12:ℕ):ℝ)
        (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hlim.eventually_lt_const (show 0 < 1 / (4*K) by positivity),
    eventually_ge_atTop (1:ℕ)] with N hh hn
  have hu := (div_lt_div_iff₀ (by positivity : 0 < (N:ℝ)) (by positivity : 0 < 4*K)).mp hh
  linarith only [hu]

private theorem steps (D : ℕ) (C K ε : ℝ) (hC : 0 < C) (hK : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ J : ℕ, 0 < J ∧ D * J ≤ N ∧
      K * (J:ℝ)^2 ≤ ε * N ∧ C * N * logScale N^5 / J ≤ ε * N := by
  let R := (D:ℝ) + K / ε + 1
  have hR : 0 < R := by unfold R; positivity
  have hRD : (D:ℝ) ≤ R := by
    unfold R
    linarith [div_nonneg hK he.le]
  have hRK : K ≤ ε * R := by
    rw [mul_comm ε, ← div_le_iff₀ he]
    unfold R
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_small R hR, hlim.eventually_ge_atTop 1,
    hlim.eventually_ge_atTop (C * 4^5 / ε), eventually_ge_atTop (1:ℕ)] with N hN hl hh hn
  let J := ⌈Real.log (N:ℝ)^6⌉₊
  have hp : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hl
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hjh : (J:ℝ) ≤ 2 * Real.log (N:ℝ)^6 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (N:ℝ)^6)).le.trans
      (by linarith [one_le_pow₀ hl (n:=6)])
  have hsize : R * (J:ℝ)^2 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjh 2) hR.le).trans hN
  refine ⟨J,hj,?_,?_,?_⟩
  · have h : (D:ℝ) * J ≤ (N:ℝ) :=
      (mul_le_mul hRD (le_self_pow₀ hj' (by decide)) (by positivity) hR.le).trans hsize
    exact_mod_cast h
  · calc
      _ ≤ ε * R * (J:ℝ)^2 := mul_le_mul_of_nonneg_right hRK (by positivity)
      _ ≤ ε * N := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsize he.le
  · have hs : logScale N ≤ 4 * Real.log (N:ℝ) := by
      rw [logScale, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith only [Real.log_two_lt_d9, hl]
    have hs0 : 0 ≤ logScale N := zero_le_one.trans (one_le_logScale hn)
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ C * N * (4 * Real.log (N:ℝ))^5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 5) (by positivity)
      _ = (C * 4^5) * (N * Real.log (N:ℝ)^5) := by ring
      _ ≤ (Real.log (N:ℝ) * ε) * (N * Real.log (N:ℝ)^5) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh) (by positivity)
      _ = ε * N * Real.log (N:ℝ)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- Fixed periodic model on any subset of one period, before replacing
the von Mangoldt coefficients by prime-only coefficients. -/
theorem energy (Y D : ℕ) (hD : 0 < D) (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Set ℝ, A ⊆ Set.Ioc (0:ℝ) 1 →
      (∫ t in A, excess N t) ≤ ε * N →
      (∫ t in A, upperTail N Y t) ≤ ε * N →
      (∫ t in A, ‖E N D t‖^2) ≤ 12 * ε * N := by
  obtain ⟨C,hC,hnear⟩ := near_bound
  filter_upwards [steps D C (cost Y D) ε hC (cost_nonneg Y D) he] with N h
  obtain ⟨J,hJ,hDJ,hcost,hn⟩ := h
  intro A hA hx ht
  exact (error_integral hD hJ hd hA).trans
    (by linarith only [hx, ht, hcost, (hnear N D J hD hJ hDJ).trans hn])

end GBLin.FiberHot

end

/- FiberHotPrime -/
section

/-!
Replace the stepped von Mangoldt error by the prime-only error. The two
whole-circle corrections are charged once, independently of the number
of cells or poles.
-/
namespace GBLin.FiberHot

open Filter LongArc MeasureTheory LinnikK3Outside.SteppedVariance

private theorem norm_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖^2 + 3 * ‖y‖^2 + 3 * ‖z‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le x y) ‖z‖)) 2).trans ?_
  linarith only [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

private theorem change_sum (N D : ℕ) {A : Set ℝ} (hA : A ⊆ Set.Ioc (0:ℝ) 1) :
    (∫ t in A, ‖Sp N t - sharpSum N (model D) t‖^2) ≤
      3 * (∫ t in Set.Ioc (0:ℝ) 1, ‖Sp N t - S N t‖^2) +
      3 * (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t - SΛ N t‖^2) +
      3 * (∫ t in A, ‖E N D t‖^2) := by
  have hi : IntegrableOn (fun t => ‖Sp N t - S N t‖^2) (Set.Ioc (0:ℝ) 1) :=
    (((Sp_continuous N).sub (S_continuous N)).norm.pow 2).integrableOn_Ioc
  have hj : IntegrableOn (fun t => ‖S N t - SΛ N t‖^2) (Set.Ioc (0:ℝ) 1) :=
    (((S_continuous N).sub (continuous_sharpSum _ _)).norm.pow 2).integrableOn_Ioc
  have hk : IntegrableOn (fun t => ‖E N D t‖^2) A :=
    ((continuous_sharpSum N (errorCoeff D)).norm.pow 2).integrableOn_Ioc.mono_set hA
  have hs : IntegrableOn (fun t => 3 * ‖Sp N t - S N t‖^2 + 3 * ‖S N t - SΛ N t‖^2) A :=
    ((hi.mono_set hA).const_mul _).add ((hj.mono_set hA).const_mul _)
  have hc : Continuous (fun t => ‖Sp N t - sharpSum N (model D) t‖^2) :=
    ((Sp_continuous N).sub (continuous_sharpSum _ _)).norm.pow 2
  calc
    _ ≤ ∫ t in A, (3 * ‖Sp N t - S N t‖^2 + 3 * ‖S N t - SΛ N t‖^2 +
          3 * ‖E N D t‖^2) := by
      refine integral_mono (hc.integrableOn_Ioc.mono_set hA) (hs.add (hk.const_mul _)) ?_
      intro t
      have h := norm_three (Sp N t - S N t) (S N t - SΛ N t) (E N D t)
      rw [E_eq, sub_add_sub_cancel, sub_add_sub_cancel] at h
      simpa only [E_eq] using h
    _ ≤ _ := by
      rw [integral_add hs (hk.const_mul _), integral_add ((hi.mono_set hA).const_mul _)
        ((hj.mono_set hA).const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
      have h1 := setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hA)
      have h2 := setIntegral_mono_set hj (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hA)
      linarith only [h1, h2]

theorem prime_energy (Y D : ℕ) (hD : 0 < D) (hd : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Set ℝ, A ⊆ Set.Ioc (0:ℝ) 1 →
      (∫ t in A, excess N t) ≤ (ε/64) * N →
      (∫ t in A, upperTail N Y t) ≤ (ε/64) * N →
      (∫ t in A, ‖Sp N t - sharpSum N (model D) t‖^2) ≤ ε * N := by
  have hp : 0 < ε/64 := by positivity
  have hlim : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [energy Y D hD hd hp, clip_energy _ hp, cut_energy _ hp,
    hlim.eventually_ge_atTop 1] with N hE hclip hcut hlog A hA hx ht
  have hs := div_le_self (show 0 ≤ ε/64 * N by positivity) (one_le_pow₀ hlog (n := 4))
  have h2 : (∫ t in Set.Ioc (0:ℝ) 1, ‖S N t - SΛ N t‖^2) ≤ ε/64 * N := hcut.trans hs
  refine (change_sum N D hA).trans ?_
  linarith only [hclip.trans hs, h2, hE A hA hx ht, mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) N)]

end GBLin.FiberHot

end

/- FiberRatOrth -/
section

/-! Completing the numerators at each real offset. The character
calculation uses the convention of FiberSampleBand, with no frequency
cutoff. The two labels are shared by the two independent shift pairs. -/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

namespace GBLin.Fiber.Rat
open Pressure

private theorem sum_character {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (∑ c ∈ range q, ph ((z:ℝ) * ((c:ℝ) / q))) =
      if (q:ℤ) ∣ z then (q:ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ c : ZMod q, ZMod.stdAddChar (c * (z:ZMod q)) := by
      symm
      refine sum_bij' (fun c _ => c.val) (fun c _ => (c:ZMod q))
        (fun c _ => mem_range.mpr c.val_lt) (fun _ _ => mem_univ _)
        (fun c _ => ZMod.natCast_zmod_val c) (fun c hc => ZMod.val_natCast_of_lt (mem_range.mp hc)) ?_
      intro c _
      have he : (((c.val:ℤ)*z:ℤ):ZMod q) = c * (z:ZMod q) := by simp
      rw [← he, ZMod.stdAddChar_coe, ph]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
      split <;> simp

private theorem sum_character_shift {q : ℕ} (hq : 0 < q) (z : ℤ) (t : ℝ) :
    (∑ c ∈ range q, (ph ((z:ℝ) * (t + (c:ℝ)/q))).re) ≤
      if (q:ℤ) ∣ z then (q:ℝ) else 0 := by
  rw [← Complex.re_sum]
  simp only [mul_add, ph_add, ← mul_sum, sum_character hq]
  by_cases hz : (q:ℤ) ∣ z
  · rw [ite_eq_left hz, ite_eq_left hz]
    exact (Complex.re_le_norm _).trans_eq (by
      rw [norm_mul, show ‖ph (↑z * t)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
        Complex.norm_natCast])
  · simp [hz]

def delta {d m : ℕ} (a b : Fin d) (i j : Fin m × Fin m) : ℤ :=
  tupleShift d (a.val+1) (b.val+1) j - tupleShift d (a.val+1) (b.val+1) i

def hits (d m q : ℕ) : ℝ :=
  𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
    if (q:ℤ) ∣ delta a b i j then (q:ℝ) else 0

theorem hits_nonneg (d m q : ℕ) : 0 ≤ hits d m q := by
  refine expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
  split <;> positivity

variable {d m : ℕ} [NeZero d] [NeZero m]

private theorem zz_pair (a b : Fin d) (t : ℝ) :
    zz d m a t * zz d m b t = 𝔼 i : Fin m × Fin m,
      ph ((tupleShift d (a.val+1) (b.val+1) i:ℝ) * t) := by
  rw [zz, zz, expect_mul_expect, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [← ph_add, ← add_mul, tupleShift]
  push_cast
  rfl

private theorem prob_sq {ι : Type} [Fintype ι] (s : ι → ℤ) (t : ℝ) :
    ‖𝔼 i, ph ((s i:ℝ)*t)‖^2 =
      𝔼 i, 𝔼 j, (ph (((s j - s i : ℤ):ℝ)*t)).re := by
  let e : ι → ℂ := fun i => ph ((s i:ℝ)*t)
  have hex : conj (𝔼 i, e i) = 𝔼 i, conj (e i) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  have h : ((‖𝔼 i, e i‖^2:ℝ):ℂ) =
      𝔼 i, 𝔼 j, ph (((s j - s i : ℤ):ℝ)*t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, hex, expect_mul_expect]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    unfold e
    rw [ph_conj, ← ph_add, Int.cast_sub, sub_mul, sub_eq_neg_add]
  simpa only [e, Complex.ofReal_re, Complex.re_expect] using congrArg Complex.re h

theorem xx_sq (d m : ℕ) [NeZero d] [NeZero m] (t : ℝ) :
    (xx d m t)^2 =
      𝔼 a : Fin d, 𝔼 b : Fin d, 𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
        (ph ((delta a b i j:ℝ)*t)).re := by
  rw [sq, xx, expect_mul_expect]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  rw [← mul_pow, ← norm_mul, zz_pair, prob_sq]
  rfl

theorem shifted_grid (d m : ℕ) [NeZero d] [NeZero m] {q : ℕ} (hq : 0 < q) (t : ℝ) :
    (∑ c ∈ range q, (xx d m (t + (c:ℝ)/q))^2) ≤ hits d m q := by
  simp only [xx_sq, ← expect_sum_comm, hits]
  refine expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    expect_le_expect fun _ _ => expect_le_expect fun _ _ => ?_
  exact sum_character_shift hq _ _

end GBLin.Fiber.Rat

end

end

/- FiberRatIntegral -/
section

/-! Integration over the whole circle. The full-width estimate for a
single pole follows LongModelPole.band, itself using the centered pole
estimate from Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8. -/

noncomputable section
open Finset MeasureTheory GoldbachLiLiuCanonicalPrefix LinnikK3Outside.SteppedVariance
open scoped BigOperators Classical

namespace GBLin.Fiber.Rat
open Pressure LongArc

private theorem pole_band (N q : ℕ) :
    (∫ t in Set.Icc (-(1/2):ℝ) (1/2), ‖pole N q t‖^2) ≤ ‖principalBase q‖^2 * N := by
  have hw : sharpSum N (fun _ => 1) = windowWeightedSum 0 N (fun _ => 1) := by
    unfold sharpSum windowWeightedSum
    rw [show Ioc 0 N = Icc 1 N by ext x; simp only [mem_Ioc,mem_Icc]; omega]
    rfl
  simp only [pole, norm_mul, mul_pow, hw, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left (centeredPole_band_le 0 N (by norm_num) le_rfl) (sq_nonneg _)

variable (d m : ℕ) [NeZero d] [NeZero m]

theorem xx_continuous : Continuous (xx d m) := by
  unfold xx zz
  simp only [Fintype.expect_eq_sum_div_card]
  unfold ph
  fun_prop

theorem xx_periodic : Function.Periodic (xx d m) 1 := by
  have hn (n : ℕ) : ph (n:ℝ) = 1 := by
    unfold ph
    push_cast
    rw [show 2 * (Real.pi:ℂ) * (n:ℂ) * Complex.I = n*(2*Real.pi*Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  intro t
  simp only [xx, zz, mul_add, mul_one, ph_add, hn]

def marked : Set ℝ := Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ) / 100000 < xx d m t}

theorem marked_measurable : MeasurableSet (marked d m) :=
  measurableSet_Ioc.inter (isOpen_lt continuous_const (xx_continuous d m)).measurableSet

private theorem center (N q : ℕ) (c : ℝ) :
    (∫ t in marked d m, ‖pole N q (t-c)‖^2) ≤
      4 * ∫ u in Set.Icc (-(1/2):ℝ) (1/2), (xx d m (u+c))^2 * ‖pole N q u‖^2 := by
  let f (t : ℝ) := ‖pole N q (t-c)‖^2
  let g (t : ℝ) := (xx d m t)^2 * f t
  have hf : Continuous f := (((pole_continuous N q).comp
    (continuous_id.sub continuous_const)).norm.pow 2)
  have hg : Continuous g := ((xx_continuous d m).pow 2).mul hf
  have hp : Function.Periodic g 1 := by
    intro t
    simp only [f, g, xx_periodic d m t, add_sub_right_comm t 1 c, pole_periodic N q (t-c)]
  have sub : marked d m ⊆ Set.Ioc (0:ℝ) 1 := Set.inter_subset_left
  calc
    _ ≤ ∫ t in marked d m, 4 * g t := by
      refine setIntegral_mono_on (hf.integrableOn_Ioc.mono_set sub)
        ((continuous_const.mul hg).integrableOn_Ioc.mono_set sub) (marked_measurable d m) ?_
      intro t ht
      have ht' : (52205:ℝ)/100000 < xx d m t := ht.2
      have h1 : 1 ≤ 4*(xx d m t)^2 := by nlinarith
      exact le_mul_of_one_le_left (sq_nonneg _) h1 |>.trans_eq (mul_assoc _ _ _)
    _ ≤ 4 * ∫ t in Set.Ioc (0:ℝ) 1, g t := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hg.integrableOn_Ioc
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (ae_of_all _ fun _ ht => sub ht)) (by norm_num)
    _ = _ := by
      rw [shift_unit hp c]
      simp only [g, f, add_sub_cancel_right]

theorem sum_center (N : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ a ∈ openNumerators q, ∫ t in marked d m, ‖pole N q (t - (a:ℝ)/q)‖^2) ≤
      4 * (hits d m q * (‖principalBase q‖^2 * N)) := by
  let I := Set.Icc (-(1/2):ℝ) (1/2)
  let f (a : ℕ) (t : ℝ) := (xx d m (t + (a:ℝ)/q))^2 * ‖pole N q t‖^2
  have hf (a : ℕ) : Continuous (f a) :=
    (((xx_continuous d m).comp (continuous_id.add continuous_const)).pow 2).mul
      ((pole_continuous N q).norm.pow 2)
  refine (sum_le_sum (s := openNumerators q) fun a _ => center d m N q ((a:ℝ)/q)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ = ∫ u in I, ∑ a ∈ openNumerators q, f a u :=
      (integral_finsetSum _ fun a _ => (hf a).integrableOn_Icc).symm
    _ ≤ ∫ u in I, hits d m q * ‖pole N q u‖^2 := by
      refine setIntegral_mono_on (integrable_finsetSum _ fun a _ => (hf a).integrableOn_Icc)
        (continuous_const.mul ((pole_continuous N q).norm.pow 2)).integrableOn_Icc
        measurableSet_Icc fun t _ => ?_
      simp only [f, ← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
          (shifted_grid d m hq t)) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (pole_band N q) (hits_nonneg d m q)

end GBLin.Fiber.Rat

end

end

/- FiberRatReduce -/
section

/-! Reduction of the full continuous integral to the arithmetic tail. The
denominator cutoff is retained even when the two shifts agree. -/

noncomputable section
open Finset Filter MeasureTheory GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical

namespace GBLin.Fiber
open LongArc

namespace Rat

private theorem cap_subset {N : ℕ} (hN : 1 ≤ N) : Q N ⊆ Icc 1 N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro q hq
  exact mem_Icc.mpr ⟨Q_pos hq, (Q_le hq).trans (Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (49997/100000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))⟩

private theorem shifted_cost {N : ℕ} (hN : 1 ≤ N) (Y : ℕ) (z : ℤ) :
    (∑ q ∈ (Q N).filter (Y < ·),
      (if (q:ℤ) ∣ z then (q:ℝ) else 0) * ‖principalBase q‖^2) ≤
    ∑ q ∈ (Icc 1 N).filter (fun q : ℕ => Squarefree q ∧ Y < q ∧ (q:ℤ) ∣ z),
      (q:ℝ) / (q.totient:ℝ)^2 := by
  calc
    _ = ∑ q ∈ ((Q N).filter (Y < ·)).filter (fun q : ℕ => Squarefree q ∧ (q:ℤ) ∣ z),
        (q:ℝ) / (q.totient:ℝ)^2 := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases hs : Squarefree q
      · by_cases hz : (q:ℤ) ∣ z <;> simp [hs, hz, principalBase_norm_sq hs, div_eq_mul_inv]
      · simp [hs, principalBase_zero hs]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro q hq
      obtain ⟨h, hs, hz⟩ := mem_filter.mp hq
      obtain ⟨h, hy⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨cap_subset hN h, hs, hy, hz⟩

theorem reduce (d m : ℕ) [NeZero d] [NeZero m] {N Y : ℕ} (hN : 1 ≤ N) {B : ℝ}
    (hb : ∀ a b : ℕ, a ≤ d → b ≤ d →
      (𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
        ∑ q ∈ (Icc 1 N).filter (fun q : ℕ => Squarefree q ∧ Y < q ∧
          (q:ℤ) ∣ tupleShift d a b j - tupleShift d a b i), (q:ℝ) / (q.totient:ℝ)^2) ≤ B) :
    (∫ t in marked d m, ∑ q ∈ (Q N).filter (Y < ·), ∑ a ∈ openNumerators q,
      ‖pole N q (t - (a:ℝ)/q)‖^2) ≤ 4 * B * N := by
  have hi (q a : ℕ) :
      IntegrableOn (fun t : ℝ => ‖pole N q (t - (a:ℝ)/q)‖^2) (marked d m) :=
    (((pole_continuous N q).comp (continuous_id.sub continuous_const)).norm.pow 2
      ).integrableOn_Ioc.mono_set Set.inter_subset_left
  have hs : (∑ q ∈ (Q N).filter (Y < ·), hits d m q * ‖principalBase q‖^2) ≤ B := by
    simp only [hits, expect_mul, ← expect_sum_comm]
    refine expect_le univ_nonempty fun a _ => expect_le univ_nonempty fun b _ =>
      le_trans ?_ (hb (a.val+1) (b.val+1) a.isLt b.isLt)
    refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
    exact shifted_cost hN Y (delta a b i j)
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ fun a _ => hi q a)]
  calc
    _ ≤ ∑ q ∈ (Q N).filter (Y < ·), 4 * (hits d m q * (‖principalBase q‖^2 * N)) := by
      refine sum_le_sum fun q hq => ?_
      rw [integral_finsetSum _ (fun a _ => hi q a)]
      exact sum_center d m N (Q_pos (mem_filter.mp hq).1)
    _ = 4 * (∑ q ∈ (Q N).filter (Y < ·), hits d m q * ‖principalBase q‖^2) * N := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)

end Rat

theorem rat_tail_of_kernel (d : ℕ) [NeZero d] {ε : ℝ}
    (hk : ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m →
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 → ∀ a b : ℕ, a ≤ d → b ≤ d →
      (𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
        ∑ q ∈ (Icc 1 N).filter (fun q : ℕ => Squarefree q ∧ Y < q ∧
          (q:ℤ) ∣ tupleShift d a b j - tupleShift d a b i), (q:ℝ) / (q.totient:ℝ)^2) ≤ ε/4) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ [NeZero m],
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 →
      (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
        ∑ q ∈ (Q N).filter (Y < ·), ∑ a ∈ openNumerators q,
          ‖pole N q (t - (a:ℝ)/q)‖^2) ≤ ε*N := by
  obtain ⟨Y, hY, h⟩ := hk
  refine ⟨Y, hY, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with N hn hN
  intro m _ hm
  exact (Rat.reduce d m hN (hn m (NeZero.pos m) hm)).trans_eq (by ring)

end GBLin.Fiber

end

end

/- FiberTailMass -/
section

/-! Squarefree weights for the rational-frequency tail. Keeping the
first-order term 1/p exact in the diagonal sum leaves a harmonic sum. -/

namespace GBLin.FiberTail
open Finset
open scoped Classical

private theorem factor_formula {q : ℕ} (hs : Squarefree q) :
    (q:ℝ) / (q.totient:ℝ)^2 =
      ∏ p ∈ q.primeFactors, (p:ℝ) / ((p-1:ℕ):ℝ)^2 := by
  have hf : ∏ p ∈ q.primeFactors, (p-1) = q.totient := by
    conv_rhs => rw [Nat.totient_eq_div_primeFactors_mul]
    rw [Nat.prod_primeFactors_of_squarefree hs, Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),
      one_mul]
  rw [prod_div_distrib, prod_pow, ← Nat.cast_prod, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs, hf]

theorem weight_le {q : ℕ} (hs : Squarefree q) :
    (q:ℝ) / (q.totient:ℝ)^2 ≤ ∏ p ∈ q.primeFactors, 4 / (p:ℝ) := by
  rw [factor_formula hs]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have h : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h' : (2:ℝ) ≤ p := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, div_le_div_iff₀
    (pow_pos (by linarith : (0:ℝ) < p-1) 2) (by positivity)]
  nlinarith [sq_nonneg ((p:ℝ)-2)]

private theorem normalized_le {q : ℕ} (hs : Squarefree q) :
    (q:ℝ) / (q.totient:ℝ)^2 ≤ (1 / (q:ℝ)) * ∏ p ∈ q.primeFactors, (1 + 8 / (p:ℝ)) := by
  rw [factor_formula hs]
  have hq : (1 : ℝ) / q = ∏ p ∈ q.primeFactors, 1/(p:ℝ) := by
    rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [hq, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have h : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have h' : (2:ℝ) ≤ p := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hp1 : (0:ℝ) < p-1 := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℝ)-2)]

private theorem sum_multiples {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    (∑ q ∈ (Icc 1 N).filter (r ∣ ·), 1 / (q:ℝ)) ≤ (1 + Real.log N) / r := by
  let S := (Icc 1 N).filter (r ∣ ·)
  have he (q : ℕ) (hq : q ∈ S) : q / r * r = q :=
    Nat.div_mul_cancel (mem_filter.mp hq).2
  have hi : Set.InjOn (fun q => q / r) S := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (· * r) hxy).trans (he y hy))
  have hsub : S.image (fun q => q / r) ⊆ Icc 1 ⌊(N:ℝ)⌋₊ := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
    rw [Nat.floor_natCast, mem_Icc]
    exact ⟨(Nat.le_div_iff_mul_le hr).mpr (by
      simpa using Nat.le_of_dvd h1 (mem_filter.mp hq).2), (Nat.div_le_self q r).trans h2⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (OrderTail.Recip.sum_Icc_inv_le N (by exact_mod_cast hN))) (Nat.cast_nonneg r))
  rw [sum_image hi, sum_div]
  exact le_of_eq (sum_congr rfl fun q hq => by rw [div_div, ← Nat.cast_mul, he q hq])

theorem mass {N : ℕ} (hN : 1 ≤ N) :
    (∑ q ∈ (Icc 1 N).filter Squarefree, (q:ℝ)/(q.totient:ℝ)^2) ≤
      (1 + Real.log N) * Real.exp 8 := by
  let s := Nat.primesLE N
  let R := fun t : Finset ℕ => ∏ p ∈ t, p
  let A := fun t : Finset ℕ => ∏ p ∈ t, 8 / (p:ℝ)
  have ha (t : Finset ℕ) : 0 ≤ A t := prod_nonneg (fun _ _ => by positivity)
  have bound (q : ℕ) (hq : q ∈ (Icc 1 N).filter Squarefree) :
      (q:ℝ) / (q.totient:ℝ)^2 ≤
      ∑ t ∈ s.powerset, if R t ∣ q then 1/(q:ℝ) * A t else 0 := by
    refine (normalized_le (mem_filter.mp hq).2).trans ?_
    rw [prod_one_add, mul_sum, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => mul_nonneg (by positivity) (ha t)
    intro t ht
    have hsub := mem_powerset.mp ht
    refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans ?_),
      (prod_dvd_prod_of_subset t q.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd q)⟩
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hq).1).1
      (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp (mem_filter.mp hq).1).2,
      Nat.prime_of_mem_primeFactors hp⟩
  refine (sum_le_sum bound).trans ?_
  rw [sum_comm]
  have hb (t : Finset ℕ) (ht : t ∈ s.powerset) :
      (∑ q ∈ (Icc 1 N).filter Squarefree, if R t ∣ q then 1/(q:ℝ) * A t else 0) ≤
        (1 + Real.log N) * (∏ p ∈ t, 8 / (p:ℝ)^2) := by
    have hr : 1 ≤ R t := prod_pos fun p hp =>
      (Nat.mem_primesLE.mp (mem_powerset.mp ht hp)).2.pos
    rw [← sum_filter, ← sum_mul]
    refine (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter (R t ∣ ·) (filter_subset _ _)) (fun _ _ _ => by positivity)).trans
      (sum_multiples hN hr)) (ha t)).trans_eq ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    unfold A R
    rw [Nat.cast_prod, ← prod_div_distrib]
    exact prod_congr rfl fun p _ => by rw [div_div, sq]
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum, ← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (Real.log_natCast_nonneg N))
  have h := OrderTail.sum_inv_sq_tail_le 1 s le_rfl (fun p hp =>
    (Nat.mem_primesLE.mp hp).2.one_lt)
  have hs : (∑ p ∈ s, 8 / (p:ℝ)^2) ≤ 8 := by
    simpa only [mul_sum, mul_one_div, Nat.cast_one, div_one, mul_one] using
      mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
    rw [add_comm]
    exact Real.add_one_le_exp _

end GBLin.FiberTail

end

/- FiberTailOrder -/
section

/-! Uniform tails of the weighted reciprocal orders, at a fixed step d.
We retain 2 among the primes in each product, omitting it only in the modulus
used for the multiplicative order. This costs one prime in the count. -/

namespace GBLin.FiberTail
open Finset Filter
noncomputable section

def oddMod (t : Finset ℕ) : ℕ := ∏ p ∈ t.erase 2, p
def ord (d : ℕ) (t : Finset ℕ) : ℕ := orderOf ((2 : ZMod (oddMod t))^d)
def wt (t : Finset ℕ) : ℝ := ∏ p ∈ t, 4 / (p:ℝ)

theorem wt_nonneg (t : Finset ℕ) : 0 ≤ wt t :=
  prod_nonneg fun _ _ => by positivity

theorem oddMod_coprime {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    0 < oddMod t ∧ Nat.Coprime 2 (oddMod t) := by
  refine ⟨prod_pos (fun p hp => (ht p (mem_of_mem_erase hp)).pos), ?_⟩
  exact OrderTail.Alg.coprime_two_prod _ (fun p hp =>
    ⟨ht p (mem_of_mem_erase hp), (mem_erase.mp hp).1⟩)

theorem oddMod_dvd (t : Finset ℕ) : oddMod t ∣ ∏ p ∈ t, p :=
  prod_dvd_prod_of_subset (t.erase 2) t id (erase_subset 2 t)

private theorem order_pos (d : ℕ) {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    0 < ord d t := OrderTail.Alg.orderOf_two_pow_pos_of_coprime
  (oddMod_coprime ht).1.ne' (oddMod_coprime ht).2 d

private theorem product_bound {d : ℕ} (hd : 0 < d) {t : Finset ℕ}
    (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p) ≤ 2 * 2^(d * ord d t) := by
  have he : oddMod t ∣ 2^(d * ord d t) - 1 := by
    apply OrderTail.Alg.dvd_two_pow_sub_one_of_eq_one
    rw [pow_mul]
    exact pow_orderOf_eq_one _
  have hpow : 0 < 2^(d * ord d t) - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num) (Nat.mul_pos hd (order_pos d ht)).ne')
  have hv := (Nat.le_of_dvd hpow he).trans (Nat.sub_le _ _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hv)
  by_cases h2 : 2 ∈ t
  · exact le_of_eq (by rw [mul_comm]; exact (prod_erase_mul t id h2).symm)
  · simp only [oddMod, erase_eq_of_notMem h2, two_mul, le_add_iff_nonneg_right, Nat.zero_le]

private def ratio (k : ℕ) : ℝ := Real.exp 24 * (4 * (k+1:ℝ))^16 / 2^k

private theorem ratio_summable : Summable ratio := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 16
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (Real.exp 24 * 4^16 * 2)
  refine ht.congr fun k => ?_
  rw [ratio, pow_succ, one_div_pow]
  push_cast
  ring

private theorem euler {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {k : ℕ}
    (hc : s.card ≤ 2^(4*(k+1))) :
    (∏ p ∈ s, (1 + 4 / (p:ℝ))) / (2:ℝ)^k ≤ ratio k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv := OrderTail.sum_inv_prime_le_of_card_le s _ hs hc (by omega)
  have he : (∑ p ∈ s, 4 / (p:ℝ)) ≤ 24 + (16:ℕ) * Real.log (4 * (k+1:ℝ)) := by
    have hv' := mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)
    rw [Finset.mul_sum] at hv'
    simp only [mul_one_div] at hv'
    push_cast at hv' ⊢
    linarith
  refine le_trans ?_ ((Real.exp_le_exp.mpr he).trans_eq ?_)
  · rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
      rw [add_comm]
      exact Real.add_one_le_exp _
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

theorem endpoint {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ m^4 →
      (∑ t ∈ s.powerset, wt t / (m:ℝ)) ≤ ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ratio_summable.tendsto_atTop_zero.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop (2^K)] with m hm
  intro s hs hc
  have hl : K ≤ Nat.log 2 m := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hm
  have hm' : m ≠ 0 := (lt_of_lt_of_le (by positivity) hm).ne'
  have he : s.card ≤ 2^(4*(Nat.log 2 m + 1)) := by
    rw [mul_comm 4, pow_mul]
    exact hc.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le 4)
  unfold wt
  rw [← sum_div, ← prod_one_add]
  refine le_trans ?_ ((euler hs he).trans (hK _ hl))
  exact div_le_div_of_nonneg_left (prod_nonneg (fun _ _ => by positivity))
    (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hm')

private def single (d p : ℕ) : ℕ := if p = 2 then 1 else orderOf ((2 : ZMod p)^d)

private theorem single_dvd (d : ℕ) (t : Finset ℕ) (p : ℕ) (hp : p ∈ t) :
    single d p ∣ ord d t := by
  unfold single
  split
  · exact one_dvd _
  · rename_i h
    exact OrderTail.Alg.orderOf_two_pow_dvd_of_dvd
      (dvd_prod_of_mem id (mem_erase.mpr ⟨h, hp⟩)) d

private theorem card_small {d k : ℕ} (hd : 0 < d) (hk : d ≤ k)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (s.filter (fun p => single d p ≤ 2^(k+1))).card ≤ 2^(4*(k+1)) := by
  let S := s.filter (fun p => single d p ≤ 2^(k+1))
  have hc : (S.erase 2).card ≤ d * (2^(k+1))^2 := by
    refine OrderTail.card_le_of_dvd_two_pow d _ _ hd ?_
    intro p hp
    obtain ⟨hp2,hpS⟩ := mem_erase.mp hp
    obtain ⟨hp', hh⟩ := mem_filter.mp hpS
    have hpr := hs p hp'
    rw [single, ite_eq_right hp2] at hh
    exact ⟨hpr, _, OrderTail.Alg.orderOf_two_pow_pos_of_coprime hpr.ne_zero
      ((Nat.coprime_primes Nat.prime_two hpr).mpr hp2.symm) d, hh,
      OrderTail.dvd_two_pow_mul_orderOf_sub_one d hpr hp2⟩
  have hb : S.card ≤ (S.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ S
    · exact (card_erase_add_one h2).symm.le
    · rw [erase_eq_of_notMem h2]
      omega
  calc
    _ ≤ d * (2^(k+1))^2 + 1 := hb.trans (Nat.add_le_add_right hc _)
    _ ≤ 2^(k+1) * (2^(k+1))^2 := by
      have hd' : d + 1 ≤ 2^(k+1) := (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self.le
      have hx := Nat.mul_le_mul_right ((2^(k+1))^2) hd'
      rw [add_mul, one_mul] at hx
      exact le_trans (Nat.add_le_add_left (by exact Nat.one_le_pow _ _ (by positivity) : 1 ≤ (2^(k+1))^2) _) hx
    _ ≤ 2^(4*(k+1)) := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem order_tail {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∑ t ∈ s.powerset.filter (fun t => Y < ∏ p ∈ t, p),
        wt t / (ord d t:ℝ)) ≤ ε := by
  obtain ⟨J,hJd,hJ⟩ := ((eventually_ge_atTop d).and
    ((tendsto_sum_nat_add ratio).eventually_le_const hε)).exists
  refine ⟨2*2^(d*2^J), by exact Nat.mul_pos (by norm_num) (by positivity), fun s hs => ?_⟩
  let T (k : ℕ) := 2^(k + J)
  let K := ord d s
  have ht (t : Finset ℕ) (h : t ⊆ s) : ∀ p ∈ t, p.Prime := fun p hp => hs p (h hp)
  have hm : Monotone T := fun i j hij =>
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hij _)
  have hK (t : Finset ℕ) (h : t ⊆ s) : ord d t ≤ T K := by
    have hh : oddMod t ∣ oddMod s :=
      prod_dvd_prod_of_subset _ _ id (erase_subset_erase 2 h)
    have hl := Nat.le_of_dvd (order_pos d hs)
      (OrderTail.Alg.orderOf_two_pow_dvd_of_dvd hh d)
    exact hl.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right K J)))
  have hu := OrderTail.tail_bound s (fun p => 4 / (p:ℝ)) (single d) (ord d) T K
    (fun _ _ => by positivity) (fun t h => order_pos d (ht t h))
    (fun t _ p hp => single_dvd d t p hp) hm (by unfold T; positivity) hK
  refine le_trans ?_ (hu.trans (le_trans ?_ hJ))
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ =>
      div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))
    intro t ht'
    obtain ⟨htp, htq⟩ := mem_filter.mp ht'
    refine mem_filter.mpr ⟨htp, ?_⟩
    change 2^(0+J) < ord d t
    rw [zero_add]
    by_contra! hg
    exact (not_lt_of_ge ((product_bound hd (ht t (mem_powerset.mp htp))).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d hg))))) htq
  · refine le_trans ?_ (((summable_nat_add_iff J).mpr ratio_summable).sum_le_tsum
      (range K) (fun k _ => by unfold ratio; positivity))
    refine sum_le_sum fun k _ => ?_
    unfold T
    rw [show k+1+J = k+J+1 by omega, Nat.cast_pow, Nat.cast_ofNat]
    exact euler (fun p hp => hs p (mem_filter.mp hp).1) (card_small hd (by omega) hs)

end
end GBLin.FiberTail

end

/- FiberTailFinite -/
section

/-! A finite set of primes suffices for each fixed shift. For nonzero
differences take the union of their prime factors. This set has at most
m⁴ elements, regardless of the sizes of the individual primes. -/

namespace GBLin.FiberTail
open Finset Filter
open scoped Classical BigOperators
noncomputable section

def sumDiv (N Y : ℕ) (z : ℤ) : ℝ :=
  ∑ q ∈ (Icc 1 N).filter (fun q => Squarefree q ∧ Y < q ∧ (q:ℤ) ∣ z),
    (q:ℝ) / (q.totient:ℝ)^2

private def term (t : Finset ℕ) (z : ℤ) : ℝ :=
  wt t * if oddMod t ∣ z.natAbs then 1 else 0

private theorem term_nn (t : Finset ℕ) (z : ℤ) : 0 ≤ term t z :=
  mul_nonneg (wt_nonneg _) (by split <;> norm_num)

private def terms (s : Finset ℕ) (Y : ℕ) := s.powerset.filter (fun t => Y < ∏ p ∈ t, p)

private theorem point {N Y : ℕ} (hN : 1 ≤ N) {s : Finset ℕ} {x y : ℤ}
    (hs : (x-y).natAbs.primeFactors ⊆ s) :
    sumDiv N Y (x-y) ≤ ((1 + Real.log N) * Real.exp 8) * (if x = y then 1 else 0) +
      ∑ t ∈ terms s Y, term t (x-y) := by
  by_cases he : x = y
  · rw [ite_eq_left he, mul_one]
    refine le_trans ?_ ((mass hN).trans (le_add_of_nonneg_right
      (sum_nonneg fun t _ => term_nn t (x-y))))
    exact sum_le_sum_of_subset_of_nonneg
      (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩)
      (fun q _ _ => by positivity)
  rw [ite_eq_right he, mul_zero, zero_add]
  let S := (Icc 1 N).filter (fun q => Squarefree q ∧ Y < q ∧ (q:ℤ) ∣ x-y)
  have hi : Set.InjOn Nat.primeFactors S := by
    intro q hq v hv heq
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hq).2.1,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hv).2.1, heq]
  have sub : S.image Nat.primeFactors ⊆ terms s Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    obtain ⟨_,hsq,hy,hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_powerset.mpr ((Nat.primeFactors_mono
      (Int.natCast_dvd.mp hd) (mt Int.natAbs_eq_zero.mp (sub_ne_zero.mpr he))).trans hs),
      by rwa [Nat.prod_primeFactors_of_squarefree hsq]⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => term_nn t (x-y)))
  rw [sum_image hi]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨_, hsq, _, hd⟩ := mem_filter.mp hq
  have he' : oddMod q.primeFactors ∣ (x-y).natAbs := by
    refine (oddMod_dvd _).trans ?_
    rw [Nat.prod_primeFactors_of_squarefree hsq]
    exact Int.natCast_dvd.mp hd
  rw [term, ite_eq_left he', mul_one]
  exact weight_le hsq

/-- The dyadic size argument and elementary prime count are adapted from
TupleShift.size and TupleShiftEuler.prime_count in this project. -/
private theorem prime_count {d m a b : ℕ} (hm : d+2 ≤ m) (ha : a ≤ d) (hb : b ≤ d)
    (x y : Fin m × Fin m) :
    (tupleShift d a b x - tupleShift d a b y).natAbs.primeFactors.card ≤ m^2 := by
  let z := (tupleShift d a b x - tupleShift d a b y).natAbs
  have hv (i : Fin m) (c : ℕ) (hc : c ≤ d) :
      ((2:ℤ)^(c+d*i.val)).natAbs ≤ 2^(d*m) := by
    have he : c+d*i.val ≤ d*m := by
      have hl := Nat.mul_le_mul_left d (show i.val+1 ≤ m from i.isLt)
      rw [mul_add, mul_one] at hl
      omega
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hp (t : Fin m × Fin m) : (tupleShift d a b t).natAbs ≤ 2^(d*m+1) := by
    rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hv t.1 a ha) (hv t.2 b hb))
  have hz : z ≤ 2^(m^2) := by
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hp x) (hp y)).trans ?_)
    rw [← mul_two, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hl := Nat.mul_le_mul_right m hm
    rw [add_mul, ← sq] at hl
    omega
  change z.primeFactors.card ≤ m^2
  by_cases hz0 : z = 0
  · simp [hz0]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (pow_card_le_prod z.primeFactors id 2 (fun p h =>
    (Nat.prime_of_mem_primeFactors h).two_le)).trans ?_
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) (Nat.prod_primeFactors_dvd z)).trans hz

private theorem terms_avg {m Y : ℕ} (hm : 0 < m) (d a b : ℕ) (z : ℤ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (𝔼 j : Fin m × Fin m, ∑ t ∈ terms s Y, term t (tupleShift d a b j - z)) ≤
      (∑ t ∈ terms s Y, wt t / (ord d t:ℝ)) +
        ∑ t ∈ s.powerset, wt t / (m:ℝ) := by
  rw [expect_sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
    (show terms s Y ⊆ s.powerset from filter_subset _ _) (fun t _ _ =>
      div_nonneg (wt_nonneg t) (Nat.cast_nonneg _))))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hq,hc⟩ := oddMod_coprime (t := t)
    (fun p hp => hs p (mem_powerset.mp (mem_filter.mp ht).1 hp))
  unfold term
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (TupleShift.divisibility hm hq hc d a b z)
    (wt_nonneg t)).trans_eq ?_
  rw [mul_add, mul_one_div, mul_one_div]
  rfl

theorem finite {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 1 ≤ N →
      ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ i : Fin m × Fin m,
        (𝔼 j : Fin m × Fin m, sumDiv N Y (tupleShift d a b j - tupleShift d a b i)) ≤
          ((1+Real.log N) * Real.exp 8) * (2 / (m:ℝ)^2) + ε := by
  obtain ⟨Y,hy,hy'⟩ := order_tail hd (half_pos hε)
  refine ⟨Y,hy,?_⟩
  filter_upwards [eventually_ge_atTop (d+2), endpoint (half_pos hε)] with m hm hm'
  intro N hN a b ha hb i
  let S (j : Fin m × Fin m) := (tupleShift d a b j - tupleShift d a b i).natAbs.primeFactors
  let s := univ.biUnion S
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hj
  have hc : s.card ≤ m^4 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j _ => prime_count hm ha hb j i)).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    ring
  have hm0 : 0 < m := by omega
  refine le_trans (expect_le_expect fun j _ => point (Y := Y) hN
    (show S j ⊆ s from fun _ hx => mem_biUnion.mpr ⟨j, mem_univ j, hx⟩)) ?_
  rw [expect_add_distrib, ← mul_expect]
  refine add_le_add (mul_le_mul_of_nonneg_left (tupleShift_atom hd hm0 a b i)
    (mul_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (Real.exp_pos _).le)) ?_
  exact (terms_avg hm0 d a b (tupleShift d a b i) hs).trans
    ((add_le_add (hy' s hs) (hm' s hs hc)).trans_eq (add_halves ε))

end
end GBLin.FiberTail

end

/- FiberTail -/
section

/-! Uniform control of the squarefree rational tail on two independent
dyadic translations. The length condition absorbs the logarithmic
diagonal contribution. The exponents have no upper cutoff. -/

namespace GBLin
open Finset Filter
open scoped Classical BigOperators

private theorem fiber_large_m (d L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 → L ≤ m := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,
    ht.eventually_gt_atTop (8 * ((d:ℝ)*L)^4)] with N hh hN
  intro m hm
  by_contra! hml
  have he := pow_le_pow_right₀ hh (by decide : 1 ≤ 3)
  rw [pow_one] at he
  have hl := mul_le_mul_of_nonneg_left
    (show (m:ℝ) ≤ L by exact_mod_cast hml.le) (Nat.cast_nonneg (α := ℝ) d)
  exact hN.not_ge (he.trans (hm.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl 4) (by norm_num))))

private theorem fiber_diag (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m →
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 →
      ((1+Real.log N) * Real.exp 8) * (2 / (m:ℝ)^2) ≤ ε := by
  let C := 4 * Real.exp 8
  obtain ⟨L,hL⟩ := exists_nat_gt (C^3 * 8 * (d:ℝ)^4 / ε^3)
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [fiber_large_m d L, ht.eventually_ge_atTop 1] with N hn hlog
  intro m hm he
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := (div_le_iff₀ (by positivity : 0 < ε^3)).mp
    (hL.le.trans ((show (L:ℝ) ≤ m by exact_mod_cast hn m he).trans (le_self_pow₀ hm1
      (by norm_num : 2 ≠ 0))))
  have h0 : 0 ≤ Real.log N := zero_le_one.trans hlog
  have hc : 0 < C := by unfold C; positivity
  have hpow : (C * Real.log N)^3 ≤ (ε * (m:ℝ)^2)^3 := by
    calc
      _ = C^3 * Real.log N^3 := mul_pow _ _ _
      _ ≤ C^3 * (8 * ((d:ℝ)*m)^4) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (C^3 * 8 * (d:ℝ)^4) * (m:ℝ)^4 := by ring
      _ ≤ ((m:ℝ)^2 * ε^3) * (m:ℝ)^4 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans ?_ ((pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by norm_num : 3 ≠ 0)).mp hpow)
  unfold C
  nlinarith [mul_le_mul_of_nonneg_left hlog (Real.exp_pos 8).le]

theorem fiber_tail_single {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m →
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 →
      ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ i : Fin m × Fin m,
      (𝔼 j : Fin m × Fin m, ∑ q ∈ (Icc 1 N).filter (fun q => Squarefree q ∧ Y < q ∧
        (q:ℤ) ∣ tupleShift d a b j - tupleShift d a b i), (q:ℝ)/(q.totient:ℝ)^2) ≤ ε := by
  obtain ⟨Y,hY,ht⟩ := FiberTail.finite hd (half_pos hε)
  obtain ⟨L,hL⟩ := eventually_atTop.mp ht
  refine ⟨Y,hY,?_⟩
  filter_upwards [eventually_ge_atTop 1, fiber_large_m d L, fiber_diag d (half_pos hε)]
    with N hn hl he
  intro m hm hlog a b ha hb i
  exact (hL m (hl m hlog) N hn a b ha hb i).trans
    ((add_le_add (he m hm hlog) le_rfl).trans_eq (add_halves ε))

theorem fiber_tail {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m →
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 →
      ∀ a b : ℕ, a ≤ d → b ≤ d →
      (𝔼 i : Fin m × Fin m, 𝔼 j : Fin m × Fin m,
        ∑ q ∈ (Icc 1 N).filter (fun q => Squarefree q ∧ Y < q ∧
          (q:ℤ) ∣ tupleShift d a b j - tupleShift d a b i), (q:ℝ)/(q.totient:ℝ)^2) ≤ ε := by
  obtain ⟨Y,hY,hu⟩ := fiber_tail_single hd hε
  refine ⟨Y,hY,?_⟩
  filter_upwards [hu] with N hn
  intro m hm hlog a b ha hb
  let : NeZero m := ⟨hm.ne'⟩
  exact (expect_le_expect (fun i _ => hn m hm hlog a b ha hb i)).trans_eq (Fintype.expect_const ε)

end GBLin

end

/- FiberRat -/
section

/-! Large denominators contribute arbitrarily little mass on the high
spectrum. The common-offset bound holds with no upper cutoff on m. -/

open Finset Filter MeasureTheory GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
namespace GBLin.Fiber
open LongArc

theorem rat_tail (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, ∀ [NeZero m],
      Real.log (N:ℝ)^3 ≤ 8 * ((d:ℝ)*m)^4 →
      (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
        ∑ q ∈ (Q N).filter (Y < ·), ∑ a ∈ openNumerators q,
          ‖pole N q (t - (a:ℝ)/q)‖^2) ≤ ε*N :=
  rat_tail_of_kernel d (fiber_tail (NeZero.pos d) (show 0 < ε / 4 by positivity))

end GBLin.Fiber

end

/- FiberHot -/
section

/-!
On the exact high spectrum, the full prime sum is approximated in mean
square by the periodic model for any fixed D containing all sufficiently
small primes. Only the excess estimate is enlarged to whole hot cells.
-/
namespace GBLin.Fiber
open Filter MeasureTheory LongArc LinnikK3Outside.SteppedVariance

theorem hot (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ D : ℕ, 0 < D → (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
      ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) [NeZero m],
        (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
        (2:ℝ)^(d*m) ≤ (N:ℝ)^(0.2805:ℝ) →
        (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
          ‖Sp N t - sharpSum N (model D) t‖^2) ≤ ε * N := by
  have hp : 0 < ε / 64 := by positivity
  obtain ⟨Y,hY,hRat⟩ := rat_tail d hp
  refine ⟨Y,hY,?_⟩
  intro D hD hd
  filter_upwards [FiberHot.prime_energy Y D hD hd he, Pressure.hot_excess d _ hp, hRat]
    with N hE hx ht
  intro m _ hlog hu
  refine hE _ Set.inter_subset_left ?_ ?_
  · have hi : IntegrableOn (excess N) (Pressure.hotSet d m) :=
      (excess_continuous N).integrableOn_Ioc.mono_set Pressure.hot_inside
    exact (setIntegral_mono_set hi (ae_of_all _ (excess_nonneg N))
      (ae_of_all _ (Pressure.hot_cover d m))).trans (hx m hlog hu)
  · rw [Nat.cast_mul] at hlog
    exact ht m hlog

end GBLin.Fiber

end

/- FiberProj -/
section

/-! Projection onto a nonzero residue class on a shift-invariant pressure
set. The fiber polynomial has negative phase, so its conjugate is the
Fourier coefficient of the family of translates of the full sum. -/
noncomputable section
open Finset MeasureTheory
open LinnikK3Outside.SteppedVariance (sharpSum continuous_sharpSum)
open scoped BigOperators ComplexConjugate
namespace GBLin.Fiber

variable {M T r : ℕ} [NeZero M] [NeZero T]

private theorem class_sum (hr : 0 < r) (hrM : r < M) (F : ℕ → ℂ) :
    ∑ k : ZMod T, F (r + M*k.val) =
      ∑ n ∈ (Icc 1 (M*T)).filter (fun n : ℕ => (n:ZMod M) = r), F n := by
  refine sum_bij (fun k _ => r + M*k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    have hk := Nat.mul_le_mul_left M (Nat.succ_le_of_lt k.val_lt)
    rw [Nat.mul_succ] at hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]⟩
  · intro k _ l _ he
    exact ZMod.val_injective T (Nat.eq_of_mul_eq_mul_left (NeZero.pos M)
      (Nat.add_left_cancel he))
  · intro n hn
    obtain ⟨hn, hnM⟩ := mem_filter.mp hn
    have hm : n % M = r := by
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hrM] using congrArg ZMod.val hnM
    have hlt : n < M*T := by
      refine lt_of_le_of_ne (mem_Icc.mp hn).2 ?_
      intro h
      rw [h, Nat.mul_mod_right] at hm
      exact hr.ne hm
    have hdiv : n/M < T := (Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
      (by rwa [mul_comm T M])
    refine ⟨(n/M:ℕ), mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hdiv, ← hm, Nat.mod_add_div]

private theorem phase_mean (n r : ZMod M) :
    (𝔼 i : ZMod M, phase i n * conj (phase i r)) = if n = r then 1 else 0 := by
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, phase_orth n r]
  split <;> simp [hm]

private theorem sharp_coef (N r : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    coef (fun h : ZMod M => sharpSum N f (t + h.val / (M:ℝ))) r =
      ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => (n:ZMod M) = r), (f n:ℂ) * ph (n*t) := by
  have he (h : ZMod M) :
      sharpSum N f (t + h.val / (M:ℝ)) =
      ∑ n ∈ Icc 1 N, (f n:ℂ) * ph (n*t) * phase h n := by
    unfold sharpSum
    refine sum_congr rfl fun n _ => ?_
    change (f n:ℂ) * ph ((n:ℝ) * (t + h.val / (M:ℝ))) = _
    rw [phase_comm h, phase_natCast, mul_add, ph_add, mul_assoc]
  simp only [coef, he, sum_mul, expect_sum_comm, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_assoc _ (phase _ _), ← mul_expect, phase_mean]
  simp only [mul_ite, mul_one, mul_zero]

theorem polySum_conj_eq_coef (hr : 0 < r) (hrM : r < M) (f : ℕ → ℝ) (t : ℝ) :
    conj (polySum M r (fun k : ZMod T => (f (r + M*k.val):ℂ)) t) =
      coef (fun h : ZMod M => sharpSum (M*T) f (t + h.val / (M:ℝ))) r := by
  rw [sharp_coef]
  simp only [polySum, map_sum, map_mul, Complex.conj_ofReal, ph_conj, neg_neg]
  exact class_sum (T := T) hr hrM (fun n => (f n:ℂ) * ph (n*t))

theorem polySum_sq_le (hr : 0 < r) (hrM : r < M) (f : ℕ → ℝ) (t : ℝ) :
    ‖polySum M r (fun k : ZMod T => (f (r + M*k.val):ℂ)) t‖^2 ≤
      𝔼 h : ZMod M, ‖sharpSum (M*T) f (t + h.val / (M:ℝ))‖^2 := by
  let A := fun h : ZMod M => sharpSum (M*T) f (t + h.val / (M:ℝ))
  rw [← Complex.norm_conj, polySum_conj_eq_coef hr hrM, parseval A]
  exact single_le_sum (f := fun j => ‖coef A j‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)


omit [NeZero M] in
theorem Band.periodic_of_integer {D : ℕ} {F : ℝ → ℂ} (hf : Band M D F)
    {z : ℝ} (hz : ∃ k : ℤ, (M:ℝ)*z = k) : Function.Periodic F z := by
  obtain ⟨k,hk⟩ := hz
  induction hf with
  | atom n hm _ =>
    intro t
    obtain ⟨l,rfl⟩ := hm
    have he : (((M:ℤ)*l:ℤ):ℝ) * z = ((k*l:ℤ):ℝ) := by
      push_cast
      rw [← hk]
      ring
    have hone : ph (((k*l:ℤ):ℝ)) = 1 := by
      unfold ph
      convert Complex.exp_int_mul_two_pi_mul_I (k*l) using 2
      push_cast
      ring
    simp only [mul_add, he, ph_add, hone, mul_one]
  | plus _ _ ih ig => exact ih.add ig
  | scale b _ ih => exact fun t => congrArg (fun c => b*c) (ih t)

variable {d m : ℕ} [NeZero d] [NeZero m]

omit [NeZero M] in
theorem xx_periodic_of_integer
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    {z : ℝ} (hz : ∃ k : ℤ, (M:ℝ)*z = k) :
    Function.Periodic (Pressure.xx d m) z := by
  intro t
  exact Complex.ofReal_injective ((Band.pressure hd).periodic_of_integer hz t)

private theorem restricted_translate {A : Set ℝ} (ha : MeasurableSet A)
    (hp : ∀ t : ℝ, t+1 ∈ A ↔ t ∈ A) (z : ℝ) (hz : ∀ t, t+z ∈ A ↔ t ∈ A)
    (F : ℝ → ℝ) (hF : Function.Periodic F 1) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ A, F (t+z)) = ∫ t in Set.Ioc (0:ℝ) 1 ∩ A, F t := by
  classical
  have hp' : Function.Periodic (A.indicator F) 1 := by
    intro t
    exact if_congr (hp t) (hF t) rfl
  have hh : (fun t => A.indicator (fun x => F (x+z)) t) =
      fun t => A.indicator F (t+z) := by
    funext t
    exact if_congr (hz t).symm rfl rfl
  rw [← setIntegral_indicator ha, ← setIntegral_indicator ha, hh,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 z] using hp'.intervalIntegral_add_eq z 0

private theorem sharp_translate
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (c : ℝ) (N : ℕ) (f : ℕ → ℝ) (h : ZMod M) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | c < Pressure.xx d m t},
      ‖sharpSum N f (t + h.val / (M:ℝ))‖^2) =
      ∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | c < Pressure.xx d m t}, ‖sharpSum N f t‖^2 := by
  have hx : Continuous (Pressure.xx d m) := Complex.continuous_re.comp (Band.pressure hd).continuous
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  refine restricted_translate (measurableSet_lt measurable_const hx.measurable) ?_
    (h.val / (M:ℝ)) ?_ (fun t => ‖sharpSum N f t‖^2) ?_
  · intro t
    simp only [Set.mem_ofPred_eq, xx_periodic_of_integer hd
      (show ∃ k : ℤ, (M:ℝ) * 1 = k from ⟨M, by simp⟩) t]
  · intro t
    have hs : ∃ k : ℤ, (M:ℝ)*(h.val / (M:ℝ)) = k := ⟨h.val, by
      rw [Int.cast_natCast, mul_div_cancel₀ _ hm]⟩
    simp only [Set.mem_ofPred_eq, xx_periodic_of_integer hd hs t]
  · intro t
    exact congrArg (fun x : ℂ => ‖x‖^2) (LongArc.sharp_periodic N f t)

theorem polySum_proj_at (hr : 0 < r) (hrM : r < M)
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (f : ℕ → ℝ) (c : ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | c < Pressure.xx d m t},
      ‖polySum M r (fun j : ZMod T => (f (r+M*j.val):ℂ)) t‖^2) ≤
      ∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | c < Pressure.xx d m t}, ‖sharpSum (M*T) f t‖^2 := by
  let A := Set.Ioc (0:ℝ) 1 ∩ {t | c < Pressure.xx d m t}
  let F := fun h : ZMod M => fun t : ℝ => ‖sharpSum (M*T) f (t + h.val / (M:ℝ))‖^2
  have hs : A ⊆ Set.Icc (0:ℝ) 1 := Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  have hF (h : ZMod M) (_ : h ∈ univ) : Integrable (F h) (volume.restrict A) := by
    have hc : Continuous (F h) :=
      ((continuous_sharpSum _ _).comp (continuous_id.add continuous_const)).norm.pow 2
    exact hc.integrableOn_Icc.mono_set hs
  have hv : Integrable (fun t => ‖polySum M r (fun j : ZMod T => (f (r+M*j.val):ℂ)) t‖^2)
      (volume.restrict A) :=
    ((continuous_polySum M r (fun j : ZMod T => (f (r+M*j.val):ℂ))).norm.pow 2
      ).integrableOn_Icc.mono_set hs
  refine le_trans (b := ∫ t in A, (∑ h, F h t) / (M:ℝ)) ?_ ?_
  · refine integral_mono hv ((integrable_finsetSum univ hF).div_const _) ?_
    intro t
    simpa only [Fintype.expect_eq_sum_div_card, ZMod.card, F] using
      polySum_sq_le (T := T) hr hrM f t
  · rw [integral_div, integral_finsetSum univ hF]
    have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have he (h : ZMod M) : (∫ t in A, F h t) = ∫ t in A, ‖sharpSum (M*T) f t‖^2 :=
      sharp_translate hd c (M*T) f h
    simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel_left₀ _ hm]
    exact le_rfl

theorem polySum_proj (hr : 0 < r) (hrM : r < M)
    (hd : ∀ (a : Fin d) (i : Fin m), M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (f : ℕ → ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
      ‖polySum M r (fun j : ZMod T => (f (r+M*j.val):ℂ)) t‖^2) ≤
      ∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
        ‖sharpSum (M*T) f t‖^2 :=
  polySum_proj_at hr hrM hd f _

end GBLin.Fiber

end

end

/- FiberSiteHighProj -/
section

/-!
Project the full prime difference to a reduced residue class. The local
density normalization exactly removes the M-factor of the product model.
-/
namespace GBLin.Fiber.SiteHigh
open Finset MeasureTheory
open LinnikK3Outside.SteppedVariance (model sharpSum)
noncomputable section

def uncut (M T E r : ℕ) [NeZero T] (t : ZMod T) : ℂ :=
  ((normW M * pw (r + M*t.val) - model E (r + M*t.val) : ℝ) : ℂ)

theorem normW_range {M : ℕ} (hM : 0 < M) : 0 ≤ normW M ∧ normW M ≤ 1 := by
  unfold normW
  refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < M)).mpr ?_⟩
  exact_mod_cast Nat.totient_le M

theorem local_model {M E n : ℕ} (hM : 0 < M) (hE : 0 < E) (hc : E.Coprime M)
    (hn : n.Coprime M) : normW M * model (M*E) n = model E n := by
  have heq : n.Coprime (M*E) ↔ n.Coprime E :=
    Nat.coprime_mul_iff_right.trans ⟨And.right, fun h => ⟨hn,h⟩⟩
  simp only [model, normW, heq, Nat.totient_mul hc.symm]
  split
  · have hm := Nat.totient_pos.mpr hM
    have he := Nat.totient_pos.mpr hE
    push_cast
    field_simp
  · simp

private def weighted (M E n : ℕ) : ℝ := normW M * (pw n - model (M*E) n)

private theorem sharp_pw (N : ℕ) (t : ℝ) : sharpSum N pw t = Sp N t := by
  have h : Icc 1 N = (range (N+1)).erase 0 := by
    ext
    simp only [mem_Icc, mem_erase, mem_range]
    omega
  rw [sharpSum, h, sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos _))]
  simp only [show pw 0 = 0 by simp [pw], Complex.ofReal_zero, zero_mul, sub_zero]
  rfl

private theorem weighted_sum (M E N : ℕ) (t : ℝ) :
    sharpSum N (weighted M E) t = (normW M : ℂ) *
      (Sp N t - sharpSum N (model (M*E)) t) := by
  rw [← sharp_pw]
  simp only [sharpSum, weighted, Complex.ofReal_mul, Complex.ofReal_sub, ← sum_sub_distrib,
    mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem projected {M T E r d m : ℕ} [NeZero T] [NeZero d] [NeZero m]
    (hM : 0 < M) (hE : 0 < E) (hc : E.Coprime M) (hr : 0 < r) (hrM : r < M)
    (hrc : r.Coprime M) (hd : shiftDiv d m M) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
      ‖polySum M r (uncut M T E r) t‖^2) ≤
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t | (52205:ℝ)/100000 < Pressure.xx d m t},
      ‖Sp (M*T) t - sharpSum (M*T) (model (M*E)) t‖^2) := by
  let : NeZero M := ⟨hM.ne'⟩
  have he : uncut M T E r =
      fun k : ZMod T => (weighted M E (r + M*k.val) : ℂ) := by
    funext k
    have hk := (Nat.coprime_add_mul_left_left r M k.val).mpr hrc
    rw [uncut, weighted, mul_sub, local_model hM hE hc hk]
  rw [he]
  refine (polySum_proj hr hrM hd (weighted M E)).trans ?_
  have hm := normW_range hM
  simp only [weighted_sum, norm_mul, mul_pow, integral_const_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) (pow_le_one₀ hm.1 hm.2)

end
end GBLin.Fiber.SiteHigh

end

/- FiberSiteHighClip -/
section

/-!
Cutting away the small prime weights costs at most the number of
omitted indices times a logarithm squared, divided by the period.
-/
namespace GBLin.Fiber.SiteHigh
open Finset
open LinnikK3Outside.SteppedVariance (model)
open scoped BigOperators
noncomputable section

def clipped (M T E r : ℕ) [NeZero T] (t : ZMod T) : ℂ :=
  ((primeSite M T r t - model E (r + M*t.val) : ℝ) : ℂ)

variable {M T E r : ℕ} [NeZero T]

private theorem weight_le (hM : 0 < M) (hrM : r < M) (t : ZMod T) :
    normW M * pw (r+M*t.val) ≤ Real.log ((M*T:ℕ):ℝ) := by
  refine (mul_le_of_le_one_left (pw_nonneg _) (normW_range hM).2).trans ?_
  unfold pw
  split
  · rename_i hp
    have h := Nat.mul_le_mul_left M (Nat.succ_le_of_lt t.val_lt)
    rw [Nat.mul_succ] at h
    have hle : r + M*t.val ≤ M*T := by omega
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle)
  · exact Real.log_natCast_nonneg _

theorem uncut_bound (hM : 0 < M) (hrM : r < M)
    (hE : (E:ℝ) / E.totient ≤ Real.log ((M*T:ℕ):ℝ)) (t : ZMod T) :
    ‖uncut M T E r t‖ ≤ 2 * Real.log ((M*T:ℕ):ℝ) := by
  rw [uncut, Complex.norm_real, Real.norm_eq_abs]
  have ha := mul_nonneg (normW_range hM).1 (pw_nonneg (r+M*t.val))
  have hb := weight_le hM hrM t
  have hx := Real.log_natCast_nonneg (M*T)
  have hm : 0 ≤ model E (r+M*t.val) ∧
      model E (r+M*t.val) ≤ Real.log ((M*T:ℕ):ℝ) := by
    unfold model
    split
    · exact ⟨by positivity, hE⟩
    · exact ⟨le_rfl, hx⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clip_mass (hM : 0 < M) (hr : 0 < r) (hrM : r < M) :
    (𝔼 t, ‖(uncut M T E r - clipped M T E r) t‖^2) ≤
      (cutoffR (M*T):ℝ) * (2 * Real.log ((M*T:ℕ):ℝ))^2 / (T:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A := univ.filter (fun t : ZMod T => r+M*t.val ≤ cutoffR (M*T))
  have hA : A.card ≤ cutoffR (M*T) := by
    refine (card_le_card_of_injOn (t := range (cutoffR (M*T))) (fun k : ZMod T => k.val)
      ?_ ?_).trans_eq (card_range _)
    · intro k hk
      have hk' := (mem_filter.mp hk).2
      have hv := Nat.le_mul_of_pos_left k.val hM
      apply mem_range.mpr
      change k.val < cutoffR (M*T)
      omega
    · exact fun _ _ _ _ h => ZMod.val_injective _ h
  calc
    _ = ∑ t ∈ A, (normW M * pw (r+M*t.val))^2 := by
      unfold A
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      rw [Pi.sub_apply, uncut, clipped, primeSite, primeAt, ← Complex.ofReal_sub,
        sub_sub_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
      by_cases h : r+M*t.val ≤ cutoffR (M*T)
      · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h, sub_zero,
          abs_of_nonneg (mul_nonneg (normW_range hM).1 (pw_nonneg _))]
      · rw [ite_eq_left (lt_of_not_ge h), ite_eq_right h, sub_self, abs_zero, zero_pow (by decide)]
    _ ≤ ∑ _t ∈ A, (2 * Real.log ((M*T:ℕ):ℝ))^2 := by
      refine sum_le_sum fun t _ => pow_le_pow_left₀
        (mul_nonneg (normW_range hM).1 (pw_nonneg _)) ((weight_le hM hrM t).trans ?_) _
      linarith [Real.log_natCast_nonneg (M*T)]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (sq_nonneg _)

theorem clip_estimate (s : Finset (ZMod T)) (f g : ZMod T → ℂ) :
    (∑ j ∈ s, ‖coef g j‖^2) ≤
      2 * (∑ j ∈ s, ‖coef f j‖^2) + 2 * (𝔼 k, ‖(f-g) k‖^2) := by
  rw [parseval]
  calc
    _ ≤ ∑ j ∈ s, (2 * ‖coef f j‖^2 + 2 * ‖coef (f-g) j‖^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [coef_sub]
      have h : ‖coef g j‖ ≤ ‖coef f j‖ + ‖coef f j - coef g j‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (coef f j) (coef f j - coef g j)
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by nlinarith [sq_nonneg (‖coef f j‖ - ‖coef f j - coef g j‖)])
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (by norm_num))

end
end GBLin.Fiber.SiteHigh

end

/- FiberSiteHigh -/
section

/-!
A uniform high-spectrum approximation on a fixed reduced residue class.
The model modulus E need only be coprime to M, with M E divisible by all
primes below the chosen threshold. The eventual period may depend on E.
-/
namespace GBLin.Fiber
open Finset Filter
open LinnikK3Outside.SteppedVariance (model)
open scoped BigOperators

theorem site_high (M d : ℕ) [NeZero d] (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ E : ℕ, 0 < E → E.Coprime M →
      (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M*E) →
      ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m] (r : ℕ),
        0 < r → r < M → r.Coprime M → shiftDiv d m M → aligned d m M T →
          (∑ j : ZMod T with (5221:ℝ)/10000 < CP.density phase (shifts T M d m) j,
            ‖coef (fun t : ZMod T => ((primeSite M T r t -
              model E (r+M*t.val) : ℝ) : ℂ)) j‖^2) ≤ ε := by
  have he' : 0 < ε / (128*(M:ℝ)) := by positivity
  obtain ⟨Y, hY, hw⟩ := hot d he'
  refine ⟨Y, hY, ?_⟩
  intro E hE hcop hall
  have hg : Tendsto (fun T : ℕ => M*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T hM) tendsto_id
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (hw (M*E) (Nat.mul_pos hM hE) hall),
    hg.eventually (hlog.eventually_ge_atTop ((E:ℝ)/E.totient)),
    high_bound M d hM (ε/8) (by positivity),
    High.tail_eventually M hM (ε/4) (by positivity)] with T hhot hlt hlarge htail
  intro _ m _ r hr hrM hrc hd hal
  have hT := NeZero.pos T
  have hcut : cutoffR (M*T) ≤ ⌊((M*T:ℕ):ℝ)^(0.8:ℝ)⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.mul_pos hM hT) (by norm_num : (0.2857:ℝ) ≤ 0.8))
  have herr := (SiteHigh.clip_mass (T:=T) (E:=E) hM hr hrM).trans (htail _ hcut)
  have hproj := (SiteHigh.projected (T:=T) hM hE hcop hr hrM hrc hd).trans
    (hhot m hal.1 hal.2)
  have hh := hlarge m r hrM hd hal.2 (SiteHigh.uncut M T E r)
    (SiteHigh.uncut_bound hM hrM hlt)
  have hm := mul_le_mul_of_nonneg_left hproj (by positivity : (0:ℝ) ≤ 16/T)
  have heq : (16:ℝ)/T * (ε/(128*M) * ((M*T:ℕ):ℝ)) = ε/8 := by
    rw [Nat.cast_mul]
    field_simp
    ring
  rw [heq] at hm
  refine (SiteHigh.clip_estimate _ (SiteHigh.uncut M T E r) (SiteHigh.clipped M T E r)).trans ?_
  linarith only [hh, hm, herr]

end GBLin.Fiber

end
