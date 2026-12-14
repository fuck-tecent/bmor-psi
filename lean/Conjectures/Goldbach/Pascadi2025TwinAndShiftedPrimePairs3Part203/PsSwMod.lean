import Main
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPoolFour
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPoolFive
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafMain

section PsSwPrimeScope

/-!
Adapted from Goldbach-Proofs contributors, logtrusoul,
Dyadic2kLitHighModulusGhClosure/Part007.lean, Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90.
Use two prefixes for closed intervals with arbitrary lower endpoint,
and absorb the uniform logarithmic loss into a power of the ambient size.
-/
noncomputable section
namespace PS.SW
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open scoped Classical

theorem prime_sum :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ N → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ X l : ℕ, 2 ≤ X → X ≤ N →
      ‖∑ p ∈ (Icc l X).filter Nat.Prime, χ p‖ ≤ Real.sqrt X * (N:ℝ)^(0.000005:ℝ) := by
  obtain ⟨C,hC,h⟩ := grh_prime_prefix_nonprincipal LFunction_eq_zero_re
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (abl_eventually_logPower_mul_le_rpow 2
    (show 0 < 18*C by positivity) (show (0:ℝ) < 0.000005 by norm_num))]
    with N hL q hq hqN χ hχ X l hX hXN
  have : NeZero q := ⟨by omega⟩
  let T (t : ℕ) := (range (t+1)).filter Nat.Prime
  let E := C * Real.sqrt X * (3 * Real.log N)^2
  have hp (t : ℕ) (ht : t ≤ X) : ‖∑ p ∈ T t, χ p‖ ≤ E := by
    by_cases h₂ : 2 ≤ t
    · refine (h q χ hχ t h₂).trans ?_
      have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
      have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      have hN : (2:ℝ) ≤ N := by exact_mod_cast hX.trans hXN
      have hz : 1 ≤ 2 * (q:ℝ) * t :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hq') ht'
      have hlog : Real.log (2 * (q:ℝ) * t) ≤ 3 * Real.log N := by
        calc
          _ ≤ Real.log ((N:ℝ)^3) := by
            apply Real.log_le_log (zero_lt_one.trans_le hz)
            calc
              _ ≤ (N:ℝ) * N * N := by gcongr; omega
              _ = _ := by ring
          _ = _ := by rw [Real.log_pow]; norm_num
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast ht)) hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg hz) hlog 2) (sq_nonneg _) (by positivity)
    · have he : T t = ∅ := by
        refine eq_empty_of_forall_notMem fun p hpt => ?_
        have h₁ := mem_range.mp (mem_filter.mp hpt).1
        have h₃ := (mem_filter.mp hpt).2.two_le
        omega
      rw [he,sum_empty,norm_zero]
      unfold E
      positivity
  let y := min X (l-1)
  have hy : y ≤ X := min_le_left _ _
  have hsub : T y ⊆ T X := filter_subset_filter _ (range_mono (Nat.succ_le_succ hy))
  have he : (Icc l X).filter Nat.Prime = T X \ T y := by
    ext p
    simp only [T,Finset.mem_sdiff,mem_filter,mem_range,mem_Icc]
    by_cases hpr : p.Prime
    · simp only [hpr,and_true]
      have hp' := hpr.two_le
      unfold y
      omega
    · simp [hpr]
  have hs : (∑ p ∈ T X \ T y, χ p) = (∑ p ∈ T X, χ p) - ∑ p ∈ T y, χ p :=
    eq_sub_of_add_eq (sum_sdiff hsub)
  rw [he,hs]
  refine (norm_sub_le _ _).trans ((add_le_add (hp X le_rfl) (hp y hy)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg _))
  unfold E
  ring

end PS.SW
end

end PsSwPrimeScope

section PsSwDefsScope

noncomputable section
namespace PS.SW
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical

def cube {r : ℕ} (B : Fin r → Finset ℕ) := Fintype.piFinset B
def hits {r : ℕ} (k : ℕ) (B : Fin r → Finset ℕ) :=
  (cube B).filter fun v => Nat.Prime ((∏ i, v i) + 2*k)
def Good {r : ℕ} (N : ℕ) (B : Fin r → Finset ℕ) : Prop :=
  ∃ X : Fin r → ℕ, (∏ i, X i) ≤ 2*N ∧ ∀ i,
    2 ≤ X i ∧ X i ≤ N ∧ (∀ p ∈ B i, (N:ℝ)^b < p) ∧
      ∃ l : ℕ, B i = (Icc l (X i)).filter Nat.Prime
def modCount {r : ℕ} (k q : ℕ) (B : Fin r → Finset ℕ) : ℝ :=
  ((cube B).filter fun v => q ∣ (∏ i, v i) + 2*k).card
def Small (N q : ℕ) : Prop :=
  1 ≤ q ∧ q.Coprime N ∧ ∀ p : ℕ, p.Prime → p ∣ q → (p:ℝ) ≤ (N:ℝ)^(0.1666:ℝ)
def limitQ (N : ℕ) := ⌊(N:ℝ)^(0.49981:ℝ)⌋₊
def Upper (N : ℕ) (w : ArithmeticFunction ℝ) : Prop :=
  (∀ q : ℕ, w q ≠ 0 → q ≤ limitQ N ∧ Small N q ∧ |w q| ≤ 1) ∧
  (∀ m : ℕ, 0 < m → (if m.Prime ∧ (N:ℝ)^(0.1666:ℝ) < m then 1 else 0) ≤
     divisorSum w m) ∧
  oddTotientMass (limitQ N) w ≤ 8.01 * sing N / Real.log N

end PS.SW
end

end PsSwDefsScope

section PsSwBoxScope

/- The restriction to odd divisors follows the finite support argument of
   Goldbach-Proofs contributors, Apache-2.0, Dyadic2kLitRiNarrowStripSieve,
   RI.NarrowStripReduction. Here the support is supplied by Upper and the
   argument is applied to products in a box with a fixed positive shift. -/

noncomputable section
namespace PS.SW
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical

private theorem shift_large {N r k : ℕ} (hN : 2 ≤ N) (hr : 4 ≤ r)
    {B : Fin r → Finset ℕ} (hB : Good N B) {v : Fin r → ℕ} (hv : v ∈ cube B) :
    (N:ℝ)^(0.1666:ℝ) < ((∏ i, v i) + 2*k : ℕ) := by
  obtain ⟨X, _, hX⟩ := hB
  have hi (i : Fin r) : (N:ℝ)^b < v i :=
    (hX i).2.2.1 _ (Fintype.mem_piFinset.mp hv i)
  have hp : 0 < ∏ i, v i := by
    apply prod_pos
    intro i _
    exact (Nat.cast_pos (α := ℝ)).mp ((lt_trans (by positivity) (hi i)))
  let i : Fin r := ⟨0, by omega⟩
  have hvp : v i ≤ (∏ j, v j) + 2*k :=
    (Nat.le_of_dvd hp (dvd_prod_of_mem v (mem_univ i))).trans (Nat.le_add_right _ _)
  refine lt_of_le_of_lt ?_ ((hi i).trans_le (by exact_mod_cast hvp))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
    (by norm_num [b])

private theorem odd_cut {N m : ℕ} (he : Even N) {w : ArithmeticFunction ℝ}
    (hw : Upper N w) (hm : 0 < m) :
    divisorSum w m = ∑ q ∈ oddModuli (limitQ N), if q ∣ m then w q else 0 := by
  rw [divisorSum, ← sum_filter]
  symm
  apply sum_subset
  · intro q hq
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, hm.ne'⟩
  · intro q hq hno
    by_contra hn
    obtain ⟨hl, ⟨h1, hc, _⟩, _⟩ := hw.1 q hn
    have ho := Nat.coprime_two_right.mp (hc.of_dvd_right (even_iff_two_dvd.mp he))
    exact hno (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hl⟩, ho⟩,
      (Nat.mem_divisors.mp hq).1⟩)

private theorem count_sieved {N r k : ℕ} (hN : 2 ≤ N) (he : Even N) (hr : 4 ≤ r)
    {B : Fin r → Finset ℕ} (hB : Good N B) {w : ArithmeticFunction ℝ} (hw : Upper N w) :
    ((hits k B).card:ℝ) ≤ ∑ q ∈ oddModuli (limitQ N), w q * modCount k q B := by
  unfold hits
  rw [← sum_boole]
  calc
    _ ≤ ∑ v ∈ cube B, ∑ q ∈ oddModuli (limitQ N),
          if q ∣ (∏ i, v i) + 2*k then w q else 0 := by
        refine sum_le_sum fun v hv => ?_
        have hv' := shift_large (k := k) hN hr hB hv
        have hm : 0 < (∏ i, v i) + 2*k := by
          exact (Nat.cast_pos (α := ℝ)).mp (lt_trans (by positivity) hv')
        rw [← odd_cut he hw hm]
        simpa only [hv', and_true] using hw.2.1 _ hm
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        rfl

private theorem moduli_cost {N : ℕ} (hN : 2 ≤ N) :
    ((oddModuli (limitQ N)).card:ℝ) * (N:ℝ)^(0.50004:ℝ) ≤ (N:ℝ)^(0.9999:ℝ) := by
  have hc : (oddModuli (limitQ N)).card ≤ limitQ N := by
    unfold oddModuli
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hl : ((limitQ N):ℝ) ≤ (N:ℝ)^(0.49981:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (N:ℝ)^(0.49981:ℝ) * (N:ℝ)^(0.50004:ℝ) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hl) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by positivity : 0 < (N:ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
        (by norm_num)

theorem box {N r k : ℕ} (hN : 2 ≤ N) (he : Even N) (hr : 4 ≤ r)
    (B : Fin r → Finset ℕ) (hB : Good N B) {w : ArithmeticFunction ℝ} (hw : Upper N w)
    (hmod : ∀ q : ℕ, Small N q → q ≤ N →
      |modCount k q B - ((cube B).card:ℝ) / q.totient| ≤ (N:ℝ)^(0.50004:ℝ)) :
    ((hits k B).card:ℝ) ≤ 8.01 * sing N / Real.log N * (cube B).card + (N:ℝ)^(0.9999:ℝ) := by
  have hlim : limitQ N ≤ N := by
    have hl : ((limitQ N):ℝ) ≤ (N:ℝ)^(0.49981:ℝ) := Nat.floor_le (by positivity)
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h := hl.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (0.49981:ℝ) ≤ 1))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ q ∈ oddModuli (limitQ N), w q * modCount k q B := count_sieved hN he hr hB hw
    _ ≤ ∑ q ∈ oddModuli (limitQ N),
          (w q / q.totient * (cube B).card + (N:ℝ)^(0.50004:ℝ)) := by
        refine sum_le_sum fun q _ => ?_
        by_cases hz : w q = 0
        · simp only [hz, zero_mul, zero_div, zero_add]
          positivity
        obtain ⟨hl, hs, hwq⟩ := hw.1 q hz
        have h := hmod q hs (hl.trans hlim)
        have le : w q * (modCount k q B - ((cube B).card:ℝ) / q.totient) ≤
            (N:ℝ)^(0.50004:ℝ) := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul]
          exact (mul_le_mul hwq h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [mul_sub, show w q * (((cube B).card:ℝ) / q.totient) =
          w q / q.totient * (cube B).card by ring] at le
        exact sub_le_iff_le_add'.mp le
    _ = oddTotientMass (limitQ N) w * (cube B).card +
          ((oddModuli (limitQ N)).card:ℝ) * (N:ℝ)^(0.50004:ℝ) := by
        rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, oddTotientMass]
    _ ≤ _ := by
        exact add_le_add (mul_le_mul_of_nonneg_right hw.2.2 (Nat.cast_nonneg _)) (moduli_cost hN)

end PS.SW
end

end PsSwBoxScope

section PsSwFinalScope

noncomputable section
namespace PS.SW
open Filter Finset WangSieve Dyadic2k.RI
open scoped Classical

private theorem boxes_error :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(0.00005:ℝ) * (N:ℝ)^(0.9999:ℝ) ≤ 0.00005 * H N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (Goldbach.Dyadic2k.HighModulus.abl_eventually_logPower_mul_le_rpow
    2 (C := 40000) (by norm_num) (η := 0.00005) (by norm_num)),
    ht.eventually (eventually_gt_atTop 1)] with N hp hn
  have hN := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hpow : (N:ℝ)^(0.00005:ℝ) * (N:ℝ)^(0.99995:ℝ) = N := by
    rw [← Real.rpow_add hN, show (0.00005:ℝ) + 0.99995 = 1 by norm_num, Real.rpow_one]
  have haux := (mul_le_mul_of_nonneg_right hp
    (Real.rpow_nonneg hN.le (0.99995:ℝ))).trans hpow.le
  rw [← Real.rpow_add hN, show (0.00005:ℝ) + 0.9999 = 0.99995 by norm_num,
    H, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [haux, mul_le_mul_of_nonneg_right (sing_half N) hN.le]

private theorem switched_cover {r s k N : ℕ} (T : Finset (Fin r → Finset ℕ)) :
    ((switched r s k N).card:ℝ) ≤
      ((pool r s N \ T.biUnion cube).card:ℝ) + ∑ B ∈ T, ((hits k B).card:ℝ) := by
  have hsub : switched r s k N ⊆ (pool r s N \ T.biUnion cube) ∪ T.biUnion (hits k) := by
    intro v hv
    obtain ⟨hv, hprime⟩ := mem_filter.mp hv
    apply mem_union.mpr
    by_cases hj : v ∈ T.biUnion cube
    · obtain ⟨B, hB, hc⟩ := mem_biUnion.mp hj
      exact Or.inr (mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hc, hprime⟩⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hv, hj⟩)
  have hc : (switched r s k N).card ≤
      (pool r s N \ T.biUnion cube).card + ∑ B ∈ T, (hits k B).card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (add_le_add le_rfl card_biUnion_le))
  exact_mod_cast hc

variable
  (sides : ∀ (r s : ℕ), 4 ≤ r → r ≤ 5 →
    ∀ᶠ N : ℕ in atTop, ∃ T : Finset (Fin r → Finset ℕ),
      (∀ B ∈ T, Good N B) ∧ ((T.card:ℝ) ≤ (N:ℝ)^(0.00005:ℝ)) ∧
      (∑ B ∈ T, (cube B).card) ≤ (pool r s N).card ∧
      ∀ v ∈ pool r s N, v ∉ T.biUnion cube →
        (N:ℝ) - (N:ℝ)/(Real.log N)^3 ≤ ((∏ i, v i):ℕ))
  (tail : ∀ (r s : ℕ), 4 ≤ r → r ≤ 5 →
    ∀ᶠ N : ℕ in atTop, ∀ U : Finset (Fin r → ℕ), U ⊆ pool r s N →
      (∀ v ∈ U, (N:ℝ) - (N:ℝ)/(Real.log N)^3 ≤ ((∏ i, v i):ℕ)) →
      (U.card:ℝ) ≤ 0.00005 * H N)
  (mod_bound : ∀ (r k : ℕ), 4 ≤ r → r ≤ 5 → 1 ≤ k →
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ B : Fin r → Finset ℕ, Good N B →
      ∀ q : ℕ, Small N q → q ≤ N →
      |modCount k q B - ((cube B).card:ℝ) / q.totient| ≤ (N:ℝ)^(0.50004:ℝ))
  (upper : ∀ᶠ N : ℕ in atTop, Even N → ∃ w : ArithmeticFunction ℝ, Upper N w)
  (box : ∀ {N r k : ℕ}, 2 ≤ N → Even N → 4 ≤ r →
    ∀ B : Fin r → Finset ℕ, Good N B → ∀ {w : ArithmeticFunction ℝ}, Upper N w →
    (∀ q : ℕ, Small N q → q ≤ N →
      |modCount k q B - ((cube B).card:ℝ) / q.totient| ≤ (N:ℝ)^(0.50004:ℝ)) →
    ((hits k B).card:ℝ) ≤ 8.01 * sing N / Real.log N * (cube B).card + (N:ℝ)^(0.9999:ℝ))

include sides tail mod_bound upper box

private theorem switched_bound (r s k : ℕ) (hr : 4 ≤ r) (hr' : r ≤ 5) (hk : 1 ≤ k)
    (c : ℝ) (hc : ∀ᶠ N : ℕ in atTop, ((pool r s N).card:ℝ) ≤ c * N / Real.log N) :
    ∀ᶠ N : ℕ in atTop, Special k N →
      ((switched r s k N).card:ℝ) ≤ (8.01 * c + 0.0001) * H N := by
  filter_upwards [sides r s hr hr', tail r s hr hr', mod_bound r k hr hr' hk,
    upper, eventually_ge_atTop 2, boxes_error, hc] with N ht hu hm hw hN herr hp hs
  have he : Even N := by
    obtain ⟨l, _, rfl⟩ := hs
    exact (even_two.mul_right _).mul_right _
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from hN))
  have hsing : 0 < sing N := lt_of_lt_of_le (by norm_num) (sing_half N)
  obtain ⟨w, hw⟩ := hw he
  obtain ⟨T, hgood, ht, hcard, hedge⟩ := ht
  have htail := hu (pool r s N \ T.biUnion cube) sdiff_subset fun v hv =>
    hedge v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  have hsum : (∑ B ∈ T, ((hits k B).card:ℝ)) ≤
      ∑ B ∈ T, (8.01 * sing N / Real.log N * (cube B).card + (N:ℝ)^(0.9999:ℝ)) :=
    sum_le_sum fun B hB => box hN he hr B (hgood B hB) hw (hm hs B (hgood B hB))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hcubes : (∑ B ∈ T, ((cube B).card:ℝ)) ≤ c * N / Real.log N := by
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr hcard).trans hp
  have hmain := mul_le_mul_of_nonneg_left hcubes
    (show 0 ≤ 8.01 * sing N / Real.log N by positivity)
  have hextra := (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (N:ℝ)^(0.9999:ℝ) by positivity)).trans herr
  refine (switched_cover T).trans ((add_le_add htail
    (hsum.trans (add_le_add hmain hextra))).trans ?_)
  unfold H
  exact le_of_eq (by ring)

theorem correction_bound (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Special k N → PS.correction k N ≤ 0.1116 * H N := by
  filter_upwards [switched_bound sides tail mod_bound upper box 4 3 k le_rfl
      (by decide) hk 0.15445 pool_four,
    switched_bound sides tail mod_bound upper box 5 0 k (by decide) le_rfl
      hk 0.082 pool_five] with N h4 h5 hs
  have hH : 0 ≤ H N := by
    have hsing : 0 < sing N := lt_of_lt_of_le (by norm_num) (sing_half N)
    unfold H
    positivity
  unfold correction
  linarith only [h4 hs, h5 hs, hH]

end PS.SW
end

end PsSwFinalScope

section PsSwModScope

/- Character projection for products of primes at a fixed even shift.
   Adapted from Goldbach-Proofs contributors, tazocin, WuSwitchUpper.lean,
   revision 179912877bbcea1146409ff2eb00f3fa9d2e7521, Apache-2.0.
   Work on tuples, without assuming distinct products. -/
noncomputable section
namespace PS.SW
open Filter Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical

private lemma cube_coprime {N q r : ℕ} {B : Fin r → Finset ℕ}
    (hN : 1 ≤ N) (hB : Good N B) (hq : Small N q)
    {v : Fin r → ℕ} (hv : v ∈ cube B) : (∏ i, v i).Coprime q := by
  obtain ⟨X, _, hx⟩ := hB
  apply Nat.Coprime.prod_left
  intro i _
  have hi : v i ∈ B i := Fintype.mem_piFinset.mp hv i
  have hlarge := (hx i).2.2.1 _ hi
  obtain ⟨l, hl⟩ := (hx i).2.2.2
  rw [hl] at hi
  have hp := (mem_filter.mp hi).2
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact hlarge.not_ge ((hq.2.2 _ hp hd).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num [PS.b])))

private lemma cube_projection {q k r : ℕ} [NeZero q] {B : Fin r → Finset ℕ}
    (hk : (2*k).Coprime q) (hu : ∀ v ∈ cube B, (∏ i, v i).Coprime q) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor),
      χ (-((2*k:ℕ) : ZMod q))⁻¹ * ∑ v ∈ cube B, χ ((∏ i, v i : ℕ) : ZMod q)) =
      (modCount k q B : ℂ) * (q.totient:ℂ) - ((cube B).card:ℂ) := by
  have ha : IsUnit (-((2*k:ℕ) : ZMod q)) := ((ZMod.isUnit_iff_coprime _ _).mpr hk).neg
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ v ∈ cube B, ((if q ∣ (∏ i, v i) + 2*k then (1:ℂ) else 0) *
          (q.totient:ℂ) - 1) := by
      refine sum_congr rfl fun v hv => ?_
      have he : -((2*k:ℕ):ZMod q) = ((∏ i, v i : ℕ):ZMod q) ↔
          q ∣ (∏ i, v i) + 2*k := by
        rw [neg_eq_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      rw [nonprincipal_character_sum ha, ite_eq_left ((ZMod.isUnit_iff_coprime _ _).mpr (hu v hv)),
        if_congr he rfl rfl]
      split <;> simp
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole]
      simp [modCount]

private lemma cube_error {q k r : ℕ} [NeZero q] {B : Fin r → Finset ℕ}
    (hk : (2*k).Coprime q) (hu : ∀ v ∈ cube B, (∏ i, v i).Coprime q)
    {Y : ℝ} (hy : 0 ≤ Y)
    (ht : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ v ∈ cube B, χ ((∏ i, v i : ℕ) : ZMod q)‖ ≤ Y) :
    |modCount k q B - ((cube B).card:ℝ) / q.totient| ≤ Y := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => 1 < χ.conductor)
  have hc : (S.card:ℝ) ≤ q.totient := by
    apply Nat.cast_le.mpr
    exact (card_le_univ S).trans_eq (Nat.card_eq_fintype_card.symm.trans
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q))
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, abs_of_pos hp, div_mul_cancel₀ _ hp.ne',
    ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, ← cube_projection hk hu]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ ∈ S, Y := by
      apply sum_le_sum
      intro χ hχ
      have hn : χ ≠ 1 := by
        intro e
        have h := (mem_filter.mp hχ).2
        simp [e, DirichletCharacter.conductor_one] at h
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ hn)
    _ ≤ Y * q.totient := by
      rw [sum_const, nsmul_eq_mul, mul_comm Y]
      exact mul_le_mul_of_nonneg_right hc hy

private lemma product_cost {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ 5)
    (hs : 2 ≤ (N:ℝ)^(0.000015:ℝ)) {X : Fin r → ℕ} (hx : (∏ i, X i) ≤ 2*N) :
    (∏ i, Real.sqrt (X i) * (N:ℝ)^(0.000005:ℝ)) ≤ (N:ℝ)^(0.50004:ℝ) := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : (0:ℝ) < N := zero_lt_one.trans_le h
  have hr' : (r:ℝ) ≤ 5 := by exact_mod_cast hr
  rw [prod_mul_distrib, ← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (X i)),
    ← Nat.cast_prod, prod_const, card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hn.le]
  calc
    _ ≤ Real.sqrt (2 * (N:ℝ)) * (N:ℝ)^(0.000025:ℝ) := by
      exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hx))
        (Real.rpow_le_rpow_of_exponent_le h (by linarith)) (by positivity) (by positivity)
    _ ≤ ((N:ℝ)^(0.000015:ℝ) * (N:ℝ)^(1/2:ℝ)) * (N:ℝ)^(0.000025:ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((show Real.sqrt 2 ≤ 2 by norm_num [Real.sqrt_le_iff]).trans hs)
          (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hn]; norm_num

theorem mod_bound (r k : ℕ) (_hr : 4 ≤ r) (hr' : r ≤ 5) (_hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ B : Fin r → Finset ℕ, Good N B →
      ∀ q : ℕ, Small N q → q ≤ N →
      |modCount k q B - ((cube B).card:ℝ) / q.totient| ≤ (N:ℝ)^(0.50004:ℝ) := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 0.000015 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [prime_sum, eventually_ge_atTop 1, ht.eventually_ge_atTop 2]
    with N hpr hN hs hsp B hb q hq hqN
  have : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq.1⟩
  have hd : 2*k ∣ N := by
    obtain ⟨l,_,rfl⟩ := hsp
    exact dvd_mul_right _ _
  refine cube_error (hq.2.1.of_dvd_right hd).symm
    (fun _ hv => cube_coprime hN hb hq hv) (by positivity) ?_
  obtain ⟨X,hx,hb⟩ := hb
  intro χ hχ
  have he : (∑ v ∈ cube B, χ ((∏ i, v i : ℕ) : ZMod q)) =
      ∏ i, ∑ p ∈ B i, χ (p : ZMod q) := by
    rw [prod_univ_sum B (fun _ p => χ (p : ZMod q))]
    simp only [cube, Nat.cast_prod, map_prod]
  rw [he, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_).trans (product_cost hN hr' hs hx)
  intro i _
  obtain ⟨h₁,h₂,_,l,hl⟩ := hb i
  rw [hl]
  exact hpr q hq.1 hqN χ hχ _ _ h₁ h₂

end PS.SW
end

end PsSwModScope

section PsSwSidesScope

/-!
Partition the prime coordinates on a logarithmic mesh. Keep only nonempty
Cartesian products lying entirely under the product cutoff. Any omitted
point shares a cell with a product greater than the cutoff.
-/

noncomputable section
namespace PS.SW
open Filter Finset WangSieve Dyadic2k.RI
open scoped Classical

private def tag (N p : ℕ) := ⌊(Real.log N)^5 * Real.log p⌋₊

private def side (s N i j : ℕ) :=
  (boxSide s N i).filter (fun p => tag N p = j)

private def cell {r : ℕ} (s N : ℕ) (u : Fin r → ℕ) : Fin r → Finset ℕ :=
  fun i => side s N i.val (u i)

private def labels (r N : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ => range (⌊(Real.log N)^6⌋₊ + 1))

private def inside (r s N : ℕ) : Finset (Fin r → Finset ℕ) :=
  ((labels r N).image (cell s N)).filter fun B =>
    (cube B).Nonempty ∧ cube B ⊆ pool r s N

variable {r s N i j p q : ℕ}

private lemma tag_mono (hL : 1 ≤ Real.log N) (hp : 2 ≤ p) (hpq : p ≤ q) :
    tag N p ≤ tag N q := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hL' := zero_lt_one.trans_le hL
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log h (Nat.cast_le.mpr hpq)) (by positivity))

private lemma side_between (hL : 1 ≤ Real.log N)
    (hp : p ∈ side s N i j) (hq : q ∈ side s N i j)
    {m : ℕ} (hm : m.Prime) (h₁ : p ≤ m) (h₂ : m ≤ q) : m ∈ side s N i j := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hp₀,_,hp₁,_⟩ := mem_filter.mp hp
  obtain ⟨hq₀,_,_,hq₁⟩ := mem_filter.mp hq
  have hp₂ := (mem_Icc.mp hp₀).1
  have hm₂ := hp₂.trans h₁
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hm₂,h₂.trans (mem_Icc.mp hq₀).2⟩,hm,hp₁.trans_le (Nat.cast_le.mpr h₁),
    fun h => (Nat.cast_le.mpr h₂).trans (hq₁ h)⟩,?_⟩
  exact le_antisymm ((tag_mono hL hm₂ h₂).trans_eq hq')
    (hp'.symm.trans_le (tag_mono hL hp₂ h₁))

private lemma side_interval (hL : 1 ≤ Real.log N) (hn : (side s N i j).Nonempty) :
    side s N i j =
      (Icc ((side s N i j).min' hn) ((side s N i j).max' hn)).filter Nat.Prime := by
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hp,le_max' _ _ hp⟩,
      (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
  · intro hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact side_between hL (min'_mem _ hn) (max'_mem _ hn) hm
      (mem_Icc.mp hp).1 (mem_Icc.mp hp).2

private lemma inside_good (hL : 1 ≤ Real.log N) {B : Fin r → Finset ℕ}
    (hB : B ∈ inside r s N) : Good N B := by
  obtain ⟨hB,⟨v,hv⟩,hsub⟩ := mem_filter.mp hB
  obtain ⟨u,_,rfl⟩ := mem_image.mp hB
  have hn (i : Fin r) : (side s N i.val (u i)).Nonempty :=
    ⟨v i,Fintype.mem_piFinset.mp hv i⟩
  let X := fun i => (side s N i.val (u i)).max' (hn i)
  have hx (i : Fin r) : X i ∈ side s N i.val (u i) := max'_mem _ (hn i)
  have hp := (mem_filter.mp (hsub (Fintype.mem_piFinset.mpr hx))).2
  refine ⟨X,hp.trans (by omega),fun i => ?_⟩
  have hi := mem_Icc.mp (mem_filter.mp (mem_filter.mp (hx i)).1).1
  exact ⟨hi.1,hi.2,fun p h => (mem_filter.mp (mem_filter.mp h).1).2.2.1,
    _,side_interval hL (hn i)⟩

private lemma inside_disjoint (r s N : ℕ) :
    (↑(inside r s N) : Set (Fin r → Finset ℕ)).PairwiseDisjoint cube := by
  intro B hB D' hD hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hD).1
  refine disjoint_left.mpr fun w hu hv => hne ?_
  apply congrArg (cell s N)
  funext i
  exact (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).2.symm.trans
    (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).2

private lemma inside_mass (r s N : ℕ) :
    (∑ B ∈ inside r s N, (cube B).card) ≤ (pool r s N).card := by
  rw [← card_biUnion (inside_disjoint r s N)]
  refine card_le_card fun v hv => ?_
  obtain ⟨B,hB,hv⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hB).2.2 hv

private lemma inside_card (r s : ℕ) (hL : 1 ≤ Real.log N) :
    ((inside r s N).card:ℝ) ≤ (2:ℝ)^r * (Real.log N)^(6*r) := by
  have hc : (inside r s N).card ≤ (labels r N).card :=
    (card_filter_le _ _).trans card_image_le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [labels,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    card_range,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul,← mul_pow]
  have he : 1 ≤ (Real.log N)^6 := one_le_pow₀ hL
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (zero_le_one.trans he)]) r

private lemma tag_close (hL : 1 ≤ Real.log N) (hp : 2 ≤ p)
    (he : tag N q = tag N p) :
    (Real.log N)^5 * (Real.log q - Real.log p) ≤ 1 := by
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₂ := Real.log_nonneg hp₁
  have hL' := zero_lt_one.trans_le hL
  have ha := Nat.lt_floor_add_one ((Real.log N)^5 * Real.log q)
  unfold tag at he
  rw [he] at ha
  have hb := Nat.floor_le (show 0 ≤ (Real.log N)^5 * Real.log p by positivity)
  rw [mul_sub]
  linarith

private lemma products_close (hL : 1 ≤ Real.log N) {v w : Fin r → ℕ}
    (hv : ∀ i, 2 ≤ v i) (hw : ∀ i, 2 ≤ w i)
    (he : ∀ i, tag N (w i) = tag N (v i)) :
    (Real.log N)^5 * (Real.log ((∏ i, w i : ℕ) : ℝ) -
      Real.log ((∏ i, v i : ℕ) : ℝ)) ≤ r := by
  have h₁ (i) : (v i:ℝ) ≠ 0 := by exact_mod_cast ((by decide : 0 < 2).trans_le (hv i)).ne'
  have h₂ (i) : (w i:ℝ) ≠ 0 := by exact_mod_cast ((by decide : 0 < 2).trans_le (hw i)).ne'
  rw [Nat.cast_prod,Nat.cast_prod,Real.log_prod (fun i _ => h₂ i),
    Real.log_prod (fun i _ => h₁ i),← sum_sub_distrib,mul_sum]
  simpa using sum_le_sum (s := (univ : Finset (Fin r))) fun i _ => tag_close hL (hv i) (he i)

private lemma boundary {L V W : ℝ} (hL : 1 ≤ L) (hr : (r:ℝ) ≤ L)
    (hv : 0 < V) (hw : 0 < W) (hN : (N:ℝ) ≤ W)
    (he : L^5*(Real.log W - Real.log V) ≤ r) :
    (N:ℝ) - (N:ℝ)/L^3 ≤ V := by
  have hl := zero_lt_one.trans_le hL
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv hw)
  rw [Real.log_div hv.ne' hw.ne'] at hlog
  have hh : 1 - V/W ≤ 1/L^3 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L^5)
    rw [show L^5*(1/L^3) = L^2 by field_simp]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ L^5))
      (he.trans (hr.trans (le_self_pow₀ hL (by decide : 2 ≠ 0))))
    linarith
  have hex : 0 ≤ 1 - 1/L^3 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ hL))
  calc
    _ = (1-1/L^3) * N := by ring
    _ ≤ (1-1/L^3) * W := mul_le_mul_of_nonneg_left hN hex
    _ ≤ V := (le_div_iff₀ hw).mp (by linarith)

private lemma omitted (hL : 1 ≤ Real.log N) (hr : (r:ℝ) ≤ Real.log N)
    {v : Fin r → ℕ} (hv : v ∈ pool r s N)
    (hout : v ∉ (inside r s N).biUnion cube) :
    (N:ℝ) - (N:ℝ)/(Real.log N)^3 ≤ ((∏ i, v i):ℕ) := by
  let u : Fin r → ℕ := fun i => tag N (v i)
  have hv₀ (i : Fin r) : v i ∈ boxSide s N i.val :=
    Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i
  have hv₁ (i : Fin r) := mem_Icc.mp (mem_filter.mp (hv₀ i)).1
  have hu : u ∈ labels r N := by
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (tag_mono hL (hv₁ i).1 (hv₁ i).2).trans_eq (by rw [tag,← pow_succ])
  have hvc : v ∈ cube (cell s N u) :=
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨hv₀ i,rfl⟩
  have hex : ∃ w ∈ cube (cell s N u), N < ∏ i, w i := by
    by_contra! hnone
    apply hout
    refine mem_biUnion.mpr ⟨cell s N u,mem_filter.mpr
      ⟨mem_image_of_mem _ hu,⟨v,hvc⟩,?_⟩,hvc⟩
    intro w hw
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hw i)).1),hnone w hw⟩
  obtain ⟨w,hw,hW⟩ := hex
  have hw₀ (i : Fin r) : w i ∈ side s N i.val (u i) := Fintype.mem_piFinset.mp hw i
  have hw₁ (i : Fin r) : 2 ≤ w i := (mem_Icc.mp
    (mem_filter.mp (mem_filter.mp (hw₀ i)).1).1).1
  have hvp : 0 < ∏ i, v i := prod_pos fun i _ => (by decide : 0 < 2).trans_le (hv₁ i).1
  exact boundary hL hr (Nat.cast_pos.mpr hvp) (Nat.cast_pos.mpr (Nat.zero_le N |>.trans_lt hW))
    (Nat.cast_le.mpr hW.le) (products_close hL (fun i => (hv₁ i).1) hw₁
      (fun i => (mem_filter.mp (hw₀ i)).2))

theorem sides (r s : ℕ) (hr : 4 ≤ r) (hr' : r ≤ 5) :
    ∀ᶠ N : ℕ in atTop, ∃ T : Finset (Fin r → Finset ℕ),
      (∀ B ∈ T, Good N B) ∧ ((T.card:ℝ) ≤ (N:ℝ)^(0.00005:ℝ)) ∧
      (∑ B ∈ T, (cube B).card) ≤ (pool r s N).card ∧
      ∀ v ∈ pool r s N, v ∉ T.biUnion cube →
        (N:ℝ) - (N:ℝ)/(Real.log N)^3 ≤ ((∏ i, v i):ℕ) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 5,
    ht.eventually (Goldbach.Dyadic2k.HighModulus.abl_eventually_logPower_mul_le_rpow
      (6*r) (C := 2^r) (η := 0.00005) (by positivity) (by norm_num))] with N hL hC
  have hrN : (r:ℝ) ≤ Real.log N :=
    (show (r:ℝ) ≤ 5 by exact_mod_cast hr').trans hL
  have hL' : 1 ≤ Real.log N :=
    (show (1:ℝ) ≤ r by exact_mod_cast (show 1 ≤ r by omega)).trans hrN
  exact ⟨inside r s N,fun _ h => inside_good hL' h,(inside_card r s hL').trans hC,
    inside_mass r s N,fun _ h => omitted hL' hrN h⟩

end PS.SW
end

end PsSwSidesScope

section PsSwTailScope

/-!
SPDX-License-Identifier: Apache-2.0
The product multiplicity argument is adapted from Goldbach-Proofs contributors,
tazocin, SynthLichtman2023TwfGoldbachUpperBound33907/WuSwitchClose.lean,
revision 179912877bbcea1146409ff2eb00f3fa9d2e7521. That file adapts
WeakChenUnrestrictedComplementMass/ChenCoverEdge.lean,
revision acd786e73c02e7cfeba4e7cda998230a839c7413 (Apache-2.0).
Here all coordinates are prime, so the original tuple gives the coordinate
set directly. Only the upper endpoint strip is charged.
-/

noncomputable section
namespace PS.SW
open Filter Finset WangSieve Dyadic2k.RI
open scoped Classical

private theorem coordinate_prime {r s N : ℕ} {v : Fin r → ℕ}
    (hv : v ∈ pool r s N) (i : Fin r) : (v i).Prime :=
  (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)).2.1

private theorem product_count {r s N : ℕ} {U : Finset (Fin r → ℕ)} {T : Finset ℕ}
    (hu : U ⊆ pool r s N) (ht : ∀ v ∈ U, (∏ i, v i) ∈ T) :
    U.card ≤ r^r * T.card := by
  refine card_le_mul_card_image_of_maps_to ht _ fun m _ => ?_
  by_cases he : (U.filter (fun v => (∏ i, v i) = m)).Nonempty
  · obtain ⟨w, hw⟩ := he
    obtain ⟨hw, hwm⟩ := mem_filter.mp hw
    have hs : U.filter (fun v => (∏ i, v i) = m) ⊆
        Fintype.piFinset (fun _ : Fin r => univ.image w) := by
      intro v hv
      obtain ⟨hv, hvm⟩ := mem_filter.mp hv
      apply Fintype.mem_piFinset.mpr
      intro i
      have hp := coordinate_prime (hu hv) i
      have hd : v i ∣ ∏ j, w j := by
        rw [hwm, ← hvm]
        exact dvd_prod_of_mem _ (mem_univ i)
      by_contra hn
      apply hp.coprime_iff_not_dvd.mp _ hd
      refine Nat.coprime_fintype_prod_right_iff.mpr fun j =>
        hp.coprime_iff_not_dvd.mpr fun hj => ?_
      exact hn (mem_image.mpr ⟨j, mem_univ _, ((Nat.prime_dvd_prime_iff_eq hp
        (coordinate_prime (hu hw) j)).mp hj).symm⟩)
    have hc := card_le_card hs
    rw [Fintype.card_piFinset_const] at hc
    exact hc.trans (Nat.pow_le_pow_left (card_image_le.trans (by simp)) _)
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

theorem tail (r s : ℕ) (hr : 4 ≤ r) (hr' : r ≤ 5) :
    ∀ᶠ N : ℕ in atTop, ∀ U : Finset (Fin r → ℕ), U ⊆ pool r s N →
      (∀ v ∈ U, (N:ℝ) - (N:ℝ)/(Real.log N)^3 ≤ ((∏ i, v i):ℕ)) →
      (U.card:ℝ) ≤ 0.00005 * H N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 250000000,
    ht.eventually (Goldbach.Dyadic2k.HighModulus.abl_eventually_logPower_mul_le_rpow
      3 (C := 1) one_pos (η := 1) one_pos)] with N hl hpow U hu hedge
  change 250000000 ≤ Real.log N at hl
  have hlog : 0 < Real.log N := by linarith only [hl]
  let W : ℝ := (N:ℝ)/(Real.log N)^3
  have hW : 1 ≤ W := by
    unfold W
    rw [le_div_iff₀ (by positivity)]
    simpa only [one_mul, Real.rpow_one] using hpow
  have hT : ∀ v ∈ U, (∏ i, v i) ∈ Icc (N-⌊W⌋₊) N := by
    intro v hv
    have hN := (mem_filter.mp (hu hv)).2
    refine mem_Icc.mpr ⟨?_, hN⟩
    have hd : N - (∏ i, v i) ≤ ⌊W⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hN]
      exact sub_le_comm.mp (hedge v hv)
    omega
  have hcard : ((Icc (N-⌊W⌋₊) N).card:ℝ) ≤ W + W := by
    have hc : (Icc (N-⌊W⌋₊) N).card ≤ ⌊W⌋₊ + 1 := by rw [Nat.card_Icc]; omega
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (zero_le_one.trans hW)) hW
  have hrp : ((r^r:ℕ):ℝ) ≤ 3125 := by
    have h₁ := Nat.pow_le_pow_right (show 0 < r by omega) hr'
    exact_mod_cast h₁.trans ((Nat.pow_le_pow_left hr' 5).trans (by decide : 5^5 ≤ 3125))
  have hsing : 6250 ≤ 0.00005 * sing N * Real.log N := by
    have hs := mul_le_mul_of_nonneg_right (sing_half N) hlog.le
    linarith only [hs, hl]
  calc
    (U.card:ℝ) ≤ ((r^r:ℕ):ℝ) * ((Icc (N-⌊W⌋₊) N).card:ℝ) := by
      exact_mod_cast product_count hu hT
    _ ≤ 3125 * (W + W) := mul_le_mul hrp hcard (by positivity) (by norm_num)
    _ = 6250 * W := by ring
    _ ≤ 0.00005 * sing N * Real.log N * W :=
      mul_le_mul_of_nonneg_right hsing (zero_le_one.trans hW)
    _ = 0.00005 * H N := by
      unfold W H
      field_simp

end PS.SW
end

end PsSwTailScope

section PsSwUpperScope

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the local PsLeaf and WuLeaf.lean, WuPrefixLeaf.lean in
Goldbach-Proofs, contributors and tazocin, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
The density argument uses the Wang sieve estimates in
PortWangSieveS1BaseCountLowerPremise, c6a5a42cd0b842eec733443a0beacaa839792dba.
For switching we use the unmarked upper weight at the endpoint d = 3 z
and keep its prime support and its sharp coefficient bound.
-/

noncomputable section
namespace PS.SW
open Finset Filter WangSieve Dyadic2k.RI WuChen WuChen.Mesh WuChen.Leaf
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open scoped Classical Topology

private theorem rate_choice {d z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hd : 2*z ≤ d) (hprice : Ideal.plus d z < 8.01) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop,
      rosserDensityProduct (primeSet z N) * upperRate (d/z) e ≤
        8.01 * sing N / Real.log N := by
  have hc : Continuous (fun e => densityLimit z * upperRate (d/z) e) := by
    unfold upperRate
    fun_prop
  have hf : densityLimit z * upperRate (d/z) 0 = Ideal.plus d z := by
    have ht : 1 < d/z := (lt_div_iff₀ hz).mpr (by linarith)
    rw [density_eq hz, Ideal.plus_as_upper (by linarith) hz, Ideal.upper_eq ht, upperRate,
      Real.exp_zero, add_zero, one_mul]
  have hb : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), densityLimit z * upperRate (d/z) e < 8.01 :=
    hc.continuousAt.eventually (gt_mem_nhds (hf.trans_lt hprice))
  obtain ⟨r,hr,hc'⟩ := Metric.eventually_nhds_iff.mp hb
  let e := r/2
  have he : 0 < e := half_pos hr
  refine ⟨e, he, ?_⟩
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos he]
    exact half_lt_self hr
  have h := (densityRatio_tendsto hz hz').mul_const (upperRate (d/z) e)
  filter_upwards [h.eventually_le_const (hc' hdist), eventually_gt_atTop 1] with N h1 hN
  have hs : 0 < sing N := by linarith only [sing_half N]
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hid : densityRatio z N * upperRate (d/z) e * (sing N / Real.log N) =
      rosserDensityProduct (primeSet z N) * upperRate (d/z) e := by
    unfold densityRatio
    field_simp
  rw [← hid, mul_div_assoc (8.01:ℝ)]
  exact mul_le_mul_of_nonneg_right h1 (div_pos hs hl).le

private theorem small_primes {η : ℝ} {N D : ℕ} {aU : ArithmeticFunction ℝ}
    (hN : 1 ≤ N) (hη : η ≤ 0.1666) (hu : Seed η N aU)
    (hM : smallLevel N * D ≤ limitQ N) :
    ∀ q : ℕ, (aU * rosserArithmeticWeight (band η 0.1666 N) D true) q ≠ 0 →
      q ≤ limitQ N ∧ Small N q ∧
        |(aU * rosserArithmeticWeight (band η 0.1666 N) D true) q| ≤ 1 := by
  let P := band η 0.1666 N
  let w := rosserArithmeticWeight P D true
  have hp : HasPrimeSupport P w := fun _ h =>
    (rosserArithmeticWeight_support P D true (fun _ h' => band_info h') h).2.2.2
  have hprime : HasPrimeSupport (primeSet 0.1666 N) (aU * w) :=
    prime_support_mul (prime_support_le hu.prime (primeSet_mono hN hη))
      (prime_support_le hp sdiff_subset)
  have hs : Supported (limitQ N) (aU * w) :=
    oddSupport_convolution hM hu.support (rosser_support (fun _ h => band_info h) le_rfl)
  intro q hq
  have hq' : Odd q ∧ q ≤ limitQ N := Classical.byContradiction fun hn => hq (hs q hn)
  have hc : Nat.Coprime N q :=
    prime_support_coprime (fun _ h => (primeSet_mem.mp h).2.2.1) hprime hq
  refine ⟨hq'.2, ⟨hq'.1.pos,hc.symm,?_⟩,?_⟩
  · intro p hpr hpd
    exact (primeSet_mem.mp (hprime q hq (Nat.mem_primeFactors.mpr
      ⟨hpr,hpd,hq'.1.pos.ne'⟩))).2.2.2
  exact abs_mul_of_coprime (fun _ _ => coprime_of_disjoint_prime_support
    (band_disjoint η 0.1666 N) hu.prime hp) hu.bounded
    (rosserArithmeticWeight_abs_le_one P D true) q

private theorem covers_primes {η e : ℝ} {N D : ℕ} {aL aU : ArithmeticFunction ℝ}
    (hN : 1 ≤ N) (hη : η ≤ 0.1666) (hs : SeedPair η e N aL aU)
    (hD : 1 < D) (hcut : ∀ p ∈ band η 0.1666 N, p < D) :
    ∀ m : ℕ, 0 < m → (if m.Prime ∧ (N:ℝ)^(0.1666:ℝ) < m then 1 else 0) ≤
      divisorSum (aU * rosserArithmeticWeight (band η 0.1666 N) D true : ArithmeticFunction ℝ) m := by
  intro m hm
  let P := band η 0.1666 N
  have hp (t : Bool) : HasPrimeSupport P (rosserArithmeticWeight P D t) :=
    fun _ h => (rosserArithmeticWeight_support P D t (fun _ h' => band_info h') h).2.2.2
  have hq := rosser_divisor_sum_sandwich P D hm.ne' (fun _ h => (band_info h).1) hcut hD
  have h := (presievedRosser_pointwise (band_disjoint η 0.1666 N) _ _ _ _
    hs.lower.prime hs.upper.prime (hp false) (hp true) hm.ne' (hs.pointwise m hm.ne') hq).2
  rw [band_union hN hη] at h
  refine le_trans ?_ h
  unfold sieveSetIndicator
  split
  · rename_i hpr
    have hpass : ∀ p ∈ primeSet 0.1666 N, ¬p ∣ m := by
      intro p hmem hd
      obtain ⟨hp',_,_,hle⟩ := primeSet_mem.mp hmem
      have heq := ((Nat.dvd_prime hpr.1).mp hd).resolve_left hp'.ne_one
      exact hpr.2.not_ge (heq ▸ hle)
    rw [ite_eq_left hpass]
  split <;> norm_num

private theorem cutoff_budget {N : ℕ} (hN : 1 ≤ N) :
    smallLevel N * ⌊(N:ℝ)^(0.4998:ℝ)⌋₊ ≤ limitQ N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  unfold smallLevel limitQ
  apply Nat.le_floor
  rw [Nat.cast_mul, show (0.49981:ℝ) = 1 / 100000 + 0.4998 by norm_num,
    Real.rpow_add hn]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)

theorem upper : ∀ᶠ N : ℕ in atTop, Even N → ∃ w : ArithmeticFunction ℝ, Upper N w := by
  have hz : (0:ℝ) < 0.1666 := by norm_num
  have hd : (2:ℝ)*0.1666 ≤ 0.4998 := by norm_num
  have hprice : Ideal.plus 0.4998 0.1666 < 8.01 := by
    rw [Ideal.plus_small (by norm_num : (0.4998:ℝ) ≤ 3 * 0.1666)]
    norm_num
  obtain ⟨e,he,ht⟩ := rate_choice hz (by norm_num) hd hprice
  obtain ⟨η,_,hη,hseed⟩ := exists_seed_pair he
  have hη' : η ≤ 0.1666 := hη.le.trans (by norm_num)
  filter_upwards [ht,hseed,joined hz hd he,level_ready hz hd,eventually_ge_atTop 1]
    with N hm hs hj hD hN _
  obtain ⟨aL,aU,hpair⟩ := hs
  have hM := cutoff_budget hN
  refine ⟨aU * rosserArithmeticWeight (band η 0.1666 N) ⌊(N:ℝ)^(0.4998:ℝ)⌋₊ true,
    small_primes hN hη' hpair.upper hM, covers_primes hN hη' hpair hD.1 (hD.2 η),?_⟩
  exact (hj η hη' aL aU hpair _ hM).2.trans hm

end PS.SW
end

end PsSwUpperScope
