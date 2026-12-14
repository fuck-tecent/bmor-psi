import Conjectures.Erdos.SmoothTriplesShortLagWindow
import Conjectures.Erdos.SmoothTriplesSmallRowMass

open Finset Filter

private theorem lagRow (b : ℕ → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    let A := fun r : ℕ => ∑ i ∈ Icc 1 (h-r), b i * b (i+r)
    let U := (∑ i ∈ Icc 1 h, b i)^2 / (h:ℝ)
    U ≤ h ∧ U ≤ 2 / (k:ℝ)^2 * (∑ r ∈ Ico 1 k, ((k:ℝ)-r) * A r) +
        (h:ℝ) / k + k := by
  intro A U
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb' : |∑ i ∈ Icc 1 h, b i| ≤ (h:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))
  have hu : U ≤ h := by
    apply (div_le_iff₀ hp).mpr
    simpa only [sq_abs, ← sq] using (pow_le_pow_left₀ (abs_nonneg _) hb' 2)
  have ha : A 0 ≤ h := by
    simp only [A,Nat.sub_zero,Nat.add_zero]
    apply le_trans (b := ∑ _i ∈ Icc 1 h, (1:ℝ)) _ (by simp)
    exact sum_le_sum fun i _ => by nlinarith [abs_le.mp (hb i) |>.1, abs_le.mp (hb i) |>.2]
  refine ⟨hu, ?_⟩
  let L := ∑ r ∈ Ico 1 k, ((k:ℝ)-r) * A r
  have hw : (k:ℝ)^2 * (U * h) ≤ ((h:ℝ)+k-1)*(k*A 0 + 2*L) := by
    rw [show U * h = _ from div_mul_cancel₀ _ hp.ne']
    exact Conjectures.Erdos.SmoothTriplesShortLagWindow h k b hh hk
  have hw' : (k:ℝ)^2 * (U * h) ≤ ((h:ℝ)+k-1)*(k*h + 2*L) :=
    hw.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left ha kp.le) _) (by linarith))
  change U ≤ 2 / (k:ℝ)^2 * L + (h:ℝ) / k + k
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 from by positivity)
  have aux : (k:ℝ)^2 * (U - k) ≤ k*h + 2*L := by
    apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+k-1 by linarith)
    have e := mul_le_mul_of_nonneg_left hu (show 0 ≤ (k:ℝ)^2 * (k-1) by
      exact mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith only [hw', e, mul_nonneg (sq_nonneg (k:ℝ))
      (show 0 ≤ (h:ℝ) + k*(k-1) from add_nonneg hp.le (mul_nonneg kp.le (by linarith)))]
  field_simp
  linarith

private theorem primeQuotientSum (n : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ n < p^2) :
    (∑ p ∈ P, ((n / p : ℕ) : ℝ)) ≤ (n:ℝ) := by
  have hm (i : ℕ) (hi : i ∈ range n) : (P.filter fun p => p ∣ i+1).card ≤ 1 := by
    have hl := mem_range.mp hi
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    by_contra he
    have h := Nat.le_of_dvd (Nat.succ_pos i)
      ((Nat.coprime_primes (hp a ha).1 (hp b hb).1).mpr he |>.mul_dvd_of_dvd_of_dvd ha' hb')
    rcases le_total a b with h'|h'
    · nlinarith [(hp a ha).2]
    · nlinarith [(hp b hb).2]
  norm_cast
  simp_rw [← Nat.card_multiples, card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  exact (sum_le_sum hm).trans (by simp)

set_option maxHeartbeats 1200000 in

theorem Conjectures.Erdos.SmoothTriplesEnergyMinusLags : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let B := fun (X : ℝ) (n : ℕ) =>
      let S := fun m : ℕ =>
        if 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ((p ^ 2 : ℕ) : ℝ) ≤ X then (1 : ℝ) else 0
      (S (n - 1) - s) * (S (n + 1) - s)
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let ds := fun (X : ℝ) (p : ℕ) => Finset.Icc 1 (min ⌊Real.log X⌋₊ (N X / p))
    let H := fun (X : ℝ) (p d : ℕ) => N X / (p*d)
    let Y := fun X : ℝ => X ^ (1 / Real.sqrt (R X) : ℝ)
    let K := fun X : ℝ => ⌈Real.sqrt (R X)⌉₊
    let S := fun X : ℝ =>
      (2 / (X * (K X : ℝ)^2)) *
        ∑ p ∈ P X, ∑ d ∈ ds X p, if 2 ≤ d ∧ Y X < (H X p d : ℝ) then
          (∑ h ∈ Finset.Ico 1 (K X), ((K X : ℝ) - h) *
            ∑ q ∈ Finset.Icc 1 (H X p d - h), B X (p*d*q) * B X (p*d*(q+h))) else 0
    let E := fun X : ℝ =>
      (∑ p ∈ P X, ∑ d ∈ Finset.Icc 1 (min ⌊Real.log X⌋₊ (N X / p)),
        let H := N X / (p * d)
        (∑ q ∈ Finset.Icc 1 H, B X (p * d * q)) ^ 2 / (H : ℝ)) / X
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      E X ≤ S X + C * Real.sqrt (R X)) := by
  classical
  intro s B N P R ds H Y K S E
  obtain ⟨C,hC,hshort⟩ := Conjectures.Erdos.SmoothTriplesSmallRowMass
  refine ⟨C + 2 + 4 * Real.log 4, by positivity, ?_⟩
  have hlarge : ∀ᶠ X : ℝ in atTop, 1 ≤ R X :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [hshort,hlarge,eventually_gt_atTop (1:ℝ)] with X hc hr hx
  let L := Real.log X
  let r := Real.sqrt (R X)
  let k := K X
  have xp : 0 < X := by linarith
  have lp : 0 < L := Real.log_pos hx
  have l1 : 1 ≤ L := by
    have h := Real.log_le_sub_one_of_pos lp
    change R X ≤ L - 1 at h
    linarith
  have r1 : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt hr
  have rp : 0 < r := by linarith
  have rs : r^2 = R X := Real.sq_sqrt (by linarith)
  have rk : r ≤ (k:ℝ) := Nat.le_ceil _
  have kr : (k:ℝ) ≤ 2*r := (Nat.ceil_lt_add_one rp.le).le.trans (by linarith)
  have kp : (0:ℝ) < k := rp.trans_le rk
  have hn : (N X : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le xp.le)
  have hp (p) (h : p ∈ P X) : p.Prime ∧ X < (p:ℝ)^2 := by
    simpa using (mem_filter.mp h).2
  have ph : (∑ p ∈ P X, ((N X / p:ℕ):ℝ)) ≤ X := by
    refine (primeQuotientSum _ _ ?_).trans hn
    intro p h
    exact ⟨(hp p h).1, by exact_mod_cast (hn.trans_lt (hp p h).2)⟩
  have pc : ((P X).card:ℝ)*L ≤ 2 * Real.log 4 * X := by
    have hs : P X ⊆ Nat.primesLE ⌊X⌋₊ := by
      intro p h
      exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).2.trans (Nat.sub_le _ _),
        (hp p h).1⟩
    calc
      _ = ∑ _p ∈ P X, L := by simp
      _ ≤ ∑ p ∈ P X, 2 * Real.log p := by
        apply sum_le_sum
        intro p h
        have ht := Real.log_le_log xp (hp p h).2.le
        rw [Real.log_pow] at ht
        simpa [L] using ht
      _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, 2 * Real.log p :=
        sum_le_sum_of_subset_of_nonneg hs fun p h _ => mul_nonneg (by norm_num)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))
      _ ≤ _ := by
        rw [← mul_sum, ← Chebyshev.theta_eq_sum_primesLE, mul_assoc]
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x xp.le) (by norm_num)
  have total : (∑ p ∈ P X, ∑ d ∈ ds X p, (H X p d : ℝ)) ≤ X * (1+R X) := by
    refine le_trans (b := ∑ p ∈ P X, ((N X / p:ℕ):ℝ) * (1+R X)) ?_ ?_
    · apply sum_le_sum
      intro p _
      have hs : (∑ d ∈ ds X p, (d:ℝ)⁻¹) ≤ 1+R X := by
        have ht : ds X p ⊆ Icc 1 ⌊L⌋₊ := Icc_subset_Icc_right (min_le_left _ _)
        refine (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)⁻¹)
          ht (fun _ _ _ => by positivity)).trans ?_
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_floor_le_one_add_log L l1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (N X / p)))
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast (mem_Icc.mp hd).1)).mpr
      unfold H
      rw [← Nat.div_div_eq_div_mul]
      exact_mod_cast Nat.div_mul_le_self (N X / p) d
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ph (by linarith)
  have count : (∑ p ∈ P X, ∑ _d ∈ ds X p, (k:ℝ)) ≤ 4*Real.log 4*X*r := by
    calc
      _ ≤ ∑ _p ∈ P X, L * (k:ℝ) := by
        refine sum_le_sum fun p _ => ?_
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ kp.le
        simp only [ds, Nat.card_Icc, Nat.add_sub_cancel]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le lp.le)
      _ = ((P X).card:ℝ)*L*k := by simp [mul_assoc]
      _ ≤ (2*Real.log 4*X)*(2*r) := mul_le_mul pc kr kp.le (by positivity)
      _ = _ := by ring
  have hb (m : ℕ) : |B X m| ≤ 1 := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    unfold B s
    dsimp only
    rw [abs_mul]
    apply le_trans (b := 1 * 1) _ (by norm_num)
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num) <;> split <;> rw [abs_le] <;> constructor <;> linarith
  let lag := fun p d : ℕ => if 2 ≤ d ∧ Y X < (H X p d : ℝ) then
    (∑ h ∈ Ico 1 k, ((k:ℝ)-h) * ∑ q ∈ Icc 1 (H X p d-h),
       B X (p*d*q) * B X (p*d*(q+h))) else 0
  let fee := fun p d : ℕ => if d=1 ∨ (H X p d:ℝ) ≤ Y X then (H X p d : ℝ) else 0
  let row := fun p d : ℕ => (∑ q ∈ Icc 1 (H X p d), B X (p*d*q))^2 / (H X p d:ℝ)
  have hs : (∑ p ∈ P X, ∑ d ∈ ds X p, fee p d) ≤ C*X*r := hc
  have point (p : ℕ) (h : p ∈ P X) (d : ℕ) (hd : d ∈ ds X p) :
      row p d ≤ 2/(k:ℝ)^2 * lag p d + (H X p d:ℝ)/k + k + fee p d := by
    have hd' := mem_Icc.mp hd
    have hh : 0 < H X p d := by
      unfold H
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_pos (hd'.2.trans (min_le_right _ _)) hd'.1
    have bnd := lagRow (fun i => B X (p*d*i)) (fun _ => hb _) (H X p d) k hh
      (by exact_mod_cast kp)
    unfold lag fee
    split
    · rename_i ha
      rw [if_neg (show ¬ (d=1 ∨ (H X p d:ℝ) ≤ Y X) by exact not_or.mpr ⟨by omega,not_le.mpr ha.2⟩), add_zero]
      exact bnd.2
    · rename_i ha
      have alt : d = 1 ∨ (H X p d:ℝ) ≤ Y X := by
        by_cases h2 : 2 ≤ d
        · exact Or.inr (le_of_not_gt fun he => ha ⟨h2,he⟩)
        · exact Or.inl (by omega)
      rw [if_pos alt]
      exact bnd.1.trans (le_add_of_nonneg_left (by positivity))
  have bound := sum_le_sum (s:=P X) fun p h => sum_le_sum (s:=ds X p) (point p h)
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at bound
  have diag : (∑ p ∈ P X, ∑ d ∈ ds X p, (H X p d:ℝ)) / k ≤ 2*X*r := by
    apply (div_le_iff₀ kp).mpr
    refine total.trans ?_
    rw [show 2*X*r*(k:ℝ) = X*(2*r*k) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) xp.le
  change (∑ p ∈ P X, ∑ d ∈ ds X p, row p d) / X ≤
    2/(X*(k:ℝ)^2) * (∑ p ∈ P X, ∑ d ∈ ds X p, lag p d) + _ * r
  apply (div_le_iff₀ xp).mpr
  apply bound.trans
  apply le_trans (add_le_add (add_le_add (add_le_add le_rfl diag) count) hs)
  apply le_of_eq
  field_simp
  <;> ring
