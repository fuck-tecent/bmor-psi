import Mathlib

/- Derived from FixedDiameterClusterPowerExceptions.Harmonic in the same project. -/

/-!
Uniform harmonic weights for a variable modulus.

For a finite set of primes, compare the finite sum over smooth numbers
with the corresponding Euler product. A second comparison, weighted by
the logarithm of the remaining length, controls the product from above.
Both comparisons follow by separating multiples of one prime.
-/

namespace FixedCluster

open Finset
noncomputable section

def A (W z : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 z).filter (fun n => Squarefree n ∧ n.Coprime W), 1 / (n.totient : ℝ)

namespace Harmonic

private def smooth (s : Finset ℕ) (x : ℕ) :=
  (Icc 1 x).filter (fun n => n.primeFactors ⊆ s)

private def H (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ smooth s x, 1 / (n : ℝ)

private def B (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (p : ℝ) / (p - 1 : ℝ)

private def L (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s, Real.log (p : ℝ) / (p - 1 : ℝ)

private def R (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ smooth s x, (Real.log (x : ℝ) - Real.log n) / n

private theorem mem_smooth {n x : ℕ} {s : Finset ℕ} :
    n ∈ smooth s x ↔ (1 ≤ n ∧ n ≤ x) ∧ n.primeFactors ⊆ s := by
  simp only [smooth, mem_filter, mem_Icc]

private theorem prime_real {p : ℕ} (hp : p.Prime) : 1 < (p : ℝ) := by
  exact_mod_cast hp.one_lt

private theorem ratio_eq {n : ℕ} (hn : 0 < n) :
    B n.primeFactors = (n : ℝ) / n.totient := by
  have ht := Nat.totient_pos.mpr hn
  have hprod : 0 < ∏ p ∈ n.primeFactors, (p - 1 : ℝ) :=
    prod_pos fun _ hp => sub_pos.mpr (prime_real (Nat.prime_of_mem_primeFactors hp))
  have hcast : ∏ p ∈ n.primeFactors, (p - 1 : ℝ) =
      ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun _ hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [B, prod_div_distrib, div_eq_div_iff (by positivity) (by positivity),
    hcast, ← Nat.cast_prod, mul_comm]
  exact_mod_cast Nat.totient_mul_prod_primeFactors n

private theorem smooth_empty {x : ℕ} (hx : 1 ≤ x) : smooth ∅ x = {1} := by
  ext n
  rw [mem_smooth, mem_singleton]
  constructor
  · rintro ⟨⟨hn, _⟩, h⟩
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    exact notMem_empty p (h (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
  · rintro rfl
    exact ⟨⟨le_rfl,hx⟩,by simp⟩

private theorem smooth_sum {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hs : p ∉ s)
    (f : ℕ → ℝ) (x : ℕ) :
    ∑ n ∈ smooth (insert p s) x, f n =
      ∑ n ∈ smooth s x, f n + ∑ n ∈ smooth (insert p s) (x / p), f (n * p) := by
  let U := smooth (insert p s) (x / p)
  have eq : smooth (insert p s) x = smooth s x ∪ U.image (· * p) := by
    ext n
    rw [mem_union, mem_image]
    constructor
    · intro h
      obtain ⟨⟨hn, hl⟩,h'⟩ := mem_smooth.mp h
      by_cases hd : p ∣ n
      · right
        refine ⟨n / p, mem_smooth.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos,
          Nat.div_le_div_right hl⟩, ?_⟩, Nat.div_mul_cancel hd⟩
        exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)).trans h'
      · left
        refine mem_smooth.mpr ⟨⟨hn,hl⟩, fun q hq => ?_⟩
        rcases mem_insert.mp (h' hq) with rfl | hq'
        · exact (hd (Nat.mem_primeFactors.mp hq).2.1).elim
        · exact hq'
    · rintro (h | ⟨m,hm,rfl⟩)
      · exact mem_smooth.mpr ⟨(mem_smooth.mp h).1,
          (mem_smooth.mp h).2.trans (subset_insert _ _)⟩
      · obtain ⟨⟨hm,hl⟩,hu⟩ := mem_smooth.mp hm
        refine mem_smooth.mpr ⟨⟨Nat.mul_pos hm hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp hl⟩,?_⟩
        rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors]
        exact union_subset hu (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hd : Disjoint (smooth s x) (U.image (· * p)) := by
    rw [disjoint_left]
    intro n hn h
    obtain ⟨m,_,rfl⟩ := mem_image.mp h
    have hpos := (mem_smooth.mp hn).1.1
    exact hs ((mem_smooth.mp hn).2 (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _, by omega⟩))
  rw [eq, sum_union hd, sum_image]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h

private theorem smooth_subset (s : Finset ℕ) (x p : ℕ) :
    smooth s (x / p) ⊆ smooth s x := by
  intro n hn
  obtain ⟨⟨hm, hl⟩,hu⟩ := mem_smooth.mp hn
  exact mem_smooth.mpr ⟨⟨hm,hl.trans (Nat.div_le_self x p)⟩,hu⟩

private theorem H_le {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {x : ℕ} (hx : 1 ≤ x) :
    H s x ≤ B s := by
  induction s using Finset.induction_on with
  | empty => simp [H, B, smooth_empty hx]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have hp' := prime_real hp
    have ih' := ih (fun i hi => hs i (mem_insert_of_mem hi))
    have lower : H (insert p s) (x / p) ≤ H (insert p s) x :=
      sum_le_sum_of_subset_of_nonneg (smooth_subset _ _ _) (fun _ _ _ => by positivity)
    have eq : H (insert p s) x = H s x + H (insert p s) (x / p) / p := by
      rw [H,smooth_sum hp hn,H,H,sum_div]
      congr 1
      apply sum_congr rfl
      intro n _
      rw [Nat.cast_mul, div_mul_eq_div_div]
    have h : H (insert p s) x ≤ B s + H (insert p s) x / p :=
      eq.le.trans (add_le_add ih' (by gcongr))
    rw [show B (insert p s) = (p : ℝ) / (p - 1 : ℝ) * B s by rw [B, prod_insert hn, B]]
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    field_simp at h ⊢
    linarith

private theorem R_step {s : Finset ℕ} {p x : ℕ} (hp : p.Prime) (hn : p ∉ s) (hx : 1 ≤ x) :
    R s x + (R (insert p s) x - Real.log p * H (insert p s) x) / p ≤
      R (insert p s) x := by
  conv_rhs => rw [R, smooth_sum hp hn]
  refine add_le_add le_rfl ?_
  let f := fun n : ℕ => (Real.log (x : ℝ) - Real.log ((n * p : ℕ) : ℝ)) / (↑(n*p) : ℝ)
  calc
    _ = ∑ n ∈ smooth (insert p s) x, f n := by
      rw [R,H,mul_sum,← sum_sub_distrib,sum_div]
      apply sum_congr rfl
      intro n hn'
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_smooth.mp hn').1.1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      dsimp [f]
      rw [Nat.cast_mul,Real.log_mul hn0.ne' hp0.ne']
      ring
    _ ≤ ∑ n ∈ smooth (insert p s) (x/p), f n := by
      apply sum_le_sum_of_subset_of_nonpos (smooth_subset _ _ _)
      intro n h h'
      have hlt : x < n*p := by
        by_contra! he
        exact h' (mem_smooth.mpr ⟨⟨(mem_smooth.mp h).1.1,(Nat.le_div_iff_mul_le hp.pos).mpr he⟩,
          (mem_smooth.mp h).2⟩)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hlt.le))) (Nat.cast_nonneg _)

private theorem R_lower {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {x : ℕ} (hx : 1 ≤ x) :
    B s * (Real.log x - L s) ≤ R s x := by
  induction s using Finset.induction_on with
  | empty => simp [R, B, L, smooth_empty hx]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := prime_real hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    have hI := ih (fun i hi => hs i (mem_insert_of_mem hi))
    have h := R_step hp hn hx
    have sub := mul_le_mul_of_nonneg_left (H_le hs hx) (Real.log_natCast_nonneg p)
    have hpB : B (insert p s) * ((p : ℝ) - 1) = p * B s := by
      simp only [B,prod_insert hn]
      field_simp
    have hpL : L (insert p s) = Real.log p / (p - 1 : ℝ) + L s := by
      simp only [L,sum_insert hn]
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ = (p : ℝ) * (B s * (Real.log x - L s)) - Real.log p * B (insert p s) := by
        rw [hpL]
        have key := congrArg (fun t => t * (Real.log x - L s)) hpB
        rw [show Real.log x - (Real.log p / (p - 1 : ℝ) + L s) =
          (Real.log x - L s) - Real.log p / (p - 1 : ℝ) by ring, mul_sub (B (insert p s)), sub_mul]
        rw [mul_assoc _ (Real.log p / (p - 1 : ℝ)), div_mul_cancel₀ _ hpos.ne']
        linarith only [key]
      _ ≤ _ := by
        field_simp at h
        linarith only [h,sub,mul_le_mul_of_nonneg_left hI hp0.le]

private theorem H_all {s : Finset ℕ} {x : ℕ} : H s x ≤ (harmonic x : ℝ) := by
  simp only [H, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private theorem R_all {s : Finset ℕ} {x : ℕ} :
    R s x ≤ Real.log x * (1 + Real.log x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((H_all (s := s)).trans (harmonic_le_one_add_log x))
    (Real.log_natCast_nonneg x))
  rw [R,H,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.log_natCast_nonneg _)) (by positivity)

private theorem prime_log {p z : ℕ} (hp : p.Prime) (hpz : p ≤ z) :
    (z : ℝ) * (Real.log p / (p - 1 : ℝ)) ≤
      4 * ∑ n ∈ Icc 1 z, if p ∈ n.primeFactors then Real.log p else 0 := by
  have logp := Real.log_natCast_nonneg p
  have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr (prime_real hp)
  have he : (z : ℝ) ≤ 4 * (z / p : ℕ) * ((p : ℝ) - 1) := by
    have h1 : z ≤ 2 * p * (z / p) := by
      refine (Nat.lt_mul_div_succ z hp.pos).le.trans ?_
      rw [show 2*p*(z/p) = p*(2*(z/p)) by ring]
      exact Nat.mul_le_mul_left p (by have := Nat.div_pos hpz hp.pos; omega)
    have h2 : 2 * (p : ℝ) ≤ 4 * (p - 1 : ℝ) := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith
    have h3 : (z : ℝ) ≤ 2 * (p : ℝ) * (z / p : ℕ) := by exact_mod_cast h1
    linarith only [h3, mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (z / p))]
  calc
    _ ≤ 4 * ((z / p : ℕ) * Real.log p) := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      linarith only [mul_le_mul_of_nonneg_right he logp]
    _ = 4 * ∑ _n ∈ Icc 1 (z / p), Real.log p := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      apply sum_le_sum_of_injOn (· * p)
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h
      · intro n hn
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
        have h := mem_Icc.mp hm
        exact mem_Icc.mpr ⟨Nat.mul_pos h.1 hp.pos, (Nat.le_div_iff_mul_le hp.pos).mp h.2⟩
      · intro n hn
        have hpos' := Nat.mul_pos (mem_Icc.mp hn).1 hp.pos
        rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,hpos'.ne'⟩)]
      · intro n _ _
        split
        · exact logp
        · exact le_rfl

private theorem L_le {z : ℕ} (hz : 1 ≤ z) : L z.primesLE ≤ 4 * Real.log z := by
  have h : ∀ n ∈ Icc 1 z, (∑ p ∈ z.primesLE, if p ∈ n.primeFactors then Real.log p else 0) ≤
      Real.log z := by
    intro n hn
    obtain ⟨hn1,hnz⟩ := mem_Icc.mp hn
    have eq : z.primesLE.filter (· ∈ n.primeFactors) = n.primeFactors := by
      ext p
      rw [mem_filter, and_iff_right_iff_imp]
      intro hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn1 (Nat.mem_primeFactors.mp hp).2.1).trans hnz,
        Nat.prime_of_mem_primeFactors hp⟩
    have hp : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) :=
      Finset.prod_pos (fun _ h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos)
    rw [← sum_filter,eq,← Real.log_prod (fun p h => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)]
    apply Real.log_le_log hp
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn1 (Nat.prod_primeFactors_dvd n)).trans hnz
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z by exact_mod_cast hz)
  rw [L, mul_sum]
  calc
    _ ≤ ∑ p ∈ z.primesLE, 4 * ∑ n ∈ Icc 1 z,
        if p ∈ n.primeFactors then Real.log p else 0 :=
      sum_le_sum fun p hp => prime_log (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1
    _ = 4 * ∑ n ∈ Icc 1 z, ∑ p ∈ z.primesLE,
        if p ∈ n.primeFactors then Real.log p else 0 := by rw [← mul_sum,sum_comm]
    _ ≤ 4 * ∑ _n ∈ Icc 1 z, Real.log z :=
      mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num)
    _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; ring

private theorem B_le {z : ℕ} (hz : 2 ≤ z) : B z.primesLE ≤ 20 * Real.log z := by
  have hl : 1 / 2 ≤ Real.log z := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hz))
    linarith only [Real.log_two_gt_d9]
  have hlog : Real.log ((z^8 : ℕ) : ℝ) = 8 * Real.log z := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num
  have hpos : 0 ≤ B z.primesLE := by
    exact prod_nonneg (fun p hp => div_nonneg (by positivity)
      (sub_pos.mpr (prime_real (Nat.mem_primesLE.mp hp).2)).le)
  have h := (R_lower (s := z.primesLE) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
    (show 1 ≤ z ^ 8 by exact Nat.one_le_pow 8 _ (by omega))).trans R_all
  rw [hlog] at h
  apply le_of_mul_le_mul_right _ (show 0 < Real.log z by linarith)
  linarith only [h, mul_le_mul_of_nonneg_left (L_le (z := z) (by omega)) hpos,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ Real.log z by linarith)]

private def core (W n : ℕ) : ℕ := ∏ p ∈ n.primeFactors \ W.primeFactors, p

private theorem core_pf (W n : ℕ) :
    (core W n).primeFactors = n.primeFactors \ W.primeFactors :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1

private theorem core_dvd (W n : ℕ) : core W n ∣ n := by
  unfold core
  exact (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd _)

private theorem core_good {W n x : ℕ} (hW : 0 < W) (hn : n ∈ Icc 1 x) :
    core W n ∈ (Icc 1 x).filter (fun d => Squarefree d ∧ d.Coprime W) := by
  have hn1 := (mem_Icc.mp hn).1
  have hc : 0 < core W n := Nat.pos_of_dvd_of_pos (core_dvd W n) hn1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hc, (Nat.le_of_dvd hn1 (core_dvd W n)).trans
    (mem_Icc.mp hn).2⟩, ?_, ?_⟩
  · have h := Nat.squarefree_prod_primeFactors (core W n)
    rw [core_pf] at h
    exact h
  · rw [← Nat.disjoint_primeFactors hc.ne' hW.ne',core_pf]
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2

private theorem core_fiber {W z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∈ (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime W)) :
    (∑ n ∈ Icc 1 z with core W n = d, 1 / (n : ℝ)) ≤ B W.primeFactors * (1 / d.totient) := by
  let s := W.primeFactors ∪ d.primeFactors
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have he : ∀ n ∈ (Icc 1 z).filter (fun n => core W n = d), d ∣ n := by
    intro n hn
    rw [← (mem_filter.mp hn).2]
    exact core_dvd _ _
  calc
    _ ≤ ∑ m ∈ smooth s z, 1 / (m * d : ℝ) := by
      apply sum_le_sum_of_injOn (· / d)
      · intro n hn n' hn' eq
        simpa only [Nat.div_mul_cancel (he n hn), Nat.div_mul_cancel (he n' hn')] using
          congrArg (· * d) eq
      · intro n hn
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
        have hpos := (mem_Icc.mp (mem_filter.mp hm).1).1
        have hdm := he m hm
        refine mem_smooth.mpr ⟨⟨Nat.div_pos (Nat.le_of_dvd hpos hdm) hd1,
          (Nat.div_le_self m d).trans (mem_Icc.mp (mem_filter.mp hm).1).2⟩,?_⟩
        refine (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdm) (by omega)).trans ?_
        dsimp [s]
        rw [← (mem_filter.mp hm).2, core_pf]
        intro p hp
        by_cases h : p ∈ W.primeFactors
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
      · intro n hn
        rw [← Nat.cast_mul, Nat.div_mul_cancel (he n hn)]
      · intro n _ _
        positivity
    _ = H s z / d := by simp only [H,sum_div,div_mul_eq_div_div]
    _ ≤ B s / d := by
      refine div_le_div_of_nonneg_right (H_le ?_ hz) (by positivity)
      intro p hp
      rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    _ = _ := by
      have hdis := (mem_filter.mp hd).2.2.symm.disjoint_primeFactors
      rw [show B s = B W.primeFactors * B d.primeFactors by
        exact prod_union hdis, ratio_eq hd1]
      have ht := Nat.totient_pos.mpr hd1
      field_simp

private theorem A_prod {W z : ℕ} :
    A W z ≤ B (z.primesLE \ W.primeFactors) := by
  let s := z.primesLE \ W.primeFactors
  have hP : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have eq : B s = ∑ t ∈ s.powerset, ∏ p ∈ t, 1 / (p - 1 : ℝ) := by
    rw [B, ← prod_one_add]
    apply prod_congr rfl
    intro p hp
    have hh := sub_pos.mpr (prime_real (hP p hp))
    field_simp
    ring
  rw [eq]
  unfold A
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro n hn m hm e
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2.1, e,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1]
  · intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have h := (mem_filter.mp hn)
    refine mem_powerset.mpr fun p hp => mem_sdiff.mpr ⟨?_,?_⟩
    · have hle := Nat.le_of_dvd (mem_Icc.mp h.1).1 (Nat.mem_primeFactors.mp hp).2.1
      exact Nat.mem_primesLE.mpr ⟨hle.trans (mem_Icc.mp h.1).2,Nat.prime_of_mem_primeFactors hp⟩
    · exact disjoint_left.mp h.2.2.disjoint_primeFactors hp
  · intro n hn
    have h := mem_filter.mp hn
    have hn0 := (mem_Icc.mp h.1).1
    rw [prod_div_distrib,prod_const_one,Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree h.2.1,Nat.div_self hn0,one_mul,Nat.cast_prod]
    have hh : ∀ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) = p - 1 := by
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [prod_congr rfl hh]
  · intro t ht _
    refine prod_nonneg fun p hp => div_nonneg zero_le_one ?_
    exact (sub_pos.mpr (prime_real (hP p (mem_powerset.mp ht hp)))).le

end Harmonic
open Harmonic

theorem A_lower {W z : ℕ} (hW : 0 < W) (hz : 1 ≤ z) :
    Real.log (z : ℝ) * (W.totient : ℝ) / W ≤ A W z := by
  have ht := Nat.totient_pos.mpr hW
  have tpos : 0 < (W.totient : ℝ) := by positivity
  have wpos : 0 < (W : ℝ) := by positivity
  have h : Real.log z ≤ B W.primeFactors * A W z := by
    calc
      _ ≤ (harmonic z : ℝ) := by
        simpa using log_le_harmonic_floor (z : ℝ) (Nat.cast_nonneg _)
      _ = ∑ n ∈ Icc 1 z, 1 / (n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ = _ := (sum_fiberwise_of_maps_to (g := core W) (fun _ hn => core_good hW hn)
        (fun n => 1 / (n : ℝ))).symm
      _ ≤ _ := by
        rw [A,mul_sum]
        exact sum_le_sum fun d hd => core_fiber hz hd
  rw [ratio_eq hW] at h
  field_simp at h ⊢
  linarith

theorem A_upper_explicit {W z : ℕ} (hW : 0 < W) (hz : 2 ≤ z)
    (hw : ∀ p ∈ W.primeFactors, p ≤ z) :
    A W z ≤ 20 * (Real.log (z : ℝ) * (W.totient : ℝ) / W) := by
  have sub : W.primeFactors ⊆ z.primesLE :=
    fun _ hp => Nat.mem_primesLE.mpr ⟨hw _ hp,Nat.prime_of_mem_primeFactors hp⟩
  have hd : Disjoint (z.primesLE \ W.primeFactors) W.primeFactors :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have he : B (z.primesLE \ W.primeFactors) * B W.primeFactors = B z.primesLE := by
    rw [B,B,B,← prod_union hd,sdiff_union_of_subset sub]
  refine A_prod.trans ?_
  have h := he.le.trans (B_le hz)
  rw [ratio_eq hW] at h
  have ht := Nat.totient_pos.mpr hW
  have tpos : 0 < (W.totient : ℝ) := by positivity
  have wpos : 0 < (W : ℝ) := by positivity
  field_simp at h ⊢
  linarith

theorem A_upper : ∃ C : ℝ, 0 < C ∧ ∀ {W z : ℕ}, 0 < W → 2 ≤ z →
    (∀ p ∈ W.primeFactors, p ≤ z) →
    A W z ≤ C * (Real.log (z : ℝ) * (W.totient : ℝ) / W) :=
  ⟨20, by norm_num, fun hW hz hw => A_upper_explicit hW hz hw⟩

end
end FixedCluster
