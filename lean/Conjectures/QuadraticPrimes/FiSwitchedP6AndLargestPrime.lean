import Mathlib

theorem FI224.integral : ∀ W Y b : ℝ, 0 < W → W < Y → Y < b →
    (∫ t in W..Y, (1-t/Y)/(t*(b-t))) =
      1/b*Real.log (Y/W)+(1/b-1/Y)*Real.log ((b-W)/(b-Y)) := by
  intro W Y b hW hWY hYb
  have hY := hW.trans hWY
  have hb := hY.trans hYb
  have hf : IntervalIntegrable (fun t : ℝ => 1/b * (1/t)) MeasureTheory.volume W Y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hWY.le
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun _ ht => (hW.trans_le ht.1).ne'))
  have hg : IntervalIntegrable (fun t : ℝ => (1/b-1/Y) * (1/(b-t)))
      MeasureTheory.volume W Y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hWY.le
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) (fun _ ht => sub_ne_zero.mpr (ht.2.trans_lt hYb).ne'))
  calc
    _ = ∫ t in W..Y, 1/b * (1/t) + (1/b-1/Y) * (1/(b-t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hWY.le] at ht
      have ht0 := hW.trans_le ht.1
      have hbt := sub_pos.mpr (ht.2.trans_lt hYb)
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_one_div_of_pos hW hY,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => 1/t) b,
        integral_one_div_of_pos (sub_pos.mpr hYb) (sub_pos.mpr (hWY.trans hYb))]

theorem FI224.constant : (34367/100000 : ℝ) < 1/2 - 3/8*Real.exp (-7/8) := by
  have h := Real.sum_le_exp_of_nonneg (x := (7/8 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hp := Real.exp_pos (7/8)
  rw [neg_div, Real.exp_neg]
  field_simp
  linarith only [h]

namespace FI224
open Finset Filter Real
noncomputable section
private def pr (n : ℕ) := (range (n+1)).filter Nat.Prime
private def mass (g : ℕ → ℝ) (n : ℕ) := ∑ r ∈ pr n, g r * log r
private lemma addLog {n : ℕ} (hn : 1 ≤ n) : log (↑(n+1 : ℕ) : ℝ) ≤ log n + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  calc
    log (↑(n+1 : ℕ) : ℝ) ≤ log (2 * n) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    _ ≤ _ := by rw [log_mul (by norm_num) hpos.ne']; linarith
private lemma sumStep {u v w t L : ℝ} (hv : 0 < v) (hw : 0 ≤ w)
    (hu : u = v + w) (ht : u ≤ L/2 - t) (hL : 0 < L) :
    1/(1/2-t/L)*w ≤ L * (log u - log v) := by
  have up : 0 < u := by linarith
  have tp : 0 < L/2-t := lt_of_lt_of_le up ht
  have eq : 1/(1/2-t/L) = L / (L/2 - t) := by
    rw [show 1/2-t/L = (L/2-t)/L by field_simp]
    rw [div_div_eq_mul_div, one_mul]
  rw [eq, div_mul_eq_mul_div]
  have hh := log_le_sub_one_of_pos (div_pos hv up)
  rw [log_div hv.ne' up.ne'] at hh
  calc
    L * w / (L/2-t) ≤ L * w / u := div_le_div_of_nonneg_left (by positivity) up ht
    _ = L * (w/u) := mul_div_assoc _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      rw [show w / u = 1 - v/u by field_simp; linarith]
      linarith
private lemma medium (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {C δ a b L : ℝ}
    (hM : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    (hl : 0 < L) (hd : 0 < δ) (hC : C + 1 ≤ δ*L)
    (hb : 0 < 1/2-b-2*δ)
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (ha : (a-δ)*L ≤ mass g n) (hm : log m ≤ b*L) :
    (∑ r ∈ Ioc n m, if r.Prime then
      (1/(1/2-log r/L)+δ)*(g r*log r) else 0) ≤
      (log ((1/2-a+δ)/(1/2-b-2*δ))+δ)*L := by
  let A := (1/2-δ)*L
  have hmd (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) : mass g k ≤ (b+δ)*L := by
    have hlog := log_le_log (show 0 < (k:ℝ) by exact_mod_cast (by omega : 0 < k))
      (show (k:ℝ) ≤ m by exact_mod_cast hk')
    linarith [(abs_le.mp (hM k (by omega))).2]
  have hpos (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) : 0 < A - mass g k := by
    dsimp [A]
    linarith [hmd k hk hk',mul_pos hb hl]
  let f := fun r : ℕ => if r.Prime then (1/(1/2-log r/L)+δ)*(g r*log r) else 0
  have main (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) :
      (∑ r ∈ Ioc n k, f r) ≤ L*(log (A-mass g n)-log (A-mass g k)) +
        δ*(mass g k - mass g n) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ih' := ih (by omega)
      rw [Finset.sum_Ioc_succ_top hk]
      have hstep : f (k+1) ≤ L*(log (A-mass g k)-log (A-mass g (k+1))) +
          δ*(mass g (k+1)-mass g k) := by
        have hinc : mass g (k+1) = mass g k +
            if (k+1).Prime then g (k+1)*log (↑(k+1:ℕ) : ℝ) else 0 := by
          unfold mass pr
          rw [sum_filter, sum_filter, sum_range_succ]
        dsimp only [f]
        split_ifs at hinc ⊢ with hp
        · have hlt : A - mass g k ≤ L/2-log (↑(k+1:ℕ) : ℝ) := by
            dsimp [A]
            linarith [addLog (n := k) (by omega), (abs_le.mp (hM k (by omega))).1]
          have step := sumStep (hpos _ (by omega : n ≤ k+1) hk')
            (mul_nonneg (hg (k+1)) (log_natCast_nonneg (k+1))) (by linarith) hlt hl
          rw [show mass g (k+1)-mass g k = g (k+1)*log (↑(k+1:ℕ) : ℝ) by linarith]
          rw [add_mul]
          exact add_le_add_left step _
        · simp [hinc]
      linarith only [hstep, ih']
  have hp := hpos m hnm le_rfl
  have hp' := hpos n le_rfl hnm
  have hcmp : log (A-mass g n) - log (A-mass g m) ≤
      log ((1/2-a+δ)/(1/2-b-2*δ)) := by
    rw [← log_div hp'.ne' hp.ne']
    apply log_le_log (div_pos hp' hp)
    have hlower : (1/2-b-2*δ)*L ≤ A - mass g m := by
      dsimp [A]; linarith [hmd m hnm le_rfl]
    have hupper : A - mass g n ≤ (1/2-a+δ)*L := by
      dsimp [A]; linarith [mul_pos hd hl]
    calc
      _ ≤ ((1/2-a+δ)*L)/((1/2-b-2*δ)*L) :=
        div_le_div₀ (hp'.le.trans hupper) hupper (mul_pos hb hl) hlower
      _ = _ := mul_div_mul_right _ _ hl.ne'
  have hnon : 0 ≤ mass g n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hg i) (log_natCast_nonneg i)
  have hle : mass g m - mass g n ≤ L := by
    linarith [hmd m hnm le_rfl,mul_pos hb hl,mul_pos hd hl]
  exact (main m hnm le_rfl).trans (by
    rw [add_mul, mul_comm _ L]
    exact add_le_add (mul_le_mul_of_nonneg_left hcmp hl.le)
      (mul_le_mul_of_nonneg_left hle hd.le))
private lemma choice {c : ℝ} (hc : c < 1/2 - 3/8 * exp (-7/8)) :
    ∃ a b δ : ℝ, 0 < a ∧ a < 1/8 ∧ a ≤ b ∧ c ≤ b ∧ b < 1 ∧
      0 < δ ∧ 0 < 1/2-b-2*δ ∧
      a + log ((1/2-a+δ)/(1/2-b-2*δ)) + 9*δ < 1 := by
  let b := max c (1/8)
  have hb : b < 1/2 - 3/8 * exp (-7/8) := by
    have : exp (-7/8) < 1 := exp_lt_one_iff.mpr (by norm_num)
    exact max_lt hc (by linarith)
  have hb2 : 0 < 1/2-b := by linarith [exp_pos (-7/8)]
  have hh : log ((3/8)/(1/2-b)) < 7/8 := by
    rw [log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hb2]
    have eq : exp (7/8) * exp (-7/8) = 1 := by
      rw [← exp_add,show (7:ℝ)/8 + -7/8 = 0 by norm_num, exp_zero]
    linarith [mul_lt_mul_of_pos_left hb (exp_pos (7/8))]
  let f := fun d : ℝ => 1/8-d + log ((1/2-(1/8-d)+d)/(1/2-b-2*d)) + 9*d
  have hf : ContinuousAt f 0 := by
    unfold f
    have h₁ : (1:ℝ)/2-b-2*0 ≠ 0 := by linarith
    have h₂ : ((1:ℝ)/2-(1/8-0)+0)/(1/2-b-2*0) ≠ 0 := div_ne_zero (by norm_num) h₁
    fun_prop (disch := assumption)
  have hf0 : f 0 < 1 := by
    dsimp [f]
    rw [show (1:ℝ)/2-(1/8-0)+0 = 3/8 by norm_num, mul_zero, sub_zero (1/2-b)]
    simpa using (show 1/8 + log ((3/8)/(1/2-b)) < 1 by linarith)
  have he : ∀ᶠ d in nhds (0:ℝ), f d < 1 ∧ d < 1/8 ∧ d < (1/2-b)/2 :=
    (hf.eventually (gt_mem_nhds hf0)).and ((gt_mem_nhds (by norm_num : (0:ℝ)<1/8)).and
      (gt_mem_nhds (half_pos hb2)))
  obtain ⟨d, ⟨hd1,hd2,hd3⟩, hd⟩ := ((he.filter_mono
    (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0)).and
      self_mem_nhdsWithin).exists
  change 0 < d at hd
  exact ⟨1/8-d,b,d,by linarith,by linarith,by linarith [show 1/8 ≤ b from le_max_right _ _],
    le_max_left _ _,by linarith,hd,by linarith,hd1⟩
private lemma floorMass (g : ℕ → ℝ) {C : ℝ}
    (hm : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    {X a : ℝ} (hX : 1 < X) (_ha : 0 < a) (hsize : log 2 ≤ a * log X) :
    2 ≤ ⌊X^a⌋₊ ∧ log (⌊X^a⌋₊ : ℝ) ≤ a*log X ∧
    a*log X - (C+1) ≤ mass g ⌊X^a⌋₊ ∧ mass g ⌊X^a⌋₊ ≤ a*log X+C := by
  have hx := zero_lt_one.trans hX
  have hy := Real.rpow_pos_of_pos hx a
  have he : log (X^a) = a*log X := log_rpow hx _
  have hn : 2 ≤ ⌊X^a⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, ← log_le_log_iff (by norm_num) hy, he]
    exact hsize
  have hlog := log_le_log (show (0:ℝ) < ⌊X^a⌋₊ by exact_mod_cast (by omega : 0 < ⌊X^a⌋₊))
    (Nat.floor_le hy.le)
  have hu := Nat.lt_floor_add_one (X^a)
  have hl := log_le_log hy hu.le
  have hplus := addLog (show 1 ≤ ⌊X^a⌋₊ by omega)
  push_cast at hplus
  obtain ⟨h1,h2⟩ := abs_le.mp (hm _ hn)
  exact ⟨hn,by linarith,by linarith,by linarith⟩
private def hit (S : Finset ℕ) (v : ℕ → ℕ) (r : ℕ) : ℝ :=
  ((S.filter fun p => r ∣ v p).card : ℝ)
private def mid (n m : ℕ) (R : ℝ) := (Ioc n m).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ R
private def total (k : ℕ) := ∑ p ∈ k.primeFactors, log p
private lemma total_le {k : ℕ} (hk : 0 < k) : total k ≤ log k := by
  have hpos : ∀ p ∈ k.primeFactors, (0:ℝ) < p :=
    fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  unfold total
  rw [← Real.log_prod (f := fun p : ℕ => (p:ℝ)) (fun p hp => (hpos p hp).ne')]
  apply Real.log_le_log (Finset.prod_pos hpos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
private lemma incidence (S : Finset ℕ) (v : ℕ → ℕ) (X n m : ℕ) (c : ℝ)
    (_hX : 1 < (X:ℝ)) (hc : 0 < c)
    (hS : ∀ p ∈ S, p ≤ X ∧ 0 < v p ∧ v p ≤ X^2)
    (hm : ⌊(X:ℝ)^c⌋₊ ≤ m) :
    let W := S.filter fun p => ∃ r ∈ (v p).primeFactors, (p:ℝ)^c < (r:ℝ)
    (∑ p ∈ S, total (v p)) ≤
      (∑ r ∈ pr n, hit S v r * log r) + (∑ r ∈ mid n m ((X:ℝ)^c), hit S v r * log r) +
      (W.card:ℝ) * (2 * log X) := by
  classical
  intro W
  let T := pr n ∪ mid n m ((X:ℝ)^c)
  let f := fun p r : ℕ => if r ∣ v p then log r else 0
  have hf (p r : ℕ) : 0 ≤ f p r := by
    dsimp [f]
    split <;> [exact log_natCast_nonneg _; exact le_rfl]
  have bound (p : ℕ) (hp : p ∈ S) : total (v p) ≤
      (∑ r ∈ T, f p r) + if p ∈ W then 2 * log X else 0 := by
    obtain ⟨hpX,hpv,hv⟩ := hS p hp
    split
    · have he := log_le_log (show (0:ℝ) < v p by exact_mod_cast hpv)
        (show (v p:ℝ) ≤ (X:ℝ)^2 by exact_mod_cast hv)
      rw [Real.log_pow] at he
      push_cast at he
      exact (total_le hpv).trans (he.trans (le_add_of_nonneg_left
        (sum_nonneg fun i _ => hf _ _)))
    · rename_i hw
      rw [add_zero]
      have sub : (v p).primeFactors ⊆ T := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        by_cases h : r ≤ n
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hrp⟩)
        have hrX : (r:ℝ) ≤ (X:ℝ)^c := by
          have hle : (r:ℝ) ≤ (p:ℝ)^c := le_of_not_gt fun hlt =>
            hw (mem_filter.mpr ⟨hp,r,hr,hlt⟩)
          exact hle.trans (rpow_le_rpow (by positivity) (by exact_mod_cast hpX) hc.le)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨by omega, (Nat.le_floor hrX).trans hm⟩,hrp,hrX⟩)
      calc
        total (v p) = ∑ r ∈ (v p).primeFactors, f p r :=
          sum_congr rfl fun r hr => (ite_eq_left (Nat.dvd_of_mem_primeFactors hr)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hf p i
  have hdis : Disjoint (pr n) (mid n m ((X:ℝ)^c)) := by
    refine disjoint_left.mpr fun r h1 h2 => ?_
    have := mem_range.mp (mem_filter.mp h1).1
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  have hcard : (∑ p ∈ S, if p ∈ W then 2 * log X else 0) = W.card * (2 * log X) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const,
      nsmul_eq_mul]
  have heq (r : ℕ) : (∑ p ∈ S, f p r) = hit S v r * log r := by
    unfold hit f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_add_distrib, hcard, sum_comm, sum_union hdis]
  simp_rw [heq]
private lemma smallHit (S : Finset ℕ) (v : ℕ → ℕ) (g : ℕ → ℝ)
    {X : ℕ} {a δ : ℝ} (hX : 1 < (X:ℝ)) (ha : a ≤ 1)
    (hM : mass g ⌊(X:ℝ)^a⌋₊ ≤ (a+δ)*log X)
    (he : (∑ r ∈ pr X, if (r:ℝ) ≤ (X:ℝ)^a then
      |hit S v r-g r*S.card| * log r else 0) ≤ δ*S.card*log X) :
    (∑ r ∈ pr ⌊(X:ℝ)^a⌋₊, hit S v r * log r) ≤ (a+2*δ)*S.card*log X := by
  let k := ⌊(X:ℝ)^a⌋₊
  have hpow : (X:ℝ)^a ≤ X := by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le ha
  have hk : k ≤ X := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ (X:ℝ)^a by positivity)).trans hpow
  rw [← sum_filter] at he
  have hsub : pr k ⊆ (pr X).filter fun r => (r:ℝ) ≤ (X:ℝ)^a := by
    intro r hr
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    have hkr := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,
      (show (r:ℝ) ≤ k by exact_mod_cast (by omega : r ≤ k)).trans (Nat.floor_le (by positivity))⟩
  have herr : (∑ r ∈ pr k, |hit S v r - g r*S.card| * log r) ≤ δ*S.card*log X :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      mul_nonneg (abs_nonneg _) (log_natCast_nonneg i)).trans he
  calc
    _ ≤ ∑ r ∈ pr k, (g r*log r*S.card + |hit S v r - g r*S.card| * log r) := by
      apply sum_le_sum
      intro r _
      linarith only [mul_le_mul_of_nonneg_right
        (le_abs_self (hit S v r - g r*S.card)) (log_natCast_nonneg r)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      change mass g k * S.card + _ ≤ _
      change mass g k ≤ _ at hM
      linarith only [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card), herr]
private lemma midHit (S : Finset ℕ) (v : ℕ → ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    {X : ℕ} {C a b c δ : ℝ} (hX : 1 < (X:ℝ)) (hd : 0 < δ)
    (hl : C + 1 ≤ δ*log X) (hb : 0 < 1/2-b-2*δ)
    (hM : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    (hn : 2 ≤ ⌊(X:ℝ)^a⌋₊) (hab : a ≤ b)
    (ha : (a-δ)*log X ≤ mass g ⌊(X:ℝ)^a⌋₊)
    (hs : ∀ r ∈ pr X, (X:ℝ)^a < (r:ℝ) → (r:ℝ) ≤ (X:ℝ)^c →
      hit S v r ≤ (1/(1/2-log r/log X)+δ)*g r*S.card) :
    (∑ r ∈ mid ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊ ((X:ℝ)^c), hit S v r * log r) ≤
      (log ((1/2-a+δ)/(1/2-b-2*δ))+δ)*log X*S.card := by
  let m := ⌊(X:ℝ)^b⌋₊
  let n := ⌊(X:ℝ)^a⌋₊
  have hlog := log_pos hX
  have hnm : n ≤ m := Nat.floor_mono (rpow_le_rpow_of_exponent_le hX.le hab)
  have hm : (m:ℝ) ≤ (X:ℝ)^b := Nat.floor_le (by positivity)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from lt_of_lt_of_le
    (by omega : 0 < n) hnm)
  have hml : log (m:ℝ) ≤ b*log X := (log_le_log hmp hm).trans_eq
    (log_rpow (zero_lt_one.trans hX) _)
  have hmX : m ≤ X := by
    have hu : (X:ℝ)^b ≤ X := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hX.le (show b ≤ 1 by linarith)
    exact_mod_cast hm.trans hu
  have hu := medium g hg hM hlog hd hl hb hn hnm ha hml
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg S.card))
  unfold mid
  rw [sum_filter, sum_mul]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hnr,hrm⟩ := mem_Ioc.mp hr
  have hrh : 0 < (1/2-log r/log X) := by
    have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hi := log_le_log hp (show (r:ℝ) ≤ m by exact_mod_cast hrm)
    exact sub_pos.mpr ((div_lt_iff₀ hlog).mpr
      ((hi.trans hml).trans_lt (mul_lt_mul_of_pos_right (by linarith) hlog)))
  split
  · rename_i h
    rw [ite_eq_left h.1]
    have hpr : r ∈ pr X := mem_filter.mpr ⟨mem_range.mpr (by omega), h.1⟩
    have hlr : (X:ℝ)^a < (r:ℝ) := lt_of_not_ge fun he => (Nat.not_le_of_gt hnr) (Nat.le_floor he)
    exact (mul_le_mul_of_nonneg_right (hs r hpr hlr h.2) (log_natCast_nonneg r)).trans_eq (by ring)
  · split
    · have := hg r
      have := log_natCast_nonneg r
      positivity
    · simp
set_option maxHeartbeats 700000 in
private lemma transfer (v : ℕ → ℕ) (S : ℕ → Finset ℕ) (A : ℕ)
    (hS : ∀ X, ∀ p ∈ S X, p ≤ X ∧ 0 < v p ∧ v p ≤ X+A)
    (g : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hcc : c < 1/2 - 3/8*exp (-7/8))
    (hg : ∀ r, 0 ≤ g r)
    (hm : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |mass g N - log N| ≤ C)
    (hd : ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, 0 < ((S X).card:ℝ) ∧
      (∑ p ∈ S X, (log (v p) - total (v p))) ≤ C*(S X).card)
    (hh : ∀ a ε : ℝ, 0 < a → a < 1/8 → 0 < ε → ∀ᶠ X : ℕ in atTop,
      (1-ε)*(S X).card*log X ≤ (∑ p ∈ S X, log (v p)) ∧
      (∑ r ∈ pr X, if (r:ℝ) ≤ (X:ℝ)^a then
        |hit (S X) v r - g r*(S X).card| * log r else 0) ≤ ε*(S X).card*log X ∧
      ∀ r ∈ pr X, (X:ℝ)^a < (r:ℝ) → (r:ℝ) ≤ (X:ℝ)^c →
        hit (S X) v r ≤ (1/(1/2-log r/log X)+ε)*g r*(S X).card) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*(S X).card ≤ (((S X).filter fun p => ∃ r ∈ (v p).primeFactors,
       (p:ℝ)^c < (r:ℝ)).card : ℝ) := by
  obtain ⟨a,b,δ,ha,ha',hab,hcb,hb,hδ,hb',hgap⟩ := choice hcc
  obtain ⟨C,hM⟩ := hm
  obtain ⟨D,hD⟩ := hd
  have hlim : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hD, hh a δ ha ha' hδ, eventually_ge_atTop A,
    eventually_ge_atTop 2, hlim.eventually (eventually_ge_atTop ((C+1)/δ)),
    hlim.eventually (eventually_ge_atTop (D/δ)),
    hlim.eventually (eventually_ge_atTop (log 2/a))] with X hDX h Xbig Xtwo hC hD' hsize
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hl := Real.log_pos hx
  have hC' : C + 1 ≤ δ * log X := (div_le_iff₀' hδ).mp hC
  have hd' : D ≤ δ * log X := (div_le_iff₀' hδ).mp hD'
  obtain ⟨hn,_,hml,hmu⟩ := floorMass g hM hx ha ((div_le_iff₀' ha).mp hsize)
  obtain ⟨hp,herr⟩ := hDX
  obtain ⟨hlo,hsmall,hmid⟩ := h
  have hi := smallHit (S X) v g (δ := δ) (a := a) hx (by linarith) (by linarith) hsmall
  have hj := midHit (S X) v g hg hx hδ hC' hb' hM hn hab (by linarith) hmid
  have hk := incidence (S X) v X ⌊(X:ℝ)^a⌋₊ ⌊(X:ℝ)^b⌋₊ c hx hc
    (fun p hp' => by
      obtain ⟨hle,hpos,hupper⟩ := hS X p hp'
      exact ⟨hle,hpos,hupper.trans (by nlinarith)⟩)
    (Nat.floor_mono (rpow_le_rpow_of_exponent_le hx.le hcb))
  dsimp only at hk
  rw [sum_sub_distrib] at herr
  have h1 := mul_lt_mul_of_pos_right hgap (mul_pos hp hl)
  have h2 := mul_le_mul_of_nonneg_right hd' hp.le
  apply le_of_mul_le_mul_right _ hl
  linarith only [hlo,herr,hi,hj,hk,h1,h2,mul_pos hδ (mul_pos hp hl)]
set_option maxHeartbeats 700000 in
theorem largest : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
(let S := fun (a : ℤ) (X : ℕ) => (FI X).filter (fun p : ℕ => 0 < (p : ℤ)+a)
 let n := fun (a : ℤ) (p : ℕ) => ((p : ℤ)+a).toNat
 let hits := fun a X (d : ℕ) => (((S a X).filter (fun p => d ∣ n a p)).card : ℝ)
 let L := fun X : ℕ => Real.log X
 let c0 := 1/2 - 3/8*Real.exp (-7/8)
 let primes := fun X : ℕ => (Finset.range (X+1)).filter Nat.Prime
 34367/100000 < c0 ∧
 ∀ (a : ℤ) (g : ℕ → ℝ) (c : ℝ), a ≠ 0 → 0 < c → c < c0 →
   let U := fun X => ((S a X).card : ℝ)
   let F := fun m : ℕ => ∑ r ∈ m.primeFactors, L r
   (∀ r, 0 ≤ g r) →
   (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |(∑ r ∈ primes N, g r*L r)-L N| ≤ C) →
   (∃ C : ℝ, ∀ᶠ X : ℕ in Filter.atTop, 0 < U X ∧
     (∑ p ∈ S a X, (L (n a p) - F (n a p))) ≤ C*U X) →
   (∀ η ε : ℝ, 0 < η → η < 1/8 → 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
     (1-ε)*U X*L X ≤ (∑ p ∈ S a X, L (n a p)) ∧
     (∑ r ∈ primes X, if (r : ℝ) ≤ (X : ℝ)^η then
        |hits a X r - g r*U X| * L r else 0) ≤ ε*U X*L X ∧
     ∀ r ∈ primes X, (X : ℝ)^η < (r : ℝ) → (r : ℝ) ≤ (X : ℝ)^c →
        hits a X r ≤ (1/(1/2-L r/L X)+ε)*g r*U X) →
   ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in Filter.atTop,
     d*U X ≤ (((S a X).filter (fun p => ∃ r ∈ (n a p).primeFactors,
       (p : ℝ)^c < (r : ℝ))).card : ℝ))) := by
  intro FI S n hits L c0 primes
  refine ⟨FI224.constant, ?_⟩
  intro a g c _ hc hcc U F hg
  have hS : ∀ X, ∀ p ∈ S a X, p ≤ X ∧ 0 < n a p ∧ n a p ≤ X+a.natAbs := by
    intro X p hp
    have hdata : p < X+1 ∧ 0 < (p:ℤ)+a := by
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      obtain ⟨hf,hz⟩ := mem_filter.mp hp
      exact ⟨mem_range.mp (mem_filter.mp hf).1, hz⟩
    dsimp only [n]
    omega
  have res := transfer (n a) (S a) a.natAbs hS g c hc hcc hg
  dsimp only [U,F,hits,primes,L]
  unfold mass pr hit total at res
  convert! res

end
end FI224

namespace FI224
open Filter
private def pRough (X Z : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ q ∈ n.primeFactors, X^Z ≤ (q : ℝ)
private noncomputable def pCost (X Z Y : ℝ) (n : ℕ) : ℝ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ q ∈ n.primeFactors, if X^Z ≤ (q : ℝ) ∧ (q : ℝ) < X^Y then
    1-Real.log q/(Y*Real.log X) else 0
private lemma pCost_nonneg {X Y : ℝ} (hX : 1 < X) (hY : 0 < Y) (Z : ℝ) (n : ℕ) :
    0 ≤ pCost X Z Y n := by
  unfold pCost
  apply Finset.sum_nonneg
  intro q hq
  split_ifs with h
  · have hpos : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    have hb := Real.log_le_log hpos h.2.le
    rw [Real.log_rpow (by linarith : 0 < X)] at hb
    exact sub_nonneg.mpr ((div_le_one (mul_pos hY (Real.log_pos hX))).mpr hb)
  · exact le_rfl
private lemma pCost_lower {X Z Y : ℝ} {n : ℕ}
    (hX : 1 < X) (hY : 0 < Y) (hs : Squarefree n) (hr : pRough X Z n) :
    (ArithmeticFunction.cardFactors n : ℝ) - Real.log n / (Y*Real.log X) ≤
      pCost X Z Y n := by
  have card : ArithmeticFunction.cardFactors n = n.primeFactors.card :=
    ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs).symm.trans
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors
  have logs : (∑ q ∈ n.primeFactors, Real.log (q : ℝ)) = Real.log n := by
    have prod : (∏ q ∈ n.primeFactors, (q : ℝ)) = n := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    rw [← Real.log_prod (s := n.primeFactors) (f := fun q => (q : ℝ)) (fun q hq => (Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors hq).ne_zero : (q : ℝ) ≠ 0)), prod]
  calc
    _ = ∑ q ∈ n.primeFactors, (1 - Real.log q / (Y*Real.log X)) := by
      rw [card, Finset.sum_sub_distrib, ← Finset.sum_div, logs]
      simp
    _ ≤ _ := by
      unfold pCost
      apply Finset.sum_le_sum
      intro q hq
      split_ifs with h
      · exact le_rfl
      · have hge : X^Y ≤ (q : ℝ) := le_of_not_gt (fun hlt => h ⟨hr.2 q hq,hlt⟩)
        have hx : 0 < X := by linarith
        have hl := Real.log_le_log (Real.rpow_pos_of_pos hx Y) hge
        rw [Real.log_rpow hx] at hl
        exact sub_nonpos.mpr ((one_le_div (mul_pos hY (Real.log_pos hX))).mpr hl)
theorem penalty : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let rough := fun (X Z : ℝ) (n : ℕ) => 1 ≤ n ∧ ∀ q ∈ n.primeFactors, X^Z ≤ (q : ℝ)
let pen := fun (X W Y : ℝ) (n : ℕ) =>
  ∑ q ∈ n.primeFactors, if X^W ≤ (q : ℝ) ∧ (q : ℝ) < X^Y then
    1-Real.log q/(Y*Real.log X) else 0
(∀ (n r : ℕ) (X Z Y l : ℝ), 2 ≤ X → (n : ℝ) ≤ X → 0 < Z → Z < Y → Y < 1 →
  1 ≤ r → 0 < l → l < r+1-1/Y → Squarefree n → rough X Z n →
  0 < 1 - pen X Z Y n/l → ArithmeticFunction.cardFactors n ≤ r)
    ) := by
  exact fun n r X Z Y l hx hnx hz hzy _ _ hl hlr hs hr hpos => by
    have hx1 : 1 < X := by linarith
    have hy : 0 < Y := hz.trans hzy
    have hh := pCost_lower (Z := Z) hx1 hy hs hr
    have hu : pCost X Z Y n < l :=
      (div_lt_one hl).mp (sub_pos.mp hpos)
    have he : Real.log n / (Y * Real.log X) ≤ 1 / Y := by
      rw [div_le_div_iff₀ (mul_pos hy (Real.log_pos hx1)) hy, one_mul, mul_comm Y]
      have hnp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
      exact mul_le_mul_of_nonneg_right (Real.log_le_log hnp hnx) hy.le
    by_contra! hn
    have hcast : (r : ℝ) + 1 ≤ ArithmeticFunction.cardFactors n := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith only [hcast, he, hh, hu, hlr]
private lemma pCost_total {s : Finset ℕ} {X D Z : ℝ}
    (hx : 1 < X) (hd : D ≤ X) (hlog : 10000 * Real.log 2 ≤ Real.log X)
    (hsize : ∀ n ∈ s, (n : ℝ) ≤ X+D) (hr : ∀ n ∈ s, pRough X Z n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let B := s.filter fun n => Squarefree n ∧ 6 < ArithmeticFunction.cardFactors n
    36663/10000 * (B.card : ℝ) ≤ ∑ n ∈ s, pCost X Z (3/10) n := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let B := s.filter fun n => Squarefree n ∧ 6 < ArithmeticFunction.cardFactors n
  calc
    _ = ∑ _n ∈ B, (36663/10000 : ℝ) := by simp [mul_comm, B]
    _ ≤ ∑ n ∈ B, pCost X Z (3/10) n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hns,hs,hc⟩ := Finset.mem_filter.mp hn
      have h7 : (7 : ℝ) ≤ ArithmeticFunction.cardFactors n := by exact_mod_cast Nat.succ_le_of_lt hc
      have hL : Real.log n / (3/10*Real.log X) ≤ 10001/3000 := by
        have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
        have hll := Real.log_le_log hnp (show (n : ℝ) ≤ 2*X by linarith [hsize n hns])
        rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at hll
        apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3/10) (Real.log_pos hx))).mpr
        linarith only [hll,hlog]
      have hb := pCost_lower hx (by norm_num : (0 : ℝ) < 3/10) hs (hr n hns)
      linarith only [h7, hL, hb]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => pCost_nonneg hx (by norm_num) Z n)
private lemma pMass {j m T I K tot ns bad good cost : ℝ}
    (hm : 0 < m) (hj : 1965/1000 ≤ j)
    (hnum : 1/(3/10) + (T+7*I/K)/j < 63848/10000)
    (ha : (16*j-1/10000)*m ≤ tot) (hb : ns ≤ 1/10000*m)
    (hc : 36663/10000*bad ≤ cost)
    (hd : cost ≤ (16*T+1/10000)*m + (16*7*I/K+1/10000)*m)
    (he : tot ≤ good + (ns + bad)) : 527/100*m ≤ good := by
  have hjp : 0 < j := by linarith
  have hf : T+7*I/K < (63848/10000 - 1/(3/10))*j :=
    (div_lt_iff₀ hjp).mp (by linarith only [hnum])
  rw [show 16 * 7 * I / K = 16 * (7 * I / K) by ring] at hd
  linarith only [hm, mul_lt_mul_of_pos_right hf hm, mul_le_mul_of_nonneg_right hj hm.le,
    ha,hb,hc,hd,he]
set_option maxHeartbeats 700000 in
theorem sift : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let rough := fun (X Z : ℝ) (n : ℕ) => 1 ≤ n ∧ ∀ q ∈ n.primeFactors, X^Z ≤ (q : ℝ)
let pen := fun (X W Y : ℝ) (n : ℕ) =>
  ∑ q ∈ n.primeFactors, if X^W ≤ (q : ℝ) ∧ (q : ℝ) < X^Y then
    1-Real.log q/(Y*Real.log X) else 0
(let Z : ℝ := 1/56
 let W : ℝ := 102/1000
 let Y : ℝ := 3/10
 let b := 1/2-2*Z
 let I := (∫ t in W..Y, (1-t/Y)/(t*(b-t)))
 ∀ (A : ℕ → Finset ℕ) (M : ℕ → ℝ) (D j K T : ℝ),
   0 ≤ D → 1965/1000 ≤ j → 0 < K → 0 ≤ T →
   1/Y + (T+7*I/K)/j < 63848/10000 →
   (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
     let S := (A X).filter (rough X Z)
     0 < M X ∧ (∀ n ∈ S, (n : ℝ) ≤ X+D) ∧
     (16*j-ε)*M X ≤ (S.card : ℝ) ∧
     (∑ n ∈ S, (pen X Z Y n - pen X W Y n)) ≤ (16*T+ε)*M X ∧
     (∑ n ∈ S, pen X W Y n) ≤ (16*7*I/K+ε)*M X ∧
     ((S.filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ ε*M X) →
   ∀ᶠ X : ℕ in Filter.atTop, 527/100*M X ≤
     (((A X).filter (fun n => rough X Z n ∧ Squarefree n ∧ ArithmeticFunction.cardFactors n ≤ 6)).card : ℝ))
    ) := by
  exact fun A M D j K T _ hj _ _ hnum hdata => by
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let Z : ℝ := 1/56
    let W : ℝ := 102/1000
    let Y : ℝ := 3/10
    have hlim := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (10000 * Real.log 2)
    filter_upwards [hdata (1/10000) (by norm_num), hlim,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop D,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (1 : ℝ))] with X h hlog hD hx
    obtain ⟨hm, hsize, ha, hfirst, hsecond, hb⟩ := h
    let s := (A X).filter (pRough X Z)
    let good := (A X).filter fun n =>
      pRough X Z n ∧ Squarefree n ∧ ArithmeticFunction.cardFactors n ≤ 6
    let ns := s.filter fun n => ¬ Squarefree n
    let bad := s.filter fun n => Squarefree n ∧ 6 < ArithmeticFunction.cardFactors n
    have he : (s.card : ℝ) ≤ good.card + ((ns.card : ℝ) + bad.card) := by
      have hu : s ⊆ good ∪ (ns ∪ bad) := by
        intro n hn
        obtain ⟨hna, hr⟩ := Finset.mem_filter.mp hn
        by_cases hs : Squarefree n
        · by_cases h6 : ArithmeticFunction.cardFactors n ≤ 6
          · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hna,hr,hs,h6⟩))
          · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
              (.inr (Finset.mem_filter.mpr ⟨hn,hs,lt_of_not_ge h6⟩))))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
            (.inl (Finset.mem_filter.mpr ⟨hn,hs⟩))))
      have he' := (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (le_refl good.card) (Finset.card_union_le ns bad)))
      exact_mod_cast he'
    have hc : 36663/10000 * (bad.card : ℝ) ≤ ∑ n ∈ s, pCost X Z Y n :=
      pCost_total (s := s) (Z := Z) hx hD hlog hsize (fun _ hn => (Finset.mem_filter.mp hn).2)
    refine pMass hm hj hnum ha hb hc ?_ he
    have hp := add_le_add hfirst hsecond
    rw [Finset.sum_sub_distrib, sub_add_cancel] at hp
    exact hp
end FI224

/- Apache-2.0, see LICENSE in this repository.
   The inversion, explicit formula and absolute bound below are adapted from
   OpenAI, openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6.
   https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
   Source snapshot by @subfish-zhou, TwinPrimes/WindowContaminationSquareRoot.lean
   at bda6b09d2. Selected statements only, namespace isolated, with a new
   conversion to the truncated quadratic form and prime weights below. -/
namespace FI224Sel
-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergOptimal
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace Problem337.SelbergOptimal
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]
theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0
theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0
theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _
theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl
theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl
theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt
theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]
def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0
theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring
end Problem337.SelbergOptimal
end
end OAI
-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergWeightBound
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset
namespace Problem337.SelbergOptimal
theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)
theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree
theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]
theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h
theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity
theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd
theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd
end Problem337.SelbergOptimal
end
end OAI
open OAI.Problem337.SelbergOptimal Finset
theorem quad (s : BoundingSieve) {U : ℕ} (hU : 1 ≤ U) :
    (∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ U),
      ∑ e ∈ s.prodPrimes.divisors.filter (fun e => e ≤ U),
        optimalWeight s U d * optimalWeight s U e * s.nu (Nat.lcm d e)) =
        1 / normalizer s U := by
  rw [← mainSum_optimalWeight s hU, s.mainSum_lambdaSquared_eq_sum_sum_mul, sum_filter]
  refine sum_congr rfl ?_
  intro d hd
  by_cases hud : d ≤ U
  · rw [ite_eq_left hud, sum_filter]
    refine sum_congr rfl ?_
    intro e he
    by_cases hue : e ≤ U
    · have hne : s.nu (Nat.gcd d e) ≠ 0 :=
        s.nu_ne_zero ((Nat.gcd_dvd_left d e).trans (Nat.dvd_of_mem_divisors hd))
      rw [ite_eq_left hue, s.nu_mult.map_lcm hne]
      ring
    · rw [ite_eq_right hue, optimalWeight_eq_zero_of_lt s (lt_of_not_ge hue)]
      ring
  · rw [ite_eq_right hud]
    simp [optimalWeight_eq_zero_of_lt s (lt_of_not_ge hud)]
theorem complement (s : BoundingSieve) (U : ℕ) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    complementNormalizer s U d =
      ∑ e ∈ s.prodPrimes.divisors.filter (fun e => e ≤ U),
        if e ≤ U / d ∧ Nat.Coprime e d then s.selbergTerms e else 0 := by
  rw [complementNormalizer, ← sum_filter, ← sum_filter]
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨he, heU⟩
    have hq := Nat.dvd_of_mem_divisors he
    exact ⟨⟨Nat.mem_divisors.mpr ⟨hq.trans (Nat.div_dvd_of_dvd hd), s.prodPrimes_ne_zero⟩,
      heU.trans (Nat.div_le_self U d)⟩, heU,
      (coprime_complement s hd).symm.coprime_dvd_left hq⟩
  · rintro ⟨⟨he, _⟩, heU, hcop⟩
    have hpos := Nat.pos_of_ne_zero s.prodPrimes_ne_zero
    have hq := Nat.div_pos (Nat.le_of_dvd hpos hd)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
    exact ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
      (hcop.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_divisors he)), hq.ne'⟩, heU⟩
end FI224Sel
section
open FI224Sel.OAI.Problem337.SelbergOptimal Finset
open scoped ArithmeticFunction.Moebius
set_option maxHeartbeats 600000 in
private theorem FI224.selberg_nat : (∀ (U : ℕ) (S : Finset ℕ) (h : ℕ → ℝ), 1 ≤ U →
  (∀ p ∈ S, Nat.Prime p ∧ 0 < h p ∧ h p < 1) →
  let D := (Nat.divisors (∏ p ∈ S, p)).filter (fun d => d ≤ U)
  let H := fun d : ℕ => ∏ p ∈ d.primeFactors, h p
  let w := fun d : ℕ => ∏ p ∈ d.primeFactors, h p/(1-h p)
  let G := ∑ d ∈ D, w d
  let l := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) /
    ((∏ p ∈ d.primeFactors, (1-h p))*G) *
      ∑ e ∈ D, if e ≤ U/d ∧ Nat.Coprime e d then w e else 0
  l 1 = 1 ∧ (∀ d ∈ D, |l d| ≤ 1) ∧
    (∑ d ∈ D, ∑ e ∈ D, l d*l e*H (Nat.lcm d e)) = 1/G) := by
  intro U S h hU hs D H w G l
  let P := ∏ p ∈ S, p
  have hP : P.primeFactors = S := Nat.primeFactors_prod (fun p hp => (hs p hp).1)
  have hsq : Squarefree P := by
    have h0 := P.squarefree_prod_primeFactors
    rw [hP] at h0
    exact h0
  have hmem (p : ℕ) (hp : Nat.Prime p) (hpP : p ∣ P) : p ∈ S := by
    rw [← hP]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hsq.ne_zero⟩
  have hprime (p : ℕ) (hp : Nat.Prime p) :
      ArithmeticFunction.prodPrimeFactors h p = h p := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
  let s : BoundingSieve := {
    support := ∅
    prodPrimes := P
    prodPrimes_squarefree := hsq
    weights := fun _ => 0
    weights_nonneg := fun _ => le_rfl
    totalMass := 0
    nu := ArithmeticFunction.prodPrimeFactors h
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors h
    nu_pos_of_prime := by
      intro p hp hpP
      rw [hprime p hp]
      exact (hs p (hmem p hp hpP)).2.1
    nu_lt_one_of_prime := by
      intro p hp hpP
      rw [hprime p hp]
      exact (hs p (hmem p hp hpP)).2.2 }
  have hH (d : ℕ) (hd : d ≠ 0) : s.nu d = H d :=
    ArithmeticFunction.prodPrimeFactors_apply hd
  have hterm (d : ℕ) : s.selbergTerms d =
      s.nu d * (∏ p ∈ d.primeFactors, (1 - h p))⁻¹ := by
    rw [BoundingSieve.selbergTerms_apply, ← prod_inv_distrib]
    congr 1
    refine prod_congr rfl ?_
    intro p hp
    have heq : s.nu p = h p := hprime p (Nat.prime_of_mem_primeFactors hp)
    rw [heq]
  have hw (d : ℕ) (hd : d ∈ D) : s.selbergTerms d = w d := by
    have hne := (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne'
    rw [hterm, hH d hne]
    dsimp only [H, w]
    rw [prod_div_distrib, div_eq_mul_inv]
  have hG : normalizer s U = G := by
    rw [normalizer, ← sum_filter]
    exact sum_congr rfl hw
  have hl (d : ℕ) (hd : d ∣ s.prodPrimes) : l d = optimalWeight s U d := by
    have hcomp : complementNormalizer s U d =
        ∑ e ∈ D, if e ≤ U / d ∧ Nat.Coprime e d then w e else 0 := by
      rw [FI224Sel.complement s U hd]
      refine sum_congr rfl ?_
      intro e he
      rw [hw e he]
    have hc : (μ d : ℝ) * s.selbergTerms d / s.nu d =
        (μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - h p))⁻¹ := by
      rw [hterm, div_eq_iff (s.nu_ne_zero hd)]
      ring
    rw [optimalWeight_formula s U d hd, hc, hG, hcomp]
    dsimp only [l]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨(hl 1 (one_dvd _)).trans (optimalWeight_one s hU), ?_, ?_⟩
  · intro d hd
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have he : optimalWeight s U d =
        (μ d : ℝ) * (s.selbergTerms d / s.nu d) / normalizer s U *
          complementNormalizer s U d := by
      rw [optimalWeight_formula s U d hdP]
      ring
    rw [hl d hdP, he]
    exact abs_normalized_complement_le_one s hU hdP
  · rw [← hG, ← FI224Sel.quad s hU]
    refine sum_congr rfl ?_
    intro d hd
    refine sum_congr rfl ?_
    intro e he
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have heP : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    have hde : Nat.lcm d e ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
      (Nat.lcm_dvd_iff.mpr ⟨hdP, heP⟩)
    rw [hl d hdP, hl e heP, hH _ hde]
end
set_option maxHeartbeats 600000 in
theorem FI224.selberg : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ (U : ℕ) (S : Finset ℕ) (h : ℕ → ℝ), 1 ≤ U →
  (∀ p ∈ S, Nat.Prime p ∧ 0 < h p ∧ h p < 1) →
  let D := (Nat.divisors (∏ p ∈ S, p)).filter (fun d => d ≤ U)
  let H := fun d : ℕ => ∏ p ∈ d.primeFactors, h p
  let w := fun d : ℕ => ∏ p ∈ d.primeFactors, h p/(1-h p)
  let G := ∑ d ∈ D, w d
  let l := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) /
    ((∏ p ∈ d.primeFactors, (1-h p))*G) *
      ∑ e ∈ D, if e ≤ U/d ∧ Nat.Coprime e d then w e else 0
  l 1 = 1 ∧ (∀ d ∈ D, |l d| ≤ 1) ∧
    (∑ d ∈ D, ∑ e ∈ D, l d*l e*H (Nat.lcm d e)) = 1/G)) := by
  exact fun U S h hU hs => by
    have base := FI224.selberg_nat U S h hU hs
    dsimp only at base ⊢
    convert! base

theorem Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
let rough := fun (X Z : ℝ) (n : ℕ) => 1 ≤ n ∧ ∀ q ∈ n.primeFactors, X^Z ≤ (q : ℝ)
let pen := fun (X W Y : ℝ) (n : ℕ) =>
  ∑ q ∈ n.primeFactors, if X^W ≤ (q : ℝ) ∧ (q : ℝ) < X^Y then
    1-Real.log q/(Y*Real.log X) else 0
(∀ (n r : ℕ) (X Z Y l : ℝ), 2 ≤ X → (n : ℝ) ≤ X → 0 < Z → Z < Y → Y < 1 →
  1 ≤ r → 0 < l → l < r+1-1/Y → Squarefree n → rough X Z n →
  0 < 1 - pen X Z Y n/l → ArithmeticFunction.cardFactors n ≤ r) ∧
(∀ (U : ℕ) (S : Finset ℕ) (h : ℕ → ℝ), 1 ≤ U →
  (∀ p ∈ S, Nat.Prime p ∧ 0 < h p ∧ h p < 1) →
  let D := (Nat.divisors (∏ p ∈ S, p)).filter (fun d => d ≤ U)
  let H := fun d : ℕ => ∏ p ∈ d.primeFactors, h p
  let w := fun d : ℕ => ∏ p ∈ d.primeFactors, h p/(1-h p)
  let G := ∑ d ∈ D, w d
  let l := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) /
    ((∏ p ∈ d.primeFactors, (1-h p))*G) *
      ∑ e ∈ D, if e ≤ U/d ∧ Nat.Coprime e d then w e else 0
  l 1 = 1 ∧ (∀ d ∈ D, |l d| ≤ 1) ∧
    (∑ d ∈ D, ∑ e ∈ D, l d*l e*H (Nat.lcm d e)) = 1/G) ∧
(∀ W Y b : ℝ, 0 < W → W < Y → Y < b →
  (∫ t in W..Y, (1-t/Y)/(t*(b-t))) =
    1/b*Real.log (Y/W)+(1/b-1/Y)*Real.log ((b-W)/(b-Y))) ∧
(let Z : ℝ := 1/56
 let W : ℝ := 102/1000
 let Y : ℝ := 3/10
 let b := 1/2-2*Z
 let I := (∫ t in W..Y, (1-t/Y)/(t*(b-t)))
 ∀ (A : ℕ → Finset ℕ) (M : ℕ → ℝ) (D j K T : ℝ),
   0 ≤ D → 1965/1000 ≤ j → 0 < K → 0 ≤ T →
   1/Y + (T+7*I/K)/j < 63848/10000 →
   (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
     let S := (A X).filter (rough X Z)
     0 < M X ∧ (∀ n ∈ S, (n : ℝ) ≤ X+D) ∧
     (16*j-ε)*M X ≤ (S.card : ℝ) ∧
     (∑ n ∈ S, (pen X Z Y n - pen X W Y n)) ≤ (16*T+ε)*M X ∧
     (∑ n ∈ S, pen X W Y n) ≤ (16*7*I/K+ε)*M X ∧
     ((S.filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ ε*M X) →
   ∀ᶠ X : ℕ in Filter.atTop, 527/100*M X ≤
     (((A X).filter (fun n => rough X Z n ∧ Squarefree n ∧ ArithmeticFunction.cardFactors n ≤ 6)).card : ℝ)) ∧
(let S := fun (a : ℤ) (X : ℕ) => (FI X).filter (fun p : ℕ => 0 < (p : ℤ)+a)
 let n := fun (a : ℤ) (p : ℕ) => ((p : ℤ)+a).toNat
 let hits := fun a X (d : ℕ) => (((S a X).filter (fun p => d ∣ n a p)).card : ℝ)
 let L := fun X : ℕ => Real.log X
 let c0 := 1/2 - 3/8*Real.exp (-7/8)
 let primes := fun X : ℕ => (Finset.range (X+1)).filter Nat.Prime
 34367/100000 < c0 ∧
 ∀ (a : ℤ) (g : ℕ → ℝ) (c : ℝ), a ≠ 0 → 0 < c → c < c0 →
   let U := fun X => ((S a X).card : ℝ)
   let F := fun m : ℕ => ∑ r ∈ m.primeFactors, L r
   (∀ r, 0 ≤ g r) →
   (∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → |(∑ r ∈ primes N, g r*L r)-L N| ≤ C) →
   (∃ C : ℝ, ∀ᶠ X : ℕ in Filter.atTop, 0 < U X ∧
     (∑ p ∈ S a X, (L (n a p) - F (n a p))) ≤ C*U X) →
   (∀ η ε : ℝ, 0 < η → η < 1/8 → 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
     (1-ε)*U X*L X ≤ (∑ p ∈ S a X, L (n a p)) ∧
     (∑ r ∈ primes X, if (r : ℝ) ≤ (X : ℝ)^η then
        |hits a X r - g r*U X| * L r else 0) ≤ ε*U X*L X ∧
     ∀ r ∈ primes X, (X : ℝ)^η < (r : ℝ) → (r : ℝ) ≤ (X : ℝ)^c →
        hits a X r ≤ (1/(1/2-L r/L X)+ε)*g r*U X) →
   ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in Filter.atTop,
     d*U X ≤ (((S a X).filter (fun p => ∃ r ∈ (n a p).primeFactors,
       (p : ℝ)^c < (r : ℝ))).card : ℝ))) := by
  classical
  exact ⟨FI224.penalty, FI224.selberg, FI224.integral, FI224.sift, FI224.largest⟩
