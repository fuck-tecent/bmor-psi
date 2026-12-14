import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Defs
import Conjectures.Goldbach.Ogp14SecondUnion13.Part7Shifts

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter SieveBalance
open scoped Classical Topology
noncomputable section
namespace SecondUnion.Geometry
namespace Auxiliary

def P : Fin 0 → E.Point := Fin.elim0
def δ (A : Finset ℕ) := Cutoff.dens (W := W) P A ∅
def event (A : Finset ℕ) := Cutoff.event (W := W) P A ∅
def count (X : ℕ) (A : Finset ℕ) : ℝ := ((primes X).filter (event A)).card

lemma bounds (A : Finset ℕ) (pa : Cutoff.primes A) : δ A ∈ Set.Icc (0 : ℝ) 1 := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨_,_,h⟩ := Artin.field_estimates (W := W) P 1 one_pos
  obtain ⟨v,hv,_⟩ := h A pa
  have t := v.coefficient _ hv
  unfold δ Cutoff.dens
  rw [t.limUnder_eq]
  exact isClosed_Icc.mem_of_tendsto t (Eventually.of_forall (FiniteLevel.ratio_mem _))

-- The rank zero case of the estimate uses just the division fields.
open IdealCount in
lemma uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, Cutoff.primes A → (Cutoff.modN A:ℝ) ≤ (X:ℝ)^((1:ℝ)/12) →
        |count X A - δ A * li X| ≤ C * (X:ℝ)^((2:ℝ)/3) := by
  let : (Artin.Rational W).IsElliptic := elliptic
  have de : (0:ℝ) < 1/24 := by norm_num
  obtain ⟨C,hc,uni⟩ := count_degree_one Conjectures.Erdos.Ea14DegreeOneCount _ de
  obtain ⟨K,hk,repr⟩ := Artin.field_estimates (W := W) P _ de
  refine ⟨(C+1)*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually uni] with X hx hu
  intro A pa small
  obtain ⟨v,hv,costEq⟩ := repr A pa
  have eq : δ A = v.mean := (v.coefficient _ hv).limUnder_eq
  rw [eq]
  have c1 : 1 ≤ C + 1 := by linarith
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have x0 : 0 < (X:ℝ) := by positivity
  have lt : (X:ℝ)^((1:ℝ)/12) ≤ (X:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le x (show (1:ℝ)/12 ≤ 1 by norm_num)
  have c := costEq X x (small.trans (by linarith))
  have b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le c1 (Real.one_le_rpow x de.le))
    (Real.one_le_rpow x (show (0:ℝ) ≤ 1/2 by norm_num))
  have h := v.count _ hv (X := X) b (fun F =>
    (hu F).trans (by
      have hw : 0 ≤ wt F := zero_le_one.trans (w1 F)
      gcongr
      linarith only [hc]))
  rw [bit_count, Nat.floor_natCast] at h
  refine h.trans ((mul_le_mul_of_nonneg_left c (zero_le_one.trans b)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
    (by positivity : 0 ≤ K * (X:ℝ)^((1:ℝ)/24))) (zero_le_one.trans b)).trans_eq ?_
  rw [show (2:ℝ)/3 = 1/24 + 1/2 + 1/24 + 1/12 by norm_num,
    Real.rpow_add x0, Real.rpow_add x0, Real.rpow_add x0]
  ring

def Y (X : ℕ) := (X:ℝ)^((1:ℝ)/24)
def Q (X : ℕ) := Nat.primesLE ⌊Y X⌋₊ \ Nat.primesLE ⌊(log X)^10⌋₊

lemma memQ {X q : ℕ} (h : q ∈ Q X) :
    q.Prime ∧ (log X)^10 < q ∧ (q:ℝ) ≤ Y X := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨h,hq⟩ := Nat.mem_primesLE.mp h
  refine ⟨hq, ?_, (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold Y; positivity))⟩
  by_contra! he
  exact h' (Nat.mem_primesLE.mpr ⟨Nat.le_floor he,hq⟩)

lemma cardQ (X : ℕ) : ((Q X).card:ℝ) ≤ Y X := by
  have sub : Q X ⊆ Icc 1 ⌊Y X⌋₊ :=
    fun q h => mem_Icc.mpr ⟨(memQ h).1.one_le, Nat.le_floor (memQ h).2.2⟩
  have h := card_le_card sub
  simp [Nat.card_Icc] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold Y; positivity))

lemma excludes : ∀ᶠ X : ℕ in atTop, ∀ p ∈ primes X, many X p →
    event ∅ p ∧ ∀ q ∈ Q X, ¬ event {q} p := by
  have tg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have sm : ∀ᶠ X : ℕ in atTop, Y X ≤ (X:ℝ)^((1:ℝ)/4) / (log X)^2 := by
    have t := (tendsto_exp_mul_div_rpow_atTop 2 (5/24) (by norm_num)).comp tg
    filter_upwards [t.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with X hx hX
    have x : 1 < (X:ℝ) := by exact_mod_cast hX
    have h0 : 0 < (X:ℝ) := by positivity
    simp only [Function.comp_apply] at hx
    rw [mul_comm _ (log _), ← Real.rpow_def_of_pos h0] at hx
    norm_num at hx
    rw [show (1:ℝ)/4 = 1/24 + 5/24 by norm_num, rpow_add h0, mul_div_assoc]
    exact le_mul_of_one_le_right (by unfold Y; positivity) hx
  filter_upwards [sm,tg.eventually (eventually_ge_atTop 2), eventually_gt_atTop 1] with X hs hl hx
  rintro p hp ⟨prime,hd,hc⟩
  let : Fact p.Prime := ⟨prime⟩
  have hpass : FiniteLevel.pass (W := W) P 0 p :=
    ⟨prime,hd,Fin.elim0,(fun i => Fin.elim0 i),fun l hl h => (hl.one_lt.not_ge (by omega)).elim⟩
  refine ⟨⟨hpass,by simp⟩, ?_⟩
  intro q hq he
  obtain ⟨primeq, lower, upper⟩ := memQ hq
  have hqz : q ≤ cutoff X := Nat.le_floor (upper.trans hs)
  let : Finite (Pt p) := ptFinite p
  have hdvd : q ∣ Nat.card (Pt p) := by
    let v : Fin 0 → Pt p := fun i => FiniteLevel.canonical (W := W) p (P i)
    have hn : ¬ FiniteLevel.onto v q :=
      fun h => he.2.1 q (mem_singleton_self _) ⟨prime,h⟩
    have h := (Cutoff.obstructed v primeq).mp hn
    have er : (SieveIndex.comb v).range = ⊥ := by
      rw [AddMonoidHom.range_eq_bot_iff]
      ext a
      simp [SieveIndex.comb]
    simpa [er] using h
  let N := Nat.card (Pt p)
  obtain ⟨S,hS,cS⟩ := exists_subset_card_eq (show 4 ≤ (large (Pt p) (cutoff X)).card by omega)
  have hn : q ∉ S := fun h => (mem_filter.mp (hS h)).2.not_ge hqz
  have sub : insert q S ⊆ N.primeFactors := by
    intro s ht
    rcases mem_insert.mp ht with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨primeq,hdvd,Nat.card_pos.ne'⟩
    · exact (mem_filter.mp (hS h)).1
  have ub := Nat.le_of_dvd (show 0 < N from Nat.card_pos) (Cutoff.factors_dvd sub)
  rw [Cutoff.modN, prod_insert hn] at ub
  have htop : q * ∏ s ∈ S, s ≤ 3*X :=
    ub.trans ((Tail.points_card W p).trans (Nat.mul_le_mul_left _ (mem_Icc.mp (mem_filter.mp hp).1).2))
  let z := (X:ℝ)^((1:ℝ)/4) / (log X)^2
  have hz : z^4 ≤ ∏ s ∈ S, (s:ℝ) := by
    rw [← cS, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => by unfold z; positivity)
    intro s h
    exact (Nat.lt_floor_add_one z).le.trans (by exact_mod_cast (mem_filter.mp (hS h)).2)
  have hX0 : 0 < (X:ℝ) := by positivity
  have hu : (q:ℝ) * ∏ s ∈ S, (s:ℝ) ≤ 3*X := by rw [← Nat.cast_prod]; exact_mod_cast htop
  have hlow := (mul_le_mul lower.le hz (by positivity) (by positivity)).trans hu
  change 2 ≤ log X at hl
  have hlog : 0 < log X := by linarith
  have eq : (log X)^10 * z^4 = (log X)^2 * X := by
    unfold z
    rw [div_pow, ← rpow_mul_natCast hX0.le, show (1:ℝ)/4 * (↑(4:ℕ):ℝ) = 1 by norm_num,rpow_one]
    field_simp
  rw [eq] at hlow
  exact (not_lt_of_ge hlow) (mul_lt_mul_of_pos_right (by nlinarith : 3 < (log X)^2) hX0)


-- Expand the square of the number of auxiliary divisors. The diagonal
-- contributes a single copy of the first moment.
def hit (s p : ℕ) : ℝ := if event {s} p then 1 else 0

lemma hit_count (s X : ℕ) : (∑ p ∈ primes X, hit s p) = count X {s} := by
  rw [count, ← sum_boole]
  rfl

lemma hit_pair (s t X : ℕ) :
    (∑ p ∈ primes X, hit s p * hit t p) = count X {s,t} := by
  rw [count, ← sum_boole]
  apply sum_congr rfl
  intro p _
  have he : event {s,t} p ↔ event {s} p ∧ event {t} p := by
    simp [event, Cutoff.event]
    tauto
  simp only [hit, he]
  split_ifs <;> norm_num <;> tauto

lemma moment (X : ℕ) (S : Finset ℕ)
    (hex : ∀ p ∈ primes X, many X p → event ∅ p ∧ ∀ s ∈ S, ¬event {s} p)
    (m : ℝ) :
    (((primes X).filter (many X)).card:ℝ) * m^2 ≤
      (∑ s ∈ S, ∑ t ∈ S, count X {s,t}) -
      2*m*(∑ s ∈ S, count X {s}) + count X ∅ * m^2 := by
  let f (p) := ∑ s ∈ S, hit s p
  have a : (∑ p ∈ primes X, f p) = ∑ s ∈ S, count X {s} := by
    simp only [f, ← hit_count]
    rw [sum_comm]
  have b : (∑ p ∈ primes X, f p ^ 2) = ∑ s ∈ S, ∑ t ∈ S, count X {s,t} := by
    simp only [f,sq,sum_mul,mul_sum,← hit_pair]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    simp [mul_comm]
  rw [← a, ← b, count, ← sum_boole, ← sum_boole,
    mul_sum, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hm : many X p
  · obtain ⟨h,h'⟩ := hex p hp hm
    have hz : f p = 0 := sum_eq_zero fun s hs => ite_eq_right (h' s hs)
    simp [hm,h,hz]
  by_cases he : event ∅ p
  · simp only [hm,he,ite_true,ite_false]
    nlinarith [sq_nonneg (f p - m)]
  · have hz : f p = 0 := by
      apply sum_eq_zero
      intro s _
      exact ite_eq_right fun h => he ⟨h.1,by simp⟩
    simp [hm,he,hz]

lemma pair_upper (X : ℕ) (S : Finset ℕ) (c L E : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (ha : ∀ s ∈ S, 0 ≤ δ {s})
    (hp : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → δ {s,t} ≤ (1+c) * δ {s} * δ {t})
    (h : ∀ s ∈ S, ∀ t ∈ S, count X {s,t} ≤ δ {s,t} * L + E) :
    (∑ s ∈ S, ∑ t ∈ S, count X {s,t}) ≤
      (1+c) * (∑ s ∈ S, δ {s})^2 * L + (∑ s ∈ S, δ {s}) * L + (S.card:ℝ)^2 * E := by
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((1+c)*δ {s}*δ {t}*L + (if s = t then δ {s}*L else 0) + E) := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => (h s hs t ht).trans ?_
      by_cases he : s = t
      · subst t
        simp only [insert_eq_of_mem (mem_singleton_self s), ite_true]
        have := ha s hs
        exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _
      simp only [he,ite_false,add_zero]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hp s hs t ht he) hL) _
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
      rw [sum_congr (s₂ := S) (g := fun s => δ {s} * L) rfl (fun s hs => ite_eq_left hs), ← sum_mul]
      ring

def mean (S : Finset ℕ) := ∑ s ∈ S, δ {s}

lemma single_bounds {X s : ℕ} (hs : s ∈ Q X) : δ {s} ∈ Set.Icc (0 : ℝ) 1 :=
  bounds _ (by simpa [Cutoff.primes] using (memQ hs).1)

lemma variance {X : ℕ} {S : Finset ℕ} (hs : S ⊆ Q X)
    (hex : ∀ p ∈ primes X, many X p → event ∅ p ∧ ∀ s ∈ Q X, ¬event {s} p)
    (hx : 4 ≤ (X:ℝ)) {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hp : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → δ {s,t} ≤ (1+c) * δ {s} * δ {t})
    (hu : ∀ A : Finset ℕ, Cutoff.primes A → (Cutoff.modN A:ℝ) ≤ (X:ℝ)^((1:ℝ)/12) →
        |count X A - δ A * li X| ≤ ε) :
    (((primes X).filter (many X)).card:ℝ) * mean S ^2 ≤
      (c * mean S ^ 2 + mean S) * li X + 4 * Y X ^2 * ε := by
  have hL := (li_bounds hx).1
  have hl := log_pos (show 1 < (X:ℝ) by linarith)
  have hL0 : 0 ≤ li X := le_trans (by positivity) hL
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hy : 1 ≤ Y X := one_le_rpow hx' (by norm_num)
  have hy2 : Y X ^ 2 = (X:ℝ)^((1:ℝ)/12) := by
    rw [Y, ← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hy' : Y X ≤ (X:ℝ)^((1:ℝ)/12) := hy2 ▸ (by nlinarith)
  have hS : (S.card:ℝ) ≤ Y X := (Nat.cast_le.mpr (card_le_card hs)).trans (cardQ X)
  have hmu : mean S ≤ Y X := by
    refine (sum_le_card_nsmul _ _ (1:ℝ) fun s h => (single_bounds (hs h)).2).trans ?_
    simpa using hS
  have hmu0 : 0 ≤ mean S := sum_nonneg fun s h => (single_bounds (hs h)).1
  have he : count X ∅ ≤ li X + ε := by
    have pe : Cutoff.primes ∅ := by simp [Cutoff.primes]
    have h := abs_le.mp (hu ∅ pe (by simpa [Cutoff.modN] using hy.trans hy'))
    linarith only [h.2, mul_le_mul_of_nonneg_right (bounds ∅ pe).2 hL0]
  have h1 : mean S * li X - Y X * ε ≤ ∑ s ∈ S, count X {s} := by
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hS hε) _) ?_
    unfold mean
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    apply sum_le_sum
    intro s h
    have a := memQ (hs h)
    have b := abs_le.mp (hu {s} (by simpa [Cutoff.primes] using a.1)
      (by simpa [Cutoff.modN] using a.2.2.trans hy'))
    linarith only [b.1]
  have h2 := pair_upper X S c (li X) ε hc hL0
    (fun _ h => (single_bounds (hs h)).1) hp (by
      intro s h t h'
      have a := memQ (hs h)
      have b := memQ (hs h')
      have p : Cutoff.primes {s,t} := by simp [Cutoff.primes,a.1,b.1]
      have u : (Cutoff.modN {s,t}:ℝ) ≤ (X:ℝ)^((1:ℝ)/12) := by
        by_cases he : s = t
        · subst t
          simpa [Cutoff.modN] using a.2.2.trans hy'
        rw [Cutoff.modN,prod_insert (by simpa),prod_singleton,Nat.cast_mul,← hy2,sq]
        exact mul_le_mul a.2.2 b.2.2 (by positivity) (by linarith)
      linarith only [(abs_le.mp (hu _ p u)).2])
  have h3 := moment X S (fun p h h' => ⟨(hex p h h').1,fun _ h => (hex p ‹_› h').2 _ (hs h)⟩) (mean S)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * mean S)
  have hm := mul_le_mul_of_nonneg_right he (sq_nonneg (mean S))
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 2) hε
  have hu' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hmu0 hmu 2) hε
  have hv := mul_le_mul_of_nonneg_right hmu (by positivity : 0 ≤ Y X * ε)
  unfold mean at *
  linarith only [h2,h3,h4,hm,ht,hu',hv]

lemma scales (C : ℝ) (hc : 0 < C) : ∀ᶠ X : ℕ in atTop,
    (4 * Y X ^ 2 * (C * (X:ℝ)^((2:ℝ)/3))) * (log X / X) ≤ 1 := by
  have ht := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (4*C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with X h hx
  have h0 : 0 < (X:ℝ) := by positivity
  refine le_trans (le_of_eq ?_) (le_of_lt h)
  change _ = 4 * C * (log X / (X:ℝ)^((1:ℝ)/4))
  have e : Y X ^ 2 * (X:ℝ)^((2:ℝ)/3) * (X:ℝ)^((1:ℝ)/4) = X := by
    rw [Y, ← rpow_mul_natCast h0.le, ← rpow_add h0, ← rpow_add h0]
    norm_num
  field_simp
  linarith only [congrArg (fun y => y * log X) e]

-- The elementary split at the square root follows the Part4Count proof.
lemma li_upper {x : ℝ} (hx : 4 ≤ x) : li x ≤ (2 / log 2 + 2) * (x / log x) := by
  have hx0 : 0 < x := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl := log_pos (show 1 < x by linarith)
  have ha : 2 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hb : √x ≤ x := (sqrt_le_left hx0.le).mpr (by nlinarith)
  have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.div (continuousOn_log.mono ?_) ?_
    · intro t ht
      show t ≠ 0
      linarith [ht.1]
    · intro t ht
      exact (log_pos (show 1 < t by linarith [ht.1])).ne'
  have hlo := hi 2 _ le_rfl ha
  have hhi := hi _ _ ha hb
  have bound (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
      (hi : IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a b) :
      (∫ t in a..b, 1 / log t) ≤ b / log a := by
    have hp := log_pos (show 1 < a by linarith)
    have ht := intervalIntegral.integral_mono_on hab hi
      (intervalIntegrable_const (c := 1 / log a))
      (fun t ht => one_div_le_one_div_of_le hp (log_le_log (by linarith) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at ht
    exact ht.trans (by field_simp; linarith)
  rw [li, ← intervalIntegral.integral_add_adjacent_intervals hlo hhi]
  refine (add_le_add (bound _ _ le_rfl ha hlo) (bound _ _ ha hb hhi)).trans ?_
  have ht := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
  rw [log_sqrt hx0.le] at ht ⊢
  have hs : √x * log x ≤ 2 * x := by
    nlinarith only [sq_sqrt hx0.le, mul_le_mul_of_nonneg_left ht (sqrt_nonneg x), sqrt_nonneg x]
  rw [add_mul]
  exact add_le_add (by field_simp; linarith) (by apply le_of_eq; ring)

lemma negligible (H : ℝ) (hH : 0 < H) (S : ℕ → Finset ℕ) (hS : ∀ X, S X ⊆ Q X)
    (hm : Tendsto (fun X => mean (S X)) atTop atTop)
    (hp : ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in atTop, ∀ s ∈ S X, ∀ t ∈ S X, s ≠ t →
      δ {s,t} ≤ (1+c) * δ {s} * δ {t}) :
    ∀ᶠ X : ℕ in atTop, mass H X (many X) ≤ 0.0005 * H := by
  obtain ⟨C,hC,hu⟩ := uniform
  let B := 2 / log 2 + 2
  have hB : 0 < B := by unfold B; positivity
  let c := 0.00025*H/(B*exp H)
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun X => (B / mean (S X) + 1 / mean (S X)^2) * exp H)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => B / mean (S X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    have h2 : Tendsto (fun X => 1 / mean (S X)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (by simpa only [sq] using hm.atTop_mul_atTop₀ hm)
    simpa using (h1.add h2).mul_const (exp H)
  filter_upwards [hu,excludes,hp c hc,scales C hC,hm.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (show 0 < 0.00025*H by positivity)), eventually_ge_atTop 4]
    with X hu hex hp hs hm ht hx
  have hx' : 4 ≤ (X:ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hl := log_pos (show 1 < (X:ℝ) by linarith)
  have h1 := variance (hS X) hex hx' hc.le (by positivity) hp hu
  let m := mean (S X)
  have h2 : (c * m^2 + m) * li X * (log X/X) ≤ (c * m^2 + m) * B := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold m; positivity)
    exact (mul_le_mul_of_nonneg_right (li_upper hx') (by positivity : 0 ≤ log X/X)).trans_eq
      (by unfold B; field_simp)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ log X/X)
  rw [add_mul] at h3
  have h4 := h3.trans (add_le_add h2 hs)
  change 0 < m at hm
  change (B/m+1/m^2)*exp H < 0.00025*H at ht
  refine (weight_count H X (by omega) _).trans ?_
  calc
    _ = ((((primes X).filter (many X)).card:ℝ) * m^2 * (log X / X)) * (exp H/m^2) :=
      by field_simp
    _ ≤ ((c * m^2 + m) * B + 1) * (exp H/m^2) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = c*B*exp H + (B/m+1/m^2)*exp H := by field_simp; ring
    _ ≤ _ := by
      have he : c * B * exp H = 0.00025 * H := by unfold c; field_simp
      linarith only [he, ht]

end Auxiliary
end SecondUnion.Geometry
end
