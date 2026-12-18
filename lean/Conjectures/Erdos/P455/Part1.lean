import Mathlib
/- Adapted for v4.36 from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
Superquadratic growth of sequences of primes with nondecreasing gaps,
H0W4RD-dev/erdos-455-proof at 2d9c4cfe3adc4c772cda22c89b4123e03001fd2a. -/

namespace Bounty

/-- The affirmative answer to problem 455, with the target written out. -/
abbrev Statement : Prop :=
  True ↔
    ∀ (q : ℕ → ℕ), StrictMono q →
      (∀ n, Nat.Prime (q n) ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
      Filter.Tendsto (fun n => (q n : ℝ) / (n:ℝ)^2) Filter.atTop Filter.atTop

end Bounty

/-!
# Convex prime sequences

The finite estimate implies the pinned proposition. Independently, the proposition
is equivalent to zero asymptotic density of the set of distinct gaps.
-/

namespace Bounty

open Filter Finset

namespace ConvexPrimes

def gap (q : ℕ → ℕ) (i : ℕ) : ℕ := q (i+1) - q i

def Valid (q : ℕ → ℕ) : Prop :=
  StrictMono q ∧ ∀ n, (q n).Prime ∧ gap q n ≤ gap q (n+1)

def ValidThrough (q : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i < N, q i < q (i+1)) ∧ (∀ i ≤ N, (q i).Prime) ∧
    ∀ i, i + 2 ≤ N → gap q i ≤ gap q (i+1)

noncomputable def factor (n : ℕ) : ℝ := Real.log (Real.log (n : ℝ)) ^ (1/16 : ℝ)

/-- The finite assertion of Theorem 1 in the accompanying manuscript. -/
def FiniteEstimate : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ q : ℕ → ℕ, ValidThrough q N →
    (N : ℝ)^2 * factor N < (q N : ℝ)

theorem factor_tendsto : Tendsto factor atTop atTop := by
  exact (tendsto_rpow_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem Valid.through {q : ℕ → ℕ} (h : Valid q) (N : ℕ) : ValidThrough q N :=
  ⟨fun i _ => h.1 (Nat.lt_succ_self i), fun i _ => (h.2 i).1, fun i _ => (h.2 i).2⟩

theorem target_of_finite (h : FiniteEstimate) :
    Bounty.Statement := by
  refine ⟨fun _ q hq hcond => ?_, fun _ => True.intro⟩
  apply tendsto_atTop_mono' atTop _ factor_tendsto
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hpath : Valid q := ⟨hq, hcond⟩
  have hp : 0 < (n : ℝ)^2 := by positivity
  exact ((le_div_iff₀ hp).2 (by
    rw [mul_comm]
    exact (hn q (hpath.through n)).le))

variable {q : ℕ → ℕ}

theorem Valid.gap_mono (h : Valid q) : Monotone (gap q) :=
  monotone_nat_of_le_succ (fun i => (h.2 i).2)

theorem Valid.gap_pos (h : Valid q) (i : ℕ) : 0 < gap q i :=
  Nat.sub_pos_of_lt (h.1 (Nat.lt_succ_self i))

theorem Valid.step (h : Valid q) (i : ℕ) : q (i+1) = q i + gap q i :=
  (Nat.add_sub_of_le (h.1.monotone (Nat.le_succ i))).symm

theorem Valid.secant (h : Valid q) (i t : ℕ) :
    q i + t * gap q i ≤ q (i+t) ∧ q (i+t) ≤ q i + t * gap q (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ := h.gap_mono (Nat.le_add_right i t)
    have h₂ : gap q (i+t) ≤ gap q (i+t+1) := h.gap_mono (Nat.le_succ (i+t))
    rw [← Nat.add_assoc, h.step (i+t), Nat.succ_mul, Nat.succ_mul]
    constructor
    · omega
    · have := Nat.mul_le_mul_left t h₂
      omega

/-- An integer formulation that avoids division at the index zero. -/
def QuadraticGrowth (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * n^2 ≤ q n

def GapGrowth (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * n ≤ gap q n

theorem limit_iff_quadratic :
    Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ)^2) atTop atTop ↔ QuadraticGrowth q := by
  constructor
  · intro ht k
    filter_upwards [ht.eventually (eventually_ge_atTop (k : ℝ)),
      eventually_gt_atTop (0 : ℕ)] with n hn hp
    have hx : (k : ℝ) * (n : ℝ)^2 ≤ q n :=
      (le_div_iff₀ (show (0 : ℝ) < (n : ℝ)^2 by positivity)).mp hn
    exact_mod_cast hx
  · intro h
    apply tendsto_atTop.2
    intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [h k, eventually_gt_atTop (0 : ℕ)] with n hn hp
    refine hk.le.trans ((le_div_iff₀ (show (0 : ℝ) < (n : ℝ)^2 by positivity)).mpr ?_)
    exact_mod_cast hn

theorem Valid.quadratic_iff_gap (h : Valid q) : QuadraticGrowth q ↔ GapGrowth q := by
  constructor
  · intro hq k
    filter_upwards [hq (k+1), eventually_gt_atTop (q 0)] with n hn h0
    have hs := (h.secant 0 n).2
    rw [zero_add] at hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  · intro hd k
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hd (9*k))
    filter_upwards [eventually_ge_atTop (2*m+2)] with n hn
    let t := n / 2
    have ht : m ≤ t := by omega
    have h1 : n ≤ 3*t := by omega
    have h2 : t ≤ n-t := by omega
    have hs := (h.secant t (n-t)).1
    rw [Nat.add_sub_of_le (by omega : t ≤ n)] at hs
    calc
      k * n^2 ≤ k * (3*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = t * (9*k*t) := by ring
      _ ≤ (n-t) * gap q t := Nat.mul_le_mul h2 (hm t ht)
      _ ≤ q n := by omega

/- Runs of equal gaps -/

/-- Distinct step sizes among the first n steps. -/
def steps (q : ℕ → ℕ) (n : ℕ) := (range n).image (gap q)

def reps (q : ℕ → ℕ) (n d : ℕ) := #{i ∈ range n | gap q i = d}

theorem Valid.step_bounds (h : Valid q) {n d : ℕ} (hd : d ∈ steps q n) :
    0 < d ∧ d ≤ gap q n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact ⟨h.gap_pos _, h.gap_mono (mem_range.mp hi).le⟩

theorem reps_sum (q : ℕ → ℕ) (n : ℕ) : ∑ d ∈ steps q n, reps q n d = n := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (p := fun i => gap q i ∈ steps q n)
    (s := range n) (fun _ hi => mem_image_of_mem (gap q) hi),
    card_range]

theorem Valid.run (h : Valid q) {n d : ℕ} (hd : 0 < reps q n d) :
    ∃ i : ℕ, ∀ t < reps q n d, q (i+t) = q i + t*d := by
  let s := {i ∈ range n | gap q i = d}
  have hs : s.Nonempty := card_pos.mp hd
  let i := s.min' hs
  let j := s.max' hs
  have hi : gap q i = d := (mem_filter.mp (min'_mem s hs)).2
  have hj : gap q j = d := (mem_filter.mp (max'_mem s hs)).2
  have hz : s ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨s.min'_le _ hx, s.le_max' _ hx⟩
  have hl : reps q n d ≤ j+1-i := (card_le_card hz).trans_eq (Nat.card_Icc _ _)
  refine ⟨i, fun t ht => ?_⟩
  have hgap : gap q (i+t) = d := le_antisymm
    ((h.gap_mono (by omega : i+t ≤ j)).trans_eq hj)
    (hi.symm.trans_le (h.gap_mono (Nat.le_add_right _ _)))
  have hs' := h.secant i t
  rw [hi, hgap] at hs'
  exact le_antisymm hs'.2 hs'.1

/-- Two full periods eliminate even the exceptional term equal to p. -/
theorem Valid.dvd_of_run (h : Valid q) {n d p : ℕ} (hp : p.Prime)
    (hr : 2*p ≤ reps q n d) : p ∣ d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  obtain ⟨i,hi⟩ := h.run (show 0 < reps q n d by omega)
  by_contra hnd
  have hd : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hnd
  let a : ZMod p := -(q i : ZMod p) / (d : ZMod p)
  have ha : (q i : ZMod p) + a * d = 0 := by
    unfold a
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  have hz (t : ℕ) (ht : t < 2*p) (ht' : (t : ZMod p) = a) : p = q (i+t) := by
    apply (Nat.prime_dvd_prime_iff_eq hp (h.2 (i+t)).1).mp
    rw [hi t (lt_of_lt_of_le ht hr), ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact ht'.symm ▸ ha
  have hlt : a.val < p := a.val_lt
  have h0 := hz a.val (by omega) (ZMod.natCast_zmod_val a)
  have h1 := hz (a.val + p) (by omega) (by simp)
  have he := h.1.injective (h0.symm.trans h1)
  omega

def frequent (q : ℕ → ℕ) (n K : ℕ) := {d ∈ steps q n | 8*K ≤ reps q n d}

theorem Valid.frequent_bound (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    #(frequent q n K) * (K * (K+1)) ≤ gap q n := by
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul K hk.ne'
  obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2*K) (by omega)
  have hcop := (Nat.coprime_primes hp hr).mpr (by omega)
  have hpr : 0 < p * r := Nat.mul_pos hp.pos hr.pos
  have dv (d : ℕ) (hd : d ∈ frequent q n K) : p*r ∣ d := by
    have := (mem_filter.mp hd).2
    exact hcop.mul_dvd_of_dvd_of_dvd (h.dvd_of_run hp (n := n) (by omega))
      (h.dvd_of_run hr (n := n) (by omega))
  have hcard : #(frequent q n K) ≤ #(Ioc 0 (gap q n / (p*r))) := by
    refine card_le_card_of_injOn (fun d => d / (p*r)) ?_ ?_
    · intro d hd
      have hb := h.step_bounds (mem_filter.mp hd).1
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb.1 (dv d hd)) hpr,
        Nat.div_le_div_right hb.2⟩
    · intro d hd e he hde
      exact (Nat.div_mul_cancel (dv d hd)).symm.trans
        ((congrArg (· * (p*r)) hde).trans (Nat.div_mul_cancel (dv e he)))
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp₁.le (show K+1 ≤ r by omega))).trans
    ((Nat.le_div_iff_mul_le hpr).mp hcard)

theorem Valid.frequent_telescope (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    #(frequent q n K) + gap q n / (K+1) ≤ gap q n / K := by
  have hs := h.frequent_bound n hk
  rw [← Nat.mul_assoc] at hs
  have hx : #(frequent q n K) * K ≤ gap q n / (K+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr hs
  rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
  have hz := Nat.div_mul_le_self (gap q n) (K+1)
  rw [Nat.mul_succ] at hz
  omega

/-- Keep at most 8K copies of each gap. -/
def capped (q : ℕ → ℕ) (n K : ℕ) := ∑ d ∈ steps q n, min (reps q n d) (8*K)

theorem capped_le (q : ℕ → ℕ) (n K : ℕ) : capped q n K ≤ #(steps q n) * (8*K) := by
  calc
    _ ≤ ∑ _ ∈ steps q n, 8*K := sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem capped_eq (q : ℕ → ℕ) {n K : ℕ} (hle : n ≤ 8*K) : capped q n K = n := by
  refine Eq.trans (sum_congr rfl ?_) (reps_sum q n)
  intro d _
  apply min_eq_left
  exact (card_filter_le (range n) (fun i => gap q i = d)).trans ((card_range _).le.trans hle)

theorem capped_step (q : ℕ → ℕ) (n K : ℕ) :
    capped q n (K+1) ≤ capped q n K + #(frequent q n K)*8 := by
  calc
    _ ≤ ∑ d ∈ steps q n, (min (reps q n d) (8*K) + if 8*K ≤ reps q n d then 8 else 0) := by
      apply sum_le_sum
      intro d _
      split <;> omega
    _ = _ := by
      unfold capped frequent
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]

/-- The total excess above the cap is bounded independently of the number
of distinct gaps. The floor functions telescope without rounding losses. -/
theorem Valid.cap_tail (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    n ≤ capped q n K + (gap q n / K)*8 := by
  have ha (j : ℕ) : capped q n (K+j) + (gap q n / (K+j))*8 ≤
      capped q n K + (gap q n / K)*8 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      have h₁ := h.frequent_telescope n (show 0 < K+j by omega)
      have h₂ := capped_step q n (K+j)
      omega
  have hz := ha n
  rw [capped_eq q (show n ≤ 8*(K+n) by omega)] at hz
  omega

theorem Valid.counting (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    n ≤ #(steps q n) * (8*K) + (gap q n / K)*8 :=
  (h.cap_tail n hk).trans (Nat.add_le_add_right (capped_le q n K) _)

/-- The number of distinct steps in an initial segment is negligible relative to the next gap. -/
def ThinSteps (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * #(steps q n) ≤ gap q n

theorem Valid.gap_iff_thin (h : Valid q) : GapGrowth q ↔ ThinSteps q := by
  constructor
  · intro hg k
    filter_upwards [hg k] with n hn
    have hl : #(steps q n) ≤ n := card_image_le.trans (card_range n).le
    exact (Nat.mul_le_mul_left k hl).trans hn
  · intro ht k
    let K := 16*k+1
    have hk : 0 < K := by omega
    filter_upwards [ht (16*k*K)] with n hn
    have ha := Nat.mul_le_mul_left (2*k) (h.counting n hk)
    have hb : 16*k * (gap q n / K) ≤ gap q n :=
      (Nat.mul_le_mul_right _ (show 16*k ≤ K by omega)).trans (Nat.mul_div_le _ _)
    nlinarith

theorem target_iff_thin :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q → ThinSteps q := by
  constructor
  · intro hp q hq
    exact hq.gap_iff_thin.mp (hq.quadratic_iff_gap.mp
      (limit_iff_quadratic.mp (hp.mp trivial q hq.1 hq.2)))
  · intro hp
    refine ⟨fun _ q hq hc => ?_, fun _ => trivial⟩
    have hv : Valid q := ⟨hq,hc⟩
    exact limit_iff_quadratic.mpr (hv.quadratic_iff_gap.mpr
      (hv.gap_iff_thin.mpr (hp q hv)))

/- Count the gap set by numerical height, independently of the indexing. -/

open Classical in
noncomputable def below (q : ℕ → ℕ) (D : ℕ) : Finset ℕ :=
  {d ∈ Ioc 0 D | ∃ i, gap q i = d}

theorem mem_below {d D : ℕ} :
    d ∈ below q D ↔ (0 < d ∧ d ≤ D) ∧ ∃ i, gap q i = d := by
  classical
  simp only [below, mem_filter, mem_Ioc]

theorem Valid.subset_below (h : Valid q) (n : ℕ) : steps q n ⊆ below q (gap q n) := by
  intro d hd
  obtain ⟨i,_,hi⟩ := mem_image.mp hd
  exact mem_below.mpr ⟨h.step_bounds hd, i, hi⟩

theorem Valid.index_le (h : Valid q) (n : ℕ) : n ≤ 16 * gap q n := by
  classical
  have hf : #(steps q n) ≤ gap q n := by
    apply (card_le_card (h.subset_below n)).trans
    unfold below
    exact (card_filter_le _ _).trans (by simp)
  have hz := h.counting n (show 0 < 1 by decide)
  rw [Nat.div_one] at hz
  omega

theorem Valid.gap_tendsto (h : Valid q) : Tendsto (gap q) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (16*m)] with n hn
  exact Nat.le_of_mul_le_mul_left (hn.trans (h.index_le n)) (by decide)

/-- The set of realized gap values has asymptotic density zero. -/
def ZeroDensity (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ D : ℕ in atTop, k * #(below q D) ≤ D

theorem Valid.gap_iff_density (h : Valid q) : GapGrowth q ↔ ZeroDensity q := by
  constructor
  · intro hg k
    by_cases hk : k = 0
    · simp [hk]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hg (2*k))
    filter_upwards [eventually_ge_atTop ((M+1)*k)] with D hD
    let n := D/k
    have hn : M+1 ≤ n := (Nat.le_div_iff_mul_le hk').mpr hD
    have hx : D < gap q n := by
      have hm := Nat.mod_lt D hk'
      have he : k*n + D % k = D := Nat.div_add_mod D k
      have hy : k ≤ k*n := by simpa using Nat.mul_le_mul_left k (by omega : 1 ≤ n)
      have hz := hM n (by omega)
      rw [Nat.mul_assoc] at hz
      omega
    have hs : below q D ⊆ steps q n := by
      intro d hd
      obtain ⟨⟨_,hld⟩,i,hi⟩ := mem_below.mp hd
      refine mem_image.mpr ⟨i,mem_range.mpr ?_,hi⟩
      by_contra! hni
      have := h.gap_mono hni
      omega
    have hc : #(below q D) ≤ n :=
      (card_le_card hs).trans (card_image_le.trans (card_range _).le)
    exact (Nat.mul_le_mul_left _ hc).trans (Nat.mul_div_le _ _)
  · intro hd
    refine h.gap_iff_thin.mpr ?_
    intro k
    filter_upwards [h.gap_tendsto.eventually (hd k)] with n hn
    exact (Nat.mul_le_mul_left k (card_le_card (h.subset_below n))).trans hn

theorem target_iff_density :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q → ZeroDensity q := by
  rw [target_iff_thin]
  exact forall_congr' fun q => forall_congr' fun hv =>
    hv.gap_iff_thin.symm.trans hv.gap_iff_density

theorem density_limit_iff :
    Tendsto (fun D : ℕ => (#(below q D) : ℝ) / D) atTop (nhds 0) ↔ ZeroDensity q := by
  constructor
  · intro h k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    filter_upwards [h.eventually (gt_mem_nhds (one_div_pos.mpr hk)),
      eventually_gt_atTop (0 : ℕ)] with D hD hpos
    have hp : 0 < (D : ℝ) := by positivity
    have hv := (div_lt_div_iff₀ hp hk).mp hD
    have hm : (k : ℝ) * #(below q D) ≤ D := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(below q D)]
    exact_mod_cast hm
  · intro h
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun D => hb.trans_le (by positivity)
    · intro b hb
      obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
      have hk' : 0 < (k : ℝ) := (one_div_pos.mpr hb).trans hk
      have hlt := (div_lt_iff₀ hb).mp hk
      filter_upwards [h k, eventually_gt_atTop (0 : ℕ)] with D hD hp
      have hp' : 0 < (D : ℝ) := by positivity
      apply (div_lt_iff₀ hp').mpr
      apply lt_of_mul_lt_mul_left _ hk'.le
      have hx : (k : ℝ) * #(below q D) ≤ D := by exact_mod_cast hD
      rw [← mul_assoc]
      exact hx.trans_lt (lt_mul_of_one_lt_left hp' hlt)

theorem target_iff_density_limit :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q →
      Tendsto (fun D : ℕ => (#(below q D) : ℝ) / D) atTop (nhds 0) := by
  rw [target_iff_density]
  exact forall_congr' fun _ => forall_congr' fun _ => density_limit_iff.symm

end ConvexPrimes

end Bounty

/-!
# Finite information inequalities for transported tests

This file works entirely with finite equivalence classes. It needs no
probability library. The main results are `exclusion`, `band` and `telescope`.
-/

namespace Bounty

open Finset
namespace Info

noncomputable section
open Classical

variable {ι : Type} [Fintype ι]

/-- Partitions are equivalence relations, ordered by refinement.
All costs are measured in nats and multiplied by the sample size. -/
def fiber (P : Setoid ι) (i : ι) := univ.filter (P i)

def size (P : Setoid ι) (i : ι) : ℝ := #(fiber P i)

def avg (P : Setoid ι) (i : ι) (f : ι → ℝ) : ℝ :=
  (∑ j ∈ fiber P i, f j) / size P i

def volume (P : Setoid ι) := ∑ i, Real.log (size P i)

def cost (P X : Setoid ι) := volume P - volume (P ⊓ X)

@[simp] theorem mem_fiber {P : Setoid ι} {i j : ι} :
    j ∈ fiber P i ↔ P i j := by simp [fiber]

theorem fiber_eq {P : Setoid ι} {i j : ι} (h : P i j) : fiber P i = fiber P j := by
  ext k
  simp only [mem_fiber]
  exact ⟨fun g => P.iseqv.trans (P.iseqv.symm h) g, P.iseqv.trans h⟩

theorem size_eq {P : Setoid ι} {i j : ι} (h : P i j) : size P i = size P j := by
  unfold size
  rw [fiber_eq h]

theorem size_pos (P : Setoid ι) (i : ι) : 0 < size P i := by
  have h : 0 < #(fiber P i) := card_pos.mpr ⟨i,mem_fiber.mpr (P.iseqv.refl _)⟩
  unfold size
  exact_mod_cast h

theorem size_mono {P Q : Setoid ι} (h : P ≤ Q) (i : ι) : size P i ≤ size Q i := by
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ hj => mem_fiber.mpr (Setoid.le_def.mp h (mem_fiber.mp hj))

theorem volume_mono {P Q : Setoid ι} (h : P ≤ Q) : volume P ≤ volume Q :=
  sum_le_sum fun i _ => Real.log_le_log (size_pos _ _) (size_mono h i)

theorem cost_nonneg (P X : Setoid ι) : 0 ≤ cost P X :=
  sub_nonneg.mpr (volume_mono inf_le_left)

theorem cost_eq (P X : Setoid ι) :
    cost P X = ∑ i, Real.log (size P i / size (P ⊓ X) i) := by
  simp only [cost,volume,Real.log_div (size_pos _ _).ne' (size_pos _ _).ne',sum_sub_distrib]

theorem cost_chain (P X Y : Setoid ι) :
    cost P (X ⊓ Y) = cost P X + cost (P ⊓ X) Y := by
  unfold cost
  rw [inf_assoc]
  ring

theorem cost_mono (P : Setoid ι) {X Y : Setoid ι} (h : X ≤ Y) : cost P Y ≤ cost P X :=
  sub_le_sub_left (volume_mono (inf_le_inf_left _ h)) _

theorem swap (P : Setoid ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j ∈ fiber P i, f i j = ∑ j, ∑ i ∈ fiber P j, f i j := by
  simp only [fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show P j i ↔ P i j from ⟨P.iseqv.symm, P.iseqv.symm⟩]

theorem avg_const (P : Setoid ι) (i : ι) (a : ℝ) : avg P i (fun _ => a) = a := by
  rw [avg, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (size_pos P i).ne'

theorem avg_mono (P : Setoid ι) (i : ι) {f g : ι → ℝ}
    (h : ∀ j, P i j → f j ≤ g j) : avg P i f ≤ avg P i g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun j hj => h j (mem_fiber.mp hj))) (size_pos P i).le

theorem avg_sub (P : Setoid ι) (i : ι) (f g : ι → ℝ) :
    avg P i (fun j => f j - g j) = avg P i f - avg P i g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_add (P : Setoid ι) (i : ι) (f g : ι → ℝ) :
    avg P i (fun j => f j + g j) = avg P i f + avg P i g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul (P : Setoid ι) (i : ι) (f : ι → ℝ) (a : ℝ) :
    avg P i (fun j => f j * a) = avg P i f * a := by
  simp only [avg, ← sum_mul]
  ring

theorem sum_avg (P : Setoid ι) (f : ι → ℝ) :
    ∑ i, avg P i f = ∑ i, f i := by
  simp only [avg,sum_div]
  rw [swap P (fun i j => f j / size P i)]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _ ∈ fiber P j, f j / size P j := by
      refine sum_congr rfl fun i hi => ?_
      rw [size_eq (mem_fiber.mp hi)]
    _ = _ := by rw [← sum_div]; exact avg_const P j (f j)

/-- When observation D rules out a candidate, the realized state cannot have
that value. The score may be fractional. -/
def Excludes (D X : Setoid ι) (f : ι → ι → ℝ) : Prop :=
  ∀ i j, f i j ≤ 1 ∧ (∀ k, D i k → X k j → f i j ≤ 0)

theorem class_bound {D X : Setoid ι} {f : ι → ι → ℝ}
    (hf : Excludes D X f) (i j : ι) :
    (∑ k ∈ fiber D i, if X k j then 1 / size (D ⊓ X) k else 0) ≤ 1 - f i j := by
  rw [← sum_filter]
  by_cases he : ∃ k, D i k ∧ X k j
  · obtain ⟨k,hk,hx⟩ := he
    have heq : {l ∈ fiber D i | X l j} = fiber (D ⊓ X) k := by
      ext l
      simp only [mem_filter, mem_fiber]
      exact and_congr
        ⟨fun hl => D.iseqv.trans (D.iseqv.symm hk) hl, D.iseqv.trans hk⟩
        ⟨fun hl => X.iseqv.trans hx (X.iseqv.symm hl),
          fun hl => X.iseqv.trans (X.iseqv.symm hl) hx⟩
    rw [heq]
    calc
      _ = ∑ _ ∈ fiber (D ⊓ X) k, 1 / size (D ⊓ X) k := by
        refine sum_congr rfl fun l hl => ?_
        rw [size_eq (mem_fiber.mp hl)]
      _ = 1 := by rw [← sum_div]; exact avg_const _ _ _
      _ ≤ _ := by linarith [(hf i j).2 k hk hx]
  · have hem : {l ∈ fiber D i | X l j} = ∅ := by
      ext l
      simp only [mem_filter, mem_fiber, notMem_empty, iff_false]
      exact fun h => he ⟨l,h⟩
    rw [hem, sum_empty]
    exact sub_nonneg.mpr (hf i j).1

def ratio (P D X : Setoid ι) (k : ι) :=
  (size D k / size (D ⊓ X) k) / (size P k / size (P ⊓ X) k)

theorem prior_bound {P D X : Setoid ι} (h : D ≤ P) {f : ι → ι → ℝ}
    (hf : Excludes D X f) (i : ι) :
    avg D i (ratio P D X) ≤ 1 - avg P i (f i) := by
  have main (k : ι) (hk : k ∈ fiber D i) :
      ratio P D X k / size D i =
        (∑ j ∈ fiber P i, if X k j then 1 / size (D ⊓ X) k else 0) / size P i := by
    have hd := mem_fiber.mp hk
    have hp := Setoid.le_def.mp h hd
    have he : {j ∈ fiber P i | X k j} = fiber (P ⊓ X) k := by
      rw [fiber_eq hp]
      ext j
      simp only [mem_filter,mem_fiber]
      exact Iff.rfl
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, size_eq hd, size_eq hp]
    change ratio P D X k / size D k = size (P ⊓ X) k * _ / size P k
    unfold ratio
    have h₁ := (size_pos D k).ne'
    have h₂ := (size_pos (P ⊓ X) k).ne'
    have h₃ := (size_pos (D ⊓ X) k).ne'
    have h₄ := (size_pos P k).ne'
    field_simp
  rw [avg, sum_div, sum_congr rfl main, ← sum_div, sum_comm]
  calc
    _ ≤ avg P i (fun j => 1 - f i j) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun j _ => class_bound hf i j)) (size_pos P i).le
    _ = _ := by rw [avg_sub P i (fun _ => 1) (f i), avg_const]

/-- A conditional information bound by an excluded fraction of the prior.
Taking the zero score proves monotonicity under conditioning. -/
theorem exclusion {P D X : Setoid ι} (h : D ≤ P) {f : ι → ι → ℝ}
    (hf : Excludes D X f) :
    ∑ i, avg P i (f i) ≤ cost P X - cost D X := by
  have lower (i : ι) : 1 - ratio P D X i ≤
      Real.log (size P i / size (P ⊓ X) i) - Real.log (size D i / size (D ⊓ X) i) := by
    have hp := div_pos (size_pos P i) (size_pos (P ⊓ X) i)
    have hd := div_pos (size_pos D i) (size_pos (D ⊓ X) i)
    have hl := Real.log_le_sub_one_of_pos (div_pos hd hp)
    rw [Real.log_div hd.ne' hp.ne'] at hl
    unfold ratio
    linarith
  calc
    _ ≤ ∑ i, (1 - avg D i (ratio P D X)) := by
      refine sum_le_sum fun i _ => ?_
      linarith [prior_bound h hf i]
    _ = ∑ i, (1 - ratio P D X i) := by rw [sum_sub_distrib,sum_avg,sum_sub_distrib]
    _ ≤ _ := by
      rw [cost_eq,cost_eq,← sum_sub_distrib]
      exact sum_le_sum fun i _ => lower i

theorem condition {P D : Setoid ι} (h : D ≤ P) (X : Setoid ι) : cost D X ≤ cost P X := by
  have hf : Excludes D X (fun _ _ => 0) :=
    fun _ _ => ⟨zero_le_one,fun _ _ _ => le_rfl⟩
  have hx := exclusion h hf
  simp only [avg_const,sum_const_zero] at hx
  exact sub_nonneg.mp hx

def surprise (P X : Setoid ι) (i : ι) := Real.log (size P i / size (P ⊓ X) i)

variable {α : Type}

theorem mass_fiber (P : Setoid ι) (i : ι) (x : ι → α) (a : α) (w : ℝ) (hw : 0 ≤ w) :
    (∑ j ∈ fiber P i with x j = a, w / size (P ⊓ Setoid.ker x) j) ≤ w := by
  by_cases hn : ∃ k, P i k ∧ x k = a
  · obtain ⟨k,hk,rfl⟩ := hn
    have heq : {j ∈ fiber P i | x j = x k} = fiber (P ⊓ Setoid.ker x) k := by
      ext j
      rw [fiber_eq hk, mem_filter,mem_fiber,mem_fiber,Setoid.inf_iff_and,Setoid.ker_def]
      exact and_congr_right fun _ => eq_comm
    rw [heq]
    calc
      _ = ∑ _ ∈ fiber (P ⊓ Setoid.ker x) k, w / size (P ⊓ Setoid.ker x) k := by
        refine sum_congr rfl fun j hj => ?_
        rw [size_eq (mem_fiber.mp hj)]
      _ ≤ _ := by rw [← sum_div]; exact (avg_const _ _ _).le
  · have he : {j ∈ fiber P i | x j = a} = ∅ := by
      ext j
      simp only [mem_filter,mem_fiber,notMem_empty,iff_false]
      exact fun h => hn ⟨j,h⟩
    rw [he,sum_empty]
    exact hw

theorem kraft (P : Setoid ι) (i : ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, P i j → x j ∈ t) (w : α → ℝ) (hw : ∀ a ∈ t, 0 < w a)
    (hs : ∑ a ∈ t, w a ≤ 1) :
    ∑ j ∈ fiber P i, w (x j) / size (P ⊓ Setoid.ker x) j ≤ 1 := by
  rw [← sum_fiberwise_of_maps_to (s := fiber P i) (t := t) (g := x)
    (fun j hj => hx j (mem_fiber.mp hj))]
  refine le_trans (sum_le_sum ?_) hs
  intro a ha
  refine le_trans ?_ (mass_fiber P i x a (w a) (hw a ha).le)
  refine sum_le_sum fun j hj => ?_
  rw [(mem_filter.mp hj).2]

theorem code (P : Setoid ι) (i : ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, P i j → x j ∈ t) (w : α → ℝ) (hw : ∀ a ∈ t, 0 < w a)
    (hs : ∑ a ∈ t, w a ≤ 1) :
    avg P i (surprise P (Setoid.ker x)) ≤ avg P i (fun j => -Real.log (w (x j))) := by
  let X := Setoid.ker x
  have hk := mul_le_mul_of_nonneg_left (kraft P i x t hx w hw hs) (size_pos P i).le
  rw [mul_one,mul_sum] at hk
  have h₁ : (∑ j ∈ fiber P i, (surprise P X j - -Real.log (w (x j)) + 1)) ≤ size P i := by
    refine le_trans (sum_le_sum ?_) hk
    intro j hj
    have hj' := mem_fiber.mp hj
    have ha := hw (x j) (hx j hj')
    have hb := size_pos (P ⊓ X) j
    have hc := div_pos (size_pos P i) hb
    have hl := Real.log_le_sub_one_of_pos (mul_pos hc ha)
    rw [Real.log_mul hc.ne' ha.ne', div_mul_eq_mul_div] at hl
    unfold surprise
    rw [← size_eq hj']
    change _ ≤ _ * (w _ / size (P ⊓ X) j)
    rw [← mul_div_assoc]
    linarith
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₁
  change _ + size P i ≤ size P i at h₁
  exact div_le_div_of_nonneg_right (by change (∑ j ∈ fiber P i, surprise P X j) ≤ _; linarith)
    (size_pos P i).le

theorem priced (P : Setoid ι) (x : ι → α) (fee : ι → ι → ℝ)
    (hc : ∀ i, ∃ (t : Finset α) (w : α → ℝ),
      (∀ j, P i j → x j ∈ t) ∧ (∀ a ∈ t, 0 < w a) ∧ (∑ a ∈ t, w a ≤ 1) ∧
      ∀ j, P i j → -Real.log (w (x j)) ≤ fee i j) :
    cost P (Setoid.ker x) ≤ ∑ i, avg P i (fee i) := by
  rw [show cost P (Setoid.ker x) = ∑ i, surprise P (Setoid.ker x) i from cost_eq _ _,
    ← sum_avg P]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨t,w,hx,hw,hs,hf⟩ := hc i
  exact (code P i x t hx w hw hs).trans (avg_mono P i hf)

theorem table_cost (P : Setoid ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, x j ∈ t) (A : ℝ) (ha : 0 < A) (ht : (#t : ℝ) ≤ A)
    (E : ι → Finset α) (M : ι → ℝ) (hm : ∀ i, 1 ≤ M i) (he : ∀ i, (#(E i) : ℝ) ≤ M i)
    (fee : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ fee i j)
    (houtside : ∀ i j, x j ∉ E i → Real.log A ≤ fee i j) :
    cost P (Setoid.ker x) ≤ (∑ i, Real.log (2*M i)) + ∑ i, avg P i (fee i) := by
  let c := fun i j => Real.log (2*M i) + fee i j
  have hc : ∑ i, avg P i (c i) = (∑ i, Real.log (2*M i)) + ∑ i, avg P i (fee i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c i = fun j => Real.log (2*M i) + fee i j from rfl,
      avg_add P i (fun _ => Real.log (2*M i)) (fee i), avg_const]
  rw [← hc]
  apply priced P x c
  intro i
  have hmi : 0 < M i := zero_lt_one.trans_le (hm i)
  let w := fun a => (2*A)⁻¹ + if a ∈ E i then (2*M i)⁻¹ else 0
  refine ⟨t,w,fun j _ => hx j,?_,?_,?_⟩
  · intro a _
    unfold w
    split <;> positivity
  · unfold w
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hl : (#({a ∈ t | a ∈ E i}) : ℝ) ≤ M i := by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (he i)
      exact fun _ ha' => (mem_filter.mp ha').2
    have hs := add_le_add (mul_le_mul_of_nonneg_right ht (show 0 ≤ (2*A)⁻¹ by positivity))
      (mul_le_mul_of_nonneg_right hl (show 0 ≤ (2*M i)⁻¹ by positivity))
    refine hs.trans (le_of_eq ?_)
    field_simp
    ring
  · intro j _
    change -Real.log (w (x j)) ≤ Real.log (2*M i) + fee i j
    by_cases hb : x j ∈ E i
    · have hg : (2*M i)⁻¹ ≤ w (x j) := by
        unfold w
        rw [ite_eq_left hb]
        exact le_add_of_nonneg_left (by positivity)
      have hl := Real.log_le_log (by positivity) hg
      rw [Real.log_inv] at hl
      linarith [hf i j]
    · have hg : (2*A)⁻¹ ≤ w (x j) := by simp only [w, ite_eq_right hb, add_zero, le_refl]
      have hl := Real.log_le_log (by positivity) hg
      have hm' := Real.log_nonneg (hm i)
      rw [Real.log_inv,Real.log_mul (by norm_num) ha.ne'] at hl
      rw [Real.log_mul (by norm_num) hmi.ne']
      linarith [houtside i j hb]

theorem card_cost (P : Setoid ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, x j ∈ t) (A : ℝ) (ha : 0 < A) (ht : (#t : ℝ) ≤ A) :
    cost P (Setoid.ker x) ≤ Fintype.card ι * Real.log A := by
  have he : cost P (Setoid.ker x) ≤ ∑ i : ι, avg P i (fun _ => Real.log A) := by
    apply priced P x (fun _ _ => Real.log A)
    intro i
    refine ⟨t,(fun _ => A⁻¹),fun j _ => hx j,fun _ _ => inv_pos.mpr ha,?_,?_⟩
    · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ ha,one_mul]
      exact ht
    · intro j _
      simp
  simpa only [avg_const,sum_const,card_univ,nsmul_eq_mul] using he

theorem shift_volume (e : Equiv.Perm ι) (P : Setoid ι) : volume (P.comap e) = volume P := by
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hz : #(fiber (P.comap e) i) = #(fiber P (e i)) := by
    apply card_equiv e
    intro j
    rw [mem_fiber,mem_fiber]
    exact Iff.rfl
  change Real.log (size (P.comap e) i) = Real.log (size P (e i))
  unfold size
  rw [hz]

theorem shift_cost (e : Equiv.Perm ι) (P X : Setoid ι) :
    cost (P.comap e) (X.comap e) = cost P X := by
  unfold cost
  rw [shift_volume, show P.comap e ⊓ X.comap e = (P ⊓ X).comap e from rfl, shift_volume]

/-- Transport a partition through a shift using a short auxiliary record R. -/
def Travels (e : Equiv.Perm ι) (R P : Setoid ι) := P ⊓ R = P.comap e ⊓ R

theorem transport_one {e : Equiv.Perm ι} {R P : Setoid ι} (h : Travels e R P)
    (V : Setoid ι) :
    cost P (R ⊓ V.comap e) ≤ cost ⊤ R + cost P V ∧
    cost P V ≤ cost ⊤ R + cost P (R ⊓ V.comap e) := by
  rw [cost_chain,h]
  have a := condition (show P ≤ ⊤ from le_top) R
  have b := condition (show P.comap e ⊓ R ≤ P.comap e from inf_le_left) (V.comap e)
  rw [shift_cost] at b
  have c := cost_mono (P.comap e) (show R ⊓ V.comap e ≤ V.comap e from inf_le_right)
  rw [shift_cost,cost_chain] at c
  have d := condition (show P.comap e ≤ ⊤ from le_top) R
  constructor <;> linarith [cost_nonneg P R]

theorem transport {e : Equiv.Perm ι} {R P Q : Setoid ι} (h : Travels e R P)
    (g : Travels e R Q) (V : Setoid ι) :
    cost P (R ⊓ V.comap e) - cost Q (R ⊓ V.comap e) ≤
      cost P V - cost Q V + 2 * cost ⊤ R := by
  linarith [(transport_one h V).1, (transport_one g V).2]

theorem symmetry (P X D : Setoid ι) :
    cost P X - cost (P ⊓ D) X = cost P D - cost (P ⊓ X) D := by
  have hz := cost_chain P X D
  rw [inf_comm X D,cost_chain] at hz
  linarith

theorem sum_avg_right (P : Setoid ι) (i : ι) {τ : Type} (T : Finset τ) (f : τ → ι → ℝ) :
    avg P i (fun j => ∑ t ∈ T, f t j) = ∑ t ∈ T, avg P i (f t) := by
  simp only [avg]
  rw [sum_comm,sum_div]

/-- A family of tests in a common band. The fee is in nats per successful
test, with the sampling probability already included. -/
structure Test {τ : Type} (T : Finset τ) (D : τ → Setoid ι)
    (x : ι → α) (rate charge : ℝ) : Prop where
  data : ∃ (alphabet : Finset α) (A : ℝ) (E : ι → Finset α) (M : ι → ℝ)
      (f : τ → ι → ι → ℝ),
    (∀ i, x i ∈ alphabet) ∧ 0 < A ∧ ((alphabet.card) : ℝ) ≤ A ∧
    (∀ i, 1 ≤ M i) ∧ (∀ i, (#(E i) : ℝ) ≤ M i) ∧
    (∑ i, Real.log (2*M i)) ≤ charge ∧
    (∀ t ∈ T, Excludes (D t) (Setoid.ker x) (f t)) ∧
    (∀ t ∈ T, ∀ i j, 0 ≤ f t i j) ∧
    ∀ i j, x j ∉ E i → Real.log A ≤ (∑ t ∈ T, f t i j) * rate

variable {τ : Type} {T : Finset τ} {D : τ → Setoid ι} {x : ι → α} {rate charge : ℝ}

theorem Test.bound (ht : Test T D x rate charge) (hr : 0 ≤ rate) (P : Setoid ι) :
    cost P (Setoid.ker x) ≤ charge + (∑ t ∈ T,
      (cost P (D t) - cost (P ⊓ Setoid.ker x) (D t))) * rate := by
  obtain ⟨a,A,E,M,f,hx,ha,hs,hm,he,hc,hf,hpos,hout⟩ := ht.data
  have lower (t : τ) (hst : t ∈ T) :
      ∑ i, avg P i (f t i) ≤ cost P (D t) - cost (P ⊓ Setoid.ker x) (D t) := by
    have hu : Excludes (P ⊓ D t) (Setoid.ker x) (f t) :=
      fun i j => ⟨(hf t hst i j).1,fun k hk => (hf t hst i j).2 k hk.2⟩
    rw [← symmetry]
    exact exclusion inf_le_left hu
  have nonneg (i j : ι) : 0 ≤ (∑ t ∈ T, f t i j) * rate :=
    mul_nonneg (sum_nonneg (fun t hst => hpos t hst i j)) hr
  have h := table_cost P x a hx A ha hs E M hm he (fun i j => (∑ t ∈ T, f t i j) * rate)
    nonneg hout
  refine h.trans (add_le_add hc ?_)
  have heq (i : ι) : avg P i (fun j => (∑ t ∈ T, f t i j) * rate) =
      (∑ t ∈ T, avg P i (f t i)) * rate := by
    rw [avg_mul P i (fun j => ∑ t ∈ T, f t i j),sum_avg_right P i T (fun t => f t i)]
  simp only [heq, ← sum_mul]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum lower) hr

def joint {κ : Type} (s : Finset κ) (u : κ → ι → α) : Setoid ι :=
  s.inf (fun p => Setoid.ker (u p))

omit [Fintype ι] in
theorem joint_iff {κ : Type} {s : Finset κ} {u : κ → ι → α} {i j : ι} :
    joint s u i j ↔ ∀ p ∈ s, u p i = u p j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [joint,inf_empty]
    exact ⟨fun _ _ h => False.elim (notMem_empty _ h),fun _ => trivial⟩
  | @insert p s hp ih =>
    rw [joint,inf_insert,Setoid.inf_iff_and,Setoid.ker_def]
    exact (and_congr_right (fun _ => ih)).trans (forall_mem_insert p s (fun r => u r i = u r j)).symm

theorem joined_bound {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (ht : ∀ p ∈ s, Test T D (u p) rate (pay p)) (hr : 0 ≤ rate) (P : Setoid ι) :
    cost P (joint s u) ≤ (∑ p ∈ s, pay p) +
      (∑ t ∈ T, (cost P (D t) - cost (P ⊓ joint s u) (D t))) * rate := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp [joint,cost]
  | @insert p s hp ih =>
    have hh := (ht p (mem_insert_self _ _)).bound hr P
    have hs := ih (fun q hq => ht q (mem_insert_of_mem hq)) (P ⊓ Setoid.ker (u p))
    rw [show joint (insert p s) u = Setoid.ker (u p) ⊓ joint s u from inf_insert,
      cost_chain, ← inf_assoc, sum_insert hp]
    simp only [sum_sub_distrib] at hh hs ⊢
    linarith

/-- Per-band bound after transporting all the tests to the same word.
The variable Q records all previous labels together with the current ones. -/
theorem transported_bound {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (P Q V : Setoid ι) (hq : Q = P ⊓ joint s u)
    (e : τ → Equiv.Perm ι) (R : τ → Setoid ι)
    (ht : ∀ p ∈ s, Test T (fun t => R t ⊓ V.comap (e t)) (u p) rate (pay p))
    (hr : 0 ≤ rate) (hs : ∀ t ∈ T, Travels (e t) (R t) P ∧ Travels (e t) (R t) Q)
    (a : ℝ) (ha : ∀ t ∈ T, cost ⊤ (R t) ≤ a) :
    volume P - volume Q ≤ (∑ p ∈ s, pay p) +
      (cost P V - cost Q V + 2*a) * (#T * rate) := by
  have h := joined_bound s u pay ht hr P
  unfold cost at h
  rw [← hq] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [← mul_assoc, mul_comm _ (#T : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hr
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht' => ?_
  exact (transport (hs t ht').1 (hs t ht').2 V).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha t ht') (by norm_num)))

/-- A cyclic word system. State P need only be recoverable forwards if the
initial state and the letters so far are known. -/
structure Tape (ι : Type) where
  move : ℕ → Equiv.Perm ι
  word : ℕ → Setoid ι
  empty : word 0 = ⊤
  append : ∀ m n, word (m+n) = word m ⊓ (word n).comap (move m)

def Predicts (W : Tape ι) (P : Setoid ι) : Prop :=
  ∀ m, P ⊓ W.word m ≤ P.comap (W.move m)

def per (W : Tape ι) (P : Setoid ι) (n : ℕ) := cost P (W.word n) / n

theorem Predicts.subadd {W : Tape ι} {P : Setoid ι} (hp : Predicts W P) (m n : ℕ) :
    cost P (W.word (m+n)) ≤ cost P (W.word m) + cost P (W.word n) := by
  rw [W.append,cost_chain]
  have h := condition (hp m) ((W.word n).comap (W.move m))
  rw [shift_cost] at h
  exact add_le_add le_rfl h

theorem Predicts.mult {W : Tape ι} {P : Setoid ι} (hp : Predicts W P) (k n : ℕ) :
    cost P (W.word (n*k)) ≤ k * cost P (W.word n) := by
  induction k with
  | zero => simp [W.empty,cost]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    exact (hp.subadd (n*k) n).trans (add_le_add ih le_rfl)

theorem Predicts.decrease {W : Tape ι} {P : Setoid ι} (hp : Predicts W P)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) : per W P n ≤ per W P m := by
  obtain ⟨k,rfl⟩ := hd
  unfold per
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (hp.mult k m) (by positivity)).trans_eq (by ring)

theorem per_nonneg (W : Tape ι) (P : Setoid ι) (m : ℕ) : 0 ≤ per W P m :=
  div_nonneg (cost_nonneg _ _) (by positivity)

/-- The sum of information losses per letter is paid for by a single letter.
No stationarity approximation is involved. -/
theorem telescope (W : Tape ι) (Z : ℕ → Setoid ι) (J : ℕ → ℕ) (g : ℕ → ℝ) (n : ℕ)
    (hp : ∀ j ≤ n, Predicts W (Z j)) (hj : ∀ j ≤ n, 0 < J j)
    (hd : ∀ j < n, J j ∣ J (j+1))
    (hg : ∀ j < n, g j ≤ per W (Z j) (J j) - per W (Z (j+1)) (J j)) :
    ∑ j ∈ range n, g j ≤ cost ⊤ (W.word 1) := by
  have hv (r : ℕ) (hr : r ≤ n) :
      ∑ j ∈ range r, g j + per W (Z r) (J r) ≤ per W (Z 0) (J 0) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      have h₁ := hg r hr
      have h₂ := (hp (r+1) hr).decrease (hj r (by omega)) (hj (r+1) hr) (hd r hr)
      linarith [ih (by omega)]
  have h₁ := (hp 0 (by omega)).decrease (by decide : 0 < 1) (hj 0 (by omega)) (one_dvd _)
  have h₂ := condition (show Z 0 ≤ ⊤ from le_top) (W.word 1)
  have h₃ : per W (Z 0) 1 = cost (Z 0) (W.word 1) := by simp [per]
  linarith [hv n le_rfl,per_nonneg W (Z n) (J n)]

/-- Normalize a band by its word length. -/
theorem band {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (P Q : Setoid ι) (hq : Q = P ⊓ joint s u) (W : Tape ι) (J : ℕ) (hj : 0 < J)
    (e : τ → Equiv.Perm ι) (R : τ → Setoid ι)
    (ht : ∀ p ∈ s, Test T (fun t => R t ⊓ (W.word J).comap (e t)) (u p) rate (pay p))
    (hr : 0 ≤ rate) (hs : ∀ t ∈ T, Travels (e t) (R t) P ∧ Travels (e t) (R t) Q)
    (a : ℝ) (ha : ∀ t ∈ T, cost ⊤ (R t) ≤ a)
    (g : ℝ) (hb : 0 < #T * rate)
    (hl : (∑ p ∈ s, pay p) + (g * J + 2*a) * (#T * rate) ≤ volume P - volume Q) :
    g ≤ per W P J - per W Q J := by
  have hu := transported_bound s u pay P Q (W.word J) hq e R ht hr hs a ha
  have hle := le_of_mul_le_mul_right (le_of_add_le_add_left (hl.trans hu)) hb
  unfold per
  rw [← sub_div,le_div_iff₀ (by positivity)]
  exact le_of_add_le_add_right hle

theorem cost_of_atom_bound {P : Setoid ι} (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B)
    (good : Finset ι) (hgood : ∀ i : ι, (#{j ∈ good | P i j} : ℝ) ≤ B)
    (hsmall : A ≤ Fintype.card ι) :
    ((good.card) : ℝ) * Real.log (A / B) - Fintype.card ι ≤ cost ⊤ P := by
  have hf (i : ι) : size ⊤ i = Fintype.card ι := by
    simp [size, fiber, show (⊤ : Setoid ι) i = (fun _ => True) from rfl]
  have hk : ∑ i ∈ good, size P i ≤ Fintype.card ι * B := by
    have he : ∑ i ∈ good, size P i = ∑ i, ∑ j ∈ fiber P i, if j ∈ good then (1:ℝ) else 0 := by
      rw [swap P (fun _ j => if j ∈ good then (1:ℝ) else 0)]
      simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter,
        filter_mem_eq_inter, univ_inter, size]
    rw [he,← card_univ,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ (fun i _ => ?_)
    rw [sum_boole]
    have eq : {j ∈ fiber P i | j ∈ good} = {j ∈ good | P i j} := by
      ext
      simp [and_comm]
    rw [eq]
    exact hgood _
  have hx (i : ι) : Real.log (A / B) - size P i / B ≤
      Real.log (size ⊤ i / size (⊤ ⊓ P) i) := by
    rw [top_inf_eq, hf, Real.log_div hA.ne' hB.ne',
      Real.log_div (hA.trans_le hsmall).ne' (size_pos _ _).ne']
    have hh := Real.log_le_sub_one_of_pos (div_pos (size_pos P i) hB)
    rw [Real.log_div (size_pos _ _).ne' hB.ne'] at hh
    linarith [Real.log_le_log hA hsmall]
  rw [cost_eq]
  calc
    _ ≤ ∑ i ∈ good, (Real.log (A / B) - size P i / B) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div]
      exact sub_le_sub_left ((div_le_iff₀ hB).mpr hk) _
    _ ≤ ∑ i ∈ good, Real.log (size ⊤ i / size (⊤ ⊓ P) i) := sum_le_sum fun i _ => hx i
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      exact Real.log_nonneg ((one_le_div (size_pos _ _)).mpr (size_mono inf_le_left i))

theorem cost_pair (P : Setoid ι) {β : Type} (x : ι → α) (y : ι → β) :
    cost P (Setoid.ker (fun i => (x i, y i))) ≤
      cost P (Setoid.ker x) + cost P (Setoid.ker y) := by
  have h : Setoid.ker (fun i => (x i, y i)) = Setoid.ker x ⊓ Setoid.ker y := by
    apply Setoid.ext
    intro i j
    change ((x i, y i) = (x j, y j)) ↔ (x i = x j ∧ y i = y j)
    rw [Prod.mk.injEq]
  rw [h,cost_chain]
  exact add_le_add le_rfl (condition inf_le_left _)

/-- The elementary maximum-entropy estimate for nonnegative integers. -/
theorem cost_nat (P : Setoid ι) (x : ι → ℕ) (M : ℝ) (hm : 0 < M)
    (hx : (∑ i, (x i : ℝ)) ≤ Fintype.card ι * M) :
    cost P (Setoid.ker x) ≤ Fintype.card ι * (Real.log (M+1) + 1) := by
  let r := M / (M+1)
  have hr : 0 < r := div_pos hm (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < M+1)).mpr (by linarith)
  let w : ℕ → ℝ := fun d => r^d * (1-r)
  have hs (m : ℕ) : ∑ d ∈ range m, w d ≤ 1 := by
    have h := geom_sum_mul r m
    unfold w
    rw [← sum_mul]
    nlinarith [pow_nonneg hr.le m]
  obtain ⟨m,hm'⟩ := (Set.finite_range x).bddAbove
  have hz : 1-r = (M+1)⁻¹ := by
    unfold r
    field_simp
    ring
  have hl : -Real.log r ≤ 1/M := by
    rw [← Real.log_inv, show r⁻¹ = 1 + 1/M by unfold r; field_simp]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/M)]
  have ht : cost P (Setoid.ker x) ≤
      ∑ i, avg P i (fun j => Real.log (M+1) + (x j : ℝ) / M) := by
    apply priced P x (fun _ j => Real.log (M+1) + (x j : ℝ) / M)
    intro i
    refine ⟨range (m+1),w,?_,?_,hs _,?_⟩
    · intro j _
      exact mem_range.mpr (Nat.lt_succ_of_le (hm' (Set.mem_range_self j)))
    · intro a _
      exact mul_pos (pow_pos hr _) (sub_pos.mpr hr')
    · intro j _
      unfold w
      rw [Real.log_mul (pow_pos hr _).ne' (sub_pos.mpr hr').ne',Real.log_pow,hz,Real.log_inv]
      have hz' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (x j))
      rw [← mul_div_assoc, mul_one] at hz'
      linarith
  rw [sum_avg,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_div] at ht
  rw [mul_add,mul_one]
  exact ht.trans (add_le_add le_rfl ((div_le_iff₀ hm).mpr hx))

end

end Info
end Bounty

/-!
# The prime sequence on a finite cycle

We mark the one edge where the interval starts over. All conditional
information inequalities then apply to exact permutations of the sample.
The gap and value records account for the wrap by two fixed translations.
The count of equal gaps feeds the entropy lower bound via the Chinese
remainder theorem.
-/

namespace Bounty

open Finset Info ConvexPrimes
namespace Cycle

noncomputable section
open Classical

variable {n : ℕ} [NeZero n] {q : ℕ → ℕ}

/-- The central n origins, sampled cyclically. -/
def shift (n : ℕ) [NeZero n] (t : ℕ) : Equiv.Perm (Fin n) := Equiv.addRight (Fin.ofNat n t)

theorem shift_val (t : ℕ) (i : Fin n) : (shift n t i).val = (i.val+t) % n := by
  change (i + (Fin.ofNat n t)).val = _
  rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]

@[simp] theorem shift_zero (i : Fin n) : shift n 0 i = i := by
  apply Fin.ext
  rw [shift_val,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]

theorem shift_add (m t : ℕ) (i : Fin n) : shift n (m+t) i = shift n t (shift n m i) := by
  apply Fin.ext
  rw [shift_val,shift_val,shift_val,Nat.mod_add_mod,Nat.add_assoc]

def index (i : Fin n) := n + i.val
def v (q : ℕ → ℕ) (i : Fin n) := gap q (index i)
def y (q : ℕ → ℕ) (i : Fin n) := q (index i)
def curv (q : ℕ → ℕ) (i : Fin n) := gap q (index i + 1) - gap q (index i)
def wrap (i : Fin n) := if i.val+1 = n then 1 else 0
def letter (q : ℕ → ℕ) (i : Fin n) := (curv q i, wrap i)

def word (q : ℕ → ℕ) (n : ℕ) [NeZero n] (m : ℕ) : Setoid (Fin n) :=
  joint (range m) (fun t i => letter q (shift n t i))

theorem word_iff {m : ℕ} {i j : Fin n} :
    word q n m i j ↔ ∀ t < m, letter q (shift n t i) = letter q (shift n t j) := by
  rw [word,joint_iff]
  simp only [mem_range]

def tape (q : ℕ → ℕ) (n : ℕ) [NeZero n] : Tape (Fin n) where
  move := shift n
  word := word q n
  empty := by simp [word,joint]
  append := by
    intro m k
    apply Setoid.ext
    intro i j
    change word q n (m+k) i j ↔ word q n m i j ∧ word q n k (shift n m i) (shift n m j)
    rw [word_iff,word_iff,word_iff]
    constructor
    · intro h
      exact ⟨fun t ht => h t (by omega),fun t ht => by
        simpa only [shift_add m] using h (m+t) (by omega)⟩
    · rintro ⟨hl,hr⟩ t ht
      by_cases h : t < m
      · exact hl t h
      · rw [show t = m + (t-m) by omega,shift_add,shift_add]
        exact hr _ (by omega)

theorem tape_one (q : ℕ → ℕ) (n : ℕ) [NeZero n] :
    (tape q n).word 1 = Setoid.ker (letter q) := by
  apply Setoid.ext
  intro i j
  change word q n 1 i j ↔ letter q i = letter q j
  rw [word_iff]
  simp

theorem evolves (h : Valid q) (i : Fin n) :
    (v q (shift n 1 i) : ℤ) = v q i + (curv q i : ℤ) -
      (wrap i : ℤ) * ((gap q (n+n) : ℤ) - gap q n) ∧
    (y q (shift n 1 i) : ℤ) = y q i + (v q i : ℤ) -
      (wrap i : ℤ) * ((q (n+n) : ℤ) - q n) := by
  have ha : (gap q (index i) : ℤ) + curv q i = gap q (index i+1) := by
    unfold curv
    rw [Int.natCast_sub (h.2 _).2]
    ring
  have hb : (q (index i) : ℤ) + gap q (index i) = q (index i+1) := by
    rw [h.step, Nat.cast_add]
  unfold y v
  rw [ha,hb]
  unfold index wrap
  rw [shift_val, Nat.add_assoc n i.val 1]
  split
  · next he => rw [he,Nat.mod_self]; simp
  · next he => rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n)]; simp

def acc (f : Fin n → ℕ) (t : ℕ) (i : Fin n) := ∑ r ∈ range t, f (shift n r i)
def twice (f : Fin n → ℕ) (t : ℕ) (i : Fin n) := ∑ r ∈ range t, acc f r i
def recd (q : ℕ → ℕ) (t : ℕ) (i : Fin n) :=
  ((acc (curv q) t i,acc wrap t i),(twice (curv q) t i,twice wrap t i))

abbrev record (q : ℕ → ℕ) (n : ℕ) [NeZero n] (t : ℕ) := Setoid.ker (recd q t (n := n))

theorem word_record (q : ℕ → ℕ) (n : ℕ) [NeZero n] (t : ℕ) :
    (tape q n).word t ≤ record q n t := by
  apply Setoid.le_def.mpr
  intro i j h
  have hw := word_iff.mp h
  have hacc (m : ℕ) (hm : m ≤ t) :
      acc (curv q) m i = acc (curv q) m j ∧ acc wrap m i = acc wrap m j := by
    constructor
    · exact sum_congr rfl fun k hk => congrArg Prod.fst (hw k ((mem_range.mp hk).trans_le hm))
    · exact sum_congr rfl fun k hk => congrArg Prod.snd (hw k ((mem_range.mp hk).trans_le hm))
  change recd q t i = recd q t j
  refine Prod.ext (Prod.ext (hacc t le_rfl).1 (hacc t le_rfl).2) (Prod.ext ?_ ?_)
  · exact sum_congr rfl fun k hk => (hacc k (mem_range.mp hk).le).1
  · exact sum_congr rfl fun k hk => (hacc k (mem_range.mp hk).le).2

def jumpV (q : ℕ → ℕ) (n : ℕ) := (gap q (n+n) : ℤ) - gap q n
def jumpY (q : ℕ → ℕ) (n : ℕ) := (q (n+n) : ℤ) - q n

theorem affine (h : Valid q) (t : ℕ) (i : Fin n) :
    (v q (shift n t i) : ℤ) = v q i + (acc (curv q) t i : ℤ) -
      (acc wrap t i : ℤ) * jumpV q n ∧
    (y q (shift n t i) : ℤ) = y q i + (t : ℤ)*v q i + twice (curv q) t i -
      (acc wrap t i : ℤ) * jumpY q n - (twice wrap t i : ℤ)*jumpV q n := by
  induction t with
  | zero => simp [acc,twice]
  | succ t ih =>
    rw [shift_add, (evolves h _).1,(evolves h _).2,ih.2,ih.1]
    have hu (f : Fin n → ℕ) : acc f (t+1) i = acc f t i + f (shift n t i) :=
      sum_range_succ _ _
    have hv (f : Fin n → ℕ) : twice f (t+1) i = twice f t i + acc f t i :=
      sum_range_succ _ _
    rw [hu,hu,hv,hv]
    unfold jumpV jumpY
    push_cast
    constructor <;> ring

theorem difference (h : Valid q) (p t : ℕ) {i j : Fin n} (hr : record q n t i j) :
    (v q (shift n t j) : ZMod p) - v q (shift n t i) = (v q j : ZMod p) - v q i ∧
    (y q (shift n t j) : ZMod p) - y q (shift n t i) =
      (y q j : ZMod p) - y q i + (t : ZMod p) * ((v q j : ZMod p) - v q i) := by
  change recd q t i = recd q t j at hr
  simp only [recd,Prod.mk.injEq] at hr
  have hs : (v q (shift n t j) : ℤ) - v q (shift n t i) = (v q j : ℤ) - v q i := by
    rw [(affine h t i).1,(affine h t j).1,hr.1.1,hr.1.2]
    ring
  have hu : (y q (shift n t j) : ℤ) - y q (shift n t i) =
      (y q j : ℤ) - y q i + (t : ℤ) * ((v q j : ℤ) - v q i) := by
    rw [(affine h t i).2,(affine h t j).2,hr.2.1,hr.1.2,hr.2.2]
    ring
  constructor
  · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hs
  · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hu

def state (q : ℕ → ℕ) (p : ℕ) (i : Fin n) := (v q i % p, y q i % p)

def states (q : ℕ → ℕ) (n : ℕ) [NeZero n] (s : Finset ℕ) : Setoid (Fin n) :=
  joint s (state q)

omit [NeZero n] in
theorem state_iff {p : ℕ} {i j : Fin n} :
    state q p i = state q p j ↔
      (v q i : ZMod p) = v q j ∧ (y q i : ZMod p) = y q j := by
  simp only [state,Prod.mk.injEq,ZMod.natCast_eq_natCast_iff]
  exact Iff.rfl

theorem shifted_state (h : Valid q) (p t : ℕ) {i j : Fin n} (hr : record q n t i j) :
    state q p i = state q p j ↔ state q p (shift n t i) = state q p (shift n t j) := by
  rw [state_iff,state_iff]
  have hd := difference h p t hr
  constructor
  · rintro ⟨hv,hy⟩
    rw [hv,hy,sub_self,sub_self,mul_zero,add_zero] at hd
    exact ⟨(sub_eq_zero.mp hd.1).symm,(sub_eq_zero.mp hd.2).symm⟩
  · rintro ⟨hv,hy⟩
    rw [hv,hy,sub_self,sub_self] at hd
    have he := sub_eq_zero.mp hd.1.symm
    rw [he,sub_self,mul_zero,add_zero] at hd
    exact ⟨he.symm,(sub_eq_zero.mp hd.2.symm).symm⟩

theorem travels (h : Valid q) (s : Finset ℕ) (t : ℕ) :
    Travels (shift n t) (record q n t) (states q n s) := by
  apply Setoid.ext
  intro i j
  change (states q n s i j ∧ record q n t i j) ↔
    (states q n s (shift n t i) (shift n t j) ∧ record q n t i j)
  unfold states
  rw [joint_iff,joint_iff]
  exact and_congr_left fun hr => forall_congr' fun p => forall_congr' fun _ =>
    shifted_state h p t hr

theorem predicts (h : Valid q) (s : Finset ℕ) :
    Predicts (tape q n) (states q n s) := by
  intro m
  have tr := travels (n := n) h s m
  exact le_trans (inf_le_inf_left _ (word_record q n m)) (tr.trans_le inf_le_left)

theorem join_states (q : ℕ → ℕ) (n : ℕ) [NeZero n] (s r : Finset ℕ) :
    states q n (s ∪ r) = states q n s ⊓ joint r (state q) := by
  unfold states joint
  rw [inf_union]

def observation (q : ℕ → ℕ) (n : ℕ) [NeZero n] (J t : ℕ) : Setoid (Fin n) :=
  record q n t ⊓ ((tape q n).word J).comap (shift n t)

/-- Counterfactual translation of the ordinate after a candidate changes
both the starting gap and the starting value. -/
def Reject (q : ℕ → ℕ) (p J t : ℕ) (i : Fin n) (z : ℕ × ℕ) : Prop :=
  ∃ a < J, (y q (shift n (t+a) i) : ZMod p) +
    ((z.2 : ZMod p) - y q i) + ((t+a : ℕ) : ZMod p) * ((z.1 : ZMod p) - v q i) = 0

def hit (q : ℕ → ℕ) (p J t : ℕ) (i j : Fin n) : ℝ :=
  if Reject q p J t i (state q p j) then 1 else 0

theorem excluded (h : Valid q) {p : ℕ} (hp : p.Prime) (hpn : p < n) (J t : ℕ) :
    Excludes (observation q n J t) (Setoid.ker (state q p)) (hit q p J t) := by
  intro i j
  unfold hit
  split
  case isFalse =>
    exact ⟨zero_le_one, fun _ _ _ => le_rfl⟩
  case isTrue hbad =>
    refine ⟨le_rfl, fun k hk hkj => False.elim ?_⟩
    obtain ⟨a,ha,hz⟩ := hbad
    change state q p k = state q p j at hkj
    rw [← hkj] at hz
    simp only [state,ZMod.natCast_mod] at hz
    have ht := difference h p t (i := i) (j := k) hk.1
    have hw : word q n J (shift n t i) (shift n t k) := hk.2
    have hs : word q n a (shift n t i) (shift n t k) :=
      word_iff.mpr fun r hr => word_iff.mp hw r (hr.trans ha)
    have hu := (difference h p a (Setoid.le_def.mp (word_record q n a) hs)).2
    rw [ht.2,ht.1,← shift_add,← shift_add] at hu
    have hzero : (y q (shift n (t+a) k) : ZMod p) = 0 := by
      push_cast at hz
      linear_combination hu + hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have he := (Nat.prime_dvd_prime_iff_eq hp (h.2 (index (shift n (t+a) k))).1).mp hd
    have hi : n ≤ index (shift n (t+a) k) := Nat.le_add_right _ _
    have hl : index (shift n (t+a) k) ≤ q (index (shift n (t+a) k)) := h.1.id_le _
    omega

omit [NeZero n] in
theorem curv_cost (h : Valid q) {C : ℕ} (hd : gap q (n+n) ≤ C*n) :
    ∑ i : Fin n, curv q i ≤ n*C := by
  have hm : Monotone (fun k => gap q (n+k)) :=
    h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
  have he := Fin.sum_univ_eq_sum_range (fun i => gap q (n+i+1) - gap q (n+i)) n
  simp only [Nat.add_assoc] at he
  unfold curv index
  simp only [Nat.add_assoc]
  rw [he, sum_range_tsub hm]
  rw [Nat.mul_comm]
  exact (Nat.sub_le _ _).trans hd

theorem wrap_cost (n : ℕ) {C : ℕ} (hc : 0 < C) :
    ∑ i : Fin n, wrap i ≤ n*C := by
  calc
    _ ≤ ∑ _ : Fin n, C := by
      apply sum_le_sum
      intro i _
      unfold wrap
      split <;> omega
    _ = _ := by simp

omit [NeZero n] in
theorem cast_cost (f : Fin n → ℕ) (M : ℕ) (hm : 0 < M) (hf : ∑ i, f i ≤ n*M) :
    cost ⊤ (Setoid.ker f) ≤ (n : ℝ) * (Real.log (M+1 : ℝ) + 1) := by
  have h := cost_nat ⊤ f M (by positivity) (by
    rw [Fintype.card_fin]
    exact_mod_cast hf)
  rwa [Fintype.card_fin] at h

theorem letter_cost (h : Valid q) {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) :
    cost ⊤ ((tape q n).word 1) ≤ (n : ℝ) * (2*(Real.log (C+1 : ℝ)+1)) := by
  rw [tape_one]
  refine (cost_pair ⊤ (curv q) wrap).trans ?_
  have h₁ := cast_cost _ C hc (curv_cost h hd)
  have h₂ := cast_cost _ C hc (wrap_cost n hc)
  linarith

theorem accum_total (f : Fin n → ℕ) (t : ℕ) :
    ∑ i, acc f t i = t * ∑ i, f i := by
  unfold acc
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_range, smul_eq_mul]

theorem records_one (f : Fin n → ℕ) {B C t : ℕ} (ht : t < B) (hc : 0 < C)
    (hf : ∑ i, f i ≤ n*C) :
    cost ⊤ (Setoid.ker (acc f t)) ≤ (n : ℝ) * (Real.log ((B:ℝ)^2*C+1)+1) ∧
    cost ⊤ (Setoid.ker (twice f t)) ≤ (n : ℝ) * (Real.log ((B:ℝ)^2*C+1)+1) := by
  have hb : 0 < B := by omega
  have hu (m : ℕ) (hm : m ≤ B) : ∑ i, acc f m i ≤ B * (n*C) := by
    rw [accum_total]
    exact Nat.mul_le_mul hm hf
  have he : B * (B * (n*C)) = n * (B^2 * C) := by ring
  have hl : ∑ i, acc f t i ≤ n * (B^2*C) := by
    rw [← he]
    exact (hu t ht.le).trans (Nat.le_mul_of_pos_left _ hb)
  have hh : ∑ i, twice f t i ≤ n * (B^2*C) := by
    unfold twice
    rw [sum_comm,← he]
    refine (sum_le_card_nsmul (range t) _ (B * (n*C))
      (fun m hm => hu m ((mem_range.mp hm).trans ht).le)).trans ?_
    rw [card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht.le
  have hM : 0 < B^2*C := by positivity
  have h₁ := cast_cost _ _ hM hl
  have h₂ := cast_cost _ _ hM hh
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem record_cost (h : Valid q) {B C t : ℕ} (ht : t < B) (hc : 0 < C)
    (hd : gap q (n+n) ≤ C*n) :
    cost ⊤ (record q n t) ≤ (n : ℝ) * (4*(Real.log ((B:ℝ)^2*C+1)+1)) := by
  have h₁ := records_one _ ht hc (curv_cost h hd)
  have h₂ := records_one _ ht hc (wrap_cost n hc)
  let u := fun i : Fin n => (acc (curv q) t i,acc wrap t i)
  let w := fun i : Fin n => (twice (curv q) t i,twice wrap t i)
  refine (cost_pair ⊤ u w).trans ?_
  have ha : cost ⊤ (Setoid.ker u) ≤ _ := (cost_pair ⊤ (acc (curv q) t) (acc wrap t)).trans
    (add_le_add h₁.1 h₂.1)
  have hb : cost ⊤ (Setoid.ker w) ≤ _ := (cost_pair ⊤ (twice (curv q) t) (twice wrap t)).trans
    (add_le_add h₁.2 h₂.2)
  linarith

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

def primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

theorem mod_pos {s : Finset ℕ} (hs : primes s) : 0 < modulus s :=
  prod_pos (fun p hp => (hs p hp).pos)

theorem crt {a b : ℕ} (s : Finset ℕ) (hs : primes s) :
    a ≡ b [MOD modulus s] ↔ ∀ p ∈ s, a ≡ b [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp [modulus,Nat.ModEq,Nat.mod_one]
  | @insert p t hp ih =>
    have ht : primes t := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (modulus t) :=
      Nat.Coprime.prod_right (fun r hr => (Nat.coprime_primes
        (hs p (mem_insert_self _ _)) (ht r hr)).mpr (by rintro rfl; contradiction))
    rw [show modulus (insert p t) = p * modulus t from prod_insert hp,
      ← Nat.modEq_and_modEq_iff_modEq_mul hcop,ih ht,forall_mem_insert]

theorem state_mod (s : Finset ℕ) (hs : primes s) {i j : Fin n} :
    states q n s i j ↔ v q i ≡ v q j [MOD modulus s] ∧
      y q i ≡ y q j [MOD modulus s] := by
  rw [states,joint_iff,crt _ hs,crt _ hs]
  simp only [state, Prod.mk.injEq,Nat.ModEq,forall_and]

theorem states_cost (s : Finset ℕ) (hs : primes s) :
    cost ⊤ (states q n s) ≤ (n : ℝ) * (2 * Real.log (modulus s)) := by
  have heq : states q n s = Setoid.ker (state q (modulus s)) := by
    apply Setoid.ext
    intro i j
    rw [state_mod s hs]
    change _ ↔ state q (modulus s) i = state q (modulus s) j
    simp only [state,Prod.mk.injEq,Nat.ModEq]
  rw [heq]
  let t := range (modulus s) ×ˢ range (modulus s)
  have hm := mod_pos hs
  have ha (i : Fin n) : state q (modulus s) i ∈ t := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hm)⟩
  have hb : (#t : ℝ) ≤ (modulus s : ℝ)^2 := by simp [t,sq]
  have hh := card_cost ⊤ _ t ha _ (by positivity : (0:ℝ) < (modulus s : ℝ)^2) hb
  rw [Fintype.card_fin,Real.log_pow,Nat.cast_ofNat] at hh
  exact hh

omit [NeZero n] in
theorem card_steps (I : Finset (Fin n)) (q : ℕ → ℕ) (d : ℕ) :
    #{i ∈ I | v q i = d} ≤ reps q (n+n) d := by
  refine card_le_card_of_injOn index ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left i.isLt n),(mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Fin.ext (Nat.add_left_cancel hij)

def kept (q : ℕ → ℕ) (n K : ℕ) : Finset (Fin n) := {i : Fin n | reps q (n+n) (v q i) ≤ 16*K}

omit [NeZero n] in
theorem kept_card (h : Valid q) {K : ℕ} (hk : 0 < K) :
    n ≤ #(kept q n K) + (gap q (n+n) / K)*16 := by
  let s := steps q (n+n)
  let I : Finset (Fin n) := {i : Fin n | ¬ reps q (n+n) (v q i) ≤ 16*K}
  have hmap (i : Fin n) (_hi : i ∈ I) : v q i ∈ s :=
    mem_image.mpr ⟨index i,mem_range.mpr (Nat.add_lt_add_left i.isLt n),rfl⟩
  have heq : ∑ d ∈ s, #{i ∈ I | v q i = d} = #I := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hmap]
  have hl (d : ℕ) (_hd : d ∈ s) :
      #{i ∈ I | v q i = d} + 2 * min (reps q (n+n) d) (8*K) ≤ 2 * reps q (n+n) d := by
    by_cases hd : reps q (n+n) d ≤ 16*K
    · have he : {i ∈ I | v q i = d} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hm,hi⟩ := mem_filter.mp hi
        exact (mem_filter.mp hm).2 (by rwa [hi])
      rw [he,card_empty]
      omega
    · have := card_steps I q d
      omega
  have hu := sum_le_sum hl
  rw [sum_add_distrib, heq, ← mul_sum, ← mul_sum, show s = steps q (n+n) from rfl,
    reps_sum] at hu
  change #I + 2*capped q (n+n) K ≤ _ at hu
  have hc : #(kept q n K) + #I = n := by
    simpa only [Fintype.card_fin,card_univ,kept,I] using
      (card_filter_add_card_filter_not (s := univ) (fun i : Fin n =>
        reps q (n+n) (v q i) ≤ 16*K))
  have ht := h.cap_tail (n+n) hk
  omega

theorem kept_fiber (q : ℕ → ℕ) (n K d : ℕ) :
    #{i ∈ kept q n K | v q i = d} ≤ 16*K := by
  by_cases h : {i ∈ kept q n K | v q i = d}.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hm,hi⟩ := mem_filter.mp hi
    exact (card_steps _ _ _).trans (by rw [← hi]; exact (mem_filter.mp hm).2)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem kept_atom (h : Valid q) (s : Finset ℕ) (hs : primes s)
    (K C : ℕ) (hd : gap q (n+n) ≤ C*n) (i : Fin n) :
    #{j ∈ kept q n K | states q n s i j} ≤ (C*n/modulus s+1) * (16*K) := by
  let I : Finset (Fin n) := {j ∈ kept q n K | states q n s i j}
  let r := C*n/modulus s+1
  let x := fun j : Fin n => v q j / modulus s
  have hmap (j : Fin n) (_hj : j ∈ I) : x j ∈ range r := by
    have hv : v q j ≤ C*n :=
      (h.gap_mono (Nat.add_le_add_left j.isLt.le n)).trans hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hv))
  have he : ∑ a ∈ range r, #{j ∈ I | x j = a} = #I := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hmap]
  have hb (a : ℕ) (_ha : a ∈ range r) : #{j ∈ I | x j = a} ≤ 16*K := by
    refine le_trans (card_le_card ?_) (kept_fiber q n K (v q i % modulus s + modulus s * a))
    intro j hj
    obtain ⟨hij,hj⟩ := mem_filter.mp hj
    obtain ⟨hj',hr⟩ := mem_filter.mp hij
    have hm : v q i % modulus s = v q j % modulus s := ((state_mod s hs).mp hr).1
    exact mem_filter.mpr ⟨hj',by rw [hm,← hj]; exact (Nat.mod_add_div _ _).symm⟩
  rw [show {j ∈ kept q n K | states q n s i j} = I from rfl,← he]
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul (range r) _ _ hb

def loss (C : ℕ) : ℝ := Real.log (((C:ℝ)+1)*(16*(1600*C))) + 1

theorem low_cost (h : Valid q) (s : Finset ℕ) (hs : primes s)
    {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) (hm : modulus s ≤ n) :
    (n:ℝ) * (99/100 * Real.log (modulus s) - loss C) ≤ cost ⊤ (states q n s) := by
  let K := 1600*C
  let g := kept q n K
  have hp : 0 < n := NeZero.pos n
  have hk : 0 < K := by unfold K; omega
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hP : 0 < (modulus s : ℝ) := by exact_mod_cast mod_pos hs
  have hgc : (99/100:ℝ) * n ≤ #g := by
    have h₁ : n ≤ #g + gap q (n+n) / K * 16 := kept_card h hk
    have h₂ := (Nat.div_mul_le_self (gap q (n+n)) K).trans hd
    have h₃ : gap q (n+n) / K * 1600 ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ hc
      rw [Nat.mul_assoc, Nat.mul_comm n]
      exact h₂
    have h₄ : 99*n ≤ 100 * #g := by omega
    have h₅ : (99:ℝ)*n ≤ 100*#g := by exact_mod_cast h₄
    linarith
  let L := ((C:ℝ)+1)*(16*K)
  let A := (n : ℝ)*L / (modulus s)
  have hl : 0 < L := by unfold L; positivity
  have hl' : 1 ≤ L := by
    have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
    unfold L
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have ha : 0 < A := by unfold A; positivity
  have hb (i : Fin n) : (#{j ∈ g | states q n s i j} : ℝ) ≤ A := by
    refine (Nat.cast_le.mpr (kept_atom h s hs K C hd i)).trans ?_
    push_cast
    have hh : (↑(C*n / modulus s) : ℝ) ≤ (C:ℝ)*n/modulus s := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := C*n) (n := modulus s))
    have h₁ : (1:ℝ) ≤ (n:ℝ) / modulus s := (one_le_div hP).mpr (by exact_mod_cast hm)
    refine (mul_le_mul_of_nonneg_right (add_le_add hh h₁) (by positivity : (0:ℝ) ≤ 16*K)).trans_eq ?_
    unfold A L
    ring
  have ht := cost_of_atom_bound (P := states q n s) n A (by positivity) ha g hb (by simp)
  rw [Fintype.card_fin] at ht
  have hz : Real.log ((n:ℝ)/A) = Real.log (modulus s) - Real.log L := by
    rw [Real.log_div (by positivity) ha.ne']
    unfold A
    rw [Real.log_div (by positivity) hP.ne',Real.log_mul (by positivity) hl.ne']
    ring
  rw [hz] at ht
  have hg : (#g:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using g.card_le_univ)
  have hloss : loss C = Real.log L + 1 := by unfold L K loss; push_cast; rfl
  rw [hloss]
  linarith [mul_le_mul_of_nonneg_right hgc (Real.log_natCast_nonneg (modulus s)),
    mul_le_mul_of_nonneg_right hg (Real.log_nonneg hl')]

theorem incremental (h : Valid q) (s r : Finset ℕ) (hs : primes s) (hr : primes r)
    {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) (hm : modulus r ≤ n) :
    (n:ℝ) * (99/100 * Real.log (modulus r) - loss C - 2 * Real.log (modulus s)) ≤
      volume (states q n s) - volume (states q n (s ∪ r)) := by
  have h₁ := low_cost h r hr hc hd hm
  have h₂ := states_cost (q := q) (n := n) s hs
  have hv : volume (states q n (s ∪ r)) ≤ volume (states q n r) := by
    rw [join_states]
    exact volume_mono inf_le_right
  unfold cost at h₁ h₂
  rw [top_inf_eq] at h₁ h₂
  linarith

end

end Cycle
end Bounty

/-!
# Counting misses in a prime band

The central sample is cyclic for the information calculation. The predicate
`BlockHit` is stated on the ordinary path, and the price charges every
boundary index in full. A single arithmetic bound on the number of
exceptional prime-index pairs suffices for the entropy argument.
-/

namespace Bounty

open Finset Info ConvexPrimes Bounty.Cycle
namespace Bands

noncomputable section
open Classical

variable {n : ℕ} [NeZero n] {q : ℕ → ℕ}

/-- Tests using ordinary, unwrapped indices. A hit is a zero of the
affine translate of the integer path. -/
def BlockHit (q : ℕ → ℕ) (p J i t : ℕ) (z : ℕ × ℕ) : Prop :=
  ∃ a < J, (q (i+(t+a)) : ZMod p) + ((z.2 : ZMod p) - q i) +
    ((t+a : ℕ) : ZMod p) * ((z.1 : ZMod p) - gap q i) = 0

def trials (q : ℕ → ℕ) (p B J i : ℕ) (z : ℕ × ℕ) :=
  #{t ∈ range B | BlockHit q p J i t z}

def pool (p : ℕ) := range p ×ˢ range p

def poor (q : ℕ → ℕ) (p B J : ℕ) (i : Fin n) :=
  {z ∈ pool p | ¬ (i.val+B+J ≤ n ∧ B*J ≤ 2*p*trials q p B J (index i) z)}

def price (q : ℕ → ℕ) (n B J p : ℕ) :=
  ∑ i : Fin n, Real.log (2 * (1 + (#(poor q p B J i) : ℝ)))

def fee (Y B J : ℕ) := 4 * (Y:ℝ) * Real.log Y / (B * (J:ℝ))

theorem hit_eq {p B J : ℕ} (i j : Fin n) (hi : i.val+B+J ≤ n) :
    (∑ t ∈ range B, hit q p J t i j) = (trials q p B J (index i) (state q p j) : ℝ) := by
  unfold trials
  rw [← sum_boole]
  refine sum_congr rfl fun t ht => ?_
  have hlt := mem_range.mp ht
  have he (a : ℕ) (ha : a < J) : y q (shift n (t+a) i) = q (index i + (t+a)) := by
    unfold y index
    rw [shift_val,Nat.mod_eq_of_lt (by omega : i.val+(t+a) < n),Nat.add_assoc]
  have iff : Reject q p J t i (state q p j) ↔ BlockHit q p J (index i) t (state q p j) := by
    unfold Reject BlockHit
    exact exists_congr fun a => and_congr_right fun ha => by rw [he a ha]; rfl
  unfold hit
  simp only [iff]

theorem fee_nonneg {Y B J : ℕ} : 0 ≤ fee Y B J :=
  div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by positivity)

theorem pass_fee {p B J Y r : ℕ} (hp : p.Prime) (hpy : p ≤ Y)
    (hb : 0 < B) (hj : 0 < J) (hr : B*J ≤ 2*p*r) :
    Real.log ((Y:ℝ)^2) ≤ r * fee Y B J := by
  have hx : (B:ℝ)*J ≤ 2*Y*(r:ℝ) := by
    exact_mod_cast hr.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hpy))
  have hy := (show 0 < Y from hp.pos.trans_le hpy)
  rw [fee,Real.log_pow,Nat.cast_ofNat,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hx (Real.log_natCast_nonneg Y)]

theorem prime_test (h : Valid q) {p B J Y : ℕ} (hp : p.Prime) (hy : p ≤ Y)
    (hpn : p < n) (hb : 0 < B) (hj : 0 < J) :
    Test (range B) (observation q n J) (state q p) (fee Y B J) (price q n B J p) := by
  refine ⟨pool p, (Y:ℝ)^2, poor q p B J, (fun i => 1 + (#(poor q p B J i) : ℝ)),
    hit q p J, ?_,?_,?_,?_,?_,le_rfl,?_,?_,?_⟩
  · intro i
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  · have := hp.pos.trans_le hy
    positivity
  · rw [pool,card_product,card_range,Nat.cast_mul,sq]
    exact_mod_cast Nat.mul_le_mul hy hy
  · intro i
    exact le_add_of_nonneg_right (by positivity)
  · intro i
    exact le_add_of_nonneg_left (by norm_num)
  · exact fun t _ => excluded h hp hpn J t
  · intro t ht i j
    unfold hit
    split <;> norm_num
  · intro i j hout
    have hw : state q p j ∈ pool p :=
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    have he := not_not.mp (fun hn => hout (mem_filter.mpr ⟨hw,hn⟩))
    rw [hit_eq (p := p) (J := J) i j he.1]
    exact pass_fee hp hy hb hj he.2

def gain (n Y : ℕ) : ℝ := (n:ℝ) / (1000 * Real.log Y)
def overhead (B C : ℕ) : ℝ := Real.log ((B:ℝ)^2*C+1)+1

omit [NeZero n] in
theorem price_arithmetic {B J Y C : ℕ} (hb : 0 < B) (hj : 0 < J) (hy : 1 < Y)
    (ho : 32000 * overhead B C * Real.log Y ≤ J) :
    (gain n Y * (J:ℝ) + 2*((n:ℝ)*(4*overhead B C))) *
      ((#(range B):ℝ)*fee Y B J) ≤ n * (Y:ℝ) / 200 := by
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  have hx : 0 < (Y:ℝ) := by positivity
  rw [card_range,fee,gain]
  have hh : (n:ℝ)/(1000*Real.log Y)*J * ((B:ℝ)*(4*Y*Real.log Y/(B*(J:ℝ)))) =
      (n:ℝ)*Y/250 := by
    field_simp
    ring
  rw [add_mul,hh]
  have h₀ : 2*((n:ℝ)*(4*overhead B C)) * (B*(4*Y*Real.log Y/(B*(J:ℝ)))) ≤
      (n:ℝ)*Y/1000 := by
    rw [← mul_div_assoc,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left ho
      (show (0:ℝ) ≤ n * (Y:ℝ) * B by positivity)]
  linarith

/-- The local statement in the units used in the information argument. -/
def Quota (q : ℕ → ℕ) (n B J : ℕ) (s : Finset ℕ) : Prop :=
  (∑ p ∈ s, price q n B J p) ≤ (n:ℝ) * (95/100 * Real.log (modulus s))

structure Scale (n C : ℕ) (past s : Finset ℕ) (Y B J : ℕ) : Prop where
  old : primes past
  new : primes s
  within : ∀ p ∈ s, p ≤ Y
  lower : 1 < Y
  upper : Y < n
  bpos : 0 < B
  jpos : 0 < J
  modulus_le : modulus s ≤ n
  mass : (Y:ℝ)/4 ≤ Real.log (modulus s)
  previous : loss C + 2 * Real.log (modulus past) ≤ (1/100:ℝ) * Real.log (modulus s)
  small : 32000 * overhead B C * Real.log Y ≤ J

theorem band_gain (h : Valid q) {C Y B J : ℕ} {past s : Finset ℕ}
    (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (sc : Scale n C past s Y B J) (hlocal : Quota q n B J s) :
    gain n Y ≤ per (tape q n) (states q n past) J -
      per (tape q n) (states q n (past ∪ s)) J := by
  refine Info.band (T := range B) (rate := fee Y B J) s (state q) (price q n B J)
    _ _ (join_states q n past s) _ _ sc.jpos (shift n) (record q n)
    (fun p hp => prime_test h (sc.new p hp) (sc.within p hp)
      ((sc.within p hp).trans_lt sc.upper) sc.bpos sc.jpos)
    fee_nonneg (fun t _ => ⟨travels h _ t,travels h _ t⟩) ((n:ℝ)*(4*overhead B C))
    (fun t ht => record_cost h (mem_range.mp ht) hc hd) _ ?_ ?_
  · rw [fee,card_range]
    have hh : 0 < Real.log Y := Real.log_pos (by exact_mod_cast sc.lower)
    have h₁ := sc.bpos
    have h₂ := sc.jpos
    have h₃ := sc.lower
    positivity
  · have h₁ := incremental h past s sc.old sc.new hc hd sc.modulus_le
    have h₂ := price_arithmetic (n := n) sc.bpos sc.jpos sc.lower sc.small
    unfold Quota at hlocal
    have h₃ := mul_le_mul_of_nonneg_left sc.previous (Nat.cast_nonneg (α := ℝ) n)
    have h₄ := mul_le_mul_of_nonneg_left sc.mass (Nat.cast_nonneg (α := ℝ) n)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) Y)]

def earlier (S : ℕ → Finset ℕ) (j : ℕ) := (range j).biUnion S
def allowance (C : ℕ) : ℝ := 2 * (Real.log (C+1 : ℝ)+1)

theorem earlier_succ (S : ℕ → Finset ℕ) (j : ℕ) :
    earlier S (j+1) = earlier S j ∪ S j := by
  simp only [earlier,range_add_one,biUnion_insert,union_comm]

theorem bound (h : Valid q) {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (S : ℕ → Finset ℕ) (Y B J : ℕ → ℕ) (r : ℕ)
    (hJ : ∀ j ≤ r, 0 < J j) (hdiv : ∀ j < r, J j ∣ J (j+1))
    (sc : ∀ j < r, Scale n C (earlier S j) (S j) (Y j) (B j) (J j))
    (hl : ∀ j < r, Quota q n (B j) (J j) (S j)) :
    (∑ j ∈ range r, 1 / (1000 * Real.log (Y j))) ≤ allowance C := by
  have hz := telescope (tape q n) (fun j => states q n (earlier S j)) J
    (fun j => gain n (Y j)) r (fun _ _ => predicts h _) hJ hdiv (by
      intro j hj
      rw [earlier_succ]
      exact band_gain h hc hd (sc j hj) (hl j hj))
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  simp only [← mul_div_assoc, mul_one]
  exact hz.trans (letter_cost h hc hd)

/- A purely arithmetical sufficient condition for the quota. -/
def Few (q : ℕ → ℕ) (B J p : ℕ) (i : Fin n) : Prop :=
  (1 : ℝ) + #(poor q p B J i) ≤ (p : ℝ) ^ (92/100 : ℝ)

def failures (q : ℕ → ℕ) (n B J p : ℕ) :=
  #{i ∈ (univ : Finset (Fin n)) | ¬ Few q B J p i}

omit [NeZero n] in
theorem poor_le (q : ℕ → ℕ) (B J p : ℕ) (i : Fin n) : #(poor q p B J i) ≤ p^2 := by
  apply (card_filter_le _ _).trans
  simp [pool,sq]

omit [NeZero n] in
theorem price_le (q : ℕ → ℕ) (B J p : ℕ) (hp : p.Prime)
    (hbig : 100 * Real.log 2 ≤ Real.log p) :
    price q n B J p ≤ (n:ℝ)*(93/100*Real.log p) +
      failures q n B J p * (2*Real.log p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlo := Real.log_natCast_nonneg p
  have hi (i : Fin n) : Real.log (2 * (1 + (#(poor q p B J i) : ℝ))) ≤
      93/100 * Real.log p + if ¬Few q B J p i then 2*Real.log p else 0 := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    split
    · have hle : (1:ℝ) + #(poor q p B J i) ≤ 2*(p:ℝ)^2 := by
        have h₁ : (#(poor q p B J i):ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast poor_le q B J p i
        have h₂ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
        nlinarith
      have hh := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hh
      linarith
    · next hf =>
        have he : (1:ℝ) + #(poor q p B J i) ≤ (p:ℝ) ^ (92/100 : ℝ) := not_not.mp hf
        have hh := Real.log_le_log (by positivity) he
        rw [Real.log_rpow hp'] at hh
        linarith
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  exact le_rfl

omit [NeZero n] in
theorem quota_of_counts (q : ℕ → ℕ) (B J Y : ℕ) (s : Finset ℕ)
    (hs : primes s) (hh : ∀ p ∈ s, 100 * Real.log 2 ≤ Real.log p)
    (hl : ∀ p ∈ s, Real.log Y ≤ 2 * Real.log p)
    (hu : ∀ p ∈ s, p ≤ Y)
    (hf : 200 * (∑ p ∈ s, failures q n B J p) ≤ n * #s) :
    Quota q n B J s := by
  have hpos : ∀ p ∈ s, (p:ℝ) ≠ 0 := fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero
  have he : Real.log (modulus s) = ∑ p ∈ s, Real.log p := by
    rw [modulus,Nat.cast_prod,Real.log_prod hpos]
  have hfail : 200 * (∑ p ∈ s, (failures q n B J p : ℝ)) ≤ (n:ℝ) * #s := by
    exact_mod_cast hf
  have h₁ : (#s:ℝ) * Real.log Y ≤ 2 * Real.log (modulus s) := by
    rw [he,mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hl
  have he' : (∑ p ∈ s, (failures q n B J p : ℝ) * (2*Real.log p)) ≤
      (∑ p ∈ s, (failures q n B J p : ℝ)) * (2 * Real.log Y) := by
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num)) (by positivity)
    · exact_mod_cast (hs p hp).pos
    · exact_mod_cast hu p hp
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_right hfail (Real.log_natCast_nonneg Y)
  unfold Quota
  refine (sum_le_sum (s := s) fun p hp => price_le (n := n) q B J p (hs p hp) (hh p hp)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← he]
  linarith

end

end Bands
end Bounty

/-!
# Scheduling the prime tests

Chebyshev's estimates suffice on a fixed family of geometric intervals.
The terminal result is `target_of_count`. Its sole additional premise
`CountEstimate` is a local estimate for numbers of exceptional
prime-origin pairs.
-/

namespace Bounty

open Finset Filter Info ConvexPrimes Bounty.Cycle Bands
namespace Scales

noncomputable section
open Classical

def Y (j : ℕ) := 2^(100*j)
def D (j : ℕ) := 2^(10*j)
def B (j : ℕ) := 2^(D j)
def J (j : ℕ) := 2^(11*j)
def S (j : ℕ) := Nat.primesLE (Y j) \ Nat.primesLE (Y j/64)
def start (j : ℕ) := 2^((Y j)^2)

theorem Y_mono : Monotone Y := fun _ _ h =>
  Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_left _ h)

theorem Y_large (j : ℕ) (hj : 0 < j) : 65536 * j ≤ Y j := by
  have he : 16+j ≤ 100*j := by omega
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_add] at hl
  exact (Nat.mul_le_mul_left (2^16) Nat.lt_two_pow_self.le).trans hl

theorem Y_log (j : ℕ) : Real.log (Y j) = 100*(j:ℝ)*Real.log 2 := by
  unfold Y
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  rfl

theorem Y_log_le (j : ℕ) : Real.log (Y j) ≤ 100*(j:ℝ) := by
  rw [Y_log]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem Y_pos (j : ℕ) (hj : 0 < j) : 1 < Y j := by
  have := Y_large j hj
  omega

theorem start_mono : Monotone start := fun _ _ h => Nat.pow_le_pow_right
  (by decide : 0 < 2) (Nat.pow_le_pow_left (Y_mono h) _)

theorem lt_start (j : ℕ) : Y j < start j :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt Nat.lt_two_pow_self

theorem J_pos (j : ℕ) : 0 < J j := by unfold J; positivity
theorem J_div (j : ℕ) : J j ∣ J (j+1) := pow_dvd_pow 2 (by omega : 11*j ≤ 11*(j+1))
theorem B_pos (j : ℕ) : 0 < B j := by unfold B; positivity

theorem S_iff (j p : ℕ) : p ∈ S j ↔ p.Prime ∧ p ≤ Y j ∧ Y j/64 < p := by
  rw [S,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  simp only [not_and_or,not_le]
  tauto

theorem new_primes (j : ℕ) : primes (S j) := fun _ hp => ((S_iff _ _).mp hp).1

theorem log_product {s : Finset ℕ} (hs : primes s) :
    Real.log (modulus s) = ∑ p ∈ s, Real.log p := by
  rw [modulus,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

theorem log_upper {s : Finset ℕ} {m : ℕ} (hs : s ⊆ Nat.primesLE m) :
    Real.log (modulus s) ≤ 2 * m := by
  have hp : primes s := fun p h => (Nat.mem_primesLE.mp (hs h)).2
  calc
    _ ≤ Chebyshev.theta m := by
      rw [log_product hp,Chebyshev.theta_eq_sum_primesLE_log]
      exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => Real.log_natCast_nonneg p
    _ ≤ Real.log 4 * m := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      have hl : Real.log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem theta_lower (j : ℕ) (hj : 0 < j) :
    (Y j:ℝ)/2 ≤ Chebyshev.theta (Y j) := by
  let X : ℕ := 2^(50*j)
  have hx : 4000*j ≤ X := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12+j ≤ 50*j)
    rw [pow_add] at he
    exact (Nat.mul_le_mul (by norm_num : 4000 ≤ 2^12) Nat.lt_two_pow_self.le).trans he
  have hx' : 4000*(j:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hs : (Y j : ℝ) = (X:ℝ)^2 := by
    unfold X Y
    rw [show 100*j = 50*j*2 by omega, pow_mul, Nat.cast_pow]
  have he : Real.sqrt (Y j : ℝ) = X := by rw [hs,Real.sqrt_sq (by positivity)]
  have hy' : (1:ℝ) ≤ Y j := by exact_mod_cast (Y_pos j hj).le
  have hn : Real.log ((Y j:ℝ)+1) ≤ Real.log (Y j) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog := Y_log_le j
  have hu : Real.log (Y j) ≤ (X:ℝ) / 40 := by linarith
  refine le_trans ?_ (Chebyshev.theta_ge (Y j))
  rw [he]
  have hsmall : Real.log 2 ≤ (X:ℝ)/40 := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith [Real.log_two_lt_d9]
  have hx₂ : (X:ℝ) ≤ Y j := by rw [hs]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) X),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (Y j))]

theorem subset_primes (j : ℕ) : S j ⊆ Nat.primesLE (Y j) :=
  sdiff_subset

theorem mass (j : ℕ) (hj : 0 < j) :
    (Y j:ℝ)/4 ≤ Real.log (modulus (S j)) := by
  have hsub := Nat.primesLE_mono (Nat.div_le_self (Y j) 64)
  have hu := log_upper (show (Y j / 64).primesLE ⊆ (Y j / 64).primesLE from Subset.rfl)
  rw [log_product (show primes (Nat.primesLE (Y j/64)) from
    fun _ hp => (Nat.mem_primesLE.mp hp).2),← Chebyshev.theta_eq_sum_primesLE_log] at hu
  rw [log_product (new_primes j), S, sum_sdiff_eq_sub hsub,← Chebyshev.theta_eq_sum_primesLE_log,
    ← Chebyshev.theta_eq_sum_primesLE_log]
  have hh : (↑(Y j / 64):ℝ) ≤ (Y j:ℝ) / 64 := by simpa using
    (Nat.cast_div_le (α := ℝ) (m := Y j) (n := 64))
  linarith [theta_lower j hj,Nat.cast_nonneg (α := ℝ) (Y j)]

theorem product_le (j : ℕ) (hj : 0 < j) : modulus (S j) ≤ start j := by
  have hu := log_upper (subset_primes j)
  have hl : (4:ℝ) ≤ Y j := by exact_mod_cast (by have := Y_large j hj; omega : 4 ≤ Y j)
  have hp : 0 < (modulus (S j):ℝ) := by exact_mod_cast mod_pos (new_primes j)
  have hn : 0 < (start j:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (lt_start j)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff hp hn).mp
  unfold start
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have ha : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (Y j : ℝ))]

theorem close (j : ℕ) (hj : 2 ≤ j) (p : ℕ) (hp : p ∈ S j) :
    100 * Real.log 2 ≤ Real.log p ∧ Real.log (Y j) ≤ 2 * Real.log p := by
  obtain ⟨hprime,_,hlo⟩ := (S_iff _ _).mp hp
  have hl : (Y j:ℝ) ≤ (p:ℝ)*2^6 := by
    exact_mod_cast (by norm_num; omega : Y j ≤ p * 2^6)
  have ha := Real.log_le_log (by exact_mod_cast (Y_pos j (by omega)).bot_lt) hl
  rw [Y_log,Real.log_mul (by exact_mod_cast hprime.ne_zero) (by norm_num),
    Real.log_pow,Nat.cast_ofNat] at ha
  have hh : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hz := mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [Y_log]
  constructor <;> linarith [Real.log_two_gt_d9]

theorem previous_upper {k j : ℕ} (hk : 0 < k) :
    Real.log (modulus (earlier (fun i => S (k+i)) j)) ≤ Y (k+j) / (10000:ℝ) := by
  have hsub : earlier (fun i => S (k+i)) j ⊆ Nat.primesLE (Y (k+j-1)) := by
    intro p hp
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
    have hlt := mem_range.mp hi
    exact Nat.primesLE_mono (Y_mono (show k+i ≤ k+j-1 by omega)) (subset_primes _ hpi)
  have hy : 20000 * Y (k+j-1) ≤ Y (k+j) := by
    have ht : 15 + 100*(k+j-1) ≤ 100*(k+j) := by omega
    have he := Nat.pow_le_pow_right (by norm_num : 0 < 2) ht
    rw [pow_add] at he
    exact (Nat.mul_le_mul_right _ (by norm_num : 20000 ≤ 2^15)).trans he
  have hc : 20000*(Y (k+j-1):ℝ) ≤ Y (k+j) := by exact_mod_cast hy
  linarith [log_upper hsub]

theorem previous_primes (k j : ℕ) :
    primes (earlier (fun i => S (k+i)) j) := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact new_primes (k+i) _ hi

theorem j_dom {j : ℕ} (hj : 60 ≤ j) : 16000000 * j ≤ 2 ^ j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

theorem j_small {j C : ℕ} (hj : 60 ≤ j) (hc : C ≤ j) :
    32000 * overhead (B j) C * Real.log (Y j) ≤ J j := by
  have h₁ : C ≤ D j := hc.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ 10*j)))
  have hd : (1:ℝ) ≤ D j := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by unfold D; positivity) : 1 ≤ D j)
  have hv : (1:ℝ) ≤ B j := by exact_mod_cast B_pos j
  have hu : (B j:ℝ)^2*C+1 ≤ (B j:ℝ)^2*((C:ℝ)+1) := by nlinarith
  have ha := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at ha
  have hb : Real.log (B j) = D j * Real.log 2 := by
    rw [B,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < C+1)
  have hz : overhead (B j) C ≤ 5*D j := by
    unfold overhead
    have hh : (C:ℝ) ≤ D j := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (D j))]
  have herr : (16000000:ℝ)*j ≤ 2^j := by exact_mod_cast j_dom hj
  have hJ : (J j:ℝ) = (D j:ℝ) * 2^j := by
    rw [J,D, show 11*j = 10*j+j by omega,pow_add]
    push_cast
    rfl
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 32000))
    (Y_log_le j) (Real.log_natCast_nonneg _) (by positivity)
  rw [hJ]
  linarith [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) (D j))]

theorem valid_scale {k j n C : ℕ} (hk : 60 ≤ k) (hc : C ≤ k) (hL : loss C ≤ k)
    (hn : start (k+j) ≤ n) :
    Scale n C (earlier (fun i => S (k+i)) j) (S (k+j)) (Y (k+j)) (B (k+j)) (J (k+j)) := by
  have hj : 0 < k+j := by omega
  refine ⟨previous_primes k j,new_primes _,fun p hp => ((S_iff _ p).mp hp).2.1,Y_pos _ hj,
    (lt_start _).trans_le hn,B_pos _,J_pos _,(product_le _ hj).trans hn,mass _ hj,?_,
    j_small (by omega) (by omega)⟩
  have hy : 65536 * (k:ℝ) ≤ Y (k+j) := by
    exact_mod_cast (by have := Y_large _ hj; omega : 65536*k ≤ Y (k+j))
  linarith [previous_upper (j := j) (show 0 < k by omega),mass _ hj,
    Nat.cast_nonneg (α := ℝ) (Y (k+j))]

def weight (i : ℕ) := 1 / (1000 * Real.log (Y i))

theorem doubling (k m : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    (1:ℝ)/140000 ≤ ∑ j ∈ range m, weight (k+(m-k+j)) := by
  have hm' := hk.trans_le hm
  have h₁ : (1:ℝ)/140000 = ∑ _ ∈ range m, 1/(140000*(m:ℝ)) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    have hx : (0:ℝ) < m := by positivity
    field_simp
  rw [h₁]
  refine sum_le_sum fun j hj => ?_
  have hlt := mem_range.mp hj
  let i := k+(m-k+j)
  have hpos : 0 < Real.log (Y i) :=
    Real.log_pos (by exact_mod_cast Y_pos i (by unfold i; omega))
  have hi : (i:ℝ) ≤ 2*m := by exact_mod_cast (by unfold i; omega : i ≤ 2*m)
  apply one_div_le_one_div_of_le (show 0 < 1000 * Real.log (Y i) by positivity)
  rw [Y_log]
  have hl := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) i)
  linarith

theorem many (k H : ℕ) (hk : 0 < k) :
    (H:ℝ)/140000 ≤ ∑ j ∈ range (2^H*k-k), weight (k+j) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hm : k ≤ 2^H*k := Nat.le_mul_of_pos_left _ (by positivity)
    have he : 2^(H+1)*k-k = (2^H*k-k) + 2^H*k := by
      rw [pow_succ,mul_comm _ 2,mul_assoc]
      omega
    rw [he,sum_range_add,Nat.cast_succ,add_div]
    exact add_le_add ih (doubling k _ hk hm)

theorem window (H k₀ n : ℕ) (hk₀ : 0 < k₀) (hn : start (2^H*k₀) ≤ n) :
    ∃ k ≥ k₀, ∀ j < 2^H*k-k,
       start (k+j) ≤ n ∧ n ≤ 2^(Y (k+j)^(4*2^H)) := by
  have hu : ∃ i, n < start (2^H*i) := by
    refine ⟨n+1,?_⟩
    have he : n+1 ≤ 2^H*(n+1) := Nat.le_mul_of_pos_left _ (by positivity)
    have hy := Y_large (2^H*(n+1)) (by omega)
    have hs := lt_start (2^H*(n+1))
    omega
  have hlt : k₀ < Nat.find hu := by
    by_contra! he
    exact (Nat.find_spec hu).not_ge
      ((start_mono (Nat.mul_le_mul_left (2^H) he)).trans hn)
  let k := Nat.find hu - 1
  have hk : k₀ ≤ k := by unfold k; omega
  have hlow : start (2^H*k) ≤ n := le_of_not_gt (Nat.find_min hu (show k < Nat.find hu by
    unfold k; omega))
  have he : Nat.find hu = k+1 := by unfold k; omega
  have hhi := Nat.find_spec hu
  rw [he] at hhi
  refine ⟨k,hk,fun j hj => ⟨(start_mono (by omega)).trans hlow, hhi.le.trans ?_⟩⟩
  unfold start Y
  apply Nat.pow_le_pow_right (by norm_num)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have hj' : k+1 ≤ (k+j)*2 := by omega
  have hb := Nat.mul_le_mul_left (2^H) hj'
  linarith

/-- The remaining finite estimate. For each scale, exceptions are counted
jointly over all central origins and primes, including the end strip. -/
def CountEstimate : Prop :=
  ∀ C K : ℕ, 0 < C → 0 < K →
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, start j ≤ n → n ≤ 2^((Y j)^K) →
      ∀ q : ℕ → ℕ, Valid q → q 0 ≤ n → gap q (n+n) ≤ C*n →
      200 * (∑ p ∈ S j, failures q n (B j) (J j) p) ≤ n * #(S j)

theorem eventually_large (hl : CountEstimate) {q : ℕ → ℕ} (h : Valid q)
    (C : ℕ) (hc : 0 < C) : ∀ᶠ n : ℕ in atTop, C*n < gap q (n+n) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (140000 * allowance C)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hl C (4*2^H) hc (by positivity))
  obtain ⟨L,hL⟩ := exists_nat_ge (loss C)
  let k₀ := 60+C+j₀+L
  filter_upwards [eventually_ge_atTop (start (2^H*k₀)),eventually_ge_atTop (q 0),
    eventually_gt_atTop (0 : ℕ)] with n hn hq0 hpos
  let _ : NeZero n := ⟨hpos.ne'⟩
  obtain ⟨k,hk,hwin⟩ := window H k₀ n (by unfold k₀; omega) hn
  have h60 : 60 ≤ k := by unfold k₀ at hk; omega
  have hC : C ≤ k := by unfold k₀ at hk; omega
  have hj : j₀ ≤ k := by unfold k₀ at hk; omega
  have hL' : loss C ≤ k := hL.trans (Nat.cast_le.mpr (by unfold k₀ at hk; omega))
  by_contra! hd
  have hbudget := bound h hc hd (fun j => S (k+j)) (fun j => Y (k+j)) (fun j => B (k+j))
    (fun j => J (k+j)) (2^H*k-k) (fun j _ => J_pos _) (fun j _ => J_div _)
    (fun j hj' => valid_scale h60 hC hL' (hwin j hj').1)
    (by
      intro j hj'
      have hlo := hj₀ (k+j) (by omega) n (hwin j hj').1 (hwin j hj').2 q h hq0 hd
      have hz := close (k+j) (by omega)
      exact quota_of_counts q _ _ (Y (k+j)) _ (new_primes _) (fun p hp => (hz p hp).1)
        (fun p hp => (hz p hp).2) (fun p hp => ((S_iff _ p).mp hp).2.1) hlo)
  have hle := (many k H (by omega)).trans hbudget
  linarith

theorem target_of_count (hl : CountEstimate) : Bounty.Statement := by
  refine ⟨fun _ q hq hc => ?_,fun _ => trivial⟩
  have h : Valid q := ⟨hq,hc⟩
  refine limit_iff_quadratic.mpr (h.quadratic_iff_gap.mpr ?_)
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_large hl h (3*k+1) (by omega))
  filter_upwards [eventually_ge_atTop (2*N+2)] with m hm
  let n := m/2
  have hn : N ≤ n := by unfold n; omega
  have hz := hN n hn
  calc
    k*m ≤ k*(3*n) := Nat.mul_le_mul_left k (by unfold n; omega)
    _ ≤ (3*k+1)*n := by nlinarith
    _ ≤ gap q (n+n) := hz.le
    _ ≤ gap q m := h.gap_mono (by unfold n; omega)

end

end Scales
end Bounty
