import Mathlib


noncomputable section

namespace AstraPrincipal

open Finset

def smooth (y : ℝ) (n : ℕ) : ℝ :=
  if ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y then 1 else 0

def unitWeight (Q n : ℕ) : ℝ := if n.Coprime Q then 1 else 0

def mulCondition (w : ℕ → ℝ) : Prop :=
  w 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → w (m*n) = w m * w n

def block (w : ℕ → ℝ) (s H : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 H, w (s + k)

def full (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc N (2 * N), w n

def oscillation (w : ℕ → ℝ) (N H : ℕ) : ℝ :=
  ∑ s ∈ Ioc N (2 * N), |block w s H - ((H : ℝ) / N) * full w N|

def closedBlock (w : ℕ → ℝ) (X h : ℝ) : ℝ :=
  ∑ n ∈ Icc ⌈X⌉₊ ⌊X+h⌋₊, w n

def mrInput (C C₀ : ℝ) : Prop := by
  classical
  exact ∀ (f : ℕ → ℝ), mulCondition f →
    (∀ n, 0 < n → |f n| ≤ 1) → ∀ X h δ : ℝ, 2 ≤ h → h ≤ X → 0 < δ →
    ((Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun x : ℕ => δ + C₀ * Real.log (Real.log h) / Real.log h <
      |closedBlock f (x : ℝ) h / h - closedBlock f X X / X|)).card ≤
      C * X * ((Real.log h) ^ (1/3 : ℝ) / (δ^2 * h ^ (δ/25)) +
        1 / (δ^2 * (Real.log X) ^ (1/50 : ℝ)))

def principalInput : Prop := by
  classical
  exact ∀ (N H q : ℕ) (a : ℕ → ℝ) (c eA eI : ℝ) (B : ℕ → ℝ),
    0 < N → 0 < q →
    (∀ d : ℕ, d ∣ q → ∀ m : ℕ, a (d * m) = a m) →
    (∀ d : ℕ, d ∣ q → |∑ m ∈ Ioc (N / d) ((2 * N) / d), (a m - c)| ≤ B d) →
    oscillation (fun n => unitWeight q n * a n) N H ≤ eA →
    oscillation (unitWeight q) N H ≤ eI →
    (∑ s ∈ Ioc N (2 * N),
      |∑ k ∈ Icc 1 H, unitWeight q (s + k) * (a (s + k) - c)|) ≤
        eA + |c| * eI + (H : ℝ) * ∑ T ∈ q.primeFactors.powerset, B (T.prod id)

def htInput (rho : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ X y : ℝ, 0 < X → 2 ≤ y →
    let u := Real.log X / Real.log y
    1 ≤ u → u ≤ Real.exp (Real.sqrt (Real.log y)) →
      |(∑ n ∈ Icc 1 ⌊X⌋₊, smooth y n) / X - rho u| ≤
        K * rho u * Real.log (u + 1) / Real.log y

def graphScale (A : ℕ) (X : ℝ) : ℝ := (Real.log X) ^ (1 / (A : ℝ))

def window (A : ℕ) (X u Z : ℝ) (D : ℕ) : Prop :=
  u ∈ Set.Icc (1 : ℝ) (Real.log (Real.log X)) ∧ 0 < Z ∧ 0 < D ∧
    |Real.log (Z/X)| ≤ 104 * graphScale A X ∧
    (1/2 : ℝ) * (graphScale A X) ^ (199/200 : ℝ) ≤ Real.log D ∧
    Real.log D ≤ 2 * graphScale A X

def subdivisionLength (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊

def mean (T h y c : ℝ) (Q : ℕ) : ℝ :=
  (∫ s in T..(2*T), ‖∑ n ∈ Ioc ⌊s⌋₊ ⌊s+h⌋₊,
    ((smooth y n - c : ℝ) : ℂ) * (1 : DirichletCharacter ℂ Q) (n : ZMod Q)‖) / (T * h)

structure Scales (C C₀ K X u y R E : ℝ) (N H Q : ℕ) : Prop where
  hE : 0 < E
  hH : 2 ≤ H
  hHN : H ≤ N
  hHE : 1 ≤ (H : ℝ) * E
  hQy : (Q : ℝ) ≤ y
  threshold : E + C₀ * Real.log (Real.log H) / Real.log H ≤ 2 * E
  fraction : C * ((Real.log H) ^ (1/3 : ℝ) / (E^2 * (H : ℝ) ^ (E/25)) +
    1 / (E^2 * (Real.log N) ^ (1/50 : ℝ))) ≤ E
  hy : 2 ≤ y
  hX : 0 < X
  hlog : Real.log X = u * Real.log y
  hdist : |Real.log N - Real.log X| + Real.log Q + 1 ≤ R
  huMax : u + 1 ≤ Real.exp (Real.sqrt (Real.log y))
  hR : R ≤ Real.log y
  hcost : 6 * (Q : ℝ) * (K * (u + 2) + R) ≤ E * Real.log y
  hsmall : 4 * (Q : ℝ) ≤ (N : ℝ) * E

end AstraPrincipal

end


noncomputable section

namespace AstraPrincipal

open Finset

lemma block_eq (w : ℕ → ℝ) (s H : ℕ) :
    block w s H = ∑ n ∈ Ioc s (s + H), w n := by
  unfold block
  refine Finset.sum_bij' (fun k _ => s + k) (fun n _ => n - s) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc, mem_Ioc] at *
    omega
  · intro n hn
    simp only [mem_Icc, mem_Ioc] at *
    omega
  · intro k hk
    omega
  · intro n hn
    simp only [mem_Ioc] at hn
    omega
  · intro k hk
    rfl

lemma closedBlock_nat (w : ℕ → ℝ) (s H : ℕ) :
    closedBlock w s H = w s + block w s H := by
  unfold closedBlock
  rw [Nat.ceil_natCast, ← Nat.cast_add, Nat.floor_natCast, block_eq,
    Finset.add_sum_Ioc_eq_sum_Icc (Nat.le_add_right s H)]

lemma closedBlock_full (w : ℕ → ℝ) (N : ℕ) :
    closedBlock w N N = w N + full w N := by
  rw [closedBlock_nat, block_eq, ← two_mul]
  rfl

lemma block_bound (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (s H : ℕ) :
    |block w s H| ≤ (H : ℝ) := by
  unfold block
  calc
    _ ≤ ∑ k ∈ Icc 1 H, |w (s + k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun k _ => hw (s + k)
    _ = _ := by simp [Nat.card_Icc]

lemma full_bound (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (N : ℕ) :
    |full w N| ≤ (N : ℝ) := by
  simpa only [block_eq, ← two_mul, full] using block_bound w hw N N

lemma oscilland_bound (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (s N H : ℕ)
    (hN : 0 < N) :
    |block w s H - ((H : ℝ) / N) * full w N| ≤ 2 * H := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ |block w s H| + |((H : ℝ) / N) * full w N| := abs_sub _ _
    _ ≤ H + ((H : ℝ) / N) * N := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ H / (N : ℝ) by positivity)]
      exact add_le_add (block_bound w hw s H)
        (mul_le_mul_of_nonneg_left (full_bound w hw N) (by positivity))
    _ = _ := by rw [div_mul_cancel₀ _ hNr.ne', two_mul]

lemma oscilland_good (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (s N H : ℕ)
    (hH : 0 < H) (hHN : H ≤ N) (E : ℝ) (hHE : 1 ≤ (H : ℝ) * E)
    (hgood : |closedBlock w s H / H - closedBlock w N N / N| ≤ 2 * E) :
    |block w s H - ((H : ℝ) / N) * full w N| ≤ 4 * H * E := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hHNr : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have hNr := hHr.trans_le hHNr
  have hfrac : (H : ℝ) / N ≤ 1 := (div_le_one hNr).2 hHNr
  have hb : |((H : ℝ) / N) * w N| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ H / (N : ℝ) by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hfrac).trans (hw N)
  have hmain :
      |(H : ℝ) * (closedBlock w s H / H - closedBlock w N N / N)| ≤ H * (2 * E) := by
    rw [abs_mul, abs_of_pos hHr]
    exact mul_le_mul_of_nonneg_left hgood hHr.le
  have heq : block w s H - ((H : ℝ) / N) * full w N =
      H * (closedBlock w s H / H - closedBlock w N N / N) -
        (w s - ((H : ℝ) / N) * w N) := by
    rw [closedBlock_nat, closedBlock_full]
    field_simp
    ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  have herr := abs_sub (w s) (((H : ℝ) / N) * w N)
  linarith only [herr, hb, hw s, hmain, hHE]

lemma mr_oscillation {C C₀ K X u y R E : ℝ} {N H Q : ℕ}
    (sc : Scales C C₀ K X u y R E N H Q) (hmr : mrInput C C₀)
    (w : ℕ → ℝ) (hmul : mulCondition w) (hw : ∀ n, |w n| ≤ 1) :
    oscillation w N H ≤ 6 * N * H * E := by
  classical
  have hH : 0 < H := lt_of_lt_of_le (by decide : 0 < 2) sc.hH
  have hN := hH.trans_le sc.hHN
  have hE := sc.hE
  have hH₂ : (2 : ℝ) ≤ H := by exact_mod_cast sc.hH
  have hHN : (H : ℝ) ≤ N := by exact_mod_cast sc.hHN
  let bad := (Icc N (2 * N)).filter fun s : ℕ =>
    E + C₀ * Real.log (Real.log H) / Real.log H <
      |closedBlock w s H / H - closedBlock w N N / N|
  have hbad : (bad.card : ℝ) ≤ (N : ℝ) * E := by
    have h := hmr w hmul (fun n _ => hw n) N H E hH₂ hHN hE
    have hcast : (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) := by push_cast; rfl
    rw [Nat.ceil_natCast, hcast, Nat.floor_natCast] at h
    refine h.trans ?_
    rw [mul_comm C (N : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left sc.fraction (by positivity)
  let F := fun s : ℕ => |block w s H - ((H : ℝ) / N) * full w N|
  have hpt (s : ℕ) (hs : s ∈ Ioc N (2 * N)) :
      F s ≤ 4 * H * E + if s ∈ bad then (2 : ℝ) * H else 0 := by
    by_cases hb : s ∈ bad
    · rw [ite_eq_left hb]
      exact (oscilland_bound w hw s N H hN).trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hb, add_zero]
      have hs' : s ∈ Icc N (2 * N) := mem_Icc.mpr
        ⟨(mem_Ioc.mp hs).1.le, (mem_Ioc.mp hs).2⟩
      have hg : |closedBlock w s H / H - closedBlock w N N / N| ≤
          E + C₀ * Real.log (Real.log H) / Real.log H :=
        le_of_not_gt fun h => hb (mem_filter.mpr ⟨hs', h⟩)
      exact oscilland_good w hw s N H hH sc.hHN E sc.hHE (hg.trans sc.threshold)
  have hcount :
      (∑ s ∈ Ioc N (2 * N), if s ∈ bad then (2 : ℝ) * H else 0) ≤
        (N : ℝ) * E * (2 * H) := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hbad) (by positivity)
    exact_mod_cast Finset.card_le_card (show (Ioc N (2 * N)).filter (· ∈ bad) ⊆ bad from
      fun s hs => (mem_filter.mp hs).2)
  change (∑ s ∈ Ioc N (2 * N), F s) ≤ _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc,
    show 2 * N - N = N by omega]
  refine (add_le_add_right hcount _).trans ?_
  exact le_of_eq (by ring)

lemma unit_mulCondition (Q : ℕ) : mulCondition (unitWeight Q) := by
  refine ⟨by simp [unitWeight], ?_⟩
  intro m n _ _ _
  simp only [unitWeight, Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

lemma unit_bounds (Q n : ℕ) : unitWeight Q n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitWeight
  split <;> simp

lemma smooth_bounds (y : ℝ) (n : ℕ) : smooth y n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold smooth
  split <;> simp

lemma smooth_iff {y : ℝ} (hy : 1 ≤ y) (n : ℕ) :
    ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y ↔
      ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  rw [Nat.cast_max, Nat.cast_one, max_le_iff, and_iff_right hy]
  constructor
  · intro h p hp
    exact (Nat.cast_le.mpr (Finset.le_sup (f := id) hp)).trans h
  · intro h
    have hy0 : 0 ≤ y := by linarith
    exact (Nat.le_floor_iff hy0).mp (Finset.sup_le fun p hp =>
      (Nat.le_floor_iff hy0).mpr (h p hp))

lemma smooth_mul {y : ℝ} (hy : 1 ≤ y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    smooth y (m * n) = smooth y m * smooth y n := by
  classical
  have hiff :
      ((max 1 ((m*n).primeFactors.sup id) : ℕ) : ℝ) ≤ y ↔
        ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y ∧
        ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y := by
    rw [smooth_iff hy, smooth_iff hy, smooth_iff hy, Nat.primeFactors_mul hm.ne' hn.ne']
    constructor
    · intro h
      exact ⟨fun p hp => h p (mem_union_left _ hp), fun p hp => h p (mem_union_right _ hp)⟩
    · rintro ⟨h₁, h₂⟩ p hp
      exact (mem_union.mp hp).elim (h₁ p) (h₂ p)
  unfold smooth
  simp only [hiff]
  by_cases h₁ : ((max 1 (m.primeFactors.sup id) : ℕ) : ℝ) ≤ y
  · rw [ite_eq_left h₁, one_mul]
    by_cases h₂ : ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y
    · rw [ite_eq_left h₂]
      exact ite_eq_left ⟨h₁, h₂⟩
    · rw [ite_eq_right h₂]
      exact ite_eq_right (fun h => h₂ h.2)
  · rw [ite_eq_right h₁, zero_mul]
    exact ite_eq_right (fun h => h₁ h.1)

lemma smooth_one {y : ℝ} (hy : 1 ≤ y) : smooth y 1 = 1 := by
  simp [smooth, hy]

lemma smooth_divisor {Q : ℕ} {y : ℝ} (hQ : 0 < Q) (hQy : (Q : ℝ) ≤ y) (hy : 1 ≤ y) :
    ∀ d : ℕ, d ∣ Q → ∀ m : ℕ, smooth y (d*m) = smooth y m := by
  intro d hd m
  have hd' := Nat.pos_of_dvd_of_pos hd hQ
  by_cases hm : m = 0
  · rw [hm, mul_zero]
  rw [smooth_mul hy hd' (Nat.pos_of_ne_zero hm)]
  have hs : smooth y d = 1 := by
    apply ite_eq_left
    rw [smooth_iff hy]
    intro p hp
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hQ ((Nat.dvd_of_mem_primeFactors hp).trans hd))).trans hQy
  rw [hs, one_mul]

lemma unit_smooth_mulCondition (Q : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    mulCondition (fun n => unitWeight Q n * smooth y n) := by
  refine ⟨?_, ?_⟩
  · change unitWeight Q 1 * smooth y 1 = 1
    rw [(unit_mulCondition Q).1, smooth_one hy, one_mul]
  · intro m n hm hn hmn
    change unitWeight Q (m * n) * smooth y (m * n) = _
    rw [(unit_mulCondition Q).2 m n hm hn hmn, smooth_mul hy hm hn]
    ring

lemma card_subsets (Q : ℕ) (hQ : 0 < Q) :
    Q.primeFactors.powerset.card ≤ Q := by
  rw [card_powerset]
  calc
    _ = ∏ _p ∈ Q.primeFactors, (2 : ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ Q.primeFactors, p := Finset.prod_le_prod₀
      (fun _ _ => Nat.zero_le _) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ Q := Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd Q)

lemma principal_discrete {C C₀ K X u y R E c : ℝ} {N H Q : ℕ}
    (sc : Scales C C₀ K X u y R E N H Q)
    (hp : principalInput) (hmr : mrInput C C₀)
    (hQ : 0 < Q) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ e : ℕ, e ∣ Q → |∑ m ∈ Ioc (N / e) ((2 * N) / e), (smooth y m - c)| ≤
      (N : ℝ) * E / Q) :
    (∑ s ∈ Ioc N (2 * N),
      |block (fun n => unitWeight Q n * (smooth y n - c)) s H|) ≤ 13 * N * H * E := by
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) (sc.hH.trans sc.hHN)
  have hy : 1 ≤ y := le_trans (by norm_num : (1 : ℝ) ≤ 2) sc.hy
  have hE := sc.hE
  have hunit (n : ℕ) : |unitWeight Q n| ≤ 1 := by
    rw [abs_of_nonneg (unit_bounds Q n).1]
    exact (unit_bounds Q n).2
  have hcoeff (n : ℕ) : |unitWeight Q n * smooth y n| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (smooth_bounds y n).1]
    exact (mul_le_of_le_one_left (smooth_bounds y n).1 (hunit n)).trans (smooth_bounds y n).2
  have ha := mr_oscillation sc hmr _ (unit_smooth_mulCondition Q hy) hcoeff
  have hi := mr_oscillation sc hmr _ (unit_mulCondition Q) hunit
  have hpr := hp N H Q (smooth y) c _ _ (fun _ => (N : ℝ) * E / Q)
    hN hQ (smooth_divisor hQ sc.hQy hy) hB ha hi
  have he : |c| * (6 * N * H * E) ≤ 6 * N * H * E := by
    rw [abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (by positivity) hc.2
  have hb : (∑ _T ∈ Q.primeFactors.powerset, (N : ℝ) * E / Q) ≤ (N : ℝ) * E := by
    rw [sum_const, nsmul_eq_mul]
    have hcast : (Q.primeFactors.powerset.card : ℝ) ≤ Q := by exact_mod_cast card_subsets Q hQ
    refine (mul_le_mul_of_nonneg_right hcast (show 0 ≤ (N : ℝ) * E / Q by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity : (Q : ℝ) ≠ 0)]
  refine hpr.trans ?_
  refine (add_le_add (add_le_add le_rfl he) (mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg H))).trans ?_
  exact le_of_eq (by ring)

end AstraPrincipal

end


namespace AstraPrincipal

open Finset

private theorem htLogDiff {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Real.log s - Real.log t ≤ |s - t| := by
  have hs0 := zero_lt_one.trans_le hs
  have ht0 := zero_lt_one.trans_le ht
  calc
    Real.log s - Real.log t = Real.log (s / t) := (Real.log_div hs0.ne' ht0.ne').symm
    _ ≤ s / t - 1 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
    _ = (s - t) / t := by rw [sub_div, div_self ht0.ne']
    _ ≤ |s - t| := (div_le_iff₀ ht0).mpr
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht))

private theorem htRhoDiff {rho : ℝ → ℝ} {v u : ℝ}
    (hone : ∀ t, t ≤ 1 → rho t = 1)
    (hlip : ∀ s t, 1 ≤ s → 1 ≤ t → |rho s - rho t| ≤ |Real.log s - Real.log t|)
    (hu : 1 ≤ u) : |rho v - rho u| ≤ |v - u| := by
  have h : ∀ s : ℝ, 1 ≤ s → |rho s - rho u| ≤ |s - u| := by
    intro s hs
    refine (hlip s u hs hu).trans (abs_sub_le_iff.mpr ⟨htLogDiff hs hu, ?_⟩)
    rw [abs_sub_comm]
    exact htLogDiff hu hs
  rcases le_total 1 v with hv | hv
  · exact h v hv
  rw [hone v hv, ← hone 1 le_rfl]
  refine (h 1 le_rfl).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonpos (sub_nonpos.mpr (hv.trans hu))]
  linarith

private theorem htSmallSmooth {y x : ℝ} (hxy : x ≤ y) (hx : 0 < x) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, smooth y n) = (⌊x⌋₊ : ℝ) := by
  have hall : ∀ n ∈ Icc 1 ⌊x⌋₊, smooth y n = 1 := by
    intro n hn
    obtain ⟨hn1, hnf⟩ := mem_Icc.mp hn
    have hmax : max 1 (n.primeFactors.sup id) ≤ n := by
      refine max_le hn1 (Finset.sup_le fun p hp => ?_)
      exact Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)
    have hreal : ((max 1 (n.primeFactors.sup id) : ℕ) : ℝ) ≤ y :=
      (Nat.cast_le.mpr (hmax.trans hnf)).trans ((Nat.floor_le hx.le).trans hxy)
    simp only [smooth, ite_eq_left hreal]
  rw [sum_congr rfl hall, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

private theorem htOwnCenter {rho : ℝ → ℝ} {x y u K : ℝ}
    (hrho : ∀ t, rho t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ 1 → rho t = 1)
    (hK : 0 < K) (hHT : htInput rho K)
    (hx : 0 < x) (hy : 2 ≤ y) (hu : 1 ≤ u)
    (hv : Real.log x / Real.log y ≤ u + 1)
    (hupper : u + 1 ≤ Real.exp (Real.sqrt (Real.log y))) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, smooth y n) - (⌊x⌋₊ : ℝ) * rho (Real.log x / Real.log y)| ≤
      x * (K * (u + 2) / Real.log y) + 1 := by
  let v := Real.log x / Real.log y
  let S := ∑ n ∈ Icc 1 ⌊x⌋₊, smooth y n
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hu2 : 0 < u + 2 := by linarith
  by_cases hv1 : 1 ≤ v
  · have hnorm : |S / x - rho v| ≤ K * (u + 2) / Real.log y := by
      refine (hHT x y hx hy hv1 (hv.trans hupper)).trans ?_
      have hlog : 0 ≤ Real.log (v + 1) := Real.log_nonneg (by linarith)
      have hlogle : Real.log (v + 1) ≤ u + 2 :=
        (Real.log_le_self (by linarith)).trans (by change v ≤ u + 1 at hv; linarith)
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_of_le_one_right hK.le (hrho v).2) hlogle hlog hK.le) hL.le
    have hmain : |S - x * rho v| ≤ x * (K * (u + 2) / Real.log y) := by
      rw [show S - x * rho v = x * (S / x - rho v) by rw [mul_sub, mul_div_cancel₀ S hx.ne'],
        abs_mul, abs_of_pos hx]
      exact mul_le_mul_of_nonneg_left hnorm hx.le
    have hfrac : |(x - (⌊x⌋₊ : ℝ)) * rho v| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le)),
        abs_of_nonneg (hrho v).1]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le hx.le)) (hrho v).2).trans
        (by linarith [Nat.lt_floor_add_one x])
    change |S - (⌊x⌋₊ : ℝ) * rho v| ≤ _
    rw [show S - (⌊x⌋₊ : ℝ) * rho v =
      S - x * rho v + (x - (⌊x⌋₊ : ℝ)) * rho v by ring]
    exact (abs_add_le _ _).trans (add_le_add hmain hfrac)
  · have hlow : Real.log x / Real.log y ≤ 1 := le_of_not_ge hv1
    have hxy : x ≤ y := (Real.log_le_log_iff hx (by linarith)).mp
      ((div_le_one₀ hL).mp hlow)
    rw [htSmallSmooth hxy hx, hone _ hlow, mul_one, sub_self, abs_zero]
    positivity

private theorem htCentered {rho : ℝ → ℝ} {x X y u R K : ℝ}
    (hrho : ∀ t, rho t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ 1 → rho t = 1)
    (hlip : ∀ s t, 1 ≤ s → 1 ≤ t → |rho s - rho t| ≤ |Real.log s - Real.log t|)
    (hK : 0 < K) (hHT : htInput rho K)
    (hy : 2 ≤ y) (hu : 1 ≤ u)
    (hlog : Real.log X = u * Real.log y)
    (hupper : u + 1 ≤ Real.exp (Real.sqrt (Real.log y)))
    (hR : R ≤ Real.log y)
    (hx : 0 < x) (hclose : |Real.log x - Real.log X| ≤ R) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (smooth y n - rho u)| ≤
      x * ((K * (u + 2) + R) / Real.log y) + 1 := by
  let v := Real.log x / Real.log y
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hdiff : |v - u| ≤ R / Real.log y := by
    have hid : v - u = (Real.log x - Real.log X) / Real.log y := by
      rw [hlog, sub_div, mul_div_cancel_right₀ _ hL.ne']
    rw [hid, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hclose hL.le
  have hv : v ≤ u + 1 := by
    have hle := (le_abs_self _).trans (hdiff.trans ((div_le_one₀ hL).mpr hR))
    linarith
  have hown := htOwnCenter hrho hone hK hHT hx hy hu hv hupper
  have hshift : |(⌊x⌋₊ : ℝ) * (rho v - rho u)| ≤ x * (R / Real.log y) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.floor_le hx.le) ((htRhoDiff hone hlip hu).trans hdiff)
      (abs_nonneg _) hx.le
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let S := ∑ n ∈ Icc 1 ⌊x⌋₊, smooth y n
  change |S - (⌊x⌋₊ : ℝ) * rho u| ≤ _
  calc
    |S - (⌊x⌋₊ : ℝ) * rho u| =
        |S - (⌊x⌋₊ : ℝ) * rho v + (⌊x⌋₊ : ℝ) * (rho v - rho u)| := by
      congr 1
      ring
    _ ≤ (x * (K * (u + 2) / Real.log y) + 1) + x * (R / Real.log y) :=
      (abs_add_le _ _).trans (add_le_add hown hshift)
    _ = _ := by ring

private theorem htEndpoints {N Q e : ℕ} {X R : ℝ} (hN : 0 < N) (hQ : 0 < Q)
    (hclose : |Real.log N - Real.log X| + Real.log Q + 1 ≤ R) (he : e ∣ Q) :
    |Real.log ((N : ℝ) / e) - Real.log X| ≤ R ∧
    |Real.log (((2 * N : ℕ) : ℝ) / e) - Real.log X| ≤ R := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he1 : 1 ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e from Nat.pos_of_dvd_of_pos he hQ)
  have he0 := zero_lt_one.trans_le he1
  have heQ : (e : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ he
  have hge := Real.log_nonneg he1
  have hle := Real.log_le_log he0 heQ
  have h₁ := le_abs_self (Real.log N - Real.log X)
  have h₂ := neg_le_abs (Real.log N - Real.log X)
  have h₂ge : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₂le : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have htwo : (0 : ℝ) < 2 := by norm_num
  rw [Real.log_div hn.ne' he0.ne', Nat.cast_mul, Nat.cast_ofNat,
    Real.log_div (mul_pos htwo hn).ne' he0.ne', Real.log_mul htwo.ne' hn.ne']
  constructor <;> apply abs_sub_le_iff.mpr <;> constructor <;> linarith

private theorem htJoin {f : ℕ → ℝ} {N Q e : ℕ} {B E : ℝ}
    (hQ : 0 < Q) (he : 0 < e) (hB : 0 ≤ B) (hsmall : B ≤ E / (6 * Q))
    (hfloor : 4 * (Q : ℝ) ≤ (N : ℝ) * E)
    (h₁ : |∑ n ∈ Icc 1 (N / e), f n| ≤ (N : ℝ) / e * B + 1)
    (h₂ : |∑ n ∈ Icc 1 ((2 * N) / e), f n| ≤ ((2 * N : ℕ) : ℝ) / e * B + 1) :
    |∑ n ∈ Ioc (N / e) ((2 * N) / e), f n| ≤ (N : ℝ) * E / Q := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have he1 : 1 ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e from he)
  have he0 := zero_lt_one.trans_le he1
  have hN : N / e ≤ 2 * N / e := Nat.div_le_div_right (by omega)
  have hset : Ioc (N / e) (2 * N / e) = Icc 1 (2 * N / e) \ Icc 1 (N / e) := by
    ext n
    simp only [mem_sdiff, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨hl, hr⟩
      have hpos : 0 < n := (Nat.zero_le _).trans_lt hl
      exact ⟨⟨Nat.succ_le_of_lt hpos, hr⟩, fun h => hl.not_ge h.2⟩
    · rintro ⟨⟨hn, hr⟩, h⟩
      exact ⟨lt_of_not_ge fun hl => h ⟨hn, hl⟩, hr⟩
  have hb : 2 ≤ (N : ℝ) * E / (2 * Q) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q)).mpr
    linarith only [hfloor]
  have hsum : ((2 * N : ℕ) : ℝ) / e + (N : ℝ) / e ≤ 3 * (N : ℝ) := by
    rw [← add_div, Nat.cast_mul, Nat.cast_ofNat]
    apply (div_le_iff₀ he0).mpr
    exact le_trans (by linarith : 2 * (N : ℝ) + N ≤ 3 * N)
      (le_mul_of_one_le_right (by positivity) he1)
  rw [hset, sum_sdiff_eq_sub (Icc_subset_Icc_right hN)]
  refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
  calc
    _ = (((2 * N : ℕ) : ℝ) / e + (N : ℝ) / e) * B + 2 := by ring
    _ ≤ 3 * (N : ℝ) * (E / (6 * Q)) + (N : ℝ) * E / (2 * Q) :=
      by exact add_le_add (mul_le_mul hsum hsmall hB (by positivity)) hb
    _ = _ := by field_simp; ring

theorem htDivisorBound {rho : ℝ → ℝ} {X y u R E K : ℝ} {N Q : ℕ}
    (hrho : ∀ t, rho t ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ t, t ≤ 1 → rho t = 1)
    (hlip : ∀ s t, 1 ≤ s → 1 ≤ t → |rho s - rho t| ≤ |Real.log s - Real.log t|)
    (hK : 0 < K) (hHT : htInput rho K)
    (hN : 0 < N) (hQ : 0 < Q) (hy : 2 ≤ y) (hu : 1 ≤ u)
    (hlog : Real.log X = u * Real.log y)
    (hclose : |Real.log N - Real.log X| + Real.log Q + 1 ≤ R)
    (hupper : u + 1 ≤ Real.exp (Real.sqrt (Real.log y)))
    (hR : R ≤ Real.log y)
    (hsmall : 6 * (Q : ℝ) * (K * (u + 2) + R) ≤ E * Real.log y)
    (hfloor : 4 * (Q : ℝ) ≤ (N : ℝ) * E)
    (e : ℕ) (he : e ∣ Q) :
    |∑ m ∈ Finset.Ioc (N / e) ((2 * N) / e), (smooth y m - rho u)| ≤ (N : ℝ) * E / Q
    := by
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have he0 := Nat.pos_of_dvd_of_pos he hQ
  obtain ⟨hlo, hhi⟩ := htEndpoints hN hQ hclose he
  have h₁ := htCentered hrho hone hlip hK hHT hy hu hlog hupper hR
    (by positivity : 0 < (N : ℝ) / e) hlo
  have h₂ := htCentered hrho hone hlip hK hHT hy hu hlog hupper hR
    (by positivity : 0 < ((2 * N : ℕ) : ℝ) / e) hhi
  rw [Nat.floor_div_eq_div] at h₁ h₂
  have hR0 := (abs_nonneg _).trans hlo
  have hpos : 0 < u + 2 := by linarith
  refine htJoin hQ he0 (by positivity) ?_ hfloor h₁ h₂
  apply (div_le_div_iff₀ hL (by positivity : (0 : ℝ) < 6 * Q)).mpr
  rw [mul_comm]
  exact hsmall

end AstraPrincipal


namespace AstraPrincipal

open Real Filter

private theorem scaleGain {a x y : ℝ} (h : a ≤ y - x + 1) :
    a * exp x ≤ exp y := by
  rw [← le_div_iff₀ (exp_pos x), ← exp_sub]
  exact h.trans (add_one_le_exp _)

private theorem scaleFloor {x : ℝ} (hx : 0 < x) (hl : 2 ≤ log x) :
    1 ≤ (⌊x⌋₊ : ℝ) ∧ log x - 1 ≤ log ⌊x⌋₊ ∧ log ⌊x⌋₊ ≤ log x := by
  have hfloor := Nat.lt_floor_add_one x
  have h1 : 1 ≤ (⌊x⌋₊ : ℝ) := by linarith only [hl, log_le_self hx.le, hfloor]
  have hp : 0 < (⌊x⌋₊ : ℝ) := zero_lt_one.trans_le h1
  refine ⟨h1, ?_, log_le_log hp (Nat.floor_le hx.le)⟩
  have hmul : x ≤ exp 1 * ⌊x⌋₊ := by
    have htwo : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have hprod := mul_le_mul_of_nonneg_right htwo hp.le
    linarith only [hfloor, h1, hprod]
  have h := log_le_log hx hmul
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at h
  linarith only [h]

private theorem scaleSubdivision {t D d : ℝ} (ht : 1000 ≤ t)
    (hg : 100000 * t ≤ exp t) (hD : 0 < D) (hd : 1 ≤ d)
    (hd' : d ≤ exp (101 * t))
    (hl : exp (99 * t) ≤ log D) (hu : log D ≤ exp (101 * t)) :
    let F := ⌊D * (log D) ^ (-20 : ℝ)⌋₊
    let H := ⌊(F : ℝ) / d⌋₊
    exp (98 * t) ≤ log H ∧ log H ≤ exp (101 * t) := by
  intro F H
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hdlog : log d ≤ 101 * t := (log_le_iff_le_exp hd0).mpr hd'
  have hL : 1 ≤ log D := by linarith only [hl, add_one_le_exp (99 * t), ht]
  have hL0 : 0 < log D := zero_lt_one.trans_le hL
  have hlog : log (log D) ≤ 101 * t := (log_le_iff_le_exp hL0).mpr hu
  have h98 : 100000 * t ≤ exp (98 * t) :=
    hg.trans (exp_le_exp.mpr (by linarith only [ht]))
  have hroom : 2 * exp (98 * t) ≤ log D :=
    (scaleGain (a := 2) (x := 98 * t) (y := 99 * t) (by linarith only [ht])).trans hl
  have hraw : 0 < D * (log D) ^ (-20 : ℝ) :=
    mul_pos hD (rpow_pos_of_pos hL0 _)
  have heq : log (D * (log D) ^ (-20 : ℝ)) = log D - 20 * log (log D) := by
    rw [log_mul hD.ne' (rpow_pos_of_pos hL0 _).ne', log_rpow hL0]
    ring
  have hrawL : 2 ≤ log (D * (log D) ^ (-20 : ℝ)) := by
    linarith only [ht, h98, hroom, hlog, heq]
  obtain ⟨hf, hfl, hfu⟩ := scaleFloor hraw hrawL
  have hf0 : 0 < (F : ℝ) := zero_lt_one.trans_le hf
  have hdiv : log ((F : ℝ) / d) = log F - log d := log_div hf0.ne' hd0.ne'
  have hdivL : exp (98 * t) + 1 ≤ log ((F : ℝ) / d) := by
    change log (D * (log D) ^ (-20 : ℝ)) - 1 ≤ log F at hfl
    linarith only [ht, h98, hroom, hlog, heq, hfl, hdlog, hdiv]
  have hdiv2 : 2 ≤ log ((F : ℝ) / d) := by linarith only [ht, h98, hdivL]
  obtain ⟨_, hhl, hhu⟩ := scaleFloor (div_pos hf0 hd0) hdiv2
  change log ((F : ℝ) / d) - 1 ≤ log H at hhl
  change log H ≤ log ((F : ℝ) / d) at hhu
  change log F ≤ log (D * (log D) ^ (-20 : ℝ)) at hfu
  constructor
  · linarith only [hhl, hdivL]
  · linarith only [hhu, hdiv, hfu, heq, log_nonneg hd, log_nonneg hL, hu]

private theorem scaleInterval {X Z d Q t : ℝ}
    (ht : 1000 ≤ t) (hX : 0 < X) (hZ : 0 < Z)
    (hd : 1 ≤ d) (hd' : d ≤ exp (101 * t))
    (hQ : 0 < Q) (hQ' : Q ≤ exp (101 * t))
    (hmax : exp (20001 * t) ≤ log X)
    (hclose : |log (Z/X)| ≤ 104 * exp (100 * t)) :
    let N := ⌊Z/d⌋₊
    exp (20000 * t) ≤ log N ∧
      |log N - log X| + log Q + 1 ≤ 120 * exp (100 * t) := by
  intro N
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hdlog := (log_le_iff_le_exp hd0).mpr hd'
  have hQlog := (log_le_iff_le_exp hQ).mpr hQ'
  have hG := add_one_le_exp (100 * t)
  rw [log_div hZ.ne' hX.ne'] at hclose
  obtain ⟨hl, hu⟩ := abs_le.mp hclose
  have hroom : 200 * exp (20000 * t) ≤ log X :=
    (scaleGain (a := 200) (x := 20000 * t) (y := 20001 * t) (by linarith only [ht])).trans hmax
  have hG' : exp (100 * t) ≤ exp (20000 * t) :=
    exp_le_exp.mpr (by linarith only [ht])
  have hdiv : log (Z/d) = log Z - log d := log_div hZ.ne' hd0.ne'
  have hlow : 2 ≤ log (Z/d) := by
    linarith only [ht, hG, hG', hroom, hdiv, hl, hdlog]
  obtain ⟨_, hnl, hnu⟩ := scaleFloor (div_pos hZ hd0) hlow
  change log (Z/d) - 1 ≤ log N at hnl
  change log N ≤ log (Z/d) at hnu
  constructor
  · linarith only [ht, hG, hG', hroom, hdiv, hl, hdlog, hnl]
  · rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le]
    constructor
    · linarith only [ht, hG, hdiv, hl, hdlog, hQlog, hnl]
    · linarith only [ht, hG, hdiv, hu, log_nonneg hd, hQlog, hnu]

private theorem scaleHalf {a b E C : ℝ} (hb : 0 < b) (h : 2 * C * a ≤ E * b) :
    C * (a / b) ≤ E / 2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

private theorem scaleMR {t C C₀ E H N : ℝ} (ht : 1000 ≤ t)
    (hg : 100000 * t ≤ exp t)
    (hC : 0 ≤ C) (hC' : C ≤ exp t) (hC₀ : 0 ≤ C₀) (hC₀' : C₀ ≤ exp t)
    (hE : exp (-81 * t) ≤ E)
    (hH : 0 ≤ H) (hl : exp (98 * t) ≤ log H) (hu : log H ≤ exp (101 * t))
    (hN : exp (20000 * t) ≤ log N) :
    1 ≤ H * E ∧ E + C₀ * log (log H) / log H ≤ 2 * E ∧
    C * ((log H) ^ (1/3 : ℝ) / (E^2 * H ^ (E/25)) +
      1 / (E^2 * (log N) ^ (1/50 : ℝ))) ≤ E := by
  have he : 0 < E := (exp_pos _).trans_le hE
  have hL : 0 < log H := (exp_pos _).trans_le hl
  have hH0 : 0 < H := hL.trans_le (log_le_self hH)
  have hLN : 0 < log N := (exp_pos _).trans_le hN
  have hll := (log_le_iff_le_exp hL).mpr hu
  have htwo : 2 ≤ exp t := by linarith only [ht, hg]
  have hbudget : exp (17 * t) ≤ E * log H := by
    calc
      _ = exp (-81 * t) * exp (98 * t) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul hE hl (exp_pos _).le he.le
  have hlarge : 100000 * t ≤ E * log H :=
    hg.trans ((exp_le_exp.mpr (by linarith only [ht])).trans hbudget)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm H]
    have hLE := mul_le_mul_of_nonneg_left (log_le_self hH) he.le
    linarith only [ht, hlarge, hLE]
  · have hthreshold : C₀ * log (log H) / log H ≤ E := by
      apply (div_le_iff₀ hL).mpr
      calc
        _ ≤ C₀ * exp t :=
          mul_le_mul_of_nonneg_left (by linarith only [hll, hg, ht]) hC₀
        _ ≤ exp t * exp t := mul_le_mul_of_nonneg_right hC₀' (exp_pos _).le
        _ ≤ exp (17 * t) := by rw [← exp_add, exp_le_exp]; linarith only [ht]
        _ ≤ _ := hbudget
    linarith only [hthreshold]
  · have hroot : (log H) ^ (1/3 : ℝ) ≤ exp (101 * t) := by
      rw [rpow_def_of_pos hL, exp_le_exp]
      linarith only [hll, ht]
    have hdecay : exp (500 * t) ≤ H ^ (E/25) := by
      rw [rpow_def_of_pos hH0, exp_le_exp]
      linarith only [ht, hlarge]
    have hpow : exp (400 * t) ≤ (log N) ^ (1/50 : ℝ) := by
      rw [rpow_def_of_pos hLN, exp_le_exp]
      have hllN := (le_log_iff_exp_le hLN).mpr hN
      linarith only [hllN]
    have hsq : exp (-81 * t) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (exp_pos _).le hE 2
    have hc2 := mul_le_mul htwo hC' hC (exp_pos _).le
    have hm₁ : C * ((log H) ^ (1/3 : ℝ) / (E^2 * H ^ (E/25))) ≤ E / 2 := by
      apply scaleHalf (by positivity)
      calc
        _ ≤ exp t * exp t * exp (101 * t) :=
          mul_le_mul hc2 hroot (rpow_pos_of_pos hL _).le (by positivity)
        _ ≤ exp (-81 * t) * (exp (-81 * t) ^ 2 * exp (500 * t)) := by
          simp only [pow_two, ← exp_add, exp_le_exp]
          linarith only [ht]
        _ ≤ _ := mul_le_mul hE (mul_le_mul hsq hdecay (exp_pos _).le (sq_nonneg _))
          (by positivity) he.le
    have hm₂ : C * (1 / (E^2 * (log N) ^ (1/50 : ℝ))) ≤ E / 2 := by
      apply scaleHalf (by positivity)
      rw [mul_one]
      calc
        _ ≤ exp t * exp t := hc2
        _ ≤ exp (-81 * t) * (exp (-81 * t) ^ 2 * exp (400 * t)) := by
          simp only [pow_two, ← exp_add, exp_le_exp]
          linarith only [ht]
        _ ≤ _ := mul_le_mul hE (mul_le_mul hsq hpow (exp_pos _).le (sq_nonneg _))
          (by positivity) he.le
    rw [mul_add]
    linarith only [hm₁, hm₂]

private theorem scaleHT {t K E N Q u y : ℝ}
    (ht : 1000 ≤ t) (hK : 0 < K) (hK' : K ≤ exp t)
    (hE : exp (-81 * t) ≤ E)
    (hN : 0 ≤ N) (hN' : exp (20000 * t) ≤ log N)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ exp (101 * t))
    (hu : 1 ≤ u) (hu' : u ≤ exp t)
    (hy : 0 ≤ y) (hy' : exp (20000 * t) ≤ log y) :
    Q ≤ y ∧ 2 ≤ y ∧ u + 1 ≤ exp (sqrt (log y)) ∧
      120 * exp (100 * t) ≤ log y ∧
      6 * Q * (K * (u + 2) + 120 * exp (100 * t)) ≤ E * log y ∧
      4 * Q ≤ N * E := by
  have he : 0 < E := (exp_pos _).trans_le hE
  have h6 : 6 ≤ exp t := by linarith only [ht, add_one_le_exp t]
  have h4 : 4 ≤ exp t := by linarith only [h6]
  have hsize : exp (101 * t) ≤ log y :=
    (exp_le_exp.mpr (by linarith only [ht])).trans hy'
  have hr : 120 * exp (100 * t) ≤ exp (101 * t) :=
    scaleGain (by linarith only [ht])
  have hu2 : u + 2 ≤ exp (2 * t) := by
    have hd : 2 * exp t ≤ exp (2 * t) := scaleGain (by linarith only [ht])
    linarith only [hu', h6, hd]
  refine ⟨hQ'.trans (hsize.trans (log_le_self hy)), ?_, ?_, hr.trans hsize, ?_, ?_⟩
  · linarith only [ht, add_one_le_exp (101 * t), hsize, log_le_self hy]
  · have hs : exp (2 * t) ≤ sqrt (log y) := by
      apply le_sqrt_of_sq_le
      apply le_trans _ hy'
      rw [pow_two, ← exp_add, exp_le_exp]
      linarith only [ht]
    linarith only [hu2, hs, add_one_le_exp (sqrt (log y))]
  · have hku : K * (u + 2) ≤ exp (101 * t) := by
      calc
        _ ≤ exp t * exp (2 * t) :=
          mul_le_mul hK' hu2 (by linarith only [hu]) (exp_pos _).le
        _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith only [ht]
    have hsum : K * (u + 2) + 120 * exp (100 * t) ≤ exp (102 * t) := by
      have hd : 2 * exp (101 * t) ≤ exp (102 * t) := scaleGain (by linarith only [ht])
      linarith only [hku, hr, hd]
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    calc
      _ ≤ exp t * exp (101 * t) * exp (102 * t) :=
        mul_le_mul (mul_le_mul h6 hQ' hQ (exp_pos _).le) hsum (by positivity) (by positivity)
      _ ≤ exp (-81 * t) * exp (20000 * t) := by
        simp only [← exp_add, exp_le_exp]
        linarith only [ht]
      _ ≤ _ := mul_le_mul hE hy' (exp_pos _).le he.le
  · calc
      _ ≤ exp t * exp (101 * t) := mul_le_mul h4 hQ' hQ (exp_pos _).le
      _ ≤ exp (20000 * t) * exp (-81 * t) := by
        simp only [← exp_add, exp_le_exp]
        linarith only [ht]
      _ ≤ _ := mul_le_mul (hN'.trans (log_le_self hN)) hE (exp_pos _).le hN

private theorem scaleLower {t L : ℝ} (ht : 1000 ≤ t)
    (hl : (1/2 : ℝ) * exp (100 * t) ^ (199/200 : ℝ) ≤ L)
    (hu : L ≤ 2 * exp (100 * t)) :
    exp (99 * t) ≤ L ∧ L ≤ exp (101 * t) ∧ exp (-81 * t) ≤ L ^ (-4/5 : ℝ) := by
  rw [rpow_def_of_pos (exp_pos _), log_exp] at hl
  have hlow : exp (99 * t) ≤ L := by
    have h : 2 * exp (99 * t) ≤ exp (100 * t * (199/200)) :=
      scaleGain (by linarith only [ht])
    linarith only [hl, h]
  have hupp : L ≤ exp (101 * t) := hu.trans (scaleGain (by linarith only [ht]))
  have hL : 0 < L := (exp_pos _).trans_le hlow
  refine ⟨hlow, hupp, ?_⟩
  rw [rpow_def_of_pos hL, exp_le_exp]
  linarith only [ht, (log_le_iff_le_exp hL).mpr hupp]

private theorem scaleSmooth {X t u : ℝ} (hX : 0 < X)
    (hu : 1 ≤ u) (hu' : u ≤ exp t) (hmax : exp (20001 * t) ≤ log X) :
    log X = u * log (X ^ (1/u)) ∧ exp (20000 * t) ≤ log (X ^ (1/u)) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have heq : log X = u * log (X ^ (1/u)) := by
    rw [log_rpow hX]
    field_simp
  refine ⟨heq, (mul_le_mul_iff_right₀ hu0).mp ?_⟩
  rw [← heq]
  calc
    _ ≤ exp t * exp (20000 * t) := mul_le_mul_of_nonneg_right hu' (exp_pos _).le
    _ = exp (20001 * t) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := hmax

private theorem scaleStart (A : ℕ) (hA : 10000 ≤ A) (C C₀ K : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, 1000 ≤ t ∧ 100000 * t ≤ exp t ∧
      C ≤ exp t ∧ C₀ ≤ exp t ∧ K ≤ exp t ∧ 0 < X ∧
      (log X) ^ (1/(A : ℝ)) = exp (100 * t) ∧
      log (log X) ≤ exp t ∧ exp (20001 * t) ≤ log X := by
  have hA' : (10000 : ℝ) ≤ A := by exact_mod_cast hA
  have ha : 0 < (A : ℝ) := by linarith only [hA']
  let s : ℝ → ℝ := fun X => log (log X) / (100 * (A : ℝ))
  have hs : Tendsto s atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const (by positivity)
  have hratio := ((tendsto_exp_div_pow_atTop 1).comp hs).eventually_ge_atTop (100 * (A : ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hs.eventually_ge_atTop 1000,
      hs.eventually_ge_atTop C, hs.eventually_ge_atTop C₀,
      hs.eventually_ge_atTop K, hratio] with X hX ht hc hc₀ hk hratio'
  let t := s X
  have ht0 : 0 < t := by change 1000 ≤ t at ht; linarith only [ht]
  change 100 * (A : ℝ) ≤ exp t / t ^ 1 at hratio'
  rw [pow_one, le_div_iff₀ ht0] at hratio'
  have htA := mul_le_mul_of_nonneg_right hA' ht0.le
  have hg : 100000 * t ≤ exp t := by linarith only [hratio', htA, ht0]
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hlogX : 0 < log X := log_pos hX
  have heq : log (log X) = 100 * (A : ℝ) * t := by
    dsimp only [t, s]
    field_simp
  have ht' : s X ≤ exp t := by
    change t ≤ exp t
    linarith only [hg, ht0]
  refine ⟨t, ht, hg, hc.trans ht', hc₀.trans ht', hk.trans ht', hX0, ?_, heq.trans_le hratio', ?_⟩
  · rw [rpow_def_of_pos hlogX, heq]
    congr 1
    field_simp
  · apply (le_log_iff_exp_le hlogX).mp
    linarith only [htA, ht0, heq]

theorem eventually_scales (A : ℕ) (hA : 10000 ≤ A) (C C₀ K : ℝ)
    (hC : 1 < C) (hC₀ : 1 < C₀) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), window A X u Z D →
      ∀ q d : ℕ, 0 < q → (q : ℝ) ≤ Real.sqrt (Real.log D) → 0 < d → d ∣ q →
        Scales C C₀ K X u (X ^ (1/u)) (120 * graphScale A X) ((Real.log D) ^ (-4/5 : ℝ))
          ⌊Z / (d : ℝ)⌋₊ ⌊(subdivisionLength D : ℝ) / d⌋₊ (q/d) := by
  filter_upwards [scaleStart A hA C C₀ K] with X hx
  obtain ⟨t, ht, hg, hc, hc₀, hk, hX, hgraph, hll, hmax⟩ := hx
  change graphScale A X = exp (100 * t) at hgraph
  intro u Z D hw q d hq hqmax hd hdq
  obtain ⟨⟨hu, hu'⟩, hZ, hD, hclose, hl, hr⟩ := hw
  rw [hgraph] at hclose hl hr ⊢
  obtain ⟨hlow, hupp, hE⟩ := scaleLower ht hl hr
  let E := (log D) ^ (-4/5 : ℝ)
  let Q := q / d
  let N := ⌊Z / (d : ℝ)⌋₊
  let H := ⌊(subdivisionLength D : ℝ) / d⌋₊
  change exp (-81 * t) ≤ E at hE
  have hL : 1 ≤ log D := by linarith only [ht, hlow, add_one_le_exp (99 * t)]
  have hq' : (q : ℝ) ≤ exp (101 * t) :=
    hqmax.trans ((sqrt_le_self_iff.mpr (Or.inr hL)).trans hupp)
  have hdle := Nat.le_of_dvd hq hdq
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  have hd' : (d : ℝ) ≤ exp (101 * t) := (Nat.cast_le.mpr hdle).trans hq'
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q from Nat.div_pos hdle hd)
  have hQ' : (Q : ℝ) ≤ exp (101 * t) :=
    (Nat.cast_le.mpr (show Q ≤ q from Nat.div_le_self q d)).trans hq'
  have hNrange := scaleInterval ht hX hZ hd1 hd' hQ hQ' hmax hclose
  change exp (20000 * t) ≤ log N ∧
      |log N - log X| + log Q + 1 ≤ 120 * exp (100 * t) at hNrange
  have hHrange := scaleSubdivision ht hg (Nat.cast_pos.mpr hD) hd1 hd' hlow hupp
  change exp (98 * t) ≤ log H ∧ log H ≤ exp (101 * t) at hHrange
  have hH2 : (2 : ℝ) ≤ H := by
    linarith only [ht, add_one_le_exp (98 * t), hHrange.1, log_le_self (Nat.cast_nonneg H)]
  have hHpos : 0 < (H : ℝ) := by linarith only [hH2]
  have hNpos : 0 < (N : ℝ) :=
    (exp_pos _).trans_le (hNrange.1.trans (log_le_self (Nat.cast_nonneg N)))
  have hHN : (H : ℝ) ≤ N := by
    apply (log_le_log_iff hHpos hNpos).mp
    exact hHrange.2.trans ((exp_le_exp.mpr (by linarith only [ht])).trans hNrange.1)
  have hupp' := hu'.trans hll
  obtain ⟨hlog, hylog⟩ := scaleSmooth hX hu hupp' hmax
  obtain ⟨hHE, hth, hfr⟩ := scaleMR ht hg (zero_le_one.trans hC.le) hc
    (zero_le_one.trans hC₀.le) hc₀ hE hHpos.le hHrange.1 hHrange.2 hNrange.1
  obtain ⟨hQy, hy, huMax, hR, hcost, hsmall⟩ := scaleHT ht hK hk hE
    hNpos.le hNrange.1 hQ.le hQ' hu hupp' (rpow_pos_of_pos hX _).le hylog
  exact ⟨(exp_pos _).trans_le hE, by exact_mod_cast hH2, by exact_mod_cast hHN,
    hHE, hQy, hth, hfr, hy, hX, hlog, hNrange.2, huMax, hR, hcost, hsmall⟩

end AstraPrincipal


noncomputable section

namespace AstraPrincipal

open Finset MeasureTheory

lemma floor_integral_le_sum (g : ℝ → ℝ) (f : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ s, 0 ≤ g s) (hf : ∀ n, 0 ≤ f n) (hgf : ∀ s, 0 ≤ s → g s ≤ f ⌊s⌋₊) :
    (∫ s in T..2*T, g s) ≤ ∑ n ∈ Icc ⌊T⌋₊ (2 * ⌊T⌋₊ + 1), f n := by
  classical
  let N := ⌊T⌋₊
  let S := Icc N (2 * N + 1)
  let step (n : ℕ) : ℝ → ℝ :=
    (Set.Ico (n : ℝ) (n + 1 : ℝ)).indicator (fun _ => f n)
  let major (s : ℝ) := ∑ n ∈ S, step n s
  have hstep (n : ℕ) (_ : n ∈ S) : Integrable (step n) volume := by
    unfold step
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hstep0 (n : ℕ) (s : ℝ) : 0 ≤ step n s := by
    unfold step
    exact Set.indicator_nonneg (fun _ _ => hf n) s
  have hmajor : Integrable major volume := integrable_finsetSum S hstep
  have hmajor0 : 0 ≤ᵐ[volume] major :=
    Filter.Eventually.of_forall fun s => Finset.sum_nonneg fun n _ => hstep0 n s
  have hbound : g ≤ᵐ[volume.restrict (Set.Ioc T (2 * T))] major := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs0 := hT.trans hs.1.le
    have hlo : N ≤ ⌊s⌋₊ := Nat.floor_mono hs.1.le
    have hhi : ⌊s⌋₊ < 2 * N + 2 := by
      rw [Nat.floor_lt hs0]
      push_cast
      have ht : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
      linarith only [ht, hs.2]
    have hmem : ⌊s⌋₊ ∈ S := mem_Icc.mpr ⟨hlo, by omega⟩
    have hcell : s ∈ Set.Ico (⌊s⌋₊ : ℝ) (⌊s⌋₊ + 1 : ℝ) :=
      ⟨Nat.floor_le hs0, Nat.lt_floor_add_one s⟩
    calc
      g s ≤ f ⌊s⌋₊ := hgf s hs0
      _ = step ⌊s⌋₊ s := (Set.indicator_of_mem hcell (fun _ => f ⌊s⌋₊)).symm
      _ ≤ major s := Finset.single_le_sum (f := fun n => step n s) (fun n _ => hstep0 n s) hmem
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2*T)]
  refine (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall hg) hmajor.integrableOn hbound).trans ?_
  refine (MeasureTheory.setIntegral_le_integral hmajor hmajor0).trans ?_
  unfold major
  rw [MeasureTheory.integral_finsetSum S hstep]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro n _
  unfold step
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_smul]

lemma short_real_bound (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    |∑ n ∈ Ioc ⌊s⌋₊ ⌊s + h⌋₊, w n| ≤ |block w ⌊s⌋₊ ⌊h⌋₊| + 1 := by
  rw [block_eq]
  have hlo : ⌊s⌋₊ + ⌊h⌋₊ ≤ ⌊s + h⌋₊ := by
    rw [Nat.le_floor_iff (add_nonneg hs hh), Nat.cast_add]
    exact add_le_add (Nat.floor_le hs) (Nat.floor_le hh)
  have hhi : ⌊s + h⌋₊ < ⌊s⌋₊ + ⌊h⌋₊ + 2 := by
    rw [Nat.floor_lt (add_nonneg hs hh)]
    push_cast
    linarith only [Nat.lt_floor_add_one s, Nat.lt_floor_add_one h]
  rcases (show ⌊s + h⌋₊ = ⌊s⌋₊ + ⌊h⌋₊ ∨ ⌊s + h⌋₊ = ⌊s⌋₊ + ⌊h⌋₊ + 1 by omega) with heq | heq
  · rw [heq]
    exact le_add_of_nonneg_right zero_le_one
  · rw [heq, Finset.sum_Ioc_succ_top (Nat.le_add_right _ _) w]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hw _))

lemma centered_char (y c : ℝ) (Q n : ℕ) :
    ((smooth y n - c : ℝ) : ℂ) * (1 : DirichletCharacter ℂ Q) (n : ZMod Q) =
      ((unitWeight Q n * (smooth y n - c) : ℝ) : ℂ) := by
  by_cases hn : n.Coprime Q
  · have hunit := (ZMod.isUnit_iff_coprime n Q).mpr hn
    rw [MulChar.one_apply hunit, unitWeight, ite_eq_left hn, mul_one, one_mul]
  · have hunit := mt (ZMod.isUnit_iff_coprime n Q).mp hn
    rw [MulChar.map_nonunit _ hunit, unitWeight, ite_eq_right hn, mul_zero, zero_mul,
      Complex.ofReal_zero]

lemma mean_le {T h y c E : ℝ} {Q : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hE : 0 < E) (hHE : 1 ≤ (⌊h⌋₊ : ℝ) * E) (hHN : ⌊h⌋₊ ≤ ⌊T⌋₊)
    (hdisc : (∑ s ∈ Ioc ⌊T⌋₊ (2 * ⌊T⌋₊),
      |block (fun n => unitWeight Q n * (smooth y n - c)) s ⌊h⌋₊|) ≤
        13 * (⌊T⌋₊ : ℝ) * ⌊h⌋₊ * E) :
    mean T h y c Q ≤ 24 * E := by
  let N := ⌊T⌋₊
  let H := ⌊h⌋₊
  let w := fun n => unitWeight Q n * (smooth y n - c)
  have hw (n : ℕ) : |w n| ≤ 1 := by
    have ha := smooth_bounds y n
    have hn : |smooth y n - c| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hc.1, hc.2, ha.1, ha.2]
    unfold w
    rw [abs_mul, abs_of_nonneg (unit_bounds Q n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit_bounds Q n).2).trans hn
  let g := fun s : ℝ => ‖∑ n ∈ Ioc ⌊s⌋₊ ⌊s+h⌋₊,
    ((smooth y n - c : ℝ) : ℂ) * (1 : DirichletCharacter ℂ Q) (n : ZMod Q)‖
  let f := fun n : ℕ => |block w n H| + 1
  have hgf (s : ℝ) (hs : 0 ≤ s) : g s ≤ f ⌊s⌋₊ := by
    unfold g
    simp_rw [centered_char]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact short_real_bound w hw hs hh.le
  have hsum := floor_integral_le_sum g f hT.le (fun _ => norm_nonneg _)
    (fun n => add_nonneg (abs_nonneg _) zero_le_one) hgf
  have hhn : (H : ℝ) ≤ N := by exact_mod_cast hHN
  have hH1 : 1 ≤ (H : ℝ) := by
    have hpos : 0 < H := by
      by_contra! hz
      have : ⌊h⌋₊ = 0 := Nat.eq_zero_of_le_zero hz
      rw [this, Nat.cast_zero, zero_mul] at hHE
      exact (not_le_of_gt zero_lt_one) hHE
    exact_mod_cast Nat.succ_le_of_lt hpos
  have hscale : (N : ℝ) ≤ (N : ℝ) * H * E := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hHE
  have hsum' : (∑ n ∈ Icc N (2 * N + 1), f n) ≤ 24 * (N : ℝ) * H * E := by
    unfold f
    rw [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      show 2 * N + 1 + 1 - N = N + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : N ≤ 2 * N + 1),
      ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : N ≤ 2 * N)]
    push_cast
    change (∑ s ∈ Ioc N (2 * N), |block w s H|) ≤ 13 * (N : ℝ) * H * E at hdisc
    linarith only [hdisc, hscale, hhn, hH1, block_bound w hw N H, block_bound w hw (2 * N + 1) H]
  change (∫ s in T..(2*T), g s) / (T*h) ≤ _
  rw [div_le_iff₀ (mul_pos hT hh)]
  refine (hsum.trans hsum').trans ?_
  calc
    _ = 24 * E * ((N : ℝ) * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.floor_le hT.le) (Nat.floor_le hh.le) (Nat.cast_nonneg H) hT.le)
      (by positivity)

end AstraPrincipal

end


open AstraPrincipal

set_option maxHeartbeats 1200000 in
theorem Conjectures.Erdos.AdjacentSmoothLogpowerPrincipalCharacterRate : (by
  classical
  exact ∀ (rho : ℝ → ℝ) (A : ℕ), 10000 ≤ A →
    (∀ u, rho u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ u, u ≤ 1 → rho u = 1) →
    (∀ u v, 1 ≤ u → 1 ≤ v → |rho u - rho v| ≤ |Real.log u - Real.log v|) →
    let largestPrime (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)
    let smoothIndicator (y : ℝ) (n : ℕ) : ℝ := if (largestPrime n : ℝ) ≤ y then 1 else 0
    let cutoffU (X : ℝ) : ℝ := Real.log (Real.log X)
    let graphScale (A : ℕ) (X : ℝ) : ℝ := (Real.log X) ^ (1 / (A : ℝ))
    let AppendixWindow (A : ℕ) (X u Z : ℝ) (D : ℕ) : Prop :=
      u ∈ Set.Icc (1 : ℝ) (cutoffU X) ∧ 0 < Z ∧ 0 < D ∧
        |Real.log (Z/X)| ≤ 104 * graphScale A X ∧
        (1/2 : ℝ) * (graphScale A X) ^ (199/200 : ℝ) ≤ Real.log D ∧
        Real.log D ≤ 2 * graphScale A X
    let shortOpen {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊, f n
    let frozenCenteredLabel (X u : ℝ) (n : ℕ) : ℝ :=
      smoothIndicator (X ^ (1/u)) n - rho u
    let subdivisionLength (D : ℕ) : ℕ := ⌊(D : ℝ) * (Real.log D) ^ (-20 : ℝ)⌋₊
    let characterWindowMean (X u Z : ℝ) (D q d : ℕ)
        (χ : DirichletCharacter ℂ (q / d)) : ℝ :=
      let T := Z / d
      let H := (subdivisionLength D : ℝ) / d
      (∫ s in T..(2*T), ‖shortOpen
        (fun n => (frozenCenteredLabel X u n : ℂ) * χ (n : ZMod (q / d))) s H‖) / (T * H)
    let CharacterRate (A : ℕ) (principal : Bool) : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ (u Z : ℝ) (D : ℕ), AppendixWindow A X u Z D →
        ∀ q d : ℕ, 0 < q → (q : ℝ) ≤ Real.sqrt (Real.log D) → 0 < d → d ∣ q →
        ∀ χ : DirichletCharacter ℂ (q / d), (χ = 1 ↔ principal = true) →
          characterWindowMean X u Z D q d χ ≤ K * (Real.log D) ^ (-4/5 : ℝ)
    let Principal : Prop := by
      classical
      exact ∀ (N H q : ℕ) (a : ℕ → ℝ) (c eA eI : ℝ) (B : ℕ → ℝ),
        0 < N → 0 < q →
        (∀ d : ℕ, d ∣ q → ∀ m : ℕ, a (d * m) = a m) →
        (∀ d : ℕ, d ∣ q → |∑ m ∈ Finset.Ioc (N / d) ((2 * N) / d), (a m - c)| ≤ B d) →
        let unit : ℕ → ℝ := fun n => if Nat.Coprime n q then 1 else 0
        let coeff : ℕ → ℝ := fun n => unit n * a n
        let osc : (ℕ → ℝ) → ℝ := fun w =>
          ∑ s ∈ Finset.Ioc N (2 * N),
            |(∑ k ∈ Finset.Icc 1 H, w (s + k)) -
              ((H : ℝ) / N) * ∑ n ∈ Finset.Ioc N (2 * N), w n|
        osc coeff ≤ eA → osc unit ≤ eI →
        (∑ s ∈ Finset.Ioc N (2 * N),
          |∑ k ∈ Finset.Icc 1 H, unit (s + k) * (a (s + k) - c)|) ≤
            eA + |c| * eI + (H : ℝ) * ∑ T ∈ q.primeFactors.powerset, B (T.prod id)
    let IsMultiplicative {R : Type} [Monoid R] (f : ℕ → R) : Prop :=
      f 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m * f n
    let shortClosed {R : Type} [AddCommMonoid R] (f : ℕ → R) (x h : ℝ) : R :=
      ∑ n ∈ Finset.Icc ⌈x⌉₊ ⌊x+h⌋₊, f n
    let MRTheoremOne : Prop :=
      ∃ C C₀ : ℝ, 1 < C ∧ 1 < C₀ ∧ ∀ (f : ℕ → ℝ), IsMultiplicative f →
        (∀ n, 0 < n → |f n| ≤ 1) → ∀ X h δ : ℝ, 2 ≤ h → h ≤ X → 0 < δ →
        ((Finset.Icc ⌈X⌉₊ ⌊2*X⌋₊).filter (fun x : ℕ => δ + C₀ * Real.log (Real.log h) / Real.log h <
          |shortClosed f (x : ℝ) h / h - shortClosed f X X / X|)).card ≤
          C * X * ((Real.log h) ^ (1/3 : ℝ) / (δ^2 * h ^ (δ/25)) +
            1 / (δ^2 * (Real.log X) ^ (1/50 : ℝ)))
    let empirical (X : ℝ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n)/X
    let normalizedSmoothCount (X y : ℝ) : ℝ := empirical X (smoothIndicator y)
    let HildebrandTenenbaum : Prop :=
      ∃ K : ℝ, 0 < K ∧ ∀ X y : ℝ, 0 < X → 2 ≤ y →
        let u := Real.log X / Real.log y
        1 ≤ u → u ≤ Real.exp (Real.sqrt (Real.log y)) →
          |normalizedSmoothCount X y - rho u| ≤ K * rho u * Real.log (u + 1) / Real.log y
    Principal → MRTheoremOne → HildebrandTenenbaum → CharacterRate A true) := by
  classical
  intro rho A hA hrho hone hlip
  refine fun hp hmr hht => ?_
  change principalInput at hp
  change (∃ C C₀ : ℝ, 1 < C ∧ 1 < C₀ ∧ mrInput C C₀) at hmr
  change (∃ K : ℝ, 0 < K ∧ htInput rho K) at hht
  obtain ⟨C, C₀, hC, hC₀, hmr⟩ := hmr
  obtain ⟨K, hK, hht⟩ := hht
  refine ⟨24, by norm_num, ?_⟩
  filter_upwards [eventually_scales A hA C C₀ K hC hC₀ hK] with X hsc
  intro u Z D hwin q d hq hqD hd hdq χ hχ
  change window A X u Z D at hwin
  have hprincipal : χ = 1 := hχ.mpr rfl
  subst χ
  have sc := hsc u Z D hwin q d hq hqD hd hdq
  have hQ : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  have hH := lt_of_lt_of_le (by decide : 0 < 2) sc.hH
  have hN := hH.trans_le sc.hHN
  have hB := htDivisorBound hrho hone hlip hK hht hN hQ sc.hy hwin.1.1
    sc.hlog sc.hdist sc.huMax sc.hR sc.hcost sc.hsmall
  have hdisc := principal_discrete sc hp hmr hQ (hrho u) hB
  have hT : 0 < Z / (d : ℝ) := div_pos hwin.2.1 (by positivity)
  have hh : 0 < (subdivisionLength D : ℝ) / d := zero_lt_one.trans_le (Nat.floor_pos.mp hH)
  exact mean_le hT hh (hrho u) sc.hE sc.hHE sc.hHN hdisc
