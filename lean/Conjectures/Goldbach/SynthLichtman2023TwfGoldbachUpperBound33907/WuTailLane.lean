import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailGrid
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailKernel

/- SPDX-License-Identifier: Apache-2.0
   One simultaneous upper bound controls an arbitrary number of pairs of
   steps. Use geometric decay beyond the top of the finite table. -/

open Set
noncomputable section
namespace WuChen.Tail

structure Majorant (m N : ℕ) (r : ℝ) (f : ℝ → ℝ) (F Y M I J : ℕ → ℝ) : Prop where
  seed : Covers m 2 f F (N + 2 * m)
  initial : Charges m 2 r F Y (N + 2 * m)
  even : Charges m 3 r M I (N + 2 * m)
  odd : Charges m 2 r I J (N + 2 * m)
  nn : ∀ i, 0 ≤ M i
  close : ∀ i, i ≤ N → Y (2 * m + i) + J (2 * m + i) ≤ M i
  escape : ∀ i, N < i → i ≤ N + 2 * m → 4 / 3 * (point m 3 i - 1) ^ 2 ≤ M i

variable {m N i j k K : ℕ} {a r x : ℝ} {f g : ℝ → ℝ} {F Y M I J U : ℕ → ℝ}

theorem Majorant.pair (q : Majorant m N r f F Y M I J)
    (hm : 0 < m) (hr : 0 ≤ r) (hg : Regular 3 g) (hc : Covers m 3 g M (N + 2 * m)) :
    Covers m 3 (step 2 r (step 3 r g)) (fun i => J (2 * m + i)) N :=
  q.odd.odd_step hm hr (step_regular (by norm_num) hr hg (by norm_num))
    (q.even.even_step hm hr hg hc)

theorem Majorant.covers (q : Majorant m N r f F Y M I J)
    (hm : 0 < m) (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (n : ℕ) :
    Covers m 3 (partialOdd r f n) M (N + 2 * m) := by
  induction n with
  | zero =>
    intro i _ x _ _
    simpa only [partialOdd, Finset.range_zero, Finset.sum_empty] using q.nn i
  | succ n ih =>
    intro i hi x hx hxi
    by_cases hi' : i ≤ N
    · rw [partialOdd_succ, billed_pair hr hf n hx]
      exact (add_le_add (q.initial.odd_step hm hr hf q.seed i hi' x hx hxi)
        (q.pair hm hr (partialOdd_regular hr hf n) ih i hi' x hx hxi)).trans (q.close i hi')
    · have hh := odd_tail_sum hr hf h 0 (Finset.range (n + 1)) (fun i _ => Nat.zero_le i) hx
      rw [pow_zero, mul_one] at hh
      refine hh.trans (le_trans ?_ (q.escape i (lt_of_not_ge hi') hi))
      gcongr
      linarith

theorem Majorant.bill (q : Majorant m N r f F Y M I J)
    (hm : 0 < m) (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (n : ℕ) :
    Covers m 3 (billed r f n) (fun i => J (2 * m + i)) N := by
  intro i hi x hx hxi
  rw [billed_pair hr hf n hx]
  exact q.pair hm hr (partialOdd_regular hr hf n) (q.covers hm hr hf h n) i hi x hx hxi

theorem point_add (m : ℕ) (a : ℝ) (i j : ℕ) :
    point m (point m a i) j = point m a (i + j) := by
  unfold point
  push_cast
  ring

theorem Regular.restrict (hf : Regular a f) (h : a ≤ x) : Regular x f :=
  ⟨hf.cont.mono (Ici_subset_Ici.mpr h), fun w hw => hf.nn w (h.trans hw)⟩

theorem Covers.shift (hc : Covers m a f U N) (hk : k + K ≤ N) :
    Covers m (point m a k) f (fun i => U (k + i)) K := by
  intro i hi x hx hxi
  rw [point_add] at hxi
  exact hc (k + i) (by omega) x ((point_le m a k).trans hx) hxi

theorem Majorant.bill_even (q : Majorant m N r f F Y M I J)
    (hm : 0 < m) (hr : 0 ≤ r) (hf : Regular 2 f)
    (h : ∀ w : ℝ, 2 ≤ w → f w ≤ w - 1) (n : ℕ) (hk : k + K ≤ N)
    (hu : Charges m (point m 3 k) r (fun i => J (2 * m + (k + i))) U K) :
    Covers m (point m 2 k) (step (point m 3 k) r (billed r f n)) U K := by
  intro i hi x hx hxi
  have h3 := point_le m 3 k
  refine hu.step_le hm (by linarith) hr ((billed_regular hr hf n).restrict h3)
    ((q.bill hm hr hf h n).shift hk) hi ?_ ?_
  · rw [point_adjacent]
    linarith
  · rw [point_add, point_adjacent]
    rw [point_add] at hxi
    linarith

def units (D : ℕ) (U : ℕ → ℕ) (i : ℕ) : ℝ := (U i : ℝ) / D

def ChargeAt (base : ℕ) (U V : ℕ → ℕ) (i : ℕ) : Prop :=
  V i * (base + i) + U (i + 1) ≤ V (i + 1) * (base + i)

instance (base : ℕ) (U V : ℕ → ℕ) (i : ℕ) : Decidable (ChargeAt base U V i) := by
  unfold ChargeAt
  infer_instance

theorem charges_of_nat {D base : ℕ} {A B : ℕ → ℕ}
    (hD : 0 < D) (hb : 0 < base) (heq : (base : ℝ) = m * (a - 1 + r))
    (hc : ∀ i, i < N → ChargeAt base A B i) :
    Charges m a r (units D A) (units D B) N := by
  refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
  intro i hi
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hb' : 0 < (base : ℝ) + i := by positivity
  have h : (B i : ℝ) * (base + (i : ℝ)) + A (i + 1) ≤ B (i + 1) * (base + (i : ℝ)) := by
    exact_mod_cast (show B i * (base + i) + A (i + 1) ≤ B (i + 1) * (base + i) from hc i hi)
  unfold units
  rw [← heq]
  field_simp
  nlinarith only [h]

def extension (m N D : ℕ) (Y J : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ N then Y (2 * m + i) + J (2 * m + i)
  else 4 * D * (2 * m + i) ^ 2 / (3 * m ^ 2) + 1

theorem upper_extension {D : ℕ} {A B : ℕ → ℕ} (hm : 0 < m) (hD : 0 < D) (hi : N < i) :
    4 / 3 * (point m 3 i - 1) ^ 2 ≤ units D (extension m N D A B) i := by
  have h₁ : 4 * D * (2 * m + i) ^ 2 ≤ 3 * m ^ 2 * extension m N D A B i := by
    rw [extension, ite_eq_right hi.not_ge]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le
  have h : 4 * (D : ℝ) * (2 * (m : ℝ) + i) ^ 2 ≤
      3 * (m : ℝ) ^ 2 * extension m N D A B i := by exact_mod_cast h₁
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold point units
  field_simp
  nlinarith only [h]

theorem majorant_of_nat {D R : ℕ} {A B C E : ℕ → ℕ}
    (hm : 0 < m) (hD : 0 < D)
    (hf : Covers m 2 f (units D A) (N + 2 * m))
    (hc : ∀ i, i < N + 2 * m →
      ChargeAt ((1 + R) * m) A B i ∧
      ChargeAt ((2 + R) * m) (extension m N D B E) C i ∧
      ChargeAt ((1 + R) * m) C E i) :
    Majorant m N R f (units D A) (units D B) (units D (extension m N D B E))
      (units D C) (units D E) := by
  refine ⟨hf,
    charges_of_nat hD (by positivity) ?_ (fun i hi => (hc i hi).1),
    charges_of_nat hD (by positivity) ?_ (fun i hi => (hc i hi).2.1),
    charges_of_nat hD (by positivity) ?_ (fun i hi => (hc i hi).2.2),
    fun i => div_nonneg (by positivity) (by positivity), ?_,
    fun i hi _ => upper_extension hm hD hi⟩
  · push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring
  · intro i hi
    unfold units
    rw [extension, ite_eq_left hi, Nat.cast_add, add_div]

theorem shifted_charges {D R : ℕ} {A B : ℕ → ℕ} (hm : 0 < m) (hD : 0 < D)
    (hc : ∀ i, i < K →
      ChargeAt ((2 + R) * m + k) (fun j => A (2 * m + (k + j))) B i) :
    Charges m (point m 3 k) R (fun i => units D A (2 * m + (k + i))) (units D B) K := by
  refine charges_of_nat hD (by positivity) ?_ hc
  unfold point
  push_cast
  field_simp
  ring

def simpson (x : ℝ) : ℝ :=
  (x - 1) * (x ^ 2 + 10 * x + 1) / (6 * x * (x + 1))

set_option maxHeartbeats 800000 in
theorem simpson_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => simpson y - Real.log y)
      ((x - 1) ^ 4 / (6 * x ^ 2 * (x + 1) ^ 2)) x := by
  have h := hasDerivAt_id' x
  have ha := (h.sub_const 1).mul (((h.pow 2).add (h.const_mul 10)).add_const 1)
  have hb := (h.const_mul 6).mul (h.add_const 1)
  have hc : 6 * x * (x + 1) ≠ 0 := by positivity
  convert (ha.div hb hc).sub (h.log hx.ne') using 1
  · rfl
  · norm_num [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    field_simp
    ring

theorem log_le_simpson {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ simpson x := by
  have hp : ∀ y ∈ Ici (1 : ℝ), 0 < y := fun _ hy => zero_lt_one.trans_le hy
  have h : MonotoneOn (fun y => simpson y - Real.log y) (Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => (y - 1) ^ 4 / (6 * y ^ 2 * (y + 1) ^ 2))
      (convex_Ici _) (fun y hy => (simpson_deriv (hp y hy)).continuousAt.continuousWithinAt)
      (fun y hy => (simpson_deriv (hp y (interior_subset hy))).hasDerivWithinAt)
      (fun _ _ => by positivity)
  have he := h (show (1 : ℝ) ∈ Ici 1 by simp) hx hx
  change simpson 1 - Real.log 1 ≤ simpson x - Real.log x at he
  rw [show simpson 1 = 0 by norm_num [simpson], Real.log_one, sub_zero] at he
  exact sub_nonneg.mp he

def logNat (D p q : ℕ) : ℕ :=
  D * (p - q) * (p ^ 2 + 10 * p * q + q ^ 2) / (6 * p * q * (p + q)) + 1

theorem logNat_upper {D p q : ℕ} (hD : 0 < D) (hp : 0 < p) (hq : 0 < q) :
    max 0 (Real.log ((p : ℝ) / q)) ≤ (logNat D p q : ℝ) / D := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  refine max_le (by positivity) ?_
  by_cases h : q ≤ p
  · have hl : 1 ≤ (p : ℝ) / q := (one_le_div hq').mpr (by exact_mod_cast h)
    have h₁ : D * (p - q) * (p ^ 2 + 10 * p * q + q ^ 2) ≤
        6 * p * q * (p + q) * logNat D p q :=
      (Nat.lt_mul_div_succ _ (by positivity)).le
    have h₂ : (D : ℝ) * ((p : ℝ) - q) * ((p : ℝ) ^ 2 + 10 * p * (q : ℝ) + (q : ℝ) ^ 2) ≤
        6 * (p : ℝ) * q * ((p : ℝ) + q) * logNat D p q := by
      rw [← Nat.cast_sub h]
      exact_mod_cast h₁
    apply (log_le_simpson hl).trans
    unfold simpson
    field_simp
    nlinarith only [h₂]
  · have hl : (p : ℝ) / q ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast (lt_of_not_ge h).le)
    exact (Real.log_nonpos (by positivity) hl).trans (by positivity)

def capNum (i : ℕ) : ℕ := if i ≤ 166 then 58245 * 200 else i + 600

def capDen (i : ℕ) : ℕ := if i ≤ 166 then 58245 * 200 - 15200 * (i + 400) else 200

theorem numerical_cap (i : ℕ) :
    0 < capDen i ∧ capDen i < capNum i ∧
    upper (58245 / 100000) (152 / 1000) (point 200 2 i) ≤ (capNum i : ℝ) / capDen i := by
  have hv := point_le 200 2 i
  by_cases hi : i ≤ 166
  · simp only [capNum, capDen, ite_eq_left hi]
    refine ⟨by omega, by omega, ?_⟩
    have hi' : (i : ℝ) ≤ 166 := by exact_mod_cast hi
    have h₁ : 15200 * (i + 400) ≤ 58245 * 200 := by omega
    have h₂ : 0 < (11649000 : ℝ) - 15200 * (i + (400 : ℝ)) := by linarith
    have h₃ : 0 < 58245 / 100000 - 152 / 1000 * point 200 2 i := by
      norm_num [point]
      linarith
    refine (upper_le_cap (by norm_num) h₃).trans_eq ?_
    rw [Nat.cast_sub h₁]
    push_cast
    apply (div_eq_div_iff h₃.ne' h₂.ne').mpr
    norm_num [point]
    ring
  · simp only [capNum, capDen, ite_eq_right hi]
    refine ⟨by omega, by omega, (upper_le (by norm_num) _ hv).trans_eq ?_⟩
    norm_num [point]
    ring

def rungNat (S R C i : ℕ) : ℕ :=
  logNat S ((capNum i + R * capDen i - capDen i) * C)
    ((58245 + R * C - C) * capDen i)

def seedNat (S R i : ℕ) : ℕ :=
  (rungNat S R 24450 i + rungNat S R 15200 i) / 2 + 1

theorem ratio_scaled (R : ℕ) {C l h : ℕ}
    (hC : 0 < C) (hc : 2 * C ≤ 58245) (hl : h < l) (hh : 0 < h) :
    ((l : ℝ) / h - 1 + R) / (58245 / (C : ℝ) - 1 + R) =
    (((l + R * h - h) * C : ℕ) : ℝ) / (((58245 + R * C - C) * h : ℕ) : ℝ) := by
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hc' : 2 * (C : ℝ) ≤ 58245 := by exact_mod_cast hc
  have hd : 0 < 58245 / (C : ℝ) - 1 + R := by
    linarith [(le_div_iff₀ hC').mpr hc', Nat.cast_nonneg (α := ℝ) R]
  have hn : 0 < (58245 + R * C - C) * h := Nat.mul_pos (by omega) hh
  apply (div_eq_div_iff hd.ne' (Nat.cast_ne_zero.mpr hn.ne')).mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show h ≤ l + R * h by omega),
    Nat.cast_sub (show C ≤ 58245 + R * C by omega)]
  push_cast
  field_simp
  ring

theorem rungNat_upper {S C : ℕ} (hS : 0 < S) (R i : ℕ) (hC : 0 < C) (hc : 2 * C ≤ 58245)
    {c : ℝ} (he : (58245 : ℝ) / 100000 / c = 58245 / C) :
    rung (58245 / 100000) c (152 / 1000) R (point 200 2 i) ≤
      (rungNat S R C i : ℝ) / S := by
  obtain ⟨hh, hl, hu⟩ := numerical_cap i
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hc' : 2 * (C : ℝ) ≤ 58245 := by exact_mod_cast hc
  have hd : 0 < 58245 / (C : ℝ) - 1 + R := by
    linarith [(le_div_iff₀ hC').mpr hc', Nat.cast_nonneg (α := ℝ) R]
  have h₁ : 0 < upper (58245 / 100000) (152 / 1000) (point 200 2 i) - 1 + R := by
    linarith [upper_gt_one (show (0 : ℝ) < 58245 / 100000 by norm_num)
      (show (0 : ℝ) < 152 / 1000 by norm_num) (point_le 200 2 i), Nat.cast_nonneg (α := ℝ) R]
  have h₂ : 0 < (capNum i + R * capDen i - capDen i) * C := Nat.mul_pos (by omega) hC
  have h₃ : 0 < (58245 + R * C - C) * capDen i := Nat.mul_pos (by omega) hh
  unfold rung rungNat
  rw [he]
  refine (le_trans ?_ (logNat_upper hS h₂ h₃))
  rw [← ratio_scaled R hC hc hl hh]
  exact max_le_max le_rfl (Real.log_le_log (div_pos h₁ hd)
    (div_le_div_of_nonneg_right (by linarith) hd.le))

theorem seedNat_covers {S : ℕ} (hS : 0 < S) (R N : ℕ) :
    Covers 200 2 (seed (58245 / 100000) (2445 / 10000) (152 / 1000) R)
      (units S (seedNat S R)) N := by
  intro i _ x hx hxi
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have h₁ := rungNat_upper (C := 24450) (c := 2445 / 10000) hS R i
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := rungNat_upper (C := 15200) (c := 152 / 1000) hS R i
    (by norm_num) (by norm_num) (by norm_num)
  have h₃ : rungNat S R 24450 i + rungNat S R 15200 i ≤ 2 * seedNat S R i :=
    (Nat.lt_mul_div_succ _ (by norm_num : 0 < 2)).le
  have h₄ : (rungNat S R 24450 i : ℝ) + rungNat S R 15200 i ≤ 2 * (seedNat S R i : ℝ) := by
    exact_mod_cast h₃
  have hm := seed_mono (show (0 : ℝ) < 2445 / 10000 by norm_num)
    (show (0 : ℝ) < 152 / 1000 by norm_num) (D := 58245 / 100000)
    (by norm_num) (by norm_num) (Nat.cast_nonneg (α := ℝ) R)
  refine (hm hx (point_le 200 2 i) hxi).trans ?_
  unfold seed units
  refine (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [h₄]

def allOk (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => allOk f a n && f (a + n)

theorem allOk_mono {f : ℕ → Bool} {a n i : ℕ} (h : allOk f a n = true)
    (hai : a ≤ i) (hi : i < a + n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allOk, Bool.and_eq_true] at h
    by_cases h' : i = a + n
    · exact h' ▸ h.2
    · exact ih h.1 (by omega)

theorem allOk_add {f : ℕ → Bool} {a n k : ℕ} (h : allOk f a n = true)
    (h' : allOk f (a + n) k = true) : allOk f a (n + k) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [allOk, Bool.and_eq_true] at h'
    rw [Nat.add_succ, allOk, Bool.and_eq_true, ← Nat.add_assoc]
    exact ⟨ih h'.1, h'.2⟩

def ordinate (B : ℕ → ℕ) (s i : ℕ) : ℕ :=
  (B (i / 100) >>> ((i % 100) * 108 + s)) % 68719476736

def lane (R : ℕ) (B : ℕ → ℕ) (i : ℕ) : Bool :=
  let F := seedNat 1000000000 R
  let Y := ordinate B 0
  let I := ordinate B 36
  let J := ordinate B 72
  decide (ChargeAt ((1 + R) * 200) F Y i ∧
    ChargeAt ((2 + R) * 200) (extension 200 1000 1000000000 Y J) I i ∧
    ChargeAt ((1 + R) * 200) I J i)

def profile (R : ℕ) : ℝ → ℝ := seed (58245 / 100000) (2445 / 10000) (152 / 1000) R

theorem lane_majorant {R : ℕ} {B : ℕ → ℕ} (h : allOk (lane R B) 0 1400 = true) :
    Majorant 200 1000 R (profile R) (units 1000000000 (seedNat 1000000000 R))
      (units 1000000000 (ordinate B 0))
      (units 1000000000 (extension 200 1000 1000000000 (ordinate B 0) (ordinate B 72)))
      (units 1000000000 (ordinate B 36)) (units 1000000000 (ordinate B 72)) := by
  refine majorant_of_nat (by norm_num) (by norm_num) (seedNat_covers (by norm_num) R _) ?_
  intro i hi
  exact of_decide_eq_true (allOk_mono h (Nat.zero_le i) hi)

theorem profile_regular (R : ℕ) : Regular 2 (profile R) :=
  seed_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)

theorem profile_le (R : ℕ) (x : ℝ) (hx : 2 ≤ x) : profile R x ≤ x - 1 :=
  seed_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) x hx

end WuChen.Tail
