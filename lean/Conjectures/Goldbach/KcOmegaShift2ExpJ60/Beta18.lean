import Mathlib

/-!
# Sharp 13-cell combinatorial weights and exponential tail bound for `j ≥ 60`

We use 12 marking-chain thresholds `k ∈ {7, 8, ..., 18}` partitioning the log-log prime
scale `(0, 1]` into 13 cells (`Fin 13`) with exact rational weights over denominator `2000`:
- `thetaN = [111, 199, 272, 333, 384, 428, 466, 499, 529, 555, 578, 599]`
- `wN     = [111, 88, 73, 61, 51, 44, 38, 33, 30, 26, 23, 21, 1401]`.

Every threshold satisfies `thetaQ r < (k_r - 6) / (2 k_r + 4)`, matching the sharp
Appendix C contraction range (`ι * k > 2 * F`, without `+ ϱ`).
An exact `ℕ`-scaled 12-step dynamic program verifies:
- `badMassQ 59 < 2223 / 10000 < exp(-60 / 40)`
- `badMassQ 60 < 2013 / 10000 < exp(-61 / 40)`
and a termwise step-ratio bound
`badMassQ (n + 1) ≤ (61 / 44) * (1401 / 2000) * badMassQ n < exp(-1 / 40) * badMassQ n`
for `n ≥ 60` proves `badMassR (j - 1) < exp(-j / 40)` for every `j ≥ 60`.
-/

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18

open Finset
open scoped BigOperators

/-! ### 1. Exact rational thresholds and 13-cell weights -/

def kThr (r : Fin 12) : ℕ := r.val + 7

def thetaN : Fin 12 → ℕ
  | ⟨0, _⟩ => 111
  | ⟨1, _⟩ => 199
  | ⟨2, _⟩ => 272
  | ⟨3, _⟩ => 333
  | ⟨4, _⟩ => 384
  | ⟨5, _⟩ => 428
  | ⟨6, _⟩ => 466
  | ⟨7, _⟩ => 499
  | ⟨8, _⟩ => 529
  | ⟨9, _⟩ => 555
  | ⟨10, _⟩ => 578
  | ⟨11, _⟩ => 599

def wN : Fin 13 → ℕ
  | ⟨0, _⟩ => 111
  | ⟨1, _⟩ => 88
  | ⟨2, _⟩ => 73
  | ⟨3, _⟩ => 61
  | ⟨4, _⟩ => 51
  | ⟨5, _⟩ => 44
  | ⟨6, _⟩ => 38
  | ⟨7, _⟩ => 33
  | ⟨8, _⟩ => 30
  | ⟨9, _⟩ => 26
  | ⟨10, _⟩ => 23
  | ⟨11, _⟩ => 21
  | ⟨12, _⟩ => 1401

def thetaQ (r : Fin 12) : ℚ := (thetaN r : ℚ) / 2000

noncomputable def thetaR (r : Fin 12) : ℝ := (thetaQ r : ℝ)

def wQ (i : Fin 13) : ℚ := (wN i : ℚ) / 2000

noncomputable def wR (i : Fin 13) : ℝ := (wQ i : ℝ)

lemma kThr_ge_seven (r : Fin 12) : 7 ≤ kThr r := by
  unfold kThr; omega

lemma kThr_le_eighteen (r : Fin 12) : kThr r ≤ 18 := by
  unfold kThr; omega

lemma wN_pos (i : Fin 13) : 0 < wN i := by
  fin_cases i <;> decide

lemma sum_wN : ∑ i : Fin 13, wN i = 2000 := by
  decide

lemma wQ_pos (i : Fin 13) : 0 < wQ i := by
  unfold wQ
  have h : (0 : ℚ) < (wN i : ℚ) := by exact_mod_cast wN_pos i
  linarith

lemma wQ_nonneg (i : Fin 13) : 0 ≤ wQ i := (wQ_pos i).le

lemma wR_pos (i : Fin 13) : 0 < wR i := by
  unfold wR; exact_mod_cast wQ_pos i

lemma wR_nonneg (i : Fin 13) : 0 ≤ wR i := (wR_pos i).le

lemma sum_wQ : ∑ i : Fin 13, wQ i = 1 := by
  unfold wQ
  rw [← Finset.sum_div]
  have h : (∑ i : Fin 13, (wN i : ℚ)) = 2000 := by exact_mod_cast sum_wN
  rw [h]
  norm_num

lemma sum_wR : ∑ i : Fin 13, wR i = 1 := by
  unfold wR
  exact_mod_cast sum_wQ

lemma thetaN_pos (r : Fin 12) : 0 < thetaN r := by
  fin_cases r <;> decide

lemma thetaN_lt_thousand (r : Fin 12) : thetaN r < 1000 := by
  fin_cases r <;> decide

lemma thetaN_strictMono : StrictMono thetaN := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [thetaN]

lemma thetaQ_pos (r : Fin 12) : 0 < thetaQ r := by
  unfold thetaQ
  have h : (0 : ℚ) < (thetaN r : ℚ) := by exact_mod_cast thetaN_pos r
  linarith

lemma thetaQ_lt_half (r : Fin 12) : thetaQ r < 1 / 2 := by
  unfold thetaQ
  have h : (thetaN r : ℚ) < 1000 := by exact_mod_cast thetaN_lt_thousand r
  linarith

lemma thetaQ_strictMono : StrictMono thetaQ := by
  intro a b hab
  unfold thetaQ
  have h : (thetaN a : ℚ) < (thetaN b : ℚ) := by exact_mod_cast thetaN_strictMono hab
  linarith

lemma thetaR_pos (r : Fin 12) : 0 < thetaR r := by
  unfold thetaR; exact_mod_cast thetaQ_pos r

lemma thetaR_lt_half (r : Fin 12) : thetaR r < 1 / 2 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (thetaQ_lt_half r)
  unfold thetaR
  simpa using h

lemma thetaR_strictMono : StrictMono thetaR := fun _ _ h => by
  unfold thetaR; exact_mod_cast thetaQ_strictMono h

lemma thetaN_prefix_sum (r : Fin 12) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val), wN i = thetaN r := by
  fin_cases r <;> decide

lemma thetaQ_prefix_sum (r : Fin 12) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val), wQ i = thetaQ r := by
  unfold wQ thetaQ
  rw [← Finset.sum_div]
  have h : (∑ i ∈ Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val), (wN i : ℚ)) =
      (thetaN r : ℚ) := by exact_mod_cast thetaN_prefix_sum r
  rw [h]

lemma thetaR_prefix_sum (r : Fin 12) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val), wR i = thetaR r := by
  unfold wR thetaR
  exact_mod_cast thetaQ_prefix_sum r

lemma thetaN_wN_step (r : Fin 11) :
    thetaN r.succ = thetaN r.castSucc + wN ⟨r.val + 1, by omega⟩ := by
  fin_cases r <;> decide

lemma thetaR_wR_step (r : Fin 11) :
    thetaR r.succ - thetaR r.castSucc = wR ⟨r.val + 1, by omega⟩ := by
  unfold thetaR thetaQ wR wQ
  have h : (thetaN r.succ : ℝ) = (thetaN r.castSucc : ℝ) + (wN ⟨r.val + 1, by omega⟩ : ℝ) := by
    exact_mod_cast thetaN_wN_step r
  push_cast
  linarith

lemma thetaN_sharp_nat (r : Fin 12) :
    thetaN r * (2 * kThr r + 4) < 2000 * (kThr r - 6) := by
  fin_cases r <;> decide

lemma thetaR_lt_sharp (r : Fin 12) :
    thetaR r < ((kThr r : ℝ) - 6) / (2 * (kThr r : ℝ) + 4) := by
  have hk7 : 7 ≤ kThr r := kThr_ge_seven r
  have hnat := thetaN_sharp_nat r
  have hreal : (thetaN r : ℝ) * (2 * (kThr r : ℝ) + 4) < 2000 * ((kThr r : ℝ) - 6) := by
    have hsub : ((kThr r - 6 : ℕ) : ℝ) = (kThr r : ℝ) - 6 := Nat.cast_sub (by omega)
    have h0 : ((thetaN r * (2 * kThr r + 4) : ℕ) : ℝ) < ((2000 * (kThr r - 6) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h0
    rw [hsub] at h0
    linarith
  have hden : (0 : ℝ) < 2 * (kThr r : ℝ) + 4 := by
    have : (0 : ℝ) < (kThr r : ℝ) := by exact_mod_cast (show 0 < kThr r by omega)
    linarith
  unfold thetaR thetaQ
  push_cast
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000) hden]
  linarith

/-! ### 2. Good and bad occupancy vectors on `Fin 13` -/

def Vec (n : ℕ) : Finset (Fin 13 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 13 => Finset.range (n + 1))).filter
    (fun v => ∑ i : Fin 13, v i = n)

def prefSum (v : Fin 13 → ℕ) (r : Fin 12) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val), v i

def isGoodVec (v : Fin 13 → ℕ) : Prop :=
  ∃ r : Fin 12, kThr r ≤ prefSum v r

instance decidableIsGoodVec (v : Fin 13 → ℕ) : Decidable (isGoodVec v) := by
  unfold isGoodVec; infer_instance

lemma not_isGoodVec_iff (v : Fin 13 → ℕ) :
    ¬ isGoodVec v ↔ ∀ r : Fin 12, prefSum v r < kThr r := by
  unfold isGoodVec
  simp only [not_exists, not_le]

/-- Canonical (smallest) triggered threshold index for a good vector. -/
def canonIdx (v : Fin 13 → ℕ) (hv : isGoodVec v) : Fin 12 :=
  (Finset.univ.filter (fun r : Fin 12 => kThr r ≤ prefSum v r)).min' (by
    obtain ⟨r, hr⟩ := hv
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)

lemma canonIdx_spec (v : Fin 13 → ℕ) (hv : isGoodVec v) :
    kThr (canonIdx v hv) ≤ prefSum v (canonIdx v hv) := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun r : Fin 12 => kThr r ≤ prefSum v r))
    (by obtain ⟨r, hr⟩ := hv; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

lemma canonIdx_min (v : Fin 13 → ℕ) (hv : isGoodVec v) {r : Fin 12}
    (hr : kThr r ≤ prefSum v r) : canonIdx v hv ≤ r :=
  Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)

/-! ### 3. Multinomial weights and sum-to-one identity -/

def multWeightQ (n : ℕ) (v : Fin 13 → ℕ) : ℚ :=
  ((Nat.factorial n : ℚ) / (∏ i : Fin 13, (Nat.factorial (v i) : ℚ))) *
    (∏ i : Fin 13, (wQ i) ^ (v i))

noncomputable def multWeightR (n : ℕ) (v : Fin 13 → ℕ) : ℝ :=
  (multWeightQ n v : ℝ)

def badMassQ (n : ℕ) : ℚ :=
  ∑ v ∈ (Vec n).filter (fun v => ¬ isGoodVec v), multWeightQ n v

def goodMassQ (n : ℕ) : ℚ :=
  ∑ v ∈ (Vec n).filter isGoodVec, multWeightQ n v

noncomputable def badMassR (n : ℕ) : ℝ := (badMassQ n : ℝ)
noncomputable def goodMassR (n : ℕ) : ℝ := (goodMassQ n : ℝ)

lemma multWeightQ_eq_div (n : ℕ) (v : Fin 13 → ℕ) :
    multWeightQ n v = (Nat.factorial n : ℚ) *
      ∏ i : Fin 13, (wQ i) ^ (v i) / (Nat.factorial (v i) : ℚ) := by
  unfold multWeightQ
  rw [Finset.prod_div_distrib]
  ring

private lemma prod_wQ_fn_eq (n : ℕ) (f : Fin n → Fin 13) :
    ∏ a : Fin n, wQ (f a) =
      ∏ i : Fin 13, (wQ i) ^ ((Finset.univ.filter (fun a : Fin n => f a = i)).card) := by
  have h1 := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 13)))
    (g := f) (fun _ _ => Finset.mem_univ _) (fun a => wQ (f a))
  rw [← h1]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : ∀ a ∈ Finset.univ.filter (fun a : Fin n => f a = i), wQ (f a) = wQ i := by
    intro a ha; rw [(Finset.mem_filter.mp ha).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]

private lemma card_fiber_of_counts (n : ℕ) (v : Fin 13 → ℕ) (hv : v ∈ Vec n) :
    ((Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13)))).filter
      (fun f => ∀ i : Fin 13, (Finset.univ.filter (fun a : Fin n => f a = i)).card = v i)).card *
      (∏ i : Fin 13, Nat.factorial (v i)) = Nat.factorial n := by
  classical
  have hsum : ∑ i : Fin 13, v i = n := (Finset.mem_filter.mp hv).2
  revert v
  induction n with
  | zero =>
    intro v hv hsum
    have hv0 : ∀ i : Fin 13, v i = 0 := by
      intro i
      have hle : v i ≤ ∑ j : Fin 13, v j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcard :
        ((Fintype.piFinset (fun _ : Fin 0 => (Finset.univ : Finset (Fin 13)))).filter
          (fun f => ∀ i : Fin 13, (Finset.univ.filter (fun a : Fin 0 => f a = i)).card = v i)).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨Fin.elim0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, Finset.mem_singleton]
      constructor
      · intro _; ext a; exact Fin.elim0 a
      · intro hf; subst hf; refine ⟨fun _ => trivial, fun i => ?_⟩; simp [hv0 i]
    rw [hcard, one_mul]
    simp [hv0]
  | succ m ih =>
    intro v hv hsum
    set S := (Fintype.piFinset (fun _ : Fin (m + 1) => (Finset.univ : Finset (Fin 13)))).filter
      (fun f => ∀ i : Fin 13, (Finset.univ.filter (fun a : Fin (m + 1) => f a = i)).card = v i)
    have hpart : S.card = ∑ j : Fin 13, (S.filter (fun f => f (Fin.last m) = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hf => ⟨f (Fin.last m), hf, rfl⟩, fun ⟨_, hf, _⟩ => hf⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.mp hf₁).2.symm.trans (Finset.mem_filter.mp hf₂).2)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ j : Fin 13,
        (S.filter (fun f => f (Fin.last m) = j)).card * (∏ i : Fin 13, Nat.factorial (v i)) =
          v j * Nat.factorial m := by
      intro j
      by_cases hvj : v j = 0
      · have hempty : S.filter (fun f => f (Fin.last m) = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          obtain ⟨hfS, hflast⟩ := Finset.mem_filter.mp hf
          have hcnt := (Finset.mem_filter.mp hfS).2 j
          have hpos : 0 < (Finset.univ.filter (fun a : Fin (m + 1) => f a = j)).card :=
            Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflast⟩⟩
          omega
        rw [hempty, Finset.card_empty, hvj]; ring
      · have hvj_pos : 1 ≤ v j := Nat.pos_of_ne_zero hvj
        let v' : Fin 13 → ℕ := Function.update v j (v j - 1)
        have hsum' : ∑ i : Fin 13, v' i = m := by
          have h1 : ∑ i : Fin 13, v' i + 1 = ∑ i : Fin 13, v i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ v (Finset.mem_univ j)]
            have hrest : ∑ i ∈ Finset.univ.erase j, v' i = ∑ i ∈ Finset.univ.erase j, v i :=
              Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
            rw [hrest]
            simp only [v', Function.update_self]
            omega
          omega
        have hv'mem : v' ∈ Vec m := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum'⟩
          rw [Finset.mem_range]
          have hle : v' i ≤ ∑ k : Fin 13, v' k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        set T := (Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin 13)))).filter
          (fun g => ∀ i : Fin 13, (Finset.univ.filter (fun a : Fin m => g a = i)).card = v' i)
        have hbij : (S.filter (fun f => f (Fin.last m) = j)).card = T.card := by
          refine Finset.card_bij (fun f _ => Fin.init f) ?_ ?_ ?_
          · intro f hf
            obtain ⟨hfS, hflast⟩ := Finset.mem_filter.mp hf
            have hcnt := (Finset.mem_filter.mp hfS).2
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _, fun i => ?_⟩
            have hsplit : (Finset.univ.filter (fun a : Fin (m + 1) => f a = i)).card =
                (Finset.univ.filter (fun a : Fin m => Fin.init f a = i)).card +
                  (if j = i then 1 else 0) := by
              have hcast : (Finset.univ.filter (fun a : Fin m => Fin.init f a = i)).card =
                  ((Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = i)).card := by
                refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
                · intro a ha
                  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last a, Finset.mem_univ _⟩, ?_⟩
                  simpa [Fin.init] using (Finset.mem_filter.mp ha).2
                · intro a₁ _ a₂ _ h; exact Fin.castSucc_injective m h
                · intro b hb
                  obtain ⟨hbne, hfb⟩ := Finset.mem_filter.mp hb
                  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hbne).1
                  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.init] using hfb⟩, rfl⟩
              rw [hcast]
              by_cases hji : j = i
              · subst hji
                have hmem : Fin.last m ∈ Finset.univ.filter (fun a : Fin (m + 1) => f a = j) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflast⟩
                have herase : (Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = j) =
                    (Finset.univ.filter (fun a : Fin (m + 1) => f a = j)).erase (Fin.last m) := by
                  ext a; simp [and_comm]
                rw [herase, ite_eq_left rfl, Finset.card_erase_add_one hmem]
              · have hnot : Fin.last m ∉ Finset.univ.filter (fun a : Fin (m + 1) => f a = i) := by
                  simp [hflast, hji]
                have heq : (Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = i) =
                    Finset.univ.filter (fun a : Fin (m + 1) => f a = i) := by
                  ext a
                  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
                  exact ⟨fun h => h.2, fun h => ⟨fun he => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ h⟩), h⟩⟩
                rw [heq, ite_eq_right hji, add_zero]
            have hci := hcnt i
            by_cases hij : i = j
            · subst hij; simp only [v', Function.update_self]; simp only [ite_true] at hsplit; omega
            · have hji : j ≠ i := Ne.symm hij
              simp only [v', Function.update_of_ne hij]
              simp only [ite_eq_right hji, add_zero] at hsplit; omega
          · intro f₁ hf₁ f₂ hf₂ hinit
            have h1 := (Finset.mem_filter.mp hf₁).2
            have h2 := (Finset.mem_filter.mp hf₂).2
            funext a
            refine Fin.lastCases ?_ ?_ a
            · rw [h1, h2]
            · intro b
              have := congrFun hinit b
              simpa [Fin.init] using this
          · intro g hg
            have hcnt := (Finset.mem_filter.mp hg).2
            let f : Fin (m + 1) → Fin 13 := Fin.snoc g j
            refine ⟨f, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _, fun i => ?_⟩, ?_⟩
              · have hlastf : f (Fin.last m) = j := by simp [f]
                have hcast : (Finset.univ.filter (fun a : Fin m => g a = i)).card =
                    ((Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = i)).card := by
                  refine Finset.card_bij (fun a _ => a.castSucc) ?_ ?_ ?_
                  · intro a ha
                    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last a, Finset.mem_univ _⟩, ?_⟩
                    simpa [f] using (Finset.mem_filter.mp ha).2
                  · intro a₁ _ a₂ _ h; exact Fin.castSucc_injective m h
                  · intro b hb
                    obtain ⟨hbne, hfb⟩ := Finset.mem_filter.mp hb
                    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hbne).1
                    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using hfb⟩, rfl⟩
                have hci := hcnt i
                by_cases hij : i = j
                · subst hij
                  have hmem : Fin.last m ∈ Finset.univ.filter (fun a : Fin (m + 1) => f a = i) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlastf⟩
                  have herase : (Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = i) =
                      (Finset.univ.filter (fun a : Fin (m + 1) => f a = i)).erase (Fin.last m) := by
                    ext a; simp [and_comm]
                  rw [herase] at hcast
                  have hadd := Finset.card_erase_add_one hmem
                  simp only [v', Function.update_self] at hci
                  omega
                · have hnot : Fin.last m ∉ Finset.univ.filter (fun a : Fin (m + 1) => f a = i) := by
                    simp [hlastf, Ne.symm hij]
                  have heq : (Finset.univ.erase (Fin.last m)).filter (fun a : Fin (m + 1) => f a = i) =
                      Finset.univ.filter (fun a : Fin (m + 1) => f a = i) := by
                    ext a
                    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
                    exact ⟨fun h => h.2, fun h => ⟨fun he => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ h⟩), h⟩⟩
                  rw [heq] at hcast
                  simp only [v', Function.update_of_ne hij] at hci
                  omega
              · simp [f]
            · simp [f]
        have hprod : ∏ i : Fin 13, Nat.factorial (v i) = v j * ∏ i : Fin 13, Nat.factorial (v' i) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ (fun i => Nat.factorial (v' i)) (Finset.mem_univ j)]
          have hrest : ∏ i ∈ Finset.univ.erase j, Nat.factorial (v' i) =
              ∏ i ∈ Finset.univ.erase j, Nat.factorial (v i) :=
            Finset.prod_congr rfl fun i hi => by
              simp only [v', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hrest]
          simp only [v', Function.update_self]
          have hfac : Nat.factorial (v j) = v j * Nat.factorial (v j - 1) := by
            cases h : v j with
            | zero => omega
            | succ k => simp [Nat.factorial_succ]
          rw [hfac, mul_assoc]
        rw [hbij, hprod]
        have hih := ih v' hv'mem hsum'
        calc T.card * (v j * ∏ i : Fin 13, Nat.factorial (v' i))
            = v j * (T.card * ∏ i : Fin 13, Nat.factorial (v' i)) := by ring
          _ = v j * Nat.factorial m := by rw [hih]
    calc ∑ j : Fin 13, (S.filter (fun f => f (Fin.last m) = j)).card * ∏ i : Fin 13, Nat.factorial (v i)
        = ∑ j : Fin 13, v j * Nat.factorial m := Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : Fin 13, v j) * Nat.factorial m := (Finset.sum_mul _ _ _).symm
      _ = (m + 1) * Nat.factorial m := by rw [hsum]
      _ = Nat.factorial (m + 1) := (Nat.factorial_succ m).symm

theorem multinomial_fin13 (n : ℕ) : ∑ v ∈ Vec n, multWeightQ n v = 1 := by
  classical
  have hpi_univ : Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13))) = Finset.univ := by
    ext f; simp
  have h1 : (1 : ℚ) = ∑ f ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13))),
      ∏ a : Fin n, wQ (f a) := by
    rw [hpi_univ, ← Fintype.prod_sum (fun (_ : Fin n) (i : Fin 13) => wQ i)]
    simp [sum_wQ]
  rw [h1]
  let cnt : (Fin n → Fin 13) → (Fin 13 → ℕ) :=
    fun f i => (Finset.univ.filter (fun a : Fin n => f a = i)).card
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13))), cnt f ∈ Vec n := by
    intro f _
    have hsum : ∑ i : Fin 13, cnt f i = n := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 13)))
        (f := f) (fun _ _ => Finset.mem_univ _)
      simpa [cnt] using hcard.symm
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hsum⟩
    rw [Finset.mem_range]
    have hle : cnt f i ≤ ∑ j : Fin 13, cnt f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hconst : ∀ f ∈ (Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13)))).filter
      (fun f => cnt f = v), (∏ a : Fin n, wQ (f a)) = ∏ i : Fin 13, (wQ i) ^ (v i) := by
    intro f hf
    rw [prod_wQ_fn_eq, ← (Finset.mem_filter.mp hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfeq : (Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13)))).filter (fun f => cnt f = v) =
      (Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 13)))).filter
        (fun f => ∀ i : Fin 13, (Finset.univ.filter (fun a : Fin n => f a = i)).card = v i) := by
    ext f; simp [cnt, funext_iff]
  rw [hfeq]
  unfold multWeightQ
  congr 1
  have hden_pos : (0 : ℚ) < ∏ i : Fin 13, (Nat.factorial (v i) : ℚ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (v i)
  rw [div_eq_iff hden_pos.ne']
  exact_mod_cast (card_fiber_of_counts n v hv).symm

lemma goodMassQ_add_badMassQ (n : ℕ) : goodMassQ n + badMassQ n = 1 := by
  unfold goodMassQ badMassQ
  rw [Finset.sum_filter_add_sum_filter_not, multinomial_fin13]

lemma goodMassR_add_badMassR (n : ℕ) : goodMassR n + badMassR n = 1 := by
  unfold goodMassR badMassR
  exact_mod_cast goodMassQ_add_badMassQ n

/-! ### 4. Inductive 12-step DP and exact `ℕ`-scaled evaluation -/

/-- Prefix DP over the first `m ≤ 12` cells with sum `s`, counting bad prefixes. -/
def dpQ : ℕ → ℕ → ℚ
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s =>
    if hm : m < 12 then
      if s < m + 7 then
        ∑ u ∈ Finset.range (s + 1),
          dpQ m u * (wQ ⟨m, by omega⟩) ^ (s - u) / (Nat.factorial (s - u) : ℚ)
      else 0
    else dpQ m s

lemma dpQ_nonneg (m : ℕ) : ∀ s, 0 ≤ dpQ m s := by
  induction m with
  | zero => intro s; unfold dpQ; split_ifs <;> norm_num
  | succ m ih =>
    intro s
    unfold dpQ
    split_ifs with hm hs
    · refine Finset.sum_nonneg fun u _ => ?_
      have h1 := ih u
      have h2 := pow_nonneg (wQ_nonneg ⟨m, by omega⟩) (s - u)
      have h3 : (0 : ℚ) ≤ (Nat.factorial (s - u) : ℚ) := by exact_mod_cast (Nat.factorial_pos _).le
      exact div_nonneg (mul_nonneg h1 h2) h3
    · exact le_rfl
    · exact ih s

/-- Bad initial tuples of length `m` summing to `s`. -/
def BadPref (m s : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (s + 1))).filter
    (fun u => (∑ i : Fin m, u i = s) ∧
      ∀ r : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ r.val), u i) < r.val + 7)

private lemma mem_BadPref_iff {m s : ℕ} {u : Fin m → ℕ} :
    u ∈ BadPref m s ↔ (∑ i : Fin m, u i = s) ∧
      ∀ r : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ r.val), u i) < r.val + 7 := by
  unfold BadPref
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · rintro ⟨hsum, hpref⟩
    refine ⟨fun i => ?_, hsum, hpref⟩
    have hle : u i ≤ ∑ j : Fin m, u j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private lemma dpQ_eq_sum_BadPref (m : ℕ) (hm : m ≤ 12) :
    ∀ s : ℕ, dpQ m s =
      ∑ u ∈ BadPref m s, ∏ i : Fin m, (wQ ⟨i.val, by omega⟩) ^ (u i) / (Nat.factorial (u i) : ℚ) := by
  induction m with
  | zero =>
    intro s
    unfold dpQ
    by_cases hs : s = 0
    · subst hs
      have hBP : BadPref 0 0 = {Fin.elim0} := by
        ext u
        simp only [mem_BadPref_iff, Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · intro hu; subst hu; refine ⟨by simp, fun r => Fin.elim0 r⟩
      rw [hBP]; simp
    · have hBP : BadPref 0 s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have h0 := (mem_BadPref_iff.mp hu).1
        simp at h0
        exact hs h0.symm
      rw [hBP, ite_eq_right hs, Finset.sum_empty]
  | succ m ih =>
    intro s
    have hm12 : m < 12 := by omega
    have hih := ih (by omega)
    unfold dpQ
    simp only [hm12, ↓reduceDIte]
    by_cases hs : s < m + 7
    · simp only [hs, ↓reduceIte]
      let prefTot : (Fin (m + 1) → ℕ) → ℕ := fun u => ∑ i : Fin m, u i.castSucc
      have hmaps : ∀ u ∈ BadPref (m + 1) s, prefTot u ∈ Finset.range (s + 1) := by
        intro u hu
        rw [Finset.mem_range]
        have hsum := (mem_BadPref_iff.mp hu).1
        rw [Fin.sum_univ_castSucc] at hsum
        dsimp only [prefTot]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [hih t, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_bij (fun v _ => Fin.snoc v (s - t)) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvsum, hvpref⟩ := mem_BadPref_iff.mp hv
        refine Finset.mem_filter.mpr ⟨mem_BadPref_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ (Fin.last m).val) = Finset.univ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]; omega
            rw [hall, Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
            omega
          · intro r'
            have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ r'.castSucc.val),
                Fin.snoc v (s - t) i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ r'.val), v i := by
              refine Finset.sum_bij (fun i hi => ⟨i.val, by
                have hil := (Finset.mem_filter.mp hi).2
                simp only [Fin.val_castSucc] at hil
                exact lt_of_le_of_lt hil r'.isLt⟩) ?_ ?_ ?_ ?_
              · intro i hi
                have hil := (Finset.mem_filter.mp hi).2
                simp only [Fin.val_castSucc] at hil
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hil⟩
              · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
              · intro j hj
                refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; rfl⟩
                simpa using (Finset.mem_filter.mp hj).2
              · intro i hi
                have hil := (Finset.mem_filter.mp hi).2
                simp only [Fin.val_castSucc] at hil
                have hilt : i.val < m := lt_of_le_of_lt hil r'.isLt
                simp [Fin.snoc, hilt]; rfl
            rw [hsub]
            simpa using hvpref r'
        · dsimp only [prefTot]
          simp only [Fin.snoc_castSucc]
          exact hvsum
      · intro v₁ _ v₂ _ h
        have := congrArg Fin.init h
        simpa [Fin.init_snoc] using this
      · intro u hu
        obtain ⟨huBP, hupref⟩ := Finset.mem_filter.mp hu
        obtain ⟨husum, hupref_lt⟩ := mem_BadPref_iff.mp huBP
        refine ⟨Fin.init u, mem_BadPref_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · simpa [prefTot, Fin.init] using hupref
        · intro r'
          have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ r'.val), Fin.init u i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ r'.castSucc.val), u i := by
            refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective m h
            · intro j hj
              have hjl := (Finset.mem_filter.mp hj).2
              simp only [Fin.val_castSucc] at hjl
              have hjlt : j.val < m := lt_of_le_of_lt hjl r'.isLt
              exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjl⟩, by ext; rfl⟩
            · intro i _; rfl
          rw [hsub]
          simpa using hupref_lt r'.castSucc
        · ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            rw [Fin.sum_univ_castSucc] at husum
            dsimp only [prefTot] at hupref
            omega
          · intro j; rw [Fin.snoc_castSucc]; rfl
      · intro v _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        ring
    · simp only [hs, ↓reduceIte]
      have hBP : BadPref (m + 1) s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨husum, hupref⟩ := mem_BadPref_iff.mp hu
        have hlast := hupref (Fin.last m)
        have hall : Finset.univ.filter (fun i : Fin (m + 1) => i.val ≤ (Fin.last m).val) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and, iff_true]; omega
        rw [hall, husum, Fin.val_last] at hlast
        omega
      rw [hBP, Finset.sum_empty]

theorem badMassQ_eq_dp_sum {n : ℕ} (hn : 17 ≤ n) :
    badMassQ n = ∑ s ∈ Finset.range 18,
      dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s) := by
  classical
  unfold badMassQ
  let headSum : (Fin 13 → ℕ) → ℕ := fun v => ∑ i : Fin 12, v i.castSucc
  have hmaps : ∀ v ∈ (Vec n).filter (fun v => ¬ isGoodVec v), headSum v ∈ Finset.range 18 := by
    intro v hv
    rw [Finset.mem_range]
    have hbad := (not_isGoodVec_iff v).mp (Finset.mem_filter.mp hv).2 ⟨11, by omega⟩
    have hpref : prefSum v ⟨11, by omega⟩ = headSum v := by
      unfold prefSum headSum
      refine Finset.sum_bij (fun i hi => ⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
      · intro j _
        exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Fin.val_castSucc]; omega⟩, by ext; rfl⟩
      · intro i hi
        have hil : i.val ≤ 11 := (Finset.mem_filter.mp hi).2
        have : (⟨i.val, by omega⟩ : Fin 12).castSucc = i := by ext; rfl
        rw [this]
    rw [hpref] at hbad
    unfold kThr at hbad
    exact hbad
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs17 : s ≤ 17 := by have := Finset.mem_range.mp hs; omega
  have hsn : s ≤ n := by omega
  rw [dpQ_eq_sum_BadPref 12 le_rfl s, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_bij (fun v _ => Fin.init v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvGood, hvhead⟩ := Finset.mem_filter.mp hv
    have hbad := (not_isGoodVec_iff v).mp (Finset.mem_filter.mp hvGood).2
    refine mem_BadPref_iff.mpr ⟨by simpa [headSum, Fin.init] using hvhead, fun r => ?_⟩
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin 12 => i.val ≤ r.val), Fin.init v i = prefSum v r := by
      unfold prefSum
      refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective 12 h
      · intro j hj
        have hjl : j.val ≤ r.val := (Finset.mem_filter.mp hj).2
        have hjlt : j.val < 12 := lt_of_le_of_lt hjl r.isLt
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hjl⟩, by ext; rfl⟩
      · intro i _; rfl
    rw [hsub]
    exact hbad r
  · intro v₁ hv₁ v₂ hv₂ hinit
    have hsum1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1).2
    have hsum2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1).2
    have hh1 := (Finset.mem_filter.mp hv₁).2
    have hh2 := (Finset.mem_filter.mp hv₂).2
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.sum_univ_castSucc] at hsum1 hsum2
      dsimp only [headSum] at hh1 hh2
      omega
    · intro j
      have := congrFun hinit j
      simpa [Fin.init] using this
  · intro u hu
    obtain ⟨husum, hupref⟩ := mem_BadPref_iff.mp hu
    let w : Fin 13 → ℕ := Fin.snoc u (n - s)
    refine ⟨w, ?_, by simp [w]⟩
    have hvsum : ∑ i : Fin 13, w i = n := by
      rw [Fin.sum_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      omega
    have hvVec : w ∈ Vec n := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hvsum⟩
      rw [Finset.mem_range]
      have hle : w i ≤ ∑ j : Fin 13, w j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hvBad : ¬ isGoodVec w := by
      rw [not_isGoodVec_iff]
      intro r
      have hsub : prefSum w r =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 12 => i.val ≤ r.val), u i := by
        unfold prefSum
        refine Finset.sum_bij (fun i hi => ⟨i.val, lt_of_le_of_lt (Finset.mem_filter.mp hi).2 r.isLt⟩) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
        · intro j hj
          exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩
        · intro i hi
          have hilt : i.val < 12 := lt_of_le_of_lt (Finset.mem_filter.mp hi).2 r.isLt
          simp [w, Fin.snoc, hilt]; rfl
      rw [hsub]
      exact hupref r
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvVec, hvBad⟩, ?_⟩
    dsimp only [headSum]
    simp only [w, Fin.snoc_castSucc]
    exact husum
  · intro v hv
    have hvsum := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2
    have hvh := (Finset.mem_filter.mp hv).2
    have hv12 : v (Fin.last 12) = n - s := by
      rw [Fin.sum_univ_castSucc] at hvsum
      dsimp only [headSum] at hvh
      omega
    rw [multWeightQ_eq_div, Fin.prod_univ_castSucc, hv12]
    have hfac_eq : (Nat.factorial n : ℚ) / (Nat.factorial (n - s) : ℚ) = (Nat.descFactorial n s : ℚ) := by
      have hpos : (0 : ℚ) < (Nat.factorial (n - s) : ℚ) := by exact_mod_cast Nat.factorial_pos (n - s)
      rw [div_eq_iff hpos.ne']
      have hnat : Nat.factorial n = Nat.descFactorial n s * Nat.factorial (n - s) := by
        rw [mul_comm]; exact (Nat.factorial_mul_descFactorial hsn).symm
      exact_mod_cast hnat
    have hprod_eq :
        ∏ i : Fin 12, (wQ i.castSucc) ^ (v i.castSucc) / (Nat.factorial (v i.castSucc) : ℚ) =
        ∏ i : Fin 12, (wQ ⟨i.val, by omega⟩) ^ (Fin.init v i) / (Nat.factorial (Fin.init v i) : ℚ) := by
      refine Finset.prod_congr rfl fun i _ => rfl
    rw [hprod_eq]
    have h12 : (Fin.last 12 : Fin 13) = 12 := rfl
    rw [h12]
    calc (Nat.factorial n : ℚ) *
          ((∏ i : Fin 12, (wQ ⟨i.val, by omega⟩) ^ (Fin.init v i) / (Nat.factorial (Fin.init v i) : ℚ)) *
            ((wQ 12) ^ (n - s) / (Nat.factorial (n - s) : ℚ)))
        = (∏ i : Fin 12, (wQ ⟨i.val, by omega⟩) ^ (Fin.init v i) / (Nat.factorial (Fin.init v i) : ℚ)) *
            ((Nat.factorial n : ℚ) / (Nat.factorial (n - s) : ℚ)) * (wQ 12) ^ (n - s) := by ring
      _ = (∏ i : Fin 12, (wQ ⟨i.val, by omega⟩) ^ (Fin.init v i) / (Nat.factorial (Fin.init v i) : ℚ)) *
            (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s) := by rw [hfac_eq]

/-! ### 5. Exact `ℕ`-scaled DP: `dpNat m s = 2000^s * s! * dpQ m s` -/

/-- Exact `ℕ` list DP of length 18 representing `2000^s * s! * dpQ m s`. -/
def dpNatStep (m : ℕ) (hm : m < 12) (prev : List ℕ) : List ℕ :=
  List.ofFn (fun s : Fin 18 =>
    if s.val < m + 7 then
      (List.range (s.val + 1)).foldl
        (fun acc u => acc + prev.getD u 0 * Nat.choose s.val u * (wN ⟨m, by omega⟩) ^ (s.val - u)) 0
    else 0)

def dpNatArr : ℕ → List ℕ
  | 0 => List.ofFn (fun s : Fin 18 => if s.val = 0 then 1 else 0)
  | m + 1 => if hm : m < 12 then dpNatStep m hm (dpNatArr m) else dpNatArr m

private lemma foldl_add_range (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun acc u => acc + f u) 0 = ∑ u ∈ Finset.range k, f u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]
    simp

private lemma dpNatArr_len (m : ℕ) : (dpNatArr m).length = 18 := by
  induction m with
  | zero => simp [dpNatArr]
  | succ m ih =>
    unfold dpNatArr
    split_ifs with hm
    · simp [dpNatStep]
    · exact ih

private lemma dpNatArr_getD_eq (m : ℕ) (hm : m ≤ 12) :
    ∀ s < 18, (((dpNatArr m).getD s 0 : ℕ) : ℚ) =
      (2000 : ℚ) ^ s * (Nat.factorial s : ℚ) * dpQ m s := by
  induction m with
  | zero =>
    intro s hs
    have hget : (dpNatArr 0).getD s 0 = if s = 0 then 1 else 0 := by
      unfold dpNatArr
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hs]
    rw [hget]
    unfold dpQ
    by_cases h0 : s = 0
    · subst h0; simp
    · simp [h0]
  | succ m ih =>
    intro s hs
    have hm12 : m < 12 := by omega
    have hih := ih (by omega)
    have hget : (dpNatArr (m + 1)).getD s 0 =
        if s < m + 7 then
          ∑ u ∈ Finset.range (s + 1),
            (dpNatArr m).getD u 0 * Nat.choose s u * (wN ⟨m, by omega⟩) ^ (s - u)
        else 0 := by
      conv_lhs => unfold dpNatArr
      simp only [hm12, ↓reduceDIte]
      unfold dpNatStep
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hs, ↓reduceDIte, Option.getD_some]
      split_ifs
      · exact foldl_add_range _ (s + 1)
      · rfl
    rw [hget]
    unfold dpQ
    simp only [hm12, ↓reduceDIte]
    by_cases hsm : s < m + 7
    · simp only [hsm, ↓reduceIte, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hus : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hu18 : u < 18 := lt_of_le_of_lt hus hs
      push_cast
      rw [hih u hu18]
      unfold wQ
      rw [div_pow]
      have hch : (Nat.choose s u : ℚ) * (Nat.factorial u : ℚ) * (Nat.factorial (s - u) : ℚ) =
          (Nat.factorial s : ℚ) := by
        have hnat : Nat.choose s u * Nat.factorial u * Nat.factorial (s - u) = Nat.factorial s :=
          Nat.choose_mul_factorial_mul_factorial hus
        exact_mod_cast hnat
      have hpow : (2000 : ℚ) ^ s = (2000 : ℚ) ^ u * (2000 : ℚ) ^ (s - u) := by
        rw [← pow_add, Nat.add_sub_cancel' hus]
      have hfu : (Nat.factorial u : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos u).ne'
      have hfsu : (Nat.factorial (s - u) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (s - u)).ne'
      have h2000 : (2000 : ℚ) ^ (s - u) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hch_div : (Nat.choose s u : ℚ) =
          (Nat.factorial s : ℚ) / ((Nat.factorial u : ℚ) * (Nat.factorial (s - u) : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hfu hfsu)]
        linarith
      rw [hch_div, hpow]
      field_simp [hfu, hfsu, h2000]
    · simp [hsm]

/-- Exact numerator `2000^n * badMassQ n` for `n ≥ 17`. -/
def badMassN (n : ℕ) : ℕ :=
  (List.range 18).foldl
    (fun acc s => acc + (dpNatArr 12).getD s 0 * Nat.choose n s * (wN 12) ^ (n - s)) 0

lemma badMassN_eq {n : ℕ} (hn : 17 ≤ n) :
    (badMassN n : ℚ) = (2000 : ℚ) ^ n * badMassQ n := by
  rw [badMassQ_eq_dp_sum hn]
  unfold badMassN
  rw [foldl_add_range]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs18 : s < 18 := Finset.mem_range.mp hs
  have hsn : s ≤ n := by omega
  rw [dpNatArr_getD_eq 12 le_rfl s hs18]
  unfold wQ
  rw [div_pow]
  have hch : (Nat.choose n s : ℚ) * (Nat.factorial s : ℚ) = (Nat.descFactorial n s : ℚ) := by
    have hnat : Nat.choose n s * Nat.factorial s = Nat.descFactorial n s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    exact_mod_cast hnat
  have hpow : (2000 : ℚ) ^ n = (2000 : ℚ) ^ s * (2000 : ℚ) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hsn]
  have h2000 : (2000 : ℚ) ^ (n - s) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow]
  calc (2000 : ℚ) ^ s * (Nat.factorial s : ℚ) * dpQ 12 s * (Nat.choose n s : ℚ) * (wN 12 : ℚ) ^ (n - s)
      = (2000 : ℚ) ^ s * dpQ 12 s * ((Nat.choose n s : ℚ) * (Nat.factorial s : ℚ)) * (wN 12 : ℚ) ^ (n - s) := by ring
    _ = (2000 : ℚ) ^ s * dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wN 12 : ℚ) ^ (n - s) := by rw [hch]
    _ = (2000 : ℚ) ^ s * (2000 : ℚ) ^ (n - s) *
          (dpQ 12 s * (Nat.descFactorial n s : ℚ) * ((wN 12 : ℚ) ^ (n - s) / (2000 : ℚ) ^ (n - s))) := by
        field_simp [h2000]

private lemma badMassN_59_bound : badMassN 59 * 10000 < 2223 * 2000 ^ 59 := by
  decide

private lemma badMassN_60_bound : badMassN 60 * 10000 < 2013 * 2000 ^ 60 := by
  decide

lemma badMassQ_59_lt : badMassQ 59 < 2223 / 10000 := by
  have hnat : (badMassN 59 : ℚ) * 10000 < 2223 * (2000 : ℚ) ^ 59 := by
    exact_mod_cast badMassN_59_bound
  rw [badMassN_eq (by omega)] at hnat
  have hpos : (0 : ℚ) < (2000 : ℚ) ^ 59 := by positivity
  nlinarith

lemma badMassQ_60_lt : badMassQ 60 < 2013 / 10000 := by
  have hnat : (badMassN 60 : ℚ) * 10000 < 2013 * (2000 : ℚ) ^ 60 := by
    exact_mod_cast badMassN_60_bound
  rw [badMassN_eq (by omega)] at hnat
  have hpos : (0 : ℚ) < (2000 : ℚ) ^ 60 := by positivity
  nlinarith

/-! ### 6. Step ratio for `n ≥ 60` and exponential tail bound for all `j ≥ 60` -/

lemma badMassQ_succ_le {n : ℕ} (hn : 60 ≤ n) :
    badMassQ (n + 1) ≤ (61 / 44 : ℚ) * wQ 12 * badMassQ n := by
  rw [badMassQ_eq_dp_sum (by omega), badMassQ_eq_dp_sum (by omega), Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs17 : s ≤ 17 := by have := Finset.mem_range.mp hs; omega
  have hsn : s ≤ n := by omega
  have hsub : n + 1 - s = (n - s) + 1 := by omega
  have hdesc : (Nat.descFactorial (n + 1) s : ℚ) * ((n + 1 - s : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.descFactorial n s : ℚ) := by
    have h1 := Nat.factorial_mul_descFactorial (show s ≤ n + 1 by omega)
    have h2 := Nat.factorial_mul_descFactorial hsn
    have h3 : Nat.factorial (n + 1 - s) = (n + 1 - s) * Nat.factorial (n - s) := by
      rw [hsub]; exact Nat.factorial_succ (n - s)
    have hnat : Nat.factorial (n - s) * (Nat.descFactorial (n + 1) s * (n + 1 - s)) =
        Nat.factorial (n - s) * ((n + 1) * Nat.descFactorial n s) := by
      calc Nat.factorial (n - s) * (Nat.descFactorial (n + 1) s * (n + 1 - s))
          = ((n + 1 - s) * Nat.factorial (n - s)) * Nat.descFactorial (n + 1) s := by ring
        _ = Nat.factorial (n + 1 - s) * Nat.descFactorial (n + 1) s := by rw [← h3]
        _ = Nat.factorial (n + 1) := h1
        _ = (n + 1) * Nat.factorial n := Nat.factorial_succ n
        _ = (n + 1) * (Nat.factorial (n - s) * Nat.descFactorial n s) := by rw [h2]
        _ = Nat.factorial (n - s) * ((n + 1) * Nat.descFactorial n s) := by ring
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - s)) hnat
  have hden_pos : (0 : ℚ) < ((n + 1 - s : ℕ) : ℚ) := by exact_mod_cast (show 0 < n + 1 - s by omega)
  have hdesc_div : (Nat.descFactorial (n + 1) s : ℚ) =
      (((n + 1 : ℕ) : ℚ) / ((n + 1 - s : ℕ) : ℚ)) * (Nat.descFactorial n s : ℚ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']; exact hdesc
  have hratio : ((n + 1 : ℕ) : ℚ) / ((n + 1 - s : ℕ) : ℚ) ≤ 61 / 44 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 44)]
    have hnat : (n + 1) * 44 ≤ 61 * (n + 1 - s) := by omega
    exact_mod_cast hnat
  have hpow : (wQ 12) ^ (n + 1 - s) = wQ 12 * (wQ 12) ^ (n - s) := by
    rw [hsub, pow_succ']
  rw [hdesc_div, hpow]
  have hfac_nn : 0 ≤ dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s) * wQ 12 := by
    have hdp := dpQ_nonneg 12 s
    have hwnn := wQ_nonneg 12
    positivity
  calc dpQ 12 s * (((n + 1 : ℕ) : ℚ) / ((n + 1 - s : ℕ) : ℚ) * (Nat.descFactorial n s : ℚ)) *
        (wQ 12 * (wQ 12) ^ (n - s))
      = (((n + 1 : ℕ) : ℚ) / ((n + 1 - s : ℕ) : ℚ)) *
          (dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s) * wQ 12) := by ring
    _ ≤ (61 / 44 : ℚ) * (dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s) * wQ 12) :=
        mul_le_mul_of_nonneg_right hratio hfac_nn
    _ = (61 / 44 : ℚ) * wQ 12 * (dpQ 12 s * (Nat.descFactorial n s : ℚ) * (wQ 12) ^ (n - s)) := by ring

lemma exp_neg_three_halves_gt : (2231 / 10000 : ℝ) < Real.exp (-(60 : ℝ) / 40) := by
  have he : Real.exp 1 < (2718281829 / 1000000000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hcube : Real.exp 3 < (4482 / 1000 : ℝ) ^ 2 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3
        < (2718281829 / 1000000000 : ℝ) ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (4482 / 1000 : ℝ) ^ 2 := by norm_num
  have hsq : Real.exp (3 / 2 : ℝ) < 4482 / 1000 := by
    have h2 : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hinv : (1000 / 4482 : ℝ) < Real.exp (-(3 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have h1 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4482 / 1000) (Real.exp_pos (3 / 2 : ℝ))).mpr hsq
    norm_num at h1 ⊢
    exact h1
  have heq : (-(60 : ℝ) / 40 : ℝ) = -(3 / 2 : ℝ) := by norm_num
  rw [heq]
  linarith

lemma step_ratio_lt_exp : (((61 / 44 : ℚ) * wQ 12 : ℚ) : ℝ) < Real.exp (-(1 : ℝ) / 40) := by
  have h1 : (((61 / 44 : ℚ) * wQ 12 : ℚ) : ℝ) < 39 / 40 := by
    unfold wQ wN; norm_num
  have h2 : (39 / 40 : ℝ) ≤ Real.exp (-(1 : ℝ) / 40) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 40)]
  exact lt_of_lt_of_le h1 h2

lemma exp_neg_61_over_40_gt : (2013 / 10000 : ℝ) < Real.exp (-(61 : ℝ) / 40) := by
  have h1 : (2231 / 10000 : ℝ) < Real.exp (-(60 : ℝ) / 40) := exp_neg_three_halves_gt
  have h2 : (39 / 40 : ℝ) ≤ Real.exp (-(1 : ℝ) / 40) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 40)]
  have hmul : (2231 / 10000 : ℝ) * (39 / 40 : ℝ) <
      Real.exp (-(60 : ℝ) / 40) * Real.exp (-(1 : ℝ) / 40) :=
    calc (2231 / 10000 : ℝ) * (39 / 40 : ℝ)
        < Real.exp (-(60 : ℝ) / 40) * (39 / 40 : ℝ) := mul_lt_mul_of_pos_right h1 (by norm_num)
      _ ≤ Real.exp (-(60 : ℝ) / 40) * Real.exp (-(1 : ℝ) / 40) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hexp : Real.exp (-(60 : ℝ) / 40) * Real.exp (-(1 : ℝ) / 40) = Real.exp (-(61 : ℝ) / 40) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hexp] at hmul
  linarith

lemma badMassR_nonneg (n : ℕ) : 0 ≤ badMassR n := by
  unfold badMassR badMassQ
  have hq : (0 : ℚ) ≤ ∑ v ∈ (Vec n).filter (fun v => ¬ isGoodVec v), multWeightQ n v := by
    apply Finset.sum_nonneg
    intro v _
    unfold multWeightQ
    have h1 : (0 : ℚ) ≤ (Nat.factorial n : ℚ) / (∏ i : Fin 13, (Nat.factorial (v i) : ℚ)) := by
      apply div_nonneg (by exact_mod_cast (Nat.factorial_pos n).le)
      exact Finset.prod_nonneg fun i _ => by exact_mod_cast (Nat.factorial_pos _).le
    have h2 : (0 : ℚ) ≤ ∏ i : Fin 13, (wQ i) ^ (v i) :=
      Finset.prod_nonneg fun i _ => pow_nonneg (wQ_nonneg i) _
    exact mul_nonneg h1 h2
  exact_mod_cast hq

/-- Main combinatorial bound: for every `j ≥ 60`, `badMassR (j - 1) < exp(-j / 40)`. -/
theorem badMassR_lt_exp {j : ℕ} (hj : 60 ≤ j) :
    badMassR (j - 1) < Real.exp (-(j : ℝ) / 40) := by
  by_cases hj60 : j = 60
  · subst hj60
    have h59 : badMassR 59 < (2223 / 10000 : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr badMassQ_59_lt
      unfold badMassR
      simpa using h
    have hexp := exp_neg_three_halves_gt
    norm_num at h59 hexp ⊢
    linarith
  · have hj61 : 61 ≤ j := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj61
    clear hj hj60 hj61
    induction m with
    | zero =>
      have h60 : badMassR 60 < (2013 / 10000 : ℝ) := by
        have h := (Rat.cast_lt (K := ℝ)).mpr badMassQ_60_lt
        unfold badMassR
        simpa using h
      simpa only [Nat.add_zero, Nat.add_sub_cancel, Nat.cast_ofNat] using
        lt_trans h60 exp_neg_61_over_40_gt
    | succ m ih =>
      have hstepQ : badMassR (61 + m) ≤ (((61 / 44 : ℚ) * wQ 12 : ℚ) : ℝ) * badMassR (60 + m) := by
        have hq := badMassQ_succ_le (n := 60 + m) (by omega)
        have hidx : 60 + m + 1 = 61 + m := by omega
        rw [hidx] at hq
        have hr := (Rat.cast_le (K := ℝ)).mpr hq
        unfold badMassR
        simpa only [Rat.cast_mul] using hr
      have hexp_step : Real.exp (-(1 : ℝ) / 40) * Real.exp (-((61 + m : ℕ) : ℝ) / 40) =
          Real.exp (-((61 + (m + 1) : ℕ) : ℝ) / 40) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hidx1 : 61 + m - 1 = 60 + m := by omega
      have hidx2 : 61 + (m + 1) - 1 = 61 + m := by omega
      rw [hidx1] at ih
      rw [hidx2]
      calc badMassR (61 + m)
          ≤ (((61 / 44 : ℚ) * wQ 12 : ℚ) : ℝ) * badMassR (60 + m) := hstepQ
        _ ≤ Real.exp (-(1 : ℝ) / 40) * badMassR (60 + m) :=
            mul_le_mul_of_nonneg_right step_ratio_lt_exp.le (badMassR_nonneg _)
        _ < Real.exp (-(1 : ℝ) / 40) * Real.exp (-((61 + m : ℕ) : ℝ) / 40) :=
            mul_lt_mul_of_pos_left ih (Real.exp_pos _)
        _ = Real.exp (-((61 + (m + 1) : ℕ) : ℝ) / 40) := hexp_step

/-- Simultaneous lower and upper bounds implied by `badMassR_lt_exp`. -/
theorem good_and_upper_margins {j : ℕ} (hj : 60 ≤ j) :
    1 - Real.exp (-(j : ℝ) / 40) < goodMassR (j - 1) ∧
      goodMassR (j - 1) + 4 * badMassR (j - 1) < 1 + 3 * Real.exp (-(j : ℝ) / 40) := by
  have hsum := goodMassR_add_badMassR (j - 1)
  have hlt := badMassR_lt_exp hj
  constructor <;> linarith

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
