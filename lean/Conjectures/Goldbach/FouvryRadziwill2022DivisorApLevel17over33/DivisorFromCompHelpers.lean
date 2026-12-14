import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs

open Finset BigOperators

namespace FouvryRadziwillDiv

/-! ### Elementary `tauK` Properties -/

lemma tauK_nonneg (k n : ℕ) : 0 ≤ tauK k n :=
  Nat.cast_nonneg _

lemma tauK_le_pow (k n : ℕ) : tauK k n ≤ (n : ℝ) ^ k := by
  unfold tauK
  have h1 : ((Finset.univ : Finset (Fin k → Fin n)).filter
      (fun f : Fin k → Fin n => (∏ i : Fin k, ((f i).val + 1)) = n)).card ≤
      (Finset.univ : Finset (Fin k → Fin n)).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (Fin k → Fin n)).card = n ^ k := by
    simp [Fintype.card_pi]
  have h3 : ((Finset.univ : Finset (Fin k → Fin n)).filter
      (fun f : Fin k → Fin n => (∏ i : Fin k, ((f i).val + 1)) = n)).card ≤ n ^ k :=
    h1.trans_eq h2
  exact_mod_cast h3

lemma tauK_le_tau_pow (k n : ℕ) (hn : 1 ≤ n) : tauK k n ≤ (n.divisors.card : ℝ) ^ k := by
  unfold tauK
  let S : Finset (Fin k → Fin n) :=
    (Finset.univ : Finset (Fin k → Fin n)).filter
      (fun f : Fin k → Fin n => (∏ i : Fin k, ((f i).val + 1)) = n)
  let T : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => n.divisors)
  let φ : (Fin k → Fin n) → (Fin k → ℕ) := fun f i => (f i).val + 1
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro f hf
      have hprod : (∏ i : Fin k, ((f i).val + 1)) = n := (Finset.mem_filter.mp hf).2
      refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun j : Fin k => (f j).val + 1) (Finset.mem_univ i)
    · intro f₁ _ f₂ _ heq
      funext i
      have hi : (f₁ i).val + 1 = (f₂ i).val + 1 := congrFun heq i
      exact Fin.ext (by omega)
  have hTcard : T.card = n.divisors.card ^ k := by
    simp [T]
  have hle : S.card ≤ n.divisors.card ^ k := hcard.trans_eq hTcard
  exact_mod_cast hle

lemma tauK_mul_prime_of_not_dvd {k m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    tauK k (m * p) = (k : ℝ) * tauK k m := by
  unfold tauK
  let S_m : Finset (Fin k → Fin m) :=
    (Finset.univ : Finset (Fin k → Fin m)).filter
      (fun f : Fin k → Fin m => (∏ i : Fin k, ((f i).val + 1)) = m)
  let S_mp : Finset (Fin k → Fin (m * p)) :=
    (Finset.univ : Finset (Fin k → Fin (m * p))).filter
      (fun g : Fin k → Fin (m * p) => (∏ i : Fin k, ((g i).val + 1)) = m * p)
  let Φ : Fin k × (Fin k → Fin m) → (Fin k → Fin (m * p)) := fun x i =>
    if i = x.1 then
      ⟨((x.2 i).val + 1) * p - 1, by
        have h1 : (x.2 i).val + 1 ≤ m := (x.2 i).isLt
        have h2 : 1 ≤ ((x.2 i).val + 1) * p := Nat.mul_pos (Nat.succ_pos _) hp.pos
        have h3 : ((x.2 i).val + 1) * p ≤ m * p := Nat.mul_le_mul_right p h1
        omega⟩
    else
      ⟨(x.2 i).val, lt_of_lt_of_le (x.2 i).isLt (Nat.le_mul_of_pos_right m hp.pos)⟩
  have hΦ_val : ∀ (x : Fin k × (Fin k → Fin m)) (i : Fin k),
      (Φ x i).val + 1 = if i = x.1 then ((x.2 i).val + 1) * p else (x.2 i).val + 1 := by
    intro x i
    by_cases hi : i = x.1
    · subst hi
      have hpos : 1 ≤ ((x.2 x.1).val + 1) * p := Nat.mul_pos (Nat.succ_pos _) hp.pos
      simp only [Φ, ↓reduceIte]
      exact Nat.sub_add_cancel hpos
    · simp only [Φ, hi, ↓reduceIte]
  have hcard : ((Finset.univ : Finset (Fin k)) ×ˢ S_m).card = S_mp.card := by
    refine Finset.card_bij (fun x _ => Φ x) ?_ ?_ ?_
    · intro x hx
      have hf : x.2 ∈ S_m := (Finset.mem_product.mp hx).2
      have hprod : (∏ i : Fin k, ((x.2 i).val + 1)) = m := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc
        ∏ i : Fin k, ((Φ x i).val + 1)
          = ((Φ x x.1).val + 1) * ∏ i ∈ Finset.univ.erase x.1, ((Φ x i).val + 1) :=
            (Finset.mul_prod_erase Finset.univ (fun i : Fin k => (Φ x i).val + 1)
              (Finset.mem_univ x.1)).symm
        _ = (((x.2 x.1).val + 1) * p) * ∏ i ∈ Finset.univ.erase x.1, ((x.2 i).val + 1) := by
            rw [hΦ_val x x.1]
            simp only [↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [hΦ_val x i]
            simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
        _ = (((x.2 x.1).val + 1) * ∏ i ∈ Finset.univ.erase x.1, ((x.2 i).val + 1)) * p := by ring
        _ = (∏ i : Fin k, ((x.2 i).val + 1)) * p := by
            rw [Finset.mul_prod_erase Finset.univ (fun i : Fin k => (x.2 i).val + 1)
              (Finset.mem_univ x.1)]
        _ = m * p := by rw [hprod]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hf₂ : x₂.2 ∈ S_m := (Finset.mem_product.mp hx₂).2
      have hprod₂ : (∏ i : Fin k, ((x₂.2 i).val + 1)) = m := (Finset.mem_filter.mp hf₂).2
      have hj : x₁.1 = x₂.1 := by
        by_contra hne
        have hval : (Φ x₁ x₁.1).val + 1 = (Φ x₂ x₁.1).val + 1 :=
          congrArg (fun g => (g x₁.1).val + 1) heq
        rw [hΦ_val x₁ x₁.1, hΦ_val x₂ x₁.1] at hval
        simp only [↓reduceIte, hne] at hval
        have hpdvd : p ∣ (x₂.2 x₁.1).val + 1 := ⟨(x₁.2 x₁.1).val + 1, by linarith⟩
        have hmdvd : (x₂.2 x₁.1).val + 1 ∣ m :=
          (Finset.dvd_prod_of_mem (fun j : Fin k => (x₂.2 j).val + 1)
            (Finset.mem_univ x₁.1)).trans (dvd_of_eq hprod₂)
        exact hndvd (hpdvd.trans hmdvd)
      have hf : x₁.2 = x₂.2 := by
        funext i
        have hval : (Φ x₁ i).val + 1 = (Φ x₂ i).val + 1 :=
          congrArg (fun g => (g i).val + 1) heq
        rw [hΦ_val x₁ i, hΦ_val x₂ i, hj] at hval
        by_cases hi : i = x₂.1
        · subst hi
          simp only [↓reduceIte] at hval
          have hcancel : (x₁.2 x₂.1).val + 1 = (x₂.2 x₂.1).val + 1 :=
            Nat.eq_of_mul_eq_mul_right hp.pos hval
          exact Fin.ext (by omega)
        · simp only [hi, ↓reduceIte] at hval
          exact Fin.ext (by omega)
      exact Prod.ext hj hf
    · intro g hg
      have hprod : (∏ i : Fin k, ((g i).val + 1)) = m * p := (Finset.mem_filter.mp hg).2
      have hp_dvd_prod : p ∣ ∏ i : Fin k, ((g i).val + 1) := by
        rw [hprod]
        exact dvd_mul_left p m
      obtain ⟨j, _, hj_dvd⟩ := hp.prime.exists_mem_finset_dvd hp_dvd_prod
      obtain ⟨qj, hqj⟩ := hj_dvd
      have hqj_pos : 1 ≤ qj := by
        by_contra h0
        push Not at h0
        interval_cases qj
        simp at hqj
      have hrest_prod : qj * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1) = m := by
        have h1 : (qj * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1)) * p = m * p := by
          calc
            (qj * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1)) * p
              = (p * qj) * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1) := by ring
            _ = ((g j).val + 1) * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1) := by rw [← hqj]
            _ = ∏ i : Fin k, ((g i).val + 1) :=
                Finset.mul_prod_erase Finset.univ (fun i : Fin k => (g i).val + 1)
                  (Finset.mem_univ j)
            _ = m * p := hprod
        exact Nat.eq_of_mul_eq_mul_right hp.pos h1
      have hqj_le : qj ≤ m :=
        Nat.le_of_dvd hm ⟨∏ i ∈ Finset.univ.erase j, ((g i).val + 1), hrest_prod.symm⟩
      have hgi_le : ∀ i : Fin k, i ≠ j → (g i).val + 1 ≤ m := by
        intro i hi
        have hd1 : (g i).val + 1 ∣ ∏ t ∈ Finset.univ.erase j, ((g t).val + 1) :=
          Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hd2 : ∏ t ∈ Finset.univ.erase j, ((g t).val + 1) ∣ m :=
          ⟨qj, by rw [mul_comm, hrest_prod]⟩
        exact Nat.le_of_dvd hm (hd1.trans hd2)
      let f : Fin k → Fin m := fun i =>
        if hi : i = j then ⟨qj - 1, by omega⟩
        else ⟨(g i).val, by have := hgi_le i hi; omega⟩
      have hf_val : ∀ i : Fin k, (f i).val + 1 = if i = j then qj else (g i).val + 1 := by
        intro i
        by_cases hi : i = j
        · simp only [f, hi, ↓reduceDIte, ↓reduceIte]
          omega
        · simp only [f, hi, ↓reduceDIte, ↓reduceIte]
      have hf_mem : f ∈ S_m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        calc
          ∏ i : Fin k, ((f i).val + 1)
            = ((f j).val + 1) * ∏ i ∈ Finset.univ.erase j, ((f i).val + 1) :=
              (Finset.mul_prod_erase Finset.univ (fun i : Fin k => (f i).val + 1)
                (Finset.mem_univ j)).symm
          _ = qj * ∏ i ∈ Finset.univ.erase j, ((g i).val + 1) := by
              rw [hf_val j]
              simp only [↓reduceIte]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [hf_val i]
              simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
          _ = m := hrest_prod
      refine ⟨(j, f), Finset.mem_product.mpr ⟨Finset.mem_univ j, hf_mem⟩, ?_⟩
      funext i
      apply Fin.ext
      have h1 := hΦ_val (j, f) i
      dsimp only at h1
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte] at h1
        have h2 := hf_val i
        simp only [hi, ↓reduceIte] at h2
        rw [h2, mul_comm qj p] at h1
        subst hi
        omega
      · simp only [hi, ↓reduceIte] at h1
        have h2 := hf_val i
        simp only [hi, ↓reduceIte] at h2
        omega
  have hprod_card : S_mp.card = k * S_m.card := by
    rw [← hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hprod_card

/-! ### Intervals, Subdivisions, and Complementary Factors -/

def isComplFactor (δ A x : ℝ) (ℓ m : ℕ) : Prop :=
  1 ≤ m ∧
  (∀ r : ℕ, r.Prime → r ∣ m →
    (r : ℝ) ≤ endpt δ A x 0 ∨ endpt δ A x (ℓ + 1) < (r : ℝ)) ∧
  (∀ j ∈ Finset.range (numIntervals δ A x),
    ¬ hasTwoPrimesInStep (endpt δ A x j) (endpt δ A x (j + 1)) m)

noncomputable def subCount (B : ℕ) (x : ℝ) : ℕ :=
  Nat.ceil ((Real.log x) ^ B) + 1

noncomputable def subPt (δ A : ℝ) (B : ℕ) (x : ℝ) (ℓ r : ℕ) : ℝ :=
  endpt δ A x ℓ + ((r : ℝ) / (subCount B x : ℝ)) * (endpt δ A x (ℓ + 1) - endpt δ A x ℓ)

lemma endpt_zero (δ A x : ℝ) : endpt δ A x 0 = jLo δ x := by
  simp [endpt]

lemma endpt_succ (δ A x : ℝ) (ℓ : ℕ) :
    endpt δ A x (ℓ + 1) = endpt δ A x ℓ * (1 + stepDelta A x) := by
  simp [endpt, pow_succ, mul_assoc]

lemma stepDelta_pos {A x : ℝ} (hx : 2 ≤ x) : 0 < stepDelta A x := by
  unfold stepDelta
  exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) (-A)

lemma stepDelta_le_one {A x : ℝ} (hA : 0 ≤ A) (hlog : 1 ≤ Real.log x) :
    stepDelta A x ≤ 1 := by
  unfold stepDelta
  have h1 : (Real.log x) ^ (-A) ≤ (Real.log x) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  simpa using h1

lemma endpt_pos {δ A x : ℝ} (hx : 2 ≤ x) (ℓ : ℕ) : 0 < endpt δ A x ℓ := by
  unfold endpt jLo
  have hΔ : 0 < stepDelta A x := stepDelta_pos hx
  positivity

lemma endpt_strictMono {δ A x : ℝ} (hx : 2 ≤ x) : StrictMono (endpt δ A x) := by
  intro a b hab
  unfold endpt jLo
  have hΔ : 0 < stepDelta A x := stepDelta_pos hx
  have hbase : 1 < 1 + stepDelta A x := by linarith
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hbase hab) (Real.exp_pos _)

lemma subCount_pos (B : ℕ) (x : ℝ) : 1 ≤ subCount B x := by
  unfold subCount
  omega

lemma subPt_zero (δ A : ℝ) (B : ℕ) (x : ℝ) (ℓ : ℕ) :
    subPt δ A B x ℓ 0 = endpt δ A x ℓ := by
  simp [subPt]

lemma subPt_end (δ A : ℝ) (B : ℕ) (x : ℝ) (ℓ : ℕ) :
    subPt δ A B x ℓ (subCount B x) = endpt δ A x (ℓ + 1) := by
  unfold subPt
  have hpos : (subCount B x : ℝ) ≠ 0 := by
    have : 1 ≤ subCount B x := subCount_pos B x
    positivity
  rw [div_self hpos, one_mul]
  ring

lemma subPt_strictMono {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (ℓ : ℕ) :
    StrictMono (subPt δ A B x ℓ) := by
  intro r₁ r₂ hr
  unfold subPt
  have hdiff : 0 < endpt δ A x (ℓ + 1) - endpt δ A x ℓ :=
    sub_pos.mpr (endpt_strictMono hx (Nat.lt_succ_self ℓ))
  have hR : (0 : ℝ) < (subCount B x : ℝ) := by
    have : 1 ≤ subCount B x := subCount_pos B x
    positivity
  have hlt : (r₁ : ℝ) / (subCount B x : ℝ) < (r₂ : ℝ) / (subCount B x : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hr) hR
  linarith [mul_lt_mul_of_pos_right hlt hdiff]

lemma subPt_ge_endpt {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (ℓ r : ℕ) :
    endpt δ A x ℓ ≤ subPt δ A B x ℓ r := by
  rw [← subPt_zero δ A B x ℓ]
  exact (subPt_strictMono hx ℓ).monotone (Nat.zero_le r)

lemma subPt_le_endpt_succ {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) {ℓ r : ℕ}
    (hr : r ≤ subCount B x) :
    subPt δ A B x ℓ r ≤ endpt δ A x (ℓ + 1) := by
  rw [← subPt_end δ A B x ℓ]
  exact (subPt_strictMono hx ℓ).monotone hr

lemma subPt_pos {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (ℓ r : ℕ) :
    0 < subPt δ A B x ℓ r :=
  lt_of_lt_of_le (endpt_pos hx ℓ) (subPt_ge_endpt hx ℓ r)

lemma subPt_step_le {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hlog : 1 ≤ Real.log x)
    (ℓ r : ℕ) :
    subPt δ A B x ℓ (r + 1) ≤ subPt δ A B x ℓ r * (1 + 1 / (Real.log x) ^ B) := by
  have hdiff : subPt δ A B x ℓ (r + 1) - subPt δ A B x ℓ r =
      (endpt δ A x ℓ * stepDelta A x) / (subCount B x : ℝ) := by
    unfold subPt
    rw [endpt_succ]
    push_cast
    ring
  have hR_ge : (Real.log x) ^ B ≤ (subCount B x : ℝ) := by
    unfold subCount
    have h1 : (Real.log x) ^ B ≤ (Nat.ceil ((Real.log x) ^ B) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hlogB_pos : 0 < (Real.log x) ^ B := pow_pos (by linarith) B
  have hR_pos : (0 : ℝ) < (subCount B x : ℝ) := lt_of_lt_of_le hlogB_pos hR_ge
  have hΔ_le : stepDelta A x ≤ 1 := stepDelta_le_one hA hlog
  have hend_le : endpt δ A x ℓ ≤ subPt δ A B x ℓ r := subPt_ge_endpt hx ℓ r
  have hend_pos : 0 < endpt δ A x ℓ := endpt_pos hx ℓ
  have hstep1 : (endpt δ A x ℓ * stepDelta A x) / (subCount B x : ℝ) ≤
      endpt δ A x ℓ / (Real.log x) ^ B := by
    calc
      (endpt δ A x ℓ * stepDelta A x) / (subCount B x : ℝ)
        ≤ (endpt δ A x ℓ * 1) / (subCount B x : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_le hend_pos.le) hR_pos.le
      _ = endpt δ A x ℓ / (subCount B x : ℝ) := by rw [mul_one]
      _ ≤ endpt δ A x ℓ / (Real.log x) ^ B :=
          div_le_div_of_nonneg_left hend_pos.le hlogB_pos hR_ge
  have hstep2 : endpt δ A x ℓ / (Real.log x) ^ B ≤
      subPt δ A B x ℓ r / (Real.log x) ^ B :=
    div_le_div_of_nonneg_right hend_le hlogB_pos.le
  have hmul : subPt δ A B x ℓ r * (1 + 1 / (Real.log x) ^ B) =
      subPt δ A B x ℓ r + subPt δ A B x ℓ r / (Real.log x) ^ B := by ring
  linarith

lemma subPt_step_le_five_fourths {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hlog : 4 ≤ Real.log x) (ℓ r : ℕ) :
    subPt δ A B x ℓ (r + 1) ≤ (5 / 4) * subPt δ A B x ℓ r := by
  have h1 := subPt_step_le (δ := δ) (A := A) (B := B) hx hA (by linarith) ℓ r
  have hpow : (4 : ℝ) ≤ (Real.log x) ^ B := by
    calc
      (4 : ℝ) = (4 : ℝ) ^ (1 : ℕ) := by ring
      _ ≤ (4 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
      _ ≤ (Real.log x) ^ B := pow_le_pow_left₀ (by norm_num) hlog B
  have hinv : 1 / (Real.log x) ^ B ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  have hu_pos : 0 < subPt δ A B x ℓ r := subPt_pos hx ℓ r
  nlinarith

lemma log_one_add_ge_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have hpos : 0 < (1 + t)⁻¹ := inv_pos.mpr (by linarith)
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv] at h1
  have h2 : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := by linarith
  have h3 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp [show (1 + t) ≠ 0 by linarith]
    ring
  have h4 : t / 2 ≤ t / (1 + t) :=
    div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith)
  linarith

lemma numIntervals_le {δ A x : ℝ} (hx : 2 ≤ x) (hδ1 : δ ≤ 1)
    (hA : 0 ≤ A) (hlog : 1 ≤ Real.log x) :
    (numIntervals δ A x : ℝ) ≤ 4 * (Real.log x) ^ (A + 1) := by
  unfold numIntervals
  set Δ : ℝ := stepDelta A x
  have hΔ0 : 0 < Δ := stepDelta_pos hx
  have hΔ1 : Δ ≤ 1 := stepDelta_le_one hA hlog
  have hlogΔ : Δ / 2 ≤ Real.log (1 + Δ) := log_one_add_ge_half hΔ0 hΔ1
  have hlogΔ_pos : 0 < Real.log (1 + Δ) := lt_of_lt_of_le (by linarith) hlogΔ
  have hnum_le : δ * Real.log x - (Real.log x) ^ δ ≤ Real.log x := by
    have hrp : 0 < (Real.log x) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    nlinarith
  have hdiv_le : (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ) ≤
      2 * (Real.log x) ^ (A + 1) := by
    calc
      (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)
        ≤ Real.log x / Real.log (1 + Δ) :=
          div_le_div_of_nonneg_right hnum_le hlogΔ_pos.le
      _ ≤ Real.log x / (Δ / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hlogΔ
      _ = 2 * (Real.log x * (Real.log x) ^ A) := by
          dsimp [Δ, stepDelta]
          rw [Real.rpow_neg (by linarith)]
          field_simp
      _ = 2 * (Real.log x) ^ (A + 1) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (Real.log x)]
  have hceil_le : (Nat.ceil ((δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)) : ℝ) ≤
      2 * (Real.log x) ^ (A + 1) + 1 := by
    by_cases hnn : 0 ≤ (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)
    · exact (Nat.ceil_lt_add_one hnn).le.trans (by linarith)
    · push Not at hnn
      rw [Nat.ceil_eq_zero.mpr hnn.le]
      have hpos : 0 < (Real.log x) ^ (A + 1) := Real.rpow_pos_of_pos (by linarith) _
      push_cast
      linarith
  have hpow_ge1 : 1 ≤ (Real.log x) ^ (A + 1) := by
    calc
      (1 : ℝ) = (Real.log x) ^ (0 : ℝ) := by simp
      _ ≤ (Real.log x) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  push_cast
  linarith

lemma subCount_le {B : ℕ} {x : ℝ} (hlog : 1 ≤ Real.log x) :
    (subCount B x : ℝ) ≤ 3 * (Real.log x) ^ B := by
  unfold subCount
  have hpow_ge1 : 1 ≤ (Real.log x) ^ B := one_le_pow₀ hlog
  have hceil : (Nat.ceil ((Real.log x) ^ B) : ℝ) < (Real.log x) ^ B + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  push_cast
  linarith

lemma endpt_numIntervals_le {δ A x : ℝ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hlog : 1 ≤ Real.log x)
    (hdom : (Real.log x) ^ δ ≤ δ * Real.log x) :
    endpt δ A x (numIntervals δ A x) ≤ 4 * x ^ δ := by
  unfold endpt jLo numIntervals
  set Δ : ℝ := stepDelta A x
  have hΔ0 : 0 < Δ := stepDelta_pos hx
  have hΔ1 : Δ ≤ 1 := stepDelta_le_one hA hlog
  have hlogΔ_pos : 0 < Real.log (1 + Δ) := Real.log_pos (by linarith)
  set T : ℝ := (δ * Real.log x - (Real.log x) ^ δ) / Real.log (1 + Δ)
  have hT_nn : 0 ≤ T := div_nonneg (by linarith) hlogΔ_pos.le
  have hL_le : ((Nat.ceil T + 1 : ℕ) : ℝ) ≤ T + 2 := by
    have h1 := Nat.ceil_lt_add_one hT_nn
    push_cast
    linarith
  have h1pΔ_pos : 0 < 1 + Δ := by linarith
  have hpow_eq : (1 + Δ) ^ (Nat.ceil T + 1) =
      Real.exp (((Nat.ceil T + 1 : ℕ) : ℝ) * Real.log (1 + Δ)) := by
    rw [← Real.rpow_natCast (1 + Δ), Real.rpow_def_of_pos h1pΔ_pos, mul_comm]
  rw [hpow_eq, ← Real.exp_add]
  have hexp_le : (Real.log x) ^ δ + ((Nat.ceil T + 1 : ℕ) : ℝ) * Real.log (1 + Δ) ≤
      δ * Real.log x + 2 * Real.log (1 + Δ) := by
    have hmul : ((Nat.ceil T + 1 : ℕ) : ℝ) * Real.log (1 + Δ) ≤
        (T + 2) * Real.log (1 + Δ) :=
      mul_le_mul_of_nonneg_right hL_le hlogΔ_pos.le
    have hTmul : T * Real.log (1 + Δ) = δ * Real.log x - (Real.log x) ^ δ :=
      div_mul_cancel₀ _ hlogΔ_pos.ne'
    linarith
  have hx_pos : 0 < x := by linarith
  calc
    Real.exp ((Real.log x) ^ δ + ((Nat.ceil T + 1 : ℕ) : ℝ) * Real.log (1 + Δ))
      ≤ Real.exp (δ * Real.log x + 2 * Real.log (1 + Δ)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (δ * Real.log x) * Real.exp (2 * Real.log (1 + Δ)) := Real.exp_add _ _
    _ = x ^ δ * (1 + Δ) ^ 2 := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) δ]
        congr 1
        rw [show (2 : ℝ) * Real.log (1 + Δ) = ((2 : ℕ) : ℝ) * Real.log (1 + Δ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ x ^ δ * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx_pos δ).le
        nlinarith
    _ = 4 * x ^ δ := by ring

/-! ### Unique Bilinear Factorization on `goodSet` -/

private lemma mem_Ioc_floor_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
  rw [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

private lemma exists_step_of_in_range {δ A x : ℝ} {p : ℕ}
    (hlo : endpt δ A x 0 < (p : ℝ))
    (hhi : (p : ℝ) ≤ endpt δ A x (numIntervals δ A x)) :
    ∃ ℓ < numIntervals δ A x, endpt δ A x ℓ < (p : ℝ) ∧ (p : ℝ) ≤ endpt δ A x (ℓ + 1) := by
  classical
  have hex : ∃ j, (p : ℝ) ≤ endpt δ A x j := ⟨numIntervals δ A x, hhi⟩
  let j := Nat.find hex
  have hj_le : (p : ℝ) ≤ endpt δ A x j := Nat.find_spec hex
  have hj_min : ∀ i < j, endpt δ A x i < (p : ℝ) := fun i hi =>
    lt_of_not_ge (Nat.find_min hex hi)
  have hj_pos : 1 ≤ j := by
    by_contra h0
    push Not at h0
    interval_cases j
    linarith
  have hj_bound : j ≤ numIntervals δ A x := Nat.find_min' hex hhi
  refine ⟨j - 1, by omega, ?_, ?_⟩
  · exact hj_min (j - 1) (by omega)
  · rwa [show j - 1 + 1 = j by omega]

private lemma exists_sub_of_in_step {δ A x : ℝ} {B : ℕ} {ℓ p : ℕ}
    (hlo : endpt δ A x ℓ < (p : ℝ)) (hhi : (p : ℝ) ≤ endpt δ A x (ℓ + 1)) :
    ∃ r < subCount B x, subPt δ A B x ℓ r < (p : ℝ) ∧ (p : ℝ) ≤ subPt δ A B x ℓ (r + 1) := by
  classical
  have hhi' : (p : ℝ) ≤ subPt δ A B x ℓ (subCount B x) := by rwa [subPt_end]
  have hex : ∃ j, (p : ℝ) ≤ subPt δ A B x ℓ j := ⟨subCount B x, hhi'⟩
  let j := Nat.find hex
  have hj_le : (p : ℝ) ≤ subPt δ A B x ℓ j := Nat.find_spec hex
  have hj_min : ∀ i < j, subPt δ A B x ℓ i < (p : ℝ) := fun i hi =>
    lt_of_not_ge (Nat.find_min hex hi)
  have hj_pos : 1 ≤ j := by
    by_contra h0
    push Not at h0
    interval_cases j
    rw [subPt_zero] at hj_le
    linarith
  have hj_bound : j ≤ subCount B x := Nat.find_min' hex hhi'
  refine ⟨j - 1, by omega, ?_, ?_⟩
  · exact hj_min (j - 1) (by omega)
  · rwa [show j - 1 + 1 = j by omega]

private lemma not_hasTwoPrimesInStep_mul_prime {δ A x : ℝ} (hx : 2 ≤ x) {ℓ m p : ℕ}
    (hℓ : ℓ < numIntervals δ A x)
    (hm : isComplFactor δ A x ℓ m)
    (hp : p.Prime)
    (hp_lo : endpt δ A x ℓ < (p : ℝ))
    (hp_hi : (p : ℝ) ≤ endpt δ A x (ℓ + 1)) :
    ∀ j ∈ Finset.range (numIntervals δ A x),
      ¬ hasTwoPrimesInStep (endpt δ A x j) (endpt δ A x (j + 1)) (m * p) := by
  intro j hj htwo
  obtain ⟨p₁, p₂, hp₁, hp₂, h1lo, h1hi, h2lo, h2hi, h12dvd⟩ := htwo
  have hmono := endpt_strictMono (δ := δ) (A := A) hx
  by_cases hjℓ : j = ℓ
  · subst hjℓ
    have hp_eq : ∀ q : ℕ, q.Prime → q ∣ m * p →
        endpt δ A x j < (q : ℝ) → (q : ℝ) ≤ endpt δ A x (j + 1) → q = p := by
      intro q hq hqdvd hqlo hqhi
      rcases hq.dvd_mul.mp hqdvd with hqm | hqp
      · exfalso
        have h0 : endpt δ A x 0 ≤ endpt δ A x j := hmono.monotone (Nat.zero_le j)
        rcases hm.2.1 q hq hqm with hle | hgt <;> linarith
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    have h1eq : p₁ = p := hp_eq p₁ hp₁ ((dvd_mul_right p₁ p₂).trans h12dvd) h1lo h1hi
    have h2eq : p₂ = p := hp_eq p₂ hp₂ ((dvd_mul_left p₂ p₁).trans h12dvd) h2lo h2hi
    rw [h1eq, h2eq] at h12dvd
    have hpm : p ∣ m := Nat.dvd_of_mul_dvd_mul_right hp.pos h12dvd
    have h0 : endpt δ A x 0 ≤ endpt δ A x j := hmono.monotone (Nat.zero_le j)
    rcases hm.2.1 p hp hpm with hle | hgt <;> linarith
  · have hne_p : ∀ q : ℕ, endpt δ A x j < (q : ℝ) → (q : ℝ) ≤ endpt δ A x (j + 1) → q ≠ p := by
      intro q hqlo hqhi hqp
      subst hqp
      rcases lt_or_gt_of_ne hjℓ with hlt | hgt
      · have hle : endpt δ A x (j + 1) ≤ endpt δ A x ℓ := hmono.monotone (by omega)
        linarith
      · have hle : endpt δ A x (ℓ + 1) ≤ endpt δ A x j := hmono.monotone (by omega)
        linarith
    have hne1 : p₁ ≠ p := hne_p p₁ h1lo h1hi
    have hne2 : p₂ ≠ p := hne_p p₂ h2lo h2hi
    have hcop : Nat.Coprime (p₁ * p₂) p :=
      Nat.Coprime.mul_left ((Nat.coprime_primes hp₁ hp).mpr hne1)
        ((Nat.coprime_primes hp₂ hp).mpr hne2)
    have h12m : p₁ * p₂ ∣ m := hcop.dvd_of_dvd_mul_right h12dvd
    exact hm.2.2 j hj ⟨p₁, p₂, hp₁, hp₂, h1lo, h1hi, h2lo, h2hi, h12m⟩

noncomputable def complFilter (δ A x : ℝ) (B : ℕ) (ℓ r : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ioc ⌊x / subPt δ A B x ℓ (r + 1)⌋₊
    ⌊4 * (x / subPt δ A B x ℓ (r + 1))⌋₊).filter
    (fun m => isComplFactor δ A x ℓ m)

noncomputable def primeSubFilter (δ A x : ℝ) (B : ℕ) (ℓ r m : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊).filter
    (fun p => p.Prime ∧ x < ((m * p : ℕ) : ℝ) ∧ ((m * p : ℕ) : ℝ) ≤ 2 * x ∧ P (m * p))

lemma mem_goodSet {δ A x : ℝ} {n : ℕ} :
    n ∈ goodSet δ A x ↔
      n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ∧
      hasPrimeInRange (jLo δ x) (endpt δ A x (numIntervals δ A x)) n ∧
      ∀ ℓ ∈ Finset.range (numIntervals δ A x),
        ¬ hasTwoPrimesInStep (endpt δ A x ℓ) (endpt δ A x (ℓ + 1)) n := by
  unfold goodSet
  simp only [Finset.mem_filter]

lemma mem_complFilter {δ A x : ℝ} {B ℓ r m : ℕ} :
    m ∈ complFilter δ A x B ℓ r ↔
      m ∈ Finset.Ioc ⌊x / subPt δ A B x ℓ (r + 1)⌋₊
        ⌊4 * (x / subPt δ A B x ℓ (r + 1))⌋₊ ∧
      isComplFactor δ A x ℓ m := by
  unfold complFilter
  simp only [Finset.mem_filter]

lemma mem_primeSubFilter {δ A x : ℝ} {B ℓ r m p : ℕ} {P : ℕ → Prop} :
    p ∈ primeSubFilter δ A x B ℓ r m P ↔
      p ∈ Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊ ∧
      p.Prime ∧ x < ((m * p : ℕ) : ℝ) ∧ ((m * p : ℕ) : ℝ) ≤ 2 * x ∧ P (m * p) := by
  unfold primeSubFilter
  simp only [Finset.mem_filter]

private lemma goodSet_factor_unique {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x)
    {ℓ₁ r₁ m₁ p₁ ℓ₂ r₂ m₂ p₂ : ℕ}
    (hr₁ : r₁ < subCount B x) (hr₂ : r₂ < subCount B x)
    (hm₁ : isComplFactor δ A x ℓ₁ m₁) (hm₂ : isComplFactor δ A x ℓ₂ m₂)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h1u : subPt δ A B x ℓ₁ r₁ < (p₁ : ℝ)) (h1v : (p₁ : ℝ) ≤ subPt δ A B x ℓ₁ (r₁ + 1))
    (h2u : subPt δ A B x ℓ₂ r₂ < (p₂ : ℝ)) (h2v : (p₂ : ℝ) ≤ subPt δ A B x ℓ₂ (r₂ + 1))
    (heq : m₁ * p₁ = m₂ * p₂) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ ∧ m₁ = m₂ ∧ p₁ = p₂ := by
  have hp₁_lo : endpt δ A x ℓ₁ < (p₁ : ℝ) := lt_of_le_of_lt (subPt_ge_endpt hx ℓ₁ r₁) h1u
  have hp₁_hi : (p₁ : ℝ) ≤ endpt δ A x (ℓ₁ + 1) := h1v.trans (subPt_le_endpt_succ hx (by omega))
  have hp₂_lo : endpt δ A x ℓ₂ < (p₂ : ℝ) := lt_of_le_of_lt (subPt_ge_endpt hx ℓ₂ r₂) h2u
  have hp₂_hi : (p₂ : ℝ) ≤ endpt δ A x (ℓ₂ + 1) := h2v.trans (subPt_le_endpt_succ hx (by omega))
  have hmono := endpt_strictMono (δ := δ) (A := A) hx
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp₁_dvd : p₁ ∣ m₂ * p₂ := heq ▸ dvd_mul_left p₁ m₁
      have hp₁_ne : p₁ ≠ p₂ := by
        intro hpeq
        subst hpeq
        have hle : endpt δ A x (ℓ₁ + 1) ≤ endpt δ A x ℓ₂ := hmono.monotone (by omega)
        linarith
      have hp₁_m₂ : p₁ ∣ m₂ := by
        rcases hp₁.dvd_mul.mp hp₁_dvd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h) hp₁_ne
      have h0 : endpt δ A x 0 ≤ endpt δ A x ℓ₁ := hmono.monotone (Nat.zero_le ℓ₁)
      have hup : endpt δ A x (ℓ₁ + 1) ≤ endpt δ A x (ℓ₂ + 1) := hmono.monotone (by omega)
      rcases hm₂.2.1 p₁ hp₁ hp₁_m₂ with hle | hgt' <;> linarith
    · have hp₂_dvd : p₂ ∣ m₁ * p₁ := heq.symm ▸ dvd_mul_left p₂ m₂
      have hp₂_ne : p₂ ≠ p₁ := by
        intro hpeq
        subst hpeq
        have hle : endpt δ A x (ℓ₂ + 1) ≤ endpt δ A x ℓ₁ := hmono.monotone (by omega)
        linarith
      have hp₂_m₁ : p₂ ∣ m₁ := by
        rcases hp₂.dvd_mul.mp hp₂_dvd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h) hp₂_ne
      have h0 : endpt δ A x 0 ≤ endpt δ A x ℓ₂ := hmono.monotone (Nat.zero_le ℓ₂)
      have hup : endpt δ A x (ℓ₂ + 1) ≤ endpt δ A x (ℓ₁ + 1) := hmono.monotone (by omega)
      rcases hm₁.2.1 p₂ hp₂ hp₂_m₁ with hle | hgt' <;> linarith
  subst hℓ_eq
  have hp_eq : p₁ = p₂ := by
    have hp₁_dvd : p₁ ∣ m₂ * p₂ := heq ▸ dvd_mul_left p₁ m₁
    rcases hp₁.dvd_mul.mp hp₁_dvd with h | h
    · exfalso
      have h0 : endpt δ A x 0 ≤ endpt δ A x ℓ₁ := hmono.monotone (Nat.zero_le ℓ₁)
      rcases hm₂.2.1 p₁ hp₁ h with hle | hgt <;> linarith
    · exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h
  subst hp_eq
  have hr_eq : r₁ = r₂ := by
    have hsub_mono := subPt_strictMono (δ := δ) (A := A) (B := B) hx ℓ₁
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hsub_mono.monotone (show r₁ + 1 ≤ r₂ by omega)
      linarith
    · have hle := hsub_mono.monotone (show r₂ + 1 ≤ r₁ by omega)
      linarith
  have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hp₁.pos heq
  exact ⟨rfl, hr_eq, hm_eq, rfl⟩

private lemma goodSet_factor_exists {δ A x : ℝ} {B : ℕ}
    (hx : 2 ≤ x) (hA : 0 ≤ A) (hB : 1 ≤ B) (hlog : 4 ≤ Real.log x)
    {P : ℕ → Prop} {n : ℕ} (hgood : n ∈ goodSet δ A x) (hPn : P n) :
    ∃ ℓ r m p : ℕ, ℓ < numIntervals δ A x ∧ r < subCount B x ∧
      m ∈ complFilter δ A x B ℓ r ∧ p ∈ primeSubFilter δ A x B ℓ r m P ∧ m * p = n := by
  classical
  obtain ⟨hnI, hhas, hnot2⟩ := mem_goodSet.mp hgood
  obtain ⟨hn_lo, hn_hi⟩ := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hnI
  have hex_ℓ : ∃ ℓ, ℓ < numIntervals δ A x ∧
      hasPrimeInRange (endpt δ A x ℓ) (endpt δ A x (ℓ + 1)) n := by
    obtain ⟨p, hp, hpn, hplo, hphi⟩ := hhas
    rw [← endpt_zero δ A x] at hplo
    obtain ⟨ℓ, hℓ, hℓlo, hℓhi⟩ := exists_step_of_in_range hplo hphi
    exact ⟨ℓ, hℓ, p, hp, hpn, hℓlo, hℓhi⟩
  set ℓ : ℕ := Nat.find hex_ℓ with hℓ_def
  have hℓ_spec : ℓ < numIntervals δ A x ∧
      hasPrimeInRange (endpt δ A x ℓ) (endpt δ A x (ℓ + 1)) n := Nat.find_spec hex_ℓ
  have hℓ_lt : ℓ < numIntervals δ A x := hℓ_spec.1
  obtain ⟨p, hp, hpn, hplo, hphi⟩ := hℓ_spec.2
  obtain ⟨r, hr_lt, hru, hrv⟩ := exists_sub_of_in_step (B := B) hplo hphi
  obtain ⟨m, hnm⟩ := hpn
  have hmp : m * p = n := by rw [mul_comm, ← hnm]
  have hm_pos : 1 ≤ m := by
    by_contra h0
    push Not at h0
    interval_cases m
    simp at hmp
    subst hmp
    simp at hn_lo
    linarith
  have hnot_pm : ¬ p ∣ m := by
    intro hpm
    have hpp : p * p ∣ n := by
      rw [← hmp]
      exact mul_dvd_mul_right hpm p
    exact hnot2 ℓ (Finset.mem_range.mpr hℓ_lt) ⟨p, p, hp, hp, hplo, hphi, hplo, hphi, hpp⟩
  have hmono := endpt_strictMono (δ := δ) (A := A) hx
  have hm_cf : isComplFactor δ A x ℓ m := by
    refine ⟨hm_pos, ?_, ?_⟩
    · intro q hq hqm
      by_contra hmid
      push Not at hmid
      obtain ⟨hq_gt0, hq_le⟩ := hmid
      have hqn : q ∣ n := hmp ▸ dvd_mul_of_dvd_left hqm p
      obtain ⟨j, hj_lt, hjlo, hjhi⟩ := exists_step_of_in_range hq_gt0
        (hq_le.trans (hmono.monotone (by omega)))
      have hj_le_ℓ : j ≤ ℓ := by
        by_contra hgt
        push Not at hgt
        have hle := hmono.monotone (show ℓ + 1 ≤ j by omega)
        linarith
      rcases lt_or_eq_of_le hj_le_ℓ with hj_lt_ℓ | rfl
      · exact Nat.find_min hex_ℓ (hℓ_def ▸ hj_lt_ℓ) ⟨hj_lt, q, hq, hqn, hjlo, hjhi⟩
      · by_cases hqp : q = p
        · exact hnot_pm (hqp ▸ hqm)
        · have hqp_dvd : q * p ∣ n := by
            rw [← hmp]
            exact mul_dvd_mul_right hqm p
          exact hnot2 ℓ (Finset.mem_range.mpr hℓ_lt)
            ⟨q, p, hq, hp, hjlo, hjhi, hplo, hphi, hqp_dvd⟩
    · intro j hj htwo
      obtain ⟨p₁, p₂, hp₁, hp₂, h1lo, h1hi, h2lo, h2hi, h12m⟩ := htwo
      exact hnot2 j hj
        ⟨p₁, p₂, hp₁, hp₂, h1lo, h1hi, h2lo, h2hi, hmp ▸ dvd_mul_of_dvd_left h12m p⟩
  have hv_pos : 0 < subPt δ A B x ℓ (r + 1) := subPt_pos hx ℓ (r + 1)
  have hu_pos : 0 < subPt δ A B x ℓ r := subPt_pos hx ℓ r
  have hvu : subPt δ A B x ℓ (r + 1) ≤ (5 / 4) * subPt δ A B x ℓ r :=
    subPt_step_le_five_fourths hx hA hB hlog ℓ r
  have hm_gt : x / subPt δ A B x ℓ (r + 1) < (m : ℝ) := by
    rw [div_lt_iff₀ hv_pos]
    have h1 : x < (m : ℝ) * (p : ℝ) := by exact_mod_cast (hmp.symm ▸ hn_lo)
    have h2 : (m : ℝ) * (p : ℝ) ≤ (m : ℝ) * subPt δ A B x ℓ (r + 1) :=
      mul_le_mul_of_nonneg_left hrv (Nat.cast_nonneg m)
    linarith
  have hm_le : (m : ℝ) ≤ 4 * (x / subPt δ A B x ℓ (r + 1)) := by
    have h1 : (m : ℝ) * subPt δ A B x ℓ r < 2 * x := by
      have hlt : (m : ℝ) * subPt δ A B x ℓ r < (m : ℝ) * (p : ℝ) :=
        mul_lt_mul_of_pos_left hru (by exact_mod_cast hm_pos)
      have hle : (m : ℝ) * (p : ℝ) ≤ 2 * x := by exact_mod_cast (hmp.symm ▸ hn_hi)
      linarith
    have h2 : (m : ℝ) * subPt δ A B x ℓ (r + 1) ≤ (5 / 4) * ((m : ℝ) * subPt δ A B x ℓ r) := by
      have := mul_le_mul_of_nonneg_left hvu (Nat.cast_nonneg m)
      linarith
    have h3 : (m : ℝ) * subPt δ A B x ℓ (r + 1) ≤ 4 * x := by linarith
    rw [← mul_div_assoc, le_div_iff₀ hv_pos]
    linarith
  have hm_mem : m ∈ complFilter δ A x B ℓ r := by
    refine mem_complFilter.mpr ⟨?_, hm_cf⟩
    exact (mem_Ioc_floor_iff (by positivity) (by positivity) m).mpr ⟨hm_gt, hm_le⟩
  have hp_mem : p ∈ primeSubFilter δ A x B ℓ r m P := by
    refine mem_primeSubFilter.mpr ⟨?_, hp, ?_, ?_, hmp.symm ▸ hPn⟩
    · exact (mem_Ioc_floor_iff hu_pos.le hv_pos.le p).mpr ⟨hru, hrv⟩
    · exact hmp.symm ▸ hn_lo
    · exact hmp.symm ▸ hn_hi
  exact ⟨ℓ, r, m, p, hℓ_lt, hr_lt, hm_mem, hp_mem, hmp⟩

theorem sum_goodSet_eq_nested
    {δ A x : ℝ} {B k : ℕ} (hx : 2 ≤ x) (hA : 0 ≤ A) (hB : 1 ≤ B) (hlog : 4 ≤ Real.log x)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (goodSet δ A x).filter P, tauK k n =
      ∑ ℓ ∈ Finset.range (numIntervals δ A x),
        ∑ r ∈ Finset.range (subCount B x),
          ∑ m ∈ complFilter δ A x B ℓ r,
            ∑ _p ∈ primeSubFilter δ A x B ℓ r m P,
              (k : ℝ) * tauK k m := by
  let Big : Finset (Σ ℓ : ℕ, Σ r : ℕ, Σ m : ℕ, ℕ) :=
    (Finset.range (numIntervals δ A x)).sigma fun ℓ =>
      (Finset.range (subCount B x)).sigma fun r =>
        (complFilter δ A x B ℓ r).sigma fun m => primeSubFilter δ A x B ℓ r m P
  have hRHS_eq :
      ∑ ℓ ∈ Finset.range (numIntervals δ A x),
        ∑ r ∈ Finset.range (subCount B x),
          ∑ m ∈ complFilter δ A x B ℓ r,
            ∑ p ∈ primeSubFilter δ A x B ℓ r m P,
              (k : ℝ) * tauK k m =
        ∑ t ∈ Big, (k : ℝ) * tauK k t.2.2.1 := by
    simp only [Big, Finset.sum_sigma]
  rw [hRHS_eq]
  symm
  refine Finset.sum_bij (fun t _ => t.2.2.1 * t.2.2.2) ?_ ?_ ?_ ?_
  · intro t ht
    rcases t with ⟨ℓ, r, m, p⟩
    simp only [Big, Finset.mem_sigma, Finset.mem_range] at ht
    obtain ⟨hℓ, hr, hm_mem, hp_mem⟩ := ht
    have hm_cf : isComplFactor δ A x ℓ m := (mem_complFilter.mp hm_mem).2
    obtain ⟨hpI, hp_pr, hmp_lo, hmp_hi, hP⟩ := mem_primeSubFilter.mp hp_mem
    obtain ⟨hp_gt_u, hp_le_v⟩ :=
      (mem_Ioc_floor_iff (subPt_pos hx ℓ r).le (subPt_pos hx ℓ (r + 1)).le p).mp hpI
    have hp_gt_M : endpt δ A x ℓ < (p : ℝ) := lt_of_le_of_lt (subPt_ge_endpt hx ℓ r) hp_gt_u
    have hp_le_M : (p : ℝ) ≤ endpt δ A x (ℓ + 1) :=
      hp_le_v.trans (subPt_le_endpt_succ hx (by omega))
    have hmono := endpt_strictMono (δ := δ) (A := A) hx
    have hmp_Ioc : m * p ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ :=
      (mem_Ioc_floor_iff (by linarith) (by linarith) (m * p)).mpr ⟨hmp_lo, hmp_hi⟩
    have hhas : hasPrimeInRange (jLo δ x) (endpt δ A x (numIntervals δ A x)) (m * p) := by
      refine ⟨p, hp_pr, dvd_mul_left p m, ?_, ?_⟩
      · rw [← endpt_zero δ A x]
        exact lt_of_le_of_lt (hmono.monotone (Nat.zero_le ℓ)) hp_gt_M
      · exact hp_le_M.trans (hmono.monotone (by omega))
    have hnot2 := not_hasTwoPrimesInStep_mul_prime hx hℓ hm_cf hp_pr hp_gt_M hp_le_M
    exact Finset.mem_filter.mpr ⟨mem_goodSet.mpr ⟨hmp_Ioc, hhas, hnot2⟩, hP⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rcases t₁ with ⟨ℓ₁, r₁, m₁, p₁⟩
    rcases t₂ with ⟨ℓ₂, r₂, m₂, p₂⟩
    dsimp only at heq
    simp only [Big, Finset.mem_sigma, Finset.mem_range] at ht₁ ht₂
    obtain ⟨_, hr₁, hm₁_mem, hp₁_mem⟩ := ht₁
    obtain ⟨_, hr₂, hm₂_mem, hp₂_mem⟩ := ht₂
    obtain ⟨hp₁I, hp₁_pr, _, _, _⟩ := mem_primeSubFilter.mp hp₁_mem
    obtain ⟨hp₂I, hp₂_pr, _, _, _⟩ := mem_primeSubFilter.mp hp₂_mem
    obtain ⟨h1u, h1v⟩ :=
      (mem_Ioc_floor_iff (subPt_pos hx ℓ₁ r₁).le (subPt_pos hx ℓ₁ (r₁ + 1)).le p₁).mp hp₁I
    obtain ⟨h2u, h2v⟩ :=
      (mem_Ioc_floor_iff (subPt_pos hx ℓ₂ r₂).le (subPt_pos hx ℓ₂ (r₂ + 1)).le p₂).mp hp₂I
    obtain ⟨rfl, rfl, rfl, rfl⟩ := goodSet_factor_unique hx hr₁ hr₂
      (mem_complFilter.mp hm₁_mem).2 (mem_complFilter.mp hm₂_mem).2
      hp₁_pr hp₂_pr h1u h1v h2u h2v heq
    rfl
  · intro n hn
    obtain ⟨hgood, hPn⟩ := Finset.mem_filter.mp hn
    obtain ⟨ℓ, r, m, p, hℓ_lt, hr_lt, hm_mem, hp_mem, hmp⟩ :=
      goodSet_factor_exists hx hA hB hlog hgood hPn
    refine ⟨⟨ℓ, r, m, p⟩, ?_, hmp⟩
    simp only [Big, Finset.mem_sigma, Finset.mem_range]
    exact ⟨hℓ_lt, hr_lt, hm_mem, hp_mem⟩
  · intro t ht
    rcases t with ⟨ℓ, r, m, p⟩
    simp only [Big, Finset.mem_sigma, Finset.mem_range] at ht
    obtain ⟨_, hr, hm_mem, hp_mem⟩ := ht
    have hm_cf : isComplFactor δ A x ℓ m := (mem_complFilter.mp hm_mem).2
    obtain ⟨hpI, hp_pr, _, _, _⟩ := mem_primeSubFilter.mp hp_mem
    obtain ⟨hru, hrv⟩ :=
      (mem_Ioc_floor_iff (subPt_pos hx ℓ r).le (subPt_pos hx ℓ (r + 1)).le p).mp hpI
    have hplo : endpt δ A x ℓ < (p : ℝ) := lt_of_le_of_lt (subPt_ge_endpt hx ℓ r) hru
    have hphi : (p : ℝ) ≤ endpt δ A x (ℓ + 1) :=
      hrv.trans (subPt_le_endpt_succ hx (by omega))
    have hndvd : ¬ p ∣ m := by
      intro hpm
      have h0 : endpt δ A x 0 ≤ endpt δ A x ℓ :=
        (endpt_strictMono hx).monotone (Nat.zero_le ℓ)
      rcases hm_cf.2.1 p hp_pr hpm with hle | hgt <;> linarith
    exact (tauK_mul_prime_of_not_dvd hm_cf.1 hp_pr hndvd).symm

/-! ### Exact Dyadic Short-Interval Indicator Identities -/

lemma sum_Ioc_short_eq_four_dyadic {u v x : ℝ} {m : ℕ}
    (hu : 0 < u) (huv : u < v) (hvu : v ≤ (5 / 4) * u)
    (hm : x / v < (m : ℝ))
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n → ((m * n : ℕ) : ℝ) ≤ 2 * x)
    (g : ℕ → ℂ) :
    ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter P, g n =
      (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter P, g n) -
      (∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter P, g n) +
      (∑ n ∈ (Finset.Ioc ⌊2 * u⌋₊ ⌊2 * (2 * u)⌋₊).filter P, g n) -
      (∑ n ∈ (Finset.Ioc ⌊2 * v⌋₊ ⌊2 * (2 * v)⌋₊).filter P, g n) := by
  let U : Finset ℕ := Finset.Ioc ⌊u⌋₊ ⌊4 * v⌋₊
  have hfl1 : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv.le
  have hfl2 : ⌊v⌋₊ ≤ ⌊2 * u⌋₊ := Nat.floor_mono (by linarith)
  have hfl3 : ⌊2 * u⌋₊ ≤ ⌊2 * v⌋₊ := Nat.floor_mono (by linarith)
  have hfl4 : ⌊2 * v⌋₊ ≤ ⌊2 * (2 * u)⌋₊ := Nat.floor_mono (by linarith)
  have hfl5 : ⌊2 * (2 * u)⌋₊ ≤ ⌊2 * (2 * v)⌋₊ := Nat.floor_mono (by linarith)
  have hfl6 : ⌊2 * (2 * v)⌋₊ = ⌊4 * v⌋₊ := by congr 1; ring
  have rewrite_sub : ∀ a b : ℕ, ⌊u⌋₊ ≤ a → b ≤ ⌊4 * v⌋₊ →
      ∑ n ∈ (Finset.Ioc a b).filter P, g n =
        ∑ n ∈ U, if a < n ∧ n ≤ b ∧ P n then g n else 0 := by
    intro a b ha hb
    rw [← Finset.sum_filter (s := U)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [U, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨lt_of_le_of_lt ha h1, h2.trans hb⟩, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [rewrite_sub ⌊u⌋₊ ⌊v⌋₊ le_rfl (by omega),
    rewrite_sub ⌊u⌋₊ ⌊2 * u⌋₊ le_rfl (by omega),
    rewrite_sub ⌊v⌋₊ ⌊2 * v⌋₊ hfl1 (by omega),
    rewrite_sub ⌊2 * u⌋₊ ⌊2 * (2 * u)⌋₊ (by omega) (by omega),
    rewrite_sub ⌊2 * v⌋₊ ⌊2 * (2 * v)⌋₊ (by omega) (by omega)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hPn : P n
  · have hn_le_4u : n ≤ ⌊2 * (2 * u)⌋₊ := by
      by_contra hgt
      push Not at hgt
      have hn_gt : 4 * u < (n : ℝ) := by
        have h1 := (Nat.floor_lt (by linarith : 0 ≤ 2 * (2 * u))).mp hgt
        linarith
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ 2 * x := by exact_mod_cast hP n hPn
      have hv_pos : 0 < v := by linarith
      have hx_nn : 0 ≤ x := by
        have hnn : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hP n hPn]
      have hm_pos : 0 < (m : ℝ) := lt_of_le_of_lt (div_nonneg hx_nn hv_pos.le) hm
      have hmv : x < (m : ℝ) * v := (div_lt_iff₀ hv_pos).mp hm
      have hprod : (m : ℝ) * (n : ℝ) > (m : ℝ) * (4 * u) := mul_lt_mul_of_pos_left hn_gt hm_pos
      have h4u : (m : ℝ) * (4 * u) ≥ (16 / 5) * ((m : ℝ) * v) := by nlinarith
      linarith
    have hn_le_4v : n ≤ ⌊2 * (2 * v)⌋₊ := hn_le_4u.trans hfl5
    by_cases h1 : n ≤ ⌊u⌋₊
    · have ha : ¬ (⌊u⌋₊ < n) := by omega
      have hb : ¬ (⌊v⌋₊ < n) := by omega
      have hc : ¬ (⌊2 * u⌋₊ < n) := by omega
      have hd : ¬ (⌊2 * v⌋₊ < n) := by omega
      simp [ha, hb, hc, hd]
    · by_cases h2 : n ≤ ⌊v⌋₊
      · have ha : ⌊u⌋₊ < n := by omega
        have hb : ¬ (⌊v⌋₊ < n) := by omega
        have hc : ¬ (⌊2 * u⌋₊ < n) := by omega
        have hd : ¬ (⌊2 * v⌋₊ < n) := by omega
        have h2u : n ≤ ⌊2 * u⌋₊ := h2.trans hfl2
        simp [ha, h2, h2u, hb, hc, hd, hPn]
      · by_cases h3 : n ≤ ⌊2 * u⌋₊
        · have ha : ⌊u⌋₊ < n := by omega
          have hb : ⌊v⌋₊ < n := by omega
          have hc : ¬ (⌊2 * u⌋₊ < n) := by omega
          have hd : ¬ (⌊2 * v⌋₊ < n) := by omega
          have h2v : n ≤ ⌊2 * v⌋₊ := h3.trans hfl3
          simp [ha, h2, h3, hb, h2v, hc, hd, hPn]
        · by_cases h4 : n ≤ ⌊2 * v⌋₊
          · have ha : ¬ (n ≤ ⌊v⌋₊) := h2
            have hb : ¬ (n ≤ ⌊2 * u⌋₊) := h3
            have hc : ⌊v⌋₊ < n := by omega
            have hd : ⌊2 * u⌋₊ < n := by omega
            have he : ¬ (⌊2 * v⌋₊ < n) := by omega
            simp [ha, hb, hc, hd, h4, hn_le_4u, he, hPn]
          · have ha : ¬ (n ≤ ⌊v⌋₊) := h2
            have hb : ¬ (n ≤ ⌊2 * u⌋₊) := h3
            have hc : ¬ (n ≤ ⌊2 * v⌋₊) := h4
            have hd : ⌊2 * u⌋₊ < n := by omega
            have he : ⌊2 * v⌋₊ < n := by omega
            simp [ha, hb, hc, hd, he, hn_le_4u, hn_le_4v, hPn]
  · simp [hPn]

lemma sum_Ioc_short_eq_two_dyadic {u v x : ℝ} {m : ℕ}
    (hu : 0 < u) (huv : u < v) (hvu : v ≤ (5 / 4) * u)
    (hm : 2 * (x / v) < (m : ℝ))
    (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n → ((m * n : ℕ) : ℝ) ≤ 2 * x)
    (g : ℕ → ℂ) :
    ∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter P, g n =
      (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter P, g n) -
      (∑ n ∈ (Finset.Ioc ⌊v⌋₊ ⌊2 * v⌋₊).filter P, g n) := by
  let U : Finset ℕ := Finset.Ioc ⌊u⌋₊ ⌊2 * v⌋₊
  have hfl1 : ⌊u⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono huv.le
  have hfl2 : ⌊v⌋₊ ≤ ⌊2 * u⌋₊ := Nat.floor_mono (by linarith)
  have hfl3 : ⌊2 * u⌋₊ ≤ ⌊2 * v⌋₊ := Nat.floor_mono (by linarith)
  have rewrite_sub : ∀ a b : ℕ, ⌊u⌋₊ ≤ a → b ≤ ⌊2 * v⌋₊ →
      ∑ n ∈ (Finset.Ioc a b).filter P, g n =
        ∑ n ∈ U, if a < n ∧ n ≤ b ∧ P n then g n else 0 := by
    intro a b ha hb
    rw [← Finset.sum_filter (s := U)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [U, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨lt_of_le_of_lt ha h1, h2.trans hb⟩, h1, h2, h3⟩
    · rintro ⟨_, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [rewrite_sub ⌊u⌋₊ ⌊v⌋₊ le_rfl (by omega),
    rewrite_sub ⌊u⌋₊ ⌊2 * u⌋₊ le_rfl hfl3,
    rewrite_sub ⌊v⌋₊ ⌊2 * v⌋₊ hfl1 le_rfl,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hPn : P n
  · have hn_le_2u : n ≤ ⌊2 * u⌋₊ := by
      by_contra hgt
      push Not at hgt
      have hn_gt : 2 * u < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
      have hmn_le : (m : ℝ) * (n : ℝ) ≤ 2 * x := by exact_mod_cast hP n hPn
      have hv_pos : 0 < v := by linarith
      have hx_nn : 0 ≤ x := by
        have hnn : (0 : ℝ) ≤ ((m * n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hP n hPn]
      have hm_pos : 0 < (m : ℝ) := by
        have hdiv_nn : 0 ≤ 2 * (x / v) := by positivity
        linarith
      have hmv : 2 * x < (m : ℝ) * v := by
        have h1 : 2 * x / v < (m : ℝ) := by rw [mul_div_assoc]; exact hm
        exact (div_lt_iff₀ hv_pos).mp h1
      have hprod : (m : ℝ) * (n : ℝ) > (m : ℝ) * (2 * u) := mul_lt_mul_of_pos_left hn_gt hm_pos
      have h2u : (m : ℝ) * (2 * u) ≥ (8 / 5) * ((m : ℝ) * v) := by nlinarith
      linarith
    have hn_le_2v : n ≤ ⌊2 * v⌋₊ := hn_le_2u.trans hfl3
    by_cases h1 : n ≤ ⌊u⌋₊
    · have ha : ¬ (⌊u⌋₊ < n) := by omega
      have hb : ¬ (⌊v⌋₊ < n) := by omega
      simp [ha, hb]
    · by_cases h2 : n ≤ ⌊v⌋₊
      · have ha : ⌊u⌋₊ < n := by omega
        have hb : ¬ (⌊v⌋₊ < n) := by omega
        simp [ha, h2, hn_le_2u, hb, hPn]
      · have ha : ⌊u⌋₊ < n := by omega
        have hb : ⌊v⌋₊ < n := by omega
        simp [ha, h2, hn_le_2u, hb, hn_le_2v, hPn]
  · simp [hPn]

/-! ### Telescoping Bound for Prime-Power Reciprocals -/

private lemma sum_biUnion_le_of_nonneg_aux {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

private lemma sum_Icc_telescope_inv (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
  by_cases hab : a ≤ b
  · have htele : ∀ n : ℕ, a ≤ n →
        ∑ m ∈ Finset.Icc a n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
          1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        rw [Finset.sum_Icc_succ_top hn]
        by_cases hle : a ≤ n
        · rw [ihn hle]
          push_cast
          ring
        · have heq : a = n + 1 := by omega
          subst heq
          have hempty : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty, zero_add]
    rw [htele b hab]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      have : 2 ≤ b := ha.trans hab
      exact_mod_cast (by omega : 0 < b)
    linarith [div_pos one_pos hb_pos]
  · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    exact div_nonneg zero_le_one ha1_pos.le

private lemma sum_Icc_inv_pow_le {M : ℝ} (hM : 1 ≤ M) {e N : ℕ} (he : 2 ≤ e) :
    ∑ m ∈ (Finset.Icc 2 N).filter (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ)),
      (1 / ((m ^ e : ℕ) : ℝ)) ≤ 2 / Real.sqrt M := by
  let p₀ : ℕ := max 2 (⌊M ^ ((1 : ℝ) / (e : ℝ))⌋₊ + 1)
  have hp₀2 : 2 ≤ p₀ := le_max_left _ _
  have hp₀R2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀2
  have hp₀_gt : M ^ ((1 : ℝ) / (e : ℝ)) < (p₀ : ℝ) := by
    have h1 : M ^ ((1 : ℝ) / (e : ℝ)) < (⌊M ^ ((1 : ℝ) / (e : ℝ))⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (⌊M ^ ((1 : ℝ) / (e : ℝ))⌋₊ + 1 : ℕ) ≤ p₀ := le_max_right _ _
    have h2R : ((⌊M ^ ((1 : ℝ) / (e : ℝ))⌋₊ : ℝ) + 1) ≤ (p₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hp₀_pow : M ≤ (p₀ : ℝ) ^ e := by
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
    have h1 : (M ^ ((1 : ℝ) / (e : ℝ))) ^ e ≤ (p₀ : ℝ) ^ e :=
      pow_le_pow_left₀ (by positivity) hp₀_gt.le e
    rw [← Real.rpow_natCast (M ^ ((1 : ℝ) / (e : ℝ))) e, ← Real.rpow_mul (by linarith),
      one_div_mul_cancel he_pos.ne', Real.rpow_one] at h1
    exact h1
  have hp₀_sqrt : Real.sqrt M ≤ (p₀ : ℝ) ^ (e - 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hexp : e ≤ 2 * (e - 1) := by omega
    calc
      M ≤ (p₀ : ℝ) ^ e := hp₀_pow
      _ ≤ (p₀ : ℝ) ^ (2 * (e - 1)) := pow_le_pow_right₀ (by linarith) hexp
      _ = ((p₀ : ℝ) ^ (e - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
  have hsub : (Finset.Icc 2 N).filter (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ)) ⊆
      Finset.Icc p₀ N := by
    intro m hm
    obtain ⟨hmI, hgt⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hmI
    refine Finset.mem_Icc.mpr ⟨max_le hm2 ?_, hmN⟩
    have hm_gt : M ^ ((1 : ℝ) / (e : ℝ)) < (m : ℝ) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have h1 : M ^ ((1 : ℝ) / (e : ℝ)) < (((m ^ e : ℕ) : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) :=
        Real.rpow_lt_rpow (by linarith) hgt (by positivity)
      rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) e, ← Real.rpow_mul (Nat.cast_nonneg m),
        mul_one_div_cancel he_pos.ne', Real.rpow_one] at h1
      exact h1
    have hfl : ⌊M ^ ((1 : ℝ) / (e : ℝ))⌋₊ < m :=
      (Nat.floor_lt (by positivity)).mpr hm_gt
    omega
  have hterm : ∀ m ∈ Finset.Icc p₀ N,
      1 / ((m ^ e : ℕ) : ℝ) ≤
        (1 / (p₀ : ℝ) ^ (e - 2)) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    intro m hm
    have hmp₀ : p₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : 2 ≤ m := hp₀2.trans hmp₀
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmp₀R : (p₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmp₀
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
    have hpow_split : ((m ^ e : ℕ) : ℝ) = (m : ℝ) ^ (e - 2) * ((m : ℝ) * (m : ℝ)) := by
      rw [Nat.cast_pow, ← pow_two, ← pow_add, show (e - 2) + 2 = e by omega]
    have hden_le : (p₀ : ℝ) ^ (e - 2) * ((m : ℝ) * ((m : ℝ) - 1)) ≤ ((m ^ e : ℕ) : ℝ) := by
      rw [hpow_split]
      exact mul_le_mul (pow_le_pow_left₀ hp₀_pos.le hmp₀R (e - 2))
        (mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
        (mul_nonneg hm_pos.le hm1_pos.le) (pow_nonneg hm_pos.le _)
    have hrhs_eq : (1 / (p₀ : ℝ) ^ (e - 2)) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / ((p₀ : ℝ) ^ (e - 2) * ((m : ℝ) * ((m : ℝ) - 1))) := by
      have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hm1 : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
      have hp0 : (p₀ : ℝ) ^ (e - 2) ≠ 0 := (pow_pos hp₀_pos _).ne'
      field_simp [hm0, hm1, hp0]
      ring
    rw [hrhs_eq]
    have hden_pos : 0 < (p₀ : ℝ) ^ (e - 2) * ((m : ℝ) * ((m : ℝ) - 1)) :=
      mul_pos (pow_pos hp₀_pos _) (mul_pos hm_pos hm1_pos)
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hden_ge : Real.sqrt M / 2 ≤ (p₀ : ℝ) ^ (e - 2) * ((p₀ : ℝ) - 1) := by
    have h1 : (p₀ : ℝ) / 2 ≤ (p₀ : ℝ) - 1 := by linarith
    have h2 : (p₀ : ℝ) ^ (e - 2) * ((p₀ : ℝ) / 2) = (p₀ : ℝ) ^ (e - 1) / 2 := by
      have heq : (p₀ : ℝ) ^ (e - 2) * (p₀ : ℝ) = (p₀ : ℝ) ^ (e - 1) := by
        rw [← pow_succ, show e - 2 + 1 = e - 1 by omega]
      linarith
    have h3 : (p₀ : ℝ) ^ (e - 2) * ((p₀ : ℝ) / 2) ≤ (p₀ : ℝ) ^ (e - 2) * ((p₀ : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  calc
    ∑ m ∈ (Finset.Icc 2 N).filter (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ)),
        (1 / ((m ^ e : ℕ) : ℝ))
      ≤ ∑ m ∈ Finset.Icc p₀ N, (1 / ((m ^ e : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Icc p₀ N,
          (1 / (p₀ : ℝ) ^ (e - 2)) * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / (p₀ : ℝ) ^ (e - 2)) *
          ∑ m ∈ Finset.Icc p₀ N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (p₀ : ℝ) ^ (e - 2)) * (1 / ((p₀ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_telescope_inv p₀ N hp₀2) (by positivity)
    _ = 1 / ((p₀ : ℝ) ^ (e - 2) * ((p₀ : ℝ) - 1)) := by rw [one_div_mul_one_div]
    _ ≤ 1 / (Real.sqrt M / 2) :=
        one_div_le_one_div_of_le (by linarith) hden_ge
    _ = 2 / Real.sqrt M := by rw [one_div_div]

theorem sum_inv_prime_pow_ge_two_le {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ (Finset.Ioc ⌊M⌋₊ ⌊N⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
      (1 / (n : ℝ)) ≤
      (2 * (Real.log (2 * N) / Real.log 2)) / Real.sqrt M := by
  classical
  let S : Finset ℕ :=
    (Finset.Ioc ⌊M⌋₊ ⌊N⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime)
  let E : ℕ := Nat.log 2 ⌊N⌋₊
  let cov : Finset ℕ :=
    (Finset.Icc 2 E).biUnion fun e =>
      ((Finset.Icc 2 ⌊N⌋₊).filter (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ))).image (fun m : ℕ => m ^ e)
  have hcov : S ⊆ cov := by
    intro n hn
    obtain ⟨hnI, hpp, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_gt, _⟩ := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hnI
    obtain ⟨p, e, hp_nat, he_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp : p.Prime := hp_nat
    have he2 : 2 ≤ e := by
      by_contra hlt
      push Not at hlt
      have he1 : e = 1 := by omega
      subst he1
      simp at hnp
      exact hnp hp
    have hpe_le : p ^ e ≤ ⌊N⌋₊ := (Finset.mem_Ioc.mp hnI).2
    have h2e_le : 2 ^ e ≤ ⌊N⌋₊ := (Nat.pow_le_pow_left hp.two_le e).trans hpe_le
    have hNfl_pos : 0 < ⌊N⌋₊ := by
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
      omega
    have he_le_E : e ≤ E :=
      (Nat.le_log_iff_pow_le (by norm_num) hNfl_pos.ne').mpr h2e_le
    have hp_le : p ≤ ⌊N⌋₊ := by
      have : p ≤ p ^ e := Nat.le_self_pow (by omega) p
      exact this.trans hpe_le
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_Icc.mpr ⟨he2, he_le_E⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hn_gt⟩, rfl⟩
  have hbi : ∑ n ∈ cov, (1 / (n : ℝ)) ≤
      ∑ e ∈ Finset.Icc 2 E, (2 / Real.sqrt M) := by
    calc
      ∑ n ∈ cov, (1 / (n : ℝ))
        ≤ ∑ e ∈ Finset.Icc 2 E,
            ∑ n ∈ ((Finset.Icc 2 ⌊N⌋₊).filter
              (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ))).image (fun m : ℕ => m ^ e),
              (1 / (n : ℝ)) :=
          sum_biUnion_le_of_nonneg_aux _ _ (fun n : ℕ => (1 / (n : ℝ)))
            (fun _ _ _ _ => by positivity)
      _ ≤ ∑ e ∈ Finset.Icc 2 E,
            ∑ m ∈ (Finset.Icc 2 ⌊N⌋₊).filter (fun m : ℕ => M < ((m ^ e : ℕ) : ℝ)),
              (1 / ((m ^ e : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (1 / (n : ℝ)))
            (fun _ _ => by positivity)
      _ ≤ ∑ e ∈ Finset.Icc 2 E, (2 / Real.sqrt M) :=
          Finset.sum_le_sum fun e he => sum_Icc_inv_pow_le hM (Finset.mem_Icc.mp he).1
  have hcardE : ((Finset.Icc 2 E).card : ℝ) ≤ Real.log (2 * N) / Real.log 2 := by
    have hcard_le : (Finset.Icc 2 E).card ≤ E := by
      simp only [Nat.card_Icc]
      omega
    have hE_le : (E : ℝ) ≤ Real.log (2 * N) / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have h2E : (2 : ℝ) ^ E ≤ 2 * N := by
        by_cases hfl0 : ⌊N⌋₊ = 0
        · simp [E, hfl0]
          linarith
        · have h1 : 2 ^ E ≤ ⌊N⌋₊ := Nat.pow_log_le_self 2 hfl0
          have h2 : ((2 ^ E : ℕ) : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast h1
          have h3 : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
          push_cast at h2
          linarith
      have hlog := Real.log_le_log (by positivity) h2E
      rw [Real.log_pow] at hlog
      exact hlog
    exact (by exact_mod_cast hcard_le : ((Finset.Icc 2 E).card : ℝ) ≤ (E : ℝ)).trans hE_le
  calc
    ∑ n ∈ S, (1 / (n : ℝ))
      ≤ ∑ n ∈ cov, (1 / (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
    _ ≤ ∑ _e ∈ Finset.Icc 2 E, (2 / Real.sqrt M) := hbi
    _ = ((Finset.Icc 2 E).card : ℝ) * (2 / Real.sqrt M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (2 * N) / Real.log 2) * (2 / Real.sqrt M) :=
        mul_le_mul_of_nonneg_right hcardE (by positivity)
    _ = (2 * (Real.log (2 * N) / Real.log 2)) / Real.sqrt M := by ring

/-! ### Partitioning Sums over Consecutive Subintervals -/

lemma sum_Ioc_partition_subPt {δ A x : ℝ} {B : ℕ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ ℓ ∈ Finset.range (numIntervals δ A x),
      ∑ r ∈ Finset.range (subCount B x),
        ∑ n ∈ Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊, f n =
      ∑ n ∈ Finset.Ioc ⌊endpt δ A x 0⌋₊ ⌊endpt δ A x (numIntervals δ A x)⌋₊, f n := by
  have htele : ∀ (g : ℕ → ℕ), Monotone g → ∀ m : ℕ,
      ∑ i ∈ Finset.range m, ∑ n ∈ Finset.Ioc (g i) (g (i + 1)), f n =
        ∑ n ∈ Finset.Ioc (g 0) (g m), f n := by
    intro g hg m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hdisj : Disjoint (Finset.Ioc (g 0) (g m)) (Finset.Ioc (g m) (g (m + 1))) := by
        refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
        have h1 := (Finset.mem_Ioc.mp hn1).2
        have h2 := (Finset.mem_Ioc.mp hn2).1
        omega
      rw [← Finset.sum_union hdisj, Finset.Ioc_union_Ioc_eq_Ioc (hg (Nat.zero_le m))
        (hg (Nat.le_succ m))]
  have hinner : ∀ ℓ : ℕ,
      ∑ r ∈ Finset.range (subCount B x),
        ∑ n ∈ Finset.Ioc ⌊subPt δ A B x ℓ r⌋₊ ⌊subPt δ A B x ℓ (r + 1)⌋₊, f n =
        ∑ n ∈ Finset.Ioc ⌊endpt δ A x ℓ⌋₊ ⌊endpt δ A x (ℓ + 1)⌋₊, f n := by
    intro ℓ
    have hmon : Monotone (fun r => ⌊subPt δ A B x ℓ r⌋₊) :=
      fun a b hab => Nat.floor_mono ((subPt_strictMono hx ℓ).monotone hab)
    rw [htele _ hmon (subCount B x), subPt_zero, subPt_end]
  simp_rw [hinner]
  have hmonL : Monotone (fun ℓ => ⌊endpt δ A x ℓ⌋₊) :=
    fun a b hab => Nat.floor_mono ((endpt_strictMono hx).monotone hab)
  exact htele _ hmonL (numIntervals δ A x)

/-! ### Error Bounds: Logarithm Approximation and Prime Powers -/

theorem sum_compSet_tauK_ap_and_coprime_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x Q : ℝ) (a : ℤ),
      12 ≤ x → 1 ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      ∑ q ∈ compSet Q a,
        ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))), tauK k n) +
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
             (fun n : ℕ => Nat.Coprime n q), tauK k n)) ≤
        C * x * (Real.log x) ^ (2 ^ (2 * k) + 4) := by
  obtain ⟨C₁, hC₁, hsum2k⟩ := FouvryRadziwill.sum_tau_pow_le (2 * k)
  obtain ⟨C₂, hC₂, hsum2⟩ := FouvryRadziwill.sum_tau_pow_le 2
  obtain ⟨C₃, hC₃, hsumk⟩ := FouvryRadziwill.sum_tau_pow_le k
  obtain ⟨Cφ, hCφ, htot⟩ := FouvryRadziwillComp.sum_inv_totient_Icc_le
  set K : ℝ := (2 * C₁ + 3 * C₂ + 2 * Cφ * C₃) * (2 : ℝ) ^ (2 ^ (2 * k) + 4)
  refine ⟨K, by positivity, fun x Q a hx hQ ha1 ha_le => ?_⟩
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  have hlog_6x : Real.log (6 * x) ≤ 2 * Real.log x := by
    have h1 : 6 * x ≤ x ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have hlog_4x : Real.log (4 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlog_6x
  have hpow_le : ∀ r : ℕ, r ≤ 2 ^ (2 * k) + 4 →
      (Real.log (6 * x)) ^ r ≤ (2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4) := by
    intro r hr
    calc
      (Real.log (6 * x)) ^ r
        ≤ (2 * Real.log x) ^ r :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_6x r
      _ ≤ (2 * Real.log x) ^ (2 ^ (2 * k) + 4) :=
          pow_le_pow_right₀ (by linarith) hr
      _ = (2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4) := mul_pow _ _ _
  have hpow4x_le : ∀ r : ℕ, r ≤ 2 ^ (2 * k) + 4 →
      (Real.log (4 * x)) ^ r ≤ (2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4) := by
    intro r hr
    exact (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) (by linarith)) r).trans (hpow_le r hr)
  -- Part 1: AP sum swapped over q and n
  have hpart1 :
      ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
          tauK k n ≤
        (2 * C₁ + 3 * C₂) * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
          (Real.log x) ^ (2 ^ (2 * k) + 4)) := by
    have hswap :
        ∑ q ∈ compSet Q a,
          ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
            tauK k n =
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) *
              tauK k n := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hshift_pos : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (n : ℤ) - a := by
      intro n hn
      have hn_gt : x < (n : ℝ) := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.1
      have ha_abs : (a : ℝ) ≤ (a.natAbs : ℝ) := by
        rw [← Int.cast_natCast]
        exact Int.cast_le.mpr (by omega)
      have hR : (0 : ℝ) < ((n : ℤ) - a : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    have hterm : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) *
          tauK k n ≤
          FouvryRadziwill.tau n ^ (2 * k) + FouvryRadziwill.tau ((n : ℤ) - a).natAbs ^ 2 := by
      intro n hn
      have hn_pos : 1 ≤ n := by
        have hn_gt : x < (n : ℝ) := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.1
        have : (1 : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this.le
      have hna_pos : 0 < (n : ℤ) - a := hshift_pos n hn
      have hna_nat_pos : 1 ≤ ((n : ℤ) - a).natAbs := by omega
      have hsub : (compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))) ⊆
          ((n : ℤ) - a).natAbs.divisors := by
        intro q hq
        have hqdvd : (q : ℤ) ∣ ((n : ℤ) - a) := (Finset.mem_filter.mp hq).2
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        exact Int.natCast_dvd.mp hqdvd
      have hcard_le : (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) ≤
          FouvryRadziwill.tau ((n : ℤ) - a).natAbs := by
        unfold FouvryRadziwill.tau
        exact_mod_cast Finset.card_le_card hsub
      have htauk_le : tauK k n ≤ FouvryRadziwill.tau n ^ k := by
        unfold FouvryRadziwill.tau
        exact tauK_le_tau_pow k n hn_pos
      have hmul : (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) *
          tauK k n ≤ FouvryRadziwill.tau ((n : ℤ) - a).natAbs * FouvryRadziwill.tau n ^ k :=
        mul_le_mul hcard_le htauk_le (tauK_nonneg k n) (FouvryRadziwill.tau_nonneg _)
      have hamgm : FouvryRadziwill.tau ((n : ℤ) - a).natAbs * FouvryRadziwill.tau n ^ k ≤
          FouvryRadziwill.tau n ^ (2 * k) + FouvryRadziwill.tau ((n : ℤ) - a).natAbs ^ 2 := by
        have hsq : 0 ≤ (FouvryRadziwill.tau n ^ k - FouvryRadziwill.tau ((n : ℤ) - a).natAbs) ^ 2 :=
          sq_nonneg _
        have hpow2 : (FouvryRadziwill.tau n ^ k) ^ 2 = FouvryRadziwill.tau n ^ (2 * k) := by
          rw [← pow_mul, mul_comm]
        nlinarith
      exact hmul.trans hamgm
    have hsum_A : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ (2 * k) ≤
        2 * C₁ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by
      have hsub : Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
        intro n hn
        have hn_gt : x < (n : ℝ) := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.1
        have hn1 : 1 ≤ n := by
          have : (1 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this.le
        exact Finset.mem_Icc.mpr ⟨hn1, (Finset.mem_Ioc.mp hn).2⟩
      have h1 := hsum2k (2 * x) (by linarith)
      rw [show 2 * (2 * x) = 4 * x by ring] at h1
      calc
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ (2 * k)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ (2 * k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg (FouvryRadziwill.tau_nonneg _) _
        _ ≤ C₁ * (2 * x) * (Real.log (4 * x)) ^ (2 ^ (2 * k)) := h1
        _ ≤ C₁ * (2 * x) * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) :=
            mul_le_mul_of_nonneg_left (hpow4x_le _ (by omega)) (by positivity)
        _ = 2 * C₁ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by ring
    have hsum_B : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        FouvryRadziwill.tau ((n : ℤ) - a).natAbs ^ 2 ≤
        3 * C₂ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by
      let φ : ℕ → ℕ := fun n => ((n : ℤ) - a).natAbs
      have hinj : Set.InjOn φ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : 0 < (n₁ : ℤ) - a := hshift_pos n₁ hn₁
        have h2 : 0 < (n₂ : ℤ) - a := hshift_pos n₂ hn₂
        dsimp only [φ] at heq
        omega
      have himg_sub : (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).image φ ⊆ Finset.Icc 1 ⌊3 * x⌋₊ := by
        intro t ht
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
        have h1 : 0 < (n : ℤ) - a := hshift_pos n hn
        have hn_le : (n : ℝ) ≤ 2 * x := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.2
        have hna_le : (φ n : ℝ) ≤ 3 * x := by
          have hcast : (φ n : ℤ) = (n : ℤ) - a := Int.natAbs_of_nonneg (by omega)
          have hR : (φ n : ℝ) = (n : ℝ) - (a : ℝ) := by exact_mod_cast hcast
          have hneg : -(a : ℝ) ≤ (a.natAbs : ℝ) := by
            rw [← Int.cast_neg, ← Int.cast_natCast]
            exact Int.cast_le.mpr (by omega)
          linarith
        exact Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, (Nat.le_floor_iff (by linarith)).mpr hna_le⟩
      have h1 := hsum2 (3 * x) (by linarith)
      rw [show 2 * (3 * x) = 6 * x by ring] at h1
      calc
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau (φ n) ^ 2
          = ∑ t ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).image φ, FouvryRadziwill.tau t ^ 2 :=
            (Finset.sum_image (f := fun t : ℕ => FouvryRadziwill.tau t ^ 2) hinj).symm
        _ ≤ ∑ t ∈ Finset.Icc 1 ⌊3 * x⌋₊, FouvryRadziwill.tau t ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
              pow_nonneg (FouvryRadziwill.tau_nonneg _) 2
        _ ≤ C₂ * (3 * x) * (Real.log (6 * x)) ^ (2 ^ 2) := h1
        _ ≤ C₂ * (3 * x) * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) :=
            mul_le_mul_of_nonneg_left (hpow_le 4 (Nat.le_add_left 4 _)) (by positivity)
        _ = 3 * C₂ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by ring
    calc
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)))).card : ℝ) * tauK k n
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (FouvryRadziwill.tau n ^ (2 * k) + FouvryRadziwill.tau ((n : ℤ) - a).natAbs ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ (2 * k)) +
          (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau ((n : ℤ) - a).natAbs ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ (2 * C₁ + 3 * C₂) * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
            (Real.log x) ^ (2 ^ (2 * k) + 4)) := by linarith
  -- Part 2: 1 / φ(q) term
  have hpart2 :
      ∑ q ∈ compSet Q a,
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), tauK k n) ≤
        2 * Cφ * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
          (Real.log x) ^ (2 ^ (2 * k) + 4)) := by
    have hcomp_sub : compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) := by
      intro q hq
      obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqI, hq1⟩
    have htot_Q : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ Cφ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub fun _ _ _ => by positivity).trans (htot Q hQ)
    have hinner : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n ≤
        2 * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by
      have hsub : Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
        intro n hn
        have hn_gt : x < (n : ℝ) := (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.1
        have hn1 : 1 ≤ n := by
          have : (1 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this.le
        exact Finset.mem_Icc.mpr ⟨hn1, (Finset.mem_Ioc.mp hn).2⟩
      have h1 := hsumk (2 * x) (by linarith)
      rw [show 2 * (2 * x) = 4 * x by ring] at h1
      have h2k_le : 2 ^ k ≤ 2 ^ (2 * k) + 4 :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 2 * k)).trans (Nat.le_add_right _ _)
      calc
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n
          ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ k := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_gt : x < (n : ℝ) :=
              (mem_Ioc_floor_iff (by linarith) (by linarith) n).mp hn |>.1
            have hn1 : 1 ≤ n := by
              have : (1 : ℝ) < (n : ℝ) := by linarith
              exact_mod_cast this.le
            exact tauK_le_tau_pow k n hn1
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊, FouvryRadziwill.tau n ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg (FouvryRadziwill.tau_nonneg _) k
        _ ≤ C₃ * (2 * x) * (Real.log (4 * x)) ^ (2 ^ k) := h1
        _ ≤ C₃ * (2 * x) * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) :=
            mul_le_mul_of_nonneg_left (hpow4x_le _ h2k_le) (by positivity)
        _ = 2 * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) * (Real.log x) ^ (2 ^ (2 * k) + 4)) := by ring
    calc
      ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) *
          ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n q), tauK k n
        ≤ ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) *
            ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => tauK_nonneg k _
      _ = (∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ))) *
            (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, tauK k n) := by rw [← Finset.sum_mul]
      _ ≤ Cφ * (2 * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
            (Real.log x) ^ (2 ^ (2 * k) + 4))) :=
          mul_le_mul htot_Q hinner
            (Finset.sum_nonneg fun _ _ => tauK_nonneg k _) hCφ.le
      _ = 2 * Cφ * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
            (Real.log x) ^ (2 ^ (2 * k) + 4)) := by ring
  rw [Finset.sum_add_distrib]
  have hcomb : (2 * C₁ + 3 * C₂) * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
      (Real.log x) ^ (2 ^ (2 * k) + 4)) +
      2 * Cφ * C₃ * x * ((2 : ℝ) ^ (2 ^ (2 * k) + 4) *
      (Real.log x) ^ (2 ^ (2 * k) + 4)) =
      K * x * (Real.log x) ^ (2 ^ (2 * k) + 4) := by
    dsimp [K]
    ring
  linarith

private lemma divisors_card_of_isPrimePow_le {n : ℕ} {x : ℝ} (hx : 4 ≤ x)
    (hpp : IsPrimePow n) (hn_le : (n : ℝ) ≤ x) :
    (n.divisors.card : ℝ) ≤ 4 * Real.log x := by
  obtain ⟨p, e, hp_nat, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have hp : p.Prime := hp_nat
  have hcard : (p ^ e).divisors.card = e + 1 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [hcard]
  have h2e : (2 : ℝ) ^ e ≤ x := by
    have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    have h1R : ((2 ^ e : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    have hn_le' : (p : ℝ) ^ e ≤ x := by simpa [Nat.cast_pow] using hn_le
    exact h1R.trans hn_le'
  have hlog := Real.log_le_log (by positivity) h2e
  rw [Real.log_pow] at hlog
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h := log_one_add_ge_half (t := 1) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hlogx : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  push_cast
  nlinarith

private lemma prime_pow_per_n_ap_bound {k κ_ap B_ap : ℕ} {C_ap C_2k δ x Q : ℝ} {a : ℤ} {n : ℕ}
    (hCap : 0 < C_ap) (hC2k : 0 < C_2k) (hδ1 : δ < 1 / 10)
    (hx : 3072 ≤ x) (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (hn_pos : 1 ≤ n) (hn_le : (n : ℝ) ≤ 4 * x ^ δ) (hpp : IsPrimePow n)
    (hap : ∀ (M : ℝ) (q r₀ n₁ : ℕ) (a : ℤ),
      2 ≤ M → 1 ≤ q → 1 ≤ n₁ → Nat.Coprime q a.natAbs →
      (10 * M * (n₁ : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / (4 : ℕ)) ≤ M / (q : ℝ) →
      ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => m % q = r₀ % q ∧ ((m * n₁ : ℕ) : ℤ) ≠ a),
        (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) ≤
        C_ap * (M / (q : ℝ)) * ((n₁.divisors.card : ℝ) ^ B_ap) * ((q.divisors.card : ℝ) ^ B_ap) *
          (Real.log (10 * M * (n₁ : ℝ) + (a.natAbs : ℝ) + 2)) ^ κ_ap)
    (hsum2k : ∀ Y : ℝ, 1 ≤ Y →
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, FouvryRadziwill.tau m ^ (2 * k) ≤
        C_2k * Y * (Real.log (2 * Y)) ^ (2 ^ (2 * k))) :
    ∑ q ∈ compSet Q a,
      ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
          (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
          (k : ℝ) * tauK k m ≤
      (k : ℝ) * (2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) +
        C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap) *
        (x / (n : ℝ)) * (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  have hlog_12x : Real.log (12 * x) ≤ 2 * Real.log x := by
    have h1 : 12 * x ≤ x ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have hlog_4x : Real.log (4 * x) ≤ 2 * Real.log x :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlog_12x
  have h4xδ_le_x : 4 * x ^ δ ≤ x := by
    have h1 : x ^ δ ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 4 * x ^ ((1 : ℝ) / 2) ≤ x := by
      have hsq : (4 * x ^ ((1 : ℝ) / 2)) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_mul (by linarith)]
        norm_num
        nlinarith
      nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) ((1 : ℝ) / 2)]
    linarith
  set M : ℝ := x / (n : ℝ)
  have hM_ge : (1 / 4) * x ^ (1 - δ) ≤ M := by
    have h1 : x / (4 * x ^ δ) ≤ x / (n : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hnR_pos hn_le
    have h2 : x / (4 * x ^ δ) = (1 / 4) * x ^ (1 - δ) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one]
      ring
    linarith
  have hM_ge2 : 2 ≤ M := by
    have h1 : x ^ ((1 : ℝ) / 2) ≤ x ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 8 ≤ x ^ ((1 : ℝ) / 2) := by
      have hsq : (8 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by linarith)]
        norm_num
        linarith
      nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) ((1 : ℝ) / 2)]
    linarith
  have hMn : M * (n : ℝ) = x := div_mul_cancel₀ x hnR_pos.ne'
  have hX_le : 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 ≤ 12 * x := by
    rw [mul_assoc, hMn]
    linarith
  have hX_ge1 : 1 ≤ 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 := by
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
    rw [mul_assoc, hMn]
    linarith
  have hU_le : (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ^ ((1 : ℝ) / (4 : ℕ)) ≤
      M / ((1 : ℕ) : ℝ) := by
    simp only [Nat.cast_one, div_one, Nat.cast_ofNat]
    have hpow4 : (12 * x) ≤ M ^ 4 := by
      have h1 : ((1 / 4) * x ^ (1 - δ)) ^ 4 ≤ M ^ 4 :=
        pow_le_pow_left₀ (by positivity) hM_ge 4
      have h2 : ((1 / 4) * x ^ (1 - δ)) ^ 4 = (1 / 256) * x ^ (4 - 4 * δ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 - δ)) 4, ← Real.rpow_mul (by linarith)]
        norm_num
        ring_nf
      have h3 : x ^ (2 : ℝ) ≤ x ^ (4 - 4 * δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h4 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
      rw [h4] at h3
      nlinarith
    have h12_le : 10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2 ≤ M ^ 4 := hX_le.trans hpow4
    have h1 := Real.rpow_le_rpow (by linarith) h12_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast M 4, ← Real.rpow_mul (by linarith),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hshift_pos : ∀ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
      0 < ((m * n : ℕ) : ℤ) - a := by
    intro m hm
    have hm_gt : x / (n : ℝ) < (m : ℝ) :=
      (mem_Ioc_floor_iff (by positivity) (by positivity) m).mp hm |>.1
    have hmn_gt : x < (m : ℝ) * (n : ℝ) := (div_lt_iff₀ hnR_pos).mp hm_gt
    have ha_abs : (a : ℝ) ≤ (a.natAbs : ℝ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr (by omega)
    have hR : (0 : ℝ) < (((m * n : ℕ) : ℤ) - a : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  have hswap :
      ∑ q ∈ compSet Q a,
        ∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
            (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            (k : ℝ) * tauK k m =
        (k : ℝ) * ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
          (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))).card : ℝ) *
            tauK k m := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hswap]
  have hterm_m : ∀ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
      (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))).card : ℝ) *
        tauK k m ≤
        FouvryRadziwill.tau m ^ (2 * k) +
          ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2 := by
    intro m hm
    have hm_gt : x / (n : ℝ) < (m : ℝ) :=
      (mem_Ioc_floor_iff (by positivity) (by positivity) m).mp hm |>.1
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this.le
    have hpos := hshift_pos m hm
    have hsub : (compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))) ⊆
        (((m * n : ℕ) : ℤ) - a).natAbs.divisors := by
      intro q hq
      refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hq).2, by omega⟩
    have hc : (((compSet Q a).filter
        (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))).card : ℝ) ≤
        ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have htk : tauK k m ≤ FouvryRadziwill.tau m ^ k := tauK_le_tau_pow k m hm1
    have hmul := mul_le_mul hc htk (tauK_nonneg k m) (Nat.cast_nonneg _)
    have hsq : 0 ≤ (FouvryRadziwill.tau m ^ k -
        ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ)) ^ 2 := sq_nonneg _
    have hpow2 : (FouvryRadziwill.tau m ^ k) ^ 2 = FouvryRadziwill.tau m ^ (2 * k) := by
      rw [← pow_mul, mul_comm]
    nlinarith
  have hS1 : ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
      FouvryRadziwill.tau m ^ (2 * k) ≤
      2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) * M *
        (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) := by
    have hsub : Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := by
      intro m hm
      have hm_gt : M < (m : ℝ) :=
        (mem_Ioc_floor_iff (by positivity) (by positivity) m).mp hm |>.1
      have hm1 : 1 ≤ m := by
        have : (1 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this.le
      have hm_le : m ≤ ⌊2 * M⌋₊ := by
        have h := (Finset.mem_Ioc.mp hm).2
        rwa [show 2 * x / (n : ℝ) = 2 * M by dsimp [M]; ring] at h
      exact Finset.mem_Icc.mpr ⟨hm1, hm_le⟩
    have hlog2M : Real.log (2 * (2 * M)) ≤ 2 * Real.log x := by
      have h1 : M ≤ x := div_le_self (by linarith) (by exact_mod_cast hn_pos)
      exact (Real.log_le_log (by positivity) (by linarith)).trans hlog_4x
    have h1 := hsum2k (2 * M) (by linarith)
    calc
      ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, FouvryRadziwill.tau m ^ (2 * k)
        ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, FouvryRadziwill.tau m ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            pow_nonneg (FouvryRadziwill.tau_nonneg _) _
      _ ≤ C_2k * (2 * M) * (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k)) := h1
      _ ≤ C_2k * (2 * M) * (2 * Real.log x) ^ (2 ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2M _) (by positivity)
      _ = 2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) * M * (Real.log x) ^ (2 ^ (2 * k)) := by
          rw [mul_pow]; ring
      _ ≤ 2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) * M *
            (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hlogx_ge1 (le_max_left _ _)) (by positivity)
  have hS2 : ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
      ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2 ≤
      C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap * M *
        (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) := by
    have hsub : Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊ ⊆
        (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
          (fun m : ℕ => m % 1 = 0 % 1 ∧ ((m * n : ℕ) : ℤ) ≠ a) := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, by rw [Nat.mod_one, Nat.mod_one], ?_⟩
      · exact lt_of_le_of_lt (Nat.floor_mono (by dsimp [M]; linarith)) hm1
      · refine hm2.trans (Nat.floor_mono ?_)
        rw [show 2 * x / (n : ℝ) = 2 * M by dsimp [M]; ring]
        linarith
      · have hpos := hshift_pos m hm
        omega
    have h1 := hap M 1 0 n a hM_ge2 le_rfl hn_pos (Nat.coprime_one_left _) hU_le
    have htau_n : (n.divisors.card : ℝ) ≤ 4 * Real.log x :=
      divisors_card_of_isPrimePow_le (by linarith) hpp (hn_le.trans h4xδ_le_x)
    have hlogX : Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) hX_le).trans hlog_12x
    have hlogX_nn : 0 ≤ Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2) :=
      Real.log_nonneg hX_ge1
    calc
      ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
          ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2
        ≤ ∑ m ∈ (Finset.Ioc ⌊M / 2⌋₊ ⌊5 * M / 2⌋₊).filter
            (fun m : ℕ => m % 1 = 0 % 1 ∧ ((m * n : ℕ) : ℤ) ≠ a),
            ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_ap * (M / ((1 : ℕ) : ℝ)) * ((n.divisors.card : ℝ) ^ B_ap) *
            ((((1 : ℕ).divisors.card : ℝ) ^ B_ap)) *
            (Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2)) ^ κ_ap := h1
      _ = C_ap * M * ((n.divisors.card : ℝ) ^ B_ap) *
            (Real.log (10 * M * (n : ℝ) + (a.natAbs : ℝ) + 2)) ^ κ_ap := by simp
      _ ≤ C_ap * M * ((4 * Real.log x) ^ B_ap) * ((2 * Real.log x) ^ κ_ap) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) htau_n B_ap) (by positivity))
            (pow_le_pow_left₀ hlogX_nn hlogX κ_ap) (pow_nonneg hlogX_nn κ_ap) (by positivity)
      _ = C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap * M *
            (Real.log x) ^ (B_ap + κ_ap) := by
          rw [mul_pow, mul_pow, pow_add]; ring
      _ ≤ C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap * M *
            (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hlogx_ge1 (le_max_right _ _)) (by positivity)
  have hcomb :
      ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
          (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))).card : ℝ) *
            tauK k m ≤
        (2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) +
          C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap) * M *
          (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) := by
    calc
      _ ≤ ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
            (FouvryRadziwill.tau m ^ (2 * k) +
              ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_m
      _ = (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
            FouvryRadziwill.tau m ^ (2 * k)) +
          (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
            ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ _ := by linarith
  calc
    (k : ℝ) * ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
        (((compSet Q a).filter (fun q : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))).card : ℝ) *
          tauK k m
      ≤ (k : ℝ) * ((2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) +
          C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap) * M *
          (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap))) :=
        mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg k)
    _ = (k : ℝ) * (2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) +
          C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap) *
          (x / (n : ℝ)) * (Real.log x) ^ (max (2 ^ (2 * k)) (B_ap + κ_ap)) := by
        dsimp [M]; ring

private lemma prime_pow_per_n_cop_bound {k E : ℕ} {C_k Cφ x Q : ℝ} {a : ℤ} {n : ℕ}
    (hCk : 0 < C_k) (hCφ : 0 < Cφ) (hE : 2 ^ k ≤ E)
    (hx : 3072 ≤ x) (hn_pos : 1 ≤ n) (hM_ge2 : 2 ≤ x / (n : ℝ))
    (htot_Q : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ Cφ)
    (hsumk : ∀ Y : ℝ, 1 ≤ Y →
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, FouvryRadziwill.tau m ^ k ≤
        C_k * Y * (Real.log (2 * Y)) ^ (2 ^ k)) :
    ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) *
      (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, (k : ℝ) * tauK k m) ≤
      (k : ℝ) * (2 * Cφ * C_k * (2 : ℝ) ^ (2 ^ k)) *
        (x / (n : ℝ)) * (Real.log x) ^ E := by
  set M : ℝ := x / (n : ℝ)
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  have hlog_4x : Real.log (4 * x) ≤ 2 * Real.log x := by
    have h1 : 4 * x ≤ x ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have hsub : Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊ ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := by
    intro m hm
    have hm_gt : M < (m : ℝ) :=
      (mem_Ioc_floor_iff (by positivity) (by positivity) m).mp hm |>.1
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this.le
    have hm_le : m ≤ ⌊2 * M⌋₊ := by
      have h := (Finset.mem_Ioc.mp hm).2
      rwa [show 2 * x / (n : ℝ) = 2 * M by dsimp [M]; ring] at h
    exact Finset.mem_Icc.mpr ⟨hm1, hm_le⟩
  have hlog2M : Real.log (2 * (2 * M)) ≤ 2 * Real.log x := by
    have h1 : M ≤ x := div_le_self (by linarith) (by exact_mod_cast hn_pos)
    exact (Real.log_le_log (by positivity) (by linarith)).trans hlog_4x
  have hinner : ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, (k : ℝ) * tauK k m ≤
      (k : ℝ) * (2 * C_k * (2 : ℝ) ^ (2 ^ k)) * M * (Real.log x) ^ E := by
    rw [← Finset.mul_sum]
    have h1 := hsumk (2 * M) (by linarith)
    have h2 : ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, tauK k m ≤
        2 * C_k * (2 : ℝ) ^ (2 ^ k) * M * (Real.log x) ^ E := by
      calc
        ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, tauK k m
          ≤ ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, FouvryRadziwill.tau m ^ k := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_gt : M < (m : ℝ) :=
              (mem_Ioc_floor_iff (by positivity) (by positivity) m).mp hm |>.1
            have hm1 : 1 ≤ m := by
              have : (1 : ℝ) < (m : ℝ) := by linarith
              exact_mod_cast this.le
            exact tauK_le_tau_pow k m hm1
        _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, FouvryRadziwill.tau m ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg (FouvryRadziwill.tau_nonneg _) k
        _ ≤ C_k * (2 * M) * (Real.log (2 * (2 * M))) ^ (2 ^ k) := h1
        _ ≤ C_k * (2 * M) * (2 * Real.log x) ^ (2 ^ k) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2M _) (by positivity)
        _ = 2 * C_k * (2 : ℝ) ^ (2 ^ k) * M * (Real.log x) ^ (2 ^ k) := by
            rw [mul_pow]; ring
        _ ≤ 2 * C_k * (2 : ℝ) ^ (2 ^ k) * M * (Real.log x) ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx_ge1 hE) (by positivity)
    calc
      (k : ℝ) * ∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, tauK k m
        ≤ (k : ℝ) * (2 * C_k * (2 : ℝ) ^ (2 ^ k) * M * (Real.log x) ^ E) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
      _ = (k : ℝ) * (2 * C_k * (2 : ℝ) ^ (2 ^ k)) * M * (Real.log x) ^ E := by ring
  rw [← Finset.sum_mul]
  calc
    (∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ))) *
        (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊, (k : ℝ) * tauK k m)
      ≤ Cφ * ((k : ℝ) * (2 * C_k * (2 : ℝ) ^ (2 ^ k)) * M * (Real.log x) ^ E) :=
        mul_le_mul htot_Q hinner
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg k) (tauK_nonneg k _)) hCφ.le
    _ = (k : ℝ) * (2 * Cφ * C_k * (2 : ℝ) ^ (2 ^ k)) * (x / (n : ℝ)) * (Real.log x) ^ E := by
        dsimp [M]; ring

theorem prime_pow_error_bound (k : ℕ) (δ : ℝ) (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x Q : ℝ) (a : ℤ),
      3072 ≤ x → 1 ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter
            (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime),
          ((∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
              (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
              (k : ℝ) * tauK k m) +
           (1 / (Nat.totient q : ℝ)) *
             (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
               (k : ℝ) * tauK k m)) ≤
        C * x / (Real.log x) ^ 2 := by
  obtain ⟨C_ap, κ_ap, B_ap, hCap, hap⟩ :=
    FouvryRadziwillComp.sum_tau_pow_ap_shifted 2 4 (by norm_num) (by norm_num)
  obtain ⟨C_2k, hC2k, hsum2k⟩ := FouvryRadziwill.sum_tau_pow_le (2 * k)
  obtain ⟨C_k, hCk, hsumk⟩ := FouvryRadziwill.sum_tau_pow_le k
  obtain ⟨Cφ, hCφ, htot⟩ := FouvryRadziwillComp.sum_inv_totient_Icc_le
  set E_base : ℕ := max (2 ^ (2 * k)) (B_ap + κ_ap)
  set E_tot : ℕ := E_base + 4
  obtain ⟨C_exp, hCexp, hexp⟩ :=
    FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow (ε := δ) (c := 1 / 2)
      (B := (E_tot : ℝ)) hδ0 (by norm_num) (Nat.cast_nonneg E_tot)
  set A_const : ℝ := (k : ℝ) * (2 * C_2k * (2 : ℝ) ^ (2 ^ (2 * k)) +
    C_ap * (4 : ℝ) ^ B_ap * (2 : ℝ) ^ κ_ap +
    2 * Cφ * C_k * (2 : ℝ) ^ (2 ^ k))
  have hA_pos : 0 < A_const := by positivity
  refine ⟨8 * A_const * C_exp, by positivity, fun x Q a hx hQ _ha1 ha_le => ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h1
  have hlog_8x : Real.log (8 * x) ≤ 2 * Real.log x := by
    have h1 : 8 * x ≤ x ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have hM0_ge1 : 1 ≤ jLo δ x := by
    unfold jLo
    exact Real.one_le_exp (by positivity)
  let PP : Finset ℕ :=
    (Finset.Ioc ⌊jLo δ x⌋₊ ⌊4 * x ^ δ⌋₊).filter (fun n : ℕ => IsPrimePow n ∧ ¬ n.Prime)
  have hcomp_sub : compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) := by
    intro q hq
    obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqI, hq1⟩
  have htot_Q : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ Cφ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub fun _ _ _ => by positivity).trans (htot Q hQ)
  have hper_n : ∀ n ∈ PP,
      ∑ q ∈ compSet Q a,
        ((∑ m ∈ (Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊).filter
            (fun m : ℕ => ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
            (k : ℝ) * tauK k m) +
         (1 / (Nat.totient q : ℝ)) *
           (∑ m ∈ Finset.Ioc ⌊x / (n : ℝ)⌋₊ ⌊2 * x / (n : ℝ)⌋₊,
             (k : ℝ) * tauK k m)) ≤
        A_const * (x / (n : ℝ)) * (Real.log x) ^ E_base := by
    intro n hn
    obtain ⟨hnI, hpp, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_gt, hn_le⟩ := (mem_Ioc_floor_iff (by linarith) (by positivity) n).mp hnI
    have hn_pos : 1 ≤ n := by
      have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hM0_ge1 hn_gt
      exact_mod_cast this.le
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hM_ge2 : 2 ≤ x / (n : ℝ) := by
      have h1 : x / (4 * x ^ δ) ≤ x / (n : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hnR_pos hn_le
      have h2 : x / (4 * x ^ δ) = (1 / 4) * x ^ (1 - δ) := by
        rw [Real.rpow_sub (by linarith), Real.rpow_one]; ring
      have h3 : x ^ ((1 : ℝ) / 2) ≤ x ^ (1 - δ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h4 : 8 ≤ x ^ ((1 : ℝ) / 2) := by
        have hsq : (8 : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by linarith)]
          norm_num; linarith
        nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) ((1 : ℝ) / 2)]
      linarith
    have hAP := prime_pow_per_n_ap_bound (Q := Q) hCap hC2k hδ1 hx ha_le hn_pos hn_le hpp hap hsum2k
    have h2k_le : 2 ^ k ≤ E_base :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ 2 * k)).trans (le_max_left _ _)
    have hCop := prime_pow_per_n_cop_bound hCk hCφ h2k_le hx hn_pos hM_ge2 htot_Q hsumk
    rw [Finset.sum_add_distrib]
    dsimp [A_const, E_base] at hAP hCop ⊢
    linarith
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h := log_one_add_ge_half (t := 1) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hpp_inv : ∑ n ∈ PP, (1 / (n : ℝ)) ≤ 8 * Real.log x / Real.sqrt (jLo δ x) := by
    by_cases hle : jLo δ x ≤ 4 * x ^ δ
    · have h1 := sum_inv_prime_pow_ge_two_le hM0_ge1 hle
      have h2 : Real.log (2 * (4 * x ^ δ)) ≤ 2 * Real.log x := by
        have harg : 2 * (4 * x ^ δ) ≤ 8 * x := by
          have : x ^ δ ≤ x := by
            calc
              x ^ δ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = x := Real.rpow_one x
          linarith
        exact (Real.log_le_log (by positivity) harg).trans hlog_8x
      have h3 : 2 * (Real.log (2 * (4 * x ^ δ)) / Real.log 2) ≤ 8 * Real.log x := by
        have hdiv : Real.log (2 * (4 * x ^ δ)) / Real.log 2 ≤ (2 * Real.log x) / (1 / 2) :=
          div_le_div₀ (by positivity) h2 (by norm_num) hlog2
        linarith
      exact h1.trans (div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _))
    · push Not at hle
      have hempty : PP = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun n hn => ?_
        have hnI := (Finset.mem_filter.mp hn).1
        obtain ⟨h1, h2⟩ := (mem_Ioc_floor_iff (by linarith) (by positivity) n).mp hnI
        linarith
      rw [hempty, Finset.sum_empty]
      positivity
  have hsqrt_jLo : Real.sqrt (jLo δ x) = Real.exp ((1 / 2) * (Real.log x) ^ δ) := by
    unfold jLo
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq, ← Real.exp_add]
    congr 1
    ring
  have hlog_dom : (Real.log x) ^ (E_base + 3) ≤ C_exp * Real.sqrt (jLo δ x) := by
    rw [hsqrt_jLo]
    have h1 := hexp x hx2
    rw [Real.rpow_natCast] at h1
    have h2 : (Real.log x) ^ (E_base + 3) ≤ (Real.log x) ^ E_tot :=
      pow_le_pow_right₀ hlogx_ge1 (by dsimp [E_tot]; omega)
    exact h2.trans h1
  rw [Finset.sum_comm]
  calc
    ∑ n ∈ PP, ∑ q ∈ compSet Q a, _
      ≤ ∑ n ∈ PP, A_const * (x / (n : ℝ)) * (Real.log x) ^ E_base :=
        Finset.sum_le_sum hper_n
    _ = A_const * x * (Real.log x) ^ E_base * ∑ n ∈ PP, (1 / (n : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ A_const * x * (Real.log x) ^ E_base * (8 * Real.log x / Real.sqrt (jLo δ x)) :=
        mul_le_mul_of_nonneg_left hpp_inv (by positivity)
    _ = (8 * A_const * x) * ((Real.log x) ^ (E_base + 3) / Real.sqrt (jLo δ x)) /
          (Real.log x) ^ 2 := by
        have hlog_ne : Real.log x ≠ 0 := by linarith
        have hpow_split : (Real.log x) ^ (E_base + 3) =
            (Real.log x) ^ E_base * Real.log x * (Real.log x) ^ 2 := by
          rw [pow_add, pow_succ, pow_two]; ring
        rw [hpow_split]
        field_simp [hlog_ne]
    _ ≤ (8 * A_const * x) * C_exp / (Real.log x) ^ 2 := by
        have hdiv : (Real.log x) ^ (E_base + 3) / Real.sqrt (jLo δ x) ≤ C_exp :=
          (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr hlog_dom
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
    _ = (8 * A_const * C_exp) * x / (Real.log x) ^ 2 := by ring

end FouvryRadziwillDiv
