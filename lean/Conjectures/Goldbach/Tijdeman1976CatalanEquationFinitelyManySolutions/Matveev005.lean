import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.NatFactorial

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.PsiFinite -/
section
open Finset Real
open Chebyshev (psi theta)

namespace Matveev

namespace PsiFinite

def keep (A n : ℕ) : ℕ := bif Nat.beq (Nat.gcd n A) 1 then n else 1

def blk (A : ℕ) : ℕ → ℕ → ℕ
  | 0, a => keep A (Nat.succ a)
  | j + 1, a => Nat.mul (blk A j a) (blk A j (Nat.add a (Nat.pow 2 j)))

def thk (A e U' : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], b, U => and (Nat.beq b e) (Nat.beq U U')
  | t :: r, b, U => and (Nat.ble (Nat.pow (blk A t.1 b) 64) (Nat.pow 2 t.2))
      (thk A e U' r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

def ichk (K : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: r, b, U => and (Nat.ble (Nat.add (Nat.mul (Nat.add U t.2) 6931471808)
      (Nat.mul 664851200000 K)) (Nat.mul 664851200000 (Nat.succ b)))
      (ichk K r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

def roots (a e s t v : ℕ) : Bool :=
  and (and (Nat.blt e (Nat.pow (Nat.succ s) 2)) (and (Nat.blt e (Nat.pow (Nat.succ t) 3))
    (Nat.blt e (Nat.pow (Nat.succ v) 5)))) (and (Nat.ble s a) (and (Nat.ble t a) (Nat.ble v a)))

def P (a U : ℕ) : Prop := (∀ n ≤ a, psi (n : ℕ) ≤ 1.03883 * n) ∧ 64 * theta (a : ℕ) ≤ U * log 2

lemma one_le_keep (A : ℕ) {n : ℕ} (hn : 0 < n) : 1 ≤ keep A n := by
  unfold keep
  cases Nat.beq (Nat.gcd n A) 1 <;> simp; omega

lemma keep_prime {A q p : ℕ} (hA : A ∣ q.factorial) (hp : p.Prime) (hq : q < p) : keep A p = p := by
  have h : Nat.gcd p A = 1 := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ?_
    have := (Nat.Prime.dvd_factorial hp).mp (h.trans hA)
    omega
  simp [keep, h]

lemma blk_eq (A j a : ℕ) : blk A j a = ∏ n ∈ Ioc a (a + 2 ^ j), keep A n := by
  induction j generalizing a with
  | zero =>
    have : Ioc a (a + 2 ^ 0) = {a + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    rw [this, prod_singleton]
    rfl
  | succ j ih =>
    change blk A j a * blk A j (a + 2 ^ j) = _
    rw [ih, ih, pow_succ, show a + 2 ^ j * 2 = a + 2 ^ j + 2 ^ j by ring,
      prod_Ioc_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

lemma theta_nat (n : ℕ) : theta n = ∑ p ∈ Ioc 0 n with p.Prime, log p := by
  rw [theta, Nat.floor_natCast]

lemma theta_blk {A q a : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ a) (j : ℕ) :
    theta (a + 2 ^ j : ℕ) ≤ theta a + log (blk A j a) := by
  have h0 : ∀ n ∈ Ioc a (a + 2 ^ j), 1 ≤ keep A n := fun n hn ↦
    one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)
  rw [theta_nat, theta_nat, blk_eq, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le a) (Nat.le_add_right a (2 ^ j)), Nat.cast_prod,
    log_prod fun n hn ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (h0 n hn))]
  refine add_le_add le_rfl (sum_le_sum fun n hn ↦ ?_)
  split_ifs with hp
  · rw [keep_prime hA hp (hq.trans_lt (mem_Ioc.mp hn).1)]
  · exact log_nonneg (by exact_mod_cast h0 n hn)

lemma mul_log_le {Q k u : ℕ} (hQ : 0 < Q) (h : Q ^ k ≤ 2 ^ u) : (k : ℝ) * log Q ≤ u * log 2 := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hQ' k) (by exact_mod_cast h)

lemma blk_pos (A j a : ℕ) : 0 < blk A j a := by
  rw [blk_eq]
  exact prod_pos fun n hn ↦ one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)

lemma theta_step {A q b U j u : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : blk A j b ^ 64 ≤ 2 ^ u) :
    64 * theta (b + 2 ^ j : ℕ) ≤ (U + u : ℕ) * log 2 := by
  have h1 := theta_blk hA hq j
  have h2 := mul_log_le (blk_pos A j b) h
  push_cast at h1 h2 ⊢
  linarith

lemma thk_sound {A q e U' : ℕ} (hA : A ∣ q.factorial) {l : List (ℕ × ℕ)} {b U : ℕ} (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : thk A e U' l b U = true) :
    64 * theta (e : ℕ) ≤ U' * log 2 := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
    exact hU
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact ih (hq.trans (Nat.le_add_right b _))
      (theta_step hA hq hU (Nat.le_of_ble_eq_true h.1)) h.2

lemma thk_le {A e U' : ℕ} {l : List (ℕ × ℕ)} {b U : ℕ} (h : thk A e U' l b U = true) : b ≤ e := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.eq_of_beq_eq_true h.1).le
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.le_add_right b _).trans (ih h.2)

lemma psi_root_le {a s k x : ℕ} (hk : k ≠ 0) (hψ : ∀ n ≤ a, psi (n : ℕ) ≤ 1.03883 * n)
    (hs : s ≤ a) (hx : x < (s + 1) ^ k) : psi ((x : ℝ) ^ ((k : ℝ)⁻¹)) ≤ 1.03883 * s := by
  refine le_trans ?_ (hψ s hs)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  refine Chebyshev.psi_mono (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ?_))
  have hx' : (x : ℝ) < ((s : ℝ) + 1) ^ k := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ ((k : ℝ)⁻¹) < (((s : ℝ) + 1) ^ k) ^ ((k : ℝ)⁻¹) :=
    rpow_lt_rpow (Nat.cast_nonneg x) hx' (by positivity)
  rw [pow_rpow_inv_natCast (by positivity) hk] at h1
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact h1

theorem chunk_sound {A q a e U U' s t v : ℕ} {l : List (ℕ × ℕ)} (hA : A ∣ q.factorial) (hq : q ≤ a)
    (hP : P a U) (hr : roots a e s t v = true) (h : thk A e U' l a U = true)
    (hi : ichk (s + t + v) l a U = true) : P e U' := by
  simp only [roots, Bool.and_eq_true, Nat.blt] at hr
  obtain ⟨⟨hs, ht, hv⟩, hsa, hta, hva⟩ := hr
  replace hs : e < (s + 1) ^ 2 := Nat.le_of_ble_eq_true hs
  replace ht : e < (t + 1) ^ 3 := Nat.le_of_ble_eq_true ht
  replace hv : e < (v + 1) ^ 5 := Nat.le_of_ble_eq_true hv
  replace hsa := Nat.le_of_ble_eq_true hsa
  replace hta := Nat.le_of_ble_eq_true hta
  replace hva := Nat.le_of_ble_eq_true hva
  have hψ := hP.1
  
  have hroot : ∀ x ≤ e, psi (x : ℕ) ≤ theta (x : ℕ) + 1.03883 * (s + t + v) := fun x hx ↦ by
    have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x : ℝ)
    have h2 := psi_root_le two_ne_zero hψ hsa (hx.trans_lt hs)
    have h3 := psi_root_le three_ne_zero hψ hta (hx.trans_lt ht)
    have h5 := psi_root_le (k := 5) (by norm_num) hψ hva (hx.trans_lt hv)
    push_cast at h2 h3 h5
    linarith
  refine ⟨?_, thk_sound hA hq hP.2 h⟩
  
  have key : ∀ (l : List (ℕ × ℕ)) (b U : ℕ), q ≤ b → (∀ n ≤ b, psi (n : ℕ) ≤ 1.03883 * n) →
      64 * theta (b : ℕ) ≤ U * log 2 → thk A e U' l b U = true →
      ichk (s + t + v) l b U = true → ∀ n ≤ e, psi (n : ℕ) ≤ 1.03883 * n := by
    intro l
    induction l with
    | nil =>
      intro b U _ hb _ h _ n hn
      simp only [thk, Bool.and_eq_true] at h
      exact hb n (hn.trans (Nat.eq_of_beq_eq_true h.1).ge)
    | cons c r ih =>
      intro b U hqb hb hU h hi
      simp only [thk, Bool.and_eq_true] at h
      simp only [ichk, Bool.and_eq_true] at hi
      have hU' := theta_step hA hqb hU (Nat.le_of_ble_eq_true h.1)
      have hle : b + 2 ^ c.1 ≤ e := thk_le h.2
      refine ih (b + 2 ^ c.1) (U + c.2) (hqb.trans (Nat.le_add_right b _)) (fun n hn ↦ ?_) hU'
        h.2 hi.2
      rcases le_or_gt n b with hnb | hnb
      · exact hb n hnb
      · have h1 : (U + c.2) * 6931471808 + 664851200000 * (s + t + v) ≤ 664851200000 * (b + 1) :=
          Nat.le_of_ble_eq_true hi.1
        have h1' : ((U + c.2 : ℕ) : ℝ) * 6931471808 + 664851200000 * ((s : ℝ) + t + v) ≤
            664851200000 * ((b : ℝ) + 1) := by exact_mod_cast h1
        have h2 : psi (n : ℕ) ≤ psi (b + 2 ^ c.1 : ℕ) :=
          Chebyshev.psi_mono (Nat.cast_le.mpr hn)
        have h3 := hroot _ hle
        have h4 : ((U + c.2 : ℕ) : ℝ) * log 2 ≤ (U + c.2 : ℕ) * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hnb
        linarith
  exact key l a U hq hψ hP.2 h hi

def kk (n : ℕ) : ℕ := bif Nat.beq n 113 then 512 else 8

def small : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => and (Nat.ble (Nat.pow (Nat.lcm L (Nat.succ n)) (kk (Nat.succ n)))
      (Nat.pow 2 (Nat.div (Nat.mul (Nat.mul (kk (Nat.succ n)) 10388300000) (Nat.succ n))
        6931471808))) (small f (Nat.succ n) (Nat.lcm L (Nat.succ n)))

lemma kk_pos (n : ℕ) : 0 < kk n := by
  unfold kk
  cases Nat.beq n 113 <;> simp

lemma small_sound {f n L : ℕ} (hL : 0 < L) (hd : Nat.lcmUpto n ∣ L)
    (hn : ∀ m ≤ n, psi (m : ℕ) ≤ 1.03883 * m) (h : small f n L = true) :
    ∀ m ≤ n + f, psi (m : ℕ) ≤ 1.03883 * m := by
  induction f generalizing n L with
  | zero => simpa using hn
  | succ f ih =>
    simp only [small, Bool.and_eq_true] at h
    have hL' : 0 < Nat.lcm L (n + 1) := Nat.lcm_pos hL (Nat.succ_pos n)
    have hd' : Nat.lcmUpto (n + 1) ∣ Nat.lcm L (n + 1) := by
      refine Finset.lcm_dvd fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · have : i ∣ Nat.lcmUpto n :=
          Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hi1, Nat.lt_succ_iff.mp hlt⟩)
        exact (this.trans hd).trans (Nat.dvd_lcm_left _ _)
      · have : i = n + 1 := le_antisymm hi2 hge
        exact this ▸ Nat.dvd_lcm_right _ _
    have hnew : ∀ m ≤ n + 1, psi (m : ℕ) ≤ 1.03883 * m := by
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact hn m (Nat.lt_succ_iff.mp hlt)
      · have hmn : m = n + 1 := le_antisymm hm hge
        subst hmn
        have h1 := Nat.le_of_ble_eq_true h.1
        have hk : (0 : ℝ) < kk (n + 1) := Nat.cast_pos.mpr (kk_pos _)
        have h2 := mul_log_le (k := kk (n + 1)) hL' h1
        have h3 : psi ((n + 1 : ℕ) : ℝ) ≤ log (Nat.lcm L (n + 1) : ℕ) := by
          rw [Chebyshev.psi_eq_log_lcmUpto]
          exact log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))
            (Nat.cast_le.mpr (Nat.le_of_dvd hL' hd'))
        set u := kk (n + 1) * 10388300000 * (n + 1) / 6931471808 with hu
        have h0 : u * 6931471808 ≤ kk (n + 1) * 10388300000 * (n + 1) := Nat.div_mul_le_self _ _
        have h1' : (u : ℝ) * 6931471808 ≤ kk (n + 1) * 10388300000 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast h0
        have h2 : (kk (n + 1) : ℝ) * log (Nat.lcm L (n + 1) : ℕ) ≤ u * log 2 := h2
        have h4 : (u : ℝ) * log 2 ≤ u * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (kk (n + 1) : ℝ) * psi ((n + 1 : ℕ) : ℝ) ≤
            kk (n + 1) * (1.03883 * ((n + 1 : ℕ) : ℝ)) := by
          have h6 := mul_le_mul_of_nonneg_left h3 hk.le
          linarith
        exact le_of_mul_le_mul_left h5 hk
    have := ih hL' hd' hnew h.2
    rwa [show n + 1 + f = n + (f + 1) by ring] at this

end PsiFinite

end Matveev
end

/- Matveev.Schwarz -/
section
open Metric Real MeromorphicOn

namespace Matveev

lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u

theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith

theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw
  
  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]

end Matveev
end

/- Matveev.SectionVolume -/
section
open MeasureTheory Set Filter Topology

namespace Matveev.SectionVolume

lemma volume_interval {I : Set ℝ} (hI : IsCompact I) (hc : Convex ℝ I) :
    volume I = volume {s : ℝ | 0 ≤ s ∧ ∃ u, u ∈ I ∧ u + s ∈ I} := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨p, q, hpq, rfl⟩ : ∃ p q, p ≤ q ∧ I = Icc p q := by
      have h := eq_Icc_of_connected_compact ⟨hne, hc.isPreconnected⟩ hI
      refine ⟨_, _, ?_, h⟩
      obtain ⟨x, hx⟩ := hne
      rw [h] at hx
      exact hx.1.trans hx.2
    have : {s : ℝ | 0 ≤ s ∧ ∃ u, u ∈ Icc p q ∧ u + s ∈ Icc p q} = Icc 0 (q - p) := by
      ext s
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨h0, u, ⟨h1, h2⟩, h3, h4⟩
        exact ⟨h0, by linarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨h0, p, ⟨le_rfl, hpq⟩, by linarith, by linarith⟩
    rw [this, Real.volume_Icc, Real.volume_Icc, sub_zero]

lemma isClosed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : Set X}
    (hK : IsCompact K) {C : Set (X × Y)} (hC : IsClosed C) :
    IsClosed {y : Y | ∃ x ∈ K, (x, y) ∈ C} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h : IsClosed ((fun p : K × Y ↦ ((p.1 : X), p.2)) ⁻¹' C) :=
    hC.preimage (by fun_prop)
  have h2 := isClosedMap_snd_of_compactSpace _ h
  convert h2 using 1
  ext y
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def part {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) (S : Set E) (x : E) : Set (Fin n → ℝ) :=
  {w | (∀ j, |w j| ≤ a j) ∧ x - ∑ j, w j • ℓ j ∈ S}

def shift (a : ℝ) (ℓ : E) (S : Set E) (s : ℝ) : Set E :=
  {y | ∃ u ∈ Icc (-a) a, u + s ∈ Icc (-a) a ∧ y - u • ℓ ∈ S ∧ y - (u + s) • ℓ ∈ S}

lemma shift_convex {a : ℝ} {ℓ : E} {S : Set E} (hS : Convex ℝ S) (s : ℝ) :
    Convex ℝ (shift a ℓ S s) := by
  rintro y ⟨u, hu, hus, h1, h2⟩ z ⟨v, hv, hvs, h3, h4⟩ α β hα hβ hαβ
  refine ⟨α * u + β * v, ?_, ?_, ?_, ?_⟩
  · simpa using convex_Icc (-a) a hu hv hα hβ hαβ
  · have := convex_Icc (-a) a hus hvs hα hβ hαβ
    simp only [smul_eq_mul] at this
    convert this using 1
    linear_combination (-s) * hαβ
  · convert hS h1 h3 hα hβ hαβ using 1
    module
  · convert hS h2 h4 hα hβ hαβ using 1
    rw [show α * u + β * v + s = α * (u + s) + β * (v + s) by linear_combination (-s) * hαβ]
    module

lemma shift_symm {a : ℝ} {ℓ : E} {S : Set E} (hS : ∀ y ∈ S, -y ∈ S) (s : ℝ) :
    ∀ y ∈ shift a ℓ S s, -y ∈ shift a ℓ S s := by
  rintro y ⟨u, hu, hus, h1, h2⟩
  simp only [mem_Icc] at hu hus
  refine ⟨-(u + s), ⟨by linarith [hus.2], by linarith [hus.1]⟩,
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · convert hS _ h2 using 1
    module
  · convert hS _ h1 using 1
    module

lemma shift_joint_closed {a : ℝ} {ℓ : E} {S : Set E} (hS : IsClosed S) :
    IsClosed {p : ℝ × E | p.2 ∈ shift a ℓ S p.1} := by
  refine isClosed_exists (C := {q : ℝ × (ℝ × E) | q.1 + q.2.1 ∈ Icc (-a) a ∧
    q.2.2 - q.1 • ℓ ∈ S ∧ q.2.2 - (q.1 + q.2.1) • ℓ ∈ S}) isCompact_Icc ?_
  exact (isClosed_Icc.preimage (by fun_prop)).inter
    ((hS.preimage (by fun_prop)).inter (hS.preimage (by fun_prop)))

lemma shift_closed {a : ℝ} {ℓ : E} {S : Set E} (hS : IsClosed S) (s : ℝ) :
    IsClosed (shift a ℓ S s) :=
  (shift_joint_closed (a := a) (ℓ := ℓ) hS).preimage (f := fun y : E ↦ (s, y)) (by fun_prop)

lemma box_closed {n : ℕ} (a : Fin n → ℝ) : IsClosed {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le (by fun_prop) continuous_const

lemma volume_part_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (ℓ : Fin (n + 1) → E) {S : Set E}
    (hS : IsClosed S) (hc : Convex ℝ S) (x : E) :
    volume (part a ℓ S x) = ∫⁻ s in Ici (0 : ℝ),
      volume (part (fun j ↦ a j.succ) (fun j ↦ ℓ j.succ) (shift (a 0) (ℓ 0) S s) x) := by
  set a' : Fin n → ℝ := fun j ↦ a j.succ
  set ℓ' : Fin n → E := fun j ↦ ℓ j.succ
  set y : (Fin n → ℝ) → E := fun w ↦ x - ∑ j, w j • ℓ' j with hy
  have hyc : Continuous y := by fun_prop
  set P : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Icc (-a 0) (a 0) ∧ (∀ j, |p.2 j| ≤ a' j) ∧ y p.2 - p.1 • ℓ 0 ∈ S} with hP
  have hPm : MeasurableSet P := by
    refine ((isClosed_Icc.preimage continuous_fst).inter
      (((box_closed a').preimage continuous_snd).inter (hS.preimage ?_))).measurableSet
    fun_prop
  set Q : Set (ℝ × (Fin n → ℝ)) :=
    {p | 0 ≤ p.1 ∧ (∀ j, |p.2 j| ≤ a' j) ∧ y p.2 ∈ shift (a 0) (ℓ 0) S p.1} with hQ
  have hQm : MeasurableSet Q := by
    refine ((isClosed_le continuous_const continuous_fst).inter
      (((box_closed a').preimage continuous_snd).inter
        ((shift_joint_closed (a := a 0) (ℓ := ℓ 0) hS).preimage
          (f := fun p : ℝ × (Fin n → ℝ) ↦ (p.1, y p.2)) ?_))).measurableSet
    fun_prop
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have h1 : volume (part a ℓ S x) = volume P := by
    rw [← e.measure_preimage hPm.nullMeasurableSet]
    congr 1
    ext w
    simp only [part, hP, hy, mem_ofPred_eq, mem_preimage, Fin.forall_fin_succ, Fin.sum_univ_succ,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply,
      Fin.tail, abs_le, mem_Icc, a', ℓ', and_assoc]
    rw [sub_sub, add_comm (∑ j : Fin n, w j.succ • ℓ j.succ)]
  have h2 : volume P = volume Q := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hPm, Measure.prod_apply_symm hQm]
    congr 1
    funext w
    by_cases hw : ∀ j, |w j| ≤ a' j
    · have hI : IsCompact {u : ℝ | u ∈ Icc (-a 0) (a 0) ∧ y w - u • ℓ 0 ∈ S} :=
        isCompact_Icc.inter_right (hS.preimage (by fun_prop))
      have hIc : Convex ℝ {u : ℝ | u ∈ Icc (-a 0) (a 0) ∧ y w - u • ℓ 0 ∈ S} := by
        rintro u ⟨hu, h3⟩ v ⟨hv, h4⟩ α β hα hβ hαβ
        refine ⟨convex_Icc _ _ hu hv hα hβ hαβ, ?_⟩
        convert hc h3 h4 hα hβ hαβ using 1
        obtain rfl : β = 1 - α := by linarith
        rw [smul_eq_mul, smul_eq_mul]
        module
      convert volume_interval hI hIc using 2
      · ext u; simp [hP, hw]
      · ext s
        simp only [hQ, mem_preimage, mem_ofPred_eq, shift]
        constructor
        · rintro ⟨h0, -, u, hu, hus, h3, h4⟩
          exact ⟨h0, u, ⟨hu, h3⟩, hus, h4⟩
        · rintro ⟨h0, u, ⟨hu, h3⟩, hus, h4⟩
          exact ⟨h0, hw, u, hu, hus, h3, h4⟩
    · have e1 : (fun u : ℝ ↦ (u, w)) ⁻¹' P = ∅ := by
        ext u; simp only [hP, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hw h.2.1
      have e2 : (fun u : ℝ ↦ (u, w)) ⁻¹' Q = ∅ := by
        ext u; simp only [hQ, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hw h.2.1
      rw [e1, e2]
  rw [h1, h2, Measure.volume_eq_prod, Measure.prod_apply hQm,
    ← lintegral_indicator measurableSet_Ici]
  congr 1
  funext s
  by_cases hs : 0 ≤ s
  · rw [indicator_of_mem (mem_Ici.mpr hs)]
    congr 1
    ext w
    simp [hQ, part, hs, hy]
  · rw [indicator_of_notMem (by simpa using hs)]
    convert measure_empty (μ := volume)
    ext w
    simp [hQ, hs]

theorem volume_mono_ray {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {S : Set E}
    (hS : IsClosed S) (hc : Convex ℝ S) (hsymm : ∀ y ∈ S, -y ∈ S) (x : E) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (part a ℓ S x) ≤ volume (part a ℓ S (t • x)) := by
  induction n generalizing S with
  | zero =>
    refine measure_mono fun w hw ↦ ⟨hw.1, ?_⟩
    have hx : x ∈ S := by simpa [part] using hw.2
    have h := hc hx (hsymm x hx) (a := (1 + t) / 2) (b := (1 - t) / 2) (by linarith) (by linarith)
      (by ring)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    convert h using 1
    module
  | succ n ih =>
    rw [volume_part_succ a ℓ hS hc, volume_part_succ a ℓ hS hc]
    exact lintegral_mono fun s ↦ ih _ _ (shift_closed hS s) (shift_convex hc s)
      (shift_symm hsymm s)

lemma lintegral_ball_scale [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (G : E → ENNReal) {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) :
    ∫⁻ x in Metric.closedBall 0 r, G x ∂μ = ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
      ∫⁻ x in Metric.closedBall 0 R, G ((r / R) • x) ∂μ := by
  set c := r / R with hc
  have hc0 : 0 < c := div_pos hr hR
  set e : E ≃ᵐ E := (Homeomorph.smulOfNeZero c hc0.ne').toMeasurableEquiv with he
  have hmap : μ = ENNReal.ofReal (c ^ Module.finrank ℝ E) • Measure.map e μ := by
    have : Measure.map e μ = ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • μ :=
      Measure.map_addHaar_smul μ hc0.ne'
    rw [this, smul_smul, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  conv_lhs => rw [hmap]
  rw [Measure.restrict_smul, lintegral_smul_measure, MeasurableEquiv.restrict_map,
    lintegral_map_equiv, smul_eq_mul]
  congr 3
  ext x
  simp only [he, mem_preimage, Metric.mem_closedBall, dist_zero_right,
    Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc0]
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ hR, mul_le_mul_iff_right₀ hr]

section Smoothing

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

lemma lintegral_part {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) (δ ρ : ℝ) :
    ∫⁻ x in Metric.closedBall 0 ρ, volume (part a ℓ (Metric.closedBall 0 δ) x) ∂μ =
      ∫⁻ w : Fin n → ℝ, μ {x | ‖x‖ ≤ ρ ∧ (∀ j, |w j| ≤ a j) ∧ ‖x - ∑ j, w j • ℓ j‖ ≤ δ} := by
  set Z : Set (E × (Fin n → ℝ)) :=
    {p | ‖p.1‖ ≤ ρ ∧ (∀ j, |p.2 j| ≤ a j) ∧ ‖p.1 - ∑ j, p.2 j • ℓ j‖ ≤ δ} with hZ
  have hZm : MeasurableSet Z := by
    have h1 : IsClosed {p : E × (Fin n → ℝ) | ‖p.1‖ ≤ ρ} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : E × (Fin n → ℝ) | ‖p.1 - ∑ j, p.2 j • ℓ j‖ ≤ δ} :=
      isClosed_le (by fun_prop) continuous_const
    exact (h1.inter (((box_closed a).preimage continuous_snd).inter h2)).measurableSet
  have h := Measure.prod_apply_symm (μ := μ) (ν := (volume : Measure (Fin n → ℝ))) hZm
  rw [Measure.prod_apply hZm] at h
  refine Eq.trans ?_ h
  rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  congr 1
  funext x
  by_cases hx : ‖x‖ ≤ ρ
  · rw [indicator_of_mem (by simpa using hx)]
    congr 1
    ext w
    simp [hZ, part, hx]
  · rw [indicator_of_notMem (by simpa using hx)]
    symm
    convert measure_empty (μ := volume)
    ext w
    simp [hZ, hx]

include μ in
 
lemma volume_small_smooth {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {r R δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hrR : r ≤ R + δ)
    (hR : ∀ w : Fin n → ℝ, (∀ j, |w j| ≤ a j) → ‖∑ j, w j • ℓ j‖ ≤ R) :
    ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) *
        volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r + δ} := by
  set D : Set E := Metric.closedBall 0 δ
  set B : Set (Fin n → ℝ) := {w | ∀ j, |w j| ≤ a j}
  set V : Set (Fin n → ℝ) := {w | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r + δ}
  have hD0 : μ D ≠ 0 := (Metric.measure_closedBall_pos μ 0 hδ).ne'
  have hDt : μ D ≠ ⊤ := measure_closedBall_lt_top.ne
  have hRδ : 0 < R + δ := hr.trans_le hrR
  have hBm : MeasurableSet B := (box_closed a).measurableSet
  have hVc : IsClosed {w : Fin n → ℝ | ‖∑ j, w j • ℓ j‖ ≤ r + δ} :=
    isClosed_le (by fun_prop) continuous_const
  have hVm : MeasurableSet V := ((box_closed a).inter hVc).measurableSet
  
  have hup : ∫⁻ x in Metric.closedBall 0 r, volume (part a ℓ D x) ∂μ ≤ μ D * volume V := by
    rw [lintegral_part, ← lintegral_indicator_const hVm]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ V
    · rw [indicator_of_mem hw, ← Measure.addHaar_closedBall_center μ (∑ j, w j • ℓ j) δ]
      refine measure_mono fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx.2.2
    · rw [indicator_of_notMem hw, nonpos_iff_eq_zero]
      have he : {x : E | ‖x‖ ≤ r ∧ (∀ j, |w j| ≤ a j) ∧ ‖x - ∑ j, w j • ℓ j‖ ≤ δ} ⊆ ∅ := by
        refine fun x hx ↦ hw ⟨hx.2.1, ?_⟩
        calc ‖∑ j, w j • ℓ j‖ = ‖x - (x - ∑ j, w j • ℓ j)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - ∑ j, w j • ℓ j‖ := norm_sub_le _ _
          _ ≤ r + δ := add_le_add hx.1 hx.2.2
      exact measure_mono_null he measure_empty
  
  have hlow : μ D * volume B ≤
      ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D x) ∂μ := by
    rw [lintegral_part, ← lintegral_indicator_const hBm]
    refine lintegral_mono fun w ↦ ?_
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw, ← Measure.addHaar_closedBall_center μ (∑ j, w j • ℓ j) δ]
      refine measure_mono fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      refine ⟨?_, hw, hx⟩
      calc ‖x‖ = ‖∑ j, w j • ℓ j + (x - ∑ j, w j • ℓ j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖∑ j, w j • ℓ j‖ + ‖x - ∑ j, w j • ℓ j‖ := norm_add_le _ _
        _ ≤ R + δ := add_le_add (hR w hw) hx
    · rw [indicator_of_notMem hw]
      exact bot_le
  have hmono : ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D x) ∂μ ≤
      ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D ((r / (R + δ)) • x)) ∂μ :=
    lintegral_mono fun x ↦ volume_mono_ray a ℓ Metric.isClosed_closedBall (convex_closedBall 0 δ)
      (fun y hy ↦ by simpa [D] using hy) x (by positivity) ((div_le_one hRδ).mpr hrR)
  have key : μ D * (ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * volume B) ≤
      μ D * volume V := by
    calc μ D * (ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * volume B)
        = ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) * (μ D * volume B) := by ring
      _ ≤ ENNReal.ofReal ((r / (R + δ)) ^ Module.finrank ℝ E) *
          ∫⁻ x in Metric.closedBall 0 (R + δ), volume (part a ℓ D ((r / (R + δ)) • x)) ∂μ := by
        gcongr
        exact hlow.trans hmono
      _ = ∫⁻ x in Metric.closedBall 0 r, volume (part a ℓ D x) ∂μ :=
        (lintegral_ball_scale μ (fun x ↦ volume (part a ℓ D x)) hr hRδ).symm
      _ ≤ _ := hup
  exact (ENNReal.mul_le_mul_iff_right hD0 hDt).mp key

include μ in

theorem volume_small_ge {n : ℕ} (a : Fin n → ℝ) (ℓ : Fin n → E) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hR : ∀ w : Fin n → ℝ, (∀ j, |w j| ≤ a j) → ‖∑ j, w j • ℓ j‖ ≤ R) :
    ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
        volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ a j) ∧ ‖∑ j, w j • ℓ j‖ ≤ r} := by
  have hR0 : 0 < R := hr.trans_le hrR
  have hBt : volume {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} ≠ ⊤ := by
    have : {w : Fin n → ℝ | ∀ j, |w j| ≤ a j} = Icc (-a) a := by
      ext w
      simp only [mem_ofPred_eq, abs_le, forall_and, mem_Icc, Pi.le_def, Pi.neg_apply]
    rw [this]
    exact isCompact_Icc.measure_lt_top.ne
  have hlim : Tendsto (fun δ : ℝ ↦ ((r - δ) / (R + δ)) ^ Module.finrank ℝ E) (𝓝[>] 0)
      (𝓝 ((r / R) ^ Module.finrank ℝ E)) := by
    have c1 : Continuous fun δ : ℝ ↦ r - δ := by fun_prop
    have c2 : Continuous fun δ : ℝ ↦ R + δ := by fun_prop
    have hne : R + (0 : ℝ) ≠ 0 := by simpa using hR0.ne'
    have : ContinuousAt (fun δ : ℝ ↦ ((r - δ) / (R + δ)) ^ Module.finrank ℝ E) 0 :=
      (c1.continuousAt.div c2.continuousAt hne).pow _
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  refine le_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim) (Or.inr hBt)) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  have h := volume_small_smooth μ a ℓ hδ.1 (r := r - δ) (by linarith [hδ.2]) (by linarith [hδ.1])
    hR
  simpa using h

end Smoothing

lemma volume_box {n : ℕ} (A : Fin n → ℝ) (hA : ∀ j, 0 < A j) {L : ℝ} (hL : 0 < L) :
    volume {w : Fin n → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} =
      ENNReal.ofReal (L ^ n / ∏ j, A j) := by
  have : {w : Fin n → ℝ | ∀ j, |w j| ≤ L / (2 * A j)} =
      Icc (fun j ↦ -(L / (2 * A j))) (fun j ↦ L / (2 * A j)) := by
    ext w
    simp only [mem_ofPred_eq, abs_le, forall_and, mem_Icc, Pi.le_def]
  have hterm : ∀ j, L / (2 * A j) - -(L / (2 * A j)) = L / A j := fun j ↦ by
    have := (hA j).ne'
    field_simp
    ring
  rw [this, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
  · simp only [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro j _
    have := hA j
    rw [hterm]
    positivity

lemma norm_sum_le_box {n : ℕ} (ℓ : Fin n → E) (A : Fin n → ℝ) (hA : ∀ j, 0 < A j)
    (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) {L : ℝ} (w : Fin n → ℝ)
    (hw : ∀ j, |w j| ≤ L / (2 * A j)) : ‖∑ j, w j • ℓ j‖ ≤ (n : ℝ) / 2 * L := by
  calc ‖∑ j, w j • ℓ j‖ ≤ ∑ j, ‖w j • ℓ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, L / 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |w j| * ‖ℓ j‖ ≤ L / (2 * A j) * A j :=
            mul_le_mul (hw j) (hℓA j) (norm_nonneg _) ((abs_nonneg _).trans (hw j))
        _ = L / 2 := by have := (hA j).ne'; field_simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem volume_small_box [FiniteDimensional ℝ E] {n : ℕ} (hn : 0 < n) (ℓ : Fin n → E)
    (A : Fin n → ℝ) (hA : ∀ j, 0 < A j) (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) {L η : ℝ} (hL : 0 < L)
    (hη : 2 / (n : ℝ) ≤ η) :
    ENNReal.ofReal (((n : ℝ) / 2 * η)⁻¹ ^ Module.finrank ℝ E * (L ^ n / ∏ j, A j)) ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ L / (2 * A j)) ∧ ‖∑ j, w j • ℓ j‖ ≤ L / η} := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hP : 0 < ∏ j, A j := Finset.prod_pos fun j _ ↦ hA j
  have hrR : L / η ≤ (n : ℝ) / 2 * L := by
    rw [div_le_iff₀ hη0]
    rw [div_le_iff₀ hn0] at hη
    nlinarith
  have h := volume_small_ge (MeasureTheory.Measure.addHaar : Measure E)
    (fun j ↦ L / (2 * A j)) ℓ (by positivity) hrR (norm_sum_le_box ℓ A hA hℓA)
  have hratio : L / η / ((n : ℝ) / 2 * L) = ((n : ℝ) / 2 * η)⁻¹ := by field_simp
  rwa [volume_box A hA hL, ← ENNReal.ofReal_mul (by positivity), hratio] at h

end Matveev.SectionVolume
end

/- Matveev.SmallCircleIneq -/
section
open Finset Real

namespace Matveev

namespace SmallCircle

noncomputable def lo (a b : ℕ) (s : ℝ) : ℝ :=
  (∏ m ∈ range a, (((m : ℝ) + 1) ^ 2 - s ^ 2)) * ∏ m ∈ Ico a b, ((m : ℝ) + 1 - s)

lemma lo_succ_right {a b : ℕ} (hab : a ≤ b) (s : ℝ) :
    lo a (b + 1) s = lo a b s * ((b : ℝ) + 1 - s) := by
  unfold lo; rw [prod_Ico_succ_top hab]; ring

lemma lo_diag_succ (a : ℕ) (s : ℝ) :
    lo (a + 1) (a + 1) s = lo a a s * (((a : ℝ) + 1) ^ 2 - s ^ 2) := by
  unfold lo; simp [prod_range_succ]

lemma lo_nonneg {a b : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) : 0 ≤ lo a b s := by
  unfold lo
  refine mul_nonneg (prod_nonneg fun m _ ↦ ?_) (prod_nonneg fun m _ ↦ ?_)
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; nlinarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith

lemma exp_one_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9

lemma F_step {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h : 2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + b + 1) * lo a b s) :
    2 * ∏ m ∈ range (a + (b + 1)), ((m : ℝ) + 1 + 2 * s) ≤
      exp 1 ^ (a + (b + 1) + 1) * lo a (b + 1) s := by
  rw [show a + (b + 1) = a + b + 1 by omega, prod_range_succ, lo_succ_right hab, pow_succ]
  have he := exp_one_gt
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hfac : ((a + b : ℕ) : ℝ) + 1 + 2 * s ≤ exp 1 * ((b : ℝ) + 1 - s) := by
    push_cast; nlinarith
  have hP : 0 ≤ ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) :=
    prod_nonneg fun m _ ↦ by positivity
  have hlo := lo_nonneg (a := a) (b := b) hs0 (by linarith)
  calc 2 * ((∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) * (((a + b : ℕ) : ℝ) + 1 + 2 * s))
      = (2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) * (((a + b : ℕ) : ℝ) + 1 + 2 * s) := by
        ring
    _ ≤ (exp 1 ^ (a + b + 1) * lo a b s) * (exp 1 * ((b : ℝ) + 1 - s)) :=
        mul_le_mul h hfac (by positivity) (by positivity)
    _ = _ := by ring

lemma F_diag_step {a : ℕ} (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h : 2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + a + 1) * lo a a s) :
    2 * ∏ m ∈ range ((a + 1) + (a + 1)), ((m : ℝ) + 1 + 2 * s) ≤
      exp 1 ^ ((a + 1) + (a + 1) + 1) * lo (a + 1) (a + 1) s := by
  rw [show (a + 1) + (a + 1) = a + a + 1 + 1 by omega, prod_range_succ, prod_range_succ,
    lo_diag_succ, pow_succ, pow_succ]
  have he := exp_one_gt
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have he2 : (7.29 : ℝ) ≤ exp 1 * exp 1 := by nlinarith
  have hfac : (((a + a : ℕ) : ℝ) + 1 + 2 * s) * (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s) ≤
      exp 1 * exp 1 * (((a : ℝ) + 1) ^ 2 - s ^ 2) := by
    push_cast
    have h1 : (2 * (a : ℝ) + 1 + 2 * s) * (2 * a + 2 + 2 * s) ≤ (2 * a + 2) * (2 * a + 3) := by
      nlinarith
    have h2 : (7.29 : ℝ) * (((a : ℝ) + 1) ^ 2 - 1 / 4) ≤ exp 1 * exp 1 * ((a + 1) ^ 2 - s ^ 2) := by
      have : ((a : ℝ) + 1) ^ 2 - 1 / 4 ≤ (a + 1) ^ 2 - s ^ 2 := by nlinarith
      have : (0 : ℝ) ≤ (a + 1) ^ 2 - 1 / 4 := by nlinarith
      nlinarith
    nlinarith
  have hP : 0 ≤ ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) :=
    prod_nonneg fun m _ ↦ by positivity
  have hlo := lo_nonneg (a := a) (b := a) hs0 (by linarith)
  calc 2 * ((∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s)) * (((a + a : ℕ) : ℝ) + 1 + 2 * s) *
        (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s))
      = (2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s)) *
        ((((a + a : ℕ) : ℝ) + 1 + 2 * s) * (((a + a + 1 : ℕ) : ℝ) + 1 + 2 * s)) := by ring
    _ ≤ (exp 1 ^ (a + a + 1) * lo a a s) * (exp 1 * exp 1 * (((a : ℝ) + 1) ^ 2 - s ^ 2)) :=
        mul_le_mul h hfac (by positivity) (by positivity)
    _ = _ := by ring

lemma F_diag {a : ℕ} (ha : 1 ≤ a) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    2 * ∏ m ∈ range (a + a), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + a + 1) * lo a a s := by
  induction a, ha using Nat.le_induction with
  | base =>
    have he := exp_one_gt
    have he3 : (19.6 : ℝ) ≤ exp 1 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) he.le 3]
    simp [lo, prod_range_succ]
    norm_num
    rw [show exp 3 = exp 1 ^ 3 by rw [← exp_nat_mul]; norm_num]
    have h1 : 2 * ((1 + 2 * s) * (2 + 2 * s)) ≤ 12 := by nlinarith
    have h2 : (3 / 4 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
    nlinarith
  | succ a ha ih => exact F_diag_step ha hs0 hs ih

theorem F_le {a b : ℕ} (hab : a ≤ b) (h01 : ¬ (a = 0 ∧ b = 1)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / 2) :
    2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) ≤ exp 1 ^ (a + b + 1) * lo a b s := by
  have he := exp_one_gt
  have he3 : (19.6 : ℝ) ≤ exp 1 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) he.le 3]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · 
    rcases Nat.lt_or_ge b 2 with hb | hb
    · have : b = 0 := by omega
      subst this
      simp [lo]
      nlinarith
    · induction b, hb using Nat.le_induction with
      | base =>
        simp [lo, prod_range_succ]
        norm_num
        rw [show exp 3 = exp 1 ^ 3 by rw [← exp_nat_mul]; norm_num]
        have h1 : 2 * ((1 + 2 * s) * (2 + 2 * s)) ≤ 12 := by nlinarith
        have h2 : (3 / 4 : ℝ) ≤ (1 - s) * (2 - s) := by nlinarith
        nlinarith
      | succ b hb ih => exact F_step (Nat.zero_le _) (by omega) hs0 hs (ih (by omega) (by omega))
  · induction b, hab using Nat.le_induction with
    | base => exact F_diag ha hs0 hs
    | succ b hb ih => exact F_step hb (by omega) hs0 hs (ih (by omega))

lemma robbins {x : ℝ} (hx : 0 < x) :
    (x + 1 / 2) * log (1 + x⁻¹) ≤ 1 + 1 / (12 * x * (x + 1)) := by
  set r := (1 / (2 * x + 1)) ^ 2 with hr
  have hy0 : 0 < 1 / (2 * x + 1) := by positivity
  have hy1 : 1 / (2 * x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr]; nlinarith
  have hS : HasSum (fun k : ℕ ↦ r ^ k / (2 * k + 1)) ((x + 1 / 2) * log (1 + x⁻¹)) := by
    convert (hasSum_log_one_add_inv hx).mul_left (x + 1 / 2) using 1
    ext k
    rw [hr, ← pow_mul, pow_succ]
    field_simp
  have h1 := (hasSum_nat_add_iff' 1).mpr hS
  simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, mul_zero, zero_add,
    div_one] at h1
  have hgeo : HasSum (fun k : ℕ ↦ r ^ (k + 1) / 3) (r / (1 - r) / 3) := by
    have := ((hasSum_geometric_of_lt_one hr0 hr1).mul_left r).div_const 3
    convert this using 1
    · ext k; rw [pow_succ]; ring
    · field_simp
  have hle := hasSum_le (fun k ↦ ?_) h1 hgeo
  · have hrr : r / (1 - r) / 3 = 1 / (12 * x * (x + 1)) := by
      have h1r : 1 - r = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
        rw [hr]; field_simp; ring
      rw [h1r, hr]
      field_simp; norm_num
    linarith
  · have : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) this

lemma pow_robbins {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : (n : ℝ) = u + 1) :
    ((u + 2) / u) ^ n ≤ exp (2 + 2 / (3 * u * (u + 2))) := by
  have h := robbins (x := u / 2) (by positivity)
  have e1 : 1 + (u / 2)⁻¹ = (u + 2) / u := by field_simp
  rw [e1] at h
  have hpos : 0 < (u + 2) / u := by positivity
  rw [← exp_log (pow_pos hpos n), Real.log_pow, hn]
  apply exp_le_exp.mpr
  have e2 : 1 / (12 * (u / 2) * (u / 2 + 1)) = 1 / (3 * u * (u + 2)) := by field_simp; ring
  rw [e2] at h
  have : (u + 1) * log ((u + 2) / u) = 2 * ((u / 2 + 1 / 2) * log ((u + 2) / u)) := by ring
  rw [this]
  have : 2 / (3 * u * (u + 2)) = 2 * (1 / (3 * u * (u + 2))) := by ring
  linarith

noncomputable def g (u : ℕ) : ℝ := ((u : ℝ) / (2 * exp 1)) ^ u

lemma g_pos {u : ℕ} (hu : 0 < u) : 0 < g u := by unfold g; positivity

lemma G_diag (a : ℕ) :
    2 * g (2 * a + 1) ≤ exp (-(2 / 3) - 1 / (3 * (2 * (a : ℝ) + 1))) * lo a a (1 / 2) := by
  induction a with
  | zero =>
    simp only [g, lo, zero_add, pow_one, Nat.cast_one, CharP.cast_eq_zero,
      mul_zero, range_zero, prod_empty, Ico_self, mul_one]
    rw [show -(2 / 3 : ℝ) - 1 / 3 = -1 by norm_num, exp_neg]
    apply le_of_eq
    field_simp
  | succ a ih =>
    set u : ℝ := 2 * (a : ℝ) + 1 with hu
    have hu0 : 0 < u := by positivity
    have hcast : ((2 * (a + 1) + 1 : ℕ) : ℝ) = u + 2 := by push_cast; ring
    have hcast' : ((2 * a + 1 : ℕ) : ℝ) = u := by push_cast; ring
    
    have hg : g (2 * (a + 1) + 1) * 4 = g (2 * a + 1) * (((u + 2) / u) ^ (2 * a + 2) *
        (u * (u + 2)) * exp (-2)) := by
      unfold g
      rw [hcast, hcast', show 2 * (a + 1) + 1 = (2 * a + 2) + 1 by ring, pow_succ,
        show 2 * a + 1 = (2 * a + 2) - 1 by omega]
      rw [show (u + 2) / (2 * exp 1) = (u + 2) / u * (u / (2 * exp 1)) by field_simp, mul_pow]
      have hpos : 0 < u / (2 * exp 1) := by positivity
      rw [show (u / (2 * exp 1)) ^ (2 * a + 2) = (u / (2 * exp 1)) ^ (2 * a + 2 - 1) *
          (u / (2 * exp 1)) by rw [← pow_succ]; congr 1]
      rw [exp_neg, show exp 2 = exp 1 * exp 1 by rw [← exp_add, one_add_one_eq_two]]
      field_simp
      ring
    have hR := pow_robbins hu0 (2 * a + 2) (by push_cast; ring)
    have hlo : lo (a + 1) (a + 1) (1 / 2) = lo a a (1 / 2) * (u * (u + 2) / 4) := by
      rw [lo_diag_succ, hu]; ring
    rw [hlo]
    have hg0 : 0 ≤ g (2 * a + 1) := (g_pos (by omega)).le
    have hexp : exp (-(2 / 3) - 1 / (3 * (2 * ((a + 1 : ℕ) : ℝ) + 1))) =
        exp (-(2 / 3) - 1 / (3 * u)) * exp (2 / (3 * u * (u + 2))) * exp (-2) * exp 2 := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      push_cast
      have : (2 * ((a : ℝ) + 1) + 1) = u + 2 := by rw [hu]; ring
      rw [this]
      field_simp
      ring
    rw [hexp]
    have hq : 0 ≤ ((u + 2) / u) ^ (2 * a + 2) := by positivity
    calc 2 * g (2 * (a + 1) + 1)
        = (2 * g (2 * a + 1)) * (((u + 2) / u) ^ (2 * a + 2) * (u * (u + 2)) * exp (-2)) / 4 := by
          rw [mul_assoc, mul_div_assoc, ← hg]; ring
      _ ≤ (exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2)) *
          (exp (2 + 2 / (3 * u * (u + 2))) * (u * (u + 2)) * exp (-2)) / 4 := by
          have hlo0 := lo_nonneg (a := a) (b := a) (s := 1 / 2) (by norm_num) (by norm_num)
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply mul_le_mul ih _ (by positivity) (mul_nonneg (exp_pos _).le hlo0)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity))
            (exp_pos _).le
      _ = _ := by
          rw [exp_add]
          ring

lemma G_step {a b : ℕ} (_hab : a ≤ b) :
    2 * g (a + (b + 1) + 1) * (2 * (b : ℝ) + 1) ≤
      2 * g (a + b + 1) * ((b : ℝ) + 1 - 1 / 2) * (a + b + 2) := by
  unfold g
  set X : ℝ := ((a + b + 1 : ℕ) : ℝ) with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  have hcX : ((a + (b + 1) + 1 : ℕ) : ℝ) = X + 1 := by rw [hX]; push_cast; ring
  rw [hcX, show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, pow_succ]
  
  have h1 : ((X + 1) / (2 * exp 1)) ^ (a + b + 1) ≤ exp 1 * (X / (2 * exp 1)) ^ (a + b + 1) := by
    rw [show (X + 1) / (2 * exp 1) = (1 + 1 / X) * (X / (2 * exp 1)) by field_simp, mul_pow]
    gcongr
    calc (1 + 1 / X) ^ (a + b + 1) ≤ exp (1 / X) ^ (a + b + 1) := by
          gcongr; linarith [add_one_le_exp (1 / X)]
      _ = exp 1 := by
          rw [← exp_nat_mul, ← hX, mul_one_div_cancel hX0.ne']
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have hXe : (X + 1) / (2 * exp 1) * (2 * (b : ℝ) + 1) = (a + b + 2) * ((b : ℝ) + 1 - 1 / 2) /
      exp 1 := by rw [hX]; push_cast; field_simp; ring
  have hg0 : 0 ≤ (X / (2 * exp 1)) ^ (a + b + 1) := by positivity
  calc 2 * (((X + 1) / (2 * exp 1)) ^ (a + b + 1) * ((X + 1) / (2 * exp 1))) * (2 * (b : ℝ) + 1)
      = 2 * ((X + 1) / (2 * exp 1)) ^ (a + b + 1) * ((X + 1) / (2 * exp 1) * (2 * (b : ℝ) + 1)) := by
        ring
    _ ≤ 2 * (exp 1 * (X / (2 * exp 1)) ^ (a + b + 1)) *
        ((a + b + 2) * ((b : ℝ) + 1 - 1 / 2) / exp 1) := by
        rw [hXe]
        have hnn : 0 ≤ ((a : ℝ) + b + 2) * ((b : ℝ) + 1 - 1 / 2) / exp 1 :=
          div_nonneg (mul_nonneg (by positivity) (by linarith)) (exp_pos 1).le
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = _ := by field_simp

theorem G_le {a b : ℕ} (hab : a ≤ b) : 2 * g (a + b + 1) ≤ lo a b (1 / 2) := by
  have hdiag := G_diag a
  have hlo0 : ∀ b, 0 ≤ lo a b (1 / 2) := fun b ↦ lo_nonneg (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hexp : exp (-(2 / 3) - 1 / (3 * (2 * (a : ℝ) + 1))) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ 1 / (3 * (2 * (a : ℝ) + 1)) := by positivity
      linarith
    rw [show a + a + 1 = 2 * a + 1 by ring]
    nlinarith [hlo0 a]
  
  have hfirst : 2 * g (a + (a + 1) + 1) ≤ lo a (a + 1) (1 / 2) := by
    have hs := G_step (le_refl a)
    rw [lo_succ_right (le_refl a)]
    set u : ℝ := 2 * (a : ℝ) + 1 with hu
    have hu1 : 1 ≤ u := by rw [hu]; linarith [a.cast_nonneg (α := ℝ)]
    
    have hκ : ((a : ℝ) + a + 2) ≤ exp (1 / u) * (2 * (a : ℝ) + 1) := by
      have := add_one_le_exp (1 / u)
      have h' : (a : ℝ) + a + 2 = (1 / u + 1) * u := by rw [hu]; field_simp; ring
      rw [h', ← hu]
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have hE : exp (-(2 / 3) - 1 / (3 * u)) * exp (1 / u) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]
      have : 1 / u ≤ 1 := by rw [div_le_one (by linarith)]; exact hu1
      have : 1 / (3 * u) = (1 / u) / 3 := by field_simp
      linarith
    have hdiag' : 2 * g (2 * a + 1) ≤ exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2) := hdiag
    have hc : ((a : ℝ) + 1 - 1 / 2) = u / 2 := by rw [hu]; ring
    rw [show a + a + 1 = 2 * a + 1 by ring] at hs
    rw [hc] at hs ⊢
    have hg0 : 0 ≤ 2 * g (2 * a + 1) := by have := g_pos (u := 2 * a + 1) (by omega); linarith
    have hlo := hlo0 a
    have hu0 : 0 < 2 * (a : ℝ) + 1 := by linarith
    
    have key : 2 * g (a + (a + 1) + 1) * (2 * (a : ℝ) + 1) ≤
        lo a a (1 / 2) * (u / 2) * (2 * (a : ℝ) + 1) := by
      calc 2 * g (a + (a + 1) + 1) * (2 * (a : ℝ) + 1)
          ≤ 2 * g (2 * a + 1) * (u / 2) * ((a : ℝ) + a + 2) := by
            have : ((a : ℝ) + a + 2) = (a + a + 2 : ℝ) := rfl
            linarith
        _ ≤ (exp (-(2 / 3) - 1 / (3 * u)) * lo a a (1 / 2)) * (u / 2) *
            (exp (1 / u) * (2 * (a : ℝ) + 1)) := by
            gcongr
        _ = (exp (-(2 / 3) - 1 / (3 * u)) * exp (1 / u)) * (lo a a (1 / 2) * (u / 2) *
            (2 * (a : ℝ) + 1)) := by ring
        _ ≤ 1 * (lo a a (1 / 2) * (u / 2) * (2 * (a : ℝ) + 1)) := by
            gcongr
        _ = _ := one_mul _
    exact le_of_mul_le_mul_right key hu0
  
  induction b, (show a + 1 ≤ b by omega) using Nat.le_induction with
  | base => exact hfirst
  | succ b hb ih =>
    have hs := G_step (show a ≤ b by omega)
    rw [lo_succ_right (show a ≤ b by omega)]
    have hb' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have ih' := ih (by omega) (by omega)
    have hpos : 0 < 2 * (b : ℝ) + 1 := by positivity
    have hc : 0 ≤ (b : ℝ) + 1 - 1 / 2 := by have := b.cast_nonneg (α := ℝ); linarith
    have hk : (a : ℝ) + b + 2 ≤ 2 * b + 1 := by linarith
    have hg0 : 0 ≤ 2 * g (a + b + 1) := by have := g_pos (u := a + b + 1) (by omega); linarith
    refine le_of_mul_le_mul_right ?_ hpos
    calc 2 * g (a + (b + 1) + 1) * (2 * (b : ℝ) + 1)
        ≤ 2 * g (a + b + 1) * ((b : ℝ) + 1 - 1 / 2) * (a + b + 2) := hs
      _ ≤ lo a b (1 / 2) * ((b : ℝ) + 1 - 1 / 2) * (2 * b + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ih' hc) hk (by positivity)
            (mul_nonneg (hlo0 b) hc)
      _ = _ := by ring

end SmallCircle

end Matveev
end
